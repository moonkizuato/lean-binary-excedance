// Enumerate unordered one-zero sets for all offsets together.
// Reject dependence over F2 and F3. A final test modulo 2^64 is followed
// by an exact Python determinant for EVERY reported combination.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using U = std::uint64_t;
struct Mask {
    U low = 0, high = 0;
    Mask operator|(Mask b) const { return {low | b.low, high | b.high}; }
    Mask operator&(Mask b) const { return {low & b.low, high & b.high}; }
    Mask operator^(Mask b) const { return {low ^ b.low, high ^ b.high}; }
    Mask operator~() const { return {~low, ~high}; }
    bool has(int i) const { return (i < 64 ? low >> i : high >> (i-64)) & 1; }
    int count() const { return __builtin_popcountll(low)+__builtin_popcountll(high); }
    int pop() {
        if (low) {
            int t = __builtin_ctzll(low);
            low &= low-1;
            return t;
        }
        if (!high) throw std::logic_error("empty mask");
        int t = __builtin_ctzll(high);
        high &= high-1;
        return t+64;
    }
};
Mask bit(int i) {
    return i<64 ? Mask{U(1)<<i,0} : Mask{0,U(1)<<(i-64)};
}

// Each bit belongs to one candidate row. Two disjoint masks represent
// the entries +1 and -1 in a column over the field with three elements.
struct Ternary {
    Mask p, m;
    Mask nz() const { return p | m; }
    Ternary flip() const { return {m,p}; }
    bool same(int i, const Ternary& b) const { return p.has(i)==b.p.has(i); }
    Ternary plus(const Ternary& b) const {
        Mask z = ~nz(), w = ~b.nz();
        return {(p&w)|(z&b.p)|(m&b.m), (m&w)|(z&b.m)|(p&b.p)};
    }
};

template<int N>
struct Columns {
    std::array<Mask,N> binary;
    std::array<Ternary,N> ternary;
    // Quotient both column systems by the selected row, then discard
    // every remaining row that is zero in at least one quotient.
    Mask reduce(int r, int n, Columns& out) const {
        int a=0, b=0;
        while (a<n && !binary[a].has(r)) ++a;
        while (b<n && !ternary[b].nz().has(r)) ++b;
        if (a==n || b==n) throw std::logic_error("dependent pivot");
        Mask u, v;
        for (int j=0;j<n-1;++j) {
            Mask t=binary[j+(j>=a)];
            if (t.has(r)) t=t^binary[a];
            out.binary[j]=t;
            u=u|t;
            auto z=ternary[j+(j>=b)];
            if (z.nz().has(r))
                z=z.plus(z.same(r,ternary[b]) ? ternary[b].flip() : ternary[b]);
            out.ternary[j]=z;
            v=v|z.nz();
        }
        return u&v;
    }
};

U inverse(U a) {
    // Every pivot is odd. Each iteration doubles the precision.
    U x=1;
    for (int i=0;i<6;++i) x*=2-a*x;
    return x;
}

// Exact binomials for k+1 <= 840 and r <= 8. Cancel the denominator
// before multiplying to stay within the unsigned 64-bit range.
U choose(int m, int r) {
    if (r<0 || r>m) return 0;
    U t=1;
    for (int j=1;j<=r;++j) {
        int a=m+1-j, g=std::gcd(a,j);
        U u=U(j/g), v=U(a/g);
        if (t%u!=0 || t/u>~U(0)/v) throw std::overflow_error("binomial");
        t=t/u*v;
    }
    return t;
}

template<int N>
struct Search {
    using Row=std::array<U,N>;
    std::vector<Row> rows;
    Columns<N> root{};
    Mask all;
    std::array<Row,N> basis{};
    std::array<int,N> piv{}, selected{};
    std::array<U,N+1> visits{};
    U hits=0;

    Search() {
        int lcm=1;
        for (int i=0;i<N;++i) {
            lcm=std::lcm(lcm,i+1);
            for (int d=1;d<=lcm;++d) if (lcm%d==0) {
                const int idx=int(rows.size());
                if (idx>=128) throw std::overflow_error("row mask");
                auto mask=bit(idx);
                Row v{};
                for (int j=0;j<=i;++j) {
                    v[j]=choose(d,i+1-j);
                    if (v[j]%2) root.binary[j]=root.binary[j]|mask;
                    if (v[j]%3==1) root.ternary[j].p=root.ternary[j].p|mask;
                    if (v[j]%3==2) root.ternary[j].m=root.ternary[j].m|mask;
                }
                rows.push_back(v);
                all=all|mask;
            }
        }
    }

    void walk(int depth, U product, Mask open, const Columns<N>& cols) {
        ++visits[depth];
        const int need=N-depth;
        for (int left=open.count();left>=need;--left) {
            const int r=open.pop();
            selected[depth]=r;
            Columns<N> out;
            Mask next;
            if (need>1) {
                next=open & cols.reduce(r,need,out);
                if (next.count()<need-1) continue;
            }
            Row v=rows[r];
            // Unsigned addition, subtraction and multiplication here
            // are exactly arithmetic in the ring Z/(2^64).
            for (int t=0;t<depth;++t) {
                U a=v[piv[t]];
                for (int j=0;j<N;++j) v[j]-=a*basis[t][j];
            }
            int col=0;
            while (col<N && v[col]%2==0) ++col;
            if (col==N) throw std::logic_error("binary rank mismatch");
            U value=product*v[col];
            if (need==1) {
                ++visits[N];
                // The order of the pivot columns may change the sign.
                if (value==1 || value==~U(0)) {
                    ++hits;
                    std::cout<<"set";
                    for (int idx:selected) std::cout<<','<<idx;
                    std::cout<<'\n';
                }
            } else {
                U inv=inverse(v[col]);
                for (int j=0;j<N;++j) basis[depth][j]=v[j]*inv;
                piv[depth]=col;
                walk(depth+1,value,next,out);
            }
        }
    }

    void run() {
        std::cout<<"width,"<<N<<','<<rows.size()<<'\n';
        walk(0,1,all,root);
        std::cout<<"visited";
        for (U v:visits) std::cout<<','<<v;
        std::cout<<"\nhits,"<<hits<<'\n';
    }
};
}  // namespace

int main(int argc, char** argv) {
    if (argc!=2) return 2;
    switch (std::stoi(argv[1])) {
    case 1: Search<1>().run(); break;
    case 2: Search<2>().run(); break;
    case 3: Search<3>().run(); break;
    case 4: Search<4>().run(); break;
    case 5: Search<5>().run(); break;
    case 6: Search<6>().run(); break;
    case 7: Search<7>().run(); break;
    case 8: Search<8>().run(); break;
    default: return 2;
    }
    return std::cout ? 0 : 1;
}
