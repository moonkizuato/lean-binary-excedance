// Independent exhaustive check of common and individual cut moments.
// Build as C++17. Standard output is a CSV for lengths 0 through 10.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

namespace {
using U = std::uint64_t;
using Row = std::array<U, 21>;
std::array<Row, 21> bin{};
struct Strip { U value; unsigned cuts; };

void check(bool ok) {
    if (!ok) throw std::logic_error("moment certificate mismatch");
}
U product(U a, U b) {
    if (b && a > std::numeric_limits<U>::max()/b) throw std::overflow_error("product");
    return a*b;
}
U power(U a, unsigned k) {
    U t=1;
    for (unsigned i=0;i<k;i++) t=product(t,a);
    return t;
}
unsigned pop(unsigned mask) {
    unsigned k=0;
    while (mask) {mask&=mask-1; k++;}
    return k;
}
struct Scan {
    const unsigned n, base;
    std::vector<Strip> strips;
    U pow[11]{}, ones=0;

    explicit Scan(unsigned length): n(length), base(2*n+1) {
        pow[0]=1;
        for (unsigned i=0;i<n;i++) {
            ones+=pow[i];
            pow[i+1]=product(base,pow[i]);
        }
        // Encode one term per cell in a base strictly larger than every sum
        // digit. The trailing five bits store the overlap and swap flag.
        check(pow[n]<(U(1)<<59));
    }
    void generate(unsigned l, U v, unsigned mask) {
        if (l==n) {strips.push_back({v,mask}); return;}
        for (unsigned r=l+1;r<=n;r++)
            for (unsigned t=l;t<r;t++)
                generate(r, v+(r-l)*pow[t], mask|(1u<<t));
    }
    void run() {
        generate(0,0,0);
        U top=2*ones;
        std::vector<U> ids;
        ids.reserve(strips.size()*(strips.size()+1)/2);
        for (std::size_t i=0;i<strips.size();i++)
            for (std::size_t j=0;j<=i;j++) {
                U code=strips[i].value+strips[j].value;
                unsigned d=pop(strips[i].cuts&strips[j].cuts);
                ids.push_back(code*32+2*d+(i!=j));
            }
        std::sort(ids.begin(),ids.end());
        Row cm{},hm{},ct{},ht{};
        U pairs=0,vectors=0,best45=0,twos45=0,twos=0;
        for (std::size_t start=0;start<ids.size();) {
            U code=ids[start]/32, v=code;
            unsigned support=0;
            for (unsigned i=0;i<n;i++,v/=base) support+=v%base!=0;
            check(!v);
            Row c{},h{};
            U total45=0;
            while (start<ids.size() && ids[start]/32==code) {
                unsigned d=static_cast<unsigned>(ids[start]%32)/2;
                unsigned height=support+d;
                U m=0;
                do {
                    m+=1+ids[start]%2;
                    start++;
                } while (start<ids.size() && ids[start]/2==code*16+d);
                check(height<=2*n);
                for (unsigned k=0;k<=d;k++) c[k]+=m*bin[d][k];
                for (unsigned k=0;k<=height;k++) h[k]+=m*bin[height][k];
                U term=product(m,product(power(4,height),power(5,2*n-height)));
                check(total45<=std::numeric_limits<U>::max()-term);
                total45+=term;
                pairs+=m;
            }
            best45=std::max(best45,total45);
            if (code==top) {twos45=total45;twos=c[0];}
            for (unsigned k=0;k<=n;k++) {
                if (c[k]>cm[k]) {cm[k]=c[k];ct[k]=0;}
                if (c[k]==cm[k]) ct[k]++;
            }
            for (unsigned k=0;k<=2*n;k++) {
                if (h[k]>hm[k]) {hm[k]=h[k];ht[k]=0;}
                if (h[k]==hm[k]) ht[k]++;
            }
            vectors++;
        }
        check(pairs==strips.size()*strips.size());
        check(twos==cm[0] && twos45>0);
        // The all-two fiber consists of monomers and two colors of dominoes.
        Row ref{},cells{};
        for (unsigned i=0;2*i<=n;i++) {
            U cnt=bin[n-i][i]*(U(1)<<i);
            for (unsigned j=0;j<=n;j++) ref[j]+=cnt*bin[n-2*i][j];
            for (unsigned j=0;j<=2*n;j++) cells[j]+=cnt*bin[2*n-2*i][j];
        }
        check(cm==ref && hm==cells);
        for (unsigned j=0;j<=n;j++) check(ct[j]==((n==2 && j==1)?3:1));
        for (unsigned j=0;j<=2*n;j++) check(ht[j]==1);
        std::cout<<n<<','<<strips.size()<<','<<pairs<<','<<vectors<<','<<best45<<','<<twos45;
        for (auto part : {cm,ct,hm,ht}) {
            std::cout<<',';
            for (unsigned j=0;j<part.size() && part[j];j++) {
                if(j) std::cout<<' ';
                std::cout<<part[j];
            }
        }
        std::cout<<'\n';
    }
};
}

int main() {
    for (unsigned i=0;i<=20;i++) {
        bin[i][0]=1;
        for (unsigned j=1;j<=i;j++) bin[i][j]=bin[i-1][j]+bin[i-1][j-1];
    }
    std::cout<<"length,strips,ordered_pairs,sum_vectors,max_4_5,twos_4_5,common_max,common_ties,total_max,total_ties\n";
    for (unsigned n=0;n<=10;n++) Scan(n).run();
}
