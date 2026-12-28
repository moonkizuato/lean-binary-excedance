// Complete first-offset counts by splitting at one distinguished point.
// Usage: compile with a C++17 compiler, run with optional last N in 1..32.
// The default prints a CSV, including zero counts, for all N through 32.
// No determinant, recurrence, or precomputed unit counts enter this search.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <exception>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using I = std::int64_t;
using V = std::vector<I>;
// Encode score and height together. Every proper piece has height at most 32.
// The height radix is much larger than any height or sum of two heights.
// For N <= 32 scores have magnitude <= 33*2^32. All such packed sums,
// binomial recurrences and counts (< 2^46 by the Fibonacci sum) fit signed I.
constexpr I radix = 64;
struct Search {
    int n,b;
    I z[33]{}, plus[33]{}, minus[33]{};
    V left[33],right[34];
    explicit Search(int width) : n(width), b((n+1)/2) {
        z[0]=1;
        for(int j=1;j<=n;++j) z[j]=-z[j-1]*(n+1-j)/j;
    }
    void add(I v,int h) {
        if (h<1 || h>n || (v!=1 && v!=-1)) throw std::runtime_error("bad match");
        ++(v>0?plus:minus)[h];
    }
    void prefix(int a,I s,int h) {
        left[a].push_back(s*radix+h);
        if(s==1 || s==-1) add(s,h); // chain ending at or before b
        for(int c=a+1;c<=b;++c)
            for(int t=std::max(1,a);t<c;++t)
                prefix(c,s+(c-a)*z[t],h+1);
    }
    // The last endpoint is free. Choosing c itself accounts for the empty suffix.
    void suffix(int c,int a,I s,int h) {
        right[c].push_back(s*radix+h);
        for(int w=a+1;w<=n+1;++w)
            for(int t=a;t<w;++t)
                suffix(c,w,s+(w-a)*z[t],h+1);
    }
    void join(const V& small,const V& large,I crossing) {
        for(I val:small) {
            int h=static_cast<int>(((val%radix)+radix)%radix);
            I s=(val-h)/radix;
            for(I sign:{-1,1}) {
                I goal=(sign-crossing-s)*radix;
                auto it=std::lower_bound(large.begin(),large.end(),goal);
                while(it!=large.end() && *it<goal+radix) {
                    add(sign,h+1+static_cast<int>(*it-goal));
                    ++it;
                }
            }
        }
    }
    void solve() {
        prefix(0,0,0);
        for(int a=0;a<=b;++a) std::sort(left[a].begin(),left[a].end());
        for(int c=b+1;c<=n+1;++c) {
            suffix(c,c,0,0);
            V& r=right[c];
            std::sort(r.begin(),r.end());
            // Exactly one cell [a,c) contains b in every remaining chain.
            for(int a=0;a<=b;++a) {
                const V& l=left[a];
                if(l.empty()) continue;
                for(int t=std::max(1,a);t<c;++t) {
                    I s=(c-a)*z[t];
                    if(l.size()<=r.size()) join(l,r,s); else join(r,l,s);
                }
            }
            V().swap(r);
        }
        for(int h=1;h<=n;++h)
            std::cout<<n<<','<<h<<','<<n-h<<','<<minus[h]<<','<<plus[h]<<','
                     <<minus[h]+plus[h]<<'\n';
        std::cout.flush();
    }
};

int main(int argc,char** argv) {
    try {
        if(argc>2) throw std::invalid_argument("arguments");
        int last=argc==2?std::stoi(argv[1]):32;
        if(last<1 || last>32 || (argc==2 && std::to_string(last)!=argv[1]))
            throw std::invalid_argument("last width must be in 1..32");
        std::cout<<"N,H,q,minus,plus,added\n";
        for(int n=1;n<=last;++n) Search(n).solve();
        return 0;
    } catch(const std::exception& e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
