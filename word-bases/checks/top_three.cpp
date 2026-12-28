// Independent block-coordinate computation of terminal triple classes.
// Compile with C++17. No arbitrary-precision operations are needed here.
// Each modulus used in a determinant is below 112000. All three products
// and their sum of signed differences fit in signed 64-bit integers.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Integer = std::int64_t;
using Gaps = std::array<int,6>;
using Triple = std::array<Gaps,3>;
struct Row { Integer a,b,c; };
struct Sample { Gaps g; Row row; };
struct Stage { int period, cutoff; std::vector<int> factors; };
const std::vector<Stage> schedule{
    {1,1,{2}}, {2,1,{6}}, {4,1,{30}}, {4,4,{48}}, {12,4,{819}},
    {36,4,{18981}}, {72,5,{2336}}, {144,6,{1088}},
    {432,6,{47197,81}}, {864,7,{12416}}, {1728,8,{111361,256}},
    {5184,8,{2593,1297,163,243}}
};

void require(bool ok, const char *message) {
    if (!ok) throw std::logic_error(message);
}

Integer power(int base, int exponent, int modulus) {
    Integer p=1, t=base;
    for (; exponent; exponent/=2, t=t*t%modulus)
        if (exponent%2) p=p*t%modulus;
    return p;
}

// Entries follow columns h,h-1,h-2 in zero-based B coordinates. The low
// row uses a dummy first position, fixed to zero, with no initial one.
Row project(const Gaps &gap, int h, int q, bool low) {
    Integer a=low?0:1, b=low?1:0, c=0;
    for (int k=low?2:1; k<=h; ++k) {
        int g=gap[k-1];
        c=(c+(k-1)*b)*power(k-1,g,q)%q;
        b=(b+k*a)*power(k,g,q)%q;
        a=a*power(k+1,g,q)%q;
    }
    return {a,b,c};
}

bool accepts(Row x, Row y, Row z, int q) {
    const Integer d=x.a*(y.b*z.c-y.c*z.b) + x.b*(y.c*z.a-y.a*z.c)
                   + x.c*(y.a*z.b-y.b*z.a);
    return (d-1)%q==0;
}

void expand(Gaps x, int index, int height, bool low, int l, int cut,
            const Stage &s, std::vector<Sample> &out) {
    if (index==height) {
        const int m=s.factors[0];
        const Row v=project(x,height,m,low);
        if (std::gcd(std::gcd(v.a,v.b),std::gcd(v.c,Integer(m)))==1)
            out.push_back({x,v});
    } else if ((low && index==0) || x[index]<cut) {
        expand(x,index+1,height,low,l,cut,s,out);
    } else {
        for (;x[index]<s.period+s.cutoff;x[index]+=l)
            expand(x,index+1,height,low,l,cut,s,out);
    }
}

bool valid_tail(const Triple &w, int h, int cut, int &extra22, int &extra38) {
    bool clean=true;
    for (const auto &g:w)
        for (int j=2;j<h;j++) clean=clean && g[j]==0;
    if (clean) return true;
    Integer values[3]={0,0,0};
    for (int i=0;i<3;++i) {
        for (int j=(i==0);j<h;++j) {
            if (w[i][j]>=cut) return false;
            values[i]=(2*values[i]+1)<<w[i][j];
        }
    }
    auto lift=[h](int x){return ((x+1)<<(h-3))-1;};
    if (values[0]!=lift(9)) return false;
    std::sort(values+1,values+3);
    if (values[1]!=lift(7)) return false;
    if (values[2]==lift(22)) {++extra22; return true;}
    if (values[2]==lift(38)) {++extra38; return true;}
    return false;
}

std::vector<std::size_t> count(int height, bool mixed) {
    std::vector<Triple> cur(1, Triple{});
    std::vector<std::size_t> result;
    int l=1, cut=0;
    for (const auto &s:schedule) {
        require(s.period%l==0 && s.cutoff>=cut && s.cutoff>0,"invalid refinement");
        Integer product=1;
        for (int q:s.factors) {
            require(q>1 && q<112000 && std::gcd(product,Integer(q))==1,"bad factor");
            product*=q;
            for (int b=0;b<=height+1;++b)
                require(power(b,s.period+s.cutoff,q)==power(b,s.cutoff,q),"power period");
        }
        std::vector<Triple> next;
        for (const auto &t:cur) {
            std::vector<Sample> X,Y,Z;
            expand(t[0],0,height,mixed,l,cut,s,X);
            expand(t[1],0,height,false,l,cut,s,Y);
            expand(t[2],0,height,false,l,cut,s,Z);
            for (const auto &x:X) {
                if (!mixed && std::all_of(x.g.begin()+2,x.g.begin()+height,
                                           [](int n){return n==0;})) continue;
                for (const auto &y:Y) for (const auto &z:Z) {
                    if (!accepts(x.row,y.row,z.row,s.factors[0])) continue;
                    bool keep=true;
                    for (std::size_t j=1;j<s.factors.size();++j) {
                        const int q=s.factors[j];
                        if (!accepts(project(x.g,height,q,mixed),project(y.g,height,q,false),
                                     project(z.g,height,q,false),q)) {keep=false;break;}
                    }
                    if (keep) next.push_back({x.g,y.g,z.g});
                }
            }
        }
        l=s.period; cut=s.cutoff; cur.swap(next);
        result.push_back(cur.size());
    }
    if (!mixed) require(cur.empty(),"uniform candidate remains");
    else {
        int a=0,b=0;
        for (const auto &w:cur)
            require(valid_tail(w,height,cut,a,b),"unexpected mixed class");
        require(a==1 && b==1,"wrong isolated triples");
    }
    return result;
}
}

int main(int argc,char **argv) {
    if (argc>2 || (argc==2 && std::string(argv[1])!="--height-six")) return 2;
    const int h=argc==2?6:5;
    const auto A=count(h,false), B=count(h,true);
    std::cout << "stage,period,cutoff,modulus,equal,mixed\n";
    for (std::size_t i=0;i<schedule.size();++i) {
        const auto &s=schedule[i];
        Integer q=1;
        for (int x:s.factors) q*=x;
        std::cout << i+1 << ',' << s.period << ',' << s.cutoff << ',' << q
                  << ',' << A[i] << ',' << B[i] << '\n';
    }
}
