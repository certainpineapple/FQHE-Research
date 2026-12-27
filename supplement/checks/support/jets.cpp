// Finite certificate for one nonzero top coefficient in a short polar window.
// Computes the signed three-permutation sum modulo a prime, no floating point.
#include <array>
#include <vector>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <algorithm>
#include <cassert>
#include <cstdlib>
using U = std::uint32_t;
using U64 = std::uint64_t;
constexpr U P=65521;
constexpr int MAX=14;
struct Cell {U64 key; U value;};
constexpr int H=22;
static Cell mem[1u<<H];
int n, start, d[MAX], r[MAX];
int pc[1u<<MAX];
struct Perm {U a,b,c;};
std::vector<Perm> options[MAX][MAX];
int count_lo(U mask,U bit){return pc[mask & (bit-1)];}
U eval(U R,U A,U B){
    if(!R)return 1;
    if(A>B)std::swap(A,B);
    const U64 key = (((U64(R)<<n)|A)<<n)|B;
    const U pos = U((key*0x9e3779b97f4a7c15ull)>>(64-H));
    Cell& hit=mem[pos];
    if(hit.key==key)return hit.value;
    int i=pc[R]-1;
    std::int64_t acc=0;
    for(U D=R; D; D&=D-1){
        const int j=std::countr_zero(D);const U row=1u<<j;
        // Process the largest remaining output index first. Each of the
        // three permutation signs counts larger unused labels.
        const int par=i+count_lo(R,row);
        for(const Perm& p: options[i][j]){
            if(!(A&p.a) || !(B&p.b))continue;
            std::int64_t term=std::int64_t(eval(R^row,A^p.a,B^p.b))*p.c;
            acc+= ((par+count_lo(A,p.a)+count_lo(B,p.b))&1) ? -term : term;
        }
    }
    acc%=P;
    if(acc<0)acc+=P;
    hit={key,U(acc)};
    return U(acc);
}
void cert(int k,int width){
    n=k;start=width-k;
    int taken=0,goal=n*start-n*(n-1)/2;
    for(int s=-2;s<k && taken<k;s++)
        for(int j=0;j<3 && taken<k;j++)if(s+j>=0){
            d[taken]=s;r[taken]=j;goal-=s;taken++;
        }
    assert(taken==k&&goal>=0);
    d[n-1]+=goal;
    if(k==2){d[0]=-1;r[0]=1;d[1]=0;r[1]=0;}
    const U full=(1u<<n)-1;
    for(U v=0;v<=full;v++)pc[v]=std::popcount(v);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        options[i][j].clear();
        const int t=start+i-d[j];
        if(t<r[j])continue;
        U f=1;
        for(int z=0;z<r[j];z++)f*=U(t-z);
        for(int a=std::max(0,t-n+1);a<=std::min(n-1,t);a++)
            options[i][j].push_back({1u<<a,1u<<(t-a),f});
    }
    std::fill(std::begin(mem),std::end(mem),Cell{});
    U ans=eval(full,full,full);
    std::printf("k=%d L=%d last=(%d,%d) coefficient=%u mod %u\n",
                k,width,d[n-1],r[n-1],ans,P);std::fflush(stdout);
    if(ans==0)std::exit(1);
}
int main(int argc,char**argv){
    const int end=argc>1?std::atoi(argv[1]):11;
    const int begin=argc>2?std::atoi(argv[2]):2;
    if(begin<2||end>MAX)return 2;
    for(int i=2;i<=256;i++)assert(P%i);
    for(int k=begin;k<=end;k++){
        int w=(5*k-6+2)/3;
        cert(k,std::max(w,k));
    }
}
