// C++20. Signed
// 128-bit reconstruction of local determinant coefficients. See verify.py.
#include <bit>
#include <cassert>
#include <algorithm>
#include <vector>
#include <utility>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
using namespace std;
const int P=65521;
#ifdef _WIN32
#define API extern "C" __declspec(dllexport)
#else
#define API extern "C"
#endif
// Arithmetic modulo 2^128. The final result lies strictly between -2^127
// and 2^127 by (9!)^2 * 16^18 < 2^127, so it is recovered without error.
struct wide {
    uint32_t u[4];
    void add(wide w,bool negate){
        uint64_t carry=negate;
        for(int i=0;i<4;i++){
            carry+=u[i]; carry+=(negate ? ~w.u[i] : w.u[i]);
            u[i]=uint32_t(carry);carry>>=32;
        }
    }
    void mul(int v){
        uint64_t carry=0;
        for(int i=0;i<4;i++){
            carry+=uint64_t(u[i])*v;u[i]=uint32_t(carry);carry>>=32;
        }
    }
};
struct entry {uint32_t tag,key;wide v;};
static entry cache_[1<<15];
static unsigned serial;
static int q,shift[9],powr[9],exps[9];
static wide partial(unsigned r,unsigned a,unsigned b,int i){
    if(!r)return {1};
    if(a>b)swap(a,b);
    uint32_t key=((r<<q|a)<<q)|b;
    auto &cell=cache_[(key*0x9E3779B9u)>>17];
    if(cell.tag==serial && cell.key==key)return cell.v;
    int t=0;
    for(unsigned R=r,A=a,B=b,j=i;R;R&=R-1,A&=A-1,B&=B-1,++j){
        t+=shift[countr_zero(R)]+countr_zero(A)+countr_zero(B)-exps[j];
        if(t>0){cell={serial,key,{}};return {};}
    }
    wide total={};
    for(unsigned R=r;R;R&=R-1){
        int z=countr_zero(R);
        int d=exps[i]-shift[z];
        if(d<0)break;
        if(d>2*q-2||d<powr[z])continue;
        wide s={};
        for(unsigned A=a;A;A&=A-1){
            int j=countr_zero(A),k=d-j;
            if(k<0)break;
            if(k>=q||!(b&(1u<<k)))continue;
            auto w=partial(r^(1u<<z),a^(1u<<j),b^(1u<<k),i+1);
            s.add(w,(popcount(a&((1u<<j)-1))+popcount(b&((1u<<k)-1)))&1);
        }
        for(int h=0;h<powr[z];++h)s.mul(d-h);
        total.add(s,popcount(r&((1u<<z)-1))&1);
    }
    cell={serial,key,total};return total;
}
API void coefficients(int k,int nrows,int nops,int*labels,int*ops,uint32_t*out){
    assert(k<=9);q=k;
    unsigned all=(1u<<q)-1;
    for(int r=0;r<nrows;r++){
        for(int j=0;j<k;j++)exps[j]=labels[r*k+j];
        for(int a=0;a<nops;a++){
            for(int j=0;j<k;j++){
                shift[j]=ops[2*(a*k+j)];powr[j]=ops[2*(a*k+j)+1];
            }
            ++serial;
            auto W=partial(all,all,all,0);
            for(int h=0;h<4;h++)*out++=W.u[h];
        }
    }
}

