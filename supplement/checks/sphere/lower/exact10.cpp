// C++20. Sparse homogeneous elimination over F_65521 and independent signed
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
using row=vector<pair<int,int>>;
int inv(int a){int64_t v=1;for(int k=P-2;k;k>>=1,a=(int64_t)a*a%P)if(k&1)v=v*a%P;return int(v);}
#ifdef _WIN32
#define API extern "C" __declspec(dllexport)
#else
#define API extern "C"
#endif
static vector<row> U;
static int n;
API int setup(int k){U.clear();U.resize(n=k);return n;}
API int ranker(int nr,int*ind,int*cols,int*vals){
 vector<int64_t> x(n);vector<int> active;
 vector<unsigned char> used(n);
 int num=0;
 for(int i=0;i<nr;++i){
  for(int j=ind[i];j<ind[i+1];++j){
   int t=cols[j];if(!used[t]){active.push_back(t);used[t]=1;}x[t]+=vals[j];
  }
  make_heap(active.begin(),active.end());
  while(!active.empty()){
   int t=active.front();pop_heap(active.begin(),active.end());active.pop_back();used[t]=0;
   int a=int(x[t]%P); if(a<0)a+=P;x[t]=0;
   if(!a)continue;
   auto&row=U[t];
   if(row.empty()){
    int b=P-inv(a);
    row.push_back({t,0});
    for(int j:active){
     int v=int((x[j]%P)*b%P);if(v<0)v+=P;
     if(v)row.push_back({j,v});
     x[j]=0;used[j]=0;
    }
    active.clear();num++;break;
   }
   for(unsigned j=1;j<row.size();++j){
    auto [c,v]=row[j];x[c]+=int64_t(a)*v;
    if(!used[c]){active.push_back(c);used[c]=1;push_heap(active.begin(),active.end());}
   }
  }
 }
 return num;
}
API int stats(){int k=0;for(auto&a:U)k+=a.size();return k;}
API void solve(int d,int*X){
 int r=0;
 for(int i=0;i<n;i++){
   if(U[i].empty()){X[d*i+r++]=1;continue;}
   for(int j=0;j<d;j++){
      int64_t s=0;for(auto [c,v]:U[i]) s+=int64_t(v)*X[c*d+j];
      X[d*i+j]=s%P;
   }
 }
}



// Arithmetic modulo 2^128. The final result lies strictly between -2^127
// and 2^127 by (10!)^2 * 18^20 < 2^127, so it is recovered without error.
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
static int q,shift[10],powr[10],exps[10];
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
    assert(k<=10);q=k;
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


