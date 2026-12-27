#include <cstdint>
#include <vector>
#include <algorithm>
#include <bit>
#include <cassert>
using namespace std;
const int P=65521;
int inv(int n){long long a=1,x=n;for(int r=P-2;r;r>>=1,x=x*x%P)if(r&1)a=a*x%P;return int(a);}
int sumw(unsigned b){int q=0;for(;b;b&=b-1)q+=countr_zero(b);return q;}
constexpr int M=1<<15;
struct Combi{
 vector<int> lo,offset;
 vector<vector<unsigned>> bucket;
 vector<vector<int>> sectors;
 int cap;
 Combi(int cap):lo(M),offset((1<<(cap-14))*120,-50000000),bucket(14*120),sectors(197),cap(cap){
  for(unsigned u=0;u<M;u++){
   int n=popcount(u);
   if(n>13)continue;
   auto& B=bucket[120*n+sumw(u)];
   lo[u]=(int)B.size();B.push_back(u);
  }
  for(int h=0;h<(1<<(cap-14));h++){
   int k=13-popcount((unsigned)h);
   if(k<0)continue;
   int s=sumw(h<<15);
   for(int t=168;t<=196;t++){
    int z=t-s;if(z<0||z>=120)continue;
    auto& A=sectors[t];offset[h*120+z]=(int)A.size();
    for(unsigned u:bucket[k*120+z])A.push_back(u+(h<<15));
   }
  }
 }
 inline int id(unsigned b) const{
  return offset[(b>>15)*120+sumw(b&(M-1))]+lo[b&(M-1)];
 }
};
extern "C" __declspec(dllexport) void cg(int F,int n,int* src,uint16_t* X,int w,int m,int* dst,int* Y){
 Combi C(F);
 int R=13*F-336;
 for(int st=0;st<w;st+=16){
  int W=min(16,w-st);
  vector<uint16_t> A(C.sectors[168].size()*16);
  for(int i=0;i<n;i++){
   int j=C.id(src[i]);assert(C.sectors[168].at(j)==src[i]);
   copy_n(X+i*w+st,W,&A[16*j]);
  }
  for(int r=0;r<=R;r++){
   if(r){
    auto& B=C.sectors[168+r];vector<uint16_t> V(B.size()*16);
    int h=P-inv(r);
    for(int i=0;i<B.size();i++){
     int b=B[i];unsigned v[16]={};
     for(unsigned z=(b>>1)&~b;z;z&=z-1){
      int s=F-countr_zero(z);auto a=&A[16*C.id(b-(z&-z))];
      for(int j=0;j<16;j++)v[j]+=s*a[j];
     }
     for(int j=0;j<16;j++)V[16*i+j]=(v[j]%P)*h%P;
    }
    A.swap(V);
   }
   int mask=1<<(F-r);
   for(int i=0;i<m;i++)if(dst[i]&mask){
    int b=dst[i]-mask;
    int h=(popcount((unsigned)(b&(mask-1)))%2)?-1:1;
    auto a=&A[16*C.id(b)];
    for(int j=0;j<W;j++)Y[i*w+st+j]+=h*a[j];
   }
  }
 }
}
