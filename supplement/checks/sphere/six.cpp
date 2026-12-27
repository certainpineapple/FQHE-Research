#include <vector>
#include <bit>
#include <cstdint>
#include <algorithm>
using namespace std;
const int P=65521;
int inv(int n){long long b=(n%P+P)%P,z=1;for(int c=P-2;c;c/=2,b=b*b%P)if(c&1)z=z*b%P;return (int)z;}
extern "C" __declspec(dllexport) void lift(int t,int m,int* src,int* X,int n,int* dst,int* Y,int w){
 vector<vector<int>> B(248);

 vector<int> ix(131072),iy(16384);int nx=0,ny=0;
 for(int b=0;b<16384;b++)if(popcount((unsigned)b)==3)iy[b]=ny++;
 vector<int> id(12376*ny);
 auto index=[&](unsigned b){return ix[b&131071]*ny+iy[b>>17];};
 for(unsigned x=0;x<131072;x++)if(popcount(x)==6){
  ix[x]=nx++;int q=0;for(unsigned u=x;u;u&=u-1)q+=countr_zero(u);
  for(unsigned y=0;y<16384;y++)if(popcount(y)==3){
   int d=q;for(unsigned u=y;u;u&=u-1)d+=countr_zero(u);
   unsigned b=x+(y<<17);
   if(d>=t-1){id[index(b)]=(int)B[d].size();B[d].push_back(b);}
  }
 }
 vector<int> c(248);c[t-1]=1;
 for(int d=t;d<=247;d++){int r=d-t+1;c[d]=(long long)c[d-1]*inv(r*(135-2*t+2-r-1))%P;}
 for(int st=0;st<w;st+=8){
  int W=min(8,w-st);
  vector<vector<unsigned short>> A(248);
  A[t-1].resize(8*B[t-1].size());
  for(int i=0;i<m;i++)for(int j=0;j<W;j++)A[t-1][8*id[index(src[i])]+j]=X[i*w+st+j];
  for(int d=t;d<=247;d++){
   A[d].resize(8*B[d].size());
   for(int i=0;i<B[d].size();i++){
    unsigned b=B[d][i];int v[8]={};
    for(unsigned z=(b>>1)&~b&~(1u<<16);z;z&=z-1){
     int h=(countr_zero(z)<17?16:30)-countr_zero(z);auto a=&A[d-1][8*id[index(b-(z&-z))]];
     for(int j=0;j<8;j++)v[j]+=a[j]*h;
    }
    for(int j=0;j<8;j++)A[d][8*i+j]=v[j]%P;
   }
  }
  for(int d=247;d>=t-1;d--){
   for(int i=0;i<B[d].size();i++){
    auto a=&A[d][8*i]; unsigned b=B[d][i],v[8];
    for(int j=0;j<8;j++)v[j]=unsigned(c[d])*a[j]%P;
    for(unsigned z=b&~(b>>1)&((1u<<30)-1)&~(1u<<16);z;z&=z-1){
     int h=countr_zero(z)+1-(countr_zero(z)>=17?17:0);auto q=&A[d+1][8*id[index(b+(z&-z))]];
     for(int j=0;j<8;j++)v[j]+=q[j]*h;
    }
    for(int j=0;j<8;j++)a[j]=v[j]%P;
   }
  }
  for(int i=0;i<n;i++)for(int j=0;j<W;j++)Y[i*w+st+j]=A[t-1+int(dst[i]<0)][8*id[index(abs(dst[i]))]+j];
 }
}
