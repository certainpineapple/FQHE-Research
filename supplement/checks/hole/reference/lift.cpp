#include <vector>
#include <bit>
#include <cstdint>
#include <algorithm>
using namespace std;
const int P=65521;
int inv(int n){long long b=(n%P+P)%P,z=1;for(int c=P-2;c;c/=2,b=b*b%P)if(c&1)z=z*b%P;return (int)z;}
extern "C" __declspec(dllexport) void lift(int t,int m,int* src,int* X,int n,int* dst,int* Y,int w){
 vector<vector<int>> B(248);
 vector<int> id(1<<26);
 for(unsigned b=8191;b<(1u<<26);){
  int d=0;for(unsigned u=b;u;u&=u-1)d+=countr_zero(u);
  if(d>=t-1){id[b]=(int)B[d].size();B[d].push_back(b);}
  unsigned z=b&-b,r=b+z;b=r+(((r^b)/z)>>2);
 }
 vector<int> c(248);c[t-1]=1;
 for(int d=t;d<=247;d++){int r=d-t+1;c[d]=(long long)c[d-1]*inv(r*(325-2*t+2-r-1))%P;}
 for(int st=0;st<w;st+=8){
  int W=min(8,w-st);
  vector<vector<unsigned short>> A(248);
  A[t-1].resize(8*B[t-1].size());
  for(int i=0;i<m;i++)for(int j=0;j<W;j++)A[t-1][8*id[src[i]]+j]=X[i*w+st+j];
  for(int d=t;d<=247;d++){
   A[d].resize(8*B[d].size());
   for(int i=0;i<B[d].size();i++){
    unsigned b=B[d][i];int v[8]={};
    for(unsigned z=(b>>1)&~b;z;z&=z-1){
     int h=25-countr_zero(z);auto a=&A[d-1][8*id[b-(z&-z)]];
     for(int j=0;j<8;j++)v[j]+=a[j]*h;
    }
    for(int j=0;j<8;j++)A[d][8*i+j]=v[j]%P;
   }
  }
  for(int d=247;d>=t-1;d--){
   for(int i=0;i<B[d].size();i++){
    auto a=&A[d][8*i]; unsigned b=B[d][i],v[8];
    for(int j=0;j<8;j++)v[j]=unsigned(c[d])*a[j]%P;
    for(unsigned z=b&~(b>>1)&((1<<25)-1);z;z&=z-1){
     int h=countr_zero(z)+1;auto q=&A[d+1][8*id[b+(z&-z)]];
     for(int j=0;j<8;j++)v[j]+=q[j]*h;
    }
    for(int j=0;j<8;j++)a[j]=v[j]%P;
   }
  }
  for(int i=0;i<n;i++)for(int j=0;j<W;j++)Y[i*w+st+j]=A[t-1+int(dst[i]<0)][8*id[abs(dst[i])]+j];
 }
}
