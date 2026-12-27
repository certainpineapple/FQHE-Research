#include <cstdint>
#include <algorithm>
#include <cmath>
using namespace std;
extern "C" __declspec(dllexport) int pivot(float* A, int32_t* J, int32_t* R, int n, int w, int p) {
  // All subtractive updates are made by adding representatives. The caller checks
  // p^2*(n+1)<2^24. Every accumulator is an exactly represented integer.
  int inv[256]{};inv[1]=1;
  for(int i=2;i<p;i++)inv[i]=p-int((p/i)*inv[p%i]%p);
  int z=0;
  for(int i=0;i<n;i++)R[i]=i;
  for(int b=0;b<w&&z<n;b++){
    int i=z;
    while(i<n&&int(A[i*w+b])%p==0)i++;
    if(i==n)continue;
    float *row=A+w*z;
    J[z]=b;
    if(i>z){ swap(R[i],R[z]);for(int a=0;a<w;a++)swap(A[i*w+a],row[a]); }
    int coef=inv[int(row[b])%p];
    for(int a=0;a<b;a++)row[a]=0;
    for(int a=b;a<w;a++)row[a]=float((int(row[a])%p)*coef%p);
    for(i=0;i<n;i++)if(i!=z){
      float* dst=A+w*i;
      int u=int(dst[b])%p;
      dst[b]=0;
      if(u){
         float t=float(p-u);
         #pragma loop(ivdep)
         for(int j=b+1;j<w;j++)dst[j]+=t*row[j];
      }
    }
    z++;
  }
  for(int i=0;i<z*w;i++)A[i]=float(int(A[i])%p);
  return z;
}
extern "C" __declspec(dllexport) void subtract(float *x,float *y,int n,int p){
  const float inv=1.f/p;
  #pragma loop(ivdep)
  for(int i=0;i<n;i++){
     float a=x[i]-y[i];
     float f=a-p*floorf(a*inv);
     if(f>=p)f-=p;
     if(f<0)f+=p;
     x[i]=f;
  }
}
