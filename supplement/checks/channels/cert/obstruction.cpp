// Modified from ref/cross.cpp for twelve-electron degrees 140 through 142.
// For t=141,142 allow D^2 v=0 and replace the input by v-U_25 Dv/27.
#include <cassert>
#include <vector>
#include <cstdint>
#include <bit>
#include <algorithm>
#include <iostream>
using namespace std;
static const int p=65521, W=16;
int inverse(int n){int64_t a=n,r=1;for(int t=p-2;t;t/=2,a=a*a%p)if(t&1)r=r*a%p;return int(r);}
int degree(int b){int d=0;for(;b;b&=b-1)d+=countr_zero((unsigned)b);return d;}
struct Basis{
 vector<int> lo,shift;
 vector<vector<int>> groups,sect;
 Basis():lo(8192),shift(8192*80,-1000000),groups(13*80),sect(162){
  for(int i=0;i<8192;++i){
   int n=popcount((unsigned)i);
   if(n>12)continue;
   auto& G=groups[n*80+degree(i)];lo[i]=int(G.size());G.push_back(i);
  }
  for(int j=0;j<8192;++j){
   int n=12-popcount((unsigned)j);
   if(n<0)continue;
   int d=degree(j<<13);
   for(int t=139;t<=161;++t){
    if(t<d || t-d>=80)continue;
    auto& S=sect[t];shift[j*80+t-d]=int(S.size());
    for(int a:groups[n*80+t-d])S.push_back((j<<13)+a);
   }
  }
 }
 int index(int u){return shift[80*(u>>13)+degree(u&8191)]+lo[u&8191];}
 vector<uint16_t> act(const vector<uint16_t>& src,int t,bool up,int scale){
  auto& G=sect[t];vector<uint16_t> z(G.size()*W);
  for(int i=0;i<G.size();++i){
   int b=G[i],e=up?((b>>1)&~b):((b&~(b>>1))&((1<<25)-1));
   unsigned v[W]={};
   for(;e;e&=e-1){
    int m=e&-e,j=countr_zero((unsigned)m);
    int k=up?25-j:j+1;
    int u=index(up?b-m:b+m);assert(u>=0 && u*W<src.size());
    for(int a=0;a<W;a++)v[a]+=k*src[W*u+a];
   }
   for(int a=0;a<W;a++)z[W*i+a]=(v[a]%p)*scale%p;
  }
  return z;
 }
};
extern "C" __declspec(dllexport) void cross(int t,int n,int* labels,uint16_t* X,int w,int m,int* dst,int* Y,int factor){
 Basis B;
 for(int start=0;start<w;start+=W){
  int width=min(w-start,W);
  vector<uint16_t> A(W*B.sect[t].size());
  for(int i=0;i<n;i++){
   int k=B.index(labels[i]);assert(B.sect[t][k]==labels[i]);
   copy_n(X+w*i+start,width,&A[W*k]);
  }
  auto d=B.act(A,t-1,false,1);
  auto dd=t==140?d:B.act(d,t-2,false,1);
  for(auto x:dd)assert(x==0);
  if(t>=141){
   auto z=B.act(d,t,true,factor);
   for(int i=0;i<A.size();i++)A[i]=(A[i]+z[i])%p;
  }
  for(int r=0;r<=160-t;r++){
   if(r)A=B.act(A,t+r,true,p-inverse(r));
   int a=1<<(25-r);
   for(int i=0;i<m;i++)if(dst[i]&a){
    int u=dst[i]-a,k=B.index(u);assert(B.sect[t+r][k]==u);
    int h=(popcount((unsigned)(u&(a-1)))&1)?-1:1;
    for(int j=0;j<width;j++)Y[i*w+start+j]+=h*A[W*k+j];
   }
  }
 }
}
