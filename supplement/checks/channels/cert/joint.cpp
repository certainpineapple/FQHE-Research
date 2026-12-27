// Invert D on the high-degree half of exterior^k V_b. Use the recursive
// formula Z_r = U(Z^{+}_{r-1})/(r*(h-r-1)) + D(Z_{r+1}).
#include <bit>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <cassert>
#include <array>
#include <numeric>
#ifdef _WIN32
#define API extern "C" __declspec(dllexport)
#else
#define API extern "C"
#endif
using namespace std;
using elt=uint16_t;
constexpr int p=65521;
constexpr int chunk=32;
using word=array<elt,chunk>;
using accu=array<uint32_t,chunk>;
static int n,b,c;
static vector<int> loc;
static vector<vector<uint32_t>> masks;
int inv(int a){
 int64_t z=(a%p+p)%p,t=1;
 assert(z!=0);
 for(int u=p-2;u;u>>=1){ if(u&1)t=t*z%p;z=z*z%p; }
 return int(t);
}
static void fillm(int k,int x,int t,unsigned bit){
 if(!k){
  loc[bit]=(int)masks[t].size();masks[t].push_back(bit);return;
 }
 for(int j=x;j<=b+1-k;j++) fillm(k-1,j+1,t+j,bit|(1u<<j));
}
API void initspace(int N,int B,int*counts){
 n=N;b=B;c=n*b;assert(b<=25);
 masks.clear();masks.resize(c+1);loc.assign(1u<<(b+1),-1);
 fillm(n,0,0,0);
 for(int j=0;j<=c;j++)counts[j]=(int)masks[j].size();
}
API void indexspace(int nr,const int* labels,int*ids) {
 for(int i=0;i<nr;i++){
  unsigned m=0;
  for(int j=0;j<n;j++){int q=labels[i*n+j]; assert(q>=0&&q<=b);m|=(1u<<q);}
  ids[i]=loc[m];assert(ids[i]>=0);
 }
}
API void showspace(int t,unsigned* ms){copy(masks[t].begin(),masks[t].end(),ms);}
API void release(){masks.clear();vector<int>().swap(loc);}
// For the forward recurrence read inputs at degree j-1. For the backward
// recurrence add the image under the derivative from degree j+1.
template<bool up> void applylevel(int j, int a,const vector<word>& src,vector<word>&dst){
 auto &m=masks[j];
 for(size_t i=0;i<m.size();i++){
  unsigned q=m[i];
  accu z={};
  unsigned choices=up?(q & ~(q<<1)&~1u):(q&~(q>>1)&~(1u<<b));
  while(choices){
   int d=countr_zero(choices);
   auto &v=src[loc[q^(3u<<(up?d-1:d))]];
   int mult=up?b-d+1:d+1;
   for(int j=0;j<chunk;j++)z[j]+=mult*v[j];
   choices&=choices-1;
  }
  auto &w=dst[i];
  if constexpr(up){
   for(int j=0;j<chunk;j++)w[j]=uint32_t(z[j]%p)*a%p;
  } else {
   for(int j=0;j<chunk;j++)w[j]=(w[j]+z[j])%p;
  }
 }
}
API void complete(int t,int r,int nr,int*index,const elt* seed,elt* obstruction,elt* low){
 // G from rows indexed by 'index' in degree t-1, check D low + G = 0.
 int a=t-1,top=c-n*(n-1)/2,h=c-2*a;
 assert(h<=1);
 vector<vector<word>> A(top+1);
 for(int j=a;j<=top;j++)A[j].resize(masks[j].size());
 for(int start=0;start<r;start+=chunk){
  int w=min(chunk,r-start);
  fill(A[a].begin(),A[a].end(),word{});
  for(int j=0;j<nr;j++)copy_n(seed+j*r+start,w,A[a][index[j]].begin());
  for(int j=a+1;j<=top;j++)applylevel<true>(j,inv((j-a)*(h-(j-a)-1)),A[j-1],A[j]);
  for(int j=top-1;j>=a;j--)applylevel<false>(j,1,A[j+1],A[j]);
  if(obstruction)for(int j=0;j<(int)A[a].size();j++)
   copy_n(A[a][j].begin(),w,obstruction+j*r+start);
  if(low)for(int j=0;j<(int)A[t].size();j++)copy_n(A[t][j].begin(),w,low+j*r+start);
 }
}
