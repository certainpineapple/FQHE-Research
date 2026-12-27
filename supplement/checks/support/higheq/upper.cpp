// Sparse elimination of the translation equations in ascending Slater order.
// All moduli are primes below 2^23. A pivot contributes at most once to each cell.
#include <algorithm>
#include <cstdint>
#include <vector>
#include <cassert>
#include <utility>
using namespace std;
using i64=int64_t;
#ifdef _WIN32
#define API extern "C" __declspec(dllexport)
#else
#define API extern "C"
#endif
int invert(int a,int p) {
  i64 x=1;
  for (int b=p-2;b;b>>=1) { if(b&1) x=x*a%p; a=(i64)a*a%p; }
  return (int)x;
}
using row=vector<pair<int,int>>;
static vector<row> U;
API int reduce_mod(int n, int nr, const int* line, const int* col, const int* val, int p, int* freecol) {
  U.clear(); U.resize(n);
  vector<int> heap;vector<uint8_t> in(n,0);vector<i64> a(n,0);
  for (int i=0;i<nr;i++) {
    for (int l=line[i];l<line[i+1];l++) {
      int j=col[l]; if(!in[j]){heap.push_back(j);in[j]=1;} a[j]+=val[l];
    }
    make_heap(heap.begin(),heap.end());
    while(!heap.empty()){
      pop_heap(heap.begin(),heap.end());
      int j=heap.back();heap.pop_back();in[j]=0;
      int v=(int)(a[j]%p);a[j]=0;
      if(!v)continue;
      if(U[j].empty()){
        int neginv=p-invert(v,p); U[j].emplace_back(j,0);
        for(int b:heap){
          int w=(int)((a[b]%p)*neginv%p);
          if(w)U[j].emplace_back(b,w);
          a[b]=0;in[b]=0;
        }
        heap.clear();break;
      }
      for (size_t h=1;h<U[j].size();h++){
        auto [b,c]=U[j][h]; a[b]+=(i64)c*v;
        if(!in[b]){heap.push_back(b);in[b]=1;push_heap(heap.begin(),heap.end());}
      }
    }
  }
  int d=0;
  for(int j=0;j<n;j++)if(U[j].empty())freecol[d++]=j;
  return d;
}
API void solve_mod(int d, int p, int* out) {
  int r=0;
  vector<i64> accum(d);
  for(int i=0;i<(int)U.size();i++){
    int* x=out+i*d;
    if(U[i].empty()){fill(x,x+d,0); x[r++]=1;continue;}
    fill(accum.begin(),accum.end(),0);
    for(size_t j=1;j<U[i].size();j++){
      auto [b,v]=U[i][j];
      const int* t=out+b*d;
      for(int l=0;l<d;l++)accum[l]+=(i64)t[l]*v;
    }
    for(int l=0;l<d;l++)x[l]=(int)(accum[l]%p);
  }
  U.clear();
}
