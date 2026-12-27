// Exterior power action of L_- on sector sums n, t at flux F, prime 65521.
#include <algorithm>
#include <vector>
#include <cstdint>
#include <bit>
#include <cassert>
using namespace std;
static constexpr unsigned p=65521;
static unsigned power(unsigned a,int r){unsigned w=1;while(r){if (r&1) w=w*a%p;a=a*a%p;r>>=1;}return w;}
static int degree(unsigned b){int d=0;for(;b;b&=b-1)d+=countr_zero(b);return d;}
struct Sector {
  int F,n,L,N,W; vector<int> lo,base;
  vector<vector<unsigned>> small;
  vector<unsigned> masks;
  Sector(int f,int num):F(f),n(num),L((f+1)/2),N(1<<L),W(1+L*(L-1)/2),lo(N),base((1<<(f+1-L))*W,-100000000),small((L+1)*W){
    assert(f<=30);
    for(unsigned i=0;i<N;++i){auto& s=small[popcount(i)*W+degree(i)];lo[i]=(int)s.size();s.push_back(i);}
  }
  void build(int t) {
    masks.clear();
    for(unsigned j=0;j<(1u<<(F+1-L));++j){
      int r=n-popcount(j);
      if(r<0 || r>L)continue;
      int d=t-degree(j<<L);
      if(d<0||d>=W)continue;
      base[j*W+d]=(int)masks.size();
      for(auto a:small[r*W+d])masks.push_back((j<<L)|a);
    }
    for(int i=0;i<masks.size();i++)assert(index(masks[i])==i);
  }
  int index(unsigned b)const {return base[(b>>L)*W+degree(b&(N-1))]+lo[b&(N-1)];}
};
extern "C" __declspec(dllexport) int spin(int F,int n,int t,int d,int count,const unsigned* from,
  const uint16_t* X,int width,int m,const unsigned* dst,int* Y){
  // projected row J(v,0) for t degree vectors. d bounds the steps.
  Sector S(F,n);
  const int block=8;
  for(int s=0;s<width;s+=block){
    int w=min(block,width-s);
    S.build(t);
    vector<uint16_t>A(w*S.masks.size());
    for(int i=0;i<count;i++){
      int j=S.index(from[i]);assert(S.masks[j]==from[i]);copy_n(X+i*width+s,w,A.data()+w*j);
    }
    for(int r=0;r<=d;r++){
      if(r){
        // the base array keeps previous-degree addresses by high mask and low degree.
        S.build(t+r);
        vector<uint16_t>B(w*S.masks.size());
        unsigned factor=p-power(r,p-2);
        for(int i=0;i<S.masks.size();i++){
          unsigned b=S.masks[i]; unsigned row[block]={};
          for(unsigned z=(b>>1)&~b;z;z&=z-1){
            unsigned a=z&-z;int j=S.index(b-a);assert(j>=0 && j*w<A.size());
            int c=F-countr_zero(a);
            for(int q=0;q<w;q++)row[q]+=c*A[w*j+q];
          }
          for(int q=0;q<w;q++)B[w*i+q]=row[q]%p*factor%p;
        }
        A.swap(B);
      }
      unsigned bit=1u<<(F-r);
      for(int i=0;i<m;i++)if(dst[i]&bit){
        unsigned b=dst[i]-bit;
        int j=S.index(b);
        assert(j>=0 && j<S.masks.size() && S.masks[j]==b);
        int sign=(popcount(b&(bit-1))&1)?-1:1;
        for(int q=0;q<w;q++)Y[i*width+s+q]+=sign*A[j*w+q];
      }
    }
  }
  return 0;
}