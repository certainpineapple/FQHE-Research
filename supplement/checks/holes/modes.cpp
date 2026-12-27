// Modular upper bound on homogeneous regular fields using Schur bases.
// Build with build_modes.cmd on Windows; on Linux: g++ -O3 -std=c++20 modes.cpp -o modes
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <tuple>
#include <unordered_map>
#include <vector>
#include <stdexcept>
using namespace std;
constexpr int offset=25;
constexpr int mod=65521;
using U=uint64_t;
using W=array<U,3>;
using Q=array<int,3>;
using I=uint32_t;
struct Term{ I k; int v; };
struct Small{I k; uint16_t v;};
using Vec=vector<Term>;
inline U bit(int t){return U(1)<<(offset+t);}
inline U vac(int t){return bit(t)-1;}
inline int parity(U a){return (popcount(a)&1)?-1:1;}
inline int val(int64_t x){int y=int(x%mod);return y<0?y+mod:y;}
int inv(int u){
 int g=1;
 for(int k=mod-2;k;k>>=1,u=int(int64_t(u)*u%mod))if(k&1)g=int(int64_t(g)*u%mod);
 return g;
}
int wt(const Q &q){int d=0;for(int i=0;i<3;i++)d+=q[i]*(q[i]-1)/2+(2-i)*q[i];return d;}
int R(const Q&q){return q[1]+2*q[2];}
Q charge(const W&w){return Q{popcount(w[0])-offset,popcount(w[1])-offset,popcount(w[2])-offset};}
void parts(int q,int d,int lim,U w,vector<U>&out){
 if(!d){out.push_back(w);return;}
 for(int k=1;k<=min(d,lim);k++)parts(q-1,d-k,k,w^bit(q-1)^bit(q-1+k),out);
}
map<pair<int,int>,vector<U>> cacheP;
const vector<U>& words(int q,int d){
 auto &v=cacheP[{q,d}];if(v.empty())parts(q,d,d,vac(q),v);return v;
}
int minwt(int h){
 int d=1000000;
 for(int a=-5;a<=h+3;a++)for(int b=-5;b<=h+3;b++)d=min(d,wt({a,b,h-a-b}));
 return d;
}
vector<W> basis(int h,int e){
 const int energy=minwt(h)+e;
 vector<W> v;
 for(int i=-10;i<=h+10;i++)for(int j=-10;j<=h+10;j++){
  int k=h-i-j;int g=energy-wt({i,j,k});
  if(g<0)continue;
  for(int a=0;a<=g;a++)for(int b=0;b<=g-a;b++){
   auto &x=words(i,a),&y=words(j,b),&z=words(k,g-a-b);
   for(auto p:x)for(auto q:y)for(auto r:z)v.push_back({p,q,r});
  }
 }
 sort(v.begin(),v.end(),[](W a,W b){
  Q x=charge(a),y=charge(b);
  if(R(x)!=R(y))return R(x)>R(y);
  if(x[1]!=y[1])return x[1]>y[1];
  return a>b;
 });
 return v;
}
struct Key{W w;int s;bool operator==(const Key&z)const{return w==z.w&&s==z.s;}};
struct Hash{
 size_t operator()(const Key&v)const{
  U y=0x9e3779b97f4a7c15ULL+v.s;
  for(U x:v.w){y=(y^(x+0x517cc1b727220a95ULL))*0xc6a4a7935bd1e995ULL;y^=y>>29;}
  return size_t(y);
 }
};
template<class F>
inline void moveP(W w,int d,int c,const F&f){
 for(int l=0;l<3;l++){
  U a=w[l];U avail=a&~(a>>d);
  while(avail){
   int j=countr_zero(avail);
   U x=U(1)<<j,y=x<<d;
   int m=c*parity(a&((y-1)^(x+x-1)));
   w[l]=a^x^y;f(w,m);w[l]=a;
   avail&=avail-1;
  }
 }
}
struct Matrix {
 unordered_map<Key,I,Hash> index;
 vector<Vec> rows;
 vector<W> input;
 size_t nnz=0;
 explicit Matrix(vector<W> in):input(std::move(in)){
  if(input.size()>=600000)throw runtime_error("Use bigger indices");
  index.reserve(input.size()*3);
  for(I j=0;j<input.size();j++)col(j,input[j]);
  index.clear();index.rehash(0);
 }
 void col(I id,W w){
  Vec v;
  auto push=[&](int s,W y,int m){
   if(!m)return;
   auto it=index.try_emplace({y,s},I(rows.size()));
   if(it.second)rows.emplace_back();
   v.push_back({it.first->second,m});
  };
  for(int i=0;i<3;i++){
   U holes=(~w[i])&vac(0);
   int c=1;for(int u=0;u<i;u++)if((popcount(w[u])-offset)%2)c=-c;
   while(holes){
    int t=countr_zero(holes),j=t-offset;
    W y=w;y[i]|=bit(j);holes&=holes-1;
    int sign=c*parity(w[i]>>(t+1));
    int a=i==0?1:(i==1?j:j*(j-1));
    int s=i-j;
    push(s,y,sign*a);
    if(!i)continue;
    for(int k=1;k<s;k++){
     int cf=i==1?2:2*(2*j+k-1);
     if(cf)moveP(y,k,sign*cf,[&](W r,int d){push(s-k,r,d);});
     if(i==2)for(int l=1;l<=k&&l+k<s;l++)
      moveP(y,k,sign*(l==k?4:8),[&](W r,int d){
       moveP(r,l,d,[&](W p,int a){push(s-k-l,p,a);});
      });
    }
   }
  }
  sort(v.begin(),v.end(),[](Term a,Term b){return a.k<b.k;});
  for(size_t j=0;j<v.size();){
   I i=v[j].k;int r=0;
   while(j<v.size()&&v[j].k==i)r+=v[j++].v;
   if(r){rows[i].push_back({id,r});nnz++;}
  }
 }
};
struct Elim {
 vector<vector<Small>> piv;
 vector<int64_t>d;
 vector<uint64_t> flags;
 size_t used=0,work=0;
 explicit Elim(int n):piv(n),d(n),flags((n+63)/64){}
 inline void put(I k,int64_t v){flags[k/64]|=U(1)<<(k%64);d[k]+=v;}
 void row(const Vec&v){
  if(v.empty())return;
  for(auto a:v)put(a.k,a.v);
  int f0=0;
  vector<Small>*dst=nullptr;
  for(int i=v[0].k/64;i<int(flags.size());i++){
   while(flags[i]){
    I j=I(64*i+countr_zero(flags[i]));
    flags[i]&=flags[i]-1;
    int x=val(d[j]);d[j]=0;
    if(!x)continue;
    if(dst){dst->push_back({j,uint16_t(int64_t(x)*f0%mod)});continue;}
    if(!piv[j].empty()){
     work+=piv[j].size();
     for(unsigned k=1;k<piv[j].size();k++){
      auto a=piv[j][k];
      put(a.k,-int64_t(a.v)*x);
     }
    }else{
     dst=&piv[j];f0=inv(x);
     dst->push_back({j,1});
    }
   }
  }
  if(dst){dst->shrink_to_fit();used+=dst->size();}
  if(used>65000000)throw runtime_error("memory limit");
 }
};
double timer(){static auto begin=chrono::steady_clock::now();return chrono::duration<double>(chrono::steady_clock::now()-begin).count();}
int reorder=0;
void run(int h,int e){
 double start=timer();
 Matrix A(basis(h,e));
 int n=int(A.input.size());
 printf("h=%d e=%d n=%d rows=%zu nz=%zu build=%.2f ",h,e,n,A.rows.size(),A.nnz,timer()-start);fflush(stdout);
 if(reorder){
   vector<int> cnt(n),ord(n),rev(n);
   for(auto &v:A.rows)for(auto u:v)cnt[u.k]++;
   iota(ord.begin(),ord.end(),0);
   if(reorder==1)stable_sort(ord.begin(),ord.end(),[&](int a,int b){return cnt[a]<cnt[b];});
   if(reorder==2)reverse(ord.begin(),ord.end());
   if(reorder==3){reverse(ord.begin(),ord.end());stable_sort(ord.begin(),ord.end(),[&](int a,int b){return cnt[a]<cnt[b];});}
   if(reorder==4){stable_sort(ord.begin(),ord.end(),[&](int a,int b){auto x=charge(A.input[a]),y=charge(A.input[b]);if(x==y)return cnt[a]<cnt[b];return a<b;});}
   auto copy=A.input;
   for(int j=0;j<n;j++){rev[ord[j]]=j;A.input[j]=copy[ord[j]];}
   for(auto &v:A.rows){for(auto &u:v)u.k=rev[u.k];sort(v.begin(),v.end(),[](Term a,Term b){return a.k<b.k;});}
 }
 stable_sort(A.rows.begin(),A.rows.end(),[](const Vec&a,const Vec&b){return a.size()<b.size();});
 Elim G(n);
 for(auto &r:A.rows)G.row(r);
 int dim=0;
 map<pair<int,int>,int> C;
 for(int j=0;j<n;j++)if(G.piv[j].empty()){
  Q q=charge(A.input[j]);C[{q[0],q[0]+q[1]}]++;dim++;
 }
 printf("rank=%d dim=%d pivterms=%zu ops=%zu time=%.2f",n-dim,dim,G.used,G.work,timer()-start);
 if(reorder==0||reorder==4)for(auto [q,c]:C)printf(" %d,%d:%d",q.first,q.second,c);
 puts("");fflush(stdout);
}
int main(int argc,char**argv){
 if(argc<3)return 1;
 int h=atoi(argv[1]),e=atoi(argv[2]),end=argc>3?atoi(argv[3]):e;
 if(argc>4)reorder=atoi(argv[4]);
 if(h>9||h<0||e<0||end>14)return 2;
 try{for(int j=e;j<=end;j++)run(h,j);}
 catch(const exception&e){fprintf(stderr,"%s\n",e.what());return 3;}
 return 0;
}

