#include <cstdint>
#include <utility>
#include <array>
#include <cstring>
#include <vector>
#include <algorithm>
using namespace std;
using i64 = int64_t;
static int bit[256], between[256][8];
struct Init { Init(){
 for(int i=1;i<256;i++)bit[i]=bit[i/2]+(i&1);
 for(int i=0;i<256;i++)for(int j=0;j<8;j++)between[i][j]=1-2*(bit[i>>(j+1)]&1);
} } init;
static constexpr int K=64;
static inline i64 mod(i64 a,int p){a%=p;return a<0?a+p:a;}
static void conv(const i64 *a,int n,const i64 *b,int m,i64 *c,int p){
 fill(c,c+n+m+1,0);
 for(int i=0;i<=n;i++) for(int j=0;j<=m;j++) c[i+j]+=a[i]*b[j];
 for(int j=0;j<=m+n;j++)c[j]=mod(c[j],p);
}
// Exterior DP. Each ordinary column consumes one of k-1 exponents of each
// Vandermonde, and a row of the reduced E_m basis. The independent t power
// before multiplication by (ab)^2 is at most 2*(k-1).
using poly=array<i64,12>;
struct State {int a,b,h;};
struct Structure{
 vector<State> basis;
 vector<int> ix;
 int off[8]{};
 int s=0,n=0;
 void prep(int k){
  if(n==k-1)return;
  n=k-1;s=(1<<n);basis.clear();ix.assign(s*s*(1<<(k+2)),-1);
  for(int r=0;r<=n;r++){
   off[r]=(int)basis.size();
   for(int a=0;a<s;a++)if(bit[a]==r)for(int b=0;b<s;b++)if(bit[b]==r)
    for(int h=0;h<(1<<(k+2));h++)if(bit[h]==r){
      ix[((h*s+a)*s)+b]=(int)basis.size();
      basis.push_back({a,b,h});
    }
  }
  off[n+1]=(int)basis.size();
 }
};
static Structure st[7];
extern "C" __declspec(dllexport) void north_samples(
 int k,int q,int count,int da,int db,int ha,int F,int channels,
 const i64* targets,const i64* coeffs,const i64* aa,const i64* bb,
 i64* Z
#ifdef GAP
 ,const i64 *shifts
#endif
 ){
 const int n=k-1,h=k+2,P=2*(da+db)+2*n;
 auto &ss=st[k];ss.prep(k);int l=ss.s;
 vector<poly> dp(ss.basis.size());
 for(int batch=0;batch<count;batch++){
   const i64 *a=aa+batch*(da+1),*b=bb+batch*(db+1);
   i64 ab[2*K+2],T[4*K+3],A[5*K+5],B[5*K+5];
   conv(a,da,b,db,ab,q);int m=da+db;
   conv(ab,m,ab,m,T,q);
   conv(T,2*m,a,da,A,q);conv(T,2*m,b,db,B,q);
   // d is the target power. shift X is the sum of both Slater powers.
   i64 w[16][10][8][3]{};
   for(int d=0;d<=13;d++)for(int X=0;X<=2*(n-1);X++)for(int i=0;i<h;i++){
     int j=i<ha?d-X-i:d+1-X-i+ha;
     auto f=i<ha?A:B;
     int top=2*m+(i<ha?da:db);
     i64 g=i<ha?(F<0?1:F+1-d):d+1;
     for(int t=0;t<3;t++){
       int v=j+t-2;
       i64 c=(v>=0&&v<=top)?g*f[v]:0;
#ifdef POLE
       if(i<ha&&v+1>=0&&v+1<=top)c-=(d+1)*f[v+1];
#endif
#ifdef GAP
       auto shift=shifts+batch*14;
       for(int a1=0;a1<v&&a1<14;a1++)
         if(v-a1-1<=top)c+=(i<ha?-1:1)*shift[a1]*f[v-a1-1];
#endif
       w[d][X][i][t]=mod(c*(t==1?-2:1),q);
     }
   }
   for(int z=0;z<channels;z++)for(int pos=0;pos<k;pos++){
     const i64 *target=targets+z*k;
     int u=(int)target[pos];
     i64 weight=coeffs[z]*(1-2*(pos&1));
     memset(dp.data(),0,dp.size()*sizeof(poly));dp[0][0]=1;
     for(int r=0;r<n;r++){
       int d=(int)target[r+(r>=pos)];
       for(int s=ss.off[r];s<ss.off[r+1];s++){
         auto [x,y,H]=ss.basis[s];
         auto &src=dp[s];
         bool any=false;
         for(int j=0;j<=2*r;j++){src[j]%=q;any|=src[j]!=0;}
         if(!any)continue;
         for(int i=0;i<n;i++)if(!((x>>i)&1))
          for(int j=0;j<n;j++)if(!((y>>j)&1)){
           int ii=x+(1<<i),jj=y+(1<<j);
           int sg=between[x][i]*between[y][j];
           for(int t=0;t<h;t++)if(!((H>>t)&1)){
             auto ww=w[d][i+j][t];
             if(!(ww[0]||ww[1]||ww[2]))continue;
             int sign=sg*between[H][t];
             int h1=H+(1<<t);
             auto &dst=dp[ss.ix[(h1*l+ii)*l+jj]];
             for(int b1=0;b1<3;b1++)if(i64 c=ww[b1]*sign){
               for(int v=0;v<=2*r;v++)dst[v+b1]+=src[v]*c;
             }
           }
          }
       }
     }
     int D=(h*(h-1)*(h-2))/6;
     for(int t=0;t<D;t++){
       auto &f=dp[ss.off[n]+t];
       // Masks of occupied rows in increasing numerical order.
       for(int v=0;v<=2*n;v++){
         i64 c=(weight*(f[v]%q))%q;
         if(!c)continue;
         i64 *out=Z+((batch*14+u)*(P+1)+v)*D+t;
#ifdef POLE
         *out+=c;
#else
         for(int j=0;j<=2*m;j++)out[j*D]+=c*T[j];
#endif
       }
     }
   }
   auto out=Z+batch*14*(P+1)*(h*(h-1)*(h-2)/6);
   for(int j=0;j<14*(P+1)*(h*(h-1)*(h-2)/6);j++)out[j]=mod(out[j],q);
 }
}
// Combine Hodge minors and high t coefficients. Each query fixes holes,
// output power u and input power j, and supplies a unique answer per sample.
extern "C" __declspec(dllexport) void combine(
 int k,int q,int count,int P,int n,int size,const i64* H,const i64* Z,
 const i64* L,const i64 *req,i64* Y){
 int h=k+2;
 int D=h*(h-1)*(h-2)/6;
 for(int b=0;b<count;b++){
   auto row=L+b*n*h;
   for(int i=0;i<size;i++){
     auto v=req+i*5;
     auto a=row+v[0]*h,r=row+v[1]*h,c=row+v[2]*h;
     auto z=Z+((b*14+v[3])*(P+1)+v[4])*D;
     i64 total=0;
     for(int t=0;t<D;t++){
       int x=(int)H[4*t],y=(int)H[4*t+1],w=(int)H[4*t+2];
       if(!z[t])continue;
       i64 d=(a[x]*r[y]-a[y]*r[x])*c[w]+(a[y]*r[w]-a[w]*r[y])*c[x]+(a[w]*r[x]-a[x]*r[w])*c[y];
       total+=((d%q)*z[t])*H[4*t+3];
     }
     Y[b*size+i]=mod(total,q);
   }
 }
}
