// The independent small-center parameters are square-zero.
// Bits of a mask record which of the labelled inner centers were used.
#include <algorithm>
#include <vector>
#include <bit>
#include <cassert>
#include <cstdint>
using namespace std;
using i64 = int64_t;
constexpr int p=65521, order=3;
static inline int red(i64 z){return int((z%p+p)%p);}
static int pw(int x,int a){
    int y=1;
    for(;a;a>>=1,x=red(i64(x)*x)) if(a&1)y=red(i64(y)*x);
    return y;
}
struct Jet {
    int a[order][8]={};
    static Jet one(){Jet e; e.a[0][0]=1;return e;}
    Jet operator*(const Jet& b) const {
        Jet c;
        for(int t=0;t<order;t++)for(int m=0;m<8;m++){
            i64 s=0;
            for(int r=0;r<=t;r++){
                int h=m;
                for(;;){
                    s+=i64(a[r][h])*b.a[t-r][m^h];
                    if(!h)break;
                    h=(h-1)&m;
                }
            }
            c.a[t][m]=int(s%p);
        }
        return c;
    }
};
struct Sample {
    int power[6][20];Jet term[6][4];
    Sample(const int* x,int l){
        Jet unit=Jet::one();
        for(int i=0;i<3;i++)for(int j=3;j<6;j++){
            // (1-eps*x_i/x_j)^(-10/3)
            Jet z=Jet::one();
            int b=red(i64(x[i])*pw(x[j],p-2));
            z.a[1][0]=red(i64(10)*b*pw(3,p-2));
            z.a[2][0]=red(i64(65)*red(i64(b)*b)*pw(9,p-2));
            unit=unit*z;
        }
        for(int i=0;i<6;i++){
            power[i][0]=1;
            for(int a=1;a<20;a++)power[i][a]=red(i64(x[i])*power[i][a-1]);
            Jet g=Jet::one(),c,d;
            for(int j=0;j<6;j++)if(i!=j){
                Jet a;
                if((i<3)==(j<3))a.a[0][0]=red(x[i]-x[j]);
                else {a.a[i<3][0]=x[i];a.a[j<3][0]=red(-x[j]);}
                g=g*a;
            }
            if(i<3){
                // c=eps*C(eps*x_i), d=eps^2*D(eps*x_i).
                c.a[1][0]=x[15];c.a[2][0]=red(i64(x[i])*x[16]);d.a[2][0]=x[16];
                for(int a=0;a<l;a++){
                    int u=pw(red(x[6+a]-x[i]),p-2);
                    c.a[0][1<<a]=u;
                    d.a[0][1<<a]=red(i64(u)*u);
                }
            }else{
                c.a[0][0]=x[2*i+3];d.a[0][0]=x[2*i+4];
                int inv=pw(x[i],p-2);
                for(int a=0;a<l;a++){
                    int u=inv;
                    for(int t=0;t<order;t++){
                        c.a[t][1<<a]=red(-u);
                        d.a[t][1<<a]=red(i64(t+1)*u*inv);
                        u=red(i64(u)*red(i64(inv)*x[6+a]));
                    }
                }
            }
            term[i][0]=Jet::one();term[i][1]=g*c;
            term[i][2]=g*g*d;term[i][3]=term[i][1]*term[i][1];
            if(!i)for(auto& v:term[i])v=v*unit;
        }
    }
};
extern "C" __declspec(dllexport) void jet_rows(int l,int samples,const int* pts,
        int n,const int* lab,int* out){
    assert(l==2||l==3);
    const int* u=lab;
    struct Index {int pos,deg,iv;};
    vector<Index> active[64];
    for(int a=0;a<n;a++){
        const int* b=lab+6*(a+1);
        int h=1;
        for(int i=0;i<6;i++){
            int r=1;for(int j=0;j<i;j++)if(u[i]==u[j]&&b[i]==b[j])r++;
            h*=r;
            assert(b[i]>=0&&b[i]<20);
        }
        int iv=pw(h,p-2);
        for(unsigned m=0;m<64;m++)if(popcount(m)==3){
            int r=-5;
            for(int i=0;i<6;i++)if((m>>i)&1)r+=min(2,u[i])+b[i];
            assert(r>=0);
            if(r<order)active[m].push_back({a,r,iv});
        }
    }
    for(int t=0;t<samples;t++){
        Sample S(pts+17*t,l);
        int f[6]={0,1,2,3,4,5};
        do {
            Jet q=Jet::one();
            int sel=0;
            for(int i=0;i<6;i++){
                q=q*S.term[f[i]][u[i]];
                if(f[i]<3)sel+=1<<i;
            }
            int mask=(1<<l)-1;
            if(!(q.a[0][mask]||q.a[1][mask]||q.a[2][mask]))continue;
            for(auto [a,r,iv]:active[sel]){
                const int* b=lab+6*(a+1);
                i64 v=iv;
                for(int i=0;i<6;i++)v=v*S.power[f[i]][b[i]]%p;
                for(int k=r;k<order;k++){
                    int& w=out[(k*samples+t)*n+a];
                    w=red(w+v*q.a[k-r][mask]);
                }
            }
        }while(next_permutation(f,f+6));
    }
}
