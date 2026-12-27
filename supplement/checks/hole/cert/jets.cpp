// The independent small-center parameters are square-zero.
// Bits of a mask record which of the labelled inner centers were used.
#include <algorithm>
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
    int power[5][20];Jet term[5][4];
    Sample(const int* x,int l){
        Jet unit=Jet::one();
        for(int i=0;i<3;i++)for(int j=3;j<5;j++){
            // (1-eps*x_i/x_j)^(-10/3)
            Jet z=Jet::one();
            int b=red(i64(x[i])*pw(x[j],p-2));
            z.a[1][0]=red(i64(10)*b*pw(3,p-2));
            z.a[2][0]=red(i64(65)*red(i64(b)*b)*pw(9,p-2));
            unit=unit*z;
        }
        for(int i=0;i<5;i++){
            power[i][0]=1;
            for(int a=1;a<20;a++)power[i][a]=red(i64(x[i])*power[i][a-1]);
            Jet g=Jet::one(),c,d;
            for(int j=0;j<5;j++)if(i!=j){
                Jet a;
                if((i<3)==(j<3))a.a[0][0]=red(x[i]-x[j]);
                else {a.a[i<3][0]=x[i];a.a[j<3][0]=red(-x[j]);}
                g=g*a;
            }
            if(i<3){
                // c=eps*C(eps*x_i), d=eps^2*D(eps*x_i).
                c.a[1][0]=x[12];c.a[2][0]=red(i64(x[i])*x[13]);d.a[2][0]=x[13];
                for(int a=0;a<l;a++){
                    int u=pw(red(x[5+a]-x[i]),p-2);
                    c.a[0][1<<a]=u;
                    d.a[0][1<<a]=red(i64(u)*u);
                }
            }else{
                c.a[0][0]=x[2*i+2];d.a[0][0]=x[2*i+3];
                int inv=pw(x[i],p-2);
                for(int a=0;a<l;a++){
                    int u=inv;
                    for(int t=0;t<order;t++){
                        c.a[t][1<<a]=red(-u);
                        d.a[t][1<<a]=red(i64(t+1)*u*inv);
                        u=red(i64(u)*red(i64(inv)*x[5+a]));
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
    int h=1;
    for(int i=0;i<5;i++){
        int r=1;for(int j=0;j<i;j++)if(u[i]==u[j])r++;
        h*=r;
    }
    int iv=pw(h,p-2);
    for(int t=0;t<samples;t++){
        Sample S(pts+14*t,l);
        int f[5]={0,1,2,3,4};
        do {
            Jet q;q.a[0][0]=iv;
            int start=-5;
            for(int i=0;i<5;i++){
                q=q*S.term[f[i]][u[i]];
                if(f[i]<3)start+=min(2,u[i]);
            }
            int mask=(1<<l)-1;
            if(!(q.a[0][mask]||q.a[1][mask]||q.a[2][mask]))continue;
            for(int a=0;a<n;a++){
                const int* b=lab+5*(a+1);
                int r=start;
                for(int i=0;i<5;i++)if(f[i]<3)r+=b[i];
                assert(r>=0);
                if(r>=order)continue;
                int v=1;
                for(int i=0;i<5;i++){
                    assert(0<=b[i]&&b[i]<20);
                    v=red(i64(v)*S.power[f[i]][b[i]]);
                }
                for(int k=r;k<order;k++){
                    int& w=out[(k*samples+t)*n+a];
                    w=red(w+i64(v)*q.a[k-r][mask]);
                }
            }
        }while(next_permutation(f,f+5));
    }
}
