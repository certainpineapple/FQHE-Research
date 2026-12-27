// Block diagonal over F_p, no pivot swaps. Given leading pivot order.
#include <cstdint>
#include <vector>
#include <cassert>
using namespace std;
constexpr uint32_t P=65521;
static uint32_t inv(uint32_t a){
    uint32_t b=1;
    for(unsigned p=P-2;p;p>>=1,a=a*a%P)if(p&1)b=b*a%P;
    return b;
}
#ifdef _WIN32
#define API extern "C" __declspec(dllexport)
#else
#define API extern "C"
#endif
API int lu0(int n,int full,uint16_t *A,double *L,double *U){
    // Combined L and U in A, diagonal L implicit 1
    for(int k=0;k<n;k++){
        if(!A[k*full+k])return k+1;
        unsigned s=inv(A[k*full+k]);
        for(int i=k+1;i<n;i++){
            auto p=A+i*full,z=A+k*full;
            unsigned x=s*p[k]%P;
            p[k]=x;
            if(!x)continue;
            for(int j=k+1;j<n;j++)p[j]=uint16_t((p[j]+(P-x)*z[j])%P);
        }
    }
    for(int i=0;i<n;i++){
        L[i*n+i]=1;
        for(int j=0;j<i;j++){
            uint64_t x=0;
            for(int k=j;k<i;k++)x+=A[i*full+k]*unsigned(L[k*n+j]);
            L[i*n+j]=(P-x%P)%P;
        }
    }
    for(int i=n-1;i>=0;--i){
        unsigned u=inv(A[i*full+i]);U[i*n+i]=u;
        for(int j=i+1;j<n;++j){
            uint64_t x=0;
            for(int k=i+1;k<=j;++k)x+=A[i*full+k]*unsigned(U[k*n+j]);
            U[i*n+j]=((P-x%P)*u)%P;
        }
    }
    return 0;
}
API void copyreduce(int n,int w,int full,const double *B,uint16_t *A){
    for(int i=0;i<n;i++)for(int j=0;j<w;j++){
        int64_t t=int64_t(B[i*w+j]);
        A[i*full+j]=uint16_t((t%P+P)%P);
    }
}
// For X at the next level and Y behind it, accumulate selected suffixes.
// Word arithmetic is modulo 2^(32*l). Sign is handled by arithmetic shifts.
API void reverse(int nedge,const int *T,int n,int m,int r,int l,
                 int ntrans,const int*map,const uint32_t *X,uint32_t*Y){
    for(int u=0;u<ntrans;u++){
        const uint32_t *A=X+size_t(map[2*u])*n*r*l;
        uint32_t *B=Y+size_t(map[2*u+1])*m*r*l;
        for(int e=0;e<nedge;e++){
            auto *x=A+size_t(T[3*e])*r*l;
            auto *y=B+size_t(T[3*e+1])*r*l;
            int64_t c=T[3*e+2];
            for(int h=0;h<r;h++){
                int64_t s=0;
                for(int j=0;j<l;j++){
                    s+=c*x[j]+y[j];
                    y[j]=uint32_t(s);
                    s>>=32;
                }
                x+=l;y+=l;
            }
        }
    }
}


static inline unsigned hmod(double x){
    return (int64_t(x)%P+P)%P;
}
API void gather(int ne,const int *T, int n,int m,int s,int u,
                const uint16_t *X,double *Y){
    // X is (s,u), transposed, u >= m. T consists of (dst,src,factor)
    // Output transposed Y, n x m.
    for(int i=0;i<ne;i++){
        int a=T[3*i],b=T[3*i+1],c=(T[3*i+2]%int(P)+P)%P;
        const uint16_t *src=X+size_t(b)*u;
        double *dst=Y+size_t(a)*m;
        for(int k=0;k<m;k++)dst[k]+=double(src[k])*c;
    }
    for(size_t k=0;k<size_t(m)*n;k++)Y[k]=hmod(Y[k]);
}
API void normalize(int m,int n,double *A){
    for(size_t i=0;i<size_t(m)*n;++i) A[i]=hmod(A[i]);
}

