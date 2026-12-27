// Exact modular extension. The identities assume the prime 65521.
#include <immintrin.h>
#include <cstdint>
#include <vector>
#include <algorithm>
using W=uint16_t;
using J=int32_t;
using U=uint64_t;
using D=uint32_t;
constexpr J P=65521;
static J inverse(J a){
    U b=1;
    for(J z=P-2;z;z>>=1) {
        if(z&1)b=b*a%P;
        a=U(a)*a%P;
    }
    return J(b);
}
static inline D fold(D a){return (a&65535u)+15u*(a>>16);}
static inline __m256i fold8(__m256i a){
    auto lo=_mm256_and_si256(a,_mm256_set1_epi32(65535));
    auto hi=_mm256_srli_epi32(a,16);
    return _mm256_add_epi32(lo,_mm256_sub_epi32(_mm256_slli_epi32(hi,4),hi));
}
extern "C" __declspec(dllexport)
int extend(J cols, J total, J used, W* pivots, J* pos, J* lead, J nr, const W* input){
    if(cols<=0||cols>1000000||used>total)return -1;
    std::vector<D> row(cols);
    for(int i=0;i<nr && used<total;i++){
        std::copy_n(input+U(i)*cols,cols,row.begin());
        int budget=4000;
        for(int j=cols-1;j>=0;j--){
            J a=J(row[j]%P);
            if(!a)continue;
            J ix=pos[j];
            if(ix<0){
                W* out=pivots+U(used)*cols;
                pos[j]=used;
                lead[used]=j;
                J b=inverse(a);
                for(int l=0;l<=j;l++)out[l]=W(row[l]%P*D(b)%P);
                if(out[j]!=1)return -2;
                used++;
                break;
            }
            if(ix>=used)return -3;
            const W* p=pivots+U(ix)*cols;
            D b=P-a;
            if(!budget){
                for(int l=0;l<j;l++)row[l]=fold(row[l]);
                budget=4000;
            }
            auto B=_mm256_set1_epi32(b);
            int l=0;
            for(;l+8<=j;l+=8){
                auto X=_mm256_loadu_si256((const __m256i*)(row.data()+l));
                auto T=_mm256_cvtepu16_epi32(_mm_loadu_si128((const __m128i*)(p+l)));
                auto V=_mm256_mullo_epi32(T,B);
                X=_mm256_add_epi32(X,fold8(V));
                _mm256_storeu_si256((__m256i*)(row.data()+l),X);
            }
            for(;l<j;l++)row[l]+=fold(D(p[l])*b);
            budget--;
        }
    }
    return used;
}
// The first 'base' pivots arise from products of shorter input rows
// by a monomial. Map the shorter column set into the current set on use.
extern "C" __declspec(dllexport)
int compact(J cols,J total,J used,J base, const W** vals,const J** target,
            const J* lengths, W* extra,J* pos,J* lead,J nr,const W* input){
    if(cols<=0||cols>1000000||used<base||used>total)return -1;
    std::vector<U> row(cols);
    for(int i=0;i<nr && used<total;i++){
        std::copy_n(input+U(i)*cols,cols,row.begin());
        for(int j=cols-1;j>=0;j--){
            J a=J(row[j]%P);
            if(!a)continue;
            J ix=pos[j];
            if(ix<0){
                W* out=extra+U(used-base)*cols;
                pos[j]=used;
                lead[used]=j;
                J b=inverse(a);
                for(int l=0;l<=j;l++)out[l]=W(row[l]%P*b%P);
                if(out[j]!=1)return -2;
                used++;
                break;
            }
            if(ix>=used)return -3;
            U b=P-a;
            if(ix>=base){
                const W* p=extra+U(ix-base)*cols;
                for(int l=0;l<j;l++)row[l]+=p[l]*b;
            }else{
                const W* p=vals[ix];
                const J* dest=target[ix];
                const int n=lengths[ix]-1;
                for(int l=0;l<n;l++)row[dest[l]]+=p[l]*b;
            }
        }
    }
    return used;
}
