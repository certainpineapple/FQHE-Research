// Same exact modular certificate as jets.cpp. Tabulate adjacent layers,
// indexed by two used subsets and the required sum of the third subset.
#include <array>
#include <vector>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <cmath>
using namespace std;
using U=uint32_t;
using W=uint16_t;
using I=int64_t;
constexpr int P=65521, MAX=13, M=1<<MAX, SM=MAX*MAX;
int n, first_, full, d[MAX], r[MAX];
int popc[M], sumd[M], sumx[M], where[M], at_sum[M];
int wgt[MAX][MAX];
U left_mask[MAX][MAX];
vector<int> all[MAX+1], groups[MAX+1][SM];
struct Layer {
    vector<W> data;
    vector<U> off;
    int len;
    void init(int h){
        const auto& v=all[h];
        len=(int)v.size();
        off.resize(len*len);
        U cnt=0;
        int target=h*first_+h*(h-1)/2;
        for(int rows:v)for(int a:v){
            off[where[rows]*len+where[a]]=cnt;
            int s=target-sumd[rows]-sumx[a];
            if(0<=s&&s<SM)cnt+=(U)groups[h][s].size();
        }
        data.resize(cnt);
    }
    W& get(int R,int A,int B){
        U id=off[where[R]*len+where[A]]+at_sum[B];
        return data[id];
    }
    void eval(int h,const Layer& prev){
        const auto &v=all[h];
        int t=h*first_+h*(h-1)/2;
        for(int R:v){
            const int p=where[R]*len;
            int offsets[MAX];
            for(int row=R;row;row&=row-1){
                int j=countr_zero((U)row);
                offsets[j]=where[R^(1<<j)]*prev.len;
            }
            for(int A:v){
                int s=t-sumd[R]-sumx[A];
                if(s<0||s>=SM)continue;
                const auto& Bs=groups[h][s];
                U base=off[p+where[A]];
                for(int B:Bs){
                    if(A>B){
                        data[base+at_sum[B]]=get(R,B,A);
                        continue;
                    }
                    I sum=0;
                    for(int row=R;row;row&=row-1){
                        const int j=countr_zero((U)row);
                        const int shift=first_+h-1-d[j];
                        const int mag=wgt[h-1][j];
                        if(!mag)continue;
                        int acc=0;
                        for(U a=U(A)&left_mask[h-1][j];a;a&=a-1){
                            const U x=a&-a;
                            const U y=1u<<(shift-countr_zero(a));
                            if(!(B&y))continue;
                            const int sign=(popc[A&(x-1)]+popc[B&(y-1)])&1;
                            U id=prev.off[offsets[j]+where[A^x]]+at_sum[B^y];
                            int z=prev.data[id];
                            acc+=sign?-z:z;
                        }
                        sum+=I(acc)*((popc[R&((1<<j)-1)]+h-1)&1?-mag:mag);
                    }
                    sum%=P;if(sum<0)sum+=P;
                    data[base+at_sum[B]]=W(sum);
                }
            }
        }
    }
};

int cert(int k,int width){
    n=k;first_=width-k;
    int taken=0,goal=n*first_-n*(n-1)/2;
    for(int s=-2;s<k && taken<k;s++)
        for(int j=0;j<3 && taken<k;j++)if(s+j>=0){
            d[taken]=s;r[taken]=j;goal-=s;taken++;
        }
    assert(taken==k&&goal>=0);
    d[n-1]+=goal;
    if(k==2){d[0]=-1;r[0]=1;d[1]=0;r[1]=0;}
    full=(1<<n)-1;
    for(auto &v:all)v.clear();
    for(auto &row:groups)for(auto &v:row)v.clear();
    for(int a=0;a<=full;a++){
        const int h=popc[a]=popcount((U)a);
        if(a){
            const int b=a&(a-1), j=countr_zero((U)a);
            sumd[a]=sumd[b]+d[j];sumx[a]=sumx[b]+j;
        }
        where[a]=(int)all[h].size();
        all[h].push_back(a);
        auto &g=groups[h][sumx[a]];
        at_sum[a]=(int)g.size();
        g.push_back(a);
    }
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        left_mask[i][j]=0;
        const int t=first_+i-d[j];
        int f=1;
        for(int z=0;z<r[j];z++)f*=t-z;
        wgt[i][j]=f;
        for(int a=max(0,t-n+1);a<=min(n-1,t);a++)
            left_mask[i][j]|=1u<<a;
    }
    Layer seed;
    seed.init(0);seed.get(0,0,0)=1;
    for(int i=1;i<=n;i++){
        Layer next;
        next.init(i);next.eval(i,seed);
        seed=std::move(next);
    }
    int ans=seed.get(full,full,full);
    printf("k=%d L=%d last=(%d,%d) coefficient=%d mod %d\n",
            k,width,d[n-1],r[n-1],ans,P);fflush(stdout);
    return ans;
}
int main(int argc,char**argv){
    const int end=argc>1?atoi(argv[1]):13;
    const int begin=argc>2?atoi(argv[2]):2;
    if(begin<2||end>MAX)return 2;
    for(int i=2;i<=256;i++)assert(P%i);
    for(int k=begin;k<=end;k++){
        int w=(5*k-6+2)/3;
        if(!cert(k,max(w,k)))return 1;
    }
}
