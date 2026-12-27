// Exact coefficient rank of the restrictions of order-two Jain determinants.
// Compile with a C++20 compiler, no external libraries.
#include <algorithm>
#include <array>
#include <string>
#include <bit>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
using Mask=uint64_t;
using State=tuple<Mask,Mask,Mask>;
constexpr int P=65521;
int power(int a,int n){
    int x=1;
    for(;n;n/=2,a=int(1LL*a*a%P)) if(n%2)x=int(1LL*x*a%P);
    return x;
}
struct Basis {
    map<State,int> index;
    map<int,vector<int>> piv;
    int id(State s){
        return index.emplace(s,(int)index.size()).first->second;
    }
    void add(vector<int> v) {
        for(int j=0;j<(int)v.size();++j) if(v[j]){
            auto it=piv.find(j);
            if(it==piv.end()){
                int inv=power(v[j],P-2);
                for(int k=j;k<(int)v.size();++k)v[k]=int(1LL*v[k]*inv%P);
                piv.emplace(j,move(v)); return;
            }
            const auto &u=it->second;
            int a=P-v[j];
            for(int k=j;k<(int)v.size();++k)v[k]=int((v[k]+1LL*a*u[k])%P);
        }
    }
};
struct Edge { int src,dst,val; };
// A block records the increment over the lowest three input levels and
// the parity of moving these levels past the ones already used.
struct Triple{
    int e,sign; Mask mask; array<int,3> v;
};
vector<Triple> choices(Mask m, const vector<int>& d,int i,int B){
    vector<Triple> out; int n=(int)d.size();
    for(int a=0;a<min(n,i+3*B+6);++a)if(!(m>>a&1))
    for(int b=a+1;b<min(n,i+3*B+6);++b)if(!(m>>b&1))
    for(int c=b+1;c<min(n,i+3*B+6);++c)if(!(m>>c&1)){
        int e=d[a]+d[b]+d[c]-d[i]-d[i+1]-d[i+2];
        if(e>B)break;
        int sz=popcount(m>>a)+popcount(m>>b)+popcount(m>>c);
        out.push_back({e,sz&1,m|(Mask(1)<<a)|(Mask(1)<<b)|(Mask(1)<<c),{a,b,c}});
    }
    return out;
}
int triple(const Triple &a,const Triple &b,const Triple &j, const vector<int>& d,const vector<int>&r) {
    // Order six of the internal double Vandermonde must fall to three.
    if(r[j.v[0]]+r[j.v[1]]+r[j.v[2]]<3)return 0;
    static const int perms[][3]={{0,1,2},{2,1,0},{1,2,0},{1,0,2},{2,0,1},{0,2,1}};
    long long total=0;
    for(int u=0;u<6;++u)for(int v=0;v<6;++v){
        int x[3];long long val=((u+v+a.sign+b.sign+j.sign)&1)?-1:1;
        for(int h=0;h<3;++h){
            int z=j.v[h]; x[h]=d[z]+a.v[perms[u][h]]+b.v[perms[v][h]];
            for(int t=0;t<r[z];++t)val=val*(x[h]-d[z]-t)%P;
        }
        total+=val*(x[1]-x[0])*(x[2]-x[0])*(x[2]-x[1]);
    }
    return (total%P+P)%P;
}


int main(int argc,char** argv){
    if(argc!=6){cerr<<"usage: certificate k bandwidth number_of_triples linear excess_to_export\n";return 1;}
    int n=atoi(argv[1]),B=atoi(argv[2]),low=-2, blocks=atoi(argv[3]);
    vector<int> regular;for(int j=0;j<n;++j)regular.push_back(j);
    assert(n>0 && B>=0 && n+3*B+3<=60 && blocks>=0 && 3*blocks<=n);
    for(int p=2;p*p<=P;++p)assert(P%p);
    vector<int> d,r;
    for(int j=low;(int)d.size()<n+3*B;++j)
        for(int t=0;t<=2;++t)if(j+t>=0){d.push_back(j);r.push_back(t);}
    vector<Basis> U(B+1);
    U[0].id({0,0,0}); U[0].add({1});
    cerr<<"k="<<n<<" triples="<<blocks<<" bandwidth="<<B<<" prime="<<P<<endl;
    for(int i=0;i<n;++i){
        vector<Basis> V(B+1);
        vector<vector<vector<Edge>>> T(B+1,vector<vector<Edge>>(B+1));
        for(int e=0;e<=B;++e)
        for(auto const& [s,src]:U[e].index){
            auto [A,C,R]=s;
            int flag=R>>60; R &= (1ULL<<60)-1;
            if(i<3*blocks){
                auto L=choices(A,regular,i,B),M=choices(C,regular,i,B),N=choices(R,d,i,B);
                for(auto const&a:L)for(auto const&b:M)for(auto const&j:N){
                    int f=e+a.e+b.e+j.e;
                    if(f>B)continue;
                    assert(f>=0);
                    int c=triple(a,b,j,d,r);
                    if(!c)continue;
                    T[e][f].push_back({src,V[f].id({min(a.mask,b.mask),max(a.mask,b.mask),j.mask}),c});
                }
                continue;
            }
            for(int a=0;a<n;++a)if(!(A>>a&1))
            for(int b=0;b<n;++b)if(!(C>>b&1))
            for(int j=0;j<(int)d.size();++j)if(!(R>>j&1)){
                int x=a+b+d[j], f=e+x-2*i-d[i];
                if(f>B)break;
                assert(f>=0);
                auto aa=A|(Mask(1)<<a),bb=C|(Mask(1)<<b);
                auto rr=R|(Mask(1)<<j);
                if(aa>bb)swap(aa,bb);
                int c=(popcount(A>>a)+popcount(C>>b)+popcount(R>>j))%2?P-1:1;
                for(int u=0;u<r[j];++u)c=int(1LL*c*(x-d[j]-u)%P);
                assert(c>=0);
                auto raw=rr; rr|=Mask(flag)<<60;
                T[e][f].push_back({src,V[f].id({aa,bb,rr}),c});
                if(atoi(argv[4])>=2 && !flag && f+2<=B)T[e][f+2].push_back({src,V[f+2].id({aa,bb,raw|(2ULL<<60)}),c});
                if(atoi(argv[4])>=2 && flag==1 && f+1<=B)T[e][f+1].push_back({src,V[f+1].id({aa,bb,raw|(3ULL<<60)}),c});
                if(atoi(argv[4]) && !flag && f<B){
                    rr|=1ULL<<60;
                    T[e][f+1].push_back({src,V[f+1].id({aa,bb,rr}),c});
                }
            }
        }
        // For fixed e,f the block output degree is fixed. Push the row
        // span through that transition and stack the spans from all e.
        for(int f=0;f<=B;++f){
            auto& target=V[f];
            for(int e=0;e<=B;++e){
                const auto& edges=T[e][f];
                if(edges.empty())continue;
                for(auto const& [pivot,u]:U[e].piv){
                    vector<int> v(target.index.size(),0);
                    for(auto [src,dst,c]:edges)
                        v[dst]=int((v[dst]+1LL*c*u[src])%P);
                    target.add(move(v));
                    if(target.index.size()==target.piv.size())break;
                }
                if(target.index.size()==target.piv.size())break;
            }
        }
        U=move(V); if(i<3*blocks)i+=2;
        if(i+1!=n)continue;
        cerr<<i+1;
        for(int ee=0;ee<=B;++ee){
            auto& L=U[ee];
            if(argc<6 || ee!=atoi(argv[5]))continue;
            ostream &out=cout;
            vector<Mask> masks(L.index.size());
            for(auto [q,v]:L.index)masks[v]=get<2>(q);
            for(auto x:masks)out<<x<<" ";
            out<<"\n";
            for(auto& [k,v]:L.piv){for(int x:v)out<<x<<" ";out<<"\n";}
        }
        for(auto const& W:U)cerr<<" "<<W.piv.size()<<"/"<<W.index.size();
        cerr<<endl;
    }
}











