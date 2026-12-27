// Fixed block evaluation for the rank test. No floating point operations.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <random>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using U=uint32_t;
using L=uint64_t;
constexpr U P=65521;
U powmod(U a,U n){
    U v=1;
    while(n){
        if(n&1) v=L(a)*v%P;
        n>>=1;
        a=L(a)*a%P;
    }
    return v;
}
void check(bool ok,string s){if(!ok) throw runtime_error(s);}
struct Elim{
    int n=0,r=0;
    vector<vector<U>> pivot;
    void init(int s){n=s;pivot.resize(s);}
    void insert(vector<U> row){
        for(int i=0;i<n;++i) if(row[i]){
            if(pivot[i].empty()){
                const U f=powmod(row[i],P-2);
                for(int j=i;j<n;++j) row[j]=L(f)*row[j]%P;
                pivot[i]=move(row);
                ++r;
                return;
            }
            U z=P-row[i];
            for(int j=i;j<n;++j) row[j]=(row[j]+L(z)*pivot[i][j])%P;
        }
    }
};
struct Row{int d,r;};
struct Step { int base;U exponent;bool neg; };
struct Problem{
    const int k;
    const string type;
    const int flux;
    vector<Row> pool;
    int D;
    vector<int> p3;
    vector<vector<int>> masks;
    vector<vector<Step>> steps;
    map<int,vector<int>> cols;
    map<int,Elim> ranks;
    Problem(int k_,string tp,int h=3):k(k_),type(tp),flux(2*(k-1)+(k+h)/3-3){
        check((k+h)%3==0&&k+h<=15&&k<=12&&k>=3&&h>=0,"size");
        int b=(k+h)/3;
        // North means the shifted lower edge of the physical sphere,
        // bulk means full displacement triplets. Physical means both edges.
        if(tp=="north"){
            pool={{-2,2},{-1,1},{-1,2}};
            for(int d=0;d<b-1;++d)for(int r=0;r<3;++r)pool.push_back({d,r});
        }else if(tp=="bulk"){
            for(int d=0;d<b;++d)for(int r=0;r<3;++r)pool.push_back({d,r});
        }else if(tp=="physical"){
            for(int a=0;a<b;++a)for(int r=0;r<3;++r)pool.push_back({a-r,r});
        }else check(false,"unknown type");
        D=int(pool.size());check(D==k+h,"size D");
        p3={1};for(int i=1;i<=k;++i)p3.push_back(3*p3.back());
        masks.resize(k+1);steps.resize(k+1);
        vector<int> ix(1<<D);
        for(int s=0;s<(1<<D);++s){
            int j=popcount(unsigned(s));
            if(j>k)continue;
            int id=int(masks[j].size());
            ix[s]=id;
            masks[j].push_back(s);
            int t=0,sg=0;
            for(int a=0;a<D;++a)if((s>>a)&1){
                auto [d,r]=pool[a];
                t+=d;
                steps[j].push_back({ix[s^(1<<a)]*3+r,U(d+r),bool((j-1-sg++)&1)});
            }
            if(j==k)cols[t].push_back(id);
        }
        for(auto& [t,v]:cols)ranks[t].init(int(v.size()));
    }
    vector<U> taylor(const vector<U>& z){
        vector<U> T(p3[k]);T[0]=1;
        for(int j=0;j<k;++j){
            const int m=p3[j];
            for(int i=0;i<j;++i){
                U b=(P+z[j]-z[i])%P;
                U b2=L(b)*b%P,tw=2*b%P;
                // Multiplication by (b+t_j-t_i)^2, truncated to t_i^2 and t_j^2.
                for(int a=3*m-1;a>=0;--a){
                    int x=(a/p3[i])%3,y=a/m,s=p3[i];
                    L e=L(T[a])*b2;
                    if(x)e+=L(P-tw)*T[a-s];
                    if(y)e+=L(tw)*T[a-m];
                    if(x==2)e+=T[a-2*s];
                    if(y==2)e+=T[a-2*m];
                    if(x&&y)e+=L(P-2)*T[a-m-s];
                    T[a]=e%P;
                }
            }
        }
        for(int a=0;a<p3[k];++a){
            int b=a;L v=T[a];
            for(int j=0;j<k;++j){
                if(b%3==2)v*=2;
                b/=3;
            }
            T[a]=v%P;
        }
        return T;
    }
    vector<U> evaluate(const vector<U>& z){
        // taylor() assigns slot zero to the least significant base-3
        // digit. Contract slot zero first, with that index outermost.
        vector<U> T=taylor(vector<U>(z.rbegin(),z.rend()));
        for(int j=1;j<=k;++j){
            const int rem=p3[k-j];
            // Input T is [prior wedge subset, order at current slot, remaining orders].
            // In physical mode B rows act on the product, use Leibniz coefficients.
            vector<U> out(masks[j].size()*rem);
            vector<L> acc(rem);
            vector<U> coef(64);coef[0]=1;
            for(int d=1;d<64;++d)coef[d]=L(coef[d-1])*z[j-1]%P;
            auto it=steps[j].begin();
            int label=0;
            for(int s:masks[j]){
                fill(acc.begin(),acc.end(),0);
                for(int u=0,bits=s;u<j;++u,bits&=bits-1){
                    auto step=*it++;
                    U a=coef[step.exponent];
                    if(step.neg)a=P-a;
                    if(type!="physical"){
                        const U *p=T.data()+step.base*rem;
                        for(int l=0;l<rem;++l)acc[l]+=L(a)*p[l];
                    }else{
                        int labelrow=countr_zero(unsigned(bits));
                        auto [d,r]=pool[labelrow];
                        // w_r(X) = c0 + c1 j + c2 j(j-1), X=j+d.
                        auto w=[r,d,this](int b)->int{
                            int x=b+d,t=1;
                            for(int m=1;m<=r;++m)t*=(x+m);
                            for(int m=1;m<=2-r;++m)t*=(flux-x+m);
                            return t;
                        };
                        int cs[3]={w(0),w(1)-w(0),(w(2)-2*w(1)+w(0))/2};
                        for(int e=0;e<3;++e)if(cs[e]){
                            check(d+e>=0,"negative power");
                            U factor=L((P+cs[e])%P)*coef[d+e]%P;
                            if(step.neg)factor=P-factor;
                            const U *p=T.data()+(step.base-r+e)*rem;
                            for(int l=0;l<rem;++l)acc[l]+=L(factor)*p[l];
                        }
                    }
                }
                for(int l=0;l<rem;++l) out[label*rem+l]=acc[l]%P;
                ++label;
            }
            T.swap(out);
        }
        return T;
    }
    void symmetry_test(){
        vector<U> z(k);
        for(int i=0;i<k;++i)z[i]=3+11*i+i*i;
        auto t=evaluate(z);
        swap(z[0],z[1]);
        auto s=evaluate(z);
        for(int i=0;i<int(t.size());++i)
            check((t[i]+s[i])%P==0,"slot antisymmetry");
    }
    bool solve(int extra=4){
        symmetry_test();
        int largest=0;for(auto&[d,v]:cols) largest=max(int(v.size()),largest);
        mt19937 rng(166971+k*101+D);
        cout<<type<<" k="<<k<<" rows="<<D<<" maxdim="<<largest<<endl;
        bool ok=false;
        for(int t=0;t<largest+extra;++t){
            vector<U> z;
            while(int(z.size())<k){
                U a=1+rng()%(P-1);
                if(find(z.begin(),z.end(),a)==z.end())z.push_back(a);
            }
            auto vals=evaluate(z);
            ok=true;
            for(auto& [d,v]:cols){
                Elim& E=ranks[d];
                if(E.n==E.r)continue;
                vector<U> row;
                for(int i:v)row.push_back(vals[i]);
                E.insert(move(row));
                if(E.n!=E.r)ok=false;
            }
            if(ok)break;
        }
        int tot=0,a=0;for(auto& [d,E]:ranks){
            cout<<d<<"="<<E.r<<"/"<<E.n<<" ";
            tot+=E.n;a+=E.r;
        }
        cout<<"  sum "<<a<<"/"<<tot<<endl;
        return ok;
    }
};
int main(){
    for(U i=2;i*i<=P;++i)check(P%i!=0,"prime");
    // Reference entries for the separate Python check by direct determinants.
    for(const string type: {"north","bulk","physical"}){
        Problem T(6,type,3);
        vector<U> z={3,5,9,12,18,23};
        vector<U> v=T.evaluate(z);
        cout<<"reference "<<type;
        for(int idx: {0,1,4,9,20,38,45,67,83})cout<<" "<<T.masks[6][idx]<<"="<<v[idx];
        cout<<endl;
    }
    // This first rank is a consistency check of a *deficient* block.
    Problem t(6,"north",3);
    t.solve();
    check(t.ranks[-3].n==9&&t.ranks[-3].r==7,"known deficient weight");
    check(Problem(7,"north",2).solve(),"north 7");
    check(Problem(9,"north",3).solve(),"north 9");
    check(Problem(10,"north",2).solve(),"north 10");
    check(Problem(12,"north",3).solve(),"north 12");
    check(Problem(9,"bulk",3).solve(),"bulk 9");
    check(Problem(7,"physical",2).solve(),"physical 7");
    check(Problem(10,"physical",2).solve(),"physical 10");
    check(Problem(9,"physical",3).solve(),"physical 9");
    check(Problem(12,"physical",3).solve(),"physical 12");
    cout<<"All fixed block certificates passed."<<endl;
    return 0;
}
