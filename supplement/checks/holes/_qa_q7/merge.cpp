#include <algorithm>
#include <vector>
#include <unordered_map>
#include <cstdint>
using namespace std;
const int P=65521;
extern "C" __declspec(dllexport) int merge(int n,int w,int* B,int* X,int* L,int* Y){
 unordered_map<int,int> ids;
 for(int i=0;i<n;i++){
  auto b=B+13*i+3;
  if(b[7]+b[8]+b[9]<65)continue;
  for(int a=0;a<8;a++)for(int c=a+1;c<9;c++)for(int d=c+1;d<10;d++){
   int m=b[a]+b[c]+b[d]-65;
   if(m<0)continue;
   int z[7],u=0;
   for(int p=0;p<10;p++)if(p!=a&&p!=c&&p!=d)z[u++]=b[p];
   int f=(b[c]-b[a])*(b[d]-b[a])*(b[d]-b[c]);
   for(int h=0;h<5;h++)for(int j=h+1;j<6;j++)for(int k=j+1;k<7;k++){
    int r=z[h]+z[j]+z[k]-24;
    if(r<0)continue;
    int key=(m<<26)+(r<<20),s=0;bool ok=true;
    for(int p=0;p<7;p++)if(p!=h&&p!=j&&p!=k){if(z[p]<5){ok=false;break;}key+=(z[p]-5)<<s;s+=5;}
    if(!ok)continue;
    auto [it,newrow]=ids.emplace(key,(int)ids.size());
    int pos=it->second;if(pos>=400000)return -1;
    L[pos]=key;
    int g=1LL*f*(z[j]-z[h])*(z[k]-z[h])*(z[k]-z[j])%P;
    if((a+c+d+h+j+k)&1)g=P-g;
    for(int q=0;q<w;q++)Y[w*pos+q]=((unsigned)g*X[w*i+q]+Y[w*pos+q])%P;
   }
  }
 }
 return (int)ids.size();
}
