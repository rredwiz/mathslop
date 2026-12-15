#include <bits/stdc++.h>
using namespace std;
struct Mask{unsigned long long w[4]={}; void add(int i){w[i/64]|=1ull<<(i%64);}void cut(const Mask& m){for(int j=0;j<4;j++)w[j]&=~m.w[j];}
int count(const Mask& m){int c=0;for(int j=0;j<4;j++)c+=__builtin_popcountll(w[j]&m.w[j]);return c;}
int first(const Mask& m){for(int j=0;j<4;j++)if(w[j]&m.w[j])return 64*j+__builtin_ctzll(w[j]&m.w[j]);return -1;}
};
Mask L[88],blocker[242][242];int xx[242],yy[242],id[242][5],f[35];long long nodes;struct State{Mask avail;signed char left[88];};
bool take(State&s,int a,int n){for(int i:id[a])if(i>=0){if(--s.left[i]==0)s.avail.cut(L[i]);}
for(int j=0;j<n;j++)s.avail.cut(blocker[f[j]][a]);s.avail.cut(blocker[a][a]);f[n]=a;return true;}
void dfs(State s,int n){
 nodes++;while(n<34){int best=1000,which=-1;
 for(int l=87;l>=0;l--)if(s.left[l]){
 int k=s.avail.count(L[l]);if(k<s.left[l])return;
 int score=(k==s.left[l]?0:(s.left[l]==1?k:k*(k-1)/2));
 if(score<best){which=l;best=score;if(!best)break;}}
 if(which<0)abort();
 int a=s.avail.first(L[which]);
 if(!best){take(s,a,n++);continue;}
 for(;a>=0;a=s.avail.first(L[which])){State t=s;take(t,a,n);dfs(t,n+1);s.avail.cut(blocker[a][a]);}
 return;}
 for(int j=0;j<n;j++)cout<<f[j]<<" ";cout<<endl;exit(2);}
int main(){int p=0;for(int x=0;x<22;x++)for(int y=x%2;y<22;y+=2){
xx[p]=x;yy[p]=y;int k=0;for(int l:{x,y+22,44+(x+y)/2,66+(x-y+20)/2,-1}){id[p][k++]=l;if(l>=0)L[l].add(p);}
blocker[p][p].add(p);p++;}
for(int i=0;i<242;i++)for(int j=0;j<242;j++)if(i!=j)for(int k=0;k<242;k++)if((xx[i]-xx[k])*(yy[j]-yy[k])==(xx[j]-xx[k])*(yy[i]-yy[k]))blocker[i][j].add(k);
int K;cin>>K;assert(K==255);for(int q=0;q<K;q++){State s;for(int i=0;i<242;i++)if(abs(xx[i]-yy[i])!=2 || xx[i]+yy[i]<16 || xx[i]+yy[i]>26)s.avail.add(i);for(int i=0;i<88;i++){int z=0;if(i<87)cin>>z;s.left[i]=z;if(!z)s.avail.cut(L[i]);}
assert(cin.good());take(s,23,0);take(s,34,1);nodes=0;dfs(s,2);cerr<<q<<" nodes "<<nodes<<endl;}}
