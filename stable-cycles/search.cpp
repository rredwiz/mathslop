// Candidate finder only; no nonexistence assertion depends on this program.
// g++ -std=c++17 -O3 search.cpp -o search && ./search
// Optional second candidate: ./search --petersen
// Columns: first endpoint, second endpoint, number of internal vertices.
// To check the first certificate independently, run python3 stable15_verify.py.
#include <bits/stdc++.h>
using namespace std;
int n, E, V, cap,deg[14],edge[14][14],x[22],y[22],w[22],load[14]; bool simple;
vector<pair<int,int>> adj[14]; vector<pair<unsigned,unsigned>> cycles;
long long cores,subcases,valid;
void cyc(int s,int a,unsigned m,unsigned b){
    for(auto [j,i]:adj[a]) if(j>=s&&!(b>>i&1)){
        if(j==s){if(__builtin_popcount(m)>2)cycles.push_back({m,b|(1u<<i)});}
        else if(!(m>>j&1))cyc(s,j,m|(1u<<j),b|(1u<<i));
    }
}
// Subdivision count at each branch is at most N-16, by deleting it.
// If the intersection of 15-cycle vertex sets is empty on the core,
// every subdivider is avoided too: avoid either of its endpoints.
void weights(int a,int rem,int taken){
    if(a==E||rem==0){
        if(rem)return;
        ++subcases;
        unsigned shared=(1<<n)-1;
        for(auto [m,b]:cycles){
            int l=__builtin_popcount(m);
            if(l+V-n<15)continue;
            while(b){l+=w[__builtin_ctz(b)]; b&=b-1;}
            if(l==15)shared&=m;
            if(!shared)break;
        }
        if(!shared){
            ++valid; cerr<<"FOUND n="<<n<<" V="<<V<<endl;
            for(int i=0;i<E;i++)cout<<x[i]<<" "<<y[i]<<" "<<w[i]<<endl;
            exit(0);
        }
        return;
    }
    int p=x[a],q=y[a], maxw=min({rem,cap-load[p],cap-load[q]});
    int next=taken;
    for(int z=0;z<=maxw;z++){
        w[a]=z;load[p]+=z;load[q]+=z;
        if(a+1==E||x[a+1]!=p)next=taken+cap-load[p];
        if(next<=n*cap-2*(V-n))weights(a+1,rem-z,next);
        load[p]-=z;load[q]-=z;
    }
    w[a]=0;
}
void test(){
    ++cores;cycles.clear();
    for(int i=0;i<n;i++)adj[i].clear();
    for(int i=0;i<E;i++){adj[x[i]].push_back({y[i],i});adj[y[i]].push_back({x[i],i});}
    for(int i=0;i<n;i++)cyc(i,i,1<<i,0);
    sort(cycles.begin(),cycles.end());cycles.erase(unique(cycles.begin(),cycles.end()),cycles.end());
    int shared=(1<<n)-1;for(auto [m,b]:cycles)if(__builtin_popcount(m)+V-n>=15)shared&=m;
    if(shared)return;
    weights(0,V-n,0);
}
// Enumerate connected cubic cores by naming new neighbors in order.
// Label duplicates are harmless: stop at the first certificate.
void gen(int i,int j,int fresh,int e){
    if(i==n){test();return;} if(i>=fresh)return;
    if(!deg[i]){gen(i+1,i+2,fresh,e);return;}
    for(int k=j;k<=fresh&&k<n;k++){
        if(!deg[k])continue;
        --deg[i];--deg[k];++edge[i][k];x[e]=i;y[e]=k;
        gen(i,k+simple,max(fresh,k+1),e+1);
        ++deg[i];++deg[k];--edge[i][k];
    }
}
int main(int argc,char**argv){
    for(int trial: (argc > 1 && string(argv[1])=="--petersen" ? vector<int>{0} : vector<int>{10})){
        n=trial?trial:10;
        E=(3*n+1)/2; V=23-E+n;cap=V-16;
        if(!trial){
            for(int i=0;i<5;i++){x[i]=i;y[i]=(i+1)%5;x[i+5]=i+5;y[i+5]=5+(i+2)%5;x[i+10]=i;y[i+10]=i+5;}
            vector<pair<int,int>> pairs;for(int i=0;i<E;i++)pairs.emplace_back(min(x[i],y[i]),max(x[i],y[i]));sort(pairs.begin(),pairs.end()); for(int i=0;i<E;i++)tie(x[i],y[i])=pairs[i];simple=true; test();cerr<<"Petersen done "<<subcases<<endl; continue;
        }
        for(bool s:{true}){
            cores=subcases=valid=0;simple=s;
            for(int i=0;i<n;i++)deg[i]=3;
            
            gen(0,1,1,0);
            cerr<<n<<" simple="<<simple<<" cores="<<cores<<" weights="<<subcases<<" valid="<<valid<<" "<<clock()/double(CLOCKS_PER_SEC)<<endl;
        }
    }
}
