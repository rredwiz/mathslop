#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <cstdlib>
#include <numeric>
#include <cassert>
using namespace std;
using B=bitset<242>;
using Profile=array<int,87>;
B through[242][242],line[87];
array<int,4> ids[242];
long long calls=0;
void search(B pool, Profile remaining, B marked) {
    ++calls;
    if(marked.count()==34) {cerr<<"Candidate: "<<marked<<endl; exit(1);}
    int best=300; B candidates;
    for(int j=0;j<87;++j) if(remaining[j]>0){
        B eligible=pool&line[j];
        int d=int(eligible.count())-remaining[j];
        if(d<0)return;
        if(d<best){candidates=eligible;best=d;}
    }
    assert(candidates.any());
    for(int i=candidates._Find_first();i<242;i=candidates._Find_next(i)){
        pool.reset(i);
        B next=pool;
        for(int k=marked._Find_first();k<242;k=marked._Find_next(k))
           next&=~through[i][k];
        auto newcounts=remaining;
        for(int j:ids[i])if(--newcounts[j]==0)next&=~line[j];
        B selected=marked;selected.set(i);
        search(next,newcounts,selected);
        if(--best<0)break;
    }
}
int main(){
    for(int i=0;i<242;i++){
        int x=i/11,y=2*(i%11)+x%2;
        ids[i]={x,22+y,44+(x+y)/2,76+(x-y)/2};
        for(int j:ids[i])line[j].set(i);
        for(int k=0;k<242;k++)if(k!=i){
           int dx=k/11-x,dy=2*(k%11)+(k/11)%2-y,g=gcd(abs(dx),abs(dy));
           dx/=g;dy/=g;
           for(int s:{1,-1})for(int a=x,b=y;min(a,b)>=0&&max(a,b)<22;a+=s*dx,b+=s*dy)
               if((a+b)%2==0)through[i][k].set(11*a+b/2);
        }
    }
    int num;cin>>num;assert(num==255);
    while(num--){
       Profile p;for(auto& v:p){cin>>v;assert(cin.good());}
       B avail;avail.set();
       for(int h:{75,77})for(int u=52;u<=57;u++)avail&=~(line[h]&line[u]);
       for(int i=0;i<87;i++)if(!p[i])avail&=~line[i];
       avail&=~line[76];avail.set(23);avail.set(34);
       calls=0;search(avail,p,{});cout<<calls<<" nodes, no solution"<<endl;
    }
}
