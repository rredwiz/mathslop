// Independent generation, with a half-integer center. No explicit use of (x-11)^2.
#include <array>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <vector>
#include <map>
#include <tuple>
using namespace std;
struct Margin {
    int first=0, second=0, odd=0;
    array<int,22> cnt{};
};
vector<Margin> X,Y,U,V;
using Key=tuple<int,int,int>;
void gen(int i,int twice,int once,int z,int s,int odd,Margin &m,vector<Margin>&out){
    const bool v=&out==&V;
    const int n=v?21:22;
    if(i==n){
        if(&out==&X && z<6506) return;
        if(&out==&Y && z<6426) return;
        if(&out==&U && z>3462) return;
        if(v && z>3496) return;
        assert(!twice && !once);
        m.first=s;m.second=z;m.odd=odd;
        out.push_back(m);return;
    }
    for(int c=0;c<3;++c){
        if((c==1 && !once)||(c==2 && !twice)) continue;
        if(!c && n-i==twice+once) continue;
        if(v && i==10 && c!=2)continue;
        if(!v && (i==2||i==3) && !c)continue;
        m.cnt[i]=c;
        int d=2*i-(v?20:21);
        gen(i+1,twice-(c==2),once-(c==1),z+c*d*d,s+c*d,odd+(i%2?c:0),m,out);
    }
}
int main(){
    Margin m;
    gen(0,13,8,0,0,0,m,X);
    gen(0,12,10,0,0,0,m,Y);
    gen(0,16,2,0,0,0,m,U);
    gen(0,16,2,0,0,0,m,V);
    cerr<<X.size()<<" "<<Y.size()<<" "<<U.size()<<" "<<V.size()<<endl;
    map<Key,vector<Margin>> cx;
    for(auto& x:X)cx[{x.first,x.second,x.odd}].push_back(x);
    vector<vector<int>> rows;
    for(auto& u:U)for(auto& v:V)for(auto& y:Y) {
        if(y.first!=u.first-v.first)continue;
        auto f=cx.find({u.first+v.first,2*(u.second+v.second)-y.second,y.odd});
        if(f==cx.end())continue;
        for(auto& x:f->second){
            vector<int> r;
            for(const auto *p:{&x,&y,&u,&v})r.insert(r.end(),p->cnt.begin(),p->cnt.end()-(p==&v));
            assert(r.size()==87);
            rows.push_back(r);
        }
    }
    sort(rows.begin(),rows.end());
    cout<<rows.size()<<'\n';
    for(auto& r:rows)for(int i=0;i<87;i++)cout<<r[i]<<(i==86?'\n':' ');
}
