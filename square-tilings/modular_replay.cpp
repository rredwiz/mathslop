// A365236: exact necessary-condition enumeration on <= 8 vertices.
// Usage: g++ -std=c++17 -O3 -Wall modular_replay.cpp -o search && ./search
// ./search D N tests a specific number D of total tiles and N mandatory sizes.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using I = int64_t;
using Code = uint32_t;
constexpr int V = 8, D = 15;
constexpr Code bit(int i,int j) {
    return i<j ? Code(1)<<(j*(j-1)/2+i) : Code(1)<<(i*(i-1)/2+j);
}
// Quotient simple graphs by isomorphism. Every labeling in nondecreasing
// degree is tried; the minimum edge mask among these is canonical.
Code canonical(int n,Code code) {
    int deg[V]={}, p[V]={};
    for(int i=0;i<n;i++) {
        p[i]=i;
        for(int j=0;j<i;j++) if(code & bit(i,j)) { deg[i]++; deg[j]++; }
    }
    sort(p,p+n,[&](int a,int b){ return make_pair(deg[a],a) < make_pair(deg[b],b); });
    int start[V], stop[V], g=0;
    for(int i=0,j;i<n;i=j) {
        j=i+1; while(j<n && deg[p[j]]==deg[p[i]]) j++;
        if(j>i+1) { start[g]=i; stop[g]=j; g++; }
    }
    Code best=UINT32_MAX;
    while(true) {
        Code a=0;
        for(int i=1;i<n;i++) for(int j=0;j<i;j++)
            if(code&bit(p[i],p[j])) a |= bit(i,j);
        best=min(best,a);
        int t=0; while(t<g && !next_permutation(p+start[t],p+stop[t])) t++;
        if(t==g) return best;
    }
}
array<set<Code>,V+1> graphs;
void simple_graphs(int vmax) {
    graphs[1].insert(0);
    for(int v=2;v<=vmax;v++) {
        // Every connected graph has a vertex whose deletion leaves it
        // connected (take a leaf of a spanning tree).
        for(auto code:graphs[v-1]) for(Code mask=1;mask<(1u<<(v-1));mask++)
            graphs[v].insert(canonical(v,code|(mask<<((v-1)*(v-2)/2))));
        static const int counts[]={0,1,1,2,6,21,112,853,11117};
        assert(graphs[v].size()==size_t(counts[v]));
        cerr<<"connected simple graphs v="<<v<<" : "<<graphs[v].size()<<"\n";
    }
}
struct Search {
    int n,d,v,k,lo[D],hi[D],mult[D];
    uint64_t ng=0, pairs=0, hit=0;
    set<vector<int>> candidates;
    void solve() {
        ng++;
        // Independent implementation: invert modulo a prime, lift the
        // adjugate, then check the full matrix product in EXACT integers.
        const int r = v-1;
        constexpr I P = 65521;
        auto mod = [](I a) { a %= P; return a<0 ? a+P : a; };
        auto power = [=](I x,I e) { I y=1; while(e) {
            if(e&1) y=y*x%P; x=x*x%P; e>>=1;
        } return y; };
        I L[V][V]={};
        for(int i=0;i<k;i++) {
            int x=lo[i], y=hi[i], w=mult[i];
            L[x][x]+=w;
            if(y<r) { L[y][y]+=w; L[x][y]-=w; L[y][x]-=w; }
        }
        I a[V][2*V]={};
        for(int i=0;i<r;i++) {
            a[i][i+r]=1;
            for(int j=0;j<r;j++) a[i][j]=mod(L[i][j]);
        }
        I old=1;
        for(int i=0;i<r;i++) {
            int j=i; while(j<r && a[j][i]==0) ++j;
            assert(j<r);
            if(j!=i){ for(int c=0;c<2*r;c++) swap(a[j][c],a[i][c]); old=mod(-old); }
            I p=a[i][i]; old=old*p%P; I inv=power(p,P-2);
            assert(p*inv%P==1);
            for(int c=0;c<2*r;c++) a[i][c]=a[i][c]*inv%P;
            for(int row=0;row<r;row++) if(row!=i) {
                I factor=a[row][i];
                for(int c=0;c<2*r;c++) a[row][c]=mod(a[row][c]-factor*a[i][c]);
            }
        }
        assert(old>0);
        for(int i=0;i<r;i++) for(int j=0;j<r;j++) {
            I b=mod(a[i][j+r]*old); a[i][j+r]=b>P/2 ? b-P : b;
        }
        for(int i=0;i<r;i++) for(int j=0;j<r;j++) {
            I value=0;
            for(int t=0;t<r;t++) value+=L[i][t]*a[t][j+r];
            assert(value==(i==j ? old : 0));
        }
        // Source s and sink t, unordered. The ground row + column are 0.
        for(int s=0;s<r;s++) for(int t=s+1;t<v;t++) {
            pairs++;
            I voltage[V]={};
            for(int i=0;i<r;i++) voltage[i]=a[i][s+r]-a[i][t+r];
            I q=INT64_MAX, z[D];
            for(int i=0;i<k;i++) {
                z[i]=abs(voltage[lo[i]]-voltage[hi[i]]);
                q=min(q,z[i]);
            }
            if(q==0 || old%q || (voltage[s]-voltage[t])%q) continue;
            I w=old/q, h=(voltage[s]-voltage[t])/q;
            if(w<n || h<n) continue;
            unsigned mask=0;
            bool bad=false;
            for(int i=0;i<k;i++) {
                if(z[i]%q) { bad=true; break; }
                I b=z[i]/q;
                if(b<=n) mask|=1u<<(b-1);
            }
            if(bad || mask!=(1u<<n)-1) continue;
            vector<int> candidate={int(min(w,h)),int(max(w,h))};
            for(int i=0;i<k;i++) for(int j=0;j<mult[i];j++)
                candidate.push_back(int(z[i]/q));
            sort(candidate.begin()+2,candidate.end());
            I area=0;for(int j=2;j<int(candidate.size());j++) area+=I(candidate[j])*candidate[j];
            assert(area==w*h);
            hit++;
            candidates.insert(candidate);
        }
    }
    void assign(int i,int left) {
        if(i==k-1) { mult[i]=1+left; solve(); return; }
        for(int j=0;j<=left;j++) { mult[i]=1+j; assign(i+1,left-j); }
    }
    void run(int D0,int N0) {
        d=D0; n=N0;
        for(v=2;v<=min(V,(d+3)/2);v++) for(auto code:graphs[v]) {
            k=__builtin_popcount(code);
            if(k>d || k<n) continue;
            int e=0;
            for(int j=1;j<v;j++) for(int i=0;i<j;i++) if(code&bit(i,j)) {
                lo[e]=i; hi[e]=j; e++;
            }
            assign(0,d-k);
        }
        cout<<"d="<<d<<" n="<<n<<" graphs="<<ng<<" poles="<<pairs
            <<" hits="<<hit<<" bags="<<candidates.size()<<"\n";
        for(const auto &x:candidates) {
            cout<<"  ";for(int u:x) cout<<u<<" ";cout<<"\n";
        }
        cout<<flush;
    }
};
int main(int argc,char**argv) {
    if(argc!=1 && argc!=3) return 1;
    int d=(argc==3?atoi(argv[1]):14), n=(argc==3?atoi(argv[2]):0);
    if(d<1 || d>14 || (argc==3 && (n<1||n>d))) return 2;
    simple_graphs((d+3)/2);
    if(argc==3) { Search().run(d,n);return 0; }
    // Smallest target n having d>=n and d below n + stated upper bound.
    int upper[]={0,0,1,1,3,2,4,3,3,4,5,4};
    for(int m=1;m<=14;m++) for(int j=1;j<=11 && j<=m;j++)
        if(m<j+upper[j]) {Search().run(m,j); break;}
}

