// A365236: exact necessary-condition enumeration on <= 8 vertices.
// Usage: g++ -std=c++17 -O3 -Wall lower.cpp -o lower && ./lower
// No downloads, external data, numerical libraries or floating point required.
#ifdef NDEBUG
#error "Do not disable the exact-division and validation checks."
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
using namespace std;
using I = int64_t;
using Code = uint32_t;
constexpr int V = 8, D = 14;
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
    for(int i=1;i<n;i++) for(int j=i;j>0 && deg[p[j-1]]>deg[p[j]];j--)
        swap(p[j-1],p[j]); // stable, so ties start in ascending vertex order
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

    void solve() {
        ng++;
        // Ground vertex v-1. Gauss-Jordan with fraction-free pivots produces
        // adj(L) in the right half and det(L) as last pivot; entries in
        // the inactive left columns are not needed again.
        const int r=v-1;
        I a[V][2*V]={};
        for(int i=0;i<k;i++) {
            int x=lo[i], y=hi[i], w=mult[i];
            a[x][x]+=w;
            if(y<r) { a[y][y]+=w; a[x][y]-=w; a[y][x]-=w; }
        }
        for(int i=0;i<r;i++) a[i][i+r]=1;
        I old=1;
        for(int i=0;i<r;i++) {
            I p=a[i][i]; assert(p>0);
            for(int j=0;j<r;j++) if(i!=j) {
                I b=a[j][i];
                for(int l=i+1;l<2*r;l++) {
                    I z=a[j][l]*p-b*a[i][l];
                    assert(z%old==0);
                    a[j][l]=z/old;
                }
            }
            old=p;
        }
        // Verify L * X = old * I directly, using the edge list rather
        // than the transformed L. No assumption about X is necessary.
        for(int col=0;col<r;col++) {
            I y[V]={};
            for(int i=0;i<k;i++) {
                int x=lo[i], z=hi[i];
                I diff=(a[x][r+col]-a[z][r+col])*mult[i];
                y[x]+=diff; y[z]-=diff;
            }
            for(int i=0;i<r;i++) assert(y[i]==(i==col ? old:0));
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
            if(q==0) continue; // tile sizes must be positive
            unsigned mask=0;
            for(int i=0;i<k;i++) {
                // Only require mandatory side lengths to appear. Relax the
                // rest, with no bound or even integrality assumption.
                if(z[i]%q==0 && z[i]/q<=n)
                    mask|=1u<<(z[i]/q-1);
            }
            if(mask==(1u<<n)-1) hit++;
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
            <<" hits="<<hit<<"\n"<<flush;
    }
};
int main() {
    simple_graphs(V);
    // Certify these upper bounds as optimal by excluding fewer tiles.
    constexpr int upper[]={0,0,1,1,3,2,4,3,3,4,3,4};
    constexpr int last=int(sizeof(upper)/sizeof(int))-1;
    bool clean=true;
    for(int m=1;m<=D;m++) for(int j=1;j<=last && j<=m;j++) {
        if(m>=j+upper[j]) continue;
        // A tiling containing 1,...,j' with j'>j also contains 1,...,j.
        // Testing the smallest applicable j suffices for this tile count.
        Search search;
        search.run(m,j);
        if(search.hit!=0) clean=false;
        break;
    }
    // At the known upper bounds the necessary conditions MUST find some
    // candidates. Only d<=14 is covered by this graph enumeration.
    cout<<"Positive controls (not an existence proof)\n";
    for(int j=1;j<=last;j++) if(j+upper[j]<=D) {
        Search search;
        search.run(j+upper[j],j);
        assert(search.hit>0);
    }
    if(!clean) {cout<<"Unresolved necessary-condition candidates.\n"; return 1;}
    cout<<"All lower-bound checks passed.\n";
}

