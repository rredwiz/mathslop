// Two-extra-square exclusion for A365236(10) and A365236(12).
// g++ -O3 -std=c++17 -Wall -Wextra strips.cpp -o strips && ./strips
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>

struct Rectangle {
    int width,height;
    int y[128]={};        // bottom-filled height of every unit column
    int count[128]={};    // how many tiles of each size remain
    std::uint64_t nodes=0;

    bool fits(int left,int largest) {
        ++nodes;
        if(left==0) {
            for(int i=0;i<width;i++) if(y[i]!=height) return false;
            return true;
        }
        // The largest square needs a horizontal interval of this width
        // with at least this much free height in every column.
        while(count[largest]==0) --largest;
        int run=0;
        for(int i=0;i<width && run<largest;i++) run=(y[i]+largest<=height ? run+1 : 0);
        if(run<largest) return false;

        // Choose a maximal flat valley with higher neighbors or walls.
        // Its lower-left uncovered cell must be filled from this corner.
        int a=-1, maxSide=largest+1;
        for(int i=0,j;i<width;i=j) {
            j=i+1; while(j<width && y[j]==y[i]) ++j;
            if(i>0 && y[i-1]<y[i])continue;
            if(j<width && y[j]<y[i])continue;
            int c=std::min({j-i,height-y[i],largest});
            if(c<maxSide) { a=i; maxSide=c; }
        }
        assert(a>=0);
        for(int b=maxSide;b>=1;b--) if(count[b]) {
            --count[b];
            for(int i=a;i<a+b;i++)y[i]+=b;
            if(fits(left-1,largest)) return true;
            for(int i=a;i<a+b;i++)y[i]-=b;
            ++count[b];
        }
        return false;
    }
};

int main() {
    for(int n : {10,12}) {
        int S=n*(n+1)/2, base=n*(n+1)*(2*n+1)/6;
        // Ordered 0<=a<=b<=S; zero denotes no extra square.
        for(int k=0;k<=2;k++) {
            std::uint64_t cases=0,nodes=0;
            for(int a=0;a<=S;a++) for(int b=a;b<=S;b++) {
                if((a!=0)+(b!=0)!=k)continue;
                int area=base+a*a+b*b, biggest=std::max(n,b);
                for(int w=biggest;w*w<=area;w++) if(area%w==0) {
                    Rectangle box;
                    box.width=w; box.height=area/w;
                    for(int i=1;i<=n;i++)box.count[i]=1;
                    if(a) ++box.count[a];
                    if(b) ++box.count[b];
                    if(box.fits(n+k,biggest)){
                        std::cout<<"Found tiling: "<<n<<" "<<a<<" "<<b<<" "<<w<<"\n";
                        return 1;
                    }
                    ++cases;nodes+=box.nodes;
                }
            }
            std::cout<<"n="<<n<<" extras="<<k<<" rectangle cases="<<cases
                     <<" recursive calls="<<nodes<<" tilings=0"<<std::endl;
        }
    }
}
