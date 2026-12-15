from itertools import combinations
from collections import Counter,defaultdict
def margs(D,k,h,sign):
    order=sorted(D,key=lambda i:sign*(i-h)**2)
    best=sum((i-h)**2 for i in order[:k])
    for T in combinations(order,k):
        s=sum((i-h)**2 for i in T)
        if sign*(s-best)<= (31 if k>12 else 62):
            yield T,s
def gen():
    U=[]
    V=[]
    R=[]
    for D,h,dst in [(range(22),11,U),(range(-10,11),0,V)]:
        for T,s in margs(D,16,h,1):
            for i,j in combinations(set(D)-set(T),2):
                z=2*s+(i-h)**2+(j-h)**2
                if z>864:continue
                if dst is U and not {2,3}<=set(T+(i,j)):continue
                if dst is V and 0 not in T:continue
                dst.append((z,2*sum(T)+i+j,T,(i,j)))
    for T,s in margs(range(22),12,11,-1):
        R.append((s+891,sum(T)+231,T))
    return U,V,R
if __name__=='__main__':
 U,V,R=gen()
 print(len(U),len(V),len(R),min(R),max(R),flush=True)
 print(Counter((z,s) for z,s,*_ in U))
 print(Counter((z,s) for z,s,*_ in V))
def admissible(U,V,R):
    idx=defaultdict(list)
    for z,s,T in R:idx[z,s].append(T)
    for u,us,ut,ui in U:
        for v,vs,vt,vi in V:
            if u+v>1697:continue
            for x,xs,xt in R:
                if xs!=us+vs:continue
                for yt in idx[2*(u+v)-x,us-vs]:
                    # parity x = parity y, so number of odd x/y both equal
                    if sum(i%2 for i in xt)!=sum(i%2 for i in yt):continue
                    yield ut,ui,vt,vi,xt,yt
