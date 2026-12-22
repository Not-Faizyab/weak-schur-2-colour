# CEGAR: SAT proposes a 2-colouring; we find violated k-sums straight from the definition and forbid them.
import sys,time
from pysat.solvers import Cadical153
k,N=int(sys.argv[1]),int(sys.argv[2]); t=time.time(); T0=float(sys.argv[3])
S=Cadical153(); S.add_clause([-1]); used=set()
def viol(col):  # for one colour class: list of (summands,y)
    A=sorted(col); out=[]; r=[1]+[0]*k; hist=[]
    for x in A:
        if r[k]>>x&1:
            need=x;j=k;s=[]
            for i in range(len(hist)-1,-1,-1):
                a,pr=hist[i]
                if j and need>=a and pr[j-1]>>(need-a)&1: s.append(a);need-=a;j-=1
            assert j==0 and need==0 and len(set(s))==k and sum(s)==x; out.append((s,x))
        hist.append((x,r[:]))
        for j in range(k,0,-1): r[j]|=r[j-1]<<x
        r=[v&((1<<N+1)-1) for v in r]
    return out
it=0
while True:
    if time.time()-t>T0: print(k,N,'timeout',it,len(used)); break
    if not S.solve(): print(f'k={k} N={N} NONE by SAT, {len(used)} equations used, {time.time()-t:.1f}s'); break
    m=S.get_model(); m=m[:N]+[-(i+1) for i in range(len(m),N)]; it+=1; bad=0
    for sg in(1,-1):
        for s,y in viol([abs(v) for v in m if v*sg>0]):
            key=tuple(s)+(y,)
            if key in used: continue
            used.add(key); bad+=1; S.add_clause([-v for v in s]+[-y]); S.add_clause(list(s)+[y])
    if not bad: print(f'k={k} N={N} COLOURABLE by SAT {time.time()-t:.1f}s'); break
