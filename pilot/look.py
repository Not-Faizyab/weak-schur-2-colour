# Separate implementation (Python big integers, recomputes every sumset from scratch, lookahead branching).
import sys,time
k,N=int(sys.argv[1]),int(sys.argv[2]); LIM=float(sys.argv[3]); t0=time.time(); FULL=(1<<N+1)-2
class Stop(Exception): pass
def bits(v):
    while v:
        b=v&-v; yield b.bit_length()-1; v^=b
def sums(A):               # r[j] = set of sums of j distinct elements of A
    r=[1]+[0]*k; m=FULL|1
    for x in bits(A):
        for j in range(k,0,-1): r[j]|=(r[j-1]<<x)&m
    return r
def rev(v): return int(format(v,'0%db'%(N+1))[::-1],2)   # bit s -> bit N-s
def banned(A):
    r=sums(A)
    if r[k]&A: return None                                # class already holds a solution
    f=r[k]; q=rev(r[k-1])
    for y in bits(A): f|=q>>(N-y)                         # y - (k-1 distinct members), new member x must be uncoloured
    return f&FULL
def close(A,B):
    fa=banned(A); fb=banned(B)
    while True:
        if fa is None or fb is None: return None
        U=FULL&~(A|B)
        if fa&fb&U: return None
        a=U&fb; b=U&fa
        if not a and not b: return A,B
        if a: A|=a; fa=banned(A)
        if b: B|=b; fb=banned(B)
leaves=nodes=0; path=[]; tree=[]
def cand(U):
    L=list(bits(U)); return sorted(set(L[:3*k]+L[-4:]))
def go(A,B,d):
    global leaves,nodes
    nodes+=1
    if time.time()-t0>LIM: raise Stop
    U=FULL&~(A|B)
    if not U: raise SystemExit(f'k={k} N={N} COLOURABLE')
    best=None
    for x in cand(U):
        p=close(A|1<<x,B); q=close(A,B|1<<x)
        if p is None and q is None: tree.append((d,x,'both')); leaves+=2; return
        if p is None or q is None: s=10**9
        else:
            n=[bin(z[0]|z[1]).count('1')-bin(A|B).count('1') for z in(p,q)]; s=n[0]*n[1]
        if best is None or s>best[0]: best=(s,x,p,q)
        if s==10**9: break
    s,x,p,q=best; tree.append((d,x,''))
    for z in(p,q):
        if z is None: leaves+=1
        else: go(z[0],z[1],d+1)
try:
    s=close(2,0); go(s[0],s[1],0)
    print(f'k={k} N={N} NONE leaves={leaves} nodes={nodes} depth={max(t[0] for t in tree)} {time.time()-t0:.1f}s splits:',' '.join(f'{x}' for d,x,_ in tree[:14]))
except Stop: print(f'k={k} N={N} timeout nodes={nodes} leaves={leaves}')
