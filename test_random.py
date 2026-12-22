import sys,random,time,collections
from proof import *
k=int(sys.argv[1]); SECS=float(sys.argv[2]); N=F(k); random.seed(k); C=collections.Counter(); t=time.time(); n=0; T=k*(k+1)//2
def base():
    z=random.random()
    if z<.25: p=random.random(); return [int(random.random()<p) for _ in range(N+1)]
    if z<.4:                                            # odd/even start, then noise
        q=random.randint(2*k-3,k*k+k+3); return [(i%2 if i<q else random.randint(0,1)) for i in range(N+1)]
    if z<.55:                                           # random runs
        a=[0];c=0
        while len(a)<=N: a+= [c]*random.randint(1,random.choice([2,4,k,k*k])); c^=1
        return a[:N+1]
    s=random.randint(0,min(k-1,k//2+2)); sig=T+k*s; cc=G(k,s)   # extremal types
    a=[0]*(N+1)
    for i in range(s+1,min(sig,N+1)): a[i]=1
    for i in range(cc,N+1): a[i]=1
    return a
while time.time()-t<SECS:
    a=base(); z=random.random()
    if z<.7:
        for _ in range(random.choice([1,1,2,3,5,10])):
            i=random.randint(1,random.choice([2*k,3*k,k*k,N])); a[min(i,N)]^=1
    if random.random()<.3:                             # move a block just below sigma to R
        s=random.randint(1,max(1,k//2)); sig=T+k*s
        for i in range(max(1,sig-random.randint(1,k)),min(sig,N)): a[i]=0
    # repair: play adversary, flipping the found sum's colour a few times
    for _ in range(random.randint(1,25)):
        try: case,S,y=find(k,lambda i:a[i])
        except AssertionError as e: print('FAIL',k,repr(e)[:300]); open(f'fail{k}.txt','w').write(repr(a)); sys.exit(1)
        C[case]+=1; n+=1; a[y]^=1
print(f'k={k} F={N}: {n} colourings, all give a valid solution; cases {dict(C)}')
