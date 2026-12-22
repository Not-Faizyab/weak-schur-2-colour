"""Constructive version of the proof.  find(k,colour) reads a 2-colouring of 1..F(k) through colour(i) in {0,1}
and returns (case, S, y): S = k distinct numbers, y = sum(S), all of one colour.  Every inequality the proof claims is asserted."""
from functools import lru_cache
def M2(k): return max(2*(k-1), max(s*(k-2-2*s) for s in range(k)))      # 2M
def F(k): return (k*(k*k+2*k-1)+(k-1)*M2(k))//2
def G(k,s): return s*(s+1)//2+(k-s)*(k*(k+1)//2+k*s)+(k-s)*(k-s-1)//2
def find(k,colour):
    N=F(k); T=k*(k+1)//2
    def verdict(case,S,y):
        S=list(S); assert len(set(S))==k and sum(S)==y<=N and y not in S, case
        c=colour(y); assert all(colour(v)==c for v in S), case
        return case,sorted(S),y
    def mono(case,S):                      # S one colour, k distinct: either done or its sum has the other colour
        y=sum(S); assert y<=N,(case,'too big',y,N)
        return verdict(case,S,y) if colour(y)==colour(next(iter(S))) else None
    def C1(case,x,Q,Y,Rs):                 # x+sum(Q)=sum(Y); x,Rs in one class, Q,Y in the other; Rs increasing list of that class
        t=sum(Y); assert x+sum(Q)==t and len(set(Q))==k-1 and len(set(Y))==k
        r=mono(case,Y)
        if r: return r,0
        Z=[v for v in Rs if v not in(x,t)][:k-1]; assert len(Z)==k-1
        X=Z+[x]; tau=sum(Z)+t; assert tau<=N,(case,'tau',tau,N)
        r=mono(case,X)
        if r: return r,0
        assert sum(X) not in Q
        r=mono(case,set(Q)|{sum(X)})       # sum(X)+sum(Q) has the colour of x
        if r: return r,0
        r=mono(case,Z+[t]); assert r,case
        return r,0
    # prefix
    cls=([],[]); i=0
    while max(len(cls[0]),len(cls[1]))<k: i+=1; cls[colour(i)].append(i)
    cb=0 if len(cls[0])==k else 1; b,r=cls[cb],cls[1-cb]; s=len(r); bk=b[-1]; assert bk==k+s
    sig=sum(b); beta=sig-bk; D=sum(r)-s*(s+1)//2; assert sig==T+k*s-D and sig<=N
    q=mono('sigma',b)
    if q: return q
    isB=lambda v: colour(v)==cb
    pairs=[v for v in b if v+1 in b]
    if s==k-1 and not pairs:               # odd/even start
        t=2*k
        while (colour(t)==cb)==(t%2==1):
            if t==k*(k+1): return verdict('alt-all',range(2,2*k+1,2),t)   # 2+4+...+2k = k(k+1), all in R
            t+=1
        odds=list(range(1,2*k,2)); ev=list(range(2,2*k+1,2))
        if t==2*k:
            l=2*k+1
            while isB(l): l+=1
            assert l<=sig
            Y=[v for v in odds if v!=3]+[t]; Q=[v for v in odds if v!=1]
            return C1('alt-first',2*k-2,Q,Y,ev[:-1]+[l]+([] if l==sum(Y) else []))[0]
        if t%2==0: return C1('alt-even',t-2,[v for v in odds if v!=2*k-3],[v for v in odds if v!=2*k-1]+[t],ev+([2*k+2] if t>2*k+2 else []))[0]
        return C1('alt-odd',t-2,[v for v in ev if v!=2*k-2],[v for v in ev if v!=2*k]+[t],odds+([2*k+1] if t-2>2*k-1 else []))[0]
    g=1
    while not isB(bk+g):
        g+=1
        if g-1>k-s: break
    if g-1>k-s:                            # R has b_k+1..2k+1
        Rk=r+[bk+j for j in range(1,k-s+2)]; assert len(Rk)==k+1
        if s<=k-2: x,q0,y=bk,bk+3,(bk+1,bk+2)
        else:
            c=[v for v in r if v>1 and isB(v-1)]
            if c: x,q0,y=c[0]-1,2*k+1,(c[0],2*k)
            else: x,q0,y=2*k-1,2,(1,2*k)
        return C1('long-R',x,[v for v in Rk if v not in y],[v for v in Rk if v!=q0],b)[0]
    # list R upwards; the sums sigma+b_{k+1}-b_i are in R or we are done
    for v in b:
        q=mono('shift',[w for w in b if w!=v]+[bk+g])
        if q: return q
    R=list(r); v=bk
    while len(R)<k+1:
        v+=1
        if not isB(v): R.append(v)
    assert v<=sig+k
    l=R[s:]; m=l[0]-bk-1; c=sum(R[:k]); u=0
    below=[v for v in range(bk+1,sig) if not isB(v)]; u=len(below)
    W=G(k,s)-c; assert N-G(k,s)==(k-1)*(M2(k)-s*(k-2-2*s))//2>=0
    assert W>=(k-s-2)*D+(g-1)*(beta-1)+(k-s-g+1)*(u-g+1) if s<=k-2 else True
    bb=max(pairs); assert bk-bb-1<=D
    if g>=2: x,Q,Y=bk+g-1,[w for w in b if w!=bb],[w for w in b if w!=bb+1]+[bk+g]; name='A gap'
    else:    x,Q,Y=l[0],[w for w in b if w!=bb+1],[w for w in b if w!=bb]+[l[0]-1]; name='A block'
    tau=c-x+max(sum(Y),R[k])
    if tau<=N: return C1(name,x,Q,Y,R)[0]
    # near-extremal case
    assert 2<=s and 2*s<=k-3 and g<=2, ('outside F case',k,s,g,tau,N)
    if g==1: assert (N-G(k,s))+(k-s-1)*u+(k-s-3)*D<=beta-1
    else: assert (N-G(k,s))+(k-s-1)*(u-1)+(k-s-3)*D<=k-1 and u<=2
    H=set(r)|set(below); h=s+u; n=sig-1; S=[v for v in range(1,sig) if v not in H]
    lo,hi=2*h+2*k-1,2*n-2*h-2*k+3; assert hi-lo+1>=h+1
    assert sum(S[:k-2])+lo<=c<=sum(S[-(k-2):])+hi and c<=N
    q=mono('F-R',R[:k])
    if q: return q
    idx=list(range(k-2)); cur=sum(S[:k-2])
    while not lo<=c-cur<=hi:
        for p in range(k-3,-1,-1):
            nx=idx[p+1] if p<k-3 else len(S)
            if idx[p]+1<nx: cur+=S[idx[p]+1]-S[idx[p]]; idx[p]+=1; break
        else: raise AssertionError('chain')
    E={S[p] for p in idx}; t=c-sum(E)
    for y in range(max(1,t-n),(t+1)//2):
        if y not in H and y not in E and t-y not in H and t-y not in E and y!=t-y:
            q=mono('F-B',E|{y,t-y}); assert q; return q
    raise AssertionError('pair')
