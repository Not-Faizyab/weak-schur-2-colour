"""Every inequality quoted in the paper, in exact integer arithmetic, for 5 <= k <= 400 and every s."""
from fractions import Fraction as Fr
from proof import M2,F,G
for k in range(5,401):
    N=F(k); T=k*(k+1)//2; f=(k**3+4*k*k-5*k+2)//2; M=Fr(M2(k),2); base=k*(k*k+2*k-1)//2
    # closed form
    e={2:0,0:2}.get(k%4,1); best=Fr((k-2)**2-e*e,16)
    assert best==max(Fr(s*(k-2-2*s),2) for s in range(k)) and N==base+(k-1)*max(k-1,best)
    assert (N==f)==(k<=19) and N>=f==G(k,1)+T-1 and (k<19 or N==base+(k-1)*best)
    assert k*(T+k)-T<G(k,1)                                              # lower bound, four blocks
    assert T>2*k+1 and k*(k-1)//2>=2*k-1
    assert 3*k*k-k-1<=N and 3*k*k-2*k+1<=N and k*(k+1)<=N                # Case 1
    assert (2*k+1)*(k+1)<=N                                              # Case 2
    assert (3*k*k-k)//2+2*k+1<=N                                         # sums used in Lemma 3
    assert 7*k*k-3*k<=2*N                                                # Case 3, s=k-1
    assert N-G(k,k-2)>=T+k*(k-2) and (k-1)**2>=2*k                       # s=k-2
    for s in range(k):
        mu=M-Fr(s*(k-2-2*s),2); assert N-G(k,s)==(k-1)*mu>=0
        if s>k-3: continue
        if s in(0,1) or 2*s>=k-2: assert mu>=Fr(k,2)+s and mu>1; continue
        if s==2: assert mu>=5
        ka=k-s-2; assert 2*ka>=k-1 and 2*(s+2)<=k+1
        lam=(k-1)*(Fr(k,2)+(s if s>=3 else -3))-1
        if s>=3: assert 4*(k-s)-6<=lam and (k-1)<2*(k-s-1) and (k-1)<3*(k-s-3)
        a=(s+2)*lam/ka; b=5*lam/ka
        assert a<=(2*(k-3) if s==2 else (k+1)*(Fr(k,2)+s)); assert b<=(Fr(5*(k-3),2) if s==2 else 5*(k+2*s))
        assert k*k+k+2*k*s-b>=5*s+4*k-2                                  # (10)
        assert s*(T+k*s)-a-(k*k-k*s+s*s+3*s)>0                           # (12)
        assert (k-1)*(k-2)//2+(k-s)*(k-s-1)//2+s*(s+1)//2+2*s+2*k-1==k*k-k*s+s*s+3*s
        assert N>=4*(T+k*s)
print('all inequalities hold for k = 5..400')
