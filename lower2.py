from lower import ok
from proof import F,G,find
def extremal(k):
    N=F(k); T=k*(k+1)//2; s=max(range(1,k),key=lambda s:G(k,s))
    if G(k,s)==N: sig=T+k*s; return [list(range(1,s+1))+list(range(sig,N)),list(range(s+1,sig))],'3 blocks'
    sig=T+k; c=G(k,1); return [[1]+list(range(sig,c)),list(range(2,sig))+list(range(c,N))],'4 blocks'
prev=None
for k in range(5,41):
    A,t=extremal(k); assert sorted(A[0]+A[1])==list(range(1,F(k))) and ok(A,k),k
    # control: with N lowered by one the proof program must be unable to finish on this colouring
    col={v:0 for v in A[0]}; col.update({v:1 for v in A[1]})
    try: find(k,lambda i:col[i]); bad=True
    except (AssertionError,KeyError): bad=False
    assert not bad
    if t!=prev: print('from k =',k,t); prev=t
print('valid colourings of 1..F(k)-1 for k=5..40;  F:',[F(k) for k in range(5,26)])
