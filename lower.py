# Checks colourings straight from the definition: no colour class may contain k distinct members and their sum.
def ok(classes,k):
    for A in classes:
        r=[1]+[0]*k; S=0
        for x in A: S|=1<<x
        M=(1<<max(A)+1)-1
        for x in A:
            for j in range(k,0,-1): r[j]|=(r[j-1]<<x)&M
        if r[k]&S: return False
    return True
f=lambda k:(k**3+4*k*k-5*k+2)//2
def three(k,s):               # R={1..s} u [sig,c-1], B=[s+1,sig-1]
    sig=k*(k+1)//2+k*s; c=s*(s+1)//2+(k-s)*sig+(k-s)*(k-s-1)//2
    return sig,c
if __name__=='__main__':
    for k in (12,18,19,20,21,22,24,26):
        s=max(range(1,k//2),key=lambda s:three(k,s)[1]); sig,c=three(k,s)
        A=list(range(1,s+1))+list(range(sig,c)); B=list(range(s+1,sig))
        assert sorted(A+B)==list(range(1,c))
        print(f'k={k} s={s}: 1..{s} | {s+1}..{sig-1} | {sig}..{c-1}  valid={ok([A,B],k)}  one more number valid={ok([A+[c],B],k)}  gives WS>={c}  old formula {f(k)}', '<-- BEATS IT' if c>f(k) else '')
