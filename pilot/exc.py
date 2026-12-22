# how many extra cases do the exceptions need?
import sys,random,time
k=int(sys.argv[1]); SECS=float(sys.argv[2]); N=(k**3+4*k*k-5*k+2)//2
src=open('look.py').read().split("try:\n    s=close(2,0)")[0]; sys.argv=['x',str(k),str(N),'1e9']; exec(src)
random.seed(7*k); T=time.time(); res=[]; n=0
while time.time()-T<SECS:
    A,B,x=2,0,2; p=random.choice([.1,.2,.3,.7,.8,.9])
    while bin(A).count('1')<k+1 and bin(B).count('1')<k+1:
        if random.random()<p: A|=1<<x
        else: B|=1<<x
        x+=1
    n+=1; z=close(A,B)
    if z is not None: leaves=0; go(z[0],z[1],0); res.append(leaves)
print(f'k={k}: {n} trials, {len(res)} exceptions, all closed; extra cases needed: max {max(res,default=0)}')
