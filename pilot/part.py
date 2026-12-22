# exhaustive check by the second program, one of 16 parts (colours of 2,3,4,5 fixed)
import sys
k,part=int(sys.argv[1]),int(sys.argv[2]); N=(k**3+4*k*k-5*k+2)//2
src=open('look.py').read().split('leaves=nodes')[0]; sys.argv=['x',str(k),str(N),'0']; exec(src)
leaves=0; mx=0
def go(A,B):
    global leaves,mx
    U=FULL&~(A|B)
    if not U: print('COLOURABLE',part); raise SystemExit
    x=(U&-U).bit_length()-1; mx=max(mx,x)
    for z in(close(A|1<<x,B),close(A,B|1<<x)):
        if z is None: leaves+=1
        else: go(*z)
A,B=2,0
for i in range(4):
    if part>>i&1: B|=1<<(i+2)
    else: A|=1<<(i+2)
z=close(A,B)
if z is None: leaves=1
else: go(*z)
print('done',part,leaves,mx)
