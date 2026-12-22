import sys,collections
k=int(sys.argv[1]); N=(k**3+4*k*k-5*k+2)//2
src=open('look.py').read().split('leaves=nodes')[0]; sys.argv=['x',str(k),str(N),'0']; exec(src)
C=collections.Counter(); ex={}
# branch on 2,3,4,... strictly in order; record how many of each colour were chosen when forced reasoning closes the case
def go(A,B,x,ca,cb):
    for c in(0,1):
        a,b=(ca+1,cb) if c==0 else (ca,cb+1)
        A2,B2=(A|1<<x,B) if c==0 else (A,B|1<<x)
        z=close(A2,B2)
        if z is None: C[a,b,'A' if c==0 else 'B']+=1
        else: go(A2,B2,x+1,a,b)
go(2,0,2,1,0)
da=collections.Counter(); 
for (a,b,l),v in C.items(): da[l,(a if l=='A' else b)]+=v
print(f'k={k} leaves={sum(C.values())} last colour placed & size of that class when closed:',dict(da))
