# Colour {1..2k} only; either the class of 1 has >=k members or the other has >=k+1. Does forced reasoning ALONE give a contradiction at N=f(k)?
import sys,random,time
k=int(sys.argv[1]); SECS=float(sys.argv[2]); N=(k**3+4*k*k-5*k+2)//2+(int(sys.argv[3]) if len(sys.argv)>3 else 0)
src=open('look.py').read().split('leaves=nodes')[0]
sys.argv=['x',str(k),str(N),'0']; exec(src)
random.seed(k); t0=time.time(); n=bad=n2=bad2=0; ex=None
V=2*k
while time.time()-t0<SECS:
    p=random.choice([.3,.5,.7]); A=2; B=0; x=2
    m=random.random()
    while bin(A).count('1')<k+1 and bin(B).count('1')<k+1:
        if (random.random()<p): A|=1<<x
        else: B|=1<<x
        x+=1
    n+=1
    if close(A,B) is not None:
        bad+=1; ex=(list(bits(A)),list(bits(B)))
    # weaker hypothesis: keep only the full class, forget the other numbers
    C=A if bin(A).count('1')>=k+1 else B
    n2+=1; bad2+= close(C,0) is not None
print(f'k={k} N={N}: {n} random colourings of the first numbers, contradiction missing in {bad}; using the full class only, missing in {bad2}', ex if bad else '')
