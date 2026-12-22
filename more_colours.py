"""Block colourings for n >= 2 colours (Theorem 3 of the paper), checked from the definition, and compared with
the three-colour bound (k^4 + 5k^3 - 8k + 4)/2 of Ahmed, Boza, Revuelta and Sanz (2023)."""
import itertools
from lower import ok

def value(k, sizes):
    """a_n for small blocks of the given sizes: there is a good n-colouring of 1..a_n - 1."""
    p, a = 0, k*(k+1)//2 + k*sum(sizes)
    for s in sizes:
        a = s*p + s*(s+1)//2 + (k-s)*a + (k-s)*(k-s-1)//2
        p += s
    return a

def classes(k, sizes):
    S, p = sum(sizes), 0
    a = k*(k+1)//2 + k*S
    cl = [list(range(S+1, a))]
    for i, s in enumerate(sizes):
        b = value(k, sizes) if i == len(sizes)-1 else None
        nxt = s*p + s*(s+1)//2 + (k-s)*a + (k-s)*(k-s-1)//2
        cl.append(list(range(p+1, p+s+1)) + list(range(a, nxt)))
        a, p = nxt, p+s
    return a, cl

def best3(k):
    c = k//6
    r = range(max(0, c-4), min(k, c+6))
    return max((value(k, z), z) for z in itertools.product(r, repeat=2))

if __name__ == '__main__':
    tests = 0
    for k, n in ((3,3),(4,3),(5,3),(6,3),(8,3),(9,3),(3,4),(4,4),(3,5)):
        for z in itertools.product(range(min(k,4)), repeat=n-1):
            v = value(k, z)
            if v > 12000: continue
            a, cl = classes(k, z)
            assert a == v and sorted(sum(cl, [])) == list(range(1, v)) and ok(cl, k), (k, z)
            tests += 1
    print(tests, 'block colourings valid, checked from the definition')
    old = lambda k: (k**4 + 5*k**3 - 8*k + 4)//2
    assert all(best3(k)[0] <= old(k) for k in range(8, 24)) and all(best3(k)[0] > old(k) for k in range(24, 1001))
    print('better than the 2023 three-colour bound for 24 <= k <= 1000, not for 8 <= k <= 23')
    for k in (24, 30, 40, 60, 100): print(k, best3(k), old(k), round(best3(k)[0]/k**4, 4))
