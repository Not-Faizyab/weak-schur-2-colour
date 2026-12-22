"""Block colourings for n >= 2 colours (Theorem 4 of the paper) and the extension by one more colour (Lemma 5),
checked from the definition, and compared with the three-colour bound (k^4 + 5k^3 - 8k + 4)/2 of Ahmed, Boza, Revuelta and Sanz (2023)."""
import itertools, sys
from lower import ok
from proof import F, G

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

def extend(cl, k):
    """Lemma 5: extend a good colouring of 1..W-1 by one more colour."""
    W = sum(map(len, cl)) + 1
    p = X = k*W + k*(k-1)//2
    new = []
    for c in cl:
        r = sum(sorted(c)[:k-1])
        new.append(list(c) + list(range(p, p+r)))
        p += r
    return p, new + [list(range(W, X))]

def optimal2(k):
    """an optimal 2-colouring: four blocks for k <= 18, three blocks for k >= 19"""
    T = k*(k+1)//2
    if k <= 18:
        g = G(k, 1)
        return [[1] + list(range(T+k, g)), list(range(2, T+k)) + list(range(g, g+T-1))]
    s = k//4
    return [list(range(1, s+1)) + list(range(T+k*s, G(k, s))), list(range(s+1, T+k*s))]

if __name__ == '__main__':
    tests = 0
    for k, n in ((3,3),(4,3),(5,3),(6,3),(8,3),(9,3),(3,4),(4,4),(3,5)):
        for z in itertools.product(range(min(k,4)), repeat=n-1):
            v = value(k, z)
            if v > 12000: continue
            a, cl = classes(k, z)
            assert a == v and sorted(sum(cl, [])) == list(range(1, v)) and ok(cl, k), (k, z)
            tests += 1
            if v < 4000 and all(len(c) >= k-1 for c in cl):
                w, ext = extend(cl, k)
                if w < 12000: assert sorted(sum(ext, [])) == list(range(1, w)) and ok(ext, k); tests += 1
    print(tests, 'block colourings and extensions valid, checked from the definition')
    for k in (5, 6, 7, 8, 9, 10): 
        w, cl = extend(optimal2(k), k); assert ok(cl, k)
    old = lambda k: (k**4 + 5*k**3 - 8*k + 4)//2
    cor6 = lambda k: (k+1)*F(k) + (k*k - 5*k + 2)//2
    for k in range(19, 60): assert extend(optimal2(k), k)[0] == cor6(k) if k < 30 else True
    assert cor6(19) == old(19) and all(cor6(k) > old(k) for k in range(20, 2001))
    print('Corollary 6 equals the 2023 bound at k = 19 and is larger for k = 20..2000')
    if '--slow' in sys.argv:
        w, cl = extend(optimal2(20), 20); print('k = 20: colouring of 1..%d, valid: %s' % (w-1, ok(cl, 20)))
    r = lambda k: range(max(0, k//6-4), min(k, k//6+6))
    print('  k   2023 bound   Corollary 6   Theorem 4 (best s1, s2)')
    for k in (19, 20, 24, 30, 38, 39, 50, 100): print('%3d %12d %13d %13d %s' % ((k, old(k), cor6(k)) + max((value(k, z), z) for z in itertools.product(r(k), repeat=2))))
