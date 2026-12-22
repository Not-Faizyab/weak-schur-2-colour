"""Every inequality used in the paper, in exact arithmetic, for 5 <= k <= 400 and every s.
(The proof itself covers all k >= 5; this is only a test for slips.)  N1 stands for N + 1 >= F(k)."""
from fractions import Fraction as Fr
from math import comb
from proof import M2, F, G
for k in range(5, 401):
    N1 = F(k); T = k*(k+1)//2; M = Fr(M2(k), 2); base = k*(k*k+2*k-1)//2
    # Theorem 1, Corollary 2, Theorem 3
    e = {2: 0, 0: 4}.get(k % 4, 1); inner = max(Fr(s*(k-2-2*s), 2) for s in range(k))
    assert inner == Fr((k-2)**2 - e, 16) and N1 == base + (k-1)*max(k-1, inner) and (inner >= k-1) == (k >= 19)
    assert (2*N1 == k**3+4*k*k-5*k+2) == (k <= 19) == (N1 == G(k,1)+T-1) and G(k,1)+T-1 == base+(k-1)**2
    best = [s for s in range(k) if G(k,s) == N1]
    assert best == ([] if k < 19 else [4] if k == 19 else [k//4-1, k//4] if k % 4 == 0 else [k//4])
    assert best == ([s for s in range(k) if k <= 4*s+4 and 4*s <= k] if k >= 19 else [])
    # Section 2
    assert k*(T+k)-T == G(k,1) - Fr((k-1)*(k-4), 2) < G(k,1)
    # Section 3
    assert 2*N1 - 2 >= k**3+4*k*k-5*k and k*(k-1)//2 >= 2*k and T > 2*k+1
    assert Fr(3*k*k-k, 2) + 2*k+1 <= N1-1
    # Cases 1, 2, 3a and s = k-2
    assert max(k*(k+1), 3*k*k-k-1, 3*k*k-2*k+1, (2*k+1)*(k+1)) <= N1-1
    assert 7*k*k-3*k < 2*N1 and 2*k-2 < (k-1)**2
    assert Fr((k-1)*(2*(k-1)+(k-2)**2), 2) == T+k*(k-2)+Fr((k-1)*(k*k-5*k+2), 2) > T+k*(k-2)
    assert N1-G(k,k-2) >= Fr((k-1)*(2*(k-1)+(k-2)**2), 2)
    for s in range(k):
        mu = M - Fr(s*(k-2-2*s), 2); assert N1-G(k,s) == (k-1)*mu >= 0
        if s > k-3: continue
        half = Fr(k,2)+s
        if s == 0: assert mu >= k-1 > half
        if s == 1: assert mu >= half and mu >= Fr(k+2,2) and (k-1)*half == T-1
        if 2*s >= k-2: assert mu-half >= Fr((2*s-k+2)*(s-1), 2) >= 0 and mu >= k-1
        if s in (0,1) or 2*s >= k-2: assert mu > Fr(k, k-1)
        if 2*s == k-2:                                                  # case (B)
            sg = T+k*s; assert 2*sg == 2*k*k-k and G(k,s) == base < N1 and k*sg-T >= G(k,s)
        if s < 2 or 2*s > k-3: continue
        if s == 2: assert mu >= 5
        ka = k-s-2; assert 2*ka >= k-1 and 2*(s+2) <= k+1
        lam = (k-1)*(Fr(k,2)+(s if s >= 3 else -3))                     # (11)
        assert (k-1)*(half-mu) <= lam
        if s >= 3: assert k >= 9 and 5*k-23 < lam and Fr(2*k,k+1) < 2 and Fr(2*k,k-3) <= 3 and 3*ka+2*(k-s-1) <= 5*k-23
        a = (s+2)*lam/ka; b = 5*lam/ka
        assert a <= (2*(k-3) if s == 2 else T+s*(k+1))                  # (12)
        assert b <= (Fr(5*(k-3),2) if s == 2 else 5*(k+2*s))            # (13)
        assert k*k+k+2*k*s-(Fr(5*(k-3),2) if s == 2 else 5*(k+2*s)) >= 5*s+4*k-2                       # (14)
        assert s*(T+k*s)-(2*(k-3) if s == 2 else T+s*(k+1))-(k*k-k*s+s*s+3*s) > 0                     # (16)
        assert comb(k-1,2)+comb(k-s,2)+s*(s+1)//2+2*s+2*k-1 == k*k-k*s+s*s+3*s
        assert 2*N1 >= 8*(k*k-k) and T+k*s <= k*k-k
        sg = T+k*s; assert k*sg-T-G(k,s) == ((s-1)*T-comb(k-s,2))+(k*s*s-s*(s+1)//2) >= 0              # case (C)
    if k >= 19:                                                          # Corollary 6
        assert 2*(k+1)*N1 + k*k-5*k+2 == k**4+5*k**3-8*k+4 + 2*(k*k-1)*(Fr((k-2)**2-e,16)-(k-1))
        for s in best:
            sg = T+k*s; red = s*(s+1)//2+sum(range(sg, sg+k-s-1)); blue = sum(range(s+1, s+k))
            assert red == N1-(sg+k-s-1) and blue == sg-(s+k) and red+blue == N1-2*k+1
    if k <= 19:                                                          # case (A)
        sg = T+k; top = k*sg-T
        assert 1+(k-1)*sg+comb(k-1,2) == G(k,1) and 1+(k-1)*top-comb(k-1,2) > G(k,1)+T-2
        assert 2*top > G(k,1)+2*T and k*sg == G(k,1)+T-Fr((k-1)*(k-4),2) >= G(k,1)
print('all inequalities hold for k = 5..400')
