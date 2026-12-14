#!/usr/bin/env python3
"""Finite checks of the closed-form arithmetic in MAC v4.5. Standard library only.
Run: python3 -I verify_MAC_v4.5_math.py   (exit status 1 if any check fails)

Scope, stated exactly: exact rational/integer arithmetic on the finite ranges named
in each line, except the optimised constants K*_q, which are reproduced numerically
(80-digit Decimal). Finite checks support, and do not replace, the proofs in the
manuscript. Not checked here: the operator inequalities of Theorems V, W, L*_q, C,
Lemma M, and the stored computations R80-R84 (see logs/)."""
import sys
from decimal import Decimal, localcontext
from fractions import Fraction as Fr
from itertools import product
from math import comb, isqrt
fails = 0
def check(name, ok):
    global fails
    print(("PASS " if ok else "FAIL ") + name)
    if not ok: fails += 1

# Theorems 5.1/C: K_0=1, K_q=2+2qK_{q-1}  (exact integers)
K = [1]
for q in range(1, 5): K.append(2 + 2*q*K[-1])
check("K_1..K_4 = 4,18,110,882 (exact)", K[1:5] == [4, 18, 110, 882])
# K*_q=(1+sqrt(q K*_{q-1}))^2 (numerical, 80 digits); K*_2 = 9+4 sqrt2 reproduced numerically (70-digit agreement, 80-digit Decimal)
with localcontext() as c:
    c.prec = 80
    Ks = [Decimal(1)]
    for q in range(1, 5): Ks.append((1 + (q*Ks[-1]).sqrt())**2)
    check("K*_1..K*_4 rounded = 4.00,14.66,58.23,264.45 (80-digit Decimal, numerical)",
          [str(x.quantize(Decimal('0.01'))) for x in Ks[1:5]] == ['4.00','14.66','58.23','264.45'])
    check("K*_2 = 9+4*sqrt(2) to 70 digits", abs(Ks[2] - (9 + 4*Decimal(2).sqrt())) < Decimal(10)**-70)
# u_q = 1-(1-1/m)^{q+1} = c_q/m^{q+1}; u_1, u_2 closed forms (exact, m=2..50, q=1..6)
ok = all(1 - (1 - Fr(1, m))**(q+1) == Fr(m**(q+1) - (m-1)**(q+1), m**(q+1))
         for m in range(2, 51) for q in range(1, 7))
ok &= all(1 - (1 - Fr(1, m))**2 == Fr(2*m-1, m*m) and 1 - (1 - Fr(1, m))**3 == Fr(3*m*m-3*m+1, m**3)
          for m in range(2, 51))
check("u_q = c_q/m^(q+1), u_1=(2m-1)/m^2, u_2=(3m^2-3m+1)/m^3 (exact, m<=50, q<=6)", ok)
# Lemma 1 (binomial lemma): m^q w_r <= c_q w'_r, equality iff r=0 (exact, q<=12, m<=19)
ok = True
for q in range(1, 13):
    for m in range(2, 20):
        a = m - 1; cq = m**(q+1) - a**(q+1)
        for r in range(q+1):
            k = q - r
            w = sum(comb(q+1, j)*a**j for j in range(k+1))
            wp = sum(comb(q, j)*a**j for j in range(k+1))
            gap = cq*wp - m**q*w
            ok &= gap >= 0 and (gap == 0) == (r == 0)
check("Lemma 1 (Lemma 3.3) inequality and equality case (exact, q<=12, m<=19)", ok)
# Corollary 4.7 at q=1: zero-sum code on Y^3, Y=Z_m. Reachable classes of weight<=1
# characters modulo the annihilator {(t,t,t)}: count 3m-2, so value (3m-2)/m^2 = u_1+(m-1)/m^2
ok = True
for m in range(2, 41):
    cls = set()
    for ch in product(range(m), repeat=3):
        if sum(1 for v in ch if v) <= 1:
            t = ch[2]; cls.add(((ch[0]-t) % m, (ch[1]-t) % m))
    ok &= len(cls) == 3*m - 2 and Fr(3*m-2, m*m) == Fr(2*m-1, m*m) + Fr(m-1, m*m)
check("Cor. 4.7 at q=1: |Reach_1|=3m-2, (3m-2)/m^2 = u_1+(m-1)/m^2 (exact, Z_m, m<=40)", ok)
# zero-sum code exactly 2q-wise: every 2q coordinates uniform, all 2q+1 not (exact, small cells)
ok = True
for q, m in [(1, 2), (1, 3), (1, 4), (2, 2), (2, 3)]:
    n = 2*q + 1
    C = [f for f in product(range(m), repeat=n) if sum(f) % m == 0]
    for drop in range(n):
        cnt = {}
        for f in C:
            key = f[:drop] + f[drop+1:]; cnt[key] = cnt.get(key, 0) + 1
        ok &= len(cnt) == m**(2*q) and len(set(cnt.values())) == 1
    ok &= len(C) < m**n
check("zero-sum code exactly 2q-wise (exact, (q,m) in {(1,2),(1,3),(1,4),(2,2),(2,3)})", ok)
# Theorem S: rho_{p,q} = C(p,q)(p-1)^q/p^{2q}; crossings rho > K_q/p (exact, primes < 1000)
def primes(n):
    s = bytearray([1])*(n+1); s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(n)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
P = primes(1000)
def rho(p, q): return Fr(comb(p, q)*(p-1)**q, p**(2*q))
for q, want in [(1, 7), (2, 41), (3, 673)]:
    ps = [p for p in P if p >= 2*q+1]
    bad = [p for p in ps if rho(p, q) > Fr(K[q], p)]
    first = bad[0] if bad else None
    check(f"Theorem S q={q}: rho > K_q/p exactly for primes {want}<=p<1000 (exact)",
          first == want and bad == [p for p in ps if p >= want])
ok = True
for q in range(1, 4):
    for p in [x for x in P if x >= 2*q+1][:40]:
        prod_ = Fr(1)
        for i in range(q): prod_ *= (1 - Fr(i, p))
        from math import factorial
        ok &= rho(p, q) == Fr(1, factorial(q))*prod_*(1 - Fr(1, p))**q
check("rho_{p,q} = (1/q!) prod_{i<q}(1-i/p) (1-1/p)^q (exact, q<=3, first 40 primes each)", ok)
# Positive parts: K_q (N-q)_+/m is >= 0 and equals 0 for N <= q
check("bounds use (N-q)_+: zero for N<=q (q<=4, N<=4)",
      all(K[q]*max(N-q, 0) == 0 for q in range(1, 5) for N in range(0, q+1)))
print("ALL CHECKS PASS" if fails == 0 else f"{fails} FAIL")
sys.exit(1 if fails else 0)
