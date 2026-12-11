#!/usr/bin/env python3
"""Generate exact real-polynomial certificates for Appendix C.2.

Source: arXiv:2605.22730v3, Appendix C.2, and the authors' MIT-licensed
https://github.com/QuanyuTang/graph-p-energy-certificates/blob/main/core/verify_scalar_envelope.sage
The generated identity and the nonnegative summands are checked by Lean;
this generator is not trusted by the resulting theorem.
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path


def add(*args):
    n = max(map(len, args))
    return [sum((p[i] for p in args if i < len(p)), Q(0)) for i in range(n)]


def scale(c, p):
    return [c*x for x in p]


def mul(p, q):
    r = [Q(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i+j] += a*b
    return r


def power(p, n):
    out = [Q(1)]
    for _ in range(n):
        out = mul(out, p)
    return out


def bernstein_scaled(p, lo, hi):
    n = len(p)-1
    c = add(*(scale(v, power([lo, hi-lo], j)) for j, v in enumerate(p)))
    return [sum(c[j]*Q(comb(k,j)*comb(n,k),comb(n,j)) for j in range(k+1)) for k in range(n+1)]


def number(q):
    q = Q(q)
    return str(q.numerator) if q.denominator == 1 else f'({q.numerator} / {q.denominator})'


t = [Q(0),Q(1)]
A = add([1812],scale(-7,power(t,4)))
B = add([4001],scale(-4,power(t,4)))
K = [625,125,25,5]
L = add(scale(Q(1,2),mul(power(A,2),power(B,2))),scale(1000,power(A,3)))
C19 = Q(comb(39,19),20)
BK = mul(power(B,3),K)
G0 = [Q(7,2),-2]
base = power([Q(7,2),-1],2)
G1 = add(scale(3,mul(t,base)),[-5])
G2 = add(scale(320,mul(power(t,3),base)),[-1701])
F1 = add(mul(power(t,18),L),scale(-C19*Q(18**18,19**19),BK))
F2 = add(L,scale(-C19*Q(1,4**19),mul([4,-1],BK)))

checks = [
    ('G0', 'g0', G0, Q(0),Q(3,2),Q(1,2)),
    ('G1', 'g1', G1, Q(3,2),Q(2),Q(17,2)),
    ('G2', 'g2', G2, Q(2),Q(3),Q(459)),
    ('F1', 'f1', F1, Q(3),Q(72,19),Q(10**20)),
    ('F2a','f2', F2, Q(72,19),Q(74,19),Q(10**11)),
    ('F2b','f2', F2, Q(74,19),Q(75,19),Q(10**10)),
    ('F2c','f2', F2, Q(75,19),Q(151,38),Q(10**9)),
    ('F2d','f2', F2, Q(151,38),Q(4),Q(10**8)),
]

HEADER = '''module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Exact scalar certificates from Appendix C.2 of arXiv:2605.22730v3.
The public results prove the stated lower bound throughout each real interval.
Regenerate with `python3 scripts/generate_scalar_certificates.py`.
The coefficient generator is inspired by the authors' MIT-licensed `verify_scalar_envelope.sage`;
the generated polynomial identities and inequalities are checked by the Lean kernel. -/

@[expose] public noncomputable section

namespace PathEnergy.ScalarCertificate

def aPoly (t : ℝ) : ℝ := 1812 - 7*t^4
def bPoly (t : ℝ) : ℝ := 4001 - 4*t^4
def kPoly (t : ℝ) : ℝ := 5*(t^3 + 5*t^2 + 25*t + 125)
def lhat (t : ℝ) : ℝ := (1/2)*aPoly t^2*bPoly t^2 + 1000*aPoly t^3
def c19 : ℝ := 6892326441

def g0 (t : ℝ) : ℝ := 7/2 - 2*t
def g1 (t : ℝ) : ℝ := 3*t*(7/2-t)^2 - 5
def g2 (t : ℝ) : ℝ := 320*t^3*(7/2-t)^2 - 1701
def f1 (t : ℝ) : ℝ := t^18*lhat t - c19*(18^18/19^19)*bPoly t^3*kPoly t
def f2 (t : ℝ) : ℝ := lhat t - c19*(4-t)/4^19*bPoly t^3*kPoly t

'''


def render():
    lines = [HEADER.replace('6892326441',number(C19))]
    for label, fn, p, lo, hi, lower in checks:
        n = len(p)-1
        coeff = bernstein_scaled(add(p,[-lower]),lo,hi)
        assert len(coeff) == n+1 and min(coeff)>=0
        basis = [f'({number(c)} : ℝ) * x^{k} * (1-x)^{n-k}' for k,c in enumerate(coeff) if c]
        terms = '\n      + '.join(basis or ['0'])
        a,b,l = map(number,[lo,hi,lower])
        defs = f'{fn}, lhat, aPoly, bPoly, kPoly, c19' if fn.startswith('f') else fn
        lines.append(f'''/-- Appendix C.2, row {label}: certified lower bound on its entire interval. -/
theorem {label}_bound (t : ℝ) (ht0 : {a} ≤ t) (ht1 : t ≤ {b}) : {l} ≤ {fn} t := by
  let x : ℝ := (t - {a}) / ({b} - {a})
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : 0 ≤ 1 - x := by
    apply sub_nonneg.mpr
    dsimp [x]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < {b} - {a})).2
    linarith
  have htx : t = {a} + ({b} - {a}) * x := by dsimp [x]; ring
  have h : {fn} ({a} + ({b} - {a}) * x) - {l} =
      {terms} := by
    simp only [{defs}]
    ring
  rw [← htx] at h
  have hnonneg : 0 ≤ {fn} t - {l} := by rw [h]; positivity
  exact sub_nonneg.mp hnonneg

''')
    return ''.join(lines)+'end PathEnergy.ScalarCertificate\n'

if __name__ == '__main__':
    (Path(__file__).resolve().parents[1]/'PathEnergy'/'ScalarCertificates.lean').write_text(render())
