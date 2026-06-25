"""Validate the validator. (1) Does crnt_verify_pro flag the KNOWN-disconnected G* signature
(*,*,*)/{0,1,2}? (2) Is the flagged (+,-,+,*,-)/{0,1,3,4,5} a real disconnection or a
straight-segment artifact? Resolve (2) exactly via root-continuity through the c3=0 stratum."""
import numpy as np, sympy as sp
from crnt_verify_pro import occupied_orthants, components, sample_in_M, in_M, npos
from crnt_lab import count_pos_roots_expr, x

rng = np.random.default_rng(7)

print("### (1) positive control: G* reduced signature (*,*,*) on support {0,1,2}")
sup, typ = (0, 1, 2), (0, 0, 0)
occ = occupied_orthants(sup, typ, rng)
print("  occupied orthants:", occ)
pts = []
for o in occ:
    got = sample_in_M(sup, list(o), 20, 4000, rng)
    print(f"    orthant {o}: sampled {len(got)} in-M points")
    pts += got
print("  total pts:", len(pts), " components:", components(pts, sup) if len(pts) >= 2 else "n/a")
print("  -> EXPECT 2 orthants, 2 components (G* is disconnected). If not, validator MISSES it.\n")

print("### (2) the flagged signature (+,-,+,*,-) on support {0,1,3,4,5}; c3 = x^4 coeff is free")
sup2, typ2 = (0, 1, 3, 4, 5), (1, -1, 1, 0, -1)
occ2 = occupied_orthants(sup2, typ2, rng)
print("  occupied orthants:", occ2)

# Exact root-continuity test through the c3=0 stratum.
# Stratum support {0,1,3,5} signs (+,-,+,-): find a rational point with >=2 SIMPLE positive roots,
# then check that adding +eps and -eps * x^4 keeps >=2 positive roots (=> connects both c3 sides).
def poly5(c0, c1, c2, c3, c4):
    return c0 + c1*x + c2*x**3 + c3*x**4 + c4*x**5

print("  searching c3=0 stratum (support {0,1,3,5}, signs +,-,+,-) for a 2-simple-root point...")
found = None
for _ in range(20000):
    c0 = sp.Rational(int(rng.integers(1, 50)), int(rng.integers(1, 50)))
    c1 = -sp.Rational(int(rng.integers(1, 50)), int(rng.integers(1, 50)))
    c2 = sp.Rational(int(rng.integers(1, 50)), int(rng.integers(1, 50)))
    c4 = -sp.Rational(int(rng.integers(1, 50)), int(rng.integers(1, 50)))
    if count_pos_roots_expr(poly5(c0, c1, c2, 0, c4)) >= 2:
        found = (c0, c1, c2, sp.Integer(0), c4)
        break
if not found:
    print("  (no stratum point found in budget)")
else:
    c0, c1, c2, _, c4 = found
    n0 = count_pos_roots_expr(poly5(c0, c1, c2, 0, c4))
    print(f"  stratum point c=({c0},{c1},{c2},0,{c4}): positive roots = {n0}")
    for eps in [sp.Rational(1, 100), sp.Rational(1, 1000), sp.Rational(1, 10)]:
        npp = count_pos_roots_expr(poly5(c0, c1, c2, eps, c4))   # c3 = +eps
        nmm = count_pos_roots_expr(poly5(c0, c1, c2, -eps, c4))  # c3 = -eps
        print(f"    c3=+{eps}: {npp} pos roots   c3=-{eps}: {nmm} pos roots")
    print("  -> if BOTH sides stay >=2 near the stratum, the two c3-orthants CONNECT through it")
    print("     (Lemma 1 gives each orthant + the stratum internally connected) => signature CONNECTED,")
    print("     and the Test-B '2 components' was a straight-segment artifact.")
