"""
Reliable (combinatorial, exact) verification of Pro's r*=6, replacing the buggy sampling version.

Given Lemma 1 (a single fixed-sign region with >=2 sign changes is nonempty & connected -- Pro's
root-pair-incidence proof, generalizing Feliu-Telek), connectivity of M is PURELY COMBINATORIAL:

  * a sign-orthant is OCCUPIED  iff its sign vector has >= 2 sign changes (Descartes bound, achievable);
  * two occupied orthants are CONNECTED through a shared stratum iff dropping the coordinates in which
    they differ leaves a sign vector with >= 2 sign changes (then the stratum region is nonempty and
    contains a point whose polynomial alternates in sign at three positive points; that alternation
    survives small perturbations of the dropped coordinates to either sign -- a real path; see the
    paper's "alternation triple" lemma).

Components of that orthant graph = components of M. No floating point, no sampling artifacts.
A signature with s sources and b mixed ('*') sources needs >= s+b directed reactions, so
r* = min over DISCONNECTED signatures of (s+b).

Validated against the known control G* (must be disconnected, s+b=6) and the earlier false-positive.
"""
import itertools
from crnt_lab import count_pos_roots_expr, x  # exact, for final witness check

def sc(signs):
    return sum(1 for i in range(1, len(signs)) if signs[i] != signs[i - 1])

def analyze(sign_types):
    """sign_types in {+1,-1,0}^s (0='*'). Return (n_occupied_orthants, n_components)."""
    s = len(sign_types)
    free = [i for i, t in enumerate(sign_types) if t == 0]
    occ = []
    for combo in itertools.product([1, -1], repeat=len(free)):
        signs = list(sign_types)
        for i, v in zip(free, combo):
            signs[i] = v
        if sc(signs) >= 2:
            occ.append(tuple(signs))
    if len(occ) <= 1:
        return len(occ), 1
    parent = list(range(len(occ)))
    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]; a = parent[a]
        return a
    for i in range(len(occ)):
        for j in range(i + 1, len(occ)):
            diff = {k for k in range(s) if occ[i][k] != occ[j][k]}
            reduced = [occ[i][k] for k in range(s) if k not in diff]
            if sc(reduced) >= 2:                       # real stratum path
                parent[find(i)] = find(j)
    return len(occ), len({find(i) for i in range(len(occ))})

# ---- controls ----
print("CONTROLS")
for name, sig, exp in [("G* (*,*,*)", (0, 0, 0), "disconnected"),
                       ("flagged (+,-,+,*,-)", (1, -1, 1, 0, -1), "connected")]:
    nocc, nc = analyze(sig)
    verdict = "DISCONNECTED" if nc > 1 else "connected"
    ok = (verdict.lower().startswith("disc") and exp == "disconnected") or (nc == 1 and exp == "connected")
    print(f"  {name}: orthants={nocc} components={nc} -> {verdict}  [{'OK' if ok else 'MISMATCH'}]  (expect {exp})")

# ---- full enumeration: all sign-type signatures with s+b <= 6 ----
print("\nFULL ENUMERATION (sign-type vectors, s=3..6, s+b<=6; connectivity is support-independent)")
disc = []
n_tested = 0
for s in (3, 4, 5, 6):
    for sign_types in itertools.product([1, -1, 0], repeat=s):
        b = sum(1 for t in sign_types if t == 0)
        if s + b > 6:
            continue
        n_tested += 1
        nocc, nc = analyze(sign_types)
        if nc > 1:
            disc.append((s + b, s, b, sign_types, nocc, nc))

rstar = min((d[0] for d in disc), default=None)
print(f"  signatures tested: {n_tested}")
print(f"  DISCONNECTED signatures: {len(disc)}")
print(f"  r* = min(s+b) over disconnected = {rstar}")
print("  minimal (s+b=r*) disconnected signatures:")
for d in sorted(disc):
    if d[0] == rstar:
        print(f"    s+b={d[0]} (s={d[1]},b={d[2]}) types={d[3]} orthants={d[4]} comps={d[5]}")

# ---- exact witness check of one minimal disconnected signature: the all-mixed quadratic = G* ----
print("\nEXACT WITNESS (G* reduced quadratic, support {0,1,2}, all-mixed):")
# c0 + c1 x + c2 x^2 ; two non-adjacent occupied orthants (+,-,+) and (-,+,-)
wits = {"(+,-,+)": (2, -3, 1), "(-,+,-)": (-2, 3, -1)}
for label, (c0, c1, c2) in wits.items():
    n = count_pos_roots_expr(c0 + c1 * x + c2 * x**2)
    print(f"  {label}  c=({c0},{c1},{c2}) -> {n} positive roots")
print("  invariant sign(c0): + and - on the two pieces; they differ in ALL 3 signs (non-adjacent)")
print("  => no stratum path; M = 2 components. DISCONNECTED, realizable in s+b=6 reactions.")
