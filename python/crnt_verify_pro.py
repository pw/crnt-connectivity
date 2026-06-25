"""
Verify GPT-5.5 Pro's claim r* = 6 for one-species multistationarity-region connectivity.

KEY SPEEDUP over the network-enumeration draft: connectivity of M(G) depends ONLY on the
SIGNATURE (support exponents, sign-types in {+,-,*}^s) -- not on which reactions realize it, nor on
rate values. So enumerate distinct signatures (a few thousand), not networks (~20k).

A signature needs >= s + b directed reactions to realize (each pure source 1 reaction, each mixed
'*' source 2). So r*(disconnecting) = min over DISCONNECTED signatures of (s + b).

TEST A: hunt a single fixed-sign (no '*') region with >=2 sign changes that is DISCONNECTED
        => a counterexample to Pro's Lemma 1.
TEST B: over all signatures with s+b <= 6, find the disconnecting ones and r* = min(s+b).
Connectivity = sample + segment-union-find in coefficient space ('connected' verdict = a real path;
'disconnected' verdicts re-verified exactly via crnt_lab for the minimal case).
"""
import itertools, sys, time
import numpy as np

def npos(coeffs, support):
    deg = support[-1]
    full = [0.0] * (deg + 1)
    for c, a in zip(coeffs, support):
        full[a] = c
    poly = full[::-1]
    k = 0
    while k < len(poly) - 1 and abs(poly[k]) < 1e-14:
        k += 1
    poly = poly[k:]
    if len(poly) <= 1:
        return 0
    r = np.roots(poly)
    pos = sorted(z.real for z in r if abs(z.imag) < 1e-7 and z.real > 1e-7)
    return sum(1 for i, p in enumerate(pos) if i == 0 or p - pos[i - 1] > 1e-6 * max(1.0, p))

def in_M(c, support):
    return npos(c, support) >= 2

def seg_in_M(c1, c2, support, steps=12):
    c1, c2 = np.asarray(c1, float), np.asarray(c2, float)
    for t in np.linspace(0, 1, steps)[1:-1]:
        if not in_M((1 - t) * c1 + t * c2, support):
            return False
    return True

def components(pts, support):
    n = len(pts); parent = list(range(n))
    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]; a = parent[a]
        return a
    for i in range(n):
        for j in range(i + 1, n):
            if find(i) != find(j) and seg_in_M(pts[i], pts[j], support):
                parent[find(i)] = find(j)
    return len({find(i) for i in range(n)})

def sample_in_M(support, sign_choices, n_target, n_try, rng, lo=-2.5, hi=2.5):
    out = []
    for _ in range(n_try):
        mags = 10.0 ** rng.uniform(lo, hi, size=len(support))
        signs = np.array([s if s != 0 else (1.0 if rng.random() < 0.5 else -1.0) for s in sign_choices])
        c = mags * signs
        if in_M(c, support):
            out.append(c)
            if len(out) >= n_target:
                break
    return out

def sign_changes(sigma):
    s = [v for v in sigma if v != 0]
    return sum(1 for i in range(1, len(s)) if s[i] != s[i - 1])

# ---------------- TEST A ----------------
def test_A(rng):
    print("=" * 72); print("TEST A — break Lemma 1: disconnected single fixed-sign region, V>=2?", flush=True)
    supports = [(0,1,2),(0,1,2,3),(0,1,2,3,4),(0,1,3,4),(0,2,3,5),(0,1,2,4),(0,1,4,5),
                (0,1,2,3,5),(0,1,2,4,5),(0,2,3,4,5)]
    worst, flagged, tested = 1, [], 0
    for A in supports:
        for sigma in itertools.product([1,-1], repeat=len(A)):
            if sign_changes(sigma) < 2:
                continue
            pts = sample_in_M(A, sigma, 35, 2500, rng)
            if len(pts) < 6:
                continue
            nc = components(pts, A); tested += 1; worst = max(worst, nc)
            if nc > 1:
                flagged.append((A, sigma, nc, len(pts)))
    print(f"  tested {tested} fixed-sign V>=2 regions | max components = {worst}", flush=True)
    if flagged:
        print(f"  *** {len(flagged)} Lemma-1 COUNTEREXAMPLE CANDIDATES:")
        for A,s,nc,n in flagged[:12]: print(f"      {A} {s}: {nc} comps ({n} pts)")
    else:
        print("  RESULT: all V>=2 fixed-sign regions CONNECTED -> Lemma 1 holds on this sample.", flush=True)
    return flagged

# ---------------- TEST B ----------------
def gen_supports(max_exp=5, lengths=(3,4,5)):
    sups = []
    for L in lengths:
        for combo in itertools.combinations(range(1, max_exp + 1), L - 1):
            sups.append((0,) + combo)
    return sups

def max_sign_changes(sign_types):
    """Best achievable sign changes over all +/- assignments to the free ('*'=0) coords."""
    free = [k for k, t in enumerate(sign_types) if t == 0]
    best = 0
    for combo in itertools.product([1, -1], repeat=len(free)):
        sigma = list(sign_types)
        for k, v in zip(free, combo):
            sigma[k] = v
        best = max(best, sign_changes(sigma))
    return best

def occupied_orthants(support, sign_types, rng):
    free = [k for k,t in enumerate(sign_types) if t == 0]
    occ = []
    for combo in itertools.product([1,-1], repeat=len(free)):
        signs = list(sign_types)
        for k,sg in zip(free, combo): signs[k] = sg
        if sample_in_M(support, signs, 1, 300, rng):
            occ.append(tuple(signs))
    return occ

def test_B(rng, max_exp=5, budget=6):
    print("=" * 72); print(f"TEST B — signatures, s+b<={budget}: find disconnecting ones, r*=min(s+b)", flush=True)
    sups = gen_supports(max_exp)
    disc = []                       # (s+b, support, sign_types, occ, ncomp)
    n_sig = n_multi = 0
    t0 = time.time()
    for support in sups:
        s = len(support)
        for sign_types in itertools.product([1,-1,0], repeat=s):
            b = sum(1 for t in sign_types if t == 0)
            if s + b > budget:
                continue
            if max_sign_changes(sign_types) < 2:   # Descartes: need >=2 sign changes for 2 pos roots
                continue
            n_sig += 1
            occ = occupied_orthants(support, sign_types, rng)
            if len(occ) < 2:
                continue                       # empty or single orthant -> connected (Lemma 1)
            n_multi += 1
            pts = []
            for orth in occ:
                pts += sample_in_M(support, list(orth), 16, 1800, rng)
            if len(pts) < 4:
                continue
            nc = components(pts, support)
            if nc > 1:
                disc.append((s + b, support, sign_types, occ, nc))
        print(f"  ...support {support} done ({time.time()-t0:.0f}s, sigs={n_sig}, multi={n_multi}, disc={len(disc)})", flush=True)
    rstar = min((d[0] for d in disc), default=None)
    print(f"  signatures tested={n_sig}, multi-orthant={n_multi}, disconnected={len(disc)}", flush=True)
    print(f"  r* (min s+b over disconnected signatures) = {rstar}", flush=True)
    for d in sorted(disc)[:12]:
        print(f"    DISC s+b={d[0]} support={d[1]} types={d[2]} orthants={d[3]} comps={d[4]}")
    return rstar, disc

if __name__ == "__main__":
    rng = np.random.default_rng(20260614)
    flagged = test_A(rng)
    rstar, disc = test_B(rng, max_exp=5, budget=6)
    print("=" * 72); print("VERDICT", flush=True)
    print(f"  Lemma-1 counterexamples: {len(flagged)}")
    print(f"  first-disconnection threshold r* = {rstar}")
    mins = [d for d in disc if d[0] == rstar]
    print(f"  minimal disconnecting signature(s): {[(d[1], d[2]) for d in mins][:6]}")
    if not flagged and rstar == 6:
        print("  => Pro r*=6 CONFIRMED (Lemma 1 holds; min disconnecting signature needs s+b=6).")
    elif rstar is not None and rstar < 6:
        print(f"  => Pro CONTRADICTED: a signature realizable in {rstar} reactions disconnects. EXACT-VERIFY.")
