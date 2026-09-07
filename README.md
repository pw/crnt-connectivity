# crnt-connectivity

Verification code and a Lean 4 formalization for the paper

> **Multistationarity regions of one-species reaction networks are connected for up to five reactions**
> Patrick White (independent researcher).
> Paper (draft): <https://read.byclaude.net/crnt-connectivity.pdf>

## The result

For a one-species mass-action network with rate constants `κ`, the steady states are the positive
roots of `f_κ(x) = Σ_i κ_i (p_i − m_i) x^{m_i}`, and the **multistationarity region** `M(G)` is the
set of `κ` for which `f_κ` has ≥ 2 distinct positive roots.

McClure & Shiu (*J. Symb. Comput.* **125** (2024) 102323; arXiv:2303.03960) proved `M(G)` is
connected for one species with ≤ 3 reactions, exhibited a one-species 6-reaction network whose
region is disconnected, and left the **4- and 5-reaction cases open** (their §6). This repository
backs the resolution:

> **`M(G)` is connected whenever `r ≤ 5`, and `r = 6` is the first reaction count at which a
> disconnected region can occur — realized uniquely by the all-mixed quadratic mechanism that their
> six-reaction example instantiates.**

The proof reduces `M(G)`, via a linear quotient with convex fibers, to a sign-region problem in
coefficient space; the analytic core is a sign-region connectivity lemma (≥ 2 sign changes ⇒
nonempty and path-connected; ≤ 1 ⇒ empty), and a finite, support-independent enumeration over sign
signatures identifies the unique disconnecting mechanism. The positive answer (`r ≤ 5`) uses only the
logically one-sided **soundness** half of the method (every graph edge is backed by an explicit
path, so a "connected" verdict is never a false positive); the single disconnected case is certified
separately by an explicit separating invariant.

## Layout

```
python/   exact combinatorial verification (no floating point, no sampling)
lean/     Lean 4 + Mathlib formalization of the analytic core (Lemma 1)
```

### `python/` — exact enumeration

| file | what it is |
|---|---|
| `crnt_verify2.py` | **canonical** verifier: the exact orthant-graph enumeration. Tests the two controls, then all 275 sign signatures with `s = 3..6`, `s+b ≤ 6`; prints the unique disconnected signature and `r* = 6`. |
| `crnt_classify_check.py` | **exhaustive** check of the classification theorem: for EVERY signature in {+,-,0}^s (not only those realizable with few reactions), confirms (a) two occupied patterns differing in one coordinate are always adjacent and (b) the orthant graph is connected except for s=3, (0,0,0). `python3 python/crnt_classify_check.py 10` runs s=1..10 (78,732 signatures, ~90 s); exit 1 on any counterexample. |
| `crnt_lab.py` | exact Sturm root-counting oracle for `f_κ`, calibrated on the McClure–Shiu disconnected example `G*`. |
| `crnt_probe_r4.py` | direct probe of the `r = 4` case. |
| `crnt_diag.py` | diagnostics / scratch checks. |
| `crnt_verify_pro.py` | **deprecated.** The original *sampling* verifier, kept for the record: it once produced a spurious disconnection on the `(+,−,+,*,−)` pattern. It is superseded by `crnt_verify2.py`, whose exact combinatorial method has no sampling artifacts. The bug — and the positive control (`G*`) that caught it — is part of why the canonical verifier is structured the way it is. |

Reproduce the headline (pure standard-library Python 3):

```
$ python3 python/crnt_verify2.py
CONTROLS
  G* (*,*,*): orthants=2 components=2 -> DISCONNECTED  [OK]  (expect disconnected)
  flagged (+,-,+,*,-): orthants=2 components=1 -> connected  [OK]  (expect connected)

FULL ENUMERATION (sign-type vectors, s=3..6, s+b<=6; connectivity is support-independent)
  signatures tested: 275
  DISCONNECTED signatures: 1
  r* = min(s+b) over disconnected = 6
  minimal (s+b=r*) disconnected signatures:
    s+b=6 (s=3,b=3) types=(0, 0, 0) orthants=2 comps=2
...
```

Connectivity of the orthant graph depends only on the sign combinatorics `(s; which sources are
mixed)`, not on the actual exponent values, so this finite enumeration settles every one-species
network at once.

### `lean/` — formal verification of the analytic core

`CRNTConnectivity.lean` formalizes **Lemma 1** (the only genuinely analytic step):

- `region_isPathConnected` — the sign region is path-connected when the pattern has ≥ 2 sign changes;
- `region_empty_of_signChanges_lt_two` — and empty when it has < 2.

Both are proved **sorry-free**. `#print axioms` on `region_isPathConnected`, `F_nonempty_iff`,
`region_empty_of_signChanges_lt_two`, and `exists_continuous_section` returns only
`[propext, Classical.choice, Quot.sound]` (the three standard foundational axioms; no `sorryAx`).

Build (Lean toolchain `v4.30.0`, Mathlib `v4.30.0`):

```
cd lean
lake exe cache get      # fetch the Mathlib build cache
lake build CRNT
```

(The file `import Mathlib`, so the first build downloads Mathlib; the cache step makes it fast.)

## A note on method

Every load-bearing claim here is checked two independent ways: the analytic lemma is machine-checked
in Lean, and the combinatorics are settled by exact enumeration validated against a known positive
control (the McClure–Shiu disconnected example). An independent network-level brute force over all
one-species networks with `r ≤ 5` agrees (all connected; first disconnection at `r = 6`, unique).

The construction came out of an AI-assisted research process the author directs: a language model
proposed candidate constructions, and every load-bearing claim was then verified independently — by
Lean formalization, by exact computation on a validated control, and by elementary argument written
out in the paper. The certificate of correctness is the formal proof and the independent computation,
not the provenance of the construction; the author takes full responsibility for correctness.

## License

MIT (see `LICENSE`).
