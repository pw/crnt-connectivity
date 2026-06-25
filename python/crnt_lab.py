"""
crnt_lab.py — exact oracle for connectivity of one-species multistationarity regions.

Following McClure-Shiu (arXiv:2303.03960, J. Symb. Comput. 2024).

A one-species network is a list of directed reactions (m_i, p_i), meaning  m_i A -> p_i A,
m_i != p_i nonnegative integers. With rate constants kappa_i > 0 the mass-action steady-state
condition is  f_kappa(x) = sum_i kappa_i (p_i - m_i) x^{m_i} = 0,  x=[A]>0.
Positive steady states = positive roots of f_kappa. Multistationary at kappa iff >= 2 distinct
positive real roots. Multistationarity region M(G) = { kappa in R_{>0}^r : >= 2 positive roots }.

The atomic oracle (exact, Sturm-based) is num_positive_roots(): two-sided and decisive — it
REFUTES a claimed witness instantly. Disconnection of M(G) is established (per the paper) by two
kappa in M(G) plus a separating invariant; verify_disconnection() checks exactly that.
"""
import sympy as sp

x = sp.symbols('x')


# ---------- atomic exact root oracle ----------

def count_pos_roots_expr(expr):
    """Number of DISTINCT positive real roots of a univariate polynomial expr in x. Exact (Sturm)."""
    expr = sp.expand(expr)
    if expr == 0:
        return None  # identically zero -> degenerate (a continuum of steady states)
    P0 = sp.Poly(expr, x)
    kmin = min(m[0] for m in P0.monoms())           # strip the common x^kmin factor
    q = sp.expand(expr / x**kmin) if kmin > 0 else expr
    P = sp.Poly(q, x).sqf_part()                     # squarefree -> count DISTINCT roots
    n = P.count_roots(0, sp.oo)                      # real roots in [0, +oo], with multiplicity
    if P.eval(0) == 0:                               # subtract a root sitting exactly at 0
        n -= 1
    return n


def steady_state_poly(reactions, kappa):
    """f_kappa(x) = sum_i kappa_i (p_i - m_i) x^{m_i}."""
    # sympify keeps ints/Rationals/strings EXACT and also accepts symbols (for structural demos);
    # pass rate constants as ints/Fraction/str, never python floats, to stay exact.
    return sp.expand(sum(sp.sympify(k) * (p - m) * x**m for (m, p), k in zip(reactions, kappa)))


def num_positive_roots(reactions, kappa, return_roots=False):
    f = steady_state_poly(reactions, kappa)
    n = count_pos_roots_expr(f)
    if not return_roots:
        return n
    if f == 0:
        return None, []
    P0 = sp.Poly(f, x)
    kmin = min(m[0] for m in P0.monoms())
    q = sp.expand(f / x**kmin) if kmin > 0 else f
    roots = [r for r in sp.real_roots(sp.Poly(q, x)) if r > 0]
    return n, roots


def is_multistationary(reactions, kappa):
    n = num_positive_roots(reactions, kappa)
    return n is not None and n >= 2


def verify_disconnection(reactions, kappa1, kappa2, invariant):
    """
    Verify a Pro-supplied disconnection claim: both kappa in M(G), and `invariant` (a callable
    kappa -> number, claimed continuous & nonzero on M(G)) has STRICTLY OPPOSITE signs at the two
    witnesses. (Caller must separately argue the invariant is nonzero throughout M(G).)
    Returns a dict of the checks.
    """
    n1 = num_positive_roots(reactions, kappa1)
    n2 = num_positive_roots(reactions, kappa2)
    i1, i2 = sp.sign(invariant(kappa1)), sp.sign(invariant(kappa2))
    return {
        "kappa1_in_M": (n1 is not None and n1 >= 2), "kappa1_pos_roots": n1,
        "kappa2_in_M": (n2 is not None and n2 >= 2), "kappa2_pos_roots": n2,
        "invariant_signs": (i1, i2),
        "separated": (i1 * i2 == -1 and i1 != 0),
        "VERDICT_disconnected_witnessed": (n1 is not None and n1 >= 2 and n2 is not None and n2 >= 2
                                           and i1 * i2 == -1 and i1 != 0),
    }


# ---------- calibration ----------

if __name__ == "__main__":
    ok = True

    def check(label, got, want):
        global ok
        good = got == want
        ok = ok and good
        print(f"  [{'PASS' if good else 'FAIL'}] {label}: got {got}, want {want}")

    print("== root-counter unit tests ==")
    check("x^2-3x+2 = (x-1)(x-2)", count_pos_roots_expr(x**2 - 3*x + 2), 2)
    check("x^2-x+1 (no real)", count_pos_roots_expr(x**2 - x + 1), 0)
    check("x^2+1", count_pos_roots_expr(x**2 + 1), 0)
    check("x^2-2x+1=(x-1)^2 distinct", count_pos_roots_expr(x**2 - 2*x + 1), 1)
    check("x^3-3x^2+2x=x(x-1)(x-2)", count_pos_roots_expr(x**3 - 3*x**2 + 2*x), 2)
    check("x^2+x-2=(x-1)(x+2) one pos", count_pos_roots_expr(x**2 + x - 2), 1)

    print("== Prop 5.1 disconnected 6-reaction network G* ==")
    # kappa order = (k1L, k2L, k1R, k3L, k2R, k3R) matching '0 <-k1L- A <=k2L/k1R=> 2A <=k3L/k2R=> 3A -k3R-> 4A'
    G6 = [(1, 0),   # k1L : A -> 0
          (1, 2),   # k2L : A -> 2A
          (2, 1),   # k1R : 2A -> A
          (2, 3),   # k3L : 2A -> 3A
          (3, 2),   # k2R : 3A -> 2A
          (3, 4)]   # k3R : 3A -> 4A
    kU = [1, 3, 4, 1, 1, 2]
    kV = [3, 1, 1, 4, 2, 1]
    nU, rU = num_positive_roots(G6, kU, return_roots=True)
    nV, rV = num_positive_roots(G6, kV, return_roots=True)
    print(f"  f_kappa(U) = {steady_state_poly(G6, kU)}   positive roots {rU}")
    print(f"  f_kappa(V) = {steady_state_poly(G6, kV)}   positive roots {rV}")
    check("kU multistationary (2 pos roots)", nU, 2)
    check("kV multistationary (2 pos roots)", nV, 2)
    check("kU roots are {1,2}", sorted(rU), [1, 2])
    check("kV roots are {1,2}", sorted(rV), [1, 2])

    # separating invariant: A0 = k2L - k1L (sign flips between the two components U,V)
    A0 = lambda k: k[1] - k[0]
    res = verify_disconnection(G6, kU, kV, A0)
    print(f"  disconnection check: {res}")
    check("Prop 5.1 disconnection witnessed by A0 invariant", res["VERDICT_disconnected_witnessed"], True)

    # also confirm the full sign-component structure A2,A0 same sign, A1 opposite
    A1 = lambda k: k[3] - k[2]
    A2 = lambda k: k[5] - k[4]
    print(f"  U: (A0,A1,A2)=({A0(kU)},{A1(kU)},{A2(kU)})   V: (A0,A1,A2)=({A0(kV)},{A1(kV)},{A2(kV)})")
    check("U component signs (+,-,+)", (sp.sign(A0(kU)), sp.sign(A1(kU)), sp.sign(A2(kU))), (1, -1, 1))
    check("V component signs (-,+,-)", (sp.sign(A0(kV)), sp.sign(A1(kV)), sp.sign(A2(kV))), (-1, 1, -1))

    print("\n== sanity: a 4-reaction network is a QUADRINOMIAL steady-state poly ==")
    # {0 <-> A, 2A <-> 3A}: reactions 0->A, A->0, 2A->3A, 3A->2A  (the scout's concrete 4-rxn example)
    G4 = [(0, 1), (1, 0), (2, 3), (3, 2)]
    fk = steady_state_poly(G4, [sp.Symbol(f'k{i}') for i in range(4)])
    print(f"  f_kappa for {{0<->A, 2A<->3A}} = {fk}   (degree {sp.Poly(fk, x).degree()})")

    print("\n" + ("ALL CALIBRATION CHECKS PASSED" if ok else "*** SOME CHECKS FAILED ***"))
