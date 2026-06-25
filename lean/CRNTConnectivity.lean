import Mathlib

/-!
# Lemma 1 — path-connectivity of a sign-pattern root region

Fix `s : ℕ`, strictly increasing exponents `a : Fin s → ℕ`, and a sign pattern
`σ : Fin s → ℝ` with each entry `±1`.  For a coefficient vector `c : Fin s → ℝ`
consider the (generalized) polynomial

`P c x = ∑ j, c j * x ^ (a j)`.

`Σ_σ` (here `region`) is the set of coefficient vectors lying in the open orthant
`σ j · c j > 0` for all `j`, for which `P c` has two distinct positive roots
`0 < u < v`.

**Lemma 1.** If `σ` has at least two adjacent sign changes (`2 ≤ signChanges σ`)
then `region` is path-connected; and if it has fewer than two, `region` is empty.

This file states Lemma 1 and decomposes it into sub-lemmas.  The tractable
*algebraic* pieces are proven rigorously:

* `P_apply_eq_sum_fiber` / `P_apply_mul_eq_sum_fiber_mul` — the reduction algebra
  rewriting `P c u` and `P c (u*t)` through the rescaled coefficients
  `d j = c j * u ^ (a j)`;
* `sign_pos_iff_fiber` — the orthant condition is preserved by that rescaling;
* `convex_orthant`, `convex_sumZero`, `convex_weightedSumZero` and
  `convex_fiber` (= **2a**) — convexity of the open orthant, of each hyperplane,
  and of the fiber `F t`.

The genuinely *analytic* pieces — the nonemptiness criterion (2b), the explicit
continuous section (3), and the final assembly (4) and main theorems — are now ALL
proven sorry-free (commits `e306381`, `194fbc0`).  `#print axioms` on
`region_isPathConnected`, `F_nonempty_iff`, `region_empty_of_signChanges_lt_two`, and
`exists_continuous_section` returns only `[propext, Classical.choice, Quot.sound]`.
-/

open scoped BigOperators
open Set

namespace CRNTConnectivity

variable {s : ℕ}

/-- The generalized polynomial `P c x = ∑ j, c j * x ^ (a j)`. -/
noncomputable def P (a : Fin s → ℕ) (c : Fin s → ℝ) (x : ℝ) : ℝ :=
  ∑ j, c j * x ^ (a j)

/-- `(G, c)` (or rather `c`) has two distinct positive roots of `P`. -/
def TwoPosRoots (a : Fin s → ℕ) (c : Fin s → ℝ) : Prop :=
  ∃ u v : ℝ, 0 < u ∧ u < v ∧ P a c u = 0 ∧ P a c v = 0

/-- The region `Σ_σ`: the open orthant `σ j · c j > 0` intersected with the
locus where `P c` has two distinct positive roots. -/
def region (a : Fin s → ℕ) (σ : Fin s → ℝ) : Set (Fin s → ℝ) :=
  { c | (∀ j, σ j * c j > 0) ∧ TwoPosRoots a c }

/-- Number of adjacent sign changes of `σ`: the number of indices `i : Fin s`
with `i + 1 < s` for which `σ i` and `σ (i+1)` have opposite signs.  We index the
"adjacent pairs" by `i : Fin s` together with the proof `i.val + 1 < s`, using
`σ ⟨i.val + 1, _⟩` for the successor entry. -/
noncomputable def signChanges (σ : Fin s → ℝ) : ℕ :=
  (Finset.univ.filter
    (fun i : Fin s => ∃ h : i.val + 1 < s, σ i * σ ⟨i.val + 1, h⟩ < 0)).card

/-! ## 1. Reduction algebra (proven)

For `u > 0` set `d j = c j * u ^ (a j)`.  Then `P c u = ∑ j, d j` and, for any
`t`, `P c (u*t) = ∑ j, d j * t ^ (a j)`.  Also the orthant condition transfers:
`σ j * c j > 0 ↔ σ j * d j > 0`, since `u ^ (a j) > 0`. -/

/-- The rescaled ("fiber") coefficients `d j = c j * u ^ (a j)`. -/
noncomputable def fiberCoeff (a : Fin s → ℕ) (c : Fin s → ℝ) (u : ℝ) : Fin s → ℝ :=
  fun j => c j * u ^ (a j)

@[simp] theorem fiberCoeff_apply (a : Fin s → ℕ) (c : Fin s → ℝ) (u : ℝ) (j : Fin s) :
    fiberCoeff a c u j = c j * u ^ (a j) := rfl

/-- `P c u = ∑ j, d j` where `d = fiberCoeff a c u`. -/
theorem P_apply_eq_sum_fiber (a : Fin s → ℕ) (c : Fin s → ℝ) (u : ℝ) :
    P a c u = ∑ j, fiberCoeff a c u j := by
  simp only [P, fiberCoeff_apply]

/-- `P c (u*t) = ∑ j, d j * t ^ (a j)` where `d = fiberCoeff a c u`.  This is the
key rescaling: `(u*t) ^ (a j) = u ^ (a j) * t ^ (a j)` by `mul_pow`. -/
theorem P_apply_mul_eq_sum_fiber_mul (a : Fin s → ℕ) (c : Fin s → ℝ) (u t : ℝ) :
    P a c (u * t) = ∑ j, fiberCoeff a c u j * t ^ (a j) := by
  simp only [P, fiberCoeff_apply]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [mul_pow]
  ring

/-- The orthant condition is preserved by the rescaling `d j = c j * u ^ (a j)`
when `u > 0` (then `u ^ (a j) > 0`). -/
theorem sign_pos_iff_fiber (a : Fin s → ℕ) (σ c : Fin s → ℝ) {u : ℝ} (hu : 0 < u)
    (j : Fin s) : σ j * c j > 0 ↔ σ j * fiberCoeff a c u j > 0 := by
  have hpow : (0 : ℝ) < u ^ (a j) := pow_pos hu _
  rw [fiberCoeff_apply, show σ j * (c j * u ^ (a j)) = (σ j * c j) * u ^ (a j) from by ring]
  exact (mul_pos_iff_of_pos_right hpow).symm

/-! ## 2. The fiber `F t` and its convexity (2a proven)

`F t = { d | (∀ j, σ j · d j > 0) ∧ (∑ j, d j = 0) ∧ (∑ j, d j · t ^ (a j) = 0) }`.

This is the intersection of the open orthant with two hyperplanes, hence convex. -/

/-- The fiber `F t`. -/
def F (a : Fin s → ℕ) (σ : Fin s → ℝ) (t : ℝ) : Set (Fin s → ℝ) :=
  { d | (∀ j, σ j * d j > 0) ∧ (∑ j, d j = 0) ∧ (∑ j, d j * t ^ (a j) = 0) }

/-- The single-coordinate map `d ↦ σ j * d j` is linear (`Fin s → ℝ` is an ℝ-module). -/
theorem isLinear_signCoord (σ : Fin s → ℝ) (j : Fin s) :
    IsLinearMap ℝ (fun d : Fin s → ℝ => σ j * d j) where
  map_add x y := by simp [mul_add]
  map_smul r x := by simp [mul_left_comm]

/-- The open orthant `{d | ∀ j, σ j · d j > 0}` is convex: it is the intersection
over `j` of the open halfspaces `{d | 0 < σ j · d j}`. -/
theorem convex_orthant (σ : Fin s → ℝ) :
    Convex ℝ { d : Fin s → ℝ | ∀ j, σ j * d j > 0 } := by
  have h : { d : Fin s → ℝ | ∀ j, σ j * d j > 0 }
      = ⋂ j, { d : Fin s → ℝ | (0 : ℝ) < σ j * d j } := by
    ext d; simp [Set.mem_iInter]
  rw [h]
  exact convex_iInter (fun j => convex_halfSpace_gt (isLinear_signCoord σ j) 0)

/-- The map `d ↦ ∑ j, d j` is linear. -/
theorem isLinear_sum :
    IsLinearMap ℝ (fun d : Fin s → ℝ => ∑ j, d j) where
  map_add x y := by simp [Finset.sum_add_distrib]
  map_smul r x := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]

/-- The map `d ↦ ∑ j, d j * t ^ (a j)` is linear. -/
theorem isLinear_weightedSum (a : Fin s → ℕ) (t : ℝ) :
    IsLinearMap ℝ (fun d : Fin s → ℝ => ∑ j, d j * t ^ (a j)) where
  map_add x y := by
    simp only [Pi.add_apply, add_mul]
    rw [Finset.sum_add_distrib]
  map_smul r x := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _; ring

/-- The hyperplane `{d | ∑ j, d j = 0}` is convex (kernel of a linear map). -/
theorem convex_sumZero :
    Convex ℝ { d : Fin s → ℝ | (∑ j, d j) = 0 } :=
  convex_hyperplane isLinear_sum 0

/-- The hyperplane `{d | ∑ j, d j * t ^ (a j) = 0}` is convex. -/
theorem convex_weightedSumZero (a : Fin s → ℕ) (t : ℝ) :
    Convex ℝ { d : Fin s → ℝ | (∑ j, d j * t ^ (a j)) = 0 } :=
  convex_hyperplane (isLinear_weightedSum a t) 0

/-- **2a.** The fiber `F t` is convex. -/
theorem convex_fiber (a : Fin s → ℕ) (σ : Fin s → ℝ) (t : ℝ) :
    Convex ℝ (F a σ t) := by
  have h : F a σ t
      = { d : Fin s → ℝ | ∀ j, σ j * d j > 0 }
        ∩ { d : Fin s → ℝ | (∑ j, d j) = 0 }
        ∩ { d : Fin s → ℝ | (∑ j, d j * t ^ (a j)) = 0 } := by
    ext d
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  rw [h]
  exact ((convex_orthant σ).inter convex_sumZero).inter (convex_weightedSumZero a t)

/-! ## Auxiliary finite-dimensional construction

The continuous section below is built from one alternating triple of signs.  A
coordinate spike keeps the finite-sum algebra small: sums and weighted sums of
spikes reduce to one coordinate. -/

/-- A vector supported at one coordinate. -/
noncomputable def spike (i : Fin s) (x : ℝ) : Fin s → ℝ :=
  fun j => if j = i then x else 0

@[simp] theorem spike_apply_self (i : Fin s) (x : ℝ) : spike i x i = x := by
  simp [spike]

theorem spike_apply_ne {i j : Fin s} (x : ℝ) (h : j ≠ i) : spike i x j = 0 := by
  simp [spike, h]

theorem sum_spike (i : Fin s) (x : ℝ) : (∑ j, spike i x j) = x := by
  classical
  simpa [spike] using
    (Finset.sum_ite_eq' (s := Finset.univ) (a := i) (b := fun _ : Fin s => x))

theorem weighted_sum_spike (i : Fin s) (x : ℝ) (w : Fin s → ℝ) :
    (∑ j, spike i x j * w j) = x * w i := by
  classical
  simpa [spike] using
    (Finset.sum_ite_eq' (s := Finset.univ) (a := i)
      (b := fun j : Fin s => x * w j))

theorem spike_continuousOn {u : Set ℝ} {f : ℝ → ℝ} (i : Fin s)
    (hf : ContinuousOn f u) : ContinuousOn (fun t => spike i (f t)) u := by
  rw [continuousOn_pi]
  intro j
  by_cases h : j = i
  · subst h
    simpa [spike] using hf
  · simp [spike, h, continuousOn_const]

/-- A triple `p < q < r` whose signs alternate, with the endpoints having the
same sign. -/
structure AltTriple (σ : Fin s → ℝ) where
  p : Fin s
  q : Fin s
  r : Fin s
  hpq : p < q
  hqr : q < r
  hq : σ q = -σ p
  hr : σ r = σ p

namespace AltTriple

variable {σ : Fin s → ℝ} (T : AltTriple σ)

theorem hpr : T.p < T.r := lt_trans T.hpq T.hqr

theorem ne_pq : T.p ≠ T.q := ne_of_lt T.hpq

theorem ne_pr : T.p ≠ T.r := ne_of_lt T.hpr

theorem ne_qr : T.q ≠ T.r := ne_of_lt T.hqr

end AltTriple

theorem sigma_sq_eq_one (σ : Fin s → ℝ) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (j : Fin s) :
    σ j * σ j = 1 := by
  rcases hσ j with h | h <;> rw [h] <;> norm_num

theorem sigma_ne_zero (σ : Fin s → ℝ) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (j : Fin s) :
    σ j ≠ 0 := by
  rcases hσ j with h | h <;> rw [h] <;> norm_num

theorem sigma_abs_eq_one (σ : Fin s → ℝ) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (j : Fin s) :
    |σ j| = 1 := by
  rcases hσ j with h | h <;> rw [h] <;> norm_num

theorem eq_neg_of_pm_one_mul_neg {x y : ℝ} (hx : x = 1 ∨ x = -1)
    (hy : y = 1 ∨ y = -1) (hxy : x * y < 0) : y = -x := by
  rcases hx with rfl | rfl
  · rcases hy with rfl | rfl
    · norm_num at hxy
    · norm_num
  · rcases hy with rfl | rfl
    · norm_num
    · norm_num at hxy

theorem pow_strictMono (a : Fin s → ℕ) {t : ℝ} (ha : StrictMono a) (ht : 1 < t) :
    StrictMono (fun j : Fin s => t ^ (a j)) := by
  intro i j hij
  exact pow_lt_pow_right₀ ht (ha hij)

/-- The positive three-coordinate kernel associated to an alternating triple. -/
noncomputable def tripleKernel (a : Fin s → ℕ) (σ : Fin s → ℝ) (T : AltTriple σ)
    (t : ℝ) : Fin s → ℝ :=
  spike T.p (σ T.p * (t ^ (a T.r) - t ^ (a T.q))) +
    spike T.q (σ T.p * (t ^ (a T.p) - t ^ (a T.r))) +
    spike T.r (σ T.p * (t ^ (a T.q) - t ^ (a T.p)))

theorem tripleKernel_sum_zero (a : Fin s → ℕ) (σ : Fin s → ℝ) (T : AltTriple σ)
    (t : ℝ) : (∑ j, tripleKernel a σ T t j) = 0 := by
  simp [tripleKernel, Finset.sum_add_distrib, sum_spike]
  ring

theorem tripleKernel_weighted_sum_zero (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) (t : ℝ) :
    (∑ j, tripleKernel a σ T t j * t ^ (a j)) = 0 := by
  simp only [tripleKernel, Pi.add_apply, add_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [weighted_sum_spike, weighted_sum_spike, weighted_sum_spike]
  ring

@[simp] theorem tripleKernel_apply_p (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) (t : ℝ) :
    tripleKernel a σ T t T.p = σ T.p * (t ^ (a T.r) - t ^ (a T.q)) := by
  simp [tripleKernel, spike, T.ne_pq, T.ne_pr]

@[simp] theorem tripleKernel_apply_q (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) (t : ℝ) :
    tripleKernel a σ T t T.q = σ T.p * (t ^ (a T.p) - t ^ (a T.r)) := by
  simp [tripleKernel, spike, T.ne_pq.symm, T.ne_qr]

@[simp] theorem tripleKernel_apply_r (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) (t : ℝ) :
    tripleKernel a σ T t T.r = σ T.p * (t ^ (a T.q) - t ^ (a T.p)) := by
  simp [tripleKernel, spike, T.ne_pr.symm, T.ne_qr.symm]

@[simp] theorem tripleKernel_apply_of_ne (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) (t : ℝ) {j : Fin s}
    (hjp : j ≠ T.p) (hjq : j ≠ T.q) (hjr : j ≠ T.r) :
    tripleKernel a σ T t j = 0 := by
  simp [tripleKernel, spike, hjp, hjq, hjr]

theorem tripleKernel_continuousOn (a : Fin s → ℕ) (σ : Fin s → ℝ) (T : AltTriple σ) :
    ContinuousOn (tripleKernel a σ T) (Set.Ioi 1) := by
  rw [continuousOn_pi]
  intro k
  unfold tripleKernel spike
  by_cases hkp : k = T.p <;> by_cases hkq : k = T.q <;> by_cases hkr : k = T.r
  all_goals
    simp [hkp, hkq, hkr, T.ne_pq, T.ne_pr, T.ne_qr, T.ne_pq.symm, T.ne_pr.symm,
      T.ne_qr.symm] <;> fun_prop

theorem tripleKernel_pos_p (a : Fin s → ℕ) (σ : Fin s → ℝ) (T : AltTriple σ)
    (ha : StrictMono a) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) {t : ℝ} (ht : 1 < t) :
    0 < σ T.p * tripleKernel a σ T t T.p := by
  have hw := pow_strictMono a ha ht
  have hdiff : 0 < t ^ (a T.r) - t ^ (a T.q) := sub_pos_of_lt (hw T.hqr)
  rw [tripleKernel_apply_p]
  rw [← mul_assoc, sigma_sq_eq_one σ hσ T.p, one_mul]
  exact hdiff

theorem tripleKernel_pos_q (a : Fin s → ℕ) (σ : Fin s → ℝ) (T : AltTriple σ)
    (ha : StrictMono a) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) {t : ℝ} (ht : 1 < t) :
    0 < σ T.q * tripleKernel a σ T t T.q := by
  have hw := pow_strictMono a ha ht
  have hdiff : 0 < t ^ (a T.r) - t ^ (a T.p) := sub_pos_of_lt (hw T.hpr)
  rw [tripleKernel_apply_q, T.hq]
  rw [neg_mul, ← mul_assoc, sigma_sq_eq_one σ hσ T.p, one_mul]
  ring_nf
  linarith

theorem tripleKernel_pos_r (a : Fin s → ℕ) (σ : Fin s → ℝ) (T : AltTriple σ)
    (ha : StrictMono a) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) {t : ℝ} (ht : 1 < t) :
    0 < σ T.r * tripleKernel a σ T t T.r := by
  have hw := pow_strictMono a ha ht
  have hdiff : 0 < t ^ (a T.q) - t ^ (a T.p) := sub_pos_of_lt (hw T.hpq)
  rw [tripleKernel_apply_r, T.hr]
  rw [← mul_assoc, sigma_sq_eq_one σ hσ T.p, one_mul]
  exact hdiff

theorem triple_denom_pos (a : Fin s → ℕ) (T : AltTriple σ)
    (ha : StrictMono a) {t : ℝ} (ht : 1 < t) :
    0 < t ^ (a T.r) - t ^ (a T.p) := by
  exact sub_pos_of_lt ((pow_strictMono a ha ht) T.hpr)

/-- The balancing vector that gives coordinate `k` signed unit mass and uses the
two endpoints of the alternating triple to keep both linear constraints zero. -/
noncomputable def balanceCore (a : Fin s → ℕ) (σ : Fin s → ℝ) (T : AltTriple σ)
    (k : Fin s) (t : ℝ) : Fin s → ℝ :=
  spike k (σ k) +
    spike T.p (σ k * (t ^ (a k) - t ^ (a T.r)) /
      (t ^ (a T.r) - t ^ (a T.p))) +
    spike T.r (σ k * (t ^ (a T.p) - t ^ (a k)) /
      (t ^ (a T.r) - t ^ (a T.p)))

theorem balanceCore_sum_zero (a : Fin s → ℕ) (σ : Fin s → ℝ) (T : AltTriple σ)
    (k : Fin s) {t : ℝ} (hden : t ^ (a T.r) - t ^ (a T.p) ≠ 0) :
    (∑ j, balanceCore a σ T k t j) = 0 := by
  simp [balanceCore, Finset.sum_add_distrib, sum_spike]
  field_simp [hden]
  ring

theorem balanceCore_weighted_sum_zero (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) (k : Fin s) {t : ℝ}
    (hden : t ^ (a T.r) - t ^ (a T.p) ≠ 0) :
    (∑ j, balanceCore a σ T k t j * t ^ (a j)) = 0 := by
  simp only [balanceCore, Pi.add_apply, add_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [weighted_sum_spike, weighted_sum_spike, weighted_sum_spike]
  field_simp [hden]
  ring

@[simp] theorem balanceCore_apply_self (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) {k : Fin s} (t : ℝ) (hkp : k ≠ T.p) (hkr : k ≠ T.r) :
    balanceCore a σ T k t k = σ k := by
  simp [balanceCore, spike, hkp, hkr]

@[simp] theorem balanceCore_apply_p (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) {k : Fin s} (t : ℝ) (hkp : k ≠ T.p) :
    balanceCore a σ T k t T.p =
      σ k * (t ^ (a k) - t ^ (a T.r)) / (t ^ (a T.r) - t ^ (a T.p)) := by
  simp [balanceCore, spike, hkp.symm, T.ne_pr]

@[simp] theorem balanceCore_apply_q (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) {k : Fin s} (t : ℝ) (hkq : k ≠ T.q) :
    balanceCore a σ T k t T.q = 0 := by
  simp [balanceCore, spike, hkq.symm, T.ne_pq.symm, T.ne_qr]

@[simp] theorem balanceCore_apply_r (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) {k : Fin s} (t : ℝ) (hkr : k ≠ T.r) :
    balanceCore a σ T k t T.r =
      σ k * (t ^ (a T.p) - t ^ (a k)) / (t ^ (a T.r) - t ^ (a T.p)) := by
  simp [balanceCore, spike, hkr.symm, T.ne_pr.symm]

/-- A continuous scale large enough to make the endpoint coordinates of the
balanced correction nonnegative after adding a multiple of the positive triple
kernel. -/
noncomputable def correctionScale (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) (k : Fin s) (t : ℝ) : ℝ :=
  let gp := t ^ (a T.r) - t ^ (a T.q)
  let gr := t ^ (a T.q) - t ^ (a T.p)
  let den := t ^ (a T.r) - t ^ (a T.p)
  let cp := σ T.p * (σ k * (t ^ (a k) - t ^ (a T.r)) / den)
  let cr := σ T.r * (σ k * (t ^ (a T.p) - t ^ (a k)) / den)
  (|cp| + 1) / gp + (|cr| + 1) / gr

/-- The full correction attached to an outside coordinate `k`. -/
noncomputable def balanceCorrection (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) (k : Fin s) (t : ℝ) : Fin s → ℝ :=
  balanceCore a σ T k t + correctionScale a σ T k t • tripleKernel a σ T t

theorem correctionScale_nonneg (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) (k : Fin s) (ha : StrictMono a) {t : ℝ} (ht : 1 < t) :
    0 ≤ correctionScale a σ T k t := by
  have hw := pow_strictMono a ha ht
  have hgp : 0 ≤ t ^ (a T.r) - t ^ (a T.q) := le_of_lt (sub_pos_of_lt (hw T.hqr))
  have hgr : 0 ≤ t ^ (a T.q) - t ^ (a T.p) := le_of_lt (sub_pos_of_lt (hw T.hpq))
  unfold correctionScale
  exact add_nonneg
    (div_nonneg (add_nonneg (abs_nonneg _) (le_of_lt one_pos)) hgp)
    (div_nonneg (add_nonneg (abs_nonneg _) (le_of_lt one_pos)) hgr)

theorem balanceCorrection_sum_zero (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) (k : Fin s) (ha : StrictMono a) {t : ℝ} (ht : 1 < t) :
    (∑ j, balanceCorrection a σ T k t j) = 0 := by
  have hden : t ^ (a T.r) - t ^ (a T.p) ≠ 0 :=
    ne_of_gt (triple_denom_pos a T ha ht)
  simp only [balanceCorrection, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [balanceCore_sum_zero a σ T k hden, tripleKernel_sum_zero a σ T t]
  ring

theorem balanceCorrection_weighted_sum_zero (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) (k : Fin s) (ha : StrictMono a) {t : ℝ} (ht : 1 < t) :
    (∑ j, balanceCorrection a σ T k t j * t ^ (a j)) = 0 := by
  have hden : t ^ (a T.r) - t ^ (a T.p) ≠ 0 :=
    ne_of_gt (triple_denom_pos a T ha ht)
  simp only [balanceCorrection, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul]
  rw [Finset.sum_add_distrib]
  have hscale :
      (∑ j, correctionScale a σ T k t * tripleKernel a σ T t j * t ^ (a j)) =
        correctionScale a σ T k t *
          (∑ j, tripleKernel a σ T t j * t ^ (a j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [hscale]
  rw [balanceCore_weighted_sum_zero a σ T k hden,
    tripleKernel_weighted_sum_zero a σ T t]
  ring

theorem correctionScale_continuousOn (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) (k : Fin s) (ha : StrictMono a) :
    ContinuousOn (correctionScale a σ T k) (Set.Ioi 1) := by
  have hpow : ∀ i : Fin s, ContinuousOn (fun x : ℝ => x ^ (a i)) (Set.Ioi 1) :=
    fun i => (continuous_id.pow (a i)).continuousOn
  have hden : ∀ x ∈ Set.Ioi (1 : ℝ),
      (fun y : ℝ => y ^ (a T.r) - y ^ (a T.p)) x ≠ 0 := by
    intro x hx
    exact ne_of_gt (triple_denom_pos a T ha hx)
  have hgpne : ∀ x ∈ Set.Ioi (1 : ℝ),
      (fun y : ℝ => y ^ (a T.r) - y ^ (a T.q)) x ≠ 0 := by
    intro x hx
    exact ne_of_gt (sub_pos_of_lt ((pow_strictMono a ha hx) T.hqr))
  have hgrne : ∀ x ∈ Set.Ioi (1 : ℝ),
      (fun y : ℝ => y ^ (a T.q) - y ^ (a T.p)) x ≠ 0 := by
    intro x hx
    exact ne_of_gt (sub_pos_of_lt ((pow_strictMono a ha hx) T.hpq))
  have hdencont : ContinuousOn (fun x : ℝ => x ^ (a T.r) - x ^ (a T.p)) (Set.Ioi 1) :=
    (hpow T.r).sub (hpow T.p)
  have hgpcont : ContinuousOn (fun x : ℝ => x ^ (a T.r) - x ^ (a T.q)) (Set.Ioi 1) :=
    (hpow T.r).sub (hpow T.q)
  have hgrcont : ContinuousOn (fun x : ℝ => x ^ (a T.q) - x ^ (a T.p)) (Set.Ioi 1) :=
    (hpow T.q).sub (hpow T.p)
  have hcp : ContinuousOn
      (fun x : ℝ => σ T.p *
        (σ k * (x ^ (a k) - x ^ (a T.r)) / (x ^ (a T.r) - x ^ (a T.p))))
      (Set.Ioi 1) := by
    exact (((((hpow k).sub (hpow T.r)).const_mul (σ k)).div hdencont hden).const_mul
      (σ T.p))
  have hcr : ContinuousOn
      (fun x : ℝ => σ T.r *
        (σ k * (x ^ (a T.p) - x ^ (a k)) / (x ^ (a T.r) - x ^ (a T.p))))
      (Set.Ioi 1) := by
    exact (((((hpow T.p).sub (hpow k)).const_mul (σ k)).div hdencont hden).const_mul
      (σ T.r))
  unfold correctionScale
  exact (((hcp.abs.add continuousOn_const).div hgpcont hgpne).add
    ((hcr.abs.add continuousOn_const).div hgrcont hgrne))

theorem balanceCore_continuousOn (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) (k : Fin s) (ha : StrictMono a) :
    ContinuousOn (balanceCore a σ T k) (Set.Ioi 1) := by
  have hpow : ∀ i : Fin s, ContinuousOn (fun x : ℝ => x ^ (a i)) (Set.Ioi 1) :=
    fun i => (continuous_id.pow (a i)).continuousOn
  have hden : ∀ x ∈ Set.Ioi (1 : ℝ),
      (fun y : ℝ => y ^ (a T.r) - y ^ (a T.p)) x ≠ 0 := by
    intro x hx
    exact ne_of_gt (triple_denom_pos a T ha hx)
  have hdencont : ContinuousOn (fun x : ℝ => x ^ (a T.r) - x ^ (a T.p)) (Set.Ioi 1) :=
    (hpow T.r).sub (hpow T.p)
  have hpterm : ContinuousOn
      (fun x : ℝ => σ k * (x ^ (a k) - x ^ (a T.r)) /
        (x ^ (a T.r) - x ^ (a T.p))) (Set.Ioi 1) :=
    (((hpow k).sub (hpow T.r)).const_mul (σ k)).div hdencont hden
  have hrterm : ContinuousOn
      (fun x : ℝ => σ k * (x ^ (a T.p) - x ^ (a k)) /
        (x ^ (a T.r) - x ^ (a T.p))) (Set.Ioi 1) :=
    (((hpow T.p).sub (hpow k)).const_mul (σ k)).div hdencont hden
  have hkterm : ContinuousOn (fun x : ℝ => spike k (σ k)) (Set.Ioi 1) :=
    spike_continuousOn k (continuousOn_const : ContinuousOn (fun _ : ℝ => σ k) (Set.Ioi 1))
  unfold balanceCore
  exact (hkterm.add (spike_continuousOn T.p hpterm)).add (spike_continuousOn T.r hrterm)

theorem balanceCorrection_continuousOn (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) (k : Fin s) (ha : StrictMono a) :
    ContinuousOn (balanceCorrection a σ T k) (Set.Ioi 1) := by
  simpa [balanceCorrection] using
    (balanceCore_continuousOn a σ T k ha).add
      ((correctionScale_continuousOn a σ T k ha).smul (tripleKernel_continuousOn a σ T))

theorem add_scaled_nonneg_left {c gp extra : ℝ} (hgp : 0 < gp) (hextra : 0 ≤ extra) :
    0 ≤ c + (((|c| + 1) / gp + extra) * gp) := by
  have hcancel : ((|c| + 1) / gp) * gp = |c| + 1 :=
    div_mul_cancel₀ _ (ne_of_gt hgp)
  have hmul : 0 ≤ extra * gp := mul_nonneg hextra (le_of_lt hgp)
  have hneg : -|c| ≤ c := neg_abs_le c
  nlinarith

theorem add_scaled_nonneg_right {c gp extra : ℝ} (hgp : 0 < gp) (hextra : 0 ≤ extra) :
    0 ≤ c + ((extra + (|c| + 1) / gp) * gp) := by
  rw [add_comm extra]
  exact add_scaled_nonneg_left hgp hextra

theorem sq_one_sandwich {u b g : ℝ} (hu : u * u = 1) :
    u * (b * (u * g)) = b * g := by
  calc
    u * (b * (u * g)) = (u * u) * (b * g) := by ring
    _ = b * g := by rw [hu, one_mul]

theorem balanceCorrection_apply_self_outside (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) {k : Fin s} (t : ℝ)
    (hkp : k ≠ T.p) (hkq : k ≠ T.q) (hkr : k ≠ T.r) :
    balanceCorrection a σ T k t k = σ k := by
  simp [balanceCorrection, balanceCore_apply_self, tripleKernel_apply_of_ne, hkp, hkq, hkr]

theorem balanceCorrection_pos_self_outside (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) {k : Fin s} (hσ : ∀ j, σ j = 1 ∨ σ j = -1) {t : ℝ}
    (hkp : k ≠ T.p) (hkq : k ≠ T.q) (hkr : k ≠ T.r) :
    0 < σ k * balanceCorrection a σ T k t k := by
  rw [balanceCorrection_apply_self_outside a σ T t hkp hkq hkr,
    sigma_sq_eq_one σ hσ k]
  norm_num

theorem balanceCorrection_nonneg_p (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) {k : Fin s} (ha : StrictMono a)
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) {t : ℝ} (ht : 1 < t)
    (hkp : k ≠ T.p) :
    0 ≤ σ T.p * balanceCorrection a σ T k t T.p := by
  have hw := pow_strictMono a ha ht
  have hgp : 0 < t ^ (a T.r) - t ^ (a T.q) := sub_pos_of_lt (hw T.hqr)
  have hgr : 0 < t ^ (a T.q) - t ^ (a T.p) := sub_pos_of_lt (hw T.hpq)
  let den := t ^ (a T.r) - t ^ (a T.p)
  let cp := σ T.p * (σ k * (t ^ (a k) - t ^ (a T.r)) / den)
  let cr := σ T.r * (σ k * (t ^ (a T.p) - t ^ (a k)) / den)
  have hextra : 0 ≤ (|cr| + 1) / (t ^ (a T.q) - t ^ (a T.p)) :=
    div_nonneg (add_nonneg (abs_nonneg _) (le_of_lt one_pos)) (le_of_lt hgr)
  have hmain : 0 ≤ cp + (((|cp| + 1) / (t ^ (a T.r) - t ^ (a T.q)) +
      (|cr| + 1) / (t ^ (a T.q) - t ^ (a T.p))) *
      (t ^ (a T.r) - t ^ (a T.q))) :=
    add_scaled_nonneg_left hgp hextra
  have hcollapse : ∀ b g : ℝ, σ T.p * (b * (σ T.p * g)) = b * g := by
    intro b g
    exact sq_one_sandwich (sigma_sq_eq_one σ hσ T.p)
  simpa [balanceCorrection, balanceCore_apply_p, tripleKernel_apply_p, correctionScale, cp, cr,
    hkp, sigma_abs_eq_one σ hσ T.p, sigma_abs_eq_one σ hσ T.r, hcollapse,
    mul_add, add_mul, den] using hmain

theorem balanceCorrection_nonneg_q (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) {k : Fin s} (ha : StrictMono a)
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) {t : ℝ} (ht : 1 < t)
    (hkq : k ≠ T.q) :
    0 ≤ σ T.q * balanceCorrection a σ T k t T.q := by
  have hscale := correctionScale_nonneg a σ T k ha ht
  have hgq := le_of_lt (tripleKernel_pos_q a σ T ha hσ ht)
  have hmul : 0 ≤ correctionScale a σ T k t *
      (σ T.q * tripleKernel a σ T t T.q) := mul_nonneg hscale hgq
  simpa [balanceCorrection, balanceCore_apply_q, hkq, mul_add, add_mul, mul_assoc,
    mul_comm, mul_left_comm] using hmul

theorem balanceCorrection_nonneg_r (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) {k : Fin s} (ha : StrictMono a)
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) {t : ℝ} (ht : 1 < t)
    (hkr : k ≠ T.r) :
    0 ≤ σ T.r * balanceCorrection a σ T k t T.r := by
  have hw := pow_strictMono a ha ht
  have hgp : 0 < t ^ (a T.r) - t ^ (a T.q) := sub_pos_of_lt (hw T.hqr)
  have hgr : 0 < t ^ (a T.q) - t ^ (a T.p) := sub_pos_of_lt (hw T.hpq)
  let den := t ^ (a T.r) - t ^ (a T.p)
  let cp := σ T.p * (σ k * (t ^ (a k) - t ^ (a T.r)) / den)
  let cr := σ T.r * (σ k * (t ^ (a T.p) - t ^ (a k)) / den)
  have hextra : 0 ≤ (|cp| + 1) / (t ^ (a T.r) - t ^ (a T.q)) :=
    div_nonneg (add_nonneg (abs_nonneg _) (le_of_lt one_pos)) (le_of_lt hgp)
  have hmain : 0 ≤ cr + (((|cp| + 1) / (t ^ (a T.r) - t ^ (a T.q)) +
      (|cr| + 1) / (t ^ (a T.q) - t ^ (a T.p))) *
      (t ^ (a T.q) - t ^ (a T.p))) := by
    exact add_scaled_nonneg_right hgr hextra
  have hcollapse : ∀ b g : ℝ, σ T.p * (b * (σ T.p * g)) = b * g := by
    intro b g
    exact sq_one_sandwich (sigma_sq_eq_one σ hσ T.p)
  simpa [balanceCorrection, balanceCore_apply_r, tripleKernel_apply_r, correctionScale, cp, cr,
    hkr, T.hr, sigma_abs_eq_one σ hσ T.p, hcollapse, mul_add, add_mul, den] using hmain

/-- Indices not already in the alternating triple. -/
noncomputable def outsideTriple {s : ℕ} {σ : Fin s → ℝ} (T : AltTriple σ) : Finset (Fin s) :=
  Finset.univ.filter (fun k => k ≠ T.p ∧ k ≠ T.q ∧ k ≠ T.r)

/-- The explicit section associated to one alternating triple. -/
noncomputable def sectionFromTriple (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) (t : ℝ) : Fin s → ℝ :=
  tripleKernel a σ T t + (outsideTriple T).sum (fun k => balanceCorrection a σ T k t)

theorem mem_outsideTriple_iff {σ : Fin s → ℝ} (T : AltTriple σ) (k : Fin s) :
    k ∈ outsideTriple T ↔ k ≠ T.p ∧ k ≠ T.q ∧ k ≠ T.r := by
  simp [outsideTriple]

theorem balanceCore_apply_of_ne (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) {k j : Fin s} (t : ℝ)
    (hjk : j ≠ k) (hjp : j ≠ T.p) (hjr : j ≠ T.r) :
    balanceCore a σ T k t j = 0 := by
  simp [balanceCore, spike, hjk, hjp, hjr]

theorem balanceCorrection_apply_of_ne (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) {k j : Fin s} (t : ℝ)
    (hjk : j ≠ k) (hjp : j ≠ T.p) (hjq : j ≠ T.q) (hjr : j ≠ T.r) :
    balanceCorrection a σ T k t j = 0 := by
  simp [balanceCorrection, balanceCore_apply_of_ne, tripleKernel_apply_of_ne, hjk, hjp, hjq, hjr]

theorem sectionFromTriple_sum_zero (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) (ha : StrictMono a) {t : ℝ} (ht : 1 < t) :
    (∑ j, sectionFromTriple a σ T t j) = 0 := by
  simp only [sectionFromTriple, Pi.add_apply, Finset.sum_apply]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp [tripleKernel_sum_zero, balanceCorrection_sum_zero a σ T, ha, ht]

theorem sectionFromTriple_weighted_sum_zero (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) (ha : StrictMono a) {t : ℝ} (ht : 1 < t) :
    (∑ j, sectionFromTriple a σ T t j * t ^ (a j)) = 0 := by
  simp only [sectionFromTriple, Pi.add_apply, Finset.sum_apply, add_mul]
  rw [Finset.sum_add_distrib]
  have hswap :
      (∑ x, (∑ c ∈ outsideTriple T, balanceCorrection a σ T c t x) * t ^ (a x)) =
        ∑ c ∈ outsideTriple T, ∑ x, balanceCorrection a σ T c t x * t ^ (a x) := by
    calc
      (∑ x, (∑ c ∈ outsideTriple T, balanceCorrection a σ T c t x) * t ^ (a x))
          = ∑ x, ∑ c ∈ outsideTriple T,
              balanceCorrection a σ T c t x * t ^ (a x) := by
            refine Finset.sum_congr rfl ?_
            intro x _
            rw [Finset.sum_mul]
      _ = ∑ c ∈ outsideTriple T, ∑ x, balanceCorrection a σ T c t x * t ^ (a x) := by
            rw [Finset.sum_comm]
  rw [hswap]
  simp [tripleKernel_weighted_sum_zero, balanceCorrection_weighted_sum_zero a σ T, ha, ht]

theorem sectionFromTriple_continuousOn (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) (ha : StrictMono a) :
    ContinuousOn (sectionFromTriple a σ T) (Set.Ioi 1) := by
  have hsum : ContinuousOn
      (fun t : ℝ => ∑ k ∈ outsideTriple T, balanceCorrection a σ T k t)
      (Set.Ioi 1) :=
    continuousOn_finset_sum (outsideTriple T)
      (fun k hk => balanceCorrection_continuousOn a σ T k ha)
  simpa [sectionFromTriple] using (tripleKernel_continuousOn a σ T).add hsum

theorem sectionFromTriple_pos (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) (ha : StrictMono a) (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    {t : ℝ} (ht : 1 < t) (j : Fin s) :
    0 < σ j * sectionFromTriple a σ T t j := by
  by_cases hjp : j = T.p
  · subst hjp
    have hg := tripleKernel_pos_p a σ T ha hσ ht
    have hsum : 0 ≤ ∑ k ∈ outsideTriple T,
        σ T.p * balanceCorrection a σ T k t T.p := by
      refine Finset.sum_nonneg ?_
      intro k hk
      exact balanceCorrection_nonneg_p a σ T ha hσ ht ((mem_outsideTriple_iff T k).1 hk).1
    simp only [sectionFromTriple, Pi.add_apply, Finset.sum_apply]
    rw [mul_add, Finset.mul_sum]
    exact add_pos_of_pos_of_nonneg hg hsum
  by_cases hjq : j = T.q
  · subst hjq
    have hg := tripleKernel_pos_q a σ T ha hσ ht
    have hsum : 0 ≤ ∑ k ∈ outsideTriple T,
        σ T.q * balanceCorrection a σ T k t T.q := by
      refine Finset.sum_nonneg ?_
      intro k hk
      exact balanceCorrection_nonneg_q a σ T ha hσ ht ((mem_outsideTriple_iff T k).1 hk).2.1
    simp only [sectionFromTriple, Pi.add_apply, Finset.sum_apply]
    rw [mul_add, Finset.mul_sum]
    exact add_pos_of_pos_of_nonneg hg hsum
  by_cases hjr : j = T.r
  · subst hjr
    have hg := tripleKernel_pos_r a σ T ha hσ ht
    have hsum : 0 ≤ ∑ k ∈ outsideTriple T,
        σ T.r * balanceCorrection a σ T k t T.r := by
      refine Finset.sum_nonneg ?_
      intro k hk
      exact balanceCorrection_nonneg_r a σ T ha hσ ht ((mem_outsideTriple_iff T k).1 hk).2.2
    simp only [sectionFromTriple, Pi.add_apply, Finset.sum_apply]
    rw [mul_add, Finset.mul_sum]
    exact add_pos_of_pos_of_nonneg hg hsum
  · have hjmem : j ∈ outsideTriple T := by
      exact (mem_outsideTriple_iff T j).2 ⟨hjp, hjq, hjr⟩
    have hbase : tripleKernel a σ T t j = 0 :=
      tripleKernel_apply_of_ne a σ T t hjp hjq hjr
    have hsum :
        (∑ k ∈ outsideTriple T, balanceCorrection a σ T k t j) =
          balanceCorrection a σ T j t j := by
      refine Finset.sum_eq_single j ?_ ?_
      · intro k hk hkj
        exact balanceCorrection_apply_of_ne a σ T t hkj.symm hjp hjq hjr
      · intro hnot
        exact False.elim (hnot hjmem)
    rw [sectionFromTriple, Pi.add_apply, hbase, zero_add, Finset.sum_apply, hsum]
    exact balanceCorrection_pos_self_outside a σ T hσ hjp hjq hjr

theorem sectionFromTriple_mem_F (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) (ha : StrictMono a) (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    {t : ℝ} (ht : 1 < t) :
    sectionFromTriple a σ T t ∈ F a σ t := by
  exact ⟨sectionFromTriple_pos a σ T ha hσ ht, sectionFromTriple_sum_zero a σ T ha ht,
    sectionFromTriple_weighted_sum_zero a σ T ha ht⟩

theorem exists_continuous_section_of_altTriple (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (T : AltTriple σ) (ha : StrictMono a) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) :
    ∃ d : ℝ → (Fin s → ℝ), ContinuousOn d (Set.Ioi 1) ∧
      ∀ t, 1 < t → d t ∈ F a σ t := by
  exact ⟨sectionFromTriple a σ T, sectionFromTriple_continuousOn a σ T ha,
    fun t ht => sectionFromTriple_mem_F a σ T ha hσ ht⟩

theorem exists_altTriple_of_two_signChanges (σ : Fin s → ℝ)
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (h : 2 ≤ signChanges σ) :
    Nonempty (AltTriple σ) := by
  classical
  let Flip : Fin s → Prop :=
    fun i => ∃ hi : i.val + 1 < s, σ i * σ ⟨i.val + 1, hi⟩ < 0
  let flips : Finset (Fin s) := Finset.univ.filter Flip
  have hcard : 1 < flips.card := by
    have hs : 1 < signChanges σ := by omega
    simpa [signChanges, flips, Flip] using hs
  have htwo := (Finset.one_lt_card).1 hcard
  rcases htwo with ⟨i, hi_mem, j, hj_mem, hij_ne⟩
  have hiFlip : Flip i := by
    simpa [flips, Flip] using hi_mem
  have hjFlip : Flip j := by
    simpa [flips, Flip] using hj_mem
  have build :
      ∀ i j : Fin s, Flip i → Flip j → i < j → Nonempty (AltTriple σ) := by
    intro i j hiF hjF hij
    rcases hiF with ⟨hiNext, hiMul⟩
    rcases hjF with ⟨hjNext, hjMul⟩
    let inext : Fin s := ⟨i.val + 1, hiNext⟩
    let jnext : Fin s := ⟨j.val + 1, hjNext⟩
    have hinext_sign : σ inext = -σ i :=
      eq_neg_of_pm_one_mul_neg (hσ i) (hσ inext) hiMul
    have hjnext_sign : σ jnext = -σ j :=
      eq_neg_of_pm_one_mul_neg (hσ j) (hσ jnext) hjMul
    have hpq₁ : i < inext := by
      rw [Fin.lt_def]
      exact Nat.lt_succ_self i.val
    have hqr₁ : inext < jnext := by
      rw [Fin.lt_def]
      exact Nat.succ_lt_succ (Fin.lt_def.mp hij)
    by_cases hcase : σ jnext = σ i
    · exact ⟨{
        p := i
        q := inext
        r := jnext
        hpq := hpq₁
        hqr := hqr₁
        hq := hinext_sign
        hr := hcase
      }⟩
    · have hneq : -σ j ≠ σ i := by
        intro hneg
        exact hcase (by simpa [hjnext_sign] using hneg)
      have hji_sign : σ j = σ i := by
        rcases hσ i with hiσ | hiσ <;> rcases hσ j with hjσ | hjσ
        · rw [hiσ, hjσ]
        · exfalso
          apply hneq
          rw [hiσ, hjσ]
          norm_num
        · exfalso
          apply hneq
          rw [hiσ, hjσ]
        · rw [hiσ, hjσ]
      have hpq₂ : inext < j := by
        have hle : i.val + 1 ≤ j.val := Nat.succ_le_of_lt (Fin.lt_def.mp hij)
        have hne : i.val + 1 ≠ j.val := by
          intro heq
          have hji : j = inext := by
            apply Fin.ext
            simp [inext, heq]
          have hj_neg : σ j = -σ i := by
            rw [hji, hinext_sign]
          have hzero : σ i = 0 := by linarith
          exact (sigma_ne_zero σ hσ i) hzero
        rw [Fin.lt_def]
        exact lt_of_le_of_ne hle hne
      have hqr₂ : j < jnext := by
        rw [Fin.lt_def]
        exact Nat.lt_succ_self j.val
      have hq₂ : σ j = -σ inext := by
        rw [hinext_sign, neg_neg, hji_sign]
      have hr₂ : σ jnext = σ inext := by
        rw [hjnext_sign, hji_sign, hinext_sign]
      exact ⟨{
        p := inext
        q := j
        r := jnext
        hpq := hpq₂
        hqr := hqr₂
        hq := hq₂
        hr := hr₂
      }⟩
  rcases lt_or_gt_of_ne hij_ne with hij | hji
  · exact build i j hiFlip hjFlip hij
  · exact build j i hjFlip hiFlip hji

/-! ### Descartes / sign-variation converse (elementary cross-term route)

The forward direction of `F_nonempty_iff` and the emptiness lemma
`region_empty_of_signChanges_lt_two` both reduce to the same statement: a
`σ`-signed vector `d` lying in the kernel of the two functionals `d ↦ ∑ d j` and
`d ↦ ∑ d j · w j` (with `w j = t ^ (a j)` strictly increasing) forces
`2 ≤ signChanges σ`.  We prove the contrapositive directly and elementarily.

The combinatorial input is a *threshold* structure: if `σ` (entries `±1`) has
fewer than two adjacent sign changes, then there is a sign `ε` and an index
threshold `m` so that `σ j = ε` for `j < m` and `σ j = -ε` for `j ≥ m`.  Given
that, the affine functional `j ↦ ε · (w m − w j)` separates the two blocks, and
pairing it against `d` contradicts the two kernel equations. -/

/-- For `±1` reals, opposite signs ⟺ negative product. -/
theorem pm_mul_neg_of_ne {x y : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hne : x ≠ y) : x * y < 0 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hne
  · norm_num
  · norm_num
  · exact absurd rfl hne

/-- For `±1` reals, a non-negative product forces equality. -/
theorem pm_eq_of_not_mul_neg {x y : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (h : ¬ (x * y < 0)) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact absurd (by norm_num) h
  · exact absurd (by norm_num) h
  · rfl

/-- **Threshold structure.**  A `±1` sign pattern with fewer than two adjacent
sign changes is a single block of one sign followed by a single block of the
opposite sign: there is `ε ∈ {±1}` and a threshold `1 ≤ m ≤ s` with `σ j = ε`
for `j.val < m` and `σ j = -ε` for `m ≤ j.val`. -/
theorem signChanges_lt_two_structure (σ : Fin s → ℝ)
    (hs : 0 < s) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (h : signChanges σ < 2) :
    ∃ (ε : ℝ) (m : ℕ), (ε = 1 ∨ ε = -1) ∧ 1 ≤ m ∧ m ≤ s ∧
      (∀ j : Fin s, j.val < m → σ j = ε) ∧
      (∀ j : Fin s, m ≤ j.val → σ j = -ε) := by
  classical
  let ε : ℝ := σ ⟨0, hs⟩
  have hε : ε = 1 ∨ ε = -1 := hσ ⟨0, hs⟩
  -- extend `σ` to all of `ℕ`
  let f : ℕ → ℝ := fun n => if h' : n < s then σ ⟨n, h'⟩ else 1
  have hfσ : ∀ (n : ℕ) (h : n < s), f n = σ ⟨n, h⟩ := by
    intro n h
    show (if h' : n < s then σ ⟨n, h'⟩ else 1) = σ ⟨n, h⟩
    rw [dif_pos h]
  -- the flip predicate and its finset
  let Flip : Fin s → Prop := fun i => ∃ h : i.val + 1 < s, σ i * σ ⟨i.val + 1, h⟩ < 0
  let flips : Finset (Fin s) := Finset.univ.filter Flip
  have hcard : flips.card < 2 := by
    have : flips.card = signChanges σ := rfl
    rw [this]; exact h
  have hmem : ∀ i : Fin s, i ∈ flips ↔ Flip i := by
    intro i
    show i ∈ Finset.univ.filter Flip ↔ Flip i
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩
  -- a single non-flip step keeps `f` constant
  have feq : ∀ (i : ℕ) (hi1 : i + 1 < s),
      ¬ Flip ⟨i, Nat.lt_of_succ_lt hi1⟩ → f i = f (i + 1) := by
    intro i hi1 hnf
    have hi : i < s := Nat.lt_of_succ_lt hi1
    rw [hfσ i hi, hfσ (i + 1) hi1]
    apply pm_eq_of_not_mul_neg (hσ ⟨i, hi⟩) (hσ ⟨i + 1, hi1⟩)
    intro hlt
    exact hnf ⟨hi1, hlt⟩
  -- propagate constancy across a flip-free run
  have hrun : ∀ (lo hi : ℕ), lo ≤ hi → ∀ (hhi : hi < s),
      (∀ i, lo ≤ i → i < hi → ∀ (hi1 : i + 1 < s), ¬ Flip ⟨i, Nat.lt_of_succ_lt hi1⟩) →
      f lo = f hi := by
    intro lo hi hlohi
    induction hi, hlohi using Nat.le_induction with
    | base => intro _ _; rfl
    | succ n hn ih =>
        intro hhi hno
        have hns : n + 1 < s := hhi
        have h1 : f lo = f n :=
          ih (Nat.lt_of_succ_lt hhi)
            (fun i hi1 hi2 hsucc => hno i hi1 (Nat.lt_succ_of_lt hi2) hsucc)
        have hnf : ¬ Flip ⟨n, Nat.lt_of_succ_lt hns⟩ := hno n hn (Nat.lt_succ_self n) hns
        have h2 : f n = f (n + 1) := feq n hns hnf
        rw [h1, h2]
  -- split on the number of flips (0 or 1)
  rcases (by omega : flips.card = 0 ∨ flips.card = 1) with hc0 | hc1
  · -- no flips: `σ` is constant `ε`, threshold `m = s`
    have hempty : flips = ∅ := Finset.card_eq_zero.mp hc0
    have hnoflip : ∀ i : Fin s, ¬ Flip i := by
      intro i hi
      have : i ∈ flips := (hmem i).mpr hi
      rw [hempty] at this
      exact absurd this (Finset.notMem_empty i)
    refine ⟨ε, s, hε, hs, le_refl s, ?_, ?_⟩
    · intro j hj
      have key : f 0 = f j.val :=
        hrun 0 j.val (Nat.zero_le _) j.isLt (fun i _ _ _ => hnoflip _)
      have e0 : f 0 = ε := hfσ 0 hs
      have ej : f j.val = σ j := hfσ j.val j.isLt
      rw [← ej, ← key, e0]
    · intro j hj
      exact absurd j.isLt (not_lt.mpr hj)
  · -- one flip at `i0`: threshold `m = i0.val + 1`
    obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hc1
    have hflip_iff : ∀ i : Fin s, Flip i ↔ i = i0 := by
      intro i
      rw [← hmem, hi0, Finset.mem_singleton]
    have hFi0 : Flip i0 := (hflip_iff i0).mpr rfl
    obtain ⟨hsucc0, hmul0⟩ := hFi0
    -- `σ` is constant before `i0`, hence `σ i0 = ε`
    have hi0_pre : σ i0 = ε := by
      have key : f 0 = f i0.val :=
        hrun 0 i0.val (Nat.zero_le _) i0.isLt
          (fun i _ hilt _ => by
            rw [hflip_iff]; intro heq
            have hval : i = i0.val := congrArg Fin.val heq
            omega)
      have e0 : f 0 = ε := hfσ 0 hs
      have ei : f i0.val = σ i0 := hfσ i0.val i0.isLt
      rw [← ei, ← key, e0]
    -- the entry right after the flip is `-ε`
    have hsucc_sign : σ ⟨i0.val + 1, hsucc0⟩ = -ε := by
      have hneg : σ ⟨i0.val + 1, hsucc0⟩ = -σ i0 :=
        eq_neg_of_pm_one_mul_neg (hσ i0) (hσ _) hmul0
      rw [hneg, hi0_pre]
    refine ⟨ε, i0.val + 1, hε, Nat.succ_pos _, hsucc0.le, ?_, ?_⟩
    · -- prefix: `j.val ≤ i0.val`
      intro j hj
      have key : f 0 = f j.val :=
        hrun 0 j.val (Nat.zero_le _) j.isLt
          (fun i _ hilt _ => by
            rw [hflip_iff]; intro heq
            have hval : i = i0.val := congrArg Fin.val heq
            omega)
      have e0 : f 0 = ε := hfσ 0 hs
      have ej : f j.val = σ j := hfσ j.val j.isLt
      rw [← ej, ← key, e0]
    · -- suffix: `i0.val + 1 ≤ j.val`
      intro j hj
      have key2 : f (i0.val + 1) = f j.val :=
        hrun (i0.val + 1) j.val hj j.isLt
          (fun i hge _ _ => by
            rw [hflip_iff]; intro heq
            have hval : i = i0.val := congrArg Fin.val heq
            omega)
      have es : f (i0.val + 1) = σ ⟨i0.val + 1, hsucc0⟩ := hfσ (i0.val + 1) hsucc0
      have ej : f j.val = σ j := hfσ j.val j.isLt
      rw [← ej, ← key2, es, hsucc_sign]

/-- **Sign-variation converse on the fiber.**  If `σ` (entries `±1`) has fewer
than two adjacent sign changes then the fiber `F t` is empty for `t > 1`. -/
theorem F_eq_empty_of_signChanges_lt_two (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (hs : 0 < s) (ha : StrictMono a) (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    {t : ℝ} (ht : 1 < t) (h : signChanges σ < 2) :
    F a σ t = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro d ⟨hpos, hsum, hwsum⟩
  obtain ⟨ε, m, hε, hm1, hms, hpre, hsuf⟩ := signChanges_lt_two_structure σ hs hσ h
  -- sign of `ε · d j` on the two blocks
  have hpre' : ∀ j : Fin s, j.val < m → 0 < ε * d j := by
    intro j hj
    have hσj : σ j = ε := hpre j hj
    have hp := hpos j
    rwa [hσj] at hp
  have hsuf' : ∀ j : Fin s, m ≤ j.val → ε * d j < 0 := by
    intro j hj
    have hσj : σ j = -ε := hsuf j hj
    have hp := hpos j
    rw [hσj] at hp
    have heq : -ε * d j = -(ε * d j) := by ring
    rw [heq] at hp
    linarith
  rcases lt_or_ge m s with hmlt | hmge
  · -- genuine threshold `0 < m < s`: separate with `W = t ^ (a ⟨m,_⟩)`
    let jm : Fin s := ⟨m, hmlt⟩
    let W : ℝ := t ^ (a jm)
    have hQ : (∑ j, ε * d j * (W - t ^ (a j))) = 0 := by
      have expand : (∑ j, ε * d j * (W - t ^ (a j)))
          = ε * W * (∑ j, d j) - ε * (∑ j, d j * t ^ (a j)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _; ring
      rw [expand, hsum, hwsum]; ring
    have hterm : ∀ j : Fin s, 0 ≤ ε * d j * (W - t ^ (a j)) := by
      intro j
      rcases lt_or_ge j.val m with hjlt | hjge
      · have h1 : 0 < ε * d j := hpre' j hjlt
        have hlt : t ^ (a j) < W := by
          have hjm : j < jm := by rw [Fin.lt_def]; exact hjlt
          exact (pow_strictMono a ha ht) hjm
        have : 0 < W - t ^ (a j) := by linarith
        exact le_of_lt (mul_pos h1 this)
      · have h1 : ε * d j < 0 := hsuf' j hjge
        have hle : W ≤ t ^ (a j) := by
          rcases eq_or_lt_of_le hjge with heq | hlt2
          · have hjeq : jm = j := Fin.ext heq
            exact le_of_eq (congrArg (fun x : Fin s => t ^ (a x)) hjeq)
          · have hjm : jm < j := by rw [Fin.lt_def]; exact hlt2
            exact le_of_lt ((pow_strictMono a ha ht) hjm)
        have : W - t ^ (a j) ≤ 0 := by linarith
        nlinarith [h1, this]
    have hexists : 0 < ε * d (⟨0, hs⟩ : Fin s) * (W - t ^ (a (⟨0, hs⟩ : Fin s))) := by
      have h0 : (⟨0, hs⟩ : Fin s).val < m := hm1
      have h1 : 0 < ε * d (⟨0, hs⟩ : Fin s) := hpre' ⟨0, hs⟩ h0
      have hlt : t ^ (a (⟨0, hs⟩ : Fin s)) < W := by
        have hjm : (⟨0, hs⟩ : Fin s) < jm := by rw [Fin.lt_def]; exact h0
        exact (pow_strictMono a ha ht) hjm
      have : 0 < W - t ^ (a (⟨0, hs⟩ : Fin s)) := by linarith
      exact mul_pos h1 this
    have hQpos : 0 < ∑ j, ε * d j * (W - t ^ (a j)) :=
      Finset.sum_pos' (fun j _ => hterm j) ⟨⟨0, hs⟩, Finset.mem_univ _, hexists⟩
    rw [hQ] at hQpos
    exact lt_irrefl 0 hQpos
  · -- degenerate: `m = s`, so `σ` is constant `ε` and `∑ d = 0` is impossible
    have hall : ∀ j : Fin s, 0 < ε * d j :=
      fun j => hpre' j (lt_of_lt_of_le j.isLt hmge)
    have hsumpos : 0 < ∑ j, ε * d j :=
      Finset.sum_pos (fun j _ => hall j) ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    have hsum0 : (∑ j, ε * d j) = 0 := by
      rw [← Finset.mul_sum, hsum, mul_zero]
    rw [hsum0] at hsumpos
    exact lt_irrefl 0 hsumpos

/-- **2b** (proven).  For `t > 1`, the fiber `F t` is nonempty iff `σ` has at
least two adjacent sign changes.  The `←` direction uses the explicit continuous
section; the `→` direction is the Descartes/sign-variation converse proven above
(`F_eq_empty_of_signChanges_lt_two`). -/
theorem F_nonempty_iff (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (hs : 0 < s) (ha : StrictMono a) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) {t : ℝ}
    (ht : 1 < t) :
    (F a σ t).Nonempty ↔ 2 ≤ signChanges σ := by
  constructor
  · intro hF
    by_contra hlt
    have hlt2 : signChanges σ < 2 := not_le.mp hlt
    have hempty : F a σ t = ∅ :=
      F_eq_empty_of_signChanges_lt_two a σ hs ha hσ ht hlt2
    rw [hempty] at hF
    exact Set.not_nonempty_empty hF
  · intro hsign
    rcases exists_altTriple_of_two_signChanges σ hσ hsign with ⟨T⟩
    rcases exists_continuous_section_of_altTriple a σ T ha hσ with ⟨d, _hdcont, hdmem⟩
    exact ⟨d t, hdmem t ht⟩
  /-
  -- TODO(slice): Gordan/Stiemke alternative.  Writing `w_j := t ^ (a j)`
  -- (strictly increasing in `j` because `a` is `StrictMono` and `t > 1`), the
  -- fiber `F t` is the set of `d` in the open orthant `σ j · d j > 0` lying in
  -- the kernel of the `2 × s` linear map `d ↦ (∑ d j, ∑ d j w_j)`.  By the
  -- Gordan/Stiemke theorem this kernel meets the open positive orthant (after
  -- the diagonal sign change `d j ↦ σ j d j`) iff there is NO nonzero
  -- `(y0, y1)` with `σ j · (y0 + y1 · w_j) ≥ 0` for all `j`.  The affine
  -- function `w ↦ y0 + y1 w` changes sign at most once along the increasing
  -- `w_j`; so if `σ` has ≥ 2 sign changes no such `(y0, y1)` exists ⇒ the
  -- kernel meets the orthant ⇒ `F t` nonempty.  Conversely ≤ 1 sign change of
  -- `σ` yields an explicit separating `(y0, y1)` ⇒ `F t` empty.
  -/

/-! ## 3. Continuous section (analytic; PROVEN) -/

/-- **3** (analytic; PROVEN).  Given `2 ≤ signChanges σ`, there is a
continuous choice of a fiber point `d t ∈ F t` for every `t > 1`. -/
theorem exists_continuous_section (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (ha : StrictMono a) (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (h : 2 ≤ signChanges σ) :
    ∃ d : ℝ → (Fin s → ℝ), ContinuousOn d (Set.Ioi 1) ∧ ∀ t, 1 < t → d t ∈ F a σ t := by
  rcases exists_altTriple_of_two_signChanges σ hσ h with ⟨T⟩
  exact exists_continuous_section_of_altTriple a σ T ha hσ

/-! ## 4. Assembly + main statements (analytic; PROVEN) -/

theorem isPathConnected_setProd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {T : Set Y} (hS : IsPathConnected S) (hT : IsPathConnected T) :
    IsPathConnected (S ×ˢ T) := by
  rcases hS with ⟨x₀, hx₀, hjoinS⟩
  rcases hT with ⟨y₀, hy₀, hjoinT⟩
  refine ⟨(x₀, y₀), ⟨hx₀, hy₀⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hleft : JoinedIn (S ×ˢ T) (x₀, y₀) (x, y₀) := by
    rcases hjoinS hx with ⟨γ, hγ⟩
    refine ⟨γ.prod (Path.refl y₀), ?_⟩
    intro τ
    simp [Path.prod_coe, hγ τ, hy₀]
  have hright : JoinedIn (S ×ˢ T) (x, y₀) (x, y) := by
    rcases hjoinT hy with ⟨γ, hγ⟩
    refine ⟨(Path.refl x).prod γ, ?_⟩
    intro τ
    simp [Path.prod_coe, hx, hγ τ]
  exact hleft.trans hright

/-- **Lemma 1 (main).** If `σ` has at least two adjacent sign changes then
`region` is path-connected. -/
theorem region_isPathConnected (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (ha : StrictMono a) (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (h : 2 ≤ signChanges σ) :
    IsPathConnected (region a σ) := by
  classical
  rcases exists_altTriple_of_two_signChanges σ hσ h with ⟨T⟩
  let sec : ℝ → (Fin s → ℝ) := sectionFromTriple a σ T
  let J : Set (ℝ × (Fin s → ℝ)) := { z | 1 < z.1 ∧ z.2 ∈ F a σ z.1 }
  let I : Set (ℝ × (ℝ × (Fin s → ℝ))) := Set.Ioi (0 : ℝ) ×ˢ J
  let Ψ : ℝ × (ℝ × (Fin s → ℝ)) → (Fin s → ℝ) :=
    fun z j => z.2.2 j * z.1 ^ (-(a j : ℤ))
  have hsec_cont : ContinuousOn sec (Set.Ioi (1 : ℝ)) := by
    simpa [sec] using sectionFromTriple_continuousOn a σ T ha
  have hsec_mem : ∀ t, 1 < t → sec t ∈ F a σ t := by
    intro t ht
    simpa [sec] using sectionFromTriple_mem_F a σ T ha hσ ht
  have hJ : IsPathConnected J := by
    have hbaseI : (2 : ℝ) ∈ Set.Ioi (1 : ℝ) := by norm_num
    refine ⟨((2 : ℝ), sec 2), ⟨hbaseI, hsec_mem 2 hbaseI⟩, ?_⟩
    rintro ⟨t, d⟩ htd
    have ht : 1 < t := htd.1
    have hd : d ∈ F a σ t := htd.2
    have hIoi_pc : IsPathConnected (Set.Ioi (1 : ℝ)) :=
      (convex_Ioi (𝕜 := ℝ) (1 : ℝ)).isPathConnected ⟨(2 : ℝ), by norm_num⟩
    have hbase_to_t : JoinedIn (Set.Ioi (1 : ℝ)) (2 : ℝ) t :=
      hIoi_pc.joinedIn (2 : ℝ) hbaseI t ht
    have hsection : JoinedIn J ((2 : ℝ), sec 2) (t, sec t) := by
      rcases hbase_to_t with ⟨γ, hγ⟩
      have hpair_cont : ContinuousOn (fun x => (x, sec x)) (Set.Ioi (1 : ℝ)) :=
        ContinuousOn.prodMk continuousOn_id hsec_cont
      refine ⟨γ.map' (f := fun x => (x, sec x)) ?_, ?_⟩
      · exact hpair_cont.mono (range_subset_iff.2 hγ)
      · intro τ
        exact ⟨hγ τ, hsec_mem (γ τ) (hγ τ)⟩
    have hfiber_pc : IsPathConnected (F a σ t) :=
      (convex_fiber a σ t).isPathConnected ⟨sec t, hsec_mem t ht⟩
    have hfiber_join : JoinedIn (F a σ t) (sec t) d :=
      hfiber_pc.joinedIn (sec t) (hsec_mem t ht) d hd
    have hvertical : JoinedIn J (t, sec t) (t, d) := by
      rcases hfiber_join with ⟨γ, hγ⟩
      refine ⟨(Path.refl t).prod γ, ?_⟩
      intro τ
      change (t, γ τ) ∈ J
      exact ⟨ht, hγ τ⟩
    exact hsection.trans hvertical
  have hIoi0_pc : IsPathConnected (Set.Ioi (0 : ℝ)) :=
    (convex_Ioi (𝕜 := ℝ) (0 : ℝ)).isPathConnected ⟨(1 : ℝ), by norm_num⟩
  have hI : IsPathConnected I := by
    simpa [I] using isPathConnected_setProd hIoi0_pc hJ
  have hΨ_cont : ContinuousOn Ψ I := by
    rw [continuousOn_pi]
    intro j
    change ContinuousOn
      (fun z : ℝ × (ℝ × (Fin s → ℝ)) => z.2.2 j * z.1 ^ (-(a j : ℤ))) I
    have hdj : ContinuousOn (fun z : ℝ × (ℝ × (Fin s → ℝ)) => z.2.2 j) I := by
      fun_prop
    have hu_zpow : ContinuousOn
        (fun z : ℝ × (ℝ × (Fin s → ℝ)) => z.1 ^ (-(a j : ℤ))) I := by
      have hu_cont : ContinuousOn (fun z : ℝ × (ℝ × (Fin s → ℝ)) => z.1) I :=
        continuousOn_fst
      exact hu_cont.zpow₀ (-(a j : ℤ)) (fun z hz => Or.inl (ne_of_gt hz.1))
    exact hdj.mul hu_zpow
  have hΨ_image : Ψ '' I = region a σ := by
    ext c
    constructor
    · rintro ⟨⟨u, ⟨t, d⟩⟩, hz, rfl⟩
      rcases hz with ⟨hu, hJmem⟩
      rcases hJmem with ⟨ht, hdF⟩
      rcases hdF with ⟨hdpos, hsum, hwsum⟩
      have hu_ne : u ≠ 0 := ne_of_gt hu
      change (∀ j, σ j * (d j * u ^ (-(a j : ℤ))) > 0) ∧
        TwoPosRoots a (fun j => d j * u ^ (-(a j : ℤ)))
      constructor
      · intro j
        have hpow : 0 < u ^ (-(a j : ℤ)) := zpow_pos hu _
        rw [show σ j * (d j * u ^ (-(a j : ℤ))) =
          (σ j * d j) * u ^ (-(a j : ℤ)) by ring]
        exact mul_pos (hdpos j) hpow
      · have hfiber_eq :
            fiberCoeff a (fun j => d j * u ^ (-(a j : ℤ))) u = d := by
          funext j
          simp only [fiberCoeff_apply]
          rw [← zpow_natCast]
          have hmul : u ^ (-(a j : ℤ)) * u ^ (a j : ℤ) = 1 := by
            rw [← zpow_add₀ hu_ne]
            simp
          rw [mul_assoc, hmul, mul_one]
        have hPu : P a (fun j => d j * u ^ (-(a j : ℤ))) u = 0 := by
          rw [P_apply_eq_sum_fiber a (fun j => d j * u ^ (-(a j : ℤ))) u,
            hfiber_eq, hsum]
        have hPut : P a (fun j => d j * u ^ (-(a j : ℤ))) (u * t) = 0 := by
          rw [P_apply_mul_eq_sum_fiber_mul a (fun j => d j * u ^ (-(a j : ℤ))) u t,
            hfiber_eq, hwsum]
        exact ⟨u, u * t, hu, lt_mul_of_one_lt_right hu ht, hPu, hPut⟩
    · rintro ⟨hcpos, hroots⟩
      rcases hroots with ⟨u, v, hu, huv, hPu, hPv⟩
      let t : ℝ := v / u
      let d : Fin s → ℝ := fiberCoeff a c u
      refine ⟨(u, (t, d)), ?_, ?_⟩
      · constructor
        · exact hu
        · constructor
          · change 1 < t
            rw [one_lt_div hu]
            exact huv
          · change d ∈ F a σ t
            constructor
            · intro j
              exact (sign_pos_iff_fiber a σ c hu j).1 (hcpos j)
            · constructor
              · change (∑ j, fiberCoeff a c u j) = 0
                rw [← P_apply_eq_sum_fiber a c u]
                exact hPu
              · change (∑ j, fiberCoeff a c u j * t ^ (a j)) = 0
                have hut : u * t = v := by
                  dsimp [t]
                  field_simp [ne_of_gt hu]
                rw [← P_apply_mul_eq_sum_fiber_mul a c u t, hut]
                exact hPv
      · funext j
        change d j * u ^ (-(a j : ℤ)) = c j
        simp only [d, fiberCoeff_apply]
        rw [← zpow_natCast]
        have hmul : u ^ (a j : ℤ) * u ^ (-(a j : ℤ)) = 1 := by
          rw [← zpow_add₀ (ne_of_gt hu)]
          simp
        rw [mul_assoc, hmul, mul_one]
  simpa [hΨ_image] using hI.image' hΨ_cont

/-- The easy converse direction (Descartes' rule of signs): if `σ` has fewer than
two adjacent sign changes, the region is empty. -/
theorem region_empty_of_signChanges_lt_two (a : Fin s → ℕ) (σ : Fin s → ℝ)
    (hs : 0 < s) (ha : StrictMono a) (hσ : ∀ j, σ j = 1 ∨ σ j = -1)
    (h : signChanges σ < 2) :
    region a σ = ∅ := by
  -- Descartes' rule of signs, via the fiber reduction.  Two positive roots
  -- `0 < u < v` rescale to a point of the fiber `F t` at `t = v/u > 1`; but
  -- `signChanges σ < 2` makes every such fiber empty (`F_nonempty_iff`).
  rw [Set.eq_empty_iff_forall_notMem]
  rintro c ⟨hcpos, u, v, hu, huv, hPu, hPv⟩
  set t : ℝ := v / u with ht_def
  have ht : 1 < t := by rw [ht_def, one_lt_div hu]; exact huv
  have hut : u * t = v := by rw [ht_def]; field_simp
  have hdmem : fiberCoeff a c u ∈ F a σ t := by
    refine ⟨fun j => (sign_pos_iff_fiber a σ c hu j).1 (hcpos j), ?_, ?_⟩
    · rw [← P_apply_eq_sum_fiber a c u]; exact hPu
    · rw [← P_apply_mul_eq_sum_fiber_mul a c u t, hut]; exact hPv
  have hge : 2 ≤ signChanges σ :=
    (F_nonempty_iff a σ hs ha hσ ht).mp ⟨fiberCoeff a c u, hdmem⟩
  omega

end CRNTConnectivity
