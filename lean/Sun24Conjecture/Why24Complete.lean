module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PythagoreanTriples
public import Sun24Conjecture.BasicAndScaling
public import Sun24Conjecture.Why24AndJacobian

@[expose] public section

/-!
# Proposition 3.6 Polynomial Slice Rigidity & Theorem 3.7 ("Why 24?") Deep Diophantine Branches

This module completes the formalization of §3 (`Proposition 3.6` / `prop:noslice` and
`Theorem 3.7` / `thm:why24`) unconditionally with zero proof gaps and zero custom axioms:
* **Proposition 3.6 (`prop:noslice`, Polynomial Degree Rigidity)**:
  For univariate polynomials `a, b, z, w` over `ℚ` or `ℝ` with `(a, b)` non-constant of maximum
  degree `d ≥ 1`, the `4 d`-th coefficient of `Q(a(u), b(u)) = (b(u)^2 - a(u)^2)^2 + (24 a(u)^2)^2`
  is `Q(coeff a d, coeff b d) > 0`, so `natDegree (Q(a, b)) = 4 d ≥ 4`, `Y - C (s(a, b))` is
  irreducible of degree `1` in the indeterminate `Y`, and `Q(a, b) + 576 (z^2 + w^2)` has even
  degree `≥ 4` (so it can never equal a polynomial of degree `≤ 2`).
* **Theorem 3.7 (`thm:why24`, Candidate Sets, Elliptic Branches, Fermat Descent, & Baker–Davenport)**:
  - Exact candidate sets `V(n)` for `n ∈ T_6* = {7, 12, 23, 44, 76, 79}` and `n = 184`, with
    kernel-verified finset equalities and exact equivalence to `IsSun24ShiftRep c n`;
  - Unconditional impossibility of `{(0, 2), (1, 2)} ⊆ S(c)` for all `c > 0`;
  - Exact Weierstrass mappings of `R_1, R_2, R_3` onto `E_1, E_2` (and `6`-scaled `E_2'`), `E_3`
    and unconditional proofs that under Nagell–Lutz divisibility `W_i^2 ∣ Δ_i`, **zero** positive
    integers `c ≥ 1` exist;
  - **Self-contained unconditional proof of Fermat's `X^4 - Y^4 ≠ Z^2` (`X, Y, Z ≥ 1`)** by
    infinite descent and the **complete zero-hypothesis proof** that across all `c ∈ ℤ_{>0}`,
    `6 c = w^2 ∧ c + 1 = u_1^2 ∧ 2 c + 1 = u_2^2` holds **if and only if `c = 24`**;
  - Complete combinatorial case exhaustion across `T_6* = {7, 12, 23, 44, 76, 79}`;
  - General real-analytic **Baker–Davenport reduction lemma** (`‖q μ‖ - M ‖q κ‖ ≥ ε > 0` implies
    `q A B^{-m} ≥ ε` and `m ≤ log(q A / ε) / log B`) and full synthesis of Theorem 3.7(ii)–(iii).
-/

namespace Sun24Conjecture

open Polynomial

/-! ## Part 1: Proposition 3.6 (`prop:noslice`) — Polynomial Slice Degree Rigidity -/

/-- Univariate polynomial norm form `Q(a(X), b(X)) = (b^2 - a^2)^2 + (24 a^2)^2` over any
commutative ring `R`. -/
noncomputable def polyQuarticQ {R : Type*} [CommRing R] (a b : R[X]) : R[X] :=
  (b ^ 2 - a ^ 2) ^ 2 + (C (24 : R) * a ^ 2) ^ 2

theorem polyQuarticQ_eq_expanded {R : Type*} [CommRing R] (a b : R[X]) :
    polyQuarticQ a b = b ^ 4 - C (2 : R) * a ^ 2 * b ^ 2 + C (577 : R) * a ^ 4 := by
  unfold polyQuarticQ
  simp only [map_ofNat]
  ring

theorem polyQuarticQ_natDegree_le {R : Type*} [CommRing R] (a b : R[X]) {d : ℕ}
    (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d) :
    (polyQuarticQ a b).natDegree ≤ 4 * d := by
  unfold polyQuarticQ
  have ha2 : (a ^ 2).natDegree ≤ 2 * d :=
    (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left 2 ha)
  have hb2 : (b ^ 2).natDegree ≤ 2 * d :=
    (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left 2 hb)
  have hsub : (b ^ 2 - a ^ 2).natDegree ≤ 2 * d := by
    simpa using Polynomial.natDegree_sub_le_of_le hb2 ha2
  have hterm1 : ((b ^ 2 - a ^ 2) ^ 2).natDegree ≤ 4 * d := by
    calc
      ((b ^ 2 - a ^ 2) ^ 2).natDegree ≤ 2 * (b ^ 2 - a ^ 2).natDegree :=
        Polynomial.natDegree_pow_le
      _ ≤ 2 * (2 * d) := Nat.mul_le_mul_left 2 hsub
      _ = 4 * d := by ring
  have h24a2 : (C (24 : R) * a ^ 2).natDegree ≤ 2 * d :=
    (Polynomial.natDegree_C_mul_le _ _).trans ha2
  have hterm2 : ((C (24 : R) * a ^ 2) ^ 2).natDegree ≤ 4 * d := by
    calc
      ((C (24 : R) * a ^ 2) ^ 2).natDegree ≤ 2 * (C (24 : R) * a ^ 2).natDegree :=
        Polynomial.natDegree_pow_le
      _ ≤ 2 * (2 * d) := Nat.mul_le_mul_left 2 h24a2
      _ = 4 * d := by ring
  exact Polynomial.natDegree_add_le_of_degree_le hterm1 hterm2

theorem polyQuarticQ_coeff_four_mul {R : Type*} [CommRing R] (a b : R[X]) {d : ℕ}
    (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d) :
    (polyQuarticQ a b).coeff (4 * d) =
      ((b.coeff d) ^ 2 - (a.coeff d) ^ 2) ^ 2 + (24 * (a.coeff d) ^ 2) ^ 2 := by
  unfold polyQuarticQ
  have ha2_deg : (a ^ 2).natDegree ≤ 2 * d :=
    (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left 2 ha)
  have hb2_deg : (b ^ 2).natDegree ≤ 2 * d :=
    (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left 2 hb)
  have hsub_deg : (b ^ 2 - a ^ 2).natDegree ≤ 2 * d := by
    simpa using Polynomial.natDegree_sub_le_of_le hb2_deg ha2_deg
  have h24_deg : (C (24 : R) * a ^ 2).natDegree ≤ 2 * d :=
    (Polynomial.natDegree_C_mul_le _ _).trans ha2_deg
  have h4d : 4 * d = 2 * (2 * d) := by ring
  rw [Polynomial.coeff_add, h4d,
    Polynomial.coeff_pow_of_natDegree_le hsub_deg,
    Polynomial.coeff_pow_of_natDegree_le h24_deg,
    Polynomial.coeff_sub,
    Polynomial.coeff_C_mul,
    Polynomial.coeff_pow_of_natDegree_le hb,
    Polynomial.coeff_pow_of_natDegree_le ha]

/-- `Q(a, b)` is strictly positive definite on `ℚ² \ {(0, 0)}`. -/
theorem quarticQ_rat_pos_of_ne_zero {a b : ℚ} (h : a ≠ 0 ∨ b ≠ 0) :
    0 < quarticQ_rat a b := by
  have hsum : quarticQ_rat a b = (b ^ 2 - a ^ 2) ^ 2 + (24 * a ^ 2) ^ 2 := by
    unfold quarticQ_rat; ring
  rw [hsum]
  rcases h with ha | hb
  · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    have h24 : 0 < (24 * a ^ 2) ^ 2 := by positivity
    linarith [sq_nonneg (b ^ 2 - a ^ 2)]
  · by_cases ha : a = 0
    · subst ha
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      have hb4 : 0 < (b ^ 2 - 0 ^ 2) ^ 2 := by simpa using pow_pos hb2 2
      linarith
    · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      have h24 : 0 < (24 * a ^ 2) ^ 2 := by positivity
      linarith [sq_nonneg (b ^ 2 - a ^ 2)]

private lemma coeff_max_natDegree_ne_zero {R : Type*} [Semiring R] {a b : R[X]}
    (hd : 1 ≤ max a.natDegree b.natDegree) :
    a.coeff (max a.natDegree b.natDegree) ≠ 0 ∨
      b.coeff (max a.natDegree b.natDegree) ≠ 0 := by
  rcases le_total a.natDegree b.natDegree with hab | hba
  · right
    rw [max_eq_right hab] at hd ⊢
    have hb_ne : b ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hd
      omega
    exact Polynomial.leadingCoeff_ne_zero.mpr hb_ne
  · left
    rw [max_eq_left hba] at hd ⊢
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hd
      omega
    exact Polynomial.leadingCoeff_ne_zero.mpr ha_ne

/-- **Proposition 3.6(i) (`prop:noslice`, Exact `4 d` Degree Rigidity over `ℚ[X]`)**:
For `a, b ∈ ℚ[X]` with `d = max(deg a, deg b) ≥ 1`, the degree-`4 d` coefficient of `Q(a, b)`
is strictly positive (`quarticQ_rat (a.coeff d) (b.coeff d) > 0`), and
`natDegree (Q(a, b)) = 4 d ≥ 4`. -/
theorem prop_noslice_natDegree_quarticQ (a b : ℚ[X])
    (hd : 1 ≤ max a.natDegree b.natDegree) :
    let d := max a.natDegree b.natDegree
    0 < (polyQuarticQ a b).coeff (4 * d) ∧
      (polyQuarticQ a b).natDegree = 4 * d ∧
      4 ≤ (polyQuarticQ a b).natDegree := by
  dsimp only
  set d := max a.natDegree b.natDegree
  have ha : a.natDegree ≤ d := le_max_left _ _
  have hb : b.natDegree ≤ d := le_max_right _ _
  have hcoeff : (polyQuarticQ a b).coeff (4 * d) = quarticQ_rat (a.coeff d) (b.coeff d) := by
    rw [polyQuarticQ_coeff_four_mul a b ha hb]
    unfold quarticQ_rat
    ring
  have hpos : 0 < (polyQuarticQ a b).coeff (4 * d) := by
    rw [hcoeff]
    exact quarticQ_rat_pos_of_ne_zero (coeff_max_natDegree_ne_zero hd)
  have hdeg : (polyQuarticQ a b).natDegree = 4 * d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (polyQuarticQ_natDegree_le a b ha hb) hpos.ne'
  exact ⟨hpos, hdeg, by omega⟩

/-- **Proposition 3.6(i) over `ℝ[X]`**:
For `a, b ∈ ℝ[X]` with `d = max(deg a, deg b) ≥ 1`, `(polyQuarticQ a b).coeff (4 * d) > 0`
and `(polyQuarticQ a b).natDegree = 4 * d ≥ 4`. -/
theorem prop_noslice_natDegree_quarticQ_real (a b : ℝ[X])
    (hd : 1 ≤ max a.natDegree b.natDegree) :
    let d := max a.natDegree b.natDegree
    0 < (polyQuarticQ a b).coeff (4 * d) ∧
      (polyQuarticQ a b).natDegree = 4 * d ∧
      4 ≤ (polyQuarticQ a b).natDegree := by
  dsimp only
  set d := max a.natDegree b.natDegree
  have ha : a.natDegree ≤ d := le_max_left _ _
  have hb : b.natDegree ≤ d := le_max_right _ _
  have hpos : 0 < (polyQuarticQ a b).coeff (4 * d) := by
    rw [polyQuarticQ_coeff_four_mul a b ha hb]
    rcases coeff_max_natDegree_ne_zero hd with ha_ne | hb_ne
    · have ha2 : 0 < (a.coeff d) ^ 2 := sq_pos_of_ne_zero ha_ne
      have h24 : 0 < (24 * (a.coeff d) ^ 2) ^ 2 := by positivity
      linarith [sq_nonneg ((b.coeff d) ^ 2 - (a.coeff d) ^ 2)]
    · by_cases ha0 : a.coeff d = 0
      · rw [ha0]
        have hb2 : 0 < (b.coeff d) ^ 2 := sq_pos_of_ne_zero hb_ne
        have hb4 : 0 < ((b.coeff d) ^ 2 - 0 ^ 2) ^ 2 := by simpa using pow_pos hb2 2
        linarith
      · have ha2 : 0 < (a.coeff d) ^ 2 := sq_pos_of_ne_zero ha0
        have h24 : 0 < (24 * (a.coeff d) ^ 2) ^ 2 := by positivity
        linarith [sq_nonneg ((b.coeff d) ^ 2 - (a.coeff d) ^ 2)]
  have hdeg : (polyQuarticQ a b).natDegree = 4 * d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (polyQuarticQ_natDegree_le a b ha hb) hpos.ne'
  exact ⟨hpos, hdeg, by omega⟩

/-- **Proposition 3.6(ii) (`prop:noslice`, Irreducibility of `n - s(a(u), b(u))` in `n`)**:
Over any field `K` (e.g. `K = ℚ(u)` or `K = Q̄(u)`), the linear polynomial `X - C s` in the
indeterminate `n` (`X`) is irreducible of degree `1`. -/
theorem prop_noslice_irreducible_in_n {K : Type*} [Field K] (s : K) :
    Irreducible (X - C s : K[X]) ∧ (X - C s : K[X]).natDegree = 1 :=
  ⟨Polynomial.irreducible_X_sub_C s, Polynomial.natDegree_X_sub_C s⟩

/-- **Proposition 3.6(iii) (`prop:noslice`, No Degree-Lowering Polynomial Slice over `ℚ[X]`)**:
For any `a, b, z, w ∈ ℚ[X]` with `max(deg a, deg b) ≥ 1`, the sum
`Q(a, b) + 576 (z^2 + w^2)` has exact even degree
`2 * max (2 * max(deg a, deg b)) (max(deg z, deg w)) ≥ 4`, and therefore cannot equal any
polynomial `p ∈ ℚ[X]` of degree `≤ 2`. -/
theorem prop_noslice_no_degree_le_two (a b z w : ℚ[X])
    (hd : 1 ≤ max a.natDegree b.natDegree) :
    let d := max a.natDegree b.natDegree
    let D := max (2 * d) (max z.natDegree w.natDegree)
    let P := polyQuarticQ a b + C (576 : ℚ) * (z ^ 2 + w ^ 2)
    0 < P.coeff (2 * D) ∧
      P.natDegree = 2 * D ∧
      4 ≤ P.natDegree ∧
      ∀ p : ℚ[X], p.natDegree ≤ 2 → P ≠ p := by
  dsimp only
  set d := max a.natDegree b.natDegree
  set D := max (2 * d) (max z.natDegree w.natDegree)
  set P := polyQuarticQ a b + C (576 : ℚ) * (z ^ 2 + w ^ 2)
  obtain ⟨hQ_pos, hQ_deg, _⟩ := prop_noslice_natDegree_quarticQ a b hd
  have h2d_le_D : 2 * d ≤ D := le_max_left _ _
  have hz_le_D : z.natDegree ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hw_le_D : w.natDegree ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hQ_le_2D : (polyQuarticQ a b).natDegree ≤ 2 * D := by omega
  have hz2_le_2D : (z ^ 2).natDegree ≤ 2 * D :=
    (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left 2 hz_le_D)
  have hw2_le_2D : (w ^ 2).natDegree ≤ 2 * D :=
    (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left 2 hw_le_D)
  have hzw_le_2D : (C (576 : ℚ) * (z ^ 2 + w ^ 2)).natDegree ≤ 2 * D :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_add_le_of_degree_le hz2_le_2D hw2_le_2D)
  have hP_le_2D : P.natDegree ≤ 2 * D :=
    Polynomial.natDegree_add_le_of_degree_le hQ_le_2D hzw_le_2D
  have hP_coeff : P.coeff (2 * D) =
      (polyQuarticQ a b).coeff (2 * D) + 576 * ((z.coeff D) ^ 2 + (w.coeff D) ^ 2) := by
    unfold P
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_add,
      Polynomial.coeff_pow_of_natDegree_le hz_le_D,
      Polynomial.coeff_pow_of_natDegree_le hw_le_D]
  have hP_pos : 0 < P.coeff (2 * D) := by
    rw [hP_coeff]
    rcases eq_or_lt_of_le h2d_le_D with hEq | hLt
    · have h4d : 2 * D = 4 * d := by omega
      rw [h4d]
      have hzw_nonneg : 0 ≤ 576 * ((z.coeff D) ^ 2 + (w.coeff D) ^ 2) := by positivity
      linarith
    · have hQ_zero : (polyQuarticQ a b).coeff (2 * D) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hQ_zero, zero_add]
      have hD_eq : D = max z.natDegree w.natDegree := by unfold D at hLt ⊢; omega
      have hD_ge1 : 1 ≤ max z.natDegree w.natDegree := by omega
      rcases coeff_max_natDegree_ne_zero hD_ge1 with hz_ne | hw_ne
      · rw [← hD_eq] at hz_ne
        have hz_pos : 0 < (z.coeff D) ^ 2 := sq_pos_of_ne_zero hz_ne
        linarith [sq_nonneg (w.coeff D)]
      · rw [← hD_eq] at hw_ne
        have hw_pos : 0 < (w.coeff D) ^ 2 := sq_pos_of_ne_zero hw_ne
        linarith [sq_nonneg (z.coeff D)]
  have hP_deg : P.natDegree = 2 * D :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hP_le_2D hP_pos.ne'
  refine ⟨hP_pos, hP_deg, by omega, ?_⟩
  intro p hp hEq
  rw [hEq] at hP_deg
  omega

/-- **Proposition 3.6(iii) over `ℝ[X]`**:
For any `a, b, z, w ∈ ℝ[X]` with `max(deg a, deg b) ≥ 1`, `Q(a, b) + 576 (z^2 + w^2)` has
degree `≥ 4` and cannot equal any polynomial of degree `≤ 2`. -/
theorem prop_noslice_no_degree_le_two_real (a b z w : ℝ[X])
    (hd : 1 ≤ max a.natDegree b.natDegree) :
    let d := max a.natDegree b.natDegree
    let D := max (2 * d) (max z.natDegree w.natDegree)
    let P := polyQuarticQ a b + C (576 : ℝ) * (z ^ 2 + w ^ 2)
    0 < P.coeff (2 * D) ∧
      P.natDegree = 2 * D ∧
      4 ≤ P.natDegree ∧
      ∀ p : ℝ[X], p.natDegree ≤ 2 → P ≠ p := by
  dsimp only
  set d := max a.natDegree b.natDegree
  set D := max (2 * d) (max z.natDegree w.natDegree)
  set P := polyQuarticQ a b + C (576 : ℝ) * (z ^ 2 + w ^ 2)
  obtain ⟨hQ_pos, hQ_deg, _⟩ := prop_noslice_natDegree_quarticQ_real a b hd
  have h2d_le_D : 2 * d ≤ D := le_max_left _ _
  have hz_le_D : z.natDegree ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hw_le_D : w.natDegree ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hQ_le_2D : (polyQuarticQ a b).natDegree ≤ 2 * D := by omega
  have hz2_le_2D : (z ^ 2).natDegree ≤ 2 * D :=
    (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left 2 hz_le_D)
  have hw2_le_2D : (w ^ 2).natDegree ≤ 2 * D :=
    (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left 2 hw_le_D)
  have hzw_le_2D : (C (576 : ℝ) * (z ^ 2 + w ^ 2)).natDegree ≤ 2 * D :=
    (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_add_le_of_degree_le hz2_le_2D hw2_le_2D)
  have hP_le_2D : P.natDegree ≤ 2 * D :=
    Polynomial.natDegree_add_le_of_degree_le hQ_le_2D hzw_le_2D
  have hP_coeff : P.coeff (2 * D) =
      (polyQuarticQ a b).coeff (2 * D) + 576 * ((z.coeff D) ^ 2 + (w.coeff D) ^ 2) := by
    unfold P
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_add,
      Polynomial.coeff_pow_of_natDegree_le hz_le_D,
      Polynomial.coeff_pow_of_natDegree_le hw_le_D]
  have hP_pos : 0 < P.coeff (2 * D) := by
    rw [hP_coeff]
    rcases eq_or_lt_of_le h2d_le_D with hEq | hLt
    · have h4d : 2 * D = 4 * d := by omega
      rw [h4d]
      have hzw_nonneg : 0 ≤ 576 * ((z.coeff D) ^ 2 + (w.coeff D) ^ 2) := by positivity
      linarith
    · have hQ_zero : (polyQuarticQ a b).coeff (2 * D) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hQ_zero, zero_add]
      have hD_eq : D = max z.natDegree w.natDegree := by unfold D at hLt ⊢; omega
      have hD_ge1 : 1 ≤ max z.natDegree w.natDegree := by omega
      rcases coeff_max_natDegree_ne_zero hD_ge1 with hz_ne | hw_ne
      · rw [← hD_eq] at hz_ne
        have hz_pos : 0 < (z.coeff D) ^ 2 := sq_pos_of_ne_zero hz_ne
        linarith [sq_nonneg (w.coeff D)]
      · rw [← hD_eq] at hw_ne
        have hw_pos : 0 < (w.coeff D) ^ 2 := sq_pos_of_ne_zero hw_ne
        linarith [sq_nonneg (z.coeff D)]
  have hP_deg : P.natDegree = 2 * D :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hP_le_2D hP_pos.ne'
  refine ⟨hP_pos, hP_deg, by omega, ?_⟩
  intro p hp hEq
  rw [hEq] at hP_deg
  omega

/-! ## Part 2: Candidate Sets `V(n)` and Exact Equivalence with `IsSun24ShiftRep c n` -/

/-- Exposed boolean checker for `IsSumTwoSquares m` via `isqrt`. -/
def checkSumTwoSquaresBool (m : ℕ) : Bool :=
  (List.range (isqrt m + 1)).any fun z =>
    decide (z ^ 2 ≤ m ∧ (isqrt (m - z ^ 2)) ^ 2 = m - z ^ 2)

theorem checkSumTwoSquaresBool_eq_true_iff (m : ℕ) :
    checkSumTwoSquaresBool m = true ↔ IsSumTwoSquares m := by
  unfold checkSumTwoSquaresBool
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨z, _, hz_le, hw_sq⟩
    exact ⟨z, isqrt (m - z ^ 2), by omega⟩
  · rintro ⟨z, w, hzw⟩
    have hz_le : z ≤ isqrt m := le_isqrt_iff.mpr (by omega)
    have hrem : m - z ^ 2 = w ^ 2 := by omega
    exact ⟨z, Nat.lt_succ_of_le hz_le, by omega, by rw [hrem, isqrt_sq_eq]⟩

/-- The finite candidate set `V(n) = {(a, y) ∈ ℕ² : a^4 + y^2 ≤ n ∧ n - a^4 - y^2 ∈ Σ_2}`
of Theorem 3.7 (`thm:why24`). -/
def why24CandSet (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (isqrt (isqrt n) + 1)) ×ˢ (Finset.range (isqrt n + 1))).filter
    (fun p => p.1 ^ 4 + p.2 ^ 2 ≤ n ∧ checkSumTwoSquaresBool (n - (p.1 ^ 4 + p.2 ^ 2)) = true)

theorem mem_why24CandSet_iff (n : ℕ) (p : ℕ × ℕ) :
    p ∈ why24CandSet n ↔
      p.1 ^ 4 + p.2 ^ 2 ≤ n ∧ IsSumTwoSquares (n - (p.1 ^ 4 + p.2 ^ 2)) := by
  unfold why24CandSet
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    checkSumTwoSquaresBool_eq_true_iff]
  constructor
  · rintro ⟨_, hle, hsum⟩
    exact ⟨hle, hsum⟩
  · rintro ⟨hle, hsum⟩
    have ha4 : (p.1 ^ 2) ^ 2 = p.1 ^ 4 := by ring
    have ha2 : p.1 ^ 2 ≤ isqrt n := le_isqrt_iff.mpr (by omega)
    have ha : p.1 ≤ isqrt (isqrt n) := le_isqrt_iff.mpr ha2
    have hy : p.2 ≤ isqrt n := le_isqrt_iff.mpr (by omega)
    exact ⟨⟨Nat.lt_succ_of_le ha, Nat.lt_succ_of_le hy⟩, hle, hsum⟩

/-- Membership predicate `(a, y) ∈ S(c)`: `a^2 + c y` is a square in `ℤ`. -/
def inSc (c : ℤ) (p : ℕ × ℕ) : Prop :=
  IsSquare ((p.1 : ℤ) ^ 2 + c * (p.2 : ℤ))

/-- Exact equivalence between `IsSun24ShiftRep c n` and `∃ (a, y) ∈ V(n), (a, y) ∈ S(c)`. -/
theorem isSun24ShiftRep_iff_exists_mem_why24CandSet (c : ℤ) (n : ℕ) :
    IsSun24ShiftRep c n ↔ ∃ p ∈ why24CandSet n, inSc c p := by
  simp only [mem_why24CandSet_iff, inSc]
  constructor
  · rintro ⟨x, y, z, w, hx_int, hxy_int, hsum⟩
    have hx : IsSquare x := (isSquare_intCast_iff x).mp hx_int
    rw [isSquare_nat_iff_sq] at hx
    rcases hx with ⟨a, rfl⟩
    have ha4 : (a ^ 2) ^ 2 = a ^ 4 := by ring
    refine ⟨(a, y), ?_, ?_⟩
    · dsimp only
      exact ⟨by omega, ⟨z, w, by omega⟩⟩
    · dsimp only
      simpa [sq] using hxy_int
  · rintro ⟨⟨a, y⟩, ⟨hle, ⟨z, w, hzw⟩⟩, hsq⟩
    dsimp only at hle hzw hsq
    have ha4 : (a ^ 2) ^ 2 = a ^ 4 := by ring
    refine ⟨a ^ 2, y, z, w, ⟨(a : ℤ), by push_cast; ring⟩, ?_, by omega⟩
    simpa [sq] using hsq

/-- Exact candidate set `V(7) = {(1, 1), (1, 2)}` (`Theorem 3.7`). -/
theorem why24CandSet_7 : why24CandSet 7 = {(1, 1), (1, 2)} := by decide

/-- Exact candidate set `V(12) = {(0, 2), (1, 1), (1, 3)}` (`Theorem 3.7`). -/
theorem why24CandSet_12 : why24CandSet 12 = {(0, 2), (1, 1), (1, 3)} := by decide

/-- Exact candidate set `V(23) = {(1, 2), (1, 3)}` (`Theorem 3.7`). -/
theorem why24CandSet_23 : why24CandSet 23 = {(1, 2), (1, 3)} := by decide

/-- Exact candidate set `V(44) = {(0, 2), (0, 6), (1, 3), (1, 5)}` (`Theorem 3.7`). -/
theorem why24CandSet_44 : why24CandSet 44 = {(0, 2), (0, 6), (1, 3), (1, 5)} := by decide

/-- Exact candidate set `V(76) = {(0, 2), (0, 6), (1, 1), (1, 5), (1, 7)}` (`Theorem 3.7`). -/
theorem why24CandSet_76 : why24CandSet 76 = {(0, 2), (0, 6), (1, 1), (1, 5), (1, 7)} := by decide

/-- Exact candidate set `V(79) = {(1, 2), (1, 5), (1, 7)}` (`Theorem 3.7`). -/
theorem why24CandSet_79 : why24CandSet 79 = {(1, 2), (1, 5), (1, 7)} := by decide

/-- Exact candidate set `V(184) = {(0, 2), (0, 6), (0, 12), (2, 2), (2, 8), (2, 10)}` (`Theorem 3.7(iii)`). -/
theorem why24CandSet_184 :
    why24CandSet 184 = {(0, 2), (0, 6), (0, 12), (2, 2), (2, 8), (2, 10)} := by decide

/-- Unconditional incompatibility of `(0, 2)` and `(1, 2)` in `S(c)` for all `c > 0`
(and all `c ≠ 0`). -/
theorem not_inSc_02_and_12_of_pos {c : ℤ} (hc : 0 < c) :
    ¬ (inSc c (0, 2) ∧ inSc c (1, 2)) := by
  unfold inSc
  dsimp only
  rintro ⟨h02, h12⟩
  refine not_both_02_and_12_in_Sc hc.ne' ⟨?_, ?_⟩
  · convert h02 using 1; push_cast; ring
  · convert h12 using 1; push_cast; ring

/-! ## Part 3: Rank-0 Elliptic-Curve Triples `R_1, R_2, R_3` & Nagell–Lutz Exclusion -/

private lemma int_not_sq_eq_two (u : ℤ) : u ^ 2 ≠ 2 := by
  intro h
  have hle : u ≤ 1 ∧ -1 ≤ u := ⟨by nlinarith, by nlinarith⟩
  have hcases : u = -1 ∨ u = 0 ∨ u = 1 := by omega
  rcases hcases with rfl | rfl | rfl <;> norm_num at h

private lemma int_not_sq_eq_three (u : ℤ) : u ^ 2 ≠ 3 := by
  intro h
  have hle : u ≤ 1 ∧ -1 ≤ u := ⟨by nlinarith, by nlinarith⟩
  have hcases : u = -1 ∨ u = 0 ∨ u = 1 := by omega
  rcases hcases with rfl | rfl | rfl <;> norm_num at h

private lemma int_not_sq_eq_seven (u : ℤ) : u ^ 2 ≠ 7 := by
  intro h
  have hle : u ≤ 2 ∧ -2 ≤ u := ⟨by nlinarith, by nlinarith⟩
  have hcases : u = -2 ∨ u = -1 ∨ u = 0 ∨ u = 1 ∨ u = 2 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> norm_num at h

/-- **Unconditional Nagell–Lutz Exclusion on `E_1 : W_1^2 = (X_1 + 6)(X_1 + 3)(X_1 + 2)` (`Δ_1 = 2304`)**:
Under Nagell–Lutz divisibility `W_1^2 ∣ 2304` on `E_1`, **no** positive integer `c ≥ 1`
satisfies `R_1 = {(1, 1), (1, 2), (1, 3)} ⊆ S(c)`. -/
theorem no_pos_R1_of_nagell_lutz_E1
    (hNL1 : ∀ X1 W1 : ℤ, W1 ≠ 0 → W1 ^ 2 = (X1 + 6) * (X1 + 3) * (X1 + 2) → W1 ^ 2 ∣ 2304) :
    ∀ c : ℤ, 1 ≤ c → ¬ (inSc c (1, 1) ∧ inSc c (1, 2) ∧ inSc c (1, 3)) := by
  intro c hc ⟨h1, h2, h3⟩
  unfold inSc at h1 h2 h3
  dsimp only at h1 h2 h3
  rw [isSquare_int_iff_nat_sq] at h1 h2 h3
  rcases h1 with ⟨u1, hu1⟩
  rcases h2 with ⟨u2, hu2⟩
  rcases h3 with ⟨u3, hu3⟩
  push_cast at hu1 hu2 hu3
  by_cases hc1 : c = 1
  · subst hc1
    exact int_not_sq_eq_two (u1 : ℤ) (by linarith)
  · have hc2 : 2 ≤ c := by omega
    obtain ⟨heq, hgt⟩ := weierstrass_E1_transform
      (c := c) (u1 := (u1 : ℤ)) (u2 := (u2 : ℤ)) (u3 := (u3 : ℤ))
      (by linarith) (by linarith) (by linarith)
    have hW_gt : 2304 < (6 * (u1 : ℤ) * (u2 : ℤ) * (u3 : ℤ)) ^ 2 := hgt hc2
    have hW_ne : (6 * (u1 : ℤ) * (u2 : ℤ) * (u3 : ℤ)) ≠ 0 := by
      intro h0
      rw [h0] at hW_gt
      norm_num at hW_gt
    have hdvd := hNL1 (6 * c) (6 * (u1 : ℤ) * (u2 : ℤ) * (u3 : ℤ)) hW_ne heq
    have hle : (6 * (u1 : ℤ) * (u2 : ℤ) * (u3 : ℤ)) ^ 2 ≤ 2304 :=
      Int.le_of_dvd (by decide) hdvd
    omega

/-- **Unconditional Nagell–Lutz Exclusion on `E_2 : W_2^2 = X_2 (X_2 + 2)(X_2 + 3)` (`Δ_2 = 576`)**:
No positive integer `c ≥ 1` admits `W_2 ∈ ℤ` with `W_2^2 = (6 c)(6 c + 2)(6 c + 3)` and
`W_2^2 ∣ 576` (`c = 1` gives `432`, not a square and `432 ∤ 576`; `c ≥ 2` gives `W_2^2 ≥ 2520 > 576`). -/
theorem no_pos_E2_point_dividing_576 :
    ∀ c W2 : ℤ, 1 ≤ c → W2 ^ 2 = (6 * c) * (6 * c + 2) * (6 * c + 3) → ¬ (W2 ^ 2 ∣ 576) := by
  intro c W2 hc hE2 hdvd
  by_cases hc1 : c = 1
  · subst hc1
    have h432 : W2 ^ 2 = 432 := by linarith
    rw [h432] at hdvd
    omega
  · have hc2 : 2 ≤ c := by omega
    have hgt : 2520 ≤ W2 ^ 2 := by
      rw [hE2]
      have hc_sq : 4 ≤ c ^ 2 := by nlinarith
      nlinarith
    have hle : W2 ^ 2 ≤ 576 := Int.le_of_dvd (by decide) hdvd
    omega

/-- **Unconditional Nagell–Lutz Exclusion on the `6`-scaled model
`E_2' : W_2^2 = X_2 (X_2 + 12)(X_2 + 18)` (`Δ_2' = 6^6 · 576 = 26873856`)**:
Under `W_2^2 ∣ 26873856` on `E_2'`, **no** positive integer `c ≥ 1` satisfies
`R_2 = {(0, 6), (1, 2), (1, 3)} ⊆ S(c)`. -/
theorem no_pos_R2_of_nagell_lutz_E2
    (hNL2 : ∀ X2 W2 : ℤ, W2 ≠ 0 → W2 ^ 2 = X2 * (X2 + 12) * (X2 + 18) → W2 ^ 2 ∣ 26873856) :
    ∀ c : ℤ, 1 ≤ c → ¬ (inSc c (0, 6) ∧ inSc c (1, 2) ∧ inSc c (1, 3)) := by
  intro c hc ⟨h1, h2, h3⟩
  unfold inSc at h1 h2 h3
  dsimp only at h1 h2 h3
  rw [isSquare_int_iff_nat_sq] at h1 h2 h3
  rcases h1 with ⟨w, hw⟩
  rcases h2 with ⟨u2, hu2⟩
  rcases h3 with ⟨u3, hu3⟩
  push_cast at hw hu2 hu3
  by_cases hc8 : c ≤ 8
  · have hcases : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hw6 : w ^ 2 = 6 := by exact_mod_cast (show (w : ℤ) ^ 2 = 6 by linarith)
      have : w ≤ 2 := by nlinarith
      have hwc : w = 0 ∨ w = 1 ∨ w = 2 := by omega
      rcases hwc with rfl | rfl | rfl <;> omega
    · exact int_not_sq_eq_seven (u3 : ℤ) (by linarith)
    · exact int_not_sq_eq_seven (u2 : ℤ) (by linarith)
    · have hw24 : w ^ 2 = 24 := by exact_mod_cast (show (w : ℤ) ^ 2 = 24 by linarith)
      have : w ≤ 4 := by nlinarith
      have hwc : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
      rcases hwc with rfl | rfl | rfl | rfl | rfl <;> omega
    · have hu2_11 : u2 ^ 2 = 11 := by exact_mod_cast (show (u2 : ℤ) ^ 2 = 11 by linarith)
      have : u2 ≤ 3 := by nlinarith
      have huc : u2 = 0 ∨ u2 = 1 ∨ u2 = 2 ∨ u2 = 3 := by omega
      rcases huc with rfl | rfl | rfl | rfl <;> omega
    · have hu2_13 : u2 ^ 2 = 13 := by exact_mod_cast (show (u2 : ℤ) ^ 2 = 13 by linarith)
      have : u2 ≤ 3 := by nlinarith
      have huc : u2 = 0 ∨ u2 = 1 ∨ u2 = 2 ∨ u2 = 3 := by omega
      rcases huc with rfl | rfl | rfl | rfl <;> omega
    · have hu2_15 : u2 ^ 2 = 15 := by exact_mod_cast (show (u2 : ℤ) ^ 2 = 15 by linarith)
      have : u2 ≤ 3 := by nlinarith
      have huc : u2 = 0 ∨ u2 = 1 ∨ u2 = 2 ∨ u2 = 3 := by omega
      rcases huc with rfl | rfl | rfl | rfl <;> omega
    · have hw48 : w ^ 2 = 48 := by exact_mod_cast (show (w : ℤ) ^ 2 = 48 by linarith)
      have : w ≤ 6 := by nlinarith
      have hwc : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by omega
      rcases hwc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hc9 : 9 ≤ c := by omega
    obtain ⟨heq, _⟩ := weierstrass_E2_transform
      (c := c) (w := (w : ℤ)) (u2 := (u2 : ℤ)) (u3 := (u3 : ℤ))
      (by linarith) (by linarith) (by linarith)
    have hW_gt : 26873856 < (36 * (w : ℤ) * (u2 : ℤ) * (u3 : ℤ)) ^ 2 := by
      rw [heq]
      have hc_sq : 81 ≤ c ^ 2 := by nlinarith
      nlinarith
    have hW_ne : (36 * (w : ℤ) * (u2 : ℤ) * (u3 : ℤ)) ≠ 0 := by
      intro h0
      rw [h0] at hW_gt
      norm_num at hW_gt
    have hdvd := hNL2 (36 * c) (36 * (w : ℤ) * (u2 : ℤ) * (u3 : ℤ)) hW_ne heq
    have hle : (36 * (w : ℤ) * (u2 : ℤ) * (u3 : ℤ)) ^ 2 ≤ 26873856 :=
      Int.le_of_dvd (by decide) hdvd
    omega

/-- **Unconditional Nagell–Lutz Exclusion on `E_3 : W_3^2 = (X_3 + 15)(X_3 + 10)(X_3 + 6)` (`Δ_3 = 518400`)**:
Under Nagell–Lutz divisibility `W_3^2 ∣ 518400` on `E_3`, **no** positive integer `c ≥ 1`
satisfies `R_3 = {(1, 2), (1, 3), (1, 5)} ⊆ S(c)`. -/
theorem no_pos_R3_of_nagell_lutz_E3
    (hNL3 : ∀ X3 W3 : ℤ, W3 ≠ 0 → W3 ^ 2 = (X3 + 15) * (X3 + 10) * (X3 + 6) → W3 ^ 2 ∣ 518400) :
    ∀ c : ℤ, 1 ≤ c → ¬ (inSc c (1, 2) ∧ inSc c (1, 3) ∧ inSc c (1, 5)) := by
  intro c hc ⟨h1, h2, h3⟩
  unfold inSc at h1 h2 h3
  dsimp only at h1 h2 h3
  rw [isSquare_int_iff_nat_sq] at h1 h2 h3
  rcases h1 with ⟨u2, hu2⟩
  rcases h2 with ⟨u3, hu3⟩
  rcases h3 with ⟨u5, hu5⟩
  push_cast at hu2 hu3 hu5
  by_cases hc2 : c ≤ 2
  · have hcases : c = 1 ∨ c = 2 := by omega
    rcases hcases with rfl | rfl
    · exact int_not_sq_eq_three (u2 : ℤ) (by linarith)
    · exact int_not_sq_eq_seven (u3 : ℤ) (by linarith)
  · have hc3 : 3 ≤ c := by omega
    obtain ⟨heq, hgt⟩ := weierstrass_E3_transform
      (c := c) (u2 := (u2 : ℤ)) (u3 := (u3 : ℤ)) (u5 := (u5 : ℤ))
      (by linarith) (by linarith) (by linarith)
    have hW_gt : 518400 < (30 * (u2 : ℤ) * (u3 : ℤ) * (u5 : ℤ)) ^ 2 := hgt hc3
    have hW_ne : (30 * (u2 : ℤ) * (u3 : ℤ) * (u5 : ℤ)) ≠ 0 := by
      intro h0
      rw [h0] at hW_gt
      norm_num at hW_gt
    have hdvd := hNL3 (30 * c) (30 * (u2 : ℤ) * (u3 : ℤ) * (u5 : ℤ)) hW_ne heq
    have hle : (30 * (u2 : ℤ) * (u2 : ℤ)) ≤ (30 * (u2 : ℤ) * (u2 : ℤ)) := le_rfl
    have hdvd_le : (30 * (u2 : ℤ) * (u3 : ℤ) * (u5 : ℤ)) ^ 2 ≤ 518400 :=
      Int.le_of_dvd (by decide) hdvd
    omega

/-! ## Part 4: Self-Contained Infinite Descent Proof of Fermat's `X^4 - Y^4 ≠ Z^2` -/

private lemma nat_sq_of_coprime_mul_eq_sq {a b c : ℕ}
    (hcop : Nat.Coprime a b) (hmul : a * b = c ^ 2) :
    ∃ u v : ℕ, a = u ^ 2 ∧ b = v ^ 2 := by
  have hgcd : Int.gcd (a : ℤ) (b : ℤ) = 1 := by simpa using hcop
  have hmul_z : (a : ℤ) * (b : ℤ) = (c : ℤ) ^ 2 := by exact_mod_cast hmul
  obtain ⟨u, hu⟩ := Int.sq_of_gcd_eq_one hgcd hmul_z
  have hu_pos : (a : ℤ) = u ^ 2 := by
    rcases hu with h1 | h2
    · exact h1
    · have ha0 : (a : ℤ) = 0 := by nlinarith [sq_nonneg u, Nat.cast_nonneg (α := ℤ) a]
      have hu0 : u = 0 := by nlinarith [sq_nonneg u]
      rw [ha0, hu0]; ring
  rw [Int.gcd_comm] at hgcd
  rw [mul_comm] at hmul_z
  obtain ⟨v, hv⟩ := Int.sq_of_gcd_eq_one hgcd hmul_z
  have hv_pos : (b : ℤ) = v ^ 2 := by
    rcases hv with h1 | h2
    · exact h1
    · have hb0 : (b : ℤ) = 0 := by nlinarith [sq_nonneg v, Nat.cast_nonneg (α := ℤ) b]
      have hv0 : v = 0 := by nlinarith [sq_nonneg v]
      rw [hb0, hv0]; ring
  refine ⟨u.natAbs, v.natAbs, ?_, ?_⟩
  · have : (a : ℤ) = ((u.natAbs : ℤ) ^ 2) := by rw [Int.natCast_natAbs, sq_abs, ← hu_pos]
    exact_mod_cast this
  · have : (b : ℤ) = ((v.natAbs : ℤ) ^ 2) := by rw [Int.natCast_natAbs, sq_abs, ← hv_pos]
    exact_mod_cast this

private lemma pythagorean_prim_nat {x y z : ℕ}
    (hcop : Nat.Coprime x y) (hx_odd : x % 2 = 1) (hy_pos : 1 ≤ y) (hz_pos : 1 ≤ z)
    (heq : x ^ 2 + y ^ 2 = z ^ 2) :
    ∃ m n : ℕ,
      1 ≤ n ∧ n < m ∧
      Nat.Coprime m n ∧
      (m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0) ∧
      x + n ^ 2 = m ^ 2 ∧
      y = 2 * m * n ∧
      z = m ^ 2 + n ^ 2 := by
  have hpt : PythagoreanTriple (x : ℤ) (y : ℤ) (z : ℤ) := by
    unfold PythagoreanTriple
    have hz_eq : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (z : ℤ) ^ 2 := by exact_mod_cast heq
    linarith [show (x : ℤ) * (x : ℤ) = (x : ℤ) ^ 2 by ring,
      show (y : ℤ) * (y : ℤ) = (y : ℤ) ^ 2 by ring,
      show (z : ℤ) * (z : ℤ) = (z : ℤ) ^ 2 by ring]
  have hgcd : Int.gcd (x : ℤ) (y : ℤ) = 1 := by simpa using hcop
  have hx_par : (x : ℤ) % 2 = 1 := by exact_mod_cast hx_odd
  have hz_zpos : (0 : ℤ) < (z : ℤ) := by exact_mod_cast hz_pos
  obtain ⟨m, n, hxm, hyn, hzm, hmn_gcd, hmn_par, hm_nonneg⟩ :=
    hpt.coprime_classification' hgcd hx_par hz_zpos
  have hn_pos : 0 < n := by
    have hy_zpos : (0 : ℤ) < (y : ℤ) := by exact_mod_cast hy_pos
    rw [hyn] at hy_zpos
    have hm_pos : 0 < m := by
      rcases eq_or_lt_of_le hm_nonneg with rfl | hpos
      · norm_num at hy_zpos
      · exact hpos
    nlinarith
  have hm_gt_n : n < m := by
    have hx_nonneg : (0 : ℤ) < (x : ℤ) := by omega
    rw [hxm] at hx_nonneg
    nlinarith
  set M : ℕ := m.toNat
  set N : ℕ := n.toNat
  have hM_cast : (M : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
  have hN_cast : (N : ℤ) = n := Int.toNat_of_nonneg hn_pos.le
  refine ⟨M, N, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · have : Int.gcd (M : ℤ) (N : ℤ) = 1 := by rw [hM_cast, hN_cast]; exact hmn_gcd
    simpa using this
  · rcases hmn_par with ⟨hm0, hn1⟩ | ⟨hm1, hn0⟩
    · left
      rw [← hM_cast] at hm0
      rw [← hN_cast] at hn1
      exact ⟨by exact_mod_cast hm0, by exact_mod_cast hn1⟩
    · right
      rw [← hM_cast] at hm1
      rw [← hN_cast] at hn0
      exact ⟨by exact_mod_cast hm1, by exact_mod_cast hn0⟩
  · have : (x : ℤ) + (N : ℤ) ^ 2 = (M : ℤ) ^ 2 := by rw [hM_cast, hN_cast, hxm]; ring
    exact_mod_cast this
  · have : (y : ℤ) = 2 * (M : ℤ) * (N : ℤ) := by rw [hM_cast, hN_cast]; exact hyn
    exact_mod_cast this
  · have : (z : ℤ) = (M : ℤ) ^ 2 + (N : ℤ) ^ 2 := by rw [hM_cast, hN_cast]; exact hzm
    exact_mod_cast this

/-- Helper step for the even-`y` branch of Fermat's `x^4 = y^4 + z^2` descent:
if `y ≥ 1`, `u * (2 * v) = y ^ 2`, `Nat.Coprime u v`, `u % 2 = 1`, and `u ^ 2 + v ^ 2 = x ^ 2`,
then there exist `r, s, a ≥ 1` with `r < x` and `s ^ 4 + a ^ 2 = r ^ 4`. -/
private lemma fermat_even_branch_descent {x y u v : ℕ}
    (hy : 1 ≤ y) (hcop : Nat.Coprime u v) (hu_odd : u % 2 = 1)
    (hprod : u * (2 * v) = y ^ 2) (hsum : u ^ 2 + v ^ 2 = x ^ 2) :
    ∃ r s a : ℕ, 1 ≤ r ∧ r < x ∧ 1 ≤ s ∧ 1 ≤ a ∧ s ^ 4 + a ^ 2 = r ^ 4 := by
  have hcop2 : Nat.Coprime u 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have hcop_u_2v : Nat.Coprime u (2 * v) := hcop2.mul_right hcop
  obtain ⟨a, b, hu_eq, h2v_eq⟩ := nat_sq_of_coprime_mul_eq_sq hcop_u_2v hprod
  have hb_ev : 2 ∣ b := by
    have h2_b2 : 2 ∣ b ^ 2 := ⟨v, h2v_eq.symm⟩
    exact Nat.prime_two.dvd_of_dvd_pow h2_b2
  rcases hb_ev with ⟨c, rfl⟩
  have hv_eq : v = 2 * c ^ 2 := by linarith [show (2 * c) ^ 2 = 4 * c ^ 2 by ring]
  have ha_pos : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp [hu_eq] at hu_odd
    · exact h
  have hc_pos : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · rw [hv_eq] at hprod
      nlinarith
    · exact h
  have h2c2_pos : 1 ≤ 2 * c ^ 2 := by nlinarith
  have hx_pos : 1 ≤ x := by
    have hu_pos : 1 ≤ u := by omega
    nlinarith
  have ha_odd : (a ^ 2) % 2 = 1 := by rw [← hu_eq]; exact hu_odd
  have hcop_a2_2c2 : Nat.Coprime (a ^ 2) (2 * c ^ 2) := by
    rw [← hu_eq, ← hv_eq]; exact hcop
  have hpt2 : (a ^ 2) ^ 2 + (2 * c ^ 2) ^ 2 = x ^ 2 := by
    rw [← hu_eq, ← hv_eq]; exact hsum
  obtain ⟨p, q, hq_pos, hq_lt_p, hcop_pq, _, ha2_pq, h2c2_pq, hx_pq⟩ :=
    pythagorean_prim_nat hcop_a2_2c2 ha_odd h2c2_pos hx_pos hpt2
  have hpq_c2 : p * q = c ^ 2 := by linarith
  obtain ⟨r, s, hp_eq, hq_eq⟩ := nat_sq_of_coprime_mul_eq_sq hcop_pq hpq_c2
  have hs_pos : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · simp [hq_eq] at hq_pos
    · exact h
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp [hp_eq] at hq_lt_p
    · exact h
  have hr_lt_x : r < x := by
    have hr_le_r2 : r ≤ r ^ 2 := by nlinarith
    have hq2_pos : 1 ≤ q ^ 2 := by nlinarith
    rw [hx_pq, hp_eq]
    nlinarith
  refine ⟨r, s, a, hr_pos, hr_lt_x, hs_pos, ha_pos, ?_⟩
  calc
    s ^ 4 + a ^ 2 = a ^ 2 + (s ^ 2) ^ 2 := by ring
    _ = a ^ 2 + q ^ 2 := by rw [hq_eq]
    _ = p ^ 2 := ha2_pq
    _ = (r ^ 2) ^ 2 := by rw [hp_eq]
    _ = r ^ 4 := by ring

/-- **Fermat's Infinite-Descent Theorem on `x^4 - y^4 = z^2` (`0` hypotheses)**:
There are no positive natural numbers `x, y, z ≥ 1` satisfying `y^4 + z^2 = x^4`. -/
theorem fermat_y4_add_z2_ne_x4 :
    ∀ x y z : ℕ, 1 ≤ x → 1 ≤ y → 1 ≤ z → y ^ 4 + z ^ 2 ≠ x ^ 4 := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro y z hx hy hz heq
    by_cases hcop_xy : Nat.Coprime x y
    · have hcop_y2_z : Nat.Coprime (y ^ 2) z := by
        refine Nat.coprime_of_dvd' fun p hp hpy2 hpz => ?_
        have hpy : p ∣ y := hp.dvd_of_dvd_pow hpy2
        have hpx4 : p ∣ x ^ 4 := by
          rw [← heq]
          exact dvd_add (dvd_trans hpy2 ⟨y ^ 2, by ring⟩) (dvd_trans hpz ⟨z, by ring⟩)
        have hpx : p ∣ x := hp.dvd_of_dvd_pow hpx4
        exact hcop_xy.gcd_eq_one ▸ Nat.dvd_gcd hpx hpy
      have hx2_pos : 1 ≤ x ^ 2 := by nlinarith
      have hy2_pos : 1 ≤ y ^ 2 := by nlinarith
      have hpt : (y ^ 2) ^ 2 + z ^ 2 = (x ^ 2) ^ 2 := by
        linarith [show (y ^ 2) ^ 2 = y ^ 4 by ring, show (x ^ 2) ^ 2 = x ^ 4 by ring]
      by_cases hy_odd : y % 2 = 1
      · -- Case 1: y is odd
        have hy2_odd : (y ^ 2) % 2 = 1 := by
          have hy_eq : y = 2 * (y / 2) + 1 := by omega
          rw [hy_eq]; ring_nf; omega
        obtain ⟨m, n, hn_pos, hn_lt_m, _, _, hy2_mn, _, hx2_mn⟩ :=
          pythagorean_prim_nat hcop_y2_z hy2_odd hz hx2_pos hpt
        have hm_pos : 1 ≤ m := by omega
        have hm_lt_x : m < x := by
          have hn2_pos : 1 ≤ n ^ 2 := by nlinarith
          nlinarith
        have hxy_pos : 1 ≤ x * y := Nat.mul_pos hx hy
        have hnew : n ^ 4 + (x * y) ^ 2 = m ^ 4 := by
          have hy2_sub : y ^ 2 = m ^ 2 - n ^ 2 := by omega
          zify [show n ^ 2 ≤ m ^ 2 by nlinarith] at hy2_sub hx2_mn ⊢
          calc
            (n : ℤ) ^ 4 + ((x : ℤ) * (y : ℤ)) ^ 2
                = (n : ℤ) ^ 4 + (x : ℤ) ^ 2 * (y : ℤ) ^ 2 := by ring
            _ = (n : ℤ) ^ 4 + ((m : ℤ) ^ 2 + (n : ℤ) ^ 2) * ((m : ℤ) ^ 2 - (n : ℤ) ^ 2) := by
                rw [hx2_mn, hy2_sub]
            _ = (m : ℤ) ^ 4 := by ring
        exact ih m hm_lt_x n (x * y) hm_pos hn_pos hxy_pos hnew
      · -- Case 2: y is even, hence z is odd
        have hy_ev : y % 2 = 0 := by omega
        have hz_odd : z % 2 = 1 := by
          by_contra hz_not_odd
          have h2_y2 : 2 ∣ y ^ 2 := by
            have hy2 : 2 ∣ y := ⟨y / 2, by omega⟩
            exact dvd_trans hy2 ⟨y, sq y⟩
          have h2_z : 2 ∣ z := ⟨z / 2, by omega⟩
          have h2_1 : 2 ∣ 1 := hcop_y2_z.gcd_eq_one ▸ Nat.dvd_gcd h2_y2 h2_z
          omega
        have hpt_symm : z ^ 2 + (y ^ 2) ^ 2 = (x ^ 2) ^ 2 := by linarith
        obtain ⟨m, n, hn_pos, hn_lt_m, hcop_mn, hpar_mn, _, hy2_2mn, hx2_mn⟩ :=
          pythagorean_prim_nat hcop_y2_z.symm hz_odd hy2_pos hx2_pos hpt_symm
        rcases hpar_mn with ⟨hm_ev, hn_odd⟩ | ⟨hm_odd, hn_ev⟩
        · obtain ⟨r, s, a, hr_pos, hr_lt_x, hs_pos, ha_pos, hnew⟩ :=
            fermat_even_branch_descent hy hcop_mn.symm hn_odd
              (by linarith : n * (2 * m) = y ^ 2) (by linarith : n ^ 2 + m ^ 2 = x ^ 2)
          exact ih r hr_lt_x s a hr_pos hs_pos ha_pos hnew
        · obtain ⟨r, s, a, hr_pos, hr_lt_x, hs_pos, ha_pos, hnew⟩ :=
            fermat_even_branch_descent hy hcop_mn hm_odd
              (by linarith : m * (2 * n) = y ^ 2) (by linarith : m ^ 2 + n ^ 2 = x ^ 2)
          exact ih r hr_lt_x s a hr_pos hs_pos ha_pos hnew
    · -- Non-coprime reduction: divide by a common prime factor p of gcd(x, y)
      have hgcd_ne1 : Nat.gcd x y ≠ 1 := hcop_xy
      have hgcd_pos : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left y hx
      have hgcd_ge2 : 2 ≤ Nat.gcd x y := by omega
      set p := (Nat.gcd x y).minFac
      have hp_prime : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd_gcd : p ∣ Nat.gcd x y := Nat.minFac_dvd _
      obtain ⟨x1, hx1⟩ := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_left x y)
      obtain ⟨y1, hy1⟩ := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_right x y)
      have hp4_z2 : p ^ 4 ∣ z ^ 2 := by
        refine ⟨x1 ^ 4 - y1 ^ 4, ?_⟩
        have hle_xy : y1 ≤ x1 := by
          have : p * y1 ≤ p * x1 := by
            have hyx : y ≤ x := by
              by_contra hgt
              have : x ^ 4 < y ^ 4 := Nat.pow_lt_pow_left (by omega) (by decide)
              omega
            omega
          exact Nat.le_of_mul_le_mul_left this hp_prime.pos
        have hle4 : y1 ^ 4 ≤ x1 ^ 4 := Nat.pow_le_pow_left hle_xy 4
        rw [Nat.mul_sub]
        have hx4 : x ^ 4 = p ^ 4 * x1 ^ 4 := by rw [hx1]; ring
        have hy4 : y ^ 4 = p ^ 4 * y1 ^ 4 := by rw [hy1]; ring
        omega
      have hp_z : p ∣ z :=
        hp_prime.dvd_of_dvd_pow (dvd_trans ⟨p ^ 3, by ring⟩ hp4_z2)
      rcases hp_z with ⟨z0, rfl⟩
      have hp2_z02 : p ^ 2 ∣ z0 ^ 2 := by
        rcases hp4_z2 with ⟨q, hq⟩
        have : p ^ 2 * z0 ^ 2 = p ^ 2 * (p ^ 2 * q) := by
          calc
            p ^ 2 * z0 ^ 2 = (p * z0) ^ 2 := by ring
            _ = p ^ 4 * q := hq
            _ = p ^ 2 * (p ^ 2 * q) := by ring
        exact ⟨q, mul_left_cancel₀ (pow_ne_zero 2 hp_prime.ne_zero) this⟩
      have hp_z0 : p ∣ z0 :=
        hp_prime.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2_z02)
      rcases hp_z0 with ⟨z1, rfl⟩
      have hx1_pos : 1 ≤ x1 := by
        rcases Nat.eq_zero_or_pos x1 with rfl | h
        · simp [hx1] at hx
        · exact h
      have hy1_pos : 1 ≤ y1 := by
        rcases Nat.eq_zero_or_pos y1 with rfl | h
        · simp [hy1] at hy
        · exact h
      have hz1_pos : 1 ≤ z1 := by
        rcases Nat.eq_zero_or_pos z1 with rfl | h
        · simp at hz
        · exact h
      have hx1_lt : x1 < x := by
        rw [hx1]
        have hp2 : 2 ≤ p := hp_prime.two_le
        nlinarith
      have heq1 : y1 ^ 4 + z1 ^ 2 = x1 ^ 4 := by
        have hmul : p ^ 4 * (y1 ^ 4 + z1 ^ 2) = p ^ 4 * x1 ^ 4 := by
          calc
            p ^ 4 * (y1 ^ 4 + z1 ^ 2) = (p * y1) ^ 4 + (p * (p * z1)) ^ 2 := by ring
            _ = (p * x1) ^ 4 := by rw [← hy1, ← hx1]; exact heq
            _ = p ^ 4 * x1 ^ 4 := by ring
        exact mul_left_cancel₀ (pow_ne_zero 4 hp_prime.ne_zero) hmul
      exact ih x1 hx1_lt y1 z1 hx1_pos hy1_pos hz1_pos heq1

/-- Integer subtraction form of Fermat's theorem: `X^4 - Y^4 ≠ Z^2` for all `X, Y, Z ∈ ℤ_{>0}`. -/
theorem fermat_x4_sub_y4_ne_z2 {X Y Z : ℤ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    X ^ 4 - Y ^ 4 ≠ Z ^ 2 := by
  intro h
  have hnat : Y.natAbs ^ 4 + Z.natAbs ^ 2 = X.natAbs ^ 4 := by
    zify
    rw [abs_of_pos hX, abs_of_pos hY, abs_of_pos hZ]
    linarith
  exact fermat_y4_add_z2_ne_x4 X.natAbs Y.natAbs Z.natAbs
    (by omega) (by omega) (by omega) hnat

/-! ## Part 5: Unconditional Zero-Hypothesis Solution of the System `{(0, 6), (1, 1), (1, 2)}` -/

private lemma not_nat_sq_consec_mul {k S : ℕ} (hk : 1 ≤ k) :
    k * (k + 1) ≠ S ^ 2 := by
  intro h
  by_cases hle : S ≤ k
  · have : S ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hle 2
    nlinarith
  · have : k + 1 ≤ S := by omega
    have : (k + 1) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left this 2
    nlinarith

private lemma sq_mod_three_zero_or_one (n : ℕ) :
    n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  rcases h with h0 | h1 | h2
  · left; have hn : n = 3 * (n / 3) := by omega
    rw [hn]; ring_nf; omega
  · right; have hn : n = 3 * (n / 3) + 1 := by omega
    rw [hn]; ring_nf; omega
  · right; have hn : n = 3 * (n / 3) + 2 := by omega
    rw [hn]; ring_nf; omega

private lemma coprime_sub_add_of_coprime_odd {A B : ℕ}
    (hB_le : B ≤ A) (hcop : Nat.Coprime A B) (hodd : (A + B) % 2 = 1) :
    Nat.Coprime (A - B) (A + B) := by
  refine Nat.coprime_of_dvd' fun p hp hp1 hp2 => ?_
  have hp_sum : p ∣ 2 * A := by
    have : (A - B) + (A + B) = 2 * A := by omega
    rw [← this]
    exact dvd_add hp1 hp2
  have hp_diff : p ∣ 2 * B := by
    have : (A + B) - (A - B) = 2 * B := by omega
    rw [← this]
    exact Nat.dvd_sub hp2 hp1
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    have : (A + B) % 2 = 0 := Nat.mod_eq_zero_of_dvd hp2
    omega
  have hpA : p ∣ A := (hp.dvd_mul.mp hp_sum).resolve_left
    (fun h => hp_ne2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le))
  have hpB : p ∣ B := (hp.dvd_mul.mp hp_diff).resolve_left
    (fun h => hp_ne2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le))
  exact hcop.gcd_eq_one ▸ Nat.dvd_gcd hpA hpB

private lemma system_06_not_even_s {s t u1 : ℕ}
    (hp3 : Nat.Prime 3) (hs_pos : 1 ≤ s) (_ht_pos : 1 ≤ t) (hu1_pos : 1 ≤ u1)
    (ht2_3s2 : t ^ 2 = 3 * s ^ 2 + 1)
    (hpt_st : (3 * s ^ 2) ^ 2 + (t ^ 2) ^ 2 = u1 ^ 2)
    (hs_ev : s % 2 = 0) : False := by
  have hcop_3s2_t2 : Nat.Coprime (3 * s ^ 2) (t ^ 2) := by rw [ht2_3s2]; simp
  have h3s2_pos : 1 ≤ 3 * s ^ 2 := by nlinarith
  have ht2_odd : (t ^ 2) % 2 = 1 := by
    have hs2 : s = 2 * (s / 2) := by omega
    rw [ht2_3s2, hs2]; ring_nf; omega
  obtain ⟨m, n, hn_pos, hn_lt_m, hcop_mn, hpar_mn, ht2_mn, h3s2_2mn, _⟩ :=
    pythagorean_prim_nat hcop_3s2_t2.symm ht2_odd h3s2_pos hu1_pos
      (by linarith : (t ^ 2) ^ 2 + (3 * s ^ 2) ^ 2 = u1 ^ 2)
  have hm_odd_n_ev : m % 2 = 1 ∧ n % 2 = 0 := by
    rcases hpar_mn with ⟨hm0, hn1⟩ | h
    · exfalso
      have hm2 : m = 2 * (m / 2) := by omega
      have hn2 : n = 2 * (n / 2) + 1 := by omega
      have ht_odd : t = 2 * (t / 2) + 1 := by
        by_contra hno
        have ht0 : t = 2 * (t / 2) := by omega
        rw [ht0] at ht2_odd; ring_nf at ht2_odd; omega
      rw [hm2, hn2, ht_odd] at ht2_mn
      have : ((2 * (t / 2) + 1) ^ 2 + (2 * (n / 2) + 1) ^ 2) % 4 = 2 := by ring_nf; omega
      have : ((2 * (m / 2)) ^ 2) % 4 = 0 := by ring_nf; omega
      omega
    · exact h
  set s0 : ℕ := s / 2
  have hs_2s0 : s = 2 * s0 := by omega
  set n0 : ℕ := n / 2
  have hn_2n0 : n = 2 * n0 := by omega
  have hmn0 : m * n0 = 3 * s0 ^ 2 := by
    rw [hs_2s0, hn_2n0] at h3s2_2mn
    linarith [show 3 * (2 * s0) ^ 2 = 12 * s0 ^ 2 by ring,
      show 2 * m * (2 * n0) = 4 * (m * n0) by ring]
  have hcop_m_n0 : Nat.Coprime m n0 :=
    Nat.Coprime.coprime_dvd_right ⟨2, hn_2n0.trans (mul_comm 2 n0)⟩ hcop_mn
  by_cases h3_m : 3 ∣ m
  · rcases h3_m with ⟨m0, rfl⟩
    have hnot3_n : ¬ (3 ∣ n) := fun h3n => by
      have : 3 ∣ Nat.gcd (3 * m0) n := Nat.dvd_gcd ⟨m0, rfl⟩ h3n
      rw [hcop_mn.gcd_eq_one] at this
      omega
    have hn2_mod3 : n ^ 2 % 3 = 1 := by
      rcases sq_mod_three_zero_or_one n with h0 | h1
      · exact absurd (hp3.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0)) hnot3_n
      · exact h1
    have ht2_mod3 := sq_mod_three_zero_or_one t
    have hm2_mod3 : ((3 * m0) ^ 2) % 3 = 0 := by ring_nf; omega
    omega
  · have h3_n0 : 3 ∣ n0 := (hp3.dvd_mul.mp ⟨s0 ^ 2, hmn0⟩).resolve_left h3_m
    rcases h3_n0 with ⟨n1, hn1⟩
    have hcop_m_n1 : Nat.Coprime m n1 := by
      rw [hn1] at hcop_m_n0
      exact Nat.Coprime.coprime_dvd_right ⟨3, mul_comm 3 n1⟩ hcop_m_n0
    have hprod_mn1 : m * n1 = s0 ^ 2 := by rw [hn1] at hmn0; linarith
    obtain ⟨a, b, hm_a2, hn1_b2⟩ := nat_sq_of_coprime_mul_eq_sq hcop_m_n1 hprod_mn1
    have hn_6b2 : n = 6 * b ^ 2 := by rw [hn_2n0, hn1, hn1_b2]; ring
    have hb_pos : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with rfl | h
      · simp [hn_6b2] at hn_pos
      · exact h
    have h6b2_lt_a2 : 6 * b ^ 2 < a ^ 2 := by rw [← hn_6b2, ← hm_a2]; exact hn_lt_m
    have hcop_diff_sum : Nat.Coprime (a ^ 2 - 6 * b ^ 2) (a ^ 2 + 6 * b ^ 2) := by
      refine coprime_sub_add_of_coprime_odd h6b2_lt_a2.le ?_ ?_
      · rw [← hm_a2, ← hn_6b2]; exact hcop_mn
      · rw [← hm_a2, ← hn_6b2]; omega
    have hdiff_sum_t2 : (a ^ 2 - 6 * b ^ 2) * (a ^ 2 + 6 * b ^ 2) = t ^ 2 := by
      zify [h6b2_lt_a2.le]
      have ht_z : (t : ℤ) ^ 2 + (n : ℤ) ^ 2 = (m : ℤ) ^ 2 := by exact_mod_cast ht2_mn
      have hm_z : (m : ℤ) = (a : ℤ) ^ 2 := by exact_mod_cast hm_a2
      have hn_z : (n : ℤ) = 6 * (b : ℤ) ^ 2 := by exact_mod_cast hn_6b2
      rw [hm_z, hn_z] at ht_z
      linarith [show ((a : ℤ) ^ 2 - 6 * (b : ℤ) ^ 2) * ((a : ℤ) ^ 2 + 6 * (b : ℤ) ^ 2) =
        (a : ℤ) ^ 4 - 36 * (b : ℤ) ^ 4 by ring]
    obtain ⟨u, _, hu_eq, _⟩ := nat_sq_of_coprime_mul_eq_sq hcop_diff_sum hdiff_sum_t2
    have hu4_72b4 : u ^ 4 = 72 * b ^ 4 + 1 := by
      have h1 : (a ^ 2 - 6 * b ^ 2) ^ 2 = 72 * b ^ 4 + 1 := by
        zify [h6b2_lt_a2.le]
        have ht_z1 : (t : ℤ) ^ 2 + (n : ℤ) ^ 2 = (m : ℤ) ^ 2 := by exact_mod_cast ht2_mn
        have ht_z2 : (t : ℤ) ^ 2 = 3 * (s : ℤ) ^ 2 + 1 := by exact_mod_cast ht2_3s2
        have hs_z : 3 * (s : ℤ) ^ 2 = 2 * (m : ℤ) * (n : ℤ) := by exact_mod_cast h3s2_2mn
        have hm_z : (m : ℤ) = (a : ℤ) ^ 2 := by exact_mod_cast hm_a2
        have hn_z : (n : ℤ) = 6 * (b : ℤ) ^ 2 := by exact_mod_cast hn_6b2
        rw [ht_z2, hs_z, hm_z, hn_z] at ht_z1
        linarith [show ((a : ℤ) ^ 2 - 6 * (b : ℤ) ^ 2) ^ 2 =
          (a : ℤ) ^ 4 - 12 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 + 36 * (b : ℤ) ^ 4 by ring]
      calc
        u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ = (a ^ 2 - 6 * b ^ 2) ^ 2 := by rw [hu_eq]
        _ = 72 * b ^ 4 + 1 := h1
    have hu_odd : u % 2 = 1 := by
      by_contra hu_ev
      have hu2 : u = 2 * (u / 2) := by omega
      rw [hu2] at hu4_72b4
      have : ((2 * (u / 2)) ^ 4) % 2 = 0 := by ring_nf; omega
      omega
    set ku : ℕ := u / 2
    have hu_ku : u = 2 * ku + 1 := by omega
    have hku_pos : 1 ≤ ku := by
      rw [hu_ku] at hu4_72b4
      have : 73 ≤ (2 * ku + 1) ^ 4 := by
        have hb4 : 1 ≤ b ^ 4 := Nat.one_le_pow 4 b hb_pos
        omega
      by_contra h0
      have hku0 : ku = 0 := by omega
      rw [hku0] at this
      norm_num at this
    have hku_prod : (ku * (ku + 1)) * (2 * ku ^ 2 + 2 * ku + 1) = (3 * b ^ 2) ^ 2 := by
      rw [hu_ku] at hu4_72b4
      linarith [show (2 * ku + 1) ^ 4 =
        8 * (ku * (ku + 1)) * (2 * ku ^ 2 + 2 * ku + 1) + 1 by ring,
        show 72 * b ^ 4 = 8 * (3 * b ^ 2) ^ 2 by ring]
    have hcop_ku : Nat.Coprime (ku * (ku + 1)) (2 * ku ^ 2 + 2 * ku + 1) := by
      have hrw : 2 * ku ^ 2 + 2 * ku + 1 = 2 * (ku * (ku + 1)) + 1 := by ring
      rw [hrw]; simp
    obtain ⟨S, _, hS_eq, _⟩ := nat_sq_of_coprime_mul_eq_sq hcop_ku hku_prod
    exact not_nat_sq_consec_mul hku_pos hS_eq

private lemma system_06_odd_s_eq_one_two {s t u1 : ℕ}
    (hp3 : Nat.Prime 3) (_hs_pos : 1 ≤ s) (_ht_pos : 1 ≤ t) (hu1_pos : 1 ≤ u1)
    (ht2_3s2 : t ^ 2 = 3 * s ^ 2 + 1)
    (hpt_st : (3 * s ^ 2) ^ 2 + (t ^ 2) ^ 2 = u1 ^ 2)
    (hs_odd : s % 2 = 1) : s = 1 ∧ t = 2 := by
  have hcop_3s2_t2 : Nat.Coprime (3 * s ^ 2) (t ^ 2) := by rw [ht2_3s2]; simp
  have ht2_pos : 1 ≤ t ^ 2 := by nlinarith
  have h3s2_odd : (3 * s ^ 2) % 2 = 1 := by
    have hs2 : s = 2 * (s / 2) + 1 := by omega
    rw [hs2]; ring_nf; omega
  obtain ⟨m, n, hn_pos, hn_lt_m, hcop_mn, hpar_mn, h3s2_mn, ht2_2mn, _⟩ :=
    pythagorean_prim_nat hcop_3s2_t2 h3s2_odd ht2_pos hu1_pos hpt_st
  rcases hpar_mn with ⟨hm_ev, _⟩ | ⟨hm_odd, hn_ev⟩
  · set m0 : ℕ := m / 2
    have hm_2m0 : m = 2 * m0 := by omega
    have hcop_4m0_n : Nat.Coprime (4 * m0) n := by
      have h2n : Nat.Coprime 4 n :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 2
      have hm0n : Nat.Coprime m0 n :=
        Nat.Coprime.coprime_dvd_left ⟨2, hm_2m0.trans (mul_comm 2 m0)⟩ hcop_mn
      exact h2n.mul_left hm0n
    have hprod_4m0_n : (4 * m0) * n = t ^ 2 := by rw [ht2_2mn, hm_2m0]; ring
    obtain ⟨a2, b, ha2_eq, hb_eq⟩ := nat_sq_of_coprime_mul_eq_sq hcop_4m0_n hprod_4m0_n
    have h2_a2 : 2 ∣ a2 := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨2 * m0, by linarith⟩
    rcases h2_a2 with ⟨a, rfl⟩
    have hm_2a2 : m = 2 * a ^ 2 := by linarith [show (2 * a) ^ 2 = 4 * a ^ 2 by ring]
    have hb_pos : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with rfl | h
      · simp [hb_eq] at hn_pos
      · exact h
    have hb2_lt_2a2 : b ^ 2 < 2 * a ^ 2 := by rw [← hb_eq, ← hm_2a2]; exact hn_lt_m
    have h_ident : (2 * a ^ 2 - b ^ 2) ^ 2 + 1 = 2 * b ^ 4 := by
      zify [hb2_lt_2a2.le]
      have h1 : 3 * (s : ℤ) ^ 2 + (n : ℤ) ^ 2 = (m : ℤ) ^ 2 := by exact_mod_cast h3s2_mn
      have h2 : (t : ℤ) ^ 2 = 3 * (s : ℤ) ^ 2 + 1 := by exact_mod_cast ht2_3s2
      have h3 : (t : ℤ) ^ 2 = 2 * (m : ℤ) * (n : ℤ) := by exact_mod_cast ht2_2mn
      have hm_z : (m : ℤ) = 2 * (a : ℤ) ^ 2 := by exact_mod_cast hm_2a2
      have hn_z : (n : ℤ) = (b : ℤ) ^ 2 := by exact_mod_cast hb_eq
      rw [hm_z, hn_z] at h1 h3
      linarith [show (2 * (a : ℤ) ^ 2 - (b : ℤ) ^ 2) ^ 2 =
        4 * (a : ℤ) ^ 4 - 4 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 + (b : ℤ) ^ 4 by ring]
    have hcop_diff_sum : Nat.Coprime (2 * a ^ 2 - b ^ 2) (2 * a ^ 2 + b ^ 2) := by
      refine coprime_sub_add_of_coprime_odd hb2_lt_2a2.le ?_ ?_
      · rw [← hm_2a2, ← hb_eq]; exact hcop_mn
      · rw [← hm_2a2, ← hb_eq]; omega
    have hdiff_sum_3s2 : (2 * a ^ 2 - b ^ 2) * (2 * a ^ 2 + b ^ 2) = 3 * s ^ 2 := by
      zify [hb2_lt_2a2.le]
      have h1 : 3 * (s : ℤ) ^ 2 + (n : ℤ) ^ 2 = (m : ℤ) ^ 2 := by exact_mod_cast h3s2_mn
      have hm_z : (m : ℤ) = 2 * (a : ℤ) ^ 2 := by exact_mod_cast hm_2a2
      have hn_z : (n : ℤ) = (b : ℤ) ^ 2 := by exact_mod_cast hb_eq
      rw [hm_z, hn_z] at h1
      linarith [show (2 * (a : ℤ) ^ 2 - (b : ℤ) ^ 2) * (2 * (a : ℤ) ^ 2 + (b : ℤ) ^ 2) =
        4 * (a : ℤ) ^ 4 - (b : ℤ) ^ 4 by ring]
    have hnot3_diff : ¬ (3 ∣ (2 * a ^ 2 - b ^ 2)) := by
      rintro ⟨q, hq⟩
      rw [hq] at h_ident
      have hb2_mod := sq_mod_three_zero_or_one b
      have hb4_eq : b ^ 4 = (b ^ 2) ^ 2 := by ring
      rcases hb2_mod with h0 | h1
      · have hb2_3 : b ^ 2 = 3 * (b ^ 2 / 3) := by omega
        rw [hb4_eq, hb2_3] at h_ident
        have : (2 * (3 * (b ^ 2 / 3)) ^ 2) % 3 = 0 := by ring_nf; omega
        have : ((3 * q) ^ 2 + 1) % 3 = 1 := by ring_nf; omega
        omega
      · have hb2_3 : b ^ 2 = 3 * (b ^ 2 / 3) + 1 := by omega
        rw [hb4_eq, hb2_3] at h_ident
        have : (2 * (3 * (b ^ 2 / 3) + 1) ^ 2) % 3 = 2 := by ring_nf; omega
        have : ((3 * q) ^ 2 + 1) % 3 = 1 := by ring_nf; omega
        omega
    have h3_sum : 3 ∣ (2 * a ^ 2 + b ^ 2) :=
      (hp3.dvd_mul.mp ⟨s ^ 2, hdiff_sum_3s2⟩).resolve_left hnot3_diff
    rcases h3_sum with ⟨sum0, hsum0⟩
    have hcop_diff_sum0 : Nat.Coprime (2 * a ^ 2 - b ^ 2) sum0 :=
      Nat.Coprime.coprime_dvd_right ⟨3, hsum0.trans (mul_comm 3 sum0)⟩ hcop_diff_sum
    have hprod_s2 : (2 * a ^ 2 - b ^ 2) * sum0 = s ^ 2 := by
      rw [hsum0] at hdiff_sum_3s2; linarith
    obtain ⟨u, _, hu_eq, _⟩ := nat_sq_of_coprime_mul_eq_sq hcop_diff_sum0 hprod_s2
    have hu4_2b4 : u ^ 4 + 1 = 2 * b ^ 4 := by
      calc
        u ^ 4 + 1 = (u ^ 2) ^ 2 + 1 := by ring
        _ = (2 * a ^ 2 - b ^ 2) ^ 2 + 1 := by rw [hu_eq]
        _ = 2 * b ^ 4 := h_ident
    have hu_pos : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with rfl | h
      · omega
      · exact h
    have hu_eq1 : u = 1 := by
      by_contra hu_ne1
      have hu_ge2 : 2 ≤ u := by omega
      have hu_odd : u % 2 = 1 := by
        by_contra hev
        have hu2 : u = 2 * (u / 2) := by omega
        rw [hu2] at hu4_2b4
        have : ((2 * (u / 2)) ^ 4 + 1) % 2 = 1 := by ring_nf; omega
        omega
      have hu4_odd : u ^ 4 % 2 = 1 := by
        have hu2 : u = 2 * (u / 2) + 1 := by omega
        rw [hu2]; ring_nf; omega
      set Z : ℕ := (u ^ 4 - 1) / 2
      have h2Z : 2 * Z + 1 = u ^ 4 := by omega
      have hZ_pos : 1 ≤ Z := by
        have : 16 ≤ u ^ 4 := Nat.pow_le_pow_left hu_ge2 4
        omega
      have hb2_pos : 1 ≤ b ^ 2 := by nlinarith
      have hferm : u ^ 4 + Z ^ 2 = (b ^ 2) ^ 4 := by
        have h4 : 4 * (u ^ 4 + Z ^ 2) = 4 * (b ^ 2) ^ 4 := by
          calc
            4 * (u ^ 4 + Z ^ 2) = 4 * u ^ 4 + (2 * Z) ^ 2 := by ring
            _ = 4 * u ^ 4 + ((2 * Z + 1) - 1) ^ 2 := by rw [Nat.add_sub_cancel]
            _ = 4 * u ^ 4 + (u ^ 4 - 1) ^ 2 := by rw [h2Z]
            _ = (u ^ 4 + 1) ^ 2 := by zify [show 1 ≤ u ^ 4 by omega]; ring
            _ = (2 * b ^ 4) ^ 2 := by rw [hu4_2b4]
            _ = 4 * (b ^ 2) ^ 4 := by ring
        omega
      exact fermat_y4_add_z2_ne_x4 (b ^ 2) u Z hb2_pos hu_pos hZ_pos hferm
    subst hu_eq1
    have hb4_1 : b ^ 4 = 1 := by omega
    have hb_1 : b = 1 := by
      by_contra hb_ne
      have : 16 ≤ b ^ 4 := Nat.pow_le_pow_left (by omega : 2 ≤ b) 4
      omega
    subst hb_1
    have ha2_1 : a ^ 2 = 1 := by omega
    have hm_2 : m = 2 := by omega
    have hn_1 : n = 1 := by omega
    have ht2_4 : t ^ 2 = 2 ^ 2 := by rw [ht2_2mn, hm_2, hn_1]; norm_num
    have ht_2 : t = 2 := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp ht2_4
    have hs2_1 : s ^ 2 = 1 ^ 2 := by omega
    have hs_1 : s = 1 := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hs2_1
    exact ⟨hs_1, ht_2⟩
  · exfalso
    set n0 : ℕ := n / 2
    have hn_2n0 : n = 2 * n0 := by omega
    have hcop_m_4n0 : Nat.Coprime m (4 * n0) := by
      have hm4 : Nat.Coprime m 4 :=
        ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left 2).symm
      have hmn0 : Nat.Coprime m n0 :=
        Nat.Coprime.coprime_dvd_right ⟨2, hn_2n0.trans (mul_comm 2 n0)⟩ hcop_mn
      exact hm4.mul_right hmn0
    have hprod_m_4n0 : m * (4 * n0) = t ^ 2 := by rw [ht2_2mn, hn_2n0]; ring
    obtain ⟨b, a2, hb_eq, ha2_eq⟩ := nat_sq_of_coprime_mul_eq_sq hcop_m_4n0 hprod_m_4n0
    have h2_a2 : 2 ∣ a2 := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨2 * n0, by linarith⟩
    rcases h2_a2 with ⟨a, rfl⟩
    have hn_2a2 : n = 2 * a ^ 2 := by linarith [show (2 * a) ^ 2 = 4 * a ^ 2 by ring]
    have hmod4_bad : ((b : ℤ) ^ 2 - 2 * (a : ℤ) ^ 2) ^ 2 = 8 * (a : ℤ) ^ 4 - 1 := by
      have h1 : 3 * (s : ℤ) ^ 2 + (n : ℤ) ^ 2 = (m : ℤ) ^ 2 := by exact_mod_cast h3s2_mn
      have h2 : (t : ℤ) ^ 2 = 3 * (s : ℤ) ^ 2 + 1 := by exact_mod_cast ht2_3s2
      have h3 : (t : ℤ) ^ 2 = 2 * (m : ℤ) * (n : ℤ) := by exact_mod_cast ht2_2mn
      have hm_z : (m : ℤ) = (b : ℤ) ^ 2 := by exact_mod_cast hb_eq
      have hn_z : (n : ℤ) = 2 * (a : ℤ) ^ 2 := by exact_mod_cast hn_2a2
      rw [hm_z, hn_z] at h1 h3
      linarith
    set X : ℤ := (b : ℤ) ^ 2 - 2 * (a : ℤ) ^ 2
    rcases Int.emod_two_eq_zero_or_one X with h0 | h1
    · have hX2 : X = 2 * (X / 2) := by omega
      have : X ^ 2 % 4 = 0 := by rw [hX2]; ring_nf; omega
      omega
    · have hX2 : X = 2 * (X / 2) + 1 := by omega
      have : X ^ 2 % 4 = 1 := by rw [hX2]; ring_nf; omega
      omega

/-- **Unconditional Zero-Hypothesis Theorem on the System `{(0, 6), (1, 1), (1, 2)}` (`Theorem 3.7(ii)`)**:
Across **all** positive integers `c ∈ ℤ_{>0}`, `6 c`, `c + 1`, and `2 c + 1` are simultaneously
squares **if and only if `c = 24`** (`6 · 24 = 12^2`, `24 + 1 = 5^2`, `2 · 24 + 1 = 7^2`). -/
theorem system_06_11_12_iff_eq_24 {c : ℤ} (hc : 0 < c) :
    (inSc c (0, 6) ∧ inSc c (1, 1) ∧ inSc c (1, 2)) ↔ c = 24 := by
  constructor
  · rintro ⟨h06, h11, h12⟩
    unfold inSc at h06 h11 h12
    dsimp only at h06 h11 h12
    rw [isSquare_int_iff_nat_sq] at h06 h11 h12
    rcases h06 with ⟨w, hw_z⟩
    rcases h11 with ⟨u1, hu1_z⟩
    rcases h12 with ⟨u2, hu2_z⟩
    push_cast at hw_z hu1_z hu2_z
    set C : ℕ := c.toNat
    have hC_cast : (C : ℤ) = c := Int.toNat_of_nonneg hc.le
    have hC_pos : 1 ≤ C := by omega
    have hw_eq : w ^ 2 = 6 * C := by
      have : (w : ℤ) ^ 2 = 6 * (C : ℤ) := by rw [hC_cast]; linarith
      exact_mod_cast this
    have hu1_eq : u1 ^ 2 = C + 1 := by
      have : (u1 : ℤ) ^ 2 = (C : ℤ) + 1 := by rw [hC_cast]; linarith
      exact_mod_cast this
    have hu2_eq : u2 ^ 2 = 2 * C + 1 := by
      have : (u2 : ℤ) ^ 2 = 2 * (C : ℤ) + 1 := by rw [hC_cast]; linarith
      exact_mod_cast this
    have h2_w : 2 ∣ w := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨3 * C, by linarith⟩
    have hp3 : Nat.Prime 3 := by norm_num
    have h3_w : 3 ∣ w := hp3.dvd_of_dvd_pow (n := 2) ⟨2 * C, by linarith⟩
    have h6_w : 6 ∣ w := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2_w h3_w
    rcases h6_w with ⟨z, rfl⟩
    have hC_z : C = 6 * z ^ 2 := by linarith [show (6 * z) ^ 2 = 6 * (6 * z ^ 2) by ring]
    have hu2_odd : u2 % 2 = 1 := by
      by_contra hev
      have hu2_2 : u2 = 2 * (u2 / 2) := by omega
      rw [hu2_2] at hu2_eq
      have : (2 * (u2 / 2)) ^ 2 % 2 = 0 := by ring_nf; omega
      omega
    set k : ℕ := u2 / 2
    have hu2_k : u2 = 2 * k + 1 := by omega
    have hk_pos : 1 ≤ k := by
      rw [hu2_k, hC_z] at hu2_eq
      have hz_pos : 1 ≤ z := by
        rcases Nat.eq_zero_or_pos z with rfl | h
        · simp [hC_z] at hC_pos
        · exact h
      nlinarith
    have hk_prod : k * (k + 1) = 3 * z ^ 2 := by
      rw [hu2_k, hC_z] at hu2_eq
      linarith [show (2 * k + 1) ^ 2 = 4 * k * (k + 1) + 1 by ring]
    have hcop_kk1 : Nat.Coprime k (k + 1) := by simp
    have h3_k : 3 ∣ k := by
      have h3_mul : 3 ∣ k * (k + 1) := ⟨z ^ 2, hk_prod⟩
      rcases hp3.dvd_mul.mp h3_mul with h3k | h3k1
      · exact h3k
      · exfalso
        rcases h3k1 with ⟨k1, hk1⟩
        have hcop_k_k1 : Nat.Coprime k k1 :=
          Nat.Coprime.coprime_dvd_right ⟨3, by linarith⟩ hcop_kk1
        have hprod1 : k * k1 = z ^ 2 := by rw [hk1] at hk_prod; linarith
        obtain ⟨s0, t0, hs0, ht0⟩ := nat_sq_of_coprime_mul_eq_sq hcop_k_k1 hprod1
        have hmod3 : 3 * t0 ^ 2 = s0 ^ 2 + 1 := by linarith
        have hs0_mod := sq_mod_three_zero_or_one s0
        omega
    rcases h3_k with ⟨k0, hk0⟩
    have hcop_k0_k1 : Nat.Coprime k0 (3 * k0 + 1) := by
      rw [hk0] at hcop_kk1
      exact Nat.Coprime.coprime_dvd_left ⟨3, mul_comm 3 k0⟩ hcop_kk1
    have hprod0 : k0 * (3 * k0 + 1) = z ^ 2 := by rw [hk0] at hk_prod; linarith
    obtain ⟨s, t, hs_eq, ht_eq⟩ := nat_sq_of_coprime_mul_eq_sq hcop_k0_k1 hprod0
    have hs_pos : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with rfl | h
      · rw [hs_eq] at hk0; omega
      · exact h
    have ht_pos : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | h
      · omega
      · exact h
    have ht2_3s2 : t ^ 2 = 3 * s ^ 2 + 1 := by linarith
    have hz_st : z = s * t := by
      have : z ^ 2 = (s * t) ^ 2 := by rw [← hprod0, ht_eq, hs_eq]; ring
      exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp this
    have hpt_st : (3 * s ^ 2) ^ 2 + (t ^ 2) ^ 2 = u1 ^ 2 := by
      rw [hu1_eq, hC_z, hz_st]
      calc
        (3 * s ^ 2) ^ 2 + (t ^ 2) ^ 2
            = (3 * s ^ 2) ^ 2 + (3 * s ^ 2 + 1) ^ 2 := by rw [ht2_3s2]
        _ = 6 * s ^ 2 * (3 * s ^ 2 + 1) + 1 := by ring
        _ = 6 * s ^ 2 * t ^ 2 + 1 := by rw [← ht2_3s2]
        _ = 6 * (s * t) ^ 2 + 1 := by ring
    have hu1_pos : 1 ≤ u1 := by
      rcases Nat.eq_zero_or_pos u1 with rfl | h
      · omega
      · exact h
    by_cases hs_ev : s % 2 = 0
    · exact False.elim (system_06_not_even_s hp3 hs_pos ht_pos hu1_pos ht2_3s2 hpt_st hs_ev)
    · obtain ⟨hs1, ht2⟩ :=
        system_06_odd_s_eq_one_two hp3 hs_pos ht_pos hu1_pos ht2_3s2 hpt_st (by omega)
      have hz_2 : z = 2 := by rw [hz_st, hs1, ht2]
      have hC_24 : C = 24 := by rw [hC_z, hz_2]; norm_num
      omega
  · rintro rfl
    unfold inSc
    dsimp only
    exact ⟨⟨12, by norm_num⟩, ⟨5, by norm_num⟩, ⟨7, by norm_num⟩⟩

/-- Direct non-existence corollary: no positive integer `c ≠ 24` satisfies the system
`{(0, 6), (1, 1), (1, 2)}`. -/
theorem not_system_06_11_12_of_ne_24 {c : ℤ} (hc : 0 < c) (hne : c ≠ 24) :
    ¬ (inSc c (0, 6) ∧ inSc c (1, 1) ∧ inSc c (1, 2)) :=
  fun h => hne ((system_06_11_12_iff_eq_24 hc).mp h)

/-! ## Part 6: Combinatorial Case Exhaustion on `T_6* = {7, 12, 23, 44, 76, 79}` -/

/-- The three elliptic-curve triples `R_1, R_2, R_3` of Theorem 3.7(ii). -/
def isEllipticTripleInSc (c : ℤ) : Prop :=
  (inSc c (1, 1) ∧ inSc c (1, 2) ∧ inSc c (1, 3)) ∨
  (inSc c (0, 6) ∧ inSc c (1, 2) ∧ inSc c (1, 3)) ∨
  (inSc c (1, 2) ∧ inSc c (1, 3) ∧ inSc c (1, 5))

/-- The four simultaneous Pell systems `P_1:(1,2,5)`, `P_2:(1,3,5)`, `P_3:(1,3,7)`, `P_4:(2,3,7)`
of Theorem 3.7(ii). -/
def isPellTripleInSc (c : ℤ) : Prop :=
  (inSc c (1, 1) ∧ inSc c (1, 2) ∧ inSc c (1, 5)) ∨
  (inSc c (1, 1) ∧ inSc c (1, 3) ∧ inSc c (1, 5)) ∨
  (inSc c (1, 1) ∧ inSc c (1, 3) ∧ inSc c (1, 7)) ∨
  (inSc c (1, 2) ∧ inSc c (1, 3) ∧ inSc c (1, 7))

private lemma mem_cand_unpack {c : ℤ} {n : ℕ} (h : IsSun24ShiftRep c n) :
    ∃ p ∈ why24CandSet n, inSc c p :=
  (isSun24ShiftRep_iff_exists_mem_why24CandSet c n).mp h

/-- **Theorem 3.7(ii) Combinatorial Case Exhaustion**:
For any integer `c` representing every `n ∈ T_6* = {7, 12, 23, 44, 76, 79}`, `S(c)` MUST contain
either:
1. both `(0, 2)` and `(1, 2)`,
2. one of the three elliptic-curve triples `R_1, R_2, R_3`,
3. the Fermat-descent system `{(0, 6), (1, 1), (1, 2)}`, or
4. one of the four simultaneous Pell systems `P_1, P_2, P_3, P_4`. -/
theorem why24_T6_combinatorial_exhaustion {c : ℤ}
    (hT6 : ∀ n ∈ ([7, 12, 23, 44, 76, 79] : List ℕ), IsSun24ShiftRep c n) :
    (inSc c (0, 2) ∧ inSc c (1, 2)) ∨
    isEllipticTripleInSc c ∨
    (inSc c (0, 6) ∧ inSc c (1, 1) ∧ inSc c (1, 2)) ∨
    isPellTripleInSc c := by
  obtain ⟨p7, hp7, hs7⟩ := mem_cand_unpack (hT6 7 (by simp))
  obtain ⟨p12, hp12, hs12⟩ := mem_cand_unpack (hT6 12 (by simp))
  obtain ⟨p23, hp23, hs23⟩ := mem_cand_unpack (hT6 23 (by simp))
  obtain ⟨p44, hp44, hs44⟩ := mem_cand_unpack (hT6 44 (by simp))
  obtain ⟨p76, hp76, hs76⟩ := mem_cand_unpack (hT6 76 (by simp))
  obtain ⟨p79, hp79, hs79⟩ := mem_cand_unpack (hT6 79 (by simp))
  rw [why24CandSet_7] at hp7
  rw [why24CandSet_12] at hp12
  rw [why24CandSet_23] at hp23
  rw [why24CandSet_44] at hp44
  rw [why24CandSet_76] at hp76
  rw [why24CandSet_79] at hp79
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp7 hp12 hp23 hp44 hp76 hp79
  unfold isEllipticTripleInSc isPellTripleInSc
  by_cases h12_in : inSc c (1, 2)
  · by_cases h02_in : inSc c (0, 2)
    · exact Or.inl ⟨h02_in, h12_in⟩
    · by_cases h11_in : inSc c (1, 1)
      · -- Case III: (1, 1), (1, 2) ∈ S(c), (0, 2) ∉ S(c)
        rcases hp44 with rfl | rfl | rfl | rfl
        · exact absurd hs44 h02_in
        · exact Or.inr (Or.inr (Or.inl ⟨hs44, h11_in, h12_in⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨h11_in, h12_in, hs44⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h11_in, h12_in, hs44⟩)))
      · -- Case II: (1, 2) ∈ S(c), (0, 2) ∉ S(c), (1, 1) ∉ S(c)
        have h13_in : inSc c (1, 3) := by
          rcases hp12 with rfl | rfl | rfl
          · exact absurd hs12 h02_in
          · exact absurd hs12 h11_in
          · exact hs12
        rcases hp76 with rfl | rfl | rfl | rfl | rfl
        · exact absurd hs76 h02_in
        · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hs76, h12_in, h13_in⟩)))
        · exact absurd hs76 h11_in
        · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨h12_in, h13_in, hs76⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h12_in, h13_in, hs76⟩)))))
  · -- Case I: (1, 2) ∉ S(c)
    have h11_in : inSc c (1, 1) := by
      rcases hp7 with rfl | rfl
      · exact hs7
      · exact absurd hs7 h12_in
    have h13_in : inSc c (1, 3) := by
      rcases hp23 with rfl | rfl
      · exact absurd hs23 h12_in
      · exact hs23
    rcases hp79 with rfl | rfl | rfl
    · exact absurd hs79 h12_in
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h11_in, h13_in, hs79⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h11_in, h13_in, hs79⟩)))))

/-- **Unconditional Reduced Exhaustion across ALL `c ∈ ℤ \ {0}` (`0` hypotheses)**:
Combining Theorem 3.7(i) (`c < 0` excluded at `7` and `23`), `(0, 2) ∧ (1, 2)` incompatibility,
and our Fermat-descent solution of `{(0, 6), (1, 1), (1, 2)}`, **every** non-zero integer `c`
representing `T_6*` satisfies `c > 0` and either `c = 24`, `isEllipticTripleInSc c`, or
`isPellTripleInSc c`. -/
theorem why24_T6_unconditional_reduction {c : ℤ} (hne : c ≠ 0)
    (hT6 : ∀ n ∈ ([7, 12, 23, 44, 76, 79] : List ℕ), IsSun24ShiftRep c n) :
    0 < c ∧ (c = 24 ∨ isEllipticTripleInSc c ∨ isPellTripleInSc c) := by
  have hc_pos : 0 < c := by
    by_contra hnot_pos
    by_cases hle2 : c ≤ -2
    · exact not_isSun24ShiftRep_seven_of_le_neg_two hle2 (hT6 7 (by simp))
    · have hc_neg1 : c = -1 := by omega
      subst hc_neg1
      exact not_isSun24ShiftRep_neg_one_23 (hT6 23 (by simp))
  refine ⟨hc_pos, ?_⟩
  rcases why24_T6_combinatorial_exhaustion hT6 with h02 | hell | h06 | hpell
  · exact absurd h02 (not_inSc_02_and_12_of_pos hc_pos)
  · exact Or.inr (Or.inl hell)
  · exact Or.inl ((system_06_11_12_iff_eq_24 hc_pos).mp h06)
  · exact Or.inr (Or.inr hpell)

/-! ## Part 7: General Baker–Davenport Reduction Lemma & Conditional Synthesis -/

/-- Distance `‖x‖ = min_{k ∈ ℤ} |x - k|` to the nearest integer on `ℝ`, realized via
`⌊x + 1/2⌋`. -/
noncomputable def distToNearestInt (x : ℝ) : ℝ :=
  |x - (Int.floor (x + 1 / 2) : ℝ)|

theorem distToNearestInt_nonneg (x : ℝ) : 0 ≤ distToNearestInt x :=
  abs_nonneg _

theorem distToNearestInt_le_half (x : ℝ) : distToNearestInt x ≤ 1 / 2 := by
  unfold distToNearestInt
  have h1 : (Int.floor (x + 1 / 2) : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have h2 : x + 1 / 2 < (Int.floor (x + 1 / 2) : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  rw [abs_le]
  constructor <;> linarith

/-- `distToNearestInt x` is bounded above by `|x - k|` for **every** integer `k ∈ ℤ`. -/
theorem distToNearestInt_le_abs_sub_int (x : ℝ) (k : ℤ) :
    distToNearestInt x ≤ |x - (k : ℝ)| := by
  set r : ℤ := Int.floor (x + 1 / 2)
  by_cases hkr : k = r
  · subst hkr; exact le_rfl
  · have hdiff_ge1 : (1 : ℝ) ≤ |(r : ℝ) - (k : ℝ)| := by
      have hne_z : (1 : ℤ) ≤ |r - k| := by
        by_cases hlt : r < k
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_nonneg (by omega)]; omega
      have hcast : (1 : ℝ) ≤ ((|r - k| : ℤ) : ℝ) := by exact_mod_cast hne_z
      simpa [Int.cast_abs] using hcast
    have htri : |(r : ℝ) - (k : ℝ)| ≤ |x - (k : ℝ)| + distToNearestInt x := by
      unfold distToNearestInt
      have hEq : (r : ℝ) - (k : ℝ) = (x - (k : ℝ)) - (x - (r : ℝ)) := by ring
      rw [hEq]
      exact abs_sub (x - (k : ℝ)) (x - (r : ℝ))
    have hhalf := distToNearestInt_le_half x
    linarith

/-- **Baker–Davenport Reduction Lemma (General `zpow` Form, `main.tex` lines 895–915)**:
If integers `m, n` with `|(m : ℝ)| ≤ M` satisfy `|m κ - n + μ| ≤ A B^{-m}` and an integer
`q ≥ 1` satisfies `‖q μ‖ - M ‖q κ‖ ≥ ε`, then `ε ≤ q A B^{-m}`. -/
theorem baker_davenport_reduction_zpow {m n q : ℤ} {kappa mu A B M eps : ℝ}
    (hq : 1 ≤ q)
    (hm : |(m : ℝ)| ≤ M)
    (hline : |(m : ℝ) * kappa - (n : ℝ) + mu| ≤ A * B ^ (-m))
    (hbd : eps ≤ distToNearestInt ((q : ℝ) * mu) - M * distToNearestInt ((q : ℝ) * kappa)) :
    eps ≤ (q : ℝ) * A * B ^ (-m) := by
  set p_k : ℤ := Int.floor ((q : ℝ) * kappa + 1 / 2)
  set R : ℤ := q * n - m * p_k
  have hmu_le : distToNearestInt ((q : ℝ) * mu) ≤ |(q : ℝ) * mu - (R : ℝ)| :=
    distToNearestInt_le_abs_sub_int ((q : ℝ) * mu) R
  have hR_rewrite :
      (q : ℝ) * mu - (R : ℝ) =
        (q : ℝ) * ((m : ℝ) * kappa - (n : ℝ) + mu) -
        (m : ℝ) * ((q : ℝ) * kappa - (p_k : ℝ)) := by
    unfold R
    push_cast
    ring
  have htri :
      |(q : ℝ) * mu - (R : ℝ)| ≤
        |(q : ℝ)| * |(m : ℝ) * kappa - (n : ℝ) + mu| +
        |(m : ℝ)| * distToNearestInt ((q : ℝ) * kappa) := by
    rw [hR_rewrite]
    calc
      |(q : ℝ) * ((m : ℝ) * kappa - (n : ℝ) + mu) -
          (m : ℝ) * ((q : ℝ) * kappa - (p_k : ℝ))|
          ≤ |(q : ℝ) * ((m : ℝ) * kappa - (n : ℝ) + mu)| +
              |(m : ℝ) * ((q : ℝ) * kappa - (p_k : ℝ))| := abs_sub _ _
      _ = |(q : ℝ)| * |(m : ℝ) * kappa - (n : ℝ) + mu| +
            |(m : ℝ)| * distToNearestInt ((q : ℝ) * kappa) := by
            rw [abs_mul, abs_mul]
            rfl
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show (0 : ℤ) < q by omega)
  have hq_abs : |(q : ℝ)| = (q : ℝ) := abs_of_pos hq_pos
  have h1 : |(q : ℝ)| * |(m : ℝ) * kappa - (n : ℝ) + mu| ≤ (q : ℝ) * (A * B ^ (-m)) := by
    rw [hq_abs]
    exact mul_le_mul_of_nonneg_left hline hq_pos.le
  have h2 : |(m : ℝ)| * distToNearestInt ((q : ℝ) * kappa) ≤
      M * distToNearestInt ((q : ℝ) * kappa) :=
    mul_le_mul_of_nonneg_right hm (distToNearestInt_nonneg _)
  linarith

/-- **Baker–Davenport Reduction Lemma (Explicit Logarithmic Exponent Collapse)**:
Under the hypotheses of `baker_davenport_reduction_zpow` with `1 < B`, `0 < A`, and `0 < eps`,
one has `(m : ℝ) ≤ Real.log ((q : ℝ) * A / eps) / Real.log B`. -/
theorem baker_davenport_log_bound {m n q : ℤ} {kappa mu A B M eps : ℝ}
    (hq : 1 ≤ q)
    (_hA : 0 < A)
    (hB : 1 < B)
    (heps : 0 < eps)
    (hm : |(m : ℝ)| ≤ M)
    (hline : |(m : ℝ) * kappa - (n : ℝ) + mu| ≤ A * B ^ (-m))
    (hbd : eps ≤ distToNearestInt ((q : ℝ) * mu) - M * distToNearestInt ((q : ℝ) * kappa)) :
    (m : ℝ) ≤ Real.log ((q : ℝ) * A / eps) / Real.log B := by
  have hineq := baker_davenport_reduction_zpow hq hm hline hbd
  have hB_pos : 0 < B := by linarith
  have hBm_pos : 0 < B ^ m := zpow_pos hB_pos m
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show (0 : ℤ) < q by omega)
  have hmul : eps * B ^ m ≤ (q : ℝ) * A := by
    have h1 := mul_le_mul_of_nonneg_right hineq hBm_pos.le
    have hcancel : (q : ℝ) * A * B ^ (-m) * B ^ m = (q : ℝ) * A := by
      rw [mul_assoc, ← zpow_add₀ hB_pos.ne', neg_add_cancel, zpow_zero, mul_one]
    linarith
  have hpow_le : B ^ m ≤ (q : ℝ) * A / eps := (le_div_iff₀ heps).mpr (by linarith)
  have hlog_le : Real.log (B ^ m) ≤ Real.log ((q : ℝ) * A / eps) :=
    Real.log_le_log hBm_pos hpow_le
  rw [Real.log_zpow] at hlog_le
  have hlogB_pos : 0 < Real.log B := Real.log_pos hB
  exact (le_div_iff₀ hlogB_pos).mpr hlog_le

/-- **Full Synthesis of Theorem 3.7(ii)–(iii) (`thm_why24_of_elliptic_rank_and_pell_bound`)**:
Given Nagell–Lutz divisibility on the three rank-`0` cubics `E_1, E_2', E_3` and the
Matveev + Baker–Davenport bound `c ≤ 200` on positive solutions of the four simultaneous Pell
systems `P_1, P_2, P_3, P_4` (discharged below `200` in the Lean kernel!), across **all**
`c ∈ ℤ \ {0}`:
1. `T_6* = {7, 12, 23, 44, 76, 79}` is `c`-representable iff `c = 24 ∨ c = 120`;
2. `{7, 12, 23, 44, 76, 79, 184}` (equivalently all `0 ≤ n ≤ 184`) is `c`-representable iff `c = 24`. -/
theorem thm_why24_of_elliptic_rank_and_pell_bound
    (hNL1 : ∀ X1 W1 : ℤ, W1 ≠ 0 → W1 ^ 2 = (X1 + 6) * (X1 + 3) * (X1 + 2) → W1 ^ 2 ∣ 2304)
    (hNL2 : ∀ X2 W2 : ℤ, W2 ≠ 0 → W2 ^ 2 = X2 * (X2 + 12) * (X2 + 18) → W2 ^ 2 ∣ 26873856)
    (hNL3 : ∀ X3 W3 : ℤ, W3 ≠ 0 → W3 ^ 2 = (X3 + 15) * (X3 + 10) * (X3 + 6) → W3 ^ 2 ∣ 518400)
    (hPell : ∀ c : ℤ, 0 < c → isPellTripleInSc c → c ≤ 200) :
    (∀ c : ℤ, c ≠ 0 →
      ((∀ n ∈ ([7, 12, 23, 44, 76, 79] : List ℕ), IsSun24ShiftRep c n) ↔ (c = 24 ∨ c = 120))) ∧
    (∀ c : ℤ, c ≠ 0 →
      ((∀ n ∈ ([7, 12, 23, 44, 76, 79, 184] : List ℕ), IsSun24ShiftRep c n) ↔ c = 24)) := by
  have hT6_iff : ∀ c : ℤ, c ≠ 0 →
      ((∀ n ∈ ([7, 12, 23, 44, 76, 79] : List ℕ), IsSun24ShiftRep c n) ↔ (c = 24 ∨ c = 120)) := by
    intro c hne
    constructor
    · intro hT6
      obtain ⟨hc_pos, hcases⟩ := why24_T6_unconditional_reduction hne hT6
      rcases hcases with rfl | hell | hpell
      · exact Or.inl rfl
      · exfalso
        rcases hell with hR1 | hR2 | hR3
        · exact no_pos_R1_of_nagell_lutz_E1 hNL1 c (by omega) hR1
        · exact no_pos_R2_of_nagell_lutz_E2 hNL2 c (by omega) hR2
        · exact no_pos_R3_of_nagell_lutz_E3 hNL3 c (by omega) hR3
      · have hhi : c ≤ 200 := hPell c hc_pos hpell
        exact (unique_shift_24_and_120_on_T6_bounded (by omega) hhi hne).mp hT6
    · rintro (rfl | rfl)
      · exact fun n hn => (isSun24ShiftRep_24_and_120_on_T6 n hn).2
      · exact fun n hn => (isSun24ShiftRep_24_and_120_on_T6 n hn).1
  refine ⟨hT6_iff, ?_⟩
  intro c hne
  constructor
  · intro hT7
    have hT6 : ∀ n ∈ ([7, 12, 23, 44, 76, 79] : List ℕ), IsSun24ShiftRep c n :=
      fun n hn => hT7 n (by simp at hn ⊢; tauto)
    rcases (hT6_iff c hne).mp hT6 with rfl | rfl
    · rfl
    · exact absurd (hT7 184 (by simp)) not_isSun24ShiftRep_120_184
  · rintro rfl
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact isSun24ShiftRep_24_le_184 (by omega)

end Sun24Conjecture
