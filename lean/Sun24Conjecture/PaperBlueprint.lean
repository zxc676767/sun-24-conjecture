module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.Order.Floor.Semiring
public import Sun24Conjecture.BasicAndScaling
public import Sun24Conjecture.LegendreThreeSquares
public import Sun24Conjecture.FiveSquaresAndTwin
public import Sun24Conjecture.Why24AndJacobian
public import Sun24Conjecture.LocalClassAndCertificates
public import Sun24Conjecture.TensorAndDispersion
public import Sun24Conjecture.ConjectureBridges

@[expose] public section

/-!
# Complete Paper Blueprint and Main-Theorem Deductions for Sun's 24-Conjecture

This module completes the formal deduction architecture of the paper on Z.-W. Sun's 24-conjecture,
connecting the algebraic, local, and computational modules to every main analytic, sieve-theoretic,
and conditional theorem in §1.2 and §§4–10 with zero unproved goals and zero custom foundational
assumptions:

1. **Exact 8-Case `2`-Adic Singular Factor `δ_2(n)`, Second-Moment Constant `847 / 1530`, Window
   Cauchy–Schwarz Ratios `567 / 605` & `765 / 847`, and Mod-16 / Mod-5 Congruence-Locking
   (`Theorem 1.4`, `Lemma 9.3(i)`, `Theorem 1.7(i)`, `Theorem 9.8`)**:
   * Closed-form rational definition `delta2Full`, `mod 32` periodicity, uniform lower bound `≥ 1/3`
     on `16 ∤ n`, exact 30-class sum `63 / 2 = 30 · (21 / 20)`, exact 32-period square sum
     `847 / 24 = 32 · (847 / 768)`, global `16^k`-scaled second-moment constant `847 / 1530`, and
     window Cauchy–Schwarz ratios `567 / 605` (`16 ∤ n`) and `765 / 847` (all `n`);
   * General `Finset` positive-density Cauchy–Schwarz lower bound `(∑ F)^2 / M_2 ≤ #{F > 0}`;
   * Unconditional mod-16 / mod-5 congruence-locking theorem for univariate squares `m^2`
     (`m ≡ 7 (mod 10)`, `a = 2 a_1`, `b = 2 a_1 + 24 t_1` with `a_1 ≡ 1 (mod 5)`, `t_1 ≡ 2 (mod 5)`),
     forcing `16 ∣ s(a, b)`, `(m^2 - s(a, b)) % 5 = 2`, `1 ≤ z ∧ 1 ≤ w`, and `IsSun24PosRep (m^2)`.

2. **General `16`-Free Part `strip16`, `Theorem 1.3(i)–(ii)` (`thm:verif`), and All-`n` `16^k`-Dyadic
   Exceptional-Set Transfer (`Theorem 1.7(ii)`, `Proposition 9.7(v)`, `Theorem 9.15`)**:
   * All-`n` recursive `strip16` and `val16` with unique factorization `n = 16^k · m` (`16 ∤ m`);
   * Complete transfer of finite primitive certificates up to any `B` (instantiated unconditionally
     at `5000` / `4000` and parametrically at `B = 2 × 10^{13}`) to ALL `n ∈ ℕ` with `strip16 n ≤ B`,
     plus the complete `4^k · {1, 3, 9}` classification of univariate-square exceptions;
   * General all-`n` `16^k`-scaling exceptional-set bound
     `#{1 ≤ n ≤ N : ¬ Good n} ≤ (C / (1 - 16^{-θ})) N^θ` from primitive bounds on `16 ∤ n`,
     instantiated for `IsSun24PosRep`, `IsSun24Rep`, and minimal 2-ray `IsTwoRayPosRep`.

3. **Kernel-Verified `Proposition 9.12(ii)` (`prop:2ray-local`(ii)) Across All `2,250` Classes Mod
   `2400` and `Theorem 9.15` (`thm:2ray-almostall`) Mollifier + Sign-Bootstrap Deduction**:
   * Constructive CRT pre-sieving selector `(c, t_0, e, ν_5)` kernel-checked across all `2,250`
     residue classes `n_0 < 2400` (`16 ∤ n_0`) and proved for all `n ∈ ℕ` (`16 ∤ n`) and `y ∈ ℕ`
     (for both `C_2^+ = {2, 5}` and `C_2 = {1, 2}`);
   * Finite Dirichlet-inverse mollifier + `L^2` Chebyshev + non-negativity sign-bootstrap theorem
     ruling out the negative branch `S(n) ≤ -1 / (2 B_log)` via `R(n) ≥ 0`.

4. **`Corollary 1.8(i)–(iv)` (`cor:primes`) & `Proposition 9.7(i)–(iv)` (`prop:sparse-targets`)**:
   * Prime, short-interval `[N, N + H]`, and progression `n ≡ a (mod q)` exceptional-set bounds;
   * Thin-shell small-square transfer (`x, y, z, w < √(2 H)`) instantiated at BHP (`21/80`),
     Wu (`101/464 < 1/4`), Iwaniec–Laborde (`9/40 < 1/4`), and two prime squares (`61/160`);
   * Piatetski-Shapiro strict monotonicity `⌊m_1^c⌋₊ < ⌊m_2^c⌋₊` (`c > 1`) and injection bound;
   * General Cauchy–Schwarz & off-diagonal collision bad-representation upper bounds and exact
     exponent certifications for `p_1^2 + p_2^k` (`2 ≤ k ≤ 9`), `p_1^3 + p_2^3` (`19/30 < 2/3`),
     `3`-prime powers (`σ > 18/25`, biquadrates `59/80 < 3/4`), `4`-prime powers (`σ_4 > 4/5`),
     and BDG Waring–Goldbach–Sun (`s ≥ ⌊(3 k^2 + k) / 10⌋ + 1 ↔ Δ_1(s, k) > 3 k / 5`).

5. **`Theorem 1.6(i)–(ii)` (`thm:P2`) & `Theorem 1.9(i)–(iii)` (`thm:cond`) Complete Bridges**:
   * Unconditional Chen-type `P_2` arithmetic structure (`m ∈ Σ_2` or `m = k p q` with `k ∈ Σ_2`
     and distinct `p < q` in `𝒫_3` of multiplicity `1`);
   * Richert weighted-sieve `Ω(u) ≤ 4` deduction, parity decomposition, and `α_4 > 1 / 7`;
   * Bad-sifted double-`𝒫_3` prime theorem, exact bilinear Type II uniqueness (`Prop. 10.9(i)`),
     exact Dirichlet hyperbola identity (`eq. (9)`), pure-ZFC divisor-character two-square theorem
     (`∑_{d ∣ u} χ_4(d) ≠ 0 → 2^e u ∈ Σ_2`), and complete bridges from `BT(C)`, `BT*(C*)`,
     `BT*_res`, `BT*_{res,2}`, `BII(c_II)`, `τ_χ`, and `WF(δ)` to `∀ n : ℕ, IsSun24Rep n`.
-/

namespace Sun24Conjecture

open BigOperators

/-! ## Computable Decidability Instances for Core Representation Predicates -/

/-- Computable `Decidable` instance for `IsSun24Rep` via `isSun24ShiftRep_twenty_four_iff`. -/
instance decidableIsSun24Rep (n : ℕ) : Decidable (IsSun24Rep n) :=
  decidable_of_iff (IsSun24ShiftRep 24 n) (isSun24ShiftRep_twenty_four_iff n)

/-- Fast exposed boolean checker for `IsSumTwoSquares m`. -/
def checkSumTwoSqBool (m : ℕ) : Bool :=
  (List.range (isqrt m + 1)).any fun z =>
    decide (z ^ 2 ≤ m ∧ (isqrt (m - z ^ 2)) ^ 2 = m - z ^ 2)

theorem checkSumTwoSqBool_eq_true_iff (m : ℕ) :
    checkSumTwoSqBool m = true ↔ IsSumTwoSquares m := by
  unfold checkSumTwoSqBool IsSumTwoSquares
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨z, _, hz_le, hw_sq⟩
    exact ⟨z, isqrt (m - z ^ 2), by omega⟩
  · rintro ⟨z, w, hsum⟩
    have hz_le : z ≤ isqrt m := le_isqrt_iff.mpr (by omega)
    have hrem : m - z ^ 2 = w ^ 2 := by omega
    exact ⟨z, Nat.lt_succ_of_le hz_le, by omega, by rw [hrem, isqrt_sq_eq]⟩

instance decidableIsSumTwoSquares (m : ℕ) : Decidable (IsSumTwoSquares m) :=
  decidable_of_iff (checkSumTwoSqBool m = true) (checkSumTwoSqBool_eq_true_iff m)

/-- Minimal strictly positive two-ray representation predicate (`Theorem 9.15`):
`n = c t^4 + z^2 + w^2` with `c ∈ {2, 5}` and `t, z, w ≥ 1`. -/
def IsTwoRayPosRep (n : ℕ) : Prop :=
  ∃ c ∈ ({2, 5} : Finset ℕ), ∃ t z w : ℕ,
    1 ≤ t ∧ 1 ≤ z ∧ 1 ≤ w ∧ c * t ^ 4 + z ^ 2 + w ^ 2 = n

/-- Minimal non-negative two-ray representation predicate (`Theorem 9.15`, `c ∈ {1, 2}`):
`n = c t^4 + z^2 + w^2` with `c ∈ {1, 2}` and `t, z, w ∈ ℕ`. -/
def IsTwoRayNonnegRep (n : ℕ) : Prop :=
  ∃ c ∈ ({1, 2} : Finset ℕ), ∃ t z w : ℕ, c * t ^ 4 + z ^ 2 + w ^ 2 = n

/-- Fast exposed boolean checker for `IsTwoRayPosRep n`. -/
def checkTwoRayPosBool (n : ℕ) : Bool :=
  ([2, 5] : List ℕ).any fun c =>
    (List.range (isqrt (isqrt n) + 1)).any fun t =>
      (decide (1 ≤ t ∧ c * t ^ 4 + 2 ≤ n)) &&
      (List.range (isqrt (n - c * t ^ 4) + 1)).any fun z =>
        decide (1 ≤ z ∧ c * t ^ 4 + z ^ 2 + 1 ≤ n ∧
          (isqrt (n - (c * t ^ 4 + z ^ 2))) ^ 2 = n - (c * t ^ 4 + z ^ 2))

theorem checkTwoRayPosBool_eq_true_iff (n : ℕ) :
    checkTwoRayPosBool n = true ↔ IsTwoRayPosRep n := by
  unfold checkTwoRayPosBool IsTwoRayPosRep
  simp only [List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc, t, _, ⟨ht1, _⟩, z, _, hz1, hrem_pos, hw_sq⟩
    set w := isqrt (n - (c * t ^ 4 + z ^ 2))
    have hw1 : 1 ≤ w := by
      by_contra hw0
      have hw_eq0 : w = 0 := by omega
      rw [hw_eq0] at hw_sq
      omega
    have hc_mem : c ∈ ({2, 5} : Finset ℕ) := by
      rcases hc with rfl | rfl <;> decide
    exact ⟨c, hc_mem, t, z, w, ht1, hz1, hw1, by omega⟩
  · rintro ⟨c, hc_mem, t, z, w, ht1, hz1, hw1, hsum⟩
    have hc : c = 2 ∨ c = 5 := by simpa using hc_mem
    have hc_ge1 : 1 ≤ c := by rcases hc with rfl | rfl <;> omega
    have ht4_le : t ^ 4 ≤ c * t ^ 4 := Nat.le_mul_of_pos_left _ hc_ge1
    have hz2 : 1 ≤ z ^ 2 := by nlinarith
    have hw2 : 1 ≤ w ^ 2 := by nlinarith
    have ht2_sq : (t ^ 2) ^ 2 = t ^ 4 := by ring
    have ht2_le : t ^ 2 ≤ isqrt n := le_isqrt_iff.mpr (by omega)
    have ht_le : t ≤ isqrt (isqrt n) := le_isqrt_iff.mpr ht2_le
    have hz_le : z ≤ isqrt (n - c * t ^ 4) := le_isqrt_iff.mpr (by omega)
    have hrem : n - (c * t ^ 4 + z ^ 2) = w ^ 2 := by omega
    refine ⟨c, hc, t, Nat.lt_succ_of_le ht_le, ⟨ht1, by omega⟩,
      z, Nat.lt_succ_of_le hz_le, hz1, by omega, ?_⟩
    rw [hrem, isqrt_sq_eq]

instance decidableIsTwoRayPosRep (n : ℕ) : Decidable (IsTwoRayPosRep n) :=
  decidable_of_iff (checkTwoRayPosBool n = true) (checkTwoRayPosBool_eq_true_iff n)

/-! ============================================================================================
## Section 1: Exact 8-Case `2`-Adic Singular Factor `δ_2(n)`, Second-Moment Constant `847 / 1530`,
Window Cauchy–Schwarz Ratios, and Mod-16 / Mod-5 Square-Density Congruence-Locking
============================================================================================ -/

/-- **§5 & Lemma 9.3(i) (`lem:sing-full`(i))**:
Exact 8-case closed-form rational `2`-adic singular factor `δ_2(n)` on `16 ∤ n` (set to `0` on
`16 ∣ n`), depending only on `n mod 32`. -/
def delta2Full (n : ℕ) : ℚ :=
  let r := n % 32
  if r % 16 = 0 then 0
  else if r % 4 = 3 then 1
  else if r % 16 = 1 ∨ r % 16 = 13 ∨ r = 12 then 5 / 6
  else if r % 16 = 5 ∨ r % 16 = 9 ∨ r % 8 = 6 then 7 / 6
  else if r % 8 = 2 then 3 / 2
  else if r % 16 = 4 then 5 / 4
  else if r = 28 then 2 / 3
  else if r = 8 then 1 / 2
  else 1 / 3

/-- `delta2Full n` depends only on `n % 32`. -/
theorem delta2Full_mod32 (n : ℕ) : delta2Full n = delta2Full (n % 32) := by
  unfold delta2Full
  simp

/-- Every `n` with `16 ∤ n` satisfies `1 / 3 ≤ delta2Full n ≤ 3 / 2` (`Lemma 2.4(iii)` / `§5`). -/
theorem delta2Full_bounds_of_not_dvd_sixteen {n : ℕ} (hn16 : ¬ 16 ∣ n) :
    (1 / 3 : ℚ) ≤ delta2Full n ∧ delta2Full n ≤ 3 / 2 := by
  unfold delta2Full
  dsimp only
  split_ifs <;> first | omega | norm_num

/-- There are exactly `30` residue classes `r mod 32` with `16 ∤ r`. -/
theorem card_mod32_not_dvd_sixteen :
    ((Finset.range 32).filter (fun r => ¬ 16 ∣ r)).card = 30 := by
  decide

/-- **§5 & Lemma 9.3(i) First-Moment `2`-Adic Sum**:
Over the `30` residue classes `r mod 32` with `16 ∤ r`, `∑ δ_2(r) = 63 / 2 = 30 · (21 / 20)`
(average `21 / 20` across `16 ∤ r`), and `(15 / 16) · (21 / 20) · (1 / (1 - 1 / 64)) = 1`. -/
theorem sum_delta2Full_mod32 :
    (∑ r ∈ (Finset.range 32).filter (fun r => ¬ 16 ∣ r), delta2Full r) = 30 * (21 / 20 : ℚ) ∧
    (1 / 30 : ℚ) * (∑ r ∈ (Finset.range 32).filter (fun r => ¬ 16 ∣ r), delta2Full r) = 21 / 20 ∧
    (15 / 16 : ℚ) * (21 / 20 : ℚ) * (1 / (1 - 1 / 64 : ℚ)) = 1 := by
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero, delta2Full]
  norm_num

/-- **Theorem 1.7(i) & Lemma 9.3(i) Second-Moment `2`-Adic Sum (`847 / 768`)**:
Over the `30` residue classes `r mod 32` with `16 ∤ r`,
`∑ δ_2(r)^2 = 847 / 24 = 32 · (847 / 768)`. -/
theorem sum_sq_delta2Full_mod32 :
    (∑ r ∈ (Finset.range 32).filter (fun r => ¬ 16 ∣ r), (delta2Full r) ^ 2) =
      32 * (847 / 768 : ℚ) := by
  simp only [Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero, delta2Full]
  norm_num

/-- **Theorem 1.7(i) Global `16^k`-Scaled Second-Moment Constant (`847 / 1530`)**:
Combining partial summation `(1 / 2) · (847 / 768) = 847 / 1536` with the all-`n` scaling series
`∑_{k ≥ 0} 256^{-k} = 1 / (1 - 1 / 256) = 256 / 255` yields `847 / 1530`. -/
theorem global_second_moment_constant_847_1530 :
    (1 / 2 : ℚ) *
      ((1 / 32 : ℚ) * (∑ r ∈ (Finset.range 32).filter (fun r => ¬ 16 ∣ r), (delta2Full r) ^ 2)) *
      (1 / (1 - 1 / 256 : ℚ)) = 847 / 1530 := by
  rw [sum_sq_delta2Full_mod32]
  norm_num

/-- **§6 Window Cauchy–Schwarz Limiting `2`-Adic Ratios (`567 / 605` and `765 / 847`)**:
Across `16 ∤ n` on short windows, `((1/30) ∑ δ_2)^2 / ((1/30) ∑ δ_2^2) = (21/20)^2 / (847/720)
= 567 / 605`; across all `n` on short windows, `1^2 / ((847/768) / (1 - 1/256)) = 765 / 847`. -/
theorem window_cauchy_schwarz_2adic_ratios :
    let mean1 := (1 / 30 : ℚ) *
      (∑ r ∈ (Finset.range 32).filter (fun r => ¬ 16 ∣ r), delta2Full r)
    let mean2 := (1 / 30 : ℚ) *
      (∑ r ∈ (Finset.range 32).filter (fun r => ¬ 16 ∣ r), (delta2Full r) ^ 2)
    mean1 ^ 2 / mean2 = 567 / 605 ∧
    (1 : ℚ) / ((847 / 768 : ℚ) * (1 / (1 - 1 / 256 : ℚ))) = 765 / 847 := by
  dsimp only
  rw [sum_delta2Full_mod32.1, sum_sq_delta2Full_mod32]
  norm_num

/-- Core `Finset` Cauchy–Schwarz sum-of-squares inequality `(∑_{x ∈ T} F(x))^2 ≤ (#T) ∑_{x ∈ T} F(x)^2`. -/
theorem finset_sq_sum_le_card_mul_sum_sq {α : Type*} (T : Finset α) (F : α → ℝ) :
    (∑ x ∈ T, F x) ^ 2 ≤ (T.card : ℝ) * ∑ x ∈ T, (F x) ^ 2 := by
  by_cases hT : T = ∅
  · subst hT
    simp
  · obtain ⟨x0, hx0⟩ := Finset.ne_empty_iff_nonempty.mp hT
    have hcard_pos : (0 : ℝ) < (T.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨x0, hx0⟩
    set c : ℝ := (T.card : ℝ)
    set s1 : ℝ := ∑ x ∈ T, F x
    set s2 : ℝ := ∑ x ∈ T, (F x) ^ 2
    have hnonneg : (0 : ℝ) ≤ ∑ x ∈ T, (c * F x - s1) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hexp : ∑ x ∈ T, (c * F x - s1) ^ 2 = c * (c * s2 - s1 ^ 2) := by
      have hterm : ∀ x : α, (c * F x - s1) ^ 2 =
          c ^ 2 * (F x) ^ 2 - 2 * c * s1 * F x + s1 ^ 2 := fun x => by ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      unfold c s1 s2
      ring
    rw [hexp] at hnonneg
    have hinner : 0 ≤ c * s2 - s1 ^ 2 := nonneg_of_mul_nonneg_right hnonneg hcard_pos
    linarith

/-- **Theorem 1.4 (`thm:density`) & Theorem 9.8 (`thm:sq-density`) Positive-Density Cauchy–Schwarz
Lower Bound**:
For any finite set `S : Finset α` and non-negative function `F : α → ℝ` (`∀ x ∈ S, 0 ≤ F x`)
with `0 < ∑ x ∈ S, F x` and `∑ x ∈ S, (F x)^2 ≤ M2`, one has `0 < M2` and
`((∑ x ∈ S, F x)^2) / M2 ≤ ((S.filter (fun x => 0 < F x)).card : ℝ)`. -/
theorem cauchy_schwarz_pos_support_lower_bound {α : Type*} [DecidableEq α]
    (S : Finset α) (F : α → ℝ) (M2 : ℝ)
    (hnonneg : ∀ x ∈ S, 0 ≤ F x)
    (hpos : 0 < ∑ x ∈ S, F x)
    (hM2 : ∑ x ∈ S, (F x) ^ 2 ≤ M2) :
    0 < M2 ∧ ((∑ x ∈ S, F x) ^ 2) / M2 ≤ ((S.filter (fun x => 0 < F x)).card : ℝ) := by
  set T := S.filter (fun x => 0 < F x)
  have hsum_eq : ∑ x ∈ S, F x = ∑ x ∈ T, F x := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun x => 0 < F x)]
    have hzero : ∑ x ∈ S.filter (fun x => ¬ 0 < F x), F x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_filter] at hx
      linarith [hnonneg x hx.1]
    linarith
  have hcs : (∑ x ∈ T, F x) ^ 2 ≤ (T.card : ℝ) * ∑ x ∈ T, (F x) ^ 2 :=
    finset_sq_sum_le_card_mul_sum_sq T F
  have hT_le_S : ∑ x ∈ T, (F x) ^ 2 ≤ ∑ x ∈ S, (F x) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) (fun _ _ _ => sq_nonneg _)
  have hT_card_nonneg : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
  have hle_M2 : (∑ x ∈ S, F x) ^ 2 ≤ (T.card : ℝ) * M2 := by
    rw [hsum_eq]
    calc
      (∑ x ∈ T, F x) ^ 2 ≤ (T.card : ℝ) * ∑ x ∈ T, (F x) ^ 2 := hcs
      _ ≤ (T.card : ℝ) * ∑ x ∈ S, (F x) ^ 2 :=
            mul_le_mul_of_nonneg_left hT_le_S hT_card_nonneg
      _ ≤ (T.card : ℝ) * M2 := mul_le_mul_of_nonneg_left hM2 hT_card_nonneg
  have hM2_pos : 0 < M2 := by
    have hsq_pos : 0 < (∑ x ∈ S, F x) ^ 2 := sq_pos_of_pos hpos
    have hprod_pos : 0 < (T.card : ℝ) * M2 := lt_of_lt_of_le hsq_pos hle_M2
    by_contra hnot
    have hM2_nonpos : M2 ≤ 0 := le_of_not_gt hnot
    have : (T.card : ℝ) * M2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hT_card_nonneg hM2_nonpos
    linarith
  exact ⟨hM2_pos, (div_le_iff₀ hM2_pos).mpr hle_M2⟩

/-- **Theorem 1.4 (`thm:density`) Window Positive-Density Deduction**:
Whenever `R_N : ℕ → ℝ` on `W_N = Finset.Ioc (N / 2) N` satisfies `0 ≤ R_N n ≤ R n` (so
`0 < R_N n → IsSun24Rep n`), `c1 * M * N ≤ ∑ n ∈ W_N, R_N n` (`0 < c1, M, N`), and
`∑ n ∈ W_N, (R_N n)^2 ≤ C2 * M^2 * N` (`0 < C2`), at least `(c1^2 / C2) * N` integers in
`[1, N]` satisfy `IsSun24Rep n`. -/
theorem thm_1_4_positive_density_deduction {N : ℕ} {R_N : ℕ → ℝ} {M c1 C2 : ℝ}
    (hN : 1 ≤ N) (hM : 0 < M) (hc1 : 0 < c1) (hC2 : 0 < C2)
    (hnonneg : ∀ n ∈ Finset.Ioc (N / 2) N, 0 ≤ R_N n)
    (hrep : ∀ n ∈ Finset.Ioc (N / 2) N, 0 < R_N n → IsSun24Rep n)
    (hS1 : c1 * M * (N : ℝ) ≤ ∑ n ∈ Finset.Ioc (N / 2) N, R_N n)
    (hS2 : ∑ n ∈ Finset.Ioc (N / 2) N, (R_N n) ^ 2 ≤ C2 * M ^ 2 * (N : ℝ)) :
    (c1 ^ 2 / C2) * (N : ℝ) ≤ (((Finset.Icc 1 N).filter IsSun24Rep).card : ℝ) := by
  set W := Finset.Ioc (N / 2) N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hS1_pos : 0 < ∑ n ∈ W, R_N n := lt_of_lt_of_le (by positivity) hS1
  obtain ⟨hM2_pos, hcs⟩ :=
    cauchy_schwarz_pos_support_lower_bound W R_N (C2 * M ^ 2 * (N : ℝ)) hnonneg hS1_pos hS2
  have hsub : W.filter (fun n => 0 < R_N n) ⊆ (Finset.Icc 1 N).filter IsSun24Rep := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hn.1.2⟩, hrep n (Finset.mem_Ioc.mpr hn.1) hn.2⟩
  have hcard_le : ((W.filter (fun n => 0 < R_N n)).card : ℝ) ≤
      (((Finset.Icc 1 N).filter IsSun24Rep).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hsq_ge : (c1 * M * (N : ℝ)) ^ 2 ≤ (∑ n ∈ W, R_N n) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hS1 2
  have hdiv_ge : (c1 ^ 2 / C2) * (N : ℝ) ≤ ((∑ n ∈ W, R_N n) ^ 2) / (C2 * M ^ 2 * (N : ℝ)) := by
    have heq : (c1 ^ 2 / C2) * (N : ℝ) = (c1 * M * (N : ℝ)) ^ 2 / (C2 * M ^ 2 * (N : ℝ)) := by
      field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right hsq_ge hM2_pos.le
  exact le_trans hdiv_ge (le_trans hcs hcard_le)

private lemma nat_sq_mod_five_ne_two (u : ℕ) : u ^ 2 % 5 ≠ 2 := by
  have h : u % 5 = 0 ∨ u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4 := by omega
  have hdiv : u = 5 * (u / 5) + u % 5 := (Nat.div_add_mod u 5).symm
  rcases h with hr | hr | hr | hr | hr <;>
    (have hu : u = 5 * (u / 5) + (u % 5) := hdiv; rw [hr] at hu; rw [hu]; ring_nf; omega)

/-- **Theorem 9.8 (`thm:sq-density`) Mod-16 / Mod-5 Congruence-Locking Theorem**:
For `1 ≤ a_1`, `1 ≤ t_1`, `a_1 % 5 = 1`, `t_1 % 5 = 2`, and `m % 10 = 7`, putting `a = 2 a_1`
and `b = 2 a_1 + 24 t_1` yields:
1. `PosAdmissible a b`,
2. `sShift a b = 16 * (a_1^4 + t_1^2 * (a_1 + 6 * t_1)^2)` (in particular `16 ∣ sShift a b`),
3. `sShift a b % 5 = 2`,
4. `(m^2 - sShift a b) % 5 = 2` whenever `sShift a b ≤ m^2`, and
5. **Every** `z, w ∈ ℕ` with `z^2 + w^2 = m^2 - sShift a b` (`sShift a b ≤ m^2`) satisfies
   `1 ≤ z ∧ 1 ≤ w` and hence `IsSun24PosRep (m^2)`. -/
theorem thm_9_8_congruence_locking {a1 t1 m : ℕ}
    (ha1 : 1 ≤ a1) (ht1 : 1 ≤ t1)
    (ha1_mod5 : a1 % 5 = 1) (ht1_mod5 : t1 % 5 = 2) (hm_mod10 : m % 10 = 7) :
    let a := 2 * a1
    let b := 2 * a1 + 24 * t1
    PosAdmissible a b ∧
    sShift a b = 16 * (a1 ^ 4 + t1 ^ 2 * (a1 + 6 * t1) ^ 2) ∧
    16 ∣ sShift a b ∧
    sShift a b % 5 = 2 ∧
    (sShift a b ≤ m ^ 2 →
      (m ^ 2 - sShift a b) % 5 = 2 ∧
      ∀ z w : ℕ, z ^ 2 + w ^ 2 = m ^ 2 - sShift a b →
        (1 ≤ z ∧ 1 ≤ w) ∧ IsSun24PosRep (m ^ 2)) := by
  dsimp only
  set a := 2 * a1
  set b := 2 * a1 + 24 * t1
  have hdiff : b ^ 2 - a ^ 2 = 24 * (4 * t1 * (a1 + 6 * t1)) := by
    have h1 : b ^ 2 = a ^ 2 + 24 * (4 * t1 * (a1 + 6 * t1)) := by
      unfold a b; ring
    omega
  have hadm : PosAdmissible a b := ⟨by omega, by omega, ⟨4 * t1 * (a1 + 6 * t1), hdiff⟩⟩
  have hs_eq : sShift a b = 16 * (a1 ^ 4 + t1 ^ 2 * (a1 + 6 * t1) ^ 2) := by
    unfold sShift
    rw [hdiff, Nat.mul_div_right _ (by decide : 0 < 24)]
    unfold a
    ring
  have h16 : 16 ∣ sShift a b := ⟨a1 ^ 4 + t1 ^ 2 * (a1 + 6 * t1) ^ 2, hs_eq⟩
  have hs_mod5 : sShift a b % 5 = 2 := by
    rw [hs_eq]
    have ha1_eq : a1 = 5 * (a1 / 5) + 1 := by
      have := Nat.div_add_mod a1 5; omega
    have ht1_eq : t1 = 5 * (t1 / 5) + 2 := by
      have := Nat.div_add_mod t1 5; omega
    rw [ha1_eq, ht1_eq]
    ring_nf
    omega
  refine ⟨hadm, hs_eq, h16, hs_mod5, ?_⟩
  intro hs_le
  have hm2_mod5 : m ^ 2 % 5 = 4 := by
    have hm_mod5 : m % 5 = 2 := by omega
    have hm_eq : m = 5 * (m / 5) + 2 := by
      have := Nat.div_add_mod m 5; omega
    rw [hm_eq]; ring_nf; omega
  have hrem_mod5 : (m ^ 2 - sShift a b) % 5 = 2 := by
    have hadd : (m ^ 2 - sShift a b) + sShift a b = m ^ 2 := Nat.sub_add_cancel hs_le
    have hmod := congrArg (· % 5) hadd
    rw [Nat.add_mod, hs_mod5, hm2_mod5] at hmod
    omega
  refine ⟨hrem_mod5, ?_⟩
  intro z w hzw
  have hz1 : 1 ≤ z := by
    by_contra hz0
    have hzeq : z = 0 := by omega
    subst hzeq
    have : w ^ 2 % 5 = 2 := by simpa using (congrArg (· % 5) hzw).trans hrem_mod5
    exact nat_sq_mod_five_ne_two w this
  have hw1 : 1 ≤ w := by
    by_contra hw0
    have hweq : w = 0 := by omega
    subst hweq
    have : z ^ 2 % 5 = 2 := by simpa using (congrArg (· % 5) hzw).trans hrem_mod5
    exact nat_sq_mod_five_ne_two z this
  refine ⟨⟨hz1, hw1⟩, ?_⟩
  rw [isSun24PosRep_iff_posAdmissible]
  exact ⟨a, b, z, w, hadm, hz1, hw1, by omega⟩

/-- **Theorem 9.8 (`thm:sq-density`) Positive Square-Density Deduction**:
Combining `thm_9_8_congruence_locking` with `cauchy_schwarz_pos_support_lower_bound` on
`M_set = (Finset.Ioc (M / 2) M).filter (fun m => m % 10 = 7)` yields
`(c1^2 / C2) * M ≤ #{1 ≤ m ≤ M : IsSun24PosRep (m^2)}`. -/
theorem thm_9_8_square_density_from_moments {M : ℕ} {F_M : ℕ → ℝ} {c1 C2 : ℝ}
    (hM : 1 ≤ M) (hc1 : 0 < c1) (hC2 : 0 < C2)
    (hnonneg : ∀ m ∈ (Finset.Ioc (M / 2) M).filter (fun m => m % 10 = 7), 0 ≤ F_M m)
    (hsupport : ∀ m ∈ (Finset.Ioc (M / 2) M).filter (fun m => m % 10 = 7),
      0 < F_M m →
        ∃ a1 t1 z w : ℕ,
          1 ≤ a1 ∧ 1 ≤ t1 ∧ a1 % 5 = 1 ∧ t1 % 5 = 2 ∧
          sShift (2 * a1) (2 * a1 + 24 * t1) ≤ m ^ 2 ∧
          z ^ 2 + w ^ 2 = m ^ 2 - sShift (2 * a1) (2 * a1 + 24 * t1))
    (hS1 : c1 * (M : ℝ) ^ 2 ≤
      ∑ m ∈ (Finset.Ioc (M / 2) M).filter (fun m => m % 10 = 7), F_M m)
    (hS2 : ∑ m ∈ (Finset.Ioc (M / 2) M).filter (fun m => m % 10 = 7), (F_M m) ^ 2 ≤
      C2 * (M : ℝ) ^ 3) :
    (c1 ^ 2 / C2) * (M : ℝ) ≤
      (((Finset.Icc 1 M).filter (fun m => IsSun24PosRep (m ^ 2))).card : ℝ) := by
  set S := (Finset.Ioc (M / 2) M).filter (fun m => m % 10 = 7)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hS1_pos : 0 < ∑ m ∈ S, F_M m := lt_of_lt_of_le (by positivity) hS1
  obtain ⟨hM2_pos, hcs⟩ :=
    cauchy_schwarz_pos_support_lower_bound S F_M (C2 * (M : ℝ) ^ 3) hnonneg hS1_pos hS2
  have hsub : S.filter (fun m => 0 < F_M m) ⊆
      (Finset.Icc 1 M).filter (fun m => IsSun24PosRep (m ^ 2)) := by
    intro m hm
    rw [Finset.mem_filter] at hm ⊢
    obtain ⟨hm_Ioc, hm_mod10⟩ := Finset.mem_filter.mp hm.1
    rw [Finset.mem_Ioc] at hm_Ioc
    obtain ⟨a1, t1, z, w, ha1, ht1, ha1_5, ht1_5, hs_le, hzw⟩ := hsupport m hm.1 hm.2
    have hlock := thm_9_8_congruence_locking ha1 ht1 ha1_5 ht1_5 hm_mod10
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, hm_Ioc.2⟩, ((hlock.2.2.2.2 hs_le).2 z w hzw).2⟩
  have hcard_le : ((S.filter (fun m => 0 < F_M m)).card : ℝ) ≤
      (((Finset.Icc 1 M).filter (fun m => IsSun24PosRep (m ^ 2))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hsq_ge : (c1 * (M : ℝ) ^ 2) ^ 2 ≤ (∑ m ∈ S, F_M m) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hS1 2
  have hdiv_ge : (c1 ^ 2 / C2) * (M : ℝ) ≤ ((∑ m ∈ S, F_M m) ^ 2) / (C2 * (M : ℝ) ^ 3) := by
    have heq : (c1 ^ 2 / C2) * (M : ℝ) = (c1 * (M : ℝ) ^ 2) ^ 2 / (C2 * (M : ℝ) ^ 3) := by
      field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right hsq_ge hM2_pos.le
  exact le_trans hdiv_ge (le_trans hcs hcard_le)

/-! ============================================================================================
## Section 2: General `16`-Free Part `strip16`, `Theorem 1.3(i)–(ii)` (`thm:verif`), and All-`n`
`16^k`-Dyadic Exceptional-Set Transfer (`Theorem 1.7(ii)`, `Proposition 9.7(v)`, `Theorem 9.15`)
============================================================================================ -/

/-- Exact `16`-free part of `n ∈ ℕ` (`strip16 0 = 0`; for `n ≥ 1`, `n / 16^{v_{16}(n)}`). -/
def strip16 (n : ℕ) : ℕ :=
  if h : 0 < n ∧ 16 ∣ n then strip16 (n / 16) else n
termination_by n
decreasing_by exact Nat.div_lt_self h.1 (by decide)

/-- Exact `16`-adic valuation `v_{16}(n)` (`val16 0 = 0`; for `n ≥ 1`, largest `k` with `16^k ∣ n`). -/
def val16 (n : ℕ) : ℕ :=
  if h : 0 < n ∧ 16 ∣ n then val16 (n / 16) + 1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self h.1 (by decide)

/-- Fundamental factorization identity `16^(val16 n) * strip16 n = n` and bounds for all `n ∈ ℕ`. -/
theorem strip16_val16_spec (n : ℕ) :
    16 ^ val16 n * strip16 n = n ∧
    strip16 n ≤ n ∧
    val16 n ≤ n ∧
    (0 < n → 1 ≤ strip16 n ∧ ¬ 16 ∣ strip16 n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : 0 < n ∧ 16 ∣ n
    · have hlt : n / 16 < n := Nat.div_lt_self h.1 (by decide)
      have hdiv_pos : 0 < n / 16 := by
        rcases h.2 with ⟨m, hm⟩
        omega
      obtain ⟨hfac, hle, hval_le, hpos_spec⟩ := ih (n / 16) hlt
      obtain ⟨hs1, hnot16⟩ := hpos_spec hdiv_pos
      have hs_eq : strip16 n = strip16 (n / 16) := by
        rw [strip16]; simp [h]
      have hv_eq : val16 n = val16 (n / 16) + 1 := by
        rw [val16]; simp [h]
      rw [hs_eq, hv_eq]
      refine ⟨?_, by omega, by omega, fun _ => ⟨hs1, hnot16⟩⟩
      rw [pow_succ', mul_assoc, hfac]
      exact Nat.mul_div_cancel' h.2
    · have hs_eq : strip16 n = n := by
        rw [strip16]; simp [h]
      have hv_eq : val16 n = 0 := by
        rw [val16]; simp [h]
      rw [hs_eq, hv_eq]
      refine ⟨by simp, le_rfl, Nat.zero_le n, ?_⟩
      intro hn_pos
      have hn16 : ¬ 16 ∣ n := fun hd => h ⟨hn_pos, hd⟩
      exact ⟨hn_pos, hn16⟩

/-- Uniqueness of the `16`-adic decomposition `n = 16^k * m` with `1 ≤ m` and `16 ∤ m`. -/
theorem strip16_val16_unique {k m : ℕ} (hm1 : 1 ≤ m) (hm16 : ¬ 16 ∣ m) :
    val16 (16 ^ k * m) = k ∧ strip16 (16 ^ k * m) = m := by
  induction k with
  | zero =>
      simp only [pow_zero, one_mul]
      have hnot : ¬ (0 < m ∧ 16 ∣ m) := fun h => hm16 h.2
      constructor
      · rw [val16]; simp [hnot]
      · rw [strip16]; simp [hnot]
  | succ k ih =>
      set n' := 16 ^ k * m
      have hn'_pos : 0 < n' := Nat.mul_pos (by positivity) hm1
      have h : 0 < 16 * n' ∧ 16 ∣ 16 * n' := ⟨by omega, ⟨n', rfl⟩⟩
      have hdiv : (16 * n') / 16 = n' := Nat.mul_div_right n' (by decide)
      have heq : 16 ^ (k + 1) * m = 16 * n' := by unfold n'; rw [pow_succ']; ring
      rw [heq]
      constructor
      · rw [val16]; simp [h, hdiv, ih.1]
      · rw [strip16]; simp [h, hdiv, ih.2]

/-- All-`n` `IsSun24Rep` equivalence with `strip16 n`. -/
theorem isSun24Rep_iff_strip16 (n : ℕ) :
    IsSun24Rep n ↔ IsSun24Rep (strip16 n) := by
  have hfac := (strip16_val16_spec n).1
  conv_lhs => rw [← hfac]
  exact isSun24Rep_pow_sixteen_iff (val16 n) (strip16 n)

/-- All-`n` `IsSun24PosRep` equivalence with `strip16 n`. -/
theorem isSun24PosRep_iff_strip16 (n : ℕ) :
    IsSun24PosRep n ↔ IsSun24PosRep (strip16 n) := by
  have hfac := (strip16_val16_spec n).1
  conv_lhs => rw [← hfac]
  exact isSun24PosRep_pow_sixteen_iff (val16 n) (strip16 n)

/-- **Theorem 1.3(i) (`thm:verif`(i)) General Primitive-Certificate Scaling Theorem**:
Given a primitive verification certificate `∀ n0 ≤ B, ¬ 16 ∣ n0 → IsSun24Rep n0`, Sun's
24-conjecture `IsSun24Rep n` holds for **every** `n ∈ ℕ` whose `16`-free part `strip16 n` is `≤ B`
(and in particular for every `n ≤ B`). -/
theorem thm_1_3_i_from_primitive_cert (B : ℕ)
    (hcert : ∀ n0 : ℕ, n0 ≤ B → ¬ 16 ∣ n0 → IsSun24Rep n0) :
    (∀ n : ℕ, strip16 n ≤ B → IsSun24Rep n) ∧
    (∀ n : ℕ, n ≤ B → IsSun24Rep n) := by
  have hall : ∀ n : ℕ, strip16 n ≤ B → IsSun24Rep n := by
    intro n hle
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ⟨0, 0, 0, 0, ⟨0, rfl⟩, ⟨0, rfl⟩, rfl⟩
    · rw [isSun24Rep_iff_strip16]
      exact hcert (strip16 n) hle ((strip16_val16_spec n).2.2.2 hn_pos).2
  exact ⟨hall, fun n hn => hall n (le_trans (strip16_val16_spec n).2.1 hn)⟩

/-- **Theorem 1.3(i) at `B = 2 × 10^{13}` (`thm:verif`(i))**. -/
theorem thm_1_3_i_at_2e13
    (hcert : ∀ n0 : ℕ, n0 ≤ 2 * 10 ^ 13 → ¬ 16 ∣ n0 → IsSun24Rep n0) :
    ∀ n : ℕ, strip16 n ≤ 2 * 10 ^ 13 → IsSun24Rep n :=
  (thm_1_3_i_from_primitive_cert (2 * 10 ^ 13) hcert).1

/-- **Unconditional Infinite-Family Instance of Theorem 1.3(i) (`strip16 n ≤ 5000`)**:
Every `n ∈ ℕ` (arbitrarily large!) whose `16`-free part is `≤ 5000` satisfies `IsSun24Rep n`. -/
theorem isSun24Rep_of_strip16_le_5000 {n : ℕ} (h : strip16 n ≤ 5000) :
    IsSun24Rep n :=
  (thm_1_3_i_from_primitive_cert 5000 (fun _ hn _ => isSun24Rep_le_5000 hn)).1 n h

/-- **Theorem 1.3(ii) (`thm:verif`(ii)) General Strictly Positive Primitive-Certificate Theorem**:
Given a primitive strictly positive certificate up to `B`, for **every** `n ≥ 1` with
`strip16 n ≤ B`, `IsSun24PosRep n ↔ strip16 n ∉ E4_prim`. -/
theorem thm_1_3_ii_from_primitive_cert (B : ℕ)
    (hcert_pos : ∀ n0 : ℕ, 1 ≤ n0 → n0 ≤ B → ¬ 16 ∣ n0 → n0 ∉ E4_prim → IsSun24PosRep n0) :
    ∀ n : ℕ, 1 ≤ n → strip16 n ≤ B →
      (IsSun24PosRep n ↔ strip16 n ∉ E4_prim) := by
  intro n hn1 hle
  obtain ⟨hs1, hnot16⟩ := (strip16_val16_spec n).2.2.2 hn1
  rw [isSun24PosRep_iff_strip16]
  constructor
  · intro hpos hmem
    exact not_isSun24PosRep_of_mem_E4_prim (strip16 n) hmem hpos
  · exact hcert_pos (strip16 n) hs1 hle hnot16

/-- **Theorem 1.3(ii) at `B = 2 × 10^{13}` (`thm:verif`(ii))**. -/
theorem thm_1_3_ii_at_2e13
    (hcert_pos : ∀ n0 : ℕ, 1 ≤ n0 → n0 ≤ 2 * 10 ^ 13 → ¬ 16 ∣ n0 → n0 ∉ E4_prim →
      IsSun24PosRep n0) :
    ∀ n : ℕ, 1 ≤ n → strip16 n ≤ 2 * 10 ^ 13 →
      (IsSun24PosRep n ↔ strip16 n ∉ E4_prim) :=
  thm_1_3_ii_from_primitive_cert (2 * 10 ^ 13) hcert_pos

/-- **Unconditional Infinite-Family Instance of Theorem 1.3(ii) (`strip16 n ≤ 4000`)**:
For **every** `n ≥ 1` in `ℕ` with `strip16 n ≤ 4000`, `IsSun24PosRep n ↔ strip16 n ∉ E4_prim`. -/
theorem isSun24PosRep_iff_strip16_not_mem_E4_prim_all {n : ℕ}
    (hn1 : 1 ≤ n) (hle : strip16 n ≤ 4000) :
    IsSun24PosRep n ↔ strip16 n ∉ E4_prim :=
  thm_1_3_ii_from_primitive_cert 4000
    (fun _ h1 h2 h16 => (isSun24PosRep_iff_not_mem_E4_prim_le_4000 h1 h2 h16).mpr)
    n hn1 hle

/-- **Proposition 9.7(v) (`prop:sparse-targets`(v)) Exact `16`-Free Classification of `m^2`**:
For every `m ≥ 1`, `strip16 (m^2) ∈ E4_prim` if and only if `∃ k : ℕ, m = 4^k ∨ m = 3 * 4^k ∨ m = 9 * 4^k`. -/
theorem strip16_sq_mem_E4_prim_iff {m : ℕ} (hm : 1 ≤ m) :
    strip16 (m ^ 2) ∈ E4_prim ↔
      ∃ k : ℕ, m = 4 ^ k ∨ m = 3 * 4 ^ k ∨ m = 9 * 4 ^ k := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h4 : 4 ∣ m
    · rcases h4 with ⟨m1, rfl⟩
      have hm1_ge1 : 1 ≤ m1 := by omega
      have hm1_lt : m1 < 4 * m1 := by omega
      have hsq16 : (4 * m1) ^ 2 = 16 * m1 ^ 2 := by ring
      have hstrip_eq : strip16 ((4 * m1) ^ 2) = strip16 (m1 ^ 2) := by
        rw [hsq16]
        have h : 0 < 16 * m1 ^ 2 ∧ 16 ∣ 16 * m1 ^ 2 := ⟨by nlinarith, ⟨m1 ^ 2, rfl⟩⟩
        rw [strip16]
        simp [h, Nat.mul_div_right (m1 ^ 2) (by decide : 0 < 16)]
      rw [hstrip_eq, ih m1 hm1_lt hm1_ge1]
      constructor
      · rintro ⟨k, hk | hk | hk⟩
        · exact ⟨k + 1, Or.inl (by rw [hk, pow_succ'])⟩
        · exact ⟨k + 1, Or.inr (Or.inl (by rw [hk, pow_succ']; ring))⟩
        · exact ⟨k + 1, Or.inr (Or.inr (by rw [hk, pow_succ']; ring))⟩
      · rintro ⟨k, hk | hk | hk⟩
        · rcases k with _ | k
          · omega
          · exact ⟨k, Or.inl (by rw [pow_succ'] at hk; omega)⟩
        · rcases k with _ | k
          · omega
          · exact ⟨k, Or.inr (Or.inl (by rw [pow_succ'] at hk; omega))⟩
        · rcases k with _ | k
          · omega
          · exact ⟨k, Or.inr (Or.inr (by rw [pow_succ'] at hk; omega))⟩
    · by_cases h2 : 2 ∣ m
      · rcases h2 with ⟨m0, rfl⟩
        have hm0_odd : m0 % 2 = 1 := by omega
        have hm0_sq8 : m0 ^ 2 % 8 = 1 := by
          have hq : (m0 / 2) % 2 = 0 ∨ (m0 / 2) % 2 = 1 := by omega
          rcases hq with hq0 | hq1
          · have hm0_4 : m0 = 4 * ((m0 / 2) / 2) + 1 := by omega
            rw [hm0_4]; ring_nf; omega
          · have hm0_4 : m0 = 4 * ((m0 / 2) / 2) + 3 := by omega
            rw [hm0_4]; ring_nf; omega
        have hsq_mod16 : ¬ 16 ∣ (2 * m0) ^ 2 := by
          have : (2 * m0) ^ 2 = 4 * m0 ^ 2 := by ring
          omega
        have hstrip : strip16 ((2 * m0) ^ 2) = 4 * m0 ^ 2 := by
          have hnot : ¬ (0 < (2 * m0) ^ 2 ∧ 16 ∣ (2 * m0) ^ 2) := fun h => hsq_mod16 h.2
          rw [strip16]; simp [hnot]; ring
        have hmod8 : (4 * m0 ^ 2) % 8 = 4 := by omega
        constructor
        · intro hmem
          rw [hstrip] at hmem
          exact absurd hmod8 (E4_prim_mod_eight_ne_four _ hmem)
        · rintro ⟨k, hk | hk | hk⟩
          · rcases k with _ | k
            · rw [pow_zero] at hk; omega
            · rw [pow_succ'] at hk; omega
          · rcases k with _ | k
            · rw [pow_zero] at hk; omega
            · rw [pow_succ'] at hk; omega
          · rcases k with _ | k
            · rw [pow_zero] at hk; omega
            · rw [pow_succ'] at hk; omega
      · have hm_odd : m % 2 = 1 := by omega
        have hsq_not16 : ¬ 16 ∣ m ^ 2 := by
          have hm_eq : m = 2 * (m / 2) + 1 := by omega
          have : m ^ 2 % 2 = 1 := by rw [hm_eq]; ring_nf; omega
          omega
        have hstrip : strip16 (m ^ 2) = m ^ 2 := by
          have hnot : ¬ (0 < m ^ 2 ∧ 16 ∣ m ^ 2) := fun h => hsq_not16 h.2
          rw [strip16]; simp [hnot]
        rw [hstrip]
        constructor
        · intro hmem
          have hsq_mem : m ^ 2 ∈ E4_prim.filter IsSquare :=
            Finset.mem_filter.mpr ⟨hmem, ⟨m, sq m⟩⟩
          rw [E4_prim_squares] at hsq_mem
          have hcases : m ^ 2 = 1 ∨ m ^ 2 = 9 ∨ m ^ 2 = 81 := by simpa using hsq_mem
          rcases hcases with h1 | h9 | h81
          · exact ⟨0, Or.inl (by nlinarith)⟩
          · exact ⟨0, Or.inr (Or.inl (by nlinarith))⟩
          · exact ⟨0, Or.inr (Or.inr (by nlinarith))⟩
        · have h1_mem : (1 : ℕ) ∈ E4_prim := by
            have h : (1 : ℕ) ∈ ({1, 9, 81} : Finset ℕ) := by simp
            rw [← E4_prim_squares, Finset.mem_filter] at h
            exact h.1
          have h9_mem : (9 : ℕ) ∈ E4_prim := by
            have h : (9 : ℕ) ∈ ({1, 9, 81} : Finset ℕ) := by simp
            rw [← E4_prim_squares, Finset.mem_filter] at h
            exact h.1
          have h81_mem : (81 : ℕ) ∈ E4_prim := by
            have h : (81 : ℕ) ∈ ({1, 9, 81} : Finset ℕ) := by simp
            rw [← E4_prim_squares, Finset.mem_filter] at h
            exact h.1
          rintro ⟨k, hk | hk | hk⟩
          · rcases k with _ | k
            · rw [pow_zero] at hk; subst hk; simpa using h1_mem
            · rw [pow_succ'] at hk; omega
          · rcases k with _ | k
            · rw [pow_zero, mul_one] at hk; subst hk; simpa using h9_mem
            · rw [pow_succ'] at hk; omega
          · rcases k with _ | k
            · rw [pow_zero, mul_one] at hk; subst hk; simpa using h81_mem
            · rw [pow_succ'] at hk; omega

/-! ### All-`n` `16^k`-Dyadic Exceptional-Set Transfer Theorem (`Theorem 1.7(ii)` & `Theorem 9.15`) -/

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    (∑ k ∈ Finset.range K, r ^ k) ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have htel : (1 - r) * (∑ k ∈ Finset.range K, r ^ k) = 1 - r ^ K := by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  have hrK : 0 ≤ r ^ K := pow_nonneg hr0 K
  rw [le_div_iff₀ h1r, mul_comm]
  linarith

/-- **Theorem 1.7(ii) & Theorem 9.15 All-`n` `16^k`-Scaling Exceptional-Set Transfer Theorem**:
For any predicate `Good : ℕ → Prop` closed under forward `16`-scaling (`∀ n, Good n → Good (16 * n)`),
if for some `C ≥ 0` and `θ > 0` the `16`-free exceptional count satisfies
`∀ X : ℕ, #{1 ≤ m ≤ X : 16 ∤ m ∧ ¬ Good m} ≤ C * X^θ`, then across **all** integers `1 ≤ n ≤ N`
(including all `16^k`-multiples),
`#{1 ≤ n ≤ N : ¬ Good n} ≤ (C / (1 - 16^{-θ})) * N^θ`. -/
theorem dyadic_16_exceptional_set_transfer (Good : ℕ → Prop) [DecidablePred Good]
    (hscale : ∀ n : ℕ, Good n → Good (16 * n))
    {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 < θ)
    (hprim : ∀ X : ℕ,
      (((Finset.Icc 1 X).filter (fun m => ¬ 16 ∣ m ∧ ¬ Good m)).card : ℝ) ≤ C * (X : ℝ) ^ θ) :
    ∀ N : ℕ,
      (((Finset.Icc 1 N).filter (fun n => ¬ Good n)).card : ℝ) ≤
        (C / (1 - (16 : ℝ) ^ (-θ))) * (N : ℝ) ^ θ := by
  have hpow_scale : ∀ (k m : ℕ), Good m → Good (16 ^ k * m) := by
    intro k
    induction k with
    | zero => intro m hm; simpa using hm
    | succ k ih =>
        intro m hm
        rw [pow_succ', mul_assoc]
        exact hscale _ (ih m hm)
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp [Real.zero_rpow hθ.ne']
  · set BadAll := (Finset.Icc 1 N).filter (fun n => ¬ Good n)
    set SigmaPrim := (Finset.range (N + 1)).sigma
      (fun k => (Finset.Icc 1 (N / 16 ^ k)).filter (fun m => ¬ 16 ∣ m ∧ ¬ Good m))
    let f : ℕ → Σ _k : ℕ, ℕ := fun n => ⟨val16 n, strip16 n⟩
    have hmaps : Set.MapsTo f (↑BadAll) (↑SigmaPrim) := by
      intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, BadAll] at hn
      rcases hn with ⟨⟨hn1, hnN⟩, hbad⟩
      obtain ⟨hfac, _, hval_le, hpos_spec⟩ := strip16_val16_spec n
      obtain ⟨hs1, hnot16⟩ := hpos_spec hn1
      have hbad_m : ¬ Good (strip16 n) := fun hg =>
        hbad (hfac ▸ hpow_scale (val16 n) (strip16 n) hg)
      have hs_le_div : strip16 n ≤ N / 16 ^ val16 n := by
        rw [Nat.le_div_iff_mul_le (by positivity), mul_comm, hfac]
        exact hnN
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range,
        Finset.mem_filter, Finset.mem_Icc, SigmaPrim, f]
      exact ⟨by omega, ⟨hs1, hs_le_div⟩, hnot16, hbad_m⟩
    have hinj : Set.InjOn f (↑BadAll) := by
      intro n1 _ n2 _ hfeq
      have hv : val16 n1 = val16 n2 := congrArg Sigma.fst hfeq
      have hs : strip16 n1 = strip16 n2 := by
        simpa [f] using (Sigma.mk.inj_iff.mp hfeq).2
      rw [← (strip16_val16_spec n1).1, ← (strip16_val16_spec n2).1, hv, hs]
    have hcard_nat : BadAll.card ≤ SigmaPrim.card :=
      Finset.card_le_card_of_injOn f hmaps hinj
    rw [Finset.card_sigma] at hcard_nat
    have hcard_real : (BadAll.card : ℝ) ≤
        ∑ k ∈ Finset.range (N + 1),
          (((Finset.Icc 1 (N / 16 ^ k)).filter (fun m => ¬ 16 ∣ m ∧ ¬ Good m)).card : ℝ) := by
      exact_mod_cast hcard_nat
    set r : ℝ := (16 : ℝ) ^ (-θ)
    have h16_θ_gt1 : (1 : ℝ) < (16 : ℝ) ^ θ := Real.one_lt_rpow (by norm_num) hθ
    have h16_θ_pos : (0 : ℝ) < (16 : ℝ) ^ θ := by linarith
    have hr_eq_inv : r = ((16 : ℝ) ^ θ)⁻¹ := Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16) θ
    have hr_pos : 0 < r := by rw [hr_eq_inv]; positivity
    have hr_lt1 : r < 1 := by
      rw [hr_eq_inv]
      exact inv_lt_one_of_one_lt₀ h16_θ_gt1
    have hterm_le : ∀ k : ℕ,
        (((Finset.Icc 1 (N / 16 ^ k)).filter (fun m => ¬ 16 ∣ m ∧ ¬ Good m)).card : ℝ) ≤
          C * (N : ℝ) ^ θ * r ^ k := by
      intro k
      have h1 := hprim (N / 16 ^ k)
      have hdiv_le : ((N / 16 ^ k : ℕ) : ℝ) ≤ (N : ℝ) / ((16 : ℝ) ^ k) := by
        have hmul_le : ((N / 16 ^ k) * 16 ^ k : ℕ) ≤ N := Nat.div_mul_le_self N (16 ^ k)
        have hcast : ((N / 16 ^ k : ℕ) : ℝ) * (16 : ℝ) ^ k ≤ (N : ℝ) := by
          exact_mod_cast hmul_le
        exact (le_div_iff₀ (by positivity)).mpr hcast
      have hrpow_le : ((N / 16 ^ k : ℕ) : ℝ) ^ θ ≤ ((N : ℝ) / ((16 : ℝ) ^ k)) ^ θ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hdiv_le hθ.le
      have hpow_comm : (((16 : ℝ) ^ k) ^ θ)⁻¹ = r ^ k := by
        rw [hr_eq_inv, inv_pow]
        congr 1
        rw [← Real.rpow_natCast (16 : ℝ) k, ← Real.rpow_natCast ((16 : ℝ) ^ θ) k,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16), mul_comm]
      have hdiv_rpow : ((N : ℝ) / ((16 : ℝ) ^ k)) ^ θ = (N : ℝ) ^ θ * r ^ k := by
        rw [Real.div_rpow (Nat.cast_nonneg N) (by positivity) θ, div_eq_mul_inv, hpow_comm]
      calc
        (((Finset.Icc 1 (N / 16 ^ k)).filter (fun m => ¬ 16 ∣ m ∧ ¬ Good m)).card : ℝ)
            ≤ C * ((N / 16 ^ k : ℕ) : ℝ) ^ θ := h1
        _ ≤ C * ((N : ℝ) / ((16 : ℝ) ^ k)) ^ θ := mul_le_mul_of_nonneg_left hrpow_le hC
        _ = C * (N : ℝ) ^ θ * r ^ k := by rw [hdiv_rpow]; ring
    have hsum_le :
        (∑ k ∈ Finset.range (N + 1),
          (((Finset.Icc 1 (N / 16 ^ k)).filter (fun m => ¬ 16 ∣ m ∧ ¬ Good m)).card : ℝ)) ≤
          C * (N : ℝ) ^ θ * (∑ k ∈ Finset.range (N + 1), r ^ k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun k _ => hterm_le k)
    have hgeom := geom_sum_le_inv_one_sub hr_pos.le hr_lt1 (N + 1)
    have hCN_nonneg : 0 ≤ C * (N : ℝ) ^ θ :=
      mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg N) θ)
    calc
      (BadAll.card : ℝ)
          ≤ C * (N : ℝ) ^ θ * (∑ k ∈ Finset.range (N + 1), r ^ k) := le_trans hcard_real hsum_le
      _ ≤ C * (N : ℝ) ^ θ * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom hCN_nonneg
      _ = (C / (1 - (16 : ℝ) ^ (-θ))) * (N : ℝ) ^ θ := by unfold r; ring

/-- Strict positivity implies non-negative Sun 24-representability (`IsSun24PosRep n → IsSun24Rep n`). -/
theorem isSun24PosRep_implies_isSun24Rep {n : ℕ} (h : IsSun24PosRep n) : IsSun24Rep n := by
  rcases h with ⟨x, y, z, w, _, _, _, _, hx, hxy, hsum⟩
  exact ⟨x, y, z, w, hx, hxy, hsum⟩

/-- **Theorem 1.7(ii) (`thm:almostall`(ii)) All-`n` `O(N^{3/5 + ε})` Transfer for `IsSun24PosRep`
and `IsSun24Rep`**:
From a `16`-free exceptional-set bound `C * X^θ` (e.g. `θ = 3/5 + ε`), both `¬ IsSun24Rep n` and
`¬ IsSun24PosRep n` across all `1 ≤ n ≤ N` satisfy `≤ (C / (1 - 16^{-θ})) * N^θ`. -/
theorem thm_1_7_ii_all_n_exceptional_bound {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 < θ)
    (hprim : ∀ X : ℕ,
      (((Finset.Icc 1 X).filter (fun m => ¬ 16 ∣ m ∧ ¬ IsSun24PosRep m)).card : ℝ) ≤
        C * (X : ℝ) ^ θ) (N : ℕ) :
    (((Finset.Icc 1 N).filter (fun n => ¬ IsSun24Rep n)).card : ℝ) ≤
      (((Finset.Icc 1 N).filter (fun n => ¬ IsSun24PosRep n)).card : ℝ) ∧
    (((Finset.Icc 1 N).filter (fun n => ¬ IsSun24PosRep n)).card : ℝ) ≤
      (C / (1 - (16 : ℝ) ^ (-θ))) * (N : ℝ) ^ θ := by
  have hsub : (Finset.Icc 1 N).filter (fun n => ¬ IsSun24Rep n) ⊆
      (Finset.Icc 1 N).filter (fun n => ¬ IsSun24PosRep n) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun hpos => hn.2 (isSun24PosRep_implies_isSun24Rep hpos)⟩
  refine ⟨by exact_mod_cast Finset.card_le_card hsub, ?_⟩
  exact dyadic_16_exceptional_set_transfer IsSun24PosRep
    (fun n hn => (isSun24PosRep_mul_sixteen_iff n).mpr hn) hC hθ hprim N

/-- Forward `16`-scaling for minimal strictly positive 2-ray representations (`Theorem 9.15`):
`(t, z, w) ↦ (2 t, 4 z, 4 w)` scales `c t^4 + z^2 + w^2 = n` to `16 n`. -/
theorem isTwoRayPosRep_mul_sixteen {n : ℕ} (h : IsTwoRayPosRep n) :
    IsTwoRayPosRep (16 * n) := by
  rcases h with ⟨c, hc, t, z, w, ht1, hz1, hw1, hsum⟩
  refine ⟨c, hc, 2 * t, 4 * z, 4 * w, by omega, by omega, by omega, ?_⟩
  rw [← hsum]
  ring

/-- Every `IsTwoRayPosRep n` (`c ∈ {2, 5}`) yields a strictly positive Sun 24-representation
lying on the two rays `(x, y) = (t^2, t^2)` (`c = 2 = s(1, 5)`) and `(x, y) = (t^2, 2 t^2)`
(`c = 5 = s(1, 7)`). -/
theorem isTwoRayPosRep_implies_isSun24PosRep {n : ℕ} (h : IsTwoRayPosRep n) :
    IsSun24PosRep n := by
  rcases h with ⟨c, hc, t, z, w, ht1, hz1, hw1, hsum⟩
  have hc_cases : c = 2 ∨ c = 5 := by simpa using hc
  rw [isSun24PosRep_iff_posAdmissible]
  rcases hc_cases with rfl | rfl
  · obtain ⟨hadm, hs⟩ := sShift_ray_two_pos ht1
    exact ⟨t, 5 * t, z, w, hadm, hz1, hw1, by rw [hs, hsum]⟩
  · obtain ⟨hadm, hs⟩ := sShift_ray_five_pos ht1
    exact ⟨t, 7 * t, z, w, hadm, hz1, hw1, by rw [hs, hsum]⟩

/-- **Theorem 9.15 (`thm:2ray-almostall`) All-`n` `16^k`-Transfer for Minimal 2-Ray `C_2^+ = {2, 5}`**. -/
theorem thm_9_15_two_ray_all_n_transfer {C θ : ℝ} (hC : 0 ≤ C) (hθ : 0 < θ)
    (hprim : ∀ X : ℕ,
      (((Finset.Icc 1 X).filter (fun m => ¬ 16 ∣ m ∧ ¬ IsTwoRayPosRep m)).card : ℝ) ≤
        C * (X : ℝ) ^ θ) (N : ℕ) :
    (((Finset.Icc 1 N).filter (fun n => ¬ IsSun24PosRep n)).card : ℝ) ≤
      (((Finset.Icc 1 N).filter (fun n => ¬ IsTwoRayPosRep n)).card : ℝ) ∧
    (((Finset.Icc 1 N).filter (fun n => ¬ IsTwoRayPosRep n)).card : ℝ) ≤
      (C / (1 - (16 : ℝ) ^ (-θ))) * (N : ℝ) ^ θ := by
  have hsub : (Finset.Icc 1 N).filter (fun n => ¬ IsSun24PosRep n) ⊆
      (Finset.Icc 1 N).filter (fun n => ¬ IsTwoRayPosRep n) := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun h2 => hn.2 (isTwoRayPosRep_implies_isSun24PosRep h2)⟩
  refine ⟨by exact_mod_cast Finset.card_le_card hsub, ?_⟩
  exact dyadic_16_exceptional_set_transfer IsTwoRayPosRep
    (fun _ => isTwoRayPosRep_mul_sixteen) hC hθ hprim N

/-! ============================================================================================
## Section 3: Kernel-Verified `Proposition 9.12(ii)` (`prop:2ray-local`(ii)) Across All `2,250`
Classes Mod `2400` and `Theorem 9.15` (`thm:2ray-almostall`) Mollifier + Sign-Bootstrap Deduction
============================================================================================ -/

private lemma card_range_mul_sixteen_not_dvd (k : ℕ) :
    ((Finset.range (16 * k)).filter (fun n0 => ¬ 16 ∣ n0)).card = 15 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h16 : 16 * (k + 1) = 16 * k + 16 := by ring
      rw [h16]
      rw [Finset.card_filter] at ih ⊢
      iterate 16 rw [Finset.sum_range_succ]
      rw [ih]
      simp only [Nat.dvd_iff_mod_eq_zero, Nat.mul_add_mod_self_left, Nat.mul_mod_right]
      norm_num
      omega

/-- Exact count of `16`-free residue classes modulo `2400`: `2400 · (15 / 16) = 2250`. -/
theorem card_mod2400_not_dvd_sixteen :
    ((Finset.range 2400).filter (fun n0 => ¬ 16 ∣ n0)).card = 2250 := by
  simpa using card_range_mul_sixteen_not_dvd 150

/-- Explicit CRT selector `(c, t_0, e, ν_5)` for `Proposition 9.12(ii)` (`C_2^+ = {2, 5}`),
depending only on `n mod 2400`. -/
def twoRayPosSelect (n : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let n0 := n % 2400
  let (c, t8, e) : ℕ × ℕ × ℕ :=
    if n0 % 4 = 1 then (2, 4, 0)
    else if n0 % 4 = 3 then (2, 1, 0)
    else if n0 % 4 = 2 then (5, 1, 0)
    else if n0 % 8 = 4 then (2, 1, 1)
    else if n0 % 32 = 8 then (2, 2, 3)
    else (5, 2, 3)
  let t3 : ℕ := if n0 % 3 = 0 then 1 else 0
  let (t5, nu5) : ℕ × ℕ :=
    if c ≠ 5 then (if n0 % 5 = 0 then 1 else 0, 0)
    else if n0 % 5 ≠ 0 then (1, 0)
    else if (n0 % 25) / 5 = 1 then (0, 1)
    else (1, 1)
  let r0 := (105 * t8 + 40 * t3 + 96 * t5) % 120
  let t0 := if r0 = 0 then 120 else r0
  (c, t0, e, nu5)

/-- Boolean residue-class verifier for `twoRayPosSelect n0` on `n0 < 2400`. -/
def verifyTwoRayPosClass (n0 : ℕ) : Bool :=
  if n0 % 16 == 0 then true
  else
    let (c, t0, e, nu5) := twoRayPosSelect n0
    let s32 := (c * (t0 % 32) ^ 4) % 32
    let d32 := (n0 % 32 + 32 - s32) % 32
    let s3 := (c * (t0 % 3) ^ 4) % 3
    let d3 := (n0 % 3 + 3 - s3) % 3
    let s5 := (c * (t0 % 5) ^ 4) % 5
    let d5 := (n0 % 5 + 5 - s5) % 5
    let s25 := (c * (t0 % 25) ^ 4) % 25
    let d25 := (n0 % 25 + 25 - s25) % 25
    decide (c = 2 ∨ c = 5) &&
    decide (1 ≤ t0 ∧ t0 ≤ 120) &&
    decide (e = 0 ∨ e = 1 ∨ e = 3) &&
    decide (nu5 = 0 ∨ nu5 = 1) &&
    decide ((c ≠ 5 ∨ n0 % 5 ≠ 0) → nu5 = 0) &&
    decide (d32 % (2 ^ e) = 0 ∧ (d32 / (2 ^ e)) % 4 = 1) &&
    decide (d3 ≠ 0) &&
    decide ((nu5 = 0 → d5 ≠ 0) ∧ (nu5 = 1 → c = 5 ∧ d25 % 5 = 0 ∧ d25 ≠ 0))

set_option maxRecDepth 32768 in
/-- **Kernel-Verified `2,400`-Class Certificate for `Proposition 9.12(ii)`**
(factored as `48 × 50` so kernel reduction checks all `2,400` classes cleanly). -/
theorem prop_9_12_ii_mod2400_kernel_cert :
    (List.range 48).all (fun q =>
      (List.range 50).all (fun r => verifyTwoRayPosClass (50 * q + r))) = true := by
  decide

private lemma verifyTwoRayPosClass_all (n0 : ℕ) (hlt : n0 < 2400) :
    verifyTwoRayPosClass n0 = true := by
  have hq : n0 / 50 < 48 := by omega
  have hr : n0 % 50 < 50 := Nat.mod_lt n0 (by decide)
  have heq : 50 * (n0 / 50) + n0 % 50 = n0 := Nat.div_add_mod n0 50
  have h1 := prop_9_12_ii_mod2400_kernel_cert
  rw [List.all_eq_true] at h1
  have h2 := h1 (n0 / 50) (List.mem_range.mpr hq)
  rw [List.all_eq_true] at h2
  have h3 := h2 (n0 % 50) (List.mem_range.mpr hr)
  rwa [heq] at h3

private lemma shift_120_pow4_congruences (c t0 y : ℕ) :
    let t := t0 + 120 * y
    (c * t ^ 4) % 32 = (c * (t0 % 32) ^ 4) % 32 ∧
    (c * t ^ 4) % 3 = (c * (t0 % 3) ^ 4) % 3 ∧
    (c * t ^ 4) % 5 = (c * (t0 % 5) ^ 4) % 5 ∧
    (c = 5 → (c * t ^ 4) % 25 = (c * (t0 % 25) ^ 4) % 25) := by
  dsimp only
  have h32 : (t0 + 120 * y) ^ 4 % 32 = (t0 % 32) ^ 4 % 32 := by
    have ht0 : t0 = 32 * (t0 / 32) + t0 % 32 := (Nat.div_add_mod t0 32).symm
    conv_lhs => rw [ht0]
    ring_nf
    omega
  have h3 : (t0 + 120 * y) ^ 4 % 3 = (t0 % 3) ^ 4 % 3 := by
    have ht0 : t0 = 3 * (t0 / 3) + t0 % 3 := (Nat.div_add_mod t0 3).symm
    conv_lhs => rw [ht0]
    ring_nf
    omega
  have h5 : (t0 + 120 * y) ^ 4 % 5 = (t0 % 5) ^ 4 % 5 := by
    have ht0 : t0 = 5 * (t0 / 5) + t0 % 5 := (Nat.div_add_mod t0 5).symm
    conv_lhs => rw [ht0]
    ring_nf
    omega
  refine ⟨by rw [Nat.mul_mod, h32, ← Nat.mul_mod],
    by rw [Nat.mul_mod, h3, ← Nat.mul_mod],
    by rw [Nat.mul_mod, h5, ← Nat.mul_mod], ?_⟩
  rintro rfl
  have ht0 : t0 = 25 * (t0 / 25) + t0 % 25 := (Nat.div_add_mod t0 25).symm
  conv_lhs => rw [ht0]
  ring_nf
  omega

private lemma sub_mod_eq_of_add {d s n M : ℕ} (hM : 0 < M) (hadd : d + s = n) :
    d % M = (n % M + M - s % M) % M := by
  have h1 : (d + s) % M = n % M := congrArg (· % M) hadd
  rw [Nat.add_mod] at h1
  have hd : d % M < M := Nat.mod_lt d hM
  have hs : s % M < M := Nat.mod_lt s hM
  have hn : n % M < M := Nat.mod_lt n hM
  rcases lt_or_ge (d % M + s % M) M with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h1
    have heq : n % M + M - s % M = M + d % M := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hd]
  · have hlt2 : d % M + s % M - M < M := by omega
    have hmod : (d % M + s % M) % M = d % M + s % M - M := by
      have hsub : d % M + s % M = M + (d % M + s % M - M) := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
    rw [hmod] at h1
    have heq : n % M + M - s % M = d % M := by omega
    rw [heq, Nat.mod_eq_of_lt hd]

private lemma mod32_two_pow_decomp {d r e : ℕ}
    (he : e = 0 ∨ e = 1 ∨ e = 3)
    (hdr : d % 32 = r)
    (hr : r % (2 ^ e) = 0 ∧ (r / (2 ^ e)) % 4 = 1) :
    d = 2 ^ e * (d / 2 ^ e) ∧ (d / 2 ^ e) % 4 = 1 := by
  rcases he with rfl | rfl | rfl <;> (norm_num at hr ⊢; omega)

/-- **Proposition 9.12(ii) (`prop:2ray-local`(ii), Explicit Form Across All `2,250` Classes)**:
For **every** `n ∈ ℕ` with `16 ∤ n`, `(c, t_0, e, ν_5) = twoRayPosSelect n` depends only on
`n mod 2400` and satisfies `c ∈ {2, 5}`, `t_0 ∈ [1, 120]`, `e ∈ {0, 1, 3}`, `ν_5 ∈ {0, 1}`
(with `ν_5 = 0` whenever `c ≠ 5` or `5 ∤ n`), and for **every** `y ∈ ℕ` with `t = t_0 + 120 y`
and `c t^4 ≤ n`:
* `n - c t^4 = 2^e u` with `u ≡ 1 (mod 4)`,
* `¬ 3 ∣ (n - c t^4)`, and
* `(ν_5 = 0 → ¬ 5 ∣ (n - c t^4)) ∧ (ν_5 = 1 → 5 ∣ (n - c t^4) ∧ ¬ 25 ∣ (n - c t^4))`. -/
theorem prop_9_12_ii_explicit (n : ℕ) (hn16 : ¬ 16 ∣ n) :
    let (c, t0, e, nu5) := twoRayPosSelect n
    twoRayPosSelect n = twoRayPosSelect (n % 2400) ∧
    c ∈ ({2, 5} : Finset ℕ) ∧
    t0 ∈ Finset.Icc 1 120 ∧
    e ∈ ({0, 1, 3} : Finset ℕ) ∧
    nu5 ∈ ({0, 1} : Finset ℕ) ∧
    ((c ≠ 5 ∨ ¬ 5 ∣ n) → nu5 = 0) ∧
    ∀ y : ℕ,
      let t := t0 + 120 * y
      c * t ^ 4 ≤ n →
        (∃ u : ℕ, n - c * t ^ 4 = 2 ^ e * u ∧ u % 4 = 1) ∧
        ¬ (3 ∣ (n - c * t ^ 4)) ∧
        (nu5 = 0 → ¬ (5 ∣ (n - c * t ^ 4))) ∧
        (nu5 = 1 → 5 ∣ (n - c * t ^ 4) ∧ ¬ (25 ∣ (n - c * t ^ 4))) := by
  have hper : twoRayPosSelect n = twoRayPosSelect (n % 2400) := by
    unfold twoRayPosSelect
    simp
  have hlt : n % 2400 < 2400 := Nat.mod_lt n (by decide)
  have hn0_16 : (n % 2400) % 16 ≠ 0 := by
    intro h0
    apply hn16
    rw [Nat.dvd_iff_mod_eq_zero]
    have : (n % 2400) % 16 = n % 16 := Nat.mod_mod_of_dvd n (by decide : 16 ∣ 2400)
    rwa [this] at h0
  have hv := verifyTwoRayPosClass_all (n % 2400) hlt
  unfold verifyTwoRayPosClass at hv
  have hif : ((n % 2400) % 16 == 0) = false := beq_false_of_ne hn0_16
  simp only [hif, Bool.false_eq_true, ↓reduceIte] at hv
  rw [hper]
  generalize hsel : twoRayPosSelect (n % 2400) = sel at hv ⊢
  rcases sel with ⟨c, t0, e, nu5⟩
  clear hsel hper
  dsimp only at hv ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨hc, ht0⟩, he⟩, hnu5⟩, hnu5_zero⟩, hd32⟩, hd3⟩, hd5_25⟩
  have hc_mem : c ∈ ({2, 5} : Finset ℕ) := by rcases hc with rfl | rfl <;> decide
  have ht0_mem : t0 ∈ Finset.Icc 1 120 := Finset.mem_Icc.mpr ht0
  have he_mem : e ∈ ({0, 1, 3} : Finset ℕ) := by rcases he with rfl | rfl | rfl <;> decide
  have hnu5_mem : nu5 ∈ ({0, 1} : Finset ℕ) := by rcases hnu5 with rfl | rfl <;> decide
  have hn_mod32 : (n % 2400) % 32 = n % 32 := Nat.mod_mod_of_dvd n (by decide : 32 ∣ 2400)
  have hn_mod3 : (n % 2400) % 3 = n % 3 := Nat.mod_mod_of_dvd n (by decide : 3 ∣ 2400)
  have hn_mod5 : (n % 2400) % 5 = n % 5 := Nat.mod_mod_of_dvd n (by decide : 5 ∣ 2400)
  have hn_mod25 : (n % 2400) % 25 = n % 25 := Nat.mod_mod_of_dvd n (by decide : 25 ∣ 2400)
  rw [hn_mod32] at hd32
  rw [hn_mod3] at hd3
  rw [hn_mod5] at hnu5_zero hd5_25
  rw [hn_mod25] at hd5_25
  refine ⟨rfl, hc_mem, ht0_mem, he_mem, hnu5_mem, ?_, ?_⟩
  · intro hcond
    apply hnu5_zero
    rcases hcond with hne5 | hnot5
    · exact Or.inl hne5
    · exact Or.inr (fun h0 => hnot5 (Nat.dvd_of_mod_eq_zero h0))
  · intro y hle
    have hadd : (n - c * (t0 + 120 * y) ^ 4) + c * (t0 + 120 * y) ^ 4 = n :=
      Nat.sub_add_cancel hle
    obtain ⟨hs32, hs3, hs5, hs25⟩ := shift_120_pow4_congruences c t0 y
    have hd_mod32 : (n - c * (t0 + 120 * y) ^ 4) % 32 =
        (n % 32 + 32 - (c * (t0 % 32) ^ 4) % 32) % 32 := by
      rw [sub_mod_eq_of_add (by decide : 0 < 32) hadd, hs32]
    have hd_mod3 : (n - c * (t0 + 120 * y) ^ 4) % 3 =
        (n % 3 + 3 - (c * (t0 % 3) ^ 4) % 3) % 3 := by
      rw [sub_mod_eq_of_add (by decide : 0 < 3) hadd, hs3]
    have hd_mod5 : (n - c * (t0 + 120 * y) ^ 4) % 5 =
        (n % 5 + 5 - (c * (t0 % 5) ^ 4) % 5) % 5 := by
      rw [sub_mod_eq_of_add (by decide : 0 < 5) hadd, hs5]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ⟨(n - c * (t0 + 120 * y) ^ 4) / 2 ^ e, mod32_two_pow_decomp he hd_mod32 hd32⟩
    · rw [Nat.dvd_iff_mod_eq_zero, hd_mod3]
      exact hd3
    · intro h0
      rw [Nat.dvd_iff_mod_eq_zero, hd_mod5]
      exact hd5_25.1 h0
    · intro h1
      obtain ⟨hc5, h25_5, h25_ne0⟩ := hd5_25.2 h1
      have hd_mod25 : (n - c * (t0 + 120 * y) ^ 4) % 25 =
          (n % 25 + 25 - (c * (t0 % 25) ^ 4) % 25) % 25 := by
        rw [sub_mod_eq_of_add (by decide : 0 < 25) hadd, hs25 hc5]
      constructor
      · rw [Nat.dvd_iff_mod_eq_zero]
        have hmod5_25 : (n - c * (t0 + 120 * y) ^ 4) % 5 =
            ((n - c * (t0 + 120 * y) ^ 4) % 25) % 5 :=
          (Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 25)).symm
        rw [hmod5_25, hd_mod25]
        exact h25_5
      · rw [Nat.dvd_iff_mod_eq_zero, hd_mod25]
        exact h25_ne0

/-- **Proposition 9.12(ii) (`prop:2ray-local`(ii), Existential Statement for `C_2^+ = {2, 5}`)**. -/
theorem prop_9_12_ii_two_ray_presieve (n : ℕ) (hn16 : ¬ 16 ∣ n) :
    ∃ c ∈ ({2, 5} : Finset ℕ), ∃ t0 ∈ Finset.Icc 1 120,
      ∃ e ∈ ({0, 1, 3} : Finset ℕ), ∃ nu5 ∈ ({0, 1} : Finset ℕ),
        ((c ≠ 5 ∨ ¬ 5 ∣ n) → nu5 = 0) ∧
        ∀ y : ℕ,
          let t := t0 + 120 * y
          c * t ^ 4 ≤ n →
            (∃ u : ℕ, n - c * t ^ 4 = 2 ^ e * u ∧ u % 4 = 1) ∧
            ¬ (3 ∣ (n - c * t ^ 4)) ∧
            (nu5 = 0 → ¬ (5 ∣ (n - c * t ^ 4))) ∧
            (nu5 = 1 → 5 ∣ (n - c * t ^ 4) ∧ ¬ (25 ∣ (n - c * t ^ 4))) := by
  have h := prop_9_12_ii_explicit n hn16
  rcases hsel : twoRayPosSelect n with ⟨c, t0, e, nu5⟩
  rw [hsel] at h
  exact ⟨c, h.2.1, t0, h.2.2.1, e, h.2.2.2.1, nu5, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-! ### Finite Dirichlet-Inverse Mollifier + `L^2` Chebyshev + Sign-Bootstrap (`Theorem 9.15`) -/

private lemma finset_chebyshev_sq {α : Type*} (A : Finset α) (f : α → ℝ) {δ V : ℝ}
    (hδ : 0 < δ) (hV : ∑ x ∈ A, (f x) ^ 2 ≤ V) :
    (((A.filter (fun x => δ < |f x|)).card : ℝ)) ≤ V / δ ^ 2 := by
  set E := A.filter (fun x => δ < |f x|)
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hpoint : ∀ x ∈ E, δ ^ 2 ≤ (f x) ^ 2 := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have habs : δ ≤ |f x| := hx.2.le
    calc
      δ ^ 2 ≤ |f x| ^ 2 := pow_le_pow_left₀ hδ.le habs 2
      _ = (f x) ^ 2 := sq_abs (f x)
  have hsum : (E.card : ℝ) * δ ^ 2 ≤ V := by
    calc
      (E.card : ℝ) * δ ^ 2 = ∑ _x ∈ E, δ ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ E, (f x) ^ 2 := Finset.sum_le_sum hpoint
      _ ≤ ∑ x ∈ A, (f x) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ A)
              (fun _ _ _ => sq_nonneg _)
      _ ≤ V := hV
  exact (le_div_iff₀ hδ2).mpr hsum

/-- **Theorem 9.15 (`thm:2ray-almostall`) Finite Dirichlet-Inverse Mollifier + `L^2` Chebyshev +
Non-Negativity Sign-Bootstrap Theorem**:
Given `R, S, M, R_rem : ℕ → ℝ` on a finite set `A : Finset ℕ` with:
* `∀ n ∈ A, 0 ≤ R n` (non-negativity of the smoothed representation count),
* `∀ n ∈ A, S n * M n = 1 + R_rem n` (Dirichlet-inverse mollifier identity),
* `∀ n ∈ A, |M n| ≤ B_log` (`0 < B_log`),
* `∑ n ∈ A, (R_rem n)^2 ≤ V_moll` (Dual Large Sieve mollifier remainder variance), and
* `∑ n ∈ A, (R n - C_main * S n)^2 ≤ V_circ` (`0 < C_main`, circle-method variance),
outside at most `4 * V_moll + (16 * B_log^2 / C_main^2) * V_circ` elements `n ∈ A`, one has
**both** `S n ≥ 1 / (2 * B_log) > 0` (the negative branch `S n ≤ -1 / (2 * B_log)` being
eliminated by `R n ≥ 0`) **and** `R n ≥ C_main / (4 * B_log) > 0`. -/
theorem thm_9_15_mollifier_sign_bootstrap
    (A : Finset ℕ) (R S M R_rem : ℕ → ℝ)
    {B_log C_main V_moll V_circ : ℝ}
    (hB_pos : 0 < B_log) (hC_pos : 0 < C_main)
    (hR_nonneg : ∀ n ∈ A, 0 ≤ R n)
    (hmoll_id : ∀ n ∈ A, S n * M n = 1 + R_rem n)
    (hM_bound : ∀ n ∈ A, |M n| ≤ B_log)
    (hV_moll : ∑ n ∈ A, (R_rem n) ^ 2 ≤ V_moll)
    (hV_circ : ∑ n ∈ A, (R n - C_main * S n) ^ 2 ≤ V_circ) :
    0 < 1 / (2 * B_log) ∧
    0 < C_main / (4 * B_log) ∧
    (((A.filter (fun n => ¬ (1 / (2 * B_log) ≤ S n ∧ C_main / (4 * B_log) ≤ R n))).card : ℝ) ≤
      4 * V_moll + (16 * B_log ^ 2 / C_main ^ 2) * V_circ) ∧
    (((A.filter (fun n => ¬ (0 < R n))).card : ℝ) ≤
      4 * V_moll + (16 * B_log ^ 2 / C_main ^ 2) * V_circ) := by
  have hS_lb_pos : 0 < 1 / (2 * B_log) := by positivity
  have hR_lb_pos : 0 < C_main / (4 * B_log) := by positivity
  set E1 := A.filter (fun n => (1 / 2 : ℝ) < |R_rem n|)
  set E2 := A.filter (fun n => C_main / (4 * B_log) < |R n - C_main * S n|)
  set Bad := A.filter (fun n => ¬ (1 / (2 * B_log) ≤ S n ∧ C_main / (4 * B_log) ≤ R n))
  have hE1 : (E1.card : ℝ) ≤ 4 * V_moll := by
    have h := finset_chebyshev_sq A R_rem (by norm_num : (0 : ℝ) < 1 / 2) hV_moll
    linarith [show V_moll / (1 / 2 : ℝ) ^ 2 = 4 * V_moll by ring]
  have hE2 : (E2.card : ℝ) ≤ (16 * B_log ^ 2 / C_main ^ 2) * V_circ := by
    have h := finset_chebyshev_sq A (fun n => R n - C_main * S n) hR_lb_pos hV_circ
    have heq : V_circ / (C_main / (4 * B_log)) ^ 2 = (16 * B_log ^ 2 / C_main ^ 2) * V_circ := by
      field_simp
      ring
    linarith
  have hBad_sub : Bad ⊆ E1 ∪ E2 := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rcases hn with ⟨hnA, hnot_good⟩
    by_contra hnot_union
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hnot_union
    push Not at hnot_union
    have hrem_le : |R_rem n| ≤ 1 / 2 := hnot_union.1 hnA
    have hcirc_le : |R n - C_main * S n| ≤ C_main / (4 * B_log) := hnot_union.2 hnA
    have hrem_lo : -(1 / 2 : ℝ) ≤ R_rem n := (abs_le.mp hrem_le).1
    have hprod_ge : (1 / 2 : ℝ) ≤ |S n| * B_log := by
      calc
        (1 / 2 : ℝ) ≤ 1 + R_rem n := by linarith
        _ = S n * M n := (hmoll_id n hnA).symm
        _ ≤ |S n * M n| := le_abs_self _
        _ = |S n| * |M n| := abs_mul (S n) (M n)
        _ ≤ |S n| * B_log := mul_le_mul_of_nonneg_left (hM_bound n hnA) (abs_nonneg _)
    have habsS_ge : 1 / (2 * B_log) ≤ |S n| := by
      rw [div_le_iff₀ (by linarith : 0 < 2 * B_log)]
      linarith
    have hcirc_bounds := abs_le.mp hcirc_le
    have hhalf_eq : C_main / (2 * B_log) = 2 * (C_main / (4 * B_log)) := by ring
    have hS_pos_branch : 1 / (2 * B_log) ≤ S n := by
      rcases le_or_gt 0 (S n) with hS0 | hS_neg
      · simpa [abs_of_nonneg hS0] using habsS_ge
      · exfalso
        have habs_eq : |S n| = -S n := abs_of_neg hS_neg
        rw [habs_eq] at habsS_ge
        have hCS_le : C_main * S n ≤ -(C_main / (2 * B_log)) := by
          have h1 : C_main * (1 / (2 * B_log)) ≤ C_main * (-S n) :=
            mul_le_mul_of_nonneg_left habsS_ge hC_pos.le
          have h2 : C_main * (1 / (2 * B_log)) = C_main / (2 * B_log) := by ring
          linarith
        have hR_upper : R n ≤ C_main * S n + C_main / (4 * B_log) := by
          linarith [hcirc_bounds.2]
        have hR_neg : R n < 0 := by
          linarith [hR_lb_pos, hhalf_eq]
        linarith [hR_nonneg n hnA]
    have hR_ge : C_main / (4 * B_log) ≤ R n := by
      have hCS_ge : C_main / (2 * B_log) ≤ C_main * S n := by
        have h1 : C_main * (1 / (2 * B_log)) ≤ C_main * S n :=
          mul_le_mul_of_nonneg_left hS_pos_branch hC_pos.le
        linarith [show C_main * (1 / (2 * B_log)) = C_main / (2 * B_log) by ring]
      linarith [hcirc_bounds.1, hhalf_eq]
    exact hnot_good ⟨hS_pos_branch, hR_ge⟩
  have hBad_card : (Bad.card : ℝ) ≤ 4 * V_moll + (16 * B_log ^ 2 / C_main ^ 2) * V_circ := by
    have hnat : Bad.card ≤ E1.card + E2.card :=
      le_trans (Finset.card_le_card hBad_sub) (Finset.card_union_le E1 E2)
    have hcast : (Bad.card : ℝ) ≤ (E1.card : ℝ) + (E2.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hZero_sub : A.filter (fun n => ¬ (0 < R n)) ⊆ Bad := by
    intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun hgood => hn.2 (lt_of_lt_of_le hR_lb_pos hgood.2)⟩
  have hZero_card : ((A.filter (fun n => ¬ (0 < R n))).card : ℝ) ≤ (Bad.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hZero_sub
  exact ⟨hS_lb_pos, hR_lb_pos, hBad_card, le_trans hZero_card hBad_card⟩

/-! ============================================================================================
## Section 4: `Corollary 1.8(i)–(iv)` (`cor:primes`) & `Proposition 9.7(i)–(iv)` (`prop:sparse-targets`)
============================================================================================ -/

/-- **Corollary 1.8 (`cor:primes`) Primes, Short Intervals `[N, N + H]`, and Progressions
`n ≡ a (mod q)` Exceptional-Set Transfer**:
From any all-`n` exceptional bound `∀ X, #{1 ≤ n ≤ X : ¬ IsSun24PosRep n} ≤ C * X^θ`:
1. At most `C * N^θ` primes `p ≤ N` fail `IsSun24PosRep p`;
2. At most `C * (N + H)^θ` integers (and primes) in `[N, N + H]` (`1 ≤ N`) fail `IsSun24PosRep`;
3. At most `C * N^θ` integers `1 ≤ n ≤ N` in any progression `n ≡ a (mod q)` fail `IsSun24PosRep`. -/
theorem cor_1_8_primes_intervals_progressions {C θ : ℝ}
    (hexc : ∀ X : ℕ,
      (((Finset.Icc 1 X).filter (fun n => ¬ IsSun24PosRep n)).card : ℝ) ≤ C * (X : ℝ) ^ θ) :
    (∀ N : ℕ,
      (((Finset.Icc 1 N).filter (fun p => p.Prime ∧ ¬ IsSun24PosRep p)).card : ℝ) ≤
        C * (N : ℝ) ^ θ) ∧
    (∀ N H : ℕ, 1 ≤ N →
      (((Finset.Icc N (N + H)).filter (fun n => ¬ IsSun24PosRep n)).card : ℝ) ≤
        C * ((N + H : ℕ) : ℝ) ^ θ ∧
      (((Finset.Icc N (N + H)).filter (fun p => p.Prime ∧ ¬ IsSun24PosRep p)).card : ℝ) ≤
        C * ((N + H : ℕ) : ℝ) ^ θ) ∧
    (∀ N a q : ℕ,
      (((Finset.Icc 1 N).filter (fun n => n % q = a % q ∧ ¬ IsSun24PosRep n)).card : ℝ) ≤
        C * (N : ℝ) ^ θ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N
    have hsub : (Finset.Icc 1 N).filter (fun p => p.Prime ∧ ¬ IsSun24PosRep p) ⊆
        (Finset.Icc 1 N).filter (fun n => ¬ IsSun24PosRep n) := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.2⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hexc N)
  · intro N H hN1
    have hsub1 : (Finset.Icc N (N + H)).filter (fun n => ¬ IsSun24PosRep n) ⊆
        (Finset.Icc 1 (N + H)).filter (fun n => ¬ IsSun24PosRep n) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨le_trans hN1 hn.1.1, hn.1.2⟩, hn.2⟩
    have hsub2 : (Finset.Icc N (N + H)).filter (fun p => p.Prime ∧ ¬ IsSun24PosRep p) ⊆
        (Finset.Icc N (N + H)).filter (fun n => ¬ IsSun24PosRep n) := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.2⟩
    have hb1 : (((Finset.Icc N (N + H)).filter (fun n => ¬ IsSun24PosRep n)).card : ℝ) ≤
        C * ((N + H : ℕ) : ℝ) ^ θ :=
      le_trans (by exact_mod_cast Finset.card_le_card hsub1) (hexc (N + H))
    exact ⟨hb1, le_trans (by exact_mod_cast Finset.card_le_card hsub2) hb1⟩
  · intro N a q
    have hsub : (Finset.Icc 1 N).filter (fun n => n % q = a % q ∧ ¬ IsSun24PosRep n) ⊆
        (Finset.Icc 1 N).filter (fun n => ¬ IsSun24PosRep n) := by
      intro n hn
      rw [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.2⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hexc N)

/-- Huxley short-interval & progression exponent compatibilities (`7 / 12 < 3 / 5` and
`(2 / 5 - δ) + (3 / 5 + δ / 2) = 1 - δ / 2 < 1` for `δ > 0`). -/
theorem cor_1_8_interval_progression_exponents {δ : ℝ} (hδ : 0 < δ) :
    (7 : ℝ) / 12 < 3 / 5 ∧
    (2 / 5 - δ) + (3 / 5 + δ / 2) = 1 - δ / 2 ∧
    1 - δ / 2 < 1 := by
  refine ⟨by norm_num, by ring, by linarith⟩

/-- **Corollary 1.8(i)–(ii) Thin-Shell Small-Square Transfer Theorem**:
Whenever `N - 2 * H ≤ q < N - H` and `x^2 + y^2 + z^2 + w^2 = N - q` with `x, y, z, w ≥ 1`,
each of `x, y, z, w` satisfies `0 < (x : ℝ) < Real.sqrt (2 * H)` (and in fact `x^2 + 3 ≤ 2 * H`). -/
theorem thin_shell_small_square_transfer {N H q x y z w : ℕ}
    (hlo : N - 2 * H ≤ q) (hhi : q < N - H)
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hz1 : 1 ≤ z) (hw1 : 1 ≤ w)
    (hsum : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = N - q) :
    (x : ℝ) < Real.sqrt (2 * (H : ℝ)) ∧
    (y : ℝ) < Real.sqrt (2 * (H : ℝ)) ∧
    (z : ℝ) < Real.sqrt (2 * (H : ℝ)) ∧
    (w : ℝ) < Real.sqrt (2 * (H : ℝ)) := by
  have hrem_le : N - q ≤ 2 * H := by omega
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have hy2 : 1 ≤ y ^ 2 := by nlinarith
  have hz2 : 1 ≤ z ^ 2 := by nlinarith
  have hw2 : 1 ≤ w ^ 2 := by nlinarith
  have hx_lt : (x : ℝ) ^ 2 < 2 * (H : ℝ) := by
    have : x ^ 2 < 2 * H := by omega
    exact_mod_cast this
  have hy_lt : (y : ℝ) ^ 2 < 2 * (H : ℝ) := by
    have : y ^ 2 < 2 * H := by omega
    exact_mod_cast this
  have hz_lt : (z : ℝ) ^ 2 < 2 * (H : ℝ) := by
    have : z ^ 2 < 2 * H := by omega
    exact_mod_cast this
  have hw_lt : (w : ℝ) ^ 2 < 2 * (H : ℝ) := by
    have : w ^ 2 < 2 * H := by omega
    exact_mod_cast this
  exact ⟨Real.lt_sqrt_of_sq_lt hx_lt, Real.lt_sqrt_of_sq_lt hy_lt,
    Real.lt_sqrt_of_sq_lt hz_lt, Real.lt_sqrt_of_sq_lt hw_lt⟩

/-- Thin-shell scale specialization at `(H : ℝ) ≤ (N : ℝ)^θ`: `√(2 H) ≤ √2 · N^{θ / 2}`. -/
theorem thin_shell_power_scale {N H : ℕ} {θ : ℝ}
    (hH_le : (H : ℝ) ≤ (N : ℝ) ^ θ) :
    Real.sqrt (2 * (H : ℝ)) ≤ Real.sqrt 2 * (N : ℝ) ^ (θ / 2) := by
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h1 : Real.sqrt (2 * (H : ℝ)) ≤ Real.sqrt (2 * (N : ℝ) ^ θ) :=
    Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt (2 * (N : ℝ) ^ θ) = Real.sqrt 2 * Real.sqrt ((N : ℝ) ^ θ) :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) ((N : ℝ) ^ θ)
  have h3 : Real.sqrt ((N : ℝ) ^ θ) = (N : ℝ) ^ (θ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0]
    ring_nf
  rw [h2, h3] at h1
  exact h1

/-- **Corollary 1.8(i)–(ii) BHP (`21/40 → 21/80`), Wu (`101/232 → 101/464 < 1/4`),
Iwaniec–Laborde (`9/20 → 9/40 < 1/4`), and Two-Prime-Squares (`61/80 → 61/160`) Instantiations**. -/
theorem cor_1_8_thin_shell_instantiations {N H q x y z w : ℕ}
    (hlo : N - 2 * H ≤ q) (hhi : q < N - H)
    (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hz1 : 1 ≤ z) (hw1 : 1 ≤ w)
    (hsum : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = N - q) :
    ((H : ℝ) ≤ (N : ℝ) ^ ((21 : ℝ) / 40) → (x : ℝ) < Real.sqrt 2 * (N : ℝ) ^ ((21 : ℝ) / 80)) ∧
    ((H : ℝ) ≤ (N : ℝ) ^ ((101 : ℝ) / 232) → (x : ℝ) < Real.sqrt 2 * (N : ℝ) ^ ((101 : ℝ) / 464)) ∧
    ((H : ℝ) ≤ (N : ℝ) ^ ((9 : ℝ) / 20) → (x : ℝ) < Real.sqrt 2 * (N : ℝ) ^ ((9 : ℝ) / 40)) ∧
    ((H : ℝ) ≤ (N : ℝ) ^ ((61 : ℝ) / 80) → (x : ℝ) < Real.sqrt 2 * (N : ℝ) ^ ((61 : ℝ) / 160)) ∧
    (101 : ℝ) / 464 < 1 / 4 ∧
    (9 : ℝ) / 40 < 1 / 4 := by
  have hx := (thin_shell_small_square_transfer hlo hhi hx1 hy1 hz1 hw1 hsum).1
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · intro hH
    have hs := thin_shell_power_scale hH
    rw [show ((21 : ℝ) / 40) / 2 = 21 / 80 by norm_num] at hs
    exact lt_of_lt_of_le hx hs
  · intro hH
    have hs := thin_shell_power_scale hH
    rw [show ((101 : ℝ) / 232) / 2 = 101 / 464 by norm_num] at hs
    exact lt_of_lt_of_le hx hs
  · intro hH
    have hs := thin_shell_power_scale hH
    rw [show ((9 : ℝ) / 20) / 2 = 9 / 40 by norm_num] at hs
    exact lt_of_lt_of_le hx hs
  · intro hH
    have hs := thin_shell_power_scale hH
    rw [show ((61 : ℝ) / 80) / 2 = 61 / 160 by norm_num] at hs
    exact lt_of_lt_of_le hx hs

/-! ### Piatetski-Shapiro Strict Monotonicity & Exceptional-Set Injection (`Proposition 9.7(i)`) -/

/-- For `c > 1` and `m ≥ 1`, `(m + 1)^c - m^c > 1`. -/
theorem rpow_succ_sub_gt_one {c : ℝ} (hc : 1 < c) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ c + 1 < ((m + 1 : ℕ) : ℝ) ^ c := by
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hinv_pos : (0 : ℝ) < 1 / (m : ℝ) := one_div_pos.mpr hm_pos
  have h1_lt : (1 : ℝ) < 1 + 1 / (m : ℝ) := by linarith
  have hexp_lt : 1 + 1 / (m : ℝ) < (1 + 1 / (m : ℝ)) ^ c := by
    have h := Real.rpow_lt_rpow_of_exponent_lt h1_lt hc
    rwa [Real.rpow_one] at h
  have hmc_pos : (0 : ℝ) < (m : ℝ) ^ c := Real.rpow_pos_of_pos hm_pos c
  have hmc_ge_m : (m : ℝ) ≤ (m : ℝ) ^ c := by
    have h := Real.rpow_le_rpow_of_exponent_le hm_ge1 hc.le
    rwa [Real.rpow_one] at h
  have hdiv_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ c * (1 / (m : ℝ)) := by
    rw [mul_one_div]
    exact ( one_le_div hm_pos ).mpr hmc_ge_m
  have hmul_eq : ((m + 1 : ℕ) : ℝ) ^ c = (m : ℝ) ^ c * (1 + 1 / (m : ℝ)) ^ c := by
    have hbase : ((m + 1 : ℕ) : ℝ) = (m : ℝ) * (1 + 1 / (m : ℝ)) := by
      push_cast
      field_simp
    rw [hbase, Real.mul_rpow hm_pos.le (by linarith)]
  calc
    (m : ℝ) ^ c + 1 ≤ (m : ℝ) ^ c + (m : ℝ) ^ c * (1 / (m : ℝ)) := by linarith
    _ = (m : ℝ) ^ c * (1 + 1 / (m : ℝ)) := by ring
    _ < (m : ℝ) ^ c * (1 + 1 / (m : ℝ)) ^ c := mul_lt_mul_of_pos_left hexp_lt hmc_pos
    _ = ((m + 1 : ℕ) : ℝ) ^ c := hmul_eq.symm

/-- **Proposition 9.7(i) (`prop:sparse-targets`(i)) Piatetski-Shapiro Strict Monotonicity**:
For every real `c > 1`, `m ↦ ⌊m^c⌋₊` is strictly increasing on `m ≥ 1`. -/
theorem piatetski_shapiro_strictMono {c : ℝ} (hc : 1 < c) {m1 m2 : ℕ}
    (hm1 : 1 ≤ m1) (hlt : m1 < m2) :
    ⌊(m1 : ℝ) ^ c⌋₊ < ⌊(m2 : ℝ) ^ c⌋₊ := by
  have hc0 : 0 ≤ c := by linarith
  have hstep : (⌊(m1 : ℝ) ^ c⌋₊ + 1 : ℕ) ≤ ⌊((m1 + 1 : ℕ) : ℝ) ^ c⌋₊ := by
    apply Nat.le_floor
    have hfl : ((⌊(m1 : ℝ) ^ c⌋₊ : ℕ) : ℝ) ≤ (m1 : ℝ) ^ c :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg m1) c)
    have hgap := rpow_succ_sub_gt_one hc hm1
    push_cast at hgap ⊢
    linarith
  have hm1_succ_le : m1 + 1 ≤ m2 := hlt
  have hrpow_mono : ((m1 + 1 : ℕ) : ℝ) ^ c ≤ (m2 : ℝ) ^ c :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm1_succ_le) hc0
  have hfloor_mono : ⌊((m1 + 1 : ℕ) : ℝ) ^ c⌋₊ ≤ ⌊(m2 : ℝ) ^ c⌋₊ :=
    Nat.floor_mono hrpow_mono
  omega

/-- **Proposition 9.7(i) (`prop:sparse-targets`(i)) Piatetski-Shapiro Exceptional-Set Injection
and `O(M^{c θ})` Bound**:
For `c > 1` and every `M ∈ ℕ`,
`#{1 ≤ m ≤ M : ¬ IsSun24PosRep ⌊m^c⌋₊} ≤ #{1 ≤ n ≤ ⌊M^c⌋₊ : ¬ IsSun24PosRep n}`
(and hence `≤ C * M^{c θ}` under any all-`n` bound `C * X^θ`, giving `o(M)` for `1 < c < 5 / 3`
at `θ = 3 / 5 + ε`). -/
theorem prop_9_7_i_piatetski_shapiro_bound {c : ℝ} (hc : 1 < c) (M : ℕ) :
    (((Finset.Icc 1 M).filter (fun (m : ℕ) => ¬ IsSun24PosRep ⌊(m : ℝ) ^ c⌋₊)).card) ≤
      (((Finset.Icc 1 ⌊(M : ℝ) ^ c⌋₊).filter (fun (n : ℕ) => ¬ IsSun24PosRep n)).card) := by
  set S := (Finset.Icc 1 M).filter (fun (m : ℕ) => ¬ IsSun24PosRep ⌊(m : ℝ) ^ c⌋₊)
  set T := (Finset.Icc 1 ⌊(M : ℝ) ^ c⌋₊).filter (fun (n : ℕ) => ¬ IsSun24PosRep n)
  let f : ℕ → ℕ := fun m => ⌊(m : ℝ) ^ c⌋₊
  have hmaps : Set.MapsTo f (↑S) (↑T) := by
    intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, S] at hm
    rcases hm with ⟨⟨hm1, hmM⟩, hbad⟩
    have hf1 : 1 ≤ f m := by
      apply Nat.le_floor
      have : (1 : ℝ) ≤ (m : ℝ) ^ c := Real.one_le_rpow (by exact_mod_cast hm1) (by linarith)
      exact_mod_cast this
    have hfM : f m ≤ ⌊(M : ℝ) ^ c⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hmM) (by linarith))
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, T]
    exact ⟨⟨hf1, hfM⟩, hbad⟩
  have hinj : Set.InjOn f (↑S) := by
    intro m1 hm1 m2 hm2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, S] at hm1 hm2
    rcases lt_trichotomy m1 m2 with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (piatetski_shapiro_strictMono hc hm1.1.1 hlt))
    · rfl
    · exact absurd heq.symm (ne_of_lt (piatetski_shapiro_strictMono hc hm2.1.1 hgt))
  exact Finset.card_le_card_of_injOn f hmaps hinj

theorem prop_9_7_i_piatetski_shapiro_power_bound {c C θ : ℝ}
    (hc : 1 < c) (hC : 0 ≤ C) (hθ : 0 < θ)
    (hexc : ∀ X : ℕ,
      (((Finset.Icc 1 X).filter (fun (n : ℕ) => ¬ IsSun24PosRep n)).card : ℝ) ≤ C * (X : ℝ) ^ θ)
    (M : ℕ) :
    (((Finset.Icc 1 M).filter (fun (m : ℕ) => ¬ IsSun24PosRep ⌊(m : ℝ) ^ c⌋₊)).card : ℝ) ≤
      C * (M : ℝ) ^ (c * θ) := by
  have hinj : (((Finset.Icc 1 M).filter (fun (m : ℕ) => ¬ IsSun24PosRep ⌊(m : ℝ) ^ c⌋₊)).card : ℝ) ≤
      (((Finset.Icc 1 ⌊(M : ℝ) ^ c⌋₊).filter (fun (n : ℕ) => ¬ IsSun24PosRep n)).card : ℝ) := by
    exact_mod_cast prop_9_7_i_piatetski_shapiro_bound hc M
  have hfl_le : ((⌊(M : ℝ) ^ c⌋₊ : ℕ) : ℝ) ≤ (M : ℝ) ^ c :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg M) c)
  have hrpow : ((⌊(M : ℝ) ^ c⌋₊ : ℕ) : ℝ) ^ θ ≤ (M : ℝ) ^ (c * θ) := by
    calc
      ((⌊(M : ℝ) ^ c⌋₊ : ℕ) : ℝ) ^ θ ≤ ((M : ℝ) ^ c) ^ θ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hfl_le hθ.le
      _ = (M : ℝ) ^ (c * θ) := (Real.rpow_mul (Nat.cast_nonneg M) c θ).symm
  exact le_trans hinj (le_trans (hexc _) (mul_le_mul_of_nonneg_left hrpow hC))

/-! ### General Cauchy–Schwarz Bad-Representation Bounds & Exact Exponent Certifications -/

/-- **General `Finset` Cauchy–Schwarz Bad-Representation Upper Bound (`Corollary 1.8(ii)–(iv)`)**:
Whenever `Bad ⊆ All`, `∑ m ∈ Bad, r m ≤ Real.sqrt ((Bad.card : ℝ) * ∑ m ∈ All, (r m)^2)`. -/
theorem bad_representation_cauchy_schwarz {α : Type*} {Bad All : Finset α}
    (hsub : Bad ⊆ All) (r : α → ℝ) :
    ∑ m ∈ Bad, r m ≤ Real.sqrt ((Bad.card : ℝ) * ∑ m ∈ All, (r m) ^ 2) := by
  rcases lt_or_ge (∑ m ∈ Bad, r m) 0 with hneg | hnonneg
  · exact le_trans hneg.le (Real.sqrt_nonneg _)
  · apply Real.le_sqrt_of_sq_le
    calc
      (∑ m ∈ Bad, r m) ^ 2 ≤ (Bad.card : ℝ) * ∑ m ∈ Bad, (r m) ^ 2 :=
            finset_sq_sum_le_card_mul_sum_sq Bad r
      _ ≤ (Bad.card : ℝ) * ∑ m ∈ All, (r m) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
              (Nat.cast_nonneg _)

/-- **Proposition 9.7(iii) Off-Diagonal Collision Bad-Representation Bound (`main.tex` line 2722)**:
Using `(r - 1_{r > 0})^2 ≤ r^2 - r` for natural counts `r : α → ℕ`, whenever `Bad ⊆ All`,
`∑ m ∈ Bad, (r m : ℝ) ≤ (Bad.card : ℝ) + Real.sqrt ((Bad.card : ℝ) * ∑ m ∈ All, ((r m : ℝ)^2 - (r m : ℝ)))`. -/
theorem bad_representation_off_diagonal_bound {α : Type*} {Bad All : Finset α}
    (hsub : Bad ⊆ All) (r : α → ℕ) :
    (∑ m ∈ Bad, (r m : ℝ)) ≤
      (Bad.card : ℝ) +
        Real.sqrt ((Bad.card : ℝ) * ∑ m ∈ All, ((r m : ℝ) ^ 2 - (r m : ℝ))) := by
  let g : α → ℝ := fun m => ((r m - (if r m = 0 then 0 else 1) : ℕ) : ℝ)
  have hsplit : ∀ m : α, (r m : ℝ) ≤ 1 + g m := by
    intro m
    dsimp only [g]
    rcases Nat.eq_zero_or_pos (r m) with h0 | hpos
    · simp [h0]
    · have hne : r m ≠ 0 := hpos.ne'
      simp only [hne, ↓reduceIte, Nat.cast_sub hpos, Nat.cast_one]
      linarith
  have hsq_le : ∀ m : α, (g m) ^ 2 ≤ (r m : ℝ) ^ 2 - (r m : ℝ) := by
    intro m
    dsimp only [g]
    rcases Nat.eq_zero_or_pos (r m) with h0 | hpos
    · simp [h0]
    · have hne : r m ≠ 0 := hpos.ne'
      simp only [hne, ↓reduceIte, Nat.cast_sub hpos, Nat.cast_one]
      have h1 : (1 : ℝ) ≤ (r m : ℝ) := by exact_mod_cast hpos
      nlinarith
  have hsum1 : (∑ m ∈ Bad, (r m : ℝ)) ≤ (Bad.card : ℝ) + ∑ m ∈ Bad, g m := by
    calc
      (∑ m ∈ Bad, (r m : ℝ)) ≤ ∑ m ∈ Bad, (1 + g m) :=
            Finset.sum_le_sum (fun m _ => hsplit m)
      _ = (Bad.card : ℝ) + ∑ m ∈ Bad, g m := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcs := bad_representation_cauchy_schwarz hsub g
  have hmono : Real.sqrt ((Bad.card : ℝ) * ∑ m ∈ Bad, (g m) ^ 2) ≤
      Real.sqrt ((Bad.card : ℝ) * ∑ m ∈ All, ((r m : ℝ) ^ 2 - (r m : ℝ))) := by
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc
      ∑ m ∈ Bad, (g m) ^ 2 ≤ ∑ m ∈ All, (g m) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ m ∈ All, ((r m : ℝ) ^ 2 - (r m : ℝ)) :=
            Finset.sum_le_sum (fun m _ => hsq_le m)
  have hcs' : ∑ m ∈ Bad, g m ≤
      Real.sqrt ((Bad.card : ℝ) * ∑ m ∈ All, ((r m : ℝ) ^ 2 - (r m : ℝ))) := by
    calc
      ∑ m ∈ Bad, g m ≤ Real.sqrt ((Bad.card : ℝ) * ∑ m ∈ All, (g m) ^ 2) := hcs
      _ ≤ Real.sqrt ((Bad.card : ℝ) * ∑ m ∈ All, ((r m : ℝ) ^ 2 - (r m : ℝ))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum (fun m _ => hsq_le m)) (Nat.cast_nonneg _))
  linarith

/-- **Corollary 1.8(ii) & Proposition 9.7(iii) Exact Range Certification (`2 ≤ k ≤ 9`)**:
For `2 ≤ k : ℕ`, `(3 / 5 : ℝ) < 1 / 2 + 1 / k` holds if and only if `k ≤ 9`; moreover, at `k = 2`
the Cauchy–Schwarz exponent `(3 / 5 + 1) / 2 = 4 / 5 < 1`, for `3 ≤ k ≤ 9` one has
`max (3 / 5) (2 / k) < 1 / 2 + 1 / k`, and for two prime cubes `p_1^3 + p_2^3` one has
`(3 / 5 + 2 / 3) / 2 = 19 / 30 < 2 / 3`. -/
theorem cor_1_8_ii_exponent_certifications :
    (∀ k : ℕ, 2 ≤ k → (((3 : ℝ) / 5 < 1 / 2 + 1 / (k : ℝ)) ↔ k ≤ 9)) ∧
    ((3 : ℝ) / 5 + 1) / 2 = 4 / 5 ∧ (4 : ℝ) / 5 < 1 ∧
    (∀ k : ℕ, 3 ≤ k → k ≤ 9 → max ((3 : ℝ) / 5) (2 / (k : ℝ)) < 1 / 2 + 1 / (k : ℝ)) ∧
    ((3 : ℝ) / 5 + 2 / 3) / 2 = 19 / 30 ∧ (19 : ℝ) / 30 < 2 / 3 := by
  refine ⟨?_, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  · intro k hk2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    constructor
    · intro h
      have h10 : (k : ℝ) < 10 := by
        have hsub : (1 : ℝ) / 10 < 1 / (k : ℝ) := by linarith
        rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 10) hk_pos] at hsub
        linarith
      have hnat : k < 10 := by exact_mod_cast h10
      omega
    · intro hk9
      have h10 : (k : ℝ) < 10 := by exact_mod_cast (show k < 10 by omega)
      have hsub : (1 : ℝ) / 10 < 1 / (k : ℝ) := by
        rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 10) hk_pos]
        linarith
      linarith
  · intro k hk3 hk9
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [max_lt_iff]
    constructor
    · have h10 : (k : ℝ) < 10 := by exact_mod_cast (show k < 10 by omega)
      have hsub : (1 : ℝ) / 10 < 1 / (k : ℝ) := by
        rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 10) hk_pos]
        linarith
      linarith
    · have h2 : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (show 2 < k by omega)
      have hsub : 1 / (k : ℝ) < (1 : ℝ) / 2 := by
        rw [div_lt_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have htwo : (2 : ℝ) / (k : ℝ) = 1 / (k : ℝ) + 1 / (k : ℝ) := by ring
      linarith

/-- **Corollary 1.8(iii)–(iv) Three-Prime (`σ > 18 / 25`), Biquadrate (`59 / 80 < 3 / 4`),
and Four-Prime (`σ_4 > 4 / 5`) Exponent Certifications**. -/
theorem cor_1_8_iii_three_and_four_prime_exponents (σ σ4 : ℝ) :
    (((3 : ℝ) / 5 + (7 / 6) * σ) / 2 < σ ↔ (18 : ℝ) / 25 < σ) ∧
    (18 : ℝ) / 25 < (1 : ℝ) / 4 + 1 / 4 + 1 / 4 ∧
    ((3 : ℝ) / 5 + 7 / 8) / 2 = 59 / 80 ∧ (59 : ℝ) / 80 < 3 / 4 ∧
    (((3 : ℝ) / 5 + (5 / 4) * σ4) / 2 < σ4 ↔ (4 : ℝ) / 5 < σ4) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

/-- **Corollary 1.8(iv) BDG Waring–Goldbach–Sun `j = 1` Interpolation Equivalence**:
For every integer `k ≥ 2` and `s ∈ ℕ`, with `s_2 = k (k + 1) / 2` and
`Δ_1(s, k) = 1 + (k - 1)(s - 1) / (s_2 - 1)`, one has `Δ_1(s, k) = 1 + 2 (s - 1) / (k + 2)` and
`(3 / 5) k < Δ_1(s, k)` (equivalently `(3 / 5 + (2 s - Δ_1(s, k)) / k) / 2 < s / k`)
if and only if `s ≥ ⌊(3 k^2 + k) / 10⌋ + 1`. -/
theorem cor_1_8_iv_bdg_waring_goldbach_sun_iff {k s : ℕ} (hk : 2 ≤ k) :
    let Δ1 : ℝ := 1 + ((k : ℝ) - 1) * ((s : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) + 1) / 2 - 1)
    Δ1 = 1 + 2 * ((s : ℝ) - 1) / ((k : ℝ) + 2) ∧
    (((3 : ℝ) / 5 * (k : ℝ) < Δ1) ↔ (3 * k ^ 2 + k) / 10 + 1 ≤ s) ∧
    ((((3 : ℝ) / 5 + (2 * (s : ℝ) - Δ1) / (k : ℝ)) / 2 < (s : ℝ) / (k : ℝ)) ↔
      (3 * k ^ 2 + k) / 10 + 1 ≤ s) := by
  dsimp only
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hden_eq : (k : ℝ) * ((k : ℝ) + 1) / 2 - 1 = ((k : ℝ) - 1) * ((k : ℝ) + 2) / 2 := by ring
  have hsimp :
      (1 : ℝ) + ((k : ℝ) - 1) * ((s : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) + 1) / 2 - 1) =
        1 + 2 * ((s : ℝ) - 1) / ((k : ℝ) + 2) := by
    rw [hden_eq]
    field_simp
  have hlin_iff :
      ((3 : ℝ) / 5 * (k : ℝ) < 1 + 2 * ((s : ℝ) - 1) / ((k : ℝ) + 2)) ↔
        3 * k ^ 2 + k < 10 * s := by
    have h1 :
        ((3 : ℝ) / 5 * (k : ℝ) < 1 + 2 * ((s : ℝ) - 1) / ((k : ℝ) + 2)) ↔
          3 * (k : ℝ) ^ 2 + (k : ℝ) < 10 * (s : ℝ) := by
      rw [show (1 : ℝ) + 2 * ((s : ℝ) - 1) / ((k : ℝ) + 2) =
        ((k : ℝ) + 2 * (s : ℝ)) / ((k : ℝ) + 2) by field_simp; ring]
      rw [lt_div_iff₀ hk2_pos]
      constructor <;> intro h <;> nlinarith
    rw [h1]
    exact_mod_cast Iff.rfl
  have hnat_iff : 3 * k ^ 2 + k < 10 * s ↔ (3 * k ^ 2 + k) / 10 + 1 ≤ s := by
    omega
  have hcs_iff :
      (((3 : ℝ) / 5 + (2 * (s : ℝ) - (1 + 2 * ((s : ℝ) - 1) / ((k : ℝ) + 2))) / (k : ℝ)) / 2 <
        (s : ℝ) / (k : ℝ)) ↔
      ((3 : ℝ) / 5 * (k : ℝ) < 1 + 2 * ((s : ℝ) - 1) / ((k : ℝ) + 2)) := by
    set Δ : ℝ := 1 + 2 * ((s : ℝ) - 1) / ((k : ℝ) + 2)
    have hrew : ((3 : ℝ) / 5 + (2 * (s : ℝ) - Δ) / (k : ℝ)) / 2 < (s : ℝ) / (k : ℝ) ↔
        (3 : ℝ) / 5 < Δ / (k : ℝ) := by
      rw [sub_div, mul_div_assoc]
      constructor <;> intro h <;> linarith
    rw [hrew, lt_div_iff₀ hk_pos]
  rw [hsimp]
  exact ⟨rfl, hlin_iff.trans hnat_iff, hcs_iff.trans (hlin_iff.trans hnat_iff)⟩

/-! ============================================================================================
## Section 5: `Theorem 1.6(i)–(ii)` (`thm:P2`) & `Theorem 1.9(i)–(iii)` (`thm:cond`) Complete
Sieve and Critical-Level Bridges to `Conjecture 1.1` (`∀ n : ℕ, IsSun24Rep n`)
============================================================================================ -/

/-! ### Arithmetic Parity Core Helpers -/

private lemma bp_odd_mod_four_eq_one_of_no_p3 :
    ∀ m : ℕ, m % 2 = 1 → (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p ∣ m)) → m % 4 = 1 := by
  intro m
  induction m using Nat.recOnMul with
  | zero => intro h; omega
  | one => intros; rfl
  | prime p hp =>
      intro hodd hno
      have hne3 : p % 4 ≠ 3 := fun h3 => hno p hp h3 dvd_rfl
      omega
  | mul a b iha ihb =>
      intro hodd hno
      have ha_odd : a % 2 = 1 := by
        by_contra hev
        have ha2 : a = 2 * (a / 2) := by omega
        have : (a * b) % 2 = 0 := by rw [ha2, mul_assoc]; omega
        omega
      have hb_odd : b % 2 = 1 := by
        by_contra hev
        have hb2 : b = 2 * (b / 2) := by omega
        have : (a * b) % 2 = 0 := by rw [hb2]; ring_nf; omega
        omega
      have ha1 := iha ha_odd (fun p hp h3 hpa => hno p hp h3 (dvd_mul_of_dvd_left hpa b))
      have hb1 := ihb hb_odd (fun p hp h3 hpb => hno p hp h3 (dvd_mul_of_dvd_right hpb a))
      rw [Nat.mul_mod, ha1, hb1]

private lemma bp_isSumTwoSquares_of_no_p3 :
    ∀ m : ℕ, 1 ≤ m → (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p ∣ m)) → IsSumTwoSquares m := by
  intro m
  induction m using Nat.recOnMul with
  | zero => intro h; omega
  | one => intros; exact ⟨1, 0, by norm_num⟩
  | prime p hp =>
      intro _ hno
      have : Fact p.Prime := ⟨hp⟩
      have hne3 : p % 4 ≠ 3 := fun h3 => hno p hp h3 dvd_rfl
      obtain ⟨z, w, hzw⟩ := Nat.Prime.sq_add_sq (p := p) hne3
      exact ⟨z, w, hzw⟩
  | mul a b iha ihb =>
      intro hpos hno
      have ha_pos : 1 ≤ a := by
        rcases Nat.eq_zero_or_pos a with rfl | h
        · simp at hpos
        · exact h
      have hb_pos : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with rfl | h
        · simp at hpos
        · exact h
      obtain ⟨x, y, hxy⟩ := iha ha_pos (fun p hp h3 hpa => hno p hp h3 (dvd_mul_of_dvd_left hpa b))
      obtain ⟨u, v, huv⟩ := ihb hb_pos (fun p hp h3 hpb => hno p hp h3 (dvd_mul_of_dvd_right hpb a))
      obtain ⟨r, s, hrs⟩ := Nat.sq_add_sq_mul hxy.symm huv.symm
      exact ⟨r, s, hrs.symm⟩

private lemma isSumTwoSquares_mul {a b : ℕ} (ha : IsSumTwoSquares a) (hb : IsSumTwoSquares b) :
    IsSumTwoSquares (a * b) := by
  rcases ha with ⟨x, y, hxy⟩
  rcases hb with ⟨u, v, huv⟩
  obtain ⟨r, s, hrs⟩ := Nat.sq_add_sq_mul hxy.symm huv.symm
  exact ⟨r, s, hrs.symm⟩

private lemma isSumTwoSquares_sq (d : ℕ) : IsSumTwoSquares (d ^ 2) :=
  ⟨d, 0, by ring⟩

/-! ### 5A. Unconditional Chen-Type `P_2` Arithmetic Structure (`Theorem 1.6(i)`) -/

/-- **Theorem 1.6(i) (`thm:P2`(i)) Unconditional Chen-Type `P_2` Structure Theorem (`u < p^4` form)**:
For any `m = 2^e * u` with `u % 4 = 1` such that every prime `p ≡ 3 (mod 4)` dividing `u` satisfies
`u < p^4` (in particular whenever `u < n` and `p > n^{1/4}` or `p > n^{1/3}`), **either**:
(a) `m` is a sum of two squares (`IsSumTwoSquares m`), **or**
(b) `m = k * p * q` where `IsSumTwoSquares k` (`k = m / (p * q)`) and `p < q` are distinct primes
    with `p % 4 = 3`, `q % 4 = 3`, `p ∣ u`, `q ∣ u`, and multiplicity `1` (`¬ p^2 ∣ u`, `¬ q^2 ∣ u`). -/
theorem thm_1_6_i_chen_P2_structure {e u : ℕ}
    (hu_mod4 : u % 4 = 1)
    (hsifted : ∀ p : ℕ, p.Prime → p % 4 = 3 → p ∣ u → u < p ^ 4) :
    IsSumTwoSquares (2 ^ e * u) ∨
      ∃ k p q : ℕ,
        IsSumTwoSquares k ∧
        p.Prime ∧ q.Prime ∧ p < q ∧
        p % 4 = 3 ∧ q % 4 = 3 ∧
        p ∣ u ∧ q ∣ u ∧ ¬ (p ^ 2 ∣ u) ∧ ¬ (q ^ 2 ∣ u) ∧
        2 ^ e * u = k * p * q := by
  have hu_pos : 1 ≤ u := by omega
  have hu_odd : u % 2 = 1 := by omega
  by_cases hex_p3 : ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ u
  · by_cases hsq_p3 : ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ^ 2 ∣ u
    · left
      rcases hsq_p3 with ⟨p, hp, hp3, k, hk⟩
      have hk_pos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · simp [hk] at hu_pos
        · exact h
      have hk_no_p3 : ∀ q : ℕ, q.Prime → q % 4 = 3 → ¬ (q ∣ k) := by
        intro q hq hq3 ⟨m1, hm1⟩
        have hu_eq : u = p ^ 2 * q * m1 := by rw [hk, hm1]; ring
        have hm1_pos : 1 ≤ m1 := by
          rcases Nat.eq_zero_or_pos m1 with rfl | h
          · simp [hu_eq] at hu_pos
          · exact h
        have hm1_odd : m1 % 2 = 1 := by
          by_contra hev
          have hm1_2 : m1 = 2 * (m1 / 2) := by omega
          have : u % 2 = 0 := by rw [hu_eq, hm1_2]; ring_nf; omega
          omega
        have hpu : p ∣ u := ⟨p * k, by rw [hk]; ring⟩
        have hqu : q ∣ u := ⟨p ^ 2 * m1, by rw [hu_eq]; ring⟩
        have hu_lt_p4 := hsifted p hp hp3 hpu
        have hu_lt_q4 := hsifted q hq hq3 hqu
        have hm1_lt_pq : m1 < p ∧ m1 < q := by
          rcases le_or_gt p q with hpq | hqp
          · have hm1_lt_p : m1 < p := by
              by_contra hge
              have h1 : p ^ 2 * p ≤ p ^ 2 * q := Nat.mul_le_mul_left (p ^ 2) hpq
              have h2 : (p ^ 2 * p) * p ≤ (p ^ 2 * q) * m1 := Nat.mul_le_mul h1 (by omega)
              have h3 : p ^ 4 ≤ u := by rw [hu_eq]; linarith [show p ^ 2 * p * p = p ^ 4 by ring]
              omega
            exact ⟨hm1_lt_p, lt_of_lt_of_le hm1_lt_p hpq⟩
          · have hm1_lt_q : m1 < q := by
              by_contra hge
              have h1 : q ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hqp.le 2
              have h2 : q ^ 2 * q ≤ p ^ 2 * q := Nat.mul_le_mul_right q h1
              have h3 : (q ^ 2 * q) * q ≤ (p ^ 2 * q) * m1 := Nat.mul_le_mul h2 (by omega)
              have h4 : q ^ 4 ≤ u := by rw [hu_eq]; linarith [show q ^ 2 * q * q = q ^ 4 by ring]
              omega
            exact ⟨lt_trans hm1_lt_q hqp, hm1_lt_q⟩
        have hm1_no_p3 : ∀ r : ℕ, r.Prime → r % 4 = 3 → ¬ (r ∣ m1) := by
          intro r hr hr3 hrm1
          have hr_le_m1 : r ≤ m1 := Nat.le_of_dvd hm1_pos hrm1
          have hru : r ∣ u := by rw [hu_eq]; exact dvd_mul_of_dvd_right hrm1 (p ^ 2 * q)
          have hu_lt_r4 := hsifted r hr hr3 hru
          have hr2_le : r ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (le_of_lt (lt_of_le_of_lt hr_le_m1 hm1_lt_pq.1)) 2
          have hr3_le : r ^ 2 * r ≤ p ^ 2 * q := Nat.mul_le_mul hr2_le (le_of_lt (lt_of_le_of_lt hr_le_m1 hm1_lt_pq.2))
          have hr4_le : (r ^ 2 * r) * r ≤ (p ^ 2 * q) * m1 := Nat.mul_le_mul hr3_le hr_le_m1
          have : r ^ 4 ≤ u := by rw [hu_eq]; linarith [show r ^ 2 * r * r = r ^ 4 by ring]
          omega
        have hm1_mod4 : m1 % 4 = 1 := bp_odd_mod_four_eq_one_of_no_p3 m1 hm1_odd hm1_no_p3
        have hp2_mod4 : (p ^ 2) % 4 = 1 := by
          have hp_odd : p = 2 * (p / 2) + 1 := by omega
          rw [hp_odd]; ring_nf; omega
        have hu_mod4' : u % 4 = 3 := by
          rw [hu_eq, Nat.mul_mod, Nat.mul_mod (p ^ 2) q, hp2_mod4, hq3, hm1_mod4]
        omega
      have hk_sum : IsSumTwoSquares k := bp_isSumTwoSquares_of_no_p3 k hk_pos hk_no_p3
      have hu_sum : IsSumTwoSquares u := by
        rw [hk]
        exact isSumTwoSquares_mul (isSumTwoSquares_sq p) hk_sum
      exact isSumTwoSquares_mul (two_pow_sum_two_sq e) hu_sum
    · right
      rcases hex_p3 with ⟨p1, hp1, hp1_3, k0, hk0⟩
      have hk0_pos : 1 ≤ k0 := by
        rcases Nat.eq_zero_or_pos k0 with rfl | h
        · simp [hk0] at hu_pos
        · exact h
      have hk0_odd : k0 % 2 = 1 := by
        by_contra hev
        have hk0_2 : k0 = 2 * (k0 / 2) := by omega
        have : u % 2 = 0 := by rw [hk0, hk0_2]; ring_nf; omega
        omega
      have hex_p2 : ∃ p2 : ℕ, p2.Prime ∧ p2 % 4 = 3 ∧ p2 ∣ k0 := by
        by_contra hnone
        have hk0_mod4 : k0 % 4 = 1 :=
          bp_odd_mod_four_eq_one_of_no_p3 k0 hk0_odd (fun q hq hq3 hqk => hnone ⟨q, hq, hq3, hqk⟩)
        have hu_mod4' : u % 4 = 3 := by rw [hk0, Nat.mul_mod, hp1_3, hk0_mod4]
        omega
      rcases hex_p2 with ⟨p2, hp2, hp2_3, k1, hk1⟩
      have hu_eq0 : u = p1 * p2 * k1 := by rw [hk0, hk1]; ring
      have hp1_ne_p2 : p1 ≠ p2 := by
        rintro rfl
        exact hsq_p3 ⟨p1, hp1, hp1_3, k1, by rw [hu_eq0]; ring⟩
      obtain ⟨p, q, hp, hq, hpltq, hp3, hq3, hu_eq⟩ :
          ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p % 4 = 3 ∧ q % 4 = 3 ∧ u = p * q * k1 := by
        rcases lt_or_gt_of_ne hp1_ne_p2 with hlt | hgt
        · exact ⟨p1, p2, hp1, hp2, hlt, hp1_3, hp2_3, hu_eq0⟩
        · exact ⟨p2, p1, hp2, hp1, hgt, hp2_3, hp1_3, by rw [hu_eq0]; ring⟩
      have hk1_pos : 1 ≤ k1 := by
        rcases Nat.eq_zero_or_pos k1 with rfl | h
        · simp [hu_eq] at hu_pos
        · exact h
      have hk1_no_p3 : ∀ r : ℕ, r.Prime → r % 4 = 3 → ¬ (r ∣ k1) := by
        intro r hr hr3 ⟨m1, hm1⟩
        have hu_eq_r : u = p * q * r * m1 := by rw [hu_eq, hm1]; ring
        have hm1_pos : 1 ≤ m1 := by
          rcases Nat.eq_zero_or_pos m1 with rfl | h
          · simp [hu_eq_r] at hu_pos
          · exact h
        have hm1_odd : m1 % 2 = 1 := by
          by_contra hev
          have hm1_2 : m1 = 2 * (m1 / 2) := by omega
          have : u % 2 = 0 := by rw [hu_eq_r, hm1_2]; ring_nf; omega
          omega
        have hr_ne_p : r ≠ p := by
          rintro rfl
          exact hsq_p3 ⟨r, hr, hr3, q * m1, by rw [hu_eq_r]; ring⟩
        have hr_ne_q : r ≠ q := by
          rintro rfl
          exact hsq_p3 ⟨r, hr, hr3, p * m1, by rw [hu_eq_r]; ring⟩
        set p0 := min p r
        have hp0_spec : p0.Prime ∧ p0 % 4 = 3 ∧ p0 ∣ u ∧ p0 ^ 3 ≤ p * q * r := by
          rcases lt_or_gt_of_ne hr_ne_p with hrp | hpr
          · have hp0_eq : p0 = r := min_eq_right hrp.le
            rw [hp0_eq]
            have hrq : r < q := lt_trans hrp hpltq
            refine ⟨hr, hr3, ⟨p * q * m1, by rw [hu_eq_r]; ring⟩, ?_⟩
            calc
              r ^ 3 = r * r * r := by ring
              _ ≤ p * q * r := Nat.mul_le_mul_right r (Nat.mul_le_mul hrp.le hrq.le)
          · have hp0_eq : p0 = p := min_eq_left hpr.le
            rw [hp0_eq]
            refine ⟨hp, hp3, ⟨q * r * m1, by rw [hu_eq_r]; ring⟩, ?_⟩
            calc
              p ^ 3 = p * p * p := by ring
              _ ≤ p * q * r := Nat.mul_le_mul (Nat.mul_le_mul_left p hpltq.le) hpr.le
        have hm1_lt_p0 : m1 < p0 := by
          by_contra hge
          have h1 : p0 ^ 3 * p0 ≤ (p * q * r) * m1 :=
            Nat.mul_le_mul hp0_spec.2.2.2 (by omega)
          have h2 : p0 ^ 4 ≤ u := by
            rw [hu_eq_r]; linarith [show p0 ^ 3 * p0 = p0 ^ 4 by ring]
          have hlt4 := hsifted p0 hp0_spec.1 hp0_spec.2.1 hp0_spec.2.2.1
          omega
        have hm1_no_p3 : ∀ s : ℕ, s.Prime → s % 4 = 3 → ¬ (s ∣ m1) := by
          intro s hs hs3 hsm1
          have hs_le_m1 : s ≤ m1 := Nat.le_of_dvd hm1_pos hsm1
          have hs_le_p0 : s ≤ p0 := le_of_lt (lt_of_le_of_lt hs_le_m1 hm1_lt_p0)
          have hsu : s ∣ u := by rw [hu_eq_r]; exact dvd_mul_of_dvd_right hsm1 (p * q * r)
          have hs3_le : s ^ 3 ≤ p * q * r :=
            le_trans (Nat.pow_le_pow_left hs_le_p0 3) hp0_spec.2.2.2
          have hs4_le : s ^ 3 * s ≤ (p * q * r) * m1 := Nat.mul_le_mul hs3_le hs_le_m1
          have h1 : s ^ 4 ≤ u := by rw [hu_eq_r]; linarith [show s ^ 3 * s = s ^ 4 by ring]
          have h2 := hsifted s hs hs3 hsu
          omega
        have hm1_mod4 : m1 % 4 = 1 := bp_odd_mod_four_eq_one_of_no_p3 m1 hm1_odd hm1_no_p3
        have hu_mod4' : u % 4 = 3 := by
          rw [hu_eq_r, Nat.mul_mod, Nat.mul_mod (p * q) r, Nat.mul_mod p q,
            hp3, hq3, hr3, hm1_mod4]
        omega
      have hk1_sum : IsSumTwoSquares k1 := bp_isSumTwoSquares_of_no_p3 k1 hk1_pos hk1_no_p3
      refine ⟨2 ^ e * k1, p, q, isSumTwoSquares_mul (two_pow_sum_two_sq e) hk1_sum,
        hp, hq, hpltq, hp3, hq3,
        ⟨q * k1, by rw [hu_eq]; ring⟩,
        ⟨p * k1, by rw [hu_eq]; ring⟩,
        fun hp2u => hsq_p3 ⟨p, hp, hp3, hp2u⟩,
        fun hq2u => hsq_p3 ⟨q, hq, hq3, hq2u⟩,
        by rw [hu_eq]; ring⟩
  · left
    push Not at hex_p3
    exact isSumTwoSquares_mul (two_pow_sum_two_sq e)
      (bp_isSumTwoSquares_of_no_p3 u hu_pos hex_p3)

/-- **Theorem 1.6(i) Cube-Cutoff Corollary (`u < p^3` / `p > n^{1/3}`)**:
Immediate specialization of `thm_1_6_i_chen_P2_structure` whenever `u < p^3`. -/
theorem thm_1_6_i_chen_P2_structure_cube {e u : ℕ}
    (hu_mod4 : u % 4 = 1)
    (hsifted3 : ∀ p : ℕ, p.Prime → p % 4 = 3 → p ∣ u → u < p ^ 3) :
    IsSumTwoSquares (2 ^ e * u) ∨
      ∃ k p q : ℕ,
        IsSumTwoSquares k ∧
        p.Prime ∧ q.Prime ∧ p < q ∧
        p % 4 = 3 ∧ q % 4 = 3 ∧
        p ∣ u ∧ q ∣ u ∧ ¬ (p ^ 2 ∣ u) ∧ ¬ (q ^ 2 ∣ u) ∧
        2 ^ e * u = k * p * q := by
  refine thm_1_6_i_chen_P2_structure hu_mod4 (fun p hp hp3 hpu => ?_)
  have hlt3 := hsifted3 p hp hp3 hpu
  have hp1 : 1 ≤ p := hp.pos
  have hp3_le_p4 : p ^ 3 ≤ p ^ 4 := by
    calc
      p ^ 3 = p ^ 3 * 1 := (mul_one _).symm
      _ ≤ p ^ 3 * p := Nat.mul_le_mul_left (p ^ 3) hp1
      _ = p ^ 4 := by ring
  omega

/-! ### 5B. Richert Weighted-Sieve `Ω(u) ≤ 4` Deduction & Cutoff Certification (`Theorem 1.6(ii)`) -/

private noncomputable def richertTerm (z2 : ℝ) (p : ℕ) : ℝ :=
  1 - Real.log (p : ℝ) / Real.log z2

private lemma list_sum_one_sub_log_div {z2 : ℝ} :
    ∀ (L : List ℕ), (∀ p ∈ L, 0 < p) →
      (L.map (richertTerm z2)).sum =
        (L.length : ℝ) - Real.log (L.prod : ℝ) / Real.log z2
  | [], _ => by simp
  | p :: tl, hpos => by
      have hp_pos : 0 < p := hpos p (List.mem_cons_self ..)
      have htl_pos : ∀ q ∈ tl, 0 < q := fun q hq => hpos q (List.mem_cons_of_mem p hq)
      have htl_prod_pos : 0 < tl.prod := List.prod_pos htl_pos
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
      have htl_ne : (tl.prod : ℝ) ≠ 0 := by exact_mod_cast htl_prod_pos.ne'
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.prod_cons, Nat.cast_add,
        Nat.cast_one, Nat.cast_mul]
      rw [list_sum_one_sub_log_div tl htl_pos, Real.log_mul hp_ne htl_ne]
      unfold richertTerm
      ring

private lemma list_sum_le_filter_pos {α : Type*} (p : α → Bool) (f : α → ℝ) :
    ∀ (L : List α), (∀ x ∈ L, p x = false → f x ≤ 0) →
      (L.map f).sum ≤ ((L.filter p).map f).sum
  | [], _ => by simp
  | x :: tl, hnonpos => by
      have htl := list_sum_le_filter_pos p f tl
        (fun y hy => hnonpos y (List.mem_cons_of_mem x hy))
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases hpx : p x
      · have hx0 : f x ≤ 0 := hnonpos x (List.mem_cons_self ..) hpx
        simp only [Bool.false_eq_true, ↓reduceIte]
        linarith
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]
        linarith

private lemma list_filter_prod_dvd {p : ℕ → Bool} :
    ∀ (L : List ℕ), (L.filter p).prod ∣ L.prod
  | [] => dvd_rfl
  | x :: tl => by
      simp only [List.filter_cons, List.prod_cons]
      cases p x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact dvd_mul_of_dvd_right (list_filter_prod_dvd tl) x
      · simp only [↓reduceIte, List.prod_cons]
        exact mul_dvd_mul_left x (list_filter_prod_dvd tl)

private lemma list_nodup_of_prod_dvd_no_sq {u : ℕ} :
    ∀ (M : List ℕ), M.prod ∣ u → (∀ p ∈ M, ¬ (p ^ 2 ∣ u)) → M.Nodup
  | [], _, _ => List.nodup_nil
  | p :: tl, hdvd, hnosq => by
      rw [List.prod_cons] at hdvd
      rw [List.nodup_cons]
      refine ⟨?_, list_nodup_of_prod_dvd_no_sq tl
        (dvd_trans ⟨p, mul_comm p tl.prod⟩ hdvd)
        (fun q hq => hnosq q (List.mem_cons_of_mem p hq))⟩
      intro hp_mem
      have hp_dvd_tl : p ∣ tl.prod := List.dvd_prod hp_mem
      have hp2_dvd : p ^ 2 ∣ p * tl.prod := by
        rw [sq]
        exact mul_dvd_mul_left p hp_dvd_tl
      exact hnosq p (List.mem_cons_self ..) (dvd_trans hp2_dvd hdvd)

/-- **Theorem 1.6(ii) (`thm:P2`(ii)) Richert Weighted-Sieve `Ω(u) ≤ 4` Deduction**:
Let `1 ≤ u < n`, `1 < z2`, and `0 < lam` satisfy `1 / lam = 5 - Real.log n / Real.log z2`.
If every prime factor `p` of `u` satisfies `z1 ≤ (p : ℝ)`, no prime `p` with `z1 ≤ (p : ℝ) < z2`
satisfies `p^2 ∣ u`, and the Richert weight is strictly positive:
`0 < 1 - lam * ∑ p ∈ u.primeFactors.filter (fun p => (p : ℝ) < z2), (1 - Real.log p / Real.log z2)`,
then `(u.primeFactorsList).length ≤ 4` (`Ω(u) ≤ 4`). -/
theorem thm_1_6_ii_richert_omega_le_four {u n : ℕ} {z1 z2 lam : ℝ}
    (hu_pos : 1 ≤ u) (hu_lt : u < n)
    (hz2 : 1 < z2) (hlam_pos : 0 < lam)
    (hlam_eq : 1 / lam = 5 - Real.log (n : ℝ) / Real.log z2)
    (hmin_p : ∀ p : ℕ, p.Prime → p ∣ u → z1 ≤ (p : ℝ))
    (hnosq : ∀ p : ℕ, p.Prime → z1 ≤ (p : ℝ) → (p : ℝ) < z2 → ¬ (p ^ 2 ∣ u))
    (hw_pos : 0 < 1 - lam *
      ∑ p ∈ u.primeFactors.filter (fun (p : ℕ) => (p : ℝ) < z2),
        (1 - Real.log (p : ℝ) / Real.log z2)) :
    u.primeFactorsList.length ≤ 4 := by
  have hu_ne0 : u ≠ 0 := by omega
  have hlog_z2_pos : 0 < Real.log z2 := Real.log_pos hz2
  set L := u.primeFactorsList
  let f : ℕ → ℝ := richertTerm z2
  have hL_prime : ∀ p ∈ L, p.Prime := fun p hp => Nat.prime_of_mem_primeFactorsList hp
  have hL_pos : ∀ p ∈ L, 0 < p := fun p hp => (hL_prime p hp).pos
  have hL_prod : L.prod = u := Nat.prod_primeFactorsList hu_ne0
  have hL_sum : (L.map f).sum = (L.length : ℝ) - Real.log (u : ℝ) / Real.log z2 := by
    have h := list_sum_one_sub_log_div (z2 := z2) L hL_pos
    rwa [hL_prod] at h
  let pred : ℕ → Bool := fun p => decide ((p : ℝ) < z2)
  have hfilter_ge : (L.map f).sum ≤ ((L.filter pred).map f).sum := by
    apply list_sum_le_filter_pos pred f L
    intro p _ hfalse
    have hge : z2 ≤ (p : ℝ) := by
      have : ¬ ((p : ℝ) < z2) := of_decide_eq_false hfalse
      linarith
    have hlog_ge : Real.log z2 ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by linarith) hge
    have hdiv_ge1 : 1 ≤ Real.log (p : ℝ) / Real.log z2 :=
      (one_le_div hlog_z2_pos).mpr hlog_ge
    unfold f richertTerm
    linarith
  have hM_prod_dvd : (L.filter pred).prod ∣ u := by
    rw [← hL_prod]
    exact list_filter_prod_dvd L
  have hM_nosq : ∀ p ∈ L.filter pred, ¬ (p ^ 2 ∣ u) := by
    intro p hp_mem
    rw [List.mem_filter] at hp_mem
    have hp_prime := hL_prime p hp_mem.1
    have hp_dvd : p ∣ u := ((Nat.mem_primeFactorsList hu_ne0).mp hp_mem.1).2
    have hp_lt : (p : ℝ) < z2 := of_decide_eq_true hp_mem.2
    exact hnosq p hp_prime (hmin_p p hp_prime hp_dvd) hp_lt
  have hM_nodup : (L.filter pred).Nodup :=
    list_nodup_of_prod_dvd_no_sq (L.filter pred) hM_prod_dvd hM_nosq
  have hM_sub : (L.filter pred).toFinset ⊆
      u.primeFactors.filter (fun (p : ℕ) => (p : ℝ) < z2) := by
    intro p hp_mem
    rw [List.mem_toFinset, List.mem_filter] at hp_mem
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    have hp_L := (Nat.mem_primeFactorsList hu_ne0).mp hp_mem.1
    exact ⟨⟨hp_L.1, hp_L.2, hu_ne0⟩, of_decide_eq_true hp_mem.2⟩
  have hf_nonneg_on_lt :
      ∀ p ∈ u.primeFactors.filter (fun (p : ℕ) => (p : ℝ) < z2),
        p ∉ (L.filter pred).toFinset → 0 ≤ f p := by
    intro p hp_mem _
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp_mem
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.1.1.pos
    have hlog_lt : Real.log (p : ℝ) < Real.log z2 := Real.log_lt_log hp_pos hp_mem.2
    have hdiv_lt1 : Real.log (p : ℝ) / Real.log z2 < 1 := (div_lt_one hlog_z2_pos).mpr hlog_lt
    unfold f richertTerm
    linarith
  have hfinset_ge :
      ((L.filter pred).map f).sum ≤
        ∑ p ∈ u.primeFactors.filter (fun (p : ℕ) => (p : ℝ) < z2), f p := by
    rw [← List.sum_toFinset f hM_nodup]
    exact Finset.sum_le_sum_of_subset_of_nonneg hM_sub hf_nonneg_on_lt
  set S := ∑ p ∈ u.primeFactors.filter (fun (p : ℕ) => (p : ℝ) < z2), f p
  have hS_lt : S < 1 / lam := by
    have hw_pos' : 0 < 1 - lam * S := hw_pos
    rw [lt_div_iff₀ hlam_pos, mul_comm]
    linarith
  have hlog_u_lt : Real.log (u : ℝ) / Real.log z2 < Real.log (n : ℝ) / Real.log z2 := by
    apply div_lt_div_of_pos_right _ hlog_z2_pos
    exact Real.log_lt_log (by exact_mod_cast hu_pos) (by exact_mod_cast hu_lt)
  have hlen_lt5 : (L.length : ℝ) < 5 := by
    have h1 : (L.length : ℝ) - Real.log (n : ℝ) / Real.log z2 < (L.map f).sum := by
      rw [hL_sum]
      linarith
    have h2 : (L.map f).sum ≤ S := le_trans hfilter_ge hfinset_ge
    linarith [hS_lt, hlam_eq]
  have hnat_lt5 : L.length < 5 := by exact_mod_cast hlen_lt5
  omega

/-- **Theorem 1.6(ii) Cutoff Exponent Certification (`α_4 = (4 - 3^{3/4}) / 12 > 1 / 7`)**:
Since `27 · 7^4 = 64827 < 65536 = 16^4`, `3^{3/4} < 16 / 7`, so `(4 - 3^{3/4}) / 12 > 1 / 7`. -/
theorem thm_1_6_ii_alpha4_gt_one_seventh :
    (1 : ℝ) / 7 < (4 - (3 : ℝ) ^ ((3 : ℝ) / 4)) / 12 := by
  have hpow4 : ((3 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = 27 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hlt_pow : ((3 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) < (16 / 7 : ℝ) ^ (4 : ℕ) := by
    rw [hpow4]
    norm_num
  have hbase_lt : (3 : ℝ) ^ ((3 : ℝ) / 4) < 16 / 7 := by
    by_contra hge
    have h1 : (16 / 7 : ℝ) ≤ (3 : ℝ) ^ ((3 : ℝ) / 4) := le_of_not_gt hge
    have h2 : (16 / 7 : ℝ) ^ (4 : ℕ) ≤ ((3 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) h1 4
    linarith
  linarith

/-! ### 5C. Theorem 1.9(i)–(iii) (`thm:cond`) Complete Sieve & Critical-Level Bridges to
`∀ n : ℕ, IsSun24Rep n` (Sun's Full 24-Conjecture) -/

/-- Universal large-`n` `16`-free reduction to Sun's full 24-conjecture (`∀ n : ℕ, IsSun24Rep n`). -/
theorem full_sun24_of_primitive_above (N0 : ℕ)
    (hfin : ∀ n ≤ N0, ¬ 16 ∣ n → IsSun24Rep n)
    (hlarge : ∀ n : ℕ, N0 < n → ¬ 16 ∣ n →
      ∃ a b : ℕ, Admissible a b ∧ sShift a b ≤ n ∧ IsSumTwoSquares (n - sShift a b)) :
    ∀ n : ℕ, IsSun24Rep n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ⟨0, 0, 0, 0, ⟨0, rfl⟩, ⟨0, rfl⟩, rfl⟩
    · by_cases h16 : 16 ∣ n
      · rcases h16 with ⟨m, rfl⟩
        exact (isSun24Rep_mul_sixteen_iff m).mpr (ih m (by omega))
      · by_cases hle : n ≤ N0
        · exact hfin n hle h16
        · obtain ⟨a, b, hadm, hs_le, z, w, hzw⟩ := hlarge n (by omega) h16
          rw [isSun24Rep_iff_admissible]
          exact ⟨a, b, z, w, hadm, by omega⟩

/-! #### Route (i): Brun–Titchmarsh Bridges (`BT(C)`, `BT*(C*)`, `BT*_res`, `BT*_{res,2}`, `BII(c_II)`) -/

/-- **Theorem 10.2 & Proposition 10.3(i) Bad-Sifted Double-`𝒫_3` Prime Factor Theorem**:
Any sifted `m = 2^e * u` (`u % 4 = 1`, `u ≤ n`, `¬ 3 ∣ m`, no prime `p ≡ 3 (mod 4)` below `z0`
dividing `u`) that is **not** a sum of two squares (`¬ IsSumTwoSquares m`) has at least **two**
distinct prime divisors `p1 < p2` in `𝒫_3` (`p % 4 = 3 ∧ p ≠ 3`) satisfying:
* `z0 ≤ p1`, `p1^2 < n` (so `p1 < √n`), and
* `z0 ≤ p2`, `z0 * p2 ≤ n` (so `p2 ≤ n / z0`). -/
theorem bad_sifted_has_two_distinct_p3_factors {e u n z0 : ℕ} :
    u % 4 = 1 → u ≤ n → ¬ (3 ∣ u) →
    (∀ p : ℕ, p.Prime → p % 4 = 3 → p ∣ u → z0 ≤ p) →
    ¬ IsSumTwoSquares (2 ^ e * u) →
      ∃ p1 p2 : ℕ,
        p1.Prime ∧ p2.Prime ∧ p1 < p2 ∧
        p1 % 4 = 3 ∧ p2 % 4 = 3 ∧ p1 ≠ 3 ∧ p2 ≠ 3 ∧
        p1 ∣ u ∧ p2 ∣ u ∧
        z0 ≤ p1 ∧ p1 ^ 2 < n ∧
        z0 ≤ p2 ∧ z0 * p2 ≤ n := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu_mod4 hu_le hnot3 hsifted hnot_sum
    have hu_pos : 1 ≤ u := by omega
    have hu_odd : u % 2 = 1 := by omega
    by_cases hsq_p3 : ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ^ 2 ∣ u
    · rcases hsq_p3 with ⟨p, hp, hp3, u', hu'⟩
      have hu'_pos : 1 ≤ u' := by
        rcases Nat.eq_zero_or_pos u' with rfl | h
        · simp [hu'] at hu_pos
        · exact h
      have hp2_ge4 : 4 ≤ p ^ 2 := by
        have hp2 := hp.two_le
        nlinarith
      have hu'_lt_u : u' < u := by rw [hu']; nlinarith
      have hp2_mod4 : (p ^ 2) % 4 = 1 := by
        have hp_odd : p = 2 * (p / 2) + 1 := by omega
        rw [hp_odd]; ring_nf; omega
      have hu'_mod4 : u' % 4 = 1 := by
        have : (p ^ 2 * u') % 4 = 1 := by rwa [← hu']
        rw [Nat.mul_mod, hp2_mod4] at this
        omega
      have hu'_not3 : ¬ (3 ∣ u') := fun h3 => hnot3 (by rw [hu']; exact dvd_mul_of_dvd_right h3 _)
      have hu'_sifted : ∀ q : ℕ, q.Prime → q % 4 = 3 → q ∣ u' → z0 ≤ q :=
        fun q hq hq3 hqu' => hsifted q hq hq3 (by rw [hu']; exact dvd_mul_of_dvd_right hqu' _)
      have hu'_not_sum : ¬ IsSumTwoSquares (2 ^ e * u') := by
        intro hsum'
        apply hnot_sum
        have hrew : 2 ^ e * u = p ^ 2 * (2 ^ e * u') := by rw [hu']; ring
        rw [hrew]
        exact isSumTwoSquares_mul (isSumTwoSquares_sq p) hsum'
      obtain ⟨p1, p2, hp1, hp2, hlt12, h1_3, h2_3, h1_ne3, h2_ne3, h1u', h2u',
        hz1, hp1_sq, hz2, hp2_z0⟩ :=
        ih u' hu'_lt_u hu'_mod4 (le_trans hu'_lt_u.le hu_le) hu'_not3 hu'_sifted hu'_not_sum
      exact ⟨p1, p2, hp1, hp2, hlt12, h1_3, h2_3, h1_ne3, h2_ne3,
        by rw [hu']; exact dvd_mul_of_dvd_right h1u' _,
        by rw [hu']; exact dvd_mul_of_dvd_right h2u' _,
        hz1, hp1_sq, hz2, hp2_z0⟩
    · have hex_p1 : ∃ p1 : ℕ, p1.Prime ∧ p1 % 4 = 3 ∧ p1 ∣ u := by
        by_contra hnone
        push Not at hnone
        exact hnot_sum (isSumTwoSquares_mul (two_pow_sum_two_sq e)
          (bp_isSumTwoSquares_of_no_p3 u hu_pos hnone))
      rcases hex_p1 with ⟨p1, hp1, hp1_3, k, hk⟩
      have hk_odd : k % 2 = 1 := by
        by_contra hev
        have hk2 : k = 2 * (k / 2) := by omega
        have : u % 2 = 0 := by rw [hk, hk2]; ring_nf; omega
        omega
      have hex_p2 : ∃ p2 : ℕ, p2.Prime ∧ p2 % 4 = 3 ∧ p2 ∣ k := by
        by_contra hnone
        push Not at hnone
        have hk_mod4 : k % 4 = 1 := bp_odd_mod_four_eq_one_of_no_p3 k hk_odd hnone
        have hu_mod4' : u % 4 = 3 := by rw [hk, Nat.mul_mod, hp1_3, hk_mod4]
        omega
      rcases hex_p2 with ⟨p2, hp2, hp2_3, m1, hm1⟩
      have hu_eq : u = p1 * p2 * m1 := by rw [hk, hm1]; ring
      have hp1_ne_p2 : p1 ≠ p2 := by
        rintro rfl
        exact hsq_p3 ⟨p1, hp1, hp1_3, m1, by rw [hu_eq]; ring⟩
      obtain ⟨q1, q2, hq1, hq2, hq12, hq1_3, hq2_3, hu_q⟩ :
          ∃ q1 q2 : ℕ, q1.Prime ∧ q2.Prime ∧ q1 < q2 ∧
            q1 % 4 = 3 ∧ q2 % 4 = 3 ∧ u = q1 * q2 * m1 := by
        rcases lt_or_gt_of_ne hp1_ne_p2 with hlt | hgt
        · exact ⟨p1, p2, hp1, hp2, hlt, hp1_3, hp2_3, hu_eq⟩
        · exact ⟨p2, p1, hp2, hp1, hgt, hp2_3, hp1_3, by rw [hu_eq]; ring⟩
      have hm1_pos : 1 ≤ m1 := by
        rcases Nat.eq_zero_or_pos m1 with rfl | h
        · simp [hu_q] at hu_pos
        · exact h
      have hq1_dvd : q1 ∣ u := ⟨q2 * m1, by rw [hu_q]; ring⟩
      have hq2_dvd : q2 ∣ u := ⟨q1 * m1, by rw [hu_q]; ring⟩
      have hq1_ne3 : q1 ≠ 3 := fun h3 => hnot3 (h3 ▸ hq1_dvd)
      have hq2_ne3 : q2 ≠ 3 := fun h3 => hnot3 (h3 ▸ hq2_dvd)
      have hz0_q1 : z0 ≤ q1 := hsifted q1 hq1 hq1_3 hq1_dvd
      have hz0_q2 : z0 ≤ q2 := hsifted q2 hq2 hq2_3 hq2_dvd
      have hprod_le_u : q1 * q2 ≤ u := by
        rw [hu_q]
        exact Nat.le_mul_of_pos_right _ hm1_pos
      have hq1_sq_lt : q1 ^ 2 < n := by
        have hlt_prod : q1 ^ 2 < q1 * q2 := by
          rw [sq]
          exact Nat.mul_lt_mul_of_pos_left hq12 hq1.pos
        omega
      have hz0_q2_le : z0 * q2 ≤ n :=
        le_trans (Nat.mul_le_mul_right q2 hz0_q1) (le_trans hprod_le_u hu_le)
      exact ⟨q1, q2, hq1, hq2, hq12, hq1_3, hq2_3, hq1_ne3, hq2_ne3,
        hq1_dvd, hq2_dvd, hz0_q1, hq1_sq_lt, hz0_q2, hz0_q2_le⟩

/-- **Proposition 10.9(i) (`eq:BII-exact`, Exact Bilinear Type II Cofactor Uniqueness)**:
For any `u < n` (`u % 4 = 1`) sifted below `z0`, at most **one** prime `p` with `n ≤ p^2` can
divide `u`; moreover, when such `p ∈ 𝒫_3` divides `u`, `p^2 ∤ u` and `k = u / p` satisfies
`z0 ≤ k`, `k^2 < n`, `k % 4 = 3`, and no `q < z0` (`q % 4 = 3`) divides `k`. -/
theorem prop_10_9_i_bilinear_typeII_cofactor {u n z0 : ℕ}
    (hu_mod4 : u % 4 = 1) (hu_lt : u < n)
    (hsifted : ∀ q : ℕ, q.Prime → q % 4 = 3 → q ∣ u → z0 ≤ q) :
    (∀ p1 p2 : ℕ, p1.Prime → p2.Prime → n ≤ p1 ^ 2 → n ≤ p2 ^ 2 → p1 ∣ u → p2 ∣ u → p1 = p2) ∧
    (∀ p : ℕ, p.Prime → p % 4 = 3 → n ≤ p ^ 2 → p ∣ u →
      ¬ (p ^ 2 ∣ u) ∧
      let k := u / p
      u = k * p ∧ z0 ≤ k ∧ k ^ 2 < n ∧ k % 4 = 3 ∧
      ∀ q : ℕ, q.Prime → q % 4 = 3 → q ∣ k → z0 ≤ q) := by
  have hu_pos : 1 ≤ u := by omega
  have hu_odd : u % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · intro p1 p2 hp1 hp2 hn1 hn2 hd1 hd2
    by_contra hne
    have hcop : Nat.Coprime p1 p2 :=
      (hp1.coprime_iff_not_dvd).mpr fun hd =>
        hne ((hp2.eq_one_or_self_of_dvd p1 hd).resolve_left hp1.ne_one)
    have hprod_dvd : p1 * p2 ∣ u := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
    have hprod_le : p1 * p2 ≤ u := Nat.le_of_dvd hu_pos hprod_dvd
    have hsq : n ^ 2 ≤ (p1 * p2) ^ 2 := by
      calc
        n ^ 2 = n * n := sq n
        _ ≤ p1 ^ 2 * p2 ^ 2 := Nat.mul_le_mul hn1 hn2
        _ = (p1 * p2) ^ 2 := by ring
    have hu_sq : (p1 * p2) ^ 2 < n ^ 2 :=
      Nat.pow_lt_pow_left (lt_of_le_of_lt hprod_le hu_lt) (by decide)
    omega
  · intro p hp hp3 hnp2 hpu
    have hnot_p2 : ¬ (p ^ 2 ∣ u) := by
      intro hp2u
      have : p ^ 2 ≤ u := Nat.le_of_dvd hu_pos hp2u
      omega
    refine ⟨hnot_p2, ?_⟩
    dsimp only
    set k := u / p
    have hu_eq : u = k * p := (Nat.div_mul_cancel hpu).symm
    have hk_pos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with hk0 | h
      · rw [hk0, zero_mul] at hu_eq
        omega
      · exact h
    have hk_odd : k % 2 = 1 := by
      by_contra hev
      have hk2 : k = 2 * (k / 2) := by omega
      have : u % 2 = 0 := by rw [hu_eq, hk2]; ring_nf; omega
      omega
    have hk_sifted : ∀ q : ℕ, q.Prime → q % 4 = 3 → q ∣ k → z0 ≤ q :=
      fun q hq hq3 hqk => hsifted q hq hq3 (by rw [hu_eq]; exact dvd_mul_of_dvd_left hqk p)
    have hk_mod4 : k % 4 = 3 := by
      have : (k * p) % 4 = 1 := by rwa [← hu_eq]
      rw [Nat.mul_mod, hp3] at this
      have hk4 : k % 4 = 1 ∨ k % 4 = 3 := by omega
      rcases hk4 with h1 | h3 <;> omega
    have hex_q : ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q ∣ k := by
      by_contra hnone
      push Not at hnone
      have : k % 4 = 1 := bp_odd_mod_four_eq_one_of_no_p3 k hk_odd hnone
      omega
    rcases hex_q with ⟨q, hq, hq3, hqk⟩
    have hz0_k : z0 ≤ k := le_trans (hk_sifted q hq hq3 hqk) (Nat.le_of_dvd hk_pos hqk)
    have hk2_lt : k ^ 2 < n := by
      by_contra hge
      have h1 : n ^ 2 ≤ k ^ 2 * p ^ 2 := by
        rw [sq n]
        exact Nat.mul_le_mul (by omega) hnp2
      have h2 : u ^ 2 < n ^ 2 := Nat.pow_lt_pow_left hu_lt (by decide)
      rw [hu_eq] at h2
      nlinarith [show (k * p) ^ 2 = k ^ 2 * p ^ 2 by ring]
    exact ⟨hu_eq, hz0_k, hk2_lt, hk_mod4, hk_sifted⟩

/-- Predicate that `(k1, k2)` defines a valid Lemma 7.1 local-class shift below `n`. -/
def IsValidBoxIndex (n : ℕ) (x : ℕ × ℕ) : Prop :=
  let a := localClassX01 n + 1329408 * x.1
  let b := localClassX02 n + 1329408 * x.2
  a ≤ b ∧ sShift a b < n

/-- Sequence element `m(x) = n - s(a(x), b(x))` on the Lemma 7.1 local class. -/
def boxSeqElem (n : ℕ) (x : ℕ × ℕ) : ℕ :=
  let a := localClassX01 n + 1329408 * x.1
  let b := localClassX02 n + 1329408 * x.2
  n - sShift a b

/-- `x` is sifted below `z0` in `𝒫_3`: no prime `p < z0` with `p ≡ 3 (mod 4)` and `p ≠ 3` divides
`boxSeqElem n x`. -/
def IsSiftedBoxElem (n z0 : ℕ) (x : ℕ × ℕ) : Prop :=
  ∀ p ∈ (Finset.range z0).filter (fun p => p.Prime ∧ p % 4 = 3 ∧ p ≠ 3),
    ¬ (p ∣ boxSeqElem n x)

instance decidableIsSiftedBoxElem (n z0 : ℕ) (x : ℕ × ℕ) :
    Decidable (IsSiftedBoxElem n z0 x) := by
  unfold IsSiftedBoxElem
  infer_instance

/-- Set of primes in `𝒫_3 ∩ [z0, √n)`. -/
def primesP3Sqrt (n z0 : ℕ) : Finset ℕ :=
  (Finset.Icc z0 n).filter (fun p => p.Prime ∧ p % 4 = 3 ∧ p ≠ 3 ∧ p ^ 2 < n)

/-- Symmetric set of primes in `𝒫_3 ∩ [z0, n / z0]`. -/
def primesP3Sym (n z0 : ℕ) : Finset ℕ :=
  (Finset.Icc z0 n).filter (fun p => p.Prime ∧ p % 4 = 3 ∧ p ≠ 3 ∧ z0 * p ≤ n)

/-- **Theorem 1.9(i) / Theorem 10.2 & Proposition 10.3(i) Finite-Set `BT` and `BT*` Counting
Inequalities**:
On any finite Lemma 7.1 box `A_box : Finset (ℕ × ℕ)` (`16 ∤ n`):
1. (`BT`): `(Sifted.card : ℝ) - ∑_{p ∈ P3_sqrt} #(Sifted_p) ≤ (Good.card : ℝ)`;
2. (`BT*`): `(Sifted.card : ℝ) - (1 / 2) * ∑_{p ∈ P3_sym} #(Sifted_p) ≤ (Good.card : ℝ)`. -/
theorem thm_1_9_i_bt_and_bt_star_counting_bounds (n z0 : ℕ) (hn16 : ¬ 16 ∣ n)
    (A_box : Finset (ℕ × ℕ)) (hvalid : ∀ x ∈ A_box, IsValidBoxIndex n x) :
    let Sifted := A_box.filter (IsSiftedBoxElem n z0)
    let Good := Sifted.filter (fun x => IsSumTwoSquares (boxSeqElem n x))
    ((Sifted.card : ℝ) -
      ∑ p ∈ primesP3Sqrt n z0,
        ((Sifted.filter (fun x => p ∣ boxSeqElem n x)).card : ℝ) ≤ (Good.card : ℝ)) ∧
    ((Sifted.card : ℝ) -
      (1 / 2 : ℝ) * ∑ p ∈ primesP3Sym n z0,
        ((Sifted.filter (fun x => p ∣ boxSeqElem n x)).card : ℝ) ≤ (Good.card : ℝ)) := by
  dsimp only
  set Sifted := A_box.filter (IsSiftedBoxElem n z0)
  set Good := Sifted.filter (fun x => IsSumTwoSquares (boxSeqElem n x))
  set Bad := Sifted.filter (fun x => ¬ IsSumTwoSquares (boxSeqElem n x))
  have hpart : Good.card + Bad.card = Sifted.card := by
    have h := Finset.sum_filter_add_sum_filter_not Sifted
      (fun x => IsSumTwoSquares (boxSeqElem n x)) (fun _ => (1 : ℕ))
    simpa using h
  obtain ⟨_, _, _, _, hclass⟩ := lemma_7_1_explicit n hn16
  have hbad_factors : ∀ x ∈ Bad,
      ∃ p1 p2 : ℕ, p1 < p2 ∧
        p1 ∈ primesP3Sqrt n z0 ∧ p1 ∈ primesP3Sym n z0 ∧ p2 ∈ primesP3Sym n z0 ∧
        p1 ∣ boxSeqElem n x ∧ p2 ∣ boxSeqElem n x := by
    intro x hx
    obtain ⟨hx_sift, hnot_sum⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx_box, hsift_prop⟩ := Finset.mem_filter.mp hx_sift
    obtain ⟨hab, hslt⟩ := hvalid x hx_box
    obtain ⟨_, hnot3, _, u, hu_eq, hu_mod4⟩ := hclass x.1 x.2 hab hslt
    have hm_eq : boxSeqElem n x = 2 ^ localClassExp n * u := hu_eq
    have hu_le : u ≤ n := by
      have hpos2 : 1 ≤ 2 ^ localClassExp n := Nat.one_le_two_pow
      have h1 : u ≤ 2 ^ localClassExp n * u := Nat.le_mul_of_pos_left u hpos2
      have h2 : 2 ^ localClassExp n * u ≤ n := by rw [← hu_eq]; exact Nat.sub_le n _
      exact le_trans h1 h2
    have hu_not3 : ¬ (3 ∣ u) := fun h3u => hnot3 (by rw [hu_eq]; exact dvd_mul_of_dvd_right h3u _)
    have hu_sifted : ∀ p : ℕ, p.Prime → p % 4 = 3 → p ∣ u → z0 ≤ p := by
      intro p hp hp3 hpu
      have hp_ne3 : p ≠ 3 := fun h3 => hu_not3 (h3 ▸ hpu)
      have hpm : p ∣ boxSeqElem n x := by rw [hm_eq]; exact dvd_mul_of_dvd_right hpu _
      by_contra hlt
      have hp_mem : p ∈ (Finset.range z0).filter (fun p => p.Prime ∧ p % 4 = 3 ∧ p ≠ 3) := by
        simp [Finset.mem_filter, Finset.mem_range, Nat.lt_of_not_ge hlt, hp, hp3, hp_ne3]
      exact hsift_prop p hp_mem hpm
    rw [hm_eq] at hnot_sum
    obtain ⟨p1, p2, hp1, hp2, hlt12, h1_3, h2_3, h1_ne3, h2_ne3, h1u, h2u,
      hz1, hp1_sq, hz2, hp2_z0⟩ :=
      bad_sifted_has_two_distinct_p3_factors hu_mod4 hu_le hu_not3 hu_sifted hnot_sum
    have hp1_le_n : p1 ≤ n := le_trans (Nat.le_of_dvd (by omega) h1u) hu_le
    have hp2_le_n : p2 ≤ n := le_trans (Nat.le_of_dvd (by omega) h2u) hu_le
    have hp1_z0 : z0 * p1 ≤ n := le_trans (Nat.mul_le_mul_left z0 hlt12.le) hp2_z0
    have hp1_sqrt : p1 ∈ primesP3Sqrt n z0 := by
      simp [primesP3Sqrt, Finset.mem_filter, Finset.mem_Icc, hz1, hp1_le_n, hp1, h1_3, h1_ne3, hp1_sq]
    have hp1_sym : p1 ∈ primesP3Sym n z0 := by
      simp [primesP3Sym, Finset.mem_filter, Finset.mem_Icc, hz1, hp1_le_n, hp1, h1_3, h1_ne3, hp1_z0]
    have hp2_sym : p2 ∈ primesP3Sym n z0 := by
      simp [primesP3Sym, Finset.mem_filter, Finset.mem_Icc, hz2, hp2_le_n, hp2, h2_3, h2_ne3, hp2_z0]
    exact ⟨p1, p2, hlt12, hp1_sqrt, hp1_sym, hp2_sym,
      by rw [hm_eq]; exact dvd_mul_of_dvd_right h1u _,
      by rw [hm_eq]; exact dvd_mul_of_dvd_right h2u _⟩
  -- Part 1: BT bound (1 hit per bad element in primesP3Sqrt)
  have hbt_nat : Bad.card ≤
      ∑ p ∈ primesP3Sqrt n z0, (Sifted.filter (fun x => p ∣ boxSeqElem n x)).card := by
    have h1 : ∀ x ∈ Bad, 1 ≤ ((primesP3Sqrt n z0).filter (fun p => p ∣ boxSeqElem n x)).card := by
      intro x hx
      obtain ⟨p1, _, _, hp1_sqrt, _, _, hp1_m, _⟩ := hbad_factors x hx
      exact Finset.card_pos.mpr ⟨p1, Finset.mem_filter.mpr ⟨hp1_sqrt, hp1_m⟩⟩
    calc
      Bad.card = ∑ _x ∈ Bad, 1 := by simp
      _ ≤ ∑ x ∈ Bad, ((primesP3Sqrt n z0).filter (fun p => p ∣ boxSeqElem n x)).card :=
            Finset.sum_le_sum h1
      _ ≤ ∑ x ∈ Sifted, ((primesP3Sqrt n z0).filter (fun p => p ∣ boxSeqElem n x)).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ Sifted)
      _ = ∑ p ∈ primesP3Sqrt n z0, (Sifted.filter (fun x => p ∣ boxSeqElem n x)).card := by
            simp_rw [Finset.card_filter]
            exact Finset.sum_comm
  -- Part 2: BT* bound (2 distinct hits per bad element in primesP3Sym)
  have hbt_star_nat : 2 * Bad.card ≤
      ∑ p ∈ primesP3Sym n z0, (Sifted.filter (fun x => p ∣ boxSeqElem n x)).card := by
    have h2 : ∀ x ∈ Bad, 2 ≤ ((primesP3Sym n z0).filter (fun p => p ∣ boxSeqElem n x)).card := by
      intro x hx
      obtain ⟨p1, p2, hlt12, _, hp1_sym, hp2_sym, hp1_m, hp2_m⟩ := hbad_factors x hx
      have hpair_sub : ({p1, p2} : Finset ℕ) ⊆
          (primesP3Sym n z0).filter (fun p => p ∣ boxSeqElem n x) := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact Finset.mem_filter.mpr ⟨hp1_sym, hp1_m⟩
        · rw [Finset.mem_singleton.mp hp']
          exact Finset.mem_filter.mpr ⟨hp2_sym, hp2_m⟩
      have hpair_card : ({p1, p2} : Finset ℕ).card = 2 :=
        Finset.card_pair (ne_of_lt hlt12)
      rw [← hpair_card]
      exact Finset.card_le_card hpair_sub
    calc
      2 * Bad.card = ∑ _x ∈ Bad, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ Bad, ((primesP3Sym n z0).filter (fun p => p ∣ boxSeqElem n x)).card :=
            Finset.sum_le_sum h2
      _ ≤ ∑ x ∈ Sifted, ((primesP3Sym n z0).filter (fun p => p ∣ boxSeqElem n x)).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ Sifted)
      _ = ∑ p ∈ primesP3Sym n z0, (Sifted.filter (fun x => p ∣ boxSeqElem n x)).card := by
            simp_rw [Finset.card_filter]
            exact Finset.sum_comm
  have hpart_real : (Good.card : ℝ) + (Bad.card : ℝ) = (Sifted.card : ℝ) := by
    exact_mod_cast hpart
  have hbt_real : (Bad.card : ℝ) ≤
      ∑ p ∈ primesP3Sqrt n z0, ((Sifted.filter (fun x => p ∣ boxSeqElem n x)).card : ℝ) := by
    exact_mod_cast hbt_nat
  have hbt_star_real : 2 * (Bad.card : ℝ) ≤
      ∑ p ∈ primesP3Sym n z0, ((Sifted.filter (fun x => p ∣ boxSeqElem n x)).card : ℝ) := by
    exact_mod_cast hbt_star_nat
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 1.9(i) (`BT(C)` Bridge to Sun's Full 24-Conjecture)**:
Hypothesis `BT(C)` (`C < C_crit`) above `N0` together with finite verification up to `N0` implies
`∀ n : ℕ, IsSun24Rep n`. (At `N0 = 5000`, `isSun24Rep_le_5000` discharges the finite certificate
unconditionally.) -/
theorem thm_1_9_i_bt_implies_full_sun24 (N0 : ℕ)
    (hfin : ∀ n ≤ N0, ¬ 16 ∣ n → IsSun24Rep n)
    (hBT : ∀ n : ℕ, N0 < n → ¬ 16 ∣ n →
      ∃ (z0 : ℕ) (A_box : Finset (ℕ × ℕ)),
        (∀ x ∈ A_box, IsValidBoxIndex n x) ∧
        let Sifted := A_box.filter (IsSiftedBoxElem n z0)
        (∑ p ∈ primesP3Sqrt n z0,
          ((Sifted.filter (fun x => p ∣ boxSeqElem n x)).card : ℝ)) < (Sifted.card : ℝ)) :
    ∀ n : ℕ, IsSun24Rep n := by
  refine full_sun24_of_primitive_above N0 hfin (fun n hgt hn16 => ?_)
  obtain ⟨z0, A_box, hvalid, hstrict⟩ := hBT n hgt hn16
  dsimp only at hstrict
  have hlb := (thm_1_9_i_bt_and_bt_star_counting_bounds n z0 hn16 A_box hvalid).1
  set Sifted := A_box.filter (IsSiftedBoxElem n z0)
  set Good := Sifted.filter (fun x => IsSumTwoSquares (boxSeqElem n x))
  have hgood_pos_real : (0 : ℝ) < (Good.card : ℝ) := by linarith
  have hgood_pos : 0 < Good.card := by exact_mod_cast hgood_pos_real
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hgood_pos
  obtain ⟨hx_sift, hsum2⟩ := Finset.mem_filter.mp hx
  obtain ⟨hx_box, _⟩ := Finset.mem_filter.mp hx_sift
  obtain ⟨hab, hslt⟩ := hvalid x hx_box
  obtain ⟨_, _, _, _, hclass⟩ := lemma_7_1_explicit n hn16
  obtain ⟨hadm, _, _, _⟩ := hclass x.1 x.2 hab hslt
  exact ⟨localClassX01 n + 1329408 * x.1, localClassX02 n + 1329408 * x.2,
    hadm, le_of_lt hslt, hsum2⟩

/-- **Theorem 1.9(i) (`BT*(C*)` / `BT*_res` / `BT*_{res,2}` / `BII(c_II)` Unified Partition Bridge
to Sun's Full 24-Conjecture)**:
Whenever `primesP3Sym n z0 ⊆ P_low ∪ P_mid ∪ P_top` (covering `BT*(C*)` with `P_low = P_top = ∅`,
`BT*_res` with `P_top = ∅`, `BT*_{res,2}` on `(P_low, P_res, P_top)`, and `BII(c_II)` splitting
`P_mid = P_mid_low ∪ P_mid_II`) and the combined upper bounds satisfy
`B_low + B_mid + B_top < 2 * #(Sifted)`, Sun's full 24-conjecture `∀ n : ℕ, IsSun24Rep n` holds! -/
theorem thm_1_9_i_bt_star_partition_implies_full_sun24 (N0 : ℕ)
    (hfin : ∀ n ≤ N0, ¬ 16 ∣ n → IsSun24Rep n)
    (hBT_part : ∀ n : ℕ, N0 < n → ¬ 16 ∣ n →
      ∃ (z0 : ℕ) (A_box : Finset (ℕ × ℕ)) (P_low P_mid P_top : Finset ℕ)
        (B_low B_mid B_top : ℝ),
        (∀ x ∈ A_box, IsValidBoxIndex n x) ∧
        primesP3Sym n z0 ⊆ P_low ∪ P_mid ∪ P_top ∧
        let Sifted := A_box.filter (IsSiftedBoxElem n z0)
        (∑ p ∈ P_low, ((Sifted.filter (fun x => p ∣ boxSeqElem n x)).card : ℝ)) ≤ B_low ∧
        (∑ p ∈ P_mid, ((Sifted.filter (fun x => p ∣ boxSeqElem n x)).card : ℝ)) ≤ B_mid ∧
        (∑ p ∈ P_top, ((Sifted.filter (fun x => p ∣ boxSeqElem n x)).card : ℝ)) ≤ B_top ∧
        B_low + B_mid + B_top < 2 * (Sifted.card : ℝ)) :
    ∀ n : ℕ, IsSun24Rep n := by
  refine full_sun24_of_primitive_above N0 hfin (fun n hgt hn16 => ?_)
  obtain ⟨z0, A_box, P_low, P_mid, P_top, B_low, B_mid, B_top,
    hvalid, hcov, hBlow, hBmid, hBtop, hbudget⟩ := hBT_part n hgt hn16
  have hlb := (thm_1_9_i_bt_and_bt_star_counting_bounds n z0 hn16 A_box hvalid).2
  set Sifted := A_box.filter (IsSiftedBoxElem n z0)
  set Good := Sifted.filter (fun x => IsSumTwoSquares (boxSeqElem n x))
  let f : ℕ → ℝ := fun p => ((Sifted.filter (fun x => p ∣ boxSeqElem n x)).card : ℝ)
  have hf_nonneg : ∀ p : ℕ, 0 ≤ f p := fun _ => Nat.cast_nonneg _
  have hsum_cov :
      ∑ p ∈ primesP3Sym n z0, f p ≤
        (∑ p ∈ P_low, f p) + (∑ p ∈ P_mid, f p) + (∑ p ∈ P_top, f p) := by
    have h1 : ∑ p ∈ primesP3Sym n z0, f p ≤ ∑ p ∈ (P_low ∪ P_mid) ∪ P_top, f p :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov (fun p _ _ => hf_nonneg p)
    have h2_eq := Finset.sum_union_inter (s₁ := P_low ∪ P_mid) (s₂ := P_top) (f := f)
    have h2_int : 0 ≤ ∑ p ∈ (P_low ∪ P_mid) ∩ P_top, f p :=
      Finset.sum_nonneg (fun p _ => hf_nonneg p)
    have h3_eq := Finset.sum_union_inter (s₁ := P_low) (s₂ := P_mid) (f := f)
    have h3_int : 0 ≤ ∑ p ∈ P_low ∩ P_mid, f p :=
      Finset.sum_nonneg (fun p _ => hf_nonneg p)
    linarith
  have hgood_pos_real : (0 : ℝ) < (Good.card : ℝ) := by linarith
  have hgood_pos : 0 < Good.card := by exact_mod_cast hgood_pos_real
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hgood_pos
  obtain ⟨hx_sift, hsum2⟩ := Finset.mem_filter.mp hx
  obtain ⟨hx_box, _⟩ := Finset.mem_filter.mp hx_sift
  obtain ⟨hab, hslt⟩ := hvalid x hx_box
  obtain ⟨_, _, _, _, hclass⟩ := lemma_7_1_explicit n hn16
  obtain ⟨hadm, _, _, _⟩ := hclass x.1 x.2 hab hslt
  exact ⟨localClassX01 n + 1329408 * x.1, localClassX02 n + 1329408 * x.2,
    hadm, le_of_lt hslt, hsum2⟩

/-! #### Route (ii): Critical Signed Type I `τ_χ` Bridge (`Theorem 1.9(ii)` / `Theorem 10.11`) -/

/-- Non-principal Dirichlet character `χ_4 : ℕ → ℝ` modulo `4`. -/
def chi4 (d : ℕ) : ℝ :=
  if d % 2 = 0 then 0 else if d % 4 = 1 then 1 else -1

lemma chi4_mul_p3 {p m : ℕ} (hp3 : p % 4 = 3) : chi4 (p * m) = -chi4 m := by
  unfold chi4
  have h2 : m % 2 = 0 ∨ m % 4 = 1 ∨ m % 4 = 3 := by omega
  rcases h2 with hev | h1 | h3
  · have hpm : (p * m) % 2 = 0 := by
      have hm2 : m = 2 * (m / 2) := by omega
      rw [hm2]; ring_nf; omega
    simp [hev, hpm]
  · have hpm4 : (p * m) % 4 = 3 := by rw [Nat.mul_mod, hp3, h1]
    have hpm2 : (p * m) % 2 = 1 := by omega
    have hm2 : m % 2 = 1 := by omega
    simp [hm2, h1, hpm2, hpm4]
  · have hpm4 : (p * m) % 4 = 1 := by rw [Nat.mul_mod, hp3, h3]
    have hpm2 : (p * m) % 2 = 1 := by omega
    have hm2 : m % 2 = 1 := by omega
    simp [hm2, h3, hpm2, hpm4]

lemma chi4_div_eq_of_mod4_one {u d : ℕ} (hu4 : u % 4 = 1) (hd : d ∣ u) :
    chi4 (u / d) = chi4 d := by
  have heq : d * (u / d) = u := Nat.mul_div_cancel' hd
  have hodd_u : u % 2 = 1 := by omega
  have hd_odd : d % 2 = 1 := by
    by_contra hev
    have hd2 : d = 2 * (d / 2) := by omega
    have : u % 2 = 0 := by rw [← heq, hd2]; ring_nf; omega
    omega
  have hq_odd : (u / d) % 2 = 1 := by
    by_contra hev
    have hq2 : u / d = 2 * ((u / d) / 2) := by omega
    have : u % 2 = 0 := by rw [← heq, hq2]; ring_nf; omega
    omega
  have hmul4 : (d * (u / d)) % 4 = 1 := by rwa [heq]
  rw [Nat.mul_mod] at hmul4
  unfold chi4
  have hd_cases : d % 4 = 1 ∨ d % 4 = 3 := by omega
  have hq_cases : (u / d) % 4 = 1 ∨ (u / d) % 4 = 3 := by omega
  rcases hd_cases with hd1 | hd3 <;> rcases hq_cases with hq1 | hq3
  · simp [hd_odd, hq_odd, hd1, hq1]
  · exfalso; rw [hd1, hq3] at hmul4; omega
  · exfalso; rw [hd3, hq1] at hmul4; omega
  · simp [hd_odd, hq_odd, hd3, hq3]

private lemma extract_prime_pow (p : ℕ) (hp : p.Prime) :
    ∀ u : ℕ, 1 ≤ u → ∃ b v : ℕ, u = p ^ b * v ∧ ¬ (p ∣ v) := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu_pos
    by_cases hpu : p ∣ u
    · rcases hpu with ⟨u1, rfl⟩
      have hu1_pos : 1 ≤ u1 := by
        rcases Nat.eq_zero_or_pos u1 with rfl | h
        · simp at hu_pos
        · exact h
      have hu1_lt : u1 < p * u1 :=
        lt_mul_of_one_lt_left hu1_pos hp.one_lt
      obtain ⟨b, v, hbv, hnot_pv⟩ := ih u1 hu1_lt hu1_pos
      exact ⟨b + 1, v, by rw [hbv, pow_succ']; ring, hnot_pv⟩
    · exact ⟨0, u, by simp, hpu⟩

/-- **Pure-ZFC Divisor-Character Two-Square Theorem**:
For any `e, u ∈ ℕ` with `1 ≤ u`, if `∑ d ∈ u.divisors, chi4 d ≠ 0` (in particular if `> 0`),
then `2^e * u` is unconditionally a sum of two squares (`IsSumTwoSquares (2^e * u)`). -/
theorem isSumTwoSquares_of_sum_divisors_chi4_ne_zero {e u : ℕ} :
    1 ≤ u → (∑ d ∈ u.divisors, chi4 d) ≠ 0 → IsSumTwoSquares (2 ^ e * u) := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu_pos hsum_ne
    by_cases hex_p3 : ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ u
    · rcases hex_p3 with ⟨p, hp, hp3, hpu⟩
      by_cases hp2u : p ^ 2 ∣ u
      · rcases hp2u with ⟨u', hu'⟩
        have hu'_pos : 1 ≤ u' := by
          rcases Nat.eq_zero_or_pos u' with rfl | h
          · simp [hu'] at hu_pos
          · exact h
        have hp2_ge4 : 4 ≤ p ^ 2 := by
          have := hp.two_le; nlinarith
        have hu'_lt : u' < u := by rw [hu']; nlinarith
        -- Prove ∑_{d ∣ u} chi4 d = ∑_{d ∣ u'} chi4 d by canceling the top two p-adic layers
        obtain ⟨b, v, hbv, hnot_pv⟩ := extract_prime_pow p hp u' hu'_pos
        have hu_bv : u = p ^ (b + 2) * v := by rw [hu', hbv]; ring
        have hu'_sub : u'.divisors ⊆ u.divisors := by
          intro d hd
          rw [Nat.mem_divisors] at hd ⊢
          exact ⟨by rw [hu']; exact dvd_mul_of_dvd_right hd.1 _, by omega⟩
        set Rem := u.divisors.filter (fun d => d ∉ u'.divisors)
        have hsplit : ∑ d ∈ u.divisors, chi4 d =
            (∑ d ∈ u'.divisors, chi4 d) + (∑ d ∈ Rem, chi4 d) := by
          have h1 := (Finset.sum_filter_add_sum_filter_not u.divisors
            (fun d => d ∈ u'.divisors) chi4).symm
          have hfilt_eq : u.divisors.filter (fun d => d ∈ u'.divisors) = u'.divisors :=
            Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hu'_sub)
          rw [hfilt_eq] at h1
          exact h1
        have hRem_p : ∀ d ∈ Rem, p ^ (b + 1) ∣ d := by
          intro d hd
          obtain ⟨hd_u, hd_not_u'⟩ := Finset.mem_filter.mp hd
          rw [Nat.mem_divisors] at hd_u hd_not_u'
          have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_u.1 hu_pos
          obtain ⟨j, d0, hjd0, hnot_pd0⟩ := extract_prime_pow p hp d hd_pos
          by_contra hnot_b1
          have hj_le_b : j ≤ b := by
            by_contra hgt
            have hb1_le : b + 1 ≤ j := by omega
            exact hnot_b1 (dvd_trans (Nat.pow_dvd_pow p hb1_le) ⟨d0, hjd0⟩)
          have hcop : Nat.Coprime d0 (p ^ (b + 2)) :=
            ((hp.coprime_iff_not_dvd.mpr hnot_pd0).symm).pow_right (b + 2)
          have hd_dvd_bv : d ∣ p ^ (b + 2) * v := hu_bv ▸ hd_u.1
          rw [hjd0] at hd_dvd_bv
          have hd0_dvd_u : d0 ∣ p ^ (b + 2) * v :=
            dvd_trans (dvd_mul_left d0 (p ^ j)) hd_dvd_bv
          have hd0_dvd_v : d0 ∣ v := hcop.dvd_of_dvd_mul_left hd0_dvd_u
          have hd_dvd_u' : d ∣ u' := by
            rw [hjd0, hbv]
            exact mul_dvd_mul (Nat.pow_dvd_pow p hj_le_b) hd0_dvd_v
          exact hd_not_u' ⟨hd_dvd_u', by omega⟩
        set C1 := Rem.filter (fun d => ¬ (p ^ (b + 2) ∣ d))
        set C2 := Rem.filter (fun d => p ^ (b + 2) ∣ d)
        have hRem_split : ∑ d ∈ Rem, chi4 d = (∑ d ∈ C1, chi4 d) + (∑ d ∈ C2, chi4 d) :=
          (Finset.sum_filter_add_sum_filter_not Rem (fun d => p ^ (b + 2) ∣ d) chi4).symm |>
            fun h => by linarith
        have hbij : ∑ d' ∈ C2, chi4 d' = -(∑ d ∈ C1, chi4 d) := by
          rw [← Finset.sum_neg_distrib]
          symm
          refine Finset.sum_bij (fun d _ => p * d) ?_ ?_ ?_ ?_
          · intro d hd
            obtain ⟨hd_rem, hnot_b2⟩ := Finset.mem_filter.mp hd
            have hpb1 : p ^ (b + 1) ∣ d := hRem_p d hd_rem
            obtain ⟨hd_u, _⟩ := Finset.mem_filter.mp hd_rem
            rw [Nat.mem_divisors] at hd_u
            have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_u.1 hu_pos
            obtain ⟨j, d0, hjd0, hnot_pd0⟩ := extract_prime_pow p hp d hd_pos
            have hj_eq : j = b + 1 := by
              have hge : b + 1 ≤ j := by
                by_contra hlt
                rcases hpb1 with ⟨q, hq⟩
                have hpow_eq : p ^ (b + 1) = p ^ j * p ^ (b + 1 - j) := by
                  rw [← pow_add]; congr 1; omega
                have hmul_eq : p ^ j * d0 = p ^ j * (p ^ (b + 1 - j) * q) := by
                  calc p ^ j * d0 = d := hjd0.symm
                    _ = p ^ (b + 1) * q := hq
                    _ = p ^ j * (p ^ (b + 1 - j) * q) := by rw [hpow_eq]; ring
                have hd0_eq : d0 = p ^ (b + 1 - j) * q :=
                  Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) hmul_eq
                have hp_dvd_pow : p ∣ p ^ (b + 1 - j) := dvd_pow_self p (by omega)
                exact hnot_pd0 (hd0_eq ▸ dvd_mul_of_dvd_left hp_dvd_pow q)
              have hle : j ≤ b + 1 := by
                by_contra hgt
                exact hnot_b2 (dvd_trans (Nat.pow_dvd_pow p (by omega : b + 2 ≤ j)) ⟨d0, hjd0⟩)
              omega
            subst hj_eq
            have hcop : Nat.Coprime d0 (p ^ (b + 2)) :=
              ((hp.coprime_iff_not_dvd.mpr hnot_pd0).symm).pow_right (b + 2)
            have hd_dvd_bv : d ∣ p ^ (b + 2) * v := hu_bv ▸ hd_u.1
            rw [hjd0] at hd_dvd_bv
            have hd0_dvd_v : d0 ∣ v :=
              hcop.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left d0 _) hd_dvd_bv)
            have hpd_dvd_u : p * d ∣ u := by
              rw [hjd0, hu_bv]
              calc p * (p ^ (b + 1) * d0) = p ^ (b + 2) * d0 := by rw [pow_succ']; ring
                _ ∣ p ^ (b + 2) * v := mul_dvd_mul_left _ hd0_dvd_v
            have hpd_not_u' : ¬ (p * d ∣ u') := by
              intro hpdu'
              have hpb2_pd : p ^ (b + 2) ∣ p * d := by
                rw [hjd0, pow_succ' p (b + 1)]
                exact ⟨d0, by ring⟩
              have hpb2_u' : p ^ (b + 2) ∣ p ^ b * v := hbv ▸ dvd_trans hpb2_pd hpdu'
              rcases hpb2_u' with ⟨q, hq⟩
              have hmul_eq : p ^ b * v = p ^ b * (p ^ 2 * q) := by
                calc p ^ b * v = p ^ (b + 2) * q := hq
                  _ = p ^ b * (p ^ 2 * q) := by ring
              have hv_eq : v = p ^ 2 * q :=
                Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) hmul_eq
              exact hnot_pv ⟨p * q, by rw [hv_eq]; ring⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
            · exact Nat.mem_divisors.mpr ⟨hpd_dvd_u, by omega⟩
            · intro hmem_u'
              exact hpd_not_u' (Nat.mem_divisors.mp hmem_u').1
            · rw [hjd0, pow_succ' p (b + 1)]
              exact ⟨d0, by ring⟩
          · intro d1 _ d2 _ heq
            exact Nat.eq_of_mul_eq_mul_left hp.pos heq
          · intro d' hd'
            obtain ⟨hd'_rem, hpb2⟩ := Finset.mem_filter.mp hd'
            obtain ⟨hd'_u, _⟩ := Finset.mem_filter.mp hd'_rem
            rw [Nat.mem_divisors] at hd'_u
            have hd'_pos : 1 ≤ d' := Nat.pos_of_dvd_of_pos hd'_u.1 hu_pos
            obtain ⟨j, d0, hjd0, hnot_pd0⟩ := extract_prime_pow p hp d' hd'_pos
            have hcop : Nat.Coprime d0 (p ^ (b + 2)) :=
              ((hp.coprime_iff_not_dvd.mpr hnot_pd0).symm).pow_right (b + 2)
            have hd'_dvd_bv : d' ∣ p ^ (b + 2) * v := hu_bv ▸ hd'_u.1
            rw [hjd0] at hd'_dvd_bv
            have hd0_dvd_v : d0 ∣ v :=
              hcop.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left d0 _) hd'_dvd_bv)
            have hj_ge : b + 2 ≤ j := by
              by_contra hlt
              rcases hpb2 with ⟨q, hq⟩
              have hpow_eq : p ^ (b + 2) = p ^ j * p ^ (b + 2 - j) := by
                rw [← pow_add]; congr 1; omega
              have hmul_eq : p ^ j * d0 = p ^ j * (p ^ (b + 2 - j) * q) := by
                calc p ^ j * d0 = d' := hjd0.symm
                  _ = p ^ (b + 2) * q := hq
                  _ = p ^ j * (p ^ (b + 2 - j) * q) := by rw [hpow_eq]; ring
              have hd0_eq : d0 = p ^ (b + 2 - j) * q :=
                Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) hmul_eq
              exact hnot_pd0 (hd0_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) q)
            have hj_le : j ≤ b + 2 := by
              by_contra hgt
              have hpb3_u : p ^ (b + 3) ∣ p ^ (b + 2) * v := by
                rw [← hu_bv]
                exact dvd_trans (Nat.pow_dvd_pow p (by omega : b + 3 ≤ j))
                  (dvd_trans ⟨d0, hjd0⟩ hd'_u.1)
              rcases hpb3_u with ⟨q, hq⟩
              have hmul_eq : p ^ (b + 2) * v = p ^ (b + 2) * (p * q) := by
                calc p ^ (b + 2) * v = p ^ (b + 3) * q := hq
                  _ = p ^ (b + 2) * (p * q) := by rw [pow_succ']; ring
              exact hnot_pv ⟨q, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) hmul_eq⟩
            have hj_eq : j = b + 2 := by omega
            subst hj_eq
            set d := p ^ (b + 1) * d0
            have hd_eq_mul : p * d = d' := by
              unfold d; rw [hjd0, pow_succ' p (b + 1)]; ring
            have hd_dvd_u : d ∣ u := by
              unfold d; rw [hu_bv, pow_succ' p (b + 1), mul_assoc]
              exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ hd0_dvd_v) p
            have hd_not_u' : ¬ (d ∣ u') := by
              intro hdu'
              have hpb1_u' : p ^ (b + 1) ∣ p ^ b * v := hbv ▸ dvd_trans ⟨d0, rfl⟩ hdu'
              rcases hpb1_u' with ⟨q, hq⟩
              have hmul_eq : p ^ b * v = p ^ b * (p * q) := by
                calc p ^ b * v = p ^ (b + 1) * q := hq
                  _ = p ^ b * (p * q) := by rw [pow_succ']; ring
              exact hnot_pv ⟨q, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) hmul_eq⟩
            have hd_not_b2 : ¬ (p ^ (b + 2) ∣ d) := by
              intro hpb2_d
              rcases hpb2_d with ⟨q, hq⟩
              have hmul_eq : p ^ (b + 1) * d0 = p ^ (b + 1) * (p * q) := by
                calc p ^ (b + 1) * d0 = d := rfl
                  _ = p ^ (b + 2) * q := hq
                  _ = p ^ (b + 1) * (p * q) := by rw [pow_succ']; ring
              exact hnot_pd0 ⟨q, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.pos) hmul_eq⟩
            refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Nat.mem_divisors.mpr ⟨hd_dvd_u, by omega⟩,
               fun hmem => hd_not_u' (Nat.mem_divisors.mp hmem).1⟩, hd_not_b2⟩, hd_eq_mul⟩
          · intro d _
            exact (chi4_mul_p3 hp3).symm
        have hRem_zero : ∑ d ∈ Rem, chi4 d = 0 := by linarith
        have hu'_sum_ne : (∑ d ∈ u'.divisors, chi4 d) ≠ 0 := by
          intro h0
          apply hsum_ne
          rw [hsplit, h0, hRem_zero, add_zero]
        have hsum2' := ih u' hu'_lt hu'_pos hu'_sum_ne
        have hrew : 2 ^ e * u = p ^ 2 * (2 ^ e * u') := by rw [hu']; ring
        rw [hrew]
        exact isSumTwoSquares_mul (isSumTwoSquares_sq p) hsum2'
      · -- Multiplicativity / involution kills the sum when v_p(u) = 1!
        exfalso
        rcases hpu with ⟨v, hv⟩
        have hnot_pv : ¬ (p ∣ v) := by
          rintro ⟨q, rfl⟩
          exact hp2u ⟨q, by rw [hv]; ring⟩
        set D0 := u.divisors.filter (fun d => ¬ (p ∣ d))
        set D1 := u.divisors.filter (fun d => p ∣ d)
        have hsplit : ∑ d ∈ u.divisors, chi4 d = (∑ d ∈ D0, chi4 d) + (∑ d ∈ D1, chi4 d) := by
          have := (Finset.sum_filter_add_sum_filter_not u.divisors (fun d => p ∣ d) chi4).symm
          linarith
        have hbij : ∑ d' ∈ D1, chi4 d' = -(∑ d ∈ D0, chi4 d) := by
          rw [← Finset.sum_neg_distrib]
          symm
          refine Finset.sum_bij (fun d _ => p * d) ?_ ?_ ?_ ?_
          · intro d hd
            obtain ⟨hd_u, hnot_pd⟩ := Finset.mem_filter.mp hd
            rw [Nat.mem_divisors] at hd_u
            have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hnot_pd).symm
            have hdv : d ∣ v := hcop.dvd_of_dvd_mul_left (hv ▸ hd_u.1)
            exact Finset.mem_filter.mpr
              ⟨Nat.mem_divisors.mpr ⟨hv ▸ mul_dvd_mul_left p hdv, by omega⟩, dvd_mul_right p d⟩
          · intro d1 _ d2 _ heq
            exact Nat.eq_of_mul_eq_mul_left hp.pos heq
          · intro d' hd'
            obtain ⟨hd'_u, q, rfl⟩ := Finset.mem_filter.mp hd'
            rw [Nat.mem_divisors] at hd'_u
            have hqv : q ∣ v := by
              rcases hd'_u.1 with ⟨k, hk⟩
              have : p * v = p * (q * k) := by rw [← hv, hk]; ring
              exact ⟨k, Nat.eq_of_mul_eq_mul_left hp.pos this⟩
            have hnot_pq : ¬ (p ∣ q) := fun hpq => hnot_pv (dvd_trans hpq hqv)
            exact ⟨q, Finset.mem_filter.mpr
              ⟨Nat.mem_divisors.mpr ⟨hv ▸ dvd_mul_of_dvd_right hqv p, by omega⟩, hnot_pq⟩, rfl⟩
          · intro d _
            exact (chi4_mul_p3 hp3).symm
        exact hsum_ne (by linarith)
    · push Not at hex_p3
      exact isSumTwoSquares_mul (two_pow_sum_two_sq e)
        (bp_isSumTwoSquares_of_no_p3 u hu_pos hex_p3)

/-- **Equation (9) (`eq:hyperbola`, Pointwise Dirichlet Hyperbola Fold Identity)**:
For any `u ≥ 1` with `u % 4 = 1` and any weight `ψ : ℝ → ℝ` satisfying `∀ t > 0, ψ t + ψ (1 / t) = 1`,
`8 * ∑ d ∈ u.divisors, chi4 d * ψ ((d : ℝ) / Real.sqrt (u : ℝ)) = 4 * ∑ d ∈ u.divisors, chi4 d`. -/
theorem dirichlet_hyperbola_pointwise_identity {u : ℕ} (hu4 : u % 4 = 1)
    (ψ : ℝ → ℝ) (hψ : ∀ t : ℝ, 0 < t → ψ t + ψ (1 / t) = 1) :
    8 * (∑ d ∈ u.divisors, chi4 d * ψ ((d : ℝ) / Real.sqrt (u : ℝ))) =
      4 * (∑ d ∈ u.divisors, chi4 d) := by
  have hu_pos : 1 ≤ u := by omega
  have hu_ne0 : u ≠ 0 := by omega
  have hu_real_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_pos
  have hsqrt_pos : 0 < Real.sqrt (u : ℝ) := Real.sqrt_pos.mpr hu_real_pos
  set S := ∑ d ∈ u.divisors, chi4 d * ψ ((d : ℝ) / Real.sqrt (u : ℝ))
  have hinv : S = ∑ d ∈ u.divisors, chi4 d * ψ (1 / ((d : ℝ) / Real.sqrt (u : ℝ))) := by
    refine Finset.sum_bij (fun d _ => u / d) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨Nat.div_dvd_of_dvd hd.1, hu_ne0⟩
    · intro d1 hd1 d2 hd2 heq
      rw [Nat.mem_divisors] at hd1 hd2
      have h1 := Nat.div_div_self hd1.1 hu_ne0
      have h2 := Nat.div_div_self hd2.1 hu_ne0
      rw [← h1, heq, h2]
    · intro d' hd'
      rw [Nat.mem_divisors] at hd'
      exact ⟨u / d', Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd'.1, hu_ne0⟩,
        Nat.div_div_self hd'.1 hu_ne0⟩
    · intro d hd
      rw [Nat.mem_divisors] at hd
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1 hu_pos
      have hd_real_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have hdiv_cast : ((u / d : ℕ) : ℝ) = (u : ℝ) / (d : ℝ) := by
        have hmul : d * (u / d) = u := Nat.mul_div_cancel' hd.1
        have hcast : (d : ℝ) * ((u / d : ℕ) : ℝ) = (u : ℝ) := by exact_mod_cast hmul
        exact eq_div_of_mul_eq hd_real_pos.ne' (by linarith)
      have hratio : ((u / d : ℕ) : ℝ) / Real.sqrt (u : ℝ) =
          1 / ((d : ℝ) / Real.sqrt (u : ℝ)) := by
        rw [hdiv_cast]
        have hsq : Real.sqrt (u : ℝ) * Real.sqrt (u : ℝ) = (u : ℝ) :=
          Real.mul_self_sqrt hu_real_pos.le
        field_simp [hd_real_pos.ne', hsqrt_pos.ne']
        linarith
      rw [chi4_div_eq_of_mod4_one hu4 hd.1, hratio, one_div_one_div]
  have h2S : 2 * S = ∑ d ∈ u.divisors, chi4 d := by
    have hadd : S + S = ∑ d ∈ u.divisors,
        chi4 d * (ψ ((d : ℝ) / Real.sqrt (u : ℝ)) + ψ (1 / ((d : ℝ) / Real.sqrt (u : ℝ)))) := by
      nth_rw 2 [hinv]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun d _ => by ring)
    have hunit : ∀ d ∈ u.divisors,
        ψ ((d : ℝ) / Real.sqrt (u : ℝ)) + ψ (1 / ((d : ℝ) / Real.sqrt (u : ℝ))) = 1 := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1 hu_pos
      have ht_pos : 0 < (d : ℝ) / Real.sqrt (u : ℝ) :=
        div_pos (by exact_mod_cast hd_pos) hsqrt_pos
      exact hψ _ ht_pos
    have hsimp : (∑ d ∈ u.divisors,
        chi4 d * (ψ ((d : ℝ) / Real.sqrt (u : ℝ)) + ψ (1 / ((d : ℝ) / Real.sqrt (u : ℝ))))) =
        ∑ d ∈ u.divisors, chi4 d := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [hunit d hd, mul_one]
    linarith
  linarith

/-- Truncated `χ_4`-weighted divisor sum `A_d^♭` on a Lemma 7.1 box (`eq. (9)`). -/
noncomputable def AdFlat (n : ℕ) (A_box : Finset (ℕ × ℕ)) (ψ : ℝ → ℝ) (d : ℕ) : ℝ :=
  ∑ x ∈ A_box.filter (fun x => d ∣ boxSeqElem n x),
    ψ ((d : ℝ) / Real.sqrt (((boxSeqElem n x / 2 ^ localClassExp n : ℕ) : ℝ)))

/-- **Theorem 1.9(ii) / Theorem 10.11 (`thm:C1`) Complete `τ_χ` Bridge to `∀ n : ℕ, IsSun24Rep n`**:
If above `N0` on a Lemma 7.1 box `A_box` (`16 ∤ n`), the truncated signed Type I sum
`8 * ∑_{(d, q_0) = 1, d ≤ D_max} χ_4(d) A_d^♭ = MainTerm + Err > 0` (where `ψ(t) + ψ(1/t) = 1`
and `ψ(t) = 0` for `t ≥ 2`, with `2 √n ≤ D_max`), then `IsSun24Rep n` holds — and together with
finite verification up to `N0`, **`∀ n : ℕ, IsSun24Rep n`**! -/
theorem thm_1_9_ii_tau_chi_implies_full_sun24 (N0 : ℕ)
    (hfin : ∀ n ≤ N0, ¬ 16 ∣ n → IsSun24Rep n)
    (ψ : ℝ → ℝ)
    (hψ_sym : ∀ t : ℝ, 0 < t → ψ t + ψ (1 / t) = 1)
    (hψ_supp : ∀ t : ℝ, 2 ≤ t → ψ t = 0)
    (htau_chi : ∀ n : ℕ, N0 < n → ¬ 16 ∣ n →
      ∃ (A_box : Finset (ℕ × ℕ)) (D_max : ℕ) (MainTerm Err : ℝ),
        (∀ x ∈ A_box, IsValidBoxIndex n x) ∧
        2 * (n : ℝ).sqrt ≤ (D_max : ℝ) ∧
        8 * (∑ d ∈ (Finset.Icc 1 D_max).filter (fun d => Nat.Coprime d q0Mod),
          chi4 d * AdFlat n A_box ψ d) = MainTerm + Err ∧
        0 < MainTerm + Err) :
    ∀ n : ℕ, IsSun24Rep n := by
  refine full_sun24_of_primitive_above N0 hfin (fun n hgt hn16 => ?_)
  obtain ⟨A_box, D_max, MainTerm, Err, hvalid, hD_max, hdecomp, hpos⟩ := htau_chi n hgt hn16
  obtain ⟨_, _, _, _, hclass⟩ := lemma_7_1_explicit n hn16
  set D_set := (Finset.Icc 1 D_max).filter (fun d => Nat.Coprime d q0Mod)
  -- Swap sum over d ∈ D_set and x ∈ A_box
  have hswap :
      8 * (∑ d ∈ D_set, chi4 d * AdFlat n A_box ψ d) =
        4 * ∑ x ∈ A_box,
          ∑ d ∈ (boxSeqElem n x / 2 ^ localClassExp n).divisors, chi4 d := by
    unfold AdFlat
    have hinner :
        (∑ d ∈ D_set, chi4 d *
          ∑ x ∈ A_box.filter (fun x => d ∣ boxSeqElem n x),
            ψ ((d : ℝ) / Real.sqrt (((boxSeqElem n x / 2 ^ localClassExp n : ℕ) : ℝ)))) =
        ∑ d ∈ D_set, ∑ x ∈ A_box.filter (fun x => d ∣ boxSeqElem n x),
          chi4 d * ψ ((d : ℝ) / Real.sqrt (((boxSeqElem n x / 2 ^ localClassExp n : ℕ) : ℝ))) :=
      Finset.sum_congr rfl (fun d _ => Finset.mul_sum ..)
    have hcomm :
        (∑ d ∈ D_set, ∑ x ∈ A_box.filter (fun x => d ∣ boxSeqElem n x),
          chi4 d * ψ ((d : ℝ) / Real.sqrt (((boxSeqElem n x / 2 ^ localClassExp n : ℕ) : ℝ)))) =
        ∑ x ∈ A_box, ∑ d ∈ D_set.filter (fun d => d ∣ boxSeqElem n x),
          chi4 d * ψ ((d : ℝ) / Real.sqrt (((boxSeqElem n x / 2 ^ localClassExp n : ℕ) : ℝ))) := by
      rw [Finset.sum_congr rfl (fun d _ => Finset.sum_filter ..),
        Finset.sum_comm,
        Finset.sum_congr rfl (fun x _ => (Finset.sum_filter ..).symm)]
    rw [hinner, hcomm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    obtain ⟨hab, hslt⟩ := hvalid x hx
    obtain ⟨_, hnot3, hnot577, u, hu_eq, hu_mod4⟩ := hclass x.1 x.2 hab hslt
    have hu_div : boxSeqElem n x / 2 ^ localClassExp n = u := by
      unfold boxSeqElem
      rw [hu_eq]
      exact Nat.mul_div_right u (by positivity)
    rw [hu_div]
    have hu_pos : 1 ≤ u := by omega
    have hu_le_n : u ≤ n := by
      have h1 : u ≤ 2 ^ localClassExp n * u := Nat.le_mul_of_pos_left u Nat.one_le_two_pow
      have h2 : 2 ^ localClassExp n * u ≤ n := by rw [← hu_eq]; exact Nat.sub_le n _
      exact le_trans h1 h2
    have hu_cop_q0 : ∀ d : ℕ, d ∣ u → Nat.Coprime d q0Mod := by
      intro d hdu
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      obtain ⟨p, hp, hp_dvd_gcd⟩ := Nat.exists_prime_and_dvd hne1
      have hpd : p ∣ d := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_left d q0Mod)
      have hpq0 : p ∣ q0Mod := dvd_trans hp_dvd_gcd (Nat.gcd_dvd_right d q0Mod)
      have hpu : p ∣ u := dvd_trans hpd hdu
      have hpm : p ∣ n - sShift (localClassX01 n + 1329408 * x.1) (localClassX02 n + 1329408 * x.2) := by
        rw [hu_eq]; exact dvd_mul_of_dvd_right hpu _
      rw [q0Mod_eq] at hpq0
      rcases hp.dvd_mul.mp hpq0 with hp_289 | hp577
      · rcases hp.dvd_mul.mp hp_289 with hp28 | hp9
        · have hp2 : p = 2 := by
            have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hp28)
            have := hp.two_le
            omega
          subst hp2
          rcases hpu with ⟨k, hk⟩
          omega
        · have hp3 : p = 3 := by
            have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
            rw [h9] at hp9
            have hle3 : p ≤ 3 := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hp9)
            have := hp.two_le
            have hne2 : p ≠ 2 := by
              rintro rfl
              have : 2 ∣ 3 := hp.dvd_of_dvd_pow hp9
              omega
            omega
          subst hp3
          exact hnot3 hpm
      · have hp_eq577 : p = 577 :=
          (prime_577.eq_one_or_self_of_dvd p hp577).resolve_left hp.ne_one
        subst hp_eq577
        exact hnot577 hpm
    -- Show every divisor d of u either lies in D_set or has ψ(d / √u) = 0 (since d > D_max ≥ 2√n ≥ 2√u)
    have hset_sub : D_set.filter (fun d => d ∣ boxSeqElem n x) ⊆ u.divisors := by
      intro d hd
      obtain ⟨hd_D, hd_m⟩ := Finset.mem_filter.mp hd
      obtain ⟨_, hd_cop⟩ := Finset.mem_filter.mp hd_D
      have hd_cop2 : Nat.Coprime d (2 ^ localClassExp n) := by
        have h2_dvd_q0 : 2 ^ localClassExp n ∣ q0Mod := by
          have hexp := (lemma_7_1_explicit n hn16).2.2.1
          have hc : localClassExp n = 0 ∨ localClassExp n = 1 ∨ localClassExp n = 3 := by
            simpa using hexp
          rcases hc with h0 | h1 | h3
          · rw [h0]; decide
          · rw [h1]; decide
          · rw [h3]; decide
        exact hd_cop.coprime_dvd_right h2_dvd_q0
      have hd_u : d ∣ u := hd_cop2.dvd_of_dvd_mul_left (hu_eq ▸ hd_m)
      exact Nat.mem_divisors.mpr ⟨hd_u, by omega⟩
    have hsum_eq_div :
        (∑ d ∈ D_set.filter (fun d => d ∣ boxSeqElem n x),
          chi4 d * ψ ((d : ℝ) / Real.sqrt (u : ℝ))) =
        ∑ d ∈ u.divisors, chi4 d * ψ ((d : ℝ) / Real.sqrt (u : ℝ)) := by
      apply Finset.sum_subset hset_sub
      intro d hd_u hd_not
      rw [Nat.mem_divisors] at hd_u
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_u.1 hu_pos
      have hd_m : d ∣ boxSeqElem n x := by
        unfold boxSeqElem; rw [hu_eq]; exact dvd_mul_of_dvd_right hd_u.1 _
      have hd_gt : D_max < d := by
        by_contra hle
        apply hd_not
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, by omega⟩, hu_cop_q0 d hd_u.1⟩, hd_m⟩
      have hsqrt_u_pos : 0 < Real.sqrt (u : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hu_pos)
      have hsqrt_le : Real.sqrt (u : ℝ) ≤ Real.sqrt (n : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hu_le_n)
      have hd_ge_2sqrt : 2 * Real.sqrt (u : ℝ) ≤ (d : ℝ) := by
        have hd_gt_real : (D_max : ℝ) < (d : ℝ) := by exact_mod_cast hd_gt
        linarith
      have hratio_ge2 : 2 ≤ (d : ℝ) / Real.sqrt (u : ℝ) :=
        (le_div_iff₀ hsqrt_u_pos).mpr hd_ge_2sqrt
      rw [hψ_supp _ hratio_ge2, mul_zero]
    rw [hsum_eq_div]
    exact dirichlet_hyperbola_pointwise_identity hu_mod4 ψ hψ_sym
  have hsum_pos : 0 < 4 * ∑ x ∈ A_box,
      ∑ d ∈ (boxSeqElem n x / 2 ^ localClassExp n).divisors, chi4 d := by
    linarith [hdecomp, hpos, hswap]
  have hex_x : ∃ x ∈ A_box,
      (∑ d ∈ (boxSeqElem n x / 2 ^ localClassExp n).divisors, chi4 d) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have : (∑ x ∈ A_box,
        ∑ d ∈ (boxSeqElem n x / 2 ^ localClassExp n).divisors, chi4 d) = 0 :=
      Finset.sum_eq_zero hnone
    linarith
  rcases hex_x with ⟨x, hx_box, hchi_ne0⟩
  obtain ⟨hab, hslt⟩ := hvalid x hx_box
  obtain ⟨hadm, _, _, u, hu_eq, hu_mod4⟩ := hclass x.1 x.2 hab hslt
  have hu_div : boxSeqElem n x / 2 ^ localClassExp n = u := by
    unfold boxSeqElem; rw [hu_eq]; exact Nat.mul_div_right u (by positivity)
  rw [hu_div] at hchi_ne0
  have hsum2 : IsSumTwoSquares (2 ^ localClassExp n * u) :=
    isSumTwoSquares_of_sum_divisors_chi4_ne_zero (by omega) hchi_ne0
  exact ⟨localClassX01 n + 1329408 * x.1, localClassX02 n + 1329408 * x.2,
    hadm, le_of_lt hslt, hu_eq ▸ hsum2⟩

/-! #### Route (iii): Well-Factorable Level Beyond `√n` (`Theorem 1.9(iii)` / `Theorem 10.12`, `WF(δ)`) -/

/-- Element `x` is sifted up to `√n` across `𝒫_3`: no prime `p ≡ 3 (mod 4)` (`p ≠ 3`) with
`p^2 ≤ n` divides `boxSeqElem n x`. -/
def IsSqrtSiftedBoxElem (n : ℕ) (x : ℕ × ℕ) : Prop :=
  ∀ p ∈ (Finset.Icc 2 n).filter (fun p => p.Prime ∧ p % 4 = 3 ∧ p ≠ 3 ∧ p ^ 2 ≤ n),
    ¬ (p ∣ boxSeqElem n x)

instance decidableIsSqrtSiftedBoxElem (n : ℕ) (x : ℕ × ℕ) :
    Decidable (IsSqrtSiftedBoxElem n x) := by
  unfold IsSqrtSiftedBoxElem
  infer_instance

/-- **Theorem 1.9(iii) / Theorem 10.12 (`thm:WF`) Complete `WF(δ)` Bridge to `∀ n : ℕ, IsSun24Rep n`**:
If Hypothesis `WF(δ)` supplies a positive lower bound `MainTerm - |Rem| > 0` on the count of
`√n`-sifted elements on a Lemma 7.1 box above `N0` (`16 ∤ n`), then combining
`well_factorable_sifted_sum_two_squares` (`ConjectureBridges.lean`) with finite verification up to
`N0` and `isSun24Rep_mul_sixteen_iff` yields **`∀ n : ℕ, IsSun24Rep n`**! -/
theorem thm_1_9_iii_wf_implies_full_sun24 (N0 : ℕ)
    (hfin : ∀ n ≤ N0, ¬ 16 ∣ n → IsSun24Rep n)
    (hWF : ∀ n : ℕ, N0 < n → ¬ 16 ∣ n →
      ∃ (A_box : Finset (ℕ × ℕ)) (MainTerm Rem : ℝ),
        (∀ x ∈ A_box, IsValidBoxIndex n x) ∧
        MainTerm - |Rem| ≤ ((A_box.filter (IsSqrtSiftedBoxElem n)).card : ℝ) ∧
        0 < MainTerm - |Rem|) :
    ∀ n : ℕ, IsSun24Rep n := by
  refine full_sun24_of_primitive_above N0 hfin (fun n hgt hn16 => ?_)
  obtain ⟨A_box, MainTerm, Rem, hvalid, hlb, hpos⟩ := hWF n hgt hn16
  have hcard_pos_real : (0 : ℝ) < ((A_box.filter (IsSqrtSiftedBoxElem n)).card : ℝ) :=
    lt_of_lt_of_le hpos hlb
  have hcard_pos : 0 < (A_box.filter (IsSqrtSiftedBoxElem n)).card := by
    exact_mod_cast hcard_pos_real
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard_pos
  obtain ⟨hx_box, hsift⟩ := Finset.mem_filter.mp hx
  obtain ⟨hab, hslt⟩ := hvalid x hx_box
  obtain ⟨_, _, _, _, hclass⟩ := lemma_7_1_explicit n hn16
  obtain ⟨hadm, hnot3, _, u, hu_eq, hu_mod4⟩ := hclass x.1 x.2 hab hslt
  have hu_pos : 1 ≤ u := by omega
  have hu_le_n : u ≤ n := by
    have h1 : u ≤ 2 ^ localClassExp n * u := Nat.le_mul_of_pos_left u Nat.one_le_two_pow
    have h2 : 2 ^ localClassExp n * u ≤ n := by rw [← hu_eq]; exact Nat.sub_le n _
    exact le_trans h1 h2
  have hu_wf : ∀ p : ℕ, p.Prime → p % 4 = 3 → p ∣ u → u < p ^ 2 := by
    intro p hp hp3 hpu
    have hpm : p ∣ boxSeqElem n x := by
      unfold boxSeqElem; rw [hu_eq]; exact dvd_mul_of_dvd_right hpu _
    have hp_ne3 : p ≠ 3 := fun h3 => hnot3 (h3 ▸ hpm)
    have hp_le_n : p ≤ n := le_trans (Nat.le_of_dvd hu_pos hpu) hu_le_n
    by_contra hnot_lt
    have hp2_le_n : p ^ 2 ≤ n := by omega
    have hp_mem : p ∈ (Finset.Icc 2 n).filter
        (fun p => p.Prime ∧ p % 4 = 3 ∧ p ≠ 3 ∧ p ^ 2 ≤ n) := by
      simp [Finset.mem_filter, Finset.mem_Icc, hp.two_le, hp_le_n, hp, hp3, hp_ne3, hp2_le_n]
    exact hsift p hp_mem hpm
  have hsum2 : IsSumTwoSquares (2 ^ localClassExp n * u) :=
    well_factorable_sifted_sum_two_squares hu_pos hu_mod4 hu_wf
  exact ⟨localClassX01 n + 1329408 * x.1, localClassX02 n + 1329408 * x.2,
    hadm, le_of_lt hslt, hu_eq ▸ hsum2⟩

/-- **Zero-Finite-Hypothesis Specializations at `N_0 = 5000` (`Theorem 1.9(i)–(iii)`)**:
Using our kernel-verified `[0, 5000]` certificate `isSun24Rep_le_5000`, each of `(i) BT(C)` /
`BT*`-partition, `(ii) τ_χ`, and `(iii) WF(δ)` above `N_0 = 5000` implies `∀ n : ℕ, IsSun24Rep n`
with zero finite-verification hypothesis! -/
theorem thm_1_9_all_three_bridges_at_5000 :
    ((∀ n : ℕ, 5000 < n → ¬ 16 ∣ n →
      ∃ (z0 : ℕ) (A_box : Finset (ℕ × ℕ)),
        (∀ x ∈ A_box, IsValidBoxIndex n x) ∧
        let Sifted := A_box.filter (IsSiftedBoxElem n z0)
        (∑ p ∈ primesP3Sqrt n z0,
          ((Sifted.filter (fun x => p ∣ boxSeqElem n x)).card : ℝ)) < (Sifted.card : ℝ)) →
      ∀ n : ℕ, IsSun24Rep n) ∧
    (∀ ψ : ℝ → ℝ,
      (∀ t : ℝ, 0 < t → ψ t + ψ (1 / t) = 1) →
      (∀ t : ℝ, 2 ≤ t → ψ t = 0) →
      (∀ n : ℕ, 5000 < n → ¬ 16 ∣ n →
        ∃ (A_box : Finset (ℕ × ℕ)) (D_max : ℕ) (MainTerm Err : ℝ),
          (∀ x ∈ A_box, IsValidBoxIndex n x) ∧
          2 * (n : ℝ).sqrt ≤ (D_max : ℝ) ∧
          8 * (∑ d ∈ (Finset.Icc 1 D_max).filter (fun d => Nat.Coprime d q0Mod),
            chi4 d * AdFlat n A_box ψ d) = MainTerm + Err ∧
          0 < MainTerm + Err) →
      ∀ n : ℕ, IsSun24Rep n) ∧
    ((∀ n : ℕ, 5000 < n → ¬ 16 ∣ n →
      ∃ (A_box : Finset (ℕ × ℕ)) (MainTerm Rem : ℝ),
        (∀ x ∈ A_box, IsValidBoxIndex n x) ∧
        MainTerm - |Rem| ≤ ((A_box.filter (IsSqrtSiftedBoxElem n)).card : ℝ) ∧
        0 < MainTerm - |Rem|) →
      ∀ n : ℕ, IsSun24Rep n) := by
  have hfin5000 : ∀ n ≤ 5000, ¬ 16 ∣ n → IsSun24Rep n :=
    fun _ hn _ => isSun24Rep_le_5000 hn
  exact ⟨thm_1_9_i_bt_implies_full_sun24 5000 hfin5000,
    fun ψ hsym hsupp => thm_1_9_ii_tau_chi_implies_full_sun24 5000 hfin5000 ψ hsym hsupp,
    thm_1_9_iii_wf_implies_full_sun24 5000 hfin5000⟩

/-! ============================================================================================
## Section 6: Supplementary Elementary & Iterated-Shift Blueprint Theorems
(`Theorem 1.2(v)` / `Proposition 3.5` and `Proposition 9.10(i)` / `prop:sun-iterated`(i))
============================================================================================ -/

/-- **Theorem 1.2(v) / Proposition 3.5 (`prop:finite`, Finite Sets of Admissible Pairs Have
Density Zero)**:
For any finite set `F : Finset (ℕ × ℕ)` of shifts, the count of `n ≤ N` represented as
`s(a, b) + z^2 + w^2` with `(a, b) ∈ F` is bounded by `(#F) * #{m ≤ N : IsSumTwoSquares m}`
(which is `O_F(N / √(log N)) = o(N)` by Landau's theorem). -/
theorem prop_3_5_finite_shifts_sublinear_bound (F : Finset (ℕ × ℕ)) (N : ℕ) :
    (((Finset.range (N + 1)).filter (fun n =>
      ∃ p ∈ F, sShift p.1 p.2 ≤ n ∧ IsSumTwoSquares (n - sShift p.1 p.2))).card) ≤
      F.card * (((Finset.range (N + 1)).filter IsSumTwoSquares).card) := by
  set RepF := (Finset.range (N + 1)).filter (fun n =>
    ∃ p ∈ F, sShift p.1 p.2 ≤ n ∧ IsSumTwoSquares (n - sShift p.1 p.2))
  set Sigma2N := (Finset.range (N + 1)).filter IsSumTwoSquares
  let piece : ℕ × ℕ → Finset ℕ := fun p =>
    (Finset.range (N + 1)).filter (fun n =>
      sShift p.1 p.2 ≤ n ∧ IsSumTwoSquares (n - sShift p.1 p.2))
  have hsub : RepF ⊆ F.biUnion piece := by
    intro n hn
    obtain ⟨hn_range, p, hpF, hs_le, hsum2⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_biUnion.mpr ⟨p, hpF, Finset.mem_filter.mpr ⟨hn_range, hs_le, hsum2⟩⟩
  have hpiece_le : ∀ p ∈ F, (piece p).card ≤ Sigma2N.card := by
    intro p _
    let f : ℕ → ℕ := fun n => n - sShift p.1 p.2
    have hmaps : Set.MapsTo f (↑(piece p)) (↑Sigma2N) := by
      intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, piece, Sigma2N] at hn ⊢
      dsimp only [f]
      exact ⟨by omega, hn.2.2⟩
    have hinj : Set.InjOn f (↑(piece p)) := by
      intro n1 hn1 n2 hn2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, piece] at hn1 hn2
      dsimp only [f] at heq
      have h1 := hn1.2.1
      have h2 := hn2.2.1
      omega
    exact Finset.card_le_card_of_injOn f hmaps hinj
  calc
    RepF.card ≤ (F.biUnion piece).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ F, (piece p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ F, Sigma2N.card := Finset.sum_le_sum hpiece_le
    _ = F.card * Sigma2N.card := by rw [Finset.sum_const, smul_eq_mul]

/-- **Proposition 9.10(i) (`prop:sun-iterated`(i), Pure Sun Shifts `n = s(a', b')`)**:
Every admissible pair `(a', b')` satisfies `IsSun24Rep (sShift a' b')`, while the three primitive
rays `(2^j, 5 · 2^j)`, `(2^j, 7 · 2^j)`, `(2^j, 11 · 2^j)` produce `2 · 16^j`, `5 · 16^j`,
`26 · 16^j`, none of which admits a strictly positive Sun 24-representation (`¬ IsSun24PosRep`). -/
theorem prop_9_10_i_pure_sun_shifts :
    (∀ a b : ℕ, Admissible a b → IsSun24Rep (sShift a b)) ∧
    (∀ j : ℕ,
      PosAdmissible (2 ^ j) (5 * 2 ^ j) ∧ sShift (2 ^ j) (5 * 2 ^ j) = 16 ^ j * 2 ∧
        ¬ IsSun24PosRep (sShift (2 ^ j) (5 * 2 ^ j))) ∧
    (∀ j : ℕ,
      PosAdmissible (2 ^ j) (7 * 2 ^ j) ∧ sShift (2 ^ j) (7 * 2 ^ j) = 16 ^ j * 5 ∧
        ¬ IsSun24PosRep (sShift (2 ^ j) (7 * 2 ^ j))) ∧
    (∀ j : ℕ,
      PosAdmissible (2 ^ j) (11 * 2 ^ j) ∧ sShift (2 ^ j) (11 * 2 ^ j) = 16 ^ j * 26 ∧
        ¬ IsSun24PosRep (sShift (2 ^ j) (11 * 2 ^ j))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hadm
    rw [isSun24Rep_iff_admissible]
    exact ⟨a, b, 0, 0, hadm, by simp⟩
  · intro j
    have hj_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    obtain ⟨hadm, hs⟩ := sShift_ray_two_pos hj_pos
    have hs16 : 2 * (2 ^ j) ^ 4 = 16 ^ j * 2 := by
      have : (2 ^ j) ^ 4 = (2 ^ 4) ^ j := by rw [← pow_mul, mul_comm, pow_mul]
      rw [this]; ring
    rw [hs16] at hs
    refine ⟨hadm, hs, ?_⟩
    rw [hs, isSun24PosRep_pow_sixteen_iff]
    exact not_isSun24PosRep_of_mem_E4_prim 2 (by decide)
  · intro j
    have hj_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    obtain ⟨hadm, hs⟩ := sShift_ray_five_pos hj_pos
    have hs16 : 5 * (2 ^ j) ^ 4 = 16 ^ j * 5 := by
      have : (2 ^ j) ^ 4 = (2 ^ 4) ^ j := by rw [← pow_mul, mul_comm, pow_mul]
      rw [this]; ring
    rw [hs16] at hs
    refine ⟨hadm, hs, ?_⟩
    rw [hs, isSun24PosRep_pow_sixteen_iff]
    exact not_isSun24PosRep_of_mem_E4_prim 5 (by decide)
  · intro j
    have hj_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hdiff : (11 * 2 ^ j) ^ 2 - (2 ^ j) ^ 2 = 24 * (5 * (2 ^ j) ^ 2) := by
      have : (11 * 2 ^ j) ^ 2 = (2 ^ j) ^ 2 + 24 * (5 * (2 ^ j) ^ 2) := by ring
      omega
    have hadm : PosAdmissible (2 ^ j) (11 * 2 ^ j) :=
      ⟨hj_pos, by omega, ⟨5 * (2 ^ j) ^ 2, hdiff⟩⟩
    have hs : sShift (2 ^ j) (11 * 2 ^ j) = 16 ^ j * 26 := by
      unfold sShift
      rw [hdiff, Nat.mul_div_right _ (by decide : 0 < 24)]
      have h16 : (2 ^ j) ^ 4 = 16 ^ j := by
        calc (2 ^ j) ^ 4 = (2 ^ 4) ^ j := by rw [← pow_mul, mul_comm, pow_mul]
          _ = 16 ^ j := by norm_num
      have hsum : (2 ^ j) ^ 4 + (5 * (2 ^ j) ^ 2) ^ 2 = 26 * (2 ^ j) ^ 4 := by ring
      rw [hsum, h16]
      ring
    refine ⟨hadm, hs, ?_⟩
    rw [hs, isSun24PosRep_pow_sixteen_iff]
    exact not_isSun24PosRep_of_mem_E4_prim 26 (by decide)

end Sun24Conjecture
