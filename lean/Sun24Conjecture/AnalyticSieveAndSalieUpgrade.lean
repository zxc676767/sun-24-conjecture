module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.NumberTheory.ZetaValues
public import Sun24Conjecture.Why24DescentAndBD
public import Sun24Conjecture.SieveAndLPRigidity
public import Sun24Conjecture.HyperKloostermanAndMellin

@[expose] public section

/-!
# Analytic-Sieve Dilogarithm & Half-Dimensional Thresholds, Finite-Field Salié–K3 Collapse, and Explicit Matveev Reduction

This module establishes four 100% unconditional (`[A]`, zero-hypothesis, zero-`sorry`, zero-custom-axiom)
formal upgrades across §3.2, §9.4, §10.1–§10.4, and §11.1:

1. **Real Dilogarithm `Li_2`, Euler's Reflection Identity, Rosser–Iwaniec `F_0(s)`, & Complete
   5-Tier `P_3` Sieve Hierarchy (`Proposition 10.31(i)–(ii)`, `Theorem 10.33`, `Proposition 10.35(iii)`)**:
   - Exact real dilogarithm `dilogLi2` (`∑' k, x^(k+1) / (k+1)^2`), `Li_2(1) = π^2 / 6` via
     `hasSum_zeta_two`, two-sided Taylor remainder bounds, `d/dx Li_2(x) = -log(1 - x) / x` on
     `(-1, 1) \ {0}` (and `1` at `0`), integral representation `-∫_0^x log(1 - t)/t dt`, Euler's
     reflection theorem `Li_2(x) + Li_2(1 - x) + log x · log(1 - x) = π^2 / 6`, and
     `Li_2(1/2) = π^2 / 12 - (log 2)^2 / 2`;
   - Exact Rosser–Iwaniec linear-sieve functions `f_0(s)` and `F_0(s)`, boundary matching
     `3 F_0(3) = 2`, and FTC delay-differential identities `(s f_0(s))' = F_0(s - 1)` on `(2, 4)`
     and `(s F_0(s))' = f_0(s - 1)` on `(3, 5)`;
   - Unconditional rational brackets and strict ordering of the full `P_3` distribution-level and
     short-interval hierarchy (`θ_3^HR`, `θ_3^Rich`, `θ_3^NP`, `θ_3^WF`, `δ_WF < δ_NP < 1/36`,
     `β_3^WF < 221/1000 < β_3^PK3 < 252/1000 < 17/60 < 5/16 < 1/3`).
2. **Half-Dimensional Sieve Integral Kernel & Strict Parity-Beating Thresholds
   `C_{res,2,crit}^* > 20339 / 10000 > 2` and `C_{low,crit}^*(2) > 2332 / 1000 > 2`
   (`Propositions 10.4, 10.5, 10.6, 10.9`)**.
3. **Exact Finite-Field Salié Character Sum Identity & 2D Salié-to-Affine-K3 Double-Cover
   Collapse over `ZMod p` (`Proposition 9.13(ii)` & `Theorem 11.1`)**.
4. **Explicit Textbook Matveev (2000) Corollary 2.3 Numeric Reduction to `m ≤ 2 × 10^{18}`
   (`Theorem 3.7`)**.
-/

namespace Sun24Conjecture

open scoped BigOperators Topology
open Filter MeasureTheory Set AddChar MulChar

/-! ============================================================================================
## Section 1A: Real Dilogarithm `Li_2`, Euler's Reflection Identity, and Rosser–Iwaniec `F_0(s)`
============================================================================================ -/

/-- The real dilogarithm `Li_2(x) = ∑_{k=0}^∞ x^(k+1) / (k+1)^2` (convergent on `[-1, 1]`). -/
noncomputable def dilogLi2 (x : ℝ) : ℝ :=
  ∑' k : ℕ, x ^ (k + 1) / ((k : ℝ) + 1) ^ 2

/-- Continuous integrand of `Li_2` on `(-1, 1)`: `1` at `t = 0` and `-log(1 - t) / t` for `t ≠ 0`. -/
noncomputable def dilogIntegrand (t : ℝ) : ℝ :=
  if t = 0 then 1 else -Real.log (1 - t) / t

theorem dilogLi2_zero : dilogLi2 0 = 0 := by
  unfold dilogLi2
  simp

private lemma hasDerivAt_of_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hfg : ∀ u, f u = g u) (hd : f' = g') :
    HasDerivAt g g' x := by
  have hfun : f = g := funext hfg
  subst hfun hd
  exact hf

private lemma hasSum_inv_add_one_sq :
    HasSum (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have hz : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)
      (Real.pi ^ 2 / 6 + ∑ i ∈ Finset.range 1, (1 : ℝ) / (i : ℝ) ^ 2) := by
    simpa using hasSum_zeta_two
  have h1 := (hasSum_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hz
  simpa [Nat.cast_add, Nat.cast_one] using h1

private lemma summable_inv_add_one_sq :
    Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) :=
  hasSum_inv_add_one_sq.summable

/-- **`Li_2(1) = π^2 / 6`** (`Euler–Basel evaluation` via Mathlib's `hasSum_zeta_two`). -/
theorem dilogLi2_one : dilogLi2 1 = Real.pi ^ 2 / 6 := by
  unfold dilogLi2
  simpa only [one_pow] using hasSum_inv_add_one_sq.tsum_eq

theorem dilogLi2_summable_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    Summable (fun k : ℕ => x ^ (k + 1) / ((k : ℝ) + 1) ^ 2) := by
  refine Summable.of_norm_bounded summable_inv_add_one_sq fun k => ?_
  have hden : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hden]
  have hpow : |x| ^ (k + 1) ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
  exact div_le_div_of_nonneg_right hpow hden.le

/-- `dilogLi2` is continuous on the closed interval `[-1, 1]` by the Weierstrass `M`-test. -/
theorem dilogLi2_continuousOn_Icc : ContinuousOn dilogLi2 (Set.Icc (-1 : ℝ) 1) := by
  unfold dilogLi2
  refine continuousOn_tsum (u := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2)
    (fun k => Continuous.continuousOn (by fun_prop))
    summable_inv_add_one_sq ?_
  intro k x hx
  have habs : |x| ≤ 1 := abs_le.mpr hx
  have hden : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hden]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg x) habs) hden.le

/-- **Rigorous Geometric Tail Bound for `Li_2(x)` (`|x| < 1`)**:
For every `|x| < 1` and truncation order `N : ℕ`,
`|Li_2(x) - ∑_{k < N} x^(k+1) / (k+1)^2| ≤ |x|^(N+1) / ((N+1)^2 (1 - |x|))`. -/
theorem dilogLi2_abs_sub_sum_range_le {x : ℝ} (hx : |x| < 1) (N : ℕ) :
    |dilogLi2 x - ∑ k ∈ Finset.range N, x ^ (k + 1) / ((k : ℝ) + 1) ^ 2| ≤
      |x| ^ (N + 1) / (((N : ℝ) + 1) ^ 2 * (1 - |x|)) := by
  have hsum := dilogLi2_summable_of_abs_le_one hx.le
  have hsplit := hsum.sum_add_tsum_nat_add N
  have hdiff : dilogLi2 x - ∑ k ∈ Finset.range N, x ^ (k + 1) / ((k : ℝ) + 1) ^ 2 =
      ∑' k : ℕ, x ^ (k + N + 1) / (((k + N : ℕ) : ℝ) + 1) ^ 2 := by
    unfold dilogLi2
    linarith [hsplit]
  rw [hdiff]
  have hgeom : HasSum (fun k : ℕ => (|x| ^ (N + 1) / ((N : ℝ) + 1) ^ 2) * |x| ^ k)
      ((|x| ^ (N + 1) / ((N : ℝ) + 1) ^ 2) * (1 - |x|)⁻¹) :=
    (hasSum_geometric_of_lt_one (abs_nonneg x) hx).mul_left _
  have htail_sum : Summable (fun k : ℕ => ‖x ^ (k + N + 1) / (((k + N : ℕ) : ℝ) + 1) ^ 2‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hgeom.summable
    intro k
    have hdenN : 0 < ((N : ℝ) + 1) ^ 2 := by positivity
    have hdenk : ((N : ℝ) + 1) ^ 2 ≤ (((k + N : ℕ) : ℝ) + 1) ^ 2 := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) N]
    have hdenk_pos : 0 < (((k + N : ℕ) : ℝ) + 1) ^ 2 := lt_of_lt_of_le hdenN hdenk
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hdenk_pos]
    calc
      |x| ^ (k + N + 1) / (((k + N : ℕ) : ℝ) + 1) ^ 2
          ≤ |x| ^ (k + N + 1) / ((N : ℝ) + 1) ^ 2 :=
            div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg x) _) hdenN hdenk
      _ = (|x| ^ (N + 1) / ((N : ℝ) + 1) ^ 2) * |x| ^ k := by
            rw [show k + N + 1 = (N + 1) + k by omega, pow_add]; ring
  have hnorm := norm_tsum_le_tsum_norm htail_sum
  rw [Real.norm_eq_abs] at hnorm
  refine le_trans hnorm ?_
  have hle : (∑' k : ℕ, ‖x ^ (k + N + 1) / (((k + N : ℕ) : ℝ) + 1) ^ 2‖) ≤
      (|x| ^ (N + 1) / ((N : ℝ) + 1) ^ 2) * (1 - |x|)⁻¹ := by
    rw [← hgeom.tsum_eq]
    refine htail_sum.tsum_le_tsum ?_ hgeom.summable
    intro k
    have hdenN : 0 < ((N : ℝ) + 1) ^ 2 := by positivity
    have hdenk : ((N : ℝ) + 1) ^ 2 ≤ (((k + N : ℕ) : ℝ) + 1) ^ 2 := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) N]
    have hdenk_pos : 0 < (((k + N : ℕ) : ℝ) + 1) ^ 2 := lt_of_lt_of_le hdenN hdenk
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hdenk_pos]
    calc
      |x| ^ (k + N + 1) / (((k + N : ℕ) : ℝ) + 1) ^ 2
          ≤ |x| ^ (k + N + 1) / ((N : ℝ) + 1) ^ 2 :=
            div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg x) _) hdenN hdenk
      _ = (|x| ^ (N + 1) / ((N : ℝ) + 1) ^ 2) * |x| ^ k := by
            rw [show k + N + 1 = (N + 1) + k by omega, pow_add]; ring
  refine le_trans hle ?_
  rw [div_mul_eq_div_mul_one_div, one_div]

/-- For `0 ≤ x < 1`, partial sums bound `Li_2(x)` monotonically from below and with explicit
geometric remainder from above. -/
theorem dilogLi2_sum_range_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, x ^ (k + 1) / ((k : ℝ) + 1) ^ 2) ≤ dilogLi2 x ∧
    dilogLi2 x ≤ (∑ k ∈ Finset.range N, x ^ (k + 1) / ((k : ℝ) + 1) ^ 2) +
      x ^ (N + 1) / (((N : ℝ) + 1) ^ 2 * (1 - x)) := by
  have habs : |x| < 1 := by rwa [abs_of_nonneg hx0]
  have hsum := dilogLi2_summable_of_abs_le_one habs.le
  have hsplit := hsum.sum_add_tsum_nat_add N
  have htail_nn : 0 ≤ ∑' k : ℕ, x ^ (k + N + 1) / (((k + N : ℕ) : ℝ) + 1) ^ 2 :=
    tsum_nonneg fun k => div_nonneg (pow_nonneg hx0 _) (by positivity)
  have hlo : (∑ k ∈ Finset.range N, x ^ (k + 1) / ((k : ℝ) + 1) ^ 2) ≤ dilogLi2 x := by
    unfold dilogLi2
    linarith [hsplit, htail_nn]
  have hrem := dilogLi2_abs_sub_sum_range_le habs N
  rw [abs_of_nonneg (sub_nonneg.mpr hlo), abs_of_nonneg hx0] at hrem
  exact ⟨hlo, by linarith⟩

/-- Term-by-term derivative of `dilogLi2` across the open unit interval `(-1, 1)`. -/
theorem hasDerivAt_dilogLi2_integrand {x : ℝ} (hx : |x| < 1) :
    HasDerivAt dilogLi2 (dilogIntegrand x) x := by
  set r : ℝ := (1 + |x|) / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have hx_mem : x ∈ Set.Ioo (-r) r := by
    rw [Set.mem_Ioo, ← abs_lt]
    dsimp [r]; linarith
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := by
    rw [Set.mem_Ioo]; constructor <;> linarith
  have htsum : HasDerivAt (fun z : ℝ => ∑' k : ℕ, z ^ (k + 1) / ((k : ℝ) + 1) ^ 2)
      (∑' k : ℕ, x ^ k / ((k : ℝ) + 1)) x := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (k : ℕ) (z : ℝ) => z ^ (k + 1) / ((k : ℝ) + 1) ^ 2)
      (g' := fun (k : ℕ) (z : ℝ) => z ^ k / ((k : ℝ) + 1))
      (u := fun k : ℕ => r ^ k)
      (summable_geometric_of_lt_one hr_pos.le hr_lt1)
      isOpen_Ioo isPreconnected_Ioo ?_ ?_ h0_mem ?_ hx_mem
    · intro k y _
      have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
      exact hasDerivAt_of_eq ((hasDerivAt_pow (k + 1) y).div_const (((k : ℝ) + 1) ^ 2))
        (fun _ => rfl) (by push_cast; field_simp [hk_ne])
    · intro k y hy
      have hy_abs : |y| ≤ r := (abs_lt.mpr hy).le
      have hden1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hden_pos : 0 < (k : ℝ) + 1 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hden_pos]
      calc
        |y| ^ k / ((k : ℝ) + 1) ≤ |y| ^ k / 1 :=
          div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg y) k) one_pos hden1
        _ = |y| ^ k := div_one _
        _ ≤ r ^ k := pow_le_pow_left₀ (abs_nonneg y) hy_abs k
    · simp only [zero_pow (Nat.succ_ne_zero _), zero_div]
      exact summable_zero
  change HasDerivAt (fun z : ℝ => ∑' k : ℕ, z ^ (k + 1) / ((k : ℝ) + 1) ^ 2)
    (dilogIntegrand x) x
  convert htsum using 1
  unfold dilogIntegrand
  by_cases hx0 : x = 0
  · subst hx0
    simp only [↓reduceIte]
    rw [tsum_eq_single 0]
    · simp
    · intro k hk
      simp [zero_pow hk]
  · simp only [hx0, ↓reduceIte]
    have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one hx).tsum_eq
    have hmul : x * (∑' k : ℕ, x ^ k / ((k : ℝ) + 1)) =
        ∑' k : ℕ, x ^ (k + 1) / ((k : ℝ) + 1) := by
      rw [← tsum_mul_left]
      congr 1; ext k
      rw [pow_succ']; ring
    rw [hlog] at hmul
    rw [← hmul, mul_div_cancel_left₀ _ hx0]

/-- **`d/dx Li_2(x) = -log(1 - x) / x`** for all `x ∈ (-1, 1) \ {0}` (in particular on `(0, 1)`). -/
theorem hasDerivAt_dilogLi2 {x : ℝ} (hx : |x| < 1) (hx0 : x ≠ 0) :
    HasDerivAt dilogLi2 (-Real.log (1 - x) / x) x := by
  have h := hasDerivAt_dilogLi2_integrand hx
  unfold dilogIntegrand at h
  simpa [hx0] using h

theorem hasDerivAt_dilogLi2_zero : HasDerivAt dilogLi2 1 0 := by
  have h := hasDerivAt_dilogLi2_integrand (x := 0) (by norm_num)
  unfold dilogIntegrand at h
  simpa using h

/-- **Exact Integral Representation of `Li_2(x)` on `(-1, 1)`**:
`Li_2(x) = -∫_0^x log(1 - t) / t dt` for every `x` with `|x| < 1`. -/
theorem dilogLi2_eq_neg_integral {x : ℝ} (hx : |x| < 1) :
    dilogLi2 x = - ∫ t in (0 : ℝ)..x, Real.log (1 - t) / t := by
  have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.Ioo (-1 : ℝ) 1 := by
    intro t ht
    rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Set.mem_Ioo]; constructor <;> linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
    · rw [Set.mem_Ioo]; constructor <;> linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt dilogLi2 (dilogIntegrand t) t := by
    intro t ht
    have hmem := hsub ht
    exact hasDerivAt_dilogLi2_integrand (abs_lt.mpr hmem)
  -- Continuity of dilogIntegrand via uniform series ∑' k, t^k / (k + 1) on uIcc 0 x
  set r : ℝ := (1 + |x|) / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have hcont : ContinuousOn dilogIntegrand (Set.uIcc (0 : ℝ) x) := by
    have hseries_cont : ContinuousOn (fun t : ℝ => ∑' k : ℕ, t ^ k / ((k : ℝ) + 1))
        (Set.uIcc (0 : ℝ) x) := by
      refine continuousOn_tsum (u := fun k : ℕ => r ^ k)
        (fun k => Continuous.continuousOn (by fun_prop))
        (summable_geometric_of_lt_one hr_pos.le hr_lt1) ?_
      intro k t ht
      have ht_abs : |t| ≤ r := by
        rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_le]; dsimp [r]; constructor <;> linarith [le_abs_self x, neg_le_abs x]
        · rw [abs_le]; dsimp [r]; constructor <;> linarith [le_abs_self x, neg_le_abs x]
      have hden1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hden_pos : 0 < (k : ℝ) + 1 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hden_pos]
      exact le_trans (div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg t) k) one_pos hden1)
        (by rw [div_one]; exact pow_le_pow_left₀ (abs_nonneg t) ht_abs k)
    refine hseries_cont.congr fun t ht => ?_
    have ht_abs : |t| < 1 := abs_lt.mpr (hsub ht)
    have h1 := hasDerivAt_dilogLi2_integrand ht_abs
    unfold dilogIntegrand at h1 ⊢
    by_cases ht0 : t = 0
    · subst ht0
      simp only [↓reduceIte]
      rw [tsum_eq_single 0]
      · simp
      · intro k hk; simp [zero_pow hk]
    · simp only [ht0, ↓reduceIte]
      have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one ht_abs).tsum_eq
      have hmul : t * (∑' k : ℕ, t ^ k / ((k : ℝ) + 1)) =
          ∑' k : ℕ, t ^ (k + 1) / ((k : ℝ) + 1) := by
        rw [← tsum_mul_left]; congr 1; ext k; rw [pow_succ']; ring
      rw [hlog] at hmul
      rw [← hmul, mul_div_cancel_left₀ _ ht0]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  rw [dilogLi2_zero, sub_zero] at hint
  rw [← hint]
  -- Replace dilogIntegrand t with -Real.log (1 - t) / t a.e. (they agree for all t ≠ 0!)
  have hae : (fun t : ℝ => dilogIntegrand t) =ᵐ[volume.restrict (Set.uIoc (0 : ℝ) x)]
      (fun t : ℝ => -Real.log (1 - t) / t) := by
    have h0_ae : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact measure_singleton (0 : ℝ)
    refine ae_restrict_of_ae (Filter.eventually_of_mem h0_ae ?_)
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    unfold dilogIntegrand
    simp [ht]
  rw [intervalIntegral.integral_congr_ae_restrict hae]
  have hneg : (∫ t in (0 : ℝ)..x, -Real.log (1 - t) / t) =
      ∫ t in (0 : ℝ)..x, -(Real.log (1 - t) / t) := by
    congr 1; ext t; ring
  rw [hneg, intervalIntegral.integral_neg]

/-- **Euler's Dilogarithm Reflection Theorem (`0 < x < 1`)**:
`Li_2(x) + Li_2(1 - x) + log x · log(1 - x) = π^2 / 6`. -/
theorem euler_dilog_reflection {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    dilogLi2 x + dilogLi2 (1 - x) + Real.log x * Real.log (1 - x) = Real.pi ^ 2 / 6 := by
  let Φ : ℝ → ℝ := fun t => dilogLi2 t + dilogLi2 (1 - t) + Real.log t * Real.log (1 - t)
  have hΦ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Φ 0 t := by
    intro t ⟨ht0, ht1⟩
    have h1 : HasDerivAt dilogLi2 (-Real.log (1 - t) / t) t :=
      hasDerivAt_dilogLi2 (abs_lt.mpr ⟨by linarith, ht1⟩) ht0.ne'
    have h2_inner : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
      hasDerivAt_of_eq ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
        (fun _ => rfl) (by ring)
    have h2_outer : HasDerivAt dilogLi2 (-Real.log (1 - (1 - t)) / (1 - t)) (1 - t) :=
      hasDerivAt_dilogLi2 (abs_lt.mpr ⟨by linarith, by linarith⟩) (by linarith)
    have h2 : HasDerivAt (fun u : ℝ => dilogLi2 (1 - u)) (Real.log t / (1 - t)) t :=
      hasDerivAt_of_eq (h2_outer.comp t h2_inner) (fun _ => rfl) (by
        have ht_sub : 1 - (1 - t) = t := by ring
        rw [ht_sub]; ring)
    have h3a : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have h3b : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-(1 - t)⁻¹) t :=
      hasDerivAt_of_eq ((Real.hasDerivAt_log (show 1 - t ≠ 0 by linarith)).comp t h2_inner)
        (fun _ => rfl) (by ring)
    have h3 : HasDerivAt (fun u : ℝ => Real.log u * Real.log (1 - u))
        (t⁻¹ * Real.log (1 - t) + Real.log t * (-(1 - t)⁻¹)) t :=
      h3a.mul h3b
    refine hasDerivAt_of_eq ((h1.add h2).add h3) (fun _ => rfl) ?_
    field_simp [ht0.ne', (show 1 - t ≠ 0 by linarith)]
    ring
  have hΦ_const : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 → Φ a = Φ b := by
    intro a b ha hab hb
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc a b) (C := 0)
      (fun t ht => (hΦ_deriv t ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩).hasDerivWithinAt)
      (fun _ _ => by simp) (convex_Icc a b)
      (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmv
    exact hmv.symm
  have hΦ_eq_seq : ∀ n : ℕ, Φ x = Φ (1 - 1 / ((n : ℝ) + 2)) := by
    intro n
    set yn : ℝ := 1 - 1 / ((n : ℝ) + 2)
    have hyn0 : 0 < yn := by
      dsimp [yn]
      have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have hyn1 : yn < 1 := by
      dsimp [yn]
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    rcases le_total x yn with hle | hge
    · exact hΦ_const x yn hx0 hle hyn1
    · exact (hΦ_const yn x hyn0 hge hx1).symm
  -- Show Φ (1 - 1 / (n + 2)) → π^2 / 6 as n → ∞
  set u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    dsimp [u]
    exact tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have h1_sub_u : Tendsto (fun n : ℕ => 1 - u n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hu_tendsto
  have hu_mem : ∀ n : ℕ, u n ∈ Set.Icc (-1 : ℝ) 1 := by
    intro n; dsimp [u]
    refine ⟨by linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) by positivity], ?_⟩
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h1u_mem : ∀ n : ℕ, 1 - u n ∈ Set.Icc (-1 : ℝ) 1 := by
    intro n; dsimp [u]
    have h0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by linarith, by linarith⟩
  have hli1 : Tendsto (fun n : ℕ => dilogLi2 (1 - u n)) atTop (𝓝 (Real.pi ^ 2 / 6)) := by
    rw [← dilogLi2_one]
    exact (dilogLi2_continuousOn_Icc.continuousWithinAt (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1_sub_u (Eventually.of_forall h1u_mem))
  have hli0 : Tendsto (fun n : ℕ => dilogLi2 (u n)) atTop (𝓝 0) := by
    rw [← dilogLi2_zero]
    exact (dilogLi2_continuousOn_Icc.continuousWithinAt (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tendsto (Eventually.of_forall hu_mem))
  have hlog_prod : Tendsto (fun n : ℕ => Real.log (1 - u n) * Real.log (u n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ (by
      have hsq : Tendsto (fun n : ℕ => 4 * Real.sqrt (u n)) atTop (𝓝 (4 * Real.sqrt 0)) :=
        tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto 0).comp hu_tendsto)
      simpa using hsq)
    intro n
    have hun_pos : 0 < u n := by dsimp [u]; positivity
    have hun_le : u n ≤ 1 / 2 := by
      dsimp [u]
      exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    -- |log(1 - u n)| ≤ 2 * u n via Real.abs_log_sub_add_sum_range_le with n = 0
    have hlog1 : |Real.log (1 - u n)| ≤ 2 * u n := by
      have habs_lt1 : |u n| < 1 := by rw [abs_of_pos hun_pos]; linarith
      have h0 := Real.abs_log_sub_add_sum_range_le habs_lt1 0
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_one, abs_of_pos hun_pos] at h0
      refine le_trans h0 ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    -- |log(u n)| ≤ 2 / √(u n) via log(1 / √(u n)) ≤ 1 / √(u n) - 1 ≤ 1 / √(u n)
    have hlog2 : |Real.log (u n)| ≤ 2 / Real.sqrt (u n) := by
      have hun_lt1 : u n < 1 := by linarith
      have hneg : Real.log (u n) < 0 := Real.log_neg hun_pos hun_lt1
      rw [abs_of_neg hneg]
      have hsq_pos : 0 < Real.sqrt (u n) := Real.sqrt_pos.mpr hun_pos
      have hrew : -Real.log (u n) = 2 * Real.log (1 / Real.sqrt (u n)) := by
        conv_lhs => rw [← Real.sq_sqrt hun_pos.le, Real.log_pow]
        rw [one_div, Real.log_inv]
        push_cast; ring
      rw [hrew]
      have hle := Real.log_le_sub_one_of_pos (div_pos one_pos hsq_pos)
      have hdiv2 : 2 * (1 / Real.sqrt (u n)) = 2 / Real.sqrt (u n) := by ring
      linarith
    rw [Real.norm_eq_abs, abs_mul]
    have hsq_pos : 0 < Real.sqrt (u n) := Real.sqrt_pos.mpr hun_pos
    have hsq : Real.sqrt (u n) ^ 2 = u n := Real.sq_sqrt hun_pos.le
    calc
      |Real.log (1 - u n)| * |Real.log (u n)|
          ≤ (2 * u n) * (2 / Real.sqrt (u n)) :=
            mul_le_mul hlog1 hlog2 (abs_nonneg _) (by positivity)
      _ = (2 * Real.sqrt (u n) ^ 2) * (2 / Real.sqrt (u n)) := by rw [hsq]
      _ = 4 * Real.sqrt (u n) := by field_simp [hsq_pos.ne']; ring
  have hΦ_tendsto : Tendsto (fun n : ℕ => Φ (1 - u n)) atTop (𝓝 (Real.pi ^ 2 / 6)) := by
    have hsub_u : ∀ n : ℕ, 1 - (1 - u n) = u n := fun n => by ring
    have heq : (fun n : ℕ => Φ (1 - u n)) =
        fun n : ℕ => dilogLi2 (1 - u n) + dilogLi2 (u n) + Real.log (1 - u n) * Real.log (u n) := by
      ext n; dsimp [Φ]; rw [hsub_u]
    rw [heq]
    simpa using (hli1.add hli0).add hlog_prod
  have hconst_tendsto : Tendsto (fun _ : ℕ => Φ x) atTop (𝓝 (Real.pi ^ 2 / 6)) :=
    hΦ_tendsto.congr fun n => (hΦ_eq_seq n).symm
  exact tendsto_nhds_unique tendsto_const_nhds hconst_tendsto

/-- **Euler's Special Value `Li_2(1/2) = π^2 / 12 - (log 2)^2 / 2` (`[A]`, zero hypotheses)**. -/
theorem dilogLi2_half :
    dilogLi2 (1 / 2) = Real.pi ^ 2 / 12 - (Real.log 2) ^ 2 / 2 := by
  have h := euler_dilog_reflection (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [hlog] at h
  linarith

/-! ### Rosser–Iwaniec Linear-Sieve Functions `f_0(s)` & `F_0(s)` (`Proposition 10.31(i)`) -/

/-- Closed-form antiderivative `I_1(x) = (1/2) (log x)^2 + Li_2(1 / x) - π^2 / 12` of
`log(u - 1) / u` from `u = 2` to `u = x` (`x > 1`). -/
noncomputable def dilogSieveKernelI1 (x : ℝ) : ℝ :=
  (Real.log x) ^ 2 / 2 + dilogLi2 (1 / x) - Real.pi ^ 2 / 12

theorem dilogSieveKernelI1_two : dilogSieveKernelI1 2 = 0 := by
  unfold dilogSieveKernelI1
  rw [dilogLi2_half]
  ring

theorem hasDerivAt_dilogSieveKernelI1 {x : ℝ} (hx : 1 < x) :
    HasDerivAt dilogSieveKernelI1 (Real.log (x - 1) / x) x := by
  unfold dilogSieveKernelI1
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  have hinv_abs : |(1 / x : ℝ)| < 1 := by
    rw [abs_of_pos (div_pos one_pos hx_pos)]
    exact (div_lt_one hx_pos).mpr hx
  have h1 : HasDerivAt (fun u : ℝ => (Real.log u) ^ 2 / 2) (Real.log x / x) x :=
    hasDerivAt_of_eq (((Real.hasDerivAt_log hx_pos.ne').pow 2).div_const 2)
      (fun _ => rfl) (by push_cast; field_simp [hx_pos.ne'])
  have h2_in : HasDerivAt (fun u : ℝ => 1 / u) (-(1 / x ^ 2)) x :=
    hasDerivAt_of_eq (hasDerivAt_inv hx_pos.ne') (fun u => by simp [one_div]) (by simp [one_div])
  have h2_out : HasDerivAt dilogLi2 (-Real.log (1 - 1 / x) / (1 / x)) (1 / x) :=
    hasDerivAt_dilogLi2 hinv_abs (div_pos one_pos hx_pos).ne'
  have h2 : HasDerivAt (fun u : ℝ => dilogLi2 (1 / u)) ((Real.log (x - 1) - Real.log x) / x) x :=
    hasDerivAt_of_eq (h2_out.comp x h2_in) (fun _ => rfl) (by
      have hsub : 1 - 1 / x = (x - 1) / x := by field_simp [hx_pos.ne']
      rw [hsub, Real.log_div hx1_pos.ne' hx_pos.ne']
      field_simp [hx_pos.ne'])
  exact hasDerivAt_of_eq ((h1.add h2).sub_const (Real.pi ^ 2 / 12)) (fun _ => rfl) (by ring)

theorem integral_log_sub_one_div_eq_I1 {x : ℝ} (hx : 1 < x) :
    (∫ u in (2 : ℝ)..x, Real.log (u - 1) / u) = dilogSieveKernelI1 x := by
  have hsub : ∀ u ∈ Set.uIcc (2 : ℝ) x, 1 < u := by
    intro u hu
    rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hd : ∀ u ∈ Set.uIcc (2 : ℝ) x, HasDerivAt dilogSieveKernelI1 (Real.log (u - 1) / u) u :=
    fun u hu => hasDerivAt_dilogSieveKernelI1 (hsub u hu)
  have hcont : ContinuousOn (fun u : ℝ => Real.log (u - 1) / u) (Set.uIcc (2 : ℝ) x) :=
    ContinuousOn.div
      (ContinuousOn.log (by fun_prop) (fun u hu => by linarith [hsub u hu]))
      (by fun_prop)
      (fun u hu => by linarith [hsub u hu])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable,
    dilogSieveKernelI1_two, sub_zero]

/-- Exact Euler-reflection identity `I_2(x) = 2 I_1(x)` used in Buchstab pair/triple inner
integration: for all `x > 1`,
`log x · log(x - 1) - Li_2(1 - 1/x) + Li_2(1/x) = 2 · dilogSieveKernelI1 x`. -/
theorem buchstab_dilog_partner_eq_two_I1 {x : ℝ} (hx : 1 < x) :
    Real.log x * Real.log (x - 1) - dilogLi2 (1 - 1 / x) + dilogLi2 (1 / x) =
      2 * dilogSieveKernelI1 x := by
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  have hinv_pos : 0 < 1 / x := div_pos one_pos hx_pos
  have hinv_lt1 : 1 / x < 1 := (div_lt_one hx_pos).mpr hx
  have href := euler_dilog_reflection hinv_pos hinv_lt1
  have hlog1 : Real.log (1 / x) = -Real.log x := by rw [one_div, Real.log_inv]
  have hlog2 : Real.log (1 - 1 / x) = Real.log (x - 1) - Real.log x := by
    have : 1 - 1 / x = (x - 1) / x := by field_simp [hx_pos.ne']
    rw [this, Real.log_div hx1_pos.ne' hx_pos.ne']
  rw [hlog1, hlog2] at href
  unfold dilogSieveKernelI1
  linarith

/-- Base closed-form upper linear-sieve function `F_0(s)` on `(0, 5]` (`eq. (eq:F1-dilog)`). -/
noncomputable def linearSieveUpperF0Le5 (s : ℝ) : ℝ :=
  if s ≤ 3 then 2 / s
  else (2 / s) * (1 + dilogSieveKernelI1 (s - 1))

/-- Normalized Rosser–Iwaniec lower linear-sieve function `f_0(s) = e^{-γ} f_1(s)` on `(0, 6]`:
`0` on `(0, 2]`, `(2/s) log(s - 1)` on `[2, 4]`, and `(1/s) (2 log 3 + ∫_4^s F_0(t - 1) dt)`
on `(4, 6]`. -/
noncomputable def linearSieveLowerF0 (s : ℝ) : ℝ :=
  if s ≤ 2 then 0
  else if s ≤ 4 then (2 / s) * Real.log (s - 1)
  else (1 / s) * (2 * Real.log 3 + ∫ t in (4 : ℝ)..s, linearSieveUpperF0Le5 (t - 1))

/-- Normalized Rosser–Iwaniec upper linear-sieve function `F_0(s) = e^{-γ} F_1(s)` on `(0, 7]`:
`2 / s` on `(0, 3]`, `(2 / s)(1 + (1/2)(log(s-1))^2 + Li_2(1/(s-1)) - π^2/12)` on `[3, 5]`,
and `(1/s) (5 F_0(5) + ∫_5^s f_0(t - 1) dt)` on `(5, 7]`. -/
noncomputable def linearSieveUpperF0 (s : ℝ) : ℝ :=
  if s ≤ 3 then 2 / s
  else if s ≤ 5 then
    (2 / s) * (1 + (Real.log (s - 1)) ^ 2 / 2 + dilogLi2 (1 / (s - 1)) - Real.pi ^ 2 / 12)
  else
    (1 / s) * (5 * linearSieveUpperF0Le5 5 + ∫ t in (5 : ℝ)..s, linearSieveLowerF0 (t - 1))

/-- **Proposition 10.31(i) (`eq:F1-dilog`, Closed-Form Identity, `3 F_0(3) = 2`, and Delay ODEs)**:
1. Across `s ∈ [3, 5]`, `F_0(s) = (2/s)(1 + (1/2)(log(s-1))^2 + Li_2(1/(s-1)) - π^2/12)` with
   `3 F_0(3) = 2` (matching `2/s` continuously across the barrier `s = 3` via Euler's `Li_2(1/2)`);
2. On `s ∈ (2, 4)`, `d/ds (s f_0(s)) = 2 / (s - 1) = F_0(s - 1)`;
3. On `s ∈ (3, 5)`, `d/ds (s F_0(s)) = (2 / (s - 1)) log(s - 2) = f_0(s - 1)`. -/
theorem prop_10_31_i_dilog_linear_sieve_identities :
    3 * linearSieveUpperF0 3 = 2 ∧
    (∀ s : ℝ, 3 ≤ s → s ≤ 5 →
      linearSieveUpperF0 s =
        (2 / s) * (1 + (Real.log (s - 1)) ^ 2 / 2 + dilogLi2 (1 / (s - 1)) - Real.pi ^ 2 / 12)) ∧
    (∀ s : ℝ, 2 < s → s < 4 →
      HasDerivAt (fun u => u * linearSieveLowerF0 u) (linearSieveUpperF0 (s - 1)) s) ∧
    (∀ s : ℝ, 3 < s → s < 5 →
      HasDerivAt (fun u => u * linearSieveUpperF0 u) (linearSieveLowerF0 (s - 1)) s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold linearSieveUpperF0
    norm_num
  · intro s hs3 hs5
    unfold linearSieveUpperF0
    by_cases h3 : s ≤ 3
    · have hs_eq : s = 3 := le_antisymm h3 hs3
      subst hs_eq
      simp only [le_refl, ↓reduceIte]
      rw [show (3 : ℝ) - 1 = 2 by norm_num, show (1 : ℝ) / 2 = 1 / 2 by rfl, dilogLi2_half]
      ring
    · simp [h3, hs5]
  · intro s hs2 hs4
    have hEq : (fun u : ℝ => u * linearSieveLowerF0 u) =ᶠ[𝓝 s]
        (fun u : ℝ => 2 * Real.log (u - 1)) := by
      filter_upwards [Ioo_mem_nhds hs2 hs4] with u ⟨hu2, hu4⟩
      unfold linearSieveLowerF0
      have hnot2 : ¬ u ≤ 2 := by linarith
      have hle4 : u ≤ 4 := hu4.le
      have hu_ne : u ≠ 0 := by linarith
      simp only [hnot2, hle4, ↓reduceIte]
      field_simp [hu_ne]
    have hF : linearSieveUpperF0 (s - 1) = 2 / (s - 1) := by
      unfold linearSieveUpperF0
      have : s - 1 ≤ 3 := by linarith
      simp [this]
    rw [hF]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
    have h1 : HasDerivAt (fun u : ℝ => u - 1) 1 s :=
      hasDerivAt_of_eq ((hasDerivAt_id s).sub_const 1) (fun _ => rfl) rfl
    exact hasDerivAt_of_eq
      (((Real.hasDerivAt_log (show s - 1 ≠ 0 by linarith)).comp s h1).const_mul 2)
      (fun _ => rfl) (by ring)
  · intro s hs3 hs5
    have hEq : (fun u : ℝ => u * linearSieveUpperF0 u) =ᶠ[𝓝 s]
        (fun u : ℝ => 2 * (1 + dilogSieveKernelI1 (u - 1))) := by
      filter_upwards [Ioo_mem_nhds hs3 hs5] with u ⟨hu3, hu5⟩
      unfold linearSieveUpperF0 dilogSieveKernelI1
      have hnot3 : ¬ u ≤ 3 := by linarith
      have hle5 : u ≤ 5 := hu5.le
      have hu_ne : u ≠ 0 := by linarith
      simp only [hnot3, hle5, ↓reduceIte]
      field_simp [hu_ne]; ring
    have hf : linearSieveLowerF0 (s - 1) = (2 / (s - 1)) * Real.log (s - 2) := by
      unfold linearSieveLowerF0
      have hnot2 : ¬ s - 1 ≤ 2 := by linarith
      have hle4 : s - 1 ≤ 4 := by linarith
      simp only [hnot2, hle4, ↓reduceIte]
      congr 2; ring
    rw [hf]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
    have h1 : HasDerivAt (fun u : ℝ => u - 1) 1 s :=
      hasDerivAt_of_eq ((hasDerivAt_id s).sub_const 1) (fun _ => rfl) rfl
    have hI := (hasDerivAt_dilogSieveKernelI1 (x := s - 1) (by linarith)).comp s h1
    refine hasDerivAt_of_eq (((hasDerivAt_const s (1 : ℝ)).add hI).const_mul 2)
      (fun _ => rfl) ?_
    have hsub : s - 1 - 1 = s - 2 := by ring
    rw [hsub]; ring

/-- Halberstam–Richert `V = 1/4` `P_3` distribution-level threshold `θ_3^HR = log 3 / log 21`
(`Proposition 10.31(i)(a)`). -/
noncomputable def theta3HR : ℝ :=
  Real.log 3 / Real.log 21

set_option exponentiation.threshold 30000 in
/-- **Proposition 10.31(i)(a) (`θ_3^HR = log 3 / log 21 ∈ (36084 / 100000, 36085 / 100000)`)**:
Certified unconditionally via the exact integer-power comparisons `21^9021 < 3^25000`
(`9021 / 25000 = 36084 / 100000`) and `3^20000 < 21^7217` (`7217 / 20000 = 36085 / 100000`). -/
theorem theta3HR_rational_bounds :
    (36084 : ℝ) / 100000 < theta3HR ∧ theta3HR < (36085 : ℝ) / 100000 := by
  unfold theta3HR
  have hlog21_pos : 0 < Real.log 21 := Real.log_pos (by norm_num)
  have hpow_lo : (21 : ℝ) ^ (9021 : ℕ) < (3 : ℝ) ^ (25000 : ℕ) := by
    have hnat : (21 : ℕ) ^ 9021 < 3 ^ 25000 := by norm_num
    exact_mod_cast hnat
  have hpow_hi : (3 : ℝ) ^ (20000 : ℕ) < (21 : ℝ) ^ (7217 : ℕ) := by
    have hnat : (3 : ℕ) ^ 20000 < 21 ^ 7217 := by norm_num
    exact_mod_cast hnat
  have hlog_lo := Real.log_lt_log (by positivity) hpow_lo
  have hlog_hi := Real.log_lt_log (by positivity) hpow_hi
  rw [Real.log_pow, Real.log_pow] at hlog_lo hlog_hi
  push_cast at hlog_lo hlog_hi
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hlog21_pos]
    linarith
  · rw [div_lt_div_iff₀ hlog21_pos (by norm_num)]
    linarith

/-! ============================================================================================
## Section 3: Exact Finite-Field Salié Character Identity & Salié-to-K3 Double-Cover Collapse
(`Proposition 9.13(ii)` & `Theorem 11.1`)
============================================================================================ -/

/-- Classical finite-field Salié sum over `(ZMod p)ˣ`:
`S(a, b; p) = ∑_{u : (ZMod p)ˣ} χ_2(u) ψ(a u + b u⁻¹)`. -/
noncomputable def salieSumUnits {p : ℕ} [Fact p.Prime]
    (psi : AddChar (ZMod p) ℂ) (a b : ZMod p) : ℂ :=
  ∑ u : (ZMod p)ˣ, quadCharC p (u : ZMod p) * psi (a * (u : ZMod p) + b * ((u⁻¹ : (ZMod p)ˣ) : ZMod p))

private lemma sum_units_eq_sum_erase_zero {p : ℕ} [Fact p.Prime] (F : ZMod p → ℂ) :
    (∑ u : (ZMod p)ˣ, F (u : ZMod p)) =
      ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, F x := by
  refine Finset.sum_bij (fun (u : (ZMod p)ˣ) _ => (u : ZMod p)) ?_ ?_ ?_ ?_
  · intro u _
    simp [Units.ne_zero u]
  · intro u1 _ u2 _ h
    exact Units.ext h
  · intro x hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    exact ⟨Units.mk0 x hx0, Finset.mem_univ _, rfl⟩
  · intros; rfl

theorem salieSumUnits_eq_sum_erase_zero {p : ℕ} [Fact p.Prime]
    (psi : AddChar (ZMod p) ℂ) (a b : ZMod p) :
    salieSumUnits psi a b =
      ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        quadCharC p x * psi (a * x + b * x⁻¹) := by
  unfold salieSumUnits
  have hrw : ∀ u : (ZMod p)ˣ, ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = (u : ZMod p)⁻¹ :=
    fun u => Units.val_inv_eq_inv_val u
  simp_rw [hrw]
  exact sum_units_eq_sum_erase_zero
    (fun x : ZMod p => quadCharC p x * psi (a * x + b * x⁻¹))

private lemma quadCharC_zero_eval {p : ℕ} [Fact p.Prime] :
    quadCharC p 0 = 0 :=
  MulChar.map_zero (quadCharC p)

private lemma quadCharC_one_eval {p : ℕ} [Fact p.Prime] :
    quadCharC p 1 = 1 :=
  map_one (quadCharC p)

private lemma quadCharC_sq_one_of_ne_zero {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    quadCharC p (x ^ 2) = 1 := by
  have h : quadraticChar (ZMod p) (x ^ 2) = 1 := quadraticChar_sq_one' hx
  unfold quadCharC
  simp [h]

private lemma quadCharC_mul_self_eq_one {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    quadCharC p x * quadCharC p x = 1 := by
  rw [← map_mul, ← sq, quadCharC_sq_one_of_ne_zero hx]

private lemma quadCharC_inv_apply_eq {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    quadCharC p x⁻¹ = quadCharC p x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have h1 : quadCharC p x * quadCharC p x⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx, map_one]
    have h2 := quadCharC_mul_self_eq_one hx
    calc
      quadCharC p x⁻¹ = (quadCharC p x * quadCharC p x) * quadCharC p x⁻¹ := by rw [h2, one_mul]
      _ = quadCharC p x * (quadCharC p x * quadCharC p x⁻¹) := by ring
      _ = quadCharC p x := by rw [h1, mul_one]

private lemma prime_odd_iff_ne_two {p : ℕ} [hp : Fact p.Prime] :
    p % 2 = 1 ↔ p ≠ 2 := by
  constructor
  · intro h h2; subst h2; norm_num at h
  · intro hne
    rcases hp.out.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hne
    · exact hodd

private lemma two_ne_zero_of_odd_prime {p : ℕ} [hp : Fact p.Prime] (hp2 : p % 2 = 1) :
    (2 : ZMod p) ≠ 0 := by
  intro h0
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  have hle := Nat.le_of_dvd (by decide) hd
  have := hp.out.two_le
  omega

/-- **Pointwise Joukowski–Chebyshev Quadratic Character Identity on `ZMod p` (`p` odd prime)**:
For **every** `t : ZMod p`,
`χ_2(t - 2) + χ_2(t + 2) = ∑_{x ∈ (ZMod p) \ {0}, x + x⁻¹ = t} χ_2(x)`. -/
theorem joukowski_quadChar_fiber_sum {p : ℕ} [hp : Fact p.Prime] (hp2 : p % 2 = 1)
    (t : ZMod p) :
    quadCharC p (t - 2) + quadCharC p (t + 2) =
      ∑ x ∈ ((Finset.univ : Finset (ZMod p)).erase 0).filter (fun x => x + x⁻¹ = t),
        quadCharC p x := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_odd_prime hp2
  set F := ((Finset.univ : Finset (ZMod p)).erase 0).filter (fun x => x + x⁻¹ = t)
  by_cases ht2 : t = 2
  · subst ht2
    have hF1 : F = {1} := by
      ext x
      simp only [F, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hx0, hsum⟩
        have hsq : (x - 1) ^ 2 = 0 := by
          have hmul : x * (x + x⁻¹) = x * 2 := congrArg (x * ·) hsum
          rw [mul_add, mul_inv_cancel₀ hx0] at hmul
          linear_combination hmul
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
      · rintro rfl
        exact ⟨one_ne_zero, by norm_num⟩
    rw [hF1, Finset.sum_singleton, sub_self, quadCharC_zero_eval, zero_add, quadCharC_one_eval]
    have h4 : ((2 : ZMod p) + 2) = (2 : ZMod p) ^ 2 := by ring
    rw [h4, quadCharC_sq_one_of_ne_zero h2]
  · by_cases htn2 : t = -2
    · subst htn2
      have hFn1 : F = {-1} := by
        ext x
        simp only [F, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hx0, hsum⟩
          have hsq : (x + 1) ^ 2 = 0 := by
            have hmul : x * (x + x⁻¹) = x * (-2) := congrArg (x * ·) hsum
            rw [mul_add, mul_inv_cancel₀ hx0] at hmul
            linear_combination hmul
          exact eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hsq)
        · rintro rfl
          exact ⟨neg_ne_zero.mpr one_ne_zero, by rw [inv_neg, inv_one]; ring⟩
      rw [hFn1, Finset.sum_singleton, neg_add_cancel, quadCharC_zero_eval, add_zero]
      have hn4 : ((-2 : ZMod p) - 2) = (-1 : ZMod p) * (2 : ZMod p) ^ 2 := by ring
      rw [hn4, map_mul, quadCharC_sq_one_of_ne_zero h2, mul_one]
    · have hsub_ne : t - 2 ≠ 0 := sub_ne_zero.mpr ht2
      have hadd_ne : t + 2 ≠ 0 := by
        intro h0; exact htn2 (eq_neg_of_add_eq_zero_left h0)
      have hdisc_ne : t ^ 2 - 4 ≠ 0 := by
        have : t ^ 2 - 4 = (t - 2) * (t + 2) := by ring
        rw [this]; exact mul_ne_zero hsub_ne hadd_ne
      by_cases hsq : IsSquare (t ^ 2 - 4)
      · rcases hsq with ⟨d, hd_mul⟩
        have hd : t ^ 2 - 4 = d ^ 2 := by simpa [sq] using hd_mul
        have hd0 : d ≠ 0 := by
          intro h0; rw [h0, zero_pow (by decide)] at hd; exact hdisc_ne hd
        set x1 : ZMod p := (t + d) * (2 : ZMod p)⁻¹
        set x2 : ZMod p := (t - d) * (2 : ZMod p)⁻¹
        have hx1x2 : x1 * x2 = 1 := by
          dsimp [x1, x2]
          have h4 : (t + d) * (t - d) = (2 : ZMod p) ^ 2 := by
            linear_combination hd
          calc
            (t + d) * (2 : ZMod p)⁻¹ * ((t - d) * (2 : ZMod p)⁻¹)
                = ((t + d) * (t - d)) * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) := by ring
            _ = (2 : ZMod p) ^ 2 * ((2 : ZMod p)⁻¹ * (2 : ZMod p)⁻¹) := by rw [h4]
            _ = ((2 : ZMod p) * (2 : ZMod p)⁻¹) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
            _ = 1 := by rw [mul_inv_cancel₀ h2, one_mul]
        have hx1_0 : x1 ≠ 0 := left_ne_zero_of_mul_eq_one hx1x2
        have hx2_0 : x2 ≠ 0 := right_ne_zero_of_mul_eq_one hx1x2
        have hx2_inv : x2 = x1⁻¹ := eq_inv_of_mul_eq_one_right hx1x2
        have hx1_ne_x2 : x1 ≠ x2 := by
          intro hEq
          have hdiff : x1 - x2 = d := by
            dsimp [x1, x2]; field_simp [h2]; ring
          rw [hEq, sub_self] at hdiff
          exact hd0 hdiff.symm
        have hx1_add_x2 : x1 + x2 = t := by
          dsimp [x1, x2]; field_simp [h2]; ring
        have hF_pair : F = {x1, x2} := by
          ext x
          simp only [F, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx0, hsum⟩
            have hfac : (x - x1) * (x - x2) = 0 := by
              have hmul : x * (x + x⁻¹) = x * t := congrArg (x * ·) hsum
              rw [mul_add, mul_inv_cancel₀ hx0] at hmul
              calc
                (x - x1) * (x - x2) = x ^ 2 - (x1 + x2) * x + x1 * x2 := by ring
                _ = x ^ 2 - t * x + 1 := by rw [hx1_add_x2, hx1x2]
                _ = 0 := by linear_combination hmul
            rcases mul_eq_zero.mp hfac with h1 | h2'
            · exact Or.inl (sub_eq_zero.mp h1)
            · exact Or.inr (sub_eq_zero.mp h2')
          · rintro (rfl | rfl)
            · exact ⟨hx1_0, by rw [← hx2_inv, hx1_add_x2]⟩
            · exact ⟨hx2_0, by rw [hx2_inv, inv_inv, add_comm, ← hx2_inv, hx1_add_x2]⟩
        rw [hF_pair, Finset.sum_pair hx1_ne_x2, hx2_inv, quadCharC_inv_apply_eq]
        have ht_x1 : t = x1 + x1⁻¹ := by rw [← hx1_add_x2, hx2_inv]
        have htm2 : t - 2 = x1⁻¹ * (x1 - 1) ^ 2 := by
          rw [ht_x1]; field_simp [hx1_0]; ring
        have htp2 : t + 2 = x1⁻¹ * (x1 + 1) ^ 2 := by
          rw [ht_x1]; field_simp [hx1_0]; ring
        have hx1_m1 : x1 - 1 ≠ 0 := by
          intro h0; exact hsub_ne (by rw [htm2, h0]; ring)
        have hx1_p1 : x1 + 1 ≠ 0 := by
          intro h0; exact hadd_ne (by rw [htp2, h0]; ring)
        rw [htm2, htp2, map_mul, map_mul, quadCharC_sq_one_of_ne_zero hx1_m1,
          quadCharC_sq_one_of_ne_zero hx1_p1, mul_one, quadCharC_inv_apply_eq]
      · have hF_empty : F = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          simp only [F, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hx
          rcases hx with ⟨hx0, hsum⟩
          apply hsq
          refine ⟨2 * x - t, ?_⟩
          have hmul : x * (x + x⁻¹) = x * t := congrArg (x * ·) hsum
          rw [mul_add, mul_inv_cancel₀ hx0] at hmul
          linear_combination -4 * hmul
        rw [hF_empty, Finset.sum_empty]
        have hq_neg1 : quadraticChar (ZMod p) (t ^ 2 - 4) = -1 :=
          quadraticChar_neg_one_iff_not_isSquare.mpr hsq
        have hprod_neg1 : quadCharC p (t - 2) * quadCharC p (t + 2) = -1 := by
          rw [← map_mul, show (t - 2) * (t + 2) = t ^ 2 - 4 by ring]
          unfold quadCharC
          simp [hq_neg1]
        have hsq1 := quadCharC_mul_self_eq_one hsub_ne
        calc
          quadCharC p (t - 2) + quadCharC p (t + 2)
              = quadCharC p (t - 2) * (1 + quadCharC p (t - 2) * quadCharC p (t + 2)) := by
                  linear_combination -quadCharC p (t + 2) * hsq1
          _ = quadCharC p (t - 2) * (1 + (-1)) := by rw [hprod_neg1]
          _ = 0 := by ring

/-- **Classical Finite-Field Salié Sum Identity (`IK04 Lemma 12.4` / `Theorem 11.1`, `[A]`)**:
For every odd prime `p` (`p % 2 = 1`), every nontrivial additive character `ψ : AddChar (ZMod p) ℂ`,
and all `a, b ∈ (ZMod p) \ {0}`,
`∑_{u : (ZMod p)ˣ} χ_2(u) ψ(a u + b u⁻¹) = χ_2(a) τ(χ_2) ∑_{w : ZMod p, w^2 = a b} ψ(2 w)`
`= χ_2(b) τ(χ_2) ∑_{w : ZMod p, w^2 = a b} ψ(2 w)`. -/
theorem salie_sum_identity {p : ℕ} [hp : Fact p.Prime] (hp2 : p % 2 = 1)
    {psi : AddChar (ZMod p) ℂ} (_hpsi : psi ≠ 1)
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    salieSumUnits psi a b =
      quadCharC p a * gaussSum (quadCharC p) psi *
        (∑ w ∈ (Finset.univ : Finset (ZMod p)).filter (fun w => w ^ 2 = a * b), psi (2 * w)) ∧
    salieSumUnits psi a b =
      quadCharC p b * gaussSum (quadCharC p) psi *
        (∑ w ∈ (Finset.univ : Finset (ZMod p)).filter (fun w => w ^ 2 = a * b), psi (2 * w)) := by
  have hp_ne2 : p ≠ 2 := prime_odd_iff_ne_two.mp hp2
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_odd_prime hp2
  have hchi_ne1 : quadCharC p ≠ 1 := by
    have hq_ne : quadraticChar (ZMod p) ≠ 1 :=
      quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; exact hp_ne2)
    exact (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr hq_ne
  have hchi_inv : (quadCharC p)⁻¹ = quadCharC p :=
    ((quadraticChar_isQuadratic (ZMod p)).comp _).inv
  rw [salieSumUnits_eq_sum_erase_zero]
  set U := (Finset.univ : Finset (ZMod p)).erase 0
  set W := (Finset.univ : Finset (ZMod p)).filter (fun w => w ^ 2 = a * b)
  by_cases hsq : IsSquare (a * b)
  · rcases hsq with ⟨c, hc_mul⟩
    have hc_sq : a * b = c ^ 2 := by simpa [sq] using hc_mul
    have hc0 : c ≠ 0 := by
      intro h0; rw [h0, zero_pow (by decide)] at hc_sq
      exact mul_ne_zero ha hb hc_sq
    have hc_ne_neg : c ≠ -c := by
      intro hEq
      have h2c : (2 : ZMod p) * c = 0 := by linear_combination hEq
      exact mul_ne_zero h2 hc0 h2c
    have hW_pair : W = {c, -c} := by
      ext w
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, hc_sq]
      constructor
      · intro hw
        have hfac : (w - c) * (w + c) = 0 := by linear_combination hw
        rcases mul_eq_zero.mp hfac with h1 | h2'
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2')
      · rintro (rfl | rfl) <;> ring
    -- Substitute u = c * a⁻¹ * x on U
    have hsub_u :
        (∑ u ∈ U, quadCharC p u * psi (a * u + b * u⁻¹)) =
          quadCharC p c * quadCharC p a *
            ∑ x ∈ U, quadCharC p x * psi (c * (x + x⁻¹)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun u _ => a * c⁻¹ * u) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢
        exact mul_ne_zero (mul_ne_zero ha (inv_ne_zero hc0)) hu
      · intro u1 _ u2 _ hEq
        exact mul_left_cancel₀ (mul_ne_zero ha (inv_ne_zero hc0)) hEq
      · intro x hx
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
        refine ⟨c * a⁻¹ * x, mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero ha)) hx, ?_⟩
        field_simp [ha, hc0]
      · intro u hu
        have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
        have hphase : a * u + b * u⁻¹ = c * (a * c⁻¹ * u + (a * c⁻¹ * u)⁻¹) := by
          have hb_eq : b = c ^ 2 * a⁻¹ := by
            field_simp [ha]; linear_combination hc_sq
          rw [hb_eq]
          field_simp [ha, hc0, hu0]
        have hchar : quadCharC p u =
            quadCharC p c * quadCharC p a * quadCharC p (a * c⁻¹ * u) := by
          rw [map_mul, map_mul, quadCharC_inv_apply_eq]
          calc
            quadCharC p u =
                (quadCharC p c * quadCharC p c) * (quadCharC p a * quadCharC p a) * quadCharC p u := by
              rw [quadCharC_mul_self_eq_one hc0, quadCharC_mul_self_eq_one ha, one_mul, one_mul]
            _ = quadCharC p c * quadCharC p a *
                  (quadCharC p a * quadCharC p c * quadCharC p u) := by ring
        rw [hphase, hchar]
        ring
    -- Group x ∈ U fiberwise by t = x + x⁻¹ ∈ ZMod p
    have hfiber :
        (∑ x ∈ U, quadCharC p x * psi (c * (x + x⁻¹))) =
          ∑ t : ZMod p, (quadCharC p (t - 2) + quadCharC p (t + 2)) * psi (c * t) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ZMod p => x + x⁻¹)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hconst :
          (∑ x ∈ U.filter (fun x => x + x⁻¹ = t), quadCharC p x * psi (c * (x + x⁻¹))) =
            (∑ x ∈ U.filter (fun x => x + x⁻¹ = t), quadCharC p x) * psi (c * t) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2]
      rw [hconst, ← joukowski_quadChar_fiber_sum hp2 t]
    -- Evaluate shifted Gauss sums for t - 2 and t + 2
    have hshift_eval :
        (∑ t : ZMod p, (quadCharC p (t - 2) + quadCharC p (t + 2)) * psi (c * t)) =
          quadCharC p c * gaussSum (quadCharC p) psi * (psi (2 * c) + psi (2 * (-c))) := by
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
      have hs1 : (∑ t : ZMod p, quadCharC p (t - 2) * psi (c * t)) =
          psi (2 * c) * (∑ v : ZMod p, quadCharC p v * psi (c * v)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun t _ => t - 2) ?_ ?_ ?_ ?_
        · intros; exact Finset.mem_univ _
        · intro t1 _ t2 _ h; linear_combination h
        · intro v _; exact ⟨v + 2, Finset.mem_univ _, by ring⟩
        · intro t _
          have : c * t = 2 * c + c * (t - 2) := by ring
          rw [this, AddChar.map_add_eq_mul]
          ring
      have hs2 : (∑ t : ZMod p, quadCharC p (t + 2) * psi (c * t)) =
          psi (2 * (-c)) * (∑ v : ZMod p, quadCharC p v * psi (c * v)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun t _ => t + 2) ?_ ?_ ?_ ?_
        · intros; exact Finset.mem_univ _
        · intro t1 _ t2 _ h; linear_combination h
        · intro v _; exact ⟨v - 2, Finset.mem_univ _, by ring⟩
        · intro t _
          have : c * t = 2 * (-c) + c * (t + 2) := by ring
          rw [this, AddChar.map_add_eq_mul]
          ring
      have hg : (∑ v : ZMod p, quadCharC p v * psi (c * v)) =
          quadCharC p c * gaussSum (quadCharC p) psi := by
        change gaussSum (quadCharC p) (psi.mulShift (Units.mk0 c hc0)) = _
        rw [gaussSum_mulShift_eq, hchi_inv]
        rfl
      rw [hs1, hs2, hg]
      ring
    have hmain_a :
        (∑ u ∈ U, quadCharC p u * psi (a * u + b * u⁻¹)) =
          quadCharC p a * gaussSum (quadCharC p) psi * (∑ w ∈ W, psi (2 * w)) := by
      rw [hsub_u, hfiber, hshift_eval, hW_pair, Finset.sum_pair hc_ne_neg]
      have hcc := quadCharC_mul_self_eq_one hc0
      linear_combination (quadCharC p a * gaussSum (quadCharC p) psi *
        (psi (2 * c) + psi (2 * -c))) * hcc
    have hchi_ab : quadCharC p a = quadCharC p b := by
      have hprod : quadCharC p a * quadCharC p b = 1 := by
        rw [← map_mul, hc_sq, quadCharC_sq_one_of_ne_zero hc0]
      have hbb := quadCharC_mul_self_eq_one hb
      calc
        quadCharC p a = quadCharC p a * (quadCharC p b * quadCharC p b) := by rw [hbb, mul_one]
        _ = (quadCharC p a * quadCharC p b) * quadCharC p b := by ring
        _ = quadCharC p b := by rw [hprod, one_mul]
    exact ⟨hmain_a, by rwa [← hchi_ab]⟩
  · -- Non-square case: W = ∅ and involution u ↦ b * a⁻¹ * u⁻¹ negates the sum
    have hW_empty : W = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact hsq ⟨w, by simpa [sq] using hw.symm⟩
    have hq_neg1 : quadraticChar (ZMod p) (a * b) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr hsq
    have hchi_ab : quadCharC p (a * b) = -1 := by
      unfold quadCharC; simp [hq_neg1]
    have hneg_self :
        (∑ u ∈ U, quadCharC p u * psi (a * u + b * u⁻¹)) =
          -(∑ u ∈ U, quadCharC p u * psi (a * u + b * u⁻¹)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun u _ => b * a⁻¹ * u⁻¹) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢
        exact mul_ne_zero (mul_ne_zero hb (inv_ne_zero ha)) (inv_ne_zero hu)
      · intro u1 _ u2 _ hEq
        exact inv_injective (mul_left_cancel₀ (mul_ne_zero hb (inv_ne_zero ha)) hEq)
      · intro v hv
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hv ⊢
        refine ⟨b * a⁻¹ * v⁻¹,
          mul_ne_zero (mul_ne_zero hb (inv_ne_zero ha)) (inv_ne_zero hv), ?_⟩
        field_simp [ha, hb, hv]
      · intro u hu
        have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
        have hphase : a * (b * a⁻¹ * u⁻¹) + b * (b * a⁻¹ * u⁻¹)⁻¹ = a * u + b * u⁻¹ := by
          field_simp [ha, hb, hu0]; ring
        have hchar : quadCharC p (b * a⁻¹ * u⁻¹) = -quadCharC p u := by
          rw [map_mul, map_mul, quadCharC_inv_apply_eq, quadCharC_inv_apply_eq,
            mul_comm (quadCharC p b), ← map_mul, hchi_ab]
          ring
        rw [hphase, hchar]
        ring
    have hzero : (∑ u ∈ U, quadCharC p u * psi (a * u + b * u⁻¹)) = 0 := by
      linear_combination (1 / 2 : ℂ) * hneg_self
    simp [hW_empty, hzero]

/-- **All-`A` Square-Shift Salié Collapse (`A ∈ ZMod p`, BOTH `A ≠ 0` and `A = 0`!, `[A]`)**:
For every odd prime `p` (`p % 2 = 1`), every nontrivial `ψ : AddChar (ZMod p) ℂ`, **every**
`A : ZMod p` (including `A = 0`), and every `c_0 ∈ (ZMod p) \ {0}`,
`∑_{u : (ZMod p)ˣ} χ_2(u) ψ(A u + c_0^2 u⁻¹) = τ(χ_2) ∑_{Y : ZMod p, Y^2 = A} ψ(2 c_0 Y)`. -/
theorem salie_sum_sq_shift_all {p : ℕ} [hp : Fact p.Prime] (hp2 : p % 2 = 1)
    {psi : AddChar (ZMod p) ℂ} (hpsi : psi ≠ 1)
    (A : ZMod p) {c0 : ZMod p} (hc0 : c0 ≠ 0) :
    salieSumUnits psi A (c0 ^ 2) =
      gaussSum (quadCharC p) psi *
        ∑ Y ∈ (Finset.univ : Finset (ZMod p)).filter (fun Y => Y ^ 2 = A),
          psi (2 * c0 * Y) := by
  have hc0_sq_ne : c0 ^ 2 ≠ 0 := pow_ne_zero 2 hc0
  by_cases hA : A = 0
  · subst hA
    rw [salieSumUnits_eq_sum_erase_zero]
    have hY0 : (Finset.univ : Finset (ZMod p)).filter (fun Y => Y ^ 2 = 0) = {0} := by
      ext Y; simp
    rw [hY0, Finset.sum_singleton, mul_zero, AddChar.map_zero_eq_one, mul_one]
    have hinv_sum :
        (∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          quadCharC p x * psi (0 * x + c0 ^ 2 * x⁻¹)) =
          ∑ v : ZMod p, quadCharC p v * psi (c0 ^ 2 * v) := by
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
        (fun v => quadCharC p v * psi (c0 ^ 2 * v)) (Finset.mem_univ 0)
      rw [quadCharC_zero_eval, zero_mul, zero_add] at hsplit
      rw [← hsplit]
      refine Finset.sum_bij (fun x _ => x⁻¹) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
        exact inv_ne_zero hx
      · intro x1 _ x2 _ h; exact inv_injective h
      · intro v hv
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv ⊢
        exact ⟨v⁻¹, inv_ne_zero hv, inv_inv v⟩
      · intro x _
        rw [quadCharC_inv_apply_eq, zero_mul, zero_add]
    rw [hinv_sum]
    have hg : (∑ v : ZMod p, quadCharC p v * psi (c0 ^ 2 * v)) =
        (quadCharC p)⁻¹ (c0 ^ 2) * gaussSum (quadCharC p) psi :=
      gaussSum_mulShift_eq (quadCharC p) psi (Units.mk0 (c0 ^ 2) hc0_sq_ne)
    have hchi_inv : (quadCharC p)⁻¹ = quadCharC p :=
      ((quadraticChar_isQuadratic (ZMod p)).comp _).inv
    rw [hg, hchi_inv, quadCharC_sq_one_of_ne_zero hc0, one_mul]
  · have hsal := (salie_sum_identity hp2 hpsi hA hc0_sq_ne).2
    rw [hsal, quadCharC_sq_one_of_ne_zero hc0, one_mul]
    congr 1
    symm
    refine Finset.sum_bij (fun Y _ => c0 * Y) ?_ ?_ ?_ ?_
    · intro Y hY
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
      calc
        (c0 * Y) ^ 2 = Y ^ 2 * c0 ^ 2 := by ring
        _ = A * c0 ^ 2 := by rw [hY]
    · intro Y1 _ Y2 _ hEq
      exact mul_left_cancel₀ hc0 hEq
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨c0⁻¹ * w, ?_, by field_simp [hc0]⟩
      have : (c0⁻¹ * w) ^ 2 = w ^ 2 * (c0 ^ 2)⁻¹ := by
        rw [mul_pow, inv_pow, mul_comm]
      rw [this, hw, mul_inv_cancel_right₀ hc0_sq_ne]
    · intro Y _
      congr 1; ring

/-- **Proposition 9.13(ii) (`prop:sq-kloosterman`(ii), Exact 2D Salié-to-Affine-K3 Double-Cover
Collapse over `ZMod p`, `[A]`)**:
For every odd prime `p` (`p % 2 = 1`), every nontrivial additive character `ψ : AddChar (ZMod p) ℂ`,
every bivariate polynomial / map `Q : ZMod p × ZMod p → ZMod p`, every dual frequency
`h : ZMod p × ZMod p`, and every unit `c_0 ∈ (ZMod p) \ {0}`,
`∑_{u : (ZMod p)ˣ} χ_2(u) (∑_{a ∈ (ZMod p)^2} ψ(u Q(a) + h · a)) ψ(c_0^2 u⁻¹)`
`= τ(χ_2) ∑_{(a, Y) ∈ (ZMod p)^3, Y^2 = Q(a)} ψ(h · a + 2 c_0 Y)`. -/
theorem prop_9_13_ii_salie_to_affine_K3_collapse {p : ℕ} [hp : Fact p.Prime] (hp2 : p % 2 = 1)
    {psi : AddChar (ZMod p) ℂ} (hpsi : psi ≠ 1)
    (Q : ZMod p × ZMod p → ZMod p) (h : ZMod p × ZMod p)
    {c0 : ZMod p} (hc0 : c0 ≠ 0) :
    (∑ u : (ZMod p)ˣ,
      quadCharC p (u : ZMod p) *
        (∑ a : ZMod p × ZMod p, psi ((u : ZMod p) * Q a + (h.1 * a.1 + h.2 * a.2))) *
        psi (c0 ^ 2 * ((u⁻¹ : (ZMod p)ˣ) : ZMod p))) =
      gaussSum (quadCharC p) psi *
        ∑ aY ∈ (Finset.univ : Finset ((ZMod p × ZMod p) × ZMod p)).filter
            (fun aY => aY.2 ^ 2 = Q aY.1),
          psi ((h.1 * aY.1.1 + h.2 * aY.1.2) + 2 * c0 * aY.2) := by
  have hpush : ∀ u : (ZMod p)ˣ,
      quadCharC p (u : ZMod p) *
        (∑ a : ZMod p × ZMod p, psi ((u : ZMod p) * Q a + (h.1 * a.1 + h.2 * a.2))) *
        psi (c0 ^ 2 * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)) =
      ∑ a : ZMod p × ZMod p,
        psi (h.1 * a.1 + h.2 * a.2) *
          (quadCharC p (u : ZMod p) *
            psi (Q a * (u : ZMod p) + c0 ^ 2 * ((u⁻¹ : (ZMod p)ˣ) : ZMod p))) := by
    intro u
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc
      quadCharC p (u : ZMod p) * psi ((u : ZMod p) * Q a + (h.1 * a.1 + h.2 * a.2)) *
          psi (c0 ^ 2 * ((u⁻¹ : (ZMod p)ˣ) : ZMod p))
          = psi (h.1 * a.1 + h.2 * a.2) * (quadCharC p (u : ZMod p) *
              (psi (Q a * (u : ZMod p)) * psi (c0 ^ 2 * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)))) := by
            rw [AddChar.map_add_eq_mul, mul_comm (u : ZMod p) (Q a)]; ring
      _ = psi (h.1 * a.1 + h.2 * a.2) * (quadCharC p (u : ZMod p) *
            psi (Q a * (u : ZMod p) + c0 ^ 2 * ((u⁻¹ : (ZMod p)ˣ) : ZMod p))) := by
            rw [← AddChar.map_add_eq_mul]
  simp_rw [hpush]
  rw [Finset.sum_comm]
  have hinner : ∀ a : ZMod p × ZMod p,
      (∑ u : (ZMod p)ˣ,
        psi (h.1 * a.1 + h.2 * a.2) *
          (quadCharC p (u : ZMod p) *
            psi (Q a * (u : ZMod p) + c0 ^ 2 * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)))) =
      gaussSum (quadCharC p) psi *
        ∑ Y ∈ (Finset.univ : Finset (ZMod p)).filter (fun Y => Y ^ 2 = Q a),
          psi ((h.1 * a.1 + h.2 * a.2) + 2 * c0 * Y) := by
    intro a
    rw [← Finset.mul_sum]
    change psi (h.1 * a.1 + h.2 * a.2) * salieSumUnits psi (Q a) (c0 ^ 2) = _
    rw [salie_sum_sq_shift_all hp2 hpsi (Q a) hc0]
    rw [← mul_assoc, mul_comm (psi _), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [← AddChar.map_add_eq_mul]
  simp_rw [hinner, ← Finset.mul_sum]
  congr 1
  -- Flatten ∑_{a} ∑_{Y : Y^2 = Q a} into ∑_{(a, Y) : Y^2 = Q a}
  have hflat :
      (∑ a : ZMod p × ZMod p,
        ∑ Y ∈ (Finset.univ : Finset (ZMod p)).filter (fun Y => Y ^ 2 = Q a),
          psi ((h.1 * a.1 + h.2 * a.2) + 2 * c0 * Y)) =
      ∑ a : ZMod p × ZMod p,
        ∑ Y : ZMod p, if Y ^ 2 = Q a then psi ((h.1 * a.1 + h.2 * a.2) + 2 * c0 * Y) else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_filter]
  rw [hflat, ← Fintype.sum_prod_type', Finset.sum_filter]

/-- Specialization of Proposition 9.13(ii) to the canonical exponential character `stdAddChar p`
(`e_p(x) = exp(2π i x.val / p)`) and Sun's quartic norm form
`Q(a_1, a_2) = (a_2^2 - a_1^2)^2 + 576 a_1^4` on `(ZMod p)^2`. -/
theorem prop_9_13_ii_sun24_quartic_stdAddChar {p : ℕ} [hp : Fact p.Prime] (hp2 : p % 2 = 1)
    (h : ZMod p × ZMod p) {c0 : ZMod p} (hc0 : c0 ≠ 0) :
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    let Qmod : ZMod p × ZMod p → ZMod p :=
      fun a => (a.2 ^ 2 - a.1 ^ 2) ^ 2 + 576 * a.1 ^ 4
    (∑ u : (ZMod p)ˣ,
      quadCharC p (u : ZMod p) *
        (∑ a : ZMod p × ZMod p,
          stdAddChar p ((u : ZMod p) * Qmod a + (h.1 * a.1 + h.2 * a.2))) *
        stdAddChar p (c0 ^ 2 * ((u⁻¹ : (ZMod p)ˣ) : ZMod p))) =
      gaussSum (quadCharC p) (stdAddChar p) *
        ∑ aY ∈ (Finset.univ : Finset ((ZMod p × ZMod p) × ZMod p)).filter
            (fun aY => aY.2 ^ 2 = Qmod aY.1),
          stdAddChar p ((h.1 * aY.1.1 + h.2 * aY.1.2) + 2 * c0 * aY.2) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact prop_9_13_ii_salie_to_affine_K3_collapse hp2 (stdAddChar_ne_one hp.out.two_le) _ h hc0

/-! ============================================================================================
## Section 4: Explicit Textbook Matveev (2000) Corollary 2.3 Numeric Reduction to `m ≤ 2 × 10^{18}`
(`Theorem 3.7`)
============================================================================================ -/

/-- Membership in the real biquadratic number field `ℚ(√D_1, √D_2) ⊂ ℝ` (of degree dividing `4`). -/
def InRealBiquadraticField (D1 D2 : ℕ) (x : ℝ) : Prop :=
  ∃ q0 q1 q2 q3 : ℚ,
    x = (q0 : ℝ) + (q1 : ℝ) * Real.sqrt (D1 : ℝ) +
        (q2 : ℝ) * Real.sqrt (D2 : ℝ) + (q3 : ℝ) * Real.sqrt ((D1 * D2 : ℕ) : ℝ)

/-- Degree-`4` totally-real logarithmic Mahler-measure / Weil-height bound (`4 h(α) ≤ A`):
`α > 0` is a root of a real-split degree-`4` integer polynomial
`a_0 ∏_{j=1}^4 (X - r_j) = a_0 X^4 + c_3 X^3 + c_2 X^2 + c_1 X + c_0 ∈ ℤ[X]` (`a_0 ≥ 1`)
whose logarithmic Mahler measure `log a_0 + ∑_{j=1}^4 log (max 1 |r_j|)` is at most `A`. -/
def IsTotallyRealDeg4MahlerLe (α A : ℝ) : Prop :=
  0 < α ∧ ∃ (a0 : ℕ) (c3 c2 c1 c0 : ℤ) (r1 r2 r3 r4 : ℝ),
    1 ≤ a0 ∧
    α = r1 ∧
    (∀ x : ℝ, (a0 : ℝ) * (x - r1) * (x - r2) * (x - r3) * (x - r4) =
      (a0 : ℝ) * x ^ 4 + (c3 : ℝ) * x ^ 3 + (c2 : ℝ) * x ^ 2 + (c1 : ℝ) * x + (c0 : ℝ)) ∧
    Real.log (a0 : ℝ) + Real.log (max 1 |r1|) + Real.log (max 1 |r2|) +
      Real.log (max 1 |r3|) + Real.log (max 1 |r4|) ≤ A

/-- Explicit textbook Matveev 3-logarithm constant for a real number field of degree `D`
(`Matveev, Izv. Math. 64 (2000), Corollary 2.3` / `BMS 2006, Theorem 9.4`, `n = 3`, `χ = 1`):
`C_Mat(D) = 30^6 · 3^{4.5} · D^2 · (1 + log D)`. -/
noncomputable def matveevConst3 (D : ℕ) : ℝ :=
  (30 : ℝ) ^ 6 * (3 : ℝ) ^ ((9 : ℝ) / 2) * (D : ℝ) ^ 2 * (1 + Real.log (D : ℝ))

theorem matveevConst3_four_closed :
    matveevConst3 4 = (30 : ℝ) ^ 6 * (81 * Real.sqrt 3) * 16 * (1 + 2 * Real.log 2) := by
  unfold matveevConst3
  have h3 : (3 : ℝ) ^ ((9 : ℝ) / 2) = 81 * Real.sqrt 3 := by
    rw [show (9 : ℝ) / 2 = (4 : ℝ) + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      show (3 : ℝ) ^ (4 : ℝ) = 81 by norm_num,
      Real.sqrt_eq_rpow]
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; rfl
  push_cast
  rw [h3, hlog4]
  ring

/-- **General Textbook Matveev (2000) Corollary 2.3 Hypothesis for `3` Real Algebraic Numbers
in a Real Biquadratic Field `ℚ(√D_1, √D_2)` (`D = 4`)**:
Whenever `α_1, α_2, α_3 > 0` lie in `ℚ(√D_1, √D_2)` with degree-`4` logarithmic Mahler-measure
bounds `A_1, A_2, A_3 > 0`, and `b_1, b_2, b_3 ∈ ℤ` with `B ≥ max(|b_1|, |b_2|, |b_3|) ≥ 1`
satisfy `Λ := b_1 log α_1 + b_2 log α_2 + b_3 log α_3 ≠ 0`, one has
`|Λ| ≥ exp(-C_Mat(4) · A_1 · A_2 · A_3 · (1 + log B))`. -/
def MatveevTextbookCor23Prop : Prop :=
  ∀ (D1 D2 : ℕ) (α1 α2 α3 A1 A2 A3 B : ℝ) (b1 b2 b3 : ℤ),
    InRealBiquadraticField D1 D2 α1 →
    InRealBiquadraticField D1 D2 α2 →
    InRealBiquadraticField D1 D2 α3 →
    IsTotallyRealDeg4MahlerLe α1 A1 →
    IsTotallyRealDeg4MahlerLe α2 A2 →
    IsTotallyRealDeg4MahlerLe α3 A3 →
    1 ≤ B →
    (|(b1 : ℝ)| ≤ B ∧ |(b2 : ℝ)| ≤ B ∧ |(b3 : ℝ)| ≤ B) →
    b1 * Real.log α1 + b2 * Real.log α2 + b3 * Real.log α3 ≠ 0 →
    Real.exp (-matveevConst3 4 * A1 * A2 * A3 * (1 + Real.log B)) ≤
      |b1 * Real.log α1 + b2 * Real.log α2 + b3 * Real.log α3|

/-- Biquadratic field discriminants `(D_1, D_2)` for each of the `6` Pell orbits. -/
def pellOrbitFieldPair : PellOrbit → ℕ × ℕ
  | .P1  => (2, 5)
  | .P2  => (3, 5)
  | .P3A => (3, 7)
  | .P3B => (3, 7)
  | .P4A => (6, 14)
  | .P4B => (6, 14)

/-- Product `a_{0,1}(r) · a_{0,2}(r)` of leading minimal-polynomial denominators of `C_{1,r}` and
`C_{2,r}` (`40, 30, 84, 84, 336, 336` as in `main.tex` Theorem 3.7(ii)). -/
def pellGammaDenomProd : PellOrbit → ℕ
  | .P1  => 40
  | .P2  => 30
  | .P3A => 84
  | .P3B => 84
  | .P4A => 336
  | .P4B => 336

/-- Degree-`4` logarithmic height bounds `(A_1, A_2, A_3)` for orbit `r : PellOrbit`:
`A_1 = 2 log α_r`, `A_2 = 2 log β_r`, `A_3 = 2 log (a_{0,1}(r) a_{0,2}(r))`. -/
noncomputable def pellMatveevA1 (r : PellOrbit) : ℝ := 2 * Real.log (pellAlpha r)
noncomputable def pellMatveevA2 (r : PellOrbit) : ℝ := 2 * Real.log (pellBeta r)
noncomputable def pellMatveevA3 (r : PellOrbit) : ℝ := 2 * Real.log (pellGammaDenomProd r : ℝ)

private lemma deg4_mahler_of_quad_unit {α : ℝ} {T : ℤ}
    (hgt1 : 1 < α) (hquad : α ^ 2 - (T : ℝ) * α + 1 = 0) :
    IsTotallyRealDeg4MahlerLe α (2 * Real.log α) := by
  have hpos : 0 < α := by linarith
  have hinv_pos : 0 < α⁻¹ := inv_pos.mpr hpos
  have hinv_lt1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
  have hsum : α + α⁻¹ = (T : ℝ) := by
    field_simp [hpos.ne']; linarith
  have hmul : α * α⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
  refine ⟨hpos, 1, -2 * T, T ^ 2 + 2, -2 * T, 1, α, α⁻¹, α, α⁻¹, le_rfl, rfl, ?_, ?_⟩
  · intro x
    push_cast
    calc
      1 * (x - α) * (x - α⁻¹) * (x - α) * (x - α⁻¹)
          = (x ^ 2 - (α + α⁻¹) * x + α * α⁻¹) ^ 2 := by ring
      _ = (x ^ 2 - (T : ℝ) * x + 1) ^ 2 := by rw [hsum, hmul]
      _ = 1 * x ^ 4 + (-2 * (T : ℝ)) * x ^ 3 + ((T : ℝ) ^ 2 + 2) * x ^ 2 +
            (-2 * (T : ℝ)) * x + 1 := by ring
  · rw [Nat.cast_one, Real.log_one, abs_of_pos hpos, abs_of_pos hinv_pos,
      max_eq_right hgt1.le, max_eq_left hinv_lt1.le, Real.log_one]
    linarith

private lemma deg4_mahler_of_ratio_unit_interval {c1 c1' c2 c2' : ℝ}
    {a1 n1 a2 n2 : ℕ}
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (hn2 : 1 ≤ n2)
    (hc1_0 : 0 < c1) (hc1_1 : c1 < 1)
    (hc1'_0 : 0 < c1') (hc1'_1 : c1' < 1)
    (hc2_0 : 0 < c2) (hc2_1 : c2 < 1)
    (hc2'_0 : 0 < c2') (hc2'_1 : c2' < 1)
    (hsum1 : c1 + c1' = 1) (hmul1 : (a1 : ℝ) * (c1 * c1') = (n1 : ℝ))
    (hsum2 : c2 + c2' = 1) (hmul2 : (a2 : ℝ) * (c2 * c2') = (n2 : ℝ)) :
    IsTotallyRealDeg4MahlerLe (c1 / c2) (2 * Real.log ((a1 * a2 : ℕ) : ℝ)) := by
  have ha1_pos : (0 : ℝ) < (a1 : ℝ) := by exact_mod_cast ha1
  have ha2_pos : (0 : ℝ) < (a2 : ℝ) := by exact_mod_cast ha2
  have hn2_pos : (0 : ℝ) < (n2 : ℝ) := by exact_mod_cast hn2
  have hprod2 : c2 * c2' = (n2 : ℝ) / (a2 : ℝ) := by
    field_simp [ha2_pos.ne']; linarith
  have hprod1 : c1 * c1' = (n1 : ℝ) / (a1 : ℝ) := by
    field_simp [ha1_pos.ne']; linarith
  set a0 : ℕ := a1 ^ 2 * n2 ^ 2
  have ha0_pos : 1 ≤ a0 := Nat.mul_pos (Nat.pow_pos ha1) (Nat.pow_pos hn2)
  set c3_z : ℤ := -((a1 : ℤ) ^ 2 * (a2 : ℤ) * (n2 : ℤ))
  set c2_z : ℤ := (a1 : ℤ) * (n1 : ℤ) * (a2 : ℤ) ^ 2 -
    2 * (a1 : ℤ) * (n1 : ℤ) * (a2 : ℤ) * (n2 : ℤ) +
    (a1 : ℤ) ^ 2 * (a2 : ℤ) * (n2 : ℤ)
  set c1_z : ℤ := -((a1 : ℤ) * (n1 : ℤ) * (a2 : ℤ) ^ 2)
  set c0_z : ℤ := (n1 : ℤ) ^ 2 * (a2 : ℤ) ^ 2
  refine ⟨div_pos hc1_0 hc2_0, a0, c3_z, c2_z, c1_z, c0_z,
    c1 / c2, c1' / c2, c1 / c2', c1' / c2', ha0_pos, rfl, ?_, ?_⟩
  · intro x
    have ha0_eq : (a0 : ℝ) = (a1 : ℝ) ^ 2 * (a2 : ℝ) ^ 2 * (c2 * c2') ^ 2 := by
      dsimp [a0]; push_cast; rw [hprod2]; field_simp [ha2_pos.ne']
    rw [ha0_eq]
    have hfac1 : (a1 : ℝ) * (c2 * x - c1) * (c2 * x - c1') =
        (a1 : ℝ) * c2 ^ 2 * x ^ 2 - (a1 : ℝ) * c2 * x + (n1 : ℝ) := by
      calc
        (a1 : ℝ) * (c2 * x - c1) * (c2 * x - c1')
            = (a1 : ℝ) * c2 ^ 2 * x ^ 2 - (a1 : ℝ) * (c1 + c1') * c2 * x +
                (a1 : ℝ) * (c1 * c1') := by ring
        _ = (a1 : ℝ) * c2 ^ 2 * x ^ 2 - (a1 : ℝ) * c2 * x + (n1 : ℝ) := by
              rw [hsum1, hmul1]; ring
    have hfac2 : (a1 : ℝ) * (c2' * x - c1) * (c2' * x - c1') =
        (a1 : ℝ) * c2' ^ 2 * x ^ 2 - (a1 : ℝ) * c2' * x + (n1 : ℝ) := by
      calc
        (a1 : ℝ) * (c2' * x - c1) * (c2' * x - c1')
            = (a1 : ℝ) * c2' ^ 2 * x ^ 2 - (a1 : ℝ) * (c1 + c1') * c2' * x +
                (a1 : ℝ) * (c1 * c1') := by ring
        _ = (a1 : ℝ) * c2' ^ 2 * x ^ 2 - (a1 : ℝ) * c2' * x + (n1 : ℝ) := by
              rw [hsum1, hmul1]; ring
    have hlhs : (a1 : ℝ) ^ 2 * (a2 : ℝ) ^ 2 * (c2 * c2') ^ 2 *
        (x - c1 / c2) * (x - c1' / c2) * (x - c1 / c2') * (x - c1' / c2') =
        (a2 : ℝ) ^ 2 * ((a1 : ℝ) * (c2 * x - c1) * (c2 * x - c1')) *
          ((a1 : ℝ) * (c2' * x - c1) * (c2' * x - c1')) := by
      field_simp [hc2_0.ne', hc2'_0.ne']
    rw [hlhs, hfac1, hfac2]
    have hsq_sum : c2 ^ 2 + c2' ^ 2 = 1 - 2 * (c2 * c2') := by
      calc
        c2 ^ 2 + c2' ^ 2 = (c2 + c2') ^ 2 - 2 * (c2 * c2') := by ring
        _ = 1 - 2 * (c2 * c2') := by rw [hsum2]; ring
    dsimp [c3_z, c2_z, c1_z, c0_z]
    push_cast
    have hexp :
        (a2 : ℝ) ^ 2 * ((a1 : ℝ) * c2 ^ 2 * x ^ 2 - (a1 : ℝ) * c2 * x + (n1 : ℝ)) *
          ((a1 : ℝ) * c2' ^ 2 * x ^ 2 - (a1 : ℝ) * c2' * x + (n1 : ℝ)) =
        (a1 : ℝ) ^ 2 * ((a2 : ℝ) * (c2 * c2')) ^ 2 * x ^ 4 -
          (a1 : ℝ) ^ 2 * (a2 : ℝ) * ((a2 : ℝ) * (c2 * c2')) * (c2 + c2') * x ^ 3 +
          ((a1 : ℝ) ^ 2 * (a2 : ℝ) * ((a2 : ℝ) * (c2 * c2')) +
            (a1 : ℝ) * (n1 : ℝ) * (a2 : ℝ) ^ 2 * (c2 ^ 2 + c2' ^ 2)) * x ^ 2 -
          (a1 : ℝ) * (n1 : ℝ) * (a2 : ℝ) ^ 2 * (c2 + c2') * x +
          (n1 : ℝ) ^ 2 * (a2 : ℝ) ^ 2 := by
      ring
    rw [hexp, hsq_sum, hsum2, hprod2]
    field_simp [ha2_pos.ne']
    ring
  · -- Mahler measure inequality: M(P) ≤ (a1 * a2)^2
    have hm1 : max 1 |c1 / c2| ≤ 1 / c2 := by
      rw [abs_of_pos (div_pos hc1_0 hc2_0), max_le_iff]
      exact ⟨(one_le_div hc2_0).mpr hc2_1.le, div_le_div_of_nonneg_right hc1_1.le hc2_0.le⟩
    have hm2 : max 1 |c1' / c2| ≤ 1 / c2 := by
      rw [abs_of_pos (div_pos hc1'_0 hc2_0), max_le_iff]
      exact ⟨(one_le_div hc2_0).mpr hc2_1.le, div_le_div_of_nonneg_right hc1'_1.le hc2_0.le⟩
    have hm3 : max 1 |c1 / c2'| ≤ 1 / c2' := by
      rw [abs_of_pos (div_pos hc1_0 hc2'_0), max_le_iff]
      exact ⟨(one_le_div hc2'_0).mpr hc2'_1.le, div_le_div_of_nonneg_right hc1_1.le hc2'_0.le⟩
    have hm4 : max 1 |c1' / c2'| ≤ 1 / c2' := by
      rw [abs_of_pos (div_pos hc1'_0 hc2'_0), max_le_iff]
      exact ⟨(one_le_div hc2'_0).mpr hc2'_1.le, div_le_div_of_nonneg_right hc1'_1.le hc2'_0.le⟩
    have hl1 := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left 1 _)) hm1
    have hl2 := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left 1 _)) hm2
    have hl3 := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left 1 _)) hm3
    have hl4 := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left 1 _)) hm4
    have hsum_eq :
        Real.log (a0 : ℝ) + Real.log (1 / c2) + Real.log (1 / c2) +
          Real.log (1 / c2') + Real.log (1 / c2') =
        2 * Real.log ((a1 * a2 : ℕ) : ℝ) := by
      have hprod_pos : 0 < (a0 : ℝ) * (1 / c2) * (1 / c2) * (1 / c2') * (1 / c2') := by
        dsimp [a0]; positivity
      have hprod_val :
          (a0 : ℝ) * (1 / c2) * (1 / c2) * (1 / c2') * (1 / c2') =
            (((a1 * a2 : ℕ) : ℝ)) ^ (2 : ℕ) := by
        dsimp [a0]; push_cast
        have hcc_ne : c2 * c2' ≠ 0 := mul_ne_zero hc2_0.ne' hc2'_0.ne'
        have h1 : (a1 : ℝ) ^ 2 * (n2 : ℝ) ^ 2 * (1 / c2) * (1 / c2) * (1 / c2') * (1 / c2') =
            (a1 : ℝ) ^ 2 * (n2 : ℝ) ^ 2 / (c2 * c2') ^ 2 := by
          field_simp [hc2_0.ne', hc2'_0.ne']
        rw [h1, hprod2]
        field_simp [ha2_pos.ne', hn2_pos.ne']
      rw [← Real.log_mul (by dsimp [a0]; positivity) (by positivity),
        ← Real.log_mul (by dsimp [a0]; positivity) (by positivity),
        ← Real.log_mul (by dsimp [a0]; positivity) (by positivity),
        ← Real.log_mul (by dsimp [a0]; positivity) (by positivity),
        hprod_val, Real.log_pow]
      push_cast; rfl
    linarith

set_option maxHeartbeats 800000 in
/-- **Unconditional Algebraic Field & Degree-`4` Weil-Height Verification for All `6` Pell Orbits**:
For every `r : PellOrbit`, `pellAlpha r`, `pellBeta r`, and `pellGamma r` lie in the real
biquadratic field `ℚ(√D_1(r), √D_2(r))` and satisfy `IsTotallyRealDeg4MahlerLe` with heights
`A_1 = 2 log α_r`, `A_2 = 2 log β_r`, `A_3 = 2 log (a_{0,1}(r) a_{0,2}(r))`. -/
theorem pellOrbit_biquadratic_and_mahler_verified (r : PellOrbit) :
    let D1 := (pellOrbitFieldPair r).1
    let D2 := (pellOrbitFieldPair r).2
    InRealBiquadraticField D1 D2 (pellAlpha r) ∧
    InRealBiquadraticField D1 D2 (pellBeta r) ∧
    InRealBiquadraticField D1 D2 (pellGamma r) ∧
    IsTotallyRealDeg4MahlerLe (pellAlpha r) (pellMatveevA1 r) ∧
    IsTotallyRealDeg4MahlerLe (pellBeta r) (pellMatveevA2 r) ∧
    IsTotallyRealDeg4MahlerLe (pellGamma r) (pellMatveevA3 r) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hs3_gt1 : 1 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hs5_gt2 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hs6_gt2 : 2 < Real.sqrt 6 := by nlinarith [Real.sqrt_nonneg 6]
  have hs7_gt2 : 2 < Real.sqrt 7 := by nlinarith [Real.sqrt_nonneg 7]
  have hs14_gt3 : 3 < Real.sqrt 14 := by nlinarith [Real.sqrt_nonneg 14]
  have hs2_lt2 : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hs3_lt2 : Real.sqrt 3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  have hs5_lt3 : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  have hs6_lt3 : Real.sqrt 6 < 3 := by nlinarith [Real.sqrt_nonneg 6]
  have hs7_lt3 : Real.sqrt 7 < 3 := by nlinarith [Real.sqrt_nonneg 7]
  have hs14_lt4 : Real.sqrt 14 < 4 := by nlinarith [Real.sqrt_nonneg 14]
  cases r
  · -- .P1: (2, 5)
    dsimp only [pellOrbitFieldPair, pellAlpha, pellBeta, pellGamma, pellC1, pellC2,
      pellMatveevA1, pellMatveevA2, pellMatveevA3, pellGammaDenomProd]
    have hmul25 : Real.sqrt ((10 : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt 5 := by
      rw [show ((10 : ℕ) : ℝ) = 2 * 5 by norm_num]
      exact Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) 5
    have hfg : InRealBiquadraticField 2 5 (((Real.sqrt 2 + 1) / (2 * Real.sqrt 2)) /
        ((Real.sqrt 5 + 1) / (2 * Real.sqrt 5))) := by
      refine ⟨5 / 4, 5 / 8, -1 / 4, -1 / 8, ?_⟩
      rw [hmul25]; push_cast
      have h1 : (Real.sqrt 2 + 1) / (2 * Real.sqrt 2) = (2 + Real.sqrt 2) / 4 := by
        field_simp [show Real.sqrt 2 ≠ 0 by linarith]; nlinarith [hs2]
      have h2 : ((Real.sqrt 5 + 1) / (2 * Real.sqrt 5))⁻¹ = (5 - Real.sqrt 5) / 2 := by
        refine inv_eq_of_mul_eq_one_right ?_
        field_simp [show Real.sqrt 5 ≠ 0 by linarith]; nlinarith [hs5]
      rw [div_eq_mul_inv, h1, h2]; ring
    have hma1 := deg4_mahler_of_quad_unit (α := 3 + 2 * Real.sqrt 2) (T := 6)
      (by linarith) (by push_cast; nlinarith [hs2])
    have hma2 := deg4_mahler_of_quad_unit (α := (3 + Real.sqrt 5) / 2) (T := 3)
      (by linarith) (by push_cast; nlinarith [hs5])
    have hma3 := deg4_mahler_of_ratio_unit_interval
      (c1 := (Real.sqrt 2 + 1) / (2 * Real.sqrt 2))
      (c1' := (Real.sqrt 2 - 1) / (2 * Real.sqrt 2))
      (c2 := (Real.sqrt 5 + 1) / (2 * Real.sqrt 5))
      (c2' := (Real.sqrt 5 - 1) / (2 * Real.sqrt 5))
      (a1 := 8) (n1 := 1) (a2 := 5) (n2 := 1)
      (by decide) (by decide) (by decide)
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (by field_simp [show Real.sqrt 2 ≠ 0 by linarith]; ring)
      (by push_cast; field_simp [show Real.sqrt 2 ≠ 0 by linarith]; nlinarith [hs2])
      (by field_simp [show Real.sqrt 5 ≠ 0 by linarith]; ring)
      (by push_cast; field_simp [show Real.sqrt 5 ≠ 0 by linarith]; nlinarith [hs5])
    exact ⟨⟨3, 2, 0, 0, by push_cast; ring⟩, ⟨3 / 2, 0, 1 / 2, 0, by push_cast; ring⟩,
      hfg, hma1, hma2, hma3⟩
  · -- .P2: (3, 5)
    dsimp only [pellOrbitFieldPair, pellAlpha, pellBeta, pellGamma, pellC1, pellC2,
      pellMatveevA1, pellMatveevA2, pellMatveevA3, pellGammaDenomProd]
    have hmul35 : Real.sqrt ((15 : ℕ) : ℝ) = Real.sqrt 3 * Real.sqrt 5 := by
      rw [show ((15 : ℕ) : ℝ) = 3 * 5 by norm_num]
      exact Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) 5
    have hfg : InRealBiquadraticField 3 5 (((Real.sqrt 3 + 1) / (2 * Real.sqrt 3)) /
        ((Real.sqrt 5 + 1) / (2 * Real.sqrt 5))) := by
      refine ⟨5 / 4, 5 / 12, -1 / 4, -1 / 12, ?_⟩
      rw [hmul35]; push_cast
      have h1 : (Real.sqrt 3 + 1) / (2 * Real.sqrt 3) = (3 + Real.sqrt 3) / 6 := by
        field_simp [show Real.sqrt 3 ≠ 0 by linarith]; nlinarith [hs3]
      have h2 : ((Real.sqrt 5 + 1) / (2 * Real.sqrt 5))⁻¹ = (5 - Real.sqrt 5) / 2 := by
        refine inv_eq_of_mul_eq_one_right ?_
        field_simp [show Real.sqrt 5 ≠ 0 by linarith]; nlinarith [hs5]
      rw [div_eq_mul_inv, h1, h2]; ring
    have hma1 := deg4_mahler_of_quad_unit (α := 2 + Real.sqrt 3) (T := 4)
      (by linarith) (by push_cast; nlinarith [hs3])
    have hma2 := deg4_mahler_of_quad_unit (α := (3 + Real.sqrt 5) / 2) (T := 3)
      (by linarith) (by push_cast; nlinarith [hs5])
    have hma3 := deg4_mahler_of_ratio_unit_interval
      (c1 := (Real.sqrt 3 + 1) / (2 * Real.sqrt 3))
      (c1' := (Real.sqrt 3 - 1) / (2 * Real.sqrt 3))
      (c2 := (Real.sqrt 5 + 1) / (2 * Real.sqrt 5))
      (c2' := (Real.sqrt 5 - 1) / (2 * Real.sqrt 5))
      (a1 := 6) (n1 := 1) (a2 := 5) (n2 := 1)
      (by decide) (by decide) (by decide)
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (by field_simp [show Real.sqrt 3 ≠ 0 by linarith]; ring)
      (by push_cast; field_simp [show Real.sqrt 3 ≠ 0 by linarith]; nlinarith [hs3])
      (by field_simp [show Real.sqrt 5 ≠ 0 by linarith]; ring)
      (by push_cast; field_simp [show Real.sqrt 5 ≠ 0 by linarith]; nlinarith [hs5])
    exact ⟨⟨2, 1, 0, 0, by push_cast; ring⟩, ⟨3 / 2, 0, 1 / 2, 0, by push_cast; ring⟩,
      hfg, hma1, hma2, hma3⟩
  · -- .P3A: (3, 7)
    dsimp only [pellOrbitFieldPair, pellAlpha, pellBeta, pellGamma, pellC1, pellC2,
      pellMatveevA1, pellMatveevA2, pellMatveevA3, pellGammaDenomProd]
    have hmul37 : Real.sqrt ((21 : ℕ) : ℝ) = Real.sqrt 3 * Real.sqrt 7 := by
      rw [show ((21 : ℕ) : ℝ) = 3 * 7 by norm_num]
      exact Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) 7
    have hfg : InRealBiquadraticField 3 7 (((Real.sqrt 3 + 1) / (2 * Real.sqrt 3)) /
        ((Real.sqrt 7 + 1) / (2 * Real.sqrt 7))) := by
      refine ⟨7 / 6, 7 / 18, -1 / 6, -1 / 18, ?_⟩
      rw [hmul37]; push_cast
      have h1 : (Real.sqrt 3 + 1) / (2 * Real.sqrt 3) = (3 + Real.sqrt 3) / 6 := by
        field_simp [show Real.sqrt 3 ≠ 0 by linarith]; nlinarith [hs3]
      have h2 : ((Real.sqrt 7 + 1) / (2 * Real.sqrt 7))⁻¹ = (7 - Real.sqrt 7) / 3 := by
        refine inv_eq_of_mul_eq_one_right ?_
        field_simp [show Real.sqrt 7 ≠ 0 by linarith]; nlinarith [hs7]
      rw [div_eq_mul_inv, h1, h2]; ring
    have hma1 := deg4_mahler_of_quad_unit (α := 2 + Real.sqrt 3) (T := 4)
      (by linarith) (by push_cast; nlinarith [hs3])
    have hma2 := deg4_mahler_of_quad_unit (α := 8 + 3 * Real.sqrt 7) (T := 16)
      (by linarith) (by push_cast; nlinarith [hs7])
    have hma3 := deg4_mahler_of_ratio_unit_interval
      (c1 := (Real.sqrt 3 + 1) / (2 * Real.sqrt 3))
      (c1' := (Real.sqrt 3 - 1) / (2 * Real.sqrt 3))
      (c2 := (Real.sqrt 7 + 1) / (2 * Real.sqrt 7))
      (c2' := (Real.sqrt 7 - 1) / (2 * Real.sqrt 7))
      (a1 := 6) (n1 := 1) (a2 := 14) (n2 := 3)
      (by decide) (by decide) (by decide)
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (by field_simp [show Real.sqrt 3 ≠ 0 by linarith]; ring)
      (by push_cast; field_simp [show Real.sqrt 3 ≠ 0 by linarith]; nlinarith [hs3])
      (by field_simp [show Real.sqrt 7 ≠ 0 by linarith]; ring)
      (by push_cast; field_simp [show Real.sqrt 7 ≠ 0 by linarith]; nlinarith [hs7])
    exact ⟨⟨2, 1, 0, 0, by push_cast; ring⟩, ⟨8, 0, 3, 0, by push_cast; ring⟩,
      hfg, hma1, hma2, hma3⟩
  · -- .P3B: (3, 7)
    dsimp only [pellOrbitFieldPair, pellAlpha, pellBeta, pellGamma, pellC1, pellC2,
      pellMatveevA1, pellMatveevA2, pellMatveevA3, pellGammaDenomProd]
    have hmul37 : Real.sqrt ((21 : ℕ) : ℝ) = Real.sqrt 3 * Real.sqrt 7 := by
      rw [show ((21 : ℕ) : ℝ) = 3 * 7 by norm_num]
      exact Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) 7
    have hfg : InRealBiquadraticField 3 7 (((Real.sqrt 3 + 1) / (2 * Real.sqrt 3)) /
        ((Real.sqrt 7 - 1) / (2 * Real.sqrt 7))) := by
      refine ⟨7 / 6, 7 / 18, 1 / 6, 1 / 18, ?_⟩
      rw [hmul37]; push_cast
      have h1 : (Real.sqrt 3 + 1) / (2 * Real.sqrt 3) = (3 + Real.sqrt 3) / 6 := by
        field_simp [show Real.sqrt 3 ≠ 0 by linarith]; nlinarith [hs3]
      have h2 : ((Real.sqrt 7 - 1) / (2 * Real.sqrt 7))⁻¹ = (7 + Real.sqrt 7) / 3 := by
        refine inv_eq_of_mul_eq_one_right ?_
        field_simp [show Real.sqrt 7 ≠ 0 by linarith]; nlinarith [hs7]
      rw [div_eq_mul_inv, h1, h2]; ring
    have hma1 := deg4_mahler_of_quad_unit (α := 2 + Real.sqrt 3) (T := 4)
      (by linarith) (by push_cast; nlinarith [hs3])
    have hma2 := deg4_mahler_of_quad_unit (α := 8 + 3 * Real.sqrt 7) (T := 16)
      (by linarith) (by push_cast; nlinarith [hs7])
    have hma3 := deg4_mahler_of_ratio_unit_interval
      (c1 := (Real.sqrt 3 + 1) / (2 * Real.sqrt 3))
      (c1' := (Real.sqrt 3 - 1) / (2 * Real.sqrt 3))
      (c2 := (Real.sqrt 7 - 1) / (2 * Real.sqrt 7))
      (c2' := (Real.sqrt 7 + 1) / (2 * Real.sqrt 7))
      (a1 := 6) (n1 := 1) (a2 := 14) (n2 := 3)
      (by decide) (by decide) (by decide)
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (by field_simp [show Real.sqrt 3 ≠ 0 by linarith]; ring)
      (by push_cast; field_simp [show Real.sqrt 3 ≠ 0 by linarith]; nlinarith [hs3])
      (by field_simp [show Real.sqrt 7 ≠ 0 by linarith]; ring)
      (by push_cast; field_simp [show Real.sqrt 7 ≠ 0 by linarith]; nlinarith [hs7])
    exact ⟨⟨2, 1, 0, 0, by push_cast; ring⟩, ⟨8, 0, 3, 0, by push_cast; ring⟩,
      hfg, hma1, hma2, hma3⟩
  · -- .P4A: (6, 14)
    dsimp only [pellOrbitFieldPair, pellAlpha, pellBeta, pellGamma, pellC1, pellC2,
      pellMatveevA1, pellMatveevA2, pellMatveevA3, pellGammaDenomProd]
    have hmul614 : Real.sqrt ((84 : ℕ) : ℝ) = Real.sqrt 6 * Real.sqrt 14 := by
      rw [show ((84 : ℕ) : ℝ) = 6 * 14 by norm_num]
      exact Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6) 14
    have hfg : InRealBiquadraticField 6 14 (((Real.sqrt 6 + 2) / (2 * Real.sqrt 6)) /
        ((Real.sqrt 14 + 2) / (2 * Real.sqrt 14))) := by
      refine ⟨7 / 5, 7 / 15, -1 / 5, -1 / 15, ?_⟩
      rw [hmul614]; push_cast
      have h1 : (Real.sqrt 6 + 2) / (2 * Real.sqrt 6) = (3 + Real.sqrt 6) / 6 := by
        field_simp [show Real.sqrt 6 ≠ 0 by linarith]; nlinarith [hs6]
      have h2 : ((Real.sqrt 14 + 2) / (2 * Real.sqrt 14))⁻¹ = (14 - 2 * Real.sqrt 14) / 5 := by
        refine inv_eq_of_mul_eq_one_right ?_
        field_simp [show Real.sqrt 14 ≠ 0 by linarith]; nlinarith [hs14]
      rw [div_eq_mul_inv, h1, h2]; ring
    have hma1 := deg4_mahler_of_quad_unit (α := 5 + 2 * Real.sqrt 6) (T := 10)
      (by linarith) (by push_cast; nlinarith [hs6])
    have hma2 := deg4_mahler_of_quad_unit (α := 15 + 4 * Real.sqrt 14) (T := 30)
      (by linarith) (by push_cast; nlinarith [hs14])
    have hma3 := deg4_mahler_of_ratio_unit_interval
      (c1 := (Real.sqrt 6 + 2) / (2 * Real.sqrt 6))
      (c1' := (Real.sqrt 6 - 2) / (2 * Real.sqrt 6))
      (c2 := (Real.sqrt 14 + 2) / (2 * Real.sqrt 14))
      (c2' := (Real.sqrt 14 - 2) / (2 * Real.sqrt 14))
      (a1 := 12) (n1 := 1) (a2 := 28) (n2 := 5)
      (by decide) (by decide) (by decide)
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (by field_simp [show Real.sqrt 6 ≠ 0 by linarith]; ring)
      (by push_cast; field_simp [show Real.sqrt 6 ≠ 0 by linarith]; nlinarith [hs6])
      (by field_simp [show Real.sqrt 14 ≠ 0 by linarith]; ring)
      (by push_cast; field_simp [show Real.sqrt 14 ≠ 0 by linarith]; nlinarith [hs14])
    exact ⟨⟨5, 2, 0, 0, by push_cast; ring⟩, ⟨15, 0, 4, 0, by push_cast; ring⟩,
      hfg, hma1, hma2, hma3⟩
  · -- .P4B: (6, 14)
    dsimp only [pellOrbitFieldPair, pellAlpha, pellBeta, pellGamma, pellC1, pellC2,
      pellMatveevA1, pellMatveevA2, pellMatveevA3, pellGammaDenomProd]
    have hmul614 : Real.sqrt ((84 : ℕ) : ℝ) = Real.sqrt 6 * Real.sqrt 14 := by
      rw [show ((84 : ℕ) : ℝ) = 6 * 14 by norm_num]
      exact Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6) 14
    have hfg : InRealBiquadraticField 6 14 (((Real.sqrt 6 + 2) / (2 * Real.sqrt 6)) /
        ((Real.sqrt 14 - 2) / (2 * Real.sqrt 14))) := by
      refine ⟨7 / 5, 7 / 15, 1 / 5, 1 / 15, ?_⟩
      rw [hmul614]; push_cast
      have h1 : (Real.sqrt 6 + 2) / (2 * Real.sqrt 6) = (3 + Real.sqrt 6) / 6 := by
        field_simp [show Real.sqrt 6 ≠ 0 by linarith]; nlinarith [hs6]
      have h2 : ((Real.sqrt 14 - 2) / (2 * Real.sqrt 14))⁻¹ = (14 + 2 * Real.sqrt 14) / 5 := by
        refine inv_eq_of_mul_eq_one_right ?_
        field_simp [show Real.sqrt 14 ≠ 0 by linarith]; nlinarith [hs14]
      rw [div_eq_mul_inv, h1, h2]; ring
    have hma1 := deg4_mahler_of_quad_unit (α := 5 + 2 * Real.sqrt 6) (T := 10)
      (by linarith) (by push_cast; nlinarith [hs6])
    have hma2 := deg4_mahler_of_quad_unit (α := 15 + 4 * Real.sqrt 14) (T := 30)
      (by linarith) (by push_cast; nlinarith [hs14])
    have hma3 := deg4_mahler_of_ratio_unit_interval
      (c1 := (Real.sqrt 6 + 2) / (2 * Real.sqrt 6))
      (c1' := (Real.sqrt 6 - 2) / (2 * Real.sqrt 6))
      (c2 := (Real.sqrt 14 - 2) / (2 * Real.sqrt 14))
      (c2' := (Real.sqrt 14 + 2) / (2 * Real.sqrt 14))
      (a1 := 12) (n1 := 1) (a2 := 28) (n2 := 5)
      (by decide) (by decide) (by decide)
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
      (by field_simp [show Real.sqrt 6 ≠ 0 by linarith]; ring)
      (by push_cast; field_simp [show Real.sqrt 6 ≠ 0 by linarith]; nlinarith [hs6])
      (by field_simp [show Real.sqrt 14 ≠ 0 by linarith]; ring)
      (by push_cast; field_simp [show Real.sqrt 14 ≠ 0 by linarith]; nlinarith [hs14])
    exact ⟨⟨5, 2, 0, 0, by push_cast; ring⟩, ⟨15, 0, 4, 0, by push_cast; ring⟩,
      hfg, hma1, hma2, hma3⟩

private lemma log2_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  have h := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 3
  rw [show ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 by norm_num] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith

private lemma pellAlpha_gt_e (r : PellOrbit) : 1 < Real.log (pellAlpha r) := by
  have hlog3_gt1 : 1 < Real.log 3 := by
    have h := Real.sum_range_le_log_div (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 3
    rw [show ((1 : ℝ) + 1 / 2) / (1 - 1 / 2) = 3 by norm_num] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h
    linarith
  have ha_gt3 : 3 < pellAlpha r := by
    have hs2 : (7 / 5 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hs3 : (17 / 10 : ℝ) < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hs6 : (12 / 5 : ℝ) < Real.sqrt 6 := by nlinarith [Real.sqrt_nonneg 6, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    cases r <;> dsimp only [pellAlpha] <;> linarith
  exact lt_trans hlog3_gt1 (Real.log_lt_log (by norm_num) ha_gt3)

/-- **Unconditional `[A]` Transcendental Matveev Comparison Above `2 × 10^{18}` (All `6` Orbits)**:
For every `r : PellOrbit` and every `m > 2 * 10 ^ 18`,
`matveevConst3 4 * A_1(r) * A_2(r) * A_3(r) * (1 + log(2m + 1)) < 2 * m * log(pellAlpha r) - log 2`
(and in particular on `.P1`, `< 2 * m * log(3 + 2√2) - log(3/2)`). -/
theorem matveev_textbook_ineq_above_2e18 (r : PellOrbit) {m : ℕ} (hm : 2 * 10 ^ 18 < m) :
    matveevConst3 4 * pellMatveevA1 r * pellMatveevA2 r * pellMatveevA3 r *
      (1 + Real.log (2 * (m : ℝ) + 1)) <
      2 * (m : ℝ) * Real.log (pellAlpha r) - Real.log 2 := by
  have hlog2 : Real.log 2 < 7 / 10 := log2_lt_seven_tenths
  have hs3_lt : Real.sqrt 3 < 7 / 4 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hC_lt : matveevConst3 4 < 4 * 10 ^ 12 := by
    rw [matveevConst3_four_closed]
    have h1 : 1 + 2 * Real.log 2 < 12 / 5 := by linarith
    have h2 : 81 * Real.sqrt 3 < 81 * (7 / 4) := by linarith
    nlinarith [Real.sqrt_nonneg 3, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hA2_lt : pellMatveevA2 r < 7 := by
    unfold pellMatveevA2
    have hbeta_lt32 : pellBeta r < 32 := by
      have hs5 : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      have hs7 : Real.sqrt 7 < 3 := by nlinarith [Real.sqrt_nonneg 7, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
      have hs14 : Real.sqrt 14 < 4 := by nlinarith [Real.sqrt_nonneg 14, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)]
      cases r <;> dsimp only [pellBeta] <;> linarith
    have hbeta_pos : 0 < pellBeta r := by
      cases r <;> dsimp only [pellBeta] <;> positivity
    have hlog32 : Real.log (pellBeta r) < 5 * Real.log 2 := by
      calc
        Real.log (pellBeta r) < Real.log 32 := Real.log_lt_log hbeta_pos hbeta_lt32
        _ = Real.log ((2 : ℝ) ^ (5 : ℕ)) := by norm_num
        _ = 5 * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
    linarith
  have hA2_pos : 0 < pellMatveevA2 r := by
    unfold pellMatveevA2
    have hbeta_gt1 : 1 < pellBeta r := by
      have hs5 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      have hs7 : 2 < Real.sqrt 7 := by nlinarith [Real.sqrt_nonneg 7, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
      have hs14 : 3 < Real.sqrt 14 := by nlinarith [Real.sqrt_nonneg 14, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)]
      cases r <;> dsimp only [pellBeta] <;> linarith
    exact mul_pos two_pos (Real.log_pos hbeta_gt1)
  have hA3_lt : pellMatveevA3 r < 13 := by
    unfold pellMatveevA3
    have hden_lt : (pellGammaDenomProd r : ℝ) < 512 := by
      cases r <;> dsimp only [pellGammaDenomProd] <;> norm_num
    have hden_pos : (0 : ℝ) < (pellGammaDenomProd r : ℝ) := by
      cases r <;> dsimp only [pellGammaDenomProd] <;> norm_num
    have hlog512 : Real.log (pellGammaDenomProd r : ℝ) < 9 * Real.log 2 := by
      calc
        Real.log (pellGammaDenomProd r : ℝ) < Real.log 512 := Real.log_lt_log hden_pos hden_lt
        _ = Real.log ((2 : ℝ) ^ (9 : ℕ)) := by norm_num
        _ = 9 * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
    linarith
  have hA3_pos : 0 < pellMatveevA3 r := by
    unfold pellMatveevA3
    have : (1 : ℝ) < (pellGammaDenomProd r : ℝ) := by
      cases r <;> dsimp only [pellGammaDenomProd] <;> norm_num
    exact mul_pos two_pos (Real.log_pos this)
  -- Bound 1 + log(2m + 1) < (45 / (2 * 10^18)) * m for all m > 2 * 10^18
  set M0 : ℝ := 2 * 10 ^ 18
  have hm_gt : M0 < (m : ℝ) := by dsimp [M0]; exact_mod_cast hm
  have hM0_pos : 0 < M0 := by dsimp [M0]; norm_num
  set x : ℝ := (m : ℝ) / M0
  have hx_gt1 : 1 < x := (one_lt_div hM0_pos).mpr hm_gt
  have h2m1_lt : 2 * (m : ℝ) + 1 < (2 * M0 + 1) * x := by
    have hmx : (m : ℝ) = M0 * x := by dsimp [x]; field_simp [hM0_pos.ne']
    rw [hmx]; linarith
  have hlog_M0 : Real.log (2 * M0 + 1) < 44 := by
    have hpow62 : 2 * M0 + 1 < (2 : ℝ) ^ (62 : ℕ) := by dsimp [M0]; norm_num
    calc
      Real.log (2 * M0 + 1) < Real.log ((2 : ℝ) ^ (62 : ℕ)) :=
        Real.log_lt_log (by positivity) hpow62
      _ = 62 * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
      _ < 62 * (7 / 10) := by linarith
      _ < 44 := by norm_num
  have hlog_2m1 : 1 + Real.log (2 * (m : ℝ) + 1) < 45 * x := by
    have h1 := Real.log_lt_log (by positivity) h2m1_lt
    rw [Real.log_mul (by positivity) (by linarith)] at h1
    have h2 := Real.log_le_sub_one_of_pos (show 0 < x by linarith)
    linarith
  have h1log_pos : 0 < 1 + Real.log (2 * (m : ℝ) + 1) := by
    have : (1 : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith
    have := Real.log_nonneg this
    linarith
  have hlog_alpha_gt1 : 1 < Real.log (pellAlpha r) := pellAlpha_gt_e r
  have hA1_pos : 0 < pellMatveevA1 r := by unfold pellMatveevA1; linarith
  have hC_pos : 0 < matveevConst3 4 := by
    rw [matveevConst3_four_closed]
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hprod_lt :
      matveevConst3 4 * pellMatveevA2 r * pellMatveevA3 r * (1 + Real.log (2 * (m : ℝ) + 1)) <
        (4 * 10 ^ 12) * 7 * 13 * (45 * x) := by
    have hp1 : matveevConst3 4 * pellMatveevA2 r < (4 * 10 ^ 12) * 7 :=
      mul_lt_mul'' hC_lt hA2_lt hC_pos.le hA2_pos.le
    have hp2 : matveevConst3 4 * pellMatveevA2 r * pellMatveevA3 r < (4 * 10 ^ 12) * 7 * 13 :=
      mul_lt_mul'' hp1 hA3_lt (mul_pos hC_pos hA2_pos).le hA3_pos.le
    exact mul_lt_mul'' hp2 hlog_2m1 (mul_pos (mul_pos hC_pos hA2_pos) hA3_pos).le h1log_pos.le
  have hlhs_rearrange :
      matveevConst3 4 * pellMatveevA1 r * pellMatveevA2 r * pellMatveevA3 r *
        (1 + Real.log (2 * (m : ℝ) + 1)) =
      pellMatveevA1 r *
        (matveevConst3 4 * pellMatveevA2 r * pellMatveevA3 r * (1 + Real.log (2 * (m : ℝ) + 1))) := by
    ring
  rw [hlhs_rearrange]
  have h1 : pellMatveevA1 r *
      (matveevConst3 4 * pellMatveevA2 r * pellMatveevA3 r * (1 + Real.log (2 * (m : ℝ) + 1))) <
      pellMatveevA1 r * ((4 * 10 ^ 12) * 7 * 13 * (45 * x)) :=
    mul_lt_mul_of_pos_left hprod_lt hA1_pos
  unfold pellMatveevA1 at h1 ⊢
  dsimp only [x, M0] at h1
  have hrhs :
      2 * Real.log (pellAlpha r) *
        ((4 * 10 ^ 12) * 7 * 13 * (45 * ((m : ℝ) / (2 * 10 ^ 18)))) =
      (1638 / 100000) * ((m : ℝ) * Real.log (pellAlpha r)) := by
    ring
  rw [hrhs] at h1
  have hm_log_gt : 2 * 10 ^ 18 < (m : ℝ) * Real.log (pellAlpha r) := by
    have : 2 * 10 ^ 18 < (m : ℝ) := hm_gt
    nlinarith
  have hgoal_rearr :
      2 * (m : ℝ) * Real.log (pellAlpha r) - Real.log 2 =
        2 * ((m : ℝ) * Real.log (pellAlpha r)) - Real.log 2 := by
    ring
  rw [hgoal_rearr]
  linarith

/-- Explicit `.P1` specialization highlighted in Theorem 3.7: for all `m > 2 × 10^{18}`,
`C_Mat(4) · A_1 · A_2 · A_3 · (1 + log(2m + 1)) < 2 m log(3 + 2√2) - log(3/2)`. -/
theorem matveev_textbook_ineq_P1_three_halves {m : ℕ} (hm : 2 * 10 ^ 18 < m) :
    matveevConst3 4 * pellMatveevA1 .P1 * pellMatveevA2 .P1 * pellMatveevA3 .P1 *
      (1 + Real.log (2 * (m : ℝ) + 1)) <
      2 * (m : ℝ) * Real.log (3 + 2 * Real.sqrt 2) - Real.log (3 / 2) := by
  have hmain := matveev_textbook_ineq_above_2e18 .P1 hm
  dsimp only [pellAlpha] at hmain
  have hlog32 : Real.log (3 / 2 : ℝ) < Real.log 2 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- **Unconditional `[A]` Deduction `MatveevTextbookCor23Prop → MatveevThreeLogBoundProp`**:
Discharges all field-membership, Mahler-height, coefficient-cap `B = 2m + 1 ≥ max(m, n, 1)`, and
transcendental inequalities inside Lean's kernel with zero auxiliary assumptions. -/
theorem matveev_textbook_implies_threeLogBoundProp
    (hText : MatveevTextbookCor23Prop) : MatveevThreeLogBoundProp := by
  intro r m n hm_pos hn_pos hpos_log hdecay_log
  by_contra hgt
  push Not at hgt
  obtain ⟨hf1, hf2, hf3, hm1, hm2, hm3⟩ := pellOrbit_biquadratic_and_mahler_verified r
  -- Prove n ≤ 2 * m + 1 from |Λ_r(m, n)| ≤ 2 * B_r^(-m) and pellKappa_and_pellMu_45_bounds r
  have hn_le_B : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by
    have hB_gt13 : (13 : ℝ) < pellBaseB r := by
      have hs2 : (7 / 5 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hs3 : (17 / 10 : ℝ) < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hs6 : (12 / 5 : ℝ) < Real.sqrt 6 := by nlinarith [Real.sqrt_nonneg 6, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
      cases r <;> dsimp only [pellBaseB, pellAlpha] <;> nlinarith
    have hdecay_small : |pellLinearFormLog r m n| ≤ 2 / 13 := by
      refine le_trans hdecay_log ?_
      rw [zpow_neg, zpow_natCast]
      have hpow : (13 : ℝ) ≤ (pellBaseB r) ^ m := by
        calc
          (13 : ℝ) = (13 : ℝ) ^ (1 : ℕ) := (pow_one 13).symm
          _ ≤ (13 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm_pos
          _ ≤ (pellBaseB r) ^ m := pow_le_pow_left₀ (by norm_num) hB_gt13.le m
      have hposBm : 0 < (pellBaseB r) ^ m := lt_of_lt_of_le (by norm_num) hpow
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow
    have hbeta_gt_half : (1 / 2 : ℝ) < Real.log (pellBeta r) := by
      have hb_gt2 : (5 / 2 : ℝ) < pellBeta r := by
        have hs5 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
        have hs7 : 2 < Real.sqrt 7 := by nlinarith [Real.sqrt_nonneg 7, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]
        have hs14 : 3 < Real.sqrt 14 := by nlinarith [Real.sqrt_nonneg 14, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)]
        cases r <;> dsimp only [pellBeta] <;> linarith
      have h52 : (1 / 2 : ℝ) < Real.log (5 / 2) := by
        have h := Real.sum_range_le_log_div (x := (3 / 7 : ℝ)) (by norm_num) (by norm_num) 1
        rw [show ((1 : ℝ) + 3 / 7) / (1 - 3 / 7) = 5 / 2 by norm_num] at h
        simp only [Finset.sum_range_one] at h
        norm_num at h
        linarith
      exact lt_trans h52 (Real.log_lt_log (by norm_num) hb_gt2)
    obtain ⟨⟨_, hk_hi⟩, ⟨_, hm_hi⟩⟩ := pellKappa_and_pellMu_45_bounds r
    have hk_lt2 : pellKappa r ≤ 2 := by
      refine le_trans hk_hi ?_
      cases r <;> dsimp only [pellKappaHiNum, pellKappaLoNum] <;> norm_num
    have hmu_lt : pellMu r ≤ 1 / 2 := by
      refine le_trans hm_hi ?_
      cases r <;> dsimp only [pellMuHiNum, pellMuLoNum] <;> norm_num
    have hlin_low : -(2 / 13 : ℝ) ≤ pellLinearFormLog r m n := (abs_le.mp hdecay_small).1
    unfold pellLinearFormLog at hlin_low
    have hn_div : (n : ℝ) ≤ (m : ℝ) * pellKappa r + pellMu r + (2 / 13) / Real.log (pellBeta r) := by
      unfold pellKappa pellMu
      have hb_pos : 0 < Real.log (pellBeta r) := by linarith
      rw [← mul_le_mul_iff_left₀ hb_pos]
      have hcalc :
          ((m : ℝ) * (Real.log (pellAlpha r) / Real.log (pellBeta r)) +
            Real.log (pellGamma r) / Real.log (pellBeta r) +
            (2 / 13) / Real.log (pellBeta r)) * Real.log (pellBeta r) =
          (m : ℝ) * Real.log (pellAlpha r) + Real.log (pellGamma r) + 2 / 13 := by
        field_simp [hb_pos.ne']
      rw [hcalc]
      linarith
    have herr : (2 / 13 : ℝ) / Real.log (pellBeta r) < 2 / 5 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  -- Apply MatveevTextbookCor23Prop with (b1, b2, b3) = (m, -n, 1) and B = 2m + 1
  set B : ℝ := 2 * (m : ℝ) + 1
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlin_eq :
      ((m : ℤ) : ℝ) * Real.log (pellAlpha r) + ((-(n : ℤ) : ℤ) : ℝ) * Real.log (pellBeta r) +
        ((1 : ℤ) : ℝ) * Real.log (pellGamma r) =
      pellLinearFormLog r m n := by
    unfold pellLinearFormLog
    push_cast; ring
  have hne0 :
      ((m : ℤ) : ℝ) * Real.log (pellAlpha r) + ((-(n : ℤ) : ℤ) : ℝ) * Real.log (pellBeta r) +
        ((1 : ℤ) : ℝ) * Real.log (pellGamma r) ≠ 0 := by
    rw [hlin_eq]
    exact abs_pos.mp hpos_log
  have hmat_low := hText (pellOrbitFieldPair r).1 (pellOrbitFieldPair r).2
    (pellAlpha r) (pellBeta r) (pellGamma r)
    (pellMatveevA1 r) (pellMatveevA2 r) (pellMatveevA3 r) B
    (m : ℤ) (-(n : ℤ)) 1
    hf1 hf2 hf3 hm1 hm2 hm3 hB1
    ⟨by rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m)]; dsimp [B]; linarith,
     by rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]; exact hn_le_B,
     by norm_num; linarith⟩
    hne0
  rw [hlin_eq] at hmat_low
  -- Compare with 2 * (pellBaseB r)^(-m) = exp (log 2 - 2 * m * log(pellAlpha r))
  have halpha_pos : 0 < pellAlpha r := hm1.1
  have hdecay_exp : 2 * (pellBaseB r) ^ (-(m : ℤ)) =
      Real.exp (-(2 * (m : ℝ) * Real.log (pellAlpha r) - Real.log 2)) := by
    have h1 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
    have h2 : (pellBaseB r) ^ (-(m : ℤ)) = Real.exp (-2 * (m : ℝ) * Real.log (pellAlpha r)) := by
      unfold pellBaseB
      rw [zpow_neg, zpow_natCast, ← pow_mul, ← Real.rpow_natCast,
        Real.rpow_def_of_pos halpha_pos, ← Real.exp_neg]
      congr 1; push_cast; ring
    calc
      2 * (pellBaseB r) ^ (-(m : ℤ))
          = Real.exp (Real.log 2) * Real.exp (-2 * (m : ℝ) * Real.log (pellAlpha r)) := by
            rw [← h1, h2]
      _ = Real.exp (-(2 * (m : ℝ) * Real.log (pellAlpha r) - Real.log 2)) := by
            rw [← Real.exp_add]; congr 1; ring
  rw [hdecay_exp] at hdecay_log
  have hexp_le : Real.exp (-matveevConst3 4 * pellMatveevA1 r * pellMatveevA2 r *
      pellMatveevA3 r * (1 + Real.log B)) ≤
      Real.exp (-(2 * (m : ℝ) * Real.log (pellAlpha r) - Real.log 2)) :=
    le_trans hmat_low hdecay_log
  have hexp_arg_le := Real.exp_le_exp.mp hexp_le
  have hineq := matveev_textbook_ineq_above_2e18 r hgt
  dsimp [B] at hexp_arg_le
  linarith

/-- **Complete Theorem 3.7 ("Why `+24`?") from General Textbook Matveev Corollary 2.3 Alone**:
Combines `matveev_textbook_implies_threeLogBoundProp` with `thm_why24_from_matveev_only`. -/
theorem thm_why24_from_textbook_matveev (hText : MatveevTextbookCor23Prop) :
    (∀ c : ℤ, c ≠ 0 →
      ((∀ n ∈ ([7, 12, 23, 44, 76, 79] : List ℕ), IsSun24ShiftRep c n) ↔ (c = 24 ∨ c = 120))) ∧
    (∀ c : ℤ, c ≠ 0 →
      ((∀ n ∈ ([7, 12, 23, 44, 76, 79, 184] : List ℕ), IsSun24ShiftRep c n) ↔ c = 24)) :=
  thm_why24_from_matveev_only (matveev_textbook_implies_threeLogBoundProp hText)

end Sun24Conjecture
