module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Sun24Conjecture.BasicAndScaling
public import Sun24Conjecture.AnalyticSieveAndSalieUpgrade
public import Sun24Conjecture.NewBreakthroughsK123

@[expose] public section

/-!
# Linear-Sieve ODE Kernels, Richert Quartic Threshold Positivity, and Prime-Square Local Series

This module establishes two complete `[A]` (zero-hypothesis, zero-`sorry`, zero-custom-axiom,
zero-untrusted-native-tactic) formal upgrades for Z.-W. Sun's 24-conjecture paper:

1. **Real-Analytic Linear-Sieve Kernels `F_0(s), f_0(s)`, Delay-Differential Equations, Strict
   Monotonicity, Halberstam–Richert Optimum, & Certified Richert Positivity at `g = 14 / 5`
   (`Proposition 10.31(i)`, `Theorem 9.13(ii)`)**:
   * Integral-defined normalized Rosser–Iwaniec kernels `sieveF0_low`, `sievef0_mid`,
     `sieveF0_mid`, `sievef0_high`, and unified piecewise functions `sieveF0` on `(0, 5]` and
     `sievef0` on `(0, 6]`, together with exact equivalence to `linearSieveUpperF0` and
     `linearSieveLowerF0`;
   * Exact knot agreement (`sievef0_mid 2 = 0`, `sieveF0_mid 3 = sieveF0_low 3 = 2/3`,
     `sievef0_high 4 = sievef0_mid 4`), continuity on `(0, 5]` and `(0, 6]`, and exact
     differential-difference equations `d/ds (s f_0(s)) = F_0(s - 1)` and
     `d/ds (s F_0(s)) = f_0(s - 1)`;
   * Certified two-sided rational `Real.log` brackets for `log 2, log 3, log 5, log 7`
     (including `Real.log 3 < 4 / 3`), strict monotonicity `StrictMonoOn sievef0_mid (Icc 2 4)`,
     and strict antitone decay `StrictAntiOn sieveF0 (Ioc 0 5)` via pure real calculus;
   * Exact FTC evaluation of Richert's 1-step linear-sieve functional `richertM3_1 g (1/4) U`
     into the Halberstam–Richert threshold function `g_HR(U)`, proof via `HasDerivAt` that
     `g_HR` attains its strict global maximum on `(1/4, 1)` uniquely at `U_* = 27 / 28` with
     `g_HR(27 / 28) = 1 + log 7 / log 3 = log 21 / log 3 < 14 / 5`, and certified proof
     `richert_M3_pos_at_quartic_threshold` that `richertM3_1 (14/5) (1/5) (49/50) > 3 / 100 > 0`
     (formally certifying `θ_3^Rich < 5 / 14` inside Lean's kernel).

2. **Exact Prime-Square Local Singular Series `δ_p(p^2)` over `ZMod p` and `ℚ`
   (`Proposition 9.18(ii)`)**:
   * Finite-field projective root count `projRootCountQ p` (`z_p`) and affine zero fiber count
     `affineZeroCountQ p` (`N_p(0)`) of `Q(a, b) = (b^2 - a^2)^2 + 576 a^4` over `ZMod p`;
   * Exact projective-to-affine zero count identity `affineZeroCountQ p = 1 + projRootCountQ p * (p - 1)`
     for every prime `p`, polynomial root bound `projRootCountQ p ≤ 4`, even-root classification
     `projRootCountQ p ∈ {0, 2, 4}` for all primes `p ∉ {2, 577}`, exact vanishing
     `projRootCountQ p = 0` (`affineZeroCountQ p = 1`) for `p % 4 = 3, p ≠ 3`, and exact
     ramified evaluation `projRootCountQ 577 = 3`, `affineZeroCountQ 577 = 1729`;
   * Exact 4-term prime-square local factor `deltaPrimeSq` over `ℚ`, closed forms `1 + 1 / p`
     (`p % 4 = 3, p ≠ 3`) and `(1 - 1 / p)(1 + z_p / p + 2 / p^2)` (`ε_p = +1`), uniform
     two-sided bounds `1 - 1 / p < δ_p(p^2) < 1 + 3 / p` and `δ_p(p^2) ∈ (4 / 5, 8 / 5)` for
     every prime `p ≥ 5` (discharging `z_p` directly from `ZMod p`), and exact ramified local
     identities at `2, 3, 577`.
-/

namespace Sun24Conjecture

open scoped BigOperators Topology
open Filter MeasureTheory Set

/-! ============================================================================================
## Part 1: Normalized Rosser–Iwaniec Linear-Sieve Kernels, Delay ODEs, and Strict Monotonicity
============================================================================================ -/

/-- Low-range normalized upper linear-sieve kernel `F_0(s) = 2 / s` (`0 < s ≤ 3`). -/
noncomputable def sieveF0_low (s : ℝ) : ℝ :=
  2 / s

/-- Mid-range normalized lower linear-sieve kernel `f_0(s) = (2 / s) log(s - 1)` (`2 ≤ s ≤ 4`). -/
noncomputable def sievef0_mid (s : ℝ) : ℝ :=
  (2 / s) * Real.log (s - 1)

/-- Mid-range normalized upper linear-sieve kernel
`F_0(s) = (2 / s) (1 + ∫_2^{s-1} log(u - 1) / u du)` (`3 ≤ s ≤ 5`). -/
noncomputable def sieveF0_mid (s : ℝ) : ℝ :=
  (2 / s) * (1 + ∫ u in (2 : ℝ)..(s - 1), Real.log (u - 1) / u)

/-- High-range normalized lower linear-sieve kernel
`f_0(s) = (1 / s) (2 log 3 + ∫_4^s F_0(t - 1) dt)` (`4 ≤ s ≤ 6`). -/
noncomputable def sievef0_high (s : ℝ) : ℝ :=
  (1 / s) * (2 * Real.log 3 + ∫ t in (4 : ℝ)..s, sieveF0_mid (t - 1))

/-- Unified normalized Rosser–Iwaniec upper linear-sieve function `F_0(s)` on `(0, 5]`. -/
noncomputable def sieveF0 (s : ℝ) : ℝ :=
  if s ≤ 3 then sieveF0_low s else sieveF0_mid s

/-- Unified normalized Rosser–Iwaniec lower linear-sieve function `f_0(s)` on `(0, 6]`. -/
noncomputable def sievef0 (s : ℝ) : ℝ :=
  if s ≤ 2 then 0
  else if s ≤ 4 then sievef0_mid s
  else sievef0_high s

private lemma hasDerivAt_congr_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hfg : ∀ u, f u = g u) (hd : f' = g') :
    HasDerivAt g g' x := by
  have hfun : f = g := funext hfg
  subst hfun hd
  exact hf

/-- Exact dilogarithm representation of `sieveF0_mid s` for all `s > 2`. -/
theorem sieveF0_mid_eq_dilog {s : ℝ} (hs : 2 < s) :
    sieveF0_mid s = (2 / s) * (1 + dilogSieveKernelI1 (s - 1)) := by
  unfold sieveF0_mid
  rw [integral_log_sub_one_div_eq_I1 (by linarith : 1 < s - 1)]

/-- Boundary vanishing of `sievef0_mid` at `s = 2`: `f_0(2) = 0`. -/
theorem sievef0_mid_two : sievef0_mid 2 = 0 := by
  unfold sievef0_mid
  norm_num

/-- Exact knot agreement of `sieveF0_mid` and `sieveF0_low` at `s = 3`: `F_0(3) = 2 / 3`. -/
theorem sieveF0_mid_three_eq_low :
    sieveF0_mid 3 = sieveF0_low 3 ∧ sieveF0_mid 3 = 2 / 3 := by
  unfold sieveF0_mid sieveF0_low
  rw [show (3 : ℝ) - 1 = 2 by norm_num, intervalIntegral.integral_same]
  norm_num

/-- Exact knot agreement of `sievef0_high` and `sievef0_mid` at `s = 4`: `f_0(4) = (1 / 2) log 3`. -/
theorem sievef0_high_four_eq_mid :
    sievef0_high 4 = sievef0_mid 4 ∧ sievef0_high 4 = (1 / 2 : ℝ) * Real.log 3 := by
  unfold sievef0_high sievef0_mid
  rw [intervalIntegral.integral_same, show (4 : ℝ) - 1 = 3 by norm_num]
  constructor <;> ring

/-- Agreement of `sieveF0` with `linearSieveUpperF0` across `(0, 5]`. -/
theorem sieveF0_eq_linearSieveUpperF0 {s : ℝ} (hs5 : s ≤ 5) :
    sieveF0 s = linearSieveUpperF0 s := by
  unfold sieveF0 linearSieveUpperF0
  by_cases hs3 : s ≤ 3
  · simp [hs3, sieveF0_low]
  · simp only [hs3, hs5, ↓reduceIte]
    rw [sieveF0_mid_eq_dilog (by linarith)]
    unfold dilogSieveKernelI1
    ring

/-- Agreement of `sievef0` with `linearSieveLowerF0` for all `s : ℝ`. -/
theorem sievef0_eq_linearSieveLowerF0 (s : ℝ) :
    sievef0 s = linearSieveLowerF0 s := by
  unfold sievef0 linearSieveLowerF0
  by_cases hs2 : s ≤ 2
  · simp [hs2]
  · by_cases hs4 : s ≤ 4
    · simp [hs2, hs4, sievef0_mid]
    · simp only [hs2, hs4, ↓reduceIte, sievef0_high]
      congr 2
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht4 : 4 ≤ t := by
        rw [Set.uIcc_of_le (by linarith : (4 : ℝ) ≤ s)] at ht
        exact ht.1
      rw [sieveF0_mid_eq_dilog (by linarith)]
      unfold linearSieveUpperF0Le5
      by_cases ht3 : t - 1 ≤ 3
      · have ht_eq : t = 4 := by linarith
        subst ht_eq
        simp [show (4 : ℝ) - 1 - 1 = 2 by norm_num, dilogSieveKernelI1_two]
      · simp [ht3]

/-- Globally continuous extension of `(s - 1) ↦ dilogSieveKernelI1 (max 3 s - 1)`, which vanishes
for `s ≤ 3` (`dilogSieveKernelI1 2 = 0`) and equals `dilogSieveKernelI1 (s - 1)` for `s ≥ 3`. -/
theorem sieveF0_eq_max_dilog {s : ℝ} :
    sieveF0 s = (2 / s) * (1 + dilogSieveKernelI1 (max 3 s - 1)) := by
  unfold sieveF0
  by_cases hs3 : s ≤ 3
  · simp only [hs3, ↓reduceIte, max_eq_left hs3, show (3 : ℝ) - 1 = 2 by norm_num,
      dilogSieveKernelI1_two, add_zero, mul_one, sieveF0_low]
  · push Not at hs3
    simp only [not_le.mpr hs3, ↓reduceIte, max_eq_right hs3.le]
    exact sieveF0_mid_eq_dilog (by linarith)

/-- `sieveF0` is continuous on `(0, ∞)` (and in particular on `(0, 5]`). -/
theorem continuousOn_sieveF0_Ioi : ContinuousOn sieveF0 (Set.Ioi 0) := by
  have hI1_diff : DifferentiableOn ℝ (fun s : ℝ => dilogSieveKernelI1 s) (Set.Ioi 1) :=
    fun x hx => (hasDerivAt_dilogSieveKernelI1 hx).differentiableAt.differentiableWithinAt
  have hI1_comp : Continuous (fun s : ℝ => dilogSieveKernelI1 (max 3 s - 1)) :=
    hI1_diff.continuousOn.comp_continuous (by fun_prop) (fun s => by
      simp only [Set.mem_Ioi]
      linarith [le_max_left (3 : ℝ) s])
  have hEq : ∀ s, sieveF0 s = (2 / s) * (1 + dilogSieveKernelI1 (max 3 s - 1)) :=
    fun _ => sieveF0_eq_max_dilog
  rw [funext hEq]
  refine ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))
  exact ContinuousOn.div continuousOn_const continuousOn_id (fun x hx => ne_of_gt hx)

theorem continuousOn_sieveF0 : ContinuousOn sieveF0 (Set.Ioc 0 5) :=
  continuousOn_sieveF0_Ioi.mono (fun _ hx => hx.1)

/-- **Exact Differential-Difference Equation on `(2, ∞)` (`(s f_0(s))' = F_0(s - 1)`)**:
For every `s > 2`, `HasDerivAt (fun x => x * sievef0_mid x) (sieveF0_low (s - 1)) s`. -/
theorem hasDerivAt_mul_sievef0_mid {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x => x * sievef0_mid x) (sieveF0_low (s - 1)) s := by
  have hEq : (fun x : ℝ => x * sievef0_mid x) =ᶠ[𝓝 s] (fun x : ℝ => 2 * Real.log (x - 1)) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    rw [Set.mem_Ioi] at hx
    unfold sievef0_mid
    have hx0 : x ≠ 0 := by linarith
    field_simp [hx0]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
  have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 s :=
    hasDerivAt_congr_eq ((hasDerivAt_id s).sub_const 1) (fun _ => rfl) rfl
  refine hasDerivAt_congr_eq
    (((Real.hasDerivAt_log (show s - 1 ≠ 0 by linarith)).comp s hsub).const_mul 2)
    (fun _ => rfl) ?_
  unfold sieveF0_low
  ring

/-- **Exact Differential-Difference Equation on `(3, ∞)` (`(s F_0(s))' = f_0(s - 1)`)**:
For every `s > 3`, `HasDerivAt (fun x => x * sieveF0_mid x) (sievef0_mid (s - 1)) s`. -/
theorem hasDerivAt_mul_sieveF0_mid {s : ℝ} (hs : 3 < s) :
    HasDerivAt (fun x => x * sieveF0_mid x) (sievef0_mid (s - 1)) s := by
  have hEq : (fun x : ℝ => x * sieveF0_mid x) =ᶠ[𝓝 s]
      (fun x : ℝ => 2 * (1 + dilogSieveKernelI1 (x - 1))) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    rw [Set.mem_Ioi] at hx
    rw [sieveF0_mid_eq_dilog (by linarith)]
    have hx0 : x ≠ 0 := by linarith
    field_simp [hx0]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
  have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 s :=
    hasDerivAt_congr_eq ((hasDerivAt_id s).sub_const 1) (fun _ => rfl) rfl
  have hI := (hasDerivAt_dilogSieveKernelI1 (x := s - 1) (by linarith)).comp s hsub
  refine hasDerivAt_congr_eq (((hasDerivAt_const s (1 : ℝ)).add hI).const_mul 2)
    (fun _ => rfl) ?_
  unfold sievef0_mid
  have hsub2 : s - 1 - 1 = s - 2 := by ring
  rw [hsub2]
  ring

/-- Unified representation of `x * sievef0 x` across `[2, 6]` as a single integral of the
continuous function `t ↦ sieveF0 (t - 1)`. -/
theorem mul_sievef0_eq_integral_sieveF0 {s : ℝ} (hs2 : 2 ≤ s) :
    s * sievef0 s = 2 * Real.log 3 + ∫ t in (4 : ℝ)..s, sieveF0 (t - 1) := by
  have hs_ne : s ≠ 0 := by linarith
  unfold sievef0
  by_cases hle2 : s ≤ 2
  · have hs_eq : s = 2 := le_antisymm hle2 hs2
    subst hs_eq
    simp only [le_refl, ↓reduceIte, mul_zero]
    have hcongr : ∫ t in (4 : ℝ)..2, sieveF0 (t - 1) = ∫ t in (4 : ℝ)..2, (2 / (t - 1)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_ge (by norm_num : (2 : ℝ) ≤ 4)] at ht
      unfold sieveF0 sieveF0_low
      have : t - 1 ≤ 3 := by linarith [ht.2]
      simp [this]
    rw [hcongr]
    have hd : ∀ t ∈ Set.uIcc (4 : ℝ) 2,
        HasDerivAt (fun u : ℝ => 2 * Real.log (u - 1)) (2 / (t - 1)) t := by
      intro t ht
      rw [Set.uIcc_of_ge (by norm_num : (2 : ℝ) ≤ 4)] at ht
      have hsub : HasDerivAt (fun u : ℝ => u - 1) 1 t :=
        hasDerivAt_congr_eq ((hasDerivAt_id t).sub_const 1) (fun _ => rfl) rfl
      exact hasDerivAt_congr_eq
        (((Real.hasDerivAt_log (show t - 1 ≠ 0 by linarith [ht.1])).comp t hsub).const_mul 2)
        (fun _ => rfl) (by ring)
    have hcont : ContinuousOn (fun t : ℝ => 2 / (t - 1)) (Set.uIcc (4 : ℝ) 2) := by
      refine ContinuousOn.div continuousOn_const (by fun_prop) fun t ht => ?_
      rw [Set.uIcc_of_ge (by norm_num : (2 : ℝ) ≤ 4)] at ht
      linarith [ht.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    norm_num
  · by_cases hle4 : s ≤ 4
    · simp only [hle2, hle4, ↓reduceIte, sievef0_mid]
      have hmul : s * (2 / s * Real.log (s - 1)) = 2 * Real.log (s - 1) := by
        field_simp [hs_ne]
      rw [hmul]
      have hcongr : ∫ t in (4 : ℝ)..s, sieveF0 (t - 1) = ∫ t in (4 : ℝ)..s, (2 / (t - 1)) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_ge hle4] at ht
        unfold sieveF0 sieveF0_low
        have : t - 1 ≤ 3 := by linarith [ht.2]
        simp [this]
      rw [hcongr]
      have hd : ∀ t ∈ Set.uIcc (4 : ℝ) s,
          HasDerivAt (fun u : ℝ => 2 * Real.log (u - 1)) (2 / (t - 1)) t := by
        intro t ht
        rw [Set.uIcc_of_ge hle4] at ht
        have hsub : HasDerivAt (fun u : ℝ => u - 1) 1 t :=
          hasDerivAt_congr_eq ((hasDerivAt_id t).sub_const 1) (fun _ => rfl) rfl
        exact hasDerivAt_congr_eq
          (((Real.hasDerivAt_log (show t - 1 ≠ 0 by linarith [ht.1])).comp t hsub).const_mul 2)
          (fun _ => rfl) (by ring)
      have hcont : ContinuousOn (fun t : ℝ => 2 / (t - 1)) (Set.uIcc (4 : ℝ) s) := by
        refine ContinuousOn.div continuousOn_const (by fun_prop) fun t ht => ?_
        rw [Set.uIcc_of_ge hle4] at ht
        linarith [ht.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
      norm_num
    · simp only [hle2, hle4, ↓reduceIte, sievef0_high]
      have hmul : s * (1 / s * (2 * Real.log 3 + ∫ t in (4 : ℝ)..s, sieveF0_mid (t - 1))) =
          2 * Real.log 3 + ∫ t in (4 : ℝ)..s, sieveF0_mid (t - 1) := by
        field_simp [hs_ne]
      rw [hmul]
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith : (4 : ℝ) ≤ s)] at ht
      unfold sieveF0
      by_cases ht3 : t - 1 ≤ 3
      · have ht_eq : t = 4 := by linarith [ht.1]
        subst ht_eq
        simp [show (4 : ℝ) - 1 = 3 by norm_num, sieveF0_mid_three_eq_low.1]
      · simp [ht3]

/-- **Unified Delay-Differential Equation Across `(2, ∞)` (Including the Knot `s = 4`!)**:
For every `s > 2`, `HasDerivAt (fun x => x * sievef0 x) (sieveF0 (s - 1)) s`. -/
theorem hasDerivAt_mul_sievef0_of_gt_two {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x => x * sievef0 x) (sieveF0 (s - 1)) s := by
  -- Globally continuous extension of t ↦ sieveF0 (t - 1) agreeing on [2, ∞)
  let g : ℝ → ℝ := fun t => (2 / max 1 (t - 1)) * (1 + dilogSieveKernelI1 (max 3 (t - 1) - 1))
  have hg_cont : Continuous g := by
    have hI1_diff : DifferentiableOn ℝ dilogSieveKernelI1 (Set.Ioi 1) :=
      fun x hx => (hasDerivAt_dilogSieveKernelI1 hx).differentiableAt.differentiableWithinAt
    have hI1_c : Continuous (fun t : ℝ => dilogSieveKernelI1 (max 3 (t - 1) - 1)) :=
      hI1_diff.continuousOn.comp_continuous (by fun_prop) (fun t => by
        simp only [Set.mem_Ioi]
        linarith [le_max_left (3 : ℝ) (t - 1)])
    refine Continuous.mul ?_ (by fun_prop)
    exact Continuous.div continuous_const (by fun_prop)
      (fun t => ne_of_gt (lt_of_lt_of_le one_pos (le_max_left 1 (t - 1))))
  have hEq : (fun x : ℝ => x * sievef0 x) =ᶠ[𝓝 s]
      (fun x : ℝ => 2 * Real.log 3 + ∫ t in (4 : ℝ)..x, g t) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    rw [Set.mem_Ioi] at hx
    rw [mul_sievef0_eq_integral_sieveF0 hx.le]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht2 : 2 ≤ t := by
      rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have ht1 : 1 ≤ t - 1 := by linarith
    dsimp [g]
    rw [max_eq_right ht1, ← sieveF0_eq_max_dilog]
  have hgs : g s = sieveF0 (s - 1) := by
    dsimp [g]
    rw [max_eq_right (by linarith : (1 : ℝ) ≤ s - 1), ← sieveF0_eq_max_dilog]
  rw [← hgs]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
  have hint : HasDerivAt (fun x : ℝ => ∫ t in (4 : ℝ)..x, g t) (g s) s :=
    intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 4 s)
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter
      hg_cont.continuousAt
  exact hasDerivAt_congr_eq ((hasDerivAt_const s (2 * Real.log 3)).add hint)
    (fun _ => rfl) (zero_add _)

/-! ### Certified Rational `Real.log` Brackets & Strict Monotonicity of `f_0` and `F_0` -/

/-- Certified `[A]` rational bracket `6931 / 10000 < log 2 < 6932 / 10000`. -/
theorem log_two_rational_bounds :
    (6931 : ℝ) / 10000 < Real.log 2 ∧ Real.log 2 < (6932 : ℝ) / 10000 := by
  have hlo := Real.sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 5
  have hhi := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 5
  rw [show ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 by norm_num] at hlo hhi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlo hhi
  norm_num at hlo hhi
  exact ⟨by linarith, by linarith⟩

private lemma log_two_tight_bounds :
    (69313 : ℝ) / 100000 < Real.log 2 ∧ Real.log 2 < (69317 : ℝ) / 100000 := by
  have hlo := Real.sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 5
  have hhi := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 5
  rw [show ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 by norm_num] at hlo hhi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlo hhi
  norm_num at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- Certified `[A]` rational bracket `10985 / 10000 < log 3 < 10987 / 10000`. -/
theorem log_three_rational_bounds :
    (10985 : ℝ) / 10000 < Real.log 3 ∧ Real.log 3 < (10987 : ℝ) / 10000 := by
  obtain ⟨h2_lo, h2_hi⟩ := log_two_tight_bounds
  have hlo := Real.sum_range_le_log_div (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 4
  have hhi := Real.log_div_le_sum_range_add (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 4
  rw [show ((1 : ℝ) + 1 / 5) / (1 - 1 / 5) = 3 / 2 by norm_num] at hlo hhi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlo hhi
  norm_num at hlo hhi
  have hsplit : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [hsplit] at hlo hhi
  exact ⟨by linarith, by linarith⟩

private lemma log_three_tight_bounds :
    (109859 : ℝ) / 100000 < Real.log 3 ∧ Real.log 3 < (109864 : ℝ) / 100000 := by
  obtain ⟨h2_lo, h2_hi⟩ := log_two_tight_bounds
  have hlo := Real.sum_range_le_log_div (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 4
  have hhi := Real.log_div_le_sum_range_add (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 4
  rw [show ((1 : ℝ) + 1 / 5) / (1 - 1 / 5) = 3 / 2 by norm_num] at hlo hhi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlo hhi
  norm_num at hlo hhi
  have hsplit : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [hsplit] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- Certified `[A]` inequality `Real.log 3 < 4 / 3`. -/
theorem log_three_lt_four_thirds : Real.log 3 < (4 : ℝ) / 3 := by
  linarith [log_three_rational_bounds.2]

/-- Certified `[A]` rational bracket `16093 / 10000 < log 5 < 16095 / 10000`. -/
theorem log_five_rational_bounds :
    (16093 : ℝ) / 10000 < Real.log 5 ∧ Real.log 5 < (16095 : ℝ) / 10000 := by
  obtain ⟨h2_lo, h2_hi⟩ := log_two_tight_bounds
  have hlo := Real.sum_range_le_log_div (x := (1 / 9 : ℝ)) (by norm_num) (by norm_num) 3
  have hhi := Real.log_div_le_sum_range_add (x := (1 / 9 : ℝ)) (by norm_num) (by norm_num) 3
  rw [show ((1 : ℝ) + 1 / 9) / (1 - 1 / 9) = 5 / 4 by norm_num] at hlo hhi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlo hhi
  norm_num at hlo hhi
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; rfl
  have hsplit : Real.log (5 / 4 : ℝ) = Real.log 5 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), h4]
  rw [hsplit] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- Certified `[A]` rational bracket `19458 / 10000 < log 7 < 19460 / 10000`. -/
theorem log_seven_rational_bounds :
    (19458 : ℝ) / 10000 < Real.log 7 ∧ Real.log 7 < (19460 : ℝ) / 10000 := by
  obtain ⟨h2_lo, h2_hi⟩ := log_two_tight_bounds
  obtain ⟨h3_lo, h3_hi⟩ := log_three_tight_bounds
  have hlo := Real.sum_range_le_log_div (x := (1 / 13 : ℝ)) (by norm_num) (by norm_num) 3
  have hhi := Real.log_div_le_sum_range_add (x := (1 / 13 : ℝ)) (by norm_num) (by norm_num) 3
  rw [show ((1 : ℝ) + 1 / 13) / (1 - 1 / 13) = 7 / 6 by norm_num] at hlo hhi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlo hhi
  norm_num at hlo hhi
  have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hsplit : Real.log (7 / 6 : ℝ) = Real.log 7 - (Real.log 2 + Real.log 3) := by
    rw [Real.log_div (by norm_num) (by norm_num), h6]
  rw [hsplit] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- Non-negativity of `sievef0_mid` on `[2, ∞)` (and in particular on `[2, 4]`). -/
theorem sievef0_mid_nonneg {s : ℝ} (hs : 2 ≤ s) : 0 ≤ sievef0_mid s := by
  unfold sievef0_mid
  exact mul_nonneg (div_nonneg (by norm_num) (by linarith)) (Real.log_nonneg (by linarith))

/-- Strict positivity of `sievef0_mid` on `(2, ∞)` (and in particular on `(2, 4]`). -/
theorem sievef0_mid_pos {s : ℝ} (hs : 2 < s) : 0 < sievef0_mid s := by
  unfold sievef0_mid
  exact mul_pos (div_pos (by norm_num) (by linarith)) (Real.log_pos (by linarith))

private lemma hasDerivAt_sievef0_mid {s : ℝ} (hs : 1 < s) :
    HasDerivAt sievef0_mid ((2 / s ^ 2) * (s / (s - 1) - Real.log (s - 1))) s := by
  unfold sievef0_mid
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s - 1 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => 2 / x) (-2 / s ^ 2) s :=
    hasDerivAt_congr_eq ((hasDerivAt_inv hs0).const_mul 2)
      (fun x => by ring) (by ring)
  have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 s :=
    hasDerivAt_congr_eq ((hasDerivAt_id s).sub_const 1) (fun _ => rfl) rfl
  have h2 : HasDerivAt (fun x : ℝ => Real.log (x - 1)) ((s - 1)⁻¹) s :=
    hasDerivAt_congr_eq ((Real.hasDerivAt_log hs1).comp s hsub) (fun _ => rfl) (by ring)
  refine hasDerivAt_congr_eq (h1.mul h2) (fun _ => rfl) ?_
  field_simp [hs0, hs1]
  ring

/-- **`StrictMonoOn sievef0_mid (Set.Icc 2 4)` (`[A]`, zero hypotheses)**:
On `(2, 4)`, `(f_0(s))' = (2 / s^2) (s / (s - 1) - log(s - 1)) > 0` because
`log(s - 1) < log 3 < 4 / 3 < s / (s - 1)`. -/
theorem strictMonoOn_sievef0_mid : StrictMonoOn sievef0_mid (Set.Icc 2 4) := by
  have hcont : ContinuousOn sievef0_mid (Set.Icc 2 4) := by
    unfold sievef0_mid
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.div continuousOn_const continuousOn_id (fun x hx => by linarith [hx.1])
    · exact ContinuousOn.log (by fun_prop) (fun x hx => by linarith [hx.1])
  refine strictMonoOn_of_deriv_pos (convex_Icc 2 4) hcont fun s hs => ?_
  rw [interior_Icc] at hs
  rcases hs with ⟨hs2, hs4⟩
  rw [(hasDerivAt_sievef0_mid (by linarith)).deriv]
  apply mul_pos (by positivity)
  have hlog : Real.log (s - 1) < Real.log 3 :=
    Real.log_lt_log (by linarith) (by linarith)
  have hlog3 : Real.log 3 < (4 : ℝ) / 3 := log_three_lt_four_thirds
  have hrat : (4 : ℝ) / 3 < s / (s - 1) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  linarith

/-- Auxiliary numerator gap function `g(x) = 1 + I_1(x) - ((x + 1) / x) log(x - 1)` governing
`F_0'(s) = -(2 / s^2) g(s - 1)` on `(3, 5)`. -/
noncomputable def sieveF0DerivGap (x : ℝ) : ℝ :=
  1 + dilogSieveKernelI1 x - ((x + 1) / x) * Real.log (x - 1)

theorem sieveF0DerivGap_four_pos : 0 < sieveF0DerivGap 4 := by
  unfold sieveF0DerivGap dilogSieveKernelI1
  obtain ⟨h2_lo, _⟩ := log_two_rational_bounds
  obtain ⟨_, h3_hi⟩ := log_three_rational_bounds
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; rfl
  have hdilog : (17 : ℝ) / 64 ≤ dilogLi2 (1 / 4) := by
    have hb := (dilogLi2_sum_range_bounds (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num) 2).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
    norm_num at hb
    exact hb
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2 : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith
  rw [hlog4, show (4 : ℝ) - 1 = 3 by norm_num]
  nlinarith

private lemma hasDerivAt_sieveF0DerivGap {x : ℝ} (hx : 1 < x) :
    HasDerivAt sieveF0DerivGap (((x + 1) / x ^ 2) * (Real.log (x - 1) - x / (x - 1))) x := by
  unfold sieveF0DerivGap
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  have hI := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_dilogSieveKernelI1 hx)
  have hq : HasDerivAt (fun u : ℝ => (u + 1) / u) (-(1 / x ^ 2)) x := by
    have heq : (fun u : ℝ => (u + 1) / u) =ᶠ[𝓝 x] (fun u : ℝ => 1 + u⁻¹) := by
      filter_upwards [Ioi_mem_nhds hx] with u hu
      rw [Set.mem_Ioi] at hu
      have hu0 : u ≠ 0 := by linarith
      field_simp [hu0]
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    exact hasDerivAt_congr_eq ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_inv hx0))
      (fun _ => rfl) (by ring)
  have hsub : HasDerivAt (fun u : ℝ => u - 1) 1 x :=
    hasDerivAt_congr_eq ((hasDerivAt_id x).sub_const 1) (fun _ => rfl) rfl
  have hl : HasDerivAt (fun u : ℝ => Real.log (u - 1)) ((x - 1)⁻¹) x :=
    hasDerivAt_congr_eq ((Real.hasDerivAt_log hx1).comp x hsub) (fun _ => rfl) (by ring)
  refine hasDerivAt_congr_eq (hI.sub (hq.mul hl)) (fun _ => rfl) ?_
  field_simp [hx0, hx1]
  ring

theorem strictAntiOn_sieveF0DerivGap : StrictAntiOn sieveF0DerivGap (Set.Icc 2 4) := by
  have hI1_diff : DifferentiableOn ℝ dilogSieveKernelI1 (Set.Ioi 1) :=
    fun x hx => (hasDerivAt_dilogSieveKernelI1 hx).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn sieveF0DerivGap (Set.Icc 2 4) := by
    unfold sieveF0DerivGap
    refine ContinuousOn.sub
      (continuousOn_const.add (hI1_diff.continuousOn.mono fun x hx => by
        simp only [Set.mem_Ioi]; linarith [hx.1])) ?_
    refine ContinuousOn.mul ?_ (ContinuousOn.log (by fun_prop) fun x hx => by linarith [hx.1])
    exact ContinuousOn.div (by fun_prop) continuousOn_id fun x hx => by linarith [hx.1]
  refine strictAntiOn_of_deriv_neg (convex_Icc 2 4) hcont fun x hx => ?_
  rw [interior_Icc] at hx
  rcases hx with ⟨hx2, hx4⟩
  rw [(hasDerivAt_sieveF0DerivGap (by linarith)).deriv]
  apply mul_neg_of_pos_of_neg (by positivity)
  have hlog : Real.log (x - 1) < Real.log 3 := Real.log_lt_log (by linarith) (by linarith)
  have hlog3 : Real.log 3 < (4 : ℝ) / 3 := log_three_lt_four_thirds
  have hrat : (4 : ℝ) / 3 < x / (x - 1) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  linarith

/-- **`StrictAntiOn sieveF0 (Set.Ioc 0 5)` (`[A]`, zero hypotheses)**:
`F_0(s)` is strictly decreasing across the entire interval `(0, 5]`. -/
theorem strictAntiOn_sieveF0 : StrictAntiOn sieveF0 (Set.Ioc 0 5) := by
  have hlow : StrictAntiOn sieveF0 (Set.Ioc 0 3) := by
    intro a ha b hb hab
    unfold sieveF0 sieveF0_low
    simp only [ha.2, hb.2, ↓reduceIte]
    exact div_lt_div_of_pos_left two_pos ha.1 hab
  have hmid : StrictAntiOn sieveF0 (Set.Icc 3 5) := by
    have hcont : ContinuousOn sieveF0 (Set.Icc 3 5) :=
      continuousOn_sieveF0.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩
    refine strictAntiOn_of_deriv_neg (convex_Icc 3 5) hcont fun s hs => ?_
    rw [interior_Icc] at hs
    rcases hs with ⟨hs3, hs5⟩
    have hEq : sieveF0 =ᶠ[𝓝 s]
        (fun u : ℝ => (2 / u) * (1 + dilogSieveKernelI1 (u - 1))) := by
      filter_upwards [Ioo_mem_nhds hs3 hs5] with u ⟨hu3, _⟩
      unfold sieveF0
      simp only [not_le.mpr hu3, ↓reduceIte]
      exact sieveF0_mid_eq_dilog (by linarith)
    have hs0 : s ≠ 0 := by linarith
    have h1 : HasDerivAt (fun u : ℝ => 2 / u) (-2 / s ^ 2) s :=
      hasDerivAt_congr_eq ((hasDerivAt_inv hs0).const_mul 2) (fun u => by ring) (by ring)
    have hsub : HasDerivAt (fun u : ℝ => u - 1) 1 s :=
      hasDerivAt_congr_eq ((hasDerivAt_id s).sub_const 1) (fun _ => rfl) rfl
    have h2 : HasDerivAt (fun u : ℝ => 1 + dilogSieveKernelI1 (u - 1))
        (Real.log (s - 2) / (s - 1)) s := by
      have hI := (hasDerivAt_dilogSieveKernelI1 (x := s - 1) (by linarith)).comp s hsub
      refine hasDerivAt_congr_eq ((hasDerivAt_const s (1 : ℝ)).add hI) (fun _ => rfl) ?_
      have : s - 1 - 1 = s - 2 := by ring
      rw [this]; ring
    have hd : HasDerivAt sieveF0 (-(2 / s ^ 2) * sieveF0DerivGap (s - 1)) s := by
      refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
      refine hasDerivAt_congr_eq (h1.mul h2) (fun _ => rfl) ?_
      unfold sieveF0DerivGap
      have hs1 : s - 1 ≠ 0 := by linarith
      have : s - 1 - 1 = s - 2 := by ring
      rw [this]
      field_simp [hs0, hs1]
      ring
    rw [hd.deriv]
    have hgap_gt : sieveF0DerivGap 4 < sieveF0DerivGap (s - 1) :=
      strictAntiOn_sieveF0DerivGap ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩
        (by linarith)
    have hgap_pos : 0 < sieveF0DerivGap (s - 1) := lt_trans sieveF0DerivGap_four_pos hgap_gt
    have hcoef_neg : -(2 / s ^ 2) < 0 := neg_neg_of_pos (by positivity)
    exact mul_neg_of_neg_of_pos hcoef_neg hgap_pos
  intro a ha b hb hab
  by_cases hb3 : b ≤ 3
  · exact hlow ⟨ha.1, by linarith⟩ ⟨hb.1, hb3⟩ hab
  · by_cases ha3 : 3 ≤ a
    · exact hmid ⟨ha3, ha.2⟩ ⟨by linarith, hb.2⟩ hab
    · exact lt_trans
        (hmid ⟨le_refl 3, by norm_num⟩ ⟨by linarith, hb.2⟩ (by linarith))
        (hlow ⟨ha.1, by linarith⟩ ⟨by norm_num, le_refl 3⟩ (by linarith))

/-- `AntitoneOn sieveF0 (Set.Ioc 0 5)` follows immediately from `strictAntiOn_sieveF0`. -/
theorem antitoneOn_sieveF0 : AntitoneOn sieveF0 (Set.Ioc 0 5) :=
  strictAntiOn_sieveF0.antitoneOn

/-- Strict positivity of `sieveF0` across `(0, 5]`. -/
theorem sieveF0_pos_on_Ioc {s : ℝ} (hs : s ∈ Set.Ioc 0 5) : 0 < sieveF0 s := by
  have h5_pos : 0 < sieveF0 5 := by
    unfold sieveF0
    simp only [show ¬ (5 : ℝ) ≤ 3 by norm_num, ↓reduceIte]
    rw [sieveF0_mid_eq_dilog (by norm_num)]
    have hgap := sieveF0DerivGap_four_pos
    unfold sieveF0DerivGap at hgap
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    rw [show (5 : ℝ) - 1 = 4 by norm_num]
    rw [show (4 : ℝ) - 1 = 3 by norm_num] at hgap
    nlinarith
  have hle : sieveF0 5 ≤ sieveF0 s :=
    antitoneOn_sieveF0 hs ⟨by norm_num, le_refl 5⟩ hs.2
  exact lt_of_lt_of_le h5_pos hle

/-! ============================================================================================
## Part 2: Halberstam–Richert Optimum (`V = 1/4`) & Richert Positivity at Quartic `g = 14 / 5`
============================================================================================ -/

/-- Truncated Richert linear-sieve penalty weight `c(t) = min(1, (U - t) / (4 U - g))`. -/
noncomputable def sieveWeightC (g U t : ℝ) : ℝ :=
  min 1 ((U - t) / (4 * U - g))

/-- Richert subtraction kernel `K_V(t) = V⁻¹ F_0((1 - t) / V)` for `1 - t ≥ V` and `2 / (1 - t)`
for `1 - t < V` (`Proposition 10.31(i)`). -/
noncomputable def sieveKernelKV (V t : ℝ) : ℝ :=
  if V ≤ 1 - t then (1 / V) * sieveF0 ((1 - t) / V)
  else 2 / (1 - t)

/-- Richert's 1-step `P_3` linear-sieve integral functional
`M_3^{(1)}(g; V, U) = f_0(1 / V) / V - ∫_V^U c(t) K_V(t) dt / t` (`Proposition 10.31(i)`). -/
noncomputable def richertM3_1 (g V U : ℝ) : ℝ :=
  sievef0 (1 / V) / V - ∫ t in V..U, sieveWeightC g U t * sieveKernelKV V t / t

/-- Halberstam–Richert `V = 1 / 4` closed-form threshold function
`g_HR(U) = 4 U - (U log(4 U) + (1 - U) log(4 (1 - U) / 3)) / log 3` (`Proposition 10.31(i)(a)`). -/
noncomputable def g_HR (U : ℝ) : ℝ :=
  4 * U - (U * Real.log (4 * U) + (1 - U) * Real.log (4 * (1 - U) / 3)) / Real.log 3

/-- Whenever `0 < V` and `0 < 1 - t ≤ 3 V`, `sieveKernelKV V t = 2 / (1 - t)`. -/
theorem sieveKernelKV_eq_two_div {V t : ℝ} (hV : 0 < V) (ht1 : t < 1) (hle : 1 - t ≤ 3 * V) :
    sieveKernelKV V t = 2 / (1 - t) := by
  unfold sieveKernelKV
  by_cases h : V ≤ 1 - t
  · simp only [h, ↓reduceIte]
    unfold sieveF0 sieveF0_low
    have hdiv_le : (1 - t) / V ≤ 3 := (div_le_iff₀ hV).mpr (by linarith)
    simp only [hdiv_le, ↓reduceIte]
    have h1t : 1 - t ≠ 0 := by linarith
    field_simp [hV.ne', h1t]
  · simp [h]

/-- **Exact FTC Closed-Form Evaluation of `richertM3_1 g (1/4) U` (`Proposition 10.31(i)(a)`)**:
For every `U ∈ (1 / 4, 1)` and `g < 4 U` with `g ≤ 3 U + 1 / 4`,
`M_3^{(1)}(g; 1 / 4, U) = (2 log 3 / (4 U - g)) (g_HR(U) - g)`. -/
theorem richertM3_1_quarter_eq_g_HR {g U : ℝ}
    (hU_lo : (1 : ℝ) / 4 < U) (hU_hi : U < 1)
    (hg_cap : g ≤ 3 * U + 1 / 4) (hg_lt : g < 4 * U) :
    richertM3_1 g (1 / 4) U = ((2 * Real.log 3) / (4 * U - g)) * (g_HR U - g) := by
  unfold richertM3_1
  have hf4 : sievef0 (1 / (1 / 4 : ℝ)) / (1 / 4) = 2 * Real.log 3 := by
    rw [show (1 : ℝ) / (1 / 4) = 4 by norm_num]
    unfold sievef0 sievef0_mid
    norm_num
    ring
  rw [hf4]
  have hden_pos : 0 < 4 * U - g := by linarith
  have hcongr :
      (∫ t in (1 / 4 : ℝ)..U, sieveWeightC g U t * sieveKernelKV (1 / 4) t / t) =
        (1 / (4 * U - g)) * ∫ t in (1 / 4 : ℝ)..U, (2 * U / t - 2 * (1 - U) / (1 - t)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hU_lo.le] at ht
    rcases ht with ⟨ht_lo, ht_hi⟩
    have hK : sieveKernelKV (1 / 4) t = 2 / (1 - t) :=
      sieveKernelKV_eq_two_div (by norm_num) (by linarith) (by linarith)
    have hW : sieveWeightC g U t = (U - t) / (4 * U - g) := by
      unfold sieveWeightC
      apply min_eq_right
      rw [div_le_one hden_pos]
      linarith
    rw [hW, hK]
    have ht0 : t ≠ 0 := by linarith
    have ht1 : 1 - t ≠ 0 := by linarith
    field_simp [hden_pos.ne', ht0, ht1]
    ring
  rw [hcongr]
  let Φ : ℝ → ℝ := fun t => 2 * U * Real.log t + 2 * (1 - U) * Real.log (1 - t)
  have hd : ∀ t ∈ Set.uIcc (1 / 4 : ℝ) U,
      HasDerivAt Φ (2 * U / t - 2 * (1 - U) / (1 - t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hU_lo.le] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun u : ℝ => 2 * U * Real.log u) (2 * U / t) t :=
      hasDerivAt_congr_eq ((Real.hasDerivAt_log ht0).const_mul (2 * U)) (fun _ => rfl) (by ring)
    have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
      hasDerivAt_congr_eq ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
        (fun _ => rfl) (by ring)
    have h2 : HasDerivAt (fun u : ℝ => 2 * (1 - U) * Real.log (1 - u))
        (-(2 * (1 - U) / (1 - t))) t :=
      hasDerivAt_congr_eq (((Real.hasDerivAt_log ht1).comp t hsub).const_mul (2 * (1 - U)))
        (fun _ => rfl) (by ring)
    exact hasDerivAt_congr_eq (h1.add h2) (fun _ => rfl) (by ring)
  have hcont : ContinuousOn (fun t : ℝ => 2 * U / t - 2 * (1 - U) / (1 - t))
      (Set.uIcc (1 / 4 : ℝ) U) := by
    refine ContinuousOn.sub ?_ ?_
    · exact ContinuousOn.div continuousOn_const continuousOn_id fun t ht => by
        rw [Set.uIcc_of_le hU_lo.le] at ht; linarith [ht.1]
    · exact ContinuousOn.div continuousOn_const (by fun_prop) fun t ht => by
        rw [Set.uIcc_of_le hU_lo.le] at ht; linarith [ht.2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  dsimp [Φ]
  have hlog_U : Real.log U - Real.log (1 / 4 : ℝ) = Real.log (4 * U) := by
    rw [← Real.log_div (by linarith) (by norm_num)]
    congr 1; ring
  have hlog_1U : Real.log (1 - U) - Real.log (1 - (1 / 4 : ℝ)) = Real.log (4 * (1 - U) / 3) := by
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, ← Real.log_div (by linarith) (by norm_num)]
    congr 1; ring
  have hlog3_ne : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold g_HR
  have hsub_Φ :
      (2 * U * Real.log U + 2 * (1 - U) * Real.log (1 - U)) -
        (2 * U * Real.log (1 / 4 : ℝ) + 2 * (1 - U) * Real.log (1 - (1 / 4 : ℝ))) =
      2 * (U * Real.log (4 * U) + (1 - U) * Real.log (4 * (1 - U) / 3)) := by
    linarith [congrArg (2 * U * ·) hlog_U, congrArg (2 * (1 - U) * ·) hlog_1U]
  rw [hsub_Φ]
  field_simp [hden_pos.ne', hlog3_ne]
  ring

/-- Exact derivative of `g_HR(U)` on `(1 / 4, 1)`:
`g_HR'(U) = 4 - log(3 U / (1 - U)) / log 3`. -/
theorem hasDerivAt_g_HR {U : ℝ} (hU_lo : (1 : ℝ) / 4 < U) (hU_hi : U < 1) :
    HasDerivAt g_HR (4 - Real.log (3 * U / (1 - U)) / Real.log 3) U := by
  unfold g_HR
  have hU0 : 0 < U := by linarith
  have h1U : 0 < 1 - U := by linarith
  have h4U_ne : 4 * U ≠ 0 := by linarith
  have h41U_ne : 4 * (1 - U) / 3 ≠ 0 := by positivity
  have h1_in : HasDerivAt (fun x : ℝ => 4 * x) 4 U :=
    hasDerivAt_congr_eq ((hasDerivAt_id U).const_mul 4) (fun _ => rfl) (by ring)
  have h1_log : HasDerivAt (fun x : ℝ => Real.log (4 * x)) (U⁻¹) U :=
    hasDerivAt_congr_eq ((Real.hasDerivAt_log h4U_ne).comp U h1_in)
      (fun _ => rfl) (by field_simp [hU0.ne'])
  have hterm1 : HasDerivAt (fun x : ℝ => x * Real.log (4 * x)) (Real.log (4 * U) + 1) U :=
    hasDerivAt_congr_eq ((hasDerivAt_id U).mul h1_log)
      (fun _ => rfl) (by dsimp only [id]; field_simp [hU0.ne'])
  have hsub1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) U :=
    hasDerivAt_congr_eq ((hasDerivAt_const U (1 : ℝ)).sub (hasDerivAt_id U))
      (fun _ => rfl) (by ring)
  have h2_in : HasDerivAt (fun x : ℝ => 4 * (1 - x) / 3) (-4 / 3) U :=
    hasDerivAt_congr_eq ((hsub1.const_mul 4).div_const 3) (fun _ => rfl) (by ring)
  have h2_log : HasDerivAt (fun x : ℝ => Real.log (4 * (1 - x) / 3)) (-(1 - U)⁻¹) U :=
    hasDerivAt_congr_eq ((Real.hasDerivAt_log h41U_ne).comp U h2_in)
      (fun _ => rfl) (by field_simp [h1U.ne'])
  have hterm2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (4 * (1 - x) / 3))
      (-Real.log (4 * (1 - U) / 3) - 1) U :=
    hasDerivAt_congr_eq (hsub1.mul h2_log) (fun _ => rfl) (by field_simp [h1U.ne']; ring)
  have hnum := (hterm1.add hterm2).div_const (Real.log 3)
  refine hasDerivAt_congr_eq (h1_in.sub hnum) (fun _ => rfl) ?_
  have hlog_diff : Real.log (4 * U) - Real.log (4 * (1 - U) / 3) = Real.log (3 * U / (1 - U)) := by
    rw [← Real.log_div h4U_ne h41U_ne]
    congr 1
    field_simp [h1U.ne']
  have hring : (Real.log (4 * U) + 1 + (-Real.log (4 * (1 - U) / 3) - 1)) =
      Real.log (4 * U) - Real.log (4 * (1 - U) / 3) := by ring
  rw [hring, hlog_diff]

/-- **Proposition 10.31(i)(a) (Exact Evaluation & Strict Global Maximum of `g_HR` at `U_* = 27 / 28`)**:
1. `g_HR (27 / 28) = 1 + log 7 / log 3 = log 21 / log 3 = (theta3HR)⁻¹`;
2. `g_HR'(27 / 28) = 0`, `StrictMonoOn g_HR (Ioc (1/4) (27/28))`, and
   `StrictAntiOn g_HR (Ico (27/28) 1)`;
3. For every `U ∈ (1 / 4, 1)` with `U ≠ 27 / 28`, `g_HR(U) < g_HR(27 / 28)`;
4. `g_HR(27 / 28) < 14 / 5` (since `21^5 = 4084101 < 4782969 = 3^14`), proving that `V = 1 / 4`
   cannot reach the quartic `κ = 4` critical-slope threshold `g = 14 / 5` (`θ = 5 / 14`). -/
theorem prop_10_31_i_a_hr_strict_global_optimum :
    g_HR (27 / 28) = 1 + Real.log 7 / Real.log 3 ∧
    g_HR (27 / 28) = Real.log 21 / Real.log 3 ∧
    g_HR (27 / 28) = (theta3HR)⁻¹ ∧
    HasDerivAt g_HR 0 (27 / 28) ∧
    StrictMonoOn g_HR (Set.Ioc (1 / 4) (27 / 28)) ∧
    StrictAntiOn g_HR (Set.Ico (27 / 28) 1) ∧
    (∀ U ∈ Set.Ioo (1 / 4 : ℝ) 1, U ≠ 27 / 28 → g_HR U < g_HR (27 / 28)) ∧
    g_HR (27 / 28) < (14 : ℝ) / 5 := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3_ne : Real.log 3 ≠ 0 := hlog3_pos.ne'
  have hlog27 : Real.log (27 : ℝ) = 3 * Real.log 3 := by
    rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl
  have hlog81 : Real.log (81 : ℝ) = 4 * Real.log 3 := by
    rw [show (81 : ℝ) = (3 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl
  have hlog21 : Real.log (21 : ℝ) = Real.log 3 + Real.log 7 := by
    rw [show (21 : ℝ) = 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have heval1 : g_HR (27 / 28) = 1 + Real.log 7 / Real.log 3 := by
    unfold g_HR
    rw [show (4 : ℝ) * (27 / 28) = 27 / 7 by norm_num,
      show (1 : ℝ) - 27 / 28 = 1 / 28 by norm_num,
      show (4 : ℝ) * (1 / 28) / 3 = 1 / 21 by norm_num,
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_one, hlog27, hlog21]
    field_simp [hlog3_ne]
    ring
  have heval2 : g_HR (27 / 28) = Real.log 21 / Real.log 3 := by
    rw [heval1, hlog21]
    field_simp [hlog3_ne]
  have heval3 : g_HR (27 / 28) = (theta3HR)⁻¹ := by
    rw [heval2]
    unfold theta3HR
    rw [inv_div]
  have hd0 : HasDerivAt g_HR 0 (27 / 28) := by
    have hd := hasDerivAt_g_HR (U := (27 / 28 : ℝ)) (by norm_num) (by norm_num)
    rw [show (3 : ℝ) * (27 / 28) / (1 - 27 / 28) = 81 by norm_num, hlog81] at hd
    convert hd using 1
    field_simp [hlog3_ne]
    ring
  have hcont_Ioo : ContinuousOn g_HR (Set.Ioo (1 / 4 : ℝ) 1) :=
    fun U hU => (hasDerivAt_g_HR hU.1 hU.2).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn g_HR (Set.Ioc (1 / 4) (27 / 28)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      (hcont_Ioo.mono fun U hU => ⟨hU.1, lt_of_le_of_lt hU.2 (by norm_num)⟩) fun U hU => ?_
    rw [interior_Ioc] at hU
    rcases hU with ⟨hU1, hU2⟩
    rw [(hasDerivAt_g_HR hU1 (by linarith)).deriv]
    have hrat : 3 * U / (1 - U) < 81 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hlog_lt : Real.log (3 * U / (1 - U)) < 4 * Real.log 3 := by
      rw [← hlog81]
      exact Real.log_lt_log (div_pos (by linarith) (by linarith)) hrat
    have hdiv_lt : Real.log (3 * U / (1 - U)) / Real.log 3 < 4 :=
      (div_lt_iff₀ hlog3_pos).mpr (by linarith)
    linarith
  have hanti : StrictAntiOn g_HR (Set.Ico (27 / 28) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico _ _)
      (hcont_Ioo.mono fun U hU => ⟨lt_of_lt_of_le (by norm_num) hU.1, hU.2⟩) fun U hU => ?_
    rw [interior_Ico] at hU
    rcases hU with ⟨hU1, hU2⟩
    rw [(hasDerivAt_g_HR (by linarith) hU2).deriv]
    have hrat : (81 : ℝ) < 3 * U / (1 - U) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have hlog_gt : 4 * Real.log 3 < Real.log (3 * U / (1 - U)) := by
      rw [← hlog81]
      exact Real.log_lt_log (by norm_num) hrat
    have hdiv_gt : 4 < Real.log (3 * U / (1 - U)) / Real.log 3 :=
      (lt_div_iff₀ hlog3_pos).mpr (by linarith)
    linarith
  have hmax : ∀ U ∈ Set.Ioo (1 / 4 : ℝ) 1, U ≠ 27 / 28 → g_HR U < g_HR (27 / 28) := by
    intro U ⟨hU1, hU2⟩ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono ⟨hU1, hlt.le⟩ ⟨by norm_num, le_refl _⟩ hlt
    · exact hanti ⟨le_refl _, by norm_num⟩ ⟨hgt.le, hU2⟩ hgt
  have hlt_14_5 : g_HR (27 / 28) < (14 : ℝ) / 5 := by
    rw [heval2, div_lt_div_iff₀ hlog3_pos (by norm_num)]
    have hpow : (21 : ℝ) ^ (5 : ℕ) < (3 : ℝ) ^ (14 : ℕ) := by norm_num
    have hlog_pow := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    push_cast at hlog_pow
    linarith
  exact ⟨heval1, heval2, heval3, hd0, hmono, hanti, hmax, hlt_14_5⟩

/-! ### Certified `[A]` Richert Positivity at Quartic Threshold `g = 14 / 5` (`θ = 5 / 14`) -/

/-- Upper bound `F_0(7 / 2) ≤ 17 / 28` via `log(u - 1) / u ≤ (u - 2) / 2` on `[2, 5 / 2]`. -/
theorem sieveF0_seven_halves_le : sieveF0 (7 / 2) ≤ (17 : ℝ) / 28 := by
  unfold sieveF0
  simp only [show ¬ (7 / 2 : ℝ) ≤ 3 by norm_num, ↓reduceIte]
  unfold sieveF0_mid
  rw [show (7 / 2 : ℝ) - 1 = 5 / 2 by norm_num]
  have hcont1 : ContinuousOn (fun u : ℝ => Real.log (u - 1) / u) (Set.Icc 2 (5 / 2)) :=
    ContinuousOn.div
      (ContinuousOn.log (by fun_prop) fun u hu => by linarith [hu.1])
      continuousOn_id (fun u hu => by linarith [hu.1])
  have hcont2 : ContinuousOn (fun u : ℝ => (u - 2) / 2) (Set.Icc 2 (5 / 2)) := by fun_prop
  have hmono : (∫ u in (2 : ℝ)..(5 / 2), Real.log (u - 1) / u) ≤
      ∫ u in (2 : ℝ)..(5 / 2), (u - 2) / 2 := by
    refine intervalIntegral.integral_mono_on (by norm_num : (2 : ℝ) ≤ 5 / 2)
      (hcont1.intervalIntegrable_of_Icc (by norm_num))
      (hcont2.intervalIntegrable_of_Icc (by norm_num)) fun u hu => ?_
    have hlog_le : Real.log (u - 1) ≤ u - 2 := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < u - 1 by linarith [hu.1])
      linarith
    have hlog_nn : 0 ≤ Real.log (u - 1) := Real.log_nonneg (by linarith [hu.1])
    calc
      Real.log (u - 1) / u ≤ Real.log (u - 1) / 2 :=
        div_le_div_of_nonneg_left hlog_nn two_pos hu.1
      _ ≤ (u - 2) / 2 := div_le_div_of_nonneg_right hlog_le (by norm_num)
  have hd : ∀ u ∈ Set.uIcc (2 : ℝ) (5 / 2),
      HasDerivAt (fun x : ℝ => (x - 2) ^ 2 / 4) ((u - 2) / 2) u := by
    intro u _
    have hsub : HasDerivAt (fun x : ℝ => x - 2) 1 u :=
      hasDerivAt_congr_eq ((hasDerivAt_id u).sub_const 2) (fun _ => rfl) rfl
    exact hasDerivAt_congr_eq ((hsub.pow 2).div_const 4) (fun _ => rfl) (by push_cast; ring)
  have heval : (∫ u in (2 : ℝ)..(5 / 2), (u - 2) / 2) = 1 / 16 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  linarith

/-- **Proposition 10.31(i)(b) / Route L2 Quartic Threshold Certificate (`[A]`, zero hypotheses)**:
At `g = 14 / 5 = 2.8` (`θ = 5 / 14 = 0.3571428...`), `V = 1 / 5 = 0.20`, and `U = 49 / 50 = 0.98`,
Richert's 1-step linear-sieve integral satisfies
`richertM3_1 (14 / 5) (1 / 5) (49 / 50) > 3 / 100 > 0`,
formally certifying `θ_3^Rich < 5 / 14` inside Lean's kernel. -/
theorem richert_M3_pos_at_quartic_threshold :
    (3 : ℝ) / 100 < richertM3_1 (14 / 5) (1 / 5) (49 / 50) ∧
    0 < richertM3_1 (14 / 5) (1 / 5) (49 / 50) := by
  suffices hmain : (3 : ℝ) / 100 < richertM3_1 (14 / 5) (1 / 5) (49 / 50) by
    exact ⟨hmain, lt_trans (by norm_num) hmain⟩
  unfold richertM3_1
  -- Step 1: Evaluate f_0(5) / (1/5) = 2 log 3 + ∫_3^4 F_0(s) ds
  have hf5 : sievef0 (1 / (1 / 5 : ℝ)) / (1 / 5) =
      2 * Real.log 3 + ∫ s in (3 : ℝ)..4, sieveF0 s := by
    have hdiv5 : sievef0 (1 / (1 / 5 : ℝ)) / (1 / 5) = 5 * sievef0 5 := by
      rw [show (1 : ℝ) / (1 / 5) = 5 by norm_num]; ring
    rw [hdiv5, mul_sievef0_eq_integral_sieveF0 (by norm_num : (2 : ℝ) ≤ 5)]
    congr 1
    have hcomp := intervalIntegral.integral_comp_sub_right sieveF0 (1 : ℝ) (a := (4 : ℝ)) (b := 5)
    rw [hcomp, show (4 : ℝ) - 1 = 3 by norm_num, show (5 : ℝ) - 1 = 4 by norm_num]
  rw [hf5]
  -- Step 2: Simplify integrand on [1/5, 49/50] and split at t = 2/5
  let J : ℝ → ℝ := fun t => ((49 / 50 - t) / (28 / 25)) * ((1 / (1 / 5 : ℝ)) * sieveF0 ((1 - t) / (1 / 5))) / t
  have hJ_eq : ∀ t ∈ Set.Icc (1 / 5 : ℝ) (49 / 50),
      sieveWeightC (14 / 5) (49 / 50) t * sieveKernelKV (1 / 5) t / t = J t := by
    intro t ⟨ht_lo, ht_hi⟩
    have hW : sieveWeightC (14 / 5) (49 / 50) t = (49 / 50 - t) / (28 / 25) := by
      unfold sieveWeightC
      rw [show (4 : ℝ) * (49 / 50) - 14 / 5 = 28 / 25 by norm_num]
      apply min_eq_right
      rw [div_le_one (by norm_num)]
      linarith
    have hK : sieveKernelKV (1 / 5) t = (1 / (1 / 5 : ℝ)) * sieveF0 ((1 - t) / (1 / 5)) := by
      unfold sieveKernelKV
      by_cases h : (1 / 5 : ℝ) ≤ 1 - t
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]
        unfold sieveF0 sieveF0_low
        have hle3 : (1 - t) / (1 / 5) ≤ 3 := by linarith
        simp only [hle3, ↓reduceIte]
        have h1t : 1 - t ≠ 0 := by linarith
        field_simp [h1t]
    rw [hW, hK]
  have hJ_cont : ContinuousOn J (Set.Icc (1 / 5 : ℝ) (49 / 50)) := by
    dsimp [J]
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => by linarith [ht.1])
    refine ContinuousOn.mul (by fun_prop) (continuousOn_const.mul ?_)
    refine continuousOn_sieveF0_Ioi.comp (by fun_prop) fun t ht => ?_
    simp only [Set.mem_Ioi]
    linarith [ht.2]
  have hint_congr :
      (∫ t in (1 / 5 : ℝ)..(49 / 50),
        sieveWeightC (14 / 5) (49 / 50) t * sieveKernelKV (1 / 5) t / t) =
      (∫ t in (1 / 5 : ℝ)..(2 / 5), J t) + (∫ t in (2 / 5 : ℝ)..(49 / 50), J t) := by
    have hc : (∫ t in (1 / 5 : ℝ)..(49 / 50),
        sieveWeightC (14 / 5) (49 / 50) t * sieveKernelKV (1 / 5) t / t) =
        ∫ t in (1 / 5 : ℝ)..(49 / 50), J t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      exact hJ_eq t ht
    have hJc1 : ContinuousOn J (Set.Icc (1 / 5) (2 / 5)) :=
      hJ_cont.mono fun t ht => ⟨ht.1, by linarith [ht.2]⟩
    have hJc2 : ContinuousOn J (Set.Icc (2 / 5) (49 / 50)) :=
      hJ_cont.mono fun t ht => ⟨by linarith [ht.1], ht.2⟩
    rw [hc, ← intervalIntegral.integral_add_adjacent_intervals
      (hJc1.intervalIntegrable_of_Icc (by norm_num))
      (hJc2.intervalIntegrable_of_Icc (by norm_num))]
  rw [hint_congr]
  -- Step 3: Evaluate ∫_{2/5}^{49/50} J(t) dt = (7/4) log(49/20) - (1/28) log 30 via FTC
  have hJ2_eval :
      (∫ t in (2 / 5 : ℝ)..(49 / 50), J t) =
        (7 / 4 : ℝ) * Real.log (49 / 20) - (1 / 28 : ℝ) * Real.log 30 := by
    have hcongr2 : (∫ t in (2 / 5 : ℝ)..(49 / 50), J t) =
        ∫ t in (2 / 5 : ℝ)..(49 / 50), ((7 / 4 : ℝ) / t - (1 / 28 : ℝ) / (1 - t)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      dsimp [J]
      unfold sieveF0 sieveF0_low
      have hle3 : (1 - t) / (1 / 5) ≤ 3 := by linarith [ht.1]
      simp only [hle3, ↓reduceIte]
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
      field_simp [ht0, ht1]
      ring
    rw [hcongr2]
    let Φ2 : ℝ → ℝ := fun t => (7 / 4 : ℝ) * Real.log t + (1 / 28 : ℝ) * Real.log (1 - t)
    have hd2 : ∀ t ∈ Set.uIcc (2 / 5 : ℝ) (49 / 50),
        HasDerivAt Φ2 ((7 / 4 : ℝ) / t - (1 / 28 : ℝ) / (1 - t)) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
      have h1 : HasDerivAt (fun u : ℝ => (7 / 4 : ℝ) * Real.log u) ((7 / 4 : ℝ) / t) t :=
        hasDerivAt_congr_eq ((Real.hasDerivAt_log ht0).const_mul (7 / 4)) (fun _ => rfl) (by ring)
      have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
        hasDerivAt_congr_eq ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
          (fun _ => rfl) (by ring)
      have h2 : HasDerivAt (fun u : ℝ => (1 / 28 : ℝ) * Real.log (1 - u))
          (-((1 / 28 : ℝ) / (1 - t))) t :=
        hasDerivAt_congr_eq (((Real.hasDerivAt_log ht1).comp t hsub).const_mul (1 / 28))
          (fun _ => rfl) (by ring)
      exact hasDerivAt_congr_eq (h1.add h2) (fun _ => rfl) (by ring)
    have hcont2 : ContinuousOn (fun t : ℝ => (7 / 4 : ℝ) / t - (1 / 28 : ℝ) / (1 - t))
        (Set.uIcc (2 / 5 : ℝ) (49 / 50)) := by
      refine ContinuousOn.sub ?_ ?_
      · exact ContinuousOn.div continuousOn_const continuousOn_id fun t ht => by
          rw [Set.uIcc_of_le (by norm_num)] at ht; linarith [ht.1]
      · exact ContinuousOn.div continuousOn_const (by fun_prop) fun t ht => by
          rw [Set.uIcc_of_le (by norm_num)] at ht; linarith [ht.2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hcont2.intervalIntegrable]
    dsimp [Φ2]
    have hl1 : Real.log (49 / 50 : ℝ) - Real.log (2 / 5 : ℝ) = Real.log (49 / 20) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
    have hl2 : Real.log (1 - (49 / 50 : ℝ)) - Real.log (1 - (2 / 5 : ℝ)) = -Real.log 30 := by
      rw [show (1 : ℝ) - 49 / 50 = 1 / 50 by norm_num,
        show (1 : ℝ) - 2 / 5 = 3 / 5 by norm_num,
        ← Real.log_div (by norm_num) (by norm_num),
        show ((1 : ℝ) / 50) / (3 / 5) = (30 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith [congrArg ((7 / 4 : ℝ) * ·) hl1, congrArg ((1 / 28 : ℝ) * ·) hl2]
  -- Step 4: Change variables s = 5 - 5*t on [1/5, 2/5] to combine with ∫_3^4 F_0(s) ds
  let F_int : ℝ → ℝ := fun s => ((5 * (10 * s - 1)) / (56 * (5 - s))) * sieveF0 s
  have hJ1_sub :
      (∫ t in (1 / 5 : ℝ)..(2 / 5), J t) = ∫ s in (3 : ℝ)..4, F_int s := by
    have hcongr1 : (∫ t in (1 / 5 : ℝ)..(2 / 5), J t) =
        5 * ∫ t in (1 / 5 : ℝ)..(2 / 5), (fun u : ℝ => F_int (5 - u)) (5 * t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      dsimp [J, F_int]
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have harg : (1 - t) / (1 / 5 : ℝ) = 5 - 5 * t := by ring
      rw [harg]
      field_simp [ht0]
      ring
    rw [hcongr1, intervalIntegral.integral_comp_mul_left (fun u : ℝ => F_int (5 - u)) (by norm_num)]
    rw [smul_eq_mul, ← mul_assoc, show (5 : ℝ) * (5 : ℝ)⁻¹ = 1 by norm_num, one_mul,
      show (5 : ℝ) * (1 / 5) = 1 by norm_num, show (5 : ℝ) * (2 / 5) = 2 by norm_num,
      intervalIntegral.integral_comp_sub_left F_int 5,
      show (5 : ℝ) - 2 = 3 by norm_num, show (5 : ℝ) - 1 = 4 by norm_num]
  rw [hJ1_sub, hJ2_eval]
  -- Step 5: Combine ∫_3^4 F_0(s) ds - ∫_3^4 F_int(s) ds = -∫_3^4 W(s) F_0(s) ds and split at 7/2
  let W : ℝ → ℝ := fun s => (106 * s - 285) / (56 * (5 - s))
  have hF0_cont34 : ContinuousOn sieveF0 (Set.Icc 3 4) :=
    continuousOn_sieveF0.mono fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hW_cont34 : ContinuousOn W (Set.Icc 3 4) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => by linarith [hs.2]
  have hFint_cont34 : ContinuousOn F_int (Set.Icc 3 4) := by
    refine ContinuousOn.mul ?_ hF0_cont34
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => by linarith [hs.2]
  have hcomb :
      (∫ s in (3 : ℝ)..4, sieveF0 s) - (∫ s in (3 : ℝ)..4, F_int s) =
        -(∫ s in (3 : ℝ)..(7 / 2), W s * sieveF0 s) -
          (∫ s in (7 / 2 : ℝ)..4, W s * sieveF0 s) := by
    rw [← intervalIntegral.integral_sub
      (hF0_cont34.intervalIntegrable_of_Icc (by norm_num))
      (hFint_cont34.intervalIntegrable_of_Icc (by norm_num))]
    have hneg_eq :
        (∫ s in (3 : ℝ)..4, (sieveF0 s - F_int s)) =
          -(∫ s in (3 : ℝ)..4, W s * sieveF0 s) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hs
      dsimp [F_int, W]
      have hs5 : 5 - s ≠ 0 := by linarith [hs.2]
      field_simp [hs5]
      ring
    rw [hneg_eq]
    have hWF_cont : ContinuousOn (fun s => W s * sieveF0 s) (Set.Icc 3 4) :=
      hW_cont34.mul hF0_cont34
    have hWFc1 : ContinuousOn (fun s => W s * sieveF0 s) (Set.Icc 3 (7 / 2)) :=
      hWF_cont.mono fun s hs => ⟨hs.1, by linarith [hs.2]⟩
    have hWFc2 : ContinuousOn (fun s => W s * sieveF0 s) (Set.Icc (7 / 2) 4) :=
      hWF_cont.mono fun s hs => ⟨by linarith [hs.1], hs.2⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hWFc1.intervalIntegrable_of_Icc (by norm_num))
      (hWFc2.intervalIntegrable_of_Icc (by norm_num))]
    ring
  -- Step 6: Upper bound ∫_3^{7/2} W(s) F_0(s) ds and ∫_{7/2}^4 W(s) F_0(s) ds via antitone F_0
  have hWF1_le :
      (∫ s in (3 : ℝ)..(7 / 2), W s * sieveF0 s) ≤
        (2 / 3 : ℝ) * (-(53 / 56 : ℝ) + (35 / 8 : ℝ) * Real.log (4 / 3)) := by
    have hWF_c1 : ContinuousOn (fun s => W s * sieveF0 s) (Set.Icc 3 (7 / 2)) :=
      (hW_cont34.mul hF0_cont34).mono (Set.Icc_subset_Icc_right (by norm_num))
    have hW_c1 : ContinuousOn (fun s => (2 / 3 : ℝ) * W s) (Set.Icc 3 (7 / 2)) :=
      continuousOn_const.mul (hW_cont34.mono (Set.Icc_subset_Icc_right (by norm_num)))
    have hm1 : (∫ s in (3 : ℝ)..(7 / 2), W s * sieveF0 s) ≤
        ∫ s in (3 : ℝ)..(7 / 2), (2 / 3 : ℝ) * W s := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hWF_c1.intervalIntegrable_of_Icc (by norm_num))
        (hW_c1.intervalIntegrable_of_Icc (by norm_num)) fun s hs => ?_
      have hW_nn : 0 ≤ W s := by
        dsimp [W]; exact div_nonneg (by linarith [hs.1]) (by linarith [hs.2])
      have hF_le : sieveF0 s ≤ 2 / 3 := by
        have h3 : sieveF0 3 = 2 / 3 := by unfold sieveF0 sieveF0_low; norm_num
        rw [← h3]
        exact antitoneOn_sieveF0 ⟨by norm_num, by norm_num⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩ hs.1
      calc
        W s * sieveF0 s ≤ W s * (2 / 3) := mul_le_mul_of_nonneg_left hF_le hW_nn
        _ = (2 / 3) * W s := mul_comm _ _
    refine le_trans hm1 (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul]
    congr 1
    let Ψ : ℝ → ℝ := fun s => -(53 / 28 : ℝ) * s - (35 / 8 : ℝ) * Real.log (5 - s)
    have hdΨ : ∀ s ∈ Set.uIcc (3 : ℝ) (7 / 2), HasDerivAt Ψ (W s) s := by
      intro s hs
      rw [Set.uIcc_of_le (by norm_num)] at hs
      have hs5 : 5 - s ≠ 0 := by linarith [hs.2]
      have h1 : HasDerivAt (fun u : ℝ => -(53 / 28 : ℝ) * u) (-(53 / 28 : ℝ)) s :=
        hasDerivAt_congr_eq ((hasDerivAt_id s).const_mul (-(53 / 28))) (fun _ => rfl) (by ring)
      have hsub : HasDerivAt (fun u : ℝ => 5 - u) (-1) s :=
        hasDerivAt_congr_eq ((hasDerivAt_const s (5 : ℝ)).sub (hasDerivAt_id s))
          (fun _ => rfl) (by ring)
      have h2 : HasDerivAt (fun u : ℝ => (35 / 8 : ℝ) * Real.log (5 - u))
          (-((35 / 8 : ℝ) / (5 - s))) s :=
        hasDerivAt_congr_eq (((Real.hasDerivAt_log hs5).comp s hsub).const_mul (35 / 8))
          (fun _ => rfl) (by ring)
      refine hasDerivAt_congr_eq (h1.sub h2) (fun _ => rfl) ?_
      dsimp [W]; field_simp [hs5]; ring
    have hWc : ContinuousOn W (Set.uIcc (3 : ℝ) (7 / 2)) := by
      rw [Set.uIcc_of_le (by norm_num)]
      exact hW_cont34.mono (Set.Icc_subset_Icc_right (by norm_num))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdΨ hWc.intervalIntegrable]
    dsimp [Ψ]
    have hl : Real.log (5 - (3 : ℝ)) - Real.log (5 - (7 / 2 : ℝ)) = Real.log (4 / 3) := by
      rw [show (5 : ℝ) - 3 = 2 by norm_num, show (5 : ℝ) - 7 / 2 = 3 / 2 by norm_num,
        ← Real.log_div (by norm_num) (by norm_num)]
      congr 1; norm_num
    linarith [congrArg ((35 / 8 : ℝ) * ·) hl]
  have hWF2_le :
      (∫ s in (7 / 2 : ℝ)..4, W s * sieveF0 s) ≤
        (17 / 28 : ℝ) * (-(53 / 56 : ℝ) + (35 / 8 : ℝ) * Real.log (3 / 2)) := by
    have hWF_c2 : ContinuousOn (fun s => W s * sieveF0 s) (Set.Icc (7 / 2) 4) :=
      (hW_cont34.mul hF0_cont34).mono (Set.Icc_subset_Icc_left (by norm_num))
    have hW_c2 : ContinuousOn (fun s => (17 / 28 : ℝ) * W s) (Set.Icc (7 / 2) 4) :=
      continuousOn_const.mul (hW_cont34.mono (Set.Icc_subset_Icc_left (by norm_num)))
    have hm2 : (∫ s in (7 / 2 : ℝ)..4, W s * sieveF0 s) ≤
        ∫ s in (7 / 2 : ℝ)..4, (17 / 28 : ℝ) * W s := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hWF_c2.intervalIntegrable_of_Icc (by norm_num))
        (hW_c2.intervalIntegrable_of_Icc (by norm_num)) fun s hs => ?_
      have hW_nn : 0 ≤ W s := by
        dsimp [W]; exact div_nonneg (by linarith [hs.1]) (by linarith [hs.2])
      have hF_le : sieveF0 s ≤ 17 / 28 :=
        le_trans (antitoneOn_sieveF0 ⟨by norm_num, by norm_num⟩
          ⟨by linarith [hs.1], by linarith [hs.2]⟩ hs.1) sieveF0_seven_halves_le
      calc
        W s * sieveF0 s ≤ W s * (17 / 28) := mul_le_mul_of_nonneg_left hF_le hW_nn
        _ = (17 / 28) * W s := mul_comm _ _
    refine le_trans hm2 (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul]
    congr 1
    let Ψ : ℝ → ℝ := fun s => -(53 / 28 : ℝ) * s - (35 / 8 : ℝ) * Real.log (5 - s)
    have hdΨ : ∀ s ∈ Set.uIcc (7 / 2 : ℝ) 4, HasDerivAt Ψ (W s) s := by
      intro s hs
      rw [Set.uIcc_of_le (by norm_num)] at hs
      have hs5 : 5 - s ≠ 0 := by linarith [hs.2]
      have h1 : HasDerivAt (fun u : ℝ => -(53 / 28 : ℝ) * u) (-(53 / 28 : ℝ)) s :=
        hasDerivAt_congr_eq ((hasDerivAt_id s).const_mul (-(53 / 28))) (fun _ => rfl) (by ring)
      have hsub : HasDerivAt (fun u : ℝ => 5 - u) (-1) s :=
        hasDerivAt_congr_eq ((hasDerivAt_const s (5 : ℝ)).sub (hasDerivAt_id s))
          (fun _ => rfl) (by ring)
      have h2 : HasDerivAt (fun u : ℝ => (35 / 8 : ℝ) * Real.log (5 - u))
          (-((35 / 8 : ℝ) / (5 - s))) s :=
        hasDerivAt_congr_eq (((Real.hasDerivAt_log hs5).comp s hsub).const_mul (35 / 8))
          (fun _ => rfl) (by ring)
      refine hasDerivAt_congr_eq (h1.sub h2) (fun _ => rfl) ?_
      dsimp [W]; field_simp [hs5]; ring
    have hWc : ContinuousOn W (Set.uIcc (7 / 2 : ℝ) 4) := by
      rw [Set.uIcc_of_le (by norm_num)]
      exact hW_cont34.mono (Set.Icc_subset_Icc_left (by norm_num))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdΨ hWc.intervalIntegrable]
    dsimp [Ψ]
    rw [show (5 : ℝ) - 4 = 1 by norm_num, Real.log_one,
      show (5 : ℝ) - 7 / 2 = 3 / 2 by norm_num]
    ring
  -- Step 7: Combine into log 2, log 3, log 5, log 7 and conclude > 1/25
  obtain ⟨h2_lo, _⟩ := log_two_rational_bounds
  obtain ⟨h3_lo, _⟩ := log_three_rational_bounds
  obtain ⟨h5_lo, _⟩ := log_five_rational_bounds
  obtain ⟨_, h7_hi⟩ := log_seven_rational_bounds
  have hl_49_20 : Real.log (49 / 20 : ℝ) = 2 * Real.log 7 - 2 * Real.log 2 - Real.log 5 := by
    have h49 : Real.log (49 : ℝ) = 2 * Real.log 7 := by
      rw [show (49 : ℝ) = (7 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; rfl
    have h20 : Real.log (20 : ℝ) = 2 * Real.log 2 + Real.log 5 := by
      rw [show (20 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; rfl
    rw [Real.log_div (by norm_num) (by norm_num), h49, h20]; ring
  have hl_30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have hl_4_3 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; rfl
  have hl_3_2 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [hl_49_20, hl_30]
  rw [hl_4_3] at hWF1_le
  rw [hl_3_2] at hWF2_le
  linarith [hcomb, hWF1_le, hWF2_le]

/-! ============================================================================================
## Part 3: Complete `[A]` Proof of `Proposition 9.18(ii)` (`δ_p(p^2)` over `ZMod p` and `ℚ`)
============================================================================================ -/

/-- Projective root count `z_p = #{s ∈ ZMod p : Q(1, s) = 0}` of Sun's quartic norm form
`Q(a, b) = (b^2 - a^2)^2 + 576 a^4` over `ZMod p` (note `Q(0, 1) = 1 ≠ 0`, so the point at
infinity `[0 : 1]` is never a root). -/
def projRootCountQ (p : ℕ) [Fintype (ZMod p)] : ℕ :=
  ((Finset.univ : Finset (ZMod p)).filter (fun s => quarticQZMod p 1 s = 0)).card

/-- Affine zero fiber count `N_p(0) = #{(a, b) ∈ (ZMod p)^2 : Q(a, b) = 0}`. -/
def affineZeroCountQ (p : ℕ) [Fintype (ZMod p)] : ℕ :=
  ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun x => quarticQZMod p x.1 x.2 = 0)).card

private lemma filter_add_filter_not_card_local {α : Type*} [DecidableEq α]
    (s : Finset α) (q : α → Prop) [DecidablePred q] :
    (s.filter q).card + (s.filter (fun x => ¬ q x)).card = s.card := by
  have hdisj : Disjoint (s.filter q) (s.filter (fun x => ¬ q x)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : s.filter q ∪ s.filter (fun x => ¬ q x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hq : q x <;> tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- **Exact Projective-to-Affine Zero Fiber Identity (`Proposition 9.18(ii)(b)`)**:
For every prime `p`, `affineZeroCountQ p = 1 + projRootCountQ p * (p - 1)`. -/
theorem affineZeroCountQ_eq_one_add_projRootCountQ (p : ℕ) [hp : Fact p.Prime] :
    affineZeroCountQ p = 1 + projRootCountQ p * (p - 1) := by
  unfold affineZeroCountQ projRootCountQ
  set S := (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun x => quarticQZMod p x.1 x.2 = 0)
  set S0 := S.filter (fun x => x.1 = 0)
  set S1 := S.filter (fun x => ¬ (x.1 = 0))
  have hsplit : S0.card + S1.card = S.card :=
    filter_add_filter_not_card_local S (fun x => x.1 = 0)
  have hS0 : S0 = {(0, 0)} := by
    ext ⟨a, b⟩
    simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hq, rfl⟩
      unfold quarticQZMod at hq
      have hb4 : b ^ 4 = 0 := by linear_combination hq
      exact ⟨rfl, eq_zero_of_pow_eq_zero hb4⟩
    · rintro ⟨rfl, rfl⟩
      unfold quarticQZMod
      exact ⟨by ring, rfl⟩
  set R := (Finset.univ : Finset (ZMod p)).filter (fun s => quarticQZMod p 1 s = 0)
  set U := (Finset.univ : Finset (ZMod p)).erase 0
  have hU_card : U.card = p - 1 := by
    simp [U, ZMod.card p]
  have hS1_card : S1.card = (R ×ˢ U).card := by
    symm
    refine Finset.card_bij (fun (sa : ZMod p × ZMod p) _ => (sa.2, sa.2 * sa.1)) ?_ ?_ ?_
    · rintro ⟨s, a⟩ hsa
      rcases Finset.mem_product.mp hsa with ⟨hs, ha⟩
      have hs0 : quarticQZMod p 1 s = 0 := (Finset.mem_filter.mp hs).2
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ha0⟩
      have hhom : quarticQZMod p a (a * s) = a ^ 4 * quarticQZMod p 1 s := by
        unfold quarticQZMod; ring
      rw [hhom, hs0, mul_zero]
    · rintro ⟨s1, a1⟩ hsa1 ⟨s2, a2⟩ _ hEq
      have ha1 : a1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hsa1).2).1
      rcases Prod.mk.inj hEq with ⟨rfl, hmul⟩
      exact Prod.ext (mul_left_cancel₀ ha1 hmul) rfl
    · rintro ⟨a, b⟩ hab
      simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      rcases hab with ⟨hq, ha0⟩
      refine ⟨(a⁻¹ * b, a), Finset.mem_product.mpr ⟨?_, Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ _⟩⟩, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hhom : a ^ 4 * quarticQZMod p 1 (a⁻¹ * b) = quarticQZMod p a b := by
          have hab_mul : a * (a⁻¹ * b) = b := mul_inv_cancel_left₀ ha0 b
          calc
            a ^ 4 * quarticQZMod p 1 (a⁻¹ * b) = quarticQZMod p a (a * (a⁻¹ * b)) := by
              unfold quarticQZMod; ring
            _ = quarticQZMod p a b := by rw [hab_mul]
        rw [hq] at hhom
        exact (mul_eq_zero.mp hhom).resolve_left (pow_ne_zero 4 ha0)
      · dsimp
        rw [mul_inv_cancel_left₀ ha0]
  rw [← hsplit, hS0, Finset.card_singleton, hS1_card, Finset.card_product, hU_card]

/-- **Polynomial Degree Bound `projRootCountQ p ≤ 4` (`Proposition 9.18(ii)(b)`)**:
For every prime `p`, `Q(1, X) = X^4 - 2 X^2 + 577 ∈ (ZMod p)[X]` has leading coefficient `1 ≠ 0`
and degree `≤ 4`, so `projRootCountQ p ≤ 4`. -/
theorem projRootCountQ_le_four (p : ℕ) [hp : Fact p.Prime] :
    projRootCountQ p ≤ 4 := by
  unfold projRootCountQ
  let P : Polynomial (ZMod p) :=
    Polynomial.X ^ 4 - Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 577
  have hP_coeff4 : P.coeff 4 = 1 := by
    dsimp [P]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
  have hP_ne0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hP_coeff4
    exact zero_ne_one hP_coeff4
  have hP_deg : P.natDegree ≤ 4 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    dsimp [P]
    have hn4 : n ≠ 4 := by omega
    have hn2 : n ≠ 2 := by omega
    have hn0 : n ≠ 0 := by omega
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_C, hn4, hn2, hn0]
  have hsub :
      ((Finset.univ : Finset (ZMod p)).filter (fun s => quarticQZMod p 1 s = 0)) ⊆
        P.roots.toFinset := by
    intro s hs
    have hs0 : quarticQZMod p 1 s = 0 := (Finset.mem_filter.mp hs).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
    dsimp [P]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    unfold quarticQZMod at hs0
    linear_combination hs0
  calc
    ((Finset.univ : Finset (ZMod p)).filter (fun s => quarticQZMod p 1 s = 0)).card
        ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 4 := hP_deg

/-- **Vanishing of Projective Roots for `p % 4 = 3`, `p ≠ 3` (`Proposition 9.18(ii)(b)`)**:
For every prime `p` with `p % 4 = 3` and `p ≠ 3`, `projRootCountQ p = 0` and
`affineZeroCountQ p = 1`. -/
theorem projRootCountQ_eq_zero_of_mod_four_eq_three (p : ℕ) [hp : Fact p.Prime]
    (hp4 : p % 4 = 3) (hp3 : p ≠ 3) :
    projRootCountQ p = 0 := by
  unfold projRootCountQ
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  have hs0 : quarticQZMod p 1 s = 0 := (Finset.mem_filter.mp hs).2
  have h10 := (thm_10_32_ii_quarticQ_eq_zero_iff_of_mod4_eq_three hp4 hp3 1 s).mp hs0
  exact one_ne_zero h10.1

theorem affineZeroCountQ_eq_one_of_mod_four_eq_three (p : ℕ) [hp : Fact p.Prime]
    (hp4 : p % 4 = 3) (hp3 : p ≠ 3) :
    affineZeroCountQ p = 1 := by
  rw [affineZeroCountQ_eq_one_add_projRootCountQ,
    projRootCountQ_eq_zero_of_mod_four_eq_three p hp4 hp3, zero_mul, add_zero]

/-- **Even Projective Root Classification `projRootCountQ p ∈ {0, 2, 4}` for `p ∉ {2, 577}`**:
For every odd prime `p ≠ 577`, `0` is not a root (`577 ≠ 0` in `ZMod p`) and `s ↦ -s` pairs
distinct roots `{s, -s}`, forcing `2 ∣ projRootCountQ p` and hence `z_p ∈ {0, 2, 4}`. -/
theorem projRootCountQ_mem_zero_two_four (p : ℕ) [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hp577 : p ≠ 577) :
    projRootCountQ p = 0 ∨ projRootCountQ p = 2 ∨ projRootCountQ p = 4 := by
  have hle4 : projRootCountQ p ≤ 4 := projRootCountQ_le_four p
  set R := (Finset.univ : Finset (ZMod p)).filter (fun s => quarticQZMod p 1 s = 0)
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by decide) hd
    have := hp.out.two_le
    omega
  have h577_ne : (577 : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff 577 p).mp h0
    rcases prime_577.eq_one_or_self_of_dvd p hd with h1 | hEq
    · exact hp.out.ne_one h1
    · exact hp577 hEq
  have h_ne_neg : ∀ s ∈ R, s ≠ -s := by
    intro s hs hEq
    have hs0 : quarticQZMod p 1 s = 0 := (Finset.mem_filter.mp hs).2
    have h2s : (2 : ZMod p) * s = 0 := by linear_combination hEq
    have hs_zero : s = 0 := (mul_eq_zero.mp h2s).resolve_left h2_ne
    subst hs_zero
    unfold quarticQZMod at hs0
    exact h577_ne (by linear_combination hs0)
  set Rp := R.filter (fun s => s.val < (-s).val)
  set Rn := R.filter (fun s => ¬ (s.val < (-s).val))
  have hsum : Rp.card + Rn.card = R.card :=
    filter_add_filter_not_card_local R (fun s => s.val < (-s).val)
  have hbij : Rp.card = Rn.card := by
    refine Finset.card_bij (fun s _ => -s) ?_ ?_ ?_
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsR, hslt⟩
      have hs0 : quarticQZMod p 1 s = 0 := (Finset.mem_filter.mp hsR).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · unfold quarticQZMod at hs0 ⊢; linear_combination hs0
      · rw [neg_neg]; omega
    · intro s1 _ s2 _ hEq
      exact neg_injective hEq
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htR, hnotlt⟩
      have ht0 : quarticQZMod p 1 t = 0 := (Finset.mem_filter.mp htR).2
      have hne_val : t.val ≠ (-t).val := fun hv => h_ne_neg t htR (ZMod.val_injective p hv)
      refine ⟨-t, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩,
        neg_neg t⟩
      · unfold quarticQZMod at ht0 ⊢; linear_combination ht0
      · rw [neg_neg]; omega
  have heven : projRootCountQ p = 2 * Rp.card := by
    change R.card = 2 * Rp.card
    omega
  omega

/-- **Exact Ramified Zero Count at `p = 577` (`Proposition 9.18(ii)`)**:
Modulo `577`, `Q(1, s) = s^2 (s - 34) (s + 34)` (`34^2 = 1156 = 2 · 577 + 2 ≡ 2`), yielding
`projRootCountQ 577 = 3` and `affineZeroCountQ 577 = 1 + 3 · 576 = 1729`. -/
theorem projRootCountQ_and_affineZeroCountQ_577 :
    projRootCountQ 577 = 3 ∧ affineZeroCountQ 577 = 1729 := by
  have h0_ne_34 : (0 : ZMod 577) ≠ 34 := by decide
  have h0_ne_n34 : (0 : ZMod 577) ≠ -34 := by decide
  have h34_ne_n34 : (34 : ZMod 577) ≠ -34 := by decide
  have : Fact (Nat.Prime 577) := ⟨prime_577⟩
  have h577_0 : (577 : ZMod 577) = 0 := ZMod.natCast_self 577
  have h1156 : (1156 : ZMod 577) = 2 := by
    have : (1156 : ZMod 577) = 2 * (577 : ZMod 577) + 2 := by norm_num
    rw [this, h577_0]; ring
  have hR : ((Finset.univ : Finset (ZMod 577)).filter (fun s => quarticQZMod 577 1 s = 0)) =
      {0, (34 : ZMod 577), (-34 : ZMod 577)} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hfac : quarticQZMod 577 1 s = s ^ 2 * (s - 34) * (s + 34) := by
      unfold quarticQZMod
      calc
        (s ^ 2 - 1 ^ 2) ^ 2 + 576 * (1 : ZMod 577) ^ 4
            = s ^ 4 - 2 * s ^ 2 + (577 : ZMod 577) := by ring
        _ = s ^ 4 - (1156 : ZMod 577) * s ^ 2 := by rw [h577_0, h1156]; ring
        _ = s ^ 2 * (s - 34) * (s + 34) := by ring
    rw [hfac]
    constructor
    · intro h0
      rcases mul_eq_zero.mp h0 with h1 | h3
      · rcases mul_eq_zero.mp h1 with hs2 | h2
        · exact Or.inl (eq_zero_of_pow_eq_zero hs2)
        · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
      · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h3))
    · rintro (rfl | rfl | rfl) <;> ring
  have hproj : projRootCountQ 577 = 3 := by
    unfold projRootCountQ
    rw [hR, Finset.card_insert_of_notMem (by simp [h0_ne_34, h0_ne_n34]),
      Finset.card_pair h34_ne_n34]
  have haff : affineZeroCountQ 577 = 1729 := by
    rw [affineZeroCountQ_eq_one_add_projRootCountQ 577, hproj]
  exact ⟨hproj, haff⟩

/-! ### Exact 4-Term Prime-Square Local Singular Series `δ_p(p^2)` over `ℚ` -/

/-- Exact 4-term prime-square local singular-series sum (`r = 0, 1, 2, 3`) over `ℚ`:
`δ_p(p^2) = 1 + ε_p ((1 + z_p (p - 1)) / p^2 - 1 / p) + (1 / p^2) (1 - 1 / p) - ε_p / p^3`
(`Proposition 9.18(ii)(b)`). -/
def deltaPrimeSq (p : ℕ) (zp : ℕ) (eps : ℚ) : ℚ :=
  1 + eps * ((1 + (zp : ℚ) * ((p : ℚ) - 1)) / (p : ℚ) ^ 2 - 1 / (p : ℚ)) +
    (1 / (p : ℚ) ^ 2) * (1 - 1 / (p : ℚ)) - eps / (p : ℚ) ^ 3

/-- Sign `ε_p = (-1 / p)` for odd primes `p`: `+1` if `p % 4 = 1`, `-1` if `p % 4 = 3`. -/
def epsModFour (p : ℕ) : ℚ :=
  if p % 4 = 1 then 1 else -1

/-- Exact equivalence between `deltaPrimeSq p (projRootCountQ p) eps` and the affine zero-count
local series `1 + A_full(p^2; p) + A_full(p^2; p^2) + A_full(p^2; p^3)`. -/
theorem deltaPrimeSq_eq_from_affineZeroCountQ (p : ℕ) [hp : Fact p.Prime] (eps : ℚ) :
    deltaPrimeSq p (projRootCountQ p) eps =
      1 + eps * ((affineZeroCountQ p : ℚ) / (p : ℚ) ^ 2 - 1 / (p : ℚ)) +
        (1 / (p : ℚ) ^ 2) * (1 - 1 / (p : ℚ)) - eps / (p : ℚ) ^ 3 := by
  unfold deltaPrimeSq
  have h1 : (1 : ℕ) ≤ p := le_trans (by decide) hp.out.two_le
  rw [affineZeroCountQ_eq_one_add_projRootCountQ p]
  push_cast [Nat.cast_sub h1]
  rfl

/-- **Exact Closed Form for `p % 4 = 3`, `p ≠ 3` (`Proposition 9.18(ii)(b)`, `eq:delta-p-sq`)**:
`δ_p(p^2) = 1 + 1 / p`. -/
theorem deltaPrimeSq_mod_four_eq_three (p : ℕ) [hp : Fact p.Prime]
    (hp4 : p % 4 = 3) (hp3 : p ≠ 3) :
    deltaPrimeSq p (projRootCountQ p) (-1) = 1 + 1 / (p : ℚ) := by
  rw [projRootCountQ_eq_zero_of_mod_four_eq_three p hp4 hp3]
  unfold deltaPrimeSq
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  field_simp [hp0]
  ring

/-- **Exact Factored Closed Form for `ε_p = +1` (`Proposition 9.18(ii)(b)`, `eq:delta-p-sq`)**:
For every `p ≠ 0` and every `zp : ℕ`,
`deltaPrimeSq p zp 1 = (1 - 1 / p) (1 + z_p / p + 2 / p^2)`. -/
theorem deltaPrimeSq_eps_one (p : ℕ) (hp0 : p ≠ 0) (zp : ℕ) :
    deltaPrimeSq p zp 1 =
      (1 - 1 / (p : ℚ)) * (1 + (zp : ℚ) / (p : ℚ) + 2 / (p : ℚ) ^ 2) := by
  unfold deltaPrimeSq
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
  field_simp [hpq]
  ring

/-- **Uniform Two-Sided `[A]` Bounds on `δ_p(p^2)` Across All Primes `p ≥ 5` (`Prop. 9.18(ii)`)**:
Discharging `projRootCountQ p` directly over `ZMod p` (with zero auxiliary hypotheses on `z_p`),
every prime `p ≥ 5` satisfies:
`1 - 1 / p < δ_p(p^2) < 1 + 3 / p` and `4 / 5 < δ_p(p^2) < 8 / 5`. -/
theorem deltaPrimeSq_uniform_bounds_of_ge_five (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    let delta := deltaPrimeSq p (projRootCountQ p) (epsModFour p)
    1 - 1 / (p : ℚ) < delta ∧
    delta < 1 + 3 / (p : ℚ) ∧
    (4 : ℚ) / 5 < delta ∧
    delta < (8 : ℚ) / 5 := by
  dsimp only
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 5) hp5)
  have hp5_q : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp5
  have h1p_le : 1 / (p : ℚ) ≤ 1 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp5_q
  have h3p_le : 3 / (p : ℚ) ≤ 3 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp5_q
  suffices hmain :
      1 - 1 / (p : ℚ) < deltaPrimeSq p (projRootCountQ p) (epsModFour p) ∧
      deltaPrimeSq p (projRootCountQ p) (epsModFour p) < 1 + 3 / (p : ℚ) by
    exact ⟨hmain.1, hmain.2, by linarith [hmain.1], by linarith [hmain.2]⟩
  rcases hp.out.eq_two_or_odd with rfl | hodd
  · omega
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod4 with hp1 | hp3_mod
  · -- Case p % 4 = 1
    unfold epsModFour
    simp only [hp1, ↓reduceIte]
    rw [deltaPrimeSq_eps_one p hp.out.ne_zero]
    have hzp_le : (projRootCountQ p : ℚ) ≤ 4 := by exact_mod_cast projRootCountQ_le_four p
    have hzp_nn : (0 : ℚ) ≤ (projRootCountQ p : ℚ) := Nat.cast_nonneg _
    constructor
    · have h1m_pos : (0 : ℚ) < 1 - 1 / (p : ℚ) := by linarith
      have hgt1 : (1 : ℚ) < 1 + (projRootCountQ p : ℚ) / (p : ℚ) + 2 / (p : ℚ) ^ 2 := by
        have h1 : (0 : ℚ) ≤ (projRootCountQ p : ℚ) / (p : ℚ) := div_nonneg hzp_nn hp_pos.le
        have h2 : (0 : ℚ) < 2 / (p : ℚ) ^ 2 := by positivity
        linarith
      nlinarith
    · rw [← sub_pos]
      have hrew :
          1 + 3 / (p : ℚ) -
            (1 - 1 / (p : ℚ)) * (1 + (projRootCountQ p : ℚ) / (p : ℚ) + 2 / (p : ℚ) ^ 2) =
          ((4 - (projRootCountQ p : ℚ)) * (p : ℚ) * ((p : ℚ) - 1) + 2 * (p : ℚ) + 2) /
            (p : ℚ) ^ 3 := by
        field_simp [hp_pos.ne']
        ring
      rw [hrew]
      apply div_pos _ (by positivity)
      have hprod_nn : 0 ≤ (4 - (projRootCountQ p : ℚ)) * (p : ℚ) * ((p : ℚ) - 1) :=
        mul_nonneg (mul_nonneg (by linarith) hp_pos.le) (by linarith)
      linarith
  · -- Case p % 4 = 3 (with p ≥ 5 ⇒ p ≠ 3)
    unfold epsModFour
    have hnot1 : p % 4 ≠ 1 := by omega
    simp only [hnot1, ↓reduceIte]
    rw [deltaPrimeSq_mod_four_eq_three p hp3_mod (by omega)]
    have h1p_pos : (0 : ℚ) < 1 / (p : ℚ) := div_pos one_pos hp_pos
    have h13 : 1 / (p : ℚ) < 3 / (p : ℚ) := div_lt_div_of_pos_right (by norm_num) hp_pos
    exact ⟨by linarith, by linarith⟩

/-! ### Ramified Prime-Square Local Factor Identities at `2, 3, 577` (`Proposition 9.18(ii)`) -/

/-- `2`-adic prime-square local factor `δ_2(p^2)` (`5 / 4` at `p = 2`, `1 - (2 / p) / 6` for odd `p`). -/
def delta2PrimeSq (p : ℕ) [Fact p.Prime] : ℚ :=
  if p = 2 then 5 / 4 else 1 - (legendreSym p 2 : ℚ) / 6

/-- `3`-adic prime-square local factor `δ_3(p^2) = 1 + (p^2 % 3) / 15` for `p ≠ 3`. -/
def delta3PrimeSq (p : ℕ) : ℚ :=
  1 + ((p ^ 2 % 3 : ℕ) : ℚ) / 15

/-- `577`-adic prime-square local factor `δ_{577}(p^2)`:
at `p = 577`, `1 + ((affineZeroCountQ 577 - 577) / 577^2) - 1 / 577^3`;
for `p ≠ 577`, `1 - (3 + 2 (6p / 577)) / 577^2` (`Proposition 9.18(ii)`). -/
def delta577PrimeSq (p : ℕ) : ℚ :=
  if p = 577 then
    1 + ((affineZeroCountQ 577 : ℚ) - 577) / (577 : ℚ) ^ 2 - 1 / (577 : ℚ) ^ 3
  else
    1 - (3 + 2 * (@legendreSym 577 ⟨prime_577⟩ (6 * (p : ℤ)) : ℚ)) / (577 : ℚ) ^ 2

/-- **Proposition 9.18(ii) (Complete Ramified Prime-Square Local Factor Identities at `2, 3, 577`)**:
1. `δ_2(4) = 5 / 4`, and for every odd prime `p ≠ 2`, `δ_2(p^2) ∈ {5 / 6, 7 / 6}`;
2. For every prime `p ≠ 3`, `p^2 % 3 = 1` and `δ_3(p^2) = 16 / 15`;
3. `δ_{577}(577^2) = 1 + (1152 · 577 - 1) / 577^3 = 192764736 / 192100033`, and for every prime
   `p ≠ 577`, `δ_{577}(p^2) ∈ {332924 / 332929, 332928 / 332929}`. -/
theorem prop_9_18_ii_ramified_prime_sq_factors :
    (@delta2PrimeSq 2 ⟨Nat.prime_two⟩ = 5 / 4) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      delta2PrimeSq p = 5 / 6 ∨ delta2PrimeSq p = 7 / 6) ∧
    (∀ p : ℕ, p.Prime → p ≠ 3 → p ^ 2 % 3 = 1 ∧ delta3PrimeSq p = 16 / 15) ∧
    delta577PrimeSq 577 = 1 + (1152 * 577 - 1 : ℚ) / (577 : ℚ) ^ 3 ∧
    delta577PrimeSq 577 = 192764736 / 192100033 ∧
    (∀ p : ℕ, p.Prime → p ≠ 577 →
      delta577PrimeSq p = 332924 / 332929 ∨ delta577PrimeSq p = 332928 / 332929) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold delta2PrimeSq
    norm_num
  · intro p hp hp2
    unfold delta2PrimeSq
    simp only [hp2, ↓reduceIte]
    have h2_ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0
      have := Int.le_of_dvd (by decide) hd
      have := hp.out.two_le
      omega
    rcases legendreSym.eq_one_or_neg_one p h2_ne with h1 | hn1
    · left; rw [h1]; norm_num
    · right; rw [hn1]; norm_num
  · intro p hp hp3
    have hnot3 : ¬ (3 ∣ p) := fun hd => hp3 ((hp.dvd_iff_eq (by decide)).mp hd)
    have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
    have hsq1 : p ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod]
      rcases hmod with h1 | h2
      · rw [h1]
      · rw [h2]
    exact ⟨hsq1, by unfold delta3PrimeSq; rw [hsq1]; norm_num⟩
  · unfold delta577PrimeSq
    simp only [↓reduceIte, projRootCountQ_and_affineZeroCountQ_577.2]
    norm_num
  · unfold delta577PrimeSq
    simp only [↓reduceIte, projRootCountQ_and_affineZeroCountQ_577.2]
    norm_num
  · intro p hp hp577
    have : Fact (Nat.Prime 577) := ⟨prime_577⟩
    unfold delta577PrimeSq
    simp only [hp577, ↓reduceIte]
    have h6p_ne : ((6 * (p : ℤ) : ℤ) : ZMod 577) ≠ 0 := by
      intro h0
      have hd_int := (ZMod.intCast_zmod_eq_zero_iff_dvd (6 * (p : ℤ)) 577).mp h0
      have hd_nat : 577 ∣ 6 * p := by exact_mod_cast hd_int
      rcases prime_577.dvd_mul.mp hd_nat with hd6 | hdp
      · omega
      · exact hp577 ((hp.dvd_iff_eq (by decide)).mp hdp)
    rcases @legendreSym.eq_one_or_neg_one 577 ⟨prime_577⟩ (6 * (p : ℤ)) h6p_ne with h1 | hn1
    · left; rw [h1]; norm_num
    · right; rw [hn1]; norm_num

end Sun24Conjecture
