module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Factorization.Basic
public import Sun24Conjecture.BasicAndScaling

@[expose] public section

/-!
# Sieve Thresholds, Plastic-Constant LP-Optimality, Hölder–Landreau Majorant, and `p`-Adic Filtration

This module formalizes the algebraic, linear-programming, divisor-majorant, and Fourier/filtration
rigidity theorems of §8, §9, and §10 unconditionally with zero proof gaps and zero custom axioms:
* **Theorem 1.6(ii) (`thm:P2`(ii), Radical `P_4` Root & Rational `s = 93/40` Margin)**:
  `s_sq = 4 / (4 - 3^{3/4}) ∈ (2, 3)` satisfies `256 (s_sq - 1)^4 = 27 s_sq^4`,
  `α_4 = (4 - 3^{3/4}) / 12 > 1 / 7`, `2 log(s_sq - 1) = 𝒥(s_sq)`, and at rational `s = 93 / 40`
  (`α = 40 / 279 > 1 / 7`), `256 (s - 1)^4 > 27 s^4` and `2 log(s - 1) > 𝒥(s)`.
* **Proposition 8.1 (`prop:P4-LP-rigidity`, Plastic-Constant Root, Convex LP, & `2^R` Parity Symmetry)**:
  - Existence and global uniqueness on `ℝ` of `ρ` with `ρ^3 - ρ - 1 = 0` (`ρ ∈ (1.3247, 1.3248)`),
    `α_4* = 1 / (3 (ρ + 1)) > α_4 > 1 / 7`, and the exact identities `ρ - 1 = ρ^{-4}`,
    `1 - ρ^{-1} = ρ^{-5}`, `1 - ρ^{-3} = ρ^{-2}`,
    `(ρ^{-1})^3 (1 - ρ^{-1})^2 = (ρ^{-3})^3 (1 - ρ^{-3})^2 = ρ^{-13}`,
    `log((ρ + 1) ρ^{-1}) = 2 log((ρ + 1) - 1)`;
  - Convex subgradient LP-optimality `W(x) ≥ max(0, u_0 - x) / (5 u_0 - 3)` with
    `u_0 = 3/5 + 1/(5 λ) ∈ (3/5, 1]`;
  - Exact `2^R` even-subset parity counts `#({S | Even #S}) = 2^R` and
    `#({S | Even #S ∧ i ∈ S}) = 2^{R-1}`, yielding two-sort parity symmetrization
    `∑_{j : Fin (R+1)} (W_1(x_j) + W_3(x_j)) / 2 ≥ 1`.
* **Theorem 9.8 (`thm:sq-density`) & Proposition 9.9(i) (`prop:holder-landreau`)**:
  - Pointwise odd-prime-power congruence root inequality `ρ_{-s}(p^a) ≥ (μ_sq * 1 * χ_{-4s})(p^a)`
    via exact Hensel lifting on `ZMod (p^a)`;
  - Complete proof of the general **Hölder–Landreau truncated divisor majorant**
    `τ(h) ≤ C(m, r)^γ ∑_{d ∣ h, d^m ≤ h^r} g(d)` for all `h ≥ 1`, plus the `(65, 16, 3.075, 412, 4)`
    specialization `16 / 65 < 1 / 4` and `g(p) < 7 / 4`.
* **Proposition 10.30(ii) (`prop:prog-K3-P3`, Exact Divisor-Factorization Dichotomy)**:
  Unconditional `ℕ` factorization dichotomy into `[M_0, √D]` vs. quasi-primes `d = d_- p`
  (`1 ≤ d_- < M_0`, `p` prime, `p^2 > D`).
* **Propositions 10.10(iii), 10.12, & 10.13(i)**:
  - Exact `sinh(1/2)` blow-up maximum attained uniquely at `w = tanh(1/2)` (`u = 1/2`);
  - Mod-`p` 2D Fourier `L¹`–`L^∞` conservation for non-negative amplifiers on `(ZMod p)²`;
  - Exact `p`-adic Hilbert-filtration closed forms `3 E_d = d(d+1)(d+2)`,
    `3 V_{4m} = m(8m^2 - 3m - 2)`, `24 V_{4m} = (4m)^3 - 24m^2 - 16m`, and asymptotic ratio
    `(7/4) V_{4m} / E_{4m} → 7/32`.
-/

namespace Sun24Conjecture

open scoped BigOperators Topology
open Filter

/-! ## Part 1: Theorem 1.6(ii) — Radical `P_4` Root & Rational `s = 93 / 40` Sieve Margin -/

/-- Radical `P_4` weighted linear-sieve root `s_sq = 4 / (4 - 3^{3/4})` (`Theorem 1.6(ii)`). -/
noncomputable def sSqRoot : ℝ :=
  4 / (4 - (3 : ℝ) ^ ((3 : ℝ) / 4))

/-- Radical `P_4` prime-factor exponent `α_4 = (4 - 3^{3/4}) / 12 = 1 / (3 s_sq)` (`Theorem 1.6(ii)`). -/
noncomputable def alpha4Sq : ℝ :=
  (4 - (3 : ℝ) ^ ((3 : ℝ) / 4)) / 12

/-- Closed-form Richert subtraction integral `𝒥(s) = (2/3) log(27 s^4 / (256 (s - 1)))` (`§8`). -/
noncomputable def sieveIntegralJ (s : ℝ) : ℝ :=
  (2 / 3 : ℝ) * Real.log (27 * s ^ 4 / (256 * (s - 1)))

theorem three_rpow_three_fourths_pow_four :
    ((3 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = 27 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem three_rpow_three_fourths_bounds :
    2 < (3 : ℝ) ^ ((3 : ℝ) / 4) ∧ (3 : ℝ) ^ ((3 : ℝ) / 4) < 8 / 3 := by
  set t : ℝ := (3 : ℝ) ^ ((3 : ℝ) / 4)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have ht4 : t ^ (4 : ℕ) = 27 := three_rpow_three_fourths_pow_four
  constructor
  · by_contra hle
    push Not at hle
    have h1 : t ^ 2 ≤ 4 := by nlinarith
    have h2 : t ^ 4 ≤ 16 := by nlinarith [sq_nonneg t]
    linarith
  · by_contra hge
    push Not at hge
    have h1 : (64 : ℝ) / 9 ≤ t ^ 2 := by nlinarith
    have h2 : (4096 : ℝ) / 81 ≤ t ^ 4 := by nlinarith
    linarith

/-- **Theorem 1.6(ii) (Exact Quartic Root Identity & Interval Bounds for `s_sq`)**:
`s_sq ∈ (2, 3)`, `α_4 = 1 / (3 s_sq)`, `256 (s_sq - 1)^4 = 27 s_sq^4`, and
`2 log(s_sq - 1) = 𝒥(s_sq)`. -/
theorem sSqRoot_identities :
    2 < sSqRoot ∧ sSqRoot < 3 ∧
      alpha4Sq = 1 / (3 * sSqRoot) ∧
      256 * (sSqRoot - 1) ^ 4 = 27 * sSqRoot ^ 4 ∧
      2 * Real.log (sSqRoot - 1) = sieveIntegralJ sSqRoot := by
  obtain ⟨ht_lo, ht_hi⟩ := three_rpow_three_fourths_bounds
  set t : ℝ := (3 : ℝ) ^ ((3 : ℝ) / 4)
  have hs_def : sSqRoot = 4 / (4 - t) := rfl
  have ha_def : alpha4Sq = (4 - t) / 12 := rfl
  have ht4 : t ^ 4 = 27 := three_rpow_three_fourths_pow_four
  have hden_pos : 0 < 4 - t := by linarith
  have hs_lo : 2 < sSqRoot := by
    rw [hs_def]
    exact (lt_div_iff₀ hden_pos).mpr (by linarith)
  have hs_hi : sSqRoot < 3 := by
    rw [hs_def]
    exact (div_lt_iff₀ hden_pos).mpr (by linarith)
  have halpha : alpha4Sq = 1 / (3 * sSqRoot) := by
    rw [ha_def, hs_def]
    field_simp [hden_pos.ne']
    ring
  have hsub : sSqRoot - 1 = t / (4 - t) := by
    rw [hs_def]
    field_simp [hden_pos.ne']
    ring
  have hquartic : 256 * (sSqRoot - 1) ^ 4 = 27 * sSqRoot ^ 4 := by
    rw [hsub, hs_def, div_pow, div_pow, ht4]
    have hden4 : (4 - t) ^ 4 ≠ 0 := pow_ne_zero 4 hden_pos.ne'
    field_simp [hden4]
    ring
  have hs1_pos : 0 < sSqRoot - 1 := by linarith
  have hJ : 2 * Real.log (sSqRoot - 1) = sieveIntegralJ sSqRoot := by
    unfold sieveIntegralJ
    have hdiv : 27 * sSqRoot ^ 4 / (256 * (sSqRoot - 1)) = (sSqRoot - 1) ^ (3 : ℕ) := by
      rw [← hquartic]
      field_simp [hs1_pos.ne']
    rw [hdiv, Real.log_pow]
    push_cast
    ring
  exact ⟨hs_lo, hs_hi, halpha, hquartic, hJ⟩

/-- **Theorem 1.6(ii) (`α_4 > 1 / 7`)**:
Because `16^4 = 65536 > 64827 = 7^4 · 27`, one has `α_4 = (4 - 3^{3/4}) / 12 > 1 / 7`. -/
theorem alpha4Sq_gt_one_seventh : (1 : ℝ) / 7 < alpha4Sq := by
  unfold alpha4Sq
  set t : ℝ := (3 : ℝ) ^ ((3 : ℝ) / 4)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have ht4 : t ^ 4 = 27 := three_rpow_three_fourths_pow_four
  have h7t_lt_16 : 7 * t < 16 := by
    by_contra hge
    push Not at hge
    have h1 : (256 : ℝ) ≤ (7 * t) ^ 2 := by nlinarith
    have h2 : (65536 : ℝ) ≤ (7 * t) ^ 4 := by nlinarith
    have h3 : (7 * t) ^ 4 = 2401 * t ^ 4 := by ring
    rw [h3, ht4] at h2
    norm_num at h2
  linarith

/-- **Theorem 1.6(ii) (Rational Cutoff `s = 93 / 40`, `α = 40 / 279 > 1 / 7`, Positive Margin)**:
At `s = 93 / 40`, `1 / (3 s) = 40 / 279 > 1 / 7`, `27 s^4 < 256 (s - 1)^4`, and
`𝒥(93 / 40) < 2 log(93 / 40 - 1)`. -/
theorem rational_cutoff_93_div_40_margin :
    let s : ℝ := 93 / 40
    1 / (3 * s) = (40 / 279 : ℝ) ∧
      (1 : ℝ) / 7 < 40 / 279 ∧
      27 * s ^ 4 < 256 * (s - 1) ^ 4 ∧
      sieveIntegralJ s < 2 * Real.log (s - 1) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  unfold sieveIntegralJ
  have hpos1 : (0 : ℝ) < 27 * (93 / 40 : ℝ) ^ 4 / (256 * (93 / 40 - 1)) := by norm_num
  have hlt : 27 * (93 / 40 : ℝ) ^ 4 / (256 * (93 / 40 - 1)) < ((93 / 40 : ℝ) - 1) ^ (3 : ℕ) := by
    norm_num
  have hlog := Real.log_lt_log hpos1 hlt
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-! ## Part 2: Proposition 8.1 (`prop:P4-LP-rigidity`) — Plastic Constant & Parity Symmetry -/

/-- Any real root of `x^3 - x - 1 = 0` satisfies `1 < x`, and `x^3 - x - 1 = 0` has a unique
real root `ρ ∈ (1.3247, 1.3248)`. -/
theorem plastic_cubic_unique_root :
    ∃! rho : ℝ, rho ^ 3 - rho - 1 = 0 := by
  have hgt1 : ∀ x : ℝ, x ^ 3 - x - 1 = 0 → 1 < x := by
    intro x hx
    by_contra hle1
    push Not at hle1
    by_cases hge_neg1 : -1 ≤ x
    · have hid : 4 * (x ^ 3 - x - 1) = (2 * x + 1) ^ 2 * (x - 1) - (x + 3) := by ring
      have hnonpos : (2 * x + 1) ^ 2 * (x - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
      linarith
    · push Not at hge_neg1
      have hx2 : 1 < x ^ 2 := by nlinarith
      have hneg : x * (x ^ 2 - 1) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith [show x ^ 3 - x - 1 = x * (x ^ 2 - 1) - 1 by ring]
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 - x - 1) (Set.Icc (1.3247 : ℝ) 1.3248) := by
    fun_prop
  have h0_mem : (0 : ℝ) ∈ (fun x : ℝ => x ^ 3 - x - 1) '' Set.Icc (1.3247 : ℝ) 1.3248 := by
    apply intermediate_value_Icc (by norm_num : (1.3247 : ℝ) ≤ 1.3248) hcont
    constructor <;> norm_num
  rcases h0_mem with ⟨rho, _, hrho⟩
  refine ⟨rho, hrho, fun y hy => ?_⟩
  have hr1 : 1 < rho := hgt1 rho hrho
  have hy1 : 1 < y := hgt1 y hy
  have hfac : (y - rho) * (y ^ 2 + y * rho + rho ^ 2 - 1) = 0 := by
    linarith [hy, hrho]
  have hquad_pos : 0 < y ^ 2 + y * rho + rho ^ 2 - 1 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hquad_pos.ne')

/-- The plastic constant `ρ = 1.32471795...`, unique real root of `ρ^3 - ρ - 1 = 0`. -/
noncomputable def plasticRho : ℝ :=
  Classical.choose plastic_cubic_unique_root.exists

/-- The plastic-constant `P_4` exponent `α_4* = 1 / (3 (ρ + 1)) = 0.14338656...` (`Prop. 8.1`). -/
noncomputable def alpha4Plastic : ℝ :=
  1 / (3 * (plasticRho + 1))

theorem plasticRho_cubic : plasticRho ^ 3 - plasticRho - 1 = 0 :=
  Classical.choose_spec plastic_cubic_unique_root.exists

theorem plasticRho_unique {y : ℝ} (hy : y ^ 3 - y - 1 = 0) : y = plasticRho :=
  plastic_cubic_unique_root.unique hy plasticRho_cubic

/-- `plasticRho ∈ (1.3247, 1.3248)` and `1 / 7 < alpha4Sq < alpha4Plastic` (`Proposition 8.1`). -/
theorem plasticRho_bounds_and_alpha_chain :
    1.3247 < plasticRho ∧ plasticRho < 1.3248 ∧
      (1 : ℝ) / 7 < alpha4Sq ∧ alpha4Sq < alpha4Plastic := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 - x - 1) (Set.Icc (1.3247 : ℝ) 1.3248) := by
    fun_prop
  have h0_mem : (0 : ℝ) ∈ (fun x : ℝ => x ^ 3 - x - 1) '' Set.Icc (1.3247 : ℝ) 1.3248 := by
    apply intermediate_value_Icc (by norm_num : (1.3247 : ℝ) ≤ 1.3248) hcont
    constructor <;> norm_num
  rcases h0_mem with ⟨r, ⟨hr_lo, hr_hi⟩, hr_eq⟩
  have hr_rho : r = plasticRho := plasticRho_unique hr_eq
  have hne_lo : r ≠ 1.3247 := by
    rintro rfl; norm_num at hr_eq
  have hne_hi : r ≠ 1.3248 := by
    rintro rfl; norm_num at hr_eq
  have hlo : 1.3247 < plasticRho := hr_rho ▸ lt_of_le_of_ne hr_lo hne_lo.symm
  have hhi : plasticRho < 1.3248 := hr_rho ▸ lt_of_le_of_ne hr_hi hne_hi
  refine ⟨hlo, hhi, alpha4Sq_gt_one_seventh, ?_⟩
  obtain ⟨_, _, halpha_eq, _, _⟩ := sSqRoot_identities
  rw [halpha_eq]
  unfold alpha4Plastic
  set t : ℝ := (3 : ℝ) ^ ((3 : ℝ) / 4)
  obtain ⟨ht_lo, ht_hi⟩ := three_rpow_three_fourths_bounds
  have ht4 : t ^ 4 = 27 := three_rpow_three_fourths_pow_four
  have h3312_lt : (3312 : ℝ) < 1453 * t := by
    by_contra hle
    push Not at hle
    have ht_pos : 0 < t := by linarith
    have h1 : (1453 * t) ^ 2 ≤ 3312 ^ 2 := by nlinarith
    have h2 : (1453 * t) ^ 4 ≤ 3312 ^ 4 := by nlinarith [sq_nonneg (1453 * t)]
    have h3 : (1453 * t) ^ 4 = 1453 ^ 4 * t ^ 4 := by ring
    rw [h3, ht4] at h2
    norm_num at h2
  have hden_pos : 0 < 4 - t := by linarith
  have hs_gt : (2.3248 : ℝ) < sSqRoot := by
    have hs_def : sSqRoot = 4 / (4 - t) := rfl
    rw [hs_def, show (2.3248 : ℝ) = 1453 / 625 by norm_num]
    exact (div_lt_div_iff₀ (by norm_num) hden_pos).mpr (by linarith)
  have hr1_lt_s : plasticRho + 1 < sSqRoot := by linarith
  have hr1_pos : 0 < 3 * (plasticRho + 1) := by linarith
  exact one_div_lt_one_div_of_lt hr1_pos (by linarith)

/-- **Proposition 8.1(i) (Exact Plastic-Constant Barycenter & Root Identities)**:
`ρ - 1 = ρ^{-4}`, `1 - ρ^{-1} = ρ^{-5}`, `1 - ρ^{-3} = ρ^{-2}`,
`(ρ^{-1})^3 (1 - ρ^{-1})^2 = (ρ^{-3})^3 (1 - ρ^{-3})^2 = ρ^{-13}`, and
`log((ρ + 1) ρ^{-1}) = 2 log((ρ + 1) - 1)`. -/
theorem plasticRho_barycenter_identities :
    let rho := plasticRho
    rho - 1 = (rho ^ 4)⁻¹ ∧
      1 - rho⁻¹ = (rho ^ 5)⁻¹ ∧
      1 - (rho ^ 3)⁻¹ = (rho ^ 2)⁻¹ ∧
      (rho⁻¹) ^ 3 * (1 - rho⁻¹) ^ 2 = (rho ^ 13)⁻¹ ∧
      ((rho ^ 3)⁻¹) ^ 3 * (1 - (rho ^ 3)⁻¹) ^ 2 = (rho ^ 13)⁻¹ ∧
      (rho⁻¹) ^ 3 * (1 - rho⁻¹) ^ 2 = ((rho ^ 3)⁻¹) ^ 3 * (1 - (rho ^ 3)⁻¹) ^ 2 ∧
      Real.log ((rho + 1) * rho⁻¹) = 2 * Real.log ((rho + 1) - 1) := by
  dsimp only
  obtain ⟨hlo, _, _, _⟩ := plasticRho_bounds_and_alpha_chain
  have hpos : 0 < plasticRho := by linarith
  have hne : plasticRho ≠ 0 := hpos.ne'
  have hcub : plasticRho ^ 3 = plasticRho + 1 := by linarith [plasticRho_cubic]
  have hid0 : plasticRho - 1 = (plasticRho ^ 4)⁻¹ := by
    have h4 : (plasticRho - 1) * plasticRho ^ 4 = 1 := by
      calc
        (plasticRho - 1) * plasticRho ^ 4
            = (plasticRho - 1) * plasticRho * plasticRho ^ 3 := by ring
        _ = (plasticRho - 1) * plasticRho * (plasticRho + 1) := by rw [hcub]
        _ = plasticRho ^ 3 - plasticRho := by ring
        _ = 1 := by linarith [hcub]
    have hne4 : plasticRho ^ 4 ≠ 0 := pow_ne_zero 4 hne
    field_simp [hne4]
    linarith [h4]
  have hid1 : 1 - plasticRho⁻¹ = (plasticRho ^ 5)⁻¹ := by
    have h5 : (plasticRho - 1) * plasticRho ^ 4 = 1 := by
      calc
        (plasticRho - 1) * plasticRho ^ 4 = (plasticRho - 1) * plasticRho * plasticRho ^ 3 := by ring
        _ = (plasticRho - 1) * plasticRho * (plasticRho + 1) := by rw [hcub]
        _ = 1 := by linarith [hcub]
    field_simp [hne]
    linarith [h5]
  have hid2 : 1 - (plasticRho ^ 3)⁻¹ = (plasticRho ^ 2)⁻¹ := by
    field_simp [hne]
    nlinarith [hcub]
  have hid3 : (plasticRho⁻¹) ^ 3 * (1 - plasticRho⁻¹) ^ 2 = (plasticRho ^ 13)⁻¹ := by
    rw [hid1]
    field_simp [hne]
  have hid4 : ((plasticRho ^ 3)⁻¹) ^ 3 * (1 - (plasticRho ^ 3)⁻¹) ^ 2 = (plasticRho ^ 13)⁻¹ := by
    rw [hid2]
    field_simp [hne]
  have hid5 : Real.log ((plasticRho + 1) * plasticRho⁻¹) = 2 * Real.log ((plasticRho + 1) - 1) := by
    have hprod : (plasticRho + 1) * plasticRho⁻¹ = plasticRho ^ (2 : ℕ) := by
      rw [← hcub]
      field_simp [hne]
    rw [hprod, Real.log_pow, add_sub_cancel_right]
    push_cast
    ring
  exact ⟨hid0, hid1, hid2, hid3, hid4, hid3.trans hid4.symm, hid5⟩

/-- **Proposition 8.1(ii) (Convex Subgradient LP-Optimality)**:
For any function `W : ℝ → ℝ` and supporting slope `λ ∈ ℝ` satisfying `W(3/5) ≥ 1/5`, `W(1) = 0`,
`W(x) ≥ 0`, and `W(x) ≥ 1/5 - λ (x - 3/5)` for all `x ∈ ℝ`, one automatically has `λ ≥ 1/2`,
`u_0 := 3/5 + 1 / (5 λ) ∈ (3/5, 1]`, and `W(x) ≥ max(0, u_0 - x) / (5 u_0 - 3)` for all `x ∈ ℝ`. -/
theorem prop_P4_LP_subgradient_optimality {W : ℝ → ℝ} {lambda : ℝ}
    (_hW35 : 1 / 5 ≤ W (3 / 5))
    (hW1 : W 1 = 0)
    (hW_nonneg : ∀ x : ℝ, 0 ≤ W x)
    (hsub : ∀ x : ℝ, 1 / 5 - lambda * (x - 3 / 5) ≤ W x) :
    let u0 := (3 : ℝ) / 5 + 1 / (5 * lambda)
    1 / 2 ≤ lambda ∧
      3 / 5 < u0 ∧ u0 ≤ 1 ∧
      ∀ x : ℝ, max 0 (u0 - x) / (5 * u0 - 3) ≤ W x := by
  dsimp only
  have hlam : 1 / 2 ≤ lambda := by
    have h1 := hsub 1
    rw [hW1] at h1
    linarith
  have hlam_pos : 0 < lambda := by linarith
  have h5lam_pos : 0 < 5 * lambda := by linarith
  set u0 : ℝ := 3 / 5 + 1 / (5 * lambda)
  have hu0_gt : 3 / 5 < u0 := by
    unfold u0
    have : 0 < 1 / (5 * lambda) := div_pos one_pos h5lam_pos
    linarith
  have hu0_le1 : u0 ≤ 1 := by
    unfold u0
    have : 1 / (5 * lambda) ≤ 2 / 5 :=
      (div_le_div_iff₀ h5lam_pos (by norm_num)).mpr (by linarith)
    linarith
  have hden : 5 * u0 - 3 = 1 / lambda := by
    unfold u0
    field_simp [hlam_pos.ne']
    ring
  have hden_pos : 0 < 5 * u0 - 3 := by linarith
  refine ⟨hlam, hu0_gt, hu0_le1, fun x => ?_⟩
  rcases le_or_gt (u0 - x) 0 with hle | hgt
  · rw [max_eq_left hle, zero_div]
    exact hW_nonneg x
  · rw [max_eq_right hgt.le, hden]
    have hrw : (u0 - x) / (1 / lambda) = 1 / 5 - lambda * (x - 3 / 5) := by
      unfold u0
      field_simp [hlam_pos.ne']
      ring
    rw [hrw]
    exact hsub x

/-! ### `2^R` Even-Subset Parity Symmetry and Two-Sort Sieve Weight Symmetrization -/

private def toggleElem {n : ℕ} (i : Fin n) (S : Finset (Fin n)) : Finset (Fin n) :=
  if i ∈ S then S.erase i else insert i S

private lemma toggleElem_involutive {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    toggleElem i (toggleElem i S) = S := by
  unfold toggleElem
  by_cases hi : i ∈ S
  · simp [hi, Finset.insert_erase hi]
  · simp [hi, Finset.erase_insert hi]

private lemma toggleElem_even_iff {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    Even (toggleElem i S).card ↔ ¬ Even S.card := by
  unfold toggleElem
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, Finset.card_erase_of_mem hi]
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
    rw [Nat.even_sub hpos]
    simp [Nat.even_iff]
  · simp only [hi, ↓reduceIte, Finset.card_insert_of_notMem hi, Nat.even_add_one]

private lemma toggleElem_mem_other {n : ℕ} {i j : Fin n} (hne : j ≠ i) (S : Finset (Fin n)) :
    i ∈ toggleElem j S ↔ i ∈ S := by
  unfold toggleElem
  by_cases hj : j ∈ S
  · simp [hj, hne.symm]
  · simp [hj, hne.symm]

private lemma filter_add_filter_not_card {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h2.2 h1.2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hp : p x <;> tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- **Proposition 8.1(ii) (Exact `2^R` Count of Even-Cardinality Subsets of `Fin (R + 1)`)**:
`#({S ∈ Finset.univ.powerset | Even S.card}) = 2^R`. -/
theorem even_subsets_card (R : ℕ) :
    ((Finset.univ : Finset (Fin (R + 1))).powerset.filter (fun S => Even S.card)).card =
      2 ^ R := by
  set U := (Finset.univ : Finset (Fin (R + 1))).powerset
  set E := U.filter (fun S => Even S.card)
  set O := U.filter (fun S => ¬ Even S.card)
  have hbij : E.card = O.card := by
    refine Finset.card_bij (fun S _ => toggleElem 0 S) ?_ ?_ ?_
    · intro S hS
      simp only [E, O, U, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      exact ⟨Finset.subset_univ _, fun hEv => (toggleElem_even_iff 0 S).mp hEv hS.2⟩
    · intro S1 _ S2 _ hEq
      have := congrArg (toggleElem 0) hEq
      rwa [toggleElem_involutive, toggleElem_involutive] at this
    · intro T hT
      simp only [E, O, U, Finset.mem_filter, Finset.mem_powerset] at hT ⊢
      refine ⟨toggleElem 0 T, ⟨Finset.subset_univ _, (toggleElem_even_iff 0 T).mpr hT.2⟩,
        toggleElem_involutive 0 T⟩
  have hsum : E.card + O.card = U.card := filter_add_filter_not_card U (fun S => Even S.card)
  have hU : U.card = 2 ^ (R + 1) := by simp [U]
  rw [hbij, hU, pow_succ] at hsum
  omega

/-- **Proposition 8.1(ii) (Exact `2^{R - 1}` Count of Even Subsets Containing `i : Fin (R + 1)`)**:
For every `R ≥ 1` and every `i : Fin (R + 1)`,
`#({S ∈ Finset.univ.powerset | Even S.card ∧ i ∈ S}) = 2^(R - 1)`. -/
theorem even_subsets_mem_card {R : ℕ} (hR : 1 ≤ R) (i : Fin (R + 1)) :
    ((Finset.univ : Finset (Fin (R + 1))).powerset.filter
      (fun S => Even S.card ∧ i ∈ S)).card = 2 ^ (R - 1) := by
  set U := (Finset.univ : Finset (Fin (R + 1))).powerset
  let j : Fin (R + 1) := ⟨if i.val = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hne : j ≠ i := by
    intro hEq
    have hv : (if i.val = 0 then 1 else 0) = i.val := congrArg Fin.val hEq
    split_ifs at hv <;> omega
  set Mi := U.filter (fun S => i ∈ S)
  set Ni := U.filter (fun S => i ∉ S)
  have hMi_Ni : Mi.card = Ni.card := by
    refine Finset.card_bij (fun S _ => S.erase i) ?_ ?_ ?_
    · intro S hS
      simp only [Mi, Ni, U, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      exact ⟨Finset.subset_univ _, Finset.notMem_erase i S⟩
    · intro S1 hS1 S2 hS2 hEq
      simp only [Mi, Finset.mem_filter] at hS1 hS2
      rw [← Finset.insert_erase hS1.2, ← Finset.insert_erase hS2.2, hEq]
    · intro T hT
      simp only [Mi, Ni, U, Finset.mem_filter, Finset.mem_powerset] at hT ⊢
      exact ⟨insert i T, ⟨Finset.subset_univ _, Finset.mem_insert_self i T⟩,
        Finset.erase_insert hT.2⟩
  have hMi_sum : Mi.card + Ni.card = U.card := filter_add_filter_not_card U (fun S => i ∈ S)
  have hU : U.card = 2 ^ (R + 1) := by simp [U]
  have hMi_card : Mi.card = 2 ^ R := by
    rw [hMi_Ni, hU, pow_succ] at hMi_sum
    omega
  set Ei := Mi.filter (fun S => Even S.card)
  set Oi := Mi.filter (fun S => ¬ Even S.card)
  have hEi_Oi : Ei.card = Oi.card := by
    refine Finset.card_bij (fun S _ => toggleElem j S) ?_ ?_ ?_
    · intro S hS
      simp only [Ei, Oi, Mi, U, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
      exact ⟨⟨Finset.subset_univ _, (toggleElem_mem_other hne S).mpr hS.1.2⟩,
        fun hEv => (toggleElem_even_iff j S).mp hEv hS.2⟩
    · intro S1 _ S2 _ hEq
      have := congrArg (toggleElem j) hEq
      rwa [toggleElem_involutive, toggleElem_involutive] at this
    · intro T hT
      simp only [Ei, Oi, Mi, U, Finset.mem_filter, Finset.mem_powerset] at hT ⊢
      refine ⟨toggleElem j T,
        ⟨⟨Finset.subset_univ _, (toggleElem_mem_other hne T).mpr hT.1.2⟩,
          (toggleElem_even_iff j T).mpr hT.2⟩,
        toggleElem_involutive j T⟩
  have hEi_sum : Ei.card + Oi.card = Mi.card := filter_add_filter_not_card Mi (fun S => Even S.card)
  have hR_pow : 2 ^ R = 2 * 2 ^ (R - 1) := by
    rcases R with _ | R0
    · omega
    · simp [pow_succ, mul_comm]
  have hEi_eq : Ei = U.filter (fun S => Even S.card ∧ i ∈ S) := by
    ext S
    simp only [Ei, Mi, Finset.mem_filter, and_assoc, and_comm (a := i ∈ S)]
  rw [← hEi_eq]
  rw [hEi_Oi, hMi_card, hR_pow] at hEi_sum
  omega

/-- **Proposition 8.1(ii) (Two-Sort Parity-Aware Sieve Weight Symmetrization)**:
For `R ≥ 1`, if `(W_1, W_3)` satisfies `∑_{j ∉ S} W_1(x_j) + ∑_{j ∈ S} W_3(x_j) ≥ 1` for every
even-cardinality subset `S ⊆ Fin (R + 1)`, then averaging over all `2^R` even subsets yields
`∑_{j : Fin (R + 1)} (W_1(x_j) + W_3(x_j)) / 2 ≥ 1`. -/
theorem two_sort_parity_symmetrization {R : ℕ} (hR : 1 ≤ R)
    (W1 W3 : ℝ → ℝ) (x : Fin (R + 1) → ℝ)
    (hadm : ∀ S : Finset (Fin (R + 1)), Even S.card →
      1 ≤ (∑ j ∈ Finset.univ \ S, W1 (x j)) + (∑ j ∈ S, W3 (x j))) :
    1 ≤ ∑ j : Fin (R + 1), (W1 (x j) + W3 (x j)) / 2 := by
  set E := (Finset.univ : Finset (Fin (R + 1))).powerset.filter (fun S => Even S.card)
  have hE_card : E.card = 2 ^ R := even_subsets_card R
  have hsum_ge : (E.card : ℝ) ≤
      ∑ S ∈ E, ((∑ j ∈ Finset.univ \ S, W1 (x j)) + (∑ j ∈ S, W3 (x j))) := by
    calc
      (E.card : ℝ) = ∑ _S ∈ E, (1 : ℝ) := by simp
      _ ≤ ∑ S ∈ E, ((∑ j ∈ Finset.univ \ S, W1 (x j)) + (∑ j ∈ S, W3 (x j))) := by
          refine Finset.sum_le_sum fun S hS => ?_
          simp only [E, Finset.mem_filter] at hS
          exact hadm S hS.2
  have hpoint : ∀ S ∈ E,
      (∑ j ∈ Finset.univ \ S, W1 (x j)) + (∑ j ∈ S, W3 (x j)) =
        ∑ j : Fin (R + 1), (if j ∈ S then W3 (x j) else W1 (x j)) := by
    intro S _
    have h1 : ∑ j ∈ Finset.univ \ S, W1 (x j) =
        ∑ j : Fin (R + 1), (if j ∉ S then W1 (x j) else 0) := by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp
    have h2 : ∑ j ∈ S, W3 (x j) =
        ∑ j : Fin (R + 1), (if j ∈ S then W3 (x j) else 0) := by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S <;> simp [hj]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_comm] at hsum_ge
  have hinner : ∀ j : Fin (R + 1),
      (∑ S ∈ E, (if j ∈ S then W3 (x j) else W1 (x j))) =
        (2 ^ (R - 1) : ℝ) * (W1 (x j) + W3 (x j)) := by
    intro j
    set Ej := E.filter (fun S => j ∈ S)
    set Nj := E.filter (fun S => j ∉ S)
    have hEj_card : Ej.card = 2 ^ (R - 1) := by
      have hEq : Ej = (Finset.univ : Finset (Fin (R + 1))).powerset.filter
          (fun S => Even S.card ∧ j ∈ S) := by
        ext S; simp [Ej, E]
      rw [hEq]
      exact even_subsets_mem_card hR j
    have hNj_card : Nj.card = 2 ^ (R - 1) := by
      have hadd : Ej.card + Nj.card = E.card := filter_add_filter_not_card E (fun S => j ∈ S)
      have h2R : 2 ^ R = 2 ^ (R - 1) + 2 ^ (R - 1) := by
        rcases R with _ | R0
        · omega
        · simp only [Nat.add_sub_cancel, pow_succ]
          omega
      omega
    have hsplit : (∑ S ∈ E, (if j ∈ S then W3 (x j) else W1 (x j))) =
        (∑ S ∈ Ej, W3 (x j)) + (∑ S ∈ Nj, W1 (x j)) := by
      have ha : (∑ S ∈ E, (if j ∈ S then W3 (x j) else W1 (x j))) =
          (∑ S ∈ E, (if j ∈ S then W3 (x j) else 0)) +
          (∑ S ∈ E, (if j ∉ S then W1 (x j) else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hj : j ∈ S <;> simp [hj]
      rw [ha, ← Finset.sum_filter, ← Finset.sum_filter]
    rw [hsplit, Finset.sum_const, Finset.sum_const, hEj_card, hNj_card]
    simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  simp_rw [hinner, ← Finset.mul_sum] at hsum_ge
  rw [hE_card] at hsum_ge
  have h2R_cast : ((2 ^ R : ℕ) : ℝ) = 2 * (2 ^ (R - 1) : ℝ) := by
    rcases R with _ | R0
    · omega
    · simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
  rw [h2R_cast] at hsum_ge
  have hpow_pos : (0 : ℝ) < (2 ^ (R - 1) : ℝ) := by positivity
  have hsum2 : (2 : ℝ) ≤ ∑ j : Fin (R + 1), (W1 (x j) + W3 (x j)) := by
    nlinarith
  have hdiv : (∑ j : Fin (R + 1), (W1 (x j) + W3 (x j)) / 2) =
      (∑ j : Fin (R + 1), (W1 (x j) + W3 (x j))) / 2 := by
    rw [Finset.sum_div]
  linarith

/-! ## Part 3: Theorem 9.8 — Pointwise Odd-Prime-Power Congruence Root Inequality -/

/-- Congruence root count `ρ_{-s}(d) = #{x ∈ ZMod d : x^2 = -s}` (`Theorem 9.8`). -/
def rhoCongRoot (s : ℤ) (d : ℕ) [NeZero d] : ℕ :=
  ((Finset.univ : Finset (ZMod d)).filter (fun x => x ^ 2 = (-s : ZMod d))).card

/-- Prime-power values `μ_sq(p^k)` (`1` at `k = 0`, `-1` at `k = 2`, `0` otherwise). -/
def muSqPrimePow : ℕ → ℤ
  | 0 => 1
  | 2 => -1
  | _ => 0

/-- Exact Dirichlet convolution `(μ_sq * 1 * χ_{-4s})(p^a)` on prime powers `p^a` (`Theorem 9.8`). -/
def convMuSqOneChiPrimePow (p : ℕ) [Fact p.Prime] (s : ℤ) (a : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (a + 1),
    muSqPrimePow k * (∑ c ∈ Finset.range (a - k + 1), (legendreSym p (-4 * s)) ^ c)

theorem convMuSqOneChiPrimePow_closed_form (p : ℕ) [Fact p.Prime] (s : ℤ) {a : ℕ} (ha : 1 ≤ a) :
    convMuSqOneChiPrimePow p s a =
      (legendreSym p (-4 * s)) ^ (a - 1) * (1 + legendreSym p (-4 * s)) := by
  unfold convMuSqOneChiPrimePow
  rcases a with _ | a0
  · omega
  rcases a0 with _ | a1
  · simp [Finset.sum_range_succ, muSqPrimePow]
  · rw [Finset.sum_range_succ']
    rw [Finset.sum_range_succ']
    rw [Finset.sum_range_succ']
    have hzero : ∑ x ∈ Finset.range a1,
        muSqPrimePow (x + 3) *
          (∑ c ∈ Finset.range (a1 + 2 - (x + 3) + 1), (legendreSym p (-4 * s)) ^ c) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [muSqPrimePow]
    rw [hzero, zero_add]
    dsimp [muSqPrimePow]
    have hsub : a1 + 2 - 2 + 1 = a1 + 1 := by omega
    rw [hsub]
    set chi := legendreSym p (-4 * s)
    have h1 : a1 + 1 + 1 = (a1 + 1) + 1 := rfl
    have h0_sum :
        (∑ c ∈ Finset.range (a1 + 1 + 2), chi ^ c) =
          (∑ c ∈ Finset.range (a1 + 1), chi ^ c) + chi ^ (a1 + 1) + chi ^ (a1 + 2) := by
      rw [show a1 + 1 + 2 = (a1 + 1 + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ]
    rw [h0_sum]
    have hm0 : muSqPrimePow 0 = 1 := rfl
    have hm1 : muSqPrimePow 1 = 0 := rfl
    have hm2 : muSqPrimePow 2 = -1 := rfl
    change (-1) * (∑ c ∈ Finset.range (a1 + 1), chi ^ c) +
        0 * (∑ c ∈ Finset.range (a1 + 1 + 1), chi ^ c) +
        1 * ((∑ c ∈ Finset.range (a1 + 1), chi ^ c) + chi ^ (a1 + 1) + chi ^ (a1 + 2)) =
      chi ^ (a1 + 1) * (1 + chi)
    rw [pow_succ chi (a1 + 1)]
    ring

private lemma hensel_lift_sq_odd_prime {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (s : ℤ) (hnot_dvd : ¬ ((p : ℤ) ∣ s)) (hsq : IsSquare ((-s : ℤ) : ZMod p)) :
    ∀ a : ℕ, 1 ≤ a → ∃ r : ZMod (p ^ a), r ^ 2 = (-s : ZMod (p ^ a)) := by
  intro a ha
  induction a with
  | zero => omega
  | succ a ih =>
    rcases a with _ | a0
    · rcases hsq with ⟨r, hr⟩
      rw [pow_one]
      exact ⟨r, by simpa [sq] using hr.symm⟩
    · obtain ⟨r, hr⟩ := ih (by omega)
      have : NeZero (p ^ (a0 + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
      set R : ℕ := r.val
      have hr_int : ((p ^ (a0 + 1) : ℕ) : ℤ) ∣ ((R : ℤ) ^ 2 + s) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ (a0 + 1))).mp
        push_cast
        rw [ZMod.natCast_zmod_val, hr]
        ring
      rcases hr_int with ⟨q, hq⟩
      have h2_ne : (2 : ZMod p) ≠ 0 := by
        intro h0
        have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h0
        have hle := Nat.le_of_dvd (by decide) hd
        have := hp.out.two_le
        omega
      have hR_ne : (R : ZMod p) ≠ 0 := by
        intro h0
        have hp_R : (p : ℤ) ∣ (R : ℤ) :=
          Int.ofNat_dvd.mpr ((ZMod.natCast_eq_zero_iff R p).mp h0)
        have hp_pow : (p : ℤ) ∣ ((p ^ (a0 + 1) : ℕ) : ℤ) := by
          push_cast; exact dvd_pow_self (p : ℤ) (Nat.succ_ne_zero a0)
        have hp_sum : (p : ℤ) ∣ ((R : ℤ) ^ 2 + s) := hq ▸ dvd_mul_of_dvd_left hp_pow q
        have hp_R2 : (p : ℤ) ∣ (R : ℤ) ^ 2 := dvd_trans hp_R ⟨(R : ℤ), sq (R : ℤ)⟩
        exact hnot_dvd ((Int.dvd_add_right hp_R2).mp hp_sum)
      have h2R_ne : (2 * (R : ZMod p)) ≠ 0 := mul_ne_zero h2_ne hR_ne
      set t : ℕ := ((-(q : ZMod p)) * (2 * (R : ZMod p))⁻¹).val
      have ht_mod : (p : ℤ) ∣ (q + 2 * (R : ℤ) * (t : ℤ)) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
        push_cast
        rw [ZMod.natCast_zmod_val]
        have hinv : (2 * (R : ZMod p)) * (2 * (R : ZMod p))⁻¹ = 1 := mul_inv_cancel₀ h2R_ne
        calc
          (q : ZMod p) + 2 * (R : ZMod p) * (-(q : ZMod p) * (2 * (R : ZMod p))⁻¹)
              = (q : ZMod p) - (q : ZMod p) * ((2 * (R : ZMod p)) * (2 * (R : ZMod p))⁻¹) := by
                ring
          _ = 0 := by rw [hinv]; ring
      rcases ht_mod with ⟨m, hm⟩
      set R' : ℤ := (R : ℤ) + (p : ℤ) ^ (a0 + 1) * (t : ℤ)
      have hdiv_next : ((p ^ (a0 + 2) : ℕ) : ℤ) ∣ (R' ^ 2 + s) := by
        refine ⟨m + (p : ℤ) ^ a0 * (t : ℤ) ^ 2, ?_⟩
        push_cast
        have hexp : R' ^ 2 + s =
            ((R : ℤ) ^ 2 + s) + (p : ℤ) ^ (a0 + 1) * (2 * (R : ℤ) * (t : ℤ)) +
            (p : ℤ) ^ (2 * a0 + 2) * (t : ℤ) ^ 2 := by
          unfold R'; ring
        have hpow_split : (p : ℤ) ^ (2 * a0 + 2) = (p : ℤ) ^ (a0 + 2) * (p : ℤ) ^ a0 := by
          rw [← pow_add]; congr 1; omega
        rw [hexp]
        have hq' : (R : ℤ) ^ 2 + s = (p : ℤ) ^ (a0 + 1) * q := by push_cast at hq; exact hq
        rw [hq', hpow_split]
        calc
          (p : ℤ) ^ (a0 + 1) * q + (p : ℤ) ^ (a0 + 1) * (2 * (R : ℤ) * (t : ℤ)) +
              (p : ℤ) ^ (a0 + 2) * (p : ℤ) ^ a0 * (t : ℤ) ^ 2
              = (p : ℤ) ^ (a0 + 1) * (q + 2 * (R : ℤ) * (t : ℤ)) +
                (p : ℤ) ^ (a0 + 2) * (p : ℤ) ^ a0 * (t : ℤ) ^ 2 := by ring
          _ = (p : ℤ) ^ (a0 + 1) * ((p : ℤ) * m) +
                (p : ℤ) ^ (a0 + 2) * (p : ℤ) ^ a0 * (t : ℤ) ^ 2 := by rw [hm]
          _ = (p : ℤ) ^ (a0 + 2) * (m + (p : ℤ) ^ a0 * (t : ℤ) ^ 2) := by
                rw [pow_succ (p : ℤ) (a0 + 1)]; ring
      have : NeZero (p ^ (a0 + 2)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
      refine ⟨(R' : ZMod (p ^ (a0 + 2))), ?_⟩
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (R' ^ 2 + s) (p ^ (a0 + 2))).mpr hdiv_next
      push_cast at hz
      linear_combination hz

/-- **Theorem 9.8 (`thm:sq-density`, Pointwise Odd-Prime-Power Congruence Root Inequality)**:
For every odd prime `p` (`p ≠ 2`), every integer `s ∈ ℤ`, and every `a ≥ 1`:
1. `0 ≤ (μ_sq * 1 * χ_{-4s})(p^a) ≤ ρ_{-s}(p^a)`;
2. When `p ∤ s`, `ρ_{-s}(p^a) = 1 + χ_{-4s}(p) = (μ_sq * 1 * χ_{-4s})(p^a)` with exact equality;
3. When `p ∣ s` and `a = 1`, `ρ_{-s}(p) = 1 = (μ_sq * 1 * χ_{-4s})(p)`. -/
theorem rhoCongRoot_prime_pow_ge_conv {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (s : ℤ) {a : ℕ} (ha : 1 ≤ a) :
    haveI : NeZero (p ^ a) := ⟨pow_ne_zero a hp.out.ne_zero⟩
    0 ≤ convMuSqOneChiPrimePow p s a ∧
      convMuSqOneChiPrimePow p s a ≤ (rhoCongRoot s (p ^ a) : ℤ) ∧
      (¬ ((p : ℤ) ∣ s) →
        (rhoCongRoot s (p ^ a) : ℤ) = 1 + legendreSym p (-4 * s) ∧
        (rhoCongRoot s (p ^ a) : ℤ) = convMuSqOneChiPrimePow p s a) ∧
      (((p : ℤ) ∣ s) → a = 1 → (rhoCongRoot s p : ℤ) = 1) := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.out.ne_zero⟩
  rw [convMuSqOneChiPrimePow_closed_form p s ha]
  have hchi4 : legendreSym p (-4 * s) = legendreSym p (-s) := by
    rw [show -4 * s = (2 : ℤ) ^ 2 * (-s) by ring, legendreSym.mul]
    have h2_ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0
      have hle := Int.le_of_dvd (by decide) hd
      have := hp.out.two_le
      omega
    have hsq2 : legendreSym p ((2 : ℤ) ^ 2) = 1 := by
      unfold legendreSym
      have h4_eq : (((2 : ℤ) ^ 2 : ℤ) : ZMod p) = ((2 : ℤ) : ZMod p) ^ 2 := by
        push_cast; norm_num
      rw [h4_eq]
      exact quadraticChar_sq_one' h2_ne
    rw [hsq2, one_mul]
  by_cases hdvd : (p : ℤ) ∣ s
  · -- Case p ∣ s: legendreSym p (-4 * s) = 0
    have hchi0 : legendreSym p (-4 * s) = 0 := by
      rw [hchi4, legendreSym.eq_zero_iff]
      push_cast
      exact neg_eq_zero.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd s p).mpr hdvd)
    rw [hchi0]
    rcases eq_or_lt_of_le ha with rfl | ha2
    · simp only [Nat.sub_self, pow_zero, add_zero, one_mul, pow_one]
      have hrho1 : rhoCongRoot s p = 1 := by
        unfold rhoCongRoot
        have hs0 : (-s : ZMod p) = 0 :=
          neg_eq_zero.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd s p).mpr hdvd)
        rw [hs0]
        have hflt : (Finset.univ : Finset (ZMod p)).filter (fun x => x ^ 2 = 0) = {0} := by
          ext x
          simp
        rw [hflt, Finset.card_singleton]
      rw [hrho1]
      simp [hdvd]
    · have h0pow : (0 : ℤ) ^ (a - 1) = 0 := zero_pow (by omega)
      rw [h0pow, zero_mul]
      refine ⟨le_rfl, Nat.cast_nonneg _, fun h => absurd hdvd h, fun _ h1 => by omega⟩
  · -- Case p ∤ s: legendreSym p (-s) ∈ {1, -1}
    have hns_ne : ((-s : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      rw [Int.cast_neg, neg_eq_zero] at h0
      exact hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp h0)
    rcases legendreSym.eq_one_or_neg_one p hns_ne with h1 | hneg1
    · -- Subcase legendreSym p (-s) = 1: IsSquare (-s : ZMod p), Hensel gives 2 roots mod p^a
      have hchi_one : legendreSym p (-4 * s) = 1 := hchi4.trans h1
      rw [hchi_one, one_pow, one_mul]
      have hsq_mod_p : IsSquare ((-s : ℤ) : ZMod p) :=
        (quadraticChar_one_iff_isSquare hns_ne).mp h1
      obtain ⟨r, hr⟩ := hensel_lift_sq_odd_prime hp2 s hdvd hsq_mod_p a ha
      have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.out.ne_zero⟩
      -- Show {x : ZMod (p^a) | x^2 = -s} = {r, -r} with r ≠ -r
      have hp_not_r : ¬ (p ∣ r.val) := by
        intro hpr
        have hpa_dvd : ((p ^ a : ℕ) : ℤ) ∣ ((r.val : ℤ) ^ 2 + s) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ a)).mp
          push_cast; rw [ZMod.natCast_zmod_val, hr]; ring
        have hp_pa : (p : ℤ) ∣ ((p ^ a : ℕ) : ℤ) := by
          push_cast; exact dvd_pow_self (p : ℤ) (by omega)
        have hp_sum : (p : ℤ) ∣ ((r.val : ℤ) ^ 2 + s) := dvd_trans hp_pa hpa_dvd
        have hp_r2 : (p : ℤ) ∣ (r.val : ℤ) ^ 2 :=
          dvd_trans (Int.ofNat_dvd.mpr hpr) ⟨(r.val : ℤ), sq _⟩
        exact hdvd ((Int.dvd_add_right hp_r2).mp hp_sum)
      have hr_ne_neg : r ≠ -r := by
        intro heq
        have h2r : ((2 * r.val : ℕ) : ZMod (p ^ a)) = 0 := by
          push_cast; rw [ZMod.natCast_zmod_val]
          linear_combination heq
        have hpa_2r : p ^ a ∣ 2 * r.val := (ZMod.natCast_eq_zero_iff _ _).mp h2r
        have hp_2r : p ∣ 2 * r.val := dvd_trans (dvd_pow_self p (by omega)) hpa_2r
        rcases hp.out.dvd_mul.mp hp_2r with hp_2 | hp_r
        · have := Nat.le_of_dvd (by decide) hp_2
          have := hp.out.two_le
          omega
        · exact hp_not_r hp_r
      have hset : (Finset.univ : Finset (ZMod (p ^ a))).filter
          (fun x => x ^ 2 = (-s : ZMod (p ^ a))) = {r, -r} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hx
          have hprod0 : (x - r) * (x + r) = 0 := by
            calc
              (x - r) * (x + r) = x ^ 2 - r ^ 2 := by ring
              _ = 0 := by rw [hx, hr]; ring
          -- At most one of (x - r), (x + r) is divisible by p
          by_cases hdiv_sub : p ∣ (x - r).val
          · left
            have hnot_add : ¬ (p ∣ (x + r).val) := by
              intro hdiv_add
              set diff_z : ℤ := ((x + r).val : ℤ) - ((x - r).val : ℤ) - 2 * (r.val : ℤ)
              have hsum2r : (diff_z : ZMod (p ^ a)) = 0 := by
                unfold diff_z
                push_cast
                simp only [ZMod.natCast_zmod_val]
                ring
              have hpa_2r := (ZMod.intCast_zmod_eq_zero_iff_dvd diff_z (p ^ a)).mp hsum2r
              have hp_diff : (p : ℤ) ∣ diff_z :=
                dvd_trans (by push_cast; exact dvd_pow_self (p : ℤ) (by omega)) hpa_2r
              have hp_12 : (p : ℤ) ∣ (((x + r).val : ℤ) - ((x - r).val : ℤ)) :=
                dvd_sub (Int.ofNat_dvd.mpr hdiv_add) (Int.ofNat_dvd.mpr hdiv_sub)
              have hp_2r : (p : ℤ) ∣ 2 * (r.val : ℤ) := by
                rcases hp_diff with ⟨k1, hk1⟩
                rcases hp_12 with ⟨k2, hk2⟩
                exact ⟨k2 - k1, by unfold diff_z at hk1; linarith⟩
              have hp_2r_nat : p ∣ 2 * r.val := Int.ofNat_dvd.mp (by push_cast; exact hp_2r)
              rcases hp.out.dvd_mul.mp hp_2r_nat with hp_2 | hp_r
              · have := Nat.le_of_dvd (by decide) hp_2
                have := hp.out.two_le
                omega
              · exact hp_not_r hp_r
            have hcop_add : Nat.Coprime (x + r).val (p ^ a) :=
              ((hp.out.coprime_iff_not_dvd.mpr hnot_add).symm).pow_right a
            have hunit_add : IsUnit (x + r) := by
              rw [← ZMod.natCast_zmod_val (x + r)]
              exact (ZMod.isUnit_iff_coprime _ _).mpr hcop_add
            have hsub0 : x - r = 0 := hunit_add.mul_left_eq_zero.mp (by simpa [mul_comm] using hprod0)
            exact sub_eq_zero.mp hsub0
          · right
            have hcop_sub : Nat.Coprime (x - r).val (p ^ a) :=
              ((hp.out.coprime_iff_not_dvd.mpr hdiv_sub).symm).pow_right a
            have hunit_sub : IsUnit (x - r) := by
              rw [← ZMod.natCast_zmod_val (x - r)]
              exact (ZMod.isUnit_iff_coprime _ _).mpr hcop_sub
            have hadd0 : x + r = 0 := hunit_sub.mul_right_eq_zero.mp hprod0
            exact eq_neg_of_add_eq_zero_left hadd0
        · rintro (rfl | rfl)
          · exact hr
          · rw [neg_sq]; exact hr
      have hrho2 : rhoCongRoot s (p ^ a) = 2 := by
        unfold rhoCongRoot
        rw [hset, Finset.card_pair hr_ne_neg]
      rw [hrho2]
      refine ⟨by norm_num, by norm_num, fun _ => ⟨by norm_num, by norm_num⟩,
        fun h => absurd h hdvd⟩
    · -- Subcase legendreSym p (-s) = -1: 0 roots mod p^a
      have hchi_neg1 : legendreSym p (-4 * s) = -1 := hchi4.trans hneg1
      rw [hchi_neg1]
      have hzero_rhs : (-1 : ℤ) ^ (a - 1) * (1 + -1) = 0 := by ring
      rw [hzero_rhs]
      have hnsq : ¬ IsSquare ((-s : ℤ) : ZMod p) :=
        quadraticChar_neg_one_iff_not_isSquare.mp hneg1
      have hrho0 : rhoCongRoot s (p ^ a) = 0 := by
        unfold rhoCongRoot
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _ hx
        have hcast_hom := ZMod.castHom (dvd_pow_self p (by omega : a ≠ 0)) (ZMod p)
        have hx_p : (hcast_hom x) ^ 2 = ((-s : ℤ) : ZMod p) := by
          have := congrArg hcast_hom hx
          simpa [map_pow] using this
        exact hnsq ⟨hcast_hom x, by simpa [sq] using hx_p.symm⟩
      rw [hrho0]
      refine ⟨le_rfl, le_rfl, fun _ => ⟨by norm_num, by norm_num⟩,
        fun h => absurd h hdvd⟩

/-! ## Part 4: Proposition 9.9(i) (`prop:holder-landreau`) — Truncated Divisor Majorant -/

/-- Prime-power generalized divisor value `τ_α(p^a) = (∏_{j=0}^{a-1} (α + j)) / a!`. -/
noncomputable def tauPrimePow (alpha : ℝ) (a : ℕ) : ℝ :=
  (∏ j ∈ Finset.range a, (alpha + (j : ℝ))) / (Nat.factorial a : ℝ)

/-- Multiplicative generalized divisor function `τ_α(n)` defined via prime factorization. -/
noncomputable def tauAlpha (alpha : ℝ) (n : ℕ) : ℝ :=
  n.factorization.prod (fun _ a => tauPrimePow alpha a)

/-- Multiplicative Landreau–Hölder weight `g(d)` of Proposition 9.9(i) (`g(1) = 1`,
`g(p^b) = τ_{r/(m-r)}(p^b)^γ (u b^q)^{γ - 1}` for `b ≥ 1`). -/
noncomputable def holderLandreauWeight (m r : ℕ) (u gamma : ℝ) (q : ℕ) (d : ℕ) : ℝ :=
  d.factorization.prod (fun _ b =>
    if b = 0 then 1
    else
      tauPrimePow ((r : ℝ) / ((m - r : ℕ) : ℝ)) b ^ gamma *
        (u * ((b : ℝ) ^ q)) ^ (gamma - 1))

theorem tauPrimePow_zero (alpha : ℝ) : tauPrimePow alpha 0 = 1 := by
  simp [tauPrimePow]

theorem tauPrimePow_one_left (a : ℕ) : tauPrimePow 1 a = 1 := by
  unfold tauPrimePow
  have hprod : (∏ j ∈ Finset.range a, ((1 : ℝ) + (j : ℝ))) = (Nat.factorial a : ℝ) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      push_cast
      ring
  rw [hprod]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a))

theorem tauPrimePow_nonneg {alpha : ℝ} (halpha : 0 ≤ alpha) (a : ℕ) :
    0 ≤ tauPrimePow alpha a := by
  unfold tauPrimePow
  refine div_nonneg (Finset.prod_nonneg fun j _ => by positivity) (Nat.cast_nonneg _)

theorem tauPrimePow_pos {alpha : ℝ} (halpha : 0 < alpha) (a : ℕ) :
    0 < tauPrimePow alpha a := by
  unfold tauPrimePow
  exact div_pos (Finset.prod_pos fun j _ => by positivity)
    (Nat.cast_pos.mpr (Nat.factorial_pos a))

/-- **Chu–Vandermonde Identity for Rising Factorials / `tauPrimePow`**:
For all `α, β ∈ ℝ` and `a ∈ ℕ`, `∑_{b=0}^a τ_α(p^b) τ_β(p^{a-b}) = τ_{α + β}(p^a)`. -/
theorem tauPrimePow_chu_vandermonde (alpha beta : ℝ) (a : ℕ) :
    (∑ b ∈ Finset.range (a + 1), tauPrimePow alpha b * tauPrimePow beta (a - b)) =
      tauPrimePow (alpha + beta) a := by
  let poch (x : ℝ) (n : ℕ) : ℝ := ∏ j ∈ Finset.range n, (x + (j : ℝ))
  have hpoch_succ : ∀ (x : ℝ) (n : ℕ), poch x (n + 1) = poch x n * (x + (n : ℝ)) :=
    fun x n => Finset.prod_range_succ _ n
  have hpoch_binom : ∀ n : ℕ,
      (∑ b ∈ Finset.range (n + 1), (Nat.choose n b : ℝ) * poch alpha b * poch beta (n - b)) =
        poch (alpha + beta) n := by
    intro n
    induction n with
    | zero => simp [poch]
    | succ n ih =>
      rw [hpoch_succ, ← ih, Finset.sum_mul]
      have hsplit : ∀ b ∈ Finset.range (n + 1),
          (Nat.choose n b : ℝ) * poch alpha b * poch beta (n - b) * (alpha + beta + (n : ℝ)) =
            (Nat.choose n b : ℝ) * poch alpha (b + 1) * poch beta (n - b) +
            (Nat.choose n b : ℝ) * poch alpha b * poch beta (n + 1 - b) := by
        intro b hb
        rw [Finset.mem_range] at hb
        have hsub : n + 1 - b = (n - b) + 1 := by omega
        rw [hpoch_succ alpha b, hsub, hpoch_succ beta (n - b)]
        have hnb : ((n - b : ℕ) : ℝ) = (n : ℝ) - (b : ℝ) := Nat.cast_sub (by omega)
        rw [hnb]
        ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      dsimp only [poch]
      have hshift1 : (∑ b ∈ Finset.range (n + 1),
            (Nat.choose n b : ℝ) * (∏ j ∈ Finset.range (b + 1), (alpha + (j : ℝ))) *
              (∏ j ∈ Finset.range (n - b), (beta + (j : ℝ)))) =
          (∑ k ∈ Finset.range n,
            (Nat.choose n k : ℝ) * (∏ j ∈ Finset.range (k + 1), (alpha + (j : ℝ))) *
              (∏ j ∈ Finset.range (n - k), (beta + (j : ℝ)))) +
          (∏ j ∈ Finset.range (n + 1), (alpha + (j : ℝ))) := by
        rw [Finset.sum_range_succ]
        simp
      have hshift2 : (∑ b ∈ Finset.range (n + 1),
            (Nat.choose n b : ℝ) * (∏ j ∈ Finset.range b, (alpha + (j : ℝ))) *
              (∏ j ∈ Finset.range (n + 1 - b), (beta + (j : ℝ)))) =
          (∏ j ∈ Finset.range (n + 1), (beta + (j : ℝ))) +
          (∑ k ∈ Finset.range n,
            (Nat.choose n (k + 1) : ℝ) * (∏ j ∈ Finset.range (k + 1), (alpha + (j : ℝ))) *
              (∏ j ∈ Finset.range (n - k), (beta + (j : ℝ)))) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, Finset.range_zero, Finset.prod_empty,
          one_mul, Nat.sub_zero, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.succ_sub_succ_eq_sub]
      have hrhs_expand :
          (∑ b ∈ Finset.range (n + 2),
            (Nat.choose (n + 1) b : ℝ) * (∏ j ∈ Finset.range b, (alpha + (j : ℝ))) *
              (∏ j ∈ Finset.range (n + 1 - b), (beta + (j : ℝ)))) =
          (∏ j ∈ Finset.range (n + 1), (beta + (j : ℝ))) +
          (∑ k ∈ Finset.range n,
            (Nat.choose (n + 1) (k + 1) : ℝ) * (∏ j ∈ Finset.range (k + 1), (alpha + (j : ℝ))) *
              (∏ j ∈ Finset.range (n - k), (beta + (j : ℝ)))) +
          (∏ j ∈ Finset.range (n + 1), (alpha + (j : ℝ))) := by
        rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ' _ (n + 1),
          Finset.sum_range_succ _ n]
        simp only [Nat.choose_zero_right, Nat.cast_one, Finset.range_zero, Finset.prod_empty,
          one_mul, Nat.sub_zero, Nat.choose_self, Nat.sub_self, mul_one]
        have hmid : (∑ k ∈ Finset.range n,
              (Nat.choose (n + 1) (k + 1) : ℝ) * (∏ j ∈ Finset.range (k + 1), (alpha + (j : ℝ))) *
                (∏ j ∈ Finset.range (n + 1 - (k + 1)), (beta + (j : ℝ)))) =
            (∑ k ∈ Finset.range n,
              (Nat.choose (n + 1) (k + 1) : ℝ) * (∏ j ∈ Finset.range (k + 1), (alpha + (j : ℝ))) *
                (∏ j ∈ Finset.range (n - k), (beta + (j : ℝ)))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.succ_sub_succ_eq_sub]
        rw [hmid]
        ring
      have hpascal : (∑ k ∈ Finset.range n,
            (Nat.choose n k : ℝ) * (∏ j ∈ Finset.range (k + 1), (alpha + (j : ℝ))) *
              (∏ j ∈ Finset.range (n - k), (beta + (j : ℝ)))) +
          (∑ k ∈ Finset.range n,
            (Nat.choose n (k + 1) : ℝ) * (∏ j ∈ Finset.range (k + 1), (alpha + (j : ℝ))) *
              (∏ j ∈ Finset.range (n - k), (beta + (j : ℝ)))) =
          (∑ k ∈ Finset.range n,
            (Nat.choose (n + 1) (k + 1) : ℝ) * (∏ j ∈ Finset.range (k + 1), (alpha + (j : ℝ))) *
              (∏ j ∈ Finset.range (n - k), (beta + (j : ℝ)))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]
        ring
      linarith
  have hfac_ne : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  unfold tauPrimePow
  have hpb := hpoch_binom a
  dsimp only [poch] at hpb
  rw [← hpb, Finset.sum_div]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mem_range] at hb
  have hchoose_fac : (Nat.choose a b : ℝ) / (Nat.factorial a : ℝ) =
      1 / ((Nat.factorial b : ℝ) * (Nat.factorial (a - b) : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : b ≤ a)
    have hcast : (Nat.choose a b : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial (a - b) : ℝ) =
        (Nat.factorial a : ℝ) := by exact_mod_cast hnat
    have hfb : (Nat.factorial b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    have hfab : (Nat.factorial (a - b) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac_ne, hfb, hfab]
    linarith
  calc
    (∏ j ∈ Finset.range b, (alpha + (j : ℝ))) / (Nat.factorial b : ℝ) *
        ((∏ j ∈ Finset.range (a - b), (beta + (j : ℝ))) / (Nat.factorial (a - b) : ℝ))
        = (1 / ((Nat.factorial b : ℝ) * (Nat.factorial (a - b) : ℝ))) *
          (∏ j ∈ Finset.range b, (alpha + (j : ℝ))) *
          (∏ j ∈ Finset.range (a - b), (beta + (j : ℝ))) := by ring
    _ = ((Nat.choose a b : ℝ) / (Nat.factorial a : ℝ)) *
          (∏ j ∈ Finset.range b, (alpha + (j : ℝ))) *
          (∏ j ∈ Finset.range (a - b), (beta + (j : ℝ))) := by rw [← hchoose_fac]
    _ = (Nat.choose a b : ℝ) * (∏ j ∈ Finset.range b, (alpha + (j : ℝ))) *
          (∏ j ∈ Finset.range (a - b), (beta + (j : ℝ))) / (Nat.factorial a : ℝ) := by ring

/-- Prime-power coprime induction principle on positive natural numbers `h ≥ 1`. -/
private lemma rec_prime_pow_coprime {P : ℕ → Prop}
    (h1 : P 1)
    (hpp : ∀ (p a : ℕ), p.Prime → 1 ≤ a → P (p ^ a))
    (hmul : ∀ (p a m : ℕ), p.Prime → 1 ≤ a → 1 ≤ m → ¬ (p ∣ m) →
      P (p ^ a) → P m → P (p ^ a * m)) :
    ∀ h : ℕ, 1 ≤ h → P h := by
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro hh1
    by_cases heq1 : h = 1
    · subst heq1; exact h1
    · have hh2 : 2 ≤ h := by omega
      set p := h.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ h := Nat.minFac_dvd h
      set a := h.factorization p
      have ha_pos : 1 ≤ a := (hp.dvd_iff_one_le_factorization (by omega)).mp hp_dvd
      set m := ordCompl[p] h
      have hdecomp : p ^ a * m = h := Nat.ordProj_mul_ordCompl_eq_self h p
      have hm_pos : 1 ≤ m := Nat.ordCompl_pos p (by omega)
      have hnot_pm : ¬ (p ∣ m) := Nat.not_dvd_ordCompl hp (by omega)
      by_cases hm1 : m = 1
      · rw [← hdecomp, hm1, mul_one]
        exact hpp p a hp ha_pos
      · have hpa_ge2 : 2 ≤ p ^ a := by
          calc 2 ≤ p := hp.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha_pos
        have hm_lt : m < h := by
          rw [← hdecomp]
          nlinarith
        rw [← hdecomp]
        exact hmul p a m hp ha_pos hm_pos hnot_pm (hpp p a hp ha_pos) (ih m hm_lt hm_pos)

private lemma sum_divisors_prime_pow_mul_not_dvd {p a m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) (hnot : ¬ (p ∣ m)) (F : ℕ → ℝ) :
    (∑ d ∈ (p ^ a * m).divisors, F d) =
      ∑ b ∈ Finset.range (a + 1), ∑ d' ∈ m.divisors, F (p ^ b * d') := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun bd _ => p ^ bd.1 * bd.2) ?_ ?_ ?_ ?_
  · intro ⟨b, d'⟩ hbd
    simp only [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hbd ⊢
    refine ⟨mul_dvd_mul (pow_dvd_pow p (by omega)) hbd.2.1, ?_⟩
    exact mul_ne_zero (pow_ne_zero a hp.ne_zero) (by omega)
  · intro ⟨b1, d1⟩ h1 ⟨b2, d2⟩ h2 hEq
    simp only [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at h1 h2
    dsimp only at hEq
    have hd1_ne : d1 ≠ 0 := by rintro rfl; simp at h1
    have hd2_ne : d2 ≠ 0 := by rintro rfl; simp at h2
    have hnot_d1 : ¬ (p ∣ d1) := fun hpd => hnot (dvd_trans hpd h1.2.1)
    have hnot_d2 : ¬ (p ∣ d2) := fun hpd => hnot (dvd_trans hpd h2.2.1)
    have hf1 : (p ^ b1 * d1).factorization p = b1 := by
      rw [Nat.factorization_mul (pow_ne_zero b1 hp.ne_zero) hd1_ne, add_apply,
        Nat.factorization_pow_self hp,
        Nat.factorization_eq_zero_of_not_dvd hnot_d1, add_zero]
    have hf2 : (p ^ b2 * d2).factorization p = b2 := by
      rw [Nat.factorization_mul (pow_ne_zero b2 hp.ne_zero) hd2_ne, add_apply,
        Nat.factorization_pow_self hp,
        Nat.factorization_eq_zero_of_not_dvd hnot_d2, add_zero]
    have hb_eq : b1 = b2 := by rw [← hf1, hEq, hf2]
    subst hb_eq
    have hd_eq : d1 = d2 := mul_left_cancel₀ (pow_ne_zero b1 hp.ne_zero) hEq
    subst hd_eq
    rfl
  · intro d hd
    rw [Nat.mem_divisors] at hd
    have hd_ne : d ≠ 0 := by
      rintro rfl
      rcases hd.1 with ⟨k, hk⟩
      rw [zero_mul] at hk
      exact hd.2 hk
    set b := d.factorization p
    set d' := ordCompl[p] d
    have hd_eq : p ^ b * d' = d := Nat.ordProj_mul_ordCompl_eq_self d p
    have hm_ne : m ≠ 0 := by omega
    have hpa_ne : p ^ a ≠ 0 := pow_ne_zero a hp.ne_zero
    have hb_le : b ≤ a := by
      have hle := (Nat.factorization_le_iff_dvd hd_ne (mul_ne_zero hpa_ne hm_ne)).mpr hd.1 p
      rw [Nat.factorization_mul hpa_ne hm_ne, add_apply,
        Nat.factorization_pow_self hp,
        Nat.factorization_eq_zero_of_not_dvd hnot, add_zero] at hle
      exact hle
    have hnot_d' : ¬ (p ∣ d') := Nat.not_dvd_ordCompl hp hd_ne
    have hcop_d'_pa : Nat.Coprime d' (p ^ a) :=
      ((hp.coprime_iff_not_dvd.mpr hnot_d').symm).pow_right a
    have hd'_dvd_m : d' ∣ m := by
      have hd'_dvd_prod : d' ∣ m * p ^ a := by
        rw [mul_comm]
        exact dvd_trans ⟨p ^ b, by rw [← hd_eq, mul_comm]⟩ hd.1
      exact hcop_d'_pa.dvd_of_dvd_mul_right hd'_dvd_prod
    refine ⟨⟨b, d'⟩, ?_, hd_eq⟩
    simp only [Finset.mem_product, Finset.mem_range, Nat.mem_divisors]
    exact ⟨by omega, hd'_dvd_m, hm_ne⟩
  · intros; rfl

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (y : ℝ) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Real.mul_rpow ha_nn hs_nn, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma finsupp_prod_mul_coprime {h1 h2 : ℕ} (hh1 : 1 ≤ h1) (hh2 : 1 ≤ h2)
    (hcop : Nat.Coprime h1 h2) (f : ℕ → ℕ → ℝ) (_hf0 : ∀ p, f p 0 = 1) :
    (h1 * h2).factorization.prod f = h1.factorization.prod f * h2.factorization.prod f := by
  rw [Nat.prod_factorization_eq_prod_primeFactors,
    Nat.prod_factorization_eq_prod_primeFactors,
    Nat.prod_factorization_eq_prod_primeFactors]
  have hdisj : Disjoint h1.primeFactors h2.primeFactors := hcop.disjoint_primeFactors
  have hunion : (h1 * h2).primeFactors = h1.primeFactors ∪ h2.primeFactors :=
    Nat.primeFactors_mul (by omega) (by omega)
  rw [hunion, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnot2 : p ∉ h2.primeFactors := Finset.disjoint_left.mp hdisj hp
    have hz2 : h2.factorization p = 0 := Finsupp.notMem_support_iff.mp hnot2
    rw [Nat.factorization_mul (by omega) (by omega), add_apply, hz2, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnot1 : p ∉ h1.primeFactors := Finset.disjoint_right.mp hdisj hp
    have hz1 : h1.factorization p = 0 := Finsupp.notMem_support_iff.mp hnot1
    rw [Nat.factorization_mul (by omega) (by omega), add_apply, hz1, zero_add]

private lemma finsupp_prod_prime_pow {p a : ℕ} (hp : p.Prime)
    (f : ℕ → ℕ → ℝ) (hf0 : ∀ q, f q 0 = 1) :
    (p ^ a).factorization.prod f = f p a := by
  rw [hp.factorization_pow, Finsupp.prod_single_index (hf0 p)]

theorem tauAlpha_one_right (alpha : ℝ) : tauAlpha alpha 1 = 1 := by
  simp [tauAlpha]

theorem tauAlpha_one_left {h : ℕ} (_hh : 1 ≤ h) : tauAlpha 1 h = 1 := by
  unfold tauAlpha Finsupp.prod
  exact Finset.prod_eq_one fun _ _ => tauPrimePow_one_left _

theorem tauAlpha_nonneg {alpha : ℝ} (halpha : 0 ≤ alpha) (n : ℕ) :
    0 ≤ tauAlpha alpha n := by
  unfold tauAlpha
  exact Finset.prod_nonneg fun p _ => tauPrimePow_nonneg halpha _

theorem tauAlpha_dirichlet_conv (alpha beta : ℝ) :
    ∀ h : ℕ, 1 ≤ h →
      (∑ d ∈ h.divisors, tauAlpha alpha d * tauAlpha beta (h / d)) =
        tauAlpha (alpha + beta) h := by
  refine rec_prime_pow_coprime ?_ ?_ ?_
  · simp [tauAlpha_one_right]
  · intro p a hp _ha
    rw [Nat.sum_divisors_prime_pow hp]
    unfold tauAlpha
    rw [finsupp_prod_prime_pow hp _ (fun _ => tauPrimePow_zero _)]
    rw [← tauPrimePow_chu_vandermonde alpha beta a]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_range] at hb
    have hdiv : p ^ a / p ^ b = p ^ (a - b) :=
      Nat.pow_div (by omega) hp.pos
    rw [hdiv,
      finsupp_prod_prime_pow hp _ (fun _ => tauPrimePow_zero _),
      finsupp_prod_prime_pow hp _ (fun _ => tauPrimePow_zero _)]
  · intro p a m hp ha hm hnot ih_pa ih_m
    have hcop : Nat.Coprime (p ^ a) m := (hp.coprime_iff_not_dvd.mpr hnot).pow_left a
    rw [sum_divisors_prime_pow_mul_not_dvd hp hm hnot]
    have hterm : ∀ b ∈ Finset.range (a + 1), ∀ d' ∈ m.divisors,
        tauAlpha alpha (p ^ b * d') * tauAlpha beta ((p ^ a * m) / (p ^ b * d')) =
          (tauAlpha alpha (p ^ b) * tauAlpha beta (p ^ a / p ^ b)) *
          (tauAlpha alpha d' * tauAlpha beta (m / d')) := by
      intro b hb d' hd'
      rw [Finset.mem_range] at hb
      rw [Nat.mem_divisors] at hd'
      have hd'_pos : 1 ≤ d' := Nat.pos_of_dvd_of_pos hd'.1 hm
      have hnot_d' : ¬ (p ∣ d') := fun hpd => hnot (dvd_trans hpd hd'.1)
      have hcop1 : Nat.Coprime (p ^ b) d' := (hp.coprime_iff_not_dvd.mpr hnot_d').pow_left b
      have hdiv_eq : (p ^ a * m) / (p ^ b * d') = (p ^ a / p ^ b) * (m / d') :=
        (Nat.div_mul_div_comm (pow_dvd_pow p (by omega : b ≤ a)) hd'.1).symm
      have hpb_dvd : p ^ a / p ^ b = p ^ (a - b) := Nat.pow_div (by omega) hp.pos
      have hmd'_pos : 1 ≤ m / d' := Nat.div_pos (Nat.le_of_dvd hm hd'.1) hd'_pos
      have hnot_md' : ¬ (p ∣ (m / d')) :=
        fun hpm => hnot (dvd_trans hpm (Nat.div_dvd_of_dvd hd'.1))
      have hcop2 : Nat.Coprime (p ^ a / p ^ b) (m / d') := by
        rw [hpb_dvd]
        exact (hp.coprime_iff_not_dvd.mpr hnot_md').pow_left (a - b)
      unfold tauAlpha
      rw [hdiv_eq,
        finsupp_prod_mul_coprime (Nat.one_le_pow b p hp.pos) hd'_pos hcop1 _
          (fun _ => tauPrimePow_zero _),
        finsupp_prod_mul_coprime (by rw [hpb_dvd]; exact Nat.one_le_pow _ p hp.pos) hmd'_pos hcop2 _
          (fun _ => tauPrimePow_zero _)]
      ring
    have hsum_eq :
        (∑ b ∈ Finset.range (a + 1), ∑ d' ∈ m.divisors,
          tauAlpha alpha (p ^ b * d') * tauAlpha beta ((p ^ a * m) / (p ^ b * d'))) =
        (∑ b ∈ Finset.range (a + 1), tauAlpha alpha (p ^ b) * tauAlpha beta (p ^ a / p ^ b)) *
        (∑ d' ∈ m.divisors, tauAlpha alpha d' * tauAlpha beta (m / d')) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (hterm b hb)
    have hpa_sum :
        (∑ b ∈ Finset.range (a + 1), tauAlpha alpha (p ^ b) * tauAlpha beta (p ^ a / p ^ b)) =
          ∑ d ∈ (p ^ a).divisors, tauAlpha alpha d * tauAlpha beta (p ^ a / d) :=
      (Nat.sum_divisors_prime_pow hp
        (f := fun d => tauAlpha alpha d * tauAlpha beta (p ^ a / d))).symm
    rw [hsum_eq, hpa_sum, ih_pa, ih_m]
    unfold tauAlpha
    exact (finsupp_prod_mul_coprime (Nat.one_le_pow a p hp.pos) hm hcop _
      (fun _ => tauPrimePow_zero _)).symm

/-- `m`-tuples `(d_0, ..., d_{m-1})` of divisors of `h` multiplying to `h`. -/
def factorTuples (m h : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset (fun _ : Fin m => h.divisors)).filter (fun t => (∏ i : Fin m, t i) = h)

private lemma sum_factorTuples_tauAlpha :
    ∀ (m : ℕ), 1 ≤ m → ∀ (alpha : ℝ) (h : ℕ), 1 ≤ h →
      (∑ t ∈ factorTuples m h, (∏ i : Fin m, tauAlpha alpha (t i))) =
        tauAlpha ((m : ℝ) * alpha) h := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro alpha h hh
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · -- m = 0: factorTuples 1 h has unique element (fun _ => h)
      have hset : factorTuples 1 h = {fun _ : Fin 1 => h} := by
        ext t
        simp only [factorTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton,
          Fin.prod_univ_one]
        constructor
        · rintro ⟨_, ht0⟩
          ext i
          rw [Fin.eq_zero i]
          exact ht0
        · rintro rfl
          exact ⟨fun _ => Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩, rfl⟩
      rw [hset, Finset.sum_singleton, Fin.prod_univ_one]
      push_cast
      rw [one_mul]
    · -- Inductive step: split Fin (m + 1) into t 0 = d ∈ h.divisors and Fin.tail t ∈ factorTuples m (h / d)
      have hbij :
          (∑ t ∈ factorTuples (m + 1) h, (∏ i : Fin (m + 1), tauAlpha alpha (t i))) =
          ∑ dt ∈ h.divisors.sigma (fun d => factorTuples m (h / d)),
            tauAlpha alpha dt.1 * (∏ j : Fin m, tauAlpha alpha (dt.2 j)) := by
        refine Finset.sum_bij
          (fun t _ => ⟨t 0, Fin.tail t⟩) ?_ ?_ ?_ ?_
        · intro t ht
          simp only [factorTuples, Finset.mem_filter, Fintype.mem_piFinset] at ht
          rcases ht with ⟨ht_div, ht_prod⟩
          rw [Fin.prod_univ_succ] at ht_prod
          have ht0_mem : t 0 ∈ h.divisors := ht_div 0
          have ht0_pos : 0 < t 0 := Nat.pos_of_mem_divisors ht0_mem
          have htail_prod : (∏ j : Fin m, Fin.tail t j) = h / t 0 := by
            have : t 0 * (∏ j : Fin m, Fin.tail t j) = t 0 * (h / t 0) := by
              dsimp only [Fin.tail]
              rw [ht_prod, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ht0_mem)]
            exact mul_left_cancel₀ ht0_pos.ne' this
          simp only [Finset.mem_sigma, factorTuples, Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨ht0_mem, fun j => ?_, htail_prod⟩
          rw [Nat.mem_divisors]
          refine ⟨?_, ?_⟩
          · rw [← htail_prod]
            exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
          · have hle : t 0 ≤ h := Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors ht0_mem)
            exact (Nat.div_pos hle ht0_pos).ne'
        · intro t1 _ t2 _ hEq
          simp only [Sigma.mk.inj_iff] at hEq
          rcases hEq with ⟨h0, htail⟩
          have htail_eq : Fin.tail t1 = Fin.tail t2 := eq_of_heq htail
          ext i
          refine Fin.cases h0 (fun j => ?_) i
          exact congrFun htail_eq j
        · intro ⟨d, u⟩ hdu
          simp only [Finset.mem_sigma, factorTuples, Finset.mem_filter,
            Fintype.mem_piFinset] at hdu
          rcases hdu with ⟨hd_mem, hu_div, hu_prod⟩
          let t : Fin (m + 1) → ℕ := Fin.cons d u
          have ht_prod : (∏ i : Fin (m + 1), t i) = h := by
            rw [Fin.prod_univ_succ]
            simp only [t, Fin.cons_zero, Fin.cons_succ]
            rw [hu_prod]
            exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd_mem)
          refine ⟨t, ?_, ?_⟩
          · simp only [factorTuples, Finset.mem_filter, Fintype.mem_piFinset]
            refine ⟨fun i => ?_, ht_prod⟩
            refine Fin.cases hd_mem (fun j => ?_) i
            have hj := Nat.dvd_of_mem_divisors (hu_div j)
            exact Nat.mem_divisors.mpr
              ⟨dvd_trans hj (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd_mem)), by omega⟩
          · simp [t]
        · intro t _
          rw [Fin.prod_univ_succ]
          rfl
      rw [hbij, Finset.sum_sigma]
      have hinner : ∀ d ∈ h.divisors,
          (∑ u ∈ factorTuples m (h / d),
            tauAlpha alpha d * (∏ j : Fin m, tauAlpha alpha (u j))) =
          tauAlpha alpha d * tauAlpha ((m : ℝ) * alpha) (h / d) := by
        intro d hd
        rw [← Finset.mul_sum]
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hd_le : d ≤ h := Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hd)
        rw [ih hm_pos alpha (h / d) (Nat.div_pos hd_le hd_pos)]
      rw [Finset.sum_congr rfl hinner, tauAlpha_dirichlet_conv _ _ h hh]
      push_cast
      ring_nf

/-- **Landreau's `r`-Smallest-Factors Pigeonhole Lemma**:
For `1 ≤ r < m` and any `t : Fin m → ℕ` with `∀ i, 1 ≤ t i`, the `r`-element subset `S ⊆ Fin m`
minimizing `∏_{i ∈ S} t_i` satisfies `(∏_{i ∈ S} t_i)^m ≤ (∏_{i : Fin m} t_i)^r`. -/
theorem exists_r_smallest_factors_bound {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m)
    (t : Fin m → ℕ) (ht_pos : ∀ i, 1 ≤ t i) :
    ∃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
      (∏ i ∈ S, t i) ^ m ≤ (∏ i : Fin m, t i) ^ r := by
  set C := (Finset.univ : Finset (Fin m)).powersetCard r
  have hC_ne : C.Nonempty := by
    rw [Finset.powersetCard_nonempty]
    simp [hrm.le]
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image C (fun A => ∏ i ∈ A, t i) hC_ne
  have hS_card : S.card = r := (Finset.mem_powersetCard.mp hS_mem).2
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  -- Minimality of S forces t i ≤ t j for all i ∈ S and j ∉ S
  have hsep : ∀ i ∈ S, ∀ j ∉ S, t i ≤ t j := by
    intro i hi j hj
    set S' := insert j (S.erase i)
    have hj_not_er : j ∉ S.erase i := fun h => hj (Finset.mem_of_mem_erase h)
    have hS'_mem : S' ∈ C := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_insert_of_notMem hj_not_er, Finset.card_erase_of_mem hi, hS_card]
      omega
    have hmin_le := hS_min S' hS'_mem
    have hPS : (∏ k ∈ S, t k) = t i * (∏ k ∈ S.erase i, t k) :=
      (Finset.mul_prod_erase S t hi).symm
    have hPS' : (∏ k ∈ S', t k) = t j * (∏ k ∈ S.erase i, t k) :=
      Finset.prod_insert hj_not_er
    rw [hPS, hPS'] at hmin_le
    have hprod_pos : 0 < ∏ k ∈ S.erase i, t k :=
      Finset.prod_pos fun k _ => ht_pos k
    exact Nat.le_of_mul_le_mul_right hmin_le hprod_pos
  obtain ⟨imax, himax_mem, himax_max⟩ := Finset.exists_max_image S t hS_ne
  set M := t imax
  have hPS_le : (∏ i ∈ S, t i) ≤ M ^ r := by
    calc
      (∏ i ∈ S, t i) ≤ ∏ _i ∈ S, M :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i hi => himax_max i hi
      _ = M ^ S.card := Finset.prod_const M
      _ = M ^ r := by rw [hS_card]
  have hSc_card : (Sᶜ : Finset (Fin m)).card = m - r := by
    rw [Finset.card_compl, Fintype.card_fin, hS_card]
  have hPSc_ge : M ^ (m - r) ≤ ∏ j ∈ Sᶜ, t j := by
    calc
      M ^ (m - r) = M ^ (Sᶜ : Finset (Fin m)).card := by rw [hSc_card]
      _ = ∏ _j ∈ Sᶜ, M := (Finset.prod_const M).symm
      _ ≤ ∏ j ∈ Sᶜ, t j := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun j hj => by
          rw [Finset.mem_compl] at hj
          exact hsep imax himax_mem j hj
  have hsplit_prod : (∏ i ∈ S, t i) * (∏ j ∈ Sᶜ, t j) = ∏ i : Fin m, t i :=
    Finset.prod_mul_prod_compl S t
  refine ⟨S, hS_mem, ?_⟩
  have h1 : (∏ i ∈ S, t i) ^ (m - r) ≤ M ^ (r * (m - r)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hPS_le (m - r)
  have h2 : M ^ (r * (m - r)) ≤ (∏ j ∈ Sᶜ, t j) ^ r := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hPSc_ge r
  have h3 : (∏ i ∈ S, t i) ^ (m - r) ≤ (∏ j ∈ Sᶜ, t j) ^ r := h1.trans h2
  calc
    (∏ i ∈ S, t i) ^ m = (∏ i ∈ S, t i) ^ r * (∏ i ∈ S, t i) ^ (m - r) := by
        rw [← pow_add, Nat.add_sub_of_le hrm.le]
    _ ≤ (∏ i ∈ S, t i) ^ r * (∏ j ∈ Sᶜ, t j) ^ r :=
        Nat.mul_le_mul_left _ h3
    _ = ((∏ i ∈ S, t i) * (∏ j ∈ Sᶜ, t j)) ^ r := (mul_pow _ _ r).symm
    _ = (∏ i : Fin m, t i) ^ r := by rw [hsplit_prod]

/-- **Landreau's Fundamental Truncated Convolution Majorant (`Landreau 1989`)**:
For `1 ≤ r < m` and every `h ≥ 1`,
`τ_{m/(m-r)}(h) ≤ C(m, r) ∑_{d ∣ h, d^m ≤ h^r} τ_{r/(m-r)}(d)`. -/
theorem landreau_truncated_divisor_ineq {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m)
    {h : ℕ} (hh : 1 ≤ h) :
    tauAlpha ((m : ℝ) / ((m - r : ℕ) : ℝ)) h ≤
      (Nat.choose m r : ℝ) *
        ∑ d ∈ h.divisors.filter (fun d => d ^ m ≤ h ^ r),
          tauAlpha ((r : ℝ) / ((m - r : ℕ) : ℝ)) d := by
  set k : ℕ := m - r
  have hk_pos : 1 ≤ k := by omega
  set alpha : ℝ := 1 / (k : ℝ)
  have halpha_nonneg : 0 ≤ alpha := by unfold alpha; positivity
  have hm_alpha : (m : ℝ) * alpha = (m : ℝ) / ((m - r : ℕ) : ℝ) := by
    unfold alpha k; ring
  have hr_alpha : (r : ℝ) * alpha = (r : ℝ) / ((m - r : ℕ) : ℝ) := by
    unfold alpha k; ring
  have hk_alpha : (k : ℝ) * alpha = 1 := by
    unfold alpha
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    field_simp [hk_ne]
  rw [← hm_alpha, ← sum_factorTuples_tauAlpha m (by omega) alpha h hh]
  set C := (Finset.univ : Finset (Fin m)).powersetCard r
  set D_trunc := h.divisors.filter (fun d => d ^ m ≤ h ^ r)
  -- Every t ∈ factorTuples m h belongs to at least one S ∈ C with (∏_{i ∈ S} t i) ∈ D_trunc
  have hover :
      (∑ t ∈ factorTuples m h, (∏ i : Fin m, tauAlpha alpha (t i))) ≤
        ∑ S ∈ C, ∑ t ∈ (factorTuples m h).filter (fun t => (∏ i ∈ S, t i) ^ m ≤ h ^ r),
          (∏ i : Fin m, tauAlpha alpha (t i)) := by
    have hpoint : ∀ t ∈ factorTuples m h,
        (∏ i : Fin m, tauAlpha alpha (t i)) ≤
          ∑ S ∈ C, (if (∏ i ∈ S, t i) ^ m ≤ h ^ r
            then (∏ i : Fin m, tauAlpha alpha (t i)) else 0) := by
      intro t ht
      have ht_pos : ∀ i : Fin m, 1 ≤ t i := by
        intro i
        simp only [factorTuples, Finset.mem_filter, Fintype.mem_piFinset] at ht
        exact Nat.pos_of_mem_divisors (ht.1 i)
      obtain ⟨S0, hS0_mem, hS0_bd⟩ := exists_r_smallest_factors_bound hr1 hrm t ht_pos
      have ht_prod : (∏ i : Fin m, t i) = h := (Finset.mem_filter.mp ht).2
      rw [ht_prod] at hS0_bd
      have hterm_nonneg : 0 ≤ ∏ i : Fin m, tauAlpha alpha (t i) :=
        Finset.prod_nonneg fun i _ => tauAlpha_nonneg halpha_nonneg (t i)
      calc
        (∏ i : Fin m, tauAlpha alpha (t i))
            = (if (∏ i ∈ S0, t i) ^ m ≤ h ^ r
                then (∏ i : Fin m, tauAlpha alpha (t i)) else 0) := by
                simp only [hS0_bd, ↓reduceIte]
        _ ≤ ∑ S ∈ C, (if (∏ i ∈ S, t i) ^ m ≤ h ^ r
              then (∏ i : Fin m, tauAlpha alpha (t i)) else 0) :=
            Finset.single_le_sum
              (f := fun S =>
                if (∏ i ∈ S, t i) ^ m ≤ h ^ r
                then (∏ i : Fin m, tauAlpha alpha (t i)) else 0)
              (fun S _ => by split_ifs <;> [exact hterm_nonneg; exact le_rfl])
              hS0_mem
    calc
      (∑ t ∈ factorTuples m h, (∏ i : Fin m, tauAlpha alpha (t i)))
          ≤ ∑ t ∈ factorTuples m h,
              ∑ S ∈ C, (if (∏ i ∈ S, t i) ^ m ≤ h ^ r
                then (∏ i : Fin m, tauAlpha alpha (t i)) else 0) := Finset.sum_le_sum hpoint
      _ = ∑ S ∈ C, ∑ t ∈ (factorTuples m h).filter (fun u => (∏ i ∈ S, u i) ^ m ≤ h ^ r),
            (∏ i : Fin m, tauAlpha alpha (t i)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.sum_filter]
  -- Evaluate the inner sum for each fixed S ∈ C
  have hS_eval : ∀ S ∈ C,
      (∑ t ∈ (factorTuples m h).filter (fun u => (∏ i ∈ S, u i) ^ m ≤ h ^ r),
        (∏ i : Fin m, tauAlpha alpha (t i))) =
      ∑ d ∈ D_trunc, tauAlpha ((r : ℝ) / ((m - r : ℕ) : ℝ)) d := by
    intro S hS
    have hS_card : S.card = r := (Finset.mem_powersetCard.mp hS).2
    have hSc_card : (Sᶜ : Finset (Fin m)).card = k := by
      rw [Finset.card_compl, Fintype.card_fin, hS_card]
    let eS : S ≃ Fin r := S.equivFinOfCardEq hS_card
    let eSc : (Sᶜ : Finset (Fin m)) ≃ Fin k := (Sᶜ : Finset (Fin m)).equivFinOfCardEq hSc_card
    -- Bijection between filtered factorTuples m h and D_trunc.sigma (fun d => factorTuples r d ×ˢ factorTuples k (h / d))
    have hbij_S :
        (∑ t ∈ (factorTuples m h).filter (fun u => (∏ i ∈ S, u i) ^ m ≤ h ^ r),
          (∏ i : Fin m, tauAlpha alpha (t i))) =
        ∑ dp ∈ D_trunc.sigma (fun d => factorTuples r d ×ˢ factorTuples k (h / d)),
          (∏ i : Fin r, tauAlpha alpha (dp.2.1 i)) *
          (∏ j : Fin k, tauAlpha alpha (dp.2.2 j)) := by
      refine Finset.sum_bij
        (fun t _ =>
          ⟨∏ i ∈ S, t i,
            (fun i => t (eS.symm i), fun j => t (eSc.symm j))⟩)
        ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, factorTuples, Fintype.mem_piFinset] at ht
        rcases ht with ⟨⟨ht_div, ht_prod⟩, ht_bd⟩
        set d := ∏ i ∈ S, t i
        set e := ∏ j ∈ Sᶜ, t j
        have hde : d * e = h := by rw [← ht_prod]; exact Finset.prod_mul_prod_compl S t
        have hd_mem : d ∈ D_trunc := by
          simp only [D_trunc, Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨⟨e, hde.symm⟩, by omega⟩, ht_bd⟩
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_of_mem_filter d hd_mem)
        have he_eq : e = h / d := by
          have : d * e = d * (h / d) := by rw [hde, Nat.mul_div_cancel' ⟨e, hde.symm⟩]
          exact mul_left_cancel₀ hd_pos.ne' this
        have hp1 : (∏ i : Fin r, t (eS.symm i)) = d := by
          have hcomp := eS.symm.prod_comp (fun x : S => t ↑x)
          rw [hcomp]
          exact Finset.prod_coe_sort S t
        have hp2 : (∏ j : Fin k, t (eSc.symm j)) = h / d := by
          rw [← he_eq]
          have hcomp := eSc.symm.prod_comp (fun x : (Sᶜ : Finset (Fin m)) => t ↑x)
          rw [hcomp]
          exact Finset.prod_coe_sort (Sᶜ : Finset (Fin m)) t
        simp only [Finset.mem_sigma, Finset.mem_product, factorTuples, Finset.mem_filter,
          Fintype.mem_piFinset]
        refine ⟨hd_mem, ⟨fun i => ?_, hp1⟩, ⟨fun j => ?_, hp2⟩⟩
        · rw [Nat.mem_divisors]
          exact ⟨hp1 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i), hd_pos.ne'⟩
        · rw [Nat.mem_divisors]
          have he_pos : 0 < h / d := Nat.div_pos (Nat.le_of_dvd hh ⟨e, hde.symm⟩) hd_pos
          exact ⟨hp2 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j), he_pos.ne'⟩
      · intro t1 _ t2 _ hEq
        simp only [Sigma.mk.inj_iff] at hEq
        rcases hEq with ⟨_, hpair⟩
        have hp_eq : (fun i => t1 (eS.symm i), fun j => t1 (eSc.symm j)) =
            (fun i => t2 (eS.symm i), fun j => t2 (eSc.symm j)) := eq_of_heq hpair
        simp only [Prod.mk.injEq] at hp_eq
        ext idx
        by_cases hidx : idx ∈ S
        · have := congrFun hp_eq.1 (eS ⟨idx, hidx⟩)
          simpa using this
        · have hidx_c : idx ∈ Sᶜ := Finset.mem_compl.mpr hidx
          have := congrFun hp_eq.2 (eSc ⟨idx, hidx_c⟩)
          simpa using this
      · intro ⟨d, ⟨u, v⟩⟩ hduv
        simp only [Finset.mem_sigma, Finset.mem_product, factorTuples, Finset.mem_filter,
          Fintype.mem_piFinset] at hduv
        rcases hduv with ⟨hd_trunc, ⟨hu_div, hu_prod⟩, ⟨hv_div, hv_prod⟩⟩
        simp only [D_trunc, Finset.mem_filter, Nat.mem_divisors] at hd_trunc
        rcases hd_trunc with ⟨⟨hd_dvd, _⟩, hd_bd⟩
        let t : Fin m → ℕ := fun idx =>
          if hidx : idx ∈ S then u (eS ⟨idx, hidx⟩)
          else v (eSc ⟨idx, Finset.mem_compl.mpr hidx⟩)
        have ht_S : (∏ i ∈ S, t i) = d := by
          rw [← Finset.prod_coe_sort S t]
          have hrw : (fun x : S => t ↑x) = fun x : S => u (eS x) := by
            ext ⟨idx, hidx⟩; simp [t, hidx]
          rw [hrw, eS.prod_comp, hu_prod]
        have ht_Sc : (∏ j ∈ Sᶜ, t j) = h / d := by
          rw [← Finset.prod_coe_sort (Sᶜ : Finset (Fin m)) t]
          have hrw : (fun x : (Sᶜ : Finset (Fin m)) => t ↑x) =
              fun x : (Sᶜ : Finset (Fin m)) => v (eSc x) := by
            ext ⟨idx, hidx⟩
            have hnot : (idx : Fin m) ∉ S := Finset.mem_compl.mp hidx
            simp [t, hnot]
          rw [hrw, eSc.prod_comp, hv_prod]
        have ht_all : (∏ idx : Fin m, t idx) = h := by
          rw [← Finset.prod_mul_prod_compl S t, ht_S, ht_Sc]
          exact Nat.mul_div_cancel' hd_dvd
        refine ⟨t, ?_, ?_⟩
        · simp only [Finset.mem_filter, factorTuples, Fintype.mem_piFinset]
          refine ⟨⟨fun idx => ?_, ht_all⟩, by rw [ht_S]; exact hd_bd⟩
          by_cases hidx : idx ∈ S
          · simp only [t, hidx, ↓reduceDIte]
            exact Nat.mem_divisors.mpr
              ⟨dvd_trans (Nat.dvd_of_mem_divisors (hu_div _)) hd_dvd, by omega⟩
          · simp only [t, hidx, ↓reduceDIte]
            exact Nat.mem_divisors.mpr
              ⟨dvd_trans (Nat.dvd_of_mem_divisors (hv_div _)) (Nat.div_dvd_of_dvd hd_dvd),
                by omega⟩
        · refine Sigma.ext ht_S (heq_of_eq ?_)
          ext i
          · simp [t]
          · have hnot : (eSc.symm i : Fin m) ∉ S := Finset.mem_compl.mp (eSc.symm i).2
            simp [t, hnot]
      · intro t _
        dsimp only
        rw [← Finset.prod_mul_prod_compl S (fun i => tauAlpha alpha (t i))]
        congr 1
        · rw [← Finset.prod_coe_sort S (fun i => tauAlpha alpha (t i))]
          exact (eS.symm.prod_comp (fun x : S => tauAlpha alpha (t ↑x))).symm
        · rw [← Finset.prod_coe_sort (Sᶜ : Finset (Fin m)) (fun i => tauAlpha alpha (t i))]
          exact (eSc.symm.prod_comp
            (fun x : (Sᶜ : Finset (Fin m)) => tauAlpha alpha (t ↑x))).symm
    rw [hbij_S, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [D_trunc, Finset.mem_filter, Nat.mem_divisors] at hd
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 hh
    have hhd_pos : 1 ≤ h / d := Nat.div_pos (Nat.le_of_dvd hh hd.1.1) hd_pos
    rw [Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum,
      sum_factorTuples_tauAlpha r hr1 alpha d hd_pos,
      sum_factorTuples_tauAlpha k hk_pos alpha (h / d) hhd_pos,
      hr_alpha, hk_alpha, tauAlpha_one_left hhd_pos, mul_one]
  calc
    (∑ t ∈ factorTuples m h, (∏ i : Fin m, tauAlpha alpha (t i)))
        ≤ ∑ S ∈ C, ∑ t ∈ (factorTuples m h).filter (fun u => (∏ i ∈ S, u i) ^ m ≤ h ^ r),
            (∏ i : Fin m, tauAlpha alpha (t i)) := hover
    _ = ∑ _S ∈ C, ∑ d ∈ D_trunc, tauAlpha ((r : ℝ) / ((m - r : ℕ) : ℝ)) d :=
        Finset.sum_congr rfl hS_eval
    _ = (Nat.choose m r : ℝ) * ∑ d ∈ D_trunc, tauAlpha ((r : ℝ) / ((m - r : ℕ) : ℝ)) d := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

/-- Self-contained weighted AM–GM (`u^θ v^{1-θ} ≤ θ u + (1 - θ) v`) proved directly from
`1 + x ≤ exp x` (`Real.add_one_le_exp`). -/
private lemma weighted_geom_le_arith {u v theta : ℝ}
    (hu : 0 < u) (hv : 0 < v) (ht0 : 0 < theta) (ht1 : theta < 1) :
    u ^ theta * v ^ (1 - theta) ≤ theta * u + (1 - theta) * v := by
  set S : ℝ := theta * u + (1 - theta) * v
  have hS : 0 < S := by
    have : 0 < theta * u := mul_pos ht0 hu
    have : 0 < (1 - theta) * v := mul_pos (by linarith) hv
    linarith
  have hlog_le : ∀ z : ℝ, 0 < z → Real.log z ≤ z - 1 := by
    intro z hz
    have hexp := Real.add_one_le_exp (Real.log z)
    rw [Real.exp_log hz] at hexp
    linarith
  have h1 : theta * Real.log (u / S) ≤ theta * (u / S - 1) :=
    mul_le_mul_of_nonneg_left (hlog_le (u / S) (div_pos hu hS)) ht0.le
  have h2 : (1 - theta) * Real.log (v / S) ≤ (1 - theta) * (v / S - 1) :=
    mul_le_mul_of_nonneg_left (hlog_le (v / S) (div_pos hv hS)) (by linarith)
  have hsum_nonpos : theta * Real.log (u / S) + (1 - theta) * Real.log (v / S) ≤ 0 := by
    have hrhs : theta * (u / S - 1) + (1 - theta) * (v / S - 1) = 0 := by
      have hSne : S ≠ 0 := hS.ne'
      unfold S at hSne ⊢
      field_simp [hSne]
      ring
    linarith
  have hexp_le := Real.exp_le_exp.mpr hsum_nonpos
  rw [Real.exp_zero, Real.exp_add] at hexp_le
  have huS : Real.exp (theta * Real.log (u / S)) = (u / S) ^ theta := by
    rw [Real.rpow_def_of_pos (div_pos hu hS), mul_comm]
  have hvS : Real.exp ((1 - theta) * Real.log (v / S)) = (v / S) ^ (1 - theta) := by
    rw [Real.rpow_def_of_pos (div_pos hv hS), mul_comm]
  rw [huS, hvS, Real.div_rpow hu.le hS.le, Real.div_rpow hv.le hS.le] at hexp_le
  have hS_pow : S ^ theta * S ^ (1 - theta) = S := by
    rw [← Real.rpow_add hS, add_sub_cancel, Real.rpow_one]
  have hdiv : u ^ theta * v ^ (1 - theta) / S ≤ 1 := by
    calc
      u ^ theta * v ^ (1 - theta) / S
          = u ^ theta * v ^ (1 - theta) / (S ^ theta * S ^ (1 - theta)) := by rw [hS_pow]
      _ = (u ^ theta / S ^ theta) * (v ^ (1 - theta) / S ^ (1 - theta)) := by ring
      _ ≤ 1 := hexp_le
  exact (div_le_one hS).mp hdiv

/-- Finite-sum weighted Hölder power inequality: for `γ > 1`, `x_i ≥ 0`, and `w_i > 0`,
`(∑ x_i)^γ ≤ (∑ x_i^γ w_i^{-(γ - 1)}) * (∑ w_i)^{γ - 1}`. -/
theorem finset_holder_rpow {ι : Type*} (I : Finset ι) (x w : ι → ℝ) {gamma : ℝ}
    (hgamma : 1 < gamma)
    (hx : ∀ i ∈ I, 0 ≤ x i)
    (hw : ∀ i ∈ I, 0 < w i) :
    (∑ i ∈ I, x i) ^ gamma ≤
      (∑ i ∈ I, (x i) ^ gamma * (w i) ^ (-(gamma - 1))) *
      (∑ i ∈ I, w i) ^ (gamma - 1) := by
  set A : ℝ := ∑ i ∈ I, (x i) ^ gamma * (w i) ^ (-(gamma - 1))
  set B : ℝ := ∑ i ∈ I, w i
  set X : ℝ := ∑ i ∈ I, x i
  by_cases hX0 : X = 0
  · rw [hX0, Real.zero_rpow (by linarith)]
    refine mul_nonneg ?_ ?_
    · exact Finset.sum_nonneg fun i hi =>
        mul_nonneg (Real.rpow_nonneg (hx i hi) _) (Real.rpow_nonneg (hw i hi).le _)
    · exact Real.rpow_nonneg (Finset.sum_nonneg fun i hi => (hw i hi).le) _
  · have hX_nonneg : 0 ≤ X := Finset.sum_nonneg hx
    have hX_pos : 0 < X := lt_of_le_of_ne hX_nonneg (Ne.symm hX0)
    obtain ⟨i0, hi0_mem, hxi0_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hX0
    have hxi0_pos : 0 < x i0 := lt_of_le_of_ne (hx i0 hi0_mem) (Ne.symm hxi0_ne)
    have hA_pos : 0 < A := by
      have hi0_term : 0 < (x i0) ^ gamma * (w i0) ^ (-(gamma - 1)) :=
        mul_pos (Real.rpow_pos_of_pos hxi0_pos _) (Real.rpow_pos_of_pos (hw i0 hi0_mem) _)
      calc
        0 < (x i0) ^ gamma * (w i0) ^ (-(gamma - 1)) := hi0_term
        _ ≤ A := Finset.single_le_sum
            (fun i hi => mul_nonneg (Real.rpow_nonneg (hx i hi) _)
              (Real.rpow_nonneg (hw i hi).le _)) hi0_mem
    have hB_pos : 0 < B := by
      calc
        0 < w i0 := hw i0 hi0_mem
        _ ≤ B := Finset.single_le_sum (fun i hi => (hw i hi).le) hi0_mem
    set theta : ℝ := 1 / gamma
    have ht0 : 0 < theta := div_pos one_pos (by linarith)
    have ht1 : theta < 1 := (div_lt_one (by linarith)).mpr hgamma
    have hpoint : ∀ i ∈ I,
        x i / (A ^ theta * B ^ (1 - theta)) ≤
          theta * ((x i) ^ gamma * (w i) ^ (-(gamma - 1)) / A) +
          (1 - theta) * (w i / B) := by
      intro i hi
      rcases eq_or_lt_of_le (hx i hi) with hxi0 | hxi_pos
      · rw [← hxi0, zero_div]
        refine add_nonneg (mul_nonneg ht0.le (div_nonneg ?_ hA_pos.le))
          (mul_nonneg (by linarith) (div_nonneg (hw i hi).le hB_pos.le))
        exact mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg (hw i hi).le _)
      · set u_i : ℝ := (x i) ^ gamma * (w i) ^ (-(gamma - 1)) / A
        set v_i : ℝ := w i / B
        have hu_pos : 0 < u_i :=
          div_pos (mul_pos (Real.rpow_pos_of_pos hxi_pos _)
            (Real.rpow_pos_of_pos (hw i hi) _)) hA_pos
        have hv_pos : 0 < v_i := div_pos (hw i hi) hB_pos
        have hgm := weighted_geom_le_arith hu_pos hv_pos ht0 ht1
        have hlhs_eq : u_i ^ theta * v_i ^ (1 - theta) =
            x i / (A ^ theta * B ^ (1 - theta)) := by
          unfold u_i v_i
          rw [Real.div_rpow (mul_nonneg (Real.rpow_nonneg hxi_pos.le _)
                (Real.rpow_nonneg (hw i hi).le _)) hA_pos.le,
              Real.div_rpow (hw i hi).le hB_pos.le,
              Real.mul_rpow (Real.rpow_nonneg hxi_pos.le _) (Real.rpow_nonneg (hw i hi).le _),
              ← Real.rpow_mul hxi_pos.le,
              ← Real.rpow_mul (hw i hi).le]
          have hgt : gamma * theta = 1 := by
            unfold theta; field_simp [(by linarith : gamma ≠ 0)]
          have hwt : -(gamma - 1) * theta + (1 - theta) = 0 := by
            unfold theta; field_simp [(by linarith : gamma ≠ 0)]; ring
          rw [hgt, Real.rpow_one]
          calc
            x i * (w i) ^ (-(gamma - 1) * theta) / A ^ theta * ((w i) ^ (1 - theta) / B ^ (1 - theta))
                = x i * ((w i) ^ (-(gamma - 1) * theta) * (w i) ^ (1 - theta)) /
                  (A ^ theta * B ^ (1 - theta)) := by ring
            _ = x i * (w i) ^ (-(gamma - 1) * theta + (1 - theta)) /
                  (A ^ theta * B ^ (1 - theta)) := by rw [← Real.rpow_add (hw i hi)]
            _ = x i / (A ^ theta * B ^ (1 - theta)) := by rw [hwt, Real.rpow_zero, mul_one]
        rwa [← hlhs_eq]
    have hsum_le := Finset.sum_le_sum hpoint
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_div, ← Finset.sum_div, div_self hA_pos.ne', div_self hB_pos.ne'] at hsum_le
    have h1 : X / (A ^ theta * B ^ (1 - theta)) ≤ 1 := by linarith
    have hAB_pos : 0 < A ^ theta * B ^ (1 - theta) :=
      mul_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _)
    have hX_le : X ≤ A ^ theta * B ^ (1 - theta) := (div_le_one hAB_pos).mp h1
    have hpow := Real.rpow_le_rpow hX_nonneg hX_le (by linarith : (0 : ℝ) ≤ gamma)
    rw [Real.mul_rpow (Real.rpow_nonneg hA_pos.le _) (Real.rpow_nonneg hB_pos.le _),
      ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul hB_pos.le] at hpow
    have htg : theta * gamma = 1 := by unfold theta; field_simp [(by linarith : gamma ≠ 0)]
    have h1tg : (1 - theta) * gamma = gamma - 1 := by
      unfold theta; field_simp [(by linarith : gamma ≠ 0)]
    rw [htg, Real.rpow_one, h1tg] at hpow
    exact hpow

/-- **Proposition 9.9(i) (`prop:holder-landreau`, Complete General Hölder–Landreau Truncated Divisor Majorant)**:
Let `1 ≤ r < m`, `u > 0`, `γ > 1`, and `q ≥ 2` satisfy
`Φ_a(γ, u) := τ_{m/(m-r)}(p^a)^γ (1 + u^{-1} ∑_{b=1}^a b^{-q})^{-(γ - 1)} ≥ a + 1` for all `a ≥ 1`.
Then for **every** integer `h ≥ 1`,
`τ(h) ≤ C(m, r)^γ ∑_{d ∣ h, d^m ≤ h^r} g(d)` with `g(p) = u^{-1} (r u / (m - r))^γ` for every prime `p`. -/
theorem prop_holder_landreau_truncated_divisor_majorant
    {m r q : ℕ} {u gamma : ℝ}
    (hr1 : 1 ≤ r) (hrm : r < m) (_hq : 2 ≤ q)
    (hu : 0 < u) (hgamma : 1 < gamma)
    (hPhi : ∀ a : ℕ, 1 ≤ a →
      ((a : ℝ) + 1) ≤
        tauPrimePow ((m : ℝ) / ((m - r : ℕ) : ℝ)) a ^ gamma *
          (1 + u⁻¹ * ∑ b ∈ Finset.Icc 1 a, (((b : ℝ) ^ q)⁻¹)) ^ (-(gamma - 1))) :
    (∀ p : ℕ, p.Prime →
      holderLandreauWeight m r u gamma q p =
        u⁻¹ * ((r : ℝ) * u / ((m - r : ℕ) : ℝ)) ^ gamma) ∧
    (∀ h : ℕ, 1 ≤ h →
      (h.divisors.card : ℝ) ≤
        (Nat.choose m r : ℝ) ^ gamma *
          ∑ d ∈ h.divisors.filter (fun d => d ^ m ≤ h ^ r),
            holderLandreauWeight m r u gamma q d) := by
  have hk_pos : (0 : ℝ) < ((m - r : ℕ) : ℝ) := by
    have : 1 ≤ m - r := by omega
    exact_mod_cast this
  constructor
  · intro p hp
    unfold holderLandreauWeight
    rw [hp.factorization, Finsupp.prod_single_index (by simp)]
    simp only [one_ne_zero, ↓reduceIte, tauPrimePow, Finset.range_one, Finset.prod_singleton,
      Nat.cast_zero, add_zero, Nat.factorial_one, Nat.cast_one, div_one, one_pow, mul_one]
    rw [show (r : ℝ) * u / ((m - r : ℕ) : ℝ) = ((r : ℝ) / ((m - r : ℕ) : ℝ)) * u by ring,
      Real.mul_rpow (div_nonneg (Nat.cast_nonneg r) hk_pos.le) hu.le]
    have hu_pow : u ^ gamma = u * u ^ (gamma - 1) := by
      conv_lhs => rw [show gamma = 1 + (gamma - 1) by ring]
      rw [Real.rpow_add hu, Real.rpow_one]
    rw [hu_pow]
    field_simp [hu.ne']
  · -- Auxiliary multiplicative weight v(d) = ∏_{p^b ∥ d} (u b^q)^{-1}
    let vKernel (b : ℕ) : ℝ := if b = 0 then 1 else (u * ((b : ℝ) ^ q))⁻¹
    let vFun (d : ℕ) : ℝ := d.factorization.prod (fun _ b => vKernel b)
    have hv_pos : ∀ d : ℕ, 0 < vFun d := by
      intro d
      refine Finset.prod_pos fun p _ => ?_
      dsimp only [vKernel]
      split_ifs with hb0
      · exact one_pos
      · have hb_pos : (0 : ℝ) < (d.factorization p : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0)
        positivity
    have hxg_rel : ∀ d : ℕ,
        (tauAlpha ((r : ℝ) / ((m - r : ℕ) : ℝ)) d) ^ gamma * (vFun d) ^ (-(gamma - 1)) =
          holderLandreauWeight m r u gamma q d := by
      intro d
      unfold tauAlpha vFun holderLandreauWeight Finsupp.prod
      have hpow1 : (∏ p ∈ d.factorization.support,
            tauPrimePow ((r : ℝ) / ((m - r : ℕ) : ℝ)) (d.factorization p)) ^ gamma =
          ∏ p ∈ d.factorization.support,
            (tauPrimePow ((r : ℝ) / ((m - r : ℕ) : ℝ)) (d.factorization p)) ^ gamma :=
        finset_prod_rpow_nonneg _ _ (fun p _ => tauPrimePow_nonneg (by positivity) _) _
      have hpow2 : (∏ p ∈ d.factorization.support, vKernel (d.factorization p)) ^ (-(gamma - 1)) =
          ∏ p ∈ d.factorization.support, (vKernel (d.factorization p)) ^ (-(gamma - 1)) := by
        refine finset_prod_rpow_nonneg _ _ (fun p _ => ?_) _
        dsimp only [vKernel]
        split_ifs with hb0
        · exact zero_le_one
        · have hb_pos : (0 : ℝ) < (d.factorization p : ℝ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0)
          positivity
      rw [hpow1, hpow2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp_mem => ?_
      have hb_ne : d.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp_mem
      have hb_pos : (0 : ℝ) < (d.factorization p : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb_ne)
      have hub_pos : 0 < u * ((d.factorization p : ℝ) ^ q) := by positivity
      simp only [vKernel, hb_ne, ↓reduceIte]
      rw [Real.inv_rpow hub_pos.le, Real.rpow_neg hub_pos.le, inv_inv]
    -- Multiplicative evaluations of #divisors and ∑_{d ∣ h} v(d)
    have hdiv_sum_v : ∀ h : ℕ, 1 ≤ h →
        (h.divisors.card : ℝ) = h.factorization.prod (fun _ a => (a : ℝ) + 1) ∧
        (∑ d ∈ h.divisors, vFun d) =
          h.factorization.prod (fun _ a =>
            if a = 0 then 1 else 1 + u⁻¹ * ∑ b ∈ Finset.Icc 1 a, (((b : ℝ) ^ q)⁻¹)) := by
      refine rec_prime_pow_coprime ?_ ?_ ?_
      · simp [vFun]
      · intro p a hp ha
        have ha_ne : a ≠ 0 := by omega
        constructor
        · rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range, Nat.cast_add,
            Nat.cast_one, finsupp_prod_prime_pow hp _ (fun _ => by simp)]
          -- Wait: at a = 0, (0 : ℝ) + 1 = 1!
        · rw [Nat.sum_divisors_prime_pow hp,
            finsupp_prod_prime_pow hp _ (fun _ => by simp)]
          simp only [ha_ne, ↓reduceIte]
          rw [Finset.sum_range_succ']
          have hv1 : vFun (p ^ 0) = 1 := by simp [vFun]
          rw [hv1, add_comm]
          congr 1
          have hIcc : Finset.Icc 1 a = (Finset.range a).map ⟨fun k => k + 1, Nat.succ_injective⟩ := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
              Function.Embedding.coeFn_mk]
            constructor
            · intro hx
              exact ⟨x - 1, by omega, by omega⟩
            · rintro ⟨k, hk, rfl⟩
              omega
          rw [hIcc, Finset.sum_map, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [Function.Embedding.coeFn_mk]
          unfold vFun
          rw [finsupp_prod_prime_pow hp _ (fun _ => by simp [vKernel])]
          simp only [vKernel, Nat.succ_ne_zero, ↓reduceIte, mul_inv]
      · intro p a m hp ha hm hnot ⟨ih_card_pa, ih_v_pa⟩ ⟨ih_card_m, ih_v_m⟩
        have hcop : Nat.Coprime (p ^ a) m := (hp.coprime_iff_not_dvd.mpr hnot).pow_left a
        constructor
        · have hcard : ((p ^ a * m).divisors.card : ℝ) =
              ∑ _d ∈ (p ^ a * m).divisors, (1 : ℝ) := by simp
          rw [hcard, sum_divisors_prime_pow_mul_not_dvd hp hm hnot]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range]
          have hpa_card : (((p ^ a).divisors.card : ℝ)) = (a : ℝ) + 1 := by
            rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range, Nat.cast_add,
              Nat.cast_one]
          rw [Nat.cast_add, Nat.cast_one, ← hpa_card, ih_card_pa, ih_card_m,
            ← finsupp_prod_mul_coprime (Nat.one_le_pow a p hp.pos) hm hcop _ (fun _ => by simp)]
        · rw [sum_divisors_prime_pow_mul_not_dvd hp hm hnot]
          have hmul_v : ∀ b ∈ Finset.range (a + 1), ∀ d' ∈ m.divisors,
              vFun (p ^ b * d') = vFun (p ^ b) * vFun d' := by
            intro b _ d' hd'
            rw [Nat.mem_divisors] at hd'
            have hd'_pos : 1 ≤ d' := Nat.pos_of_dvd_of_pos hd'.1 hm
            have hnot_d' : ¬ (p ∣ d') := fun hpd => hnot (dvd_trans hpd hd'.1)
            have hcop1 : Nat.Coprime (p ^ b) d' := (hp.coprime_iff_not_dvd.mpr hnot_d').pow_left b
            exact finsupp_prod_mul_coprime (Nat.one_le_pow b p hp.pos) hd'_pos hcop1 _
              (fun _ => by simp [vKernel])
          have hfact :
              (∑ b ∈ Finset.range (a + 1), ∑ d' ∈ m.divisors, vFun (p ^ b * d')) =
                (∑ b ∈ Finset.range (a + 1), vFun (p ^ b)) * (∑ d' ∈ m.divisors, vFun d') := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (hmul_v b hb)
          rw [hfact, ← Nat.sum_divisors_prime_pow hp, ih_v_pa, ih_v_m,
            ← finsupp_prod_mul_coprime (Nat.one_le_pow a p hp.pos) hm hcop _ (fun _ => by simp)]
    -- Combine Φ_a ≥ a + 1 across prime factors of h, Landreau's inequality, and Hölder
    intro h hh
    obtain ⟨hcard_prod, hv_prod⟩ := hdiv_sum_v h hh
    set D_trunc := h.divisors.filter (fun d => d ^ m ≤ h ^ r)
    have htau_le_prod :
        (h.divisors.card : ℝ) ≤
          (tauAlpha ((m : ℝ) / ((m - r : ℕ) : ℝ)) h) ^ gamma *
            (∑ d ∈ h.divisors, vFun d) ^ (-(gamma - 1)) := by
      rw [hcard_prod, hv_prod]
      unfold tauAlpha Finsupp.prod
      have h1 : (∏ p ∈ h.factorization.support,
            tauPrimePow ((m : ℝ) / ((m - r : ℕ) : ℝ)) (h.factorization p)) ^ gamma =
          ∏ p ∈ h.factorization.support,
            (tauPrimePow ((m : ℝ) / ((m - r : ℕ) : ℝ)) (h.factorization p)) ^ gamma :=
        finset_prod_rpow_nonneg _ _ (fun p _ => tauPrimePow_nonneg (by positivity) _) _
      have h2 : (∏ p ∈ h.factorization.support,
            (if h.factorization p = 0 then (1 : ℝ)
             else 1 + u⁻¹ * ∑ b ∈ Finset.Icc 1 (h.factorization p), (((b : ℝ) ^ q)⁻¹))) ^
            (-(gamma - 1)) =
          ∏ p ∈ h.factorization.support,
            (if h.factorization p = 0 then (1 : ℝ)
             else 1 + u⁻¹ * ∑ b ∈ Finset.Icc 1 (h.factorization p), (((b : ℝ) ^ q)⁻¹)) ^
              (-(gamma - 1)) := by
        refine finset_prod_rpow_nonneg _ _ (fun p _ => ?_) _
        split_ifs
        · exact zero_le_one
        · refine add_nonneg zero_le_one (mul_nonneg (inv_nonneg.mpr hu.le) ?_)
          exact Finset.sum_nonneg fun b _ => by positivity
      rw [h1, h2, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun p _ => by positivity) fun p hp_mem => ?_
      have ha_ne : h.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp_mem
      simp only [ha_ne, ↓reduceIte]
      exact hPhi (h.factorization p) (Nat.pos_of_ne_zero ha_ne)
    have hland := landreau_truncated_divisor_ineq hr1 hrm hh
    have hland_pow :
        (tauAlpha ((m : ℝ) / ((m - r : ℕ) : ℝ)) h) ^ gamma ≤
          (Nat.choose m r : ℝ) ^ gamma *
            (∑ d ∈ D_trunc, tauAlpha ((r : ℝ) / ((m - r : ℕ) : ℝ)) d) ^ gamma := by
      have hpow := Real.rpow_le_rpow
        (tauAlpha_nonneg (by positivity) h) hland (by linarith : (0 : ℝ) ≤ gamma)
      rwa [Real.mul_rpow (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun d _ => tauAlpha_nonneg (by positivity) d)] at hpow
    have hholder := finset_holder_rpow D_trunc
      (fun d => tauAlpha ((r : ℝ) / ((m - r : ℕ) : ℝ)) d) vFun hgamma
      (fun d _ => tauAlpha_nonneg (by positivity) d)
      (fun d _ => hv_pos d)
    have hv_trunc_le : (∑ d ∈ D_trunc, vFun d) ≤ ∑ d ∈ h.divisors, vFun d :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun d _ _ => (hv_pos d).le)
    have hv_sum_pos : 0 < ∑ d ∈ h.divisors, vFun d := by
      have h1_mem : 1 ∈ h.divisors := Nat.one_mem_divisors.mpr (by omega)
      calc
        0 < vFun 1 := hv_pos 1
        _ ≤ ∑ d ∈ h.divisors, vFun d :=
            Finset.single_le_sum (fun d _ => (hv_pos d).le) h1_mem
    have hv_trunc_pow :
        (∑ d ∈ D_trunc, vFun d) ^ (gamma - 1) ≤ (∑ d ∈ h.divisors, vFun d) ^ (gamma - 1) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun d _ => (hv_pos d).le) hv_trunc_le
        (by linarith : (0 : ℝ) ≤ gamma - 1)
    have hholder2 :
        (∑ d ∈ D_trunc, tauAlpha ((r : ℝ) / ((m - r : ℕ) : ℝ)) d) ^ gamma ≤
          (∑ d ∈ D_trunc, holderLandreauWeight m r u gamma q d) *
          (∑ d ∈ h.divisors, vFun d) ^ (gamma - 1) := by
      have hrew : (∑ d ∈ D_trunc,
            (tauAlpha ((r : ℝ) / ((m - r : ℕ) : ℝ)) d) ^ gamma * (vFun d) ^ (-(gamma - 1))) =
          ∑ d ∈ D_trunc, holderLandreauWeight m r u gamma q d :=
        Finset.sum_congr rfl fun d _ => hxg_rel d
      rw [hrew] at hholder
      refine hholder.trans (mul_le_mul_of_nonneg_left hv_trunc_pow ?_)
      refine Finset.sum_nonneg fun d _ => ?_
      rw [← hxg_rel d]
      exact mul_nonneg (Real.rpow_nonneg (tauAlpha_nonneg (by positivity) d) _)
        (Real.rpow_nonneg (hv_pos d).le _)
    have hcancel_v :
        (∑ d ∈ h.divisors, vFun d) ^ (gamma - 1) *
          (∑ d ∈ h.divisors, vFun d) ^ (-(gamma - 1)) = 1 := by
      rw [← Real.rpow_add hv_sum_pos, add_neg_cancel, Real.rpow_zero]
    have hv_inv_nonneg : 0 ≤ (∑ d ∈ h.divisors, vFun d) ^ (-(gamma - 1)) :=
      Real.rpow_nonneg hv_sum_pos.le _
    calc
      (h.divisors.card : ℝ)
          ≤ (tauAlpha ((m : ℝ) / ((m - r : ℕ) : ℝ)) h) ^ gamma *
              (∑ d ∈ h.divisors, vFun d) ^ (-(gamma - 1)) := htau_le_prod
      _ ≤ ((Nat.choose m r : ℝ) ^ gamma *
              (∑ d ∈ D_trunc, tauAlpha ((r : ℝ) / ((m - r : ℕ) : ℝ)) d) ^ gamma) *
            (∑ d ∈ h.divisors, vFun d) ^ (-(gamma - 1)) :=
          mul_le_mul_of_nonneg_right hland_pow hv_inv_nonneg
      _ ≤ ((Nat.choose m r : ℝ) ^ gamma *
              ((∑ d ∈ D_trunc, holderLandreauWeight m r u gamma q d) *
                (∑ d ∈ h.divisors, vFun d) ^ (gamma - 1))) *
            (∑ d ∈ h.divisors, vFun d) ^ (-(gamma - 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ hv_inv_nonneg
          exact mul_le_mul_of_nonneg_left hholder2 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (Nat.choose m r : ℝ) ^ gamma *
            (∑ d ∈ D_trunc, holderLandreauWeight m r u gamma q d) *
            ((∑ d ∈ h.divisors, vFun d) ^ (gamma - 1) *
              (∑ d ∈ h.divisors, vFun d) ^ (-(gamma - 1))) := by ring
      _ = (Nat.choose m r : ℝ) ^ gamma *
            (∑ d ∈ D_trunc, holderLandreauWeight m r u gamma q d) := by
          rw [hcancel_v, mul_one]

/-- **Proposition 9.9(i) Concrete `(65, 16, 3.075, 412, 4)` Numeric Specialization**:
`16 / 65 < 1 / 4` and `g(p) = (3.075)⁻¹ (16 · 3.075 / 49)^412 < 7 / 4` (with limit `27 / 16 = 1.6875`). -/
theorem holder_landreau_65_16_prime_bound :
    (16 : ℝ) / 65 < 1 / 4 ∧
      (27 : ℝ) / 16 < 7 / 4 ∧
      (3.075 : ℝ)⁻¹ * (16 * 3.075 / 49) ^ (412 : ℕ) < 7 / 4 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have h103 : ((246 : ℝ) / 245) ^ (103 : ℕ) < (1522 : ℝ) / 1000 := by norm_num
  have h4 : (((246 : ℝ) / 245) ^ (103 : ℕ)) ^ (4 : ℕ) < ((1522 : ℝ) / 1000) ^ (4 : ℕ) :=
    pow_lt_pow_left₀ h103 (by positivity) (by decide)
  have h412 : (3.075 : ℝ)⁻¹ * (16 * 3.075 / 49) ^ (412 : ℕ) =
      ((40 : ℝ) / 123) * (((246 : ℝ) / 245) ^ (103 : ℕ)) ^ (4 : ℕ) := by
    rw [show (16 * 3.075 / 49 : ℝ) = (246 : ℝ) / 245 by norm_num,
      show (3.075 : ℝ)⁻¹ = (40 : ℝ) / 123 by norm_num, ← pow_mul]
  have hcap : ((40 : ℝ) / 123) * ((1522 : ℝ) / 1000) ^ (4 : ℕ) < 7 / 4 := by norm_num
  rw [h412]
  linarith [mul_lt_mul_of_pos_left h4 (by norm_num : (0 : ℝ) < 40 / 123)]

/-! ## Part 5: Proposition 10.30(ii) (`prop:prog-K3-P3`) — Divisor-Factorization Dichotomy -/

private lemma split_smooth_and_large_factors (M0 : ℕ) :
    ∀ d : ℕ, 1 ≤ d →
      ∃ d_minus d_plus : ℕ,
        d = d_minus * d_plus ∧
        1 ≤ d_minus ∧ 1 ≤ d_plus ∧
        (∀ p : ℕ, p.Prime → p ∣ d_minus → p < M0) ∧
        (∀ p : ℕ, p.Prime → p ∣ d_plus → M0 ≤ p) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd1
    by_cases heq1 : d = 1
    · subst heq1
      refine ⟨1, 1, by norm_num, le_rfl, le_rfl, ?_, ?_⟩
      · intro p hp hp1; exact absurd hp1 hp.not_dvd_one
      · intro p hp hp1; exact absurd hp1 hp.not_dvd_one
    · set q := d.minFac
      have hq : q.Prime := Nat.minFac_prime heq1
      have hqd : q ∣ d := Nat.minFac_dvd d
      rcases hqd with ⟨d', hd'⟩
      have hd'_pos : 1 ≤ d' := by
        rcases Nat.eq_zero_or_pos d' with rfl | h
        · simp [hd'] at hd1
        · exact h
      have hd'_lt : d' < d := by
        rw [hd']
        have := hq.two_le
        nlinarith
      obtain ⟨dm, dp, hfac, hdm1, hdp1, hdm_p, hdp_p⟩ := ih d' hd'_lt hd'_pos
      by_cases hq_lt : q < M0
      · refine ⟨q * dm, dp, by rw [hd', hfac, mul_assoc], Nat.mul_pos hq.pos hdm1, hdp1, ?_, hdp_p⟩
        intro p hp hpd
        rcases hp.dvd_mul.mp hpd with hpq | hpdm
        · have : p = q := (hq.eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one
          omega
        · exact hdm_p p hp hpdm
      · refine ⟨dm, q * dp, by rw [hd', hfac]; ring, hdm1, Nat.mul_pos hq.pos hdp1, hdm_p, ?_⟩
        intro p hp hpd
        rcases hp.dvd_mul.mp hpd with hpq | hpdp
        · have : p = q := (hq.eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one
          omega
        · exact hdp_p p hp hpdp

private lemma exists_divisor_in_M0_sq {M0 : ℕ} (hM0 : 2 ≤ M0) :
    ∀ k : ℕ, 1 ≤ k → M0 ≤ k → (∀ p : ℕ, p.Prime → p ∣ k → p < M0) →
      ∃ m : ℕ, m ∣ k ∧ M0 ≤ m ∧ m < M0 ^ 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1 hk_ge hsmooth
    set p := k.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpk : p ∣ k := Nat.minFac_dvd k
    have hp_lt : p < M0 := hsmooth p hp hpk
    rcases hpk with ⟨k', hk'⟩
    have hk'_pos : 1 ≤ k' := by
      rcases Nat.eq_zero_or_pos k' with rfl | h
      · simp [hk'] at hk1
      · exact h
    by_cases hk'_lt : k' < M0
    · refine ⟨k, dvd_rfl, hk_ge, ?_⟩
      rw [hk']
      calc
        p * k' < M0 * M0 := Nat.mul_lt_mul'' hp_lt hk'_lt
        _ = M0 ^ 2 := (sq M0).symm
    · have hk'_ge : M0 ≤ k' := by omega
      have hk'_lt_k : k' < k := by
        rw [hk']
        have := hp.two_le
        nlinarith
      obtain ⟨m, hmk', hm_lo, hm_hi⟩ := ih k' hk'_lt_k hk'_pos hk'_ge
        (fun q hq hqk' => hsmooth q hq (hk' ▸ dvd_mul_of_dvd_right hqk' p))
      exact ⟨m, hk' ▸ dvd_mul_of_dvd_right hmk' p, hm_lo, hm_hi⟩

/-- **Proposition 10.30(ii) (`prop:prog-K3-P3`, Exact Divisor-Factorization Dichotomy)**:
For any integers `1 ≤ M_0`, `1 ≤ D_0 < D` with `M_0^4 ≤ D` and any `d ∈ (D_0, D]` with `M_0 ≤ d`
(in particular whenever `M_0 ≤ D_0`), **either** `∃ m ∣ d, M_0 ≤ m ∧ m^2 ≤ D`, **or**
`∃ d_- p : ℕ, d = d_- * p ∧ 1 ≤ d_- ∧ d_- < M_0 ∧ p.Prime ∧ D < p^2 ∧ D_0 < d_- * p`. -/
theorem divisor_factorization_dichotomy {M0 D0 D d : ℕ}
    (hM0 : 1 ≤ M0) (_hD0 : 1 ≤ D0) (_hD0_lt : D0 < D)
    (hM0_pow : M0 ^ 4 ≤ D)
    (hd_lo : D0 < d) (hd_hi : d ≤ D) (hM0_le_d : M0 ≤ d) :
    (∃ m : ℕ, m ∣ d ∧ M0 ≤ m ∧ m ^ 2 ≤ D) ∨
    (∃ d_minus p : ℕ,
      d = d_minus * p ∧ 1 ≤ d_minus ∧ d_minus < M0 ∧
      p.Prime ∧ D < p ^ 2 ∧ D0 < d_minus * p) := by
  by_cases hM0_eq1 : M0 = 1
  · left
    subst hM0_eq1
    exact ⟨1, one_dvd d, le_rfl, by simpa using hM0_pow⟩
  · have hM0_ge2 : 2 ≤ M0 := by omega
    by_cases hmid : ∃ m : ℕ, m ∣ d ∧ M0 ≤ m ∧ m ^ 2 ≤ D
    · exact Or.inl hmid
    · right
      obtain ⟨dm, dp, hfac, hdm1, hdp1, hdm_p, hdp_p⟩ :=
        split_smooth_and_large_factors M0 d (by omega)
      -- dm must be < M0, otherwise exists_divisor_in_M0_sq produces m ∈ [M0, M0^2) ⊂ [M0, √D]
      have hdm_lt : dm < M0 := by
        by_contra hdm_ge
        obtain ⟨m, hmdm, hm_lo, hm_hi⟩ :=
          exists_divisor_in_M0_sq hM0_ge2 dm hdm1 (by omega) hdm_p
        have hm2_le : m ^ 2 ≤ D := by
          have : m ^ 2 < (M0 ^ 2) ^ 2 := Nat.pow_lt_pow_left hm_hi (by decide)
          have hpow4 : (M0 ^ 2) ^ 2 = M0 ^ 4 := by ring
          omega
        exact hmid ⟨m, hfac ▸ dvd_mul_of_dvd_left hmdm dp, hm_lo, hm2_le⟩
      -- Every prime dividing dp has D < p^2
      have hdp_large : ∀ p : ℕ, p.Prime → p ∣ dp → D < p ^ 2 := by
        intro p hp hpdp
        have hp_ge : M0 ≤ p := hdp_p p hp hpdp
        by_contra hle
        exact hmid ⟨p, hfac ▸ dvd_mul_of_dvd_right hpdp dm, hp_ge, by omega⟩
      have hdp_ne1 : dp ≠ 1 := by
        rintro rfl
        rw [mul_one] at hfac
        omega
      set p := dp.minFac
      have hp : p.Prime := Nat.minFac_prime hdp_ne1
      have hp_dvd : p ∣ dp := Nat.minFac_dvd dp
      have hp2_gt : D < p ^ 2 := hdp_large p hp hp_dvd
      rcases hp_dvd with ⟨r, hr⟩
      -- r must equal 1, otherwise r.minFac = q also satisfies D < q^2, giving D^2 < (p*q)^2 ≤ d^2 ≤ D^2
      have hr_eq1 : r = 1 := by
        by_contra hr_ne1
        have hr_ne0 : r ≠ 0 := by
          rintro rfl; simp [hr] at hdp1
        set q := r.minFac
        have hq : q.Prime := Nat.minFac_prime hr_ne1
        have hqr : q ∣ r := Nat.minFac_dvd r
        have hq2_gt : D < q ^ 2 := hdp_large q hq (hr ▸ dvd_mul_of_dvd_right hqr p)
        have hpq_le_dp : p * q ≤ dp := by
          rw [hr]
          exact Nat.mul_le_mul_left p (Nat.le_of_dvd (by omega) hqr)
        have hpq_le_D : p * q ≤ D := by
          calc
            p * q ≤ dp := hpq_le_dp
            _ ≤ dm * dp := Nat.le_mul_of_pos_left dp hdm1
            _ = d := hfac.symm
            _ ≤ D := hd_hi
        have hsq1 : (p * q) ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left hpq_le_D 2
        have hsq2 : D ^ 2 < p ^ 2 * q ^ 2 := by
          calc
            D ^ 2 = D * D := sq D
            _ < p ^ 2 * q ^ 2 := Nat.mul_lt_mul'' hp2_gt hq2_gt
        have : (p * q) ^ 2 = p ^ 2 * q ^ 2 := by ring
        omega
      rw [hr_eq1, mul_one] at hr
      have hfac_p : d = dm * p := by rw [hfac, hr]
      exact ⟨dm, p, hfac_p, hdm1, hdm_lt, hp, hp2_gt, hfac_p ▸ hd_lo⟩

/-- Companion trichotomy without assuming `M_0 ≤ d` (covering `D_0 < d < M_0` explicitly). -/
theorem divisor_factorization_trichotomy_all {M0 D0 D d : ℕ}
    (hM0 : 1 ≤ M0) (hD0 : 1 ≤ D0) (hD0_lt : D0 < D)
    (hM0_pow : M0 ^ 4 ≤ D)
    (hd_lo : D0 < d) (hd_hi : d ≤ D) :
    d < M0 ∨
    (∃ m : ℕ, m ∣ d ∧ M0 ≤ m ∧ m ^ 2 ≤ D) ∨
    (∃ d_minus p : ℕ,
      d = d_minus * p ∧ 1 ≤ d_minus ∧ d_minus < M0 ∧
      p.Prime ∧ D < p ^ 2 ∧ D0 < d_minus * p) := by
  by_cases hlt : d < M0
  · exact Or.inl hlt
  · exact Or.inr (divisor_factorization_dichotomy hM0 hD0 hD0_lt hM0_pow hd_lo hd_hi (by omega))

/-! ## Part 6: Propositions 10.10(iii), 10.12, & 10.13(i) — Blow-Up, Amplifier, & Filtration -/

/-- Hyperbolic blow-up profile `B(u) = ((1 - 2 u) cosh u + 2 sinh u) / 2` of Proposition 10.10(iii)
under `w = tanh u`. -/
noncomputable def blowupProfileU (u : ℝ) : ℝ :=
  ((1 - 2 * u) * Real.cosh u + 2 * Real.sinh u) / 2

/-- Rational/logarithmic blow-up profile `C(w) = (1 + 2 w - log((1 + w)/(1 - w))) / (2 √(1 - w^2))`
on `w ∈ [0, 1)` (`Proposition 10.10(iii)`). -/
noncomputable def blowupProfileW (w : ℝ) : ℝ :=
  (1 + 2 * w - Real.log ((1 + w) / (1 - w))) / (2 * Real.sqrt (1 - w ^ 2))

theorem hasDerivAt_blowupProfileU (u : ℝ) :
    HasDerivAt blowupProfileU (((1 - 2 * u) / 2) * Real.sinh u) u := by
  unfold blowupProfileU
  have h1 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) u := by
    convert ((hasDerivAt_id' u).const_mul (2 : ℝ)).const_sub (1 : ℝ) using 1
    ring
  have h2 : HasDerivAt (fun x : ℝ => (1 - 2 * x) * Real.cosh x)
      ((-2) * Real.cosh u + (1 - 2 * u) * Real.sinh u) u :=
    h1.mul (Real.hasDerivAt_cosh u)
  have h3 : HasDerivAt (fun x : ℝ => 2 * Real.sinh x) (2 * Real.cosh u) u :=
    (Real.hasDerivAt_sinh u).const_mul 2
  convert (h2.add h3).div_const 2 using 1
  ring

/-- **Proposition 10.10(iii) (`prop:Rstar-rho`, Exact `sinh(1/2)` Blow-Up Maximum in `u`)**:
`blowupProfileU (1 / 2) = Real.sinh (1 / 2)`, and for every `u ≥ 0` with `u ≠ 1 / 2`,
`blowupProfileU u < Real.sinh (1 / 2)`. -/
theorem blowupProfileU_strict_max :
    blowupProfileU (1 / 2) = Real.sinh (1 / 2) ∧
    (∀ u : ℝ, 0 ≤ u → blowupProfileU u ≤ Real.sinh (1 / 2)) ∧
    (∀ u : ℝ, 0 ≤ u → u ≠ 1 / 2 → blowupProfileU u < Real.sinh (1 / 2)) := by
  have hat_half : blowupProfileU (1 / 2) = Real.sinh (1 / 2) := by
    unfold blowupProfileU
    ring
  have hcont : Continuous blowupProfileU := by
    unfold blowupProfileU
    fun_prop
  have hstrict : ∀ u : ℝ, 0 ≤ u → u ≠ 1 / 2 → blowupProfileU u < Real.sinh (1 / 2) := by
    intro u hu hne
    rw [← hat_half]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- 0 ≤ u < 1/2: StrictMonoOn on [0, 1/2] since deriv = ((1 - 2x)/2) sinh x > 0 on (0, 1/2)
      have hmono : StrictMonoOn blowupProfileU (Set.Icc (0 : ℝ) (1 / 2)) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) hcont.continuousOn
        intro x hx
        rw [interior_Icc] at hx
        rw [(hasDerivAt_blowupProfileU x).deriv]
        have hsinh_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx.1
        have hlin_pos : 0 < (1 - 2 * x) / 2 := by linarith [hx.2]
        exact mul_pos hlin_pos hsinh_pos
      exact hmono ⟨hu, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
    · -- u > 1/2: StrictAntiOn on [1/2, u] since deriv = ((1 - 2x)/2) sinh x < 0 on (1/2, u)
      have hanti : StrictAntiOn blowupProfileU (Set.Icc (1 / 2 : ℝ) u) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc (1 / 2) u) hcont.continuousOn
        intro x hx
        rw [interior_Icc] at hx
        rw [(hasDerivAt_blowupProfileU x).deriv]
        have hsinh_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr (by linarith [hx.1])
        have hlin_neg : (1 - 2 * x) / 2 < 0 := by linarith [hx.1]
        exact mul_neg_of_neg_of_pos hlin_neg hsinh_pos
      exact hanti ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt
  refine ⟨hat_half, fun u hu => ?_, hstrict⟩
  by_cases heq : u = 1 / 2
  · rw [heq, hat_half]
  · exact (hstrict u hu heq).le

/-- **Proposition 10.10(iii) (`prop:Rstar-rho`, Exact `sinh(1/2)` Blow-Up Maximum on `w ∈ [0, 1)`)**:
Across all `w ∈ [0, 1)`, `(1 + 2 w - log((1 + w)/(1 - w))) / (2 √(1 - w^2)) ≤ sinh(1/2)`,
with equality **if and only if** `w = tanh(1/2)`. -/
theorem blowupProfileW_max_on_unit_interval :
    0 ≤ Real.tanh (1 / 2) ∧ Real.tanh (1 / 2) < 1 ∧
      blowupProfileW (Real.tanh (1 / 2)) = Real.sinh (1 / 2) ∧
      ∀ w : ℝ, 0 ≤ w → w < 1 →
        blowupProfileW w ≤ Real.sinh (1 / 2) ∧
        (blowupProfileW w = Real.sinh (1 / 2) ↔ w = Real.tanh (1 / 2)) := by
  -- Helper connecting blowupProfileW (tanh u) = blowupProfileU u for all u : ℝ
  have hbridge : ∀ u : ℝ, blowupProfileW (Real.tanh u) = blowupProfileU u := by
    intro u
    unfold blowupProfileW blowupProfileU
    have hcosh_pos : 0 < Real.cosh u := Real.cosh_pos u
    have hcosh_sq : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
    have h1_sub_tanh2 : 1 - Real.tanh u ^ 2 = 1 / (Real.cosh u ^ 2) := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow]
      field_simp [hcosh_pos.ne']
      linarith
    have hsqrt : Real.sqrt (1 - Real.tanh u ^ 2) = 1 / Real.cosh u := by
      rw [h1_sub_tanh2, Real.sqrt_div zero_le_one, Real.sqrt_one,
        Real.sqrt_sq hcosh_pos.le]
    have hratio : (1 + Real.tanh u) / (1 - Real.tanh u) = Real.exp (2 * u) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hexp_pos : 0 < Real.exp u + Real.exp (-u) := by positivity
      have hden_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
      field_simp [hexp_pos.ne', hden_pos.ne']
      have he2 : Real.exp (u * 2) = Real.exp u * Real.exp u := by
        rw [show u * 2 = u + u by ring, Real.exp_add]
      rw [he2]
      have hcancel : Real.exp u * Real.exp (-u) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [hcancel]
    rw [hsqrt, hratio, Real.log_exp, Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh_pos.ne']
    ring
  obtain ⟨hU_half, hU_le, hU_lt⟩ := blowupProfileU_strict_max
  have htanh_half_nonneg : 0 ≤ Real.tanh (1 / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (by norm_num)) (Real.cosh_pos _).le
  have htanh_half_lt1 : Real.tanh (1 / 2) < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    refine (div_lt_one (Real.cosh_pos _)).mpr ?_
    rw [Real.sinh_eq, Real.cosh_eq]
    have : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
    linarith
  refine ⟨htanh_half_nonneg, htanh_half_lt1, (hbridge (1 / 2)).trans hU_half, ?_⟩
  intro w hw0 hw1
  set u : ℝ := (1 / 2 : ℝ) * Real.log ((1 + w) / (1 - w))
  have h1w_pos : 0 < 1 - w := by linarith
  have h1pw_pos : 0 < 1 + w := by linarith
  have hrat_ge1 : 1 ≤ (1 + w) / (1 - w) := (one_le_div h1w_pos).mpr (by linarith)
  have hu_nonneg : 0 ≤ u := by
    unfold u
    exact mul_nonneg (by norm_num) (Real.log_nonneg hrat_ge1)
  have htanh_u : Real.tanh u = w := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have h2u : Real.exp (2 * u) = (1 + w) / (1 - w) := by
      unfold u
      rw [show (2 : ℝ) * ((1 / 2 : ℝ) * Real.log ((1 + w) / (1 - w))) =
        Real.log ((1 + w) / (1 - w)) by ring]
      exact Real.exp_log (div_pos h1pw_pos h1w_pos)
    have heu_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    have hne_sum : Real.exp u + Real.exp (-u) ≠ 0 := by positivity
    have he_neg : Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
    have he2 : Real.exp (2 * u) = Real.exp u * Real.exp u := by
      rw [show (2 : ℝ) * u = u + u by ring, Real.exp_add]
    rw [he2] at h2u
    field_simp [hne_sum, heu_ne, h1w_pos.ne'] at h2u ⊢
    rw [he_neg]
    field_simp [heu_ne]
    linarith
  rw [← htanh_u, hbridge u]
  refine ⟨hU_le u hu_nonneg, ?_⟩
  constructor
  · intro hEq
    by_contra hne_w
    have hne_u : u ≠ 1 / 2 := fun hu_eq => hne_w (hu_eq ▸ rfl)
    exact (hU_lt u hu_nonneg hne_u).ne hEq
  · intro hw_eq
    have hrew : Real.tanh u = Real.tanh (1 / 2) := hw_eq
    rw [← hbridge u, hrew, hbridge (1 / 2), hU_half]

/-! ### Proposition 10.12 (`prop:amp-cons`): Mod-`p` 2D Fourier `L¹`–`L^∞` Amplifier Conservation -/

/-- Mod-`p` 2D discrete Fourier transform `F̃_p(h) = ∑_{u ∈ (ZMod p)²} F̄_p(u) ψ(-(h · u))`
of a real-valued folded weight `F̄_p : ZMod p × ZMod p → ℝ`. -/
noncomputable def modPFourier2D {p : ℕ} [NeZero p] (psi : AddChar (ZMod p) ℂ)
    (Fbar : ZMod p × ZMod p → ℝ) (h : ZMod p × ZMod p) : ℂ :=
  ∑ u : ZMod p × ZMod p, (Fbar u : ℂ) * psi (-(h.1 * u.1 + h.2 * u.2))

/-- **Proposition 10.12 (`prop:amp-cons`, Exact 2D Finite Fourier Inversion & `L¹`–`L^∞` Conservation)**:
For every `p ≥ 1` (`[NeZero p]`), every primitive additive character `ψ : AddChar (ZMod p) ℂ`,
and every non-negative weight `F̄_p : (ZMod p)² → ℝ` satisfying `F̄_p(u_*) ≥ 1` at some `u_*`,
one has `p^{-2} ∑_{h ≠ (0, 0)} ‖F̃_p(h)‖ ≥ 1 - (∑_u F̄_p(u)) / p^2`. -/
theorem mod_p_amplifier_fourier_conservation {p : ℕ} [hp_nz : NeZero p]
    {psi : AddChar (ZMod p) ℂ} (hpsi : psi.IsPrimitive)
    (Fbar : ZMod p × ZMod p → ℝ)
    (hnonneg : ∀ u : ZMod p × ZMod p, 0 ≤ Fbar u)
    {u_star : ZMod p × ZMod p} (hstar : 1 ≤ Fbar u_star) :
    modPFourier2D psi Fbar (0, 0) = ((∑ u : ZMod p × ZMod p, Fbar u : ℝ) : ℂ) ∧
    1 - (∑ u : ZMod p × ZMod p, Fbar u) / ((p : ℝ) ^ 2) ≤
      (1 / ((p : ℝ) ^ 2)) *
        ∑ h ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0),
          ‖modPFourier2D psi Fbar h‖ := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp_nz.out
  have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have hzero_freq : modPFourier2D psi Fbar (0, 0) =
      ((∑ u : ZMod p × ZMod p, Fbar u : ℝ) : ℂ) := by
    unfold modPFourier2D
    simp [Complex.ofReal_sum]
  refine ⟨hzero_freq, ?_⟩
  -- 2D finite Fourier inversion at u_star
  have hinv : ((p : ℂ) ^ 2) * (Fbar u_star : ℂ) =
      ∑ h : ZMod p × ZMod p,
        modPFourier2D psi Fbar h * psi (h.1 * u_star.1 + h.2 * u_star.2) := by
    unfold modPFourier2D
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ u : ZMod p × ZMod p,
        (∑ h : ZMod p × ZMod p,
          (Fbar u : ℂ) * psi (-(h.1 * u.1 + h.2 * u.2)) *
            psi (h.1 * u_star.1 + h.2 * u_star.2)) =
        if u = u_star then ((p : ℂ) ^ 2) * (Fbar u : ℂ) else 0 := by
      intro u
      have hfactor : ∀ h : ZMod p × ZMod p,
          (Fbar u : ℂ) * psi (-(h.1 * u.1 + h.2 * u.2)) *
              psi (h.1 * u_star.1 + h.2 * u_star.2) =
            (Fbar u : ℂ) * (psi (h.1 * (u_star.1 - u.1)) * psi (h.2 * (u_star.2 - u.2))) := by
        intro h
        rw [mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 2
        ring
      simp_rw [hfactor, ← Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [AddChar.sum_mulShift (u_star.1 - u.1) hpsi,
        AddChar.sum_mulShift (u_star.2 - u.2) hpsi, ZMod.card p]
      by_cases hu : u = u_star
      · subst hu
        simp [sq, mul_comm]
      · simp only [hu, ↓reduceIte]
        rcases u with ⟨u1, u2⟩
        rcases u_star with ⟨s1, s2⟩
        by_cases h1 : s1 - u1 = 0
        · have h2 : s2 - u2 ≠ 0 := by
            intro h20
            apply hu
            ext <;> [exact (sub_eq_zero.mp h1).symm; exact (sub_eq_zero.mp h20).symm]
          simp [h1, h2]
        · simp [h1]
    simp_rw [hinner]
    simp
  -- Triangle inequality + root-of-unity norm ≤ 1
  have hpsi_norm : ∀ x : ZMod p, ‖psi x‖ = 1 := by
    intro x
    have hpow : (psi x) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
        AddChar.map_zero_eq_one]
    have hnorm_pow : ‖psi x‖ ^ p = 1 := by rw [← norm_pow, hpow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp_nz.out).mp hnorm_pow
  have hsplit_sum :
      (∑ h : ZMod p × ZMod p,
        modPFourier2D psi Fbar h * psi (h.1 * u_star.1 + h.2 * u_star.2)) =
      modPFourier2D psi Fbar (0, 0) * psi 0 +
      ∑ h ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0),
        modPFourier2D psi Fbar h * psi (h.1 * u_star.1 + h.2 * u_star.2) := by
    have h0 := (Finset.add_sum_erase (Finset.univ : Finset (ZMod p × ZMod p))
      (fun h => modPFourier2D psi Fbar h * psi (h.1 * u_star.1 + h.2 * u_star.2))
      (Finset.mem_univ (0, 0))).symm
    simpa only [zero_mul, add_zero] using h0
  have hnorm_lhs : ((p : ℝ) ^ 2) ≤ ‖((p : ℂ) ^ 2) * (Fbar u_star : ℂ)‖ := by
    rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    nlinarith
  have hnorm_rhs :
      ‖((p : ℂ) ^ 2) * (Fbar u_star : ℂ)‖ ≤
        (∑ u : ZMod p × ZMod p, Fbar u) +
        ∑ h ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0),
          ‖modPFourier2D psi Fbar h‖ := by
    rw [hinv, hsplit_sum, AddChar.map_zero_eq_one, mul_one, hzero_freq]
    calc
      ‖((∑ u : ZMod p × ZMod p, Fbar u : ℝ) : ℂ) +
          ∑ h ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0),
            modPFourier2D psi Fbar h * psi (h.1 * u_star.1 + h.2 * u_star.2)‖
          ≤ ‖((∑ u : ZMod p × ZMod p, Fbar u : ℝ) : ℂ)‖ +
            ‖∑ h ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0),
              modPFourier2D psi Fbar h * psi (h.1 * u_star.1 + h.2 * u_star.2)‖ :=
          norm_add_le _ _
      _ ≤ (∑ u : ZMod p × ZMod p, Fbar u) +
            ∑ h ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0),
              ‖modPFourier2D psi Fbar h * psi (h.1 * u_star.1 + h.2 * u_star.2)‖ := by
          gcongr
          · rw [Complex.norm_real,
              Real.norm_of_nonneg (Finset.sum_nonneg fun u _ => hnonneg u)]
          · exact norm_sum_le _ _
      _ = (∑ u : ZMod p × ZMod p, Fbar u) +
            ∑ h ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0),
              ‖modPFourier2D psi Fbar h‖ := by
          congr 1
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [norm_mul, hpsi_norm, mul_one]
  have hcomb : (p : ℝ) ^ 2 - (∑ u : ZMod p × ZMod p, Fbar u) ≤
      ∑ h ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0),
        ‖modPFourier2D psi Fbar h‖ := by linarith
  have hdiv := div_le_div_of_nonneg_right hcomb hp2_pos.le
  calc
    1 - (∑ u : ZMod p × ZMod p, Fbar u) / ((p : ℝ) ^ 2)
        = ((p : ℝ) ^ 2 - (∑ u : ZMod p × ZMod p, Fbar u)) / ((p : ℝ) ^ 2) := by
            field_simp [hp2_pos.ne']
    _ ≤ (∑ h ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0),
          ‖modPFourier2D psi Fbar h‖) / ((p : ℝ) ^ 2) := hdiv
    _ = (1 / ((p : ℝ) ^ 2)) *
          ∑ h ∈ (Finset.univ : Finset (ZMod p × ZMod p)).erase (0, 0),
            ‖modPFourier2D psi Fbar h‖ := by ring

/-! ### Proposition 10.13(i) (`prop:padic-det`): `p`-Adic Hilbert-Filtration Degree Formulas -/

/-- Degree-sum exponent `E_d = ∑_{m=0}^d m (m + 1)` in Hadamard's bound (`Proposition 10.13(i)`). -/
def hilbertEd (d : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (d + 1), m * (m + 1)

/-- `p`-adic valuation exponent `V_d = ∑_{k=1}^{⌊d/4⌋} C(d - 4 k + 2, 2)` (`Proposition 10.13(i)`). -/
def hilbertVd (d : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 (d / 4), Nat.choose (d - 4 * k + 2) 2

/-- **Proposition 10.13(i) (`3 E_d = d (d + 1)(d + 2)`)**. -/
theorem hilbertEd_closed_form (d : ℕ) :
    3 * hilbertEd d = d * (d + 1) * (d + 2) := by
  unfold hilbertEd
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- **Proposition 10.13(i) (Exact Closed Form of `V_{4 m}` and `24 V_{4 m} = (4 m)^3 - 24 m^2 - 16 m`)**:
`3 V_{4 m} = m (8 m^2 - 3 m - 2)` and `24 V_{4 m} = (4 m)^3 - 24 m^2 - 16 m`. -/
theorem hilbertVd_four_mul_closed_form (m : ℕ) :
    3 * (hilbertVd (4 * m) : ℤ) = (m : ℤ) * (8 * (m : ℤ) ^ 2 - 3 * (m : ℤ) - 2) ∧
      24 * (hilbertVd (4 * m) : ℤ) =
        (4 * (m : ℤ)) ^ 3 - 24 * (m : ℤ) ^ 2 - 16 * (m : ℤ) := by
  have hsum_range : ∀ n : ℕ,
      3 * ((∑ r ∈ Finset.range n, Nat.choose (4 * r + 2) 2 : ℕ) : ℤ) =
        (n : ℤ) * (8 * (n : ℤ) ^ 2 - 3 * (n : ℤ) - 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih]
      have hchoose : (Nat.choose (4 * n + 2) 2 : ℤ) = (2 * (n : ℤ) + 1) * (4 * (n : ℤ) + 1) := by
        rw [Nat.choose_two_right, show 4 * n + 2 - 1 = 4 * n + 1 by omega]
        have hev : 2 ∣ (4 * n + 2) * (4 * n + 1) := ⟨(2 * n + 1) * (4 * n + 1), by ring⟩
        have hnat : ((4 * n + 2) * (4 * n + 1)) / 2 = (2 * n + 1) * (4 * n + 1) := by
          have : 2 * (((4 * n + 2) * (4 * n + 1)) / 2) = 2 * ((2 * n + 1) * (4 * n + 1)) := by
            rw [Nat.mul_div_cancel' hev]; ring
          omega
        rw [hnat]
        push_cast
        ring
      rw [hchoose]
      push_cast
      ring
  have h1 : 3 * (hilbertVd (4 * m) : ℤ) = (m : ℤ) * (8 * (m : ℤ) ^ 2 - 3 * (m : ℤ) - 2) := by
    unfold hilbertVd
    have hdiv : (4 * m) / 4 = m := Nat.mul_div_right m (by decide)
    rw [hdiv]
    have hreindex :
        (∑ k ∈ Finset.Icc 1 m, Nat.choose (4 * m - 4 * k + 2) 2) =
          ∑ r ∈ Finset.range m, Nat.choose (4 * r + 2) 2 := by
      refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        omega
      · intro k1 hk1 k2 hk2 hEq
        rw [Finset.mem_Icc] at hk1 hk2
        omega
      · intro r hr
        rw [Finset.mem_range] at hr
        refine ⟨m - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        congr 1
        omega
    rw [hreindex]
    exact hsum_range m
  refine ⟨h1, ?_⟩
  have h8 : 24 * (hilbertVd (4 * m) : ℤ) = 8 * (3 * (hilbertVd (4 * m) : ℤ)) := by ring
  rw [h8, h1]
  ring

/-- **Proposition 10.13(i)–(ii) (`(7 / 4) (V_{4 m} / E_{4 m}) → 7 / 32` and `2 V_{4 m} / E_{4 m} → 1 / 4`)**:
As `m → ∞`, `(7 / 4) V_{4 m} / E_{4 m} → 7 / 32` (yielding the short-box anti-concentration
exponent `7 / 32` of Proposition 10.13(ii)). -/
theorem hilbert_ratio_tendsto_seven_thirty_seconds :
    Tendsto (fun m : ℕ =>
      (7 / 4 : ℝ) * (hilbertVd (4 * m) : ℝ) / (hilbertEd (4 * m) : ℝ))
      atTop (𝓝 (7 / 32 : ℝ)) ∧
    Tendsto (fun m : ℕ =>
      (2 : ℝ) * (hilbertVd (4 * m) : ℝ) / (hilbertEd (4 * m) : ℝ))
      atTop (𝓝 (1 / 4 : ℝ)) := by
  -- First prove V_{4m} / E_{4m} → 1 / 8
  have hbase : Tendsto (fun m : ℕ => (hilbertVd (4 * m) : ℝ) / (hilbertEd (4 * m) : ℝ))
      atTop (𝓝 (1 / 8 : ℝ)) := by
    have hinv_m : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hinv_m2 : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2) atTop (𝓝 0) := by
      simpa [one_div, sq] using hinv_m.mul hinv_m
    let numFun (m : ℕ) : ℝ := 8 - 3 * ((1 : ℝ) / (m : ℝ)) - 2 * ((1 : ℝ) / (m : ℝ) ^ 2)
    let denFun (m : ℕ) : ℝ := 64 + 48 * ((1 : ℝ) / (m : ℝ)) + 8 * ((1 : ℝ) / (m : ℝ) ^ 2)
    have hnum_lim : Tendsto numFun atTop (𝓝 (8 : ℝ)) := by
      have h := (tendsto_const_nhds (x := (8 : ℝ))).sub (hinv_m.const_mul 3)
        |>.sub (hinv_m2.const_mul 2)
      simpa [numFun] using h
    have hden_lim : Tendsto denFun atTop (𝓝 (64 : ℝ)) := by
      have h := (tendsto_const_nhds (x := (64 : ℝ))).add (hinv_m.const_mul 48)
        |>.add (hinv_m2.const_mul 8)
      simpa [denFun] using h
    have hquot_lim : Tendsto (fun m : ℕ => numFun m / denFun m) atTop (𝓝 (1 / 8 : ℝ)) := by
      rw [show (1 / 8 : ℝ) = 8 / 64 by norm_num]
      exact hnum_lim.div hden_lim (by norm_num)
    refine hquot_lim.congr' ?_
    filter_upwards [ eventually_ge_atTop 1 ] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hV_int := (hilbertVd_four_mul_closed_form m).1
    have hV_real : 3 * (hilbertVd (4 * m) : ℝ) =
        (m : ℝ) * (8 * (m : ℝ) ^ 2 - 3 * (m : ℝ) - 2) := by
      exact_mod_cast hV_int
    have hE_nat := hilbertEd_closed_form (4 * m)
    have hE_real : 3 * (hilbertEd (4 * m) : ℝ) =
        (4 * (m : ℝ)) * (4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 2) := by
      have : ((3 * hilbertEd (4 * m) : ℕ) : ℝ) =
          (((4 * m) * (4 * m + 1) * (4 * m + 2) : ℕ) : ℝ) := by exact_mod_cast hE_nat
      push_cast at this ⊢
      linarith
    have hE_pos : (0 : ℝ) < 3 * (hilbertEd (4 * m) : ℝ) := by
      rw [hE_real]
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      positivity
    have hden_pos : 0 < denFun m := by
      dsimp [denFun]
      have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      positivity
    calc
      numFun m / denFun m
          = (numFun m * (m : ℝ) ^ 3) / (denFun m * (m : ℝ) ^ 3) := by
            field_simp [hm_ne, hden_pos.ne']
      _ = (3 * (hilbertVd (4 * m) : ℝ)) / (3 * (hilbertEd (4 * m) : ℝ)) := by
            rw [hV_real, hE_real]
            dsimp [numFun, denFun]
            field_simp [hm_ne]
            ring
      _ = (hilbertVd (4 * m) : ℝ) / (hilbertEd (4 * m) : ℝ) := by
            field_simp [hE_pos.ne']
  constructor
  · have h := hbase.const_mul (7 / 4 : ℝ)
    convert h using 1
    · ext m; ring
    · norm_num
  · have h := hbase.const_mul (2 : ℝ)
    convert h using 1
    · ext m; ring
    · norm_num

end Sun24Conjecture


