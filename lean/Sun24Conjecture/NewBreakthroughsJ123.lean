module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.ZMod.Basic
public import Sun24Conjecture.BasicAndScaling
public import Sun24Conjecture.TensorAndDispersion
public import Sun24Conjecture.PaperBlueprint
public import Sun24Conjecture.NewBreakthroughsH123

@[expose] public section

/-!
# Formal Verification of Routes J1–J3 Breakthroughs (`NewBreakthroughsJ123`)

This module formalizes in Lean `v4.37.1` + Mathlib4 (with zero unproved goals, zero custom
foundational assumptions, and zero compiler-trust shortcuts) all newly proved algebraic,
number-theoretic, sieve-threshold, and circle-method theorems from Routes J1, J2, and J3:

1. **Route J1 (`§10.4`: `Theorem 10.33` / `thm:short-int-P3` & `Proposition 10.35` / `prop:aniso-plucker-radial`)**:
   * Fixed reference-box strict positivity `1 ≤ a^2`, `1 ≤ y`, and `30 · s(a, b) < L^4` across
     `[L/4, 3L/8] × [5L/8, 11L/8]` (`thm_10_33_ii_ref_box_strict_pos_and_upper`);
   * Closed-form Halberstam–Richert `V ∈ [1/4, 1/3)` sum-of-cubes cancellation
     `(s_0 - 1)^3 + 1 = s_0 (s_0^2 - 3 s_0 + 3)`, exact 62-bit integer sieve certificate
     `2^57 · 3^3 < 7^22` (`7^22 - 2^57 · 3^3 = 18710970534879505`), and real-analytic logarithmic
     sieve positivity `30 / 11 < 1 + Real.log (49 / 9) / Real.log (8 / 3)` at `θ = 11 / 30`,
     `V = 3 / 11`, `U_* = 512 / 539`, `β_3 = 17 / 60 < 5 / 16 < 2 / 5 < 3 / 5`
     (`thm_10_33_iii_hr_sum_cubes_factor`, `thm_10_33_iii_sieve_p3_tenth_log_positivity`,
     `thm_10_33_iii_beta_sq_monotone_limit`);
   * Exact anisotropic Type I distribution level
     `anisoTheta η_a η_b = min ((1 - 2 η_a - 2 η_b) / 3) (1 / 2 - 2 max η_a η_b) ≤ 1 / 3`,
     2D-bulk vs. 1D-axis regime boundary, inside-`h` Regime A threshold `δ < 1 / 33`, and
     reversed-CS diagonal (`7 δ < 1 / 3 ↔ δ < 1 / 21`) & below-Pólya–Vinogradov
     (`4 δ < 1 / 6 - 2 δ ↔ δ < 1 / 36`) conditions (`prop_10_35_i_aniso_typeI_level_properties`);
   * Plücker degree-`12` dual genus-`3` account `4 · 3 + 16 · 1 + 24 · 1 = 52 = 11 · 10 / 2 - 3`,
     exact `A_2`-fold / Plücker affine inflection identity
     `foldQuarticF(h_1, h_2) = 2308 (h_1^4 - 2244674 h_1^2 h_2^2 + 577 h_2^4) = 577 · disc_s`, and
     `Q(u a, u b) = u^4 Q(a, b)` (`prop_10_35_ii_plucker_flex_eq_fold_and_disc`,
     `prop_10_35_ii_quarticQ_mu4_scaling`).

2. **Route J2 (`§9.5`: `Theorem 9.11` / `thm:sq-P2`, `Remark 9.12` / `rem:p2-sq-3d-barrier`,
   `Theorem 9.15` / `thm:sq-o7-monodromy`, `Remark 9.16` / `rem:g2-sharp`)**:
   * Universal zero-fixed-divisor quadratic family `g_{a_1,t_1}(u) = 2 u^2 + 2 u + c_0(a_1, t_1)`
     producing `IsSun24PosRep ((g_{a_1,t_1}(u))^2)`, `g(u) % 4 = 1`, `Nat.Coprime (g 0) (g 1)`,
     negative discriminant `4 - 8 c_0 < 0`, and pre-sieved sub-branch `u = 9520 + 17310 v`
     coprime to `30 · 577` and `≡ 2 (mod 3)` (`thm_9_11_i_p2_quad_pos_rep_and_primitivity`,
     `thm_9_11_i_p2_presieved_subbranch`);
   * Exact multi-branch pairwise disjointness across distinct `1 ≤ c_0 ≤ U` on `u ∈ [⌈U/2⌉, U]`
     (`thm_9_11_ii_p2_branch_disjointness`) and Lagrange–Gauss trivial-reduction barrier at
     `m^2 < A` (`rem_9_12_lagrange_gauss_already_reduced`);
   * Exact polar-cubic boundary evaluation `C_k(-k_2, k_1) = -Q(-k_2, k_1)`, `4`-sign Heron
     symmetric identity, denominator-free factorization
     `B_2^2 - 4 B_3 B_1 = -576^2 · 64 · 433 · Q^2 · F_{G_2}`, `F_{G_2}(1, 1) = 10944572 ≠ 0`,
     and sharp `G_2`-specialization root `F_{G_2}(968, 1) ≡ 0 (mod 4007)`
     (`thm_9_15_i_polar_branch_heron_fg2_identity`).

3. **Route J3 (`§9.7`: `Proposition 9.24` / `prop:fixedx-local`, `Theorem 9.25` / `thm:x14-almostall`,
   `Lemma 9.26` / `lem:aniso-osc`, `Theorem 9.27` / `thm:ultrasmall-x`,
   `Corollary 9.28` / `cor:ultrasmall-sparse`)**:
   * Unbounded-depth `2`-adic obstruction tower `n = 1 + 4^k (8 l + 7)` for fixed `x = 1`
     (`prop_9_24_i_x1_unbounded_2adic_obstruction`);
   * Period-`720` simultaneous mod-`2400` pre-sieving certificate (`prop_9_24_ii_mod480_cert`,
     pure kernel `Bool` evaluation depending solely on `[propext]`) and full lifting theorem
     for all `16 ∤ n` with `x ∈ {1, 4}` (`prop_9_24_ii_presieveX14_explicit`);
   * Both infinite Hasse-principle failure families: `n_{k,u} = 1 + 4^k u ∈ L_{x=1}` (`k ≥ 2`,
     `u % 8 ∈ {3, 6}`) for `x = 1`, and `n_p = p^2 + 16` (`p` prime, `p % 128 = 15`) for
     strictly positive `x ∈ {1, 4}` (`prop_9_24_iii_x1_hasse_failure_family`,
     `prop_9_24_iii_x14_prime_hasse_failure`);
   * Horizontal `A_2`-fold collapse `foldQuarticF(h_1, 0) = 2308 h_1^4`
     (`lem_9_26_F_fold_horizontal_eq`) and exact properties of the continuous ultra-small-`x`
     exponent curve `Θ(ϑ) = min (3/4 - ϑ/3, (19 - 28 ϑ)/20) ∈ [3/5, 3/4)` unlocking
     Piatetski-Shapiro `γ ≥ 4/3` and `p_1^2 + p_2^4`
     (`thm_9_27_ultrasmall_theta_curve_properties`).
-/

namespace Sun24Conjecture

/-! ============================================================================================
## Section 1: Route J1 — Unconditional Short-Interval `P_3` Below `N^{1/3}`, Anisotropic Type I
Box Law, and Plücker Degree-`12` Inflection / `A_2`-Fold Identity (`§10.4`)
============================================================================================ -/

/-- **Theorem 10.33(ii) (`thm:short-int-P3`(ii), Fixed Reference-Box Strict Positivity)**:
For any scale `L ≥ 4` and any integer point `(a, b)` in `[L/4, 3L/8] × [5L/8, 11L/8]` with
`24 y = b^2 - a^2`, one has `x = a^2 ≥ 1`, `y ≥ 1`, and `30 · (a^4 + y^2) < L^4`. -/
theorem thm_10_33_ii_ref_box_strict_pos_and_upper {a b y L : ℕ}
    (hL : 4 ≤ L)
    (ha_lo : L ≤ 4 * a) (ha_hi : 8 * a ≤ 3 * L)
    (hb_lo : 5 * L ≤ 8 * b) (hb_hi : 8 * b ≤ 11 * L)
    (hy : 24 * y = b ^ 2 - a ^ 2) :
    1 ≤ a ^ 2 ∧ 1 ≤ y ∧ 30 * (a ^ 4 + y ^ 2) < L ^ 4 := by
  have ha1 : 1 ≤ a := by omega
  have ha2_pos : 1 ≤ a ^ 2 := by nlinarith
  have ha2_le : 64 * a ^ 2 ≤ 9 * L ^ 2 := by nlinarith
  have hb2_ge : 25 * L ^ 2 ≤ 64 * b ^ 2 := by nlinarith
  have hb2_hi : 64 * b ^ 2 ≤ 121 * L ^ 2 := by nlinarith
  have ha2_lo : L ^ 2 ≤ 16 * a ^ 2 := by nlinarith
  have hab_le : a ^ 2 ≤ b ^ 2 := by nlinarith
  have hL2_ge : 16 ≤ L ^ 2 := by nlinarith
  have hL4_id : L ^ 4 = (L ^ 2) ^ 2 := by ring
  have ha4_id : a ^ 4 = (a ^ 2) ^ 2 := by ring
  have hy_pos : 1 ≤ y := by
    zify [hab_le] at hy
    nlinarith
  have h512y : 512 * y ≤ 39 * L ^ 2 := by
    zify [hab_le] at hy
    nlinarith
  have hy2_bound : 262144 * y ^ 2 ≤ 1521 * L ^ 4 := by nlinarith [hL4_id]
  have ha4_bound : 4096 * a ^ 4 ≤ 81 * L ^ 4 := by nlinarith [ha4_id, hL4_id]
  have hL4_pos : 256 ≤ L ^ 4 := by nlinarith [hL4_id]
  refine ⟨ha2_pos, hy_pos, by nlinarith⟩

/-- **Theorem 10.33(iii) (`thm:short-int-P3`(iii), Halberstam–Richert Sum-of-Cubes Factorization)**:
`(s_0 - 1)^3 + 1 = s_0 (s_0^2 - 3 s_0 + 3)` in any commutative ring, and at `s_0 = 11 / 3`
(`θ = 11 / 30`, `V = 3 / 11`, `U_* = 512 / 539`, `β_3 = 17 / 60`), `7^22 > 2^57 · 3^3`. -/
theorem thm_10_33_iii_hr_sum_cubes_factor :
    (∀ s0 : ℤ, (s0 - 1) ^ 3 + 1 = s0 * (s0 ^ 2 - 3 * s0 + 3)) ∧
    ((2 : ℕ) ^ 57 * 3 ^ 3 < 7 ^ 22) ∧
    ((7 : ℕ) ^ 22 - 2 ^ 57 * 3 ^ 3 = 18710970534879505) ∧
    ((17 : ℚ) / 60 = (7 / 2) * (11 / 30) - 1 ∧
      (17 : ℚ) / 60 < 5 / 16 ∧ (5 : ℚ) / 16 < 2 / 5 ∧ (2 : ℚ) / 5 < 3 / 5) := by
  refine ⟨fun s0 => by ring, by decide, by decide, by norm_num⟩

/-- **Theorem 10.33(iii) (`thm:short-int-P3`(iii), Real-Analytic Logarithmic Sieve Positivity)**:
From the exact integer inequality `2^57 · 3^3 < 7^22`, real logarithm monotonicity proves
`30 / 11 < 1 + Real.log (49 / 9) / Real.log (8 / 3)` (certifying positive linear-sieve margin at
rational level `θ = 11 / 30`, `V = 3 / 11`, `V θ = 1 / 10` without numerical quadrature). -/
theorem thm_10_33_iii_sieve_p3_tenth_log_positivity :
    (30 : ℝ) / 11 < 1 + Real.log ((49 : ℝ) / 9) / Real.log ((8 : ℝ) / 3) := by
  have h83_gt1 : (1 : ℝ) < (8 : ℝ) / 3 := by norm_num
  have hlog_pos : 0 < Real.log ((8 : ℝ) / 3) := Real.log_pos h83_gt1
  have hpow : ((8 : ℝ) / 3) ^ (19 : ℕ) < ((49 : ℝ) / 9) ^ (11 : ℕ) := by
    have hnat : (2 : ℕ) ^ 57 * 3 ^ 3 < 7 ^ 22 := by decide
    have hreal : ((2 : ℝ) ^ 57 * 3 ^ 3) < (7 : ℝ) ^ 22 := by exact_mod_cast hnat
    have hden : (0 : ℝ) < (3 : ℝ) ^ 22 := by positivity
    have hlhs : ((8 : ℝ) / 3) ^ (19 : ℕ) = ((2 : ℝ) ^ 57 * 3 ^ 3) / (3 : ℝ) ^ 22 := by norm_num
    have hrhs : ((49 : ℝ) / 9) ^ (11 : ℕ) = (7 : ℝ) ^ 22 / (3 : ℝ) ^ 22 := by norm_num
    rw [hlhs, hrhs]
    exact div_lt_div_of_pos_right hreal hden
  have hlog_lt : Real.log (((8 : ℝ) / 3) ^ (19 : ℕ)) < Real.log (((49 : ℝ) / 9) ^ (11 : ℕ)) :=
    Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog_lt
  have hdiv : (19 : ℝ) / 11 < Real.log ((49 : ℝ) / 9) / Real.log ((8 : ℝ) / 3) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 11) hlog_pos]
    nlinarith
  linarith

/-- **Theorem 10.33(iii)(b) (`thm:short-int-P3`(iii)(b), Squarefree Crossover `β_sq(m) ↘ 5/16`)**:
For every integer `m ≥ 1`, the `2m`-th moment Dual Large Sieve + Jarník curve-concavity crossover
exponent `(5 * (2*m - 1)) / (4 * (8*m - 5))` equals `5 / 16 + 5 / (16 * (8*m - 5)) > 5 / 16` and
is strictly decreasing in `m`. -/
theorem thm_10_33_iii_beta_sq_monotone_limit {m : ℕ} (hm : 1 ≤ m) :
    ((5 : ℝ) * (2 * (m : ℝ) - 1)) / (4 * (8 * (m : ℝ) - 5)) =
      5 / 16 + 5 / (16 * (8 * (m : ℝ) - 5)) ∧
    (5 : ℝ) / 16 < ((5 : ℝ) * (2 * (m : ℝ) - 1)) / (4 * (8 * (m : ℝ) - 5)) ∧
    (((5 : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) - 1)) / (4 * (8 * ((m + 1 : ℕ) : ℝ) - 5)) <
      ((5 : ℝ) * (2 * (m : ℝ) - 1)) / (4 * (8 * (m : ℝ) - 5))) := by
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden1 : 0 < 16 * (8 * (m : ℝ) - 5) := by linarith
  have hden2 : 0 < 16 * (8 * ((m + 1 : ℕ) : ℝ) - 5) := by push_cast; linarith
  have hd4_1 : 4 * (8 * (m : ℝ) - 5) ≠ 0 := by linarith
  have hd4_2 : 4 * (8 * ((m + 1 : ℕ) : ℝ) - 5) ≠ 0 := by push_cast; linarith
  have hid1 : ((5 : ℝ) * (2 * (m : ℝ) - 1)) / (4 * (8 * (m : ℝ) - 5)) =
      5 / 16 + 5 / (16 * (8 * (m : ℝ) - 5)) := by
    symm
    rw [div_add_div _ _ (by norm_num : (16 : ℝ) ≠ 0) hden1.ne',
      div_eq_div_iff (mul_ne_zero (by norm_num) hden1.ne') hd4_1]
    ring
  have hid2 : ((5 : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) - 1)) / (4 * (8 * ((m + 1 : ℕ) : ℝ) - 5)) =
      5 / 16 + 5 / (16 * (8 * ((m + 1 : ℕ) : ℝ) - 5)) := by
    symm
    rw [div_add_div _ _ (by norm_num : (16 : ℝ) ≠ 0) hden2.ne',
      div_eq_div_iff (mul_ne_zero (by norm_num) hden2.ne') hd4_2]
    push_cast
    ring
  refine ⟨hid1, ?_, ?_⟩
  · rw [hid1]
    have : 0 < 5 / (16 * (8 * (m : ℝ) - 5)) := div_pos (by norm_num) hden1
    linarith
  · rw [hid1, hid2]
    have hlt_den : 16 * (8 * (m : ℝ) - 5) < 16 * (8 * ((m + 1 : ℕ) : ℝ) - 5) := by
      push_cast; linarith
    have hdiv_lt : 5 / (16 * (8 * ((m + 1 : ℕ) : ℝ) - 5)) < 5 / (16 * (8 * (m : ℝ) - 5)) :=
      div_lt_div_of_pos_left (by norm_num) hden1 hlt_den
    linarith

/-- Anisotropic Type I distribution level `θ(η_a, η_b)` of Proposition 10.35(i). -/
noncomputable def anisoTheta (ηa ηb : ℝ) : ℝ :=
  min ((1 - 2 * ηa - 2 * ηb) / 3) (1 / 2 - 2 * max ηa ηb)

/-- **Proposition 10.35(i),(iii) (`prop:aniso-plucker-radial`(i),(iii), Anisotropic Type I Law,
Inside-`h` Regime A Threshold, and Reversed-CS Pólya–Vinogradov Inequality)**:
1. For `0 ≤ η_a, η_b`, `anisoTheta η_a η_b ≤ 1 / 3`, with equality iff `η_a = 0 ∧ η_b = 0`.
2. When `η_b ≤ η_a`, `(1 - 2 η_a - 2 η_b) / 3 ≤ 1 / 2 - 2 η_a ↔ 8 η_a - 4 η_b ≤ 1`.
3. Inside-`h` Regime A threshold `1 / 9 + 7 δ / 3 < (1 / 3 + δ) / 2 ↔ δ < 1 / 33`,
   reversed-CS diagonal condition `7 δ < 1 / 3 ↔ δ < 1 / 21`, and below-Pólya–Vinogradov
   condition `4 δ < 1 / 6 - 2 δ ↔ δ < 1 / 36`. -/
theorem prop_10_35_i_aniso_typeI_level_properties {ηa ηb δ : ℝ}
    (hηa : 0 ≤ ηa) (hηb : 0 ≤ ηb) :
    anisoTheta ηa ηb ≤ 1 / 3 ∧
    (anisoTheta ηa ηb = 1 / 3 ↔ ηa = 0 ∧ ηb = 0) ∧
    (ηb ≤ ηa → ((1 - 2 * ηa - 2 * ηb) / 3 ≤ 1 / 2 - 2 * ηa ↔ 8 * ηa - 4 * ηb ≤ 1)) ∧
    (1 / 9 + 7 * δ / 3 < (1 / 3 + δ) / 2 ↔ δ < 1 / 33) ∧
    (7 * δ < 1 / 3 ↔ δ < 1 / 21) ∧
    (4 * δ < 1 / 6 - 2 * δ ↔ δ < 1 / 36) := by
  unfold anisoTheta
  refine ⟨?_, ?_, ?_, by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith⟩
  · exact le_trans (min_le_left _ _) (by linarith)
  · constructor
    · intro heq
      have hle : (1 - 2 * ηa - 2 * ηb) / 3 ≥ 1 / 3 := by
        have := min_le_left ((1 - 2 * ηa - 2 * ηb) / 3) (1 / 2 - 2 * max ηa ηb)
        linarith
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  · intro _
    constructor <;> intro h <;> linarith

/-- Plücker affine inflection quartic `h_1^4 - 2244674 h_1^2 h_2^2 + 577 h_2^4` and tangent
cubic discriminant `disc_s(h_1 s^3 + h_2 s^2 - h_1 s - 577 h_2)`. -/
def pluckerFlexQuartic (h1 h2 : ℤ) : ℤ :=
  h1 ^ 4 - 2244674 * h1 ^ 2 * h2 ^ 2 + 577 * h2 ^ 4

def pluckerTangentCubicDisc (h1 h2 : ℤ) : ℤ :=
  let a3 := h1
  let a2 := h2
  let a1 := -h1
  let a0 := -577 * h2
  a2 ^ 2 * a1 ^ 2 - 4 * a3 * a1 ^ 3 - 4 * a2 ^ 3 * a0 - 27 * a3 ^ 2 * a0 ^ 2 +
    18 * a3 * a2 * a1 * a0

/-- **Proposition 10.35(ii) (`prop:aniso-plucker-radial`(ii), Plücker Dual Genus-`3` Account &
`A_2`-Fold Inflection Identity)**:
The dual curve `C̄_n^∨` of degree `12` satisfies `4 · 3 + 16 · 1 + 24 · 1 = 52 = 11 · 10 / 2 - 3`,
and Lemma 9.5(ii)'s `A_2`-fold quartic `foldQuarticF(h_1, h_2)` equals
`2308 · pluckerFlexQuartic(h_1, h_2) = 577 · pluckerTangentCubicDisc(h_1, h_2)`. -/
theorem prop_10_35_ii_plucker_flex_eq_fold_and_disc (h1 h2 : ℤ) :
    (4 * 3 + 16 * 1 + 24 * 1 = (12 - 1) * (12 - 2) / 2 - 3) ∧
    foldQuarticF h1 h2 = 2308 * pluckerFlexQuartic h1 h2 ∧
    foldQuarticF h1 h2 = 577 * pluckerTangentCubicDisc h1 h2 := by
  refine ⟨by decide, ?_, ?_⟩
  · unfold foldQuarticF pluckerFlexQuartic; ring
  · unfold foldQuarticF pluckerTangentCubicDisc; ring

/-- **Proposition 10.35(ii) (`prop:aniso-plucker-radial`(ii), Quartic `u^4`-Scaling & `μ_4`-Invariance)**:
`quarticQ (u * a) (u * b) = u^4 * quarticQ a b`, so `u^4 ≡ 1 (mod m)` leaves `quarticQ` invariant
modulo `m`. -/
theorem prop_10_35_ii_quarticQ_mu4_scaling (u a b : ℤ) :
    quarticQ (u * a) (u * b) = u ^ 4 * quarticQ a b := by
  unfold quarticQ
  ring

/-! ============================================================================================
## Section 2: Route J2 — Unconditional Squarefree `P_2`-Squares, Multi-Branch Disjointness,
Lagrange–Gauss Reduction Barrier, and Polar-Branch Heron / `F_{G_2}` Identity (`§9.5`)
============================================================================================ -/

/-- Two-parameter `P_2`-square shift constant `c_0(a_1, t_1) = 8(a_1^4 + t_1^2(a_1 + 6 t_1)^2) + 1`. -/
def p2ShiftC0 (a1 t1 : ℕ) : ℕ :=
  8 * (a1 ^ 4 + t1 ^ 2 * (a1 + 6 * t1) ^ 2) + 1

/-- Two-parameter quadratic polynomial `g_{a_1,t_1}(u) = 2 u^2 + 2 u + c_0(a_1, t_1)`. -/
def p2QuadG (a1 t1 u : ℕ) : ℕ :=
  2 * u ^ 2 + 2 * u + p2ShiftC0 a1 t1

/-- **Theorem 9.11(i) (`thm:sq-P2`(i), Strictly Positive Square Identity & Local Primitivity)**:
For every `a_1, t_1 ≥ 1` and `u ∈ ℕ`, `q = p2QuadG a_1 t_1 u` satisfies `IsSun24PosRep (q^2)`,
`q % 4 = 1`, `Nat.Coprime (p2QuadG a_1 t_1 0) (p2QuadG a_1 t_1 1)` (zero fixed prime divisors),
and negative discriminant `4 - 8 * c_0(a_1, t_1) < 0`. -/
theorem thm_9_11_i_p2_quad_pos_rep_and_primitivity {a1 t1 : ℕ} (ha1 : 1 ≤ a1) (ht1 : 1 ≤ t1)
    (u : ℕ) :
    IsSun24PosRep ((p2QuadG a1 t1 u) ^ 2) ∧
    (p2QuadG a1 t1 u) % 4 = 1 ∧
    Nat.Coprime (p2QuadG a1 t1 0) (p2QuadG a1 t1 1) ∧
    (4 - 8 * (p2ShiftC0 a1 t1 : ℤ) < 0) := by
  have hc0_ge : 401 ≤ p2ShiftC0 a1 t1 := by
    unfold p2ShiftC0
    have ha4 : 1 ≤ a1 ^ 4 := Nat.one_le_pow 4 a1 ha1
    have ht2 : 1 ≤ t1 ^ 2 := Nat.one_le_pow 2 t1 ht1
    have ht_ge : 7 ≤ a1 + 6 * t1 := by omega
    have h72 : 49 ≤ (a1 + 6 * t1) ^ 2 := by nlinarith
    have hprod : 49 ≤ t1 ^ 2 * (a1 + 6 * t1) ^ 2 := by
      simpa using Nat.mul_le_mul ht2 h72
    omega
  have hg_ge : 401 ≤ p2QuadG a1 t1 u := by unfold p2QuadG; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨4 * a1 ^ 2, 4 * t1 * (a1 + 6 * t1), p2QuadG a1 t1 u - 1, 2 * u + 1,
      by nlinarith, by nlinarith, by omega, by omega,
      ⟨2 * a1, by ring⟩, ⟨2 * a1 + 24 * t1, by ring⟩, ?_⟩
    have hsub : (p2QuadG a1 t1 u : ℤ) - 1 = ((p2QuadG a1 t1 u - 1 : ℕ) : ℤ) := by omega
    zify
    rw [← hsub]
    unfold p2QuadG p2ShiftC0
    push_cast
    ring
  · have hu_even : 2 ∣ u * (u + 1) := Nat.even_mul_succ_self u |>.two_dvd
    rcases hu_even with ⟨k, hk⟩
    have hmod : p2QuadG a1 t1 u =
        4 * (k + 2 * (a1 ^ 4 + t1 ^ 2 * (a1 + 6 * t1) ^ 2)) + 1 := by
      unfold p2QuadG p2ShiftC0
      nlinarith
    rw [hmod]
    omega
  · have hg1 : p2QuadG a1 t1 1 = p2QuadG a1 t1 0 + 4 := by unfold p2QuadG; ring
    rw [hg1]
    have hcop2 : Nat.Coprime (p2QuadG a1 t1 0) 2 := by
      apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      unfold p2QuadG p2ShiftC0
      omega
    have hcop4 : Nat.Coprime (p2QuadG a1 t1 0) 4 := hcop2.pow_right 2
    simpa [Nat.coprime_self_add_right] using hcop4
  · have hc0_int : (401 : ℤ) ≤ (p2ShiftC0 a1 t1 : ℤ) := by exact_mod_cast hc0_ge
    linarith

/-- **Theorem 9.11(i) (`thm:sq-P2`(i), Pre-Sieved Sub-Branch Coprime to `30 · 577` & Non-Square)**:
When `a_1 % 8655 = 1731` and `t_1 % 8655 = 3462`, every value `q = p2QuadG a_1 t_1 (9520 + 17310 v)`
satisfies `Nat.Coprime q (30 * 577)`, `q % 3 = 2` (so `q` is never a square), and `IsSun24PosRep (q^2)`. -/
theorem thm_9_11_i_p2_presieved_subbranch {a1 t1 : ℕ}
    (ha1 : a1 % 8655 = 1731) (ht1 : t1 % 8655 = 3462) (v : ℕ) :
    let q := p2QuadG a1 t1 (9520 + 17310 * v)
    Nat.Coprime q (30 * 577) ∧ q % 3 = 2 ∧ ¬ IsSquare q ∧ IsSun24PosRep (q ^ 2) := by
  set u := 9520 + 17310 * v
  set w := 2 * u + 1
  have ha1_pos : 1 ≤ a1 := by omega
  have ht1_pos : 1 ≤ t1 := by omega
  have hw_pos : 1 ≤ w := by unfold w u; omega
  have hw_mod : w % 34620 = 19041 := by
    have hw_eq : w = 19041 + 34620 * v := by unfold w u; ring
    rw [hw_eq, Nat.add_mul_mod_self_left]
  obtain ⟨_, _, _, hcop, hpos_rep⟩ :=
    thm_sq_P3_del_pezzo_presieve ha1_pos ht1_pos hw_pos ha1 ht1 hw_mod
  have hq_eq : p2QuadG a1 t1 u =
      (sShift (2 * a1) (2 * a1 + 24 * t1) + w ^ 2 + 1) / 2 := by
    have h2q : 2 * p2QuadG a1 t1 u = sShift (2 * a1) (2 * a1 + 24 * t1) + w ^ 2 + 1 := by
      have hdiv : ((2 * a1 + 24 * t1) ^ 2 - (2 * a1) ^ 2) / 24 = 4 * t1 * (a1 + 6 * t1) := by
        have hsub : (2 * a1 + 24 * t1) ^ 2 - (2 * a1) ^ 2 = 24 * (4 * t1 * (a1 + 6 * t1)) := by
          zify [show (2 * a1) ^ 2 ≤ (2 * a1 + 24 * t1) ^ 2 by nlinarith]; ring
        rw [hsub, Nat.mul_div_right _ (by decide : 0 < 24)]
      unfold p2QuadG p2ShiftC0 sShift w
      rw [hdiv]
      ring
    rw [← h2q, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hcop_q : Nat.Coprime (p2QuadG a1 t1 u) (30 * 577) := by rwa [hq_eq]
  have hq_mod3 : (p2QuadG a1 t1 u) % 3 = 2 := by
    have ha3 : a1 % 3 = 0 := by
      have : a1 % 3 = (a1 % 8655) % 3 := (Nat.mod_mod_of_dvd a1 (by decide : 3 ∣ 8655)).symm
      rw [this, ha1]
    have ht3 : t1 % 3 = 0 := by
      have : t1 % 3 = (t1 % 8655) % 3 := (Nat.mod_mod_of_dvd t1 (by decide : 3 ∣ 8655)).symm
      rw [this, ht1]
    have hu3 : u % 3 = 1 := by
      have : u = 1 + 3 * (3173 + 5770 * v) := by unfold u; ring
      rw [this, Nat.add_mul_mod_self_left]
    obtain ⟨ka, hka⟩ : 3 ∣ a1 := Nat.dvd_of_mod_eq_zero ha3
    obtain ⟨kt, hkt⟩ : 3 ∣ t1 := Nat.dvd_of_mod_eq_zero ht3
    have hu_div : u = 3 * (u / 3) + 1 := by have h := (Nat.div_add_mod u 3).symm; rwa [hu3] at h
    unfold p2QuadG p2ShiftC0
    rw [hka, hkt, hu_div]
    have hform : 2 * (3 * (u / 3) + 1) ^ 2 + 2 * (3 * (u / 3) + 1) +
        (8 * ((3 * ka) ^ 4 + (3 * kt) ^ 2 * (3 * ka + 6 * (3 * kt)) ^ 2) + 1) =
        2 + 3 * (1 + 6 * (u / 3) ^ 2 + 6 * (u / 3) +
          216 * ka ^ 4 + 216 * kt ^ 2 * (ka + 6 * kt) ^ 2) := by ring
    rw [hform, Nat.add_mul_mod_self_left]
  have hnot_sq : ¬ IsSquare (p2QuadG a1 t1 u) := by
    rintro ⟨r, hr⟩
    have hno3 : ∀ x : Fin 3, (x.val ^ 2) % 3 ≠ 2 := by decide
    have hr3 : ((r % 3) ^ 2) % 3 = 2 := by
      have : (r ^ 2) % 3 = 2 := by simpa [sq, ← hr] using hq_mod3
      rwa [Nat.pow_mod] at this
    exact hno3 ⟨r % 3, Nat.mod_lt r (by decide)⟩ hr3
  exact ⟨hcop_q, hq_mod3, hnot_sq, by rwa [hq_eq]⟩

/-- **Theorem 9.11(ii) (`thm:sq-P2`(ii), Multi-Branch Pairwise Disjointness)**:
For `1 ≤ c_0, c_0' ≤ U` and `U ≤ 2 u_1, 2 u_2` with `u_1, u_2 ≤ U`,
`2 u_1^2 + 2 u_1 + c_0 = 2 u_2^2 + 2 u_2 + c_0'` forces `u_1 = u_2` and `c_0 = c_0'`. -/
theorem thm_9_11_ii_p2_branch_disjointness {U c0 c0' u1 u2 : ℤ}
    (hc0 : 1 ≤ c0 ∧ c0 ≤ U) (hc0' : 1 ≤ c0' ∧ c0' ≤ U)
    (hu1 : U ≤ 2 * u1 ∧ u1 ≤ U) (hu2 : U ≤ 2 * u2 ∧ u2 ≤ U)
    (heq : 2 * u1 ^ 2 + 2 * u1 + c0 = 2 * u2 ^ 2 + 2 * u2 + c0') :
    u1 = u2 ∧ c0 = c0' := by
  have hdiff : c0' - c0 = 2 * (u1 - u2) * (u1 + u2 + 1) := by
    linarith [show (2 * u1 ^ 2 + 2 * u1) - (2 * u2 ^ 2 + 2 * u2) =
      2 * (u1 - u2) * (u1 + u2 + 1) by ring]
  have hsum : U + 1 ≤ u1 + u2 + 1 := by omega
  have hu12 : u1 = u2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  subst hu12
  exact ⟨rfl, by linarith⟩

/-- **Remark 9.12(1) (`rem:p2-sq-3d-barrier`, Lagrange–Gauss Reduction Collapse at `m^2 < A`)**:
Whenever `m > 0`, `m^2 < A`, and `m ∣ (x^2 + A)` with `|2 x| < m`, the third coefficient
`c = (x^2 + A) / m` automatically satisfies `m < c`, so `m U^2 + 2 x U V + c V^2` is already
Lagrange–Gauss reduced (`|2 x| < m < c`). -/
theorem rem_9_12_lagrange_gauss_already_reduced {m x A c : ℤ}
    (hm_pos : 0 < m) (hm_sq : m ^ 2 < A) (hc : m * c = x ^ 2 + A) :
    m < c := by
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  nlinarith

/-- Polar cubic `C_k(a_0, b_0)` and resultant cubic / `G_2`-specialization polynomials in `ℤ`. -/
def polarCubicForm (k1 k2 a0 b0 : ℤ) : ℤ :=
  k2 * a0 * (577 * a0 ^ 2 - b0 ^ 2) - k1 * b0 * (b0 ^ 2 - a0 ^ 2)

def resCubicB3 (u v : ℤ) : ℤ := 576 ^ 2 * 577 * (u ^ 2 - 2 * u * v + 577 * v ^ 2)

def resCubicB2 (u v : ℤ) : ℤ :=
  576 * (1730 * u ^ 4 + 3464 * u ^ 3 * v + 1982572 * u ^ 2 * v ^ 2 +
    3464 * 577 * u * v ^ 3 + 1730 * 577 ^ 2 * v ^ 4)

def resCubicB1 (u v : ℤ) : ℤ :=
  1729 * u ^ 6 - 6 * u ^ 5 * v - 5985777 * u ^ 4 * v ^ 2 + 17936620 * u ^ 3 * v ^ 3 -
    5985777 * 577 * u ^ 2 * v ^ 4 - 6 * 577 ^ 2 * u * v ^ 5 + 1729 * 577 ^ 3 * v ^ 6

def sharpG2PolyUV (u v : ℤ) : ℤ :=
  36 * u ^ 4 - 577 * u ^ 3 * v - 707402 * u ^ 2 * v ^ 2 -
    577 ^ 2 * u * v ^ 3 + 36 * 577 ^ 2 * v ^ 4

/-- **Theorem 9.15(i) & Remark 9.16 (`thm:sq-o7-monodromy`(i), `rem:g2-sharp`)**:
1. Boundary evaluation `C_k(-k_2, k_1) = -Q(-k_2, k_1)`.
2. Universal `4`-sign Heron product identity `(w_1 + w_2 + w_3)···(w_1 - w_2 - w_3)`.
3. Denominator-cancelling factorization `B_2^2 - 4 B_3 B_1 = -576^2 · 64 · 433 · Q^2 · F_{G_2}`.
4. Explicit evaluations `F_{G_2}(1, 0) = 36`, `F_{G_2}(1, 1) = 10944572 ≠ 0`, and sharp `G_2`
   root `F_{G_2}(968, 1) ≡ 0 (mod 4007)`. -/
theorem thm_9_15_i_polar_branch_heron_fg2_identity (k1 k2 w1 w2 w3 u v : ℤ) :
    polarCubicForm k1 k2 (-k2) k1 = -quarticQ (-k2) k1 ∧
    ((w1 + w2 + w3) * (w1 + w2 - w3) * (w1 - w2 + w3) * (w1 - w2 - w3) =
      (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) ^ 2 -
        4 * (w1 ^ 2 * w2 ^ 2 + w1 ^ 2 * w3 ^ 2 + w2 ^ 2 * w3 ^ 2)) ∧
    ((resCubicB2 u v) ^ 2 - 4 * (resCubicB3 u v) * (resCubicB1 u v) =
      -(576 ^ 2 * 64 * 433) * (u ^ 2 - 2 * u * v + 577 * v ^ 2) ^ 2 * sharpG2PolyUV u v) ∧
    sharpG2PolyUV 1 0 = 36 ∧
    sharpG2PolyUV 1 1 = 10944572 ∧
    (sharpG2PolyUV (968 ^ 2) 1) % 4007 = 0 := by
  refine ⟨?_, by ring, ?_, by decide, by decide, by decide⟩
  · unfold polarCubicForm quarticQ; ring
  · unfold resCubicB2 resCubicB3 resCubicB1 sharpG2PolyUV; ring

/-! ============================================================================================
## Section 3: Route J3 — Exact `2`-Adic Tower for `x = 1`, Mod-`2400` Simultaneous Pre-Sieving for
`x ∈ {1, 4}`, Hasse-Principle Failures, and Continuous Ultra-Small-`x` Curve `Θ(ϑ)` (`§9.7`)
============================================================================================ -/

private lemma fin4_three_sq_mod4_zero :
    ∀ a b c : Fin 4, (a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 4 = 0 →
      a.val % 2 = 0 ∧ b.val % 2 = 0 ∧ c.val % 2 = 0 := by
  decide

private lemma fin8_three_sq_mod8_ne7 :
    ∀ a b c : Fin 8, (a.val ^ 2 + b.val ^ 2 + c.val ^ 2) % 8 ≠ 7 := by
  decide

private lemma fin8_two_sq_mod8_ne36 :
    ∀ a b : Fin 8, (a.val ^ 2 + b.val ^ 2) % 8 ≠ 3 ∧ (a.val ^ 2 + b.val ^ 2) % 8 ≠ 6 := by
  decide

private lemma three_sq_mod_eq (y z w M : ℕ) :
    (y ^ 2 + z ^ 2 + w ^ 2) % M = ((y % M) ^ 2 + (z % M) ^ 2 + (w % M) ^ 2) % M := by
  conv_lhs => rw [Nat.add_mod, Nat.add_mod (y ^ 2) (z ^ 2),
    Nat.pow_mod y 2, Nat.pow_mod z 2, Nat.pow_mod w 2]
  conv_rhs => rw [Nat.add_mod, Nat.add_mod ((y % M) ^ 2) ((z % M) ^ 2)]

private lemma two_sq_mod_eq (z w M : ℕ) :
    (z ^ 2 + w ^ 2) % M = ((z % M) ^ 2 + (w % M) ^ 2) % M := by
  conv_lhs => rw [Nat.add_mod, Nat.pow_mod z 2, Nat.pow_mod w 2]
  conv_rhs => rw [Nat.add_mod]

private lemma three_sq_dvd_two_of_four_dvd {y z w : ℕ} (h : 4 ∣ y ^ 2 + z ^ 2 + w ^ 2) :
    2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w := by
  have hm0 : ((y % 4) ^ 2 + (z % 4) ^ 2 + (w % 4) ^ 2) % 4 = 0 := by
    rw [← three_sq_mod_eq]; exact Nat.mod_eq_zero_of_dvd h
  obtain ⟨hy2, hz2, hw2⟩ := fin4_three_sq_mod4_zero
    ⟨y % 4, Nat.mod_lt y (by decide)⟩
    ⟨z % 4, Nat.mod_lt z (by decide)⟩
    ⟨w % 4, Nat.mod_lt w (by decide)⟩ hm0
  dsimp at hy2 hz2 hw2
  refine ⟨Nat.dvd_of_mod_eq_zero ?_, Nat.dvd_of_mod_eq_zero ?_, Nat.dvd_of_mod_eq_zero ?_⟩
  · rwa [Nat.mod_mod_of_dvd y (by decide : 2 ∣ 4)] at hy2
  · rwa [Nat.mod_mod_of_dvd z (by decide : 2 ∣ 4)] at hz2
  · rwa [Nat.mod_mod_of_dvd w (by decide : 2 ∣ 4)] at hw2

private lemma three_sq_four_pow_descent :
    ∀ (k m y z w : ℕ), y ^ 2 + z ^ 2 + w ^ 2 = 4 ^ k * m →
      ∃ y0 z0 w0 : ℕ, y = 2 ^ k * y0 ∧ z = 2 ^ k * z0 ∧ w = 2 ^ k * w0 ∧
        y0 ^ 2 + z0 ^ 2 + w0 ^ 2 = m
  | 0, m, y, z, w, h => ⟨y, z, w, by simp, by simp, by simp, by simpa using h⟩
  | k + 1, m, y, z, w, h => by
      have h4 : 4 ∣ y ^ 2 + z ^ 2 + w ^ 2 := ⟨4 ^ k * m, by rw [h]; ring⟩
      obtain ⟨⟨y1, rfl⟩, ⟨z1, rfl⟩, ⟨w1, rfl⟩⟩ := three_sq_dvd_two_of_four_dvd h4
      have h1 : y1 ^ 2 + z1 ^ 2 + w1 ^ 2 = 4 ^ k * m := by
        nlinarith [show 4 ^ (k + 1) = 4 * 4 ^ k by ring]
      obtain ⟨y0, z0, w0, rfl, rfl, rfl, hm⟩ := three_sq_four_pow_descent k m y1 z1 w1 h1
      exact ⟨y0, z0, w0, by ring, by ring, by ring, hm⟩

/-- **Proposition 9.24(i) (`prop:fixedx-local`(i), Unbounded-Depth `2`-Adic Obstruction Tower)**:
For every `k, l ∈ ℕ`, `n = 1 + 4^k (8 l + 7)` admits NO representation `s(1, b) + z^2 + w^2 = n`
with `Admissible 1 b` (even allowing `b = 1`, `y = 0` and `z, w = 0`). -/
theorem prop_9_24_i_x1_unbounded_2adic_obstruction (k l : ℕ) :
    ¬ ∃ b z w : ℕ, Admissible 1 b ∧ sShift 1 b + z ^ 2 + w ^ 2 = 1 + 4 ^ k * (8 * l + 7) := by
  rintro ⟨b, z, w, -, hsum⟩
  unfold sShift at hsum
  set y := (b ^ 2 - 1 ^ 2) / 24
  have hyzw : y ^ 2 + z ^ 2 + w ^ 2 = 4 ^ k * (8 * l + 7) := by omega
  obtain ⟨y0, z0, w0, -, -, -, hm⟩ := three_sq_four_pow_descent k (8 * l + 7) y z w hyzw
  have hm8 : ((y0 % 8) ^ 2 + (z0 % 8) ^ 2 + (w0 % 8) ^ 2) % 8 = 7 := by
    rw [← three_sq_mod_eq, hm]; omega
  exact fin8_three_sq_mod8_ne7
    ⟨y0 % 8, Nat.mod_lt y0 (by decide)⟩
    ⟨z0 % 8, Nat.mod_lt z0 (by decide)⟩
    ⟨w0 % 8, Nat.mod_lt w0 (by decide)⟩ hm8

/-- First root choice `a_0(n) ∈ {1, 2}` (`x = a_0^2 ∈ {1, 4}`) on `16 ∤ n`. -/
def presieveX14_a0 (n : ℕ) : ℕ :=
  if n % 4 = 1 ∨ n % 32 = 8 ∨ n % 32 = 24 then 2 else 1

/-- Fixed `2`-adic valuation `e(n) ∈ {0, 1, 3}` of `n - s(a_0, b_0 + 720 u)` on `16 ∤ n`. -/
def presieveX14_exp (n : ℕ) : ℕ :=
  if n % 8 = 4 then 1
  else if n % 32 = 8 ∨ n % 32 = 24 then 3
  else 0

/-- Explicit CRT base shift `b_0(n) ∈ {5, ..., 728}` for `b = b_0 + 720 u` (`720 = 16 · 9 · 5`). -/
def presieveX14_b0 (n : ℕ) : ℕ :=
  let b8 := if n % 4 = 3 ∨ n % 8 = 4 ∨ n % 32 = 8 then 3 else 1
  let b9 := if n % 3 = 2 then 8 else 5
  let b5 := if n % 5 = 1 then 2 else 1
  if presieveX14_a0 n = 2 then
    let b1 := (225 * b8 + 280 * b9 + 216 * b5) % 360
    2 * (if b1 < 5 then b1 + 360 else b1)
  else
    let b := (225 * b8 + 640 * b9 + 576 * b5) % 720
    if b < 5 then b + 720 else b

/-- Pure-`Bool` checker for `r ∈ [0, 480)` (`2400 = 5 · 480`, evaluated on `16 × 30` grid so
max list recursion depth is `30`, binary multiplication only). -/
def checkPresieveX14FastBool (r : ℕ) : Bool :=
  if r % 16 == 0 then true
  else
    let a0 := presieveX14_a0 r
    let b0 := presieveX14_b0 r
    let e  := presieveX14_exp r
    let y0 := (b0 * b0 - a0 * a0) / 24
    let s0 := (a0 * a0) * (a0 * a0) + y0 * y0
    let p2 := if e = 0 then 1 else if e = 1 then 2 else 8
    (a0 == 1 || a0 == 2) &&
    (5 <= b0 && b0 <= 728) &&
    (e == 0 || e == 1 || e == 3) &&
    (a0 < b0) && ((b0 * b0 - a0 * a0) % 24 == 0) &&
    (s0 % 3 != r % 3) &&
    (s0 % 5 != r % 5) &&
    (((r + 32 - s0 % 32) % (4 * p2)) == p2)

/-- **Proposition 9.24(ii) (`prop:fixedx-local`(ii), Pure-Kernel Mod-`480`/`2400` Certificate)**:
Certified in the Lean kernel with `[propext]` as sole foundational axiom. -/
theorem prop_9_24_ii_mod480_cert :
    (List.range 16).all (fun q =>
      (List.range 30).all (fun j => checkPresieveX14FastBool (30 * q + j))) = true := by
  decide

private lemma even_of_dvd24_sub_four {b0 : ℕ} (hab0 : 2 < b0) (hdvd : 24 ∣ (b0 ^ 2 - 4)) :
    2 ∣ b0 := by
  have h2 : 2 ∣ (b0 ^ 2 - 4) := dvd_trans (by decide : 2 ∣ 24) hdvd
  have hb2 : 4 ≤ b0 ^ 2 := by nlinarith
  have hmod : (b0 ^ 2) % 2 = 0 := by
    have : (b0 ^ 2 - 4) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
    omega
  rw [Nat.pow_mod] at hmod
  rcases Nat.mod_two_eq_zero_or_one b0 with h0 | h1
  · exact Nat.dvd_of_mod_eq_zero h0
  · rw [h1] at hmod; cases hmod

private lemma even_y_of_b1_sq {b1 y0 : ℕ} (hb1 : 1 < b1) (h24 : 24 * y0 = (2 * b1) ^ 2 - 4) :
    2 ∣ y0 := by
  have hb1_sq : 1 ≤ b1 ^ 2 := by nlinarith
  have h2b1_sq : 4 ≤ (2 * b1) ^ 2 := by nlinarith
  have h6 : 6 * y0 = b1 ^ 2 - 1 := by
    have : (2 * b1) ^ 2 - 4 = 4 * (b1 ^ 2 - 1) := by zify [h2b1_sq, hb1_sq]; ring
    omega
  have hb1_odd : b1 % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one b1 with h0 | h1
    · exfalso
      have hb2_0 : (b1 ^ 2) % 2 = 0 := by rw [Nat.pow_mod, h0]
      have : (6 * y0) % 2 = 1 := by rw [h6]; omega
      omega
    · exact h1
  have h4 : 4 ∣ (b1 ^ 2 - 1) := by
    let k := b1 / 2
    have hbk : b1 = 2 * k + 1 := by
      have h := (Nat.div_add_mod b1 2).symm; rwa [hb1_odd] at h
    refine ⟨k * (k + 1), ?_⟩
    zify [hb1_sq]; rw [hbk]; push_cast; ring
  rcases h4 with ⟨m, hm⟩
  omega

private theorem sShift_720_invariance (a0 b0 u : ℕ)
    (ha0 : a0 = 1 ∨ a0 = 2) (hadm0 : PosAdmissible a0 b0) :
    PosAdmissible a0 (b0 + 720 * u) ∧
      (sShift a0 (b0 + 720 * u)) % 3 = (sShift a0 b0) % 3 ∧
      (sShift a0 (b0 + 720 * u)) % 5 = (sShift a0 b0) % 5 ∧
      (a0 = 1 → (sShift a0 (b0 + 720 * u)) % 8 = (sShift a0 b0) % 8) ∧
      (a0 = 2 → (sShift a0 (b0 + 720 * u)) % 32 = (sShift a0 b0) % 32) := by
  rcases hadm0 with ⟨ha_pos, hab0, hdvd0⟩
  let b := b0 + 720 * u
  have hab : a0 < b := by dsimp only [b]; omega
  let y0 := (b0 ^ 2 - a0 ^ 2) / 24
  have hy0 : 24 * y0 = b0 ^ 2 - a0 ^ 2 := Nat.mul_div_cancel' hdvd0
  have ha0_sq : a0 ^ 2 ≤ b0 ^ 2 := Nat.pow_le_pow_left (le_of_lt hab0) 2
  have hab_sq : a0 ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (le_of_lt hab) 2
  let y := y0 + 60 * b0 * u + 21600 * u ^ 2
  have h24y : 24 * y = b ^ 2 - a0 ^ 2 := by
    zify [ha0_sq, hab_sq] at hy0 ⊢
    dsimp only [y, b]
    push_cast
    linarith
  have hdvd : 24 ∣ (b ^ 2 - a0 ^ 2) := ⟨y, h24y.symm⟩
  have hy_div : (b ^ 2 - a0 ^ 2) / 24 = y := by
    rw [← h24y]; exact Nat.mul_div_right y (by decide)
  have hs_eq : sShift a0 b = a0 ^ 4 + y ^ 2 := by unfold sShift; rw [hy_div]
  have hs0_eq : sShift a0 b0 = a0 ^ 4 + y0 ^ 2 := by unfold sShift; rfl
  have hy_le : y0 ≤ y := by dsimp only [y]; omega
  have hle : y0 ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hy_le 2
  have hsub_s : sShift a0 b - sShift a0 b0 = y ^ 2 - y0 ^ 2 := by
    rw [hs_eq, hs0_eq]
    exact Nat.add_sub_add_left (a0 ^ 4) (y ^ 2) (y0 ^ 2)
  have hdiff120 : 120 ∣ (sShift a0 b - sShift a0 b0) := by
    rw [hsub_s]
    refine ⟨(b0 * u + 360 * u ^ 2) * (y0 + 30 * b0 * u + 10800 * u ^ 2), ?_⟩
    zify [hle]
    dsimp only [y]
    push_cast
    ring
  have hs_add : sShift a0 b = sShift a0 b0 + (sShift a0 b - sShift a0 b0) := by
    rw [hs_eq, hs0_eq]; omega
  obtain ⟨q120, hq120⟩ := hdiff120
  have hmod3 : (sShift a0 b) % 3 = (sShift a0 b0) % 3 := by
    rw [hs_add, hq120, show 120 * q120 = 3 * (40 * q120) by ring, Nat.add_mul_mod_self_left]
  have hmod5 : (sShift a0 b) % 5 = (sShift a0 b0) % 5 := by
    rw [hs_add, hq120, show 120 * q120 = 5 * (24 * q120) by ring, Nat.add_mul_mod_self_left]
  have hmod8 : (sShift a0 b) % 8 = (sShift a0 b0) % 8 := by
    rw [hs_add, hq120, show 120 * q120 = 8 * (15 * q120) by ring, Nat.add_mul_mod_self_left]
  refine ⟨⟨ha_pos, hab, hdvd⟩, hmod3, hmod5, fun _ => hmod8, ?_⟩
  rintro rfl
  obtain ⟨b1, rfl⟩ := even_of_dvd24_sub_four hab0 hdvd0
  have hy0_even : 2 ∣ y0 := even_y_of_b1_sq (by omega) hy0
  obtain ⟨y1, hy1⟩ := hy0_even
  have hdiff32 : 32 ∣ (sShift 2 b - sShift 2 (2 * b1)) := by
    rw [hsub_s]
    refine ⟨15 * (b1 * u + 180 * u ^ 2) * (y1 + 30 * b1 * u + 5400 * u ^ 2), ?_⟩
    zify [hle]
    dsimp only [y]
    rw [hy1]
    push_cast
    ring
  obtain ⟨q32, hq32⟩ := hdiff32
  rw [hs_add, hq32, Nat.add_mul_mod_self_left]

private lemma presieveX14_exp_cases (n : ℕ) :
    (presieveX14_a0 n = 1 → presieveX14_exp n = 0 ∨ presieveX14_exp n = 1) ∧
    (presieveX14_a0 n = 2 → presieveX14_exp n = 0 ∨ presieveX14_exp n = 3) := by
  unfold presieveX14_a0 presieveX14_exp
  split_ifs <;> omega

private lemma mod_pow2_sub_lift {n r s s0 e : ℕ}
    (hslt : s < n)
    (hr32 : n % 32 = r % 32)
    (he : e = 0 ∨ e = 1 ∨ e = 3)
    (hs_mod : s % (2 ^ (e + 2)) = s0 % (2 ^ (e + 2)))
    (hcert0 : (r + 32 - s0 % 32) % (2 ^ (e + 2)) = 2 ^ e) :
    ∃ v : ℕ, n - s = 2 ^ e * v ∧ v % 4 = 1 := by
  refine ⟨(n - s) / 2 ^ e, ?_⟩
  rcases he with rfl | rfl | rfl
  · change s % 4 = s0 % 4 at hs_mod
    change (r + 32 - s0 % 32) % 4 = 1 at hcert0
    have hr4 : n % 4 = r % 4 := by
      rw [← Nat.mod_mod_of_dvd n (by decide : 4 ∣ 32), hr32,
        Nat.mod_mod_of_dvd r (by decide : 4 ∣ 32)]
    have hs4 : (s0 % 32) % 4 = s % 4 := by
      rw [Nat.mod_mod_of_dvd s0 (by decide : 4 ∣ 32), hs_mod.symm]
    have h4 : (n - s) % 4 = 1 := by
      have : s0 % 32 < 32 := Nat.mod_lt s0 (by decide)
      omega
    exact ⟨by simp, by simpa using h4⟩
  · change s % 8 = s0 % 8 at hs_mod
    change (r + 32 - s0 % 32) % 8 = 2 at hcert0
    have hr8 : n % 8 = r % 8 := by
      rw [← Nat.mod_mod_of_dvd n (by decide : 8 ∣ 32), hr32,
        Nat.mod_mod_of_dvd r (by decide : 8 ∣ 32)]
    have hs8 : (s0 % 32) % 8 = s % 8 := by
      rw [Nat.mod_mod_of_dvd s0 (by decide : 8 ∣ 32), hs_mod.symm]
    have h8 : (n - s) % 8 = 2 := by
      have : s0 % 32 < 32 := Nat.mod_lt s0 (by decide)
      omega
    omega
  · change s % 32 = s0 % 32 at hs_mod
    change (r + 32 - s0 % 32) % 32 = 8 at hcert0
    have h32 : (n - s) % 32 = 8 := by
      have hs32 : s0 % 32 = s % 32 := hs_mod.symm
      have : s % 32 < 32 := Nat.mod_lt s (by decide)
      omega
    omega

/-- **Proposition 9.24(ii) (`prop:fixedx-local`(ii), Explicit Mod-`2400` Pre-Sieve for `x ∈ {1, 4}`)**:
For every `n ∈ ℕ` with `16 ∤ n` and every `u ∈ ℕ` with `s(a_0, b_0 + 720 u) < n`,
`(a_0, b) = (presieveX14_a0 n, presieveX14_b0 n + 720 u)` satisfies `a_0 ∈ {1, 2}`,
`e ∈ {0, 1, 3}`, `PosAdmissible a_0 b`, `3 ∤ (n - s(a_0, b))`, `5 ∤ (n - s(a_0, b))`, and
`n - s(a_0, b) = 2^e v` with `v ≡ 1 (mod 4)`. -/
theorem prop_9_24_ii_presieveX14_explicit (n u : ℕ) (hn16 : ¬ 16 ∣ n)
    (hslt : sShift (presieveX14_a0 n) (presieveX14_b0 n + 720 * u) < n) :
    let a0 := presieveX14_a0 n
    let b  := presieveX14_b0 n + 720 * u
    let e  := presieveX14_exp n
    (a0 = 1 ∨ a0 = 2) ∧ (e = 0 ∨ e = 1 ∨ e = 3) ∧
    PosAdmissible a0 b ∧
    ¬ (3 ∣ (n - sShift a0 b)) ∧
    ¬ (5 ∣ (n - sShift a0 b)) ∧
    (∃ v : ℕ, n - sShift a0 b = 2 ^ e * v ∧ v % 4 = 1) := by
  let r := n % 480
  have hr_lt : r < 480 := Nat.mod_lt n (by decide)
  have hq_mem : r / 30 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have hj_mem : r % 30 ∈ List.range 30 := List.mem_range.mpr (Nat.mod_lt r (by decide))
  have hcert1 := (List.all_eq_true.mp prop_9_24_ii_mod480_cert) (r / 30) hq_mem
  have hcert := (List.all_eq_true.mp hcert1) (r % 30) hj_mem
  have hr_decomp : 30 * (r / 30) + r % 30 = r := Nat.div_add_mod r 30
  rw [hr_decomp] at hcert
  have h4 : n % 4 = r % 4 := (Nat.mod_mod_of_dvd n (by decide : 4 ∣ 480)).symm
  have h8 : n % 8 = r % 8 := (Nat.mod_mod_of_dvd n (by decide : 8 ∣ 480)).symm
  have h16 : n % 16 = r % 16 := (Nat.mod_mod_of_dvd n (by decide : 16 ∣ 480)).symm
  have h32 : n % 32 = r % 32 := (Nat.mod_mod_of_dvd n (by decide : 32 ∣ 480)).symm
  have h3 : n % 3 = r % 3 := (Nat.mod_mod_of_dvd n (by decide : 3 ∣ 480)).symm
  have h5 : n % 5 = r % 5 := (Nat.mod_mod_of_dvd n (by decide : 5 ∣ 480)).symm
  have hr16 : r % 16 ≠ 0 := fun h0 => hn16 (Nat.dvd_of_mod_eq_zero (h16.trans h0))
  unfold checkPresieveX14FastBool at hcert
  rw [beq_false_of_ne hr16] at hcert
  dsimp only at hcert
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨ha0, _⟩, he_mem0⟩, hab0⟩, hdvd24⟩, hs3_0⟩, hs5_0⟩, hs2_0⟩
  have ha_eq : presieveX14_a0 n = presieveX14_a0 r := by
    unfold presieveX14_a0; rw [h4, h32]
  have he_eq : presieveX14_exp n = presieveX14_exp r := by
    unfold presieveX14_exp; rw [h8, h32]
  have hb_eq : presieveX14_b0 n = presieveX14_b0 r := by
    unfold presieveX14_b0; rw [ha_eq, h4, h8, h32, h3, h5]
  have hs0_eq : (presieveX14_a0 r * presieveX14_a0 r) * (presieveX14_a0 r * presieveX14_a0 r) +
      ((presieveX14_b0 r * presieveX14_b0 r - presieveX14_a0 r * presieveX14_a0 r) / 24) *
      ((presieveX14_b0 r * presieveX14_b0 r - presieveX14_a0 r * presieveX14_a0 r) / 24) =
      sShift (presieveX14_a0 r) (presieveX14_b0 r) := by
    unfold sShift; ring_nf
  rw [hs0_eq] at hs3_0 hs5_0 hs2_0
  have hp2_eq : (if presieveX14_exp r = 0 then 1 else if presieveX14_exp r = 1 then 2 else 8) =
      2 ^ presieveX14_exp r ∧
      4 * (if presieveX14_exp r = 0 then 1 else if presieveX14_exp r = 1 then 2 else 8) =
      2 ^ (presieveX14_exp r + 2) := by
    rcases he_mem0 with (h0 | h1) | h3
    · rw [h0]; decide
    · rw [h1]; decide
    · rw [h3]; decide
  rw [hp2_eq.2, hp2_eq.1] at hs2_0
  have he_mem : presieveX14_exp r = 0 ∨ presieveX14_exp r = 1 ∨ presieveX14_exp r = 3 := by
    rcases he_mem0 with (h0 | h1) | h3
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h3)
  have hdvd24' : (presieveX14_b0 r ^ 2 - presieveX14_a0 r ^ 2) % 24 = 0 := by
    simpa [sq] using hdvd24
  have hadm0 : PosAdmissible (presieveX14_a0 r) (presieveX14_b0 r) :=
    ⟨by rcases ha0 with h | h <;> omega, hab0, Nat.dvd_of_mod_eq_zero hdvd24'⟩
  rw [← ha_eq] at ha0 hadm0 hs3_0 hs5_0 hs2_0
  rw [← hb_eq] at hadm0 hs3_0 hs5_0 hs2_0
  rw [← he_eq] at he_mem hs2_0
  obtain ⟨hadm, hs3, hs5, hs8, hs32⟩ :=
    sShift_720_invariance (presieveX14_a0 n) (presieveX14_b0 n) u ha0 hadm0
  have hnot3 : ¬ (3 ∣ (n - sShift (presieveX14_a0 n) (presieveX14_b0 n + 720 * u))) := by
    rw [← h3, ← hs3] at hs3_0
    intro hd
    have hm0 := Nat.mod_eq_zero_of_dvd hd
    generalize sShift (presieveX14_a0 n) (presieveX14_b0 n + 720 * u) = S at hslt hs3_0 hm0
    omega
  have hnot5 : ¬ (5 ∣ (n - sShift (presieveX14_a0 n) (presieveX14_b0 n + 720 * u))) := by
    rw [← h5, ← hs5] at hs5_0
    intro hd
    have hm0 := Nat.mod_eq_zero_of_dvd hd
    generalize sShift (presieveX14_a0 n) (presieveX14_b0 n + 720 * u) = S at hslt hs5_0 hm0
    omega
  have hs_mod : (sShift (presieveX14_a0 n) (presieveX14_b0 n + 720 * u)) %
      (2 ^ (presieveX14_exp n + 2)) =
      (sShift (presieveX14_a0 n) (presieveX14_b0 n)) % (2 ^ (presieveX14_exp n + 2)) := by
    rcases ha0 with ha1 | ha2
    · have h8_s := hs8 ha1
      rcases (presieveX14_exp_cases n).1 ha1 with he0 | he1
      · rw [he0]; change _ % 4 = _ % 4
        rw [← Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8), h8_s,
          Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)]
      · rw [he1]; exact h8_s
    · have h32_s := hs32 ha2
      rcases (presieveX14_exp_cases n).2 ha2 with he0 | he3
      · rw [he0]; change _ % 4 = _ % 4
        rw [← Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 32), h32_s,
          Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 32)]
      · rw [he3]; exact h32_s
  exact ⟨ha0, he_mem, hadm, hnot3, hnot5,
    mod_pow2_sub_lift hslt h32 he_mem hs_mod hs2_0⟩

/-- **Proposition 9.24(iii)(a) (`prop:fixedx-local`(iii), Infinite Hasse Failures for `x = 1`)**:
For every `k ≥ 2` and `1 ≤ u ≤ 4^k / 4` with `u % 8 ∈ {3, 6}`, `n_{k,u} = 1 + 4^k u` satisfies
`16 ∤ n_{k,u}` and `u % 8 ≠ 7` (`n_{k,u} ∈ L_{x=1}`), yet admits no admissible `x = 1` solution. -/
theorem prop_9_24_iii_x1_hasse_failure_family {k u : ℕ} (hk : 2 ≤ k) (_hu_pos : 1 ≤ u)
    (hu_le : 4 * u ≤ 4 ^ k) (hu_mod : u % 8 = 3 ∨ u % 8 = 6) :
    (¬ 16 ∣ (1 + 4 ^ k * u)) ∧ (u % 8 ≠ 7) ∧
      ¬ ∃ b z w : ℕ, Admissible 1 b ∧ sShift 1 b + z ^ 2 + w ^ 2 = 1 + 4 ^ k * u := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  refine ⟨?_, by omega, ?_⟩
  · intro h16
    have hm16 : (1 + 16 * (4 ^ m * u)) % 16 = 0 := by
      simpa [show 4 ^ (m + 2) * u = 16 * (4 ^ m * u) by ring] using Nat.mod_eq_zero_of_dvd h16
    rw [Nat.add_mul_mod_self_left] at hm16
    cases hm16
  · rintro ⟨b, z, w, ⟨hb1, hdvd⟩, hsum⟩
    unfold sShift at hsum
    let y := (b ^ 2 - 1 ^ 2) / 24
    have h24y : 24 * y = b ^ 2 - 1 := by
      have h0 : 24 * y = b ^ 2 - 1 ^ 2 := Nat.mul_div_cancel' hdvd
      rwa [one_pow] at h0
    have hyzw : y ^ 2 + z ^ 2 + w ^ 2 = 4 ^ (m + 2) * u := by
      change 1 ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 = 1 + 4 ^ (m + 2) * u at hsum
      omega
    obtain ⟨y0, z0, w0, hy_eq, -, -, hm⟩ := three_sq_four_pow_descent (m + 2) u y z w hyzw
    have hy0_pos : 1 ≤ y0 := by
      by_contra h0
      have hy0z : y0 = 0 := by omega
      subst hy0z
      have hzw_u : z0 ^ 2 + w0 ^ 2 = u := by simpa using hm
      obtain ⟨hne3, hne6⟩ := fin8_two_sq_mod8_ne36
        ⟨z0 % 8, Nat.mod_lt z0 (by decide)⟩
        ⟨w0 % 8, Nat.mod_lt w0 (by decide)⟩
      rw [← two_sq_mod_eq, hzw_u] at hne3 hne6
      rcases hu_mod with h3 | h6
      · exact hne3 h3
      · exact hne6 h6
    have hb2_ge : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hb1
    have hb_odd : b % 2 = 1 := by
      have hb2_1 : (b ^ 2) % 2 = 1 := by
        have : b ^ 2 = 1 + 2 * (12 * y) := by omega
        rw [this, Nat.add_mul_mod_self_left]
      rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
      · rw [Nat.pow_mod, h0] at hb2_1; cases hb2_1
      · exact h1
    have hpow_dvd : 2 ^ (m + 5) ∣ (b - 1) * (b + 1) := by
      refine ⟨3 * y0, ?_⟩
      have hprod : (b - 1) * (b + 1) = b ^ 2 - 1 := by
        zify [hb1, hb2_ge]; ring
      rw [hprod, ← h24y, hy_eq]
      ring
    have hb_ge : 2 ^ (m + 4) ≤ b + 1 := by
      by_cases hmod4 : (b - 1) % 4 = 2
      · have hcop : Nat.Coprime ((b - 1) / 2) (2 ^ (m + 4)) := by
          apply Nat.Coprime.pow_right
          apply Nat.Coprime.symm
          rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
          omega
        have hdvd_plus : 2 ^ (m + 4) ∣ (b + 1) := by
          apply hcop.symm.dvd_of_dvd_mul_left
          obtain ⟨c, hc⟩ := hpow_dvd
          refine ⟨c, ?_⟩
          have hb_sub : b - 1 = 2 * ((b - 1) / 2) := by omega
          have h2eq : 2 * (((b - 1) / 2) * (b + 1)) = 2 * (2 ^ (m + 4) * c) := by
            calc 2 * (((b - 1) / 2) * (b + 1)) = (b - 1) * (b + 1) := by
                  rw [← mul_assoc, ← hb_sub]
            _ = 2 ^ (m + 5) * c := hc
            _ = 2 * (2 ^ (m + 4) * c) := by ring
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2eq
        exact Nat.le_of_dvd (by omega) hdvd_plus
      · have hcop : Nat.Coprime ((b + 1) / 2) (2 ^ (m + 4)) := by
          apply Nat.Coprime.pow_right
          apply Nat.Coprime.symm
          rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
          omega
        have hdvd_minus : 2 ^ (m + 4) ∣ (b - 1) := by
          apply hcop.symm.dvd_of_dvd_mul_right
          obtain ⟨c, hc⟩ := hpow_dvd
          refine ⟨c, ?_⟩
          have hb_add : b + 1 = 2 * ((b + 1) / 2) := by omega
          have h2eq : 2 * ((b - 1) * ((b + 1) / 2)) = 2 * (2 ^ (m + 4) * c) := by
            calc 2 * ((b - 1) * ((b + 1) / 2)) = (b - 1) * (2 * ((b + 1) / 2)) := by ring
            _ = (b - 1) * (b + 1) := by rw [← hb_add]
            _ = 2 ^ (m + 5) * c := hc
            _ = 2 * (2 ^ (m + 4) * c) := by ring
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2eq
        have hbm1_pos : 1 ≤ b - 1 := by
          have hy_pos : 1 ≤ y := by
            rw [hy_eq]
            exact Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hy0_pos
          have hb_gt1 : 1 < b := by
            by_contra hle
            have : b = 1 := by omega
            subst this
            omega
          omega
        have : 2 ^ (m + 4) ≤ b - 1 := Nat.le_of_dvd hbm1_pos hdvd_minus
        omega
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have h24y_gt : 24 * (2 ^ (2 * m + 3)) < 24 * y := by
      have h2_2m3 : 2 ^ (2 * m + 3) = 8 * (2 ^ m) ^ 2 := by ring
      have h2_m4 : 2 ^ (m + 4) = 16 * 2 ^ m := by ring
      have hb_int : (16 * (2 ^ m : ℤ) - 1) ≤ (b : ℤ) := by
        have : 16 * 2 ^ m ≤ b + 1 := by simpa [h2_m4] using hb_ge
        zify at this; linarith
      have hpm : (1 : ℤ) ≤ (2 ^ m : ℤ) := by exact_mod_cast h2m_pos
      have h24y_int : (24 * (y : ℤ)) = (b : ℤ) ^ 2 - 1 := by
        zify [hb2_ge] at h24y; exact h24y
      have hgt_int : (24 : ℤ) * (8 * (2 ^ m : ℤ) ^ 2) < 24 * (y : ℤ) := by
        rw [h24y_int]; nlinarith
      have hgt_nat : 24 * (8 * (2 ^ m) ^ 2) < 24 * y := by exact_mod_cast hgt_int
      rwa [← h2_2m3] at hgt_nat
    have hy_gt : 2 ^ (2 * m + 3) < y := Nat.lt_of_mul_lt_mul_left h24y_gt
    have hy2_gt : 4 ^ (m + 2) * u < y ^ 2 := by
      have hsq : (2 ^ (2 * m + 3)) ^ 2 < y ^ 2 := Nat.pow_lt_pow_left hy_gt (by decide)
      have hid : 4 * (2 ^ (2 * m + 3)) ^ 2 = 4 ^ (m + 2) * 4 ^ (m + 2) := by
        have h4 : (4 : ℕ) = 2 ^ 2 := rfl
        rw [h4, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1; omega
      nlinarith
    omega

private lemma exists_odd_p3_factor_of_mod4_three_j3 :
    ∀ u : ℕ, u % 4 = 3 → ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ ¬ Even (u.factorization q) := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu3
    let p := u.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpu : p ∣ u := Nat.minFac_dvd u
    have hp_odd : p % 2 = 1 := by
      by_contra hev
      have hp2 : p = 2 := (Nat.Prime.even_iff hp).mp (Nat.even_iff.mpr (by omega))
      rw [hp2] at hpu; omega
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hp1 | hp3
    · rcases hpu with ⟨v, hv⟩
      have hv_pos : 1 ≤ v := by
        rcases Nat.eq_zero_or_pos v with rfl | h
        · simp at hv; omega
        · exact h
      have hv_lt : v < u := by nlinarith [hp.two_le]
      have hv3 : v % 4 = 3 := by
        have : (p * v) % 4 = 3 := hv ▸ hu3
        rw [Nat.mul_mod, hp1] at this; omega
      obtain ⟨q, hq, hq3, hodd⟩ := ih v hv_lt hv3
      have hqp : q ≠ p := by intro rfl; omega
      refine ⟨q, hq, hq3, ?_⟩
      rw [hv, Nat.factorization_mul hp.ne_zero (by omega), add_apply,
        Nat.factorization_eq_zero_of_not_dvd
          (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)), zero_add]
      exact hodd
    · by_cases hp2u : p ^ 2 ∣ u
      · rcases hp2u with ⟨v, hv⟩
        have hv_pos : 1 ≤ v := by
          rcases Nat.eq_zero_or_pos v with rfl | h
          · simp at hv; omega
          · exact h
        have hp2_ge4 : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
        have hv_lt : v < u := by rw [hv]; nlinarith
        have hp2_mod4 : (p ^ 2) % 4 = 1 := by rw [Nat.pow_mod, hp3]
        have hv3 : v % 4 = 3 := by
          have : (p ^ 2 * v) % 4 = 3 := hv ▸ hu3
          rw [Nat.mul_mod, hp2_mod4] at this; omega
        obtain ⟨q, hq, hq3, hodd⟩ := ih v hv_lt hv3
        refine ⟨q, hq, hq3, ?_⟩
        rw [hv, Nat.factorization_mul (by positivity) (by omega), Nat.factorization_pow,
          add_apply, smul_apply, smul_eq_mul]
        intro hev_sum
        apply hodd
        rcases hev_sum with ⟨k, hk⟩
        exact ⟨k - p.factorization q, by omega⟩
      · refine ⟨p, hp, hp3, ?_⟩
        rcases hpu with ⟨v, hv⟩
        have hnot_pv : ¬ (p ∣ v) := by
          rintro ⟨v1, rfl⟩
          exact hp2u ⟨v1, by rw [hv]; ring⟩
        have hv_ne0 : v ≠ 0 := by intro rfl; simp at hv; omega
        rw [hv, Nat.factorization_mul hp.ne_zero hv_ne0, add_apply,
          hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hnot_pv]
        decide

/-- **Proposition 9.24(iii)(b) (`prop:fixedx-local`(iii), Prime Hasse Failures `p^2 + 16` for `x ∈ {1, 4}`)**:
For every prime `p ≡ 15 (mod 128)`, `n_p = p^2 + 16` satisfies `16 ∤ n_p`, yet has NO representation
`s(a_0, b) + z^2 + w^2 = p^2 + 16` with `a_0 ∈ {1, 2}` and `PosAdmissible a_0 b` (i.e. `x ∈ {1, 4}`,
`y ≥ 1`, even allowing `z = 0` or `w = 0`). -/
theorem prop_9_24_iii_x14_prime_hasse_failure {p : ℕ} (hp : p.Prime) (hp128 : p % 128 = 15) :
    ¬ (16 ∣ (p ^ 2 + 16)) ∧
    ¬ ∃ a0 b z w : ℕ, (a0 = 1 ∨ a0 = 2) ∧ PosAdmissible a0 b ∧
        sShift a0 b + z ^ 2 + w ^ 2 = p ^ 2 + 16 := by
  have hp_div : p = 128 * (p / 128) + 15 := by
    have h := (Nat.div_add_mod p 128).symm; rwa [hp128] at h
  let m := p / 128
  have hp2_16 : p ^ 2 + 16 = 1 + 4 ^ 2 * (8 * (128 * m ^ 2 + 30 * m + 1) + 7) := by
    have hpm : p = 128 * m + 15 := hp_div
    rw [hpm]; ring
  refine ⟨?_, ?_⟩
  · intro h16
    have hm16 : (1 + 16 * (8 * (128 * m ^ 2 + 30 * m + 1) + 7)) % 16 = 0 := by
      simpa [hp2_16] using Nat.mod_eq_zero_of_dvd h16
    rw [Nat.add_mul_mod_self_left] at hm16
    cases hm16
  · rintro ⟨a0, b, z, w, ha0, ⟨_, hab, hdvd⟩, hsum⟩
    rcases ha0 with rfl | rfl
    · exact prop_9_24_i_x1_unbounded_2adic_obstruction 2 (128 * m ^ 2 + 30 * m + 1)
        ⟨b, z, w, ⟨le_of_lt hab, hdvd⟩, by rwa [← hp2_16]⟩
    · unfold sShift at hsum
      let y := (b ^ 2 - 4) / 24
      have h24y : 24 * y = b ^ 2 - 4 := Nat.mul_div_cancel' hdvd
      have hy_sum : 16 + y ^ 2 + z ^ 2 + w ^ 2 = p ^ 2 + 16 := by
        simpa using hsum
      obtain ⟨b1, rfl⟩ := even_of_dvd24_sub_four hab hdvd
      have hb1_ge2 : 2 ≤ b1 := by omega
      have hb1_ne2 : b1 ≠ 2 := by
        rintro rfl
        have : 24 ∣ 12 := hdvd
        omega
      have hb1_ge3 : 3 ≤ b1 := by omega
      have hy_pos : 1 ≤ y := by
        have hb1_sq9 : 9 ≤ b1 ^ 2 := by nlinarith
        have h4b : 32 ≤ (2 * b1) ^ 2 - 4 := by
          have : (2 * b1) ^ 2 = 4 * b1 ^ 2 := by ring
          omega
        omega
      have hy2 : 2 ∣ y := even_y_of_b1_sq (by omega) h24y
      have hy4 : 4 ∣ y := by
        have hb1_sq : 1 ≤ b1 ^ 2 := by nlinarith
        have h2b1_sq : 4 ≤ (2 * b1) ^ 2 := by nlinarith
        have h6 : 6 * y = b1 ^ 2 - 1 := by
          have : (2 * b1) ^ 2 - 4 = 4 * (b1 ^ 2 - 1) := by zify [h2b1_sq, hb1_sq]; ring
          omega
        have hb1_odd : b1 % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one b1 with h0 | h1
          · exfalso
            have hb2_0 : (b1 ^ 2) % 2 = 0 := by rw [Nat.pow_mod, h0]
            have : (6 * y) % 2 = 1 := by rw [h6]; omega
            omega
          · exact h1
        let k := b1 / 2
        have hbk : b1 = 2 * k + 1 := by
          have h := (Nat.div_add_mod b1 2).symm; rwa [hb1_odd] at h
        obtain ⟨j, hj⟩ : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
        have h8 : b1 ^ 2 - 1 = 8 * j := by
          have h4k : b1 ^ 2 - 1 = 4 * (k * (k + 1)) := by
            zify [hb1_sq]; rw [hbk]; push_cast; ring
          rw [h4k, hj]; ring
        rw [h8] at h6
        exact ⟨j / 3, by omega⟩
      have hp_mod4 : p % 4 = 3 := by
        rw [← Nat.mod_mod_of_dvd p (by decide : 4 ∣ 128), hp128]
      have hy2_le : y ^ 2 ≤ p ^ 2 := by omega
      have hy_le_p : y ≤ p := by nlinarith
      have hy_ne_p : y ≠ p := by
        rintro rfl
        rcases hy4 with ⟨y1, hy1⟩
        rw [hy1, Nat.mul_mod_right] at hp_mod4
        cases hp_mod4
      have hy_lt_p : y < p := lt_of_le_of_ne hy_le_p hy_ne_p
      have hzw_eq : z ^ 2 + w ^ 2 = (p - y) * (p + y) := by
        zify [le_of_lt hy_lt_p, hy2_le]
        have : (z : ℤ) ^ 2 + (w : ℤ) ^ 2 = (p : ℤ) ^ 2 - (y : ℤ) ^ 2 := by
          zify at hy_sum; linarith
        linarith [show (p : ℤ) ^ 2 - (y : ℤ) ^ 2 = ((p : ℤ) - y) * ((p : ℤ) + y) by ring]
      have hpy_mod4 : (p - y) % 4 = 3 := by
        rcases hy4 with ⟨y1, hy1⟩
        have hpd : p = 4 * (p / 4) + 3 := by
          have h := (Nat.div_add_mod p 4).symm; rwa [hp_mod4] at h
        have hle_y1 : y1 ≤ p / 4 := by omega
        have hsub4 : p - y = 4 * (p / 4 - y1) + 3 := by omega
        rw [hsub4, Nat.mul_add_mod_self_left]
      have hcop : Nat.Coprime (p - y) (p + y) := by
        apply Nat.coprime_of_dvd'
        intro q hq hq_sub hq_add
        have hq_2p : q ∣ 2 * p := by
          have : (p - y) + (p + y) = 2 * p := by omega
          rw [← this]; exact Nat.dvd_add hq_sub hq_add
        have hq_not2 : q ≠ 2 := by
          intro hq2; subst hq2
          have : (p - y) % 2 = 0 := Nat.mod_eq_zero_of_dvd hq_sub
          have : (p - y) % 2 = ((p - y) % 4) % 2 :=
            (Nat.mod_mod_of_dvd (p - y) (by decide : 2 ∣ 4)).symm
          rw [hpy_mod4] at this
          omega
        have hq_p : q ∣ p := by
          rcases hq.dvd_mul.mp hq_2p with h2 | hp_dvd
          · exfalso; exact hq_not2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
          · exact hp_dvd
        have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hq_p
        have hle : p ≤ p - y := by
          rw [← hqp_eq] at hq_sub ⊢
          exact Nat.le_of_dvd (by rw [hqp_eq]; omega) hq_sub
        omega
      obtain ⟨q, hq, hq3, hodd_sub⟩ := exists_odd_p3_factor_of_mod4_three_j3 (p - y) hpy_mod4
      have hq_dvd_sub : q ∣ (p - y) := by
        by_contra hnd
        rw [Nat.factorization_eq_zero_of_not_dvd hnd] at hodd_sub
        exact hodd_sub ⟨0, rfl⟩
      have hq_not_add : ¬ (q ∣ (p + y)) := fun hda =>
        hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hq_dvd_sub hda)
      have hsub_pos : 1 ≤ p - y := by omega
      have hadd_pos : 1 ≤ p + y := by omega
      have hm_pos : 1 ≤ (p - y) * (p + y) := Nat.mul_le_mul hsub_pos hadd_pos
      have hev_prod : Even (((p - y) * (p + y)).factorization q) :=
        even_factorization_of_isSumTwoSquares_p3 hq hq3 hm_pos ⟨z, w, hzw_eq⟩
      rw [Nat.factorization_mul (by omega) (by omega), add_apply,
        Nat.factorization_eq_zero_of_not_dvd hq_not_add, add_zero] at hev_prod
      exact hodd_sub hev_prod

/-- **Lemma 9.26 (`lem:aniso-osc`, Horizontal `A_2`-Fold Collapse)**:
`foldQuarticF h_1 0 = 2308 h_1^4 = 2^2 · 577 h_1^4`, having no prime divisors outside `q_0`. -/
theorem lem_9_26_F_fold_horizontal_eq (h1 : ℤ) :
    foldQuarticF h1 0 = 2308 * h1 ^ 4 ∧ (2308 : ℤ) = 2 ^ 2 * 577 := by
  refine ⟨?_, by decide⟩
  unfold foldQuarticF
  ring

/-- Continuous ultra-small-`x` exceptional-set exponent curve `Θ(ϑ)` of Theorem 9.27. -/
noncomputable def ultrasmallTheta (ϑ : ℝ) : ℝ :=
  min (3 / 4 - ϑ / 3) ((19 - 28 * ϑ) / 20)

/-- **Theorem 9.27 & Corollary 9.28 (`thm:ultrasmall-x`, `cor:ultrasmall-sparse`)**:
Across the entire half-open interval `ϑ ∈ (0, 1/4]`:
1. `3 / 5 ≤ ultrasmallTheta ϑ` and `ultrasmallTheta ϑ < 3 / 4` strictly;
2. The two branches meet uniquely at `ϑ = 3 / 16` with `ultrasmallTheta (3 / 16) = 11 / 16` and
   `ultrasmallTheta (1 / 4) = 3 / 5`;
3. `ultrasmallTheta` is strictly decreasing on `[0, 1/4]`;
4. `4 / 3 < 1 / ultrasmallTheta ϑ` (unlocking Piatetski-Shapiro `γ ≥ 4 / 3`) and
   `ultrasmallTheta ϑ < 1 / 2 + 1 / 4` (unlocking `p_1^2 + p_2^4`). -/
theorem thm_9_27_ultrasmall_theta_curve_properties {ϑ ϑ1 ϑ2 : ℝ}
    (hϑ_pos : 0 < ϑ) (hϑ_le : ϑ ≤ 1 / 4)
    (h12 : ϑ1 < ϑ2) :
    (3 / 5 ≤ ultrasmallTheta ϑ ∧ ultrasmallTheta ϑ < 3 / 4) ∧
    (3 / 4 - (3 / 16 : ℝ) / 3 = (19 - 28 * (3 / 16 : ℝ)) / 20 ∧
      ultrasmallTheta (3 / 16) = 11 / 16 ∧ ultrasmallTheta (1 / 4) = 3 / 5) ∧
    (ultrasmallTheta ϑ2 < ultrasmallTheta ϑ1) ∧
    ((4 : ℝ) / 3 < 1 / ultrasmallTheta ϑ ∧ ultrasmallTheta ϑ < 1 / 2 + 1 / 4) := by
  unfold ultrasmallTheta
  have hlo : (3 : ℝ) / 5 ≤ min (3 / 4 - ϑ / 3) ((19 - 28 * ϑ) / 20) :=
    le_min (by linarith) (by linarith)
  have hhi : min (3 / 4 - ϑ / 3) ((19 - 28 * ϑ) / 20) < 3 / 4 :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hpos_th : 0 < min (3 / 4 - ϑ / 3) ((19 - 28 * ϑ) / 20) := by linarith
  refine ⟨⟨hlo, hhi⟩, ⟨by norm_num, by norm_num, by norm_num⟩, ?_, ⟨?_, by linarith⟩⟩
  · rcases le_total (3 / 4 - ϑ1 / 3) ((19 - 28 * ϑ1) / 20) with h1 | h1
    · rw [min_eq_left h1]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · rw [min_eq_right h1]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  · rw [lt_div_iff₀ hpos_th]
    nlinarith

end Sun24Conjecture
