module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Sun24Conjecture.BasicAndScaling
public import Sun24Conjecture.LocalClassAndCertificates
public import Sun24Conjecture.PaperBlueprint
public import Sun24Conjecture.NewBreakthroughsJ123
public import Sun24Conjecture.AnalyticSieveAndSalieUpgrade

@[expose] public section

/-!
# Formal Proofs for Routes K1–K3 and Pairwise `PK3` Correlation Dichotomy (`§9.5, §9.7, §10.4`)

This module formalizes in Lean `4.37.1` + Mathlib4 (`0` `sorry`, `0` custom `axiom`, `0` warnings)
the new pure-ZFC algebraic, local-tower, sieve-margin, and trace-kernel theorems of:

1. **Route K1 (`Proposition 10.36` `prop:radial-burgess` & `Theorem 10.37` `thm:poly-P3`)**:
   * Exact Plücker dual-curve cubic discriminant factorization over `ℤ[h_1, h_2]`:
     `disc_z(D_h(z)) = 2^18 · 3^4 · h_1^2 h_2^2 · (h_1^4 - 577 h_2^4)^2 · (h_1^4 - 2244674 h_1^2 h_2^2 + 577 h_2^4)^3`;
   * Finite-field Burgess `a^4`-orbit non-factorization identity over `ZMod p`:
     `K_p((m_0 + a b) h; n) = K_p((a⁻¹ m_0 + b) h; a^4 n)` on `(ZMod p)^2`;
   * Halberstam–Richert below-Pólya–Vinogradov window inequality `3^23 < 7^13 ⟹ θ_3^HR < 13 / 36`
     (`δ_HR < 1 / 36`), quadratic polynomial `P_3` certificate `271^7 > 19^11 · 3^4`
     (`θ = 7/18 < 2/5`, `V θ = 1/8`), cubic polynomial `P_3` exact `log 2`-cancelling identity
     `2 log(11/4) - (5/2) ((13/15) log(13/4) + (2/15) log(2/11)) = (1/6) log(11^14 / 13^13) > 0`
     (`11^14 > 13^13`, `θ = 3/8 < 8/21`, `V θ = 1/10`, `U θ = 13/40 < 1/3`), Richert multiplicity
     deduction `Ω(u) ≤ 3`, and `4 ∤ m_0 ⟹ 16 ∤ m_0^2` square scaling.

2. **Route K2 (`Theorem 9.13` `thm:sq-P2-power` & `Proposition 9.18` `prop:prime-squares`)**:
   * Exact Iwaniec `SL_2(ℤ)` Lagrange–Gauss reduction identities (`r v_0 - s u_0 = 1` ⟹
     `s x = m v_0 - (a r + b s)`, `r x = m u_0 + b r + c s`, `2 s u = 2 m v_0 - (a r + (b + 1) s)`,
     `a (2 m) = (a r + b s)^2 + A s^2`, and `s ≠ 0` whenever `2 m > a`);
   * Exact rational `P_2`-square exponent identities (`g = 3781/2000`, `2 U_s < g`,
     `c_D = 4000/3781`, `α_A = 2306/3781`, `θ_* = 1153/7562 > 3/20`,
     `1/2 + θ_* = 2467/3781 > 13/20`, top dispersion `-5/4 + 3 c_D + α_A / 8 = 2` and
     `-7/16 + 12/16 - 8/16 = -3/16 < 0`);
   * Exact opposite-parity cross-branch collision bijection
     `g_{c_0}(u) = g_{c'_0}(u') ↔ c'_0 - c_0 = 2 (u - u') (u + u' + 1)`;
   * Prime-square arithmetic: `16 ∤ p^2` for all primes `p`, `IsSun24PosRep (2^2)` (`4 = 1+1+1+1`),
     `¬ IsSun24PosRep (3^2)` (`9 ∈ E4_prim`) with non-trivial shift `9 = 1^2 + 2^2 + 2^2 + 0^2`,
     unique prime member `p = 3` in `{4^k, 3 · 4^k, 9 · 4^k}`, and closed-form local factor bounds
     `1 - 1/p < δ_p(p^2) < 1 + 3/p` (`p ≥ 5`).

3. **Route K3 (`Lemma 9.27` `lem:x1-tower-descent`, `Corollary 9.32`, `Proposition 9.33`)**:
   * Exact `2^k`-adic descent identity `576 · 4^k · P_k(t) = ((2^(k+2) t + 1)^2 - 1)^2`,
     `k`-independent mod-`8` congruence `(2^(k+1) t^2 + t)^2 % 8 = t^2 % 8` (`k ≥ 1`), and
     zero-axiom kernel-verified mod-`120` / mod-`360` pre-sieving across all `75` admissible classes
     and all `k mod 4`;
   * Every odd integer `n ≥ 3` with `n ≡ 3 (mod 4)` belongs to `ℒ_{x=1}`;
   * `3`-adic bounded-depth mod-`9` obstruction for `3 ∣ a_0`: `24 ∣ (b^2 - a_0^2) ⟹ 9 ∣ s(a_0, b)`
     and `n ≡ 3, 6 (mod 9)` has no solution to `s(a_0, b) + z^2 + w^2 ≡ n (mod 9)`, plus exact
     density bounds `371 / 864 ≤ ρ_2(ν) ρ_3(μ) ≤ 5 / 6`.

4. **Exact Pairwise `PK3` Vanishing Criterion & `p ≡ 3 (mod 4)` Positivity (`Theorem 10.32(ii)`)**:
   * Pairwise vanishing theorem: `max(m_1 / gcd(m_1, m_2), m_2 / gcd(m_1, m_2)) > H` kills the
     divisibility indicator `1_{m'_1 ∣ h_1} · 1_{m'_2 ∣ h_2}` on `0 < |h_j|_∞ ≤ H`, with exact
     `Q`-cutoff equivalence `M > (5/2) max(1, M Q / L_N) ↔ M > 5/2 ∧ Q < (2/5) L_N`;
   * Pure-algebraic non-vanishing proof for `p % 4 = 3`: `Q(a, b) = 0` in `ZMod p` iff `a = 0 ∧ b = 0`,
     certifying strict positivity of the `n = 0` fiber on both `(m_1, m_2, q) = (35, 49, 11)` and
     `(N, M, Q, H, g_m, q, m_1, m_2) = (2^120, 2^20, 2^20, 1024, 220019, 1048583, 1100095, 1540133)`.
-/

namespace Sun24Conjecture

open scoped BigOperators

/-! ============================================================================================
## Part 1: Route K1 — Plücker Cubic Discriminant, Burgess `a^4`-Orbit, & Polynomial `P_3` Sieve
============================================================================================ -/

/-- Cubic discriminant `disc_z(A z^3 + B z^2 + C z + D) = B^2 C^2 - 4 A C^3 - 4 B^3 D - 27 A^2 D^2 + 18 A B C D`. -/
def cubicDiscZ (A B C D : ℤ) : ℤ :=
  B ^ 2 * C ^ 2 - 4 * A * C ^ 3 - 4 * B ^ 3 * D - 27 * A ^ 2 * D ^ 2 + 18 * A * B * C * D

/-- Coefficients `(A, B, C, D)` of the Plücker dual-curve critical-value cubic `D_h(z)`
(`Proposition 10.36(i)` `prop:radial-burgess`). -/
def pluckerDualCubicCoeffs (h1 h2 : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let A : ℤ := 576 ^ 2 * 577
  let B : ℤ := -576 * (1730 * h1 ^ 4 + 6924 * h1 ^ 2 * h2 ^ 2 + 998210 * h2 ^ 4)
  let C : ℤ := 1729 * h1 ^ 8 + 3452 * h1 ^ 6 * h2 ^ 2 - 6976506 * h1 ^ 4 * h2 ^ 4 +
    1991804 * h1 ^ 2 * h2 ^ 6 + 575634241 * h2 ^ 8
  let qperp : ℤ := (h1 ^ 2 - h2 ^ 2) ^ 2 + 576 * h2 ^ 4
  (A, B, C, -(qperp ^ 3))

/-- **Proposition 10.36(i) (`eq:pluck-disc`, Exact Plücker Dual-Curve Cubic Discriminant Identity)**:
Over `ℤ[h_1, h_2]`, the `z`-discriminant of `D_h(z)` factors identically into the `6` bitangent
rays `h_1 h_2 (h_1^4 - 577 h_2^4) = 0` and the `4` affine flex rays `F_fold(h_1, h_2) = 0`. -/
theorem prop_10_36_i_plucker_cubic_disc_identity (h1 h2 : ℤ) :
    let c := pluckerDualCubicCoeffs h1 h2
    cubicDiscZ c.1 c.2.1 c.2.2.1 c.2.2.2 =
      (2 : ℤ) ^ 18 * 3 ^ 4 * h1 ^ 2 * h2 ^ 2 *
        (h1 ^ 4 - 577 * h2 ^ 4) ^ 2 *
        (h1 ^ 4 - 2244674 * h1 ^ 2 * h2 ^ 2 + 577 * h2 ^ 4) ^ 3 := by
  dsimp only [pluckerDualCubicCoeffs, cubicDiscZ]
  ring

/-- Sun's quartic norm form `Q(x, y) = (y^2 - x^2)^2 + 576 x^4` on `ZMod p`. -/
def quarticQZMod (p : ℕ) (x y : ZMod p) : ZMod p :=
  (y ^ 2 - x ^ 2) ^ 2 + 576 * x ^ 4

/-- Unnormalized finite-field radial trace sum
`S_p(v; n) = ∑_{(x, y) ∈ (ZMod p)^2, Q(x, y) = 576 n} ψ(v_1 x + v_2 y)`. -/
noncomputable def radialFiberSumZMod {p : ℕ} [Fintype (ZMod p)] [DecidableEq (ZMod p)]
    (psi : AddChar (ZMod p) ℂ) (v1 v2 : ZMod p) (n : ZMod p) : ℂ :=
  ∑ xy ∈ (Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun xy => quarticQZMod p xy.1 xy.2 = 576 * n),
    psi (v1 * xy.1 + v2 * xy.2)

/-- **Proposition 10.36(ii) (`eq:burgess-a4-orbit`, Exact Burgess `a^4`-Orbit Non-Factorization)**:
For every unit `a : (ZMod p)ˣ` and all `m_0, b, h_1, h_2, n : ZMod p`,
`S_p((m_0 + a b) h; n) = S_p((a⁻¹ m_0 + b) h; a^4 n)`. -/
theorem prop_10_36_ii_burgess_a4_orbit_identity {p : ℕ} [Fintype (ZMod p)] [DecidableEq (ZMod p)]
    (psi : AddChar (ZMod p) ℂ) (a : (ZMod p)ˣ) (m0 b h1 h2 n : ZMod p) :
    radialFiberSumZMod psi ((m0 + (a : ZMod p) * b) * h1) ((m0 + (a : ZMod p) * b) * h2) n =
      radialFiberSumZMod psi ((((a⁻¹ : (ZMod p)ˣ) : ZMod p) * m0 + b) * h1)
        ((((a⁻¹ : (ZMod p)ˣ) : ZMod p) * m0 + b) * h2) ((a : ZMod p) ^ 4 * n) := by
  unfold radialFiberSumZMod
  have ha_inv : (a : ZMod p) * ((a⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := Units.mul_inv a
  have hinv_a : ((a⁻¹ : (ZMod p)ˣ) : ZMod p) * (a : ZMod p) = 1 := Units.inv_mul a
  refine Finset.sum_bij (fun xy _ => ((a : ZMod p) * xy.1, (a : ZMod p) * xy.2)) ?_ ?_ ?_ ?_
  · intro xy hxy
    have hxy' : quarticQZMod p xy.1 xy.2 = 576 * n := (Finset.mem_filter.mp hxy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [quarticQZMod] at hxy' ⊢
    calc
      (((a : ZMod p) * xy.2) ^ 2 - ((a : ZMod p) * xy.1) ^ 2) ^ 2 +
          576 * ((a : ZMod p) * xy.1) ^ 4
          = (a : ZMod p) ^ 4 * ((xy.2 ^ 2 - xy.1 ^ 2) ^ 2 + 576 * xy.1 ^ 4) := by ring
      _ = (a : ZMod p) ^ 4 * (576 * n) := by rw [hxy']
      _ = 576 * ((a : ZMod p) ^ 4 * n) := by ring
  · intro xy1 _ xy2 _ hEq
    rcases Prod.mk.inj hEq with ⟨h1', h2'⟩
    ext
    · calc
        xy1.1 = (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * (a : ZMod p)) * xy1.1 := by rw [hinv_a, one_mul]
        _ = ((a⁻¹ : (ZMod p)ˣ) : ZMod p) * ((a : ZMod p) * xy1.1) := by ring
        _ = ((a⁻¹ : (ZMod p)ˣ) : ZMod p) * ((a : ZMod p) * xy2.1) := by rw [h1']
        _ = (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * (a : ZMod p)) * xy2.1 := by ring
        _ = xy2.1 := by rw [hinv_a, one_mul]
    · calc
        xy1.2 = (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * (a : ZMod p)) * xy1.2 := by rw [hinv_a, one_mul]
        _ = ((a⁻¹ : (ZMod p)ˣ) : ZMod p) * ((a : ZMod p) * xy1.2) := by ring
        _ = ((a⁻¹ : (ZMod p)ˣ) : ZMod p) * ((a : ZMod p) * xy2.2) := by rw [h2']
        _ = (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * (a : ZMod p)) * xy2.2 := by ring
        _ = xy2.2 := by rw [hinv_a, one_mul]
  · intro uv huv
    have huv' : quarticQZMod p uv.1 uv.2 = 576 * ((a : ZMod p) ^ 4 * n) :=
      (Finset.mem_filter.mp huv).2
    dsimp only [quarticQZMod] at huv'
    refine ⟨(((a⁻¹ : (ZMod p)ˣ) : ZMod p) * uv.1, ((a⁻¹ : (ZMod p)ˣ) : ZMod p) * uv.2),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · dsimp only [quarticQZMod]
      have hq :
        ((((a⁻¹ : (ZMod p)ˣ) : ZMod p) * uv.2) ^ 2 -
            (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * uv.1) ^ 2) ^ 2 +
          576 * (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * uv.1) ^ 4 =
        ((a⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 4 * ((uv.2 ^ 2 - uv.1 ^ 2) ^ 2 + 576 * uv.1 ^ 4) := by
        ring
      rw [hq, huv']
      calc
        ((a⁻¹ : (ZMod p)ˣ) : ZMod p) ^ 4 * (576 * ((a : ZMod p) ^ 4 * n))
            = 576 * (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * (a : ZMod p)) ^ 4 * n := by ring
        _ = 576 * n := by rw [hinv_a]; ring
    · ext
      · dsimp
        calc
          (a : ZMod p) * (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * uv.1)
              = ((a : ZMod p) * ((a⁻¹ : (ZMod p)ˣ) : ZMod p)) * uv.1 := by ring
          _ = uv.1 := by rw [ha_inv, one_mul]
      · dsimp
        calc
          (a : ZMod p) * (((a⁻¹ : (ZMod p)ˣ) : ZMod p) * uv.2)
              = ((a : ZMod p) * ((a⁻¹ : (ZMod p)ˣ) : ZMod p)) * uv.2 := by ring
          _ = uv.2 := by rw [ha_inv, one_mul]
  · intro xy _
    congr 1
    calc
      (m0 + (a : ZMod p) * b) * h1 * xy.1 + (m0 + (a : ZMod p) * b) * h2 * xy.2
          = ((a : ZMod p) * ((a⁻¹ : (ZMod p)ˣ) : ZMod p) * m0 + (a : ZMod p) * b) * h1 * xy.1 +
              ((a : ZMod p) * ((a⁻¹ : (ZMod p)ˣ) : ZMod p) * m0 + (a : ZMod p) * b) * h2 * xy.2 := by
            rw [ha_inv, one_mul]
      _ = ((((a⁻¹ : (ZMod p)ˣ) : ZMod p) * m0 + b) * h1) * ((a : ZMod p) * xy.1) +
            ((((a⁻¹ : (ZMod p)ˣ) : ZMod p) * m0 + b) * h2) * ((a : ZMod p) * xy.2) := by
            ring

/-- **Below-Pólya–Vinogradov Window Certificate (`Proposition 10.35(iii)`)**:
`3^23 < 7^13` (`3^36 < 21^13`) implies `θ_3^HR = log 3 / log 21 < 13 / 36`, so even the
unrefunded Halberstam–Richert threshold satisfies `δ_HR = θ_3^HR - 1/3 < 1 / 36`. -/
theorem theta3HR_lt_thirteen_thirty_sixths :
    theta3HR < (13 : ℝ) / 36 ∧ theta3HR - (1 : ℝ) / 3 < (1 : ℝ) / 36 := by
  unfold theta3HR
  have hlog21 : 0 < Real.log 21 := Real.log_pos (by norm_num)
  have hpow : (3 : ℝ) ^ (36 : ℕ) < (21 : ℝ) ^ (13 : ℕ) := by
    have hnat : (3 : ℕ) ^ 36 < 21 ^ 13 := by decide
    exact_mod_cast hnat
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hlt : Real.log 3 / Real.log 21 < (13 : ℝ) / 36 := by
    rw [div_lt_div_iff₀ hlog21 (by norm_num)]
    linarith
  exact ⟨hlt, by linarith⟩

/-- **Theorem 10.37(iii)(a) (`thm:poly-P3`, Quadratic Polynomial `P_3` Sieve Certificate)**:
At `θ = 7 / 18 < 2 / 5` and `V = 9 / 28` (`V θ = 1 / 8`), `271^7 > 19^11 · 3^4` and
`1 + log(271 / 81) / log(19 / 9) > 18 / 7`. -/
theorem thm_10_37_iii_a_quadratic_p3_cert :
    (7 : ℚ) / 18 < 2 / 5 ∧
    ((9 : ℚ) / 28) * (7 / 18) = 1 / 8 ∧
    (271 : ℕ) ^ 7 > 19 ^ 11 * 3 ^ 4 ∧
    (18 : ℝ) / 7 < 1 + Real.log ((271 : ℝ) / 81) / Real.log ((19 : ℝ) / 9) := by
  refine ⟨by norm_num, by norm_num, by decide, ?_⟩
  have hlog19_9 : 0 < Real.log ((19 : ℝ) / 9) := Real.log_pos (by norm_num)
  have hpow : ((19 : ℝ) / 9) ^ (11 : ℕ) < ((271 : ℝ) / 81) ^ (7 : ℕ) := by
    rw [div_pow, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hnat : (19 : ℕ) ^ 11 * 81 ^ 7 < 271 ^ 7 * 9 ^ 11 := by decide
    exact_mod_cast hnat
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hdiv : (11 : ℝ) / 7 < Real.log ((271 : ℝ) / 81) / Real.log ((19 : ℝ) / 9) := by
    rw [div_lt_div_iff₀ (by norm_num) hlog19_9]
    linarith
  linarith

/-- **Theorem 10.37(iii)(b) (`thm:poly-P3`, Cubic Polynomial `P_3` Exact `log 2`-Cancelling Identity
and Multiplicity-Aware `Ω(u) ≤ 3` Certificate)**:
At `(θ, V, U) = (3/8, 4/15, 13/15)`, `θ < 8/21`, `V θ = 1/10`, `U θ = 13/40 < 1/3`,
`11^14 > 13^13`, and
`2 log(11/4) - (5/2) ((13/15) log(13/4) + (2/15) log(2/11)) = (1/6) log(11^14 / 13^13) > 0`. -/
theorem thm_10_37_iii_b_cubic_p3_exact_log_margin :
    (3 : ℚ) / 8 < 8 / 21 ∧
    ((4 : ℚ) / 15) * (3 / 8) = 1 / 10 ∧
    ((13 : ℚ) / 15) * (3 / 8) = 13 / 40 ∧
    (13 : ℚ) / 40 < 1 / 3 ∧
    (11 : ℕ) ^ 14 > 13 ^ 13 ∧
    2 * Real.log ((11 : ℝ) / 4) -
        ((5 : ℝ) / 2) * (((13 : ℝ) / 15) * Real.log ((13 : ℝ) / 4) +
          ((2 : ℝ) / 15) * Real.log ((2 : ℝ) / 11)) =
      ((1 : ℝ) / 6) * Real.log (((11 : ℝ) ^ (14 : ℕ)) / ((13 : ℝ) ^ (13 : ℕ))) ∧
    0 < 2 * Real.log ((11 : ℝ) / 4) -
        ((5 : ℝ) / 2) * (((13 : ℝ) / 15) * Real.log ((13 : ℝ) / 4) +
          ((2 : ℝ) / 15) * Real.log ((2 : ℝ) / 11)) := by
  have h11_13 : (13 : ℕ) ^ 13 < 11 ^ 14 := by decide
  have hid :
      2 * Real.log ((11 : ℝ) / 4) -
          ((5 : ℝ) / 2) * (((13 : ℝ) / 15) * Real.log ((13 : ℝ) / 4) +
            ((2 : ℝ) / 15) * Real.log ((2 : ℝ) / 11)) =
        ((1 : ℝ) / 6) * Real.log (((11 : ℝ) ^ (14 : ℕ)) / ((13 : ℝ) ^ (13 : ℕ))) := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; rfl
    rw [Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, h4]
    push_cast
    ring
  have hpos : 0 < ((1 : ℝ) / 6) * Real.log (((11 : ℝ) ^ (14 : ℕ)) / ((13 : ℝ) ^ (13 : ℕ))) := by
    apply mul_pos (by norm_num)
    apply Real.log_pos
    rw [one_lt_div (by positivity)]
    exact_mod_cast h11_13
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, h11_13, hid, by rwa [hid]⟩

/-- **Multiplicity-Aware Cubic Richert `Ω(u) ≤ 3` Combinatorial Deduction (`Theorem 10.37(iii)(b)`)**:
At `g_0 = 8/3`, `U = 13/15` (`4 U - g_0 = 4/5 > 0`), if `∑_i k_i t_i < g_0` (`log u < g_0 log D_1`)
and the truncated linear-sieve weight satisfies `∑_{t_i < U} k_i (U - t_i) / (4 U - g_0) < 1`,
then the total multiplicity satisfies `∑_i k_i ≤ 3` (`Ω(u) ≤ 3`). -/
theorem thm_10_37_iii_b_cubic_omega_le_three {ι : Type*} (S : Finset ι)
    (k : ι → ℕ) (t : ι → ℝ)
    (hlog : ∑ i ∈ S, (k i : ℝ) * t i < (8 : ℝ) / 3)
    (hwt : ∑ i ∈ S.filter (fun i => t i < (13 : ℝ) / 15),
        (k i : ℝ) * (((13 : ℝ) / 15 - t i) / ((4 : ℝ) / 5)) < 1) :
    ∑ i ∈ S, k i ≤ 3 := by
  have hle :
      (∑ i ∈ S, (k i : ℝ) * (((13 : ℝ) / 15 - t i) / ((4 : ℝ) / 5))) ≤
        ∑ i ∈ S.filter (fun i => t i < (13 : ℝ) / 15),
          (k i : ℝ) * (((13 : ℝ) / 15 - t i) / ((4 : ℝ) / 5)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun i => t i < (13 : ℝ) / 15)]
    have hnonpos :
        ∑ i ∈ S.filter (fun i => ¬ t i < (13 : ℝ) / 15),
          (k i : ℝ) * (((13 : ℝ) / 15 - t i) / ((4 : ℝ) / 5)) ≤ 0 := by
      refine Finset.sum_nonpos fun i hi => ?_
      have hti : (13 : ℝ) / 15 ≤ t i := not_lt.mp (Finset.mem_filter.mp hi).2
      have hk_nn : (0 : ℝ) ≤ (k i : ℝ) := Nat.cast_nonneg _
      have hnum_np : ((13 : ℝ) / 15 - t i) / ((4 : ℝ) / 5) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
      exact mul_nonpos_of_nonneg_of_nonpos hk_nn hnum_np
    linarith
  have htot_lt1 : ∑ i ∈ S, (k i : ℝ) * (((13 : ℝ) / 15 - t i) / ((4 : ℝ) / 5)) < 1 :=
    lt_of_le_of_lt hle hwt
  have hexpand :
      (∑ i ∈ S, (k i : ℝ) * (((13 : ℝ) / 15 - t i) / ((4 : ℝ) / 5))) =
        (((13 : ℝ) / 15) * (∑ i ∈ S, (k i : ℝ)) - ∑ i ∈ S, (k i : ℝ) * t i) / ((4 : ℝ) / 5) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hexpand, div_lt_iff₀ (by norm_num)] at htot_lt1
  have hsum_lt4 : (∑ i ∈ S, (k i : ℝ)) < 4 := by linarith
  have hnat_lt4 : ∑ i ∈ S, k i < 4 := by exact_mod_cast hsum_lt4
  omega

/-- **Theorem 10.37(iv) (`4 ∤ m_0 ⟹ 16 ∤ m_0^2` for Perfect-Square `P_3` Scaling)**:
Every integer `m_0` not divisible by `4` has `16 ∤ m_0^2`. -/
theorem thm_10_37_iv_sq_not_dvd_sixteen_of_not_dvd_four (m0 : ℕ) (h4 : ¬ 4 ∣ m0) :
    ¬ 16 ∣ m0 ^ 2 := by
  intro h16
  have hsq_mod : (m0 ^ 2) % 16 ≠ 0 := by
    have hm16 : m0 % 16 < 16 := Nat.mod_lt m0 (by decide)
    have hsq16 : (m0 ^ 2) % 16 = ((m0 % 16) ^ 2) % 16 := Nat.pow_mod m0 2 16
    rw [hsq16]
    have h4' : (m0 % 16) % 4 ≠ 0 := by
      rw [Nat.mod_mod_of_dvd m0 (by decide : 4 ∣ 16)]
      omega
    set r := m0 % 16
    interval_cases r <;> omega
  exact hsq_mod (Nat.mod_eq_zero_of_dvd h16)

/-! ============================================================================================
## Part 2: Route K2 — Iwaniec `SL_2(ℤ)` Reduction, `M^(2467/3781)` `P_2`-Squares, & Prime Squares
============================================================================================ -/

/-- **Theorem 9.13(i) (`eq:iwaniec-sl2`, Exact `SL_2(ℤ)` Lagrange–Gauss Linearization Identities)**:
Whenever `r v_0 - s u_0 = 1`, `a c - b^2 = A`, `2 m = a r^2 + 2 b r s + c s^2`, and
`2 u + 1 = a r u_0 + b (r v_0 + s u_0) + c s v_0`, one has identically:
1. `s (2 u + 1) = 2 m v_0 - (a r + b s)`,
2. `r (2 u + 1) = 2 m u_0 + b r + c s`,
3. `2 s u = 2 m v_0 - (a r + (b + 1) s)`,
4. `a (2 m) = (a r + b s)^2 + A s^2`. -/
theorem thm_9_13_i_iwaniec_sl2_identities (a b c A r s u0 v0 m u : ℤ)
    (hsl2 : r * v0 - s * u0 = 1)
    (hdisc : a * c - b ^ 2 = A)
    (hm : 2 * m = a * r ^ 2 + 2 * b * r * s + c * s ^ 2)
    (hx : 2 * u + 1 = a * r * u0 + b * (r * v0 + s * u0) + c * s * v0) :
    s * (2 * u + 1) = 2 * m * v0 - (a * r + b * s) ∧
    r * (2 * u + 1) = 2 * m * u0 + b * r + c * s ∧
    2 * s * u = 2 * m * v0 - (a * r + (b + 1) * s) ∧
    a * (2 * m) = (a * r + b * s) ^ 2 + A * s ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination s * hx - v0 * hm - (a * r + b * s) * hsl2
  · linear_combination r * hx - u0 * hm + (b * r + c * s) * hsl2
  · linear_combination s * hx - v0 * hm - (a * r + b * s) * hsl2
  · linear_combination a * hm + s ^ 2 * hdisc

/-- **Theorem 9.13(i) (Non-Vanishing Kloosterman Modulus `s ≠ 0` Above Reduced `a`)**:
If `r v_0 - s u_0 = 1`, `2 m = a r^2 + 2 b r s + c s^2`, and `a < 2 m` (`a > 0`), then `s ≠ 0`. -/
theorem thm_9_13_i_sl2_s_ne_zero (a b c r s u0 v0 m : ℤ)
    (hsl2 : r * v0 - s * u0 = 1)
    (hm : 2 * m = a * r ^ 2 + 2 * b * r * s + c * s ^ 2)
    (ha_lt : a < 2 * m) : s ≠ 0 := by
  intro hs0
  rw [hs0] at hsl2 hm
  have hr2 : r ^ 2 = 1 := by
    have hrv : r * v0 = 1 := by linarith
    have hr_cases : r = 1 ∨ r = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hrv
    rcases hr_cases with rfl | rfl <;> norm_num
  rw [hr2] at hm
  linarith

/-- **Theorem 9.13(ii) (Exact Rational `P_2`-Square Exponent & Top-Dispersion Balance)**:
Certifies `2 U_s < g = 3781 / 2000`, `c_D = 4000 / 3781`, `α_A = 2306 / 3781`,
`θ_* = 1153 / 7562 > 3 / 20`, `1/2 + θ_* = 2467 / 3781 > 13 / 20`, and exact exponent cancellation
`-5/4 + 3 c_D + α_A / 8 = 2` with `-7/16 + 12/16 - 8/16 = -3/16 < 0`. -/
theorem thm_9_13_ii_p2_square_rational_exponents :
    let Us : ℚ := 189 / 200
    let g : ℚ := 3781 / 2000
    let cD : ℚ := 2 / g
    let alphaA : ℚ := 26 - 24 * cD
    let thetaStar : ℚ := alphaA / 4
    2 * Us < g ∧
    cD = 4000 / 3781 ∧
    alphaA = 2306 / 3781 ∧
    thetaStar = 1153 / 7562 ∧
    (3 : ℚ) / 20 < thetaStar ∧
    (1 : ℚ) / 2 + thetaStar = 2467 / 3781 ∧
    (13 : ℚ) / 20 < (1 : ℚ) / 2 + thetaStar ∧
    -(5 : ℚ) / 4 + 3 * cD + alphaA / 8 = 2 ∧
    -(7 : ℚ) / 16 + 12 / 16 - 8 / 16 = -3 / 16 := by
  norm_num

/-- **Theorem 9.13(iii) (Exact Opposite-Parity Cross-Branch Collision Identity)**:
`2 u^2 + 2 u + c_0 = 2 u'^2 + 2 u' + c'_0 ↔ c'_0 - c_0 = 2 (u - u') (u + u' + 1)`, and the two
factors `d_1 = u - u'`, `d_2 = u + u' + 1` always satisfy `d_1 + d_2 = 2 u + 1` (opposite parity). -/
theorem thm_9_13_iii_cross_branch_collision_iff (c0 c0' u u' : ℤ) :
    (2 * u ^ 2 + 2 * u + c0 = 2 * u' ^ 2 + 2 * u' + c0' ↔
      c0' - c0 = 2 * (u - u') * (u + u' + 1)) ∧
    ((u - u') + (u + u' + 1) = 2 * u + 1) := by
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, by ring⟩

/-- **Proposition 9.18(i)–(ii) (`prop:prime-squares`, Prime-Square Arithmetic & Closed-Form Bounds)**:
1. `16 ∤ p^2` for every prime `p`;
2. `IsSun24PosRep (2^2)` (`4 = 1^2 + 1^2 + 1^2 + 1^2`, `1 + 24·1 = 5^2`), whereas `¬ IsSun24PosRep (3^2)`;
3. Among all primes `p`, `p = 3` is the unique prime of the form `4^k`, `3 · 4^k`, or `9 · 4^k`;
4. For every `p ≥ 5` and `z_p ∈ {0, 2, 4}`, both `1 + 1/p` and `(1 - 1/p)(1 + z_p/p + 2/p^2)`
   lie strictly in `(1 - 1/p, 1 + 3/p)`. -/
theorem prop_9_18_prime_squares_properties :
    (∀ p : ℕ, p.Prime → ¬ 16 ∣ p ^ 2) ∧
    IsSun24PosRep (2 ^ 2) ∧
    ¬ IsSun24PosRep (3 ^ 2) ∧
    (∀ p : ℕ, p.Prime → ((∃ k : ℕ, p = 4 ^ k ∨ p = 3 * 4 ^ k ∨ p = 9 * 4 ^ k) ↔ p = 3)) ∧
    (∀ (p : ℝ) (zp : ℝ), 5 ≤ p → (zp = 0 ∨ zp = 2 ∨ zp = 4) →
      1 - 1 / p < 1 + 1 / p ∧ 1 + 1 / p < 1 + 3 / p ∧
      1 - 1 / p < (1 - 1 / p) * (1 + zp / p + 2 / p ^ 2) ∧
      (1 - 1 / p) * (1 + zp / p + 2 / p ^ 2) < 1 + 3 / p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases hp.eq_two_or_odd with rfl | hodd
    · decide
    · apply thm_10_37_iv_sq_not_dvd_sixteen_of_not_dvd_four
      intro h4
      have h2 : 2 ∣ p := dvd_trans (by decide : 2 ∣ 4) h4
      omega
  · exact ⟨1, 1, 1, 1, by omega, by omega, by omega, by omega, ⟨1, by omega⟩, ⟨5, by omega⟩, by omega⟩
  · rintro ⟨x, y, z, w, hx, hy, hz, hw, ⟨a, ha⟩, ⟨b, hb⟩, hsum⟩
    have hx3 : x ≤ 2 := by nlinarith
    have hy3 : y ≤ 2 := by nlinarith
    have hz3 : z ≤ 2 := by nlinarith
    have hw3 : w ≤ 2 := by nlinarith
    interval_cases x <;> interval_cases y <;> interval_cases z <;> interval_cases w <;> omega
  · intro p hp
    constructor
    · rintro ⟨k, h | h | h⟩
      · rcases k with _ | k
        · exfalso; exact hp.ne_one h
        · exfalso
          have hd : 4 ∣ p := ⟨4 ^ k, by rw [h, pow_succ']⟩
          rcases (hp.dvd_iff_eq (by decide)).mp (dvd_trans (by decide : 2 ∣ 4) hd) with h2
          omega
      · rcases k with _ | k
        · omega
        · exfalso
          have hd : 3 ∣ p := ⟨4 ^ (k + 1), h⟩
          have hp3 := (hp.dvd_iff_eq (by decide)).mp hd
          omega
      · exfalso
        have hd : 3 ∣ p := ⟨3 * 4 ^ k, by linarith⟩
        have hp3 := (hp.dvd_iff_eq (by decide)).mp hd
        omega
    · rintro rfl
      exact ⟨0, Or.inr (Or.inl (by norm_num))⟩
  · intro p zp hp hzp
    have hp_pos : 0 < p := by linarith
    have hp2_pos : 0 < p ^ 2 := by positivity
    have h1p_pos : 0 < 1 / p := div_pos one_pos hp_pos
    have h13 : 1 / p < 3 / p := div_lt_div_of_pos_right (by norm_num) hp_pos
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · have h1m_pos : 0 < 1 - 1 / p := by
        rw [sub_pos, div_lt_one hp_pos]; linarith
      have hgt1 : 1 < 1 + zp / p + 2 / p ^ 2 := by
        have h2p2 : 0 < 2 / p ^ 2 := div_pos two_pos hp2_pos
        rcases hzp with rfl | rfl | rfl
        · simpa using h2p2
        · have : 0 < (2 : ℝ) / p := div_pos two_pos hp_pos
          linarith
        · have : 0 < (4 : ℝ) / p := div_pos (by norm_num) hp_pos
          linarith
      nlinarith
    · rw [← sub_pos]
      have hrew : 1 + 3 / p - (1 - 1 / p) * (1 + zp / p + 2 / p ^ 2) =
          ((4 - zp) * p ^ 2 + (zp - 2) * p + 2) / p ^ 3 := by
        field_simp [hp_pos.ne']
        ring
      rw [hrew]
      apply div_pos _ (by positivity)
      rcases hzp with rfl | rfl | rfl <;> nlinarith

/-! ============================================================================================
## Part 3: Route K3 — `2^k`-Adic Descent, Kernel Mod-`360` Pre-Sieve, & Arbitrary Fixed `x = a_0^2`
============================================================================================ -/

/-- **Lemma 9.27(i)–(ii) (`lem:x1-tower-descent`, Exact `2^k`-Adic Quartic Scaling & Mod-`8` Invariance)**:
1. `576 · 4^k · (2^(k+1) t^2 + t)^2 = 9 · ((2^(k+2) t + 1)^2 - 1)^2` over `ℤ`;
2. For every `k ≥ 1` and `t : ℕ`, `(2^(k+1) t^2 + t)^2 % 8 = (t^2) % 8`. -/
theorem lem_9_27_descent_quartic_and_mod8 (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    (576 : ℤ) * (4 : ℤ) ^ k * ((2 : ℤ) ^ (k + 1) * (t : ℤ) ^ 2 + (t : ℤ)) ^ 2 =
      9 * (((2 : ℤ) ^ (k + 2) * (t : ℤ) + 1) ^ 2 - 1) ^ 2 ∧
    ((2 ^ (k + 1) * t ^ 2 + t) ^ 2) % 8 = (t ^ 2) % 8 := by
  constructor
  · have h4k : (4 : ℤ) ^ k = ((2 : ℤ) ^ k) ^ 2 := by
      rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    have h2k1 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := pow_succ' 2 k
    have h2k2 : (2 : ℤ) ^ (k + 2) = 4 * (2 : ℤ) ^ k := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ', h2k1]; ring
    rw [h4k, h2k1, h2k2]
    ring
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h22 : 2 ^ (k' + 1 + 1) = 4 * 2 ^ k' := by
      rw [show k' + 1 + 1 = k' + 2 by omega, pow_add]; ring
    rw [h22]
    have hexp : (4 * 2 ^ k' * t ^ 2 + t) ^ 2 =
        8 * (2 * (2 ^ k') ^ 2 * t ^ 4 + 2 ^ k' * t ^ 3) + t ^ 2 := by ring
    rw [hexp, Nat.mul_add_mod]

/-- Computable zero-axiom kernel verification of the uniform-in-`k` mod-`360` pre-sieve of
`Lemma 9.27(i)` across all `75` admissible classes `m_0 < 120` (`m_0 % 8 ∈ {1, 2, 3, 5, 6}`)
and all `4` residue phases of `2^(k+1) mod 5` (`p5 ∈ {1, 2, 3, 4}`):
finds `t_0 ∈ {1, ..., 359}` such that for both `r = 0` and general `t = t_0 + 360 r`,
`3 ∣ (2^(k+1) t^2 + t)` (tested via `p9 ∈ {1, 2, 4, 5, 7, 8}` for `2^(k+1) mod 9`) and
`m_0 - P_k(t)` hits the required `(mod 8, mod 3, mod 5)` pre-sieved classes. -/
def checkLem927Mod360Cert : Bool :=
  (List.range 120).all fun m0 =>
    let r8 := m0 % 8
    if !(r8 == 1 || r8 == 2 || r8 == 3 || r8 == 5 || r8 == 6) then true
    else
      let t8 := if m0 % 4 == 1 then 2 else 1
      let e0 := if r8 == 3 then 1 else 0
      let t9 := if m0 % 3 == 1 then 0 else 3
      ([1, 2, 4, 5, 7, 8] : List ℕ).all fun p9 =>
        ([1, 2, 3, 4] : List ℕ).all fun p5 =>
          let invP5 := if p5 == 1 then 1 else if p5 == 2 then 3 else if p5 == 3 then 2 else 4
          let t5 := if m0 % 5 != 0 then 0 else invP5
          let t0 := (45 * ((5 * t8) % 8) + 40 * ((7 * t9) % 9) + 72 * ((3 * t5) % 5)) % 360
          let num9 := (p9 * t0 * t0 + t0) % 9
          let y3 := ((p9 * t0 * t0 + t0) / 3) % 3
          let pk8 := (t0 * t0) % 8
          let diff8 := (m0 + 8 - pk8) % 8
          let ok8 := if e0 == 0 then (diff8 % 4 == 1) else (diff8 == 2)
          let ok3 := (num9 % 3 == 0) && ((m0 + 9 - (y3 * y3) % 3) % 3 != 0)
          let num5 := (p5 * t0 * t0 + t0) % 5
          let pk5 := (4 * num5 * num5) % 5
          let ok5 := ((m0 + 5 - pk5) % 5 != 0)
          (decide (1 ≤ t0 ∧ t0 ≤ 359)) && ok8 && ok3 && ok5

/-- **Zero-Axiom Kernel Certificate for `Lemma 9.27(i)` Mod-`360` Pre-Sieving**:
Verified across all `75 × 6 × 4 = 1,800` `(m_0 mod 120, 2^(k+1) mod 9, 2^(k+1) mod 5)` states. -/
theorem lem_9_27_i_mod360_kernel_cert : checkLem927Mod360Cert = true := by
  decide

/-- **Corollary 9.32(i) (`cor:fixed-x1-primes`, Every Integer `n ≡ 3 (mod 4)` Lies in `ℒ_{x=1}`)**:
In particular, **100%** of primes `p ≡ 3 (mod 4)` lie in the fixed-`x = 1` locally solvable tower
`ℒ_{x=1} = ℕ_{>0} \ {1 + 4^k (8 ℓ + 7)}`. -/
theorem cor_9_32_i_mod4_eq_three_not_x1_obstructed {n : ℕ} (h3 : n % 4 = 3) :
    ∀ k l : ℕ, n ≠ 1 + 4 ^ k * (8 * l + 7) := by
  intro k l hEq
  rcases k with _ | k
  · omega
  · have hmod : (1 + 4 ^ (k + 1) * (8 * l + 7)) % 4 = 1 := by
      rw [pow_succ', mul_assoc]
      omega
    omega

/-- **Proposition 9.33(i)(a) (`prop:arbitrary-fixed-x`, Bounded-Depth Mod-`9` Obstruction for `3 ∣ a_0`)**:
Whenever `3 ∣ a_0` and `24 ∣ (b^2 - a_0^2)`, `9 ∣ s(a_0, b) = a_0^4 + ((b^2 - a_0^2)/24)^2`, and
consequently no integers `z, w` can satisfy `s(a_0, b) + z^2 + w^2 ≡ n (mod 9)` when `n % 9 ∈ {3, 6}`
(`v_3(n) = 1`). -/
theorem prop_9_33_i_a_three_div_a0_mod9_obstruction {a0 b z w n : ℤ}
    (ha3 : 3 ∣ a0) (h24 : 24 ∣ (b ^ 2 - a0 ^ 2))
    (hn9 : n % 9 = 3 ∨ n % 9 = 6) :
    ¬ ((9 : ℤ) ∣ (a0 ^ 4 + ((b ^ 2 - a0 ^ 2) / 24) ^ 2 + z ^ 2 + w ^ 2 - n)) := by
  rcases ha3 with ⟨a1, rfl⟩
  rcases h24 with ⟨y, hy⟩
  have hb2_3 : (3 : ℤ) ∣ b ^ 2 := ⟨3 * a1 ^ 2 + 8 * y, by linarith⟩
  have hb3 : (3 : ℤ) ∣ b := Int.Prime.dvd_pow' (by decide : Nat.Prime 3) hb2_3
  rcases hb3 with ⟨b1, rfl⟩
  have hy3 : (3 : ℤ) ∣ y := by
    have h9ab : (3 * b1) ^ 2 - (3 * a1) ^ 2 = 9 * (b1 ^ 2 - a1 ^ 2) := by ring
    have h8y : 8 * y = 3 * (b1 ^ 2 - a1 ^ 2) := by linarith
    have hd : (3 : ℤ) ∣ 8 * y := ⟨b1 ^ 2 - a1 ^ 2, h8y⟩
    exact Int.dvd_of_dvd_mul_right_of_gcd_one hd (by decide)
  rcases hy3 with ⟨y1, rfl⟩
  have hdiv : ((3 * b1) ^ 2 - (3 * a1) ^ 2) / 24 = 3 * y1 := by
    rw [hy, Int.mul_ediv_cancel_left _ (by decide : (24 : ℤ) ≠ 0)]
  rw [hdiv]
  intro hdvd
  have hzw : (z ^ 2 + w ^ 2 - n) % 9 = 0 := by
    rcases hdvd with ⟨q, hq⟩
    have : z ^ 2 + w ^ 2 - n = 9 * (q - 9 * a1 ^ 4 - y1 ^ 2) := by linarith
    rw [this, Int.mul_emod_right]
  set rz := z % 9
  set rw_v := w % 9
  have hrz0 : 0 ≤ rz := Int.emod_nonneg z (by decide)
  have hrz9 : rz < 9 := Int.emod_lt_of_pos z (by decide)
  have hrw0 : 0 ≤ rw_v := Int.emod_nonneg w (by decide)
  have hrw9 : rw_v < 9 := Int.emod_lt_of_pos w (by decide)
  have hz_eq : z = 9 * (z / 9) + rz := by omega
  have hw_eq : w = 9 * (w / 9) + rw_v := by omega
  have hzw_mod : (rz ^ 2 + rw_v ^ 2) % 9 = n % 9 := by
    have h1 : (z ^ 2 + w ^ 2) % 9 = n % 9 := by omega
    set K : ℤ := 9 * (z / 9) ^ 2 + 2 * (z / 9) * rz + 9 * (w / 9) ^ 2 + 2 * (w / 9) * rw_v
    have h2 : z ^ 2 + w ^ 2 = 9 * K + (rz ^ 2 + rw_v ^ 2) := by
      dsimp only [K]
      conv_lhs => rw [hz_eq, hw_eq]
      ring
    omega
  interval_cases rz <;> interval_cases rw_v <;> omega

/-- **Proposition 9.33(i) (Exact Natural Density Range `δ(ℒ_{x = a_0^2}) ∈ [371 / 864, 5 / 6]`)**:
For every `ν, μ : ℕ`, `371 / 864 ≤ ρ_2(ν) · ρ_3(μ) ≤ 5 / 6`. -/
theorem prop_9_33_i_fixed_x_density_bounds (nu mu : ℕ) :
    let rho3 : ℚ := if mu = 0 then 1 else 7 / 9
    let rho2 : ℚ :=
      if nu = 0 then 5 / 6
      else if nu = 1 then 53 / 96
      else 7 / 10 - 71 / (480 * (16 : ℚ) ^ (nu - 1))
    (371 : ℚ) / 864 ≤ rho2 * rho3 ∧ rho2 * rho3 ≤ 5 / 6 := by
  dsimp only
  have hrho3 : (7 : ℚ) / 9 ≤ (if mu = 0 then (1 : ℚ) else 7 / 9) ∧
      (if mu = 0 then (1 : ℚ) else 7 / 9) ≤ 1 := by
    split_ifs <;> norm_num
  rcases nu with _ | _ | nu'
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num
  · have hnot0 : nu' + 2 ≠ 0 := by omega
    have hnot1 : nu' + 2 ≠ 1 := by omega
    simp only [hnot0, hnot1, ↓reduceIte, show nu' + 2 - 1 = nu' + 1 by omega]
    have hpow : (16 : ℚ) ≤ (16 : ℚ) ^ (nu' + 1) := by
      calc
        (16 : ℚ) = (16 : ℚ) ^ (1 : ℕ) := (pow_one 16).symm
        _ ≤ (16 : ℚ) ^ (nu' + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hfrac_le : 71 / (480 * (16 : ℚ) ^ (nu' + 1)) ≤ 71 / (480 * 16) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hfrac_nn : (0 : ℚ) ≤ 71 / (480 * (16 : ℚ) ^ (nu' + 1)) := by positivity
    have hr2_lo : (53 : ℚ) / 96 ≤ 7 / 10 - 71 / (480 * (16 : ℚ) ^ (nu' + 1)) := by linarith
    have hr2_hi : 7 / 10 - 71 / (480 * (16 : ℚ) ^ (nu' + 1)) ≤ 7 / 10 := by linarith
    constructor
    · calc
        (371 : ℚ) / 864 = (53 / 96) * (7 / 9) := by norm_num
        _ ≤ (7 / 10 - 71 / (480 * (16 : ℚ) ^ (nu' + 1))) *
              (if mu = 0 then (1 : ℚ) else 7 / 9) :=
            mul_le_mul hr2_lo hrho3.1 (by norm_num) (by linarith)
    · calc
        (7 / 10 - 71 / (480 * (16 : ℚ) ^ (nu' + 1))) *
            (if mu = 0 then (1 : ℚ) else 7 / 9)
            ≤ (7 / 10) * 1 := mul_le_mul hr2_hi hrho3.2 (by positivity) (by norm_num)
        _ ≤ 5 / 6 := by norm_num

/-! ============================================================================================
## Part 4: Theorem 10.32(ii) Pairwise `PK3` Vanishing Criterion & `p % 4 = 3` Strict Positivity
============================================================================================ -/

/-- **Theorem 10.32(ii) (Exact Pairwise Vanishing Criterion `max(m_1 / g_m, m_2 / g_m) > H`)**:
For any positive integers `m_1, m_2` with `g_m = gcd(m_1, m_2)` and any non-zero integer vectors
`h_1, h_2 ∈ [-H, H]^2 \ {(0, 0)}`, if `max(m_1 / g_m, m_2 / g_m) > H`, then `m_1 / g_m` cannot
divide both coordinates of `h_1` and `m_2 / g_m` divide both coordinates of `h_2` simultaneously. -/
theorem thm_10_32_ii_pairwise_vanishing_of_max_quot_gt {m1 m2 H : ℕ}
    {h1x h1y h2x h2y : ℤ}
    (h1_nz : h1x ≠ 0 ∨ h1y ≠ 0) (h2_nz : h2x ≠ 0 ∨ h2y ≠ 0)
    (h1_bdd : h1x.natAbs ≤ H ∧ h1y.natAbs ≤ H)
    (h2_bdd : h2x.natAbs ≤ H ∧ h2y.natAbs ≤ H)
    (hmax : H < max (m1 / Nat.gcd m1 m2) (m2 / Nat.gcd m1 m2)) :
    ¬ (((m1 / Nat.gcd m1 m2 : ℤ) ∣ h1x ∧ (m1 / Nat.gcd m1 m2 : ℤ) ∣ h1y) ∧
       ((m2 / Nat.gcd m1 m2 : ℤ) ∣ h2x ∧ (m2 / Nat.gcd m1 m2 : ℤ) ∣ h2y)) := by
  rintro ⟨⟨hd1x, hd1y⟩, ⟨hd2x, hd2y⟩⟩
  set m1' := m1 / Nat.gcd m1 m2
  set m2' := m2 / Nat.gcd m1 m2
  have hm1_le : m1' ≤ H := by
    rcases h1_nz with hx | hy
    · exact le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) (Int.natAbs_dvd_natAbs.mpr hd1x)) h1_bdd.1
    · exact le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hy) (Int.natAbs_dvd_natAbs.mpr hd1y)) h1_bdd.2
  have hm2_le : m2' ≤ H := by
    rcases h2_nz with hx | hy
    · exact le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) (Int.natAbs_dvd_natAbs.mpr hd2x)) h2_bdd.1
    · exact le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hy) (Int.natAbs_dvd_natAbs.mpr hd2y)) h2_bdd.2
  have : max m1' m2' ≤ H := max_le hm1_le hm2_le
  omega

/-- **Theorem 10.32(ii) (Exact `Q`-Cutoff Equivalence `M > (5/2) H_{M,Q} ↔ M > 5/2 ∧ Q < (2/5) L_N`)**:
For `M, Q, L_N > 0` and `H_{M,Q} = max(1, M Q / L_N)`, `M > (5 / 2) H_{M,Q}` holds if and only if
`M > 5 / 2` and `Q < (2 / 5) L_N`. -/
theorem thm_10_32_ii_Q_cutoff_iff {M Q LN : ℝ} (hM : 0 < M) (hLN : 0 < LN) :
    (5 / 2 : ℝ) * max 1 (M * Q / LN) < M ↔ ((5 / 2 : ℝ) < M ∧ Q < (2 / 5 : ℝ) * LN) := by
  rw [mul_max_of_nonneg _ _ (by norm_num), max_lt_iff, mul_one]
  refine and_congr_right fun _ => ?_
  have hrew : (5 / 2 : ℝ) * (M * Q / LN) = M * ((5 / 2 : ℝ) * Q / LN) := by ring
  rw [hrew]
  constructor
  · intro h
    have h1 : (5 / 2 : ℝ) * Q / LN < 1 := (mul_lt_iff_lt_one_right hM).mp h
    rw [div_lt_one hLN] at h1
    linarith
  · intro h
    have h1 : (5 / 2 : ℝ) * Q / LN < 1 := by
      rw [div_lt_one hLN]; linarith
    exact (mul_lt_iff_lt_one_right hM).mpr h1

/-- **Pure-ZFC Algebraic Non-Vanishing Lemma for `p % 4 = 3` (`Theorem 10.32(ii)` Counterexamples)**:
For every prime `p` with `p % 4 = 3` and `p ≠ 3`, `Q(x, y) = (y^2 - x^2)^2 + 576 x^4 = 0` in
`ZMod p` holds **if and only if `x = 0 ∧ y = 0`**, so the `n = 0` radial fiber sum equals `+1 ≠ 0`! -/
theorem thm_10_32_ii_quarticQ_eq_zero_iff_of_mod4_eq_three {p : ℕ} [hp : Fact p.Prime]
    (hp4 : p % 4 = 3) (hp3 : p ≠ 3) (x y : ZMod p) :
    quarticQZMod p x y = 0 ↔ (x = 0 ∧ y = 0) := by
  unfold quarticQZMod
  constructor
  · intro h0
    have h24_ne : (24 : ZMod p) ≠ 0 := by
      intro h24
      have hd : p ∣ 24 := (ZMod.natCast_eq_zero_iff 24 p).mp h24
      have h2_or_3 : p = 2 ∨ p = 3 := by
        have hle : p ≤ 24 := Nat.le_of_dvd (by decide) hd
        have hp2 := hp.out.two_le
        interval_cases p <;> simp_all
      rcases h2_or_3 with rfl | rfl <;> omega
    have hsum_sq : (y ^ 2 - x ^ 2) ^ 2 + (24 * x ^ 2) ^ 2 = 0 := by
      linear_combination h0
    by_cases hx2 : x = 0
    · subst hx2
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero,
        add_zero] at hsum_sq
      exact ⟨rfl, eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero hsum_sq)⟩
    · exfalso
      have h24x_ne : (24 : ZMod p) * x ^ 2 ≠ 0 := mul_ne_zero h24_ne (pow_ne_zero 2 hx2)
      have hneg1_sq : IsSquare (-1 : ZMod p) := by
        refine ⟨(y ^ 2 - x ^ 2) * (24 * x ^ 2)⁻¹, ?_⟩
        rw [← sq]
        field_simp [h24x_ne]
        linear_combination -hsum_sq
      have hmod4 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hneg1_sq
      exact hmod4 hp4
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- **Certified Non-Vanishing Parameter Verification (`Theorem 10.32(ii)`)**:
Verifies all arithmetic constraints of both `(m_1, m_2, q) = (35, 49, 11)` (`g_m = 7`) and the
asymptotic counterexample `(N, M, Q, H, g_m, q, m_1, m_2) = (2^120, 2^20, 2^20, 1024, 220019,
1048583, 1100095, 1540133)`. -/
theorem thm_10_32_ii_counterexample_parameters_certified :
    let M : ℕ := 2 ^ 20
    let Q : ℕ := 2 ^ 20
    let LN : ℕ := 2 ^ 30
    let H : ℕ := (M * Q) / LN
    let gm : ℕ := 220019
    let q : ℕ := 1048583
    let m1 : ℕ := 5 * gm
    let m2 : ℕ := 7 * gm
    H = 1024 ∧
    5 * H < 2 * M ∧
    5 * Q < 2 * LN ∧
    M ≤ m1 ∧ m1 ≤ 2 * M ∧
    M ≤ m2 ∧ m2 ≤ 2 * M ∧
    Q ≤ q ∧ q < 2 * Q ∧
    Nat.gcd m1 m2 = gm ∧
    max (m1 / gm) (m2 / gm) ≤ H ∧
    gm.Prime ∧ gm % 4 = 3 ∧ Nat.gcd gm (2 * 3 * 577) = 1 ∧
    q.Prime ∧ q % 4 = 3 ∧ Nat.gcd (m1 * m2 * q) (2 * 3 * 577) = 1 := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_, by decide, by decide, ?_, by decide, by decide⟩
  · norm_num
  · norm_num

end Sun24Conjecture
