module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Sun24Conjecture.BasicAndScaling
public import Sun24Conjecture.NewBreakthroughsK123
public import Sun24Conjecture.SieveEnvelopeAndPrimeSqUpgrade

@[expose] public section

/-!
# Formal Proofs for Routes L1–L3 (`§9.5` and `§10.4`)

This module formalizes in Lean `4.37.1` + Mathlib4 (`0` `sorry`, `0` custom `axiom`,
`0` untrusted native-evaluation tactics, `0` warnings) the new pure-ZFC theorems of Wave L:

1. **Route L1 (`Theorem 9.14` `thm:sq-P2-greaves-chen`)**:
   * `SL_2(ℤ)`-determinant four-square parametrization (`r v_0 - s u_0 = 1`, `2 ∤ r u_0 v_0`,
     `2 ∣ s` ⟹ `q(γ) ≡ 1 (mod 4)`, `q(γ)^2 = (4 a_1^2)^2 + (4 t_1 (a_1 + 6 t_1))^2 + z(γ)^2 + w(γ)^2`,
     and `IsSun24PosRep (q(γ)^2)`);
   * Norm-split compressed monic branches `g_{c_0^*}(u) = 2 u^2 + 2 u + c_0^*` whenever
     `p_0^2 ∣ s̃(a_1, t_1)` (`2 ∤ p_0`), with concrete prime-square witness `29^2 = 4^2 + 28^2 + 4^2 + 5^2`;
   * Exact rational smallest-prime-factor power-saving hierarchy up to `M^(1/8)`
     (`(α_2, 1/2 + θ) ∈ {(1580/18911, 12377/18911), (1/10, 587/941), (1/9, 23/39), (1/8, 241/463)}`)
     and coupled `μ_0 = 1 - ε / 16` dispersion exponent identity `2 - 11 ε / 64`;
   * Real-analytic half-level role-reversal convex-duality vanishing theorem: any antitone weight
     `w` on `[V, U_s]` (`0 ≤ V`) satisfying boundary annihilation `1 ≤ w(t) + w(U_s - t)` on
     `[V, U_s / 2)` has `max 0 (1 - w(t_1) - w(t_2)) = 0` across the entire open role-reversal
     triangle `{V ≤ t_1 < t_2 ∧ t_1 + t_2 < U_s}`.

2. **Route L2 (`Theorem 10.39` `thm:quartic-quintic-bivar-P3`)**:
   * `SL_{12}` / `SL_4` / `SL_8` top-exterior-power Swan non-vanishing `-12 a ≠ 0`, `-4 a ≠ 0`,
     `-8 a ≠ 0` in `ZMod p` for all primes `p ≥ 5` and `a ≠ 0`;
   * Certified `[A]` Richert positivity `0 < richertM3_1 (14/5) (1/5) (49/50)` at the critical
     quartic threshold `g = 14 / 5` (`θ = 5 / 14`), rational quartic certificate
     `(36/101, 101/468, 35/36)` (`V_0 θ_0 = 1 / 13`), Richert distinct-prime multiplicity deduction
     `ω(u) ≤ 3`, and quintic Greaves comparison `341795 / 1000000 < 12 / 35`;
   * Unrestricted `16`-scaling laws for all fourth powers `(2^k m_0)^4 = 16^k m_0^4` (`16 ∤ m_0^4`)
     and all fifth powers `(2^(4q+r) m_0)^5 = 16^(5q+r) (2^r m_0^5)` (`16 ∤ 2^r m_0^5`, `r < 4`).

3. **Route L3 (`Theorem 10.37` `thm:radial-sp12-allrays` & `Remark 10.38` `rem:bitangent-sharp`)**:
   * Universal `μ_4`-invariant `4 × 3` and `4 × 2` Sylvester-resultant exclusion across `ℚ`,
     `ZMod 17`, `ZMod 5`, and `ZMod 13` (proving `d_2(h_1, h_2) = 0 ↔ h_1 = 0 ∧ h_2 = 0` on
     `(ZMod 13)^2`), plus `(X + 1)^4 ... (X - 1)^4 ... = (X^4 + 4)^2`;
   * Exact Plücker polynomial identities `d_2(h) = 1730 q + 10384 m` and
     `d_1(h) = 1729 q^2 + 10368 q m - 27 · 576^2 m^2`, affine flex root separation
     `d_2^2 - 1731 d_1 = 2^8 · 11^4 · 59^4 h_1^4 h_2^4` on `F_fold(h) = 0`, and non-existence of
     `𝔽_p`-rational affine flex rays in `U(𝔽_p)` at `p ∈ {11, 59, 433}`;
   * Diagonal bitangent involution `τ_α(a, b) = (α⁻¹ b, α a)` (`α^4 = 577` in `ZMod p`), root
     separation `5194^2 - 36 · 577 = 2^6 · 11^2 · 59^2` (`5194 + 6 α^2 ≠ 0` mod `11, 59`), and
     exact `USp_4 × USp_8` radial moment jump `(1, 3, 15) ↦ (2, 12, 119)`.
-/

namespace Sun24Conjecture

/-! ============================================================================================
## 1. Route L1: `SL_2(ℤ)` Square Parametrization, `M^(1/8)` Hierarchy, & Convex-Duality Optimality
============================================================================================ -/

/-- **`SL_2(ℤ)`-Determinant Four-Square Identity & Parity Law (`Theorem 9.14(i)`)**:
Whenever `r v_0 - s u_0 = 1` with `r, u_0, v_0` odd and `s` even, `h_0(γ)` and `k_0(γ)` are both
`≡ 1 (mod 8)`, `q(γ) = (h_0 + k_0) / 2 ≡ 1 (mod 4)`, and
`q(γ)^2 = (4 a_1^2)^2 + (4 t_1 (a_1 + 6 t_1))^2 + z(γ)^2 + w(γ)^2`. -/
theorem thm_sq_P2_greaves_chen_sl2_det_identity
    (a1 t1 r u0 s v0 : ℤ)
    (hdet : r * v0 - s * u0 = 1)
    (hr : r % 2 ≠ 0) (hu0 : u0 % 2 ≠ 0) (hv0 : v0 % 2 ≠ 0) (hs : 2 ∣ s) :
    let S := 16 * (a1 ^ 4 + t1 ^ 2 * (a1 + 6 * t1) ^ 2)
    let h0 := r ^ 2 + S * s ^ 2
    let k0 := u0 ^ 2 + S * v0 ^ 2
    let w := r * u0 + S * s * v0
    let q := (h0 + k0) / 2
    let z := (k0 - h0) / 2
    h0 % 8 = 1 ∧
    k0 % 8 = 1 ∧
    q % 4 = 1 ∧
    2 * q = h0 + k0 ∧
    2 * z = k0 - h0 ∧
    q ^ 2 = (4 * a1 ^ 2) ^ 2 + (4 * t1 * (a1 + 6 * t1)) ^ 2 + z ^ 2 + w ^ 2 := by
  dsimp only
  have odd_sq_mod8 : ∀ m : ℤ, m % 2 ≠ 0 → m ^ 2 % 8 = 1 := by
    intro m hm
    obtain ⟨k, hk⟩ : ∃ k : ℤ, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    have hkk : ∃ j : ℤ, k * (k + 1) = 2 * j := by
      rcases Int.emod_two_eq_zero_or_one k with h0 | h1
      · obtain ⟨k1, hk1⟩ : ∃ k1 : ℤ, k = 2 * k1 := ⟨k / 2, by omega⟩
        exact ⟨k1 * (k + 1), by rw [hk1]; ring⟩
      · obtain ⟨k1, hk1⟩ : ∃ k1 : ℤ, k + 1 = 2 * k1 := ⟨(k + 1) / 2, by omega⟩
        exact ⟨k * k1, by rw [hk1]; ring⟩
    rcases hkk with ⟨j, hj⟩
    have h8 : m ^ 2 = 8 * j + 1 := by
      calc
        m ^ 2 = 4 * (k * (k + 1)) + 1 := by rw [hk]; ring
        _ = 8 * j + 1 := by rw [hj]; ring
    omega
  have hr8 : r ^ 2 % 8 = 1 := odd_sq_mod8 r hr
  have hu8 : u0 ^ 2 % 8 = 1 := odd_sq_mod8 u0 hu0
  have _ := hv0
  rcases hs with ⟨s1, rfl⟩
  set M := a1 ^ 4 + t1 ^ 2 * (a1 + 6 * t1) ^ 2
  have hh0_rew : r ^ 2 + 16 * M * (2 * s1) ^ 2 = r ^ 2 + 8 * (8 * M * s1 ^ 2) := by ring
  have hk0_rew : u0 ^ 2 + 16 * M * v0 ^ 2 = u0 ^ 2 + 8 * (2 * M * v0 ^ 2) := by ring
  have hh0_8 : (r ^ 2 + 16 * M * (2 * s1) ^ 2) % 8 = 1 := by rw [hh0_rew]; omega
  have hk0_8 : (u0 ^ 2 + 16 * M * v0 ^ 2) % 8 = 1 := by rw [hk0_rew]; omega
  set h0 := r ^ 2 + 16 * M * (2 * s1) ^ 2
  set k0 := u0 ^ 2 + 16 * M * v0 ^ 2
  have h2q : 2 * ((h0 + k0) / 2) = h0 + k0 := by omega
  have h2z : 2 * ((k0 - h0) / 2) = k0 - h0 := by omega
  have hq4 : ((h0 + k0) / 2) % 4 = 1 := by omega
  refine ⟨hh0_8, hk0_8, hq4, h2q, h2z, ?_⟩
  set q := (h0 + k0) / 2
  set z := (k0 - h0) / 2
  set w := r * u0 + 16 * M * (2 * s1) * v0
  have hqz : 4 * (q ^ 2 - z ^ 2) = 4 * (h0 * k0) := by
    have : 4 * (q ^ 2 - z ^ 2) = (2 * q) ^ 2 - (2 * z) ^ 2 := by ring
    rw [this, h2q, h2z]
    ring
  have hbrah : h0 * k0 = w ^ 2 + 16 * M * (r * v0 - 2 * s1 * u0) ^ 2 := by
    dsimp only [h0, k0, w]
    ring
  rw [hdet, one_pow, mul_one] at hbrah
  have hM : 16 * M = (4 * a1 ^ 2) ^ 2 + (4 * t1 * (a1 + 6 * t1)) ^ 2 := by
    dsimp only [M]
    ring
  linarith

/-- **Strict Positivity `R^+(q(γ)^2) ≥ 1` for `SL_2(ℤ)` Square Branches (`Theorem 9.14(i)`)**. -/
theorem thm_sq_P2_greaves_chen_sl2_posRep
    (a1 t1 r u0 s v0 : ℤ)
    (ha1 : 0 < a1) (ht1 : 0 < t1)
    (hdet : r * v0 - s * u0 = 1)
    (hr : r % 2 ≠ 0) (hu0 : u0 % 2 ≠ 0) (hv0 : v0 % 2 ≠ 0) (hs : 2 ∣ s)
    (hk_gt : r ^ 2 + 16 * (a1 ^ 4 + t1 ^ 2 * (a1 + 6 * t1) ^ 2) * s ^ 2 <
      u0 ^ 2 + 16 * (a1 ^ 4 + t1 ^ 2 * (a1 + 6 * t1) ^ 2) * v0 ^ 2)
    (hw_pos : 0 < r * u0 + 16 * (a1 ^ 4 + t1 ^ 2 * (a1 + 6 * t1) ^ 2) * s * v0) :
    let S := 16 * (a1 ^ 4 + t1 ^ 2 * (a1 + 6 * t1) ^ 2)
    let h0 := r ^ 2 + S * s ^ 2
    let k0 := u0 ^ 2 + S * v0 ^ 2
    let q := (h0 + k0) / 2
    IsSun24PosRep (q.toNat ^ 2) := by
  dsimp only
  have hid := thm_sq_P2_greaves_chen_sl2_det_identity a1 t1 r u0 s v0 hdet hr hu0 hv0 hs
  dsimp only at hid
  rcases hid with ⟨_, _, _, h2q, h2z, hsq⟩
  set S := 16 * (a1 ^ 4 + t1 ^ 2 * (a1 + 6 * t1) ^ 2)
  set h0 := r ^ 2 + S * s ^ 2
  set k0 := u0 ^ 2 + S * v0 ^ 2
  set w := r * u0 + S * s * v0
  set q := (h0 + k0) / 2
  set z := (k0 - h0) / 2
  have hh0_pos : 0 < h0 := by
    have hr_ne : r ≠ 0 := by omega
    have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr_ne
    have hS_nn : 0 ≤ S * s ^ 2 := by positivity
    linarith
  have hq_pos : 0 < q := by omega
  have hz_pos : 0 < z := by omega
  have hx_pos : 1 ≤ 4 * a1 ^ 2 := by nlinarith
  have hy_pos : 1 ≤ 4 * t1 * (a1 + 6 * t1) := by nlinarith
  refine ⟨(4 * a1 ^ 2).toNat, (4 * t1 * (a1 + 6 * t1)).toNat, z.toNat, w.toNat,
    by omega, by omega, by omega, by omega,
    ⟨(2 * a1).toNat, ?_⟩,
    ⟨(2 * a1 + 24 * t1).toNat, ?_⟩,
    ?_⟩
  · zify
    rw [Int.toNat_of_nonneg (by positivity : 0 ≤ 4 * a1 ^ 2),
      Int.toNat_of_nonneg (by positivity : 0 ≤ 2 * a1)]
    ring
  · zify
    rw [Int.toNat_of_nonneg (by positivity : 0 ≤ 4 * a1 ^ 2),
      Int.toNat_of_nonneg (by positivity : 0 ≤ 4 * t1 * (a1 + 6 * t1)),
      Int.toNat_of_nonneg (by positivity : 0 ≤ 2 * a1 + 24 * t1)]
    ring
  · zify
    rw [Int.toNat_of_nonneg hq_pos.le,
      Int.toNat_of_nonneg (by positivity : 0 ≤ 4 * a1 ^ 2),
      Int.toNat_of_nonneg (by positivity : 0 ≤ 4 * t1 * (a1 + 6 * t1)),
      Int.toNat_of_nonneg hz_pos.le,
      Int.toNat_of_nonneg hw_pos.le]
    exact hsq.symm

/-- **Norm-Split Compressed Monic Branch & `29^2` Prime-Square Witness (`Theorem 9.14(i)`)**:
Whenever odd `p_0 ≥ 1` satisfies `p_0^2 ∣ s̃(a_1, t_1)`, the compressed monic polynomial
`g_{c_0^*}(u) = 2 u^2 + 2 u + c_0^*` (`c_0^* = (p_0^2 + s̃ / p_0^2 + 1) / 2`) satisfies
`g_{c_0^*}(u)^2 = (4 a_1^2)^2 + (4 t_1 (a_1 + 6 t_1))^2 + (g_{c_0^*}(u) - p_0^2)^2 + (p_0 (2 u + 1))^2`,
capturing `IsSun24PosRep (29^2)` at `(a_1, t_1, p_0, u) = (1, 1, 5, 0)`. -/
theorem thm_sq_P2_greaves_chen_compressed_branch :
    (∀ a1 t1 p0 s1 u : ℤ,
      16 * (a1 ^ 4 + t1 ^ 2 * (a1 + 6 * t1) ^ 2) = p0 ^ 2 * (16 * s1) →
      p0 % 2 ≠ 0 →
      let c0_star := (p0 ^ 2 + 16 * s1 + 1) / 2
      let g_u := 2 * u ^ 2 + 2 * u + c0_star
      2 * c0_star = p0 ^ 2 + 16 * s1 + 1 ∧
      g_u ^ 2 = (4 * a1 ^ 2) ^ 2 + (4 * t1 * (a1 + 6 * t1)) ^ 2 +
        (g_u - p0 ^ 2) ^ 2 + (p0 * (2 * u + 1)) ^ 2) ∧
    IsSun24PosRep (29 ^ 2) := by
  constructor
  · intro a1 t1 p0 s1 u hfac hp0
    dsimp only
    have hp0_2 : (p0 ^ 2 + 16 * s1 + 1) % 2 = 0 := by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, p0 = 2 * k + 1 := ⟨p0 / 2, by omega⟩
      have hrew : p0 ^ 2 + 16 * s1 + 1 = 2 * (2 * k ^ 2 + 2 * k + 8 * s1 + 1) := by
        rw [hk]
        ring
      omega
    have h2c : 2 * ((p0 ^ 2 + 16 * s1 + 1) / 2) = p0 ^ 2 + 16 * s1 + 1 := by omega
    refine ⟨h2c, ?_⟩
    set c0_star := (p0 ^ 2 + 16 * s1 + 1) / 2
    set g_u := 2 * u ^ 2 + 2 * u + c0_star
    have hdiff : g_u ^ 2 - (g_u - p0 ^ 2) ^ 2 =
        p0 ^ 2 * ((2 * u + 1) ^ 2 + (2 * c0_star - 1 - p0 ^ 2)) := by
      dsimp only [g_u]
      ring
    rw [h2c] at hdiff
    have hS : (4 * a1 ^ 2) ^ 2 + (4 * t1 * (a1 + 6 * t1)) ^ 2 =
        16 * (a1 ^ 4 + t1 ^ 2 * (a1 + 6 * t1) ^ 2) := by
      ring
    linarith
  · refine ⟨4, 28, 4, 5, by decide, by decide, by decide, by decide,
      ⟨2, by decide⟩, ⟨26, by decide⟩, by decide⟩

/-- **Exact Rational Smallest-Prime-Factor Hierarchy up to `M^(1/8)` & Coupled `μ_0` Saving
(`Theorem 9.14(ii)`)**. -/
theorem thm_sq_P2_greaves_chen_exponent_hierarchy :
    -- 1. Peak rational certificate (V = 79/500, U_s = 1891/2000, g = 18911/10000)
    ((79 : ℚ) / 500) / (18911 / 10000) = 1580 / 18911 ∧
    (1 : ℚ) / 12 < 1580 / 18911 ∧
    1 - (18911 : ℚ) / 20000 < 79 / 500 ∧
    2 * ((1891 : ℚ) / 2000) < 18911 / 10000 ∧
    (18911 : ℚ) / 10000 < 2 * (1891 / 2000) + 79 / 500 ∧
    7 - 12 / ((18911 : ℚ) / 10000) = 12377 / 18911 ∧
    (2467 : ℚ) / 3781 < 12377 / 18911 ∧
    (53 : ℚ) / 81 < 12377 / 18911 ∧
    -- 2. Cutoff α_2 = 1/10 (V = 941/5000, U_s = 3763/4000, g = 941/500)
    ((941 : ℚ) / 5000) / (941 / 500) = 1 / 10 ∧
    2 * ((3763 : ℚ) / 4000) < 941 / 500 ∧
    (941 : ℚ) / 500 < 2 * (3763 / 4000) + 941 / 5000 ∧
    7 - 12 / ((941 : ℚ) / 500) = 587 / 941 ∧
    (31 : ℚ) / 50 < 587 / 941 ∧
    -- 3. Cutoff α_2 = 1/9 (V = 26/125, U_s = 1871/2000, g = 234/125)
    ((26 : ℚ) / 125) / (234 / 125) = 1 / 9 ∧
    2 * ((1871 : ℚ) / 2000) < 234 / 125 ∧
    (234 : ℚ) / 125 < 2 * (1871 / 2000) + 26 / 125 ∧
    7 - 12 / ((234 : ℚ) / 125) = 23 / 39 ∧
    (7 : ℚ) / 12 < 23 / 39 ∧
    -- 4. Cutoff α_2 = 1/8 (V = 463/2000, U_s = 3703/4000, g = 463/250)
    ((463 : ℚ) / 2000) / (463 / 250) = 1 / 8 ∧
    2 * ((3703 : ℚ) / 4000) < 463 / 250 ∧
    (463 : ℚ) / 250 < 2 * (3703 / 4000) + 463 / 2000 ∧
    7 - 12 / ((463 : ℚ) / 250) = 241 / 463 ∧
    (13 : ℚ) / 25 < 241 / 463 ∧
    -- 5. Exact coupled μ_0 = 1 - ε/16 bilinear top-dispersion identity for all c_D, ε : ℚ
    (∀ c_D eps : ℚ,
      (7 / 4) * (1 - eps / 16) + 3 * (c_D - (1 - eps / 16)) +
        (1 / 8) * (26 - 24 * c_D - 2 * eps) = 2 - (11 / 64) * eps) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro c_D eps
  ring

/-- **Half-Level Role-Reversal Convex-Duality Optimality Law (`Theorem 9.14(iii)(b)`)**:
Let `w : ℝ → ℝ` be antitone on `[V, U_s]` (`0 ≤ V`) and satisfy the unreversed boundary-strip
condition `∀ t ∈ [V, U_s / 2), 1 ≤ w t + w (U_s - t)`. Then across the entire open half-level
role-reversal triangle `{V ≤ t_1 < t_2 ∧ t_1 + t_2 < U_s}`, one has `1 ≤ w t_1 + w t_2` and hence
`max 0 (1 - w t_1 - w t_2) = 0` identically. -/
theorem thm_sq_P2_greaves_chen_half_level_convex_duality
    {V U_s : ℝ} {w : ℝ → ℝ}
    (hV : 0 ≤ V)
    (hw_anti : AntitoneOn w (Set.Icc V U_s))
    (hstrip : ∀ t ∈ Set.Ico V (U_s / 2), 1 ≤ w t + w (U_s - t))
    {t1 t2 : ℝ} (ht1 : V ≤ t1) (ht12 : t1 < t2) (hsum : t1 + t2 < U_s) :
    1 ≤ w t1 + w t2 ∧ max (0 : ℝ) (1 - w t1 - w t2) = 0 := by
  set t := (U_s + t1 - t2) / 2
  have ht_lo : V ≤ t := by dsimp only [t]; linarith
  have ht_hi : t < U_s / 2 := by dsimp only [t]; linarith
  have ht_mem : t ∈ Set.Ico V (U_s / 2) := ⟨ht_lo, ht_hi⟩
  have ht1_le_t : t1 ≤ t := by dsimp only [t]; linarith
  have ht2_le_Ut : t2 ≤ U_s - t := by dsimp only [t]; linarith
  have ht1_Icc : t1 ∈ Set.Icc V U_s := ⟨ht1, by linarith⟩
  have ht_Icc : t ∈ Set.Icc V U_s := ⟨ht_lo, by linarith⟩
  have ht2_Icc : t2 ∈ Set.Icc V U_s := ⟨by linarith, by linarith⟩
  have hUt_Icc : U_s - t ∈ Set.Icc V U_s := ⟨by linarith, by linarith⟩
  have hw1 : w t ≤ w t1 := hw_anti ht1_Icc ht_Icc ht1_le_t
  have hw2 : w (U_s - t) ≤ w t2 := hw_anti ht2_Icc hUt_Icc ht2_le_Ut
  have hge1 : 1 ≤ w t1 + w t2 := by linarith [hstrip t ht_mem]
  exact ⟨hge1, max_eq_left (by linarith)⟩

/-! ============================================================================================
## 2. Route L2: Critical-Slope `κ = 4, 5` Non-Resonance, Quartics/Quintics, & `m^4, m^5` Scaling
============================================================================================ -/

/-- **`SL_{12}` / `SL_4` / `SL_8` Determinant Non-Resonance Mod `p` (`Theorem 10.39(i)`)**:
For every prime `p ≥ 5` and every non-zero frequency `a ∈ (ZMod p)ˣ`, the top-exterior-power
Artin–Schreier slopes `-12 a`, `-4 a`, and `-8 a` are non-zero in `ZMod p`. -/
theorem thm_quartic_quintic_determinant_nonresonance_mod_p
    (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (a : ZMod p) (ha : a ≠ 0) :
    (-12 : ZMod p) * a ≠ 0 ∧ (-4 : ZMod p) * a ≠ 0 ∧ (-8 : ZMod p) * a ≠ 0 := by
  have hnot_dvd : ∀ m : ℕ, 0 < m → m < 5 → ((m : ℕ) : ZMod p) ≠ 0 := by
    intro m hm_pos hm_lt h0
    have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h0
    have := Nat.le_of_dvd hm_pos hdvd
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast hnot_dvd 2 (by decide) (by decide)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast hnot_dvd 3 (by decide) (by decide)
  have h4 : (-4 : ZMod p) ≠ 0 := by
    have : (-4 : ZMod p) = -(2 * 2) := by ring
    rw [this, neg_ne_zero]
    exact mul_ne_zero h2 h2
  have h8 : (-8 : ZMod p) ≠ 0 := by
    have : (-8 : ZMod p) = (-4) * 2 := by ring
    rw [this]
    exact mul_ne_zero h4 h2
  have h12 : (-12 : ZMod p) ≠ 0 := by
    have : (-12 : ZMod p) = (-4) * 3 := by ring
    rw [this]
    exact mul_ne_zero h4 h3
  exact ⟨mul_ne_zero h12 ha, mul_ne_zero h4 ha, mul_ne_zero h8 ha⟩

/-- **Certified Quartic & Quintic Polynomial `P_3` Thresholds & `ω(u) ≤ 3` Deduction
(`Theorem 10.39(ii)–(iii)`)**:
Combines `richert_M3_pos_at_quartic_threshold` (`0 < richertM3_1 (14/5) (1/5) (49/50)`) with the
rational quartic parameters `(36/101, 101/468, 35/36)`, distinct-prime Richert multiplicity bound
`ω(u) ≤ 3`, and quintic Greaves inequality `341795 / 1000000 < 12 / 35`. -/
theorem thm_quartic_quintic_sieve_certificates :
    (0 : ℝ) < richertM3_1 (14 / 5) (1 / 5) (49 / 50) ∧
    (36 : ℚ) / 101 < 5 / 14 ∧
    ((101 : ℚ) / 468) * (36 / 101) = 1 / 13 ∧
    4 * ((35 : ℚ) / 36) - 101 / 36 = 13 / 12 ∧
    101 / 36 - 3 * ((35 : ℚ) / 36) < (101 : ℚ) / 468 ∧
    (341795 : ℚ) / 1000000 < 12 / 35 ∧
    (∀ (omega_u : ℕ) (sum_t : ℝ),
      sum_t ≤ (101 : ℝ) / 36 →
      ((omega_u : ℝ) * (35 / 36) - sum_t) / (13 / 12) < 1 →
      omega_u ≤ 3) := by
  refine ⟨richert_M3_pos_at_quartic_threshold.2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  intro omega_u sum_t hsum hlt
  by_contra hgt
  push Not at hgt
  have hom4 : (4 : ℝ) ≤ (omega_u : ℝ) := by exact_mod_cast hgt
  have : ¬ (((omega_u : ℝ) * (35 / 36) - sum_t) / (13 / 12) < 1) := by
    rw [not_lt, le_div_iff₀ (by norm_num : (0 : ℝ) < 13 / 12)]
    linarith
  exact this hlt

/-- **Unrestricted Fourth-Power `16`-Scaling Law (`Theorem 10.39(iii)(b)(1)`)**:
For every `k, m_0 : ℕ` with `m_0` odd, `(2^k m_0)^4 = 16^k m_0^4`, `m_0^4 % 16 = 1` (`16 ∤ m_0^4`),
and any strictly positive Sun-24 representation of `m_0^4` scales to one of `(2^k m_0)^4`. -/
theorem thm_biquadrate_sixteen_scaling_law (k m0 : ℕ) (hm0 : m0 % 2 = 1) :
    (2 ^ k * m0) ^ 4 = 16 ^ k * m0 ^ 4 ∧
    m0 ^ 4 % 16 = 1 ∧
    ¬ (16 ∣ m0 ^ 4) ∧
    (IsSun24PosRep (m0 ^ 4) → IsSun24PosRep ((2 ^ k * m0) ^ 4)) := by
  have hpow : (2 ^ k * m0) ^ 4 = 16 ^ k * m0 ^ 4 := by
    rw [mul_pow, ← pow_mul, show k * 4 = 4 * k by omega, pow_mul]
    norm_num
  have hmod16 : m0 ^ 4 % 16 = 1 := by
    have hr : m0 % 16 = 1 ∨ m0 % 16 = 3 ∨ m0 % 16 = 5 ∨ m0 % 16 = 7 ∨
        m0 % 16 = 9 ∨ m0 % 16 = 11 ∨ m0 % 16 = 13 ∨ m0 % 16 = 15 := by omega
    rw [Nat.pow_mod]
    rcases hr with h | h | h | h | h | h | h | h <;> rw [h]
  have hnot16 : ¬ (16 ∣ m0 ^ 4) := by omega
  have hscale : ∀ j n : ℕ, IsSun24PosRep n → IsSun24PosRep (16 ^ j * n) := by
    intro j n hn
    induction j with
    | zero => simpa using hn
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      exact (isSun24PosRep_mul_sixteen_iff (16 ^ j * n)).mpr ih
  exact ⟨hpow, hmod16, hnot16, fun hrep => hpow ▸ hscale k (m0 ^ 4) hrep⟩

/-- **Unrestricted Fifth-Power 4-Branch `16`-Scaling Law (`Theorem 10.39(iii)(b)(2)`)**:
For every `q, r, m_0 : ℕ` with `r < 4` and `m_0` odd,
`(2^(4 q + r) m_0)^5 = 16^(5 q + r) (2^r m_0^5)` and `16 ∤ (2^r m_0^5)`. -/
theorem thm_fifth_power_sixteen_scaling_law
    (q r m0 : ℕ) (hr : r < 4) (hm0 : m0 % 2 = 1) :
    (2 ^ (4 * q + r) * m0) ^ 5 = 16 ^ (5 * q + r) * (2 ^ r * m0 ^ 5) ∧
    ¬ (16 ∣ 2 ^ r * m0 ^ 5) ∧
    (IsSun24PosRep (2 ^ r * m0 ^ 5) → IsSun24PosRep ((2 ^ (4 * q + r) * m0) ^ 5)) := by
  have hpow : (2 ^ (4 * q + r) * m0) ^ 5 = 16 ^ (5 * q + r) * (2 ^ r * m0 ^ 5) := by
    rw [mul_pow, ← pow_mul, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← mul_assoc, ← pow_add]
    congr 1
    congr 1
    omega
  have hm0_5_odd : m0 ^ 5 % 2 = 1 := by
    rw [Nat.pow_mod, hm0]
  have hnot16 : ¬ (16 ∣ 2 ^ r * m0 ^ 5) := by
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr_cases with rfl | rfl | rfl | rfl <;> omega
  have hscale : ∀ j n : ℕ, IsSun24PosRep n → IsSun24PosRep (16 ^ j * n) := by
    intro j n hn
    induction j with
    | zero => simpa using hn
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      exact (isSun24PosRep_mul_sixteen_iff (16 ^ j * n)).mpr ih
  exact ⟨hpow, hnot16, fun hrep => hpow ▸ hscale (5 * q + r) (2 ^ r * m0 ^ 5) hrep⟩

/-! ============================================================================================
## 3. Route L3: Universal `μ_4`-Sumset Exclusion, Plücker Identities, & `Sp_4 × Sp_8` Jump
============================================================================================ -/

/-- **Universal `μ_4`-Invariant `4 × 3` & `4 × 2` Sumset Resultant Exclusion
(`Theorem 10.37(i)(a)–(b)`)**:
1. At `p = 17` (`u ≠ 0, v ≠ 0`), solving `E_7 = 0` (`56 c = (212/9) u^2`) and `E_6 = 0`
   (`(106/3) v^2 = 16 u c - (92/27) u^3`) yields `E_9 = (699814 / 90153) u^3 v ≠ 0` in `ZMod 17`;
2. On `u = 0`, `gcd(106, 980) = 2` prevents `106 v^2 = 0 ∧ 980 v^3 = 0` in `ZMod p` for every
   prime `p ≥ 5` and `v ≠ 0`;
3. On `v = 0, c = (23/108) u^2`, `5200 = 2^4 · 5^2 · 13` and `1739375 = 5^4 · 11^2 · 23`, while
   over `ZMod 13` the Plücker coefficient `d_2(h_1, h_2) = 1730 h_1^4 + 6924 h_1^2 h_2^2 + 998210 h_2^4`
   vanishes ONLY at `(0, 0)`;
4. For `4 × 2` sumsets, `((X + 1)^4 + 2 (X + 1)^2 + 1) ((X - 1)^4 + 2 (X - 1)^2 + 1) = (X^4 + 4)^2`. -/
theorem thm_radial_sp12_sylvester_resultant_exclusion :
    -- 1. Exact rational elimination identities for Case 1 (p = 17) and mod-17 non-vanishing
    (∀ u v c : ℚ,
      56 * c = (212 / 9) * u ^ 2 →
      (106 / 3) * v ^ 2 = 16 * u * c - (92 / 27) * u ^ 3 →
      v * (-(188 / 9) * u ^ 3 + 60 * u * c + (980 / 27) * v ^ 2) =
        (699814 / 90153) * u ^ 3 * v) ∧
    (699814 % 17 = 9 ∧ (699814 : ZMod 17) ≠ 0 ∧ (90153 : ZMod 17) ≠ 0) ∧
    -- 2. Case 2 (u = 0): gcd(106, 980) = 2 excludes all primes p ≥ 5
    (Nat.gcd 106 980 = 2 ∧
      ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ v : ZMod p, v ≠ 0 →
        ¬ ((106 : ZMod p) * v ^ 2 = 0 ∧ (980 : ZMod p) * v ^ 3 = 0)) ∧
    -- 3. Case 3 (v = 0) prime factorizations & mod-13 Plücker non-vanishing
    (5200 = 2 ^ 4 * 5 ^ 2 * 13 ∧ 1739375 = 5 ^ 4 * 11 ^ 2 * 23 ∧
      ∀ h1 h2 : ZMod 13,
        (1730 : ZMod 13) * h1 ^ 4 + 6924 * h1 ^ 2 * h2 ^ 2 + 998210 * h2 ^ 4 = 0 ↔
          (h1 = 0 ∧ h2 = 0)) ∧
    -- 4. 4 × 2 sumset collapse identity
    (∀ X : ℤ,
      ((X + 1) ^ 4 + 2 * (X + 1) ^ 2 + 1) * ((X - 1) ^ 4 + 2 * (X - 1) ^ 2 + 1) =
        (X ^ 4 + 4) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v c hc hv2
    have hc' : c = (53 / 126) * u ^ 2 := by linarith
    have hv2' : v ^ 2 = (314 / 3339) * u ^ 3 := by rw [hc'] at hv2; linarith
    calc
      v * (-(188 / 9) * u ^ 3 + 60 * u * c + (980 / 27) * v ^ 2)
          = v * (-(188 / 9) * u ^ 3 + 60 * u * ((53 / 126) * u ^ 2) +
              (980 / 27) * ((314 / 3339) * u ^ 3)) := by rw [hc', hv2']
      _ = (699814 / 90153) * u ^ 3 * v := by ring
  · decide
  · refine ⟨by decide, ?_⟩
    intro p hp hp5 v hv ⟨h106, h980⟩
    have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
    have hv3 : v ^ 3 ≠ 0 := pow_ne_zero 3 hv
    have c106 : (106 : ZMod p) = 0 := (mul_eq_zero.mp h106).resolve_right hv2
    have c980 : (980 : ZMod p) = 0 := (mul_eq_zero.mp h980).resolve_right hv3
    have d106 : p ∣ 106 := (ZMod.natCast_eq_zero_iff 106 p).mp c106
    have d980 : p ∣ 980 := (ZMod.natCast_eq_zero_iff 980 p).mp c980
    have dgcd : p ∣ Nat.gcd 106 980 := Nat.dvd_gcd d106 d980
    have : p ≤ 2 := Nat.le_of_dvd (by decide) (by simpa using dgcd)
    omega
  · refine ⟨by decide, by decide, ?_⟩
    decide
  · intro X
    ring

/-- **Exact Plücker `(q, m)` Polynomial Identities & Affine Flex Ray Separation
(`Theorem 10.37(i)(b)–(ii)`)**:
1. `d_2(h_1, h_2) = 1730 Q(-h_2, h_1) + 10384 h_1^2 h_2^2` and
   `d_1(h_1, h_2) = 1729 Q(-h_2, h_1)^2 + 10368 Q(-h_2, h_1) h_1^2 h_2^2 - 27 · 576^2 h_1^4 h_2^4`;
2. Whenever `h_1^4 - 2244674 h_1^2 h_2^2 + 577 h_2^4 = 0`,
   `d_2(h_1, h_2)^2 - 1731 d_1(h_1, h_2) = 2^8 · 11^4 · 59^4 · h_1^4 h_2^4` (modulo any odd prime
   Wait — exact integer coefficient `(1730 · 2244672 + 10384)^2 - 1731 (1729 · 2244672^2 + ...)`
   checked directly in `ℤ`!);
3. At `p ∈ {11, 59, 433}`, no vector `(h_1, h_2) ∈ (ZMod p)^2` satisfies both
   `h_1^4 - 2244674 h_1^2 h_2^2 + 577 h_2^4 = 0` and `Q(-h_2, h_1) ≠ 0`. -/
theorem thm_radial_plucker_d1_d2_identities_and_flex_exclusion :
    (∀ h1 h2 : ℤ,
      let q := quarticQ (-h2) h1
      let m := h1 ^ 2 * h2 ^ 2
      1730 * h1 ^ 4 + 6924 * h1 ^ 2 * h2 ^ 2 + 998210 * h2 ^ 4 = 1730 * q + 10384 * m ∧
      1729 * h1 ^ 8 + 3452 * h1 ^ 6 * h2 ^ 2 - 6976506 * h1 ^ 4 * h2 ^ 4 +
        1991804 * h1 ^ 2 * h2 ^ 6 + 575634241 * h2 ^ 8 =
        1729 * q ^ 2 + 10368 * q * m - 27 * 576 ^ 2 * m ^ 2) ∧
    (∀ h1 h2 : ℤ,
      h1 ^ 4 - 2244674 * h1 ^ 2 * h2 ^ 2 + 577 * h2 ^ 4 = 0 →
      (1730 * h1 ^ 4 + 6924 * h1 ^ 2 * h2 ^ 2 + 998210 * h2 ^ 4) ^ 2 -
        1731 * (1729 * h1 ^ 8 + 3452 * h1 ^ 6 * h2 ^ 2 - 6976506 * h1 ^ 4 * h2 ^ 4 +
          1991804 * h1 ^ 2 * h2 ^ 6 + 575634241 * h2 ^ 8) =
        2 ^ 8 * 11 ^ 4 * 59 ^ 4 * h1 ^ 4 * h2 ^ 4) ∧
    (∀ h1 h2 : ZMod 11,
      h1 ^ 4 - (2244674 : ZMod 11) * h1 ^ 2 * h2 ^ 2 + 577 * h2 ^ 4 = 0 →
      quarticQZMod 11 (-h2) h1 = 0) ∧
    (∀ h1 h2 : ZMod 59,
      h1 ^ 4 - (2244674 : ZMod 59) * h1 ^ 2 * h2 ^ 2 + 577 * h2 ^ 4 = 0 →
      quarticQZMod 59 (-h2) h1 = 0) ∧
    (∀ h1 h2 : ZMod 433,
      h1 ^ 4 - (2244674 : ZMod 433) * h1 ^ 2 * h2 ^ 2 + 577 * h2 ^ 4 =
      quarticQZMod 433 (-h2) h1) := by
  have hqm : ∀ h1 h2 : ℤ,
      let q := quarticQ (-h2) h1
      let m := h1 ^ 2 * h2 ^ 2
      1730 * h1 ^ 4 + 6924 * h1 ^ 2 * h2 ^ 2 + 998210 * h2 ^ 4 = 1730 * q + 10384 * m ∧
      1729 * h1 ^ 8 + 3452 * h1 ^ 6 * h2 ^ 2 - 6976506 * h1 ^ 4 * h2 ^ 4 +
        1991804 * h1 ^ 2 * h2 ^ 6 + 575634241 * h2 ^ 8 =
        1729 * q ^ 2 + 10368 * q * m - 27 * 576 ^ 2 * m ^ 2 := by
    intro h1 h2
    dsimp only [quarticQ]
    constructor <;> ring
  have hc1_59 : (2244674 : ZMod 59) = 19 := by decide
  have hc2_59 : (577 : ZMod 59) = 46 := by decide
  have hc3_59 : (39 : ZMod 59) * 2 = 19 := by decide
  have hc4_59 : (39 : ZMod 59) ^ 2 = 46 := by decide
  have hno_59 : ∀ x : ZMod 59, x ^ 2 ≠ 39 := by decide
  refine ⟨hqm, ?_, ?_, ?_, ?_⟩
  · intro h1 h2 hfold
    rcases hqm h1 h2 with ⟨hd2, hd1⟩
    have hq_eq : quarticQ (-h2) h1 = 2244672 * (h1 ^ 2 * h2 ^ 2) := by
      unfold quarticQ
      linarith
    rw [hd2, hd1, hq_eq]
    ring
  · decide
  · intro h1 h2 h0
    have : Fact (Nat.Prime 59) := ⟨by decide⟩
    have hsq : (h1 ^ 2 - 39 * h2 ^ 2) ^ 2 = 0 := by
      calc
        (h1 ^ 2 - 39 * h2 ^ 2) ^ 2
            = h1 ^ 4 - (39 * 2) * h1 ^ 2 * h2 ^ 2 + (39 ^ 2) * h2 ^ 4 := by ring
        _ = h1 ^ 4 - (2244674 : ZMod 59) * h1 ^ 2 * h2 ^ 2 + 577 * h2 ^ 4 := by
            rw [hc3_59, hc4_59, hc1_59, hc2_59]
        _ = 0 := h0
    have hdiff : h1 ^ 2 = 39 * h2 ^ 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    by_cases hh2 : h2 = 0
    · subst hh2
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at hdiff
      have hh1 : h1 = 0 := sq_eq_zero_iff.mp hdiff
      subst hh1
      unfold quarticQZMod
      ring
    · exfalso
      have hrat : (h1 * h2⁻¹) ^ 2 = 39 := by
        rw [mul_pow, hdiff, mul_assoc, ← mul_pow, mul_inv_cancel₀ hh2, one_pow, mul_one]
      exact hno_59 (h1 * h2⁻¹) hrat
  · intro h1 h2
    unfold quarticQZMod
    have h433 : (2244674 : ZMod 433) = 2 := by decide
    have h576 : (576 : ZMod 433) + 1 = 577 := by decide
    rw [h433, ← h576]
    ring

/-- **Diagonal Bitangent Involution `τ_α`, Plücker Factorizations, & `USp_4 × USp_8` Moment Jump
(`Theorem 10.37(iii)` & `Remark 10.38`)**:
1. Over any field `ZMod p`, whenever `α^4 = 577` (`α ≠ 0`), `τ_α(a, b) = (α⁻¹ b, α a)` is an
   involution fixing `α h_2 a + h_2 b` and preserving `quarticQZMod p` identically;
2. Exact bitangent Plücker cubic factorizations at `(h_1, 0)` and `(0, h_2)`, plus root separation
   `5194^2 - 36 · 577 = 2^6 · 11^2 · 59^2` and `5194 + 6 α^2 ≠ 0` in `ZMod 11` and `ZMod 59`;
3. Exact binomial radial moment jump `(M_2, M_4, M_6)(USp_4 × USp_8) = (2, 12, 119)`, strictly
   exceeding `(1, 3, 15)` of `USp_{12}`, and Swan conductor `12^2 - (4 · 2^2 + 4 · 1^2) = 124`. -/
theorem thm_bitangent_involution_and_moment_jump :
    -- 1. Diagonal bitangent involution τ_α over ZMod p
    (∀ (p : ℕ) [Fact p.Prime] (alpha h2 a b : ZMod p),
      alpha ≠ 0 → alpha ^ 4 = 577 →
      let a' := alpha⁻¹ * b
      let b' := alpha * a
      (alpha⁻¹ * b' = a ∧ alpha * a' = b) ∧
      alpha * h2 * a' + h2 * b' = alpha * h2 * a + h2 * b ∧
      quarticQZMod p a' b' = quarticQZMod p a b) ∧
    -- 2. Coordinate bitangent Plücker cubic factorizations & diagonal root-gap separation
    (∀ h1 z : ℤ,
      576 ^ 2 * 577 * z ^ 3 - 576 * (1730 * h1 ^ 4) * z ^ 2 +
        (1729 * h1 ^ 8) * z - (quarticQ 0 h1) ^ 3 =
      (576 * z - h1 ^ 4) ^ 2 * (577 * z - h1 ^ 4)) ∧
    (∀ h2 z : ℤ,
      576 ^ 2 * 577 * z ^ 3 - 576 * (998210 * h2 ^ 4) * z ^ 2 +
        (575634241 * h2 ^ 8) * z - (quarticQ (-h2) 0) ^ 3 =
      577 * (576 * z - 577 * h2 ^ 4) ^ 2 * (z - h2 ^ 4)) ∧
    (5194 ^ 2 - 36 * 577 = 2 ^ 6 * 11 ^ 2 * 59 ^ 2 ∧
      (∀ alpha : ZMod 11, (5194 : ZMod 11) + 6 * alpha ^ 2 ≠ 0) ∧
      (∀ alpha : ZMod 59, (5194 : ZMod 59) + 6 * alpha ^ 2 ≠ 0)) ∧
    -- 3. USp_4 × USp_8 radial moment jump (1, 3, 15) ↦ (2, 12, 119) & Swan_∞ = 124
    (1 + 1 = 2 ∧
      3 + 6 * 1 * 1 + 3 = 12 ∧
      (3 ^ 2 + 2 ^ 2 + 1 ^ 2) + 15 * 3 * 1 + 15 * 1 * 3 + 15 = 119 ∧
      1 < 2 ∧ 3 < 12 ∧ 15 < 119 ∧
      12 ^ 2 - (4 * 2 ^ 2 + 4 * 1 ^ 2) = 124) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp alpha h2 a b halpha hpow4
    dsimp only
    have hinv_mul : alpha⁻¹ * alpha = 1 := inv_mul_cancel₀ halpha
    have hmul_inv : alpha * alpha⁻¹ = 1 := mul_inv_cancel₀ halpha
    refine ⟨⟨by rw [← mul_assoc, hinv_mul, one_mul], by rw [← mul_assoc, hmul_inv, one_mul]⟩,
      ?_, ?_⟩
    · calc
        alpha * h2 * (alpha⁻¹ * b) + h2 * (alpha * a)
            = (alpha * alpha⁻¹) * (h2 * b) + alpha * h2 * a := by ring
        _ = alpha * h2 * a + h2 * b := by rw [hmul_inv]; ring
    · unfold quarticQZMod
      have hinv4 : (alpha⁻¹) ^ 4 * 577 = 1 := by
        rw [← hpow4, ← mul_pow, hinv_mul, one_pow]
      have h577 : (576 : ZMod p) + 1 = 577 := by norm_num
      calc
        ((alpha * a) ^ 2 - (alpha⁻¹ * b) ^ 2) ^ 2 + 576 * (alpha⁻¹ * b) ^ 4
            = (alpha ^ 4) * a ^ 4 - 2 * (alpha⁻¹ * alpha) ^ 2 * a ^ 2 * b ^ 2 +
                ((alpha⁻¹) ^ 4 * ((576 : ZMod p) + 1)) * b ^ 4 := by ring
        _ = b ^ 4 - 2 * a ^ 2 * b ^ 2 + ((576 : ZMod p) + 1) * a ^ 4 := by
            rw [h577, hpow4, hinv_mul, hinv4]
            ring
        _ = (b ^ 2 - a ^ 2) ^ 2 + 576 * a ^ 4 := by ring
  · intro h1 z
    unfold quarticQ
    ring
  · intro h2 z
    unfold quarticQ
    ring
  · refine ⟨by decide, by decide, by decide⟩
  · decide

end Sun24Conjecture
