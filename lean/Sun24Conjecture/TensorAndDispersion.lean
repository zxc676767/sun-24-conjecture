module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Sun24Conjecture.BasicAndScaling

@[expose] public section

/-!
# Symmetric 4-Tensor Rank, Bilinear Weyl Differencing, K3 Pencil, Fiber Rigidity, and Parseval Floor

This module formalizes the algebraic, multilinear, and discrete-analytic structural results from
§3.2, §9, and §10.4 of the paper:
* **Proposition 3.11 (`prop:tensor-rank`)**: Exact 4-term `ℚ`-Waring decomposition of `Q(a, b)`,
  3-term Waring identity over `ℚ(√(-3))`, middle catalecticant determinant
  `det Cat_2(Q) = -5192 / 27 ≠ 0`, `(1, 3)`-flattening determinant `577 ≠ 0`, and the complete
  3-adic / mod-27 Sylvester apolarity proof that `-12 (u^4 - 2244674 u^2 v^2 + 577 v^4)` is never
  a rational square for `(u, v) ∈ ℤ² \ {(0, 0)}` (blocking `rk_{sym, ℚ}(𝒯_Q) ≤ 3`);
* **Proposition 9.2 (`prop:weyl2d`)** & **Lemma 9.4(ii)**: Bilinear variable-separated difference
  identities for `Q(a, b)` and non-vanishing of the `A_2`-fold resultant quartic `F_fold(h_1, h_2)`;
* **Proposition 10.18 (`prop:K3-reciprocity`)**: Inhomogeneous K3 pencil elimination identity;
* **Proposition 10.20 (`prop:fiber-rigidity`)**: Vertical and horizontal quartic fiber
  factorizations, automatic mod-`p` partner congruence, sharp box collision bounds
  `0 < y_1 + y_2 < (35 / 192) L^2`, and the exact 1D fiber `L¹`-collapse identity and lower bound;
* **Proposition 10.21 (`prop:vdc-barrier`)**: Second-difference quadratic reduction
  `Δ_{r_1} Δ_{r_2} Q(a, b)`, integer supporting-tangent convexity, and the complete `ZMod p`
  finite-sum proof of the mod-`p` Parseval integrality floor
  `∑_{r : ZMod p} (c_r - X / p)^2 ≥ p θ_p (1 - θ_p)`.
-/

namespace Sun24Conjecture

open Matrix BigOperators

/-! ## Number-Theoretic Coprime Reduction Helpers -/

private lemma prime_int_dvd_mul {p : ℕ} (hp : p.Prime) {a b : ℤ} (h : (p : ℤ) ∣ a * b) :
    (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : ((a * b : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (a * b) p).mpr h
  rw [Int.cast_mul, mul_eq_zero] at hz
  exact hz.imp (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp
    (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp

private lemma prime_int_dvd_of_dvd_sq {p : ℕ} (hp : p.Prime) {a : ℤ} (h : (p : ℤ) ∣ a ^ 2) :
    (p : ℤ) ∣ a := by
  rcases prime_int_dvd_mul hp (by simpa [sq] using h) with ha | ha <;> exact ha

private lemma extract_coprime_pair {x y : ℤ} (hne : x ≠ 0 ∨ y ≠ 0) :
    ∃ (g : ℕ) (x0 y0 : ℤ),
      0 < g ∧ x = (g : ℤ) * x0 ∧ y = (g : ℤ) * y0 ∧
      ∀ p : ℕ, 1 < p → ¬ ((p : ℤ) ∣ x0 ∧ (p : ℤ) ∣ y0) := by
  set g : ℕ := Int.gcd x y
  have hg_pos : 0 < g := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have hxy0 := Int.gcd_eq_zero_iff.mp h0
    rcases hne with hx | hy
    · exact hx hxy0.1
    · exact hy hxy0.2
  obtain ⟨x0, hx0⟩ := Int.gcd_dvd_left x y
  obtain ⟨y0, hy0⟩ := Int.gcd_dvd_right x y
  refine ⟨g, x0, y0, hg_pos, hx0, hy0, ?_⟩
  intro p hp ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hbez : (g : ℤ) = x * Int.gcdA x y + y * Int.gcdB x y := Int.gcd_eq_gcd_ab x y
  have hmul : (g : ℤ) * 1 = (g : ℤ) * ((p : ℤ) * (a * Int.gcdA x y + b * Int.gcdB x y)) := by
    calc
      (g : ℤ) * 1 = (g : ℤ) := mul_one _
      _ = ((g : ℤ) * x0) * Int.gcdA x y + ((g : ℤ) * y0) * Int.gcdB x y := by
            rw [← hx0, ← hy0]; exact hbez
      _ = (g : ℤ) * ((p : ℤ) * (a * Int.gcdA x y + b * Int.gcdB x y)) := by
            rw [ha, hb]; ring
  have hg_ne : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have hunit : (1 : ℤ) = (p : ℤ) * (a * Int.gcdA x y + b * Int.gcdB x y) :=
    mul_left_cancel₀ hg_ne hmul
  have hp_dvd1 : (p : ℤ) ∣ 1 := ⟨a * Int.gcdA x y + b * Int.gcdB x y, hunit⟩
  have hp_le1 : (p : ℤ) ≤ 1 := Int.le_of_dvd (by decide) hp_dvd1
  omega

/-! ## Proposition 3.11: Symmetric 4-Tensor Rank and Apolarity Obstruction -/

/-- **Proposition 3.11(i) (4-term `ℚ`-Waring decomposition)**:
`Q(a, b) = (4/3) b^4 + (1732/3) a^4 - (1/6)(b + a)^4 - (1/6)(b - a)^4`, showing `rk_{sym, ℚ}(𝒯_Q) ≤ 4`. -/
theorem quarticQ_rat_waring_four (a b : ℚ) :
    quarticQ_rat a b =
      (4 / 3 : ℚ) * b ^ 4 + (1732 / 3 : ℚ) * a ^ 4 -
      (1 / 6 : ℚ) * (b + a) ^ 4 - (1 / 6 : ℚ) * (b - a) ^ 4 := by
  unfold quarticQ_rat
  ring

/-- **Proposition 3.11(i) (3-term Waring decomposition over any field containing `s` with `s^2 = -3`)**:
`Q(a, b) = (5192 / 9) a^4 + (1 / 162)(3 b + s a)^4 + (1 / 162)(3 b - s a)^4`. -/
theorem quarticQ_waring_three_over_sqrt_neg_three {K : Type*} [Field K] [CharZero K]
    (a b s : K) (hs : s ^ 2 = -3) :
    b ^ 4 - 2 * a ^ 2 * b ^ 2 + 577 * a ^ 4 =
      (5192 / 9 : K) * a ^ 4 +
      (1 / 162 : K) * (3 * b + s * a) ^ 4 +
      (1 / 162 : K) * (3 * b - s * a) ^ 4 := by
  have h162 : (162 : K) ≠ 0 := by norm_num
  have hs4 : s ^ 4 = 9 := by
    calc
      s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (-3) ^ 2 := by rw [hs]
      _ = 9 := by norm_num
  apply mul_left_cancel₀ h162
  calc
    (162 : K) * (b ^ 4 - 2 * a ^ 2 * b ^ 2 + 577 * a ^ 4)
        = 93456 * a ^ 4 + (162 * b ^ 4 + 108 * (-3) * a ^ 2 * b ^ 2 + 2 * 9 * a ^ 4) := by
          norm_num; ring
    _ = 93456 * a ^ 4 + (162 * b ^ 4 + 108 * s ^ 2 * a ^ 2 * b ^ 2 + 2 * s ^ 4 * a ^ 4) := by
          rw [hs, hs4]
    _ = 93456 * a ^ 4 + ((3 * b + s * a) ^ 4 + (3 * b - s * a) ^ 4) := by ring
    _ = (162 : K) *
          ((5192 / 9 : K) * a ^ 4 +
            (1 / 162 : K) * (3 * b + s * a) ^ 4 +
            (1 / 162 : K) * (3 * b - s * a) ^ 4) := by
          norm_num; ring

/-- Middle `(2, 2)`-catalecticant matrix `Cat_2(Q)` of `Q(a, b)` (`Proposition 3.11(i)`). -/
def cat2Matrix : Matrix (Fin 3) (Fin 3) ℚ :=
  ![![577, 0, -1 / 3],
    ![0, -1 / 3, 0],
    ![-1 / 3, 0, 1]]

/-- `det Cat_2(Q) = -5192 / 27` (`Proposition 3.11(i)`). -/
theorem det_cat2Matrix : Matrix.det cat2Matrix = (-5192 / 27 : ℚ) := by
  rw [Matrix.det_fin_three]
  simp [cat2Matrix]
  norm_num

/-- `Cat_2(Q)` is non-singular (`det Cat_2(Q) ≠ 0`), proving border/Waring rank `≥ 3` over `ℂ`. -/
theorem det_cat2Matrix_ne_zero : Matrix.det cat2Matrix ≠ 0 := by
  rw [det_cat2Matrix]
  norm_num

/-- Non-singular `2 × 2` minor of the `(1, 3)`-flattening `Flat_{1, 3}(𝒯_Q)` (`Proposition 3.11(ii)`). -/
def flat13Minor : Matrix (Fin 2) (Fin 2) ℚ :=
  ![![577, 0], ![0, 1]]

/-- `det Flat_{1, 3}-minor = 577 ≠ 0`, excluding slice and partition rank `1`. -/
theorem det_flat13Minor : Matrix.det flat13Minor = 577 := by
  rw [Matrix.det_fin_two]
  simp [flat13Minor]

/-- Quartic factor `u^4 - 2244674 u^2 v^2 + 577 v^4` of Sylvester's apolarity quadratic discriminant
`Δ_quad(u, v) = -12 (u^4 - 2244674 u^2 v^2 + 577 v^4)` (`Proposition 3.11(i)`). -/
def apolarDiscPoly (u v : ℤ) : ℤ :=
  u ^ 4 - 2244674 * u ^ 2 * v ^ 2 + 577 * v ^ 4

private lemma sq_int_eq_three_mul_add_one {x : ℤ} (hx : ¬ ((3 : ℤ) ∣ x)) :
    ∃ k : ℤ, x ^ 2 = 3 * k + 1 := by
  have hmod : x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hmod with h1 | h2
  · refine ⟨3 * (x / 3) ^ 2 + 2 * (x / 3), ?_⟩
    have hx1 : x = 3 * (x / 3) + 1 := by omega
    conv_lhs => rw [hx1]
    ring
  · refine ⟨3 * (x / 3) ^ 2 + 4 * (x / 3) + 1, ?_⟩
    have hx2 : x = 3 * (x / 3) + 2 := by omega
    conv_lhs => rw [hx2]
    ring

/-- **Mod-27 valuation dichotomy for `apolarDiscPoly` (`Proposition 3.11(i)`)**:
for any `(u, v) ∈ ℤ²` not both divisible by `3`, either `3 ∤ apolarDiscPoly u v` (when `3 ∣ u v`)
or `9 ∣ apolarDiscPoly u v ∧ 27 ∤ apolarDiscPoly u v` (when `3 ∤ u` and `3 ∤ v`). -/
theorem apolarDiscPoly_mod_27_dichotomy {u v : ℤ}
    (hcop : ¬ ((3 : ℤ) ∣ u ∧ (3 : ℤ) ∣ v)) :
    (¬ ((3 : ℤ) ∣ apolarDiscPoly u v)) ∨
      ((9 : ℤ) ∣ apolarDiscPoly u v ∧ ¬ ((27 : ℤ) ∣ apolarDiscPoly u v)) := by
  by_cases hu : (3 : ℤ) ∣ u
  · left
    have hv : ¬ ((3 : ℤ) ∣ v) := fun hv => hcop ⟨hu, hv⟩
    rcases hu with ⟨u1, rfl⟩
    obtain ⟨kv, hkv⟩ := sq_int_eq_three_mul_add_one hv
    unfold apolarDiscPoly
    have hv4 : v ^ 4 = (v ^ 2) ^ 2 := by ring
    rw [hv4, hkv]
    rintro ⟨q, hq⟩
    have h1 : (1 : ℤ) = 3 * (q - (27 * u1 ^ 4 - 6734022 * u1 ^ 2 * (3 * kv + 1) +
        1731 * kv ^ 2 + 1154 * kv + 192)) := by linarith
    omega
  · by_cases hv : (3 : ℤ) ∣ v
    · left
      rcases hv with ⟨v1, rfl⟩
      obtain ⟨ku, hku⟩ := sq_int_eq_three_mul_add_one hu
      unfold apolarDiscPoly
      have hu4 : u ^ 4 = (u ^ 2) ^ 2 := by ring
      rw [hu4, hku]
      rintro ⟨q, hq⟩
      have h1 : (1 : ℤ) = 3 * (q - (3 * ku ^ 2 + 2 * ku -
          6734022 * (3 * ku + 1) * v1 ^ 2 + 15579 * v1 ^ 4)) := by linarith
      omega
    · right
      obtain ⟨a, ha⟩ := sq_int_eq_three_mul_add_one hu
      obtain ⟨b, hb⟩ := sq_int_eq_three_mul_add_one hv
      have hexp : apolarDiscPoly u v =
          9 * ((a - b) ^ 2 + 1) +
          27 * (3 * b ^ 2 + 2 * b - 83136 * (3 * a + 1) * (3 * b + 1) + 21 * (3 * b + 1) ^ 2) := by
        unfold apolarDiscPoly
        calc
          u ^ 4 - 2244674 * u ^ 2 * v ^ 2 + 577 * v ^ 4
              = (u ^ 2) ^ 2 - 2244674 * u ^ 2 * v ^ 2 + 577 * (v ^ 2) ^ 2 := by ring
          _ = (3 * a + 1) ^ 2 - 2244674 * (3 * a + 1) * (3 * b + 1) + 577 * (3 * b + 1) ^ 2 := by
                rw [ha, hb]
          _ = _ := by ring
      refine ⟨⟨(a - b) ^ 2 + 1 +
          3 * (3 * b ^ 2 + 2 * b - 83136 * (3 * a + 1) * (3 * b + 1) + 21 * (3 * b + 1) ^ 2), ?_⟩, ?_⟩
      · rw [hexp]; ring
      · rintro ⟨q, hq⟩
        rw [hexp] at hq
        have h3 : (3 : ℤ) ∣ ((a - b) ^ 2 + 1) :=
          ⟨q - (3 * b ^ 2 + 2 * b - 83136 * (3 * a + 1) * (3 * b + 1) + 21 * (3 * b + 1) ^ 2),
            by linarith⟩
        by_cases hab3 : (3 : ℤ) ∣ (a - b)
        · rcases hab3 with ⟨c, hc⟩
          rw [hc] at h3
          rcases h3 with ⟨d, hd⟩
          have h1 : (1 : ℤ) = 3 * (d - 3 * c ^ 2) := by linarith
          omega
        · obtain ⟨c, hc⟩ := sq_int_eq_three_mul_add_one hab3
          have hsq : (a - b) ^ 2 + 1 = 3 * c + 2 := by linarith
          rw [hsq] at h3
          rcases h3 with ⟨d, hd⟩
          omega

private lemma not_neg_twelve_mul_sq_of_dichotomy {D : ℤ}
    (hD : (¬ ((3 : ℤ) ∣ D)) ∨ ((9 : ℤ) ∣ D ∧ ¬ ((27 : ℤ) ∣ D))) :
    ¬ ∃ r : ℚ, (-12 : ℚ) * (D : ℚ) = r ^ 2 := by
  have hp3 : Nat.Prime 3 := by norm_num
  rintro ⟨r, hr⟩
  have hden_ne_nat : r.den ≠ 0 := r.den_nz
  have hden_ne_int : ((r.den : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hden_ne_nat
  have hden_ne_rat : (r.den : ℚ) ≠ 0 := by exact_mod_cast hden_ne_nat
  have hrat : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
  rw [hrat] at hr
  have hclear_q : (-12 : ℚ) * (D : ℚ) * (r.den : ℚ) ^ 2 = (r.num : ℚ) ^ 2 := by
    field_simp [hden_ne_rat] at hr
    linarith
  have hclear : -12 * D * ((r.den : ℕ) : ℤ) ^ 2 = r.num ^ 2 := by exact_mod_cast hclear_q
  obtain ⟨g, num, den, hg, hnum, hden, hcop⟩ :=
    extract_coprime_pair (x := r.num) (y := ((r.den : ℕ) : ℤ)) (Or.inr hden_ne_int)
  have hcop3 : ¬ ((3 : ℤ) ∣ num ∧ (3 : ℤ) ∣ den) := hcop 3 (by decide)
  have hg2_ne : (g : ℤ) ^ 2 ≠ 0 := by positivity
  have hclear0 : -12 * D * den ^ 2 = num ^ 2 := by
    apply mul_left_cancel₀ hg2_ne
    calc
      (g : ℤ) ^ 2 * (-12 * D * den ^ 2) = -12 * D * ((g : ℤ) * den) ^ 2 := by ring
      _ = -12 * D * ((r.den : ℕ) : ℤ) ^ 2 := by rw [← hden]
      _ = r.num ^ 2 := hclear
      _ = ((g : ℤ) * num) ^ 2 := by rw [← hnum]
      _ = (g : ℤ) ^ 2 * num ^ 2 := by ring
  have h3_num : (3 : ℤ) ∣ num :=
    prime_int_dvd_of_dvd_sq hp3 ⟨-4 * D * den ^ 2, by push_cast; linarith⟩
  have hnot3_den : ¬ ((3 : ℤ) ∣ den) := fun h3d => hcop3 ⟨h3_num, h3d⟩
  rcases h3_num with ⟨m, rfl⟩
  have hstep1 : -4 * D * den ^ 2 = 3 * m ^ 2 := by linarith
  rcases hD with hnot3D | ⟨⟨D1, rfl⟩, hnot27D⟩
  · have h3_lhs : (3 : ℤ) ∣ ((-4) * D) * den ^ 2 := ⟨m ^ 2, by linarith⟩
    rcases prime_int_dvd_mul hp3 h3_lhs with h1 | h2
    · rcases prime_int_dvd_mul hp3 h1 with h4 | hD3
      · omega
      · exact hnot3D hD3
    · exact hnot3_den (prime_int_dvd_of_dvd_sq hp3 h2)
  · have hnot3_D1 : ¬ ((3 : ℤ) ∣ D1) := by
      rintro ⟨D2, rfl⟩
      exact hnot27D ⟨D2, by ring⟩
    have h3_m : (3 : ℤ) ∣ m :=
      prime_int_dvd_of_dvd_sq hp3 ⟨-4 * D1 * den ^ 2, by push_cast; linarith⟩
    rcases h3_m with ⟨m1, rfl⟩
    have h3_lhs : (3 : ℤ) ∣ ((-4) * D1) * den ^ 2 := ⟨m1 ^ 2, by linarith⟩
    rcases prime_int_dvd_mul hp3 h3_lhs with h1 | h2
    · rcases prime_int_dvd_mul hp3 h1 with h4 | hD1_3
      · omega
      · exact hnot3_D1 hD1_3
    · exact hnot3_den (prime_int_dvd_of_dvd_sq hp3 h2)

/-- **Proposition 3.11(i) (Sylvester apolarity obstruction to `rk_{sym, ℚ}(𝒯_Q) ≤ 3`)**:
For every non-zero integer pair `(u, v) ∈ ℤ² \ {(0, 0)}`, the quadratic discriminant
`Δ_quad(u, v) = -12 (u^4 - 2244674 u^2 v^2 + 577 v^4)` is never a rational square. -/
theorem apolarDiscPoly_not_neg_twelve_mul_rat_sq {u v : ℤ} (hne : u ≠ 0 ∨ v ≠ 0) :
    ¬ ∃ r : ℚ, (-12 : ℚ) * (apolarDiscPoly u v : ℚ) = r ^ 2 := by
  obtain ⟨g, u0, v0, hg_pos, hu0, hv0, hcop⟩ := extract_coprime_pair hne
  have hcop3 : ¬ ((3 : ℤ) ∣ u0 ∧ (3 : ℤ) ∣ v0) := hcop 3 (by decide)
  have hhomog : apolarDiscPoly u v = (g : ℤ) ^ 4 * apolarDiscPoly u0 v0 := by
    unfold apolarDiscPoly
    rw [hu0, hv0]
    ring
  rintro ⟨r, hr⟩
  have hg_q_ne : ((g : ℚ) ^ 2) ≠ 0 := by positivity
  refine not_neg_twelve_mul_sq_of_dichotomy (apolarDiscPoly_mod_27_dichotomy hcop3)
    ⟨r / ((g : ℚ) ^ 2), ?_⟩
  rw [div_pow, ← hr, hhomog]
  push_cast
  field_simp [hg_q_ne]

/-- Equivalent `-3` scaling form: `(u^4 - 2244674 u^2 v^2 + 577 v^4)` is never `-3` times a
rational square for `(u, v) ∈ ℤ² \ {(0, 0)}`. -/
theorem apolarDiscPoly_not_neg_three_mul_rat_sq {u v : ℤ} (hne : u ≠ 0 ∨ v ≠ 0) :
    ¬ ∃ r : ℚ, (-3 : ℚ) * (apolarDiscPoly u v : ℚ) = r ^ 2 := by
  rintro ⟨r, hr⟩
  exact apolarDiscPoly_not_neg_twelve_mul_rat_sq hne ⟨2 * r, by linarith⟩

/-! ## Proposition 9.2 & Lemma 9.4(ii): Bilinear Weyl Differencing and `A_2`-Fold Resultant -/

/-- **Proposition 9.2 (`prop:weyl2d`, first variable-separating difference in `b`)**:
`Q(a, b_1) - Q(a, b_2)` cancels `577 a^4` and is purely quadratic in `a`. -/
theorem quarticQ_bilinear_diff (a b1 b2 : ℤ) :
    quarticQ a b1 - quarticQ a b2 = (b1 ^ 4 - b2 ^ 4) - 2 * (b1 ^ 2 - b2 ^ 2) * a ^ 2 := by
  unfold quarticQ
  ring

/-- **Proposition 9.2 (`prop:weyl2d`, double Weyl difference factorization)**:
differencing once in `b` and once in `a` factors completely into linear differences. -/
theorem quarticQ_second_weyl_diff (a1 a2 b1 b2 : ℤ) :
    (quarticQ a1 b1 - quarticQ a1 b2) - (quarticQ a2 b1 - quarticQ a2 b2) =
      -2 * (b1 - b2) * (b1 + b2) * (a1 - a2) * (a1 + a2) := by
  unfold quarticQ
  ring

/-- The homogeneous quartic `A_2`-fold resultant `F_fold(h_1, h_2)` of Lemma 9.4(ii). -/
def foldQuarticF (h1 h2 : ℤ) : ℤ :=
  let A := 1731 * h1 ^ 2 + 577 * h2 ^ 2
  let B := 5189 * h1 ^ 2 - h2 ^ 2
  A ^ 2 - 1730 * A * B + 577 * B ^ 2

/-- `5189` is prime (`Lemma 9.4(ii)`). -/
theorem prime_5189 : Nat.Prime 5189 := by
  norm_num

/-- **Lemma 9.4(ii)**: `F_fold(h_1, h_2) ≠ 0` for every `(h_1, h_2) ∈ ℤ² \ {(0, 0)}`. -/
theorem foldQuarticF_ne_zero {h1 h2 : ℤ} (hne : h1 ≠ 0 ∨ h2 ≠ 0) :
    foldQuarticF h1 h2 ≠ 0 := by
  intro hzero
  set A := 1731 * h1 ^ 2 + 577 * h2 ^ 2
  set B := 5189 * h1 ^ 2 - h2 ^ 2
  have hcomp : (2 * A - 1730 * B) ^ 2 - 1298 * (48 * B) ^ 2 = 4 * foldQuarticF h1 h2 := by
    unfold foldQuarticF
    dsimp only
    ring
  rw [hzero] at hcomp
  have hp11 : Nat.Prime 11 := by norm_num
  have h11 : ¬ ∃ x y : ℤ, y ≠ 0 ∧ x ^ 2 = 1298 * y ^ 2 := by
    rintro ⟨x, y, hy, hxy⟩
    obtain ⟨g, x0, y0, hg, hx0, hy0, hcop⟩ := extract_coprime_pair (Or.inr hy)
    have hcop11 : ¬ ((11 : ℤ) ∣ x0 ∧ (11 : ℤ) ∣ y0) := hcop 11 (by decide)
    have hg2_ne : (g : ℤ) ^ 2 ≠ 0 := by positivity
    have hx0y0 : x0 ^ 2 = 1298 * y0 ^ 2 := by
      apply mul_left_cancel₀ hg2_ne
      calc
        (g : ℤ) ^ 2 * x0 ^ 2 = ((g : ℤ) * x0) ^ 2 := by ring
        _ = x ^ 2 := by rw [← hx0]
        _ = 1298 * y ^ 2 := hxy
        _ = 1298 * ((g : ℤ) * y0) ^ 2 := by rw [← hy0]
        _ = (g : ℤ) ^ 2 * (1298 * y0 ^ 2) := by ring
    have h11_x0 : (11 : ℤ) ∣ x0 :=
      prime_int_dvd_of_dvd_sq hp11 ⟨118 * y0 ^ 2, by push_cast; linarith⟩
    rcases h11_x0 with ⟨x1, rfl⟩
    have h11_118y : (11 : ℤ) ∣ 118 * y0 ^ 2 := ⟨x1 ^ 2, by linarith⟩
    have h11_y02 : (11 : ℤ) ∣ y0 ^ 2 := by
      rcases prime_int_dvd_mul hp11 h11_118y with h118 | hy2
      · omega
      · exact hy2
    exact hcop11 ⟨⟨x1, rfl⟩, prime_int_dvd_of_dvd_sq hp11 h11_y02⟩
  have hB0 : B = 0 := by
    by_contra hBne
    exact h11 ⟨2 * A - 1730 * B, 48 * B, by omega, by linarith⟩
  have h5189 : ¬ ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ 5189 * x ^ 2 = y ^ 2 := by
    rintro ⟨x, y, hxy_ne, hxy⟩
    obtain ⟨g, x0, y0, hg, hx0, hy0, hcop⟩ := extract_coprime_pair hxy_ne
    have hcop_p : ¬ ((5189 : ℤ) ∣ x0 ∧ (5189 : ℤ) ∣ y0) := hcop 5189 (by decide)
    have hg2_ne : (g : ℤ) ^ 2 ≠ 0 := by positivity
    have hx0y0 : 5189 * x0 ^ 2 = y0 ^ 2 := by
      apply mul_left_cancel₀ hg2_ne
      calc
        (g : ℤ) ^ 2 * (5189 * x0 ^ 2) = 5189 * ((g : ℤ) * x0) ^ 2 := by ring
        _ = 5189 * x ^ 2 := by rw [← hx0]
        _ = y ^ 2 := hxy
        _ = ((g : ℤ) * y0) ^ 2 := by rw [← hy0]
        _ = (g : ℤ) ^ 2 * y0 ^ 2 := by ring
    have hp_y0 : (5189 : ℤ) ∣ y0 := prime_int_dvd_of_dvd_sq prime_5189 ⟨x0 ^ 2, hx0y0.symm⟩
    rcases hp_y0 with ⟨y1, rfl⟩
    have hp_x0 : (5189 : ℤ) ∣ x0 :=
      prime_int_dvd_of_dvd_sq prime_5189 ⟨y1 ^ 2, by push_cast; linarith⟩
    exact hcop_p ⟨hp_x0, ⟨y1, rfl⟩⟩
  exact h5189 ⟨h1, h2, hne, by linarith⟩

/-! ## Proposition 10.18: Inhomogeneous K3 Pencil Elimination -/

/-- **Proposition 10.18(i) (`prop:K3-reciprocity`, inhomogeneous K3 pencil elimination)**:
if `d k_1 = Q(a_1, b_1) - 576 n` and `d k_2 = Q(a_2, b_2) - 576 n`, eliminating the shared
modulus `d` places `(a_1, b_1, a_2, b_2)` on `k_2 Q(a_1, b_1) - k_1 Q(a_2, b_2) = 576 n (k_2 - k_1)`. -/
theorem inhomogeneous_K3_pencil_elimination {d k1 k2 a1 b1 a2 b2 n : ℤ}
    (h1 : d * k1 = quarticQ a1 b1 - 576 * n)
    (h2 : d * k2 = quarticQ a2 b2 - 576 * n) :
    k2 * quarticQ a1 b1 - k1 * quarticQ a2 b2 = 576 * n * (k2 - k1) := by
  linear_combination -k2 * h1 + k1 * h2

/-- **Proposition 10.21(iii) (`prop:comp-K3`, composite-modulus `d = m_j q` switched K3 pencil)**:
if `(m_1 q) u_1 = Q(a_1, b_1) - 576 n` and `(m_2 q) u_2 = Q(a_2, b_2) - 576 n`, eliminating the
shared progression modulus `q` places `(a_1, b_1, a_2, b_2)` on the switched composite K3 pencil
`(m_2 u_2) Q(a_1, b_1) - (m_1 u_1) Q(a_2, b_2) = 576 n (m_2 u_2 - m_1 u_1)`. -/
theorem composite_K3_pencil_elimination {m1 m2 q u1 u2 a1 b1 a2 b2 n : ℤ}
    (h1 : (m1 * q) * u1 = quarticQ a1 b1 - 576 * n)
    (h2 : (m2 * q) * u2 = quarticQ a2 b2 - 576 * n) :
    (m2 * u2) * quarticQ a1 b1 - (m1 * u1) * quarticQ a2 b2 =
      576 * n * (m2 * u2 - m1 * u1) := by
  linear_combination -(m2 * u2) * h1 + (m1 * u1) * h2

/-! ## Proposition 10.20: One-Dimensional Fiber Collision Rigidity and `L¹`-Collapse -/

/-- **Proposition 10.20(i) (Vertical fiber quartic factorization)**:
`Q(a, b_1) - Q(a, b_2) = (b_1 - b_2)(b_1 + b_2)(b_1^2 + b_2^2 - 2 a^2)`. -/
theorem quarticQ_vertical_fiber_factor (a b1 b2 : ℤ) :
    quarticQ a b1 - quarticQ a b2 = (b1 - b2) * (b1 + b2) * (b1 ^ 2 + b2 ^ 2 - 2 * a ^ 2) := by
  unfold quarticQ
  ring

/-- **Proposition 10.20(i) (Vertical fiber `y_1 + y_2` factorization)**:
when `24 y_j = b_j^2 - a^2`, `Q(a, b_1) - Q(a, b_2) = 24 (b_1 - b_2)(b_1 + b_2)(y_1 + y_2)`. -/
theorem quarticQ_vertical_fiber_y_sum {a b1 b2 y1 y2 : ℤ}
    (hy1 : 24 * y1 = b1 ^ 2 - a ^ 2) (hy2 : 24 * y2 = b2 ^ 2 - a ^ 2) :
    quarticQ a b1 - quarticQ a b2 = 24 * (b1 - b2) * (b1 + b2) * (y1 + y2) := by
  rw [quarticQ_vertical_fiber_factor]
  have hsum : b1 ^ 2 + b2 ^ 2 - 2 * a ^ 2 = 24 * (y1 + y2) := by linarith
  rw [hsum]
  ring

/-- **Proposition 10.20(i) (Horizontal fiber quartic factorization)**:
`Q(a_1, b) - Q(a_2, b) = (a_1 - a_2)(a_1 + a_2)(577 (a_1^2 + a_2^2) - 2 b^2)`. -/
theorem quarticQ_horizontal_fiber_factor (a1 a2 b : ℤ) :
    quarticQ a1 b - quarticQ a2 b =
      (a1 - a2) * (a1 + a2) * (577 * (a1 ^ 2 + a2 ^ 2) - 2 * b ^ 2) := by
  unfold quarticQ
  ring

/-- **Proposition 10.20(i)(a) (Automatic mod-`p` partner congruence)**:
if `Q(a, b_1) ≡ 576 n (mod p)` and `b_1^2 + b_2^2 ≡ 2 a^2 (mod p)`, then automatically
`Q(a, b_2) ≡ 576 n (mod p)`. -/
theorem quarticQ_mod_p_partner_congruence {p a b1 b2 n : ℤ}
    (h1 : p ∣ (quarticQ a b1 - 576 * n))
    (h2 : p ∣ (b1 ^ 2 + b2 ^ 2 - 2 * a ^ 2)) :
    p ∣ (quarticQ a b2 - 576 * n) := by
  rcases h1 with ⟨u, hu⟩
  rcases h2 with ⟨v, hv⟩
  refine ⟨u - (b1 - b2) * (b1 + b2) * v, ?_⟩
  have hfac := quarticQ_vertical_fiber_factor a b1 b2
  linear_combination hu - hfac + (b1 - b2) * (b1 + b2) * hv.symm

/-- **Proposition 10.20(i) (Sharp vertical collision range on `[L/4, L/2] × [L/2, 3L/2]`)**:
for any `a ∈ [L/4, L/2]` and distinct `b_1 ≠ b_2` in `[L/2, 3L/2]` (`L > 0`) with
`24 y_j = b_j^2 - a^2`, one has `0 < y_1 + y_2 < (35 / 192) L^2`. -/
theorem vertical_collision_y_sum_bounds {a b1 b2 y1 y2 L : ℚ}
    (hL : 0 < L)
    (ha1 : L / 4 ≤ a) (ha2 : a ≤ L / 2)
    (hb1_lo : L / 2 ≤ b1) (hb1_hi : b1 ≤ 3 * L / 2)
    (hb2_lo : L / 2 ≤ b2) (hb2_hi : b2 ≤ 3 * L / 2)
    (hne : b1 ≠ b2)
    (hy1 : 24 * y1 = b1 ^ 2 - a ^ 2)
    (hy2 : 24 * y2 = b2 ^ 2 - a ^ 2) :
    0 < y1 + y2 ∧ y1 + y2 < (35 / 192 : ℚ) * L ^ 2 := by
  have ha_sq_lo : (L / 4) ^ 2 ≤ a ^ 2 := by nlinarith
  have ha_sq_hi : a ^ 2 ≤ (L / 2) ^ 2 := by nlinarith
  have hsum24 : 24 * (y1 + y2) = b1 ^ 2 + b2 ^ 2 - 2 * a ^ 2 := by linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hb2_strict_lo : L / 2 < b2 := lt_of_le_of_lt hb1_lo hlt
    have hb1_strict_hi : b1 < 3 * L / 2 := lt_of_lt_of_le hlt hb2_hi
    have hpos24 : 0 < 24 * (y1 + y2) := by nlinarith
    have hhi24 : 24 * (y1 + y2) < (35 / 8 : ℚ) * L ^ 2 := by nlinarith
    exact ⟨by linarith, by linarith⟩
  · have hb1_strict_lo : L / 2 < b1 := lt_of_le_of_lt hb2_lo hgt
    have hb2_strict_hi : b2 < 3 * L / 2 := lt_of_lt_of_le hgt hb1_hi
    have hpos24 : 0 < 24 * (y1 + y2) := by nlinarith
    have hhi24 : 24 * (y1 + y2) < (35 / 8 : ℚ) * L ^ 2 := by nlinarith
    exact ⟨by linarith, by linarith⟩

/-- **Proposition 10.20(ii) (Exact 1D fiber `L¹`-collapse identity)**:
when `0 ≤ N_b g_a(p) ≤ 1` for every `a ∈ I_a` (in particular for `p > 4 N_b` since `g_a(p) ≤ 4 / p`),
`∑_{a ∈ I_a} |A_p(a) - N_b g_a(p)| = ∑ A_p(a) + N_b ∑ g_a(p) - 2 N_b ∑_{A_p(a) ≥ 1} g_a(p)`. -/
theorem fiber_L1_collapse_identity {α : Type*} [DecidableEq α]
    (Ia : Finset α) (Ap : α → ℕ) (ga : α → ℚ) (Nb : ℚ)
    (hNb_lo : ∀ a ∈ Ia, 0 ≤ Nb * ga a)
    (hNb_hi : ∀ a ∈ Ia, Nb * ga a ≤ 1) :
    (∑ a ∈ Ia, |(Ap a : ℚ) - Nb * ga a|) =
      (∑ a ∈ Ia, (Ap a : ℚ)) + Nb * (∑ a ∈ Ia, ga a) -
      2 * Nb * (∑ a ∈ Ia.filter (fun a => 1 ≤ Ap a), ga a) := by
  have hpoint : ∀ a ∈ Ia,
      |(Ap a : ℚ) - Nb * ga a| =
        (Ap a : ℚ) + Nb * ga a - 2 * Nb * (if 1 ≤ Ap a then ga a else 0) := by
    intro a ha
    by_cases h1 : 1 ≤ Ap a
    · have hAp1 : (1 : ℚ) ≤ (Ap a : ℚ) := by exact_mod_cast h1
      have hnonneg : 0 ≤ (Ap a : ℚ) - Nb * ga a := by linarith [hNb_hi a ha]
      simp only [h1, ↓reduceIte, abs_of_nonneg hnonneg]
      ring
    · have hAp0 : Ap a = 0 := by omega
      simp only [hAp0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (hNb_lo a ha)]
      norm_num
  rw [Finset.sum_congr rfl hpoint]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_filter]

/-- **Proposition 10.20(ii) (1D fiber `L¹`-collapse lower bound)**:
for `p > 4 N_b > 0` and `0 ≤ g_a(p) ≤ 4 / p`,
`∑_{a ∈ I_a} |A_p(a) - N_b g_a(p)| ≥ (1 - 8 N_b / p) ∑ A_p(a) + N_b ∑ g_a(p)`. -/
theorem fiber_L1_collapse_lower_bound {α : Type*} [DecidableEq α]
    (Ia : Finset α) (Ap : α → ℕ) (ga : α → ℚ) (Nb p : ℚ)
    (hNb : 0 < Nb) (hp : 4 * Nb < p)
    (hga_lo : ∀ a ∈ Ia, 0 ≤ ga a)
    (hga_hi : ∀ a ∈ Ia, ga a ≤ 4 / p) :
    (1 - 8 * Nb / p) * (∑ a ∈ Ia, (Ap a : ℚ)) + Nb * (∑ a ∈ Ia, ga a) ≤
      (∑ a ∈ Ia, |(Ap a : ℚ) - Nb * ga a|) := by
  have hp_pos : 0 < p := by linarith
  have hlo : ∀ a ∈ Ia, 0 ≤ Nb * ga a := fun a ha => mul_nonneg hNb.le (hga_lo a ha)
  have hhi : ∀ a ∈ Ia, Nb * ga a ≤ 1 := by
    intro a ha
    calc
      Nb * ga a ≤ Nb * (4 / p) := mul_le_mul_of_nonneg_left (hga_hi a ha) hNb.le
      _ = 4 * Nb / p := by ring
      _ ≤ 1 := (div_le_one hp_pos).mpr hp.le
  rw [fiber_L1_collapse_identity Ia Ap ga Nb hlo hhi]
  have hsub : ∑ a ∈ Ia.filter (fun a => 1 ≤ Ap a), ga a ≤
      (4 / p) * (∑ a ∈ Ia, (Ap a : ℚ)) := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    by_cases h1 : 1 ≤ Ap a
    · simp only [h1, ↓reduceIte]
      have hAp1 : (1 : ℚ) ≤ (Ap a : ℚ) := by exact_mod_cast h1
      calc
        ga a ≤ (4 / p) * 1 := by simpa using hga_hi a ha
        _ ≤ (4 / p) * (Ap a : ℚ) :=
          mul_le_mul_of_nonneg_left hAp1 (div_nonneg (by norm_num) hp_pos.le)
    · simp only [h1, ↓reduceIte]
      exact mul_nonneg (div_nonneg (by norm_num) hp_pos.le) (Nat.cast_nonneg _)
  have hmul : 2 * Nb * (∑ a ∈ Ia.filter (fun a => 1 ≤ Ap a), ga a) ≤
      (8 * Nb / p) * (∑ a ∈ Ia, (Ap a : ℚ)) := by
    calc
      2 * Nb * (∑ a ∈ Ia.filter (fun a => 1 ≤ Ap a), ga a)
          ≤ 2 * Nb * ((4 / p) * (∑ a ∈ Ia, (Ap a : ℚ))) :=
            mul_le_mul_of_nonneg_left hsub (by linarith)
      _ = (8 * Nb / p) * (∑ a ∈ Ia, (Ap a : ℚ)) := by ring
  linarith

/-! ## Proposition 10.21: Second-Difference Reduction and Mod-`p` Parseval Integrality Floor -/

/-- **Proposition 10.21(i) (`prop:vdc-barrier`, second-difference quadratic reduction)**:
`Δ_{r_1} Δ_{r_2} Q(a, b) = 4 r_1 r_2 (3 b^2 + 3(r_1 + r_2) b + r_1^2 + r_2^2 + (3/2) r_1 r_2 - a^2)`. -/
theorem quarticQ_second_diff_b (a b r1 r2 : ℚ) :
    (quarticQ_rat a (b + r1 + r2) - quarticQ_rat a (b + r1) -
      quarticQ_rat a (b + r2) + quarticQ_rat a b) =
      4 * r1 * r2 *
        (3 * b ^ 2 + 3 * (r1 + r2) * b + r1 ^ 2 + r2 ^ 2 + (3 / 2 : ℚ) * r1 * r2 - a ^ 2) := by
  unfold quarticQ_rat
  ring

/-- **Proposition 10.21(i) (Supporting-tangent algebraic identity)**:
`(c - q - θ)^2 - ((1 - 2θ)(c - q) + θ^2) = (c - q)(c - q - 1)`. -/
theorem supporting_tangent_identity (c q : ℤ) (theta : ℚ) :
    ((c : ℚ) - (q : ℚ) - theta) ^ 2 - ((1 - 2 * theta) * ((c : ℚ) - (q : ℚ)) + theta ^ 2) =
      ((c : ℚ) - (q : ℚ)) * ((c : ℚ) - (q : ℚ) - 1) := by
  ring

/-- **Proposition 10.21(i) (Integer supporting-tangent non-negativity)**:
for all integers `c, q ∈ ℤ`, `(c - q)(c - q - 1) ≥ 0`, hence
`(c - q - θ)^2 ≥ (1 - 2θ)(c - q) + θ^2`. -/
theorem supporting_tangent_nonneg (c q : ℤ) (theta : ℚ) :
    (1 - 2 * theta) * ((c : ℚ) - (q : ℚ)) + theta ^ 2 ≤ ((c : ℚ) - (q : ℚ) - theta) ^ 2 := by
  have hprod : (0 : ℤ) ≤ (c - q) * (c - q - 1) := by
    by_cases h : c - q ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hprod_q : (0 : ℚ) ≤ ((c : ℚ) - (q : ℚ)) * ((c : ℚ) - (q : ℚ) - 1) := by
    exact_mod_cast hprod
  linarith [supporting_tangent_identity c q theta]

/-- **Proposition 10.21(i) (`prop:vdc-barrier`, Mod-`p` Parseval Integrality Floor)**:
for every modulus `p ≥ 1` (`[NeZero p]`) and non-negative integer fiber counts `c : ZMod p → ℕ`
summing to `X`, putting `θ_p = {X / p} = (X % p) / p`, one has
`∑_{r : ZMod p} (c_r - X / p)^2 ≥ p θ_p (1 - θ_p)`. -/
theorem mod_p_parseval_integrality_floor (p : ℕ) [hp_nz : NeZero p]
    (c : ZMod p → ℕ) (X : ℕ) (hsum : ∑ r : ZMod p, c r = X) :
    let theta : ℚ := ((X % p : ℕ) : ℚ) / (p : ℚ)
    (p : ℚ) * theta * (1 - theta) ≤ ∑ r : ZMod p, ((c r : ℚ) - (X : ℚ) / (p : ℚ)) ^ 2 := by
  dsimp only
  have hp : 0 < p := Nat.pos_of_ne_zero hp_nz.out
  set q : ℕ := X / p
  set R : ℕ := X % p
  set theta : ℚ := (R : ℚ) / (p : ℚ)
  have hp_q_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hdiv_nat : p * q + R = X := Nat.div_add_mod X p
  have hX_div_p : (X : ℚ) / (p : ℚ) = (q : ℚ) + theta := by
    have hcast : (X : ℚ) = (p : ℚ) * (q : ℚ) + (R : ℚ) := by exact_mod_cast hdiv_nat.symm
    rw [hcast]
    unfold theta
    field_simp [hp_q_ne]
  have hsum_q : (∑ r : ZMod p, (c r : ℚ)) = (X : ℚ) := by
    exact_mod_cast hsum
  have hpoint : ∀ r ∈ (Finset.univ : Finset (ZMod p)),
      (1 - 2 * theta) * ((c r : ℚ) - (q : ℚ)) + theta ^ 2 ≤
        ((c r : ℚ) - (X : ℚ) / (p : ℚ)) ^ 2 := by
    intro r _
    rw [hX_div_p, show (c r : ℚ) - ((q : ℚ) + theta) = ((c r : ℤ) : ℚ) - ((q : ℤ) : ℚ) - theta by
      push_cast; ring]
    simpa using supporting_tangent_nonneg (c r : ℤ) (q : ℤ) theta
  have hsum_le := Finset.sum_le_sum hpoint
  have hlhs : (∑ r : ZMod p, ((1 - 2 * theta) * ((c r : ℚ) - (q : ℚ)) + theta ^ 2)) =
      (p : ℚ) * theta * (1 - theta) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_q]
    have hq_sum : (∑ _r : ZMod p, (q : ℚ)) = (p : ℚ) * (q : ℚ) := by
      simp [ZMod.card p]
    have hth_sum : (∑ _r : ZMod p, theta ^ 2) = (p : ℚ) * theta ^ 2 := by
      simp [ZMod.card p]
    rw [hq_sum, hth_sum]
    have hR : (X : ℚ) - (p : ℚ) * (q : ℚ) = (p : ℚ) * theta := by
      have hcast : (X : ℚ) = (p : ℚ) * (q : ℚ) + (R : ℚ) := by exact_mod_cast hdiv_nat.symm
      unfold theta
      rw [hcast]
      field_simp [hp_q_ne]
      ring
    rw [hR]
    ring
  linarith

end Sun24Conjecture
