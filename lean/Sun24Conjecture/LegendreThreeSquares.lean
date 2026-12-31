module

public import Sun24Conjecture.BasicAndScaling
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section

/-!
# Unconditional Proof of Legendre's Three-Square Theorem

This module proves **Legendre's Three-Square Theorem** completely unconditionally in Lean 4 +
Mathlib4 (`0` `sorry`, `0` custom `axiom`, pure kernel reduction without compiler-trust shortcuts):

> Every natural number `m ∈ ℕ` is a sum of three integer squares `z^2 + w^2 + v^2 = m`
> if and only if `m` is not of the form `4^a (8 b + 7)`.

## Proof Architecture

1. **2-adic necessity (`not_isSumThreeSquares_of_obstruction`)**: induction on `a` via parity descent
   modulo `4` and quadratic residues modulo `8`.
2. **Davenport–Cassels rational-to-integral descent (`int_sum_three_sq_of_mul_sq`)**: if
   `x^2 + y^2 + z^2 = m d^2` in `ℤ` with `d ≥ 1`, centered Euclidean remainders
   `x = d u + x'`, `y = d v + y'`, `z = d w + z'` (`4 x'^2, 4 y'^2, 4 z'^2 ≤ d^2`) satisfy
   `x'^2 + y'^2 + z'^2 = d d'` with `0 ≤ d' ≤ (3/4) d < d`; when `d' > 0`, the explicit integer
   sphere reflection `X = d' u - k x'`, `Y = d' v - k y'`, `Z = d' w - k z'`
   (`k = m - (u^2 + v^2 + w^2)`) satisfies `X^2 + Y^2 + Z^2 = m d'^2`.
3. **Legendre ternary conic solver (`conic_solvable_of_congruences`)**: for non-square `a, m ≥ 2`
   with `a m` non-square, `m ∣ (a + 1)`, and `t^2 ≡ m (mod a)`, finite box pigeonhole on
   `Fin (⌊√m⌋ + 1) × Fin (⌊√(a m)⌋ + 1) × Fin (⌊√a⌋ + 1) → ZMod (a m)` yields `(X, Y, Z) ≠ 0`
   with `a X^2 + Y^2 - m Z^2 ∈ {0, a m}`; the `a m` case reduces immediately to `0` via
   Brahmagupta's identity `(Y Z + a X)^2 + a (Y - X Z)^2 = (Y^2 + a X^2)(Z^2 + a) = m (Z^2 + a)^2`.
4. **Dirichlet prime selection & Jacobi reciprocity (`exists_two_sq_coeff_for_squarefree`)**:
   for squarefree `m ≥ 9` with `m % 8 ∈ {1, 2, 3, 5, 6}`, Dirichlet's theorem on primes in
   arithmetic progression (`Nat.forall_exists_prime_gt_and_modEq`) produces a prime `p > m` with
   `p ≡ 1 (mod 4)` (so `p = u^2 + v^2` by `Nat.Prime.sq_add_sq`) such that `a = p` (when
   `m % 8 ∈ {1, 2, 5, 6}`) or `a = 2 p` (when `m % 8 = 3`) satisfies `m ∣ (a + 1)` and, by Jacobi
   reciprocity, `m` is a square modulo `a`.
-/

namespace Sun24Conjecture

/-! ## Core Three-Square Definitions -/

/-- `m` is a sum of three non-negative squares `z^2 + w^2 + v^2`. -/
def IsSumThreeSquares (m : ℕ) : Prop :=
  ∃ z w v : ℕ, z ^ 2 + w ^ 2 + v ^ 2 = m

/-- `m` is a sum of three strictly positive squares `z^2 + w^2 + v^2` (`z, w, v ≥ 1`). -/
def IsSumThreePosSquares (m : ℕ) : Prop :=
  ∃ z w v : ℕ, 1 ≤ z ∧ 1 ≤ w ∧ 1 ≤ v ∧ z ^ 2 + w ^ 2 + v ^ 2 = m

/-- The 2-adic Legendre obstruction `m = 4^a (8 b + 7)`. -/
def IsLegendreObstruction (m : ℕ) : Prop :=
  ∃ a b : ℕ, m = 4 ^ a * (8 * b + 7)

/-- Alias for `IsLegendreObstruction`: `m` has the 3-square obstruction `4^a (8 b + 7)`. -/
abbrev IsThreeSqObstruction (m : ℕ) : Prop :=
  IsLegendreObstruction m

/-- Legendre's three-square sufficiency property: every `m ≠ 4^a (8 b + 7)` is a sum of 3 squares. -/
def LegendreThreeSquareProp : Prop :=
  ∀ m : ℕ, ¬ IsLegendreObstruction m → IsSumThreeSquares m

end Sun24Conjecture

end

public section

namespace Sun24Conjecture

/-! ## Part 1: 2-Adic Necessity (`IsLegendreObstruction m → ¬ IsSumThreeSquares m`) -/

private lemma sq_mod_eight_three_sq (u : ℕ) :
    u ^ 2 % 8 = 0 ∨ u ^ 2 % 8 = 1 ∨ u ^ 2 % 8 = 4 := by
  have h : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
  rcases h with h0 | h1 | h2 | h3
  · left
    have hu : u = 4 * (u / 4) := by omega
    rw [hu]; ring_nf; omega
  · right; left
    have hu : u = 4 * (u / 4) + 1 := by omega
    rw [hu]; ring_nf; omega
  · right; right
    have hu : u = 4 * (u / 4) + 2 := by omega
    rw [hu]; ring_nf; omega
  · right; left
    have hu : u = 4 * (u / 4) + 3 := by omega
    rw [hu]; ring_nf; omega

private lemma sq_mod_four_three_sq (u : ℕ) : u ^ 2 % 4 = 0 ∨ u ^ 2 % 4 = 1 := by
  have h : u % 2 = 0 ∨ u % 2 = 1 := by omega
  rcases h with h0 | h1
  · left
    have hu : u = 2 * (u / 2) := by omega
    rw [hu]; ring_nf; omega
  · right
    have hu : u = 2 * (u / 2) + 1 := by omega
    rw [hu]; ring_nf; omega

/-- **Unconditional 2-adic three-square obstruction**: no integer of the form `4^a (8 b + 7)`
is a sum of three squares. -/
theorem not_isSumThreeSquares_of_obstruction {m : ℕ} (h : IsLegendreObstruction m) :
    ¬ IsSumThreeSquares m := by
  rcases h with ⟨a, b, rfl⟩
  induction a with
  | zero =>
      rintro ⟨z, w, v, hsum⟩
      have hz := sq_mod_eight_three_sq z
      have hw := sq_mod_eight_three_sq w
      have hv := sq_mod_eight_three_sq v
      omega
  | succ a ih =>
      rintro ⟨z, w, v, hsum⟩
      set t := 4 ^ a * (8 * b + 7)
      have hsum4 : z ^ 2 + w ^ 2 + v ^ 2 = 4 * t := by
        rw [hsum, pow_succ']
        ring
      have hze : z % 2 = 0 := by
        by_contra ho
        have hz1 : z = 2 * (z / 2) + 1 := by omega
        have h1 : z ^ 2 % 4 = 1 := by rw [hz1]; ring_nf; omega
        have hw4 := sq_mod_four_three_sq w
        have hv4 := sq_mod_four_three_sq v
        omega
      have hwe : w % 2 = 0 := by
        by_contra ho
        have hw1 : w = 2 * (w / 2) + 1 := by omega
        have h1 : w ^ 2 % 4 = 1 := by rw [hw1]; ring_nf; omega
        have hz4 := sq_mod_four_three_sq z
        have hv4 := sq_mod_four_three_sq v
        omega
      have hve : v % 2 = 0 := by
        by_contra ho
        have hv1 : v = 2 * (v / 2) + 1 := by omega
        have h1 : v ^ 2 % 4 = 1 := by rw [hv1]; ring_nf; omega
        have hz4 := sq_mod_four_three_sq z
        have hw4 := sq_mod_four_three_sq w
        omega
      set z1 := z / 2
      set w1 := w / 2
      set v1 := v / 2
      have hz2 : z = 2 * z1 := by omega
      have hw2 : w = 2 * w1 := by omega
      have hv2 : v = 2 * v1 := by omega
      refine ih ⟨z1, w1, v1, ?_⟩
      rw [hz2, hw2, hv2] at hsum4
      linarith [show (2 * z1) ^ 2 + (2 * w1) ^ 2 + (2 * v1) ^ 2 =
        4 * (z1 ^ 2 + w1 ^ 2 + v1 ^ 2) by ring]

/-! ## Part 2: Davenport–Cassels Rational-to-Integral Descent -/

private lemma exists_centered_div_rem (x : ℤ) {d : ℕ} (hd : 1 ≤ d) :
    ∃ u x' : ℤ, x = (d : ℤ) * u + x' ∧ 4 * x' ^ 2 ≤ (d : ℤ) ^ 2 := by
  set D : ℤ := (d : ℤ)
  have hD_pos : 0 < D := by omega
  set q0 : ℤ := x / D
  set r0 : ℤ := x % D
  have hdiv : D * q0 + r0 = x := by
    have h := Int.emod_add_mul_ediv x D
    dsimp [q0, r0]
    linarith
  have hr_nonneg : 0 ≤ r0 := Int.emod_nonneg x hD_pos.ne'
  have hr_lt : r0 < D := Int.emod_lt_of_pos x hD_pos
  by_cases hhalf : 2 * r0 ≤ D
  · refine ⟨q0, r0, by omega, ?_⟩
    nlinarith
  · refine ⟨q0 + 1, r0 - D, by linarith, ?_⟩
    nlinarith

/-- **Davenport–Cassels lemma**: if `m d^2` (`d ≥ 1`) is a sum of three integer squares,
then `m` is a sum of three natural-number squares. -/
private lemma int_sum_three_sq_of_mul_sq (m : ℕ) :
    ∀ d : ℕ, 1 ≤ d → (∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (m : ℤ) * (d : ℤ) ^ 2) →
      IsSumThreeSquares m := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd1 hsol
    rcases hsol with ⟨x, y, z, hxyz⟩
    by_cases hd_eq1 : d = 1
    · subst hd_eq1
      refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_⟩
      zify
      simp only [sq_abs]
      simpa using hxyz
    · have hd2 : 2 ≤ d := by omega
      set D : ℤ := (d : ℤ)
      have hD_pos : 0 < D := by omega
      obtain ⟨u, x', hx_eq, hx_bd⟩ := exists_centered_div_rem x hd1
      obtain ⟨v, y', hy_eq, hy_bd⟩ := exists_centered_div_rem y hd1
      obtain ⟨w, z', hz_eq, hz_bd⟩ := exists_centered_div_rem z hd1
      have hsum_bd : 4 * (x' ^ 2 + y' ^ 2 + z' ^ 2) ≤ 3 * D ^ 2 := by linarith
      set d' : ℤ := (m : ℤ) * D - 2 * (x * u + y * v + z * w) + D * (u ^ 2 + v ^ 2 + w ^ 2)
      have hDd' : D * d' = x' ^ 2 + y' ^ 2 + z' ^ 2 := by
        have hx' : x' = x - D * u := by linarith
        have hy' : y' = y - D * v := by linarith
        have hz' : z' = z - D * w := by linarith
        rw [hx', hy', hz']
        unfold d'
        linear_combination -hxyz
      have hd'_nonneg : 0 ≤ d' := by
        have hsq_nonneg : 0 ≤ x' ^ 2 + y' ^ 2 + z' ^ 2 := by positivity
        nlinarith
      have hd'_lt : d' < D := by nlinarith
      by_cases hd'_zero : d' = 0
      · have hsq0 : x' ^ 2 + y' ^ 2 + z' ^ 2 = 0 := by linarith [mul_eq_zero_of_right D hd'_zero]
        have hx'0 : x' = 0 := by nlinarith [sq_nonneg x', sq_nonneg y', sq_nonneg z']
        have hy'0 : y' = 0 := by nlinarith [sq_nonneg x', sq_nonneg y', sq_nonneg z']
        have hz'0 : z' = 0 := by nlinarith [sq_nonneg x', sq_nonneg y', sq_nonneg z']
        have hx_du : x = D * u := by linarith
        have hy_dv : y = D * v := by linarith
        have hz_dw : z = D * w := by linarith
        rw [hx_du, hy_dv, hz_dw] at hxyz
        have huvw : u ^ 2 + v ^ 2 + w ^ 2 = (m : ℤ) * (1 : ℤ) ^ 2 := by nlinarith
        exact ih 1 (by omega) le_rfl ⟨u, v, w, huvw⟩
      · have hd'_pos : 0 < d' := lt_of_le_of_ne hd'_nonneg (Ne.symm hd'_zero)
        set d1 : ℕ := d'.toNat
        have hd1_cast : (d1 : ℤ) = d' := Int.toNat_of_nonneg hd'_nonneg
        have hd1_ge1 : 1 ≤ d1 := by omega
        have hd1_lt : d1 < d := by omega
        set k : ℤ := (m : ℤ) - (u ^ 2 + v ^ 2 + w ^ 2)
        set X : ℤ := d' * u - k * x'
        set Y : ℤ := d' * v - k * y'
        set Z : ℤ := d' * w - k * z'
        refine ih d1 hd1_lt hd1_ge1 ⟨X, Y, Z, ?_⟩
        rw [hd1_cast]
        have hx' : x' = x - D * u := by linarith
        have hy' : y' = y - D * v := by linarith
        have hz' : z' = z - D * w := by linarith
        unfold X Y Z
        rw [hx', hy', hz']
        unfold d' k
        linear_combination ((m : ℤ) - (u ^ 2 + v ^ 2 + w ^ 2)) ^ 2 * hxyz

/-! ## Part 3: Legendre's Ternary Conic Solver via Finite Box Pigeonhole & Brahmagupta -/

private lemma isqrt_sq_lt_of_not_isSquare {n : ℕ} (h : ¬ IsSquare n) :
    (isqrt n) ^ 2 < n := by
  obtain ⟨hlo, _⟩ := isqrt_spec n
  rcases lt_or_eq_of_le hlo with hlt | heq
  · exact hlt
  · exact absurd ⟨isqrt n, by rw [← sq, heq]⟩ h

/-- Helper pigeonhole step on a 3D integer box `[0..A] × [0..B] × [0..C]` modulo `N > 0`. -/
private lemma box_pigeonhole_linear {A B C N : ℕ} (hN : 0 < N)
    (hcard : N < (A + 1) * (B + 1) * (C + 1)) (a_coeff b_coeff : ℤ) :
    ∃ X Y Z : ℤ,
      ¬ (X = 0 ∧ Y = 0 ∧ Z = 0) ∧
      X ^ 2 ≤ (A : ℤ) ^ 2 ∧
      Y ^ 2 ≤ (B : ℤ) ^ 2 ∧
      Z ^ 2 ≤ (C : ℤ) ^ 2 ∧
      (N : ℤ) ∣ (Y + a_coeff * X - b_coeff * Z) := by
  have : NeZero N := ⟨hN.ne'⟩
  let linForm : Fin (A + 1) × Fin (B + 1) × Fin (C + 1) → ℤ :=
    fun p => (p.2.1.val : ℤ) + a_coeff * (p.1.val : ℤ) - b_coeff * (p.2.2.val : ℤ)
  let f : Fin (A + 1) × Fin (B + 1) × Fin (C + 1) → ZMod N :=
    fun p => (linForm p : ZMod N)
  have hf_card : Fintype.card (ZMod N) <
      Fintype.card (Fin (A + 1) × Fin (B + 1) × Fin (C + 1)) := by
    simpa [ZMod.card, mul_assoc] using hcard
  obtain ⟨p1, p2, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hf_card
  set X : ℤ := (p1.1.val : ℤ) - (p2.1.val : ℤ)
  set Y : ℤ := (p1.2.1.val : ℤ) - (p2.2.1.val : ℤ)
  set Z : ℤ := (p1.2.2.val : ℤ) - (p2.2.2.val : ℤ)
  refine ⟨X, Y, Z, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hX0, hY0, hZ0⟩
    apply hne
    rcases p1 with ⟨x1, y1, z1⟩
    rcases p2 with ⟨x2, y2, z2⟩
    dsimp [X, Y, Z] at hX0 hY0 hZ0
    have hx : x1 = x2 := Fin.ext (by omega)
    have hy : y1 = y2 := Fin.ext (by omega)
    have hz : z1 = z2 := Fin.ext (by omega)
    subst hx hy hz
    rfl
  · have h1 : p1.1.val ≤ A := Nat.le_of_lt_succ p1.1.isLt
    have h2 : p2.1.val ≤ A := Nat.le_of_lt_succ p2.1.isLt
    have hbd : -(A : ℤ) ≤ X ∧ X ≤ (A : ℤ) := by unfold X; omega
    nlinarith
  · have h1 : p1.2.1.val ≤ B := Nat.le_of_lt_succ p1.2.1.isLt
    have h2 : p2.2.1.val ≤ B := Nat.le_of_lt_succ p2.2.1.isLt
    have hbd : -(B : ℤ) ≤ Y ∧ Y ≤ (B : ℤ) := by unfold Y; omega
    nlinarith
  · have h1 : p1.2.2.val ≤ C := Nat.le_of_lt_succ p1.2.2.isLt
    have h2 : p2.2.2.val ≤ C := Nat.le_of_lt_succ p2.2.2.isLt
    have hbd : -(C : ℤ) ≤ Z ∧ Z ≤ (C : ℤ) := by unfold Z; omega
    nlinarith
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
    have hdiff : linForm p1 - linForm p2 = Y + a_coeff * X - b_coeff * Z := by
      dsimp [linForm, X, Y, Z]
      ring
    rw [← hdiff, Int.cast_sub]
    exact sub_eq_zero.mpr hfeq

/-- **Finite box pigeonhole + Brahmagupta solver** for the ternary conic `a X^2 + Y^2 = m Z^2`. -/
private lemma conic_solvable_of_congruences {a m : ℕ}
    (ha2 : 2 ≤ a) (hm2 : 2 ≤ m)
    (ha_nsq : ¬ IsSquare a) (hm_nsq : ¬ IsSquare m) (ham_nsq : ¬ IsSquare (a * m))
    (hm_dvd : m ∣ (a + 1))
    (ht : ∃ t : ℤ, (a : ℤ) ∣ (t ^ 2 - (m : ℤ))) :
    ∃ X Y : ℤ, ∃ Z : ℕ, 1 ≤ Z ∧ (a : ℤ) * X ^ 2 + Y ^ 2 = (m : ℤ) * (Z : ℤ) ^ 2 := by
  rcases ht with ⟨t, ht_dvd⟩
  have ham_pos : 0 < a * m := by positivity
  obtain ⟨A, hA_lt, hA_hi⟩ : ∃ A : ℕ, A ^ 2 < m ∧ m < (A + 1) ^ 2 :=
    ⟨isqrt m, isqrt_sq_lt_of_not_isSquare hm_nsq, (isqrt_spec m).2⟩
  obtain ⟨B, hB_lt, hB_hi⟩ : ∃ B : ℕ, B ^ 2 < a * m ∧ a * m < (B + 1) ^ 2 :=
    ⟨isqrt (a * m), isqrt_sq_lt_of_not_isSquare ham_nsq, (isqrt_spec (a * m)).2⟩
  obtain ⟨C, hC_lt, hC_hi⟩ : ∃ C : ℕ, C ^ 2 < a ∧ a < (C + 1) ^ 2 :=
    ⟨isqrt a, isqrt_sq_lt_of_not_isSquare ha_nsq, (isqrt_spec a).2⟩
  have hprod_sq : (a * m) ^ 2 < ((A + 1) * (B + 1) * (C + 1)) ^ 2 := by
    have h1 : m * (a * m) < (A + 1) ^ 2 * (B + 1) ^ 2 :=
      Nat.mul_lt_mul'' hA_hi hB_hi
    have h2 : (m * (a * m)) * a < ((A + 1) ^ 2 * (B + 1) ^ 2) * (C + 1) ^ 2 :=
      Nat.mul_lt_mul'' h1 hC_hi
    calc
      (a * m) ^ 2 = (m * (a * m)) * a := by ring
      _ < ((A + 1) ^ 2 * (B + 1) ^ 2) * (C + 1) ^ 2 := h2
      _ = ((A + 1) * (B + 1) * (C + 1)) ^ 2 := by ring
  have hcard_lt : a * m < (A + 1) * (B + 1) * (C + 1) := by
    by_contra hge
    have hle : ((A + 1) * (B + 1) * (C + 1)) ^ 2 ≤ (a * m) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    omega
  obtain ⟨X, Y, Z, hnot_zero, hX_leA, hY_leB, hZ_leC, ham_dvd_L⟩ :=
    box_pigeonhole_linear ham_pos hcard_lt (a : ℤ) (((a : ℤ) + 1) * t)
  set L : ℤ := Y + (a : ℤ) * X - ((a : ℤ) + 1) * t * Z
  have ha_dvd_L : (a : ℤ) ∣ L :=
    dvd_trans ⟨(m : ℤ), by push_cast; ring⟩ ham_dvd_L
  have hm_dvd_L : (m : ℤ) ∣ L :=
    dvd_trans ⟨(a : ℤ), by push_cast; ring⟩ ham_dvd_L
  set Δ : ℤ := (a : ℤ) * X ^ 2 + Y ^ 2 - (m : ℤ) * Z ^ 2
  have ha_dvd_Δ : (a : ℤ) ∣ Δ := by
    rcases ha_dvd_L with ⟨kL, hkL⟩
    rcases ht_dvd with ⟨kt, hkt⟩
    refine ⟨kL * ((a : ℤ) * kL + 2 * (a : ℤ) * (t * Z - X) + 2 * t * Z) +
        (X ^ 2 + (a : ℤ) * (t * Z - X) ^ 2 + 2 * t * Z * (t * Z - X)) + kt * Z ^ 2, ?_⟩
    have hY : Y = (a : ℤ) * kL + (a : ℤ) * (t * Z - X) + t * Z := by
      unfold L at hkL; linarith
    unfold Δ
    rw [hY]
    linear_combination Z ^ 2 * hkt
  have hm_dvd_Δ : (m : ℤ) ∣ Δ := by
    rcases hm_dvd_L with ⟨kL, hkL⟩
    rcases hm_dvd with ⟨q, hq⟩
    have hq_int : (a : ℤ) + 1 = (m : ℤ) * (q : ℤ) := by exact_mod_cast hq
    set M0 : ℤ := kL + (q : ℤ) * (t * Z - X)
    refine ⟨M0 * ((m : ℤ) * M0 + 2 * X) + (q : ℤ) * X ^ 2 - Z ^ 2, ?_⟩
    have hY : Y = (m : ℤ) * M0 + X := by
      unfold M0
      unfold L at hkL
      linear_combination hkL + (t * Z - X) * hq_int
    unfold Δ
    rw [hY]
    linear_combination X ^ 2 * hq_int
  have hcop_am : IsCoprime (a : ℤ) (m : ℤ) := by
    rcases hm_dvd with ⟨q, hq⟩
    refine ⟨-1, (q : ℤ), ?_⟩
    have hq_int : (a : ℤ) + 1 = (m : ℤ) * (q : ℤ) := by exact_mod_cast hq
    linarith
  obtain ⟨r, hr⟩ := hcop_am.mul_dvd ha_dvd_Δ hm_dvd_Δ
  have hX_sq : X ^ 2 < (m : ℤ) :=
    lt_of_le_of_lt hX_leA (by exact_mod_cast hA_lt)
  have hY_sq : Y ^ 2 < (a : ℤ) * (m : ℤ) :=
    lt_of_le_of_lt hY_leB (by exact_mod_cast hB_lt)
  have hZ_sq : Z ^ 2 < (a : ℤ) :=
    lt_of_le_of_lt hZ_leC (by exact_mod_cast hC_lt)
  have ha_pos : (0 : ℤ) < (a : ℤ) := by omega
  have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
  have hΔ_lo : -((a : ℤ) * (m : ℤ)) < Δ := by
    unfold Δ
    nlinarith [sq_nonneg X, sq_nonneg Y]
  have hΔ_hi : Δ < 2 * ((a : ℤ) * (m : ℤ)) := by
    unfold Δ
    nlinarith [sq_nonneg Z]
  have hr_bounds : -1 < r ∧ r < 2 := by
    rw [hr] at hΔ_lo hΔ_hi
    have ham_int_pos : (0 : ℤ) < (a : ℤ) * (m : ℤ) := mul_pos ha_pos hm_pos
    constructor <;> nlinarith
  have hr_cases : r = 0 ∨ r = 1 := by omega
  rcases hr_cases with rfl | rfl
  · have hΔ0 : (a : ℤ) * X ^ 2 + Y ^ 2 = (m : ℤ) * Z ^ 2 := by
      unfold Δ at hr; linarith
    have hZ_ne : Z ≠ 0 := by
      intro hZ0
      rw [hZ0] at hΔ0
      have hX0 : X = 0 := by nlinarith [sq_nonneg X, sq_nonneg Y]
      have hY0 : Y = 0 := by nlinarith [sq_nonneg X, sq_nonneg Y]
      exact hnot_zero ⟨hX0, hY0, hZ0⟩
    refine ⟨X, Y, Z.natAbs, Int.natAbs_pos.mpr hZ_ne, ?_⟩
    rw [Int.natCast_natAbs, sq_abs, hΔ0]
  · have hΔ1 : (a : ℤ) * X ^ 2 + Y ^ 2 = (m : ℤ) * (Z ^ 2 + (a : ℤ)) := by
      unfold Δ at hr; linarith
    set Z0 : ℕ := Z.natAbs ^ 2 + a
    have hZ0_ge1 : 1 ≤ Z0 := by unfold Z0; omega
    have hZ0_cast : (Z0 : ℤ) = Z ^ 2 + (a : ℤ) := by
      unfold Z0; push_cast; rw [sq_abs]
    refine ⟨Y - X * Z, Y * Z + (a : ℤ) * X, Z0, hZ0_ge1, ?_⟩
    rw [hZ0_cast]
    linear_combination (Z ^ 2 + (a : ℤ)) * hΔ1

/-! ## Part 4: Dirichlet Prime Selection and Jacobi Reciprocity -/

private lemma coprime_four_of_odd {m : ℕ} (hm : m % 2 = 1) : Nat.Coprime 4 m := by
  have h2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  simpa using h2.pow_left 2

private lemma coprime_eight_of_odd {m : ℕ} (hm : m % 2 = 1) : Nat.Coprime 8 m := by
  have h2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  simpa using h2.pow_left 3

private lemma coprime_of_mod_pred {c m : ℕ} (hm : 2 ≤ m) (hc : c % m = m - 1) :
    Nat.Coprime c m := by
  refine Nat.coprime_of_dvd' fun p _ hpc hpm => ?_
  have hsum : c + 1 = m * (c / m + 1) := by
    have := Nat.div_add_mod c m
    rw [mul_add, mul_one]
    omega
  have hp_sum : p ∣ c + 1 := by
    rw [hsum]
    exact dvd_mul_of_dvd_left hpm _
  exact (Nat.dvd_add_right hpc).mp hp_sum

private lemma dvd_succ_of_mod_pred {p m : ℕ} (hm : 2 ≤ m) (hpm : p % m = m - 1) :
    m ∣ (p + 1) := by
  refine ⟨p / m + 1, ?_⟩
  have := Nat.div_add_mod p m
  rw [mul_add, mul_one]
  omega

private lemma prime_not_isSquare {p : ℕ} (hp : p.Prime) : ¬ IsSquare p := by
  rintro ⟨r, hr⟩
  have hdvd : r ∣ p := ⟨r, hr⟩
  rcases hp.eq_one_or_self_of_dvd r hdvd with rfl | rfl
  · linarith [hp.two_le]
  · nlinarith [hp.two_le]

private lemma prime_mul_not_isSquare {p k : ℕ} (hp : p.Prime) (hnot : ¬ p ∣ k) :
    ¬ IsSquare (p * k) := by
  rintro ⟨r, hr⟩
  have hp_r2 : p ∣ r * r := ⟨k, hr.symm⟩
  have hp_r : p ∣ r := (hp.dvd_mul.mp hp_r2).elim id id
  rcases hp_r with ⟨r1, rfl⟩
  have hpk : p * k = p * (p * r1 * r1) := by linarith [show (p * r1) * (p * r1) = p * (p * r1 * r1) by ring]
  have hk : k = p * (r1 * r1) := mul_left_cancel₀ hp.ne_zero (by linarith)
  exact hnot ⟨r1 * r1, hk⟩

private lemma mod_dvd_of_jacobiSym_eq_one {p : ℕ} (hp : p.Prime) (m : ℕ)
    (hJ : jacobiSym (m : ℤ) p = 1) :
    ∃ t : ℕ, (p : ℤ) ∣ ((t : ℤ) ^ 2 - (m : ℤ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (((m : ℤ) : ZMod p)) := ZMod.isSquare_of_jacobiSym_eq_one hJ
  rcases hsq with ⟨r, hr⟩
  refine ⟨r.val, ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hr]
  simp

private lemma jacobiSym_mod_neg_one {p m : ℕ} (hdvd : m ∣ (p + 1)) :
    jacobiSym (p : ℤ) m = jacobiSym (-1) m := by
  rcases hdvd with ⟨q, hq⟩
  have h1 : (p : ℤ) = -1 + (m : ℤ) * (q : ℤ) := by
    have : (p : ℤ) + 1 = (m : ℤ) * (q : ℤ) := by exact_mod_cast hq
    linarith
  rw [h1, jacobiSym.mod_left (-1 + (m : ℤ) * (q : ℤ)) m, Int.add_mul_emod_self_left,
    ← jacobiSym.mod_left (-1) m]

private lemma jacobiSym_two_mul_mod_neg_one {p m : ℕ} (hdvd : m ∣ (2 * p + 1)) :
    jacobiSym (2 * (p : ℤ)) m = jacobiSym (-1) m := by
  rcases hdvd with ⟨q, hq⟩
  have h1 : 2 * (p : ℤ) = -1 + (m : ℤ) * (q : ℤ) := by
    have : 2 * (p : ℤ) + 1 = (m : ℤ) * (q : ℤ) := by exact_mod_cast hq
    linarith
  rw [h1, jacobiSym.mod_left (-1 + (m : ℤ) * (q : ℤ)) m, Int.add_mul_emod_self_left,
    ← jacobiSym.mod_left (-1) m]

/-- For every non-square `m ≥ 9` without square divisors `≥ 4` (in particular `4 ∤ m`) and
`m % 8 ≠ 7`, there exists `a ≥ 2` representable as `u^2 + v^2` satisfying all hypotheses of
`conic_solvable_of_congruences`. -/
private lemma exists_two_sq_coeff_for_squarefree {m : ℕ}
    (hm9 : 9 ≤ m) (h4 : ¬ 4 ∣ m) (h7 : m % 8 ≠ 7) :
    ∃ a u v : ℕ,
      u ^ 2 + v ^ 2 = a ∧
      2 ≤ a ∧ ¬ IsSquare a ∧ ¬ IsSquare (a * m) ∧
      m ∣ (a + 1) ∧
      ∃ t : ℤ, (a : ℤ) ∣ (t ^ 2 - (m : ℤ)) := by
  have hcases : m % 4 = 1 ∨ m % 8 = 2 ∨ m % 8 = 6 ∨ m % 8 = 3 := by omega
  rcases hcases with hm4_1 | hm8_2 | hm8_6 | hm8_3
  · -- Case 1: m ≡ 1 (mod 4)
    have hcop : Nat.Coprime 4 m := coprime_four_of_odd (by omega)
    let crt := Nat.chineseRemainder hcop 1 (m - 1)
    set c : ℕ := crt.val
    have hc4 : c % 4 = 1 := by simpa [Nat.ModEq] using crt.property.1
    have hcm : c % m = m - 1 := by
      have h := crt.property.2
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : m - 1 < m)] using h
    have hcop_c : c.Coprime (4 * m) :=
      Nat.Coprime.mul_right (coprime_four_of_odd (by omega)).symm (coprime_of_mod_pred (by omega) hcm)
    obtain ⟨p, hpm, hp, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq m (by omega : 4 * m ≠ 0) hcop_c
    have hp4 : p % 4 = 1 := by
      have h := hp_mod.of_dvd (dvd_mul_right 4 m)
      simpa [Nat.ModEq, hc4] using h
    have hpm_mod : p % m = m - 1 := by
      have h := hp_mod.of_dvd (dvd_mul_left m 4)
      simpa [Nat.ModEq, hcm] using h
    have hm_dvd_p1 : m ∣ (p + 1) := dvd_succ_of_mod_pred (by omega) hpm_mod
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    have hnot_pm : ¬ p ∣ m := Nat.not_dvd_of_pos_of_lt (by omega) hpm
    have hJ : jacobiSym (m : ℤ) p = 1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four hm4_1 (Nat.odd_iff.mpr (by omega)),
        jacobiSym_mod_neg_one hm_dvd_p1,
        jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
        ZMod.χ₄_nat_one_mod_four hm4_1]
    obtain ⟨t0, ht0⟩ := mod_dvd_of_jacobiSym_eq_one hp m hJ
    exact ⟨p, u, v, huv, hp.two_le, prime_not_isSquare hp,
      prime_mul_not_isSquare hp hnot_pm, hm_dvd_p1, ⟨(t0 : ℤ), ht0⟩⟩
  · -- Case 2: m ≡ 2 (mod 8), m = 2 m' with m' ≡ 1 (mod 4)
    set m' : ℕ := m / 2
    have hm_eq : m = 2 * m' := by omega
    have hm'4 : m' % 4 = 1 := by omega
    have hm'_ge : 5 ≤ m' := by omega
    have hcop : Nat.Coprime 8 m' := coprime_eight_of_odd (by omega)
    let crt := Nat.chineseRemainder hcop 1 (m' - 1)
    set c : ℕ := crt.val
    have hc8 : c % 8 = 1 := by simpa [Nat.ModEq] using crt.property.1
    have hcm' : c % m' = m' - 1 := by
      have h := crt.property.2
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : m' - 1 < m')] using h
    have hcop_c : c.Coprime (8 * m') :=
      Nat.Coprime.mul_right (coprime_eight_of_odd (by omega)).symm
        (coprime_of_mod_pred (by omega) hcm')
    obtain ⟨p, hpm, hp, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq m (by omega : 8 * m' ≠ 0) hcop_c
    have hp8 : p % 8 = 1 := by
      have h := hp_mod.of_dvd (dvd_mul_right 8 m')
      simpa [Nat.ModEq, hc8] using h
    have hpm'_mod : p % m' = m' - 1 := by
      have h := hp_mod.of_dvd (dvd_mul_left m' 8)
      simpa [Nat.ModEq, hcm'] using h
    have hm'_dvd_p1 : m' ∣ (p + 1) := dvd_succ_of_mod_pred (by omega) hpm'_mod
    have h2_dvd_p1 : 2 ∣ (p + 1) := ⟨(p + 1) / 2, by omega⟩
    have hcop2m' : Nat.Coprime 2 m' := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hm_dvd_p1 : m ∣ (p + 1) := by
      rw [hm_eq]
      exact hcop2m'.mul_dvd_of_dvd_of_dvd h2_dvd_p1 hm'_dvd_p1
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    have hnot_pm : ¬ p ∣ m := Nat.not_dvd_of_pos_of_lt (by omega) hpm
    have hJ : jacobiSym (m : ℤ) p = 1 := by
      have hm_cast : (m : ℤ) = 2 * (m' : ℤ) := by exact_mod_cast hm_eq
      rw [hm_cast, jacobiSym.mul_left,
        jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),
        ZMod.χ₈_nat_eq_if_mod_eight,
        jacobiSym.quadratic_reciprocity_one_mod_four hm'4 (Nat.odd_iff.mpr (by omega)),
        jacobiSym_mod_neg_one hm'_dvd_p1,
        jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
        ZMod.χ₄_nat_one_mod_four hm'4]
      simp [hp8, show p % 2 ≠ 0 by omega]
    obtain ⟨t0, ht0⟩ := mod_dvd_of_jacobiSym_eq_one hp m hJ
    exact ⟨p, u, v, huv, hp.two_le, prime_not_isSquare hp,
      prime_mul_not_isSquare hp hnot_pm, hm_dvd_p1, ⟨(t0 : ℤ), ht0⟩⟩
  · -- Case 3: m ≡ 6 (mod 8), m = 2 m' with m' ≡ 3 (mod 4)
    set m' : ℕ := m / 2
    have hm_eq : m = 2 * m' := by omega
    have hm'4 : m' % 4 = 3 := by omega
    have hm'_ge : 7 ≤ m' := by omega
    have hcop : Nat.Coprime 8 m' := coprime_eight_of_odd (by omega)
    let crt := Nat.chineseRemainder hcop 5 (m' - 1)
    set c : ℕ := crt.val
    have hc8 : c % 8 = 5 := by simpa [Nat.ModEq] using crt.property.1
    have hcm' : c % m' = m' - 1 := by
      have h := crt.property.2
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : m' - 1 < m')] using h
    have hcop_c : c.Coprime (8 * m') :=
      Nat.Coprime.mul_right (coprime_eight_of_odd (by omega)).symm
        (coprime_of_mod_pred (by omega) hcm')
    obtain ⟨p, hpm, hp, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq m (by omega : 8 * m' ≠ 0) hcop_c
    have hp8 : p % 8 = 5 := by
      have h := hp_mod.of_dvd (dvd_mul_right 8 m')
      simpa [Nat.ModEq, hc8] using h
    have hp4 : p % 4 = 1 := by omega
    have hpm'_mod : p % m' = m' - 1 := by
      have h := hp_mod.of_dvd (dvd_mul_left m' 8)
      simpa [Nat.ModEq, hcm'] using h
    have hm'_dvd_p1 : m' ∣ (p + 1) := dvd_succ_of_mod_pred (by omega) hpm'_mod
    have h2_dvd_p1 : 2 ∣ (p + 1) := ⟨(p + 1) / 2, by omega⟩
    have hcop2m' : Nat.Coprime 2 m' := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hm_dvd_p1 : m ∣ (p + 1) := by
      rw [hm_eq]
      exact hcop2m'.mul_dvd_of_dvd_of_dvd h2_dvd_p1 hm'_dvd_p1
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    have hnot_pm : ¬ p ∣ m := Nat.not_dvd_of_pos_of_lt (by omega) hpm
    have hJ : jacobiSym (m : ℤ) p = 1 := by
      have hm_cast : (m : ℤ) = 2 * (m' : ℤ) := by exact_mod_cast hm_eq
      rw [hm_cast, jacobiSym.mul_left,
        jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),
        ZMod.χ₈_nat_eq_if_mod_eight,
        jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) hp4,
        jacobiSym_mod_neg_one hm'_dvd_p1,
        jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
        ZMod.χ₄_nat_three_mod_four hm'4]
      simp [hp8, show p % 2 ≠ 0 by omega]
    obtain ⟨t0, ht0⟩ := mod_dvd_of_jacobiSym_eq_one hp m hJ
    exact ⟨p, u, v, huv, hp.two_le, prime_not_isSquare hp,
      prime_mul_not_isSquare hp hnot_pm, hm_dvd_p1, ⟨(t0 : ℤ), ht0⟩⟩
  · -- Case 4: m ≡ 3 (mod 8), choose a = 2 p with p ≡ 1 (mod 4) and 2 p ≡ -1 (mod m)
    set r0 : ℕ := m / 2
    have hr0_eq : 2 * r0 + 1 = m := by omega
    have hcop4m : Nat.Coprime 4 m := coprime_four_of_odd (by omega)
    let crt := Nat.chineseRemainder hcop4m 1 r0
    set c : ℕ := crt.val
    have hc4 : c % 4 = 1 := by simpa [Nat.ModEq] using crt.property.1
    have hcm : c % m = r0 := by
      have h := crt.property.2
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : r0 < m)] using h
    have hcop_cm : c.Coprime m := by
      refine Nat.coprime_of_dvd' fun q _ hqc hqm => ?_
      have hq_mod : q ∣ c % m := by
        have hdiv := (Nat.div_add_mod c m).symm
        have hq_mul : q ∣ m * (c / m) := dvd_mul_of_dvd_left hqm _
        have hq_sum : q ∣ m * (c / m) + c % m := hdiv ▸ hqc
        exact (Nat.dvd_add_right hq_mul).mp hq_sum
      rw [hcm] at hq_mod
      have hq2r : q ∣ 2 * r0 := dvd_mul_of_dvd_right hq_mod 2
      have hq1 : q ∣ 2 * r0 + 1 := hr0_eq.symm ▸ hqm
      exact (Nat.dvd_add_right hq2r).mp hq1
    have hcop_c : c.Coprime (4 * m) :=
      Nat.Coprime.mul_right (coprime_four_of_odd (by omega)).symm hcop_cm
    obtain ⟨p, hpm, hp, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq m (by omega : 4 * m ≠ 0) hcop_c
    have hp4 : p % 4 = 1 := by
      have h := hp_mod.of_dvd (dvd_mul_right 4 m)
      simpa [Nat.ModEq, hc4] using h
    have hpm_mod : p % m = r0 := by
      have h := hp_mod.of_dvd (dvd_mul_left m 4)
      simpa [Nat.ModEq, hcm] using h
    have hm_dvd_2p1 : m ∣ (2 * p + 1) := by
      refine ⟨2 * (p / m) + 1, ?_⟩
      have hdiv := Nat.div_add_mod p m
      calc
        2 * p + 1 = 2 * (m * (p / m) + p % m) + 1 := by rw [hdiv]
        _ = 2 * m * (p / m) + (2 * r0 + 1) := by rw [hpm_mod]; ring
        _ = m * (2 * (p / m) + 1) := by rw [hr0_eq]; ring
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    set U : ℕ := u + v
    set V : ℕ := u + v - 2 * min u v
    have hUV : U ^ 2 + V ^ 2 = 2 * p := by
      zify
      have hdiff : ((u + v - 2 * min u v : ℕ) : ℤ) ^ 2 = ((u : ℤ) - (v : ℤ)) ^ 2 := by
        rcases le_total u v with hle | hle
        · rw [min_eq_left hle, show u + v - 2 * u = v - u by omega, Nat.cast_sub hle]; ring
        · rw [min_eq_right hle, show u + v - 2 * v = u - v by omega, Nat.cast_sub hle]
      dsimp [U, V]
      rw [hdiff]
      have huv_int : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast huv
      linarith [show ((u + v : ℕ) : ℤ) ^ 2 + ((u : ℤ) - (v : ℤ)) ^ 2 =
        2 * ((u : ℤ) ^ 2 + (v : ℤ) ^ 2) by push_cast; ring]
    have hnot_p2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have hnot_pm : ¬ p ∣ m := Nat.not_dvd_of_pos_of_lt (by omega) hpm
    have hnot_p2m : ¬ p ∣ (2 * m) := fun hd => (hp.dvd_mul.mp hd).elim hnot_p2 hnot_pm
    have h2p_nsq : ¬ IsSquare (2 * p) := by
      rw [mul_comm]
      exact prime_mul_not_isSquare hp hnot_p2
    have h2pm_nsq : ¬ IsSquare (2 * p * m) := by
      rw [show 2 * p * m = p * (2 * m) by ring]
      exact prime_mul_not_isSquare hp hnot_p2m
    have hJp : jacobiSym (p : ℤ) m = 1 := by
      have hprod := jacobiSym_two_mul_mod_neg_one hm_dvd_2p1
      rw [jacobiSym.mul_left,
        jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),
        ZMod.χ₈_nat_eq_if_mod_eight,
        jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
        ZMod.χ₄_nat_three_mod_four (by omega)] at hprod
      simp [hm8_3, show m % 2 ≠ 0 by omega] at hprod
      linarith
    have hJm : jacobiSym (m : ℤ) p = 1 := by
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) hp4, hJp]
    obtain ⟨t0, ht0⟩ := mod_dvd_of_jacobiSym_eq_one hp m hJm
    set t1 : ℕ := if t0 % 2 = 1 then t0 else t0 + p
    have ht1_odd : t1 % 2 = 1 := by
      unfold t1
      split_ifs with hodd
      · exact hodd
      · omega
    have hp_dvd_t1 : (p : ℤ) ∣ ((t1 : ℤ) ^ 2 - (m : ℤ)) := by
      unfold t1
      split_ifs
      · exact ht0
      · rcases ht0 with ⟨k, hk⟩
        refine ⟨k + 2 * (t0 : ℤ) + (p : ℤ), ?_⟩
        push_cast
        linarith
    have h2_dvd_t1 : (2 : ℤ) ∣ ((t1 : ℤ) ^ 2 - (m : ℤ)) := by
      have ht1_eq : t1 = 2 * (t1 / 2) + 1 := by omega
      refine ⟨2 * ((t1 / 2 : ℕ) : ℤ) ^ 2 + 2 * ((t1 / 2 : ℕ) : ℤ) - ((m / 2 : ℕ) : ℤ), ?_⟩
      have hm_odd : m = 2 * (m / 2) + 1 := by omega
      conv_lhs => rw [ht1_eq, hm_odd]
      push_cast
      ring
    have hcop_2p_int : IsCoprime (2 : ℤ) (p : ℤ) :=
      ⟨-((p / 2 : ℕ) : ℤ), 1, by
        have hp_odd : p = 2 * (p / 2) + 1 := by omega
        push_cast
        omega⟩
    have h2p_dvd : ((2 * p : ℕ) : ℤ) ∣ ((t1 : ℤ) ^ 2 - (m : ℤ)) := by
      simpa using hcop_2p_int.mul_dvd h2_dvd_t1 hp_dvd_t1
    exact ⟨2 * p, U, V, hUV, by omega, h2p_nsq, h2pm_nsq, hm_dvd_2p1, ⟨(t1 : ℤ), h2p_dvd⟩⟩

/-! ## Part 5: Unconditional Proof of Legendre's Three-Square Theorem -/

private lemma obstruction_mul_sq (d : ℕ) :
    ∀ {m1 : ℕ}, 1 ≤ d → IsLegendreObstruction m1 → IsLegendreObstruction (d ^ 2 * m1) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro m1 hd1 hobs
    rcases hobs with ⟨a, b, rfl⟩
    by_cases h2 : 2 ∣ d
    · rcases h2 with ⟨d0, rfl⟩
      have hd0_ge1 : 1 ≤ d0 := by omega
      have hd0_lt : d0 < 2 * d0 := by omega
      have heq : (2 * d0) ^ 2 * (4 ^ a * (8 * b + 7)) =
          d0 ^ 2 * (4 ^ (a + 1) * (8 * b + 7)) := by
        rw [pow_succ']
        ring
      rw [heq]
      exact ih d0 hd0_lt hd0_ge1 ⟨a + 1, b, rfl⟩
    · have hd_sq8 : d ^ 2 % 8 = 1 := by
        have h8 := sq_mod_eight_three_sq d
        have hd_odd : d = 2 * (d / 2) + 1 := by omega
        have hd_sq2 : d ^ 2 % 2 = 1 := by rw [hd_odd]; ring_nf; omega
        omega
      set k : ℕ := d ^ 2 / 8
      have hk : d ^ 2 = 8 * k + 1 := by omega
      refine ⟨a, 8 * k * b + 7 * k + b, ?_⟩
      rw [hk]
      ring

/-- **Legendre's Three-Square Sufficiency Theorem (`0` hypotheses)**:
Every `m ∈ ℕ` not of the form `4^a (8 b + 7)` is a sum of three natural-number squares. -/
theorem legendre_three_squares_prop : LegendreThreeSquareProp := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hnot
    by_cases hm8 : m ≤ 8
    · have hne7 : m ≠ 7 := fun h7 => hnot ⟨0, 0, by omega⟩
      have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, 0, 0, rfl⟩
      · exact ⟨1, 0, 0, rfl⟩
      · exact ⟨1, 1, 0, rfl⟩
      · exact ⟨1, 1, 1, rfl⟩
      · exact ⟨2, 0, 0, rfl⟩
      · exact ⟨2, 1, 0, rfl⟩
      · exact ⟨2, 1, 1, rfl⟩
      · exact ⟨2, 2, 0, rfl⟩
    · have hm9 : 9 ≤ m := by omega
      by_cases hsq_div : ∃ d : ℕ, 2 ≤ d ∧ d ^ 2 ∣ m
      · rcases hsq_div with ⟨d, hd2, m1, rfl⟩
        have hm1_pos : 1 ≤ m1 := by
          rcases Nat.eq_zero_or_pos m1 with rfl | hpos
          · norm_num at hm9
          · exact hpos
        have hd2_ge4 : 4 ≤ d ^ 2 := by nlinarith
        have hm1_lt : m1 < d ^ 2 * m1 := by nlinarith
        have hnot_m1 : ¬ IsLegendreObstruction m1 :=
          fun hobs => hnot (obstruction_mul_sq d (by omega) hobs)
        obtain ⟨z, w, v, hsum⟩ := ih m1 hm1_lt hnot_m1
        refine ⟨d * z, d * w, d * v, ?_⟩
        calc
          (d * z) ^ 2 + (d * w) ^ 2 + (d * v) ^ 2
              = d ^ 2 * (z ^ 2 + w ^ 2 + v ^ 2) := by ring
          _ = d ^ 2 * m1 := by rw [hsum]
      · have hm_nsq : ¬ IsSquare m := by
          rintro ⟨r, rfl⟩
          have hr2 : 2 ≤ r := by nlinarith
          exact hsq_div ⟨r, hr2, 1, by ring⟩
        have h4 : ¬ 4 ∣ m := fun h4m => hsq_div ⟨2, le_rfl, h4m⟩
        have h7 : m % 8 ≠ 7 := fun h7m => hnot ⟨0, m / 8, by omega⟩
        obtain ⟨a, u, v, huv, ha2, ha_nsq, ham_nsq, hm_dvd, ht⟩ :=
          exists_two_sq_coeff_for_squarefree hm9 h4 h7
        obtain ⟨X, Y, Z, hZ1, hconic⟩ :=
          conic_solvable_of_congruences ha2 (by omega) ha_nsq hm_nsq ham_nsq hm_dvd ht
        refine int_sum_three_sq_of_mul_sq m Z hZ1 ⟨(u : ℤ) * X, (v : ℤ) * X, Y, ?_⟩
        have huv_int : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 = (a : ℤ) := by exact_mod_cast huv
        linear_combination X ^ 2 * huv_int + hconic

/-- **Legendre's Three-Square Theorem (`isSumThreeSquares_iff_not_obstruction`)**:
`m ∈ ℕ` is a sum of three integer squares if and only if `m` is not of the form `4^a (8 b + 7)`. -/
theorem isSumThreeSquares_iff_not_obstruction (m : ℕ) :
    IsSumThreeSquares m ↔ ¬ IsLegendreObstruction m :=
  ⟨fun h hobs => not_isSumThreeSquares_of_obstruction hobs h, legendre_three_squares_prop m⟩

/-- **Legendre's Three-Square Theorem (`legendre_three_squares_iff`)**:
`IsSumThreeSquares m ↔ ¬ IsThreeSqObstruction m`. -/
theorem legendre_three_squares_iff (m : ℕ) :
    IsSumThreeSquares m ↔ ¬ IsThreeSqObstruction m :=
  isSumThreeSquares_iff_not_obstruction m

end Sun24Conjecture

end
