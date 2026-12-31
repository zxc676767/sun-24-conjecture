module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.NumberTheory.SumFourSquares
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-!
# Preliminaries, Incomplete Quartic Norm Form, and 2-Adic 16-Scaling Equivalences

This module formalizes §1.1, §2.1 (Lemma 2.1 & Theorem 1.2(i)), and Proposition 3.9(iv) of the
paper on Z.-W. Sun's 24-conjecture (`OEIS A281976`):
* Core representation predicates `IsSun24Rep`, `IsSun24PosRep`, `IsSun24ShiftRep`, `IsTwinRep`,
  `IsSumTwoSquares`, `IsSumTwoPosSquares`, `Admissible`, and `PosAdmissible`;
* Shift function `sShift a b = a^4 + ((b^2 - a^2)/24)^2` and incomplete quartic norm form
  `quarticQ a b = b^4 - 2*a^2*b^2 + 577*a^4`;
* Exact Gaussian-integer norm identity `Zsqrtd.norm (b^2 - (1 + 24i) a^2) = quarticQ a b`
  with `N(1 + 24i) = 1^2 + 24^2 = 577` prime;
* Two-way `16`-scaling equivalences (`IsSun24Rep (16 * n) ↔ IsSun24Rep n`,
  `IsSun24PosRep (16 * n) ↔ IsSun24PosRep n`, `IsSun24ShiftRep c (16 * n) ↔ IsSun24ShiftRep c n`,
  and `16^k`-iterates) via 2-adic four-square descent, together with `t^4`-scaling;
* Quaternionic norm reformulation identity (`Proposition 3.9(iv)`).
-/

namespace Sun24Conjecture

/-! ## Core Definitions -/

/-- `m` is representable as a sum of two non-negative integer squares `z^2 + w^2`. -/
def IsSumTwoSquares (m : ℕ) : Prop :=
  ∃ z w : ℕ, z ^ 2 + w ^ 2 = m

/-- `m` is representable as a sum of two strictly positive integer squares `z^2 + w^2` (`z, w ≥ 1`). -/
def IsSumTwoPosSquares (m : ℕ) : Prop :=
  ∃ z w : ℕ, 1 ≤ z ∧ 1 ≤ w ∧ z ^ 2 + w ^ 2 = m

/-- Sun's 24-conjecture representation predicate: `n = x^2 + y^2 + z^2 + w^2` with `x, y, z, w ∈ ℕ`
such that both `x` and `x + 24y` are perfect squares. -/
def IsSun24Rep (n : ℕ) : Prop :=
  ∃ x y z w : ℕ, IsSquare x ∧ IsSquare (x + 24 * y) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

/-- Strictly positive Sun 24-conjecture predicate (`x, y, z, w ≥ 1`). -/
def IsSun24PosRep (n : ℕ) : Prop :=
  ∃ x y z w : ℕ,
    1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 1 ≤ w ∧
    IsSquare x ∧ IsSquare (x + 24 * y) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

/-- Generalized `c`-shift predicate (`Theorem 3.7`, `c ∈ ℤ`): `n = x^2 + y^2 + z^2 + w^2`
with `x, y, z, w ∈ ℕ` such that both `x` and `x + c y` are squares in `ℤ` (hence non-negative squares). -/
def IsSun24ShiftRep (c : ℤ) (n : ℕ) : Prop :=
  ∃ x y z w : ℕ,
    IsSquare (x : ℤ) ∧ IsSquare ((x : ℤ) + c * (y : ℤ)) ∧
    x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

/-- Untwisted twin predicate (`Proposition 3.9(iii)`): `n = x^2 + y^2 + z^2 + w^2` with both
`x` and `y` perfect squares. -/
def IsTwinRep (n : ℕ) : Prop :=
  ∃ x y z w : ℕ, IsSquare x ∧ IsSquare y ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

/-- Admissible pair `(a, b) ∈ ℕ²`: `a ≤ b` and `24 ∣ (b^2 - a^2)`. -/
def Admissible (a b : ℕ) : Prop :=
  a ≤ b ∧ 24 ∣ (b ^ 2 - a ^ 2)

/-- Strictly positive admissible pair `(a, b) ∈ ℕ²`: `1 ≤ a < b` and `24 ∣ (b^2 - a^2)`,
corresponding bijectively to `x = a^2 ≥ 1` and `y = (b^2 - a^2)/24 ≥ 1`. -/
def PosAdmissible (a b : ℕ) : Prop :=
  1 ≤ a ∧ a < b ∧ 24 ∣ (b ^ 2 - a ^ 2)

/-- Quartic shift `s(a, b) = a^4 + ((b^2 - a^2) / 24)^2`. -/
def sShift (a b : ℕ) : ℕ :=
  a ^ 4 + ((b ^ 2 - a ^ 2) / 24) ^ 2

/-- Incomplete binary quartic norm form `Q(a, b) = b^4 - 2 a^2 b^2 + 577 a^4` over `ℤ`. -/
def quarticQ (a b : ℤ) : ℤ :=
  b ^ 4 - 2 * a ^ 2 * b ^ 2 + 577 * a ^ 4

/-- Incomplete binary quartic norm form `Q(a, b) = b^4 - 2 a^2 b^2 + 577 a^4` over `ℚ`. -/
def quarticQ_rat (a b : ℚ) : ℚ :=
  b ^ 4 - 2 * a ^ 2 * b ^ 2 + 577 * a ^ 4

/-- The Gaussian integer `ω = 1 + 24i ∈ ℤ[i]` of norm `577`. -/
def omegaGaussian : GaussianInt :=
  ⟨1, 24⟩

/-! ## Exposed Kernel-Computable Integer Square Root -/

/-- Auxiliary step function for an exposed kernel-computable integer square root `⌊√n⌋`. -/
def isqrtLoop (n : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | fuel + 1, r =>
      if (r + 1) * (r + 1) ≤ n then isqrtLoop n fuel (r + 1) else r

/-- Exposed kernel-computable integer square root `⌊√n⌋` (reduces directly under `decide`). -/
def isqrt (n : ℕ) : ℕ :=
  isqrtLoop n n 0

private lemma isqrtLoop_spec (n : ℕ) :
    ∀ fuel r : ℕ, r * r ≤ n → n ≤ (r + fuel) * (r + fuel) →
      (isqrtLoop n fuel r) * (isqrtLoop n fuel r) ≤ n ∧
        n < (isqrtLoop n fuel r + 1) * (isqrtLoop n fuel r + 1)
  | 0, r, hlo, hhi => by
      dsimp [isqrtLoop]
      refine ⟨hlo, ?_⟩
      rcases r with _ | r
      · have hn0 : n = 0 := by simpa using hhi
        omega
      · have : (r + 1) * (r + 1) < (r + 2) * (r + 2) := by nlinarith
        linarith [show (r + 1 + 0) * (r + 1 + 0) = (r + 1) * (r + 1) by ring]
  | fuel + 1, r, hlo, hhi => by
      unfold isqrtLoop
      by_cases h : (r + 1) * (r + 1) ≤ n
      · simp only [h, ↓reduceIte]
        apply isqrtLoop_spec n fuel (r + 1) h
        simpa [Nat.add_right_comm, Nat.add_assoc] using hhi
      · simp only [h, ↓reduceIte]
        exact ⟨hlo, Nat.lt_of_not_ge h⟩

/-- Specification of `isqrt`: `(isqrt n)^2 ≤ n < (isqrt n + 1)^2`. -/
theorem isqrt_spec (n : ℕ) :
    (isqrt n) ^ 2 ≤ n ∧ n < (isqrt n + 1) ^ 2 := by
  have h := isqrtLoop_spec n n 0 (by simp) (by nlinarith)
  simpa [isqrt, sq] using h

theorem le_isqrt_iff {x n : ℕ} : x ≤ isqrt n ↔ x ^ 2 ≤ n := by
  obtain ⟨hlo, hhi⟩ := isqrt_spec n
  constructor
  · intro hx
    have : x ^ 2 ≤ (isqrt n) ^ 2 := Nat.pow_le_pow_left hx 2
    omega
  · intro hx
    by_contra hgt
    have h1 : isqrt n + 1 ≤ x := by omega
    have h2 : (isqrt n + 1) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left h1 2
    omega

theorem isqrt_sq_eq (x : ℕ) : isqrt (x ^ 2) = x := by
  obtain ⟨hlo, hhi⟩ := isqrt_spec (x ^ 2)
  have h1 : isqrt (x ^ 2) ≤ x := by nlinarith
  have h2 : x < isqrt (x ^ 2) + 1 := by nlinarith
  omega

/-! ## Square Helper Lemmas -/

lemma isSquare_nat_iff_sq (x : ℕ) : IsSquare x ↔ ∃ a : ℕ, a ^ 2 = x := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, sq a⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, sq a⟩

lemma isSquare_int_iff_nat_sq (t : ℤ) : IsSquare t ↔ ∃ b : ℕ, (b : ℤ) ^ 2 = t := by
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨r.natAbs, ?_⟩
    rw [Int.natCast_natAbs, sq_abs, sq]
  · rintro ⟨b, rfl⟩
    exact ⟨(b : ℤ), sq (b : ℤ)⟩

lemma isSquare_intCast_iff (x : ℕ) : IsSquare (x : ℤ) ↔ IsSquare x := by
  rw [isSquare_int_iff_nat_sq, isSquare_nat_iff_sq]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, by exact_mod_cast hb⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, by push_cast; rfl⟩

/-! ## Norm-Form Algebraic Identities (§1.1) -/

/-- Algebraic sum-of-two-squares decomposition `Q(a, b) = (b^2 - a^2)^2 + (24 a^2)^2` (`eq. (1)`). -/
theorem quarticQ_eq_sum_sq (a b : ℤ) :
    quarticQ a b = (b ^ 2 - a ^ 2) ^ 2 + (24 * a ^ 2) ^ 2 := by
  unfold quarticQ
  ring

/-- `1^2 + 24^2 = 577`. -/
theorem omega_norm_eq_577 : (1 : ℤ) ^ 2 + 24 ^ 2 = 577 := by
  norm_num

/-- `577` is a rational prime (`N(1 + 24i) = 577`). -/
theorem prime_577 : Nat.Prime 577 := by
  norm_num

/-- In `ℤ[i]` (`GaussianInt`), `N(ω) = N(1 + 24i) = 577`. -/
theorem norm_omegaGaussian : Zsqrtd.norm omegaGaussian = 577 := by
  simp [omegaGaussian, Zsqrtd.norm]

/-- Exact Gaussian-integer norm identity `N_{ℚ(i)/ℚ}(b^2 - ω a^2) = Q(a, b)` (`eq. (1)`). -/
theorem quarticQ_gaussian_norm (a b : ℤ) :
    Zsqrtd.norm ((⟨b ^ 2, 0⟩ : GaussianInt) - omegaGaussian * ⟨a ^ 2, 0⟩) = quarticQ a b := by
  simp only [omegaGaussian, Zsqrtd.norm]
  change (b ^ 2 - (1 * a ^ 2 + (-1) * 24 * 0)) * (b ^ 2 - (1 * a ^ 2 + (-1) * 24 * 0)) -
      (-1) * (0 - (1 * 0 + 24 * a ^ 2)) * (0 - (1 * 0 + 24 * a ^ 2)) = quarticQ a b
  unfold quarticQ
  ring

/-- `Q(a, b)` is strictly positive definite on `ℤ² \ {(0, 0)}` (`Proposition 3.6`). -/
theorem quarticQ_pos_of_ne_zero {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    0 < quarticQ a b := by
  rw [quarticQ_eq_sum_sq]
  rcases h with ha | hb
  · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    have h24 : 0 < (24 * a ^ 2) ^ 2 := by positivity
    linarith [sq_nonneg (b ^ 2 - a ^ 2)]
  · by_cases ha : a = 0
    · subst ha
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      have hb4 : 0 < (b ^ 2 - 0 ^ 2) ^ 2 := by
        simpa using pow_pos hb2 2
      linarith
    · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      have h24 : 0 < (24 * a ^ 2) ^ 2 := by positivity
      linarith [sq_nonneg (b ^ 2 - a ^ 2)]

/-- Integer shift identity `576 (a^4 + y^2) = Q(a, b)` whenever `24 y = b^2 - a^2`. -/
theorem five_seven_six_sShift_int {a b y : ℤ} (hy : 24 * y = b ^ 2 - a ^ 2) :
    576 * (a ^ 4 + y ^ 2) = quarticQ a b := by
  rw [quarticQ_eq_sum_sq, ← hy]
  ring

/-- Natural-number shift identity `576 * s(a, b) = b^4 + 577 a^4 - 2 a^2 b^2` for admissible `(a, b)`. -/
theorem five_seven_six_sShift (a b : ℕ) (hab : a ≤ b) (hdvd : 24 ∣ (b ^ 2 - a ^ 2)) :
    576 * sShift a b = b ^ 4 + 577 * a ^ 4 - 2 * a ^ 2 * b ^ 2 := by
  unfold sShift
  set y := (b ^ 2 - a ^ 2) / 24
  have h24 : 24 * y = b ^ 2 - a ^ 2 := Nat.mul_div_cancel' hdvd
  have ha2_le : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
  have hb2 : b ^ 2 = a ^ 2 + 24 * y := by omega
  have hb4 : b ^ 4 = (b ^ 2) ^ 2 := by ring
  have hadd : b ^ 4 + 577 * a ^ 4 = 576 * (a ^ 4 + y ^ 2) + 2 * a ^ 2 * b ^ 2 := by
    rw [hb4, hb2]
    ring
  omega

/-- Cast identity `(576 * s(a, b) : ℤ) = Q(a, b)` for admissible `(a, b)`. -/
theorem five_seven_six_sShift_cast (a b : ℕ) (hab : a ≤ b) (hdvd : 24 ∣ (b ^ 2 - a ^ 2)) :
    (576 * (sShift a b : ℤ)) = quarticQ (a : ℤ) (b : ℤ) := by
  unfold sShift
  set y := (b ^ 2 - a ^ 2) / 24
  have h24 : 24 * y = b ^ 2 - a ^ 2 := Nat.mul_div_cancel' hdvd
  have ha2_le : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
  have hy_int : 24 * (y : ℤ) = (b : ℤ) ^ 2 - (a : ℤ) ^ 2 := by
    have h1 : 24 * y + a ^ 2 = b ^ 2 := by omega
    have h2 : (24 * (y : ℤ)) + (a : ℤ) ^ 2 = (b : ℤ) ^ 2 := by exact_mod_cast h1
    linarith
  exact five_seven_six_sShift_int hy_int

/-! ## Parametrization Equivalences -/

/-- Equivalence between Sun's 24-conjecture predicate and the admissible `(a, b)` parametrization. -/
theorem isSun24Rep_iff_admissible (n : ℕ) :
    IsSun24Rep n ↔ ∃ a b z w : ℕ, Admissible a b ∧ sShift a b + z ^ 2 + w ^ 2 = n := by
  constructor
  · rintro ⟨x, y, z, w, hx, hxy, hsum⟩
    rw [isSquare_nat_iff_sq] at hx hxy
    rcases hx with ⟨a, rfl⟩
    rcases hxy with ⟨b, hb⟩
    have ha2_le : a ^ 2 ≤ b ^ 2 := by omega
    have hab : a ≤ b := by nlinarith
    have hsub : b ^ 2 - a ^ 2 = 24 * y := by omega
    have hdvd : 24 ∣ (b ^ 2 - a ^ 2) := ⟨y, hsub⟩
    have hy : (b ^ 2 - a ^ 2) / 24 = y := by
      rw [hsub]
      exact Nat.mul_div_right y (by decide : 0 < 24)
    refine ⟨a, b, z, w, ⟨hab, hdvd⟩, ?_⟩
    unfold sShift
    rw [hy, ← hsum]
    ring
  · rintro ⟨a, b, z, w, ⟨hab, hdvd⟩, hsum⟩
    set y := (b ^ 2 - a ^ 2) / 24
    have h24 : 24 * y = b ^ 2 - a ^ 2 := Nat.mul_div_cancel' hdvd
    have ha2_le : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
    refine ⟨a ^ 2, y, z, w, ⟨a, sq a⟩, ⟨b, ?_⟩, ?_⟩
    · have hb2 : a ^ 2 + 24 * y = b ^ 2 := by omega
      rw [hb2, sq]
    · unfold sShift at hsum
      rw [← hsum]
      ring

/-- Strictly positive parametrization equivalence: `IsSun24PosRep n` iff there exist
`1 ≤ a < b` with `24 ∣ (b^2 - a^2)` and `1 ≤ z, w` such that `s(a, b) + z^2 + w^2 = n`. -/
theorem isSun24PosRep_iff_posAdmissible (n : ℕ) :
    IsSun24PosRep n ↔
      ∃ a b z w : ℕ, PosAdmissible a b ∧ 1 ≤ z ∧ 1 ≤ w ∧ sShift a b + z ^ 2 + w ^ 2 = n := by
  constructor
  · rintro ⟨x, y, z, w, hx1, hy1, hz1, hw1, hx, hxy, hsum⟩
    rw [isSquare_nat_iff_sq] at hx hxy
    rcases hx with ⟨a, rfl⟩
    rcases hxy with ⟨b, hb⟩
    have ha1 : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      subst ha0
      omega
    have ha2_lt : a ^ 2 < b ^ 2 := by omega
    have hab : a < b := by nlinarith
    have hsub : b ^ 2 - a ^ 2 = 24 * y := by omega
    have hdvd : 24 ∣ (b ^ 2 - a ^ 2) := ⟨y, hsub⟩
    have hy : (b ^ 2 - a ^ 2) / 24 = y := by
      rw [hsub]
      exact Nat.mul_div_right y (by decide : 0 < 24)
    refine ⟨a, b, z, w, ⟨ha1, hab, hdvd⟩, hz1, hw1, ?_⟩
    unfold sShift
    rw [hy, ← hsum]
    ring
  · rintro ⟨a, b, z, w, ⟨ha1, hab, hdvd⟩, hz1, hw1, hsum⟩
    set y := (b ^ 2 - a ^ 2) / 24
    have h24 : 24 * y = b ^ 2 - a ^ 2 := Nat.mul_div_cancel' hdvd
    have ha2_lt : a ^ 2 < b ^ 2 := Nat.pow_lt_pow_left hab (by decide : 2 ≠ 0)
    have hx1 : 1 ≤ a ^ 2 := by nlinarith
    have hy1 : 1 ≤ y := by omega
    refine ⟨a ^ 2, y, z, w, hx1, hy1, hz1, hw1, ⟨a, sq a⟩, ⟨b, ?_⟩, ?_⟩
    · have hb2 : a ^ 2 + 24 * y = b ^ 2 := by omega
      rw [hb2, sq]
    · unfold sShift at hsum
      rw [← hsum]
      ring

/-- At `c = 24`, the generalized shift predicate `IsSun24ShiftRep 24 n` coincides with `IsSun24Rep n`. -/
theorem isSun24ShiftRep_twenty_four_iff (n : ℕ) :
    IsSun24ShiftRep 24 n ↔ IsSun24Rep n := by
  unfold IsSun24ShiftRep IsSun24Rep
  constructor
  · rintro ⟨x, y, z, w, hx, hxy, hsum⟩
    have hcast : ((x : ℤ) + 24 * (y : ℤ)) = ((x + 24 * y : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, isSquare_intCast_iff] at hxy
    rw [isSquare_intCast_iff] at hx
    exact ⟨x, y, z, w, hx, hxy, hsum⟩
  · rintro ⟨x, y, z, w, hx, hxy, hsum⟩
    refine ⟨x, y, z, w, (isSquare_intCast_iff x).mpr hx, ?_, hsum⟩
    have hcast : ((x : ℤ) + 24 * (y : ℤ)) = ((x + 24 * y : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, isSquare_intCast_iff]
    exact hxy

/-- Biquadrate parametrization of the untwisted twin: `n = a^4 + c^4 + z^2 + w^2`. -/
theorem isTwinRep_iff_biquadrates (n : ℕ) :
    IsTwinRep n ↔ ∃ a c z w : ℕ, a ^ 4 + c ^ 4 + z ^ 2 + w ^ 2 = n := by
  unfold IsTwinRep
  constructor
  · rintro ⟨x, y, z, w, hx, hy, hsum⟩
    rw [isSquare_nat_iff_sq] at hx hy
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨c, rfl⟩
    exact ⟨a, c, z, w, by linarith [show (a ^ 2) ^ 2 = a ^ 4 by ring, show (c ^ 2) ^ 2 = c ^ 4 by ring]⟩
  · rintro ⟨a, c, z, w, hsum⟩
    refine ⟨a ^ 2, c ^ 2, z, w, ⟨a, sq a⟩, ⟨c, sq c⟩, ?_⟩
    linarith [show (a ^ 2) ^ 2 = a ^ 4 by ring, show (c ^ 2) ^ 2 = c ^ 4 by ring]

/-! ## 2-Adic Descent & Full Two-Way `16`-Scaling Equivalences (Lemma 2.1 & Theorem 1.2(i)) -/

private lemma sq_mod_eight (u : ℕ) : u ^ 2 % 8 = 0 ∨ u ^ 2 % 8 = 1 ∨ u ^ 2 % 8 = 4 := by
  have h : (u % 4) = 0 ∨ (u % 4) = 1 ∨ (u % 4) = 2 ∨ (u % 4) = 3 := by omega
  have hdiv : u = 4 * (u / 4) + u % 4 := (Nat.div_add_mod u 4).symm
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

private lemma even_of_sq_mod_eight {u : ℕ} (h : u ^ 2 % 8 = 0 ∨ u ^ 2 % 8 = 4) : 2 ∣ u := by
  by_contra hodd
  have hu : u = 2 * (u / 2) + 1 := by omega
  have h1 : u ^ 2 % 8 = 1 := by
    have hq : (u / 2) % 2 = 0 ∨ (u / 2) % 2 = 1 := by omega
    rcases hq with hq0 | hq1
    · have hu4 : u = 4 * ((u / 2) / 2) + 1 := by omega
      rw [hu4]; ring_nf; omega
    · have hu4 : u = 4 * ((u / 2) / 2) + 3 := by omega
      rw [hu4]; ring_nf; omega
  omega

private lemma sq_mod_four (u : ℕ) : u ^ 2 % 4 = 0 ∨ u ^ 2 % 4 = 1 := by
  have h : u % 2 = 0 ∨ u % 2 = 1 := by omega
  rcases h with h0 | h1
  · left
    have hu : u = 2 * (u / 2) := by omega
    rw [hu]; ring_nf; omega
  · right
    have hu : u = 2 * (u / 2) + 1 := by omega
    rw [hu]; ring_nf; omega

private lemma even_of_sq_mod_four_zero {u : ℕ} (h : u ^ 2 % 4 = 0) : 2 ∣ u := by
  by_contra hodd
  have hu : u = 2 * (u / 2) + 1 := by omega
  have h1 : u ^ 2 % 4 = 1 := by rw [hu]; ring_nf; omega
  omega

/-- **2-adic four-square descent lemma**: if `x^2 + y^2 + z^2 + w^2 = 16 * n` and `x` is a square,
then `4` divides each of `x, y, z, w`. -/
theorem four_dvd_of_sum_four_sq_mul_sixteen {x y z w n : ℕ}
    (hx : IsSquare x) (hsum : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 16 * n) :
    4 ∣ x ∧ 4 ∣ y ∧ 4 ∣ z ∧ 4 ∣ w := by
  have h8 : (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) % 8 = 0 := by omega
  have hx8 := sq_mod_eight x
  have hy8 := sq_mod_eight y
  have hz8 := sq_mod_eight z
  have hw8 := sq_mod_eight w
  have hx_ev : 2 ∣ x := even_of_sq_mod_eight (by omega)
  have hy_ev : 2 ∣ y := even_of_sq_mod_eight (by omega)
  have hz_ev : 2 ∣ z := even_of_sq_mod_eight (by omega)
  have hw_ev : 2 ∣ w := even_of_sq_mod_eight (by omega)
  rcases hx_ev with ⟨x1, rfl⟩
  rcases hy_ev with ⟨y1, rfl⟩
  rcases hz_ev with ⟨z1, rfl⟩
  rcases hw_ev with ⟨w1, rfl⟩
  have hsum4 : x1 ^ 2 + y1 ^ 2 + z1 ^ 2 + w1 ^ 2 = 4 * n := by linarith
  have h4 : (x1 ^ 2 + y1 ^ 2 + z1 ^ 2 + w1 ^ 2) % 4 = 0 := by omega
  rw [isSquare_nat_iff_sq] at hx
  rcases hx with ⟨a, ha⟩
  have ha_mod : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := sq_mod_four a
  have hx1_not_odd : x1 % 2 = 0 := by
    by_contra hodd
    have hx_mod4 : (2 * x1) % 4 = 2 := by omega
    rw [← ha] at hx_mod4
    omega
  have hx1_sq0 : x1 ^ 2 % 4 = 0 := by
    have hx1_ev : x1 = 2 * (x1 / 2) := by omega
    rw [hx1_ev]; ring_nf; omega
  have hy1_4 := sq_mod_four y1
  have hz1_4 := sq_mod_four z1
  have hw1_4 := sq_mod_four w1
  have hy1_ev : 2 ∣ y1 := even_of_sq_mod_four_zero (by omega)
  have hz1_ev : 2 ∣ z1 := even_of_sq_mod_four_zero (by omega)
  have hw1_ev : 2 ∣ w1 := even_of_sq_mod_four_zero (by omega)
  have hx1_ev : 2 ∣ x1 := ⟨x1 / 2, by omega⟩
  rcases hx1_ev with ⟨x2, rfl⟩
  rcases hy1_ev with ⟨y2, rfl⟩
  rcases hz1_ev with ⟨z2, rfl⟩
  rcases hw1_ev with ⟨w2, rfl⟩
  exact ⟨⟨x2, by ring⟩, ⟨y2, by ring⟩, ⟨z2, by ring⟩, ⟨w2, by ring⟩⟩

private lemma isSquare_div_four {m : ℕ} (h4 : 4 ∣ m) (hsq : IsSquare m) :
    IsSquare (m / 4) := by
  rw [isSquare_nat_iff_sq] at hsq ⊢
  rcases hsq with ⟨b, hb⟩
  have hb_sq4 : b ^ 2 % 4 = 0 := by omega
  have hb_ev : 2 ∣ b := even_of_sq_mod_four_zero hb_sq4
  rcases hb_ev with ⟨b1, rfl⟩
  refine ⟨b1, ?_⟩
  have h1 : m = 4 * b1 ^ 2 := by linarith
  omega

private lemma isSquare_int_div_four {t : ℤ} (h4 : (4 : ℤ) ∣ t) (hsq : IsSquare t) :
    IsSquare (t / 4) := by
  rw [isSquare_int_iff_nat_sq] at hsq ⊢
  rcases hsq with ⟨b, hb⟩
  have hb_nat : 4 ∣ b ^ 2 := by
    rcases h4 with ⟨k, hk⟩
    have hk_nonneg : 0 ≤ k := by linarith [sq_nonneg (b : ℤ)]
    lift k to ℕ using hk_nonneg
    exact ⟨k, by exact_mod_cast hb.trans hk⟩
  have hb_ev : 2 ∣ b := even_of_sq_mod_four_zero (by omega)
  rcases hb_ev with ⟨b1, rfl⟩
  refine ⟨b1, ?_⟩
  have h1 : t = 4 * (b1 : ℤ) ^ 2 := by push_cast at hb; linarith
  omega

/-- **Lemma 2.1 / Theorem 1.2(i) (Two-way `16`-scaling for `IsSun24Rep`)**:
`16 * n` satisfies Sun's 24-conjecture if and only if `n` does. -/
theorem isSun24Rep_mul_sixteen_iff (n : ℕ) :
    IsSun24Rep (16 * n) ↔ IsSun24Rep n := by
  constructor
  · rintro ⟨x, y, z, w, hx, hxy, hsum⟩
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩, ⟨w', rfl⟩⟩ :=
      four_dvd_of_sum_four_sq_mul_sixteen hx hsum
    have hx' : IsSquare x' := by
      simpa using isSquare_div_four ⟨x', rfl⟩ hx
    have hxy' : IsSquare (x' + 24 * y') := by
      have h4 : 4 ∣ (4 * x' + 24 * (4 * y')) := ⟨x' + 24 * y', by ring⟩
      have hdiv : (4 * x' + 24 * (4 * y')) / 4 = x' + 24 * y' := by omega
      rw [← hdiv]
      exact isSquare_div_four h4 hxy
    exact ⟨x', y', z', w', hx', hxy', by linarith⟩
  · rintro ⟨x, y, z, w, ⟨a, rfl⟩, ⟨b, hb⟩, hsum⟩
    refine ⟨4 * (a * a), 4 * y, 4 * z, 4 * w, ⟨2 * a, by ring⟩, ⟨2 * b, ?_⟩, ?_⟩
    · linarith [show 4 * (a * a) + 24 * (4 * y) = 4 * (a * a + 24 * y) by ring,
        show (2 * b) * (2 * b) = 4 * (b * b) by ring]
    · linarith [show (4 * (a * a)) ^ 2 + (4 * y) ^ 2 + (4 * z) ^ 2 + (4 * w) ^ 2 =
        16 * ((a * a) ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) by ring]

/-- **Strictly positive `16`-scaling equivalence (`Theorem 1.3(ii)` / `§4`)**:
`16 * n` has a strictly positive Sun 24-representation if and only if `n` does. -/
theorem isSun24PosRep_mul_sixteen_iff (n : ℕ) :
    IsSun24PosRep (16 * n) ↔ IsSun24PosRep n := by
  constructor
  · rintro ⟨x, y, z, w, hx1, hy1, hz1, hw1, hx, hxy, hsum⟩
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩, ⟨w', rfl⟩⟩ :=
      four_dvd_of_sum_four_sq_mul_sixteen hx hsum
    have hx' : IsSquare x' := by
      simpa using isSquare_div_four ⟨x', rfl⟩ hx
    have hxy' : IsSquare (x' + 24 * y') := by
      have h4 : 4 ∣ (4 * x' + 24 * (4 * y')) := ⟨x' + 24 * y', by ring⟩
      have hdiv : (4 * x' + 24 * (4 * y')) / 4 = x' + 24 * y' := by omega
      rw [← hdiv]
      exact isSquare_div_four h4 hxy
    exact ⟨x', y', z', w', by omega, by omega, by omega, by omega, hx', hxy', by linarith⟩
  · rintro ⟨x, y, z, w, hx1, hy1, hz1, hw1, ⟨a, rfl⟩, ⟨b, hb⟩, hsum⟩
    refine ⟨4 * (a * a), 4 * y, 4 * z, 4 * w,
      by omega, by omega, by omega, by omega, ⟨2 * a, by ring⟩, ⟨2 * b, ?_⟩, ?_⟩
    · linarith [show 4 * (a * a) + 24 * (4 * y) = 4 * (a * a + 24 * y) by ring,
        show (2 * b) * (2 * b) = 4 * (b * b) by ring]
    · linarith [show (4 * (a * a)) ^ 2 + (4 * y) ^ 2 + (4 * z) ^ 2 + (4 * w) ^ 2 =
        16 * ((a * a) ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) by ring]

/-- Generalized `16`-scaling equivalence for any integer shift `c ∈ ℤ`. -/
theorem isSun24ShiftRep_mul_sixteen_iff (c : ℤ) (n : ℕ) :
    IsSun24ShiftRep c (16 * n) ↔ IsSun24ShiftRep c n := by
  constructor
  · rintro ⟨x, y, z, w, hx_int, hxy_int, hsum⟩
    have hx : IsSquare x := (isSquare_intCast_iff x).mp hx_int
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩, ⟨w', rfl⟩⟩ :=
      four_dvd_of_sum_four_sq_mul_sixteen hx hsum
    have hx' : IsSquare (x' : ℤ) :=
      (isSquare_intCast_iff x').mpr (by simpa using isSquare_div_four ⟨x', rfl⟩ hx)
    have hxy' : IsSquare ((x' : ℤ) + c * (y' : ℤ)) := by
      have hcast : (((4 * x' : ℕ) : ℤ) + c * ((4 * y' : ℕ) : ℤ)) =
          4 * ((x' : ℤ) + c * (y' : ℤ)) := by push_cast; ring
      rw [hcast] at hxy_int
      have hdiv : (4 * ((x' : ℤ) + c * (y' : ℤ))) / 4 = (x' : ℤ) + c * (y' : ℤ) :=
        Int.mul_ediv_cancel_left _ (by decide : (4 : ℤ) ≠ 0)
      rw [← hdiv]
      exact isSquare_int_div_four ⟨(x' : ℤ) + c * (y' : ℤ), rfl⟩ hxy_int
    exact ⟨x', y', z', w', hx', hxy', by linarith⟩
  · rintro ⟨x, y, z, w, ⟨a, ha⟩, ⟨b, hb⟩, hsum⟩
    refine ⟨4 * x, 4 * y, 4 * z, 4 * w, ⟨2 * a, ?_⟩, ⟨2 * b, ?_⟩, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
    · linarith [show (4 * x) ^ 2 + (4 * y) ^ 2 + (4 * z) ^ 2 + (4 * w) ^ 2 =
        16 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) by ring]

/-- Iterated `16^k`-scaling equivalence for `IsSun24Rep`. -/
theorem isSun24Rep_pow_sixteen_iff (k n : ℕ) :
    IsSun24Rep (16 ^ k * n) ↔ IsSun24Rep n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_assoc, isSun24Rep_mul_sixteen_iff, ih]

/-- Iterated `16^k`-scaling equivalence for `IsSun24PosRep`. -/
theorem isSun24PosRep_pow_sixteen_iff (k n : ℕ) :
    IsSun24PosRep (16 ^ k * n) ↔ IsSun24PosRep n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_assoc, isSun24PosRep_mul_sixteen_iff, ih]

/-- Forward `t^4`-scaling for `IsSun24Rep` (`(x, y, z, w) ↦ (t^2 x, t^2 y, t^2 z, t^2 w)`). -/
theorem fourth_power_scaling (t n : ℕ) (h : IsSun24Rep n) :
    IsSun24Rep (t ^ 4 * n) := by
  rcases h with ⟨x, y, z, w, ⟨a, rfl⟩, ⟨b, hb⟩, hsum⟩
  refine ⟨t ^ 2 * (a * a), t ^ 2 * y, t ^ 2 * z, t ^ 2 * w,
    ⟨t * a, by ring⟩, ⟨t * b, ?_⟩, ?_⟩
  · have h1 : t ^ 2 * (a * a) + 24 * (t ^ 2 * y) = t ^ 2 * (a * a + 24 * y) := by ring
    rw [h1, hb]
    ring
  · rw [← hsum]
    ring

/-- Forward `t^4`-scaling for `IsSun24PosRep` when `t ≥ 1` (`Proposition 9.7(v)`). -/
theorem fourth_power_pos_scaling {t n : ℕ} (ht : 1 ≤ t) (h : IsSun24PosRep n) :
    IsSun24PosRep (t ^ 4 * n) := by
  rcases h with ⟨x, y, z, w, hx1, hy1, hz1, hw1, ⟨a, rfl⟩, ⟨b, hb⟩, hsum⟩
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  refine ⟨t ^ 2 * (a * a), t ^ 2 * y, t ^ 2 * z, t ^ 2 * w,
    Nat.mul_le_mul ht2 hx1, Nat.mul_le_mul ht2 hy1,
    Nat.mul_le_mul ht2 hz1, Nat.mul_le_mul ht2 hw1,
    ⟨t * a, by ring⟩, ⟨t * b, ?_⟩, ?_⟩
  · have h1 : t ^ 2 * (a * a) + 24 * (t ^ 2 * y) = t ^ 2 * (a * a + 24 * y) := by ring
    rw [h1, hb]
    ring
  · rw [← hsum]
    ring

/-- **Proposition 9.9(i) (`prop:sun-iterated`(i), doubling of admissible Sun shifts)**:
For any admissible pair `(a, b)`, `s(2a, 2b) = 16 · s(a, b)`. -/
theorem sShift_mul_two {a b : ℕ} (hadm : Admissible a b) :
    sShift (2 * a) (2 * b) = 16 * sShift a b := by
  rcases hadm with ⟨_, k, hk⟩
  unfold sShift
  have hdiff : (2 * b) ^ 2 - (2 * a) ^ 2 = 24 * (4 * k) := by
    have hmul : 4 * (b ^ 2 - a ^ 2) = 4 * b ^ 2 - 4 * a ^ 2 := Nat.mul_sub 4 (b ^ 2) (a ^ 2)
    have hsq : (2 * b) ^ 2 - (2 * a) ^ 2 = 4 * b ^ 2 - 4 * a ^ 2 := by
      rw [show (2 * b) ^ 2 = 4 * b ^ 2 by ring, show (2 * a) ^ 2 = 4 * a ^ 2 by ring]
    omega
  have hk_div : (b ^ 2 - a ^ 2) / 24 = k := by omega
  have hdiff_div : ((2 * b) ^ 2 - (2 * a) ^ 2) / 24 = 4 * k := by omega
  rw [hk_div, hdiff_div]
  ring

/-- **Proposition 9.9(i) (`prop:sun-iterated`(i), 2-adic shift scaling characterization)**:
For any admissible pair `(a, b)` (`a ≤ b`, `24 ∣ b^2 - a^2`), `16 ∣ s(a, b)` holds if and only if
`2 ∣ a`, `2 ∣ b`, and `96 ∣ (b^2 - a^2)`. -/
theorem sixteen_dvd_sShift_iff {a b : ℕ} (hadm : Admissible a b) :
    16 ∣ sShift a b ↔ 2 ∣ a ∧ 2 ∣ b ∧ 96 ∣ (b ^ 2 - a ^ 2) := by
  rcases hadm with ⟨hab, k, hk⟩
  have hk_div : (b ^ 2 - a ^ 2) / 24 = k := by omega
  have hs : sShift a b = a ^ 4 + k ^ 2 := by unfold sShift; rw [hk_div]
  have hab_sq : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
  constructor
  · intro h16
    rw [hs] at h16
    have ha2 : 2 ∣ a := by
      by_contra hodd
      have ha_mod : a = 2 * (a / 2) + 1 := by
        have := Nat.div_add_mod a 2
        omega
      have ha4_mod : a ^ 4 % 4 = 1 := by
        have hsq : a ^ 4 = (2 * (a / 2) + 1) ^ 4 := by rw [← ha_mod]
        have hexp : (2 * (a / 2) + 1) ^ 4 =
            4 * (4 * (a / 2) ^ 4 + 8 * (a / 2) ^ 3 + 6 * (a / 2) ^ 2 + 2 * (a / 2)) + 1 := by ring
        omega
      have hk_decomp : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
      have hk2_mod : k ^ 2 % 4 = 0 ∨ k ^ 2 % 4 = 1 := by
        have hlt : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        rcases hlt with hr | hr | hr | hr
        · left
          have : k ^ 2 = 4 * (4 * (k / 4) ^ 2) := by
            calc k ^ 2 = (4 * (k / 4) + k % 4) ^ 2 := by rw [← hk_decomp]
              _ = (4 * (k / 4) + 0) ^ 2 := by rw [hr]
              _ = 4 * (4 * (k / 4) ^ 2) := by ring
          omega
        · right
          have : k ^ 2 = 4 * (4 * (k / 4) ^ 2 + 2 * (k / 4)) + 1 := by
            calc k ^ 2 = (4 * (k / 4) + k % 4) ^ 2 := by rw [← hk_decomp]
              _ = (4 * (k / 4) + 1) ^ 2 := by rw [hr]
              _ = 4 * (4 * (k / 4) ^ 2 + 2 * (k / 4)) + 1 := by ring
          omega
        · left
          have : k ^ 2 = 4 * (4 * (k / 4) ^ 2 + 4 * (k / 4) + 1) := by
            calc k ^ 2 = (4 * (k / 4) + k % 4) ^ 2 := by rw [← hk_decomp]
              _ = (4 * (k / 4) + 2) ^ 2 := by rw [hr]
              _ = 4 * (4 * (k / 4) ^ 2 + 4 * (k / 4) + 1) := by ring
          omega
        · right
          have : k ^ 2 = 4 * (4 * (k / 4) ^ 2 + 6 * (k / 4) + 2) + 1 := by
            calc k ^ 2 = (4 * (k / 4) + k % 4) ^ 2 := by rw [← hk_decomp]
              _ = (4 * (k / 4) + 3) ^ 2 := by rw [hr]
              _ = 4 * (4 * (k / 4) ^ 2 + 6 * (k / 4) + 2) + 1 := by ring
          omega
      omega
    rcases ha2 with ⟨a1, rfl⟩
    have hk2_16 : 16 ∣ k ^ 2 := by
      rcases h16 with ⟨m, hm⟩
      refine ⟨m - a1 ^ 4, ?_⟩
      have ha4 : (2 * a1) ^ 4 = 16 * a1 ^ 4 := by ring
      omega
    have hk4 : 4 ∣ k := by
      have hk_decomp : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
      have hlt : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hlt with hr | hr | hr | hr
      · exact ⟨k / 4, by omega⟩
      · exfalso
        have : k ^ 2 = 8 * (2 * (k / 4) ^ 2 + (k / 4)) + 1 := by
          calc k ^ 2 = (4 * (k / 4) + k % 4) ^ 2 := by rw [← hk_decomp]
            _ = (4 * (k / 4) + 1) ^ 2 := by rw [hr]
            _ = 8 * (2 * (k / 4) ^ 2 + (k / 4)) + 1 := by ring
        omega
      · exfalso
        have : k ^ 2 = 16 * ((k / 4) ^ 2 + (k / 4)) + 4 := by
          calc k ^ 2 = (4 * (k / 4) + k % 4) ^ 2 := by rw [← hk_decomp]
            _ = (4 * (k / 4) + 2) ^ 2 := by rw [hr]
            _ = 16 * ((k / 4) ^ 2 + (k / 4)) + 4 := by ring
        omega
      · exfalso
        have : k ^ 2 = 8 * (2 * (k / 4) ^ 2 + 3 * (k / 4) + 1) + 1 := by
          calc k ^ 2 = (4 * (k / 4) + k % 4) ^ 2 := by rw [← hk_decomp]
            _ = (4 * (k / 4) + 3) ^ 2 := by rw [hr]
            _ = 8 * (2 * (k / 4) ^ 2 + 3 * (k / 4) + 1) + 1 := by ring
        omega
    rcases hk4 with ⟨k1, rfl⟩
    have hb2_eq : b ^ 2 = 4 * (a1 ^ 2 + 24 * k1) := by
      have : (2 * a1) ^ 2 = 4 * a1 ^ 2 := by ring
      omega
    have hb2 : 2 ∣ b := even_of_sq_mod_four_zero (by omega)
    exact ⟨⟨a1, rfl⟩, hb2, ⟨k1, by omega⟩⟩
  · rintro ⟨⟨a1, rfl⟩, _, ⟨k1, hk96⟩⟩
    rw [hs]
    have hk_eq : k = 4 * k1 := by omega
    rw [hk_eq]
    exact ⟨a1 ^ 4 + k1 ^ 2, by ring⟩

/-- **Proposition 3.9(iv) (Quaternionic norm reformulation keeps binary core `r = 2`)**:
Putting `q = x + y i + z j + w k`, `u = 1 + 24 i`, and `Q = q ū = b^2 + V1 i + V2 j + V3 k`,
the identities `x + 24 y = b^2`, `24 V1 = b^2 - 577 x`, `V2 = z + 24 w`, `V3 = w - 24 z`
imply `b^4 + V1^2 + V2^2 + V3^2 = 577 (x^2 + y^2 + z^2 + w^2)`. -/
theorem quaternionic_reformulation_identity {x y z w b V1 V2 V3 : ℤ}
    (hb : x + 24 * y = b ^ 2)
    (hV1 : 24 * V1 = b ^ 2 - 577 * x)
    (hV2 : V2 = z + 24 * w)
    (hV3 : V3 = w - 24 * z) :
    b ^ 4 + V1 ^ 2 + V2 ^ 2 + V3 ^ 2 = 577 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by
  have hy : 24 * y = b ^ 2 - x := by linarith
  have h1 : 576 * (b ^ 4 + V1 ^ 2) = 576 * 577 * (x ^ 2 + y ^ 2) := by
    calc
      576 * (b ^ 4 + V1 ^ 2) = 576 * b ^ 4 + (24 * V1) ^ 2 := by ring
      _ = 576 * b ^ 4 + (b ^ 2 - 577 * x) ^ 2 := by rw [hV1]
      _ = 577 * (576 * x ^ 2 + (b ^ 2 - x) ^ 2) := by ring
      _ = 577 * (576 * x ^ 2 + (24 * y) ^ 2) := by rw [← hy]
      _ = 576 * 577 * (x ^ 2 + y ^ 2) := by ring
  have h2 : b ^ 4 + V1 ^ 2 = 577 * (x ^ 2 + y ^ 2) := by linarith
  have h3 : V2 ^ 2 + V3 ^ 2 = 577 * (z ^ 2 + w ^ 2) := by
    rw [hV2, hV3]
    ring
  linarith

end Sun24Conjecture
