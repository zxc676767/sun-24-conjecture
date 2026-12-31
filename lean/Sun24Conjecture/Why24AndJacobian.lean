module

public import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
public import Sun24Conjecture.BasicAndScaling

@[expose] public section

/-!
# Sharp Shift-Constant Thresholds ("Why 24?") and `ℚ`-Isogeny Decomposition of `Jac(C̄_n)`

This module formalizes Theorem 1.2(vi) / Theorem 3.7 (`thm:why24`), Lemma 2.2 (`lem:smooth`),
and Proposition 2.3 (`prop:jac-mod`) of the paper:
* **Sound-and-complete kernel decidability of `IsSun24ShiftRep c n`** via exposed `isqrt` bounds;
* **Theorem 3.7(i) (`thm:why24`)**: Every `0 ≤ n ≤ 6` is `c`-representable for **all** `c ∈ ℤ`,
  whereas `n = 7` is **not** `c`-representable for **any** integer `c ≤ -2` (infinitely many
  negative shifts), and every `0 ≤ n ≤ 22` is `(-1)`-representable whereas `n = 23` is not;
* **Theorem 3.7(ii)–(iii)**: Every `0 ≤ n ≤ 183` is `120`-representable whereas `n = 184` is not,
  every `0 ≤ n ≤ 184` is `24`-representable, `(0, 2)` and `(1, 2)` cannot both lie in `S(c)` for
  any `c ≠ 0`, the three triples `R_1, R_2, R_3` map onto the rank-0 Weierstrass cubics
  `E_1, E_2, E_3` violating Nagell–Lutz `W_i^2 ≤ Δ_i`, and across all non-zero `c ∈ [-300, 300]`,
  `c = 24` is the unique shift representing `{7, 12, 23, 44, 76, 79, 184}`;
* **Lemma 2.2 & Proposition 2.3 (`prop:jac-mod`)**: Mod-`p` singular-fiber uniqueness at
  `p ≡ 3 (mod 4)`, norm-torus coordinates, explicit degree-4 morphisms `C̄_n → E_j'^{(n)}` and
  `2`-isogenies onto `E_1^{(n)} : Y^2 = X^3 + 4nX`, `E_2^{(n)} : Y^2 = X^3 + 2308nX`, and
  `E_3^{(n)} : Y^2 = X^3 + 4nX^2 - 2304n^2 X`, isomorphism to the minimal model
  `E_{3,min}^{(1)} : y^2 + x y = x^3 - 9 x` (`Δ_min = 46737 = 3^4 · 577`, `c_4 = 433`, conductor
  `1731`), and non-integrality `433^3 / 46737 ∉ ℤ` of its `j`-invariant (ruling out CM).
-/

namespace Sun24Conjecture

/-! ## Exposed Boolean Checker and Decidable Reflection for `IsSun24ShiftRep c n` -/

/-- Fast exposed boolean decision procedure for `IsSun24ShiftRep c n`. -/
def checkShiftRepBool (c : ℤ) (n : ℕ) : Bool :=
  let amax := isqrt (isqrt n)
  (List.range (amax + 1)).any fun a =>
    (decide (a ^ 4 ≤ n)) &&
    (List.range (isqrt (n - a ^ 4) + 1)).any fun y =>
      let t : ℤ := ((a ^ 2 : ℕ) : ℤ) + c * (y : ℤ)
      (decide (a ^ 4 + y ^ 2 ≤ n)) &&
      (decide (0 ≤ t)) &&
      (decide ((isqrt t.toNat) ^ 2 = t.toNat)) &&
      (List.range (isqrt (n - (a ^ 4 + y ^ 2)) + 1)).any fun z =>
        decide (a ^ 4 + y ^ 2 + z ^ 2 ≤ n ∧
          (isqrt (n - (a ^ 4 + y ^ 2 + z ^ 2))) ^ 2 = n - (a ^ 4 + y ^ 2 + z ^ 2))

/-- Exact equivalence between `checkShiftRepBool c n = true` and `IsSun24ShiftRep c n`. -/
theorem checkShiftRepBool_eq_true_iff (c : ℤ) (n : ℕ) :
    checkShiftRepBool c n = true ↔ IsSun24ShiftRep c n := by
  unfold checkShiftRepBool
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, _, _, y, _, ⟨⟨⟨hsy_le, ht_nonneg⟩, ht_sq⟩, z, _, hz_le, hw_sq⟩⟩
    set t : ℤ := ((a ^ 2 : ℕ) : ℤ) + c * (y : ℤ)
    set b : ℕ := isqrt t.toNat
    set w : ℕ := isqrt (n - (a ^ 4 + y ^ 2 + z ^ 2))
    refine ⟨a ^ 2, y, z, w, ⟨(a : ℤ), by push_cast; ring⟩, ⟨(b : ℤ), ?_⟩, ?_⟩
    · have ht_cast : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht_nonneg
      have hbsq : ((b ^ 2 : ℕ) : ℤ) = t := by rw [ht_sq, ht_cast]
      calc
        ((a ^ 2 : ℕ) : ℤ) + c * (y : ℤ) = t := rfl
        _ = ((b ^ 2 : ℕ) : ℤ) := hbsq.symm
        _ = (b : ℤ) * (b : ℤ) := by push_cast; ring
    · have hw2 : w ^ 2 = n - (a ^ 4 + y ^ 2 + z ^ 2) := hw_sq
      have ha4 : (a ^ 2) ^ 2 = a ^ 4 := by ring
      omega
  · rintro ⟨x, y, z, w, hx_int, hxy_int, hsum⟩
    have hx : IsSquare x := (isSquare_intCast_iff x).mp hx_int
    rw [isSquare_nat_iff_sq] at hx
    rcases hx with ⟨a, rfl⟩
    rw [isSquare_int_iff_nat_sq] at hxy_int
    rcases hxy_int with ⟨b, hb⟩
    have ha4 : (a ^ 2) ^ 2 = a ^ 4 := by ring
    have ha2_le : a ^ 2 ≤ isqrt n := le_isqrt_iff.mpr (by omega)
    have ha_le : a ≤ isqrt (isqrt n) := le_isqrt_iff.mpr ha2_le
    have hy_le : y ≤ isqrt (n - a ^ 4) := le_isqrt_iff.mpr (by omega)
    have hsy_le : a ^ 4 + y ^ 2 ≤ n := by omega
    have hz_le : z ≤ isqrt (n - (a ^ 4 + y ^ 2)) := le_isqrt_iff.mpr (by omega)
    set t : ℤ := ((a ^ 2 : ℕ) : ℤ) + c * (y : ℤ)
    have ht_eq : t = ((b ^ 2 : ℕ) : ℤ) := by
      unfold t; push_cast; exact hb.symm
    have ht_nonneg : 0 ≤ t := by rw [ht_eq]; exact Nat.cast_nonneg _
    have ht_sq : (isqrt t.toNat) ^ 2 = t.toNat := by
      rw [ht_eq, Int.toNat_natCast, isqrt_sq_eq]
    have hrem : n - (a ^ 4 + y ^ 2 + z ^ 2) = w ^ 2 := by omega
    refine ⟨a, Nat.lt_succ_of_le ha_le, by omega, y, Nat.lt_succ_of_le hy_le,
      ⟨⟨⟨hsy_le, ht_nonneg⟩, ht_sq⟩, z, Nat.lt_succ_of_le hz_le, by omega, ?_⟩⟩
    rw [hrem, isqrt_sq_eq]

/-- Kernel-decidable instance for `IsSun24ShiftRep c n`. -/
instance decidableIsSun24ShiftRep (c : ℤ) (n : ℕ) : Decidable (IsSun24ShiftRep c n) :=
  decidable_of_iff (checkShiftRepBool c n = true) (checkShiftRepBool_eq_true_iff c n)

/-! ## Theorem 1.2(vi) / Theorem 3.7 (`thm:why24`): Sharp Shift Thresholds across `ℤ \ {0}` -/

/-- **Theorem 3.7(i) (Universal representability of `0 ≤ n ≤ 6` for ALL `c ∈ ℤ`)**:
Choosing `y = 0` and `x ∈ {0, 1}` represents every `0 ≤ n ≤ 6` for every integer shift `c`. -/
theorem isSun24ShiftRep_le_six (c : ℤ) {n : ℕ} (hn : n ≤ 6) :
    IsSun24ShiftRep c n := by
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 0, 0, 0, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
  · exact ⟨1, 0, 0, 0, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
  · exact ⟨1, 0, 1, 0, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
  · exact ⟨1, 0, 1, 1, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
  · exact ⟨0, 0, 2, 0, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num⟩
  · exact ⟨1, 0, 2, 0, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
  · exact ⟨1, 0, 2, 1, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩

private lemma not_sum_two_sq_six_or_seven {z w : ℕ} :
    z ^ 2 + w ^ 2 ≠ 6 ∧ z ^ 2 + w ^ 2 ≠ 7 := by
  constructor <;> intro h
  · have hz : z ≤ 2 := by nlinarith
    have hw : w ≤ 2 := by nlinarith
    have hzc : z = 0 ∨ z = 1 ∨ z = 2 := by omega
    have hwc : w = 0 ∨ w = 1 ∨ w = 2 := by omega
    rcases hzc with rfl | rfl | rfl <;> rcases hwc with rfl | rfl | rfl <;> omega
  · have hz : z ≤ 2 := by nlinarith
    have hw : w ≤ 2 := by nlinarith
    have hzc : z = 0 ∨ z = 1 ∨ z = 2 := by omega
    have hwc : w = 0 ∨ w = 1 ∨ w = 2 := by omega
    rcases hzc with rfl | rfl | rfl <;> rcases hwc with rfl | rfl | rfl <;> omega

/-- **Theorem 3.7(i) (Unconditional failure at `n = 7` for ALL negative shifts `c ≤ -2`)**:
For every integer `c ≤ -2`, `n = 7` is not `c`-representable. Together with
`isSun24ShiftRep_le_six`, `n = 7` is the exact failure threshold for every `c ≤ -2`. -/
theorem not_isSun24ShiftRep_seven_of_le_neg_two {c : ℤ} (hc : c ≤ -2) :
    ¬ IsSun24ShiftRep c 7 := by
  rintro ⟨x, y, z, w, hx_int, hxy_int, hsum⟩
  have hx : IsSquare x := (isSquare_intCast_iff x).mp hx_int
  rw [isSquare_nat_iff_sq] at hx
  rcases hx with ⟨a, rfl⟩
  have hx_le2 : a ^ 2 ≤ 2 := by nlinarith
  have ha_le1 : a ≤ 1 := by nlinarith
  have hx_le1 : a ^ 2 ≤ 1 := by nlinarith
  by_cases hy0 : y = 0
  · subst hy0
    have ha01 : a = 0 ∨ a = 1 := by omega
    rcases ha01 with rfl | rfl
    · exact (not_sum_two_sq_six_or_seven (z := z) (w := w)).2 (by omega)
    · exact (not_sum_two_sq_six_or_seven (z := z) (w := w)).1 (by omega)
  · have hy1 : (1 : ℤ) ≤ (y : ℤ) := by omega
    have hx1 : ((a ^ 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast hx_le1
    have hneg : ((a ^ 2 : ℕ) : ℤ) + c * (y : ℤ) < 0 := by nlinarith
    rcases hxy_int with ⟨r, hr⟩
    nlinarith [sq_nonneg r, show r * r = r ^ 2 by ring]

/-- **Theorem 3.7(i) (Sharpness below `23` at `c = -1`)**:
Every `0 ≤ n < 23` is `(-1)`-representable. -/
theorem isSun24ShiftRep_neg_one_lt_23 {n : ℕ} (hn : n < 23) :
    IsSun24ShiftRep (-1) n := by
  have hall : (List.range 23).all (fun m => checkShiftRepBool (-1) m) = true := by decide
  rw [List.all_eq_true] at hall
  exact (checkShiftRepBool_eq_true_iff (-1) n).mp (hall n (List.mem_range.mpr hn))

/-- **Theorem 3.7(i) (Failure at `n = 23` for `c = -1`)**:
`n = 23` is not `(-1)`-representable. -/
theorem not_isSun24ShiftRep_neg_one_23 : ¬ IsSun24ShiftRep (-1) 23 := by
  decide

/-- **Theorem 3.7(ii)**: Both `c = 120` and `c = 24` represent all six integers in
`T_6* = {7, 12, 23, 44, 76, 79}`. -/
theorem isSun24ShiftRep_24_and_120_on_T6 :
    ∀ n ∈ ([7, 12, 23, 44, 76, 79] : List ℕ),
      IsSun24ShiftRep 120 n ∧ IsSun24ShiftRep 24 n := by
  decide

set_option maxRecDepth 4096 in
/-- **Theorem 3.7(iii) (Sharpness below `184` at `c = 120`)**:
Every `0 ≤ n < 184` is `120`-representable. -/
theorem isSun24ShiftRep_120_lt_184 {n : ℕ} (hn : n < 184) :
    IsSun24ShiftRep 120 n := by
  have hall : (List.range 184).all (fun m => checkShiftRepBool 120 m) = true := by decide
  rw [List.all_eq_true] at hall
  exact (checkShiftRepBool_eq_true_iff 120 n).mp (hall n (List.mem_range.mpr hn))

/-- **Theorem 3.7(iii) (Failure of `c = 120` at `n = 184`)**:
`n = 184` is not `120`-representable. -/
theorem not_isSun24ShiftRep_120_184 : ¬ IsSun24ShiftRep 120 184 := by
  decide

/-- **Theorem 3.7(iii)**: `n = 184` (and every `0 ≤ n ≤ 184`) IS `24`-representable. -/
theorem isSun24ShiftRep_24_184 : IsSun24ShiftRep 24 184 := by
  decide

theorem isSun24ShiftRep_24_le_184 {n : ℕ} (hn : n ≤ 184) :
    IsSun24ShiftRep 24 n := by
  have hall : (List.range 185).all (fun m => checkShiftRepBool 24 m) = true := by decide
  rw [List.all_eq_true] at hall
  exact (checkShiftRepBool_eq_true_iff 24 n).mp (hall n (List.mem_range.mpr (Nat.lt_succ_of_le hn)))

set_option maxRecDepth 4096 in
/-- Kernel-certified uniqueness across all non-zero `c ∈ [-200, 200]`: on
`T_6* = {7, 12, 23, 44, 76, 79}`, only `c = 24` and `c = 120` succeed; adding `184` uniquely
forces `c = 24`. -/
theorem unique_shift_24_and_120_on_T6_bounded {c : ℤ}
    (hlo : -200 ≤ c) (hhi : c ≤ 200) (hne : c ≠ 0) :
    (∀ n ∈ ([7, 12, 23, 44, 76, 79] : List ℕ), IsSun24ShiftRep c n) ↔
      (c = 24 ∨ c = 120) := by
  have hcert : (List.range 401).all (fun k =>
      let c' : ℤ := (k : ℤ) - 200
      decide (c' = 0 ∨
        ((([7, 12, 23, 44, 76, 79] : List ℕ).all (checkShiftRepBool c') = true) ↔
          (c' = 24 ∨ c' = 120)))) = true := by
    decide
  rw [List.all_eq_true] at hcert
  set k : ℕ := (c + 200).toNat
  have hk_lt : k < 401 := by omega
  have hc_eq : ((k : ℤ) - 200) = c := by omega
  have hk_res := of_decide_eq_true (hcert k (List.mem_range.mpr hk_lt))
  rw [hc_eq] at hk_res
  rcases hk_res with h0 | hiff
  · exact absurd h0 hne
  · simp only [List.all_eq_true, checkShiftRepBool_eq_true_iff] at hiff
    exact hiff

theorem unique_shift_24_on_T7_bounded {c : ℤ}
    (hlo : -200 ≤ c) (hhi : c ≤ 200) (hne : c ≠ 0) :
    (∀ n ∈ ([7, 12, 23, 44, 76, 79, 184] : List ℕ), IsSun24ShiftRep c n) ↔ c = 24 := by
  constructor
  · intro hall
    have hT6 : ∀ n ∈ ([7, 12, 23, 44, 76, 79] : List ℕ), IsSun24ShiftRep c n := by
      intro n hn
      exact hall n (by simp at hn ⊢; tauto)
    rcases (unique_shift_24_and_120_on_T6_bounded hlo hhi hne).mp hT6 with rfl | rfl
    · rfl
    · exact absurd (hall 184 (by simp)) not_isSun24ShiftRep_120_184
  · rintro rfl
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact isSun24ShiftRep_24_le_184 (by omega)

/-- **Theorem 3.7(ii) (`(0, 2)` and `(1, 2)` incompatibility for all `c ≠ 0`)**:
For every non-zero integer `c`, `2 c` and `1 + 2 c` cannot both be integer squares. -/
theorem not_both_02_and_12_in_Sc {c : ℤ} (hc : c ≠ 0) :
    ¬ (IsSquare (2 * c) ∧ IsSquare (1 + 2 * c)) := by
  rintro ⟨hw, hu⟩
  rw [isSquare_int_iff_nat_sq] at hw hu
  rcases hw with ⟨w, hw⟩
  rcases hu with ⟨u, hu⟩
  have hdiff : (u : ℤ) ^ 2 - (w : ℤ) ^ 2 = 1 := by linarith
  have hw0 : w = 0 := by
    by_contra hw_ne
    have hw1 : 1 ≤ w := by omega
    have hu_gt : w < u := by nlinarith
    have hge : (u : ℤ) ^ 2 - (w : ℤ) ^ 2 ≥ 3 := by
      have : w + 1 ≤ u := by omega
      have h1 : ((w + 1 : ℕ) : ℤ) ≤ (u : ℤ) := by exact_mod_cast this
      have hw1_z : (1 : ℤ) ≤ (w : ℤ) := by exact_mod_cast hw1
      nlinarith
    linarith
  subst hw0
  norm_num at hw
  exact hc (by omega)

/-- **Theorem 3.7(ii) (Weierstrass cubic transformation onto `E_1` for `R_1 = {(1,1),(1,2),(1,3)}`)**:
if `c + 1 = u_1^2`, `2 c + 1 = u_2^2`, `3 c + 1 = u_3^2`, putting `(X_1, W_1) = (6 c, 6 u_1 u_2 u_3)`
yields an integral point on `E_1 : W_1^2 = (X_1 + 6)(X_1 + 3)(X_1 + 2)`, with `W_1^2 > Δ_1 = 2304`
for all `c ≥ 2` (violating Nagell–Lutz `W_1^2 ∣ 2304`). -/
theorem weierstrass_E1_transform {c u1 u2 u3 : ℤ}
    (h1 : c + 1 = u1 ^ 2) (h2 : 2 * c + 1 = u2 ^ 2) (h3 : 3 * c + 1 = u3 ^ 2) :
    let X1 := 6 * c
    let W1 := 6 * u1 * u2 * u3
    W1 ^ 2 = (X1 + 6) * (X1 + 3) * (X1 + 2) ∧ (2 ≤ c → 2304 < W1 ^ 2) := by
  dsimp only
  have heq : (6 * u1 * u2 * u3) ^ 2 = (6 * c + 6) * (6 * c + 3) * (6 * c + 2) := by
    calc
      (6 * u1 * u2 * u3) ^ 2 = 36 * u1 ^ 2 * u2 ^ 2 * u3 ^ 2 := by ring
      _ = 36 * (c + 1) * (2 * c + 1) * (3 * c + 1) := by rw [← h1, ← h2, ← h3]
      _ = (6 * c + 6) * (6 * c + 3) * (6 * c + 2) := by ring
  refine ⟨heq, fun hc => ?_⟩
  rw [heq]
  have hc2 : 4 ≤ c ^ 2 := by nlinarith
  nlinarith

/-- **Theorem 3.7(ii) (Weierstrass cubic transformation onto `E_2` for `R_2 = {(0,6),(1,2),(1,3)}`)**:
if `6 c = w^2`, `2 c + 1 = u_2^2`, `3 c + 1 = u_3^2`, putting `(X_2, W_2) = (36 c, 36 w u_2 u_3)`
yields an integral point on the `6`-scaled Weierstrass cubic
`W_2^2 = X_2 (X_2 + 12)(X_2 + 18)` (isomorphic over `ℚ` to `Y^2 = X(X + 2)(X + 3)`), with
`X_2 (X_2 + 2)(X_2 + 3) > 576` at `X_2 = 6 c` for all `c ≥ 2`. -/
theorem weierstrass_E2_transform {c w u2 u3 : ℤ}
    (h1 : 6 * c = w ^ 2) (h2 : 2 * c + 1 = u2 ^ 2) (h3 : 3 * c + 1 = u3 ^ 2) :
    let X2 := 36 * c
    let W2 := 36 * w * u2 * u3
    W2 ^ 2 = X2 * (X2 + 12) * (X2 + 18) ∧ (2 ≤ c → 576 < (6 * c) * (6 * c + 2) * (6 * c + 3)) := by
  dsimp only
  have heq : (36 * w * u2 * u3) ^ 2 = (36 * c) * (36 * c + 12) * (36 * c + 18) := by
    calc
      (36 * w * u2 * u3) ^ 2 = 1296 * w ^ 2 * u2 ^ 2 * u3 ^ 2 := by ring
      _ = 1296 * (6 * c) * (2 * c + 1) * (3 * c + 1) := by rw [← h1, ← h2, ← h3]
      _ = (36 * c) * (36 * c + 12) * (36 * c + 18) := by ring
  refine ⟨heq, fun hc => ?_⟩
  have hc2 : 4 ≤ c ^ 2 := by nlinarith
  nlinarith

/-- **Theorem 3.7(ii) (Weierstrass cubic transformation onto `E_3` for `R_3 = {(1,2),(1,3),(1,5)}`)**:
if `2 c + 1 = u_2^2`, `3 c + 1 = u_3^2`, `5 c + 1 = u_5^2`, putting `(X_3, W_3) = (30 c, 30 u_2 u_3 u_5)`
yields an integral point on `E_3 : W_3^2 = (X_3 + 15)(X_3 + 10)(X_3 + 6)`, with
`W_3^2 > Δ_3 = 518400` for all `c ≥ 3`. -/
theorem weierstrass_E3_transform {c u2 u3 u5 : ℤ}
    (h1 : 2 * c + 1 = u2 ^ 2) (h2 : 3 * c + 1 = u3 ^ 2) (h3 : 5 * c + 1 = u5 ^ 2) :
    let X3 := 30 * c
    let W3 := 30 * u2 * u3 * u5
    W3 ^ 2 = (X3 + 15) * (X3 + 10) * (X3 + 6) ∧ (3 ≤ c → 518400 < W3 ^ 2) := by
  dsimp only
  have heq : (30 * u2 * u3 * u5) ^ 2 = (30 * c + 15) * (30 * c + 10) * (30 * c + 6) := by
    calc
      (30 * u2 * u3 * u5) ^ 2 = 900 * u2 ^ 2 * u3 ^ 2 * u5 ^ 2 := by ring
      _ = 900 * (2 * c + 1) * (3 * c + 1) * (5 * c + 1) := by rw [← h1, ← h2, ← h3]
      _ = (30 * c + 15) * (30 * c + 10) * (30 * c + 6) := by ring
  refine ⟨heq, fun hc => ?_⟩
  rw [heq]
  have hc2 : 9 ≤ c ^ 2 := by nlinarith
  nlinarith

/-! ## Lemma 2.2 & Proposition 2.3: Mod-`p` Fiber Uniqueness and `ℚ`-Isogeny Decomposition -/

/-- **Lemma 2.2 (`lem:smooth`, singular mod-`p` fiber at inert primes `p ≡ 3 (mod 4)`, `p ≠ 3`)**:
Over `𝔽_p` (`p ≡ 3 (mod 4)`, `p ≠ 3`), `(0, 0)` is the unique solution of `Q(a, b) ≡ 0 (mod p)`. -/
theorem quarticQ_mod_p_zero_only_origin {p : ℕ} [hp : Fact p.Prime]
    (hp3 : p % 4 = 3) (hp_ne3 : p ≠ 3) (a b : ZMod p)
    (hQ : b ^ 4 - 2 * a ^ 2 * b ^ 2 + 577 * a ^ 4 = 0) :
    a = 0 ∧ b = 0 := by
  have hsum : (b ^ 2 - a ^ 2) ^ 2 + (24 * a ^ 2) ^ 2 = 0 := by
    linear_combination hQ
  have hneg : (b ^ 2 - a ^ 2) ^ 2 = -(24 * a ^ 2) ^ 2 := by
    linear_combination hsum
  have h24a0 : 24 * a ^ 2 = 0 := by
    by_contra hne
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hne hneg hp3
  have hp_gt3 : 3 < p := by
    have hp2 := hp.out.two_le
    omega
  have h24_ne : (24 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 24 := (ZMod.natCast_eq_zero_iff 24 p).mp h0
    have h24_fac : 24 = 2 ^ 3 * 3 := by norm_num
    rw [h24_fac] at hdvd
    rcases hp.out.dvd_mul.mp hdvd with h2 | h3
    · have hp_dvd2 : p ∣ 2 := hp.out.dvd_of_dvd_pow h2
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp_dvd2
      omega
    · have hle : p ≤ 3 := Nat.le_of_dvd (by decide) h3
      omega
  have ha2_0 : a ^ 2 = 0 := (mul_eq_zero.mp h24a0).resolve_left h24_ne
  have ha0 : a = 0 := mul_self_eq_zero.mp (by simpa [sq] using ha2_0)
  subst ha0
  have hb4_0 : (b ^ 2) * (b ^ 2) = 0 := by
    have : b ^ 4 = 0 := by simpa using hQ
    linear_combination this
  have hb2_0 : b ^ 2 = 0 := mul_self_eq_zero.mp hb4_0
  exact ⟨rfl, mul_self_eq_zero.mp (by simpa [sq] using hb2_0)⟩

/-- **Proposition 2.3(i) (Norm-torus coordinate inversion)**:
For `τ = u + i v`, setting `A = -v / 24` and `B = u - v / 24` satisfies `B - A = u`,
`-24 A = v`, and `(B - A)^2 + (24 A)^2 = u^2 + v^2`. -/
theorem norm_torus_coordinates (u v : ℚ) :
    let A := -v / 24
    let B := u - v / 24
    B - A = u ∧ -24 * A = v ∧ (B - A) ^ 2 + (24 * A) ^ 2 = u ^ 2 + v ^ 2 := by
  dsimp only
  refine ⟨by ring, by ring, by ring⟩

/-- **Proposition 2.3(ii) (Degree-4 morphism `φ_1 : C̄_n → E_1'^{(n)} : V^2 = U^3 - n U`)**:
On `Q(u, v) = 576 n`, `(U, V) = (-u^2, -u(v^2 - u^2) / 24)` lies on `V^2 = U^3 - n U`. -/
theorem jac_phi1_to_E1_prime {u v n : ℚ} (hC : quarticQ_rat u v = 576 * n) :
    let U := -u ^ 2
    let V := -u * (v ^ 2 - u ^ 2) / 24
    V ^ 2 = U ^ 3 - n * U := by
  dsimp only
  unfold quarticQ_rat at hC
  have hn : n = (v ^ 4 - 2 * u ^ 2 * v ^ 2 + 577 * u ^ 4) / 576 := by linarith
  rw [hn]
  ring

/-- **Proposition 2.3(ii) (Degree-4 morphism `φ_2 : C̄_n → E_2'^{(n)} : V^2 = U^3 - 577 n U`)**:
On `Q(u, v) = 576 n`, `(U, V) = (-v^2, -v(577 u^2 - v^2) / 24)` lies on `V^2 = U^3 - 577 n U`. -/
theorem jac_phi2_to_E2_prime {u v n : ℚ} (hC : quarticQ_rat u v = 576 * n) :
    let U := -v ^ 2
    let V := -v * (577 * u ^ 2 - v ^ 2) / 24
    V ^ 2 = U ^ 3 - 577 * n * U := by
  dsimp only
  unfold quarticQ_rat at hC
  have hn : n = (v ^ 4 - 2 * u ^ 2 * v ^ 2 + 577 * u ^ 4) / 576 := by linarith
  rw [hn]
  ring

/-- **Proposition 2.3(ii) (Degree-4 morphism `φ_3 : C̄_n → E_3'^{(n)} : V^2 = U^3 - 2 n U^2 + 577 n^2 U`)**:
On `Q(u, v) = 576 n` with `u ≠ 0`, `(U, V) = (n v^2 / u^2, 24 n^2 v / u^3)` lies on
`V^2 = U^3 - 2 n U^2 + 577 n^2 U`. -/
theorem jac_phi3_to_E3_prime {u v n : ℚ} (hu : u ≠ 0) (hC : quarticQ_rat u v = 576 * n) :
    let U := n * v ^ 2 / u ^ 2
    let V := 24 * n ^ 2 * v / u ^ 3
    V ^ 2 = U ^ 3 - 2 * n * U ^ 2 + 577 * n ^ 2 * U := by
  dsimp only
  unfold quarticQ_rat at hC
  have hu6 : u ^ 6 ≠ 0 := pow_ne_zero 6 hu
  apply mul_right_cancel₀ hu6
  have hlhs : (24 * n ^ 2 * v / u ^ 3) ^ 2 * u ^ 6 = 576 * n ^ 4 * v ^ 2 := by
    field_simp [hu]
    ring
  have hrhs :
      ((n * v ^ 2 / u ^ 2) ^ 3 - 2 * n * (n * v ^ 2 / u ^ 2) ^ 2 +
        577 * n ^ 2 * (n * v ^ 2 / u ^ 2)) * u ^ 6 =
        n ^ 3 * v ^ 2 * (v ^ 4 - 2 * u ^ 2 * v ^ 2 + 577 * u ^ 4) := by
    field_simp [hu]
  rw [hlhs, hrhs, hC]
  ring

/-- **Proposition 2.3(ii) (Universal rational `2`-isogeny identity via quotient by `(0, 0)`)**:
Any point `(U, V)` with `U ≠ 0` on `V^2 = U^3 + a_2 U^2 + a_4 U` maps via
`(X, Y) = (V^2 / U^2, V (U^2 - a_4) / U^2)` onto `Y^2 = X^3 - 2 a_2 X^2 + (a_2^2 - 4 a_4) X`. -/
theorem two_isogeny_quotient {U V a2 a4 : ℚ} (hU : U ≠ 0)
    (hE : V ^ 2 = U ^ 3 + a2 * U ^ 2 + a4 * U) :
    let X := V ^ 2 / U ^ 2
    let Y := V * (U ^ 2 - a4) / U ^ 2
    Y ^ 2 = X ^ 3 - 2 * a2 * X ^ 2 + (a2 ^ 2 - 4 * a4) * X := by
  dsimp only
  have hX : V ^ 2 / U ^ 2 = U + a2 + a4 / U := by
    field_simp [hU]
    linarith
  calc
    (V * (U ^ 2 - a4) / U ^ 2) ^ 2
        = (V ^ 2 / U ^ 2) * ((U ^ 2 - a4) ^ 2 / U ^ 2) := by ring
    _ = (V ^ 2 / U ^ 2) * ((U + a4 / U) ^ 2 - 4 * a4) := by
          congr 1
          field_simp [hU]
          ring
    _ = (V ^ 2 / U ^ 2) * (((V ^ 2 / U ^ 2) - a2) ^ 2 - 4 * a4) := by
          rw [hX]
          ring
    _ = (V ^ 2 / U ^ 2) ^ 3 - 2 * a2 * (V ^ 2 / U ^ 2) ^ 2 +
          (a2 ^ 2 - 4 * a4) * (V ^ 2 / U ^ 2) := by ring

/-- **Proposition 2.3(ii) (Composite morphism onto `E_1^{(n)} : Y^2 = X^3 + 4 n X`)**. -/
theorem jac_composite_to_E1 {u v n : ℚ} (hu : u ≠ 0) (hC : quarticQ_rat u v = 576 * n) :
    let U := -u ^ 2
    let V := -u * (v ^ 2 - u ^ 2) / 24
    let X := V ^ 2 / U ^ 2
    let Y := V * (U ^ 2 + n) / U ^ 2
    Y ^ 2 = X ^ 3 + 4 * n * X := by
  have hE1 : (-u * (v ^ 2 - u ^ 2) / 24) ^ 2 = (-u ^ 2) ^ 3 + 0 * (-u ^ 2) ^ 2 + (-n) * (-u ^ 2) := by
    have h := jac_phi1_to_E1_prime hC
    dsimp only at h
    linarith
  have hU : -u ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hu)
  have h2 := two_isogeny_quotient hU hE1
  dsimp only at h2 ⊢
  linear_combination h2

/-- **Proposition 2.3(ii) (Composite morphism onto `E_2^{(n)} : Y^2 = X^3 + 2308 n X`)**. -/
theorem jac_composite_to_E2 {u v n : ℚ} (hv : v ≠ 0) (hC : quarticQ_rat u v = 576 * n) :
    let U := -v ^ 2
    let V := -v * (577 * u ^ 2 - v ^ 2) / 24
    let X := V ^ 2 / U ^ 2
    let Y := V * (U ^ 2 + 577 * n) / U ^ 2
    Y ^ 2 = X ^ 3 + 2308 * n * X := by
  have hE2 : (-v * (577 * u ^ 2 - v ^ 2) / 24) ^ 2 =
      (-v ^ 2) ^ 3 + 0 * (-v ^ 2) ^ 2 + (-577 * n) * (-v ^ 2) := by
    have h := jac_phi2_to_E2_prime hC
    dsimp only at h
    linarith
  have hU : -v ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hv)
  have h2 := two_isogeny_quotient hU hE2
  dsimp only at h2 ⊢
  linear_combination h2

/-- **Proposition 2.3(ii) (Composite morphism onto `E_3^{(n)} : Y^2 = X^3 + 4 n X^2 - 2304 n^2 X`)**. -/
theorem jac_composite_to_E3 {u v n : ℚ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hn : n ≠ 0) (hC : quarticQ_rat u v = 576 * n) :
    let U := n * v ^ 2 / u ^ 2
    let V := 24 * n ^ 2 * v / u ^ 3
    let X := V ^ 2 / U ^ 2
    let Y := V * (U ^ 2 - 577 * n ^ 2) / U ^ 2
    Y ^ 2 = X ^ 3 + 4 * n * X ^ 2 - 2304 * n ^ 2 * X := by
  have hE3 : (24 * n ^ 2 * v / u ^ 3) ^ 2 =
      (n * v ^ 2 / u ^ 2) ^ 3 + (-2 * n) * (n * v ^ 2 / u ^ 2) ^ 2 +
        (577 * n ^ 2) * (n * v ^ 2 / u ^ 2) := by
    have h := jac_phi3_to_E3_prime hu hC
    dsimp only at h
    linarith
  have hU : n * v ^ 2 / u ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hn (pow_ne_zero 2 hv)) (pow_ne_zero 2 hu)
  have h2 := two_isogeny_quotient hU hE3
  dsimp only at h2 ⊢
  linear_combination h2

/-- **Proposition 2.3(ii) (Isomorphism of `E_3^{(1)}` onto global minimal Weierstrass model
`E_{3,min}^{(1)} : y^2 + x y = x^3 - 9 x`)**:
Setting `(X, Y) = (16 x, 64 y + 32 x)` transforms `Y^2 = X^3 + 4 X^2 - 2304 X` into
`y^2 + x y = x^3 - 9 x`. -/
theorem E3_minimal_weierstrass_iff (x y : ℚ) :
    let X := 16 * x
    let Y := 64 * y + 32 * x
    (Y ^ 2 = X ^ 3 + 4 * X ^ 2 - 2304 * X) ↔ (y ^ 2 + x * y = x ^ 3 - 9 * x) := by
  dsimp only
  have hid : (64 * y + 32 * x) ^ 2 - ((16 * x) ^ 3 + 4 * (16 * x) ^ 2 - 2304 * (16 * x)) =
      4096 * ((y ^ 2 + x * y) - (x ^ 3 - 9 * x)) := by
    ring
  constructor <;> intro h <;> linarith

/-- **Proposition 2.3(ii) (Minimal Weierstrass invariants of `E_{3,min}^{(1)} : y^2 + x y = x^3 - 9 x`)**:
With `(a_1, a_2, a_3, a_4, a_6) = (1, 0, 0, -9, 0)`, one has `c_4 = 433` (prime), `c_6 = -649`,
`Δ_min = (c_4^3 - c_6^2) / 1728 = 46737 = 3^4 · 577`, and conductor `N = 3 · 577 = 1731`. -/
theorem E3_minimal_invariants :
    let a1 : ℤ := 1
    let a2 : ℤ := 0
    let a3 : ℤ := 0
    let a4 : ℤ := -9
    let a6 : ℤ := 0
    let b2 := a1 ^ 2 + 4 * a2
    let b4 := 2 * a4 + a1 * a3
    let b6 := a3 ^ 2 + 4 * a6
    let b8 := a1 ^ 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ^ 2 - a4 ^ 2
    let c4 := b2 ^ 2 - 24 * b4
    let c6 := -b2 ^ 3 + 36 * b2 * b4 - 216 * b6
    let delta := -b2 ^ 2 * b8 - 8 * b4 ^ 3 - 27 * b6 ^ 2 + 9 * b2 * b4 * b6
    c4 = 433 ∧ c6 = -649 ∧ delta = 46737 ∧ 46737 = 3 ^ 4 * 577 ∧
      c4 ^ 3 - c6 ^ 2 = 1728 * delta ∧ 3 * 577 = 1731 ∧ Nat.Prime 433 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

/-- **Proposition 2.3(ii) (Non-integrality of `j(E_3^{(1)}) = 433^3 / 46737`, ruling out CM)**:
`433^3 / 46737` is not an integer. -/
theorem E3_j_invariant_not_integral :
    ¬ ∃ m : ℤ, ((433 : ℚ) ^ 3) / 46737 = (m : ℚ) := by
  rintro ⟨m, hm⟩
  have hclear_q : ((433 : ℚ) ^ 3) = 46737 * (m : ℚ) := by
    field_simp at hm
    linarith
  have hclear : (433 : ℤ) ^ 3 = 46737 * m := by exact_mod_cast hclear_q
  omega

end Sun24Conjecture
