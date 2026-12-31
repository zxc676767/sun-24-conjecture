module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Sun24Conjecture.Why24Complete

@[expose] public section

/-!
# Theorem 3.7 ("Why 24?"): Unconditional Elementary `2`-Descents, Pell Orbits, & Baker–Davenport

This module upgrades the formalization of Theorem 3.7 (`thm:why24`) in `Why24Complete.lean` by:
1. **Unconditional Elementary `2`-Descent Infinite Descents (`0` hypotheses)**:
   Proving `no_pos_R1_unconditional`, `no_pos_R2_unconditional`, and `no_pos_R3_unconditional`
   directly in `ℕ`/`ℤ` by Fermat infinite descent without any Nagell–Lutz hypotheses, and deducing
   `why24_T6_only_24_or_pell_unconditional` (`c = 24 ∨ isPellTripleInSc c` across all `c ∈ ℤ \ {0}`
   representing `T_6* = {7, 12, 23, 44, 76, 79}`).
2. **Complete Pell Orbit Classification & Linear Forms in Three Logarithms (`0` hypotheses)**:
   Classifying all positive integer solutions of the six binary Pell equations underlying
   `P_1, P_2, P_3, P_4` via Fermat–Lagrange descent onto the six explicit recurrence orbits,
   proving exact real algebraic closed forms, non-vanishing `0 < |Λ_r(m, n)|`, exponential
   decay `|m κ_r - n + μ_r| ≤ 4 B_r^{-m}`, and finite kernel exhaustion for `0 ≤ m ≤ 22`.
3. **54-Digit Rational Taylor Logarithm Bounds & Kernel-Certified Baker–Davenport Reduction**:
   Enclosing `κ_r` and `μ_r` to `10^{-45}` inside Lean's kernel via `Real.abs_log_sub_add_sum_range_le`
   and applying `baker_davenport_reduction_zpow` / `baker_davenport_log_bound` to reduce
   `m ≤ 2 * 10 ^ 18` down to `m ≤ 22` (`c ∈ {24, 120}`), leaving only the single pure
   transcendental cap `MatveevThreeLogBoundProp` in `thm_why24_from_matveev_only`.
-/

namespace Sun24Conjecture

/-! ## Part 1: Elementary Coprime Factorization & Bilinear GCD Decomposition Lemmas -/

private lemma j4_sq_of_coprime_mul_eq_sq {a b c : ℕ}
    (hcop : Nat.Coprime a b) (hmul : a * b = c ^ 2) :
    ∃ u v : ℕ, a = u ^ 2 ∧ b = v ^ 2 ∧ u * v = c := by
  have hgcd : Int.gcd (a : ℤ) (b : ℤ) = 1 := by simpa using hcop
  have hmul_z : (a : ℤ) * (b : ℤ) = (c : ℤ) ^ 2 := by exact_mod_cast hmul
  obtain ⟨u, hu⟩ := Int.sq_of_gcd_eq_one hgcd hmul_z
  have hu_pos : (a : ℤ) = u ^ 2 := by
    rcases hu with h1 | h2
    · exact h1
    · have ha0 : (a : ℤ) = 0 := by nlinarith [sq_nonneg u, Nat.cast_nonneg (α := ℤ) a]
      have hu0 : u = 0 := by nlinarith [sq_nonneg u]
      rw [ha0, hu0]; ring
  rw [Int.gcd_comm] at hgcd
  rw [mul_comm] at hmul_z
  obtain ⟨v, hv⟩ := Int.sq_of_gcd_eq_one hgcd hmul_z
  have hv_pos : (b : ℤ) = v ^ 2 := by
    rcases hv with h1 | h2
    · exact h1
    · have hb0 : (b : ℤ) = 0 := by nlinarith [sq_nonneg v, Nat.cast_nonneg (α := ℤ) b]
      have hv0 : v = 0 := by nlinarith [sq_nonneg v]
      rw [hb0, hv0]; ring
  have ha_nat : a = u.natAbs ^ 2 := by
    have : (a : ℤ) = ((u.natAbs : ℤ) ^ 2) := by rw [Int.natCast_natAbs, sq_abs, ← hu_pos]
    exact_mod_cast this
  have hb_nat : b = v.natAbs ^ 2 := by
    have : (b : ℤ) = ((v.natAbs : ℤ) ^ 2) := by rw [Int.natCast_natAbs, sq_abs, ← hv_pos]
    exact_mod_cast this
  have huv_sq : (u.natAbs * v.natAbs) ^ 2 = c ^ 2 := by
    calc
      (u.natAbs * v.natAbs) ^ 2 = u.natAbs ^ 2 * v.natAbs ^ 2 := by ring
      _ = a * b := by rw [← ha_nat, ← hb_nat]
      _ = c ^ 2 := hmul
  exact ⟨u.natAbs, v.natAbs, ha_nat, hb_nat,
    (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp huv_sq⟩

/-- Bilinear GCD decomposition: if `a * b = c * d` with `a, b, c, d ≥ 1`, `Coprime a b`, and
`Coprime c d`, then there exist pairwise-coprime `p, q, r, s ≥ 1` such that
`a = p * q`, `b = r * s`, `c = p * r`, and `d = q * s`. -/
private lemma j4_coprime_mul_eq_mul_decomp {a b c d : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (_hd : 1 ≤ d)
    (hcop_ab : Nat.Coprime a b) (hcop_cd : Nat.Coprime c d)
    (hmul : a * b = c * d) :
    ∃ p q r s : ℕ,
      1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ r ∧ 1 ≤ s ∧
      Nat.Coprime p q ∧ Nat.Coprime p r ∧ Nat.Coprime p s ∧
      Nat.Coprime q r ∧ Nat.Coprime q s ∧ Nat.Coprime r s ∧
      a = p * q ∧ b = r * s ∧ c = p * r ∧ d = q * s := by
  have hp_pos_raw : 1 ≤ Nat.gcd a c := Nat.gcd_pos_of_pos_left c ha
  have hdvd_a : Nat.gcd a c ∣ a := Nat.gcd_dvd_left a c
  have hdvd_c : Nat.gcd a c ∣ c := Nat.gcd_dvd_right a c
  generalize hp_def : Nat.gcd a c = p at hp_pos_raw hdvd_a hdvd_c
  rcases hdvd_a with ⟨q, ha_eq⟩
  rcases hdvd_c with ⟨r, hc_eq⟩
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · rw [mul_zero] at ha_eq; omega
    · exact h
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · rw [mul_zero] at hc_eq; omega
    · exact h
  have hcop_qr : Nat.Coprime q r := by
    have hg : p * Nat.gcd q r = p := by
      rw [← Nat.gcd_mul_left, ← ha_eq, ← hc_eq, hp_def]
    have h1 : Nat.gcd q r = 1 := by
      nlinarith [Nat.gcd_pos_of_pos_left r hq_pos]
    exact h1
  have hqb_rd : q * b = r * d := by
    have : p * (q * b) = p * (r * d) := by
      calc
        p * (q * b) = (p * q) * b := by ring
        _ = a * b := by rw [← ha_eq]
        _ = c * d := hmul
        _ = (p * r) * d := by rw [hc_eq]
        _ = p * (r * d) := by ring
    exact mul_left_cancel₀ (by omega) this
  have hr_dvd_b : r ∣ b := hcop_qr.symm.dvd_of_dvd_mul_left ⟨d, hqb_rd⟩
  rcases hr_dvd_b with ⟨s, hb_eq⟩
  have hs_pos : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · rw [mul_zero] at hb_eq; omega
    · exact h
  have hd_eq : d = q * s := by
    have : r * d = r * (q * s) := by rw [← hqb_rd, hb_eq]; ring
    exact mul_left_cancel₀ (by omega) this
  have hcop_pq_rs : Nat.Coprime (p * q) (r * s) := by rw [← ha_eq, ← hb_eq]; exact hcop_ab
  have hcop_pr_qs : Nat.Coprime (p * r) (q * s) := by rw [← hc_eq, ← hd_eq]; exact hcop_cd
  have hcop_pr : Nat.Coprime p r :=
    (hcop_pq_rs.coprime_dvd_left ⟨q, rfl⟩).coprime_dvd_right ⟨s, rfl⟩
  have hcop_ps : Nat.Coprime p s :=
    (hcop_pq_rs.coprime_dvd_left ⟨q, rfl⟩).coprime_dvd_right ⟨r, mul_comm r s⟩
  have hcop_qs : Nat.Coprime q s :=
    (hcop_pq_rs.coprime_dvd_left ⟨p, mul_comm p q⟩).coprime_dvd_right ⟨r, mul_comm r s⟩
  have hcop_pq : Nat.Coprime p q :=
    (hcop_pr_qs.coprime_dvd_left ⟨r, rfl⟩).coprime_dvd_right ⟨s, rfl⟩
  have hcop_rs : Nat.Coprime r s :=
    (hcop_pr_qs.coprime_dvd_left ⟨p, mul_comm p r⟩).coprime_dvd_right ⟨q, mul_comm q s⟩
  exact ⟨p, q, r, s, hp_pos_raw, hq_pos, hr_pos, hs_pos,
    hcop_pq, hcop_pr, hcop_ps, hcop_qr, hcop_qs, hcop_rs,
    ha_eq, hb_eq, hc_eq, hd_eq⟩

/-- Odd difference-of-squares Pythagorean parametrization:
if `S^2 + 4 K^2 = W^2` with `1 ≤ S`, `1 ≤ K`, `S % 2 = 1`, and `Coprime W S`, then
`W = a^2 + b^2`, `S = b^2 - a^2`, `K = a * b` with `1 ≤ a < b`, `Coprime a b`, and
`(a + b) % 2 = 1`. -/
private lemma j4_odd_pyth_param {W S K : ℕ}
    (hS : 1 ≤ S) (hK : 1 ≤ K) (hS_odd : S % 2 = 1)
    (hcop : Nat.Coprime W S) (heq : S ^ 2 + 4 * K ^ 2 = W ^ 2) :
    ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ Nat.Coprime a b ∧ (a + b) % 2 = 1 ∧
      W = a ^ 2 + b ^ 2 ∧ S = b ^ 2 - a ^ 2 ∧ K = a * b := by
  have hS_lt_W : S < W := by nlinarith
  have hW_odd : W % 2 = 1 := by
    by_contra hWev
    have hW2 : W = 2 * (W / 2) := by omega
    have hS2 : S = 2 * (S / 2) + 1 := by omega
    rw [hW2, hS2] at heq
    have : ((2 * (S / 2) + 1) ^ 2 + 4 * K ^ 2) % 2 = 1 := by ring_nf; omega
    have : ((2 * (W / 2)) ^ 2) % 2 = 0 := by ring_nf; omega
    omega
  set t1 := (W - S) / 2
  set t2 := (W + S) / 2
  have ht1 : 2 * t1 = W - S := by omega
  have ht2 : 2 * t2 = W + S := by omega
  have ht1_lt_t2 : t1 < t2 := by omega
  have hprod : t1 * t2 = K ^ 2 := by
    have h4 : (4 : ℤ) * ((t1 : ℤ) * (t2 : ℤ)) = 4 * (K : ℤ) ^ 2 := by
      have ht1z : 2 * (t1 : ℤ) = (W : ℤ) - (S : ℤ) := by zify [hS_lt_W.le] at ht1; exact ht1
      have ht2z : 2 * (t2 : ℤ) = (W : ℤ) + (S : ℤ) := by exact_mod_cast ht2
      have heqz : (S : ℤ) ^ 2 + 4 * (K : ℤ) ^ 2 = (W : ℤ) ^ 2 := by exact_mod_cast heq
      calc
        (4 : ℤ) * ((t1 : ℤ) * (t2 : ℤ)) = (2 * (t1 : ℤ)) * (2 * (t2 : ℤ)) := by ring
        _ = ((W : ℤ) - (S : ℤ)) * ((W : ℤ) + (S : ℤ)) := by rw [ht1z, ht2z]
        _ = (W : ℤ) ^ 2 - (S : ℤ) ^ 2 := by ring
        _ = 4 * (K : ℤ) ^ 2 := by linarith
    have h4n : 4 * (t1 * t2) = 4 * K ^ 2 := by exact_mod_cast h4
    omega
  have hcop_t : Nat.Coprime t1 t2 := by
    refine Nat.coprime_of_dvd' fun p _ hp1 hp2 => ?_
    have hpW : p ∣ W := by
      have : t1 + t2 = W := by omega
      rw [← this]; exact dvd_add hp1 hp2
    have hpS : p ∣ S := by
      have : t2 - t1 = S := by omega
      rw [← this]; exact Nat.dvd_sub hp2 hp1
    exact hcop.gcd_eq_one ▸ Nat.dvd_gcd hpW hpS
  obtain ⟨a, b, ht1_eq, ht2_eq, hab_K⟩ := j4_sq_of_coprime_mul_eq_sq hcop_t hprod
  have ha_pos : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at hab_K; omega
    · exact h
  have ha_lt_b : a < b := by nlinarith
  have hcop_ab : Nat.Coprime a b := by
    rw [ht1_eq, ht2_eq] at hcop_t
    exact (hcop_t.coprime_dvd_left ⟨a, sq a⟩).coprime_dvd_right ⟨b, sq b⟩
  have hW_ab : W = a ^ 2 + b ^ 2 := by omega
  have hS_ab : S = b ^ 2 - a ^ 2 := by omega
  have hab_odd : (a + b) % 2 = 1 := by
    by_contra hev
    have : (a ^ 2 + b ^ 2) % 2 = 0 := by
      rcases Nat.even_or_odd a with ⟨k1, rfl⟩ | ⟨k1, rfl⟩
      · have hb_ev : b = 2 * (b / 2) := by omega
        rw [hb_ev]; ring_nf; omega
      · have hb_od : b = 2 * (b / 2) + 1 := by omega
        rw [hb_od]; ring_nf; omega
    omega
  exact ⟨a, b, ha_pos, ha_lt_b, hcop_ab, hab_odd, hW_ab, hS_ab, hab_K.symm⟩

private lemma j4_sq_mod_three (n : ℕ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h0 | h1 | h2
  · left; have hn : n = 3 * (n / 3) := by omega
    rw [hn]; ring_nf; omega
  · right; have hn : n = 3 * (n / 3) + 1 := by omega
    rw [hn]; ring_nf; omega
  · right; have hn : n = 3 * (n / 3) + 2 := by omega
    rw [hn]; ring_nf; omega

private lemma j4_odd_sq_mod_eight {n : ℕ} (h : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  have hn : n = 2 * (n / 2) + 1 := by omega
  rw [hn]
  rcases Nat.even_or_odd (n / 2) with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk]; ring_nf; omega
  · rw [hk]; ring_nf; omega

private lemma j4_sq_mod_five (n : ℕ) :
    n ^ 2 % 5 = 0 ∨ n ^ 2 % 5 = 1 ∨ n ^ 2 % 5 = 4 := by
  have h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h with h0 | h1 | h2 | h3 | h4
  · left; have hn : n = 5 * (n / 5) := by omega
    rw [hn]; ring_nf; omega
  · right; left; have hn : n = 5 * (n / 5) + 1 := by omega
    rw [hn]; ring_nf; omega
  · right; right; have hn : n = 5 * (n / 5) + 2 := by omega
    rw [hn]; ring_nf; omega
  · right; right; have hn : n = 5 * (n / 5) + 3 := by omega
    rw [hn]; ring_nf; omega
  · right; left; have hn : n = 5 * (n / 5) + 4 := by omega
    rw [hn]; ring_nf; omega

/-! ## Part 2: Unified Infinite Descent for `R_1` (`k = 3`) and `R_3` (`k = 5`) -/

private lemma j4_check_mod8_five (P Q R S : ℕ)
    (h1 : (P * Q + R * S) % 2 = 1) (h2 : (P * R + Q * S) % 2 = 1) (hPQ : (P * Q) % 2 = 1) :
    (P : ℤ) ^ 2 * (5 * (Q : ℤ) ^ 2 - (R : ℤ) ^ 2) ≠
      (S : ℤ) ^ 2 * ((Q : ℤ) ^ 2 - 5 * (R : ℤ) ^ 2) := by
  intro hEq
  have hP_odd : P % 2 = 1 := by
    by_contra hev
    have hP2 : P = 2 * (P / 2) := by omega
    have hmul0 : (P * Q) % 2 = 0 := by rw [hP2]; ring_nf; omega
    omega
  have hQ_odd : Q % 2 = 1 := by
    by_contra hev
    have hQ2 : Q = 2 * (Q / 2) := by omega
    have hmul0 : (P * Q) % 2 = 0 := by rw [hQ2]; ring_nf; omega
    omega
  have hRS_ev : (R * S) % 2 = 0 := by omega
  have hRS_opp : (R % 2 = 0 ∧ S % 2 = 1) ∨ (R % 2 = 1 ∧ S % 2 = 0) := by
    by_cases hR : R % 2 = 0
    · left
      refine ⟨hR, ?_⟩
      by_contra hS
      have hR2 : R = 2 * (R / 2) := by omega
      have hS2 : S = 2 * (S / 2) := by omega
      have hsum0 : (P * R + Q * S) % 2 = 0 := by rw [hR2, hS2]; ring_nf; omega
      omega
    · right
      refine ⟨by omega, ?_⟩
      by_contra hS
      have hR2 : R = 2 * (R / 2) + 1 := by omega
      have hS2 : S = 2 * (S / 2) + 1 := by omega
      rw [hR2, hS2] at hRS_ev; ring_nf at hRS_ev; omega
  have hP8 : (P : ℤ) ^ 2 % 8 = 1 := by exact_mod_cast j4_odd_sq_mod_eight hP_odd
  have hQ8 : (Q : ℤ) ^ 2 % 8 = 1 := by exact_mod_cast j4_odd_sq_mod_eight hQ_odd
  rcases hRS_opp with ⟨hRev, hSodd⟩ | ⟨hRodd, hSev⟩
  · have hS8 : (S : ℤ) ^ 2 % 8 = 1 := by exact_mod_cast j4_odd_sq_mod_eight hSodd
    have hR4 : (R : ℤ) ^ 2 % 8 = 0 ∨ (R : ℤ) ^ 2 % 8 = 4 := by
      have hR2 : R = 2 * (R / 2) := by omega
      rcases Nat.even_or_odd (R / 2) with ⟨m, hm⟩ | ⟨m, hm⟩
      · left; have : (R : ℤ) = 4 * m := by omega
        rw [this]; ring_nf; omega
      · right; have : (R : ℤ) = 4 * m + 2 := by omega
        rw [this]; ring_nf; omega
    have hlhs := congr_arg (· % 8) hEq
    rw [Int.mul_emod, hP8, Int.one_mul, Int.emod_emod,
        Int.mul_emod ((S : ℤ) ^ 2), hS8, Int.one_mul, Int.emod_emod] at hlhs
    rcases hR4 with h0 | h4 <;> omega
  · have hR8 : (R : ℤ) ^ 2 % 8 = 1 := by exact_mod_cast j4_odd_sq_mod_eight hRodd
    have hS4 : (S : ℤ) ^ 2 % 4 = 0 := by
      have hS2 : (S : ℤ) = 2 * ((S : ℤ) / 2) := by omega
      rw [hS2]; ring_nf; omega
    have hQR4 : ((Q : ℤ) ^ 2 - 5 * (R : ℤ) ^ 2) % 8 = 4 := by omega
    have hrhs8 : ((S : ℤ) ^ 2 * ((Q : ℤ) ^ 2 - 5 * (R : ℤ) ^ 2)) % 8 = 0 := by
      have hS_div : (S : ℤ) ^ 2 = 4 * ((S : ℤ) ^ 2 / 4) := by omega
      have hQ_div : (Q : ℤ) ^ 2 - 5 * (R : ℤ) ^ 2 =
          8 * (((Q : ℤ) ^ 2 - 5 * (R : ℤ) ^ 2) / 8) + 4 := by omega
      rw [hS_div, hQ_div]; ring_nf; omega
    have hlhs8 : ((P : ℤ) ^ 2 * (5 * (Q : ℤ) ^ 2 - (R : ℤ) ^ 2)) % 8 = 4 := by
      rw [Int.mul_emod, hP8]; omega
    omega

/-- Helper obstruction lemma for `k ∈ {3, 5}`:
`a^2 + b^2 = k * (c^2 + d^2)` and `a * b = c * d` cannot hold simultaneously for positive
coprime pairs `(a, b)` and `(c, d)` of opposite parities. -/
private lemma j4_not_sum_sq_eq_k_mul_of_mul_eq {k a b c d : ℕ}
    (hk : k = 3 ∨ k = 5)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hcop_ab : Nat.Coprime a b) (hcop_cd : Nat.Coprime c d)
    (hab_odd : (a + b) % 2 = 1) (hcd_odd : (c + d) % 2 = 1)
    (hsum : a ^ 2 + b ^ 2 = k * (c ^ 2 + d ^ 2))
    (hmul : a * b = c * d) : False := by
  rcases hk with rfl | rfl
  · have ha3 := j4_sq_mod_three a
    have hb3 := j4_sq_mod_three b
    have hdiv3 : (a ^ 2 + b ^ 2) % 3 = 0 := by omega
    have ha0 : a ^ 2 % 3 = 0 := by omega
    have hb0 : b ^ 2 % 3 = 0 := by omega
    have hp3 : Nat.Prime 3 := by decide
    have h3a : 3 ∣ a := hp3.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero ha0)
    have h3b : 3 ∣ b := hp3.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hb0)
    have : 3 ∣ Nat.gcd a b := Nat.dvd_gcd h3a h3b
    rw [hcop_ab.gcd_eq_one] at this
    omega
  · obtain ⟨p, q, r, s, _, _, _, _,
      _, _, _, _, _, _, ha_eq, hb_eq, hc_eq, hd_eq⟩ :=
      j4_coprime_mul_eq_mul_decomp ha hb hc hd hcop_ab hcop_cd hmul
    have hsep : (s : ℤ) ^ 2 * (5 * (q : ℤ) ^ 2 - (r : ℤ) ^ 2) =
        (p : ℤ) ^ 2 * ((q : ℤ) ^ 2 - 5 * (r : ℤ) ^ 2) := by
      have hz : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = 5 * ((c : ℤ) ^ 2 + (d : ℤ) ^ 2) := by
        exact_mod_cast hsum
      have ha_z : (a : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast ha_eq
      have hb_z : (b : ℤ) = (r : ℤ) * (s : ℤ) := by exact_mod_cast hb_eq
      have hc_z : (c : ℤ) = (p : ℤ) * (r : ℤ) := by exact_mod_cast hc_eq
      have hd_z : (d : ℤ) = (q : ℤ) * (s : ℤ) := by exact_mod_cast hd_eq
      rw [ha_z, hb_z, hc_z, hd_z] at hz
      linear_combination -hz
    have hsq_or_rp : (s * q) % 2 = 1 ∨ (r * p) % 2 = 1 := by
      have htmp : (p * r + q * s) % 2 = 1 := by rw [← hc_eq, ← hd_eq]; exact hcd_odd
      rw [mul_comm p r, mul_comm q s] at htmp
      omega
    rcases hsq_or_rp with hsq_odd | hrp_odd
    · exact j4_check_mod8_five s q r p
        (by rw [mul_comm s q, mul_comm r p, ← hd_eq, ← hc_eq, add_comm]; exact hcd_odd)
        (by rw [mul_comm s r, mul_comm q p, ← hb_eq, ← ha_eq, add_comm]; exact hab_odd)
        hsq_odd hsep
    · have hsep' : (p : ℤ) ^ 2 * (5 * (r : ℤ) ^ 2 - (q : ℤ) ^ 2) =
          (s : ℤ) ^ 2 * ((r : ℤ) ^ 2 - 5 * (q : ℤ) ^ 2) := by linear_combination hsep
      exact j4_check_mod8_five p r q s
        (by rw [← hc_eq, ← hd_eq]; exact hcd_odd)
        (by rw [← ha_eq, ← hb_eq]; exact hab_odd)
        (by rw [mul_comm]; exact hrp_odd) hsep'

/-- Core descent production step for `k ∈ {3, 5}`. -/
private lemma j4_descent_of_sum_sq_eq_and_mul_eq_k {k a b c d : ℕ}
    (hk_prime : Nat.Prime k) (hk_ge3 : 3 ≤ k)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hcop_ab : Nat.Coprime a b) (hcop_cd : Nat.Coprime c d)
    (hsum : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2)
    (hmul : a * b = k * (c * d)) :
    ∃ x' S' V' : ℕ, 1 ≤ x' ∧ 1 ≤ S' ∧ 1 ≤ V' ∧ Nat.Coprime x' S' ∧
      S' < a + b ∧ S' ≤ d ∧
      ((x' : ℤ) ^ 2 - (S' : ℤ) ^ 2) * ((x' : ℤ) ^ 2 - (k : ℤ) ^ 2 * (S' : ℤ) ^ 2) =
        (V' : ℤ) ^ 2 := by
  suffices hmain : ∀ A B : ℕ, 1 ≤ A → 1 ≤ B → Nat.Coprime A B →
      A ^ 2 + B ^ 2 = c ^ 2 + d ^ 2 → A * B = k * (c * d) → k ∣ A →
      ∃ x' S' V' : ℕ, 1 ≤ x' ∧ 1 ≤ S' ∧ 1 ≤ V' ∧ Nat.Coprime x' S' ∧
        S' < A + B ∧ S' ≤ d ∧
        ((x' : ℤ) ^ 2 - (S' : ℤ) ^ 2) * ((x' : ℤ) ^ 2 - (k : ℤ) ^ 2 * (S' : ℤ) ^ 2) =
          (V' : ℤ) ^ 2 by
    have hk_ab : k ∣ a * b := ⟨c * d, hmul⟩
    rcases hk_prime.dvd_mul.mp hk_ab with hka | hkb
    · exact hmain a b ha hb hcop_ab hsum hmul hka
    · obtain ⟨x', S', V', hx', hS', hV', hcop', hlt, hle, heq'⟩ :=
        hmain b a hb ha hcop_ab.symm (by linarith) (by linarith) hkb
      exact ⟨x', S', V', hx', hS', hV', hcop', by omega, hle, heq'⟩
  intro A B hA hB hcop_AB hsum_AB hmul_AB hkA
  rcases hkA with ⟨A0, rfl⟩
  have hA0 : 1 ≤ A0 := by
    rcases Nat.eq_zero_or_pos A0 with rfl | h
    · simp at hA
    · exact h
  have hcop_A0_B : Nat.Coprime A0 B :=
    Nat.Coprime.coprime_dvd_left ⟨k, mul_comm k A0⟩ hcop_AB
  have hmul0 : A0 * B = c * d :=
    mul_left_cancel₀ hk_prime.ne_zero (by linarith : k * (A0 * B) = k * (c * d))
  obtain ⟨p, q, r, s, hp, hq, hr, hs,
    _, _, hcop_ps, hcop_qr, _, _, hA0_eq, hB_eq, hc_eq, hd_eq⟩ :=
    j4_coprime_mul_eq_mul_decomp hA0 hB hc hd hcop_A0_B hcop_cd hmul0
  have hsep : (s : ℤ) ^ 2 * ((r : ℤ) ^ 2 - (q : ℤ) ^ 2) =
      (p : ℤ) ^ 2 * ((r : ℤ) ^ 2 - (k : ℤ) ^ 2 * (q : ℤ) ^ 2) := by
    have hz : ((k * A0 : ℕ) : ℤ) ^ 2 + (B : ℤ) ^ 2 = (c : ℤ) ^ 2 + (d : ℤ) ^ 2 := by
      exact_mod_cast hsum_AB
    push_cast at hz
    have hA0_z : (A0 : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hA0_eq
    have hB_z : (B : ℤ) = (r : ℤ) * (s : ℤ) := by exact_mod_cast hB_eq
    have hc_z : (c : ℤ) = (p : ℤ) * (r : ℤ) := by exact_mod_cast hc_eq
    have hd_z : (d : ℤ) = (q : ℤ) * (s : ℤ) := by exact_mod_cast hd_eq
    rw [hA0_z, hB_z, hc_z, hd_z] at hz
    linear_combination hz
  have hqr_ne : q ≠ r := by
    rintro rfl
    have hq1 : q = 1 := by simpa using hcop_qr
    subst hq1
    have hk2 : (9 : ℤ) ≤ (k : ℤ) ^ 2 := by
      have : (3 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk_ge3
      nlinarith
    have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by
      have : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
      exact sq_pos_of_pos (by linarith)
    simp only [Nat.cast_one, one_pow, sub_self, mul_zero, mul_one] at hsep
    have hneg : (p : ℤ) ^ 2 * (1 - (k : ℤ) ^ 2) < 0 :=
      mul_neg_of_pos_of_neg hp2_pos (by linarith)
    linarith
  have hdvd_nat : s ^ 2 ∣ ((r : ℤ) ^ 2 - (k : ℤ) ^ 2 * (q : ℤ) ^ 2).natAbs := by
    have hdvd_z : ((s ^ 2 : ℕ) : ℤ) ∣
        ((p ^ 2 : ℕ) : ℤ) * ((r : ℤ) ^ 2 - (k : ℤ) ^ 2 * (q : ℤ) ^ 2) := by
      refine ⟨(r : ℤ) ^ 2 - (q : ℤ) ^ 2, ?_⟩
      push_cast; exact hsep.symm
    have hdvd_abs : s ^ 2 ∣ p ^ 2 * ((r : ℤ) ^ 2 - (k : ℤ) ^ 2 * (q : ℤ) ^ 2).natAbs := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_z
      simpa [Int.natAbs_mul] using h1
    exact ((hcop_ps.symm.pow_left 2).pow_right 2).dvd_of_dvd_mul_left hdvd_abs
  rcases hdvd_nat with ⟨t, ht⟩
  have ht_pos : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · simp only [mul_zero, Int.natAbs_eq_zero] at ht
      have : (s : ℤ) ^ 2 * ((r : ℤ) ^ 2 - (q : ℤ) ^ 2) = 0 := by rw [hsep, ht, mul_zero]
      rcases mul_eq_zero.mp this with hs0 | hqr0
      · have hs_z : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
        nlinarith
      · have : q ^ 2 = r ^ 2 := by exact_mod_cast (show (q : ℤ) ^ 2 = (r : ℤ) ^ 2 by linarith)
        exact absurd ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp this) hqr_ne
    · exact h
  have hprod_sq :
      ((r : ℤ) ^ 2 - (q : ℤ) ^ 2) * ((r : ℤ) ^ 2 - (k : ℤ) ^ 2 * (q : ℤ) ^ 2) =
        ((p * s * t : ℕ) : ℤ) ^ 2 := by
    have hmul_s2 :
        (s : ℤ) ^ 2 * (((r : ℤ) ^ 2 - (q : ℤ) ^ 2) *
          ((r : ℤ) ^ 2 - (k : ℤ) ^ 2 * (q : ℤ) ^ 2)) =
        (s : ℤ) ^ 2 * ((p * s * t : ℕ) : ℤ) ^ 2 := by
      have hsq_abs : ((r : ℤ) ^ 2 - (k : ℤ) ^ 2 * (q : ℤ) ^ 2) ^ 2 =
          ((s ^ 2 * t : ℕ) : ℤ) ^ 2 := by
        rw [← ht, Int.natCast_natAbs, sq_abs]
      calc
        (s : ℤ) ^ 2 * (((r : ℤ) ^ 2 - (q : ℤ) ^ 2) *
            ((r : ℤ) ^ 2 - (k : ℤ) ^ 2 * (q : ℤ) ^ 2))
            = ((s : ℤ) ^ 2 * ((r : ℤ) ^ 2 - (q : ℤ) ^ 2)) *
                ((r : ℤ) ^ 2 - (k : ℤ) ^ 2 * (q : ℤ) ^ 2) := by ring
        _ = (p : ℤ) ^ 2 * ((r : ℤ) ^ 2 - (k : ℤ) ^ 2 * (q : ℤ) ^ 2) ^ 2 := by
            rw [hsep]; ring
        _ = (p : ℤ) ^ 2 * ((s ^ 2 * t : ℕ) : ℤ) ^ 2 := by rw [hsq_abs]
        _ = (s : ℤ) ^ 2 * ((p * s * t : ℕ) : ℤ) ^ 2 := by push_cast; ring
    have hs2_ne : (s : ℤ) ^ 2 ≠ 0 := by
      have hs_z : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
      exact ne_of_gt (sq_pos_of_pos (by linarith))
    exact mul_left_cancel₀ hs2_ne hmul_s2
  have hq_le_A0 : q ≤ A0 := by rw [hA0_eq]; exact Nat.le_mul_of_pos_left q hp
  have hA0_le_kA0 : A0 ≤ k * A0 := Nat.le_mul_of_pos_left A0 hk_prime.pos
  have hq_lt : q < k * A0 + B := by omega
  have hq_le_d : q ≤ d := by rw [hd_eq]; exact Nat.le_mul_of_pos_right q hs
  have hV_pos : 1 ≤ p * s * t := Nat.mul_pos (Nat.mul_pos hp hs) ht_pos
  exact ⟨r, q, p * s * t, hr, hq, hV_pos, hcop_qr.symm, hq_lt, hq_le_d, hprod_sq⟩

/-- For `k = 5`, `x^2 - 25 S^2` and `x^2 - S^2` (with `Coprime x S`) cannot both have the form
`± d * u^2` for `d ∈ {2, 3}` (impossible modulo `5`). -/
private lemma j4_mod5_kill_two_three {x S U W d : ℕ}
    (hd : d = 2 ∨ d = 3) (hcop : Nat.Coprime x S)
    (heq1 : x ^ 2 = S ^ 2 + d * U ^ 2 ∨ S ^ 2 = x ^ 2 + d * U ^ 2)
    (heq2 : x ^ 2 = 25 * S ^ 2 + d * W ^ 2 ∨ 25 * S ^ 2 = x ^ 2 + d * W ^ 2) : False := by
  have hx5 := j4_sq_mod_five x
  have hS5 := j4_sq_mod_five S
  have hU5 := j4_sq_mod_five U
  have hW5 := j4_sq_mod_five W
  have hx_div5 : x ^ 2 % 5 = 0 := by
    rcases hd with rfl | rfl <;> rcases heq2 with h2 | h2 <;> omega
  have hp5 : Nat.Prime 5 := by decide
  have h5x : 5 ∣ x := hp5.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hx_div5)
  have hnot5S : S ^ 2 % 5 ≠ 0 := by
    intro hS0
    have h5S : 5 ∣ S := hp5.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hS0)
    have : 5 ∣ Nat.gcd x S := Nat.dvd_gcd h5x h5S
    rw [hcop.gcd_eq_one] at this
    omega
  rcases hd with rfl | rfl <;> rcases heq1 with h1 | h1 <;> omega

/-- Clean `A * B = V^2` square-factor extraction on plain free variables `A, B : ℕ`
(zero `if ... then ... else ...`), showing `g = gcd(A, B) ∈ {1, k^2 - 1}` and
`A = g * U^2`, `B = g * W^2` with `U, W ≥ 1` and `Coprime U W`. -/
private lemma j4_factor_AB_biquad {k x S V A B : ℕ}
    (hk : k = 3 ∨ k = 5)
    (hcop : Nat.Coprime x S)
    (hA_pos : 1 ≤ A) (hB_pos : 1 ≤ B) (hAB_V2 : A * B = V ^ 2)
    (hA_def : x ^ 2 = S ^ 2 + A ∨ S ^ 2 = x ^ 2 + A)
    (hB_def : x ^ 2 = k ^ 2 * S ^ 2 + B ∨ k ^ 2 * S ^ 2 = x ^ 2 + B)
    (hdiff : A - B = (k ^ 2 - 1) * S ^ 2 ∨ B - A = (k ^ 2 - 1) * S ^ 2) :
    ∃ g U W : ℕ, (g = 1 ∨ g = k ^ 2 - 1) ∧ 1 ≤ U ∧ 1 ≤ W ∧ Nat.Coprime U W ∧
      A = g * U ^ 2 ∧ B = g * W ^ 2 := by
  have hg_pos : 1 ≤ Nat.gcd A B := Nat.gcd_pos_of_pos_left B hA_pos
  have hg_dvd_A : Nat.gcd A B ∣ A := Nat.gcd_dvd_left A B
  have hg_dvd_B : Nat.gcd A B ∣ B := Nat.gcd_dvd_right A B
  generalize hg_def : Nat.gcd A B = g at hg_pos hg_dvd_A hg_dvd_B
  have hg_cop_S : Nat.Coprime g S := by
    refine Nat.coprime_of_dvd' fun p hp hpg hpS => ?_
    have hpA : p ∣ A := dvd_trans hpg hg_dvd_A
    have hpS2 : p ∣ S ^ 2 := dvd_trans hpS ⟨S, sq S⟩
    have hpx2 : p ∣ x ^ 2 := by
      rcases hA_def with h1 | h2
      · rw [h1]; exact dvd_add hpS2 hpA
      · have : S ^ 2 - A = x ^ 2 := by omega
        rw [← this]; exact Nat.dvd_sub hpS2 hpA
    exact hcop.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hpx2) hpS
  have hg_dvd_diff : g ∣ k ^ 2 - 1 := by
    have h1 : g ∣ (k ^ 2 - 1) * S ^ 2 := by
      rcases hdiff with hd1 | hd2
      · rw [← hd1]; exact Nat.dvd_sub hg_dvd_A hg_dvd_B
      · rw [← hd2]; exact Nat.dvd_sub hg_dvd_B hg_dvd_A
    exact (hg_cop_S.pow_right 2).dvd_of_dvd_mul_right h1
  rcases hg_dvd_A with ⟨A1, hA_eq⟩
  rcases hg_dvd_B with ⟨B1, hB_eq⟩
  have hA1_pos : 1 ≤ A1 := by
    rcases Nat.eq_zero_or_pos A1 with rfl | h
    · rw [mul_zero] at hA_eq; omega
    · exact h
  have hcop_A1B1 : Nat.Coprime A1 B1 := by
    have hg1 : g * Nat.gcd A1 B1 = g := by
      rw [← Nat.gcd_mul_left, ← hA_eq, ← hB_eq, hg_def]
    have h1 : Nat.gcd A1 B1 = 1 := by
      nlinarith [Nat.gcd_pos_of_pos_left B1 hA1_pos]
    exact h1
  have hg2_V2 : (g : ℤ) ^ 2 ∣ (V : ℤ) ^ 2 := by
    refine ⟨(A1 : ℤ) * (B1 : ℤ), ?_⟩
    have hz : (A : ℤ) * (B : ℤ) = (V : ℤ) ^ 2 := by exact_mod_cast hAB_V2
    have hAz : (A : ℤ) = (g : ℤ) * (A1 : ℤ) := by exact_mod_cast hA_eq
    have hBz : (B : ℤ) = (g : ℤ) * (B1 : ℤ) := by exact_mod_cast hB_eq
    rw [← hz, hAz, hBz]; ring
  have hg_dvd_V : g ∣ V :=
    Int.ofNat_dvd.mp ((Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hg2_V2)
  rcases hg_dvd_V with ⟨V1, hV_eq⟩
  have hA1B1_sq : A1 * B1 = V1 ^ 2 := by
    have : g ^ 2 * (A1 * B1) = g ^ 2 * V1 ^ 2 := by
      calc
        g ^ 2 * (A1 * B1) = (g * A1) * (g * B1) := by ring
        _ = A * B := by rw [← hA_eq, ← hB_eq]
        _ = (g * V1) ^ 2 := by rw [hAB_V2, hV_eq]
        _ = g ^ 2 * V1 ^ 2 := by ring
    exact mul_left_cancel₀ (pow_ne_zero 2 (by omega)) this
  have hB1_pos : 1 ≤ B1 := by
    rcases Nat.eq_zero_or_pos B1 with rfl | h
    · rw [mul_zero] at hB_eq; omega
    · exact h
  obtain ⟨U, W, hA1_U, hB1_W, _⟩ := j4_sq_of_coprime_mul_eq_sq hcop_A1B1 hA1B1_sq
  have hU_pos : 1 ≤ U := by
    rcases Nat.eq_zero_or_pos U with rfl | h
    · rw [hA1_U] at hA1_pos; norm_num at hA1_pos
    · exact h
  have hW_pos : 1 ≤ W := by
    rcases Nat.eq_zero_or_pos W with rfl | h
    · rw [hB1_W] at hB1_pos; norm_num at hB1_pos
    · exact h
  have hcop_UW : Nat.Coprime U W :=
    (hcop_A1B1.coprime_dvd_left ⟨U, hA1_U.trans (sq U)⟩).coprime_dvd_right
      ⟨W, hB1_W.trans (sq W)⟩
  rw [hA1_U] at hA_eq
  rw [hB1_W] at hB_eq
  -- Parity dichotomy on (x, S):
  have hpar : (x + S) % 2 = 1 ∨ (x % 2 = 1 ∧ S % 2 = 1) := by
    by_cases h1 : (x + S) % 2 = 1
    · exact Or.inl h1
    · right
      by_cases hx2 : x % 2 = 1
      · exact ⟨hx2, by omega⟩
      · exfalso
        have : 2 ∣ Nat.gcd x S := Nat.dvd_gcd ⟨x / 2, by omega⟩ ⟨S / 2, by omega⟩
        rw [hcop.gcd_eq_one] at this; omega
  have h_odd_case : (x + S) % 2 = 1 → g % 2 = 1 := by
    intro hodd
    have hxS_odd : (x ^ 2 + S ^ 2) % 2 = 1 := by
      rcases Nat.even_or_odd x with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hS1 : S = 2 * (S / 2) + 1 := by omega
        rw [hS1]; ring_nf; omega
      · have hS0 : S = 2 * (S / 2) := by omega
        rw [hS0]; ring_nf; omega
    have hA_odd : A % 2 = 1 := by rcases hA_def with h1 | h2 <;> omega
    by_contra hgev
    set m := g / 2
    have hg2 : g = 2 * m := by omega
    have hA_ev : A = 2 * (m * U ^ 2) := by rw [hA_eq, hg2]; ring
    omega
  have h_even_case : x % 2 = 1 ∧ S % 2 = 1 → 8 ∣ g := by
    rintro ⟨hx_od, hS_od⟩
    have hx8 := j4_odd_sq_mod_eight hx_od
    have hS8 := j4_odd_sq_mod_eight hS_od
    have hk8 : k ^ 2 % 8 = 1 := j4_odd_sq_mod_eight (by rcases hk with rfl | rfl <;> decide)
    have h8A : 8 ∣ A := by rcases hA_def with h1 | h2 <;> omega
    have h8B : 8 ∣ B := by
      have : (k ^ 2 * S ^ 2) % 8 = 1 := by rw [Nat.mul_mod, hk8, hS8]
      rcases hB_def with h1 | h2 <;> omega
    rw [← hg_def]; exact Nat.dvd_gcd h8A h8B
  have hg_val : g = 1 ∨ g = k ^ 2 - 1 := by
    rcases hk with rfl | rfl
    · have hg_le : g ≤ 8 := Nat.le_of_dvd (by decide) hg_dvd_diff
      rcases hpar with hodd | hboth
      · have hg_od := h_odd_case hodd
        have hdiv8 : 8 % g = 0 := Nat.mod_eq_zero_of_dvd hg_dvd_diff
        have h1 : ∀ n : ℕ, 1 ≤ n → n ≤ 8 → 8 % n = 0 → n % 2 = 1 → n = 1 := by decide
        exact Or.inl (h1 g hg_pos hg_le hdiv8 hg_od)
      · have : 8 ≤ g := Nat.le_of_dvd hg_pos (h_even_case hboth)
        right; omega
    · have hg_le : g ≤ 24 := Nat.le_of_dvd (by decide) hg_dvd_diff
      have hdiv24 : 24 % g = 0 := Nat.mod_eq_zero_of_dvd hg_dvd_diff
      rcases hpar with hodd | hboth
      · have hg_od := h_odd_case hodd
        have hg_1_or_3 : g = 1 ∨ g = 3 := by
          have : ∀ n : ℕ, 1 ≤ n → n ≤ 24 → 24 % n = 0 → n % 2 = 1 → n = 1 ∨ n = 3 := by decide
          exact this g hg_pos hg_le hdiv24 hg_od
        rcases hg_1_or_3 with rfl | rfl
        · exact Or.inl rfl
        · exfalso
          exact j4_mod5_kill_two_three (U := U) (W := W) (d := 3) (Or.inr rfl) hcop
            (by rcases hA_def with h1 | h2; (left; omega); (right; omega))
            (by rcases hB_def with h1 | h2; (left; omega); (right; omega))
      · have h8g := h_even_case hboth
        have hg_8_or_24 : g = 8 ∨ g = 24 := by
          have : ∀ n : ℕ, 1 ≤ n → n ≤ 24 → 24 % n = 0 → n % 8 = 0 → n = 8 ∨ n = 24 := by decide
          exact this g hg_pos hg_le hdiv24 (Nat.mod_eq_zero_of_dvd h8g)
        rcases hg_8_or_24 with rfl | rfl
        · exfalso
          have hA8 : A = 2 * (2 * U) ^ 2 := by rw [hA_eq]; ring
          have hB8 : B = 2 * (2 * W) ^ 2 := by rw [hB_eq]; ring
          exact j4_mod5_kill_two_three (U := 2 * U) (W := 2 * W) (d := 2) (Or.inl rfl) hcop
            (by rcases hA_def with h1 | h2; (left; omega); (right; omega))
            (by rcases hB_def with h1 | h2; (left; omega); (right; omega))
        · exact Or.inr rfl
  exact ⟨g, U, W, hg_val, hU_pos, hW_pos, hcop_UW, hA_eq, hB_eq⟩

private lemma j4_biquad_case_plus_one {k S x U W : ℕ}
    (hk : k = 3 ∨ k = 5) (hk_prime : Nat.Prime k) (hk_ge3 : 3 ≤ k)
    (hS_pos : 1 ≤ S) (hcop : Nat.Coprime x S) (hU_pos : 1 ≤ U) (hW_pos : 1 ≤ W)
    (hcop_UW : Nat.Coprime U W)
    (h1 : U ^ 2 + S ^ 2 = x ^ 2) (h2 : W ^ 2 + k ^ 2 * S ^ 2 = x ^ 2) :
    ∃ x' S' V' : ℕ, 1 ≤ x' ∧ 1 ≤ S' ∧ 1 ≤ V' ∧ Nat.Coprime x' S' ∧ S' < S ∧
      ((x' : ℤ) ^ 2 - (S' : ℤ) ^ 2) * ((x' : ℤ) ^ 2 - (k : ℤ) ^ 2 * (S' : ℤ) ^ 2) =
        (V' : ℤ) ^ 2 := by
  have hx_odd : x % 2 = 1 := by
    by_contra hx_ev
    have hS_od : S % 2 = 1 := by
      by_contra hS_ev
      have : 2 ∣ Nat.gcd x S := Nat.dvd_gcd ⟨x / 2, by omega⟩ ⟨S / 2, by omega⟩
      rw [hcop.gcd_eq_one] at this; omega
    have hx2 : x = 2 * (x / 2) := by omega
    have hS2 : S = 2 * (S / 2) + 1 := by omega
    rcases Nat.even_or_odd U with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [hx2, hS2] at h1
      have : ((m + m) ^ 2 + (2 * (S / 2) + 1) ^ 2) % 4 = 1 := by ring_nf; omega
      have : ((2 * (x / 2)) ^ 2) % 4 = 0 := by ring_nf; omega
      omega
    · rw [hx2, hS2] at h1
      have : ((2 * m + 1) ^ 2 + (2 * (S / 2) + 1) ^ 2) % 4 = 2 := by ring_nf; omega
      have : ((2 * (x / 2)) ^ 2) % 4 = 0 := by ring_nf; omega
      omega
  have hS_ev : S % 2 = 0 := by
    by_contra hS_od
    have hx8 := j4_odd_sq_mod_eight hx_odd
    have hS8 := j4_odd_sq_mod_eight (by omega : S % 2 = 1)
    have hU_ev : U = 2 * (U / 2) := by
      by_contra hU_od
      have hU8 := j4_odd_sq_mod_eight (by omega : U % 2 = 1); omega
    have hk8 := j4_odd_sq_mod_eight (by rcases hk with rfl | rfl <;> decide : k % 2 = 1)
    have hW_ev : W = 2 * (W / 2) := by
      by_contra hW_od
      have hW8 := j4_odd_sq_mod_eight (by omega : W % 2 = 1)
      have : (k ^ 2 * S ^ 2) % 8 = 1 := by rw [Nat.mul_mod, hk8, hS8]
      omega
    have : 2 ∣ Nat.gcd U W := Nat.dvd_gcd ⟨U / 2, hU_ev⟩ ⟨W / 2, hW_ev⟩
    rw [hcop_UW.gcd_eq_one] at this; omega
  set K := S / 2
  have hS_2K : S = 2 * K := by omega
  have hK_pos : 1 ≤ K := by omega
  have hU_odd : U % 2 = 1 := by
    by_contra hU_ev
    have hU2 : U = 2 * (U / 2) := by omega
    rw [hU2, hS_2K] at h1
    have : ((2 * (U / 2)) ^ 2 + (2 * K) ^ 2) % 2 = 0 := by ring_nf; omega
    have hx8 := j4_odd_sq_mod_eight hx_odd; omega
  have hW_odd : W % 2 = 1 := by
    by_contra hW_ev
    have hW2 : W = 2 * (W / 2) := by omega
    rw [hW2, hS_2K] at h2
    have : ((2 * (W / 2)) ^ 2 + k ^ 2 * (2 * K) ^ 2) % 2 = 0 := by ring_nf; omega
    have hx8 := j4_odd_sq_mod_eight hx_odd; omega
  have hcop_xU : Nat.Coprime x U := by
    refine Nat.coprime_of_dvd' fun p hp hpx hpU => ?_
    have hpS2 : p ∣ S ^ 2 := by
      have : x ^ 2 - U ^ 2 = S ^ 2 := by omega
      rw [← this]
      exact Nat.dvd_sub (dvd_trans hpx ⟨x, sq x⟩) (dvd_trans hpU ⟨U, sq U⟩)
    exact hcop.gcd_eq_one ▸ Nat.dvd_gcd hpx (hp.dvd_of_dvd_pow hpS2)
  obtain ⟨a, b, ha, ha_lt_b, hcop_ab, hab_odd, hx_ab, _, hK_ab⟩ :=
    j4_odd_pyth_param hU_pos hK_pos hU_odd hcop_xU
      (by rw [hS_2K] at h1; linarith [show (2 * K) ^ 2 = 4 * K ^ 2 by ring])
  by_cases hkx : k ∣ x
  · rcases hkx with ⟨x0, hx0⟩
    have hkW : k ∣ W := by
      have hkW2 : k ∣ W ^ 2 := by
        refine ⟨k * x0 ^ 2 - k * S ^ 2, ?_⟩
        have hkx0_sq : (k * x0) ^ 2 = k * (k * x0 ^ 2) := by ring
        have hkS_sq : k ^ 2 * S ^ 2 = k * (k * S ^ 2) := by ring
        rw [hx0, hkx0_sq, hkS_sq] at h2
        rw [Nat.mul_sub]
        omega
      exact hk_prime.dvd_of_dvd_pow hkW2
    rcases hkW with ⟨W0, hW0⟩
    have hW0_pos : 1 ≤ W0 := by
      rcases Nat.eq_zero_or_pos W0 with rfl | h
      · simp [hW0] at hW_pos
      · exact h
    have hW0_odd : W0 % 2 = 1 := by
      by_contra hev
      have : W % 2 = 0 := by rw [hW0]; have h2W0 : W0 = 2 * (W0 / 2) := by omega
                             rw [h2W0]; ring_nf; omega
      omega
    have h2_div : W0 ^ 2 + 4 * K ^ 2 = x0 ^ 2 := by
      have : k ^ 2 * (W0 ^ 2 + 4 * K ^ 2) = k ^ 2 * x0 ^ 2 := by
        calc
          k ^ 2 * (W0 ^ 2 + 4 * K ^ 2) = (k * W0) ^ 2 + k ^ 2 * (2 * K) ^ 2 := by ring
          _ = x ^ 2 := by rw [← hW0, ← hS_2K]; exact h2
          _ = k ^ 2 * x0 ^ 2 := by rw [hx0]; ring
      exact mul_left_cancel₀ (pow_ne_zero 2 hk_prime.ne_zero) this
    have hcop_x0W0 : Nat.Coprime x0 W0 := by
      refine Nat.coprime_of_dvd' fun p hp hpx0 hpW0 => ?_
      have hp_4K2 : p ∣ (2 * K) ^ 2 := by
        have h4K : (2 * K) ^ 2 = 4 * K ^ 2 := by ring
        have : x0 ^ 2 - W0 ^ 2 = (2 * K) ^ 2 := by rw [h4K]; omega
        rw [← this]
        exact Nat.dvd_sub (dvd_trans hpx0 ⟨x0, sq x0⟩) (dvd_trans hpW0 ⟨W0, sq W0⟩)
      have hpS : p ∣ S := by rw [hS_2K]; exact hp.dvd_of_dvd_pow hp_4K2
      have hpx : p ∣ x := by rw [hx0]; exact dvd_mul_of_dvd_right hpx0 k
      exact hcop.gcd_eq_one ▸ Nat.dvd_gcd hpx hpS
    obtain ⟨c, d, hc, hc_lt_d, hcop_cd, hcd_odd, hx0_cd, _, hK_cd⟩ :=
      j4_odd_pyth_param hW0_pos hK_pos hW0_odd hcop_x0W0 h2_div
    exact False.elim (j4_not_sum_sq_eq_k_mul_of_mul_eq hk ha (by omega) hc (by omega)
      hcop_ab hcop_cd hab_odd hcd_odd
      (by rw [← hx_ab, hx0, hx0_cd]) (by rw [← hK_ab, ← hK_cd]))
  · have hcop_xW : Nat.Coprime x W := by
      refine Nat.coprime_of_dvd' fun p hp hpx hpW => ?_
      have hp_kS : p ∣ (k * S) ^ 2 := by
        have hkS : (k * S) ^ 2 = k ^ 2 * S ^ 2 := by ring
        have : x ^ 2 - W ^ 2 = (k * S) ^ 2 := by rw [hkS]; omega
        rw [← this]
        exact Nat.dvd_sub (dvd_trans hpx ⟨x, sq x⟩) (dvd_trans hpW ⟨W, sq W⟩)
      rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow hp_kS) with hpk | hpS
      · have hpk_eq : k = p := (hk_prime.dvd_iff_eq hp.ne_one).mp hpk
        subst hpk_eq; exact (hkx hpx).elim
      · exact hcop.gcd_eq_one ▸ Nat.dvd_gcd hpx hpS
    obtain ⟨c, d, hc, hc_lt_d, hcop_cd, _, hx_cd, _, hkK_cd⟩ :=
      j4_odd_pyth_param hW_pos (Nat.mul_pos hk_prime.pos hK_pos) hW_odd hcop_xW
        (by rw [hS_2K] at h2; linarith [show 4 * (k * K) ^ 2 = k ^ 2 * (2 * K) ^ 2 by ring])
    obtain ⟨x', S', V', hx', hS', hV', hcop', _, hle_b, heq'⟩ :=
      j4_descent_of_sum_sq_eq_and_mul_eq_k hk_prime hk_ge3 hc (by omega) ha (by omega)
        hcop_cd hcop_ab (by rw [← hx_cd, ← hx_ab]) (by rw [← hkK_cd, hK_ab])
    have hb_le_ab : b ≤ a * b := Nat.le_mul_of_pos_left b ha
    exact ⟨x', S', V', hx', hS', hV', hcop', by rw [hS_2K, hK_ab]; omega, heq'⟩

private lemma j4_biquad_case_plus_k {k S x U W : ℕ}
    (hk : k = 3 ∨ k = 5) (hk_prime : Nat.Prime k) (hk_ge3 : 3 ≤ k)
    (hS : 1 ≤ S) (hx : 1 ≤ x) (hW_pos : 1 ≤ W)
    (hcop : Nat.Coprime x S) (hcop_UW : Nat.Coprime U W)
    (h1 : W ^ 2 + S ^ 2 = U ^ 2) (h2 : W ^ 2 + x ^ 2 = (k * U) ^ 2) :
    ∃ x' S' V' : ℕ, 1 ≤ x' ∧ 1 ≤ S' ∧ 1 ≤ V' ∧ Nat.Coprime x' S' ∧ S' < S ∧
      ((x' : ℤ) ^ 2 - (S' : ℤ) ^ 2) * ((x' : ℤ) ^ 2 - (k : ℤ) ^ 2 * (S' : ℤ) ^ 2) =
        (V' : ℤ) ^ 2 := by
  have hx_eq_S : x ^ 2 = S ^ 2 + (k ^ 2 - 1) * U ^ 2 := by
    have hk2_ge1 : 1 ≤ k ^ 2 := by rcases hk with rfl | rfl <;> decide
    zify [hk2_ge1] at h1 h2 ⊢
    linear_combination h2 - h1
  have hke : k ^ 2 - 1 = 8 ∨ k ^ 2 - 1 = 24 := by rcases hk with rfl | rfl <;> decide
  have hS_odd : S % 2 = 1 := by
    by_contra hS_ev
    have hx_od : x % 2 = 1 := by
      by_contra hx_ev
      have : 2 ∣ Nat.gcd x S := Nat.dvd_gcd ⟨x / 2, by omega⟩ ⟨S / 2, by omega⟩
      rw [hcop.gcd_eq_one] at this; omega
    set m := S / 2
    have hS2 : S = 2 * m := by omega
    have hS4 : S ^ 2 = 4 * m ^ 2 := by rw [hS2]; ring
    have hx8 := j4_odd_sq_mod_eight hx_od
    rcases hke with hk8 | hk24
    · rw [hS4, hk8] at hx_eq_S; omega
    · rw [hS4, hk24] at hx_eq_S; omega
  have hx_odd : x % 2 = 1 := by
    by_contra hx_ev
    set m := x / 2
    have hx2 : x = 2 * m := by omega
    have hx4 : x ^ 2 = 4 * m ^ 2 := by rw [hx2]; ring
    have hS8 := j4_odd_sq_mod_eight hS_odd
    rcases hke with hk8 | hk24
    · rw [hx4, hk8] at hx_eq_S; omega
    · rw [hx4, hk24] at hx_eq_S; omega
  have hW_ev : W % 2 = 0 := by
    by_contra hW_od
    have hW2 : W = 2 * (W / 2) + 1 := by omega
    have hS2 : S = 2 * (S / 2) + 1 := by omega
    rw [hW2, hS2] at h1
    have hmod4 : ((2 * (W / 2) + 1) ^ 2 + (2 * (S / 2) + 1) ^ 2) % 4 = 2 := by ring_nf; omega
    rcases Nat.even_or_odd U with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have : ((m + m) ^ 2) % 4 = 0 := by ring_nf; omega
      omega
    · have : ((2 * m + 1) ^ 2) % 4 = 1 := by ring_nf; omega
      omega
  set K := W / 2
  have hW_2K : W = 2 * K := by omega
  have hK_pos : 1 ≤ K := by omega
  have hcop_US : Nat.Coprime U S := by
    refine Nat.coprime_of_dvd' fun p hp hpU hpS => ?_
    have hpW2 : p ∣ W ^ 2 := by
      have : U ^ 2 - S ^ 2 = W ^ 2 := by omega
      rw [← this]
      exact Nat.dvd_sub (dvd_trans hpU ⟨U, sq U⟩) (dvd_trans hpS ⟨S, sq S⟩)
    exact hcop_UW.gcd_eq_one ▸ Nat.dvd_gcd hpU (hp.dvd_of_dvd_pow hpW2)
  obtain ⟨a, b, ha, ha_lt_b, hcop_ab, hab_odd, hU_ab, hS_ab, hK_ab⟩ :=
    j4_odd_pyth_param hS hK_pos hS_odd hcop_US
      (by rw [hW_2K] at h1; linarith [show (2 * K) ^ 2 = 4 * K ^ 2 by ring])
  have hcop_Ux : Nat.Coprime U x := by
    refine Nat.coprime_of_dvd' fun p hp hpU hpx => ?_
    have hpW2 : p ∣ W ^ 2 := by
      have : (k * U) ^ 2 - x ^ 2 = W ^ 2 := by omega
      rw [← this]
      exact Nat.dvd_sub (dvd_trans hpU ⟨k ^ 2 * U, by ring⟩) (dvd_trans hpx ⟨x, sq x⟩)
    exact hcop_UW.gcd_eq_one ▸ Nat.dvd_gcd hpU (hp.dvd_of_dvd_pow hpW2)
  by_cases hkx : k ∣ x
  · rcases hkx with ⟨x0, hx0⟩
    have hkK : k ∣ K := by
      have hk_4K2 : k ∣ 4 * K ^ 2 := by
        refine ⟨k * U ^ 2 - k * x0 ^ 2, ?_⟩
        have h4K : (2 * K) ^ 2 = 4 * K ^ 2 := by ring
        have hkx0_sq : (k * x0) ^ 2 = k * (k * x0 ^ 2) := by ring
        have hkU_sq : (k * U) ^ 2 = k * (k * U ^ 2) := by ring
        rw [hW_2K, hx0, h4K, hkx0_sq, hkU_sq] at h2
        rw [Nat.mul_sub]
        omega
      have hcop_k4 : Nat.Coprime k 4 := by rcases hk with rfl | rfl <;> decide
      exact hk_prime.dvd_of_dvd_pow (hcop_k4.dvd_of_dvd_mul_left hk_4K2)
    rcases hkK with ⟨K0, hK0⟩
    have hK0_pos : 1 ≤ K0 := by
      rcases Nat.eq_zero_or_pos K0 with rfl | h
      · simp [hK0] at hK_pos
      · exact h
    have hx0_pos : 1 ≤ x0 := by
      rcases Nat.eq_zero_or_pos x0 with rfl | h
      · simp [hx0] at hx
      · exact h
    have hx0_odd : x0 % 2 = 1 := by
      by_contra hev
      have hx0_2 : x0 = 2 * (x0 / 2) := by omega
      have : x % 2 = 0 := by rw [hx0, hx0_2]; ring_nf; omega
      omega
    have h2_div : x0 ^ 2 + 4 * K0 ^ 2 = U ^ 2 := by
      have : k ^ 2 * (x0 ^ 2 + 4 * K0 ^ 2) = k ^ 2 * U ^ 2 := by
        calc
          k ^ 2 * (x0 ^ 2 + 4 * K0 ^ 2) = (k * x0) ^ 2 + (2 * (k * K0)) ^ 2 := by ring
          _ = x ^ 2 + W ^ 2 := by rw [← hx0, ← hK0, ← hW_2K]
          _ = k ^ 2 * U ^ 2 := by linarith [show (k * U) ^ 2 = k ^ 2 * U ^ 2 by ring]
      exact mul_left_cancel₀ (pow_ne_zero 2 hk_prime.ne_zero) this
    have hcop_Ux0 : Nat.Coprime U x0 :=
      Nat.Coprime.coprime_dvd_right ⟨k, hx0.trans (mul_comm k x0)⟩ hcop_Ux
    obtain ⟨c, d, hc, hc_lt_d, hcop_cd, _, hU_cd, _, hK0_cd⟩ :=
      j4_odd_pyth_param hx0_pos hK0_pos hx0_odd hcop_Ux0 h2_div
    obtain ⟨x', S', V', hx', hS', hV', hcop', hlt_ab, _, heq'⟩ :=
      j4_descent_of_sum_sq_eq_and_mul_eq_k hk_prime hk_ge3 ha (by omega) hc (by omega)
        hcop_ab hcop_cd (by rw [← hU_ab, ← hU_cd]) (by rw [← hK_ab, hK0, hK0_cd])
    have hS'_lt : S' < S := by
      have hba1 : 1 ≤ b - a := by omega
      have hfact : b ^ 2 - a ^ 2 = (b - a) * (a + b) := by
        zify [ha_lt_b.le, Nat.pow_le_pow_left ha_lt_b.le 2]; ring
      have hge : a + b ≤ (b - a) * (a + b) := Nat.le_mul_of_pos_left (a + b) hba1
      rw [hS_ab, hfact]; omega
    exact ⟨x', S', V', hx', hS', hV', hcop', hS'_lt, heq'⟩
  · have hcop_kUx : Nat.Coprime (k * U) x :=
      (hk_prime.coprime_iff_not_dvd.mpr hkx).mul_left hcop_Ux
    obtain ⟨c, d, hc, hc_lt_d, hcop_cd, hcd_odd, hkU_cd, _, hK_cd⟩ :=
      j4_odd_pyth_param hx hK_pos hx_odd hcop_kUx
        (by rw [hW_2K] at h2; linarith [show (2 * K) ^ 2 = 4 * K ^ 2 by ring])
    exact False.elim (j4_not_sum_sq_eq_k_mul_of_mul_eq hk hc (by omega) ha (by omega)
      hcop_cd hcop_ab hcd_odd hab_odd
      (by rw [← hkU_cd, hU_ab]) (by rw [← hK_cd, ← hK_ab]))

private lemma j4_biquad_case_minus_one {k S x U W : ℕ}
    (hk : k = 3 ∨ k = 5) (hk_prime : Nat.Prime k) (hk_ge3 : 3 ≤ k)
    (hx : 1 ≤ x) (hcop : Nat.Coprime x S) (hU_pos : 1 ≤ U) (hW_pos : 1 ≤ W)
    (hcop_UW : Nat.Coprime U W)
    (h1 : U ^ 2 + x ^ 2 = S ^ 2) (h2 : W ^ 2 + x ^ 2 = (k * S) ^ 2) :
    ∃ x' S' V' : ℕ, 1 ≤ x' ∧ 1 ≤ S' ∧ 1 ≤ V' ∧ Nat.Coprime x' S' ∧ S' < S ∧
      ((x' : ℤ) ^ 2 - (S' : ℤ) ^ 2) * ((x' : ℤ) ^ 2 - (k : ℤ) ^ 2 * (S' : ℤ) ^ 2) =
        (V' : ℤ) ^ 2 := by
  have hS_odd : S % 2 = 1 := by
    by_contra hS_ev
    have hx_od : x % 2 = 1 := by
      by_contra hx_ev
      have : 2 ∣ Nat.gcd x S := Nat.dvd_gcd ⟨x / 2, by omega⟩ ⟨S / 2, by omega⟩
      rw [hcop.gcd_eq_one] at this; omega
    have hS2 : S = 2 * (S / 2) := by omega
    have hx2 : x = 2 * (x / 2) + 1 := by omega
    rcases Nat.even_or_odd U with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [hS2, hx2] at h1
      have : ((m + m) ^ 2 + (2 * (x / 2) + 1) ^ 2) % 4 = 1 := by ring_nf; omega
      have : ((2 * (S / 2)) ^ 2) % 4 = 0 := by ring_nf; omega
      omega
    · rw [hS2, hx2] at h1
      have : ((2 * m + 1) ^ 2 + (2 * (x / 2) + 1) ^ 2) % 4 = 2 := by ring_nf; omega
      have : ((2 * (S / 2)) ^ 2) % 4 = 0 := by ring_nf; omega
      omega
  have hx_ev : x % 2 = 0 := by
    by_contra hx_od
    have hS8 := j4_odd_sq_mod_eight hS_odd
    have hx8 := j4_odd_sq_mod_eight (by omega : x % 2 = 1)
    have hU_ev : U = 2 * (U / 2) := by
      by_contra hU_od
      have hU8 := j4_odd_sq_mod_eight (by omega : U % 2 = 1); omega
    have hk8 := j4_odd_sq_mod_eight (by rcases hk with rfl | rfl <;> decide : k % 2 = 1)
    have hW_ev : W = 2 * (W / 2) := by
      by_contra hW_od
      have hW8 := j4_odd_sq_mod_eight (by omega : W % 2 = 1)
      have : ((k * S) ^ 2) % 8 = 1 := by
        rw [show (k * S) ^ 2 = k ^ 2 * S ^ 2 by ring, Nat.mul_mod, hk8, hS8]
      omega
    have : 2 ∣ Nat.gcd U W := Nat.dvd_gcd ⟨U / 2, hU_ev⟩ ⟨W / 2, hW_ev⟩
    rw [hcop_UW.gcd_eq_one] at this; omega
  set K := x / 2
  have hx_2K : x = 2 * K := by omega
  have hK_pos : 1 ≤ K := by omega
  have hU_odd : U % 2 = 1 := by
    by_contra hU_ev
    have hU2 : U = 2 * (U / 2) := by omega
    rw [hU2, hx_2K] at h1
    have : ((2 * (U / 2)) ^ 2 + (2 * K) ^ 2) % 2 = 0 := by ring_nf; omega
    have hS8 := j4_odd_sq_mod_eight hS_odd; omega
  have hW_odd : W % 2 = 1 := by
    by_contra hW_ev
    have hW2 : W = 2 * (W / 2) := by omega
    rw [hW2, hx_2K] at h2
    have : ((2 * (W / 2)) ^ 2 + (2 * K) ^ 2) % 2 = 0 := by ring_nf; omega
    have hk8 := j4_odd_sq_mod_eight (by rcases hk with rfl | rfl <;> decide : k % 2 = 1)
    have hS8 := j4_odd_sq_mod_eight hS_odd
    have : ((k * S) ^ 2) % 8 = 1 := by
      rw [show (k * S) ^ 2 = k ^ 2 * S ^ 2 by ring, Nat.mul_mod, hk8, hS8]
    omega
  have hcop_SU : Nat.Coprime S U := by
    refine Nat.coprime_of_dvd' fun p hp hpS hpU => ?_
    have hpx2 : p ∣ x ^ 2 := by
      have : S ^ 2 - U ^ 2 = x ^ 2 := by omega
      rw [← this]
      exact Nat.dvd_sub (dvd_trans hpS ⟨S, sq S⟩) (dvd_trans hpU ⟨U, sq U⟩)
    exact hcop.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hpx2) hpS
  obtain ⟨a, b, ha, ha_lt_b, hcop_ab, hab_odd, hS_ab, _, hK_ab⟩ :=
    j4_odd_pyth_param hU_pos hK_pos hU_odd hcop_SU
      (by rw [hx_2K] at h1; linarith [show (2 * K) ^ 2 = 4 * K ^ 2 by ring])
  by_cases hkW : k ∣ W
  · rcases hkW with ⟨W0, hW0⟩
    have hkK : k ∣ K := by
      have hk_4K2 : k ∣ 4 * K ^ 2 := by
        refine ⟨k * S ^ 2 - k * W0 ^ 2, ?_⟩
        have h4K : (2 * K) ^ 2 = 4 * K ^ 2 := by ring
        have hkW0_sq : (k * W0) ^ 2 = k * (k * W0 ^ 2) := by ring
        have hkS_sq : (k * S) ^ 2 = k * (k * S ^ 2) := by ring
        rw [hx_2K, hW0, h4K, hkW0_sq, hkS_sq] at h2
        rw [Nat.mul_sub]
        omega
      have hcop_k4 : Nat.Coprime k 4 := by rcases hk with rfl | rfl <;> decide
      exact hk_prime.dvd_of_dvd_pow (hcop_k4.dvd_of_dvd_mul_left hk_4K2)
    rcases hkK with ⟨K0, hK0⟩
    have hK0_pos : 1 ≤ K0 := by
      rcases Nat.eq_zero_or_pos K0 with rfl | h
      · simp [hK0] at hK_pos
      · exact h
    have hW0_pos : 1 ≤ W0 := by
      rcases Nat.eq_zero_or_pos W0 with rfl | h
      · simp [hW0] at hW_pos
      · exact h
    have hW0_odd : W0 % 2 = 1 := by
      by_contra hev
      have hW0_2 : W0 = 2 * (W0 / 2) := by omega
      have : W % 2 = 0 := by rw [hW0, hW0_2]; ring_nf; omega
      omega
    have h2_div : W0 ^ 2 + 4 * K0 ^ 2 = S ^ 2 := by
      have : k ^ 2 * (W0 ^ 2 + 4 * K0 ^ 2) = k ^ 2 * S ^ 2 := by
        calc
          k ^ 2 * (W0 ^ 2 + 4 * K0 ^ 2) = (k * W0) ^ 2 + (2 * (k * K0)) ^ 2 := by ring
          _ = W ^ 2 + x ^ 2 := by rw [← hW0, ← hK0, ← hx_2K]
          _ = k ^ 2 * S ^ 2 := by linarith [show (k * S) ^ 2 = k ^ 2 * S ^ 2 by ring]
      exact mul_left_cancel₀ (pow_ne_zero 2 hk_prime.ne_zero) this
    have hcop_SW0 : Nat.Coprime S W0 := by
      refine Nat.coprime_of_dvd' fun p hp hpS hpW0 => ?_
      have hp_4K0 : p ∣ (2 * K0) ^ 2 := by
        have h4K0 : (2 * K0) ^ 2 = 4 * K0 ^ 2 := by ring
        have : S ^ 2 - W0 ^ 2 = (2 * K0) ^ 2 := by rw [h4K0]; omega
        rw [← this]
        exact Nat.dvd_sub (dvd_trans hpS ⟨S, sq S⟩) (dvd_trans hpW0 ⟨W0, sq W0⟩)
      have hpx : p ∣ x := by
        rw [hx_2K, hK0, show 2 * (k * K0) = k * (2 * K0) by ring]
        exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow hp_4K0) k
      exact hcop.gcd_eq_one ▸ Nat.dvd_gcd hpx hpS
    obtain ⟨c, d, hc, hc_lt_d, hcop_cd, _, hS_cd, _, hK0_cd⟩ :=
      j4_odd_pyth_param hW0_pos hK0_pos hW0_odd hcop_SW0 h2_div
    obtain ⟨x', S', V', hx', hS', hV', hcop', hlt_ab, _, heq'⟩ :=
      j4_descent_of_sum_sq_eq_and_mul_eq_k hk_prime hk_ge3 ha (by omega) hc (by omega)
        hcop_ab hcop_cd (by rw [← hS_ab, ← hS_cd]) (by rw [← hK_ab, hK0, hK0_cd])
    have hS'_lt : S' < S := by
      have ha_le : a ≤ a ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left a ha
      have hb_le : b ≤ b ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left b (by omega)
      rw [hS_ab]; omega
    exact ⟨x', S', V', hx', hS', hV', hcop', hS'_lt, heq'⟩
  · have hcop_SW : Nat.Coprime S W := by
      refine Nat.coprime_of_dvd' fun p hp hpS hpW => ?_
      have hpx2 : p ∣ x ^ 2 := by
        have : (k * S) ^ 2 - W ^ 2 = x ^ 2 := by omega
        rw [← this]
        exact Nat.dvd_sub (dvd_trans hpS ⟨k ^ 2 * S, by ring⟩) (dvd_trans hpW ⟨W, sq W⟩)
      exact hcop.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hpx2) hpS
    have hcop_kSW : Nat.Coprime (k * S) W :=
      (hk_prime.coprime_iff_not_dvd.mpr hkW).mul_left hcop_SW
    obtain ⟨c, d, hc, hc_lt_d, hcop_cd, hcd_odd, hkS_cd, _, hK_cd⟩ :=
      j4_odd_pyth_param hW_pos hK_pos hW_odd hcop_kSW
        (by rw [hx_2K] at h2; linarith [show (2 * K) ^ 2 = 4 * K ^ 2 by ring])
    exact False.elim (j4_not_sum_sq_eq_k_mul_of_mul_eq hk hc (by omega) ha (by omega)
      hcop_cd hcop_ab hcd_odd hab_odd
      (by rw [← hkS_cd, hS_ab]) (by rw [← hK_cd, ← hK_ab]))

private lemma j4_biquad_case_minus_k {k S x U W : ℕ}
    (hk : k = 3 ∨ k = 5) (hk_prime : Nat.Prime k) (hk_ge3 : 3 ≤ k)
    (hS : 1 ≤ S) (hx : 1 ≤ x) (hU_pos : 1 ≤ U)
    (hcop : Nat.Coprime x S) (hcop_UW : Nat.Coprime U W)
    (h1 : S ^ 2 + U ^ 2 = W ^ 2) (h2 : x ^ 2 + (k * U) ^ 2 = W ^ 2) :
    ∃ x' S' V' : ℕ, 1 ≤ x' ∧ 1 ≤ S' ∧ 1 ≤ V' ∧ Nat.Coprime x' S' ∧ S' < S ∧
      ((x' : ℤ) ^ 2 - (S' : ℤ) ^ 2) * ((x' : ℤ) ^ 2 - (k : ℤ) ^ 2 * (S' : ℤ) ^ 2) =
        (V' : ℤ) ^ 2 := by
  have hS_eq_x : S ^ 2 = x ^ 2 + (k ^ 2 - 1) * U ^ 2 := by
    have hk2_ge1 : 1 ≤ k ^ 2 := by rcases hk with rfl | rfl <;> decide
    zify [hk2_ge1] at h1 h2 ⊢
    linear_combination h1 - h2
  have hke : k ^ 2 - 1 = 8 ∨ k ^ 2 - 1 = 24 := by rcases hk with rfl | rfl <;> decide
  have hS_odd : S % 2 = 1 := by
    by_contra hS_ev
    have hx_od : x % 2 = 1 := by
      by_contra hx_ev
      have : 2 ∣ Nat.gcd x S := Nat.dvd_gcd ⟨x / 2, by omega⟩ ⟨S / 2, by omega⟩
      rw [hcop.gcd_eq_one] at this; omega
    set m := S / 2
    have hS2 : S = 2 * m := by omega
    have hS4 : S ^ 2 = 4 * m ^ 2 := by rw [hS2]; ring
    have hx8 := j4_odd_sq_mod_eight hx_od
    rcases hke with hk8 | hk24
    · rw [hS4, hk8] at hS_eq_x; omega
    · rw [hS4, hk24] at hS_eq_x; omega
  have hx_odd : x % 2 = 1 := by
    by_contra hx_ev
    set m := x / 2
    have hx2 : x = 2 * m := by omega
    have hx4 : x ^ 2 = 4 * m ^ 2 := by rw [hx2]; ring
    have hS8 := j4_odd_sq_mod_eight hS_odd
    rcases hke with hk8 | hk24
    · rw [hx4, hk8] at hS_eq_x; omega
    · rw [hx4, hk24] at hS_eq_x; omega
  have hU_ev : U % 2 = 0 := by
    by_contra hU_od
    have hU2 : U = 2 * (U / 2) + 1 := by omega
    have hS2 : S = 2 * (S / 2) + 1 := by omega
    rw [hU2, hS2] at h1
    have hmod4 : ((2 * (S / 2) + 1) ^ 2 + (2 * (U / 2) + 1) ^ 2) % 4 = 2 := by ring_nf; omega
    rcases Nat.even_or_odd W with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have : ((m + m) ^ 2) % 4 = 0 := by ring_nf; omega
      omega
    · have : ((2 * m + 1) ^ 2) % 4 = 1 := by ring_nf; omega
      omega
  set K := U / 2
  have hU_2K : U = 2 * K := by omega
  have hK_pos : 1 ≤ K := by omega
  have hcop_WS : Nat.Coprime W S := by
    refine Nat.coprime_of_dvd' fun p hp hpW hpS => ?_
    have hpU2 : p ∣ U ^ 2 := by
      have : W ^ 2 - S ^ 2 = U ^ 2 := by omega
      rw [← this]
      exact Nat.dvd_sub (dvd_trans hpW ⟨W, sq W⟩) (dvd_trans hpS ⟨S, sq S⟩)
    exact hcop_UW.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hpU2) hpW
  obtain ⟨a, b, ha, ha_lt_b, hcop_ab, hab_odd, hW_ab, hS_ab, hK_ab⟩ :=
    j4_odd_pyth_param hS hK_pos hS_odd hcop_WS
      (by rw [hU_2K] at h1; linarith [show (2 * K) ^ 2 = 4 * K ^ 2 by ring])
  by_cases hkW : k ∣ W
  · rcases hkW with ⟨W0, hW0⟩
    have hkx : k ∣ x := by
      have hkx2 : k ∣ x ^ 2 := by
        refine ⟨k * W0 ^ 2 - k * U ^ 2, ?_⟩
        have hkW0_sq : (k * W0) ^ 2 = k * (k * W0 ^ 2) := by ring
        have hkU_sq : (k * U) ^ 2 = k * (k * U ^ 2) := by ring
        rw [hW0, hkW0_sq, hkU_sq] at h2
        rw [Nat.mul_sub]
        omega
      exact hk_prime.dvd_of_dvd_pow hkx2
    rcases hkx with ⟨x0, hx0⟩
    have hx0_pos : 1 ≤ x0 := by
      rcases Nat.eq_zero_or_pos x0 with rfl | h
      · simp [hx0] at hx
      · exact h
    have hx0_odd : x0 % 2 = 1 := by
      by_contra hev
      have hx0_2 : x0 = 2 * (x0 / 2) := by omega
      have : x % 2 = 0 := by rw [hx0, hx0_2]; ring_nf; omega
      omega
    have h2_div : x0 ^ 2 + 4 * K ^ 2 = W0 ^ 2 := by
      have : k ^ 2 * (x0 ^ 2 + 4 * K ^ 2) = k ^ 2 * W0 ^ 2 := by
        calc
          k ^ 2 * (x0 ^ 2 + 4 * K ^ 2) = (k * x0) ^ 2 + (k * (2 * K)) ^ 2 := by ring
          _ = x ^ 2 + (k * U) ^ 2 := by rw [← hx0, ← hU_2K]
          _ = (k * W0) ^ 2 := by rw [← hW0]; exact h2
          _ = k ^ 2 * W0 ^ 2 := by ring
      exact mul_left_cancel₀ (pow_ne_zero 2 hk_prime.ne_zero) this
    have hcop_W0x0 : Nat.Coprime W0 x0 := by
      refine Nat.coprime_of_dvd' fun p hp hpW0 hpx0 => ?_
      have hp_4K2 : p ∣ (2 * K) ^ 2 := by
        have h4K : (2 * K) ^ 2 = 4 * K ^ 2 := by ring
        have : W0 ^ 2 - x0 ^ 2 = (2 * K) ^ 2 := by rw [h4K]; omega
        rw [← this]
        exact Nat.dvd_sub (dvd_trans hpW0 ⟨W0, sq W0⟩) (dvd_trans hpx0 ⟨x0, sq x0⟩)
      have hpU : p ∣ U := by rw [hU_2K]; exact hp.dvd_of_dvd_pow hp_4K2
      have hpW : p ∣ W := by rw [hW0]; exact dvd_mul_of_dvd_right hpW0 k
      exact hcop_UW.gcd_eq_one ▸ Nat.dvd_gcd hpU hpW
    obtain ⟨c, d, hc, hc_lt_d, hcop_cd, hcd_odd, hW0_cd, _, hK_cd⟩ :=
      j4_odd_pyth_param hx0_pos hK_pos hx0_odd hcop_W0x0 h2_div
    exact False.elim (j4_not_sum_sq_eq_k_mul_of_mul_eq hk ha (by omega) hc (by omega)
      hcop_ab hcop_cd hab_odd hcd_odd
      (by rw [← hW_ab, hW0, hW0_cd]) (by rw [← hK_ab, ← hK_cd]))
  · have hcop_Wx : Nat.Coprime W x := by
      refine Nat.coprime_of_dvd' fun p hp hpW hpx => ?_
      have hp_kU : p ∣ (k * U) ^ 2 := by
        have : W ^ 2 - x ^ 2 = (k * U) ^ 2 := by omega
        rw [← this]
        exact Nat.dvd_sub (dvd_trans hpW ⟨W, sq W⟩) (dvd_trans hpx ⟨x, sq x⟩)
      rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow hp_kU) with hpk | hpU
      · have hpk_eq : k = p := (hk_prime.dvd_iff_eq hp.ne_one).mp hpk
        subst hpk_eq; exact (hkW hpW).elim
      · exact hcop_UW.gcd_eq_one ▸ Nat.dvd_gcd hpU hpW
    obtain ⟨c, d, hc, hc_lt_d, hcop_cd, _, hW_cd, _, hkK_cd⟩ :=
      j4_odd_pyth_param hx (Nat.mul_pos hk_prime.pos hK_pos) hx_odd hcop_Wx
        (by rw [hU_2K] at h2; linarith [show 4 * (k * K) ^ 2 = (k * (2 * K)) ^ 2 by ring])
    obtain ⟨x', S', V', hx', hS', hV', hcop', _, hle_b, heq'⟩ :=
      j4_descent_of_sum_sq_eq_and_mul_eq_k hk_prime hk_ge3 hc (by omega) ha (by omega)
        hcop_cd hcop_ab (by rw [← hW_cd, ← hW_ab]) (by rw [← hkK_cd, hK_ab])
    have hS'_lt : S' < S := by
      have hba1 : 1 ≤ b - a := by omega
      have hfact : b ^ 2 - a ^ 2 = (b - a) * (a + b) := by
        zify [ha_lt_b.le, Nat.pow_le_pow_left ha_lt_b.le 2]; ring
      have hge : a + b ≤ (b - a) * (a + b) := Nat.le_mul_of_pos_left (a + b) hba1
      rw [hS_ab, hfact]; omega
    exact ⟨x', S', V', hx', hS', hV', hcop', hS'_lt, heq'⟩

/-- **Unified Infinite-Descent Theorem for `k ∈ {3, 5}` (`E_1` and `E_3` Dual Biquadratics)**:
For `k ∈ {3, 5}`, there are NO positive natural numbers `x, S, V ≥ 1` with `Nat.Coprime x S`
such that `((x : ℤ)^2 - (S : ℤ)^2) * ((x : ℤ)^2 - k^2 * (S : ℤ)^2) = (V : ℤ)^2`. -/
theorem no_coprime_biquad_three_or_five {k : ℕ} (hk : k = 3 ∨ k = 5) :
    ∀ S x V : ℕ, 1 ≤ S → 1 ≤ x → 1 ≤ V → Nat.Coprime x S →
      ((x : ℤ) ^ 2 - (S : ℤ) ^ 2) * ((x : ℤ) ^ 2 - (k : ℤ) ^ 2 * (S : ℤ) ^ 2) ≠ (V : ℤ) ^ 2 := by
  have hk_prime : Nat.Prime k := by rcases hk with rfl | rfl <;> decide
  have hk_ge3 : 3 ≤ k := by rcases hk with rfl | rfl <;> omega
  intro S
  induction S using Nat.strong_induction_on with
  | ind S ih =>
    intro x V hS hx hV hcop heq
    have hV2_pos : (0 : ℤ) < (V : ℤ) ^ 2 := by
      have : (1 : ℤ) ≤ (V : ℤ) := by exact_mod_cast hV
      nlinarith
    have hsign : k * S < x ∨ x < S := by
      by_cases h1 : k * S < x
      · exact Or.inl h1
      · by_cases h2 : x < S
        · exact Or.inr h2
        · exfalso
          have hle1 : x ≤ k * S := Nat.le_of_not_lt h1
          have hle2 : S ≤ x := Nat.le_of_not_lt h2
          have hz1 : (S : ℤ) ^ 2 ≤ (x : ℤ) ^ 2 := by
            have : (S : ℤ) ≤ (x : ℤ) := by exact_mod_cast hle2
            nlinarith
          have hz2 : (x : ℤ) ^ 2 ≤ (k : ℤ) ^ 2 * (S : ℤ) ^ 2 := by
            have : (x : ℤ) ≤ (k : ℤ) * (S : ℤ) := by exact_mod_cast hle1
            have hxs : (0 : ℤ) ≤ (x : ℤ) := by positivity
            nlinarith
          have hprod_nonpos :
              ((x : ℤ) ^ 2 - (S : ℤ) ^ 2) * ((x : ℤ) ^ 2 - (k : ℤ) ^ 2 * (S : ℤ) ^ 2) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
          linarith
    rcases hsign with hgt | hlt
    · have hS_le_x : S ^ 2 ≤ x ^ 2 :=
        Nat.pow_le_pow_left (le_trans (Nat.le_mul_of_pos_left S hk_prime.pos) hgt.le) 2
      have hkS_le_x : k ^ 2 * S ^ 2 ≤ x ^ 2 := by
        have : (k * S) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hgt.le 2
        linarith [show (k * S) ^ 2 = k ^ 2 * S ^ 2 by ring]
      have hAB_V2 : (x ^ 2 - S ^ 2) * (x ^ 2 - k ^ 2 * S ^ 2) = V ^ 2 := by
        zify [hS_le_x, hkS_le_x]; exact heq
      have hA_pos : 1 ≤ x ^ 2 - S ^ 2 := by
        rcases Nat.eq_zero_or_pos (x ^ 2 - S ^ 2) with h0 | h
        · rw [h0, zero_mul] at hAB_V2; nlinarith
        · exact h
      have hB_pos : 1 ≤ x ^ 2 - k ^ 2 * S ^ 2 := by
        rcases Nat.eq_zero_or_pos (x ^ 2 - k ^ 2 * S ^ 2) with h0 | h
        · rw [h0, mul_zero] at hAB_V2; nlinarith
        · exact h
      have hk2_ge1 : 1 ≤ k ^ 2 := by rcases hk with rfl | rfl <;> decide
      have hdiff_plus : (x ^ 2 - S ^ 2) - (x ^ 2 - k ^ 2 * S ^ 2) = (k ^ 2 - 1) * S ^ 2 := by
        have hle_BA : x ^ 2 - k ^ 2 * S ^ 2 ≤ x ^ 2 - S ^ 2 :=
          Nat.sub_le_sub_left (Nat.le_mul_of_pos_left (S ^ 2) hk2_ge1) (x ^ 2)
        zify [hle_BA, hS_le_x, hkS_le_x, hk2_ge1]; ring
      obtain ⟨g, U, W, hg_cases, hU_pos, hW_pos, hcop_UW, hA_eq, hB_eq⟩ :=
        j4_factor_AB_biquad hk hcop hA_pos hB_pos hAB_V2
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl hdiff_plus)
      rcases hg_cases with hg1 | hgk
      · rw [hg1, one_mul] at hA_eq hB_eq
        obtain ⟨x', S', V', hx', hS', hV', hcop', hS'_lt, heq'⟩ :=
          j4_biquad_case_plus_one hk hk_prime hk_ge3 hS hcop hU_pos hW_pos hcop_UW
            (by omega) (by omega)
        exact ih S' hS'_lt x' V' hS' hx' hV' hcop' heq'
      · rw [hgk] at hA_eq hB_eq
        have hk2_sub_ne : k ^ 2 - 1 ≠ 0 := by rcases hk with rfl | rfl <;> decide
        have h1 : W ^ 2 + S ^ 2 = U ^ 2 :=
          mul_left_cancel₀ hk2_sub_ne (by
            zify [hS_le_x, hkS_le_x, hk2_ge1] at hA_eq hB_eq ⊢
            linear_combination hA_eq - hB_eq)
        have h2 : W ^ 2 + x ^ 2 = (k * U) ^ 2 :=
          mul_left_cancel₀ hk2_sub_ne (by
            zify [hS_le_x, hkS_le_x, hk2_ge1] at hA_eq hB_eq ⊢
            linear_combination (k : ℤ) ^ 2 * hA_eq - hB_eq)
        obtain ⟨x', S', V', hx', hS', hV', hcop', hS'_lt, heq'⟩ :=
          j4_biquad_case_plus_k hk hk_prime hk_ge3 hS hx hW_pos hcop hcop_UW h1 h2
        exact ih S' hS'_lt x' V' hS' hx' hV' hcop' heq'
    · have hx_le_S : x ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left hlt.le 2
      have hk2_ge1 : 1 ≤ k ^ 2 := by rcases hk with rfl | rfl <;> decide
      have hx_le_kS : x ^ 2 ≤ k ^ 2 * S ^ 2 :=
        le_trans hx_le_S (Nat.le_mul_of_pos_left (S ^ 2) hk2_ge1)
      have hAB_V2 : (S ^ 2 - x ^ 2) * (k ^ 2 * S ^ 2 - x ^ 2) = V ^ 2 := by
        zify [hx_le_S, hx_le_kS]; linear_combination heq
      have hA_pos : 1 ≤ S ^ 2 - x ^ 2 := by
        rcases Nat.eq_zero_or_pos (S ^ 2 - x ^ 2) with h0 | h
        · rw [h0, zero_mul] at hAB_V2; nlinarith
        · exact h
      have hB_pos : 1 ≤ k ^ 2 * S ^ 2 - x ^ 2 := by
        rcases Nat.eq_zero_or_pos (k ^ 2 * S ^ 2 - x ^ 2) with h0 | h
        · rw [h0, mul_zero] at hAB_V2; nlinarith
        · exact h
      have hdiff_minus : (k ^ 2 * S ^ 2 - x ^ 2) - (S ^ 2 - x ^ 2) = (k ^ 2 - 1) * S ^ 2 := by
        have hle_AB : S ^ 2 - x ^ 2 ≤ k ^ 2 * S ^ 2 - x ^ 2 :=
          Nat.sub_le_sub_right (Nat.le_mul_of_pos_left (S ^ 2) hk2_ge1) (x ^ 2)
        zify [hle_AB, hx_le_S, hx_le_kS, hk2_ge1]; ring
      obtain ⟨g, U, W, hg_cases, hU_pos, hW_pos, hcop_UW, hA_eq, hB_eq⟩ :=
        j4_factor_AB_biquad hk hcop hA_pos hB_pos hAB_V2
          (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr hdiff_minus)
      rcases hg_cases with hg1 | hgk
      · rw [hg1, one_mul] at hA_eq hB_eq
        obtain ⟨x', S', V', hx', hS', hV', hcop', hS'_lt, heq'⟩ :=
          j4_biquad_case_minus_one hk hk_prime hk_ge3 hx hcop hU_pos hW_pos hcop_UW
            (by omega) (by linarith [show (k * S) ^ 2 = k ^ 2 * S ^ 2 by ring,
              show k ^ 2 * S ^ 2 = W ^ 2 + x ^ 2 by omega])
        exact ih S' hS'_lt x' V' hS' hx' hV' hcop' heq'
      · rw [hgk] at hA_eq hB_eq
        have hk2_sub_ne : k ^ 2 - 1 ≠ 0 := by rcases hk with rfl | rfl <;> decide
        have h1 : S ^ 2 + U ^ 2 = W ^ 2 :=
          mul_left_cancel₀ hk2_sub_ne (by
            zify [hx_le_S, hx_le_kS, hk2_ge1] at hA_eq hB_eq ⊢
            linear_combination hB_eq - hA_eq)
        have h2 : x ^ 2 + (k * U) ^ 2 = W ^ 2 :=
          mul_left_cancel₀ hk2_sub_ne (by
            zify [hx_le_S, hx_le_kS, hk2_ge1] at hA_eq hB_eq ⊢
            linear_combination hB_eq - (k : ℤ) ^ 2 * hA_eq)
        obtain ⟨x', S', V', hx', hS', hV', hcop', hS'_lt, heq'⟩ :=
          j4_biquad_case_minus_k hk hk_prime hk_ge3 hS hx hU_pos hcop hcop_UW h1 h2
        exact ih S' hS'_lt x' V' hS' hx' hV' hcop' heq'

/-- **Unconditional Zero-Hypothesis Exclusion of `R_1 = {(1, 1), (1, 2), (1, 3)}`**:
Across **all** positive integers `c ≥ 1`, `c + 1`, `2 c + 1`, and `3 c + 1` cannot be
simultaneously squares. -/
theorem no_pos_R1_unconditional :
    ∀ c : ℤ, 1 ≤ c → ¬ (inSc c (1, 1) ∧ inSc c (1, 2) ∧ inSc c (1, 3)) := by
  intro c hc ⟨h1, h2, h3⟩
  unfold inSc at h1 h2 h3
  dsimp only at h1 h2 h3
  rw [isSquare_int_iff_nat_sq] at h1 h2 h3
  rcases h1 with ⟨u1, hu1_z⟩
  rcases h2 with ⟨u2, hu2_z⟩
  rcases h3 with ⟨u3, hu3_z⟩
  push_cast at hu1_z hu2_z hu3_z
  set C : ℕ := c.toNat
  have hC_cast : (C : ℤ) = c := Int.toNat_of_nonneg (by omega)
  have hC_pos : 1 ≤ C := by omega
  have hu1 : u1 ^ 2 = C + 1 := by
    have : (u1 : ℤ) ^ 2 = (C : ℤ) + 1 := by rw [hC_cast]; linarith
    exact_mod_cast this
  have hu2 : u2 ^ 2 = 2 * C + 1 := by
    have : (u2 : ℤ) ^ 2 = 2 * (C : ℤ) + 1 := by rw [hC_cast]; linarith
    exact_mod_cast this
  have hu3 : u3 ^ 2 = 3 * C + 1 := by
    have : (u3 : ℤ) ^ 2 = 3 * (C : ℤ) + 1 := by rw [hC_cast]; linarith
    exact_mod_cast this
  have hC_ev : C % 2 = 0 := by
    by_contra hC_od
    have hC2 : C = 2 * (C / 2) + 1 := by omega
    rcases Nat.even_or_odd u2 with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [hC2] at hu2
      have : ((m + m) ^ 2) % 4 = 0 := by ring_nf; omega
      omega
    · rw [hC2] at hu2
      have : ((2 * m + 1) ^ 2) % 4 = 1 := by ring_nf; omega
      omega
  have hu3_odd : u3 % 2 = 1 := by
    by_contra hev
    have hu3_2 : u3 = 2 * (u3 / 2) := by omega
    rw [hu3_2] at hu3
    have : ((2 * (u3 / 2)) ^ 2) % 2 = 0 := by ring_nf; omega
    omega
  have hcop_x_u3 : Nat.Coprime (3 * u1 * u2) u3 := by
    refine Nat.coprime_of_dvd' fun p hp hpx hpu3 => ?_
    have hpu3_2 : p ∣ 3 * C + 1 := hu3 ▸ dvd_trans hpu3 ⟨u3, sq u3⟩
    have hp_ne3 : p ≠ 3 := by rintro rfl; omega
    have hp_ne2 : p ≠ 2 := by rintro rfl; omega
    rcases hp.dvd_mul.mp hpx with hp_3u1 | hpu2
    · rcases hp.dvd_mul.mp hp_3u1 with hp3 | hpu1
      · exact (hp_ne3 (((by decide : Nat.Prime 3).dvd_iff_eq hp.ne_one).mp hp3).symm).elim
      · have hpu1_2 : p ∣ C + 1 := hu1 ▸ dvd_trans hpu1 ⟨u1, sq u1⟩
        have hp_2 : p ∣ 2 := by
          have : 3 * (C + 1) - (3 * C + 1) = 2 := by omega
          rw [← this]
          exact Nat.dvd_sub (dvd_mul_of_dvd_right hpu1_2 3) hpu3_2
        exact (hp_ne2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hp_2) hp.two_le)).elim
    · have hpu2_2 : p ∣ 2 * C + 1 := hu2 ▸ dvd_trans hpu2 ⟨u2, sq u2⟩
      have hp_1 : p ∣ 1 := by
        have : 3 * (2 * C + 1) - 2 * (3 * C + 1) = 1 := by omega
        rw [← this]
        exact Nat.dvd_sub (dvd_mul_of_dvd_right hpu2_2 3) (dvd_mul_of_dvd_right hpu3_2 2)
      exact hp_1
  have hu1_pos : 1 ≤ u1 := by nlinarith
  have hu2_pos : 1 ≤ u2 := by nlinarith
  have hu3_pos : 1 ≤ u3 := by nlinarith
  have hx_pos : 1 ≤ 3 * u1 * u2 := Nat.mul_pos (Nat.mul_pos (by decide) hu1_pos) hu2_pos
  have hV_pos : 1 ≤ 2 * (3 * C) * (3 * C + 2) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have hbiquad :
      (((3 * u1 * u2 : ℕ) : ℤ) ^ 2 - (u3 : ℤ) ^ 2) *
        (((3 * u1 * u2 : ℕ) : ℤ) ^ 2 - (3 : ℤ) ^ 2 * (u3 : ℤ) ^ 2) =
        ((2 * (3 * C) * (3 * C + 2) : ℕ) : ℤ) ^ 2 := by
    push_cast
    have h1z : (u1 : ℤ) ^ 2 = (C : ℤ) + 1 := by exact_mod_cast hu1
    have h2z : (u2 : ℤ) ^ 2 = 2 * (C : ℤ) + 1 := by exact_mod_cast hu2
    have h3z : (u3 : ℤ) ^ 2 = 3 * (C : ℤ) + 1 := by exact_mod_cast hu3
    calc
      ((3 * (u1 : ℤ) * (u2 : ℤ)) ^ 2 - (u3 : ℤ) ^ 2) *
          ((3 * (u1 : ℤ) * (u2 : ℤ)) ^ 2 - (3 : ℤ) ^ 2 * (u3 : ℤ) ^ 2)
          = (9 * (u1 : ℤ) ^ 2 * (u2 : ℤ) ^ 2 - (u3 : ℤ) ^ 2) *
              (9 * (u1 : ℤ) ^ 2 * (u2 : ℤ) ^ 2 - 9 * (u3 : ℤ) ^ 2) := by ring
      _ = (9 * ((C : ℤ) + 1) * (2 * (C : ℤ) + 1) - (3 * (C : ℤ) + 1)) *
            (9 * ((C : ℤ) + 1) * (2 * (C : ℤ) + 1) - 9 * (3 * (C : ℤ) + 1)) := by
          rw [h1z, h2z, h3z]
      _ = (2 * (3 * (C : ℤ)) * (3 * (C : ℤ) + 2)) ^ 2 := by ring
  exact no_coprime_biquad_three_or_five (Or.inl rfl) u3 (3 * u1 * u2) (2 * (3 * C) * (3 * C + 2))
    hu3_pos hx_pos hV_pos hcop_x_u3 hbiquad

/-- **Unconditional Zero-Hypothesis Exclusion of `R_3 = {(1, 2), (1, 3), (1, 5)}`**:
Across **all** positive integers `c ≥ 1`, `2 c + 1`, `3 c + 1`, and `5 c + 1` cannot be
simultaneously squares. -/
theorem no_pos_R3_unconditional :
    ∀ c : ℤ, 1 ≤ c → ¬ (inSc c (1, 2) ∧ inSc c (1, 3) ∧ inSc c (1, 5)) := by
  intro c hc ⟨h2, h3, h5⟩
  unfold inSc at h2 h3 h5
  dsimp only at h2 h3 h5
  rw [isSquare_int_iff_nat_sq] at h2 h3 h5
  rcases h2 with ⟨u2, hu2_z⟩
  rcases h3 with ⟨u3, hu3_z⟩
  rcases h5 with ⟨u5, hu5_z⟩
  push_cast at hu2_z hu3_z hu5_z
  set C : ℕ := c.toNat
  have hC_cast : (C : ℤ) = c := Int.toNat_of_nonneg (by omega)
  have hC_pos : 1 ≤ C := by omega
  have hu2 : u2 ^ 2 = 2 * C + 1 := by
    have : (u2 : ℤ) ^ 2 = 2 * (C : ℤ) + 1 := by rw [hC_cast]; linarith
    exact_mod_cast this
  have hu3 : u3 ^ 2 = 3 * C + 1 := by
    have : (u3 : ℤ) ^ 2 = 3 * (C : ℤ) + 1 := by rw [hC_cast]; linarith
    exact_mod_cast this
  have hu5 : u5 ^ 2 = 5 * C + 1 := by
    have : (u5 : ℤ) ^ 2 = 5 * (C : ℤ) + 1 := by rw [hC_cast]; linarith
    exact_mod_cast this
  have hC_ev : C % 2 = 0 := by
    by_contra hC_od
    have hC2 : C = 2 * (C / 2) + 1 := by omega
    rcases Nat.even_or_odd u2 with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [hC2] at hu2
      have : ((m + m) ^ 2) % 4 = 0 := by ring_nf; omega
      omega
    · rw [hC2] at hu2
      have : ((2 * m + 1) ^ 2) % 4 = 1 := by ring_nf; omega
      omega
  have hu5_odd : u5 % 2 = 1 := by
    by_contra hev
    have hu5_2 : u5 = 2 * (u5 / 2) := by omega
    rw [hu5_2] at hu5
    have : ((2 * (u5 / 2)) ^ 2) % 2 = 0 := by ring_nf; omega
    omega
  have hnot3_u5 : ¬ (3 ∣ u5) := by
    rintro ⟨q5, hq5⟩
    have h5_9 : 9 * q5 ^ 2 = 5 * C + 1 := by rw [← hu5, hq5]; ring
    have h3_u2_2 : 3 ∣ u2 ^ 2 := ⟨(2 * C + 1) / 3, by omega⟩
    obtain ⟨q2, hq2⟩ := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3_u2_2
    have h2_9 : 9 * q2 ^ 2 = 2 * C + 1 := by rw [← hu2, hq2]; ring
    omega
  have hcop_x_u5 : Nat.Coprime (5 * u2 * u3) u5 := by
    refine Nat.coprime_of_dvd' fun p hp hpx hpu5 => ?_
    have hpu5_2 : p ∣ 5 * C + 1 := hu5 ▸ dvd_trans hpu5 ⟨u5, sq u5⟩
    have hp_ne5 : p ≠ 5 := by rintro rfl; omega
    have hp_ne3 : p ≠ 3 := by rintro rfl; exact hnot3_u5 hpu5
    have hp_ne2 : p ≠ 2 := by rintro rfl; omega
    rcases hp.dvd_mul.mp hpx with hp_5u2 | hpu3
    · rcases hp.dvd_mul.mp hp_5u2 with hp5 | hpu2
      · exact (hp_ne5 (((by decide : Nat.Prime 5).dvd_iff_eq hp.ne_one).mp hp5).symm).elim
      · have hpu2_2 : p ∣ 2 * C + 1 := hu2 ▸ dvd_trans hpu2 ⟨u2, sq u2⟩
        have hp_3 : p ∣ 3 := by
          have : 5 * (2 * C + 1) - 2 * (5 * C + 1) = 3 := by omega
          rw [← this]
          exact Nat.dvd_sub (dvd_mul_of_dvd_right hpu2_2 5) (dvd_mul_of_dvd_right hpu5_2 2)
        exact (hp_ne3 (((by decide : Nat.Prime 3).dvd_iff_eq hp.ne_one).mp hp_3).symm).elim
    · have hpu3_2 : p ∣ 3 * C + 1 := hu3 ▸ dvd_trans hpu3 ⟨u3, sq u3⟩
      have hp_2 : p ∣ 2 := by
        have : 5 * (3 * C + 1) - 3 * (5 * C + 1) = 2 := by omega
        rw [← this]
        exact Nat.dvd_sub (dvd_mul_of_dvd_right hpu3_2 5) (dvd_mul_of_dvd_right hpu5_2 3)
      exact (hp_ne2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hp_2) hp.two_le)).elim
  have hu2_pos : 1 ≤ u2 := by nlinarith
  have hu3_pos : 1 ≤ u3 := by nlinarith
  have hu5_pos : 1 ≤ u5 := by nlinarith
  have hx_pos : 1 ≤ 5 * u2 * u3 := Nat.mul_pos (Nat.mul_pos (by decide) hu2_pos) hu3_pos
  have hV_pos : 1 ≤ 6 * (5 * C) * (5 * C + 2) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
  have hbiquad :
      (((5 * u2 * u3 : ℕ) : ℤ) ^ 2 - (u5 : ℤ) ^ 2) *
        (((5 * u2 * u3 : ℕ) : ℤ) ^ 2 - (5 : ℤ) ^ 2 * (u5 : ℤ) ^ 2) =
        ((6 * (5 * C) * (5 * C + 2) : ℕ) : ℤ) ^ 2 := by
    push_cast
    have h2z : (u2 : ℤ) ^ 2 = 2 * (C : ℤ) + 1 := by exact_mod_cast hu2
    have h3z : (u3 : ℤ) ^ 2 = 3 * (C : ℤ) + 1 := by exact_mod_cast hu3
    have h5z : (u5 : ℤ) ^ 2 = 5 * (C : ℤ) + 1 := by exact_mod_cast hu5
    calc
      ((5 * (u2 : ℤ) * (u3 : ℤ)) ^ 2 - (u5 : ℤ) ^ 2) *
          ((5 * (u2 : ℤ) * (u3 : ℤ)) ^ 2 - (5 : ℤ) ^ 2 * (u5 : ℤ) ^ 2)
          = (25 * (u2 : ℤ) ^ 2 * (u3 : ℤ) ^ 2 - (u5 : ℤ) ^ 2) *
              (25 * (u2 : ℤ) ^ 2 * (u3 : ℤ) ^ 2 - 25 * (u5 : ℤ) ^ 2) := by ring
      _ = (25 * (2 * (C : ℤ) + 1) * (3 * (C : ℤ) + 1) - (5 * (C : ℤ) + 1)) *
            (25 * (2 * (C : ℤ) + 1) * (3 * (C : ℤ) + 1) - 25 * (5 * (C : ℤ) + 1)) := by
          rw [h2z, h3z, h5z]
      _ = (6 * (5 * (C : ℤ)) * (5 * (C : ℤ) + 2)) ^ 2 := by ring
  exact no_coprime_biquad_three_or_five (Or.inr rfl) u5 (5 * u2 * u3) (6 * (5 * C) * (5 * C + 2))
    hu5_pos hx_pos hV_pos hcop_x_u5 hbiquad

/-! ## Part 3: Direct Infinite Descent in `ℕ` for `R_2 = {(0, 6), (1, 2), (1, 3)}` -/

/-- Branch 1 of `R_2` (`a = 2pq, b = rs, c = 3pr, d = qs`): produces the descended solution
`s^2 + 12 p^2 = r^2` and `s^2 + 18 p^2 = q^2`. -/
private lemma j4_R2_branch1 {p q r s : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (_hr : 1 ≤ r) (hs : 1 ≤ s)
    (hcop_ps : Nat.Coprime p s) (hcop_qr : Nat.Coprime q r)
    (hs_odd : s % 2 = 1) (hnot3_s : ¬ (3 ∣ s))
    (hsep : (s : ℤ) ^ 2 * ((q : ℤ) ^ 2 - (r : ℤ) ^ 2) =
        6 * (p : ℤ) ^ 2 * (3 * (r : ℤ) ^ 2 - 2 * (q : ℤ) ^ 2)) :
    s ^ 2 + 12 * p ^ 2 = r ^ 2 ∧ s ^ 2 + 18 * p ^ 2 = q ^ 2 := by
  have hp3 : Nat.Prime 3 := by decide
  have hs2_pos : (0 : ℤ) < (s : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ s := by exact_mod_cast hs
    exact sq_pos_of_pos (by linarith)
  have h6p2_pos : (0 : ℤ) < 6 * (p : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ p := by exact_mod_cast hp
    have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  have hq_gt_r : r ^ 2 < q ^ 2 := by
    by_contra hnot
    have hle : q ^ 2 ≤ r ^ 2 := Nat.le_of_not_lt hnot
    have hrq_z : (q : ℤ) ^ 2 ≤ (r : ℤ) ^ 2 := by exact_mod_cast hle
    have hq2_pos : (1 : ℤ) ≤ (q : ℤ) ^ 2 := by
      have : (1 : ℤ) ≤ q := by exact_mod_cast hq
      nlinarith
    have hlhs_le : (s : ℤ) ^ 2 * ((q : ℤ) ^ 2 - (r : ℤ) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs2_pos.le (by linarith)
    have hrhs_pos : 0 < 6 * (p : ℤ) ^ 2 * (3 * (r : ℤ) ^ 2 - 2 * (q : ℤ) ^ 2) :=
      mul_pos h6p2_pos (by linarith)
    linarith
  have h3r_gt_2q : 2 * q ^ 2 < 3 * r ^ 2 := by
    have hqr_z : (r : ℤ) ^ 2 < (q : ℤ) ^ 2 := by exact_mod_cast hq_gt_r
    have hlhs_pos : 0 < (s : ℤ) ^ 2 * ((q : ℤ) ^ 2 - (r : ℤ) ^ 2) :=
      mul_pos hs2_pos (by linarith)
    rw [hsep] at hlhs_pos
    have : (0 : ℤ) < 3 * (r : ℤ) ^ 2 - 2 * (q : ℤ) ^ 2 :=
      pos_of_mul_pos_right hlhs_pos h6p2_pos.le
    exact_mod_cast (show 2 * (q : ℤ) ^ 2 < 3 * (r : ℤ) ^ 2 by linarith)
  have hsep_nat : s ^ 2 * (q ^ 2 - r ^ 2) = 6 * p ^ 2 * (3 * r ^ 2 - 2 * q ^ 2) := by
    zify [hq_gt_r.le, h3r_gt_2q.le]; exact hsep
  have hcop_6_s : Nat.Coprime 6 s :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).mul_left
      (hp3.coprime_iff_not_dvd.mpr hnot3_s)
  have h6_qr : 6 ∣ q ^ 2 - r ^ 2 :=
    (hcop_6_s.pow_right 2).dvd_of_dvd_mul_left
      ⟨p ^ 2 * (3 * r ^ 2 - 2 * q ^ 2), by linarith⟩
  rcases h6_qr with ⟨u0, hu0⟩
  have hsep0 : s ^ 2 * u0 = p ^ 2 * (3 * r ^ 2 - 2 * q ^ 2) := by
    rw [hu0] at hsep_nat; linarith
  have hcop_u0_3r2q : Nat.Coprime u0 (3 * r ^ 2 - 2 * q ^ 2) := by
    refine Nat.coprime_of_dvd' fun l hl hlu hl3 => ?_
    have hl_qr : l ∣ q ^ 2 - r ^ 2 := hu0 ▸ dvd_mul_of_dvd_right hlu 6
    have hl_q2 : l ∣ q ^ 2 := by
      have : 3 * (q ^ 2 - r ^ 2) + (3 * r ^ 2 - 2 * q ^ 2) = q ^ 2 := by omega
      rw [← this]; exact dvd_add (dvd_mul_of_dvd_right hl_qr 3) hl3
    have hl_r2 : l ∣ r ^ 2 := by
      have : 2 * (q ^ 2 - r ^ 2) + (3 * r ^ 2 - 2 * q ^ 2) = r ^ 2 := by omega
      rw [← this]; exact dvd_add (dvd_mul_of_dvd_right hl_qr 2) hl3
    exact hcop_qr.gcd_eq_one ▸ Nat.dvd_gcd (hl.dvd_of_dvd_pow hl_q2) (hl.dvd_of_dvd_pow hl_r2)
  have hp2_dvd_u0 : p ^ 2 ∣ u0 :=
    ((hcop_ps.pow_left 2).pow_right 2).dvd_of_dvd_mul_left ⟨3 * r ^ 2 - 2 * q ^ 2, by linarith⟩
  have hu0_dvd_p2 : u0 ∣ p ^ 2 :=
    hcop_u0_3r2q.dvd_of_dvd_mul_left ⟨s ^ 2, by linarith⟩
  have hu0_eq_p2 : u0 = p ^ 2 := Nat.dvd_antisymm hu0_dvd_p2 hp2_dvd_u0
  have h3r2q_eq_s2 : 3 * r ^ 2 - 2 * q ^ 2 = s ^ 2 := by
    have : p ^ 2 * (3 * r ^ 2 - 2 * q ^ 2) = p ^ 2 * s ^ 2 := by
      rw [← hsep0, hu0_eq_p2]; ring
    exact mul_left_cancel₀ (by have : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp; omega) this
  exact ⟨by rw [← h3r2q_eq_s2, ← hu0_eq_p2]; omega,
    by rw [← h3r2q_eq_s2, ← hu0_eq_p2]; omega⟩

/-- Branch 2 of `R_2` (`a = 2pq, b = rs, c = pr, d = 3qs`): impossible mod 8. -/
private lemma j4_R2_branch2 {p q r s : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (_hr : 1 ≤ r) (hs : 1 ≤ s)
    (hcop_ps : Nat.Coprime p s) (hcop_qr : Nat.Coprime q r)
    (hq_odd : q % 2 = 1) (hr_odd : r % 2 = 1) (hs_odd : s % 2 = 1)
    (hnot3_r : ¬ (3 ∣ r))
    (hsep : (s : ℤ) ^ 2 * (9 * (q : ℤ) ^ 2 - (r : ℤ) ^ 2) =
        2 * (p : ℤ) ^ 2 * ((r : ℤ) ^ 2 - 6 * (q : ℤ) ^ 2)) : False := by
  have hp3 : Nat.Prime 3 := by decide
  have hs2_pos : (0 : ℤ) < (s : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ s := by exact_mod_cast hs
    exact sq_pos_of_pos (by linarith)
  have h2p2_pos : (0 : ℤ) < 2 * (p : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ p := by exact_mod_cast hp
    have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  have h9q_gt_r : r ^ 2 < 9 * q ^ 2 := by
    by_contra hnot
    have hrq_z : 9 * (q : ℤ) ^ 2 ≤ (r : ℤ) ^ 2 := by exact_mod_cast Nat.le_of_not_lt hnot
    have hq2_pos : (1 : ℤ) ≤ (q : ℤ) ^ 2 := by
      have : (1 : ℤ) ≤ q := by exact_mod_cast hq
      nlinarith
    have hlhs_le : (s : ℤ) ^ 2 * (9 * (q : ℤ) ^ 2 - (r : ℤ) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs2_pos.le (by linarith)
    have hrhs_pos : 0 < 2 * (p : ℤ) ^ 2 * ((r : ℤ) ^ 2 - 6 * (q : ℤ) ^ 2) :=
      mul_pos h2p2_pos (by linarith)
    linarith
  have hr_gt_6q : 6 * q ^ 2 < r ^ 2 := by
    have hqr_z : (r : ℤ) ^ 2 < 9 * (q : ℤ) ^ 2 := by exact_mod_cast h9q_gt_r
    have hlhs_pos : 0 < (s : ℤ) ^ 2 * (9 * (q : ℤ) ^ 2 - (r : ℤ) ^ 2) :=
      mul_pos hs2_pos (by linarith)
    rw [hsep] at hlhs_pos
    have : (0 : ℤ) < (r : ℤ) ^ 2 - 6 * (q : ℤ) ^ 2 :=
      pos_of_mul_pos_right hlhs_pos h2p2_pos.le
    exact_mod_cast (show 6 * (q : ℤ) ^ 2 < (r : ℤ) ^ 2 by linarith)
  have hsep_nat : s ^ 2 * (9 * q ^ 2 - r ^ 2) = 2 * p ^ 2 * (r ^ 2 - 6 * q ^ 2) := by
    zify [h9q_gt_r.le, hr_gt_6q.le]; exact hsep
  have hcop_factors : Nat.Coprime (9 * q ^ 2 - r ^ 2) (r ^ 2 - 6 * q ^ 2) := by
    refine Nat.coprime_of_dvd' fun l hl hl1 hl2 => ?_
    have hl_3q2 : l ∣ 3 * q ^ 2 := by
      have : (9 * q ^ 2 - r ^ 2) + (r ^ 2 - 6 * q ^ 2) = 3 * q ^ 2 := by omega
      rw [← this]; exact dvd_add hl1 hl2
    have hl_r2 : l ∣ r ^ 2 := by
      have : 2 * (9 * q ^ 2 - r ^ 2) + 3 * (r ^ 2 - 6 * q ^ 2) = r ^ 2 := by omega
      rw [← this]; exact dvd_add (dvd_mul_of_dvd_right hl1 2) (dvd_mul_of_dvd_right hl2 3)
    have hl_ne3 : l ≠ 3 := by
      rintro rfl
      exact hnot3_r (hp3.dvd_of_dvd_pow hl_r2)
    have hl_cop3 : Nat.Coprime l 3 :=
      hl.coprime_iff_not_dvd.mpr fun h => hl_ne3 ((hp3.dvd_iff_eq hl.ne_one).mp h).symm
    have hlq : l ∣ q := hl.dvd_of_dvd_pow (hl_cop3.dvd_of_dvd_mul_left hl_3q2)
    have hlr : l ∣ r := hl.dvd_of_dvd_pow hl_r2
    exact hcop_qr.gcd_eq_one ▸ Nat.dvd_gcd hlq hlr
  have hcop_2p2_s2 : Nat.Coprime (2 * p ^ 2) (s ^ 2) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_right 2).mul_left
      ((hcop_ps.pow_left 2).pow_right 2)
  have hs2_dvd : s ^ 2 ∣ r ^ 2 - 6 * q ^ 2 :=
    hcop_2p2_s2.symm.dvd_of_dvd_mul_left ⟨9 * q ^ 2 - r ^ 2, by linarith⟩
  have hdvd_s2 : r ^ 2 - 6 * q ^ 2 ∣ s ^ 2 :=
    hcop_factors.symm.dvd_of_dvd_mul_left ⟨2 * p ^ 2, by linarith⟩
  have h_eq_s2 : r ^ 2 - 6 * q ^ 2 = s ^ 2 := Nat.dvd_antisymm hdvd_s2 hs2_dvd
  have hr8 := j4_odd_sq_mod_eight hr_odd
  have hs8 := j4_odd_sq_mod_eight hs_odd
  have hq8 := j4_odd_sq_mod_eight hq_odd
  omega

/-- Branch 3 of `R_2` (`a = pq, b = 2rs, c = 3pr, d = qs`): impossible mod 4. -/
private lemma j4_R2_branch3 {p q r s : ℕ}
    (hp : 1 ≤ p) (_hq : 1 ≤ q) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hcop_ps : Nat.Coprime p s) (hcop_qr : Nat.Coprime q r)
    (hp_odd : p % 2 = 1) (hq_odd : q % 2 = 1) (hnot3_s : ¬ (3 ∣ s))
    (hsep : (s : ℤ) ^ 2 * ((q : ℤ) ^ 2 - 4 * (r : ℤ) ^ 2) =
        3 * (p : ℤ) ^ 2 * (6 * (r : ℤ) ^ 2 - (q : ℤ) ^ 2)) : False := by
  have hp3 : Nat.Prime 3 := by decide
  have hs2_pos : (0 : ℤ) < (s : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ s := by exact_mod_cast hs
    exact sq_pos_of_pos (by linarith)
  have h3p2_pos : (0 : ℤ) < 3 * (p : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ p := by exact_mod_cast hp
    have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  have hq_gt_4r : 4 * r ^ 2 < q ^ 2 := by
    by_contra hnot
    have hrq_z : (q : ℤ) ^ 2 ≤ 4 * (r : ℤ) ^ 2 := by exact_mod_cast Nat.le_of_not_lt hnot
    have hr2_pos : (1 : ℤ) ≤ (r : ℤ) ^ 2 := by
      have : (1 : ℤ) ≤ r := by exact_mod_cast hr
      nlinarith
    have hlhs_le : (s : ℤ) ^ 2 * ((q : ℤ) ^ 2 - 4 * (r : ℤ) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs2_pos.le (by linarith)
    have hrhs_pos : 0 < 3 * (p : ℤ) ^ 2 * (6 * (r : ℤ) ^ 2 - (q : ℤ) ^ 2) :=
      mul_pos h3p2_pos (by linarith)
    linarith
  have h6r_gt_q : q ^ 2 < 6 * r ^ 2 := by
    have hqr_z : 4 * (r : ℤ) ^ 2 < (q : ℤ) ^ 2 := by exact_mod_cast hq_gt_4r
    have hlhs_pos : 0 < (s : ℤ) ^ 2 * ((q : ℤ) ^ 2 - 4 * (r : ℤ) ^ 2) :=
      mul_pos hs2_pos (by linarith)
    rw [hsep] at hlhs_pos
    have : (0 : ℤ) < 6 * (r : ℤ) ^ 2 - (q : ℤ) ^ 2 :=
      pos_of_mul_pos_right hlhs_pos h3p2_pos.le
    exact_mod_cast (show (q : ℤ) ^ 2 < 6 * (r : ℤ) ^ 2 by linarith)
  have hsep_nat : s ^ 2 * (q ^ 2 - 4 * r ^ 2) = 3 * p ^ 2 * (6 * r ^ 2 - q ^ 2) := by
    zify [hq_gt_4r.le, h6r_gt_q.le]; exact hsep
  have hcop_factors : Nat.Coprime (q ^ 2 - 4 * r ^ 2) (6 * r ^ 2 - q ^ 2) := by
    refine Nat.coprime_of_dvd' fun l hl hl1 hl2 => ?_
    have hl_2r2 : l ∣ 2 * r ^ 2 := by
      have : (q ^ 2 - 4 * r ^ 2) + (6 * r ^ 2 - q ^ 2) = 2 * r ^ 2 := by omega
      rw [← this]; exact dvd_add hl1 hl2
    have hl_ne2 : l ≠ 2 := by
      rintro rfl
      have hq8 := j4_odd_sq_mod_eight hq_odd
      omega
    have hl_cop2 : Nat.Coprime l 2 :=
      hl.coprime_iff_not_dvd.mpr fun h =>
        hl_ne2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) hl.two_le)
    have hlr : l ∣ r := hl.dvd_of_dvd_pow (hl_cop2.dvd_of_dvd_mul_left hl_2r2)
    have hl_q2 : l ∣ q ^ 2 := by
      have : (q ^ 2 - 4 * r ^ 2) + 4 * r ^ 2 = q ^ 2 := by omega
      rw [← this]; exact dvd_add hl1 (dvd_trans hlr ⟨4 * r, by ring⟩)
    exact hcop_qr.gcd_eq_one ▸ Nat.dvd_gcd (hl.dvd_of_dvd_pow hl_q2) hlr
  have hcop_3p2_s2 : Nat.Coprime (3 * p ^ 2) (s ^ 2) :=
    ((hp3.coprime_iff_not_dvd.mpr hnot3_s).pow_right 2).mul_left
      ((hcop_ps.pow_left 2).pow_right 2)
  have h3p2_dvd : 3 * p ^ 2 ∣ q ^ 2 - 4 * r ^ 2 :=
    hcop_3p2_s2.dvd_of_dvd_mul_left ⟨6 * r ^ 2 - q ^ 2, by linarith⟩
  have hdvd_3p2 : q ^ 2 - 4 * r ^ 2 ∣ 3 * p ^ 2 :=
    hcop_factors.dvd_of_dvd_mul_left ⟨s ^ 2, by linarith⟩
  have h_eq_3p2 : q ^ 2 - 4 * r ^ 2 = 3 * p ^ 2 := Nat.dvd_antisymm hdvd_3p2 h3p2_dvd
  have hq8 := j4_odd_sq_mod_eight hq_odd
  have hp8 := j4_odd_sq_mod_eight hp_odd
  omega

/-- Branch 4 of `R_2` (`a = pq, b = 2rs, c = pr, d = 3qs`): impossible mod 3. -/
private lemma j4_R2_branch4 {p q r s : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (_hr : 1 ≤ r) (hs : 1 ≤ s)
    (hcop_ps : Nat.Coprime p s) (hcop_qr : Nat.Coprime q r)
    (hq_odd : q % 2 = 1) (hnot3_r : ¬ (3 ∣ r)) (hnot3_s : ¬ (3 ∣ s))
    (hsep : (s : ℤ) ^ 2 * (9 * (q : ℤ) ^ 2 - 4 * (r : ℤ) ^ 2) =
        (p : ℤ) ^ 2 * (2 * (r : ℤ) ^ 2 - 3 * (q : ℤ) ^ 2)) : False := by
  have hp3 : Nat.Prime 3 := by decide
  have hs2_pos : (0 : ℤ) < (s : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ s := by exact_mod_cast hs
    exact sq_pos_of_pos (by linarith)
  have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ p := by exact_mod_cast hp
    exact sq_pos_of_pos (by linarith)
  have h9q_gt_4r : 4 * r ^ 2 < 9 * q ^ 2 := by
    by_contra hnot
    have hrq_z : 9 * (q : ℤ) ^ 2 ≤ 4 * (r : ℤ) ^ 2 := by exact_mod_cast Nat.le_of_not_lt hnot
    have hq2_pos : (1 : ℤ) ≤ (q : ℤ) ^ 2 := by
      have : (1 : ℤ) ≤ q := by exact_mod_cast hq
      nlinarith
    have hlhs_le : (s : ℤ) ^ 2 * (9 * (q : ℤ) ^ 2 - 4 * (r : ℤ) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs2_pos.le (by linarith)
    have hrhs_pos : 0 < (p : ℤ) ^ 2 * (2 * (r : ℤ) ^ 2 - 3 * (q : ℤ) ^ 2) :=
      mul_pos hp2_pos (by linarith)
    linarith
  have h2r_gt_3q : 3 * q ^ 2 < 2 * r ^ 2 := by
    have hqr_z : 4 * (r : ℤ) ^ 2 < 9 * (q : ℤ) ^ 2 := by exact_mod_cast h9q_gt_4r
    have hlhs_pos : 0 < (s : ℤ) ^ 2 * (9 * (q : ℤ) ^ 2 - 4 * (r : ℤ) ^ 2) :=
      mul_pos hs2_pos (by linarith)
    rw [hsep] at hlhs_pos
    have : (0 : ℤ) < 2 * (r : ℤ) ^ 2 - 3 * (q : ℤ) ^ 2 :=
      pos_of_mul_pos_right hlhs_pos hp2_pos.le
    exact_mod_cast (show 3 * (q : ℤ) ^ 2 < 2 * (r : ℤ) ^ 2 by linarith)
  have hsep_nat : s ^ 2 * (9 * q ^ 2 - 4 * r ^ 2) = p ^ 2 * (2 * r ^ 2 - 3 * q ^ 2) := by
    zify [h9q_gt_4r.le, h2r_gt_3q.le]; exact hsep
  have hcop_factors : Nat.Coprime (9 * q ^ 2 - 4 * r ^ 2) (2 * r ^ 2 - 3 * q ^ 2) := by
    refine Nat.coprime_of_dvd' fun l hl hl1 hl2 => ?_
    have hl_2r2 : l ∣ 2 * r ^ 2 := by
      have : (9 * q ^ 2 - 4 * r ^ 2) + 3 * (2 * r ^ 2 - 3 * q ^ 2) = 2 * r ^ 2 := by omega
      rw [← this]; exact dvd_add hl1 (dvd_mul_of_dvd_right hl2 3)
    have hl_6q2 : l ∣ 6 * q ^ 2 := by
      have : 2 * (9 * q ^ 2 - 4 * r ^ 2) + 4 * (2 * r ^ 2 - 3 * q ^ 2) = 6 * q ^ 2 := by omega
      rw [← this]; exact dvd_add (dvd_mul_of_dvd_right hl1 2) (dvd_mul_of_dvd_right hl2 4)
    have hl_ne2 : l ≠ 2 := by
      rintro rfl
      have hq8 := j4_odd_sq_mod_eight hq_odd
      omega
    have hl_ne3 : l ≠ 3 := by
      rintro rfl
      exact hnot3_r (hp3.dvd_of_dvd_pow ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left hl_2r2))
    have hl_cop2 : Nat.Coprime l 2 :=
      hl.coprime_iff_not_dvd.mpr fun h =>
        hl_ne2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) hl.two_le)
    have hl_cop6 : Nat.Coprime l 6 :=
      hl_cop2.mul_right (hl.coprime_iff_not_dvd.mpr fun h =>
        hl_ne3 ((hp3.dvd_iff_eq hl.ne_one).mp h).symm)
    have hlr : l ∣ r := hl.dvd_of_dvd_pow (hl_cop2.dvd_of_dvd_mul_left hl_2r2)
    have hlq : l ∣ q := hl.dvd_of_dvd_pow (hl_cop6.dvd_of_dvd_mul_left hl_6q2)
    exact hcop_qr.gcd_eq_one ▸ Nat.dvd_gcd hlq hlr
  have hs2_dvd : s ^ 2 ∣ 2 * r ^ 2 - 3 * q ^ 2 :=
    ((hcop_ps.symm.pow_left 2).pow_right 2).dvd_of_dvd_mul_left ⟨9 * q ^ 2 - 4 * r ^ 2, by linarith⟩
  have hdvd_s2 : 2 * r ^ 2 - 3 * q ^ 2 ∣ s ^ 2 :=
    hcop_factors.symm.dvd_of_dvd_mul_left ⟨p ^ 2, by linarith⟩
  have h_eq_s2 : 2 * r ^ 2 - 3 * q ^ 2 = s ^ 2 := Nat.dvd_antisymm hdvd_s2 hs2_dvd
  have hr3 : r ^ 2 % 3 = 1 := by
    rcases j4_sq_mod_three r with h0 | h1
    · exact absurd (hp3.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0)) hnot3_r
    · exact h1
  have hs3 : s ^ 2 % 3 = 1 := by
    rcases j4_sq_mod_three s with h0 | h1
    · exact absurd (hp3.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0)) hnot3_s
    · exact h1
  omega

/-- **Infinite-Descent Theorem for `R_2`**:
There are NO positive natural numbers `M, N, U, W ≥ 1` with `Nat.Coprime M N` satisfying
`M^2 + 12 * N^2 = U^2` and `M^2 + 18 * N^2 = W^2`. -/
theorem no_coprime_12_18_sq :
    ∀ N M U W : ℕ, 1 ≤ N → 1 ≤ M → 1 ≤ U → 1 ≤ W → Nat.Coprime M N →
      ¬ (M ^ 2 + 12 * N ^ 2 = U ^ 2 ∧ M ^ 2 + 18 * N ^ 2 = W ^ 2) := by
  have hp3 : Nat.Prime 3 := by decide
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro M U W hN hM _hU _hW hcop ⟨h12, h18⟩
    have hM_odd : M % 2 = 1 := by
      by_contra hM_ev
      have hN_od : N % 2 = 1 := by
        by_contra hN_ev
        have : 2 ∣ Nat.gcd M N := Nat.dvd_gcd ⟨M / 2, by omega⟩ ⟨N / 2, by omega⟩
        rw [hcop.gcd_eq_one] at this; omega
      have hM2 : M = 2 * (M / 2) := by omega
      have hN2 : N = 2 * (N / 2) + 1 := by omega
      rcases Nat.even_or_odd W with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [hM2, hN2] at h18
        have : ((2 * (M / 2)) ^ 2 + 18 * (2 * (N / 2) + 1) ^ 2) % 4 = 2 := by ring_nf; omega
        have : ((m + m) ^ 2) % 4 = 0 := by ring_nf; omega
        omega
      · rw [hM2, hN2] at h18
        have : ((2 * (M / 2)) ^ 2 + 18 * (2 * (N / 2) + 1) ^ 2) % 4 = 2 := by ring_nf; omega
        have : ((2 * m + 1) ^ 2) % 4 = 1 := by ring_nf; omega
        omega
    have hnot3_M : ¬ (3 ∣ M) := by
      rintro ⟨M0, rfl⟩
      have h3_U2 : 3 ∣ U ^ 2 := ⟨3 * M0 ^ 2 + 4 * N ^ 2, by linarith⟩
      obtain ⟨U0, rfl⟩ := hp3.dvd_of_dvd_pow h3_U2
      have h3_4N2 : 3 ∣ 4 * N ^ 2 := by
        refine ⟨U0 ^ 2 - M0 ^ 2, ?_⟩
        have hle0 : M0 ^ 2 ≤ U0 ^ 2 := by nlinarith
        rw [Nat.mul_sub]
        have h9 : 9 * M0 ^ 2 + 12 * N ^ 2 = 9 * U0 ^ 2 := by
          linarith [show (3 * M0) ^ 2 = 9 * M0 ^ 2 by ring,
            show (3 * U0) ^ 2 = 9 * U0 ^ 2 by ring]
        omega
      have h3_N : 3 ∣ N := hp3.dvd_of_dvd_pow ((by decide : Nat.Coprime 3 4).dvd_of_dvd_mul_left h3_4N2)
      have : 3 ∣ Nat.gcd (3 * M0) N := Nat.dvd_gcd ⟨M0, rfl⟩ h3_N
      rw [hcop.gcd_eq_one] at this; omega
    have hW_odd : W % 2 = 1 := by
      by_contra hW_ev
      have hW2 : W = 2 * (W / 2) := by omega
      have hM2 : M = 2 * (M / 2) + 1 := by omega
      rw [hW2, hM2] at h18
      have : ((2 * (M / 2) + 1) ^ 2 + 18 * N ^ 2) % 2 = 1 := by ring_nf; omega
      have : ((2 * (W / 2)) ^ 2) % 2 = 0 := by ring_nf; omega
      omega
    have hU_odd : U % 2 = 1 := by
      by_contra hU_ev
      have hU2 : U = 2 * (U / 2) := by omega
      have hM2 : M = 2 * (M / 2) + 1 := by omega
      rw [hU2, hM2] at h12
      have : ((2 * (M / 2) + 1) ^ 2 + 12 * N ^ 2) % 2 = 1 := by ring_nf; omega
      have : ((2 * (U / 2)) ^ 2) % 2 = 0 := by ring_nf; omega
      omega
    have hM_lt_W : M < W := by nlinarith
    have hM_lt_U : M < U := by nlinarith
    set t1 := (W - M) / 2
    set t2 := (W + M) / 2
    have ht1 : 2 * t1 = W - M := by omega
    have ht2 : 2 * t2 = W + M := by omega
    have h2t1t2 : 2 * (t1 * t2) = 9 * N ^ 2 := by
      have h4z : (4 : ℤ) * ((t1 : ℤ) * (t2 : ℤ)) = 18 * (N : ℤ) ^ 2 := by
        have ht1z : 2 * (t1 : ℤ) = (W : ℤ) - (M : ℤ) := by zify [hM_lt_W.le] at ht1; exact ht1
        have ht2z : 2 * (t2 : ℤ) = (W : ℤ) + (M : ℤ) := by exact_mod_cast ht2
        have h18z : (M : ℤ) ^ 2 + 18 * (N : ℤ) ^ 2 = (W : ℤ) ^ 2 := by exact_mod_cast h18
        calc
          (4 : ℤ) * ((t1 : ℤ) * (t2 : ℤ)) = (2 * (t1 : ℤ)) * (2 * (t2 : ℤ)) := by ring
          _ = ((W : ℤ) - (M : ℤ)) * ((W : ℤ) + (M : ℤ)) := by rw [ht1z, ht2z]
          _ = (W : ℤ) ^ 2 - (M : ℤ) ^ 2 := by ring
          _ = 18 * (N : ℤ) ^ 2 := by linarith
      have h4n : 4 * (t1 * t2) = 18 * N ^ 2 := by exact_mod_cast h4z
      omega
    have hN_ev : 2 ∣ N :=
      Nat.prime_two.dvd_of_dvd_pow
        ((by decide : Nat.Coprime 2 9).dvd_of_dvd_mul_left ⟨t1 * t2, h2t1t2.symm⟩)
    rcases hN_ev with ⟨K, hN_2K⟩
    have hK_pos : 1 ≤ K := by omega
    have ht_prod : t1 * t2 = 2 * (3 * K) ^ 2 := by
      rw [hN_2K] at h2t1t2
      linarith [show 9 * (2 * K) ^ 2 = 2 * (2 * (3 * K) ^ 2) by ring]
    have hcop_MW : Nat.Coprime M W := by
      refine Nat.coprime_of_dvd' fun p hp hpM hpW => ?_
      have hp_18N2 : p ∣ 18 * N ^ 2 := by
        have : W ^ 2 - M ^ 2 = 18 * N ^ 2 := by omega
        rw [← this]
        exact Nat.dvd_sub (dvd_trans hpW ⟨W, sq W⟩) (dvd_trans hpM ⟨M, sq M⟩)
      have hp_ne2 : p ≠ 2 := by rintro rfl; omega
      have hp_ne3 : p ≠ 3 := by rintro rfl; exact hnot3_M hpM
      have hp_cop18 : Nat.Coprime p 18 := by
        have h18_eq : (18 : ℕ) = 2 * 3 ^ 2 := by norm_num
        rw [h18_eq]
        exact (hp.coprime_iff_not_dvd.mpr fun h =>
          hp_ne2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le)).mul_right
          ((hp.coprime_iff_not_dvd.mpr fun h =>
            hp_ne3 ((hp3.dvd_iff_eq hp.ne_one).mp h).symm).pow_right 2)
      exact hcop.gcd_eq_one ▸ Nat.dvd_gcd hpM (hp.dvd_of_dvd_pow (hp_cop18.dvd_of_dvd_mul_left hp_18N2))
    have hcop_t : Nat.Coprime t1 t2 := by
      refine Nat.coprime_of_dvd' fun p _ hp1 hp2 => ?_
      have hpW : p ∣ W := by have : t1 + t2 = W := by omega
                             rw [← this]; exact dvd_add hp1 hp2
      have hpM : p ∣ M := by have : t2 - t1 = M := by omega
                             rw [← this]; exact Nat.dvd_sub hp2 hp1
      exact hcop_MW.gcd_eq_one ▸ Nat.dvd_gcd hpM hpW
    have hcd_exist : ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ Nat.Coprime c d ∧ d % 2 = 1 ∧
        c * d = 3 * K ∧ ((M : ℤ) = (d : ℤ) ^ 2 - 2 * (c : ℤ) ^ 2 ∨
          (M : ℤ) = 2 * (c : ℤ) ^ 2 - (d : ℤ) ^ 2) := by
      have h2_t : 2 ∣ t1 * t2 := ⟨(3 * K) ^ 2, ht_prod⟩
      rcases Nat.prime_two.dvd_mul.mp h2_t with ⟨t10, ht10⟩ | ⟨t20, ht20⟩
      · have hcop0 : Nat.Coprime t10 t2 :=
          Nat.Coprime.coprime_dvd_left ⟨2, ht10.trans (mul_comm 2 t10)⟩ hcop_t
        have hp0 : t10 * t2 = (3 * K) ^ 2 := by rw [ht10] at ht_prod; linarith
        obtain ⟨c, d, hc_eq, hd_eq, hcd⟩ := j4_sq_of_coprime_mul_eq_sq hcop0 hp0
        have hc_pos : 1 ≤ c := by rcases Nat.eq_zero_or_pos c with rfl | h; (simp at hcd; omega); exact h
        have hd_pos : 1 ≤ d := by rcases Nat.eq_zero_or_pos d with rfl | h; (simp at hcd; omega); exact h
        have hcop_cd : Nat.Coprime c d :=
          (hcop0.coprime_dvd_left ⟨c, hc_eq.trans (sq c)⟩).coprime_dvd_right ⟨d, hd_eq.trans (sq d)⟩
        have hd_odd : d % 2 = 1 := by
          by_contra hev
          have h2_t2 : 2 ∣ t2 := by rw [hd_eq]; exact dvd_trans ⟨d / 2, by omega⟩ ⟨d, sq d⟩
          have : 2 ∣ Nat.gcd t1 t2 := Nat.dvd_gcd ⟨t10, ht10⟩ h2_t2
          rw [hcop_t.gcd_eq_one] at this; omega
        refine ⟨c, d, hc_pos, hd_pos, hcop_cd, hd_odd, hcd, Or.inl ?_⟩
        have hMt : M = t2 - t1 := by omega
        rw [ht10, hc_eq, hd_eq] at hMt
        zify [show 2 * c ^ 2 ≤ d ^ 2 by omega] at hMt
        exact hMt
      · have hcop0 : Nat.Coprime t1 t20 :=
          Nat.Coprime.coprime_dvd_right ⟨2, ht20.trans (mul_comm 2 t20)⟩ hcop_t
        have hp0 : t1 * t20 = (3 * K) ^ 2 := by rw [ht20] at ht_prod; linarith
        obtain ⟨d, c, hd_eq, hc_eq, hdc⟩ := j4_sq_of_coprime_mul_eq_sq hcop0 hp0
        have hc_pos : 1 ≤ c := by rcases Nat.eq_zero_or_pos c with rfl | h; (simp at hdc; omega); exact h
        have hd_pos : 1 ≤ d := by rcases Nat.eq_zero_or_pos d with rfl | h; (simp at hdc; omega); exact h
        have hcop_cd : Nat.Coprime c d :=
          ((hcop0.coprime_dvd_left ⟨d, hd_eq.trans (sq d)⟩).coprime_dvd_right
            ⟨c, hc_eq.trans (sq c)⟩).symm
        have hd_odd : d % 2 = 1 := by
          by_contra hev
          have h2_t1 : 2 ∣ t1 := by rw [hd_eq]; exact dvd_trans ⟨d / 2, by omega⟩ ⟨d, sq d⟩
          have : 2 ∣ Nat.gcd t1 t2 := Nat.dvd_gcd h2_t1 ⟨t20, ht20⟩
          rw [hcop_t.gcd_eq_one] at this; omega
        refine ⟨c, d, hc_pos, hd_pos, hcop_cd, hd_odd, by linarith, Or.inr ?_⟩
        have hMt : M = t2 - t1 := by omega
        rw [ht20, hc_eq, hd_eq] at hMt
        zify [show d ^ 2 ≤ 2 * c ^ 2 by omega] at hMt
        exact hMt
    obtain ⟨c, d, hc_pos, hd_pos, hcop_cd, hd_odd, hcd_3K, hM_cd⟩ := hcd_exist
    set s1 := (U - M) / 2
    set s2 := (U + M) / 2
    have hs1 : 2 * s1 = U - M := by omega
    have hs2 : 2 * s2 = U + M := by omega
    have hs_prod : s1 * s2 = 3 * (2 * K) ^ 2 := by
      have h4z : (4 : ℤ) * ((s1 : ℤ) * (s2 : ℤ)) = 12 * (N : ℤ) ^ 2 := by
        have hs1z : 2 * (s1 : ℤ) = (U : ℤ) - (M : ℤ) := by zify [hM_lt_U.le] at hs1; exact hs1
        have hs2z : 2 * (s2 : ℤ) = (U : ℤ) + (M : ℤ) := by exact_mod_cast hs2
        have h12z : (M : ℤ) ^ 2 + 12 * (N : ℤ) ^ 2 = (U : ℤ) ^ 2 := by exact_mod_cast h12
        calc
          (4 : ℤ) * ((s1 : ℤ) * (s2 : ℤ)) = (2 * (s1 : ℤ)) * (2 * (s2 : ℤ)) := by ring
          _ = ((U : ℤ) - (M : ℤ)) * ((U : ℤ) + (M : ℤ)) := by rw [hs1z, hs2z]
          _ = (U : ℤ) ^ 2 - (M : ℤ) ^ 2 := by ring
          _ = 12 * (N : ℤ) ^ 2 := by linarith
      have h4n : 4 * (s1 * s2) = 12 * N ^ 2 := by exact_mod_cast h4z
      rw [hN_2K] at h4n
      linarith [show 12 * (2 * K) ^ 2 = 4 * (3 * (2 * K) ^ 2) by ring]
    have hcop_MU : Nat.Coprime M U := by
      refine Nat.coprime_of_dvd' fun p hp hpM hpU => ?_
      have hp_12N2 : p ∣ 12 * N ^ 2 := by
        have : U ^ 2 - M ^ 2 = 12 * N ^ 2 := by omega
        rw [← this]
        exact Nat.dvd_sub (dvd_trans hpU ⟨U, sq U⟩) (dvd_trans hpM ⟨M, sq M⟩)
      have hp_ne2 : p ≠ 2 := by rintro rfl; omega
      have hp_ne3 : p ≠ 3 := by rintro rfl; exact hnot3_M hpM
      have hp_cop12 : Nat.Coprime p 12 := by
        have h12_eq : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
        rw [h12_eq]
        exact ((hp.coprime_iff_not_dvd.mpr fun h =>
          hp_ne2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le)).pow_right 2).mul_right
          (hp.coprime_iff_not_dvd.mpr fun h =>
            hp_ne3 ((hp3.dvd_iff_eq hp.ne_one).mp h).symm)
      exact hcop.gcd_eq_one ▸ Nat.dvd_gcd hpM (hp.dvd_of_dvd_pow (hp_cop12.dvd_of_dvd_mul_left hp_12N2))
    have hcop_s : Nat.Coprime s1 s2 := by
      refine Nat.coprime_of_dvd' fun p _ hp1 hp2 => ?_
      have hpU : p ∣ U := by have : s1 + s2 = U := by omega
                             rw [← this]; exact dvd_add hp1 hp2
      have hpM : p ∣ M := by have : s2 - s1 = M := by omega
                             rw [← this]; exact Nat.dvd_sub hp2 hp1
      exact hcop_MU.gcd_eq_one ▸ Nat.dvd_gcd hpM hpU
    have hab_exist : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Nat.Coprime a b ∧ ¬ (3 ∣ b) ∧
        a * b = 2 * K ∧ ((M : ℤ) = (b : ℤ) ^ 2 - 3 * (a : ℤ) ^ 2 ∨
          (M : ℤ) = 3 * (a : ℤ) ^ 2 - (b : ℤ) ^ 2) := by
      have h3_s : 3 ∣ s1 * s2 := ⟨(2 * K) ^ 2, hs_prod⟩
      rcases hp3.dvd_mul.mp h3_s with ⟨s10, hs10⟩ | ⟨s20, hs20⟩
      · have hcop0 : Nat.Coprime s10 s2 :=
          Nat.Coprime.coprime_dvd_left ⟨3, hs10.trans (mul_comm 3 s10)⟩ hcop_s
        have hp0 : s10 * s2 = (2 * K) ^ 2 := by rw [hs10] at hs_prod; linarith
        obtain ⟨a, b, ha_eq, hb_eq, hab⟩ := j4_sq_of_coprime_mul_eq_sq hcop0 hp0
        have ha_pos : 1 ≤ a := by rcases Nat.eq_zero_or_pos a with rfl | h; (simp at hab; omega); exact h
        have hb_pos : 1 ≤ b := by rcases Nat.eq_zero_or_pos b with rfl | h; (simp at hab; omega); exact h
        have hcop_ab : Nat.Coprime a b :=
          (hcop0.coprime_dvd_left ⟨a, ha_eq.trans (sq a)⟩).coprime_dvd_right ⟨b, hb_eq.trans (sq b)⟩
        have hnot3_b : ¬ (3 ∣ b) := fun h3b => by
          have h3_s2 : 3 ∣ s2 := by rw [hb_eq]; exact dvd_trans h3b ⟨b, sq b⟩
          have : 3 ∣ Nat.gcd s1 s2 := Nat.dvd_gcd ⟨s10, hs10⟩ h3_s2
          rw [hcop_s.gcd_eq_one] at this; omega
        refine ⟨a, b, ha_pos, hb_pos, hcop_ab, hnot3_b, hab, Or.inl ?_⟩
        have hMs : M = s2 - s1 := by omega
        rw [hs10, ha_eq, hb_eq] at hMs
        zify [show 3 * a ^ 2 ≤ b ^ 2 by omega] at hMs
        exact hMs
      · have hcop0 : Nat.Coprime s1 s20 :=
          Nat.Coprime.coprime_dvd_right ⟨3, hs20.trans (mul_comm 3 s20)⟩ hcop_s
        have hp0 : s1 * s20 = (2 * K) ^ 2 := by rw [hs20] at hs_prod; linarith
        obtain ⟨b, a, hb_eq, ha_eq, hba⟩ := j4_sq_of_coprime_mul_eq_sq hcop0 hp0
        have ha_pos : 1 ≤ a := by rcases Nat.eq_zero_or_pos a with rfl | h; (simp at hba; omega); exact h
        have hb_pos : 1 ≤ b := by rcases Nat.eq_zero_or_pos b with rfl | h; (simp at hba; omega); exact h
        have hcop_ab : Nat.Coprime a b :=
          ((hcop0.coprime_dvd_left ⟨b, hb_eq.trans (sq b)⟩).coprime_dvd_right
            ⟨a, ha_eq.trans (sq a)⟩).symm
        have hnot3_b : ¬ (3 ∣ b) := fun h3b => by
          have h3_s1 : 3 ∣ s1 := by rw [hb_eq]; exact dvd_trans h3b ⟨b, sq b⟩
          have : 3 ∣ Nat.gcd s1 s2 := Nat.dvd_gcd h3_s1 ⟨s20, hs20⟩
          rw [hcop_s.gcd_eq_one] at this; omega
        refine ⟨a, b, ha_pos, hb_pos, hcop_ab, hnot3_b, by linarith, Or.inr ?_⟩
        have hMs : M = s2 - s1 := by omega
        rw [hs20, ha_eq, hb_eq] at hMs
        zify [show b ^ 2 ≤ 3 * a ^ 2 by omega] at hMs
        exact hMs
    obtain ⟨a, b, ha_pos, hb_pos, hcop_ab, hnot3_b, hab_2K, hM_ab⟩ := hab_exist
    have hb2_mod3 : (b : ℤ) ^ 2 % 3 = 1 := by
      rcases j4_sq_mod_three b with h0 | h1
      · exact absurd (hp3.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0)) hnot3_b
      · exact_mod_cast h1
    have hd2_2c2_mod3 : ((d : ℤ) ^ 2 - 2 * (c : ℤ) ^ 2) % 3 = 1 := by
      have h3_cd : 3 ∣ c * d := ⟨K, hcd_3K⟩
      rcases hp3.dvd_mul.mp h3_cd with h3c | h3d
      · have hnot3_d : ¬ (3 ∣ d) := fun h3d => by
          have : 3 ∣ Nat.gcd c d := Nat.dvd_gcd h3c h3d
          rw [hcop_cd.gcd_eq_one] at this; omega
        have hd3 : (d : ℤ) ^ 2 % 3 = 1 := by
          rcases j4_sq_mod_three d with h0 | h1
          · exact absurd (hp3.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0)) hnot3_d
          · exact_mod_cast h1
        rcases h3c with ⟨c0, rfl⟩
        have hc3 : (((3 * c0 : ℕ) : ℤ) ^ 2) % 3 = 0 := by push_cast; ring_nf; omega
        omega
      · have hnot3_c : ¬ (3 ∣ c) := fun h3c => by
          have : 3 ∣ Nat.gcd c d := Nat.dvd_gcd h3c h3d
          rw [hcop_cd.gcd_eq_one] at this; omega
        have hc3 : (c : ℤ) ^ 2 % 3 = 1 := by
          rcases j4_sq_mod_three c with h0 | h1
          · exact absurd (hp3.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0)) hnot3_c
          · exact_mod_cast h1
        rcases h3d with ⟨d0, rfl⟩
        have hd3 : (((3 * d0 : ℕ) : ℤ) ^ 2) % 3 = 0 := by push_cast; ring_nf; omega
        omega
    have h_eq_diff : (b : ℤ) ^ 2 - 3 * (a : ℤ) ^ 2 = (d : ℤ) ^ 2 - 2 * (c : ℤ) ^ 2 := by
      rcases hM_ab with h1 | h1 <;> rcases hM_cd with h2 | h2
      · linarith
      · exfalso
        have hsum0 : ((b : ℤ) ^ 2 - 3 * (a : ℤ) ^ 2) + ((d : ℤ) ^ 2 - 2 * (c : ℤ) ^ 2) = 0 := by
          linarith
        omega
      · exfalso
        have hsum0 : ((b : ℤ) ^ 2 - 3 * (a : ℤ) ^ 2) + ((d : ℤ) ^ 2 - 2 * (c : ℤ) ^ 2) = 0 := by
          linarith
        omega
      · linarith
    have h2_ab : 2 ∣ a ∨ 2 ∣ b := Nat.prime_two.dvd_mul.mp ⟨K, hab_2K⟩
    have h3_cd : 3 ∣ c ∨ 3 ∣ d := hp3.dvd_mul.mp ⟨K, hcd_3K⟩
    rcases h2_ab with ⟨a0, ha0⟩ | ⟨b0, hb0⟩
    · have ha0_pos : 1 ≤ a0 := by rcases Nat.eq_zero_or_pos a0 with rfl | h; (simp [ha0] at ha_pos); exact h
      have hcop_a0b : Nat.Coprime a0 b :=
        Nat.Coprime.coprime_dvd_left ⟨2, ha0.trans (mul_comm 2 a0)⟩ hcop_ab
      have hb_odd : b % 2 = 1 := by
        by_contra hev
        have : 2 ∣ Nat.gcd a b := Nat.dvd_gcd ⟨a0, ha0⟩ ⟨b / 2, by omega⟩
        rw [hcop_ab.gcd_eq_one] at this; omega
      have ha0b_K : a0 * b = K := by rw [ha0] at hab_2K; linarith
      rcases h3_cd with ⟨c0, hc0⟩ | ⟨d0, hd0⟩
      · have hc0_pos : 1 ≤ c0 := by rcases Nat.eq_zero_or_pos c0 with rfl | h; (simp [hc0] at hc_pos); exact h
        have hcop_c0d : Nat.Coprime c0 d :=
          Nat.Coprime.coprime_dvd_left ⟨3, hc0.trans (mul_comm 3 c0)⟩ hcop_cd
        have hc0d_K : c0 * d = K := by rw [hc0] at hcd_3K; linarith
        obtain ⟨p, q, r, s, hp, hq, hr, hs,
          _, _, hcop_ps, hcop_qr, _, _, ha0_eq, hb_eq, hc0_eq, hd_eq⟩ :=
          j4_coprime_mul_eq_mul_decomp ha0_pos hb_pos hc0_pos hd_pos hcop_a0b hcop_c0d
            (ha0b_K.trans hc0d_K.symm)
        have hsep : (s : ℤ) ^ 2 * ((q : ℤ) ^ 2 - (r : ℤ) ^ 2) =
            6 * (p : ℤ) ^ 2 * (3 * (r : ℤ) ^ 2 - 2 * (q : ℤ) ^ 2) := by
          have ha_z : (a : ℤ) = 2 * (p : ℤ) * (q : ℤ) := by rw [ha0, ha0_eq]; push_cast; ring
          have hb_z : (b : ℤ) = (r : ℤ) * (s : ℤ) := by rw [hb_eq]; push_cast; ring
          have hc_z : (c : ℤ) = 3 * (p : ℤ) * (r : ℤ) := by rw [hc0, hc0_eq]; push_cast; ring
          have hd_z : (d : ℤ) = (q : ℤ) * (s : ℤ) := by rw [hd_eq]; push_cast; ring
          rw [ha_z, hb_z, hc_z, hd_z] at h_eq_diff
          linear_combination -h_eq_diff
        have hs_odd : s % 2 = 1 := by
          by_contra hev
          have : b % 2 = 0 := by rw [hb_eq]; have hs2 : s = 2 * (s / 2) := by omega
                                 rw [hs2]; ring_nf; omega
          omega
        have hnot3_s : ¬ (3 ∣ s) := fun h3s => hnot3_b (hb_eq ▸ dvd_mul_of_dvd_right h3s r)
        obtain ⟨hnew12, hnew18⟩ :=
          j4_R2_branch1 hp hq hr hs hcop_ps hcop_qr hs_odd hnot3_s hsep
        have hp_lt_N : p < N := by
          have hp_le_a0 : p ≤ a0 := by rw [ha0_eq]; exact Nat.le_mul_of_pos_right p hq
          have ha0_le_K : a0 ≤ K := by rw [← ha0b_K]; exact Nat.le_mul_of_pos_right a0 hb_pos
          omega
        exact ih p hp_lt_N s r q hp hs hr hq hcop_ps.symm ⟨hnew12, hnew18⟩
      · have hd0_pos : 1 ≤ d0 := by rcases Nat.eq_zero_or_pos d0 with rfl | h; (simp [hd0] at hd_pos); exact h
        have hcop_cd0 : Nat.Coprime c d0 :=
          Nat.Coprime.coprime_dvd_right ⟨3, hd0.trans (mul_comm 3 d0)⟩ hcop_cd
        have hcd0_K : c * d0 = K := by rw [hd0] at hcd_3K; linarith
        obtain ⟨p, q, r, s, hp, hq, hr, hs,
          _, _, hcop_ps, hcop_qr, _, _, ha0_eq, hb_eq, hc_eq, hd0_eq⟩ :=
          j4_coprime_mul_eq_mul_decomp ha0_pos hb_pos hc_pos hd0_pos hcop_a0b hcop_cd0
            (ha0b_K.trans hcd0_K.symm)
        have hsep : (s : ℤ) ^ 2 * (9 * (q : ℤ) ^ 2 - (r : ℤ) ^ 2) =
            2 * (p : ℤ) ^ 2 * ((r : ℤ) ^ 2 - 6 * (q : ℤ) ^ 2) := by
          have ha_z : (a : ℤ) = 2 * (p : ℤ) * (q : ℤ) := by rw [ha0, ha0_eq]; push_cast; ring
          have hb_z : (b : ℤ) = (r : ℤ) * (s : ℤ) := by rw [hb_eq]; push_cast; ring
          have hc_z : (c : ℤ) = (p : ℤ) * (r : ℤ) := by rw [hc_eq]; push_cast; ring
          have hd_z : (d : ℤ) = 3 * (q : ℤ) * (s : ℤ) := by rw [hd0, hd0_eq]; push_cast; ring
          rw [ha_z, hb_z, hc_z, hd_z] at h_eq_diff
          linear_combination -h_eq_diff
        have hr_odd : r % 2 = 1 := by
          by_contra hev
          have : b % 2 = 0 := by rw [hb_eq]; have hr2 : r = 2 * (r / 2) := by omega
                                 rw [hr2]; ring_nf; omega
          omega
        have hs_odd : s % 2 = 1 := by
          by_contra hev
          have : b % 2 = 0 := by rw [hb_eq]; have hs2 : s = 2 * (s / 2) := by omega
                                 rw [hs2]; ring_nf; omega
          omega
        have hq_odd : q % 2 = 1 := by
          by_contra hev
          have : d % 2 = 0 := by rw [hd0, hd0_eq]; have hq2 : q = 2 * (q / 2) := by omega
                                 rw [hq2]; ring_nf; omega
          omega
        have hnot3_r : ¬ (3 ∣ r) := fun h3r => hnot3_b (hb_eq ▸ dvd_mul_of_dvd_left h3r s)
        exact j4_R2_branch2 hp hq hr hs hcop_ps hcop_qr hq_odd hr_odd hs_odd hnot3_r hsep
    · have hb0_pos : 1 ≤ b0 := by rcases Nat.eq_zero_or_pos b0 with rfl | h; (simp [hb0] at hb_pos); exact h
      have hcop_ab0 : Nat.Coprime a b0 :=
        Nat.Coprime.coprime_dvd_right ⟨2, hb0.trans (mul_comm 2 b0)⟩ hcop_ab
      have ha_odd : a % 2 = 1 := by
        by_contra hev
        have : 2 ∣ Nat.gcd a b := Nat.dvd_gcd ⟨a / 2, by omega⟩ ⟨b0, hb0⟩
        rw [hcop_ab.gcd_eq_one] at this; omega
      have hab0_K : a * b0 = K := by rw [hb0] at hab_2K; linarith
      rcases h3_cd with ⟨c0, hc0⟩ | ⟨d0, hd0⟩
      · have hc0_pos : 1 ≤ c0 := by rcases Nat.eq_zero_or_pos c0 with rfl | h; (simp [hc0] at hc_pos); exact h
        have hcop_c0d : Nat.Coprime c0 d :=
          Nat.Coprime.coprime_dvd_left ⟨3, hc0.trans (mul_comm 3 c0)⟩ hcop_cd
        have hc0d_K : c0 * d = K := by rw [hc0] at hcd_3K; linarith
        obtain ⟨p, q, r, s, hp, hq, hr, hs,
          _, _, hcop_ps, hcop_qr, _, _, ha_eq, hb0_eq, hc0_eq, hd_eq⟩ :=
          j4_coprime_mul_eq_mul_decomp ha_pos hb0_pos hc0_pos hd_pos hcop_ab0 hcop_c0d
            (hab0_K.trans hc0d_K.symm)
        have hsep : (s : ℤ) ^ 2 * ((q : ℤ) ^ 2 - 4 * (r : ℤ) ^ 2) =
            3 * (p : ℤ) ^ 2 * (6 * (r : ℤ) ^ 2 - (q : ℤ) ^ 2) := by
          have ha_z : (a : ℤ) = (p : ℤ) * (q : ℤ) := by rw [ha_eq]; push_cast; ring
          have hb_z : (b : ℤ) = 2 * (r : ℤ) * (s : ℤ) := by rw [hb0, hb0_eq]; push_cast; ring
          have hc_z : (c : ℤ) = 3 * (p : ℤ) * (r : ℤ) := by rw [hc0, hc0_eq]; push_cast; ring
          have hd_z : (d : ℤ) = (q : ℤ) * (s : ℤ) := by rw [hd_eq]; push_cast; ring
          rw [ha_z, hb_z, hc_z, hd_z] at h_eq_diff
          linear_combination -h_eq_diff
        have hq_odd : q % 2 = 1 := by
          by_contra hev
          have : a % 2 = 0 := by rw [ha_eq]; have hq2 : q = 2 * (q / 2) := by omega
                                 rw [hq2]; ring_nf; omega
          omega
        have hp_odd : p % 2 = 1 := by
          by_contra hev
          have : a % 2 = 0 := by rw [ha_eq]; have hp2 : p = 2 * (p / 2) := by omega
                                 rw [hp2]; ring_nf; omega
          omega
        have hnot3_s : ¬ (3 ∣ s) := fun h3s =>
          hnot3_b (by rw [hb0, hb0_eq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h3s r) 2)
        exact j4_R2_branch3 hp hq hr hs hcop_ps hcop_qr hp_odd hq_odd hnot3_s hsep
      · have hd0_pos : 1 ≤ d0 := by rcases Nat.eq_zero_or_pos d0 with rfl | h; (simp [hd0] at hd_pos); exact h
        have hcop_cd0 : Nat.Coprime c d0 :=
          Nat.Coprime.coprime_dvd_right ⟨3, hd0.trans (mul_comm 3 d0)⟩ hcop_cd
        have hcd0_K : c * d0 = K := by rw [hd0] at hcd_3K; linarith
        obtain ⟨p, q, r, s, hp, hq, hr, hs,
          _, _, hcop_ps, hcop_qr, _, _, ha_eq, hb0_eq, hc_eq, hd0_eq⟩ :=
          j4_coprime_mul_eq_mul_decomp ha_pos hb0_pos hc_pos hd0_pos hcop_ab0 hcop_cd0
            (hab0_K.trans hcd0_K.symm)
        have hsep : (s : ℤ) ^ 2 * (9 * (q : ℤ) ^ 2 - 4 * (r : ℤ) ^ 2) =
            (p : ℤ) ^ 2 * (2 * (r : ℤ) ^ 2 - 3 * (q : ℤ) ^ 2) := by
          have ha_z : (a : ℤ) = (p : ℤ) * (q : ℤ) := by rw [ha_eq]; push_cast; ring
          have hb_z : (b : ℤ) = 2 * (r : ℤ) * (s : ℤ) := by rw [hb0, hb0_eq]; push_cast; ring
          have hc_z : (c : ℤ) = (p : ℤ) * (r : ℤ) := by rw [hc_eq]; push_cast; ring
          have hd_z : (d : ℤ) = 3 * (q : ℤ) * (s : ℤ) := by rw [hd0, hd0_eq]; push_cast; ring
          rw [ha_z, hb_z, hc_z, hd_z] at h_eq_diff
          linear_combination -h_eq_diff
        have hq_odd : q % 2 = 1 := by
          by_contra hev
          have : a % 2 = 0 := by rw [ha_eq]; have hq2 : q = 2 * (q / 2) := by omega
                                 rw [hq2]; ring_nf; omega
          omega
        have hnot3_r : ¬ (3 ∣ r) := fun h3r =>
          hnot3_b (by rw [hb0, hb0_eq]; exact dvd_trans h3r ⟨2 * s, by ring⟩)
        have hnot3_s : ¬ (3 ∣ s) := fun h3s =>
          hnot3_b (by rw [hb0, hb0_eq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h3s r) 2)
        exact j4_R2_branch4 hp hq hr hs hcop_ps hcop_qr hq_odd hnot3_r hnot3_s hsep

/-- **Unconditional Zero-Hypothesis Exclusion of `R_2 = {(0, 6), (1, 2), (1, 3)}`**:
Across **all** positive integers `c ≥ 1`, `6 c`, `2 c + 1`, and `3 c + 1` cannot be
simultaneously squares. -/
theorem no_pos_R2_unconditional :
    ∀ c : ℤ, 1 ≤ c → ¬ (inSc c (0, 6) ∧ inSc c (1, 2) ∧ inSc c (1, 3)) := by
  intro c hc ⟨h0, h2, h3⟩
  unfold inSc at h0 h2 h3
  dsimp only at h0 h2 h3
  rw [isSquare_int_iff_nat_sq] at h0 h2 h3
  rcases h0 with ⟨u0, hu0_z⟩
  rcases h2 with ⟨u2, hu2_z⟩
  rcases h3 with ⟨u3, hu3_z⟩
  push_cast at hu0_z hu2_z hu3_z
  set C : ℕ := c.toNat
  have hC_cast : (C : ℤ) = c := Int.toNat_of_nonneg (by omega)
  have hC_pos : 1 ≤ C := by omega
  have hu0 : u0 ^ 2 = 6 * C := by
    have : (u0 : ℤ) ^ 2 = 6 * (C : ℤ) := by rw [hC_cast]; linarith
    exact_mod_cast this
  have hu2 : u2 ^ 2 = 2 * C + 1 := by
    have : (u2 : ℤ) ^ 2 = 2 * (C : ℤ) + 1 := by rw [hC_cast]; linarith
    exact_mod_cast this
  have hu3 : u3 ^ 2 = 3 * C + 1 := by
    have : (u3 : ℤ) ^ 2 = 3 * (C : ℤ) + 1 := by rw [hC_cast]; linarith
    exact_mod_cast this
  have h2_u0 : 2 ∣ u0 := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨3 * C, by linarith⟩
  have h3_u0 : 3 ∣ u0 := (by decide : Nat.Prime 3).dvd_of_dvd_pow (n := 2) ⟨2 * C, by linarith⟩
  have h6_u0 : 6 ∣ u0 := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2_u0 h3_u0
  rcases h6_u0 with ⟨N, rfl⟩
  have hC_6N2 : C = 6 * N ^ 2 := by linarith [show (6 * N) ^ 2 = 6 * (6 * N ^ 2) by ring]
  have hN_pos : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · simp [hC_6N2] at hC_pos
    · exact h
  have hu2_pos : 1 ≤ u2 := by nlinarith
  have hu3_pos : 1 ≤ u3 := by nlinarith
  exact no_coprime_12_18_sq N 1 u2 u3 hN_pos (by decide) hu2_pos hu3_pos (Nat.coprime_one_left N)
    ⟨by linarith, by linarith⟩

/-- **Unconditional Exclusion of All Three Elliptic Triples `R_1, R_2, R_3` (`0` hypotheses)**:
No positive integer `c > 0` satisfies `isEllipticTripleInSc c`. -/
theorem not_isEllipticTripleInSc_of_pos {c : ℤ} (hc : 0 < c) :
    ¬ isEllipticTripleInSc c := by
  rintro (hR1 | hR2 | hR3)
  · exact no_pos_R1_unconditional c hc hR1
  · exact no_pos_R2_unconditional c hc hR2
  · exact no_pos_R3_unconditional c hc hR3

/-- **Unconditional `T_6*` Reduction Theorem (`0` hypotheses!)**:
Across **all** non-zero integers `c ∈ ℤ \ {0}`, if `c` represents every element of
`T_6* = {7, 12, 23, 44, 76, 79}`, then `c > 0` and **`c = 24 ∨ isPellTripleInSc c`**. -/
theorem why24_T6_only_24_or_pell_unconditional {c : ℤ} (hne : c ≠ 0)
    (hT6 : ∀ n ∈ ([7, 12, 23, 44, 76, 79] : List ℕ), IsSun24ShiftRep c n) :
    0 < c ∧ (c = 24 ∨ isPellTripleInSc c) := by
  obtain ⟨hc_pos, hcases⟩ := why24_T6_unconditional_reduction hne hT6
  refine ⟨hc_pos, ?_⟩
  rcases hcases with rfl | hell | hpell
  · exact Or.inl rfl
  · exact absurd hell (not_isEllipticTripleInSc_of_pos hc_pos)
  · exact Or.inr hpell

/-! ## Part 4: Complete Fermat/Lagrange Classification of All 6 Pell Orbits & Linear-Form Bounds -/

/-- Generic `ℕ × ℕ` recurrence iterator starting from `(x0, y0)`. -/
def natIterPair (step : ℕ → ℕ → ℕ × ℕ) (x0 y0 : ℕ) : ℕ → ℕ × ℕ
  | 0 => (x0, y0)
  | m + 1 =>
    let p := natIterPair step x0 y0 m
    step p.1 p.2

/-- Linear-time `O(K)` list builder collecting the second coordinates `(natIterPair step x0 y0 m).2`
for `0 ≤ m ≤ K`, enabling fast kernel evaluation via `decide`. -/
def buildSeq (step : ℕ → ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, y => [y]
  | k + 1, x, y =>
    let p := step x y
    y :: buildSeq step k p.1 p.2

private lemma natIterPair_shift (step : ℕ → ℕ → ℕ × ℕ) (x0 y0 m : ℕ) :
    natIterPair step (step x0 y0).1 (step x0 y0).2 m = natIterPair step x0 y0 (m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [natIterPair, ih]

private lemma mem_buildSeq_of_le (step : ℕ → ℕ → ℕ × ℕ) :
    ∀ {K m : ℕ} (x0 y0 : ℕ), m ≤ K →
      (natIterPair step x0 y0 m).2 ∈ buildSeq step K x0 y0
  | K, 0, x0, y0, _ => by
      cases K <;> simp [natIterPair, buildSeq]
  | 0, m + 1, _, _, hle => by omega
  | K + 1, m + 1, x0, y0, hle => by
      rw [← natIterPair_shift]
      exact List.mem_cons_of_mem _ (mem_buildSeq_of_le step (step x0 y0).1 (step x0 y0).2 (by omega))

private lemma buildSeq_getLast?_eq (step : ℕ → ℕ → ℕ × ℕ) :
    ∀ (K x0 y0 : ℕ), (buildSeq step K x0 y0).getLast? = some (natIterPair step x0 y0 K).2
  | 0, x0, y0 => rfl
  | K + 1, x0, y0 => by
      have hne : buildSeq step K (step x0 y0).1 (step x0 y0).2 ≠ [] := by
        cases K <;> simp [buildSeq]
      rw [buildSeq, List.getLast?_cons_of_ne_nil hne,
        buildSeq_getLast?_eq step K (step x0 y0).1 (step x0 y0).2, natIterPair_shift]

private lemma natIterPair_pos_and_strictMono {step : ℕ → ℕ → ℕ × ℕ} {x0 y0 : ℕ}
    (hx0 : 1 ≤ x0) (hy0 : 1 ≤ y0)
    (hstep : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → 1 ≤ (step x y).1 ∧ y < (step x y).2) :
    (∀ m : ℕ, 1 ≤ (natIterPair step x0 y0 m).1 ∧ 1 ≤ (natIterPair step x0 y0 m).2) ∧
    StrictMono (fun m => (natIterPair step x0 y0 m).2) := by
  have hpos : ∀ m : ℕ, 1 ≤ (natIterPair step x0 y0 m).1 ∧ 1 ≤ (natIterPair step x0 y0 m).2 := by
    intro m
    induction m with
    | zero => exact ⟨hx0, hy0⟩
    | succ m ih =>
      have hs := hstep _ _ ih.1 ih.2
      exact ⟨hs.1, le_trans ih.2 hs.2.le⟩
  refine ⟨hpos, strictMono_nat_of_lt_succ fun m => ?_⟩
  exact (hstep _ _ (hpos m).1 (hpos m).2).2

/-- Step maps for the 6 binary Pell equations underlying `P_1, P_2, P_3, P_4`. -/
def pellStep1 (x y : ℕ) : ℕ × ℕ := (3 * x + 4 * y, 2 * x + 3 * y)
def pellStep2 (x y : ℕ) : ℕ × ℕ := ((3 * x + 5 * y) / 2, (x + 3 * y) / 2)
def pellStep3 (x y : ℕ) : ℕ × ℕ := (2 * x + 3 * y, x + 2 * y)
def pellStep4 (x y : ℕ) : ℕ × ℕ := (8 * x + 21 * y, 3 * x + 8 * y)
def pellStep5 (x y : ℕ) : ℕ × ℕ := (5 * x + 12 * y, 2 * x + 5 * y)
def pellStep6 (x y : ℕ) : ℕ × ℕ := (15 * x + 56 * y, 4 * x + 15 * y)

/-- Component Pell recurrence sequences:
- `pellSeq1 m` solves `u_2^2 + 1 = 2 u_1^2` (`(1, 1), (7, 5), (41, 29), ...`)
- `pellSeq2 n` solves `u_5^2 + 4 = 5 u_1^2` (`(1, 1), (4, 2), (11, 5), ...`)
- `pellSeq3 m` solves `u_3^2 + 2 = 3 u_1^2` (`(1, 1), (5, 3), (19, 11), ...`)
- `pellSeq4A n` solves `u_7^2 + 6 = 7 u_1^2` branch `(+1, 1)` (`(1, 1), (29, 11), ...`)
- `pellSeq4B n` solves `u_7^2 + 6 = 7 u_1^2` branch `(-1, 1)` (`(-1, 1), (13, 5), (209, 79), ...`)
- `pellSeq5 m` solves `X^2 + 2 = 6 u_2^2` (`(2, 1), (22, 9), ...`)
- `pellSeq6A n` solves `Y^2 + 10 = 14 u_2^2` branch `(+2, 1)` (`(2, 1), (86, 23), ...`)
- `pellSeq6B n` solves `Y^2 + 10 = 14 u_2^2` branch `(-2, 1)` (`(-2, 1), (26, 7), ...`). -/
def pellSeq1 (m : ℕ) : ℕ × ℕ := natIterPair pellStep1 1 1 m
def pellSeq2 (n : ℕ) : ℕ × ℕ := natIterPair pellStep2 1 1 n
def pellSeq3 (m : ℕ) : ℕ × ℕ := natIterPair pellStep3 1 1 m
def pellSeq4A (n : ℕ) : ℕ × ℕ := natIterPair pellStep4 1 1 n
def pellSeq4B : ℕ → ℤ × ℕ
  | 0 => (-1, 1)
  | k + 1 =>
    let p := natIterPair pellStep4 13 5 k
    ((p.1 : ℤ), p.2)
def pellSeq5 (m : ℕ) : ℕ × ℕ := natIterPair pellStep5 2 1 m
def pellSeq6A (n : ℕ) : ℕ × ℕ := natIterPair pellStep6 2 1 n
def pellSeq6B : ℕ → ℤ × ℕ
  | 0 => (-2, 1)
  | k + 1 =>
    let p := natIterPair pellStep6 26 7 k
    ((p.1 : ℤ), p.2)

/-- The `6` simultaneous Pell recurrence orbits of Theorem 3.7(ii) (`why24_chk.c` Part B):
`P1` (`(1, 2, 5)`), `P2` (`(1, 3, 5)`), `P3A` (`(1, 3, 7)` branch `(+1, 1)`),
`P3B` (`(1, 3, 7)` branch `(-1, 1)`), `P4A` (`(2, 3, 7)` branch `(+2, 1)`),
and `P4B` (`(2, 3, 7)` branch `(-2, 1)`). -/
inductive PellOrbit : Type
  | P1 | P2 | P3A | P3B | P4A | P4B
  deriving DecidableEq, Repr

/-- First common-variable coordinate (`u_1` for `P1..P3B`, `u_2` for `P4A, P4B`)
on the `6` simultaneous Pell orbits `r : PellOrbit`. -/
def pellOrbitU1 : PellOrbit → ℕ → ℕ
  | .P1, m => (pellSeq1 m).2
  | .P2, m => (pellSeq3 m).2
  | .P3A, m => (pellSeq3 m).2
  | .P3B, m => (pellSeq3 m).2
  | .P4A, m => (pellSeq5 m).2
  | .P4B, m => (pellSeq5 m).2

/-- Second common-variable coordinate (`u_1` for `P1..P3B`, `u_2` for `P4A, P4B`)
on the `6` simultaneous Pell orbits `r : PellOrbit`. -/
def pellOrbitU2 : PellOrbit → ℕ → ℕ
  | .P1, n => (pellSeq2 n).2
  | .P2, n => (pellSeq2 n).2
  | .P3A, n => (pellSeq4A n).2
  | .P3B, n => (pellSeq4B n).2
  | .P4A, n => (pellSeq6A n).2
  | .P4B, n => (pellSeq6B n).2

/-- Recovered shift `c : ℤ` from index `m` on orbit `r : PellOrbit`:
`c = u_1^2 - 1` for `P1..P3B`, and `c = (u_2^2 - 1) / 2` for `P4A, P4B`. -/
def pellOrbitShiftC : PellOrbit → ℕ → ℤ
  | .P1, m => ((pellSeq1 m).2 : ℤ) ^ 2 - 1
  | .P2, m => ((pellSeq3 m).2 : ℤ) ^ 2 - 1
  | .P3A, m => ((pellSeq3 m).2 : ℤ) ^ 2 - 1
  | .P3B, m => ((pellSeq3 m).2 : ℤ) ^ 2 - 1
  | .P4A, m => (((pellSeq5 m).2 : ℤ) ^ 2 - 1) / 2
  | .P4B, m => (((pellSeq5 m).2 : ℤ) ^ 2 - 1) / 2

theorem pellOrbitU1_zero (r : PellOrbit) : pellOrbitU1 r 0 = 1 := by
  cases r <;> rfl

theorem pellOrbitU2_zero (r : PellOrbit) : pellOrbitU2 r 0 = 1 := by
  cases r <;> rfl

private lemma pellSeq2_even_sum (n : ℕ) : ((pellSeq2 n).1 + (pellSeq2 n).2) % 2 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pellSeq2, natIterPair, pellStep2] at ih ⊢
    omega

theorem pellOrbitU1_strictMono (r : PellOrbit) : StrictMono (pellOrbitU1 r) := by
  have hs1 : StrictMono (fun m => (pellSeq1 m).2) :=
    (natIterPair_pos_and_strictMono (by decide) (by decide) (fun x y hx hy => by
      simp only [pellStep1]; omega)).2
  have hs3 : StrictMono (fun m => (pellSeq3 m).2) :=
    (natIterPair_pos_and_strictMono (by decide) (by decide) (fun x y hx hy => by
      simp only [pellStep3]; omega)).2
  have hs5 : StrictMono (fun m => (pellSeq5 m).2) :=
    (natIterPair_pos_and_strictMono (by decide) (by decide) (fun x y hx hy => by
      simp only [pellStep5]; omega)).2
  cases r
  · exact hs1
  · exact hs3
  · exact hs3
  · exact hs3
  · exact hs5
  · exact hs5

theorem pellOrbitU2_strictMono (r : PellOrbit) : StrictMono (pellOrbitU2 r) := by
  have hs2 : StrictMono (fun n => (pellSeq2 n).2) :=
    (natIterPair_pos_and_strictMono (by decide) (by decide) (fun x y hx hy => by
      simp only [pellStep2]; omega)).2
  have hs4A : StrictMono (fun n => (pellSeq4A n).2) :=
    (natIterPair_pos_and_strictMono (by decide) (by decide) (fun x y hx hy => by
      simp only [pellStep4]; omega)).2
  have hs4B_tail :=
    natIterPair_pos_and_strictMono (step := pellStep4) (x0 := 13) (y0 := 5)
      (by decide) (by decide) (fun x y hx hy => by simp only [pellStep4]; omega)
  have hs4B : StrictMono (fun n => (pellSeq4B n).2) := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    cases n with
    | zero => decide
    | succ k => exact hs4B_tail.2 (Nat.lt_succ_self k)
  have hs6A : StrictMono (fun n => (pellSeq6A n).2) :=
    (natIterPair_pos_and_strictMono (by decide) (by decide) (fun x y hx hy => by
      simp only [pellStep6]; omega)).2
  have hs6B_tail :=
    natIterPair_pos_and_strictMono (step := pellStep6) (x0 := 26) (y0 := 7)
      (by decide) (by decide) (fun x y hx hy => by simp only [pellStep6]; omega)
  have hs6B : StrictMono (fun n => (pellSeq6B n).2) := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    cases n with
    | zero => decide
    | succ k => exact hs6B_tail.2 (Nat.lt_succ_self k)
  cases r
  · exact hs2
  · exact hs2
  · exact hs4A
  · exact hs4B
  · exact hs6A
  · exact hs6B

/-! ### Part 4A: Elementary Fermat/Lagrange Descent Completeness for All 6 Pell Equations -/

/-- **Complete Classification of `u_2^2 + 1 = 2 u_1^2` (`0` hypotheses)**:
Every positive integer solution `(u_2, u_1)` lies on `pellSeq1`. -/
theorem pellSeq1_complete :
    ∀ u1 u2 : ℕ, 1 ≤ u1 → 1 ≤ u2 → u2 ^ 2 + 1 = 2 * u1 ^ 2 →
      ∃ m : ℕ, pellSeq1 m = (u2, u1) := by
  intro u1
  induction u1 using Nat.strong_induction_on with
  | ind u1 ih =>
    intro u2 hu1 hu2 heq
    by_cases hle2 : u1 ≤ 2
    · interval_cases u1
      · have hu2_1 : u2 = 1 := by nlinarith
        subst hu2_1; exact ⟨0, rfl⟩
      · exfalso
        by_cases h3 : u2 ≤ 2
        · nlinarith
        · nlinarith
    · have hu1_ge3 : 3 ≤ u1 := by omega
      have h_lt1 : 2 * u2 < 3 * u1 := by nlinarith
      have h_lt2 : 4 * u1 < 3 * u2 := by nlinarith
      have h_u1_lt_u2 : u1 < u2 := by nlinarith
      set u2' : ℕ := 3 * u2 - 4 * u1
      set u1' : ℕ := 3 * u1 - 2 * u2
      have hu2'_pos : 1 ≤ u2' := by omega
      have hu1'_pos : 1 ≤ u1' := by omega
      have hu1'_lt : u1' < u1 := by omega
      have heq' : u2' ^ 2 + 1 = 2 * u1' ^ 2 := by
        dsimp only [u2', u1']
        zify [h_lt1.le, h_lt2.le] at heq ⊢
        linear_combination heq
      obtain ⟨m, hm⟩ := ih u1' hu1'_lt u2' hu1'_pos hu2'_pos heq'
      refine ⟨m + 1, ?_⟩
      simp only [pellSeq1, natIterPair] at hm ⊢
      rw [hm, pellStep1]
      ext <;> dsimp <;> omega

/-- **Complete Classification of `u_5^2 + 4 = 5 u_1^2` (`0` hypotheses)**:
Every positive integer solution `(u_5, u_1)` lies on `pellSeq2`. -/
theorem pellSeq2_complete :
    ∀ u1 u5 : ℕ, 1 ≤ u1 → 1 ≤ u5 → u5 ^ 2 + 4 = 5 * u1 ^ 2 →
      ∃ n : ℕ, pellSeq2 n = (u5, u1) := by
  intro u1
  induction u1 using Nat.strong_induction_on with
  | ind u1 ih =>
    intro u5 hu1 hu5 heq
    by_cases hle1 : u1 ≤ 1
    · have hu1_1 : u1 = 1 := by omega
      subst hu1_1
      have hu5_1 : u5 = 1 := by nlinarith
      subst hu5_1; exact ⟨0, rfl⟩
    · have hu1_ge2 : 2 ≤ u1 := by omega
      have hpar : (u5 + u1) % 2 = 0 := by
        rcases Nat.even_or_odd u5 with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
          rcases Nat.even_or_odd u1 with ⟨b, rfl⟩ | ⟨b, rfl⟩
        · omega
        · exfalso
          have : ((a + a) ^ 2 + 4) % 2 = 0 := by ring_nf; omega
          have : (5 * (2 * b + 1) ^ 2) % 2 = 1 := by ring_nf; omega
          omega
        · exfalso
          have : ((2 * a + 1) ^ 2 + 4) % 2 = 1 := by ring_nf; omega
          have : (5 * (b + b) ^ 2) % 2 = 0 := by ring_nf; omega
          omega
        · omega
      have h_lt1 : u5 < 3 * u1 := by nlinarith
      have h_lt2 : 5 * u1 < 3 * u5 := by nlinarith
      have h_u1_lt_u5 : u1 < u5 := by nlinarith
      set u5' : ℕ := (3 * u5 - 5 * u1) / 2
      set u1' : ℕ := (3 * u1 - u5) / 2
      have h2_u5' : 2 * u5' = 3 * u5 - 5 * u1 := by omega
      have h2_u1' : 2 * u1' = 3 * u1 - u5 := by omega
      have hu5'_pos : 1 ≤ u5' := by omega
      have hu1'_pos : 1 ≤ u1' := by omega
      have hu1'_lt : u1' < u1 := by omega
      have heq' : u5' ^ 2 + 4 = 5 * u1' ^ 2 := by
        have h4 : 4 * (u5' ^ 2 + 4) = 4 * (5 * u1' ^ 2) := by
          have hsq5 : 4 * u5' ^ 2 = (2 * u5') ^ 2 := by ring
          have hsq1 : 4 * (5 * u1' ^ 2) = 5 * (2 * u1') ^ 2 := by ring
          zify [h_lt1.le, h_lt2.le] at h2_u5' h2_u1' heq ⊢
          linear_combination 4 * heq + (2 * (u5' : ℤ) + 3 * (u5 : ℤ) - 5 * (u1 : ℤ)) * h2_u5'
            - 5 * (2 * (u1' : ℤ) + 3 * (u1 : ℤ) - (u5 : ℤ)) * h2_u1'
        omega
      obtain ⟨n, hn⟩ := ih u1' hu1'_lt u5' hu1'_pos hu5'_pos heq'
      refine ⟨n + 1, ?_⟩
      simp only [pellSeq2, natIterPair] at hn ⊢
      rw [hn, pellStep2]
      ext <;> dsimp <;> omega

/-- **Complete Classification of `u_3^2 + 2 = 3 u_1^2` (`0` hypotheses)**:
Every positive integer solution `(u_3, u_1)` lies on `pellSeq3`. -/
theorem pellSeq3_complete :
    ∀ u1 u3 : ℕ, 1 ≤ u1 → 1 ≤ u3 → u3 ^ 2 + 2 = 3 * u1 ^ 2 →
      ∃ m : ℕ, pellSeq3 m = (u3, u1) := by
  intro u1
  induction u1 using Nat.strong_induction_on with
  | ind u1 ih =>
    intro u3 hu1 hu3 heq
    by_cases hle1 : u1 ≤ 1
    · have hu1_1 : u1 = 1 := by omega
      subst hu1_1
      have hu3_1 : u3 = 1 := by nlinarith
      subst hu3_1; exact ⟨0, rfl⟩
    · have hu1_ge2 : 2 ≤ u1 := by omega
      have h_lt1 : u3 < 2 * u1 := by nlinarith
      have h_lt2 : 3 * u1 < 2 * u3 := by nlinarith
      have h_u1_lt_u3 : u1 < u3 := by nlinarith
      set u3' : ℕ := 2 * u3 - 3 * u1
      set u1' : ℕ := 2 * u1 - u3
      have hu3'_pos : 1 ≤ u3' := by omega
      have hu1'_pos : 1 ≤ u1' := by omega
      have hu1'_lt : u1' < u1 := by omega
      have heq' : u3' ^ 2 + 2 = 3 * u1' ^ 2 := by
        dsimp only [u3', u1']
        zify [h_lt1.le, h_lt2.le] at heq ⊢
        linear_combination heq
      obtain ⟨m, hm⟩ := ih u1' hu1'_lt u3' hu1'_pos hu3'_pos heq'
      refine ⟨m + 1, ?_⟩
      simp only [pellSeq3, natIterPair] at hm ⊢
      rw [hm, pellStep3]
      ext <;> dsimp <;> omega

private lemma j4_eq4_small :
    ∀ u1 : ℕ, 1 ≤ u1 → u1 ≤ 7 → ∀ u7 : ℕ, u7 ≤ 20 → u7 ^ 2 + 6 = 7 * u1 ^ 2 →
      (u7 = 1 ∧ u1 = 1) ∨ (u7 = 13 ∧ u1 = 5) := by
  decide

/-- **Complete Classification of `u_7^2 + 6 = 7 u_1^2` (`0` hypotheses)**:
Every positive integer solution `(u_7, u_1)` lies on `pellSeq4A` or `pellSeq4B` (`n ≥ 1`). -/
theorem pellSeq4_complete :
    ∀ u1 u7 : ℕ, 1 ≤ u1 → 1 ≤ u7 → u7 ^ 2 + 6 = 7 * u1 ^ 2 →
      (∃ n : ℕ, pellSeq4A n = (u7, u1)) ∨
      (∃ n : ℕ, 1 ≤ n ∧ pellSeq4B n = ((u7 : ℤ), u1)) := by
  intro u1
  induction u1 using Nat.strong_induction_on with
  | ind u1 ih =>
    intro u7 hu1 hu7 heq
    by_cases hle7 : u1 ≤ 7
    · have hu7_le : u7 ≤ 20 := by nlinarith
      rcases j4_eq4_small u1 hu1 hle7 u7 hu7_le heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr ⟨1, by decide, rfl⟩
    · have hu1_ge8 : 8 ≤ u1 := by omega
      have h_lt1 : 3 * u7 < 8 * u1 := by nlinarith
      have h_lt2 : 21 * u1 < 8 * u7 := by nlinarith
      have h_dec : 7 * u1 < 3 * u7 := by nlinarith
      set u7' : ℕ := 8 * u7 - 21 * u1
      set u1' : ℕ := 8 * u1 - 3 * u7
      have hu7'_pos : 1 ≤ u7' := by omega
      have hu1'_pos : 1 ≤ u1' := by omega
      have hu1'_lt : u1' < u1 := by omega
      have heq' : u7' ^ 2 + 6 = 7 * u1' ^ 2 := by
        dsimp only [u7', u1']
        zify [h_lt1.le, h_lt2.le] at heq ⊢
        linear_combination heq
      rcases ih u1' hu1'_lt u7' hu1'_pos hu7'_pos heq' with ⟨n, hn⟩ | ⟨n, hn_pos, hn⟩
      · refine Or.inl ⟨n + 1, ?_⟩
        simp only [pellSeq4A, natIterPair] at hn ⊢
        rw [hn, pellStep4]
        ext <;> dsimp <;> omega
      · rcases n with _ | k
        · omega
        · refine Or.inr ⟨k + 2, by omega, ?_⟩
          simp only [pellSeq4B] at hn ⊢
          have hk1 : (natIterPair pellStep4 13 5 k).1 = u7' := by
            have := congr_arg Prod.fst hn; dsimp at this; exact_mod_cast this
          have hk2 : (natIterPair pellStep4 13 5 k).2 = u1' := by
            have := congr_arg Prod.snd hn; dsimp at this; exact this
          simp only [natIterPair, hk1, hk2, pellStep4]
          ext <;> dsimp <;> omega

private lemma j4_eq5_small :
    ∀ u2 : ℕ, 1 ≤ u2 → u2 ≤ 2 → ∀ X : ℕ, X ≤ 5 → X ^ 2 + 2 = 6 * u2 ^ 2 →
      X = 2 ∧ u2 = 1 := by
  decide

/-- **Complete Classification of `X^2 + 2 = 6 u_2^2` (`0` hypotheses)**:
Every positive integer solution `(X, u_2)` lies on `pellSeq5`. -/
theorem pellSeq5_complete :
    ∀ u2 X : ℕ, 1 ≤ u2 → 1 ≤ X → X ^ 2 + 2 = 6 * u2 ^ 2 →
      ∃ m : ℕ, pellSeq5 m = (X, u2) := by
  intro u2
  induction u2 using Nat.strong_induction_on with
  | ind u2 ih =>
    intro X hu2 hX heq
    by_cases hle2 : u2 ≤ 2
    · have hX_le : X ≤ 5 := by nlinarith
      rcases j4_eq5_small u2 hu2 hle2 X hX_le heq with ⟨rfl, rfl⟩
      exact ⟨0, rfl⟩
    · have hu2_ge3 : 3 ≤ u2 := by omega
      have h_lt1 : 2 * X < 5 * u2 := by nlinarith
      have h_lt2 : 12 * u2 < 5 * X := by nlinarith
      have h_dec : 4 * u2 < 2 * X := by nlinarith
      set X' : ℕ := 5 * X - 12 * u2
      set u2' : ℕ := 5 * u2 - 2 * X
      have hX'_pos : 1 ≤ X' := by omega
      have hu2'_pos : 1 ≤ u2' := by omega
      have hu2'_lt : u2' < u2 := by omega
      have heq' : X' ^ 2 + 2 = 6 * u2' ^ 2 := by
        dsimp only [X', u2']
        zify [h_lt1.le, h_lt2.le] at heq ⊢
        linear_combination heq
      obtain ⟨m, hm⟩ := ih u2' hu2'_lt X' hu2'_pos hX'_pos heq'
      refine ⟨m + 1, ?_⟩
      simp only [pellSeq5, natIterPair] at hm ⊢
      rw [hm, pellStep5]
      ext <;> dsimp <;> omega

private lemma j4_eq6_small :
    ∀ u2 : ℕ, 1 ≤ u2 → u2 ≤ 12 → ∀ Y : ℕ, Y ≤ 45 → Y ^ 2 + 10 = 14 * u2 ^ 2 →
      (Y = 2 ∧ u2 = 1) ∨ (Y = 26 ∧ u2 = 7) := by
  decide

/-- **Complete Classification of `Y^2 + 10 = 14 u_2^2` (`0` hypotheses)**:
Every positive integer solution `(Y, u_2)` lies on `pellSeq6A` or `pellSeq6B` (`n ≥ 1`). -/
theorem pellSeq6_complete :
    ∀ u2 Y : ℕ, 1 ≤ u2 → 1 ≤ Y → Y ^ 2 + 10 = 14 * u2 ^ 2 →
      (∃ n : ℕ, pellSeq6A n = (Y, u2)) ∨
      (∃ n : ℕ, 1 ≤ n ∧ pellSeq6B n = ((Y : ℤ), u2)) := by
  intro u2
  induction u2 using Nat.strong_induction_on with
  | ind u2 ih =>
    intro Y hu2 hY heq
    by_cases hle12 : u2 ≤ 12
    · have hY_le : Y ≤ 45 := by nlinarith
      rcases j4_eq6_small u2 hu2 hle12 Y hY_le heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr ⟨1, by decide, rfl⟩
    · have hu2_ge13 : 13 ≤ u2 := by omega
      have h_lt1 : 4 * Y < 15 * u2 := by nlinarith
      have h_lt2 : 56 * u2 < 15 * Y := by nlinarith
      have h_dec : 14 * u2 < 4 * Y := by nlinarith
      set Y' : ℕ := 15 * Y - 56 * u2
      set u2' : ℕ := 15 * u2 - 4 * Y
      have hY'_pos : 1 ≤ Y' := by omega
      have hu2'_pos : 1 ≤ u2' := by omega
      have hu2'_lt : u2' < u2 := by omega
      have heq' : Y' ^ 2 + 10 = 14 * u2' ^ 2 := by
        dsimp only [Y', u2']
        zify [h_lt1.le, h_lt2.le] at heq ⊢
        linear_combination heq
      rcases ih u2' hu2'_lt Y' hu2'_pos hY'_pos heq' with ⟨n, hn⟩ | ⟨n, hn_pos, hn⟩
      · refine Or.inl ⟨n + 1, ?_⟩
        simp only [pellSeq6A, natIterPair] at hn ⊢
        rw [hn, pellStep6]
        ext <;> dsimp <;> omega
      · rcases n with _ | k
        · omega
        · refine Or.inr ⟨k + 2, by omega, ?_⟩
          simp only [pellSeq6B] at hn ⊢
          have hk1 : (natIterPair pellStep6 26 7 k).1 = Y' := by
            have := congr_arg Prod.fst hn; dsimp at this; exact_mod_cast this
          have hk2 : (natIterPair pellStep6 26 7 k).2 = u2' := by
            have := congr_arg Prod.snd hn; dsimp at this; exact this
          simp only [natIterPair, hk1, hk2, pellStep6]
          ext <;> dsimp <;> omega

private lemma unpack_inSc_nat {c : ℤ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) (h : inSc c (1, k)) :
    ∃ u : ℕ, 2 ≤ u ∧ (u : ℤ) ^ 2 = (k : ℤ) * c + 1 := by
  unfold inSc at h
  dsimp only at h
  rw [isSquare_int_iff_nat_sq] at h
  rcases h with ⟨u, hu⟩
  push_cast at hu
  have hk_z : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hu2_ge : (2 : ℤ) ≤ (u : ℤ) ^ 2 := by nlinarith
  have hu_ge : (2 : ℤ) ≤ (u : ℤ) := by nlinarith
  exact ⟨u, by exact_mod_cast hu_ge, by linarith⟩

/-- **Complete 6-Orbit Parametrization of `isPellTripleInSc` (`0` hypotheses!)**:
Every positive integer `c > 0` satisfying one of the four simultaneous Pell systems
`P_1, P_2, P_3, P_4` corresponds to indices `m ≥ 1, n ≥ 1` on one of the `6` explicit Pell
recurrence orbits `r : PellOrbit` with `pellOrbitU1 r m = pellOrbitU2 r n ≥ 2` and
`c = pellOrbitShiftC r m`. -/
theorem exists_pellOrbit_of_isPellTripleInSc {c : ℤ} (hc : 0 < c)
    (hPell : isPellTripleInSc c) :
    ∃ (r : PellOrbit) (m n : ℕ),
      1 ≤ m ∧ 1 ≤ n ∧
      pellOrbitU1 r m = pellOrbitU2 r n ∧
      2 ≤ pellOrbitU1 r m ∧
      c = pellOrbitShiftC r m := by
  rcases hPell with ⟨h1, h2, h5⟩ | ⟨h1, h3, h5⟩ | ⟨h1, h3, h7⟩ | ⟨h2, h3, h7⟩
  · -- P_1: (1, 1), (1, 2), (1, 5) -> .P1
    obtain ⟨u1, hu1_ge2, hu1⟩ := unpack_inSc_nat hc (by decide) h1
    obtain ⟨u2, hu2_ge2, hu2⟩ := unpack_inSc_nat hc (by decide) h2
    obtain ⟨u5, hu5_ge2, hu5⟩ := unpack_inSc_nat hc (by decide) h5
    have heq1 : u2 ^ 2 + 1 = 2 * u1 ^ 2 := by
      exact_mod_cast (show (u2 : ℤ) ^ 2 + 1 = 2 * (u1 : ℤ) ^ 2 by push_cast at hu1 hu2; linarith)
    have heq2 : u5 ^ 2 + 4 = 5 * u1 ^ 2 := by
      exact_mod_cast (show (u5 : ℤ) ^ 2 + 4 = 5 * (u1 : ℤ) ^ 2 by push_cast at hu1 hu5; linarith)
    obtain ⟨m, hm⟩ := pellSeq1_complete u1 u2 (by omega) (by omega) heq1
    obtain ⟨n, hn⟩ := pellSeq2_complete u1 u5 (by omega) (by omega) heq2
    have hm_u1 : pellOrbitU1 .P1 m = u1 := by dsimp only [pellOrbitU1]; rw [hm]
    have hn_u1 : pellOrbitU2 .P1 n = u1 := by dsimp only [pellOrbitU2]; rw [hn]
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · rw [pellOrbitU1_zero] at hm_u1; omega
      · exact h
    have hn_pos : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · rw [pellOrbitU2_zero] at hn_u1; omega
      · exact h
    exact ⟨.P1, m, n, hm_pos, hn_pos, hm_u1.trans hn_u1.symm, by omega, by
      dsimp only [pellOrbitShiftC]; rw [hm]; push_cast at hu1; linarith⟩
  · -- P_2: (1, 1), (1, 3), (1, 5) -> .P2
    obtain ⟨u1, hu1_ge2, hu1⟩ := unpack_inSc_nat hc (by decide) h1
    obtain ⟨u3, hu3_ge2, hu3⟩ := unpack_inSc_nat hc (by decide) h3
    obtain ⟨u5, hu5_ge2, hu5⟩ := unpack_inSc_nat hc (by decide) h5
    have heq3 : u3 ^ 2 + 2 = 3 * u1 ^ 2 := by
      exact_mod_cast (show (u3 : ℤ) ^ 2 + 2 = 3 * (u1 : ℤ) ^ 2 by push_cast at hu1 hu3; linarith)
    have heq2 : u5 ^ 2 + 4 = 5 * u1 ^ 2 := by
      exact_mod_cast (show (u5 : ℤ) ^ 2 + 4 = 5 * (u1 : ℤ) ^ 2 by push_cast at hu1 hu5; linarith)
    obtain ⟨m, hm⟩ := pellSeq3_complete u1 u3 (by omega) (by omega) heq3
    obtain ⟨n, hn⟩ := pellSeq2_complete u1 u5 (by omega) (by omega) heq2
    have hm_u1 : pellOrbitU1 .P2 m = u1 := by dsimp only [pellOrbitU1]; rw [hm]
    have hn_u1 : pellOrbitU2 .P2 n = u1 := by dsimp only [pellOrbitU2]; rw [hn]
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · rw [pellOrbitU1_zero] at hm_u1; omega
      · exact h
    have hn_pos : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · rw [pellOrbitU2_zero] at hn_u1; omega
      · exact h
    exact ⟨.P2, m, n, hm_pos, hn_pos, hm_u1.trans hn_u1.symm, by omega, by
      dsimp only [pellOrbitShiftC]; rw [hm]; push_cast at hu1; linarith⟩
  · -- P_3: (1, 1), (1, 3), (1, 7) -> .P3A or .P3B
    obtain ⟨u1, hu1_ge2, hu1⟩ := unpack_inSc_nat hc (by decide) h1
    obtain ⟨u3, hu3_ge2, hu3⟩ := unpack_inSc_nat hc (by decide) h3
    obtain ⟨u7, hu7_ge2, hu7⟩ := unpack_inSc_nat hc (by decide) h7
    have heq3 : u3 ^ 2 + 2 = 3 * u1 ^ 2 := by
      exact_mod_cast (show (u3 : ℤ) ^ 2 + 2 = 3 * (u1 : ℤ) ^ 2 by push_cast at hu1 hu3; linarith)
    have heq4 : u7 ^ 2 + 6 = 7 * u1 ^ 2 := by
      exact_mod_cast (show (u7 : ℤ) ^ 2 + 6 = 7 * (u1 : ℤ) ^ 2 by push_cast at hu1 hu7; linarith)
    obtain ⟨m, hm⟩ := pellSeq3_complete u1 u3 (by omega) (by omega) heq3
    rcases pellSeq4_complete u1 u7 (by omega) (by omega) heq4 with ⟨n, hn⟩ | ⟨n, hn_pos, hn⟩
    · have hm_u1 : pellOrbitU1 .P3A m = u1 := by dsimp only [pellOrbitU1]; rw [hm]
      have hn_u1 : pellOrbitU2 .P3A n = u1 := by dsimp only [pellOrbitU2]; rw [hn]
      have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · rw [pellOrbitU1_zero] at hm_u1; omega
        · exact h
      have hn_pos : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with rfl | h
        · rw [pellOrbitU2_zero] at hn_u1; omega
        · exact h
      exact ⟨.P3A, m, n, hm_pos, hn_pos, hm_u1.trans hn_u1.symm, by omega, by
        dsimp only [pellOrbitShiftC]; rw [hm]; push_cast at hu1; linarith⟩
    · have hm_u1 : pellOrbitU1 .P3B m = u1 := by dsimp only [pellOrbitU1]; rw [hm]
      have hn_u1 : pellOrbitU2 .P3B n = u1 := by dsimp only [pellOrbitU2]; rw [hn]
      have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · rw [pellOrbitU1_zero] at hm_u1; omega
        · exact h
      exact ⟨.P3B, m, n, hm_pos, hn_pos, hm_u1.trans hn_u1.symm, by omega, by
        dsimp only [pellOrbitShiftC]; rw [hm]; push_cast at hu1; linarith⟩
  · -- P_4: (1, 2), (1, 3), (1, 7) -> .P4A or .P4B
    obtain ⟨u2, hu2_ge2, hu2⟩ := unpack_inSc_nat hc (by decide) h2
    obtain ⟨u3, hu3_ge2, hu3⟩ := unpack_inSc_nat hc (by decide) h3
    obtain ⟨u7, hu7_ge2, hu7⟩ := unpack_inSc_nat hc (by decide) h7
    have heq5 : (2 * u3) ^ 2 + 2 = 6 * u2 ^ 2 := by
      exact_mod_cast (show (2 * (u3 : ℤ)) ^ 2 + 2 = 6 * (u2 : ℤ) ^ 2 by push_cast at hu2 hu3; linarith)
    have heq6 : (2 * u7) ^ 2 + 10 = 14 * u2 ^ 2 := by
      exact_mod_cast (show (2 * (u7 : ℤ)) ^ 2 + 10 = 14 * (u2 : ℤ) ^ 2 by push_cast at hu2 hu7; linarith)
    obtain ⟨m, hm⟩ := pellSeq5_complete u2 (2 * u3) (by omega) (by omega) heq5
    rcases pellSeq6_complete u2 (2 * u7) (by omega) (by omega) heq6 with ⟨n, hn⟩ | ⟨n, hn_pos, hn⟩
    · have hm_u2 : pellOrbitU1 .P4A m = u2 := by dsimp only [pellOrbitU1]; rw [hm]
      have hn_u2 : pellOrbitU2 .P4A n = u2 := by dsimp only [pellOrbitU2]; rw [hn]
      have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · rw [pellOrbitU1_zero] at hm_u2; omega
        · exact h
      have hn_pos : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with rfl | h
        · rw [pellOrbitU2_zero] at hn_u2; omega
        · exact h
      exact ⟨.P4A, m, n, hm_pos, hn_pos, hm_u2.trans hn_u2.symm, by omega, by
        dsimp only [pellOrbitShiftC]; rw [hm]; dsimp; push_cast at hu2; omega⟩
    · have hm_u2 : pellOrbitU1 .P4B m = u2 := by dsimp only [pellOrbitU1]; rw [hm]
      have hn_u2 : pellOrbitU2 .P4B n = u2 := by dsimp only [pellOrbitU2]; rw [hn]
      have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · rw [pellOrbitU1_zero] at hm_u2; omega
        · exact h
      exact ⟨.P4B, m, n, hm_pos, hn_pos, hm_u2.trans hn_u2.symm, by omega, by
        dsimp only [pellOrbitShiftC]; rw [hm]; dsimp; push_cast at hu2; omega⟩

/-! ### Part 4B: Kernel-Certified Exhaustion for `1 ≤ m ≤ 22` Across All 6 Orbits -/

private def optLt : Option ℕ → Option ℕ → Prop
  | some a, some b => a < b
  | _, _ => False

private instance (x y : Option ℕ) : Decidable (optLt x y) := by
  cases x <;> cases y <;> simp only [optLt] <;> infer_instance

private lemma all_six_pell_le_22_kernel_cert :
    (optLt (buildSeq pellStep1 22 1 1).getLast? (buildSeq pellStep2 45 1 1).getLast? ∧
     ∀ u ∈ buildSeq pellStep1 22 1 1, 2 ≤ u → u ∈ buildSeq pellStep2 45 1 1 → u = 5) ∧
    (optLt (buildSeq pellStep3 22 1 1).getLast? (buildSeq pellStep2 45 1 1).getLast? ∧
     ∀ u ∈ buildSeq pellStep3 22 1 1, 2 ≤ u → u ∈ buildSeq pellStep2 45 1 1 → False) ∧
    (optLt (buildSeq pellStep3 22 1 1).getLast? (buildSeq pellStep4 45 1 1).getLast? ∧
     ∀ u ∈ buildSeq pellStep3 22 1 1, 2 ≤ u → u ∈ buildSeq pellStep4 45 1 1 → u = 11) ∧
    (optLt (buildSeq pellStep3 22 1 1).getLast? (buildSeq pellStep4 44 13 5).getLast? ∧
     ∀ u ∈ buildSeq pellStep3 22 1 1, 2 ≤ u → u ∈ buildSeq pellStep4 44 13 5 → False) ∧
    (optLt (buildSeq pellStep5 22 2 1).getLast? (buildSeq pellStep6 45 2 1).getLast? ∧
     ∀ u ∈ buildSeq pellStep5 22 2 1, 2 ≤ u → u ∈ buildSeq pellStep6 45 2 1 → False) ∧
    (optLt (buildSeq pellStep5 22 2 1).getLast? (buildSeq pellStep6 44 26 7).getLast? ∧
     ∀ u ∈ buildSeq pellStep5 22 2 1, 2 ≤ u → u ∈ buildSeq pellStep6 44 26 7 → False) := by
  decide

/-- **Kernel-Certified Small-Index Theorem (`1 ≤ m ≤ 22 → c ∈ {24, 120}`)**:
On all `6` Pell orbits `r : PellOrbit`, any positive intersection `pellOrbitU1 r m = pellOrbitU2 r n`
with `1 ≤ m ≤ 22` and `1 ≤ n` yields `pellOrbitShiftC r m = 24 ∨ pellOrbitShiftC r m = 120`. -/
theorem pellOrbit_le_22_eq_24_or_120 {r : PellOrbit} {m n : ℕ}
    (hm_pos : 1 ≤ m) (hm_le : m ≤ 22) (hn_pos : 1 ≤ n)
    (heq : pellOrbitU1 r m = pellOrbitU2 r n) :
    pellOrbitShiftC r m = 24 ∨ pellOrbitShiftC r m = 120 := by
  have hu_ge2 : 2 ≤ pellOrbitU1 r m := by
    have hlt := pellOrbitU1_strictMono r (show 0 < m by omega)
    rw [pellOrbitU1_zero] at hlt; omega
  have h1_le_22 : pellOrbitU1 r m ≤ pellOrbitU1 r 22 :=
    (pellOrbitU1_strictMono r).monotone hm_le
  obtain ⟨⟨h0_lt, h0_mem⟩, ⟨h1_lt, h1_mem⟩, ⟨h2_lt, h2_mem⟩,
          ⟨h3_lt, h3_mem⟩, ⟨h4_lt, h4_mem⟩, ⟨h5_lt, h5_mem⟩⟩ := all_six_pell_le_22_kernel_cert
  rw [buildSeq_getLast?_eq, buildSeq_getLast?_eq] at h0_lt h1_lt h2_lt h3_lt h4_lt h5_lt
  dsimp only [optLt] at h0_lt h1_lt h2_lt h3_lt h4_lt h5_lt
  have hmono2 := pellOrbitU2_strictMono r
  cases r
  · -- .P1
    have hn_le : n ≤ 45 := by
      by_contra hgt
      have hge := hmono2.monotone (show 45 ≤ n by omega)
      dsimp only [pellOrbitU1, pellSeq1] at h1_le_22 heq
      dsimp only [pellOrbitU2, pellSeq2] at hge heq
      omega
    have hm_in : (pellSeq1 m).2 ∈ buildSeq pellStep1 22 1 1 :=
      mem_buildSeq_of_le pellStep1 1 1 hm_le
    have hn_in : (pellSeq1 m).2 ∈ buildSeq pellStep2 45 1 1 := by
      dsimp only [pellOrbitU1, pellOrbitU2] at heq
      rw [heq]; exact mem_buildSeq_of_le pellStep2 1 1 hn_le
    dsimp only [pellOrbitU1] at hu_ge2
    have hu5 : (pellSeq1 m).2 = 5 := h0_mem _ hm_in hu_ge2 hn_in
    left; dsimp only [pellOrbitShiftC]; rw [hu5]; norm_num
  · -- .P2
    have hn_le : n ≤ 45 := by
      by_contra hgt
      have hge := hmono2.monotone (show 45 ≤ n by omega)
      dsimp only [pellOrbitU1, pellSeq3] at h1_le_22 heq
      dsimp only [pellOrbitU2, pellSeq2] at hge heq
      omega
    have hm_in : (pellSeq3 m).2 ∈ buildSeq pellStep3 22 1 1 :=
      mem_buildSeq_of_le pellStep3 1 1 hm_le
    have hn_in : (pellSeq3 m).2 ∈ buildSeq pellStep2 45 1 1 := by
      dsimp only [pellOrbitU1, pellOrbitU2] at heq
      rw [heq]; exact mem_buildSeq_of_le pellStep2 1 1 hn_le
    dsimp only [pellOrbitU1] at hu_ge2
    exact False.elim (h1_mem _ hm_in hu_ge2 hn_in)
  · -- .P3A
    have hn_le : n ≤ 45 := by
      by_contra hgt
      have hge := hmono2.monotone (show 45 ≤ n by omega)
      dsimp only [pellOrbitU1, pellSeq3] at h1_le_22 heq
      dsimp only [pellOrbitU2, pellSeq4A] at hge heq
      omega
    have hm_in : (pellSeq3 m).2 ∈ buildSeq pellStep3 22 1 1 :=
      mem_buildSeq_of_le pellStep3 1 1 hm_le
    have hn_in : (pellSeq3 m).2 ∈ buildSeq pellStep4 45 1 1 := by
      dsimp only [pellOrbitU1, pellOrbitU2] at heq
      rw [heq]; exact mem_buildSeq_of_le pellStep4 1 1 hn_le
    dsimp only [pellOrbitU1] at hu_ge2
    have hu11 : (pellSeq3 m).2 = 11 := h2_mem _ hm_in hu_ge2 hn_in
    right; dsimp only [pellOrbitShiftC]; rw [hu11]; norm_num
  · -- .P3B
    rcases n with _ | k
    · omega
    · have hk_le : k ≤ 44 := by
        by_contra hgt
        have hge := hmono2.monotone (show 45 ≤ k + 1 by omega)
        dsimp only [pellOrbitU1, pellSeq3] at h1_le_22 heq
        dsimp only [pellOrbitU2, pellSeq4B] at hge heq
        omega
      have hm_in : (pellSeq3 m).2 ∈ buildSeq pellStep3 22 1 1 :=
        mem_buildSeq_of_le pellStep3 1 1 hm_le
      have hn_in : (pellSeq3 m).2 ∈ buildSeq pellStep4 44 13 5 := by
        dsimp only [pellOrbitU1, pellOrbitU2, pellSeq4B] at heq
        rw [heq]; exact mem_buildSeq_of_le pellStep4 13 5 hk_le
      dsimp only [pellOrbitU1] at hu_ge2
      exact False.elim (h3_mem _ hm_in hu_ge2 hn_in)
  · -- .P4A
    have hn_le : n ≤ 45 := by
      by_contra hgt
      have hge := hmono2.monotone (show 45 ≤ n by omega)
      dsimp only [pellOrbitU1, pellSeq5] at h1_le_22 heq
      dsimp only [pellOrbitU2, pellSeq6A] at hge heq
      omega
    have hm_in : (pellSeq5 m).2 ∈ buildSeq pellStep5 22 2 1 :=
      mem_buildSeq_of_le pellStep5 2 1 hm_le
    have hn_in : (pellSeq5 m).2 ∈ buildSeq pellStep6 45 2 1 := by
      dsimp only [pellOrbitU1, pellOrbitU2] at heq
      rw [heq]; exact mem_buildSeq_of_le pellStep6 2 1 hn_le
    dsimp only [pellOrbitU1] at hu_ge2
    exact False.elim (h4_mem _ hm_in hu_ge2 hn_in)
  · -- .P4B
    rcases n with _ | k
    · omega
    · have hk_le : k ≤ 44 := by
        by_contra hgt
        have hge := hmono2.monotone (show 45 ≤ k + 1 by omega)
        dsimp only [pellOrbitU1, pellSeq5] at h1_le_22 heq
        dsimp only [pellOrbitU2, pellSeq6B] at hge heq
        omega
      have hm_in : (pellSeq5 m).2 ∈ buildSeq pellStep5 22 2 1 :=
        mem_buildSeq_of_le pellStep5 2 1 hm_le
      have hn_in : (pellSeq5 m).2 ∈ buildSeq pellStep6 44 26 7 := by
        dsimp only [pellOrbitU1, pellOrbitU2, pellSeq6B] at heq
        rw [heq]; exact mem_buildSeq_of_le pellStep6 26 7 hk_le
      dsimp only [pellOrbitU1] at hu_ge2
      exact False.elim (h5_mem _ hm_in hu_ge2 hn_in)

/-! ### Part 4C: Exact Real Algebraic Closed Forms, Non-Vanishing, & Linear-Form Decay -/

/-- Fundamental unit `α_r > 3.73` of the first Pell equation on orbit `r : PellOrbit`. -/
noncomputable def pellAlpha : PellOrbit → ℝ
  | .P1 => 3 + 2 * Real.sqrt 2
  | .P2 => 2 + Real.sqrt 3
  | .P3A => 2 + Real.sqrt 3
  | .P3B => 2 + Real.sqrt 3
  | .P4A => 5 + 2 * Real.sqrt 6
  | .P4B => 5 + 2 * Real.sqrt 6

/-- Fundamental unit `β_r > 2.61` of the second Pell equation on orbit `r : PellOrbit`. -/
noncomputable def pellBeta : PellOrbit → ℝ
  | .P1 => (3 + Real.sqrt 5) / 2
  | .P2 => (3 + Real.sqrt 5) / 2
  | .P3A => 8 + 3 * Real.sqrt 7
  | .P3B => 8 + 3 * Real.sqrt 7
  | .P4A => 15 + 4 * Real.sqrt 14
  | .P4B => 15 + 4 * Real.sqrt 14

/-- Leading algebraic coefficient `C_{1,r} > 1/2` of `(pellOrbitU1 r m : ℝ)`. -/
noncomputable def pellC1 : PellOrbit → ℝ
  | .P1 => (Real.sqrt 2 + 1) / (2 * Real.sqrt 2)
  | .P2 => (Real.sqrt 3 + 1) / (2 * Real.sqrt 3)
  | .P3A => (Real.sqrt 3 + 1) / (2 * Real.sqrt 3)
  | .P3B => (Real.sqrt 3 + 1) / (2 * Real.sqrt 3)
  | .P4A => (Real.sqrt 6 + 2) / (2 * Real.sqrt 6)
  | .P4B => (Real.sqrt 6 + 2) / (2 * Real.sqrt 6)

/-- Conjugate algebraic coefficient `C'_{1,r} > 0` of `(pellOrbitU1 r m : ℝ)`. -/
noncomputable def pellC1Conj : PellOrbit → ℝ
  | .P1 => (Real.sqrt 2 - 1) / (2 * Real.sqrt 2)
  | .P2 => (Real.sqrt 3 - 1) / (2 * Real.sqrt 3)
  | .P3A => (Real.sqrt 3 - 1) / (2 * Real.sqrt 3)
  | .P3B => (Real.sqrt 3 - 1) / (2 * Real.sqrt 3)
  | .P4A => (Real.sqrt 6 - 2) / (2 * Real.sqrt 6)
  | .P4B => (Real.sqrt 6 - 2) / (2 * Real.sqrt 6)

/-- Leading algebraic coefficient `C_{2,r} > 0` of `(pellOrbitU2 r n : ℝ)`. -/
noncomputable def pellC2 : PellOrbit → ℝ
  | .P1 => (Real.sqrt 5 + 1) / (2 * Real.sqrt 5)
  | .P2 => (Real.sqrt 5 + 1) / (2 * Real.sqrt 5)
  | .P3A => (Real.sqrt 7 + 1) / (2 * Real.sqrt 7)
  | .P3B => (Real.sqrt 7 - 1) / (2 * Real.sqrt 7)
  | .P4A => (Real.sqrt 14 + 2) / (2 * Real.sqrt 14)
  | .P4B => (Real.sqrt 14 - 2) / (2 * Real.sqrt 14)

/-- Conjugate algebraic coefficient `C'_{2,r} > 0` of `(pellOrbitU2 r n : ℝ)`. -/
noncomputable def pellC2Conj : PellOrbit → ℝ
  | .P1 => (Real.sqrt 5 - 1) / (2 * Real.sqrt 5)
  | .P2 => (Real.sqrt 5 - 1) / (2 * Real.sqrt 5)
  | .P3A => (Real.sqrt 7 - 1) / (2 * Real.sqrt 7)
  | .P3B => (Real.sqrt 7 + 1) / (2 * Real.sqrt 7)
  | .P4A => (Real.sqrt 14 - 2) / (2 * Real.sqrt 14)
  | .P4B => (Real.sqrt 14 + 2) / (2 * Real.sqrt 14)

/-- Third algebraic argument `γ_r = C_{1,r} / C_{2,r} > 1` in the 3-logarithm linear form on
orbit `r : PellOrbit`. -/
noncomputable def pellGamma (r : PellOrbit) : ℝ := pellC1 r / pellC2 r

/-- Logarithmic slope `κ_r = log α_r / log β_r` for Baker–Davenport reduction on orbit `r`. -/
noncomputable def pellKappa (r : PellOrbit) : ℝ :=
  Real.log (pellAlpha r) / Real.log (pellBeta r)

/-- Logarithmic shift `μ_r = log γ_r / log β_r` for Baker–Davenport reduction on orbit `r`. -/
noncomputable def pellMu (r : PellOrbit) : ℝ :=
  Real.log (pellGamma r) / Real.log (pellBeta r)

/-- Exponential decay base `B_r = α_r^2 > 13.928` on orbit `r : PellOrbit`. -/
noncomputable def pellBaseB (r : PellOrbit) : ℝ := (pellAlpha r) ^ 2

/-- Homogeneous-plus-inhomogeneous linear form in 3 algebraic logarithms
`Λ_r(m, n) = m log α_r - n log β_r + log γ_r`. -/
noncomputable def pellLinearFormLog (r : PellOrbit) (m n : ℕ) : ℝ :=
  (m : ℝ) * Real.log (pellAlpha r) - (n : ℝ) * Real.log (pellBeta r) + Real.log (pellGamma r)

private lemma sqrt_gt_int {d : ℝ} {k : ℝ} (hk : 0 ≤ k) (h : k ^ 2 < d) :
    k < Real.sqrt d := by
  have hd : 0 ≤ d := le_trans (sq_nonneg k) h.le
  nlinarith [Real.sqrt_nonneg d, Real.sq_sqrt hd]

private lemma natIterPair_pell_closed {a b d x0 y0 : ℕ} (hd : 1 ≤ d)
    (hunit_nat : a ^ 2 = d * b ^ 2 + 1) (m : ℕ) :
    let p := natIterPair (fun x y => (a * x + d * b * y, b * x + a * y)) x0 y0 m
    let s := Real.sqrt (d : ℝ)
    let eps := (a : ℝ) + (b : ℝ) * s
    (p.2 : ℝ) =
      (((y0 : ℝ) * s + (x0 : ℝ)) / (2 * s)) * eps ^ m +
      (((y0 : ℝ) * s - (x0 : ℝ)) / (2 * s)) * (eps ^ m)⁻¹ := by
  set s : ℝ := Real.sqrt (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs2 : s ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
  have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
  set eps : ℝ := (a : ℝ) + (b : ℝ) * s
  set eps' : ℝ := (a : ℝ) - (b : ℝ) * s
  have hunit_r : (a : ℝ) ^ 2 = (d : ℝ) * (b : ℝ) ^ 2 + 1 := by exact_mod_cast hunit_nat
  have heps_mul : eps * eps' = 1 := by
    dsimp only [eps, eps']
    linear_combination hunit_r - (b : ℝ) ^ 2 * hs2
  have hpair :
      ((natIterPair (fun x y => (a * x + d * b * y, b * x + a * y)) x0 y0 m).1 : ℝ) +
        ((natIterPair (fun x y => (a * x + d * b * y, b * x + a * y)) x0 y0 m).2 : ℝ) * s =
        ((x0 : ℝ) + (y0 : ℝ) * s) * eps ^ m ∧
      ((natIterPair (fun x y => (a * x + d * b * y, b * x + a * y)) x0 y0 m).1 : ℝ) -
        ((natIterPair (fun x y => (a * x + d * b * y, b * x + a * y)) x0 y0 m).2 : ℝ) * s =
        ((x0 : ℝ) - (y0 : ℝ) * s) * eps' ^ m := by
    induction m with
    | zero => simp [natIterPair]
    | succ m ih =>
      set pm := natIterPair (fun x y => (a * x + d * b * y, b * x + a * y)) x0 y0 m
      change (((a * pm.1 + d * b * pm.2 : ℕ) : ℝ) + ((b * pm.1 + a * pm.2 : ℕ) : ℝ) * s =
          ((x0 : ℝ) + (y0 : ℝ) * s) * eps ^ (m + 1)) ∧
        (((a * pm.1 + d * b * pm.2 : ℕ) : ℝ) - ((b * pm.1 + a * pm.2 : ℕ) : ℝ) * s =
          ((x0 : ℝ) - (y0 : ℝ) * s) * eps' ^ (m + 1))
      push_cast
      rw [pow_succ, pow_succ]
      dsimp only [eps, eps'] at ih ⊢
      constructor
      · linear_combination ((a : ℝ) + (b : ℝ) * s) * ih.1 - (b : ℝ) * (pm.2 : ℝ) * hs2
      · linear_combination ((a : ℝ) - (b : ℝ) * s) * ih.2 - (b : ℝ) * (pm.2 : ℝ) * hs2
  have heps_inv : eps' ^ m = (eps ^ m)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← mul_pow, heps_mul, one_pow]
  have h2s_ne : (2 : ℝ) * s ≠ 0 := mul_ne_zero two_ne_zero hs_ne
  refine mul_left_cancel₀ h2s_ne ?_
  rw [← heps_inv]
  have hcancel1 : (2 * s) * ((((y0 : ℝ) * s + (x0 : ℝ)) / (2 * s)) * eps ^ m +
      (((y0 : ℝ) * s - (x0 : ℝ)) / (2 * s)) * eps' ^ m) =
      ((y0 : ℝ) * s + (x0 : ℝ)) * eps ^ m + ((y0 : ℝ) * s - (x0 : ℝ)) * eps' ^ m := by
    field_simp [h2s_ne]
  rw [hcancel1]
  linear_combination hpair.1 - hpair.2

private lemma pellSeq2_closed (n : ℕ) :
    ((pellSeq2 n).2 : ℝ) =
      ((Real.sqrt 5 + 1) / (2 * Real.sqrt 5)) * ((3 + Real.sqrt 5) / 2) ^ n +
      ((Real.sqrt 5 - 1) / (2 * Real.sqrt 5)) * (((3 + Real.sqrt 5) / 2) ^ n)⁻¹ := by
  set s : ℝ := Real.sqrt 5
  have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  set eps : ℝ := (3 + s) / 2
  set eps' : ℝ := (3 - s) / 2
  have heps_mul : eps * eps' = 1 := by
    dsimp only [eps, eps']; linear_combination -(1 / 4 : ℝ) * hs2
  have hpair :
      ((pellSeq2 n).1 : ℝ) + ((pellSeq2 n).2 : ℝ) * s = (1 + s) * eps ^ n ∧
      ((pellSeq2 n).1 : ℝ) - ((pellSeq2 n).2 : ℝ) * s = (1 - s) * eps' ^ n := by
    induction n with
    | zero => simp [pellSeq2, natIterPair]
    | succ n ih =>
      have hpar := pellSeq2_even_sum n
      have hx_step : 2 * (pellSeq2 (n + 1)).1 = 3 * (pellSeq2 n).1 + 5 * (pellSeq2 n).2 := by
        simp only [pellSeq2, natIterPair, pellStep2] at hpar ⊢; omega
      have hy_step : 2 * (pellSeq2 (n + 1)).2 = (pellSeq2 n).1 + 3 * (pellSeq2 n).2 := by
        simp only [pellSeq2, natIterPair, pellStep2] at hpar ⊢; omega
      have hx_r : 2 * ((pellSeq2 (n + 1)).1 : ℝ) =
          3 * ((pellSeq2 n).1 : ℝ) + 5 * ((pellSeq2 n).2 : ℝ) := by
        exact_mod_cast hx_step
      have hy_r : 2 * ((pellSeq2 (n + 1)).2 : ℝ) =
          ((pellSeq2 n).1 : ℝ) + 3 * ((pellSeq2 n).2 : ℝ) := by
        exact_mod_cast hy_step
      rw [pow_succ, pow_succ]
      dsimp only [eps, eps'] at ih ⊢
      constructor
      · linear_combination (1 / 2 : ℝ) * hx_r + (s / 2) * hy_r +
          ((3 + s) / 2) * ih.1 - (1 / 2 : ℝ) * ((pellSeq2 n).2 : ℝ) * hs2
      · linear_combination (1 / 2 : ℝ) * hx_r - (s / 2) * hy_r +
          ((3 - s) / 2) * ih.2 - (1 / 2 : ℝ) * ((pellSeq2 n).2 : ℝ) * hs2
  have heps_inv : eps' ^ n = (eps ^ n)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← mul_pow, heps_mul, one_pow]
  have h2s_ne : (2 : ℝ) * s ≠ 0 := mul_ne_zero two_ne_zero hs_ne
  refine mul_left_cancel₀ h2s_ne ?_
  rw [← heps_inv]
  have hcancel : (2 * s) * (((s + 1) / (2 * s)) * eps ^ n + ((s - 1) / (2 * s)) * eps' ^ n) =
      (s + 1) * eps ^ n + (s - 1) * eps' ^ n := by
    field_simp [h2s_ne]
  rw [hcancel]
  linear_combination hpair.1 - hpair.2

/-- **Exact Closed Form of `pellOrbitU1` on All 6 Orbits**:
For every `r : PellOrbit` and `m : ℕ`,
`(pellOrbitU1 r m : ℝ) = pellC1 r * (pellAlpha r)^m + pellC1Conj r * ((pellAlpha r)^m)⁻¹`. -/
theorem pellOrbitU1_closed (r : PellOrbit) (m : ℕ) :
    (pellOrbitU1 r m : ℝ) =
      pellC1 r * (pellAlpha r) ^ m + pellC1Conj r * ((pellAlpha r) ^ m)⁻¹ := by
  have hstep1 : pellStep1 = (fun x y => (3 * x + 2 * 2 * y, 2 * x + 3 * y)) := by
    funext x y; simp [pellStep1]
  have hstep3 : pellStep3 = (fun x y => (2 * x + 3 * 1 * y, 1 * x + 2 * y)) := by
    funext x y; simp [pellStep3]
  have hstep5 : pellStep5 = (fun x y => (5 * x + 6 * 2 * y, 2 * x + 5 * y)) := by
    funext x y; simp [pellStep5]
  have h1 := natIterPair_pell_closed (a := 3) (b := 2) (d := 2) (x0 := 1) (y0 := 1)
    (by decide) (by decide) m
  have h3 := natIterPair_pell_closed (a := 2) (b := 1) (d := 3) (x0 := 1) (y0 := 1)
    (by decide) (by decide) m
  have h5 := natIterPair_pell_closed (a := 5) (b := 2) (d := 6) (x0 := 2) (y0 := 1)
    (by decide) (by decide) m
  dsimp only at h1 h3 h5
  rw [← hstep1] at h1
  rw [← hstep3] at h3
  rw [← hstep5] at h5
  norm_num at h1 h3 h5
  cases r
  · exact h1
  · exact h3
  · exact h3
  · exact h3
  · exact h5
  · exact h5

/-- **Exact Closed Form of `pellOrbitU2` on All 6 Orbits**:
For every `r : PellOrbit` and `n : ℕ`,
`(pellOrbitU2 r n : ℝ) = pellC2 r * (pellBeta r)^n + pellC2Conj r * ((pellBeta r)^n)⁻¹`. -/
theorem pellOrbitU2_closed (r : PellOrbit) (n : ℕ) :
    (pellOrbitU2 r n : ℝ) =
      pellC2 r * (pellBeta r) ^ n + pellC2Conj r * ((pellBeta r) ^ n)⁻¹ := by
  have hstep4 : pellStep4 = (fun x y => (8 * x + 7 * 3 * y, 3 * x + 8 * y)) := by
    funext x y; simp [pellStep4]
  have hstep6 : pellStep6 = (fun x y => (15 * x + 14 * 4 * y, 4 * x + 15 * y)) := by
    funext x y; simp [pellStep6]
  have h2 := pellSeq2_closed n
  have h4A := natIterPair_pell_closed (a := 8) (b := 3) (d := 7) (x0 := 1) (y0 := 1)
    (by decide) (by decide) n
  have h6A := natIterPair_pell_closed (a := 15) (b := 4) (d := 14) (x0 := 2) (y0 := 1)
    (by decide) (by decide) n
  dsimp only at h4A h6A
  rw [← hstep4] at h4A
  rw [← hstep6] at h6A
  norm_num at h4A h6A
  cases r
  · exact h2
  · exact h2
  · exact h4A
  · cases n with
    | zero =>
      dsimp only [pellOrbitU2, pellSeq4B, pellC2, pellC2Conj, pellBeta]
      have hs0 : Real.sqrt 7 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      simp only [pow_zero, inv_one, mul_one, Nat.cast_one]
      field_simp [hs0]; ring
    | succ k =>
      have h4B := natIterPair_pell_closed (a := 8) (b := 3) (d := 7) (x0 := 13) (y0 := 5)
        (by decide) (by decide) k
      dsimp only at h4B
      rw [← hstep4] at h4B
      norm_num at h4B
      dsimp only [pellOrbitU2, pellSeq4B, pellC2, pellC2Conj, pellBeta]
      set s : ℝ := Real.sqrt 7
      have hs2 : s ^ 2 = 7 := Real.sq_sqrt (by norm_num)
      have hs0 : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have heps_ne : (8 : ℝ) + 3 * s ≠ 0 := by
        have : 0 < s := Real.sqrt_pos.mpr (by norm_num)
        linarith
      have h1_id : ((5 : ℝ) * s + 13) / (2 * s) = ((s - 1) / (2 * s)) * (8 + 3 * s) := by
        field_simp [hs0]; ring_nf; rw [hs2]; ring
      have h2_id : (((5 : ℝ) * s - 13) / (2 * s)) * (8 + 3 * s) = (s + 1) / (2 * s) := by
        field_simp [hs0]; ring_nf; rw [hs2]; ring
      have hinv_succ : (((8 : ℝ) + 3 * s) ^ (k + 1))⁻¹ =
          ((8 + 3 * s) ^ k)⁻¹ * (8 + 3 * s)⁻¹ := by
        rw [pow_succ, mul_inv]
      have h2_inv : (((5 : ℝ) * s - 13) / (2 * s)) * (((8 : ℝ) + 3 * s) ^ k)⁻¹ =
          ((s + 1) / (2 * s)) * (((8 : ℝ) + 3 * s) ^ (k + 1))⁻¹ := by
        rw [hinv_succ, ← h2_id]
        have : ((5 * s - 13) / (2 * s) * (8 + 3 * s)) * (((8 + 3 * s) ^ k)⁻¹ * (8 + 3 * s)⁻¹) =
            ((5 * s - 13) / (2 * s)) * ((8 + 3 * s) ^ k)⁻¹ * ((8 + 3 * s) * (8 + 3 * s)⁻¹) := by
          ring
        rw [this, mul_inv_cancel₀ heps_ne, mul_one]
      change ((natIterPair pellStep4 13 5 k).2 : ℝ) =
        (s - 1) / (2 * s) * (8 + 3 * s) ^ (k + 1) +
        (s + 1) / (2 * s) * ((8 + 3 * s) ^ (k + 1))⁻¹
      have h4B' : ((natIterPair pellStep4 13 5 k).2 : ℝ) =
          ((5 * s + 13) / (2 * s)) * (8 + 3 * s) ^ k +
          ((5 * s - 13) / (2 * s)) * ((8 + 3 * s) ^ k)⁻¹ := h4B
      rw [h4B', h1_id, mul_assoc, ← pow_succ', h2_inv]
  · exact h6A
  · cases n with
    | zero =>
      dsimp only [pellOrbitU2, pellSeq6B, pellC2, pellC2Conj, pellBeta]
      have hs0 : Real.sqrt 14 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      simp only [pow_zero, inv_one, mul_one, Nat.cast_one]
      field_simp [hs0]; ring
    | succ k =>
      have h6B := natIterPair_pell_closed (a := 15) (b := 4) (d := 14) (x0 := 26) (y0 := 7)
        (by decide) (by decide) k
      dsimp only at h6B
      rw [← hstep6] at h6B
      norm_num at h6B
      dsimp only [pellOrbitU2, pellSeq6B, pellC2, pellC2Conj, pellBeta]
      set s : ℝ := Real.sqrt 14
      have hs2 : s ^ 2 = 14 := Real.sq_sqrt (by norm_num)
      have hs0 : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have heps_ne : (15 : ℝ) + 4 * s ≠ 0 := by
        have : 0 < s := Real.sqrt_pos.mpr (by norm_num)
        linarith
      have h1_id : ((7 : ℝ) * s + 26) / (2 * s) = ((s - 2) / (2 * s)) * (15 + 4 * s) := by
        field_simp [hs0]; ring_nf; rw [hs2]; ring
      have h2_id : (((7 : ℝ) * s - 26) / (2 * s)) * (15 + 4 * s) = (s + 2) / (2 * s) := by
        field_simp [hs0]; ring_nf; rw [hs2]; ring
      have hinv_succ : (((15 : ℝ) + 4 * s) ^ (k + 1))⁻¹ =
          ((15 + 4 * s) ^ k)⁻¹ * (15 + 4 * s)⁻¹ := by
        rw [pow_succ, mul_inv]
      have h2_inv : (((7 : ℝ) * s - 26) / (2 * s)) * (((15 : ℝ) + 4 * s) ^ k)⁻¹ =
          ((s + 2) / (2 * s)) * (((15 : ℝ) + 4 * s) ^ (k + 1))⁻¹ := by
        rw [hinv_succ, ← h2_id]
        have : ((7 * s - 26) / (2 * s) * (15 + 4 * s)) * (((15 + 4 * s) ^ k)⁻¹ * (15 + 4 * s)⁻¹) =
            ((7 * s - 26) / (2 * s)) * ((15 + 4 * s) ^ k)⁻¹ * ((15 + 4 * s) * (15 + 4 * s)⁻¹) := by
          ring
        rw [this, mul_inv_cancel₀ heps_ne, mul_one]
      change ((natIterPair pellStep6 26 7 k).2 : ℝ) =
        (s - 2) / (2 * s) * (15 + 4 * s) ^ (k + 1) +
        (s + 2) / (2 * s) * ((15 + 4 * s) ^ (k + 1))⁻¹
      have h6B' : ((natIterPair pellStep6 26 7 k).2 : ℝ) =
          ((7 * s + 26) / (2 * s)) * (15 + 4 * s) ^ k +
          ((7 * s - 26) / (2 * s)) * ((15 + 4 * s) ^ k)⁻¹ := h6B
      rw [h6B', h1_id, mul_assoc, ← pow_succ', h2_inv]

/-- Generic quadratic Pell logarithmic non-vanishing and decay lemma:
Whenever `X + e_1 = Y + e_2` with `X e_1 = K_1 ≤ 1/6`, `Y e_2 = K_2 ≤ 3/14`, `K_1 ≠ K_2`,
`X > 3/2`, and `Y > 1`, one has `0 < |log (X / Y)| ≤ 1 / (2 X^2)`. -/
private lemma j4_quad_pell_log_bound {X e1 Y e2 K1 K2 : ℝ}
    (hX : 3 / 2 < X) (he1 : 0 < e1) (hY : 1 < Y) (he2 : 0 < e2)
    (hsum : X + e1 = Y + e2)
    (hK1 : X * e1 = K1) (hK2 : Y * e2 = K2)
    (hKne : K1 ≠ K2) (hK1_le : K1 ≤ 1 / 6) (hK2_le : K2 ≤ 3 / 14) :
    0 < |Real.log (X / Y)| ∧ |Real.log (X / Y)| ≤ 1 / (2 * X ^ 2) := by
  have hX_pos : 0 < X := by linarith
  have hY_pos : 0 < Y := by linarith
  have hXY_ne : X ≠ Y := by
    intro hEq
    have he_eq : e1 = e2 := by linarith
    exact hKne (by rw [← hK1, ← hK2, hEq, he_eq])
  have hlog_ne : Real.log (X / Y) ≠ 0 := by
    intro h0
    have hdiv_pos : 0 < X / Y := div_pos hX_pos hY_pos
    rcases (Real.log_eq_zero.mp h0) with h0' | h1' | hm1'
    · linarith
    · exact hXY_ne ((div_eq_one_iff_eq hY_pos.ne').mp h1')
    · linarith
  refine ⟨abs_pos.mpr hlog_ne, ?_⟩
  have he2_lt : e2 < 1 / 4 := by nlinarith
  have hY_gt : (5 / 6 : ℝ) * X < Y := by linarith
  have hXe2_lt : X * e2 < 3 / 10 := by nlinarith
  have hXe1_le : X * e1 ≤ 1 / 6 := by linarith
  have h2X2_pos : 0 < 2 * X ^ 2 := by positivity
  rw [abs_le]
  constructor
  · have hlog_inv : -Real.log (X / Y) = Real.log (Y / X) := by
      rw [← Real.log_inv, inv_div]
    have hle1 : Real.log (Y / X) ≤ Y / X - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hY_pos hX_pos)
    have hsub1 : Y / X - 1 ≤ 1 / (2 * X ^ 2) := by
      rw [div_sub_one hX_pos.ne', div_le_div_iff₀ hX_pos h2X2_pos]
      have : Y - X ≤ e1 := by linarith
      nlinarith
    linarith
  · have hle2 : Real.log (X / Y) ≤ X / Y - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hX_pos hY_pos)
    have hsub2 : X / Y - 1 ≤ 1 / (2 * X ^ 2) := by
      rw [div_sub_one hY_pos.ne', div_le_div_iff₀ hY_pos h2X2_pos]
      have : X - Y ≤ e2 := by linarith
      nlinarith
    linarith

private lemma pellOrbit_coeffs_props (r : PellOrbit) :
    1 / 2 < pellC1 r ∧ 0 < pellC1Conj r ∧
    3 < pellAlpha r ∧ 5 / 2 < pellBeta r ∧
    0 < pellC2 r ∧ 0 < pellC2Conj r ∧
    1 < pellC2 r * pellBeta r ∧
    ∃ K1 K2 : ℝ, pellC1 r * pellC1Conj r = K1 ∧ pellC2 r * pellC2Conj r = K2 ∧
      K1 ≠ K2 ∧ K1 ≤ 1 / 6 ∧ K2 ≤ 3 / 14 := by
  have hs2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := sqrt_gt_int (by norm_num) (by norm_num)
  have hs3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := sqrt_gt_int (by norm_num) (by norm_num)
  have hs5_gt : (11 / 5 : ℝ) < Real.sqrt 5 := sqrt_gt_int (by norm_num) (by norm_num)
  have hs6_gt : (12 / 5 : ℝ) < Real.sqrt 6 := sqrt_gt_int (by norm_num) (by norm_num)
  have hs7_gt : (13 / 5 : ℝ) < Real.sqrt 7 := sqrt_gt_int (by norm_num) (by norm_num)
  have hs14_gt : (37 / 10 : ℝ) < Real.sqrt 14 := sqrt_gt_int (by norm_num) (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hsq14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  cases r <;> dsimp only [pellC1, pellC1Conj, pellAlpha, pellBeta, pellC2, pellC2Conj]
  · refine ⟨?_, ?_, by linarith, by linarith, ?_, ?_, ?_, 1 / 8, 1 / 5, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
    · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
    · rw [div_mul_div_comm, one_lt_div (by linarith)]; nlinarith
    · field_simp [show Real.sqrt 2 ≠ 0 by linarith]; ring_nf; rw [hsq2]; norm_num
    · field_simp [show Real.sqrt 5 ≠ 0 by linarith]; ring_nf; rw [hsq5]; norm_num
  · refine ⟨?_, ?_, by linarith, by linarith, ?_, ?_, ?_, 1 / 6, 1 / 5, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
    · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
    · rw [div_mul_div_comm, one_lt_div (by linarith)]; nlinarith
    · field_simp [show Real.sqrt 3 ≠ 0 by linarith]; ring_nf; rw [hsq3]; norm_num
    · field_simp [show Real.sqrt 5 ≠ 0 by linarith]; ring_nf; rw [hsq5]; norm_num
  · refine ⟨?_, ?_, by linarith, by linarith, ?_, ?_, ?_, 1 / 6, 3 / 14, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
    · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
    · rw [div_mul_eq_mul_div, one_lt_div (by linarith)]; nlinarith
    · field_simp [show Real.sqrt 3 ≠ 0 by linarith]; ring_nf; rw [hsq3]; norm_num
    · field_simp [show Real.sqrt 7 ≠ 0 by linarith]; ring_nf; rw [hsq7]; norm_num
  · refine ⟨?_, ?_, by linarith, by linarith, ?_, ?_, ?_, 1 / 6, 3 / 14, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
    · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
    · rw [div_mul_eq_mul_div, one_lt_div (by linarith)]; nlinarith
    · field_simp [show Real.sqrt 3 ≠ 0 by linarith]; ring_nf; rw [hsq3]; norm_num
    · field_simp [show Real.sqrt 7 ≠ 0 by linarith]; ring_nf; rw [hsq7]; norm_num
  · refine ⟨?_, ?_, by linarith, by linarith, ?_, ?_, ?_, 1 / 12, 5 / 28, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
    · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
    · rw [div_mul_eq_mul_div, one_lt_div (by linarith)]; nlinarith
    · field_simp [show Real.sqrt 6 ≠ 0 by linarith]; ring_nf; rw [hsq6]; norm_num
    · field_simp [show Real.sqrt 14 ≠ 0 by linarith]; ring_nf; rw [hsq14]; norm_num
  · refine ⟨?_, ?_, by linarith, by linarith, ?_, ?_, ?_, 1 / 12, 5 / 28, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
    · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
    · rw [div_mul_eq_mul_div, one_lt_div (by linarith)]; nlinarith
    · field_simp [show Real.sqrt 6 ≠ 0 by linarith]; ring_nf; rw [hsq6]; norm_num
    · field_simp [show Real.sqrt 14 ≠ 0 by linarith]; ring_nf; rw [hsq14]; norm_num

/-- **Non-Vanishing & Exponential Decay of the 3-Logarithm Form `Λ_r(m, n)` (`0` hypotheses!)**:
On any of the `6` Pell orbits `r : PellOrbit`, every positive intersection `pellOrbitU1 r m = pellOrbitU2 r n`
(`m ≥ 1, n ≥ 1`) satisfies `0 < |pellLinearFormLog r m n|` and
`|pellLinearFormLog r m n| ≤ 2 * (pellBaseB r) ^ (-(m : ℤ))`. -/
theorem pellLinearFormLog_bounds_of_eq {r : PellOrbit} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (heq : pellOrbitU1 r m = pellOrbitU2 r n) :
    0 < |pellLinearFormLog r m n| ∧
    |pellLinearFormLog r m n| ≤ 2 * (pellBaseB r) ^ (-(m : ℤ)) := by
  obtain ⟨hC1, hC1', hA, hB, hC2, hC2', hC2B, K1, K2, hK1, hK2, hKne, hK1_le, hK2_le⟩ :=
    pellOrbit_coeffs_props r
  set X : ℝ := pellC1 r * (pellAlpha r) ^ m
  set e1 : ℝ := pellC1Conj r * ((pellAlpha r) ^ m)⁻¹
  set Y : ℝ := pellC2 r * (pellBeta r) ^ n
  set e2 : ℝ := pellC2Conj r * ((pellBeta r) ^ n)⁻¹
  have hA_pos : 0 < pellAlpha r := by linarith
  have hB_pos : 0 < pellBeta r := by linarith
  have hAm_ge : pellAlpha r ≤ (pellAlpha r) ^ m := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ pellAlpha r) hm
  have hBn_ge : pellBeta r ≤ (pellBeta r) ^ n := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ pellBeta r) hn
  have hX_gt : 3 / 2 < X := by
    dsimp only [X]; nlinarith
  have hY_gt : 1 < Y := by
    dsimp only [Y]; nlinarith
  have he1_pos : 0 < e1 := mul_pos hC1' (inv_pos.mpr (pow_pos hA_pos m))
  have he2_pos : 0 < e2 := mul_pos hC2' (inv_pos.mpr (pow_pos hB_pos n))
  have hsum : X + e1 = Y + e2 := by
    have hr : (pellOrbitU1 r m : ℝ) = (pellOrbitU2 r n : ℝ) := by exact_mod_cast heq
    rw [pellOrbitU1_closed, pellOrbitU2_closed] at hr
    exact hr
  have hXe1 : X * e1 = K1 := by
    dsimp only [X, e1]
    have hpow_ne : (pellAlpha r) ^ m ≠ 0 := (pow_pos hA_pos m).ne'
    calc
      (pellC1 r * (pellAlpha r) ^ m) * (pellC1Conj r * ((pellAlpha r) ^ m)⁻¹)
          = (pellC1 r * pellC1Conj r) * ((pellAlpha r) ^ m * ((pellAlpha r) ^ m)⁻¹) := by ring
      _ = K1 * 1 := by rw [hK1, mul_inv_cancel₀ hpow_ne]
      _ = K1 := mul_one K1
  have hYe2 : Y * e2 = K2 := by
    dsimp only [Y, e2]
    have hpow_ne : (pellBeta r) ^ n ≠ 0 := (pow_pos hB_pos n).ne'
    calc
      (pellC2 r * (pellBeta r) ^ n) * (pellC2Conj r * ((pellBeta r) ^ n)⁻¹)
          = (pellC2 r * pellC2Conj r) * ((pellBeta r) ^ n * ((pellBeta r) ^ n)⁻¹) := by ring
      _ = K2 * 1 := by rw [hK2, mul_inv_cancel₀ hpow_ne]
      _ = K2 := mul_one K2
  obtain ⟨hpos_log, hle_log⟩ :=
    j4_quad_pell_log_bound hX_gt he1_pos hY_gt he2_pos hsum hXe1 hYe2 hKne hK1_le hK2_le
  have hlog_eq : Real.log (X / Y) = pellLinearFormLog r m n := by
    have hC1_pos : 0 < pellC1 r := by linarith
    have hgamma_pos : 0 < pellGamma r := div_pos hC1_pos hC2
    have hXY_eq : X / Y = (pellGamma r * (pellAlpha r) ^ m) / (pellBeta r) ^ n := by
      dsimp only [X, Y, pellGamma]
      field_simp [hC2.ne', (pow_pos hB_pos n).ne']
    rw [hXY_eq, Real.log_div (mul_pos hgamma_pos (pow_pos hA_pos m)).ne' (pow_pos hB_pos n).ne',
      Real.log_mul hgamma_pos.ne' (pow_pos hA_pos m).ne', Real.log_pow, Real.log_pow]
    unfold pellLinearFormLog; ring
  rw [hlog_eq] at hpos_log hle_log
  refine ⟨hpos_log, le_trans hle_log ?_⟩
  have hX_half : (1 / 2 : ℝ) * (pellAlpha r) ^ m < X := by
    dsimp only [X]
    exact mul_lt_mul_of_pos_right hC1 (pow_pos hA_pos m)
  have hX2_gt : (1 / 4 : ℝ) * ((pellAlpha r) ^ m) ^ 2 < X ^ 2 := by
    have h0 : 0 < (1 / 2 : ℝ) * (pellAlpha r) ^ m := by positivity
    nlinarith
  have hBm_eq : (pellBaseB r) ^ (-(m : ℤ)) = (((pellAlpha r) ^ m) ^ 2)⁻¹ := by
    unfold pellBaseB
    rw [zpow_neg, zpow_natCast, pow_right_comm]
  rw [hBm_eq]
  have hpow2_pos : 0 < ((pellAlpha r) ^ m) ^ 2 := by positivity
  have h2X2_pos : 0 < 2 * X ^ 2 := by positivity
  rw [show 2 * (((pellAlpha r) ^ m) ^ 2)⁻¹ = 2 / ((pellAlpha r) ^ m) ^ 2 by ring,
    div_le_div_iff₀ h2X2_pos hpow2_pos]
  nlinarith

/-- **Normalized Linear-Form Decay Bound for Baker–Davenport (`|m κ_r - n + μ_r| ≤ 4 B_r^{-m}`)**:
On all `6` Pell orbits `r : PellOrbit`, every positive intersection `pellOrbitU1 r m = pellOrbitU2 r n`
(`m ≥ 1, n ≥ 1`) satisfies `|(m : ℝ) * pellKappa r - (n : ℝ) + pellMu r| ≤ 4 * (pellBaseB r) ^ (-(m : ℤ))`. -/
theorem pellLinearForm_div_bound_of_eq {r : PellOrbit} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (heq : pellOrbitU1 r m = pellOrbitU2 r n) :
    |(m : ℝ) * pellKappa r - (n : ℝ) + pellMu r| ≤ 4 * (pellBaseB r) ^ (-(m : ℤ)) := by
  have hlogB_gt_half : (1 / 2 : ℝ) < Real.log (pellBeta r) := by
    obtain ⟨_, _, _, hB, _⟩ := pellOrbit_coeffs_props r
    have hlog25 : (3 / 5 : ℝ) ≤ Real.log (5 / 2) := by
      have hle := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 5)
      have hinv : Real.log (2 / 5 : ℝ) = -Real.log (5 / 2) := by
        rw [show (2 / 5 : ℝ) = (5 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      linarith
    have hlt := Real.log_lt_log (by norm_num) hB
    linarith
  have hlogB_pos : 0 < Real.log (pellBeta r) := by linarith
  have hdiv_eq :
      (m : ℝ) * pellKappa r - (n : ℝ) + pellMu r =
        pellLinearFormLog r m n / Real.log (pellBeta r) := by
    unfold pellKappa pellMu pellLinearFormLog
    field_simp [hlogB_pos.ne']
  rw [hdiv_eq, abs_div, abs_of_pos hlogB_pos, div_le_iff₀ hlogB_pos]
  have hdecay := (pellLinearFormLog_bounds_of_eq hm hn heq).2
  have hBm_pos : 0 < (pellBaseB r) ^ (-(m : ℤ)) := by
    unfold pellBaseB
    obtain ⟨_, _, hA, _⟩ := pellOrbit_coeffs_props r
    exact zpow_pos (by positivity) _
  nlinarith

/-! ## Part 5: 54-Digit Rational Taylor Logarithm Bounds & 45-Digit `(κ_r, μ_r)` Enclosures -/

private lemma sum_pos_sub_neg_atanh (x : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (2 * n), x ^ (i + 1) / ((i : ℝ) + 1)) -
      (∑ i ∈ Finset.range (2 * n), (-x) ^ (i + 1) / ((i : ℝ) + 1)) =
      2 * ∑ k ∈ Finset.range n, x ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hodd : (-x) ^ (2 * n + 1) = -(x ^ (2 * n + 1)) :=
      Odd.neg_pow ⟨n, rfl⟩ x
    have heven : (-x) ^ (2 * n + 1 + 1) = x ^ (2 * n + 1 + 1) :=
      Even.neg_pow ⟨n + 1, by omega⟩ x
    rw [hodd, heven]
    push_cast at ih ⊢
    linear_combination ih

/-- **Symmetric Hyperbolic-Arctangent Logarithm Remainder Bound (`|x| < 1`)**:
Derived directly from Mathlib's `Real.abs_log_sub_add_sum_range_le` at `+x` and `-x`. -/
theorem abs_log_one_add_div_one_sub_sub_le {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    |Real.log ((1 + x) / (1 - x)) -
      2 * ∑ k ∈ Finset.range n, x ^ (2 * k + 1) / (2 * (k : ℝ) + 1)| ≤
      2 * |x| ^ (2 * n + 1) / (1 - |x|) := by
  have hx_lt := abs_lt.mp hx
  have hpos1 : 0 < 1 + x := by linarith
  have hpos2 : 0 < 1 - x := by linarith
  have hlog : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div hpos1.ne' hpos2.ne'
  have h1 := Real.abs_log_sub_add_sum_range_le hx (2 * n)
  have hnx : |-x| < 1 := by simpa using hx
  have h2 := Real.abs_log_sub_add_sum_range_le hnx (2 * n)
  rw [abs_neg, sub_neg_eq_add] at h2
  have hdiff := sum_pos_sub_neg_atanh x n
  have hrewrite :
      Real.log ((1 + x) / (1 - x)) -
        2 * ∑ k ∈ Finset.range n, x ^ (2 * k + 1) / (2 * (k : ℝ) + 1) =
        (∑ i ∈ Finset.range (2 * n), (-x) ^ (i + 1) / ((i : ℝ) + 1) + Real.log (1 + x)) -
        (∑ i ∈ Finset.range (2 * n), x ^ (i + 1) / ((i : ℝ) + 1) + Real.log (1 - x)) := by
    rw [hlog, ← hdiff]; ring
  rw [hrewrite]
  have htri := abs_sub
    (∑ i ∈ Finset.range (2 * n), (-x) ^ (i + 1) / ((i : ℝ) + 1) + Real.log (1 + x))
    (∑ i ∈ Finset.range (2 * n), x ^ (i + 1) / ((i : ℝ) + 1) + Real.log (1 - x))
  have hsum_err :
      |x| ^ (2 * n + 1) / (1 - |x|) + |x| ^ (2 * n + 1) / (1 - |x|) =
        2 * |x| ^ (2 * n + 1) / (1 - |x|) := by ring
  linarith

/-- Degree-`7` (`4`-term) odd Taylor polynomial of `log ((1 + t) / (1 - t))`. -/
noncomputable def atanhPoly4 (t : ℝ) : ℝ :=
  2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7)

private lemma atanhPoly4_mono : Monotone atanhPoly4 := by
  intro a b hab
  unfold atanhPoly4
  have h3 : a ^ 3 ≤ b ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)).monotone hab
  have h5 : a ^ 5 ≤ b ^ 5 := (Odd.strictMono_pow (by decide : Odd 5)).monotone hab
  have h7 : a ^ 7 ≤ b ^ 7 := (Odd.strictMono_pow (by decide : Odd 7)).monotone hab
  linarith

private lemma log_near_one_poly4_bounds {z u_lo u_hi : ℝ}
    (hu_lo : -1 / 10 ^ 6 ≤ u_lo) (hu_le : u_lo ≤ u_hi) (hu_hi : u_hi ≤ 1 / 10 ^ 6)
    (hz_lo : (1 + u_lo) / (1 - u_lo) ≤ z) (hz_hi : z ≤ (1 + u_hi) / (1 - u_hi)) :
    atanhPoly4 u_lo - 3 / 10 ^ 54 ≤ Real.log z ∧
    Real.log z ≤ atanhPoly4 u_hi + 3 / 10 ^ 54 := by
  have hz_pos : 0 < z := lt_of_lt_of_le (div_pos (by linarith) (by linarith)) hz_lo
  set u : ℝ := (z - 1) / (z + 1)
  have hzp1 : 0 < z + 1 := by linarith
  have hu_ge : u_lo ≤ u := by
    dsimp only [u]
    rw [le_div_iff₀ hzp1]
    have h1 : 0 < 1 - u_lo := by linarith
    have hz_lo' := (div_le_iff₀ h1).mp hz_lo
    nlinarith
  have hu_le' : u ≤ u_hi := by
    dsimp only [u]
    rw [div_le_iff₀ hzp1]
    have h1 : 0 < 1 - u_hi := by linarith
    have hz_hi' := (le_div_iff₀ h1).mp hz_hi
    nlinarith
  have habs_u : |u| ≤ 1 / 10 ^ 6 := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs_lt1 : |u| < 1 := lt_of_le_of_lt habs_u (by norm_num)
  have hz_eq : (1 + u) / (1 - u) = z := by
    dsimp only [u]
    field_simp [hzp1.ne']; ring
  have hrem := abs_log_one_add_div_one_sub_sub_le habs_lt1 4
  rw [hz_eq] at hrem
  have hsum4 : 2 * ∑ k ∈ Finset.range 4, u ^ (2 * k + 1) / (2 * (k : ℝ) + 1) = atanhPoly4 u := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, atanhPoly4]
    norm_num
  rw [hsum4] at hrem
  have herr : 2 * |u| ^ (2 * 4 + 1) / (1 - |u|) ≤ 3 / 10 ^ 54 := by
    have hpow : |u| ^ 9 ≤ (1 / 10 ^ 6 : ℝ) ^ 9 := pow_le_pow_left₀ (abs_nonneg u) habs_u 9
    have hden : (9 / 10 : ℝ) ≤ 1 - |u| := by linarith
    rw [div_le_iff₀ (by linarith : 0 < 1 - |u|)]
    calc
      2 * |u| ^ 9 ≤ 2 * (1 / 10 ^ 6 : ℝ) ^ 9 := by linarith
      _ ≤ 3 / 10 ^ 54 * (9 / 10) := by norm_num
      _ ≤ 3 / 10 ^ 54 * (1 - |u|) := mul_le_mul_of_nonneg_left hden (by norm_num)
  have habs := abs_le.mp (le_trans hrem herr)
  have hmono_lo := atanhPoly4_mono hu_ge
  have hmono_hi := atanhPoly4_mono hu_le'
  constructor <;> linarith

private lemma smooth_log_enclosure
    {y y_lo y_hi P Q u_lo u_hi S_lo S_hi res_lo res_hi : ℝ}
    (hy_lo_pos : 0 < y_lo) (hy_lo : y_lo ≤ y) (hy_hi : y ≤ y_hi)
    (hP : 0 < P) (hQ : 0 < Q)
    (hu_lo : -1 / 10 ^ 6 ≤ u_lo) (hu_le : u_lo ≤ u_hi) (hu_hi : u_hi ≤ 1 / 10 ^ 6)
    (hz_lo : (1 + u_lo) / (1 - u_lo) ≤ y_lo * P / Q)
    (hz_hi : y_hi * P / Q ≤ (1 + u_hi) / (1 - u_hi))
    (hlog_QP_lo : S_lo ≤ Real.log Q - Real.log P)
    (hlog_QP_hi : Real.log Q - Real.log P ≤ S_hi)
    (hres_lo : res_lo ≤ atanhPoly4 u_lo - 3 / 10 ^ 54 + S_lo)
    (hres_hi : atanhPoly4 u_hi + 3 / 10 ^ 54 + S_hi ≤ res_hi) :
    res_lo ≤ Real.log y ∧ Real.log y ≤ res_hi := by
  have hy_pos : 0 < y := lt_of_lt_of_le hy_lo_pos hy_lo
  set z : ℝ := y * P / Q
  have hz_ge : (1 + u_lo) / (1 - u_lo) ≤ z := by
    refine le_trans hz_lo ?_
    dsimp only [z]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hy_lo hP.le) hQ.le
  have hz_le : z ≤ (1 + u_hi) / (1 - u_hi) := by
    refine le_trans ?_ hz_hi
    dsimp only [z]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hy_hi hP.le) hQ.le
  obtain ⟨hlogz_lo, hlogz_hi⟩ := log_near_one_poly4_bounds hu_lo hu_le hu_hi hz_ge hz_le
  have hlog_eq : Real.log y = Real.log z + (Real.log Q - Real.log P) := by
    dsimp only [z]
    rw [Real.log_div (mul_pos hy_pos hP).ne' hQ.ne', Real.log_mul hy_pos.ne' hP.ne']
    ring
  rw [hlog_eq]
  constructor <;> linarith

private lemma sqrt_interval_of_sq {d lo hi : ℝ} (_hlo_nn : 0 ≤ lo)
    (h1 : lo ^ 2 ≤ d) (h2 : d ≤ hi ^ 2) (hhi_nn : 0 ≤ hi) :
    lo ≤ Real.sqrt d ∧ Real.sqrt d ≤ hi := by
  have hd : 0 ≤ d := le_trans (sq_nonneg lo) h1
  refine ⟨?_, ?_⟩
  · nlinarith [Real.sqrt_nonneg d, Real.sq_sqrt hd]
  · nlinarith [Real.sqrt_nonneg d, Real.sq_sqrt hd]

/-! ### Part 5A: 54-Digit Rational Enclosures for `√2, √3, √5, √6, √7, √14` -/

private lemma sqrt2_54_bounds :
    (1414213562373095048801688724209698078569671875376948073 : ℝ) / 10 ^ 54 ≤ Real.sqrt 2 ∧
    Real.sqrt 2 ≤ (1414213562373095048801688724209698078569671875376948074 : ℝ) / 10 ^ 54 :=
  sqrt_interval_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma sqrt3_54_bounds :
    (1732050807568877293527446341505872366942805253810380628 : ℝ) / 10 ^ 54 ≤ Real.sqrt 3 ∧
    Real.sqrt 3 ≤ (1732050807568877293527446341505872366942805253810380629 : ℝ) / 10 ^ 54 :=
  sqrt_interval_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma sqrt5_54_bounds :
    (2236067977499789696409173668731276235440618359611525724 : ℝ) / 10 ^ 54 ≤ Real.sqrt 5 ∧
    Real.sqrt 5 ≤ (2236067977499789696409173668731276235440618359611525725 : ℝ) / 10 ^ 54 :=
  sqrt_interval_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma sqrt6_54_bounds :
    (2449489742783178098197284074705891391965947480656670128 : ℝ) / 10 ^ 54 ≤ Real.sqrt 6 ∧
    Real.sqrt 6 ≤ (2449489742783178098197284074705891391965947480656670129 : ℝ) / 10 ^ 54 :=
  sqrt_interval_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma sqrt7_54_bounds :
    (2645751311064590590501615753639260425710259183082450180 : ℝ) / 10 ^ 54 ≤ Real.sqrt 7 ∧
    Real.sqrt 7 ≤ (2645751311064590590501615753639260425710259183082450181 : ℝ) / 10 ^ 54 :=
  sqrt_interval_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma sqrt14_54_bounds :
    (3741657386773941385583748732316549301756019807778726946 : ℝ) / 10 ^ 54 ≤ Real.sqrt 14 ∧
    Real.sqrt 14 ≤ (3741657386773941385583748732316549301756019807778726947 : ℝ) / 10 ^ 54 :=
  sqrt_interval_of_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Part 5B: 54-Digit Machin–Størmer Enclosures for `log 2, log 3, log 5, log 7` -/

private lemma log_16_15_56_bounds :
    (6453852113757117167292391568399292812890862534975384282 : ℝ) / 10 ^ 56 ≤
      Real.log (16 / 15) ∧
    Real.log (16 / 15) ≤
      (6453852113757117167292391568399292812890862534975384285 : ℝ) / 10 ^ 56 := by
  have hx : |(1 / 31 : ℝ)| < 1 := by norm_num
  have hrem := abs_log_one_add_div_one_sub_sub_le hx 20
  rw [show ((1 : ℝ) + 1 / 31) / (1 - 1 / 31) = 16 / 15 by norm_num] at hrem
  have herr : 2 * |(1 / 31 : ℝ)| ^ (2 * 20 + 1) / (1 - |(1 / 31 : ℝ)|) ≤ 1 / 10 ^ 58 := by
    norm_num
  have hsum :
      (6453852113757117167292391568399292812890862534975384283 : ℝ) / 10 ^ 56 ≤
        2 * ∑ k ∈ Finset.range 20, ((1 / 31 : ℝ)) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) ∧
      2 * ∑ k ∈ Finset.range 20, ((1 / 31 : ℝ)) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) ≤
        (6453852113757117167292391568399292812890862534975384284 : ℝ) / 10 ^ 56 := by
    norm_num [Finset.sum_range_succ]
  have habs := abs_le.mp (le_trans hrem herr)
  constructor <;> linarith

private lemma log_25_24_56_bounds :
    (4082199452025512955457706515531987017721174763352022971 : ℝ) / 10 ^ 56 ≤
      Real.log (25 / 24) ∧
    Real.log (25 / 24) ≤
      (4082199452025512955457706515531987017721174763352022974 : ℝ) / 10 ^ 56 := by
  have hx : |(1 / 49 : ℝ)| < 1 := by norm_num
  have hrem := abs_log_one_add_div_one_sub_sub_le hx 17
  rw [show ((1 : ℝ) + 1 / 49) / (1 - 1 / 49) = 25 / 24 by norm_num] at hrem
  have herr : 2 * |(1 / 49 : ℝ)| ^ (2 * 17 + 1) / (1 - |(1 / 49 : ℝ)|) ≤ 1 / 10 ^ 58 := by
    norm_num
  have hsum :
      (4082199452025512955457706515531987017721174763352022972 : ℝ) / 10 ^ 56 ≤
        2 * ∑ k ∈ Finset.range 17, ((1 / 49 : ℝ)) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) ∧
      2 * ∑ k ∈ Finset.range 17, ((1 / 49 : ℝ)) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) ≤
        (4082199452025512955457706515531987017721174763352022973 : ℝ) / 10 ^ 56 := by
    norm_num [Finset.sum_range_succ]
  have habs := abs_le.mp (le_trans hrem herr)
  constructor <;> linarith

private lemma log_81_80_56_bounds :
    (1242251999855715331129312863120890676236033958145906853 : ℝ) / 10 ^ 56 ≤
      Real.log (81 / 80) ∧
    Real.log (81 / 80) ≤
      (1242251999855715331129312863120890676236033958145906856 : ℝ) / 10 ^ 56 := by
  have hx : |(1 / 161 : ℝ)| < 1 := by norm_num
  have hrem := abs_log_one_add_div_one_sub_sub_le hx 13
  rw [show ((1 : ℝ) + 1 / 161) / (1 - 1 / 161) = 81 / 80 by norm_num] at hrem
  have herr : 2 * |(1 / 161 : ℝ)| ^ (2 * 13 + 1) / (1 - |(1 / 161 : ℝ)|) ≤ 1 / 10 ^ 58 := by
    norm_num
  have hsum :
      (1242251999855715331129312863120890676236033958145906854 : ℝ) / 10 ^ 56 ≤
        2 * ∑ k ∈ Finset.range 13, ((1 / 161 : ℝ)) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) ∧
      2 * ∑ k ∈ Finset.range 13, ((1 / 161 : ℝ)) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) ≤
        (1242251999855715331129312863120890676236033958145906855 : ℝ) / 10 ^ 56 := by
    norm_num [Finset.sum_range_succ]
  have habs := abs_le.mp (le_trans hrem herr)
  constructor <;> linarith

private lemma log_2401_2400_56_bounds :
    (41657988521623273848646310693509447214498016638358766 : ℝ) / 10 ^ 56 ≤
      Real.log (2401 / 2400) ∧
    Real.log (2401 / 2400) ≤
      (41657988521623273848646310693509447214498016638358769 : ℝ) / 10 ^ 56 := by
  have hx : |(1 / 4801 : ℝ)| < 1 := by norm_num
  have hrem := abs_log_one_add_div_one_sub_sub_le hx 8
  rw [show ((1 : ℝ) + 1 / 4801) / (1 - 1 / 4801) = 2401 / 2400 by norm_num] at hrem
  have herr : 2 * |(1 / 4801 : ℝ)| ^ (2 * 8 + 1) / (1 - |(1 / 4801 : ℝ)|) ≤ 1 / 10 ^ 58 := by
    norm_num
  have hsum :
      (41657988521623273848646310693509447214498016638358767 : ℝ) / 10 ^ 56 ≤
        2 * ∑ k ∈ Finset.range 8, ((1 / 4801 : ℝ)) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) ∧
      2 * ∑ k ∈ Finset.range 8, ((1 / 4801 : ℝ)) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) ≤
        (41657988521623273848646310693509447214498016638358768 : ℝ) / 10 ^ 56 := by
    norm_num [Finset.sum_range_succ]
  have habs := abs_le.mp (le_trans hrem herr)
  constructor <;> linarith

private lemma log2_54_bounds :
    (693147180559945309417232121458176568075500134360255253 : ℝ) / 10 ^ 54 ≤ Real.log 2 ∧
    Real.log 2 ≤ (693147180559945309417232121458176568075500134360255256 : ℝ) / 10 ^ 54 := by
  have hid : Real.log 2 =
      7 * Real.log (16 / 15) + 5 * Real.log (25 / 24) + 3 * Real.log (81 / 80) := by
    have h2 : (2 : ℝ) = (16 / 15 : ℝ) ^ 7 * (25 / 24) ^ 5 * (81 / 80) ^ 3 := by norm_num
    conv_lhs => rw [h2]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  obtain ⟨ha1, ha2⟩ := log_16_15_56_bounds
  obtain ⟨hb1, hb2⟩ := log_25_24_56_bounds
  obtain ⟨hc1, hc2⟩ := log_81_80_56_bounds
  rw [hid]; constructor <;> linarith

private lemma log3_54_bounds :
    (1098612288668109691395245236922525704647490557822749450 : ℝ) / 10 ^ 54 ≤ Real.log 3 ∧
    Real.log 3 ≤ (1098612288668109691395245236922525704647490557822749453 : ℝ) / 10 ^ 54 := by
  have hid : Real.log 3 =
      11 * Real.log (16 / 15) + 8 * Real.log (25 / 24) + 5 * Real.log (81 / 80) := by
    have h3 : (3 : ℝ) = (16 / 15 : ℝ) ^ 11 * (25 / 24) ^ 8 * (81 / 80) ^ 5 := by norm_num
    conv_lhs => rw [h3]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  obtain ⟨ha1, ha2⟩ := log_16_15_56_bounds
  obtain ⟨hb1, hb2⟩ := log_25_24_56_bounds
  obtain ⟨hc1, hc2⟩ := log_81_80_56_bounds
  rw [hid]; constructor <;> linarith

private lemma log5_54_bounds :
    (1609437912434100374600759333226187639525601354268517720 : ℝ) / 10 ^ 54 ≤ Real.log 5 ∧
    Real.log 5 ≤ (1609437912434100374600759333226187639525601354268517723 : ℝ) / 10 ^ 54 := by
  have hid : Real.log 5 =
      16 * Real.log (16 / 15) + 12 * Real.log (25 / 24) + 7 * Real.log (81 / 80) := by
    have h5 : (5 : ℝ) = (16 / 15 : ℝ) ^ 16 * (25 / 24) ^ 12 * (81 / 80) ^ 7 := by norm_num
    conv_lhs => rw [h5]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  obtain ⟨ha1, ha2⟩ := log_16_15_56_bounds
  obtain ⟨hb1, hb2⟩ := log_25_24_56_bounds
  obtain ⟨hc1, hc2⟩ := log_81_80_56_bounds
  rw [hid]; constructor <;> linarith

private lemma log7_54_bounds :
    (1945910149055313305105352743443179729637084729581861184 : ℝ) / 10 ^ 54 ≤ Real.log 7 ∧
    Real.log 7 ≤ (1945910149055313305105352743443179729637084729581861193 : ℝ) / 10 ^ 54 := by
  have hid : 4 * Real.log 7 =
      5 * Real.log 2 + Real.log 3 + 2 * Real.log 5 + Real.log (2401 / 2400) := by
    have h7 : (7 : ℝ) ^ 4 = (2 : ℝ) ^ 5 * 3 * 5 ^ 2 * (2401 / 2400) := by norm_num
    have hlog := congr_arg Real.log h7
    rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  obtain ⟨h2_1, h2_2⟩ := log2_54_bounds
  obtain ⟨h3_1, h3_2⟩ := log3_54_bounds
  obtain ⟨h5_1, h5_2⟩ := log5_54_bounds
  obtain ⟨hd1, hd2⟩ := log_2401_2400_56_bounds
  constructor <;> linarith

/-! ### Part 5C: 50-Digit Smooth-Reduced Enclosures for the 8 Algebraic Logarithms -/

private lemma log_prime_pow_mul (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (a b : ℕ) :
    Real.log (p ^ a * q ^ b) = (a : ℝ) * Real.log p + (b : ℝ) * Real.log q := by
  rw [Real.log_mul (pow_pos hp a).ne' (pow_pos hq b).ne', Real.log_pow, Real.log_pow]

private lemma log_prime_pow3_mul (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (a b c : ℕ) :
    Real.log (p ^ a * q ^ b * r ^ c) =
      (a : ℝ) * Real.log p + (b : ℝ) * Real.log q + (c : ℝ) * Real.log r := by
  rw [Real.log_mul (mul_pos (pow_pos hp a) (pow_pos hq b)).ne' (pow_pos hr c).ne',
    log_prime_pow_mul p q hp hq a b, Real.log_pow]

private lemma log_e11_50_bounds :
    (176274717403908605046521864995958461805632065652326 : ℝ) / 10 ^ 50 ≤
      Real.log (3 + 2 * Real.sqrt 2) ∧
    Real.log (3 + 2 * Real.sqrt 2) ≤
      (176274717403908605046521864995958461805632065652329 : ℝ) / 10 ^ 50 := by
  obtain ⟨hs1, hs2⟩ := sqrt2_54_bounds
  obtain ⟨hl2_1, hl2_2⟩ := log2_54_bounds
  obtain ⟨hl3_1, hl3_2⟩ := log3_54_bounds
  obtain ⟨hl5_1, hl5_2⟩ := log5_54_bounds
  obtain ⟨hl7_1, hl7_2⟩ := log7_54_bounds
  have hQP : Real.log ((3 : ℝ) ^ 70 * 7 ^ 39) - Real.log ((2 : ℝ) ^ 60 * 5 ^ 68) =
      70 * Real.log 3 + 39 * Real.log 7 - 60 * Real.log 2 - 68 * Real.log 5 := by
    rw [log_prime_pow_mul 3 7 (by norm_num) (by norm_num) 70 39,
      log_prime_pow_mul 2 5 (by norm_num) (by norm_num) 60 68]; push_cast; ring
  exact smooth_log_enclosure
    (y_lo := 3 + 2 * (1414213562373095048801688724209698078569671875376948073 / 10 ^ 54))
    (y_hi := 3 + 2 * (1414213562373095048801688724209698078569671875376948074 / 10 ^ 54))
    (P := (2 : ℝ) ^ 60 * 5 ^ 68) (Q := (3 : ℝ) ^ 70 * 7 ^ 39)
    (u_lo := 16614866395787426980119477491441755060008164024 / 10 ^ 54)
    (u_hi := 16614866395787426980119477491441755060008164029 / 10 ^ 54)
    (S_lo := (70 * 1098612288668109691395245236922525704647490557822749450 +
      39 * 1945910149055313305105352743443179729637084729581861184 -
      60 * 693147180559945309417232121458176568075500134360255256 -
      68 * 1609437912434100374600759333226187639525601354268517723) / 10 ^ 54)
    (S_hi := (70 * 1098612288668109691395245236922525704647490557822749453 +
      39 * 1945910149055313305105352743443179729637084729581861193 -
      60 * 693147180559945309417232121458176568075500134360255253 -
      68 * 1609437912434100374600759333226187639525601354268517720) / 10 ^ 54)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hQP]; linarith) (by rw [hQP]; linarith)
    (by unfold atanhPoly4; norm_num) (by unfold atanhPoly4; norm_num)

private lemma log_e12_50_bounds :
    (131695789692481670862504634730796844402698197146750 : ℝ) / 10 ^ 50 ≤
      Real.log (2 + Real.sqrt 3) ∧
    Real.log (2 + Real.sqrt 3) ≤
      (131695789692481670862504634730796844402698197146753 : ℝ) / 10 ^ 50 := by
  obtain ⟨hs1, hs2⟩ := sqrt3_54_bounds
  obtain ⟨hl2_1, hl2_2⟩ := log2_54_bounds
  obtain ⟨hl3_1, hl3_2⟩ := log3_54_bounds
  obtain ⟨hl5_1, hl5_2⟩ := log5_54_bounds
  obtain ⟨hl7_1, hl7_2⟩ := log7_54_bounds
  have hQP : Real.log ((3 : ℝ) ^ 43 * 7 ^ 39) - Real.log ((2 : ℝ) ^ 55 * 5 ^ 52) =
      43 * Real.log 3 + 39 * Real.log 7 - 55 * Real.log 2 - 52 * Real.log 5 := by
    rw [log_prime_pow_mul 3 7 (by norm_num) (by norm_num) 43 39,
      log_prime_pow_mul 2 5 (by norm_num) (by norm_num) 55 52]; push_cast; ring
  exact smooth_log_enclosure
    (y_lo := 2 + 1732050807568877293527446341505872366942805253810380628 / 10 ^ 54)
    (y_hi := 2 + 1732050807568877293527446341505872366942805253810380629 / 10 ^ 54)
    (P := (2 : ℝ) ^ 55 * 5 ^ 52) (Q := (3 : ℝ) ^ 43 * 7 ^ 39)
    (u_lo := 24204546288353993359832755900833463950232148459 / 10 ^ 54)
    (u_hi := 24204546288353993359832755900833463950232148464 / 10 ^ 54)
    (S_lo := (43 * 1098612288668109691395245236922525704647490557822749450 +
      39 * 1945910149055313305105352743443179729637084729581861184 -
      55 * 693147180559945309417232121458176568075500134360255256 -
      52 * 1609437912434100374600759333226187639525601354268517723) / 10 ^ 54)
    (S_hi := (43 * 1098612288668109691395245236922525704647490557822749453 +
      39 * 1945910149055313305105352743443179729637084729581861193 -
      55 * 693147180559945309417232121458176568075500134360255253 -
      52 * 1609437912434100374600759333226187639525601354268517720) / 10 ^ 54)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hQP]; linarith) (by rw [hQP]; linarith)
    (by unfold atanhPoly4; norm_num) (by unfold atanhPoly4; norm_num)

private lemma log_e13_50_bounds :
    (229243166956117768780078731134801543162186824001570 : ℝ) / 10 ^ 50 ≤
      Real.log (5 + 2 * Real.sqrt 6) ∧
    Real.log (5 + 2 * Real.sqrt 6) ≤
      (229243166956117768780078731134801543162186824001573 : ℝ) / 10 ^ 50 := by
  obtain ⟨hs1, hs2⟩ := sqrt6_54_bounds
  obtain ⟨hl2_1, hl2_2⟩ := log2_54_bounds
  obtain ⟨hl3_1, hl3_2⟩ := log3_54_bounds
  obtain ⟨hl5_1, hl5_2⟩ := log5_54_bounds
  obtain ⟨hl7_1, hl7_2⟩ := log7_54_bounds
  have hQP : Real.log ((2 : ℝ) ^ 59 * 3 ^ 74) - Real.log ((5 : ℝ) ^ 8 * 7 ^ 55) =
      59 * Real.log 2 + 74 * Real.log 3 - 8 * Real.log 5 - 55 * Real.log 7 := by
    rw [log_prime_pow_mul 2 3 (by norm_num) (by norm_num) 59 74,
      log_prime_pow_mul 5 7 (by norm_num) (by norm_num) 8 55]; push_cast; ring
  exact smooth_log_enclosure
    (y_lo := 5 + 2 * (2449489742783178098197284074705891391965947480656670128 / 10 ^ 54))
    (y_hi := 5 + 2 * (2449489742783178098197284074705891391965947480656670129 / 10 ^ 54))
    (P := (5 : ℝ) ^ 8 * 7 ^ 55) (Q := (2 : ℝ) ^ 59 * 3 ^ 74)
    (u_lo := 76299661023268062021107616358198593948310421371 / 10 ^ 54)
    (u_hi := 76299661023268062021107616358198593948310421376 / 10 ^ 54)
    (S_lo := (59 * 693147180559945309417232121458176568075500134360255253 +
      74 * 1098612288668109691395245236922525704647490557822749450 -
      8 * 1609437912434100374600759333226187639525601354268517723 -
      55 * 1945910149055313305105352743443179729637084729581861193) / 10 ^ 54)
    (S_hi := (59 * 693147180559945309417232121458176568075500134360255256 +
      74 * 1098612288668109691395245236922525704647490557822749453 -
      8 * 1609437912434100374600759333226187639525601354268517720 -
      55 * 1945910149055313305105352743443179729637084729581861184) / 10 ^ 54)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hQP]; linarith) (by rw [hQP]; linarith)
    (by unfold atanhPoly4; norm_num) (by unfold atanhPoly4; norm_num)

private lemma log_e21_50_bounds :
    (96242365011920689499551782684873684627036866877131 : ℝ) / 10 ^ 50 ≤
      Real.log ((3 + Real.sqrt 5) / 2) ∧
    Real.log ((3 + Real.sqrt 5) / 2) ≤
      (96242365011920689499551782684873684627036866877134 : ℝ) / 10 ^ 50 := by
  obtain ⟨hs1, hs2⟩ := sqrt5_54_bounds
  obtain ⟨hl2_1, hl2_2⟩ := log2_54_bounds
  obtain ⟨hl3_1, hl3_2⟩ := log3_54_bounds
  obtain ⟨hl5_1, hl5_2⟩ := log5_54_bounds
  obtain ⟨hl7_1, hl7_2⟩ := log7_54_bounds
  have hQP : Real.log ((5 : ℝ) ^ 40 * 7 ^ 27) - Real.log ((2 : ℝ) ^ 50 * 3 ^ 74) =
      40 * Real.log 5 + 27 * Real.log 7 - 50 * Real.log 2 - 74 * Real.log 3 := by
    rw [log_prime_pow_mul 5 7 (by norm_num) (by norm_num) 40 27,
      log_prime_pow_mul 2 3 (by norm_num) (by norm_num) 50 74]; push_cast; ring
  exact smooth_log_enclosure
    (y_lo := (3 + 2236067977499789696409173668731276235440618359611525724 / 10 ^ 54) / 2)
    (y_hi := (3 + 2236067977499789696409173668731276235440618359611525725 / 10 ^ 54) / 2)
    (P := (2 : ℝ) ^ 50 * 3 ^ 74) (Q := (5 : ℝ) ^ 40 * 7 ^ 27)
    (u_lo := 758849557653469525171805700014294913593125090787 / 10 ^ 54)
    (u_hi := 758849557653469525171805700014294913593125090792 / 10 ^ 54)
    (S_lo := (40 * 1609437912434100374600759333226187639525601354268517720 +
      27 * 1945910149055313305105352743443179729637084729581861184 -
      50 * 693147180559945309417232121458176568075500134360255256 -
      74 * 1098612288668109691395245236922525704647490557822749453) / 10 ^ 54)
    (S_hi := (40 * 1609437912434100374600759333226187639525601354268517723 +
      27 * 1945910149055313305105352743443179729637084729581861193 -
      50 * 693147180559945309417232121458176568075500134360255253 -
      74 * 1098612288668109691395245236922525704647490557822749450) / 10 ^ 54)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hQP]; linarith) (by rw [hQP]; linarith)
    (by unfold atanhPoly4; norm_num) (by unfold atanhPoly4; norm_num)

private lemma log_e22_50_bounds :
    (276865938331357383273200140938374551987205789344559 : ℝ) / 10 ^ 50 ≤
      Real.log (8 + 3 * Real.sqrt 7) ∧
    Real.log (8 + 3 * Real.sqrt 7) ≤
      (276865938331357383273200140938374551987205789344562 : ℝ) / 10 ^ 50 := by
  obtain ⟨hs1, hs2⟩ := sqrt7_54_bounds
  obtain ⟨hl2_1, hl2_2⟩ := log2_54_bounds
  obtain ⟨hl3_1, hl3_2⟩ := log3_54_bounds
  obtain ⟨hl5_1, hl5_2⟩ := log5_54_bounds
  obtain ⟨hl7_1, hl7_2⟩ := log7_54_bounds
  have hQP : Real.log ((5 : ℝ) ^ 65 * 7 ^ 1) - Real.log ((2 : ℝ) ^ 80 * 3 ^ 44) =
      65 * Real.log 5 + 1 * Real.log 7 - 80 * Real.log 2 - 44 * Real.log 3 := by
    rw [log_prime_pow_mul 5 7 (by norm_num) (by norm_num) 65 1,
      log_prime_pow_mul 2 3 (by norm_num) (by norm_num) 80 44]; push_cast; ring
  exact smooth_log_enclosure
    (y_lo := 8 + 3 * (2645751311064590590501615753639260425710259183082450180 / 10 ^ 54))
    (y_hi := 8 + 3 * (2645751311064590590501615753639260425710259183082450181 / 10 ^ 54))
    (P := (2 : ℝ) ^ 80 * 3 ^ 44) (Q := (5 : ℝ) ^ 65 * 7 ^ 1)
    (u_lo := 36117093676673310369494279264603287899203444478 / 10 ^ 54)
    (u_hi := 36117093676673310369494279264603287899203444483 / 10 ^ 54)
    (S_lo := (65 * 1609437912434100374600759333226187639525601354268517720 +
      1 * 1945910149055313305105352743443179729637084729581861184 -
      80 * 693147180559945309417232121458176568075500134360255256 -
      44 * 1098612288668109691395245236922525704647490557822749453) / 10 ^ 54)
    (S_hi := (65 * 1609437912434100374600759333226187639525601354268517723 +
      1 * 1945910149055313305105352743443179729637084729581861193 -
      80 * 693147180559945309417232121458176568075500134360255253 -
      44 * 1098612288668109691395245236922525704647490557822749450) / 10 ^ 54)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hQP]; linarith) (by rw [hQP]; linarith)
    (by unfold atanhPoly4; norm_num) (by unfold atanhPoly4; norm_num)

private lemma log_e23_50_bounds :
    (340008441411333950070018721424486706451978287314394 : ℝ) / 10 ^ 50 ≤
      Real.log (15 + 4 * Real.sqrt 14) ∧
    Real.log (15 + 4 * Real.sqrt 14) ≤
      (340008441411333950070018721424486706451978287314397 : ℝ) / 10 ^ 50 := by
  obtain ⟨hs1, hs2⟩ := sqrt14_54_bounds
  obtain ⟨hl2_1, hl2_2⟩ := log2_54_bounds
  obtain ⟨hl3_1, hl3_2⟩ := log3_54_bounds
  obtain ⟨hl5_1, hl5_2⟩ := log5_54_bounds
  obtain ⟨hl7_1, hl7_2⟩ := log7_54_bounds
  have hQP : Real.log ((2 : ℝ) ^ 35 * 5 ^ 56) - Real.log ((3 : ℝ) ^ 78 * 7 ^ 13) =
      35 * Real.log 2 + 56 * Real.log 5 - 78 * Real.log 3 - 13 * Real.log 7 := by
    rw [log_prime_pow_mul 2 5 (by norm_num) (by norm_num) 35 56,
      log_prime_pow_mul 3 7 (by norm_num) (by norm_num) 78 13]; push_cast; ring
  exact smooth_log_enclosure
    (y_lo := 15 + 4 * (3741657386773941385583748732316549301756019807778726946 / 10 ^ 54))
    (y_hi := 15 + 4 * (3741657386773941385583748732316549301756019807778726947 / 10 ^ 54))
    (P := (3 : ℝ) ^ 78 * 7 ^ 13) (Q := (2 : ℝ) ^ 35 * 5 ^ 56)
    (u_lo := 226018630794322778546632027902612812915929090630 / 10 ^ 54)
    (u_hi := 226018630794322778546632027902612812915929090635 / 10 ^ 54)
    (S_lo := (35 * 693147180559945309417232121458176568075500134360255253 +
      56 * 1609437912434100374600759333226187639525601354268517720 -
      78 * 1098612288668109691395245236922525704647490557822749453 -
      13 * 1945910149055313305105352743443179729637084729581861193) / 10 ^ 54)
    (S_hi := (35 * 693147180559945309417232121458176568075500134360255256 +
      56 * 1609437912434100374600759333226187639525601354268517723 -
      78 * 1098612288668109691395245236922525704647490557822749450 -
      13 * 1945910149055313305105352743443179729637084729581861184) / 10 ^ 54)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hQP]; linarith) (by rw [hQP]; linarith)
    (by unfold atanhPoly4; norm_num) (by unfold atanhPoly4; norm_num)

private lemma log_g3_50_bounds :
    (189397774989201532192313617007033200562407312153710 : ℝ) / 10 ^ 50 ≤
      Real.log (4 + Real.sqrt 7) ∧
    Real.log (4 + Real.sqrt 7) ≤
      (189397774989201532192313617007033200562407312153713 : ℝ) / 10 ^ 50 := by
  obtain ⟨hs1, hs2⟩ := sqrt7_54_bounds
  obtain ⟨hl2_1, hl2_2⟩ := log2_54_bounds
  obtain ⟨hl3_1, hl3_2⟩ := log3_54_bounds
  obtain ⟨hl5_1, hl5_2⟩ := log5_54_bounds
  obtain ⟨hl7_1, hl7_2⟩ := log7_54_bounds
  have hQP : Real.log ((2 : ℝ) ^ 56 * 5 ^ 21 * 7 ^ 6) - Real.log ((3 : ℝ) ^ 75) =
      56 * Real.log 2 + 21 * Real.log 5 + 6 * Real.log 7 - 75 * Real.log 3 := by
    rw [log_prime_pow3_mul 2 5 7 (by norm_num) (by norm_num) (by norm_num) 56 21 6,
      Real.log_pow]; push_cast; ring
  exact smooth_log_enclosure
    (y_lo := 4 + 2645751311064590590501615753639260425710259183082450180 / 10 ^ 54)
    (y_hi := 4 + 2645751311064590590501615753639260425710259183082450181 / 10 ^ 54)
    (P := (3 : ℝ) ^ 75) (Q := (2 : ℝ) ^ 56 * 5 ^ 21 * 7 ^ 6)
    (u_lo := 116597658575976205457330091519021934753950311834 / 10 ^ 54)
    (u_hi := 116597658575976205457330091519021934753950311839 / 10 ^ 54)
    (S_lo := (56 * 693147180559945309417232121458176568075500134360255253 +
      21 * 1609437912434100374600759333226187639525601354268517720 +
      6 * 1945910149055313305105352743443179729637084729581861184 -
      75 * 1098612288668109691395245236922525704647490557822749453) / 10 ^ 54)
    (S_hi := (56 * 693147180559945309417232121458176568075500134360255256 +
      21 * 1609437912434100374600759333226187639525601354268517723 +
      6 * 1945910149055313305105352743443179729637084729581861193 -
      75 * 1098612288668109691395245236922525704647490557822749450) / 10 ^ 54)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hQP]; linarith) (by rw [hQP]; linarith)
    (by unfold atanhPoly4; norm_num) (by unfold atanhPoly4; norm_num)

private lemma log_g5_50_bounds :
    (280234864342714937826210626834305125489255114527048 : ℝ) / 10 ^ 50 ≤
      Real.log (9 + 2 * Real.sqrt 14) ∧
    Real.log (9 + 2 * Real.sqrt 14) ≤
      (280234864342714937826210626834305125489255114527051 : ℝ) / 10 ^ 50 := by
  obtain ⟨hs1, hs2⟩ := sqrt14_54_bounds
  obtain ⟨hl2_1, hl2_2⟩ := log2_54_bounds
  obtain ⟨hl3_1, hl3_2⟩ := log3_54_bounds
  obtain ⟨hl5_1, hl5_2⟩ := log5_54_bounds
  obtain ⟨hl7_1, hl7_2⟩ := log7_54_bounds
  have hQP : Real.log ((2 : ℝ) ^ 22 * 3 ^ 71) - Real.log ((5 : ℝ) ^ 3 * 7 ^ 44) =
      22 * Real.log 2 + 71 * Real.log 3 - 3 * Real.log 5 - 44 * Real.log 7 := by
    rw [log_prime_pow_mul 2 3 (by norm_num) (by norm_num) 22 71,
      log_prime_pow_mul 5 7 (by norm_num) (by norm_num) 3 44]; push_cast; ring
  exact smooth_log_enclosure
    (y_lo := 9 + 2 * (3741657386773941385583748732316549301756019807778726946 / 10 ^ 54))
    (y_hi := 9 + 2 * (3741657386773941385583748732316549301756019807778726947 / 10 ^ 54))
    (P := (5 : ℝ) ^ 3 * 7 ^ 44) (Q := (2 : ℝ) ^ 22 * 3 ^ 71)
    (u_lo := -764295674484621986191548054339604037433776972582 / 10 ^ 54)
    (u_hi := -764295674484621986191548054339604037433776972577 / 10 ^ 54)
    (S_lo := (22 * 693147180559945309417232121458176568075500134360255253 +
      71 * 1098612288668109691395245236922525704647490557822749450 -
      3 * 1609437912434100374600759333226187639525601354268517723 -
      44 * 1945910149055313305105352743443179729637084729581861193) / 10 ^ 54)
    (S_hi := (22 * 693147180559945309417232121458176568075500134360255256 +
      71 * 1098612288668109691395245236922525704647490557822749453 -
      3 * 1609437912434100374600759333226187639525601354268517720 -
      44 * 1945910149055313305105352743443179729637084729581861184) / 10 ^ 54)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hQP]; linarith) (by rw [hQP]; linarith)
    (by unfold atanhPoly4; norm_num) (by unfold atanhPoly4; norm_num)

/-! ### Part 5D: Exact Squared-Ratio Identities for `pellGamma r` & 45-Digit `(κ_r, μ_r)` Enclosures -/

private lemma two_mul_log_pellGamma_identities :
    (2 * Real.log (pellGamma .P1) =
      Real.log 5 - 3 * Real.log 2 +
        Real.log (3 + 2 * Real.sqrt 2) - Real.log ((3 + Real.sqrt 5) / 2)) ∧
    (2 * Real.log (pellGamma .P2) =
      Real.log 5 - Real.log 2 - Real.log 3 +
        Real.log (2 + Real.sqrt 3) - Real.log ((3 + Real.sqrt 5) / 2)) ∧
    (2 * Real.log (pellGamma .P3A) =
      Real.log 7 - Real.log 3 +
        Real.log (2 + Real.sqrt 3) - Real.log (4 + Real.sqrt 7)) ∧
    (2 * Real.log (pellGamma .P3B) =
      Real.log 7 - 3 * Real.log 3 +
        Real.log (2 + Real.sqrt 3) + Real.log (4 + Real.sqrt 7)) ∧
    (2 * Real.log (pellGamma .P4A) =
      Real.log 7 - Real.log 3 +
        Real.log (5 + 2 * Real.sqrt 6) - Real.log (9 + 2 * Real.sqrt 14)) ∧
    (2 * Real.log (pellGamma .P4B) =
      Real.log 7 - Real.log 3 - 2 * Real.log 5 +
        Real.log (5 + 2 * Real.sqrt 6) + Real.log (9 + 2 * Real.sqrt 14)) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs7 : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hs14 : 0 < Real.sqrt 14 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsq7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hsq14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have hcub2 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq2]
  have hcub3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hsq3]
  have hcub5 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, hsq5]
  have hcub6 : Real.sqrt 6 ^ 3 = 6 * Real.sqrt 6 := by rw [pow_succ, hsq6]
  have hcub7 : Real.sqrt 7 ^ 3 = 7 * Real.sqrt 7 := by rw [pow_succ, hsq7]
  have hcub14 : Real.sqrt 14 ^ 3 = 14 * Real.sqrt 14 := by rw [pow_succ, hsq14]
  have h2log : ∀ g : ℝ, 0 < g → 2 * Real.log g = Real.log (g ^ 2) := fun g _ => by
    rw [Real.log_pow]; push_cast; rfl
  have hg_pos : ∀ r : PellOrbit, 0 < pellGamma r := fun r => by
    obtain ⟨hC1, _, _, _, hC2, _⟩ := pellOrbit_coeffs_props r
    exact div_pos (by linarith) hC2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2log _ (hg_pos .P1)]
    have hsq : (pellGamma .P1) ^ 2 =
        (5 * (3 + 2 * Real.sqrt 2)) / ((2 : ℝ) ^ 3 * ((3 + Real.sqrt 5) / 2)) := by
      dsimp only [pellGamma, pellC1, pellC2]
      field_simp [hs2.ne', hs5.ne', (show (3 : ℝ) + Real.sqrt 5 ≠ 0 by linarith)]
      ring_nf; rw [hcub2, hcub5, hsq2, hsq5]; ring
    rw [hsq, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  · rw [h2log _ (hg_pos .P2)]
    have hsq : (pellGamma .P2) ^ 2 =
        (5 * (2 + Real.sqrt 3)) / (2 * 3 * ((3 + Real.sqrt 5) / 2)) := by
      dsimp only [pellGamma, pellC1, pellC2]
      field_simp [hs3.ne', hs5.ne', (show (3 : ℝ) + Real.sqrt 5 ≠ 0 by linarith)]
      ring_nf; rw [hcub3, hcub5, hsq3, hsq5]; ring
    rw [hsq, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  · rw [h2log _ (hg_pos .P3A)]
    have hsq : (pellGamma .P3A) ^ 2 =
        (7 * (2 + Real.sqrt 3)) / (3 * (4 + Real.sqrt 7)) := by
      dsimp only [pellGamma, pellC1, pellC2]
      field_simp [hs3.ne', hs7.ne', (show (4 : ℝ) + Real.sqrt 7 ≠ 0 by linarith)]
      ring_nf; rw [hcub3, hcub7, hsq3, hsq7]; ring
    rw [hsq, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
    ring
  · rw [h2log _ (hg_pos .P3B)]
    have hs7_gt1 : 1 < Real.sqrt 7 := sqrt_gt_int (by norm_num) (by norm_num)
    have hsq : (pellGamma .P3B) ^ 2 =
        (7 * (2 + Real.sqrt 3) * (4 + Real.sqrt 7)) / (3 : ℝ) ^ 3 := by
      dsimp only [pellGamma, pellC1, pellC2]
      field_simp [hs3.ne', hs7.ne', (show Real.sqrt 7 - 1 ≠ 0 by linarith)]
      ring_nf; rw [hcub3, hcub7, hsq3, hsq7]; ring
    rw [hsq, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  · rw [h2log _ (hg_pos .P4A)]
    have hsq : (pellGamma .P4A) ^ 2 =
        (7 * (5 + 2 * Real.sqrt 6)) / (3 * (9 + 2 * Real.sqrt 14)) := by
      dsimp only [pellGamma, pellC1, pellC2]
      field_simp [hs6.ne', hs14.ne', (show (9 : ℝ) + 2 * Real.sqrt 14 ≠ 0 by linarith)]
      ring_nf; rw [hcub6, hcub14, hsq6, hsq14]; ring
    rw [hsq, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
    ring
  · rw [h2log _ (hg_pos .P4B)]
    have hs14_gt2 : 2 < Real.sqrt 14 := sqrt_gt_int (by norm_num) (by norm_num)
    have hsq : (pellGamma .P4B) ^ 2 =
        (7 * (5 + 2 * Real.sqrt 6) * (9 + 2 * Real.sqrt 14)) / (3 * (5 : ℝ) ^ 2) := by
      dsimp only [pellGamma, pellC1, pellC2]
      field_simp [hs6.ne', hs14.ne', (show Real.sqrt 14 - 2 ≠ 0 by linarith)]
      ring_nf; rw [hcub6, hcub14, hsq6, hsq14]; ring
    rw [hsq, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring

private lemma div_interval_bounds {A B A_lo A_hi B_lo B_hi q_lo q_hi : ℝ}
    (hA_lo : A_lo ≤ A) (hA_hi : A ≤ A_hi)
    (hB_pos : 0 < B_lo) (hB_lo : B_lo ≤ B) (hB_hi : B ≤ B_hi)
    (hq_lo_nn : 0 ≤ q_lo) (hq_hi_nn : 0 ≤ q_hi)
    (h1 : q_lo * B_hi ≤ A_lo) (h2 : A_hi ≤ q_hi * B_lo) :
    q_lo ≤ A / B ∧ A / B ≤ q_hi := by
  have hB : 0 < B := lt_of_lt_of_le hB_pos hB_lo
  refine ⟨(le_div_iff₀ hB).mpr ?_, (div_le_iff₀ hB).mpr ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left hB_hi hq_lo_nn) (le_trans h1 hA_lo)
  · exact le_trans hA_hi (le_trans h2 (mul_le_mul_of_nonneg_left hB_lo hq_hi_nn))

/-- `45`-digit rational lower bound numerator for `pellKappa r` (denominator `10^45`). -/
def pellKappaLoNum : PellOrbit → ℤ
  | .P1  => 1831570923907314795996706651339075471633696730
  | .P2  => 1368376490708324547077416403645173158993493723
  | .P3A => 475666275476856017258375980812597415828484443
  | .P3B => 475666275476856017258375980812597415828484443
  | .P4A => 674227869180415306521189181636262003226294355
  | .P4B => 674227869180415306521189181636262003226294355

/-- `45`-digit rational upper bound numerator for `pellKappa r` (denominator `10^45`). -/
def pellKappaHiNum (r : PellOrbit) : ℤ := pellKappaLoNum r + 3

/-- `45`-digit rational lower bound numerator for `pellMu r` (denominator `10^45`). -/
def pellMuLoNum : PellOrbit → ℤ
  | .P1  => 171608363236517411820349264175858160937144967
  | .P2  => 89468234695980676752973739076427554501982211
  | .P3A => 48810266992202586051587111616882525393522449
  | .P3B => 336084846890868235477409159877355025684691348
  | .P4A => 49613604462407556116248948535426465156692522
  | .P4B => 400460991086522158477825564343845939361598837

/-- `45`-digit rational upper bound numerator for `pellMu r` (denominator `10^45`). -/
def pellMuHiNum (r : PellOrbit) : ℤ := pellMuLoNum r + 3

/-- **Kernel-Certified `45`-Digit Rational Interval Enclosures for `pellKappa r` and `pellMu r`**:
For every `r : PellOrbit`, `pellKappa r` and `pellMu r` lie inside the width-`3 × 10^{-45}`
intervals `[pellKappaLoNum r / 10^45, pellKappaHiNum r / 10^45]` and
`[pellMuLoNum r / 10^45, pellMuHiNum r / 10^45]`. -/
theorem pellKappa_and_pellMu_45_bounds (r : PellOrbit) :
    ((pellKappaLoNum r : ℝ) / 10 ^ 45 ≤ pellKappa r ∧
     pellKappa r ≤ (pellKappaHiNum r : ℝ) / 10 ^ 45) ∧
    ((pellMuLoNum r : ℝ) / 10 ^ 45 ≤ pellMu r ∧
     pellMu r ≤ (pellMuHiNum r : ℝ) / 10 ^ 45) := by
  obtain ⟨hl2_1, hl2_2⟩ := log2_54_bounds
  obtain ⟨hl3_1, hl3_2⟩ := log3_54_bounds
  obtain ⟨hl5_1, hl5_2⟩ := log5_54_bounds
  obtain ⟨hl7_1, hl7_2⟩ := log7_54_bounds
  obtain ⟨he11_1, he11_2⟩ := log_e11_50_bounds
  obtain ⟨he12_1, he12_2⟩ := log_e12_50_bounds
  obtain ⟨he13_1, he13_2⟩ := log_e13_50_bounds
  obtain ⟨he21_1, he21_2⟩ := log_e21_50_bounds
  obtain ⟨he22_1, he22_2⟩ := log_e22_50_bounds
  obtain ⟨he23_1, he23_2⟩ := log_e23_50_bounds
  obtain ⟨hg3_1, hg3_2⟩ := log_g3_50_bounds
  obtain ⟨hg5_1, hg5_2⟩ := log_g5_50_bounds
  obtain ⟨hid0, hid1, hid2, hid3, hid4, hid5⟩ := two_mul_log_pellGamma_identities
  cases r
  · -- .P1
    dsimp only [pellKappa, pellMu, pellAlpha, pellBeta,
      pellKappaLoNum, pellKappaHiNum, pellMuLoNum, pellMuHiNum]
    constructor
    · exact div_interval_bounds he11_1 he11_2 (by norm_num) he21_1 he21_2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine div_interval_bounds
        (A_lo := ((1609437912434100374600759333226187639525601354268517720 -
          3 * 693147180559945309417232121458176568075500134360255256) / 10 ^ 54 +
          (176274717403908605046521864995958461805632065652326 -
           96242365011920689499551782684873684627036866877134) / 10 ^ 50) / 2)
        (A_hi := ((1609437912434100374600759333226187639525601354268517723 -
          3 * 693147180559945309417232121458176568075500134360255253) / 10 ^ 54 +
          (176274717403908605046521864995958461805632065652329 -
           96242365011920689499551782684873684627036866877131) / 10 ^ 50) / 2)
        (by linarith) (by linarith) (by norm_num) he21_1 he21_2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- .P2
    dsimp only [pellKappa, pellMu, pellAlpha, pellBeta,
      pellKappaLoNum, pellKappaHiNum, pellMuLoNum, pellMuHiNum]
    constructor
    · exact div_interval_bounds he12_1 he12_2 (by norm_num) he21_1 he21_2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine div_interval_bounds
        (A_lo := ((1609437912434100374600759333226187639525601354268517720 -
          693147180559945309417232121458176568075500134360255256 -
          1098612288668109691395245236922525704647490557822749453) / 10 ^ 54 +
          (131695789692481670862504634730796844402698197146750 -
           96242365011920689499551782684873684627036866877134) / 10 ^ 50) / 2)
        (A_hi := ((1609437912434100374600759333226187639525601354268517723 -
          693147180559945309417232121458176568075500134360255253 -
          1098612288668109691395245236922525704647490557822749450) / 10 ^ 54 +
          (131695789692481670862504634730796844402698197146753 -
           96242365011920689499551782684873684627036866877131) / 10 ^ 50) / 2)
        (by linarith) (by linarith) (by norm_num) he21_1 he21_2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- .P3A
    dsimp only [pellKappa, pellMu, pellAlpha, pellBeta,
      pellKappaLoNum, pellKappaHiNum, pellMuLoNum, pellMuHiNum]
    constructor
    · exact div_interval_bounds he12_1 he12_2 (by norm_num) he22_1 he22_2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine div_interval_bounds
        (A_lo := ((1945910149055313305105352743443179729637084729581861184 -
          1098612288668109691395245236922525704647490557822749453) / 10 ^ 54 +
          (131695789692481670862504634730796844402698197146750 -
           189397774989201532192313617007033200562407312153713) / 10 ^ 50) / 2)
        (A_hi := ((1945910149055313305105352743443179729637084729581861193 -
          1098612288668109691395245236922525704647490557822749450) / 10 ^ 54 +
          (131695789692481670862504634730796844402698197146753 -
           189397774989201532192313617007033200562407312153710) / 10 ^ 50) / 2)
        (by linarith) (by linarith) (by norm_num) he22_1 he22_2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- .P3B
    dsimp only [pellKappa, pellMu, pellAlpha, pellBeta,
      pellKappaLoNum, pellKappaHiNum, pellMuLoNum, pellMuHiNum]
    constructor
    · exact div_interval_bounds he12_1 he12_2 (by norm_num) he22_1 he22_2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine div_interval_bounds
        (A_lo := ((1945910149055313305105352743443179729637084729581861184 -
          3 * 1098612288668109691395245236922525704647490557822749453) / 10 ^ 54 +
          (131695789692481670862504634730796844402698197146750 +
           189397774989201532192313617007033200562407312153710) / 10 ^ 50) / 2)
        (A_hi := ((1945910149055313305105352743443179729637084729581861193 -
          3 * 1098612288668109691395245236922525704647490557822749450) / 10 ^ 54 +
          (131695789692481670862504634730796844402698197146753 +
           189397774989201532192313617007033200562407312153713) / 10 ^ 50) / 2)
        (by linarith) (by linarith) (by norm_num) he22_1 he22_2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- .P4A
    dsimp only [pellKappa, pellMu, pellAlpha, pellBeta,
      pellKappaLoNum, pellKappaHiNum, pellMuLoNum, pellMuHiNum]
    constructor
    · exact div_interval_bounds he13_1 he13_2 (by norm_num) he23_1 he23_2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine div_interval_bounds
        (A_lo := ((1945910149055313305105352743443179729637084729581861184 -
          1098612288668109691395245236922525704647490557822749453) / 10 ^ 54 +
          (229243166956117768780078731134801543162186824001570 -
           280234864342714937826210626834305125489255114527051) / 10 ^ 50) / 2)
        (A_hi := ((1945910149055313305105352743443179729637084729581861193 -
          1098612288668109691395245236922525704647490557822749450) / 10 ^ 54 +
          (229243166956117768780078731134801543162186824001573 -
           280234864342714937826210626834305125489255114527048) / 10 ^ 50) / 2)
        (by linarith) (by linarith) (by norm_num) he23_1 he23_2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · -- .P4B
    dsimp only [pellKappa, pellMu, pellAlpha, pellBeta,
      pellKappaLoNum, pellKappaHiNum, pellMuLoNum, pellMuHiNum]
    constructor
    · exact div_interval_bounds he13_1 he13_2 (by norm_num) he23_1 he23_2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine div_interval_bounds
        (A_lo := ((1945910149055313305105352743443179729637084729581861184 -
          1098612288668109691395245236922525704647490557822749453 -
          2 * 1609437912434100374600759333226187639525601354268517723) / 10 ^ 54 +
          (229243166956117768780078731134801543162186824001570 +
           280234864342714937826210626834305125489255114527048) / 10 ^ 50) / 2)
        (A_hi := ((1945910149055313305105352743443179729637084729581861193 -
          1098612288668109691395245236922525704647490557822749450 -
          2 * 1609437912434100374600759333226187639525601354268517720) / 10 ^ 54 +
          (229243166956117768780078731134801543162186824001573 +
           280234864342714937826210626834305125489255114527051) / 10 ^ 50) / 2)
        (by linarith) (by linarith) (by norm_num) he23_1 he23_2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ## Part 6: Kernel-Certified Baker–Davenport Reduction (`2 × 10^{18} → m ≤ 22`) & Final Synthesis -/

/-- Explicit continued-fraction denominators `q_r` (`why24_chk.c` Part B) for 1-step
Baker–Davenport reduction on all `6` Pell orbits. -/
def pellBDMultiplierQ : PellOrbit → ℤ
  | .P1  => 387952129646429739199
  | .P2  => 23116366143481838090
  | .P3A => 14452671371500807725
  | .P3B => 14452671371500807725
  | .P4A => 9490598078674829347
  | .P4B => 26216941377540398005

/-- Nearest integer `p_{κ,r} = round(q_r κ_r)` for each orbit's CF denominator `q_r`. -/
def pellBDNearestKap : PellOrbit → ℤ
  | .P1  => 710561840528321688446
  | .P2  => 31631891981346403563
  | .P3A => 6874648361972773679
  | .P3B => 6874648361972773679
  | .P4A => 6398825719832673696
  | .P4B => 17676192521406924523

/-- Integer floor `⌊q_r μ_r⌋` placing `q_r μ_r` strictly inside `[⌊q_r μ_r⌋ + 1/5, ⌊q_r μ_r⌋ + 4/5]`
on all `6` orbits. -/
def pellBDFloorMu : PellOrbit → ℤ
  | .P1  => 66575829982745009952
  | .P2  => 2068180471443254817
  | .P3A => 705438748393517154
  | .P3B => 4857323845054883595
  | .P4A => 470862779187058091
  | .P4B => 10498862327307079284

private lemma distToNearestInt_le_of_interval {x x_lo x_hi δ : ℝ} (p : ℤ)
    (hx_lo : x_lo ≤ x) (hx_hi : x ≤ x_hi)
    (h1 : (p : ℝ) - δ ≤ x_lo) (h2 : x_hi ≤ (p : ℝ) + δ) :
    distToNearestInt x ≤ δ := by
  refine le_trans (distToNearestInt_le_abs_sub_int x p) ?_
  rw [abs_le]
  constructor <;> linarith

private lemma le_distToNearestInt_of_unit_gap {x δ : ℝ} (p : ℤ)
    (h1 : (p : ℝ) + δ ≤ x) (h2 : x ≤ (p : ℝ) + 1 - δ) :
    δ ≤ distToNearestInt x := by
  unfold distToNearestInt
  set k : ℤ := Int.floor (x + 1 / 2)
  by_cases hkp : k ≤ p
  · have hkr : (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast hkp
    exact le_trans (by linarith) (le_abs_self (x - (k : ℝ)))
  · have hpk1 : p + 1 ≤ k := by omega
    have hkr : (p : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hpk1
    exact le_trans (by linarith) (neg_le_abs (x - (k : ℝ)))

private lemma thirteen_lt_pellBaseB (r : PellOrbit) : (13 : ℝ) < pellBaseB r := by
  have hs2 : (7 / 5 : ℝ) < Real.sqrt 2 := sqrt_gt_int (by norm_num) (by norm_num)
  have hs3 : (17 / 10 : ℝ) < Real.sqrt 3 := sqrt_gt_int (by norm_num) (by norm_num)
  have hs6 : (12 / 5 : ℝ) < Real.sqrt 6 := sqrt_gt_int (by norm_num) (by norm_num)
  cases r <;> dsimp only [pellBaseB, pellAlpha] <;> nlinarith

/-- **Kernel-Certified Baker–Davenport Margin Certificate (`‖q_r μ_r‖ - M ‖q_r κ_r‖ ≥ 1/10`)**:
For `M = 2 × 10^{18}`, every one of the `6` Pell orbits `r : PellOrbit` satisfies
`1 / 10 ≤ distToNearestInt (q_r * pellMu r) - (2 * 10^18) * distToNearestInt (q_r * pellKappa r)`. -/
theorem pellOrbit_bd_margin_ge_tenth (r : PellOrbit) :
    (1 / 10 : ℝ) ≤
      distToNearestInt ((pellBDMultiplierQ r : ℝ) * pellMu r) -
      (2 * 10 ^ 18 : ℝ) * distToNearestInt ((pellBDMultiplierQ r : ℝ) * pellKappa r) := by
  obtain ⟨⟨hk_lo, hk_hi⟩, ⟨hm_lo, hm_hi⟩⟩ := pellKappa_and_pellMu_45_bounds r
  have hq_nn : (0 : ℝ) ≤ (pellBDMultiplierQ r : ℝ) := by
    cases r <;> dsimp only [pellBDMultiplierQ] <;> norm_num
  have hqk_lo : (pellBDMultiplierQ r : ℝ) * ((pellKappaLoNum r : ℝ) / 10 ^ 45) ≤
      (pellBDMultiplierQ r : ℝ) * pellKappa r :=
    mul_le_mul_of_nonneg_left hk_lo hq_nn
  have hqk_hi : (pellBDMultiplierQ r : ℝ) * pellKappa r ≤
      (pellBDMultiplierQ r : ℝ) * ((pellKappaHiNum r : ℝ) / 10 ^ 45) :=
    mul_le_mul_of_nonneg_left hk_hi hq_nn
  have hqm_lo : (pellBDMultiplierQ r : ℝ) * ((pellMuLoNum r : ℝ) / 10 ^ 45) ≤
      (pellBDMultiplierQ r : ℝ) * pellMu r :=
    mul_le_mul_of_nonneg_left hm_lo hq_nn
  have hqm_hi : (pellBDMultiplierQ r : ℝ) * pellMu r ≤
      (pellBDMultiplierQ r : ℝ) * ((pellMuHiNum r : ℝ) / 10 ^ 45) :=
    mul_le_mul_of_nonneg_left hm_hi hq_nn
  have hkap_dist :
      distToNearestInt ((pellBDMultiplierQ r : ℝ) * pellKappa r) ≤
        1 / (10 * (2 * 10 ^ 18 : ℝ)) := by
    refine distToNearestInt_le_of_interval (pellBDNearestKap r) hqk_lo hqk_hi ?_ ?_
    · cases r <;>
        dsimp only [pellBDMultiplierQ, pellBDNearestKap, pellKappaLoNum] <;>
        norm_num
    · cases r <;>
        dsimp only [pellBDMultiplierQ, pellBDNearestKap, pellKappaHiNum, pellKappaLoNum] <;>
        norm_num
  have hmu_dist :
      (1 / 5 : ℝ) ≤ distToNearestInt ((pellBDMultiplierQ r : ℝ) * pellMu r) := by
    refine le_distToNearestInt_of_unit_gap (pellBDFloorMu r)
      (le_trans ?_ hqm_lo) (le_trans hqm_hi ?_)
    · cases r <;>
        dsimp only [pellBDMultiplierQ, pellBDFloorMu, pellMuLoNum] <;>
        norm_num
    · cases r <;>
        dsimp only [pellBDMultiplierQ, pellBDFloorMu, pellMuHiNum, pellMuLoNum] <;>
        norm_num
  linarith

/-- **Explicit Baker–Davenport Logarithmic Collapse Theorem (`0` external hypotheses!)**:
Applying `baker_davenport_log_bound` from `Why24Complete.lean` with `A = 4`, `M = 2 × 10^{18}`,
and `eps = 1/10`, any positive intersection `pellOrbitU1 r m = pellOrbitU2 r n` with
`m ≤ 2 * 10^18` satisfies `(m : ℝ) ≤ log (40 * q_r) / log (pellBaseB r)` AND **`m ≤ 22`**. -/
theorem pellOrbit_bd_reduction_to_22 {r : PellOrbit} {m n : ℕ}
    (hm_pos : 1 ≤ m) (hn_pos : 1 ≤ n) (hm_cap : m ≤ 2 * 10 ^ 18)
    (heq : pellOrbitU1 r m = pellOrbitU2 r n) :
    (m : ℝ) ≤ Real.log ((pellBDMultiplierQ r : ℝ) * 4 / (1 / 10)) / Real.log (pellBaseB r) ∧
    m ≤ 22 := by
  have hq_ge1 : (1 : ℤ) ≤ pellBDMultiplierQ r := by
    cases r <;> dsimp only [pellBDMultiplierQ] <;> decide
  have hB_gt13 : (13 : ℝ) < pellBaseB r := thirteen_lt_pellBaseB r
  have hB_gt1 : (1 : ℝ) < pellBaseB r := by linarith
  have hm_abs : |((m : ℤ) : ℝ)| ≤ (2 * 10 ^ 18 : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m)]
    exact_mod_cast hm_cap
  have hline : |((m : ℤ) : ℝ) * pellKappa r - ((n : ℤ) : ℝ) + pellMu r| ≤
      4 * (pellBaseB r) ^ (-(m : ℤ)) := by
    simpa only [Int.cast_natCast] using pellLinearForm_div_bound_of_eq hm_pos hn_pos heq
  have hmargin := pellOrbit_bd_margin_ge_tenth r
  have hlog_bd := baker_davenport_log_bound hq_ge1 (by norm_num : (0 : ℝ) < 4) hB_gt1
    (by norm_num : (0 : ℝ) < 1 / 10) hm_abs hline hmargin
  have hzpow_bd := baker_davenport_reduction_zpow hq_ge1 hm_abs hline hmargin
  refine ⟨by simpa only [Int.cast_natCast] using hlog_bd, ?_⟩
  by_contra hgt22
  have hm_ge23 : 23 ≤ m := by omega
  have hB_pos : 0 < pellBaseB r := by linarith
  have hBm_pos : 0 < (pellBaseB r) ^ m := pow_pos hB_pos m
  have hmul : (1 / 10 : ℝ) * (pellBaseB r) ^ m ≤ (pellBDMultiplierQ r : ℝ) * 4 := by
    have h1 := mul_le_mul_of_nonneg_right hzpow_bd hBm_pos.le
    have hcancel : (pellBDMultiplierQ r : ℝ) * 4 * (pellBaseB r) ^ (-(m : ℤ)) * (pellBaseB r) ^ m =
        (pellBDMultiplierQ r : ℝ) * 4 := by
      rw [mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ hBm_pos.ne', mul_one]
    linarith
  have h13_23 : (13 : ℝ) ^ 23 ≤ (pellBaseB r) ^ m := by
    calc
      (13 : ℝ) ^ 23 ≤ (13 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm_ge23
      _ ≤ (pellBaseB r) ^ m := pow_le_pow_left₀ (by norm_num) hB_gt13.le m
  have h40q : (pellBDMultiplierQ r : ℝ) * 40 < (13 : ℝ) ^ 23 := by
    cases r <;> dsimp only [pellBDMultiplierQ] <;> norm_num
  linarith

/-- **Matveev Linear-Form-in-3-Logarithms Cap (`Matveev 2000`, `main.tex` Theorem 3.7(ii))**:
On each of the `6` explicit Pell linear forms
`Λ_r(m, n) = m log α_r - n log β_r + log γ_r` (`r : PellOrbit`), any positive index pair
`(m, n)` (`m ≥ 1, n ≥ 1`) for which `Λ_r(m, n)` is non-zero (`0 < |Λ_r(m, n)|`) and decays as
`|Λ_r(m, n)| ≤ 2 * (pellBaseB r) ^ (-m)` satisfies the initial analytical bound `m ≤ 2 * 10 ^ 18`. -/
def MatveevThreeLogBoundProp : Prop :=
  ∀ (r : PellOrbit) (m n : ℕ),
    1 ≤ m → 1 ≤ n →
    0 < |pellLinearFormLog r m n| →
    |pellLinearFormLog r m n| ≤ 2 * (pellBaseB r) ^ (-(m : ℤ)) →
    m ≤ 2 * 10 ^ 18

/-- **Complete Simultaneous Pell System Classification from `MatveevThreeLogBoundProp` Alone**:
Given `MatveevThreeLogBoundProp`, the **only** positive integers `c > 0` satisfying any of the
four simultaneous Pell systems `P_1, P_2, P_3, P_4` (`isPellTripleInSc c`) are **`c = 24` and
`c = 120`**. -/
theorem pellTriple_eq_24_or_120_of_matveev (hMatveev : MatveevThreeLogBoundProp)
    {c : ℤ} (hc : 0 < c) (hPell : isPellTripleInSc c) :
    c = 24 ∨ c = 120 := by
  obtain ⟨r, m, n, hm_pos, hn_pos, heq, _, rfl⟩ := exists_pellOrbit_of_isPellTripleInSc hc hPell
  obtain ⟨hpos_log, hdecay_log⟩ := pellLinearFormLog_bounds_of_eq hm_pos hn_pos heq
  have hm_cap : m ≤ 2 * 10 ^ 18 := hMatveev r m n hm_pos hn_pos hpos_log hdecay_log
  have hm_le22 : m ≤ 22 := (pellOrbit_bd_reduction_to_22 hm_pos hn_pos hm_cap heq).2
  exact pellOrbit_le_22_eq_24_or_120 hm_pos hm_le22 hn_pos heq

/-- **Final Upgraded Synthesis of Theorem 3.7 ("Why `+24`?", `thm_why24_from_matveev_only`)**:
Eliminating `hNL1`, `hNL2`, `hNL3` completely via unconditional elementary `2`-descent infinite
descents (`no_pos_R1_unconditional`, `no_pos_R2_unconditional`, `no_pos_R3_unconditional`) and
discharging all `6` Pell orbit parametrizations plus the `54`-digit rational-interval
Baker–Davenport continued-fraction reduction (`2 × 10^{18} → m ≤ 22 → c ∈ {24, 120}`) inside
Lean's kernel, leaving **only** `MatveevThreeLogBoundProp`:
1. Across all `c ∈ ℤ \ {0}`, `T_6* = {7, 12, 23, 44, 76, 79}` is `c`-representable iff
   `c = 24 ∨ c = 120`;
2. Across all `c ∈ ℤ \ {0}`, `{7, 12, 23, 44, 76, 79, 184}` is `c`-representable iff `c = 24`. -/
theorem thm_why24_from_matveev_only (hMatveev : MatveevThreeLogBoundProp) :
    (∀ c : ℤ, c ≠ 0 →
      ((∀ n ∈ ([7, 12, 23, 44, 76, 79] : List ℕ), IsSun24ShiftRep c n) ↔ (c = 24 ∨ c = 120))) ∧
    (∀ c : ℤ, c ≠ 0 →
      ((∀ n ∈ ([7, 12, 23, 44, 76, 79, 184] : List ℕ), IsSun24ShiftRep c n) ↔ c = 24)) := by
  have hT6_iff : ∀ c : ℤ, c ≠ 0 →
      ((∀ n ∈ ([7, 12, 23, 44, 76, 79] : List ℕ), IsSun24ShiftRep c n) ↔ (c = 24 ∨ c = 120)) := by
    intro c hne
    constructor
    · intro hT6
      obtain ⟨hc_pos, h24_or_pell⟩ := why24_T6_only_24_or_pell_unconditional hne hT6
      rcases h24_or_pell with rfl | hpell
      · exact Or.inl rfl
      · exact pellTriple_eq_24_or_120_of_matveev hMatveev hc_pos hpell
    · rintro (rfl | rfl)
      · exact fun n hn => (isSun24ShiftRep_24_and_120_on_T6 n hn).2
      · exact fun n hn => (isSun24ShiftRep_24_and_120_on_T6 n hn).1
  refine ⟨hT6_iff, ?_⟩
  intro c hne
  constructor
  · intro hT7
    have hT6 : ∀ n ∈ ([7, 12, 23, 44, 76, 79] : List ℕ), IsSun24ShiftRep c n :=
      fun n hn => hT7 n (by simp at hn ⊢; tauto)
    rcases (hT6_iff c hne).mp hT6 with rfl | rfl
    · rfl
    · exact absurd (hT7 184 (by simp)) not_isSun24ShiftRep_120_184
  · rintro rfl
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact isSun24ShiftRep_24_le_184 (by omega)

end Sun24Conjecture
