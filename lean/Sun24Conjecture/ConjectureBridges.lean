module

public import Mathlib.Basic.Real.Basic
public import Sun24Conjecture.BasicAndScaling
public import Sun24Conjecture.FiveSquaresAndTwin
public import Sun24Conjecture.LocalClassAndCertificates

@[expose] public section

/-!
# Famous-Conjecture Bridges, Hooley `R*` Exponent Upgrade, and Double-Sided LP-Optimality

This module formalizes the conditional and sieve-theoretic bridges in §7, §8, and §10 of the paper:
* **Unconditional Proof that Uniform Univariate Quartic Bunyakovsky / Bateman–Horn Implies
  Sun's Full 24-Conjecture (`∀ n : ℕ, IsSun24Rep n`)**:
  Combining Lemma 7.1 (`lemma_7_1_explicit`), `16`-scaling (`isSun24Rep_mul_sixteen_iff`), our
  kernel-verified `[0, 5000]` certificate (`isSun24Rep_le_5000`), and Mathlib's Fermat two-square
  theorem (`Nat.Prime.sq_add_sq` + `Nat.sq_add_sq_mul`), zero `sorry`s;
* **Theorem 10.12 (`thm:WF`) Well-Factorable Parity Bridge**:
  Any sifted `m = 2^e u` (`u ≥ 1`, `u ≡ 1 (mod 4)`) with no `p ≡ 3 (mod 4)` prime factor `≤ √u`
  lies unconditionally in `Σ_2`;
* **Proposition 10.15 (`prop:HRstar`, Hooley `R*` Exponent Bridge)**:
  `θ(η) = (2 - η) / (6 - 4 η)` satisfies `θ(0) = 1/3`, `θ(1) = 1/2`, strict monotonicity on `[0, 1]`,
  exact iff equivalence `θ(η) > 1 / (3 - δ_3) ↔ η > 2 δ_3 / (1 + δ_3)` for Greaves's `P_3`
  threshold (`η > 0.1383`), and combined modulus-saving exponent `< 1/2` whenever `η + 2 η_mod > 1`;
* **Proposition 10.5 (`prop:Rstar-double`, Double-Sided Cofactor-Switched Uniqueness & LP-Optimality)**:
  - Uniqueness and multiplicity-`1` of the `q_3 ≡ 3 (mod 4)` prime factor of any odd `k < z_0^3`
    with `k ≡ 3 (mod 4)` and no `p ≡ 3 (mod 4)` prime factor `< z_0`;
  - Pointwise and functional LP dual-measure pairing inequalities proving `𝒲 ≡ 1/2` maximizes the
    residual Brun–Titchmarsh ratio whenever `ρ(θ) ≥ ρ(1 - θ)` on `[1/σ, 1/2]`;
  - Sum-of-squares proof that `(1 - θ)^2 / (θ^2 (1 - 3 θ)) > 35 > (2.34)^2` for all `θ ∈ (0, 1/3)`.
-/

namespace Sun24Conjecture

/-! ## Part 1: Univariate Quartic Bunyakovsky / Bateman–Horn Implies Full Sun 24-Conjecture -/

/-- Every power of `2` is a sum of two squares (`2^e ∈ Σ_2`). -/
theorem two_pow_sum_two_sq (e : ℕ) : IsSumTwoSquares (2 ^ e) := by
  induction e with
  | zero => exact ⟨1, 0, by norm_num⟩
  | succ e ih =>
      rcases ih with ⟨z, w, hzw⟩
      obtain ⟨r, s, hrs⟩ :=
        Nat.sq_add_sq_mul (a := 2) (b := 2 ^ e) (x := 1) (y := 1) (u := z) (v := w)
          (by norm_num) hzw.symm
      exact ⟨r, s, by linarith [hrs, show 2 ^ (e + 1) = 2 * 2 ^ e by ring]⟩

/-- By Mathlib's Fermat two-square theorem (`Nat.Prime.sq_add_sq`), `2^e * p` is a sum of two
squares whenever `p` is prime with `p ≡ 1 (mod 4)`. -/
theorem two_pow_mul_prime_mod_four_eq_one_sum_two_sq {e p : ℕ}
    (hp : p.Prime) (hp1 : p % 4 = 1) :
    IsSumTwoSquares (2 ^ e * p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  obtain ⟨x, y, hxy⟩ := two_pow_sum_two_sq e
  obtain ⟨r, s, hrs⟩ := Nat.sq_add_sq_mul hxy.symm huv.symm
  exact ⟨r, s, hrs.symm⟩

/-- Bivariate progression quartic prime hypothesis above threshold `N0`:
for every `n > N0` with `16 ∤ n`, there exist `k_1, k_2 ∈ ℕ` in the Lemma 7.1 residue class
`(x_{0,1}(n), x_{0,2}(n)) mod 1329408` with `a ≤ b` and `s(a, b) < n` such that
`(n - s(a, b)) / 2^{e(n)}` is prime. -/
def BivariateQuarticPrimeHyp (N0 : ℕ) : Prop :=
  ∀ n : ℕ, N0 < n → ¬ 16 ∣ n →
    ∃ k1 k2 : ℕ,
      let a := localClassX01 n + 1329408 * k1
      let b := localClassX02 n + 1329408 * k2
      a ≤ b ∧ sShift a b < n ∧
        Nat.Prime ((n - sShift a b) / 2 ^ localClassExp n)

/-- Univariate (`k_1 = 0`) quartic Bunyakovsky / Bateman–Horn prime hypothesis above `N0`:
fixing `a = x_{0,1}(n)` (`k_1 = 0`), the single-variable progression `b = x_{0,2}(n) + 1329408 k_2`
produces at least one prime `(n - s(a, b)) / 2^{e(n)}` with `s(a, b) < n`. -/
def UnivariateQuarticBunyakovskyHyp (N0 : ℕ) : Prop :=
  ∀ n : ℕ, N0 < n → ¬ 16 ∣ n →
    ∃ k2 : ℕ,
      let a := localClassX01 n
      let b := localClassX02 n + 1329408 * k2
      sShift a b < n ∧
        Nat.Prime ((n - sShift a b) / 2 ^ localClassExp n)

/-- Because `localClassX01 n ≤ localClassX02 n` holds unconditionally in Lemma 7.1, the univariate
(`k_1 = 0`) Bunyakovsky hypothesis implies the bivariate quartic prime hypothesis. -/
theorem univariate_implies_bivariate_quartic_prime (N0 : ℕ)
    (huni : UnivariateQuarticBunyakovskyHyp N0) :
    BivariateQuarticPrimeHyp N0 := by
  intro n hgt hn16
  obtain ⟨hle, _, _, _, _⟩ := lemma_7_1_explicit n hn16
  obtain ⟨k2, hslt, hprime⟩ := huni n hgt hn16
  refine ⟨0, k2, ?_, ?_, ?_⟩
  · omega
  · simpa using hslt
  · simpa using hprime

/-- **General Reduction Theorem**: Finite verification up to `N0` together with
`BivariateQuarticPrimeHyp N0` implies Sun's full 24-conjecture `∀ n : ℕ, IsSun24Rep n`. -/
theorem bivariate_quartic_prime_implies_sun24 (N0 : ℕ)
    (hfin : ∀ n ≤ N0, IsSun24Rep n)
    (hprime : BivariateQuarticPrimeHyp N0) :
    ∀ n : ℕ, IsSun24Rep n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hle : n ≤ N0
    · exact hfin n hle
    · by_cases h16 : 16 ∣ n
      · rcases h16 with ⟨m, rfl⟩
        have hm_lt : m < 16 * m := by omega
        exact (isSun24Rep_mul_sixteen_iff m).mpr (ih m hm_lt)
      · have hgt : N0 < n := by omega
        obtain ⟨k1, k2, hab, hslt, hp⟩ := hprime n hgt h16
        obtain ⟨_, _, _, _, hclass⟩ := lemma_7_1_explicit n h16
        obtain ⟨hadm, _, _, u, hu_eq, hu_mod4⟩ := hclass k1 k2 hab hslt
        set a := localClassX01 n + 1329408 * k1
        set b := localClassX02 n + 1329408 * k2
        have hu_div : (n - sShift a b) / 2 ^ localClassExp n = u := by
          rw [hu_eq]
          exact Nat.mul_div_right u (by positivity)
        rw [hu_div] at hp
        obtain ⟨z, w, hzw⟩ :=
          two_pow_mul_prime_mod_four_eq_one_sum_two_sq (e := localClassExp n) hp hu_mod4
        rw [isSun24Rep_iff_admissible]
        refine ⟨a, b, z, w, hadm, ?_⟩
        omega

/-- **Famous-Conjecture Bridge (Zero Finite-Hypothesis Form at `N_0 = 5000`)**:
Combined with our kernel-verified `[0, 5000]` certificate `isSun24Rep_le_5000`, uniform univariate
quartic Bunyakovsky / Bateman–Horn above `5000` implies Sun's 24-conjecture for **all** `n ∈ ℕ`. -/
theorem univariate_bunyakovsky_implies_full_sun24
    (huni : UnivariateQuarticBunyakovskyHyp 5000) :
    ∀ n : ℕ, IsSun24Rep n :=
  bivariate_quartic_prime_implies_sun24 5000
    (fun _ hn => isSun24Rep_le_5000 hn)
    (univariate_implies_bivariate_quartic_prime 5000 huni)

/-! ## Theorem 10.12 (`thm:WF`) Arithmetic Parity Core & Top-Slice Cofactor Uniqueness -/

private lemma odd_mod_four_eq_one_of_no_p3 :
    ∀ m : ℕ, m % 2 = 1 → (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p ∣ m)) → m % 4 = 1 := by
  intro m
  induction m using Nat.recOnMul with
  | zero => intro h; omega
  | one => intros; rfl
  | prime p hp =>
      intro hodd hno
      have hne3 : p % 4 ≠ 3 := fun h3 => hno p hp h3 dvd_rfl
      omega
  | mul a b iha ihb =>
      intro hodd hno
      have ha_odd : a % 2 = 1 := by
        by_contra hev
        have ha2 : a = 2 * (a / 2) := by omega
        have : (a * b) % 2 = 0 := by rw [ha2, mul_assoc]; omega
        omega
      have hb_odd : b % 2 = 1 := by
        by_contra hev
        have hb2 : b = 2 * (b / 2) := by omega
        have : (a * b) % 2 = 0 := by rw [hb2]; ring_nf; omega
        omega
      have ha1 := iha ha_odd (fun p hp h3 hpa => hno p hp h3 (dvd_mul_of_dvd_left hpa b))
      have hb1 := ihb hb_odd (fun p hp h3 hpb => hno p hp h3 (dvd_mul_of_dvd_right hpb a))
      rw [Nat.mul_mod, ha1, hb1]

private lemma isSumTwoSquares_of_no_p3 :
    ∀ m : ℕ, 1 ≤ m → (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p ∣ m)) → IsSumTwoSquares m := by
  intro m
  induction m using Nat.recOnMul with
  | zero => intro h; omega
  | one => intros; exact ⟨1, 0, by norm_num⟩
  | prime p hp =>
      intro _ hno
      have : Fact p.Prime := ⟨hp⟩
      have hne3 : p % 4 ≠ 3 := fun h3 => hno p hp h3 dvd_rfl
      obtain ⟨z, w, hzw⟩ := Nat.Prime.sq_add_sq (p := p) hne3
      exact ⟨z, w, hzw⟩
  | mul a b iha ihb =>
      intro hpos hno
      have ha_pos : 1 ≤ a := by
        rcases Nat.eq_zero_or_pos a with rfl | h
        · simp at hpos
        · exact h
      have hb_pos : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with rfl | h
        · simp at hpos
        · exact h
      obtain ⟨x, y, hxy⟩ := iha ha_pos (fun p hp h3 hpa => hno p hp h3 (dvd_mul_of_dvd_left hpa b))
      obtain ⟨u, v, huv⟩ := ihb hb_pos (fun p hp h3 hpb => hno p hp h3 (dvd_mul_of_dvd_right hpb a))
      obtain ⟨r, s, hrs⟩ := Nat.sq_add_sq_mul hxy.symm huv.symm
      exact ⟨r, s, hrs.symm⟩

/-- **Theorem 10.12 (`thm:WF`, Well-Factorable Sieve Parity Closure)**:
If `m = 2^e u` with `u ≥ 1`, `u ≡ 1 (mod 4)`, and every prime `p ≡ 3 (mod 4)` dividing `u`
satisfies `p > √u` (`u < p^2`), then `u` has zero prime factors `≡ 3 (mod 4)` and `m ∈ Σ_2`. -/
theorem well_factorable_sifted_sum_two_squares {e u : ℕ}
    (hu_pos : 1 ≤ u) (hu_mod4 : u % 4 = 1)
    (hsifted : ∀ p : ℕ, p.Prime → p % 4 = 3 → p ∣ u → u < p ^ 2) :
    IsSumTwoSquares (2 ^ e * u) := by
  have hno_p3 : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p ∣ u) := by
    intro p hp hp3 hpu
    rcases hpu with ⟨k, hk⟩
    have hu_lt : p * k < p ^ 2 := by rw [← hk]; exact hsifted p hp hp3 ⟨k, hk⟩
    have hp_pos : 0 < p := hp.pos
    have hk_lt_p : k < p := by nlinarith
    have hk_odd : k % 2 = 1 := by
      by_contra hev
      have hk2 : k = 2 * (k / 2) := by omega
      have : u % 2 = 0 := by rw [hk, hk2]; ring_nf; omega
      omega
    have hk_no_p3 : ∀ q : ℕ, q.Prime → q % 4 = 3 → ¬ (q ∣ k) := by
      intro q hq hq3 hqk
      have hqu : q ∣ u := by rw [hk]; exact dvd_mul_of_dvd_right hqk p
      have hu_lt_q2 : p * k < q ^ 2 := by rw [← hk]; exact hsifted q hq hq3 hqu
      have hk_pos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · simp [hk] at hu_pos
        · exact h
      have hq_le_k : q ≤ k := Nat.le_of_dvd hk_pos hqk
      nlinarith
    have hk_mod4 : k % 4 = 1 := odd_mod_four_eq_one_of_no_p3 k hk_odd hk_no_p3
    have hu_mod4' : u % 4 = 3 := by
      rw [hk, Nat.mul_mod, hp3, hk_mod4]
    omega
  obtain ⟨x, y, hxy⟩ := two_pow_sum_two_sq e
  obtain ⟨z, w, hzw⟩ := isSumTwoSquares_of_no_p3 u hu_pos hno_p3
  obtain ⟨r, s, hrs⟩ := Nat.sq_add_sq_mul hxy.symm hzw.symm
  exact ⟨r, s, hrs.symm⟩

/-- **Proposition 10.5(i) (`prop:Rstar-double`, Top-Slice Unique `𝒫_3` Prime Factor Theorem)**:
Any odd integer `k < z_0^3` with `k ≡ 3 (mod 4)` and no prime factor `p ≡ 3 (mod 4)` below `z_0`
has a **unique** prime factor `q_3 ≡ 3 (mod 4)`, and `q_3` divides `k` with multiplicity `1`
(`q_3^2 ∤ k`). -/
theorem top_slice_unique_p3_factor {k z0 : ℕ}
    (hk_odd : k % 2 = 1) (hk_mod4 : k % 4 = 3)
    (hk_lt : k < z0 ^ 3)
    (hsifted : ∀ p : ℕ, p.Prime → p % 4 = 3 → p ∣ k → z0 ≤ p) :
    ∃! q3 : ℕ, q3.Prime ∧ q3 % 4 = 3 ∧ q3 ∣ k ∧ ¬ (q3 ^ 2 ∣ k) := by
  have hexists : ∃ q3 : ℕ, q3.Prime ∧ q3 % 4 = 3 ∧ q3 ∣ k := by
    by_contra hnone
    have h1 := odd_mod_four_eq_one_of_no_p3 k hk_odd (fun p hp h3 hpk => hnone ⟨p, hp, h3, hpk⟩)
    omega
  rcases hexists with ⟨q3, hq3_prime, hq3_mod4, hq3_dvd⟩
  have hmult1 : ∀ p : ℕ, p.Prime → p % 4 = 3 → p ∣ k → ¬ (p ^ 2 ∣ k) := by
    intro p hp hp3 hpk hp2k
    rcases hp2k with ⟨m, hm⟩
    have hz0_p : z0 ≤ p := hsifted p hp hp3 hpk
    have hz0_pos : 0 < z0 := by
      rcases Nat.eq_zero_or_pos z0 with rfl | h
      · simp at hk_lt
      · exact h
    have hp2_ge : z0 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hz0_p 2
    have hm_lt_z0 : m < z0 := by
      by_contra hge
      have hm_ge : z0 ≤ m := by omega
      have hprod : z0 ^ 3 ≤ p ^ 2 * m := by
        calc
          z0 ^ 3 = z0 ^ 2 * z0 := by ring
          _ ≤ p ^ 2 * m := Nat.mul_le_mul hp2_ge hm_ge
      omega
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · simp [hm] at hk_odd
      · exact h
    have hm_odd : m % 2 = 1 := by
      by_contra hev
      have hm2 : m = 2 * (m / 2) := by omega
      have : k % 2 = 0 := by rw [hm, hm2]; ring_nf; omega
      omega
    have hm_no_p3 : ∀ r : ℕ, r.Prime → r % 4 = 3 → ¬ (r ∣ m) := by
      intro r hr hr3 hrm
      have hrk : r ∣ k := by rw [hm]; exact dvd_mul_of_dvd_right hrm (p ^ 2)
      have hz0_r : z0 ≤ r := hsifted r hr hr3 hrk
      have hr_le_m : r ≤ m := Nat.le_of_dvd hm_pos hrm
      omega
    have hm_mod4 : m % 4 = 1 := odd_mod_four_eq_one_of_no_p3 m hm_odd hm_no_p3
    have hp2_mod4 : (p ^ 2) % 4 = 1 := by
      have hp_odd : p = 2 * (p / 2) + 1 := by omega
      rw [hp_odd]; ring_nf; omega
    have hk_mod4' : k % 4 = 1 := by
      rw [hm, Nat.mul_mod, hp2_mod4, hm_mod4]
    omega
  refine ⟨q3, ⟨hq3_prime, hq3_mod4, hq3_dvd, hmult1 q3 hq3_prime hq3_mod4 hq3_dvd⟩, ?_⟩
  intro p ⟨hp_prime, hp_mod4, hp_dvd, _⟩
  by_contra hne
  have hcop : Nat.Coprime p q3 :=
    (hp_prime.coprime_iff_not_dvd).mpr fun hd =>
      hne ((hq3_prime.eq_one_or_self_of_dvd p hd).resolve_left hp_prime.ne_one)
  have hprod_dvd : p * q3 ∣ k := hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq3_dvd
  rcases hprod_dvd with ⟨m, hm⟩
  have hz0_p : z0 ≤ p := hsifted p hp_prime hp_mod4 hp_dvd
  have hz0_q : z0 ≤ q3 := hsifted q3 hq3_prime hq3_mod4 hq3_dvd
  have hpq_ge : z0 ^ 2 ≤ p * q3 := by
    calc
      z0 ^ 2 = z0 * z0 := sq z0
      _ ≤ p * q3 := Nat.mul_le_mul hz0_p hz0_q
  have hm_lt_z0 : m < z0 := by
    by_contra hge
    have hm_ge : z0 ≤ m := by omega
    have hprod : z0 ^ 3 ≤ p * q3 * m := by
      calc
        z0 ^ 3 = z0 ^ 2 * z0 := by ring
        _ ≤ (p * q3) * m := Nat.mul_le_mul hpq_ge hm_ge
    omega
  have hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp [hm] at hk_odd
    · exact h
  have hm_odd : m % 2 = 1 := by
    by_contra hev
    have hm2 : m = 2 * (m / 2) := by omega
    have : k % 2 = 0 := by rw [hm, hm2]; ring_nf; omega
    omega
  have hm_no_p3 : ∀ r : ℕ, r.Prime → r % 4 = 3 → ¬ (r ∣ m) := by
    intro r hr hr3 hrm
    have hrk : r ∣ k := by rw [hm]; exact dvd_mul_of_dvd_right hrm (p * q3)
    have hz0_r : z0 ≤ r := hsifted r hr hr3 hrk
    have hr_le_m : r ≤ m := Nat.le_of_dvd hm_pos hrm
    omega
  have hm_mod4 : m % 4 = 1 := odd_mod_four_eq_one_of_no_p3 m hm_odd hm_no_p3
  have hk_mod4' : k % 4 = 1 := by
    rw [hm, Nat.mul_mod, Nat.mul_mod p q3, hp_mod4, hq3_mod4, hm_mod4]
  omega

/-! ## Part 2: Hooley `R*` Exponent Bridge (`Proposition 10.15`) -/

/-- Conditional Type I level exponent `θ(η) = (2 - η) / (6 - 4 η)` under `HR*(η)` (`Prop. 10.15(i)`). -/
noncomputable def thetaHR (eta : ℝ) : ℝ :=
  (2 - eta) / (6 - 4 * eta)

/-- `θ(0) = 1 / 3` (recovering the unconditional Type I level of Theorem 7.4). -/
theorem thetaHR_zero : thetaHR 0 = 1 / 3 := by
  unfold thetaHR
  norm_num

/-- `θ(1) = 1 / 2` (reaching the critical square-root Type I level at full short-box saving `η = 1`). -/
theorem thetaHR_one : thetaHR 1 = 1 / 2 := by
  unfold thetaHR
  norm_num

/-- `θ(η)` is strictly increasing on `[0, 1]`. -/
theorem thetaHR_strictMonoOn : StrictMonoOn thetaHR (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  unfold thetaHR
  have hda : 0 < 6 - 4 * a := by linarith [ha.2]
  have hdb : 0 < 6 - 4 * b := by linarith [hb.2]
  have hdiff : (2 - b) / (6 - 4 * b) - (2 - a) / (6 - 4 * a) =
      2 * (b - a) / ((6 - 4 * b) * (6 - 4 * a)) := by
    rw [div_sub_div _ _ hdb.ne' hda.ne']
    congr 1
    ring
  have hpos : 0 < 2 * (b - a) / ((6 - 4 * b) * (6 - 4 * a)) :=
    div_pos (by linarith) (mul_pos hdb hda)
  linarith

/-- **Proposition 10.15(ii) (`prop:HRstar`, Greaves `P_3` Threshold Equivalence)**:
For `0 < δ_3 < 1` and `η ≤ 1`, `θ(η) > 1 / (3 - δ_3)` if and only if `η > 2 δ_3 / (1 + δ_3)`. -/
theorem thetaHR_greaves_threshold_iff {eta delta3 : ℝ}
    (hd0 : 0 < delta3) (hd1 : delta3 < 1) (heta : eta ≤ 1) :
    (1 / (3 - delta3) < thetaHR eta) ↔ (2 * delta3 / (1 + delta3) < eta) := by
  unfold thetaHR
  have h3d : 0 < 3 - delta3 := by linarith
  have h6e : 0 < 6 - 4 * eta := by linarith
  have h1d : 0 < 1 + delta3 := by linarith
  rw [div_lt_div_iff₀ h3d h6e, div_lt_iff₀ h1d]
  constructor <;> intro h <;> nlinarith

/-- Concrete numeric check at Greaves's constant `δ_3 ≤ 0.074268`: `η = 0.1383` crosses `P_3`. -/
theorem thetaHR_greaves_numeric :
    (1 : ℝ) / (3 - 0.074268) < thetaHR 0.1383 := by
  unfold thetaHR
  norm_num

/-- **Proposition 10.15(iii) (`prop:HRstar`, Combined Short-Box and Horizontal Modulus Saving)**:
At `D asymp √n`, the dyadic remainder exponent `3/4 - η/4 - η_mod/2` drops strictly below `1/2`
if and only if `η + 2 η_mod > 1`. -/
theorem hrstar_modulus_critical_iff (eta etaMod : ℝ) :
    ((3 : ℝ) / 4 - eta / 4 - etaMod / 2 < 1 / 2) ↔ (1 < eta + 2 * etaMod) := by
  constructor <;> intro h <;> linarith

/-! ## Part 3: LP Dual-Measure Pairing Optimality (`Proposition 10.5(ii)`) -/

/-- **Pointwise LP Dual-Measure Pairing Inequality (`Proposition 10.5(ii)`)**:
Whenever `w_1 ≥ 1/2`, `w_1 + w_2 ≥ 1`, and `ρ_1 ≥ ρ_2 ≥ 0`,
`w_1 ρ_1 + w_2 ρ_2 ≥ (ρ_1 + ρ_2) / 2`. -/
theorem lp_dual_pairing_pointwise {w1 w2 rho1 rho2 : ℝ}
    (hw1 : 1 / 2 ≤ w1) (hw_sum : 1 ≤ w1 + w2)
    (hrho_nonneg : 0 ≤ rho2) (hrho_ge : rho2 ≤ rho1) :
    (rho1 + rho2) / 2 ≤ w1 * rho1 + w2 * rho2 := by
  have hid : w1 * rho1 + w2 * rho2 - (rho1 + rho2) / 2 =
      (w1 - 1 / 2) * (rho1 - rho2) + (w1 + w2 - 1) * rho2 := by
    ring
  have h1 : 0 ≤ (w1 - 1 / 2) * (rho1 - rho2) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (w1 + w2 - 1) * rho2 := mul_nonneg (by linarith) hrho_nonneg
  linarith

/-- **Reflected Weight Pairing on `[1/σ, 1/2]` (`Proposition 10.5(ii)`)**:
If `W : ℝ → ℝ` satisfies `W(θ_1) + W(θ_2) ≥ 1` for all `1/σ ≤ θ_1 ≤ θ_2 ≤ 1 - 1/σ` with
`θ_1 + θ_2 ≤ 1`, and `ρ(θ) ≥ ρ(1 - θ) ≥ 0` on `[1/σ, 1/2]`, then for every `θ ∈ [1/σ, 1/2]`,
`W(θ) ≥ 1/2` and `W(θ) ρ(θ) + W(1 - θ) ρ(1 - θ) ≥ (ρ(θ) + ρ(1 - θ)) / 2`. -/
theorem lp_dual_reflected_pairing {W rho : ℝ → ℝ} {sigma theta : ℝ}
    (hW : ∀ t1 t2 : ℝ, 1 / sigma ≤ t1 → t1 ≤ t2 → t2 ≤ 1 - 1 / sigma → t1 + t2 ≤ 1 →
      1 ≤ W t1 + W t2)
    (ht_lo : 1 / sigma ≤ theta) (ht_hi : theta ≤ 1 / 2)
    (hrho0 : 0 ≤ rho (1 - theta)) (hrho_ge : rho (1 - theta) ≤ rho theta) :
    1 / 2 ≤ W theta ∧
      (rho theta + rho (1 - theta)) / 2 ≤ W theta * rho theta + W (1 - theta) * rho (1 - theta) := by
  have h1_sub_hi : theta ≤ 1 - 1 / sigma := by linarith
  have hw_diag : 1 ≤ W theta + W theta :=
    hW theta theta ht_lo le_rfl h1_sub_hi (by linarith)
  have hw1 : 1 / 2 ≤ W theta := by linarith
  have hw_pair : 1 ≤ W theta + W (1 - theta) :=
    hW theta (1 - theta) ht_lo (by linarith) (by linarith) (by linarith)
  exact ⟨hw1, lp_dual_pairing_pointwise hw1 hw_pair hrho0 hrho_ge⟩

/-- **Global Residual Ratio Optimality of Uniform Weight `𝒲 ≡ 1/2` (`Proposition 10.5(ii)`)**:
Once pairing integrates to `I_low + C_* F̃ I_high ≥ f̃` (with equality at `𝒲 ≡ 1/2`), whenever
`I_low < f̃` and `F̃, C_*, I_high > 0` (automatic since `I_low < f̃` forces `C_* F̃ I_high > 0`),
one has `(f̃ - I_low) / (F̃ I_high) ≤ C_*`. -/
theorem lp_dual_residual_ratio_le_crit {fTilde FTilde Cstar Ilow Ihigh : ℝ}
    (hF : 0 < FTilde) (hC : 0 < Cstar)
    (hlow_lt : Ilow < fTilde)
    (hpair_int : fTilde ≤ Ilow + Cstar * FTilde * Ihigh) :
    0 < Ihigh ∧ (fTilde - Ilow) / (FTilde * Ihigh) ≤ Cstar := by
  have hprod_pos : 0 < Cstar * FTilde * Ihigh := by linarith
  have hCF_pos : 0 < Cstar * FTilde := mul_pos hC hF
  have hIhigh_pos : 0 < Ihigh := pos_of_mul_pos_right hprod_pos hCF_pos.le
  have hFI_pos : 0 < FTilde * Ihigh := mul_pos hF hIhigh_pos
  refine ⟨hIhigh_pos, (div_le_iff₀ hFI_pos).mpr ?_⟩
  linarith

/-- **Proposition 10.5(ii) Algebraic Kernel Bound (`g(θ)^2 > 35 > (2.34)^2` on `(0, 1/3)`)**:
For every `θ ∈ (0, 1/3)`, `(1 - θ)^2 / (θ^2 (1 - 3 θ)) > 35` (hence `g(θ) > √35 > 5.91 > 2.34`,
establishing `ρ(θ) ≥ ρ(1 - θ)` across `[1/σ, 1/3)`). -/
theorem lp_kernel_sq_gt_35 {theta : ℝ} (h0 : 0 < theta) (h1 : theta < 1 / 3) :
    35 < (1 - theta) ^ 2 / (theta ^ 2 * (1 - 3 * theta)) ∧
    (2.34 : ℝ) ^ 2 < (1 - theta) ^ 2 / (theta ^ 2 * (1 - 3 * theta)) := by
  have h13 : 0 < 1 - 3 * theta := by linarith
  have hden : 0 < theta ^ 2 * (1 - 3 * theta) := mul_pos (sq_pos_of_pos h0) h13
  have hsos :
      2048 * ((1 - theta) ^ 2 - 35 * (theta ^ 2 * (1 - 3 * theta))) =
        384 * theta * (29 * theta - 7) ^ 2 +
        (1 - 3 * theta) * (169 * theta - 35) ^ 2 +
        823 * (1 - 3 * theta) ^ 3 := by
    ring
  have hrhs_pos :
      0 < 384 * theta * (29 * theta - 7) ^ 2 +
        (1 - 3 * theta) * (169 * theta - 35) ^ 2 +
        823 * (1 - 3 * theta) ^ 3 := by
    have hsq1 : 0 ≤ 384 * theta * (29 * theta - 7) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hsq2 : 0 ≤ (1 - 3 * theta) * (169 * theta - 35) ^ 2 :=
      mul_nonneg h13.le (sq_nonneg _)
    have hcube : 0 < 823 * (1 - 3 * theta) ^ 3 := by positivity
    linarith
  have hgt35 : 35 < (1 - theta) ^ 2 / (theta ^ 2 * (1 - 3 * theta)) :=
    (lt_div_iff₀ hden).mpr (by linarith)
  refine ⟨hgt35, ?_⟩
  have h234 : (2.34 : ℝ) ^ 2 < 35 := by norm_num
  linarith

end Sun24Conjecture
