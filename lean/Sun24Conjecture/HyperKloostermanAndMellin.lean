module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.Complex
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Sun24Conjecture.BasicAndScaling

@[expose] public section

/-!
# Type II Cofactor Bijection, Finite-Field Hyper-Kloosterman Product, Plancherel, and Mellin Theory

This module formalizes §10.1 (`Proposition 10.9(i)`), §11 (`Proposition 11.2` & `Theorem 11.3(i)–(iii)`),
§9.3 (`Proposition 9.10(i)`), and §10.5 (`Proposition 10.30(i)`) unconditionally with zero custom axioms:
* **Proposition 10.9(i) (`prop:BII-red`, Bilinear Type II Zero-Multiplicity Cofactor Bijection)**:
  Every sifted `u < n` (`u ≡ 1 (mod 4)`, no `p ≡ 3 (mod 4)` prime factor `< z_0` with `z_0^2 < n`)
  has at most one prime divisor `p` with `p^2 > n`, with `p^2 ∤ u`; its cofactor `k = u / p`
  satisfies `z_0 ≤ k`, `k^2 < n`, `k ≡ 3 (mod 4)`, and admits a unique least prime factor
  `q_3 ≡ 3 (mod 4)` with `q_3 ∈ [z_0, √n)` and dual cofactor `v = u / q_3 > √n`, yielding the
  zero-error bilinear Type II sum identity.
* **Proposition 11.2 (`prop:kprod`, Exact Finite-Field Kloosterman Product Identity)**:
  Over `ZMod p` for every odd prime `p` (`p ≠ 2`), every nontrivial additive character `ψ`
  (including the canonical `e_p(x) = exp(2π i x.val / p)`), and all `a, γ ∈ (ZMod p)ˣ`,
  `Kl_{1,1,2}(a, -a, γ; p) = K(a, γ; p) · K(a, -γ; p)` via the explicit off-diagonal rational
  bijection `(x, y) ↦ (y^2 / (y - x), x y / (y - x))` with inverse `(t, w) ↦ (w (t - w) / t, t - w)`.
* **Theorem 11.3(i)–(iii) (`thm:kl112-mellin`, Zero-Frequency, Additive Plancherel / Legendre
  Elliptic-Curve Cross-Correlation, & Multiplicative Mellin Gauss-Sum Factorization)**:
  - Part (i): `Kl_{1,1,2}(a, b, γ; p) ∈ ℝ`, `Kl_{1,1,2}(a, b, 0; p) = χ_2(-a b) p + 1`, and
    `Kl_{1,1,2}(a, -a, γ; p) = K(a, γ; p) K(a, -γ; p) + p · 1_{γ = 0}` for all `γ ∈ ZMod p`;
  - Part (ii): Exact additive Plancherel and off-diagonal Legendre elliptic-curve cross-correlation
    `∑_{γ ∈ ZMod p} Kl_{1,1,2}(a, b_1, γ; p) Kl_{1,1,2}(a, b_2, γ; p)` and fourth-moment corollary;
  - Part (iii): Exact multiplicative Mellin evaluation for `χ = 1`, odd-character vanishing for
    `χ(-1) = -1`, reduction to `τ(χ)^2 ∑_{u ≠ 0} χ(u) χ⁻¹(a + b u^2)`, and Jacobi–Gauss
    factorization `τ(χ) (φ⁻¹(a b) τ(φ)^2 + (φ χ_2)⁻¹(a b) τ(φ χ_2)^2)` when `χ = φ^2 ≠ 1`.
* **Proposition 9.10(i) (`prop:sq-kloosterman`, Three-Way Bézout Partial-Fraction Congruence)** &
  **Proposition 10.30(i) (`prop:prog-K3-P3`, Character `μ_4`-Vanishing)**.
-/

namespace Sun24Conjecture

open scoped BigOperators
open AddChar MulChar

/-! ## Part 1: Proposition 10.9(i) (`prop:BII-red`) — Bilinear Type II Cofactor Bijection -/

private lemma odd_no_p3_mod_four_one :
    ∀ m : ℕ, m % 2 = 1 → (∀ q : ℕ, q.Prime → q % 4 = 3 → ¬ (q ∣ m)) → m % 4 = 1 := by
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
      have ha1 := iha ha_odd (fun q hq h3 hqa => hno q hq h3 (dvd_mul_of_dvd_left hqa b))
      have hb1 := ihb hb_odd (fun q hq h3 hqb => hno q hq h3 (dvd_mul_of_dvd_right hqb a))
      rw [Nat.mul_mod, ha1, hb1]

/-- **Proposition 10.9(i) (Uniqueness and Multiplicity-`1` of Large Prime Divisor `p^2 > n`)**:
For any `1 ≤ u < n`, `u` has **at most one** prime divisor `p` with `n < p^2`, and any such prime
divides `u` with multiplicity `1` (`¬ p^2 ∣ u`). -/
theorem typeII_large_prime_unique {u n : ℕ} (hu_pos : 1 ≤ u) (hu_lt : u < n) :
    (∀ p : ℕ, p ∣ u → n < p ^ 2 → ¬ (p ^ 2 ∣ u)) ∧
    (∀ p1 p2 : ℕ, p1.Prime → p2.Prime → p1 ∣ u → p2 ∣ u →
      n < p1 ^ 2 → n < p2 ^ 2 → p1 = p2) := by
  constructor
  · intro p _ hgt hp2u
    have hle : p ^ 2 ≤ u := Nat.le_of_dvd hu_pos hp2u
    omega
  · intro p1 p2 hp1 hp2 hd1 hd2 hgt1 hgt2
    by_contra hne
    have hcop : Nat.Coprime p1 p2 :=
      hp1.coprime_iff_not_dvd.mpr fun hd =>
        hne ((hp2.eq_one_or_self_of_dvd p1 hd).resolve_left hp1.ne_one)
    have hprod_dvd : p1 * p2 ∣ u := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
    have hprod_le : p1 * p2 ≤ u := Nat.le_of_dvd hu_pos hprod_dvd
    have hsq_le : (p1 * p2) ^ 2 ≤ n ^ 2 := by
      calc
        (p1 * p2) ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hprod_le 2
        _ ≤ n ^ 2 := Nat.pow_le_pow_left hu_lt.le 2
    have hsq_gt : n ^ 2 < p1 ^ 2 * p2 ^ 2 := by
      calc
        n ^ 2 = n * n := sq n
        _ < p1 ^ 2 * p2 ^ 2 := Nat.mul_lt_mul'' hgt1 hgt2
    have : (p1 * p2) ^ 2 = p1 ^ 2 * p2 ^ 2 := by ring
    omega

/-- **Proposition 10.9(i) (`prop:BII-red`, Complete Type II Cofactor & Dual `q_3` Decomposition)**:
Let `1 ≤ u < n` satisfy `u ≡ 1 (mod 4)` and have no prime factor `q ≡ 3 (mod 4)` below `z_0`
(`z_0^2 < n`). For any prime `p ≡ 3 (mod 4)` dividing `u` with `n < p^2`:
1. `¬ (p^2 ∣ u)`, and `k := u / p` satisfies `u = k * p`, `z_0 ≤ k`, `k^2 < n`, `k ≡ 3 (mod 4)`,
   and has no prime factor `q ≡ 3 (mod 4)` below `z_0`;
2. `k` has a **unique least prime factor `q_3 ≡ 3 (mod 4)`**, and `q_3` satisfies `z_0 ≤ q_3`,
   `q_3^2 < n`, while `v := u / q_3` satisfies `u = q_3 * v`, `n < v^2`, and `z_0 * v < n`. -/
theorem typeII_cofactor_decomposition {u n z0 p : ℕ}
    (hu_pos : 1 ≤ u) (hu_lt : u < n) (hu_mod4 : u % 4 = 1)
    (_hz0_sq : z0 ^ 2 < n)
    (hsifted : ∀ q : ℕ, q.Prime → q % 4 = 3 → q ∣ u → z0 ≤ q)
    (_hp : p.Prime) (hp_mod4 : p % 4 = 3) (hp_dvd : p ∣ u) (hp_gt : n < p ^ 2) :
    let k := u / p
    ¬ (p ^ 2 ∣ u) ∧
      u = k * p ∧
      z0 ≤ k ∧
      k ^ 2 < n ∧
      k % 4 = 3 ∧
      (∀ q : ℕ, q.Prime → q % 4 = 3 → q ∣ k → z0 ≤ q) ∧
      ∃! q3 : ℕ,
        q3.Prime ∧ q3 % 4 = 3 ∧ q3 ∣ k ∧
        (∀ r : ℕ, r.Prime → r % 4 = 3 → r ∣ k → q3 ≤ r) ∧
        z0 ≤ q3 ∧ q3 ^ 2 < n ∧
        u = q3 * (u / q3) ∧ n < (u / q3) ^ 2 ∧ z0 * (u / q3) < n := by
  dsimp only
  set k := u / p
  have hnot_p2 : ¬ (p ^ 2 ∣ u) := (typeII_large_prime_unique hu_pos hu_lt).1 p hp_dvd hp_gt
  have hu_kp : u = k * p := (Nat.div_mul_cancel hp_dvd).symm
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with hk0 | h
    · rw [hk0, zero_mul] at hu_kp; omega
    · exact h
  have hk2_lt : k ^ 2 < n := by
    by_contra hge
    have hn_le_k2 : n ≤ k ^ 2 := by omega
    have h1 : n * n < k ^ 2 * p ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right n hn_le_k2)
        (Nat.mul_lt_mul_of_pos_left hp_gt hk_pos |> fun _ => by nlinarith)
    have h2 : k ^ 2 * p ^ 2 = u ^ 2 := by rw [hu_kp]; ring
    have h3 : u ^ 2 < n * n := by nlinarith
    omega
  have hk_mod4 : k % 4 = 3 := by
    have hmod : (k * p) % 4 = 1 := hu_kp ▸ hu_mod4
    rw [Nat.mul_mod, hp_mod4] at hmod
    have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3 <;> omega
  have hk_sifted : ∀ q : ℕ, q.Prime → q % 4 = 3 → q ∣ k → z0 ≤ q :=
    fun q hq hq3 hqk => hsifted q hq hq3 (hu_kp ▸ dvd_mul_of_dvd_left hqk p)
  have hex_q : ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q ∣ k := by
    by_contra hnone
    have hk_odd : k % 2 = 1 := by omega
    have h1 := odd_no_p3_mod_four_one k hk_odd (fun q hq hq3 hqk => hnone ⟨q, hq, hq3, hqk⟩)
    omega
  -- Take least prime q3 ≡ 3 (mod 4) dividing k via Nat.find
  classical
  set q3 := Nat.find hex_q
  obtain ⟨hq3_prime, hq3_mod4, hq3_dvd_k⟩ := Nat.find_spec hex_q
  have hq3_min : ∀ r : ℕ, r.Prime → r % 4 = 3 → r ∣ k → q3 ≤ r :=
    fun r hr hr3 hrk => Nat.find_min' hex_q ⟨hr, hr3, hrk⟩
  have hz0_le_q3 : z0 ≤ q3 := hk_sifted q3 hq3_prime hq3_mod4 hq3_dvd_k
  have hq3_le_k : q3 ≤ k := Nat.le_of_dvd hk_pos hq3_dvd_k
  have hz0_le_k : z0 ≤ k := hz0_le_q3.trans hq3_le_k
  have hq3_sq_lt : q3 ^ 2 < n :=
    lt_of_le_of_lt (Nat.pow_le_pow_left hq3_le_k 2) hk2_lt
  have hq3_dvd_u : q3 ∣ u := hu_kp ▸ dvd_mul_of_dvd_left hq3_dvd_k p
  have hu_q3v : u = q3 * (u / q3) := (Nat.mul_div_cancel' hq3_dvd_u).symm
  rcases hq3_dvd_k with ⟨k0, hk0⟩
  have hk0_pos : 1 ≤ k0 := by
    rcases Nat.eq_zero_or_pos k0 with rfl | h
    · rw [mul_zero] at hk0; omega
    · exact h
  have hv_eq : u / q3 = k0 * p := by
    have : q3 * (u / q3) = q3 * (k0 * p) := by
      rw [← hu_q3v, hu_kp, hk0, mul_assoc]
    exact mul_left_cancel₀ hq3_prime.ne_zero this
  have hv_ge_p : p ≤ u / q3 := by
    rw [hv_eq]
    exact Nat.le_mul_of_pos_left p hk0_pos
  have hv2_gt : n < (u / q3) ^ 2 :=
    lt_of_lt_of_le hp_gt (Nat.pow_le_pow_left hv_ge_p 2)
  have hz0_v_lt : z0 * (u / q3) < n := by
    have hle : z0 * (u / q3) ≤ q3 * (u / q3) := Nat.mul_le_mul_right _ hz0_le_q3
    omega
  refine ⟨hnot_p2, hu_kp, hz0_le_k, hk2_lt, hk_mod4, hk_sifted, q3,
    ⟨hq3_prime, hq3_mod4, ⟨k0, hk0⟩, hq3_min, hz0_le_q3, hq3_sq_lt, hu_q3v, hv2_gt, hz0_v_lt⟩,
    ?_⟩
  intro q' ⟨hq'_prime, hq'_mod4, hq'_dvd, hq'_min, _⟩
  exact le_antisymm (hq'_min q3 hq3_prime hq3_mod4 ⟨k0, hk0⟩)
    (hq3_min q' hq'_prime hq'_mod4 hq'_dvd)

/-- **Proposition 10.9(i) (`eq:BII-exact`, Zero-Error Finite Type II Counting Bijection)**:
For any finite index set `B` with map `u : B → ℕ` such that every `x ∈ B` satisfies `1 ≤ u x < n`,
`u x % 4 = 1`, and has no `q ≡ 3 (mod 4)` prime factor `< z_0`, and for any set `P_mid` of primes
`p ≡ 3 (mod 4)` with `n < p^2`, summing `#({x ∈ B | p ∣ u x})` over `p ∈ P_mid` equals the
exact bilinear cofactor sum over `k ∈ [z_0, √n)` (`k ≡ 3 (mod 4)`) and `p ∈ P_mid` of
`#({x ∈ B | u x = k * p})`. -/
theorem typeII_exact_bilinear_sum {α : Type*} [DecidableEq α]
    (B : Finset α) (u : α → ℕ) (n z0 : ℕ) (hz0_sq : z0 ^ 2 < n)
    (hu_spec : ∀ x ∈ B,
      1 ≤ u x ∧ u x < n ∧ u x % 4 = 1 ∧
      ∀ q : ℕ, q.Prime → q % 4 = 3 → q ∣ u x → z0 ≤ q)
    (P_mid : Finset ℕ)
    (hP_spec : ∀ p ∈ P_mid, p.Prime ∧ p % 4 = 3 ∧ n < p ^ 2) :
    let K_set := (Finset.Icc z0 n).filter
      (fun k => k ^ 2 < n ∧ k % 4 = 3 ∧ ∀ q ∈ Finset.range z0, q.Prime → q % 4 = 3 → ¬ (q ∣ k))
    (∑ p ∈ P_mid, (B.filter (fun x => p ∣ u x)).card) =
      ∑ k ∈ K_set, ∑ p ∈ P_mid, (B.filter (fun x => u x = k * p)).card := by
  dsimp only
  set K_set := (Finset.Icc z0 n).filter
    (fun k => k ^ 2 < n ∧ k % 4 = 3 ∧ ∀ q ∈ Finset.range z0, q.Prime → q % 4 = 3 → ¬ (q ∣ k))
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp_mem => ?_
  obtain ⟨hp_prime, hp_mod4, hp_gt⟩ := hP_spec p hp_mem
  -- Partition {x ∈ B | p ∣ u x} fiberwise by k = u x / p ∈ K_set
  have hpart : ∀ x ∈ B,
      (if p ∣ u x then (1 : ℕ) else 0) =
        ∑ k ∈ K_set, (if u x = k * p then 1 else 0) := by
    intro x hx
    obtain ⟨hux_pos, hux_lt, hux_mod4, hux_sift⟩ := hu_spec x hx
    by_cases hdiv : p ∣ u x
    · simp only [hdiv, ↓reduceIte]
      obtain ⟨_, hux_kp, hz0_k, hk2_lt, hk_mod4, hk_sift, _⟩ :=
        typeII_cofactor_decomposition hux_pos hux_lt hux_mod4 hz0_sq hux_sift
          hp_prime hp_mod4 hdiv hp_gt
      set k0 := u x / p
      have hk0_mem : k0 ∈ K_set := by
        simp only [K_set, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        refine ⟨⟨hz0_k, ?_⟩, hk2_lt, hk_mod4, fun q hq_lt hq hq3 hqk => ?_⟩
        · have : k0 ≤ k0 * p := Nat.le_mul_of_pos_right k0 hp_prime.pos
          omega
        · have := hk_sift q hq hq3 hqk
          omega
      rw [Finset.sum_eq_single k0]
      · simp [hux_kp]
      · intro k _ hk_ne
        have hne_prod : u x ≠ k * p := by
          intro hEq
          rw [hux_kp] at hEq
          exact hk_ne (mul_right_cancel₀ hp_prime.ne_zero hEq).symm
        simp [hne_prod]
      · intro hnot; exact absurd hk0_mem hnot
    · simp only [hdiv, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : u x ≠ k * p := fun hEq => hdiv ⟨k, by rw [hEq, mul_comm]⟩
      simp [hne]
  calc
    (B.filter (fun x => p ∣ u x)).card
        = ∑ x ∈ B, (if p ∣ u x then 1 else 0) := by rw [Finset.card_filter]
    _ = ∑ x ∈ B, ∑ k ∈ K_set, (if u x = k * p then 1 else 0) :=
        Finset.sum_congr rfl hpart
    _ = ∑ k ∈ K_set, ∑ x ∈ B, (if u x = k * p then 1 else 0) := Finset.sum_comm
    _ = ∑ k ∈ K_set, (B.filter (fun x => u x = k * p)).card := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.card_filter]

/-! ## Part 2: Canonical `exp(2π i x / p)` Character & Finite-Field Kloosterman Product (`Prop. 11.2`) -/

lemma exp_two_pi_I_div_pow_eq_one (p : ℕ) [hp_nz : NeZero p] :
    (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ))) ^ p = 1 := by
  rw [← Complex.exp_natCast_mul]
  have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_nz.out
  have hcancel : (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I := by
    field_simp [hp_c]
  rw [hcancel, Complex.exp_two_pi_mul_I]

/-- Canonical standard additive character `e_p : ZMod p → ℂ` given by
`e_p(x) = exp(2π i x.val / p)`. -/
noncomputable def stdAddChar (p : ℕ) [NeZero p] : AddChar (ZMod p) ℂ :=
  AddChar.zmodChar p (exp_two_pi_I_div_pow_eq_one p)

theorem stdAddChar_apply_exp (p : ℕ) [NeZero p] (x : ZMod p) :
    stdAddChar p x = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (p : ℂ)) := by
  unfold stdAddChar
  rw [AddChar.zmodChar_apply, ← Complex.exp_natCast_mul]
  congr 1
  ring

theorem stdAddChar_ne_one {p : ℕ} (hp2 : 2 ≤ p) :
    haveI : NeZero p := ⟨by omega⟩
    stdAddChar p ≠ 1 := by
  have : NeZero p := ⟨by omega⟩
  rw [AddChar.zmod_char_ne_one_iff]
  rw [stdAddChar_apply_exp]
  have hval1 : ((1 : ZMod p).val : ℂ) = 1 := by
    have : Fact (1 < p) := ⟨by omega⟩
    simp [ZMod.val_one]
  rw [hval1, mul_one]
  intro hEq
  have hre := congrArg Complex.re hEq
  have hrewrite : 2 * (Real.pi : ℂ) * Complex.I / (p : ℂ) =
      (((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hrewrite, Complex.exp_mul_I] at hre
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
    Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.one_re] at hre
  have htheta_pos : 0 < 2 * Real.pi / (p : ℝ) := by
    have : (0 : ℝ) < (p : ℝ) := by positivity
    positivity
  have htheta_le : 2 * Real.pi / (p : ℝ) ≤ Real.pi := by
    have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hpi := Real.pi_pos
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hcos_lt : Real.cos (2 * Real.pi / (p : ℝ)) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨htheta_pos.le, htheta_le⟩ htheta_pos
  rw [Real.cos_zero] at hcos_lt
  linarith

theorem stdAddChar_isPrimitive {p : ℕ} [hp : Fact p.Prime] :
    (stdAddChar p).IsPrimitive :=
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  AddChar.IsPrimitive.of_ne_one (stdAddChar_ne_one hp.out.two_le)

/-- Classical finite-field Kloosterman sum `K(a, c; p) = ∑_{t ∈ (ZMod p) \ {0}} ψ(a t + c t⁻¹)`. -/
noncomputable def kloostermanK {p : ℕ} [NeZero p] (psi : AddChar (ZMod p) ℂ) (a c : ZMod p) : ℂ :=
  ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0, psi (a * t + c * t⁻¹)

/-- Rank-2 `(1, 1, 2)` hyper-Kloosterman sum
`Kl_{1,1,2}(a, b, c; p) = ∑_{w, t ∈ (ZMod p) \ {0}} ψ(a t + b w^2 t⁻¹ + c w⁻¹)` (`Theorem 11.1`). -/
noncomputable def hyperKl112 {p : ℕ} [NeZero p] (psi : AddChar (ZMod p) ℂ) (a b c : ZMod p) : ℂ :=
  ∑ w ∈ (Finset.univ : Finset (ZMod p)).erase 0,
    ∑ t ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      psi (a * t + b * w ^ 2 * t⁻¹ + c * w⁻¹)

private lemma sum_nz_mulShift {p : ℕ} [Fact p.Prime]
    {psi : AddChar (ZMod p) ℂ} (hpsi : psi ≠ 1) {c : ZMod p} (hc : c ≠ 0) :
    (∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, psi (c * x)) = -1 := by
  have hprim : psi.IsPrimitive := AddChar.IsPrimitive.of_ne_one hpsi
  have hall : (∑ x : ZMod p, psi (c * x)) = 0 := by
    simpa [mul_comm, hc] using AddChar.sum_mulShift c hprim
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
    (fun x => psi (c * x)) (Finset.mem_univ 0)
  rw [mul_zero, AddChar.map_zero_eq_one, hall] at hsplit
  linear_combination hsplit

private lemma sum_nz_inv_mulShift {p : ℕ} [Fact p.Prime]
    {psi : AddChar (ZMod p) ℂ} (hpsi : psi ≠ 1) {c : ZMod p} (hc : c ≠ 0) :
    (∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, psi (c * x⁻¹)) = -1 := by
  have hbij :
      (∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, psi (c * x⁻¹)) =
        ∑ y ∈ (Finset.univ : Finset (ZMod p)).erase 0, psi (c * y) := by
    refine Finset.sum_bij (fun x _ => x⁻¹) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
      exact inv_ne_zero hx
    · intro x1 _ x2 _ hEq
      exact inv_injective hEq
    · intro y hy
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy ⊢
      exact ⟨y⁻¹, inv_ne_zero hy, inv_inv y⟩
    · intros; rfl
  rw [hbij]
  exact sum_nz_mulShift hpsi hc

private lemma two_ne_zero_zmod {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h0
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  have hle := Nat.le_of_dvd (by decide) hd
  have := hp.out.two_le
  omega

/-- **Proposition 11.2 (`prop:kprod`, Exact Finite-Field Kloosterman Product Identity)**:
For every odd prime `p` (`p ≠ 2`), every nontrivial additive character `ψ : AddChar (ZMod p) ℂ`,
and all non-zero `a, γ ∈ (ZMod p) \ {0}`,
`Kl_{1,1,2}(a, -a, γ; p) = K(a, γ; p) · K(a, -γ; p)`. -/
theorem kloosterman_product_identity {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {psi : AddChar (ZMod p) ℂ} (hpsi : psi ≠ 1)
    {a gamma : ZMod p} (ha : a ≠ 0) (hgamma : gamma ≠ 0) :
    hyperKl112 psi a (-a) gamma =
      kloostermanK psi a gamma * kloostermanK psi a (-gamma) := by
  have h2_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  set U := (Finset.univ : Finset (ZMod p)).erase 0
  -- Step 1: Decompose RHS into diagonals y = x (-1), y = -x (-1), and off-diagonal D_xy
  set D_xy := (U ×ˢ U).filter (fun xy => xy.2 ≠ xy.1 ∧ xy.2 ≠ -xy.1)
  have hrhs_decomp :
      kloostermanK psi a gamma * kloostermanK psi a (-gamma) =
        -2 + ∑ xy ∈ D_xy, psi (a * (xy.1 + xy.2) + gamma * (xy.1⁻¹ - xy.2⁻¹)) := by
    unfold kloostermanK
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hphase_rhs : ∀ xy ∈ U ×ˢ U,
        psi (a * xy.1 + gamma * xy.1⁻¹) * psi (a * xy.2 + -gamma * xy.2⁻¹) =
          psi (a * (xy.1 + xy.2) + gamma * (xy.1⁻¹ - xy.2⁻¹)) := by
      intro xy _
      rw [← AddChar.map_add_eq_mul]
      congr 1; ring
    rw [Finset.sum_congr rfl hphase_rhs]
    set Diag1 := (U ×ˢ U).filter (fun xy => xy.2 = xy.1)
    set Diag2 := (U ×ˢ U).filter (fun xy => xy.2 = -xy.1)
    have hdisj_12 : Disjoint Diag1 Diag2 := by
      rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [Diag1, Diag2, U, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at h1 h2
      have h2x : (2 : ZMod p) * x = 0 := by linear_combination h2.2 - h1.2
      exact h1.1.1.1 ((mul_eq_zero.mp h2x).resolve_left h2_ne)
    have hdisj_D : Disjoint (Diag1 ∪ Diag2) D_xy := by
      rw [Finset.disjoint_left]
      intro xy h12 hd
      simp only [Diag1, Diag2, D_xy, Finset.mem_union, Finset.mem_filter] at h12 hd
      tauto
    have hunion : (Diag1 ∪ Diag2) ∪ D_xy = U ×ˢ U := by
      ext xy
      simp only [Diag1, Diag2, D_xy, Finset.mem_union, Finset.mem_filter]
      by_cases h : xy ∈ U ×ˢ U <;> [tauto; simp [h]]
    rw [← hunion, Finset.sum_union hdisj_D, Finset.sum_union hdisj_12]
    have hsum_d1 : (∑ xy ∈ Diag1, psi (a * (xy.1 + xy.2) + gamma * (xy.1⁻¹ - xy.2⁻¹))) = -1 := by
      have hbij1 :
          (∑ xy ∈ Diag1, psi (a * (xy.1 + xy.2) + gamma * (xy.1⁻¹ - xy.2⁻¹))) =
            ∑ x ∈ U, psi ((2 * a) * x) := by
        symm
        refine Finset.sum_bij (fun x _ => (x, x)) ?_ ?_ ?_ ?_
        · intro x hx; simp [Diag1, hx]
        · intro x1 _ x2 _ h; exact (Prod.mk.inj h).1
        · intro ⟨x, y⟩ hxy
          simp only [Diag1, Finset.mem_filter, Finset.mem_product] at hxy
          exact ⟨x, hxy.1.1, by simp [hxy.2]⟩
        · intro x _; congr 1; ring
      rw [hbij1]
      exact sum_nz_mulShift hpsi (mul_ne_zero h2_ne ha)
    have hsum_d2 : (∑ xy ∈ Diag2, psi (a * (xy.1 + xy.2) + gamma * (xy.1⁻¹ - xy.2⁻¹))) = -1 := by
      have hbij2 :
          (∑ xy ∈ Diag2, psi (a * (xy.1 + xy.2) + gamma * (xy.1⁻¹ - xy.2⁻¹))) =
            ∑ x ∈ U, psi ((2 * gamma) * x⁻¹) := by
        symm
        refine Finset.sum_bij (fun x _ => (x, -x)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Diag2, U, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
            Finset.mem_univ, and_true] at hx ⊢
          exact ⟨hx, neg_ne_zero.mpr hx⟩
        · intro x1 _ x2 _ h; exact (Prod.mk.inj h).1
        · intro ⟨x, y⟩ hxy
          simp only [Diag2, Finset.mem_filter, Finset.mem_product] at hxy
          exact ⟨x, hxy.1.1, by simp [hxy.2]⟩
        · intro x _
          congr 1
          rw [inv_neg]
          ring
      rw [hbij2]
      exact sum_nz_inv_mulShift hpsi (mul_ne_zero h2_ne hgamma)
    rw [hsum_d1, hsum_d2]
    ring
  -- Step 2: Decompose LHS into diagonals t = w (-1), t = -w (-1), and off-diagonal D_tw
  set D_tw := (U ×ˢ U).filter (fun tw => tw.1 ≠ tw.2 ∧ tw.1 ≠ -tw.2)
  have hlhs_decomp :
      hyperKl112 psi a (-a) gamma =
        -2 + ∑ tw ∈ D_tw, psi (a * (tw.1 - tw.2 ^ 2 * tw.1⁻¹) + gamma * tw.2⁻¹) := by
    unfold hyperKl112
    rw [Finset.sum_comm, ← Finset.sum_product']
    have hphase_lhs : ∀ tw ∈ U ×ˢ U,
        psi (a * tw.1 + -a * tw.2 ^ 2 * tw.1⁻¹ + gamma * tw.2⁻¹) =
          psi (a * (tw.1 - tw.2 ^ 2 * tw.1⁻¹) + gamma * tw.2⁻¹) := by
      intro tw _; congr 1; ring
    rw [Finset.sum_congr rfl hphase_lhs]
    set LDiag1 := (U ×ˢ U).filter (fun tw => tw.1 = tw.2)
    set LDiag2 := (U ×ˢ U).filter (fun tw => tw.1 = -tw.2)
    have hdisj_12 : Disjoint LDiag1 LDiag2 := by
      rw [Finset.disjoint_left]
      intro ⟨t, w⟩ h1 h2
      simp only [LDiag1, LDiag2, U, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at h1 h2
      have h2w : (2 : ZMod p) * w = 0 := by linear_combination h2.2 - h1.2
      exact h1.1.2.1 ((mul_eq_zero.mp h2w).resolve_left h2_ne)
    have hdisj_D : Disjoint (LDiag1 ∪ LDiag2) D_tw := by
      rw [Finset.disjoint_left]
      intro tw h12 hd
      simp only [LDiag1, LDiag2, D_tw, Finset.mem_union, Finset.mem_filter] at h12 hd
      tauto
    have hunion : (LDiag1 ∪ LDiag2) ∪ D_tw = U ×ˢ U := by
      ext tw
      simp only [LDiag1, LDiag2, D_tw, Finset.mem_union, Finset.mem_filter]
      by_cases h : tw ∈ U ×ˢ U <;> [tauto; simp [h]]
    rw [← hunion, Finset.sum_union hdisj_D, Finset.sum_union hdisj_12]
    have hsum_ld1 :
        (∑ tw ∈ LDiag1, psi (a * (tw.1 - tw.2 ^ 2 * tw.1⁻¹) + gamma * tw.2⁻¹)) = -1 := by
      have hbij1 :
          (∑ tw ∈ LDiag1, psi (a * (tw.1 - tw.2 ^ 2 * tw.1⁻¹) + gamma * tw.2⁻¹)) =
            ∑ w ∈ U, psi (gamma * w⁻¹) := by
        symm
        refine Finset.sum_bij (fun w _ => (w, w)) ?_ ?_ ?_ ?_
        · intro w hw; simp [LDiag1, hw]
        · intro w1 _ w2 _ h; exact (Prod.mk.inj h).1
        · intro ⟨t, w⟩ htw
          simp only [LDiag1, Finset.mem_filter, Finset.mem_product] at htw
          exact ⟨w, htw.1.2, by simp [htw.2]⟩
        · intro w hw
          have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
          congr 1
          field_simp [hw0]
          ring
      rw [hbij1]
      exact sum_nz_inv_mulShift hpsi hgamma
    have hsum_ld2 :
        (∑ tw ∈ LDiag2, psi (a * (tw.1 - tw.2 ^ 2 * tw.1⁻¹) + gamma * tw.2⁻¹)) = -1 := by
      have hbij2 :
          (∑ tw ∈ LDiag2, psi (a * (tw.1 - tw.2 ^ 2 * tw.1⁻¹) + gamma * tw.2⁻¹)) =
            ∑ w ∈ U, psi (gamma * w⁻¹) := by
        symm
        refine Finset.sum_bij (fun w _ => (-w, w)) ?_ ?_ ?_ ?_
        · intro w hw
          simp only [LDiag2, U, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
            Finset.mem_univ, and_true] at hw ⊢
          exact ⟨neg_ne_zero.mpr hw, hw⟩
        · intro w1 _ w2 _ h; exact (Prod.mk.inj h).2
        · intro ⟨t, w⟩ htw
          simp only [LDiag2, Finset.mem_filter, Finset.mem_product] at htw
          exact ⟨w, htw.1.2, by simp [htw.2]⟩
        · intro w hw
          have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
          congr 1
          rw [inv_neg]
          field_simp [hw0]
          ring
      rw [hbij2]
      exact sum_nz_inv_mulShift hpsi hgamma
    rw [hsum_ld1, hsum_ld2]
    ring
  -- Step 3: Explicit rational bijection (x, y) ↦ (t, w) = (y^2 / (y - x), x y / (y - x))
  rw [hlhs_decomp, hrhs_decomp]
  congr 1
  symm
  refine Finset.sum_bij
    (fun xy _ => (xy.2 ^ 2 * (xy.2 - xy.1)⁻¹, xy.1 * xy.2 * (xy.2 - xy.1)⁻¹))
    ?_ ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy
    simp only [D_xy, D_tw, U, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
      Finset.mem_univ, and_true] at hxy ⊢
    rcases hxy with ⟨⟨hx0, hy0⟩, hy_ne_x, hy_ne_nx⟩
    have hdiff_ne : y - x ≠ 0 := sub_ne_zero.mpr hy_ne_x
    have hsum_ne : y + x ≠ 0 := by
      intro h0; exact hy_ne_nx (eq_neg_of_add_eq_zero_left h0)
    have ht0 : y ^ 2 * (y - x)⁻¹ ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hy0) (inv_ne_zero hdiff_ne)
    have hw0 : x * y * (y - x)⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hx0 hy0) (inv_ne_zero hdiff_ne)
    refine ⟨⟨ht0, hw0⟩, ?_, ?_⟩
    · have hsub_tw : y ^ 2 * (y - x)⁻¹ - x * y * (y - x)⁻¹ = y := by
        field_simp [hdiff_ne]
      intro hEq
      exact hy0 (hsub_tw ▸ sub_eq_zero.mpr hEq)
    · have hadd_tw : y ^ 2 * (y - x)⁻¹ + x * y * (y - x)⁻¹ = y * (y + x) * (y - x)⁻¹ := by
        field_simp [hdiff_ne]
      intro hEq
      have h0 : y ^ 2 * (y - x)⁻¹ + x * y * (y - x)⁻¹ = 0 := by linear_combination hEq
      rw [hadd_tw] at h0
      exact mul_ne_zero (mul_ne_zero hy0 hsum_ne) (inv_ne_zero hdiff_ne) h0
  · intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 hEq
    simp only [D_xy, U, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at h1 h2
    have hd1 : y1 - x1 ≠ 0 := sub_ne_zero.mpr h1.2.1
    have hd2 : y2 - x2 ≠ 0 := sub_ne_zero.mpr h2.2.1
    have hy1_0 : y1 ≠ 0 := h1.1.2.1
    have hy2_0 : y2 ≠ 0 := h2.1.2.1
    simp only [Prod.mk.injEq] at hEq
    have hy1_recover : y1 ^ 2 * (y1 - x1)⁻¹ - x1 * y1 * (y1 - x1)⁻¹ = y1 := by
      field_simp [hd1]
    have hy2_recover : y2 ^ 2 * (y2 - x2)⁻¹ - x2 * y2 * (y2 - x2)⁻¹ = y2 := by
      field_simp [hd2]
    have hy_eq : y1 = y2 := by
      rw [← hy1_recover, ← hy2_recover, hEq.1, hEq.2]
    subst hy_eq
    have hx1_recover : (x1 * y1 * (y1 - x1)⁻¹) * y1 * (y1 ^ 2 * (y1 - x1)⁻¹)⁻¹ = x1 := by
      field_simp [hd1, hy1_0]
    have hx2_recover : (x2 * y1 * (y1 - x2)⁻¹) * y1 * (y1 ^ 2 * (y1 - x2)⁻¹)⁻¹ = x2 := by
      field_simp [hd2, hy1_0]
    have hx_eq : x1 = x2 := by
      rw [← hx1_recover, ← hx2_recover, hEq.1, hEq.2]
    exact Prod.ext hx_eq rfl
  · intro ⟨t, w⟩ htw
    simp only [D_tw, D_xy, U, Finset.mem_filter, Finset.mem_product, Finset.mem_erase,
      Finset.mem_univ, and_true] at htw ⊢
    rcases htw with ⟨⟨ht0, hw0⟩, ht_ne_w, ht_ne_nw⟩
    have htw_diff : t - w ≠ 0 := sub_ne_zero.mpr ht_ne_w
    have htw_sum : t + w ≠ 0 := by
      intro h0; exact ht_ne_nw (eq_neg_of_add_eq_zero_left h0)
    set y := t - w
    set x := w * (t - w) * t⁻¹
    have hx0 : x ≠ 0 := mul_ne_zero (mul_ne_zero hw0 htw_diff) (inv_ne_zero ht0)
    have hy_sub_x : y - x = (t - w) ^ 2 * t⁻¹ := by
      dsimp [x, y]; field_simp [ht0]
    have hy_add_x : y + x = (t - w) * (t + w) * t⁻¹ := by
      dsimp [x, y]; field_simp [ht0]
    have hy_ne_x : y ≠ x := by
      intro hEq
      have h0 : y - x = 0 := sub_eq_zero.mpr hEq
      rw [hy_sub_x] at h0
      exact mul_ne_zero (pow_ne_zero 2 htw_diff) (inv_ne_zero ht0) h0
    have hy_ne_nx : y ≠ -x := by
      intro hEq
      have h0 : y + x = 0 := by linear_combination hEq
      rw [hy_add_x] at h0
      exact mul_ne_zero (mul_ne_zero htw_diff htw_sum) (inv_ne_zero ht0) h0
    refine ⟨(x, y), ⟨⟨hx0, htw_diff⟩, hy_ne_x, hy_ne_nx⟩, ?_⟩
    ext
    · dsimp only
      rw [hy_sub_x]
      dsimp [y]
      field_simp [ht0, htw_diff]
    · dsimp only
      rw [hy_sub_x]
      dsimp [x, y]
      field_simp [ht0, htw_diff]
  · intro ⟨x, y⟩ hxy
    simp only [D_xy, U, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hxy
    have hx0 : x ≠ 0 := hxy.1.1.1
    have hy0 : y ≠ 0 := hxy.1.2.1
    have hd : y - x ≠ 0 := sub_ne_zero.mpr hxy.2.1
    congr 1
    field_simp [hx0, hy0, hd]
    ring

/-- Specialization of Proposition 11.2 to the canonical exponential character
`stdAddChar p` (`e_p(x) = exp(2π i x.val / p)`). -/
theorem kloosterman_product_identity_stdAddChar {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {a gamma : ZMod p} (ha : a ≠ 0) (hgamma : gamma ≠ 0) :
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    hyperKl112 (stdAddChar p) a (-a) gamma =
      kloostermanK (stdAddChar p) a gamma * kloostermanK (stdAddChar p) a (-gamma) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact kloosterman_product_identity hp2 (stdAddChar_ne_one hp.out.two_le) ha hgamma

/-! ## Part 3: Theorem 11.3(i)–(iii) (`thm:kl112-mellin`) — Zero-Freq, Plancherel, & Mellin -/

/-- The `ℂ`-valued quadratic character `χ_2` on `ZMod p`. -/
noncomputable def quadCharC (p : ℕ) [Fact p.Prime] : MulChar (ZMod p) ℂ :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

private lemma ringChar_zmod_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  exact hp2

private lemma quadCharC_isQuadratic {p : ℕ} [Fact p.Prime] :
    (quadCharC p).IsQuadratic :=
  (quadraticChar_isQuadratic (ZMod p)).comp _

private lemma quadCharC_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    quadCharC p ≠ 1 := by
  have hq_ne : quadraticChar (ZMod p) ≠ 1 := quadraticChar_ne_one (ringChar_zmod_ne_two hp2)
  exact (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr hq_ne

private lemma quadCharC_inv {p : ℕ} [Fact p.Prime] :
    (quadCharC p)⁻¹ = quadCharC p :=
  quadCharC_isQuadratic.inv

private lemma quadCharC_sq_eq_one {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    quadCharC p (x ^ 2) = 1 := by
  unfold quadCharC
  simp [quadraticChar_sq_one' hx]

private lemma quadCharC_self_mul {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    quadCharC p x * quadCharC p x = 1 := by
  rw [← map_mul, ← sq, quadCharC_sq_eq_one hx]

private lemma quadCharC_inv_elem {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    quadCharC p x⁻¹ = quadCharC p x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have h1 : quadCharC p x * quadCharC p x⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx, map_one]
    have h2 := quadCharC_self_mul hx
    calc
      quadCharC p x⁻¹ = (quadCharC p x * quadCharC p x) * quadCharC p x⁻¹ := by rw [h2, one_mul]
      _ = quadCharC p x * (quadCharC p x * quadCharC p x⁻¹) := by ring
      _ = quadCharC p x := by rw [h1, mul_one]

/-- Key quadratic character-sum evaluation: for `c ≠ 0` in `ZMod p` (`p` odd prime),
`∑_{w : ZMod p} ψ(c w^2) = χ_2(c) τ(χ_2)` and `∑_{w ≠ 0} ψ(c w^2) = χ_2(c) τ(χ_2) - 1`. -/
theorem sum_addChar_sq_eq_quad_gaussSum {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {psi : AddChar (ZMod p) ℂ} (hpsi : psi ≠ 1) {c : ZMod p} (hc : c ≠ 0) :
    (∑ w : ZMod p, psi (c * w ^ 2)) = quadCharC p c * gaussSum (quadCharC p) psi ∧
    (∑ w ∈ (Finset.univ : Finset (ZMod p)).erase 0, psi (c * w ^ 2)) =
      quadCharC p c * gaussSum (quadCharC p) psi - 1 := by
  have hprim : psi.IsPrimitive := AddChar.IsPrimitive.of_ne_one hpsi
  have hchar2 : ringChar (ZMod p) ≠ 2 := ringChar_zmod_ne_two hp2
  have hfull : (∑ w : ZMod p, psi (c * w ^ 2)) = quadCharC p c * gaussSum (quadCharC p) psi := by
    -- Group w by s = w^2
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : ZMod p => w ^ 2)
      (fun _ _ => Finset.mem_univ _)]
    have hfiber : ∀ s ∈ (Finset.univ : Finset (ZMod p)),
        (∑ w ∈ (Finset.univ : Finset (ZMod p)).filter (fun w => w ^ 2 = s), psi (c * w ^ 2)) =
          (quadCharC p s + 1) * psi (c * s) := by
      intro s _
      have hcongr :
          (∑ w ∈ (Finset.univ : Finset (ZMod p)).filter (fun w => w ^ 2 = s), psi (c * w ^ 2)) =
            ∑ _w ∈ (Finset.univ : Finset (ZMod p)).filter (fun w => w ^ 2 = s), psi (c * s) :=
        Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard_int : (((Finset.univ : Finset (ZMod p)).filter (fun w => w ^ 2 = s)).card : ℤ) =
          quadraticChar (ZMod p) s + 1 := by
        have hset : (Finset.univ : Finset (ZMod p)).filter (fun w => w ^ 2 = s) =
            {w : ZMod p | w ^ 2 = s}.toFinset := by
          ext w; simp
        rw [hset, quadraticChar_card_sqrts hchar2 s]
      have hcard_c : (((Finset.univ : Finset (ZMod p)).filter (fun w => w ^ 2 = s)).card : ℂ) =
          ((quadraticChar (ZMod p) s : ℤ) : ℂ) + 1 := by
        exact_mod_cast hcard_int
      rw [hcard_c]
      rfl
    rw [Finset.sum_congr rfl hfiber]
    simp_rw [add_mul, one_mul]
    rw [Finset.sum_add_distrib]
    have hsum0 : (∑ s : ZMod p, psi (c * s)) = 0 := by
      simpa [mul_comm, hc] using AddChar.sum_mulShift c hprim
    rw [hsum0, add_zero]
    have hshift : (∑ s : ZMod p, quadCharC p s * psi (c * s)) =
        gaussSum (quadCharC p) (psi.mulShift (Units.mk0 c hc)) := rfl
    rw [hshift, gaussSum_mulShift_eq, quadCharC_inv]
    rfl
  refine ⟨hfull, ?_⟩
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
    (fun w => psi (c * w ^ 2)) (Finset.mem_univ 0)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    AddChar.map_zero_eq_one] at hsplit
  rw [hfull] at hsplit
  linear_combination hsplit

private lemma gaussSum_quadCharC_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {psi : AddChar (ZMod p) ℂ} (hpsi : psi ≠ 1) :
    (gaussSum (quadCharC p) psi) ^ 2 = quadCharC p (-1) * (p : ℂ) := by
  have h := gaussSum_sq (quadCharC_ne_one hp2) quadCharC_isQuadratic
    (AddChar.IsPrimitive.of_ne_one hpsi)
  rw [ZMod.card p] at h
  exact h

private lemma gaussSum_mulShift_all {p : ℕ} [Fact p.Prime]
    {chi : MulChar (ZMod p) ℂ} (hchi : chi ≠ 1) (psi : AddChar (ZMod p) ℂ) (x : ZMod p) :
    (∑ t : ZMod p, chi t * psi (x * t)) = chi⁻¹ x * gaussSum chi psi := by
  by_cases hx : x = 0
  · subst hx
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one,
      MulChar.sum_eq_zero_of_ne_one hchi, MulChar.map_zero, zero_mul]
  · change gaussSum chi (psi.mulShift (Units.mk0 x hx)) = _
    rw [gaussSum_mulShift_eq]
    rfl

/-- **Theorem 11.3(i) (Reality of `Kl_{1,1,2}(a, b, γ; p)`)**:
For every prime `p`, every `ψ : AddChar (ZMod p) ℂ`, and all `a, b, γ ∈ ZMod p`,
`star (hyperKl112 ψ a b γ) = hyperKl112 ψ a b γ` (hence `(hyperKl112 ψ a b γ).im = 0`). -/
theorem hyperKl112_conj_self {p : ℕ} [hp : Fact p.Prime]
    (psi : AddChar (ZMod p) ℂ) (a b gamma : ZMod p) :
    star (hyperKl112 psi a b gamma) = hyperKl112 psi a b gamma ∧
      (hyperKl112 psi a b gamma).im = 0 := by
  have hchar_pos : 0 < ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n]; exact hp.out.pos
  have hstar : star (hyperKl112 psi a b gamma) = hyperKl112 psi a b gamma := by
    unfold hyperKl112
    simp only [star_sum]
    set U := (Finset.univ : Finset (ZMod p)).erase 0
    refine Finset.sum_bij (fun w _ => -w) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hw ⊢
      exact neg_ne_zero.mpr hw
    · intro w1 _ w2 _ h; exact neg_injective h
    · intro w hw
      simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hw ⊢
      exact ⟨-w, neg_ne_zero.mpr hw, neg_neg w⟩
    · intro w _
      refine Finset.sum_bij (fun t _ => -t) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at ht ⊢
        exact neg_ne_zero.mpr ht
      · intro t1 _ t2 _ h; exact neg_injective h
      · intro t ht
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at ht ⊢
        exact ⟨-t, neg_ne_zero.mpr ht, neg_neg t⟩
      · intro t _
        rw [← starRingEnd_apply, AddChar.starComp_apply hchar_pos, AddChar.inv_apply,
          neg_sq, inv_neg, inv_neg]
        congr 1
        ring
  refine ⟨hstar, ?_⟩
  have him := congrArg Complex.im hstar
  simp only [RCLike.star_def, Complex.conj_im] at him
  linarith

/-- **Theorem 11.3(i) (Zero-Frequency Evaluation `Kl_{1,1,2}(a, b, 0; p) = χ_2(-a b) p + 1`)**:
For every odd prime `p` (`p ≠ 2`), nontrivial `ψ`, and non-zero `a, b ∈ ZMod p`,
`hyperKl112 ψ a b 0 = χ_2(-a b) p + 1`. -/
theorem hyperKl112_zero_freq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {psi : AddChar (ZMod p) ℂ} (hpsi : psi ≠ 1)
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    hyperKl112 psi a b 0 = quadCharC p (-a * b) * (p : ℂ) + 1 := by
  unfold hyperKl112
  rw [Finset.sum_comm]
  set U := (Finset.univ : Finset (ZMod p)).erase 0
  have hinner : ∀ t ∈ U,
      (∑ w ∈ U, psi (a * t + b * w ^ 2 * t⁻¹ + 0 * w⁻¹)) =
        psi (a * t) * (quadCharC p (b * t⁻¹) * gaussSum (quadCharC p) psi - 1) := by
    intro t ht
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    have hfactor : ∀ w ∈ U,
        psi (a * t + b * w ^ 2 * t⁻¹ + 0 * w⁻¹) =
          psi (a * t) * psi ((b * t⁻¹) * w ^ 2) := by
      intro w _
      rw [← AddChar.map_add_eq_mul]
      congr 1; ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum,
      (sum_addChar_sq_eq_quad_gaussSum hp2 hpsi (mul_ne_zero hb (inv_ne_zero ht0))).2]
  rw [Finset.sum_congr rfl hinner]
  have hexpand : ∀ t ∈ U,
      psi (a * t) * (quadCharC p (b * t⁻¹) * gaussSum (quadCharC p) psi - 1) =
        (quadCharC p b * gaussSum (quadCharC p) psi) * (quadCharC p t * psi (a * t)) -
        psi (a * t) := by
    intro t _
    rw [map_mul (quadCharC p), quadCharC_inv_elem]
    ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum_chi :
      (∑ t ∈ U, quadCharC p t * psi (a * t)) =
        quadCharC p a * gaussSum (quadCharC p) psi := by
    have hadd0 := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
      (fun t => quadCharC p t * psi (a * t)) (Finset.mem_univ 0)
    simp only [MulChar.map_zero, zero_mul, zero_add] at hadd0
    rw [hadd0, gaussSum_mulShift_all (quadCharC_ne_one hp2) psi a, quadCharC_inv]
  rw [hsum_chi, sum_nz_mulShift hpsi ha]
  calc
    (quadCharC p b * gaussSum (quadCharC p) psi) *
        (quadCharC p a * gaussSum (quadCharC p) psi) - (-1)
        = (quadCharC p a * quadCharC p b) * (gaussSum (quadCharC p) psi) ^ 2 + 1 := by ring
    _ = (quadCharC p a * quadCharC p b) * (quadCharC p (-1) * (p : ℂ)) + 1 := by
        rw [gaussSum_quadCharC_sq hp2 hpsi]
    _ = (quadCharC p (-1) * quadCharC p a * quadCharC p b) * (p : ℂ) + 1 := by ring
    _ = quadCharC p (-a * b) * (p : ℂ) + 1 := by
        rw [← map_mul, ← map_mul, show (-1 : ZMod p) * a * b = -a * b by ring]

/-- **Theorem 11.3(i) (All-`γ` Kloosterman Product Formula)**:
For every odd prime `p` (`p ≠ 2`), nontrivial `ψ`, `a ≠ 0`, and **all** `γ ∈ ZMod p`,
`Kl_{1,1,2}(a, -a, γ; p) = K(a, γ; p) K(a, -γ; p) + p · 1_{γ = 0}`. -/
theorem hyperKl112_all_gamma_product {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {psi : AddChar (ZMod p) ℂ} (hpsi : psi ≠ 1)
    {a : ZMod p} (ha : a ≠ 0) (gamma : ZMod p) :
    hyperKl112 psi a (-a) gamma =
      kloostermanK psi a gamma * kloostermanK psi a (-gamma) +
      (if gamma = 0 then (p : ℂ) else 0) := by
  by_cases hg : gamma = 0
  · subst hg
    simp only [↓reduceIte, neg_zero]
    rw [hyperKl112_zero_freq hp2 hpsi ha (neg_ne_zero.mpr ha)]
    have ha2 : -a * -a = a ^ 2 := by ring
    rw [ha2, quadCharC_sq_eq_one ha, one_mul]
    have hK0 : kloostermanK psi a 0 = -1 := by
      unfold kloostermanK
      simp only [zero_mul, add_zero]
      exact sum_nz_mulShift hpsi ha
    rw [hK0]
    ring
  · simp only [hg, ↓reduceIte, add_zero]
    exact kloosterman_product_identity hp2 hpsi ha hg

/-- Frobenius trace `a_p(E_λ^{Leg}) = - ∑_{u ∈ ZMod p} χ_2(u (u - 1)(u - λ))` of the Legendre
elliptic curve `E_λ^{Leg} : Y^2 = X (X - 1)(X - λ)` (`Theorem 11.3(ii)`). -/
noncomputable def legendreEllipticAp (p : ℕ) [Fact p.Prime] (lam : ZMod p) : ℂ :=
  - ∑ u : ZMod p, quadCharC p (u * (u - 1) * (u - lam))

/-- **Theorem 11.3(ii) (`eq:kl112-planch`, Exact Additive Plancherel & Legendre Elliptic-Curve Cross-Correlation)**:
For every odd prime `p` (`p ≠ 2`), nontrivial `ψ`, and non-zero `a, b_1, b_2 ∈ ZMod p`:
* If `b_1 = b_2`, `∑_{γ ∈ ZMod p} Kl_{1,1,2}(a, b_1, γ; p)^2 = p^3 - (1 + χ_2(a b_1)) p^2 - p`;
* If `b_1 ≠ b_2`, `∑_{γ ∈ ZMod p} Kl_{1,1,2}(a, b_1, γ; p) Kl_{1,1,2}(a, b_2, γ; p) = -χ_2(a b_2) a_p(E_{b_1 b_2⁻¹}^{Leg}) p^2 - p^2 - p`. -/
theorem hyperKl112_additive_plancherel {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {psi : AddChar (ZMod p) ℂ} (hpsi : psi ≠ 1)
    {a b1 b2 : ZMod p} (ha : a ≠ 0) (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) :
    (∑ gamma : ZMod p, hyperKl112 psi a b1 gamma * hyperKl112 psi a b2 gamma) =
      if b1 = b2 then
        (p : ℂ) ^ 3 - (1 + quadCharC p (a * b1)) * (p : ℂ) ^ 2 - (p : ℂ)
      else
        - quadCharC p (a * b2) * legendreEllipticAp p (b1 * b2⁻¹) * (p : ℂ) ^ 2 -
          (p : ℂ) ^ 2 - (p : ℂ) := by
  have hprim : psi.IsPrimitive := AddChar.IsPrimitive.of_ne_one hpsi
  set U := (Finset.univ : Finset (ZMod p)).erase 0
  -- Re-index second factor by (w2, t2) ↦ (-w2, -t2) so γ-sum gives δ_{w1 = w2}
  have hneg_kl2 : ∀ gamma : ZMod p,
      hyperKl112 psi a b2 gamma =
        ∑ w2 ∈ U, ∑ t2 ∈ U, psi (-a * t2 - b2 * w2 ^ 2 * t2⁻¹ - gamma * w2⁻¹) := by
    intro gamma
    unfold hyperKl112
    refine Finset.sum_bij (fun w _ => -w) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hw ⊢
      exact neg_ne_zero.mpr hw
    · intro w1 _ w2 _ h; exact neg_injective h
    · intro w hw
      simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hw ⊢
      exact ⟨-w, neg_ne_zero.mpr hw, neg_neg w⟩
    · intro w _
      refine Finset.sum_bij (fun t _ => -t) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at ht ⊢
        exact neg_ne_zero.mpr ht
      · intro t1 _ t2 _ h; exact neg_injective h
      · intro t ht
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at ht ⊢
        exact ⟨-t, neg_ne_zero.mpr ht, neg_neg t⟩
      · intro t _
        rw [neg_sq, inv_neg, inv_neg]
        congr 1; ring
  -- Expand and sum over γ ∈ ZMod p first
  have hgamma_collapse :
      (∑ gamma : ZMod p, hyperKl112 psi a b1 gamma * hyperKl112 psi a b2 gamma) =
        (p : ℂ) * ∑ t1 ∈ U, ∑ t2 ∈ U,
          psi (a * (t1 - t2)) *
            (∑ w ∈ U, psi ((b1 * t1⁻¹ - b2 * t2⁻¹) * w ^ 2)) := by
    have hrw : ∀ gamma : ZMod p,
        hyperKl112 psi a b1 gamma * hyperKl112 psi a b2 gamma =
          ∑ w1 ∈ U, ∑ w2 ∈ U,
            ((∑ t1 ∈ U, psi (a * t1 + b1 * w1 ^ 2 * t1⁻¹)) *
             (∑ t2 ∈ U, psi (-a * t2 - b2 * w2 ^ 2 * t2⁻¹))) *
            psi (gamma * (w1⁻¹ - w2⁻¹)) := by
      intro gamma
      rw [hneg_kl2 gamma]
      unfold hyperKl112
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun w1 _ => ?_
      refine Finset.sum_congr rfl fun w2 _ => ?_
      rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t1 _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t2 _ => ?_
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1; ring
    simp_rw [hrw]
    rw [Finset.sum_comm]
    have hswap :
        (∑ w1 ∈ U, ∑ x : ZMod p, ∑ w2 ∈ U,
          ((∑ t1 ∈ U, psi (a * t1 + b1 * w1 ^ 2 * t1⁻¹)) *
           (∑ t2 ∈ U, psi (-a * t2 - b2 * w2 ^ 2 * t2⁻¹))) *
          psi (x * (w1⁻¹ - w2⁻¹))) =
        ∑ w1 ∈ U, ∑ w2 ∈ U,
          ((∑ t1 ∈ U, psi (a * t1 + b1 * w1 ^ 2 * t1⁻¹)) *
           (∑ t2 ∈ U, psi (-a * t2 - b2 * w2 ^ 2 * t2⁻¹))) *
          (∑ x : ZMod p, psi (x * (w1⁻¹ - w2⁻¹))) := by
      refine Finset.sum_congr rfl fun w1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w2 _ => ?_
      rw [← Finset.mul_sum]
    rw [hswap]
    have hw_orth : ∀ w1 ∈ U,
        (∑ w2 ∈ U,
          ((∑ t1 ∈ U, psi (a * t1 + b1 * w1 ^ 2 * t1⁻¹)) *
           (∑ t2 ∈ U, psi (-a * t2 - b2 * w2 ^ 2 * t2⁻¹))) *
          (∑ x : ZMod p, psi (x * (w1⁻¹ - w2⁻¹)))) =
        (p : ℂ) *
          ((∑ t1 ∈ U, psi (a * t1 + b1 * w1 ^ 2 * t1⁻¹)) *
           (∑ t2 ∈ U, psi (-a * t2 - b2 * w1 ^ 2 * t2⁻¹))) := by
      intro w1 hw1
      rw [Finset.sum_eq_single w1]
      · rw [sub_self, AddChar.sum_mulShift 0 hprim, ZMod.card p]
        simp [mul_comm]
      · intro w2 _ hw2_ne
        have hinv_ne : w1⁻¹ - w2⁻¹ ≠ 0 :=
          sub_ne_zero.mpr (fun hEq => hw2_ne (inv_injective hEq).symm)
        rw [AddChar.sum_mulShift _ hprim]
        simp [hinv_ne]
      · intro hnot; exact absurd hw1 hnot
    rw [Finset.sum_congr rfl hw_orth, ← Finset.mul_sum]
    congr 1
    -- Swap w1 outside to inside (t1, t2)
    have hcombine_t : ∀ w ∈ U,
        (∑ t1 ∈ U, psi (a * t1 + b1 * w ^ 2 * t1⁻¹)) *
          (∑ t2 ∈ U, psi (-a * t2 - b2 * w ^ 2 * t2⁻¹)) =
        ∑ t1 ∈ U, ∑ t2 ∈ U,
          psi (a * (t1 - t2)) * psi ((b1 * t1⁻¹ - b2 * t2⁻¹) * w ^ 2) := by
      intro w _
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun t1 _ => ?_
      refine Finset.sum_congr rfl fun t2 _ => ?_
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1; ring
    rw [Finset.sum_congr rfl hcombine_t, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    rw [← Finset.mul_sum]
  rw [hgamma_collapse]
  -- Uniform evaluation of ∑_{w ∈ U} ψ(Δ w^2) = p · 1_{Δ = 0} - 1 + χ_2(Δ) τ(χ_2)
  set G := gaussSum (quadCharC p) psi
  have hw_eval : ∀ Δ : ZMod p,
      (∑ w ∈ U, psi (Δ * w ^ 2)) =
        (if Δ = 0 then (p : ℂ) else 0) - 1 + quadCharC p Δ * G := by
    intro Δ
    by_cases hΔ : Δ = 0
    · subst hΔ
      have hcard_U : U.card = p - 1 := by
        simp [U, ZMod.card p]
      have hp1 : (1 : ℕ) ≤ p := (Fact.out : p.Prime).pos
      simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one,
        hcard_U, Nat.cast_sub hp1, Nat.cast_one, ↓reduceIte, MulChar.map_zero, add_zero]
    · simp only [hΔ, ↓reduceIte, zero_sub]
      rw [(sum_addChar_sq_eq_quad_gaussSum hp2 hpsi hΔ).2]
      ring
  have hsplit3 :
      (∑ t1 ∈ U, ∑ t2 ∈ U,
        psi (a * (t1 - t2)) * (∑ w ∈ U, psi ((b1 * t1⁻¹ - b2 * t2⁻¹) * w ^ 2))) =
      (∑ t1 ∈ U, ∑ t2 ∈ U,
        psi (a * (t1 - t2)) * (if b1 * t1⁻¹ - b2 * t2⁻¹ = 0 then (p : ℂ) else 0)) -
      (∑ t1 ∈ U, ∑ t2 ∈ U, psi (a * (t1 - t2))) +
      G * (∑ t1 ∈ U, ∑ t2 ∈ U,
        psi (a * (t1 - t2)) * quadCharC p (b1 * t1⁻¹ - b2 * t2⁻¹)) := by
    have hpt : ∀ t1 ∈ U, ∀ t2 ∈ U,
        psi (a * (t1 - t2)) * (∑ w ∈ U, psi ((b1 * t1⁻¹ - b2 * t2⁻¹) * w ^ 2)) =
          (psi (a * (t1 - t2)) * (if b1 * t1⁻¹ - b2 * t2⁻¹ = 0 then (p : ℂ) else 0) -
            psi (a * (t1 - t2))) +
          G * (psi (a * (t1 - t2)) * quadCharC p (b1 * t1⁻¹ - b2 * t2⁻¹)) := by
      intro t1 _ t2 _
      rw [hw_eval]
      ring
    calc
      (∑ t1 ∈ U, ∑ t2 ∈ U,
          psi (a * (t1 - t2)) * (∑ w ∈ U, psi ((b1 * t1⁻¹ - b2 * t2⁻¹) * w ^ 2)))
          = ∑ t1 ∈ U, ∑ t2 ∈ U,
              ((psi (a * (t1 - t2)) * (if b1 * t1⁻¹ - b2 * t2⁻¹ = 0 then (p : ℂ) else 0) -
                psi (a * (t1 - t2))) +
              G * (psi (a * (t1 - t2)) * quadCharC p (b1 * t1⁻¹ - b2 * t2⁻¹))) :=
          Finset.sum_congr rfl fun t1 ht1 => Finset.sum_congr rfl (hpt t1 ht1)
      _ = _ := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit3]
  -- Evaluate Term 1: Δ = 0 ↔ t2 = b2 * b1⁻¹ * t1
  have hterm1 :
      (∑ t1 ∈ U, ∑ t2 ∈ U,
        psi (a * (t1 - t2)) * (if b1 * t1⁻¹ - b2 * t2⁻¹ = 0 then (p : ℂ) else 0)) =
      if b1 = b2 then (p : ℂ) * ((p : ℂ) - 1) else -(p : ℂ) := by
    have ht2_single : ∀ t1 ∈ U,
        (∑ t2 ∈ U, psi (a * (t1 - t2)) * (if b1 * t1⁻¹ - b2 * t2⁻¹ = 0 then (p : ℂ) else 0)) =
          (p : ℂ) * psi ((a * (1 - b2 * b1⁻¹)) * t1) := by
      intro t1 ht1
      have ht1_0 : t1 ≠ 0 := (Finset.mem_erase.mp ht1).1
      set t2_star := b2 * b1⁻¹ * t1
      have ht2_star_mem : t2_star ∈ U := by
        simp only [t2_star, U, Finset.mem_erase, Finset.mem_univ, and_true]
        exact mul_ne_zero (mul_ne_zero hb2 (inv_ne_zero hb1)) ht1_0
      rw [Finset.sum_eq_single t2_star]
      · have hΔ0 : b1 * t1⁻¹ - b2 * t2_star⁻¹ = 0 := by
          dsimp [t2_star]
          field_simp [hb1, hb2, ht1_0]
          ring
        simp only [hΔ0, ↓reduceIte]
        rw [mul_comm]
        congr 2; dsimp [t2_star]; ring
      · intro t2 ht2 hne
        have ht2_0 : t2 ≠ 0 := (Finset.mem_erase.mp ht2).1
        have hΔ_ne : b1 * t1⁻¹ - b2 * t2⁻¹ ≠ 0 := by
          intro h0
          apply hne
          dsimp [t2_star]
          have h1 : b1 * t2 = b2 * t1 := by
            have := congrArg (fun z => z * (t1 * t2)) h0
            field_simp [ht1_0, ht2_0] at this
            linear_combination this
          field_simp [hb1]
          linear_combination h1
        simp [hΔ_ne]
      · intro hnot; exact absurd ht2_star_mem hnot
    rw [Finset.sum_congr rfl ht2_single, ← Finset.mul_sum]
    by_cases hb12 : b1 = b2
    · subst hb12
      rw [div_self hb1 |> fun _ => mul_inv_cancel₀ hb1, sub_self, mul_zero]
      have hcard_U : U.card = p - 1 := by simp [U, ZMod.card p]
      have hp1 : (1 : ℕ) ≤ p := (Fact.out : p.Prime).pos
      simp [hcard_U, Nat.cast_sub hp1]
    · simp only [hb12, ↓reduceIte]
      have hc_ne : a * (1 - b2 * b1⁻¹) ≠ 0 := by
        refine mul_ne_zero ha (sub_ne_zero.mpr ?_)
        intro h1
        apply hb12
        have := congrArg (· * b1) h1.symm
        rw [mul_assoc, inv_mul_cancel₀ hb1, mul_one, one_mul] at this
        exact this.symm
      rw [sum_nz_mulShift hpsi hc_ne]
      ring
  -- Evaluate Term 2: ∑_{t1, t2 ∈ U} ψ(a (t1 - t2)) = (-1) * (-1) = 1
  have hterm2 : (∑ t1 ∈ U, ∑ t2 ∈ U, psi (a * (t1 - t2))) = 1 := by
    have hfac : (∑ t1 ∈ U, ∑ t2 ∈ U, psi (a * (t1 - t2))) =
        (∑ t1 ∈ U, psi (a * t1)) * (∑ t2 ∈ U, psi ((-a) * t2)) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1; ring
    rw [hfac, sum_nz_mulShift hpsi ha, sum_nz_mulShift hpsi (neg_ne_zero.mpr ha)]
    ring
  -- Evaluate Term 3 via t1 = u * t2
  have hterm3 :
      G * (∑ t1 ∈ U, ∑ t2 ∈ U,
        psi (a * (t1 - t2)) * quadCharC p (b1 * t1⁻¹ - b2 * t2⁻¹)) =
      quadCharC p (-a) * (p : ℂ) *
        (∑ u : ZMod p, quadCharC p (u * (u - 1) * (b1 - b2 * u))) := by
    rw [Finset.sum_comm]
    have hsub_u : ∀ t2 ∈ U,
        (∑ t1 ∈ U, psi (a * (t1 - t2)) * quadCharC p (b1 * t1⁻¹ - b2 * t2⁻¹)) =
          ∑ u ∈ U, quadCharC p (u * (b1 - b2 * u)) *
            (quadCharC p t2 * psi ((a * (u - 1)) * t2)) := by
      intro t2 ht2
      have ht2_0 : t2 ≠ 0 := (Finset.mem_erase.mp ht2).1
      symm
      refine Finset.sum_bij (fun u _ => u * t2) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢
        exact mul_ne_zero hu ht2_0
      · intro u1 _ u2 _ hEq
        exact mul_right_cancel₀ ht2_0 hEq
      · intro t1 ht1
        have ht1_0 : t1 ≠ 0 := (Finset.mem_erase.mp ht1).1
        refine ⟨t1 * t2⁻¹, ?_, by field_simp [ht2_0]⟩
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true]
        exact mul_ne_zero ht1_0 (inv_ne_zero ht2_0)
      · intro u hu
        have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
        have hΔ : b1 * (u * t2)⁻¹ - b2 * t2⁻¹ = u⁻¹ * (b1 - b2 * u) * t2⁻¹ := by
          field_simp [hu0, ht2_0]
        rw [hΔ, map_mul (quadCharC p) (u⁻¹ * (b1 - b2 * u)) t2⁻¹,
          map_mul (quadCharC p) u⁻¹ (b1 - b2 * u),
          quadCharC_inv_elem u, quadCharC_inv_elem t2,
          map_mul (quadCharC p) u (b1 - b2 * u)]
        have hlin : (a * (u - 1)) * t2 = a * (u * t2 - t2) := by ring
        rw [hlin]
        ring
    rw [Finset.sum_congr rfl hsub_u, Finset.sum_comm]
    have ht2_gauss : ∀ u ∈ U,
        (∑ t2 ∈ U, quadCharC p (u * (b1 - b2 * u)) *
          (quadCharC p t2 * psi ((a * (u - 1)) * t2))) =
        quadCharC p (u * (b1 - b2 * u)) * (quadCharC p (a * (u - 1)) * G) := by
      intro u _
      rw [← Finset.mul_sum]
      congr 1
      have hadd0 := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
        (fun t2 => quadCharC p t2 * psi ((a * (u - 1)) * t2)) (Finset.mem_univ 0)
      simp only [MulChar.map_zero, zero_mul, zero_add] at hadd0
      rw [hadd0, gaussSum_mulShift_all (quadCharC_ne_one hp2) psi (a * (u - 1)), quadCharC_inv]
    rw [Finset.sum_congr rfl ht2_gauss]
    have hpull :
        G * (∑ u ∈ U, quadCharC p (u * (b1 - b2 * u)) * (quadCharC p (a * (u - 1)) * G)) =
          (G ^ 2 * quadCharC p a) *
            (∑ u ∈ U, quadCharC p (u * (u - 1) * (b1 - b2 * u))) := by
      have hpt_u : ∀ u ∈ U,
          quadCharC p (u * (b1 - b2 * u)) * (quadCharC p (a * (u - 1)) * G) =
            (G * quadCharC p a) * quadCharC p (u * (u - 1) * (b1 - b2 * u)) := by
        intro u _
        rw [map_mul (quadCharC p) a (u - 1)]
        calc
          quadCharC p (u * (b1 - b2 * u)) * (quadCharC p a * quadCharC p (u - 1) * G)
              = (G * quadCharC p a) * (quadCharC p (u * (b1 - b2 * u)) * quadCharC p (u - 1)) := by
                ring
          _ = (G * quadCharC p a) * quadCharC p (u * (u - 1) * (b1 - b2 * u)) := by
                rw [← map_mul]; congr 2; ring
      rw [Finset.sum_congr rfl hpt_u, ← Finset.mul_sum]
      ring
    rw [hpull]
    have hG2 : G ^ 2 = quadCharC p (-1) * (p : ℂ) := gaussSum_quadCharC_sq hp2 hpsi
    rw [hG2]
    have hadd_u0 :
        (∑ u ∈ U, quadCharC p (u * (u - 1) * (b1 - b2 * u))) =
          ∑ u : ZMod p, quadCharC p (u * (u - 1) * (b1 - b2 * u)) := by
      have h0 := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
        (fun u => quadCharC p (u * (u - 1) * (b1 - b2 * u))) (Finset.mem_univ 0)
      simp only [zero_mul, MulChar.map_zero, zero_add] at h0
      exact h0
    rw [hadd_u0]
    calc
      (quadCharC p (-1) * (p : ℂ) * quadCharC p a) *
          (∑ u : ZMod p, quadCharC p (u * (u - 1) * (b1 - b2 * u)))
          = ((quadCharC p (-1) * quadCharC p a) * (p : ℂ)) *
              (∑ u : ZMod p, quadCharC p (u * (u - 1) * (b1 - b2 * u))) := by ring
      _ = quadCharC p (-a) * (p : ℂ) *
            (∑ u : ZMod p, quadCharC p (u * (u - 1) * (b1 - b2 * u))) := by
            rw [← map_mul]; congr 3; ring
  rw [hterm1, hterm2, hterm3]
  by_cases hb12 : b1 = b2
  · subst hb12
    simp only [↓reduceIte]
    -- Evaluate ∑_u χ_2(u (u - 1)(b1 - b1 u)) = -χ_2(-b1)
    have hdiag_u :
        (∑ u : ZMod p, quadCharC p (u * (u - 1) * (b1 - b1 * u))) =
          - quadCharC p (-b1) := by
      have hpt : ∀ u : ZMod p,
          quadCharC p (u * (u - 1) * (b1 - b1 * u)) =
            if u = 1 then 0 else quadCharC p (-b1) * quadCharC p u := by
        intro u
        by_cases hu1 : u = 1
        · subst hu1; simp
        · simp only [hu1, ↓reduceIte]
          have hrw : u * (u - 1) * (b1 - b1 * u) = (-b1) * u * (u - 1) ^ 2 := by ring
          rw [hrw, map_mul, map_mul, quadCharC_sq_eq_one (sub_ne_zero.mpr hu1), mul_one]
      simp_rw [hpt]
      have hsum_all : (∑ u : ZMod p, quadCharC p u) = 0 :=
        MulChar.sum_eq_zero_of_ne_one (quadCharC_ne_one hp2)
      have hsplit1 := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
        (fun u => quadCharC p u) (Finset.mem_univ 1)
      rw [map_one, hsum_all] at hsplit1
      have herase1 : (∑ u ∈ (Finset.univ : Finset (ZMod p)).erase 1, quadCharC p u) = -1 := by
        linear_combination hsplit1
      have hite_sum :
          (∑ u : ZMod p, (if u = 1 then (0 : ℂ) else quadCharC p (-b1) * quadCharC p u)) =
            quadCharC p (-b1) * (∑ u ∈ (Finset.univ : Finset (ZMod p)).erase 1, quadCharC p u) := by
        rw [Finset.mul_sum, ← Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
          (fun u => if u = 1 then (0 : ℂ) else quadCharC p (-b1) * quadCharC p u)
          (Finset.mem_univ 1)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hne1 : u ≠ 1 := (Finset.mem_erase.mp hu).1
        simp [hne1]
      rw [hite_sum, herase1]
      ring
    rw [hdiag_u]
    have hprod_ab1 : quadCharC p (-a) * quadCharC p (-b1) = quadCharC p (a * b1) := by
      rw [← map_mul]; congr 1; ring
    calc
      (p : ℂ) * ((p : ℂ) * ((p : ℂ) - 1) - 1 +
          quadCharC p (-a) * (p : ℂ) * (-quadCharC p (-b1)))
          = (p : ℂ) ^ 3 - (1 + quadCharC p (-a) * quadCharC p (-b1)) * (p : ℂ) ^ 2 - (p : ℂ) := by
            ring
      _ = (p : ℂ) ^ 3 - (1 + quadCharC p (a * b1)) * (p : ℂ) ^ 2 - (p : ℂ) := by
            rw [hprod_ab1]
  · simp only [hb12, ↓reduceIte]
    have hoff_u :
        (∑ u : ZMod p, quadCharC p (u * (u - 1) * (b1 - b2 * u))) =
          - quadCharC p (-b2) * legendreEllipticAp p (b1 * b2⁻¹) := by
      unfold legendreEllipticAp
      have hpt : ∀ u : ZMod p,
          quadCharC p (u * (u - 1) * (b1 - b2 * u)) =
            quadCharC p (-b2) * quadCharC p (u * (u - 1) * (u - b1 * b2⁻¹)) := by
        intro u
        rw [← map_mul]
        congr 1
        field_simp [hb2]
        ring
      simp_rw [hpt, ← Finset.mul_sum]
      ring
    rw [hoff_u]
    have hprod_ab2 : quadCharC p (-a) * quadCharC p (-b2) = quadCharC p (a * b2) := by
      rw [← map_mul]; congr 1; ring
    calc
      (p : ℂ) * (-(p : ℂ) - 1 +
          quadCharC p (-a) * (p : ℂ) * (-quadCharC p (-b2) * legendreEllipticAp p (b1 * b2⁻¹)))
          = -(quadCharC p (-a) * quadCharC p (-b2)) *
              legendreEllipticAp p (b1 * b2⁻¹) * (p : ℂ) ^ 2 - (p : ℂ) ^ 2 - (p : ℂ) := by
            ring
      _ = -quadCharC p (a * b2) * legendreEllipticAp p (b1 * b2⁻¹) * (p : ℂ) ^ 2 -
            (p : ℂ) ^ 2 - (p : ℂ) := by
            rw [hprod_ab2]

/-- **Theorem 11.3(ii) Fourth-Moment Corollary**:
For every odd prime `p` (`p ≠ 2`), nontrivial `ψ`, and `a ≠ 0`,
`∑_{γ ≠ 0} K(a, γ; p)^2 K(a, -γ; p)^2 = p^3 - (2 + χ_2(-1)) p^2 - 3 p - 1`. -/
theorem kloosterman_fourth_moment_product {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {psi : AddChar (ZMod p) ℂ} (hpsi : psi ≠ 1) {a : ZMod p} (ha : a ≠ 0) :
    (∑ gamma ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      (kloostermanK psi a gamma) ^ 2 * (kloostermanK psi a (-gamma)) ^ 2) =
      (p : ℂ) ^ 3 - (2 + quadCharC p (-1)) * (p : ℂ) ^ 2 - 3 * (p : ℂ) - 1 := by
  have hplanch := hyperKl112_additive_plancherel hp2 hpsi ha
    (neg_ne_zero.mpr ha) (neg_ne_zero.mpr ha)
  simp only [↓reduceIte] at hplanch
  have ha_neg : a * -a = (-1) * a ^ 2 := by ring
  rw [ha_neg, map_mul, quadCharC_sq_eq_one ha, mul_one] at hplanch
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
    (fun gamma => hyperKl112 psi a (-a) gamma * hyperKl112 psi a (-a) gamma)
    (Finset.mem_univ 0)
  rw [hyperKl112_zero_freq hp2 hpsi ha (neg_ne_zero.mpr ha),
    show -a * -a = a ^ 2 by ring, quadCharC_sq_eq_one ha, one_mul] at hsplit
  have herase :
      (∑ gamma ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        (kloostermanK psi a gamma) ^ 2 * (kloostermanK psi a (-gamma)) ^ 2) =
      ∑ gamma ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        hyperKl112 psi a (-a) gamma * hyperKl112 psi a (-a) gamma := by
    refine Finset.sum_congr rfl fun gamma hg => ?_
    have hg0 : gamma ≠ 0 := (Finset.mem_erase.mp hg).1
    rw [kloosterman_product_identity hp2 hpsi ha hg0]
    ring
  rw [herase]
  rw [hplanch] at hsplit
  linear_combination hsplit

/-! ### Theorem 11.3(iii) (`eq:kl112-mellin`): Multiplicative Mellin Gauss-Sum Factorization -/

/-- **Theorem 11.3(iii) (Trivial Character `χ = 1` Mellin Evaluation)**:
`∑_{γ ≠ 0} Kl_{1,1,2}(a, b, γ; p) = -χ_2(-a b) p - 1`. -/
theorem hyperKl112_mellin_trivial {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {psi : AddChar (ZMod p) ℂ} (hpsi : psi ≠ 1)
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∑ gamma ∈ (Finset.univ : Finset (ZMod p)).erase 0, hyperKl112 psi a b gamma) =
      - quadCharC p (-a * b) * (p : ℂ) - 1 := by
  have hprim : psi.IsPrimitive := AddChar.IsPrimitive.of_ne_one hpsi
  have hall0 : (∑ gamma : ZMod p, hyperKl112 psi a b gamma) = 0 := by
    unfold hyperKl112
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hpt : ∀ gamma : ZMod p,
        psi (a * t + b * w ^ 2 * t⁻¹ + gamma * w⁻¹) =
          psi (a * t + b * w ^ 2 * t⁻¹) * psi (gamma * w⁻¹) := by
      intro gamma
      rw [← AddChar.map_add_eq_mul]
    simp_rw [hpt, ← Finset.mul_sum]
    have hsum_w : (∑ gamma : ZMod p, psi (gamma * w⁻¹)) = 0 := by
      simpa [inv_ne_zero hw0] using AddChar.sum_mulShift w⁻¹ hprim
    rw [hsum_w, mul_zero]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
    (fun gamma => hyperKl112 psi a b gamma) (Finset.mem_univ 0)
  rw [hyperKl112_zero_freq hp2 hpsi ha hb, hall0] at hsplit
  linear_combination hsplit

/-- **Theorem 11.3(iii) (General Nontrivial Character Mellin Reduction)**:
For every nontrivial multiplicative character `χ ≠ 1` on `ZMod p`,
`∑_{γ ≠ 0} χ(γ) Kl_{1,1,2}(a, b, γ; p) = τ(χ)^2 ∑_{u ≠ 0} χ(u) χ⁻¹(a + b u^2)`. -/
theorem hyperKl112_mellin_reduction {p : ℕ} [Fact p.Prime]
    {psi : AddChar (ZMod p) ℂ}
    {chi : MulChar (ZMod p) ℂ} (hchi : chi ≠ 1)
    (a b : ZMod p) :
    (∑ gamma ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      chi gamma * hyperKl112 psi a b gamma) =
      (gaussSum chi psi) ^ 2 *
        ∑ u ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          chi u * chi⁻¹ (a + b * u ^ 2) := by
  set U := (Finset.univ : Finset (ZMod p)).erase 0
  unfold hyperKl112
  have hpush :
      (∑ gamma ∈ U, chi gamma *
        ∑ w ∈ U, ∑ t ∈ U, psi (a * t + b * w ^ 2 * t⁻¹ + gamma * w⁻¹)) =
      ∑ gamma ∈ U, ∑ w ∈ U, ∑ t ∈ U,
        chi gamma * psi (a * t + b * w ^ 2 * t⁻¹ + gamma * w⁻¹) := by
    refine Finset.sum_congr rfl fun gamma _ => ?_
    simp_rw [Finset.mul_sum]
  rw [hpush, Finset.sum_comm]
  have hw_step : ∀ w ∈ U,
      (∑ gamma ∈ U, ∑ t ∈ U, chi gamma * psi (a * t + b * w ^ 2 * t⁻¹ + gamma * w⁻¹)) =
        gaussSum chi psi * ∑ t ∈ U, chi w * psi (a * t + b * w ^ 2 * t⁻¹) := by
    intro w hw
    have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hpt : ∀ gamma ∈ U,
        chi gamma * psi (a * t + b * w ^ 2 * t⁻¹ + gamma * w⁻¹) =
          psi (a * t + b * w ^ 2 * t⁻¹) * (chi gamma * psi (w⁻¹ * gamma)) := by
      intro gamma _
      rw [AddChar.map_add_eq_mul, show gamma * w⁻¹ = w⁻¹ * gamma by ring]
      ring
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    have hadd0 := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
      (fun gamma => chi gamma * psi (w⁻¹ * gamma)) (Finset.mem_univ 0)
    simp only [MulChar.map_zero, zero_mul, zero_add] at hadd0
    rw [hadd0, gaussSum_mulShift_all hchi psi w⁻¹]
    have hchi_inv_inv : chi⁻¹ w⁻¹ = chi w := by
      have h1 : chi⁻¹ w⁻¹ * chi⁻¹ w = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hw0, map_one]
      have h2 : chi w * chi⁻¹ w = 1 := by
        rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (isUnit_iff_ne_zero.mpr hw0)]
      have hunit_ne : chi⁻¹ w ≠ 0 := fun h0 => by rw [h0, mul_zero] at h2; exact zero_ne_one h2
      exact mul_right_cancel₀ hunit_ne (h1.trans h2.symm)
    rw [hchi_inv_inv]
    ring
  rw [Finset.sum_congr rfl hw_step, ← Finset.mul_sum]
  -- Swap t and w, then substitute w = t * u
  rw [Finset.sum_comm]
  have hsub_u : ∀ t ∈ U,
      (∑ w ∈ U, chi w * psi (a * t + b * w ^ 2 * t⁻¹)) =
        ∑ u ∈ U, chi u * (chi t * psi ((a + b * u ^ 2) * t)) := by
    intro t ht
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    symm
    refine Finset.sum_bij (fun u _ => t * u) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢
      exact mul_ne_zero ht0 hu
    · intro u1 _ u2 _ hEq
      exact mul_left_cancel₀ ht0 hEq
    · intro w hw
      have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
      refine ⟨t⁻¹ * w, ?_, by field_simp [ht0]⟩
      simp only [U, Finset.mem_erase, Finset.mem_univ, and_true]
      exact mul_ne_zero (inv_ne_zero ht0) hw0
    · intro u _
      rw [map_mul chi t u]
      have hphase : (a + b * u ^ 2) * t = a * t + b * (t * u) ^ 2 * t⁻¹ := by
        field_simp [ht0]
      rw [hphase]
      ring
  rw [Finset.sum_congr rfl hsub_u, Finset.sum_comm]
  have ht_gauss : ∀ u ∈ U,
      (∑ t ∈ U, chi u * (chi t * psi ((a + b * u ^ 2) * t))) =
        gaussSum chi psi * (chi u * chi⁻¹ (a + b * u ^ 2)) := by
    intro u _
    rw [← Finset.mul_sum]
    have hadd0 := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
      (fun t => chi t * psi ((a + b * u ^ 2) * t)) (Finset.mem_univ 0)
    simp only [MulChar.map_zero, zero_mul, zero_add] at hadd0
    rw [hadd0, gaussSum_mulShift_all hchi psi (a + b * u ^ 2)]
    ring
  rw [Finset.sum_congr rfl ht_gauss, ← Finset.mul_sum]
  ring

/-- **Theorem 11.3(iii) (Odd-Character Mellin Vanishing `χ(-1) = -1`)**:
Whenever `χ(-1) = -1` (`p` odd prime), `∑_{γ ≠ 0} χ(γ) Kl_{1,1,2}(a, b, γ; p) = 0`. -/
theorem hyperKl112_mellin_odd_vanishing {p : ℕ} [Fact p.Prime]
    {psi : AddChar (ZMod p) ℂ}
    {chi : MulChar (ZMod p) ℂ} (hodd : chi (-1) = -1)
    (a b : ZMod p) :
    (∑ gamma ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      chi gamma * hyperKl112 psi a b gamma) = 0 := by
  have hchi_ne1 : chi ≠ 1 := by
    rintro rfl
    have h1 : (1 : MulChar (ZMod p) ℂ) (-1) = 1 :=
      MulChar.one_apply isUnit_neg_one
    rw [h1] at hodd
    norm_num at hodd
  rw [hyperKl112_mellin_reduction hchi_ne1 a b]
  set U := (Finset.univ : Finset (ZMod p)).erase 0
  set S := ∑ u ∈ U, chi u * chi⁻¹ (a + b * u ^ 2)
  have hneg : S = -S := by
    have hbij : S = ∑ u ∈ U, chi (-u) * chi⁻¹ (a + b * (-u) ^ 2) := by
      refine Finset.sum_bij (fun u _ => -u) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢
        exact neg_ne_zero.mpr hu
      · intro u1 _ u2 _ h; exact neg_injective h
      · intro u hu
        simp only [U, Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢
        exact ⟨-u, neg_ne_zero.mpr hu, neg_neg u⟩
      · intro u _; simp only [neg_neg]
    have hpt : ∀ u ∈ U,
        chi (-u) * chi⁻¹ (a + b * (-u) ^ 2) = -(chi u * chi⁻¹ (a + b * u ^ 2)) := by
      intro u _
      rw [show (-u : ZMod p) = (-1) * u by ring, map_mul, hodd]
      have hsq : ((-1 : ZMod p) * u) ^ 2 = u ^ 2 := by ring
      rw [hsq]
      ring
    calc
      S = ∑ u ∈ U, chi (-u) * chi⁻¹ (a + b * (-u) ^ 2) := hbij
      _ = ∑ u ∈ U, -(chi u * chi⁻¹ (a + b * u ^ 2)) := Finset.sum_congr rfl hpt
      _ = -S := by rw [Finset.sum_neg_distrib]
  have hS0 : S = 0 := by linear_combination (1 / 2 : ℂ) * hneg
  rw [hS0, mul_zero]

/-- **Jacobi–Gauss Product Lemma for Square-Root Characters `φ^2 = χ ≠ 1`**:
When `p` is an odd prime, `ψ ≠ 1`, and `φ^2 = χ ≠ 1`, for all non-zero `a, b ∈ ZMod p`,
`τ(χ)^2 ∑_{s : ZMod p} φ(s) χ⁻¹(a + b s) = φ⁻¹(a b) τ(χ) τ(φ)^2`. -/
private lemma jacobi_gauss_half_char {p : ℕ} [Fact p.Prime]
    {psi : AddChar (ZMod p) ℂ} (hpsi : psi ≠ 1)
    {chi phi : MulChar (ZMod p) ℂ} (hchi : chi ≠ 1) (hsq : phi ^ 2 = chi)
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    (gaussSum chi psi) ^ 2 * (∑ s : ZMod p, phi s * chi⁻¹ (a + b * s)) =
      phi⁻¹ (a * b) * gaussSum chi psi * (gaussSum phi psi) ^ 2 := by
  have hprim : psi.IsPrimitive := AddChar.IsPrimitive.of_ne_one hpsi
  have hp_c_ne : ((Fintype.card (ZMod p) : ℕ) : ℂ) ≠ 0 := by
    rw [ZMod.card p]
    exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hphi_ne1 : phi ≠ 1 := by
    rintro rfl
    exact hchi (by rw [← hsq, one_pow])
  have hchi_inv_ne1 : chi⁻¹ ≠ 1 := inv_ne_one.mpr hchi
  have hphi_inv_ne1 : phi⁻¹ ≠ 1 := inv_ne_one.mpr hphi_ne1
  have hprod_char : phi * chi⁻¹ = phi⁻¹ := by
    rw [← hsq, sq]
    ext u
    simp [mul_inv_rev]
  have hchi_even : chi (-1) = 1 := by
    rw [← hsq, sq, MulChar.mul_apply]
    have hpm : phi (-1) ^ 2 = 1 := by
      rw [← map_pow]
      have : (-1 : ZMod p) ^ 2 = 1 := by ring
      rw [this, map_one]
    linear_combination hpm
  have hphi_neg1_sq : phi (-1) * phi (-1) = 1 := by
    have : (phi * phi) (-1) = chi (-1) := by rw [← sq, hsq]
    simpa [MulChar.mul_apply, hchi_even] using this
  -- Step 1: Relate J := ∑_v φ(v) χ⁻¹(1 - v) to Gauss sums via gaussSum_mul
  set J : ℂ := ∑ v : ZMod p, phi v * chi⁻¹ (1 - v)
  have hg_mul := gaussSum_mul phi chi⁻¹ psi
  have hinner_J : ∀ t : ZMod p,
      (∑ x : ZMod p, phi x * chi⁻¹ (t - x) * psi t) =
        phi⁻¹ t * J * psi t := by
    intro t
    by_cases ht : t = 0
    · subst ht
      simp only [MulChar.map_zero, zero_mul]
      have h0 : (∑ x : ZMod p, phi x * chi⁻¹ (0 - x)) = 0 := by
        have hpt : ∀ x : ZMod p, phi x * chi⁻¹ (0 - x) = chi⁻¹ (-1) * phi⁻¹ x := by
          intro x
          rw [zero_sub, show (-x : ZMod p) = (-1) * x by ring, map_mul]
          calc
            phi x * (chi⁻¹ (-1) * chi⁻¹ x) = chi⁻¹ (-1) * ((phi * chi⁻¹) x) := by
                rw [MulChar.mul_apply]; ring
            _ = chi⁻¹ (-1) * phi⁻¹ x := by rw [hprod_char]
        simp_rw [hpt, ← Finset.mul_sum, MulChar.sum_eq_zero_of_ne_one hphi_inv_ne1, mul_zero]
      rw [← Finset.sum_mul, h0, zero_mul]
    · rw [← Finset.sum_mul]
      congr 1
      have hbij :
          (∑ x : ZMod p, phi x * chi⁻¹ (t - x)) =
            ∑ v : ZMod p, phi (t * v) * chi⁻¹ (t - t * v) := by
        symm
        exact Fintype.sum_bijective _ (mulLeft_bijective₀ t ht) _ _ (fun _ => rfl)
      rw [hbij]
      have hpt : ∀ v : ZMod p,
          phi (t * v) * chi⁻¹ (t - t * v) = phi⁻¹ t * (phi v * chi⁻¹ (1 - v)) := by
        intro v
        rw [show t - t * v = t * (1 - v) by ring, map_mul, map_mul]
        calc
          phi t * phi v * (chi⁻¹ t * chi⁻¹ (1 - v))
              = ((phi * chi⁻¹) t) * (phi v * chi⁻¹ (1 - v)) := by
                rw [MulChar.mul_apply]; ring
          _ = phi⁻¹ t * (phi v * chi⁻¹ (1 - v)) := by rw [hprod_char]
      simp_rw [hpt, ← Finset.mul_sum]
      rfl
  simp_rw [hinner_J] at hg_mul
  have hg_J : gaussSum phi psi * gaussSum chi⁻¹ psi = J * gaussSum phi⁻¹ psi := by
    rw [hg_mul]
    unfold gaussSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  -- Step 2: Re-index s = (-a * b⁻¹) * v in ∑_s φ(s) χ⁻¹(a + b s)
  have hs_to_J :
      (∑ s : ZMod p, phi s * chi⁻¹ (a + b * s)) =
        phi (-1) * phi⁻¹ (a * b) * J := by
    have hcoeff_ne : -a * b⁻¹ ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr ha) (inv_ne_zero hb)
    have hbij :
        (∑ s : ZMod p, phi s * chi⁻¹ (a + b * s)) =
          ∑ v : ZMod p, phi ((-a * b⁻¹) * v) * chi⁻¹ (a + b * ((-a * b⁻¹) * v)) := by
      symm
      exact Fintype.sum_bijective _ (mulLeft_bijective₀ (-a * b⁻¹) hcoeff_ne) _ _ (fun _ => rfl)
    rw [hbij]
    have hpt' : ∀ v : ZMod p,
        phi ((-a * b⁻¹) * v) * chi⁻¹ (a + b * ((-a * b⁻¹) * v)) =
          (phi (-1) * phi⁻¹ (a * b)) * (phi v * chi⁻¹ (1 - v)) := by
      intro v
      have hlin : a + b * ((-a * b⁻¹) * v) = a * (1 - v) := by
        field_simp [hb]; ring
      rw [hlin, map_mul phi (-a * b⁻¹) v, map_mul chi⁻¹ a (1 - v),
        show (-a * b⁻¹ : ZMod p) = (-1) * a * b⁻¹ by ring,
        map_mul phi ((-1) * a) b⁻¹, map_mul phi (-1) a]
      have hphi_b : phi b⁻¹ = phi⁻¹ b := by
        have h1 : phi b * phi b⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hb, map_one]
        have h2 : phi b * phi⁻¹ b = 1 := by
          rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (isUnit_iff_ne_zero.mpr hb)]
        have hb_ne0 : phi b ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact zero_ne_one h1
        exact mul_left_cancel₀ hb_ne0 (h1.trans h2.symm)
      have hchi_a : phi a * chi⁻¹ a = phi⁻¹ a := by
        rw [← MulChar.mul_apply, hprod_char]
      rw [hphi_b, map_mul phi⁻¹ a b]
      calc
        phi (-1) * phi a * phi⁻¹ b * phi v * (chi⁻¹ a * chi⁻¹ (1 - v))
            = phi (-1) * ((phi a * chi⁻¹ a) * phi⁻¹ b) * (phi v * chi⁻¹ (1 - v)) := by ring
        _ = (phi (-1) * (phi⁻¹ a * phi⁻¹ b)) * (phi v * chi⁻¹ (1 - v)) := by
              rw [hchi_a]
    simp_rw [hpt', ← Finset.mul_sum]
    rfl
  -- Step 3: Gauss-sum reflection identities τ(χ) τ(χ⁻¹) = p and τ(φ) τ(φ⁻¹) = φ(-1) p
  have htau_chi : gaussSum chi psi * gaussSum chi⁻¹ psi = (Fintype.card (ZMod p) : ℂ) := by
    have h1 := gaussSum_mul_gaussSum_eq_card hchi hprim
    have h2 : gaussSum chi⁻¹ psi⁻¹ = chi⁻¹ (-1) * gaussSum chi⁻¹ psi :=
      gaussSum_inv_right chi⁻¹ psi
    have hchi_inv_even : chi⁻¹ (-1) = 1 := by
      have : chi (-1) * chi⁻¹ (-1) = 1 := by
        rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply isUnit_neg_one]
      rw [hchi_even, one_mul] at this
      exact this
    rw [h2, hchi_inv_even, one_mul] at h1
    exact h1
  have htau_phi : gaussSum phi psi * gaussSum phi⁻¹ psi =
      phi (-1) * (Fintype.card (ZMod p) : ℂ) := by
    have h1 := gaussSum_mul_gaussSum_eq_card hphi_ne1 hprim
    have h2 : gaussSum phi⁻¹ psi⁻¹ = phi⁻¹ (-1) * gaussSum phi⁻¹ psi :=
      gaussSum_inv_right phi⁻¹ psi
    have hphi_inv_neg1 : phi⁻¹ (-1) = phi (-1) := by
      have : phi (-1) * phi⁻¹ (-1) = 1 := by
        rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply isUnit_neg_one]
      calc
        phi⁻¹ (-1) = (phi (-1) * phi (-1)) * phi⁻¹ (-1) := by rw [hphi_neg1_sq, one_mul]
        _ = phi (-1) * (phi (-1) * phi⁻¹ (-1)) := by ring
        _ = phi (-1) := by rw [this, mul_one]
    rw [h2, hphi_inv_neg1] at h1
    calc
      gaussSum phi psi * gaussSum phi⁻¹ psi
          = (phi (-1) * phi (-1)) * (gaussSum phi psi * gaussSum phi⁻¹ psi) := by
            rw [hphi_neg1_sq, one_mul]
      _ = phi (-1) * (gaussSum phi psi * (phi (-1) * gaussSum phi⁻¹ psi)) := by ring
      _ = phi (-1) * (Fintype.card (ZMod p) : ℂ) := by rw [h1]
  have htau_phi_inv_ne : gaussSum phi⁻¹ psi ≠ 0 :=
    gaussSum_ne_zero_of_nontrivial hp_c_ne hphi_inv_ne1 hprim
  -- Cancel gaussSum phi⁻¹ psi
  rw [hs_to_J]
  apply mul_right_cancel₀ htau_phi_inv_ne
  calc
    (gaussSum chi psi) ^ 2 * (phi (-1) * phi⁻¹ (a * b) * J) * gaussSum phi⁻¹ psi
        = phi (-1) * phi⁻¹ (a * b) * (gaussSum chi psi) ^ 2 * (J * gaussSum phi⁻¹ psi) := by ring
    _ = phi (-1) * phi⁻¹ (a * b) * (gaussSum chi psi) ^ 2 *
          (gaussSum phi psi * gaussSum chi⁻¹ psi) := by rw [← hg_J]
    _ = phi (-1) * phi⁻¹ (a * b) * gaussSum chi psi * gaussSum phi psi *
          (gaussSum chi psi * gaussSum chi⁻¹ psi) := by ring
    _ = phi (-1) * phi⁻¹ (a * b) * gaussSum chi psi * gaussSum phi psi *
          (Fintype.card (ZMod p) : ℂ) := by rw [htau_chi]
    _ = phi⁻¹ (a * b) * gaussSum chi psi * gaussSum phi psi *
          (phi (-1) * (Fintype.card (ZMod p) : ℂ)) := by ring
    _ = phi⁻¹ (a * b) * gaussSum chi psi * gaussSum phi psi *
          (gaussSum phi psi * gaussSum phi⁻¹ psi) := by rw [← htau_phi]
    _ = (phi⁻¹ (a * b) * gaussSum chi psi * (gaussSum phi psi) ^ 2) * gaussSum phi⁻¹ psi := by
          ring

/-- **Theorem 11.3(iii) (`eq:kl112-mellin`, Even Nontrivial Character Jacobi–Gauss Factorization)**:
For every odd prime `p` (`p ≠ 2`), nontrivial `ψ`, `a, b ≠ 0`, and every nontrivial character
`χ = φ^2 ≠ 1` on `ZMod p`,
`∑_{γ ≠ 0} χ(γ) Kl_{1,1,2}(a, b, γ; p) = τ(χ) (φ⁻¹(a b) τ(φ)^2 + (φ χ_2)⁻¹(a b) τ(φ χ_2)^2)`. -/
theorem hyperKl112_mellin_even_factorization {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {psi : AddChar (ZMod p) ℂ} (hpsi : psi ≠ 1)
    {chi phi : MulChar (ZMod p) ℂ} (hchi : chi ≠ 1) (hsq : phi ^ 2 = chi)
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∑ gamma ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      chi gamma * hyperKl112 psi a b gamma) =
      gaussSum chi psi *
        (phi⁻¹ (a * b) * (gaussSum phi psi) ^ 2 +
          (phi * quadCharC p)⁻¹ (a * b) * (gaussSum (phi * quadCharC p) psi) ^ 2) := by
  rw [hyperKl112_mellin_reduction hchi a b]
  have hchar2 : ringChar (ZMod p) ≠ 2 := ringChar_zmod_ne_two hp2
  set U := (Finset.univ : Finset (ZMod p)).erase 0
  -- Group ∑_{u ∈ U} χ(u) χ⁻¹(a + b u^2) by s = u^2 ∈ U
  have hu_to_s :
      (∑ u ∈ U, chi u * chi⁻¹ (a + b * u ^ 2)) =
        (∑ s : ZMod p, phi s * chi⁻¹ (a + b * s)) +
        (∑ s : ZMod p, (phi * quadCharC p) s * chi⁻¹ (a + b * s)) := by
    have hadd_u0 :
        (∑ u ∈ U, chi u * chi⁻¹ (a + b * u ^ 2)) =
          ∑ u : ZMod p, phi (u ^ 2) * chi⁻¹ (a + b * u ^ 2) := by
      have h0 := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
        (fun u => chi u * chi⁻¹ (a + b * u ^ 2)) (Finset.mem_univ 0)
      simp only [MulChar.map_zero, zero_mul, zero_add] at h0
      rw [h0]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← hsq, sq, MulChar.mul_apply, ← map_mul, ← sq]
    rw [hadd_u0]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : ZMod p => u ^ 2)
      (fun _ _ => Finset.mem_univ _)]
    have hfiber : ∀ s ∈ (Finset.univ : Finset (ZMod p)),
        (∑ u ∈ (Finset.univ : Finset (ZMod p)).filter (fun u => u ^ 2 = s),
          phi (u ^ 2) * chi⁻¹ (a + b * u ^ 2)) =
        phi s * chi⁻¹ (a + b * s) + (phi * quadCharC p) s * chi⁻¹ (a + b * s) := by
      intro s _
      have hcongr :
          (∑ u ∈ (Finset.univ : Finset (ZMod p)).filter (fun u => u ^ 2 = s),
            phi (u ^ 2) * chi⁻¹ (a + b * u ^ 2)) =
          ∑ _u ∈ (Finset.univ : Finset (ZMod p)).filter (fun u => u ^ 2 = s),
            (phi s * chi⁻¹ (a + b * s)) :=
        Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hcard_int : (((Finset.univ : Finset (ZMod p)).filter (fun u => u ^ 2 = s)).card : ℤ) =
          quadraticChar (ZMod p) s + 1 := by
        have hset : (Finset.univ : Finset (ZMod p)).filter (fun u => u ^ 2 = s) =
            {u : ZMod p | u ^ 2 = s}.toFinset := by
          ext u; simp
        rw [hset, quadraticChar_card_sqrts hchar2 s]
      have hcard_c : (((Finset.univ : Finset (ZMod p)).filter (fun u => u ^ 2 = s)).card : ℂ) =
          quadCharC p s + 1 := by
        have : (((Finset.univ : Finset (ZMod p)).filter (fun u => u ^ 2 = s)).card : ℂ) =
            ((quadraticChar (ZMod p) s : ℤ) : ℂ) + 1 := by exact_mod_cast hcard_int
        exact this
      rw [hcard_c, MulChar.mul_apply]
      ring
    rw [Finset.sum_congr rfl hfiber, Finset.sum_add_distrib]
  have hsq2 : (phi * quadCharC p) ^ 2 = chi := by
    rw [mul_pow, hsq, quadCharC_isQuadratic.sq_eq_one, mul_one]
  rw [hu_to_s, mul_add,
    jacobi_gauss_half_char hpsi hchi hsq ha hb,
    jacobi_gauss_half_char hpsi hchi hsq2 ha hb]
  ring

/-! ## Part 4: Proposition 9.10(i) Bézout Reciprocity & Proposition 10.30(i) `μ_4`-Vanishing -/

/-- **Proposition 9.10(i) (`prop:sq-kloosterman`, Double-Modulus Coprimality & Three-Way Bézout
Partial-Fraction Congruence)**:
Let `q_1, q_2 ≥ 1`, `IsCoprime u_1 q_1`, `IsCoprime u_2 q_2`, `g = gcd(q_1, q_2)` (`q_j = g q_j'`),
`A = u_1 q_2' - u_2 q_1' ≠ 0`, `d_0 = gcd(A, g)` (`g = d_0 g_0`, `A = d_0 A_0`), and
`ℓ_0 = g_0 q_1' q_2'`. Then:
1. `IsCoprime A_0 ℓ_0` and `IsCoprime d_0 (q_1' q_2')`;
2. When `ℓ_0` is odd and `IsCoprime g_0 (q_1' q_2')`, any integer representatives
   `inv4A0_l0`, `inv4u1`, `invg0_1`, `invq2_1`, `inv4u2`, `invg0_2`, `invq1_2`, `inv4A0_g0`,
   `invq12_g0` of the respective modular inverses satisfy the exact three-way partial-fraction
   congruence modulo `1` (both as integer divisibility by `ℓ_0` and as an integer difference in `ℚ`). -/
theorem bezout_three_way_partial_fraction
    {q1' q2' g0 d0 u1 u2 A0 : ℤ}
    (hq1' : 0 < q1') (hq2' : 0 < q2') (hg0 : 0 < g0) (_hd0 : 0 < d0)
    (hcop_q' : IsCoprime q1' q2')
    (hcop_A0_g0 : IsCoprime A0 g0)
    (hA_eq : d0 * A0 = u1 * q2' - u2 * q1')
    (hcop_u1 : IsCoprime u1 (d0 * g0 * q1'))
    (hcop_u2 : IsCoprime u2 (d0 * g0 * q2')) :
    let l0 := g0 * q1' * q2'
    IsCoprime A0 l0 ∧
      IsCoprime d0 (q1' * q2') ∧
      ∀ (inv4A0_l0 inv4u1 invg0_1 invq2_1 inv4u2 invg0_2 invq1_2 inv4A0_g0 invq12_g0 : ℤ),
        IsCoprime g0 (q1' * q2') →
        IsCoprime (4 : ℤ) l0 →
        l0 ∣ (4 * A0 * inv4A0_l0 - 1) →
        q1' ∣ (4 * u1 * inv4u1 - 1) →
        q1' ∣ (g0 * invg0_1 - 1) →
        q1' ∣ (q2' * invq2_1 - 1) →
        q2' ∣ (4 * u2 * inv4u2 - 1) →
        q2' ∣ (g0 * invg0_2 - 1) →
        q2' ∣ (q1' * invq1_2 - 1) →
        g0 ∣ (4 * A0 * inv4A0_g0 - 1) →
        g0 ∣ ((q1' * q2') * invq12_g0 - 1) →
        ∃ k : ℤ,
          (inv4A0_l0 : ℚ) / (l0 : ℚ) -
            ((inv4u1 * d0 * invg0_1 * invq2_1 ^ 2 : ℤ) / (q1' : ℚ) -
             (inv4u2 * d0 * invg0_2 * invq1_2 ^ 2 : ℤ) / (q2' : ℚ) +
             (inv4A0_g0 * invq12_g0 : ℤ) / (g0 : ℚ)) = (k : ℚ) := by
  dsimp only
  set l0 := g0 * q1' * q2'
  -- 1a. IsCoprime d0 q1' and IsCoprime d0 q2'
  have hcop_u1_q1' : IsCoprime u1 q1' := hcop_u1.of_mul_right_right
  have hcop_u2_q2' : IsCoprime u2 q2' := hcop_u2.of_mul_right_right
  have hcop_u1_d0 : IsCoprime u1 d0 := hcop_u1.of_mul_right_left.of_mul_right_left
  have hcop_u2_d0 : IsCoprime u2 d0 := hcop_u2.of_mul_right_left.of_mul_right_left
  have hcop_d0_q1' : IsCoprime d0 q1' := by
    -- Any common factor of d0 and q1' divides d0*A0 + u2*q1' = u1*q2', coprime to d0 (u1) and q1' (u1, q2')
    have hcop_prod : IsCoprime (u1 * q2') q1' := hcop_u1_q1'.mul_left hcop_q'.symm
    rcases hcop_prod with ⟨a, b, hab⟩
    rcases hcop_u1_d0 with ⟨c, e, hce⟩
    -- Wait: d0 might share factor with q2'? No, we only need gcd(d0, q1') = 1!
    -- If p ∣ d0 and p ∣ q1', then p ∣ d0*A0 + u2*q1' = u1*q2'; since p ∣ q1', gcd(p, u1*q2') = 1!
    refine ⟨a * A0, a * u2 + b, ?_⟩
    calc
      a * A0 * d0 + (a * u2 + b) * q1'
          = a * (d0 * A0 + u2 * q1') + b * q1' := by ring
      _ = a * (u1 * q2') + b * q1' := by rw [hA_eq]; ring
      _ = 1 := hab
  have hcop_d0_q2' : IsCoprime d0 q2' := by
    have hcop_prod : IsCoprime (u2 * q1') q2' := hcop_u2_q2'.mul_left hcop_q'
    rcases hcop_prod with ⟨a, b, hab⟩
    refine ⟨-a * A0, a * u1 + b, ?_⟩
    calc
      -a * A0 * d0 + (a * u1 + b) * q2'
          = a * (u1 * q2' - d0 * A0) + b * q2' := by ring
      _ = a * (u2 * q1') + b * q2' := by rw [hA_eq]; ring
      _ = 1 := hab
  have hcop_d0_q12 : IsCoprime d0 (q1' * q2') := hcop_d0_q1'.mul_right hcop_d0_q2'
  -- 1b. IsCoprime A0 q1' and IsCoprime A0 q2', hence IsCoprime A0 l0
  have hcop_A0_q1' : IsCoprime A0 q1' := by
    have hcop_prod : IsCoprime (u1 * q2') q1' := hcop_u1_q1'.mul_left hcop_q'.symm
    rcases hcop_prod with ⟨a, b, hab⟩
    refine ⟨a * d0, a * u2 + b, ?_⟩
    calc
      a * d0 * A0 + (a * u2 + b) * q1'
          = a * (d0 * A0 + u2 * q1') + b * q1' := by ring
      _ = a * (u1 * q2') + b * q1' := by rw [hA_eq]; ring
      _ = 1 := hab
  have hcop_A0_q2' : IsCoprime A0 q2' := by
    have hcop_prod : IsCoprime (u2 * q1') q2' := hcop_u2_q2'.mul_left hcop_q'
    rcases hcop_prod with ⟨a, b, hab⟩
    refine ⟨-a * d0, a * u1 + b, ?_⟩
    calc
      -a * d0 * A0 + (a * u1 + b) * q2'
          = a * (u1 * q2' - d0 * A0) + b * q2' := by ring
      _ = a * (u2 * q1') + b * q2' := by rw [hA_eq]; ring
      _ = 1 := hab
  have hcop_A0_l0 : IsCoprime A0 l0 :=
    (hcop_A0_g0.mul_right hcop_A0_q1').mul_right hcop_A0_q2'
  refine ⟨hcop_A0_l0, hcop_d0_q12, ?_⟩
  -- 2. Three-way partial-fraction CRT verification
  intro inv4A0_l0 inv4u1 invg0_1 invq2_1 inv4u2 invg0_2 invq1_2 inv4A0_g0 invq12_g0
    hcop_g0_q12 hcop4 hl0_inv hq1_u hq1_g hq1_q hq2_u hq2_g hq2_q hg0_A hg0_q
  set Num : ℤ :=
    inv4A0_l0 -
      (inv4u1 * d0 * invg0_1 * invq2_1 ^ 2 * (g0 * q2') -
       inv4u2 * d0 * invg0_2 * invq1_2 ^ 2 * (g0 * q1') +
       inv4A0_g0 * invq12_g0 * (q1' * q2'))
  -- Show l0 ∣ (4 * A0 * Num), then cancel IsCoprime (4 * A0) l0
  have hcop_4A0_l0 : IsCoprime (4 * A0) l0 := hcop4.mul_left hcop_A0_l0
  have hdvd_q1' : q1' ∣ (4 * A0 * Num) := by
    have hl_q1' : q1' ∣ (4 * A0 * inv4A0_l0 - 1) :=
      dvd_trans ⟨g0 * q2', by dsimp [l0]; ring⟩ hl0_inv
    rcases hl_q1' with ⟨k0, hk0⟩
    rcases hq1_u with ⟨ku, hku⟩
    rcases hq1_g with ⟨kg, hkg⟩
    rcases hq1_q with ⟨kq, hkq⟩
    have h4u : 4 * u1 * inv4u1 = q1' * ku + 1 := by linarith
    have hg1 : g0 * invg0_1 = q1' * kg + 1 := by linarith
    have hq1 : q2' * invq2_1 = q1' * kq + 1 := by linarith
    have h4A0 : 4 * A0 * inv4A0_l0 = q1' * k0 + 1 := by linarith
    have hterm_q1 :
        4 * A0 * (inv4u1 * d0 * invg0_1 * invq2_1 ^ 2 * (g0 * q2')) =
          (4 * (d0 * A0)) * inv4u1 * (g0 * invg0_1) * invq2_1 ^ 2 * q2' := by ring
    have hId :
        4 * A0 * Num =
          (4 * A0 * inv4A0_l0) -
          ((4 * (d0 * A0)) * inv4u1 * (g0 * invg0_1) * invq2_1 ^ 2 * q2') +
          q1' * (4 * A0 * inv4u2 * d0 * invg0_2 * invq1_2 ^ 2 * g0 -
                 4 * A0 * inv4A0_g0 * invq12_g0 * q2') := by
      unfold Num; ring
    rw [hId, h4A0, hA_eq, hg1]
    have hsub1 :
        (4 * (u1 * q2' - u2 * q1')) * inv4u1 * (q1' * kg + 1) * invq2_1 ^ 2 * q2' =
          (4 * u1 * inv4u1) * (q1' * kg + 1) * (q2' * invq2_1) ^ 2 -
          q1' * (4 * u2 * inv4u1 * (q1' * kg + 1) * invq2_1 ^ 2 * q2') := by ring
    rw [hsub1, h4u, hq1]
    refine ⟨k0 - (ku * (q1' * kg + 1) * (q1' * kq + 1) ^ 2 +
        kg * (q1' * kq + 1) ^ 2 + kq * (q1' * kq + 2)) +
        4 * u2 * inv4u1 * (q1' * kg + 1) * invq2_1 ^ 2 * q2' +
        (4 * A0 * inv4u2 * d0 * invg0_2 * invq1_2 ^ 2 * g0 -
         4 * A0 * inv4A0_g0 * invq12_g0 * q2'), ?_⟩
    ring
  have hdvd_q2' : q2' ∣ (4 * A0 * Num) := by
    have hl_q2' : q2' ∣ (4 * A0 * inv4A0_l0 - 1) :=
      dvd_trans ⟨g0 * q1', by dsimp [l0]; ring⟩ hl0_inv
    rcases hl_q2' with ⟨k0, hk0⟩
    rcases hq2_u with ⟨ku, hku⟩
    rcases hq2_g with ⟨kg, hkg⟩
    rcases hq2_q with ⟨kq, hkq⟩
    have h4u : 4 * u2 * inv4u2 = q2' * ku + 1 := by linarith
    have hg2 : g0 * invg0_2 = q2' * kg + 1 := by linarith
    have hq2 : q1' * invq1_2 = q2' * kq + 1 := by linarith
    have h4A0 : 4 * A0 * inv4A0_l0 = q2' * k0 + 1 := by linarith
    have hId :
        4 * A0 * Num =
          (4 * A0 * inv4A0_l0) +
          ((4 * (d0 * A0)) * inv4u2 * (g0 * invg0_2) * invq1_2 ^ 2 * q1') -
          q2' * (4 * A0 * inv4u1 * d0 * invg0_1 * invq2_1 ^ 2 * g0 +
                 4 * A0 * inv4A0_g0 * invq12_g0 * q1') := by
      unfold Num; ring
    rw [hId, h4A0, hA_eq, hg2]
    have hsub2 :
        (4 * (u1 * q2' - u2 * q1')) * inv4u2 * (q2' * kg + 1) * invq1_2 ^ 2 * q1' =
          q2' * (4 * u1 * inv4u2 * (q2' * kg + 1) * invq1_2 ^ 2 * q1') -
          (4 * u2 * inv4u2) * (q2' * kg + 1) * (q1' * invq1_2) ^ 2 := by ring
    rw [hsub2, h4u, hq2]
    refine ⟨k0 - (ku * (q2' * kg + 1) * (q2' * kq + 1) ^ 2 +
        kg * (q2' * kq + 1) ^ 2 + kq * (q2' * kq + 2)) +
        4 * u1 * inv4u2 * (q2' * kg + 1) * invq1_2 ^ 2 * q1' -
        (4 * A0 * inv4u1 * d0 * invg0_1 * invq2_1 ^ 2 * g0 +
         4 * A0 * inv4A0_g0 * invq12_g0 * q1'), ?_⟩
    ring
  have hdvd_g0 : g0 ∣ (4 * A0 * Num) := by
    have hl_g0 : g0 ∣ (4 * A0 * inv4A0_l0 - 1) :=
      dvd_trans ⟨q1' * q2', by dsimp [l0]; ring⟩ hl0_inv
    rcases hl_g0 with ⟨k0, hk0⟩
    rcases hg0_A with ⟨kA, hkA⟩
    rcases hg0_q with ⟨kq, hkq⟩
    have h4A0 : 4 * A0 * inv4A0_l0 = g0 * k0 + 1 := by linarith
    have h4Ag : 4 * A0 * inv4A0_g0 = g0 * kA + 1 := by linarith
    have hq12 : q1' * q2' * invq12_g0 = g0 * kq + 1 := by linarith
    have hId :
        4 * A0 * Num =
          (4 * A0 * inv4A0_l0) - (4 * A0 * inv4A0_g0) * (q1' * q2' * invq12_g0) -
          g0 * (4 * A0 * inv4u1 * d0 * invg0_1 * invq2_1 ^ 2 * q2' -
                4 * A0 * inv4u2 * d0 * invg0_2 * invq1_2 ^ 2 * q1') := by
      unfold Num; ring
    rw [hId, h4A0, h4Ag, hq12]
    refine ⟨k0 - (kA * (g0 * kq + 1) + kq) -
        (4 * A0 * inv4u1 * d0 * invg0_1 * invq2_1 ^ 2 * q2' -
         4 * A0 * inv4u2 * d0 * invg0_2 * invq1_2 ^ 2 * q1'), ?_⟩
    ring
  have hdvd_q12 : (q1' * q2') ∣ (4 * A0 * Num) := hcop_q'.mul_dvd hdvd_q1' hdvd_q2'
  have hdvd_l0 : l0 ∣ (4 * A0 * Num) := by
    have : (g0 * (q1' * q2')) ∣ (4 * A0 * Num) := hcop_g0_q12.mul_dvd hdvd_g0 hdvd_q12
    simpa [l0, mul_assoc] using this
  obtain ⟨k, hk⟩ := hcop_4A0_l0.symm.dvd_of_dvd_mul_left hdvd_l0
  refine ⟨k, ?_⟩
  have hq1'_ne : (q1' : ℚ) ≠ 0 := by exact_mod_cast hq1'.ne'
  have hq2'_ne : (q2' : ℚ) ≠ 0 := by exact_mod_cast hq2'.ne'
  have hg0_ne : (g0 : ℚ) ≠ 0 := by exact_mod_cast hg0.ne'
  have hl0_ne : (l0 : ℚ) ≠ 0 := by
    dsimp [l0]; push_cast; exact mul_ne_zero (mul_ne_zero hg0_ne hq1'_ne) hq2'_ne
  have hk_rat : (Num : ℚ) = (l0 : ℚ) * (k : ℚ) := by exact_mod_cast hk
  have hfrac :
      (inv4A0_l0 : ℚ) / (l0 : ℚ) -
        ((inv4u1 * d0 * invg0_1 * invq2_1 ^ 2 : ℤ) / (q1' : ℚ) -
         (inv4u2 * d0 * invg0_2 * invq1_2 ^ 2 : ℤ) / (q2' : ℚ) +
         (inv4A0_g0 * invq12_g0 : ℤ) / (g0 : ℚ)) =
      (Num : ℚ) / (l0 : ℚ) := by
    unfold Num
    dsimp [l0]
    push_cast
    field_simp [hq1'_ne, hq2'_ne, hg0_ne]
  rw [hfrac, hk_rat, mul_div_cancel_left₀ _ hl0_ne]

/-! ### Proposition 10.30(i) (`prop:prog-K3-P3`): Multiplicative Character `μ_4`-Vanishing -/

/-- Mod-`m` curve exponential sum
`K_m(v) = ∑_{x ∈ (ZMod m)² : Q(x) = 576 n} e_m(v · x)` (`Proposition 10.30(i)`). -/
noncomputable def curveSumKm {m : ℕ} [NeZero m] (em : AddChar (ZMod m) ℂ) (n : ZMod m)
    (v : ZMod m × ZMod m) : ℂ :=
  ∑ x : ZMod m × ZMod m,
    if x.2 ^ 4 - 2 * x.1 ^ 2 * x.2 ^ 2 + 577 * x.1 ^ 4 = 576 * n
    then em (v.1 * x.1 + v.2 * x.2)
    else 0

/-- Multiplicative character average
`𝒢_j(ψ) = ∑_{u ∈ (ZMod m)ˣ} ψ(u) K_m(u v)` (`Proposition 10.30(i)`). -/
noncomputable def charAvgGj {m : ℕ} [NeZero m] (psi : MulChar (ZMod m) ℂ)
    (em : AddChar (ZMod m) ℂ) (n : ZMod m) (v : ZMod m × ZMod m) : ℂ :=
  ∑ u : (ZMod m)ˣ, psi (u : ZMod m) * curveSumKm em n ((u : ZMod m) * v.1, (u : ZMod m) * v.2)

/-- **Proposition 10.30(i) (`μ_4`-Invariance of `K_m(v)`)**:
For every `m ≥ 1` and every `4`-th root of unity `ζ ∈ (ZMod m)ˣ` (`ζ^4 = 1`),
`K_m(ζ v) = K_m(v)` identically. -/
theorem curveSumKm_mu4_invariant {m : ℕ} [NeZero m] (em : AddChar (ZMod m) ℂ) (n : ZMod m)
    (v : ZMod m × ZMod m) (zeta : (ZMod m)ˣ) (hzeta4 : zeta ^ 4 = 1) :
    curveSumKm em n ((zeta : ZMod m) * v.1, (zeta : ZMod m) * v.2) =
      curveSumKm em n v := by
  unfold curveSumKm
  have hzz : (zeta : ZMod m) * ((zeta⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := Units.mul_inv zeta
  have hzz_rev : ((zeta⁻¹ : (ZMod m)ˣ) : ZMod m) * (zeta : ZMod m) = 1 := Units.inv_mul zeta
  let mulZetaInv : ZMod m ≃ ZMod m :=
    { toFun := fun x => ((zeta⁻¹ : (ZMod m)ˣ) : ZMod m) * x
      invFun := fun x => (zeta : ZMod m) * x
      left_inv := fun x => by dsimp; rw [← mul_assoc, hzz, one_mul]
      right_inv := fun x => by dsimp; rw [← mul_assoc, hzz_rev, one_mul] }
  let equiv : (ZMod m × ZMod m) ≃ (ZMod m × ZMod m) :=
    Equiv.prodCongr mulZetaInv mulZetaInv
  rw [← Equiv.sum_comp equiv]
  refine Fintype.sum_congr _ _ fun x => ?_
  simp only [equiv, mulZetaInv, Equiv.prodCongr_apply, Equiv.coe_fn_mk,
    Prod.map_fst, Prod.map_snd]
  have hz_inv4 : ((zeta⁻¹ : (ZMod m)ˣ) : ZMod m) ^ 4 = 1 := by
    rw [← Units.val_pow_eq_pow_val, inv_pow, hzeta4, inv_one, Units.val_one]
  have hQ : (((zeta⁻¹ : (ZMod m)ˣ) : ZMod m) * x.2) ^ 4 -
      2 * (((zeta⁻¹ : (ZMod m)ˣ) : ZMod m) * x.1) ^ 2 *
        (((zeta⁻¹ : (ZMod m)ˣ) : ZMod m) * x.2) ^ 2 +
      577 * (((zeta⁻¹ : (ZMod m)ˣ) : ZMod m) * x.1) ^ 4 =
      x.2 ^ 4 - 2 * x.1 ^ 2 * x.2 ^ 2 + 577 * x.1 ^ 4 := by
    calc
      (((zeta⁻¹ : (ZMod m)ˣ) : ZMod m) * x.2) ^ 4 -
          2 * (((zeta⁻¹ : (ZMod m)ˣ) : ZMod m) * x.1) ^ 2 *
            (((zeta⁻¹ : (ZMod m)ˣ) : ZMod m) * x.2) ^ 2 +
          577 * (((zeta⁻¹ : (ZMod m)ˣ) : ZMod m) * x.1) ^ 4
          = ((zeta⁻¹ : (ZMod m)ˣ) : ZMod m) ^ 4 *
              (x.2 ^ 4 - 2 * x.1 ^ 2 * x.2 ^ 2 + 577 * x.1 ^ 4) := by ring
      _ = x.2 ^ 4 - 2 * x.1 ^ 2 * x.2 ^ 2 + 577 * x.1 ^ 4 := by rw [hz_inv4, one_mul]
  have hlin : (zeta : ZMod m) * v.1 * (((zeta⁻¹ : (ZMod m)ˣ) : ZMod m) * x.1) +
      (zeta : ZMod m) * v.2 * (((zeta⁻¹ : (ZMod m)ˣ) : ZMod m) * x.2) =
      v.1 * x.1 + v.2 * x.2 := by
    calc
      (zeta : ZMod m) * v.1 * (((zeta⁻¹ : (ZMod m)ˣ) : ZMod m) * x.1) +
          (zeta : ZMod m) * v.2 * (((zeta⁻¹ : (ZMod m)ˣ) : ZMod m) * x.2)
          = ((zeta : ZMod m) * ((zeta⁻¹ : (ZMod m)ˣ) : ZMod m)) * (v.1 * x.1 + v.2 * x.2) := by
            ring
      _ = v.1 * x.1 + v.2 * x.2 := by rw [hzz, one_mul]
  rw [hQ, hlin]

/-- **Proposition 10.30(i) (`prop:prog-K3-P3`, Multiplicative Character `μ_4`-Vanishing)**:
For every `m ≥ 1`, every `ψ : MulChar (ZMod m) ℂ`, and every `ζ ∈ (ZMod m)ˣ` with `ζ^4 = 1`,
`ψ(ζ) · 𝒢_j(ψ) = 𝒢_j(ψ)`; consequently, `𝒢_j(ψ) = 0` whenever `ψ(ζ) ≠ 1`. -/
theorem charAvgGj_mu4_vanishing {m : ℕ} [NeZero m] (psi : MulChar (ZMod m) ℂ)
    (em : AddChar (ZMod m) ℂ) (n : ZMod m) (v : ZMod m × ZMod m)
    (zeta : (ZMod m)ˣ) (hzeta4 : zeta ^ 4 = 1) :
    psi (zeta : ZMod m) * charAvgGj psi em n v = charAvgGj psi em n v ∧
      (psi (zeta : ZMod m) ≠ 1 → charAvgGj psi em n v = 0) := by
  have heq : psi (zeta : ZMod m) * charAvgGj psi em n v = charAvgGj psi em n v := by
    unfold charAvgGj
    rw [Finset.mul_sum]
    symm
    let mulZetaU : (ZMod m)ˣ ≃ (ZMod m)ˣ :=
      { toFun := fun u => zeta * u
        invFun := fun u => zeta⁻¹ * u
        left_inv := fun u => by dsimp; rw [← mul_assoc, inv_mul_cancel, one_mul]
        right_inv := fun u => by dsimp; rw [← mul_assoc, mul_inv_cancel, one_mul] }
    rw [← Equiv.sum_comp mulZetaU]
    refine Fintype.sum_congr _ _ fun u => ?_
    simp only [mulZetaU, Equiv.coe_fn_mk, Units.val_mul, map_mul]
    have hinv_k :
        curveSumKm em n ((zeta : ZMod m) * (u : ZMod m) * v.1,
            (zeta : ZMod m) * (u : ZMod m) * v.2) =
          curveSumKm em n ((u : ZMod m) * v.1, (u : ZMod m) * v.2) := by
      have hrw1 : (zeta : ZMod m) * (u : ZMod m) * v.1 =
          (zeta : ZMod m) * ((u : ZMod m) * v.1) := by ring
      have hrw2 : (zeta : ZMod m) * (u : ZMod m) * v.2 =
          (zeta : ZMod m) * ((u : ZMod m) * v.2) := by ring
      rw [hrw1, hrw2]
      exact curveSumKm_mu4_invariant em n ((u : ZMod m) * v.1, (u : ZMod m) * v.2) zeta hzeta4
    rw [hinv_k, mul_assoc]
  refine ⟨heq, fun hne => ?_⟩
  have hsub : (psi (zeta : ZMod m) - 1) * charAvgGj psi em n v = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

end Sun24Conjecture
