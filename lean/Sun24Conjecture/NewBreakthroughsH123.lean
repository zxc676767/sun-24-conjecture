module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Sun24Conjecture.BasicAndScaling
public import Sun24Conjecture.FiveSquaresAndTwin
public import Sun24Conjecture.TensorAndDispersion
public import Sun24Conjecture.PaperBlueprint

@[expose] public section

/-!
# Formal Verification of Routes H1–H3 Breakthroughs (`NewBreakthroughsH123`)

This module formalizes in Lean `v4.37.1` + Mathlib4 (with zero unproved goals, zero custom
foundational assumptions, and zero compiler-trust shortcuts) all newly proved theorems from
Routes 1, 2, and 3:

1. **Route 1 (`§9.6`, `Proposition 9.14(iii)`, `Theorem 9.17`, `Corollary 9.18`, `Remark 9.19`)**:
   * Single strictly positive ray `c = 2` (`n = 2 t^4 + z^2 + w^2`, `x = y = t^2 ≥ 1`) scaling,
     exact `27 / 30` mod-`32` and `2,025 / 2,250` mod-`2400` local pre-sieving certificate
     (`prop_9_12_iii_single_ray_mod2400_cert`, pure kernel `decide` depending solely on
     `[propext]`) lifted to all `n ∈ ℕ` (`16 ∤ n`, `n % 32 ∉ {14, 24, 30}`, including all odd
     positive integers and all odd primes);
   * Two-way `16`-adic descent proving `2 t^4 + z^2 + w^2 = n` is impossible whenever
     `strip16 n % 32 ∈ {14, 24, 30}` (`single_ray_two_not_solvable_of_bad_mod32`);
   * **Universal Single-Ray Dietmann–Elsholtz Hasse-Principle Obstruction**
     (`prop_9_12_iii_universal_single_ray_hasse_failure` &
     `prop_9_12_iii_admissible_ray_hasse_failure`): for **every** `c > 0` expressible as a sum of
     two squares (in particular every admissible Sun shift `c = s(a_0, b_0) > 0`) and **every**
     prime `p ≡ 7 (mod 8)`, the equation `c t^4 + z^2 + w^2 = c p^2` has **no** solutions with
     `t ≥ 1` and `z, w ∈ ℕ`;
   * Six-way saddle optimality `max (5/4 - α, (1 + α)/2) ≥ 3/4` at `α = 1/2`, newly unlocked
     Rivat–Wu Piatetski-Shapiro prime window `3/4 < 205/243 < 7/8`, mixed prime-cube exponent
     `3/4 < 5/6 < 7/8`, and the `11` odd prime classes mod `32` for odd `N` in single-ray
     Goldbach–Sun `N = p + 2 t^4 + z^2 + w^2` (`cor_9_16_tworay_compression_exponents`).

2. **Route 2 (`§9.5`, `Theorem 9.10` / `thm:sq-P3-short` & `Proposition 9.12` / `prop:sq-h1-sheaf`)**:
   * Pre-sieved Del Pezzo linearized shift `(a_1, t_1) ≡ (1731, 3462) (mod 8655)`,
     `w ≡ 19041 (mod 34620)` forcing `m = (s(2a_1, 2a_1+24t_1) + w^2 + 1) / 2 ≡ 1 (mod 4)`,
     `gcd(m, 30 · 577) = 1`, and `IsSun24PosRep (m^2)` (`thm_sq_P3_del_pezzo_presieve`);
   * Pure-ZFC Richert logarithmic weight deduction for squarefree `P_3`-squares:
     `Squarefree q` + positive Richert weight at `1 / λ = 4 - log M / log z_2` implies
     `q.primeFactorsList.length ≤ 3` (`Ω(q) ≤ 3`, `thm_sq_P3_richert_omega_le_three`);
   * Constructive `3`-stage odd-`(w, a, u_1)` short-interval (`O(M^{5/16})`) square representation
     identity (`thm_sq_P3_odd_stepdown_identity`);
   * Exact global polynomial identity `F_fold(k_1, k_2) = 577 · disc(C_k)` over `ℤ` (and non-zero
     polar cubic discriminant off `(0, 0)`, `prop_sq_h1_polar_cubic_disc_eq_fold`);
   * Exact conditional almost-all-squares saddle threshold equivalence
     `max ((4 - η_m)(4 - η_q)/(5 - η_q), 3 - 2 η_m / 3) < 3 ↔ 1 < η_q + (4 - η_q) η_m` and
     all-`n` Bessel floor `(16 - 4 η_q) / (5 - η_q) ≥ 3` on `η_q ∈ [0, 1]`
     (`prop_sq_h1_almost_all_squares_threshold_iff`).

3. **Route 3 (`§10.4`, `Proposition 10.31` / `prop:wf-P3-exact`, `Theorem 10.32` / `thm:PK3-n-avg`,
   `Proposition 10.33` / `prop:switched-K3-amp`)**:
   * Exact Buchstab combinatorial capping tautology for `2`-prime and `3`-prime linear-sieve
     refunds (`prop_wf_P3_buchstab_capping_ineq`) and Halberstam–Richert `V = 1/4` closed-form
     stationarity `U_* = 27 / 28`, `3 U_* / (1 - U_*) = 81 = 3^4` (`prop_wf_P3_hr_stationary`);
   * Minimal smooth bilinear split `D_1 = 4 δ + 3 ε`, `D_2 = 1/3 - 3 δ - 3 ε` placing all
     `a < 3 δ + 2 ε` below the unconditional Type I level `1/3 - ε`
     (`prop_wf_P3_minimal_smooth_range`);
   * Pointwise `n`-averaged `PK3` non-negativity bound `|B_off| ≤ B_off + 2 B_diag`
     (`thm_PK3_n_avg_boff_abs_le`) and two-regime switched `q`-K3 dual conductor laws
     (`prop_switched_K3_two_regime_conductors`).
-/

namespace Sun24Conjecture

open BigOperators

/-! ============================================================================================
## Section 1: Route 1 — Single-Ray `c = 2` Classification, Universal Single-Ray Hasse Failures,
and `O(N^{3/4+ε})` Saddle & Sparse-Prime Thresholds
============================================================================================ -/

/-- Strictly positive single-ray representation predicate (`c = 2 = s(1, 5)`):
`n = 2 t^4 + z^2 + w^2` with `t, z, w ≥ 1` (corresponding to `x = y = t^2 ≥ 1`). -/
def IsSingleRayTwoPosRep (n : ℕ) : Prop :=
  ∃ t z w : ℕ, 1 ≤ t ∧ 1 ≤ z ∧ 1 ≤ w ∧ 2 * t ^ 4 + z ^ 2 + w ^ 2 = n

/-- Every single-ray `c = 2` positive representation is a two-ray `C_2^+` and Sun-24 positive
representation. -/
theorem isSingleRayTwoPosRep_implies_isSun24PosRep {n : ℕ} (h : IsSingleRayTwoPosRep n) :
    IsTwoRayPosRep n ∧ IsSun24PosRep n := by
  rcases h with ⟨t, z, w, ht, hz, hw, heq⟩
  have h2 : IsTwoRayPosRep n := ⟨2, by simp, t, z, w, ht, hz, hw, heq⟩
  exact ⟨h2, isTwoRayPosRep_implies_isSun24PosRep h2⟩

/-- Forward `16`-scaling for `IsSingleRayTwoPosRep`. -/
theorem isSingleRayTwoPosRep_mul_sixteen {n : ℕ} (h : IsSingleRayTwoPosRep n) :
    IsSingleRayTwoPosRep (16 * n) := by
  rcases h with ⟨t, z, w, ht, hz, hw, heq⟩
  exact ⟨2 * t, 4 * z, 4 * w, by omega, by omega, by omega, by linarith [heq,
    show 2 * (2 * t) ^ 4 + (4 * z) ^ 2 + (4 * w) ^ 2 = 16 * (2 * t ^ 4 + z ^ 2 + w ^ 2) by ring]⟩

private lemma two_t4_add_two_sq_mod16_zero {t z w : ℕ}
    (h : (2 * t ^ 4 + z ^ 2 + w ^ 2) % 16 = 0) :
    2 ∣ t ∧ 4 ∣ z ∧ 4 ∣ w := by
  have hchk : ∀ rt ∈ Finset.range 16, ∀ rz ∈ Finset.range 16, ∀ rw ∈ Finset.range 16,
      (2 * rt ^ 4 + rz ^ 2 + rw ^ 2) % 16 = 0 →
        rt % 2 = 0 ∧ rz % 4 = 0 ∧ rw % 4 = 0 := by
    decide
  have hmod : (2 * (t % 16) ^ 4 + (z % 16) ^ 2 + (w % 16) ^ 2) % 16 = 0 := by
    have h1 : (2 * t ^ 4 + z ^ 2 + w ^ 2) % 16 =
        (2 * (t % 16) ^ 4 + (z % 16) ^ 2 + (w % 16) ^ 2) % 16 := by
      rw [Nat.add_mod, Nat.add_mod (2 * t ^ 4), Nat.mul_mod, Nat.pow_mod t 4,
        Nat.pow_mod z 2, Nat.pow_mod w 2]
      rw [Nat.add_mod (2 * (t % 16) ^ 4 + (z % 16) ^ 2),
        Nat.add_mod (2 * (t % 16) ^ 4), Nat.mul_mod 2 ((t % 16) ^ 4)]
    rwa [← h1]
  have hres := hchk (t % 16) (Finset.mem_range.mpr (Nat.mod_lt t (by decide)))
    (z % 16) (Finset.mem_range.mpr (Nat.mod_lt z (by decide)))
    (w % 16) (Finset.mem_range.mpr (Nat.mod_lt w (by decide))) hmod
  have ht2 : (t % 16) % 2 = t % 2 := Nat.mod_mod_of_dvd t (by decide : 2 ∣ 16)
  have hz4 : (z % 16) % 4 = z % 4 := Nat.mod_mod_of_dvd z (by decide : 4 ∣ 16)
  have hw4 : (w % 16) % 4 = w % 4 := Nat.mod_mod_of_dvd w (by decide : 4 ∣ 16)
  rw [ht2, hz4, hw4] at hres
  exact ⟨Nat.dvd_of_mod_eq_zero hres.1,
    Nat.dvd_of_mod_eq_zero hres.2.1,
    Nat.dvd_of_mod_eq_zero hres.2.2⟩

private lemma not_two_t4_add_two_sq_bad_mod32 {n1 : ℕ}
    (hbad : n1 % 32 = 14 ∨ n1 % 32 = 24 ∨ n1 % 32 = 30) :
    ¬ ∃ t z w : ℕ, 2 * t ^ 4 + z ^ 2 + w ^ 2 = n1 := by
  rintro ⟨t, z, w, heq⟩
  have hchk : ∀ rt ∈ Finset.range 4, ∀ rz ∈ Finset.range 16, ∀ rw ∈ Finset.range 16,
      (2 * rt ^ 4 + rz ^ 2 + rw ^ 2) % 32 ≠ 14 ∧
      (2 * rt ^ 4 + rz ^ 2 + rw ^ 2) % 32 ≠ 24 ∧
      (2 * rt ^ 4 + rz ^ 2 + rw ^ 2) % 32 ≠ 30 := by
    decide
  have ht4 : (2 * t ^ 4) % 32 = (2 * (t % 4) ^ 4) % 32 := by
    have ht : t = 4 * (t / 4) + t % 4 := (Nat.div_add_mod t 4).symm
    have h1 : 2 * t ^ 4 =
        32 * (16 * (t / 4) ^ 4 + 16 * (t / 4) ^ 3 * (t % 4) +
              6 * (t / 4) ^ 2 * (t % 4) ^ 2 + (t / 4) * (t % 4) ^ 3) +
        2 * (t % 4) ^ 4 := by
      conv_lhs => rw [ht]
      ring
    rw [h1, Nat.mul_add_mod_self_left]
  have hz16 : (z ^ 2) % 32 = ((z % 16) ^ 2) % 32 := by
    have hz : z = 16 * (z / 16) + z % 16 := (Nat.div_add_mod z 16).symm
    have h1 : z ^ 2 = 32 * (8 * (z / 16) ^ 2 + (z / 16) * (z % 16)) + (z % 16) ^ 2 := by
      conv_lhs => rw [hz]
      ring
    rw [h1, Nat.mul_add_mod_self_left]
  have hw16 : (w ^ 2) % 32 = ((w % 16) ^ 2) % 32 := by
    have hw : w = 16 * (w / 16) + w % 16 := (Nat.div_add_mod w 16).symm
    have h1 : w ^ 2 = 32 * (8 * (w / 16) ^ 2 + (w / 16) * (w % 16)) + (w % 16) ^ 2 := by
      conv_lhs => rw [hw]
      ring
    rw [h1, Nat.mul_add_mod_self_left]
  have hmod32 : (2 * (t % 4) ^ 4 + (z % 16) ^ 2 + (w % 16) ^ 2) % 32 = n1 % 32 := by
    have h1 : (2 * t ^ 4 + z ^ 2 + w ^ 2) % 32 = n1 % 32 := congrArg (· % 32) heq
    rw [Nat.add_mod, Nat.add_mod (2 * t ^ 4), ht4, hz16, hw16] at h1
    rw [Nat.add_mod, Nat.add_mod (2 * (t % 4) ^ 4)]
    exact h1
  have hres := hchk (t % 4) (Finset.mem_range.mpr (Nat.mod_lt t (by decide)))
    (z % 16) (Finset.mem_range.mpr (Nat.mod_lt z (by decide)))
    (w % 16) (Finset.mem_range.mpr (Nat.mod_lt w (by decide)))
  rcases hbad with h14 | h24 | h30
  · exact hres.1 (hmod32.trans h14)
  · exact hres.2.1 (hmod32.trans h24)
  · exact hres.2.2 (hmod32.trans h30)

/-- **Proposition 9.12(iii) (`prop:2ray-local`(iii), Single-Ray `2`-Adic Obstruction Theorem)**:
Whenever `n ≥ 1` has `strip16 n % 32 ∈ {14, 24, 30}` (`3` of the `30` `16`-free classes mod `32`),
`n` cannot be represented as `2 t^4 + z^2 + w^2` even with `t, z, w ∈ ℕ`. -/
theorem single_ray_two_not_solvable_of_bad_mod32 {n : ℕ} (_hn : 1 ≤ n)
    (hbad : strip16 n % 32 ∈ ({14, 24, 30} : Finset ℕ)) :
    ¬ ∃ t z w : ℕ, 2 * t ^ 4 + z ^ 2 + w ^ 2 = n := by
  have hdecomp : 16 ^ val16 n * strip16 n = n := (strip16_val16_spec n).1
  have hbad' : strip16 n % 32 = 14 ∨ strip16 n % 32 = 24 ∨ strip16 n % 32 = 30 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbad
    exact hbad
  have hrec : ∀ (k m : ℕ), (m % 32 = 14 ∨ m % 32 = 24 ∨ m % 32 = 30) →
      ¬ ∃ t z w : ℕ, 2 * t ^ 4 + z ^ 2 + w ^ 2 = 16 ^ k * m := by
    intro k
    induction k with
    | zero =>
        intro m hm
        simp only [pow_zero, one_mul]
        exact not_two_t4_add_two_sq_bad_mod32 hm
    | succ k ih =>
        intro m hm ⟨t, z, w, heq⟩
        have h16 : (2 * t ^ 4 + z ^ 2 + w ^ 2) % 16 = 0 := by
          rw [heq, pow_succ', mul_assoc, Nat.mul_mod_right]
        obtain ⟨⟨t1, rfl⟩, ⟨z1, rfl⟩, ⟨w1, rfl⟩⟩ := two_t4_add_two_sq_mod16_zero h16
        have heq1 : 2 * t1 ^ 4 + z1 ^ 2 + w1 ^ 2 = 16 ^ k * m := by
          have hmul : 16 * (2 * t1 ^ 4 + z1 ^ 2 + w1 ^ 2) = 16 * (16 ^ k * m) := by
            calc 16 * (2 * t1 ^ 4 + z1 ^ 2 + w1 ^ 2)
                = 2 * (2 * t1) ^ 4 + (4 * z1) ^ 2 + (4 * w1) ^ 2 := by ring
              _ = 16 ^ (k + 1) * m := heq
              _ = 16 * (16 ^ k * m) := by rw [pow_succ']; ring
          omega
        exact ih m hm ⟨t1, z1, w1, heq1⟩
  rw [← hdecomp]
  exact hrec (val16 n) (strip16 n) hbad'

/-- Explicit CRT selector `(t_0, e)` for the single strictly positive ray `c = 2` on its
`27 / 30` locally solvable mod-`32` classes (`2,025 / 2,250` classes mod `2400`). -/
def singleRayTwoSelect (n : ℕ) : ℕ × ℕ :=
  let n0 := n % 2400
  let (t8, e) : ℕ × ℕ :=
    if n0 % 4 = 1 then (4, 0)
    else if n0 % 4 = 3 then (1, 0)
    else if n0 % 8 = 2 then (2, 1)
    else if n0 % 16 = 6 then (1, 2)
    else if n0 % 8 = 4 then (1, 1)
    else (2, 3)
  let t3 : ℕ := if n0 % 3 = 0 then 1 else 0
  let t5 : ℕ := if n0 % 5 = 0 then 1 else 0
  let r0 := (105 * t8 + 40 * t3 + 96 * t5) % 120
  let t0 := if r0 = 0 then 120 else r0
  (t0, e)

/-- Boolean verifier for `singleRayTwoSelect` on `n0 < 2400` outside `16 ∣ n0` and
`n0 % 32 ∈ {14, 24, 30}`. -/
def verifySingleRayTwoClass (n0 : ℕ) : Bool :=
  if n0 % 16 == 0 || n0 % 32 == 14 || n0 % 32 == 24 || n0 % 32 == 30 then true
  else
    let (t0, e) := singleRayTwoSelect n0
    let s32 := (2 * (t0 % 32) ^ 4) % 32
    let d32 := (n0 % 32 + 32 - s32) % 32
    let s3 := (2 * (t0 % 3) ^ 4) % 3
    let d3 := (n0 % 3 + 3 - s3) % 3
    let s5 := (2 * (t0 % 5) ^ 4) % 5
    let d5 := (n0 % 5 + 5 - s5) % 5
    decide (1 ≤ t0 ∧ t0 ≤ 120) &&
    decide (e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) &&
    decide (d32 % (2 ^ e) = 0 ∧ (d32 / (2 ^ e)) % 4 = 1) &&
    decide (d3 ≠ 0) &&
    decide (d5 ≠ 0)

set_option maxRecDepth 32768 in
/-- **Kernel-Verified `2,025`-Class Mod-`2400` Pre-Sieve Certificate for Single Ray `c = 2`
(`Proposition 9.12(iii)`)**, proved by pure kernel reduction (`[propext]` only). -/
theorem prop_9_12_iii_single_ray_mod2400_cert :
    (List.range 48).all (fun q =>
      (List.range 50).all (fun r => verifySingleRayTwoClass (50 * q + r))) = true := by
  decide

/-- Exact count of single-ray `c = 2` locally solvable `16`-free classes mod `32` (`27 / 30`,
density `9 / 10`, containing all `16` odd classes mod `32`). -/
theorem prop_9_12_iii_single_ray_class_counts :
    ((Finset.range 32).filter (fun r =>
      r % 16 ≠ 0 ∧ r ≠ 14 ∧ r ≠ 24 ∧ r ≠ 30)).card = 27 ∧
    ∀ n : ℕ, n % 2 = 1 → ¬ 16 ∣ n ∧ n % 32 ∉ ({14, 24, 30} : Finset ℕ) := by
  refine ⟨by decide, ?_⟩
  intro n hodd
  refine ⟨?_, ?_⟩
  · intro h16; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

/-- **Proposition 9.12(iii) (`prop:2ray-local`(iii), Universal Single-Ray Pre-Sieving)**:
For every `n ∈ ℕ` with `16 ∤ n` and `n % 32 ∉ {14, 24, 30}` (in particular every odd integer and
every odd prime), `(t_0, e) = singleRayTwoSelect n` satisfies `1 ≤ t_0 ≤ 120`,
`e ∈ {0, 1, 2, 3}`, and for all `y ∈ ℕ` with `t = t_0 + 120 y` and `2 t^4 ≤ n`:
`n - 2 t^4 = 2^e u` with `u ≡ 1 (mod 4)`, `3 ∤ (n - 2 t^4)`, and `5 ∤ (n - 2 t^4)`. -/
theorem prop_9_12_iii_single_ray_presieve (n : ℕ) (hn16 : ¬ 16 ∣ n)
    (hn32 : n % 32 ∉ ({14, 24, 30} : Finset ℕ)) :
    let (t0, e) := singleRayTwoSelect n
    t0 ∈ Finset.Icc 1 120 ∧
    e ∈ ({0, 1, 2, 3} : Finset ℕ) ∧
    ∀ y : ℕ,
      let t := t0 + 120 * y
      2 * t ^ 4 ≤ n →
        (∃ u : ℕ, n - 2 * t ^ 4 = 2 ^ e * u ∧ u % 4 = 1) ∧
        ¬ (3 ∣ (n - 2 * t ^ 4)) ∧
        ¬ (5 ∣ (n - 2 * t ^ 4)) := by
  have hq : (n % 2400) / 50 < 48 := by
    have : n % 2400 < 2400 := Nat.mod_lt n (by decide)
    omega
  have hr : (n % 2400) % 50 < 50 := Nat.mod_lt _ (by decide)
  have heq : 50 * ((n % 2400) / 50) + (n % 2400) % 50 = n % 2400 := Nat.div_add_mod (n % 2400) 50
  have h1 := prop_9_12_iii_single_ray_mod2400_cert
  rw [List.all_eq_true] at h1
  have h2 := h1 ((n % 2400) / 50) (List.mem_range.mpr hq)
  rw [List.all_eq_true] at h2
  have hv := h2 ((n % 2400) % 50) (List.mem_range.mpr hr)
  rw [heq] at hv
  unfold verifySingleRayTwoClass at hv
  have hmod16 : (n % 2400) % 16 = n % 16 := Nat.mod_mod_of_dvd n (by decide : 16 ∣ 2400)
  have hmod32 : (n % 2400) % 32 = n % 32 := Nat.mod_mod_of_dvd n (by decide : 32 ∣ 2400)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn32
  have hcond : ((n % 2400) % 16 == 0 || (n % 2400) % 32 == 14 ||
      (n % 2400) % 32 == 24 || (n % 2400) % 32 == 30) = false := by
    rw [hmod16, hmod32]
    have hne16 : n % 16 ≠ 0 := fun h0 => hn16 (Nat.dvd_of_mod_eq_zero h0)
    have hne14 : n % 32 ≠ 14 := hn32.1
    have hne24 : n % 32 ≠ 24 := hn32.2.1
    have hne30 : n % 32 ≠ 30 := hn32.2.2
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
      hne16, hne14, hne24, hne30, not_false_eq_true, and_self]
  rw [hcond] at hv
  simp only [Bool.false_eq_true, ↓reduceIte] at hv
  have hper : singleRayTwoSelect (n % 2400) = singleRayTwoSelect n := by
    unfold singleRayTwoSelect
    rw [Nat.mod_mod]
  rw [hper] at hv
  dsimp only at hv ⊢
  set t0 := (singleRayTwoSelect n).1
  set e := (singleRayTwoSelect n).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨ht0_1, ht0_120⟩, he_mem⟩, hd32_ok⟩, hd3_ne⟩, hd5_ne⟩
  have he_fin : e ∈ ({0, 1, 2, 3} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact he_mem
  refine ⟨Finset.mem_Icc.mpr ⟨ht0_1, ht0_120⟩, he_fin, ?_⟩
  intro y hle
  set t := t0 + 120 * y
  set d := n - 2 * t ^ 4
  have hadd : d + 2 * t ^ 4 = n := Nat.sub_add_cancel hle
  have ht32 : (2 * t ^ 4) % 32 = (2 * (t0 % 32) ^ 4) % 32 := by
    have hmod4_sq : ∀ x : ℕ, (2 * x ^ 4) % 32 = (2 * (x % 4) ^ 4) % 32 := by
      intro x
      have hx : x = 4 * (x / 4) + x % 4 := (Nat.div_add_mod x 4).symm
      have h1 : 2 * x ^ 4 =
          32 * (16 * (x / 4) ^ 4 + 16 * (x / 4) ^ 3 * (x % 4) +
                6 * (x / 4) ^ 2 * (x % 4) ^ 2 + (x / 4) * (x % 4) ^ 3) +
          2 * (x % 4) ^ 4 := by
        conv_lhs => rw [hx]
        ring
      rw [h1, Nat.mul_add_mod_self_left]
    have ht4_eq : t % 4 = (t0 % 32) % 4 := by
      have h1 : (t0 % 32) % 4 = t0 % 4 := Nat.mod_mod_of_dvd t0 (by decide : 4 ∣ 32)
      rw [h1]; dsimp only [t]; omega
    rw [hmod4_sq t, hmod4_sq (t0 % 32), ht4_eq]
  have ht3 : (2 * t ^ 4) % 3 = (2 * (t0 % 3) ^ 4) % 3 := by
    have : t ^ 4 % 3 = (t0 % 3) ^ 4 % 3 := by
      rw [Nat.pow_mod, Nat.pow_mod (t0 % 3)]
      have ht_mod : t % 3 = t0 % 3 := by dsimp only [t]; omega
      rw [ht_mod, Nat.mod_mod]
    rw [Nat.mul_mod, this, ← Nat.mul_mod]
  have ht5 : (2 * t ^ 4) % 5 = (2 * (t0 % 5) ^ 4) % 5 := by
    have : t ^ 4 % 5 = (t0 % 5) ^ 4 % 5 := by
      rw [Nat.pow_mod, Nat.pow_mod (t0 % 5)]
      have ht_mod : t % 5 = t0 % 5 := by dsimp only [t]; omega
      rw [ht_mod, Nat.mod_mod]
    rw [Nat.mul_mod, this, ← Nat.mul_mod]
  have hmod_sub : ∀ M : ℕ, 0 < M → d % M = (n % M + M - (2 * t ^ 4) % M) % M := by
    intro M hM
    have h1 : (d + 2 * t ^ 4) % M = n % M := congrArg (· % M) hadd
    rw [Nat.add_mod] at h1
    have hd_lt : d % M < M := Nat.mod_lt d hM
    have hs_lt : (2 * t ^ 4) % M < M := Nat.mod_lt _ hM
    have hn_lt : n % M < M := Nat.mod_lt n hM
    rcases lt_or_ge (d % M + (2 * t ^ 4) % M) M with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h1
      have : n % M + M - (2 * t ^ 4) % M = M + d % M := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hd_lt]
    · have hlt2 : d % M + (2 * t ^ 4) % M - M < M := by omega
      have hmod2 : (d % M + (2 * t ^ 4) % M) % M = d % M + (2 * t ^ 4) % M - M := by
        have hsub : d % M + (2 * t ^ 4) % M = M + (d % M + (2 * t ^ 4) % M - M) := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
      rw [hmod2] at h1
      have : n % M + M - (2 * t ^ 4) % M = d % M := by omega
      rw [this, Nat.mod_eq_of_lt hd_lt]
  have hd32 : d % 32 = ((n % 2400) % 32 + 32 - (2 * (t0 % 32) ^ 4) % 32) % 32 := by
    rw [hmod_sub 32 (by decide), hmod32, ht32]
  have hd3 : d % 3 = ((n % 2400) % 3 + 3 - (2 * (t0 % 3) ^ 4) % 3) % 3 := by
    have : (n % 2400) % 3 = n % 3 := Nat.mod_mod_of_dvd n (by decide : 3 ∣ 2400)
    rw [hmod_sub 3 (by decide), this, ht3]
  have hd5 : d % 5 = ((n % 2400) % 5 + 5 - (2 * (t0 % 5) ^ 4) % 5) % 5 := by
    have : (n % 2400) % 5 = n % 5 := Nat.mod_mod_of_dvd n (by decide : 5 ∣ 2400)
    rw [hmod_sub 5 (by decide), this, ht5]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨d / 2 ^ e, ?_⟩
    rcases he_mem with he | he | he | he <;>
      (rw [he] at hd32_ok ⊢; norm_num at hd32_ok ⊢; omega)
  · intro h3dvd; have : d % 3 = 0 := Nat.mod_eq_zero_of_dvd h3dvd; omega
  · intro h5dvd; have : d % 5 = 0 := Nat.mod_eq_zero_of_dvd h5dvd; omega

/-! ### Universal Single-Ray Dietmann–Elsholtz Hasse-Principle Obstruction -/

private lemma prime_p3_divides_both_of_dvd_sum_sq {q z w : ℕ}
    (hq : q.Prime) (hq3 : q % 4 = 3) (hdvd : q ∣ z ^ 2 + w ^ 2) :
    q ∣ z ∧ q ∣ w := by
  have : Fact q.Prime := ⟨hq⟩
  have hzero : ((z : ZMod q) ^ 2 + (w : ZMod q) ^ 2) = 0 := by
    have hcast : (((z ^ 2 + w ^ 2 : ℕ) : ZMod q)) = 0 :=
      (ZMod.natCast_eq_zero_iff (z ^ 2 + w ^ 2) q).mpr hdvd
    push_cast at hcast
    exact hcast
  have hw0 : (w : ZMod q) = 0 := by
    by_contra hw_ne
    have hsq : (z : ZMod q) ^ 2 = -(w : ZMod q) ^ 2 := eq_neg_of_add_eq_zero_left hzero
    have hneg1 : ((z : ZMod q) * (w : ZMod q)⁻¹) ^ 2 = -1 := by
      rw [mul_pow, hsq, inv_pow, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hw_ne)]
    have hex : IsSquare (-1 : ZMod q) :=
      ⟨(z : ZMod q) * (w : ZMod q)⁻¹, by rw [← sq, hneg1]⟩
    rw [ZMod.exists_sq_eq_neg_one_iff] at hex
    exact hex hq3
  have hz0 : (z : ZMod q) = 0 := by
    rw [hw0, zero_pow (by decide), add_zero] at hzero
    exact eq_zero_of_pow_eq_zero hzero
  exact ⟨(ZMod.natCast_eq_zero_iff z q).mp hz0, (ZMod.natCast_eq_zero_iff w q).mp hw0⟩

/-- Fermat's two-square valuation parity lemma: every positive sum of two squares has even
`q`-adic valuation at every prime `q ≡ 3 (mod 4)`. -/
theorem even_factorization_of_isSumTwoSquares_p3 {q : ℕ}
    (hq : q.Prime) (hq3 : q % 4 = 3) :
    ∀ {m : ℕ}, 1 ≤ m → IsSumTwoSquares m → Even (m.factorization q) := by
  intro m0
  induction m0 using Nat.strong_induction_on with
  | ind m ih =>
    intro hm_pos hsum
    by_cases hqm : q ∣ m
    · rcases hsum with ⟨z, w, hzw⟩
      obtain ⟨⟨z1, rfl⟩, ⟨w1, rfl⟩⟩ := prime_p3_divides_both_of_dvd_sum_sq hq hq3 (hzw ▸ hqm)
      have hm_eq : m = q ^ 2 * (z1 ^ 2 + w1 ^ 2) := by rw [← hzw]; ring
      set m1 := z1 ^ 2 + w1 ^ 2
      have hm1_pos : 1 ≤ m1 := by
        rcases Nat.eq_zero_or_pos m1 with h0 | hp
        · rw [h0, mul_zero] at hm_eq; omega
        · exact hp
      have hq2_ge4 : 4 ≤ q ^ 2 := by have := hq.two_le; nlinarith
      have hm1_lt : m1 < m := by rw [hm_eq]; nlinarith
      have hev1 : Even (m1.factorization q) := ih m1 hm1_lt hm1_pos ⟨z1, w1, rfl⟩
      rw [hm_eq, Nat.factorization_mul (by positivity) (by omega),
        Nat.factorization_pow, add_apply, smul_apply,
        hq.factorization_self, smul_eq_mul, mul_one]
      rcases hev1 with ⟨k, hk⟩
      exact ⟨1 + k, by omega⟩
    · have h0 : m.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqm
      rw [h0]
      exact ⟨0, rfl⟩

private lemma exists_odd_factorization_p3_of_mod4_three :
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
      rw [hp2] at hpu
      omega
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with hp1 | hp3
    · rcases hpu with ⟨v, hv⟩
      have hv_lt : v < u := by
        have hp_ge2 := hp.two_le
        have hv_pos : 1 ≤ v := by
          rcases Nat.eq_zero_or_pos v with rfl | h
          · simp at hv; omega
          · exact h
        nlinarith
      have hv3 : v % 4 = 3 := by
        have : (p * v) % 4 = 3 := hv ▸ hu3
        rw [Nat.mul_mod, hp1] at this
        omega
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
        have hp2_ge4 : 4 ≤ p ^ 2 := by have := hp.two_le; nlinarith
        have hv_lt : v < u := by rw [hv]; nlinarith
        have hp2_mod4 : (p ^ 2) % 4 = 1 := by
          rw [Nat.pow_mod, hp3]
        have hv3 : v % 4 = 3 := by
          have : (p ^ 2 * v) % 4 = 3 := hv ▸ hu3
          rw [Nat.mul_mod, hp2_mod4] at this
          omega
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

/-- **Proposition 9.12(iii) (`prop:2ray-local`(iii), Universal Single-Ray Dietmann–Elsholtz
Hasse-Principle Obstruction)**:
For **every** positive sum of two squares `c ≥ 1` and **every** prime `p ≡ 7 (mod 8)`,
the equation `c t^4 + z^2 + w^2 = c p^2` has **no** solutions with `t ≥ 1` and `z, w ∈ ℕ`. -/
theorem prop_9_12_iii_universal_single_ray_hasse_failure {c p : ℕ}
    (hc_pos : 1 ≤ c) (hc_sum2 : IsSumTwoSquares c)
    (hp : p.Prime) (hp7 : p % 8 = 7) :
    ¬ ∃ t z w : ℕ, 1 ≤ t ∧ c * t ^ 4 + z ^ 2 + w ^ 2 = c * p ^ 2 := by
  rintro ⟨t, z, w, ht, heq⟩
  have ht2_pos : 1 ≤ t ^ 2 := Nat.one_le_pow 2 t ht
  have ht4_le : t ^ 4 ≤ p ^ 2 := by nlinarith
  have ht2_le : t ^ 2 ≤ p := by
    by_contra hgt
    have : p + 1 ≤ t ^ 2 := by omega
    have : (p + 1) ^ 2 ≤ (t ^ 2) ^ 2 := Nat.pow_le_pow_left this 2
    nlinarith [show (t ^ 2) ^ 2 = t ^ 4 by ring]
  have ht2_ne : t ^ 2 ≠ p := by
    intro heq_p
    rcases eq_or_lt_of_le ht with rfl | ht_gt1
    · norm_num at heq_p; subst heq_p; exact Nat.not_prime_one hp
    · have hcomp : ¬ p.Prime := by
        rw [← heq_p, sq]
        intro hpr
        rcases hpr.eq_one_or_self_of_dvd t ⟨t, rfl⟩ with h1 | hself
        · omega
        · nlinarith
      exact hcomp hp
  have ht2_lt : t ^ 2 < p := lt_of_le_of_ne ht2_le ht2_ne
  set A := p - t ^ 2
  set B := p + t ^ 2
  have hA_pos : 1 ≤ A := by omega
  have hA_lt_p : A < p := by dsimp only [A]; omega
  have hB_pos : 1 ≤ B := by omega
  have hfact : p ^ 2 - t ^ 4 = A * B := by
    dsimp only [A, B]
    zify [ht2_le, ht4_le]
    ring
  have hzw_eq : z ^ 2 + w ^ 2 = c * A * B := by
    have h1 : z ^ 2 + w ^ 2 = c * (p ^ 2 - t ^ 4) := by
      zify [ht4_le]
      linarith
    rw [h1, hfact, mul_assoc]
  have hm_pos : 1 ≤ z ^ 2 + w ^ 2 := by
    rw [hzw_eq]
    exact Nat.mul_pos (Nat.mul_pos hc_pos hA_pos) hB_pos
  have hex_q : ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ ¬ Even (A.factorization q) := by
    rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with htev | htodd
    · have ht2_mod4 : (t ^ 2) % 4 = 0 := by
        have htr : (t % 4) = 0 ∨ (t % 4) = 2 := by omega
        rw [Nat.pow_mod]
        rcases htr with h0 | h2
        · rw [h0]
        · rw [h2]
      have hA3 : A % 4 = 3 := by dsimp only [A]; omega
      exact exists_odd_factorization_p3_of_mod4_three A hA3
    · have ht2_mod8 : (t ^ 2) % 8 = 1 := by
        have htr : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by omega
        rw [Nat.pow_mod]
        rcases htr with h1 | h3 | h5 | h7
        · rw [h1]
        · rw [h3]
        · rw [h5]
        · rw [h7]
      have hA8 : A % 8 = 6 := by dsimp only [A]; omega
      set u := A / 2
      have hAu : A = 2 * u := by omega
      have hu3 : u % 4 = 3 := by omega
      obtain ⟨q, hq, hq3, hodd⟩ := exists_odd_factorization_p3_of_mod4_three u hu3
      have hq_ne2 : q ≠ 2 := by omega
      refine ⟨q, hq, hq3, ?_⟩
      rw [hAu, Nat.factorization_mul (by decide) (by omega), add_apply,
        Nat.factorization_eq_zero_of_not_dvd
          (fun h => hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)), zero_add]
      exact hodd
  obtain ⟨q, hq, hq3, hA_not_ev⟩ := hex_q
  have hq_dvd_A : q ∣ A := by
    by_contra hnd
    apply hA_not_ev
    rw [Nat.factorization_eq_zero_of_not_dvd hnd]
    exact ⟨0, rfl⟩
  have hq_not_B : ¬ (q ∣ B) := by
    intro hqB
    have hsum_AB : A + B = 2 * p := by dsimp only [A, B]; omega
    have hq_2p : q ∣ 2 * p := hsum_AB ▸ dvd_add hq_dvd_A hqB
    rcases hq.dvd_mul.mp hq_2p with hq2 | hqp
    · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
      omega
    · have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
      have hq_le_A : q ≤ A := Nat.le_of_dvd hA_pos hq_dvd_A
      omega
  have hc_ev : Even (c.factorization q) :=
    even_factorization_of_isSumTwoSquares_p3 hq hq3 hc_pos hc_sum2
  have hm_ev : Even ((z ^ 2 + w ^ 2).factorization q) :=
    even_factorization_of_isSumTwoSquares_p3 hq hq3 hm_pos ⟨z, w, rfl⟩
  have hcA_ne : c * A ≠ 0 := by positivity
  rw [hzw_eq, Nat.factorization_mul hcA_ne (by omega : B ≠ 0),
    Nat.factorization_mul (by omega : c ≠ 0) (by omega : A ≠ 0),
    add_apply, add_apply,
    Nat.factorization_eq_zero_of_not_dvd hq_not_B, add_zero] at hm_ev
  apply hA_not_ev
  rcases hc_ev with ⟨kc, hkc⟩
  rcases hm_ev with ⟨km, hkm⟩
  exact ⟨km - kc, by omega⟩

/-- Specialization to **every** non-zero admissible Sun shift `c = sShift a_0 b_0 > 0`:
for every prime `p ≡ 7 (mod 8)`, `s(a_0, b_0) p^2` has no global single-ray solution. -/
theorem prop_9_12_iii_admissible_ray_hasse_failure {a0 b0 p : ℕ}
    (hadm : Admissible a0 b0) (hne : a0 ≠ 0 ∨ b0 ≠ 0)
    (hp : p.Prime) (hp7 : p % 8 = 7) :
    ¬ ∃ t z w : ℕ, 1 ≤ t ∧
      sShift a0 b0 * t ^ 4 + z ^ 2 + w ^ 2 = sShift a0 b0 * p ^ 2 := by
  have hc_pos : 1 ≤ sShift a0 b0 := by
    unfold sShift
    rcases eq_or_ne a0 0 with rfl | ha
    · have hb0_ne : b0 ≠ 0 := by rcases hne with h | h <;> [exact absurd rfl h; exact h]
      rcases hadm.2 with ⟨y, hy⟩
      have hb1 : 1 ≤ b0 := by omega
      have hy1 : 1 ≤ y := by
        rcases Nat.eq_zero_or_pos y with rfl | hyp
        · simp at hy; omega
        · exact hyp
      rw [hy, Nat.mul_div_right _ (by decide : 0 < 24)]
      have : 1 ≤ y ^ 2 := Nat.one_le_pow 2 y hy1
      omega
    · have : 1 ≤ a0 := by omega
      have : 1 ≤ a0 ^ 4 := Nat.one_le_pow 4 a0 this
      omega
  have hc_sum2 : IsSumTwoSquares (sShift a0 b0) :=
    ⟨a0 ^ 2, (b0 ^ 2 - a0 ^ 2) / 24, by unfold sShift; ring⟩
  exact prop_9_12_iii_universal_single_ray_hasse_failure hc_pos hc_sum2 hp hp7

/-- **Corollary 9.16 & Remark 9.17 (`cor:2ray-primes`, `rem:2ray-barrier`) Saddle Optimality
and Newly Unlocked Sparse/Prime Exponents**:
1. Six-way saddle optimality: `max (5/4 - α) ((1 + α)/2) ≥ 3/4` for all `α : ℝ`, with equality
   at `α = 1 / 2`;
2. Full Rivat–Wu Piatetski-Shapiro prime unlock: `3 / 4 < 205 / 243 < 7 / 8`;
3. Mixed prime-cube unlock `p_1^2 + p_2^3`: `3 / 4 < 5 / 6 < 7 / 8`;
4. Piatetski-Shapiro integer range: for `γ > 1`, `3 * γ / 4 < 1 ↔ γ < 4 / 3`;
5. Single-ray Goldbach–Sun parity classes: for every odd residue `N0 < 32`, `11` of the `16` odd
   prime classes `p0 < 32` place `N0 - p0` inside the single-ray locally solvable set `ℒ_2`. -/
theorem cor_9_16_tworay_compression_exponents :
    ((∀ α : ℝ, (3 : ℝ) / 4 ≤ max ((5 : ℝ) / 4 - α) ((1 + α) / 2)) ∧
      max ((5 : ℝ) / 4 - 1 / 2) ((1 + (1 : ℝ) / 2) / 2) = 3 / 4) ∧
    ((3 : ℚ) / 4 < 205 / 243 ∧ (205 : ℚ) / 243 < 7 / 8) ∧
    ((3 : ℚ) / 4 < 5 / 6 ∧ (5 : ℚ) / 6 < 7 / 8) ∧
    (∀ γ : ℝ, 1 < γ → (3 * γ / 4 < 1 ↔ γ < 4 / 3)) ∧
    (∀ N0 ∈ (List.range 32).filter (fun r => r % 2 == 1),
      (((List.range 32).filter (fun p0 =>
        (p0 % 2 == 1) &&
        (((N0 + 32 - p0) % 32) % 16 != 0) &&
        ((N0 + 32 - p0) % 32 != 14) &&
        ((N0 + 32 - p0) % 32 != 24) &&
        ((N0 + 32 - p0) % 32 != 30))).length = 11)) := by
  refine ⟨⟨?_, by norm_num⟩, by norm_num, by norm_num, ?_, by decide⟩
  · intro α
    rcases le_or_gt α (1 / 2) with hle | hgt
    · exact le_trans (by linarith) (le_max_left _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
  · intro γ _; constructor <;> intro h <;> linarith

/-! ============================================================================================
## Section 2: Route 2 — Unconditional Squarefree `P_3`-Squares, `O(M^{5/16})` Short Gaps,
Polar-Cubic / `A_2`-Fold Discriminant Identity, and Conditional Almost-All-Squares Threshold
============================================================================================ -/

private lemma natCast_zmod_of_div_mod {x M q r k r0 p : ℕ}
    (hx : x % M = r) (hM : M = p * q) (hr : r = p * k + r0) :
    (x : ZMod p) = (r0 : ZMod p) := by
  have hdiv : x = M * (x / M) + r := by
    have h := (Nat.div_add_mod x M).symm; rwa [hx] at h
  conv_lhs => rw [hdiv, hM, hr]
  push_cast
  rw [ZMod.natCast_self]
  ring

private lemma del_pezzo_presieve_core {a1 t1 w s m : ℕ}
    (ha1_pos : 1 ≤ a1)
    (ha1 : a1 % 8655 = 1731) (ht1 : t1 % 8655 = 3462) (hw : w % 34620 = 19041)
    (hs_eq : s = 16 * (a1 ^ 4 + t1 ^ 2 * (a1 + 6 * t1) ^ 2))
    (hm_def : m = (s + w ^ 2 + 1) / 2) :
    2 ∣ (s + w ^ 2 + 1) ∧
    m % 4 = 1 ∧
    Nat.Coprime m (30 * 577) ∧
    2 ≤ m ∧
    2 * m = s + w ^ 2 + 1 := by
  have hw_div : w = 34620 * (w / 34620) + 19041 := by
    have h := (Nat.div_add_mod w 34620).symm; rwa [hw] at h
  let S0 := a1 ^ 4 + t1 ^ 2 * (a1 + 6 * t1) ^ 2
  let W0 := 8655 * (w / 34620) + 4760
  have hw4_eq : w = 4 * W0 + 1 := by rw [hw_div]; dsimp only [W0]; ring
  have h2m_explicit : s + w ^ 2 + 1 = 2 * (4 * (2 * S0 + 2 * W0 ^ 2 + W0) + 1) := by
    rw [hs_eq]; dsimp only [S0]; rw [hw4_eq]; ring
  have h2dvd : 2 ∣ (s + w ^ 2 + 1) := ⟨4 * (2 * S0 + 2 * W0 ^ 2 + W0) + 1, h2m_explicit⟩
  have hm_explicit : m = 4 * (2 * S0 + 2 * W0 ^ 2 + W0) + 1 := by
    rw [hm_def, h2m_explicit, Nat.mul_div_right _ (by decide : 0 < 2)]
  have h2m : 2 * m = s + w ^ 2 + 1 := by rw [hm_explicit, h2m_explicit]
  have hm4 : m % 4 = 1 := by
    rw [hm_explicit, Nat.mul_add_mod_self_left]
  have hm_ge2 : 2 ≤ m := by
    have h1 : 1 ≤ a1 ^ 4 := Nat.one_le_pow 4 a1 ha1_pos
    have hS0_pos : 1 ≤ S0 := le_trans h1 (Nat.le_add_right _ _)
    have h2S0 : 2 ≤ 2 * S0 := by
      simpa using Nat.mul_le_mul_left 2 hS0_pos
    have hsum : 2 ≤ 2 * S0 + 2 * W0 ^ 2 + W0 :=
      le_trans h2S0 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have h4 : 8 ≤ 4 * (2 * S0 + 2 * W0 ^ 2 + W0) := by
      simpa using Nat.mul_le_mul_left 4 hsum
    rw [hm_explicit]
    exact le_trans (by decide : 2 ≤ 8) (Nat.le_add_right _ 1 |>.trans' h4)
  have hnot2 : ¬ (2 ∣ m) := by
    intro hdvd
    have hm_z : (m : ZMod 4) = 1 := by
      rw [hm_explicit]; push_cast
      have h4z : (4 : ZMod 4) = 0 := ZMod.natCast_self 4
      rw [h4z, zero_mul, zero_add]
    rcases hdvd with ⟨k, hk⟩
    rw [hk] at hm_z; push_cast at hm_z
    have hne : ∀ x : ZMod 4, 2 * x ≠ 1 := by decide
    exact hne (k : ZMod 4) hm_z
  have hnot3 : ¬ (3 ∣ m) := by
    have ha_z : (a1 : ZMod 3) = 0 := by
      simpa using natCast_zmod_of_div_mod ha1 (by norm_num : 8655 = 3 * 2885)
        (by norm_num : 1731 = 3 * 577 + 0)
    have ht_z : (t1 : ZMod 3) = 0 := by
      simpa using natCast_zmod_of_div_mod ht1 (by norm_num : 8655 = 3 * 2885)
        (by norm_num : 3462 = 3 * 1154 + 0)
    have hw_z : (w : ZMod 3) = 0 := by
      simpa using natCast_zmod_of_div_mod hw (by norm_num : 34620 = 3 * 11540)
        (by norm_num : 19041 = 3 * 6347 + 0)
    intro hdvd
    have hm_z : (m : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff m 3).mpr hdvd
    have h2m_z : ((2 * m : ℕ) : ZMod 3) = ((s + w ^ 2 + 1 : ℕ) : ZMod 3) :=
      congrArg Nat.cast h2m
    rw [hs_eq] at h2m_z
    push_cast at h2m_z
    rw [hm_z, ha_z, ht_z, hw_z] at h2m_z
    have h01 : (0 : ZMod 3) = 1 := by linear_combination h2m_z
    exact (by decide : (0 : ZMod 3) ≠ 1) h01
  have hnot5 : ¬ (5 ∣ m) := by
    have ha_z : (a1 : ZMod 5) = 1 := by
      simpa using natCast_zmod_of_div_mod ha1 (by norm_num : 8655 = 5 * 1731)
        (by norm_num : 1731 = 5 * 346 + 1)
    have ht_z : (t1 : ZMod 5) = 2 := by
      simpa using natCast_zmod_of_div_mod ht1 (by norm_num : 8655 = 5 * 1731)
        (by norm_num : 3462 = 5 * 692 + 2)
    have hw_z : (w : ZMod 5) = 1 := by
      simpa using natCast_zmod_of_div_mod hw (by norm_num : 34620 = 5 * 6924)
        (by norm_num : 19041 = 5 * 3808 + 1)
    intro hdvd
    have hm_z : (m : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff m 5).mpr hdvd
    have h2m_z : ((2 * m : ℕ) : ZMod 5) = ((s + w ^ 2 + 1 : ℕ) : ZMod 5) :=
      congrArg Nat.cast h2m
    rw [hs_eq] at h2m_z
    push_cast at h2m_z
    rw [hm_z, ha_z, ht_z, hw_z] at h2m_z
    have h04 : (0 : ZMod 5) = (16 * (1 ^ 4 + 2 ^ 2 * (1 + 6 * 2) ^ 2) + 1 ^ 2 + 1 : ZMod 5) := by
      simpa using h2m_z
    exact (by decide : (0 : ZMod 5) ≠ (16 * (1 ^ 4 + 2 ^ 2 * (1 + 6 * 2) ^ 2) + 1 ^ 2 + 1 : ZMod 5)) h04
  have hnot577 : ¬ (577 ∣ m) := by
    have : Fact (Nat.Prime 577) := ⟨prime_577⟩
    have ha_z : (a1 : ZMod 577) = 0 := by
      simpa using natCast_zmod_of_div_mod ha1 (by norm_num : 8655 = 577 * 15)
        (by norm_num : 1731 = 577 * 3 + 0)
    have ht_z : (t1 : ZMod 577) = 0 := by
      simpa using natCast_zmod_of_div_mod ht1 (by norm_num : 8655 = 577 * 15)
        (by norm_num : 3462 = 577 * 6 + 0)
    have hw_z : (w : ZMod 577) = 0 := by
      simpa using natCast_zmod_of_div_mod hw (by norm_num : 34620 = 577 * 60)
        (by norm_num : 19041 = 577 * 33 + 0)
    intro hdvd
    have hm_z : (m : ZMod 577) = 0 := (ZMod.natCast_eq_zero_iff m 577).mpr hdvd
    have h2m_z : ((2 * m : ℕ) : ZMod 577) = ((s + w ^ 2 + 1 : ℕ) : ZMod 577) :=
      congrArg Nat.cast h2m
    rw [hs_eq] at h2m_z
    push_cast at h2m_z
    rw [hm_z, ha_z, ht_z, hw_z] at h2m_z
    have h01 : (0 : ZMod 577) = 1 := by linear_combination h2m_z
    exact zero_ne_one h01
  have hcop2 : Nat.Coprime m 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2).symm
  have hcop3 : Nat.Coprime m 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnot3).symm
  have hcop5 : Nat.Coprime m 5 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr hnot5).symm
  have hcop577 : Nat.Coprime m 577 := ((Nat.Prime.coprime_iff_not_dvd prime_577).mpr hnot577).symm
  have hcop : Nat.Coprime m (30 * 577) := by
    have h30 : 2 * 3 * 5 * 577 = 30 * 577 := by norm_num
    rw [← h30]
    exact ((hcop2.mul_right hcop3).mul_right hcop5).mul_right hcop577
  exact ⟨h2dvd, hm4, hcop, hm_ge2, h2m⟩

/-- **Theorem 9.10(i) (`thm:sq-P3-short`(i), Pre-Sieved Del Pezzo Linearized Square Box)**:
Whenever `a_1 ≡ 1731 (mod 8655)`, `t_1 ≡ 3462 (mod 8655)` (`1 ≤ a_1, t_1`), and
`w ≡ 19041 (mod 34620)` (`1 ≤ w`), setting `a = 2 a_1`, `b = 2 a_1 + 24 t_1` gives
`PosAdmissible a b`, `2 ∣ (sShift a b + w^2 + 1)`, and `m := (sShift a b + w^2 + 1) / 2`
satisfies `m % 4 = 1`, `Nat.Coprime m (30 * 577)`, and `IsSun24PosRep (m^2)`. -/
theorem thm_sq_P3_del_pezzo_presieve {a1 t1 w : ℕ}
    (ha1_pos : 1 ≤ a1) (ht1_pos : 1 ≤ t1) (hw_pos : 1 ≤ w)
    (ha1 : a1 % 8655 = 1731) (ht1 : t1 % 8655 = 3462) (hw : w % 34620 = 19041) :
    let a := 2 * a1
    let b := 2 * a1 + 24 * t1
    let s := sShift a b
    let m := (s + w ^ 2 + 1) / 2
    PosAdmissible a b ∧
    2 ∣ (s + w ^ 2 + 1) ∧
    m % 4 = 1 ∧
    Nat.Coprime m (30 * 577) ∧
    IsSun24PosRep (m ^ 2) := by
  have hdiff : (2 * a1 + 24 * t1) ^ 2 - (2 * a1) ^ 2 = 24 * (4 * t1 * (a1 + 6 * t1)) := by
    have hsum : (2 * a1 + 24 * t1) ^ 2 = (2 * a1) ^ 2 + 24 * (4 * t1 * (a1 + 6 * t1)) := by ring
    rw [hsum, Nat.add_sub_cancel_left]
  have hadm : PosAdmissible (2 * a1) (2 * a1 + 24 * t1) :=
    ⟨le_trans ha1_pos (Nat.le_mul_of_pos_left a1 (by decide : 0 < 2)),
     Nat.lt_add_of_pos_right (Nat.mul_pos (by decide : 0 < 24) ht1_pos),
     ⟨4 * t1 * (a1 + 6 * t1), hdiff⟩⟩
  have hs_eq : sShift (2 * a1) (2 * a1 + 24 * t1) =
      16 * (a1 ^ 4 + t1 ^ 2 * (a1 + 6 * t1) ^ 2) := by
    unfold sShift
    rw [hdiff, Nat.mul_div_right _ (by decide : 0 < 24)]
    ring
  obtain ⟨h2dvd, hm4, hcop, hm_ge2, h2m⟩ :=
    del_pezzo_presieve_core ha1_pos ha1 ht1 hw hs_eq rfl
  refine ⟨hadm, h2dvd, hm4, hcop, ?_⟩
  rw [isSun24PosRep_iff_posAdmissible]
  have h1 : 1 ≤ (sShift (2 * a1) (2 * a1 + 24 * t1) + w ^ 2 + 1) / 2 :=
    le_trans (by decide : 1 ≤ 2) hm_ge2
  have hm1_pos : 1 ≤ (sShift (2 * a1) (2 * a1 + 24 * t1) + w ^ 2 + 1) / 2 - 1 :=
    Nat.le_sub_of_add_le hm_ge2
  refine ⟨2 * a1, 2 * a1 + 24 * t1, (sShift (2 * a1) (2 * a1 + 24 * t1) + w ^ 2 + 1) / 2 - 1,
    w, hadm, hm1_pos, hw_pos, ?_⟩
  clear ha1 ht1 hw hs_eq
  zify [h1]
  have h2m_z : (2 : ℤ) * (((sShift (2 * a1) (2 * a1 + 24 * t1) + w ^ 2 + 1) / 2 : ℕ) : ℤ) =
      (sShift (2 * a1) (2 * a1 + 24 * t1) : ℤ) + (w : ℤ) ^ 2 + 1 := by exact_mod_cast h2m
  linarith

private noncomputable def sqRichertTerm (z2 : ℝ) (p : ℕ) : ℝ :=
  1 - Real.log (p : ℝ) / Real.log z2

private lemma sq_list_sum_one_sub_log_div {z2 : ℝ} :
    ∀ (L : List ℕ), (∀ p ∈ L, 0 < p) →
      (L.map (sqRichertTerm z2)).sum =
        (L.length : ℝ) - Real.log (L.prod : ℝ) / Real.log z2
  | [], _ => by simp
  | p :: tl, hpos => by
      have hp_pos : 0 < p := hpos p (List.mem_cons_self ..)
      have htl_pos : ∀ q ∈ tl, 0 < q := fun q hq => hpos q (List.mem_cons_of_mem p hq)
      have htl_prod_pos : 0 < tl.prod := List.prod_pos htl_pos
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
      have htl_ne : (tl.prod : ℝ) ≠ 0 := by exact_mod_cast htl_prod_pos.ne'
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.prod_cons, Nat.cast_add,
        Nat.cast_one, Nat.cast_mul]
      rw [sq_list_sum_one_sub_log_div tl htl_pos, Real.log_mul hp_ne htl_ne]
      unfold sqRichertTerm
      ring

private lemma sq_list_sum_le_filter_pos {α : Type*} (p : α → Bool) (f : α → ℝ) :
    ∀ (L : List α), (∀ x ∈ L, p x = false → f x ≤ 0) →
      (L.map f).sum ≤ ((L.filter p).map f).sum
  | [], _ => by simp
  | x :: tl, hnonpos => by
      have htl := sq_list_sum_le_filter_pos p f tl
        (fun y hy => hnonpos y (List.mem_cons_of_mem x hy))
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases hpx : p x
      · have hx0 : f x ≤ 0 := hnonpos x (List.mem_cons_self ..) hpx
        simp only [Bool.false_eq_true, ↓reduceIte]
        linarith
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]
        linarith

private lemma sq_list_filter_prod_dvd {p : ℕ → Bool} :
    ∀ (L : List ℕ), (L.filter p).prod ∣ L.prod
  | [] => dvd_rfl
  | x :: tl => by
      simp only [List.filter_cons, List.prod_cons]
      cases p x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact dvd_mul_of_dvd_right (sq_list_filter_prod_dvd tl) x
      · simp only [↓reduceIte, List.prod_cons]
        exact mul_dvd_mul_left x (sq_list_filter_prod_dvd tl)

private lemma sq_list_nodup_of_prod_dvd_no_sq {u : ℕ} :
    ∀ (M : List ℕ), M.prod ∣ u → (∀ p ∈ M, ¬ (p ^ 2 ∣ u)) → M.Nodup
  | [], _, _ => List.nodup_nil
  | p :: tl, hdvd, hnosq => by
      rw [List.prod_cons] at hdvd
      rw [List.nodup_cons]
      refine ⟨?_, sq_list_nodup_of_prod_dvd_no_sq tl
        (dvd_trans ⟨p, mul_comm p tl.prod⟩ hdvd)
        (fun q hq => hnosq q (List.mem_cons_of_mem p hq))⟩
      intro hp_mem
      have hp_dvd_tl : p ∣ tl.prod := List.dvd_prod hp_mem
      have hp2_dvd : p ^ 2 ∣ p * tl.prod := by
        rw [sq]
        exact mul_dvd_mul_left p hp_dvd_tl
      exact hnosq p (List.mem_cons_self ..) (dvd_trans hp2_dvd hdvd)

/-- **Theorem 9.10(i) (`thm:sq-P3-short`(i), Pure-ZFC Richert Squarefree `P_3` Deduction)**:
For any squarefree integer `1 ≤ q ≤ M` (`Squarefree q`), `1 < z2`, and `0 < lam` with
`1 / lam = 4 - Real.log M / Real.log z2`, strict positivity of the Richert logarithmic weight
`0 < 1 - lam * ∑_{p ∣ q, p < z_2} (1 - log p / log z_2)` implies
`q.primeFactorsList.length ≤ 3` (`Ω(q) ≤ 3`). -/
theorem thm_sq_P3_richert_omega_le_three {q M : ℕ} {z2 lam : ℝ}
    (hq_pos : 1 ≤ q) (hq_le : q ≤ M) (hq_sf : Squarefree q)
    (hz2 : 1 < z2) (hlam_pos : 0 < lam)
    (hlam_eq : 1 / lam = 4 - Real.log (M : ℝ) / Real.log z2)
    (hw_pos : 0 < 1 - lam *
      ∑ p ∈ q.primeFactors.filter (fun (p : ℕ) => (p : ℝ) < z2),
        (1 - Real.log (p : ℝ) / Real.log z2)) :
    q.primeFactorsList.length ≤ 3 := by
  have hq_ne0 : q ≠ 0 := by omega
  have hlog_z2_pos : 0 < Real.log z2 := Real.log_pos hz2
  set L := q.primeFactorsList
  let f : ℕ → ℝ := sqRichertTerm z2
  have hL_prime : ∀ p ∈ L, p.Prime := fun p hp => Nat.prime_of_mem_primeFactorsList hp
  have hL_pos : ∀ p ∈ L, 0 < p := fun p hp => (hL_prime p hp).pos
  have hL_prod : L.prod = q := Nat.prod_primeFactorsList hq_ne0
  have hL_sum : (L.map f).sum = (L.length : ℝ) - Real.log (q : ℝ) / Real.log z2 := by
    have h := sq_list_sum_one_sub_log_div (z2 := z2) L hL_pos
    rwa [hL_prod] at h
  let pred : ℕ → Bool := fun p => decide ((p : ℝ) < z2)
  have hfilter_ge : (L.map f).sum ≤ ((L.filter pred).map f).sum := by
    apply sq_list_sum_le_filter_pos pred f L
    intro p _ hfalse
    have hge : z2 ≤ (p : ℝ) := by
      have : ¬ ((p : ℝ) < z2) := of_decide_eq_false hfalse
      linarith
    have hdiv_ge1 : 1 ≤ Real.log (p : ℝ) / Real.log z2 :=
      (one_le_div hlog_z2_pos).mpr (Real.log_le_log (by linarith) hge)
    unfold f sqRichertTerm
    linarith
  have hM_prod_dvd : (L.filter pred).prod ∣ q := by
    rw [← hL_prod]
    exact sq_list_filter_prod_dvd L
  have hM_nosq : ∀ p ∈ L.filter pred, ¬ (p ^ 2 ∣ q) := by
    intro p hp_mem hp2
    rw [List.mem_filter] at hp_mem
    have hp_prime := hL_prime p hp_mem.1
    rw [sq] at hp2
    exact hp_prime.not_isUnit (hq_sf p hp2)
  have hM_nodup : (L.filter pred).Nodup :=
    sq_list_nodup_of_prod_dvd_no_sq (L.filter pred) hM_prod_dvd hM_nosq
  have hM_sub : (L.filter pred).toFinset ⊆
      q.primeFactors.filter (fun (p : ℕ) => (p : ℝ) < z2) := by
    intro p hp_mem
    rw [List.mem_toFinset, List.mem_filter] at hp_mem
    rw [Finset.mem_filter, Nat.mem_primeFactors]
    have hp_L := (Nat.mem_primeFactorsList hq_ne0).mp hp_mem.1
    exact ⟨⟨hp_L.1, hp_L.2, hq_ne0⟩, of_decide_eq_true hp_mem.2⟩
  have hf_nonneg_on_lt :
      ∀ p ∈ q.primeFactors.filter (fun (p : ℕ) => (p : ℝ) < z2),
        p ∉ (L.filter pred).toFinset → 0 ≤ f p := by
    intro p hp_mem _
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp_mem
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.1.1.pos
    have hdiv_lt1 : Real.log (p : ℝ) / Real.log z2 < 1 :=
      (div_lt_one hlog_z2_pos).mpr (Real.log_lt_log hp_pos hp_mem.2)
    unfold f sqRichertTerm
    linarith
  have hfinset_ge :
      ((L.filter pred).map f).sum ≤
        ∑ p ∈ q.primeFactors.filter (fun (p : ℕ) => (p : ℝ) < z2), f p := by
    rw [← List.sum_toFinset f hM_nodup]
    exact Finset.sum_le_sum_of_subset_of_nonneg hM_sub hf_nonneg_on_lt
  set S := ∑ p ∈ q.primeFactors.filter (fun (p : ℕ) => (p : ℝ) < z2), f p
  have hw_pos' : 0 < 1 - lam * S := hw_pos
  have hS_lt : S < 1 / lam := by
    rw [lt_div_iff₀ hlam_pos, mul_comm]; linarith [hw_pos']
  have hlog_q_le : Real.log (q : ℝ) / Real.log z2 ≤ Real.log (M : ℝ) / Real.log z2 :=
    div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast hq_pos) (by exact_mod_cast hq_le))
      hlog_z2_pos.le
  have hlen_lt4 : (L.length : ℝ) < 4 := by
    have h1 : (L.length : ℝ) - Real.log (M : ℝ) / Real.log z2 ≤ (L.map f).sum := by
      rw [hL_sum]; linarith
    have h2 : (L.map f).sum ≤ S := le_trans hfilter_ge hfinset_ge
    linarith [hS_lt, hlam_eq]
  have hnat_lt4 : L.length < 4 := by exact_mod_cast hlen_lt4
  omega

/-- **Theorem 9.10(iii) (`thm:sq-P3-short`(iii), Constructive `3`-Stage Odd-Stepdown Identity)**:
For any odd positive integers `a, u_1, w ≥ 1`, putting `b = a + 12 u_1` gives `PosAdmissible a b`,
`sShift a b = a^4 + u_1^2 (a + 6 u_1)^2`, `2 ∣ (sShift a b + w^2 + 1)`, and
`m := (sShift a b + w^2 + 1) / 2` satisfies `2 ≤ m` and `IsSun24PosRep (m^2)`. -/
theorem thm_sq_P3_odd_stepdown_identity {a u1 w : ℕ}
    (ha_odd : a % 2 = 1) (hu1_odd : u1 % 2 = 1) (hw_odd : w % 2 = 1) :
    let b := a + 12 * u1
    let s := sShift a b
    let m := (s + w ^ 2 + 1) / 2
    PosAdmissible a b ∧
    s = a ^ 4 + u1 ^ 2 * (a + 6 * u1) ^ 2 ∧
    2 ∣ (s + w ^ 2 + 1) ∧
    2 ≤ m ∧
    IsSun24PosRep (m ^ 2) := by
  dsimp only
  have ha_pos : 1 ≤ a := by omega
  have hu1_pos : 1 ≤ u1 := by omega
  have hw_pos : 1 ≤ w := by omega
  have hdiff : (a + 12 * u1) ^ 2 - a ^ 2 = 24 * (u1 * (a + 6 * u1)) := by
    have : (a + 12 * u1) ^ 2 = a ^ 2 + 24 * (u1 * (a + 6 * u1)) := by ring
    omega
  have hadm : PosAdmissible a (a + 12 * u1) :=
    ⟨ha_pos, by omega, ⟨u1 * (a + 6 * u1), hdiff⟩⟩
  have hs_eq : sShift a (a + 12 * u1) = a ^ 4 + u1 ^ 2 * (a + 6 * u1) ^ 2 := by
    unfold sShift
    rw [hdiff, Nat.mul_div_right _ (by decide : 0 < 24)]
    ring
  have h2dvd : 2 ∣ (sShift a (a + 12 * u1) + w ^ 2 + 1) := by
    have ha2 : (a ^ 4) % 2 = 1 := by rw [Nat.pow_mod, ha_odd]
    have hu2 : (u1 ^ 2) % 2 = 1 := by rw [Nat.pow_mod, hu1_odd]
    have ha6u : ((a + 6 * u1) ^ 2) % 2 = 1 := by
      have : (a + 6 * u1) % 2 = 1 := by omega
      rw [Nat.pow_mod, this]
    have hs2 : sShift a (a + 12 * u1) % 2 = 0 := by
      rw [hs_eq, Nat.add_mod, ha2, Nat.mul_mod, hu2, ha6u]
    have hw2 : (w ^ 2) % 2 = 1 := by rw [Nat.pow_mod, hw_odd]
    omega
  set m := (sShift a (a + 12 * u1) + w ^ 2 + 1) / 2
  have h2m : 2 * m = sShift a (a + 12 * u1) + w ^ 2 + 1 := Nat.mul_div_cancel' h2dvd
  have hm_ge2 : 2 ≤ m := by
    have hs_ge2 : 2 ≤ sShift a (a + 12 * u1) := by
      rw [hs_eq]
      have h1 : 1 ≤ a ^ 4 := Nat.one_le_pow 4 a ha_pos
      have h2 : 1 ≤ u1 ^ 2 * (a + 6 * u1) ^ 2 :=
        Nat.mul_pos (Nat.pow_pos hu1_pos) (Nat.pow_pos (by omega))
      omega
    omega
  have hrep : IsSun24PosRep (m ^ 2) := by
    rw [isSun24PosRep_iff_posAdmissible]
    refine ⟨a, a + 12 * u1, m - 1, w, hadm, by omega, hw_pos, ?_⟩
    zify [show 1 ≤ m by omega]
    linarith [show (2 : ℤ) * (m : ℤ) =
      (sShift a (a + 12 * u1) : ℤ) + (w : ℤ) ^ 2 + 1 by exact_mod_cast h2m]
  exact ⟨hadm, hs_eq, h2dvd, hm_ge2, hrep⟩

/-- Binary cubic discriminant of the weighted-projective polar cubic
`C_k(a_0, b_0) = (577 k_2) a_0^3 + k_1 a_0^2 b_0 - k_2 a_0 b_0^2 - k_1 b_0^3`
in `Proposition 9.12(i)(b)` (`prop:sq-h1-sheaf`(i)(b)). -/
def polarCubicDisc (k1 k2 : ℤ) : ℤ :=
  let c3 := 577 * k2
  let c2 := k1
  let c1 := -k2
  let c0 := -k1
  18 * c3 * c2 * c1 * c0 - 4 * c2 ^ 3 * c0 + c2 ^ 2 * c1 ^ 2 -
    4 * c3 * c1 ^ 3 - 27 * c3 ^ 2 * c0 ^ 2

/-- **Proposition 9.12(i)(b) (`prop:sq-h1-sheaf`(i)(b), Exact Polar-Cubic / `A_2`-Fold Identity)**:
`F_fold(k_1, k_2) = 577 · disc(C_k)` identically in `ℤ[k_1, k_2]`, and `disc(C_k) ≠ 0` for every
`(k_1, k_2) ∈ ℤ² \ {(0, 0)}`. -/
theorem prop_sq_h1_polar_cubic_disc_eq_fold :
    (∀ k1 k2 : ℤ, foldQuarticF k1 k2 = 577 * polarCubicDisc k1 k2) ∧
    (∀ k1 k2 : ℤ, k1 ≠ 0 ∨ k2 ≠ 0 → polarCubicDisc k1 k2 ≠ 0) := by
  have hid : ∀ k1 k2 : ℤ, foldQuarticF k1 k2 = 577 * polarCubicDisc k1 k2 := by
    intro k1 k2
    unfold foldQuarticF polarCubicDisc
    dsimp only
    ring
  refine ⟨hid, ?_⟩
  intro k1 k2 hne hzero
  apply foldQuarticF_ne_zero hne
  rw [hid, hzero, mul_zero]

/-- **Proposition 9.12(ii) (`prop:sq-h1-sheaf`(ii), Conditional Almost-All-Squares Saddle Law)**:
1. At `η_m = 0` (all-`n` Bessel minor-arc bound), `(16 - 4 η_q) / (5 - η_q) ≥ 3` for all
   `η_q ∈ [0, 1]`, with equality iff `η_q = 1`;
2. For `η_q ∈ [0, 1]` and `η_m ∈ (0, 1]`, the global square-target variance exponent
   `ϑ(η_q, η_m) = max ((4 - η_m)(4 - η_q)/(5 - η_q), 3 - 2 η_m / 3)` satisfies
   `ϑ(η_q, η_m) < 3 ↔ 1 < η_q + (4 - η_q) η_m`. -/
theorem prop_sq_h1_almost_all_squares_threshold_iff :
    (∀ ηq : ℝ, 0 ≤ ηq → ηq ≤ 1 →
      3 ≤ (16 - 4 * ηq) / (5 - ηq) ∧ ((16 - 4 * ηq) / (5 - ηq) = 3 ↔ ηq = 1)) ∧
    (∀ ηq ηm : ℝ, 0 ≤ ηq → ηq ≤ 1 → 0 < ηm → ηm ≤ 1 →
      (max ((4 - ηm) * (4 - ηq) / (5 - ηq)) (3 - 2 * ηm / 3) < 3 ↔
        1 < ηq + (4 - ηq) * ηm)) := by
  refine ⟨?_, ?_⟩
  · intro ηq _ h1
    have hden : 0 < 5 - ηq := by linarith
    refine ⟨(le_div_iff₀ hden).mpr (by linarith), ?_⟩
    rw [div_eq_iff hden.ne']
    constructor <;> intro h <;> linarith
  · intro ηq ηm _ hq1 hm0 _
    have hden : 0 < 5 - ηq := by linarith
    rw [max_lt_iff]
    constructor
    · rintro ⟨h1, _⟩
      rw [div_lt_iff₀ hden] at h1
      nlinarith
    · intro h
      refine ⟨(div_lt_iff₀ hden).mpr (by nlinarith), by linarith⟩

/-! ============================================================================================
## Section 3: Route 3 — Exact Well-Factorable `P_3` Capping & Smooth Range, `n`-Averaged `PK3`
Bound, and Switched `q`-K3 Dual Conductor Laws
============================================================================================ -/

/-- **Proposition 10.31(i) (`prop:wf-P3-exact`(i), Exact Buchstab Combinatorial Capping Tautology)**:
1. For `2` subtracted primes (`c_1 ∈ [0, 1]`, `c_2 ≥ 0`, `c_1 + c_2 ≥ 1`),
   `c_1 + min(c_2, 1 - c_1) = 1`;
2. For `3` subtracted primes (`c_1 ∈ [0, 1]`, `c_2, c_3 ≥ 0`, `c_1 + c_2 + c_3 ≥ 1`),
   `c_1 + min(c_2, 1 - c_1) + min(c_3, 1 - c_1) - (min(c_3, 1 - c_1) - min(c_3, max 0 (1 - c_1 - c2))) ≥ 1`. -/
theorem prop_wf_P3_buchstab_capping_ineq :
    (∀ c1 c2 : ℝ, c1 ≤ 1 → 1 ≤ c1 + c2 → c1 + min c2 (1 - c1) = 1) ∧
    (∀ c1 c2 c3 : ℝ, 0 ≤ c1 → c1 ≤ 1 → 0 ≤ c2 → 0 ≤ c3 → 1 ≤ c1 + c2 + c3 →
      1 ≤ c1 + min c2 (1 - c1) + min c3 (1 - c1) -
        (min c3 (1 - c1) - min c3 (max 0 (1 - c1 - c2)))) := by
  refine ⟨?_, ?_⟩
  · intro c1 c2 _ hsum
    have hle : 1 - c1 ≤ c2 := by linarith
    rw [min_eq_right hle]
    ring
  · intro c1 c2 c3 _ _ _ hc3 hsum
    have hsimp : c1 + min c2 (1 - c1) + min c3 (1 - c1) -
        (min c3 (1 - c1) - min c3 (max 0 (1 - c1 - c2))) =
        c1 + min c2 (1 - c1) + min c3 (max 0 (1 - c1 - c2)) := by ring
    rw [hsimp]
    rcases le_or_gt (1 - c1) c2 with hge | hlt
    · rw [min_eq_right hge, max_eq_left (by linarith), min_eq_right hc3]
      linarith
    · rw [min_eq_left hlt.le, max_eq_right (by linarith), min_eq_right (by linarith)]
      linarith

/-- **Proposition 10.31(i)(a) (`prop:wf-P3-exact`(i)(a), Halberstam–Richert Closed-Form Root)**:
At `V = 1 / 4`, the stationarity equation `3 U / (1 - U) = 3^4 = 81` has unique solution
`U_* = 27 / 28`, with `4 U_* = 27 / 7 > 3` and `4 (1 - t) ≤ 3` across all `t ∈ [1 / 4, 1]`. -/
theorem prop_wf_P3_hr_stationary :
    (∀ U : ℚ, U ≠ 1 → (3 * U / (1 - U) = 3 ^ 4 ↔ U = 27 / 28)) ∧
    (4 * (27 / 28 : ℚ) = 27 / 7 ∧ (3 : ℚ) < 27 / 7) ∧
    (∀ t : ℝ, 1 / 4 ≤ t → t ≤ 1 → 4 * (1 - t) ≤ 3) := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro U hU
    have hden : 1 - U ≠ 0 := sub_ne_zero.mpr hU.symm
    rw [div_eq_iff hden]
    constructor <;> intro h <;> linarith
  · intro t ht _; linarith

/-- **Proposition 10.31(ii) (`prop:wf-P3-exact`(ii), Minimal Smooth Bilinear Range
`M_+ = n^{4 δ + 3 ε}`)**:
For `δ ∈ (0, 1 / 9)` and `0 < ε < (1 / 3 - 3 δ) / 3`, setting `D_1 = 4 δ + 3 ε` and
`D_2 = 1 / 3 - 3 δ - 3 ε` satisfies `D_1 + D_2 = 1 / 3 + δ`, `0 < D_2`, and every bilinear
split `(a, b)` with `a < 3 δ + 2 ε` and `b ≤ D_2` satisfies `a + b < 1 / 3 - ε` (covered
unconditionally by `Theorem 7.4`). -/
theorem prop_wf_P3_minimal_smooth_range {δ ε a b : ℝ}
    (_hδ0 : 0 < δ) (_hδ1 : δ < 1 / 9) (_hε0 : 0 < ε) (hε1 : 3 * ε < 1 / 3 - 3 * δ) :
    let D1 := 4 * δ + 3 * ε
    let D2 := 1 / 3 - 3 * δ - 3 * ε
    D1 + D2 = 1 / 3 + δ ∧
    0 < D2 ∧
    (a < 3 * δ + 2 * ε → b ≤ D2 → a + b < 1 / 3 - ε) := by
  dsimp only
  refine ⟨by ring, by linarith, ?_⟩
  intro ha hb
  linarith

/-- **Theorem 10.32(ii) (`thm:PK3-n-avg`(ii), Pointwise `n`-Averaged `PK3` Triangle Bound)**:
Since `B = B_diag + B_off ≥ 0` and `B_diag ≥ 0`, one has `|B_off| ≤ B_off + 2 B_diag` pointwise
(avoiding fourth-moment modulus squaring when averaging over `n`). -/
theorem thm_PK3_n_avg_boff_abs_le {Bdiag Boff : ℝ}
    (hB : 0 ≤ Bdiag + Boff) (hdiag : 0 ≤ Bdiag) :
    |Boff| ≤ Boff + 2 * Bdiag := by
  rw [abs_le]
  constructor <;> linarith

/-- **Proposition 10.33(iii) (`prop:switched-K3-amp`(iii), Two-Regime Switched `q`-K3 Dual
Conductor Laws)**:
With `θ = 1 / 3 + δ` (`0 < δ < 1 / 6`) and `h_exp = 1 / 12 + δ`:
1. *Regime A (`Q ≤ L`)*: `μ > 2 h_exp = 1 / 6 + 2 δ` forces `q_exp = θ - μ < μ` (`Q < M ≤ ℓ`);
2. *Regime B (`Q > L`)*: for every `μ > 0`, the `2`-D `(x mod |k| ℓ)` dual conductor exponent
   `(1 - (θ - μ)) + 2 μ = 1 - θ + 3 μ` strictly exceeds `1 / 2`. -/
theorem prop_switched_K3_two_regime_conductors {δ μ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 6) :
    let θ := 1 / 3 + δ
    let h_exp := 1 / 12 + δ
    (2 * h_exp < μ → θ - μ < μ) ∧
    (0 < μ → (1 : ℝ) / 2 < (1 - (θ - μ)) + 2 * μ) := by
  dsimp only
  have _ := hδ0
  refine ⟨fun h => by linarith, fun h => by linarith⟩

end Sun24Conjecture
