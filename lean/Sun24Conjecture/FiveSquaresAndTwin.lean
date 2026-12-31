module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Sun24Conjecture.BasicAndScaling
public import Sun24Conjecture.LegendreThreeSquares

@[expose] public section

/-!
# Local Solvability, Five-Square & One-Condition Variants, and Untwisted Twin Hasse Failure

This module formalizes §3.1 (Theorems 3.1, 3.3, 3.4; Theorem 1.2(ii)–(iv)) and §3.2
(Proposition 3.9(ii)–(iii)) of the paper:
* **Theorem 1.2(ii) / Theorem 3.1 (`thm:local`, Unconditional `ℤ_p` Local Solvability)**:
  For every `n ∈ ℕ`, every prime `p`, and every `r ≥ 0`, both Sun's 24-system
  `s(a, b) + z^2 + w^2 ≡ n (mod p^r)` (`24 ∣ b^2 - a^2`) and the untwisted twin
  `a^4 + c^4 + z^2 + w^2 ≡ n (mod p^r)` are solvable;
* **Proposition 3.9(ii) (`prop:core`(ii))**: `Σ_2` is not determined by congruence conditions —
  for every modulus `M ≥ 1` and residue class `c`, infinitely many `m ≡ c (mod M)` lie outside `Σ_2`;
* **Proposition 3.9(iii) (`prop:core`(iii), Unconditional Infinite Hasse-Principle Failure)**:
  Two-way `16`-scaling `IsTwinRep (16 * n) ↔ IsTwinRep n`, kernel-certified non-representability
  `¬ IsTwinRep n_0` for all 8 primitive exceptions `{23, 44, 71, 79, 184, 519, 599, 4024}`,
  deduction `∀ k, ¬ IsTwinRep (16^k * n_0)`, and `Set.Infinite {n : ℕ | ¬ IsTwinRep n}`;
* **Theorem 1.2(iii)–(iv) / Theorems 3.3 & 3.4 (`thm:five`, `thm:onecond`)**:
  - Unconditional 2-adic three-square obstruction `IsLegendreObstruction m → ¬ IsSumThreeSquares m`;
  - Unconditional non-existence `∀ n ∈ E5_plus, ¬ IsSun24FivePosRep n` on all 17 exceptions;
  - Unconditional kernel-checked verification up to `n ≤ 1000` of `IsSun24FiveRepRestricted n`,
    `IsSun24FivePosRep n ↔ n ∉ E5_plus`, and `IsOneCondRep n`;
  - Unconditional all-`n` six-square Sun-24 theorem `∀ n : ℕ, IsSun24SixRep n` via
    `Nat.sum_four_squares`;
  - Complete all-`n` reductions of Theorem 3.3(i), Theorem 3.3(ii) (via the 8-shift covering `F_8`
    mod 32 for `n > 641`), and Theorem 3.4 to `LegendreThreeSquareProp`.
-/

namespace Sun24Conjecture

/-! ## Definitions for Five- and Six-Square Variants -/

/-- Five-square Sun 24-representation (`Theorem 3.3(i)`). -/
def IsSun24FiveRep (n : ℕ) : Prop :=
  ∃ x y z w v : ℕ,
    IsSquare x ∧ IsSquare (x + 24 * y) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 + v ^ 2 = n

/-- Restricted five-square Sun 24-representation with `(x, y) ∈ {(0, 0), (1, 0), (1, 1)}`
(`Theorem 1.2(iii)` / `Theorem 3.3(i)`). -/
def IsSun24FiveRepRestricted (n : ℕ) : Prop :=
  ∃ x y z w v : ℕ,
    ((x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 1)) ∧
    IsSquare x ∧ IsSquare (x + 24 * y) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 + v ^ 2 = n

/-- Strictly positive five-square Sun 24-representation (`x, y, z, w, v ≥ 1`, `Theorem 3.3(ii)`). -/
def IsSun24FivePosRep (n : ℕ) : Prop :=
  ∃ x y z w v : ℕ,
    1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 1 ≤ w ∧ 1 ≤ v ∧
    IsSquare x ∧ IsSquare (x + 24 * y) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 + v ^ 2 = n

/-- Single-condition four-square representation (`Theorem 1.2(iv)` / `Theorem 3.4`):
`n = x^2 + y^2 + z^2 + w^2` with `x ∈ {0} ∪ {4^j : j ≥ 0}` (and `x ∈ {0, 1}` when `16 ∤ n`). -/
def IsOneCondRep (n : ℕ) : Prop :=
  ∃ x y z w : ℕ,
    (x = 0 ∨ ∃ j : ℕ, x = 4 ^ j) ∧
    (¬ 16 ∣ n → x = 0 ∨ x = 1) ∧
    IsSquare x ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

/-- Six-square Sun 24-representation (`n = x^2 + y^2 + z^2 + w^2 + u^2 + v^2` with `x, x + 24y` squares). -/
def IsSun24SixRep (n : ℕ) : Prop :=
  ∃ x y z w u v : ℕ,
    IsSquare x ∧ IsSquare (x + 24 * y) ∧
    x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 + u ^ 2 + v ^ 2 = n

/-- The 17-element exceptional set `ℰ_5⁺` for strictly positive five squares (`Theorem 3.3(ii)`). -/
def E5_plus : Finset ℕ :=
  {0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 15, 18, 25, 30, 33, 42, 57}

/-- The 8 primitive exceptions `≤ 4024` for the untwisted twin (`Proposition 3.9(iii)`). -/
def TwinPrimExceptions : Finset ℕ :=
  {23, 44, 71, 79, 184, 519, 599, 4024}

theorem E5_plus_card : E5_plus.card = 17 := by
  decide

theorem TwinPrimExceptions_card : TwinPrimExceptions.card = 8 := by
  decide

/-! ## Theorem 1.2(ii) / Theorem 3.1 (`thm:local`): Unconditional `ℤ_p` Local Solvability -/

/-- Every odd prime power `p^r` represents every `p`-adic unit `t` (`p ∤ t`) as `z^2 + w^2 mod p^r`. -/
theorem odd_prime_pow_unit_sum_two_sq {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (r t : ℕ) (ht : ¬ p ∣ t) :
    ∃ z w : ℕ, (p : ℤ) ^ r ∣ (((z ^ 2 + w ^ 2 : ℕ) : ℤ) - (t : ℤ)) := by
  have : Fact p.Prime := ⟨hp⟩
  induction r with
  | zero =>
      exact ⟨0, 0, ⟨-(t : ℤ), by simp⟩⟩
  | succ r ih =>
      rcases r with _ | r
      · obtain ⟨a, b, _, _, hab⟩ := Nat.sq_add_sq_zmodEq p (t : ℤ)
        rcases Int.modEq_iff_dvd.mp hab.symm with ⟨k, hk⟩
        exact ⟨a, b, ⟨k, by simpa using hk⟩⟩
      · obtain ⟨z, w, hzw⟩ := ih
        have hp_dvd_diff : (p : ℤ) ∣ (((z ^ 2 + w ^ 2 : ℕ) : ℤ) - (t : ℤ)) :=
          dvd_trans (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero r)) hzw
        have hnot_both : ¬ (p ∣ z ∧ p ∣ w) := by
          rintro ⟨⟨z1, rfl⟩, ⟨w1, rfl⟩⟩
          rcases hp_dvd_diff with ⟨k, hk⟩
          have hpt_z : (p : ℤ) ∣ (t : ℤ) :=
            ⟨(p : ℤ) * ((z1 : ℤ) ^ 2 + (w1 : ℤ) ^ 2) - k, by push_cast at hk; linarith⟩
          exact ht (Int.ofNat_dvd.mp hpt_z)
        suffices hstep : ∀ u v : ℕ, ¬ p ∣ u →
            (p : ℤ) ^ (r + 1) ∣ (((u ^ 2 + v ^ 2 : ℕ) : ℤ) - (t : ℤ)) →
            ∃ u' v' : ℕ, (p : ℤ) ^ (r + 1 + 1) ∣ (((u' ^ 2 + v' ^ 2 : ℕ) : ℤ) - (t : ℤ)) by
          by_cases hpz : p ∣ z
          · have hpw : ¬ p ∣ w := fun h => hnot_both ⟨hpz, h⟩
            obtain ⟨w', z', hwz'⟩ := hstep w z hpw (by simpa [add_comm] using hzw)
            exact ⟨z', w', by simpa [add_comm] using hwz'⟩
          · exact hstep z w hpz hzw
        intro u v hpu huv
        rcases huv with ⟨q, hq⟩
        have h2_ne : (2 : ZMod p) ≠ 0 := by
          intro h0
          have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
          have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
          have hp2 := hp.two_le
          omega
        have hu_ne : (u : ZMod p) ≠ 0 := fun h0 => hpu ((ZMod.natCast_eq_zero_iff u p).mp h0)
        have h2u_ne : (2 * (u : ZMod p)) ≠ 0 := mul_ne_zero h2_ne hu_ne
        set delta : ℕ := ((-(q : ZMod p)) * (2 * (u : ZMod p))⁻¹).val
        set linVal : ℤ := q + 2 * (u : ℤ) * (delta : ℤ)
        have hdelta_zmod : (linVal : ZMod p) = 0 := by
          unfold linVal
          push_cast
          rw [ZMod.natCast_zmod_val]
          have hinv : (2 * (u : ZMod p)) * (2 * (u : ZMod p))⁻¹ = 1 := mul_inv_cancel₀ h2u_ne
          calc
            (q : ZMod p) + 2 * (u : ZMod p) * (-(q : ZMod p) * (2 * (u : ZMod p))⁻¹)
                = (q : ZMod p) - (q : ZMod p) * ((2 * (u : ZMod p)) * (2 * (u : ZMod p))⁻¹) := by
                  ring
            _ = 0 := by rw [hinv]; ring
        obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd linVal p).mp hdelta_zmod
        refine ⟨u + p ^ (r + 1) * delta, v, ⟨m + (p : ℤ) ^ r * (delta : ℤ) ^ 2, ?_⟩⟩
        have hexp :
            ((((u + p ^ (r + 1) * delta) ^ 2 + v ^ 2 : ℕ) : ℤ) - (t : ℤ)) =
              (((u ^ 2 + v ^ 2 : ℕ) : ℤ) - (t : ℤ)) +
              (p : ℤ) ^ (r + 1) * (2 * (u : ℤ) * (delta : ℤ)) +
              (p : ℤ) ^ (2 * r + 2) * (delta : ℤ) ^ 2 := by
          push_cast
          ring
        rw [hexp, hq]
        have hpow : (p : ℤ) ^ (2 * r + 2) = (p : ℤ) ^ (r + 1 + 1) * (p : ℤ) ^ r := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow]
        unfold linVal at hm
        calc
          (p : ℤ) ^ (r + 1) * q + (p : ℤ) ^ (r + 1) * (2 * (u : ℤ) * (delta : ℤ)) +
              (p : ℤ) ^ (r + 1 + 1) * (p : ℤ) ^ r * (delta : ℤ) ^ 2
              = (p : ℤ) ^ (r + 1) * (q + 2 * (u : ℤ) * (delta : ℤ)) +
                (p : ℤ) ^ (r + 1 + 1) * (p : ℤ) ^ r * (delta : ℤ) ^ 2 := by ring
          _ = (p : ℤ) ^ (r + 1) * ((p : ℤ) * m) +
                (p : ℤ) ^ (r + 1 + 1) * (p : ℤ) ^ r * (delta : ℤ) ^ 2 := by rw [hm]
          _ = (p : ℤ) ^ (r + 1 + 1) * (m + (p : ℤ) ^ r * (delta : ℤ) ^ 2) := by
                rw [pow_succ (p : ℤ) (r + 1)]
                ring

private lemma two_adic_sq_of_one_mod_eight (k m : ℕ) (hm : m % 8 = 1) :
    ∃ z : ℕ, z % 2 = 1 ∧ (2 : ℤ) ^ (k + 3) ∣ (((z ^ 2 : ℕ) : ℤ) - (m : ℤ)) := by
  induction k with
  | zero =>
      refine ⟨1, rfl, ⟨-((m / 8 : ℕ) : ℤ), ?_⟩⟩
      have hm_eq : m = 8 * (m / 8) + 1 := by omega
      push_cast
      omega
  | succ k ih =>
      obtain ⟨z, hz_odd, q, hq⟩ := ih
      by_cases hq_ev : q % 2 = 0
      · set q2 : ℤ := q / 2
        have hq2 : q = 2 * q2 := by omega
        refine ⟨z, hz_odd, q2, ?_⟩
        rw [hq, hq2, pow_succ (2 : ℤ) (k + 3)]
        ring
      · refine ⟨z + 2 ^ (k + 2), ?_, ?_⟩
        · have hpow_ev : (2 ^ (k + 2)) % 2 = 0 := by
            rw [pow_succ', Nat.mul_mod_right]
          omega
        · have hq_odd : ∃ q1 : ℤ, q = 2 * q1 + 1 := ⟨q / 2, by omega⟩
          rcases hq_odd with ⟨q1, rfl⟩
          have hz_eq : ∃ z1 : ℕ, z = 2 * z1 + 1 := ⟨z / 2, by omega⟩
          rcases hz_eq with ⟨z1, hzeq⟩
          refine ⟨q1 + (z1 : ℤ) + 1 + (2 : ℤ) ^ k, ?_⟩
          have hexp :
              ((((z + 2 ^ (k + 2)) ^ 2 : ℕ) : ℤ) - (m : ℤ)) =
                (((z ^ 2 : ℕ) : ℤ) - (m : ℤ)) +
                (2 : ℤ) ^ (k + 3) * (z : ℤ) + (2 : ℤ) ^ (2 * k + 4) := by
            push_cast
            have h1 : (2 : ℤ) * (2 : ℤ) ^ (k + 2) = (2 : ℤ) ^ (k + 3) := by
              rw [pow_succ']; ring
            have h2 : ((2 : ℤ) ^ (k + 2)) ^ 2 = (2 : ℤ) ^ (2 * k + 4) := by
              rw [← pow_mul]; congr 1; omega
            calc
              ((z : ℤ) + (2 : ℤ) ^ (k + 2)) ^ 2 - (m : ℤ)
                  = ((z : ℤ) ^ 2 - (m : ℤ)) + ((2 : ℤ) * (2 : ℤ) ^ (k + 2)) * (z : ℤ) +
                    ((2 : ℤ) ^ (k + 2)) ^ 2 := by ring
              _ = _ := by rw [h1, h2]
          rw [hexp, hq, hzeq]
          push_cast
          have hpow2 : (2 : ℤ) ^ (2 * k + 4) = (2 : ℤ) ^ (k + 4) * (2 : ℤ) ^ k := by
            rw [← pow_add]; congr 1; omega
          have hpow1 : (2 : ℤ) ^ (k + 4) = (2 : ℤ) ^ (k + 3) * 2 := pow_succ (2 : ℤ) (k + 3)
          rw [hpow2, hpow1]
          ring

/-- Every `u ≡ 1 (mod 4)` is a sum of two squares modulo `2^r` for every `r ≥ 0`. -/
theorem two_pow_one_mod_four_sum_two_sq (r u : ℕ) (hu : u % 4 = 1) :
    ∃ z w : ℕ, (2 : ℤ) ^ r ∣ (((z ^ 2 + w ^ 2 : ℕ) : ℤ) - (u : ℤ)) := by
  have hu8 : u % 8 = 1 ∨ u % 8 = 5 := by omega
  rcases hu8 with h1 | h5
  · obtain ⟨z, _, hdiv⟩ := two_adic_sq_of_one_mod_eight r u h1
    refine ⟨z, 0, dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : r ≤ r + 3)) ?_⟩
    simpa using hdiv
  · have hu_ge : 4 ≤ u := by omega
    have hm1 : (u - 4) % 8 = 1 := by omega
    obtain ⟨z, _, hdiv⟩ := two_adic_sq_of_one_mod_eight r (u - 4) hm1
    refine ⟨z, 2, dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : r ≤ r + 3)) ?_⟩
    have hcast : (((z ^ 2 + 2 ^ 2 : ℕ) : ℤ) - (u : ℤ)) =
        (((z ^ 2 : ℕ) : ℤ) - ((u - 4 : ℕ) : ℤ)) := by
      push_cast [Nat.cast_sub hu_ge]
      ring
    rw [hcast]
    exact hdiv

private lemma two_pow_scale_sum_two_sq {r e u s0 N n : ℕ}
    (he : e = 0 ∨ e = 1 ∨ e = 3)
    (hN_eq : s0 + 2 ^ e * u = N)
    (hN_cong : (2 : ℤ) ^ r ∣ ((N : ℤ) - (n : ℤ)))
    (hu4 : u % 4 = 1) :
    ∃ z w : ℕ, (2 : ℤ) ^ r ∣ (((s0 + z ^ 2 + w ^ 2 : ℕ) : ℤ) - (n : ℤ)) := by
  obtain ⟨z1, w1, q1, hq1⟩ := two_pow_one_mod_four_sum_two_sq r u hu4
  rcases hN_cong with ⟨q2, hq2⟩
  have hN_int : (N : ℤ) = (s0 : ℤ) + (2 : ℤ) ^ e * (u : ℤ) := by exact_mod_cast hN_eq.symm
  have hdiff_sq : ((z1 + w1 - 2 * min z1 w1 : ℕ) : ℤ) ^ 2 = ((z1 : ℤ) - (w1 : ℤ)) ^ 2 := by
    rcases le_total z1 w1 with hle | hle
    · rw [min_eq_left hle, show z1 + w1 - 2 * z1 = w1 - z1 by omega, Nat.cast_sub hle]; ring
    · rw [min_eq_right hle, show z1 + w1 - 2 * w1 = z1 - w1 by omega, Nat.cast_sub hle]
  rcases he with rfl | rfl | rfl
  · refine ⟨z1, w1, ⟨q1 + q2, ?_⟩⟩
    push_cast at hq1 hN_int ⊢
    linarith
  · refine ⟨z1 + w1, z1 + w1 - 2 * min z1 w1, ⟨2 * q1 + q2, ?_⟩⟩
    have h2 : (((z1 + w1 : ℕ) : ℤ) ^ 2) + (((z1 + w1 - 2 * min z1 w1 : ℕ) : ℤ) ^ 2) =
        2 * (((z1 : ℤ) ^ 2 + (w1 : ℤ) ^ 2)) := by
      rw [hdiff_sq]; push_cast; ring
    push_cast at hq1 hN_int h2 ⊢
    linarith
  · refine ⟨2 * (z1 + w1), 2 * (z1 + w1 - 2 * min z1 w1), ⟨8 * q1 + q2, ?_⟩⟩
    have h8 : (((2 * (z1 + w1) : ℕ) : ℤ) ^ 2) +
        (((2 * (z1 + w1 - 2 * min z1 w1) : ℕ) : ℤ) ^ 2) =
        8 * (((z1 : ℤ) ^ 2 + (w1 : ℤ) ^ 2)) := by
      calc
        (((2 * (z1 + w1) : ℕ) : ℤ) ^ 2) + (((2 * (z1 + w1 - 2 * min z1 w1) : ℕ) : ℤ) ^ 2)
            = 4 * ((((z1 + w1 : ℕ) : ℤ) ^ 2) + (((z1 + w1 - 2 * min z1 w1 : ℕ) : ℤ) ^ 2)) := by
              push_cast; ring
        _ = 8 * (((z1 : ℤ) ^ 2 + (w1 : ℤ) ^ 2)) := by
              rw [hdiff_sq]; push_cast; ring
    push_cast at hq1 hN_int h8 ⊢
    linarith

/-- **Theorem 1.2(ii) / Theorem 3.1 (`thm:local`, Unconditional `ℤ_p` Local Solvability)**:
For every `n ∈ ℕ`, every prime `p`, and every exponent `r ≥ 0`, there exist admissible `(a, b)`
(`a ≤ b`, `24 ∣ b^2 - a^2`) and `z, w ∈ ℕ` such that `s(a, b) + z^2 + w^2 ≡ n (mod p^r)`. -/
theorem sun24_locally_solvable_prime_pow (p r n : ℕ) (hp : p.Prime) :
    ∃ a b z w : ℕ,
      Admissible a b ∧ (sShift a b + z ^ 2 + w ^ 2) % (p ^ r) = n % (p ^ r) := by
  rcases r with _ | r
  · exact ⟨0, 0, 0, 0, ⟨le_rfl, by norm_num⟩, by simp [Nat.mod_one]⟩
  have : NeZero (p ^ (r + 1)) := ⟨pow_ne_zero (r + 1) hp.ne_zero⟩
  suffices hdiv : ∃ a b z w : ℕ,
      Admissible a b ∧ ((p : ℤ) ^ (r + 1)) ∣ (((sShift a b + z ^ 2 + w ^ 2 : ℕ) : ℤ) - (n : ℤ)) by
    rcases hdiv with ⟨a, b, z, w, hadm, hd⟩
    refine ⟨a, b, z, w, hadm, (ZMod.natCast_eq_natCast_iff' _ _ (p ^ (r + 1))).mp ?_⟩
    have hd_Cast : (((p ^ (r + 1) : ℕ) : ℤ)) ∣
        (((sShift a b + z ^ 2 + w ^ 2 : ℕ) : ℤ) - (n : ℤ)) := by simpa using hd
    have hz := ((ZMod.intCast_eq_intCast_iff_dvd_sub (n : ℤ)
      ((sShift a b + z ^ 2 + w ^ 2 : ℕ) : ℤ) (p ^ (r + 1))).mpr hd_Cast).symm
    simpa using hz
  by_cases hp2 : p = 2
  · subst hp2
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        exact ⟨0, 0, 0, 0, ⟨le_rfl, by norm_num⟩, ⟨0, by norm_num [sShift]⟩⟩
      · by_cases h16 : 16 ∣ n
        · rcases h16 with ⟨m, rfl⟩
          have hm_lt : m < 16 * m := by omega
          obtain ⟨a, b, z, w, ⟨hab, hdvd⟩, q, hq⟩ := ih m hm_lt
          refine ⟨2 * a, 2 * b, 4 * z, 4 * w, ⟨by omega, ?_⟩, ⟨16 * q, ?_⟩⟩
          · rcases hdvd with ⟨y, hy⟩
            refine ⟨4 * y, ?_⟩
            have ha2 : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
            have : (2 * b) ^ 2 - (2 * a) ^ 2 = 4 * (b ^ 2 - a ^ 2) := by
              zify [ha2, show (2 * a) ^ 2 ≤ (2 * b) ^ 2 by nlinarith]
              ring
            rw [this, hy]
            ring
          · have hs : sShift (2 * a) (2 * b) = 16 * sShift a b := by
              unfold sShift
              have ha2 : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
              have hsub : (2 * b) ^ 2 - (2 * a) ^ 2 = 4 * (b ^ 2 - a ^ 2) := by
                zify [ha2, show (2 * a) ^ 2 ≤ (2 * b) ^ 2 by nlinarith]
                ring
              rcases hdvd with ⟨y, hy⟩
              rw [hsub, hy]
              have hd1 : (24 * y) / 24 = y := Nat.mul_div_right y (by decide)
              have hd2 : (4 * (24 * y)) / 24 = 4 * y := by
                rw [show 4 * (24 * y) = 24 * (4 * y) by ring]
                exact Nat.mul_div_right (4 * y) (by decide)
              rw [hd1, hd2]
              ring
            rw [hs]
            push_cast at hq ⊢
            linear_combination 16 * hq
        · set N : ℕ := n + 32 * 2 ^ (r + 1)
          have hN_ge32 : 32 ≤ N := by
            unfold N; linarith [Nat.one_le_two_pow (n := r + 1)]
          have hN_cong : (2 : ℤ) ^ (r + 1) ∣ ((N : ℤ) - (n : ℤ)) :=
            ⟨32, by unfold N; push_cast; ring⟩
          have hN16 : ¬ 16 ∣ N := fun h => h16 (by unfold N at h; omega)
          have hcases :
              N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 ∨
              N % 8 = 4 ∨ N % 32 = 8 ∨ N % 32 = 24 := by omega
          have hpick : ∃ a0 b0 e u : ℕ,
              Admissible a0 b0 ∧ (e = 0 ∨ e = 1 ∨ e = 3) ∧
              sShift a0 b0 + 2 ^ e * u = N ∧ u % 4 = 1 := by
            rcases hcases with c1 | c2 | c3 | c4 | c5 | c6
            · exact ⟨0, 0, 0, N, ⟨le_rfl, by norm_num⟩, Or.inl rfl, by norm_num [sShift], c1⟩
            · exact ⟨1, 1, 0, N - 1, ⟨le_rfl, by norm_num⟩, Or.inl rfl, by norm_num [sShift]; omega, by omega⟩
            · exact ⟨1, 5, 0, N - 2, ⟨by decide, by decide⟩, Or.inl rfl, by norm_num [sShift]; omega, by omega⟩
            · exact ⟨1, 5, 1, (N - 2) / 2, ⟨by decide, by decide⟩, Or.inr (Or.inl rfl), by norm_num [sShift]; omega, by omega⟩
            · exact ⟨0, 0, 3, N / 8, ⟨le_rfl, by norm_num⟩, Or.inr (Or.inr rfl), by norm_num [sShift]; omega, by omega⟩
            · exact ⟨2, 2, 3, (N - 16) / 8, ⟨le_rfl, by norm_num⟩, Or.inr (Or.inr rfl), by norm_num [sShift]; omega, by omega⟩
          rcases hpick with ⟨a0, b0, e, u, hadm0, he_cases, hNu, hu4⟩
          obtain ⟨z, w, hzw⟩ := two_pow_scale_sum_two_sq he_cases hNu hN_cong hu4
          exact ⟨a0, b0, z, w, hadm0, hzw⟩
  · by_cases hpn : p ∣ n
    · set N : ℕ := n + p ^ (r + 1)
      have hN1 : 1 ≤ N := by
        have : 1 ≤ p ^ (r + 1) := Nat.one_le_pow (r + 1) p hp.pos
        unfold N; omega
      have hnot_p : ¬ p ∣ (N - 1) := by
        intro hd
        have h1 : N = (N - 1) + 1 := by omega
        have hpN' : p ∣ (N - 1) + 1 := h1 ▸ dvd_add hpn (dvd_pow_self p (Nat.succ_ne_zero r))
        exact hp.not_dvd_one ((Nat.dvd_add_right hd).mp hpN')
      obtain ⟨z, w, q, hq⟩ := odd_prime_pow_unit_sum_two_sq hp hp2 (r + 1) (N - 1) hnot_p
      refine ⟨1, 1, z, w, ⟨le_rfl, by norm_num⟩, ⟨q + 1, ?_⟩⟩
      have hs1 : sShift 1 1 = 1 := by norm_num [sShift]
      have hN_cast : ((N - 1 : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) ^ (r + 1) - 1 := by
        rw [Nat.cast_sub hN1]
        unfold N
        push_cast
        ring
      rw [hs1]
      rw [hN_cast] at hq
      push_cast at hq ⊢
      linarith
    · obtain ⟨z, w, q, hq⟩ := odd_prime_pow_unit_sum_two_sq hp hp2 (r + 1) n hpn
      refine ⟨0, 0, z, w, ⟨le_rfl, by norm_num⟩, ⟨q, ?_⟩⟩
      have hs0 : sShift 0 0 = 0 := by norm_num [sShift]
      rw [hs0]
      simpa using hq

/-- **Proposition 3.9(iii) (Local solvability everywhere of the untwisted twin)**:
Since `{0, 1, 2, 16} = {0^4 + 0^4, 1^4 + 0^4, 1^4 + 1^4, 2^4 + 0^4}`, for every `n ∈ ℕ`,
every prime `p`, and every `r ≥ 0`, `a^4 + c^4 + z^2 + w^2 ≡ n (mod p^r)` is solvable. -/
theorem twin_locally_solvable_prime_pow (p r n : ℕ) (hp : p.Prime) :
    ∃ a c z w : ℕ, (a ^ 4 + c ^ 4 + z ^ 2 + w ^ 2) % (p ^ r) = n % (p ^ r) := by
  rcases r with _ | r
  · exact ⟨0, 0, 0, 0, by simp [Nat.mod_one]⟩
  have : NeZero (p ^ (r + 1)) := ⟨pow_ne_zero (r + 1) hp.ne_zero⟩
  suffices hdiv : ∃ a c z w : ℕ,
      ((p : ℤ) ^ (r + 1)) ∣ (((a ^ 4 + c ^ 4 + z ^ 2 + w ^ 2 : ℕ) : ℤ) - (n : ℤ)) by
    rcases hdiv with ⟨a, c, z, w, hd⟩
    refine ⟨a, c, z, w, (ZMod.natCast_eq_natCast_iff' _ _ (p ^ (r + 1))).mp ?_⟩
    have hd_Cast : (((p ^ (r + 1) : ℕ) : ℤ)) ∣
        (((a ^ 4 + c ^ 4 + z ^ 2 + w ^ 2 : ℕ) : ℤ) - (n : ℤ)) := by simpa using hd
    have hz := ((ZMod.intCast_eq_intCast_iff_dvd_sub (n : ℤ)
      ((a ^ 4 + c ^ 4 + z ^ 2 + w ^ 2 : ℕ) : ℤ) (p ^ (r + 1))).mpr hd_Cast).symm
    simpa using hz
  by_cases hp2 : p = 2
  · subst hp2
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn0 : n = 0
      · subst hn0; exact ⟨0, 0, 0, 0, ⟨0, by norm_num⟩⟩
      · by_cases h16 : 16 ∣ n
        · rcases h16 with ⟨m, rfl⟩
          obtain ⟨a, c, z, w, q, hq⟩ := ih m (by omega)
          refine ⟨2 * a, 2 * c, 4 * z, 4 * w, ⟨16 * q, ?_⟩⟩
          push_cast at hq ⊢
          linear_combination 16 * hq
        · set N : ℕ := n + 32 * 2 ^ (r + 1)
          have hN_ge32 : 32 ≤ N := by
            unfold N; linarith [Nat.one_le_two_pow (n := r + 1)]
          have hN_cong : (2 : ℤ) ^ (r + 1) ∣ ((N : ℤ) - (n : ℤ)) :=
            ⟨32, by unfold N; push_cast; ring⟩
          have hN16 : ¬ 16 ∣ N := fun h => h16 (by unfold N at h; omega)
          have hcases :
              N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 ∨
              N % 8 = 4 ∨ N % 32 = 8 ∨ N % 32 = 24 := by omega
          have hpick : ∃ a0 c0 e u : ℕ,
              (e = 0 ∨ e = 1 ∨ e = 3) ∧
              (a0 ^ 4 + c0 ^ 4) + 2 ^ e * u = N ∧ u % 4 = 1 := by
            rcases hcases with c1 | c2 | c3 | c4 | c5 | c6
            · exact ⟨0, 0, 0, N, Or.inl rfl, by simp, c1⟩
            · exact ⟨1, 0, 0, N - 1, Or.inl rfl, by norm_num; omega, by omega⟩
            · exact ⟨1, 1, 0, N - 2, Or.inl rfl, by norm_num; omega, by omega⟩
            · exact ⟨1, 1, 1, (N - 2) / 2, Or.inr (Or.inl rfl), by norm_num; omega, by omega⟩
            · exact ⟨0, 0, 3, N / 8, Or.inr (Or.inr rfl), by norm_num; omega, by omega⟩
            · exact ⟨2, 0, 3, (N - 16) / 8, Or.inr (Or.inr rfl), by norm_num; omega, by omega⟩
          rcases hpick with ⟨a0, c0, e, u, he_cases, hNu, hu4⟩
          obtain ⟨z, w, hzw⟩ := two_pow_scale_sum_two_sq he_cases hNu hN_cong hu4
          refine ⟨a0, c0, z, w, ?_⟩
          simpa [add_assoc] using hzw
  · by_cases hpn : p ∣ n
    · set N : ℕ := n + p ^ (r + 1)
      have hN1 : 1 ≤ N := by
        have : 1 ≤ p ^ (r + 1) := Nat.one_le_pow (r + 1) p hp.pos
        unfold N; omega
      have hnot_p : ¬ p ∣ (N - 1) := by
        intro hd
        have h1 : N = (N - 1) + 1 := by omega
        have hpN' : p ∣ (N - 1) + 1 := h1 ▸ dvd_add hpn (dvd_pow_self p (Nat.succ_ne_zero r))
        exact hp.not_dvd_one ((Nat.dvd_add_right hd).mp hpN')
      obtain ⟨z, w, q, hq⟩ := odd_prime_pow_unit_sum_two_sq hp hp2 (r + 1) (N - 1) hnot_p
      refine ⟨1, 0, z, w, ⟨q + 1, ?_⟩⟩
      have hN_cast : ((N - 1 : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) ^ (r + 1) - 1 := by
        rw [Nat.cast_sub hN1]
        unfold N
        push_cast
        ring
      rw [hN_cast] at hq
      push_cast at hq ⊢
      linarith
    · obtain ⟨z, w, q, hq⟩ := odd_prime_pow_unit_sum_two_sq hp hp2 (r + 1) n hpn
      refine ⟨0, 0, z, w, ⟨q, ?_⟩⟩
      simpa using hq

/-! ## Proposition 3.9(ii): `Σ_2` Is Not Determined by Congruence Conditions -/

private lemma exists_prime_three_mod_four_dvd {K : ℕ} (hK : K % 4 = 3) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q ∣ K := by
  by_contra hnone
  have hrec : ∀ d : ℕ, d % 2 = 1 → (∀ q : ℕ, q.Prime → q ∣ d → q % 4 ≠ 3) → d % 4 = 1 := by
    intro d
    induction d using Nat.recOnMul with
    | zero => intro h; omega
    | one => intros; rfl
    | prime p hp =>
        intro hodd hall
        have hne3 := hall p hp dvd_rfl
        omega
    | mul a b iha ihb =>
        intro hodd hall
        have ha_odd : a % 2 = 1 := by
          by_contra ha_ev
          have ha2 : a = 2 * (a / 2) := by omega
          have : (a * b) % 2 = 0 := by rw [ha2, mul_assoc]; omega
          omega
        have hb_odd : b % 2 = 1 := by
          by_contra hb_ev
          have hb2 : b = 2 * (b / 2) := by omega
          have : (a * b) % 2 = 0 := by rw [hb2]; ring_nf; omega
          omega
        have ha1 := iha ha_odd (fun q hq hqa => hall q hq (dvd_mul_of_dvd_left hqa b))
        have hb1 := ihb hb_odd (fun q hq hqb => hall q hq (dvd_mul_of_dvd_right hqb a))
        rw [Nat.mul_mod, ha1, hb1]
  have h1 := hrec K (by omega) (fun q hq hqK hq3 => hnone ⟨q, hq, hq3, hqK⟩)
  omega

/-- **Proposition 3.9(ii) (`prop:core`(ii))**:
For every modulus `M ≥ 1` and every residue class `c`, there are infinitely many `m ∈ ℕ`
satisfying `m ≡ c (mod M)` and `¬ IsSumTwoSquares m`. -/
theorem sigma2_not_congruence_determined (M : ℕ) (hM : 1 ≤ M) (c : ℕ) :
    Set.Infinite {m : ℕ | m % M = c % M ∧ ¬ IsSumTwoSquares m} := by
  set K : ℕ := 12 * M - 1
  have hK_mod4 : K % 4 = 3 := by omega
  obtain ⟨q, hq_prime, hq_mod4, hq_dvdK⟩ := exists_prime_three_mod_four_dvd hK_mod4
  have hnot_qM : ¬ q ∣ M := by
    intro hqM
    have hq12M : q ∣ 12 * M := dvd_mul_of_dvd_right hqM 12
    have h12M : 12 * M = K + 1 := by omega
    rw [h12M] at hq12M
    exact hq_prime.not_dvd_one ((Nat.dvd_add_right hq_dvdK).mp hq12M)
  have hcop_Mq : Nat.Coprime M q := (hq_prime.coprime_iff_not_dvd.mpr hnot_qM).symm
  have hcop : Nat.Coprime M (q ^ 2) := hcop_Mq.pow_right 2
  let crt := Nat.chineseRemainder hcop c q
  set m0 : ℕ := crt.val
  have hm0_M : m0 % M = c % M := crt.property.1
  have hq_ge3 : 3 ≤ q := by
    have := hq_prime.two_le
    omega
  have hq_lt_q2 : q < q ^ 2 := by nlinarith
  have hm0_q2 : m0 % (q ^ 2) = q := by
    have h := crt.property.2
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hq_lt_q2] using h
  let f : ℕ → ℕ := fun t => m0 + M * q ^ 2 * t
  have hf_inj : Function.Injective f := by
    intro t1 t2 hft
    dsimp [f] at hft
    have hMq2_pos : 0 < M * q ^ 2 := by positivity
    exact mul_left_cancel₀ hMq2_pos.ne' (by omega)
  refine Set.infinite_of_injective_forall_mem hf_inj ?_
  intro t
  refine ⟨?_, ?_⟩
  · dsimp [f]
    rw [show M * q ^ 2 * t = M * (q ^ 2 * t) by ring, Nat.add_mul_mod_self_left, hm0_M]
  · intro hsum2
    rcases hsum2 with ⟨z, w, hzw⟩
    obtain ⟨a, b, hab, hsq_neg1⟩ := Nat.eq_sq_add_sq_iff_eq_sq_mul.mp ⟨z, w, hzw.symm⟩
    have hft_mod : (f t) % (q ^ 2) = q := by
      dsimp [f]
      rw [show M * q ^ 2 * t = q ^ 2 * (M * t) by ring, Nat.add_mul_mod_self_left, hm0_q2]
    have hq_dvd_ft : q ∣ f t := by
      have hdiv := (Nat.div_add_mod (f t) (q ^ 2)).symm
      rw [hft_mod] at hdiv
      refine ⟨q * ((f t) / (q ^ 2)) + 1, ?_⟩
      linarith [show q ^ 2 * ((f t) / (q ^ 2)) + q = q * (q * ((f t) / (q ^ 2)) + 1) by ring]
    have hnot_q2_ft : ¬ (q ^ 2 ∣ f t) := by
      intro hd2
      have : (f t) % (q ^ 2) = 0 := Nat.mod_eq_zero_of_dvd hd2
      omega
    have hnot_qa : ¬ q ∣ a := by
      rintro ⟨a1, rfl⟩
      exact hnot_q2_ft ⟨a1 ^ 2 * b, by rw [hab]; ring⟩
    have hqb : q ∣ b := by
      rw [hab] at hq_dvd_ft
      rcases hq_prime.dvd_mul.mp hq_dvd_ft with hqa2 | hqb
      · exact absurd (hq_prime.dvd_of_dvd_pow hqa2) hnot_qa
      · exact hqb
    have hb_ne0 : b ≠ 0 := by
      intro hb0
      rw [hb0, mul_zero] at hab
      rw [hab, Nat.zero_mod] at hft_mod
      omega
    have hq_mem : q ∈ b.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, hqb, hb_ne0⟩
    exact Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hq_mem hsq_neg1 hq_mod4

/-! ## Proposition 3.9(iii): Untwisted Twin `16`-Scaling and Infinite Global Hasse Failure -/

/-- **Two-way `16`-scaling for the untwisted twin (`Proposition 3.9(iii)`)**:
`16 * n` is representable as `a^4 + c^4 + z^2 + w^2` if and only if `n` is. -/
theorem isTwinRep_mul_sixteen_iff (n : ℕ) :
    IsTwinRep (16 * n) ↔ IsTwinRep n := by
  constructor
  · rintro ⟨x, y, z, w, hx, hy, hsum⟩
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩, ⟨w', rfl⟩⟩ :=
      four_dvd_of_sum_four_sq_mul_sixteen hx hsum
    have hx' : IsSquare x' := by
      rw [isSquare_nat_iff_sq] at hx ⊢
      rcases hx with ⟨a, ha⟩
      have ha_ev : a % 2 = 0 := by
        by_contra hodd
        have ha1 : a = 2 * (a / 2) + 1 := by omega
        rw [ha1] at ha
        ring_nf at ha
        omega
      have ha0 : a = 2 * (a / 2) := by omega
      refine ⟨a / 2, ?_⟩
      rw [ha0] at ha
      nlinarith
    have hy' : IsSquare y' := by
      rw [isSquare_nat_iff_sq] at hy ⊢
      rcases hy with ⟨c, hc⟩
      have hc_ev : c % 2 = 0 := by
        by_contra hodd
        have hc1 : c = 2 * (c / 2) + 1 := by omega
        rw [hc1] at hc
        ring_nf at hc
        omega
      have hc0 : c = 2 * (c / 2) := by omega
      refine ⟨c / 2, ?_⟩
      rw [hc0] at hc
      nlinarith
    exact ⟨x', y', z', w', hx', hy', by linarith⟩
  · rintro ⟨x, y, z, w, ⟨a, rfl⟩, ⟨c, rfl⟩, hsum⟩
    refine ⟨4 * (a * a), 4 * (c * c), 4 * z, 4 * w, ⟨2 * a, by ring⟩, ⟨2 * c, by ring⟩, ?_⟩
    linarith [show (4 * (a * a)) ^ 2 + (4 * (c * c)) ^ 2 + (4 * z) ^ 2 + (4 * w) ^ 2 =
      16 * ((a * a) ^ 2 + (c * c) ^ 2 + z ^ 2 + w ^ 2) by ring]

/-- Iterated `16^k`-scaling equivalence for `IsTwinRep`. -/
theorem isTwinRep_pow_sixteen_iff (k n : ℕ) :
    IsTwinRep (16 ^ k * n) ↔ IsTwinRep n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, isTwinRep_mul_sixteen_iff, ih]

/-- Fast exposed boolean decision procedure for `IsTwinRep n`. -/
def checkTwinRepBool (n : ℕ) : Bool :=
  let amax := isqrt (isqrt n)
  (List.range (amax + 1)).any fun a =>
    (List.range (amax + 1)).any fun c =>
      (decide (a ^ 4 + c ^ 4 ≤ n)) &&
      (List.range (isqrt (n - (a ^ 4 + c ^ 4)) + 1)).any fun z =>
        decide (a ^ 4 + c ^ 4 + z ^ 2 ≤ n ∧
          (isqrt (n - (a ^ 4 + c ^ 4 + z ^ 2))) ^ 2 = n - (a ^ 4 + c ^ 4 + z ^ 2))

/-- Exact equivalence between `checkTwinRepBool n = true` and `IsTwinRep n`. -/
theorem checkTwinRepBool_eq_true_iff (n : ℕ) :
    checkTwinRepBool n = true ↔ IsTwinRep n := by
  rw [isTwinRep_iff_biquadrates]
  unfold checkTwinRepBool
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, _, c, _, hac_le, z, _, hacz_le, hw_sq⟩
    exact ⟨a, c, z, isqrt (n - (a ^ 4 + c ^ 4 + z ^ 2)), by omega⟩
  · rintro ⟨a, c, z, w, hsum⟩
    have ha4 : (a ^ 2) ^ 2 = a ^ 4 := by ring
    have hc4 : (c ^ 2) ^ 2 = c ^ 4 := by ring
    have ha2 : a ^ 2 ≤ isqrt n := le_isqrt_iff.mpr (by omega)
    have ha : a ≤ isqrt (isqrt n) := le_isqrt_iff.mpr ha2
    have hc2 : c ^ 2 ≤ isqrt n := le_isqrt_iff.mpr (by omega)
    have hc : c ≤ isqrt (isqrt n) := le_isqrt_iff.mpr hc2
    have hz : z ≤ isqrt (n - (a ^ 4 + c ^ 4)) := le_isqrt_iff.mpr (by omega)
    have hrem : n - (a ^ 4 + c ^ 4 + z ^ 2) = w ^ 2 := by omega
    refine ⟨a, Nat.lt_succ_of_le ha, c, Nat.lt_succ_of_le hc, by omega,
      z, Nat.lt_succ_of_le hz, by omega, ?_⟩
    rw [hrem, isqrt_sq_eq]

instance decidableIsTwinRep (n : ℕ) : Decidable (IsTwinRep n) :=
  decidable_of_iff (checkTwinRepBool n = true) (checkTwinRepBool_eq_true_iff n)

/-- **Proposition 3.9(iii)**: None of the 8 primitive exceptions
`{23, 44, 71, 79, 184, 519, 599, 4024}` is representable by `a^4 + c^4 + z^2 + w^2`. -/
theorem not_isTwinRep_of_mem_prim :
    ∀ n0 ∈ TwinPrimExceptions, ¬ IsTwinRep n0 := by
  decide

/-- **Proposition 3.9(iii)**: Every `16^k * n_0` (`k ≥ 0`, `n_0 ∈ TwinPrimExceptions`) fails
`IsTwinRep`, despite `twin_locally_solvable_prime_pow` holding at every prime power `p^r`. -/
theorem not_isTwinRep_pow_sixteen (k : ℕ) {n0 : ℕ} (hn0 : n0 ∈ TwinPrimExceptions) :
    ¬ IsTwinRep (16 ^ k * n0) := by
  rw [isTwinRep_pow_sixteen_iff]
  exact not_isTwinRep_of_mem_prim n0 hn0

/-- **Proposition 3.9(iii) (Infinite Integral Hasse-Principle Failures for the Untwisted Twin)**:
The set of global failures `{n ∈ ℕ | ¬ IsTwinRep n}` is infinite. -/
theorem infinite_untwisted_twin_exceptions :
    Set.Infinite {n : ℕ | ¬ IsTwinRep n} := by
  let f : ℕ → ℕ := fun k => 16 ^ k * 23
  have hf_inj : Function.Injective f := by
    intro k1 k2 hfk
    dsimp [f] at hfk
    have hpow : 16 ^ k1 = 16 ^ k2 := mul_right_cancel₀ (by decide : 23 ≠ 0) hfk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 16 ^ k1 < 16 ^ k2 := Nat.pow_lt_pow_right (by decide : 1 < 16) hlt
      omega
    · have : 16 ^ k2 < 16 ^ k1 := Nat.pow_lt_pow_right (by decide : 1 < 16) hgt
      omega
  refine Set.infinite_of_injective_forall_mem hf_inj fun k => ?_
  exact not_isTwinRep_pow_sixteen k (by decide : 23 ∈ TwinPrimExceptions)

/-! ## Theorems 3.3 & 3.4: Six-Square, Five-Square, and One-Condition Theorems -/

/-- **Unconditional Six-Square Sun 24-Theorem (`0` hypotheses)**:
By Lagrange's four-square theorem (`Nat.sum_four_squares`), every `n ∈ ℕ` is a sum of six squares
`x^2 + y^2 + z^2 + w^2 + u^2 + v^2` with `x` and `x + 24 y` squares (`x = y = 0`). -/
theorem isSun24SixRep_all (n : ℕ) : IsSun24SixRep n := by
  obtain ⟨z, w, u, v, hsum⟩ := Nat.sum_four_squares n
  exact ⟨0, 0, z, w, u, v, ⟨0, rfl⟩, ⟨0, rfl⟩, by simpa using hsum⟩

/-- Every restricted 5-square representation is a 5-square Sun 24-representation. -/
theorem isSun24FiveRep_of_restricted {n : ℕ} (h : IsSun24FiveRepRestricted n) :
    IsSun24FiveRep n := by
  rcases h with ⟨x, y, z, w, v, _, hx, hxy, hsum⟩
  exact ⟨x, y, z, w, v, hx, hxy, hsum⟩

private lemma sq_mod_eight_cases (u : ℕ) :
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

/-- Any 3-square representation of `m ≡ 3` or `6 (mod 8)` has all three terms strictly positive,
and scaling by `2^k` extends this to `4^k m` (`Theorem 3.3(ii)`). -/
theorem sum_three_pos_of_four_pow_mul_mod_eight {m0 : ℕ} (k : ℕ)
    (hm0 : m0 % 8 = 3 ∨ m0 % 8 = 6) (h3 : IsSumThreeSquares m0) :
    IsSumThreePosSquares (4 ^ k * m0) := by
  rcases h3 with ⟨z, w, v, hsum⟩
  have hz8 := sq_mod_eight_cases z
  have hw8 := sq_mod_eight_cases w
  have hv8 := sq_mod_eight_cases v
  have hz_ne0 : 1 ≤ z := by
    rcases Nat.eq_zero_or_pos z with rfl | hpos
    · norm_num at hsum; omega
    · exact hpos
  have hw_ne0 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · norm_num at hsum; omega
    · exact hpos
  have hv_ne0 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with rfl | hpos
    · norm_num at hsum; omega
    · exact hpos
  have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  refine ⟨2 ^ k * z, 2 ^ k * w, 2 ^ k * v,
    Nat.mul_le_mul h2k_pos hz_ne0, Nat.mul_le_mul h2k_pos hw_ne0, Nat.mul_le_mul h2k_pos hv_ne0, ?_⟩
  have h4k : (2 ^ k) ^ 2 = 4 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    rfl
  calc
    (2 ^ k * z) ^ 2 + (2 ^ k * w) ^ 2 + (2 ^ k * v) ^ 2
        = (2 ^ k) ^ 2 * (z ^ 2 + w ^ 2 + v ^ 2) := by ring
    _ = 4 ^ k * m0 := by rw [h4k, hsum]

/-- Fast exposed boolean checker for `IsSumThreePosSquares m` (used on `E5_plus ≤ 57`). -/
def checkSumThreePosBool (m : ℕ) : Bool :=
  (List.range (isqrt m + 1)).any fun z =>
    (decide (1 ≤ z ∧ z ^ 2 + 2 ≤ m)) &&
    (List.range (isqrt (m - z ^ 2) + 1)).any fun w =>
      decide (1 ≤ w ∧ z ^ 2 + w ^ 2 + 1 ≤ m ∧
        (isqrt (m - (z ^ 2 + w ^ 2))) ^ 2 = m - (z ^ 2 + w ^ 2))

theorem checkSumThreePosBool_eq_true_iff (m : ℕ) :
    checkSumThreePosBool m = true ↔ IsSumThreePosSquares m := by
  unfold checkSumThreePosBool
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨z, _, ⟨hz1, _⟩, w, _, hw1, hzw_le, hv_sq⟩
    set v := isqrt (m - (z ^ 2 + w ^ 2))
    have hv1 : 1 ≤ v := by
      by_contra hv0
      have hv_eq0 : v = 0 := by omega
      rw [hv_eq0] at hv_sq
      omega
    exact ⟨z, w, v, hz1, hw1, hv1, by omega⟩
  · rintro ⟨z, w, v, hz1, hw1, hv1, hsum⟩
    have hz2 : 1 ≤ z ^ 2 := by nlinarith
    have hw2 : 1 ≤ w ^ 2 := by nlinarith
    have hv2 : 1 ≤ v ^ 2 := by nlinarith
    have hz_le : z ≤ isqrt m := le_isqrt_iff.mpr (by omega)
    have hw_le : w ≤ isqrt (m - z ^ 2) := le_isqrt_iff.mpr (by omega)
    have hrem : m - (z ^ 2 + w ^ 2) = v ^ 2 := by omega
    refine ⟨z, Nat.lt_succ_of_le hz_le, ⟨hz1, by omega⟩,
      w, Nat.lt_succ_of_le hw_le, hw1, by omega, ?_⟩
    rw [hrem, isqrt_sq_eq]

/-- Fast exposed boolean checker for `IsSun24FivePosRep n` (used on `E5_plus ≤ 57`). -/
def checkSun24FivePosBool (n : ℕ) : Bool :=
  let amax := isqrt (isqrt n)
  (List.range (amax + 1)).any fun a =>
    (decide (1 ≤ a)) &&
    (List.range (isqrt n + 1)).any fun y =>
      (decide (1 ≤ y ∧ (isqrt (a ^ 2 + 24 * y)) ^ 2 = a ^ 2 + 24 * y ∧ a ^ 4 + y ^ 2 + 3 ≤ n)) &&
      checkSumThreePosBool (n - (a ^ 4 + y ^ 2))

theorem checkSun24FivePosBool_eq_true_iff (n : ℕ) :
    checkSun24FivePosBool n = true ↔ IsSun24FivePosRep n := by
  unfold checkSun24FivePosBool
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    checkSumThreePosBool_eq_true_iff]
  constructor
  · rintro ⟨a, _, ha1, y, _, ⟨hy1, hb_sq, hsy_le⟩, z, w, v, hz1, hw1, hv1, h3⟩
    refine ⟨a ^ 2, y, z, w, v, by nlinarith, hy1, hz1, hw1, hv1,
      ⟨a, sq a⟩, ⟨isqrt (a ^ 2 + 24 * y), by rw [← sq, hb_sq]⟩, ?_⟩
    have ha4 : (a ^ 2) ^ 2 = a ^ 4 := by ring
    omega
  · rintro ⟨x, y, z, w, v, hx1, hy1, hz1, hw1, hv1, hx, hxy, hsum⟩
    rw [isSquare_nat_iff_sq] at hx hxy
    rcases hx with ⟨a, rfl⟩
    rcases hxy with ⟨b, hb⟩
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with rfl | hpos
      · norm_num at hx1
      · exact hpos
    have ha4 : (a ^ 2) ^ 2 = a ^ 4 := by ring
    have hz2 : 1 ≤ z ^ 2 := by nlinarith
    have hw2 : 1 ≤ w ^ 2 := by nlinarith
    have hv2 : 1 ≤ v ^ 2 := by nlinarith
    have ha2_le : a ^ 2 ≤ isqrt n := le_isqrt_iff.mpr (by omega)
    have ha_le : a ≤ isqrt (isqrt n) := le_isqrt_iff.mpr ha2_le
    have hy_le : y ≤ isqrt n := le_isqrt_iff.mpr (by omega)
    refine ⟨a, Nat.lt_succ_of_le ha_le, ha1, y, Nat.lt_succ_of_le hy_le,
      ⟨hy1, by rw [← hb, isqrt_sq_eq], by omega⟩,
      z, w, v, hz1, hw1, hv1, by omega⟩

instance decidableIsSun24FivePosRep (n : ℕ) : Decidable (IsSun24FivePosRep n) :=
  decidable_of_iff (checkSun24FivePosBool n = true) (checkSun24FivePosBool_eq_true_iff n)

/-- **Theorem 3.3(ii) (Unconditional non-representability of all 17 exceptions in `ℰ_5⁺`)**:
No element of `E5_plus = {0,1,2,3,4,6,7,9,10,12,15,18,25,30,33,42,57}` admits a strictly
positive five-square Sun 24-representation. -/
theorem not_isSun24FivePosRep_of_mem_E5_plus :
    ∀ n ∈ E5_plus, ¬ IsSun24FivePosRep n := by
  decide


private def threeSqShiftTable1000 : List (ℕ × ℕ × ℕ × ℕ) := [
  (0,0,0,0), (0,0,0,1), (0,0,1,1), (0,1,1,1), (0,0,0,2), (0,0,1,2), (0,1,1,2), (1,1,1,2), (0,0,2,2), (0,0,0,3),
  (0,0,1,3), (0,1,1,3), (0,2,2,2), (0,0,2,3), (0,1,2,3), (1,1,2,3), (0,0,0,4), (0,0,1,4), (0,0,3,3), (0,1,3,3),
  (0,0,2,4), (0,1,2,4), (0,2,3,3), (1,2,3,3), (0,2,2,4), (0,0,0,5), (0,0,1,5), (0,1,1,5), (1,1,1,5), (0,0,2,5),
  (0,1,2,5), (1,1,2,5), (0,0,4,4), (0,1,4,4), (0,0,3,5), (0,1,3,5), (0,0,0,6), (0,0,1,6), (0,1,1,6), (1,1,1,6),
  (0,0,2,6), (0,0,4,5), (0,1,4,5), (0,3,3,5), (0,2,2,6), (0,0,3,6), (0,1,3,6), (1,1,3,6), (0,4,4,4), (0,0,0,7),
  (0,0,1,7), (0,1,1,7), (0,0,4,6), (0,0,2,7), (0,1,2,7), (1,1,2,7), (0,2,4,6), (0,2,2,7), (0,0,3,7), (0,1,3,7),
  (1,1,3,7), (0,0,5,6), (0,1,5,6), (1,1,5,6), (0,0,0,8), (0,0,1,8), (0,1,1,8), (0,3,3,7), (0,0,2,8), (0,1,2,8),
  (0,3,5,6), (1,3,5,6), (0,0,6,6), (0,0,3,8), (0,0,5,7), (0,1,5,7), (0,2,6,6), (0,2,3,8), (0,2,5,7), (1,2,5,7),
  (0,0,4,8), (0,0,0,9), (0,0,1,9), (0,1,1,9), (0,2,4,8), (0,0,2,9), (0,1,2,9), (1,1,2,9), (0,4,6,6), (0,0,5,8),
  (0,0,3,9), (0,1,3,9), (1,1,3,9), (0,2,5,8), (0,2,3,9), (1,2,3,9), (0,4,4,8), (0,0,4,9), (0,0,7,7), (0,1,7,7),
  (0,0,0,10), (0,0,1,10), (0,1,1,10), (1,1,1,10), (0,0,2,10), (0,1,2,10), (0,0,5,9), (0,1,5,9), (0,2,2,10), (0,0,3,10),
  (0,1,3,10), (1,1,3,10), (2,1,3,10), (0,0,7,8), (0,1,7,8), (0,3,5,9), (0,0,4,10), (0,0,6,9), (0,1,6,9), (1,1,6,9),
  (0,2,4,10), (0,0,0,11), (0,0,1,11), (0,1,1,11), (1,1,1,11), (0,0,2,11), (0,1,2,11), (1,1,2,11), (0,0,8,8), (0,1,8,8),
  (0,0,3,11), (0,1,3,11), (0,2,8,8), (0,4,6,9), (0,2,3,11), (1,2,3,11), (0,0,6,10), (0,0,4,11), (0,1,4,11), (0,3,3,11),
  (0,2,6,10), (0,2,4,11), (0,5,6,9), (1,5,6,9), (0,0,0,12), (0,0,1,12), (0,0,5,11), (0,1,5,11), (0,0,2,12), (0,0,7,10),
  (0,1,7,10), (1,1,7,10), (0,2,2,12), (0,0,3,12), (0,1,3,12), (0,3,5,11), (1,3,5,11), (0,0,6,11), (0,1,6,11), (1,1,6,11),
  (0,0,4,12), (0,1,4,12), (0,0,9,9), (0,1,9,9), (0,0,8,10), (0,1,8,10), (0,2,9,9), (1,2,9,9), (0,2,8,10), (0,0,0,13),
  (0,0,1,13), (0,1,1,13), (0,6,6,10), (0,0,2,13), (0,1,2,13), (1,1,2,13), (0,4,4,12), (0,2,2,13), (0,0,3,13), (0,1,3,13),
  (0,0,6,12), (0,0,9,10), (0,1,9,10), (1,1,9,10), (0,2,6,12), (0,0,4,13), (0,1,4,13), (0,3,3,13), (1,3,3,13), (0,2,4,13),
  (0,3,9,10), (1,3,9,10), (0,8,8,8), (0,0,7,12), (0,0,5,13), (0,1,5,13), (0,0,0,14), (0,0,1,14), (0,1,1,14), (1,1,1,14),
  (0,0,2,14), (0,1,2,14), (0,0,9,11), (0,1,9,11), (0,2,2,14), (0,0,3,14), (0,1,3,14), (1,1,3,14), (0,0,8,12), (0,1,8,12),
  (0,4,5,13), (0,3,9,11), (0,0,4,14), (0,1,4,14), (0,3,3,14), (1,3,3,14), (0,2,4,14), (0,3,8,12), (0,0,7,13), (0,1,7,13),
  (1,1,7,13), (0,0,5,14), (0,1,5,14), (1,1,5,14), (0,4,8,12), (0,0,0,15), (0,0,1,15), (0,1,1,15), (0,4,4,14), (0,0,2,15),
  (0,1,2,15), (1,1,2,15), (0,0,6,14), (0,0,8,13), (0,0,3,15), (0,1,3,15), (0,2,6,14), (0,2,8,13), (0,2,3,15), (1,2,3,15),
  (2,2,3,15), (0,0,4,15), (0,0,11,11), (0,1,11,11), (0,0,10,12), (0,0,7,14), (0,1,7,14), (1,1,7,14), (0,2,10,12), (0,2,7,14),
  (0,0,5,15), (0,1,5,15), (1,1,5,15), (0,3,10,12), (0,2,5,15), (1,2,5,15), (0,0,0,16), (0,0,1,16), (0,1,1,16), (0,3,5,15),
  (0,0,2,16), (0,0,6,15), (0,1,6,15), (1,1,6,15), (0,2,2,16), (0,0,3,16), (0,1,3,16), (0,5,11,11), (0,6,6,14), (0,0,10,13),
  (0,1,10,13), (1,1,10,13), (0,0,4,16), (0,1,4,16), (0,0,7,15), (0,1,7,15), (0,2,4,16), (0,0,9,14), (0,1,9,14), (1,1,9,14),
  (0,6,10,12), (0,0,5,16), (0,1,5,16), (0,3,7,15), (1,3,7,15), (0,2,5,16), (0,3,9,14), (1,3,9,14), (0,0,12,12), (0,0,0,17),
  (0,0,1,17), (0,1,1,17), (0,0,6,16), (0,0,2,17), (0,1,2,17), (1,1,2,17), (0,0,10,14), (0,1,10,14), (0,0,3,17), (0,1,3,17),
  (0,2,10,14), (0,3,6,16), (0,2,3,17), (1,2,3,17), (0,4,12,12), (0,0,4,17), (0,0,9,15), (0,1,9,15), (0,4,6,16), (0,2,4,17),
  (0,2,9,15), (1,2,9,15), (0,4,10,14), (0,0,12,13), (0,0,5,17), (0,1,5,17), (1,1,5,17), (0,0,11,14), (0,1,11,14), (1,1,11,14),
  (0,0,8,16), (0,1,8,16), (0,3,12,13), (0,3,5,17), (0,0,0,18), (0,0,1,18), (0,1,1,18), (1,1,1,18), (0,0,2,18), (0,1,2,18),
  (0,4,5,17), (0,5,9,15), (0,2,2,18), (0,0,3,18), (0,1,3,18), (1,1,3,18), (0,4,8,16), (0,0,9,16), (0,0,7,17), (0,1,7,17),
  (0,0,4,18), (0,1,4,18), (0,2,7,17), (1,2,7,17), (0,2,4,18), (0,5,8,16), (0,0,11,15), (0,1,11,15), (1,1,11,15), (0,0,5,18),
  (0,1,5,18), (1,1,5,18), (0,8,12,12), (0,0,8,17), (0,1,8,17), (0,3,11,15), (0,0,10,16), (0,1,10,16), (0,3,5,18), (1,3,5,18),
  (0,0,6,18), (0,0,0,19), (0,0,1,19), (0,1,1,19), (0,2,6,18), (0,0,2,19), (0,1,2,19), (1,1,2,19), (2,1,2,19), (0,0,12,15),
  (0,0,3,19), (0,1,3,19), (0,4,10,16), (0,0,7,18), (0,1,7,18), (1,1,7,18), (0,4,6,18), (0,0,4,19), (0,1,4,19), (0,3,3,19),
  (1,3,3,19), (0,2,4,19), (0,3,7,18), (1,3,7,18), (0,8,8,16), (0,4,12,15), (0,0,5,19), (0,1,5,19), (0,0,8,18), (0,0,10,17),
  (0,1,10,17), (1,1,10,17), (0,0,14,14), (0,1,14,14), (0,0,13,15), (0,1,13,15), (0,2,14,14), (0,0,6,19), (0,1,6,19), (1,1,6,19),
  (0,0,0,20), (0,0,1,20), (0,1,1,20), (0,3,13,15), (0,0,2,20), (0,0,9,18), (0,1,9,18), (1,1,9,18), (0,2,2,20), (0,0,3,20),
  (0,0,7,19), (0,1,7,19), (1,1,7,19), (0,2,3,20), (0,2,7,19), (1,2,7,19), (0,0,4,20), (0,1,4,20), (0,3,3,20), (0,3,7,19),
  (0,2,4,20), (0,0,14,15), (0,1,14,15), (1,1,14,15), (0,0,10,18), (0,0,5,20), (0,1,5,20), (0,9,11,15), (0,2,10,18), (0,2,5,20),
  (0,3,14,15), (1,3,14,15), (0,4,4,20), (0,0,12,17), (0,1,12,17), (0,5,7,19), (0,0,6,20), (0,1,6,20), (0,7,10,17), (1,7,10,17),
  (0,2,6,20), (0,0,0,21), (0,0,1,21), (0,1,1,21), (1,1,1,21), (0,0,2,21), (0,1,2,21), (1,1,2,21), (2,1,2,21), (0,0,7,20),
  (0,0,3,21), (0,1,3,21), (0,0,14,16), (0,1,14,16), (0,2,3,21), (1,2,3,21), (0,2,14,16), (0,0,4,21), (0,0,13,17), (0,1,13,17),
  (0,6,10,18), (0,0,10,19), (0,1,10,19), (1,1,10,19), (0,0,8,20), (0,1,8,20), (0,0,5,21), (0,1,5,21), (0,0,12,18), (0,1,12,18),
  (0,2,5,21), (1,2,5,21), (0,2,12,18), (0,3,8,20), (0,4,13,17), (0,3,5,21), (1,3,5,21), (0,0,6,21), (0,1,6,21), (1,1,6,21),
  (0,4,8,20), (0,0,9,20), (0,0,11,19), (0,1,11,19), (0,0,0,22), (0,0,1,22), (0,1,1,22), (1,1,1,22), (0,0,2,22), (0,1,2,22),
  (0,0,7,21), (0,1,7,21), (0,2,2,22), (0,0,3,22), (0,1,3,22), (1,1,3,22), (2,1,3,22), (0,2,3,22), (0,4,11,19), (0,3,7,21),
  (0,0,4,22), (0,1,4,22), (0,3,3,22), (1,3,3,22), (0,2,4,22), (0,0,8,21), (0,1,8,21), (0,5,11,19), (1,5,11,19), (0,0,5,22),
  (0,1,5,22), (1,1,5,22), (0,0,16,16), (0,1,16,16), (0,0,15,17), (0,1,15,17), (0,2,16,16), (0,6,9,20), (0,2,15,17), (1,2,15,17),
  (0,0,6,22), (0,0,11,20), (0,0,9,21), (0,1,9,21), (0,2,6,22), (0,2,11,20), (0,2,9,21), (1,2,9,21), (0,4,16,16), (0,0,0,23),
  (0,0,1,23), (0,1,1,23), (0,8,12,18), (0,0,2,23), (0,1,2,23), (1,1,2,23), (0,4,6,22), (0,2,2,23), (0,0,3,23), (0,1,3,23),
  (1,1,3,23), (0,0,10,21), (0,1,10,21), (1,1,10,21), (0,0,12,20), (0,0,4,23), (0,1,4,23), (0,3,3,23), (0,0,8,22), (0,0,15,18),
  (0,1,15,18), (1,1,15,18), (0,2,8,22), (0,2,15,18), (0,0,5,23), (0,1,5,23), (0,6,6,22), (0,0,14,19), (0,1,14,19), (1,1,14,19),
  (0,4,12,20), (0,2,14,19), (0,0,11,21), (0,1,11,21), (0,4,8,22), (0,0,6,23), (0,1,6,23), (1,1,6,23), (0,10,12,18), (0,0,13,20),
  (0,1,13,20), (0,3,11,21), (1,3,11,21), (0,2,13,20), (0,3,6,23), (1,3,6,23), (0,0,0,24), (0,0,1,24), (0,0,7,23), (0,1,7,23),
  (0,0,2,24), (0,1,2,24), (0,2,7,23), (1,2,7,23), (0,0,10,22), (0,0,3,24), (0,0,15,19), (0,1,15,19), (0,2,10,22), (0,2,3,24),
  (0,2,15,19), (1,2,15,19), (0,0,4,24), (0,0,8,23), (0,1,8,23), (0,3,15,19), (0,0,14,20), (0,1,14,20), (0,6,11,21), (1,6,11,21),
  (0,2,14,20), (0,0,5,24), (0,1,5,24), (0,5,7,23), (1,5,7,23), (0,0,11,22), (0,1,11,22), (1,1,11,22), (0,4,4,24), (0,2,11,22),
  (0,0,9,23), (0,1,9,23), (0,0,6,24), (0,0,17,18), (0,1,17,18), (1,1,17,18), (0,2,6,24), (0,0,16,19), (0,1,16,19), (0,3,9,23),
  (0,6,10,22), (0,2,16,19), (0,3,17,18), (1,3,17,18), (2,3,17,18), (0,0,0,25), (0,0,1,25), (0,1,1,25), (0,0,12,22), (0,0,2,25),
  (0,1,2,25), (1,1,2,25), (0,2,12,22), (0,2,2,25), (0,0,3,25), (0,1,3,25), (1,1,3,25), (0,0,14,21), (0,1,14,21), (1,1,14,21),
  (0,0,8,24), (0,0,4,25), (0,1,4,25), (0,3,3,25), (0,2,8,24), (0,2,4,25), (0,3,14,21), (1,3,14,21), (0,0,18,18), (0,1,18,18),
  (0,0,5,25), (0,1,5,25), (0,2,18,18), (0,0,13,22), (0,1,13,22), (1,1,13,22), (0,0,16,20), (0,0,9,24), (0,1,9,24), (0,3,5,25),
  (0,2,16,20), (0,0,6,25), (0,1,6,25), (1,1,6,25), (0,4,18,18), (0,2,6,25), (0,0,15,21), (0,1,15,21), (1,1,15,21), (0,4,13,22),
  (0,2,15,21), (1,2,15,21), (0,4,16,20), (0,0,12,23), (0,0,7,25), (0,1,7,25), (0,0,0,26), (0,0,1,26), (0,1,1,26), (1,1,1,26),
  (0,0,2,26), (0,1,2,26), (0,3,12,23), (0,3,7,25), (0,2,2,26), (0,0,3,26), (0,1,3,26), (1,1,3,26), (0,12,12,20), (0,0,8,25),
  (0,1,8,25), (0,5,15,21), (0,0,4,26), (0,1,4,26), (0,3,3,26), (1,3,3,26), (0,2,4,26), (0,0,11,24), (0,0,13,23), (0,1,13,23),
  (1,1,13,23), (0,0,5,26), (0,1,5,26), (1,1,5,26), (0,8,8,24), (0,2,5,26), (0,0,9,25), (0,1,9,25), (0,4,4,26), (0,0,15,22),
  (0,1,15,22), (1,1,15,22), (0,0,6,26), (0,1,6,26), (0,4,13,23), (0,3,9,25), (0,2,6,26), (0,4,5,26), (0,3,15,22), (1,3,15,22),
  (0,0,12,24), (0,1,12,24), (0,0,19,19), (0,1,19,19), (0,0,18,20), (0,0,7,26), (0,1,7,26), (1,1,7,26), (0,2,18,20), (0,0,0,27),
  (0,0,1,27), (0,1,1,27), (1,1,1,27), (0,0,2,27), (0,1,2,27), (1,1,2,27), (0,4,12,24), (0,2,2,27), (0,0,3,27), (0,1,3,27),
  (0,0,8,26), (0,1,8,26), (0,2,3,27), (1,2,3,27), (0,2,8,26), (0,0,4,27), (0,0,11,25), (0,1,11,25), (0,6,6,26), (0,2,4,27),
  (0,2,11,25), (1,2,11,25), (2,2,11,25), (0,8,8,25), (0,0,5,27), (0,1,5,27), (0,4,8,26), (0,0,9,26), (0,1,9,26), (1,1,9,26),
  (0,6,18,20), (0,0,19,20), (0,1,19,20), (0,3,5,27), (1,3,5,27), (0,0,6,27), (0,1,6,27), (1,1,6,27), (0,16,16,16), (0,0,12,25),
  (0,1,12,25), (0,5,11,25), (0,0,14,24), (0,0,17,22), (0,1,17,22), (1,1,17,22), (0,0,10,26), (0,1,10,26), (0,0,7,27), (0,1,7,27),
  (0,2,10,26), (0,3,14,24), (0,2,7,27), (1,2,7,27), (0,0,0,28), (0,0,1,28), (0,1,1,28), (0,3,7,27), (0,0,2,28), (0,1,2,28),
  (0,5,6,27), (1,5,6,27), (0,2,2,28), (0,0,3,28), (0,0,13,25), (0,1,13,25), (1,1,13,25), (0,0,11,26), (0,1,11,26), (1,1,11,26),
  (0,0,4,28), (0,0,15,24), (0,0,19,21), (0,1,19,21), (0,2,4,28), (0,2,15,24), (0,2,19,21), (1,2,19,21), (0,0,18,22), (0,0,5,28),
  (0,0,9,27), (0,1,9,27), (0,2,18,22), (0,2,5,28), (0,2,9,27), (1,2,9,27), (0,4,4,28), (0,3,18,22), (0,0,17,23), (0,1,17,23),
  (0,0,6,28), (0,0,14,25), (0,1,14,25), (1,1,14,25), (0,2,6,28), (0,2,14,25), (0,4,9,27), (0,3,17,23), (1,3,17,23), (0,0,10,27),
  (0,1,10,27), (1,1,10,27), (0,0,16,24), (0,0,7,28), (0,1,7,28), (0,5,9,27), (0,2,16,24), (0,2,7,28), (0,3,10,27), (1,3,10,27),
  (0,8,10,26), (0,0,0,29), (0,0,1,29), (0,1,1,29), (0,6,18,22), (0,0,2,29), (0,1,2,29), (1,1,2,29), (0,0,8,28), (0,1,8,28),
  (0,0,3,29), (0,1,3,29), (0,2,8,28), (0,0,18,23), (0,1,18,23), (1,1,18,23), (0,6,6,28), (0,0,4,29), (0,1,4,29), (0,3,3,29),
  (1,3,3,29), (0,2,4,29), (0,3,18,23), (1,3,18,23), (0,4,8,28), (0,0,9,28), (0,0,5,29), (0,1,5,29), (0,6,16,24), (0,2,9,28),
  (0,2,5,29), (1,2,5,29), (0,0,14,26), (0,0,12,27), (0,1,12,27), (0,3,5,29), (0,2,14,26), (0,0,6,29), (0,1,6,29), (1,1,6,29),
  (2,1,6,29), (0,0,16,25), (0,0,21,21), (0,1,21,21), (0,0,10,28), (0,1,10,28), (0,2,21,21), (1,2,21,21), (0,2,10,28), (0,4,12,27),
  (0,0,7,29), (0,1,7,29), (1,1,7,29), (0,3,10,28), (0,2,7,29), (1,2,7,29), (0,8,16,24), (0,4,16,25), (0,0,13,27), (0,1,13,27),
  (0,0,0,30), (0,0,1,30), (0,1,1,30), (1,1,1,30), (0,0,2,30), (0,0,8,29), (0,1,8,29), (0,3,13,27), (0,2,2,30), (0,0,3,30),
  (0,1,3,30), (1,1,3,30), (0,8,8,28), (0,2,3,30), (0,0,17,25), (0,1,17,25), (0,0,4,30), (0,1,4,30), (0,2,17,25), (1,2,17,25),
  (0,2,4,30), (0,4,8,29), (0,0,9,29), (0,1,9,29), (1,1,9,29), (0,0,5,30), (0,1,5,30), (1,1,5,30), (0,0,12,28), (0,0,20,23),
  (0,1,20,23), (0,3,9,29), (0,0,16,26), (0,1,16,26), (0,3,5,30), (1,3,5,30), (0,0,6,30), (0,0,19,24), (0,1,19,24), (0,5,17,25),
  (0,2,6,30), (0,0,10,29), (0,1,10,29), (1,1,10,29), (0,4,12,28), (0,2,10,29), (0,3,19,24), (0,5,9,29), (0,4,16,26), (0,0,7,30),
  (0,1,7,30), (1,1,7,30), (0,4,6,30), (0,0,13,28), (0,0,15,27), (0,1,15,27), (1,1,15,27), (0,2,13,28), (0,2,15,27), (1,2,15,27),
  (2,2,15,27), (0,0,0,31), (0,0,1,31), (0,1,1,31), (0,0,8,30), (0,0,2,31), (0,1,2,31), (1,1,2,31), (0,0,22,22), (0,1,22,22),
  (0,0,3,31), (0,1,3,31), (0,2,22,22), (0,3,8,30), (0,2,3,31), (1,2,3,31), (0,0,20,24), (0,0,4,31), (0,1,4,31), (0,3,3,31),
  (0,0,14,28), (0,0,9,30), (0,1,9,30), (1,1,9,30), (0,2,14,28), (0,0,12,29), (0,0,5,31), (0,1,5,31), (1,1,5,31), (0,2,12,29),
  (0,2,5,31), (1,2,5,31), (0,4,20,24), (0,4,4,31), (0,3,12,29), (0,3,5,31), (0,4,14,28), (0,0,6,31), (0,1,6,31), (1,1,6,31),
  (0,0,10,30)
]

private def fivePosTable1000 : List (ℕ × ℕ × ℕ × ℕ) := [
  (0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0), (0,0,0,0), (0,1,1,1), (0,0,0,0), (0,0,0,0), (0,1,1,2), (0,0,0,0),
  (0,0,0,0), (0,1,2,2), (0,0,0,0), (0,1,1,3), (0,2,2,2), (0,0,0,0), (0,1,2,3), (1,2,2,2), (0,0,0,0), (0,2,2,3),
  (0,1,1,4), (0,1,3,3), (1,2,2,3), (0,1,2,4), (0,2,3,3), (0,0,0,0), (0,2,2,4), (1,2,3,3), (0,1,3,4), (0,1,1,5),
  (0,0,0,0), (0,2,3,4), (0,1,2,5), (0,0,0,0), (1,2,3,4), (0,1,4,4), (0,3,3,4), (0,1,3,5), (0,2,4,4), (1,3,3,4),
  (0,1,1,6), (1,2,4,4), (0,0,0,0), (0,1,2,6), (0,1,4,5), (0,3,3,5), (0,2,2,6), (0,2,4,5), (0,1,3,6), (1,2,2,6),
  (0,4,4,4), (0,2,3,6), (0,3,4,5), (0,1,1,7), (1,2,3,6), (0,1,4,6), (0,1,2,7), (0,0,0,0), (0,2,4,6), (0,2,2,7),
  (2,3,3,4), (0,1,3,7), (1,2,2,7), (0,3,4,6), (0,1,5,6), (3,1,4,4), (1,3,4,6), (0,2,5,6), (0,1,1,8), (0,3,3,7),
  (0,4,4,6), (0,1,2,8), (0,3,5,6), (1,4,4,6), (0,2,2,8), (0,1,6,6), (0,1,3,8), (0,1,5,7), (0,2,6,6), (0,2,3,8),
  (0,2,5,7), (1,2,6,6), (1,2,3,8), (0,1,4,8), (0,3,3,8), (0,1,1,9), (0,2,4,8), (1,3,3,8), (0,1,2,9), (1,2,4,8),
  (0,4,6,6), (0,2,2,9), (0,1,5,8), (0,1,3,9), (1,2,2,9), (0,2,5,8), (0,2,3,9), (3,2,5,6), (0,4,4,8), (0,5,6,6),
  (0,1,4,9), (0,1,7,7), (1,5,6,6), (0,1,6,8), (0,1,1,10), (3,1,6,6), (0,2,6,8), (0,1,2,10), (0,3,4,9), (0,1,5,9),
  (0,2,2,10), (0,3,6,8), (0,1,3,10), (1,2,2,10), (1,3,6,8), (0,2,3,10), (0,1,7,8), (0,3,5,9), (0,4,6,8), (0,1,4,10),
  (0,1,6,9), (1,4,6,8), (0,2,4,10), (0,2,6,9), (0,3,7,8), (0,1,1,11), (1,2,6,9), (0,3,4,10), (0,1,2,11), (3,5,6,6),
  (1,3,4,10), (0,1,8,8), (2,3,4,9), (0,1,3,11), (0,2,8,8), (0,4,6,9), (0,2,3,11), (1,2,8,8), (0,6,6,8), (0,1,6,10),
  (0,1,4,11), (0,3,3,11), (0,2,6,10), (0,2,4,11), (0,5,6,9), (1,2,6,10), (0,4,8,8), (0,3,6,10), (0,1,1,12), (0,1,5,11),
  (1,3,6,10), (0,1,2,12), (0,1,7,10), (3,2,6,9), (0,2,2,12), (0,2,7,10), (0,1,3,12), (0,3,5,11), (1,2,7,10), (0,2,3,12),
  (0,1,6,11), (3,1,8,8), (1,2,3,12), (0,1,4,12), (0,3,3,12), (0,1,9,9), (0,2,4,12), (0,1,8,10), (0,2,9,9), (1,2,4,12),
  (0,2,8,10), (0,3,4,12), (0,1,5,12), (0,1,1,13), (0,6,6,10), (0,2,5,12), (0,1,2,13), (1,6,6,10), (0,4,4,12), (0,2,2,13),
  (0,3,5,12), (0,1,3,13), (0,4,8,10), (0,1,6,12), (0,1,9,10), (1,4,8,10), (0,2,6,12), (0,2,9,10), (0,1,4,13), (0,3,3,13),
  (1,2,9,10), (0,2,4,13), (0,3,9,10), (3,1,4,12), (0,8,8,8), (0,6,6,11), (0,1,7,12), (0,1,5,13), (0,4,6,12), (0,2,7,12),
  (0,1,1,14), (1,4,6,12), (0,6,8,10), (0,1,2,14), (0,3,7,12), (0,1,9,11), (0,2,2,14), (0,5,6,12), (0,1,3,14), (1,2,2,14),
  (1,5,6,12), (0,1,8,12), (0,4,5,13), (0,3,9,11), (0,2,8,12), (0,1,4,14), (0,3,3,14), (1,2,8,12), (0,2,4,14), (0,3,8,12),
  (0,4,9,11), (0,1,7,13), (1,3,8,12), (0,3,4,14), (0,1,5,14), (3,6,6,11), (0,4,8,12), (0,2,5,14), (0,1,9,12), (0,1,1,15),
  (0,4,4,14), (0,2,9,12), (0,1,2,15), (1,4,4,14), (1,2,9,12), (0,1,6,14), (0,1,8,13), (0,1,3,15), (0,2,6,14), (0,2,8,13),
  (0,2,3,15), (1,2,6,14), (1,2,8,13), (0,3,6,14), (0,1,4,15), (0,1,11,11), (0,6,8,12), (0,1,10,12), (0,1,7,14), (1,6,8,12),
  (0,2,10,12), (0,2,7,14), (0,3,4,15), (0,1,5,15), (1,2,7,14), (0,3,10,12), (0,2,5,15), (3,2,5,14), (1,3,10,12), (0,4,4,15),
  (0,1,1,16), (0,3,5,15), (0,4,10,12), (0,1,2,16), (0,1,6,15), (1,4,10,12), (0,2,2,16), (0,2,6,15), (0,1,3,16), (0,5,11,11),
  (0,6,6,14), (0,2,3,16), (0,1,10,13), (1,6,6,14), (0,8,8,12), (0,1,4,16), (0,3,3,16), (0,1,7,15), (0,2,4,16), (0,4,6,15),
  (0,1,9,14), (1,2,4,16), (0,6,10,12), (0,2,9,14), (0,1,5,16), (0,3,7,15), (1,2,9,14), (0,2,5,16), (0,3,9,14), (3,4,4,15),
  (0,4,4,16), (0,1,12,12), (0,1,8,15), (0,1,1,17), (0,2,12,12), (0,1,6,16), (0,1,2,17), (1,2,12,12), (0,2,6,16), (0,1,10,14),
  (0,3,8,15), (0,1,3,17), (0,2,10,14), (0,3,6,16), (0,2,3,17), (1,2,10,14), (0,4,12,12), (0,3,10,14), (0,1,4,17), (0,1,9,15),
  (0,4,6,16), (0,2,4,17), (0,2,9,15), (1,4,6,16), (0,4,10,14), (0,5,12,12), (0,1,12,13), (0,1,5,17), (1,5,12,12), (0,2,12,13),
  (0,1,11,14), (3,1,12,12), (1,2,12,13), (0,1,8,16), (0,3,12,13), (0,3,5,17), (0,2,8,16), (0,6,8,15), (0,1,1,18), (1,2,8,16),
  (0,6,6,16), (0,1,2,18), (0,4,5,17), (0,5,9,15), (0,2,2,18), (0,4,11,14), (0,1,3,18), (1,2,2,18), (0,4,8,16), (0,2,3,18),
  (0,1,9,16), (0,1,7,17), (1,2,3,18), (0,1,4,18), (0,2,7,17), (3,5,12,12), (0,2,4,18), (0,5,8,16), (0,3,9,16), (0,1,11,15),
  (1,5,8,16), (0,3,4,18), (0,1,5,18), (3,1,8,16), (0,8,12,12), (0,2,5,18), (0,1,8,17), (0,3,11,15), (0,4,4,18), (0,1,10,16),
  (0,3,5,18), (1,4,4,18), (0,2,10,16), (0,1,6,18), (0,3,8,17), (0,1,1,19), (0,2,6,18), (0,3,10,16), (0,1,2,19), (1,2,6,18),
  (1,3,10,16), (0,2,2,19), (0,1,12,15), (0,1,3,19), (0,4,10,16), (0,2,12,15), (0,1,7,18), (1,4,10,16), (0,4,6,18), (0,2,7,18),
  (0,1,4,19), (0,3,3,19), (1,2,7,18), (0,2,4,19), (0,3,7,18), (3,2,5,18), (0,8,8,16), (0,4,12,15), (0,3,4,19), (0,1,5,19),
  (0,10,12,12), (0,1,8,18), (0,1,10,17), (1,10,12,12), (0,2,8,18), (0,1,14,14), (0,5,12,15), (0,1,13,15), (0,2,14,14), (0,3,8,18),
  (0,1,6,19), (1,2,14,14), (1,3,8,18), (0,1,12,16), (0,1,1,20), (0,3,13,15), (0,2,12,16), (0,1,2,20), (0,1,9,18), (1,2,12,16),
  (0,2,2,20), (0,2,9,18), (0,1,3,20), (0,1,7,19), (1,2,9,18), (0,2,3,20), (0,2,7,19), (3,4,12,15), (0,4,12,16), (0,1,4,20),
  (0,3,3,20), (0,3,7,19), (0,2,4,20), (0,4,9,18), (0,1,14,15), (1,2,4,20), (0,6,8,18), (0,1,10,18), (0,1,5,20), (0,9,11,15),
  (0,2,10,18), (0,2,5,20), (0,3,14,15), (1,2,10,18), (0,4,4,20), (0,3,10,18), (0,1,12,17), (0,5,7,19), (0,6,12,16), (0,1,6,20),
  (0,7,10,17), (1,6,12,16), (0,2,6,20), (0,4,5,20), (0,3,12,17), (0,1,1,21), (1,4,5,20), (0,3,6,20), (0,1,2,21), (3,1,4,20),
  (1,3,6,20), (0,2,2,21), (0,1,7,20), (0,1,3,21), (0,4,6,20), (0,1,14,16), (0,2,3,21), (1,4,6,20), (0,2,14,16), (0,6,14,15),
  (0,1,4,21), (0,1,13,17), (0,6,10,18), (0,2,4,21), (0,1,10,19), (1,6,10,18), (0,8,12,16), (0,1,8,20), (0,3,4,21), (0,1,5,21),
  (0,2,8,20), (0,1,12,18), (0,2,5,21), (1,2,8,20), (0,2,12,18), (0,3,8,20), (0,4,13,17), (0,3,5,21), (1,3,8,20), (0,3,12,18),
  (0,1,6,21), (3,2,2,21), (0,4,8,20), (0,2,6,21), (0,1,9,20), (0,1,11,19), (0,4,12,18), (0,2,9,20), (0,1,1,22), (1,4,12,18),
  (0,6,14,16), (0,1,2,22), (0,3,9,20), (0,1,7,21), (0,2,2,22), (0,4,6,21), (0,1,3,22), (1,2,2,22), (1,4,6,21), (0,2,3,22),
  (0,4,11,19), (0,3,7,21), (0,6,8,20), (0,1,4,22), (0,3,3,22), (1,6,8,20), (0,2,4,22), (0,9,10,18), (0,1,8,21), (0,5,11,19),
  (1,9,10,18), (0,2,8,21), (0,1,5,22), (3,2,6,21), (1,2,8,21), (0,1,16,16), (0,3,8,21), (0,1,15,17), (0,2,16,16), (0,6,9,20),
  (0,2,15,17), (1,2,16,16), (1,6,9,20), (0,1,6,22), (0,1,11,20), (0,1,9,21), (0,2,6,22), (0,2,11,20), (0,2,9,21), (1,2,6,22),
  (0,4,16,16), (0,3,6,22), (0,3,11,20), (0,1,1,23), (0,8,12,18), (0,9,14,16), (0,1,2,23), (1,8,12,18), (0,4,6,22), (0,2,2,23),
  (0,4,9,21), (0,1,3,23), (1,2,2,23), (0,6,8,21), (0,1,10,21), (3,1,16,16), (0,12,12,16), (0,1,12,20), (0,1,4,23), (0,3,3,23),
  (0,2,12,20), (0,1,8,22), (0,1,15,18), (1,2,12,20), (0,2,8,22), (0,2,15,18), (0,3,4,23), (0,1,5,23), (0,6,6,22), (0,3,8,22),
  (0,1,14,19), (1,6,6,22), (0,4,12,20), (0,2,14,19), (0,9,9,20), (0,1,11,21), (0,4,8,22), (0,4,15,18), (0,1,6,23), (1,4,8,22),
  (0,10,12,18), (0,2,6,23), (0,1,13,20), (0,3,11,21), (1,2,6,23), (0,2,13,20), (0,3,6,23), (3,1,12,20), (0,8,16,16), (0,6,10,21),
  (0,1,1,24), (0,1,7,23), (0,6,12,20), (0,1,2,24), (0,2,7,23), (1,6,12,20), (0,2,2,24), (0,1,10,22), (0,1,3,24), (0,1,15,19),
  (0,2,10,22), (0,2,3,24), (0,2,15,19), (1,2,10,22), (1,2,3,24), (0,1,4,24), (0,1,8,23), (0,3,15,19), (0,2,4,24), (0,1,14,20),
  (0,6,11,21), (1,2,4,24), (0,2,14,20), (0,3,4,24), (0,1,5,24), (0,5,7,23), (1,3,4,24), (0,2,5,24), (0,1,11,22), (3,6,10,21),
  (0,4,4,24), (0,2,11,22), (0,3,5,24), (0,1,9,23), (0,4,14,20), (0,1,6,24), (0,1,17,18), (1,4,14,20), (0,2,6,24), (0,2,17,18),
  (0,1,16,19), (0,3,9,23), (0,6,10,22), (0,2,16,19), (0,3,17,18), (1,6,10,22), (1,2,16,19), (0,9,12,20), (0,1,7,24), (0,1,1,25),
  (0,4,6,24), (0,1,12,22), (0,1,2,25), (1,4,6,24), (0,2,12,22), (0,2,2,25), (0,3,7,24), (0,1,3,25), (1,2,2,25), (0,3,12,22),
  (0,1,14,21), (3,2,11,22), (1,3,12,22), (0,1,8,24), (0,1,4,25), (0,3,3,25), (0,2,8,24), (0,2,4,25), (0,3,14,21), (1,2,8,24),
  (0,6,6,24), (0,1,18,18), (0,3,4,25), (0,1,5,25), (0,2,18,18), (0,4,14,21), (0,1,13,22), (1,2,18,18), (0,4,8,24), (0,1,16,20),
  (0,1,9,24), (0,3,5,25), (0,2,16,20), (0,2,9,24), (0,1,6,25), (1,2,16,20), (0,4,18,18), (0,2,6,25), (0,3,9,24), (0,1,15,21),
  (1,2,6,25), (0,4,13,22), (0,2,15,21), (3,1,8,24), (0,4,16,20), (0,4,9,24), (0,1,12,23), (0,1,7,25), (0,6,8,24), (0,1,10,24),
  (0,1,1,26), (1,6,8,24), (0,2,10,24), (0,1,2,26), (0,3,12,23), (0,3,7,25), (0,2,2,26), (0,3,10,24), (0,1,3,26), (1,2,2,26),
  (0,12,12,20), (0,2,3,26), (0,1,8,25), (0,5,15,21), (0,4,10,24), (0,1,4,26), (0,3,3,26), (1,4,10,24), (0,2,4,26), (0,6,6,25),
  (0,1,11,24), (0,1,13,23), (1,6,6,25), (0,2,11,24), (0,1,5,26), (3,4,9,24), (0,8,8,24), (0,2,5,26), (0,3,11,24), (0,1,9,25),
  (0,4,4,26), (0,6,12,23), (0,1,15,22), (1,4,4,26), (0,6,10,24), (0,1,6,26), (0,4,13,23), (0,3,9,25), (0,2,6,26), (0,4,5,26),
  (0,3,15,22), (1,2,6,26), (0,8,16,20), (0,1,12,24), (0,4,9,25), (0,1,19,19), (0,2,12,24), (0,1,18,20), (0,1,7,26), (1,2,12,24),
  (0,2,18,20), (0,2,7,26), (0,8,15,21), (0,1,1,27), (1,2,7,26), (0,3,18,20), (0,1,2,27), (3,2,5,26), (0,4,12,24), (0,2,2,27),
  (0,4,19,19), (0,1,3,27), (0,4,18,20), (0,1,8,26), (0,2,3,27), (1,4,18,20), (0,2,8,26), (0,5,12,24), (0,1,4,27), (0,1,11,25),
  (0,6,6,26), (0,2,4,27), (0,2,11,25), (1,6,6,26), (1,2,4,27), (0,8,8,25), (0,3,4,27), (0,1,5,27), (0,4,8,26), (0,9,10,24),
  (0,1,9,26), (1,4,8,26), (0,6,18,20), (0,2,9,26), (0,1,19,20), (0,3,5,27), (1,2,9,26), (0,2,19,20), (0,1,6,27), (3,2,2,27),
  (0,16,16,16), (0,2,6,27), (0,1,12,25), (0,5,11,25), (0,12,12,22), (0,1,14,24), (0,1,17,22), (1,12,12,22), (0,2,14,24), (0,1,10,26),
  (0,3,12,25), (0,1,7,27), (0,2,10,26), (0,3,14,24), (0,2,7,27), (1,2,10,26), (0,8,12,24), (0,3,10,26), (0,1,1,28), (0,3,7,27),
  (0,4,14,24), (0,1,2,28), (0,5,6,27), (1,4,14,24), (0,2,2,28), (0,6,9,26), (0,1,3,28), (0,1,13,25), (1,6,9,26), (0,2,3,28),
  (0,1,11,26), (3,2,6,27), (0,12,16,20), (0,1,4,28), (0,1,15,24), (0,1,19,21), (0,2,4,28), (0,2,15,24), (0,2,19,21), (1,2,4,28),
  (0,6,14,24), (0,1,18,22), (0,1,5,28), (0,1,9,27), (0,2,18,22), (0,2,5,28), (0,2,9,27), (1,2,18,22), (0,4,4,28), (0,3,18,22),
  (0,3,5,28), (0,1,17,23), (0,10,12,24), (0,1,6,28), (0,1,14,25), (1,10,12,24), (0,2,6,28), (0,2,14,25), (0,4,9,27), (0,3,17,23),
  (1,2,14,25), (0,3,6,28), (0,1,10,27), (3,1,4,28), (1,3,6,28), (0,1,16,24), (0,1,7,28), (0,5,9,27), (0,2,16,24), (0,2,7,28),
  (0,3,10,27), (1,2,16,24), (0,8,10,26), (0,3,16,24), (0,1,20,21), (0,1,1,29), (0,6,18,22), (0,2,20,21), (0,1,2,29), (1,6,18,22),
  (0,4,16,24), (0,1,8,28), (0,3,20,21), (0,1,3,29), (0,2,8,28), (0,9,14,24), (0,1,18,23), (1,2,8,28), (0,6,6,28), (0,2,18,23),
  (0,1,4,29), (0,3,3,29), (1,2,18,23), (0,2,4,29), (0,3,18,23), (3,1,16,24), (0,4,8,28), (0,6,10,27), (0,1,9,28), (0,1,5,29),
  (0,6,16,24), (0,2,9,28), (0,2,5,29), (1,6,16,24), (0,8,18,22), (0,1,14,26), (0,1,12,27), (0,3,5,29), (0,2,14,26), (0,2,12,27),
  (0,1,6,29), (1,2,14,26), (1,2,12,27), (0,2,6,29), (0,1,16,25), (0,1,21,21), (0,6,8,28), (0,1,10,28), (0,2,21,21), (1,6,8,28),
  (0,2,10,28), (0,4,12,27), (0,3,16,25), (0,1,7,29), (1,4,12,27), (0,3,10,28), (0,2,7,29), (3,6,10,27), (0,8,16,24), (0,4,16,25),
  (0,4,21,21), (0,1,13,27), (0,4,10,28), (0,1,18,24), (0,1,1,30), (1,4,10,28), (0,2,18,24), (0,1,2,30), (0,1,8,29), (0,3,13,27),
  (0,2,2,30), (0,2,8,29), (0,1,3,30), (1,2,2,30), (0,8,8,28), (0,2,3,30), (0,3,8,29), (0,1,17,25), (0,4,18,24), (0,1,4,30),
  (0,2,17,25), (1,4,18,24), (0,2,4,30), (0,4,8,29), (0,7,12,27), (0,1,9,29), (1,4,8,29), (0,3,4,30), (0,1,5,30), (3,4,16,25),
  (1,3,4,30), (0,1,12,28), (0,1,20,23), (0,3,9,29), (0,2,12,28), (0,1,16,26), (0,3,5,30), (1,2,12,28), (0,2,16,26), (0,1,6,30),
  (0,1,19,24), (0,5,17,25), (0,2,6,30), (0,2,19,24), (0,1,10,29), (1,2,6,30), (0,4,12,28), (0,2,10,29), (0,3,19,24), (0,5,9,29),
  (0,4,16,26), (0,7,18,24), (0,1,7,30), (1,4,16,26), (0,4,6,30), (0,2,7,30), (0,1,13,28), (0,1,15,27), (1,2,7,30), (0,2,13,28),
  (0,2,15,27), (3,1,12,28), (1,2,13,28), (0,5,6,30), (0,3,13,28), (0,1,1,31), (0,6,12,28), (0,1,8,30), (0,1,2,31), (1,6,12,28),
  (0,2,8,30), (0,1,22,22), (0,4,15,27), (0,1,3,31), (0,2,22,22), (0,3,8,30), (0,2,3,31), (1,2,22,22), (0,12,16,24), (0,1,20,24),
  (0,1,4,31), (0,3,3,31), (0,2,20,24), (0,1,14,28), (0,1,9,30), (1,2,20,24), (0,2,14,28), (0,2,9,30), (0,1,12,29), (0,1,5,31),
  (1,2,9,30), (0,2,12,29), (0,2,5,31), (3,5,6,30), (0,4,20,24), (0,4,4,31), (0,3,12,29), (0,3,5,31), (0,4,14,28), (0,4,9,30),
  (0,1,6,31)
]

private def verifyThreeSqShiftEntry (m : ℕ) (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  match w with
  | (s, z, u, v) =>
      decide (s ≤ 2) &&
      decide (16 ∣ m ∨ s ≤ 1) &&
      decide (s + z ^ 2 + u ^ 2 + v ^ 2 = m)

private def verifyThreeSqShiftList : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | 0, _, _ => true
  | k + 1, m, w :: rest => verifyThreeSqShiftEntry m w && verifyThreeSqShiftList k (m + 1) rest
  | _ + 1, _, [] => false

set_option maxRecDepth 8192 in
private lemma threeSqShiftTable1000_ok :
    verifyThreeSqShiftList 1001 0 threeSqShiftTable1000 = true := by
  decide

private lemma lookup_threeSqShift :
    ∀ (k m0 : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)),
      verifyThreeSqShiftList k m0 L = true →
      ∀ m : ℕ, m0 ≤ m → m < m0 + k →
        ∃ s z u v : ℕ, s ≤ 2 ∧ (16 ∣ m ∨ s ≤ 1) ∧ s + z ^ 2 + u ^ 2 + v ^ 2 = m
  | 0, _, _, _, _, hlo, hhi => by omega
  | _ + 1, _, [], h, _, _, _ => by simp [verifyThreeSqShiftList] at h
  | k + 1, m0, (s, z, u, v) :: rest, h, m, hlo, hhi => by
      unfold verifyThreeSqShiftList at h
      rw [Bool.and_eq_true] at h
      by_cases heq : m = m0
      · subst heq
        rcases h with ⟨he, _⟩
        unfold verifyThreeSqShiftEntry at he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he
        exact ⟨s, z, u, v, he.1.1, he.1.2, he.2⟩
      · exact lookup_threeSqShift k (m0 + 1) rest h.2 m (by omega) (by omega)

private def f4ShiftVal : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | 1 => (1, 2)
  | 2 => (1, 5)
  | _ => (4, 4)

private def verifyFivePosEntry (m : ℕ) (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (m ∈ E5_plus) ||
  match w with
  | (idx, z, u, v) =>
      let xy := f4ShiftVal idx
      decide (idx < 4 ∧ 1 ≤ z ∧ 1 ≤ u ∧ 1 ≤ v) &&
      decide (xy.1 ^ 2 + xy.2 ^ 2 + z ^ 2 + u ^ 2 + v ^ 2 = m)

private def verifyFivePosList : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | 0, _, _ => true
  | k + 1, m, w :: rest => verifyFivePosEntry m w && verifyFivePosList k (m + 1) rest
  | _ + 1, _, [] => false

set_option maxRecDepth 8192 in
private lemma fivePosTable1000_ok :
    verifyFivePosList 1001 0 fivePosTable1000 = true := by
  decide

private lemma isSun24FivePosRep_of_verifyFivePosEntry {m : ℕ} {w : ℕ × ℕ × ℕ × ℕ}
    (hnot : m ∉ E5_plus) (h : verifyFivePosEntry m w = true) :
    IsSun24FivePosRep m := by
  rcases w with ⟨idx, z, u, v⟩
  unfold verifyFivePosEntry at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with hmem | ⟨⟨hidx, hz1, hu1, hv1⟩, hsum⟩
  · exact absurd hmem hnot
  · have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · dsimp [f4ShiftVal] at hsum
      exact ⟨1, 1, z, u, v, le_rfl, le_rfl, hz1, hu1, hv1, ⟨1, rfl⟩, ⟨5, by norm_num⟩, hsum⟩
    · dsimp [f4ShiftVal] at hsum
      exact ⟨1, 2, z, u, v, le_rfl, by decide, hz1, hu1, hv1, ⟨1, rfl⟩, ⟨7, by norm_num⟩, hsum⟩
    · dsimp [f4ShiftVal] at hsum
      exact ⟨1, 5, z, u, v, le_rfl, by decide, hz1, hu1, hv1, ⟨1, rfl⟩, ⟨11, by norm_num⟩, hsum⟩
    · dsimp [f4ShiftVal] at hsum
      exact ⟨4, 4, z, u, v, by decide, by decide, hz1, hu1, hv1, ⟨2, by norm_num⟩, ⟨10, by norm_num⟩, hsum⟩

private lemma lookup_fivePos :
    ∀ (k m0 : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)),
      verifyFivePosList k m0 L = true →
      ∀ m : ℕ, m0 ≤ m → m < m0 + k → m ∉ E5_plus → IsSun24FivePosRep m
  | 0, _, _, _, _, hlo, hhi, _ => by omega
  | _ + 1, _, [], h, _, _, _, _ => by simp [verifyFivePosList] at h
  | k + 1, m0, w :: rest, h, m, hlo, hhi, hnot => by
      unfold verifyFivePosList at h
      rw [Bool.and_eq_true] at h
      by_cases heq : m = m0
      · subst heq
        exact isSun24FivePosRep_of_verifyFivePosEntry hnot h.1
      · exact lookup_fivePos k (m0 + 1) rest h.2 m (by omega) (by omega) hnot

/-- **Unconditional verification up to `n ≤ 1000` of Theorem 3.3(ii)**:
For every `n ≤ 1000`, `IsSun24FivePosRep n ↔ n ∉ E5_plus` (`0` hypotheses). -/
theorem isSun24FivePosRep_iff_le_1000 {n : ℕ} (hn : n ≤ 1000) :
    IsSun24FivePosRep n ↔ n ∉ E5_plus := by
  constructor
  · intro h hmem
    exact not_isSun24FivePosRep_of_mem_E5_plus n hmem h
  · intro hnot
    exact lookup_fivePos 1001 0 fivePosTable1000 fivePosTable1000_ok n (by omega) (by omega) hnot

/-- **Unconditional verification up to `n ≤ 1000` of Theorem 3.3(i)**:
Every `n ≤ 1000` admits a restricted five-square representation with `(x, y) ∈ {(0,0),(1,0),(1,1)}`. -/
theorem isSun24FiveRepRestricted_le_1000 {n : ℕ} (hn : n ≤ 1000) :
    IsSun24FiveRepRestricted n := by
  obtain ⟨s, z, w, v, hs2, _, hsum⟩ :=
    lookup_threeSqShift 1001 0 threeSqShiftTable1000 threeSqShiftTable1000_ok n (by omega) (by omega)
  have hsc : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hsc with rfl | rfl | rfl
  · exact ⟨0, 0, z, w, v, Or.inl ⟨rfl, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩, by omega⟩
  · exact ⟨1, 0, z, w, v, Or.inr (Or.inl ⟨rfl, rfl⟩), ⟨1, rfl⟩, ⟨1, rfl⟩, by omega⟩
  · exact ⟨1, 1, z, w, v, Or.inr (Or.inr ⟨rfl, rfl⟩), ⟨1, rfl⟩, ⟨5, by norm_num⟩, by omega⟩

/-- **Unconditional verification up to `n ≤ 1000` of Theorem 3.4 (`thm:onecond`)**:
Every `n ≤ 1000` is `x^2 + y^2 + z^2 + w^2` with `x ∈ {0} ∪ {4^j}` (and `x ∈ {0, 1}` if `16 ∤ n`). -/
theorem isOneCondRep_le_1000 {n : ℕ} (hn : n ≤ 1000) :
    IsOneCondRep n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨0, 0, 0, 0, Or.inl rfl, fun _ => Or.inl rfl, ⟨0, rfl⟩, by norm_num⟩
    · by_cases h16 : 16 ∣ n
      · rcases h16 with ⟨m, rfl⟩
        obtain ⟨x, y, z, w, hx_form, _, ⟨a, rfl⟩, hsum⟩ := ih m (by omega) (by omega)
        refine ⟨4 * (a * a), 4 * y, 4 * z, 4 * w, ?_, ?_, ⟨2 * a, by ring⟩, ?_⟩
        · rcases hx_form with h0 | ⟨j, hj⟩
          · left; omega
          · right; exact ⟨j + 1, by rw [hj, pow_succ']⟩
        · intro hnot16
          exact absurd ⟨m, rfl⟩ hnot16
        · linarith [show (4 * (a * a)) ^ 2 + (4 * y) ^ 2 + (4 * z) ^ 2 + (4 * w) ^ 2 =
            16 * ((a * a) ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) by ring]
      · obtain ⟨s, y, z, w, _, hs16, hsum⟩ :=
          lookup_threeSqShift 1001 0 threeSqShiftTable1000 threeSqShiftTable1000_ok n (by omega) (by omega)
        have hs1 : s ≤ 1 := hs16.resolve_left h16
        have hsc : s = 0 ∨ s = 1 := by omega
        rcases hsc with rfl | rfl
        · exact ⟨0, y, z, w, Or.inl rfl, fun _ => Or.inl rfl, ⟨0, rfl⟩, by omega⟩
        · exact ⟨1, y, z, w, Or.inr ⟨0, rfl⟩, fun _ => Or.inr rfl, ⟨1, rfl⟩, by omega⟩

/-! ## Complete All-`n` Reductions of Theorems 3.3(i), 3.3(ii), and 3.4 to Legendre's 3-Squares -/

private lemma not_obstruction_of_mod_eight {m : ℕ}
    (h : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) :
    ¬ IsLegendreObstruction m := by
  rintro ⟨a, b, rfl⟩
  rcases a with _ | _ | a
  · omega
  · omega
  · have hmul : 4 ^ (a + 2) * (8 * b + 7) = 16 * (4 ^ a * (8 * b + 7)) := by
      rw [pow_succ', pow_succ']
      ring
    rw [hmul] at h
    omega

private lemma not_obstruction_of_four_mul_mod_eight {m0 : ℕ}
    (h : m0 % 8 = 3 ∨ m0 % 8 = 6) :
    ¬ IsLegendreObstruction m0 :=
  not_obstruction_of_mod_eight (by omega)

/-- **Theorem 1.2(iii) / Theorem 3.3(i) (`thm:five`(i), All-`n` Five-Square Theorem)**:
Given `LegendreThreeSquareProp`, every `n ∈ ℕ` is `x^2 + y^2 + z^2 + w^2 + v^2` with
`x` and `x + 24 y` squares and `(x, y) ∈ {(0, 0), (1, 0), (1, 1)}`. -/
theorem thm_five_i_of_legendre (hLeg : LegendreThreeSquareProp) (n : ℕ) :
    IsSun24FiveRepRestricted n := by
  by_cases hB : IsLegendreObstruction n
  · rcases hB with ⟨a, b, rfl⟩
    rcases a with _ | _ | a
    · have h1 : ¬ IsLegendreObstruction (4 ^ 0 * (8 * b + 7) - 1) :=
        not_obstruction_of_mod_eight (by omega)
      obtain ⟨z, w, v, hsum⟩ := hLeg _ h1
      exact ⟨1, 0, z, w, v, Or.inr (Or.inl ⟨rfl, rfl⟩), ⟨1, rfl⟩, ⟨1, rfl⟩, by omega⟩
    · have h1 : ¬ IsLegendreObstruction (4 ^ 1 * (8 * b + 7) - 1) :=
        not_obstruction_of_mod_eight (by omega)
      obtain ⟨z, w, v, hsum⟩ := hLeg _ h1
      exact ⟨1, 0, z, w, v, Or.inr (Or.inl ⟨rfl, rfl⟩), ⟨1, rfl⟩, ⟨1, rfl⟩, by omega⟩
    · set t := 4 ^ a * (8 * b + 7)
      have ht_pos : 1 ≤ t := by
        unfold t
        have : 1 ≤ 4 ^ a := Nat.one_le_pow _ _ (by decide)
        nlinarith
      have h16t : 4 ^ (a + 2) * (8 * b + 7) = 16 * t := by
        unfold t; rw [pow_succ', pow_succ']; ring
      have h2 : ¬ IsLegendreObstruction (16 * t - 2) := by
        rintro ⟨k, l, hkl⟩
        rcases k with _ | k
        · omega
        · have hk4 : 4 ^ (k + 1) * (8 * l + 7) = 4 * (4 ^ k * (8 * l + 7)) := by
            rw [pow_succ']; ring
          rw [hk4] at hkl
          omega
      obtain ⟨z, w, v, hsum⟩ := hLeg (16 * t - 2) h2
      rw [h16t]
      exact ⟨1, 1, z, w, v, Or.inr (Or.inr ⟨rfl, rfl⟩), ⟨1, rfl⟩, ⟨5, by norm_num⟩, by omega⟩
  · obtain ⟨z, w, v, hsum⟩ := hLeg n hB
    exact ⟨0, 0, z, w, v, Or.inl ⟨rfl, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩, by omega⟩

/-- **Theorem 3.3(ii) (`thm:five`(ii), All-`n` Strictly Positive Five-Square Classification)**:
Given `LegendreThreeSquareProp`, `IsSun24FivePosRep n ↔ n ∉ E5_plus` for **all** `n ∈ ℕ`
(using the 8-element shift set `F_8` with `s ∈ {2, 5, 26, 32, 145, 260, 405, 641}` for `n > 641`
and `isSun24FivePosRep_iff_le_1000` on `n ≤ 641`). -/
theorem thm_five_ii_of_legendre (hLeg : LegendreThreeSquareProp) (n : ℕ) :
    IsSun24FivePosRep n ↔ n ∉ E5_plus := by
  by_cases hn_le : n ≤ 641
  · exact isSun24FivePosRep_iff_le_1000 (by omega)
  · have hn_not_mem : n ∉ E5_plus := by
      intro hmem
      have hmax : ∀ e ∈ E5_plus, e ≤ 57 := by decide
      have := hmax n hmem
      omega
    refine ⟨fun _ => hn_not_mem, fun _ => ?_⟩
    have hgt : 641 < n := by omega
    have helper : ∀ (x y b : ℕ), 1 ≤ x → 1 ≤ y → IsSquare x → x + 24 * y = b * b →
        x ^ 2 + y ^ 2 < n →
        ((n - (x ^ 2 + y ^ 2)) % 8 = 3 ∨ (n - (x ^ 2 + y ^ 2)) % 8 = 6 ∨
          (4 ∣ (n - (x ^ 2 + y ^ 2)) ∧
            (((n - (x ^ 2 + y ^ 2)) / 4) % 8 = 3 ∨ ((n - (x ^ 2 + y ^ 2)) / 4) % 8 = 6))) →
        IsSun24FivePosRep n := by
      intro x y b hx1 hy1 hxsq hb hlt hmod
      rcases hmod with h3 | h6 | ⟨h4, hdiv_mod⟩
      · obtain ⟨z, w, v, hz1, hw1, hv1, h3s⟩ :=
          sum_three_pos_of_four_pow_mul_mod_eight 0 (Or.inl h3)
            (hLeg _ (not_obstruction_of_four_mul_mod_eight (Or.inl h3)))
        simp only [pow_zero, one_mul] at h3s
        exact ⟨x, y, z, w, v, hx1, hy1, hz1, hw1, hv1, hxsq, ⟨b, hb⟩, by omega⟩
      · obtain ⟨z, w, v, hz1, hw1, hv1, h3s⟩ :=
          sum_three_pos_of_four_pow_mul_mod_eight 0 (Or.inr h6)
            (hLeg _ (not_obstruction_of_four_mul_mod_eight (Or.inr h6)))
        simp only [pow_zero, one_mul] at h3s
        exact ⟨x, y, z, w, v, hx1, hy1, hz1, hw1, hv1, hxsq, ⟨b, hb⟩, by omega⟩
      · set m0 := (n - (x ^ 2 + y ^ 2)) / 4
        have hm0_eq : 4 ^ 1 * m0 = n - (x ^ 2 + y ^ 2) := by simpa [m0] using Nat.mul_div_cancel' h4
        obtain ⟨z, w, v, hz1, hw1, hv1, h3s⟩ :=
          sum_three_pos_of_four_pow_mul_mod_eight 1 hdiv_mod
            (hLeg m0 (not_obstruction_of_four_mul_mod_eight hdiv_mod))
        rw [hm0_eq] at h3s
        exact ⟨x, y, z, w, v, hx1, hy1, hz1, hw1, hv1, hxsq, ⟨b, hb⟩, by omega⟩
    have hcases32 :
        (n % 8 = 0 ∨ n % 8 = 5) ∨
        (n % 8 = 2) ∨
        (n % 8 = 3 ∨ n % 32 = 17) ∨
        (n % 8 = 4 ∨ n % 8 = 7 ∨ n % 32 = 9) ∨
        (n % 8 = 6) ∨
        (n % 32 = 1) ∨
        (n % 32 = 25) := by
      omega
    rcases hcases32 with c2 | c260 | c5 | c145 | c32 | c405 | c641
    · exact helper 1 1 5 le_rfl le_rfl ⟨1, rfl⟩ (by norm_num) (by omega) (by omega)
    · exact helper 16 2 8 (by decide) (by decide) ⟨4, by norm_num⟩ (by norm_num) (by omega) (by omega)
    · exact helper 1 2 7 le_rfl (by decide) ⟨1, rfl⟩ (by norm_num) (by omega) (by omega)
    · exact helper 1 12 17 le_rfl (by decide) ⟨1, rfl⟩ (by norm_num) (by omega) (by omega)
    · exact helper 4 4 10 (by decide) (by decide) ⟨2, by norm_num⟩ (by norm_num) (by omega) (by omega)
    · exact helper 9 18 21 (by decide) (by decide) ⟨3, by norm_num⟩ (by norm_num) (by omega) (by omega)
    · exact helper 25 4 11 (by decide) (by decide) ⟨5, by norm_num⟩ (by norm_num) (by omega) (by omega)

/-- **Theorem 1.2(iv) / Theorem 3.4 (`thm:onecond`, All-`n` Single-Condition Theorem)**:
Given `LegendreThreeSquareProp`, every `n ∈ ℕ` is `x^2 + y^2 + z^2 + w^2` with
`x ∈ {0} ∪ {4^j : j ≥ 0}` (and `x ∈ {0, 1}` when `16 ∤ n`). -/
theorem thm_onecond_of_legendre (hLeg : LegendreThreeSquareProp) (n : ℕ) :
    IsOneCondRep n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨0, 0, 0, 0, Or.inl rfl, fun _ => Or.inl rfl, ⟨0, rfl⟩, by norm_num⟩
    · by_cases h16 : 16 ∣ n
      · rcases h16 with ⟨m, rfl⟩
        obtain ⟨x, y, z, w, hx_form, _, ⟨a, rfl⟩, hsum⟩ := ih m (by omega)
        refine ⟨4 * (a * a), 4 * y, 4 * z, 4 * w, ?_, fun h => absurd ⟨m, rfl⟩ h,
          ⟨2 * a, by ring⟩, ?_⟩
        · rcases hx_form with h0 | ⟨j, hj⟩
          · left; omega
          · right; exact ⟨j + 1, by rw [hj, pow_succ']⟩
        · linarith [show (4 * (a * a)) ^ 2 + (4 * y) ^ 2 + (4 * z) ^ 2 + (4 * w) ^ 2 =
            16 * ((a * a) ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) by ring]
      · by_cases hB : IsLegendreObstruction n
        · rcases hB with ⟨a, b, rfl⟩
          rcases a with _ | _ | a
          · obtain ⟨y, z, w, hsum⟩ := hLeg _ (not_obstruction_of_mod_eight (by omega) :
              ¬ IsLegendreObstruction (4 ^ 0 * (8 * b + 7) - 1))
            exact ⟨1, y, z, w, Or.inr ⟨0, rfl⟩, fun _ => Or.inr rfl, ⟨1, rfl⟩, by omega⟩
          · obtain ⟨y, z, w, hsum⟩ := hLeg _ (not_obstruction_of_mod_eight (by omega) :
              ¬ IsLegendreObstruction (4 ^ 1 * (8 * b + 7) - 1))
            exact ⟨1, y, z, w, Or.inr ⟨0, rfl⟩, fun _ => Or.inr rfl, ⟨1, rfl⟩, by omega⟩
          · exfalso
            refine h16 ⟨4 ^ a * (8 * b + 7), ?_⟩
            rw [pow_succ', pow_succ']
            ring
        · obtain ⟨y, z, w, hsum⟩ := hLeg n hB
          exact ⟨0, y, z, w, Or.inl rfl, fun _ => Or.inl rfl, ⟨0, rfl⟩, by omega⟩

/-! ## Unconditional All-`n` Five-Square & Single-Condition Theorems (Theorems 3.3 & 3.4) -/

/-- **Theorem 1.2(iii) / Theorem 3.3(i) (`thm:five`(i), Unconditional All-`n` Five-Square Theorem)**:
Every `n ∈ ℕ` is `x^2 + y^2 + z^2 + w^2 + v^2` with `x` and `x + 24 y` squares and
`(x, y) ∈ {(0, 0), (1, 0), (1, 1)}` (`0` hypotheses). -/
theorem thm_five_i_unconditional (n : ℕ) : IsSun24FiveRepRestricted n :=
  thm_five_i_of_legendre legendre_three_squares_prop n

/-- **Corollary of Theorem 3.3(i) (`0` hypotheses)**: every `n ∈ ℕ` has a 5-square Sun-24 representation. -/
theorem isSun24FiveRep_all_unconditional (n : ℕ) : IsSun24FiveRep n :=
  isSun24FiveRep_of_restricted (thm_five_i_unconditional n)

/-- **Theorem 3.3(ii) (`thm:five`(ii), Unconditional Strictly Positive Five-Square Classification)**:
For **all** `n ∈ ℕ`, `IsSun24FivePosRep n ↔ n ∉ E5_plus` (`0` hypotheses). -/
theorem thm_five_ii_unconditional (n : ℕ) : IsSun24FivePosRep n ↔ n ∉ E5_plus :=
  thm_five_ii_of_legendre legendre_three_squares_prop n

/-- **Theorem 1.2(iv) / Theorem 3.4 (`thm:onecond`, Unconditional Single-Condition Theorem)**:
Every `n ∈ ℕ` is `x^2 + y^2 + z^2 + w^2` with `x ∈ {0} ∪ {4^j : j ≥ 0}` (and `x ∈ {0, 1}` when
`16 ∤ n`) (`0` hypotheses). -/
theorem thm_onecond_unconditional (n : ℕ) : IsOneCondRep n :=
  thm_onecond_of_legendre legendre_three_squares_prop n

/-! ## Minimal 2-Ray Local Solvability (`{2, 5}` Strictly Positive & `{1, 2}` Non-Negative) -/

/-- Ray `(t, t)` (`s(1, 1) = 1`): `Admissible t t` and `sShift t t = t^4`. -/
theorem sShift_ray_one (t : ℕ) : Admissible t t ∧ sShift t t = t ^ 4 := by
  refine ⟨⟨le_rfl, ⟨0, by simp⟩⟩, ?_⟩
  simp [sShift]

/-- Ray `(t, 5 t)` (`s(1, 5) = 2`): for `t ≥ 1`, `PosAdmissible t (5 * t)` (`x = t^2 ≥ 1`,
`y = t^2 ≥ 1`) and `sShift t (5 * t) = 2 * t^4`. -/
theorem sShift_ray_two_pos {t : ℕ} (ht : 1 ≤ t) :
    PosAdmissible t (5 * t) ∧ sShift t (5 * t) = 2 * t ^ 4 := by
  have hsub : (5 * t) ^ 2 - t ^ 2 = 24 * t ^ 2 := by
    zify [show t ^ 2 ≤ (5 * t) ^ 2 by nlinarith]
    ring
  refine ⟨⟨ht, by omega, ⟨t ^ 2, hsub⟩⟩, ?_⟩
  unfold sShift
  rw [hsub, Nat.mul_div_right (t ^ 2) (by decide : 0 < 24)]
  ring

/-- Ray `(t, 7 t)` (`s(1, 7) = 5`): for `t ≥ 1`, `PosAdmissible t (7 * t)` (`x = t^2 ≥ 1`,
`y = 2 t^2 ≥ 1`) and `sShift t (7 * t) = 5 * t^4`. -/
theorem sShift_ray_five_pos {t : ℕ} (ht : 1 ≤ t) :
    PosAdmissible t (7 * t) ∧ sShift t (7 * t) = 5 * t ^ 4 := by
  have hsub : (7 * t) ^ 2 - t ^ 2 = 24 * (2 * t ^ 2) := by
    zify [show t ^ 2 ≤ (7 * t) ^ 2 by nlinarith]
    ring
  refine ⟨⟨ht, by omega, ⟨2 * t ^ 2, hsub⟩⟩, ?_⟩
  unfold sShift
  rw [hsub, Nat.mul_div_right (2 * t ^ 2) (by decide : 0 < 24)]
  ring

private lemma odd_prime_ray_two_solvable {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (r n : ℕ) :
    ∃ t z w : ℕ, 1 ≤ t ∧
      ((p : ℤ) ^ (r + 1)) ∣ (((2 * t ^ 4 + z ^ 2 + w ^ 2 : ℕ) : ℤ) - (n : ℤ)) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  by_cases hpn : p ∣ n
  · set N : ℕ := n + 2 * p ^ (r + 1)
    have hpow1 : 1 ≤ p ^ (r + 1) := Nat.one_le_pow (r + 1) p hp.pos
    have hN2 : 2 ≤ N := by unfold N; omega
    have hnot_p : ¬ p ∣ (N - 2) := by
      intro hd
      have hN_eq : (N - 2) + 2 = N := by omega
      have hpN : p ∣ N :=
        dvd_add hpn (dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero r)) 2)
      rw [← hN_eq] at hpN
      have hp_two : p ∣ 2 := (Nat.dvd_add_right hd).mp hpN
      have : p ≤ 2 := Nat.le_of_dvd (by decide) hp_two
      omega
    obtain ⟨z, w, q, hq⟩ := odd_prime_pow_unit_sum_two_sq hp hp2 (r + 1) (N - 2) hnot_p
    refine ⟨1, z, w, le_rfl, ⟨q + 2, ?_⟩⟩
    have hN_cast : ((N - 2 : ℕ) : ℤ) = (n : ℤ) + 2 * (p : ℤ) ^ (r + 1) - 2 := by
      rw [Nat.cast_sub hN2]
      unfold N
      push_cast
      ring
    rw [hN_cast] at hq
    push_cast at hq ⊢
    linarith
  · set N : ℕ := n + 2 * p ^ 4 * p ^ (r + 1)
    have hpow1 : 1 ≤ p ^ (r + 1) := Nat.one_le_pow (r + 1) p hp.pos
    have hle : 2 * p ^ 4 ≤ N := by
      have hmul : 2 * p ^ 4 ≤ 2 * p ^ 4 * p ^ (r + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      unfold N; omega
    have hnot_p : ¬ p ∣ (N - 2 * p ^ 4) := by
      intro hd
      have hN_eq : (N - 2 * p ^ 4) + 2 * p ^ 4 = N := by omega
      have hp2p4 : p ∣ 2 * p ^ 4 := ⟨2 * p ^ 3, by ring⟩
      have hpN : p ∣ N := hN_eq ▸ dvd_add hd hp2p4
      have hp_shift : p ∣ 2 * p ^ 4 * p ^ (r + 1) := ⟨2 * p ^ 3 * p ^ (r + 1), by ring⟩
      exact hpn ((Nat.dvd_add_left hp_shift).mp hpN)
    obtain ⟨z, w, q, hq⟩ := odd_prime_pow_unit_sum_two_sq hp hp2 (r + 1) (N - 2 * p ^ 4) hnot_p
    refine ⟨p, z, w, hp.pos, ⟨q + 2 * (p : ℤ) ^ 4, ?_⟩⟩
    have hN_cast : ((N - 2 * p ^ 4 : ℕ) : ℤ) =
        (n : ℤ) + 2 * (p : ℤ) ^ 4 * (p : ℤ) ^ (r + 1) - 2 * (p : ℤ) ^ 4 := by
      rw [Nat.cast_sub hle]
      unfold N
      push_cast
      ring
    rw [hN_cast] at hq
    push_cast at hq ⊢
    linarith

/-- **Minimal Strictly Positive 2-Ray Local Solvability (`C_2^+ = {2, 5} = {s(1,5), s(1,7)}`)**:
For every prime `p`, every exponent `r ≥ 0`, and every `n ∈ ℕ` with `16 ∤ n`, there exist
`c ∈ {2, 5}`, `t ≥ 1`, and `z, w ∈ ℕ` such that `c t^4 + z^2 + w^2 ≡ n (mod p^r)`. -/
theorem two_ray_pos_locally_solvable (p r n : ℕ) (hp : p.Prime) (hn16 : ¬ 16 ∣ n) :
    ∃ c ∈ ({2, 5} : Finset ℕ), ∃ t z w : ℕ,
      1 ≤ t ∧ (c * t ^ 4 + z ^ 2 + w ^ 2) % (p ^ r) = n % (p ^ r) := by
  rcases r with _ | r
  · exact ⟨2, by decide, 1, 0, 0, le_rfl, by simp [Nat.mod_one]⟩
  have : NeZero (p ^ (r + 1)) := ⟨pow_ne_zero (r + 1) hp.ne_zero⟩
  suffices hdiv : ∃ c ∈ ({2, 5} : Finset ℕ), ∃ t z w : ℕ,
      1 ≤ t ∧ ((p : ℤ) ^ (r + 1)) ∣ (((c * t ^ 4 + z ^ 2 + w ^ 2 : ℕ) : ℤ) - (n : ℤ)) by
    rcases hdiv with ⟨c, hc, t, z, w, ht1, hd⟩
    refine ⟨c, hc, t, z, w, ht1, (ZMod.natCast_eq_natCast_iff' _ _ (p ^ (r + 1))).mp ?_⟩
    have hd_cast : (((p ^ (r + 1) : ℕ) : ℤ)) ∣
        (((c * t ^ 4 + z ^ 2 + w ^ 2 : ℕ) : ℤ) - (n : ℤ)) := by simpa using hd
    have hz := ((ZMod.intCast_eq_intCast_iff_dvd_sub (n : ℤ)
      ((c * t ^ 4 + z ^ 2 + w ^ 2 : ℕ) : ℤ) (p ^ (r + 1))).mpr hd_cast).symm
    simpa using hz
  by_cases hp2 : p = 2
  · subst hp2
    set N : ℕ := n + 256 * 2 ^ (r + 1)
    have hN_ge : 256 ≤ N := by
      unfold N; linarith [Nat.one_le_two_pow (n := r + 1)]
    have hN_cong : (2 : ℤ) ^ (r + 1) ∣ ((N : ℤ) - (n : ℤ)) :=
      ⟨256, by unfold N; push_cast; ring⟩
    have hN16 : ¬ 16 ∣ N := fun h => hn16 (by unfold N at h; omega)
    have hcases :
        N % 4 = 1 ∨ N % 4 = 3 ∨ N % 4 = 2 ∨
        N % 8 = 4 ∨ N % 32 = 8 ∨ N % 32 = 24 := by omega
    have hpick : ∃ c ∈ ({2, 5} : Finset ℕ), ∃ t e u : ℕ,
        1 ≤ t ∧ (e = 0 ∨ e = 1 ∨ e = 3) ∧
        c * t ^ 4 + 2 ^ e * u = N ∧ u % 4 = 1 := by
      rcases hcases with c1 | c3 | c2 | c4 | c8 | c24
      · exact ⟨2, by decide, 2, 0, N - 32, by decide, Or.inl rfl, by omega, by omega⟩
      · exact ⟨2, by decide, 1, 0, N - 2, le_rfl, Or.inl rfl, by omega, by omega⟩
      · exact ⟨5, by decide, 1, 0, N - 5, le_rfl, Or.inl rfl, by omega, by omega⟩
      · exact ⟨2, by decide, 1, 1, (N - 2) / 2, le_rfl, Or.inr (Or.inl rfl), by omega, by omega⟩
      · exact ⟨2, by decide, 2, 3, (N - 32) / 8, by decide, Or.inr (Or.inr rfl), by omega, by omega⟩
      · exact ⟨5, by decide, 2, 3, (N - 80) / 8, by decide, Or.inr (Or.inr rfl), by omega, by omega⟩
    rcases hpick with ⟨c, hc, t, e, u, ht1, he_cases, hNu, hu4⟩
    obtain ⟨z, w, hzw⟩ := two_pow_scale_sum_two_sq he_cases hNu hN_cong hu4
    exact ⟨c, hc, t, z, w, ht1, hzw⟩
  · obtain ⟨t, z, w, ht1, hdiv⟩ := odd_prime_ray_two_solvable hp hp2 r n
    exact ⟨2, by decide, t, z, w, ht1, hdiv⟩

/-- **All-`n` Strictly Positive 2-Ray Local Solvability (`{s(t, 5 t), s(t, 7 t)}`)**:
Via `16^k`-scaling `t ↦ 2^k t` (and `t = p^r` at `n = 0`), for **every** `n ∈ ℕ`, every prime `p`,
and every `r ≥ 0`, there exists a strictly positive admissible pair `(a, b)` on one of the two
rays `b = 5 a` (`s = 2 a^4`) or `b = 7 a` (`s = 5 a^4`) and `z, w ∈ ℕ` with
`s(a, b) + z^2 + w^2 ≡ n (mod p^r)`. -/
theorem two_ray_pos_locally_solvable_all (p r n : ℕ) (hp : p.Prime) :
    ∃ a b z w : ℕ,
      PosAdmissible a b ∧ (b = 5 * a ∨ b = 7 * a) ∧
      (sShift a b + z ^ 2 + w ^ 2) % (p ^ r) = n % (p ^ r) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      set t := p ^ r
      have ht1 : 1 ≤ t := Nat.one_le_pow r p hp.pos
      obtain ⟨hadm, hs⟩ := sShift_ray_two_pos ht1
      refine ⟨t, 5 * t, 0, 0, hadm, Or.inl rfl, ?_⟩
      rw [hs]
      have hdvd : t ∣ 2 * t ^ 4 := ⟨2 * t ^ 3, by ring⟩
      simpa using Nat.mod_eq_zero_of_dvd hdvd
    · by_cases h16 : 16 ∣ n
      · rcases h16 with ⟨m, rfl⟩
        obtain ⟨a, b, z, w, hadm, hray, hmod⟩ := ih m (by omega)
        rcases hray with rfl | rfl
        · have ha1 : 1 ≤ 2 * a := by rcases hadm with ⟨ha, _, _⟩; omega
          obtain ⟨hadm2, hs2⟩ := sShift_ray_two_pos ha1
          obtain ⟨_, hs1⟩ := sShift_ray_two_pos hadm.1
          refine ⟨2 * a, 5 * (2 * a), 4 * z, 4 * w, hadm2, Or.inl rfl, ?_⟩
          have hscale : sShift (2 * a) (5 * (2 * a)) + (4 * z) ^ 2 + (4 * w) ^ 2 =
              16 * (sShift a (5 * a) + z ^ 2 + w ^ 2) := by
            rw [hs2, hs1]; ring
          rw [hscale, Nat.mul_mod, hmod, ← Nat.mul_mod]
        · have ha1 : 1 ≤ 2 * a := by rcases hadm with ⟨ha, _, _⟩; omega
          obtain ⟨hadm2, hs2⟩ := sShift_ray_five_pos ha1
          obtain ⟨_, hs1⟩ := sShift_ray_five_pos hadm.1
          refine ⟨2 * a, 7 * (2 * a), 4 * z, 4 * w, hadm2, Or.inr rfl, ?_⟩
          have hscale : sShift (2 * a) (7 * (2 * a)) + (4 * z) ^ 2 + (4 * w) ^ 2 =
              16 * (sShift a (7 * a) + z ^ 2 + w ^ 2) := by
            rw [hs2, hs1]; ring
          rw [hscale, Nat.mul_mod, hmod, ← Nat.mul_mod]
      · obtain ⟨c, hc, t, z, w, ht1, hmod⟩ := two_ray_pos_locally_solvable p r n hp h16
        have hc_cases : c = 2 ∨ c = 5 := by
          simpa using hc
        rcases hc_cases with rfl | rfl
        · obtain ⟨hadm, hs⟩ := sShift_ray_two_pos ht1
          refine ⟨t, 5 * t, z, w, hadm, Or.inl rfl, ?_⟩
          rwa [hs]
        · obtain ⟨hadm, hs⟩ := sShift_ray_five_pos ht1
          refine ⟨t, 7 * t, z, w, hadm, Or.inr rfl, ?_⟩
          rwa [hs]

/-- **Minimal Non-Negative 2-Ray Local Solvability (`C_2 = {1, 2} = {s(1,1), s(1,5)}`)**:
For every prime `p`, every exponent `r ≥ 0`, and every `n ∈ ℕ` with `16 ∤ n`, there exist
`c ∈ {1, 2}`, `t ≥ 1`, and `z, w ∈ ℕ` such that `c t^4 + z^2 + w^2 ≡ n (mod p^r)`. -/
theorem two_ray_nonneg_locally_solvable (p r n : ℕ) (hp : p.Prime) (hn16 : ¬ 16 ∣ n) :
    ∃ c ∈ ({1, 2} : Finset ℕ), ∃ t z w : ℕ,
      1 ≤ t ∧ (c * t ^ 4 + z ^ 2 + w ^ 2) % (p ^ r) = n % (p ^ r) := by
  rcases r with _ | r
  · exact ⟨1, by decide, 1, 0, 0, le_rfl, by simp [Nat.mod_one]⟩
  have : NeZero (p ^ (r + 1)) := ⟨pow_ne_zero (r + 1) hp.ne_zero⟩
  suffices hdiv : ∃ c ∈ ({1, 2} : Finset ℕ), ∃ t z w : ℕ,
      1 ≤ t ∧ ((p : ℤ) ^ (r + 1)) ∣ (((c * t ^ 4 + z ^ 2 + w ^ 2 : ℕ) : ℤ) - (n : ℤ)) by
    rcases hdiv with ⟨c, hc, t, z, w, ht1, hd⟩
    refine ⟨c, hc, t, z, w, ht1, (ZMod.natCast_eq_natCast_iff' _ _ (p ^ (r + 1))).mp ?_⟩
    have hd_cast : (((p ^ (r + 1) : ℕ) : ℤ)) ∣
        (((c * t ^ 4 + z ^ 2 + w ^ 2 : ℕ) : ℤ) - (n : ℤ)) := by simpa using hd
    have hz := ((ZMod.intCast_eq_intCast_iff_dvd_sub (n : ℤ)
      ((c * t ^ 4 + z ^ 2 + w ^ 2 : ℕ) : ℤ) (p ^ (r + 1))).mpr hd_cast).symm
    simpa using hz
  by_cases hp2 : p = 2
  · subst hp2
    set N : ℕ := n + 256 * 2 ^ (r + 1)
    have hN_ge : 256 ≤ N := by
      unfold N; linarith [Nat.one_le_two_pow (n := r + 1)]
    have hN_cong : (2 : ℤ) ^ (r + 1) ∣ ((N : ℤ) - (n : ℤ)) :=
      ⟨256, by unfold N; push_cast; ring⟩
    have hN16 : ¬ 16 ∣ N := fun h => hn16 (by unfold N at h; omega)
    have hcases :
        N % 4 = 1 ∨ N % 4 = 3 ∨ N % 4 = 2 ∨
        N % 8 = 4 ∨ N % 32 = 8 ∨ N % 32 = 24 := by omega
    have hpick : ∃ c ∈ ({1, 2} : Finset ℕ), ∃ t e u : ℕ,
        1 ≤ t ∧ (e = 0 ∨ e = 1 ∨ e = 3) ∧
        c * t ^ 4 + 2 ^ e * u = N ∧ u % 4 = 1 := by
      rcases hcases with c1 | c3 | c2 | c4 | c8 | c24
      · exact ⟨2, by decide, 2, 0, N - 32, by decide, Or.inl rfl, by omega, by omega⟩
      · exact ⟨2, by decide, 1, 0, N - 2, le_rfl, Or.inl rfl, by omega, by omega⟩
      · exact ⟨1, by decide, 1, 0, N - 1, le_rfl, Or.inl rfl, by omega, by omega⟩
      · exact ⟨2, by decide, 1, 1, (N - 2) / 2, le_rfl, Or.inr (Or.inl rfl), by omega, by omega⟩
      · exact ⟨2, by decide, 2, 3, (N - 32) / 8, by decide, Or.inr (Or.inr rfl), by omega, by omega⟩
      · exact ⟨1, by decide, 2, 3, (N - 16) / 8, by decide, Or.inr (Or.inr rfl), by omega, by omega⟩
    rcases hpick with ⟨c, hc, t, e, u, ht1, he_cases, hNu, hu4⟩
    obtain ⟨z, w, hzw⟩ := two_pow_scale_sum_two_sq he_cases hNu hN_cong hu4
    exact ⟨c, hc, t, z, w, ht1, hzw⟩
  · obtain ⟨t, z, w, ht1, hdiv⟩ := odd_prime_ray_two_solvable hp hp2 r n
    exact ⟨2, by decide, t, z, w, ht1, hdiv⟩

end Sun24Conjecture
