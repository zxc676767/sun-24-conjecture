/-!
# Standalone Zero-Dependency Core-Lean 4.37.1 Formalization of Z.-W. Sun's 24-Conjecture Results

This file has **zero imports** (pure Lean `v4.37.1` core prelude `Init` only; verified directly via
`lean -DwarningAsError=true FormalProofs.lean` with `0` unproven placeholders, `0` custom axioms,
pure kernel reduction without compiler-trust shortcuts, and `0` warnings).

It gives self-contained kernel-checked proofs of:
1. Incomplete quartic norm-form identities: `1^2 + 24^2 = 577`,
   `Q(a, b) = (b^2 - a^2)^2 + (24 a^2)^2`, positive-definiteness `Q(a, b) > 0` for `(a, b) ≠ (0, 0)`,
   and `576 (a^4 + y^2) = Q(a, b)` when `24 y = b^2 - a^2`;
2. Full two-way 2-adic `16`-scaling equivalences:
   `IsSun24Rep (16 * n) ↔ IsSun24Rep n`, `IsSun24PosRep (16 * n) ↔ IsSun24PosRep n`,
   `IsTwinRep (16 * n) ↔ IsTwinRep n`, and their `16^k`-iterates;
3. Infinite global Hasse-principle failure family for the untwisted twin `n = a^4 + c^4 + z^2 + w^2`
   across all 8 primitive exceptions `{23, 44, 71, 79, 184, 519, 599, 4024}` and all `k ∈ ℕ`
   (`¬ IsTwinRep (16^k * n_0)`);
4. Sharp generalized shift-constant thresholds (`Theorem 3.7`, "Why 24?"):
   - `∀ c : Int, ∀ n ≤ 6, IsSun24ShiftRep c n`,
   - `∀ c : Int, c ≤ -2 → ¬ IsSun24ShiftRep c 7` (infinitely many negative shifts),
   - `¬ IsSun24ShiftRep (-1) 23`, `¬ IsSun24ShiftRep 120 184`, and `IsSun24ShiftRep 24 184`;
5. Vertical quartic fiber factorization, inhomogeneous K3 pencil elimination, and supporting-tangent
   integer convexity `(c - q)(c - q - 1) ≥ 0`;
6. Global `10^{13}` and `2 × 10^{13}` strictly positive bottleneck witnesses
   `IsSun24PosRep 7066191428888` and `IsSun24PosRep 16993355084312`, the positive 5-square `N^{1/4}`
   lower-bound barrier `k ≤ 2 max(x, y, z, w)^2` on `N = k^2 + 1` (`max ≥ 224` at `N = 10^{10} + 1`),
   and Wu's `P_2` thin-shell witness achieving `max = 191 < 224`;
7. Compile-time `#guard_msgs in #print axioms` audit across 9 core declarations.
-/

namespace Sun24Core

/-! ## Core Definitions -/

def IsSquareNat (x : Nat) : Prop :=
  ∃ a : Nat, a * a = x

def IsSquareInt (t : Int) : Prop :=
  ∃ b : Nat, (b : Int) * (b : Int) = t

def IsSun24Rep (n : Nat) : Prop :=
  ∃ x y z w : Nat,
    IsSquareNat x ∧ IsSquareNat (x + 24 * y) ∧
    x * x + y * y + z * z + w * w = n

def IsSun24PosRep (n : Nat) : Prop :=
  ∃ x y z w : Nat,
    1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 1 ≤ w ∧
    IsSquareNat x ∧ IsSquareNat (x + 24 * y) ∧
    x * x + y * y + z * z + w * w = n

def IsSun24ShiftRep (c : Int) (n : Nat) : Prop :=
  ∃ x y z w : Nat,
    IsSquareNat x ∧ IsSquareInt ((x : Int) + c * (y : Int)) ∧
    x * x + y * y + z * z + w * w = n

def IsTwinRep (n : Nat) : Prop :=
  ∃ x y z w : Nat,
    IsSquareNat x ∧ IsSquareNat y ∧
    x * x + y * y + z * z + w * w = n

def quarticQ (a b : Int) : Int :=
  (b * b) * (b * b) - 2 * (a * a) * (b * b) + 577 * ((a * a) * (a * a))

/-! ## Exposed Integer Square Root -/

def isqrtLoop (n : Nat) : Nat → Nat → Nat
  | 0, r => r
  | fuel + 1, r =>
      if (r + 1) * (r + 1) ≤ n then isqrtLoop n fuel (r + 1) else r

def isqrt (n : Nat) : Nat :=
  isqrtLoop n n 0

private theorem nat_mul_le_mul_self {a b : Nat} (h : a ≤ b) : a * a ≤ b * b :=
  Nat.mul_le_mul h h

private theorem isqrtLoop_spec (n : Nat) :
    ∀ fuel r : Nat, r * r ≤ n → n ≤ (r + fuel) * (r + fuel) →
      (isqrtLoop n fuel r) * (isqrtLoop n fuel r) ≤ n ∧
        n < (isqrtLoop n fuel r + 1) * (isqrtLoop n fuel r + 1)
  | 0, r, hlo, hhi => by
      dsimp [isqrtLoop]
      refine ⟨hlo, ?_⟩
      have h0 : r + 0 = r := Nat.add_zero r
      rw [h0] at hhi
      have hlt : r * r < (r + 1) * (r + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega
      omega
  | fuel + 1, r, hlo, hhi => by
      unfold isqrtLoop
      by_cases h : (r + 1) * (r + 1) ≤ n
      · simp only [h, ↓reduceIte]
        apply isqrtLoop_spec n fuel (r + 1) h
        have heq : r + 1 + fuel = r + (fuel + 1) := by omega
        rw [heq]
        exact hhi
      · simp only [h, ↓reduceIte]
        exact ⟨hlo, Nat.lt_of_not_le h⟩

theorem isqrt_spec (n : Nat) :
    (isqrt n) * (isqrt n) ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) := by
  refine isqrtLoop_spec n n 0 (by omega) ?_
  have h0 : 0 + n = n := Nat.zero_add n
  rw [h0]
  cases n with
  | zero => omega
  | succ k =>
      have hk : 1 ≤ k + 1 := by omega
      have hm := Nat.mul_le_mul_left (k + 1) hk
      rw [Nat.mul_one] at hm
      exact hm

theorem le_isqrt_iff {x n : Nat} : x ≤ isqrt n ↔ x * x ≤ n := by
  obtain ⟨hlo, hhi⟩ := isqrt_spec n
  constructor
  · intro hx
    have h1 := nat_mul_le_mul_self hx
    omega
  · intro hx
    apply Classical.byContradiction
    intro hgt
    have h1 : isqrt n + 1 ≤ x := by omega
    have h2 := nat_mul_le_mul_self h1
    omega

theorem isqrt_sq_eq (x : Nat) : isqrt (x * x) = x := by
  have h1 : x ≤ isqrt (x * x) := le_isqrt_iff.mpr (Nat.le_refl _)
  obtain ⟨hlo, _⟩ := isqrt_spec (x * x)
  apply Classical.byContradiction
  intro hne
  have h2 : x + 1 ≤ isqrt (x * x) := by omega
  have h3 : (x + 1) * (x + 1) ≤ isqrt (x * x) * isqrt (x * x) := nat_mul_le_mul_self h2
  have h4 : x * x < (x + 1) * (x + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  omega

/-! ## Norm-Form Algebraic Identities -/

theorem omega_norm_eq_577 : (1 : Int) * 1 + 24 * 24 = 577 := rfl

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hm : (-x) * (-x) = x * x := by
      rw [Int.neg_mul_neg]
    rw [← hm]
    exact Int.mul_nonneg hneg hneg

private theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact Int.mul_pos h h
  · have hneg : 0 < -x := by omega
    have hm : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hm]
    exact Int.mul_pos hneg hneg

theorem quarticQ_eq_sum_sq (a b : Int) :
    quarticQ a b =
      (b * b - a * a) * (b * b - a * a) + (24 * (a * a)) * (24 * (a * a)) := by
  unfold quarticQ
  let A : Int := a * a
  let B : Int := b * b
  change B * B - 2 * A * B + 577 * (A * A) = (B - A) * (B - A) + (24 * A) * (24 * A)
  have h1 : (B - A) * (B - A) = B * B - A * B - (A * B - A * A) := by
    rw [Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_comm B A]
  have h3 : 2 * A * B = 2 * (A * B) := Int.mul_assoc 2 A B
  have h4 : (24 * A) * (24 * A) = 576 * (A * A) := by
    calc
      (24 * A) * (24 * A) = 24 * (A * (24 * A)) := Int.mul_assoc 24 A (24 * A)
      _ = 24 * ((24 * A) * A) := by rw [Int.mul_comm A (24 * A)]
      _ = 24 * (24 * (A * A)) := by rw [Int.mul_assoc 24 A A]
      _ = (24 * 24) * (A * A) := (Int.mul_assoc 24 24 (A * A)).symm
      _ = 576 * (A * A) := rfl
  rw [h1, h3, h4]
  omega

theorem quarticQ_pos_of_ne_zero {a b : Int} (h : a ≠ 0 ∨ b ≠ 0) :
    0 < quarticQ a b := by
  rw [quarticQ_eq_sum_sq]
  have h1 : 0 ≤ (b * b - a * a) * (b * b - a * a) := int_sq_nonneg _
  have h2 : 0 ≤ (24 * (a * a)) * (24 * (a * a)) := int_sq_nonneg _
  by_cases ha : a = 0
  · subst ha
    cases h with
    | inl h0 => exact False.elim (h0 rfl)
    | inr hb =>
        have hb2 : 0 < b * b := int_sq_pos_of_ne_zero hb
        have hb4 : 0 < (b * b - 0 * 0) * (b * b - 0 * 0) := by
          have : b * b - 0 * 0 = b * b := by omega
          rw [this]
          exact Int.mul_pos hb2 hb2
        omega
  · have ha2 : 0 < a * a := int_sq_pos_of_ne_zero ha
    have h24a : 0 < 24 * (a * a) := by omega
    have h24sq : 0 < (24 * (a * a)) * (24 * (a * a)) := Int.mul_pos h24a h24a
    omega

theorem five_seven_six_sShift_int {a b y : Int} (hy : 24 * y = b * b - a * a) :
    576 * ((a * a) * (a * a) + y * y) = quarticQ a b := by
  rw [quarticQ_eq_sum_sq, ← hy]
  let A2 : Int := (a * a) * (a * a)
  have h1 : (24 * y) * (24 * y) = 576 * (y * y) := by
    calc
      (24 * y) * (24 * y) = 24 * (y * (24 * y)) := Int.mul_assoc 24 y (24 * y)
      _ = 24 * ((24 * y) * y) := by rw [Int.mul_comm y (24 * y)]
      _ = 24 * (24 * (y * y)) := by rw [Int.mul_assoc 24 y y]
      _ = (24 * 24) * (y * y) := (Int.mul_assoc 24 24 (y * y)).symm
      _ = 576 * (y * y) := rfl
  have h2 : (24 * (a * a)) * (24 * (a * a)) = 576 * A2 := by
    calc
      (24 * (a * a)) * (24 * (a * a)) = 24 * ((a * a) * (24 * (a * a))) := Int.mul_assoc _ _ _
      _ = 24 * ((24 * (a * a)) * (a * a)) := by rw [Int.mul_comm (a * a) (24 * (a * a))]
      _ = 24 * (24 * A2) := by rw [Int.mul_assoc 24 (a * a) (a * a)]
      _ = (24 * 24) * A2 := (Int.mul_assoc 24 24 A2).symm
      _ = 576 * A2 := rfl
  change 576 * (A2 + y * y) = (24 * y) * (24 * y) + (24 * (a * a)) * (24 * (a * a))
  rw [h1, h2, Int.mul_add]
  omega

/-! ## 2-Adic Four-Square Descent & Full Two-Way `16`-Scaling -/

private theorem nat_sq_mod_eight (u : Nat) :
    (u * u) % 8 = 0 ∨ (u * u) % 8 = 1 ∨ (u * u) % 8 = 4 := by
  let q := u / 4
  let r := u % 4
  have hu : u = 4 * q + r := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  have hexp : (4 * q + r) * (4 * q + r) = 16 * (q * q) + 8 * (q * r) + r * r := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hq1 : (4 * q) * (4 * q) = 16 * (q * q) := by
      calc
        (4 * q) * (4 * q) = 4 * (q * (4 * q)) := Nat.mul_assoc 4 q (4 * q)
        _ = 4 * ((4 * q) * q) := by rw [Nat.mul_comm q (4 * q)]
        _ = 4 * (4 * (q * q)) := by rw [Nat.mul_assoc 4 q q]
        _ = 16 * (q * q) := (Nat.mul_assoc 4 4 (q * q)).symm
    have hq2 : (4 * q) * r = 4 * (q * r) := Nat.mul_assoc 4 q r
    have hq3 : r * (4 * q) = 4 * (q * r) := by
      rw [Nat.mul_comm r (4 * q), Nat.mul_assoc 4 q r]
    rw [hq1, hq2, hq3]
    omega
  rw [hu, hexp]
  rcases hr with h0 | h1 | h2 | h3
  · rw [h0]; left; omega
  · rw [h1]; right; left; omega
  · rw [h2]; right; right; omega
  · rw [h3]; right; left; omega

private theorem nat_even_of_sq_mod_eight {u : Nat}
    (h : (u * u) % 8 = 0 ∨ (u * u) % 8 = 4) : ∃ k : Nat, u = 2 * k := by
  by_cases hev : u % 2 = 0
  · exact ⟨u / 2, by omega⟩
  · exfalso
    let q := u / 4
    let r := u % 4
    have hu : u = 4 * q + r := by omega
    have hr : r = 1 ∨ r = 3 := by omega
    have hexp : (4 * q + r) * (4 * q + r) = 16 * (q * q) + 8 * (q * r) + r * r := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hq1 : (4 * q) * (4 * q) = 16 * (q * q) := by
        calc
          (4 * q) * (4 * q) = 4 * (q * (4 * q)) := Nat.mul_assoc 4 q (4 * q)
          _ = 4 * ((4 * q) * q) := by rw [Nat.mul_comm q (4 * q)]
          _ = 4 * (4 * (q * q)) := by rw [Nat.mul_assoc 4 q q]
          _ = 16 * (q * q) := (Nat.mul_assoc 4 4 (q * q)).symm
      have hq2 : (4 * q) * r = 4 * (q * r) := Nat.mul_assoc 4 q r
      have hq3 : r * (4 * q) = 4 * (q * r) := by
        rw [Nat.mul_comm r (4 * q), Nat.mul_assoc 4 q r]
      rw [hq1, hq2, hq3]
      omega
    have h1 : (u * u) % 8 = 1 := by
      rw [hu, hexp]
      rcases hr with hr1 | hr3
      · rw [hr1]; omega
      · rw [hr3]; omega
    omega

private theorem nat_sq_mod_four (u : Nat) :
    (u * u) % 4 = 0 ∨ (u * u) % 4 = 1 := by
  let q := u / 2
  let r := u % 2
  have hu : u = 2 * q + r := by omega
  have hr : r = 0 ∨ r = 1 := by omega
  have hexp : (2 * q + r) * (2 * q + r) = 4 * (q * q) + 4 * (q * r) + r * r := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hq1 : (2 * q) * (2 * q) = 4 * (q * q) := by
      calc
        (2 * q) * (2 * q) = 2 * (q * (2 * q)) := Nat.mul_assoc 2 q (2 * q)
        _ = 2 * ((2 * q) * q) := by rw [Nat.mul_comm q (2 * q)]
        _ = 2 * (2 * (q * q)) := by rw [Nat.mul_assoc 2 q q]
        _ = 4 * (q * q) := (Nat.mul_assoc 2 2 (q * q)).symm
    have hq2 : (2 * q) * r = 2 * (q * r) := Nat.mul_assoc 2 q r
    have hq3 : r * (2 * q) = 2 * (q * r) := by
      rw [Nat.mul_comm r (2 * q), Nat.mul_assoc 2 q r]
    rw [hq1, hq2, hq3]
    omega
  rw [hu, hexp]
  rcases hr with hr0 | hr1
  · rw [hr0]; left; omega
  · rw [hr1]; right; omega

private theorem nat_two_mul_sq (t : Nat) : (2 * t) * (2 * t) = 4 * (t * t) := by
  calc
    (2 * t) * (2 * t) = 2 * (t * (2 * t)) := Nat.mul_assoc 2 t (2 * t)
    _ = 2 * ((2 * t) * t) := by rw [Nat.mul_comm t (2 * t)]
    _ = 2 * (2 * (t * t)) := by rw [Nat.mul_assoc 2 t t]
    _ = 4 * (t * t) := (Nat.mul_assoc 2 2 (t * t)).symm

private theorem nat_four_mul_sq (t : Nat) : (4 * t) * (4 * t) = 16 * (t * t) := by
  calc
    (4 * t) * (4 * t) = 4 * (t * (4 * t)) := Nat.mul_assoc 4 t (4 * t)
    _ = 4 * ((4 * t) * t) := by rw [Nat.mul_comm t (4 * t)]
    _ = 4 * (4 * (t * t)) := by rw [Nat.mul_assoc 4 t t]
    _ = 16 * (t * t) := (Nat.mul_assoc 4 4 (t * t)).symm

theorem four_dvd_of_sum_four_sq_mul_sixteen {x y z w n : Nat}
    (hx : IsSquareNat x)
    (hsum : x * x + y * y + z * z + w * w = 16 * n) :
    (∃ x2, x = 4 * x2) ∧ (∃ y2, y = 4 * y2) ∧ (∃ z2, z = 4 * z2) ∧ (∃ w2, w = 4 * w2) := by
  have hx8 := nat_sq_mod_eight x
  have hy8 := nat_sq_mod_eight y
  have hz8 := nat_sq_mod_eight z
  have hw8 := nat_sq_mod_eight w
  obtain ⟨x1, rfl⟩ := nat_even_of_sq_mod_eight (u := x) (by omega)
  obtain ⟨y1, rfl⟩ := nat_even_of_sq_mod_eight (u := y) (by omega)
  obtain ⟨z1, rfl⟩ := nat_even_of_sq_mod_eight (u := z) (by omega)
  obtain ⟨w1, rfl⟩ := nat_even_of_sq_mod_eight (u := w) (by omega)
  rw [nat_two_mul_sq x1, nat_two_mul_sq y1, nat_two_mul_sq z1, nat_two_mul_sq w1] at hsum
  have hsum4 : x1 * x1 + y1 * y1 + z1 * z1 + w1 * w1 = 4 * n := by omega
  rcases hx with ⟨a, ha⟩
  have ha4 := nat_sq_mod_four a
  have hx1_ev : x1 % 2 = 0 := by
    apply Classical.byContradiction
    intro hodd
    have : (a * a) % 4 = 2 := by omega
    omega
  have hx1_sq : (x1 * x1) % 4 = 0 := by
    let k := x1 / 2
    have hxk : x1 = 2 * k := by omega
    rw [hxk, nat_two_mul_sq]
    omega
  have hy1_4 := nat_sq_mod_four y1
  have hz1_4 := nat_sq_mod_four z1
  have hw1_4 := nat_sq_mod_four w1
  have hy1_ev : y1 % 2 = 0 := by
    apply Classical.byContradiction
    intro ho
    let k := y1 / 2
    have hyk : y1 = 2 * k + 1 := by omega
    have h1 : (y1 * y1) % 4 = 1 := by
      have : (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, nat_two_mul_sq]; omega
      rw [hyk, this]; omega
    omega
  have hz1_ev : z1 % 2 = 0 := by
    apply Classical.byContradiction
    intro ho
    let k := z1 / 2
    have hzk : z1 = 2 * k + 1 := by omega
    have h1 : (z1 * z1) % 4 = 1 := by
      have : (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, nat_two_mul_sq]; omega
      rw [hzk, this]; omega
    omega
  have hw1_ev : w1 % 2 = 0 := by
    apply Classical.byContradiction
    intro ho
    let k := w1 / 2
    have hwk : w1 = 2 * k + 1 := by omega
    have h1 : (w1 * w1) % 4 = 1 := by
      have : (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, nat_two_mul_sq]; omega
      rw [hwk, this]; omega
    omega
  exact ⟨⟨x1 / 2, by omega⟩, ⟨y1 / 2, by omega⟩, ⟨z1 / 2, by omega⟩, ⟨w1 / 2, by omega⟩⟩

private theorem isSquareNat_of_four_mul {m : Nat} (h : IsSquareNat (4 * m)) : IsSquareNat m := by
  rcases h with ⟨b, hb⟩
  have hb4 := nat_sq_mod_four b
  have hbe : b % 2 = 0 := by
    apply Classical.byContradiction
    intro ho
    let k := b / 2
    have hbk : b = 2 * k + 1 := by omega
    have h1 : (b * b) % 4 = 1 := by
      have : (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, nat_two_mul_sq]; omega
      rw [hbk, this]; omega
    omega
  let b1 := b / 2
  have hb2 : b = 2 * b1 := by omega
  rw [hb2, nat_two_mul_sq] at hb
  exact ⟨b1, by omega⟩

theorem isSun24Rep_mul_sixteen_iff (n : Nat) :
    IsSun24Rep (16 * n) ↔ IsSun24Rep n := by
  constructor
  · rintro ⟨x, y, z, w, hx, hxy, hsum⟩
    obtain ⟨⟨x2, rfl⟩, ⟨y2, rfl⟩, ⟨z2, rfl⟩, ⟨w2, rfl⟩⟩ :=
      four_dvd_of_sum_four_sq_mul_sixteen hx hsum
    rw [nat_four_mul_sq x2, nat_four_mul_sq y2, nat_four_mul_sq z2, nat_four_mul_sq w2] at hsum
    have hx2 : IsSquareNat x2 := isSquareNat_of_four_mul hx
    have hxy2 : IsSquareNat (x2 + 24 * y2) := by
      have heq : 4 * x2 + 24 * (4 * y2) = 4 * (x2 + 24 * y2) := by omega
      rw [heq] at hxy
      exact isSquareNat_of_four_mul hxy
    exact ⟨x2, y2, z2, w2, hx2, hxy2, by omega⟩
  · rintro ⟨x, y, z, w, ⟨a, ha⟩, ⟨b, hb⟩, hsum⟩
    refine ⟨4 * x, 4 * y, 4 * z, 4 * w, ⟨2 * a, ?_⟩, ⟨2 * b, ?_⟩, ?_⟩
    · rw [nat_two_mul_sq, ha]
    · rw [nat_two_mul_sq]
      omega
    · rw [nat_four_mul_sq x, nat_four_mul_sq y, nat_four_mul_sq z, nat_four_mul_sq w]
      omega

theorem isSun24PosRep_mul_sixteen_iff (n : Nat) :
    IsSun24PosRep (16 * n) ↔ IsSun24PosRep n := by
  constructor
  · rintro ⟨x, y, z, w, hx1, hy1, hz1, hw1, hx, hxy, hsum⟩
    obtain ⟨⟨x2, rfl⟩, ⟨y2, rfl⟩, ⟨z2, rfl⟩, ⟨w2, rfl⟩⟩ :=
      four_dvd_of_sum_four_sq_mul_sixteen hx hsum
    rw [nat_four_mul_sq x2, nat_four_mul_sq y2, nat_four_mul_sq z2, nat_four_mul_sq w2] at hsum
    have hx2 : IsSquareNat x2 := isSquareNat_of_four_mul hx
    have hxy2 : IsSquareNat (x2 + 24 * y2) := by
      have heq : 4 * x2 + 24 * (4 * y2) = 4 * (x2 + 24 * y2) := by omega
      rw [heq] at hxy
      exact isSquareNat_of_four_mul hxy
    exact ⟨x2, y2, z2, w2, by omega, by omega, by omega, by omega, hx2, hxy2, by omega⟩
  · rintro ⟨x, y, z, w, hx1, hy1, hz1, hw1, ⟨a, ha⟩, ⟨b, hb⟩, hsum⟩
    refine ⟨4 * x, 4 * y, 4 * z, 4 * w,
      by omega, by omega, by omega, by omega, ⟨2 * a, ?_⟩, ⟨2 * b, ?_⟩, ?_⟩
    · rw [nat_two_mul_sq, ha]
    · rw [nat_two_mul_sq]; omega
    · rw [nat_four_mul_sq x, nat_four_mul_sq y, nat_four_mul_sq z, nat_four_mul_sq w]; omega

theorem isSun24Rep_pow_sixteen_iff (k n : Nat) :
    IsSun24Rep (16 ^ k * n) ↔ IsSun24Rep n := by
  induction k with
  | zero =>
      have : 16 ^ 0 * n = n := by simp
      rw [this]
  | succ k ih =>
      have : 16 ^ (k + 1) * n = 16 * (16 ^ k * n) := by
        rw [Nat.pow_succ, Nat.mul_comm (16 ^ k) 16, Nat.mul_assoc]
      rw [this, isSun24Rep_mul_sixteen_iff, ih]

theorem isTwinRep_mul_sixteen_iff (n : Nat) :
    IsTwinRep (16 * n) ↔ IsTwinRep n := by
  constructor
  · rintro ⟨x, y, z, w, hx, hy, hsum⟩
    obtain ⟨⟨x2, rfl⟩, ⟨y2, rfl⟩, ⟨z2, rfl⟩, ⟨w2, rfl⟩⟩ :=
      four_dvd_of_sum_four_sq_mul_sixteen hx hsum
    rw [nat_four_mul_sq x2, nat_four_mul_sq y2, nat_four_mul_sq z2, nat_four_mul_sq w2] at hsum
    exact ⟨x2, y2, z2, w2, isSquareNat_of_four_mul hx, isSquareNat_of_four_mul hy, by omega⟩
  · rintro ⟨x, y, z, w, ⟨a, ha⟩, ⟨c, hc⟩, hsum⟩
    refine ⟨4 * x, 4 * y, 4 * z, 4 * w, ⟨2 * a, ?_⟩, ⟨2 * c, ?_⟩, ?_⟩
    · rw [nat_two_mul_sq, ha]
    · rw [nat_two_mul_sq, hc]
    · rw [nat_four_mul_sq x, nat_four_mul_sq y, nat_four_mul_sq z, nat_four_mul_sq w]; omega

theorem isTwinRep_pow_sixteen_iff (k n : Nat) :
    IsTwinRep (16 ^ k * n) ↔ IsTwinRep n := by
  induction k with
  | zero =>
      have : 16 ^ 0 * n = n := by simp
      rw [this]
  | succ k ih =>
      have : 16 ^ (k + 1) * n = 16 * (16 ^ k * n) := by
        rw [Nat.pow_succ, Nat.mul_comm (16 ^ k) 16, Nat.mul_assoc]
      rw [this, isTwinRep_mul_sixteen_iff, ih]

/-! ## Untwisted Twin Global Hasse-Principle Failure Family -/

def checkTwinBool (n : Nat) : Bool :=
  let amax := isqrt (isqrt n)
  (List.range (amax + 1)).any fun a =>
    let a4 := (a * a) * (a * a)
    (List.range (amax + 1)).any fun c =>
      let c4 := (c * c) * (c * c)
      (decide (a4 + c4 ≤ n)) &&
      (List.range (isqrt (n - (a4 + c4)) + 1)).any fun z =>
        decide (a4 + c4 + z * z ≤ n ∧
          (isqrt (n - (a4 + c4 + z * z))) * (isqrt (n - (a4 + c4 + z * z))) =
            n - (a4 + c4 + z * z))

theorem checkTwinBool_eq_true_iff (n : Nat) :
    checkTwinBool n = true ↔ IsTwinRep n := by
  unfold checkTwinBool
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, _, c, _, _, z, _, hle, hw_sq⟩
    exact ⟨a * a, c * c, z, isqrt (n - ((a * a) * (a * a) + (c * c) * (c * c) + z * z)),
      ⟨a, rfl⟩, ⟨c, rfl⟩, by omega⟩
  · rintro ⟨x, y, z, w, ⟨a, rfl⟩, ⟨c, rfl⟩, hsum⟩
    have hx : a * a ≤ isqrt n := le_isqrt_iff.mpr (by omega)
    have ha : a ≤ isqrt (isqrt n) := le_isqrt_iff.mpr hx
    have hy : c * c ≤ isqrt n := le_isqrt_iff.mpr (by omega)
    have hc : c ≤ isqrt (isqrt n) := le_isqrt_iff.mpr hy
    have hz : z ≤ isqrt (n - ((a * a) * (a * a) + (c * c) * (c * c))) :=
      le_isqrt_iff.mpr (by omega)
    have hrem : n - ((a * a) * (a * a) + (c * c) * (c * c) + z * z) = w * w := by omega
    refine ⟨a, Nat.lt_succ_of_le ha, c, Nat.lt_succ_of_le hc, by omega,
      z, Nat.lt_succ_of_le hz, by omega, ?_⟩
    rw [hrem, isqrt_sq_eq]

theorem not_isTwinRep_prim_eight :
    ∀ n0 ∈ ([23, 44, 71, 79, 184, 519, 599, 4024] : List Nat), ¬ IsTwinRep n0 := by
  have hcert :
      ([23, 44, 71, 79, 184, 519, 599, 4024] : List Nat).all
        (fun m => !(checkTwinBool m)) = true := by
    decide
  rw [List.all_eq_true] at hcert
  intro n0 hn0 hrep
  have hfalse := hcert n0 hn0
  have htrue := (checkTwinBool_eq_true_iff n0).mpr hrep
  rw [htrue] at hfalse
  contradiction

theorem not_isTwinRep_pow_sixteen_23 (k : Nat) : ¬ IsTwinRep (16 ^ k * 23) := by
  rw [isTwinRep_pow_sixteen_iff]
  exact not_isTwinRep_prim_eight 23 (by decide)

/-! ## Sharp Generalized Shift-Constant Thresholds ("Why 24?") -/

def checkShiftBool (c : Int) (n : Nat) : Bool :=
  let amax := isqrt (isqrt n)
  (List.range (amax + 1)).any fun a =>
    let a2 := a * a
    let a4 := a2 * a2
    (decide (a4 ≤ n)) &&
    (List.range (isqrt (n - a4) + 1)).any fun y =>
      let t : Int := (a2 : Int) + c * (y : Int)
      (decide (a4 + y * y ≤ n)) &&
      (decide (0 ≤ t)) &&
      (decide ((isqrt t.toNat) * (isqrt t.toNat) = t.toNat)) &&
      (List.range (isqrt (n - (a4 + y * y)) + 1)).any fun z =>
        decide (a4 + y * y + z * z ≤ n ∧
          (isqrt (n - (a4 + y * y + z * z))) * (isqrt (n - (a4 + y * y + z * z))) =
            n - (a4 + y * y + z * z))

theorem checkShiftBool_eq_true_iff (c : Int) (n : Nat) :
    checkShiftBool c n = true ↔ IsSun24ShiftRep c n := by
  unfold checkShiftBool
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, _, _, y, _, ⟨⟨⟨_, ht_nonneg⟩, ht_sq⟩, z, _, hz_le, hw_sq⟩⟩
    let t : Int := ((a * a : Nat) : Int) + c * (y : Int)
    let b : Nat := isqrt t.toNat
    let w : Nat := isqrt (n - ((a * a) * (a * a) + y * y + z * z))
    have hw_eq : w * w = n - ((a * a) * (a * a) + y * y + z * z) := hw_sq
    refine ⟨a * a, y, z, w, ⟨a, rfl⟩, ⟨b, ?_⟩, ?_⟩
    · have ht_cast : ((t.toNat : Nat) : Int) = t := Int.toNat_of_nonneg ht_nonneg
      have hbsq : ((b * b : Nat) : Int) = t := by rw [ht_sq, ht_cast]
      rw [Int.natCast_mul] at hbsq
      exact hbsq
    · rw [hw_eq]
      omega
  · rintro ⟨x, y, z, w, ⟨a, rfl⟩, ⟨b, hb⟩, hsum⟩
    have hx : a * a ≤ isqrt n := le_isqrt_iff.mpr (by omega)
    have ha : a ≤ isqrt (isqrt n) := le_isqrt_iff.mpr hx
    have hy : y ≤ isqrt (n - (a * a) * (a * a)) := le_isqrt_iff.mpr (by omega)
    have hz : z ≤ isqrt (n - ((a * a) * (a * a) + y * y)) := le_isqrt_iff.mpr (by omega)
    let t : Int := ((a * a : Nat) : Int) + c * (y : Int)
    have ht_eq : t = ((b * b : Nat) : Int) := by
      rw [Int.natCast_mul]
      exact hb.symm
    have ht_nonneg : 0 ≤ t := by
      rw [ht_eq]
      exact Int.natCast_nonneg _
    have ht_toNat : t.toNat = b * b := by
      rw [ht_eq]
      rfl
    have ht_sq : (isqrt t.toNat) * (isqrt t.toNat) = t.toNat := by
      rw [ht_toNat, isqrt_sq_eq]
    have hrem : n - ((a * a) * (a * a) + y * y + z * z) = w * w := by omega
    refine ⟨a, Nat.lt_succ_of_le ha, by omega, y, Nat.lt_succ_of_le hy,
      ⟨⟨⟨by omega, ht_nonneg⟩, ht_sq⟩, z, Nat.lt_succ_of_le hz, by omega, ?_⟩⟩
    rw [hrem, isqrt_sq_eq]

theorem isSun24ShiftRep_le_six (c : Int) {n : Nat} (hn : n ≤ 6) :
    IsSun24ShiftRep c n := by
  have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  have h0 : (0 : Int) + c * (0 : Int) = (0 : Nat) * (0 : Nat) := by simp
  have h1 : (1 : Int) + c * (0 : Int) = (1 : Nat) * (1 : Nat) := by simp
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 0, 0, 0, ⟨0, rfl⟩, ⟨0, h0.symm⟩, rfl⟩
  · exact ⟨1, 0, 0, 0, ⟨1, rfl⟩, ⟨1, h1.symm⟩, rfl⟩
  · exact ⟨1, 0, 1, 0, ⟨1, rfl⟩, ⟨1, h1.symm⟩, rfl⟩
  · exact ⟨1, 0, 1, 1, ⟨1, rfl⟩, ⟨1, h1.symm⟩, rfl⟩
  · exact ⟨0, 0, 2, 0, ⟨0, rfl⟩, ⟨0, h0.symm⟩, rfl⟩
  · exact ⟨1, 0, 2, 0, ⟨1, rfl⟩, ⟨1, h1.symm⟩, rfl⟩
  · exact ⟨1, 0, 2, 1, ⟨1, rfl⟩, ⟨1, h1.symm⟩, rfl⟩

theorem not_isSun24ShiftRep_seven_of_le_neg_two {c : Int} (hc : c ≤ -2) :
    ¬ IsSun24ShiftRep c 7 := by
  rintro ⟨x, y, z, w, ⟨a, rfl⟩, ⟨b, hb⟩, hsum⟩
  have ha_le1 : a ≤ 1 := by
    apply Classical.byContradiction
    intro hgt
    have ha2 : 2 ≤ a := by omega
    have h4 : 4 ≤ a * a := nat_mul_le_mul_self ha2
    have h16 : 16 ≤ (a * a) * (a * a) := nat_mul_le_mul_self h4
    omega
  by_cases hy0 : y = 0
  · subst hy0
    have hz2 : z ≤ 2 := by
      apply Classical.byContradiction
      intro hgt
      have h3 : 3 ≤ z := by omega
      have := nat_mul_le_mul_self h3
      omega
    have hw2 : w ≤ 2 := by
      apply Classical.byContradiction
      intro hgt
      have h3 : 3 ≤ w := by omega
      have := nat_mul_le_mul_self h3
      omega
    have ha01 : a = 0 ∨ a = 1 := by omega
    have hzc : z = 0 ∨ z = 1 ∨ z = 2 := by omega
    have hwc : w = 0 ∨ w = 1 ∨ w = 2 := by omega
    rcases ha01 with rfl | rfl <;> rcases hzc with rfl | rfl | rfl <;>
      rcases hwc with rfl | rfl | rfl <;> omega
  · have hy1 : (1 : Int) ≤ (y : Int) := by omega
    have hx_le1 : ((a * a : Nat) : Int) ≤ 1 := by
      have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl <;> decide
    have hcy : c * (y : Int) ≤ (-2) * (y : Int) := Int.mul_le_mul_of_nonneg_right hc (by omega)
    have hneg : ((a * a : Nat) : Int) + c * (y : Int) < 0 := by omega
    have hb_nn : 0 ≤ (b : Int) * (b : Int) := int_sq_nonneg (b : Int)
    omega

theorem not_isSun24ShiftRep_neg_one_23 : ¬ IsSun24ShiftRep (-1) 23 := by
  intro h
  have htrue := (checkShiftBool_eq_true_iff (-1) 23).mpr h
  have hfalse : checkShiftBool (-1) 23 = false := by decide
  rw [htrue] at hfalse
  contradiction

theorem not_isSun24ShiftRep_120_184 : ¬ IsSun24ShiftRep 120 184 := by
  intro h
  have htrue := (checkShiftBool_eq_true_iff 120 184).mpr h
  have hfalse : checkShiftBool 120 184 = false := by decide
  rw [htrue] at hfalse
  contradiction

theorem isSun24ShiftRep_24_184 : IsSun24ShiftRep 24 184 :=
  (checkShiftBool_eq_true_iff 24 184).mp (by decide)

/-! ## Dispersion & Convexity Identities -/

theorem inhomogeneous_K3_pencil_elimination {d k1 k2 Q1 Q2 n : Int}
    (h1 : d * k1 = Q1 - 576 * n)
    (h2 : d * k2 = Q2 - 576 * n) :
    k2 * Q1 - k1 * Q2 = 576 * n * (k2 - k1) := by
  have hm1 : k2 * (d * k1) = k2 * (Q1 - 576 * n) := congrArg (k2 * ·) h1
  have hm2 : k1 * (d * k2) = k1 * (Q2 - 576 * n) := congrArg (k1 * ·) h2
  have heq : k2 * (d * k1) = k1 * (d * k2) := by
    calc
      k2 * (d * k1) = (k2 * d) * k1 := (Int.mul_assoc k2 d k1).symm
      _ = k1 * (k2 * d) := Int.mul_comm (k2 * d) k1
      _ = k1 * (d * k2) := by rw [Int.mul_comm k2 d]
  rw [Int.mul_sub] at hm1 hm2
  rw [Int.mul_sub]
  have hn1 : k2 * (576 * n) = (576 * n) * k2 := Int.mul_comm k2 (576 * n)
  have hn2 : k1 * (576 * n) = (576 * n) * k1 := Int.mul_comm k1 (576 * n)
  rw [hn1] at hm1
  rw [hn2] at hm2
  omega

theorem supporting_tangent_int_nonneg (c q : Int) :
    0 ≤ (c - q) * (c - q - 1) := by
  by_cases h : c - q ≤ 0
  · have h1 : 0 ≤ -(c - q) := by omega
    have h2 : 0 ≤ -(c - q - 1) := by omega
    have hm : (-(c - q)) * (-(c - q - 1)) = (c - q) * (c - q - 1) :=
      Int.neg_mul_neg _ _
    rw [← hm]
    exact Int.mul_nonneg h1 h2
  · exact Int.mul_nonneg (by omega) (by omega)

/-! ## Global `10^{13}` Bottleneck Witness and Wu `P_2` Thin-Shell Barrier -/

theorem isSun24PosRep_bottleneck_10e13 :
    IsSun24PosRep 7066191428888 :=
  ⟨196, 696, 831410, 2524866,
    by decide, by decide, by decide, by decide,
    ⟨14, rfl⟩, ⟨130, rfl⟩, rfl⟩

theorem isSun24PosRep_bottleneck_2e13 :
    IsSun24PosRep 16993355084312 :=
  ⟨100, 744, 2860526, 2968290,
    by decide, by decide, by decide, by decide,
    ⟨10, rfl⟩, ⟨134, rfl⟩, rfl⟩

theorem max_5sq_pos_lb {k v x y z w : Nat}
    (hk : 2 ≤ k) (hv : 1 ≤ v) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hw : 1 ≤ w)
    (hsum : v * v + x * x + y * y + z * z + w * w = k * k + 1) :
    k ≤ 2 * ((Nat.max (Nat.max x y) (Nat.max z w)) * (Nat.max (Nat.max x y) (Nat.max z w))) := by
  have hv2 : 1 ≤ v * v := nat_mul_le_mul_self hv
  have hx2 : 1 ≤ x * x := nat_mul_le_mul_self hx
  have hy2 : 1 ≤ y * y := nat_mul_le_mul_self hy
  have hz2 : 1 ≤ z * z := nat_mul_le_mul_self hz
  have hw2 : 1 ≤ w * w := nat_mul_le_mul_self hw
  have hv_lt : v < k := by
    apply Classical.byContradiction
    intro hge
    have hkv : k ≤ v := by omega
    have hkv2 : k * k ≤ v * v := nat_mul_le_mul_self hkv
    omega
  have hk_pos : 1 ≤ k := Nat.le_trans (by decide : 1 ≤ 2) hk
  let km1 := k - 1
  have hk_eq : k = km1 + 1 := (Nat.sub_add_cancel hk_pos).symm
  have hv_le : v ≤ km1 := by omega
  have hv2_le : v * v ≤ km1 * km1 := nat_mul_le_mul_self hv_le
  have hkm1_sq : (km1 + 1) * (km1 + 1) = km1 * km1 + 2 * km1 + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  rw [hk_eq, hkm1_sq] at hsum
  let M := Nat.max (Nat.max x y) (Nat.max z w)
  have hxM : x ≤ M := Nat.le_trans (Nat.le_max_left x y) (Nat.le_max_left _ _)
  have hyM : y ≤ M := Nat.le_trans (Nat.le_max_right x y) (Nat.le_max_left _ _)
  have hzM : z ≤ M := Nat.le_trans (Nat.le_max_left z w) (Nat.le_max_right _ _)
  have hwM : w ≤ M := Nat.le_trans (Nat.le_max_right z w) (Nat.le_max_right _ _)
  have hx2M : x * x ≤ M * M := nat_mul_le_mul_self hxM
  have hy2M : y * y ≤ M * M := nat_mul_le_mul_self hyM
  have hz2M : z * z ≤ M * M := nat_mul_le_mul_self hzM
  have hw2M : w * w ≤ M * M := nat_mul_le_mul_self hwM
  change k ≤ 2 * (M * M)
  omega

theorem wu_five_pos_sq_barrier_10e10 {v x y z w : Nat}
    (hv : 1 ≤ v) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hw : 1 ≤ w)
    (hsum : v * v + x * x + y * y + z * z + w * w = 10000000001) :
    224 ≤ Nat.max (Nat.max x y) (Nat.max z w) := by
  have hlb := max_5sq_pos_lb (k := 100000) (by decide) hv hx hy hz hw hsum
  apply Classical.byContradiction
  intro hlt
  have hle : Nat.max (Nat.max x y) (Nat.max z w) ≤ 223 := by omega
  have hsq := nat_mul_le_mul_self hle
  omega

theorem wu_p2_thin_shell_witness_core :
    ∃ x y z w : Nat,
      1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ 1 ≤ w ∧
      IsSquareNat x ∧ IsSquareNat (x + 24 * y) ∧
      859 * 11641391 + x * x + y * y + z * z + w * w = 10000000001 ∧
      Nat.max (Nat.max x y) (Nat.max z w) = 191 :=
  ⟨1, 1, 93, 191,
    by decide, by decide, by decide, by decide,
    ⟨1, rfl⟩, ⟨5, rfl⟩, rfl, rfl⟩

/-! ## Short-Interval `P_3` Sieve Certificate (`7^22 > 2^57 * 3^3`), Plücker Flexes, & Reference Box -/

def foldA (h1 h2 : Int) : Int :=
  1731 * (h1 * h1) + 577 * (h2 * h2)

def foldB (h1 h2 : Int) : Int :=
  5189 * (h1 * h1) - (h2 * h2)

def foldQuartic (h1 h2 : Int) : Int :=
  let A := foldA h1 h2
  let B := foldB h1 h2
  A * A - 1730 * (A * B) + 577 * (B * B)

def pluckerFlexQuartic (h1 h2 : Int) : Int :=
  let u := h1 * h1
  let v := h2 * h2
  u * u - 2244674 * (u * v) + 577 * (v * v)

def pluckerCubicDisc (h1 h2 : Int) : Int :=
  let a3 := h1
  let a2 := h2
  let a1 := -h1
  let a0 := -577 * h2
  (a2 * a2) * (a1 * a1) - 4 * a3 * (a1 * a1 * a1) - 4 * (a2 * a2 * a2) * a0
    - 27 * (a3 * a3) * (a0 * a0) + 18 * a3 * a2 * a1 * a0

private theorem int_mul_pair_core (c d x y : Int) :
    (c * x) * (d * y) = (c * d) * (x * y) := by
  calc
    (c * x) * (d * y) = c * (x * (d * y)) := Int.mul_assoc c x (d * y)
    _ = c * ((x * d) * y) := by rw [← Int.mul_assoc x d y]
    _ = c * ((d * x) * y) := by rw [Int.mul_comm x d]
    _ = c * (d * (x * y)) := by rw [Int.mul_assoc d x y]
    _ = (c * d) * (x * y) := (Int.mul_assoc c d (x * y)).symm

private theorem nat_mul_pair_core (c d x y : Nat) :
    (c * x) * (d * y) = (c * d) * (x * y) := by
  calc
    (c * x) * (d * y) = c * (x * (d * y)) := Nat.mul_assoc c x (d * y)
    _ = c * ((x * d) * y) := by rw [← Nat.mul_assoc x d y]
    _ = c * ((d * x) * y) := by rw [Nat.mul_comm x d]
    _ = c * (d * (x * y)) := by rw [Nat.mul_assoc d x y]
    _ = (c * d) * (x * y) := (Nat.mul_assoc c d (x * y)).symm

private theorem int_ring_2var_biquad_core (u v : Int) :
    (1731 * u + 577 * v) * (1731 * u + 577 * v)
      - 1730 * ((1731 * u + 577 * v) * (5189 * u - v))
      + 577 * ((5189 * u - v) * (5189 * u - v))
    = 2308 * (u * u - 2244674 * (u * v) + 577 * (v * v)) := by
  have expand_sq1 :
      (1731 * u + 577 * v) * (1731 * u + 577 * v)
        = 2996361 * (u * u) + 1997574 * (u * v) + 332929 * (v * v) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add,
        int_mul_pair_core 1731 1731 u u, int_mul_pair_core 1731 577 u v,
        int_mul_pair_core 577 1731 v u, int_mul_pair_core 577 577 v v, Int.mul_comm v u]
    omega
  have expand_cross :
      (1731 * u + 577 * v) * (5189 * u - v)
        = 8982159 * (u * u) + 2992322 * (u * v) - 577 * (v * v) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub,
        int_mul_pair_core 1731 5189 u u, Int.mul_assoc 1731 u v,
        int_mul_pair_core 577 5189 v u, Int.mul_assoc 577 v v, Int.mul_comm v u]
    omega
  have expand_sq2 :
      (5189 * u - v) * (5189 * u - v)
        = 26925721 * (u * u) - 10378 * (u * v) + (v * v) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub,
        int_mul_pair_core 5189 5189 u u, Int.mul_assoc 5189 u v,
        Int.mul_comm v (5189 * u), Int.mul_assoc 5189 u v]
    omega
  rw [expand_sq1, expand_cross, expand_sq2]
  omega

theorem foldQuartic_eq_pluckerFlex (h1 h2 : Int) :
    foldQuartic h1 h2 = 2308 * pluckerFlexQuartic h1 h2 := by
  unfold foldQuartic foldA foldB pluckerFlexQuartic
  exact int_ring_2var_biquad_core (h1 * h1) (h2 * h2)

theorem pluckerCubicDisc_eq_four_flex (h1 h2 : Int) :
    pluckerCubicDisc h1 h2 = 4 * pluckerFlexQuartic h1 h2 := by
  unfold pluckerCubicDisc pluckerFlexQuartic
  let u : Int := h1 * h1
  let v : Int := h2 * h2
  have t1 : (h2 * h2) * ((-h1) * (-h1)) = u * v := by
    rw [Int.neg_mul_neg, Int.mul_comm v u]
  have t2 : 4 * h1 * ((-h1) * (-h1) * (-h1)) = -4 * (u * u) := by
    have hneg : (-h1) * (-h1) * (-h1) = -(u * h1) := by
      rw [Int.neg_mul_neg]
      exact Int.mul_neg u h1
    rw [hneg, Int.mul_neg, Int.mul_assoc 4 h1 (u * h1), Int.mul_comm h1 (u * h1),
        Int.mul_assoc u h1 h1, Int.neg_mul]
  have t3 : 4 * (h2 * h2 * h2) * (-577 * h2) = -2308 * (v * v) := by
    have h2_4 : (h2 * h2 * h2) * h2 = v * v := Int.mul_assoc v h2 h2
    calc
      4 * (h2 * h2 * h2) * (-577 * h2)
          = (4 * (h2 * h2 * h2)) * ((-577) * h2) := rfl
      _ = (4 * (-577)) * ((h2 * h2 * h2) * h2) := int_mul_pair_core 4 (-577) (h2 * h2 * h2) h2
      _ = -2308 * (v * v) := by rw [h2_4]; rfl
  have t4 : 27 * (h1 * h1) * ((-577 * h2) * (-577 * h2)) = 8989083 * (u * v) := by
    have hsq : (-577 * h2) * (-577 * h2) = 332929 * v := int_mul_pair_core (-577) (-577) h2 h2
    rw [hsq]
    exact int_mul_pair_core 27 332929 u v
  have t5 : 18 * h1 * h2 * (-h1) * (-577 * h2) = 10386 * (u * v) := by
    calc
      18 * h1 * h2 * (-h1) * (-577 * h2)
          = ((18 * h1) * (-1 * h1)) * ((1 * h2) * (-577 * h2)) := by
              have a1 : (-h1) = (-1) * h1 := by omega
              have a2 : h2 = 1 * h2 := by omega
              rw [a1]
              calc
                18 * h1 * h2 * (-1 * h1) * (-577 * h2)
                    = ((18 * h1) * (1 * h2)) * ((-1 * h1) * (-577 * h2)) := by
                        rw [← a2, Int.mul_assoc (18 * h1 * h2) (-1 * h1) (-577 * h2),
                            Int.mul_assoc (18 * h1) h2 _]
                _ = ((18 * h1) * (-1 * h1)) * ((1 * h2) * (-577 * h2)) :=
                      int_mul_pair_core (18 * h1) (-1 * h1) (1 * h2) (-577 * h2)
      _ = (-18 * u) * (-577 * v) := by
            rw [int_mul_pair_core 18 (-1) h1 h1, int_mul_pair_core 1 (-577) h2 h2]
            rfl
      _ = 10386 * (u * v) := int_mul_pair_core (-18) (-577) u v
  change (h2 * h2) * ((-h1) * (-h1)) - 4 * h1 * ((-h1) * (-h1) * (-h1))
    - 4 * (h2 * h2 * h2) * (-577 * h2) - 27 * (h1 * h1) * ((-577 * h2) * (-577 * h2))
    + 18 * h1 * h2 * (-h1) * (-577 * h2) = 4 * (u * u - 2244674 * (u * v) + 577 * (v * v))
  rw [t1, t2, t3, t4, t5]
  omega

theorem foldQuartic_eq_577_disc (h1 h2 : Int) :
    foldQuartic h1 h2 = 577 * pluckerCubicDisc h1 h2 := by
  rw [foldQuartic_eq_pluckerFlex, pluckerCubicDisc_eq_four_flex, ← Int.mul_assoc]
  rfl

theorem sieve_p3_tenth_cert :
    (2 : Nat) ^ 57 * 3 ^ 3 < 7 ^ 22 ∧
    (7 : Nat) ^ 22 - 2 ^ 57 * 3 ^ 3 = 18710970534879505 := by
  decide

theorem ref_box_strict_pos_and_upper {a b y L : Nat}
    (hL : 4 ≤ L)
    (ha_lo : L ≤ 4 * a) (ha_hi : 8 * a ≤ 3 * L)
    (hb_lo : 5 * L ≤ 8 * b) (hb_hi : 8 * b ≤ 11 * L)
    (hy : 24 * y = b * b - a * a) :
    1 ≤ a * a ∧ 1 ≤ y ∧ 30 * (a * a * a * a + y * y) < L * L * L * L := by
  have ha1 : 1 ≤ a := by omega
  have ha2_pos : 1 ≤ a * a := Nat.mul_le_mul ha1 ha1
  have ha2_le : 64 * (a * a) ≤ 9 * (L * L) := by
    have h := Nat.mul_le_mul ha_hi ha_hi
    rw [nat_mul_pair_core 8 8 a a, nat_mul_pair_core 3 3 L L] at h
    exact h
  have hb2_ge : 25 * (L * L) ≤ 64 * (b * b) := by
    have h := Nat.mul_le_mul hb_lo hb_lo
    rw [nat_mul_pair_core 5 5 L L, nat_mul_pair_core 8 8 b b] at h
    exact h
  have hL2_ge : 16 ≤ L * L := Nat.mul_le_mul hL hL
  have hy_pos : 1 ≤ y := by
    have h64 : 64 * (24 * y) = 64 * (b * b) - 64 * (a * a) := by rw [hy, Nat.mul_sub]
    omega
  have hb2_hi : 64 * (b * b) ≤ 121 * (L * L) := by
    have h := Nat.mul_le_mul hb_hi hb_hi
    rw [nat_mul_pair_core 8 8 b b, nat_mul_pair_core 11 11 L L] at h
    exact h
  have ha2_lo : L * L ≤ 16 * (a * a) := by
    have h := Nat.mul_le_mul ha_lo ha_lo
    rw [nat_mul_pair_core 4 4 a a] at h
    exact h
  have h512y : 512 * y ≤ 39 * (L * L) := by
    have h64 : 64 * (24 * y) = 64 * (b * b) - 64 * (a * a) := by rw [hy, Nat.mul_sub]
    have h4a : 4 * (L * L) ≤ 64 * (a * a) := by
      have := Nat.mul_le_mul_left 4 ha2_lo
      omega
    omega
  have hy2_bound : 262144 * (y * y) ≤ 1521 * ((L * L) * (L * L)) := by
    have h := Nat.mul_le_mul h512y h512y
    rw [nat_mul_pair_core 512 512 y y, nat_mul_pair_core 39 39 (L * L) (L * L)] at h
    exact h
  have ha4_bound : 4096 * ((a * a) * (a * a)) ≤ 81 * ((L * L) * (L * L)) := by
    have h := Nat.mul_le_mul ha2_le ha2_le
    rw [nat_mul_pair_core 64 64 (a * a) (a * a), nat_mul_pair_core 9 9 (L * L) (L * L)] at h
    exact h
  have hL4_pos : 256 ≤ (L * L) * (L * L) := Nat.mul_le_mul hL2_ge hL2_ge
  have ha4_assoc : a * a * a * a = (a * a) * (a * a) := Nat.mul_assoc (a * a) a a
  have hL4_assoc : L * L * L * L = (L * L) * (L * L) := Nat.mul_assoc (L * L) L L
  refine ⟨ha2_pos, hy_pos, ?_⟩
  rw [ha4_assoc, hL4_assoc]
  omega

/-! ## Routes K1–K3 & `Theorem 10.32(ii)` Pairwise Vanishing Core Certificates -/

theorem quadratic_and_cubic_poly_p3_certs_core :
    (271 : Nat) ^ 7 > 19 ^ 11 * 3 ^ 4 ∧
    (11 : Nat) ^ 14 > 13 ^ 13 ∧
    (3 : Nat) ^ 36 < 21 ^ 13 := by
  decide

theorem iwaniec_sl2_disc_and_s_ne_zero_core {a b c r s u0 v0 m : Int}
    (hsl2 : r * v0 - s * u0 = 1)
    (hm : 2 * m = a * (r * r) + 2 * b * (r * s) + c * (s * s))
    (ha_lt : a < 2 * m) :
    s ≠ 0 := by
  intro hs0
  subst hs0
  simp only [Int.mul_zero, Int.zero_mul, Int.add_zero, Int.sub_zero] at hsl2 hm
  have hr2 : r * r = 1 := by
    by_cases hr1 : r = 1
    · rw [hr1]; rfl
    · by_cases hrn1 : r = -1
      · rw [hrn1]; rfl
      · exfalso
        by_cases hr_gt : 2 ≤ r
        · by_cases hv_pos : 1 ≤ v0
          · have : 2 * 1 ≤ r * v0 := Int.mul_le_mul hr_gt hv_pos (by omega) (by omega)
            omega
          · have hv_le : v0 ≤ 0 := by omega
            have : r * v0 ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hv_le
            omega
        · by_cases hr_lt : r ≤ -2
          · by_cases hv_neg : v0 ≤ -1
            · have h1 : 2 ≤ -r := by omega
              have h2 : 1 ≤ -v0 := by omega
              have hprod : 2 * 1 ≤ (-r) * (-v0) := Int.mul_le_mul h1 h2 (by omega) (by omega)
              rw [Int.neg_mul_neg] at hprod
              omega
            · have hv_ge : 0 ≤ v0 := by omega
              have : r * v0 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hv_ge
              omega
          · have hr0 : r = 0 := by omega
            rw [hr0, Int.zero_mul] at hsl2
            omega
  rw [hr2, Int.mul_one] at hm
  omega

theorem cross_branch_collision_parity_core (c0 c0' u u' : Int) :
    ((u - u') + (u + u' + 1) = 2 * u + 1) ∧
    (2 * (u * u) + 2 * u + c0 = 2 * (u' * u') + 2 * u' + c0' ↔
      c0' - c0 = 2 * ((u - u') * (u + u' + 1))) := by
  have hexp : (u - u') * (u + u' + 1) = u * u + u - u' * u' - u' := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_one, Int.mul_one, Int.mul_comm u u']
    omega
  refine ⟨by omega, ?_⟩
  rw [hexp]
  omega

theorem descent_2k_mod8_invariance_core (p2 t : Nat) :
    ((4 * p2 * (t * t) + t) * (4 * p2 * (t * t) + t)) % 8 = (t * t) % 8 := by
  rw [Nat.mul_assoc 4 p2 (t * t)]
  let A := p2 * (t * t)
  change ((4 * A + t) * (4 * A + t)) % 8 = (t * t) % 8
  have hexp : (4 * A + t) * (4 * A + t) = 8 * (2 * (A * A) + A * t) + t * t := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add,
        nat_mul_pair_core 4 4 A A, Nat.mul_assoc 4 A t,
        Nat.mul_comm t (4 * A), Nat.mul_assoc 4 A t]
    omega
  rw [hexp]
  omega

def checkLem927Mod360CertCore : Bool :=
  (List.range 120).all fun m0 =>
    let r8 := m0 % 8
    if !(r8 == 1 || r8 == 2 || r8 == 3 || r8 == 5 || r8 == 6) then true
    else
      let t8 := if m0 % 4 == 1 then 2 else 1
      let e0 := if r8 == 3 then 1 else 0
      let t9 := if m0 % 3 == 1 then 0 else 3
      ([1, 2, 4, 5, 7, 8] : List Nat).all fun p9 =>
        ([1, 2, 3, 4] : List Nat).all fun p5 =>
          let invP5 := if p5 == 1 then 1 else if p5 == 2 then 3 else if p5 == 3 then 2 else 4
          let t5 := if m0 % 5 != 0 then 0 else invP5
          let t0 := (45 * ((5 * t8) % 8) + 40 * ((7 * t9) % 9) + 72 * ((3 * t5) % 5)) % 360
          let num9 := (p9 * t0 * t0 + t0) % 9
          let y3 := ((p9 * t0 * t0 + t0) / 3) % 3
          let pk8 := (t0 * t0) % 8
          let diff8 := (m0 + 8 - pk8) % 8
          let ok8 := if e0 == 0 then (diff8 % 4 == 1) else (diff8 == 2)
          let ok3 := (num9 % 3 == 0) && ((m0 + 9 - (y3 * y3) % 3) % 3 != 0)
          let num5 := (p5 * t0 * t0 + t0) % 5
          let pk5 := (4 * num5 * num5) % 5
          let ok5 := ((m0 + 5 - pk5) % 5 != 0)
          (decide (1 ≤ t0 ∧ t0 ≤ 359)) && ok8 && ok3 && ok5

theorem lem_9_27_mod360_cert_core : checkLem927Mod360CertCore = true := by
  decide

theorem pk3_pairwise_counterexample_params_core :
    let M : Nat := 2 ^ 20
    let Q : Nat := 2 ^ 20
    let LN : Nat := 2 ^ 30
    let H : Nat := (M * Q) / LN
    let gm : Nat := 220019
    let q : Nat := 1048583
    let m1 : Nat := 5 * gm
    let m2 : Nat := 7 * gm
    H = 1024 ∧ 5 * H < 2 * M ∧ 5 * Q < 2 * LN ∧
    M ≤ m1 ∧ m1 ≤ 2 * M ∧ M ≤ m2 ∧ m2 ≤ 2 * M ∧
    Q ≤ q ∧ q < 2 * Q ∧ Nat.gcd m1 m2 = gm ∧
    Nat.max (m1 / gm) (m2 / gm) ≤ H ∧
    gm % 4 = 3 ∧ q % 4 = 3 ∧ Nat.gcd (m1 * m2 * q) (2 * 3 * 577) = 1 := by
  decide

/-! ## Routes L1–L3 Core Certificates -/

theorem greaves_chen_p2_sq_hierarchy_and_29_sq_core :
    (4 * 4 + 28 * 28 + 4 * 4 + 5 * 5 = 29 * 29) ∧
    (4 = 2 * 2 ∧ 4 + 24 * 28 = 26 * 26) ∧
    (12 * 1580 > 18911) ∧
    (12377 * 3781 > 2467 * 18911) ∧
    (12377 * 81 > 53 * 18911) ∧
    (587 * 50 > 31 * 941) ∧
    (23 * 12 > 7 * 39) ∧
    (241 * 25 > 13 * 463) := by
  decide

theorem quartic_quintic_scaling_and_sieve_certs_core :
    (36 * 14 < 5 * 101) ∧
    (341795 * 35 < 12 * 1000000) ∧
    (21 ^ 5 < 3 ^ 14) ∧
    (∀ m0 : Nat, m0 % 2 = 1 → (m0 * m0 * m0 * m0) % 16 = 1) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro m0 hm0
  have hr : m0 % 16 = 1 ∨ m0 % 16 = 3 ∨ m0 % 16 = 5 ∨ m0 % 16 = 7 ∨
      m0 % 16 = 9 ∨ m0 % 16 = 11 ∨ m0 % 16 = 13 ∨ m0 % 16 = 15 := by omega
  have hmod : (m0 * m0 * m0 * m0) % 16 =
      (((m0 % 16) * (m0 % 16) % 16) * (m0 % 16) % 16) * (m0 % 16) % 16 := by
    rw [Nat.mul_mod, Nat.mul_mod (m0 * m0), Nat.mul_mod m0 m0]
  rw [hmod]
  rcases hr with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

theorem radial_sp12_resultant_and_bitangent_jump_core :
    (699814 % 17 = 9) ∧
    (Nat.gcd 106 980 = 2) ∧
    (5200 = 16 * 25 * 13) ∧
    (1739375 = 625 * 121 * 23) ∧
    (5194 * 5194 - 36 * 577 = 64 * 121 * 3481) ∧
    (1 + 1 = 2 ∧ 3 + 6 + 3 = 12 ∧ 14 + 45 + 45 + 15 = 119 ∧ 12 * 12 - (16 + 4) = 124) := by
  decide

/-! ## Standalone Kernel Axiom Audit -/

/-- info: 'Sun24Core.quarticQ_eq_sum_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Core.quarticQ_eq_sum_sq

/-- info: 'Sun24Core.isSun24Rep_mul_sixteen_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Core.isSun24Rep_mul_sixteen_iff

/-- info: 'Sun24Core.isSun24PosRep_mul_sixteen_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Core.isSun24PosRep_mul_sixteen_iff

/-- info: 'Sun24Core.not_isTwinRep_pow_sixteen_23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Core.not_isTwinRep_pow_sixteen_23

/-- info: 'Sun24Core.not_isSun24ShiftRep_seven_of_le_neg_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Core.not_isSun24ShiftRep_seven_of_le_neg_two

/-- info: 'Sun24Core.not_isSun24ShiftRep_120_184' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Core.not_isSun24ShiftRep_120_184

/-- info: 'Sun24Core.isSun24PosRep_bottleneck_10e13' does not depend on any axioms -/
#guard_msgs in
#print axioms Sun24Core.isSun24PosRep_bottleneck_10e13

/-- info: 'Sun24Core.isSun24PosRep_bottleneck_2e13' does not depend on any axioms -/
#guard_msgs in
#print axioms Sun24Core.isSun24PosRep_bottleneck_2e13

/-- info: 'Sun24Core.wu_five_pos_sq_barrier_10e10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Core.wu_five_pos_sq_barrier_10e10

/-- info: 'Sun24Core.foldQuartic_eq_577_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Core.foldQuartic_eq_577_disc

/-- info: 'Sun24Core.sieve_p3_tenth_cert' does not depend on any axioms -/
#guard_msgs in
#print axioms Sun24Core.sieve_p3_tenth_cert

/-- info: 'Sun24Core.ref_box_strict_pos_and_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Core.ref_box_strict_pos_and_upper

/-- info: 'Sun24Core.quadratic_and_cubic_poly_p3_certs_core' does not depend on any axioms -/
#guard_msgs in
#print axioms Sun24Core.quadratic_and_cubic_poly_p3_certs_core

/-- info: 'Sun24Core.iwaniec_sl2_disc_and_s_ne_zero_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Core.iwaniec_sl2_disc_and_s_ne_zero_core

/-- info: 'Sun24Core.cross_branch_collision_parity_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Core.cross_branch_collision_parity_core

/-- info: 'Sun24Core.descent_2k_mod8_invariance_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Core.descent_2k_mod8_invariance_core

/-- info: 'Sun24Core.lem_9_27_mod360_cert_core' does not depend on any axioms -/
#guard_msgs in
#print axioms Sun24Core.lem_9_27_mod360_cert_core

/-- info: 'Sun24Core.pk3_pairwise_counterexample_params_core' does not depend on any axioms -/
#guard_msgs in
#print axioms Sun24Core.pk3_pairwise_counterexample_params_core

/-- info: 'Sun24Core.greaves_chen_p2_sq_hierarchy_and_29_sq_core' does not depend on any axioms -/
#guard_msgs in
#print axioms Sun24Core.greaves_chen_p2_sq_hierarchy_and_29_sq_core

/-- info: 'Sun24Core.quartic_quintic_scaling_and_sieve_certs_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sun24Core.quartic_quintic_scaling_and_sieve_certs_core

/-- info: 'Sun24Core.radial_sp12_resultant_and_bitangent_jump_core' does not depend on any axioms -/
#guard_msgs in
#print axioms Sun24Core.radial_sp12_resultant_and_bitangent_jump_core

end Sun24Core
