/-
Copyright (c) 2026 green87945. Released under the Apache 2.0 license.
-/
import OMAStatements.S_oeis_a343897

/-! The slice y = 2z gives a binary quadratic equation. Its z = 1 solutions
form two Pell orbits. For a prime total p, the whole slice requires 1141 to
be a square modulo p. Homogeneity reduces the remaining problem to primes.
The reduction to primes is recorded in OEIS A343897 by Zhi-Wei Sun. -/
namespace OMA.R_oeis_a343897_R2

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → IsSquare (1141 : ZMod p) →
    (∀ a k : ℕ, (a = 1 ∨ a = 5) → p ≠ 2 * ((fun w : ℕ × ℕ => (28 * w.1 + 3 * w.2, 9 * w.1 + w.2))^[k] (a, 2)).1 + 3) →
    (∃ x z s : ℕ, 0 < x ∧ 1 < z ∧ p = 2 * x + 3 * z ∧ s^2 = 93 * x^2 + 76 * z^2) ∨
    (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ p = 2 * x + y + z ∧ y ≠ 2 * z ∧
      IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2))

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → ¬ IsSquare (1141 : ZMod p) →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ p = 2 * x + y + z ∧ y ≠ 2 * z ∧
      IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2)

theorem orbit_balance {a : ℕ} (ha : a = 1 ∨ a = 5) (k : ℕ) :
    let w := (fun w : ℕ × ℕ => (28 * w.1 + 3 * w.2, 9 * w.1 + w.2))^[k] (a, 2)
    0 < w.1 ∧ w.2^2 + 9 * w.1 * w.2 = 3 * w.1^2 + 19 := by
  induction k with
  | zero => rcases ha with rfl | rfl <;> decide
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    obtain ⟨hx, hn⟩ := ih
    dsimp only
    constructor
    · positivity
    · nlinarith only [hn]

private theorem slice_witness {x z s : ℕ} (hx : 0 < x) (hz : 0 < z)
    (hs : s^2 = 93 * x^2 + 76 * z^2) :
    ∃ X Y Z : ℕ, 0 < X ∧ 0 < Y ∧ 0 < Z ∧ (2 * x + 3 * z) = 2 * X + Y + Z ∧
      IsSquare (16 * X ^ 2 * Y ^ 2 + 19 * Y ^ 2 * Z ^ 2 + 29 * Z ^ 2 * X ^ 2) := by
  refine ⟨x, 2 * z, z, hx, by omega, hz, by ring, z * s, ?_⟩
  nlinarith only [congrArg (fun b : ℕ => z^2 * b) hs]

private theorem orbit_witness {a : ℕ} (ha : a = 1 ∨ a = 5) (k : ℕ) :
    let w := (fun w : ℕ × ℕ => (28 * w.1 + 3 * w.2, 9 * w.1 + w.2))^[k] (a, 2)
    ∃ X Y Z : ℕ, 0 < X ∧ 0 < Y ∧ 0 < Z ∧ (2 * w.1 + 3) = 2 * X + Y + Z ∧
      IsSquare (16 * X ^ 2 * Y ^ 2 + 19 * Y ^ 2 * Z ^ 2 + 29 * Z ^ 2 * X ^ 2) := by
  let w := (fun w : ℕ × ℕ => (28 * w.1 + 3 * w.2, 9 * w.1 + w.2))^[k] (a, 2)
  obtain ⟨hx, hn⟩ := orbit_balance ha k
  change 0 < w.1 at hx
  change w.2^2 + 9 * w.1 * w.2 = 3 * w.1^2 + 19 at hn
  exact slice_witness (z := 1) (s := 9 * w.1 + 2 * w.2) hx (by decide) (by nlinarith only [hn])

/-- Successive first coordinates obey a scalar recurrence, and grow strictly.
This gives the two infinite families without computing any square roots. -/
theorem orbit_recurrence {a : ℕ} (ha : a = 1 ∨ a = 5) (k : ℕ) :
    let f := (fun w : ℕ × ℕ => (28 * w.1 + 3 * w.2, 9 * w.1 + w.2))
    let w := f^[k] (a, 2)
    w.1 < (f w).1 ∧ (f (f w)).1 + w.1 = 29 * (f w).1 := by
  dsimp only
  have hx := (orbit_balance ha k).1
  constructor
  · omega
  · ring

/-- Descent for the norm equation in integral coordinates (x, v),
where its square root is 9x + 2v. -/
private theorem descend {x v : ℕ} (hx : 0 < x) (hn : v^2 + 9 * x * v = 3 * x^2 + 19) :
    ∃ a k : ℕ, (a = 1 ∨ a = 5) ∧ (fun w : ℕ × ℕ => (28 * w.1 + 3 * w.2, 9 * w.1 + w.2))^[k] (a, 2) = (x, v) := by
  induction x using Nat.strong_induction_on generalizing v with
  | _ x ih =>
    by_cases small : x ≤ 13
    · have hvlt : v < 24 := by
        by_contra! h
        have h1 := Nat.mul_self_le_mul_self small
        have h2 := Nat.mul_self_le_mul_self h
        nlinarith only [hn, h1, h2, Nat.zero_le (9 * x * v)]
      have tab : ∀ u : Fin 14, ∀ w : Fin 24, 0 < u.val → w.val^2 + 9 * u.val * w.val = 3 * u.val^2 + 19 → (u.val = 1 ∨ u.val = 5) ∧ w.val = 2 := by decide
      obtain ⟨hs, hv⟩ := tab ⟨x, by omega⟩ ⟨v, hvlt⟩ hx hn
      change v = 2 at hv
      subst v
      exact ⟨x, 0, hs, rfl⟩
    · have hv : 0 < v := by
        by_contra! h
        have he : v = 0 := by omega
        simp [he] at hn
      have lowerX : 3 * v < x := by
        by_contra! h
        have bad := Nat.mul_le_mul_right (28 * x + 3 * v) h
        have sq := Nat.mul_self_le_mul_self (show 14 ≤ x by omega)
        nlinarith only [hn, bad, sq]
      have lowerV : 9 * x ≤ 28 * v := by
        by_contra! h
        have bad := Nat.mul_le_mul_right (28 * v + 261 * x) (Nat.le_of_lt h)
        nlinarith only [hn, bad, Nat.zero_le (x * x)]
      let X := x - 3 * v
      let V := 28 * v - 9 * x
      have hXa : X + 3 * v = x := by dsimp [X]; omega
      have hVa : V + 9 * x = 28 * v := by dsimp [V]; omega
      have ex : 28 * X + 3 * V = x := by omega
      have ev : 9 * X + V = v := by omega
      have hb : (9 * X + V)^2 + 9 * (28 * X + 3 * V) * (9 * X + V) = 3 * (28 * X + 3 * V)^2 + 19 := by rwa [ex, ev]
      have hN : V^2 + 9 * X * V = 3 * X^2 + 19 := by nlinarith only [hb]
      obtain ⟨a, k, ha, hk⟩ := ih X (by omega) (v:=V) (by omega) hN
      refine ⟨a, k + 1, ha,?_⟩
      rw [Function.iterate_succ_apply', hk]
      exact Prod.ext ex ev

/-- All positive solutions for y = 2, z = 1 have one of the two displayed seeds. -/
theorem unit_slice_complete {x s : ℕ} (hx : 0 < x) (hs : s^2 = 93 * x^2 + 76) :
    ∃ a k : ℕ, (a = 1 ∨ a = 5) ∧ ((fun w : ℕ × ℕ => (28 * w.1 + 3 * w.2, 9 * w.1 + w.2))^[k] (a, 2)).1 = x := by
  have hle : 9 * x ≤ s := by
    by_contra! h
    have hh := Nat.mul_self_le_mul_self (Nat.le_of_lt h)
    nlinarith only [hs, hh, Nat.zero_le (x * x)]
  have parity (n : ℕ) : n^2 % 2 = n % 2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h]
  have eqmod := congrArg (fun n : ℕ => n % 2) hs
  change s^2 % 2 = (93 * x^2 + 76) % 2 at eqmod
  have es := parity s
  have ex := parity x
  let v := (s - 9 * x)/2
  have hsv : s = 9 * x + 2 * v := by dsimp [v]; omega
  rw [hsv] at hs
  have hnorm : v^2 + 9 * x * v = 3 * x^2 + 19 := by nlinarith only [hs]
  obtain ⟨a, k, ha, h⟩ := descend hx hnorm
  exact ⟨a, k, ha, congrArg Prod.fst h⟩

/-- A prime total admitting any representation on y = 2z must pass this local test. -/
theorem slice_residue {p x z : ℕ} (hp : p.Prime) (hz : 0 < z) (hn : p = 2 * x + 3 * z)
    (hs : IsSquare (16 * x^2 * (2 * z)^2 + 19 * (2 * z)^2 * z^2 + 29 * z^2 * x^2)) :
    IsSquare (1141 : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hz0 : (z : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff z p).mp h
    have := Nat.le_of_dvd hz hd
    omega
  have pe : (2 : ZMod p) * x + 3 * z = 0 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hn.symm
    simpa using h
  obtain ⟨t, ht⟩ := hs
  have eqNat : t^2 = z^2 * (93 * x^2 + 76 * z^2) := by nlinarith only [ht]
  have sq : (t : ZMod p)^2 = (z : ZMod p)^2 * (93 * (x : ZMod p)^2 + 76 * (z : ZMod p)^2) := by
    simpa using congrArg (fun n : ℕ => (n : ZMod p)) eqNat
  have eql : (2 * (t : ZMod p))^2 = 1141 * (z : ZMod p)^4 := by
    linear_combination 4 * sq + 93 * (z : ZMod p)^2 * (2 * (x : ZMod p) - 3 * z) * pe
  refine ⟨(2 * (t : ZMod p))/(z : ZMod p)^2, ?_⟩
  field_simp [hz0]
  linear_combination -eql

/-- The two residual prime tasks are necessary as well as sufficient.
In the admissible class, z = 1 was exhausted by the Pell descent. In the
nonresidue class no solution can have y = 2z, even when z is larger. -/
theorem prime_tasks_necessary
    (h : ∀ p : ℕ, p.Prime → 3 < p → ∃ X Y Z : ℕ, 0 < X ∧ 0 < Y ∧ 0 < Z ∧ p = 2 * X + Y + Z ∧
      IsSquare (16 * X ^ 2 * Y ^ 2 + 19 * Y ^ 2 * Z ^ 2 + 29 * Z ^ 2 * X ^ 2)) : H1 ∧ H2 := by
  constructor
  · intro p hp hp3 _ hout
    obtain ⟨x, y, z, hx, hy, hz, eqn, square⟩ := h p hp hp3
    by_cases hslice : y = 2 * z
    · subst y
      obtain ⟨t, ht⟩ := square
      have hn : t^2 = z^2 * (93 * x^2 + 76 * z^2) := by nlinarith only [ht]
      have hzdiv : z ∣ t := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨_, hn⟩
      obtain ⟨s, rfl⟩ := hzdiv
      have hsq : s^2 = 93 * x^2 + 76 * z^2 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < z^2 by positivity)
        nlinarith only [hn]
      have heq : p = 2 * x + 3 * z := by omega
      by_cases unit : z = 1
      · subst z
        obtain ⟨a, k, ha, he⟩ := unit_slice_complete hx (by simpa using hsq)
        exact False.elim (hout a k ha (by rw [he]; omega))
      · exact Or.inl ⟨x, z, s, hx, by omega, heq, hsq⟩
    · exact Or.inr ⟨x, y, z, hx, hy, hz, eqn, hslice, square⟩
  · intro p hp hp3 hlocal
    obtain ⟨x, y, z, hx, hy, hz, eqn, square⟩ := h p hp hp3
    refine ⟨x, y, z, hx, hy, hz, eqn,?_, square⟩
    intro hslice
    subst y
    exact hlocal (slice_residue hp hz (by omega) square)

private theorem scale {n d : ℕ} (hd : 0 < d) (hn : ∃ X Y Z : ℕ, 0 < X ∧ 0 < Y ∧ 0 < Z ∧ n = 2 * X + Y + Z ∧
      IsSquare (16 * X ^ 2 * Y ^ 2 + 19 * Y ^ 2 * Z ^ 2 + 29 * Z ^ 2 * X ^ 2)) :
    ∃ X Y Z : ℕ, 0 < X ∧ 0 < Y ∧ 0 < Z ∧ (d * n) = 2 * X + Y + Z ∧
      IsSquare (16 * X ^ 2 * Y ^ 2 + 19 * Y ^ 2 * Z ^ 2 + 29 * Z ^ 2 * X ^ 2) := by
  obtain ⟨x, y, z, hx, hy, hz, rfl, t, ht⟩ := hn
  refine ⟨d * x, d * y, d * z, by positivity, by positivity, by positivity, by ring, d^2 * t,?_⟩
  nlinarith only [congrArg (fun b : ℕ => d^4 * b) ht]

private theorem prime_case (h1 : H1) (h2 : H2) {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ∃ X Y Z : ℕ, 0 < X ∧ 0 < Y ∧ 0 < Z ∧ p = 2 * X + Y + Z ∧
      IsSquare (16 * X ^ 2 * Y ^ 2 + 19 * Y ^ 2 * Z ^ 2 + 29 * Z ^ 2 * X ^ 2) := by
  by_cases inside : ∃ a k : ℕ, (a = 1 ∨ a = 5) ∧ p = 2 * ((fun w : ℕ × ℕ => (28 * w.1 + 3 * w.2, 9 * w.1 + w.2))^[k] (a, 2)).1 + 3
  · obtain ⟨a, k, ha, he⟩ := inside
    rw [he]
    exact orbit_witness ha k
  have hout : ∀ a k : ℕ, (a = 1 ∨ a = 5) → p ≠ 2 * ((fun w : ℕ × ℕ => (28 * w.1 + 3 * w.2, 9 * w.1 + w.2))^[k] (a, 2)).1 + 3 := fun a k ha he => inside ⟨a, k, ha, he⟩
  have drop (h : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ p = 2 * x + y + z ∧ y ≠ 2 * z ∧
    IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2)) : ∃ X Y Z : ℕ, 0 < X ∧ 0 < Y ∧ 0 < Z ∧ p = 2 * X + Y + Z ∧
    IsSquare (16 * X ^ 2 * Y ^ 2 + 19 * Y ^ 2 * Z ^ 2 + 29 * Z ^ 2 * X ^ 2) := by
    obtain ⟨x, y, z, hx, hy, hz, eqn, _, sq⟩ := h
    exact ⟨x, y, z, hx, hy, hz, eqn, sq⟩
  by_cases hlocal : IsSquare (1141 : ZMod p)
  · rcases h1 p hp hp3 hlocal hout with ⟨x, z, s, hx, hz, eqn, sq⟩ | other
    · rw [eqn]
      exact slice_witness hx (by omega) sq
    · exact drop other
  · exact drop (h2 p hp hp3 hlocal)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a343897.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hp : n.Prime
    · exact prime_case h1 h2 hp hn
    obtain ⟨d, ⟨e, he⟩, hd, hlt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
    have he2 : 2 ≤ e := by
      by_contra! h
      interval_cases e <;> simp_all
    have helt : e < n := calc
      e < 2 * e := by omega
      _ ≤ d * e := Nat.mul_le_mul_right e hd
      _ = n := he.symm
    by_cases e4 : 3 < e
    · rw [he]
      exact scale (by omega : 0 < d) (ih e helt e4)
    by_cases d4 : 3 < d
    · rw [he, Nat.mul_comm]
      exact scale (by omega : 0 < e) (ih d hlt d4)
    have small : n = 4 ∨ n = 6 ∨ n = 9 := by
      interval_cases d <;> interval_cases e <;> omega
    rcases small with rfl | rfl | rfl
    · exact ⟨1, 1, 1, by decide, by decide, by decide, by decide, 8, by decide⟩
    · exact ⟨1, 2, 2, by decide, by decide, by decide, by decide, 22, by decide⟩
    · exact ⟨2, 4, 1, by decide, by decide, by decide, by decide, 38, by decide⟩

end OMA.R_oeis_a343897_R2
