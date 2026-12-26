import Mathlib

/-!
# Chromatic height one: the cohomology of the full Morava stabilizer group and the stems 2n - 1

Source: https://mathoverflow.net/questions/268854

The post asks whether chromatic techniques have been used to compute stable homotopy groups of spheres, and whether the
identification of the `K(n)`-local sphere with the homotopy fixed points of `E_n` under the full Morava stabilizer group
`G_n` has helped at all. This file carries out the algebra of this method at height one, at every prime.

At height one the group `G_1` is the group `ℤ_p^×` of `p`-adic units, `E_1` is `p`-complete K-theory, and `π_(2n)(E_1)` is
`ℤ_p` with `u` acting by multiplication with `u ^ n`. The homotopy fixed point spectral sequence starts with the continuous
cohomology of `ℤ_p^×` with these coefficients. The group `H1 p n` contributes to the stem `2n - 1`.

`main` states, for each integer `n ≠ 0`, that there are no nonzero invariants and that `H1 p n` is cyclic of order `p ^ E p n`
for an explicit exponent `E p n`. So for each prime `p` it is nonzero for infinitely many `n`, and it vanishes for
`p > n + 1` if `n` is positive. In the stems 3, 7, 11 the product of the orders over all primes is 24, 240, 504, the orders of
the stable homotopy groups of spheres in these stems.
-/

namespace OMA.S_mo_268854

/-- Continuous crossed homomorphisms from `ℤ_p^×` to `ℤ_p` with the action by `n`-th powers. -/
def Z1 (p : ℕ) [Fact p.Prime] (n : ℤ) : AddSubgroup (ℤ_[p]ˣ → ℤ_[p]) where
  carrier := {c | Continuous c ∧ ∀ u v, c (u * v) = c u + ((u ^ n : ℤ_[p]ˣ) : ℤ_[p]) * c v}
  zero_mem' := ⟨continuous_const, fun u v => by simp⟩
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun u v => by
    simp only [Pi.add_apply, ha.2 u v, hb.2 u v]; ring⟩
  neg_mem' := fun {a} ha => ⟨ha.1.neg, fun u v => by
    simp only [Pi.neg_apply, ha.2 u v]; ring⟩

/-- Principal crossed homomorphisms. -/
def B1 (p : ℕ) [Fact p.Prime] (n : ℤ) : AddSubgroup (Z1 p n) where
  carrier := {c | ∃ x : ℤ_[p], ∀ u, c.1 u = ((u ^ n : ℤ_[p]ˣ) : ℤ_[p]) * x - x}
  zero_mem' := ⟨0, fun u => by simp⟩
  add_mem' := fun {a b} ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x + y, fun u => by
    simp only [AddSubgroup.coe_add, Pi.add_apply, hx u, hy u]; ring⟩
  neg_mem' := fun {a} ⟨x, hx⟩ => ⟨-x, fun u => by
    simp only [AddSubgroup.coe_neg, Pi.neg_apply, hx u]; ring⟩

/-- The first continuous cohomology group of `ℤ_p^×` with coefficients in `π_(2n)` of `p`-complete K-theory. -/
abbrev H1 (p : ℕ) [Fact p.Prime] (n : ℤ) : Type := Z1 p n ⧸ B1 p n

/-- The exponent of the order of `H1 p n`. -/
def E (p : ℕ) (n : ℤ) : ℕ :=
  if p = 2 then (if Even n then 2 + padicValInt 2 n else 1)
  else if ((p : ℤ) - 1) ∣ n then 1 + padicValInt p n else 0

theorem main :
    -- the cohomology in degrees 0 and 1
    (∀ (p : ℕ) [Fact p.Prime] (n : ℤ), n ≠ 0 →
      (∀ x : ℤ_[p], (∀ u : ℤ_[p]ˣ, ((u ^ n : ℤ_[p]ˣ) : ℤ_[p]) * x = x) → x = 0) ∧
      Nonempty (H1 p n ≃+ ZMod (p ^ E p n))) ∧
    -- for each prime there are contributions in infinitely many stems
    (∀ (p : ℕ) [Fact p.Prime] (k : ℤ), k ≠ 0 → p ∣ Nat.card (H1 p (((p : ℤ) - 1) * k))) ∧
    -- in a given stem only finitely many primes contribute
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 0 < n → n + 1 < p → Subsingleton (H1 p n)) ∧
    -- the stems 3, 7, 11
    (∀ [Fact (Nat.Prime 2)] [Fact (Nat.Prime 3)] [Fact (Nat.Prime 5)] [Fact (Nat.Prime 7)],
      Nat.card (H1 2 2) * Nat.card (H1 3 2) = 24 ∧
      Nat.card (H1 2 4) * Nat.card (H1 3 4) * Nat.card (H1 5 4) = 240 ∧
      Nat.card (H1 2 6) * Nat.card (H1 3 6) * Nat.card (H1 5 6) * Nat.card (H1 7 6) = 504) := by
  sorry

end OMA.S_mo_268854
