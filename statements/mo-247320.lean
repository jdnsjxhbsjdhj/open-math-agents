import Mathlib

/-!
# A use of the moduli stack of elliptic curves: supersingular curves exist in every characteristic p ≥ 5

Source: https://mathoverflow.net/questions/247320

The post asks for a situation in which the geometry of a moduli stack is used, for a problem that can be explained to
undergraduates, and whether one can guarantee the existence of curves with certain properties from divisors
on the moduli stack given by codimension one conditions. This file carries out one such argument in full.

The stack is the compactified moduli stack of elliptic curves away from the characteristics 2 and 3, the
weighted projective line P(4, 6). A point is a pair (a, b) ≠ (0, 0), the curve y² = x³ + a x + b, up to the scaling
(u⁴ a, u⁶ b). The curve is elliptic if 4 a³ + 27 b² ≠ 0, and the only other point is the nodal curve (-3, 2), the cusp.
A codimension one condition is the vanishing of a form `F` in a, b that is weighted homogeneous of some weight k.

`main` states:
1. The automorphism group of a point has order 6 for a = 0, order 4 for b = 0 and order 2 otherwise.
2. (The degree of a divisor.) A nonzero form of weight k has k / 24 zeros, when each zero is divided by the order of the
   automorphism group: F = c a^α b^β ∏ (a³ - l b²) with k / 24 = α / 6 + β / 4 + (number of the factors l) / 2.
3. (The strategy.) So a codimension one condition of positive weight that fails at the cusp holds for some elliptic curve.
4. (The condition.) For a prime p ≥ 5 there is a form of weight p - 1 (the Hasse invariant) that is not zero at the cusp,
   and such that an elliptic curve over an algebraic closure of the field with p elements on which it vanishes has no point
   of order p.
5. (The result.) For every prime p ≥ 5 there is an elliptic curve over the algebraic closure of the field with p elements
   that has no point of order p, that is, a supersingular elliptic curve.
-/

namespace OMA.S_mo_247320

/-- A form of weight `k` on the weighted projective line P(4, 6). -/
def IsForm {K : Type} [Field K] (F : MvPolynomial (Fin 2) K) (k : ℕ) : Prop :=
  MvPolynomial.IsWeightedHomogeneous (![4, 6] : Fin 2 → ℕ) F k

/-- The value of a form at the curve y² = x³ + a x + b. -/
noncomputable def val {K : Type} [Field K] (F : MvPolynomial (Fin 2) K) (a b : K) : K := MvPolynomial.eval ![a, b] F

/-- The curve y² = x³ + a x + b. -/
def curve {K : Type} [Field K] (a b : K) : WeierstrassCurve K := ⟨0, 0, 0, a, b⟩

/-- The condition that the curve y² = x³ + a x + b is elliptic. -/
def Smooth {K : Type} [Field K] (a b : K) : Prop := 4 * a ^ 3 + 27 * b ^ 2 ≠ 0

theorem main :
    (∀ (K : Type) [Field K] [IsAlgClosed K], (2 : K) ≠ 0 → (3 : K) ≠ 0 →
      -- 1. automorphisms
      (∀ a b : K, (a ≠ 0 ∨ b ≠ 0) → (b = 0 → Nat.card {u : Kˣ // (u : K) ^ 4 * a = a ∧ (u : K) ^ 6 * b = b} = 4) ∧
        (a = 0 → Nat.card {u : Kˣ // (u : K) ^ 4 * a = a ∧ (u : K) ^ 6 * b = b} = 6) ∧
        (a ≠ 0 → b ≠ 0 → Nat.card {u : Kˣ // (u : K) ^ 4 * a = a ∧ (u : K) ^ 6 * b = b} = 2)) ∧
      -- 2. the degree
      (∀ (F : MvPolynomial (Fin 2) K) (k : ℕ), F ≠ 0 → IsForm F k →
        ∃ (c : K) (α β : ℕ) (S : Multiset K), c ≠ 0 ∧ 0 ∉ S ∧
          (∀ a b, val F a b = c * a ^ α * b ^ β * (S.map fun l => a ^ 3 - l * b ^ 2).prod) ∧
          (k : ℚ) / 24 = α / 6 + β / 4 + S.card / 2) ∧
      -- 3. the strategy
      (∀ (F : MvPolynomial (Fin 2) K) (k : ℕ), IsForm F k → 0 < k → val F (-3) 2 ≠ 0 →
        ∃ a b, Smooth a b ∧ val F a b = 0)) ∧
    (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      ∀ (K : Type) [Field K] [DecidableEq K] [Algebra (ZMod p) K] [IsAlgClosure (ZMod p) K],
      -- 4. the condition
      (∃ F : MvPolynomial (Fin 2) K, IsForm F (p - 1) ∧ val F (-3) 2 ≠ 0 ∧
        ∀ a b, Smooth a b → val F a b = 0 → ∀ P : (curve a b).toAffine.Point, p • P = 0 → P = 0) ∧
      -- 5. the result
      (∃ a b : K, Smooth a b ∧ ∀ P : (curve a b).toAffine.Point, p • P = 0 → P = 0)) := by
  sorry

end OMA.S_mo_247320
