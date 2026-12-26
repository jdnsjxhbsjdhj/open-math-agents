import Mathlib

/-!
# Riemann-Roch for rational function fields of arbitrary transcendence degree

Source: https://mathoverflow.net/questions/58291

The question asks for a generalization of divisors, Riemann-Roch and the genus from function fields in one
variable to function fields of arbitrary transcendence degree over an arbitrary field. The theorem gives it for the
purely transcendental fields k(x_i), i in σ, for every field k and every index type σ, with
the divisors of projective space: the finite places are the irreducible polynomials up to units, and there is one place at
infinity, where the order of a function is minus its degree.

Principal divisors exist and have degree zero. For n variables the space L(D) has the dimension of the space of
polynomials of degree at most deg D, and with W = -(n + 1) times the place at infinity one has
l(D) + (-1)^n l(W - D) = binomial (deg D + n, n) for every divisor D.
For n = 1 this is l(D) - l(W - D) = deg D + 1, the theorem for genus 0. For infinitely many
variables the spaces L(D) are infinite dimensional as soon as deg D is positive.
-/

namespace OMA.S_mo_58291

/-- The polynomial ring over k in the variables σ. -/
abbrev Poly (σ k : Type) [Field k] : Type := MvPolynomial σ k

/-- The rational function field over k in the variables σ. -/
abbrev Fun (σ k : Type) [Field k] : Type := FractionRing (Poly σ k)

/-- The finite places: irreducible polynomials up to units. -/
abbrev Place (σ k : Type) [Field k] : Type := {q : Associates (Poly σ k) // Irreducible q}

variable {σ k : Type} [Field k]

/-- An equation of a finite place. -/
noncomputable def eqn (q : Place σ k) : Poly σ k := Quot.out q.1

/-- The order of a rational function at a finite place. -/
noncomputable def ord (q : Place σ k) (f : Fun σ k) : ℤ :=
  (multiplicity (eqn q) (IsFractionRing.num (Poly σ k) f) : ℤ) -
    multiplicity (eqn q) (IsFractionRing.den (Poly σ k) f : Poly σ k)

/-- The order of a rational function at the place at infinity: minus its degree. -/
noncomputable def ordInf (f : Fun σ k) : ℤ :=
  ((IsFractionRing.den (Poly σ k) f : Poly σ k).totalDegree : ℤ) -
    (IsFractionRing.num (Poly σ k) f).totalDegree

/-- Divisors: integer coefficients on the finite places, almost all zero, and one at infinity. -/
abbrev Div (σ k : Type) [Field k] : Type := (Place σ k →₀ ℤ) × ℤ

/-- The degree of a divisor. A finite place has the degree of its equation. -/
noncomputable def deg (D : Div σ k) : ℤ := (D.1.sum fun q c => c * (eqn q).totalDegree) + D.2

/-- The Riemann-Roch space: zero and the functions f with div f + D effective. -/
def L (D : Div σ k) : Set (Fun σ k) :=
  {f | f = 0 ∨ (∀ q, 0 ≤ ord q f + D.1 q) ∧ 0 ≤ ordInf f + D.2}

/-- The dimension of the Riemann-Roch space over k. -/
noncomputable def l (D : Div σ k) : ℕ := Module.finrank k (Submodule.span k (L D))

/-- The canonical divisor for n variables. -/
noncomputable def W (n : ℕ) (k : Type) [Field k] : Div (Fin n) k := (0, -((n : ℤ) + 1))

theorem main : ∀ (k : Type) [Field k],
    -- principal divisors exist and have degree zero, in any number of variables
    (∀ (σ : Type) (f : Fun σ k), f ≠ 0 →
      ∃ E : Div σ k, (∀ q, E.1 q = ord q f) ∧ E.2 = ordInf f ∧ deg E = 0) ∧
    -- L(D) is a vector space, zero in negative degree and a line in degree zero
    (∀ (σ : Type) (D : Div σ k), (Submodule.span k (L D) : Set (Fun σ k)) = L D ∧
      (deg D < 0 → L D = {0}) ∧ (deg D = 0 → l D = 1)) ∧
    -- finitely many variables: the dimension, and the Riemann-Roch formula
    (∀ (n : ℕ) (D : Div (Fin n) k), Module.Finite k (Submodule.span k (L D)) ∧
      (0 ≤ deg D → l D = (n + (deg D).toNat).choose n) ∧
      (l D : ℤ) + (-1) ^ n * l (W n k - D) = Ring.choose (deg D + n) n) ∧
    -- infinitely many variables: no finite dimension in positive degree
    (∀ (σ : Type) (D : Div σ k), Infinite σ → 0 < deg D →
      ¬ Module.Finite k (Submodule.span k (L D))) := by
  sorry

end OMA.S_mo_58291
