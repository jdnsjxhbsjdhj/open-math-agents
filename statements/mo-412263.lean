import Mathlib

/- The closed immersion Hom(Y, D) into Hom(Y, X) for an ample divisor D in X, with Y the projective line, X projective
space of dimension m and D the hypersurface F = 0 of degree e. A map of degree d from the line to projective space is
given by m + 1 binary forms of degree d, that is by a coefficient vector a with (m + 1)(d + 1) entries, and it is
defined on the whole line when these forms have no common zero.

First part, positivity. The locus of coefficient vectors whose curve lies in D is cut out by d e + 1 forms of degree e
in the coefficients, that is by d e + 1 ample divisors of the projective space of coefficient vectors. Hence every
component of it has codimension at most d e + 1, and it contains a nonzero vector as soon as d e + 1 is less than
(m + 1)(d + 1). For e = 0 the divisor is empty and this last claim is not made.

Second part, failure of a Lefschetz statement. If D is the Fermat curve of degree n at least 3 in the plane, then there
are maps of every degree from the line to the plane, but every map from the line to D has degree 0. So the immersion
does not induce a surjection on connected components, although D is smooth and ample. -/
namespace OMA.S_mo_412263

open MvPolynomial

/-- Value at (s, t) of the i-th binary form of degree d with coefficient vector a. -/
def form {K : Type} [Field K] {m d : ℕ} (a : Fin (m + 1) × Fin (d + 1) → K) (s t : K) (i : Fin (m + 1)) : K :=
  ∑ j : Fin (d + 1), a (i, j) * s ^ (j : ℕ) * t ^ (d - (j : ℕ))

/-- The parametrised curve lies in the hypersurface F = 0. -/
def LiesIn {K : Type} [Field K] {m d : ℕ} (F : MvPolynomial (Fin (m + 1)) K)
    (a : Fin (m + 1) × Fin (d + 1) → K) : Prop :=
  ∀ s t : K, eval (form a s t) F = 0

/-- The binary forms have no common zero on the projective line, so that they define a morphism of degree d. -/
def IsMorphism {K : Type} [Field K] {m d : ℕ} (a : Fin (m + 1) × Fin (d + 1) → K) : Prop :=
  ∀ s t : K, (s ≠ 0 ∨ t ≠ 0) → ∃ i, form a s t i ≠ 0

theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K],
      (∀ (m d e : ℕ) (F : MvPolynomial (Fin (m + 1)) K), F.IsHomogeneous e →
        ∃ G : Fin (d * e + 1) → MvPolynomial (Fin (m + 1) × Fin (d + 1)) K,
          (∀ k, (G k).IsHomogeneous e) ∧
          (∀ a : Fin (m + 1) × Fin (d + 1) → K, LiesIn F a ↔ ∀ k, eval a (G k) = 0) ∧
          (∀ P ∈ (Ideal.span (Set.range G)).minimalPrimes, P.height ≤ (d * e + 1 : ℕ)) ∧
          (0 < e → d * e + 1 < (m + 1) * (d + 1) →
            ∃ a : Fin (m + 1) × Fin (d + 1) → K, a ≠ 0 ∧ LiesIn F a)) ∧
      (∀ n d : ℕ, 3 ≤ n →
        (∃ a : Fin (2 + 1) × Fin (d + 1) → K, IsMorphism a) ∧
        (∀ a : Fin (2 + 1) × Fin (d + 1) → K, IsMorphism a →
          LiesIn (X 0 ^ n + X 1 ^ n - X 2 ^ n) a → d = 0)) := by
  sorry

end OMA.S_mo_412263
