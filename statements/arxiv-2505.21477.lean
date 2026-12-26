import Mathlib

/-!
# An intersection of two quadrics which is smooth along a rational line is rational

Source: https://arxiv.org/abs/2505.21477
Credit: @Kay0k1

The article gives smooth intersections of two quadrics in P^5 over real Puiseux series which are not stably rational, but whose real
points are connected.  It is open to find such examples over the real numbers.

main is an obstruction for the search.  Let K be any field and let X in P^(n+1) be given by two quadratic forms in n + 2 variables
(n = 4 for P^5).  If X contains a line L defined over K and X is smooth at the K-points of L, then the projection from L is a
birational map from X to P^(n-1), with an inverse given by explicit cubic forms with coefficients in K.  So an example which is not
stably rational over the real numbers contains no real line.
-/

namespace OMA.S_arxiv_2505_21477

open MvPolynomial

/-- The Jacobian criterion at a vector v: the differentials of the two quadratic forms at v are linearly independent. -/
def SmoothAt {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (q₁ q₂ : QuadraticForm K V) (v : V) : Prop :=
  ∀ a b : K, (∀ w, a * QuadraticMap.polar q₁ v w + b * QuadraticMap.polar q₂ v w = 0) → a = 0 ∧ b = 0

/-- The polynomial map with components F. -/
noncomputable def polyMap {K : Type*} [Field K] {n N : ℕ} (F : Fin N → MvPolynomial (Fin n) K) (y : Fin n → K) : Fin N → K :=
  fun i => eval y (F i)

theorem main : ∀ (K : Type) [Field K] (n : ℕ) (q₁ q₂ : QuadraticForm K (Fin (n + 2) → K)) (L : Submodule K (Fin (n + 2) → K)),
    -- L is a line in projective space, contained in X, and X is smooth at its K-points
    Module.finrank K L = 2 → (∀ l ∈ L, q₁ l = 0 ∧ q₂ l = 0) → (∀ l ∈ L, l ≠ 0 → SmoothAt q₁ q₂ l) →
    -- p is the projection from L, F is given by cubic forms, and D is a quadratic form which is not zero everywhere
    ∃ (p : (Fin (n + 2) → K) →ₗ[K] (Fin n → K)) (F : Fin (n + 2) → MvPolynomial (Fin n) K) (D : MvPolynomial (Fin n) K),
      LinearMap.ker p = L ∧ Function.Surjective p ∧ (∀ i, (F i).IsHomogeneous 3) ∧ D.IsHomogeneous 2 ∧ (∃ y, eval y D ≠ 0) ∧
      -- F maps to X, and p after F is the identity of the projective space where D is not zero
      (∀ y, q₁ (polyMap F y) = 0 ∧ q₂ (polyMap F y) = 0 ∧ p (polyMap F y) = eval y D • y) ∧
      -- F after p is the identity of X where D(p v) is not zero
      (∀ v, q₁ v = 0 → q₂ v = 0 → polyMap F (p v) = eval (p v) D • v) := by
  sorry

end OMA.S_arxiv_2505_21477
