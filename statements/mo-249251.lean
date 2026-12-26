import Mathlib

/-!
# Connes' homotopy group of the circle with matrix coefficients is not trivial

Source: https://mathoverflow.net/questions/249251

For a locally compact pointed space (X, x0) the post considers homotopy classes of morphisms
C_0(X, x0) → M_k(C_0(Rⁿ)), where C_0(X, x0) is the algebra of the functions in C_0(X) that vanish at x0. For k = 1 these
are the usual homotopy groups, and the post recalls the example π_{3,2}(S¹) ≠ 0, although π_3(S¹) = 0.

`Mor X x0 n k` is the set of star homomorphisms, `Homotopic` is a path of star homomorphisms that is continuous at each
element of the algebra. The statement is the example: some morphism for the circle, n = 3 and k = 2 is not homotopic
to the zero morphism, which is the class of the constant map.
-/

namespace OMA.S_mo_249251

open scoped ZeroAtInfty

/-- Functions in `C_0(X)` that vanish at the base point. -/
def pointed (X : Type) [TopologicalSpace X] (x0 : X) : NonUnitalStarSubalgebra ℂ C₀(X, ℂ) where
  carrier := {f | f x0 = 0}
  add_mem' := by intro f g hf hg; change f x0 + g x0 = 0; rw [hf, hg, add_zero]
  zero_mem' := rfl
  mul_mem' := by intro f g hf hg; change f x0 * g x0 = 0; rw [hf, zero_mul]
  smul_mem' := by intro c f hf; change c * f x0 = 0; rw [hf, mul_zero]
  star_mem' := by intro f hf; change star (f x0) = 0; rw [hf, star_zero]

/-- `M_k(C_0(Rⁿ))`. -/
abbrev Coef (n k : ℕ) := CStarMatrix (Fin k) (Fin k) C₀(EuclideanSpace ℝ (Fin n), ℂ)

abbrev Mor (X : Type) [TopologicalSpace X] (x0 : X) (n k : ℕ) := pointed X x0 →⋆ₙₐ[ℂ] Coef n k

def Homotopic {X : Type} [TopologicalSpace X] {x0 : X} {n k : ℕ} (φ ψ : Mor X x0 n k) : Prop :=
  ∃ Φ : unitInterval → Mor X x0 n k, (∀ f, Continuous fun t => Φ t f) ∧ Φ 0 = φ ∧ Φ 1 = ψ

theorem main : ∃ φ : Mor Circle 1 3 2, ¬ Homotopic φ 0 := by
  sorry

end OMA.S_mo_249251
