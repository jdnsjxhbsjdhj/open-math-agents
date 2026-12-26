import Mathlib

/-! Cones over submanifolds of the unit sphere: which cones are minimal (Takahashi).
A submanifold of the sphere of dimension d is given by a local parametrisation X defined on an open
set U of R^d. Its cone is (r, x) to r X x, of dimension d + 1. The mean curvature vector of a
parametrised submanifold is the Laplace Beltrami operator of the induced metric applied to the
parametrisation. -/

open scoped InnerProductSpace Matrix

namespace OMA.S_mo_451380

/-- Partial derivative in the coordinate direction i. -/
noncomputable def pd {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (i : ι) (f : (ι → ℝ) → G) (z : ι → ℝ) : G :=
  fderiv ℝ f z (Pi.single i 1)

/-- Induced metric of the parametrisation Ψ. -/
noncomputable def g {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (Ψ : (ι → ℝ) → EuclideanSpace ℝ (Fin n)) (z : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ⟪pd i Ψ z, pd j Ψ z⟫_ℝ

/-- Mean curvature vector: the Laplace Beltrami operator of the induced metric applied to Ψ. -/
noncomputable def meanCurv {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (Ψ : (ι → ℝ) → EuclideanSpace ℝ (Fin n)) (z : ι → ℝ) : EuclideanSpace ℝ (Fin n) :=
  (Real.sqrt (g Ψ z).det)⁻¹ • ∑ i, pd i
    (fun y => Real.sqrt (g Ψ y).det • ∑ j, (g Ψ y)⁻¹ i j • pd j Ψ y) z

/-- The cone over X. The coordinate inl is the radius. -/
def cone {d n : ℕ} (X : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n)) (z : Unit ⊕ Fin d → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  z (Sum.inl ()) • X (fun i => z (Sum.inr i))

theorem main :
    ∀ (d n : ℕ) (X : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n)) (U : Set (Fin d → ℝ)),
      IsOpen U → ContDiffOn ℝ 2 X U → (∀ x ∈ U, ‖X x‖ = 1) → (∀ x ∈ U, 0 < (g X x).det) →
      (∀ x ∈ U, ⟪X x, meanCurv X x⟫_ℝ = -(d : ℝ)) ∧
      (∀ x ∈ U, ∀ r : ℝ, 0 < r →
        meanCurv (cone X) (Sum.elim (fun _ => r) x) = r⁻¹ • (meanCurv X x + (d : ℝ) • X x)) ∧
      ((∀ x ∈ U, ∀ r : ℝ, 0 < r → meanCurv (cone X) (Sum.elim (fun _ => r) x) = 0) ↔
        ∀ x ∈ U, ∃ μ : ℝ, meanCurv X x = μ • X x) := by
  sorry

end OMA.S_mo_451380
