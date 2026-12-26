import Mathlib

/- Making the projection of S = f^{-1}(S') to the time line a Morse function is a generic condition, for a hypersurface S' cut out locally by one equation, in the model X = a finite dimensional inner product space. Here h is the composite of f with a defining function of S'. Adding an affine function a.x + c in the space variable, for almost every (a, c), makes the zero set regular and every critical point of the time projection nondegenerate: the time derivative of the equation does not vanish there and the space Hessian is invertible (by the implicit function theorem this is exactly nondegeneracy of the Hessian of t on S). Higher codimension S' and globalisation by partitions of unity are not formalised. -/
namespace OMA.S_mo_394440

open MeasureTheory
open scoped RealInnerProductSpace

/-- Gradient of the equation in the space variable. -/
noncomputable def spaceGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (h : ℝ × E → ℝ) (p : ℝ × E) : E :=
  gradient (fun y => h (p.1, y)) p.2

/-- The equation perturbed by an affine function of the space variable. -/
def perturb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : ℝ × E → ℝ) (a : E) (c : ℝ) (p : ℝ × E) : ℝ :=
  h p + ⟪a, p.2⟫ + c

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (h : ℝ × E → ℝ), ContDiff ℝ 2 h →
    ∀ᵐ q : ℝ × E ∂(volume.prod volume), ∀ p : ℝ × E, perturb h q.2 q.1 p = 0 →
      fderiv ℝ (perturb h q.2 q.1) p ≠ 0 ∧
      (spaceGrad (perturb h q.2 q.1) p = 0 →
        fderiv ℝ h p (1, 0) ≠ 0 ∧
        Function.Bijective (fderiv ℝ (fun y => spaceGrad (perturb h q.2 q.1) (p.1, y)) p.2)) := by
  sorry

end OMA.S_mo_394440
