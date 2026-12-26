import Mathlib

/- Framed functions on a surface. A loop of nondegenerate saddle germs whose Hessian rotates once has a negative eigenline which returns reversed. Every continuous unit choice of negative eigenvector along the loop changes sign, so this loop of Morse germs does not lift to a loop of framed germs, while a continuous lift over the interval exists. Scope: the local critical point model only, not a null homotopy in the global space of framed functions. -/
namespace OMA.S_mo_273396

noncomputable def hess (t : ℝ) (v : ℝ × ℝ) : ℝ :=
  Real.cos (2 * Real.pi * t) * (v.1 ^ 2 - v.2 ^ 2) + Real.sin (2 * Real.pi * t) * (2 * v.1 * v.2)

def IsFrame (v : ℝ → ℝ × ℝ) : Prop :=
  Continuous v ∧ ∀ t, (v t).1 ^ 2 + (v t).2 ^ 2 = 1 ∧ hess t (v t) = -1

theorem main : (∀ p, hess 1 p = hess 0 p) ∧
    (∃ v, IsFrame v) ∧
    (∀ v, IsFrame v → v 1 = -v 0) ∧
    ¬ ∃ v, IsFrame v ∧ v 1 = v 0 := by
  sorry

end OMA.S_mo_273396
