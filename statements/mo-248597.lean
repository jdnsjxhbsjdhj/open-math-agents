import Mathlib

/- Finite-dimensional complex determinant analogue. If the determinant of the normal operator equals a prescribed nonzero Selberg value, all compatible scalar determinants form precisely one unitary orbit. No analytic regularization or zeta evaluation is proved. -/
namespace OMA.S_mo_248597

theorem main :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℂ)
      (Z : ℂ), Z ≠ 0 → (D.conjTranspose * D).det = Z →
      ∀ w : ℂ, star w * w = Z ↔
        ∃ u : ℂ, star u * u = 1 ∧ w = u * D.det := by
  sorry

end OMA.S_mo_248597
