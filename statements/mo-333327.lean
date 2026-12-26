import Mathlib

namespace OMA.S_mo_333327

/- Pseudo-coefficients on a compact torus. The group is G = U(1)^d, with real points
`UnitAddTorus (Fin d)` (written additively), so G equals its own centre, G/Z(G) is anisotropic and
A_G is trivial. Its irreducible unitary representations are the characters `mFourier m`, all of
them discrete series. For a continuous f the trace of the character with index m on f is
tr chi_m(f) = integral of f(g) chi_m(g) against the normalised Haar measure, which is Mathlib's
Fourier coefficient of f at -m. Conjugacy classes are points, so the orbital integral of f at
gamma is f(gamma), every gamma is elliptic, and the character of chi_n at the inverse of gamma is
`mFourier n (-gamma)`. -/

open UnitAddTorus

/-- The trace of the character with index `m` on the test function `f`. -/
noncomputable def trChar {d : ℕ} (f : C(UnitAddTorus (Fin d), ℂ)) (m : Fin d → ℤ) : ℂ :=
  mFourierCoeff f (-m)

theorem main : ∀ (d : ℕ) (n : Fin d → ℤ),
    -- a pseudo-coefficient tested against every character has the predicted orbital integrals
    (∀ f : C(UnitAddTorus (Fin d), ℂ),
      (∀ m : Fin d → ℤ, trChar f m = if m = n then 1 else 0) →
      ∀ γ : UnitAddTorus (Fin d), f γ = mFourier n (-γ)) ∧
    -- the same conclusion when f is equivariant under the whole centre and tr chi_n(f) = 1
    (∀ f : C(UnitAddTorus (Fin d), ℂ),
      (∀ z g : UnitAddTorus (Fin d), f (z + g) = mFourier n (-z) * f g) →
      trChar f n = 1 →
      ∀ γ : UnitAddTorus (Fin d), f γ = mFourier n (-γ)) ∧
    -- testing only against the representation with the central character of chi_n is not enough
    (0 < d → ∃ f : C(UnitAddTorus (Fin d), ℂ),
      trChar f n = 1 ∧ ∃ γ : UnitAddTorus (Fin d), f γ ≠ mFourier n (-γ)) := by
  sorry

end OMA.S_mo_333327
