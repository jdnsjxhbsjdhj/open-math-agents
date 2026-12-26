import Mathlib

/-!
Source: https://mathoverflow.net/questions/222747
Credit: @Kay0k1

Non-uniqueness of the exponential-family representation exp(<gamma,B>+phi): for any invertible real matrix A and any shift c, replacing B by A*B+c, gamma by the inverse transpose of A applied to gamma, and phi by phi minus the pairing with c leaves the density unchanged. Pointwise finite-dimensional identity only; the semimartingale property of the modified process is not treated.
-/

namespace OMA.S_mo_222747

open Matrix

theorem main :
  ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (γ B c : Fin m → ℝ) (φ : ℝ), IsUnit A.det →
    Real.exp (dotProduct (Matrix.mulVec (Matrix.transpose A⁻¹) γ) (Matrix.mulVec A B + c)
        + (φ - dotProduct (Matrix.mulVec (Matrix.transpose A⁻¹) γ) c))
      = Real.exp (dotProduct γ B + φ) := by
  sorry

end OMA.S_mo_222747
