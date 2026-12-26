import OMAStatements.S_oeis_a141222
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a141222.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : -4*X^2*(1-4*X)^3*G = 2*X*(1-4*X)^3 - 2*X*(1-4*X)*(1-2*X)^2*S := by
    linear_combination (-2*X*(1-4*X)*S)*h2 + 2*X*(1-4*X)^2*(1+2*X*G)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (X - 6*X^2 + 8*X^3) + G * (1 - 8*X + 4*X^2) = 1 + 2*X :=
    mul_left_cancel₀ (a := X^2*(16*(1-4*X)^4*(1-2*X)))
      (mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by
        simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by
      linear_combination
        (-4*X*(1-4*X)^2*(1-2*X)^2)*e2
        - (-4*(1-4*X)*(1-2*X)*(1-16*X+36*X^2))*hD
        + 4*X^2*(1-4*X)^2*(1-2*X)^4*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+2)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith
