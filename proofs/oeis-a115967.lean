import OMAStatements.S_oeis_a115967
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a115967.main := by
  intro S G p _ q n k
  have s : (3-8*X-12*X^2)*G-1 = S+S := by linear_combination (2*S+1)*q-4*G*p
  have h := congrArg (d⁄dX ℚ) p
  have e := congrArg (d⁄dX ℚ) s
  simp [← map_ofNat (@C ℚ _), Derivation.leibniz] at h e
  simp [map_ofNat] at h e
  have c := congrArg (coeff (n-1)) (by
    linear_combination (1-2*X-3*X^2)*e+(1+3*X)*s-2*d⁄dX ℚ S*p+S*h :
      (3-14*X-5*X^2+48*X^3+36*X^4)*d⁄dX ℚ G+(36*X^2+36*X^3-5-7*X)*G = 1+3*X)
  rcases n with _|_|_|_|_|n <;>
  simp [← map_ofNat (@C ℚ _), add_mul, sub_mul, mul_assoc, pow_succ, coeff_derivative,
    coeff_X] at k c ⊢ <;>
  linear_combination c
