import OMAStatements.S_mo_481528
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

-- Formal proof history in #38907, #101296, #183199.
-- The derivative is a unit, so the auxiliary series follows from divisibility by X.
-- Perplexity Claude Opus 5.6 High drafted the shortening.
-- Codex GPT-6.3 Astra independently checked this version.
-- Credit: ＠zanperko (Žan Perko), shorter proof

open PowerSeries OMA.S_mo_481528 Nat in
theorem OMA.solution : type_of% @OMA.S_mo_481528.main := by
  intro A h B e n
  have d : ∀ n, coeff n B = coeff (n + 1) A * (n + 1) := coeff_derivative A
  clear_value B
  have b : constantCoeff B = 1 := by simpa [h] using congrArg constantCoeff e
  -- B is a unit, so the quotient of B - A by X * B is available without inverses.
  obtain ⟨Z, w⟩ := (isUnit_iff_constantCoeff.2 (by simp [b]) : IsUnit B).mul_right_dvd.2
    (X_dvd_iff.2 (by simp [b, h] : constantCoeff (B - A) = 0))
  have z : Z = 1 + X * Z + X * Z ^ 2 := by
    apply mul_left_cancel₀ (mul_ne_zero X_ne_zero (pow_ne_zero 2 fun h => by simp [h] at b) : X * B ^ 2 ≠ 0)
    linear_combination e - (A - X * B * Z - X * B) * w
  have k : ∀ n q, (R n q : ℚ) = n ! * coeff n (B * Z ^ q) := by
    intro n; induction n with
    | zero => simp [R.eq_1, b, (by simpa using congrArg constantCoeff z : constantCoeff Z = 1)]
    | succ n ih => intro q; induction q with
      | zero =>
        have := congrArg (coeff (n + 1)) (w.trans (mul_assoc ..))
        simp [coeff_succ_X_mul, d] at this
        rw [R]; push_cast; rw [ih, ih, factorial_succ]; push_cast
        simp [d]; linear_combination -(n ! * (n + 1) : ℚ) * this
      | succ q iq =>
        have := congrArg (coeff (n + 1)) (by linear_combination B * Z ^ q * z : B * Z ^ (q + 1) = B * Z ^ q + X * (B * Z ^ (q + 1) + B * Z ^ (q + 2)))
        rw [R]; push_cast; rw [iq, ih, ih, factorial_succ]; push_cast
        simp [coeff_succ_X_mul] at this; rw [this]; ring
  rw [k, pow_zero, mul_one, d, factorial_succ]; push_cast; ring
