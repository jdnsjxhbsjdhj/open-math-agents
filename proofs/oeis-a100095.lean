import OMAStatements.S_oeis_a100095
import Mathlib

-- Shorter proof by @czm111111. The original proof is credited to @pattie7703.
-- Source: https://oeis.org/A100095 (Kotesovec's three-term recurrence)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a95fcf14bf45865d5b7d6e383a23e3d7c75c1a6/proofs/oeis-a141342.lean (coefficient extraction)
open PowerSeries OMA.S_oeis_a100095 in
theorem OMA.solution : type_of% @OMA.S_oeis_a100095.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS : S^2 = 1 - 4*X^2 := by
    rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])), ← map_pow,
      sq (PowerSeries.binomialSeries ℚ _), ← binomialSeries_add,
      show (1/2+1/2:ℚ) = (1:ℕ) by norm_num, binomialSeries_nat, pow_one,
      map_add, map_one, substAlgHom_X, R]
    ring
  unfold a
  generalize h : (_ * _⁻¹ : ℚ⟦X⟧) = F
  have e := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 h.symm
  have ds := congrArg (d⁄dX ℚ) hS
  have df := congrArg (d⁄dX ℚ) e
  simp [← map_ofNat C, Derivation.leibniz] at ds df
  simp only [map_ofNat] at ds df
  -- Eliminate the radical using (1-4X²)S' = -4XS.
  have ode : (-2 + 18*X^2 - 40*X^4) * (X * d⁄dX ℚ F) +
      (4 - 8*X^2 - 40*X^4) * F = 2*X := by
    apply mul_left_cancel₀ (a := 1 - 4*X^2)
    · intro hz
      simpa using congrArg constantCoeff hz
    linear_combination (-2*X*(1-4*X^2))*df + (4-24*X^2)*e -
      X^3*S*ds + 2*X^3*d⁄dX ℚ S*hS
  have t (i : ℕ) : coeff i (X * d⁄dX ℚ F) = i * coeff i F := by
    cases i <;> simp [coeff_derivative, mul_comm]
  -- Add the recurrences at n-1 and n.
  have p := congrArg (coeff (m+4)) ode
  have q := congrArg (coeff (m+5)) ode
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, t, coeff_X_pow_mul'] at p q ⊢
  linear_combination (p+q)/2
