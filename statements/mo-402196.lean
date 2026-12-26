import Mathlib

/-!
# Critical points of the Landau-Ginzburg potential and the Bethe equations of the gauge theory approach

Source: https://mathoverflow.net/questions/402196

The question asks where the gauge theory approach of Gaiotto and Witten to knot invariants connects with the approach of
Aganagic by Lagrangians in a Landau-Ginzburg model. `main` proves an elementary statement at one such place, for the group
SU(2).

In the Landau-Ginzburg model the points y_1, ..., y_d move on a complex curve with punctures z_1, ..., z_m, and the
potential is W = ∑ c y_i + ∑ κ_a log (y_i - z_a) - ∑_(i < j) 2 log (y_i - y_j). Its critical points label the vacua and the
Lagrangian thimbles. In the gauge theory with knots given by strands of charge k_a at z_a, the solutions of the reduced
time independent equations are described by polynomials P and Q with P' Q + c P Q - P Q' = K, where K = ∏ (z - z_a)^(k_a)
and Q = ∏ (z - y_i).

`main` states: (1) for integer charges `dW` is the logarithmic derivative of the single valued function exp W, so its zeros
are the critical points; (2) for arbitrary complex weights the critical points are the d-tuples for which Q solves a second
order equation M Q'' - N Q' + V Q = 0 with V a polynomial, so that Q defines an oper without monodromy at the points y_i;
(3) for charges in ℕ they are exactly the tuples for which there is a polynomial P with P' Q + c P Q - P Q' = K.
-/

namespace OMA.S_mo_402196

open Polynomial

/-- The partial derivative of the potential `W` in the variable `y i`. -/
noncomputable def dW {m d : ℕ} (z κ : Fin m → ℂ) (c : ℂ) (y : Fin d → ℂ) (i : Fin d) : ℂ :=
  c + ∑ a, κ a / (y i - z a) - ∑ j ∈ Finset.univ.erase i, 2 / (y i - y j)

/-- The function `exp W` for integer charges, up to a sign. The product over ordered pairs gives the exponent `-2`. -/
noncomputable def expW {m d : ℕ} (z : Fin m → ℂ) (k : Fin m → ℤ) (c : ℂ) (y : Fin d → ℂ) : ℂ :=
  (∏ i, (Complex.exp (c * y i) * ∏ a, (y i - z a) ^ k a)) * ∏ i, ∏ j ∈ Finset.univ.erase i, (y i - y j)⁻¹

/-- The polynomial with roots `y i`. -/
noncomputable def Q {d : ℕ} (y : Fin d → ℂ) : ℂ[X] := ∏ i, (X - C (y i))

theorem main : ∀ (m d : ℕ) (z : Fin m → ℂ) (y : Fin d → ℂ) (c : ℂ), Function.Injective z → Function.Injective y →
    (∀ i a, y i ≠ z a) →
    (∀ (k : Fin m → ℤ) (i : Fin d),
      expW z k c y ≠ 0 ∧
      HasDerivAt (fun t => expW z k c (Function.update y i t)) (expW z k c y * dW z (fun a => (k a : ℂ)) c y i) (y i)) ∧
    (∀ κ : Fin m → ℂ, (∀ i, dW z κ c y i = 0) ↔
      ∃ V : ℂ[X], (∏ a, (X - C (z a))) * derivative (derivative (Q y))
        - (C c * ∏ a, (X - C (z a)) + ∑ a, C (κ a) * ∏ b ∈ Finset.univ.erase a, (X - C (z b))) * derivative (Q y)
        + V * Q y = 0) ∧
    ∀ k : Fin m → ℕ, (∀ i, dW z (fun a => (k a : ℂ)) c y i = 0) ↔
      ∃ P : ℂ[X], derivative P * Q y + C c * P * Q y - P * derivative (Q y) = ∏ a, (X - C (z a)) ^ k a := by
  sorry

end OMA.S_mo_402196
