import Mathlib

/-!
# Torus partition function of the c = 1 compact boson

Source: https://mathoverflow.net/questions/344437
Credit: @Kay0k1

Rectangular torus with side ratio t (modular parameter i t), target circle of radius R,
normalisation alpha prime = 2. The momentum n and winding w states have total conformal weight
n^2 / R^2 + w^2 R^2 / 4, and the oscillators together with the Casimir energy -c/24 give
1 / |eta(i t)|^2.
-/

namespace OMA.S_mo_344437

/-- Sum over the integers of exp(-pi a n^2). -/
noncomputable def theta (a : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-Real.pi * a * (n : ℝ) ^ 2)

/-- Partition function of the compact boson of radius R on the torus with modular parameter i t. -/
noncomputable def Z (R t : ℝ) : ℝ :=
  theta (2 * t / R ^ 2) * theta (t * R ^ 2 / 2) / ‖ModularForm.eta (Complex.I * t)‖ ^ 2

theorem main :
    -- (1) the lattice sum is the trace over momentum and winding sectors
    (∀ R t : ℝ, R ≠ 0 → 0 < t →
      theta (2 * t / R ^ 2) * theta (t * R ^ 2 / 2) =
        ∑' p : ℤ × ℤ, Real.exp (-2 * Real.pi * t *
          ((p.1 : ℝ) ^ 2 / R ^ 2 + (p.2 : ℝ) ^ 2 * R ^ 2 / 4))) ∧
    -- (2) modular invariance: exchanging the two sides of the rectangle
    (∀ R t : ℝ, 0 < R → 0 < t → Z R (1 / t) = Z R t) ∧
    -- (3) T-duality
    (∀ R t : ℝ, 0 < R → Z (2 / R) t = Z R t) ∧
    -- (4) long torus: the central charge c = 1 controls the exponential growth
    (∀ R : ℝ, 0 < R →
      Filter.Tendsto (fun t => Z R t * Real.exp (-(2 * Real.pi * t * 1 / 12)))
        Filter.atTop (nhds 1)) ∧
    -- (5) short torus, by modular invariance
    (∀ R : ℝ, 0 < R →
      Filter.Tendsto (fun t => Z R t * Real.exp (-(2 * Real.pi * 1 / (12 * t))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) := by
  sorry

end OMA.S_mo_344437
