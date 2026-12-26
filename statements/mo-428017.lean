import Mathlib

/-!
# The large field problem in a single mode phi^4 model

Source: https://mathoverflow.net/questions/428017
Credit: @Kay0k1

One renormalization group step integrates a Gaussian fluctuation z of variance v out of the stable
bare action lam * phi^4. The statement compares the exact effective action
-log E[exp(-lam (phi+z)^4)] with its second order cumulant (perturbative) truncation
lam E[V] - lam^2 / 2 (E[V^2] - E[V]^2), where V = (phi+z)^4.

1. The bare Boltzmann weight is integrable.
2. The exact weight after one step lies in (0, 1], so the exact effective action is nonnegative.
3. The second order effective action tends to minus infinity as phi tends to plus or minus infinity.
4. Its Boltzmann weight is not integrable against any nondegenerate Gaussian measure, so a second
   integration step using the truncated action is ill defined.

Scope: zero dimensional (one mode) model, one truncation order. No field theory in volume and no
multiscale expansion is constructed.
-/

namespace OMA.S_mo_428017

open MeasureTheory ProbabilityTheory Filter

theorem main :
    ∀ (lam : ℝ) (v w : NNReal), 0 < lam → v ≠ 0 → w ≠ 0 →
      let Z : ℝ → ℝ := fun phi => ∫ z, Real.exp (-lam * (phi + z) ^ 4) ∂(gaussianReal 0 v)
      let M : ℕ → ℝ → ℝ := fun n phi => ∫ z, (phi + z) ^ n ∂(gaussianReal 0 v)
      let S2 : ℝ → ℝ := fun phi => lam * M 4 phi - lam ^ 2 / 2 * (M 8 phi - (M 4 phi) ^ 2)
      Integrable (fun phi : ℝ => Real.exp (-lam * phi ^ 4)) volume ∧
      (∀ phi, 0 < Z phi ∧ Z phi ≤ 1 ∧ 0 ≤ -Real.log (Z phi)) ∧
      Tendsto S2 atTop atBot ∧
      Tendsto S2 atBot atBot ∧
      ¬ Integrable (fun phi => Real.exp (-(S2 phi))) (gaussianReal 0 w) := by
  sorry

end OMA.S_mo_428017
