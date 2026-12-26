import Mathlib

open MeasureTheory Set

/-!
# Uniform bound for the soft-potential time integral

Renjun Duan, Shuangqian Liu, Shota Sakamoto and Robert M. Strain,
*Global mild solutions of the Landau and non-cutoff Boltzmann equations*,
Section 6, time integral in the estimate of I₂ following (6.3).
https://arxiv.org/abs/1904.12086

For the parameter choice in the soft-potential decay argument, the scalar
time integral controlling I₂ is bounded independently of the final time T.
-/

namespace OMA.S_arxiv_1904_12086

theorem main : ∀ (p q θ ρ lam : ℝ)
    (_hp : 0 < p) (_hp₁ : p < 1) (_hρ : 0 < ρ) (_hlam : 0 < lam)
    (_hdecay : 2 * lam < q * ρ ^ θ / 2),
    let f := fun t : ℝ => t ^ (p - 1) *
      Real.exp (2 * lam * t ^ p - q / 2 * ρ ^ θ * t ^ p)
    ∃ C > 0, ∀ T : ℝ, 0 < T →
      IntervalIntegrable f volume 0 T ∧ (∫ t in (0 : ℝ)..T, f t) ≤ C := by
  sorry

end OMA.S_arxiv_1904_12086
