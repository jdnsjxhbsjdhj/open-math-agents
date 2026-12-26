import Mathlib

namespace OMA.S_mo_497305

/- Dirichlet density transfer for degree counts along any sequence approaching the convergence boundary. A vanishing exceptional proportion and bounded weights per degree imply density zero if total mass diverges. Applies to a stratum separately. No geometric point estimates. -/
open Filter

theorem main :
    ∀ (bad total : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (B T : ℕ → ℝ),
      (∀ d, 0 ≤ bad d) → (∀ d, 0 ≤ total d) →
      (∀ k d, 0 ≤ w k d ∧ w k d ≤ 1) →
      (∀ ε : ℝ, 0 < ε → ∃ N, ∀ d ≥ N, bad d ≤ ε * total d) →
      (∀ k, HasSum (fun d => bad d * w k d) (B k)) →
      (∀ k, HasSum (fun d => total d * w k d) (T k)) →
      Tendsto T atTop atTop → Tendsto (fun k => B k / T k) atTop (nhds 0) := by
  sorry

end OMA.S_mo_497305
