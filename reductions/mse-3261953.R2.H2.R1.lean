import OMAReductions.R_mse_3261953_R2

-- Reduction mse-3261953.R2.H2.R1 of step mse-3261953.R2.H2
-- Credit: @jeremymccartycollective-ai

/-!
Split H2 of mse-3261953.R2 by peeling off the linear prime-count order `j = 1`
from the remaining odd orders `j ∈ {3, 5, 7, 9}`. Combining the two eventual
bounds via `Filter.Eventually.and` yields the full `{1, 3, 5, 7, 9}` statement.
-/

namespace OMA.R_mse_3261953_R2_H2_R1

open Finset Filter
open scoped Classical

/-- Upper estimate for the linear prime count (`j = 1`). -/
def H1 : Prop := ∀ᶠ N : ℕ in atTop,
    1000 *
      (∑ t ∈ Ico (12*N) (13*N) ×ˢ range N,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card) ≤ 3001 * N^2

/-- Upper estimates for unordered prime tuples of odd orders `j ∈ {3, 5, 7, 9}`. -/
def H2 : Prop := ∀ᶠ N : ℕ in atTop, ∀ j ∈ ({3, 5, 7, 9} : Finset ℕ),
    1000^j * j.factorial *
      (∑ t ∈ Ico (12*N) (13*N) ×ˢ range N,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter Nat.Prime).card.choose j) ≤ 3001^j * N^2

theorem main : H1 → H2 → OMA.R_mse_3261953_R2.H2 := by
  intro h1 h2
  filter_upwards [h1, h2] with N hN1 hN2 j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | hj'
  · simpa [Nat.choose_one_right] using hN1
  · exact hN2 j (by simpa [Finset.mem_insert, Finset.mem_singleton] using hj')

end OMA.R_mse_3261953_R2_H2_R1
