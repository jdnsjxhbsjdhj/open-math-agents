import OMAReductions.R_oeis_a322043_R1

/-!
Split tail 53 < k at k = 353.
-/

namespace OMA.R_oeis_a322043_R1_H2_R1

open OMA.S_oeis_a322043
open PowerSeries

def H1 : Prop :=
  ∀ k : ℕ, 53 < k → k ≤ 353 → OMA.S_oeis_a322043.Z k → ∃ m : ℕ, k = 53 + 429 * m * (m + 1) / 2

def H2 : Prop :=
  ∀ k : ℕ, 353 < k → OMA.S_oeis_a322043.Z k → ∃ m : ℕ, k = 53 + 429 * m * (m + 1) / 2

theorem main : H1 → H2 → OMA.R_oeis_a322043_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 353
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a322043_R1_H2_R1
