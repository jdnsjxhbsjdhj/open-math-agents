import OMAReductions.R_oeis_a365861_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a365861_R2_H2_R1

open OMA.S_oeis_a365861

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → IsSemi k → k % 2 = 0 → ∃ n : ℕ, (terms n).getLastD 0 = k

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → IsSemi k → k % 2 = 0 → ∃ n : ℕ, (terms n).getLastD 0 = k

theorem main : H1 → H2 → OMA.R_oeis_a365861_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a365861_R2_H2_R1
