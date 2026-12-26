import OMAReductions.R_oeis_a176545_R1

/-!
Split tail 45 < k at k = 100.
-/

namespace OMA.R_oeis_a176545_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 45 < k → k ≤ 100 → k % 2 = 1 → (2 * k ^ 2 + 14 * k + 5).Prime → ¬ (2 ^ (2 * k ^ 2 + 14 * k + 5) - 1).Prime

def H2 : Prop :=
  ∀ k : ℕ, 100 < k → k % 2 = 1 → (2 * k ^ 2 + 14 * k + 5).Prime → ¬ (2 ^ (2 * k ^ 2 + 14 * k + 5) - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a176545_R1.H2 := by
  intro h1 h2 k hk ho hp
  by_cases hle : k ≤ 100
  · exact h1 k hk hle ho hp
  · exact h2 k (by omega) ho hp

end OMA.R_oeis_a176545_R1_H2_R1
