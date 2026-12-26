import OMAReductions.R_oeis_a227282_R1

/-!
Split H1 interval 7 < k at k = 307.
-/

namespace OMA.R_oeis_a227282_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 7 < k → k ≤ 307 → ∃ a : ℕ, ∀ i : ℕ, i < k → (a + i * primorial k).Prime

def H2 : Prop :=
  ∀ k : ℕ, 307 < k → ∃ a : ℕ, ∀ i : ℕ, i < k → (a + i * primorial k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a227282_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 307
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a227282_R1_H1_R1
