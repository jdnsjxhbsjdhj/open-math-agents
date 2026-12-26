import OMAReductions.R_oeis_a177356_R1_H2_R1

/-!
Split H1 interval 3 ≤ b at b = 303.
-/

namespace OMA.R_oeis_a177356_R1_H2_R1_H1_R1

open OMA.S_oeis_a177356

def H1 : Prop :=
  ∀ b : ℕ, 3 ≤ b → b ≤ 303 → ∀ L : ℕ, ∃ t ≥ L, ∃ m : ℕ,
    rumorSeq b (b^(t+1)+t) (b^(t+1)) m = 0

def H2 : Prop :=
  ∀ b : ℕ, 303 < b → ∀ L : ℕ, ∃ t ≥ L, ∃ m : ℕ,
    rumorSeq b (b^(t+1)+t) (b^(t+1)) m = 0

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H2_R1.H1 := by
  intro h1 h2 b hlo
  by_cases hle : b ≤ 303
  · exact h1 b hlo hle
  · exact h2 b (by omega)

end OMA.R_oeis_a177356_R1_H2_R1_H1_R1
