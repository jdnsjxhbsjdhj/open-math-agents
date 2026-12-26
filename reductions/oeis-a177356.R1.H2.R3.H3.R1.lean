import OMAReductions.R_oeis_a177356_R1_H2_R3

/-!
Split H3 at b = 300.
-/

namespace OMA.R_oeis_a177356_R1_H2_R3_H3_R1

open OMA.S_oeis_a177356

def H1 : Prop :=
  ∀ b m : ℕ, b ≤ 300 → 3 ≤ b → b ≤ m →
    ∃ T : ℕ, ∀ j ≥ T, rumorSeq b m (m-1) j + 1 ≠ j + m

def H2 : Prop :=
  ∀ b m : ℕ, 300 < b → 3 ≤ b → b ≤ m →
    ∃ T : ℕ, ∀ j ≥ T, rumorSeq b m (m-1) j + 1 ≠ j + m

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H2_R3.H3 := by
  intro h1 h2 b m
  by_cases hle : b ≤ 300
  · exact h1 b m hle
  · exact h2 b m (by omega)

end OMA.R_oeis_a177356_R1_H2_R3_H3_R1
