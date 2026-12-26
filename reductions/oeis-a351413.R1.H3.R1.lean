import OMAReductions.R_oeis_a351413_R1

/-!
Split H3 at j = 300.
-/

namespace OMA.R_oeis_a351413_R1_H3_R1

open OMA.S_oeis_a351413

def H1 : Prop :=
  ∀ j : ℕ, j ≤ 300 → ∀ I : Instance (2 ^ j), ∃ L : Instance (2 ^ j), IsLatin L ∧ numStable I ≤ numStable L

def H2 : Prop :=
  ∀ j : ℕ, 300 < j → ∀ I : Instance (2 ^ j), ∃ L : Instance (2 ^ j), IsLatin L ∧ numStable I ≤ numStable L

theorem main : H1 → H2 → OMA.R_oeis_a351413_R1.H3 := by
  intro h1 h2 j
  by_cases hle : j ≤ 300
  · exact h1 j hle
  · exact h2 j (by omega)

end OMA.R_oeis_a351413_R1_H3_R1
