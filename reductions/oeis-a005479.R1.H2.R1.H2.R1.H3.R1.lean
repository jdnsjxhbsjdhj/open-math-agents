import OMAReductions.R_oeis_a005479_R1_H2_R1_H2_R1

/-!
Split H3 interval 31 ≤ a at a = 331.
-/

namespace OMA.R_oeis_a005479_R1_H2_R1_H2_R1_H3_R1

open OMA.S_oeis_a005479

def H1 : Prop :=
  ∀ a : ℕ, 31 ≤ a → a ≤ 331 → a % 2 = 1 → ¬ (lucas (2 ^ a)).Prime

def H2 : Prop :=
  ∀ a : ℕ, 331 < a → a % 2 = 1 → ¬ (lucas (2 ^ a)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a005479_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 a hlo
  by_cases hle : a ≤ 331
  · exact h1 a hlo hle
  · exact h2 a (by omega)

end OMA.R_oeis_a005479_R1_H2_R1_H2_R1_H3_R1
