import OMAReductions.R_oeis_a212275_R1_H1_R1
import Mathlib

/-!
Split tail 250 < c at c = 550.
-/

namespace OMA.R_oeis_a212275_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, 250 < c → c ≤ 550 → c % 2 = 0 → ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1)

def H2 : Prop :=
  ∀ c : ℕ, 550 < c → c % 2 = 0 → ∃ t : ℕ, 0 < t ∧ Nat.Prime (4 * c ^ 2 * t ^ 2 + 1)

theorem main : H1 → H2 → OMA.R_oeis_a212275_R1_H1_R1.H2 := by
  intro h1 h2 c hc he
  by_cases hle : c ≤ 550
  · exact h1 c hc hle he
  · exact h2 c (by omega) he

end OMA.R_oeis_a212275_R1_H1_R1_H2_R1
