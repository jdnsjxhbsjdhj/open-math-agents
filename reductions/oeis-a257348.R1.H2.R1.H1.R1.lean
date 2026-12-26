import OMAReductions.R_oeis_a257348_R1_H2_R1

/-!
Split H1 at i = 300.
-/

namespace OMA.R_oeis_a257348_R1_H2_R1_H1_R1

open OMA.S_oeis_a257348

def H1 : Prop :=
  ∀ i j : ℕ, i ≤ 300 → 33 ≤ i → 32 ≤ j → i ≤ j → (sigma^[i]) 2 ≠ (sigma^[j]) 5

def H2 : Prop :=
  ∀ i j : ℕ, 300 < i → 33 ≤ i → 32 ≤ j → i ≤ j → (sigma^[i]) 2 ≠ (sigma^[j]) 5

theorem main : H1 → H2 → OMA.R_oeis_a257348_R1_H2_R1.H1 := by
  intro h1 h2 i j
  by_cases hle : i ≤ 300
  · exact h1 i j hle
  · exact h2 i j (by omega)

end OMA.R_oeis_a257348_R1_H2_R1_H1_R1
