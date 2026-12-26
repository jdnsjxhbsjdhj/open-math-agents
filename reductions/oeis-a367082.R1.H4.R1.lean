import OMAReductions.R_oeis_a367082_R1

/-!
Split H4 at i = 300.
-/

namespace OMA.R_oeis_a367082_R1_H4_R1

open OMA.S_oeis_a367082

def H1 : Prop :=
  ∀ i j : ℕ, i ≤ 300 → 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j

def H2 : Prop :=
  ∀ i j : ℕ, 300 < i → 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j

theorem main : H1 → H2 → OMA.R_oeis_a367082_R1.H4 := by
  intro h1 h2 i j
  by_cases hle : i ≤ 300
  · exact h1 i j hle
  · exact h2 i j (by omega)

end OMA.R_oeis_a367082_R1_H4_R1
