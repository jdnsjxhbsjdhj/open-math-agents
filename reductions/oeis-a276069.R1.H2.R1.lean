import OMAReductions.R_oeis_a276069_R1

/-!
Split tail 1024 < n at n = 2024.
-/

namespace OMA.R_oeis_a276069_R1_H2_R1

open OMA.S_oeis_a276069

def H1 : Prop :=
  ∀ n : ℕ, 1024 < n → n ≤ 2024 → HasDecomposition n

def H2 : Prop :=
  ∀ n : ℕ, 2024 < n → HasDecomposition n

theorem main : H1 → H2 → OMA.R_oeis_a276069_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2024
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a276069_R1_H2_R1
