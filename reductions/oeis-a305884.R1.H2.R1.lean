import OMAReductions.R_oeis_a305884_R1

/-!
Split tail 6 ≤ n at n = 50.
-/

namespace OMA.R_oeis_a305884_R1_H2_R1

open OMA.S_oeis_a305884

def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≤ 50 → ∃ T ∈ (terms n : Multiset ℕ).powerset, IsSquare (T.sum + 2*next (terms n))

def H2 : Prop :=
  ∀ n : ℕ, 50 < n → ∃ T ∈ (terms n : Multiset ℕ).powerset, IsSquare (T.sum + 2*next (terms n))

theorem main : H1 → H2 → OMA.R_oeis_a305884_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 50
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a305884_R1_H2_R1
