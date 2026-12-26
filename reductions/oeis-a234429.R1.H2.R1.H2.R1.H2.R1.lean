import OMAReductions.R_oeis_a234429_R1_H2_R1_H2_R1

/-!
Split tail 112 ≤ m at m = 412.
-/

namespace OMA.R_oeis_a234429_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a234429

def H1 : Prop :=
  ∀ m : ℕ, 112 ≤ m → m ≤ 412 → m % 9 = 4 → IsTerm m → IsTerm (m + 18) →
    ∃ s : ℕ, m < s ∧ s < m + 18 ∧ s % 9 = 4 ∧ IsTerm s

def H2 : Prop :=
  ∀ m : ℕ, 412 < m → m % 9 = 4 → IsTerm m → IsTerm (m + 18) →
    ∃ s : ℕ, m < s ∧ s < m + 18 ∧ s % 9 = 4 ∧ IsTerm s

theorem main : H1 → H2 → OMA.R_oeis_a234429_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 412
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a234429_R1_H2_R1_H2_R1_H2_R1
