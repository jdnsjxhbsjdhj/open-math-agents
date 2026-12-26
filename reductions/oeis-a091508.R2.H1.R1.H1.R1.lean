import OMAReductions.R_oeis_a091508_R2_H1_R1

/-!
Split H1 interval 0 < n at n = 300.
-/

namespace OMA.R_oeis_a091508_R2_H1_R1_H1_R1

open OMA.S_oeis_a091508 Finset

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → (∃ j : ℕ, b n j ≤ j+1) →
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, ∃ i ≥ N, b n i = C

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (∃ j : ℕ, b n j ≤ j+1) →
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, ∃ i ≥ N, b n i = C

theorem main : H1 → H2 → OMA.R_oeis_a091508_R2_H1_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a091508_R2_H1_R1_H1_R1
