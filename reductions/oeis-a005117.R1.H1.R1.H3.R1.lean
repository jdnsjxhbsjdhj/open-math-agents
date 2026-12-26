import OMAReductions.R_oeis_a005117_R1_H1_R1

/-!
Split H3 interval 5 ≤ n at n = 305.
-/

namespace OMA.R_oeis_a005117_R1_H1_R1_H3_R1

open OMA.S_oeis_a005117

def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 305 → 2 ∣ (∑ i ∈ Finset.range n, coeff i) →
    {b : ℕ | b ∈ primeBases n ∧ 2 ∣ b}.Infinite

def H2 : Prop :=
  ∀ n : ℕ, 305 < n → 2 ∣ (∑ i ∈ Finset.range n, coeff i) →
    {b : ℕ | b ∈ primeBases n ∧ 2 ∣ b}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a005117_R1_H1_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 305
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a005117_R1_H1_R1_H3_R1
