import OMAReductions.R_oeis_a005117_R1_H2_R1

/-!
Split H3 interval 31 ≤ n at n = 331.
-/

namespace OMA.R_oeis_a005117_R1_H2_R1_H3_R1

open OMA.S_oeis_a005117

def H1 : Prop :=
  ∀ n : ℕ, 31 ≤ n → n ≤ 331 → 2 ∣ (∑ i ∈ Finset.range n, coeff i) →
    ∃ b ∈ primeBases n, 2 ∣ b ∧ b ≤ (n + 3) * (n + 4)

def H2 : Prop :=
  ∀ n : ℕ, 331 < n → 2 ∣ (∑ i ∈ Finset.range n, coeff i) →
    ∃ b ∈ primeBases n, 2 ∣ b ∧ b ≤ (n + 3) * (n + 4)

theorem main : H1 → H2 → OMA.R_oeis_a005117_R1_H2_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 331
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a005117_R1_H2_R1_H3_R1
