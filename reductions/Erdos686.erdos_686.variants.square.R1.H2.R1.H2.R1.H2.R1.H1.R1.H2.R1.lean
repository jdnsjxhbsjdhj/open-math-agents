import OMAReductions.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 11 ≤ p →
    (¬ ∃ s : ℕ, p^2 = (4*s+6)^2) →
    (¬ ∃ s : ℕ, p^2 = (4*(2*s+3)^2-1)^2) →
    (¬ ∃ n j : ℕ, p^2 = ((fun z : ℕ × ℕ =>
      ((2*n+3)*z.1+4*(n+1)*(n+2)*z.2, z.1+(2*n+3)*z.2))^[j] (1, 0)).2^2) →
    ∃ᵉ (k ≥ 3) (n : ℕ) (m ≥ n+k), k ≠ 4 ∧ p ≤ n ∧ ((p^2 : ℕ) : ℚ) =
      (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i))

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 11 ≤ p →
    (¬ ∃ s : ℕ, p^2 = (4*s+6)^2) →
    (¬ ∃ s : ℕ, p^2 = (4*(2*s+3)^2-1)^2) →
    (¬ ∃ n j : ℕ, p^2 = ((fun z : ℕ × ℕ =>
      ((2*n+3)*z.1+4*(n+1)*(n+2)*z.2, z.1+(2*n+3)*z.2))^[j] (1, 0)).2^2) →
    ∃ᵉ (k ≥ 3) (n : ℕ) (m ≥ n+k), k ≠ 4 ∧ p ≤ n ∧ ((p^2 : ℕ) : ℚ) =
      (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i))

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
