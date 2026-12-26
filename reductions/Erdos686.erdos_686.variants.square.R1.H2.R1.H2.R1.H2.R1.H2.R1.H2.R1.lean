import OMAReductions.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Split tail 2 ≤ r at r = 302.
-/

namespace OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → r ≤ 302 → ¬ r.Prime → (¬ ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ r = p^e) →
    (¬ ∃ s : ℕ, r^2 = (4*s+6)^2) →
    (¬ ∃ s : ℕ, r^2 = (4*(2*s+3)^2-1)^2) →
    (¬ ∃ n j : ℕ, r^2 = ((fun z : ℕ × ℕ =>
      ((2*n+3)*z.1+4*(n+1)*(n+2)*z.2, z.1+(2*n+3)*z.2))^[j] (1, 0)).2^2) →
    ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n+k), ((r^2 : ℕ) : ℚ) =
      (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i))

def H2 : Prop :=
  ∀ r : ℕ, 302 < r → ¬ r.Prime → (¬ ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ r = p^e) →
    (¬ ∃ s : ℕ, r^2 = (4*s+6)^2) →
    (¬ ∃ s : ℕ, r^2 = (4*(2*s+3)^2-1)^2) →
    (¬ ∃ n j : ℕ, r^2 = ((fun z : ℕ × ℕ =>
      ((2*n+3)*z.1+4*(n+1)*(n+2)*z.2, z.1+(2*n+3)*z.2))^[j] (1, 0)).2^2) →
    ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n+k), ((r^2 : ℕ) : ℚ) =
      (∏ i ∈ Finset.Icc 1 k, (m+i)) / (∏ i ∈ Finset.Icc 1 k, (n+i))

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 302
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
