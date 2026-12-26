import OMAReductions.R_Erdos686_erdos_686_variants_square_R3

/-!
Split H3 interval 4 ≤ r at r = 304.
-/

namespace OMA.R_Erdos686_erdos_686_variants_square_R3_H3_R1

def H1 : Prop :=
  ∀ r : ℕ, 4 ≤ r → r ≤ 304 → r % 4 = 0 →
    ∃ k : ℕ, 2 ≤ k ∧ ∃ n m : ℕ, n + k ≤ m ∧
      ((r^2 : ℕ) : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) /
        (∏ i ∈ Finset.Icc 1 k, (n + i))

def H2 : Prop :=
  ∀ r : ℕ, 304 < r → r % 4 = 0 →
    ∃ k : ℕ, 2 ≤ k ∧ ∃ n m : ℕ, n + k ≤ m ∧
      ((r^2 : ℕ) : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) /
        (∏ i ∈ Finset.Icc 1 k, (n + i))

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_variants_square_R3.H3 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 304
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_Erdos686_erdos_686_variants_square_R3_H3_R1
