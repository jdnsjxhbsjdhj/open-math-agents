import OMAReductions.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1_H2_R1

/-!
Split H2 at N = 300.
-/

namespace OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1_H2_R1_H2_R1

open scoped Nat

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → ∃ n ≥ N, ∀ j a q : ℕ, 1 ≤ j → j + 2 < n → a + 3 ≤ n ! →
    (j + 1)! * (a + 3 + j).choose (j + 1) = n ! * q →
    ¬ (a + 3 + j ∣ (a + 1) * (a + 2) * q) →
    ∃ b < a, n ! ∣ (j + 2)! * (b + (j + 2)).choose (j + 2)

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → ∃ n ≥ N, ∀ j a q : ℕ, 1 ≤ j → j + 2 < n → a + 3 ≤ n ! →
    (j + 1)! * (a + 3 + j).choose (j + 1) = n ! * q →
    ¬ (a + 3 + j ∣ (a + 1) * (a + 2) * q) →
    ∃ b < a, n ! ∣ (j + 2)! * (b + (j + 2)).choose (j + 2)

theorem main : H1 → H2 → OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 N
  by_cases hle : N ≤ 300
  · exact h1 N hle
  · exact h2 N (by omega)

end OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1_H2_R1_H2_R1
