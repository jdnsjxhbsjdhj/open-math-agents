import OMAReductions.R_oeis_a225538_R1

namespace OMA.R_oeis_a225538_R1_H2_R1

open OMA.S_oeis_a225538

/-- Certifies palindrome avoidance `¬ IsPal (step^[k] 8877)` across the first `15` iterates `0 ≤ k < 15`. -/
def H1 : Prop :=
  ∀ k : ℕ, k < 15 → ¬ IsPal (step^[k] 8877)

/-- Remaining orbit tail `15 ≤ k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 15 ≤ k → ¬ IsPal (step^[k] 8877)

theorem main : H1 → H2 → OMA.R_oeis_a225538_R1.H2 := by
  intro h1 h2 k
  by_cases hlt : k < 15
  · exact h1 k hlt
  · exact h2 k (by omega)

end OMA.R_oeis_a225538_R1_H2_R1
