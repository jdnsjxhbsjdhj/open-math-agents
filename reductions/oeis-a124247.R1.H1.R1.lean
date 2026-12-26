import OMAReductions.R_oeis_a124247_R1

/-!
Split H1 interval 345 ≤ n at n = 645.
-/

namespace OMA.R_oeis_a124247_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 345 ≤ n → n ≤ 645 → n % 4 = 1 → ¬ OMA.S_oeis_a124247.InSeq n

def H2 : Prop :=
  ∀ n : ℕ, 645 < n → n % 4 = 1 → ¬ OMA.S_oeis_a124247.InSeq n

theorem main : H1 → H2 → OMA.R_oeis_a124247_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 645
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a124247_R1_H1_R1
