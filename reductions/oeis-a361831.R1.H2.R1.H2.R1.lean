import OMAReductions.R_oeis_a361831_R1_H2_R1

namespace OMA.R_oeis_a361831_R1_H2_R1_H2_R1

open OMA.S_oeis_a361831

/-- Digit sums `2 ≤ n ≤ 18`: each admits a witness in `A106843` below `100`, forcing `m < 100` and hence a zero-free decimal tail. -/
def H1 : Prop :=
  ∀ n m : ℕ, 2 ≤ n → n ≤ 18 → IsFirst n m → 0 ∉ (Nat.digits 10 m).tail

/-- Remaining digit sums `19 ≤ n`. -/
def H2 : Prop :=
  ∀ n m : ℕ, 19 ≤ n → IsFirst n m → 0 ∉ (Nat.digits 10 m).tail

theorem main : H1 → H2 → OMA.R_oeis_a361831_R1_H2_R1.H2 := by
  intro h1 h2 n m hn hf
  by_cases hle : n ≤ 18
  · exact h1 n m hn hle hf
  · exact h2 n m (by omega) hf

end OMA.R_oeis_a361831_R1_H2_R1_H2_R1
