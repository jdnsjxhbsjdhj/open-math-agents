import OMAReductions.R_oeis_a299704_R1

namespace OMA.R_oeis_a299704_R1_H1_R1

/-- Initial multiplier range `A ≤ 4`, certified at `X = 168` via the five prime 4-tuples starting at `17, 23, 53, 83, 167`. -/
def H1 : Prop :=
  ∀ A : ℕ, A ≤ 4 → ∃ X : ℕ, A * (X / (Nat.log 2 X + 1) ^ 5 + 1) <
    ((Finset.range X).filter fun n =>
      n.Prime ∧ (n + 6).Prime ∧ (n + 14).Prime ∧ (n + 44).Prime).card

/-- Remaining multiplier range `5 ≤ A`. -/
def H2 : Prop :=
  ∀ A : ℕ, 5 ≤ A → ∃ X : ℕ, A * (X / (Nat.log 2 X + 1) ^ 5 + 1) <
    ((Finset.range X).filter fun n =>
      n.Prime ∧ (n + 6).Prime ∧ (n + 14).Prime ∧ (n + 44).Prime).card

theorem main : H1 → H2 → OMA.R_oeis_a299704_R1.H1 := by
  intro h1 h2 A
  by_cases hle : A ≤ 4
  · exact h1 A hle
  · exact h2 A (by omega)

end OMA.R_oeis_a299704_R1_H1_R1
