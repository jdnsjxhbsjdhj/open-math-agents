import OMAReductions.R_oeis_a298398_R1_H1_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_oeis_a298398_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ a t : ℕ, a ≤ 300 → Odd t → t.Prime → ∃ b : ℕ, Odd b ∧ 1 < b ∧ b % t = 1 ∧
    ((b ^ (2 ^ (a + 1)) + 1) / 2).Prime

def H2 : Prop :=
  ∀ a t : ℕ, 300 < a → Odd t → t.Prime → ∃ b : ℕ, Odd b ∧ 1 < b ∧ b % t = 1 ∧
    ((b ^ (2 ^ (a + 1)) + 1) / 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a298398_R1_H1_R1.H1 := by
  intro h1 h2 a t
  by_cases hle : a ≤ 300
  · exact h1 a t hle
  · exact h2 a t (by omega)

end OMA.R_oeis_a298398_R1_H1_R1_H1_R1
