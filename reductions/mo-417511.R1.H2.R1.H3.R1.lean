import OMAReductions.R_mo_417511_R1_H2_R1

/-!
Split H3 at a = 300.
-/

namespace OMA.R_mo_417511_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 300 → 3 ≤ a → a ^ 2 ≤ b → Odd (a * b) →
    ∃ p : ℕ, p.Prime ∧ p < a * b ∧ (a * b - p) ^ 3 < (a * b) ^ 2

def H2 : Prop :=
  ∀ a b : ℕ, 300 < a → 3 ≤ a → a ^ 2 ≤ b → Odd (a * b) →
    ∃ p : ℕ, p.Prime ∧ p < a * b ∧ (a * b - p) ^ 3 < (a * b) ^ 2

theorem main : H1 → H2 → OMA.R_mo_417511_R1_H2_R1.H3 := by
  intro h1 h2 a b
  by_cases hle : a ≤ 300
  · exact h1 a b hle
  · exact h2 a b (by omega)

end OMA.R_mo_417511_R1_H2_R1_H3_R1
