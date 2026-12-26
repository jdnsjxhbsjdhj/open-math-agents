import OMAReductions.R_oeis_a257856_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_oeis_a257856_R1_H2_R1

open OMA.S_oeis_a257856

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 300 → 2 ≤ b → b < a → a.Coprime b →
    ∃ k t : ℕ, 0 < k ∧ 0 < t ∧ prime (a * k) - prime (b * k) = 4 * t ^ 2

def H2 : Prop :=
  ∀ a b : ℕ, 300 < a → 2 ≤ b → b < a → a.Coprime b →
    ∃ k t : ℕ, 0 < k ∧ 0 < t ∧ prime (a * k) - prime (b * k) = 4 * t ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a257856_R1.H2 := by
  intro h1 h2 a b
  by_cases hle : a ≤ 300
  · exact h1 a b hle
  · exact h2 a b (by omega)

end OMA.R_oeis_a257856_R1_H2_R1
