import OMAReductions.R_oeis_a360821_R1_H2_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_oeis_a360821_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 300 → 887 ≤ a → a < b →
    Nat.Prime (a ^ 2 + 1) → Nat.Prime (b ^ 2 + 1) →
    (∀ j : ℕ, a < j → j < b → ¬ Nat.Prime (j ^ 2 + 1)) →
    b ^ 2 + 1 < 2 * (a + 1) ^ 2

def H2 : Prop :=
  ∀ a b : ℕ, 300 < a → 887 ≤ a → a < b →
    Nat.Prime (a ^ 2 + 1) → Nat.Prime (b ^ 2 + 1) →
    (∀ j : ℕ, a < j → j < b → ¬ Nat.Prime (j ^ 2 + 1)) →
    b ^ 2 + 1 < 2 * (a + 1) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a360821_R1_H2_R1.H2 := by
  intro h1 h2 a b
  by_cases hle : a ≤ 300
  · exact h1 a b hle
  · exact h2 a b (by omega)

end OMA.R_oeis_a360821_R1_H2_R1_H2_R1
