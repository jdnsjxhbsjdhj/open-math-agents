import OMAReductions.R_oeis_a342348_R1

/-!
Split H1 interval 10000 ≤ m at m = 11000.
-/

namespace OMA.R_oeis_a342348_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 10000 ≤ m → m ≤ 11000 → m % 2 = 0 →
    ¬ ∀ b : ℕ, 5 ≤ b → b ≤ 10 → ∀ k : ℕ, (m / b ^ k) % b ≤ 3

def H2 : Prop :=
  ∀ m : ℕ, 11000 < m → m % 2 = 0 →
    ¬ ∀ b : ℕ, 5 ≤ b → b ≤ 10 → ∀ k : ℕ, (m / b ^ k) % b ≤ 3

theorem main : H1 → H2 → OMA.R_oeis_a342348_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 11000
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a342348_R1_H1_R1
