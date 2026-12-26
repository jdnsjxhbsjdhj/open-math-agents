import OMAReductions.R_oeis_a334353_R1

/-!
Split H3 interval 0 < m at m = 300.
-/

namespace OMA.R_oeis_a334353_R1_H3_R1

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → ∃ b : ℕ, 0 < b ∧ b.Coprime m ∧
    ∃ r : ℕ, ∑ a ∈ (m*b).divisors, a = r^12

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ∃ b : ℕ, 0 < b ∧ b.Coprime m ∧
    ∃ r : ℕ, ∑ a ∈ (m*b).divisors, a = r^12

theorem main : H1 → H2 → OMA.R_oeis_a334353_R1.H3 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 300
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a334353_R1_H3_R1
