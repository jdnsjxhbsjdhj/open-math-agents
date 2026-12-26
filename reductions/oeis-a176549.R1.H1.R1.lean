import OMAReductions.R_oeis_a176549_R1

/-!
Split H1 interval 8 ≤ m at m = 308.
-/

namespace OMA.R_oeis_a176549_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 8 ≤ m → m ≤ 308 → (m % 4 = 0 ∨ m % 4 = 3) → m % 7 ≠ 3 → m % 19 ≠ 4 → m % 19 ≠ 14 →
    (18 * m ^ 2 + 18 * m + 1).Prime → ¬ (2 ^ (18 * m ^ 2 + 18 * m + 1) - 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 308 < m → (m % 4 = 0 ∨ m % 4 = 3) → m % 7 ≠ 3 → m % 19 ≠ 4 → m % 19 ≠ 14 →
    (18 * m ^ 2 + 18 * m + 1).Prime → ¬ (2 ^ (18 * m ^ 2 + 18 * m + 1) - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a176549_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 308
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a176549_R1_H1_R1
