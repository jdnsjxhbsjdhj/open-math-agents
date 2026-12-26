import OMAReductions.R_oeis_a219842_R2

/-!
Split H3 interval 100000000 < n at n = 100001000.
-/

namespace OMA.R_oeis_a219842_R2_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 100000000 < n → n ≤ 100001000 → ¬ 3 ∣ n →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3 * a + b ∧ (6 * a * b + 1).Prime ∧
      (6 * a * b - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 100001000 < n → ¬ 3 ∣ n →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 3 * a + b ∧ (6 * a * b + 1).Prime ∧
      (6 * a * b - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a219842_R2.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 100001000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a219842_R2_H3_R1
