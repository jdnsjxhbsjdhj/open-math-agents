import OMAReductions.R_oeis_a219842_R2

/-!
Split H1 interval 357 < n at n = 50000178.
-/

namespace OMA.R_oeis_a219842_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 357 < n → n ≤ 50000178 → n ≤ 100000000 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧
      (2 * x * y - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 50000178 < n → n ≤ 100000000 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (2 * x * y + 1).Prime ∧
      (2 * x * y - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a219842_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 50000178
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a219842_R2_H1_R1
