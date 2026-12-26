import OMAReductions.R_oeis_a338139_R1_H2_R1_H2_R1

/-!
Split H1 interval 450 < n at n = 750.
-/

namespace OMA.R_oeis_a338139_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 750 → n % 4 = 2 →
    (¬ ∃ b z w : ℕ, ((∃ r : ℕ, b = 4 ^ r) ∨ b = 2 ∨ b = 5 ∨ b = 10) ∧
      n = b + z ^ 2 + w ^ 2) →
    ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k

def H2 : Prop :=
  ∀ n : ℕ, 750 < n → n % 4 = 2 →
    (¬ ∃ b z w : ℕ, ((∃ r : ℕ, b = 4 ^ r) ∨ b = 2 ∨ b = 5 ∨ b = 10) ∧
      n = b + z ^ 2 + w ^ 2) →
    ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k

theorem main : H1 → H2 → OMA.R_oeis_a338139_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a338139_R1_H2_R1_H2_R1_H1_R1
