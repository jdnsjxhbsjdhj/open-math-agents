import OMAReductions.R_Brocard_brocard_conjecture_R1_H2_R2

/-!
Split H1 interval 34 ≤ x at x = 334.
-/

namespace OMA.R_Brocard_brocard_conjecture_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ x : ℕ, 34 ≤ x → x ≤ 334 → x % 2 = 0 →
    ∃ y : ℕ, x * (x + 1) < y ∧ y < (x + 1) ^ 2 ∧
      (y % 6 = 1 ∨ y % 6 = 5) ∧ ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ x → ¬ q ∣ y

def H2 : Prop :=
  ∀ x : ℕ, 334 < x → x % 2 = 0 →
    ∃ y : ℕ, x * (x + 1) < y ∧ y < (x + 1) ^ 2 ∧
      (y % 6 = 1 ∨ y % 6 = 5) ∧ ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ x → ¬ q ∣ y

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_R1_H2_R2.H1 := by
  intro h1 h2 x hlo
  by_cases hle : x ≤ 334
  · exact h1 x hlo hle
  · exact h2 x (by omega)

end OMA.R_Brocard_brocard_conjecture_R1_H2_R2_H1_R1
