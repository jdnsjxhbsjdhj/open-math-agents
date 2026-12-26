import OMAReductions.R_Brocard_brocard_conjecture_R1_H2_R2

/-!
Split tail 33 ≤ x at x = 333.
-/

namespace OMA.R_Brocard_brocard_conjecture_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ x : ℕ, 33 ≤ x → x ≤ 333 → x % 2 = 1 →
    ∃ y : ℕ, x * (x + 1) < y ∧ y < (x + 1) ^ 2 ∧
      (y % 6 = 1 ∨ y % 6 = 5) ∧ ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ x → ¬ q ∣ y

def H2 : Prop :=
  ∀ x : ℕ, 333 < x → x % 2 = 1 →
    ∃ y : ℕ, x * (x + 1) < y ∧ y < (x + 1) ^ 2 ∧
      (y % 6 = 1 ∨ y % 6 = 5) ∧ ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ x → ¬ q ∣ y

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 x hlo
  by_cases hle : x ≤ 333
  · exact h1 x hlo hle
  · exact h2 x (by omega)

end OMA.R_Brocard_brocard_conjecture_R1_H2_R2_H2_R1
