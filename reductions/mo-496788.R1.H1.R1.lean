import OMAReductions.R_mo_496788_R1

/-!
Split H1 interval 11 ≤ B at B = 311.
-/

namespace OMA.R_mo_496788_R1_H1_R1

def H1 : Prop :=
  ∀ B : ℕ, 11 ≤ B → B ≤ 311 → Even B → ∃ r p : ℕ, r.Prime ∧ B < p ∧ p.Prime ∧ p ≠ r ∧
    p ∣ (2 ^ r - 1).totient ∧ ¬ p ^ 2 ∣ (2 ^ r - 1).totient

def H2 : Prop :=
  ∀ B : ℕ, 311 < B → Even B → ∃ r p : ℕ, r.Prime ∧ B < p ∧ p.Prime ∧ p ≠ r ∧
    p ∣ (2 ^ r - 1).totient ∧ ¬ p ^ 2 ∣ (2 ^ r - 1).totient

theorem main : H1 → H2 → OMA.R_mo_496788_R1.H1 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 311
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_mo_496788_R1_H1_R1
