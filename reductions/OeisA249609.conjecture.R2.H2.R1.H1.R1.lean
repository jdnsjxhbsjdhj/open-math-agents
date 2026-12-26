import OMAReductions.R_OeisA249609_conjecture_R2_H2_R1

/-!
Split H1 interval 5 ≤ e at e = 305.
-/

namespace OMA.R_OeisA249609_conjecture_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ e : ℕ, 5 ≤ e → e ≤ 305 → OeisA249609.isEvil ((2 ^ e).choose 2) = false →
    (∀ k : ℕ, 3 ≤ k → k ≤ 8 → OeisA249609.isEvil ((2 ^ e).choose k) = false) →
    ∃ k : ℕ, 9 ≤ k ∧ k ≤ 2 ^ (e - 1) ∧
      OeisA249609.isEvil ((2 ^ e).choose k) = true

def H2 : Prop :=
  ∀ e : ℕ, 305 < e → OeisA249609.isEvil ((2 ^ e).choose 2) = false →
    (∀ k : ℕ, 3 ≤ k → k ≤ 8 → OeisA249609.isEvil ((2 ^ e).choose k) = false) →
    ∃ k : ℕ, 9 ≤ k ∧ k ≤ 2 ^ (e - 1) ∧
      OeisA249609.isEvil ((2 ^ e).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R2_H2_R1.H1 := by
  intro h1 h2 e hlo
  by_cases hle : e ≤ 305
  · exact h1 e hlo hle
  · exact h2 e (by omega)

end OMA.R_OeisA249609_conjecture_R2_H2_R1_H1_R1
