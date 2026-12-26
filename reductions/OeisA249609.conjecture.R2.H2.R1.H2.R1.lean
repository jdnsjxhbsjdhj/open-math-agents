import OMAReductions.R_OeisA249609_conjecture_R2_H2_R1

/-!
Split H2 at e = 300.
-/

namespace OMA.R_OeisA249609_conjecture_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ e d : ℕ, e ≤ 300 → 15 ≤ d → d < 2 ^ e →
    ¬ (∃ a : ℕ, 1 ≤ a ∧ d = 2 ^ a + 1 ∧ (3 * a ≤ e ∨ (e - a) % 2 = 1)) →
    OeisA249609.isEvil d = true →
    (if 0 < d ∧ 2 * d - 1 < 2 ^ e ∧ d * (d - 1) < 2 ^ e then
      (Nat.digits 2 (d - 1)).count 1 % 2 ≠ (Nat.digits 2 (d.choose 2)).count 1 % 2
    else OeisA249609.isEvil ((2 ^ e + d).choose 2) = false) →
    (∀ k : ℕ, 3 ≤ k → k ≤ 8 → OeisA249609.isEvil ((2 ^ e + d).choose k) = false) →
    ∃ k : ℕ, 9 ≤ k ∧ k ≤ (2 ^ e + d) / 2 ∧
      OeisA249609.isEvil ((2 ^ e + d).choose k) = true

def H2 : Prop :=
  ∀ e d : ℕ, 300 < e → 15 ≤ d → d < 2 ^ e →
    ¬ (∃ a : ℕ, 1 ≤ a ∧ d = 2 ^ a + 1 ∧ (3 * a ≤ e ∨ (e - a) % 2 = 1)) →
    OeisA249609.isEvil d = true →
    (if 0 < d ∧ 2 * d - 1 < 2 ^ e ∧ d * (d - 1) < 2 ^ e then
      (Nat.digits 2 (d - 1)).count 1 % 2 ≠ (Nat.digits 2 (d.choose 2)).count 1 % 2
    else OeisA249609.isEvil ((2 ^ e + d).choose 2) = false) →
    (∀ k : ℕ, 3 ≤ k → k ≤ 8 → OeisA249609.isEvil ((2 ^ e + d).choose k) = false) →
    ∃ k : ℕ, 9 ≤ k ∧ k ≤ (2 ^ e + d) / 2 ∧
      OeisA249609.isEvil ((2 ^ e + d).choose k) = true

theorem main : H1 → H2 → OMA.R_OeisA249609_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 e d
  by_cases hle : e ≤ 300
  · exact h1 e d hle
  · exact h2 e d (by omega)

end OMA.R_OeisA249609_conjecture_R2_H2_R1_H2_R1
