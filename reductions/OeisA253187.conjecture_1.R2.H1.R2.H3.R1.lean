import OMAReductions.R_OeisA253187_conjecture_1_R2_H1_R2

/-!
Split H3 at d = 300.
-/

namespace OMA.R_OeisA253187_conjecture_1_R2_H1_R2_H3_R1

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 300 → Squarefree d → d % 24 = 7 → d ∉ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) →
    (∃ a b c : ℕ, a % 6 = b % 6 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d) →
    ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → Squarefree d → d % 24 = 7 → d ∉ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ) →
    (∃ a b c : ℕ, a % 6 = b % 6 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d) →
    ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d

theorem main : H1 → H2 → OMA.R_OeisA253187_conjecture_1_R2_H1_R2.H3 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_OeisA253187_conjecture_1_R2_H1_R2_H3_R1
