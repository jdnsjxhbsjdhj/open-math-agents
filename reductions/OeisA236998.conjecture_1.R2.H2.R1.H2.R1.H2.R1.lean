import OMAReductions.R_OeisA236998_conjecture_1_R2_H2_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_OeisA236998_conjecture_1_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 997 < p →
    ∃ a b s : ℕ, 0 < a ∧ a < b ∧ a + b = p ∧
      a.totient * b.totient = 2 * s ^ 2

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 997 < p →
    ∃ a b s : ℕ, 0 < a ∧ a < b ∧ a + b = p ∧
      a.totient * b.totient = 2 * s ^ 2

theorem main : H1 → H2 → OMA.R_OeisA236998_conjecture_1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_OeisA236998_conjecture_1_R2_H2_R1_H2_R1_H2_R1
