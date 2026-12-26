import OMAReductions.R_OeisA250131_conjecture_2_R1

/-!
Split H3 at p = 300.
-/

namespace OMA.R_OeisA250131_conjecture_2_R1_H3_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → ∃ k : ℕ, 1 ≤ k ∧ OeisA250131.b k = p

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → ∃ k : ℕ, 1 ≤ k ∧ OeisA250131.b k = p

theorem main : H1 → H2 → OMA.R_OeisA250131_conjecture_2_R1.H3 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_OeisA250131_conjecture_2_R1_H3_R1
