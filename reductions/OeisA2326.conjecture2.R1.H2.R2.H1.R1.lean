import OMAReductions.R_OeisA2326_conjecture2_R1_H2_R2

/-!
Split H1 at p = 300.
-/

namespace OMA.R_OeisA2326_conjecture2_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → (p % 8 = 1 ∨ p % 8 = 7) →
    p ^ 2 ∣ 2 ^ (p / 2) - 1 → ¬ p ^ 3 ∣ 2 ^ (p / 2) - 1

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → (p % 8 = 1 ∨ p % 8 = 7) →
    p ^ 2 ∣ 2 ^ (p / 2) - 1 → ¬ p ^ 3 ∣ 2 ^ (p / 2) - 1

theorem main : H1 → H2 → OMA.R_OeisA2326_conjecture2_R1_H2_R2.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_OeisA2326_conjecture2_R1_H2_R2_H1_R1
