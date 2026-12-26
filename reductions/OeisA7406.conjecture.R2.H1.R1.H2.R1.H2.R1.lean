import OMAReductions.R_OeisA7406_conjecture_R2_H1_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_OeisA7406_conjecture_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 2047 < p → p ∣ (bernoulli' (p - 3)).num.natAbs →
    ¬ p ^ 3 ∣ OeisA7406.a ((p - 1) / 2)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 2047 < p → p ∣ (bernoulli' (p - 3)).num.natAbs →
    ¬ p ^ 3 ∣ OeisA7406.a ((p - 1) / 2)

theorem main : H1 → H2 → OMA.R_OeisA7406_conjecture_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_OeisA7406_conjecture_R2_H1_R1_H2_R1_H2_R1
