import OMAReductions.R_OeisA7406_conjecture_R2_H1_R1

/-!
Split H4 at p = 300.
-/

namespace OMA.R_OeisA7406_conjecture_R2_H1_R1_H4_R1

open Finset

def H1 : Prop :=
  ∀ p t : ℕ, p ≤ 300 → p.Prime → 2047 < p → (p - 1) / 2 < t → t ≤ p - 8 →
    p < 2 * (p - 1 - t).factorial ^ 2 →
    p ∣ OeisA7406.a (p - 1 - t) →
    ¬ p ^ 3 ∣ OeisA7406.a t

def H2 : Prop :=
  ∀ p t : ℕ, 300 < p → p.Prime → 2047 < p → (p - 1) / 2 < t → t ≤ p - 8 →
    p < 2 * (p - 1 - t).factorial ^ 2 →
    p ∣ OeisA7406.a (p - 1 - t) →
    ¬ p ^ 3 ∣ OeisA7406.a t

theorem main : H1 → H2 → OMA.R_OeisA7406_conjecture_R2_H1_R1.H4 := by
  intro h1 h2 p t
  by_cases hle : p ≤ 300
  · exact h1 p t hle
  · exact h2 p t (by omega)

end OMA.R_OeisA7406_conjecture_R2_H1_R1_H4_R1
