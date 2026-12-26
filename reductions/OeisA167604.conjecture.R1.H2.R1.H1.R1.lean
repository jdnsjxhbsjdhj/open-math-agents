import OMAReductions.R_OeisA167604_conjecture_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_OeisA167604_conjecture_R1_H2_R1_H1_R1

open OeisA167604

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → (∀ n : ℕ, ¬ p ∣ product n) →
    ¬ IsSquare (-1 : ZMod p) → ∃ i : ℕ, ¬ IsSquare (a (i + 1) : ZMod p)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → (∀ n : ℕ, ¬ p ∣ product n) →
    ¬ IsSquare (-1 : ZMod p) → ∃ i : ℕ, ¬ IsSquare (a (i + 1) : ZMod p)

theorem main : H1 → H2 → OMA.R_OeisA167604_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_OeisA167604_conjecture_R1_H2_R1_H1_R1
