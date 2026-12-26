import OMAReductions.R_OeisA120424_conjecture2_R2_H2_R1

/-!
Split H2 at i = 300.
-/

namespace OMA.R_OeisA120424_conjecture2_R2_H2_R1_H2_R1

open OeisA120424

def H1 : Prop :=
  ∀ i k : ℕ, i ≤ 300 → 9 ≤ i → f (a i) = 2 ^ (k + 1) →
    ∃ j l : ℕ, i < j ∧ f (a j) = 2 ^ (l + 1)

def H2 : Prop :=
  ∀ i k : ℕ, 300 < i → 9 ≤ i → f (a i) = 2 ^ (k + 1) →
    ∃ j l : ℕ, i < j ∧ f (a j) = 2 ^ (l + 1)

theorem main : H1 → H2 → OMA.R_OeisA120424_conjecture2_R2_H2_R1.H2 := by
  intro h1 h2 i k
  by_cases hle : i ≤ 300
  · exact h1 i k hle
  · exact h2 i k (by omega)

end OMA.R_OeisA120424_conjecture2_R2_H2_R1_H2_R1
