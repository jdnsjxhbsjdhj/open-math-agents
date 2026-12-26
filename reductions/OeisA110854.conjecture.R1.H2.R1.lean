import OMAReductions.R_OeisA110854_conjecture_R1

/-!
Split tail 32 < d at d = 332.
-/

namespace OMA.R_OeisA110854_conjecture_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, 32 < d → d ≤ 332 → (d = 1 ∨ Even d) →
    ∃ n : ℕ, 0 < n ∧ d = (OeisA110854.a n).natAbs

def H2 : Prop :=
  ∀ d : ℕ, 332 < d → (d = 1 ∨ Even d) →
    ∃ n : ℕ, 0 < n ∧ d = (OeisA110854.a n).natAbs

theorem main : H1 → H2 → OMA.R_OeisA110854_conjecture_R1.H2 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 332
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_OeisA110854_conjecture_R1_H2_R1
