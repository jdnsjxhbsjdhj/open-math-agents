import OMAReductions.R_oeis_a364332_R1

/-!
Split tail 2 < p at p = 300.
-/

namespace OMA.R_oeis_a364332_R1_H2_R1

open OMA.S_oeis_a364332 Finset

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → p ≤ 300 → steps (gpf (p-1)) < f (gpf (p-1)) → ∃ r < p, Nat.Prime r ∧ f (gpf (p-1)) < f r

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 300 < p → steps (gpf (p-1)) < f (gpf (p-1)) → ∃ r < p, Nat.Prime r ∧ f (gpf (p-1)) < f r

theorem main : H1 → H2 → OMA.R_oeis_a364332_R1.H2 := by
  intro h1 h2 p hp hp2 hlt
  by_cases hle : p ≤ 300
  · exact h1 p hp hp2 hle hlt
  · exact h2 p hp (by omega) hlt

end OMA.R_oeis_a364332_R1_H2_R1
