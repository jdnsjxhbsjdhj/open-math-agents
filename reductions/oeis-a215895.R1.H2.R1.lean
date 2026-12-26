import OMAReductions.R_oeis_a215895_R1

/-!
Split tail 94532497 < p at 94532797.
-/

namespace OMA.R_oeis_a215895_R1_H2_R1

open OMA.S_oeis_a215895

def H1 : Prop :=
  ∀ p : ℕ, 94532497 < p → p ≤ 94532797 → p.Prime → ∃ t ∈ Finset.Icc 1 (p/90), (p - 3*(30*t)).Prime ∧ (p - 2*(30*t)).Prime ∧ (p - 1*(30*t)).Prime ∧ (p + 1*(30*t)).Prime ∧ (p + 2*(30*t)).Prime ∧ (p + 3*(30*t)).Prime

def H2 : Prop :=
  ∀ p : ℕ, 94532797 < p → p.Prime → ∃ t ∈ Finset.Icc 1 (p/90), (p - 3*(30*t)).Prime ∧ (p - 2*(30*t)).Prime ∧ (p - 1*(30*t)).Prime ∧ (p + 1*(30*t)).Prime ∧ (p + 2*(30*t)).Prime ∧ (p + 3*(30*t)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a215895_R1.H2 := by
  intro h1 h2 p hp hpr
  by_cases hle : p ≤ 94532797
  · exact h1 p hp hle hpr
  · exact h2 p (by omega) hpr

end OMA.R_oeis_a215895_R1_H2_R1
