import OMAReductions.R_oeis_a216590_R1

/-!
Split tail 5082095279 < p at 5082095579.
-/

namespace OMA.R_oeis_a216590_R1_H2_R1

open OMA.S_oeis_a216590

def H1 : Prop :=
  ∀ p : ℕ, 5082095279 < p → p ≤ 5082095579 → p.Prime → ∃ t ∈ Finset.Icc 1 (p/1470), ∀ i ∈ Finset.Icc 1 7, (p-i*(210*t)).Prime

def H2 : Prop :=
  ∀ p : ℕ, 5082095579 < p → p.Prime → ∃ t ∈ Finset.Icc 1 (p/1470), ∀ i ∈ Finset.Icc 1 7, (p-i*(210*t)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a216590_R1.H2 := by
  intro h1 h2 p hp hpr
  by_cases hle : p ≤ 5082095579
  · exact h1 p hp hle hpr
  · exact h2 p (by omega) hpr

end OMA.R_oeis_a216590_R1_H2_R1
