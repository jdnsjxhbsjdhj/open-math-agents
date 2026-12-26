import OMAReductions.R_oeis_a210452_R1_H2_R1

/-!
Split tail 1345 < p at p = 1645.
-/

namespace OMA.R_oeis_a210452_R1_H2_R1_H2_R1

open OMA.S_oeis_a210452

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 1345 < p → p ≤ 1645 → ∃ k : ℕ, k < p ∧ (k-1).Prime ∧ (k+1).Prime ∧ Practical k ∧ p ≤ (∑ d ∈ k.divisors, d) + 1

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1645 < p → ∃ k : ℕ, k < p ∧ (k-1).Prime ∧ (k+1).Prime ∧ Practical k ∧ p ≤ (∑ d ∈ k.divisors, d) + 1

theorem main : H1 → H2 → OMA.R_oeis_a210452_R1_H2_R1.H2 := by
  intro h1 h2 p hp hp1
  by_cases hle : p ≤ 1645
  · exact h1 p hp hp1 hle
  · exact h2 p hp (by omega)

end OMA.R_oeis_a210452_R1_H2_R1_H2_R1
