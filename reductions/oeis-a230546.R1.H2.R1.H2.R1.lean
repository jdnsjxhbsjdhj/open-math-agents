import OMAReductions.R_oeis_a230546_R1_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a230546_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k p t : ℕ, k ≤ 300 → 2 ≤ k → p.Prime → p ^ 2 + 1 = 2 * k ^ 2 →
    1001 < k + t ^ 2 →
      ∃ l u : ℕ, k + t ^ 2 = l + u ^ 2 ∧ (2 * l ^ 2 - 1).Prime

def H2 : Prop :=
  ∀ k p t : ℕ, 300 < k → 2 ≤ k → p.Prime → p ^ 2 + 1 = 2 * k ^ 2 →
    1001 < k + t ^ 2 →
      ∃ l u : ℕ, k + t ^ 2 = l + u ^ 2 ∧ (2 * l ^ 2 - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a230546_R1_H2_R1.H2 := by
  intro h1 h2 k p t
  by_cases h : k ≤ 300
  · exact h1 k p t h
  · exact h2 k p t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a230546_R1_H2_R1_H2_R1
