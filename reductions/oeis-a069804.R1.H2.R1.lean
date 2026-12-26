import OMAReductions.R_oeis_a069804_R1

namespace OMA.R_oeis_a069804_R1_H2_R1

open OMA.S_oeis_a069804

/-- Every consecutive palindromic-prime upper member `q ≤ 100` belongs to `{3, 5, 7, 11}`. -/
def H1 : Prop :=
  ∀ q : ℕ, q ≤ 100 → IsPalindrome q →
    (∃ p : ℕ, p.Prime ∧ IsPalindrome p ∧ IsNextPrime p q) →
    q ∈ ({3, 5, 7, 11, 191, 797, 929} : Set ℕ)

/-- Completeness direction restricted to `q > 100`. -/
def H2 : Prop :=
  ∀ q : ℕ, 100 < q → IsPalindrome q →
    (∃ p : ℕ, p.Prime ∧ IsPalindrome p ∧ IsNextPrime p q) →
    q ∈ ({3, 5, 7, 11, 191, 797, 929} : Set ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a069804_R1.H2 := by
  intro h1 h2 q ⟨hpal, hp⟩
  by_cases hle : q ≤ 100
  · exact h1 q hle hpal hp
  · exact h2 q (by omega) hpal hp

end OMA.R_oeis_a069804_R1_H2_R1
