import OMAReductions.R_oeis_a069803_R2

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a069803_R2_H2_R1

open OMA.S_oeis_a069803

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 300 → 100000 ≤ p → p+1000 ≤ q → q ≤ 2*p →
    p.Prime → q.Prime → IsPalindrome p → IsPalindrome q →
    ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → 100000 ≤ p → p+1000 ≤ q → q ≤ 2*p →
    p.Prime → q.Prime → IsPalindrome p → IsPalindrome q →
    ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q

theorem main : H1 → H2 → OMA.R_oeis_a069803_R2.H2 := by
  intro h1 h2 p q
  by_cases hle : p ≤ 300
  · exact h1 p q hle
  · exact h2 p q (by omega)

end OMA.R_oeis_a069803_R2_H2_R1
