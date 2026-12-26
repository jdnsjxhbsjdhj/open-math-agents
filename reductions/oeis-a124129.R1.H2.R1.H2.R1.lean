import OMAReductions.R_oeis_a124129_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a124129_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n p q : ℕ, n ≤ 300 → 32 ≤ p → p.Prime → p % 4 = 3 → q.Prime →
    n ^ 2 + n < p → p ≤ (n + 1) ^ 2 → (n + 1) ^ 2 < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
    q - (n + 1) ^ 2 < p - (n ^ 2 + n)

def H2 : Prop :=
  ∀ n p q : ℕ, 300 < n → 32 ≤ p → p.Prime → p % 4 = 3 → q.Prime →
    n ^ 2 + n < p → p ≤ (n + 1) ^ 2 → (n + 1) ^ 2 < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
    q - (n + 1) ^ 2 < p - (n ^ 2 + n)

theorem main : H1 → H2 → OMA.R_oeis_a124129_R1_H2_R1.H2 := by
  intro h1 h2 n p q
  by_cases h : n ≤ 300
  · exact h1 n p q h
  · exact h2 n p q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a124129_R1_H2_R1_H2_R1
