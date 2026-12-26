import OMAReductions.R_oeis_a064807_R1_H3_R2

/-!
Split H3 at n = 300.
-/

namespace OMA.R_oeis_a064807_R1_H3_R2_H3_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 0 < n → n % 9 = 7 → ¬ 9 ∣ k → (Odd n ∨ k ≠ 2) →
    (∀ p : ℕ, p.Prime → p % 3 = 2 → Even (n.factorization p)) →
    sigma 3 n % 9 = 4 * k % 9 → sigma 1 n = n * k → 7 ∣ n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a064807.R1.H2.R2.lean#L8-L20 (via LTS Wiki)

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 0 < n → n % 9 = 7 → ¬ 9 ∣ k → (Odd n ∨ k ≠ 2) →
    (∀ p : ℕ, p.Prime → p % 3 = 2 → Even (n.factorization p)) →
    sigma 3 n % 9 = 4 * k % 9 → sigma 1 n = n * k → 7 ∣ n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a064807.R1.H2.R2.lean#L8-L20 (via LTS Wiki)

theorem main : H1 → H2 → OMA.R_oeis_a064807_R1_H3_R2.H3 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_oeis_a064807_R1_H3_R2_H3_R1
