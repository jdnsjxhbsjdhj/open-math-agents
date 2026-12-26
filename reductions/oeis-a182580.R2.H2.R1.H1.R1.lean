import OMAReductions.R_oeis_a182580_R2_H2_R1

/-!
Split H1 interval 12 < k at k = 312.
-/

namespace OMA.R_oeis_a182580_R2_H2_R1_H1_R1

open Nat

def H1 : Prop :=
  ∀ k : ℕ, 12 < k → k ≤ 312 → ∀ c0 c1 c2 c3 : ℕ,
    c0 ≤ c1 → c1 ≤ c2 → c2 ≤ c3 → k + 1 ≤ c3 → c3 ≤ 2 * k - 2 →
    ∀ t < fib (2 * k + 2) + fib (2 * k) - 1,
      t ^ 2 + (fib (2 * c0) + fib (2 * c1 + 1) + fib (2 * c2 + 2) + fib (2 * c3 + 3)) ≠
        (fib (2 * k + 2) + fib (2 * k)) ^ 2 + 1

def H2 : Prop :=
  ∀ k : ℕ, 312 < k → ∀ c0 c1 c2 c3 : ℕ,
    c0 ≤ c1 → c1 ≤ c2 → c2 ≤ c3 → k + 1 ≤ c3 → c3 ≤ 2 * k - 2 →
    ∀ t < fib (2 * k + 2) + fib (2 * k) - 1,
      t ^ 2 + (fib (2 * c0) + fib (2 * c1 + 1) + fib (2 * c2 + 2) + fib (2 * c3 + 3)) ≠
        (fib (2 * k + 2) + fib (2 * k)) ^ 2 + 1

theorem main : H1 → H2 → OMA.R_oeis_a182580_R2_H2_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 312
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a182580_R2_H2_R1_H1_R1
