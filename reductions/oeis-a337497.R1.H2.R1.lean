import OMAReductions.R_oeis_a337497_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a337497_R1_H2_R1

open OMA.S_oeis_a337497 Real Finset

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 1 < n → cnt k = n →
    (log (log n) < 2000 ∨
      (n : ℝ) ≤ exp (0.995 * log n) +
        (((Icc 2 (k+1)).filter fun b =>
          b - 1 ∈ Nat.digits b k ∧ ¬ b ∣ k+1).card : ℝ)) →
    log n ^ (sqrt 2 * log n) < (k : ℝ)

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 1 < n → cnt k = n →
    (log (log n) < 2000 ∨
      (n : ℝ) ≤ exp (0.995 * log n) +
        (((Icc 2 (k+1)).filter fun b =>
          b - 1 ∈ Nat.digits b k ∧ ¬ b ∣ k+1).card : ℝ)) →
    log n ^ (sqrt 2 * log n) < (k : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a337497_R1.H2 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_oeis_a337497_R1_H2_R1
