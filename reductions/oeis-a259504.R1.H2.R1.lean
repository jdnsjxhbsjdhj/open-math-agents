import OMAReductions.R_oeis_a259504_R1

/-!
Split H2 at B = 300.
-/

namespace OMA.R_oeis_a259504_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ (S : Finset ℕ) (w : ℕ → ℝ),
    (∀ n ∈ S, B < n ∧ 0 ≤ w n) ∧
    (∑ n ∈ S, w n) < 5 * ∑ n ∈ S, (if (3*n+1).Prime then w n else 0) ∧
    2 * (∑ n ∈ S, w n) < 5 * ∑ n ∈ S, (if cardFactors (10*n+3) = 2 then w n else 0) ∧
    2 * (∑ n ∈ S, w n) < 5 * ∑ n ∈ S, (if cardFactors (4*n+1) = 2 then w n else 0)

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ (S : Finset ℕ) (w : ℕ → ℝ),
    (∀ n ∈ S, B < n ∧ 0 ≤ w n) ∧
    (∑ n ∈ S, w n) < 5 * ∑ n ∈ S, (if (3*n+1).Prime then w n else 0) ∧
    2 * (∑ n ∈ S, w n) < 5 * ∑ n ∈ S, (if cardFactors (10*n+3) = 2 then w n else 0) ∧
    2 * (∑ n ∈ S, w n) < 5 * ∑ n ∈ S, (if cardFactors (4*n+1) = 2 then w n else 0)

theorem main : H1 → H2 → OMA.R_oeis_a259504_R1.H2 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_oeis_a259504_R1_H2_R1
