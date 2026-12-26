import OMAReductions.R_OeisA215926_conjecture_2_R2_H1_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_OeisA215926_conjecture_2_R2_H1_R1_H1_R1

open OeisA215926

def H1 : Prop :=
  ∀ m k : ℕ, m ≤ 300 → 1 ≤ m → nextPrimeTwoPow m < 2 * k → k < 2 ^ m → Odd k →
    ∑ d ∈ k.divisors, d ≠ 2 * k - 1

def H2 : Prop :=
  ∀ m k : ℕ, 300 < m → 1 ≤ m → nextPrimeTwoPow m < 2 * k → k < 2 ^ m → Odd k →
    ∑ d ∈ k.divisors, d ≠ 2 * k - 1

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_2_R2_H1_R1.H1 := by
  intro h1 h2 m k
  by_cases hle : m ≤ 300
  · exact h1 m k hle
  · exact h2 m k (by omega)

end OMA.R_OeisA215926_conjecture_2_R2_H1_R1_H1_R1
