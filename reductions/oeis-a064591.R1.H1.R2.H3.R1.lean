import OMAReductions.R_oeis_a064591_R1_H1_R2

/-!
Split H3 at p = 300.
-/

namespace OMA.R_oeis_a064591_R1_H1_R2_H3_R1

def H1 : Prop :=
  ∀ p a s : ℕ, p ≤ 300 → Nat.Prime p → p % 4 = 1 → a % 4 = 1 → 5 ≤ a →
    Odd s → Nat.Coprime p s →
    (Finset.range (a + 1)).sum (fun i => p ^ i) * (Nat.divisors (s ^ 2)).sum id ≠
      2 * (p ^ a * s ^ 2)

def H2 : Prop :=
  ∀ p a s : ℕ, 300 < p → Nat.Prime p → p % 4 = 1 → a % 4 = 1 → 5 ≤ a →
    Odd s → Nat.Coprime p s →
    (Finset.range (a + 1)).sum (fun i => p ^ i) * (Nat.divisors (s ^ 2)).sum id ≠
      2 * (p ^ a * s ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a064591_R1_H1_R2.H3 := by
  intro h1 h2 p a s
  by_cases h : p ≤ 300
  · exact h1 p a s h
  · exact h2 p a s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a064591_R1_H1_R2_H3_R1
