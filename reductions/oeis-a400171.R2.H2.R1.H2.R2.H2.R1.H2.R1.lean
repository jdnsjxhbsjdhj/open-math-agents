import OMAReductions.R_oeis_a400171_R2_H2_R1_H2_R2_H2_R1

/-!
Split tail 1 < k at k = 301.
-/

namespace OMA.R_oeis_a400171_R2_H2_R1_H2_R2_H2_R1_H2_R1

open OMA.S_oeis_a400171
open Finset Nat

def H1 : Prop :=
  ∀ k : ℕ, 1 < k → k ≤ 301 → (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →
    Squarefree k → 9 ≤ k.primeFactors.card →
    primorialLog k ∣ arithmeticDerivative k →
    arithmeticDerivative k / primorialLog k = 1

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →
    Squarefree k → 9 ≤ k.primeFactors.card →
    primorialLog k ∣ arithmeticDerivative k →
    arithmeticDerivative k / primorialLog k = 1

theorem main : H1 → H2 → OMA.R_oeis_a400171_R2_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 301
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a400171_R2_H2_R1_H2_R2_H2_R1_H2_R1
