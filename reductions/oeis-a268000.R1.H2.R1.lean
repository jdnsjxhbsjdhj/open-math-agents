import OMAReductions.R_oeis_a268000_R1

/-!
Split tail 2 ≤ k at k = 302.
-/

namespace OMA.R_oeis_a268000_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 302 → Odd k → Squarefree k →
    (∀ p ∈ k.primeFactors, (p - 1) ∣ (k - 1) ∧ p ∣ k / p - 1) → k.Prime

-- Proved part.

/-- If `D q = N` with `D` prime to `k`, then `k` divides the numerator of `q` iff it divides `N`
(the reduced denominator of `q` divides `D`). -/

def H2 : Prop :=
  ∀ k : ℕ, 302 < k → Odd k → Squarefree k →
    (∀ p ∈ k.primeFactors, (p - 1) ∣ (k - 1) ∧ p ∣ k / p - 1) → k.Prime

-- Proved part.

/-- If `D q = N` with `D` prime to `k`, then `k` divides the numerator of `q` iff it divides `N`
(the reduced denominator of `q` divides `D`). -/

theorem main : H1 → H2 → OMA.R_oeis_a268000_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 302
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a268000_R1_H2_R1
