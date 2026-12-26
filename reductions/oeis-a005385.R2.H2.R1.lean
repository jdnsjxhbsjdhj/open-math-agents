import OMAReductions.R_oeis_a005385_R2

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a005385_R2_H2_R1

open OMA.S_oeis_a005385

def H1 : Prop :=
  ∀ p r : ℕ, p ≤ 300 → 2 ^ 128 ≤ p → IsSafePrime p → p < r → IsSafePrime r →
    (∀ t : ℕ, p < t → t < r → ¬ IsSafePrime t) → r < 2 * p

def H2 : Prop :=
  ∀ p r : ℕ, 300 < p → 2 ^ 128 ≤ p → IsSafePrime p → p < r → IsSafePrime r →
    (∀ t : ℕ, p < t → t < r → ¬ IsSafePrime t) → r < 2 * p

theorem main : H1 → H2 → OMA.R_oeis_a005385_R2.H2 := by
  intro h1 h2 p r
  by_cases hle : p ≤ 300
  · exact h1 p r hle
  · exact h2 p r (by omega)

end OMA.R_oeis_a005385_R2_H2_R1
