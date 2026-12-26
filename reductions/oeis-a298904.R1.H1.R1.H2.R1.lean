import OMAReductions.R_oeis_a298904_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a298904_R1_H1_R1_H2_R1

open OMA.S_oeis_a298904

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → ∃ B : ℕ, ∀ q ∈ Reach p, q % 12 = 1 →
    3 ≤ (2 * q - 1).primeFactors.card → ∀ r, Step q r → r ≤ B

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → ∃ B : ℕ, ∀ q ∈ Reach p, q % 12 = 1 →
    3 ≤ (2 * q - 1).primeFactors.card → ∀ r, Step q r → r ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a298904_R1_H1_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a298904_R1_H1_R1_H2_R1
