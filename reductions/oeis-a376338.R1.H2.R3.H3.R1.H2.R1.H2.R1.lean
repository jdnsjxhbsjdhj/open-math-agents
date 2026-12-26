import OMAReductions.R_oeis_a376338_R1_H2_R3_H3_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a376338_R1_H2_R3_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a376338 Finset

def H1 : Prop :=
  ∀ p h : ℕ, p ≤ 300 → p.Prime → p % 16 = 3 → p % 3 ≠ 1 →
    11000 < (2*p^(2*h+1)+1).primeFactors.card →
    2 ^ ((2*p^(2*h+1)+1).primeFactors.card + 1) ∣ p^(2*h)*(p-1)-2 →
    (∀ q ∈ (2*p^(2*h+1)+1).primeFactors, q % 6 = 5) →
    ¬ IsTerm (2*p^(2*h+1))

def H2 : Prop :=
  ∀ p h : ℕ, 300 < p → p.Prime → p % 16 = 3 → p % 3 ≠ 1 →
    11000 < (2*p^(2*h+1)+1).primeFactors.card →
    2 ^ ((2*p^(2*h+1)+1).primeFactors.card + 1) ∣ p^(2*h)*(p-1)-2 →
    (∀ q ∈ (2*p^(2*h+1)+1).primeFactors, q % 6 = 5) →
    ¬ IsTerm (2*p^(2*h+1))

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R3_H3_R1_H2_R1.H2 := by
  intro h1 h2 p h
  by_cases hle : p ≤ 300
  · exact h1 p h hle
  · exact h2 p h (by omega)

end OMA.R_oeis_a376338_R1_H2_R3_H3_R1_H2_R1_H2_R1
