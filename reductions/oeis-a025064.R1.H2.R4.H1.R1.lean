import OMAReductions.R_oeis_a025064_R1_H2_R4

/-!
Split H1 interval 200000 < N at N = 201000.
-/

namespace OMA.R_oeis_a025064_R1_H2_R4_H1_R1

open OMA.S_oeis_a025064 Finset

def H1 : Prop :=
  ∀ N : ℕ, 200000 < N → N ≤ 201000 → N ≤ 75 * 10 ^ 18 → N % 4 = 2 → Squarefree N →
    2 ^ (N.primeFactors.card - 1) <
      ((Finset.Icc 1 N ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun p =>
        -(p.1 : ℤ) < 2 * p.2 ∧ 2 * p.2 ≤ (p.1 : ℤ) ∧
          (p.1 : ℤ) ∣ (N : ℤ) + p.2 ^ 2 ∧ (p.1 : ℤ) ^ 2 ≤ (N : ℤ) + p.2 ^ 2 ∧
          ((p.1 : ℤ) ^ 2 = (N : ℤ) + p.2 ^ 2 → 0 ≤ p.2)).card

def H2 : Prop :=
  ∀ N : ℕ, 201000 < N → N ≤ 75 * 10 ^ 18 → N % 4 = 2 → Squarefree N →
    2 ^ (N.primeFactors.card - 1) <
      ((Finset.Icc 1 N ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun p =>
        -(p.1 : ℤ) < 2 * p.2 ∧ 2 * p.2 ≤ (p.1 : ℤ) ∧
          (p.1 : ℤ) ∣ (N : ℤ) + p.2 ^ 2 ∧ (p.1 : ℤ) ^ 2 ≤ (N : ℤ) + p.2 ^ 2 ∧
          ((p.1 : ℤ) ^ 2 = (N : ℤ) + p.2 ^ 2 → 0 ≤ p.2)).card

theorem main : H1 → H2 → OMA.R_oeis_a025064_R1_H2_R4.H1 := by
  intro h1 h2 N hlo
  by_cases hle : N ≤ 201000
  · exact h1 N hlo hle
  · exact h2 N (by omega)

end OMA.R_oeis_a025064_R1_H2_R4_H1_R1
