import OMAReductions.R_oeis_a131658_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a131658_R1_H2_R1

open PowerSeries OMA.S_oeis_a131658
open OMA.S_oeis_a131658 MirrorPrimeExtensions

def H1 : Prop :=
  ∀ n u : ℕ, n ≤ 300 → 2≤n → 0<u → (u : ℚ) = (n.factorial : ℚ)*omegaFactor n →
    ∀ p : ℕ, p.Prime →
      (∃ d : ℕ, (n.factorial : ℚ)*(harmonic n-1) = ((u*p*d : ℕ) : ℚ)) →
        ∃ j : ℕ, 2≤j ∧ ∀ z : ℤ, expCoeff n (u*p) j ≠ (z : ℚ)

def H2 : Prop :=
  ∀ n u : ℕ, 300 < n → 2≤n → 0<u → (u : ℚ) = (n.factorial : ℚ)*omegaFactor n →
    ∀ p : ℕ, p.Prime →
      (∃ d : ℕ, (n.factorial : ℚ)*(harmonic n-1) = ((u*p*d : ℕ) : ℚ)) →
        ∃ j : ℕ, 2≤j ∧ ∀ z : ℤ, expCoeff n (u*p) j ≠ (z : ℚ)

theorem main : H1 → H2 → OMA.R_oeis_a131658_R1.H2 := by
  intro h1 h2 n u
  by_cases hle : n ≤ 300
  · exact h1 n u hle
  · exact h2 n u (by omega)

end OMA.R_oeis_a131658_R1_H2_R1
