import OMAReductions.R_oeis_a007850_R1_H3_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a007850_R1_H3_R1_H2_R1

open Finset OMA.S_oeis_a007850 OMA.GiugaDeriv

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → IsGiuga n → Odd n → Even n.primeFactors.card →
    30678 ≤ n.primeFactors.card → n.primeFactors.card % 4 = 2 →
      (∑ p ∈ n.primeFactors, (1 / (p : ℚ))) < 3

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → IsGiuga n → Odd n → Even n.primeFactors.card →
    30678 ≤ n.primeFactors.card → n.primeFactors.card % 4 = 2 →
      (∑ p ∈ n.primeFactors, (1 / (p : ℚ))) < 3

theorem main : H1 → H2 → OMA.R_oeis_a007850_R1_H3_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a007850_R1_H3_R1_H2_R1
