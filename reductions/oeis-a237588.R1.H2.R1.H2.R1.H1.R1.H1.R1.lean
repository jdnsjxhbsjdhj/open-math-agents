import OMAReductions.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1

/-!
Split H1 at b = 300.
-/

namespace OMA.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1_H1_R1

open ArithmeticFunction
open Finset

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 300 → Odd b → 1 < b → 3 < (b*b).minFac → (b*b).primeFactors.card = 3 →
    (∀ p e m : ℕ, p.Prime → 0 < e → ¬ p ∣ m → b*b = p^e*m →
      p^e + p - 1 ≤ 3*sigma 1 m ∧ 3*sigma 1 m < 4*m) →
    3 * sigma 1 (b*b) + 1 ≠ 4*(b*b)

def H2 : Prop :=
  ∀ b : ℕ, 300 < b → Odd b → 1 < b → 3 < (b*b).minFac → (b*b).primeFactors.card = 3 →
    (∀ p e m : ℕ, p.Prime → 0 < e → ¬ p ∣ m → b*b = p^e*m →
      p^e + p - 1 ≤ 3*sigma 1 m ∧ 3*sigma 1 m < 4*m) →
    3 * sigma 1 (b*b) + 1 ≠ 4*(b*b)

theorem main : H1 → H2 → OMA.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 b
  by_cases hle : b ≤ 300
  · exact h1 b hle
  · exact h2 b (by omega)

end OMA.R_oeis_a237588_R1_H2_R1_H2_R1_H1_R1_H1_R1
