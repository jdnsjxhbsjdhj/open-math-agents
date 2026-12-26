import OMAReductions.R_oeis_a067843_R1_H2_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_oeis_a067843_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q b : ℕ, q ≤ 300 → q.Prime → q % 4 = 3 → 7 ≤ q → 2 ≤ b →
    (∀ p ∈ (2 * q ^ b - 3).primeFactors, p % 3 = 2) →
    Nat.totient (2 * q ^ b - 3) + 2 ≠ Nat.totient (q ^ b)

def H2 : Prop :=
  ∀ q b : ℕ, 300 < q → q.Prime → q % 4 = 3 → 7 ≤ q → 2 ≤ b →
    (∀ p ∈ (2 * q ^ b - 3).primeFactors, p % 3 = 2) →
    Nat.totient (2 * q ^ b - 3) + 2 ≠ Nat.totient (q ^ b)

theorem main : H1 → H2 → OMA.R_oeis_a067843_R1_H2_R1.H2 := by
  intro h1 h2 q b
  by_cases hle : q ≤ 300
  · exact h1 q b hle
  · exact h2 q b (by omega)

end OMA.R_oeis_a067843_R1_H2_R1_H2_R1
