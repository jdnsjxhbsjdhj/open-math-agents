import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →
    5 ≤ (p - 2).primeFactors.card → p % 96 = 1 → 5 ∣ p - 2 →
    97 ≤ (p - 2).primeFactors.card →
    (p - 1 = Nat.totient (p - 2) * 3 →
      ∃ q ∈ (p - 2).primeFactors, 1800000 ≤ q) →
    p - 1 ≠ Nat.totient (p - 2) * 3

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →
    5 ≤ (p - 2).primeFactors.card → p % 96 = 1 → 5 ∣ p - 2 →
    97 ≤ (p - 2).primeFactors.card →
    (p - 1 = Nat.totient (p - 2) * 3 →
      ∃ q ∈ (p - 2).primeFactors, 1800000 ≤ q) →
    p - 1 ≠ Nat.totient (p - 2) * 3

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
