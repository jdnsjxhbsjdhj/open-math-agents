import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1_H2_R1_H1_R1

open SierpinskiEgyptianFractionConjecture

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → p % 180 = 1 → 18001 < p → ¬ ((p + 4) / 5).Prime →
    (∀ q : ℕ, q ∣ (p + 4) / 5 → q % 4 ≠ 3) →
    (¬ ∃ d : ℕ, d ∣ (p * ((p + 9) / 5)) ^ 2 ∧ d % 9 = 7) →
    (¬ ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∣ p + a ∧ 5 * a ∣ d + 1) →
    ¬ ((5 * p + 1) / 6).Prime →
    (∀ q : ℕ, q.Prime → q ∣ (5 * p + 1) / 6 → q % 5 = 1) →
    p % 7 = 1 → p % 13 = 1 → HasSierpinskiDecomposition p

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → p % 180 = 1 → 18001 < p → ¬ ((p + 4) / 5).Prime →
    (∀ q : ℕ, q ∣ (p + 4) / 5 → q % 4 ≠ 3) →
    (¬ ∃ d : ℕ, d ∣ (p * ((p + 9) / 5)) ^ 2 ∧ d % 9 = 7) →
    (¬ ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∣ p + a ∧ 5 * a ∣ d + 1) →
    ¬ ((5 * p + 1) / 6).Prime →
    (∀ q : ℕ, q.Prime → q ∣ (5 * p + 1) / 6 → q % 5 = 1) →
    p % 7 = 1 → p % 13 = 1 → HasSierpinskiDecomposition p

theorem main : H1 → H2 → OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R1_H2_R1_H1_R1
