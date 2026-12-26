import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H1_R1_H1_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1

open SierpinskiEgyptianFractionConjecture

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → p % 1260 = 1 → 18001 < p → ((p + 4) / 5).Prime →
    (∀ d : ℕ, d ∣ p + 5 → d % 5 ≠ 4) →
    (∀ d : ℕ, d ∣ p ^ 2 + 5 → d % 5 ≠ 4) →
    (∀ d : ℕ, d ∣ p + 1 → d % 5 ≠ 4) →
    ((p + 5) / 6).Prime →
    (∀ r : ℕ, r ∣ (p + 9) / 10 → r % 9 = 1) →
    ¬ ((p + 9) / 10).Prime →
    (∀ r : ℕ, r ∣ (p + 14) / 15 → r % 7 = 1) →
    ¬ ((p + 14) / 15).Prime → HasSierpinskiDecomposition p

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → p % 1260 = 1 → 18001 < p → ((p + 4) / 5).Prime →
    (∀ d : ℕ, d ∣ p + 5 → d % 5 ≠ 4) →
    (∀ d : ℕ, d ∣ p ^ 2 + 5 → d % 5 ≠ 4) →
    (∀ d : ℕ, d ∣ p + 1 → d % 5 ≠ 4) →
    ((p + 5) / 6).Prime →
    (∀ r : ℕ, r ∣ (p + 9) / 10 → r % 9 = 1) →
    ¬ ((p + 9) / 10).Prime →
    (∀ r : ℕ, r ∣ (p + 14) / 15 → r % 7 = 1) →
    ¬ ((p + 14) / 15).Prime → HasSierpinskiDecomposition p

theorem main : H1 → H2 → OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H1_R1_H1_R1_H2_R1_H2_R1
