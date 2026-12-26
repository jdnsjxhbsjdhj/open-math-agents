import OMAReductions.R_DubnerConjecture_dubner_conjecture_R1_H2_R1

/-!
Split H1 interval 10000 < n at n = 11000.
-/

namespace OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R1_H1_R1

open DubnerConjecture

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 11000 → n % 6 = 0 →
    ¬ IsTwinPrime (n - 3) → ¬ IsTwinPrime (n - 5) → ¬ IsTwinPrime (n - 7) →
    ¬ IsTwinPrime (n - 11) → ¬ IsTwinPrime (n - 13) → ¬ IsTwinPrime (n - 17) →
    ¬ IsTwinPrime (n - 19) →
    ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q - 2).Prime ∧
      29 ≤ p ∧ 31 ≤ q ∧ p % 6 = 5 ∧ q % 6 = 1 ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 11000 < n → n % 6 = 0 →
    ¬ IsTwinPrime (n - 3) → ¬ IsTwinPrime (n - 5) → ¬ IsTwinPrime (n - 7) →
    ¬ IsTwinPrime (n - 11) → ¬ IsTwinPrime (n - 13) → ¬ IsTwinPrime (n - 17) →
    ¬ IsTwinPrime (n - 19) →
    ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q - 2).Prime ∧
      29 ≤ p ∧ 31 ≤ q ∧ p % 6 = 5 ∧ q % 6 = 1 ∧ p + q = n

theorem main : H1 → H2 → OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 11000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R1_H1_R1
