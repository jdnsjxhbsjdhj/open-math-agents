import OMAReductions.R_DubnerConjecture_dubner_conjecture_R1_H2_R2

/-!
Split H1 interval 30000 < n at n = 31000.
-/

namespace OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 30000 < n → n ≤ 31000 → Even n → n % 6 = 0 →
    ∃ p q : ℕ, DubnerConjecture.IsTwinPrime p ∧ DubnerConjecture.IsTwinPrime q ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 31000 < n → Even n → n % 6 = 0 →
    ∃ p q : ℕ, DubnerConjecture.IsTwinPrime p ∧ DubnerConjecture.IsTwinPrime q ∧ p + q = n

theorem main : H1 → H2 → OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 31000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R2_H1_R1
