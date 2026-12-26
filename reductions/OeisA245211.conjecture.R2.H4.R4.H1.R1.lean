import OMAReductions.R_OeisA245211_conjecture_R2_H4_R4

/-!
Split H1 interval 0 < n at n = 300.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H4_R4_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → ¬ Squarefree n →
    (∀ p ∈ n.primeFactors, n.factorization p % 4 = 0 ∨ n.factorization p % 4 = 1) →
    (∃ p ∈ n.primeFactors, n.factorization p % 4 = 1) → OeisA245211.a n ≠ n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ¬ Squarefree n →
    (∀ p ∈ n.primeFactors, n.factorization p % 4 = 0 ∨ n.factorization p % 4 = 1) →
    (∃ p ∈ n.primeFactors, n.factorization p % 4 = 1) → OeisA245211.a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H4_R4.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA245211_conjecture_R2_H4_R4_H1_R1
