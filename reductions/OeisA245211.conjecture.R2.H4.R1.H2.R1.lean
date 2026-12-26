import OMAReductions.R_OeisA245211_conjecture_R2_H4_R1

/-!
Split tail 0 < n at n = 300.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H4_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → ¬ Squarefree n →
    (∀ p : ℕ, p.Prime → p ∣ n →
      p ∣ ∑ d ∈ (n / p ^ n.factorization p).divisors, d * d.divisors.card) →
    OeisA245211.a n ≠ n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ¬ Squarefree n →
    (∀ p : ℕ, p.Prime → p ∣ n →
      p ∣ ∑ d ∈ (n / p ^ n.factorization p).divisors, d * d.divisors.card) →
    OeisA245211.a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H4_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA245211_conjecture_R2_H4_R1_H2_R1
