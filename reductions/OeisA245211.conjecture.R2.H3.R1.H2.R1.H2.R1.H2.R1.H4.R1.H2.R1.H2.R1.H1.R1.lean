import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Squarefree n →
    (n.primeFactors.card = 265 ∨ n.primeFactors.card = 299 ∨
      n.primeFactors.card = 305 ∨ n.primeFactors.card = 335 ∨
      n.primeFactors.card = 355) →
    OeisA245211.a n ≠ n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Squarefree n →
    (n.primeFactors.card = 265 ∨ n.primeFactors.card = 299 ∨
      n.primeFactors.card = 305 ∨ n.primeFactors.card = 335 ∨
      n.primeFactors.card = 355) →
    OeisA245211.a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
