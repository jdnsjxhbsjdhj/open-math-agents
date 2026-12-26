import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Squarefree n → 99 ≤ n.primeFactors.card →
    Odd n.primeFactors.card →
    (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) →
    (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) →
    n.primeFactors.card ≠ 115 → n.primeFactors.card ≠ 133 →
    n.primeFactors.card ≠ 145 → n.primeFactors.card ≠ 159 →
    n.primeFactors.card ≠ 161 → n.primeFactors.card ≠ 185 →
    n.primeFactors.card ≠ 187 → n.primeFactors.card ≠ 205 →
    n.primeFactors.card ≠ 209 → n.primeFactors.card ≠ 215 →
    n.primeFactors.card ≠ 221 → n.primeFactors.card ≠ 265 →
    n.primeFactors.card ≠ 295 → n.primeFactors.card ≠ 299 →
    n.primeFactors.card ≠ 305 → n.primeFactors.card ≠ 329 →
    n.primeFactors.card ≠ 335 → n.primeFactors.card ≠ 355 →
    OeisA245211.a n ≠ n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Squarefree n → 99 ≤ n.primeFactors.card →
    Odd n.primeFactors.card →
    (∀ q k : ℕ, q.Prime → 0 < k → n.primeFactors.card ≠ q ^ k) →
    (∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n.primeFactors.card + 1 ∧ p % 3 = 2) →
    n.primeFactors.card ≠ 115 → n.primeFactors.card ≠ 133 →
    n.primeFactors.card ≠ 145 → n.primeFactors.card ≠ 159 →
    n.primeFactors.card ≠ 161 → n.primeFactors.card ≠ 185 →
    n.primeFactors.card ≠ 187 → n.primeFactors.card ≠ 205 →
    n.primeFactors.card ≠ 209 → n.primeFactors.card ≠ 215 →
    n.primeFactors.card ≠ 221 → n.primeFactors.card ≠ 265 →
    n.primeFactors.card ≠ 295 → n.primeFactors.card ≠ 299 →
    n.primeFactors.card ≠ 305 → n.primeFactors.card ≠ 329 →
    n.primeFactors.card ≠ 335 → n.primeFactors.card ≠ 355 →
    OeisA245211.a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
