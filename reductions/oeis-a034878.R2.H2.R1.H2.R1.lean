import OMAReductions.R_oeis_a034878_R2_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a034878_R2_H2_R1_H2_R1

open OMA.S_oeis_a034878

def H1 : Prop :=
  ∀ k d : ℕ, k ≤ 300 → 11 ≤ k → 3 ≤ d → 2 * d < k →
    (∀ q : ℕ, k - d < q → q ≤ k → ¬q.Prime) →
    (∃ p : ℕ, p.Prime ∧ p ∣ k.descFactorial d ∧ 19 < p) →
    IsJordanPolya (k.descFactorial d) → IsJordanPolya k

def H2 : Prop :=
  ∀ k d : ℕ, 300 < k → 11 ≤ k → 3 ≤ d → 2 * d < k →
    (∀ q : ℕ, k - d < q → q ≤ k → ¬q.Prime) →
    (∃ p : ℕ, p.Prime ∧ p ∣ k.descFactorial d ∧ 19 < p) →
    IsJordanPolya (k.descFactorial d) → IsJordanPolya k

theorem main : H1 → H2 → OMA.R_oeis_a034878_R2_H2_R1.H2 := by
  intro h1 h2 k d
  by_cases hle : k ≤ 300
  · exact h1 k d hle
  · exact h2 k d (by omega)

end OMA.R_oeis_a034878_R2_H2_R1_H2_R1
