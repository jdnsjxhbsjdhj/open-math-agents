import OMAReductions.R_OeisA110835_conjecture_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_OeisA110835_conjecture_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 300 → p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬r.Prime) →
    ∀ n : ℕ, 9 ≤ n → p < n * (n - 3) → n * 7 < q →
      q - p + p % n ≤ 2 * n

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬r.Prime) →
    ∀ n : ℕ, 9 ≤ n → p < n * (n - 3) → n * 7 < q →
      q - p + p % n ≤ 2 * n

theorem main : H1 → H2 → OMA.R_OeisA110835_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 p q
  by_cases hle : p ≤ 300
  · exact h1 p q hle
  · exact h2 p q (by omega)

end OMA.R_OeisA110835_conjecture_R1_H2_R1_H2_R1
