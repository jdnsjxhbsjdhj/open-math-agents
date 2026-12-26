import OMAReductions.R_oeis_a282290_R1_H3_R1

/-!
Split tail 200 < n at n = 500.
-/

namespace OMA.R_oeis_a282290_R1_H3_R1_H2_R1

open OMA.S_oeis_a282290

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 500 → n % 4 = 1 →
    ¬(∀ u : ℕ, u + 2 ≤ n →
      ((∃ k : ℕ, u = 2 ^ (k + 2)) ∨
        ∃ p j : ℕ, p.Prime ∧ p % 4 = 3 ∧ u = p ^ (2 * j + 3)) →
      ∃ r : ℕ, r.Prime ∧ r ≤ (n - u).sqrt ∧ r ^ 2 ∣ n - u)

def H2 : Prop :=
  ∀ n : ℕ, 500 < n → n % 4 = 1 →
    ¬(∀ u : ℕ, u + 2 ≤ n →
      ((∃ k : ℕ, u = 2 ^ (k + 2)) ∨
        ∃ p j : ℕ, p.Prime ∧ p % 4 = 3 ∧ u = p ^ (2 * j + 3)) →
      ∃ r : ℕ, r.Prime ∧ r ≤ (n - u).sqrt ∧ r ^ 2 ∣ n - u)

theorem main : H1 → H2 → OMA.R_oeis_a282290_R1_H3_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 500
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a282290_R1_H3_R1_H2_R1
