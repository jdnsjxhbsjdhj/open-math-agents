import OMAReductions.R_oeis_a007531_R1_H2_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a007531_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 4096 < k → k + 1 < n → n % 12 = 1 →
    (∃ A C : ℕ,
      A % 2 = 1 ∧ C % 2 = 1 ∧ 5 ≤ A ∧ 0 < C ∧
      n - 1 = 2 ^ (k.factorial.factorization 2 - 1) * A ∧
      n + 1 = 2 * C ∧
      Nat.Coprime A n ∧ Nat.Coprime n C ∧ Nat.Coprime A C ∧
      A * n * C = k.factorial / 2 ^ k.factorial.factorization 2 ∧
      2 ^ k < n ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ k →
        (p ^ k.factorial.factorization p ∣ A ∨
         p ^ k.factorial.factorization p ∣ n ∨
         p ^ k.factorial.factorization p ∣ C) ∧
        p ^ k.factorial.factorization p ≤ n)) →
    n ^ 3 - n ≠ k.factorial

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 4096 < k → k + 1 < n → n % 12 = 1 →
    (∃ A C : ℕ,
      A % 2 = 1 ∧ C % 2 = 1 ∧ 5 ≤ A ∧ 0 < C ∧
      n - 1 = 2 ^ (k.factorial.factorization 2 - 1) * A ∧
      n + 1 = 2 * C ∧
      Nat.Coprime A n ∧ Nat.Coprime n C ∧ Nat.Coprime A C ∧
      A * n * C = k.factorial / 2 ^ k.factorial.factorization 2 ∧
      2 ^ k < n ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ k →
        (p ^ k.factorial.factorization p ∣ A ∨
         p ^ k.factorial.factorization p ∣ n ∨
         p ^ k.factorial.factorization p ∣ C) ∧
        p ^ k.factorial.factorization p ≤ n)) →
    n ^ 3 - n ≠ k.factorial

theorem main : H1 → H2 → OMA.R_oeis_a007531_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_oeis_a007531_R1_H2_R1_H2_R1_H1_R1
