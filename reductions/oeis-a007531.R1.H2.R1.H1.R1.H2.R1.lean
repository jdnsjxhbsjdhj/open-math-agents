import OMAReductions.R_oeis_a007531_R1_H2_R1_H1_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a007531_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 4096 < k → k + 1 < n → Even n → n % 3 = 1 →
    (n - 1).Coprime n → n.Coprime (n + 1) → (n - 1).Coprime (n + 1) →
    2 ^ (k.factorial.factorization 2) ∣ n →
    3 ^ (k.factorial.factorization 3) ∣ n - 1 →
    k.factorial < n ^ 3 →
    (∀ p : ℕ, p.Prime → p ≤ k →
      p ^ (k.factorial.factorization p) ∣ n - 1 ∨
      p ^ (k.factorial.factorization p) ∣ n ∨
      p ^ (k.factorial.factorization p) ∣ n + 1) →
    (∀ p : ℕ, p.Prime → (p ∣ n - 1 ∨ p ∣ n ∨ p ∣ n + 1) → p ≤ k) →
    n ^ 3 - n ≠ k.factorial

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 4096 < k → k + 1 < n → Even n → n % 3 = 1 →
    (n - 1).Coprime n → n.Coprime (n + 1) → (n - 1).Coprime (n + 1) →
    2 ^ (k.factorial.factorization 2) ∣ n →
    3 ^ (k.factorial.factorization 3) ∣ n - 1 →
    k.factorial < n ^ 3 →
    (∀ p : ℕ, p.Prime → p ≤ k →
      p ^ (k.factorial.factorization p) ∣ n - 1 ∨
      p ^ (k.factorial.factorization p) ∣ n ∨
      p ^ (k.factorial.factorization p) ∣ n + 1) →
    (∀ p : ℕ, p.Prime → (p ∣ n - 1 ∨ p ∣ n ∨ p ∣ n + 1) → p ≤ k) →
    n ^ 3 - n ≠ k.factorial

theorem main : H1 → H2 → OMA.R_oeis_a007531_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_oeis_a007531_R1_H2_R1_H1_R1_H2_R1
