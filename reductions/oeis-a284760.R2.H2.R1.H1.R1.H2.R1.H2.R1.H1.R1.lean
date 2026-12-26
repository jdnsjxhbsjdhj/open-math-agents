import OMAReductions.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Split H1 interval 7 ≤ n at n = 307.
-/

namespace OMA.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 307 → Odd n → ¬ n.Prime → Squarefree n →
    (∀ d : ℕ, 1 < d → d ∣ n → d < n →
      ¬ ∀ p : ℕ, p.Prime → p ∣ d → n ≡ d [MOD (p ^ (2 * d.factorization p)).totient]) →
    (∀ p : ℕ, p.Prime → p ∣ n →
      5 ≤ p ∧ (¬ p - 1 ∣ n - 3) ∧ (¬ p - 1 ∣ n - 5)) →
    ¬ (n : ℤ) ^ 2 ∣ (bernoulli (n - 3)).num

def H2 : Prop :=
  ∀ n : ℕ, 307 < n → Odd n → ¬ n.Prime → Squarefree n →
    (∀ d : ℕ, 1 < d → d ∣ n → d < n →
      ¬ ∀ p : ℕ, p.Prime → p ∣ d → n ≡ d [MOD (p ^ (2 * d.factorization p)).totient]) →
    (∀ p : ℕ, p.Prime → p ∣ n →
      5 ≤ p ∧ (¬ p - 1 ∣ n - 3) ∧ (¬ p - 1 ∣ n - 5)) →
    ¬ (n : ℤ) ^ 2 ∣ (bernoulli (n - 3)).num

theorem main : H1 → H2 → OMA.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 307
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a284760_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
