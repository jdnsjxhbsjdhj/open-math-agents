import OMAReductions.R_oeis_a227760_R1_H2_R1

/-!
Split tail 0 < n at n = 300.
-/

namespace OMA.R_oeis_a227760_R1_H2_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → ¬ n.Prime →
    (∀ p : ℕ, p.Prime → p ∣ sigma 1 n →
      sigma 1 (sigma 1 n / p ^ (sigma 1 n).factorization p) % p = n % p) →
    sigma 1 (sigma 1 n) ≠ sigma 1 n + n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ¬ n.Prime →
    (∀ p : ℕ, p.Prime → p ∣ sigma 1 n →
      sigma 1 (sigma 1 n / p ^ (sigma 1 n).factorization p) % p = n % p) →
    sigma 1 (sigma 1 n) ≠ sigma 1 n + n

theorem main : H1 → H2 → OMA.R_oeis_a227760_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a227760_R1_H2_R1_H2_R1
