import OMAReductions.R_oeis_a064807_R1_H3_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a064807_R1_H3_R2_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ n j : ℕ, n ≤ 300 → 0 < n → 0 < j → sigma 1 n = n * (9 * j) →
    (n % 9 = 5 → 5 ∣ n) ∧ (n % 9 = 7 → 7 ∣ n)

def H2 : Prop :=
  ∀ n j : ℕ, 300 < n → 0 < n → 0 < j → sigma 1 n = n * (9 * j) →
    (n % 9 = 5 → 5 ∣ n) ∧ (n % 9 = 7 → 7 ∣ n)

theorem main : H1 → H2 → OMA.R_oeis_a064807_R1_H3_R2.H1 := by
  intro h1 h2 n j
  by_cases hle : n ≤ 300
  · exact h1 n j hle
  · exact h2 n j (by omega)

end OMA.R_oeis_a064807_R1_H3_R2_H1_R1
