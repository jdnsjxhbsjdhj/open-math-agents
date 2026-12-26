import OMAReductions.R_oeis_a234308_R1_H4_R2

/-!
Split tail 80 < n at n = 380.
-/

namespace OMA.R_oeis_a234308_R1_H4_R2_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 80 < n → n ≤ 380 → ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 380 < n → ∃ k x : ℕ, 0 < k ∧ k < n ∧ sigma 1 k * Nat.totient (n - k) + 1 = x ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a234308_R1_H4_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 380
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a234308_R1_H4_R2_H2_R1
