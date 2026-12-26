import OMAReductions.R_oeis_a234308_R1_H1_R1

/-!
Split tail 40 < n at n = 340.
-/

namespace OMA.R_oeis_a234308_R1_H1_R1_H2_R1

open OMA.S_oeis_a234308

def H1 : Prop :=
  ∀ n : ℕ, 40 < n → n ≤ 340 → ∃ k : ℕ, 0 < k ∧ 2 * k ≤ n ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1)

def H2 : Prop :=
  ∀ n : ℕ, 340 < n → ∃ k : ℕ, 0 < k ∧ 2 * k ≤ n ∧ IsSophieGermain (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a234308_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 340
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a234308_R1_H1_R1_H2_R1
