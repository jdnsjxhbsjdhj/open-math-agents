import OMAReductions.R_oeis_a234308_R1_H2_R1

/-!
Split tail 35 < n at n = 335.
-/

namespace OMA.R_oeis_a234308_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 35 < n → n ≤ 335 → (∃ k : ℕ, 0 < k ∧ k < n ∧ (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1).Prime ∧
      (Nat.totient (k ^ 2) * Nat.totient (n - k) + 1).Prime) ∧
    (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.totient j ^ 2 * Nat.totient (n - j) - 1).Prime ∧
      (Nat.totient j ^ 2 * Nat.totient (n - j) + 1).Prime)

def H2 : Prop :=
  ∀ n : ℕ, 335 < n → (∃ k : ℕ, 0 < k ∧ k < n ∧ (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1).Prime ∧
      (Nat.totient (k ^ 2) * Nat.totient (n - k) + 1).Prime) ∧
    (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.totient j ^ 2 * Nat.totient (n - j) - 1).Prime ∧
      (Nat.totient j ^ 2 * Nat.totient (n - j) + 1).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a234308_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 335
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a234308_R1_H2_R1_H2_R1
