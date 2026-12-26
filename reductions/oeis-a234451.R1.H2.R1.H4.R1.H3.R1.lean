import OMAReductions.R_oeis_a234451_R1_H2_R1_H4_R1

/-!
Split H3 interval 50000 < n at n = 51000.
-/

namespace OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → n ≤ 51000 → ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

def H2 : Prop :=
  ∀ n : ℕ, 51000 < n → ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

theorem main : H1 → H2 → OMA.R_oeis_a234451_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 51000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a234451_R1_H2_R1_H4_R1_H3_R1
