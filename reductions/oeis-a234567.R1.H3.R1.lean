import OMAReductions.R_oeis_a234567_R1

/-!
Split H3 interval 2500 < n at n = 3500.
-/

namespace OMA.R_oeis_a234567_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 2500 < n → n ≤ 3500 → ∃ k m p : ℕ, 0 < k ∧ 3 ≤ m ∧ k + m = n ∧
      p = Nat.totient k + Nat.totient m / 2 + 1 ∧
      p.Prime ∧ (OMA.S_oeis_a234567.P (p - 1)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 3500 < n → ∃ k m p : ℕ, 0 < k ∧ 3 ≤ m ∧ k + m = n ∧
      p = Nat.totient k + Nat.totient m / 2 + 1 ∧
      p.Prime ∧ (OMA.S_oeis_a234567.P (p - 1)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a234567_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3500
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a234567_R1_H3_R1
