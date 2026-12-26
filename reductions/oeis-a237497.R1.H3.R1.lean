import OMAReductions.R_oeis_a237497_R1

/-!
Split H3 interval 10 < n at n = 310.
-/

namespace OMA.R_oeis_a237497_R1_H3_R1

open OMA.S_oeis_a237497

def H1 : Prop :=
  ∀ n : ℕ, 10 < n → n ≤ 310 → ∃ k, 0 < k ∧ k < n ∧ (2 * k + 1).Prime ∧
          (Nat.primeCounting (k * (n - k))).Prime

def H2 : Prop :=
  ∀ n : ℕ, 310 < n → ∃ k, 0 < k ∧ k < n ∧ (2 * k + 1).Prime ∧
          (Nat.primeCounting (k * (n - k))).Prime

theorem main : H1 → H2 → OMA.R_oeis_a237497_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 310
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a237497_R1_H3_R1
