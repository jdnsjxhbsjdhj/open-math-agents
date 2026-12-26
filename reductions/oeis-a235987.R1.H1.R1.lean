import OMAReductions.R_oeis_a235987_R1

/-!
Split H1 interval 38 ≤ n at n = 338.
-/

namespace OMA.R_oeis_a235987_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 38 ≤ n → n ≤ 338 → ∃ j : ℕ, j + 1 < n ∧
      OMA.S_oeis_a235987.PrimRootTwo (Nat.nth Nat.Prime j + Nat.totient (n - (j + 1))) ∧
      (2 * (Nat.nth Nat.Prime j + Nat.totient (n - (j + 1))) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 338 < n → ∃ j : ℕ, j + 1 < n ∧
      OMA.S_oeis_a235987.PrimRootTwo (Nat.nth Nat.Prime j + Nat.totient (n - (j + 1))) ∧
      (2 * (Nat.nth Nat.Prime j + Nat.totient (n - (j + 1))) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a235987_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 338
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a235987_R1_H1_R1
