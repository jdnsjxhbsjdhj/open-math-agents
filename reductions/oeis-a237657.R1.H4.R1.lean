import OMAReductions.R_oeis_a237657_R1

/-!
Split H4 interval 20 < n at n = 320.
-/

namespace OMA.R_oeis_a237657_R1_H4_R1

open OMA.S_oeis_a237657

def H1 : Prop :=
  ∀ n : ℕ, 20 < n → n ≤ 320 → ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (Nat.primeCounting (p ^ 2)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 320 < n → ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (Nat.primeCounting (p ^ 2)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a237657_R1.H4 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 320
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a237657_R1_H4_R1
