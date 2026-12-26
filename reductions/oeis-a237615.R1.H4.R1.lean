import OMAReductions.R_oeis_a237615_R1

/-!
Split H4 interval 15 < n at n = 315.
-/

namespace OMA.R_oeis_a237615_R1_H4_R1

open OMA.S_oeis_a237615

def H1 : Prop :=
  ∀ n : ℕ, 15 < n → n ≤ 315 → ∃ k, 0 < k ∧ k < n ∧ (Nat.primeCounting k - 1).Prime ∧
            (Nat.primeCounting (k * n)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 315 < n → ∃ k, 0 < k ∧ k < n ∧ (Nat.primeCounting k - 1).Prime ∧
            (Nat.primeCounting (k * n)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a237615_R1.H4 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 315
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a237615_R1_H4_R1
