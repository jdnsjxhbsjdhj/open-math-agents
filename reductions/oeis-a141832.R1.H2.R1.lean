import OMAReductions.R_oeis_a141832_R1

/-!
Split H2 interval 150 < n at n = 450.
-/

namespace OMA.R_oeis_a141832_R1_H2_R1

open OMA.S_oeis_a141832

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 450 → ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5

theorem main : H1 → H2 → OMA.R_oeis_a141832_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 450
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a141832_R1_H2_R1
