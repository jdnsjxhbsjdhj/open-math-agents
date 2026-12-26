import OMAReductions.R_oeis_a239232_R1

/-!
Split H3 interval 38 < n at n = 338.
-/

namespace OMA.R_oeis_a239232_R1_H3_R1

open OMA.S_oeis_a239232

def H1 : Prop :=
  ∀ n : ℕ, 38 < n → n ≤ 338 → ∃ k, 1 ≤ k ∧ k ≤ n ∧ (p (n + k)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 338 < n → ∃ k, 1 ≤ k ∧ k ≤ n ∧ (p (n + k)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a239232_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 338
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a239232_R1_H3_R1
