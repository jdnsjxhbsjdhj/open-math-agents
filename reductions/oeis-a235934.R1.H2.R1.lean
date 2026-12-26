import OMAReductions.R_oeis_a235934_R1

/-!
Split H2 at N = 300.
-/

namespace OMA.R_oeis_a235934_R1_H2_R1

open OMA.S_oeis_a235934

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → ∃ p : ℕ, N ≤ p ∧ p ∈ S

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → ∃ p : ℕ, N ≤ p ∧ p ∈ S

theorem main : H1 → H2 → OMA.R_oeis_a235934_R1.H2 := by
  intro h1 h2 N
  by_cases hle : N ≤ 300
  · exact h1 N hle
  · exact h2 N (by omega)

end OMA.R_oeis_a235934_R1_H2_R1
