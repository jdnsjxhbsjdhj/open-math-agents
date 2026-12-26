import OMAReductions.R_oeis_a350877_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a350877_R1_H2_R1

open OMA.S_oeis_a350877

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → Odd m → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ sisyphus n = m

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → Odd m → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ sisyphus n = m

theorem main : H1 → H2 → OMA.R_oeis_a350877_R1.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a350877_R1_H2_R1
