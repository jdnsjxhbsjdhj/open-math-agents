import OMAReductions.R_oeis_a159843_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a159843_R1_H2_R1

open Filter Asymptotics

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |2 * (((OMA.S_oeis_a159843.countSumTwoRatCubes N) : ℕ) : ℤ) - 1 * (((N) : ℕ) : ℤ)| < 2 * (((N) : ℕ) : ℤ)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |2 * (((OMA.S_oeis_a159843.countSumTwoRatCubes N) : ℕ) : ℤ) - 1 * (((N) : ℕ) : ℤ)| < 2 * (((N) : ℕ) : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a159843_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a159843_R1_H2_R1
