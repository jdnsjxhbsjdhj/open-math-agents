import OMAReductions.R_oeis_a160433_R1

/-!
Split H4 at n = 300.
-/

namespace OMA.R_oeis_a160433_R1_H4_R1

open OMA.S_oeis_a160433

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Real.log ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) / 2 < (a n : ℝ)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Real.log ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) / 2 < (a n : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a160433_R1.H4 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a160433_R1_H4_R1
