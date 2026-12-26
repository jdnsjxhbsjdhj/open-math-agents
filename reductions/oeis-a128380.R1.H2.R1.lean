import OMAReductions.R_oeis_a128380_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a128380_R1_H2_R1

open PowerSeries

def H1 : Prop :=
  ∀ k n : ℕ, k ≤ 300 → 25 ≤ k → 6 ≤ n → OMA.S_oeis_a128380.c k n ≠ 0

def H2 : Prop :=
  ∀ k n : ℕ, 300 < k → 25 ≤ k → 6 ≤ n → OMA.S_oeis_a128380.c k n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a128380_R1.H2 := by
  intro h1 h2 k n
  by_cases hle : k ≤ 300
  · exact h1 k n hle
  · exact h2 k n (by omega)

end OMA.R_oeis_a128380_R1_H2_R1
