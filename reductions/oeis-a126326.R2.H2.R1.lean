import OMAReductions.R_oeis_a126326_R2

/-!
Split H2 interval 16 < n at n = 316.
-/

namespace OMA.R_oeis_a126326_R2_H2_R1

open OMA.S_oeis_a126326
open PowerSeries

def H1 : Prop :=
  ∀ n : ℕ, 16 < n → n ≤ 316 → Even n →
    (a n : ℤ) = 2 * a (n - 2) + 4 * a (n - 4) - 2 * a (n - 6)

def H2 : Prop :=
  ∀ n : ℕ, 316 < n → Even n →
    (a n : ℤ) = 2 * a (n - 2) + 4 * a (n - 4) - 2 * a (n - 6)

theorem main : H1 → H2 → OMA.R_oeis_a126326_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 316
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a126326_R2_H2_R1
