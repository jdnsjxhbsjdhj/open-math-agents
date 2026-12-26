import OMAReductions.R_oeis_a002387_R2_H1_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_oeis_a002387_R2_H1_R1_H3_R1

open Real
open OMA.R_oeis_a002387_R2

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 100 < n → Even n → 675211 < k →
    (k : ℝ) ^ 2 + k + 7 / 24 ≤ exp (2 * ((n : ℝ) - eulerMascheroniConstant)) →
    exp (2 * ((n : ℝ) - eulerMascheroniConstant)) < (k : ℝ) ^ 2 + k + 1 / 3 →
    (k : ℝ) ^ 2 + k + 1 / 3 - 1 / (27 * ((k : ℝ) + 1) ^ 2) < exp (2 * ((n : ℝ) - eulerMascheroniConstant))

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 100 < n → Even n → 675211 < k →
    (k : ℝ) ^ 2 + k + 7 / 24 ≤ exp (2 * ((n : ℝ) - eulerMascheroniConstant)) →
    exp (2 * ((n : ℝ) - eulerMascheroniConstant)) < (k : ℝ) ^ 2 + k + 1 / 3 →
    (k : ℝ) ^ 2 + k + 1 / 3 - 1 / (27 * ((k : ℝ) + 1) ^ 2) < exp (2 * ((n : ℝ) - eulerMascheroniConstant))

theorem main : H1 → H2 → OMA.R_oeis_a002387_R2_H1_R1.H3 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_oeis_a002387_R2_H1_R1_H3_R1
