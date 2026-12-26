import OMAReductions.R_oeis_a080735_R1

/-!
Split H1 interval 2 ≤ x at x = 302.
-/

namespace OMA.R_oeis_a080735_R1_H1_R1

open OMA.S_oeis_a080735

def H1 : Prop :=
  ∀ x : ℕ, 2 ≤ x → x ≤ 302 → ∃ L : ℝ,
    Filter.Tendsto (fun n : ℕ => (((Finset.Ico 1 n).filter (fun k => (a x 1 k).Prime)).card : ℝ) / Real.sqrt (n : ℝ))
      Filter.atTop (nhds L)

def H2 : Prop :=
  ∀ x : ℕ, 302 < x → ∃ L : ℝ,
    Filter.Tendsto (fun n : ℕ => (((Finset.Ico 1 n).filter (fun k => (a x 1 k).Prime)).card : ℝ) / Real.sqrt (n : ℝ))
      Filter.atTop (nhds L)

theorem main : H1 → H2 → OMA.R_oeis_a080735_R1.H1 := by
  intro h1 h2 x hlo
  by_cases hle : x ≤ 302
  · exact h1 x hlo hle
  · exact h2 x (by omega)

end OMA.R_oeis_a080735_R1_H1_R1
