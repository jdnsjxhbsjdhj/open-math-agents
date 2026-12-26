import OMAReductions.R_arxiv_2303_02832_R2

/-!
Split H1 at j = 300.
-/

namespace OMA.R_arxiv_2303_02832_R2_H1_R1

open OMA.S_arxiv_2303_02832
open scoped BigOperators
open OMA.S_arxiv_2303_02832

def H1 : Prop :=
  ∀ j n : ℕ, j ≤ 300 → 2 ≤ j → 2 ≤ n →
    (fun r : ℝ => Real.exp (r - 1))^[j-1] 2 < (h 1 n : ℝ) →
      h j n ≠ 2

def H2 : Prop :=
  ∀ j n : ℕ, 300 < j → 2 ≤ j → 2 ≤ n →
    (fun r : ℝ => Real.exp (r - 1))^[j-1] 2 < (h 1 n : ℝ) →
      h j n ≠ 2

theorem main : H1 → H2 → OMA.R_arxiv_2303_02832_R2.H1 := by
  intro h1 h2 j n
  by_cases hle : j ≤ 300
  · exact h1 j n hle
  · exact h2 j n (by omega)

end OMA.R_arxiv_2303_02832_R2_H1_R1
