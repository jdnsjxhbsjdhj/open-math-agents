import OMAReductions.R_arxiv_2212_04444_R1_H1_R2

/-!
Split H3 interval 49999 ≤ k at k = 50999.
-/

namespace OMA.R_arxiv_2212_04444_R1_H1_R2_H3_R1

open OMA.S_arxiv_2212_04444

def H1 : Prop :=
  ∀ k : ℕ, 49999 ≤ k → k ≤ 50999 → (19 : ℝ) / 100 / (2 * (k : ℝ) + 3)^3 < transition (k + 1) - transition k

def H2 : Prop :=
  ∀ k : ℕ, 50999 < k → (19 : ℝ) / 100 / (2 * (k : ℝ) + 3)^3 < transition (k + 1) - transition k

theorem main : H1 → H2 → OMA.R_arxiv_2212_04444_R1_H1_R2.H3 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 50999
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_arxiv_2212_04444_R1_H1_R2_H3_R1
