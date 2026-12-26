import OMAReductions.R_arxiv_2407_05827_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_arxiv_2407_05827_R2_H2_R1

open OMA.S_arxiv_2407_05827
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 4 ≤ n → ∀ (D : Fin n → Fin n → Prop), (∀ v, ¬ D v v) →
    0 ≤ geometricDegree D → 1 ≤ bicliqueNumber D → bicliqueNumber D ≤ n →
    ∃ k : ℕ, (k : ℤ) ≤ Int.ceil ((geometricDegree D + 1 + (bicliqueNumber D : ℝ)) / 2) ∧
      ∃ c : Fin n → Fin k, IsDicoloring D c

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 4 ≤ n → ∀ (D : Fin n → Fin n → Prop), (∀ v, ¬ D v v) →
    0 ≤ geometricDegree D → 1 ≤ bicliqueNumber D → bicliqueNumber D ≤ n →
    ∃ k : ℕ, (k : ℤ) ≤ Int.ceil ((geometricDegree D + 1 + (bicliqueNumber D : ℝ)) / 2) ∧
      ∃ c : Fin n → Fin k, IsDicoloring D c

theorem main : H1 → H2 → OMA.R_arxiv_2407_05827_R2.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_arxiv_2407_05827_R2_H2_R1
