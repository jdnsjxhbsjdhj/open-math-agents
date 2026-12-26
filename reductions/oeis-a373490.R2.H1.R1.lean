import OMAReductions.R_oeis_a373490_R2

/-!
Split H1 interval 2 ≤ k at k = 302.
-/

namespace OMA.R_oeis_a373490_R2_H1_R1

open scoped BigOperators
open OMA.S_oeis_a373490 (ader plog)

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 302 → Squarefree k → Even k →
    ∀ e : ℕ, 1 < e → Odd e → k.Coprime e → k.Coprime (plog k) →
    ader k ≠ e * plog k

def H2 : Prop :=
  ∀ k : ℕ, 302 < k → Squarefree k → Even k →
    ∀ e : ℕ, 1 < e → Odd e → k.Coprime e → k.Coprime (plog k) →
    ader k ≠ e * plog k

theorem main : H1 → H2 → OMA.R_oeis_a373490_R2.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 302
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a373490_R2_H1_R1
