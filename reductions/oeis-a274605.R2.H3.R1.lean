import OMAReductions.R_oeis_a274605_R2

/-!
Split H3 interval 23268 < k at k = 24268.
-/

namespace OMA.R_oeis_a274605_R2_H3_R1

open OMA.S_oeis_a274605

def H1 : Prop :=
  ∀ k : ℕ, 23268 < k → k ≤ 24268 → Odd k → ¬ IsTerm k

def H2 : Prop :=
  ∀ k : ℕ, 24268 < k → Odd k → ¬ IsTerm k

theorem main : H1 → H2 → OMA.R_oeis_a274605_R2.H3 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 24268
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a274605_R2_H3_R1
