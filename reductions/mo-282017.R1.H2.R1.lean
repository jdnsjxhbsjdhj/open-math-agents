import OMAReductions.R_mo_282017_R1

/-!
Split H2 at r = 300.
-/

namespace OMA.R_mo_282017_R1_H2_R1

open OMA.S_mo_282017

def H1 : Prop :=
  ∀ r s : ℕ, r ≤ 300 → 2 ≤ r → 2 ≤ s →
    R (r - 1) s + R r (s - 1) ≤ 2 * (R r s - R (r - 1) (s - 1))

def H2 : Prop :=
  ∀ r s : ℕ, 300 < r → 2 ≤ r → 2 ≤ s →
    R (r - 1) s + R r (s - 1) ≤ 2 * (R r s - R (r - 1) (s - 1))

theorem main : H1 → H2 → OMA.R_mo_282017_R1.H2 := by
  intro h1 h2 r s
  by_cases hle : r ≤ 300
  · exact h1 r s hle
  · exact h2 r s (by omega)

end OMA.R_mo_282017_R1_H2_R1
