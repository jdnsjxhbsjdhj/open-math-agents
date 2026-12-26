import OMAReductions.R_mo_282017_R1_H3_R1

/-!
Split H1 at r = 300.
-/

namespace OMA.R_mo_282017_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ r s : ℕ, r ≤ 300 → s < r → 3 < s →
    OMA.S_mo_282017.R r (s - 1) <
      OMA.S_mo_282017.R r s - OMA.S_mo_282017.R (r - 1) (s - 1)

def H2 : Prop :=
  ∀ r s : ℕ, 300 < r → s < r → 3 < s →
    OMA.S_mo_282017.R r (s - 1) <
      OMA.S_mo_282017.R r s - OMA.S_mo_282017.R (r - 1) (s - 1)

theorem main : H1 → H2 → OMA.R_mo_282017_R1_H3_R1.H1 := by
  intro h1 h2 r s
  by_cases hle : r ≤ 300
  · exact h1 r s hle
  · exact h2 r s (by omega)

end OMA.R_mo_282017_R1_H3_R1_H1_R1
