-- Credit: @bigdegenenergy
import OMAReductions.R_mo_486532_R1_H3_R1

-- Credit: @longvvy
open OMA.S_mo_486532

theorem OMA.solution : OMA.R_mo_486532_R1_H3_R1.H2 := by
  intro n K c hc hhit A hA
  have hsub : {x | K.gauge x < 1} ⊆ interior K.points := by
    apply interior_maximal _ (isOpen_lt K.continuous continuous_const)
    intro x hx
    change K.gauge x < 1 at hx
    change K.gauge x ≤ 1
    exact hx.le
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hc).2 hA) ?_
  unfold criticalDeterminant
  apply le_sInf
  rintro _ ⟨B, hB, rfl⟩
  apply ENNReal.ofReal_le_ofReal
  apply le_of_not_gt
  intro hlt
  obtain ⟨z, hz, hinside⟩ := hhit B hB.1 hlt
  exact hB.2 z hz (hsub hinside)
