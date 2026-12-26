import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro d _ hd χ hχ s hs
  have hne : χ ≠ 1 := by
    intro heq
    have hc : χ.conductor = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp heq
    have hp : χ.conductor = d := hχ
    omega
  exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hne) hs
