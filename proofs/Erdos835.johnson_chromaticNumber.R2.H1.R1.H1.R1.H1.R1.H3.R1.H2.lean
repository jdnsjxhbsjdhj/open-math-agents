import OMAReductions.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @mjkang-estrella

/-! Two finsets of equal size are related by a permutation
(`Equiv.Perm.exists_map_finset_eq`); here both have five elements. -/

theorem OMA.solution :
    OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro B hB
  exact Equiv.Perm.exists_map_finset_eq B _ (by rw [hB]; decide)
