import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H2

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

private lemma odd_sum_is_rep {z u w m : ℤ}
    (h : 2 * m = g z + g (u + 1) + g u + (6 * u + 1) * w * (w + 1)) :
    ∃ z' u' v' : ℤ, 2 * m = g z' + 2 * g u' + 2 * (3 * u' - 1) * v' ^ 2 := by
  apply (rep_iff_same_parity m).mp
  refine ⟨u + 1 + w, u - w, z, ?_⟩
  rw [h]
  unfold g
  ring

end OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1.H2 := by
  open OMA.S_mo_366273 OMA.R_mo_366273_R1_H2_R2
    OMA.P_mo_366273_R1_H2_R2_H3_R1_H3_R1_H4_R1_H2 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z x d m _ h
    exact (rep_iff_same_parity m).mp ⟨x, x + d, z, by linarith⟩
  · intro z u v m _ h
    exact ⟨z, u, v, h⟩
  · intro z u w m _ h
    exact odd_sum_is_rep h
  · intro z u v m _ h
    exact ⟨z, u, v, h⟩
  · intro z u w m _ h
    exact odd_sum_is_rep h
  · intro c x y m _ h
    exact (rep_iff_same_parity m).mp ⟨x, y, c - x - y, h⟩
