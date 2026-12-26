import OMAReductions.R_mo_320069_R1
import Mathlib

-- Credit: @GusEllerm

open OMA.S_mo_320069 RealInnerProductSpace

theorem OMA.solution : OMA.R_mo_320069_R1.H1 := by
  intro d V hvtrans v hv
  refine ⟨v, fun w hw hwv => ?_⟩
  obtain ⟨g, _, hgv⟩ := hvtrans v hv w hw
  have hnorm : ‖w‖ = ‖v‖ := by
    rw [← hgv, g.norm_map]
  have hpos : 0 < ‖v - w‖ ^ 2 := by
    have hne : v - w ≠ 0 := sub_ne_zero.mpr hwv.symm
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hexp : ‖v - w‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, w⟫ + ‖w‖ ^ 2 :=
    norm_sub_sq_real v w
  have hvv : ⟪v, v⟫ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  rw [hnorm] at hexp
  linarith
