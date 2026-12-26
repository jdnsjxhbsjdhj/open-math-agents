import OMAReductions.R_Erdos979_erdos_979_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos979_erdos_979_R2.H1 := by
  unfold OMA.R_Erdos979_erdos_979_R2.H1
  intro h k hk
  rw [ENat.eq_top_iff_forall_ge]
  intro M
  refine Filter.le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun N => ?_)
  obtain ⟨n, hn, S, hS, hmem⟩ := h k hk M N
  exact ⟨n, hn, by
    simpa [Set.encard_coe_eq_coe_finsetCard, hS] using
      (Set.encard_mono fun P hP => hmem P hP)⟩
