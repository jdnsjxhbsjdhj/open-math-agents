import OMAStatements.S_mo_491178
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_491178.main := by
  intro l hl
  have hlp : l.Prime := hl.out
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ _
    let P : Sylow l G := Classical.arbitrary (Sylow l G)
    exact ⟨P.toSubgroup, P.isPGroup', P.not_dvd_index⟩
  · intro K F E _ _ _ _ _ _ _ _ _
    rw [← Module.finrank_mul_finrank K F E, hlp.dvd_mul, not_or]
  · intro s hs h
    obtain ⟨d, hd, hld⟩ := (hlp.prime.dvd_finset_prod_iff _).mp h
    exact hs d hd hld
  · intro d n hd
    exact ((hlp.coprime_iff_not_dvd.mpr hd).symm).pow_right n
