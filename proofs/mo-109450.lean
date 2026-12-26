import OMAStatements.S_mo_109450

open OMA.S_mo_109450

theorem OMA.solution : type_of% @OMA.S_mo_109450.main := by
  intro r s d e k l hr hs hd hk
  have hp := sub_pos.mpr hk
  let w := (d*s-e*r)/(l*r-k*s)
  have he : w * (l*r-k*s) = d*s-e*r := div_mul_cancel₀ _ hp.ne'
  refine ⟨w, ⟨div_pos (sub_pos.mpr hd) hp, ?_, ?_⟩, ?_⟩
  · intro a
    have hw : a < w ↔ a * (l*r-k*s) < w * (l*r-k*s) := (mul_lt_mul_iff_left₀ hp).symm
    rw [div_lt_div_iff₀ hs hr, hw, he]
    constructor <;> intro h <;> linarith
  · rw [div_eq_div_iff hs.ne' hr.ne']
    linarith
  · rintro a ⟨_, _, ha⟩
    rw [div_eq_div_iff hs.ne' hr.ne'] at ha
    apply mul_right_cancel₀ hp.ne'
    linarith
