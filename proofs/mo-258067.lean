import OMAStatements.S_mo_258067

open OMA.S_mo_258067

theorem OMA.solution : type_of% @OMA.S_mo_258067.main := by
  intro E _ _ v hv
  let e : {x : Metric.sphere (0 : E) 1 // x.1 ≠ v} ≃ₜ (Submodule.span ℝ {v})ᗮ :=
    { toFun := fun x => stereographic hv x.1
      invFun := fun w => ⟨stereoInvFun hv w, fun h =>
        stereoInvFun_ne_north_pole hv w (Subtype.ext h)⟩
      left_inv := fun x => Subtype.ext (stereo_left_inv hv x.2)
      right_inv := fun w => stereo_right_inv hv w
      continuous_toFun := by
        refine (stereographic hv).continuousOn_toFun.comp_continuous continuous_subtype_val ?_
        intro x
        simpa [stereographic_source, Subtype.ext_iff] using x.2
      continuous_invFun := (continuous_stereoInvFun hv).subtype_mk _ }
  refine ⟨e, fun _ => rfl, fun x hx => ?_⟩
  have hmem : v ∈ Metric.sphere (0 : E) 1 := by simp [hv]
  have hxeq : x.1 = -⟨v, hmem⟩ := Subtype.ext hx
  change stereographic hv x.1 = 0
  rw [hxeq]
  exact stereographic_apply_neg ⟨v, hmem⟩
