import OMAStatements.S_mo_472495

open MulAction Topology

theorem OMA.solution : type_of% @OMA.S_mo_472495.main := by
  intro G V _ _ _ _ _ _ _ _ _ _ x _
  let y : orbit G x := ⟨x, mem_orbit_self x⟩
  let : ContinuousSMul G (orbit G x) :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk
      (fun p => (p.1 • p.2 : orbit G x).property)⟩
  have hq := QuotientGroup.isQuotientMap_mk (stabilizer G x)
  refine ⟨hq.continuous_iff.mpr ?_, ?_, (orbitEquivQuotientStabilizer G x).symm.bijective⟩
  · exact continuous_id.smul (continuous_const (y := y))
  · intro s hs
    have h := isOpenMap_smul_of_sigmaCompact (G := G) y _ (hs.preimage hq.continuous)
    change IsOpen (((orbitEquivQuotientStabilizer G x).symm ∘ QuotientGroup.mk) ''
      (QuotientGroup.mk ⁻¹' s)) at h
    rwa [Set.image_comp, Set.image_preimage_eq _ hq.surjective] at h
