import OMAStatements.S_mo_270815

-- Credit: @pankajarm

open OMA.S_mo_270815
open Metric Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_270815.main := by
  refine ⟨⟨inferInstance, inferInstance⟩, isOpen_compl_singleton,
    dense_compl_singleton 0, by simp [TopLayer],
    isCompact_sphere 0 1, closedBall_mem_nhds 0 one_pos,
    ⟨homeomorphUnitSphereProd ℂ⟩, ?_⟩
  have hnorm (a : Cylinder) : ‖a.2.val • a.1.val‖ = a.2.val := by
    rw [norm_smul, Real.norm_of_nonneg a.2.property.1,
      mem_sphere_zero_iff_norm.mp a.1.property, mul_one]
  let p : Cylinder → ↥Disk := fun a =>
    ⟨a.2.val • a.1.val, mem_closedBall_zero_iff.mpr ((hnorm a).trans_le a.2.property.2)⟩
  have hzero (a : Cylinder) : (p a).val = 0 ↔ a.2.val = 0 := by
    change a.2.val • a.1.val = 0 ↔ a.2.val = 0
    rw [← norm_eq_zero, hnorm]
  have hcont : Continuous p := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)
  have hsurj : Function.Surjective p := by
    intro z
    by_cases hz : z.val = 0
    · let a : Cylinder := (⟨1, by simp [Link]⟩, ⟨0, le_rfl, zero_le_one⟩)
      exact ⟨a, Subtype.ext ((hzero a).2 rfl |>.trans hz.symm)⟩
    · have hn : 0 < ‖z.val‖ := norm_pos_iff.mpr hz
      let a : Cylinder :=
        (⟨‖z.val‖⁻¹ • z.val, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
            inv_mul_cancel₀ hn.ne'])⟩,
          ⟨‖z.val‖, hn.le, mem_closedBall_zero_iff.mp z.property⟩)
      refine ⟨a, Subtype.ext ?_⟩
      change ‖z.val‖ • (‖z.val‖⁻¹ • z.val) = z.val
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  letI : CompactSpace ↥Link := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)
  letI : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine ⟨p, hcont.isClosedMap.isQuotientMap hcont hsurj, fun _ => rfl, hzero, ?_⟩
  intro a b
  constructor
  · intro h
    have hv : a.2.val • a.1.val = b.2.val • b.1.val := congrArg Subtype.val h
    have ht : a.2.val = b.2.val := (hnorm a).symm.trans ((congrArg norm hv).trans (hnorm b))
    by_cases ha : a.2.val = 0
    · exact Or.inr ⟨ha, ht.symm.trans ha⟩
    · left
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ht)
      rw [← ht] at hv
      exact smul_right_injective ℂ ha hv
  · rintro (rfl | ⟨ha, hb⟩)
    · rfl
    · exact Subtype.ext (((hzero a).2 ha).trans ((hzero b).2 hb).symm)
