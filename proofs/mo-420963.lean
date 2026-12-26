import OMAStatements.S_mo_420963

open OMA.S_mo_420963

theorem OMA.solution : type_of% @OMA.S_mo_420963.main := by
  intro V _ _ _ R k W c hW hdim hc hR μ hμ
  let φ := DirectSum.lmap (R := ℝ) (M := fun i => W i) (N := fun i => W i)
    fun i => c i • LinearMap.id
  have hcomp : R.comp (DirectSum.coeLinearMap W) = (DirectSum.coeLinearMap W).comp φ := by
    apply DirectSum.linearMap_ext
    intro i
    ext w
    simp [φ, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of, hR i w.1 w.2]
  have hbij : Function.Bijective (DirectSum.coeLinearMap W) := hW
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hbij
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  have hv_eq : R v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
  let x := e.symm v
  have hx_eq : DirectSum.coeLinearMap W x = v := e.apply_symm_apply v
  have hx_ne : x ≠ 0 := by
    intro h
    apply hv_ne
    rw [← hx_eq, h, map_zero]
  have hφx : φ x = μ • x := by
    apply hbij.1
    have h1 := LinearMap.congr_fun hcomp x
    simp only [LinearMap.comp_apply, hx_eq, hv_eq] at h1
    rw [← h1, map_smul, hx_eq]
  have hex : ∃ i, x i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx_ne (DFinsupp.ext h)
  obtain ⟨i, hxi⟩ := hex
  have hci_smul : c i • x i = μ • x i := by
    have h := congr_arg (fun z => z i) hφx
    change (φ x) i = (μ • x) i at h
    simpa [φ, DirectSum.smul_apply] using h
  have hμ_eq : μ = c i := by
    have hsub : (c i - μ) • x i = 0 := by
      rw [sub_smul, hci_smul, sub_self]
    have hsub0 : c i - μ = 0 := (smul_eq_zero.mp hsub).resolve_right hxi
    linarith
  subst hμ_eq
  refine ⟨hc i, (hdim i).trans (Submodule.finrank_mono ?_)⟩
  intro w hw
  exact Module.End.mem_eigenspace_iff.mpr (hR i w hw)
