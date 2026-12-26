import OMAStatements.S_mo_404885
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404885.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K V _ _ _ F c hc v
    constructor
    · simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, sub_eq_zero]
      constructor
      · intro h
        have := congrArg (c • ·) h
        simpa [smul_smul, mul_inv_cancel₀ hc] using this
      · intro h
        rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]
    · intro hv r
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, sub_eq_zero] at hv
      induction r with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, pow_succ]
  · intro K Z V _ _ _ _ _ F c R cl hR hmem
    let cl' : Z →ₗ[K] LinearMap.ker (F - c • LinearMap.id) := cl.codRestrict _ hmem
    have hR' : R ≤ LinearMap.ker cl' := fun z hz ↦ by
      change cl' z = 0
      apply Subtype.ext
      exact hR hz
    refine ⟨R.liftQ cl' hR', fun z ↦ rfl, fun g hg ↦ ?_⟩
    ext z
    exact congrArg (fun x ↦ x) (hg z)
  · intro K V₁ V₂ V₃ _ _ _ _ _ _ _ F₁ F₂ F₃ B c₁ c₂ v₁ v₂ hB h₁ h₂
    rw [hB, h₁, h₂, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
