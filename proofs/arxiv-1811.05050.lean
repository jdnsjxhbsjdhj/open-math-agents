import OMAStatements.S_arxiv_1811_05050
import Mathlib

open OMA.S_arxiv_1811_05050

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_05050.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Purity of weight 0 for Ad
    intro n lam r hr hlam i j
    rw [norm_div, hlam i, hlam j, div_self hr.ne']
  · -- (2) Identity matrix is a nonzero fixed vector of conjugation when n >= 1
    intro n A hn
    refine ⟨?_, ?_⟩
    · intro h0
      have h := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩
      simp at h
    · rw [mul_one]
      exact A.mul_inv
  · -- (3) Nonvanishing of inverse Euler factor ∏ (1 - q⁻¹ μ_i) for q > 1, ‖μ_i‖ = 1
    intro d q μ hq hμ
    refine Finset.prod_ne_zero_iff.mpr fun i _ h0 => ?_
    have heq : (q : ℂ)⁻¹ * μ i = 1 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg (fun z : ℂ => ‖z‖) heq
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ q),
        hμ i, mul_one, norm_one] at hnorm
    have hq_eq : q = 1 := inv_eq_one.mp hnorm
    linarith
  · -- (4) Unitary model: det(1 - q⁻¹ T) ≠ 0 for q > 1
    intro d q T hq hisom
    refine isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (1 - (q : ℂ)⁻¹ • T)).mp ?_)
    have hinj : Function.Injective (1 - (q : ℂ)⁻¹ • T).mulVecLin := by
      rw [← LinearMap.ker_eq_bot]
      ext v
      simp only [LinearMap.mem_ker, Submodule.mem_bot]
      refine ⟨fun hv => ?_, fun hv => by rw [hv, map_zero]⟩
      change (1 - (q : ℂ)⁻¹ • T).mulVec v = 0 at hv
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hv
      have hTv : (q : ℂ)⁻¹ • T.mulVec v = v := (sub_eq_zero.mp hv).symm
      have hnorm := congrArg (fun w : Fin d → ℂ => ‖w‖) hTv
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ q),
          hisom v] at hnorm
      have hv0 : ‖v‖ = 0 := by
        have hinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
        nlinarith [norm_nonneg v]
      exact norm_eq_zero.mp hv0
    have hsurj : Function.Surjective (1 - (q : ℂ)⁻¹ • T).mulVecLin :=
      LinearMap.injective_iff_surjective.mp hinj
    let e := LinearEquiv.ofBijective (1 - (q : ℂ)⁻¹ • T).mulVecLin ⟨hinj, hsurj⟩
    refine ⟨⟨1 - (q : ℂ)⁻¹ • T, LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
    · apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply,
          Matrix.toLin'_toMatrix', LinearMap.id_apply]
      exact e.apply_symm_apply v
    · apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply,
          Matrix.toLin'_toMatrix', LinearMap.id_apply]
      exact e.symm_apply_apply v
  · -- (5) Fixed vector v ≠ 0 implies det(1 - T) = 0
    intro d T v hv hTv
    have h0 : (1 - T).mulVec v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hTv, sub_self]
    by_contra hdet
    have hunit : IsUnit (1 - T).det := isUnit_iff_ne_zero.mpr hdet
    exact hv (Matrix.eq_zero_of_mulVec_eq_zero hdet h0)
  · -- (6) Zero gamma factor cannot equal positive formal degree
    intro ε L1 c d hd
    simp [hd.ne']
