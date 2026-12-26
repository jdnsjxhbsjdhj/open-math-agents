import OMAStatements.S_mo_9518
import Mathlib

namespace OMA_Helpers

lemma det_nonneg {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (J A : E →ₗ[ℝ] E) (hJ : J * J = -1) (h : A * J = J * A) : 0 ≤ LinearMap.det A := by
  let φ : ℂ →ₐ[ℝ] Module.End ℝ E := Complex.lift ⟨J, hJ⟩
  letI : Module ℂ E := Module.compHom E φ.toRingHom
  have hs : ∀ (z : ℂ) (x : E), z • x = z.re • x + z.im • J x := by
    intro z x
    change (φ z) x = _
    simp [φ, Complex.liftAux_apply]
  haveI : IsScalarTower ℝ ℂ E := ⟨fun r z x => by
    simp [hs, smul_add, mul_smul]⟩
  haveI : FiniteDimensional ℂ E := FiniteDimensional.right ℝ ℂ E
  let B : E →ₗ[ℂ] E :=
    { toFun := A
      map_add' := A.map_add
      map_smul' := fun z x => by
        have := LinearMap.congr_fun h x
        simp only [Module.End.mul_apply] at this
        simp [hs, this] }
  have hB : B.restrictScalars ℝ = A := rfl
  rw [← hB, LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  exact Complex.normSq_nonneg _

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_9518.main := by
  intro E _ _ _ J v p hJ hJd hv
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    have h1 : fderiv ℝ (fun x => J x (w x)) p = _ := (hJd.hasFDerivAt.clm_apply hw.hasFDerivAt).fderiv
    simp only [OMA.S_mo_9518.bracket, OMA.S_mo_9518.lieJ, h1]
    simp
    abel
  · intro h0 hL
    have hc : (fderiv ℝ v p).comp (J p) = (J p).comp (fderiv ℝ v p) := by
      simp only [OMA.S_mo_9518.lieJ, h0, map_zero, zero_sub] at hL
      exact (neg_add_eq_zero.mp hL)
    have hd : 0 ≤ LinearMap.det (fderiv ℝ v p : E →ₗ[ℝ] E) := by
      refine OMA_Helpers.det_nonneg (J p : E →ₗ[ℝ] E) _ ?_ ?_
      · ext x
        exact DFunLike.congr_fun (hJ p) x
      · ext x
        exact DFunLike.congr_fun hc x
    refine ⟨hc, hd, fun hi => lt_of_le_of_ne hd fun h => ?_⟩
    have hk := LinearMap.bot_lt_ker_of_det_eq_zero h.symm
    refine hk.ne' (LinearMap.ker_eq_bot'.mpr hi)
  · intro J0 u hu h x
    have h2 := h x
    have h1 : fderiv ℝ (fun y => J0 (u y)) x = J0.comp (fderiv ℝ u x) :=
      (J0.hasFDerivAt.comp x (hu x).hasFDerivAt).fderiv
    simp only [OMA.S_mo_9518.lieJ, h1, fderiv_fun_const, Pi.zero_apply,
      ContinuousLinearMap.zero_apply, zero_sub] at h2 ⊢
    have h3 := neg_add_eq_zero.mp h2
    rw [ContinuousLinearMap.comp_assoc, h3, neg_add_cancel]
