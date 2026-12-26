import OMAStatements.S_mo_477683
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_477683

theorem exJ {k n : ℕ} (h : k < n) : Nonempty (J k n) := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let c := EuclideanSpace.basisFun (Fin n) ℝ
  let L := b.toBasis.constr ℝ (fun i => c (Fin.castLE h.le i))
  have hL : Orthonormal ℝ (L ∘ b.toBasis) := by
    have : L ∘ b.toBasis = c ∘ Fin.castLE h.le := by
      funext i
      simp only [L, Function.comp_apply, Module.Basis.constr_basis]
    rw [this]
    exact c.orthonormal.comp _ (Fin.castLE_injective h.le)
  have hb : Orthonormal ℝ b.toBasis := by simpa using b.orthonormal
  let I := L.isometryOfOrthonormal hb hL
  exact ⟨⟨I.toContinuousLinearMap, fun x => I.norm_map x⟩⟩

theorem exw {k n : ℕ} (h : k < n) (f : J k n) :
    ∃ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 ∧ ∀ x, inner ℝ (f.1 x) w = 0 := by
  let R := LinearMap.range f.1.toLinearMap
  have hR : Rᗮ ≠ ⊥ := by
    intro hb
    rw [Submodule.orthogonal_eq_bot_iff] at hb
    have h1 := LinearMap.finrank_range_le f.1.toLinearMap
    change Module.finrank ℝ R ≤ _ at h1
    rw [hb] at h1
    simp at h1
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR
  refine ⟨(‖v‖⁻¹ : ℝ) • v, ?_, fun x => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
  · have h2 : inner ℝ (f.1 x) v = 0 := (Submodule.mem_orthogonal R v).1 hv _ ⟨x, rfl⟩
    rw [inner_smul_right, h2, mul_zero]

theorem inner_J {k n : ℕ} (f : J k n) (x y) : inner ℝ (f.1 x) (f.1 y) = inner ℝ x y := by
  let I : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := ⟨f.1.toLinearMap, f.2⟩
  exact I.inner_map_map x y

/-- rotate -/
noncomputable def rot {k n : ℕ} (f : J k n) (e : EuclideanSpace ℝ (Fin k)) (he : ‖e‖ = 1)
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1) (hf : ∀ x, inner ℝ (f.1 x) w = 0) (t : ℝ) :
    J k n :=
  ⟨f.1 + (innerSL ℝ e).smulRight ((Real.cos t - 1) • f.1 e + Real.sin t • w), fun x => by
    have hs := Real.sin_sq_add_cos_sq t
    have h1 : ‖(Real.cos t - 1) • f.1 e + Real.sin t • w‖ ^ 2 = 2 - 2 * Real.cos t := by
      rw [@norm_add_sq_real, inner_smul_left, inner_smul_right, hf, norm_smul, norm_smul, f.2,
        he, hw, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
      simp only [mul_zero]
      nlinarith
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply]
    rw [@norm_add_sq_real, f.2, norm_smul, mul_pow, h1, Real.norm_eq_abs, sq_abs,
      inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, hf, inner_J,
      real_inner_comm e x]
    ring⟩

theorem rot_cont {k n : ℕ} (f : J k n) (e) (he : ‖e‖ = 1)
    (w) (hw : ‖w‖ = 1) (hf : ∀ x, inner ℝ (f.1 x) w = 0) : Continuous (rot f e he w hw hf) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_const.add ?_
  have : Continuous fun v => ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin k))
    (EuclideanSpace ℝ (Fin n)) (innerSL ℝ e) v := ContinuousLinearMap.continuous _
  exact this.comp (by fun_prop)

theorem det_ne {k : ℕ} (h : J k k) : h.1.det ≠ 0 := by
  intro h0
  have := LinearMap.bot_lt_ker_of_det_eq_zero h0
  have h2 : LinearMap.ker h.1.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have := h.2 x
    rw [← norm_eq_zero, ← this]
    simpa using hx
  exact this.ne' h2

/-- identity -/
def idJ (k : ℕ) : J k k := ⟨ContinuousLinearMap.id ℝ _, fun _ => rfl⟩

/-- reflection -/
noncomputable def reflJ {k : ℕ} (e : EuclideanSpace ℝ (Fin k)) : J k k :=
  ⟨((ℝ ∙ e)ᗮ.reflection).toContinuousLinearEquiv.toContinuousLinearMap,
    fun x => ((ℝ ∙ e)ᗮ.reflection).norm_map x⟩

end OMA_Helpers

open OMA.S_mo_477683 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_477683.main := by
  intro k n hk hkn
  let e : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0, hk⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  clear_value e
  refine ⟨?_, fun f => ?_⟩
  · obtain ⟨f⟩ := exJ hkn
    obtain ⟨w, hw, hf⟩ := exw hkn f
    have hu : Uncountable (Set.Icc (0:ℝ) Real.pi) := by
      rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_Icc_real Real.pi_pos]
      exact Cardinal.aleph0_lt_continuum
    refine Function.Injective.uncountable (f := fun t : Set.Icc (0:ℝ) Real.pi =>
      rot f e he w hw hf t) ?_
    intro s t hst
    have h1 := congrArg (fun A : J k n => inner ℝ (f.1 e) (A.1 e)) hst
    simp only [rot, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_add_right, inner_smul_right, hf,
      real_inner_self_eq_norm_sq, f.2, he] at h1
    exact Subtype.ext (Real.injOn_cos s.2 t.2 (by linarith))
  · obtain ⟨w, hw, hf⟩ := exw hkn f
    have hc := rot_cont f e he w hw hf
    refine ⟨⟨(idJ k, ContinuousMap.const _ f), rfl, rfl⟩,
      ⟨(reflJ e, ⟨fun t => rot f e he w hw hf (Real.pi * (1 - (t:ℝ))),
        hc.comp (by fun_prop)⟩), ?_, ?_⟩, ?_⟩
    · apply Subtype.ext
      ext1 x
      simp [rot, comp, reflJ, Submodule.reflection_orthogonal_apply,
        Submodule.reflection_singleton_apply, he]
      module
    · apply Subtype.ext
      ext1 x
      simp [rot]
    · rintro ⟨γ⟩
      have hd : Continuous fun t => (γ t).1.1.1.det :=
        ContinuousLinearMap.continuous_det.comp (by fun_prop)
      have h0 : (γ 0).1.1.1.det = 1 := by
        rw [γ.source]
        exact LinearMap.det_id
      have h1 : (γ 1).1.1.1.det = -1 := by
        rw [γ.target]
        have h2 := Submodule.det_reflection (ℝ ∙ e)ᗮ
        have he0 : e ≠ 0 := by
          intro h
          simp [h] at he
        rw [Submodule.orthogonal_orthogonal, finrank_span_singleton he0, pow_one] at h2
        exact h2
      obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hd
        ⟨1, by rw [h1]; norm_num⟩ ⟨0, by rw [h0]; norm_num⟩ (c := (0:ℝ))
      exact det_ne _ ht
