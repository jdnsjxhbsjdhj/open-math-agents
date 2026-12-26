import OMAStatements.S_mo_185817
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_185817 unitInterval

theorem part1 : ContinuousMap.Homotopic swapC (ContinuousMap.id Conf2) := by
  refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun x => ⟨
    ((x.2.1.1 + x.2.1.2) / 2 + Complex.exp (Real.pi * Complex.I * ((x.1 : ℝ) : ℂ)) *
        ((x.2.1.1 - x.2.1.2) / 2),
     (x.2.1.1 + x.2.1.2) / 2 - Complex.exp (Real.pi * Complex.I * ((x.1 : ℝ) : ℂ)) *
        ((x.2.1.1 - x.2.1.2) / 2)), ?_⟩, ?_⟩, ?_, ?_⟩⟩
  · intro h
    have h2 : Complex.exp (Real.pi * Complex.I * ((x.1 : ℝ) : ℂ)) * (x.2.1.1 - x.2.1.2) = 0 := by
      dsimp only at h
      linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Complex.exp_ne_zero _ h3
    · exact x.2.2 (sub_eq_zero.mp h3)
  · refine Continuous.subtype_mk ?_ _
    fun_prop
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · simp; ring
    · simp; ring
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · simp [swapC]; ring
    · simp [swapC]; ring

theorem part2 (s : ℝ) : rot (s + 1 / 2) = ((rot s).2, (rot s).1) := by
  have h : Complex.exp (2 * Real.pi * Complex.I * ((s + 1 / 2 : ℝ) : ℂ))
      = - Complex.exp (2 * Real.pi * Complex.I * (s : ℂ)) := by
    rw [show (2 * Real.pi * Complex.I * ((s + 1 / 2 : ℝ) : ℂ))
      = 2 * Real.pi * Complex.I * (s : ℂ) + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  unfold rot
  rw [h]
  apply Prod.ext
  · dsimp only; ring
  · dsimp only; ring

def diff : C(Conf2, {z : ℂ // z ≠ 0}) :=
  ⟨fun p => ⟨p.1.2 - p.1.1, sub_ne_zero.mpr p.2.symm⟩, by
    refine Continuous.subtype_mk ?_ _
    fun_prop⟩

theorem part3 : ¬ fullTwist.Homotopic (Path.refl base) := by
  rintro ⟨F⟩
  have cov := Complex.isCoveringMap_exp
  have H : (diff.comp fullTwist.toContinuousMap).HomotopicRel
      (diff.comp (Path.refl base).toContinuousMap) {0, 1} := ⟨F.compContinuousMap diff⟩
  let G : C(I, ℂ) := ⟨fun t => 2 * Real.pi * Complex.I * ((t : ℝ) : ℂ), by fun_prop⟩
  have hG : (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ∘ G
      = diff.comp fullTwist.toContinuousMap := by
    funext t
    apply Subtype.ext
    simp only [G, diff, fullTwist, rot, Function.comp, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk]
    ring
  have hC : (fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ∘ (ContinuousMap.const I (0 : ℂ))
      = diff.comp (Path.refl base).toContinuousMap := by
    funext t
    apply Subtype.ext
    simp [diff, base]
  have h0 : G 0 = 0 := by simp [G]
  have e0 := (congrFun hG 0).symm
  rw [Function.comp_apply, h0] at e0
  have e1 := (congrFun hC 0).symm
  rw [Function.comp_apply, ContinuousMap.const_apply] at e1
  have key := cov.liftPath_apply_one_eq_of_homotopicRel H 0 e0 e1
  have k0 := (cov.eq_liftPath_iff' e0).mpr ⟨hG, h0⟩
  have k1 := (cov.eq_liftPath_iff' e1).mpr ⟨hC, rfl⟩
  have key2 : G 1 = ContinuousMap.const I (0 : ℂ) 1 :=
    (DFunLike.congr_fun k0 1).trans (key.trans (DFunLike.congr_fun k1 1).symm)
  simp [G, Real.pi_ne_zero] at key2

theorem part4 : ¬ ContinuousMap.Homotopic swapR (ContinuousMap.id ConfR) := by
  rintro ⟨F⟩
  let p : ConfR := ⟨(0, 1), by norm_num⟩
  let f : I → ℝ := fun t => (F (t, p)).1.2 - (F (t, p)).1.1
  have hf : Continuous f := by
    have : Continuous fun t : I => F (t, p) := by fun_prop
    exact (continuous_subtype_val.comp this).snd.sub (continuous_subtype_val.comp this).fst
  have h0 : f 0 = -1 := by
    change (F (0, p)).1.2 - (F (0, p)).1.1 = -1
    rw [F.apply_zero p]
    change (0 : ℝ) - 1 = -1
    norm_num
  have h1 : f 1 = 1 := by
    change (F (1, p)).1.2 - (F (1, p)).1.1 = 1
    rw [F.apply_one p]
    change (1 : ℝ) - 0 = 1
    norm_num
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hf (c := 0)
    ⟨0, by rw [h0]; norm_num⟩ ⟨1, by rw [h1]; norm_num⟩
  exact (F (t, p)).2 (sub_eq_zero.mp ht).symm

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_185817.main := by
  exact ⟨OMA_Helpers.part1, OMA_Helpers.part2, OMA_Helpers.part3, OMA_Helpers.part4⟩
