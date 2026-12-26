import OMAStatements.S_mo_118437
import Mathlib

open scoped TensorProduct

namespace OMA_Helpers

noncomputable def f : (ℂ ⊗[ℝ] ℂ) →ₐ[ℂ] (ℂ × ℂ) :=
  AlgHom.prod
    (Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (AlgHom.id ℝ ℂ) (fun _ _ => Commute.all _ _))
    (Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (Complex.conjAe : ℂ →ₐ[ℝ] ℂ)
      (fun _ _ => Commute.all _ _))

lemma f_tmul (z w : ℂ) : f (z ⊗ₜ[ℝ] w) = (z * w, z * (starRingEnd ℂ) w) := by
  simp [f]

lemma f_surj : Function.Surjective f := by
  rintro ⟨a, b⟩
  refine ⟨((a + b) / 2) ⊗ₜ[ℝ] 1 + (-(a - b) / 2 * Complex.I) ⊗ₜ[ℝ] Complex.I, ?_⟩
  rw [map_add, f_tmul, f_tmul]
  have h := Complex.I_mul_I
  ext1
  · simp only [Prod.mk_add_mk]
    linear_combination (-(a - b) / 2) * h
  · simp only [Prod.mk_add_mk, map_one, Complex.conj_I]
    linear_combination ((a - b) / 2) * h

lemma f_bij : Function.Bijective f := by
  have hd : Module.finrank ℂ (ℂ ⊗[ℝ] ℂ) = Module.finrank ℂ (ℂ × ℂ) := by
    rw [Module.finrank_baseChange, Complex.finrank_real_complex, Module.finrank_prod,
      Module.finrank_self]
  have hs : Function.Surjective f.toLinearMap := f_surj
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2 hs, f_surj⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_118437.main := by
  have e : (ℂ ⊗[ℝ] ℂ) ≃ₐ[ℂ] (ℂ × ℂ) := AlgEquiv.ofBijective OMA_Helpers.f OMA_Helpers.f_bij
  refine ⟨⟨e⟩, ⟨e.symm (1, 0), e.symm (0, 1), ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · simp
  · rw [← map_mul]; simp
  · rw [← map_mul]; simp
  · rw [← map_mul]; simp
  · rw [← map_add, ← map_one e.symm]; simp
  · intro A _
    have hs : ¬ Function.Surjective (OMA.S_mo_118437.diagMap A) := by
      intro h
      obtain ⟨x, y, hxy⟩ := exists_pair_ne A
      obtain ⟨a, ha⟩ := h (x, y)
      have h1 : a = x := congrArg Prod.fst ha
      have h2 : a = y := congrArg Prod.snd ha
      exact hxy (h1.symm.trans h2)
    exact ⟨fun a b h => congrArg Prod.fst h, hs, fun h => hs h.2⟩
