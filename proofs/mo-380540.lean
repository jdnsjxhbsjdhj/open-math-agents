import OMAStatements.S_mo_380540
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380540.main := by
  intro C _ M N P F _ _ _ _ _ _ _ _ _ f g hgf
  simp only [← LinearMap.exact_iff]
  refine ⟨by simp [← LinearMap.rTensor_comp, hgf], (Module.Flat.rTensor_exact F ·), ?_⟩
  let f' := f.codRestrict _ (LinearMap.range_le_ker_iff.2 hgf ⟨·, rfl⟩)
  let ι := g.ker.subtype.rTensor F
  have hι : Function.Injective ι := Module.Flat.iff_rTensor_injectiveₛ.1 ‹_› _
  rw [(Module.Flat.rTensor_exact F g.exact_subtype_ker_map).linearMap_ker_eq]
  let L := (f.rTensor F).range.comap ι.range.subtype
  have hq : Function.Exact (f'.rTensor F) (L.mkQ ∘ₗ ι.rangeRestrict) := fun y => by
    simp [L, show f.rTensor F = ι ∘ₗ f'.rTensor F by rw [← LinearMap.rTensor_comp]; rfl, hι.eq_iff]
  exact ⟨(hq.linearEquivOfSurjective (L.mkQ_surjective.comp ι.surjective_rangeRestrict)).symm ≪≫ₗ
    rTensor.equiv F (fun y => by simp [f', Subtype.ext_iff]) (Submodule.mkQ_surjective _)⟩
