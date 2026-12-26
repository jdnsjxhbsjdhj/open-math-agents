import OMAStatements.S_mo_412142
import Mathlib.Algebra.Field.ULift
import Mathlib.LinearAlgebra.Basis.VectorSpace

open CategoryTheory

namespace OMA.P_mo_412142

universe u

private lemma injective_over_field (K : Type u) [Field K] (E : Type u) [AddCommGroup E] [Module K E] :
    Module.Injective K E := by
  refine ⟨fun {X Y} _ _ _ _ f hf g => ?_⟩
  classical
  let s : Submodule K Y := LinearMap.range f
  obtain ⟨t, ht⟩ := Submodule.exists_isCompl s
  let p : Y →ₗ[K] s := s.projectionOnto t ht
  let e : X ≃ₗ[K] s := LinearEquiv.ofInjective f hf
  refine ⟨g.comp (e.symm.toLinearMap.comp p), ?_⟩
  intro x
  change g (e.symm (p (f x))) = g x
  have hpf : p (f x) = ⟨f x, LinearMap.mem_range_self f x⟩ :=
    Submodule.projectionOnto_apply_left ht ⟨f x, LinearMap.mem_range_self f x⟩
  rw [hpf]
  congr 1
  exact e.symm_apply_apply x

private lemma isResidueFieldHull_field (K : Type u) [Field K] :
    OMA.S_mo_412142.IsResidueFieldHull K (ModuleCat.of K (IsLocalRing.ResidueField K)) := by
  refine ⟨injective_over_field K (IsLocalRing.ResidueField K), LinearMap.id, Function.injective_id, ?_⟩
  intro x hx
  exact ⟨1, by simpa using hx, by simp⟩

end OMA.P_mo_412142

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412142.main) := by
  intro hmain
  have h := hmain (ULift ℚ) (ModuleCat.of (ULift ℚ) (ULift ℚ))
    (ModuleCat.of (ULift ℚ) (IsLocalRing.ResidueField (ULift ℚ)))
    (OMA.P_mo_412142.isResidueFieldHull_field (ULift ℚ))
  rcases h with ⟨S, _, g, hnotflat, _⟩
  exact hnotflat inferInstance
