import OMAStatements.S_mo_422886
import Mathlib

open OMA.S_mo_422886 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_422886.main := by
  intro k _ n A σ
  have s c x : semiMap A σ (c • x) = σ c • semiMap A σ x := by
    ext; simp [semiMap, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  have b : (semiMap A σ).Bijective :=
    .comp ⟨mulVec_injective_of_isUnit A.isUnit, mulVec_surjective_iff_isUnit.2 A.isUnit⟩ σ.bijective.comp_left
  refine ⟨fun x y => ?_, s, fun x => ?_, b, fun B τ x => ?_, ?_⟩
  · simp [semiMap, ← mulVec_add]
  · simpa [by simpa using s 0 0] using b.1.eq_iff (b := 0)
  · simp [semiMap, ← mulVec_mulVec]; congr 1; ext; simp [mulVec, dotProduct]
  · rintro x y ⟨c, h, rfl⟩
    exact ⟨σ c, by simpa, s c y⟩
