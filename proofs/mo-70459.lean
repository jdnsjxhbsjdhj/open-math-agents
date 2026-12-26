import OMAStatements.S_mo_70459
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_70459.main := by
  intro K L _ _ _ _ α hgen
  dsimp only
  have hint : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hmon : (minpoly K α).Monic := minpoly.monic hint
  have hirr : Irreducible (minpoly K α) := minpoly.irreducible hint
  have haev : Polynomial.aeval α (minpoly K α) = 0 := minpoly.aeval K α
  have hdeg : (minpoly K α).natDegree = Module.finrank K L := by
    have h1 := IntermediateField.adjoin.finrank hint
    have h2 : IntermediateField.adjoin K ({α} : Set L) = ⊤ := by
      apply top_unique
      intro x _
      have hx : x ∈ Algebra.adjoin K ({α} : Set L) := by rw [hgen]; trivial
      have hsub : Algebra.adjoin K ({α} : Set L) ≤
          (IntermediateField.adjoin K ({α} : Set L)).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        exact Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin K {α} rfl)
      exact hsub hx
    rw [h2] at h1
    exact h1.symm.trans (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv.finrank_eq
  refine ⟨hmon, hirr, haev, hdeg, ?_⟩
  let f : Polynomial K →ₐ[K] L := Polynomial.aeval α
  have hf_surj : Function.Surjective f := by
    intro x
    have hx : x ∈ Algebra.adjoin K ({α} : Set L) := by rw [hgen]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    exact hx
  have hf_ker : RingHom.ker f.toRingHom = Ideal.span {minpoly K α} := by
    ext p; change f p = 0 ↔ p ∈ Ideal.span {minpoly K α}
    rw [Ideal.mem_span_singleton]
    exact minpoly.dvd_iff.symm
  let re : (Polynomial K ⧸ Ideal.span {minpoly K α}) ≃+* L :=
    (Ideal.quotEquivOfEq hf_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hf_surj)
  exact ⟨AlgEquiv.ofRingEquiv (f := re) fun k ↦ by
    change Polynomial.aeval α (Polynomial.C k) = algebraMap K L k
    simp⟩
