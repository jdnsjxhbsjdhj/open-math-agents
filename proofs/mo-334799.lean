import OMAStatements.S_mo_334799
import Mathlib

namespace OMA_Helpers

noncomputable def e (I : Type) :
    TensorAlgebra ℂ (I →₀ ℂ) ≃ₐ[ℂ] MonoidAlgebra ℂ (FreeMonoid I) :=
  (TensorAlgebra.equivFreeAlgebra (Finsupp.basisSingleOne (R := ℂ) (ι := I))).trans
    FreeAlgebra.equivMonoidAlgebraFreeMonoid

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_334799.main := by
  intro I
  refine ⟨⟨OMA_Helpers.e I⟩, ?_, ?_⟩
  · refine ⟨TensorAlgebra.lift ℂ (Finsupp.linearCombination ℂ (MvPolynomial.X (R := ℂ) (σ := I))), ?_⟩
    rw [← AlgHom.range_eq_top, eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨TensorAlgebra.ι ℂ (Finsupp.single i 1), by simp⟩
  · rintro i j hij ⟨f, hf⟩
    have key : ∀ x y : MonoidAlgebra ℂ (FreeMonoid I), x * y = y * x := by
      intro x y
      apply (OMA_Helpers.e I).symm.injective
      rw [map_mul, map_mul]
      apply hf
      rw [map_mul, map_mul, mul_comm]
    have h := key (MonoidAlgebra.of ℂ _ (FreeMonoid.of i)) (MonoidAlgebra.of ℂ _ (FreeMonoid.of j))
    rw [← map_mul, ← map_mul] at h
    have h2 := congrArg FreeMonoid.toList (MonoidAlgebra.of_injective h)
    simp at h2
    exact hij h2.1
