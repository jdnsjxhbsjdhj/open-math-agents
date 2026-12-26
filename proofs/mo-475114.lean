import OMAStatements.S_mo_475114
import Mathlib

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_475114.main := by
  intro R S _ _ _
  refine ⟨fun M _ => ⟨MonoidAlgebra.scalarTensorEquiv R S⟩, fun σ => ⟨MvPolynomial.algebraTensorAlgEquiv R S⟩, ?_⟩
  rintro A₁ A₂ _ _ _ _ ⟨B₁, _, _, ⟨e₁⟩⟩ ⟨B₂, _, _, ⟨e₂⟩⟩
  refine ⟨B₁ ⊗[R] B₂, inferInstance, inferInstance, ⟨?_⟩⟩
  exact ((Algebra.TensorProduct.cancelBaseChange R S S (S ⊗[R] B₁) B₂).trans
    (Algebra.TensorProduct.assoc R R S S B₁ B₂)).symm.trans (Algebra.TensorProduct.congr e₁ e₂)
