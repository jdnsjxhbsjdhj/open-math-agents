import OMAStatements.S_mo_242143
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_242143.main := by
  intro k field V group vector finite
  let a : Module.End k V ≃ₗ[k] (V →ₗ[k] Module.Dual k (Module.Dual k V)) :=
    LinearEquiv.arrowCongr (LinearEquiv.refl k V) (Module.evalEquiv k V)
  let b : (V →ₗ[k] Module.Dual k (Module.Dual k V)) ≃ₗ[k]
      Module.Dual k (V ⊗[k] Module.Dual k V) :=
    TensorProduct.lift.equiv (RingHom.id k) V (Module.Dual k V) k
  let e := (a.trans b).trans (TensorProduct.comm k (Module.Dual k V) V).dualMap
  have : Module.Finite k (Module.Dual k V ⊗[k] V) :=
    Module.Finite.of_surjective (dualTensorHomEquiv k V V).symm.toLinearMap
      (dualTensorHomEquiv k V V).symm.surjective
  refine ⟨(Module.evalEquiv k _).trans e.dualMap, ?_⟩
  intro f v T
  rfl
