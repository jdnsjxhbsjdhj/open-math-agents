import OMAStatements.S_mo_358656
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_358656.main := by
  constructor
  · intro R M P _ _ _ _ _ r b
    let e1 : TensorProduct R M P ≃ₗ[R] TensorProduct R (Fin r → R) P :=
      LinearEquiv.rTensor P b.equivFun
    let fwd : TensorProduct R (Fin r → R) P →ₗ[R] (Fin r → P) :=
      TensorProduct.lift
        { toFun := fun f ↦
            { toFun := fun p i ↦ f i • p
              map_add' := fun p₁ p₂ ↦ by funext i; exact smul_add (f i) p₁ p₂
              map_smul' := fun c p ↦ by funext i; exact smul_comm (f i) c p }
          map_add' := fun f₁ f₂ ↦ by ext p i; exact add_smul (f₁ i) (f₂ i) p
          map_smul' := fun c f ↦ by ext p i; exact mul_smul c (f i) p }
    let inv : (Fin r → P) →ₗ[R] TensorProduct R (Fin r → R) P :=
      { toFun := fun g ↦ ∑ i : Fin r, TensorProduct.tmul R (Pi.single i (1 : R)) (g i)
        map_add' := fun g₁ g₂ ↦ by
          simp_rw [Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib]
        map_smul' := fun c g ↦ by
          simp_rw [Pi.smul_apply, TensorProduct.tmul_smul, Finset.smul_sum]; rfl }
    let e2 : TensorProduct R (Fin r → R) P ≃ₗ[R] (Fin r → P) :=
      { toLinearMap := fwd
        invFun := inv
        left_inv := fun t ↦ by
          induction t using TensorProduct.induction_on with
          | zero => simp [map_zero]
          | tmul f p =>
            dsimp only [fwd, inv]
            change ∑ i : Fin r, TensorProduct.tmul R (Pi.single i (1 : R)) (f i • p) =
              TensorProduct.tmul R f p
            simp_rw [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
            rw [show (∑ i : Fin r, f i • Pi.single i (1 : R)) = f by
              funext j; simp [Pi.single_apply]]
          | add x y ihx ihy =>
            change inv (fwd (x + y)) = x + y
            rw [map_add, map_add]; change inv (fwd.toFun x) + inv (fwd.toFun y) = x + y; rw [ihx, ihy]
        right_inv := fun g ↦ by
          funext j
          change (fwd (∑ i : Fin r, TensorProduct.tmul R (Pi.single i (1 : R)) (g i))) j = g j
          simp [fwd, Pi.single_apply] }
    exact ⟨e1.trans e2⟩
  · intro R M N _ _ _ _ _ r s bM bN
    refine ⟨⟨(bM.tensorProduct bN).reindex finProdFinEquiv⟩,
      ⟨(bM.prod bN).reindex finSumFinEquiv⟩⟩
