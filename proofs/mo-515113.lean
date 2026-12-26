import OMAStatements.S_mo_515113
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_515113.main := by
  intro C _ R _ ρ hid hcomp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X M _ _ r m
    rw [hid]; rfl
  · intro X Y Z f g M _ _ r m
    rw [hcomp]; rfl
  · intro X Y f M N _ _ _ _ α r m
    exact α.map_smul _ _
  · intro S T _ _ _ M N _ _ _ _ h hh
    letI : Module S N := Module.compHom N (algebraMap S T)
    haveI : IsScalarTower S T N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    let h' : M →ₗ[S] N := { toFun := h, map_add' := h.map_add, map_smul' := hh }
    refine ⟨(h'.liftBaseChange T).toAddMonoidHom, ⟨?_, ?_⟩, ?_⟩
    · intro t x
      exact (h'.liftBaseChange T).map_smul t x
    · intro m
      change h'.liftBaseChange T (TensorProduct.tmul S (1 : T) m) = h m
      rw [LinearMap.liftBaseChange_tmul, one_smul]
      rfl
    · rintro ψ ⟨h1, h2⟩
      ext x
      change ψ x = h'.liftBaseChange T x
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul t m =>
        have e : TensorProduct.tmul S t m = t • TensorProduct.tmul S (1 : T) m := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [LinearMap.liftBaseChange_tmul, e, h1, h2]
        rfl
