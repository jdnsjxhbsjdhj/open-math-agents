import OMAStatements.S_mo_316028

-- Credit: @julianibarz

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_316028.main := by
  constructor
  · intro R _ I M _ _ _ _ hflat
    let _ : Module.Flat (R ⧸ I) M := hflat
    intro N _ _ f hf
    apply (LinearMap.rTensor_injective_iff_subtype (M := M) hf (LinearEquiv.refl R M)).mpr
    let Q := (Submodule.orderIsoOfAlgebraMapSurjective (M := M)
      (Ideal.Quotient.mk_surjective (I := I))).symm (LinearMap.range ((LinearEquiv.refl R M).toLinearMap.comp f))
    let _ : CompatibleSMul R (R ⧸ I) Q M := CompatibleSMul.of_algebraMap_surjective Q M Ideal.Quotient.mk_surjective
    let _ : CompatibleSMul R (R ⧸ I) M M := CompatibleSMul.of_algebraMap_surjective M M Ideal.Quotient.mk_surjective
    let eP := TensorProduct.equivOfCompatibleSMul R (R ⧸ I) (R ⧸ I) Q M
    let eM := TensorProduct.equivOfCompatibleSMul R (R ⧸ I) (R ⧸ I) M M
    let fR := AlgebraTensorModule.rTensor R M Q.subtype
    have hcomm : fR.comp eP.toLinearMap = eM.toLinearMap.comp (Q.subtype.rTensor M) := TensorProduct.ext' fun _ _ => rfl
    have hinj : Function.Injective (fR.comp eP.toLinearMap) := by
      rw [hcomm]
      exact eM.injective.comp (Module.Flat.rTensor_preserves_injective_linearMap Q.subtype Q.subtype_injective)
    exact (EquivLike.injective_comp eP fR).mp hinj
  · intro R _ M _ _ h ⟨φ, hφ⟩
    apply Module.Flat.iff_rTensor_injective'.mpr
    intro I
    let f := φ.comp I.subtype
    let e := LinearEquiv.ofInjective f (hφ.comp I.subtype_injective)
    have hcomp : f = (LinearMap.range f).subtype.comp e.toLinearMap := rfl
    have hft : Function.Injective (f.rTensor M) := by
      rw [hcomp, LinearMap.rTensor_comp]
      exact (h _ _ (LinearMap.range f).subtype_injective).comp (e.rTensor M).injective
    exact Function.Injective.of_comp (f := φ.rTensor M) (by
      simpa only [f, LinearMap.rTensor_comp, LinearMap.coe_comp] using hft)
