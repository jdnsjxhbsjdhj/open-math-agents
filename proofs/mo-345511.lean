import OMAStatements.S_mo_345511
-- The kernel of the action is open because it is the preimage of {id} under the continuous map G → (X → X)
-- into a finite, hence discrete, function space. Two stages are refined by their intersection.
open OMA.S_mo_345511
theorem OMA.solution : type_of% @OMA.S_mo_345511.main :=
  fun G X _ _ _ _ _ _ _ _ _ x ↦ ⟨⟨⟨(MulAction.toPermHom G X).ker, inferInstance, by
    convert (isOpen_discrete {id}).preimage (f := (· • · : G → X → X)) (by fun_prop)
    ext; simp [funext_iff, Equiv.ext_iff], inferInstance⟩, (QuotientGroup.kerLift _ · x), one_smul _ _, (mul_smul · · _)⟩,
    fun ⟨S, _, s, _⟩ ⟨T, _, t, _⟩ f h ↦ ⟨⟨S ⊓ T, inferInstance, s.inter t, by
      have := @Subgroup.finiteIndex_of_finite_quotient G
      infer_instance⟩, by simp, by simp, fun a ↦ by rw [← mul_one a, f.2.2, h.2.2, f.2.1, h.2.1]⟩⟩
