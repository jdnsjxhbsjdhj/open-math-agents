import OMAStatements.S_mo_477167
import Mathlib

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_477167.main := by
  intro K A B C M _ _ _ _ _ _ _ _ _ f g hgf
  let i := (LinearMap.ker g).subtype
  let S := (LinearMap.range f).comap i
  let f' : A →ₗ[K] LinearMap.ker g :=
    f.codRestrict (LinearMap.ker g) (fun a => LinearMap.congr_fun hgf a)
  have hif : i.comp f' = f := by ext a; rfl
  have hinj : Function.Injective (i.rTensor M) :=
    Module.Flat.rTensor_preserves_injective_linearMap i Subtype.val_injective
  have hex : Function.Exact (i.rTensor M) (g.rTensor M) := by
    apply Module.Flat.rTensor_exact M
    exact LinearMap.exact_subtype_ker_map g
  have hex2 : Function.Exact (f'.rTensor M) (S.mkQ.rTensor M) := by
    refine rTensor_exact M ?_ S.mkQ_surjective
    intro x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, Subtype.ext ha⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
  let φ : LinearMap.ker g ⊗[K] M →ₗ[K] LinearMap.ker (g.rTensor M) :=
    (i.rTensor M).codRestrict _ (fun x => (hex _).2 ⟨x, rfl⟩)
  have hφ : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := (hex y).1 hy
    exact ⟨x, Subtype.ext hx⟩
  let T := (LinearMap.range (f.rTensor M)).comap (LinearMap.ker (g.rTensor M)).subtype
  let ψ := T.mkQ.comp φ
  have hψ : Function.Surjective ψ := T.mkQ_surjective.comp hφ
  have hfac : ∀ z, i.rTensor M (f'.rTensor M z) = f.rTensor M z := by
    intro z
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hif]
  have hker : LinearMap.ker (S.mkQ.rTensor M) = LinearMap.ker ψ := by
    ext x
    have h2 : x ∈ LinearMap.ker ψ ↔ i.rTensor M x ∈ LinearMap.range (f.rTensor M) := by
      change T.mkQ (φ x) = 0 ↔ _
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rfl
    rw [h2, LinearMap.mem_ker, hex2 x]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, (hfac z).symm⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, hinj ((hfac z).trans hz)⟩
  exact ⟨((S.mkQ.rTensor M).quotKerEquivOfSurjective
      (LinearMap.rTensor_surjective M S.mkQ_surjective)).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (ψ.quotKerEquivOfSurjective hψ))⟩
