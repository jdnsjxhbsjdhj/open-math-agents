import OMAStatements.S_arxiv_2212_12198
import Mathlib

open scoped TensorProduct

namespace OMA_Helpers

open OMA.S_arxiv_2212_12198 TensorProduct Finsupp

variable {k C W ι : Type} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup W] [Module k W]

noncomputable def E : (ι →₀ k) ⊗[k] C ≃ₗ[k] (ι →₀ C) := by
  classical exact finsuppScalarLeft k C ι

theorem E_single (i : ι) (a : k) (c : C) :
    E (single i a ⊗ₜ c) = single i (a • c) := by
  classical simp [E, finsuppScalarLeft_apply_tmul]

theorem coact_E (t : (ι →₀ k) ⊗[k] C) :
    (directSumComodule k C ι).coact (E t) =
      E.toLinearMap.rTensor C ((TensorProduct.assoc k _ C C).symm
        ((Coalgebra.comul (R := k)).lTensor _ t)) := by
  induction t with
  | tmul f c =>
    induction f using induction_linear with
    | single i a =>
      simp [E_single, directSumComodule]
      induction Coalgebra.comul (R := k) c <;>
        simp [*, E_single, tmul_add, smul_tmul']
    | _ => simp [*, add_tmul]
  | _ => simp [*]

noncomputable def lft (hW : RightComodule k C W) (φ : W →ₗ[k] (ι →₀ k)) :
    ComoduleHom hW (directSumComodule k C ι) where
  toLinearMap := E.toLinearMap ∘ₗ φ.rTensor C ∘ₗ hW.coact
  comm x := by
    simp [LinearMap.rTensor_comp, (LinearEquiv.eq_symm_apply _).2 (hW.coassoc x), coact_E]
    induction hW.coact x with
    | tmul w c => simp; induction Coalgebra.comul (R := k) c <;> simp [*, tmul_add]
    | _ => simp [*]

theorem lft_counit (x : ι →₀ C) :
    E ((mapRange.linearMap Coalgebra.counit).rTensor C ((directSumComodule k C ι).coact x)) = x := by
  induction x using induction_linear with
  | single i c =>
    simp [directSumComodule]
    conv_rhs => rw [← one_smul k c, ← lid_tmul, ← Coalgebra.rTensor_counit_comul]
    induction Coalgebra.comul (R := k) c <;> simp [*, E_single]
  | _ => simp [*]

end OMA_Helpers

open OMA.S_arxiv_2212_12198 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_12198.main := by
  intro k C V _ _ _ _ _ _ hV
  constructor
  · intro hinj
    let b := Module.Basis.ofVectorSpace k V
    have h1 : Function.Injective hV.coact := fun x y h => by rw [← hV.counit x, h, hV.counit]
    exact ⟨_, _, hinj _ _ hV _ (lft hV b.repr.toLinearMap) (.id hV)
      (E.injective.comp ((b.repr.rTensor C).injective.comp h1))⟩
  · rintro ⟨ι, s, r, hrs⟩ U W _ _ _ _ hU hW i g hi
    obtain ⟨p, hp⟩ := i.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
    refine ⟨r.comp (lft hW ((Finsupp.mapRange.linearMap Coalgebra.counit ∘ₗ
      (s.comp g).toLinearMap) ∘ₗ p)), (ComoduleHom.mk.injEq ..).mpr (LinearMap.ext fun x => ?_)⟩
    show r.toLinearMap (E ((_ ∘ₗ p).rTensor C (hW.coact (i.toLinearMap x)))) = _
    rw [← i.comm, ← LinearMap.rTensor_comp_apply, LinearMap.comp_assoc, hp, LinearMap.comp_id,
      LinearMap.rTensor_comp_apply, (s.comp g).comm, lft_counit]
    exact congrArg (fun h => h.toLinearMap (g.toLinearMap x)) hrs
