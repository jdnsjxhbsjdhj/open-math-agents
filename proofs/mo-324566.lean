import OMAStatements.S_mo_324566
import Mathlib

namespace OMA_Helpers

theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → s (f a) (f b)) {a b : α} (hab : Relation.EqvGen r a b) :
    Relation.EqvGen s (f a) (f b) := by
  induction hab with
  | rel x y hxy => exact .rel _ _ (h _ _ hxy)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_324566.main := by
  refine ⟨⟨by decide, ?_, ?_⟩, ?_, ?_⟩
  · intro b h1 h2
    unfold OMA.S_mo_324566.chi3
    omega
  · intro a b c h1 h2
    omega
  · intro B t h
    refine ⟨?_, fun b => h b⟩
    ext b
    rw [Equiv.symm_apply_eq]
    exact (h b).symm
  · intro X C B i j t T hT
    refine ⟨Quotient.congr (Equiv.sumCongr (Equiv.refl X) T) ?_, fun x => rfl⟩
    intro p q
    constructor
    · intro h
      refine OMA_Helpers.eqvGen_map (Equiv.sumCongr (Equiv.refl X) T) ?_ h
      rintro _ _ ⟨b, rfl, rfl⟩
      exact ⟨b, rfl, congrArg Sum.inr (hT b)⟩
    · intro h
      have h2 := OMA_Helpers.eqvGen_map
        (s := fun p q => ∃ b : B, (p = Sum.inl (i b) ∧ q = Sum.inr (j ((Equiv.refl B) b))))
        (Equiv.sumCongr (Equiv.refl X) T).symm ?_ h
      · rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h2
        exact h2
      · rintro _ _ ⟨b, rfl, rfl⟩
        exact ⟨b, rfl, congrArg Sum.inr ((Equiv.symm_apply_eq T).2 (hT b).symm)⟩
