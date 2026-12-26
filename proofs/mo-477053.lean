import OMAStatements.S_mo_477053
import Mathlib

open CategoryTheory Limits OMA.S_mo_477053

namespace OMA_Helpers

theorem no_ext : ¬ toPoint.HasRightKanExtension constBool := by
  intro h
  classical
  let R := toPoint.rightKanExtension constBool
  let α := toPoint.rightKanExtensionCounit constBool
  let G : Discrete PUnit.{1} ⥤ Type := (Functor.const _).obj PUnit
  let β : LargeDiscrete → (toPoint ⋙ G ⟶ constBool) := fun a =>
    { app := fun b => ↾(fun _ => (decide (b = a) : Bool))
      naturality := by
        rintro b c ⟨rfl⟩
        rfl }
  let e : Ordinal.{0} → R.obj ⟨PUnit.unit⟩ := fun o =>
    (R.liftOfIsRightKanExtension α G (β ⟨o⟩)).app ⟨PUnit.unit⟩ PUnit.unit
  have key : ∀ (o : Ordinal.{0}) (b : LargeDiscrete),
      (α.app b (e o) : Bool) = decide (b = ⟨o⟩) := by
    intro o b
    have := R.liftOfIsRightKanExtension_fac_app α G (β ⟨o⟩) b
    exact congrArg (fun f => f PUnit.unit) this
  have hinj : Function.Injective e := by
    intro o p hop
    have h1 := key o ⟨o⟩
    have h2 := key p ⟨o⟩
    rw [hop, h2] at h1
    have h3 : (⟨o⟩ : LargeDiscrete) = ⟨p⟩ :=
      of_decide_eq_true (h1.trans (decide_eq_true rfl))
    exact congrArg LargeDiscrete.ord h3
  exact not_small_ordinal.{0, 0} (small_of_injective hinj)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_477053.main := by
  refine ⟨?_, inferInstance, OMA_Helpers.no_ext, ?_⟩
  · intro A _ B _ C _ _ K F h
    have hp : K.HasPointwiseRightKanExtension F := by
      intro b
      obtain ⟨J, _, L, hL⟩ := h b
      exact Functor.Initial.hasLimit_of_comp L
    exact ⟨hp, inferInstance⟩
  · intro h
    exact OMA_Helpers.no_ext inferInstance
