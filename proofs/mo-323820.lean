import OMAStatements.S_mo_323820
import Mathlib

open OMA.S_mo_323820

theorem OMA.solution : type_of% @OMA.S_mo_323820.main := by
  intro A B _ _ u v m n mono f hf ht hm
  have cmp (a : ExprM A) : f (ev id u m a) ≤ ev f v n a ∧ ev f v n a ≤ f (ev id u m a) := by
    induction a with
    | atom a => exact ⟨le_rfl, le_rfl⟩
    | unit => exact ht
    | pair a b ha hb =>
      exact ⟨(hm _ _).1.trans (mono _ _ _ _ ha.1 hb.1),
        (mono _ _ _ _ ha.2 hb.2).trans (hm _ _).2⟩
  refine ⟨ev f v n, ⟨fun _ => rfl,rfl,fun _ _ => rfl,?_⟩,?_⟩
  · intro a b h
    exact (cmp a).2.trans ((hf h).trans (cmp b).1)
  · rintro F ⟨ha,hu,hp,_⟩
    funext a
    induction a with
    | atom a => exact ha a
    | unit => exact hu
    | pair a b ia ib => rw [hp,ia,ib]; rfl
