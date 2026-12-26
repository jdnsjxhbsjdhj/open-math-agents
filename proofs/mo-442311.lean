import OMAStatements.S_mo_442311
import Mathlib
open OMA.S_mo_442311
universe u

theorem l {A B : Type u} (f : A ↪ B) : CardLe A B ∧ DualCardLe A B := by
  refine ⟨⟨fun a b => f a = b, by simp [IsFunRel], by grind [f.injective]⟩, ?_⟩
  cases isEmpty_or_nonempty A
  · exact .inl isEmptyElim
  · exact .inr ⟨fun b a => Function.invFun f b = a, by simp [IsFunRel], Function.invFun_surjective f.injective⟩

theorem d (A B : Type u) : CardComp A B ∧ DualCardComp A B := by
  rcases Function.Embedding.total A B with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ <;> simp [CardComp, DualCardComp, l f]

theorem t {K : Type u} {i j : K} (h : i ≠ j) : GenTrichotomy.{u} K ∧ DualGenTrichotomy.{u} K :=
  ⟨fun _ => ⟨i, j, h, (d ..).1⟩, fun _ => ⟨i, j, h, (d ..).2⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_442311.main := by
  have w : WOP := fun _ => ⟨WellOrderingRel, irrefl, fun _ _ _ => _root_.trans, trichotomous, IsWellFounded.wf⟩
  refine fun _ => ⟨⟨fun _ A B => (d A B).1, fun _ => w⟩, ⟨fun _ A B => (d A B).2, fun _ => w⟩, fun n _ => ⟨fun _ => w, fun _ _ => ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, (d ..).1⟩⟩, fun n _ => ⟨fun _ => w, fun _ _ => ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, (d ..).2⟩⟩, fun K J ⟨R, f, g⟩ => ?_, fun I B b => ?_⟩
  · have (h : ∃ i j : K, i ≠ j) : GenTrichotomy J ∧ DualGenTrichotomy J := by
      have ⟨i, j, h⟩ := h
      have ⟨a, p, _⟩ := f i
      have ⟨b, q, _⟩ := f j
      exact t (i := a) (j := b) (by grind)
    exact ⟨fun h => (this (by have := h fun _ => PEmpty; tauto)).1, fun h => (this (by have := h fun _ => PEmpty; tauto)).2⟩
  · have ⟨c, _⟩ := b.2 PUnit
    refine ⟨fun K h => ?_, t (i := fun _ => True) (j := fun _ => False) fun h => by simpa using congrFun h c⟩
    by_contra k
    exact h ⟨fun _ b => b = c, by simp [IsFunRel], fun i j _ _ _ => by_contra fun h => k (t h)⟩
