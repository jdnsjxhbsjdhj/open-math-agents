import OMAStatements.S_mo_116367
import Mathlib

open CategoryTheory

namespace OMA_Helpers

theorem sieve_cases {C : Type 1} [Groupoid.{1} C] {X : C} (S : Sieve X) : S = ⊤ ∨ S = ⊥ := by
  by_cases h : ∃ (Y : C) (f : Y ⟶ X), S f
  · obtain ⟨Y, f, hf⟩ := h
    left
    rw [← Sieve.id_mem_iff_eq_top]
    have := S.downward_closed hf (Groupoid.inv f)
    simpa using this
  · right
    ext Y f
    constructor
    · intro hf
      exact (h ⟨Y, f, hf⟩).elim
    · intro hf
      exact hf.elim

theorem mem_iff {C : Type 1} [Groupoid.{1} C] (J : GrothendieckTopology C) (X : C) (S : Sieve X) :
    S ∈ J X ↔ S = ⊤ ∨ (S = ⊥ ∧ ⊥ ∈ J X) := by
  constructor
  · intro h
    rcases sieve_cases S with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h1 ▸ h⟩
  · rintro (h | ⟨h, h'⟩)
    · rw [h]; exact J.top_mem X
    · rw [h]; exact h'

theorem bot_move {C : Type 1} [Groupoid.{1} C] (J : GrothendieckTopology C) (X Y : C)
    (h : Nonempty (X ⟶ Y)) (hX : ⊥ ∈ J X) : ⊥ ∈ J Y := by
  obtain ⟨f⟩ := h
  have := J.pullback_stable (Groupoid.inv f) hX
  have e : Sieve.pullback (Groupoid.inv f) (⊥ : Sieve X) = ⊥ := by
    ext W g
    exact Iff.rfl
  rwa [e] at this

def topo {C : Type 1} [Groupoid.{1} C] (Z : Set C)
    (hZ : ∀ X Y : C, Nonempty (X ⟶ Y) → X ∈ Z → Y ∈ Z) : GrothendieckTopology C where
  sieves X := {S | S = ⊤ ∨ (S = ⊥ ∧ X ∈ Z)}
  top_mem' X := Or.inl rfl
  pullback_stable' := by
    rintro X Y S f (h | ⟨h, h'⟩)
    · left; rw [h]; exact Sieve.pullback_top
    · right
      refine ⟨?_, hZ X Y ⟨Groupoid.inv f⟩ h'⟩
      rw [h]
      ext W g
      exact Iff.rfl
  transitive' := by
    rintro X S (h | ⟨h, h'⟩) R hR
    · have := hR (f := 𝟙 X) (by rw [h]; trivial)
      rwa [Sieve.pullback_id] at this
    · rcases sieve_cases R with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h'⟩

theorem sheaf_iff {C : Type 1} [Groupoid.{1} C] (J : GrothendieckTopology C)
    (P : Cᵒᵖ ⥤ Type 1) :
    Presieve.IsSheaf J P ↔ ∀ X : C, ⊥ ∈ J X → ∃! _s : P.obj (Opposite.op X), True := by
  constructor
  · intro h X hX
    obtain ⟨t, -, ht⟩ := h ⊥ hX (fun Y f hf => hf.elim) (fun _ _ _ _ _ _ _ h1 => h1.elim)
    exact ⟨t, trivial, fun y _ => ht y (fun Y f hf => hf.elim)⟩
  · intro h X S hS
    rcases (mem_iff J X S).1 hS with h1 | ⟨h1, h2⟩
    · rw [h1]; exact Presieve.isSheafFor_top_sieve P
    · subst h1
      intro x _
      obtain ⟨t, -, ht⟩ := h X h2
      exact ⟨t, fun Y f hf => hf.elim, fun y _ => ht y trivial⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_116367.main := by
  intro C _
  refine ⟨mem_iff, ⟨bot_move, ?_⟩, sheaf_iff, ?_⟩
  · intro Z hZ
    have key : ∀ X : C, ⊥ ∈ (topo Z hZ) X ↔ X ∈ Z := by
      intro X
      constructor
      · rintro (h | ⟨-, h⟩)
        · have h1 : (⊥ : Sieve X) (𝟙 X) := by rw [h]; trivial
          exact h1.elim
        · exact h
      · intro h
        exact Or.inr ⟨rfl, h⟩
    refine ⟨topo Z hZ, key, ?_⟩
    intro J hJ
    ext X S
    rw [mem_iff J, mem_iff (topo Z hZ), hJ, key]
  · intro J hJ
    refine ⟨fun X S hS => ?_, fun P => (sheaf_iff J P).2 fun X hX => (hJ X hX).elim⟩
    rcases (mem_iff J X S).1 hS with h | ⟨-, h⟩
    · exact h
    · exact (hJ X h).elim
