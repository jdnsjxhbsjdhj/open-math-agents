import OMAStatements.S_mo_456206
import Mathlib

open OMA.S_mo_456206

theorem OMA.solution : type_of% @OMA.S_mo_456206.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V G u v
    rw [SimpleGraph.ConnectedComponent.eq]
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => exact Relation.ReflTransGen.refl
      | cons h _ ih => exact Relation.ReflTransGen.head h ih
    · intro h
      induction h with
      | refl => exact SimpleGraph.Reachable.refl u
      | tail _ hadj ih => exact ih.trans (SimpleGraph.Adj.reachable hadj)
  · intro V G I hedge
    have hreach : ∀ u v, G.Reachable u v → I u = I v := by
      intro u v ⟨w⟩
      induction w with
      | nil => rfl
      | cons h _ ih => exact (hedge _ _ h).trans ih
    exact ⟨hreach, fun u v hne hr => hne (hreach u v hr)⟩
  · intro V G c hstep u v ⟨w⟩
    induction w with
    | nil => rfl
    | @cons u a b h _ ih =>
      have hmod : c u % 2 = c a % 2 := by
        rcases hstep u a h with heq | h1 | h2 <;> omega
      exact hmod.trans ih
  · intro V hfinV G I hedge S hcov
    haveI : Fintype V := Fintype.ofFinite V
    haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
    let Icomp : G.ConnectedComponent → ℤ :=
      Quotient.lift (s := G.reachableSetoid) I (fun u v hr => by
        obtain ⟨w⟩ := hr
        induction w with
        | nil => rfl
        | cons h _ ih => exact (hedge _ _ h).trans ih)
    have hsub : S ⊆ Finset.univ.image Icomp := by
      intro m hm
      obtain ⟨v, rfl⟩ := hcov m hm
      exact Finset.mem_image.mpr ⟨G.connectedComponentMk v, Finset.mem_univ _, rfl⟩
    calc S.card ≤ (Finset.univ.image Icomp).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset G.ConnectedComponent).card := Finset.card_image_le
      _ = Nat.card G.ConnectedComponent := by
          rw [Nat.card_eq_fintype_card, Finset.card_univ]
