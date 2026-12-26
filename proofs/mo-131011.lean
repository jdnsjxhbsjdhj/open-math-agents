import OMAStatements.S_mo_131011
import Mathlib

open OMA.S_mo_131011

theorem OMA.solution : type_of% @OMA.S_mo_131011.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Left and right identity spans
    intro X Y M l r
    constructor
    · refine ⟨{
        toFun := fun p => p.1.2
        invFun := fun m => ⟨(l m, m), rfl⟩
        left_inv := fun ⟨⟨x, m⟩, h⟩ => Subtype.ext (Prod.ext h.symm rfl)
        right_inv := fun _ => rfl }, fun p => ⟨p.2.symm, rfl⟩⟩
    · refine ⟨{
        toFun := fun p => p.1.1
        invFun := fun m => ⟨(m, r m), rfl⟩
        left_inv := fun ⟨⟨m, y⟩, h⟩ => Subtype.ext (Prod.ext rfl h)
        right_inv := fun _ => rfl }, fun p => ⟨rfl, p.2⟩⟩
  · -- (2) Associativity of span fiber-product composition
    intro X Y Z W M₁ M₂ M₃ l₁ r₁ l₂ r₂ l₃ r₃
    refine ⟨{
      toFun := fun p => ⟨(p.1.1.1.1, ⟨(p.1.1.1.2, p.1.2), p.2⟩), p.1.1.2⟩
      invFun := fun q => ⟨(⟨(q.1.1, q.1.2.1.1), q.2⟩, q.1.2.1.2), q.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, fun _ => ⟨rfl, rfl⟩⟩
  · -- (3) Universal property of Grothendieck-group completion
    intro M _ G _ f
    let g0 : Quotient (grothSetoid M) → G := Quotient.lift (fun p => f p.1 - f p.2) (by
      rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, he⟩
      have hf := congrArg f he
      simp only [map_add] at hf
      have : f a - f b = f c - f d := by
        have h1 : f a + f d = f b + f c := add_right_cancel hf
        calc f a - f b = (f a + f d) - f b - f d := by abel
          _ = (f b + f c) - f b - f d := by rw [h1]
          _ = f c - f d := by abel
      exact this)
    refine ⟨g0, ⟨fun m => by change f m - f 0 = f m; rw [map_zero, sub_zero], ?_⟩, ?_⟩
    · intro p q
      change f (p.1 + q.1) - f (p.2 + q.2) = (f p.1 - f p.2) + (f q.1 - f q.2)
      simp only [map_add]
      abel
    · rintro g ⟨hg_ι, hg_add⟩
      ext x
      obtain ⟨⟨a, b⟩, rfl⟩ := Quotient.exists_rep x
      have hb_inv : g (Quotient.mk (grothSetoid M) (0, b)) = -f b := by
        have h0 : g (Quotient.mk (grothSetoid M) (0, 0)) = 0 := by
          have := hg_ι 0; simpa using this
        have hrel : Quotient.mk (grothSetoid M) (b, b) = Quotient.mk (grothSetoid M) (0, 0) :=
          Quotient.sound ⟨0, by abel⟩
        have hsum := hg_add (b, 0) (0, b)
        simp only [add_zero, zero_add] at hsum
        rw [hrel, h0, hg_ι b] at hsum
        exact eq_neg_of_add_eq_zero_right hsum.symm
      have hdecomp := hg_add (a, 0) (0, b)
      simp only [add_zero, zero_add] at hdecomp
      rw [hdecomp, hg_ι a, hb_inv, ← sub_eq_add_neg]
      rfl
