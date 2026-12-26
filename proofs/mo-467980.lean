import OMAStatements.S_mo_467980

open OMA.S_mo_467980

private lemma unit_sub (M : Type → Type) [Monad M] [LawfulMonad M] (A : Type) [Nonempty A]
    (J : PathInduction M A) : Subsingleton (M Unit) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  have key : ∀ x : M Unit, x = pure () := by
    intro x
    have h1 : ∀ (b : A) (h : Hom M a b), (⟨b, h⟩ : Σ b : A, Hom M a b) = ⟨a, refl M a⟩ :=
      J a (fun b h => (⟨b, h⟩ : Σ b : A, Hom M a b) = ⟨a, refl M a⟩) rfl
    have h2 := h1 a ((fun _ => (⟨rfl⟩ : PLift (a = a))) <$> x)
    have h3 : ((fun _ => (⟨rfl⟩ : PLift (a = a))) <$> x) = refl M a :=
      eq_of_heq (Sigma.mk.inj h2).2
    have h4 := congrArg (fun y => (fun _ : PLift (a = a) => ()) <$> y) h3
    simp only [OMA.S_mo_467980.refl, Functor.map_map, map_pure] at h4
    have h5 : (fun _ : Unit => ()) = id := rfl
    rw [h5, id_map] at h4
    exact h4
  exact ⟨fun x y => (key x).trans (key y).symm⟩

private lemma hom_sub (M : Type → Type) [Monad M] [LawfulMonad M] {A : Type} (a : A)
    (hs : Subsingleton (M Unit)) : Subsingleton (Hom M a a) := by
  have key : ∀ x : Hom M a a, x = (fun _ => (⟨rfl⟩ : PLift (a = a))) <$>
      ((fun _ => ()) <$> x) := by
    intro x
    rw [Functor.map_map]
    have : (fun _ : PLift (a = a) => (⟨rfl⟩ : PLift (a = a))) = id := rfl
    rw [this, id_map]
  refine ⟨fun x y => ?_⟩
  rw [key x, key y, Subsingleton.elim ((fun _ => ()) <$> x) ((fun _ => ()) <$> y)]

theorem OMA.solution : type_of% @OMA.S_mo_467980.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _ _ A
    have unitL : ∀ (a b : A) (h : Hom M a b), comp (refl M a) h = h := by
      intro a b h
      simp only [comp, OMA.S_mo_467980.refl, pure_bind]
      exact bind_pure h
    have unitR : ∀ (a b : A) (h : Hom M a b), comp h (refl M b) = h := by
      intro a b h
      simp only [comp, OMA.S_mo_467980.refl, pure_bind]
      exact bind_pure h
    refine ⟨unitL, unitR, ?_⟩
    intro a b c d f g h
    simp only [comp, bind_assoc, pure_bind]
  · intro M _ _ A _
    constructor
    · intro J
      refine ⟨?_, unit_sub M A J⟩
      intro a b h
      exact J a (fun b _ => a = b) rfl b h
    · rintro ⟨hr, hs⟩ a P h0 b h
      obtain rfl := hr a b h
      have := hom_sub M a hs
      rw [Subsingleton.elim h (refl M a)]
      exact h0
  · intro A _
    constructor
    · intro J
      have := unit_sub Option A J
      exact Option.some_ne_none () (Subsingleton.elim (α := Option Unit) (some ()) none)
    · intro J
      have := unit_sub List A J
      exact List.cons_ne_nil () [] (Subsingleton.elim (α := List Unit) [()] [])
