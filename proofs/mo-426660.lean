import OMAStatements.S_mo_426660

open CategoryTheory CategoryTheory.Functor OMA.S_mo_426660

namespace SpanExample

inductive V
  | a | b | c
  deriving DecidableEq

open V

instance : PartialOrder V where
  le x y := x = y ∨ y = c
  le_refl _ := Or.inl rfl
  le_trans := by grind
  le_antisymm := by grind

def lower : V → Bool
  | a => false
  | _ => true

def upper : Bool → V
  | false => a
  | true => c

lemma gc : GaloisConnection lower upper := by
  intro x y
  cases x <;> cases y <;> change (_ ≤ _ ↔ _ = _ ∨ _ = c) <;> decide

lemma gs : GaloisConnection (fun _ : V => ()) (fun _ : Unit => c) := by
  intro x y
  exact ⟨fun _ => Or.inr rfl, fun _ => le_of_subsingleton⟩

abbrev S := gs.monotone_l.functor
abbrev T := gc.monotone_l.functor

def W {X Y : Type} [PartialOrder X] [PartialOrder Y] (q : X ⥤ Y) :=
  (MorphismProperty.isomorphisms Y).inverseImage q

lemma weq {X Y : Type} [PartialOrder X] [PartialOrder Y] (q : X ⥤ Y)
    {x y : X} (f : x ⟶ y) : W q f ↔ q.obj x = q.obj y := by
  change IsIso (q.map f) ↔ _
  constructor
  · intro h
    exact le_antisymm (leOfHom (q.map f)) (leOfHom (inv (q.map f)))
  · intro h
    exact ⟨⟨eqToHom h.symm, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

lemma good {X Y : Type} [PartialOrder X] [PartialOrder Y] (q : X ⥤ Y) :
    Homotopical (W q) := by
  refine ⟨⟨fun x => (weq q _).2 rfl⟩, ?_⟩
  intro x y z t f g h
  simp only [weq]
  have := leOfHom (q.map f)
  have := leOfHom (q.map g)
  have := leOfHom (q.map h)
  grind

instance : gs.monotone_u.functor.Full where
  map_surjective _ := ⟨homOfLE le_of_subsingleton, Subsingleton.elim _ _⟩

instance : gc.monotone_u.functor.Full where
  map_surjective {x y} f := by
    refine ⟨homOfLE ((gc (upper x) y).2 (leOfHom f) |>.trans' ?_), Subsingleton.elim _ _⟩
    cases x <;> exact le_rfl

instance : S.IsLocalization (W S) := gs.adjunction.isLocalization_leftAdjoint'
instance : T.IsLocalization (W T) := gc.adjunction.isLocalization_leftAdjoint'

abbrev D : Unit ⥤ Bool := (Functor.const Unit).obj false

def cmp : S ⋙ D ⟶ (𝟭 V) ⋙ T where
  app x := homOfLE (show false ≤ lower x from bot_le)
  naturality _ _ _ := Subsingleton.elim _ _

lemma total : D.IsLeftDerivedFunctor cmp (W S) := by
  refine ⟨⟨⟨Limits.IsTerminal.ofUniqueHom (fun E => ?_) ?_⟩⟩⟩
  · apply CostructuredArrow.homMk _ (by apply Subsingleton.elim)
    exact { app := fun _ => E.hom.app a
            naturality := fun _ _ _ => Subsingleton.elim _ _ }
  · intro E m
    apply CostructuredArrow.ext
    apply Subsingleton.elim

lemma impossible (P : V ⥤ V) (ε : P ⟶ 𝟭 V) (R : Unit ⥤ Bool)
    (i : S ⋙ R ≅ P ⋙ T) : False := by
  have ha : P.obj a = a := (show P.obj a = a ∨ a = c from leOfHom (ε.app a)).resolve_right (by decide)
  have hb : P.obj b = b := (show P.obj b = b ∨ b = c from leOfHom (ε.app b)).resolve_right (by decide)
  have h : lower (P.obj b) ≤ lower (P.obj a) :=
    leOfHom (i.inv.app b ≫ i.hom.app a)
  rw [ha, hb] at h
  exact (by decide : ¬ lower b ≤ lower a) h

end SpanExample

open SpanExample

theorem OMA.solution : type_of% @OMA.S_mo_426660.main := by
  exact ⟨{
    Source := V
    Target := V
    HoSource := Unit
    HoTarget := Bool
    WSource := W S
    WTarget := W T
    sourceHomotopical := good S
    targetHomotopical := good T
    qSource := S
    qTarget := T
    F := 𝟭 V
    derived := D
    comparison := cmp
    total := total
    noPointSet := by
      rintro ⟨P, ε, R, i, _⟩
      exact impossible P ε R i
  }⟩
