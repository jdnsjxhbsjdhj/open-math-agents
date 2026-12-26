import OMAStatements.S_mo_254697

namespace OMA.P_mo_254697

open CategoryTheory OMA.S_mo_254697 Localization.Construction

/-- The unique dg map out of a dg category without objects. -/
def emptyMap (E X : Dg) [IsEmpty E.Obj] : DgMap E X where
  obj := fun e => isEmptyElim e
  hom := fun e => isEmptyElim e
  map_id := fun e => isEmptyElim e
  map_comp := fun e => isEmptyElim e
  map_d := fun e => isEmptyElim e
  map_proj := fun e => isEmptyElim e

theorem emptyMap_unique (E X : Dg) [IsEmpty E.Obj] (F G : DgMap E X) : F = G := by
  rcases F with ⟨o, h, _, _, _, _⟩
  rcases G with ⟨o', h', _, _, _, _⟩
  obtain rfl : o = o' := funext fun e => isEmptyElim e
  obtain rfl : h = h' := funext fun e => isEmptyElim e
  rfl

noncomputable def can (E : Dg) [IsEmpty E.Obj] (X : Hqe) : Q.obj E ⟶ X :=
  Q.map (emptyMap E X.as.obj : E ⟶ X.as.obj)

theorem can_Q (E : Dg) [IsEmpty E.Obj] (X : Dg) :
    can E (Q.obj X) = Q.map (emptyMap E X : E ⟶ X) := rfl

theorem hom_eq_can (E : Dg) [IsEmpty E.Obj] (Y : Hqe) (f : Q.obj E ⟶ Y) : f = can E Y := by
  let P : MorphismProperty Hqe := fun X Y f => can E X ≫ f = can E Y
  have hc : P.IsStableUnderComposition := ⟨fun {X Y Z} f g hf hg => by
    show can E X ≫ f ≫ g = can E Z
    rw [← Category.assoc, show can E X ≫ f = can E Y from hf]; exact hg⟩
  have h : P = ⊤ := by
    refine morphismProperty_eq_top P ?_ ?_
    · intro X Y f
      show can E (Q.obj X) ≫ Q.map f = can E (Q.obj Y)
      rw [can_Q, can_Q, ← Q.map_comp]
      exact congrArg _ (emptyMap_unique E Y _ _)
    · intro X Y w hw
      show can E (Q.obj Y) ≫ (wIso w hw).inv = can E (Q.obj X)
      have h1 : can E (Q.obj Y) = can E (Q.obj X) ≫ (wIso w hw).hom := by
        show _ = can E (Q.obj X) ≫ Q.map w
        rw [can_Q, can_Q, ← Q.map_comp]
        exact congrArg _ (emptyMap_unique E Y _ _)
      rw [h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hf : P f := by rw [h]; exact trivial
  have h1 : can E (Q.obj E) = 𝟙 _ := by
    rw [can_Q]
    have : (emptyMap E E : E ⟶ E) = 𝟙 E := emptyMap_unique E E _ _
    rw [this]; exact Q.map_id E
  have h2 : can E (Q.obj E) ≫ f = can E Y := hf
  rw [h1, Category.id_comp] at h2
  exact h2

theorem inv_transport (I : Dg → Prop) (h1 : ∀ (X Y : Dg) (_ : X ⟶ Y), I X → I Y)
    (h2 : ∀ (X Y : Dg) (F : X ⟶ Y), quasiEquiv F → I Y → I X)
    (X Y : Hqe) (f : X ⟶ Y) : I X.as.obj → I Y.as.obj := by
  let P : MorphismProperty Hqe := fun X Y _ => I X.as.obj → I Y.as.obj
  have : P.IsStableUnderComposition := ⟨fun {X Y Z} f g hf hg => fun hx => hg (hf hx)⟩
  have h : P = ⊤ :=
    morphismProperty_eq_top P (fun X Y f => h1 X Y f) (fun X Y w hw => h2 X Y w hw)
  have hf : P f := by rw [h]; exact trivial
  exact hf

/-- First invariant: having an object. -/
theorem nonempty_transport (X Y : Dg) (f : Q.obj X ⟶ Q.obj Y) :
    Nonempty X.Obj → Nonempty Y.Obj :=
  inv_transport (fun X => Nonempty X.Obj)
    (fun X Y F hX => hX.map F.obj)
    (fun X Y F hF hY => by
      obtain ⟨y⟩ := hY
      obtain ⟨x, _⟩ := hF.2.2 y
      exact ⟨x⟩) _ _ f

/-- Second invariant: having an object whose identity is a boundary. -/
def Contr (X : Dg) : Prop := ∃ x : X.Obj, X.Boundary 0 (X.ident x)

theorem contr_map (X Y : Dg) (F : X ⟶ Y) : Contr X → Contr Y := by
  rintro ⟨x, s, hs1, hs2⟩
  refine ⟨F.obj x, F.hom x x s, ?_, ?_⟩
  · rw [← F.map_proj, hs1]
  · rw [← F.map_d, hs2, F.map_id]

theorem contr_reflect (X Y : Dg) (F : X ⟶ Y) (hF : quasiEquiv F) : Contr Y → Contr X := by
  rintro ⟨y, s, hs1, hs2⟩
  obtain ⟨x, f, g, hf, hg, ⟨u, hu1, hu2⟩, _⟩ := hF.2.2 y
  refine ⟨x, hF.1 x x 0 (X.ident x) ⟨X.id_degree x, X.id_closed x⟩ ?_⟩
  rw [F.map_id]
  have hsg : Y.proj _ _ ((0 - 1) + 0) (Y.comp _ _ _ s g) = Y.comp _ _ _ s g :=
    Y.comp_degree _ _ _ _ _ s g hs1 hg.1
  have hdsg : Y.d _ _ (Y.comp _ _ _ s g) = g := by
    have h2 := Y.leibniz _ _ _ 0 s g hg.1
    rw [hg.2, hs2, Y.id_comp] at h2
    simpa using h2
  have ht : Y.proj _ _ (0 + ((0 - 1) + 0)) (Y.comp _ _ _ f (Y.comp _ _ _ s g)) =
      Y.comp _ _ _ f (Y.comp _ _ _ s g) :=
    Y.comp_degree _ _ _ _ _ f _ hf.1 hsg
  have hdt : Y.d _ _ (Y.comp _ _ _ f (Y.comp _ _ _ s g)) = Y.comp _ _ _ f g := by
    have h1 := Y.leibniz _ _ _ _ f (Y.comp _ _ _ s g) hsg
    rw [hf.2, hdsg] at h1
    simpa using h1
  have e : (0 : ℤ) + ((0 - 1) + 0) = 0 - 1 := by norm_num
  rw [e] at ht
  refine ⟨Y.comp _ _ _ f (Y.comp _ _ _ s g) - u, ?_, ?_⟩
  · rw [map_sub, ht, hu1]
  · rw [map_sub, hdt, hu2]; abel

theorem contr_transport (X Y : Dg) (f : Q.obj X ⟶ Q.obj Y) : Contr X → Contr Y :=
  inv_transport Contr contr_map contr_reflect _ _ f

/-- The integers as a dg category with one object, concentrated in degree zero. -/
def Zcat : Dg where
  Obj := Unit
  Hom := fun _ _ => ModuleCat.of ℤ ℤ
  proj := fun _ _ n => if n = 0 then LinearMap.id else 0
  d := fun _ _ => 0
  ident := fun _ => (1 : ℤ)
  comp := fun _ _ _ => LinearMap.mul ℤ ℤ
  project := by
    intro X Y n m f
    by_cases hn : n = 0 <;> by_cases hm : m = 0 <;> simp [hn, hm]
  decompose := fun _ _ f => ⟨{0}, by simp⟩
  d_sq := by intros; simp
  d_degree := by intros; simp
  id_degree := by intros; simp
  id_closed := by intros; simp
  id_comp := by intros; simp
  comp_id := by intros; simp
  assoc := by intros; simp [mul_assoc]
  comp_degree := by
    intro X Y Z n m f g hf hg
    by_cases hn : n = 0
    · by_cases hm : m = 0
      · simp [hn, hm]
      · simp only [hm, if_false, LinearMap.zero_apply] at hg
        subst hg; simp
    · simp only [hn, if_false, LinearMap.zero_apply] at hf
      subst hf; simp
  leibniz := by intros; simp

theorem not_contr_Zcat : ¬ Contr Zcat := by
  rintro ⟨x, s, _, hs2⟩
  exact zero_ne_one (α := ℤ) hs2

theorem contr_zeroHoms (T : Type) (t : T) : Contr (zeroHoms T) :=
  ⟨t, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

theorem sub_to_empty (X : Hqe) : Subsingleton (X ⟶ Q.obj emptyDg) := by
  obtain ⟨X, rfl⟩ := (objEquiv quasiEquiv).surjective X
  show Subsingleton (Q.obj X ⟶ Q.obj emptyDg)
  by_cases hX : Nonempty X.Obj
  · exact ⟨fun f _ => ((nonempty_transport X emptyDg f hX).elim fun e : Empty => e.elim)⟩
  · have : IsEmpty X.Obj := not_nonempty_iff.mp hX
    exact ⟨fun f g => (hom_eq_can X _ f).trans (hom_eq_can X _ g).symm⟩

theorem isRHom_of (B : Hqe)
    (hB : ∀ X : Dg, Nonempty X.Obj → IsEmpty (Q.obj (zeroHoms X.Obj) ⟶ B)) :
    IsRHom B (Q.obj emptyDg) := by
  have key : ∀ X : Hqe, Nonempty ((tensorA.obj X ⟶ B) ≃ (X ⟶ Q.obj emptyDg)) := by
    intro X
    obtain ⟨X, rfl⟩ := (objEquiv quasiEquiv).surjective X
    show Nonempty ((Q.obj (zeroHoms X.Obj) ⟶ B) ≃ (Q.obj X ⟶ Q.obj emptyDg))
    by_cases hX : Nonempty X.Obj
    · have := hB X hX
      have : IsEmpty (Q.obj X ⟶ Q.obj emptyDg) :=
        ⟨fun f => (nonempty_transport X emptyDg f hX).elim fun e : Empty => e.elim⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
    · have : IsEmpty X.Obj := not_nonempty_iff.mp hX
      have : IsEmpty (zeroHoms X.Obj).Obj := not_nonempty_iff.mp hX
      exact ⟨⟨fun _ => can X _, fun _ => can (zeroHoms X.Obj) _,
        fun f => (hom_eq_can (zeroHoms X.Obj) _ f).symm,
        fun f => (hom_eq_can X _ f).symm⟩⟩
  refine ⟨fun X => (key X).some, ?_⟩
  intro X Y f g
  have := sub_to_empty X
  exact Subsingleton.elim _ _

end OMA.P_mo_254697

open CategoryTheory OMA.S_mo_254697 OMA.P_mo_254697 in
/-- Emptiness of the object set and existence of a contractible object are invariants of the
localization; the empty dg category is initial there, so both `ℤ` and the empty dg category have
the empty dg category as their internal Hom out of `A`, while they are not isomorphic. -/
theorem OMA.solution : type_of% @OMA.S_mo_254697.main := by
  refine ⟨?_, Q.obj Zcat, Q.obj emptyDg, Q.obj emptyDg, Q.obj emptyDg, ?_, ?_, ⟨Iso.refl _⟩, ?_⟩
  · rintro ⟨e⟩
    exact (nonempty_transport A emptyDg e.hom ⟨()⟩).elim fun e : Empty => e.elim
  · refine isRHom_of _ fun X hX => ⟨fun f => ?_⟩
    obtain ⟨x⟩ := hX
    exact not_contr_Zcat (contr_transport _ _ f (contr_zeroHoms _ x))
  · refine isRHom_of _ fun X hX => ⟨fun f => ?_⟩
    exact (nonempty_transport _ emptyDg f hX).elim fun e : Empty => e.elim
  · rintro ⟨e⟩
    exact (nonempty_transport Zcat emptyDg e.hom ⟨()⟩).elim fun e : Empty => e.elim
