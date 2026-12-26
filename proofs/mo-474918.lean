import OMAStatements.S_mo_474918
import Mathlib
-- ID: mo-474918
-- UTC: 2026-12-25T10:22:54.123Z
-- SHA: c2fb9b2b0d54abee6c98fd960d1f946ee7aa81f9
-- Model: GPT-6
open CategoryTheory HomotopicalAlgebra Limits OMA.S_mo_474918
open CategoryTheory.Functor
set_option maxHeartbeats 6000000 in
theorem OMA.solution : type_of% @OMA.S_mo_474918.main := by
  intro C _ _ _ S O adj hO
  let E (n : ℕ) : OmegaSp adj ⥤ C :=
    { obj := fun X => X.obj.X n
      map := fun f => f.hom.f n
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let s (n : ℕ) : E n ⋙ S ⟶ E (n+1) :=
    { app := fun X => X.obj.str n
      naturality := fun _ _ f => f.hom.comm n }
  have build : ∃ (T : ℕ → OmegaSp adj ⥤ C) (p : ∀ n, T n ⟶ E n)
      (i : ∀ n, T n ⋙ S ⟶ T (n+1)),
      (∀ n X, trivialFibrations C ((p n).app X)) ∧
      (∀ X, IsCofibrant ((T 0).obj X)) ∧
      (∀ n X, cofibrations C ((i n).app X)) ∧
      ∀ n, i n ≫ p (n+1) = whiskerRight (p n) S ≫ s n := by
    let F {U V : OmegaSp adj ⥤ C} (f : U ⟶ V) := ((MorphismProperty.functorialFactorizationData (cofibrations C)
      (trivialFibrations C)).functorCategory (OmegaSp adj)).factorizationData f
    let A n := Σ T : OmegaSp adj ⥤ C, {p : T ⟶ E n // ∀ X, trivialFibrations C (p.app X)}
    let z : (Functor.const (OmegaSp adj)).obj (⊥_ C) ⟶ E 0 :=
      { app := fun _ => initial.to _
        naturality := by intros; apply initialIsInitial.hom_ext }
    let b := F z
    let step (n) (a : A n) := F (whiskerRight a.2.val S ≫ s n)
    let L : ∀ n, A n := Nat.rec (motive := A) ⟨b.Z, b.p, b.hp⟩
      (fun n a => ⟨(step n a).Z, (step n a).p, (step n a).hp⟩)
    refine ⟨fun n => (L n).1, fun n => (L n).2.val, fun n => (step n (L n)).i,
      fun n => (L n).2.property, ?_, fun n => (step n (L n)).hi, fun n => (step n (L n)).fac⟩
    intro X
    change IsCofibrant (b.Z.obj X)
    rw [isCofibrant_iff, cofibration_iff, Subsingleton.elim (initial.to _) (b.i.app X)]
    exact b.hi X
  obtain ⟨T,p,i,hp,h0,hi,fac⟩ := build
  let B (X : OmegaSp adj) : PreSp S :=
    ⟨fun n => (T n).obj X, fun n => (i n).app X⟩
  have sq (X : OmegaSp adj) (n : ℕ) :
      S.map ((p n).app X) ≫ X.obj.str n = (B X).str n ≫ (p (n+1)).app X :=
    (NatTrans.congr_app (fac n) X).symm
  have good (X : OmegaSp adj) : IsCofOmega adj (B X) := by
    refine ⟨⟨?_, ?_⟩, h0 X, fun n => hi n X⟩
    · intro n
      have : IsFibrant ((E n).obj X) := X.property.1 n
      have := ((mem_trivialFibrations_iff _).mp (hp n X)).1
      exact isFibrant_of_fibration ((p n).app X)
    · intro n
      apply (weakEquivalences C).of_postcomp _ _ (hO _ _ _ (hp (n+1) X))
      rw [← adj.homEquiv_naturality_right, ← sq, adj.homEquiv_naturality_left]
      exact (weakEquivalences C).comp_mem _ _ (hp n X).2 (X.property.2 n)
  have extB {X Y : PreSp S} (f g : X ⟶ Y)
      (h : ∀ n, f.f n = g.f n) : f = g := by
    change PreSpHom X Y at f g; cases f; cases g
    exact (PreSpHom.mk.injEq _ _ _ _).mpr (funext h)
  let Q : OmegaSp adj ⥤ CofOmegaSp adj :=
    { obj := fun X => ⟨B X, good X⟩
      map := fun f => ObjectProperty.homMk
        (show PreSpHom _ _ from ⟨fun n => (T n).map f, fun n => (i n).naturality f⟩)
      map_id := fun X => ObjectProperty.hom_ext _ (extB _ _ fun n => (T n).map_id X)
      map_comp := fun f g => ObjectProperty.hom_ext _ (extB _ _ fun n => (T n).map_comp f g) }
  let r (X : OmegaSp adj) : B X ⟶ X.obj :=
    show PreSpHom _ _ from ⟨fun n => (p n).app X, sq X⟩
  let q : Q ⋙ incl adj ⟶ 𝟭 _ :=
    { app := fun X => ObjectProperty.homMk (r X)
      naturality := fun _ _ f => ObjectProperty.hom_ext _ (extB _ _ fun n => (p n).naturality f) }
  let q' : incl adj ⋙ Q ⟶ 𝟭 _ :=
    { app := fun X => ObjectProperty.homMk (r ((incl adj).obj X))
      naturality := fun _ _ f => ObjectProperty.hom_ext _
        (extB _ _ fun n => (p n).naturality ((incl adj).map f)) }
  refine ⟨⟨Q,q,q',fun X n => hp n X, fun X n => hp n _⟩, ?_⟩
  intro J _
  let W := (WC adj).functorCategory J
  let V := (WO adj).functorCategory J
  let F : LocalizerMorphism W V :=
    ⟨(whiskeringRight J _ _).obj (incl adj), fun _ _ _ h => h⟩
  let G : LocalizerMorphism V W :=
    ⟨(whiskeringRight J _ _).obj Q, by
      intro X Y f hf j n
      change weakEquivalences C ((T n).map (f.app j))
      apply (weakEquivalences C).of_postcomp _ ((p n).app (Y.obj j)) (hp n _).2
      rw [(p n).naturality]
      exact (weakEquivalences C).comp_mem _ _ (hp n _).2 (hf j n)⟩
  let a : F.functor ⋙ G.functor ⟶ 𝟭 _ :=
    { app := fun X => (associator X (incl adj) Q).hom ≫ whiskerLeft X q' ≫ (rightUnitor X).hom
      naturality := by
        intro X Y f
        ext j
        simp [F, G]; exact congrArg (fun t => t.hom) (q'.naturality (f.app j)) }
  let b : G.functor ⋙ F.functor ⟶ 𝟭 _ :=
    { app := fun X => (associator X Q (incl adj)).hom ≫ whiskerLeft X q ≫ (rightUnitor X).hom
      naturality := by
        intro X Y f
        ext j
        simp [F, G]; exact congrArg (fun t => t.hom) (q.naturality (f.app j)) }
  have ha : IsIso (whiskerRight a W.Q) := by
    rw [NatTrans.isIso_iff_isIso_app]
    apply fun X => Localization.inverts W.Q W (a.app X) ?_
    intro j
    change WC adj (𝟙 _ ≫ q'.app (X.obj j) ≫ 𝟙 _)
    rw [Category.id_comp, Category.comp_id]
    exact fun n => (hp n _).2
  have hb : IsIso (whiskerRight b V.Q) := by
    rw [NatTrans.isIso_iff_isIso_app]
    apply fun X => Localization.inverts V.Q V (b.app X) ?_
    intro j
    change WO adj (𝟙 _ ≫ q.app (X.obj j) ≫ 𝟙 _)
    rw [Category.id_comp, Category.comp_id]
    exact fun n => (hp n _).2
  letI := F.liftingLocalizedFunctor W.Q V.Q
  letI := G.liftingLocalizedFunctor V.Q W.Q
  have hF : F.IsLocalizedEquivalence := by
    constructor
    refine (Localization.equivalence W.Q W V.Q V (F.functor ⋙ V.Q)
      (F.localizedFunctor W.Q V.Q) (G.functor ⋙ W.Q) (G.localizedFunctor V.Q W.Q)
      ?_ ?_).isEquivalence_functor
    · exact associator _ _ _ ≪≫ isoWhiskerLeft _ (G.catCommSq V.Q W.Q).iso.symm ≪≫
        (Functor.associator _ _ _).symm ≪≫ asIso (whiskerRight a W.Q) ≪≫ Functor.leftUnitor _
    · exact Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ (F.catCommSq W.Q V.Q).iso.symm ≪≫
        (Functor.associator _ _ _).symm ≪≫ asIso (whiskerRight b V.Q) ≪≫ Functor.leftUnitor _
  exact ⟨(F.localizedFunctor W.Q V.Q).asEquivalence, ⟨(F.catCommSq W.Q V.Q).iso.symm⟩⟩
