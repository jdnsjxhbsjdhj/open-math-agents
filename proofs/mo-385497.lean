import OMAStatements.S_mo_385497
import Mathlib

open CategoryTheory OMA.S_mo_385497

namespace OMA_Helpers

theorem unit_mul' {C : Type} [SmallCategory C] (P : Promonad C) {a b c : C} (f : a ⟶ b)
    (x : P.P b c) : P.mul (P.unit f) x = P.lmap f x := by
  have h := P.unit_lmap f (𝟙 b)
  rw [Category.comp_id] at h
  rw [h, P.mul_lmap, P.unit_mul]

theorem mul_unit' {C : Type} [SmallCategory C] (P : Promonad C) {a b c : C} (x : P.P a b)
    (f : b ⟶ c) : P.mul x (P.unit f) = P.rmap x f := by
  have h := P.unit_rmap (𝟙 b) f
  rw [Category.id_comp] at h
  rw [h, P.mul_rmap, P.mul_unit]

theorem part1a (C : Type) [SmallCategory C] (P : Promonad C) :
    promonadOfIOO (klIOO P) = P := by
  have h1 : @Promonad.lmap C _ (promonadOfIOO (klIOO P)) = @Promonad.lmap C _ P := by
    funext a b c f x
    exact unit_mul' P f x
  have h2 : @Promonad.rmap C _ (promonadOfIOO (klIOO P)) = @Promonad.rmap C _ P := by
    funext a b c x f
    exact mul_unit' P x f
  cases P
  unfold promonadOfIOO at h1 h2 ⊢
  dsimp only at h1 h2
  congr 1

theorem part1b (C : Type) [SmallCategory C] (J : IOOFunctor C) :
    ∃ (Φ : KlObj (promonadOfIOO J) ⥤ J.B) (Ψ : J.B ⥤ KlObj (promonadOfIOO J)),
        Φ ⋙ Ψ = 𝟭 (KlObj (promonadOfIOO J)) ∧
        Ψ ⋙ Φ = 𝟭 J.B ∧
        klFunctor (promonadOfIOO J) ⋙ Φ = J.F := by
  let Φ : KlObj (promonadOfIOO J) ⥤ J.B :=
    { obj := fun x => J.F.obj x.obj
      map := fun f => f
      map_id := fun x => J.F.map_id x.obj
      map_comp := fun _ _ => rfl }
  have e : ∀ b : J.B, J.F.obj (J.objEquiv.symm b) = b := fun b => by
    rw [J.obj_eq, Equiv.apply_symm_apply]
  have e' : ∀ a : C, J.objEquiv.symm (J.F.obj a) = a := fun b => by
    rw [J.obj_eq, Equiv.symm_apply_apply]
  let Ψ : J.B ⥤ KlObj (promonadOfIOO J) :=
    { obj := fun b => ⟨J.objEquiv.symm b⟩
      map := fun {a b} f => (eqToHom (e a) ≫ f ≫ eqToHom (e b).symm :
        J.F.obj (J.objEquiv.symm a) ⟶ J.F.obj (J.objEquiv.symm b))
      map_id := fun b => by
        change _ = J.F.map (𝟙 _)
        simp
      map_comp := fun f g => by
        change _ = (_ ≫ _ : J.F.obj _ ⟶ J.F.obj _)
        simp }
  have hf : ∀ {x y : KlObj (promonadOfIOO J)} (h : x = y),
      Φ.map (eqToHom h) = eqToHom (congrArg Φ.obj h) := fun h => eqToHom_map Φ h
  have inj : ∀ {x y : KlObj (promonadOfIOO J)} (f g : x ⟶ y), Φ.map f = Φ.map g → f = g :=
    fun f g h => h
  have hΨ : ∀ {a b : J.B} (f : a ⟶ b),
      Φ.map (Ψ.map f) = eqToHom (e a) ≫ f ≫ eqToHom (e b).symm := fun f => rfl
  refine ⟨Φ, Ψ, ?_, ?_, ?_⟩
  · refine CategoryTheory.Functor.ext (fun x => congrArg KlObj.mk (e' x.obj)) ?_
    intro x y f
    apply inj
    rw [Φ.map_comp, Φ.map_comp, hf, hf]
    exact hΨ (Φ.map f)
  · refine CategoryTheory.Functor.ext e ?_
    intro x y f
    exact hΨ f
  · rfl

theorem part2 (C : Type) [SmallCategory C] (P : Promonad C) :
    ∃ (Φ : KlObj P.op ⥤ (KlObj P)ᵒᵖ) (Ψ : (KlObj P)ᵒᵖ ⥤ KlObj P.op),
        Φ ⋙ Ψ = 𝟭 (KlObj P.op) ∧
        Ψ ⋙ Φ = 𝟭 (KlObj P)ᵒᵖ := by
  let Φ : KlObj P.op ⥤ (KlObj P)ᵒᵖ :=
    { obj := fun x => Opposite.op ⟨x.obj.unop⟩
      map := fun {x y} f => Quiver.Hom.op (X := (⟨y.obj.unop⟩ : KlObj P)) (Y := ⟨x.obj.unop⟩) f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let Ψ : (KlObj P)ᵒᵖ ⥤ KlObj P.op :=
    { obj := fun x => ⟨Opposite.op x.unop.obj⟩
      map := fun {x y} f => f.unop
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  exact ⟨Φ, Ψ, rfl, rfl⟩

theorem emHom_ext {C : Type} [SmallCategory C] {T : Monad C} {X Y : EMAlg T} (g h : X ⟶ Y)
    (e : EMHom.f g = EMHom.f h) : g = h := by
  have key : ∀ g h : EMHom X Y, g.f = h.f → g = h := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h
    cases h
    rfl
  exact key g h e

theorem surj_aux {C : Type} [SmallCategory C] (T : Monad C) {a b : C} (g : T.obj a ⟶ T.obj b)
    (hg : T.μ.app a ≫ g = T.map g ≫ T.μ.app b) :
    T.map (T.η.app a ≫ g) ≫ T.μ.app b = g := by
  have h2 := T.right_unit a
  dsimp at h2
  have h3 : T.map (T.η.app a ≫ g) = T.map (T.η.app a) ≫ T.map g := T.map_comp _ _
  rw [h3, Category.assoc, ← hg, ← Category.assoc, h2]
  exact Category.id_comp g

theorem part3 (C : Type) [SmallCategory C] (T : Monad C) (x y : KlObj (promonadOfMonad T)) :
    Function.Bijective (fun f : x ⟶ y => (kleisliToEM T).map f) := by
  have key : ∀ f : x.obj ⟶ T.obj y.obj,
      T.η.app x.obj ≫ T.map f ≫ T.μ.app y.obj = f := by
    intro f
    have h := T.η.naturality f
    have h2 := T.left_unit y.obj
    dsimp at h h2
    rw [← Category.assoc, ← h, Category.assoc, h2, Category.comp_id]
  constructor
  · intro f g h
    have h' : T.map (X := x.obj) (Y := T.obj y.obj) f ≫ T.μ.app y.obj =
      T.map (X := x.obj) (Y := T.obj y.obj) g ≫ T.μ.app y.obj := congrArg EMHom.f h
    have h1 := key f
    rw [h'] at h1
    exact h1.symm.trans (key g)
  · intro g
    obtain ⟨g, hg⟩ := g
    exact ⟨(T.η.app x.obj ≫ g : x.obj ⟶ T.obj y.obj), emHom_ext _ _ (surj_aux T g hg)⟩

theorem part4 (C D : Type) [SmallCategory C] [SmallCategory D]
        (F : C ⥤ D) (U : D ⥤ C) (adj : F ⊣ U) :
      ∃ (L : KlObj (promonadOfMonad adj.toMonad) ⥤ D)
        (R : D ⥤ EMAlg adj.toMonad),
        klFunctor (promonadOfMonad adj.toMonad) ⋙ L = F ∧
        R ⋙ emForget adj.toMonad = U ∧
        L ⋙ R = kleisliToEM adj.toMonad ∧
        (∀ (L' : KlObj (promonadOfMonad adj.toMonad) ⥤ D)
           (hobj : ∀ a : C, L'.obj ⟨a⟩ = F.obj a),
           (∀ {a b : C} (f : a ⟶ U.obj (F.obj b)),
             adj.unit.app a ≫ U.map (eqToHom (hobj a).symm ≫
               L'.map (X := (⟨a⟩ : KlObj (promonadOfMonad adj.toMonad)))
                      (Y := (⟨b⟩ : KlObj (promonadOfMonad adj.toMonad))) f ≫
               eqToHom (hobj b)) = f) →
           L' = L) := by
  let L : KlObj (promonadOfMonad adj.toMonad) ⥤ D :=
    { obj := fun x => F.obj x.obj
      map := fun {x y} f =>
        F.map (X := x.obj) (Y := U.obj (F.obj y.obj)) f ≫ adj.counit.app (F.obj y.obj)
      map_id := fun x => by
        change F.map (𝟙 x.obj ≫ adj.unit.app x.obj) ≫ _ = _
        simp
      map_comp := fun {x y z} f g => by
        let f' : x.obj ⟶ U.obj (F.obj y.obj) := f
        let g' : y.obj ⟶ U.obj (F.obj z.obj) := g
        change F.map (f' ≫ U.map (F.map g') ≫ U.map (adj.counit.app (F.obj z.obj))) ≫ _ =
          (F.map f' ≫ _) ≫ F.map g' ≫ _
        simp }
  have nat : ∀ {d e : D} (g : d ⟶ e), U.map (adj.counit.app d) ≫ U.map g =
      U.map (F.map (U.map g)) ≫ U.map (adj.counit.app e) := fun {d e} g =>
    (U.map_comp _ _).symm.trans
      ((congrArg (fun k => U.map k) (adj.counit_naturality g).symm).trans (U.map_comp _ _))
  let R : D ⥤ EMAlg adj.toMonad :=
    { obj := fun d => ⟨U.obj d, U.map (adj.counit.app d), adj.right_triangle_components d,
        nat (adj.counit.app d)⟩
      map := fun {d e} g => ⟨U.map g, nat g⟩
      map_id := fun d => emHom_ext _ _ (U.map_id d)
      map_comp := fun f g => emHom_ext _ _ (U.map_comp f g) }
  refine ⟨L, R, ?_, rfl, ?_, ?_⟩
  · refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro a b f
    have h : F.map (f ≫ adj.unit.app b) ≫ adj.counit.app (F.obj b) = F.map f := by simp
    exact h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro x y f
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    apply emHom_ext
    exact U.map_comp _ _
  · intro L' hobj h
    refine CategoryTheory.Functor.ext (fun x => hobj x.obj) ?_
    intro x y f
    have h1 := h (a := x.obj) (b := y.obj) f
    have h2 : eqToHom (hobj x.obj).symm ≫ L'.map f ≫ eqToHom (hobj y.obj) = L.map f := by
      apply (adj.homEquiv _ _).injective
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
      refine h1.trans ?_
      have h3 : ∀ k : x.obj ⟶ U.obj (F.obj y.obj), k = adj.unit.app x.obj ≫
          U.map (F.map k ≫ adj.counit.app (F.obj y.obj)) := fun k => by simp
      exact h3 f
    rw [← h2]
    simp

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_385497.main := by
  exact ⟨OMA_Helpers.part1a, OMA_Helpers.part1b, OMA_Helpers.part2, OMA_Helpers.part3,
    OMA_Helpers.part4⟩
