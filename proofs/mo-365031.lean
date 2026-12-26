import OMAStatements.S_mo_365031

open CategoryTheory Limits

abbrev I1 : Cat.{0, 0} := Cat.of (Fin 1)
abbrev I2 : Cat.{0, 0} := Cat.of (Fin 2)
abbrev I3 : Cat.{0, 0} := Cat.of (Fin 3)

def h01 : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/- points and arrows as functors -/
def pt {X : Cat.{0, 0}} (x : X) : I1 ⟶ X := ((Functor.const (Fin 1)).obj x).toCatHom
def ar {X : Cat.{0, 0}} {x y : X} (f : x ⟶ y) : I2 ⟶ X := (ComposableArrows.mk₁ f).toCatHom
def bang : I2 ⟶ I1 := ((Functor.const (Fin 2)).obj (0 : Fin 1)).toCatHom
def p (i : Fin 2) : I1 ⟶ I2 := pt (X := I2) i

lemma to1 {X : Cat.{0, 0}} (u v : X ⟶ I1) : u = v := by
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.ext (fun a => Subsingleton.elim (α := Fin 1) _ _) (fun a b f => ?_)
  exact Subsingleton.elim (α := ULift (PLift _)) _ _

lemma pt_obj {X : Cat.{0, 0}} (u : I1 ⟶ X) : pt (u.toFunctor.obj (0 : Fin 1)) = u := by
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.ext (fun a => ?_) (fun a b f => ?_)
  · obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl
  · obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : b = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : f = 𝟙 _ := Subsingleton.elim (α := ULift (PLift _)) _ _
    erw [u.toFunctor.map_id]
    simp [pt]
    rfl

lemma pt_inj {X : Cat.{0, 0}} {x y : X} (h : pt x = pt y) : x = y :=
  congrArg (fun u : I1 ⟶ X => u.toFunctor.obj (0 : Fin 1)) h

lemma pt_comp {X Y : Cat.{0, 0}} (x : X) (h : X ⟶ Y) : pt x ≫ h = pt (h.toFunctor.obj x) :=
  (pt_obj (pt x ≫ h)).symm

def arrOf {X : Cat.{0, 0}} (u : I2 ⟶ X) : Arrow X := Arrow.mk (u.toFunctor.map h01)

lemma arr_inj {X : Cat.{0, 0}} {u v : I2 ⟶ X} (h : arrOf u = arrOf v) : u = v := by
  apply Cat.Hom.ext
  have hl : u.toFunctor.obj (0 : Fin 2) = v.toFunctor.obj (0 : Fin 2) := congrArg Comma.left h
  have hr : u.toFunctor.obj (1 : Fin 2) = v.toFunctor.obj (1 : Fin 2) := congrArg Comma.right h
  have hm : u.toFunctor.map h01 = eqToHom hl ≫ v.toFunctor.map h01 ≫ eqToHom hr.symm :=
    (Arrow.mk_eq_mk_iff _ _).1 h |>.2.2
  exact ComposableArrows.ext₁ (F := u.toFunctor) (G := v.toFunctor) hl hr hm

lemma arr_ar {X : Cat.{0, 0}} {x y : X} (f : x ⟶ y) : arrOf (ar f) = Arrow.mk f := rfl

lemma ar_inj {X : Cat.{0, 0}} {x y : X} {f g : x ⟶ y} (h : ar f = ar g) : f = g :=
  Arrow.mk_injective x y (congrArg arrOf h)

lemma ar_arr {X : Cat.{0, 0}} (u : I2 ⟶ X) : ar (u.toFunctor.map h01) = u :=
  arr_inj rfl

lemma ar_comp {X Y : Cat.{0, 0}} {x y : X} (f : x ⟶ y) (h : X ⟶ Y) :
    ar f ≫ h = ar (h.toFunctor.map f) :=
  arr_inj rfl

lemma p_ar {X : Cat.{0, 0}} (u : I2 ⟶ X) (i : Fin 2) : p i ≫ u = pt (u.toFunctor.obj i) :=
  pt_comp (X := I2) i u

lemma ar_id {X : Cat.{0, 0}} (x : X) : ar (𝟙 x) = bang ≫ pt x := by
  apply arr_inj
  rfl

/- functors out of the arrow are determined by their values on objects when the target is thin -/
def Thin (X : Cat.{0, 0}) : Prop := ∀ u v : I2 ⟶ X, p 0 ≫ u = p 0 ≫ v → p 1 ≫ u = p 1 ≫ v → u = v

lemma Thin.hom {X : Cat.{0, 0}} (hX : Thin X) {x y : X} (f g : x ⟶ y) : f = g := by
  refine ar_inj (hX _ _ ?_ ?_) <;> rw [p_ar, p_ar] <;> rfl

lemma thin_fin (n : ℕ) : Thin (Cat.of (Fin n)) := by
  intro u v h0 h1
  rw [p_ar, p_ar] at h0 h1
  apply arr_inj
  refine (Arrow.mk_eq_mk_iff _ _).2 ⟨pt_inj h0, pt_inj h1, ?_⟩
  exact Subsingleton.elim (α := ULift (PLift _)) _ _

lemma fin2_end (u : I2 ⟶ I2) (h0 : u.toFunctor.obj (0 : Fin 2) = (0 : Fin 2))
    (h1 : u.toFunctor.obj (1 : Fin 2) = (1 : Fin 2)) : u = 𝟙 I2 := by
  refine thin_fin 2 u (𝟙 I2) ?_ ?_
  · rw [p_ar, p_ar]; exact congrArg (pt (X := I2)) h0
  · rw [p_ar, p_ar]; exact congrArg (pt (X := I2)) h1

/- separators -/
def Sepr (S : Cat.{0, 0}) : Prop :=
  ∀ (C D : Cat.{0, 0}) (a b : C ⟶ D), (∀ h : S ⟶ C, h ≫ a = h ≫ b) → a = b

lemma sepr_two : Sepr I2 := by
  intro C D a b h
  have key : ∀ {x y : C} (f : x ⟶ y),
      Arrow.mk (a.toFunctor.map f) = Arrow.mk (b.toFunctor.map f) := by
    intro x y f
    have := h (ar f)
    rw [ar_comp, ar_comp] at this
    exact congrArg arrOf this
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.ext (fun x => congrArg Comma.left (key (𝟙 x))) (fun x y f => ?_)
  obtain ⟨_, _, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 (key f)
  exact e

lemma sepr_retract {S : Cat.{0, 0}} (hS : Sepr S) : ∃ (i : I2 ⟶ S) (r : S ⟶ I2), i ≫ r = 𝟙 I2 := by
  let W : Cat.{0, 0} := Cat.of WalkingParallelPair
  let a : I2 ⟶ W := ar (X := W) WalkingParallelPairHom.left
  let b : I2 ⟶ W := ar (X := W) WalkingParallelPairHom.right
  have hab : a ≠ b := fun h => by
    have := ar_inj (X := W) h
    cases this
  have : ∃ h : S ⟶ I2, h ≫ a ≠ h ≫ b := by
    by_contra hc
    push Not at hc
    exact hab (hS _ _ a b hc)
  obtain ⟨h, hh⟩ := this
  have : ∃ (x y : S) (f : x ⟶ y), h.toFunctor.obj x = (0 : Fin 2) ∧ h.toFunctor.obj y = (1 : Fin 2) := by
    by_contra hc
    apply hh
    have hconst : ∀ {x y : S} (f : x ⟶ y), h.toFunctor.obj x = h.toFunctor.obj y := by
      intro x y f
      have gen : ∀ i j : Fin 2, i ≤ j → ¬ (i = 0 ∧ j = 1) → i = j := by decide
      exact gen _ _ (leOfHom (h.toFunctor.map f)) (fun hh' => hc ⟨x, y, f, hh'.1, hh'.2⟩)
    apply Cat.Hom.ext
    have obj_eq : ∀ x : S, a.toFunctor.obj (h.toFunctor.obj x) = b.toFunctor.obj (h.toFunctor.obj x) := by
      intro x
      have : ∀ i : Fin 2, a.toFunctor.obj i = b.toFunctor.obj i := by
        intro i
        fin_cases i <;> rfl
      exact this _
    refine CategoryTheory.Functor.ext obj_eq (fun x y f => ?_)
    have gen : ∀ (i j : Fin 2) (g : i ⟶ j), i = j → ∀ (e1 : a.toFunctor.obj i = b.toFunctor.obj i)
        (e2 : b.toFunctor.obj j = a.toFunctor.obj j),
        a.toFunctor.map g = eqToHom e1 ≫ b.toFunctor.map g ≫ eqToHom e2 := by
      intro i j g hij e1 e2
      subst hij
      obtain rfl : g = 𝟙 _ := Subsingleton.elim (α := ULift (PLift _)) _ _
      erw [a.toFunctor.map_id, b.toFunctor.map_id]
      simp
    exact gen _ _ (h.toFunctor.map f) (hconst f) (obj_eq x) (obj_eq y).symm
  obtain ⟨x, y, f, hx, hy⟩ := this
  refine ⟨ar f, h, ?_⟩
  rw [ar_comp]
  apply fin2_end
  · exact hx
  · exact hy

lemma retract_two (X : Cat.{0, 0}) (a : I2 ⟶ X) (b : X ⟶ I2) (hab : a ≫ b = 𝟙 I2)
    (c : X ⟶ I2) (d : I2 ⟶ X) (hcd : c ≫ d = 𝟙 X) : Nonempty (I2 ≅ X) := by
  have ainj : ∀ i : Fin 2, b.toFunctor.obj (a.toFunctor.obj i) = i := fun i =>
    congrArg (fun u : I2 ⟶ I2 => u.toFunctor.obj i) hab
  have cinj : ∀ x : X, d.toFunctor.obj (c.toFunctor.obj x) = x := fun x =>
    congrArg (fun u : X ⟶ X => u.toFunctor.obj x) hcd
  have hac : a ≫ c = 𝟙 I2 := by
    let k : Fin 2 → Fin 2 := fun i => c.toFunctor.obj (a.toFunctor.obj i)
    have kinj : Function.Injective k := by
      intro i j hij
      have h1 : a.toFunctor.obj i = a.toFunctor.obj j := by
        rw [← cinj (a.toFunctor.obj i), ← cinj (a.toFunctor.obj j)]
        exact congrArg d.toFunctor.obj hij
      rw [← ainj i, ← ainj j, h1]
    have kmono : k 0 ≤ k 1 := leOfHom ((a ≫ c).toFunctor.map h01)
    have kne : k 0 ≠ k 1 := fun h => absurd (kinj h) (by decide)
    have : k 0 = 0 ∧ k 1 = 1 := by omega
    exact fin2_end _ this.1 this.2
  refine ⟨⟨a, c, hac, ?_⟩⟩
  have h2 : (c ≫ a) ≫ c = c := by rw [Category.assoc, hac, Category.comp_id]
  have h3 := congrArg (· ≫ d) h2
  simp only [Category.assoc, hcd, Category.comp_id] at h3
  exact h3

/- a functor which is bijective on objects and fully faithful is an isomorphism of categories -/
lemma isIso_of {C D : Cat.{0, 0}} (f : C ⟶ D) (hb : Function.Bijective f.toFunctor.obj)
    [f.toFunctor.Full] [f.toFunctor.Faithful] : IsIso f := by
  let F : C ⥤ D := f.toFunctor
  have : F.Full := inferInstanceAs f.toFunctor.Full
  have : F.Faithful := inferInstanceAs f.toFunctor.Faithful
  let E := Equiv.ofBijective F.obj hb
  have hE : ∀ y, F.obj (E.symm y) = y := fun y => E.apply_symm_apply y
  have hE' : ∀ x, E.symm (F.obj x) = x := fun x => E.symm_apply_apply x
  let G : D ⥤ C :=
    { obj := E.symm
      map := fun {x y} g => F.preimage (eqToHom (hE x) ≫ g ≫ eqToHom (hE y).symm)
      map_id := fun x => F.map_injective (by simp)
      map_comp := fun g g' => F.map_injective (by simp) }
  refine ⟨⟨G.toCatHom, ?_, ?_⟩⟩
  · apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext hE' (fun x y g => F.map_injective ?_)
    show F.map (F.preimage _) = F.map (eqToHom _ ≫ g ≫ eqToHom _)
    simp [eqToHom_map]
    rfl
  · apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext hE (fun x y g => ?_)
    show F.map (F.preimage _) = _
    simp

/- the rigidity of the identity -/
lemma aut_id (η : 𝟭 Cat.{0, 0} ≅ 𝟭 Cat.{0, 0}) : η = Iso.refl _ := by
  have nat : ∀ {X Y : Cat.{0, 0}} (u : X ⟶ Y), u ≫ η.hom.app Y = η.hom.app X ≫ u :=
    fun u => η.hom.naturality u
  have h1 : η.hom.app I1 = 𝟙 I1 := to1 _ _
  have hpt : ∀ (X : Cat.{0, 0}) (c : I1 ⟶ X), c ≫ η.hom.app X = c := by
    intro X c
    have := nat c
    rw [h1] at this
    exact this.trans (Category.id_comp c)
  have h2 : η.hom.app I2 = 𝟙 I2 := by
    refine thin_fin 2 (η.hom.app I2) (𝟙 I2) ?_ ?_
    · exact (hpt I2 (p 0)).trans (Category.comp_id (p 0)).symm
    · exact (hpt I2 (p 1)).trans (Category.comp_id (p 1)).symm
  have har : ∀ (X : Cat.{0, 0}) (u : I2 ⟶ X), u ≫ η.hom.app X = u := by
    intro X u
    have := nat u
    rw [h2] at this
    exact this.trans (Category.id_comp u)
  apply Iso.ext
  apply NatTrans.ext
  funext X
  exact sepr_two X X (η.hom.app X) (𝟙 X) (fun h => (har X h).trans (Category.comp_id h).symm)

/- autoequivalences preserving the oriented arrow -/
lemma oriented (e : Cat.{0, 0} ≌ Cat.{0, 0}) (t : I1 ≅ e.functor.obj I1)
    (s : I2 ≅ e.functor.obj I2) (hs : ∀ i, p i ≫ s.hom = t.hom ≫ e.functor.map (p i)) :
    Nonempty (𝟭 Cat.{0, 0} ≅ e.functor) := by
  let F := e.functor
  let o : ∀ {X : Cat.{0, 0}}, X → F.obj X := fun x => (t.hom ≫ F.map (pt x)).toFunctor.obj (0 : Fin 1)
  have po : ∀ {X : Cat.{0, 0}} (x : X), pt (o x) = t.hom ≫ F.map (pt x) := fun x => pt_obj _
  let A : ∀ {X : Cat.{0, 0}} {x y : X}, (x ⟶ y) → (I2 ⟶ F.obj X) := fun f => s.hom ≫ F.map (ar f)
  have Ap : ∀ {X : Cat.{0, 0}} {x y : X} (f : x ⟶ y) (i : Fin 2) (z : X), p i ≫ ar f = pt z →
      (A f).toFunctor.obj i = o z := by
    intro X x y f i z hz
    apply pt_inj
    rw [po, ← p_ar]
    show p i ≫ s.hom ≫ F.map (ar f) = _
    rw [← Category.assoc, hs, Category.assoc, ← F.map_comp, hz]
  have A0 : ∀ {X : Cat.{0, 0}} {x y : X} (f : x ⟶ y), (A f).toFunctor.obj (0 : Fin 2) = o x :=
    fun f => Ap f 0 _ ((p_ar (ar f) 0).trans rfl)
  have A1 : ∀ {X : Cat.{0, 0}} {x y : X} (f : x ⟶ y), (A f).toFunctor.obj (1 : Fin 2) = o y :=
    fun f => Ap f 1 _ ((p_ar (ar f) 1).trans rfl)
  let m : ∀ {X : Cat.{0, 0}} {x y : X}, (x ⟶ y) → (o x ⟶ o y) := fun f =>
    eqToHom (A0 f).symm ≫ (A f).toFunctor.map h01 ≫ eqToHom (A1 f)
  have mA : ∀ {X : Cat.{0, 0}} {x y : X} (f : x ⟶ y), Arrow.mk (m f) = arrOf (A f) := by
    intro X x y f
    exact (Arrow.mk_eq_mk_iff _ _).2 ⟨(A0 f).symm, (A1 f).symm, rfl⟩
  have am : ∀ {X : Cat.{0, 0}} {x y : X} (f : x ⟶ y), ar (m f) = A f :=
    fun f => arr_inj (mA f)
  have mid : ∀ {X : Cat.{0, 0}} (x : X), m (𝟙 x) = 𝟙 (o x) := by
    intro X x
    apply ar_inj
    rw [am]
    show s.hom ≫ F.map (ar (𝟙 x)) = ar (𝟙 (o x))
    rw [ar_id, ar_id, po, F.map_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    have : (s.hom ≫ F.map bang) ≫ t.inv = bang ≫ t.hom ≫ t.inv := to1 _ _
    exact (cancel_mono t.inv).1 (this.trans (Category.assoc _ _ _).symm)
  have thinF : Thin (F.obj I3) := by
    intro u v h0 h1
    obtain ⟨u', hu⟩ := F.map_surjective (s.inv ≫ u)
    obtain ⟨v', hv⟩ := F.map_surjective (s.inv ≫ v)
    have hu' : u = s.hom ≫ F.map u' := by rw [hu, s.hom_inv_id_assoc]
    have hv' : v = s.hom ≫ F.map v' := by rw [hv, s.hom_inv_id_assoc]
    have key : ∀ i, p i ≫ u = p i ≫ v → p i ≫ u' = p i ≫ v' := by
      intro i h
      apply F.map_injective
      apply (cancel_epi t.hom).1
      rw [hu', hv', ← Category.assoc, ← Category.assoc, hs, Category.assoc, Category.assoc,
        ← F.map_comp, ← F.map_comp] at h
      exact h
    rw [hu', hv', thin_fin 3 u' v' (key 0 h0) (key 1 h1)]
  have mcomp : ∀ {X : Cat.{0, 0}} {x y z : X} (f : x ⟶ y) (g : y ⟶ z), m (f ≫ g) = m f ≫ m g := by
    intro X x y z f g
    let σ : I3 ⟶ X := (ComposableArrows.mk₂ f g).toCatHom
    let v0 : Fin 3 := 0
    let v1 : Fin 3 := 1
    let v2 : Fin 3 := 2
    let a : v0 ⟶ v1 := homOfLE (show (0 : Fin 3) ≤ 1 by decide)
    let b : v1 ⟶ v2 := homOfLE (show (1 : Fin 3) ≤ 2 by decide)
    let c : v0 ⟶ v2 := homOfLE (show (0 : Fin 3) ≤ 2 by decide)
    have ea : σ.toFunctor.map a = f := by
      have : σ.toFunctor.map a = f := rfl
      exact this
    have eb : σ.toFunctor.map b = g := rfl
    have ec : σ.toFunctor.map c = f ≫ g := rfl
    have push : ∀ {i j : I3} (k : i ⟶ j),
        Arrow.mk (m (σ.toFunctor.map k)) = Arrow.mk ((F.map σ).toFunctor.map (m k)) := by
      intro i j k
      have : A (σ.toFunctor.map k) = A k ≫ F.map σ := by
        show s.hom ≫ F.map (ar (σ.toFunctor.map k)) = (s.hom ≫ F.map (ar k)) ≫ F.map σ
        rw [Category.assoc, ← F.map_comp, ar_comp]
      rw [← arr_ar (m (σ.toFunctor.map k)), ← arr_ar ((F.map σ).toFunctor.map (m k)),
        ← ar_comp, am, am, this]
    have hc : m a ≫ m b = m c := thinF.hom _ _
    have key : ∀ {x y z : F.obj X} {x' y' z' : F.obj X} (f : x ⟶ y) (g : y ⟶ z) (h : x ⟶ z)
        (f' : x' ⟶ y') (g' : y' ⟶ z') (h' : x' ⟶ z'), Arrow.mk f = Arrow.mk f' →
        Arrow.mk g = Arrow.mk g' → Arrow.mk h = Arrow.mk h' → f' ≫ g' = h' → f ≫ g = h := by
      intro x y z x' y' z' f g h f' g' h' e1 e2 e3 hcomp
      obtain ⟨rfl, rfl, e1⟩ := (Arrow.mk_eq_mk_iff _ _).1 e1
      obtain ⟨_, rfl, e2⟩ := (Arrow.mk_eq_mk_iff _ _).1 e2
      obtain ⟨_, _, e3⟩ := (Arrow.mk_eq_mk_iff _ _).1 e3
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at e1 e2 e3
      rw [e1, e2, e3, hcomp]
    refine (key (m f) (m g) (m (f ≫ g)) _ _ _ (push a) (push b) (push c) ?_).symm
    rw [← Functor.map_comp, hc]
  let φ : ∀ X : Cat.{0, 0}, X ⟶ F.obj X := fun X =>
    ({ obj := o, map := m, map_id := mid, map_comp := mcomp } : X ⥤ F.obj X).toCatHom
  have φiso : ∀ X, IsIso (φ X) := by
    intro X
    have : (φ X).toFunctor.Faithful := ⟨fun {x y f g} h => by
      have h' : ar (m f) = ar (m g) := congrArg ar h
      rw [am, am] at h'
      exact ar_inj (F.map_injective ((cancel_epi s.hom).1 h'))⟩
    have : (φ X).toFunctor.Full := ⟨fun {x y} g => by
      obtain ⟨u, hu⟩ := F.map_surjective (s.inv ≫ ar (X := F.obj X) (x := o x) (y := o y) g)
      have hu' : ar (X := F.obj X) (x := o x) (y := o y) g = s.hom ≫ F.map u := by
        rw [hu, s.hom_inv_id_assoc]
      have key : ∀ (i : Fin 2) (z : X), p i ≫ ar (X := F.obj X) (x := o x) (y := o y) g = pt (o z) →
          u.toFunctor.obj i = z := by
        intro i z h
        apply pt_inj
        rw [← p_ar]
        apply F.map_injective
        apply (cancel_epi t.hom).1
        rw [F.map_comp, ← Category.assoc, ← hs, Category.assoc, ← hu', ← po]
        exact h
      have k0 : u.toFunctor.obj (0 : Fin 2) = x := key 0 x ((p_ar _ 0).trans rfl)
      have k1 : u.toFunctor.obj (1 : Fin 2) = y := key 1 y ((p_ar _ 1).trans rfl)
      refine ⟨eqToHom k0.symm ≫ u.toFunctor.map h01 ≫ eqToHom k1, ?_⟩
      apply ar_inj
      show ar (m _) = ar g
      rw [am]
      have : ar (X := X) (eqToHom k0.symm ≫ u.toFunctor.map h01 ≫ eqToHom k1) = u := by
        apply arr_inj
        exact (Arrow.mk_eq_mk_iff _ _).2 ⟨k0.symm, k1.symm, rfl⟩
      show s.hom ≫ F.map _ = _
      rw [this]
      exact hu'.symm⟩
    refine isIso_of (φ X) ⟨?_, ?_⟩
    · intro x y h
      have h' : pt (o x) = pt (o y) := congrArg pt h
      rw [po, po] at h'
      exact pt_inj (F.map_injective ((cancel_epi t.hom).1 h'))
    · intro z
      obtain ⟨u, hu⟩ := F.map_surjective (t.inv ≫ pt (X := F.obj X) z)
      refine ⟨u.toFunctor.obj (0 : Fin 1), ?_⟩
      apply pt_inj (X := F.obj X)
      show pt (o _) = pt z
      rw [po, pt_obj, hu, t.hom_inv_id_assoc]
  have nat : ∀ {X Y : Cat.{0, 0}} (h : X ⟶ Y), h ≫ φ Y = φ X ≫ F.map h := by
    intro X Y h
    have ob : ∀ x : X, o (h.toFunctor.obj x) = (F.map h).toFunctor.obj (o x) := by
      intro x
      apply pt_inj
      rw [po, ← pt_comp, ← pt_comp, po, F.map_comp, Category.assoc]
    have mp : ∀ {x y : X} (f : x ⟶ y),
        Arrow.mk (m (h.toFunctor.map f)) = Arrow.mk ((F.map h).toFunctor.map (m f)) := by
      intro x y f
      have : A (h.toFunctor.map f) = A f ≫ F.map h := by
        show s.hom ≫ F.map (ar (h.toFunctor.map f)) = (s.hom ≫ F.map (ar f)) ≫ F.map h
        rw [Category.assoc, ← F.map_comp, ar_comp]
      rw [← arr_ar (m (h.toFunctor.map f)), ← arr_ar ((F.map h).toFunctor.map (m f)),
        ← ar_comp, am, am, this]
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext ob (fun x y f => ?_)
    obtain ⟨_, _, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 (mp f)
    exact e
  exact ⟨NatIso.ofComponents (fun X => @asIso _ _ _ _ (φ X) (φiso X)) (fun h => nat h)⟩

/- the opposite of the arrow and of the point -/
def k1 : I1 ⟶ Cat.opFunctor.{0, 0}.obj I1 :=
  pt (X := Cat.of (Fin 1)ᵒᵖ) (Opposite.op (0 : Fin 1))

def k2 : I2 ⟶ Cat.opFunctor.{0, 0}.obj I2 :=
  ar (X := Cat.of (Fin 2)ᵒᵖ) (x := Opposite.op (1 : Fin 2)) (y := Opposite.op (0 : Fin 2)) h01.op

lemma k2_obj (i : Fin 2) : k2.toFunctor.obj i = Opposite.op (Fin.rev i) := by
  fin_cases i <;> rfl

instance : IsIso k1 := by
  have : k1.toFunctor.Faithful := ⟨fun _ => Subsingleton.elim (α := ULift (PLift _)) _ _⟩
  have : k1.toFunctor.Full := ⟨fun {x y} _ => by
    obtain rfl : x = y := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨𝟙 _, Quiver.Hom.unop_inj (Subsingleton.elim (α := ULift (PLift _)) _ _)⟩⟩
  refine isIso_of k1 ⟨fun x y _ => Subsingleton.elim (α := Fin 1) _ _, fun z => ⟨(0 : Fin 1), ?_⟩⟩
  exact congrArg Opposite.op (Subsingleton.elim (α := Fin 1) _ _)

instance : IsIso k2 := by
  have : k2.toFunctor.Faithful := ⟨fun _ => Subsingleton.elim (α := ULift (PLift _)) _ _⟩
  have : k2.toFunctor.Full := ⟨fun {x y} g => by
    have g' : (Opposite.op (Fin.rev (show Fin 2 from x)) : (Fin 2)ᵒᵖ) ⟶
        Opposite.op (Fin.rev (show Fin 2 from y)) :=
      eqToHom (C := (Fin 2)ᵒᵖ) (k2_obj x).symm ≫ g ≫ eqToHom (C := (Fin 2)ᵒᵖ) (k2_obj y)
    have key : ∀ a b : Fin 2, ((Opposite.op (Fin.rev a) : (Fin 2)ᵒᵖ) ⟶ Opposite.op (Fin.rev b)) →
        a ≤ b := fun a b w => Fin.rev_le_rev.1 (leOfHom w.unop)
    have hxy := key _ _ g'
    exact ⟨(homOfLE hxy : (show Fin 2 from x) ⟶ (show Fin 2 from y)), Quiver.Hom.unop_inj (Subsingleton.elim (α := ULift (PLift _)) _ _)⟩⟩
  refine isIso_of k2 ⟨fun x y h => ?_, fun z => ⟨Fin.rev z.unop, ?_⟩⟩
  · have h' := (k2_obj x).symm.trans (h.trans (k2_obj y))
    exact Fin.rev_injective (Opposite.op_injective h')
  · erw [k2_obj, Fin.rev_rev]
    rfl

lemma k_rel (i : Fin 2) : p i ≫ k2 = k1 ≫ Cat.opFunctor.{0, 0}.map (p (Fin.rev i)) := by
  rw [p_ar, k2_obj]
  exact ((pt_comp (X := Cat.of (Fin 1)ᵒᵖ) (Opposite.op (0 : Fin 1))
    (Cat.opFunctor.{0, 0}.map (p (Fin.rev i)))).trans rfl).symm

lemma opeq : (Cat.opFunctor.{0, 0}).IsEquivalence :=
  inferInstanceAs (Cat.opEquivalence.{0, 0}).functor.IsEquivalence

lemma op_ne : IsEmpty (Cat.opFunctor.{0, 0} ≅ 𝟭 Cat.{0, 0}) := by
  refine ⟨fun η => ?_⟩
  have key : ∀ i : Fin 2, (η.hom.app I2).toFunctor.obj (Opposite.op i) = i := by
    intro i
    have h := η.hom.naturality (p i)
    exact congrArg (fun u : Cat.opFunctor.{0, 0}.obj I1 ⟶ I2 =>
      u.toFunctor.obj (Opposite.op (0 : Fin 1))) h
  have h := (η.hom.app I2).toFunctor.map
    (show (Opposite.op (1 : Fin 2) : (Fin 2)ᵒᵖ) ⟶ Opposite.op (0 : Fin 2) from h01.op)
  have h' : (show Fin 2 from (η.hom.app I2).toFunctor.obj (Opposite.op (1 : Fin 2))) ≤
      (η.hom.app I2).toFunctor.obj (Opposite.op (0 : Fin 2)) := leOfHom h
  rw [key, key] at h'
  exact absurd h' (by decide)

lemma sepr_map (e : Cat.{0, 0} ≌ Cat.{0, 0}) {S : Cat.{0, 0}} (hS : Sepr S) :
    Sepr (e.functor.obj S) := by
  intro C D a b h
  apply e.inverse.map_injective
  refine hS _ _ _ _ (fun g => e.functor.map_injective ?_)
  have := h (e.functor.map g ≫ e.counit.app C)
  rw [Category.assoc, Category.assoc] at this
  rw [e.functor.map_comp, e.functor.map_comp, e.fun_inv_map, e.fun_inv_map,
    reassoc_of% this]

lemma classify (F : Cat.{0, 0} ⥤ Cat.{0, 0}) (hF : F.IsEquivalence) :
    Nonempty (F ≅ 𝟭 Cat.{0, 0}) ∨ Nonempty (F ≅ Cat.opFunctor.{0, 0}) := by
  let e : Cat.{0, 0} ≌ Cat.{0, 0} := F.asEquivalence
  change Nonempty (e.functor ≅ _) ∨ Nonempty (e.functor ≅ _)
  have T : IsTerminal I1 := IsTerminal.ofUniqueHom
    (fun X => ((Functor.const X).obj (0 : Fin 1)).toCatHom) (fun _ _ => to1 _ _)
  let t : I1 ≅ e.functor.obj I1 := T.uniqueUpToIso (IsTerminal.isTerminalObj e.functor I1 T)
  obtain ⟨a, b, hab⟩ := sepr_retract (sepr_map e sepr_two)
  obtain ⟨a', b', hab'⟩ := sepr_retract (sepr_map e.symm sepr_two)
  have hcd : (e.functor.map a' ≫ e.counit.app I2) ≫ (e.counitInv.app I2 ≫ e.functor.map b') =
      𝟙 (e.functor.obj I2) := by
    have h1 : e.counit.app I2 ≫ e.counitInv.app I2 = 𝟙 _ := e.counitIso.hom_inv_id_app I2
    rw [Category.assoc, reassoc_of% h1, ← e.functor.map_comp]
    erw [hab']
    exact e.functor.map_id _
  obtain ⟨s⟩ := retract_two (e.functor.obj I2) a b hab _ _ hcd
  have img : ∀ i : Fin 2, ∃ j : Fin 2, p i ≫ s.hom = t.hom ≫ e.functor.map (p j) := by
    intro i
    obtain ⟨u, hu⟩ := e.functor.map_surjective (t.inv ≫ p i ≫ s.hom)
    refine ⟨u.toFunctor.obj (0 : Fin 1), ?_⟩
    have : p (u.toFunctor.obj (0 : Fin 1)) = u := pt_obj (X := I2) u
    rw [this, hu, t.hom_inv_id_assoc]
  choose j hj using img
  have jinj : j 0 ≠ j 1 := by
    intro h
    have h' : p 0 ≫ s.hom = p 1 ≫ s.hom := by rw [hj, hj, h]
    have := pt_inj (X := I2) ((cancel_mono s.hom).1 h')
    exact absurd (show (0 : Fin 2) = 1 from this) (by decide)
  have cases2 : (j 0 = 0 ∧ j 1 = 1) ∨ (j 0 = 1 ∧ j 1 = 0) := by omega
  rcases cases2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    have hs : ∀ i, p i ≫ s.hom = t.hom ≫ e.functor.map (p i) := by
      intro i
      rw [hj]
      fin_cases i
      · show _ ≫ e.functor.map (p (j 0)) = _; rw [h0]; rfl
      · show _ ≫ e.functor.map (p (j 1)) = _; rw [h1]; rfl
    obtain ⟨w⟩ := oriented e t s hs
    exact ⟨w.symm⟩
  · right
    have hr : ∀ i, p (Fin.rev i) ≫ s.hom = t.hom ≫ e.functor.map (p i) := by
      intro i
      rw [hj]
      fin_cases i
      · show _ ≫ e.functor.map (p (j 1)) = _; rw [h1]; rfl
      · show _ ≫ e.functor.map (p (j 0)) = _; rw [h0]; rfl
    let e' : Cat.{0, 0} ≌ Cat.{0, 0} := e.trans Cat.opEquivalence.{0, 0}
    let t' : I1 ≅ e'.functor.obj I1 := asIso k1 ≪≫ Cat.opFunctor.{0, 0}.mapIso t
    let s' : I2 ≅ e'.functor.obj I2 := asIso k2 ≪≫ Cat.opFunctor.{0, 0}.mapIso s
    have hs : ∀ i, p i ≫ s'.hom = t'.hom ≫ e'.functor.map (p i) := by
      intro i
      show p i ≫ k2 ≫ Cat.opFunctor.map s.hom =
        (k1 ≫ Cat.opFunctor.map t.hom) ≫ Cat.opFunctor.map (e.functor.map (p i))
      rw [← Category.assoc, k_rel, Category.assoc, Category.assoc, ← Cat.opFunctor.map_comp,
        ← Cat.opFunctor.map_comp, hr]
    obtain ⟨w⟩ := oriented e' t' s' hs
    exact ⟨(Functor.rightUnitor e.functor).symm ≪≫
      Functor.isoWhiskerLeft e.functor Cat.opEquivalence.{0, 0}.unitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight w.symm Cat.opFunctor.{0, 0} ≪≫ Functor.leftUnitor _⟩

lemma rigid (F : Cat.{0, 0} ⥤ Cat.{0, 0}) (hF : F.IsEquivalence) (η : F ≅ F) : η = Iso.refl F := by
  let e : Cat.{0, 0} ≌ Cat.{0, 0} := F.asEquivalence
  change e.functor ≅ e.functor at η
  show η = Iso.refl e.functor
  have h := aut_id (e.unitIso ≪≫ Functor.isoWhiskerRight η e.inverse ≪≫ e.unitIso.symm)
  apply Iso.ext
  apply NatTrans.ext
  funext X
  apply e.inverse.map_injective
  have hX := congrArg (fun i : 𝟭 Cat.{0, 0} ≅ 𝟭 Cat.{0, 0} => i.hom.app X) h
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Iso.refl_hom, NatTrans.id_app] at hX
  have h2 := congrArg (fun m => e.unitInv.app X ≫ m ≫ e.unit.app X) hX
  have u1 : e.unitInv.app X ≫ e.unit.app X = 𝟙 _ := e.unitIso.inv_hom_id_app X
  have u2 : e.unitIso.inv.app X ≫ e.unit.app X = 𝟙 _ := u1
  have u3 : e.unitInv.app X ≫ e.unitIso.hom.app X = 𝟙 _ := u1
  simp only [Category.assoc, u2, Category.comp_id, Functor.id_obj] at h2
  rw [reassoc_of% u3] at h2
  simp only [Iso.refl_hom, NatTrans.id_app, e.inverse.map_id]
  refine h2.trans ?_
  erw [Category.id_comp]
  exact u1

theorem OMA.solution : type_of% @OMA.S_mo_365031.main :=
  ⟨opeq, op_ne, classify, rigid⟩
