import OMAStatements.S_mo_268167

/-!
# Proof of MathOverflow 268167: Exponentials of profunctors

We prove the exact necessary and sufficient characterization `StrongCond f` for an
exponentiable functor `f : B ⟶ A` between small categories to induce a strong double functor
`Π_f : Prof/B → Prof/A`, and exhibit an explicit counterexample (`Discrete ℕ ⟶ Discrete PUnit`)
showing that `Π_f` is not always strong.
-/

namespace Mo268167Proof

open CategoryTheory OMA.S_mo_268167
open Classical

/-! ### Section 1: Coend characterization of `IsComposite` -/

private abbrev deg {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3))) (x : ↑E.left) : Fin 3 :=
  (E.hom.toFunctor.obj x).2

private lemma deg_le_of_hom {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    {x y : ↑E.left} (u : x ⟶ y) : deg E x ≤ deg E y :=
  leOfHom (E.hom.toFunctor.map u).2

private lemma fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

private lemma catHom_ext {C D : Cat.{0, 0}} {F G : C ⟶ D}
    (hobj : ∀ x, F.toFunctor.obj x = G.toFunctor.obj x)
    (hmap : ∀ {x y} (u : x ⟶ y),
      F.toFunctor.map u = eqToHom (hobj x) ≫ G.toFunctor.map u ≫ eqToHom (hobj y).symm) :
    F = G :=
  Cat.Hom.ext (CategoryTheory.Functor.ext hobj (fun _ _ u => hmap u))

private lemma catHom_eq_obj {C D : Cat.{0, 0}} {F G : C ⟶ D} (h : F = G) (x : ↑C) :
    F.toFunctor.obj x = G.toFunctor.obj x := by
  subst h; rfl

private lemma catHom_eq_map {C D : Cat.{0, 0}} {F G : C ⟶ D} (h : F = G)
    {x y : ↑C} (u : x ⟶ y) :
    F.toFunctor.map u =
      eqToHom (catHom_eq_obj h x) ≫ G.toFunctor.map u ≫ eqToHom (catHom_eq_obj h y).symm := by
  subst h; simp

private lemma eqToHom_conj_cancel {C : Type*} [Category C] {a b c d : C}
    (h1 : a = b) (h2 : c = d) (f : b ⟶ c) :
    eqToHom h1.symm ≫ (eqToHom h1 ≫ f ≫ eqToHom h2) ≫ eqToHom h2.symm = f := by
  subst h1; subst h2; simp

private lemma eqToHom_conj_comp {C : Type*} [Category C] {a b c d e f' : C}
    (h1 : a = b) (h2 : c = d) (h3 : e = f') (u : b ⟶ c) (v : c ⟶ e) :
    eqToHom h1 ≫ (u ≫ v) ≫ eqToHom h3 =
      (eqToHom h1 ≫ u ≫ eqToHom h2) ≫ (eqToHom h2.symm ≫ v ≫ eqToHom h3) := by
  subst h1; subst h2; subst h3; simp

private lemma eqToHom_lr_eq {C : Type*} [Category C] {a b c d e f : C}
    (h1 : a = b) (h2 : b = c) (h3 : d = e) (h4 : e = f) (u : c ⟶ d) :
    eqToHom (h1.trans h2) ≫ u ≫ eqToHom (h3.trans h4) =
      eqToHom h1 ≫ (eqToHom h2 ≫ u ≫ eqToHom h3) ≫ eqToHom h4 := by
  subst h1; subst h2; subst h3; subst h4; simp

private lemma eqToHom_two_step {C : Type*} [Category C] {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : C}
    (ha1 : a₁ = a₂) (ha2 : a₂ = a₃) (hb1 : b₁ = b₂) (hb2 : b₂ = b₃)
    (hc1 : c₁ = c₂) (hc2 : c₂ = c₃) (f : a₃ ⟶ b₁) (g : b₃ ⟶ c₁) :
    (eqToHom (ha1.trans ha2) ≫ f ≫ eqToHom hb1) ≫
      (eqToHom hb2 ≫ g ≫ eqToHom (hc1.trans hc2)) =
    eqToHom ha1 ≫
      (eqToHom ha2 ≫ f ≫ eqToHom (hb1.trans hb2) ≫ g ≫ eqToHom hc1) ≫ eqToHom hc2 := by
  subst ha1; subst ha2; subst hb1; subst hb2; subst hc1; subst hc2; simp

private lemma eqToHom_rfl_wrap {C : Type*} [Category C] {x y : C} (u : x ⟶ y) :
    u = eqToHom rfl ≫ u ≫ eqToHom rfl := by simp

private lemma conj_step {C : Type*} [Category C] {a b c d e f : C}
    (p : a ⟶ b) (q : b ⟶ c) (r : c ⟶ d) (s : d ⟶ e) (q' : b ⟶ f) (r' : f ⟶ d)
    (h : q ≫ r = q' ≫ r') : p ≫ q ≫ r ≫ s = (p ≫ q') ≫ r' ≫ s := by
  rw [← Category.assoc q r s, h]; simp [Category.assoc]

private lemma prod_eqToHom {C D : Type*} [Category C] [Category D] {x y : C × D} (h : x = y) :
    eqToHom h = (eqToHom (congrArg Prod.fst h), eqToHom (congrArg Prod.snd h)) := by
  subst h; rfl

private lemma functor_map_eqToHom {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {a b : C} (h : a = b) :
    F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  subst h; exact F.map_id a

private structure CoendGen {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    (x z : ↑E.left) where
  mid : ↑E.left
  mid_deg : deg E mid = 1
  fst : x ⟶ mid
  snd : mid ⟶ z

private def CoendRel {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    (x z : ↑E.left) (a b : CoendGen E x z) : Prop :=
  ∃ u : a.mid ⟶ b.mid, a.fst ≫ u = b.fst ∧ a.snd = u ≫ b.snd

private abbrev Coend {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3))) (x z : ↑E.left) : Type :=
  Quot (CoendRel E x z)

private def compMap {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3))) (x z : ↑E.left) :
    Coend E x z → (x ⟶ z) :=
  Quot.lift (fun g => g.fst ≫ g.snd) (by
    rintro a b ⟨u, h1, h2⟩
    rw [h2, ← Category.assoc, h1])

private def coendLmap {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    {x' x z : ↑E.left} (v : x' ⟶ x) : Coend E x z → Coend E x' z :=
  Quot.lift (fun g => Quot.mk (CoendRel E x' z) ⟨g.mid, g.mid_deg, v ≫ g.fst, g.snd⟩) (by
    rintro a b ⟨u, h1, h2⟩
    exact Quot.sound ⟨u, by rw [Category.assoc, h1], h2⟩)

private def coendRmap {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    {x z z' : ↑E.left} (w : z ⟶ z') : Coend E x z → Coend E x z' :=
  Quot.lift (fun g => Quot.mk (CoendRel E x z') ⟨g.mid, g.mid_deg, g.fst, g.snd ≫ w⟩) (by
    rintro a b ⟨u, h1, h2⟩
    exact Quot.sound ⟨u, h1, by rw [h2, Category.assoc]⟩)

private lemma coendLmap_id {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    {x z : ↑E.left} (c : Coend E x z) : coendLmap E (𝟙 x) c = c := by
  induction c using Quot.ind with
  | _ g =>
    change Quot.mk (CoendRel E x z) ⟨g.mid, g.mid_deg, 𝟙 x ≫ g.fst, g.snd⟩ =
      Quot.mk (CoendRel E x z) g
    simp

private lemma coendRmap_id {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    {x z : ↑E.left} (c : Coend E x z) : coendRmap E (𝟙 z) c = c := by
  induction c using Quot.ind with
  | _ g =>
    change Quot.mk (CoendRel E x z) ⟨g.mid, g.mid_deg, g.fst, g.snd ≫ 𝟙 z⟩ =
      Quot.mk (CoendRel E x z) g
    simp

private lemma coendLmap_comp {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    {x'' x' x z : ↑E.left} (u : x'' ⟶ x') (v : x' ⟶ x) (c : Coend E x z) :
    coendLmap E (u ≫ v) c = coendLmap E u (coendLmap E v c) := by
  induction c using Quot.ind with
  | _ g =>
    change Quot.mk (CoendRel E x'' z) ⟨g.mid, g.mid_deg, (u ≫ v) ≫ g.fst, g.snd⟩ =
      Quot.mk (CoendRel E x'' z) ⟨g.mid, g.mid_deg, u ≫ (v ≫ g.fst), g.snd⟩
    rw [Category.assoc]

private lemma coendRmap_comp {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    {x z z' z'' : ↑E.left} (u : z ⟶ z') (v : z' ⟶ z'') (c : Coend E x z) :
    coendRmap E (u ≫ v) c = coendRmap E v (coendRmap E u c) := by
  induction c using Quot.ind with
  | _ g =>
    change Quot.mk (CoendRel E x z'') ⟨g.mid, g.mid_deg, g.fst, g.snd ≫ (u ≫ v)⟩ =
      Quot.mk (CoendRel E x z'') ⟨g.mid, g.mid_deg, g.fst, (g.snd ≫ u) ≫ v⟩
    rw [Category.assoc]

private lemma coendLmap_rmap {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    {x' x z z' : ↑E.left} (u : x' ⟶ x) (v : z ⟶ z') (c : Coend E x z) :
    coendLmap E u (coendRmap E v c) = coendRmap E v (coendLmap E u c) := by
  induction c using Quot.ind with
  | _ g => rfl

private structure CoendCat {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3))) where
  val : ↑E.left

private inductive CoendHom {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    (x z : CoendCat E) : Type
  | coend (hx : deg E x.val = 0) (hz : deg E z.val = 2) (c : Coend E x.val z.val) : CoendHom E x z
  | plain (h : ¬ (deg E x.val = 0 ∧ deg E z.val = 2)) (u : x.val ⟶ z.val) : CoendHom E x z

private lemma coendHom_comp_aux {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    {x y z : CoendCat E} (hxy : ¬ (deg E x.val = 0 ∧ deg E y.val = 2))
    (hyz : ¬ (deg E y.val = 0 ∧ deg E z.val = 2))
    (hx : deg E x.val = 0) (hz : deg E z.val = 2) : deg E y.val = 1 := by
  rcases fin3_eq (deg E y.val) with h0 | h1 | h2
  · exact absurd ⟨h0, hz⟩ hyz
  · exact h1
  · exact absurd ⟨hx, h2⟩ hxy

private noncomputable def coendHomComp {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    {x y z : CoendCat E} : CoendHom E x y → CoendHom E y z → CoendHom E x z
  | .coend _ hy _, .coend hy' _ _ => absurd (hy.symm.trans hy') (by decide)
  | .coend hx hy c, .plain _ g =>
      .coend hx (le_antisymm (Fin.le_last _) (hy ▸ deg_le_of_hom E g)) (coendRmap E g c)
  | .plain _ f, .coend hy hz c =>
      .coend (le_antisymm (hy ▸ deg_le_of_hom E f) (Fin.zero_le _)) hz (coendLmap E f c)
  | .plain hxy f, .plain hyz g =>
      if hxz : deg E x.val = 0 ∧ deg E z.val = 2 then
        .coend hxz.1 hxz.2
          (Quot.mk (CoendRel E x.val z.val)
            ⟨y.val, coendHom_comp_aux E hxy hyz hxz.1 hxz.2, f, g⟩)
      else
        .plain hxz (f ≫ g)

private lemma coendHomComp_plain_pos {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    {x y z : CoendCat E} (hxy : ¬ (deg E x.val = 0 ∧ deg E y.val = 2))
    (hyz : ¬ (deg E y.val = 0 ∧ deg E z.val = 2))
    (f : x.val ⟶ y.val) (g : y.val ⟶ z.val)
    (hx : deg E x.val = 0) (hz : deg E z.val = 2) (hy : deg E y.val = 1) :
    coendHomComp E (.plain hxy f) (.plain hyz g) =
      .coend hx hz (Quot.mk (CoendRel E x.val z.val) ⟨y.val, hy, f, g⟩) := by
  simp [coendHomComp, hx, hz]

private lemma coendHomComp_plain_neg {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    {x y z : CoendCat E} (hxy : ¬ (deg E x.val = 0 ∧ deg E y.val = 2))
    (hyz : ¬ (deg E y.val = 0 ∧ deg E z.val = 2))
    (f : x.val ⟶ y.val) (g : y.val ⟶ z.val)
    (hxz : ¬ (deg E x.val = 0 ∧ deg E z.val = 2)) :
    coendHomComp E (.plain hxy f) (.plain hyz g) = .plain hxz (f ≫ g) := by
  simp [coendHomComp, hxz]

private noncomputable instance coendCatCategory {B : Cat.{0, 0}}
    (E : Over (Cat.of (↑B × Fin 3))) : SmallCategory (CoendCat E) where
  Hom := CoendHom E
  id x := .plain (fun h => absurd (h.1.symm.trans h.2) (by decide)) (𝟙 x.val)
  comp := coendHomComp E
  id_comp {x y} f := by
    cases f with
    | coend hx hy c =>
      change CoendHom.coend _ _ (coendLmap E (𝟙 x.val) c) = CoendHom.coend hx hy c
      simp [coendLmap_id]
    | plain hxy u =>
      rw [coendHomComp_plain_neg E _ hxy _ u hxy, Category.id_comp]
  comp_id {x y} f := by
    cases f with
    | coend hx hy c =>
      change CoendHom.coend _ _ (coendRmap E (𝟙 y.val) c) = CoendHom.coend hx hy c
      simp [coendRmap_id]
    | plain hxy u =>
      rw [coendHomComp_plain_neg E hxy _ u _ hxy, Category.comp_id]
  assoc {w x y z} f g h := by
    cases f with
    | coend hw hx cf =>
      cases g with
      | coend hx' _ _ => exact absurd (hx.symm.trans hx') (by decide)
      | plain hxy g =>
        cases h with
        | coend hy' _ _ =>
          have hy2 : deg E y.val = 2 := le_antisymm (Fin.le_last _) (hx ▸ deg_le_of_hom E g)
          exact absurd (hy2.symm.trans hy') (by decide)
        | plain hyz h =>
          have hnz : ¬ (deg E x.val = 0 ∧ deg E z.val = 2) := fun k =>
            absurd (hx.symm.trans k.1) (by decide)
          change coendHomComp E (coendHomComp E (.coend hw hx cf) (.plain hxy g)) (.plain hyz h) =
            coendHomComp E (.coend hw hx cf) (coendHomComp E (.plain hxy g) (.plain hyz h))
          rw [coendHomComp_plain_neg E hxy hyz g h hnz]
          change CoendHom.coend _ _ (coendRmap E h (coendRmap E g cf)) =
            CoendHom.coend _ _ (coendRmap E (g ≫ h) cf)
          simp [coendRmap_comp]
    | plain hwx f =>
      cases g with
      | coend hx hy cg =>
        cases h with
        | coend hy' _ _ => exact absurd (hy.symm.trans hy') (by decide)
        | plain hyz h =>
          change CoendHom.coend _ _ (coendRmap E h (coendLmap E f cg)) =
            CoendHom.coend _ _ (coendLmap E f (coendRmap E h cg))
          simp [coendLmap_rmap]
      | plain hxy g =>
        cases h with
        | coend hy hz ch =>
          have hnw : ¬ (deg E w.val = 0 ∧ deg E y.val = 2) := fun k =>
            absurd (k.2.symm.trans hy) (by decide)
          change coendHomComp E (coendHomComp E (.plain hwx f) (.plain hxy g)) (.coend hy hz ch) =
            coendHomComp E (.plain hwx f) (coendHomComp E (.plain hxy g) (.coend hy hz ch))
          rw [coendHomComp_plain_neg E hwx hxy f g hnw]
          change CoendHom.coend _ _ (coendLmap E (f ≫ g) ch) =
            CoendHom.coend _ _ (coendLmap E f (coendLmap E g ch))
          simp [coendLmap_comp]
        | plain hyz h =>
          by_cases hwy : deg E w.val = 0 ∧ deg E y.val = 2
          · have hx1 : deg E x.val = 1 := coendHom_comp_aux E hwx hxy hwy.1 hwy.2
            have hxz : ¬ (deg E x.val = 0 ∧ deg E z.val = 2) := fun k =>
              absurd (hx1.symm.trans k.1) (by decide)
            have hz2 : deg E z.val = 2 := le_antisymm (Fin.le_last _) (hwy.2 ▸ deg_le_of_hom E h)
            rw [coendHomComp_plain_pos E hwx hxy f g hwy.1 hwy.2 hx1,
              coendHomComp_plain_neg E hxy hyz g h hxz,
              coendHomComp_plain_pos E hwx hxz f (g ≫ h) hwy.1 hz2 hx1]
            rfl
          · by_cases hxz : deg E x.val = 0 ∧ deg E z.val = 2
            · have hy1 : deg E y.val = 1 := coendHom_comp_aux E hxy hyz hxz.1 hxz.2
              have hw0 : deg E w.val = 0 := le_antisymm (hxz.1 ▸ deg_le_of_hom E f) (Fin.zero_le _)
              rw [coendHomComp_plain_neg E hwx hxy f g hwy,
                coendHomComp_plain_pos E hwy hyz (f ≫ g) h hw0 hxz.2 hy1,
                coendHomComp_plain_pos E hxy hyz g h hxz.1 hxz.2 hy1]
              rfl
            · by_cases hwz : deg E w.val = 0 ∧ deg E z.val = 2
              · have hx1 : deg E x.val = 1 := by
                  rcases fin3_eq (deg E x.val) with h0 | h1 | h2
                  · exact absurd ⟨h0, hwz.2⟩ hxz
                  · exact h1
                  · exact absurd ⟨hwz.1, h2⟩ hwx
                have hy1 : deg E y.val = 1 := by
                  rcases fin3_eq (deg E y.val) with h0 | h1 | h2
                  · exact absurd (hx1 ▸ deg_le_of_hom E g |> fun le => h0 ▸ le) (by decide)
                  · exact h1
                  · exact absurd ⟨hwz.1, h2⟩ hwy
                rw [coendHomComp_plain_neg E hwx hxy f g hwy,
                  coendHomComp_plain_pos E hwy hyz (f ≫ g) h hwz.1 hwz.2 hy1,
                  coendHomComp_plain_neg E hxy hyz g h hxz,
                  coendHomComp_plain_pos E hwx hxz f (g ≫ h) hwz.1 hwz.2 hx1]
                congr 1
                exact (Quot.sound (r := CoendRel E w.val z.val) ⟨g, rfl, rfl⟩).symm
              · rw [coendHomComp_plain_neg E hwx hxy f g hwy,
                  coendHomComp_plain_neg E hwy hyz (f ≫ g) h hwz,
                  coendHomComp_plain_neg E hxy hyz g h hxz,
                  coendHomComp_plain_neg E hwx hxz f (g ≫ h) hwz, Category.assoc]

private noncomputable def fromCoend {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3))) :
    Cat.of (CoendCat E) ⟶ E.left :=
  Functor.toCatHom
    { obj := fun x => x.val
      map := fun {x z} f =>
        match (f : CoendHom E x z) with
        | .coend _ _ c => compMap E x.val z.val c
        | .plain _ u => u
      map_id := fun _ => rfl
      map_comp := fun {x y z} (f : CoendHom E x y) (g : CoendHom E y z) => by
        change (match coendHomComp E f g with
          | .coend _ _ c => compMap E x.val z.val c
          | .plain _ u => u) = _
        cases f with
        | coend hx hy cf =>
          cases g with
          | coend hy' _ _ => exact absurd (hy.symm.trans hy') (by decide)
          | plain hyz g =>
            change compMap E x.val z.val (coendRmap E g cf) = compMap E x.val y.val cf ≫ g
            induction cf using Quot.ind with
            | _ q => change q.fst ≫ (q.snd ≫ g) = (q.fst ≫ q.snd) ≫ g; rw [Category.assoc]
        | plain hxy f =>
          cases g with
          | coend hy hz cg =>
            change compMap E x.val z.val (coendLmap E f cg) = f ≫ compMap E y.val z.val cg
            induction cg using Quot.ind with
            | _ q => change (f ≫ q.fst) ≫ q.snd = f ≫ (q.fst ≫ q.snd); rw [Category.assoc]
          | plain hyz g =>
            dsimp [coendHomComp]
            split_ifs <;> rfl }

private lemma compMap_bijective_of_isComposite {B : Cat.{0, 0}}
    (E : Over (Cat.of (↑B × Fin 3))) (hE : IsComposite E)
    (x z : ↑E.left) (hx : deg E x = 0) (hz : deg E z = 2) :
    Function.Bijective (compMap E x z) := by
  have hne01 : ∀ (a b : (prop01 E).FullSubcategory), ¬ (deg E a.obj = 0 ∧ deg E b.obj = 2) :=
    fun _ b h => by
      have hb : deg E b.obj ≤ 1 := b.property; rw [h.2] at hb; exact absurd hb (by decide)
  have hne12 : ∀ (a b : (prop12 E).FullSubcategory), ¬ (deg E a.obj = 0 ∧ deg E b.obj = 2) :=
    fun a _ h => by
      have ha : 1 ≤ deg E a.obj := a.property; rw [h.1] at ha; exact absurd ha (by decide)
  let g01 : Cat.of (prop01 E).FullSubcategory ⟶ Cat.of (CoendCat E) :=
    Functor.toCatHom
      { obj := fun a => ⟨a.obj⟩
        map := fun {a b} u => CoendHom.plain (x := ⟨a.obj⟩) (z := ⟨b.obj⟩) (hne01 a b) u.hom
        map_id := fun _ => rfl
        map_comp := fun {a b c} u v =>
          (coendHomComp_plain_neg E (x := ⟨a.obj⟩) (y := ⟨b.obj⟩) (z := ⟨c.obj⟩)
            (hne01 a b) (hne01 b c) u.hom v.hom (hne01 a c)).symm }
  let g12 : Cat.of (prop12 E).FullSubcategory ⟶ Cat.of (CoendCat E) :=
    Functor.toCatHom
      { obj := fun a => ⟨a.obj⟩
        map := fun {a b} u => CoendHom.plain (x := ⟨a.obj⟩) (z := ⟨b.obj⟩) (hne12 a b) u.hom
        map_id := fun _ => rfl
        map_comp := fun {a b c} u v =>
          (coendHomComp_plain_neg E (x := ⟨a.obj⟩) (y := ⟨b.obj⟩) (z := ⟨c.obj⟩)
            (hne12 a b) (hne12 b c) u.hom v.hom (hne12 a c)).symm }
  have hw : inc1_01 E ≫ g01 = inc1_12 E ≫ g12 :=
    catHom_ext (fun _ => rfl) (fun _ =>
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  let toCoend : E.left ⟶ Cat.of (CoendCat E) := hE.desc g01 g12 hw
  have hfac01 : inc01 E ≫ toCoend = g01 := hE.inl_desc g01 g12 hw
  have hfac12 : inc12 E ≫ toCoend = g12 := hE.inr_desc g01 g12 hw
  let mkCC : ↑E.left → ↑(Cat.of (CoendCat E)) := fun a => ⟨a⟩
  have hobj : ∀ a : ↑E.left, toCoend.toFunctor.obj a = mkCC a := fun a => by
    by_cases ha : deg E a ≤ 1
    · exact catHom_eq_obj hfac01 (⟨a, ha⟩ : ↑(Cat.of (prop01 E).FullSubcategory))
    · exact catHom_eq_obj hfac12 (⟨a, le_of_not_ge ha⟩ : ↑(Cat.of (prop12 E).FullSubcategory))
  have hcomp_id : toCoend ≫ fromCoend E = 𝟙 E.left := by
    apply hE.hom_ext
    · rw [← Category.assoc, hfac01, Category.comp_id]
      exact catHom_ext (fun _ => rfl) (fun u => by
        change u.hom = eqToHom rfl ≫ u.hom ≫ eqToHom rfl; simp)
    · rw [← Category.assoc, hfac12, Category.comp_id]
      exact catHom_ext (fun _ => rfl) (fun u => by
        change u.hom = eqToHom rfl ≫ u.hom ≫ eqToHom rfl; simp)
  let invMap : (x ⟶ z) → Coend E x z := fun u =>
    match (eqToHom (hobj x).symm ≫ toCoend.toFunctor.map u ≫ eqToHom (hobj z) :
      mkCC x ⟶ mkCC z) with
    | .coend _ _ c => c
    | .plain h _ => absurd ⟨hx, hz⟩ h
  refine ⟨?_, ?_⟩
  · intro c₁ c₂ hEq
    have hleft : ∀ c : Coend E x z, invMap (compMap E x z c) = c := fun c => by
      induction c using Quot.ind with
      | _ q =>
        have hx01 : prop01 E x := by change deg E x ≤ 1; rw [hx]; decide
        have hm01 : prop01 E q.mid := le_of_eq q.mid_deg
        have hm12 : prop12 E q.mid := ge_of_eq q.mid_deg
        have hz12 : prop12 E z := by change 1 ≤ deg E z; rw [hz]; decide
        let x01 : ↑(Cat.of (prop01 E).FullSubcategory) := ⟨x, hx01⟩
        let m01 : ↑(Cat.of (prop01 E).FullSubcategory) := ⟨q.mid, hm01⟩
        let m12 : ↑(Cat.of (prop12 E).FullSubcategory) := ⟨q.mid, hm12⟩
        let z12 : ↑(Cat.of (prop12 E).FullSubcategory) := ⟨z, hz12⟩
        have hf1 : eqToHom (hobj x).symm ≫ toCoend.toFunctor.map q.fst ≫ eqToHom (hobj q.mid) =
            g01.toFunctor.map (X := x01) (Y := m01) (ObjectProperty.homMk q.fst) := by
          have := catHom_eq_map hfac01
            (u := (ObjectProperty.homMk q.fst : x01 ⟶ m01))
          change toCoend.toFunctor.map q.fst = _ at this
          rw [this]
          exact eqToHom_conj_cancel _ _ _
        have hf2 : eqToHom (hobj q.mid).symm ≫ toCoend.toFunctor.map q.snd ≫ eqToHom (hobj z) =
            g12.toFunctor.map (X := m12) (Y := z12) (ObjectProperty.homMk q.snd) := by
          have := catHom_eq_map hfac12
            (u := (ObjectProperty.homMk q.snd : m12 ⟶ z12))
          change toCoend.toFunctor.map q.snd = _ at this
          rw [this]
          exact eqToHom_conj_cancel _ _ _
        have hprod : (eqToHom (hobj x).symm ≫
            toCoend.toFunctor.map (q.fst ≫ q.snd) ≫ eqToHom (hobj z) : mkCC x ⟶ mkCC z) =
            CoendHom.coend hx hz (Quot.mk (CoendRel E x z) q) := by
          rw [toCoend.toFunctor.map_comp]
          have hassoc : (eqToHom (hobj x).symm ≫
                (toCoend.toFunctor.map q.fst ≫ toCoend.toFunctor.map q.snd) ≫ eqToHom (hobj z) :
                mkCC x ⟶ mkCC z) =
              (eqToHom (hobj x).symm ≫ toCoend.toFunctor.map q.fst ≫ eqToHom (hobj q.mid)) ≫
                (eqToHom (hobj q.mid).symm ≫ toCoend.toFunctor.map q.snd ≫ eqToHom (hobj z)) :=
            eqToHom_conj_comp (hobj x).symm (hobj q.mid) (hobj z) _ _
          rw [hassoc, hf1, hf2]
          exact coendHomComp_plain_pos E (x := ⟨x⟩) (y := ⟨q.mid⟩) (z := ⟨z⟩)
            _ _ q.fst q.snd hx hz q.mid_deg
        change (match (eqToHom (hobj x).symm ≫
            toCoend.toFunctor.map (q.fst ≫ q.snd) ≫ eqToHom (hobj z) : mkCC x ⟶ mkCC z) with
          | .coend _ _ c => c | .plain h _ => absurd ⟨hx, hz⟩ h) = Quot.mk _ q
        rw [hprod]
    rw [← hleft c₁, ← hleft c₂, hEq]
  · intro u
    let m : CoendHom E ⟨x⟩ ⟨z⟩ :=
      (eqToHom (hobj x).symm ≫ toCoend.toFunctor.map u ≫ eqToHom (hobj z) : mkCC x ⟶ mkCC z)
    have hstep : (fromCoend E).toFunctor.map (X := mkCC x) (Y := mkCC z) m = u := by
      have h1 := catHom_eq_map hcomp_id u
      change (fromCoend E).toFunctor.map (toCoend.toFunctor.map u) =
        eqToHom _ ≫ u ≫ eqToHom _ at h1
      change (fromCoend E).toFunctor.map
        (eqToHom (hobj x).symm ≫ toCoend.toFunctor.map u ≫ eqToHom (hobj z)) = u
      rw [(fromCoend E).toFunctor.map_comp, (fromCoend E).toFunctor.map_comp, h1,
        functor_map_eqToHom, functor_map_eqToHom]
      exact eqToHom_conj_cancel _ _ _
    cases hm : m with
    | coend _ _ c =>
      refine ⟨c, ?_⟩
      rw [hm] at hstep
      exact hstep
    | plain h _ => exact absurd ⟨hx, hz⟩ h

private noncomputable def pushoutObj {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    (s : Limits.PushoutCocone (inc1_01 E) (inc1_12 E)) (x : ↑E.left) : ↑s.pt :=
  if hx : deg E x ≤ 1 then s.inl.toFunctor.obj ⟨x, hx⟩
  else s.inr.toFunctor.obj ⟨x, le_of_not_ge hx⟩

private lemma pushoutObj_01 {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    (s : Limits.PushoutCocone (inc1_01 E) (inc1_12 E)) (a : (prop01 E).FullSubcategory) :
    pushoutObj E s a.obj = s.inl.toFunctor.obj a := by
  have ha : deg E a.obj ≤ 1 := a.property
  rw [pushoutObj, dif_pos ha]

private lemma pushoutObj_1 {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    (s : Limits.PushoutCocone (inc1_01 E) (inc1_12 E)) (a : ↑E.left) (h : deg E a = 1) :
    s.inl.toFunctor.obj ⟨a, le_of_eq h⟩ = s.inr.toFunctor.obj ⟨a, ge_of_eq h⟩ :=
  catHom_eq_obj s.condition ⟨a, h⟩

private lemma pushoutObj_12 {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    (s : Limits.PushoutCocone (inc1_01 E) (inc1_12 E)) (a : (prop12 E).FullSubcategory) :
    pushoutObj E s a.obj = s.inr.toFunctor.obj a := by
  dsimp [pushoutObj]; split_ifs with h
  · exact pushoutObj_1 E s a.obj (le_antisymm h a.property)
  · rfl

private lemma pushoutHom_1 {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    (s : Limits.PushoutCocone (inc1_01 E) (inc1_12 E))
    {a b : ↑E.left} (ha : deg E a = 1) (hb : deg E b = 1) (u : a ⟶ b) :
    s.inl.toFunctor.map (X := ⟨a, le_of_eq ha⟩) (Y := ⟨b, le_of_eq hb⟩)
        (ObjectProperty.homMk u) ≫ eqToHom (pushoutObj_1 E s b hb) =
      eqToHom (pushoutObj_1 E s a ha) ≫
        s.inr.toFunctor.map (X := ⟨a, ge_of_eq ha⟩) (Y := ⟨b, ge_of_eq hb⟩)
          (ObjectProperty.homMk u) := by
  have := catHom_eq_map s.condition
    (u := (ObjectProperty.homMk u : (⟨a, ha⟩ : (prop1 E).FullSubcategory) ⟶ ⟨b, hb⟩))
  change s.inl.toFunctor.map (ObjectProperty.homMk u) =
    eqToHom (pushoutObj_1 E s a ha) ≫ s.inr.toFunctor.map (ObjectProperty.homMk u) ≫
      eqToHom (pushoutObj_1 E s b hb).symm at this
  rw [this]; simp [Category.assoc]

private noncomputable def pushoutLift02 {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    (s : Limits.PushoutCocone (inc1_01 E) (inc1_12 E))
    {x z : ↑E.left} (hx : deg E x = 0) (hz : deg E z = 2) :
    Coend E x z → (pushoutObj E s x ⟶ pushoutObj E s z) :=
  have hx01 : prop01 E x := by change deg E x ≤ 1; rw [hx]; decide
  have hz12 : prop12 E z := by change 1 ≤ deg E z; rw [hz]; decide
  Quot.lift (fun q =>
    eqToHom (pushoutObj_01 E s ⟨x, hx01⟩) ≫
    s.inl.toFunctor.map (X := ⟨x, hx01⟩) (Y := ⟨q.mid, le_of_eq q.mid_deg⟩)
      (ObjectProperty.homMk q.fst) ≫
    eqToHom (pushoutObj_1 E s q.mid q.mid_deg) ≫
    s.inr.toFunctor.map (X := ⟨q.mid, ge_of_eq q.mid_deg⟩) (Y := ⟨z, hz12⟩)
      (ObjectProperty.homMk q.snd) ≫
    eqToHom (pushoutObj_12 E s ⟨z, hz12⟩).symm) (by
      rintro a b ⟨u, h1, h2⟩
      rw [← h1, h2]
      have hm1 : s.inl.toFunctor.map (X := ⟨x, hx01⟩) (Y := ⟨b.mid, le_of_eq b.mid_deg⟩)
          (ObjectProperty.homMk (a.fst ≫ u)) =
          s.inl.toFunctor.map (X := ⟨x, hx01⟩) (Y := ⟨a.mid, le_of_eq a.mid_deg⟩)
            (ObjectProperty.homMk a.fst) ≫
          s.inl.toFunctor.map (X := ⟨a.mid, le_of_eq a.mid_deg⟩)
            (Y := ⟨b.mid, le_of_eq b.mid_deg⟩) (ObjectProperty.homMk u) :=
        s.inl.toFunctor.map_comp (X := ⟨x, hx01⟩) (Y := ⟨a.mid, le_of_eq a.mid_deg⟩)
          (Z := ⟨b.mid, le_of_eq b.mid_deg⟩) (ObjectProperty.homMk a.fst) (ObjectProperty.homMk u)
      have hm2 : s.inr.toFunctor.map (X := ⟨a.mid, ge_of_eq a.mid_deg⟩) (Y := ⟨z, hz12⟩)
          (ObjectProperty.homMk (u ≫ b.snd)) =
          s.inr.toFunctor.map (X := ⟨a.mid, ge_of_eq a.mid_deg⟩)
            (Y := ⟨b.mid, ge_of_eq b.mid_deg⟩) (ObjectProperty.homMk u) ≫
          s.inr.toFunctor.map (X := ⟨b.mid, ge_of_eq b.mid_deg⟩) (Y := ⟨z, hz12⟩)
            (ObjectProperty.homMk b.snd) :=
        s.inr.toFunctor.map_comp (X := ⟨a.mid, ge_of_eq a.mid_deg⟩)
          (Y := ⟨b.mid, ge_of_eq b.mid_deg⟩) (Z := ⟨z, hz12⟩)
          (ObjectProperty.homMk u) (ObjectProperty.homMk b.snd)
      rw [hm1, hm2]
      have hstep := pushoutHom_1 E s a.mid_deg b.mid_deg u
      simp only [Category.assoc]
      rw [← Category.assoc (s.inl.toFunctor.map (X := ⟨a.mid, le_of_eq a.mid_deg⟩)
        (Y := ⟨b.mid, le_of_eq b.mid_deg⟩) (ObjectProperty.homMk u))
        (eqToHom (pushoutObj_1 E s b.mid b.mid_deg)), hstep]
      simp [Category.assoc])

private noncomputable def pushoutMap {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    (hbij : ∀ (x z : ↑E.left), deg E x = 0 → deg E z = 2 → Function.Bijective (compMap E x z))
    (s : Limits.PushoutCocone (inc1_01 E) (inc1_12 E))
    {x z : ↑E.left} (u : x ⟶ z) : pushoutObj E s x ⟶ pushoutObj E s z :=
  if hz : deg E z ≤ 1 then
    let hx : deg E x ≤ 1 := (deg_le_of_hom E u).trans hz
    eqToHom (pushoutObj_01 E s ⟨x, hx⟩) ≫
    s.inl.toFunctor.map (X := ⟨x, hx⟩) (Y := ⟨z, hz⟩) (ObjectProperty.homMk u) ≫
    eqToHom (pushoutObj_01 E s ⟨z, hz⟩).symm
  else if hx : 1 ≤ deg E x then
    let hz' : 1 ≤ deg E z := hx.trans (deg_le_of_hom E u)
    eqToHom (pushoutObj_12 E s ⟨x, hx⟩) ≫
    s.inr.toFunctor.map (X := ⟨x, hx⟩) (Y := ⟨z, hz'⟩) (ObjectProperty.homMk u) ≫
    eqToHom (pushoutObj_12 E s ⟨z, hz'⟩).symm
  else
    have hx0 : deg E x = 0 := by rcases fin3_eq (deg E x) with h | h | h <;> omega
    have hz2 : deg E z = 2 := by rcases fin3_eq (deg E z) with h | h | h <;> omega
    pushoutLift02 E s hx0 hz2 ((Equiv.ofBijective _ (hbij x z hx0 hz2)).symm u)

private lemma pushoutMap_02 {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    (hbij : ∀ (x z : ↑E.left), deg E x = 0 → deg E z = 2 → Function.Bijective (compMap E x z))
    (s : Limits.PushoutCocone (inc1_01 E) (inc1_12 E))
    {x y z : ↑E.left} (hx : deg E x = 0) (hy : deg E y = 1) (hz : deg E z = 2)
    (f : x ⟶ y) (g : y ⟶ z) :
    pushoutMap E hbij s (f ≫ g) = pushoutMap E hbij s f ≫ pushoutMap E hbij s g := by
  have hnz : ¬ deg E z ≤ 1 := by rw [hz]; decide
  have hnx : ¬ 1 ≤ deg E x := by rw [hx]; decide
  have hinv : (Equiv.ofBijective _ (hbij x z hx hz)).symm (f ≫ g) =
      Quot.mk (CoendRel E x z) ⟨y, hy, f, g⟩ := by
    apply (Equiv.ofBijective _ (hbij x z hx hz)).injective
    simp [Equiv.ofBijective_apply, compMap]
  have h1 : deg E y ≤ 1 := le_of_eq hy
  have h2 : 1 ≤ deg E y := ge_of_eq hy
  simp only [pushoutMap, hnz, hnx, h1, h2, dite_false, dite_true, hinv, pushoutLift02,
    Category.assoc]
  simp

private noncomputable def pushoutDesc {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3)))
    (hbij : ∀ (x z : ↑E.left), deg E x = 0 → deg E z = 2 → Function.Bijective (compMap E x z))
    (s : Limits.PushoutCocone (inc1_01 E) (inc1_12 E)) : E.left ⟶ s.pt :=
  Functor.toCatHom
    { obj := pushoutObj E s
      map := pushoutMap E hbij s
      map_id := fun x => by
        dsimp [pushoutMap]
        split_ifs with h1 h2
        · have : s.inl.toFunctor.map (X := ⟨x, h1⟩) (Y := ⟨x, h1⟩)
              (ObjectProperty.homMk (𝟙 x)) = 𝟙 _ := s.inl.toFunctor.map_id ⟨x, h1⟩
          rw [this]; simp
        · have : s.inr.toFunctor.map (X := ⟨x, h2⟩) (Y := ⟨x, h2⟩)
              (ObjectProperty.homMk (𝟙 x)) = 𝟙 _ := s.inr.toFunctor.map_id ⟨x, h2⟩
          rw [this]; simp
        · exact absurd (le_of_not_ge h1) h2
      map_comp := fun {x y z} f g => by
        have hxy := deg_le_of_hom E f
        have hyz := deg_le_of_hom E g
        have hxz := hxy.trans hyz
        by_cases hz1 : deg E z ≤ 1
        · have hy1 : deg E y ≤ 1 := hyz.trans hz1
          have hx1 : deg E x ≤ 1 := hxy.trans hy1
          simp only [pushoutMap, hz1, hy1, dite_true, Category.assoc]
          have hm : s.inl.toFunctor.map (X := ⟨x, hx1⟩) (Y := ⟨z, hz1⟩)
              (ObjectProperty.homMk (f ≫ g)) =
              s.inl.toFunctor.map (X := ⟨x, hx1⟩) (Y := ⟨y, hy1⟩) (ObjectProperty.homMk f) ≫
              s.inl.toFunctor.map (X := ⟨y, hy1⟩) (Y := ⟨z, hz1⟩) (ObjectProperty.homMk g) :=
            s.inl.toFunctor.map_comp (X := ⟨x, hx1⟩) (Y := ⟨y, hy1⟩) (Z := ⟨z, hz1⟩)
              (ObjectProperty.homMk f) (ObjectProperty.homMk g)
          simp [hm, Category.assoc]
        · by_cases hx1 : 1 ≤ deg E x
          · have hy1 : 1 ≤ deg E y := hx1.trans hxy
            have hm : s.inr.toFunctor.map (X := ⟨x, hx1⟩) (Y := ⟨z, hx1.trans hxz⟩)
                (ObjectProperty.homMk (f ≫ g)) =
                s.inr.toFunctor.map (X := ⟨x, hx1⟩) (Y := ⟨y, hy1⟩) (ObjectProperty.homMk f) ≫
                s.inr.toFunctor.map (X := ⟨y, hy1⟩) (Y := ⟨z, hx1.trans hxz⟩)
                  (ObjectProperty.homMk g) :=
              s.inr.toFunctor.map_comp (X := ⟨x, hx1⟩) (Y := ⟨y, hy1⟩) (Z := ⟨z, hx1.trans hxz⟩)
                (ObjectProperty.homMk f) (ObjectProperty.homMk g)
            by_cases hy_le : deg E y ≤ 1
            · have hyeq : deg E y = 1 := le_antisymm hy_le hy1
              have hxeq : deg E x = 1 := le_antisymm (hxy.trans hy_le) hx1
              simp only [pushoutMap, hz1, hx1, hy1, hy_le, dite_false, dite_true, hm,
                Category.assoc]
              have heq_x : eqToHom (pushoutObj_12 E s ⟨x, hx1⟩) =
                  eqToHom (pushoutObj_01 E s ⟨x, le_of_eq hxeq⟩) ≫
                    eqToHom (pushoutObj_1 E s x hxeq) := by simp
              rw [heq_x]; simp only [Category.assoc]
              rw [← Category.assoc (eqToHom (pushoutObj_1 E s x hxeq)),
                ← pushoutHom_1 E s hxeq hyeq f]
              simp [Category.assoc]
            · simp only [pushoutMap, hz1, hx1, hy1, hy_le, dite_false, dite_true, hm,
                Category.assoc]
              simp
          · have hx0 : deg E x = 0 := by rcases fin3_eq (deg E x) with h | h | h <;> omega
            have hz2 : deg E z = 2 := by rcases fin3_eq (deg E z) with h | h | h <;> omega
            rcases fin3_eq (deg E y) with hy0 | hy1 | hy2
            · obtain ⟨c, rfl⟩ := (hbij y z hy0 hz2).2 g
              induction c using Quot.ind with
              | _ q =>
                change pushoutMap E hbij s (f ≫ q.fst ≫ q.snd) =
                  pushoutMap E hbij s f ≫ pushoutMap E hbij s (q.fst ≫ q.snd)
                rw [← Category.assoc, pushoutMap_02 E hbij s hx0 q.mid_deg hz2 (f ≫ q.fst) q.snd,
                  pushoutMap_02 E hbij s hy0 q.mid_deg hz2 q.fst q.snd, ← Category.assoc]
                congr 1
                have hm1 : deg E q.mid ≤ 1 := le_of_eq q.mid_deg
                have hy_le : deg E y ≤ 1 := by rw [hy0]; decide
                have hx_le : deg E x ≤ 1 := by rw [hx0]; decide
                simp only [pushoutMap, hm1, hy_le, dite_true, Category.assoc]
                have hm : s.inl.toFunctor.map (X := ⟨x, hx_le⟩) (Y := ⟨q.mid, hm1⟩)
                    (ObjectProperty.homMk (f ≫ q.fst)) =
                    s.inl.toFunctor.map (X := ⟨x, hx_le⟩) (Y := ⟨y, hy_le⟩)
                      (ObjectProperty.homMk f) ≫
                    s.inl.toFunctor.map (X := ⟨y, hy_le⟩) (Y := ⟨q.mid, hm1⟩)
                      (ObjectProperty.homMk q.fst) :=
                  s.inl.toFunctor.map_comp (X := ⟨x, hx_le⟩) (Y := ⟨y, hy_le⟩) (Z := ⟨q.mid, hm1⟩)
                    (ObjectProperty.homMk f) (ObjectProperty.homMk q.fst)
                simp [hm, Category.assoc]
            · exact pushoutMap_02 E hbij s hx0 hy1 hz2 f g
            · obtain ⟨c, rfl⟩ := (hbij x y hx0 hy2).2 f
              induction c using Quot.ind with
              | _ q =>
                change pushoutMap E hbij s ((q.fst ≫ q.snd) ≫ g) =
                  pushoutMap E hbij s (q.fst ≫ q.snd) ≫ pushoutMap E hbij s g
                rw [Category.assoc, pushoutMap_02 E hbij s hx0 q.mid_deg hz2 q.fst (q.snd ≫ g),
                  pushoutMap_02 E hbij s hx0 q.mid_deg hy2 q.fst q.snd, Category.assoc]
                congr 1
                have hm1 : 1 ≤ deg E q.mid := ge_of_eq q.mid_deg
                have hy_ge : 1 ≤ deg E y := by rw [hy2]; decide
                have hz_ge : 1 ≤ deg E z := by rw [hz2]; decide
                have hny : ¬ deg E y ≤ 1 := by rw [hy2]; decide
                simp only [pushoutMap, hz1, hny, hm1, hy_ge, dite_false, dite_true, Category.assoc]
                have hm : s.inr.toFunctor.map (X := ⟨q.mid, hm1⟩) (Y := ⟨z, hz_ge⟩)
                    (ObjectProperty.homMk (q.snd ≫ g)) =
                    s.inr.toFunctor.map (X := ⟨q.mid, hm1⟩) (Y := ⟨y, hy_ge⟩)
                      (ObjectProperty.homMk q.snd) ≫
                    s.inr.toFunctor.map (X := ⟨y, hy_ge⟩) (Y := ⟨z, hz_ge⟩)
                      (ObjectProperty.homMk g) :=
                  s.inr.toFunctor.map_comp (X := ⟨q.mid, hm1⟩) (Y := ⟨y, hy_ge⟩) (Z := ⟨z, hz_ge⟩)
                    (ObjectProperty.homMk q.snd) (ObjectProperty.homMk g)
                simp [hm, Category.assoc] }

private lemma isComposite_of_compMap_bijective {B : Cat.{0, 0}}
    (E : Over (Cat.of (↑B × Fin 3)))
    (hbij : ∀ (x z : ↑E.left), deg E x = 0 → deg E z = 2 →
      Function.Bijective (compMap E x z)) :
    IsComposite E := by
  have hw : inc1_01 E ≫ inc01 E = inc1_12 E ≫ inc12 E :=
    catHom_ext (fun _ => rfl) (fun u => by
      change u.hom = eqToHom rfl ≫ u.hom ≫ eqToHom rfl; simp)
  refine IsPushout.of_isColimit
    (Limits.PushoutCocone.IsColimit.mk hw (pushoutDesc E hbij) ?_ ?_ ?_)
  · intro s
    refine catHom_ext (fun a => pushoutObj_01 E s a) (fun {a b} u => ?_)
    have hb : deg E b.obj ≤ 1 := b.property
    change pushoutMap E hbij s u.hom = _
    rw [pushoutMap, dif_pos hb]
    rfl
  · intro s
    refine catHom_ext (fun a => pushoutObj_12 E s a) (fun {a b} u => ?_)
    change pushoutMap E hbij s u.hom = _
    by_cases hb : deg E b.obj ≤ 1
    · have hbe : deg E b.obj = 1 := le_antisymm hb b.property
      have hae : deg E a.obj = 1 := le_antisymm ((deg_le_of_hom E u.hom).trans hb) a.property
      have hpm : pushoutMap E hbij s u.hom =
          eqToHom (pushoutObj_01 E s ⟨a.obj, (deg_le_of_hom E u.hom).trans hb⟩) ≫
          s.inl.toFunctor.map (X := ⟨a.obj, (deg_le_of_hom E u.hom).trans hb⟩) (Y := ⟨b.obj, hb⟩)
            (ObjectProperty.homMk u.hom) ≫
          eqToHom (pushoutObj_01 E s ⟨b.obj, hb⟩).symm := dif_pos hb
      rw [hpm]
      have h1 := pushoutHom_1 E s hae hbe u.hom
      have ha_eq : eqToHom (pushoutObj_12 E s a) =
          eqToHom (pushoutObj_01 E s ⟨a.obj, le_of_eq hae⟩) ≫
            eqToHom (pushoutObj_1 E s a.obj hae) := (eqToHom_trans _ _).symm
      have hb_eq : eqToHom (pushoutObj_01 E s ⟨b.obj, hb⟩).symm =
          eqToHom (pushoutObj_1 E s b.obj hbe) ≫ eqToHom (pushoutObj_12 E s b).symm :=
        (eqToHom_trans _ _).symm
      change eqToHom (pushoutObj_01 E s ⟨a.obj, le_of_eq hae⟩) ≫
          s.inl.toFunctor.map (X := ⟨a.obj, le_of_eq hae⟩) (Y := ⟨b.obj, le_of_eq hbe⟩)
            (ObjectProperty.homMk u.hom) ≫
          eqToHom (pushoutObj_01 E s ⟨b.obj, hb⟩).symm =
        eqToHom (pushoutObj_12 E s a) ≫
          s.inr.toFunctor.map (X := ⟨a.obj, ge_of_eq hae⟩) (Y := ⟨b.obj, ge_of_eq hbe⟩)
            (ObjectProperty.homMk u.hom) ≫
          eqToHom (pushoutObj_12 E s b).symm
      rw [ha_eq, hb_eq]
      exact conj_step _ _ _ _ _ _ h1
    · have ha : 1 ≤ deg E a.obj := a.property
      rw [pushoutMap, dif_neg hb, dif_pos ha]
      rfl
  · intro s m hm01 hm12
    refine catHom_ext (fun x => ?_) (fun {x z} u => ?_)
    · change m.toFunctor.obj x = pushoutObj E s x
      dsimp [pushoutObj]; split_ifs with hx
      · exact catHom_eq_obj hm01 (⟨x, hx⟩ : ↑(Cat.of (prop01 E).FullSubcategory))
      · exact catHom_eq_obj hm12 (⟨x, le_of_not_ge hx⟩ : ↑(Cat.of (prop12 E).FullSubcategory))
    · change m.toFunctor.map u = eqToHom _ ≫ pushoutMap E hbij s u ≫ eqToHom _
      by_cases hz : deg E z ≤ 1
      · have hx : deg E x ≤ 1 := (deg_le_of_hom E u).trans hz
        let x01 : ↑(Cat.of (prop01 E).FullSubcategory) := ⟨x, hx⟩
        let z01 : ↑(Cat.of (prop01 E).FullSubcategory) := ⟨z, hz⟩
        have h1 := catHom_eq_map hm01 (u := (ObjectProperty.homMk u : x01 ⟶ z01))
        change m.toFunctor.map u = _ at h1
        have hpm : pushoutMap E hbij s u =
            eqToHom (pushoutObj_01 E s ⟨x, hx⟩) ≫
            s.inl.toFunctor.map (X := ⟨x, hx⟩) (Y := ⟨z, hz⟩) (ObjectProperty.homMk u) ≫
            eqToHom (pushoutObj_01 E s ⟨z, hz⟩).symm := dif_pos hz
        rw [h1, hpm]
        exact eqToHom_lr_eq _ _ _ _ _
      · by_cases hx : 1 ≤ deg E x
        · have hz' : 1 ≤ deg E z := hx.trans (deg_le_of_hom E u)
          let x12 : ↑(Cat.of (prop12 E).FullSubcategory) := ⟨x, hx⟩
          let z12 : ↑(Cat.of (prop12 E).FullSubcategory) := ⟨z, hz'⟩
          have h1 := catHom_eq_map hm12 (u := (ObjectProperty.homMk u : x12 ⟶ z12))
          change m.toFunctor.map u = _ at h1
          have hpm : pushoutMap E hbij s u =
              eqToHom (pushoutObj_12 E s ⟨x, hx⟩) ≫
              s.inr.toFunctor.map (X := ⟨x, hx⟩) (Y := ⟨z, hz'⟩) (ObjectProperty.homMk u) ≫
              eqToHom (pushoutObj_12 E s ⟨z, hz'⟩).symm := by
            rw [pushoutMap, dif_neg hz, dif_pos hx]
          rw [h1, hpm]
          exact eqToHom_lr_eq _ _ _ _ _
        · have hx0 : deg E x = 0 := by rcases fin3_eq (deg E x) with h | h | h <;> omega
          have hz2 : deg E z = 2 := by rcases fin3_eq (deg E z) with h | h | h <;> omega
          have hx01 : prop01 E x := by change deg E x ≤ 1; rw [hx0]; decide
          have hz12 : prop12 E z := by change 1 ≤ deg E z; rw [hz2]; decide
          obtain ⟨c, rfl⟩ := (hbij x z hx0 hz2).2 u
          induction c using Quot.ind with
          | _ q =>
            let x01 : ↑(Cat.of (prop01 E).FullSubcategory) := ⟨x, hx01⟩
            let m01 : ↑(Cat.of (prop01 E).FullSubcategory) := ⟨q.mid, le_of_eq q.mid_deg⟩
            let m12 : ↑(Cat.of (prop12 E).FullSubcategory) := ⟨q.mid, ge_of_eq q.mid_deg⟩
            let z12 : ↑(Cat.of (prop12 E).FullSubcategory) := ⟨z, hz12⟩
            have h1 := catHom_eq_map hm01 (u := (ObjectProperty.homMk q.fst : x01 ⟶ m01))
            have h2 := catHom_eq_map hm12 (u := (ObjectProperty.homMk q.snd : m12 ⟶ z12))
            change m.toFunctor.map q.fst = _ at h1
            change m.toFunctor.map q.snd = _ at h2
            have hinv : (Equiv.ofBijective _ (hbij x z hx0 hz2)).symm (q.fst ≫ q.snd) =
                Quot.mk (CoendRel E x z) q := by
              apply (Equiv.ofBijective _ (hbij x z hx0 hz2)).injective
              simp [Equiv.ofBijective_apply, compMap]
            have hpm : pushoutMap E hbij s (q.fst ≫ q.snd) =
                pushoutLift02 E s hx0 hz2 (Quot.mk (CoendRel E x z) q) := by
              rw [pushoutMap, dif_neg hz, dif_neg hx]
              dsimp only
              rw [hinv]
            change m.toFunctor.map (q.fst ≫ q.snd) =
              eqToHom _ ≫ pushoutMap E hbij s (q.fst ≫ q.snd) ≫ eqToHom _
            rw [m.toFunctor.map_comp, h1, h2, hpm]
            dsimp only [pushoutLift02]
            exact eqToHom_two_step _ _ _ _ _ _ _ _

private lemma isComposite_iff_bijective {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3))) :
    IsComposite E ↔ ∀ (x z : ↑E.left), deg E x = 0 → deg E z = 2 →
      Function.Bijective (compMap E x z) :=
  ⟨compMap_bijective_of_isComposite E, isComposite_of_compMap_bijective E⟩

/-! ### Section 2: Explicit pullbacks in `Cat`, `Pi3` existence, and adjunction formulas -/

private structure ExpPb {X Y Z : Cat.{0, 0}} (p : X ⟶ Z) (f : Y ⟶ Z) where
  fst : ↑X
  snd : ↑Y
  eq : p.toFunctor.obj fst = f.toFunctor.obj snd

private structure ExpPbHom {X Y Z : Cat.{0, 0}} {p : X ⟶ Z} {f : Y ⟶ Z}
    (s t : ExpPb p f) where
  fst : s.fst ⟶ t.fst
  snd : s.snd ⟶ t.snd
  map_eq : p.toFunctor.map fst = eqToHom s.eq ≫ f.toFunctor.map snd ≫ eqToHom t.eq.symm

private lemma expPbHom_ext {X Y Z : Cat.{0, 0}} {p : X ⟶ Z} {f : Y ⟶ Z}
    {s t : ExpPb p f} {u v : ExpPbHom s t} (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) :
    u = v := by
  cases u; cases v; simp_all

private instance expPbCategory {X Y Z : Cat.{0, 0}} (p : X ⟶ Z) (f : Y ⟶ Z) :
    SmallCategory (ExpPb p f) where
  Hom := ExpPbHom
  id s := ⟨𝟙 s.fst, 𝟙 s.snd, by simp⟩
  comp u v := ⟨u.fst ≫ v.fst, u.snd ≫ v.snd, by
    rw [p.toFunctor.map_comp, f.toFunctor.map_comp, u.map_eq, v.map_eq]
    simp [Category.assoc]⟩
  id_comp u := expPbHom_ext (Category.id_comp _) (Category.id_comp _)
  comp_id u := expPbHom_ext (Category.comp_id _) (Category.comp_id _)
  assoc u v w := expPbHom_ext (Category.assoc _ _ _) (Category.assoc _ _ _)

private def expPbFst {X Y Z : Cat.{0, 0}} (p : X ⟶ Z) (f : Y ⟶ Z) :
    Cat.of (ExpPb p f) ⟶ X :=
  Functor.toCatHom
    { obj := fun s => s.fst
      map := fun u => u.fst
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

private def expPbSnd {X Y Z : Cat.{0, 0}} (p : X ⟶ Z) (f : Y ⟶ Z) :
    Cat.of (ExpPb p f) ⟶ Y :=
  Functor.toCatHom
    { obj := fun s => s.snd
      map := fun u => u.snd
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

private lemma expPb_w {X Y Z : Cat.{0, 0}} (p : X ⟶ Z) (f : Y ⟶ Z) :
    expPbFst p f ≫ p = expPbSnd p f ≫ f :=
  catHom_ext (fun s => s.eq) (fun u => u.map_eq)

private def expPbLift {X Y Z : Cat.{0, 0}} {p : X ⟶ Z} {f : Y ⟶ Z}
    {W : Cat.{0, 0}} (a : W ⟶ X) (b : W ⟶ Y) (h : a ≫ p = b ≫ f) :
    W ⟶ Cat.of (ExpPb p f) :=
  Functor.toCatHom
    { obj := fun w => ⟨a.toFunctor.obj w, b.toFunctor.obj w, catHom_eq_obj h w⟩
      map := fun u => ⟨a.toFunctor.map u, b.toFunctor.map u, catHom_eq_map h u⟩
      map_id := fun w => expPbHom_ext (a.toFunctor.map_id w) (b.toFunctor.map_id w)
      map_comp := fun u v => expPbHom_ext (a.toFunctor.map_comp u v) (b.toFunctor.map_comp u v) }

private lemma expPb_ext {X Y Z : Cat.{0, 0}} {p : X ⟶ Z} {f : Y ⟶ Z}
    {s t : ExpPb p f} (h1 : s.fst = t.fst) (h2 : s.snd = t.snd) : s = t := by
  cases s; cases t; cases h1; cases h2; rfl

private lemma expPbLift_fst {X Y Z : Cat.{0, 0}} {p : X ⟶ Z} {f : Y ⟶ Z}
    {W : Cat.{0, 0}} (a : W ⟶ X) (b : W ⟶ Y) (h : a ≫ p = b ≫ f) :
    expPbLift a b h ≫ expPbFst p f = a :=
  catHom_ext (fun _ => rfl) (fun _ => eqToHom_rfl_wrap _)

private lemma expPbLift_snd {X Y Z : Cat.{0, 0}} {p : X ⟶ Z} {f : Y ⟶ Z}
    {W : Cat.{0, 0}} (a : W ⟶ X) (b : W ⟶ Y) (h : a ≫ p = b ≫ f) :
    expPbLift a b h ≫ expPbSnd p f = b :=
  catHom_ext (fun _ => rfl) (fun _ => eqToHom_rfl_wrap _)

private lemma expPb_hom_ext {X Y Z : Cat.{0, 0}} {p : X ⟶ Z} {f : Y ⟶ Z}
    {W : Cat.{0, 0}} {m₁ m₂ : W ⟶ Cat.of (ExpPb p f)}
    (h1 : m₁ ≫ expPbFst p f = m₂ ≫ expPbFst p f)
    (h2 : m₁ ≫ expPbSnd p f = m₂ ≫ expPbSnd p f) : m₁ = m₂ := by
  have hobj : ∀ w : ↑W, m₁.toFunctor.obj w = m₂.toFunctor.obj w := fun w =>
    expPb_ext (catHom_eq_obj h1 w) (catHom_eq_obj h2 w)
  refine catHom_ext hobj (fun {x y} u => ?_)
  have m1 := catHom_eq_map h1 u
  have m2 := catHom_eq_map h2 u
  apply expPbHom_ext
  · change (m₁ ≫ expPbFst p f).toFunctor.map u =
      (expPbFst p f).toFunctor.map (eqToHom (hobj x) ≫ m₂.toFunctor.map u ≫ eqToHom (hobj y).symm)
    rw [m1, (expPbFst p f).toFunctor.map_comp, (expPbFst p f).toFunctor.map_comp,
      functor_map_eqToHom, functor_map_eqToHom]
    rfl
  · change (m₁ ≫ expPbSnd p f).toFunctor.map u =
      (expPbSnd p f).toFunctor.map (eqToHom (hobj x) ≫ m₂.toFunctor.map u ≫ eqToHom (hobj y).symm)
    rw [m2, (expPbSnd p f).toFunctor.map_comp, (expPbSnd p f).toFunctor.map_comp,
      functor_map_eqToHom, functor_map_eqToHom]
    rfl

private def expPbIsLimit {X Y Z : Cat.{0, 0}} (p : X ⟶ Z) (f : Y ⟶ Z) :
    Limits.IsLimit (Limits.PullbackCone.mk (expPbFst p f) (expPbSnd p f) (expPb_w p f)) :=
  Limits.PullbackCone.IsLimit.mk (expPb_w p f)
    (fun s => expPbLift s.fst s.snd s.condition)
    (fun s => expPbLift_fst s.fst s.snd s.condition)
    (fun s => expPbLift_snd s.fst s.snd s.condition)
    (fun s _ hm1 hm2 => expPb_hom_ext
      (hm1.trans (expPbLift_fst s.fst s.snd s.condition).symm)
      (hm2.trans (expPbLift_snd s.fst s.snd s.condition).symm))

private noncomputable def overPullbackIso {B A : Cat.{0, 0}} (f : B ⟶ A) (X : Over A) :
    (Over.pullback f).obj X ≅ Over.mk (expPbSnd X.hom f) :=
  Over.isoMk
    ((Limits.pullback.isLimit X.hom f).conePointUniqueUpToIso (expPbIsLimit X.hom f))
    (by
      change ((Limits.pullback.isLimit X.hom f).conePointUniqueUpToIso
        (expPbIsLimit X.hom f)).hom ≫ expPbSnd X.hom f = Limits.pullback.snd X.hom f
      exact (Limits.pullback.isLimit X.hom f).conePointUniqueUpToIso_hom_comp
        (expPbIsLimit X.hom f) Limits.WalkingCospan.right)

private lemma overPullbackIso_hom_fst {B A : Cat.{0, 0}} (f : B ⟶ A) (X : Over A) :
    (overPullbackIso f X).hom.left ≫ expPbFst X.hom f = Limits.pullback.fst X.hom f :=
  (Limits.pullback.isLimit X.hom f).conePointUniqueUpToIso_hom_comp
    (expPbIsLimit X.hom f) Limits.WalkingCospan.left

private def fstFin3 (C : Cat.{0, 0}) : Cat.of (↑C × Fin 3) ⟶ C :=
  (CategoryTheory.Prod.fst (↑C) (Fin 3)).toCatHom

private def sndFin3 (C : Cat.{0, 0}) : Cat.of (↑C × Fin 3) ⟶ Cat.of (Fin 3) :=
  (CategoryTheory.Prod.snd (↑C) (Fin 3)).toCatHom

private lemma prodFin3_fst {B A : Cat.{0, 0}} (f : B ⟶ A) :
    prodFin3 f ≫ fstFin3 A = fstFin3 B ≫ f :=
  catHom_ext (fun _ => rfl) (fun _ => eqToHom_rfl_wrap _)

private lemma prodFin3_snd {B A : Cat.{0, 0}} (f : B ⟶ A) :
    prodFin3 f ≫ sndFin3 A = sndFin3 B :=
  catHom_ext (fun _ => rfl) (fun _ => eqToHom_rfl_wrap _)

private def prodFin3ExpPbIso {B A : Cat.{0, 0}} (f : B ⟶ A) :
    Cat.of (ExpPb (fstFin3 A) f) ≅ Cat.of (↑B × Fin 3) where
  hom := Functor.toCatHom
    { obj := fun s => (s.snd, s.fst.2)
      map := fun u => (u.snd, u.fst.2)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  inv := expPbLift (prodFin3 f) (fstFin3 B) (prodFin3_fst f)
  hom_inv_id := expPb_hom_ext
    (catHom_ext (fun s => Prod.ext s.eq.symm rfl) (fun {s t} u => by
      let s0 : ExpPb (fstFin3 A) f := s
      let t0 : ExpPb (fstFin3 A) f := t
      let u0 : ExpPbHom s0 t0 := u
      have hs : (f.toFunctor.obj s0.snd, s0.fst.2) = s0.fst := Prod.ext s0.eq.symm rfl
      have ht : t0.fst = (f.toFunctor.obj t0.snd, t0.fst.2) := Prod.ext t0.eq rfl
      change (f.toFunctor.map u0.snd, u0.fst.2) = eqToHom hs ≫ u0.fst ≫ eqToHom ht
      rw [prod_eqToHom hs, prod_eqToHom ht]
      apply Prod.ext
      · have hmeq : u0.fst.1 = eqToHom s0.eq ≫ f.toFunctor.map u0.snd ≫ eqToHom t0.eq.symm :=
          u0.map_eq
        change f.toFunctor.map u0.snd = eqToHom s0.eq.symm ≫ u0.fst.1 ≫ eqToHom t0.eq
        rw [hmeq]
        exact (eqToHom_conj_cancel s0.eq t0.eq.symm _).symm
      · exact Subsingleton.elim _ _))
    (catHom_ext (fun _ => rfl) (fun _ => eqToHom_rfl_wrap _))
  inv_hom_id := catHom_ext (fun _ => rfl) (fun _ => eqToHom_rfl_wrap _)

private noncomputable def overPullbackFstIso {B A : Cat.{0, 0}} (f : B ⟶ A) :
    (Over.pullback f).obj (Over.mk (fstFin3 A)) ≅ Over.mk (fstFin3 B) :=
  overPullbackIso f (Over.mk (fstFin3 A)) ≪≫
    Over.isoMk (prodFin3ExpPbIso f) (catHom_ext (fun _ => rfl) (fun _ => eqToHom_rfl_wrap _))

private noncomputable def pi3ToB3 {B A : Cat.{0, 0}} (f : B ⟶ A)
    (E : Over (Cat.of (↑B × Fin 3))) :
    Over.mk (E.hom ≫ fstFin3 B) ⟶ (Over.pullback f).obj (Over.mk (fstFin3 A)) :=
  Over.homMk (V := Over.mk (fstFin3 B)) E.hom rfl ≫ (overPullbackFstIso f).inv

private def pi3MapB {B : Cat.{0, 0}} {E₁ E₂ : Over (Cat.of (↑B × Fin 3))} (g : E₁ ⟶ E₂) :
    Over.mk (E₁.hom ≫ fstFin3 B) ⟶ Over.mk (E₂.hom ≫ fstFin3 B) :=
  Over.homMk g.left (by
    change g.left ≫ E₂.hom ≫ fstFin3 B = E₁.hom ≫ fstFin3 B
    rw [← Category.assoc, Over.w g])

private lemma pi3MapB_toB3 {B A : Cat.{0, 0}} (f : B ⟶ A)
    {E₁ E₂ : Over (Cat.of (↑B × Fin 3))} (g : E₁ ⟶ E₂) :
    pi3MapB g ≫ pi3ToB3 f E₂ = pi3ToB3 f E₁ := by
  dsimp [pi3MapB, pi3ToB3]
  rw [← Category.assoc]
  congr 1
  apply Over.OverMorphism.ext
  exact Over.w g

private lemma pi3Map_cond {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi : Over B ⥤ Over A} (adj : Over.pullback f ⊣ Pi)
    {E₁ E₂ : Over (Cat.of (↑B × Fin 3))} (g : E₁ ⟶ E₂) :
    expPbFst (adj.unit.app (Over.mk (fstFin3 A))).left (Pi.map (pi3ToB3 f E₁)).left ≫
      (adj.unit.app (Over.mk (fstFin3 A))).left =
    (expPbSnd (adj.unit.app (Over.mk (fstFin3 A))).left (Pi.map (pi3ToB3 f E₁)).left ≫
      (Pi.map (pi3MapB g)).left) ≫ (Pi.map (pi3ToB3 f E₂)).left := by
  rw [Category.assoc, ← Over.comp_left, ← Pi.map_comp, pi3MapB_toB3]
  exact expPb_w _ _

private noncomputable def pi3Map {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi : Over B ⥤ Over A} (adj : Over.pullback f ⊣ Pi)
    {E₁ E₂ : Over (Cat.of (↑B × Fin 3))} (g : E₁ ⟶ E₂) :
    Over.mk (expPbFst (adj.unit.app (Over.mk (fstFin3 A))).left (Pi.map (pi3ToB3 f E₁)).left) ⟶
    Over.mk (expPbFst (adj.unit.app (Over.mk (fstFin3 A))).left (Pi.map (pi3ToB3 f E₂)).left) :=
  Over.homMk
    (expPbLift
      (expPbFst (adj.unit.app (Over.mk (fstFin3 A))).left (Pi.map (pi3ToB3 f E₁)).left)
      (expPbSnd (adj.unit.app (Over.mk (fstFin3 A))).left (Pi.map (pi3ToB3 f E₁)).left ≫
        (Pi.map (pi3MapB g)).left)
      (pi3Map_cond adj g))
    (expPbLift_fst _ _ (pi3Map_cond adj g))

private lemma pi3Map_fst {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi : Over B ⥤ Over A} (adj : Over.pullback f ⊣ Pi)
    {E₁ E₂ : Over (Cat.of (↑B × Fin 3))} (g : E₁ ⟶ E₂) :
    (pi3Map adj g).left ≫
      expPbFst (adj.unit.app (Over.mk (fstFin3 A))).left (Pi.map (pi3ToB3 f E₂)).left =
      expPbFst (adj.unit.app (Over.mk (fstFin3 A))).left (Pi.map (pi3ToB3 f E₁)).left :=
  expPbLift_fst _ _ (pi3Map_cond adj g)

private lemma pi3Map_snd {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi : Over B ⥤ Over A} (adj : Over.pullback f ⊣ Pi)
    {E₁ E₂ : Over (Cat.of (↑B × Fin 3))} (g : E₁ ⟶ E₂) :
    (pi3Map adj g).left ≫
      expPbSnd (adj.unit.app (Over.mk (fstFin3 A))).left (Pi.map (pi3ToB3 f E₂)).left =
      expPbSnd (adj.unit.app (Over.mk (fstFin3 A))).left (Pi.map (pi3ToB3 f E₁)).left ≫
        (Pi.map (pi3MapB g)).left :=
  expPbLift_snd _ _ (pi3Map_cond adj g)

private noncomputable def pi3OfAdj {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi : Over B ⥤ Over A} (adj : Over.pullback f ⊣ Pi) :
    Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3)) where
  obj E := Over.mk (expPbFst (adj.unit.app (Over.mk (fstFin3 A))).left (Pi.map (pi3ToB3 f E)).left)
  map g := pi3Map adj g
  map_id E := by
    apply Over.OverMorphism.ext
    apply expPb_hom_ext
    · rw [pi3Map_fst, Over.id_left, Category.id_comp]
    · rw [pi3Map_snd, Over.id_left, Category.id_comp]
      have hid : pi3MapB (𝟙 E) = 𝟙 _ := by apply Over.OverMorphism.ext; rfl
      rw [hid, Pi.map_id]; simp
  map_comp {E₁ E₂ E₃} g₁ g₂ := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left]
    apply expPb_hom_ext
    · rw [pi3Map_fst, Category.assoc, pi3Map_fst, pi3Map_fst]
    · have hcomp : pi3MapB (g₁ ≫ g₂) = pi3MapB g₁ ≫ pi3MapB g₂ := by
        apply Over.OverMorphism.ext; rfl
      rw [pi3Map_snd, Category.assoc, pi3Map_snd, ← Category.assoc, pi3Map_snd, Category.assoc,
        ← Over.comp_left, ← Pi.map_comp, hcomp]

private def expPbProd3Iso {B A : Cat.{0, 0}} (f : B ⟶ A) (X : Over (Cat.of (↑A × Fin 3))) :
    Cat.of (ExpPb X.hom (prodFin3 f)) ≅ Cat.of (ExpPb (X.hom ≫ fstFin3 A) f) where
  hom := expPbLift
    (expPbFst X.hom (prodFin3 f))
    (expPbSnd X.hom (prodFin3 f) ≫ fstFin3 B)
    (by rw [← Category.assoc, expPb_w, Category.assoc, prodFin3_fst, Category.assoc])
  inv := expPbLift
    (expPbFst (X.hom ≫ fstFin3 A) f)
    (Functor.toCatHom
      { obj := fun s => (s.snd, (X.hom.toFunctor.obj s.fst).2)
        map := fun u => (u.snd, (X.hom.toFunctor.map u.fst).2)
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl })
    (catHom_ext
      (fun s => Prod.ext s.eq rfl)
      (fun {s t} u => by
        let s0 : ExpPb (X.hom ≫ fstFin3 A) f := s
        let t0 : ExpPb (X.hom ≫ fstFin3 A) f := t
        let u0 : ExpPbHom s0 t0 := u
        let xs : ↑A × Fin 3 := X.hom.toFunctor.obj s0.fst
        let xt : ↑A × Fin 3 := X.hom.toFunctor.obj t0.fst
        have hs : xs = (f.toFunctor.obj s0.snd, xs.2) := Prod.ext s0.eq rfl
        have ht : (f.toFunctor.obj t0.snd, xt.2) = xt := Prod.ext t0.eq.symm rfl
        change (X.hom.toFunctor.map u0.fst : xs ⟶ xt) =
          eqToHom hs ≫
            ((f.toFunctor.map u0.snd, (X.hom.toFunctor.map u0.fst).2) :
              (f.toFunctor.obj s0.snd, xs.2) ⟶ (f.toFunctor.obj t0.snd, xt.2)) ≫
            eqToHom ht
        rw [prod_eqToHom hs, prod_eqToHom ht]
        apply Prod.ext
        · exact u0.map_eq
        · exact Subsingleton.elim _ _))
  hom_inv_id := expPb_hom_ext
    (by rw [Category.id_comp, Category.assoc, expPbLift_fst, expPbLift_fst])
    (by
      rw [Category.id_comp, Category.assoc, expPbLift_snd]
      refine catHom_ext (fun s => ?_) (fun {s t} u => ?_)
      · let s0 : ExpPb X.hom (prodFin3 f) := s
        let xs : ↑A × Fin 3 := X.hom.toFunctor.obj s0.fst
        let bs : ↑B × Fin 3 := s0.snd
        have heq : xs = (f.toFunctor.obj bs.1, bs.2) := s0.eq
        have h2 : xs.2 = bs.2 := congrArg _root_.Prod.snd heq
        change (bs.1, xs.2) = bs
        exact _root_.Prod.ext rfl h2
      · let s0 : ExpPb X.hom (prodFin3 f) := s
        let t0 : ExpPb X.hom (prodFin3 f) := t
        let u0 : ExpPbHom s0 t0 := u
        let xs : ↑A × Fin 3 := X.hom.toFunctor.obj s0.fst
        let xt : ↑A × Fin 3 := X.hom.toFunctor.obj t0.fst
        let bs : ↑B × Fin 3 := s0.snd
        let bt : ↑B × Fin 3 := t0.snd
        have hs2 : xs.2 = bs.2 :=
          congrArg _root_.Prod.snd (s0.eq : xs = (f.toFunctor.obj bs.1, bs.2))
        have ht2 : xt.2 = bt.2 :=
          congrArg _root_.Prod.snd (t0.eq : xt = (f.toFunctor.obj bt.1, bt.2))
        have hs : (bs.1, xs.2) = bs := _root_.Prod.ext rfl hs2
        have ht : bt = (bt.1, xt.2) := _root_.Prod.ext rfl ht2.symm
        change ((u0.snd.1, (X.hom.toFunctor.map u0.fst).2) : (bs.1, xs.2) ⟶ (bt.1, xt.2)) =
          eqToHom hs ≫ (u0.snd : bs ⟶ bt) ≫ eqToHom ht
        rw [prod_eqToHom hs, prod_eqToHom ht]
        apply Prod.ext
        · exact eqToHom_rfl_wrap u0.snd.1
        · exact Subsingleton.elim _ _)
  inv_hom_id := expPb_hom_ext
    (by rw [Category.id_comp, Category.assoc, expPbLift_fst, expPbLift_fst])
    (by
      rw [Category.id_comp, Category.assoc, expPbLift_snd, ← Category.assoc, expPbLift_snd]
      exact catHom_ext (fun _ => rfl) (fun _ => eqToHom_rfl_wrap _))

private noncomputable def hpbIso {B A : Cat.{0, 0}} (f : B ⟶ A) (X : Over (Cat.of (↑A × Fin 3))) :
    ((Over.pullback (prodFin3 f)).obj X).left ≅
      ((Over.pullback f).obj (Over.mk (X.hom ≫ fstFin3 A))).left :=
  (Over.forget _).mapIso (overPullbackIso (prodFin3 f) X) ≪≫
    expPbProd3Iso f X ≪≫
    (Over.forget _).mapIso (overPullbackIso f (Over.mk (X.hom ≫ fstFin3 A))).symm

private lemma hpbIso_hom {B A : Cat.{0, 0}} (f : B ⟶ A) (X : Over (Cat.of (↑A × Fin 3))) :
    (hpbIso f X).hom = (overPullbackIso (prodFin3 f) X).hom.left ≫
      (expPbProd3Iso f X).hom ≫
      (overPullbackIso f (Over.mk (X.hom ≫ fstFin3 A))).inv.left := rfl

private lemma hpbIso_fst {B A : Cat.{0, 0}} (f : B ⟶ A) (X : Over (Cat.of (↑A × Fin 3))) :
    (hpbIso f X).hom ≫ Limits.pullback.fst (X.hom ≫ fstFin3 A) f =
      Limits.pullback.fst X.hom (prodFin3 f) := by
  rw [hpbIso_hom, Category.assoc, Category.assoc]
  have h1 : (overPullbackIso f (Over.mk (X.hom ≫ fstFin3 A))).inv.left ≫
      Limits.pullback.fst (X.hom ≫ fstFin3 A) f = expPbFst (X.hom ≫ fstFin3 A) f := by
    have h0 : (overPullbackIso f (Over.mk (X.hom ≫ fstFin3 A))).hom.left ≫
        expPbFst (X.hom ≫ fstFin3 A) f = Limits.pullback.fst (X.hom ≫ fstFin3 A) f :=
      overPullbackIso_hom_fst f (Over.mk (X.hom ≫ fstFin3 A))
    rw [← h0, ← Category.assoc]
    have : (overPullbackIso f (Over.mk (X.hom ≫ fstFin3 A))).inv.left ≫
        (overPullbackIso f (Over.mk (X.hom ≫ fstFin3 A))).hom.left = 𝟙 _ := by
      rw [← Over.comp_left, Iso.inv_hom_id]; rfl
    rw [this, Category.id_comp]
  rw [h1]
  dsimp only [expPbProd3Iso]
  rw [expPbLift_fst, overPullbackIso_hom_fst]

private lemma hpbIso_snd {B A : Cat.{0, 0}} (f : B ⟶ A) (X : Over (Cat.of (↑A × Fin 3))) :
    (hpbIso f X).hom ≫ Limits.pullback.snd (X.hom ≫ fstFin3 A) f =
      Limits.pullback.snd X.hom (prodFin3 f) ≫ fstFin3 B := by
  rw [hpbIso_hom, Category.assoc, Category.assoc]
  have h1 : (overPullbackIso f (Over.mk (X.hom ≫ fstFin3 A))).inv.left ≫
      Limits.pullback.snd (X.hom ≫ fstFin3 A) f = expPbSnd (X.hom ≫ fstFin3 A) f :=
    Over.w (overPullbackIso f (Over.mk (X.hom ≫ fstFin3 A))).inv
  rw [h1]
  dsimp only [expPbProd3Iso]
  rw [expPbLift_snd, ← Category.assoc]
  have h2 : (overPullbackIso (prodFin3 f) X).hom.left ≫ expPbSnd X.hom (prodFin3 f) =
      Limits.pullback.snd X.hom (prodFin3 f) :=
    Over.w (overPullbackIso (prodFin3 f) X).hom
  rw [h2]

private lemma hpbIso_map {B A : Cat.{0, 0}} (f : B ⟶ A) (X : Over (Cat.of (↑A × Fin 3))) :
    (hpbIso f X).hom ≫ ((Over.pullback f).map (Over.homMk (V := Over.mk (fstFin3 A)) X.hom rfl :
      Over.mk (X.hom ≫ fstFin3 A) ⟶ Over.mk (fstFin3 A))).left ≫ (overPullbackFstIso f).hom.left =
      Limits.pullback.snd X.hom (prodFin3 f) := by
  have h0f : (overPullbackIso f (Over.mk (fstFin3 A))).hom.left ≫ expPbFst (fstFin3 A) f =
      Limits.pullback.fst (fstFin3 A) f := overPullbackIso_hom_fst f (Over.mk (fstFin3 A))
  have h0s : (overPullbackIso f (Over.mk (fstFin3 A))).hom.left ≫ expPbSnd (fstFin3 A) f =
      Limits.pullback.snd (fstFin3 A) f := Over.w (overPullbackIso f (Over.mk (fstFin3 A))).hom
  have h_l : (hpbIso f X).hom ≫ ((Over.pullback f).map
      (Over.homMk (V := Over.mk (fstFin3 A)) X.hom rfl :
        Over.mk (X.hom ≫ fstFin3 A) ⟶ Over.mk (fstFin3 A))).left ≫
      (overPullbackIso f (Over.mk (fstFin3 A))).hom.left ≫ expPbFst (fstFin3 A) f =
      Limits.pullback.fst X.hom (prodFin3 f) ≫ X.hom := by
    have hmap_fst : ((Over.pullback f).map (Over.homMk (V := Over.mk (fstFin3 A)) X.hom rfl :
        Over.mk (X.hom ≫ fstFin3 A) ⟶ Over.mk (fstFin3 A))).left ≫
        Limits.pullback.fst (fstFin3 A) f =
        Limits.pullback.fst (X.hom ≫ fstFin3 A) f ≫ X.hom :=
      Limits.pullback.lift_fst _ _ _
    rw [h0f, hmap_fst, ← Category.assoc, hpbIso_fst]
  have h_r : (hpbIso f X).hom ≫ ((Over.pullback f).map
      (Over.homMk (V := Over.mk (fstFin3 A)) X.hom rfl :
        Over.mk (X.hom ≫ fstFin3 A) ⟶ Over.mk (fstFin3 A))).left ≫
      (overPullbackIso f (Over.mk (fstFin3 A))).hom.left ≫ expPbSnd (fstFin3 A) f =
      Limits.pullback.snd X.hom (prodFin3 f) ≫ fstFin3 B := by
    have hmap_snd : ((Over.pullback f).map (Over.homMk (V := Over.mk (fstFin3 A)) X.hom rfl :
        Over.mk (X.hom ≫ fstFin3 A) ⟶ Over.mk (fstFin3 A))).left ≫
        Limits.pullback.snd (fstFin3 A) f =
        Limits.pullback.snd (X.hom ≫ fstFin3 A) f :=
      Over.w ((Over.pullback f).map (Over.homMk (V := Over.mk (fstFin3 A)) X.hom rfl :
        Over.mk (X.hom ≫ fstFin3 A) ⟶ Over.mk (fstFin3 A)))
    rw [h0s, hmap_snd, hpbIso_snd]
  have h_eq : (hpbIso f X).hom ≫ ((Over.pullback f).map
      (Over.homMk (V := Over.mk (fstFin3 A)) X.hom rfl :
        Over.mk (X.hom ≫ fstFin3 A) ⟶ Over.mk (fstFin3 A))).left ≫
      (overPullbackIso f (Over.mk (fstFin3 A))).hom.left =
      Limits.pullback.snd X.hom (prodFin3 f) ≫ (prodFin3ExpPbIso f).inv := by
    apply expPb_hom_ext
    · change ((hpbIso f X).hom ≫ _ ≫ _) ≫ expPbFst (fstFin3 A) f =
        (Limits.pullback.snd X.hom (prodFin3 f) ≫
          expPbLift (prodFin3 f) (fstFin3 B) (prodFin3_fst f)) ≫
          expPbFst (fstFin3 A) f
      rw [Category.assoc, Category.assoc, h_l, Category.assoc, expPbLift_fst]
      exact Limits.pullback.condition (f := X.hom) (g := prodFin3 f)
    · change ((hpbIso f X).hom ≫ _ ≫ _) ≫ expPbSnd (fstFin3 A) f =
        (Limits.pullback.snd X.hom (prodFin3 f) ≫
          expPbLift (prodFin3 f) (fstFin3 B) (prodFin3_fst f)) ≫
          expPbSnd (fstFin3 A) f
      rw [Category.assoc, Category.assoc, h_r, Category.assoc, expPbLift_snd]
  change (hpbIso f X).hom ≫ ((Over.pullback f).map _).left ≫
    ((overPullbackIso f (Over.mk (fstFin3 A))).hom.left ≫ (prodFin3ExpPbIso f).hom) = _
  rw [← Category.assoc ((Over.pullback f).map _).left, ← Category.assoc, h_eq, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private lemma adj_symm_comp_unit {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {X Y : C} (u : X ⟶ Y) :
    (adj.homEquiv X (F.obj Y)).symm (u ≫ adj.unit.app Y) = F.map u := by
  rw [Adjunction.homEquiv_symm_apply, F.map_comp, Category.assoc, adj.left_triangle_components,
    Category.comp_id]

private noncomputable def pi3GB {B A : Cat.{0, 0}} {f : B ⟶ A}
    {X : Over (Cat.of (↑A × Fin 3))} {E : Over (Cat.of (↑B × Fin 3))}
    (g : (Over.pullback (prodFin3 f)).obj X ⟶ E) :
    (Over.pullback f).obj (Over.mk (X.hom ≫ fstFin3 A)) ⟶ Over.mk (E.hom ≫ fstFin3 B) :=
  Over.homMk ((hpbIso f X).inv ≫ g.left) (by
    change ((hpbIso f X).inv ≫ g.left) ≫ E.hom ≫ fstFin3 B =
      Limits.pullback.snd (X.hom ≫ fstFin3 A) f
    rw [Category.assoc, ← Category.assoc g.left, Over.w g]
    change (hpbIso f X).inv ≫ Limits.pullback.snd X.hom (prodFin3 f) ≫ fstFin3 B = _
    rw [← hpbIso_snd f X, ← Category.assoc, Iso.inv_hom_id, Category.id_comp])

private lemma pi3ToFun_cond {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi : Over B ⥤ Over A} (adj : Over.pullback f ⊣ Pi)
    (X : Over (Cat.of (↑A × Fin 3))) (E : Over (Cat.of (↑B × Fin 3)))
    (g : (Over.pullback (prodFin3 f)).obj X ⟶ E) :
    X.hom ≫ (adj.unit.app (Over.mk (fstFin3 A))).left =
      (adj.homEquiv _ _ (pi3GB g)).left ≫ (Pi.map (pi3ToB3 f E)).left := by
  let eToB3 := pi3ToB3 f E
  let unitA := adj.unit.app (Over.mk (fstFin3 A))
  let v := adj.homEquiv _ _ (pi3GB g)
  let xMap : Over.mk (X.hom ≫ fstFin3 A) ⟶ Over.mk (fstFin3 A) :=
    Over.homMk (V := Over.mk (fstFin3 A)) X.hom rfl
  have hv : xMap ≫ unitA = v ≫ Pi.map eToB3 := by
    apply (adj.homEquiv _ _).symm.injective
    rw [adj_symm_comp_unit adj, adj.homEquiv_naturality_right_symm, Equiv.symm_apply_apply]
    apply Over.OverMorphism.ext
    change ((Over.pullback f).map xMap).left =
      ((hpbIso f X).inv ≫ g.left) ≫ (E.hom ≫ (overPullbackFstIso f).inv.left)
    rw [Category.assoc, ← Category.assoc g.left, Over.w g]
    change ((Over.pullback f).map xMap).left =
      (hpbIso f X).inv ≫ Limits.pullback.snd X.hom (prodFin3 f) ≫ (overPullbackFstIso f).inv.left
    have h2 : ((Over.pullback f).map xMap).left ≫ (overPullbackFstIso f).hom.left =
        (hpbIso f X).inv ≫ Limits.pullback.snd X.hom (prodFin3 f) := by
      rw [← hpbIso_map f X, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    calc ((Over.pullback f).map xMap).left
        = (((Over.pullback f).map xMap).left ≫ (overPullbackFstIso f).hom.left) ≫
            (overPullbackFstIso f).inv.left := by
          rw [Category.assoc, ← Over.comp_left, Iso.hom_inv_id]; simp
      _ = ((hpbIso f X).inv ≫ Limits.pullback.snd X.hom (prodFin3 f)) ≫
            (overPullbackFstIso f).inv.left := by rw [h2]
      _ = (hpbIso f X).inv ≫ Limits.pullback.snd X.hom (prodFin3 f) ≫
            (overPullbackFstIso f).inv.left := Category.assoc _ _ _
  exact congrArg CommaMorphism.left hv

private noncomputable def pi3ToFun {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi : Over B ⥤ Over A} (adj : Over.pullback f ⊣ Pi)
    (X : Over (Cat.of (↑A × Fin 3))) (E : Over (Cat.of (↑B × Fin 3)))
    (g : (Over.pullback (prodFin3 f)).obj X ⟶ E) : X ⟶ (pi3OfAdj adj).obj E :=
  Over.homMk (expPbLift X.hom (adj.homEquiv _ _ (pi3GB g)).left (pi3ToFun_cond adj X E g))
    (expPbLift_fst _ _ (pi3ToFun_cond adj X E g))

private lemma pi3ToFun_fst {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi : Over B ⥤ Over A} (adj : Over.pullback f ⊣ Pi)
    (X : Over (Cat.of (↑A × Fin 3))) (E : Over (Cat.of (↑B × Fin 3)))
    (g : (Over.pullback (prodFin3 f)).obj X ⟶ E) :
    (pi3ToFun adj X E g).left ≫
      expPbFst (adj.unit.app (Over.mk (fstFin3 A))).left (Pi.map (pi3ToB3 f E)).left = X.hom :=
  expPbLift_fst _ _ (pi3ToFun_cond adj X E g)

private lemma pi3ToFun_snd {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi : Over B ⥤ Over A} (adj : Over.pullback f ⊣ Pi)
    (X : Over (Cat.of (↑A × Fin 3))) (E : Over (Cat.of (↑B × Fin 3)))
    (g : (Over.pullback (prodFin3 f)).obj X ⟶ E) :
    (pi3ToFun adj X E g).left ≫
      expPbSnd (adj.unit.app (Over.mk (fstFin3 A))).left (Pi.map (pi3ToB3 f E)).left =
      (adj.homEquiv _ _ (pi3GB g)).left :=
  expPbLift_snd _ _ (pi3ToFun_cond adj X E g)

private noncomputable def pi3VOfK {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi : Over B ⥤ Over A} (adj : Over.pullback f ⊣ Pi)
    {X : Over (Cat.of (↑A × Fin 3))} {E : Over (Cat.of (↑B × Fin 3))}
    (k : X ⟶ (pi3OfAdj adj).obj E) :
    Over.mk (X.hom ≫ fstFin3 A) ⟶ Pi.obj (Over.mk (E.hom ≫ fstFin3 B)) :=
  let unitA := adj.unit.app (Over.mk (fstFin3 A))
  let eToB3 := pi3ToB3 f E
  let kl : X.left ⟶ Cat.of (ExpPb unitA.left (Pi.map eToB3).left) := k.left
  Over.homMk (kl ≫ expPbSnd unitA.left (Pi.map eToB3).left) (by
    have hk : kl ≫ expPbFst unitA.left (Pi.map eToB3).left = X.hom := Over.w k
    have hw := Over.w (Pi.map eToB3)
    have hpb := expPb_w unitA.left (Pi.map eToB3).left
    have hu : unitA.left ≫ (Pi.obj ((Over.pullback f).obj (Over.mk (fstFin3 A)))).hom =
        fstFin3 A := Over.w unitA
    change (kl ≫ expPbSnd unitA.left (Pi.map eToB3).left) ≫
        (Pi.obj (Over.mk (E.hom ≫ fstFin3 B))).hom = X.hom ≫ fstFin3 A
    calc (kl ≫ expPbSnd unitA.left (Pi.map eToB3).left) ≫
          (Pi.obj (Over.mk (E.hom ≫ fstFin3 B))).hom
        = kl ≫ (expPbSnd unitA.left (Pi.map eToB3).left ≫ (Pi.map eToB3).left) ≫
            (Pi.obj ((Over.pullback f).obj (Over.mk (fstFin3 A)))).hom := by
          rw [Category.assoc, Category.assoc, hw]
      _ = kl ≫ (expPbFst unitA.left (Pi.map eToB3).left ≫ unitA.left) ≫
            (Pi.obj ((Over.pullback f).obj (Over.mk (fstFin3 A)))).hom := by
          rw [← hpb]
      _ = (kl ≫ expPbFst unitA.left (Pi.map eToB3).left) ≫ fstFin3 A := by
          rw [Category.assoc, Category.assoc, hu]
      _ = X.hom ≫ fstFin3 A := by rw [hk])

private noncomputable def pi3InvFun {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi : Over B ⥤ Over A} (adj : Over.pullback f ⊣ Pi)
    (X : Over (Cat.of (↑A × Fin 3))) (E : Over (Cat.of (↑B × Fin 3)))
    (k : X ⟶ (pi3OfAdj adj).obj E) : (Over.pullback (prodFin3 f)).obj X ⟶ E :=
  let unitA := adj.unit.app (Over.mk (fstFin3 A))
  let eToB3 := pi3ToB3 f E
  let kl : X.left ⟶ Cat.of (ExpPb unitA.left (Pi.map eToB3).left) := k.left
  let v := pi3VOfK adj k
  let w := (adj.homEquiv _ _).symm v
  have hw_eq : (hpbIso f X).hom ≫ w.left ≫ E.hom = Limits.pullback.snd X.hom (prodFin3 f) := by
    have hk : kl ≫ expPbFst unitA.left (Pi.map eToB3).left = X.hom := Over.w k
    let xMap : Over.mk (X.hom ≫ fstFin3 A) ⟶ Over.mk (fstFin3 A) :=
      Over.homMk (V := Over.mk (fstFin3 A)) X.hom rfl
    have h1 : v ≫ Pi.map eToB3 = xMap ≫ unitA := by
      apply Over.OverMorphism.ext
      change (kl ≫ expPbSnd unitA.left (Pi.map eToB3).left) ≫ (Pi.map eToB3).left =
        X.hom ≫ unitA.left
      rw [Category.assoc, ← expPb_w, ← Category.assoc, hk]
    have h2 := congrArg (adj.homEquiv _ _).symm h1
    rw [adj.homEquiv_naturality_right_symm, adj_symm_comp_unit adj] at h2
    have h3 := congrArg CommaMorphism.left h2
    change w.left ≫ E.hom ≫ (overPullbackFstIso f).inv.left =
      ((Over.pullback f).map xMap).left at h3
    calc (hpbIso f X).hom ≫ w.left ≫ E.hom
        = (hpbIso f X).hom ≫ (w.left ≫ E.hom ≫ (overPullbackFstIso f).inv.left) ≫
            (overPullbackFstIso f).hom.left := by
          simp only [Category.assoc, ← Over.comp_left, Iso.inv_hom_id]; simp
      _ = (hpbIso f X).hom ≫ ((Over.pullback f).map xMap).left ≫
            (overPullbackFstIso f).hom.left := by rw [h3]
      _ = Limits.pullback.snd X.hom (prodFin3 f) := hpbIso_map f X
  Over.homMk ((hpbIso f X).hom ≫ w.left) (by
    change ((hpbIso f X).hom ≫ w.left) ≫ E.hom = Limits.pullback.snd X.hom (prodFin3 f)
    rw [Category.assoc, hw_eq])

private noncomputable def pi3AdjOfAdj {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi : Over B ⥤ Over A} (adj : Over.pullback f ⊣ Pi) :
    Over.pullback (prodFin3 f) ⊣ pi3OfAdj adj :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X E =>
        { toFun := pi3ToFun adj X E
          invFun := pi3InvFun adj X E
          left_inv := fun g => by
            apply Over.OverMorphism.ext
            have hveq : pi3VOfK adj (pi3ToFun adj X E g) = adj.homEquiv _ _ (pi3GB g) := by
              apply Over.OverMorphism.ext
              exact pi3ToFun_snd adj X E g
            change (hpbIso f X).hom ≫
              ((adj.homEquiv _ _).symm (pi3VOfK adj (pi3ToFun adj X E g))).left =
              g.left
            rw [hveq, Equiv.symm_apply_apply]
            change (hpbIso f X).hom ≫ (hpbIso f X).inv ≫ g.left = g.left
            rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
          right_inv := fun k => by
            apply Over.OverMorphism.ext
            apply expPb_hom_ext
            · exact (pi3ToFun_fst adj X E (pi3InvFun adj X E k)).trans (Over.w k).symm
            · refine (pi3ToFun_snd adj X E (pi3InvFun adj X E k)).trans ?_
              have hgeq : pi3GB (pi3InvFun adj X E k) =
                (adj.homEquiv _ _).symm (pi3VOfK adj k) := by
                apply Over.OverMorphism.ext
                change (hpbIso f X).inv ≫ (hpbIso f X).hom ≫ _ = _
                rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
              change (adj.homEquiv _ _ (pi3GB (pi3InvFun adj X E k))).left = (pi3VOfK adj k).left
              rw [hgeq, Equiv.apply_symm_apply] }
      homEquiv_naturality_left_symm := fun {X' X E} u k => by
        apply Over.OverMorphism.ext
        let uA : Over.mk (X'.hom ≫ fstFin3 A) ⟶ Over.mk (X.hom ≫ fstFin3 A) :=
          Over.homMk u.left (by
            change u.left ≫ X.hom ≫ fstFin3 A = X'.hom ≫ fstFin3 A
            rw [← Category.assoc, Over.w u])
        have hpb_nat : ((Over.pullback (prodFin3 f)).map u).left ≫ (hpbIso f X).hom =
            (hpbIso f X').hom ≫ ((Over.pullback f).map uA).left := by
          apply Limits.pullback.hom_ext
          · change (((Over.pullback (prodFin3 f)).map u).left ≫ (hpbIso f X).hom) ≫
                Limits.pullback.fst (X.hom ≫ fstFin3 A) f =
              ((hpbIso f X').hom ≫ ((Over.pullback f).map uA).left) ≫
                Limits.pullback.fst (X.hom ≫ fstFin3 A) f
            rw [Category.assoc, hpbIso_fst, Category.assoc]
            have hf1 : ((Over.pullback (prodFin3 f)).map u).left ≫
                Limits.pullback.fst X.hom (prodFin3 f) =
                Limits.pullback.fst X'.hom (prodFin3 f) ≫ u.left := Limits.pullback.lift_fst _ _ _
            have hf2 : ((Over.pullback f).map uA).left ≫
                Limits.pullback.fst (X.hom ≫ fstFin3 A) f =
                Limits.pullback.fst (X'.hom ≫ fstFin3 A) f ≫ u.left :=
              Limits.pullback.lift_fst _ _ _
            rw [hf1, hf2, ← Category.assoc, hpbIso_fst]
          · change (((Over.pullback (prodFin3 f)).map u).left ≫ (hpbIso f X).hom) ≫
                Limits.pullback.snd (X.hom ≫ fstFin3 A) f =
              ((hpbIso f X').hom ≫ ((Over.pullback f).map uA).left) ≫
                Limits.pullback.snd (X.hom ≫ fstFin3 A) f
            rw [Category.assoc, hpbIso_snd, Category.assoc]
            have hs1 : ((Over.pullback (prodFin3 f)).map u).left ≫
                Limits.pullback.snd X.hom (prodFin3 f) =
                Limits.pullback.snd X'.hom (prodFin3 f) :=
              Over.w ((Over.pullback (prodFin3 f)).map u)
            have hs2 : ((Over.pullback f).map uA).left ≫
                Limits.pullback.snd (X.hom ≫ fstFin3 A) f =
                Limits.pullback.snd (X'.hom ≫ fstFin3 A) f := Over.w ((Over.pullback f).map uA)
            rw [← Category.assoc, hs1, hs2, hpbIso_snd]
        have hv : pi3VOfK adj (u ≫ k) = uA ≫ pi3VOfK adj k := by
          apply Over.OverMorphism.ext; exact Category.assoc _ _ _
        change (hpbIso f X').hom ≫ ((adj.homEquiv _ _).symm (pi3VOfK adj (u ≫ k))).left =
          ((Over.pullback (prodFin3 f)).map u).left ≫
            (hpbIso f X).hom ≫ ((adj.homEquiv _ _).symm (pi3VOfK adj k)).left
        rw [hv, adj.homEquiv_naturality_left_symm, Over.comp_left, ← Category.assoc, ← hpb_nat,
          Category.assoc]
      homEquiv_naturality_right := fun {X E E'} g k => by
        apply Over.OverMorphism.ext
        rw [Over.comp_left]
        apply expPb_hom_ext
        · exact (pi3ToFun_fst adj X E' (g ≫ k)).trans
            (((Category.assoc (pi3ToFun adj X E g).left (pi3Map adj k).left _).trans
              ((congrArg ((pi3ToFun adj X E g).left ≫ ·) (pi3Map_fst adj k)).trans
                (pi3ToFun_fst adj X E g))).symm)
        · have hg : pi3GB (g ≫ k) = pi3GB g ≫ pi3MapB k := by
            apply Over.OverMorphism.ext; exact (Category.assoc _ _ _).symm
          have hL : (pi3ToFun adj X E' (g ≫ k)).left ≫
              expPbSnd (adj.unit.app (Over.mk (fstFin3 A))).left (Pi.map (pi3ToB3 f E')).left =
              (adj.homEquiv _ _ (pi3GB g)).left ≫ (Pi.map (pi3MapB k)).left := by
            refine (pi3ToFun_snd adj X E' (g ≫ k)).trans ?_
            rw [hg, adj.homEquiv_naturality_right]; rfl
          have hR : ((pi3ToFun adj X E g).left ≫ (pi3Map adj k).left) ≫
              expPbSnd (adj.unit.app (Over.mk (fstFin3 A))).left (Pi.map (pi3ToB3 f E')).left =
              (adj.homEquiv _ _ (pi3GB g)).left ≫ (Pi.map (pi3MapB k)).left := by
            refine (Category.assoc (pi3ToFun adj X E g).left (pi3Map adj k).left _).trans ?_
            refine (congrArg ((pi3ToFun adj X E g).left ≫ ·) (pi3Map_snd adj k)).trans ?_
            refine (Category.assoc (pi3ToFun adj X E g).left _ _).symm.trans ?_
            exact congrArg (· ≫ (Pi.map (pi3MapB k)).left) (pi3ToFun_snd adj X E g)
          exact hL.trans hR.symm }

private lemma exists_pi3_of_isLeftAdjoint {B A : Cat.{0, 0}} (f : B ⟶ A)
    (hf : (Over.pullback f).IsLeftAdjoint) :
    ∃ Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3)),
      Nonempty (Over.pullback (prodFin3 f) ⊣ Pi3) := by
  have := hf
  exact ⟨pi3OfAdj (Adjunction.ofIsLeftAdjoint (Over.pullback f)),
    ⟨pi3AdjOfAdj (Adjunction.ofIsLeftAdjoint (Over.pullback f))⟩⟩

/-! ### Chunk 2b: Adjunction Computation Engine and Conduche Factorization Lifting -/

private lemma discrete_hom_eq {α : Type*} {x y : Discrete α} (u v : x ⟶ y) : u = v := by
  change ULift (PLift (x.as = y.as)) at u v
  cases u with | up h1 => cases v with | up h2 => cases h1; cases h2; rfl

private lemma catDiscrete_hom_eq {α : Type*} {x y : ↑(Cat.of (Discrete α))} (u v : x ⟶ y) :
    u = v :=
  discrete_hom_eq (x := (x : Discrete α)) (y := (y : Discrete α)) u v

private lemma fin_hom_false {n : ℕ} {k l : Fin n} (u : k ⟶ l) (h : l.val < k.val) : False := by
  have hle : k.val ≤ l.val := Fin.le_def.mp (leOfHom u)
  omega

private lemma catFin_hom_false {n : ℕ} {k l : ↑(Cat.of (Fin n))} (u : k ⟶ l)
    (h : (l : Fin n).val < (k : Fin n).val) : False :=
  fin_hom_false (k := (k : Fin n)) (l := (l : Fin n)) u h

private lemma catFin_hom_eq {n : ℕ} {k l : ↑(Cat.of (Fin n))} (u v : k ⟶ l) : u = v := by
  let k' : Fin n := k
  let l' : Fin n := l
  change ULift (PLift (k' ≤ l')) at u v
  cases u with | up h1 => cases v with | up h2 => cases h1; cases h2; rfl

private lemma catFin2_eq (k : ↑(Cat.of (Fin 2))) : k = (0 : Fin 2) ∨ k = (1 : Fin 2) := by
  change Fin 2 at k
  rcases k with ⟨_ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma catFin3_eq (k : ↑(Cat.of (Fin 3))) :
    k = (0 : Fin 3) ∨ k = (1 : Fin 3) ∨ k = (2 : Fin 3) := by
  change Fin 3 at k
  rcases k with ⟨_ | _ | _ | _, h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma expPb_fin_hom_false {B A : Cat.{0, 0}} {n : ℕ}
    {p : Cat.of (Fin n) ⟶ Cat.of (↑A × Fin 3)} {f : B ⟶ A}
    {k l : ↑(Cat.of (Fin n))} {s2 t2 : ↑(Cat.of (↑B × Fin 3))}
    {s3 : p.toFunctor.obj k = (prodFin3 f).toFunctor.obj s2}
    {t3 : p.toFunctor.obj l = (prodFin3 f).toFunctor.obj t2}
    (u : (⟨k, s2, s3⟩ : ExpPb p (prodFin3 f)) ⟶ ⟨l, t2, t3⟩)
    (h : (l : Fin n).val < (k : Fin n).val) : False :=
  catFin_hom_false u.fst h

private lemma eqToHom_double_wrap {C : Type*} [Category C]
    {a b c d e g : C} (h1 : a = b) (h2 : b = c) (h3 : d = e) (h4 : e = g)
    (hL : a = c) (hR : d = g) (m : c ⟶ d) :
    eqToHom h1 ≫ (eqToHom h2 ≫ m ≫ eqToHom h3) ≫ eqToHom h4 =
      eqToHom hL ≫ m ≫ eqToHom hR := by
  subst h1; subst h2; subst h3; subst h4; simp

private lemma eqToHom_wrap_eq {C : Type*} [Category C]
    {a b c d : C} (h1 : a = b) (h2 : c = d) {m₁ m₂ : b ⟶ c} (hm : m₁ = m₂) :
    eqToHom h1 ≫ m₁ ≫ eqToHom h2 = eqToHom h1 ≫ m₂ ≫ eqToHom h2 := by
  rw [hm]

private lemma catHom_map_id_eq {C D : Cat.{0, 0}} {F G : C ⟶ D} {x : ↑C}
    (hx : F.toFunctor.obj x = G.toFunctor.obj x) :
    F.toFunctor.map (𝟙 x) = eqToHom hx ≫ G.toFunctor.map (𝟙 x) ≫ eqToHom hx.symm := by
  rw [F.toFunctor.map_id, G.toFunctor.map_id]; simp

private lemma catHom_map_comp_eq {C D : Cat.{0, 0}} {F G : C ⟶ D} {x y z : ↑C}
    {u : x ⟶ y} {v : y ⟶ z}
    {hx : F.toFunctor.obj x = G.toFunctor.obj x}
    {hy : F.toFunctor.obj y = G.toFunctor.obj y}
    {hz : F.toFunctor.obj z = G.toFunctor.obj z}
    (hu : F.toFunctor.map u = eqToHom hx ≫ G.toFunctor.map u ≫ eqToHom hy.symm)
    (hv : F.toFunctor.map v = eqToHom hy ≫ G.toFunctor.map v ≫ eqToHom hz.symm) :
    F.toFunctor.map (u ≫ v) = eqToHom hx ≫ G.toFunctor.map (u ≫ v) ≫ eqToHom hz.symm := by
  rw [F.toFunctor.map_comp, G.toFunctor.map_comp, hu, hv]; simp [Category.assoc]

private def fin2_01 : ((0 : Fin 2) : ↑(Cat.of (Fin 2))) ⟶ (1 : Fin 2) :=
  homOfLE (by decide : (0 : Fin 2) ≤ 1)

private def fin3_01 : ((0 : Fin 3) : ↑(Cat.of (Fin 3))) ⟶ (1 : Fin 3) :=
  homOfLE (by decide : (0 : Fin 3) ≤ 1)

private def fin3_12 : ((1 : Fin 3) : ↑(Cat.of (Fin 3))) ⟶ (2 : Fin 3) :=
  homOfLE (by decide : (1 : Fin 3) ≤ 2)

private def fin3_02 : ((0 : Fin 3) : ↑(Cat.of (Fin 3))) ⟶ (2 : Fin 3) :=
  homOfLE (by decide : (0 : Fin 3) ≤ 2)

private lemma map_id_eqToHom_conj {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {x : C} {y : D} (h : F.obj x = y) :
    F.map (𝟙 x) = eqToHom h ≫ 𝟙 y ≫ eqToHom h.symm := by
  rw [F.map_id]; subst h; simp

private lemma id_eqToHom_conj_map_id {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {x : C} {y : D} (h : y = F.obj x) :
    𝟙 y = eqToHom h ≫ F.map (𝟙 x) ≫ eqToHom h.symm := by
  rw [F.map_id]; subst h; simp

private lemma eqToHom_double_cancel {C : Type*} [Category C] {a b c d : C}
    (h1 : a = b) (h2 : b = a) (h3 : c = d) (h4 : d = c) (m : a ⟶ c) :
    eqToHom h1 ≫ (eqToHom h2 ≫ m ≫ eqToHom h3) ≫ eqToHom h4 = m := by
  subst h1; subst h3; simp

private lemma functor_map_eqToHom_conj {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {x y z w : C} (h1 : x = y) (h2 : z = w) (m : y ⟶ z) :
    F.map (eqToHom h1 ≫ m ≫ eqToHom h2) =
      eqToHom (congrArg F.obj h1) ≫ F.map m ≫ eqToHom (congrArg F.obj h2) := by
  subst h1; subst h2; simp

private lemma eqToHom_comp_conj_prod {A : Cat.{0, 0}}
    {x₀ x₁ x₂ : ↑A × Fin 3} {a₀ a₁ a₂ : ↑A} {i j k : Fin 3}
    {α₁ : a₀ ⟶ a₁} {α₂ : a₁ ⟶ a₂} {h₁ : i ≤ j} {h₂ : j ≤ k}
    (hx₀ : x₀ = (a₀, i)) (hx₁ : x₁ = (a₁, j)) (hx₂ : x₂ = (a₂, k)) :
    (eqToHom hx₀ ≫ ((α₁, homOfLE h₁) : (a₀, i) ⟶ (a₁, j)) ≫ eqToHom hx₁.symm) ≫
      (eqToHom hx₁ ≫ ((α₂, homOfLE h₂) : (a₁, j) ⟶ (a₂, k)) ≫ eqToHom hx₂.symm) =
    eqToHom hx₀ ≫ ((α₁ ≫ α₂, homOfLE (h₁.trans h₂)) : (a₀, i) ⟶ (a₂, k)) ≫
      eqToHom hx₂.symm := by
  subst hx₀; subst hx₁; subst hx₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact _root_.Prod.ext rfl (Subsingleton.elim _ _)

private lemma map_comp_prod_over {C A : Cat.{0, 0}} (F : C ⟶ Cat.of (↑A × Fin 3))
    {s₀ s₁ s₂ : ↑C} {a₀ a₁ a₂ : ↑A} {i j k : Fin 3} {α₁ : a₀ ⟶ a₁} {α₂ : a₁ ⟶ a₂}
    {h₁ : i ≤ j} {h₂ : j ≤ k}
    (hs₀ : F.toFunctor.obj s₀ = (a₀, i)) (hs₁ : F.toFunctor.obj s₁ = (a₁, j))
    (hs₂ : F.toFunctor.obj s₂ = (a₂, k))
    {m₁ : s₀ ⟶ s₁} {m₂ : s₁ ⟶ s₂}
    (hm₁ : F.toFunctor.map m₁ = eqToHom hs₀ ≫ (α₁, homOfLE h₁) ≫ eqToHom hs₁.symm)
    (hm₂ : F.toFunctor.map m₂ = eqToHom hs₁ ≫ (α₂, homOfLE h₂) ≫ eqToHom hs₂.symm) :
    F.toFunctor.map (m₁ ≫ m₂) =
      eqToHom hs₀ ≫ (α₁ ≫ α₂, homOfLE (h₁.trans h₂)) ≫ eqToHom hs₂.symm := by
  rw [F.toFunctor.map_comp, hm₁, hm₂]
  exact eqToHom_comp_conj_prod hs₀ hs₁ hs₂

private lemma expPbProd3_fst_eq {B A J : Cat.{0, 0}} (f : B ⟶ A)
    (p : J ⟶ Cat.of (↑A × Fin 3)) {s t : ExpPb p (prodFin3 f)} (u : s ⟶ t) :
    f.toFunctor.map u.snd.1 =
      eqToHom (congrArg _root_.Prod.fst s.eq).symm ≫
        (p.toFunctor.map u.fst).1 ≫
        eqToHom (congrArg _root_.Prod.fst t.eq) := by
  let ps : ↑A × Fin 3 := p.toFunctor.obj s.fst
  let pt : ↑A × Fin 3 := p.toFunctor.obj t.fst
  have hs : ps = (f.toFunctor.obj s.snd.1, s.snd.2) := s.eq
  have ht : (f.toFunctor.obj t.snd.1, t.snd.2) = pt := t.eq.symm
  have hm : (p.toFunctor.map u.fst : ps ⟶ pt) =
      eqToHom hs ≫ (f.toFunctor.map u.snd.1, u.snd.2) ≫ eqToHom ht := u.map_eq
  rw [prod_eqToHom hs, prod_eqToHom ht] at hm
  have hf := congrArg _root_.Prod.fst hm
  dsimp at hf
  have h1 : eqToHom (congrArg _root_.Prod.fst hs).symm ≫ (p.toFunctor.map u.fst).1 ≫
      eqToHom (congrArg _root_.Prod.fst ht).symm = f.toFunctor.map u.snd.1 := by
    rw [hf]; simp [Category.assoc]
  exact h1.symm

private lemma expPbProd3_fst_hom {B A J : Cat.{0, 0}} (f : B ⟶ A)
    (p : J ⟶ Cat.of (↑A × Fin 3)) {s t : ExpPb p (prodFin3 f)} (u : s ⟶ t)
    {a₀ a₁ : ↑A} (hs : (p.toFunctor.obj s.fst).1 = a₀) (ht : (p.toFunctor.obj t.fst).1 = a₁)
    (α : a₀ ⟶ a₁)
    (hm : (p.toFunctor.map u.fst).1 = eqToHom hs ≫ α ≫ eqToHom ht.symm) :
    f.toFunctor.map u.snd.1 =
      eqToHom ((congrArg _root_.Prod.fst s.eq).symm.trans hs) ≫ α ≫
        eqToHom ((congrArg _root_.Prod.fst t.eq).symm.trans ht).symm := by
  rw [expPbProd3_fst_eq f p u, hm]
  exact eqToHom_double_wrap _ _ _ _ _ _ α

private lemma expPbProd3_fst_id {B A J : Cat.{0, 0}} (f : B ⟶ A)
    (p : J ⟶ Cat.of (↑A × Fin 3)) {s t : ExpPb p (prodFin3 f)} (u : s ⟶ t)
    {a : ↑A} (hs : (p.toFunctor.obj s.fst).1 = a) (ht : (p.toFunctor.obj t.fst).1 = a)
    (hm : (p.toFunctor.map u.fst).1 = eqToHom hs ≫ 𝟙 a ≫ eqToHom ht.symm) :
    f.toFunctor.map u.snd.1 =
      eqToHom (((congrArg _root_.Prod.fst s.eq).symm.trans hs).trans
        ((congrArg _root_.Prod.fst t.eq).symm.trans ht).symm) := by
  have h := expPbProd3_fst_hom f p u hs ht (𝟙 a) hm
  rw [h, Category.id_comp, eqToHom_trans]

private lemma expPbProd3_snd_hom {B A J : Cat.{0, 0}} (f : B ⟶ A)
    (p : J ⟶ Cat.of (↑A × Fin 3)) {s t : ExpPb p (prodFin3 f)} (u : s ⟶ t)
    {i j : Fin 3} (hi : i = s.snd.2) (hj : j = t.snd.2) (m : i ⟶ j) :
    ((u.snd.1, m) : (s.snd.1, i) ⟶ (t.snd.1, j)) =
      eqToHom (_root_.Prod.ext rfl hi : (s.snd.1, i) = s.snd) ≫ u.snd ≫
        eqToHom (_root_.Prod.ext rfl hj.symm : t.snd = (t.snd.1, j)) := by
  have hs : (s.snd.1, i) = s.snd := _root_.Prod.ext rfl hi
  have ht : t.snd = (t.snd.1, j) := _root_.Prod.ext rfl hj.symm
  rw [prod_eqToHom hs, prod_eqToHom ht]
  apply _root_.Prod.ext
  · exact eqToHom_rfl_wrap u.snd.1
  · exact Subsingleton.elim _ _

private lemma expPb_inv_hom_snd {B A J : Cat.{0, 0}} (f : B ⟶ A)
    (p : J ⟶ Cat.of (↑A × Fin 3)) {s t s' t' : ExpPb p (prodFin3 f)}
    (hs : s' = s) (ht : t = t') (u : s ⟶ t) (v : s' ⟶ t')
    (h1 : s'.snd.1 = s.snd.1) (h2 : t.snd.1 = t'.snd.1)
    (hm : v.snd.1 = eqToHom h1 ≫ u.snd.1 ≫ eqToHom h2) :
    v.snd = (eqToHom hs ≫ u ≫ eqToHom ht).snd := by
  subst hs; subst ht; dsimp at hm
  apply _root_.Prod.ext
  · exact hm
  · exact Subsingleton.elim _ _

/-- Morphisms in the fiber category of `f` over `a`. -/
private structure FiberHom {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A)
    (b₀ b₁ : Fiber f a) where
  hom : b₀.1 ⟶ b₁.1
  map_eq : f.toFunctor.map hom = eqToHom (b₀.2.trans b₁.2.symm)

private lemma fiberHom_ext {B A : Cat.{0, 0}} {f : B ⟶ A} {a : ↑A} {b₀ b₁ : Fiber f a}
    {u v : FiberHom f a b₀ b₁} (h : u.hom = v.hom) : u = v := by
  cases u; cases v; cases h; rfl

/-- The fiber category of `f` over `a`. -/
private def FiberCat {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) : Type := Fiber f a

private instance fiberCatInst {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) :
    Category (FiberCat f a) where
  Hom b₀ b₁ := FiberHom f a b₀ b₁
  id b := ⟨𝟙 b.1, by simp⟩
  comp u v := ⟨u.hom ≫ v.hom, by simp [u.map_eq, v.map_eq]⟩
  id_comp u := fiberHom_ext (Category.id_comp _)
  comp_id u := fiberHom_ext (Category.comp_id _)
  assoc u v w := fiberHom_ext (Category.assoc _ _ _)

private def fiberCatObj {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) (b : Fiber f a) : FiberCat f a := b

private def fiberCatHom {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) {b₀ b₁ : Fiber f a}
    (u : FiberHom f a b₀ b₁) : fiberCatObj f a b₀ ⟶ fiberCatObj f a b₁ := u

/-- A morphism in `B` from `b₀ ∈ f⁻¹(a₀)` to `b₁ ∈ f⁻¹(a₁)` lifting `α : a₀ ⟶ a₁`. -/
private structure ArrowCross {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    (b₀ : Fiber f a₀) (b₁ : Fiber f a₁) where
  hom : b₀.1 ⟶ b₁.1
  map_eq : f.toFunctor.map hom = eqToHom b₀.2 ≫ α ≫ eqToHom b₁.2.symm

private lemma arrowCross_ext {B A : Cat.{0, 0}} {f : B ⟶ A} {a₀ a₁ : ↑A} {α : a₀ ⟶ a₁}
    {b₀ : Fiber f a₀} {b₁ : Fiber f a₁} {u v : ArrowCross f α b₀ b₁} (h : u.hom = v.hom) :
    u = v := by
  cases u; cases v; cases h; rfl

private def fiberCompCross {B A : Cat.{0, 0}} {f : B ⟶ A} {a₀ a₁ : ↑A} {α : a₀ ⟶ a₁}
    {b₀ b₀' : Fiber f a₀} {b₁ : Fiber f a₁}
    (u : FiberHom f a₀ b₀ b₀') (c : ArrowCross f α b₀' b₁) : ArrowCross f α b₀ b₁ :=
  ⟨u.hom ≫ c.hom, by simp [u.map_eq, c.map_eq]⟩

private def crossCompFiber {B A : Cat.{0, 0}} {f : B ⟶ A} {a₀ a₁ : ↑A} {α : a₀ ⟶ a₁}
    {b₀ : Fiber f a₀} {b₁ b₁' : Fiber f a₁}
    (c : ArrowCross f α b₀ b₁) (v : FiberHom f a₁ b₁ b₁') : ArrowCross f α b₀ b₁' :=
  ⟨c.hom ≫ v.hom, by simp [c.map_eq, v.map_eq, Category.assoc]⟩

private def crossComp {B A : Cat.{0, 0}} {f : B ⟶ A} {a₀ a₁ a₂ : ↑A}
    {α₁ : a₀ ⟶ a₁} {α₂ : a₁ ⟶ a₂}
    {b₀ : Fiber f a₀} {b₁ : Fiber f a₁} {b₂ : Fiber f a₂}
    (c₁ : ArrowCross f α₁ b₀ b₁) (c₂ : ArrowCross f α₂ b₁ b₂) :
    ArrowCross f (α₁ ≫ α₂) b₀ b₂ :=
  ⟨c₁.hom ≫ c₂.hom, by simp [c₁.map_eq, c₂.map_eq, Category.assoc]⟩

/-- Inclusion of `FiberCat f a` into `B × Fin 3` at level `i`. -/
private def fiberToB3 {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) (i : Fin 3) :
    Cat.of (FiberCat f a) ⟶ Cat.of (↑B × Fin 3) :=
  Functor.toCatHom
    { obj := fun b => (b.1, i)
      map := fun u => (u.hom, 𝟙 i)
      map_id := fun _ => rfl
      map_comp := fun _ _ => _root_.Prod.ext rfl (Subsingleton.elim _ _) }

private lemma fiberSec_obj {B A : Cat.{0, 0}} {f : B ⟶ A} {E : Over (Cat.of (↑B × Fin 3))}
    {a : ↑A} {i : Fin 3} (S : Over.mk (fiberToB3 f a i) ⟶ E) (b : Fiber f a) :
    E.hom.toFunctor.obj (S.left.toFunctor.obj (fiberCatObj f a b)) = (b.1, i) :=
  catHom_eq_obj (Over.w S) (fiberCatObj f a b)

/-- The point object `(a, i)` over `A × Fin 3`. -/
private abbrev pointOver (A : Cat.{0, 0}) (a : ↑A) (i : Fin 3) :
    Over (Cat.of (↑A × Fin 3)) :=
  Over.mk (((Functor.const (Discrete PUnit)).obj (a, i)).toCatHom :
    Cat.of (Discrete PUnit) ⟶ Cat.of (↑A × Fin 3))

/-- Equivalence between objects of `X` over `(a, i)` and morphisms `pointOver A a i ⟶ X`. -/
private def pointOverEquiv {A : Cat.{0, 0}} (X : Over (Cat.of (↑A × Fin 3))) (a : ↑A) (i : Fin 3) :
    { x : ↑X.left // X.hom.toFunctor.obj x = (a, i) } ≃ (pointOver A a i ⟶ X) where
  toFun x :=
    Over.homMk ((Functor.const (Discrete PUnit)).obj x.1).toCatHom
      (catHom_ext (fun _ => x.2) (fun _ => map_id_eqToHom_conj X.hom.toFunctor x.2))
  invFun u := ⟨u.left.toFunctor.obj (⟨()⟩ : Discrete PUnit),
    catHom_eq_obj (Over.w u) (⟨()⟩ : Discrete PUnit)⟩
  left_inv _ := rfl
  right_inv u := by
    apply Over.OverMorphism.ext
    refine catHom_ext (fun x => by change Discrete PUnit at x; cases x; rfl) (fun {x y} m => ?_)
    change Discrete PUnit at x y
    cases x; cases y
    have hm : m = 𝟙 _ := discrete_hom_eq _ _
    subst hm
    exact id_eqToHom_conj_map_id u.left.toFunctor rfl

private def pointExpPbHom {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) (i : Fin 3) :
    Cat.of (ExpPb (pointOver A a i).hom (prodFin3 f)) ⟶ Cat.of (FiberCat f a) :=
  Functor.toCatHom
    { obj := fun s => ⟨s.snd.1, (congrArg _root_.Prod.fst s.eq).symm⟩
      map := fun {s t} u =>
        ⟨u.snd.1, expPbProd3_fst_id f (pointOver A a i).hom u rfl rfl (by simp; rfl)⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

private def pointExpPbInv {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) (i : Fin 3) :
    Cat.of (FiberCat f a) ⟶ Cat.of (ExpPb (pointOver A a i).hom (prodFin3 f)) :=
  Functor.toCatHom
    { obj := fun b => ⟨(⟨()⟩ : Discrete PUnit), (b.1, i), _root_.Prod.ext b.2.symm rfl⟩
      map := fun {b₀ b₁} u =>
        ⟨𝟙 (⟨()⟩ : Discrete PUnit), (u.hom, 𝟙 i), by
          have hs : (a, i) = (f.toFunctor.obj b₀.1, i) := _root_.Prod.ext b₀.2.symm rfl
          have ht : (f.toFunctor.obj b₁.1, i) = (a, i) := _root_.Prod.ext b₁.2 rfl
          change (𝟙 (a, i) : (a, i) ⟶ (a, i)) =
            eqToHom hs ≫ (f.toFunctor.map u.hom, 𝟙 i) ≫ eqToHom ht
          rw [prod_eqToHom hs, prod_eqToHom ht]
          apply _root_.Prod.ext
          · dsimp; rw [u.map_eq]; simp
          · exact Subsingleton.elim _ _⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => expPbHom_ext (catDiscrete_hom_eq _ _)
        (_root_.Prod.ext rfl (Subsingleton.elim _ _)) }

/-- Isomorphism between `ExpPb (pointOver A a i).hom (prodFin3 f)` and `FiberCat f a`. -/
private def pointExpPbIso {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) (i : Fin 3) :
    Cat.of (ExpPb (pointOver A a i).hom (prodFin3 f)) ≅ Cat.of (FiberCat f a) where
  hom := pointExpPbHom f a i
  inv := pointExpPbInv f a i
  hom_inv_id := catHom_ext
    (fun s => by
      cases s with | mk s1 s2 s3 =>
      change Discrete PUnit at s1; cases s1
      have h2 : i = s2.2 := congrArg _root_.Prod.snd s3
      exact expPb_ext rfl (_root_.Prod.ext rfl h2 : (s2.1, i) = s2))
    (fun {s t} u => by
      cases s with | mk s1 s2 s3 =>
      cases t with | mk t1 t2 t3 =>
      change Discrete PUnit at s1 t1; cases s1; cases t1
      have hs2 : i = s2.2 := congrArg _root_.Prod.snd s3
      have ht2 : i = t2.2 := congrArg _root_.Prod.snd t3
      have hs : (pointExpPbInv f a i).toFunctor.obj ((pointExpPbHom f a i).toFunctor.obj
          ⟨⟨()⟩, s2, s3⟩) = ⟨⟨()⟩, s2, s3⟩ :=
        expPb_ext rfl (_root_.Prod.ext rfl hs2 : (s2.1, i) = s2)
      have ht : (⟨⟨()⟩, t2, t3⟩ : ExpPb (pointOver A a i).hom (prodFin3 f)) =
          (pointExpPbInv f a i).toFunctor.obj
            ((pointExpPbHom f a i).toFunctor.obj ⟨⟨()⟩, t2, t3⟩) :=
        expPb_ext rfl (_root_.Prod.ext rfl ht2.symm : t2 = (t2.1, i))
      apply expPbHom_ext
      · exact catDiscrete_hom_eq _ _
      · exact expPb_inv_hom_snd f (pointOver A a i).hom hs ht u
          ((pointExpPbInv f a i).toFunctor.map ((pointExpPbHom f a i).toFunctor.map u))
          rfl rfl (eqToHom_rfl_wrap u.snd.1))
  inv_hom_id := catHom_ext (fun _ => rfl) (fun _ => eqToHom_rfl_wrap _)

/-- Over-category isomorphism `(f × 3)^*(pointOver A a i) ≅ Over.mk (fiberToB3 f a i)`. -/
private noncomputable def pointPbIso {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) (i : Fin 3) :
    (Over.pullback (prodFin3 f)).obj (pointOver A a i) ≅ Over.mk (fiberToB3 f a i) :=
  overPullbackIso (prodFin3 f) (pointOver A a i) ≪≫
    Over.isoMk (pointExpPbIso f a i) (catHom_ext
      (fun s => by
        let s0 : ExpPb (pointOver A a i).hom (prodFin3 f) := s
        have h2 : i = s0.snd.2 := congrArg _root_.Prod.snd s0.eq
        exact (_root_.Prod.ext rfl h2 : (s0.snd.1, i) = s0.snd))
      (fun {s t} u => by
        let s0 : ExpPb (pointOver A a i).hom (prodFin3 f) := s
        let t0 : ExpPb (pointOver A a i).hom (prodFin3 f) := t
        have hi : i = s0.snd.2 := congrArg _root_.Prod.snd s0.eq
        have hj : i = t0.snd.2 := congrArg _root_.Prod.snd t0.eq
        exact expPbProd3_snd_hom f (pointOver A a i).hom u hi hj (𝟙 i)))

/-- Objects of `Pi3.obj E` over `(a, i)` correspond to functors `FiberCat f a ⟶ E` over `B × 3`. -/
private noncomputable def pi3ObjEquiv {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3)
    (E : Over (Cat.of (↑B × Fin 3))) (a : ↑A) (i : Fin 3) :
    { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, i) } ≃
      (Over.mk (fiberToB3 f a i) ⟶ E) :=
  (pointOverEquiv (Pi3.obj E) a i).trans
    ((adj3.homEquiv (pointOver A a i) E).symm.trans
      { toFun := fun g => (pointPbIso f a i).inv ≫ g
        invFun := fun h => (pointPbIso f a i).hom ≫ h
        left_inv := fun g => by dsimp only; rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        right_inv := fun h => by
          dsimp only; rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] })

private lemma pi3ObjEquiv_apply {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3)
    (E : Over (Cat.of (↑B × Fin 3))) (a : ↑A) (i : Fin 3)
    (s : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, i) }) :
    pi3ObjEquiv adj3 E a i s =
      (pointPbIso f a i).inv ≫ (adj3.homEquiv (pointOver A a i) E).symm
        (pointOverEquiv (Pi3.obj E) a i s) := rfl

/-- Pattern-match on `Fin 2`. -/
private def fin2Match {T : Type*} (x₀ x₁ : T) : Fin 2 → T
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁

/-- Functor `Fin 2 ⥤ C` determined by a single morphism `m : x₀ ⟶ x₁`. -/
private def fin2Map {C : Type*} [Category C] {x₀ x₁ : C} (m : x₀ ⟶ x₁) :
    ∀ {k l : Fin 2}, (k ⟶ l) → (fin2Match x₀ x₁ k ⟶ fin2Match x₀ x₁ l)
  | ⟨0, _⟩, ⟨0, _⟩, _ => 𝟙 x₀
  | ⟨1, _⟩, ⟨1, _⟩, _ => 𝟙 x₁
  | ⟨0, _⟩, ⟨1, _⟩, _ => m
  | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (fin_hom_false h (by simp))

private def fin2Functor {C : Type*} [Category C] {x₀ x₁ : C} (m : x₀ ⟶ x₁) : Fin 2 ⥤ C where
  obj := fin2Match x₀ x₁
  map := fin2Map m
  map_id k := by rcases catFin2_eq k with rfl | rfl <;> rfl
  map_comp {k l p} u v := by
    rcases catFin2_eq k with rfl | rfl <;>
      rcases catFin2_eq l with rfl | rfl <;>
      rcases catFin2_eq p with rfl | rfl
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · exact False.elim (fin_hom_false v (by decide))
    · exact (Category.comp_id _).symm
    · exact False.elim (fin_hom_false u (by decide))
    · exact False.elim (fin_hom_false u (by decide))
    · exact False.elim (fin_hom_false v (by decide))
    · exact (Category.id_comp _).symm

/-- The arrow object `(α, i ≤ j)` over `A × Fin 3`. -/
private abbrev arrowOver {A : Cat.{0, 0}} {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    {i j : Fin 3} (hle : i ≤ j) : Over (Cat.of (↑A × Fin 3)) :=
  Over.mk ((fin2Functor ((α, homOfLE hle) : (a₀, i) ⟶ (a₁, j))).toCatHom :
    Cat.of (Fin 2) ⟶ Cat.of (↑A × Fin 3))

private def arrowDom {A : Cat.{0, 0}} {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    {i j : Fin 3} (hle : i ≤ j) : pointOver A a₀ i ⟶ arrowOver α hle :=
  Over.homMk ((Functor.const (Discrete PUnit)).obj (0 : Fin 2)).toCatHom
    (catHom_ext (fun _ => rfl) (fun _ => eqToHom_rfl_wrap (𝟙 (a₀, i))))

private def arrowCod {A : Cat.{0, 0}} {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    {i j : Fin 3} (hle : i ≤ j) : pointOver A a₁ j ⟶ arrowOver α hle :=
  Over.homMk ((Functor.const (Discrete PUnit)).obj (1 : Fin 2)).toCatHom
    (catHom_ext (fun _ => rfl) (fun _ => eqToHom_rfl_wrap (𝟙 (a₁, j))))

private def arrowOverToFun {A : Cat.{0, 0}} (X : Over (Cat.of (↑A × Fin 3)))
    {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁) {i j : Fin 3} (hle : i ≤ j)
    (s₀ : { x : ↑X.left // X.hom.toFunctor.obj x = (a₀, i) })
    (s₁ : { x : ↑X.left // X.hom.toFunctor.obj x = (a₁, j) })
    (m : { m : s₀.1 ⟶ s₁.1 //
      X.hom.toFunctor.map m = eqToHom s₀.2 ≫ (α, homOfLE hle) ≫ eqToHom s₁.2.symm }) :
    { u : arrowOver α hle ⟶ X //
      arrowDom α hle ≫ u = pointOverEquiv X a₀ i s₀ ∧
      arrowCod α hle ≫ u = pointOverEquiv X a₁ j s₁ } :=
  ⟨Over.homMk (fin2Functor m.1).toCatHom
    (catHom_ext
      (fun k => by rcases catFin2_eq k with rfl | rfl; exact s₀.2; exact s₁.2)
      (fun {k l} v => by
        rcases catFin2_eq k with rfl | rfl <;> rcases catFin2_eq l with rfl | rfl
        · exact map_id_eqToHom_conj X.hom.toFunctor s₀.2
        · exact m.2
        · exact False.elim (catFin_hom_false v (by decide))
        · exact map_id_eqToHom_conj X.hom.toFunctor s₁.2)),
    ⟨by apply Over.OverMorphism.ext
        exact catHom_ext (fun _ => rfl) (fun _ => eqToHom_rfl_wrap (𝟙 s₀.1)),
     by apply Over.OverMorphism.ext
        exact catHom_ext (fun _ => rfl) (fun _ => eqToHom_rfl_wrap (𝟙 s₁.1))⟩⟩

private def arrowOverInvFun {A : Cat.{0, 0}} (X : Over (Cat.of (↑A × Fin 3)))
    {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁) {i j : Fin 3} (hle : i ≤ j)
    (s₀ : { x : ↑X.left // X.hom.toFunctor.obj x = (a₀, i) })
    (s₁ : { x : ↑X.left // X.hom.toFunctor.obj x = (a₁, j) })
    (u : { u : arrowOver α hle ⟶ X //
      arrowDom α hle ≫ u = pointOverEquiv X a₀ i s₀ ∧
      arrowCod α hle ≫ u = pointOverEquiv X a₁ j s₁ }) :
    { m : s₀.1 ⟶ s₁.1 //
      X.hom.toFunctor.map m = eqToHom s₀.2 ≫ (α, homOfLE hle) ≫ eqToHom s₁.2.symm } :=
  have h0 : u.1.left.toFunctor.obj (0 : Fin 2) = s₀.1 :=
    catHom_eq_obj (congrArg CommaMorphism.left u.2.1) (⟨()⟩ : Discrete PUnit)
  have h1 : u.1.left.toFunctor.obj (1 : Fin 2) = s₁.1 :=
    catHom_eq_obj (congrArg CommaMorphism.left u.2.2) (⟨()⟩ : Discrete PUnit)
  ⟨eqToHom h0.symm ≫ u.1.left.toFunctor.map fin2_01 ≫ eqToHom h1, by
    have hw0 : X.hom.toFunctor.obj (u.1.left.toFunctor.obj (0 : Fin 2)) = (a₀, i) :=
      catHom_eq_obj (Over.w u.1) (0 : Fin 2)
    have hw1 : X.hom.toFunctor.obj (u.1.left.toFunctor.obj (1 : Fin 2)) = (a₁, j) :=
      catHom_eq_obj (Over.w u.1) (1 : Fin 2)
    have hw : X.hom.toFunctor.map (u.1.left.toFunctor.map fin2_01) =
        eqToHom hw0 ≫ (α, homOfLE hle) ≫ eqToHom hw1.symm :=
      catHom_eq_map (Over.w u.1) fin2_01
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      functor_map_eqToHom, functor_map_eqToHom, hw]
    exact eqToHom_double_wrap (C := ↑A × Fin 3) (c := (a₀, i)) (d := (a₁, j))
      _ _ _ _ _ _ (α, homOfLE hle)⟩

/-- Morphisms in `X` over `(α, i ≤ j)` correspond to morphisms `arrowOver α hle ⟶ X`
restricting to `s₀` and `s₁`. -/
private def arrowOverEquiv {A : Cat.{0, 0}} (X : Over (Cat.of (↑A × Fin 3)))
    {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁) {i j : Fin 3} (hle : i ≤ j)
    (s₀ : { x : ↑X.left // X.hom.toFunctor.obj x = (a₀, i) })
    (s₁ : { x : ↑X.left // X.hom.toFunctor.obj x = (a₁, j) }) :
    { m : s₀.1 ⟶ s₁.1 //
      X.hom.toFunctor.map m = eqToHom s₀.2 ≫ (α, homOfLE hle) ≫ eqToHom s₁.2.symm } ≃
    { u : arrowOver α hle ⟶ X //
      arrowDom α hle ≫ u = pointOverEquiv X a₀ i s₀ ∧
      arrowCod α hle ≫ u = pointOverEquiv X a₁ j s₁ } where
  toFun := arrowOverToFun X α hle s₀ s₁
  invFun := arrowOverInvFun X α hle s₀ s₁
  left_inv m := by
    apply Subtype.ext
    change eqToHom rfl ≫ m.1 ≫ eqToHom rfl = m.1
    simp
  right_inv u := by
    apply Subtype.ext
    apply Over.OverMorphism.ext
    have h0 : u.1.left.toFunctor.obj (0 : Fin 2) = s₀.1 :=
      catHom_eq_obj (congrArg CommaMorphism.left u.2.1) (⟨()⟩ : Discrete PUnit)
    have h1 : u.1.left.toFunctor.obj (1 : Fin 2) = s₁.1 :=
      catHom_eq_obj (congrArg CommaMorphism.left u.2.2) (⟨()⟩ : Discrete PUnit)
    refine catHom_ext
      (fun k => by rcases catFin2_eq k with rfl | rfl; exact h0.symm; exact h1.symm)
      (fun {k l} v => by
        rcases catFin2_eq k with rfl | rfl <;> rcases catFin2_eq l with rfl | rfl
        · have hv : v = 𝟙 ((0 : Fin 2) : ↑(Cat.of (Fin 2))) := catFin_hom_eq _ _
          subst hv
          exact id_eqToHom_conj_map_id u.1.left.toFunctor h0.symm
        · have hv : v = fin2_01 := catFin_hom_eq _ _
          subst hv; rfl
        · exact False.elim (catFin_hom_false v (by decide))
        · have hv : v = 𝟙 ((1 : Fin 2) : ↑(Cat.of (Fin 2))) := catFin_hom_eq _ _
          subst hv
          exact id_eqToHom_conj_map_id u.1.left.toFunctor h1.symm)

/-- Explicit pullback of `arrowOver α hle` along `prodFin3 f`. -/
private def ArrowPb {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (_ : a₀ ⟶ a₁) : Type :=
  Fiber f a₀ ⊕ Fiber f a₁

private def ArrowPbHom {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁) :
    ArrowPb f α → ArrowPb f α → Type
  | Sum.inl b₀, Sum.inl b₀' => FiberHom f a₀ b₀ b₀'
  | Sum.inr b₁, Sum.inr b₁' => FiberHom f a₁ b₁ b₁'
  | Sum.inl b₀, Sum.inr b₁ => ArrowCross f α b₀ b₁
  | Sum.inr _, Sum.inl _ => PEmpty

private instance arrowPbCat {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁) :
    Category (ArrowPb f α) where
  Hom := ArrowPbHom f α
  id x := match x with
    | Sum.inl b₀ => ⟨𝟙 b₀.1, by simp⟩
    | Sum.inr b₁ => ⟨𝟙 b₁.1, by simp⟩
  comp {x y z} u v := match x, y, z, u, v with
    | Sum.inl _, Sum.inl _, Sum.inl _, u, v => ⟨u.hom ≫ v.hom, by simp [u.map_eq, v.map_eq]⟩
    | Sum.inr _, Sum.inr _, Sum.inr _, u, v => ⟨u.hom ≫ v.hom, by simp [u.map_eq, v.map_eq]⟩
    | Sum.inl _, Sum.inl _, Sum.inr _, u, v => fiberCompCross u v
    | Sum.inl _, Sum.inr _, Sum.inr _, u, v => crossCompFiber u v
    | Sum.inr _, Sum.inl _, _, u, _ => PEmpty.elim u
    | _, Sum.inr _, Sum.inl _, _, v => PEmpty.elim v
  id_comp {x y} u := match x, y, u with
    | Sum.inl _, Sum.inl _, _ => fiberHom_ext (Category.id_comp _)
    | Sum.inr _, Sum.inr _, _ => fiberHom_ext (Category.id_comp _)
    | Sum.inl _, Sum.inr _, _ => arrowCross_ext (Category.id_comp _)
    | Sum.inr _, Sum.inl _, u => PEmpty.elim u
  comp_id {x y} u := match x, y, u with
    | Sum.inl _, Sum.inl _, _ => fiberHom_ext (Category.comp_id _)
    | Sum.inr _, Sum.inr _, _ => fiberHom_ext (Category.comp_id _)
    | Sum.inl _, Sum.inr _, _ => arrowCross_ext (Category.comp_id _)
    | Sum.inr _, Sum.inl _, u => PEmpty.elim u
  assoc {x y z w} u v t := match x, y, z, w, u, v, t with
    | Sum.inl _, Sum.inl _, Sum.inl _, Sum.inl _, _, _, _ => fiberHom_ext (Category.assoc _ _ _)
    | Sum.inr _, Sum.inr _, Sum.inr _, Sum.inr _, _, _, _ => fiberHom_ext (Category.assoc _ _ _)
    | Sum.inl _, Sum.inl _, Sum.inl _, Sum.inr _, _, _, _ => arrowCross_ext (Category.assoc _ _ _)
    | Sum.inl _, Sum.inl _, Sum.inr _, Sum.inr _, _, _, _ => arrowCross_ext (Category.assoc _ _ _)
    | Sum.inl _, Sum.inr _, Sum.inr _, Sum.inr _, _, _, _ => arrowCross_ext (Category.assoc _ _ _)
    | Sum.inr _, Sum.inl _, _, _, u, _, _ => PEmpty.elim u
    | _, Sum.inr _, Sum.inl _, _, _, v, _ => PEmpty.elim v
    | _, _, Sum.inr _, Sum.inl _, _, _, t => PEmpty.elim t

private def arrowPbInl {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    (b₀ : Fiber f a₀) : ArrowPb f α := Sum.inl b₀

private def arrowPbInr {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    (b₁ : Fiber f a₁) : ArrowPb f α := Sum.inr b₁

private def arrowPbFibLHom {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    {b₀ b₀' : Fiber f a₀} (u : FiberHom f a₀ b₀ b₀') :
    arrowPbInl f α b₀ ⟶ arrowPbInl f α b₀' := u

private def arrowPbFibRHom {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    {b₁ b₁' : Fiber f a₁} (v : FiberHom f a₁ b₁ b₁') :
    arrowPbInr f α b₁ ⟶ arrowPbInr f α b₁' := v

private def arrowPbCrossHom {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    {b₀ : Fiber f a₀} {b₁ : Fiber f a₁} (c : ArrowCross f α b₀ b₁) :
    arrowPbInl f α b₀ ⟶ arrowPbInr f α b₁ := c

private def arrowPbToB3 {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    {i j : Fin 3} (hle : i ≤ j) : Cat.of (ArrowPb f α) ⟶ Cat.of (↑B × Fin 3) :=
  Functor.toCatHom
    { obj := fun x => match x with
        | Sum.inl b₀ => (b₀.1, i)
        | Sum.inr b₁ => (b₁.1, j)
      map := fun {x y} u => match x, y, u with
        | Sum.inl _, Sum.inl _, u => (u.hom, 𝟙 i)
        | Sum.inr _, Sum.inr _, u => (u.hom, 𝟙 j)
        | Sum.inl _, Sum.inr _, u => (u.hom, homOfLE hle)
        | Sum.inr _, Sum.inl _, u => PEmpty.elim u
      map_id := fun x => by cases x <;> rfl
      map_comp := fun {x y z} u v => by
        match x, y, z, u, v with
        | Sum.inl _, Sum.inl _, Sum.inl _, _, _ => exact _root_.Prod.ext rfl (Subsingleton.elim _ _)
        | Sum.inr _, Sum.inr _, Sum.inr _, _, _ => exact _root_.Prod.ext rfl (Subsingleton.elim _ _)
        | Sum.inl _, Sum.inl _, Sum.inr _, _, _ => exact _root_.Prod.ext rfl (Subsingleton.elim _ _)
        | Sum.inl _, Sum.inr _, Sum.inr _, _, _ => exact _root_.Prod.ext rfl (Subsingleton.elim _ _)
        | Sum.inr _, Sum.inl _, _, u, _ => exact PEmpty.elim u
        | _, Sum.inr _, Sum.inl _, _, v => exact PEmpty.elim v }

private def arrowPbDom {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    {i j : Fin 3} (hle : i ≤ j) :
    Over.mk (fiberToB3 f a₀ i) ⟶ Over.mk (arrowPbToB3 f α hle) :=
  Over.homMk (Functor.toCatHom
    { obj := Sum.inl
      map := fun u => u
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }) (catHom_ext (fun _ => rfl) (fun _ => eqToHom_rfl_wrap _))

private def arrowPbCod {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    {i j : Fin 3} (hle : i ≤ j) :
    Over.mk (fiberToB3 f a₁ j) ⟶ Over.mk (arrowPbToB3 f α hle) :=
  Over.homMk (Functor.toCatHom
    { obj := Sum.inr
      map := fun u => u
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }) (catHom_ext (fun _ => rfl) (fun _ => eqToHom_rfl_wrap _))

private def arrowExpPbHomObj {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    {i j : Fin 3} (hle : i ≤ j)
    (s : ExpPb (arrowOver α hle).hom (prodFin3 f)) : ArrowPb f α :=
  match (s.fst : Fin 2), s.eq with
  | ⟨0, _⟩, heq => Sum.inl ⟨s.snd.1,
      (congrArg _root_.Prod.fst (heq : (a₀, i) = (f.toFunctor.obj s.snd.1, s.snd.2))).symm⟩
  | ⟨1, _⟩, heq => Sum.inr ⟨s.snd.1,
      (congrArg _root_.Prod.fst (heq : (a₁, j) = (f.toFunctor.obj s.snd.1, s.snd.2))).symm⟩

private def arrowExpPbHomMap {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    {i j : Fin 3} (hle : i ≤ j)
    {s t : ExpPb (arrowOver α hle).hom (prodFin3 f)} (u : s ⟶ t) :
    arrowExpPbHomObj f α hle s ⟶ arrowExpPbHomObj f α hle t :=
  match s, t, u with
  | ⟨⟨0, _⟩, _, _⟩, ⟨⟨0, _⟩, _, _⟩, u =>
      ⟨u.snd.1, expPbProd3_fst_id f (arrowOver α hle).hom u
        (rfl : ((arrowOver α hle).hom.toFunctor.obj (0 : Fin 2)).1 = a₀)
        (rfl : ((arrowOver α hle).hom.toFunctor.obj (0 : Fin 2)).1 = a₀)
        (eqToHom_rfl_wrap (𝟙 a₀))⟩
  | ⟨⟨0, _⟩, _, _⟩, ⟨⟨1, _⟩, _, _⟩, u =>
      ⟨u.snd.1, expPbProd3_fst_hom f (arrowOver α hle).hom u
        (rfl : ((arrowOver α hle).hom.toFunctor.obj (0 : Fin 2)).1 = a₀)
        (rfl : ((arrowOver α hle).hom.toFunctor.obj (1 : Fin 2)).1 = a₁)
        α (eqToHom_rfl_wrap α)⟩
  | ⟨⟨1, _⟩, _, _⟩, ⟨⟨0, _⟩, _, _⟩, u =>
      False.elim (expPb_fin_hom_false u Nat.zero_lt_one)
  | ⟨⟨1, _⟩, _, _⟩, ⟨⟨1, _⟩, _, _⟩, u =>
      ⟨u.snd.1, expPbProd3_fst_id f (arrowOver α hle).hom u
        (rfl : ((arrowOver α hle).hom.toFunctor.obj (1 : Fin 2)).1 = a₁)
        (rfl : ((arrowOver α hle).hom.toFunctor.obj (1 : Fin 2)).1 = a₁)
        (eqToHom_rfl_wrap (𝟙 a₁))⟩

private def arrowExpPbHom {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    {i j : Fin 3} (hle : i ≤ j) :
    Cat.of (ExpPb (arrowOver α hle).hom (prodFin3 f)) ⟶ Cat.of (ArrowPb f α) :=
  Functor.toCatHom
    { obj := arrowExpPbHomObj f α hle
      map := arrowExpPbHomMap f α hle
      map_id := fun s => by
        cases s with | mk s1 s2 s3 =>
        rcases catFin2_eq s1 with rfl | rfl <;> rfl
      map_comp := fun {s t w} u v => by
        cases s with | mk s1 s2 s3 =>
        cases t with | mk t1 t2 t3 =>
        cases w with | mk w1 w2 w3 =>
        rcases catFin2_eq s1 with rfl | rfl <;>
          rcases catFin2_eq t1 with rfl | rfl <;>
          rcases catFin2_eq w1 with rfl | rfl
        · rfl
        · rfl
        · exact False.elim (expPb_fin_hom_false v (by decide))
        · rfl
        · exact False.elim (expPb_fin_hom_false u (by decide))
        · exact False.elim (expPb_fin_hom_false u (by decide))
        · exact False.elim (expPb_fin_hom_false v (by decide))
        · rfl }

private def arrowExpPbInv {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    {i j : Fin 3} (hle : i ≤ j) :
    Cat.of (ArrowPb f α) ⟶ Cat.of (ExpPb (arrowOver α hle).hom (prodFin3 f)) :=
  Functor.toCatHom
    { obj := fun x => match x with
        | Sum.inl b₀ => ⟨(0 : Fin 2), (b₀.1, i),
            (_root_.Prod.ext b₀.2.symm rfl : (a₀, i) = (f.toFunctor.obj b₀.1, i))⟩
        | Sum.inr b₁ => ⟨(1 : Fin 2), (b₁.1, j),
            (_root_.Prod.ext b₁.2.symm rfl : (a₁, j) = (f.toFunctor.obj b₁.1, j))⟩
      map := fun {x y} u => match x, y, u with
        | Sum.inl b₀, Sum.inl b₀', u =>
          ⟨𝟙 ((0 : Fin 2) : ↑(Cat.of (Fin 2))), (u.hom, 𝟙 i), by
            have hs : (a₀, i) = (f.toFunctor.obj b₀.1, i) := _root_.Prod.ext b₀.2.symm rfl
            have ht : (f.toFunctor.obj b₀'.1, i) = (a₀, i) := _root_.Prod.ext b₀'.2 rfl
            change (𝟙 (a₀, i) : (a₀, i) ⟶ (a₀, i)) =
              eqToHom hs ≫ (f.toFunctor.map u.hom, 𝟙 i) ≫ eqToHom ht
            rw [prod_eqToHom hs, prod_eqToHom ht]
            apply _root_.Prod.ext; dsimp; rw [u.map_eq]; simp; exact Subsingleton.elim _ _⟩
        | Sum.inr b₁, Sum.inr b₁', u =>
          ⟨𝟙 ((1 : Fin 2) : ↑(Cat.of (Fin 2))), (u.hom, 𝟙 j), by
            have hs : (a₁, j) = (f.toFunctor.obj b₁.1, j) := _root_.Prod.ext b₁.2.symm rfl
            have ht : (f.toFunctor.obj b₁'.1, j) = (a₁, j) := _root_.Prod.ext b₁'.2 rfl
            change (𝟙 (a₁, j) : (a₁, j) ⟶ (a₁, j)) =
              eqToHom hs ≫ (f.toFunctor.map u.hom, 𝟙 j) ≫ eqToHom ht
            rw [prod_eqToHom hs, prod_eqToHom ht]
            apply _root_.Prod.ext; dsimp; rw [u.map_eq]; simp; exact Subsingleton.elim _ _⟩
        | Sum.inl b₀, Sum.inr b₁, u =>
          ⟨fin2_01, (u.hom, homOfLE hle), by
            have hs : (a₀, i) = (f.toFunctor.obj b₀.1, i) := _root_.Prod.ext b₀.2.symm rfl
            have ht : (f.toFunctor.obj b₁.1, j) = (a₁, j) := _root_.Prod.ext b₁.2 rfl
            change ((α, homOfLE hle) : (a₀, i) ⟶ (a₁, j)) =
              eqToHom hs ≫ (f.toFunctor.map u.hom, homOfLE hle) ≫ eqToHom ht
            rw [prod_eqToHom hs, prod_eqToHom ht]
            apply _root_.Prod.ext; dsimp; rw [u.map_eq]; simp [Category.assoc]
            exact Subsingleton.elim _ _⟩
        | Sum.inr _, Sum.inl _, u => PEmpty.elim u
      map_id := fun x => by cases x <;> rfl
      map_comp := fun {x y z} u v => by
        match x, y, z, u, v with
        | Sum.inl _, Sum.inl _, Sum.inl _, _, _ =>
          exact expPbHom_ext (catFin_hom_eq _ _) (_root_.Prod.ext rfl (Subsingleton.elim _ _))
        | Sum.inr _, Sum.inr _, Sum.inr _, _, _ =>
          exact expPbHom_ext (catFin_hom_eq _ _) (_root_.Prod.ext rfl (Subsingleton.elim _ _))
        | Sum.inl _, Sum.inl _, Sum.inr _, _, _ =>
          exact expPbHom_ext (catFin_hom_eq _ _) (_root_.Prod.ext rfl (Subsingleton.elim _ _))
        | Sum.inl _, Sum.inr _, Sum.inr _, _, _ =>
          exact expPbHom_ext (catFin_hom_eq _ _) (_root_.Prod.ext rfl (Subsingleton.elim _ _))
        | Sum.inr _, Sum.inl _, _, u, _ => exact PEmpty.elim u
        | _, Sum.inr _, Sum.inl _, _, v => exact PEmpty.elim v }

private def arrowExpPbIso {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    {i j : Fin 3} (hle : i ≤ j) :
    Cat.of (ExpPb (arrowOver α hle).hom (prodFin3 f)) ≅ Cat.of (ArrowPb f α) where
  hom := arrowExpPbHom f α hle
  inv := arrowExpPbInv f α hle
  hom_inv_id := catHom_ext
    (fun s => by
      cases s with | mk s1 s2 s3 =>
      rcases catFin2_eq s1 with rfl | rfl
      · have h2 : i = s2.2 := congrArg _root_.Prod.snd s3
        exact expPb_ext rfl (_root_.Prod.ext rfl h2 : (s2.1, i) = s2)
      · have h2 : j = s2.2 := congrArg _root_.Prod.snd s3
        exact expPb_ext rfl (_root_.Prod.ext rfl h2 : (s2.1, j) = s2))
    (fun {s t} u => by
      cases s with | mk s1 s2 s3 =>
      cases t with | mk t1 t2 t3 =>
      rcases catFin2_eq s1 with rfl | rfl <;> rcases catFin2_eq t1 with rfl | rfl
      · have hs2 : i = s2.2 := congrArg _root_.Prod.snd s3
        have ht2 : i = t2.2 := congrArg _root_.Prod.snd t3
        have hs : (arrowExpPbInv f α hle).toFunctor.obj
            ((arrowExpPbHom f α hle).toFunctor.obj ⟨(0 : Fin 2), s2, s3⟩) = ⟨(0 : Fin 2), s2, s3⟩ :=
          expPb_ext rfl (_root_.Prod.ext rfl hs2 : (s2.1, i) = s2)
        have ht : (⟨(0 : Fin 2), t2, t3⟩ : ExpPb (arrowOver α hle).hom (prodFin3 f)) =
            (arrowExpPbInv f α hle).toFunctor.obj
              ((arrowExpPbHom f α hle).toFunctor.obj ⟨(0 : Fin 2), t2, t3⟩) :=
          expPb_ext rfl (_root_.Prod.ext rfl ht2.symm : t2 = (t2.1, i))
        exact expPbHom_ext (catFin_hom_eq _ _)
          (expPb_inv_hom_snd f (arrowOver α hle).hom hs ht u
            ((arrowExpPbInv f α hle).toFunctor.map ((arrowExpPbHom f α hle).toFunctor.map u))
            rfl rfl (eqToHom_rfl_wrap u.snd.1))
      · have hs2 : i = s2.2 := congrArg _root_.Prod.snd s3
        have ht2 : j = t2.2 := congrArg _root_.Prod.snd t3
        have hs : (arrowExpPbInv f α hle).toFunctor.obj
            ((arrowExpPbHom f α hle).toFunctor.obj ⟨(0 : Fin 2), s2, s3⟩) = ⟨(0 : Fin 2), s2, s3⟩ :=
          expPb_ext rfl (_root_.Prod.ext rfl hs2 : (s2.1, i) = s2)
        have ht : (⟨(1 : Fin 2), t2, t3⟩ : ExpPb (arrowOver α hle).hom (prodFin3 f)) =
            (arrowExpPbInv f α hle).toFunctor.obj
              ((arrowExpPbHom f α hle).toFunctor.obj ⟨(1 : Fin 2), t2, t3⟩) :=
          expPb_ext rfl (_root_.Prod.ext rfl ht2.symm : t2 = (t2.1, j))
        exact expPbHom_ext (catFin_hom_eq _ _)
          (expPb_inv_hom_snd f (arrowOver α hle).hom hs ht u
            ((arrowExpPbInv f α hle).toFunctor.map ((arrowExpPbHom f α hle).toFunctor.map u))
            rfl rfl (eqToHom_rfl_wrap u.snd.1))
      · exact False.elim (expPb_fin_hom_false u (by decide))
      · have hs2 : j = s2.2 := congrArg _root_.Prod.snd s3
        have ht2 : j = t2.2 := congrArg _root_.Prod.snd t3
        have hs : (arrowExpPbInv f α hle).toFunctor.obj
            ((arrowExpPbHom f α hle).toFunctor.obj ⟨(1 : Fin 2), s2, s3⟩) = ⟨(1 : Fin 2), s2, s3⟩ :=
          expPb_ext rfl (_root_.Prod.ext rfl hs2 : (s2.1, j) = s2)
        have ht : (⟨(1 : Fin 2), t2, t3⟩ : ExpPb (arrowOver α hle).hom (prodFin3 f)) =
            (arrowExpPbInv f α hle).toFunctor.obj
              ((arrowExpPbHom f α hle).toFunctor.obj ⟨(1 : Fin 2), t2, t3⟩) :=
          expPb_ext rfl (_root_.Prod.ext rfl ht2.symm : t2 = (t2.1, j))
        exact expPbHom_ext (catFin_hom_eq _ _)
          (expPb_inv_hom_snd f (arrowOver α hle).hom hs ht u
            ((arrowExpPbInv f α hle).toFunctor.map ((arrowExpPbHom f α hle).toFunctor.map u))
            rfl rfl (eqToHom_rfl_wrap u.snd.1)))
  inv_hom_id := catHom_ext
    (fun x => by
      cases x with
      | inl b => exact congrArg Sum.inl (Subtype.ext rfl)
      | inr b => exact congrArg Sum.inr (Subtype.ext rfl))
    (fun {x y} u => by
      match x, y, u with
      | Sum.inl _, Sum.inl _, _ => exact eqToHom_rfl_wrap _
      | Sum.inr _, Sum.inr _, _ => exact eqToHom_rfl_wrap _
      | Sum.inl _, Sum.inr _, _ => exact eqToHom_rfl_wrap _
      | Sum.inr _, Sum.inl _, u => exact PEmpty.elim u)

private noncomputable def arrowPbIso {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    {i j : Fin 3} (hle : i ≤ j) :
    (Over.pullback (prodFin3 f)).obj (arrowOver α hle) ≅ Over.mk (arrowPbToB3 f α hle) :=
  overPullbackIso (prodFin3 f) (arrowOver α hle) ≪≫
    Over.isoMk (arrowExpPbIso f α hle) (catHom_ext
      (fun s => by
        cases s with | mk s1 s2 s3 =>
        rcases catFin2_eq s1 with rfl | rfl
        · have h2 : i = s2.2 := congrArg _root_.Prod.snd s3
          exact (_root_.Prod.ext rfl h2 : (s2.1, i) = s2)
        · have h2 : j = s2.2 := congrArg _root_.Prod.snd s3
          exact (_root_.Prod.ext rfl h2 : (s2.1, j) = s2))
      (fun {s t} u => by
        cases s with | mk s1 s2 s3 =>
        cases t with | mk t1 t2 t3 =>
        rcases catFin2_eq s1 with rfl | rfl <;> rcases catFin2_eq t1 with rfl | rfl
        · have hi : i = s2.2 := congrArg _root_.Prod.snd s3
          have hj : i = t2.2 := congrArg _root_.Prod.snd t3
          exact expPbProd3_snd_hom f (arrowOver α hle).hom u hi hj (𝟙 i)
        · have hi : i = s2.2 := congrArg _root_.Prod.snd s3
          have hj : j = t2.2 := congrArg _root_.Prod.snd t3
          exact expPbProd3_snd_hom f (arrowOver α hle).hom u hi hj (homOfLE hle)
        · exact False.elim (expPb_fin_hom_false u (by decide))
        · have hi : j = s2.2 := congrArg _root_.Prod.snd s3
          have hj : j = t2.2 := congrArg _root_.Prod.snd t3
          exact expPbProd3_snd_hom f (arrowOver α hle).hom u hi hj (𝟙 j)))

private lemma overPullbackIso_nat {B A : Cat.{0, 0}} (f : B ⟶ A) {X Y : Over A} (u : X ⟶ Y) :
    ((Over.pullback f).map u).left ≫ (overPullbackIso f Y).hom.left =
      (overPullbackIso f X).hom.left ≫
        expPbLift (expPbFst X.hom f ≫ u.left) (expPbSnd X.hom f)
          (by rw [Category.assoc, Over.w u, expPb_w]) := by
  apply expPb_hom_ext
  · rw [Category.assoc, overPullbackIso_hom_fst, Category.assoc, expPbLift_fst,
      ← Category.assoc, overPullbackIso_hom_fst]
    exact Limits.pullback.lift_fst _ _ _
  · have hY : (overPullbackIso f Y).hom.left ≫ expPbSnd Y.hom f = Limits.pullback.snd Y.hom f :=
      Over.w (overPullbackIso f Y).hom
    have hX : (overPullbackIso f X).hom.left ≫ expPbSnd X.hom f = Limits.pullback.snd X.hom f :=
      Over.w (overPullbackIso f X).hom
    rw [Category.assoc, hY, Category.assoc, expPbLift_snd, hX]
    exact Over.w ((Over.pullback f).map u)

private lemma arrowPbIso_dom {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    {i j : Fin 3} (hle : i ≤ j) :
    (Over.pullback (prodFin3 f)).map (arrowDom α hle) ≫ (arrowPbIso f α hle).hom =
      (pointPbIso f a₀ i).hom ≫ arrowPbDom f α hle := by
  apply Over.OverMorphism.ext
  dsimp [arrowPbIso, pointPbIso]
  rw [← Category.assoc, overPullbackIso_nat]
  simp only [Category.assoc]
  congr 1

private lemma arrowPbIso_cod {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    {i j : Fin 3} (hle : i ≤ j) :
    (Over.pullback (prodFin3 f)).map (arrowCod α hle) ≫ (arrowPbIso f α hle).hom =
      (pointPbIso f a₁ j).hom ≫ arrowPbCod f α hle := by
  apply Over.OverMorphism.ext
  dsimp [arrowPbIso, pointPbIso]
  rw [← Category.assoc, overPullbackIso_nat]
  simp only [Category.assoc]
  congr 1

/-- Unpacked description of a morphism in `Pi3.obj E` over `(α, i ≤ j)` between `S₀` and `S₁`. -/
private structure MorphSection {B A : Cat.{0, 0}} (f : B ⟶ A)
    (E : Over (Cat.of (↑B × Fin 3))) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁) {i j : Fin 3} (hle : i ≤ j)
    (S₀ : Over.mk (fiberToB3 f a₀ i) ⟶ E)
    (S₁ : Over.mk (fiberToB3 f a₁ j) ⟶ E) where
  app : ∀ {b₀ : Fiber f a₀} {b₁ : Fiber f a₁} (_ : ArrowCross f α b₀ b₁),
    S₀.left.toFunctor.obj (fiberCatObj f a₀ b₀) ⟶ S₁.left.toFunctor.obj (fiberCatObj f a₁ b₁)
  map_over : ∀ {b₀ : Fiber f a₀} {b₁ : Fiber f a₁} (c : ArrowCross f α b₀ b₁),
    E.hom.toFunctor.map (app c) =
      eqToHom (fiberSec_obj S₀ b₀) ≫ (c.hom, homOfLE hle) ≫
        eqToHom (fiberSec_obj S₁ b₁).symm
  nat_left : ∀ {b₀ b₀' : Fiber f a₀} {b₁ : Fiber f a₁}
      (u : FiberHom f a₀ b₀ b₀') (c : ArrowCross f α b₀' b₁),
    S₀.left.toFunctor.map (fiberCatHom f a₀ u) ≫ app c = app (fiberCompCross u c)
  nat_right : ∀ {b₀ : Fiber f a₀} {b₁ b₁' : Fiber f a₁}
      (c : ArrowCross f α b₀ b₁) (v : FiberHom f a₁ b₁ b₁'),
    app c ≫ S₁.left.toFunctor.map (fiberCatHom f a₁ v) = app (crossCompFiber c v)

private lemma morphSection_ext {B A : Cat.{0, 0}} {f : B ⟶ A}
    {E : Over (Cat.of (↑B × Fin 3))} {a₀ a₁ : ↑A} {α : a₀ ⟶ a₁} {i j : Fin 3} {hle : i ≤ j}
    {S₀ : Over.mk (fiberToB3 f a₀ i) ⟶ E} {S₁ : Over.mk (fiberToB3 f a₁ j) ⟶ E}
    {m₁ m₂ : MorphSection f E α hle S₀ S₁}
    (h : ∀ {b₀ b₁} (c : ArrowCross f α b₀ b₁), m₁.app c = m₂.app c) : m₁ = m₂ := by
  cases m₁; cases m₂; congr; funext b₀ b₁ c; exact h c

private def arrowSectionEquiv {B A : Cat.{0, 0}} (f : B ⟶ A)
    (E : Over (Cat.of (↑B × Fin 3))) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁) {i j : Fin 3} (hle : i ≤ j)
    (S₀ : Over.mk (fiberToB3 f a₀ i) ⟶ E)
    (S₁ : Over.mk (fiberToB3 f a₁ j) ⟶ E) :
    { u : Over.mk (arrowPbToB3 f α hle) ⟶ E //
      arrowPbDom f α hle ≫ u = S₀ ∧ arrowPbCod f α hle ≫ u = S₁ } ≃
    MorphSection f E α hle S₀ S₁ where
  toFun u :=
    have h0 : ∀ b₀ : Fiber f a₀,
        u.1.left.toFunctor.obj (arrowPbInl f α b₀) = S₀.left.toFunctor.obj (fiberCatObj f a₀ b₀) :=
      fun b₀ => catHom_eq_obj (congrArg CommaMorphism.left u.2.1) (fiberCatObj f a₀ b₀)
    have h1 : ∀ b₁ : Fiber f a₁,
        u.1.left.toFunctor.obj (arrowPbInr f α b₁) = S₁.left.toFunctor.obj (fiberCatObj f a₁ b₁) :=
      fun b₁ => catHom_eq_obj (congrArg CommaMorphism.left u.2.2) (fiberCatObj f a₁ b₁)
    { app := fun {b₀ b₁} c =>
        eqToHom (h0 b₀).symm ≫ u.1.left.toFunctor.map (arrowPbCrossHom f α c) ≫ eqToHom (h1 b₁)
      map_over := fun {b₀ b₁} c => by
        have hw0 : E.hom.toFunctor.obj (u.1.left.toFunctor.obj (arrowPbInl f α b₀)) = (b₀.1, i) :=
          catHom_eq_obj (Over.w u.1) (arrowPbInl f α b₀)
        have hw1 : E.hom.toFunctor.obj (u.1.left.toFunctor.obj (arrowPbInr f α b₁)) = (b₁.1, j) :=
          catHom_eq_obj (Over.w u.1) (arrowPbInr f α b₁)
        have hw : E.hom.toFunctor.map (u.1.left.toFunctor.map (arrowPbCrossHom f α c)) =
            eqToHom hw0 ≫ (c.hom, homOfLE hle) ≫ eqToHom hw1.symm :=
          catHom_eq_map (Over.w u.1) (arrowPbCrossHom f α c)
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
          functor_map_eqToHom, functor_map_eqToHom, hw]
        exact eqToHom_double_wrap (C := ↑B × Fin 3) (c := (b₀.1, i)) (d := (b₁.1, j))
          _ _ _ _ _ _ (c.hom, homOfLE hle)
      nat_left := fun {b₀ b₀' b₁} v c => by
        have hv : u.1.left.toFunctor.map (arrowPbFibLHom f α v) =
            eqToHom (h0 b₀) ≫ S₀.left.toFunctor.map (fiberCatHom f a₀ v) ≫ eqToHom (h0 b₀').symm :=
          catHom_eq_map (congrArg CommaMorphism.left u.2.1) (fiberCatHom f a₀ v)
        have hS0 : S₀.left.toFunctor.map (fiberCatHom f a₀ v) =
            eqToHom (h0 b₀).symm ≫ u.1.left.toFunctor.map (arrowPbFibLHom f α v) ≫
              eqToHom (h0 b₀') := by
          rw [hv]; exact (eqToHom_conj_cancel (h0 b₀) (h0 b₀').symm _).symm
        have hcomp : u.1.left.toFunctor.map (arrowPbFibLHom f α v) ≫
            u.1.left.toFunctor.map (arrowPbCrossHom f α c) =
            u.1.left.toFunctor.map (arrowPbCrossHom f α (fiberCompCross v c)) :=
          (u.1.left.toFunctor.map_comp (arrowPbFibLHom f α v) (arrowPbCrossHom f α c)).symm
        calc S₀.left.toFunctor.map (fiberCatHom f a₀ v) ≫
              (eqToHom (h0 b₀').symm ≫ u.1.left.toFunctor.map (arrowPbCrossHom f α c) ≫
                eqToHom (h1 b₁))
            = eqToHom (h0 b₀).symm ≫
                (u.1.left.toFunctor.map (arrowPbFibLHom f α v) ≫
                  u.1.left.toFunctor.map (arrowPbCrossHom f α c)) ≫ eqToHom (h1 b₁) := by
              rw [hS0]
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          _ = eqToHom (h0 b₀).symm ≫
                u.1.left.toFunctor.map (arrowPbCrossHom f α (fiberCompCross v c)) ≫
                eqToHom (h1 b₁) :=
              eqToHom_wrap_eq _ _ hcomp
      nat_right := fun {b₀ b₁ b₁'} c v => by
        have hv : u.1.left.toFunctor.map (arrowPbFibRHom f α v) =
            eqToHom (h1 b₁) ≫ S₁.left.toFunctor.map (fiberCatHom f a₁ v) ≫ eqToHom (h1 b₁').symm :=
          catHom_eq_map (congrArg CommaMorphism.left u.2.2) (fiberCatHom f a₁ v)
        have hS1 : S₁.left.toFunctor.map (fiberCatHom f a₁ v) =
            eqToHom (h1 b₁).symm ≫ u.1.left.toFunctor.map (arrowPbFibRHom f α v) ≫
              eqToHom (h1 b₁') := by
          rw [hv]; exact (eqToHom_conj_cancel (h1 b₁) (h1 b₁').symm _).symm
        have hcomp : u.1.left.toFunctor.map (arrowPbCrossHom f α c) ≫
            u.1.left.toFunctor.map (arrowPbFibRHom f α v) =
            u.1.left.toFunctor.map (arrowPbCrossHom f α (crossCompFiber c v)) :=
          (u.1.left.toFunctor.map_comp (arrowPbCrossHom f α c) (arrowPbFibRHom f α v)).symm
        calc (eqToHom (h0 b₀).symm ≫ u.1.left.toFunctor.map (arrowPbCrossHom f α c) ≫
                eqToHom (h1 b₁)) ≫ S₁.left.toFunctor.map (fiberCatHom f a₁ v)
            = eqToHom (h0 b₀).symm ≫
                (u.1.left.toFunctor.map (arrowPbCrossHom f α c) ≫
                  u.1.left.toFunctor.map (arrowPbFibRHom f α v)) ≫ eqToHom (h1 b₁') := by
              rw [hS1]
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          _ = eqToHom (h0 b₀).symm ≫
                u.1.left.toFunctor.map (arrowPbCrossHom f α (crossCompFiber c v)) ≫
                eqToHom (h1 b₁') :=
              eqToHom_wrap_eq _ _ hcomp }
  invFun m :=
    ⟨Over.homMk (Functor.toCatHom
      { obj := fun x => match x with
          | Sum.inl b₀ => S₀.left.toFunctor.obj (fiberCatObj f a₀ b₀)
          | Sum.inr b₁ => S₁.left.toFunctor.obj (fiberCatObj f a₁ b₁)
        map := fun {x y} v => match x, y, v with
          | Sum.inl _, Sum.inl _, v => S₀.left.toFunctor.map v
          | Sum.inr _, Sum.inr _, v => S₁.left.toFunctor.map v
          | Sum.inl _, Sum.inr _, v => m.app v
          | Sum.inr _, Sum.inl _, v => PEmpty.elim v
        map_id := fun x => by
          cases x with
          | inl b => exact S₀.left.toFunctor.map_id (fiberCatObj f a₀ b)
          | inr b => exact S₁.left.toFunctor.map_id (fiberCatObj f a₁ b)
        map_comp := fun {x y z} v w => by
          match x, y, z, v, w with
          | Sum.inl _, Sum.inl _, Sum.inl _, _, _ => exact S₀.left.toFunctor.map_comp _ _
          | Sum.inr _, Sum.inr _, Sum.inr _, _, _ => exact S₁.left.toFunctor.map_comp _ _
          | Sum.inl _, Sum.inl _, Sum.inr _, v, w => exact (m.nat_left v w).symm
          | Sum.inl _, Sum.inr _, Sum.inr _, v, w => exact (m.nat_right v w).symm
          | Sum.inr _, Sum.inl _, _, v, _ => exact PEmpty.elim v
          | _, Sum.inr _, Sum.inl _, _, w => exact PEmpty.elim w })
      (catHom_ext
        (fun x => by
          cases x with
          | inl b => exact fiberSec_obj S₀ b
          | inr b => exact fiberSec_obj S₁ b)
        (fun {x y} v => by
          match x, y, v with
          | Sum.inl _, Sum.inl _, v => exact catHom_eq_map (Over.w S₀) v
          | Sum.inr _, Sum.inr _, v => exact catHom_eq_map (Over.w S₁) v
          | Sum.inl _, Sum.inr _, v => exact m.map_over v
          | Sum.inr _, Sum.inl _, v => exact PEmpty.elim v)),
      ⟨by
          apply Over.OverMorphism.ext
          exact catHom_ext (fun _ => rfl) (fun _ => eqToHom_rfl_wrap _),
       by
          apply Over.OverMorphism.ext
          exact catHom_ext (fun _ => rfl) (fun _ => eqToHom_rfl_wrap _)⟩⟩
  left_inv u := by
    apply Subtype.ext
    apply Over.OverMorphism.ext
    have h0 : ∀ b₀ : Fiber f a₀,
        u.1.left.toFunctor.obj (arrowPbInl f α b₀) = S₀.left.toFunctor.obj (fiberCatObj f a₀ b₀) :=
      fun b₀ => catHom_eq_obj (congrArg CommaMorphism.left u.2.1) (fiberCatObj f a₀ b₀)
    have h1 : ∀ b₁ : Fiber f a₁,
        u.1.left.toFunctor.obj (arrowPbInr f α b₁) = S₁.left.toFunctor.obj (fiberCatObj f a₁ b₁) :=
      fun b₁ => catHom_eq_obj (congrArg CommaMorphism.left u.2.2) (fiberCatObj f a₁ b₁)
    refine catHom_ext
      (fun x => by cases x with | inl b => exact (h0 b).symm | inr b => exact (h1 b).symm)
      (fun {x y} v => ?_)
    match x, y, v with
    | Sum.inl _, Sum.inl _, v =>
      have hv := catHom_eq_map (congrArg CommaMorphism.left u.2.1) (fiberCatHom f a₀ v)
      exact (eqToHom_conj_cancel (h0 _) (h0 _).symm
        (S₀.left.toFunctor.map (fiberCatHom f a₀ v))).symm.trans (eqToHom_wrap_eq _ _ hv.symm)
    | Sum.inr _, Sum.inr _, v =>
      have hv := catHom_eq_map (congrArg CommaMorphism.left u.2.2) (fiberCatHom f a₁ v)
      exact (eqToHom_conj_cancel (h1 _) (h1 _).symm
        (S₁.left.toFunctor.map (fiberCatHom f a₁ v))).symm.trans (eqToHom_wrap_eq _ _ hv.symm)
    | Sum.inl _, Sum.inr _, _ => rfl
    | Sum.inr _, Sum.inl _, v => exact PEmpty.elim v
  right_inv m := morphSection_ext fun c => by
    change eqToHom rfl ≫ m.app c ≫ eqToHom rfl = m.app c
    simp

private noncomputable def pi3ArrowEquiv {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3)
    (E : Over (Cat.of (↑B × Fin 3))) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁) {i j : Fin 3} (hle : i ≤ j)
    (s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₀, i) })
    (s₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₁, j) }) :
    { u : arrowOver α hle ⟶ Pi3.obj E //
      arrowDom α hle ≫ u = pointOverEquiv (Pi3.obj E) a₀ i s₀ ∧
      arrowCod α hle ≫ u = pointOverEquiv (Pi3.obj E) a₁ j s₁ } ≃
    { v : Over.mk (arrowPbToB3 f α hle) ⟶ E //
      arrowPbDom f α hle ≫ v = pi3ObjEquiv adj3 E a₀ i s₀ ∧
      arrowPbCod f α hle ≫ v = pi3ObjEquiv adj3 E a₁ j s₁ } where
  toFun u :=
    ⟨(arrowPbIso f α hle).inv ≫ (adj3.homEquiv (arrowOver α hle) E).symm u.1,
      ⟨by
        have h1 : arrowPbDom f α hle ≫ (arrowPbIso f α hle).inv =
            (pointPbIso f a₀ i).inv ≫ (Over.pullback (prodFin3 f)).map (arrowDom α hle) := by
          rw [Iso.comp_inv_eq, Category.assoc, arrowPbIso_dom, ← Category.assoc,
            Iso.inv_hom_id, Category.id_comp]
        rw [← Category.assoc, h1, Category.assoc, ← adj3.homEquiv_naturality_left_symm, u.2.1,
          pi3ObjEquiv_apply],
       by
        have h2 : arrowPbCod f α hle ≫ (arrowPbIso f α hle).inv =
            (pointPbIso f a₁ j).inv ≫ (Over.pullback (prodFin3 f)).map (arrowCod α hle) := by
          rw [Iso.comp_inv_eq, Category.assoc, arrowPbIso_cod, ← Category.assoc,
            Iso.inv_hom_id, Category.id_comp]
        rw [← Category.assoc, h2, Category.assoc, ← adj3.homEquiv_naturality_left_symm, u.2.2,
          pi3ObjEquiv_apply]⟩⟩
  invFun v :=
    ⟨adj3.homEquiv (arrowOver α hle) E ((arrowPbIso f α hle).hom ≫ v.1),
      ⟨by
        rw [← adj3.homEquiv_naturality_left, ← Category.assoc, arrowPbIso_dom, Category.assoc,
          v.2.1, pi3ObjEquiv_apply, ← Category.assoc, Iso.hom_inv_id, Category.id_comp,
          Equiv.apply_symm_apply],
       by
        rw [← adj3.homEquiv_naturality_left, ← Category.assoc, arrowPbIso_cod, Category.assoc,
          v.2.2, pi3ObjEquiv_apply, ← Category.assoc, Iso.hom_inv_id, Category.id_comp,
          Equiv.apply_symm_apply]⟩⟩
  left_inv u := by
    apply Subtype.ext
    change (adj3.homEquiv (arrowOver α hle) E)
      ((arrowPbIso f α hle).hom ≫ (arrowPbIso f α hle).inv ≫
        (adj3.homEquiv (arrowOver α hle) E).symm u.1) = u.1
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, Equiv.apply_symm_apply]
  right_inv v := by
    apply Subtype.ext
    change (arrowPbIso f α hle).inv ≫ (adj3.homEquiv (arrowOver α hle) E).symm
      ((adj3.homEquiv (arrowOver α hle) E) ((arrowPbIso f α hle).hom ≫ v.1)) = v.1
    rw [Equiv.symm_apply_apply, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Morphisms in `Pi3.obj E` over `(α, i ≤ j)` correspond bijectively to `MorphSection`s. -/
private noncomputable def pi3HomEquiv {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3)
    (E : Over (Cat.of (↑B × Fin 3))) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁) {i j : Fin 3} (hle : i ≤ j)
    (s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₀, i) })
    (s₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₁, j) }) :
    { m : s₀.1 ⟶ s₁.1 //
      (Pi3.obj E).hom.toFunctor.map m = eqToHom s₀.2 ≫ (α, homOfLE hle) ≫ eqToHom s₁.2.symm } ≃
    MorphSection f E α hle (pi3ObjEquiv adj3 E a₀ i s₀) (pi3ObjEquiv adj3 E a₁ j s₁) :=
  ((arrowOverEquiv (Pi3.obj E) α hle s₀ s₁).trans (pi3ArrowEquiv adj3 E α hle s₀ s₁)).trans
    (arrowSectionEquiv f E α hle (pi3ObjEquiv adj3 E a₀ i s₀) (pi3ObjEquiv adj3 E a₁ j s₁))

private lemma pi3HomEquiv_app_eq {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3)
    (E : Over (Cat.of (↑B × Fin 3))) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁) {i j : Fin 3} (hle : i ≤ j)
    (s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₀, i) })
    (s₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₁, j) })
    (m : { m : s₀.1 ⟶ s₁.1 //
      (Pi3.obj E).hom.toFunctor.map m = eqToHom s₀.2 ≫ (α, homOfLE hle) ≫ eqToHom s₁.2.symm })
    {b₀ : Fiber f a₀} {b₁ : Fiber f a₁} (c : ArrowCross f α b₀ b₁) :
    let v := (arrowPbIso f α hle).inv ≫
      (adj3.homEquiv (arrowOver α hle) E).symm (arrowOverEquiv (Pi3.obj E) α hle s₀ s₁ m).1
    ∃ (h0 : v.left.toFunctor.obj (arrowPbInl f α b₀) =
        (pi3ObjEquiv adj3 E a₀ i s₀).left.toFunctor.obj (fiberCatObj f a₀ b₀))
      (h1 : v.left.toFunctor.obj (arrowPbInr f α b₁) =
        (pi3ObjEquiv adj3 E a₁ j s₁).left.toFunctor.obj (fiberCatObj f a₁ b₁)),
      (pi3HomEquiv adj3 E α hle s₀ s₁ m).app c =
        eqToHom h0.symm ≫ v.left.toFunctor.map (arrowPbCrossHom f α c) ≫ eqToHom h1 :=
  ⟨catHom_eq_obj (congrArg CommaMorphism.left
      (pi3ArrowEquiv adj3 E α hle s₀ s₁ (arrowOverEquiv (Pi3.obj E) α hle s₀ s₁ m)).2.1)
      (fiberCatObj f a₀ b₀),
   catHom_eq_obj (congrArg CommaMorphism.left
      (pi3ArrowEquiv adj3 E α hle s₀ s₁ (arrowOverEquiv (Pi3.obj E) α hle s₀ s₁ m)).2.2)
      (fiberCatObj f a₁ b₁),
   rfl⟩

/-- Functor `Fin 3 ⥤ C` determined by a composable pair `m₁ : x₀ ⟶ x₁`, `m₂ : x₁ ⟶ x₂`. -/
private def fin3Match {T : Type*} (x₀ x₁ x₂ : T) : Fin 3 → T
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁
  | ⟨2, _⟩ => x₂

private def fin3Map {C : Type*} [Category C] {x₀ x₁ x₂ : C} (m₁ : x₀ ⟶ x₁) (m₂ : x₁ ⟶ x₂) :
    ∀ {k l : Fin 3}, (k ⟶ l) → (fin3Match x₀ x₁ x₂ k ⟶ fin3Match x₀ x₁ x₂ l)
  | ⟨0, _⟩, ⟨0, _⟩, _ => 𝟙 x₀
  | ⟨1, _⟩, ⟨1, _⟩, _ => 𝟙 x₁
  | ⟨2, _⟩, ⟨2, _⟩, _ => 𝟙 x₂
  | ⟨0, _⟩, ⟨1, _⟩, _ => m₁
  | ⟨1, _⟩, ⟨2, _⟩, _ => m₂
  | ⟨0, _⟩, ⟨2, _⟩, _ => m₁ ≫ m₂
  | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (fin_hom_false h (by simp))
  | ⟨2, _⟩, ⟨0, _⟩, h => False.elim (fin_hom_false h (by simp))
  | ⟨2, _⟩, ⟨1, _⟩, h => False.elim (fin_hom_false h (by simp))

private def fin3Functor {C : Type*} [Category C] {x₀ x₁ x₂ : C} (m₁ : x₀ ⟶ x₁) (m₂ : x₁ ⟶ x₂) :
    Fin 3 ⥤ C where
  obj := fin3Match x₀ x₁ x₂
  map := fin3Map m₁ m₂
  map_id k := by rcases catFin3_eq k with rfl | rfl | rfl <;> rfl
  map_comp {k l p} u v := by
    rcases catFin3_eq k with rfl | rfl | rfl <;>
      rcases catFin3_eq l with rfl | rfl | rfl <;>
      rcases catFin3_eq p with rfl | rfl | rfl
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · exact False.elim (fin_hom_false v (by decide))
    · exact (Category.comp_id _).symm
    · rfl
    · exact False.elim (fin_hom_false v (by decide))
    · exact False.elim (fin_hom_false v (by decide))
    · exact (Category.comp_id _).symm
    · exact False.elim (fin_hom_false u (by decide))
    · exact False.elim (fin_hom_false u (by decide))
    · exact False.elim (fin_hom_false u (by decide))
    · exact False.elim (fin_hom_false v (by decide))
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · exact False.elim (fin_hom_false v (by decide))
    · exact False.elim (fin_hom_false v (by decide))
    · exact (Category.comp_id _).symm
    · exact False.elim (fin_hom_false u (by decide))
    · exact False.elim (fin_hom_false u (by decide))
    · exact False.elim (fin_hom_false u (by decide))
    · exact False.elim (fin_hom_false u (by decide))
    · exact False.elim (fin_hom_false u (by decide))
    · exact False.elim (fin_hom_false u (by decide))
    · exact False.elim (fin_hom_false v (by decide))
    · exact False.elim (fin_hom_false v (by decide))
    · exact (Category.id_comp _).symm

/-- The triangle object `(α₁, α₂)` over `A × Fin 3`. -/
private abbrev triOver {A : Cat.{0, 0}} {a₀ a₁ a₂ : ↑A} (α₁ : a₀ ⟶ a₁) (α₂ : a₁ ⟶ a₂)
    {i j k : Fin 3} (h₁ : i ≤ j) (h₂ : j ≤ k) : Over (Cat.of (↑A × Fin 3)) :=
  Over.mk ((fin3Functor ((α₁, homOfLE h₁) : (a₀, i) ⟶ (a₁, j))
    ((α₂, homOfLE h₂) : (a₁, j) ⟶ (a₂, k))).toCatHom : Cat.of (Fin 3) ⟶ Cat.of (↑A × Fin 3))

private def triD01 {A : Cat.{0, 0}} {a₀ a₁ a₂ : ↑A} (α₁ : a₀ ⟶ a₁) (α₂ : a₁ ⟶ a₂)
    {i j k : Fin 3} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    arrowOver α₁ h₁ ⟶ triOver α₁ α₂ h₁ h₂ :=
  Over.homMk (fin2Functor (homOfLE (by decide : (0 : Fin 3) ≤ 1))).toCatHom
    (catHom_ext (fun t => by rcases catFin2_eq t with rfl | rfl <;> rfl)
      (fun {t w} u => by
        rcases catFin2_eq t with rfl | rfl <;> rcases catFin2_eq w with rfl | rfl
        · exact eqToHom_rfl_wrap (𝟙 (a₀, i))
        · exact eqToHom_rfl_wrap (C := ↑A × Fin 3) (x := (a₀, i)) (y := (a₁, j)) (α₁, homOfLE h₁)
        · exact False.elim (catFin_hom_false u (by decide))
        · exact eqToHom_rfl_wrap (𝟙 (a₁, j))))

private def triD12 {A : Cat.{0, 0}} {a₀ a₁ a₂ : ↑A} (α₁ : a₀ ⟶ a₁) (α₂ : a₁ ⟶ a₂)
    {i j k : Fin 3} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    arrowOver α₂ h₂ ⟶ triOver α₁ α₂ h₁ h₂ :=
  Over.homMk (fin2Functor (homOfLE (by decide : (1 : Fin 3) ≤ 2))).toCatHom
    (catHom_ext (fun t => by rcases catFin2_eq t with rfl | rfl <;> rfl)
      (fun {t w} u => by
        rcases catFin2_eq t with rfl | rfl <;> rcases catFin2_eq w with rfl | rfl
        · exact eqToHom_rfl_wrap (𝟙 (a₁, j))
        · exact eqToHom_rfl_wrap (C := ↑A × Fin 3) (x := (a₁, j)) (y := (a₂, k)) (α₂, homOfLE h₂)
        · exact False.elim (catFin_hom_false u (by decide))
        · exact eqToHom_rfl_wrap (𝟙 (a₂, k))))

private def triD02 {A : Cat.{0, 0}} {a₀ a₁ a₂ : ↑A} (α₁ : a₀ ⟶ a₁) (α₂ : a₁ ⟶ a₂)
    {i j k : Fin 3} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    arrowOver (α₁ ≫ α₂) (h₁.trans h₂) ⟶ triOver α₁ α₂ h₁ h₂ :=
  Over.homMk (fin2Functor (homOfLE (by decide : (0 : Fin 3) ≤ 2))).toCatHom
    (catHom_ext (fun t => by rcases catFin2_eq t with rfl | rfl <;> rfl)
      (fun {t w} u => by
        rcases catFin2_eq t with rfl | rfl <;> rcases catFin2_eq w with rfl | rfl
        · exact eqToHom_rfl_wrap (𝟙 (a₀, i))
        · exact eqToHom_rfl_wrap (C := ↑A × Fin 3) (x := (a₀, i)) (y := (a₂, k))
            (α₁ ≫ α₂, homOfLE (h₁.trans h₂))
        · exact False.elim (catFin_hom_false u (by decide))
        · exact eqToHom_rfl_wrap (𝟙 (a₂, k))))

private lemma pi3HomEquiv_comp_rel {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3)
    (E : Over (Cat.of (↑B × Fin 3)))
    {a₀ a₁ a₂ : ↑A} {α₁ : a₀ ⟶ a₁} {α₂ : a₁ ⟶ a₂}
    {i j k : Fin 3} {h₁ : i ≤ j} {h₂ : j ≤ k}
    (uTri : triOver α₁ α₂ h₁ h₂ ⟶ Pi3.obj E)
    {aX aY : ↑A} (α : aX ⟶ aY) {iX iY : Fin 3} (hXY : iX ≤ iY)
    (d : arrowOver α hXY ⟶ triOver α₁ α₂ h₁ h₂)
    (sX : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (aX, iX) })
    (sY : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (aY, iY) })
    (m : { m : sX.1 ⟶ sY.1 //
      (Pi3.obj E).hom.toFunctor.map m = eqToHom sX.2 ≫ (α, homOfLE hXY) ≫ eqToHom sY.2.symm })
    (hd : d ≫ uTri = (arrowOverEquiv (Pi3.obj E) α hXY sX sY m).1)
    {bX : Fiber f aX} {bY : Fiber f aY} (c : ArrowCross f α bX bY)
    (rX rY : ExpPb (triOver α₁ α₂ h₁ h₂).hom (prodFin3 f))
    (hrX : rX.fst = d.left.toFunctor.obj (0 : Fin 2) ∧ rX.snd = (bX.1, iX))
    (hrY : rY.fst = d.left.toFunctor.obj (1 : Fin 2) ∧ rY.snd = (bY.1, iY))
    (ec : rX ⟶ rY)
    (hec : ec.snd = eqToHom hrX.2 ≫ (c.hom, homOfLE hXY) ≫ eqToHom hrY.2.symm) :
    let W := (overPullbackIso (prodFin3 f) (triOver α₁ α₂ h₁ h₂)).inv ≫
      (adj3.homEquiv (triOver α₁ α₂ h₁ h₂) E).symm uTri
    ∃ (hX : W.left.toFunctor.obj rX =
        (pi3ObjEquiv adj3 E aX iX sX).left.toFunctor.obj (fiberCatObj f aX bX))
      (hY : W.left.toFunctor.obj rY =
        (pi3ObjEquiv adj3 E aY iY sY).left.toFunctor.obj (fiberCatObj f aY bY)),
      (pi3HomEquiv adj3 E α hXY sX sY m).app c =
        eqToHom hX.symm ≫ W.left.toFunctor.map ec ≫ eqToHom hY := by
  intro W
  let liftD : Cat.of (ExpPb (arrowOver α hXY).hom (prodFin3 f)) ⟶
      Cat.of (ExpPb (triOver α₁ α₂ h₁ h₂).hom (prodFin3 f)) :=
    expPbLift (expPbFst (arrowOver α hXY).hom (prodFin3 f) ≫ d.left)
      (expPbSnd (arrowOver α hXY).hom (prodFin3 f))
      (by rw [Category.assoc, Over.w d, expPb_w])
  have hmap : ((arrowPbIso f α hXY).inv ≫
      (adj3.homEquiv (arrowOver α hXY) E).symm
        (arrowOverEquiv (Pi3.obj E) α hXY sX sY m).1).left =
      (arrowExpPbInv f α hXY) ≫ liftD ≫ W.left := by
    rw [← hd, adj3.homEquiv_naturality_left_symm]
    dsimp [arrowPbIso, arrowExpPbIso, W]
    simp only [Category.assoc]
    have hnat := overPullbackIso_nat (prodFin3 f) d
    have hnat' : (overPullbackIso (prodFin3 f) (arrowOver α hXY)).inv.left ≫
        ((Over.pullback (prodFin3 f)).map d).left =
        liftD ≫ (overPullbackIso (prodFin3 f) (triOver α₁ α₂ h₁ h₂)).inv.left := by
      calc (overPullbackIso (prodFin3 f) (arrowOver α hXY)).inv.left ≫
            ((Over.pullback (prodFin3 f)).map d).left
          = (overPullbackIso (prodFin3 f) (arrowOver α hXY)).inv.left ≫
              (((Over.pullback (prodFin3 f)).map d).left ≫
                (overPullbackIso (prodFin3 f) (triOver α₁ α₂ h₁ h₂)).hom.left) ≫
              (overPullbackIso (prodFin3 f) (triOver α₁ α₂ h₁ h₂)).inv.left := by
            simp only [Category.assoc, ← Over.comp_left, Iso.hom_inv_id]; simp
        _ = (overPullbackIso (prodFin3 f) (arrowOver α hXY)).inv.left ≫
              ((overPullbackIso (prodFin3 f) (arrowOver α hXY)).hom.left ≫ liftD) ≫
              (overPullbackIso (prodFin3 f) (triOver α₁ α₂ h₁ h₂)).inv.left := by
            rw [hnat]
        _ = liftD ≫ (overPullbackIso (prodFin3 f) (triOver α₁ α₂ h₁ h₂)).inv.left := by
            simp only [← Category.assoc, ← Over.comp_left, Iso.inv_hom_id]; simp
    rw [← Category.assoc ((overPullbackIso _ _).inv.left), hnat', Category.assoc]
    rfl
  have h0eq := catHom_eq_obj hmap (arrowPbInl f α bX)
  have h1eq := catHom_eq_obj hmap (arrowPbInr f α bY)
  have hmeq := catHom_eq_map hmap (arrowPbCrossHom f α c)
  have hObj0 : liftD.toFunctor.obj
    ((arrowExpPbInv f α hXY).toFunctor.obj (arrowPbInl f α bX)) = rX :=
    expPb_ext hrX.1.symm hrX.2.symm
  have hObj1 : liftD.toFunctor.obj
    ((arrowExpPbInv f α hXY).toFunctor.obj (arrowPbInr f α bY)) = rY :=
    expPb_ext hrY.1.symm hrY.2.symm
  obtain ⟨hv0, hv1, hApp⟩ := pi3HomEquiv_app_eq adj3 E α hXY sX sY m c
  refine ⟨(congrArg W.left.toFunctor.obj hObj0).symm.trans (h0eq.symm.trans hv0),
    (congrArg W.left.toFunctor.obj hObj1).symm.trans (h1eq.symm.trans hv1), ?_⟩
  rw [hApp, hmeq]
  have hMor : liftD.toFunctor.map ((arrowExpPbInv f α hXY).toFunctor.map (arrowPbCrossHom f α c)) =
      eqToHom hObj0 ≫ ec ≫ eqToHom hObj1.symm := by
    apply expPbHom_ext
    · exact catFin_hom_eq _ _
    · cases hObj0; cases hObj1
      have h1 : (eqToHom (rfl : liftD.toFunctor.obj _ = _) ≫ ec ≫
          eqToHom (rfl : liftD.toFunctor.obj _ = _)).snd = ec.snd := by
        change 𝟙 _ ≫ ec.snd ≫ 𝟙 _ = ec.snd
        rw [Category.id_comp, Category.comp_id]
      change ((c.hom, homOfLE hXY) : (bX.1, iX) ⟶ (bY.1, iY)) = _
      rw [h1, hec]
      exact eqToHom_rfl_wrap (C := ↑B × Fin 3) (x := (bX.1, iX)) (y := (bY.1, iY))
        (c.hom, homOfLE hXY)
  have hMap : W.left.toFunctor.map
      (liftD.toFunctor.map ((arrowExpPbInv f α hXY).toFunctor.map (arrowPbCrossHom f α c))) =
      eqToHom (congrArg W.left.toFunctor.obj hObj0) ≫ W.left.toFunctor.map ec ≫
        eqToHom (congrArg W.left.toFunctor.obj hObj1).symm := by
    rw [hMor]
    exact functor_map_eqToHom_conj W.left.toFunctor hObj0 hObj1.symm ec
  change eqToHom _ ≫ (eqToHom _ ≫ W.left.toFunctor.map _ ≫ eqToHom _) ≫ eqToHom _ = _
  rw [hMap]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

private def triOverHom {A : Cat.{0, 0}} (X : Over (Cat.of (↑A × Fin 3)))
    {a₀ a₁ a₂ : ↑A} {α₁ : a₀ ⟶ a₁} {α₂ : a₁ ⟶ a₂}
    {i j k : Fin 3} (h₁ : i ≤ j) (h₂ : j ≤ k)
    (s₀ : { s : ↑X.left // X.hom.toFunctor.obj s = (a₀, i) })
    (s₁ : { s : ↑X.left // X.hom.toFunctor.obj s = (a₁, j) })
    (s₂ : { s : ↑X.left // X.hom.toFunctor.obj s = (a₂, k) })
    (m₁ : { m : s₀.1 ⟶ s₁.1 //
      X.hom.toFunctor.map m = eqToHom s₀.2 ≫ (α₁, homOfLE h₁) ≫ eqToHom s₁.2.symm })
    (m₂ : { m : s₁.1 ⟶ s₂.1 //
      X.hom.toFunctor.map m = eqToHom s₁.2 ≫ (α₂, homOfLE h₂) ≫ eqToHom s₂.2.symm }) :
    triOver α₁ α₂ h₁ h₂ ⟶ X :=
  Over.homMk (fin3Functor m₁.1 m₂.1).toCatHom
    (catHom_ext
      (fun t => by rcases catFin3_eq t with rfl | rfl | rfl; exact s₀.2; exact s₁.2; exact s₂.2)
      (fun {t w} v => by
        rcases catFin3_eq t with rfl | rfl | rfl <;> rcases catFin3_eq w with rfl | rfl | rfl
        · exact map_id_eqToHom_conj X.hom.toFunctor s₀.2
        · exact m₁.2
        · exact map_comp_prod_over X.hom s₀.2 s₁.2 s₂.2 m₁.2 m₂.2
        · exact False.elim (catFin_hom_false v (by decide))
        · exact map_id_eqToHom_conj X.hom.toFunctor s₁.2
        · exact m₂.2
        · exact False.elim (catFin_hom_false v (by decide))
        · exact False.elim (catFin_hom_false v (by decide))
        · exact map_id_eqToHom_conj X.hom.toFunctor s₂.2))

private lemma triD01_comp_triOverHom {A : Cat.{0, 0}} (X : Over (Cat.of (↑A × Fin 3)))
    {a₀ a₁ a₂ : ↑A} {α₁ : a₀ ⟶ a₁} {α₂ : a₁ ⟶ a₂}
    {i j k : Fin 3} (h₁ : i ≤ j) (h₂ : j ≤ k)
    (s₀ : { s : ↑X.left // X.hom.toFunctor.obj s = (a₀, i) })
    (s₁ : { s : ↑X.left // X.hom.toFunctor.obj s = (a₁, j) })
    (s₂ : { s : ↑X.left // X.hom.toFunctor.obj s = (a₂, k) })
    (m₁ : { m : s₀.1 ⟶ s₁.1 //
      X.hom.toFunctor.map m = eqToHom s₀.2 ≫ (α₁, homOfLE h₁) ≫ eqToHom s₁.2.symm })
    (m₂ : { m : s₁.1 ⟶ s₂.1 //
      X.hom.toFunctor.map m = eqToHom s₁.2 ≫ (α₂, homOfLE h₂) ≫ eqToHom s₂.2.symm }) :
    triD01 α₁ α₂ h₁ h₂ ≫ triOverHom X h₁ h₂ s₀ s₁ s₂ m₁ m₂ =
      (arrowOverEquiv X α₁ h₁ s₀ s₁ m₁).1 := by
  apply Over.OverMorphism.ext
  exact catHom_ext (fun t => by rcases catFin2_eq t with rfl | rfl <;> rfl)
    (fun {t w} v => by
      rcases catFin2_eq t with rfl | rfl <;> rcases catFin2_eq w with rfl | rfl
      · exact eqToHom_rfl_wrap (𝟙 s₀.1)
      · exact eqToHom_rfl_wrap m₁.1
      · exact False.elim (catFin_hom_false v (by decide))
      · exact eqToHom_rfl_wrap (𝟙 s₁.1))

private lemma triD12_comp_triOverHom {A : Cat.{0, 0}} (X : Over (Cat.of (↑A × Fin 3)))
    {a₀ a₁ a₂ : ↑A} {α₁ : a₀ ⟶ a₁} {α₂ : a₁ ⟶ a₂}
    {i j k : Fin 3} (h₁ : i ≤ j) (h₂ : j ≤ k)
    (s₀ : { s : ↑X.left // X.hom.toFunctor.obj s = (a₀, i) })
    (s₁ : { s : ↑X.left // X.hom.toFunctor.obj s = (a₁, j) })
    (s₂ : { s : ↑X.left // X.hom.toFunctor.obj s = (a₂, k) })
    (m₁ : { m : s₀.1 ⟶ s₁.1 //
      X.hom.toFunctor.map m = eqToHom s₀.2 ≫ (α₁, homOfLE h₁) ≫ eqToHom s₁.2.symm })
    (m₂ : { m : s₁.1 ⟶ s₂.1 //
      X.hom.toFunctor.map m = eqToHom s₁.2 ≫ (α₂, homOfLE h₂) ≫ eqToHom s₂.2.symm }) :
    triD12 α₁ α₂ h₁ h₂ ≫ triOverHom X h₁ h₂ s₀ s₁ s₂ m₁ m₂ =
      (arrowOverEquiv X α₂ h₂ s₁ s₂ m₂).1 := by
  apply Over.OverMorphism.ext
  exact catHom_ext (fun t => by rcases catFin2_eq t with rfl | rfl <;> rfl)
    (fun {t w} v => by
      rcases catFin2_eq t with rfl | rfl <;> rcases catFin2_eq w with rfl | rfl
      · exact eqToHom_rfl_wrap (𝟙 s₁.1)
      · exact eqToHom_rfl_wrap m₂.1
      · exact False.elim (catFin_hom_false v (by decide))
      · exact eqToHom_rfl_wrap (𝟙 s₂.1))

private lemma triD02_comp_triOverHom {A : Cat.{0, 0}} (X : Over (Cat.of (↑A × Fin 3)))
    {a₀ a₁ a₂ : ↑A} {α₁ : a₀ ⟶ a₁} {α₂ : a₁ ⟶ a₂}
    {i j k : Fin 3} (h₁ : i ≤ j) (h₂ : j ≤ k)
    (s₀ : { s : ↑X.left // X.hom.toFunctor.obj s = (a₀, i) })
    (s₁ : { s : ↑X.left // X.hom.toFunctor.obj s = (a₁, j) })
    (s₂ : { s : ↑X.left // X.hom.toFunctor.obj s = (a₂, k) })
    (m₁ : { m : s₀.1 ⟶ s₁.1 //
      X.hom.toFunctor.map m = eqToHom s₀.2 ≫ (α₁, homOfLE h₁) ≫ eqToHom s₁.2.symm })
    (m₂ : { m : s₁.1 ⟶ s₂.1 //
      X.hom.toFunctor.map m = eqToHom s₁.2 ≫ (α₂, homOfLE h₂) ≫ eqToHom s₂.2.symm }) :
    triD02 α₁ α₂ h₁ h₂ ≫ triOverHom X h₁ h₂ s₀ s₁ s₂ m₁ m₂ =
      (arrowOverEquiv X (α₁ ≫ α₂) (h₁.trans h₂) s₀ s₂
        ⟨m₁.1 ≫ m₂.1, map_comp_prod_over X.hom s₀.2 s₁.2 s₂.2 m₁.2 m₂.2⟩).1 := by
  apply Over.OverMorphism.ext
  exact catHom_ext (fun t => by rcases catFin2_eq t with rfl | rfl <;> rfl)
    (fun {t w} v => by
      rcases catFin2_eq t with rfl | rfl <;> rcases catFin2_eq w with rfl | rfl
      · exact eqToHom_rfl_wrap (𝟙 s₀.1)
      · exact eqToHom_rfl_wrap (m₁.1 ≫ m₂.1)
      · exact False.elim (catFin_hom_false v (by decide))
      · exact eqToHom_rfl_wrap (𝟙 s₂.1))

/-- Compatibility of `pi3HomEquiv` with composition in `Pi3.obj E`. -/
private lemma pi3HomEquiv_comp {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3)
    (E : Over (Cat.of (↑B × Fin 3)))
    {a₀ a₁ a₂ : ↑A} {α₁ : a₀ ⟶ a₁} {α₂ : a₁ ⟶ a₂}
    {i j k : Fin 3} (h₁ : i ≤ j) (h₂ : j ≤ k)
    (s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₀, i) })
    (s₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₁, j) })
    (s₂ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₂, k) })
    (m₁ : { m : s₀.1 ⟶ s₁.1 //
      (Pi3.obj E).hom.toFunctor.map m = eqToHom s₀.2 ≫ (α₁, homOfLE h₁) ≫ eqToHom s₁.2.symm })
    (m₂ : { m : s₁.1 ⟶ s₂.1 //
      (Pi3.obj E).hom.toFunctor.map m = eqToHom s₁.2 ≫ (α₂, homOfLE h₂) ≫ eqToHom s₂.2.symm })
    {b₀ : Fiber f a₀} {b₁ : Fiber f a₁} {b₂ : Fiber f a₂}
    (c₁ : ArrowCross f α₁ b₀ b₁) (c₂ : ArrowCross f α₂ b₁ b₂) :
    (pi3HomEquiv adj3 E (α₁ ≫ α₂) (h₁.trans h₂) s₀ s₂
      ⟨m₁.1 ≫ m₂.1, map_comp_prod_over (Pi3.obj E).hom s₀.2 s₁.2 s₂.2 m₁.2 m₂.2⟩).app
        (crossComp c₁ c₂) =
    (pi3HomEquiv adj3 E α₁ h₁ s₀ s₁ m₁).app c₁ ≫
      (pi3HomEquiv adj3 E α₂ h₂ s₁ s₂ m₂).app c₂ := by
  let uTri := triOverHom (Pi3.obj E) h₁ h₂ s₀ s₁ s₂ m₁ m₂
  let W : Over.mk (expPbSnd (triOver α₁ α₂ h₁ h₂).hom (prodFin3 f)) ⟶ E :=
    (overPullbackIso (prodFin3 f) (triOver α₁ α₂ h₁ h₂)).inv ≫
      (adj3.homEquiv (triOver α₁ α₂ h₁ h₂) E).symm uTri
  let q0 : ExpPb (triOver α₁ α₂ h₁ h₂).hom (prodFin3 f) :=
    ⟨(0 : Fin 3), (b₀.1, i), (_root_.Prod.ext b₀.2.symm rfl : (a₀, i) = (f.toFunctor.obj b₀.1, i))⟩
  let q1 : ExpPb (triOver α₁ α₂ h₁ h₂).hom (prodFin3 f) :=
    ⟨(1 : Fin 3), (b₁.1, j), (_root_.Prod.ext b₁.2.symm rfl : (a₁, j) = (f.toFunctor.obj b₁.1, j))⟩
  let q2 : ExpPb (triOver α₁ α₂ h₁ h₂).hom (prodFin3 f) :=
    ⟨(2 : Fin 3), (b₂.1, k), (_root_.Prod.ext b₂.2.symm rfl : (a₂, k) = (f.toFunctor.obj b₂.1, k))⟩
  let e01 : q0 ⟶ q1 :=
    ⟨fin3_01, (c₁.hom, homOfLE h₁), by
      have hs : (a₀, i) = (f.toFunctor.obj b₀.1, i) := _root_.Prod.ext b₀.2.symm rfl
      have ht : (f.toFunctor.obj b₁.1, j) = (a₁, j) := _root_.Prod.ext b₁.2 rfl
      change ((α₁, homOfLE h₁) : (a₀, i) ⟶ (a₁, j)) =
        eqToHom hs ≫ (f.toFunctor.map c₁.hom, homOfLE h₁) ≫ eqToHom ht
      rw [prod_eqToHom hs, prod_eqToHom ht]
      apply _root_.Prod.ext; dsimp; rw [c₁.map_eq]; simp [Category.assoc]
      exact Subsingleton.elim _ _⟩
  let e12 : q1 ⟶ q2 :=
    ⟨fin3_12, (c₂.hom, homOfLE h₂), by
      have hs : (a₁, j) = (f.toFunctor.obj b₁.1, j) := _root_.Prod.ext b₁.2.symm rfl
      have ht : (f.toFunctor.obj b₂.1, k) = (a₂, k) := _root_.Prod.ext b₂.2 rfl
      change ((α₂, homOfLE h₂) : (a₁, j) ⟶ (a₂, k)) =
        eqToHom hs ≫ (f.toFunctor.map c₂.hom, homOfLE h₂) ≫ eqToHom ht
      rw [prod_eqToHom hs, prod_eqToHom ht]
      apply _root_.Prod.ext; dsimp; rw [c₂.map_eq]; simp [Category.assoc]
      exact Subsingleton.elim _ _⟩
  let e02 : q0 ⟶ q2 := e01 ≫ e12
  obtain ⟨h0a, h1a, hm1⟩ := pi3HomEquiv_comp_rel adj3 E uTri α₁ h₁ (triD01 α₁ α₂ h₁ h₂)
    s₀ s₁ m₁ (triD01_comp_triOverHom (Pi3.obj E) h₁ h₂ s₀ s₁ s₂ m₁ m₂) c₁ q0 q1 ⟨rfl, rfl⟩
    ⟨rfl, rfl⟩ e01
    (eqToHom_rfl_wrap (C := ↑B × Fin 3) (x := (b₀.1, i)) (y := (b₁.1, j)) (c₁.hom, homOfLE h₁))
  obtain ⟨h1b, h2b, hm2⟩ := pi3HomEquiv_comp_rel adj3 E uTri α₂ h₂ (triD12 α₁ α₂ h₁ h₂)
    s₁ s₂ m₂ (triD12_comp_triOverHom (Pi3.obj E) h₁ h₂ s₀ s₁ s₂ m₁ m₂) c₂ q1 q2 ⟨rfl, rfl⟩
    ⟨rfl, rfl⟩ e12
    (eqToHom_rfl_wrap (C := ↑B × Fin 3) (x := (b₁.1, j)) (y := (b₂.1, k)) (c₂.hom, homOfLE h₂))
  obtain ⟨h0c, h2c, hm02⟩ := pi3HomEquiv_comp_rel adj3 E uTri (α₁ ≫ α₂) (h₁.trans h₂)
    (triD02 α₁ α₂ h₁ h₂) s₀ s₂
    ⟨m₁.1 ≫ m₂.1, map_comp_prod_over (Pi3.obj E).hom s₀.2 s₁.2 s₂.2 m₁.2 m₂.2⟩
    (triD02_comp_triOverHom (Pi3.obj E) h₁ h₂ s₀ s₁ s₂ m₁ m₂)
    (crossComp c₁ c₂) q0 q2 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e02 (by
      have hle : homOfLE h₁ ≫ homOfLE h₂ = homOfLE (h₁.trans h₂) := Subsingleton.elim _ _
      change ((c₁.hom ≫ c₂.hom, homOfLE h₁ ≫ homOfLE h₂) : (b₀.1, i) ⟶ (b₂.1, k)) = _
      rw [hle]
      exact eqToHom_rfl_wrap (C := ↑B × Fin 3) (x := (b₀.1, i)) (y := (b₂.1, k))
        (c₁.hom ≫ c₂.hom, homOfLE (h₁.trans h₂)))
  rw [hm1, hm2, hm02]
  have hcompW : W.left.toFunctor.map e02 =
      W.left.toFunctor.map e01 ≫ W.left.toFunctor.map e12 := W.left.toFunctor.map_comp e01 e12
  rw [hcompW]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

/-- Compatibility of `pi3HomEquiv` with identities in `Pi3.obj E`. -/
private lemma pi3HomEquiv_id {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3)
    (E : Over (Cat.of (↑B × Fin 3)))
    {a : ↑A} {i : Fin 3}
    (s : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, i) })
    {b₀ b₁ : Fiber f a} (u : FiberHom f a b₀ b₁) :
    (pi3HomEquiv adj3 E (𝟙 a) (le_refl i) s s
      ⟨𝟙 s.1, map_id_eqToHom_conj (Pi3.obj E).hom.toFunctor s.2⟩).app
        ⟨u.hom, by rw [u.map_eq]; simp⟩ =
    (pi3ObjEquiv adj3 E a i s).left.toFunctor.map (fiberCatHom f a u) := by
  let p : arrowOver (𝟙 a) (le_refl i) ⟶ pointOver A a i :=
    Over.homMk ((Functor.const (Fin 2)).obj (⟨()⟩ : Discrete PUnit)).toCatHom
      (catHom_ext (fun t => by rcases catFin2_eq t with rfl | rfl <;> rfl)
        (fun {t w} v => by
          rcases catFin2_eq t with rfl | rfl <;> rcases catFin2_eq w with rfl | rfl
          · exact eqToHom_rfl_wrap (𝟙 (a, i))
          · exact eqToHom_rfl_wrap (𝟙 (a, i))
          · exact False.elim (catFin_hom_false v (by decide))
          · exact eqToHom_rfl_wrap (𝟙 (a, i))))
  have hp : p ≫ pointOverEquiv (Pi3.obj E) a i s =
      (arrowOverEquiv (Pi3.obj E) (𝟙 a) (le_refl i) s s
        ⟨𝟙 s.1, map_id_eqToHom_conj (Pi3.obj E).hom.toFunctor s.2⟩).1 := by
    apply Over.OverMorphism.ext
    exact catHom_ext (fun t => by rcases catFin2_eq t with rfl | rfl <;> rfl)
      (fun {t w} v => by
        rcases catFin2_eq t with rfl | rfl <;> rcases catFin2_eq w with rfl | rfl
        · exact eqToHom_rfl_wrap (𝟙 s.1)
        · exact eqToHom_rfl_wrap (𝟙 s.1)
        · exact False.elim (catFin_hom_false v (by decide))
        · exact eqToHom_rfl_wrap (𝟙 s.1))
  let q : Over.mk (arrowPbToB3 f (𝟙 a) (le_refl i)) ⟶ Over.mk (fiberToB3 f a i) :=
    Over.homMk (Functor.toCatHom
      { obj := fun x => match x with | Sum.inl b => b | Sum.inr b => b
        map := fun {x y} v => match x, y, v with
          | Sum.inl _, Sum.inl _, v => v
          | Sum.inr _, Sum.inr _, v => v
          | Sum.inl _, Sum.inr _, v => ⟨v.hom, by rw [v.map_eq]; simp⟩
          | Sum.inr _, Sum.inl _, v => PEmpty.elim v
        map_id := fun x => by cases x <;> rfl
        map_comp := fun {x y z} v w => by
          match x, y, z, v, w with
          | Sum.inl _, Sum.inl _, Sum.inl _, _, _ => rfl
          | Sum.inr _, Sum.inr _, Sum.inr _, _, _ => rfl
          | Sum.inl _, Sum.inl _, Sum.inr _, _, _ => rfl
          | Sum.inl _, Sum.inr _, Sum.inr _, _, _ => rfl
          | Sum.inr _, Sum.inl _, _, v, _ => exact PEmpty.elim v
          | _, Sum.inr _, Sum.inl _, _, w => exact PEmpty.elim w })
      (catHom_ext (fun x => by cases x <;> rfl)
        (fun {x y} v => by
          match x, y, v with
          | Sum.inl _, Sum.inl _, _ => exact eqToHom_rfl_wrap _
          | Sum.inr _, Sum.inr _, _ => exact eqToHom_rfl_wrap _
          | Sum.inl _, Sum.inr _, _ => exact eqToHom_rfl_wrap _
          | Sum.inr _, Sum.inl _, v => exact PEmpty.elim v))
  have hq : (Over.pullback (prodFin3 f)).map p ≫ (pointPbIso f a i).hom =
      (arrowPbIso f (𝟙 a) (le_refl i)).hom ≫ q := by
    apply Over.OverMorphism.ext
    dsimp [pointPbIso, arrowPbIso]
    rw [← Category.assoc, overPullbackIso_nat]
    simp only [Category.assoc]
    congr 1
    exact catHom_ext
      (fun t => by cases t with | mk t1 t2 t3 => rcases catFin2_eq t1 with rfl | rfl <;> rfl)
      (fun {t w} v => by
        cases t with | mk t1 t2 t3 =>
        cases w with | mk w1 w2 w3 =>
        rcases catFin2_eq t1 with rfl | rfl <;> rcases catFin2_eq w1 with rfl | rfl
        · exact eqToHom_rfl_wrap _
        · exact eqToHom_rfl_wrap _
        · exact False.elim (expPb_fin_hom_false v (by decide))
        · exact eqToHom_rfl_wrap _)
  have hmap : (arrowPbIso f (𝟙 a) (le_refl i)).inv ≫
      (adj3.homEquiv (arrowOver (𝟙 a) (le_refl i)) E).symm
        (arrowOverEquiv (Pi3.obj E) (𝟙 a) (le_refl i) s s
          ⟨𝟙 s.1, map_id_eqToHom_conj (Pi3.obj E).hom.toFunctor s.2⟩).1 =
      q ≫ pi3ObjEquiv adj3 E a i s := by
    rw [← hp, adj3.homEquiv_naturality_left_symm, pi3ObjEquiv_apply]
    have hq' : (arrowPbIso f (𝟙 a) (le_refl i)).inv ≫ (Over.pullback (prodFin3 f)).map p =
        q ≫ (pointPbIso f a i).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, hq', Category.assoc]
  obtain ⟨hv0, hv1, hApp⟩ := pi3HomEquiv_app_eq adj3 E (𝟙 a) (le_refl i) s s
    ⟨𝟙 s.1, map_id_eqToHom_conj (Pi3.obj E).hom.toFunctor s.2⟩
    (⟨u.hom, by rw [u.map_eq]; simp⟩ : ArrowCross f (𝟙 a) b₀ b₁)
  rw [hApp]
  have hm := catHom_eq_map (congrArg CommaMorphism.left hmap)
    (arrowPbCrossHom f (𝟙 a) (⟨u.hom, by rw [u.map_eq]; simp⟩ : ArrowCross f (𝟙 a) b₀ b₁))
  rw [hm]
  change eqToHom _ ≫ (eqToHom _ ≫
    (pi3ObjEquiv adj3 E a i s).left.toFunctor.map (fiberCatHom f a u) ≫ eqToHom _) ≫ eqToHom _ = _
  exact eqToHom_double_cancel _ _ _ _ _

/-- Factored predicate on `ArrowCross f (α₁ ≫ α₂) b₀ b₂` for Conduche lifting. -/
private def IsFactored {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ a₂ : ↑A}
    (α₁ : a₀ ⟶ a₁) (α₂ : a₁ ⟶ a₂) {b₀ : Fiber f a₀} {b₂ : Fiber f a₂}
    (c : ArrowCross f (α₁ ≫ α₂) b₀ b₂) : Prop :=
  ∃ (b₁ : Fiber f a₁) (c₁ : ArrowCross f α₁ b₀ b₁) (c₂ : ArrowCross f α₂ b₁ b₂),
    c₁.hom ≫ c₂.hom = c.hom

private lemma isFactored_left {B A : Cat.{0, 0}} {f : B ⟶ A} {a₀ a₁ a₂ : ↑A}
    {α₁ : a₀ ⟶ a₁} {α₂ : a₁ ⟶ a₂} {b₀ b₀' : Fiber f a₀} {b₂ : Fiber f a₂}
    (u : FiberHom f a₀ b₀ b₀') (c : ArrowCross f (α₁ ≫ α₂) b₀' b₂)
    (h : IsFactored f α₁ α₂ c) : IsFactored f α₁ α₂ (fiberCompCross u c) := by
  obtain ⟨b₁, c₁, c₂, hc⟩ := h
  exact ⟨b₁, fiberCompCross u c₁, c₂, by dsimp [fiberCompCross]; rw [Category.assoc, hc]⟩

private lemma isFactored_right {B A : Cat.{0, 0}} {f : B ⟶ A} {a₀ a₁ a₂ : ↑A}
    {α₁ : a₀ ⟶ a₁} {α₂ : a₁ ⟶ a₂} {b₀ : Fiber f a₀} {b₂ b₂' : Fiber f a₂}
    (c : ArrowCross f (α₁ ≫ α₂) b₀ b₂) (v : FiberHom f a₂ b₂ b₂')
    (h : IsFactored f α₁ α₂ c) : IsFactored f α₁ α₂ (crossCompFiber c v) := by
  obtain ⟨b₁, c₁, c₂, hc⟩ := h
  exact ⟨b₁, c₁, crossCompFiber c₂ v, by dsimp [crossCompFiber]; rw [← Category.assoc, hc]⟩

/-- Objects of the test category `Q` for Conduche lifting (parameterized by `α₁, α₂`). -/
private inductive QObj {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ a₂ : ↑A}
    (_ : a₀ ⟶ a₁) (_ : a₁ ⟶ a₂) : Type
  | in0 (b : Fiber f a₀)
  | in1 (b : Fiber f a₁)
  | in2 (b : Fiber f a₂)

/-- `0 → 2` morphisms in `Q`: tagged with a `Bool` forced `true` when factored. -/
private structure QCross {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ a₂ : ↑A}
    (α₁ : a₀ ⟶ a₁) (α₂ : a₁ ⟶ a₂) (b₀ : Fiber f a₀) (b₂ : Fiber f a₂) where
  cross : ArrowCross f (α₁ ≫ α₂) b₀ b₂
  tag : Bool
  eq_true : IsFactored f α₁ α₂ cross → tag = true

private lemma qCross_ext {B A : Cat.{0, 0}} {f : B ⟶ A} {a₀ a₁ a₂ : ↑A}
    {α₁ : a₀ ⟶ a₁} {α₂ : a₁ ⟶ a₂} {b₀ : Fiber f a₀} {b₂ : Fiber f a₂}
    {x y : QCross f α₁ α₂ b₀ b₂} (h1 : x.cross = y.cross) (h2 : x.tag = y.tag) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

private lemma bool_or_of_imp {p q : Prop} [Decidable p] [Decidable q] (b : Bool) (h : p → q) :
    ((b || decide p) || decide q) = (b || decide q) := by
  by_cases hp : p
  · simp only [hp, h hp, decide_true, Bool.or_true]
  · simp only [hp, decide_false, Bool.or_false]

private def QHom {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ a₂ : ↑A}
    (α₁ : a₀ ⟶ a₁) (α₂ : a₁ ⟶ a₂) : QObj f α₁ α₂ → QObj f α₁ α₂ → Type
  | QObj.in0 b₀, QObj.in0 b₀' => FiberHom f a₀ b₀ b₀'
  | QObj.in1 b₁, QObj.in1 b₁' => FiberHom f a₁ b₁ b₁'
  | QObj.in2 b₂, QObj.in2 b₂' => FiberHom f a₂ b₂ b₂'
  | QObj.in0 b₀, QObj.in1 b₁ => ArrowCross f α₁ b₀ b₁
  | QObj.in1 b₁, QObj.in2 b₂ => ArrowCross f α₂ b₁ b₂
  | QObj.in0 b₀, QObj.in2 b₂ => QCross f α₁ α₂ b₀ b₂
  | QObj.in1 _, QObj.in0 _ => PEmpty
  | QObj.in2 _, QObj.in0 _ => PEmpty
  | QObj.in2 _, QObj.in1 _ => PEmpty

private noncomputable instance qCat {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ a₂ : ↑A}
    (α₁ : a₀ ⟶ a₁) (α₂ : a₁ ⟶ a₂) : Category (QObj f α₁ α₂) where
  Hom := QHom f α₁ α₂
  id x := match x with
    | QObj.in0 b => ⟨𝟙 b.1, by simp⟩
    | QObj.in1 b => ⟨𝟙 b.1, by simp⟩
    | QObj.in2 b => ⟨𝟙 b.1, by simp⟩
  comp {x y z} u v := match x, y, z, u, v with
    | QObj.in0 _, QObj.in0 _, QObj.in0 _, u, v => ⟨u.hom ≫ v.hom, by simp [u.map_eq, v.map_eq]⟩
    | QObj.in1 _, QObj.in1 _, QObj.in1 _, u, v => ⟨u.hom ≫ v.hom, by simp [u.map_eq, v.map_eq]⟩
    | QObj.in2 _, QObj.in2 _, QObj.in2 _, u, v => ⟨u.hom ≫ v.hom, by simp [u.map_eq, v.map_eq]⟩
    | QObj.in0 _, QObj.in0 _, QObj.in1 _, u, v => fiberCompCross u v
    | QObj.in0 _, QObj.in1 _, QObj.in1 _, u, v => crossCompFiber u v
    | QObj.in1 _, QObj.in1 _, QObj.in2 _, u, v => fiberCompCross u v
    | QObj.in1 _, QObj.in2 _, QObj.in2 _, u, v => crossCompFiber u v
    | QObj.in0 _, QObj.in1 _, QObj.in2 _, u, v => ⟨crossComp u v, true, fun _ => rfl⟩
    | QObj.in0 _, QObj.in0 _, QObj.in2 _, u, v =>
      ⟨fiberCompCross u v.cross, v.tag || decide (IsFactored f α₁ α₂ (fiberCompCross u v.cross)),
        fun h => by simp [h]⟩
    | QObj.in0 _, QObj.in2 _, QObj.in2 _, u, v =>
      ⟨crossCompFiber u.cross v, u.tag || decide (IsFactored f α₁ α₂ (crossCompFiber u.cross v)),
        fun h => by simp [h]⟩
    | QObj.in1 _, QObj.in0 _, _, u, _ => PEmpty.elim u
    | QObj.in2 _, QObj.in0 _, _, u, _ => PEmpty.elim u
    | QObj.in2 _, QObj.in1 _, _, u, _ => PEmpty.elim u
    | _, QObj.in1 _, QObj.in0 _, _, v => PEmpty.elim v
    | _, QObj.in2 _, QObj.in0 _, _, v => PEmpty.elim v
    | _, QObj.in2 _, QObj.in1 _, _, v => PEmpty.elim v
  id_comp {x y} u := by
    match x, y, u with
    | QObj.in0 _, QObj.in0 _, _ => exact fiberHom_ext (Category.id_comp _)
    | QObj.in1 _, QObj.in1 _, _ => exact fiberHom_ext (Category.id_comp _)
    | QObj.in2 _, QObj.in2 _, _ => exact fiberHom_ext (Category.id_comp _)
    | QObj.in0 _, QObj.in1 _, _ => exact arrowCross_ext (Category.id_comp _)
    | QObj.in1 _, QObj.in2 _, _ => exact arrowCross_ext (Category.id_comp _)
    | QObj.in0 b₀, QObj.in2 b₂, (u : QCross f α₁ α₂ b₀ b₂) =>
      apply qCross_ext (arrowCross_ext (Category.id_comp _))
      have heq : fiberCompCross (⟨𝟙 b₀.1, by simp⟩ : FiberHom f a₀ b₀ b₀) u.cross = u.cross :=
        arrowCross_ext (Category.id_comp _)
      change (u.tag || decide (IsFactored f α₁ α₂ (fiberCompCross _ u.cross))) = u.tag
      rw [heq]
      by_cases h : IsFactored f α₁ α₂ u.cross
      · simp [h, u.eq_true h]
      · simp [h]
    | QObj.in1 _, QObj.in0 _, u => exact PEmpty.elim u
    | QObj.in2 _, QObj.in0 _, u => exact PEmpty.elim u
    | QObj.in2 _, QObj.in1 _, u => exact PEmpty.elim u
  comp_id {x y} u := by
    match x, y, u with
    | QObj.in0 _, QObj.in0 _, _ => exact fiberHom_ext (Category.comp_id _)
    | QObj.in1 _, QObj.in1 _, _ => exact fiberHom_ext (Category.comp_id _)
    | QObj.in2 _, QObj.in2 _, _ => exact fiberHom_ext (Category.comp_id _)
    | QObj.in0 _, QObj.in1 _, _ => exact arrowCross_ext (Category.comp_id _)
    | QObj.in1 _, QObj.in2 _, _ => exact arrowCross_ext (Category.comp_id _)
    | QObj.in0 b₀, QObj.in2 b₂, (u : QCross f α₁ α₂ b₀ b₂) =>
      apply qCross_ext (arrowCross_ext (Category.comp_id _))
      have heq : crossCompFiber u.cross (⟨𝟙 b₂.1, by simp⟩ : FiberHom f a₂ b₂ b₂) = u.cross :=
        arrowCross_ext (Category.comp_id _)
      change (u.tag || decide (IsFactored f α₁ α₂ (crossCompFiber u.cross _))) = u.tag
      rw [heq]
      by_cases h : IsFactored f α₁ α₂ u.cross
      · simp [h, u.eq_true h]
      · simp [h]
    | QObj.in1 _, QObj.in0 _, u => exact PEmpty.elim u
    | QObj.in2 _, QObj.in0 _, u => exact PEmpty.elim u
    | QObj.in2 _, QObj.in1 _, u => exact PEmpty.elim u
  assoc {x y z w} u v t := by
    match x, y, z, w, u, v, t with
    | QObj.in0 _, QObj.in0 _, QObj.in0 _, QObj.in0 _, _, _, _ =>
        exact fiberHom_ext (Category.assoc _ _ _)
    | QObj.in1 _, QObj.in1 _, QObj.in1 _, QObj.in1 _, _, _, _ =>
        exact fiberHom_ext (Category.assoc _ _ _)
    | QObj.in2 _, QObj.in2 _, QObj.in2 _, QObj.in2 _, _, _, _ =>
        exact fiberHom_ext (Category.assoc _ _ _)
    | QObj.in0 _, QObj.in0 _, QObj.in0 _, QObj.in1 _, _, _, _ =>
        exact arrowCross_ext (Category.assoc _ _ _)
    | QObj.in0 _, QObj.in0 _, QObj.in1 _, QObj.in1 _, _, _, _ =>
        exact arrowCross_ext (Category.assoc _ _ _)
    | QObj.in0 _, QObj.in1 _, QObj.in1 _, QObj.in1 _, _, _, _ =>
        exact arrowCross_ext (Category.assoc _ _ _)
    | QObj.in1 _, QObj.in1 _, QObj.in1 _, QObj.in2 _, _, _, _ =>
        exact arrowCross_ext (Category.assoc _ _ _)
    | QObj.in1 _, QObj.in1 _, QObj.in2 _, QObj.in2 _, _, _, _ =>
        exact arrowCross_ext (Category.assoc _ _ _)
    | QObj.in1 _, QObj.in2 _, QObj.in2 _, QObj.in2 _, _, _, _ =>
        exact arrowCross_ext (Category.assoc _ _ _)
    | QObj.in0 _, QObj.in0 _, QObj.in1 _, QObj.in2 _, _, _, _ =>
      apply qCross_ext (arrowCross_ext (Category.assoc _ _ _)); simp
    | QObj.in0 _, QObj.in1 _, QObj.in1 _, QObj.in2 _, _, _, _ =>
      apply qCross_ext (arrowCross_ext (Category.assoc _ _ _)); rfl
    | QObj.in0 _, QObj.in1 _, QObj.in2 _, QObj.in2 _, _, _, _ =>
      apply qCross_ext (arrowCross_ext (Category.assoc _ _ _)); simp
    | QObj.in0 b₀, QObj.in0 b₀', QObj.in0 b₀'', QObj.in2 b₂,
        (u : FiberHom f a₀ b₀ b₀'), (v : FiberHom f a₀ b₀' b₀''), (t : QCross f α₁ α₂ b₀'' b₂) =>
      have ha : fiberCompCross (⟨u.hom ≫ v.hom, by simp [u.map_eq, v.map_eq]⟩
          : FiberHom f a₀ b₀ b₀'')
          t.cross = fiberCompCross u (fiberCompCross v t.cross) :=
        arrowCross_ext (Category.assoc _ _ _)
      apply qCross_ext ha
      change (t.tag || decide (IsFactored f α₁ α₂ (fiberCompCross _ t.cross))) =
        ((t.tag || decide (IsFactored f α₁ α₂ (fiberCompCross v t.cross))) ||
          decide (IsFactored f α₁ α₂ (fiberCompCross u (fiberCompCross v t.cross))))
      rw [ha]
      exact (bool_or_of_imp t.tag (isFactored_left u (fiberCompCross v t.cross))).symm
    | QObj.in0 b₀, QObj.in0 b₀', QObj.in2 b₂, QObj.in2 b₂',
        (u : FiberHom f a₀ b₀ b₀'), (v : QCross f α₁ α₂ b₀' b₂), (t : FiberHom f a₂ b₂ b₂') =>
      have ha : crossCompFiber (fiberCompCross u v.cross) t =
          fiberCompCross u (crossCompFiber v.cross t) := arrowCross_ext (Category.assoc _ _ _)
      apply qCross_ext ha
      change ((v.tag || decide (IsFactored f α₁ α₂ (fiberCompCross u v.cross))) ||
          decide (IsFactored f α₁ α₂ (crossCompFiber (fiberCompCross u v.cross) t))) =
        ((v.tag || decide (IsFactored f α₁ α₂ (crossCompFiber v.cross t))) ||
          decide (IsFactored f α₁ α₂ (fiberCompCross u (crossCompFiber v.cross t))))
      have h1 := bool_or_of_imp v.tag (isFactored_right (fiberCompCross u v.cross) t)
      have h2 := bool_or_of_imp v.tag (isFactored_left u (crossCompFiber v.cross t))
      rw [h1, h2, ha]
    | QObj.in0 b₀, QObj.in2 b₂, QObj.in2 b₂', QObj.in2 b₂'',
        (u : QCross f α₁ α₂ b₀ b₂), (v : FiberHom f a₂ b₂ b₂'), (t : FiberHom f a₂ b₂' b₂'') =>
      have ha : crossCompFiber (crossCompFiber u.cross v) t =
          crossCompFiber u.cross (⟨v.hom ≫ t.hom, by simp [v.map_eq, t.map_eq]⟩
              : FiberHom f a₂ b₂ b₂'') :=
        arrowCross_ext (Category.assoc _ _ _)
      apply qCross_ext ha
      change ((u.tag || decide (IsFactored f α₁ α₂ (crossCompFiber u.cross v))) ||
          decide (IsFactored f α₁ α₂ (crossCompFiber (crossCompFiber u.cross v) t))) =
        (u.tag || decide (IsFactored f α₁ α₂ (crossCompFiber u.cross _)))
      rw [← ha]
      exact bool_or_of_imp u.tag (isFactored_right (crossCompFiber u.cross v) t)
    | QObj.in1 _, QObj.in0 _, _, _, u, _, _ => exact PEmpty.elim u
    | QObj.in2 _, QObj.in0 _, _, _, u, _, _ => exact PEmpty.elim u
    | QObj.in2 _, QObj.in1 _, _, _, u, _, _ => exact PEmpty.elim u
    | _, QObj.in1 _, QObj.in0 _, _, _, v, _ => exact PEmpty.elim v
    | _, QObj.in2 _, QObj.in0 _, _, _, v, _ => exact PEmpty.elim v
    | _, QObj.in2 _, QObj.in1 _, _, _, v, _ => exact PEmpty.elim v
    | _, _, QObj.in1 _, QObj.in0 _, _, _, t => exact PEmpty.elim t
    | _, _, QObj.in2 _, QObj.in0 _, _, _, t => exact PEmpty.elim t
    | _, _, QObj.in2 _, QObj.in1 _, _, _, t => exact PEmpty.elim t

private noncomputable def qOver {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ a₂ : ↑A}
    (α₁ : a₀ ⟶ a₁) (α₂ : a₁ ⟶ a₂) : Over (Cat.of (↑B × Fin 3)) :=
  Over.mk (Functor.toCatHom (C := QObj f α₁ α₂)
    { obj := fun x => match x with
        | QObj.in0 b => (b.1, 0)
        | QObj.in1 b => (b.1, 1)
        | QObj.in2 b => (b.1, 2)
      map := fun {x y} u => match x, y, u with
        | QObj.in0 _, QObj.in0 _, u => (u.hom, 𝟙 0)
        | QObj.in1 _, QObj.in1 _, u => (u.hom, 𝟙 1)
        | QObj.in2 _, QObj.in2 _, u => (u.hom, 𝟙 2)
        | QObj.in0 _, QObj.in1 _, u => (u.hom, homOfLE (by decide : (0 : Fin 3) ≤ 1))
        | QObj.in1 _, QObj.in2 _, u => (u.hom, homOfLE (by decide : (1 : Fin 3) ≤ 2))
        | QObj.in0 _, QObj.in2 _, u => (u.cross.hom, homOfLE (by decide : (0 : Fin 3) ≤ 2))
        | QObj.in1 _, QObj.in0 _, u => PEmpty.elim u
        | QObj.in2 _, QObj.in0 _, u => PEmpty.elim u
        | QObj.in2 _, QObj.in1 _, u => PEmpty.elim u
      map_id := fun x => by cases x <;> rfl
      map_comp := fun {x y z} u v => by
        match x, y, z, u, v with
        | QObj.in0 _, QObj.in0 _, QObj.in0 _, _, _ =>
            exact _root_.Prod.ext rfl (Subsingleton.elim _ _)
        | QObj.in1 _, QObj.in1 _, QObj.in1 _, _, _ =>
            exact _root_.Prod.ext rfl (Subsingleton.elim _ _)
        | QObj.in2 _, QObj.in2 _, QObj.in2 _, _, _ =>
            exact _root_.Prod.ext rfl (Subsingleton.elim _ _)
        | QObj.in0 _, QObj.in0 _, QObj.in1 _, _, _ =>
            exact _root_.Prod.ext rfl (Subsingleton.elim _ _)
        | QObj.in0 _, QObj.in1 _, QObj.in1 _, _, _ =>
            exact _root_.Prod.ext rfl (Subsingleton.elim _ _)
        | QObj.in1 _, QObj.in1 _, QObj.in2 _, _, _ =>
            exact _root_.Prod.ext rfl (Subsingleton.elim _ _)
        | QObj.in1 _, QObj.in2 _, QObj.in2 _, _, _ =>
            exact _root_.Prod.ext rfl (Subsingleton.elim _ _)
        | QObj.in0 _, QObj.in1 _, QObj.in2 _, _, _ =>
            exact _root_.Prod.ext rfl (Subsingleton.elim _ _)
        | QObj.in0 _, QObj.in0 _, QObj.in2 _, _, _ =>
            exact _root_.Prod.ext rfl (Subsingleton.elim _ _)
        | QObj.in0 _, QObj.in2 _, QObj.in2 _, _, _ =>
            exact _root_.Prod.ext rfl (Subsingleton.elim _ _)
        | QObj.in1 _, QObj.in0 _, _, u, _ => exact PEmpty.elim u
        | QObj.in2 _, QObj.in0 _, _, u, _ => exact PEmpty.elim u
        | QObj.in2 _, QObj.in1 _, _, u, _ => exact PEmpty.elim u
        | _, QObj.in1 _, QObj.in0 _, _, v => exact PEmpty.elim v
        | _, QObj.in2 _, QObj.in0 _, _, v => exact PEmpty.elim v
        | _, QObj.in2 _, QObj.in1 _, _, v => exact PEmpty.elim v })

private def qMkGFunObj {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ a₂ : ↑A}
    (α₁ : a₀ ⟶ a₁) (α₂ : a₁ ⟶ a₂)
    (s : ExpPb (triOver α₁ α₂ (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)).hom
      (prodFin3 f)) : QObj f α₁ α₂ :=
  match (s.fst : Fin 3), s.eq with
  | ⟨0, _⟩, heq => QObj.in0 ⟨s.snd.1,
      (congrArg _root_.Prod.fst (heq :
          (a₀, (0 : Fin 3)) = (f.toFunctor.obj s.snd.1, s.snd.2))).symm⟩
  | ⟨1, _⟩, heq => QObj.in1 ⟨s.snd.1,
      (congrArg _root_.Prod.fst (heq :
          (a₁, (1 : Fin 3)) = (f.toFunctor.obj s.snd.1, s.snd.2))).symm⟩
  | ⟨2, _⟩, heq => QObj.in2 ⟨s.snd.1,
      (congrArg _root_.Prod.fst (heq :
          (a₂, (2 : Fin 3)) = (f.toFunctor.obj s.snd.1, s.snd.2))).symm⟩

private noncomputable def qMkGFunMap {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ a₂ : ↑A}
    (α₁ : a₀ ⟶ a₁) (α₂ : a₁ ⟶ a₂) (bTag : Bool)
    {s t : ExpPb (triOver α₁ α₂ (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)).hom
      (prodFin3 f)} (u : s ⟶ t) :
    qMkGFunObj f α₁ α₂ s ⟶ qMkGFunObj f α₁ α₂ t :=
  let T := triOver α₁ α₂ (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)
  match s, t, u with
  | ⟨⟨0, _⟩, _, _⟩, ⟨⟨0, _⟩, _, _⟩, u =>
      ⟨u.snd.1, expPbProd3_fst_id f T.hom u
        (rfl : (T.hom.toFunctor.obj (0 : Fin 3)).1 = a₀)
        (rfl : (T.hom.toFunctor.obj (0 : Fin 3)).1 = a₀)
        (eqToHom_rfl_wrap (𝟙 a₀))⟩
  | ⟨⟨0, _⟩, _, _⟩, ⟨⟨1, _⟩, _, _⟩, u =>
      ⟨u.snd.1, expPbProd3_fst_hom f T.hom u
        (rfl : (T.hom.toFunctor.obj (0 : Fin 3)).1 = a₀)
        (rfl : (T.hom.toFunctor.obj (1 : Fin 3)).1 = a₁)
        α₁ (eqToHom_rfl_wrap α₁)⟩
  | ⟨⟨0, _⟩, s2, s3⟩, ⟨⟨2, _⟩, t2, t3⟩, u =>
      let cr : ArrowCross f (α₁ ≫ α₂)
          ⟨s2.1,
            (congrArg _root_.Prod.fst (s3 : (a₀, (0 : Fin 3)) = (f.toFunctor.obj s2.1, s2.2))).symm⟩
          ⟨t2.1,
            (congrArg _root_.Prod.fst (t3 : (a₂, (2 : Fin 3)) = (f.toFunctor.obj t2.1, t2.2))).symm⟩
            :=
        ⟨u.snd.1, expPbProd3_fst_hom f T.hom u
          (rfl : (T.hom.toFunctor.obj (0 : Fin 3)).1 = a₀)
          (rfl : (T.hom.toFunctor.obj (2 : Fin 3)).1 = a₂)
          (α₁ ≫ α₂) (eqToHom_rfl_wrap (α₁ ≫ α₂))⟩
      ⟨cr, bTag || decide (IsFactored f α₁ α₂ cr), fun h => by simp [h]⟩
  | ⟨⟨1, _⟩, _, _⟩, ⟨⟨0, _⟩, _, _⟩, u => False.elim (expPb_fin_hom_false u Nat.zero_lt_one)
  | ⟨⟨1, _⟩, _, _⟩, ⟨⟨1, _⟩, _, _⟩, u =>
      ⟨u.snd.1, expPbProd3_fst_id f T.hom u
        (rfl : (T.hom.toFunctor.obj (1 : Fin 3)).1 = a₁)
        (rfl : (T.hom.toFunctor.obj (1 : Fin 3)).1 = a₁)
        (eqToHom_rfl_wrap (𝟙 a₁))⟩
  | ⟨⟨1, _⟩, _, _⟩, ⟨⟨2, _⟩, _, _⟩, u =>
      ⟨u.snd.1, expPbProd3_fst_hom f T.hom u
        (rfl : (T.hom.toFunctor.obj (1 : Fin 3)).1 = a₁)
        (rfl : (T.hom.toFunctor.obj (2 : Fin 3)).1 = a₂)
        α₂ (eqToHom_rfl_wrap α₂)⟩
  | ⟨⟨2, _⟩, _, _⟩, ⟨⟨0, _⟩, _, _⟩, u => False.elim (expPb_fin_hom_false u Nat.zero_lt_two)
  | ⟨⟨2, _⟩, _, _⟩, ⟨⟨1, _⟩, _, _⟩, u => False.elim (expPb_fin_hom_false u (Nat.lt_succ_self 1))
  | ⟨⟨2, _⟩, _, _⟩, ⟨⟨2, _⟩, _, _⟩, u =>
      ⟨u.snd.1, expPbProd3_fst_id f T.hom u
        (rfl : (T.hom.toFunctor.obj (2 : Fin 3)).1 = a₂)
        (rfl : (T.hom.toFunctor.obj (2 : Fin 3)).1 = a₂)
        (eqToHom_rfl_wrap (𝟙 a₂))⟩

private lemma qMkGFunMap_comp {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ a₂ : ↑A}
    (α₁ : a₀ ⟶ a₁) (α₂ : a₁ ⟶ a₂) (bTag : Bool)
    {s t w : ExpPb (triOver α₁ α₂ (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)).hom
      (prodFin3 f)} (u : s ⟶ t) (v : t ⟶ w) :
    qMkGFunMap f α₁ α₂ bTag (u ≫ v) =
      qMkGFunMap f α₁ α₂ bTag u ≫ qMkGFunMap f α₁ α₂ bTag v := by
  let T := triOver α₁ α₂ (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)
  cases s with | mk s1 s2 s3 =>
  cases t with | mk t1 t2 t3 =>
  cases w with | mk w1 w2 w3 =>
  rcases catFin3_eq s1 with rfl | rfl | rfl <;>
    rcases catFin3_eq t1 with rfl | rfl | rfl <;>
    rcases catFin3_eq w1 with rfl | rfl | rfl
  · rfl
  · rfl
  · refine qCross_ext rfl ?_
    let u0 : FiberHom f a₀
        ⟨s2.1,
          (congrArg _root_.Prod.fst (s3 : (a₀, (0 : Fin 3)) = (f.toFunctor.obj s2.1, s2.2))).symm⟩
        ⟨t2.1,
          (congrArg _root_.Prod.fst (t3 : (a₀, (0 : Fin 3)) = (f.toFunctor.obj t2.1, t2.2))).symm⟩
          :=
      ⟨u.snd.1, expPbProd3_fst_id f T.hom u
        (rfl : (T.hom.toFunctor.obj (0 : Fin 3)).1 = a₀)
        (rfl : (T.hom.toFunctor.obj (0 : Fin 3)).1 = a₀)
        (eqToHom_rfl_wrap (𝟙 a₀))⟩
    let c2 : ArrowCross f (α₁ ≫ α₂)
        ⟨t2.1,
          (congrArg _root_.Prod.fst (t3 : (a₀, (0 : Fin 3)) = (f.toFunctor.obj t2.1, t2.2))).symm⟩
        ⟨w2.1,
          (congrArg _root_.Prod.fst (w3 : (a₂, (2 : Fin 3)) = (f.toFunctor.obj w2.1, w2.2))).symm⟩
          :=
      ⟨v.snd.1, expPbProd3_fst_hom f T.hom v
        (rfl : (T.hom.toFunctor.obj (0 : Fin 3)).1 = a₀)
        (rfl : (T.hom.toFunctor.obj (2 : Fin 3)).1 = a₂)
        (α₁ ≫ α₂) (eqToHom_rfl_wrap (α₁ ≫ α₂))⟩
    exact (bool_or_of_imp bTag (isFactored_left u0 c2)).symm
  · exact False.elim (expPb_fin_hom_false v (by decide))
  · rfl
  · refine qCross_ext rfl ?_
    let c1 : ArrowCross f α₁
        ⟨s2.1,
          (congrArg _root_.Prod.fst (s3 : (a₀, (0 : Fin 3)) = (f.toFunctor.obj s2.1, s2.2))).symm⟩
        ⟨t2.1,
          (congrArg _root_.Prod.fst (t3 : (a₁, (1 : Fin 3)) = (f.toFunctor.obj t2.1, t2.2))).symm⟩
          :=
      ⟨u.snd.1, expPbProd3_fst_hom f T.hom u
        (rfl : (T.hom.toFunctor.obj (0 : Fin 3)).1 = a₀)
        (rfl : (T.hom.toFunctor.obj (1 : Fin 3)).1 = a₁)
        α₁ (eqToHom_rfl_wrap α₁)⟩
    let c2 : ArrowCross f α₂
        ⟨t2.1,
          (congrArg _root_.Prod.fst (t3 : (a₁, (1 : Fin 3)) = (f.toFunctor.obj t2.1, t2.2))).symm⟩
        ⟨w2.1,
          (congrArg _root_.Prod.fst (w3 : (a₂, (2 : Fin 3)) = (f.toFunctor.obj w2.1, w2.2))).symm⟩
          :=
      ⟨v.snd.1, expPbProd3_fst_hom f T.hom v
        (rfl : (T.hom.toFunctor.obj (1 : Fin 3)).1 = a₁)
        (rfl : (T.hom.toFunctor.obj (2 : Fin 3)).1 = a₂)
        α₂ (eqToHom_rfl_wrap α₂)⟩
    have hfac : IsFactored f α₁ α₂ (crossComp c1 c2) :=
      ⟨⟨t2.1,
        (congrArg _root_.Prod.fst (t3 : (a₁, (1 : Fin 3)) = (f.toFunctor.obj t2.1, t2.2))).symm⟩,
        c1, c2, rfl⟩
    change (bTag || decide (IsFactored f α₁ α₂ (crossComp c1 c2))) = true
    simp [hfac]
  · exact False.elim (expPb_fin_hom_false v (by decide))
  · exact False.elim (expPb_fin_hom_false v (by decide))
  · refine qCross_ext rfl ?_
    let c0 : ArrowCross f (α₁ ≫ α₂)
        ⟨s2.1,
          (congrArg _root_.Prod.fst (s3 : (a₀, (0 : Fin 3)) = (f.toFunctor.obj s2.1, s2.2))).symm⟩
        ⟨t2.1,
          (congrArg _root_.Prod.fst (t3 : (a₂, (2 : Fin 3)) = (f.toFunctor.obj t2.1, t2.2))).symm⟩
          :=
      ⟨u.snd.1, expPbProd3_fst_hom f T.hom u
        (rfl : (T.hom.toFunctor.obj (0 : Fin 3)).1 = a₀)
        (rfl : (T.hom.toFunctor.obj (2 : Fin 3)).1 = a₂)
        (α₁ ≫ α₂) (eqToHom_rfl_wrap (α₁ ≫ α₂))⟩
    let v2 : FiberHom f a₂
        ⟨t2.1,
          (congrArg _root_.Prod.fst (t3 : (a₂, (2 : Fin 3)) = (f.toFunctor.obj t2.1, t2.2))).symm⟩
        ⟨w2.1,
          (congrArg _root_.Prod.fst (w3 : (a₂, (2 : Fin 3)) = (f.toFunctor.obj w2.1, w2.2))).symm⟩
          :=
      ⟨v.snd.1, expPbProd3_fst_id f T.hom v
        (rfl : (T.hom.toFunctor.obj (2 : Fin 3)).1 = a₂)
        (rfl : (T.hom.toFunctor.obj (2 : Fin 3)).1 = a₂)
        (eqToHom_rfl_wrap (𝟙 a₂))⟩
    exact (bool_or_of_imp bTag (isFactored_right c0 v2)).symm
  · exact False.elim (expPb_fin_hom_false u (by decide))
  · exact False.elim (expPb_fin_hom_false u (by decide))
  · exact False.elim (expPb_fin_hom_false u (by decide))
  · exact False.elim (expPb_fin_hom_false v (by decide))
  · rfl
  · rfl
  · exact False.elim (expPb_fin_hom_false v (by decide))
  · exact False.elim (expPb_fin_hom_false v (by decide))
  · rfl
  · exact False.elim (expPb_fin_hom_false u (by decide))
  · exact False.elim (expPb_fin_hom_false u (by decide))
  · exact False.elim (expPb_fin_hom_false u (by decide))
  · exact False.elim (expPb_fin_hom_false u (by decide))
  · exact False.elim (expPb_fin_hom_false u (by decide))
  · exact False.elim (expPb_fin_hom_false u (by decide))
  · exact False.elim (expPb_fin_hom_false v (by decide))
  · exact False.elim (expPb_fin_hom_false v (by decide))
  · rfl

private noncomputable def qMkGFun {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ a₂ : ↑A}
    (α₁ : a₀ ⟶ a₁) (α₂ : a₁ ⟶ a₂) (bTag : Bool) :
    Cat.of (ExpPb (triOver α₁ α₂ (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)).hom
      (prodFin3 f)) ⟶ Cat.of (QObj f α₁ α₂) :=
  Functor.toCatHom
    { obj := qMkGFunObj f α₁ α₂
      map := qMkGFunMap f α₁ α₂ bTag
      map_id := fun s => by
        cases s with | mk s1 s2 s3 =>
        rcases catFin3_eq s1 with rfl | rfl | rfl <;> rfl
      map_comp := fun u v => qMkGFunMap_comp f α₁ α₂ bTag u v }

private noncomputable def qMkG {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ a₂ : ↑A}
    (α₁ : a₀ ⟶ a₁) (α₂ : a₁ ⟶ a₂) (bTag : Bool) :
    Over.mk (expPbSnd (triOver α₁ α₂ (by decide : (0 : Fin 3) ≤ 1)
        (by decide : (1 : Fin 3) ≤ 2)).hom
      (prodFin3 f)) ⟶ qOver f α₁ α₂ :=
  let T := triOver α₁ α₂ (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)
  Over.homMk (qMkGFun f α₁ α₂ bTag)
    (catHom_ext
      (fun s => by
        cases s with | mk s1 s2 s3 =>
        rcases catFin3_eq s1 with rfl | rfl | rfl
        · have h2 : (0 : Fin 3) = s2.2 := congrArg _root_.Prod.snd s3
          exact (_root_.Prod.ext rfl h2 : (s2.1, (0 : Fin 3)) = s2)
        · have h2 : (1 : Fin 3) = s2.2 := congrArg _root_.Prod.snd s3
          exact (_root_.Prod.ext rfl h2 : (s2.1, (1 : Fin 3)) = s2)
        · have h2 : (2 : Fin 3) = s2.2 := congrArg _root_.Prod.snd s3
          exact (_root_.Prod.ext rfl h2 : (s2.1, (2 : Fin 3)) = s2))
      (fun {s t} u => by
        cases s with | mk s1 s2 s3 =>
        cases t with | mk t1 t2 t3 =>
        rcases catFin3_eq s1 with rfl | rfl | rfl <;> rcases catFin3_eq t1 with rfl | rfl | rfl
        · exact expPbProd3_snd_hom f T.hom u
            (congrArg _root_.Prod.snd s3 : (0 : Fin 3) = s2.2)
            (congrArg _root_.Prod.snd t3 : (0 : Fin 3) = t2.2) (𝟙 (0 : Fin 3))
        · exact expPbProd3_snd_hom f T.hom u
            (congrArg _root_.Prod.snd s3 : (0 : Fin 3) = s2.2)
            (congrArg _root_.Prod.snd t3 : (1 : Fin 3) = t2.2)
            (homOfLE (by decide : (0 : Fin 3) ≤ 1))
        · exact expPbProd3_snd_hom f T.hom u
            (congrArg _root_.Prod.snd s3 : (0 : Fin 3) = s2.2)
            (congrArg _root_.Prod.snd t3 : (2 : Fin 3) = t2.2)
            (homOfLE (by decide : (0 : Fin 3) ≤ 2))
        · exact False.elim (expPb_fin_hom_false u (by decide))
        · exact expPbProd3_snd_hom f T.hom u
            (congrArg _root_.Prod.snd s3 : (1 : Fin 3) = s2.2)
            (congrArg _root_.Prod.snd t3 : (1 : Fin 3) = t2.2) (𝟙 (1 : Fin 3))
        · exact expPbProd3_snd_hom f T.hom u
            (congrArg _root_.Prod.snd s3 : (1 : Fin 3) = s2.2)
            (congrArg _root_.Prod.snd t3 : (2 : Fin 3) = t2.2)
            (homOfLE (by decide : (1 : Fin 3) ≤ 2))
        · exact False.elim (expPb_fin_hom_false u (by decide))
        · exact False.elim (expPb_fin_hom_false u (by decide))
        · exact expPbProd3_snd_hom f T.hom u
            (congrArg _root_.Prod.snd s3 : (2 : Fin 3) = s2.2)
            (congrArg _root_.Prod.snd t3 : (2 : Fin 3) = t2.2) (𝟙 (2 : Fin 3))))

/-- Conduche factorization lifting from any right adjoint `Pi3` to `Over.pullback (prodFin3 f)`. -/
private lemma exists_lift_of_adj3 {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3)
    {a₀ a₁ a₂ : ↑A} (α₁ : a₀ ⟶ a₁) (α₂ : a₁ ⟶ a₂)
    {b₀ : Fiber f a₀} {b₂ : Fiber f a₂} (c : ArrowCross f (α₁ ≫ α₂) b₀ b₂) :
    IsFactored f α₁ α₂ c := by
  let h01 : (0 : Fin 3) ≤ 1 := by decide
  let h12 : (1 : Fin 3) ≤ 2 := by decide
  let h02 : (0 : Fin 3) ≤ 2 := by decide
  let T := triOver α₁ α₂ h01 h12
  let Qover := qOver f α₁ α₂
  let uF : T ⟶ Pi3.obj Qover :=
    adj3.homEquiv T Qover ((overPullbackIso (prodFin3 f) T).hom ≫ qMkG f α₁ α₂ false)
  let uT : T ⟶ Pi3.obj Qover :=
    adj3.homEquiv T Qover ((overPullbackIso (prodFin3 f) T).hom ≫ qMkG f α₁ α₂ true)
  have h01_eq : triD01 α₁ α₂ h01 h12 ≫ uF = triD01 α₁ α₂ h01 h12 ≫ uT := by
    dsimp [uF, uT]
    rw [← adj3.homEquiv_naturality_left, ← adj3.homEquiv_naturality_left]
    congr 1
    apply Over.OverMorphism.ext
    rw [← Category.assoc, ← Category.assoc]
    simp only [Over.comp_left]
    rw [overPullbackIso_nat]
    simp only [Category.assoc]
    congr 1
    exact catHom_ext
      (fun s => by cases s with | mk s1 s2 s3 => rcases catFin2_eq s1 with rfl | rfl <;> rfl)
      (fun {s t} u => by
        cases s with | mk s1 s2 s3 =>
        cases t with | mk t1 t2 t3 =>
        rcases catFin2_eq s1 with rfl | rfl <;> rcases catFin2_eq t1 with rfl | rfl
        · exact eqToHom_rfl_wrap _
        · exact eqToHom_rfl_wrap _
        · exact False.elim (expPb_fin_hom_false u (by decide))
        · exact eqToHom_rfl_wrap _)
  have h12_eq : triD12 α₁ α₂ h01 h12 ≫ uF = triD12 α₁ α₂ h01 h12 ≫ uT := by
    dsimp [uF, uT]
    rw [← adj3.homEquiv_naturality_left, ← adj3.homEquiv_naturality_left]
    congr 1
    apply Over.OverMorphism.ext
    rw [← Category.assoc, ← Category.assoc]
    simp only [Over.comp_left]
    rw [overPullbackIso_nat]
    simp only [Category.assoc]
    congr 1
    exact catHom_ext
      (fun s => by cases s with | mk s1 s2 s3 => rcases catFin2_eq s1 with rfl | rfl <;> rfl)
      (fun {s t} u => by
        cases s with | mk s1 s2 s3 =>
        cases t with | mk t1 t2 t3 =>
        rcases catFin2_eq s1 with rfl | rfl <;> rcases catFin2_eq t1 with rfl | rfl
        · exact eqToHom_rfl_wrap _
        · exact eqToHom_rfl_wrap _
        · exact False.elim (expPb_fin_hom_false u (by decide))
        · exact eqToHom_rfl_wrap _)
  have huEq : uF = uT := by
    apply Over.OverMorphism.ext
    have hO0 : uF.left.toFunctor.obj (0 : Fin 3) = uT.left.toFunctor.obj (0 : Fin 3) :=
      catHom_eq_obj (congrArg CommaMorphism.left h01_eq) (0 : Fin 2)
    have hO1 : uF.left.toFunctor.obj (1 : Fin 3) = uT.left.toFunctor.obj (1 : Fin 3) :=
      catHom_eq_obj (congrArg CommaMorphism.left h01_eq) (1 : Fin 2)
    have hO2 : uF.left.toFunctor.obj (2 : Fin 3) = uT.left.toFunctor.obj (2 : Fin 3) :=
      catHom_eq_obj (congrArg CommaMorphism.left h12_eq) (1 : Fin 2)
    have hM01 : uF.left.toFunctor.map fin3_01 =
        eqToHom hO0 ≫ uT.left.toFunctor.map fin3_01 ≫ eqToHom hO1.symm :=
      catHom_eq_map (congrArg CommaMorphism.left h01_eq) fin2_01
    have hM12 : uF.left.toFunctor.map fin3_12 =
        eqToHom hO1 ≫ uT.left.toFunctor.map fin3_12 ≫ eqToHom hO2.symm :=
      catHom_eq_map (congrArg CommaMorphism.left h12_eq) fin2_01
    refine catHom_ext
      (fun k => by rcases catFin3_eq k with rfl | rfl | rfl; exact hO0; exact hO1; exact hO2)
      (fun {k l} v => by
        rcases catFin3_eq k with rfl | rfl | rfl <;> rcases catFin3_eq l with rfl | rfl | rfl
        · have hv : v = 𝟙 ((0 : Fin 3) : ↑(Cat.of (Fin 3))) := catFin_hom_eq _ _
          subst hv; exact catHom_map_id_eq hO0
        · have hv : v = fin3_01 := catFin_hom_eq _ _; subst hv; exact hM01
        · have hv : v = fin3_01 ≫ fin3_12 := catFin_hom_eq _ _
          subst hv; exact catHom_map_comp_eq (hz := hO2) hM01 hM12
        · exact False.elim (catFin_hom_false v (by decide))
        · have hv : v = 𝟙 ((1 : Fin 3) : ↑(Cat.of (Fin 3))) := catFin_hom_eq _ _
          subst hv; exact catHom_map_id_eq hO1
        · have hv : v = fin3_12 := catFin_hom_eq _ _; subst hv; exact hM12
        · exact False.elim (catFin_hom_false v (by decide))
        · exact False.elim (catFin_hom_false v (by decide))
        · have hv : v = 𝟙 ((2 : Fin 3) : ↑(Cat.of (Fin 3))) := catFin_hom_eq _ _
          subst hv; exact catHom_map_id_eq hO2)
  have hgEq : qMkG f α₁ α₂ false = qMkG f α₁ α₂ true := by
    have h1 := (adj3.homEquiv T Qover).injective huEq
    calc qMkG f α₁ α₂ false = (overPullbackIso (prodFin3 f) T).inv ≫
            ((overPullbackIso (prodFin3 f) T).hom ≫ qMkG f α₁ α₂ false) := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = (overPullbackIso (prodFin3 f) T).inv ≫
            ((overPullbackIso (prodFin3 f) T).hom ≫ qMkG f α₁ α₂ true) := by rw [h1]
      _ = qMkG f α₁ α₂ true := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let q0 : ExpPb T.hom (prodFin3 f) :=
    ⟨(0 : Fin 3), (b₀.1, 0),
      (_root_.Prod.ext b₀.2.symm rfl : (a₀, (0 : Fin 3)) = (f.toFunctor.obj b₀.1, 0))⟩
  let q2 : ExpPb T.hom (prodFin3 f) :=
    ⟨(2 : Fin 3), (b₂.1, 2),
      (_root_.Prod.ext b₂.2.symm rfl : (a₂, (2 : Fin 3)) = (f.toFunctor.obj b₂.1, 2))⟩
  let e : q0 ⟶ q2 :=
    ⟨fin3_02, (c.hom, homOfLE h02), by
      have hs : (a₀, (0 : Fin 3)) = (f.toFunctor.obj b₀.1, 0) := _root_.Prod.ext b₀.2.symm rfl
      have ht : (f.toFunctor.obj b₂.1, (2 : Fin 3)) = (a₂, 2) := _root_.Prod.ext b₂.2 rfl
      change ((α₁ ≫ α₂, homOfLE h02) : (a₀, 0) ⟶ (a₂, 2)) =
        eqToHom hs ≫ (f.toFunctor.map c.hom, homOfLE h02) ≫ eqToHom ht
      rw [prod_eqToHom hs, prod_eqToHom ht]
      apply _root_.Prod.ext; dsimp; rw [c.map_eq]; simp [Category.assoc]
      exact Subsingleton.elim _ _⟩
  have hme := catHom_eq_map (congrArg CommaMorphism.left hgEq) e
  have hme' : qMkGFunMap f α₁ α₂ false e = qMkGFunMap f α₁ α₂ true e := by
    change qMkGFunMap f α₁ α₂ false e =
      eqToHom rfl ≫ qMkGFunMap f α₁ α₂ true e ≫ eqToHom rfl at hme
    simpa using hme
  have htag := congrArg (fun x : QCross f α₁ α₂ b₀ b₂ => x.tag) hme'
  dsimp only [qMkGFunMap, q0, q2, e] at htag
  simpa using htag

/-! ### Section 3: Necessity (`IsStrongPiProf f → StrongCond f`) -/

/-- General data for building a composite category over `B × Fin 3`. -/
private structure ProfData (B : Cat.{0, 0}) where
  C0 : Type
  C1 : Type
  C2 : Type
  cat0 : Category C0
  cat1 : Category C1
  cat2 : Category C2
  p0 : C0 ⥤ ↑B
  p1 : C1 ⥤ ↑B
  p2 : C2 ⥤ ↑B
  H : C0 → C1 → Type
  K : C1 → C2 → Type
  pH : ∀ {x y}, H x y → (p0.obj x ⟶ p1.obj y)
  pK : ∀ {y z}, K y z → (p1.obj y ⟶ p2.obj z)
  hL : ∀ {x' x y}, (x' ⟶ x) → H x y → H x' y
  hR : ∀ {x y y'}, H x y → (y ⟶ y') → H x y'
  kL : ∀ {y' y z}, (y' ⟶ y) → K y z → K y' z
  kR : ∀ {y z z'}, K y z → (z ⟶ z') → K y z'
  pH_hL : ∀ {x' x y} (u : x' ⟶ x) (h : H x y), pH (hL u h) = p0.map u ≫ pH h
  pH_hR : ∀ {x y y'} (h : H x y) (v : y ⟶ y'), pH (hR h v) = pH h ≫ p1.map v
  pK_kL : ∀ {y' y z} (v : y' ⟶ y) (k : K y z), pK (kL v k) = p1.map v ≫ pK k
  pK_kR : ∀ {y z z'} (k : K y z) (w : z ⟶ z'), pK (kR k w) = pK k ≫ p2.map w
  hL_id : ∀ {x y} (h : H x y), hL (𝟙 x) h = h
  hL_comp : ∀ {x'' x' x y} (u : x'' ⟶ x') (v : x' ⟶ x) (h : H x y),
    hL (u ≫ v) h = hL u (hL v h)
  hR_id : ∀ {x y} (h : H x y), hR h (𝟙 y) = h
  hR_comp : ∀ {x y y' y''} (h : H x y) (u : y ⟶ y') (v : y' ⟶ y''),
    hR h (u ≫ v) = hR (hR h u) v
  hLR : ∀ {x' x y y'} (u : x' ⟶ x) (h : H x y) (v : y ⟶ y'),
    hR (hL u h) v = hL u (hR h v)
  kL_id : ∀ {y z} (k : K y z), kL (𝟙 y) k = k
  kL_comp : ∀ {y'' y' y z} (u : y'' ⟶ y') (v : y' ⟶ y) (k : K y z),
    kL (u ≫ v) k = kL u (kL v k)
  kR_id : ∀ {y z} (k : K y z), kR k (𝟙 z) = k
  kR_comp : ∀ {y z z' z''} (k : K y z) (u : z ⟶ z') (v : z' ⟶ z''),
    kR k (u ≫ v) = kR (kR k u) v
  kLR : ∀ {y' y z z'} (v : y' ⟶ y) (k : K y z) (w : z ⟶ z'),
    kR (kL v k) w = kL v (kR k w)

private instance profDataCat0 {B : Cat.{0, 0}} (D : ProfData B) : Category D.C0 := D.cat0
private instance profDataCat1 {B : Cat.{0, 0}} (D : ProfData B) : Category D.C1 := D.cat1
private instance profDataCat2 {B : Cat.{0, 0}} (D : ProfData B) : Category D.C2 := D.cat2

private structure HKGen {B : Cat.{0, 0}} (D : ProfData B) (x : D.C0) (z : D.C2) where
  mid : D.C1
  fst : D.H x mid
  snd : D.K mid z

private def HKRel {B : Cat.{0, 0}} (D : ProfData B) (x : D.C0) (z : D.C2)
    (a b : HKGen D x z) : Prop :=
  ∃ v : a.mid ⟶ b.mid, D.hR a.fst v = b.fst ∧ a.snd = D.kL v b.snd

private abbrev HKComp {B : Cat.{0, 0}} (D : ProfData B) (x : D.C0) (z : D.C2) : Type :=
  Quot (HKRel D x z)

private def hkLmap {B : Cat.{0, 0}} (D : ProfData B) {x' x : D.C0} {z : D.C2} (u : x' ⟶ x) :
    HKComp D x z → HKComp D x' z :=
  Quot.lift (fun g => Quot.mk (HKRel D x' z) ⟨g.mid, D.hL u g.fst, g.snd⟩) (by
    rintro a b ⟨v, h1, h2⟩
    exact Quot.sound ⟨v, by rw [D.hLR, h1], h2⟩)

private def hkRmap {B : Cat.{0, 0}} (D : ProfData B) {x : D.C0} {z z' : D.C2} (w : z ⟶ z') :
    HKComp D x z → HKComp D x z' :=
  Quot.lift (fun g => Quot.mk (HKRel D x z') ⟨g.mid, g.fst, D.kR g.snd w⟩) (by
    rintro a b ⟨v, h1, h2⟩
    exact Quot.sound ⟨v, h1, by rw [h2, D.kLR]⟩)

private def pHK {B : Cat.{0, 0}} (D : ProfData B) {x : D.C0} {z : D.C2} :
    HKComp D x z → (D.p0.obj x ⟶ D.p2.obj z) :=
  Quot.lift (fun g => D.pH g.fst ≫ D.pK g.snd) (by
    rintro a b ⟨v, h1, h2⟩
    rw [← h1, D.pH_hR, h2, D.pK_kL, Category.assoc])

private inductive MCObj {B : Cat.{0, 0}} (D : ProfData B) : Type
  | in0 (x : D.C0)
  | in1 (y : D.C1)
  | in2 (z : D.C2)

private def MCHom {B : Cat.{0, 0}} (D : ProfData B) : MCObj D → MCObj D → Type
  | .in0 x, .in0 x' => x ⟶ x'
  | .in1 y, .in1 y' => y ⟶ y'
  | .in2 z, .in2 z' => z ⟶ z'
  | .in0 x, .in1 y => D.H x y
  | .in1 y, .in2 z => D.K y z
  | .in0 x, .in2 z => HKComp D x z
  | .in1 _, .in0 _ => PEmpty
  | .in2 _, .in0 _ => PEmpty
  | .in2 _, .in1 _ => PEmpty

private instance mcCat {B : Cat.{0, 0}} (D : ProfData B) : Category (MCObj D) where
  Hom := MCHom D
  id x := match x with
    | .in0 x => 𝟙 x
    | .in1 y => 𝟙 y
    | .in2 z => 𝟙 z
  comp {x y z} u v := match x, y, z, u, v with
    | .in0 _, .in0 _, .in0 _, u, v => u ≫ v
    | .in1 _, .in1 _, .in1 _, u, v => u ≫ v
    | .in2 _, .in2 _, .in2 _, u, v => u ≫ v
    | .in0 _, .in0 _, .in1 _, u, v => D.hL u v
    | .in0 _, .in1 _, .in1 _, u, v => D.hR u v
    | .in1 _, .in1 _, .in2 _, u, v => D.kL u v
    | .in1 _, .in2 _, .in2 _, u, v => D.kR u v
    | .in0 _, .in1 _, .in2 _, u, v => Quot.mk (HKRel D _ _) ⟨_, u, v⟩
    | .in0 _, .in0 _, .in2 _, u, v => hkLmap D u v
    | .in0 _, .in2 _, .in2 _, u, v => hkRmap D v u
    | .in1 _, .in0 _, _, u, _ => PEmpty.elim u
    | .in2 _, .in0 _, _, u, _ => PEmpty.elim u
    | .in2 _, .in1 _, _, u, _ => PEmpty.elim u
    | _, .in1 _, .in0 _, _, v => PEmpty.elim v
    | _, .in2 _, .in0 _, _, v => PEmpty.elim v
    | _, .in2 _, .in1 _, _, v => PEmpty.elim v
  id_comp {x y} u := by
    match x, y, u with
    | .in0 _, .in0 _, _ => exact Category.id_comp _
    | .in1 _, .in1 _, _ => exact Category.id_comp _
    | .in2 _, .in2 _, _ => exact Category.id_comp _
    | .in0 _, .in1 _, u => exact D.hL_id u
    | .in1 _, .in2 _, u => exact D.kL_id u
    | .in0 _, .in2 _, u =>
      induction u using Quot.ind with
      | _ g => exact congrArg (Quot.mk _) (by cases g; dsimp [D.hL_id]; rw [D.hL_id])
    | .in1 _, .in0 _, u => exact PEmpty.elim u
    | .in2 _, .in0 _, u => exact PEmpty.elim u
    | .in2 _, .in1 _, u => exact PEmpty.elim u
  comp_id {x y} u := by
    match x, y, u with
    | .in0 _, .in0 _, _ => exact Category.comp_id _
    | .in1 _, .in1 _, _ => exact Category.comp_id _
    | .in2 _, .in2 _, _ => exact Category.comp_id _
    | .in0 _, .in1 _, u => exact D.hR_id u
    | .in1 _, .in2 _, u => exact D.kR_id u
    | .in0 _, .in2 _, u =>
      induction u using Quot.ind with
      | _ g => exact congrArg (Quot.mk _) (by cases g; dsimp [D.kR_id]; rw [D.kR_id])
    | .in1 _, .in0 _, u => exact PEmpty.elim u
    | .in2 _, .in0 _, u => exact PEmpty.elim u
    | .in2 _, .in1 _, u => exact PEmpty.elim u
  assoc {x y z w} u v t := by
    match x, y, z, w, u, v, t with
    | .in0 _, .in0 _, .in0 _, .in0 _, _, _, _ => exact Category.assoc _ _ _
    | .in1 _, .in1 _, .in1 _, .in1 _, _, _, _ => exact Category.assoc _ _ _
    | .in2 _, .in2 _, .in2 _, .in2 _, _, _, _ => exact Category.assoc _ _ _
    | .in0 _, .in0 _, .in0 _, .in1 _, u, v, t => exact D.hL_comp u v t
    | .in0 _, .in0 _, .in1 _, .in1 _, u, v, t => exact D.hLR u v t
    | .in0 _, .in1 _, .in1 _, .in1 _, u, v, t => exact (D.hR_comp u v t).symm
    | .in1 _, .in1 _, .in1 _, .in2 _, u, v, t => exact D.kL_comp u v t
    | .in1 _, .in1 _, .in2 _, .in2 _, u, v, t => exact D.kLR u v t
    | .in1 _, .in2 _, .in2 _, .in2 _, u, v, t => exact (D.kR_comp u v t).symm
    | .in0 _, .in0 _, .in1 _, .in2 _, _, _, _ => rfl
    | .in0 _, .in1 _, .in1 _, .in2 _, u, v, t =>
      exact (Quot.sound ⟨(v : _ ⟶ _), rfl, rfl⟩ :
        Quot.mk (HKRel D _ _) ⟨_, u, D.kL v t⟩ = Quot.mk (HKRel D _ _) ⟨_, D.hR u v, t⟩).symm
    | .in0 _, .in1 _, .in2 _, .in2 _, _, _, _ => rfl
    | .in0 _, .in0 _, .in0 _, .in2 _, u, v, t =>
      induction t using Quot.ind with
      | _ g =>
        exact congrArg (fun q => Quot.mk (HKRel D _ _) ⟨g.mid, q, g.snd⟩) (D.hL_comp u v g.fst)
    | .in0 _, .in0 _, .in2 _, .in2 _, u, v, t =>
      induction v using Quot.ind with
      | _ g => rfl
    | .in0 _, .in2 _, .in2 _, .in2 _, u, v, t =>
      induction u using Quot.ind with
      | _ g =>
        exact congrArg (fun q => Quot.mk (HKRel D _ _) ⟨g.mid, g.fst, q⟩) (D.kR_comp g.snd v t).symm
    | .in1 _, .in0 _, _, _, u, _, _ => exact PEmpty.elim u
    | .in2 _, .in0 _, _, _, u, _, _ => exact PEmpty.elim u
    | .in2 _, .in1 _, _, _, u, _, _ => exact PEmpty.elim u
    | _, .in1 _, .in0 _, _, _, v, _ => exact PEmpty.elim v
    | _, .in2 _, .in0 _, _, _, v, _ => exact PEmpty.elim v
    | _, .in2 _, .in1 _, _, _, v, _ => exact PEmpty.elim v
    | _, _, .in1 _, .in0 _, _, _, t => exact PEmpty.elim t
    | _, _, .in2 _, .in0 _, _, _, t => exact PEmpty.elim t
    | _, _, .in2 _, .in1 _, _, _, t => exact PEmpty.elim t

private def mkComposite {B : Cat.{0, 0}} (D : ProfData B) : Over (Cat.of (↑B × Fin 3)) :=
  Over.mk (Functor.toCatHom (C := MCObj D)
    { obj := fun x => match x with
        | .in0 x => (D.p0.obj x, 0)
        | .in1 y => (D.p1.obj y, 1)
        | .in2 z => (D.p2.obj z, 2)
      map := fun {x y} u => match x, y, u with
        | .in0 _, .in0 _, u => (D.p0.map u, 𝟙 0)
        | .in1 _, .in1 _, u => (D.p1.map u, 𝟙 1)
        | .in2 _, .in2 _, u => (D.p2.map u, 𝟙 2)
        | .in0 _, .in1 _, u => (D.pH u, homOfLE (by decide : (0 : Fin 3) ≤ 1))
        | .in1 _, .in2 _, u => (D.pK u, homOfLE (by decide : (1 : Fin 3) ≤ 2))
        | .in0 _, .in2 _, u => (pHK D u, homOfLE (by decide : (0 : Fin 3) ≤ 2))
        | .in1 _, .in0 _, u => PEmpty.elim u
        | .in2 _, .in0 _, u => PEmpty.elim u
        | .in2 _, .in1 _, u => PEmpty.elim u
      map_id := fun x => by
        cases x with
        | in0 x => exact _root_.Prod.ext (D.p0.map_id x) rfl
        | in1 y => exact _root_.Prod.ext (D.p1.map_id y) rfl
        | in2 z => exact _root_.Prod.ext (D.p2.map_id z) rfl
      map_comp := fun {x y z} u v => by
        match x, y, z, u, v with
        | .in0 _, .in0 _, .in0 _, u, v =>
          exact _root_.Prod.ext (D.p0.map_comp u v) (Subsingleton.elim _ _)
        | .in1 _, .in1 _, .in1 _, u, v =>
          exact _root_.Prod.ext (D.p1.map_comp u v) (Subsingleton.elim _ _)
        | .in2 _, .in2 _, .in2 _, u, v =>
          exact _root_.Prod.ext (D.p2.map_comp u v) (Subsingleton.elim _ _)
        | .in0 _, .in0 _, .in1 _, u, v =>
          exact _root_.Prod.ext (D.pH_hL u v) (Subsingleton.elim _ _)
        | .in0 _, .in1 _, .in1 _, u, v =>
          exact _root_.Prod.ext (D.pH_hR u v) (Subsingleton.elim _ _)
        | .in1 _, .in1 _, .in2 _, u, v =>
          exact _root_.Prod.ext (D.pK_kL u v) (Subsingleton.elim _ _)
        | .in1 _, .in2 _, .in2 _, u, v =>
          exact _root_.Prod.ext (D.pK_kR u v) (Subsingleton.elim _ _)
        | .in0 _, .in1 _, .in2 _, _, _ =>
          exact _root_.Prod.ext rfl (Subsingleton.elim _ _)
        | .in0 _, .in0 _, .in2 _, u, v =>
          induction v using Quot.ind with
          | _ g =>
            refine _root_.Prod.ext ?_ (Subsingleton.elim _ _)
            exact (congrArg (· ≫ D.pK g.snd) (D.pH_hL u g.fst)).trans (Category.assoc _ _ _)
        | .in0 _, .in2 _, .in2 _, u, v =>
          induction u using Quot.ind with
          | _ g =>
            refine _root_.Prod.ext ?_ (Subsingleton.elim _ _)
            exact (congrArg (D.pH g.fst ≫ ·) (D.pK_kR g.snd v)).trans (Category.assoc _ _ _).symm
        | .in1 _, .in0 _, _, u, _ => exact PEmpty.elim u
        | .in2 _, .in0 _, _, u, _ => exact PEmpty.elim u
        | .in2 _, .in1 _, _, u, _ => exact PEmpty.elim u
        | _, .in1 _, .in0 _, _, v => exact PEmpty.elim v
        | _, .in2 _, .in0 _, _, v => exact PEmpty.elim v
        | _, .in2 _, .in1 _, _, v => exact PEmpty.elim v })

private lemma isComposite_mkComposite {B : Cat.{0, 0}} (D : ProfData B) :
    IsComposite (mkComposite D) := by
  rw [isComposite_iff_bijective]
  intro x z hx hz
  cases x with
  | in1 _ => cases hx
  | in2 _ => cases hx
  | in0 x0 =>
    cases z with
    | in0 _ => cases hz
    | in1 _ => cases hz
    | in2 z2 =>
      let inv : HKComp D x0 z2 → Coend (mkComposite D) (MCObj.in0 x0) (MCObj.in2 z2) :=
        Quot.lift (fun g => Quot.mk (CoendRel (mkComposite D) _ _)
          ⟨MCObj.in1 g.mid, rfl, g.fst, g.snd⟩)
          (by
            rintro a b ⟨v, h1, h2⟩
            exact Quot.sound ⟨(v : MCObj.in1 a.mid ⟶ MCObj.in1 b.mid), h1, h2⟩)
      refine ⟨fun c₁ c₂ hc => ?_, fun q => ?_⟩
      · have hleft : ∀ c : Coend (mkComposite D) (MCObj.in0 x0) (MCObj.in2 z2),
            inv (compMap (mkComposite D) (MCObj.in0 x0) (MCObj.in2 z2) c) = c := by
          intro c
          induction c using Quot.ind with
          | _ g =>
            cases g with | mk mid hm fst snd =>
            cases mid with
            | in0 _ => cases hm
            | in2 _ => cases hm
            | in1 y => rfl
        rw [← hleft c₁, ← hleft c₂, hc]
      · refine ⟨inv q, ?_⟩
        induction q using Quot.ind with
        | _ g => rfl

/-- Build a degree-0 fiber section into `mkComposite D`. -/
private def mkCompSec0 {B A : Cat.{0, 0}} {f : B ⟶ A} (D : ProfData B) (a : ↑A)
    (F0 : FiberCat f a ⥤ D.C0)
    (hobj : ∀ b : Fiber f a, D.p0.obj (F0.obj b) = b.1)
    (hmap : ∀ {b₀ b₁ : Fiber f a} (u : FiberHom f a b₀ b₁),
      D.p0.map (F0.map u) = eqToHom (hobj b₀) ≫ u.hom ≫ eqToHom (hobj b₁).symm) :
    Over.mk (fiberToB3 f a 0) ⟶ mkComposite D :=
  Over.homMk (Functor.toCatHom
    { obj := fun b => MCObj.in0 (F0.obj b)
      map := fun u => F0.map u
      map_id := fun b => F0.map_id b
      map_comp := fun u v => F0.map_comp u v })
    (catHom_ext
      (fun b => _root_.Prod.ext (hobj b) rfl)
      (fun {b₀ b₁} u => by
        have h0 : (D.p0.obj (F0.obj b₀), (0 : Fin 3)) = (b₀.1, 0) := _root_.Prod.ext (hobj b₀) rfl
        have h1 : (b₁.1, (0 : Fin 3)) = (D.p0.obj (F0.obj b₁), 0) :=
          _root_.Prod.ext (hobj b₁).symm rfl
        change ((D.p0.map (F0.map u), 𝟙 (0 : Fin 3)) :
          (D.p0.obj (F0.obj b₀), 0) ⟶ (D.p0.obj (F0.obj b₁), 0)) =
          eqToHom h0 ≫ (u.hom, 𝟙 0) ≫ eqToHom h1
        rw [prod_eqToHom h0, prod_eqToHom h1]
        exact _root_.Prod.ext (hmap u) (Subsingleton.elim _ _)))

/-- Build a degree-1 fiber section into `mkComposite D`. -/
private def mkCompSec1 {B A : Cat.{0, 0}} {f : B ⟶ A} (D : ProfData B) (a : ↑A)
    (F1 : FiberCat f a ⥤ D.C1)
    (hobj : ∀ b : Fiber f a, D.p1.obj (F1.obj b) = b.1)
    (hmap : ∀ {b₀ b₁ : Fiber f a} (u : FiberHom f a b₀ b₁),
      D.p1.map (F1.map u) = eqToHom (hobj b₀) ≫ u.hom ≫ eqToHom (hobj b₁).symm) :
    Over.mk (fiberToB3 f a 1) ⟶ mkComposite D :=
  Over.homMk (Functor.toCatHom
    { obj := fun b => MCObj.in1 (F1.obj b)
      map := fun u => F1.map u
      map_id := fun b => F1.map_id b
      map_comp := fun u v => F1.map_comp u v })
    (catHom_ext
      (fun b => _root_.Prod.ext (hobj b) rfl)
      (fun {b₀ b₁} u => by
        have h0 : (D.p1.obj (F1.obj b₀), (1 : Fin 3)) = (b₀.1, 1) := _root_.Prod.ext (hobj b₀) rfl
        have h1 : (b₁.1, (1 : Fin 3)) = (D.p1.obj (F1.obj b₁), 1) :=
          _root_.Prod.ext (hobj b₁).symm rfl
        change ((D.p1.map (F1.map u), 𝟙 (1 : Fin 3)) :
          (D.p1.obj (F1.obj b₀), 1) ⟶ (D.p1.obj (F1.obj b₁), 1)) =
          eqToHom h0 ≫ (u.hom, 𝟙 1) ≫ eqToHom h1
        rw [prod_eqToHom h0, prod_eqToHom h1]
        exact _root_.Prod.ext (hmap u) (Subsingleton.elim _ _)))

/-- Build a degree-2 fiber section into `mkComposite D`. -/
private def mkCompSec2 {B A : Cat.{0, 0}} {f : B ⟶ A} (D : ProfData B) (a : ↑A)
    (F2 : FiberCat f a ⥤ D.C2)
    (hobj : ∀ b : Fiber f a, D.p2.obj (F2.obj b) = b.1)
    (hmap : ∀ {b₀ b₁ : Fiber f a} (u : FiberHom f a b₀ b₁),
      D.p2.map (F2.map u) = eqToHom (hobj b₀) ≫ u.hom ≫ eqToHom (hobj b₁).symm) :
    Over.mk (fiberToB3 f a 2) ⟶ mkComposite D :=
  Over.homMk (Functor.toCatHom
    { obj := fun b => MCObj.in2 (F2.obj b)
      map := fun u => F2.map u
      map_id := fun b => F2.map_id b
      map_comp := fun u v => F2.map_comp u v })
    (catHom_ext
      (fun b => _root_.Prod.ext (hobj b) rfl)
      (fun {b₀ b₁} u => by
        have h0 : (D.p2.obj (F2.obj b₀), (2 : Fin 3)) = (b₀.1, 2) := _root_.Prod.ext (hobj b₀) rfl
        have h1 : (b₁.1, (2 : Fin 3)) = (D.p2.obj (F2.obj b₁), 2) :=
          _root_.Prod.ext (hobj b₁).symm rfl
        change ((D.p2.map (F2.map u), 𝟙 (2 : Fin 3)) :
          (D.p2.obj (F2.obj b₀), 2) ⟶ (D.p2.obj (F2.obj b₁), 2)) =
          eqToHom h0 ≫ (u.hom, 𝟙 2) ≫ eqToHom h1
        rw [prod_eqToHom h0, prod_eqToHom h1]
        exact _root_.Prod.ext (hmap u) (Subsingleton.elim _ _)))

/-- Every degree-1 fiber section into `mkComposite D` lands in `MCObj.in1`. -/
private lemma mcSec1_in1 {B A : Cat.{0, 0}} {f : B ⟶ A} (D : ProfData B) {a' : ↑A}
    (S₁ : Over.mk (fiberToB3 f a' 1) ⟶ mkComposite D) (b' : Fiber f a') :
    ∃ y : D.C1, S₁.left.toFunctor.obj (fiberCatObj f a' b') = MCObj.in1 y ∧ D.p1.obj y = b'.1 := by
  have h := fiberSec_obj S₁ b'
  generalize hx : S₁.left.toFunctor.obj (fiberCatObj f a' b') = x at h
  cases x with
  | in0 _ => cases (congrArg _root_.Prod.snd h)
  | in2 _ => cases (congrArg _root_.Prod.snd h)
  | in1 y => exact ⟨y, rfl, congrArg _root_.Prod.fst h⟩

private lemma eqToHom_conj_inj {C : Type*} [Category C] {a b c d : C}
    (h1 : a = b) (h2 : c = d) {u v : b ⟶ c}
    (heq : eqToHom h1 ≫ u ≫ eqToHom h2 = eqToHom h1 ≫ v ≫ eqToHom h2) : u = v := by
  subst h1; subst h2
  simpa using heq

private lemma prod3_hom_conj_fst {A : Cat.{0, 0}} {x y : ↑A × Fin 3}
    {a₀ a₁ : ↑A} {i j : Fin 3} (hle : i ≤ j)
    (hx : x = (a₀, i)) (hy : y = (a₁, j)) (u : x ⟶ y)
    (α : a₀ ⟶ a₁)
    (hα : α = eqToHom (congrArg _root_.Prod.fst hx).symm ≫ u.1 ≫
      eqToHom (congrArg _root_.Prod.fst hy)) :
    u = eqToHom hx ≫ ((α, homOfLE hle) : (a₀, i) ⟶ (a₁, j)) ≫ eqToHom hy.symm := by
  subst hx; subst hy
  subst hα
  apply _root_.Prod.ext
  · simp
  · exact Subsingleton.elim _ _

private lemma prod3_hom_conj_fst_eq {A : Cat.{0, 0}} {x y : ↑A × Fin 3}
    {a₀ a₁ : ↑A} {i j : Fin 3} {hle : i ≤ j}
    (hx : x = (a₀, i)) (hy : y = (a₁, j)) {u : x ⟶ y} {α : a₀ ⟶ a₁}
    (hu : u = eqToHom hx ≫ ((α, homOfLE hle) : (a₀, i) ⟶ (a₁, j)) ≫ eqToHom hy.symm) :
    u.1 = eqToHom (congrArg _root_.Prod.fst hx) ≫ α ≫
      eqToHom (congrArg _root_.Prod.fst hy).symm := by
  subst hx; subst hy; subst hu; simp

private lemma eqToHom_prod3_right {A : Cat.{0, 0}} {x y : ↑A × Fin 3}
    {a₀ a' : ↑A} {i j : Fin 3} (hle : i ≤ j)
    (hx : x = (a₀, i)) (hy : y = (a', j)) (hy' : y = (a₀, j)) (ha : a' = a₀) :
    eqToHom hx ≫ ((eqToHom ha.symm, homOfLE hle) : (a₀, i) ⟶ (a', j)) ≫ eqToHom hy.symm =
      eqToHom hx ≫ ((𝟙 a₀, homOfLE hle) : (a₀, i) ⟶ (a₀, j)) ≫ eqToHom hy'.symm := by
  subst ha; rfl

private lemma eqToHom_prod3_left {A : Cat.{0, 0}} {y z : ↑A × Fin 3}
    {a' a₁ : ↑A} {i j : Fin 3} (hle : i ≤ j)
    (hy : y = (a', i)) (hy' : y = (a₁, i)) (hz : z = (a₁, j)) (ha : a' = a₁) :
    eqToHom hy ≫ ((eqToHom ha, homOfLE hle) : (a', i) ⟶ (a₁, j)) ≫ eqToHom hz.symm =
      eqToHom hy' ≫ ((𝟙 a₁, homOfLE hle) : (a₁, i) ⟶ (a₁, j)) ≫ eqToHom hz.symm := by
  subst ha; rfl

/-- Unpack a `CoendGen` of `X` over `A × Fin 3` into its middle object and base factorization. -/
private lemma coendGen_unpack {A : Cat.{0, 0}} {X : Over (Cat.of (↑A × Fin 3))}
    {a₀ a₁ : ↑A} {α : a₀ ⟶ a₁}
    {s₀ : { s : ↑X.left // X.hom.toFunctor.obj s = (a₀, 0) }}
    {s₂ : { s : ↑X.left // X.hom.toFunctor.obj s = (a₁, 2) }}
    (g : CoendGen X s₀.1 s₂.1)
    (hcomp : X.hom.toFunctor.map (g.fst ≫ g.snd) =
      eqToHom s₀.2 ≫ (α, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm) :
    let a' := (X.hom.toFunctor.obj g.mid).1
    let s₁ : { s : ↑X.left // X.hom.toFunctor.obj s = (a', 1) } :=
      ⟨g.mid, _root_.Prod.ext rfl g.mid_deg⟩
    let α₁ : a₀ ⟶ a' :=
      eqToHom (congrArg _root_.Prod.fst s₀.2).symm ≫ (X.hom.toFunctor.map g.fst).1
    let α₂ : a' ⟶ a₁ :=
      (X.hom.toFunctor.map g.snd).1 ≫ eqToHom (congrArg _root_.Prod.fst s₂.2)
    X.hom.toFunctor.map g.fst =
      eqToHom s₀.2 ≫ ((α₁, homOfLE (by decide : (0 : Fin 3) ≤ 1)) : (a₀, 0) ⟶ (a', 1)) ≫
        eqToHom s₁.2.symm ∧
    X.hom.toFunctor.map g.snd =
      eqToHom s₁.2 ≫ ((α₂, homOfLE (by decide : (1 : Fin 3) ≤ 2)) : (a', 1) ⟶ (a₁, 2)) ≫
        eqToHom s₂.2.symm ∧
    α₁ ≫ α₂ = α := by
  intro a' s₁ α₁ α₂
  have hm₁ : X.hom.toFunctor.map g.fst =
      eqToHom s₀.2 ≫ ((α₁, homOfLE (by decide : (0 : Fin 3) ≤ 1)) : (a₀, 0) ⟶ (a', 1)) ≫
        eqToHom s₁.2.symm :=
    prod3_hom_conj_fst (by decide : (0 : Fin 3) ≤ 1) s₀.2 s₁.2 (X.hom.toFunctor.map g.fst) α₁
      (by dsimp [α₁, s₁]; simp)
  have hm₂ : X.hom.toFunctor.map g.snd =
      eqToHom s₁.2 ≫ ((α₂, homOfLE (by decide : (1 : Fin 3) ≤ 2)) : (a', 1) ⟶ (a₁, 2)) ≫
        eqToHom s₂.2.symm :=
    prod3_hom_conj_fst (by decide : (1 : Fin 3) ≤ 2) s₁.2 s₂.2 (X.hom.toFunctor.map g.snd) α₂
      (by dsimp [α₂, s₁]; simp)
  have h12 := map_comp_prod_over X.hom s₀.2 s₁.2 s₂.2 hm₁ hm₂
  have hcancel := eqToHom_conj_inj s₀.2 s₂.2.symm (h12.symm.trans hcomp)
  exact ⟨hm₁, hm₂, congrArg _root_.Prod.fst hcancel⟩

/-- Unpack a `CoendRel` step in `X` over `A × Fin 3` into its base morphism `γ : a' ⟶ a''`. -/
private lemma coendRel_unpack {A : Cat.{0, 0}} {X : Over (Cat.of (↑A × Fin 3))}
    {a₀ a₁ : ↑A}
    {s₀ : { s : ↑X.left // X.hom.toFunctor.obj s = (a₀, 0) }}
    {s₂ : { s : ↑X.left // X.hom.toFunctor.obj s = (a₁, 2) }}
    {g g' : CoendGen X s₀.1 s₂.1}
    (u : g.mid ⟶ g'.mid) (h1 : g.fst ≫ u = g'.fst) (h2 : g.snd = u ≫ g'.snd) :
    let a' := (X.hom.toFunctor.obj g.mid).1
    let a'' := (X.hom.toFunctor.obj g'.mid).1
    let s₁ : { s : ↑X.left // X.hom.toFunctor.obj s = (a', 1) } :=
      ⟨g.mid, _root_.Prod.ext rfl g.mid_deg⟩
    let s₁' : { s : ↑X.left // X.hom.toFunctor.obj s = (a'', 1) } :=
      ⟨g'.mid, _root_.Prod.ext rfl g'.mid_deg⟩
    let α₁ : a₀ ⟶ a' :=
      eqToHom (congrArg _root_.Prod.fst s₀.2).symm ≫ (X.hom.toFunctor.map g.fst).1
    let α₂ : a' ⟶ a₁ :=
      (X.hom.toFunctor.map g.snd).1 ≫ eqToHom (congrArg _root_.Prod.fst s₂.2)
    let α₁' : a₀ ⟶ a'' :=
      eqToHom (congrArg _root_.Prod.fst s₀.2).symm ≫ (X.hom.toFunctor.map g'.fst).1
    let α₂' : a'' ⟶ a₁ :=
      (X.hom.toFunctor.map g'.snd).1 ≫ eqToHom (congrArg _root_.Prod.fst s₂.2)
    let γ : a' ⟶ a'' := (X.hom.toFunctor.map u).1
    X.hom.toFunctor.map u =
      eqToHom s₁.2 ≫ ((γ, homOfLE (le_refl (1 : Fin 3))) : (a', 1) ⟶ (a'', 1)) ≫
        eqToHom s₁'.2.symm ∧
    α₁ ≫ γ = α₁' ∧ γ ≫ α₂' = α₂ := by
  intro a' a'' s₁ s₁' α₁ α₂ α₁' α₂' γ
  have hu : X.hom.toFunctor.map u =
      eqToHom s₁.2 ≫ ((γ, homOfLE (le_refl (1 : Fin 3))) : (a', 1) ⟶ (a'', 1)) ≫
        eqToHom s₁'.2.symm :=
    prod3_hom_conj_fst (le_refl (1 : Fin 3)) s₁.2 s₁'.2 (X.hom.toFunctor.map u) γ
      (by dsimp [γ, s₁, s₁']; simp)
  have h1m : (X.hom.toFunctor.map g.fst).1 ≫ γ = (X.hom.toFunctor.map g'.fst).1 :=
    congrArg _root_.Prod.fst ((X.hom.toFunctor.map_comp g.fst u).symm.trans (congrArg _ h1))
  have h2m : γ ≫ (X.hom.toFunctor.map g'.snd).1 = (X.hom.toFunctor.map g.snd).1 :=
    congrArg _root_.Prod.fst ((X.hom.toFunctor.map_comp u g'.snd).symm.trans (congrArg _ h2.symm))
  refine ⟨hu, ?_, ?_⟩
  · dsimp [α₁, α₁']; rw [Category.assoc, h1m]
  · dsimp [α₂, α₂']; rw [← Category.assoc, h2m]

private lemma arrowCross_eq_eqToHom {B A : Cat.{0, 0}} {f : B ⟶ A} {a₀ a₁ : ↑A} {α : a₀ ⟶ a₁}
    {b₀ : Fiber f a₀} {b₁ : Fiber f a₁} (c : ArrowCross f α b₀ b₁)
    (h : a₀ = a₁) (hm : f.toFunctor.map c.hom = eqToHom (b₀.2.trans (h.trans b₁.2.symm))) :
    α = eqToHom h := by
  subst h
  have h1 : eqToHom b₀.2 ≫ α ≫ eqToHom b₁.2.symm =
      eqToHom b₀.2 ≫ 𝟙 a₀ ≫ eqToHom b₁.2.symm := by
    rw [← c.map_eq, hm, Category.id_comp, eqToHom_trans]
  have h2 := congrArg (fun x => eqToHom b₀.2.symm ≫ x ≫ eqToHom b₁.2) h1
  simpa [eqToHom_conj_cancel] using h2

private lemma morphLift_ext {B A : Cat.{0, 0}} {f : B ⟶ A} {a₀ a₁ : ↑A} {α : a₀ ⟶ a₁}
    {l₁ l₂ : MorphLift f α} (hd : l₁.dom = l₂.dom) (hc : l₁.cod = l₂.cod)
    (hh : l₁.hom = eqToHom (congrArg Subtype.val hd) ≫ l₂.hom ≫
      eqToHom (congrArg Subtype.val hc).symm) : l₁ = l₂ := by
  cases l₁; cases l₂; dsimp at hd hc hh; subst hd; subst hc
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hh
  subst hh; rfl

private lemma eqToHom_cancel_of_eq {C : Type*} [Category C] {a b c d : C}
    (h1 : a = b) (h2 : c = d) {u : a ⟶ d} {v : b ⟶ c}
    (h : u = eqToHom h1 ≫ v ≫ eqToHom h2) :
    v = eqToHom h1.symm ≫ u ≫ eqToHom h2.symm := by
  subst h1; subst h2; simpa using h.symm

private lemma hom_assoc_id {C : Type*} [Category C] {a b c d : C}
    (h1 : a = b) (h2 : b = c) (u : c ⟶ d) :
    (eqToHom h1 ≫ eqToHom h2) ≫ u = eqToHom h1 ≫ (eqToHom h2 ≫ u) ≫ eqToHom rfl := by
  subst h1; subst h2; simp

private lemma hom_assoc_cancel {C : Type*} [Category C] {a b c d : C}
    (u : a ⟶ b) (h1 : c = b) (h2 : c = d) :
    u ≫ eqToHom h1.symm = eqToHom rfl ≫ (u ≫ eqToHom h1.symm ≫ eqToHom h2) ≫ eqToHom h2.symm := by
  subst h1; subst h2; simp

private lemma eqToHom_prod3_eq {B : Cat.{0, 0}} {x y : ↑B × Fin 3}
    {b₀ b₁ : ↑B} {i : Fin 3} (hx : x = (b₀, i)) (hy : y = (b₁, i))
    (hb : b₀ = b₁) (hxy : x = y) :
    eqToHom hxy = eqToHom hx ≫ ((eqToHom hb, homOfLE (le_refl i)) : (b₀, i) ⟶ (b₁, i)) ≫
      eqToHom hy.symm := by
  subst hx; subst hy; subst hb
  apply _root_.Prod.ext <;> simp

private lemma morphLift_hom_eq {B A : Cat.{0, 0}} {f : B ⟶ A} {a₀ a₁ : ↑A} {α : a₀ ⟶ a₁}
    {b₀ : Fiber f a₀} {b₁ : Fiber f a₁} {u v : b₀.1 ⟶ b₁.1}
    {hu : f.toFunctor.map u = eqToHom b₀.2 ≫ α ≫ eqToHom b₁.2.symm}
    {hv : f.toFunctor.map v = eqToHom b₀.2 ≫ α ≫ eqToHom b₁.2.symm}
    (h : (⟨b₀, b₁, u, hu⟩ : MorphLift f α) = ⟨b₀, b₁, v, hv⟩) : u = v := by
  cases h; rfl

private lemma eqToHom_triple {C : Type*} [Category C] {a b c d : C}
    (h1 : a = b) (h2 : b = c) (h3 : c = d) :
    eqToHom h1 ≫ eqToHom h2 ≫ eqToHom h3 = eqToHom (h1.trans (h2.trans h3)) := by
  subst h1; subst h2; subst h3; simp

private lemma eqToHom_wrap_right {C : Type*} [Category C] {a b c d e : C}
    (h1 : a = b) (h2 : c = d) (h3 : d = e) (h4 : c = e) (u : b ⟶ c) :
    (eqToHom h1 ≫ u ≫ eqToHom h2) ≫ eqToHom h3 = eqToHom h1 ≫ u ≫ eqToHom h4 := by
  subst h1; subst h2; subst h3; simp

private lemma eqToHom_wrap_left {C : Type*} [Category C] {a b c d e : C}
    (h1 : a = b) (h2 : b = c) (h3 : d = e) (h4 : a = c) (u : c ⟶ d) :
    eqToHom h1 ≫ (eqToHom h2 ≫ u ≫ eqToHom h3) = eqToHom h4 ≫ u ≫ eqToHom h3 := by
  subst h1; subst h2; subst h3; simp

private lemma map_eq_of_proj {B A : Cat.{0, 0}} (f : B ⟶ A)
    {x₀ x₁ y₀ y₁ : ↑B} (hx0 : x₀ = y₀) (hx1 : x₁ = y₁)
    {u : x₀ ⟶ x₁} {v : y₀ ⟶ y₁} (huv : u = eqToHom hx0 ≫ v ≫ eqToHom hx1.symm)
    (h : f.toFunctor.obj x₀ = f.toFunctor.obj x₁)
    (hu : f.toFunctor.map u = eqToHom h) :
    f.toFunctor.map v = eqToHom ((congrArg f.toFunctor.obj hx0.symm).trans
      (h.trans (congrArg f.toFunctor.obj hx1))) := by
  subst hx0; subst hx1; subst huv; simpa using hu

/-- Extract the `D.H` morphism from `M₁.app c` into `mkComposite D`. -/
private lemma mcMorph_01_proj {B A : Cat.{0, 0}} {f : B ⟶ A} (D : ProfData B)
    {a₀ a' : ↑A} {α₁ : a₀ ⟶ a'}
    {S₀ : Over.mk (fiberToB3 f a₀ 0) ⟶ mkComposite D}
    {S₁ : Over.mk (fiberToB3 f a' 1) ⟶ mkComposite D}
    (M₁ : MorphSection f (mkComposite D) α₁ (by decide : (0 : Fin 3) ≤ 1) S₀ S₁)
    {b₀ : Fiber f a₀} {b' : Fiber f a'} (c : ArrowCross f α₁ b₀ b')
    {x : D.C0} {y : D.C1}
    (hx : S₀.left.toFunctor.obj (fiberCatObj f a₀ b₀) = MCObj.in0 x)
    (hy : S₁.left.toFunctor.obj (fiberCatObj f a' b') = MCObj.in1 y) :
    ∃ (h : D.H x y) (hpx : D.p0.obj x = b₀.1) (hpy : D.p1.obj y = b'.1),
      D.pH h = eqToHom hpx ≫ c.hom ≫ eqToHom hpy.symm := by
  let h : MCObj.in0 x ⟶ MCObj.in1 y := eqToHom hx.symm ≫ M₁.app c ≫ eqToHom hy
  have hpx : D.p0.obj x = b₀.1 := by
    have := fiberSec_obj S₀ b₀; rw [hx] at this; exact congrArg _root_.Prod.fst this
  have hpy : D.p1.obj y = b'.1 := by
    have := fiberSec_obj S₁ b'; rw [hy] at this; exact congrArg _root_.Prod.fst this
  have hmap : (mkComposite D).hom.toFunctor.map h =
      eqToHom (_root_.Prod.ext hpx rfl : (D.p0.obj x, (0 : Fin 3)) = (b₀.1, 0)) ≫
        ((c.hom, homOfLE (by decide : (0 : Fin 3) ≤ 1)) : (b₀.1, 0) ⟶ (b'.1, 1)) ≫
        eqToHom (_root_.Prod.ext hpy rfl : (D.p1.obj y, (1 : Fin 3)) = (b'.1, 1)).symm := by
    refine (functor_map_eqToHom_conj (mkComposite D).hom.toFunctor hx.symm hy (M₁.app c)).trans ?_
    refine (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) (M₁.map_over c)).trans ?_
    exact eqToHom_double_wrap (C := ↑B × Fin 3) (c := (b₀.1, 0)) (d := (b'.1, 1))
      _ _ _ _ _ _ (c.hom, homOfLE (by decide : (0 : Fin 3) ≤ 1))
  let hx_p : (D.p0.obj x, (0 : Fin 3)) = (b₀.1, 0) := _root_.Prod.ext hpx rfl
  let hy_p : (D.p1.obj y, (1 : Fin 3)) = (b'.1, 1) := _root_.Prod.ext hpy rfl
  have hmap' : ((D.pH h, homOfLE (by decide : (0 : Fin 3) ≤ 1)) :
        (D.p0.obj x, (0 : Fin 3)) ⟶ (D.p1.obj y, 1)) =
      eqToHom hx_p ≫
        ((c.hom, homOfLE (by decide : (0 : Fin 3) ≤ 1)) : (b₀.1, 0) ⟶ (b'.1, 1)) ≫
        eqToHom hy_p.symm := hmap
  have hfst := prod3_hom_conj_fst_eq hx_p hy_p hmap'
  exact ⟨h, hpx, hpy, hfst⟩

/-- Extract the `D.K` morphism from `M₂.app c` into `mkComposite D`. -/
private lemma mcMorph_12_proj {B A : Cat.{0, 0}} {f : B ⟶ A} (D : ProfData B)
    {a' a₁ : ↑A} {α₂ : a' ⟶ a₁}
    {S₁ : Over.mk (fiberToB3 f a' 1) ⟶ mkComposite D}
    {S₂ : Over.mk (fiberToB3 f a₁ 2) ⟶ mkComposite D}
    (M₂ : MorphSection f (mkComposite D) α₂ (by decide : (1 : Fin 3) ≤ 2) S₁ S₂)
    {b' : Fiber f a'} {b₁ : Fiber f a₁} (c : ArrowCross f α₂ b' b₁)
    {y : D.C1} {z : D.C2}
    (hy : S₁.left.toFunctor.obj (fiberCatObj f a' b') = MCObj.in1 y)
    (hz : S₂.left.toFunctor.obj (fiberCatObj f a₁ b₁) = MCObj.in2 z) :
    ∃ (k : D.K y z) (hpy : D.p1.obj y = b'.1) (hpz : D.p2.obj z = b₁.1),
      D.pK k = eqToHom hpy ≫ c.hom ≫ eqToHom hpz.symm := by
  let k : MCObj.in1 y ⟶ MCObj.in2 z := eqToHom hy.symm ≫ M₂.app c ≫ eqToHom hz
  have hpy : D.p1.obj y = b'.1 := by
    have := fiberSec_obj S₁ b'; rw [hy] at this; exact congrArg _root_.Prod.fst this
  have hpz : D.p2.obj z = b₁.1 := by
    have := fiberSec_obj S₂ b₁; rw [hz] at this; exact congrArg _root_.Prod.fst this
  have hmap : (mkComposite D).hom.toFunctor.map k =
      eqToHom (_root_.Prod.ext hpy rfl : (D.p1.obj y, (1 : Fin 3)) = (b'.1, 1)) ≫
        ((c.hom, homOfLE (by decide : (1 : Fin 3) ≤ 2)) : (b'.1, 1) ⟶ (b₁.1, 2)) ≫
        eqToHom (_root_.Prod.ext hpz rfl : (D.p2.obj z, (2 : Fin 3)) = (b₁.1, 2)).symm := by
    refine (functor_map_eqToHom_conj (mkComposite D).hom.toFunctor hy.symm hz (M₂.app c)).trans ?_
    refine (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) (M₂.map_over c)).trans ?_
    exact eqToHom_double_wrap (C := ↑B × Fin 3) (c := (b'.1, 1)) (d := (b₁.1, 2))
      _ _ _ _ _ _ (c.hom, homOfLE (by decide : (1 : Fin 3) ≤ 2))
  let hy_p : (D.p1.obj y, (1 : Fin 3)) = (b'.1, 1) := _root_.Prod.ext hpy rfl
  let hz_p : (D.p2.obj z, (2 : Fin 3)) = (b₁.1, 2) := _root_.Prod.ext hpz rfl
  have hmap' : ((D.pK k, homOfLE (by decide : (1 : Fin 3) ≤ 2)) :
        (D.p1.obj y, (1 : Fin 3)) ⟶ (D.p2.obj z, 2)) =
      eqToHom hy_p ≫
        ((c.hom, homOfLE (by decide : (1 : Fin 3) ≤ 2)) : (b'.1, 1) ⟶ (b₁.1, 2)) ≫
        eqToHom hz_p.symm := hmap
  have hfst := prod3_hom_conj_fst_eq hy_p hz_p hmap'
  exact ⟨k, hpy, hpz, hfst⟩

/-- Extract a `D.C1` morphism from a degree-1 `MorphSection` into `mkComposite D`. -/
private lemma mcMorph_11_proj {B A : Cat.{0, 0}} {f : B ⟶ A} (D : ProfData B)
    {a' a'' : ↑A} {γ : a' ⟶ a''}
    {S₁ : Over.mk (fiberToB3 f a' 1) ⟶ mkComposite D}
    {S₁' : Over.mk (fiberToB3 f a'' 1) ⟶ mkComposite D}
    (U : MorphSection f (mkComposite D) γ (le_refl (1 : Fin 3)) S₁ S₁')
    {b' : Fiber f a'} {b'' : Fiber f a''} (c : ArrowCross f γ b' b'')
    {y y' : D.C1}
    (hy : S₁.left.toFunctor.obj (fiberCatObj f a' b') = MCObj.in1 y)
    (hy' : S₁'.left.toFunctor.obj (fiberCatObj f a'' b'') = MCObj.in1 y') :
    ∃ (v : y ⟶ y') (hpy : D.p1.obj y = b'.1) (hpy' : D.p1.obj y' = b''.1),
      D.p1.map v = eqToHom hpy ≫ c.hom ≫ eqToHom hpy'.symm := by
  let v : MCObj.in1 y ⟶ MCObj.in1 y' := eqToHom hy.symm ≫ U.app c ≫ eqToHom hy'
  have hpy : D.p1.obj y = b'.1 := by
    have := fiberSec_obj S₁ b'; rw [hy] at this; exact congrArg _root_.Prod.fst this
  have hpy' : D.p1.obj y' = b''.1 := by
    have := fiberSec_obj S₁' b''; rw [hy'] at this; exact congrArg _root_.Prod.fst this
  have hmap : (mkComposite D).hom.toFunctor.map v =
      eqToHom (_root_.Prod.ext hpy rfl : (D.p1.obj y, (1 : Fin 3)) = (b'.1, 1)) ≫
        ((c.hom, homOfLE (le_refl (1 : Fin 3))) : (b'.1, 1) ⟶ (b''.1, 1)) ≫
        eqToHom (_root_.Prod.ext hpy' rfl : (D.p1.obj y', (1 : Fin 3)) = (b''.1, 1)).symm := by
    refine (functor_map_eqToHom_conj (mkComposite D).hom.toFunctor hy.symm hy' (U.app c)).trans ?_
    refine (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) (U.map_over c)).trans ?_
    exact eqToHom_double_wrap (C := ↑B × Fin 3) (c := (b'.1, 1)) (d := (b''.1, 1))
      _ _ _ _ _ _ (c.hom, homOfLE (le_refl (1 : Fin 3)))
  let hy_p : (D.p1.obj y, (1 : Fin 3)) = (b'.1, 1) := _root_.Prod.ext hpy rfl
  let hy'_p : (D.p1.obj y', (1 : Fin 3)) = (b''.1, 1) := _root_.Prod.ext hpy' rfl
  have hmap' : ((D.p1.map v, homOfLE (le_refl (1 : Fin 3))) :
        (D.p1.obj y, (1 : Fin 3)) ⟶ (D.p1.obj y', 1)) =
      eqToHom hy_p ≫
        ((c.hom, homOfLE (le_refl (1 : Fin 3))) : (b'.1, 1) ⟶ (b''.1, 1)) ≫
        eqToHom hy'_p.symm := hmap
  have hfst := prod3_hom_conj_fst_eq hy_p hy'_p hmap'
  exact ⟨v, hpy, hpy', hfst⟩

private def arrowCrossToFiberHom {B A : Cat.{0, 0}} {f : B ⟶ A} {a : ↑A} {b₀ b₁ : Fiber f a}
    (c : ArrowCross f (𝟙 a) b₀ b₁) : FiberHom f a b₀ b₁ :=
  ⟨c.hom, by rw [c.map_eq, Category.id_comp, eqToHom_trans]⟩

private lemma mc_nat_left_discrete {B A : Cat.{0, 0}} {f : B ⟶ A} {a₀ a₁ : ↑A} {α : a₀ ⟶ a₁}
    {D : ProfData B}
    (hDisc : ∀ (a : ↑A) (b₀ b₁ : Fiber f a) (β : b₀.1 ⟶ b₁.1),
      f.toFunctor.map β = eqToHom (b₀.2.trans b₁.2.symm) → ∃ h : b₀.1 = b₁.1, β = eqToHom h)
    {S₀ : Over.mk (fiberToB3 f a₀ 0) ⟶ mkComposite D}
    {S₂ : Over.mk (fiberToB3 f a₁ 2) ⟶ mkComposite D}
    (app : ∀ {b₀ : Fiber f a₀} {b₁ : Fiber f a₁}, ArrowCross f α b₀ b₁ →
      (S₀.left.toFunctor.obj (fiberCatObj f a₀ b₀) ⟶
        S₂.left.toFunctor.obj (fiberCatObj f a₁ b₁)))
    {b₀ b₀' : Fiber f a₀} {b₁ : Fiber f a₁}
    (u : FiberHom f a₀ b₀ b₀') (c : ArrowCross f α b₀' b₁) :
    S₀.left.toFunctor.map (fiberCatHom f a₀ u) ≫ app c = app (fiberCompCross u c) := by
  obtain ⟨hb, hh⟩ := hDisc a₀ b₀ b₀' u.hom u.map_eq
  have hfeq : b₀ = b₀' := Subtype.ext hb
  subst hfeq
  have hu : u = ⟨𝟙 b₀.1, by simp⟩ := fiberHom_ext (hh.trans (eqToHom_refl _ _))
  subst hu
  have hc : fiberCompCross (⟨𝟙 b₀.1, by simp⟩ : FiberHom f a₀ b₀ b₀) c = c :=
    arrowCross_ext (Category.id_comp _)
  rw [hc]
  have hid : S₀.left.toFunctor.map (fiberCatHom f a₀ ⟨𝟙 b₀.1, by simp⟩) =
      𝟙 (S₀.left.toFunctor.obj (fiberCatObj f a₀ b₀)) := S₀.left.toFunctor.map_id _
  rw [hid, Category.id_comp]

private lemma mc_nat_right_discrete {B A : Cat.{0, 0}} {f : B ⟶ A} {a₀ a₁ : ↑A} {α : a₀ ⟶ a₁}
    {D : ProfData B}
    (hDisc : ∀ (a : ↑A) (b₀ b₁ : Fiber f a) (β : b₀.1 ⟶ b₁.1),
      f.toFunctor.map β = eqToHom (b₀.2.trans b₁.2.symm) → ∃ h : b₀.1 = b₁.1, β = eqToHom h)
    {S₀ : Over.mk (fiberToB3 f a₀ 0) ⟶ mkComposite D}
    {S₂ : Over.mk (fiberToB3 f a₁ 2) ⟶ mkComposite D}
    (app : ∀ {b₀ : Fiber f a₀} {b₁ : Fiber f a₁}, ArrowCross f α b₀ b₁ →
      (S₀.left.toFunctor.obj (fiberCatObj f a₀ b₀) ⟶
        S₂.left.toFunctor.obj (fiberCatObj f a₁ b₁)))
    {b₀ : Fiber f a₀} {b₁ b₁' : Fiber f a₁}
    (c : ArrowCross f α b₀ b₁) (v : FiberHom f a₁ b₁ b₁') :
    app c ≫ S₂.left.toFunctor.map (fiberCatHom f a₁ v) = app (crossCompFiber c v) := by
  obtain ⟨hb, hh⟩ := hDisc a₁ b₁ b₁' v.hom v.map_eq
  have hfeq : b₁ = b₁' := Subtype.ext hb
  subst hfeq
  have hv : v = ⟨𝟙 b₁.1, by simp⟩ := fiberHom_ext (hh.trans (eqToHom_refl _ _))
  subst hv
  have hc : crossCompFiber c (⟨𝟙 b₁.1, by simp⟩ : FiberHom f a₁ b₁ b₁) = c :=
    arrowCross_ext (Category.comp_id _)
  rw [hc]
  have hid : S₂.left.toFunctor.map (fiberCatHom f a₁ ⟨𝟙 b₁.1, by simp⟩) =
      𝟙 (S₂.left.toFunctor.obj (fiberCatObj f a₁ b₁)) := S₂.left.toFunctor.map_id _
  rw [hid, Category.comp_id]

/-! #### Necessity Test 1: Condition (3) (`EmptyFact` nonempty and connected) -/

private def emptyProfData (B : Cat.{0, 0}) : ProfData B where
  C0 := ↑B
  C1 := PEmpty
  C2 := ↑B
  cat0 := B.str
  cat1 := inferInstance
  cat2 := B.str
  p0 := 𝟭 ↑B
  p1 := { obj := PEmpty.elim, map := fun {x} => PEmpty.elim x }
  p2 := 𝟭 ↑B
  H _ y := PEmpty.elim y
  K y _ := PEmpty.elim y
  pH {x y} := PEmpty.elim y
  pK {y z} := PEmpty.elim y
  hL {x' x y} := PEmpty.elim y
  hR {x y y'} := PEmpty.elim y
  kL {y' y z} := PEmpty.elim y
  kR {y z z'} := PEmpty.elim y
  pH_hL {x' x y} := PEmpty.elim y
  pH_hR {x y y'} := PEmpty.elim y
  pK_kL {y' y z} := PEmpty.elim y
  pK_kR {y z z'} := PEmpty.elim y
  hL_id {x y} := PEmpty.elim y
  hL_comp {x'' x' x y} := PEmpty.elim y
  hR_id {x y} := PEmpty.elim y
  hR_comp {x y y' y''} := PEmpty.elim y
  hLR {x' x y y'} := PEmpty.elim y
  kL_id {y z} := PEmpty.elim y
  kL_comp {y'' y' y z} := PEmpty.elim y
  kR_id {y z} := PEmpty.elim y
  kR_comp {y z z' z''} := PEmpty.elim y
  kLR {y' y z z'} := PEmpty.elim y

private def fiberForget {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) : FiberCat f a ⥤ ↑B where
  obj b := b.1
  map u := u.hom

private lemma cond3_of_strong {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3)
    (hPres : ∀ E : Over (Cat.of (↑B × Fin 3)), IsComposite E → IsComposite (Pi3.obj E))
    {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁) (hEmpty : IsEmpty (MorphLift f α)) :
    Nonempty (EmptyFact f α) ∧
      ∀ x y : EmptyFact f α, Relation.EqvGen (EmptyFactRel f α) x y := by
  let D := emptyProfData B
  let E := mkComposite D
  have hComp : IsComposite (Pi3.obj E) := hPres E (isComposite_mkComposite D)
  have hBij := (isComposite_iff_bijective (Pi3.obj E)).mp hComp
  let S₀ : Over.mk (fiberToB3 f a₀ 0) ⟶ E :=
    mkCompSec0 D a₀ (fiberForget f a₀) (fun _ => rfl) (fun u => eqToHom_rfl_wrap u.hom)
  let S₂ : Over.mk (fiberToB3 f a₁ 2) ⟶ E :=
    mkCompSec2 D a₁ (fiberForget f a₁) (fun _ => rfl) (fun u => eqToHom_rfl_wrap u.hom)
  let s₀ := (pi3ObjEquiv adj3 E a₀ 0).symm S₀
  let s₂ := (pi3ObjEquiv adj3 E a₁ 2).symm S₂
  have hMvac : ∀ {b₀ : Fiber f a₀} {b₁ : Fiber f a₁}, ArrowCross f α b₀ b₁ → False :=
    fun c => hEmpty.false ⟨_, _, c.hom, c.map_eq⟩
  let M : MorphSection f E α (by decide : (0 : Fin 3) ≤ 2)
      (pi3ObjEquiv adj3 E a₀ 0 s₀) (pi3ObjEquiv adj3 E a₁ 2 s₂) :=
    { app := fun c => False.elim (hMvac c)
      map_over := fun c => False.elim (hMvac c)
      nat_left := fun _ c => False.elim (hMvac c)
      nat_right := fun c _ => False.elim (hMvac c) }
  let m := (pi3HomEquiv adj3 E α (by decide : (0 : Fin 3) ≤ 2) s₀ s₂).symm M
  have hdeg0 : deg (Pi3.obj E) s₀.1 = 0 := congrArg _root_.Prod.snd s₀.2
  have hdeg2 : deg (Pi3.obj E) s₂.1 = 2 := congrArg _root_.Prod.snd s₂.2
  have hmidEmpty : ∀ (g : CoendGen (Pi3.obj E) s₀.1 s₂.1),
      IsEmpty (Fiber f ((Pi3.obj E).hom.toFunctor.obj g.mid).1) := by
    intro g
    refine ⟨fun b' => ?_⟩
    let a' := ((Pi3.obj E).hom.toFunctor.obj g.mid).1
    let s₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a', 1) } :=
      ⟨g.mid, _root_.Prod.ext rfl g.mid_deg⟩
    obtain ⟨y, _, _⟩ := mcSec1_in1 D (pi3ObjEquiv adj3 E a' 1 s₁) b'
    exact PEmpty.elim y
  constructor
  · obtain ⟨c, hc⟩ := (hBij s₀.1 s₂.1 hdeg0 hdeg2).2 m.1
    induction c using Quot.ind with
    | _ g =>
      have hg : g.fst ≫ g.snd = m.1 := hc
      obtain ⟨_, _, hα⟩ := coendGen_unpack g (by rw [hg]; exact m.2)
      exact ⟨⟨_, hmidEmpty g, _, _, hα⟩⟩
  · intro x y
    let mkS1 : ∀ z : EmptyFact f α, Over.mk (fiberToB3 f z.mid 1) ⟶ E := fun z =>
      mkCompSec1 D z.mid
        { obj := fun b => False.elim (z.empty.false b)
          map := fun {b} => False.elim (z.empty.false b) }
        (fun b => False.elim (z.empty.false b))
        (fun {b} => False.elim (z.empty.false b))
    let mkM1 : ∀ z : EmptyFact f α, MorphSection f E z.fst (by decide : (0 : Fin 3) ≤ 1)
        (pi3ObjEquiv adj3 E a₀ 0 s₀)
        (pi3ObjEquiv adj3 E z.mid 1 ((pi3ObjEquiv adj3 E z.mid 1).symm (mkS1 z))) := fun z =>
      { app := fun {b₀ b'} _ => False.elim (z.empty.false b')
        map_over := fun {b₀ b'} _ => False.elim (z.empty.false b')
        nat_left := fun {b₀ b₀' b'} _ _ => False.elim (z.empty.false b')
        nat_right := fun {b₀ b' b''} _ _ => False.elim (z.empty.false b') }
    let mkM2 : ∀ z : EmptyFact f α, MorphSection f E z.snd (by decide : (1 : Fin 3) ≤ 2)
        (pi3ObjEquiv adj3 E z.mid 1 ((pi3ObjEquiv adj3 E z.mid 1).symm (mkS1 z)))
        (pi3ObjEquiv adj3 E a₁ 2 s₂) := fun z =>
      { app := fun {b' b₁} _ => False.elim (z.empty.false b')
        map_over := fun {b' b₁} _ => False.elim (z.empty.false b')
        nat_left := fun {b' b'' b₁} _ _ => False.elim (z.empty.false b')
        nat_right := fun {b' b₁ b₁'} _ _ => False.elim (z.empty.false b') }
    let mkGen : EmptyFact f α → CoendGen (Pi3.obj E) s₀.1 s₂.1 := fun z =>
      let s₁ := (pi3ObjEquiv adj3 E z.mid 1).symm (mkS1 z)
      let m₁ := (pi3HomEquiv adj3 E z.fst (by decide : (0 : Fin 3) ≤ 1) s₀ s₁).symm (mkM1 z)
      let m₂ := (pi3HomEquiv adj3 E z.snd (by decide : (1 : Fin 3) ≤ 2) s₁ s₂).symm (mkM2 z)
      ⟨s₁.1, congrArg _root_.Prod.snd s₁.2, m₁.1, m₂.1⟩
    have hmkGen_comp : ∀ z : EmptyFact f α, (mkGen z).fst ≫ (mkGen z).snd = m.1 := by
      intro z
      have hsub : Subsingleton (MorphSection f E α (by decide : (0 : Fin 3) ≤ 2)
          (pi3ObjEquiv adj3 E a₀ 0 s₀) (pi3ObjEquiv adj3 E a₁ 2 s₂)) :=
        ⟨fun a b => morphSection_ext (fun c => False.elim (hMvac c))⟩
      let s₁ := (pi3ObjEquiv adj3 E z.mid 1).symm (mkS1 z)
      let m₁ := (pi3HomEquiv adj3 E z.fst (by decide : (0 : Fin 3) ≤ 1) s₀ s₁).symm (mkM1 z)
      let m₂ := (pi3HomEquiv adj3 E z.snd (by decide : (1 : Fin 3) ≤ 2) s₁ s₂).symm (mkM2 z)
      have hmap : (Pi3.obj E).hom.toFunctor.map ((mkGen z).fst ≫ (mkGen z).snd) =
          eqToHom s₀.2 ≫ (α, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm := by
        have h1 := map_comp_prod_over (Pi3.obj E).hom s₀.2 s₁.2 s₂.2 m₁.2 m₂.2
        rw [z.comp_eq] at h1
        exact h1
      have heq := (pi3HomEquiv adj3 E α (by decide : (0 : Fin 3) ≤ 2) s₀ s₂).injective
        (@Subsingleton.elim _ hsub
          (pi3HomEquiv adj3 E α (by decide : (0 : Fin 3) ≤ 2) s₀ s₂ ⟨_, hmap⟩)
          (pi3HomEquiv adj3 E α (by decide : (0 : Fin 3) ≤ 2) s₀ s₂ m))
      exact congrArg Subtype.val heq
    have hq : Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1) (mkGen x) =
        Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1) (mkGen y) :=
      (hBij s₀.1 s₂.1 hdeg0 hdeg2).1 (by
        change (mkGen x).fst ≫ (mkGen x).snd = (mkGen y).fst ≫ (mkGen y).snd
        rw [hmkGen_comp x, hmkGen_comp y])
    have heqv : Relation.EqvGen (CoendRel (Pi3.obj E) s₀.1 s₂.1) (mkGen x) (mkGen y) :=
      Quot.eq.mp hq
    let toEF : ∀ (g : CoendGen (Pi3.obj E) s₀.1 s₂.1), g.fst ≫ g.snd = m.1 → EmptyFact f α :=
      fun g hg =>
        ⟨((Pi3.obj E).hom.toFunctor.obj g.mid).1, hmidEmpty g,
          eqToHom (congrArg _root_.Prod.fst s₀.2).symm ≫ ((Pi3.obj E).hom.toFunctor.map g.fst).1,
          ((Pi3.obj E).hom.toFunctor.map g.snd).1 ≫ eqToHom (congrArg _root_.Prod.fst s₂.2),
          (coendGen_unpack g (by rw [hg]; exact m.2)).2.2⟩
    have hstep : ∀ {g g' : CoendGen (Pi3.obj E) s₀.1 s₂.1},
        Relation.EqvGen (CoendRel (Pi3.obj E) s₀.1 s₂.1) g g' →
        ∀ (hg : g.fst ≫ g.snd = m.1) (hg' : g'.fst ≫ g'.snd = m.1),
          Relation.EqvGen (EmptyFactRel f α) (toEF g hg) (toEF g' hg') := by
      intro g g' hr
      induction hr with
      | rel g g' hrel =>
        intro hg hg'
        obtain ⟨u, h1, h2⟩ := hrel
        obtain ⟨_, hfst, hsnd⟩ := coendRel_unpack u h1 h2
        exact Relation.EqvGen.rel _ _ ⟨((Pi3.obj E).hom.toFunctor.map u).1, hfst, hsnd⟩
      | refl g =>
        intro hg hg'
        exact Relation.EqvGen.refl _
      | symm g g' _ ih =>
        intro hg hg'
        exact Relation.EqvGen.symm _ _ (ih hg' hg)
      | trans g g' g'' hr1 _ ih1 ih2 =>
        intro hg hg''
        have hcomp_eq : g.fst ≫ g.snd = g'.fst ≫ g'.snd := by
          have : compMap (Pi3.obj E) s₀.1 s₂.1 (Quot.mk _ g) =
              compMap (Pi3.obj E) s₀.1 s₂.1 (Quot.mk _ g') :=
            congrArg (compMap (Pi3.obj E) s₀.1 s₂.1) (Quot.eq.mpr hr1)
          exact this
        have hg' : g'.fst ≫ g'.snd = m.1 := hcomp_eq.symm.trans hg
        exact Relation.EqvGen.trans _ _ _ (ih1 hg hg') (ih2 hg' hg'')
    have htoEF_mk : ∀ (z : EmptyFact f α) (hz : (mkGen z).fst ≫ (mkGen z).snd = m.1),
        Relation.EqvGen (EmptyFactRel f α) z (toEF (mkGen z) hz) := by
      intro z hz
      let s₁ := (pi3ObjEquiv adj3 E z.mid 1).symm (mkS1 z)
      have hmid_eq : ((Pi3.obj E).hom.toFunctor.obj (mkGen z).mid).1 = z.mid :=
        congrArg _root_.Prod.fst s₁.2
      have hfst_m : (Pi3.obj E).hom.toFunctor.map (mkGen z).fst =
          eqToHom s₀.2 ≫ (z.fst, homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫ eqToHom s₁.2.symm :=
        ((pi3HomEquiv adj3 E z.fst (by decide : (0 : Fin 3) ≤ 1) s₀ s₁).symm (mkM1 z)).2
      have hsnd_m : (Pi3.obj E).hom.toFunctor.map (mkGen z).snd =
          eqToHom s₁.2 ≫ (z.snd, homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm :=
        ((pi3HomEquiv adj3 E z.snd (by decide : (1 : Fin 3) ≤ 2) s₁ s₂).symm (mkM2 z)).2
      have hf1 := prod3_hom_conj_fst_eq s₀.2 s₁.2 hfst_m
      have hs1 := prod3_hom_conj_fst_eq s₁.2 s₂.2 hsnd_m
      refine Relation.EqvGen.rel _ _ ⟨eqToHom hmid_eq.symm, ?_, ?_⟩
      · dsimp [toEF]; rw [hf1]; simp
      · dsimp [toEF]; rw [hs1]; simp [Category.assoc]
    exact Relation.EqvGen.trans _ _ _ (htoEF_mk x (hmkGen_comp x))
      (Relation.EqvGen.trans _ _ _ (hstep heqv (hmkGen_comp x) (hmkGen_comp y))
        (Relation.EqvGen.symm _ _ (htoEF_mk y (hmkGen_comp y))))

/-! #### Necessity Test 2: Condition (1a-i) (no non-id fiber morphism with return morphism) -/

private inductive SubObj {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) : Type
  | vtx (b : Fiber f a)
  | edge (b₁ b₂ : Fiber f a) (β : FiberHom f a b₁ b₂)

private def subFiber {B A : Cat.{0, 0}} {f : B ⟶ A} {a : ↑A} : SubObj f a → Fiber f a
  | .vtx b => b
  | .edge _ b₂ _ => b₂

private def fiberHomComp {B A : Cat.{0, 0}} {f : B ⟶ A} {a : ↑A} {b₀ b₁ b₂ : Fiber f a}
    (u : FiberHom f a b₀ b₁) (v : FiberHom f a b₁ b₂) : FiberHom f a b₀ b₂ :=
  ⟨u.hom ≫ v.hom, by simp [u.map_eq, v.map_eq]⟩

private def fiberHomId {B A : Cat.{0, 0}} {f : B ⟶ A} {a : ↑A} (b : Fiber f a) :
    FiberHom f a b b :=
  ⟨𝟙 b.1, by simp⟩

private def SubHom {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) : SubObj f a → SubObj f a → Type
  | .vtx b, .vtx b' => PLift (b = b')
  | .edge b₁ b₂ β, .edge b₁' b₂' β' =>
      PLift (@Sigma.mk (Fiber f a × Fiber f a) (fun p => FiberHom f a p.1 p.2) (b₁, b₂) β =
        @Sigma.mk (Fiber f a × Fiber f a) (fun p => FiberHom f a p.1 p.2) (b₁', b₂') β')
  | .vtx b, .edge b₁ b₂ _ => PLift (b = b₁) ⊕ PLift (b = b₂)
  | .edge _ _ _, .vtx _ => PEmpty

private instance subCat {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) : Category (SubObj f a) where
  Hom := SubHom f a
  id x := match x with
    | .vtx _ => ⟨rfl⟩
    | .edge _ _ _ => ⟨rfl⟩
  comp {x y z} u v := match x, y, z, u, v with
    | .vtx _, .vtx _, .vtx _, ⟨h1⟩, ⟨h2⟩ => ⟨h1.trans h2⟩
    | .edge _ _ _, .edge _ _ _, .edge _ _ _, ⟨h1⟩, ⟨h2⟩ => ⟨h1.trans h2⟩
    | .vtx _, .vtx _, .edge _ _ _, ⟨h1⟩, Sum.inl ⟨h2⟩ => Sum.inl ⟨h1.trans h2⟩
    | .vtx _, .vtx _, .edge _ _ _, ⟨h1⟩, Sum.inr ⟨h2⟩ => Sum.inr ⟨h1.trans h2⟩
    | .vtx _, .edge _ _ _, .edge _ _ _, Sum.inl ⟨h1⟩, ⟨h2⟩ =>
        Sum.inl ⟨h1.trans (congrArg (fun p => p.1.1) h2)⟩
    | .vtx _, .edge _ _ _, .edge _ _ _, Sum.inr ⟨h1⟩, ⟨h2⟩ =>
        Sum.inr ⟨h1.trans (congrArg (fun p => p.1.2) h2)⟩
    | .edge _ _ _, .vtx _, _, u, _ => PEmpty.elim u
    | _, .edge _ _ _, .vtx _, _, v => PEmpty.elim v
  id_comp {x y} u := by
    match x, y, u with
    | .vtx _, .vtx _, ⟨h⟩ => cases h; rfl
    | .edge _ _ _, .edge _ _ _, ⟨h⟩ => cases h; rfl
    | .vtx _, .edge _ _ _, Sum.inl ⟨h⟩ => cases h; rfl
    | .vtx _, .edge _ _ _, Sum.inr ⟨h⟩ => cases h; rfl
    | .edge _ _ _, .vtx _, u => exact PEmpty.elim u
  comp_id {x y} u := by
    match x, y, u with
    | .vtx _, .vtx _, ⟨h⟩ => cases h; rfl
    | .edge _ _ _, .edge _ _ _, ⟨h⟩ => cases h; rfl
    | .vtx _, .edge _ _ _, Sum.inl ⟨h⟩ => cases h; rfl
    | .vtx _, .edge _ _ _, Sum.inr ⟨h⟩ => cases h; rfl
    | .edge _ _ _, .vtx _, u => exact PEmpty.elim u
  assoc {x y z w} u v t := by
    match x, y, z, w, u, v, t with
    | .vtx _, .vtx _, .vtx _, .vtx _, ⟨h1⟩, ⟨h2⟩, ⟨h3⟩ => cases h1; cases h2; cases h3; rfl
    | .edge _ _ _, .edge _ _ _, .edge _ _ _, .edge _ _ _, ⟨h1⟩, ⟨h2⟩, ⟨h3⟩ =>
        cases h1; cases h2; cases h3; rfl
    | .vtx _, .vtx _, .vtx _, .edge _ _ _, ⟨h1⟩, ⟨h2⟩, Sum.inl ⟨h3⟩ =>
        cases h1; cases h2; cases h3; rfl
    | .vtx _, .vtx _, .vtx _, .edge _ _ _, ⟨h1⟩, ⟨h2⟩, Sum.inr ⟨h3⟩ =>
        cases h1; cases h2; cases h3; rfl
    | .vtx _, .vtx _, .edge _ _ _, .edge _ _ _, ⟨h1⟩, Sum.inl ⟨h2⟩, ⟨h3⟩ =>
        cases h1; cases h2; cases h3; rfl
    | .vtx _, .vtx _, .edge _ _ _, .edge _ _ _, ⟨h1⟩, Sum.inr ⟨h2⟩, ⟨h3⟩ =>
        cases h1; cases h2; cases h3; rfl
    | .vtx _, .edge _ _ _, .edge _ _ _, .edge _ _ _, Sum.inl ⟨h1⟩, ⟨h2⟩, ⟨h3⟩ =>
        cases h1; cases h2; cases h3; rfl
    | .vtx _, .edge _ _ _, .edge _ _ _, .edge _ _ _, Sum.inr ⟨h1⟩, ⟨h2⟩, ⟨h3⟩ =>
        cases h1; cases h2; cases h3; rfl
    | .edge _ _ _, .vtx _, _, _, u, _, _ => exact PEmpty.elim u
    | _, .edge _ _ _, .vtx _, _, _, v, _ => exact PEmpty.elim v
    | _, _, .edge _ _ _, .vtx _, _, _, t => exact PEmpty.elim t

private def subToFiber {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) :
    SubObj f a ⥤ FiberCat f a where
  obj := subFiber
  map {x y} u := match x, y, u with
    | .vtx _, .vtx _, ⟨h⟩ =>
        ⟨eqToHom (congrArg Subtype.val h), functor_map_eqToHom f.toFunctor _⟩
    | .edge _ _ _, .edge _ _ _, ⟨h⟩ =>
        ⟨eqToHom (congrArg (fun p => p.1.2.1) h), functor_map_eqToHom f.toFunctor _⟩
    | .vtx _, .edge _ _ β, Sum.inl ⟨h⟩ =>
        ⟨eqToHom (congrArg Subtype.val h) ≫ β.hom, by
          cases h; exact (congrArg f.toFunctor.map (Category.id_comp β.hom)).trans β.map_eq⟩
    | .vtx _, .edge _ _ _, Sum.inr ⟨h⟩ =>
        ⟨eqToHom (congrArg Subtype.val h), functor_map_eqToHom f.toFunctor _⟩
    | .edge _ _ _, .vtx _, u => PEmpty.elim u
  map_id x := by cases x <;> exact fiberHom_ext rfl
  map_comp {x y z} u v := by
    match x, y, z, u, v with
    | .vtx _, .vtx _, .vtx _, ⟨h1⟩, ⟨h2⟩ =>
        cases h1; cases h2; exact fiberHom_ext (Category.id_comp _).symm
    | .edge _ _ _, .edge _ _ _, .edge _ _ _, ⟨h1⟩, ⟨h2⟩ =>
        cases h1; cases h2; exact fiberHom_ext (Category.id_comp _).symm
    | .vtx _, .vtx _, .edge _ _ _, ⟨h1⟩, Sum.inl ⟨h2⟩ =>
        cases h1; cases h2; exact fiberHom_ext (by
          change 𝟙 _ ≫ _ = 𝟙 _ ≫ (𝟙 _ ≫ _); rw [Category.id_comp])
    | .vtx _, .vtx _, .edge _ _ _, ⟨h1⟩, Sum.inr ⟨h2⟩ =>
        cases h1; cases h2; exact fiberHom_ext (Category.id_comp _).symm
    | .vtx _, .edge _ _ _, .edge _ _ _, Sum.inl ⟨h1⟩, ⟨h2⟩ =>
        cases h1; cases h2; exact fiberHom_ext (Category.comp_id _).symm
    | .vtx _, .edge _ _ _, .edge _ _ _, Sum.inr ⟨h1⟩, ⟨h2⟩ =>
        cases h1; cases h2; exact fiberHom_ext (Category.id_comp _).symm
    | .edge _ _ _, .vtx _, _, u, _ => exact PEmpty.elim u
    | _, .edge _ _ _, .vtx _, _, v => exact PEmpty.elim v

private def subProfData {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) : ProfData B where
  C0 := FiberCat f a
  C1 := SubObj f a
  C2 := FiberCat f a
  cat0 := fiberCatInst f a
  cat1 := subCat f a
  cat2 := fiberCatInst f a
  p0 := fiberForget f a
  p1 := subToFiber f a ⋙ fiberForget f a
  p2 := fiberForget f a
  H b y := FiberHom f a b (subFiber y)
  K y b := FiberHom f a (subFiber y) b
  pH h := h.hom
  pK k := k.hom
  hL u h := fiberHomComp u h
  hR h v := fiberHomComp h ((subToFiber f a).map v)
  kL v k := fiberHomComp ((subToFiber f a).map v) k
  kR k w := fiberHomComp k w
  pH_hL _ _ := rfl
  pH_hR _ _ := rfl
  pK_kL _ _ := rfl
  pK_kR _ _ := rfl
  hL_id _ := fiberHom_ext (Category.id_comp _)
  hL_comp _ _ _ := fiberHom_ext (Category.assoc _ _ _)
  hR_id {_ y} _ := by
    have hm : (subToFiber f a).map (𝟙 y) = fiberHomId (subFiber y) := (subToFiber f a).map_id y
    exact fiberHom_ext (by dsimp [fiberHomComp]; rw [hm]; exact Category.comp_id _)
  hR_comp _ u v := by
    have hm : (subToFiber f a).map (u ≫ v) =
        fiberHomComp ((subToFiber f a).map u) ((subToFiber f a).map v) :=
      (subToFiber f a).map_comp u v
    exact fiberHom_ext (by dsimp [fiberHomComp]; rw [hm]; exact (Category.assoc _ _ _).symm)
  hLR _ _ _ := fiberHom_ext (Category.assoc _ _ _)
  kL_id {y _} _ := by
    have hm : (subToFiber f a).map (𝟙 y) = fiberHomId (subFiber y) := (subToFiber f a).map_id y
    exact fiberHom_ext (by dsimp [fiberHomComp]; rw [hm]; exact Category.id_comp _)
  kL_comp u v _ := by
    have hm : (subToFiber f a).map (u ≫ v) =
        fiberHomComp ((subToFiber f a).map u) ((subToFiber f a).map v) :=
      (subToFiber f a).map_comp u v
    exact fiberHom_ext (by dsimp [fiberHomComp]; rw [hm]; exact Category.assoc _ _ _)
  kR_id _ := fiberHom_ext (Category.comp_id _)
  kR_comp _ _ _ := fiberHom_ext (Category.assoc _ _ _).symm
  kLR _ _ _ := fiberHom_ext (Category.assoc _ _ _)

private lemma no_return_nonid_fiber {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3)
    (hPres : ∀ E : Over (Cat.of (↑B × Fin 3)), IsComposite E → IsComposite (Pi3.obj E))
    (a : ↑A) {b₀ b₁ : Fiber f a} (w : FiberHom f a b₀ b₁) (w' : FiberHom f a b₁ b₀) :
    ∃ h : b₀.1 = b₁.1, w.hom = eqToHom h := by
  by_contra hNotId
  let D := subProfData f a
  let E := mkComposite D
  have hBij := (isComposite_iff_bijective (Pi3.obj E)).mp (hPres E (isComposite_mkComposite D))
  let S₀ : Over.mk (fiberToB3 f a 0) ⟶ E :=
    mkCompSec0 D a (𝟭 (FiberCat f a)) (fun _ => rfl) (fun u => eqToHom_rfl_wrap u.hom)
  let S₂ : Over.mk (fiberToB3 f a 2) ⟶ E :=
    mkCompSec2 D a (𝟭 (FiberCat f a)) (fun _ => rfl) (fun u => eqToHom_rfl_wrap u.hom)
  let s₀ := (pi3ObjEquiv adj3 E a 0).symm S₀
  let s₂ := (pi3ObjEquiv adj3 E a 2).symm S₂
  have hS0 : pi3ObjEquiv adj3 E a 0 s₀ = S₀ := Equiv.apply_symm_apply _ _
  have hS2 : pi3ObjEquiv adj3 E a 2 s₂ = S₂ := Equiv.apply_symm_apply _ _
  let M : MorphSection f E (𝟙 a) (by decide : (0 : Fin 3) ≤ 2) S₀ S₂ :=
    { app := fun {x₀ x₁} c =>
        Quot.mk (HKRel D x₀ x₁) ⟨SubObj.vtx x₀, fiberHomId x₀, arrowCrossToFiberHom c⟩
      map_over := fun {x₀ x₁} c => by
        change (𝟙 x₀.1 ≫ c.hom, homOfLE _) = _
        rw [Category.id_comp]
        exact eqToHom_rfl_wrap (C := ↑B × Fin 3) (x := (x₀.1, 0)) (y := (x₁.1, 2))
          (c.hom, homOfLE (by decide : (0 : Fin 3) ≤ 2))
      nat_left := fun {x₀ x₀' x₁} u c => by
        let cFib : FiberHom f a x₀' x₁ := arrowCrossToFiberHom c
        have h1 : Quot.mk (HKRel D x₀ x₁)
              ⟨SubObj.vtx x₀, fiberHomId x₀, fiberHomComp u cFib⟩ =
            Quot.mk (HKRel D x₀ x₁) ⟨SubObj.edge x₀ x₀' u, u, cFib⟩ :=
          Quot.sound ⟨(Sum.inl ⟨rfl⟩ : SubObj.vtx x₀ ⟶ SubObj.edge x₀ x₀' u),
            fiberHom_ext ((Category.id_comp _).trans (Category.id_comp _)),
            fiberHom_ext (congrArg (· ≫ cFib.hom) (Category.id_comp u.hom).symm)⟩
        have h2 : Quot.mk (HKRel D x₀ x₁) ⟨SubObj.vtx x₀', fiberHomComp u (fiberHomId x₀'), cFib⟩ =
            Quot.mk (HKRel D x₀ x₁) ⟨SubObj.edge x₀ x₀' u, u, cFib⟩ :=
          Quot.sound ⟨(Sum.inr ⟨rfl⟩ : SubObj.vtx x₀' ⟶ SubObj.edge x₀ x₀' u),
            fiberHom_ext ((Category.comp_id _).trans (Category.comp_id _)),
            fiberHom_ext (Category.id_comp _).symm⟩
        exact h2.trans h1.symm
      nat_right := fun {x₀ x₁ x₁'} c v => rfl }
  let M' : MorphSection f E (𝟙 a) (by decide : (0 : Fin 3) ≤ 2)
      (pi3ObjEquiv adj3 E a 0 s₀) (pi3ObjEquiv adj3 E a 2 s₂) := by
    rw [hS0, hS2]; exact M
  let m := (pi3HomEquiv adj3 E (𝟙 a) (by decide : (0 : Fin 3) ≤ 2) s₀ s₂).symm M'
  obtain ⟨c, hc⟩ := (hBij s₀.1 s₂.1 (congrArg _root_.Prod.snd s₀.2)
    (congrArg _root_.Prod.snd s₂.2)).2 m.1
  induction c using Quot.ind with
  | _ g =>
    have hg : g.fst ≫ g.snd = m.1 := hc
    obtain ⟨_, _, hα⟩ := coendGen_unpack g (by rw [hg]; exact m.2)
    let a' := ((Pi3.obj E).hom.toFunctor.obj g.mid).1
    let s₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a', 1) } :=
      ⟨g.mid, _root_.Prod.ext rfl g.mid_deg⟩
    let α₁ : a ⟶ a' :=
      eqToHom (congrArg _root_.Prod.fst s₀.2).symm ≫ ((Pi3.obj E).hom.toFunctor.map g.fst).1
    let α₂ : a' ⟶ a :=
      ((Pi3.obj E).hom.toFunctor.map g.snd).1 ≫ eqToHom (congrArg _root_.Prod.fst s₂.2)
    have hfac := exists_lift_of_adj3 adj3 α₁ α₂
      (⟨𝟙 b₀.1, by rw [hα]; simp⟩ : ArrowCross f (α₁ ≫ α₂) b₀ b₀)
    obtain ⟨b', _, _, _⟩ := hfac
    let S₁ := pi3ObjEquiv adj3 E a' 1 s₁
    obtain ⟨y', _, hpy'⟩ := mcSec1_in1 D S₁ b'
    have ha' : a' = a := by
      have hp : (subFiber y').1 = b'.1 := hpy'
      rw [← b'.2, ← hp, (subFiber y').2]
    let S₁' := pi3ObjEquiv adj3 E a 1 ⟨g.mid, _root_.Prod.ext ha' g.mid_deg⟩
    obtain ⟨y₀, hy₀, hpy₀⟩ := mcSec1_in1 D S₁' b₀
    obtain ⟨y₁, hy₁, hpy₁⟩ := mcSec1_in1 D S₁' b₁
    let mw : (MCObj.in1 y₀ : MCObj D) ⟶ MCObj.in1 y₁ :=
      eqToHom hy₀.symm ≫ S₁'.left.toFunctor.map (fiberCatHom f a w) ≫ eqToHom hy₁
    let mw' : (MCObj.in1 y₁ : MCObj D) ⟶ MCObj.in1 y₀ :=
      eqToHom hy₁.symm ≫ S₁'.left.toFunctor.map (fiberCatHom f a w') ≫ eqToHom hy₀
    have hmw : D.p1.map mw = eqToHom hpy₀ ≫ w.hom ≫ eqToHom hpy₁.symm := by
      have hw := catHom_eq_map (Over.w S₁') (fiberCatHom f a w)
      have hmap : (mkComposite D).hom.toFunctor.map (mw : MCObj.in1 y₀ ⟶ MCObj.in1 y₁) =
          eqToHom (_root_.Prod.ext hpy₀ rfl : (D.p1.obj y₀, (1 : Fin 3)) = (b₀.1, 1)) ≫
            ((w.hom, homOfLE (le_refl (1 : Fin 3))) : (b₀.1, 1) ⟶ (b₁.1, 1)) ≫
            eqToHom (_root_.Prod.ext hpy₁ rfl : (D.p1.obj y₁, (1 : Fin 3)) = (b₁.1, 1)).symm := by
        refine (functor_map_eqToHom_conj (mkComposite D).hom.toFunctor hy₀.symm hy₁
          (S₁'.left.toFunctor.map (fiberCatHom f a w))).trans ?_
        refine (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) hw).trans ?_
        exact eqToHom_double_wrap (C := ↑B × Fin 3) (c := (b₀.1, 1)) (d := (b₁.1, 1))
          _ _ _ _ _ _ (w.hom, homOfLE (le_refl (1 : Fin 3)))
      let hy0_p : (D.p1.obj y₀, (1 : Fin 3)) = (b₀.1, 1) := _root_.Prod.ext hpy₀ rfl
      let hy1_p : (D.p1.obj y₁, (1 : Fin 3)) = (b₁.1, 1) := _root_.Prod.ext hpy₁ rfl
      have hmap' : ((D.p1.map mw, homOfLE (le_refl (1 : Fin 3))) :
            (D.p1.obj y₀, (1 : Fin 3)) ⟶ (D.p1.obj y₁, 1)) =
          eqToHom hy0_p ≫
            ((w.hom, homOfLE (le_refl (1 : Fin 3))) : (b₀.1, 1) ⟶ (b₁.1, 1)) ≫
            eqToHom hy1_p.symm := hmap
      exact prod3_hom_conj_fst_eq hy0_p hy1_p hmap'
    cases y₀ with
    | vtx x₀ =>
      cases y₁ with
      | vtx x₁ =>
        rcases mw with ⟨hEq⟩
        have hbEq : b₀.1 = b₁.1 := hpy₀.symm.trans ((congrArg Subtype.val hEq).trans hpy₁)
        apply hNotId ⟨hbEq, ?_⟩
        have h1 : eqToHom (congrArg Subtype.val hEq) =
          eqToHom hpy₀ ≫ w.hom ≫ eqToHom hpy₁.symm := hmw
        have h2 := congrArg (fun t => eqToHom hpy₀.symm ≫ t ≫ eqToHom hpy₁) h1
        rw [eqToHom_conj_cancel] at h2
        exact h2.symm.trans (eqToHom_triple hpy₀.symm (congrArg Subtype.val hEq) hpy₁)
      | edge _ _ _ => exact PEmpty.elim mw'
    | edge _ _ _ =>
      cases y₁ with
      | vtx _ => exact PEmpty.elim mw
      | edge _ _ _ =>
        rcases mw with ⟨hEq⟩
        have hbEq : b₀.1 = b₁.1 :=
          hpy₀.symm.trans ((congrArg (fun p => p.1.2.1) hEq).trans hpy₁)
        apply hNotId ⟨hbEq, ?_⟩
        have h1 : eqToHom (congrArg (fun p => p.1.2.1) hEq) =
            eqToHom hpy₀ ≫ w.hom ≫ eqToHom hpy₁.symm := hmw
        have h2 := congrArg (fun t => eqToHom hpy₀.symm ≫ t ≫ eqToHom hpy₁) h1
        rw [eqToHom_conj_cancel] at h2
        exact h2.symm.trans (eqToHom_triple hpy₀.symm (congrArg (fun p => p.1.2.1) hEq) hpy₁)

/-! #### Necessity Test 3: Condition (1a-ii) (no non-id fiber morphism without return morphism) -/

private structure SplitObj {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) (b₁ : Fiber f a) where
  fib : Fiber f a
  tag : Bool

private noncomputable def splitChi {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) (b₁ b : Fiber f a) :
    Bool :=
  decide (Nonempty (FiberHom f a b₁ b))

private lemma splitChi_mono {B A : Cat.{0, 0}} {f : B ⟶ A} {a : ↑A} {b₁ x y : Fiber f a}
    (u : FiberHom f a x y) (hx : splitChi f a b₁ x = true) : splitChi f a b₁ y = true := by
  simp only [splitChi, decide_eq_true_eq] at hx ⊢
  obtain ⟨v⟩ := hx
  exact ⟨fiberHomComp v u⟩

private structure SplitHom {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) (b₁ : Fiber f a)
    (x y : SplitObj f a b₁) where
  hom : FiberHom f a x.fib y.fib
  eq_chi : splitChi f a b₁ x.fib = splitChi f a b₁ y.fib → x.tag = y.tag
  no_jump : ¬ (splitChi f a b₁ x.fib = false ∧ splitChi f a b₁ y.fib = true ∧
    x.tag = false ∧ y.tag = true)

private lemma splitHom_ext {B A : Cat.{0, 0}} {f : B ⟶ A} {a : ↑A} {b₁ : Fiber f a}
    {x y : SplitObj f a b₁} {u v : SplitHom f a b₁ x y} (h : u.hom = v.hom) : u = v := by
  cases u; cases v; cases h; rfl

private noncomputable instance splitCat {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) (b₁ : Fiber f a) :
    Category (SplitObj f a b₁) where
  Hom := SplitHom f a b₁
  id x := ⟨fiberHomId x.fib, fun _ => rfl, fun ⟨hf, ht, _, _⟩ => by rw [hf] at ht; cases ht⟩
  comp {x y z} u v :=
    ⟨fiberHomComp u.hom v.hom,
     fun hxz => by
       cases hx : splitChi f a b₁ x.fib
       · have hz : splitChi f a b₁ z.fib = false := hx ▸ hxz.symm
         cases hy : splitChi f a b₁ y.fib
         · exact (u.eq_chi (hx.trans hy.symm)).trans (v.eq_chi (hy.trans hz.symm))
         · have := splitChi_mono v.hom hy; rw [this] at hz; cases hz
       · have hy := splitChi_mono u.hom hx
         have hz := splitChi_mono v.hom hy
         exact (u.eq_chi (hx.trans hy.symm)).trans (v.eq_chi (hy.trans hz.symm)),
     fun ⟨hx, hz, htx, htz⟩ => by
       cases hy : splitChi f a b₁ y.fib
       · have hty : y.tag = false := (u.eq_chi (hx.trans hy.symm)).symm.trans htx
         exact v.no_jump ⟨hy, hz, hty, htz⟩
       · have hty : y.tag = true := (v.eq_chi (hy.trans hz.symm)).trans htz
         exact u.no_jump ⟨hx, hy, htx, hty⟩⟩
  id_comp _ := splitHom_ext (fiberHom_ext (Category.id_comp _))
  comp_id _ := splitHom_ext (fiberHom_ext (Category.comp_id _))
  assoc _ _ _ := splitHom_ext (fiberHom_ext (Category.assoc _ _ _))

private noncomputable def splitProfData {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) (b₁ : Fiber f a) :
    ProfData B where
  C0 := FiberCat f a
  C1 := SplitObj f a b₁
  C2 := FiberCat f a
  cat0 := fiberCatInst f a
  cat1 := splitCat f a b₁
  cat2 := fiberCatInst f a
  p0 := fiberForget f a
  p1 := { obj := fun x => x.fib.1, map := fun u => (SplitHom.hom u).hom }
  p2 := fiberForget f a
  H b y := { u : FiberHom f a b y.fib // ¬ (splitChi f a b₁ b = true ∧ y.tag = false) }
  K y b := { u : FiberHom f a y.fib b // ¬ (y.tag = true ∧ splitChi f a b₁ b = false) }
  pH h := h.1.hom
  pK k := k.1.hom
  hL u h := ⟨fiberHomComp u h.1, fun ⟨hb, ht⟩ => h.2 ⟨splitChi_mono u hb, ht⟩⟩
  hR h v :=
    let v' : SplitHom f a b₁ _ _ := v
    ⟨fiberHomComp h.1 v'.hom, fun ⟨hb, ht⟩ => by
      have hy : splitChi f a b₁ _ = true := splitChi_mono h.1 hb
      have hz : splitChi f a b₁ _ = true := splitChi_mono v'.hom hy
      exact h.2 ⟨hb, (v'.eq_chi (hy.trans hz.symm)).trans ht⟩⟩
  kL v k :=
    let v' : SplitHom f a b₁ _ _ := v
    ⟨fiberHomComp v'.hom k.1, fun ⟨ht, hb⟩ => by
      cases hy : splitChi f a b₁ _
      · cases hx : splitChi f a b₁ _
        · exact k.2 ⟨(v'.eq_chi (hx.trans hy.symm)).symm.trans ht, hb⟩
        · have := splitChi_mono v'.hom hx; rw [this] at hy; cases hy
      · have := splitChi_mono k.1 hy; rw [this] at hb; cases hb⟩
  kR k w := ⟨fiberHomComp k.1 w, fun ⟨ht, hb⟩ => by
    cases hz : splitChi f a b₁ _
    · exact k.2 ⟨ht, hz⟩
    · have := splitChi_mono w hz; rw [this] at hb; cases hb⟩
  pH_hL _ _ := rfl
  pH_hR _ _ := rfl
  pK_kL _ _ := rfl
  pK_kR _ _ := rfl
  hL_id _ := Subtype.ext (fiberHom_ext (Category.id_comp _))
  hL_comp _ _ _ := Subtype.ext (fiberHom_ext (Category.assoc _ _ _))
  hR_id _ := Subtype.ext (fiberHom_ext (Category.comp_id _))
  hR_comp _ _ _ := Subtype.ext (fiberHom_ext (Category.assoc _ _ _).symm)
  hLR _ _ _ := Subtype.ext (fiberHom_ext (Category.assoc _ _ _))
  kL_id _ := Subtype.ext (fiberHom_ext (Category.id_comp _))
  kL_comp _ _ _ := Subtype.ext (fiberHom_ext (Category.assoc _ _ _))
  kR_id _ := Subtype.ext (fiberHom_ext (Category.comp_id _))
  kR_comp _ _ _ := Subtype.ext (fiberHom_ext (Category.assoc _ _ _).symm)
  kLR _ _ _ := Subtype.ext (fiberHom_ext (Category.assoc _ _ _))

private lemma fiber_discrete_of_strong {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3)
    (hPres : ∀ E : Over (Cat.of (↑B × Fin 3)), IsComposite E → IsComposite (Pi3.obj E))
    (a : ↑A) (b₀ b₁ : Fiber f a) (β : b₀.1 ⟶ b₁.1)
    (hβ : f.toFunctor.map β = eqToHom (b₀.2.trans b₁.2.symm)) :
    ∃ h : b₀.1 = b₁.1, β = eqToHom h := by
  let w : FiberHom f a b₀ b₁ := ⟨β, hβ⟩
  by_cases hRet : Nonempty (FiberHom f a b₁ b₀)
  · obtain ⟨w'⟩ := hRet
    exact no_return_nonid_fiber adj3 hPres a w w'
  · exfalso
    have hchi0 : splitChi f a b₁ b₀ = false := by
      simp [splitChi, hRet]
    have hchi1 : splitChi f a b₁ b₁ = true := by
      simp only [splitChi, decide_eq_true_eq]
      exact ⟨fiberHomId b₁⟩
    let D := splitProfData f a b₁
    let E := mkComposite D
    have hBij := (isComposite_iff_bijective (Pi3.obj E)).mp (hPres E (isComposite_mkComposite D))
    let S₀ : Over.mk (fiberToB3 f a 0) ⟶ E :=
      mkCompSec0 D a (𝟭 (FiberCat f a)) (fun _ => rfl) (fun u => eqToHom_rfl_wrap u.hom)
    let S₂ : Over.mk (fiberToB3 f a 2) ⟶ E :=
      mkCompSec2 D a (𝟭 (FiberCat f a)) (fun _ => rfl) (fun u => eqToHom_rfl_wrap u.hom)
    let s₀ := (pi3ObjEquiv adj3 E a 0).symm S₀
    let s₂ := (pi3ObjEquiv adj3 E a 2).symm S₂
    have hS0 : pi3ObjEquiv adj3 E a 0 s₀ = S₀ := Equiv.apply_symm_apply _ _
    have hS2 : pi3ObjEquiv adj3 E a 2 s₂ = S₂ := Equiv.apply_symm_apply _ _
    let M : MorphSection f E (𝟙 a) (by decide : (0 : Fin 3) ≤ 2) S₀ S₂ :=
      { app := fun {x₀ x₁} c =>
          let cFib : FiberHom f a x₀ x₁ := arrowCrossToFiberHom c
          Quot.mk (HKRel D x₀ x₁) ⟨⟨x₀, splitChi f a b₁ x₀⟩,
            ⟨fiberHomId x₀, by cases splitChi f a b₁ x₀ <;> simp⟩,
            ⟨cFib, fun ⟨ht, hf⟩ => by have := splitChi_mono cFib ht; rw [this] at hf; cases hf⟩⟩
        map_over := fun {x₀ x₁} c => by
          change (𝟙 x₀.1 ≫ c.hom, homOfLE _) = _
          rw [Category.id_comp]
          exact eqToHom_rfl_wrap (C := ↑B × Fin 3) (x := (x₀.1, 0)) (y := (x₁.1, 2))
            (c.hom, homOfLE (by decide : (0 : Fin 3) ≤ 2))
        nat_left := fun {x₀ x₀' x₁} u c => by
          let cFib : FiberHom f a x₀' x₁ := arrowCrossToFiberHom c
          by_cases hx0 : splitChi f a b₁ x₀ = true
          · have hx0' : splitChi f a b₁ x₀' = true := splitChi_mono u hx0
            refine (Quot.sound (⟨(⟨u, fun _ => hx0.trans hx0'.symm,
                fun ⟨hf, _, _, _⟩ => by rw [hx0] at hf; cases hf⟩ :
                SplitObj.mk x₀ (splitChi f a b₁ x₀) ⟶ SplitObj.mk x₀' (splitChi f a b₁ x₀')),
              Subtype.ext (fiberHom_ext ((Category.id_comp _).trans (Category.comp_id _).symm)),
              rfl⟩)).symm
          · have hx0f : splitChi f a b₁ x₀ = false := Bool.eq_false_iff.mpr hx0
            by_cases hx0' : splitChi f a b₁ x₀' = true
            · have hx1 : splitChi f a b₁ x₁ = true := splitChi_mono cFib hx0'
              let gA : HKGen D x₀ x₁ := ⟨⟨x₀, false⟩,
                ⟨fiberHomId x₀, by simp [hx0f]⟩,
                ⟨fiberHomComp u cFib, by simp⟩⟩
              let gB : HKGen D x₀ x₁ := ⟨⟨x₀', false⟩, ⟨u, by simp [hx0f]⟩, ⟨cFib, by simp⟩⟩
              let gC : HKGen D x₀ x₁ := ⟨⟨x₀, true⟩,
                ⟨fiberHomId x₀, by simp⟩,
                ⟨fiberHomComp u cFib, by simp [hx1]⟩⟩
              let gD : HKGen D x₀ x₁ := ⟨⟨x₀', true⟩, ⟨u, by simp⟩, ⟨cFib, by simp [hx1]⟩⟩
              have hAB : Quot.mk (HKRel D x₀ x₁) gA = Quot.mk (HKRel D x₀ x₁) gB :=
                Quot.sound ⟨⟨u, fun h => Bool.noConfusion (hx0f.symm.trans (h.trans hx0')),
                    fun ⟨_, _, _, ht⟩ => Bool.noConfusion ht⟩,
                  Subtype.ext (fiberHom_ext (Category.id_comp _)), rfl⟩
              have hCB : Quot.mk (HKRel D x₀ x₁) gC = Quot.mk (HKRel D x₀ x₁) gB :=
                Quot.sound ⟨⟨u, fun h => Bool.noConfusion (hx0f.symm.trans (h.trans hx0')),
                    fun ⟨_, _, ht, _⟩ => Bool.noConfusion ht⟩,
                  Subtype.ext (fiberHom_ext (Category.id_comp _)), rfl⟩
              have hCD : Quot.mk (HKRel D x₀ x₁) gC = Quot.mk (HKRel D x₀ x₁) gD :=
                Quot.sound ⟨⟨u, fun h => Bool.noConfusion (hx0f.symm.trans (h.trans hx0')),
                    fun ⟨_, _, ht, _⟩ => Bool.noConfusion ht⟩,
                  Subtype.ext (fiberHom_ext (Category.id_comp _)), rfl⟩
              have hEq : Quot.mk (HKRel D x₀ x₁) gD = Quot.mk (HKRel D x₀ x₁) gA :=
                hCD.symm.trans (hCB.trans hAB.symm)
              have hmkEq : ∀ {b : Fiber f a} {t₁ t₂ : Bool} (ht : t₁ = t₂)
                  (h1 : D.H x₀ ⟨b, t₁⟩) (k1 : D.K ⟨b, t₁⟩ x₁)
                  (h2 : D.H x₀ ⟨b, t₂⟩) (k2 : D.K ⟨b, t₂⟩ x₁),
                  h1.1 = h2.1 → k1.1 = k2.1 →
                  (⟨⟨b, t₁⟩, h1, k1⟩ : HKGen D x₀ x₁) = ⟨⟨b, t₂⟩, h2, k2⟩ := by
                intro b t₁ t₂ ht; subst ht; intro h1 k1 h2 k2 hh hk
                cases Subtype.ext hh; cases Subtype.ext hk; rfl
              have hLHS : Quot.mk (HKRel D x₀ x₁) ⟨⟨x₀', splitChi f a b₁ x₀'⟩,
                  D.hL u ⟨fiberHomId x₀', by cases splitChi f a b₁ x₀' <;> simp⟩,
                  ⟨cFib, fun ⟨ht, hf⟩ =>
                      Bool.noConfusion ((splitChi_mono cFib ht).symm.trans hf)⟩⟩ =
                  Quot.mk (HKRel D x₀ x₁) gD :=
                congrArg (Quot.mk (HKRel D x₀ x₁))
                  (hmkEq hx0' _ _ _ _ (fiberHom_ext (Category.comp_id _)) rfl)
              have hRHS : Quot.mk (HKRel D x₀ x₁) ⟨⟨x₀, splitChi f a b₁ x₀⟩,
                  ⟨fiberHomId x₀, by cases splitChi f a b₁ x₀ <;> simp⟩,
                  ⟨fiberHomComp u cFib, fun ⟨ht, hf⟩ =>
                    Bool.noConfusion ((splitChi_mono (fiberHomComp u cFib) ht).symm.trans hf)⟩⟩ =
                  Quot.mk (HKRel D x₀ x₁) gA :=
                congrArg (Quot.mk (HKRel D x₀ x₁)) (hmkEq hx0f _ _ _ _ rfl rfl)
              exact hLHS.trans (hEq.trans hRHS.symm)
            · have hx0'f : splitChi f a b₁ x₀' = false := Bool.eq_false_iff.mpr hx0'
              refine (Quot.sound (⟨(⟨u, fun _ => hx0f.trans hx0'f.symm,
                  fun ⟨_, ht, _, _⟩ => by rw [hx0'f] at ht; cases ht⟩ :
                  SplitObj.mk x₀ (splitChi f a b₁ x₀) ⟶ SplitObj.mk x₀' (splitChi f a b₁ x₀')),
                Subtype.ext (fiberHom_ext ((Category.id_comp _).trans (Category.comp_id _).symm)),
                rfl⟩)).symm
        nat_right := fun _ _ => rfl }
    let M' : MorphSection f E (𝟙 a) (by decide : (0 : Fin 3) ≤ 2)
        (pi3ObjEquiv adj3 E a 0 s₀) (pi3ObjEquiv adj3 E a 2 s₂) := by
      rw [hS0, hS2]; exact M
    let m := (pi3HomEquiv adj3 E (𝟙 a) (by decide : (0 : Fin 3) ≤ 2) s₀ s₂).symm M'
    obtain ⟨c, hc⟩ := (hBij s₀.1 s₂.1 (congrArg _root_.Prod.snd s₀.2)
      (congrArg _root_.Prod.snd s₂.2)).2 m.1
    induction c using Quot.ind with
    | _ g =>
      have hg : g.fst ≫ g.snd = m.1 := hc
      obtain ⟨hm₁, hm₂, hα⟩ := coendGen_unpack g (by rw [hg]; exact m.2)
      let a' := ((Pi3.obj E).hom.toFunctor.obj g.mid).1
      let s₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a', 1) } :=
        ⟨g.mid, _root_.Prod.ext rfl g.mid_deg⟩
      let α₁ : a ⟶ a' :=
        eqToHom (congrArg _root_.Prod.fst s₀.2).symm ≫ ((Pi3.obj E).hom.toFunctor.map g.fst).1
      let α₂ : a' ⟶ a :=
        ((Pi3.obj E).hom.toFunctor.map g.snd).1 ≫ eqToHom (congrArg _root_.Prod.fst s₂.2)
      have hfac := exists_lift_of_adj3 adj3 α₁ α₂
        (⟨𝟙 b₀.1, by rw [hα]; simp⟩ : ArrowCross f (α₁ ≫ α₂) b₀ b₀)
      obtain ⟨b', c₁, _, _⟩ := hfac
      let S₁ := pi3ObjEquiv adj3 E a' 1 s₁
      obtain ⟨y', hy', hpy'⟩ := mcSec1_in1 D S₁ b'
      have ha' : a' = a := by
        have hp : y'.fib.1 = b'.1 := hpy'
        rw [← b'.2, ← hp, y'.fib.2]
      let M₁ := pi3HomEquiv adj3 E α₁ (by decide : (0 : Fin 3) ≤ 1) s₀ s₁ ⟨g.fst, hm₁⟩
      have hS0b : (pi3ObjEquiv adj3 E a 0 s₀).left.toFunctor.obj (fiberCatObj f a b₀) =
          MCObj.in0 b₀ := by rw [hS0]; rfl
      obtain ⟨h1, hp0, hp1_obj, hp1⟩ := mcMorph_01_proj D M₁ c₁ hS0b hy'
      have hα₁ : α₁ = eqToHom ha'.symm := by
        refine arrowCross_eq_eqToHom c₁ ha'.symm ?_
        exact map_eq_of_proj f hp0 hp1_obj hp1 (b₀.2.trans y'.fib.2.symm) h1.1.map_eq
      have hα₂ : α₂ = eqToHom ha' := by
        have hα' : α₁ ≫ α₂ = 𝟙 a := hα
        calc α₂ = (eqToHom ha' ≫ eqToHom ha'.symm) ≫ α₂ := by simp
          _ = eqToHom ha' ≫ (α₁ ≫ α₂) := by rw [← hα₁, Category.assoc]
          _ = eqToHom ha' := by rw [hα', Category.comp_id]
      let s₁' : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 1) } :=
        ⟨g.mid, _root_.Prod.ext ha' g.mid_deg⟩
      let S₁' := pi3ObjEquiv adj3 E a 1 s₁'
      have hm₁' : (Pi3.obj E).hom.toFunctor.map g.fst =
          eqToHom s₀.2 ≫ (𝟙 a, homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫ eqToHom s₁'.2.symm := by
        have hm₁a : (Pi3.obj E).hom.toFunctor.map g.fst =
            eqToHom s₀.2 ≫ ((α₁, homOfLE (by decide : (0 : Fin 3) ≤ 1)) : (a, 0) ⟶ (a', 1)) ≫
              eqToHom s₁.2.symm := hm₁
        refine hm₁a.trans ?_
        rw [hα₁]
        exact eqToHom_prod3_right (by decide : (0 : Fin 3) ≤ 1) s₀.2 s₁.2 s₁'.2 ha'
      have hm₂' : (Pi3.obj E).hom.toFunctor.map g.snd =
          eqToHom s₁'.2 ≫ (𝟙 a, homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm := by
        have hm₂a : (Pi3.obj E).hom.toFunctor.map g.snd =
            eqToHom s₁.2 ≫ ((α₂, homOfLE (by decide : (1 : Fin 3) ≤ 2)) : (a', 1) ⟶ (a, 2)) ≫
              eqToHom s₂.2.symm := hm₂
        refine hm₂a.trans ?_
        rw [hα₂]
        exact eqToHom_prod3_left (by decide : (1 : Fin 3) ≤ 2) s₁.2 s₁'.2 s₂.2 ha'
      let M₁' := pi3HomEquiv adj3 E (𝟙 a) (by decide : (0 : Fin 3) ≤ 1) s₀ s₁' ⟨g.fst, hm₁'⟩
      let M₂' := pi3HomEquiv adj3 E (𝟙 a) (by decide : (1 : Fin 3) ≤ 2) s₁' s₂ ⟨g.snd, hm₂'⟩
      obtain ⟨y₀, hy₀, hpy₀⟩ := mcSec1_in1 D S₁' b₀
      obtain ⟨y₁, hy₁, hpy₁⟩ := mcSec1_in1 D S₁' b₁
      have hS0b1 : (pi3ObjEquiv adj3 E a 0 s₀).left.toFunctor.obj (fiberCatObj f a b₁) =
          MCObj.in0 b₁ := by rw [hS0]; rfl
      have hS2b0 : (pi3ObjEquiv adj3 E a 2 s₂).left.toFunctor.obj (fiberCatObj f a b₀) =
          MCObj.in2 b₀ := by rw [hS2]; rfl
      obtain ⟨h11, _, _, _⟩ := mcMorph_01_proj D M₁'
        (⟨𝟙 b₁.1, by simp⟩ : ArrowCross f (𝟙 a) b₁ b₁) hS0b1 hy₁
      obtain ⟨k00, _, _, _⟩ := mcMorph_12_proj D M₂'
        (⟨𝟙 b₀.1, by simp⟩ : ArrowCross f (𝟙 a) b₀ b₀) hy₀ hS2b0
      have ht1 : y₁.tag = true := by
        cases ht : y₁.tag
        · exact False.elim (h11.2 ⟨hchi1, ht⟩)
        · rfl
      have ht0 : y₀.tag = false := by
        cases ht : y₀.tag
        · rfl
        · exact False.elim (k00.2 ⟨ht, hchi0⟩)
      have hy0_fib : y₀.fib = b₀ := Subtype.ext hpy₀
      have hy1_fib : y₁.fib = b₁ := Subtype.ext hpy₁
      let mw : (MCObj.in1 y₀ : MCObj D) ⟶ MCObj.in1 y₁ :=
        eqToHom hy₀.symm ≫ S₁'.left.toFunctor.map (fiberCatHom f a w) ≫ eqToHom hy₁
      exact (mw : y₀ ⟶ y₁).no_jump ⟨by rw [hy0_fib, hchi0], by rw [hy1_fib, hchi1], ht0, ht1⟩

/-! #### Necessity Test 4: Condition (1b) (every fiber is finite, given discrete fibers) -/

private def Zigzag (m n : ℕ) : Prop :=
  m = n ∨ (Even m ∧ (n = m + 1 ∨ m = n + 1))

private lemma zigzag_trans {m n k : ℕ} (h1 : Zigzag m n) (h2 : Zigzag n k) : Zigzag m k := by
  rcases h1 with rfl | ⟨hm, hmn⟩
  · exact h2
  · rcases h2 with rfl | ⟨hn, _⟩
    · exact Or.inr ⟨hm, hmn⟩
    · exfalso
      rcases hm with ⟨a, rfl⟩
      rcases hn with ⟨b, hb⟩
      omega

private lemma zigzag_step_bound {m n : ℕ} (h : Zigzag m n) : m ≤ n + 1 ∧ n ≤ m + 1 := by
  rcases h with rfl | ⟨_, h1 | h2⟩ <;> omega

private lemma zigzag_eqvGen_zero (n : ℕ) : Relation.EqvGen Zigzag n 0 := by
  induction n with
  | zero => exact Relation.EqvGen.refl 0
  | succ k ih =>
    by_cases hk : Even k
    · exact Relation.EqvGen.trans _ k _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨hk, Or.inl rfl⟩))) ih
    · have hk1 : Even (k + 1) := by
        rw [Nat.not_even_iff_odd] at hk
        rcases hk with ⟨r, rfl⟩
        exact ⟨r + 1, by omega⟩
      exact Relation.EqvGen.trans _ k _
        (Relation.EqvGen.rel _ _ (Or.inr ⟨hk1, Or.inr rfl⟩)) ih

private structure ZigObj {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) where
  fib : Fiber f a
  val : ℕ

private structure ZigHom {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) (x y : ZigObj f a) where
  hom : FiberHom f a x.fib y.fib
  zig : Zigzag x.val y.val

private lemma zigHom_ext {B A : Cat.{0, 0}} {f : B ⟶ A} {a : ↑A} {x y : ZigObj f a}
    {u v : ZigHom f a x y} (h : u.hom = v.hom) : u = v := by
  cases u; cases v; cases h; rfl

private instance zigCat {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) : Category (ZigObj f a) where
  Hom := ZigHom f a
  id x := ⟨fiberHomId x.fib, Or.inl rfl⟩
  comp u v := ⟨fiberHomComp u.hom v.hom, zigzag_trans u.zig v.zig⟩
  id_comp _ := zigHom_ext (fiberHom_ext (Category.id_comp _))
  comp_id _ := zigHom_ext (fiberHom_ext (Category.comp_id _))
  assoc _ _ _ := zigHom_ext (fiberHom_ext (Category.assoc _ _ _))

private def zigProfData {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) : ProfData B where
  C0 := FiberCat f a
  C1 := ZigObj f a
  C2 := FiberCat f a
  cat0 := fiberCatInst f a
  cat1 := zigCat f a
  cat2 := fiberCatInst f a
  p0 := fiberForget f a
  p1 := { obj := fun x => x.fib.1, map := fun u => (ZigHom.hom u).hom }
  p2 := fiberForget f a
  H b y := FiberHom f a b y.fib
  K y b := FiberHom f a y.fib b
  pH h := h.hom
  pK k := k.hom
  hL u h := fiberHomComp u h
  hR h v := fiberHomComp h (ZigHom.hom v)
  kL v k := fiberHomComp (ZigHom.hom v) k
  kR k w := fiberHomComp k w
  pH_hL _ _ := rfl
  pH_hR _ _ := rfl
  pK_kL _ _ := rfl
  pK_kR _ _ := rfl
  hL_id _ := fiberHom_ext (Category.id_comp _)
  hL_comp _ _ _ := fiberHom_ext (Category.assoc _ _ _)
  hR_id _ := fiberHom_ext (Category.comp_id _)
  hR_comp _ _ _ := fiberHom_ext (Category.assoc _ _ _).symm
  hLR _ _ _ := fiberHom_ext (Category.assoc _ _ _)
  kL_id _ := fiberHom_ext (Category.id_comp _)
  kL_comp _ _ _ := fiberHom_ext (Category.assoc _ _ _)
  kR_id _ := fiberHom_ext (Category.comp_id _)
  kR_comp _ _ _ := fiberHom_ext (Category.assoc _ _ _).symm
  kLR _ _ _ := fiberHom_ext (Category.assoc _ _ _)

private lemma fiber_finite_of_strong {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3)
    (hPres : ∀ E : Over (Cat.of (↑B × Fin 3)), IsComposite E → IsComposite (Pi3.obj E))
    (hDisc : ∀ (a : ↑A) (b₀ b₁ : Fiber f a) (β : b₀.1 ⟶ b₁.1),
      f.toFunctor.map β = eqToHom (b₀.2.trans b₁.2.symm) → ∃ h : b₀.1 = b₁.1, β = eqToHom h)
    (a : ↑A) : Finite (Fiber f a) := by
  by_contra hNotFin
  have : Infinite (Fiber f a) := not_finite_iff_infinite.mp hNotFin
  let ι : ℕ ↪ Fiber f a := Infinite.natEmbedding (Fiber f a)
  let D := zigProfData f a
  let E := mkComposite D
  have hBij := (isComposite_iff_bijective (Pi3.obj E)).mp (hPres E (isComposite_mkComposite D))
  have hHKSub : ∀ (x₀ x₁ : Fiber f a), Subsingleton (HKComp D x₀ x₁) := by
    intro x₀ x₁
    refine ⟨fun q₁ q₂ => ?_⟩
    have hToZero : ∀ (g : HKGen D x₀ x₁),
        Quot.mk (HKRel D x₀ x₁) g =
          Quot.mk (HKRel D x₀ x₁) ⟨⟨x₀, 0⟩, fiberHomId x₀, fiberHomComp g.fst g.snd⟩ := by
      intro g
      cases g with | mk mid fst snd =>
      cases mid with | mk mfib mval =>
      obtain ⟨h0, hhom0⟩ := hDisc a x₀ mfib fst.hom fst.map_eq
      have hfib : x₀ = mfib := Subtype.ext h0
      have hstep : ∀ {m n : ℕ}, Relation.EqvGen Zigzag m n →
          Quot.mk (HKRel D x₀ x₁) ⟨⟨mfib, m⟩, fst, snd⟩ =
            Quot.mk (HKRel D x₀ x₁) ⟨⟨mfib, n⟩, fst, snd⟩ := by
        intro m n hr
        induction hr with
        | rel m n h =>
          exact Quot.sound ⟨⟨fiberHomId mfib, h⟩,
            fiberHom_ext (Category.comp_id _),
            (fiberHom_ext (Category.id_comp _)).symm⟩
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      rw [hstep (zigzag_eqvGen_zero mval)]
      dsimp at hfib h0 hhom0 ⊢
      subst hfib
      have hfst : fst = fiberHomId x₀ := fiberHom_ext (hhom0.trans (eqToHom_refl _ _))
      subst hfst
      exact congrArg (fun q => Quot.mk (HKRel D x₀ x₁) ⟨⟨x₀, 0⟩, fiberHomId x₀, q⟩)
        (fiberHom_ext (Category.id_comp _)).symm
    induction q₁ using Quot.ind with
    | _ g₁ =>
      induction q₂ using Quot.ind with
      | _ g₂ =>
        rw [hToZero g₁, hToZero g₂]
        obtain ⟨_, hh1⟩ := hDisc a x₀ x₁ (fiberHomComp g₁.fst g₁.snd).hom
          (fiberHomComp g₁.fst g₁.snd).map_eq
        obtain ⟨_, hh2⟩ := hDisc a x₀ x₁ (fiberHomComp g₂.fst g₂.snd).hom
          (fiberHomComp g₂.fst g₂.snd).map_eq
        have heq : fiberHomComp g₁.fst g₁.snd = fiberHomComp g₂.fst g₂.snd :=
          fiberHom_ext (hh1.trans hh2.symm)
        rw [heq]
  let S₀ : Over.mk (fiberToB3 f a 0) ⟶ E :=
    mkCompSec0 D a (𝟭 (FiberCat f a)) (fun _ => rfl) (fun u => eqToHom_rfl_wrap u.hom)
  let S₂ : Over.mk (fiberToB3 f a 2) ⟶ E :=
    mkCompSec2 D a (𝟭 (FiberCat f a)) (fun _ => rfl) (fun u => eqToHom_rfl_wrap u.hom)
  let s₀ := (pi3ObjEquiv adj3 E a 0).symm S₀
  let s₂ := (pi3ObjEquiv adj3 E a 2).symm S₂
  have hS0 : pi3ObjEquiv adj3 E a 0 s₀ = S₀ := Equiv.apply_symm_apply _ _
  have hS2 : pi3ObjEquiv adj3 E a 2 s₂ = S₂ := Equiv.apply_symm_apply _ _
  let mkValS1 : (Fiber f a → ℕ) → (Over.mk (fiberToB3 f a 1) ⟶ E) := fun val =>
    mkCompSec1 D a
      { obj := fun b => ⟨b, val b⟩
        map := fun {b b'} u =>
          ⟨u, Or.inl (congrArg val (Subtype.ext (hDisc a b b' u.hom u.map_eq).choose))⟩
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
      (fun _ => rfl) (fun u => eqToHom_rfl_wrap u.hom)
  let mkValM1 : ∀ val : Fiber f a → ℕ, MorphSection f E (𝟙 a) (by decide : (0 : Fin 3) ≤ 1)
      (pi3ObjEquiv adj3 E a 0 s₀)
      (pi3ObjEquiv adj3 E a 1 ((pi3ObjEquiv adj3 E a 1).symm (mkValS1 val))) := fun val => by
    rw [hS0, Equiv.apply_symm_apply]
    exact
      { app := fun {b b'} c => arrowCrossToFiberHom c
        map_over := fun {b b'} c =>
          eqToHom_rfl_wrap (C := ↑B × Fin 3) (x := (b.1, 0)) (y := (b'.1, 1))
            (c.hom, homOfLE (by decide : (0 : Fin 3) ≤ 1))
        nat_left := fun _ _ => fiberHom_ext rfl
        nat_right := fun _ _ => fiberHom_ext rfl }
  let mkValM2 : ∀ val : Fiber f a → ℕ, MorphSection f E (𝟙 a) (by decide : (1 : Fin 3) ≤ 2)
      (pi3ObjEquiv adj3 E a 1 ((pi3ObjEquiv adj3 E a 1).symm (mkValS1 val)))
      (pi3ObjEquiv adj3 E a 2 s₂) := fun val => by
    rw [Equiv.apply_symm_apply, hS2]
    exact
      { app := fun {b b'} c => arrowCrossToFiberHom c
        map_over := fun {b b'} c =>
          eqToHom_rfl_wrap (C := ↑B × Fin 3) (x := (b.1, 1)) (y := (b'.1, 2))
            (c.hom, homOfLE (by decide : (1 : Fin 3) ≤ 2))
        nat_left := fun _ _ => fiberHom_ext rfl
        nat_right := fun _ _ => fiberHom_ext rfl }
  let mkValGen : (Fiber f a → ℕ) → CoendGen (Pi3.obj E) s₀.1 s₂.1 := fun val =>
    let s₁ := (pi3ObjEquiv adj3 E a 1).symm (mkValS1 val)
    let m₁ := (pi3HomEquiv adj3 E (𝟙 a) (by decide : (0 : Fin 3) ≤ 1) s₀ s₁).symm (mkValM1 val)
    let m₂ := (pi3HomEquiv adj3 E (𝟙 a) (by decide : (1 : Fin 3) ≤ 2) s₁ s₂).symm (mkValM2 val)
    ⟨s₁.1, congrArg _root_.Prod.snd s₁.2, m₁.1, m₂.1⟩
  let val₀ : Fiber f a → ℕ := fun _ => 0
  let val₁ : Fiber f a → ℕ := fun b => if h : ∃ n, ι n = b then 2 * h.choose else 0
  let g₀ := mkValGen val₀
  let g₁ := mkValGen val₁
  have hmap_gen : ∀ (val : Fiber f a → ℕ),
      (Pi3.obj E).hom.toFunctor.map ((mkValGen val).fst ≫ (mkValGen val).snd) =
        eqToHom s₀.2 ≫ (𝟙 a, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm := by
    intro val
    let s₁ := (pi3ObjEquiv adj3 E a 1).symm (mkValS1 val)
    let m₁ := (pi3HomEquiv adj3 E (𝟙 a) (by decide : (0 : Fin 3) ≤ 1) s₀ s₁).symm (mkValM1 val)
    let m₂ := (pi3HomEquiv adj3 E (𝟙 a) (by decide : (1 : Fin 3) ≤ 2) s₁ s₂).symm (mkValM2 val)
    have h1 := map_comp_prod_over (Pi3.obj E).hom s₀.2 s₁.2 s₂.2 m₁.2 m₂.2
    simpa [Category.id_comp] using h1
  have hcomp_eq : g₀.fst ≫ g₀.snd = g₁.fst ≫ g₁.snd := by
    have hMSsub : Subsingleton (MorphSection f E (𝟙 a) (by decide : (0 : Fin 3) ≤ 2)
        (pi3ObjEquiv adj3 E a 0 s₀) (pi3ObjEquiv adj3 E a 2 s₂)) := by
      refine ⟨fun mA mB => morphSection_ext fun {x₀ x₁} c => ?_⟩
      have h0 : (pi3ObjEquiv adj3 E a 0 s₀).left.toFunctor.obj (fiberCatObj f a x₀) =
          MCObj.in0 x₀ := by rw [hS0]; rfl
      have h2 : (pi3ObjEquiv adj3 E a 2 s₂).left.toFunctor.obj (fiberCatObj f a x₁) =
          MCObj.in2 x₁ := by rw [hS2]; rfl
      have hEq : eqToHom h0.symm ≫ mA.app c ≫ eqToHom h2 =
          eqToHom h0.symm ≫ mB.app c ≫ eqToHom h2 :=
        @Subsingleton.elim (HKComp D x₀ x₁) (hHKSub x₀ x₁) _ _
      exact eqToHom_conj_inj h0.symm h2 hEq
    have heq := (pi3HomEquiv adj3 E (𝟙 a) (by decide : (0 : Fin 3) ≤ 2) s₀ s₂).injective
      (@Subsingleton.elim _ hMSsub
        (pi3HomEquiv adj3 E (𝟙 a) (by decide : (0 : Fin 3) ≤ 2) s₀ s₂ ⟨_, hmap_gen val₀⟩)
        (pi3HomEquiv adj3 E (𝟙 a) (by decide : (0 : Fin 3) ≤ 2) s₀ s₂ ⟨_, hmap_gen val₁⟩))
    exact congrArg Subtype.val heq
  have heqv : Relation.EqvGen (CoendRel (Pi3.obj E) s₀.1 s₂.1) g₀ g₁ :=
    Quot.eq.mp ((hBij s₀.1 s₂.1 (congrArg _root_.Prod.snd s₀.2)
      (congrArg _root_.Prod.snd s₂.2)).1 hcomp_eq)
  let valOf : CoendGen (Pi3.obj E) s₀.1 s₂.1 → Fiber f a → ℕ := fun g b =>
    if hmid : ((Pi3.obj E).hom.toFunctor.obj g.mid).1 = a then
      match (pi3ObjEquiv adj3 E a 1 ⟨g.mid, _root_.Prod.ext hmid g.mid_deg⟩).left.toFunctor.obj
          (fiberCatObj f a b) with
      | MCObj.in1 z => z.val
      | _ => 0
    else 0
  have hvalOf_mk : ∀ (val : Fiber f a → ℕ) (b : Fiber f a), valOf (mkValGen val) b = val b := by
    intro val b
    let s₁ := (pi3ObjEquiv adj3 E a 1).symm (mkValS1 val)
    have hmid : ((Pi3.obj E).hom.toFunctor.obj (mkValGen val).mid).1 = a :=
      congrArg _root_.Prod.fst s₁.2
    dsimp [valOf]
    rw [dif_pos hmid]
    have hS1eq : (pi3ObjEquiv adj3 E a 1
        ⟨(mkValGen val).mid, _root_.Prod.ext hmid (mkValGen val).mid_deg⟩) = mkValS1 val := by
      have hsEq : (⟨(mkValGen val).mid, _root_.Prod.ext hmid (mkValGen val).mid_deg⟩ :
          { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 1) }) = s₁ :=
        Subtype.ext rfl
      rw [hsEq, Equiv.apply_symm_apply]
    have hobj : (pi3ObjEquiv adj3 E a 1
        ⟨(mkValGen val).mid, _root_.Prod.ext hmid (mkValGen val).mid_deg⟩).left.toFunctor.obj
          (fiberCatObj f a b) = MCObj.in1 (⟨b, val b⟩ : ZigObj f a) := by
      rw [hS1eq]; rfl
    exact congrArg (fun t : MCObj D => match t with | MCObj.in1 z => z.val | _ => 0) hobj
  have hmid_id : ∀ (g : CoendGen (Pi3.obj E) s₀.1 s₂.1), g.fst ≫ g.snd = g₀.fst ≫ g₀.snd →
      ∃ hmid : ((Pi3.obj E).hom.toFunctor.obj g.mid).1 = a,
        eqToHom (congrArg _root_.Prod.fst s₀.2).symm ≫ ((Pi3.obj E).hom.toFunctor.map g.fst).1 =
          eqToHom hmid.symm := by
    intro g hg
    obtain ⟨hm₁, _, hα⟩ := coendGen_unpack g (by rw [hg]; exact hmap_gen val₀)
    let a' := ((Pi3.obj E).hom.toFunctor.obj g.mid).1
    let s₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a', 1) } :=
      ⟨g.mid, _root_.Prod.ext rfl g.mid_deg⟩
    let α₁ : a ⟶ a' :=
      eqToHom (congrArg _root_.Prod.fst s₀.2).symm ≫ ((Pi3.obj E).hom.toFunctor.map g.fst).1
    let α₂ : a' ⟶ a :=
      ((Pi3.obj E).hom.toFunctor.map g.snd).1 ≫ eqToHom (congrArg _root_.Prod.fst s₂.2)
    obtain ⟨b', c₁, _, _⟩ := exists_lift_of_adj3 adj3 α₁ α₂
      (⟨𝟙 (ι 0).1, by rw [hα]; simp⟩ : ArrowCross f (α₁ ≫ α₂) (ι 0) (ι 0))
    let S₁ := pi3ObjEquiv adj3 E a' 1 s₁
    obtain ⟨y', hy', hpy'⟩ := mcSec1_in1 D S₁ b'
    have hmid : a' = a := by
      have hp : y'.fib.1 = b'.1 := hpy'
      rw [← b'.2, ← hp, y'.fib.2]
    refine ⟨hmid, ?_⟩
    let M₁ := pi3HomEquiv adj3 E α₁ (by decide : (0 : Fin 3) ≤ 1) s₀ s₁ ⟨g.fst, hm₁⟩
    have hS0i : (pi3ObjEquiv adj3 E a 0 s₀).left.toFunctor.obj (fiberCatObj f a (ι 0)) =
        MCObj.in0 (ι 0) := by rw [hS0]; rfl
    obtain ⟨h1, hp0, hp1_obj, hp1⟩ := mcMorph_01_proj D M₁ c₁ hS0i hy'
    refine arrowCross_eq_eqToHom c₁ hmid.symm ?_
    exact map_eq_of_proj f hp0 hp1_obj hp1 ((ι 0).2.trans y'.fib.2.symm) h1.map_eq
  have hbound : ∀ {g g' : CoendGen (Pi3.obj E) s₀.1 s₂.1},
      Relation.EqvGen (CoendRel (Pi3.obj E) s₀.1 s₂.1) g g' →
      g.fst ≫ g.snd = g₀.fst ≫ g₀.snd →
      ∃ L : ℕ, ∀ b : Fiber f a, valOf g' b ≤ valOf g b + L ∧ valOf g b ≤ valOf g' b + L := by
    intro g g' hr
    induction hr with
    | rel g g' hrel =>
      intro hg
      obtain ⟨u, h1, h2⟩ := hrel
      have hg' : g'.fst ≫ g'.snd = g₀.fst ≫ g₀.snd := by
        rw [← h1, Category.assoc, ← h2, hg]
      obtain ⟨hmid, hα₁⟩ := hmid_id g hg
      obtain ⟨hmid', hα₁'⟩ := hmid_id g' hg'
      obtain ⟨hu, hfst, _⟩ := coendRel_unpack u h1 h2
      have hγ : ((Pi3.obj E).hom.toFunctor.map u).1 = eqToHom (hmid.trans hmid'.symm) := by
        have h3 : eqToHom hmid.symm ≫ ((Pi3.obj E).hom.toFunctor.map u).1 = eqToHom hmid'.symm := by
          rw [← hα₁, hfst, hα₁']
        have h4 := congrArg (fun t => eqToHom hmid ≫ t) h3
        simpa [Category.assoc, eqToHom_trans] using h4
      let s₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 1) } :=
        ⟨g.mid, _root_.Prod.ext hmid g.mid_deg⟩
      let s₁' : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 1) } :=
        ⟨g'.mid, _root_.Prod.ext hmid' g'.mid_deg⟩
      have hu' : (Pi3.obj E).hom.toFunctor.map u =
          eqToHom s₁.2 ≫ (𝟙 a, homOfLE (le_refl (1 : Fin 3))) ≫ eqToHom s₁'.2.symm :=
        prod3_hom_conj_fst (le_refl (1 : Fin 3)) s₁.2 s₁'.2 ((Pi3.obj E).hom.toFunctor.map u) (𝟙 a)
          (by rw [hγ]; simp [s₁, s₁'])
      let U := pi3HomEquiv adj3 E (𝟙 a) (le_refl (1 : Fin 3)) s₁ s₁' ⟨u, hu'⟩
      refine ⟨1, fun b => ?_⟩
      obtain ⟨y, hy, _⟩ := mcSec1_in1 D (pi3ObjEquiv adj3 E a 1 s₁) b
      obtain ⟨y', hy', _⟩ := mcSec1_in1 D (pi3ObjEquiv adj3 E a 1 s₁') b
      obtain ⟨v, _, _, _⟩ := mcMorph_11_proj D U
        (⟨𝟙 b.1, by simp⟩ : ArrowCross f (𝟙 a) b b) hy hy'
      have hvg : valOf g b = y.val := by
        dsimp [valOf]; rw [dif_pos hmid]
        change (match (pi3ObjEquiv adj3 E a 1 s₁).left.toFunctor.obj (fiberCatObj f a b) with
          | MCObj.in1 z => z.val | _ => 0) = y.val
        rw [hy]
      have hvg' : valOf g' b = y'.val := by
        dsimp [valOf]; rw [dif_pos hmid']
        change (match (pi3ObjEquiv adj3 E a 1 s₁').left.toFunctor.obj (fiberCatObj f a b) with
          | MCObj.in1 z => z.val | _ => 0) = y'.val
        rw [hy']
      rw [hvg, hvg']
      exact (zigzag_step_bound v.zig).symm
    | refl _ =>
      intro _
      exact ⟨0, fun _ => ⟨by omega, by omega⟩⟩
    | symm g g' hr ih =>
      intro hg'
      have hcomp_eq : g.fst ≫ g.snd = g'.fst ≫ g'.snd := by
        have : compMap (Pi3.obj E) s₀.1 s₂.1 (Quot.mk _ g) =
            compMap (Pi3.obj E) s₀.1 s₂.1 (Quot.mk _ g') :=
          congrArg (compMap (Pi3.obj E) s₀.1 s₂.1) (Quot.eq.mpr hr)
        exact this
      obtain ⟨L, hL⟩ := ih (hcomp_eq.trans hg')
      exact ⟨L, fun b => (hL b).symm⟩
    | trans g g' g'' hr1 _ ih1 ih2 =>
      intro hg
      have hcomp_eq : g.fst ≫ g.snd = g'.fst ≫ g'.snd := by
        have : compMap (Pi3.obj E) s₀.1 s₂.1 (Quot.mk _ g) =
            compMap (Pi3.obj E) s₀.1 s₂.1 (Quot.mk _ g') :=
          congrArg (compMap (Pi3.obj E) s₀.1 s₂.1) (Quot.eq.mpr hr1)
        exact this
      obtain ⟨L₁, hL₁⟩ := ih1 hg
      obtain ⟨L₂, hL₂⟩ := ih2 (hcomp_eq.symm.trans hg)
      refine ⟨L₁ + L₂, fun b => ?_⟩
      have a1 := hL₁ b; have a2 := hL₂ b; omega
  obtain ⟨L, hL⟩ := hbound heqv rfl
  have hbad := (hL (ι (L + 1))).1
  rw [hvalOf_mk val₀, hvalOf_mk val₁] at hbad
  have hex : ∃ n, ι n = ι (L + 1) := ⟨L + 1, rfl⟩
  have hval1 : val₁ (ι (L + 1)) = 2 * (L + 1) := by
    dsimp [val₁]; rw [dif_pos hex]
    have := ι.injective hex.choose_spec
    rw [this]
  rw [hval1] at hbad
  dsimp [val₀] at hbad
  omega

/-! #### Necessity Test 5: Condition (2) (non-id `α` with lift has unique lift & singleton fibs) -/

private def twoLiftProfData {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    (l₁ : MorphLift f α)
    (hDisc : ∀ (a : ↑A) (b₀ b₁ : Fiber f a) (β : b₀.1 ⟶ b₁.1),
      f.toFunctor.map β = eqToHom (b₀.2.trans b₁.2.symm) → ∃ h : b₀.1 = b₁.1, β = eqToHom h) :
    ProfData B where
  C0 := FiberCat f a₀
  C1 := Discrete (Fiber f a₀ ⊕ Fiber f a₁)
  C2 := FiberCat f a₁
  cat0 := fiberCatInst f a₀
  cat1 := inferInstance
  cat2 := fiberCatInst f a₁
  p0 := fiberForget f a₀
  p1 := Discrete.functor (fun x => match x with | Sum.inl b => b.1 | Sum.inr b => b.1)
  p2 := fiberForget f a₁
  H b₀ y := match y.as with
    | Sum.inl b₀' => FiberHom f a₀ b₀ b₀'
    | Sum.inr b₁ => { c : ArrowCross f α b₀ b₁ // (⟨b₀, b₁, c.hom, c.map_eq⟩ : MorphLift f α) ≠ l₁ }
  K y b₁ := match y.as with
    | Sum.inl b₀ => { c : ArrowCross f α b₀ b₁ // (⟨b₀, b₁, c.hom, c.map_eq⟩ : MorphLift f α) = l₁ }
    | Sum.inr b₁' => FiberHom f a₁ b₁' b₁
  pH {b₀ y} h := match y with
    | ⟨Sum.inl _⟩ => h.hom
    | ⟨Sum.inr _⟩ => h.1.hom
  pK {y b₁} k := match y with
    | ⟨Sum.inl _⟩ => k.1.hom
    | ⟨Sum.inr _⟩ => k.hom
  hL {b₀' b₀ y} u h := match y, h with
    | ⟨Sum.inl _⟩, h => fiberHomComp u h
    | ⟨Sum.inr b₁⟩, h =>
      ⟨fiberCompCross u h.1, fun heq => by
        obtain ⟨hb, hh⟩ := hDisc a₀ b₀' b₀ u.hom u.map_eq
        have hfeq : b₀' = b₀ := Subtype.ext hb
        have hEq : (⟨b₀, b₁, h.1.hom, h.1.map_eq⟩ : MorphLift f α) =
            ⟨b₀', b₁, (fiberCompCross u h.1).hom, (fiberCompCross u h.1).map_eq⟩ :=
          morphLift_ext hfeq.symm rfl (by dsimp [fiberCompCross]; rw [hh]; simp)
        exact h.2 (hEq.trans heq)⟩
  hR {b₀ y y'} h v := by
    cases y with | mk y =>
    cases y' with | mk y' =>
    have hy : y = y' := Discrete.eq_of_hom v
    subst hy; exact h
  kL {y' y b₁} v k := by
    cases y with | mk y =>
    cases y' with | mk y' =>
    have hy : y' = y := Discrete.eq_of_hom v
    subst hy; exact k
  kR {y b₁ b₁'} k w := match y, k with
    | ⟨Sum.inl b₀⟩, k =>
      ⟨crossCompFiber k.1 w, by
        obtain ⟨hb, hh⟩ := hDisc a₁ b₁ b₁' w.hom w.map_eq
        have hfeq : b₁ = b₁' := Subtype.ext hb
        have hEq : (⟨b₀, b₁', (crossCompFiber k.1 w).hom, (crossCompFiber k.1 w).map_eq⟩ :
            MorphLift f α) = ⟨b₀, b₁, k.1.hom, k.1.map_eq⟩ :=
          morphLift_ext rfl hfeq.symm (by dsimp [crossCompFiber]; rw [hh]; simp)
        exact hEq.trans k.2⟩
    | ⟨Sum.inr _⟩, k => fiberHomComp k w
  pH_hL {b₀' b₀ y} u h := by cases y with | mk y => cases y <;> rfl
  pH_hR {b₀ y y'} h v := by
    cases y with | mk y =>
    cases y' with | mk y' =>
    have hy : y = y' := Discrete.eq_of_hom v
    subst hy
    have hv : v = 𝟙 _ := discrete_hom_eq _ _
    subst hv
    cases y <;> exact (Category.comp_id _).symm
  pK_kL {y' y b₁} v k := by
    cases y with | mk y =>
    cases y' with | mk y' =>
    have hy : y' = y := Discrete.eq_of_hom v
    subst hy
    have hv : v = 𝟙 _ := discrete_hom_eq _ _
    subst hv
    cases y' <;> exact (Category.id_comp _).symm
  pK_kR {y b₁ b₁'} k w := by cases y with | mk y => cases y <;> rfl
  hL_id {b₀ y} h := by
    cases y with | mk y =>
    cases y
    · exact fiberHom_ext (Category.id_comp _)
    · exact Subtype.ext (arrowCross_ext (Category.id_comp _))
  hL_comp {b₀'' b₀' b₀ y} u v h := by
    cases y with | mk y =>
    cases y
    · exact fiberHom_ext (Category.assoc _ _ _)
    · exact Subtype.ext (arrowCross_ext (Category.assoc _ _ _))
  hR_id {b₀ y} h := by cases y with | mk y => rfl
  hR_comp {b₀ y y' y''} h u v := by
    cases y with | mk y =>
    cases y' with | mk y' =>
    cases y'' with | mk y'' =>
    have h1 := Discrete.eq_of_hom u; have h2 := Discrete.eq_of_hom v
    subst h1; subst h2; rfl
  hLR {b₀' b₀ y y'} u h v := by
    cases y with | mk y =>
    cases y' with | mk y' =>
    have h1 := Discrete.eq_of_hom v; subst h1; rfl
  kL_id {y b₁} k := by cases y with | mk y => rfl
  kL_comp {y'' y' y b₁} u v k := by
    cases y with | mk y =>
    cases y' with | mk y' =>
    cases y'' with | mk y'' =>
    have h1 := Discrete.eq_of_hom u; have h2 := Discrete.eq_of_hom v
    subst h1; subst h2; rfl
  kR_id {y b₁} k := by
    cases y with | mk y =>
    cases y
    · exact Subtype.ext (arrowCross_ext (Category.comp_id _))
    · exact fiberHom_ext (Category.comp_id _)
  kR_comp {y b₁ b₁' b₁''} k u v := by
    cases y with | mk y =>
    cases y
    · exact Subtype.ext (arrowCross_ext (Category.assoc _ _ _).symm)
    · exact fiberHom_ext (Category.assoc _ _ _).symm
  kLR {y' y b₁ b₁'} v k w := by
    cases y with | mk y =>
    cases y' with | mk y' =>
    have h1 := Discrete.eq_of_hom v; subst h1; rfl

private lemma subsingleton_morphLift_of_strong {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3)
    (hPres : ∀ E : Over (Cat.of (↑B × Fin 3)), IsComposite E → IsComposite (Pi3.obj E))
    (hDisc : ∀ (a : ↑A) (b₀ b₁ : Fiber f a) (β : b₀.1 ⟶ b₁.1),
      f.toFunctor.map β = eqToHom (b₀.2.trans b₁.2.symm) → ∃ h : b₀.1 = b₁.1, β = eqToHom h)
    {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁) (hNonId : ∀ h : a₀ = a₁, α ≠ eqToHom h) :
    Subsingleton (MorphLift f α) := by
  refine ⟨fun l₁ l₂ => ?_⟩
  by_contra hne
  let D := twoLiftProfData f α l₁ hDisc
  let E := mkComposite D
  have hBij := (isComposite_iff_bijective (Pi3.obj E)).mp (hPres E (isComposite_mkComposite D))
  let S₀ : Over.mk (fiberToB3 f a₀ 0) ⟶ E :=
    mkCompSec0 D a₀ (𝟭 (FiberCat f a₀)) (fun _ => rfl) (fun u => eqToHom_rfl_wrap u.hom)
  let S₂ : Over.mk (fiberToB3 f a₁ 2) ⟶ E :=
    mkCompSec2 D a₁ (𝟭 (FiberCat f a₁)) (fun _ => rfl) (fun u => eqToHom_rfl_wrap u.hom)
  let s₀ := (pi3ObjEquiv adj3 E a₀ 0).symm S₀
  let s₂ := (pi3ObjEquiv adj3 E a₁ 2).symm S₂
  have hS0 : pi3ObjEquiv adj3 E a₀ 0 s₀ = S₀ := Equiv.apply_symm_apply _ _
  have hS2 : pi3ObjEquiv adj3 E a₁ 2 s₂ = S₂ := Equiv.apply_symm_apply _ _
  let appM : ∀ {b₀ : Fiber f a₀} {b₁ : Fiber f a₁}, ArrowCross f α b₀ b₁ →
      (S₀.left.toFunctor.obj (fiberCatObj f a₀ b₀) ⟶
        S₂.left.toFunctor.obj (fiberCatObj f a₁ b₁)) := fun {b₀ b₁} c =>
    if hc : (⟨b₀, b₁, c.hom, c.map_eq⟩ : MorphLift f α) = l₁ then
      Quot.mk (HKRel D b₀ b₁) ⟨⟨Sum.inl b₀⟩, fiberHomId b₀, ⟨c, hc⟩⟩
    else
      Quot.mk (HKRel D b₀ b₁) ⟨⟨Sum.inr b₁⟩, ⟨c, hc⟩, fiberHomId b₁⟩
  let M : MorphSection f E α (by decide : (0 : Fin 3) ≤ 2) S₀ S₂ :=
    { app := appM
      map_over := fun {b₀ b₁} c => by
        by_cases hc : (⟨b₀, b₁, c.hom, c.map_eq⟩ : MorphLift f α) = l₁
        · have happ : appM c = Quot.mk (HKRel D b₀ b₁) ⟨⟨Sum.inl b₀⟩, fiberHomId b₀, ⟨c, hc⟩⟩ :=
            dif_pos hc
          refine (congrArg E.hom.toFunctor.map happ).trans ?_
          change (𝟙 b₀.1 ≫ c.hom, homOfLE (by decide : (0 : Fin 3) ≤ 2)) = _
          rw [Category.id_comp]
          exact eqToHom_rfl_wrap (C := ↑B × Fin 3) (x := (b₀.1, 0)) (y := (b₁.1, 2))
            (c.hom, homOfLE (by decide : (0 : Fin 3) ≤ 2))
        · have happ : appM c = Quot.mk (HKRel D b₀ b₁) ⟨⟨Sum.inr b₁⟩, ⟨c, hc⟩, fiberHomId b₁⟩ :=
            dif_neg hc
          refine (congrArg E.hom.toFunctor.map happ).trans ?_
          change (c.hom ≫ 𝟙 b₁.1, homOfLE (by decide : (0 : Fin 3) ≤ 2)) = _
          rw [Category.comp_id]
          exact eqToHom_rfl_wrap (C := ↑B × Fin 3) (x := (b₀.1, 0)) (y := (b₁.1, 2))
            (c.hom, homOfLE (by decide : (0 : Fin 3) ≤ 2))
      nat_left := fun u c => mc_nat_left_discrete hDisc appM u c
      nat_right := fun c v => mc_nat_right_discrete hDisc appM c v }
  let M' : MorphSection f E α (by decide : (0 : Fin 3) ≤ 2)
      (pi3ObjEquiv adj3 E a₀ 0 s₀) (pi3ObjEquiv adj3 E a₁ 2 s₂) := by
    rw [hS0, hS2]; exact M
  let m := (pi3HomEquiv adj3 E α (by decide : (0 : Fin 3) ≤ 2) s₀ s₂).symm M'
  obtain ⟨c, hc⟩ := (hBij s₀.1 s₂.1 (congrArg _root_.Prod.snd s₀.2)
    (congrArg _root_.Prod.snd s₂.2)).2 m.1
  induction c using Quot.ind with
  | _ g =>
    have hg : g.fst ≫ g.snd = m.1 := hc
    obtain ⟨hm₁, hm₂, hα⟩ := coendGen_unpack g (by rw [hg]; exact m.2)
    let a' := ((Pi3.obj E).hom.toFunctor.obj g.mid).1
    let s₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a', 1) } :=
      ⟨g.mid, _root_.Prod.ext rfl g.mid_deg⟩
    let α₁ : a₀ ⟶ a' :=
      eqToHom (congrArg _root_.Prod.fst s₀.2).symm ≫ ((Pi3.obj E).hom.toFunctor.map g.fst).1
    let α₂ : a' ⟶ a₁ :=
      ((Pi3.obj E).hom.toFunctor.map g.snd).1 ≫ eqToHom (congrArg _root_.Prod.fst s₂.2)
    let S₁ := pi3ObjEquiv adj3 E a' 1 s₁
    let M₁ := pi3HomEquiv adj3 E α₁ (by decide : (0 : Fin 3) ≤ 1) s₀ s₁ ⟨g.fst, hm₁⟩
    let M₂ := pi3HomEquiv adj3 E α₂ (by decide : (1 : Fin 3) ≤ 2) s₁ s₂ ⟨g.snd, hm₂⟩
    obtain ⟨b₁', c₁, c₂, hc12⟩ := exists_lift_of_adj3 adj3 α₁ α₂
      (⟨l₁.hom, by rw [hα, l₁.map_eq]⟩ : ArrowCross f (α₁ ≫ α₂) l₁.dom l₁.cod)
    obtain ⟨b₂', d₁, d₂, hd12⟩ := exists_lift_of_adj3 adj3 α₁ α₂
      (⟨l₂.hom, by rw [hα, l₂.map_eq]⟩ : ArrowCross f (α₁ ≫ α₂) l₂.dom l₂.cod)
    obtain ⟨⟨y₁⟩, hy₁, hpy₁⟩ := mcSec1_in1 D S₁ b₁'
    have hS0l1 : (pi3ObjEquiv adj3 E a₀ 0 s₀).left.toFunctor.obj (fiberCatObj f a₀ l₁.dom) =
        MCObj.in0 l₁.dom := by rw [hS0]; rfl
    have hS2l1 : (pi3ObjEquiv adj3 E a₁ 2 s₂).left.toFunctor.obj (fiberCatObj f a₁ l₁.cod) =
        MCObj.in2 l₁.cod := by rw [hS2]; rfl
    have hS0l2 : (pi3ObjEquiv adj3 E a₀ 0 s₀).left.toFunctor.obj (fiberCatObj f a₀ l₂.dom) =
        MCObj.in0 l₂.dom := by rw [hS0]; rfl
    have hS2l2 : (pi3ObjEquiv adj3 E a₁ 2 s₂).left.toFunctor.obj (fiberCatObj f a₁ l₂.cod) =
        MCObj.in2 l₂.cod := by rw [hS2]; rfl
    cases y₁ with
    | inl x₀ =>
      have ha' : a' = a₀ := by
        have hp : x₀.1 = b₁'.1 := hpy₁
        rw [← b₁'.2, ← hp, x₀.2]
      obtain ⟨h1, hp0, hp1_obj, hp1⟩ := mcMorph_01_proj D M₁ c₁ hS0l1 hy₁
      have hα₁ : α₁ = eqToHom ha'.symm := by
        refine arrowCross_eq_eqToHom c₁ ha'.symm ?_
        exact map_eq_of_proj f hp0 hp1_obj hp1 (l₁.dom.2.trans x₀.2.symm) h1.map_eq
      obtain ⟨⟨y₂⟩, hy₂, hpy₂⟩ := mcSec1_in1 D S₁ b₂'
      cases y₂ with
      | inl x₀' =>
        obtain ⟨hd1, hpd0, hpx0', hpd1⟩ := mcMorph_01_proj D M₁ d₁ hS0l2 hy₂
        obtain ⟨kd2, hpx0'', _, hpd2⟩ := mcMorph_12_proj D M₂ d₂ hy₂ hS2l2
        obtain ⟨hb, hh⟩ := hDisc a₀ l₂.dom x₀' hd1.hom hd1.map_eq
        have hdom : l₂.dom = x₀' := Subtype.ext hb
        have hEq2 : l₂ = l₁ := by
          rw [← kd2.2]
          refine morphLift_ext hdom rfl ?_
          have h1' : d₁.hom = eqToHom hb ≫ eqToHom hpx0' := by
            have h3 : d₁.hom = eqToHom hpd0.symm ≫ hd1.hom ≫ eqToHom hpx0' :=
              eqToHom_cancel_of_eq hpd0 hpx0'.symm hpd1
            have h4 : eqToHom hpd0.symm ≫ hd1.hom ≫ eqToHom hpx0' =
                eqToHom hb ≫ eqToHom hpx0' :=
              (congrArg (fun t => eqToHom hpd0.symm ≫ t ≫ eqToHom hpx0') hh).trans
                (Category.id_comp _)
            exact h3.trans h4
          have h2' : kd2.1.hom = eqToHom hpx0'' ≫ d₂.hom := by
            have h3 : kd2.1.hom = eqToHom hpx0'' ≫ d₂.hom ≫ eqToHom rfl := hpd2
            simpa using h3
          have hd12' : d₁.hom ≫ d₂.hom = l₂.hom := hd12
          change l₂.hom = eqToHom (congrArg Subtype.val hdom) ≫ kd2.1.hom ≫ eqToHom rfl
          rw [← hd12', h1', h2']
          exact hom_assoc_id hb hpx0' d₂.hom
        exact hne hEq2.symm
      | inr x₁' =>
        have ha1 : a' = a₁ := by
          have hp : x₁'.1 = b₂'.1 := hpy₂
          rw [← b₂'.2, ← hp, x₁'.2]
        obtain ⟨kd2, hpk0, hpk1, hpd2⟩ := mcMorph_12_proj D M₂ d₂ hy₂ hS2l2
        have hα₂ : α₂ = eqToHom ha1 := by
          refine arrowCross_eq_eqToHom d₂ ha1 ?_
          exact map_eq_of_proj f hpk0 hpk1 hpd2 (x₁'.2.trans l₂.cod.2.symm) kd2.map_eq
        have hα' : α₁ ≫ α₂ = α := hα
        exact hNonId (ha'.symm.trans ha1) (by rw [← hα', hα₁, hα₂, eqToHom_trans])
    | inr x₁ =>
      obtain ⟨h1, _, hpx1, hp1⟩ := mcMorph_01_proj D M₁ c₁ hS0l1 hy₁
      obtain ⟨k2, hpx1', hpk2, hp2⟩ := mcMorph_12_proj D M₂ c₂ hy₁ hS2l1
      obtain ⟨hb, hh⟩ := hDisc a₁ x₁ l₁.cod k2.hom k2.map_eq
      have hcod : x₁ = l₁.cod := Subtype.ext hb
      apply h1.2
      refine morphLift_ext rfl hcod ?_
      have h1' : h1.1.hom = c₁.hom ≫ eqToHom hpx1.symm := by
        have h3 : h1.1.hom = eqToHom rfl ≫ c₁.hom ≫ eqToHom hpx1.symm := hp1
        simpa using h3
      have h2' : c₂.hom = eqToHom hpx1'.symm ≫ eqToHom hb := by
        have h3 : c₂.hom = eqToHom hpx1'.symm ≫ k2.hom ≫ eqToHom hpk2 :=
          eqToHom_cancel_of_eq hpx1' hpk2.symm hp2
        have h4 : eqToHom hpx1'.symm ≫ k2.hom ≫ eqToHom hpk2 =
            eqToHom hpx1'.symm ≫ eqToHom hb :=
          (congrArg (fun t => eqToHom hpx1'.symm ≫ t ≫ eqToHom hpk2) hh).trans
            (congrArg (eqToHom hpx1'.symm ≫ ·) (Category.comp_id _))
        exact h3.trans h4
      have hc12' : c₁.hom ≫ c₂.hom = l₁.hom := hc12
      change h1.1.hom = eqToHom rfl ≫ l₁.hom ≫ eqToHom (congrArg Subtype.val hcod).symm
      rw [← hc12', h1', h2']
      exact hom_assoc_cancel c₁.hom hpx1 hb

private def singletonDomProfData {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    (l₁ : MorphLift f α) : ProfData B where
  C0 := FiberCat f a₀
  C1 := Discrete PUnit
  C2 := FiberCat f a₁
  cat0 := fiberCatInst f a₀
  cat1 := inferInstance
  cat2 := fiberCatInst f a₁
  p0 := fiberForget f a₀
  p1 := (Functor.const (Discrete PUnit)).obj l₁.dom.1
  p2 := fiberForget f a₁
  H b₀ _ := FiberHom f a₀ b₀ l₁.dom
  K _ b₁ := ArrowCross f α l₁.dom b₁
  pH h := h.hom
  pK k := k.hom
  hL u h := fiberHomComp u h
  hR h _ := h
  kL _ k := k
  kR k w := crossCompFiber k w
  pH_hL _ _ := rfl
  pH_hR _ _ := (Category.comp_id _).symm
  pK_kL _ _ := (Category.id_comp _).symm
  pK_kR _ _ := rfl
  hL_id _ := fiberHom_ext (Category.id_comp _)
  hL_comp _ _ _ := fiberHom_ext (Category.assoc _ _ _)
  hR_id _ := rfl
  hR_comp _ _ _ := rfl
  hLR _ _ _ := rfl
  kL_id _ := rfl
  kL_comp _ _ _ := rfl
  kR_id _ := arrowCross_ext (Category.comp_id _)
  kR_comp _ _ _ := arrowCross_ext (Category.assoc _ _ _).symm
  kLR _ _ _ := rfl

private lemma subsingleton_dom_fiber_of_strong {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3)
    (hPres : ∀ E : Over (Cat.of (↑B × Fin 3)), IsComposite E → IsComposite (Pi3.obj E))
    (hDisc : ∀ (a : ↑A) (b₀ b₁ : Fiber f a) (β : b₀.1 ⟶ b₁.1),
      f.toFunctor.map β = eqToHom (b₀.2.trans b₁.2.symm) → ∃ h : b₀.1 = b₁.1, β = eqToHom h)
    {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁) (l₁ : MorphLift f α) (hSub : Subsingleton (MorphLift f α)) :
    Subsingleton (Fiber f a₀) := by
  refine ⟨fun x₀ y₀ => ?_⟩
  suffices hAll : ∀ b₀ : Fiber f a₀, b₀ = l₁.dom from (hAll x₀).trans (hAll y₀).symm
  intro b₀'
  let D := singletonDomProfData f α l₁
  let E := mkComposite D
  have hBij := (isComposite_iff_bijective (Pi3.obj E)).mp (hPres E (isComposite_mkComposite D))
  let S₀ : Over.mk (fiberToB3 f a₀ 0) ⟶ E :=
    mkCompSec0 D a₀ (𝟭 (FiberCat f a₀)) (fun _ => rfl) (fun u => eqToHom_rfl_wrap u.hom)
  let S₂ : Over.mk (fiberToB3 f a₁ 2) ⟶ E :=
    mkCompSec2 D a₁ (𝟭 (FiberCat f a₁)) (fun _ => rfl) (fun u => eqToHom_rfl_wrap u.hom)
  let s₀ := (pi3ObjEquiv adj3 E a₀ 0).symm S₀
  let s₂ := (pi3ObjEquiv adj3 E a₁ 2).symm S₂
  have hS0 : pi3ObjEquiv adj3 E a₀ 0 s₀ = S₀ := Equiv.apply_symm_apply _ _
  have hS2 : pi3ObjEquiv adj3 E a₁ 2 s₂ = S₂ := Equiv.apply_symm_apply _ _
  let appM : ∀ {b₀ : Fiber f a₀} {b₁ : Fiber f a₁}, ArrowCross f α b₀ b₁ →
      (S₀.left.toFunctor.obj (fiberCatObj f a₀ b₀) ⟶
        S₂.left.toFunctor.obj (fiberCatObj f a₁ b₁)) := fun {b₀ b₁} c =>
    have hdom : b₀ = l₁.dom :=
      congrArg MorphLift.dom (hSub.elim ⟨b₀, b₁, c.hom, c.map_eq⟩ l₁)
    Quot.mk (HKRel D b₀ b₁) ⟨⟨()⟩,
      ⟨eqToHom (congrArg Subtype.val hdom), by subst hdom; simp⟩,
      ⟨eqToHom (congrArg Subtype.val hdom.symm) ≫ c.hom, by subst hdom; simp [c.map_eq]⟩⟩
  let M : MorphSection f E α (by decide : (0 : Fin 3) ≤ 2) S₀ S₂ :=
    { app := appM
      map_over := fun {b₀ b₁} c => by
        have hdom : b₀ = l₁.dom :=
          congrArg MorphLift.dom (hSub.elim ⟨b₀, b₁, c.hom, c.map_eq⟩ l₁)
        change (eqToHom (congrArg Subtype.val hdom) ≫
          (eqToHom (congrArg Subtype.val hdom.symm) ≫ c.hom), homOfLE _) = _
        rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
        exact eqToHom_rfl_wrap (C := ↑B × Fin 3) (x := (b₀.1, 0)) (y := (b₁.1, 2))
          (c.hom, homOfLE (by decide : (0 : Fin 3) ≤ 2))
      nat_left := fun u c => mc_nat_left_discrete hDisc appM u c
      nat_right := fun c v => mc_nat_right_discrete hDisc appM c v }
  let M' : MorphSection f E α (by decide : (0 : Fin 3) ≤ 2)
      (pi3ObjEquiv adj3 E a₀ 0 s₀) (pi3ObjEquiv adj3 E a₁ 2 s₂) := by
    rw [hS0, hS2]; exact M
  let m := (pi3HomEquiv adj3 E α (by decide : (0 : Fin 3) ≤ 2) s₀ s₂).symm M'
  obtain ⟨c, hc⟩ := (hBij s₀.1 s₂.1 (congrArg _root_.Prod.snd s₀.2)
    (congrArg _root_.Prod.snd s₂.2)).2 m.1
  induction c using Quot.ind with
  | _ g =>
    have hg : g.fst ≫ g.snd = m.1 := hc
    obtain ⟨_, _, hα⟩ := coendGen_unpack g (by rw [hg]; exact m.2)
    let a' := ((Pi3.obj E).hom.toFunctor.obj g.mid).1
    let s₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a', 1) } :=
      ⟨g.mid, _root_.Prod.ext rfl g.mid_deg⟩
    let α₁ : a₀ ⟶ a' :=
      eqToHom (congrArg _root_.Prod.fst s₀.2).symm ≫ ((Pi3.obj E).hom.toFunctor.map g.fst).1
    let α₂ : a' ⟶ a₁ :=
      ((Pi3.obj E).hom.toFunctor.map g.snd).1 ≫ eqToHom (congrArg _root_.Prod.fst s₂.2)
    let S₁ := pi3ObjEquiv adj3 E a' 1 s₁
    obtain ⟨b', _, _, _⟩ := exists_lift_of_adj3 adj3 α₁ α₂
      (⟨l₁.hom, by rw [hα, l₁.map_eq]⟩ : ArrowCross f (α₁ ≫ α₂) l₁.dom l₁.cod)
    obtain ⟨_, _, hpy⟩ := mcSec1_in1 D S₁ b'
    have ha' : a' = a₀ := by
      have hp : l₁.dom.1 = b'.1 := hpy
      rw [← b'.2, ← hp, l₁.dom.2]
    let S₁' := pi3ObjEquiv adj3 E a₀ 1 ⟨g.mid, _root_.Prod.ext ha' g.mid_deg⟩
    obtain ⟨_, _, hpy'⟩ := mcSec1_in1 D S₁' b₀'
    have hp' : l₁.dom.1 = b₀'.1 := hpy'
    exact Subtype.ext hp'.symm

private def singletonCodProfData {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    (l₁ : MorphLift f α) : ProfData B where
  C0 := FiberCat f a₀
  C1 := Discrete PUnit
  C2 := FiberCat f a₁
  cat0 := fiberCatInst f a₀
  cat1 := inferInstance
  cat2 := fiberCatInst f a₁
  p0 := fiberForget f a₀
  p1 := (Functor.const (Discrete PUnit)).obj l₁.cod.1
  p2 := fiberForget f a₁
  H b₀ _ := ArrowCross f α b₀ l₁.cod
  K _ b₁ := FiberHom f a₁ l₁.cod b₁
  pH h := h.hom
  pK k := k.hom
  hL u h := fiberCompCross u h
  hR h _ := h
  kL _ k := k
  kR k w := fiberHomComp k w
  pH_hL _ _ := rfl
  pH_hR _ _ := (Category.comp_id _).symm
  pK_kL _ _ := (Category.id_comp _).symm
  pK_kR _ _ := rfl
  hL_id _ := arrowCross_ext (Category.id_comp _)
  hL_comp _ _ _ := arrowCross_ext (Category.assoc _ _ _)
  hR_id _ := rfl
  hR_comp _ _ _ := rfl
  hLR _ _ _ := rfl
  kL_id _ := rfl
  kL_comp _ _ _ := rfl
  kR_id _ := fiberHom_ext (Category.comp_id _)
  kR_comp _ _ _ := fiberHom_ext (Category.assoc _ _ _).symm
  kLR _ _ _ := rfl

private lemma subsingleton_cod_fiber_of_strong {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3)
    (hPres : ∀ E : Over (Cat.of (↑B × Fin 3)), IsComposite E → IsComposite (Pi3.obj E))
    (hDisc : ∀ (a : ↑A) (b₀ b₁ : Fiber f a) (β : b₀.1 ⟶ b₁.1),
      f.toFunctor.map β = eqToHom (b₀.2.trans b₁.2.symm) → ∃ h : b₀.1 = b₁.1, β = eqToHom h)
    {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁) (l₁ : MorphLift f α) (hSub : Subsingleton (MorphLift f α)) :
    Subsingleton (Fiber f a₁) := by
  refine ⟨fun x₁ y₁ => ?_⟩
  suffices hAll : ∀ b₁ : Fiber f a₁, b₁ = l₁.cod from (hAll x₁).trans (hAll y₁).symm
  intro b₁'
  let D := singletonCodProfData f α l₁
  let E := mkComposite D
  have hBij := (isComposite_iff_bijective (Pi3.obj E)).mp (hPres E (isComposite_mkComposite D))
  let S₀ : Over.mk (fiberToB3 f a₀ 0) ⟶ E :=
    mkCompSec0 D a₀ (𝟭 (FiberCat f a₀)) (fun _ => rfl) (fun u => eqToHom_rfl_wrap u.hom)
  let S₂ : Over.mk (fiberToB3 f a₁ 2) ⟶ E :=
    mkCompSec2 D a₁ (𝟭 (FiberCat f a₁)) (fun _ => rfl) (fun u => eqToHom_rfl_wrap u.hom)
  let s₀ := (pi3ObjEquiv adj3 E a₀ 0).symm S₀
  let s₂ := (pi3ObjEquiv adj3 E a₁ 2).symm S₂
  have hS0 : pi3ObjEquiv adj3 E a₀ 0 s₀ = S₀ := Equiv.apply_symm_apply _ _
  have hS2 : pi3ObjEquiv adj3 E a₁ 2 s₂ = S₂ := Equiv.apply_symm_apply _ _
  let appM : ∀ {b₀ : Fiber f a₀} {b₁ : Fiber f a₁}, ArrowCross f α b₀ b₁ →
      (S₀.left.toFunctor.obj (fiberCatObj f a₀ b₀) ⟶
        S₂.left.toFunctor.obj (fiberCatObj f a₁ b₁)) := fun {b₀ b₁} c =>
    have hcod : b₁ = l₁.cod :=
      congrArg MorphLift.cod (hSub.elim ⟨b₀, b₁, c.hom, c.map_eq⟩ l₁)
    Quot.mk (HKRel D b₀ b₁) ⟨⟨()⟩,
      ⟨c.hom ≫ eqToHom (congrArg Subtype.val hcod), by subst hcod; simp [c.map_eq]⟩,
      ⟨eqToHom (congrArg Subtype.val hcod.symm), by subst hcod; simp⟩⟩
  let M : MorphSection f E α (by decide : (0 : Fin 3) ≤ 2) S₀ S₂ :=
    { app := appM
      map_over := fun {b₀ b₁} c => by
        have hcod : b₁ = l₁.cod :=
          congrArg MorphLift.cod (hSub.elim ⟨b₀, b₁, c.hom, c.map_eq⟩ l₁)
        change ((c.hom ≫ eqToHom (congrArg Subtype.val hcod)) ≫
          eqToHom (congrArg Subtype.val hcod.symm), homOfLE _) = _
        rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        exact eqToHom_rfl_wrap (C := ↑B × Fin 3) (x := (b₀.1, 0)) (y := (b₁.1, 2))
          (c.hom, homOfLE (by decide : (0 : Fin 3) ≤ 2))
      nat_left := fun u c => mc_nat_left_discrete hDisc appM u c
      nat_right := fun c v => mc_nat_right_discrete hDisc appM c v }
  let M' : MorphSection f E α (by decide : (0 : Fin 3) ≤ 2)
      (pi3ObjEquiv adj3 E a₀ 0 s₀) (pi3ObjEquiv adj3 E a₁ 2 s₂) := by
    rw [hS0, hS2]; exact M
  let m := (pi3HomEquiv adj3 E α (by decide : (0 : Fin 3) ≤ 2) s₀ s₂).symm M'
  obtain ⟨c, hc⟩ := (hBij s₀.1 s₂.1 (congrArg _root_.Prod.snd s₀.2)
    (congrArg _root_.Prod.snd s₂.2)).2 m.1
  induction c using Quot.ind with
  | _ g =>
    have hg : g.fst ≫ g.snd = m.1 := hc
    obtain ⟨_, _, hα⟩ := coendGen_unpack g (by rw [hg]; exact m.2)
    let a' := ((Pi3.obj E).hom.toFunctor.obj g.mid).1
    let s₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a', 1) } :=
      ⟨g.mid, _root_.Prod.ext rfl g.mid_deg⟩
    let α₁ : a₀ ⟶ a' :=
      eqToHom (congrArg _root_.Prod.fst s₀.2).symm ≫ ((Pi3.obj E).hom.toFunctor.map g.fst).1
    let α₂ : a' ⟶ a₁ :=
      ((Pi3.obj E).hom.toFunctor.map g.snd).1 ≫ eqToHom (congrArg _root_.Prod.fst s₂.2)
    let S₁ := pi3ObjEquiv adj3 E a' 1 s₁
    obtain ⟨b', _, _, _⟩ := exists_lift_of_adj3 adj3 α₁ α₂
      (⟨l₁.hom, by rw [hα, l₁.map_eq]⟩ : ArrowCross f (α₁ ≫ α₂) l₁.dom l₁.cod)
    obtain ⟨_, _, hpy⟩ := mcSec1_in1 D S₁ b'
    have ha' : a' = a₁ := by
      have hp : l₁.cod.1 = b'.1 := hpy
      rw [← b'.2, ← hp, l₁.cod.2]
    let S₁' := pi3ObjEquiv adj3 E a₁ 1 ⟨g.mid, _root_.Prod.ext ha' g.mid_deg⟩
    obtain ⟨_, _, hpy'⟩ := mcSec1_in1 D S₁' b₁'
    have hp' : l₁.cod.1 = b₁'.1 := hpy'
    exact Subtype.ext hp'.symm

/-- Full necessity direction: `IsStrongPiProf f → StrongCond f`. -/
private lemma isStrongPiProf_imp_strongCond {B A : Cat.{0, 0}} (f : B ⟶ A)
    (hStrong : IsStrongPiProf f) : StrongCond f := by
  obtain ⟨Pi3, ⟨adj3⟩, hPres⟩ := hStrong
  have hDisc := fiber_discrete_of_strong adj3 hPres
  refine ⟨fun a => ⟨fiber_finite_of_strong adj3 hPres hDisc a, hDisc a⟩, ?_, ?_⟩
  · intro a₀ a₁ α hNonId ⟨l₁⟩
    have hSub := subsingleton_morphLift_of_strong adj3 hPres hDisc α hNonId
    exact ⟨hSub, subsingleton_dom_fiber_of_strong adj3 hPres hDisc α l₁ hSub,
      subsingleton_cod_fiber_of_strong adj3 hPres hDisc α l₁ hSub⟩
  · intro a₀ a₁ α hEmpty
    exact cond3_of_strong adj3 hPres α hEmpty

/-! ### Section 4: Sufficiency (`StrongCond f → IsStrongPiProf f`) and Counterexample -/

private lemma id_eq_eqToHom_conj {C : Type*} [Category C] {x y : C} (h : x = y) :
    𝟙 x = eqToHom h ≫ 𝟙 y ≫ eqToHom h.symm := by
  subst h; simp

private lemma nat_left_discrete {B A : Cat.{0, 0}} {f : B ⟶ A}
    {E : Over (Cat.of (↑B × Fin 3))} {a₀ a₁ : ↑A} {α : a₀ ⟶ a₁} {i j : Fin 3}
    (hDisc : ∀ (a : ↑A) (b₀ b₁ : Fiber f a) (β : b₀.1 ⟶ b₁.1),
      f.toFunctor.map β = eqToHom (b₀.2.trans b₁.2.symm) → ∃ h : b₀.1 = b₁.1, β = eqToHom h)
    {S₀ : Over.mk (fiberToB3 f a₀ i) ⟶ E} {S₁ : Over.mk (fiberToB3 f a₁ j) ⟶ E}
    (app : ∀ {b₀ : Fiber f a₀} {b₁ : Fiber f a₁}, ArrowCross f α b₀ b₁ →
      (S₀.left.toFunctor.obj (fiberCatObj f a₀ b₀) ⟶
        S₁.left.toFunctor.obj (fiberCatObj f a₁ b₁)))
    {b₀ b₀' : Fiber f a₀} {b₁ : Fiber f a₁}
    (u : FiberHom f a₀ b₀ b₀') (c : ArrowCross f α b₀' b₁) :
    S₀.left.toFunctor.map (fiberCatHom f a₀ u) ≫ app c = app (fiberCompCross u c) := by
  obtain ⟨hb, hh⟩ := hDisc a₀ b₀ b₀' u.hom u.map_eq
  have hfeq : b₀ = b₀' := Subtype.ext hb; subst hfeq
  have hu : u = ⟨𝟙 b₀.1, by simp⟩ := fiberHom_ext (hh.trans (eqToHom_refl _ _)); subst hu
  have hc : fiberCompCross (⟨𝟙 b₀.1, by simp⟩ : FiberHom f a₀ b₀ b₀) c = c :=
    arrowCross_ext (Category.id_comp _)
  rw [hc]
  have hid : S₀.left.toFunctor.map (fiberCatHom f a₀ ⟨𝟙 b₀.1, by simp⟩) =
      𝟙 (S₀.left.toFunctor.obj (fiberCatObj f a₀ b₀)) := S₀.left.toFunctor.map_id _
  rw [hid, Category.id_comp]

private lemma nat_right_discrete {B A : Cat.{0, 0}} {f : B ⟶ A}
    {E : Over (Cat.of (↑B × Fin 3))} {a₀ a₁ : ↑A} {α : a₀ ⟶ a₁} {i j : Fin 3}
    (hDisc : ∀ (a : ↑A) (b₀ b₁ : Fiber f a) (β : b₀.1 ⟶ b₁.1),
      f.toFunctor.map β = eqToHom (b₀.2.trans b₁.2.symm) → ∃ h : b₀.1 = b₁.1, β = eqToHom h)
    {S₀ : Over.mk (fiberToB3 f a₀ i) ⟶ E} {S₁ : Over.mk (fiberToB3 f a₁ j) ⟶ E}
    (app : ∀ {b₀ : Fiber f a₀} {b₁ : Fiber f a₁}, ArrowCross f α b₀ b₁ →
      (S₀.left.toFunctor.obj (fiberCatObj f a₀ b₀) ⟶
        S₁.left.toFunctor.obj (fiberCatObj f a₁ b₁)))
    {b₀ : Fiber f a₀} {b₁ b₁' : Fiber f a₁}
    (c : ArrowCross f α b₀ b₁) (v : FiberHom f a₁ b₁ b₁') :
    app c ≫ S₁.left.toFunctor.map (fiberCatHom f a₁ v) = app (crossCompFiber c v) := by
  obtain ⟨hb, hh⟩ := hDisc a₁ b₁ b₁' v.hom v.map_eq
  have hfeq : b₁ = b₁' := Subtype.ext hb; subst hfeq
  have hv : v = ⟨𝟙 b₁.1, by simp⟩ := fiberHom_ext (hh.trans (eqToHom_refl _ _)); subst hv
  have hc : crossCompFiber c (⟨𝟙 b₁.1, by simp⟩ : FiberHom f a₁ b₁ b₁) = c :=
    arrowCross_ext (Category.comp_id _)
  rw [hc]
  have hid : S₁.left.toFunctor.map (fiberCatHom f a₁ ⟨𝟙 b₁.1, by simp⟩) =
      𝟙 (S₁.left.toFunctor.obj (fiberCatObj f a₁ b₁)) := S₁.left.toFunctor.map_id _
  rw [hid, Category.comp_id]

private def mkEmptySec1 {B A : Cat.{0, 0}} (f : B ⟶ A) (E : Over (Cat.of (↑B × Fin 3)))
    (a' : ↑A) (hE : IsEmpty (Fiber f a')) : Over.mk (fiberToB3 f a' 1) ⟶ E :=
  Over.homMk (Functor.toCatHom
    { obj := fun b => False.elim (hE.false b)
      map := fun {b} => False.elim (hE.false b)
      map_id := fun b => False.elim (hE.false b)
      map_comp := fun {b} => False.elim (hE.false b) })
    (catHom_ext (fun b => False.elim (hE.false b)) (fun {b} => False.elim (hE.false b)))

private lemma mkEmptySec1_unique {B A : Cat.{0, 0}} {f : B ⟶ A}
    {E : Over (Cat.of (↑B × Fin 3))} {a' : ↑A} (hE : IsEmpty (Fiber f a'))
    (S : Over.mk (fiberToB3 f a' 1) ⟶ E) : S = mkEmptySec1 f E a' hE := by
  apply Over.OverMorphism.ext
  exact catHom_ext (fun b => False.elim (hE.false b)) (fun {b} => False.elim (hE.false b))

private noncomputable def mkDiscreteSec1 {B A : Cat.{0, 0}} {f : B ⟶ A}
    (hDisc : ∀ (a : ↑A) (b₀ b₁ : Fiber f a) (β : b₀.1 ⟶ b₁.1),
      f.toFunctor.map β = eqToHom (b₀.2.trans b₁.2.symm) → ∃ h : b₀.1 = b₁.1, β = eqToHom h)
    (E : Over (Cat.of (↑B × Fin 3))) (a : ↑A)
    (y : Fiber f a → ↑E.left) (hy : ∀ b, E.hom.toFunctor.obj (y b) = (b.1, 1)) :
    Over.mk (fiberToB3 f a 1) ⟶ E :=
  Over.homMk (Functor.toCatHom
    { obj := fun b => y b
      map := fun {b₀ b₁} u =>
        eqToHom (congrArg y (Subtype.ext (hDisc a b₀ b₁ u.hom u.map_eq).choose))
      map_id := fun _ => eqToHom_refl _ _
      map_comp := fun _ _ => (eqToHom_trans _ _).symm })
    (catHom_ext (fun b => hy b) (fun {b₀ b₁} u => by
      obtain ⟨hb, hh⟩ := hDisc a b₀ b₁ u.hom u.map_eq
      have hfeq : b₀ = b₁ := Subtype.ext hb; subst hfeq
      have hu : u = ⟨𝟙 b₀.1, by simp⟩ := fiberHom_ext (hh.trans (eqToHom_refl _ _)); subst hu
      have h1 : E.hom.toFunctor.map
          (eqToHom (congrArg y (Subtype.ext (hDisc a b₀ b₀ (𝟙 b₀.1) (by simp)).choose))) =
          𝟙 (E.hom.toFunctor.obj (y b₀)) :=
        (functor_map_eqToHom E.hom.toFunctor _).trans (eqToHom_refl _ _)
      exact h1.trans (id_eq_eqToHom_conj (hy b₀))))

private lemma mkDiscreteSec1_eq {B A : Cat.{0, 0}} {f : B ⟶ A}
    (hDisc : ∀ (a : ↑A) (b₀ b₁ : Fiber f a) (β : b₀.1 ⟶ b₁.1),
      f.toFunctor.map β = eqToHom (b₀.2.trans b₁.2.symm) → ∃ h : b₀.1 = b₁.1, β = eqToHom h)
    {E : Over (Cat.of (↑B × Fin 3))} {a : ↑A}
    (S : Over.mk (fiberToB3 f a 1) ⟶ E) :
    S = mkDiscreteSec1 hDisc E a
      (fun b => S.left.toFunctor.obj (fiberCatObj f a b))
      (fun b => fiberSec_obj S b) := by
  apply Over.OverMorphism.ext
  refine catHom_ext (fun _ => rfl) (fun {b₀ b₁} u => ?_)
  obtain ⟨hb, hh⟩ := hDisc a b₀ b₁ u.hom u.map_eq
  have hfeq : b₀ = b₁ := Subtype.ext hb; subst hfeq
  have hu : u = ⟨𝟙 b₀.1, by simp⟩ := fiberHom_ext (hh.trans (eqToHom_refl _ _)); subst hu
  have h1 : S.left.toFunctor.map (fiberCatHom f a ⟨𝟙 b₀.1, by simp⟩) =
      𝟙 (S.left.toFunctor.obj (fiberCatObj f a b₀)) := S.left.toFunctor.map_id _
  refine h1.trans ?_
  exact (eqToHom_rfl_wrap _).trans (congrArg (fun t => eqToHom rfl ≫ t ≫ eqToHom rfl)
    ((mkDiscreteSec1 hDisc E a (fun b => S.left.toFunctor.obj (fiberCatObj f a b))
      (fun b => fiberSec_obj S b)).left.toFunctor.map_id b₀).symm)

private lemma pi3HomEquiv_comp_eq {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3)
    (E : Over (Cat.of (↑B × Fin 3)))
    {a₀ a₁ a₂ : ↑A} {α₁ : a₀ ⟶ a₁} {α₂ : a₁ ⟶ a₂} {α : a₀ ⟶ a₂} (hα : α₁ ≫ α₂ = α)
    {i j k : Fin 3} (h₁ : i ≤ j) (h₂ : j ≤ k)
    (s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₀, i) })
    (s₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₁, j) })
    (s₂ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₂, k) })
    (m₁ : { m : s₀.1 ⟶ s₁.1 //
      (Pi3.obj E).hom.toFunctor.map m = eqToHom s₀.2 ≫ (α₁, homOfLE h₁) ≫ eqToHom s₁.2.symm })
    (m₂ : { m : s₁.1 ⟶ s₂.1 //
      (Pi3.obj E).hom.toFunctor.map m = eqToHom s₁.2 ≫ (α₂, homOfLE h₂) ≫ eqToHom s₂.2.symm })
    (hm12 : (Pi3.obj E).hom.toFunctor.map (m₁.1 ≫ m₂.1) =
      eqToHom s₀.2 ≫ (α, homOfLE (h₁.trans h₂)) ≫ eqToHom s₂.2.symm)
    {b₀ : Fiber f a₀} {b₁ : Fiber f a₁} {b₂ : Fiber f a₂}
    (c₁ : ArrowCross f α₁ b₀ b₁) (c₂ : ArrowCross f α₂ b₁ b₂) (c : ArrowCross f α b₀ b₂)
    (hc : c₁.hom ≫ c₂.hom = c.hom) :
    (pi3HomEquiv adj3 E α (h₁.trans h₂) s₀ s₂ ⟨m₁.1 ≫ m₂.1, hm12⟩).app c =
    (pi3HomEquiv adj3 E α₁ h₁ s₀ s₁ m₁).app c₁ ≫
      (pi3HomEquiv adj3 E α₂ h₂ s₁ s₂ m₂).app c₂ := by
  subst hα
  have hcc : crossComp c₁ c₂ = c := arrowCross_ext hc
  subst hcc
  exact pi3HomEquiv_comp adj3 E h₁ h₂ s₀ s₁ s₂ m₁ m₂ c₁ c₂

private lemma subsingleton_morphLift_of_eqToHom {B A : Cat.{0, 0}} {f : B ⟶ A}
    (hDisc : ∀ (a : ↑A) (b₀ b₁ : Fiber f a) (β : b₀.1 ⟶ b₁.1),
      f.toFunctor.map β = eqToHom (b₀.2.trans b₁.2.symm) → ∃ h : b₀.1 = b₁.1, β = eqToHom h)
    {a₀ a₁ : ↑A} (hSub0 : Subsingleton (Fiber f a₀)) (ha : a₀ = a₁)
    {α : a₀ ⟶ a₁} (hα : α = eqToHom ha) :
    Subsingleton (MorphLift f α) ∧ Subsingleton (Fiber f a₁) := by
  subst ha; subst hα
  refine ⟨⟨fun l₁ l₂ => ?_⟩, hSub0⟩
  have hdom : l₁.dom = l₂.dom := hSub0.elim _ _
  have hcod : l₁.cod = l₂.cod := hSub0.elim _ _
  obtain ⟨h1, hh1⟩ := hDisc a₀ l₁.dom l₁.cod l₁.hom (by simpa using l₁.map_eq)
  obtain ⟨h2, hh2⟩ := hDisc a₀ l₂.dom l₂.cod l₂.hom (by simpa using l₂.map_eq)
  exact morphLift_ext hdom hcod (by rw [hh1, hh2]; simp)

private lemma subsingleton_of_lift_dom {B A : Cat.{0, 0}} {f : B ⟶ A}
    (hSC : StrongCond f) {a₀ a₁ : ↑A} (hSub0 : Subsingleton (Fiber f a₀))
    (α : a₀ ⟶ a₁) (hNon : Nonempty (MorphLift f α)) :
    Subsingleton (MorphLift f α) ∧ Subsingleton (Fiber f a₁) := by
  by_cases hId : ∃ h : a₀ = a₁, α = eqToHom h
  · obtain ⟨h, hα⟩ := hId
    exact subsingleton_morphLift_of_eqToHom (fun a => (hSC.1 a).2) hSub0 h hα
  · have hNonId : ∀ h : a₀ = a₁, α ≠ eqToHom h := fun h hα => hId ⟨h, hα⟩
    have ⟨hL, _, h1⟩ := hSC.2.1 α hNonId hNon
    exact ⟨hL, h1⟩

private lemma subsingleton_of_lift_cod {B A : Cat.{0, 0}} {f : B ⟶ A}
    (hSC : StrongCond f) {a₀ a₁ : ↑A} (hSub1 : Subsingleton (Fiber f a₁))
    (α : a₀ ⟶ a₁) (hNon : Nonempty (MorphLift f α)) :
    Subsingleton (MorphLift f α) ∧ Subsingleton (Fiber f a₀) := by
  by_cases hId : ∃ h : a₀ = a₁, α = eqToHom h
  · obtain ⟨h, hα⟩ := hId
    subst h
    exact subsingleton_morphLift_of_eqToHom (fun a => (hSC.1 a).2) hSub1 rfl hα
  · have hNonId : ∀ h : a₀ = a₁, α ≠ eqToHom h := fun h hα => hId ⟨h, hα⟩
    have ⟨hL, h0, _⟩ := hSC.2.1 α hNonId hNon
    exact ⟨hL, h0⟩

/-- Sufficiency Case A: `α : a₀ ⟶ a₁` has no lifts in `B`. -/
private lemma suff_case_empty {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3) (hSC : StrongCond f)
    (E : Over (Cat.of (↑B × Fin 3))) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    (s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₀, 0) })
    (s₂ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₁, 2) })
    (hEmpty : IsEmpty (MorphLift f α))
    (m : { m : s₀.1 ⟶ s₂.1 //
      (Pi3.obj E).hom.toFunctor.map m =
        eqToHom s₀.2 ≫ (α, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm }) :
    (∃ c : Coend (Pi3.obj E) s₀.1 s₂.1, compMap (Pi3.obj E) s₀.1 s₂.1 c = m.1) ∧
    ∀ g₁ g₂ : CoendGen (Pi3.obj E) s₀.1 s₂.1,
      g₁.fst ≫ g₁.snd = m.1 → g₂.fst ≫ g₂.snd = m.1 →
      Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1) g₁ =
        Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1) g₂ := by
  have hVacHom : ∀ {x₀ x₁ : ↑A} {β : x₀ ⟶ x₁} {i j : Fin 3} (hle : i ≤ j)
      (t₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (x₀, i) })
      (t₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (x₁, j) })
      (_ : IsEmpty (MorphLift f β))
      (u v : { m : t₀.1 ⟶ t₁.1 //
        (Pi3.obj E).hom.toFunctor.map m = eqToHom t₀.2 ≫ (β, homOfLE hle) ≫ eqToHom t₁.2.symm }),
      u.1 = v.1 := by
    intro x₀ x₁ β i j hle t₀ t₁ hE u v
    have hsub : Subsingleton (MorphSection f E β hle
        (pi3ObjEquiv adj3 E x₀ i t₀) (pi3ObjEquiv adj3 E x₁ j t₁)) :=
      ⟨fun A B => morphSection_ext (fun c => False.elim (hE.false ⟨_, _, c.hom, c.map_eq⟩))⟩
    exact congrArg Subtype.val ((pi3HomEquiv adj3 E β hle t₀ t₁).injective
      (@Subsingleton.elim _ hsub _ _))
  have hEmptyL : ∀ {x₀ x₁ : ↑A} (β : x₀ ⟶ x₁), IsEmpty (Fiber f x₀) → IsEmpty (MorphLift f β) :=
    fun _ hE => ⟨fun l => hE.false l.dom⟩
  have hEmptyR : ∀ {x₀ x₁ : ↑A} (β : x₀ ⟶ x₁), IsEmpty (Fiber f x₁) → IsEmpty (MorphLift f β) :=
    fun _ hE => ⟨fun l => hE.false l.cod⟩
  let vacMS : ∀ {x₀ x₁ : ↑A} {i j : Fin 3} (β : x₀ ⟶ x₁) (hle : i ≤ j)
      (t₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (x₀, i) })
      (t₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (x₁, j) }),
      IsEmpty (MorphLift f β) →
      MorphSection f E β hle (pi3ObjEquiv adj3 E x₀ i t₀) (pi3ObjEquiv adj3 E x₁ j t₁) :=
    fun _ _ _ _ hE =>
      { app := fun c => False.elim (hE.false ⟨_, _, c.hom, c.map_eq⟩)
        map_over := fun c => False.elim (hE.false ⟨_, _, c.hom, c.map_eq⟩)
        nat_left := fun _ c => False.elim (hE.false ⟨_, _, c.hom, c.map_eq⟩)
        nat_right := fun c _ => False.elim (hE.false ⟨_, _, c.hom, c.map_eq⟩) }
  let genOfEF : EmptyFact f α → CoendGen (Pi3.obj E) s₀.1 s₂.1 := fun ef =>
    let s₁ := (pi3ObjEquiv adj3 E ef.mid 1).symm (mkEmptySec1 f E ef.mid ef.empty)
    let m₁ := (pi3HomEquiv adj3 E ef.fst (by decide : (0 : Fin 3) ≤ 1) s₀ s₁).symm
      (vacMS ef.fst _ s₀ s₁ (hEmptyR ef.fst ef.empty))
    let m₂ := (pi3HomEquiv adj3 E ef.snd (by decide : (1 : Fin 3) ≤ 2) s₁ s₂).symm
      (vacMS ef.snd _ s₁ s₂ (hEmptyL ef.snd ef.empty))
    ⟨s₁.1, congrArg _root_.Prod.snd s₁.2, m₁.1, m₂.1⟩
  have hgenOfEF_comp : ∀ ef : EmptyFact f α, (genOfEF ef).fst ≫ (genOfEF ef).snd = m.1 := by
    intro ef
    let s₁ := (pi3ObjEquiv adj3 E ef.mid 1).symm (mkEmptySec1 f E ef.mid ef.empty)
    let m₁ := (pi3HomEquiv adj3 E ef.fst (by decide : (0 : Fin 3) ≤ 1) s₀ s₁).symm
      (vacMS ef.fst _ s₀ s₁ (hEmptyR ef.fst ef.empty))
    let m₂ := (pi3HomEquiv adj3 E ef.snd (by decide : (1 : Fin 3) ≤ 2) s₁ s₂).symm
      (vacMS ef.snd _ s₁ s₂ (hEmptyL ef.snd ef.empty))
    have hmap : (Pi3.obj E).hom.toFunctor.map (m₁.1 ≫ m₂.1) =
        eqToHom s₀.2 ≫ (α, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm := by
      have h1 := map_comp_prod_over (Pi3.obj E).hom s₀.2 s₁.2 s₂.2 m₁.2 m₂.2
      rw [ef.comp_eq] at h1; exact h1
    exact hVacHom (by decide : (0 : Fin 3) ≤ 2) s₀ s₂ hEmpty ⟨m₁.1 ≫ m₂.1, hmap⟩ m
  have hEFRel : ∀ {ef₁ ef₂ : EmptyFact f α}, EmptyFactRel f α ef₁ ef₂ →
      Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1) (genOfEF ef₁) =
        Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1) (genOfEF ef₂) := by
    intro ef₁ ef₂ ⟨γ, hfst, hsnd⟩
    let s₁ := (pi3ObjEquiv adj3 E ef₁.mid 1).symm (mkEmptySec1 f E ef₁.mid ef₁.empty)
    let s₁' := (pi3ObjEquiv adj3 E ef₂.mid 1).symm (mkEmptySec1 f E ef₂.mid ef₂.empty)
    let m₁ := (pi3HomEquiv adj3 E ef₁.fst (by decide : (0 : Fin 3) ≤ 1) s₀ s₁).symm
      (vacMS ef₁.fst _ s₀ s₁ (hEmptyR ef₁.fst ef₁.empty))
    let m₂ := (pi3HomEquiv adj3 E ef₁.snd (by decide : (1 : Fin 3) ≤ 2) s₁ s₂).symm
      (vacMS ef₁.snd _ s₁ s₂ (hEmptyL ef₁.snd ef₁.empty))
    let m₁' := (pi3HomEquiv adj3 E ef₂.fst (by decide : (0 : Fin 3) ≤ 1) s₀ s₁').symm
      (vacMS ef₂.fst _ s₀ s₁' (hEmptyR ef₂.fst ef₂.empty))
    let m₂' := (pi3HomEquiv adj3 E ef₂.snd (by decide : (1 : Fin 3) ≤ 2) s₁' s₂).symm
      (vacMS ef₂.snd _ s₁' s₂ (hEmptyL ef₂.snd ef₂.empty))
    let u := (pi3HomEquiv adj3 E γ (le_refl (1 : Fin 3)) s₁ s₁').symm
      (vacMS γ _ s₁ s₁' (hEmptyL γ ef₁.empty))
    have h1 : m₁.1 ≫ u.1 = m₁'.1 := by
      have hm := map_comp_prod_over (Pi3.obj E).hom s₀.2 s₁.2 s₁'.2 m₁.2 u.2
      rw [hfst] at hm
      exact hVacHom (by decide : (0 : Fin 3) ≤ 1) s₀ s₁' (hEmptyR ef₂.fst ef₂.empty) ⟨_, hm⟩ m₁'
    have h2 : m₂.1 = u.1 ≫ m₂'.1 := by
      have hm := map_comp_prod_over (Pi3.obj E).hom s₁.2 s₁'.2 s₂.2 u.2 m₂'.2
      rw [hsnd] at hm
      exact (hVacHom (by decide : (1 : Fin 3) ≤ 2) s₁ s₂ (hEmptyL ef₁.snd ef₁.empty)
        ⟨_, hm⟩ m₂).symm
    exact Quot.sound ⟨u.1, h1, h2⟩
  have hEF_eqv : ∀ ef₁ ef₂ : EmptyFact f α,
      Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1) (genOfEF ef₁) =
        Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1) (genOfEF ef₂) := by
    intro ef₁ ef₂
    induction (hSC.2.2 α hEmpty).2 ef₁ ef₂ with
    | rel _ _ h => exact hEFRel h
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hAnyToEF : ∀ g : CoendGen (Pi3.obj E) s₀.1 s₂.1, g.fst ≫ g.snd = m.1 →
      ∃ ef : EmptyFact f α,
        Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1) g =
          Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1) (genOfEF ef) := by
    intro g hg
    obtain ⟨hm₁, hm₂, hα⟩ := coendGen_unpack g (by rw [hg]; exact m.2)
    let a' := ((Pi3.obj E).hom.toFunctor.obj g.mid).1
    let s₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a', 1) } :=
      ⟨g.mid, _root_.Prod.ext rfl g.mid_deg⟩
    let α₁ : a₀ ⟶ a' :=
      eqToHom (congrArg _root_.Prod.fst s₀.2).symm ≫ ((Pi3.obj E).hom.toFunctor.map g.fst).1
    let α₂ : a' ⟶ a₁ :=
      ((Pi3.obj E).hom.toFunctor.map g.snd).1 ≫ eqToHom (congrArg _root_.Prod.fst s₂.2)
    by_cases hFE : IsEmpty (Fiber f a')
    · let ef : EmptyFact f α := ⟨a', hFE, α₁, α₂, hα⟩
      refine ⟨ef, ?_⟩
      let s₁e := (pi3ObjEquiv adj3 E a' 1).symm (mkEmptySec1 f E a' hFE)
      have hsEq : s₁ = s₁e := (pi3ObjEquiv adj3 E a' 1).injective
        ((mkEmptySec1_unique hFE _).trans (Equiv.apply_symm_apply _ _).symm)
      let u := (pi3HomEquiv adj3 E (𝟙 a') (le_refl (1 : Fin 3)) s₁ s₁e).symm
        (vacMS (𝟙 a') _ s₁ s₁e (hEmptyL (𝟙 a') hFE))
      let m₁e := (pi3HomEquiv adj3 E α₁ (by decide : (0 : Fin 3) ≤ 1) s₀ s₁e).symm
        (vacMS α₁ _ s₀ s₁e (hEmptyR α₁ hFE))
      let m₂e := (pi3HomEquiv adj3 E α₂ (by decide : (1 : Fin 3) ≤ 2) s₁e s₂).symm
        (vacMS α₂ _ s₁e s₂ (hEmptyL α₂ hFE))
      have h1 : g.fst ≫ u.1 = m₁e.1 := by
        have hm := map_comp_prod_over (Pi3.obj E).hom s₀.2 s₁.2 s₁e.2 hm₁ u.2
        rw [Category.comp_id] at hm
        exact hVacHom (by decide : (0 : Fin 3) ≤ 1) s₀ s₁e (hEmptyR α₁ hFE) ⟨_, hm⟩ m₁e
      have h2 : g.snd = u.1 ≫ m₂e.1 := by
        have hm := map_comp_prod_over (Pi3.obj E).hom s₁.2 s₁e.2 s₂.2 u.2 m₂e.2
        rw [Category.id_comp] at hm
        exact (hVacHom (by decide : (1 : Fin 3) ≤ 2) s₁ s₂ (hEmptyL α₂ hFE)
          ⟨_, hm⟩ ⟨g.snd, hm₂⟩).symm
      exact Quot.sound ⟨u.1, h1, h2⟩
    · have hEither : IsEmpty (MorphLift f α₁) ∨ IsEmpty (MorphLift f α₂) := by
        by_contra hBoth
        rw [not_or, not_isEmpty_iff, not_isEmpty_iff] at hBoth
        obtain ⟨⟨l₁⟩, ⟨l₂⟩⟩ := hBoth
        by_cases hId1 : ∃ h : a₀ = a', α₁ = eqToHom h
        · obtain ⟨h, hα₁⟩ := hId1
          have hα₂ : α₂ = eqToHom h.symm ≫ α := by
            have hα' : α₁ ≫ α₂ = α := hα
            rw [hα₁] at hα'
            have h3 := congrArg (eqToHom h.symm ≫ ·) hα'
            simpa [Category.assoc] using h3
          exact hEmpty.false ⟨⟨l₂.dom.1, l₂.dom.2.trans h.symm⟩, l₂.cod, l₂.hom, by
            have h1 : f.toFunctor.map l₂.hom =
                eqToHom l₂.dom.2 ≫ (eqToHom h.symm ≫ α) ≫ eqToHom l₂.cod.2.symm :=
              l₂.map_eq.trans (congrArg (fun t => eqToHom l₂.dom.2 ≫ t ≫ eqToHom l₂.cod.2.symm) hα₂)
            rw [h1]; simp [Category.assoc]⟩
        · have hNonId : ∀ h : a₀ = a', α₁ ≠ eqToHom h := fun h hα₁ => hId1 ⟨h, hα₁⟩
          have hSub' : Subsingleton (Fiber f a') := (hSC.2.1 α₁ hNonId ⟨l₁⟩).2.2
          have hb : l₁.cod = l₂.dom := hSub'.elim _ _
          have hα' : α₁ ≫ α₂ = α := hα
          exact hEmpty.false ⟨l₁.dom, l₂.cod,
            l₁.hom ≫ eqToHom (congrArg Subtype.val hb) ≫ l₂.hom, by
            rw [f.toFunctor.map_comp, f.toFunctor.map_comp, functor_map_eqToHom,
              l₁.map_eq, l₂.map_eq,
              ← hα']
            simp [Category.assoc]⟩
      rcases hEither with hE1 | hE2
      · obtain ⟨ef₁⟩ := (hSC.2.2 α₁ hE1).1
        let ef : EmptyFact f α :=
          ⟨ef₁.mid, ef₁.empty, ef₁.fst, ef₁.snd ≫ α₂, by
            have hα' : α₁ ≫ α₂ = α := hα
            rw [← Category.assoc, ef₁.comp_eq, hα']⟩
        refine ⟨ef, ?_⟩
        let s₁e := (pi3ObjEquiv adj3 E ef₁.mid 1).symm (mkEmptySec1 f E ef₁.mid ef₁.empty)
        let m₁e := (pi3HomEquiv adj3 E ef₁.fst (by decide : (0 : Fin 3) ≤ 1) s₀ s₁e).symm
          (vacMS ef₁.fst _ s₀ s₁e (hEmptyR ef₁.fst ef₁.empty))
        let m₂e := (pi3HomEquiv adj3 E (ef₁.snd ≫ α₂) (by decide : (1 : Fin 3) ≤ 2) s₁e s₂).symm
          (vacMS (ef₁.snd ≫ α₂) _ s₁e s₂ (hEmptyL _ ef₁.empty))
        let u := (pi3HomEquiv adj3 E ef₁.snd (le_refl (1 : Fin 3)) s₁e s₁).symm
          (vacMS ef₁.snd _ s₁e s₁ (hEmptyL ef₁.snd ef₁.empty))
        have h1 : m₁e.1 ≫ u.1 = g.fst := by
          have hm := map_comp_prod_over (Pi3.obj E).hom s₀.2 s₁e.2 s₁.2 m₁e.2 u.2
          rw [ef₁.comp_eq] at hm
          exact hVacHom (by decide : (0 : Fin 3) ≤ 1) s₀ s₁ hE1 ⟨_, hm⟩ ⟨g.fst, hm₁⟩
        have h2 : m₂e.1 = u.1 ≫ g.snd := by
          have hm := map_comp_prod_over (Pi3.obj E).hom s₁e.2 s₁.2 s₂.2 u.2 hm₂
          exact (hVacHom (by decide : (1 : Fin 3) ≤ 2) s₁e s₂ (hEmptyL _ ef₁.empty)
            ⟨_, hm⟩ m₂e).symm
        exact (Quot.sound ⟨u.1, h1, h2⟩).symm
      · obtain ⟨ef₂⟩ := (hSC.2.2 α₂ hE2).1
        let ef : EmptyFact f α :=
          ⟨ef₂.mid, ef₂.empty, α₁ ≫ ef₂.fst, ef₂.snd, by
            have hα' : α₁ ≫ α₂ = α := hα
            rw [Category.assoc, ef₂.comp_eq, hα']⟩
        refine ⟨ef, ?_⟩
        let s₁e := (pi3ObjEquiv adj3 E ef₂.mid 1).symm (mkEmptySec1 f E ef₂.mid ef₂.empty)
        let m₁e := (pi3HomEquiv adj3 E (α₁ ≫ ef₂.fst) (by decide : (0 : Fin 3) ≤ 1) s₀ s₁e).symm
          (vacMS (α₁ ≫ ef₂.fst) _ s₀ s₁e (hEmptyR _ ef₂.empty))
        let m₂e := (pi3HomEquiv adj3 E ef₂.snd (by decide : (1 : Fin 3) ≤ 2) s₁e s₂).symm
          (vacMS ef₂.snd _ s₁e s₂ (hEmptyL ef₂.snd ef₂.empty))
        let u := (pi3HomEquiv adj3 E ef₂.fst (le_refl (1 : Fin 3)) s₁ s₁e).symm
          (vacMS ef₂.fst _ s₁ s₁e (hEmptyR ef₂.fst ef₂.empty))
        have h1 : g.fst ≫ u.1 = m₁e.1 := by
          have hm := map_comp_prod_over (Pi3.obj E).hom s₀.2 s₁.2 s₁e.2 hm₁ u.2
          exact hVacHom (by decide : (0 : Fin 3) ≤ 1) s₀ s₁e (hEmptyR _ ef₂.empty) ⟨_, hm⟩ m₁e
        have h2 : g.snd = u.1 ≫ m₂e.1 := by
          have hm := map_comp_prod_over (Pi3.obj E).hom s₁.2 s₁e.2 s₂.2 u.2 m₂e.2
          rw [ef₂.comp_eq] at hm
          exact (hVacHom (by decide : (1 : Fin 3) ≤ 2) s₁ s₂ hE2 ⟨_, hm⟩ ⟨g.snd, hm₂⟩).symm
        exact Quot.sound ⟨u.1, h1, h2⟩
  constructor
  · obtain ⟨ef₀⟩ := (hSC.2.2 α hEmpty).1
    exact ⟨Quot.mk _ (genOfEF ef₀), hgenOfEF_comp ef₀⟩
  · intro g₁ g₂ hg₁ hg₂
    obtain ⟨ef₁, he1⟩ := hAnyToEF g₁ hg₁
    obtain ⟨ef₂, he2⟩ := hAnyToEF g₂ hg₂
    exact he1.trans ((hEF_eqv ef₁ ef₂).trans he2.symm)

/-- Build a `MorphSection` from a single morphism when `MorphLift f β` is subsingleton. -/
private noncomputable def mkSingleMS {B A : Cat.{0, 0}} {f : B ⟶ A}
    (hDisc : ∀ (a : ↑A) (b₀ b₁ : Fiber f a) (β : b₀.1 ⟶ b₁.1),
      f.toFunctor.map β = eqToHom (b₀.2.trans b₁.2.symm) → ∃ h : b₀.1 = b₁.1, β = eqToHom h)
    {E : Over (Cat.of (↑B × Fin 3))} {x₀ x₁ : ↑A} {β : x₀ ⟶ x₁} {i j : Fin 3} (hle : i ≤ j)
    {T₀ : Over.mk (fiberToB3 f x₀ i) ⟶ E} {T₁ : Over.mk (fiberToB3 f x₁ j) ⟶ E}
    {y₀ : Fiber f x₀} {y₁ : Fiber f x₁} (c : ArrowCross f β y₀ y₁)
    (hSub : Subsingleton (MorphLift f β))
    (w : T₀.left.toFunctor.obj (fiberCatObj f x₀ y₀) ⟶
      T₁.left.toFunctor.obj (fiberCatObj f x₁ y₁))
    (hw : E.hom.toFunctor.map w =
      eqToHom (fiberSec_obj T₀ y₀) ≫ (c.hom, homOfLE hle) ≫ eqToHom (fiberSec_obj T₁ y₁).symm) :
    { ms : MorphSection f E β hle T₀ T₁ // ms.app c = w } := by
  let appF : ∀ {z₀ : Fiber f x₀} {z₁ : Fiber f x₁}, ArrowCross f β z₀ z₁ →
      (T₀.left.toFunctor.obj (fiberCatObj f x₀ z₀) ⟶
        T₁.left.toFunctor.obj (fiberCatObj f x₁ z₁)) := fun {z₀ z₁} d =>
    have hl : (⟨z₀, z₁, d.hom, d.map_eq⟩ : MorphLift f β) = ⟨y₀, y₁, c.hom, c.map_eq⟩ :=
      hSub.elim _ _
    have hz0 : z₀ = y₀ := congrArg MorphLift.dom hl
    have hz1 : z₁ = y₁ := congrArg MorphLift.cod hl
    eqToHom (congrArg (fun z => T₀.left.toFunctor.obj (fiberCatObj f x₀ z)) hz0) ≫ w ≫
      eqToHom (congrArg (fun z => T₁.left.toFunctor.obj (fiberCatObj f x₁ z)) hz1).symm
  refine ⟨{ app := appF
            map_over := fun {z₀ z₁} d => by
              have hl : (⟨z₀, z₁, d.hom, d.map_eq⟩ : MorphLift f β) =
                  ⟨y₀, y₁, c.hom, c.map_eq⟩ := hSub.elim _ _
              have hz0 : z₀ = y₀ := congrArg MorphLift.dom hl
              have hz1 : z₁ = y₁ := congrArg MorphLift.cod hl
              subst hz0; subst hz1
              have hd : d = c := arrowCross_ext (morphLift_hom_eq hl)
              subst hd
              change E.hom.toFunctor.map (eqToHom rfl ≫ w ≫ eqToHom rfl) = _
              simpa using hw
            nat_left := fun u d => nat_left_discrete hDisc appF u d
            nat_right := fun d v => nat_right_discrete hDisc appF d v }, ?_⟩
  change eqToHom rfl ≫ w ≫ eqToHom rfl = w; simp

/-- Equality of `Pi3` morphisms over a subsingleton `MorphLift` from equality at one cross. -/
private lemma homEqOfApp {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3) (E : Over (Cat.of (↑B × Fin 3)))
    {x₀ x₁ : ↑A} {β : x₀ ⟶ x₁} {i j : Fin 3} (hle : i ≤ j)
    (t₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (x₀, i) })
    (t₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (x₁, j) })
    {y₀ : Fiber f x₀} {y₁ : Fiber f x₁} (c : ArrowCross f β y₀ y₁)
    (hSub : Subsingleton (MorphLift f β))
    (u v : { m : t₀.1 ⟶ t₁.1 //
      (Pi3.obj E).hom.toFunctor.map m = eqToHom t₀.2 ≫ (β, homOfLE hle) ≫ eqToHom t₁.2.symm })
    (happ : (pi3HomEquiv adj3 E β hle t₀ t₁ u).app c =
      (pi3HomEquiv adj3 E β hle t₀ t₁ v).app c) :
    u.1 = v.1 := by
  have hms : pi3HomEquiv adj3 E β hle t₀ t₁ u = pi3HomEquiv adj3 E β hle t₀ t₁ v := by
    refine morphSection_ext fun {z₀ z₁} d => ?_
    have hl : (⟨z₀, z₁, d.hom, d.map_eq⟩ : MorphLift f β) = ⟨y₀, y₁, c.hom, c.map_eq⟩ :=
      hSub.elim _ _
    have hz0 : z₀ = y₀ := congrArg MorphLift.dom hl
    have hz1 : z₁ = y₁ := congrArg MorphLift.cod hl
    subst hz0; subst hz1
    have hd : d = c := arrowCross_ext (morphLift_hom_eq hl)
    subst hd; exact happ
  exact congrArg Subtype.val ((pi3HomEquiv adj3 E β hle t₀ t₁).injective hms)

/-- Data bundling a lifted `CoendGen` in `Pi3.obj E` from a `CoendGen` in `E` (Case B). -/
private structure QGenData {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3) (E : Over (Cat.of (↑B × Fin 3)))
    {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    (s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₀, 0) })
    (s₂ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₁, 2) })
    {b₀ : Fiber f a₀} {b₁ : Fiber f a₁} (c₀ : ArrowCross f α b₀ b₁)
    (q : CoendGen E ((pi3ObjEquiv adj3 E a₀ 0 s₀).left.toFunctor.obj (fiberCatObj f a₀ b₀))
      ((pi3ObjEquiv adj3 E a₁ 2 s₂).left.toFunctor.obj (fiberCatObj f a₁ b₁))) where
  a' : ↑A
  s₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a', 1) }
  b' : Fiber f a'
  α₁ : a₀ ⟶ a'
  α₂ : a' ⟶ a₁
  c₁ : ArrowCross f α₁ b₀ b'
  c₂ : ArrowCross f α₂ b' b₁
  m₁ : { m : s₀.1 ⟶ s₁.1 //
    (Pi3.obj E).hom.toFunctor.map m =
      eqToHom s₀.2 ≫ (α₁, homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫ eqToHom s₁.2.symm }
  m₂ : { m : s₁.1 ⟶ s₂.1 //
    (Pi3.obj E).hom.toFunctor.map m =
      eqToHom s₁.2 ≫ (α₂, homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm }
  hα : α₁ ≫ α₂ = α
  hc12 : c₁.hom ≫ c₂.hom = c₀.hom
  hb' : b'.1 = (E.hom.toFunctor.obj q.mid).1
  hc1 : c₁.hom = eqToHom (congrArg _root_.Prod.fst
      (fiberSec_obj (pi3ObjEquiv adj3 E a₀ 0 s₀) b₀)).symm ≫
      (E.hom.toFunctor.map q.fst).1 ≫ eqToHom hb'.symm
  hc2 : c₂.hom = eqToHom hb' ≫ (E.hom.toFunctor.map q.snd).1 ≫
      eqToHom (congrArg _root_.Prod.fst (fiberSec_obj (pi3ObjEquiv adj3 E a₁ 2 s₂) b₁))
  hSubA' : Subsingleton (Fiber f a')
  hSubL1 : Subsingleton (MorphLift f α₁)
  hSubL2 : Subsingleton (MorphLift f α₂)
  hEq : (pi3ObjEquiv adj3 E a' 1 s₁).left.toFunctor.obj (fiberCatObj f a' b') = q.mid
  hap1 : (pi3HomEquiv adj3 E α₁ (by decide : (0 : Fin 3) ≤ 1) s₀ s₁ m₁).app c₁ =
    q.fst ≫ eqToHom hEq.symm
  hap2 : (pi3HomEquiv adj3 E α₂ (by decide : (1 : Fin 3) ≤ 2) s₁ s₂ m₂).app c₂ =
    eqToHom hEq ≫ q.snd

private def QGenData.toGen {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    {adj3 : Over.pullback (prodFin3 f) ⊣ Pi3} {E : Over (Cat.of (↑B × Fin 3))}
    {a₀ a₁ : ↑A} {α : a₀ ⟶ a₁}
    {s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₀, 0) }}
    {s₂ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₁, 2) }}
    {b₀ : Fiber f a₀} {b₁ : Fiber f a₁} {c₀ : ArrowCross f α b₀ b₁}
    {q : CoendGen E ((pi3ObjEquiv adj3 E a₀ 0 s₀).left.toFunctor.obj (fiberCatObj f a₀ b₀))
      ((pi3ObjEquiv adj3 E a₁ 2 s₂).left.toFunctor.obj (fiberCatObj f a₁ b₁))}
    (d : QGenData adj3 E α s₀ s₂ c₀ q) : CoendGen (Pi3.obj E) s₀.1 s₂.1 :=
  ⟨d.s₁.1, congrArg _root_.Prod.snd d.s₁.2, d.m₁.1, d.m₂.1⟩

private noncomputable def mkQGenData {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3) (hSC : StrongCond f)
    (E : Over (Cat.of (↑B × Fin 3))) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    (s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₀, 0) })
    (s₂ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₁, 2) })
    (hSub0 : Subsingleton (Fiber f a₀)) (hSub1 : Subsingleton (Fiber f a₁))
    (m : { m : s₀.1 ⟶ s₂.1 //
      (Pi3.obj E).hom.toFunctor.map m =
        eqToHom s₀.2 ≫ (α, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm })
    {b₀ : Fiber f a₀} {b₁ : Fiber f a₁} (c₀ : ArrowCross f α b₀ b₁)
    (q : CoendGen E ((pi3ObjEquiv adj3 E a₀ 0 s₀).left.toFunctor.obj (fiberCatObj f a₀ b₀))
      ((pi3ObjEquiv adj3 E a₁ 2 s₂).left.toFunctor.obj (fiberCatObj f a₁ b₁)))
    (hq : q.fst ≫ q.snd =
      (pi3HomEquiv adj3 E α (by decide : (0 : Fin 3) ≤ 2) s₀ s₂ m).app c₀) :
    QGenData adj3 E α s₀ s₂ c₀ q := by
  have hDisc := fun a => (hSC.1 a).2
  let S₀ := pi3ObjEquiv adj3 E a₀ 0 s₀
  let S₂ := pi3ObjEquiv adj3 E a₁ 2 s₂
  let M := pi3HomEquiv adj3 E α (by decide : (0 : Fin 3) ≤ 2) s₀ s₂ m
  let e₀ : { s : ↑E.left // E.hom.toFunctor.obj s = (b₀.1, 0) } :=
    ⟨S₀.left.toFunctor.obj (fiberCatObj f a₀ b₀), fiberSec_obj S₀ b₀⟩
  let e₂ : { s : ↑E.left // E.hom.toFunctor.obj s = (b₁.1, 2) } :=
    ⟨S₂.left.toFunctor.obj (fiberCatObj f a₁ b₁), fiberSec_obj S₂ b₁⟩
  have hq_map : E.hom.toFunctor.map (q.fst ≫ q.snd) =
      eqToHom e₀.2 ≫ (c₀.hom, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom e₂.2.symm := by
    rw [hq]; exact M.map_over c₀
  obtain ⟨hq1, hq2, hβ⟩ := coendGen_unpack (X := E) (s₀ := e₀) (s₂ := e₂) q hq_map
  let b'val := (E.hom.toFunctor.obj q.mid).1
  let a' := f.toFunctor.obj b'val
  let b' : Fiber f a' := ⟨b'val, rfl⟩
  let β₁ : b₀.1 ⟶ b'val :=
    eqToHom (congrArg _root_.Prod.fst e₀.2).symm ≫ (E.hom.toFunctor.map q.fst).1
  let β₂ : b'val ⟶ b₁.1 :=
    (E.hom.toFunctor.map q.snd).1 ≫ eqToHom (congrArg _root_.Prod.fst e₂.2)
  let α₁ : a₀ ⟶ a' := eqToHom b₀.2.symm ≫ f.toFunctor.map β₁
  let α₂ : a' ⟶ a₁ := f.toFunctor.map β₂ ≫ eqToHom b₁.2
  have hα : α₁ ≫ α₂ = α := by
    dsimp [α₁, α₂]
    rw [Category.assoc, ← Category.assoc (f.toFunctor.map β₁), ← f.toFunctor.map_comp,
      hβ, c₀.map_eq]
    simp [Category.assoc]
  let c₁ : ArrowCross f α₁ b₀ b' := ⟨β₁, by simp [α₁]⟩
  let c₂ : ArrowCross f α₂ b' b₁ := ⟨β₂, by simp [α₂]⟩
  have ⟨hSubL1, hSubA'⟩ := subsingleton_of_lift_dom hSC hSub0 α₁ ⟨⟨b₀, b', c₁.hom, c₁.map_eq⟩⟩
  have ⟨hSubL2, _⟩ := subsingleton_of_lift_cod hSC hSub1 α₂ ⟨⟨b', b₁, c₂.hom, c₂.map_eq⟩⟩
  have hqmid : E.hom.toFunctor.obj q.mid = (b'.1, 1) := _root_.Prod.ext rfl q.mid_deg
  let S₁ : Over.mk (fiberToB3 f a' 1) ⟶ E :=
    mkDiscreteSec1 hDisc E a' (fun _ => q.mid)
      (fun x => hqmid.trans (_root_.Prod.ext (congrArg Subtype.val (hSubA'.elim b' x)) rfl))
  let s₁ := (pi3ObjEquiv adj3 E a' 1).symm S₁
  have hS1 : pi3ObjEquiv adj3 E a' 1 s₁ = S₁ := Equiv.apply_symm_apply _ _
  have hS1obj : (pi3ObjEquiv adj3 E a' 1 s₁).left.toFunctor.obj (fiberCatObj f a' b') = q.mid := by
    rw [hS1]; rfl
  have hw1 : E.hom.toFunctor.map (q.fst ≫ eqToHom hS1obj.symm) =
      eqToHom (fiberSec_obj S₀ b₀) ≫
        ((c₁.hom, homOfLE (by decide : (0 : Fin 3) ≤ 1)) : (b₀.1, 0) ⟶ (b'.1, 1)) ≫
        eqToHom (fiberSec_obj (pi3ObjEquiv adj3 E a' 1 s₁) b').symm := by
    rw [E.hom.toFunctor.map_comp, functor_map_eqToHom, hq1]
    exact eqToHom_wrap_right (C := ↑B × Fin 3) (b := (b₀.1, 0)) (c := (b'.1, 1)) _ _ _ _
      (c₁.hom, homOfLE (by decide : (0 : Fin 3) ≤ 1))
  have hw2 : E.hom.toFunctor.map (eqToHom hS1obj ≫ q.snd) =
      eqToHom (fiberSec_obj (pi3ObjEquiv adj3 E a' 1 s₁) b') ≫
        ((c₂.hom, homOfLE (by decide : (1 : Fin 3) ≤ 2)) : (b'.1, 1) ⟶ (b₁.1, 2)) ≫
        eqToHom (fiberSec_obj S₂ b₁).symm := by
    rw [E.hom.toFunctor.map_comp, functor_map_eqToHom, hq2]
    exact eqToHom_wrap_left (C := ↑B × Fin 3) (c := (b'.1, 1)) (d := (b₁.1, 2)) _ _ _ _
      (c₂.hom, homOfLE (by decide : (1 : Fin 3) ≤ 2))
  let M1pair := mkSingleMS hDisc (by decide : (0 : Fin 3) ≤ 1) c₁ hSubL1
    (q.fst ≫ eqToHom hS1obj.symm) hw1
  let M2pair := mkSingleMS hDisc (by decide : (1 : Fin 3) ≤ 2) c₂ hSubL2
    (eqToHom hS1obj ≫ q.snd) hw2
  let m₁ := (pi3HomEquiv adj3 E α₁ (by decide : (0 : Fin 3) ≤ 1) s₀ s₁).symm M1pair.1
  let m₂ := (pi3HomEquiv adj3 E α₂ (by decide : (1 : Fin 3) ≤ 2) s₁ s₂).symm M2pair.1
  exact
    { a' := a', s₁ := s₁, b' := b', α₁ := α₁, α₂ := α₂, c₁ := c₁, c₂ := c₂, m₁ := m₁, m₂ := m₂
      hα := hα, hc12 := hβ, hb' := rfl
      hc1 := by dsimp [c₁, β₁]; simp
      hc2 := by dsimp [c₂, β₂]; simp
      hSubA' := hSubA', hSubL1 := hSubL1, hSubL2 := hSubL2, hEq := hS1obj
      hap1 := by
        have h := Equiv.apply_symm_apply
          (pi3HomEquiv adj3 E α₁ (by decide : (0 : Fin 3) ≤ 1) s₀ s₁) M1pair.1
        change (pi3HomEquiv adj3 E α₁ _ s₀ s₁ m₁).app c₁ = _
        rw [h]; exact M1pair.2
      hap2 := by
        have h := Equiv.apply_symm_apply
          (pi3HomEquiv adj3 E α₂ (by decide : (1 : Fin 3) ≤ 2) s₁ s₂) M2pair.1
        change (pi3HomEquiv adj3 E α₂ _ s₁ s₂ m₂).app c₂ = _
        rw [h]; exact M2pair.2 }

private lemma mkQGenData_comp {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3) (E : Over (Cat.of (↑B × Fin 3)))
    {a₀ a₁ : ↑A} {α : a₀ ⟶ a₁}
    {s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₀, 0) }}
    {s₂ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₁, 2) }}
    (hSubL : Subsingleton (MorphLift f α))
    (m : { m : s₀.1 ⟶ s₂.1 //
      (Pi3.obj E).hom.toFunctor.map m =
        eqToHom s₀.2 ≫ (α, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm })
    {b₀ : Fiber f a₀} {b₁ : Fiber f a₁} {c₀ : ArrowCross f α b₀ b₁}
    {q : CoendGen E ((pi3ObjEquiv adj3 E a₀ 0 s₀).left.toFunctor.obj (fiberCatObj f a₀ b₀))
      ((pi3ObjEquiv adj3 E a₁ 2 s₂).left.toFunctor.obj (fiberCatObj f a₁ b₁))}
    (hq : q.fst ≫ q.snd =
      (pi3HomEquiv adj3 E α (by decide : (0 : Fin 3) ≤ 2) s₀ s₂ m).app c₀)
    (d : QGenData adj3 E α s₀ s₂ c₀ q) :
    d.toGen.fst ≫ d.toGen.snd = m.1 := by
  have hm12 : (Pi3.obj E).hom.toFunctor.map (d.m₁.1 ≫ d.m₂.1) =
      eqToHom s₀.2 ≫ (α, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm := by
    have h1 := map_comp_prod_over (Pi3.obj E).hom s₀.2 d.s₁.2 s₂.2 d.m₁.2 d.m₂.2
    rw [d.hα] at h1; exact h1
  refine homEqOfApp adj3 E (by decide : (0 : Fin 3) ≤ 2) s₀ s₂ c₀ hSubL ⟨d.m₁.1 ≫ d.m₂.1, hm12⟩ m ?_
  rw [pi3HomEquiv_comp_eq adj3 E d.hα _ _ s₀ d.s₁ s₂ d.m₁ d.m₂ hm12 d.c₁ d.c₂ c₀ d.hc12,
    d.hap1, d.hap2]
  simp [Category.assoc, hq]

private lemma mkQGenData_rel {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3) (hSC : StrongCond f)
    (E : Over (Cat.of (↑B × Fin 3))) {a₀ a₁ : ↑A} {α : a₀ ⟶ a₁}
    {s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₀, 0) }}
    {s₂ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₁, 2) }}
    {b₀ : Fiber f a₀} {b₁ : Fiber f a₁} {c₀ : ArrowCross f α b₀ b₁}
    {q q' : CoendGen E ((pi3ObjEquiv adj3 E a₀ 0 s₀).left.toFunctor.obj (fiberCatObj f a₀ b₀))
      ((pi3ObjEquiv adj3 E a₁ 2 s₂).left.toFunctor.obj (fiberCatObj f a₁ b₁))}
    (d : QGenData adj3 E α s₀ s₂ c₀ q) (d' : QGenData adj3 E α s₀ s₂ c₀ q')
    (hrel : CoendRel E ((pi3ObjEquiv adj3 E a₀ 0 s₀).left.toFunctor.obj (fiberCatObj f a₀ b₀))
      ((pi3ObjEquiv adj3 E a₁ 2 s₂).left.toFunctor.obj (fiberCatObj f a₁ b₁)) q q') :
    Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1) d.toGen =
      Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1) d'.toGen := by
  have hDisc := fun a => (hSC.1 a).2
  let S₀ := pi3ObjEquiv adj3 E a₀ 0 s₀
  let S₂ := pi3ObjEquiv adj3 E a₁ 2 s₂
  let e₀ : { s : ↑E.left // E.hom.toFunctor.obj s = (b₀.1, 0) } :=
    ⟨S₀.left.toFunctor.obj (fiberCatObj f a₀ b₀), fiberSec_obj S₀ b₀⟩
  let e₂ : { s : ↑E.left // E.hom.toFunctor.obj s = (b₁.1, 2) } :=
    ⟨S₂.left.toFunctor.obj (fiberCatObj f a₁ b₁), fiberSec_obj S₂ b₁⟩
  obtain ⟨v, hv1, hv2⟩ := hrel
  obtain ⟨hv_map, hβfst, hβsnd⟩ := coendRel_unpack (X := E) (s₀ := e₀) (s₂ := e₂) v hv1 hv2
  let δ : d.b'.1 ⟶ d'.b'.1 := eqToHom d.hb' ≫ (E.hom.toFunctor.map v).1 ≫ eqToHom d'.hb'.symm
  let γ : d.a' ⟶ d'.a' := eqToHom d.b'.2.symm ≫ f.toFunctor.map δ ≫ eqToHom d'.b'.2
  let cγ : ArrowCross f γ d.b' d'.b' := ⟨δ, by simp [γ]⟩
  have ⟨hSubLγ, _⟩ := subsingleton_of_lift_dom hSC d.hSubA' γ ⟨⟨d.b', d'.b', cγ.hom, cγ.map_eq⟩⟩
  have hwv : E.hom.toFunctor.map (eqToHom d.hEq ≫ v ≫ eqToHom d'.hEq.symm) =
      eqToHom (fiberSec_obj (pi3ObjEquiv adj3 E d.a' 1 d.s₁) d.b') ≫
        (cγ.hom, homOfLE (le_refl (1 : Fin 3))) ≫
        eqToHom (fiberSec_obj (pi3ObjEquiv adj3 E d'.a' 1 d'.s₁) d'.b').symm := by
    have hvm : E.hom.toFunctor.map v =
        eqToHom (_root_.Prod.ext d.hb'.symm q.mid_deg : E.hom.toFunctor.obj q.mid = (d.b'.1, 1)) ≫
          ((cγ.hom, homOfLE (le_refl (1 : Fin 3))) : (d.b'.1, 1) ⟶ (d'.b'.1, 1)) ≫
          eqToHom (_root_.Prod.ext d'.hb'.symm q'.mid_deg :
            E.hom.toFunctor.obj q'.mid = (d'.b'.1, 1)).symm :=
      prod3_hom_conj_fst (le_refl (1 : Fin 3))
        (_root_.Prod.ext d.hb'.symm q.mid_deg) (_root_.Prod.ext d'.hb'.symm q'.mid_deg)
        (E.hom.toFunctor.map v) cγ.hom rfl
    refine (functor_map_eqToHom_conj E.hom.toFunctor d.hEq d'.hEq.symm v).trans ?_
    refine (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) hvm).trans ?_
    exact eqToHom_double_wrap (C := ↑B × Fin 3) (c := (d.b'.1, 1)) (d := (d'.b'.1, 1))
      _ _ _ _ _ _ (cγ.hom, homOfLE (le_refl (1 : Fin 3)))
  let Upair := mkSingleMS hDisc (le_refl (1 : Fin 3)) cγ hSubLγ
    (eqToHom d.hEq ≫ v ≫ eqToHom d'.hEq.symm) hwv
  let u := (pi3HomEquiv adj3 E γ (le_refl (1 : Fin 3)) d.s₁ d'.s₁).symm Upair.1
  have hapU : (pi3HomEquiv adj3 E γ (le_refl (1 : Fin 3)) d.s₁ d'.s₁ u).app cγ =
      eqToHom d.hEq ≫ v ≫ eqToHom d'.hEq.symm := by
    rw [Equiv.apply_symm_apply]; exact Upair.2
  have hc1γ : d.c₁.hom ≫ cγ.hom = d'.c₁.hom := by
    rw [d.hc1, d'.hc1]; dsimp [cγ, δ]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have h := congrArg (· ≫ eqToHom d'.hb'.symm) hβfst
    simpa [Category.assoc] using h
  have hγc2 : cγ.hom ≫ d'.c₂.hom = d.c₂.hom := by
    rw [d.hc2, d'.hc2]; dsimp [cγ, δ]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have h := congrArg (eqToHom d.hb' ≫ ·) hβsnd
    simpa [Category.assoc] using h
  have hαfst : d.α₁ ≫ γ = d'.α₁ := by
    have hcomp := congrArg f.toFunctor.map hc1γ
    rw [f.toFunctor.map_comp, d.c₁.map_eq, cγ.map_eq, d'.c₁.map_eq] at hcomp
    have h2 := congrArg (fun t => eqToHom b₀.2.symm ≫ t ≫ eqToHom d'.b'.2) hcomp
    simpa [Category.assoc] using h2
  have hαsnd : γ ≫ d'.α₂ = d.α₂ := by
    have hcomp := congrArg f.toFunctor.map hγc2
    rw [f.toFunctor.map_comp, cγ.map_eq, d'.c₂.map_eq, d.c₂.map_eq] at hcomp
    have h2 := congrArg (fun t => eqToHom d.b'.2.symm ≫ t ≫ eqToHom b₁.2) hcomp
    simpa [Category.assoc] using h2
  have h1 : d.m₁.1 ≫ u.1 = d'.m₁.1 := by
    have hm := map_comp_prod_over (Pi3.obj E).hom s₀.2 d.s₁.2 d'.s₁.2 d.m₁.2 u.2
    rw [hαfst] at hm
    refine homEqOfApp adj3 E (by decide : (0 : Fin 3) ≤ 1) s₀ d'.s₁ d'.c₁ d'.hSubL1 ⟨_, hm⟩ d'.m₁ ?_
    rw [pi3HomEquiv_comp_eq adj3 E hαfst _ _ s₀ d.s₁ d'.s₁ d.m₁ u hm d.c₁ cγ d'.c₁ hc1γ,
      d.hap1, hapU, d'.hap1]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc q.fst v, hv1]
  have h2 : d.m₂.1 = u.1 ≫ d'.m₂.1 := by
    have hm := map_comp_prod_over (Pi3.obj E).hom d.s₁.2 d'.s₁.2 s₂.2 u.2 d'.m₂.2
    rw [hαsnd] at hm
    refine (homEqOfApp adj3 E (by decide : (1 : Fin 3) ≤ 2) d.s₁ s₂ d.c₂ d.hSubL2
      ⟨_, hm⟩ d.m₂ ?_).symm
    rw [pi3HomEquiv_comp_eq adj3 E hαsnd _ _ d.s₁ d'.s₁ s₂ u d'.m₂ hm cγ d'.c₂ d.c₂ hγc2,
      hapU, d'.hap2, d.hap2]
    simp [Category.assoc, hv2]
  exact Quot.sound ⟨u.1, h1, h2⟩

private lemma mkQGenData_of_gen {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3) (hSC : StrongCond f)
    (E : Over (Cat.of (↑B × Fin 3))) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    (s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₀, 0) })
    (s₂ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₁, 2) })
    (hSub0 : Subsingleton (Fiber f a₀)) (hSub1 : Subsingleton (Fiber f a₁))
    (m : { m : s₀.1 ⟶ s₂.1 //
      (Pi3.obj E).hom.toFunctor.map m =
        eqToHom s₀.2 ≫ (α, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm })
    {b₀ : Fiber f a₀} {b₁ : Fiber f a₁} (c₀ : ArrowCross f α b₀ b₁)
    (g : CoendGen (Pi3.obj E) s₀.1 s₂.1) (hg : g.fst ≫ g.snd = m.1) :
    ∃ (q : CoendGen E ((pi3ObjEquiv adj3 E a₀ 0 s₀).left.toFunctor.obj (fiberCatObj f a₀ b₀))
        ((pi3ObjEquiv adj3 E a₁ 2 s₂).left.toFunctor.obj (fiberCatObj f a₁ b₁)))
      (hq : q.fst ≫ q.snd =
        (pi3HomEquiv adj3 E α (by decide : (0 : Fin 3) ≤ 2) s₀ s₂ m).app c₀),
      Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1) g =
        Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1)
          (mkQGenData adj3 hSC E α s₀ s₂ hSub0 hSub1 m c₀ q hq).toGen := by
  have hDisc := fun a => (hSC.1 a).2
  let S₀ := pi3ObjEquiv adj3 E a₀ 0 s₀
  let S₂ := pi3ObjEquiv adj3 E a₁ 2 s₂
  let M := pi3HomEquiv adj3 E α (by decide : (0 : Fin 3) ≤ 2) s₀ s₂ m
  obtain ⟨hm₁, hm₂, hα⟩ := coendGen_unpack g (by rw [hg]; exact m.2)
  let a' := ((Pi3.obj E).hom.toFunctor.obj g.mid).1
  let s₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a', 1) } :=
    ⟨g.mid, _root_.Prod.ext rfl g.mid_deg⟩
  let α₁ : a₀ ⟶ a' :=
    eqToHom (congrArg _root_.Prod.fst s₀.2).symm ≫ ((Pi3.obj E).hom.toFunctor.map g.fst).1
  let α₂ : a' ⟶ a₁ :=
    ((Pi3.obj E).hom.toFunctor.map g.snd).1 ≫ eqToHom (congrArg _root_.Prod.fst s₂.2)
  have hα' : α₁ ≫ α₂ = α := hα
  obtain ⟨b', c₁, c₂, hc12⟩ := exists_lift_of_adj3 adj3 α₁ α₂
    (⟨c₀.hom, by rw [hα', c₀.map_eq]⟩ : ArrowCross f (α₁ ≫ α₂) b₀ b₁)
  let S₁ := pi3ObjEquiv adj3 E a' 1 s₁
  let M₁ := pi3HomEquiv adj3 E α₁ (by decide : (0 : Fin 3) ≤ 1) s₀ s₁ ⟨g.fst, hm₁⟩
  let M₂ := pi3HomEquiv adj3 E α₂ (by decide : (1 : Fin 3) ≤ 2) s₁ s₂ ⟨g.snd, hm₂⟩
  let q : CoendGen E (S₀.left.toFunctor.obj (fiberCatObj f a₀ b₀))
      (S₂.left.toFunctor.obj (fiberCatObj f a₁ b₁)) :=
    ⟨S₁.left.toFunctor.obj (fiberCatObj f a' b'),
      congrArg _root_.Prod.snd (fiberSec_obj S₁ b'), M₁.app c₁, M₂.app c₂⟩
  have hq : q.fst ≫ q.snd = M.app c₀ := by
    have hm12 : (Pi3.obj E).hom.toFunctor.map (g.fst ≫ g.snd) =
        eqToHom s₀.2 ≫ (α, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm := by
      rw [hg]; exact m.2
    have hcomp := pi3HomEquiv_comp_eq adj3 E hα' _ _ s₀ s₁ s₂ ⟨g.fst, hm₁⟩ ⟨g.snd, hm₂⟩
      hm12 c₁ c₂ c₀ hc12
    have hgm : (⟨g.fst ≫ g.snd, hm12⟩ :
        { u : s₀.1 ⟶ s₂.1 //
          (Pi3.obj E).hom.toFunctor.map u =
            eqToHom s₀.2 ≫ (α, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm }) =
        m := Subtype.ext hg
    rw [hgm] at hcomp; exact hcomp.symm
  refine ⟨q, hq, ?_⟩
  let d := mkQGenData adj3 hSC E α s₀ s₂ hSub0 hSub1 m c₀ q hq
  have ⟨hSubL1, hSubA'⟩ := subsingleton_of_lift_dom hSC hSub0 α₁ ⟨⟨b₀, b', c₁.hom, c₁.map_eq⟩⟩
  have ⟨hSubL2, _⟩ := subsingleton_of_lift_cod hSC hSub1 α₂ ⟨⟨b', b₁, c₂.hom, c₂.map_eq⟩⟩
  have hbq_val : d.b'.1 = b'.1 := d.hb'.trans (congrArg _root_.Prod.fst (fiberSec_obj S₁ b'))
  have haq' : a' = d.a' := b'.2.symm.trans ((congrArg f.toFunctor.obj hbq_val.symm).trans d.b'.2)
  let γ : a' ⟶ d.a' := eqToHom haq'
  let cγ : ArrowCross f γ b' d.b' := ⟨eqToHom hbq_val.symm, by rw [functor_map_eqToHom]; simp [γ]⟩
  have ⟨hSubLγ, _⟩ := subsingleton_of_lift_dom hSC hSubA' γ ⟨⟨b', d.b', cγ.hom, cγ.map_eq⟩⟩
  have hwu : E.hom.toFunctor.map (eqToHom d.hEq.symm : S₁.left.toFunctor.obj (fiberCatObj f a' b') ⟶
        (pi3ObjEquiv adj3 E d.a' 1 d.s₁).left.toFunctor.obj (fiberCatObj f d.a' d.b')) =
      eqToHom (fiberSec_obj S₁ b') ≫ (cγ.hom, homOfLE (le_refl (1 : Fin 3))) ≫
        eqToHom (fiberSec_obj (pi3ObjEquiv adj3 E d.a' 1 d.s₁) d.b').symm :=
    (functor_map_eqToHom E.hom.toFunctor d.hEq.symm).trans
      (eqToHom_prod3_eq (fiberSec_obj S₁ b')
        (fiberSec_obj (pi3ObjEquiv adj3 E d.a' 1 d.s₁) d.b') hbq_val.symm _)
  let Upair := mkSingleMS hDisc (le_refl (1 : Fin 3)) cγ hSubLγ (eqToHom d.hEq.symm) hwu
  let u := (pi3HomEquiv adj3 E γ (le_refl (1 : Fin 3)) s₁ d.s₁).symm Upair.1
  have hapU : (pi3HomEquiv adj3 E γ (le_refl (1 : Fin 3)) s₁ d.s₁ u).app cγ =
      eqToHom d.hEq.symm := by
    rw [Equiv.apply_symm_apply]; exact Upair.2
  have hcq1_eq : c₁.hom ≫ cγ.hom = d.c₁.hom := by
    have hfst := prod3_hom_conj_fst_eq (fiberSec_obj S₀ b₀) (fiberSec_obj S₁ b') (M₁.map_over c₁)
    rw [d.hc1]; dsimp [cγ, q]
    rw [hfst]; simp [Category.assoc]
  have hcq2_eq : cγ.hom ≫ d.c₂.hom = c₂.hom := by
    have hfst := prod3_hom_conj_fst_eq (fiberSec_obj S₁ b') (fiberSec_obj S₂ b₁) (M₂.map_over c₂)
    rw [d.hc2]; dsimp [cγ, q]
    rw [hfst]; simp [Category.assoc]
  have hαfst : α₁ ≫ γ = d.α₁ := by
    have hcomp := congrArg f.toFunctor.map hcq1_eq
    rw [f.toFunctor.map_comp, c₁.map_eq, cγ.map_eq, d.c₁.map_eq] at hcomp
    have h2 := congrArg (fun t => eqToHom b₀.2.symm ≫ t ≫ eqToHom d.b'.2) hcomp
    simpa [Category.assoc] using h2
  have hαsnd : γ ≫ d.α₂ = α₂ := by
    have hcomp := congrArg f.toFunctor.map hcq2_eq
    rw [f.toFunctor.map_comp, cγ.map_eq, d.c₂.map_eq, c₂.map_eq] at hcomp
    have h2 := congrArg (fun t => eqToHom b'.2.symm ≫ t ≫ eqToHom b₁.2) hcomp
    simpa [Category.assoc] using h2
  have h1 : g.fst ≫ u.1 = d.m₁.1 := by
    have hm := map_comp_prod_over (Pi3.obj E).hom s₀.2 s₁.2 d.s₁.2 hm₁ u.2
    rw [hαfst] at hm
    refine homEqOfApp adj3 E (by decide : (0 : Fin 3) ≤ 1) s₀ d.s₁ d.c₁ d.hSubL1 ⟨_, hm⟩ d.m₁ ?_
    rw [pi3HomEquiv_comp_eq adj3 E hαfst _ _ s₀ s₁ d.s₁ ⟨g.fst, hm₁⟩ u hm c₁ cγ d.c₁ hcq1_eq,
      hapU, d.hap1]
  have h2 : g.snd = u.1 ≫ d.m₂.1 := by
    have hm := map_comp_prod_over (Pi3.obj E).hom s₁.2 d.s₁.2 s₂.2 u.2 d.m₂.2
    rw [hαsnd] at hm
    refine (homEqOfApp adj3 E (by decide : (1 : Fin 3) ≤ 2) s₁ s₂ c₂ hSubL2
      ⟨_, hm⟩ ⟨g.snd, hm₂⟩ ?_).symm
    rw [pi3HomEquiv_comp_eq adj3 E hαsnd _ _ s₁ d.s₁ s₂ u d.m₂ hm cγ d.c₂ c₂ hcq2_eq,
      hapU, d.hap2]
    simp; rfl
  exact Quot.sound ⟨u.1, h1, h2⟩

/-- Sufficiency Case B: `α : a₀ ⟶ a₁` has a unique lift and singleton endpoint fibers. -/
private lemma suff_case_singleton {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3) (hSC : StrongCond f)
    (E : Over (Cat.of (↑B × Fin 3)))
    (hEBij : ∀ (x z : ↑E.left), deg E x = 0 → deg E z = 2 → Function.Bijective (compMap E x z))
    {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    (s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₀, 0) })
    (s₂ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₁, 2) })
    (l₀ : MorphLift f α) (hSubL : Subsingleton (MorphLift f α))
    (hSub0 : Subsingleton (Fiber f a₀)) (hSub1 : Subsingleton (Fiber f a₁))
    (m : { m : s₀.1 ⟶ s₂.1 //
      (Pi3.obj E).hom.toFunctor.map m =
        eqToHom s₀.2 ≫ (α, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm }) :
    (∃ c : Coend (Pi3.obj E) s₀.1 s₂.1, compMap (Pi3.obj E) s₀.1 s₂.1 c = m.1) ∧
    ∀ g₁ g₂ : CoendGen (Pi3.obj E) s₀.1 s₂.1,
      g₁.fst ≫ g₁.snd = m.1 → g₂.fst ≫ g₂.snd = m.1 →
      Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1) g₁ =
        Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1) g₂ := by
  let S₀ := pi3ObjEquiv adj3 E a₀ 0 s₀
  let S₂ := pi3ObjEquiv adj3 E a₁ 2 s₂
  let M := pi3HomEquiv adj3 E α (by decide : (0 : Fin 3) ≤ 2) s₀ s₂ m
  let b₀ : Fiber f a₀ := l₀.dom
  let b₁ : Fiber f a₁ := l₀.cod
  let c₀ : ArrowCross f α b₀ b₁ := ⟨l₀.hom, l₀.map_eq⟩
  let e₀ : { s : ↑E.left // E.hom.toFunctor.obj s = (b₀.1, 0) } :=
    ⟨S₀.left.toFunctor.obj (fiberCatObj f a₀ b₀), fiberSec_obj S₀ b₀⟩
  let e₂ : { s : ↑E.left // E.hom.toFunctor.obj s = (b₁.1, 2) } :=
    ⟨S₂.left.toFunctor.obj (fiberCatObj f a₁ b₁), fiberSec_obj S₂ b₁⟩
  have hgOfQ_eqv : ∀ {q q' : CoendGen E e₀.1 e₂.1}
      (hr : Relation.EqvGen (CoendRel E e₀.1 e₂.1) q q')
      (hq : q.fst ≫ q.snd = M.app c₀) (hq' : q'.fst ≫ q'.snd = M.app c₀),
      Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1)
        (mkQGenData adj3 hSC E α s₀ s₂ hSub0 hSub1 m c₀ q hq).toGen =
      Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1)
        (mkQGenData adj3 hSC E α s₀ s₂ hSub0 hSub1 m c₀ q' hq').toGen := by
    intro q q' hr
    induction hr with
    | rel _ _ h => intro hq hq'; exact mkQGenData_rel adj3 hSC E _ _ h
    | refl _ => intro hq hq'; rfl
    | symm _ _ _ ih => intro hq hq'; exact (ih hq' hq).symm
    | trans q1 q2 q3 hr1 _ ih1 ih2 =>
      intro hq1 hq3
      have hq2 : q2.fst ≫ q2.snd = M.app c₀ := by
        have hcomp : compMap E e₀.1 e₂.1 (Quot.mk _ q1) = compMap E e₀.1 e₂.1 (Quot.mk _ q2) :=
          congrArg (compMap E e₀.1 e₂.1) (Quot.eq.mpr hr1)
        exact hcomp.symm.trans hq1
      exact (ih1 hq1 hq2).trans (ih2 hq2 hq3)
  constructor
  · obtain ⟨c, hc⟩ := (hEBij e₀.1 e₂.1 (congrArg _root_.Prod.snd e₀.2)
      (congrArg _root_.Prod.snd e₂.2)).2 (M.app c₀)
    induction c using Quot.ind with
    | _ q =>
      exact ⟨Quot.mk _ (mkQGenData adj3 hSC E α s₀ s₂ hSub0 hSub1 m c₀ q hc).toGen,
        mkQGenData_comp adj3 E hSubL m hc _⟩
  · intro g₁ g₂ hg₁ hg₂
    obtain ⟨q₁, hq₁, he1⟩ := mkQGenData_of_gen adj3 hSC E α s₀ s₂ hSub0 hSub1 m c₀ g₁ hg₁
    obtain ⟨q₂, hq₂, he2⟩ := mkQGenData_of_gen adj3 hSC E α s₀ s₂ hSub0 hSub1 m c₀ g₂ hg₂
    have hqq : Quot.mk (CoendRel E e₀.1 e₂.1) q₁ = Quot.mk (CoendRel E e₀.1 e₂.1) q₂ :=
      (hEBij e₀.1 e₂.1 (congrArg _root_.Prod.snd e₀.2)
        (congrArg _root_.Prod.snd e₂.2)).1 (hq₁.trans hq₂.symm)
    exact he1.trans ((hgOfQ_eqv (Quot.eq.mp hqq) hq₁ hq₂).trans he2.symm)

/-- Identity arrow cross over `𝟙 a` at `b : Fiber f a`. -/
private def idCross {B A : Cat.{0, 0}} {f : B ⟶ A} {a : ↑A} (b : Fiber f a) :
    ArrowCross f (𝟙 a) b b :=
  ⟨𝟙 b.1, by simp⟩

/-- Build a diagonal `MorphSection` over `(𝟙 a, hle)` from a pointwise family `w b`. -/
private noncomputable def mkDiagMS {B A : Cat.{0, 0}} {f : B ⟶ A}
    (hDisc : ∀ (a : ↑A) (b₀ b₁ : Fiber f a) (β : b₀.1 ⟶ b₁.1),
      f.toFunctor.map β = eqToHom (b₀.2.trans b₁.2.symm) → ∃ h : b₀.1 = b₁.1, β = eqToHom h)
    {E : Over (Cat.of (↑B × Fin 3))} {a : ↑A} {i j : Fin 3} (hle : i ≤ j)
    {T₀ : Over.mk (fiberToB3 f a i) ⟶ E} {T₁ : Over.mk (fiberToB3 f a j) ⟶ E}
    (w : ∀ b : Fiber f a, T₀.left.toFunctor.obj (fiberCatObj f a b) ⟶
      T₁.left.toFunctor.obj (fiberCatObj f a b))
    (hw : ∀ b, E.hom.toFunctor.map (w b) =
      eqToHom (fiberSec_obj T₀ b) ≫ (𝟙 b.1, homOfLE hle) ≫ eqToHom (fiberSec_obj T₁ b).symm) :
    { ms : MorphSection f E (𝟙 a) hle T₀ T₁ // ∀ b, ms.app (idCross b) = w b } := by
  let appF : ∀ {b₀ b₁ : Fiber f a}, ArrowCross f (𝟙 a) b₀ b₁ →
      (T₀.left.toFunctor.obj (fiberCatObj f a b₀) ⟶
        T₁.left.toFunctor.obj (fiberCatObj f a b₁)) := fun {b₀ b₁} c =>
    have hfib : b₀ = b₁ :=
      Subtype.ext (hDisc a b₀ b₁ c.hom (by simpa using c.map_eq)).choose
    w b₀ ≫ eqToHom (congrArg (fun b => T₁.left.toFunctor.obj (fiberCatObj f a b)) hfib)
  refine ⟨{ app := appF
            map_over := fun {b₀ b₁} c => by
              obtain ⟨hb, hh⟩ := hDisc a b₀ b₁ c.hom (by simpa using c.map_eq)
              have hfib : b₀ = b₁ := Subtype.ext hb; subst hfib
              have hc : c = idCross b₀ := arrowCross_ext (hh.trans (eqToHom_refl _ _)); subst hc
              change E.hom.toFunctor.map (w b₀ ≫ eqToHom rfl) = _
              rw [eqToHom_refl, Category.comp_id]
              exact hw b₀
            nat_left := fun u c => nat_left_discrete hDisc appF u c
            nat_right := fun c v => nat_right_discrete hDisc appF c v }, fun b => by
    change w b ≫ eqToHom rfl = w b; simp⟩

/-- Equality of `Pi3` morphisms over `(𝟙 a, hle)` from pointwise equality at `idCross b`. -/
private lemma homEqDiag {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3)
    (hDisc : ∀ (a : ↑A) (b₀ b₁ : Fiber f a) (β : b₀.1 ⟶ b₁.1),
      f.toFunctor.map β = eqToHom (b₀.2.trans b₁.2.symm) → ∃ h : b₀.1 = b₁.1, β = eqToHom h)
    (E : Over (Cat.of (↑B × Fin 3))) {a : ↑A} {i j : Fin 3} (hle : i ≤ j)
    (t₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, i) })
    (t₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, j) })
    (u v : { m : t₀.1 ⟶ t₁.1 //
      (Pi3.obj E).hom.toFunctor.map m = eqToHom t₀.2 ≫ (𝟙 a, homOfLE hle) ≫ eqToHom t₁.2.symm })
    (happ : ∀ b, (pi3HomEquiv adj3 E (𝟙 a) hle t₀ t₁ u).app (idCross b) =
      (pi3HomEquiv adj3 E (𝟙 a) hle t₀ t₁ v).app (idCross b)) :
    u.1 = v.1 := by
  have hms : pi3HomEquiv adj3 E (𝟙 a) hle t₀ t₁ u = pi3HomEquiv adj3 E (𝟙 a) hle t₀ t₁ v := by
    refine morphSection_ext fun {b₀ b₁} c => ?_
    obtain ⟨hb, hh⟩ := hDisc a b₀ b₁ c.hom (by simpa using c.map_eq)
    have hfib : b₀ = b₁ := Subtype.ext hb; subst hfib
    have hc : c = idCross b₀ := arrowCross_ext (hh.trans (eqToHom_refl _ _)); subst hc
    exact happ b₀
  exact congrArg Subtype.val ((pi3HomEquiv adj3 E (𝟙 a) hle t₀ t₁).injective hms)

private lemma factor_id_of_not_subsingleton {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3) (hSC : StrongCond f)
    {a a' : ↑A} (hNotSub : ¬ Subsingleton (Fiber f a))
    (α₁ : a ⟶ a') (α₂ : a' ⟶ a) (hα : α₁ ≫ α₂ = 𝟙 a) :
    ∃ ha : a' = a, α₁ = eqToHom ha.symm ∧ α₂ = eqToHom ha := by
  have hNonA : Nonempty (Fiber f a) := by
    by_contra hE; exact hNotSub ⟨fun x => False.elim (hE ⟨x⟩)⟩
  obtain ⟨b⟩ := hNonA
  obtain ⟨b', c₁, _, _⟩ := exists_lift_of_adj3 adj3 α₁ α₂
    (⟨𝟙 b.1, by rw [hα]; simp⟩ : ArrowCross f (α₁ ≫ α₂) b b)
  by_cases hId : ∃ h : a = a', α₁ = eqToHom h
  · obtain ⟨h, hα₁⟩ := hId
    refine ⟨h.symm, hα₁, ?_⟩
    calc α₂ = (eqToHom h.symm ≫ eqToHom h) ≫ α₂ := by simp
      _ = eqToHom h.symm ≫ (α₁ ≫ α₂) := by rw [← hα₁, Category.assoc]
      _ = eqToHom h.symm := by rw [hα, Category.comp_id]
  · exact False.elim (hNotSub (hSC.2.1 α₁ (fun h hα₁ => hId ⟨h, hα₁⟩)
      ⟨⟨b, b', c₁.hom, c₁.map_eq⟩⟩).2.1)

private lemma coendGen_E_over_id {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3) (hSC : StrongCond f)
    (E : Over (Cat.of (↑B × Fin 3))) {a : ↑A} (hNotSub : ¬ Subsingleton (Fiber f a))
    (b : Fiber f a)
    (e₀ : { s : ↑E.left // E.hom.toFunctor.obj s = (b.1, 0) })
    (e₂ : { s : ↑E.left // E.hom.toFunctor.obj s = (b.1, 2) })
    (q : CoendGen E e₀.1 e₂.1)
    (hq_map : E.hom.toFunctor.map (q.fst ≫ q.snd) =
      eqToHom e₀.2 ≫ (𝟙 b.1, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom e₂.2.symm) :
    ∃ hmid : E.hom.toFunctor.obj q.mid = (b.1, 1),
      E.hom.toFunctor.map q.fst =
        eqToHom e₀.2 ≫ (𝟙 b.1, homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫ eqToHom hmid.symm ∧
      E.hom.toFunctor.map q.snd =
        eqToHom hmid ≫ (𝟙 b.1, homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom e₂.2.symm := by
  have hDisc := fun a' => (hSC.1 a').2
  obtain ⟨hq1, hq2, hβ⟩ := coendGen_unpack (X := E) (s₀ := e₀) (s₂ := e₂) q hq_map
  let b' := (E.hom.toFunctor.obj q.mid).1
  let β₁ : b.1 ⟶ b' :=
    eqToHom (congrArg _root_.Prod.fst e₀.2).symm ≫ (E.hom.toFunctor.map q.fst).1
  let β₂ : b' ⟶ b.1 :=
    (E.hom.toFunctor.map q.snd).1 ≫ eqToHom (congrArg _root_.Prod.fst e₂.2)
  have hβ' : β₁ ≫ β₂ = 𝟙 b.1 := hβ
  let α₁ : a ⟶ f.toFunctor.obj b' := eqToHom b.2.symm ≫ f.toFunctor.map β₁
  let α₂ : f.toFunctor.obj b' ⟶ a := f.toFunctor.map β₂ ≫ eqToHom b.2
  have hα : α₁ ≫ α₂ = 𝟙 a := by
    dsimp [α₁, α₂]
    rw [Category.assoc, ← Category.assoc (f.toFunctor.map β₁), ← f.toFunctor.map_comp, hβ',
      f.toFunctor.map_id]; simp
  obtain ⟨ha, hα₁, _⟩ := factor_id_of_not_subsingleton adj3 hSC hNotSub α₁ α₂ hα
  have hfb1 : f.toFunctor.map β₁ = eqToHom (b.2.trans ha.symm) := by
    have h1 := congrArg (eqToHom b.2 ≫ ·) hα₁
    simpa [α₁, Category.assoc] using h1
  obtain ⟨hb, hβ₁⟩ := hDisc a b ⟨b', ha⟩ β₁ hfb1
  have hβ₂ : β₂ = eqToHom hb.symm := by
    calc β₂ = (eqToHom hb.symm ≫ eqToHom hb) ≫ β₂ := by simp
      _ = eqToHom hb.symm ≫ (β₁ ≫ β₂) := by rw [← hβ₁, Category.assoc]
      _ = eqToHom hb.symm := by rw [hβ', Category.comp_id]
  have hmid' : E.hom.toFunctor.obj q.mid = (b', 1) := _root_.Prod.ext rfl q.mid_deg
  have hmid : E.hom.toFunctor.obj q.mid = (b.1, 1) := _root_.Prod.ext hb.symm q.mid_deg
  refine ⟨hmid, ?_, ?_⟩
  · have hq1a : E.hom.toFunctor.map q.fst =
        eqToHom e₀.2 ≫ ((β₁, homOfLE (by decide : (0 : Fin 3) ≤ 1)) : (b.1, 0) ⟶ (b', 1)) ≫
          eqToHom hmid'.symm := hq1
    refine hq1a.trans ?_
    rw [hβ₁]
    exact eqToHom_prod3_right (by decide : (0 : Fin 3) ≤ 1) e₀.2 hmid' hmid hb.symm
  · have hq2a : E.hom.toFunctor.map q.snd =
        eqToHom hmid' ≫ ((β₂, homOfLE (by decide : (1 : Fin 3) ≤ 2)) : (b', 1) ⟶ (b.1, 2)) ≫
          eqToHom e₂.2.symm := hq2
    refine hq2a.trans ?_
    rw [hβ₂]
    exact eqToHom_prod3_left (by decide : (1 : Fin 3) ≤ 2) hmid' hmid e₂.2 hb.symm

/-- Tuple of per-fiber factorizations of `m` over `𝟙 a` (Case C). -/
private abbrev FibTuple {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3) (E : Over (Cat.of (↑B × Fin 3))) (a : ↑A)
    (s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 0) })
    (s₂ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 2) })
    (m : { m : s₀.1 ⟶ s₂.1 //
      (Pi3.obj E).hom.toFunctor.map m =
        eqToHom s₀.2 ≫ (𝟙 a, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm }) : Type :=
  ∀ b : Fiber f a,
    { q : CoendGen E ((pi3ObjEquiv adj3 E a 0 s₀).left.toFunctor.obj (fiberCatObj f a b))
        ((pi3ObjEquiv adj3 E a 2 s₂).left.toFunctor.obj (fiberCatObj f a b)) //
      q.fst ≫ q.snd = (pi3HomEquiv adj3 E (𝟙 a) (by decide : (0 : Fin 3) ≤ 2) s₀ s₂ m).app
        (idCross b) }

/-- Data bundling a lifted `CoendGen` in `Pi3.obj E` from a `FibTuple` (Case C). -/
private structure TupleGenData {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3) (E : Over (Cat.of (↑B × Fin 3))) (a : ↑A)
    (s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 0) })
    (s₂ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 2) })
    (m : { m : s₀.1 ⟶ s₂.1 //
      (Pi3.obj E).hom.toFunctor.map m =
        eqToHom s₀.2 ≫ (𝟙 a, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm })
    (p : FibTuple adj3 E a s₀ s₂ m) where
  s₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 1) }
  m₁ : { m : s₀.1 ⟶ s₁.1 //
    (Pi3.obj E).hom.toFunctor.map m =
      eqToHom s₀.2 ≫ (𝟙 a, homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫ eqToHom s₁.2.symm }
  m₂ : { m : s₁.1 ⟶ s₂.1 //
    (Pi3.obj E).hom.toFunctor.map m =
      eqToHom s₁.2 ≫ (𝟙 a, homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm }
  hEq : ∀ b, (pi3ObjEquiv adj3 E a 1 s₁).left.toFunctor.obj (fiberCatObj f a b) = (p b).1.mid
  hap1 : ∀ b, (pi3HomEquiv adj3 E (𝟙 a) (by decide : (0 : Fin 3) ≤ 1) s₀ s₁ m₁).app (idCross b) =
    (p b).1.fst ≫ eqToHom (hEq b).symm
  hap2 : ∀ b, (pi3HomEquiv adj3 E (𝟙 a) (by decide : (1 : Fin 3) ≤ 2) s₁ s₂ m₂).app (idCross b) =
    eqToHom (hEq b) ≫ (p b).1.snd

private def TupleGenData.toGen {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    {adj3 : Over.pullback (prodFin3 f) ⊣ Pi3} {E : Over (Cat.of (↑B × Fin 3))} {a : ↑A}
    {s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 0) }}
    {s₂ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 2) }}
    {m : { m : s₀.1 ⟶ s₂.1 //
      (Pi3.obj E).hom.toFunctor.map m =
        eqToHom s₀.2 ≫ (𝟙 a, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm }}
    {p : FibTuple adj3 E a s₀ s₂ m}
    (d : TupleGenData adj3 E a s₀ s₂ m p) : CoendGen (Pi3.obj E) s₀.1 s₂.1 :=
  ⟨d.s₁.1, congrArg _root_.Prod.snd d.s₁.2, d.m₁.1, d.m₂.1⟩

private noncomputable def mkTupleGenData {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3) (hSC : StrongCond f)
    (E : Over (Cat.of (↑B × Fin 3))) (a : ↑A)
    (s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 0) })
    (s₂ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 2) })
    (hNotSub : ¬ Subsingleton (Fiber f a))
    (m : { m : s₀.1 ⟶ s₂.1 //
      (Pi3.obj E).hom.toFunctor.map m =
        eqToHom s₀.2 ≫ (𝟙 a, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm })
    (p : FibTuple adj3 E a s₀ s₂ m) : TupleGenData adj3 E a s₀ s₂ m p := by
  have hDisc := fun a' => (hSC.1 a').2
  let S₀ := pi3ObjEquiv adj3 E a 0 s₀
  let S₂ := pi3ObjEquiv adj3 E a 2 s₂
  let M := pi3HomEquiv adj3 E (𝟙 a) (by decide : (0 : Fin 3) ≤ 2) s₀ s₂ m
  have hQ : ∀ b : Fiber f a, ∃ hmid : E.hom.toFunctor.obj (p b).1.mid = (b.1, 1),
      E.hom.toFunctor.map (p b).1.fst =
        eqToHom (fiberSec_obj S₀ b) ≫ (𝟙 b.1, homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫
          eqToHom hmid.symm ∧
      E.hom.toFunctor.map (p b).1.snd =
        eqToHom hmid ≫ (𝟙 b.1, homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫
          eqToHom (fiberSec_obj S₂ b).symm := fun b =>
    coendGen_E_over_id adj3 hSC E hNotSub b
      ⟨S₀.left.toFunctor.obj (fiberCatObj f a b), fiberSec_obj S₀ b⟩
      ⟨S₂.left.toFunctor.obj (fiberCatObj f a b), fiberSec_obj S₂ b⟩ (p b).1
      (by rw [(p b).2]; exact M.map_over (idCross b))
  let S₁ : Over.mk (fiberToB3 f a 1) ⟶ E :=
    mkDiscreteSec1 hDisc E a (fun b => (p b).1.mid) (fun b => (hQ b).choose)
  let s₁ := (pi3ObjEquiv adj3 E a 1).symm S₁
  have hS1 : pi3ObjEquiv adj3 E a 1 s₁ = S₁ := Equiv.apply_symm_apply _ _
  have hEq : ∀ b, (pi3ObjEquiv adj3 E a 1 s₁).left.toFunctor.obj (fiberCatObj f a b) =
      (p b).1.mid := fun b => by rw [hS1]; rfl
  have hw1 : ∀ b, E.hom.toFunctor.map ((p b).1.fst ≫ eqToHom (hEq b).symm) =
      eqToHom (fiberSec_obj S₀ b) ≫
        ((𝟙 b.1, homOfLE (by decide : (0 : Fin 3) ≤ 1)) : (b.1, 0) ⟶ (b.1, 1)) ≫
        eqToHom (fiberSec_obj (pi3ObjEquiv adj3 E a 1 s₁) b).symm := fun b => by
    rw [E.hom.toFunctor.map_comp, functor_map_eqToHom, (hQ b).choose_spec.1]
    exact eqToHom_wrap_right (C := ↑B × Fin 3) (b := (b.1, 0)) (c := (b.1, 1)) _ _ _ _
      (𝟙 b.1, homOfLE (by decide : (0 : Fin 3) ≤ 1))
  have hw2 : ∀ b, E.hom.toFunctor.map (eqToHom (hEq b) ≫ (p b).1.snd) =
      eqToHom (fiberSec_obj (pi3ObjEquiv adj3 E a 1 s₁) b) ≫
        ((𝟙 b.1, homOfLE (by decide : (1 : Fin 3) ≤ 2)) : (b.1, 1) ⟶ (b.1, 2)) ≫
        eqToHom (fiberSec_obj S₂ b).symm :=
    fun b => by
      rw [E.hom.toFunctor.map_comp, functor_map_eqToHom, (hQ b).choose_spec.2]
      exact eqToHom_wrap_left (C := ↑B × Fin 3) (c := (b.1, 1)) (d := (b.1, 2)) _ _ _ _
        (𝟙 b.1, homOfLE (by decide : (1 : Fin 3) ≤ 2))
  let M1pair := mkDiagMS hDisc (by decide : (0 : Fin 3) ≤ 1)
    (fun b => (p b).1.fst ≫ eqToHom (hEq b).symm) hw1
  let M2pair := mkDiagMS hDisc (by decide : (1 : Fin 3) ≤ 2)
    (fun b => eqToHom (hEq b) ≫ (p b).1.snd) hw2
  let m₁ := (pi3HomEquiv adj3 E (𝟙 a) (by decide : (0 : Fin 3) ≤ 1) s₀ s₁).symm M1pair.1
  let m₂ := (pi3HomEquiv adj3 E (𝟙 a) (by decide : (1 : Fin 3) ≤ 2) s₁ s₂).symm M2pair.1
  exact
    { s₁ := s₁, m₁ := m₁, m₂ := m₂, hEq := hEq
      hap1 := fun b => by
        have h := Equiv.apply_symm_apply
          (pi3HomEquiv adj3 E (𝟙 a) (by decide : (0 : Fin 3) ≤ 1) s₀ s₁) M1pair.1
        change (pi3HomEquiv adj3 E (𝟙 a) _ s₀ s₁ m₁).app (idCross b) = _
        rw [h]; exact M1pair.2 b
      hap2 := fun b => by
        have h := Equiv.apply_symm_apply
          (pi3HomEquiv adj3 E (𝟙 a) (by decide : (1 : Fin 3) ≤ 2) s₁ s₂) M2pair.1
        change (pi3HomEquiv adj3 E (𝟙 a) _ s₁ s₂ m₂).app (idCross b) = _
        rw [h]; exact M2pair.2 b }

private lemma mkTupleGenData_comp {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3) (hSC : StrongCond f)
    (E : Over (Cat.of (↑B × Fin 3))) {a : ↑A}
    {s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 0) }}
    {s₂ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 2) }}
    {m : { m : s₀.1 ⟶ s₂.1 //
      (Pi3.obj E).hom.toFunctor.map m =
        eqToHom s₀.2 ≫ (𝟙 a, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm }}
    {p : FibTuple adj3 E a s₀ s₂ m}
    (d : TupleGenData adj3 E a s₀ s₂ m p) :
    d.toGen.fst ≫ d.toGen.snd = m.1 := by
  have hDisc := fun a' => (hSC.1 a').2
  have hm12 : (Pi3.obj E).hom.toFunctor.map (d.m₁.1 ≫ d.m₂.1) =
      eqToHom s₀.2 ≫ (𝟙 a, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm := by
    have h1 := map_comp_prod_over (Pi3.obj E).hom s₀.2 d.s₁.2 s₂.2 d.m₁.2 d.m₂.2
    rw [Category.id_comp] at h1; exact h1
  refine homEqDiag adj3 hDisc E (by decide : (0 : Fin 3) ≤ 2) s₀ s₂ ⟨d.m₁.1 ≫ d.m₂.1, hm12⟩ m
    (fun b => ?_)
  rw [pi3HomEquiv_comp_eq adj3 E (Category.id_comp _) _ _ s₀ d.s₁ s₂ d.m₁ d.m₂
    hm12 (idCross b) (idCross b) (idCross b) (Category.id_comp _), d.hap1 b, d.hap2 b]
  simp [Category.assoc, (p b).2]

private lemma coendRel_E_over_id {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3) (hSC : StrongCond f)
    (E : Over (Cat.of (↑B × Fin 3))) {a : ↑A} (hNotSub : ¬ Subsingleton (Fiber f a))
    (b : Fiber f a)
    (e₀ : { s : ↑E.left // E.hom.toFunctor.obj s = (b.1, 0) })
    (e₂ : { s : ↑E.left // E.hom.toFunctor.obj s = (b.1, 2) })
    {q q' : CoendGen E e₀.1 e₂.1}
    (hq_map : E.hom.toFunctor.map (q.fst ≫ q.snd) =
      eqToHom e₀.2 ≫ (𝟙 b.1, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom e₂.2.symm)
    (hq'_map : E.hom.toFunctor.map (q'.fst ≫ q'.snd) =
      eqToHom e₀.2 ≫ (𝟙 b.1, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom e₂.2.symm)
    {v : q.mid ⟶ q'.mid} (hv1 : q.fst ≫ v = q'.fst) (hv2 : q.snd = v ≫ q'.snd)
    {y y' : ↑E.left} (hy : y = q.mid) (hy' : y' = q'.mid)
    (hEy : E.hom.toFunctor.obj y = (b.1, 1)) (hEy' : E.hom.toFunctor.obj y' = (b.1, 1)) :
    E.hom.toFunctor.map (eqToHom hy ≫ v ≫ eqToHom hy'.symm) =
      eqToHom hEy ≫ ((𝟙 b.1, homOfLE (le_refl (1 : Fin 3))) : (b.1, 1) ⟶ (b.1, 1)) ≫
        eqToHom hEy'.symm := by
  obtain ⟨_, hbfst, _⟩ := coendRel_unpack (X := E) (s₀ := e₀) (s₂ := e₂) v hv1 hv2
  have hQp := coendGen_E_over_id adj3 hSC E hNotSub b e₀ e₂ q hq_map
  have hQp' := coendGen_E_over_id adj3 hSC E hNotSub b e₀ e₂ q' hq'_map
  have hfst_p := prod3_hom_conj_fst_eq e₀.2 hQp.choose hQp.choose_spec.1
  have hfst_p' := prod3_hom_conj_fst_eq e₀.2 hQp'.choose hQp'.choose_spec.1
  have hvfst : (E.hom.toFunctor.map v).1 =
      eqToHom (congrArg _root_.Prod.fst hQp.choose) ≫ 𝟙 b.1 ≫
        eqToHom (congrArg _root_.Prod.fst hQp'.choose).symm := by
    rw [hfst_p, hfst_p'] at hbfst
    have h1 := congrArg (fun t => eqToHom (congrArg _root_.Prod.fst hQp.choose) ≫ t) hbfst
    simpa [Category.assoc] using h1
  have hvm : E.hom.toFunctor.map v =
      eqToHom hQp.choose ≫ ((𝟙 b.1, homOfLE (le_refl (1 : Fin 3))) : (b.1, 1) ⟶ (b.1, 1)) ≫
        eqToHom hQp'.choose.symm :=
    prod3_hom_conj_fst (le_refl (1 : Fin 3)) hQp.choose hQp'.choose
      (E.hom.toFunctor.map v) (𝟙 b.1) (by rw [hvfst]; simp)
  refine (functor_map_eqToHom_conj E.hom.toFunctor hy hy'.symm v).trans ?_
  refine (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) hvm).trans ?_
  exact eqToHom_double_wrap (C := ↑B × Fin 3) (c := (b.1, 1)) (d := (b.1, 1))
    _ _ _ _ _ _ (𝟙 b.1, homOfLE (le_refl (1 : Fin 3)))

private lemma mkTupleGenData_step {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3) (hSC : StrongCond f)
    (E : Over (Cat.of (↑B × Fin 3))) {a : ↑A} (hNotSub : ¬ Subsingleton (Fiber f a))
    {s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 0) }}
    {s₂ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 2) }}
    {m : { m : s₀.1 ⟶ s₂.1 //
      (Pi3.obj E).hom.toFunctor.map m =
        eqToHom s₀.2 ≫ (𝟙 a, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm }}
    {p p' : FibTuple adj3 E a s₀ s₂ m}
    (d : TupleGenData adj3 E a s₀ s₂ m p) (d' : TupleGenData adj3 E a s₀ s₂ m p')
    (hrel : ∀ b : Fiber f a,
      CoendRel E ((pi3ObjEquiv adj3 E a 0 s₀).left.toFunctor.obj (fiberCatObj f a b))
        ((pi3ObjEquiv adj3 E a 2 s₂).left.toFunctor.obj (fiberCatObj f a b)) (p b).1 (p' b).1) :
    Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1) d.toGen =
      Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1) d'.toGen := by
  have hDisc := fun a' => (hSC.1 a').2
  let S₀ := pi3ObjEquiv adj3 E a 0 s₀
  let S₂ := pi3ObjEquiv adj3 E a 2 s₂
  let M := pi3HomEquiv adj3 E (𝟙 a) (by decide : (0 : Fin 3) ≤ 2) s₀ s₂ m
  let v : ∀ b, (p b).1.mid ⟶ (p' b).1.mid := fun b => (hrel b).choose
  have hv1 : ∀ b, (p b).1.fst ≫ v b = (p' b).1.fst := fun b => (hrel b).choose_spec.1
  have hv2 : ∀ b, (p b).1.snd = v b ≫ (p' b).1.snd := fun b => (hrel b).choose_spec.2
  have hwv : ∀ b, E.hom.toFunctor.map (eqToHom (d.hEq b) ≫ v b ≫ eqToHom (d'.hEq b).symm) =
      eqToHom (fiberSec_obj (pi3ObjEquiv adj3 E a 1 d.s₁) b) ≫
        (𝟙 b.1, homOfLE (le_refl (1 : Fin 3))) ≫
        eqToHom (fiberSec_obj (pi3ObjEquiv adj3 E a 1 d'.s₁) b).symm := fun b =>
    coendRel_E_over_id adj3 hSC E hNotSub b
      ⟨S₀.left.toFunctor.obj (fiberCatObj f a b), fiberSec_obj S₀ b⟩
      ⟨S₂.left.toFunctor.obj (fiberCatObj f a b), fiberSec_obj S₂ b⟩
      (by rw [(p b).2]; exact M.map_over (idCross b))
      (by rw [(p' b).2]; exact M.map_over (idCross b))
      (hv1 b) (hv2 b) (d.hEq b) (d'.hEq b)
      (fiberSec_obj (pi3ObjEquiv adj3 E a 1 d.s₁) b)
      (fiberSec_obj (pi3ObjEquiv adj3 E a 1 d'.s₁) b)
  let Upair := mkDiagMS hDisc (le_refl (1 : Fin 3))
    (fun b => eqToHom (d.hEq b) ≫ v b ≫ eqToHom (d'.hEq b).symm) hwv
  let u := (pi3HomEquiv adj3 E (𝟙 a) (le_refl (1 : Fin 3)) d.s₁ d'.s₁).symm Upair.1
  have hapU : ∀ b, (pi3HomEquiv adj3 E (𝟙 a) (le_refl (1 : Fin 3)) d.s₁ d'.s₁ u).app (idCross b) =
      eqToHom (d.hEq b) ≫ v b ≫ eqToHom (d'.hEq b).symm := fun b => by
    rw [Equiv.apply_symm_apply]; exact Upair.2 b
  have h1 : d.m₁.1 ≫ u.1 = d'.m₁.1 := by
    have hm := map_comp_prod_over (Pi3.obj E).hom s₀.2 d.s₁.2 d'.s₁.2 d.m₁.2 u.2
    rw [Category.comp_id] at hm
    refine homEqDiag adj3 hDisc E (by decide : (0 : Fin 3) ≤ 1) s₀ d'.s₁ ⟨_, hm⟩ d'.m₁ (fun b => ?_)
    rw [pi3HomEquiv_comp_eq adj3 E (Category.comp_id _) _ _ s₀ d.s₁ d'.s₁ d.m₁ u hm
      (idCross b) (idCross b) (idCross b) (Category.id_comp _), d.hap1 b, hapU b, d'.hap1 b]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (p b).1.fst (v b), hv1 b]
  have h2 : d.m₂.1 = u.1 ≫ d'.m₂.1 := by
    have hm := map_comp_prod_over (Pi3.obj E).hom d.s₁.2 d'.s₁.2 s₂.2 u.2 d'.m₂.2
    rw [Category.id_comp] at hm
    refine (homEqDiag adj3 hDisc E (by decide : (1 : Fin 3) ≤ 2) d.s₁ s₂ ⟨_, hm⟩ d.m₂
      (fun b => ?_)).symm
    rw [pi3HomEquiv_comp_eq adj3 E (Category.id_comp _) _ _ d.s₁ d'.s₁ s₂ u d'.m₂ hm
      (idCross b) (idCross b) (idCross b) (Category.id_comp _), hapU b, d'.hap2 b, d.hap2 b]
    simp [Category.assoc, hv2 b]
  exact Quot.sound ⟨u.1, h1, h2⟩

private lemma mkTupleGenData_of_gen {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3) (hSC : StrongCond f)
    (E : Over (Cat.of (↑B × Fin 3))) (a : ↑A) (hNotSub : ¬ Subsingleton (Fiber f a))
    (s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 0) })
    (s₂ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 2) })
    (m : { m : s₀.1 ⟶ s₂.1 //
      (Pi3.obj E).hom.toFunctor.map m =
        eqToHom s₀.2 ≫ (𝟙 a, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm })
    (g : CoendGen (Pi3.obj E) s₀.1 s₂.1) (hg : g.fst ≫ g.snd = m.1) :
    ∃ p : FibTuple adj3 E a s₀ s₂ m,
      Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1) g =
        Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1)
          (mkTupleGenData adj3 hSC E a s₀ s₂ hNotSub m p).toGen := by
  have hDisc := fun a' => (hSC.1 a').2
  obtain ⟨hm₁, hm₂, hα⟩ := coendGen_unpack g (by rw [hg]; exact m.2)
  let a' := ((Pi3.obj E).hom.toFunctor.obj g.mid).1
  let s₁ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a', 1) } :=
    ⟨g.mid, _root_.Prod.ext rfl g.mid_deg⟩
  let α₁ : a ⟶ a' :=
    eqToHom (congrArg _root_.Prod.fst s₀.2).symm ≫ ((Pi3.obj E).hom.toFunctor.map g.fst).1
  let α₂ : a' ⟶ a :=
    ((Pi3.obj E).hom.toFunctor.map g.snd).1 ≫ eqToHom (congrArg _root_.Prod.fst s₂.2)
  obtain ⟨ha, hα₁, hα₂⟩ := factor_id_of_not_subsingleton adj3 hSC hNotSub α₁ α₂ hα
  let s₁' : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 1) } :=
    ⟨g.mid, _root_.Prod.ext ha g.mid_deg⟩
  have hm₁' : (Pi3.obj E).hom.toFunctor.map g.fst =
      eqToHom s₀.2 ≫ (𝟙 a, homOfLE (by decide : (0 : Fin 3) ≤ 1)) ≫ eqToHom s₁'.2.symm := by
    have hm₁a : (Pi3.obj E).hom.toFunctor.map g.fst =
        eqToHom s₀.2 ≫ ((α₁, homOfLE (by decide : (0 : Fin 3) ≤ 1)) : (a, 0) ⟶ (a', 1)) ≫
          eqToHom s₁.2.symm := hm₁
    refine hm₁a.trans ?_
    rw [hα₁]
    exact eqToHom_prod3_right (by decide : (0 : Fin 3) ≤ 1) s₀.2 s₁.2 s₁'.2 ha
  have hm₂' : (Pi3.obj E).hom.toFunctor.map g.snd =
      eqToHom s₁'.2 ≫ (𝟙 a, homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm := by
    have hm₂a : (Pi3.obj E).hom.toFunctor.map g.snd =
        eqToHom s₁.2 ≫ ((α₂, homOfLE (by decide : (1 : Fin 3) ≤ 2)) : (a', 1) ⟶ (a, 2)) ≫
          eqToHom s₂.2.symm := hm₂
    refine hm₂a.trans ?_
    rw [hα₂]
    exact eqToHom_prod3_left (by decide : (1 : Fin 3) ≤ 2) s₁.2 s₁'.2 s₂.2 ha
  let S₁' := pi3ObjEquiv adj3 E a 1 s₁'
  let M₁' := pi3HomEquiv adj3 E (𝟙 a) (by decide : (0 : Fin 3) ≤ 1) s₀ s₁' ⟨g.fst, hm₁'⟩
  let M₂' := pi3HomEquiv adj3 E (𝟙 a) (by decide : (1 : Fin 3) ≤ 2) s₁' s₂ ⟨g.snd, hm₂'⟩
  let p : FibTuple adj3 E a s₀ s₂ m := fun b =>
    ⟨⟨S₁'.left.toFunctor.obj (fiberCatObj f a b),
        congrArg _root_.Prod.snd (fiberSec_obj S₁' b), M₁'.app (idCross b), M₂'.app (idCross b)⟩, by
      have hm12 : (Pi3.obj E).hom.toFunctor.map (g.fst ≫ g.snd) =
          eqToHom s₀.2 ≫ (𝟙 a, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm := by
        rw [hg]; exact m.2
      have hcomp := pi3HomEquiv_comp_eq adj3 E (Category.id_comp _) _ _ s₀ s₁' s₂
        ⟨g.fst, hm₁'⟩ ⟨g.snd, hm₂'⟩ hm12 (idCross b) (idCross b) (idCross b) (Category.id_comp _)
      have hgm : (⟨g.fst ≫ g.snd, hm12⟩ :
          { u : s₀.1 ⟶ s₂.1 //
            (Pi3.obj E).hom.toFunctor.map u =
              eqToHom s₀.2 ≫ (𝟙 a, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm }) =
          m := Subtype.ext hg
      rw [hgm] at hcomp; exact hcomp.symm⟩
  refine ⟨p, ?_⟩
  let d := mkTupleGenData adj3 hSC E a s₀ s₂ hNotSub m p
  have hwU : ∀ b, E.hom.toFunctor.map (eqToHom (d.hEq b).symm :
        S₁'.left.toFunctor.obj (fiberCatObj f a b) ⟶
          (pi3ObjEquiv adj3 E a 1 d.s₁).left.toFunctor.obj (fiberCatObj f a b)) =
      eqToHom (fiberSec_obj S₁' b) ≫ (𝟙 b.1, homOfLE (le_refl (1 : Fin 3))) ≫
        eqToHom (fiberSec_obj (pi3ObjEquiv adj3 E a 1 d.s₁) b).symm := fun b =>
    (functor_map_eqToHom E.hom.toFunctor (d.hEq b).symm).trans
      (eqToHom_prod3_eq (fiberSec_obj S₁' b)
        (fiberSec_obj (pi3ObjEquiv adj3 E a 1 d.s₁) b) rfl _)
  let Upair := mkDiagMS hDisc (le_refl (1 : Fin 3)) (fun b => eqToHom (d.hEq b).symm) hwU
  let u := (pi3HomEquiv adj3 E (𝟙 a) (le_refl (1 : Fin 3)) s₁' d.s₁).symm Upair.1
  have hapU : ∀ b, (pi3HomEquiv adj3 E (𝟙 a) (le_refl (1 : Fin 3)) s₁' d.s₁ u).app (idCross b) =
      eqToHom (d.hEq b).symm := fun b => by rw [Equiv.apply_symm_apply]; exact Upair.2 b
  have h1 : g.fst ≫ u.1 = d.m₁.1 := by
    have hm := map_comp_prod_over (Pi3.obj E).hom s₀.2 s₁'.2 d.s₁.2 hm₁' u.2
    rw [Category.comp_id] at hm
    refine homEqDiag adj3 hDisc E (by decide : (0 : Fin 3) ≤ 1) s₀ d.s₁ ⟨_, hm⟩ d.m₁ (fun b => ?_)
    rw [pi3HomEquiv_comp_eq adj3 E (Category.comp_id _) _ _ s₀ s₁' d.s₁ ⟨g.fst, hm₁'⟩ u hm
      (idCross b) (idCross b) (idCross b) (Category.id_comp _), hapU b, d.hap1 b]
  have h2 : g.snd = u.1 ≫ d.m₂.1 := by
    have hm := map_comp_prod_over (Pi3.obj E).hom s₁'.2 d.s₁.2 s₂.2 u.2 d.m₂.2
    rw [Category.id_comp] at hm
    refine (homEqDiag adj3 hDisc E (by decide : (1 : Fin 3) ≤ 2) s₁' s₂ ⟨_, hm⟩ ⟨g.snd, hm₂'⟩
      (fun b => ?_)).symm
    rw [pi3HomEquiv_comp_eq adj3 E (Category.id_comp _) _ _ s₁' d.s₁ s₂ u d.m₂ hm
      (idCross b) (idCross b) (idCross b) (Category.id_comp _), hapU b, d.hap2 b]
    simp; rfl
  exact Quot.sound ⟨u.1, h1, h2⟩

/-- Sufficiency Case C: `α = 𝟙 a` and `Fiber f a` is not a subsingleton (hence finite, ≥ 2). -/
private lemma suff_case_id_nonsubsingleton {B A : Cat.{0, 0}} {f : B ⟶ A}
    {Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3))}
    (adj3 : Over.pullback (prodFin3 f) ⊣ Pi3) (hSC : StrongCond f)
    (E : Over (Cat.of (↑B × Fin 3)))
    (hEBij : ∀ (x z : ↑E.left), deg E x = 0 → deg E z = 2 → Function.Bijective (compMap E x z))
    (a : ↑A)
    (s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 0) })
    (s₂ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a, 2) })
    (hNotSub : ¬ Subsingleton (Fiber f a))
    (m : { m : s₀.1 ⟶ s₂.1 //
      (Pi3.obj E).hom.toFunctor.map m =
        eqToHom s₀.2 ≫ (𝟙 a, homOfLE (by decide : (0 : Fin 3) ≤ 2)) ≫ eqToHom s₂.2.symm }) :
    (∃ c : Coend (Pi3.obj E) s₀.1 s₂.1, compMap (Pi3.obj E) s₀.1 s₂.1 c = m.1) ∧
    ∀ g₁ g₂ : CoendGen (Pi3.obj E) s₀.1 s₂.1,
      g₁.fst ≫ g₁.snd = m.1 → g₂.fst ≫ g₂.snd = m.1 →
      Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1) g₁ =
        Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1) g₂ := by
  let S₀ := pi3ObjEquiv adj3 E a 0 s₀
  let S₂ := pi3ObjEquiv adj3 E a 2 s₂
  let M := pi3HomEquiv adj3 E (𝟙 a) (by decide : (0 : Fin 3) ≤ 2) s₀ s₂ m
  let e₀ : ∀ b : Fiber f a, { s : ↑E.left // E.hom.toFunctor.obj s = (b.1, 0) } := fun b =>
    ⟨S₀.left.toFunctor.obj (fiberCatObj f a b), fiberSec_obj S₀ b⟩
  let e₂ : ∀ b : Fiber f a, { s : ↑E.left // E.hom.toFunctor.obj s = (b.1, 2) } := fun b =>
    ⟨S₂.left.toFunctor.obj (fiberCatObj f a b), fiberSec_obj S₂ b⟩
  have hTuple_single_eqv : ∀ (p : FibTuple adj3 E a s₀ s₂ m) (b₀ : Fiber f a)
      {q : CoendGen E (e₀ b₀).1 (e₂ b₀).1}
      (hr : Relation.EqvGen (CoendRel E (e₀ b₀).1 (e₂ b₀).1) (p b₀).1 q)
      (hq : q.fst ≫ q.snd = M.app (idCross b₀)),
      Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1)
        (mkTupleGenData adj3 hSC E a s₀ s₂ hNotSub m p).toGen =
      Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1)
        (mkTupleGenData adj3 hSC E a s₀ s₂ hNotSub m (Function.update p b₀ ⟨q, hq⟩)).toGen := by
    intro p b₀ q hr
    suffices hGen : ∀ {q₁ q₂ : CoendGen E (e₀ b₀).1 (e₂ b₀).1},
        Relation.EqvGen (CoendRel E (e₀ b₀).1 (e₂ b₀).1) q₁ q₂ →
        ∀ (hq₁ : q₁.fst ≫ q₁.snd = M.app (idCross b₀))
          (hq₂ : q₂.fst ≫ q₂.snd = M.app (idCross b₀)),
          Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1)
            (mkTupleGenData adj3 hSC E a s₀ s₂ hNotSub m
              (Function.update p b₀ ⟨q₁, hq₁⟩)).toGen =
          Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1)
            (mkTupleGenData adj3 hSC E a s₀ s₂ hNotSub m
              (Function.update p b₀ ⟨q₂, hq₂⟩)).toGen by
      intro hq
      have hupd : Function.update p b₀ (p b₀) = p := Function.update_eq_self b₀ p
      have h1 := hGen hr (p b₀).2 hq
      rw [hupd] at h1; exact h1
    intro q₁ q₂ hrel
    induction hrel with
    | rel q₁ q₂ h =>
      intro hq₁ hq₂
      refine mkTupleGenData_step adj3 hSC E hNotSub _ _ (fun b => ?_)
      by_cases hb : b = b₀
      · subst hb; simp only [Function.update_self]; exact h
      · simp only [Function.update_of_ne hb]
        exact ⟨𝟙 _, Category.comp_id _, (Category.id_comp _).symm⟩
    | refl _ => intro hq₁ hq₂; rfl
    | symm _ _ _ ih => intro hq₁ hq₂; exact (ih hq₂ hq₁).symm
    | trans q₁ q₂ q₃ hr1 _ ih1 ih2 =>
      intro hq₁ hq₃
      have hq₂ : q₂.fst ≫ q₂.snd = M.app (idCross b₀) := by
        have hc : compMap E (e₀ b₀).1 (e₂ b₀).1 (Quot.mk _ q₁) =
            compMap E (e₀ b₀).1 (e₂ b₀).1 (Quot.mk _ q₂) :=
          congrArg (compMap E (e₀ b₀).1 (e₂ b₀).1) (Quot.eq.mpr hr1)
        exact hc.symm.trans hq₁
      exact (ih1 hq₁ hq₂).trans (ih2 hq₂ hq₃)
  constructor
  · have hEach : ∀ b : Fiber f a,
        ∃ q : CoendGen E (e₀ b).1 (e₂ b).1, q.fst ≫ q.snd = M.app (idCross b) := fun b => by
      obtain ⟨c, hc⟩ := (hEBij (e₀ b).1 (e₂ b).1 (congrArg _root_.Prod.snd (e₀ b).2)
        (congrArg _root_.Prod.snd (e₂ b).2)).2 (M.app (idCross b))
      induction c using Quot.ind with
      | _ q => exact ⟨q, hc⟩
    let p : FibTuple adj3 E a s₀ s₂ m := fun b => ⟨(hEach b).choose, (hEach b).choose_spec⟩
    exact ⟨Quot.mk _ (mkTupleGenData adj3 hSC E a s₀ s₂ hNotSub m p).toGen,
      mkTupleGenData_comp adj3 hSC E _⟩
  · intro g₁ g₂ hg₁ hg₂
    obtain ⟨p₁, hp₁⟩ := mkTupleGenData_of_gen adj3 hSC E a hNotSub s₀ s₂ m g₁ hg₁
    obtain ⟨p₂, hp₂⟩ := mkTupleGenData_of_gen adj3 hSC E a hNotSub s₀ s₂ m g₂ hg₂
    have hFinA : Finite (Fiber f a) := (hSC.1 a).1
    have : Fintype (Fiber f a) := Fintype.ofFinite (Fiber f a)
    have hFinInd : ∀ (s : Finset (Fiber f a)) (p r : FibTuple adj3 E a s₀ s₂ m),
        (∀ b, b ∉ s → p b = r b) →
        Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1)
          (mkTupleGenData adj3 hSC E a s₀ s₂ hNotSub m p).toGen =
        Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1)
          (mkTupleGenData adj3 hSC E a s₀ s₂ hNotSub m r).toGen := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro p r hEq
        have hpr : p = r := funext fun b => hEq b (by simp)
        rw [hpr]
      | insert b₀ s hnot ih =>
        intro p r hEq
        have hEqvB0 : Relation.EqvGen (CoendRel E (e₀ b₀).1 (e₂ b₀).1) (p b₀).1 (r b₀).1 :=
          Quot.eq.mp ((hEBij (e₀ b₀).1 (e₂ b₀).1 (congrArg _root_.Prod.snd (e₀ b₀).2)
            (congrArg _root_.Prod.snd (e₂ b₀).2)).1 ((p b₀).2.trans (r b₀).2.symm))
        have hStep1 := hTuple_single_eqv p b₀ hEqvB0 (r b₀).2
        have hStep2 : Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1)
              (mkTupleGenData adj3 hSC E a s₀ s₂ hNotSub m (Function.update p b₀ (r b₀))).toGen =
            Quot.mk (CoendRel (Pi3.obj E) s₀.1 s₂.1)
              (mkTupleGenData adj3 hSC E a s₀ s₂ hNotSub m r).toGen := by
          refine ih (Function.update p b₀ (r b₀)) r (fun b hb => ?_)
          by_cases hbb : b = b₀
          · subst hbb; simp
          · rw [Function.update_of_ne hbb]
            exact hEq b (by simp [Finset.mem_insert, hbb, hb])
        exact hStep1.trans hStep2
    exact hp₁.trans ((hFinInd Finset.univ p₁ p₂
      (fun b hb => False.elim (hb (Finset.mem_univ b)))).trans hp₂.symm)

/-- Full sufficiency: `(Over.pullback f).IsLeftAdjoint → StrongCond f → IsStrongPiProf f`. -/
private lemma strongCond_imp_isStrongPiProf {B A : Cat.{0, 0}} (f : B ⟶ A)
    (hAdj : (Over.pullback f).IsLeftAdjoint) (hSC : StrongCond f) : IsStrongPiProf f := by
  obtain ⟨Pi3, ⟨adj3⟩⟩ := exists_pi3_of_isLeftAdjoint f hAdj
  refine ⟨Pi3, ⟨adj3⟩, fun E hE => ?_⟩
  have hEBij := (isComposite_iff_bijective E).mp hE
  refine (isComposite_iff_bijective (Pi3.obj E)).mpr (fun x z hx hz => ?_)
  let a₀ := ((Pi3.obj E).hom.toFunctor.obj x).1
  let a₁ := ((Pi3.obj E).hom.toFunctor.obj z).1
  let s₀ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₀, 0) } :=
    ⟨x, _root_.Prod.ext rfl hx⟩
  let s₂ : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₁, 2) } :=
    ⟨z, _root_.Prod.ext rfl hz⟩
  have hForM : ∀ (m : x ⟶ z),
      (∃ c : Coend (Pi3.obj E) x z, compMap (Pi3.obj E) x z c = m) ∧
      ∀ g₁ g₂ : CoendGen (Pi3.obj E) x z,
        g₁.fst ≫ g₁.snd = m → g₂.fst ≫ g₂.snd = m →
        Quot.mk (CoendRel (Pi3.obj E) x z) g₁ = Quot.mk (CoendRel (Pi3.obj E) x z) g₂ := by
    intro m
    let α : a₀ ⟶ a₁ := ((Pi3.obj E).hom.toFunctor.map m).1
    have hm : (Pi3.obj E).hom.toFunctor.map m =
        eqToHom s₀.2 ≫ ((α, homOfLE (by decide : (0 : Fin 3) ≤ 2)) : (a₀, 0) ⟶ (a₁, 2)) ≫
          eqToHom s₂.2.symm :=
      prod3_hom_conj_fst (by decide : (0 : Fin 3) ≤ 2) s₀.2 s₂.2
        ((Pi3.obj E).hom.toFunctor.map m) α (by dsimp [α, s₀, s₂]; simp)
    by_cases hEmpty : IsEmpty (MorphLift f α)
    · exact suff_case_empty adj3 hSC E α s₀ s₂ hEmpty ⟨m, hm⟩
    · rw [not_isEmpty_iff] at hEmpty
      obtain ⟨l₀⟩ := hEmpty
      by_cases hId : ∃ h : a₀ = a₁, α = eqToHom h
      · obtain ⟨h, hα⟩ := hId
        by_cases hSub0 : Subsingleton (Fiber f a₀)
        · have ⟨hSubL, hSub1⟩ :=
            subsingleton_morphLift_of_eqToHom (fun a => (hSC.1 a).2) hSub0 h hα
          exact suff_case_singleton adj3 hSC E hEBij α s₀ s₂ l₀ hSubL hSub0 hSub1 ⟨m, hm⟩
        · let s₂' : { s : ↑(Pi3.obj E).left // (Pi3.obj E).hom.toFunctor.obj s = (a₀, 2) } :=
            ⟨z, _root_.Prod.ext h.symm hz⟩
          have hm' : (Pi3.obj E).hom.toFunctor.map m =
              eqToHom s₀.2 ≫ ((𝟙 a₀, homOfLE (by decide : (0 : Fin 3) ≤ 2)) : (a₀, 0) ⟶ (a₀, 2)) ≫
                eqToHom s₂'.2.symm := by
            refine hm.trans ?_
            rw [hα]
            exact eqToHom_prod3_right (by decide : (0 : Fin 3) ≤ 2) s₀.2 s₂.2 s₂'.2 h.symm
          exact suff_case_id_nonsubsingleton adj3 hSC E hEBij a₀ s₀ s₂' hSub0 ⟨m, hm'⟩
      · have ⟨hSubL, hSub0, hSub1⟩ := hSC.2.1 α (fun h hα => hId ⟨h, hα⟩) ⟨l₀⟩
        exact suff_case_singleton adj3 hSC E hEBij α s₀ s₂ l₀ hSubL hSub0 hSub1 ⟨m, hm⟩
  constructor
  · intro c₁ c₂ hEq
    induction c₁ using Quot.ind with
    | _ g₁ =>
      induction c₂ using Quot.ind with
      | _ g₂ => exact (hForM (g₁.fst ≫ g₁.snd)).2 g₁ g₂ rfl hEq.symm
  · intro m
    exact (hForM m).1

/-! ### Section 5: Counterexample (`Discrete ℕ ⟶ Discrete PUnit`) -/

private lemma catDiscrete_eq_of_hom {α : Type*} {x y : ↑(Cat.of (Discrete α))} (u : x ⟶ y) :
    x = y := by
  change Discrete α at x y
  change ULift (PLift (x.as = y.as)) at u
  cases x; cases y; cases u.down.down; rfl

private def natCat : Cat.{0, 0} := Cat.of (Discrete ℕ)
private def unitCat : Cat.{0, 0} := Cat.of (Discrete PUnit)

private def natToUnit : natCat ⟶ unitCat :=
  ((Functor.const (Discrete ℕ)).obj (⟨()⟩ : Discrete PUnit)).toCatHom

private abbrev PiNatObj (Y : Over natCat) : Type :=
  ∀ n : ℕ, { y : ↑Y.left // Y.hom.toFunctor.obj y = ⟨n⟩ }

private instance piNatCat (Y : Over natCat) : SmallCategory (PiNatObj Y) where
  Hom s t := ∀ n : ℕ, (s n).1 ⟶ (t n).1
  id s n := 𝟙 (s n).1
  comp u v n := u n ≫ v n
  id_comp _ := funext fun _ => Category.id_comp _
  comp_id _ := funext fun _ => Category.comp_id _
  assoc _ _ _ := funext fun _ => Category.assoc _ _ _

private lemma piNat_eqToHom_apply {Y : Over natCat} {s t : PiNatObj Y} (h : s = t) (n : ℕ) :
    (eqToHom h : s ⟶ t) n = eqToHom (congrArg (fun f : PiNatObj Y => (f n).1) h) := by
  subst h; rfl

private lemma piNat_hom_eq {Y : Over natCat} {s t s' t' : PiNatObj Y}
    (hs : s = s') (ht : t = t') (u : s ⟶ t) (v : s' ⟶ t')
    (h : ∀ n, u n = eqToHom (congrArg (fun f : PiNatObj Y => (f n).1) hs) ≫ v n ≫
      eqToHom (congrArg (fun f : PiNatObj Y => (f n).1) ht.symm)) :
    u = eqToHom hs ≫ v ≫ eqToHom ht.symm :=
  funext fun n => by
    change u n = (eqToHom hs : s ⟶ s') n ≫ v n ≫ (eqToHom ht.symm : t' ⟶ t) n
    rw [piNat_eqToHom_apply, piNat_eqToHom_apply]
    exact h n

private def piNatFunctor : Over natCat ⥤ Over unitCat where
  obj Y := Over.mk (((Functor.const (PiNatObj Y)).obj (⟨()⟩ : Discrete PUnit)).toCatHom)
  map {Y₁ Y₂} g :=
    Over.homMk (Functor.toCatHom
      { obj := fun s n => ⟨g.left.toFunctor.obj (s n).1,
          (catHom_eq_obj (Over.w g) (s n).1).trans (s n).2⟩
        map := fun u n => g.left.toFunctor.map (u n)
        map_id := fun s => funext fun n => g.left.toFunctor.map_id (s n).1
        map_comp := fun u v => funext fun n => g.left.toFunctor.map_comp (u n) (v n) })
      (catHom_ext (fun _ => rfl) (fun _ => catDiscrete_hom_eq _ _))
  map_id Y := by
    apply Over.OverMorphism.ext
    have hobj : ∀ s : PiNatObj Y,
        (fun n => ⟨(𝟙 Y : Y ⟶ Y).left.toFunctor.obj (s n).1,
          (catHom_eq_obj (Over.w (𝟙 Y)) (s n).1).trans (s n).2⟩ : PiNatObj Y) = s :=
      fun _ => funext fun _ => Subtype.ext rfl
    exact catHom_ext hobj
      (fun {s t} u => piNat_hom_eq (hobj s) (hobj t) _ _ fun n => eqToHom_rfl_wrap (u n))
  map_comp {Y₁ Y₂ Y₃} g h := by
    apply Over.OverMorphism.ext
    have hobj : ∀ s : PiNatObj Y₁,
        (fun n => ⟨(g ≫ h).left.toFunctor.obj (s n).1,
          (catHom_eq_obj (Over.w (g ≫ h)) (s n).1).trans (s n).2⟩ : PiNatObj Y₃) =
        (fun n => ⟨h.left.toFunctor.obj (g.left.toFunctor.obj (s n).1),
          (catHom_eq_obj (Over.w h) _).trans
            ((catHom_eq_obj (Over.w g) (s n).1).trans (s n).2)⟩) :=
      fun _ => funext fun _ => Subtype.ext rfl
    exact catHom_ext hobj
      (fun {s t} u => piNat_hom_eq (hobj s) (hobj t) _ _ fun n =>
        eqToHom_rfl_wrap (h.left.toFunctor.map (g.left.toFunctor.map (u n))))

private lemma unitCat_obj_eq (x y : ↑unitCat) : x = y := by
  change Discrete PUnit at x y
  cases x with | mk a => cases y with | mk b => cases a; cases b; rfl

private def natObj (n : ℕ) : ↑natCat := Discrete.mk n

private def expPbNatObj (X : Over unitCat) (x : ↑X.left) (n : ℕ) : ExpPb X.hom natToUnit :=
  ⟨x, natObj n, unitCat_obj_eq _ _⟩

private def expPbNatHom (X : Over unitCat) {x₁ x₂ : ↑X.left} (u : x₁ ⟶ x₂) (n : ℕ) :
    expPbNatObj X x₁ n ⟶ expPbNatObj X x₂ n :=
  ⟨u, 𝟙 (natObj n), catDiscrete_hom_eq _ _⟩

private noncomputable def piNatToFun (X : Over unitCat) (Y : Over natCat)
    (g : (Over.pullback natToUnit).obj X ⟶ Y) : X ⟶ piNatFunctor.obj Y :=
  let g' : Over.mk (expPbSnd X.hom natToUnit) ⟶ Y := (overPullbackIso natToUnit X).inv ≫ g
  Over.homMk (Functor.toCatHom
    { obj := fun x n =>
        ⟨g'.left.toFunctor.obj (expPbNatObj X x n), catHom_eq_obj (Over.w g') (expPbNatObj X x n)⟩
      map := fun u n => g'.left.toFunctor.map (expPbNatHom X u n)
      map_id := fun x => funext fun n => by
        have h : expPbNatHom X (𝟙 x) n = 𝟙 (expPbNatObj X x n) := expPbHom_ext rfl rfl
        exact (congrArg g'.left.toFunctor.map h).trans (g'.left.toFunctor.map_id _)
      map_comp := fun u v => funext fun n => by
        have h : expPbNatHom X (u ≫ v) n = expPbNatHom X u n ≫ expPbNatHom X v n :=
          expPbHom_ext rfl (Category.id_comp _).symm
        exact (congrArg g'.left.toFunctor.map h).trans (g'.left.toFunctor.map_comp _ _) })
    (catHom_ext (fun _ => unitCat_obj_eq _ _) (fun _ => catDiscrete_hom_eq _ _))

private def piNatInvCore (X : Over unitCat) (Y : Over natCat) (k : X ⟶ piNatFunctor.obj Y) :
    Over.mk (expPbSnd X.hom natToUnit) ⟶ Y :=
  Over.homMk (Functor.toCatHom
    { obj := fun s => (k.left.toFunctor.obj s.fst (s.snd : Discrete ℕ).as).1
      map := fun {s t} u =>
        let hn : (s.snd : Discrete ℕ).as = (t.snd : Discrete ℕ).as :=
          congrArg Discrete.as (catDiscrete_eq_of_hom u.snd)
        k.left.toFunctor.map u.fst (s.snd : Discrete ℕ).as ≫
          eqToHom (congrArg (fun n => (k.left.toFunctor.obj t.fst n).1) hn)
      map_id := fun s => by
        have h1 : k.left.toFunctor.map (𝟙 s.fst) (s.snd : Discrete ℕ).as =
            𝟙 (k.left.toFunctor.obj s.fst (s.snd : Discrete ℕ).as).1 :=
          congrFun (k.left.toFunctor.map_id s.fst) (s.snd : Discrete ℕ).as
        change k.left.toFunctor.map (𝟙 s.fst) _ ≫ eqToHom rfl = _
        rw [h1, eqToHom_refl, Category.comp_id]
      map_comp := fun {s t w} u v => by
        have hcomp : k.left.toFunctor.map (u.fst ≫ v.fst) (s.snd : Discrete ℕ).as =
            k.left.toFunctor.map u.fst (s.snd : Discrete ℕ).as ≫
              k.left.toFunctor.map v.fst (s.snd : Discrete ℕ).as :=
          congrFun (k.left.toFunctor.map_comp u.fst v.fst) (s.snd : Discrete ℕ).as
        cases s with | mk s1 s2 s3 =>
        cases t with | mk t1 t2 t3 =>
        cases w with | mk w1 w2 w3 =>
        have h2 : s2 = t2 := catDiscrete_eq_of_hom u.snd
        have h3 : t2 = w2 := catDiscrete_eq_of_hom v.snd
        subst h2; subst h3
        change k.left.toFunctor.map (u.fst ≫ v.fst) _ ≫ eqToHom rfl =
          (k.left.toFunctor.map u.fst _ ≫ eqToHom rfl) ≫
            (k.left.toFunctor.map v.fst _ ≫ eqToHom rfl)
        rw [hcomp]; simp })
    (catHom_ext
      (fun s => (k.left.toFunctor.obj s.fst (s.snd : Discrete ℕ).as).2)
      (fun _ => catDiscrete_hom_eq _ _))

private noncomputable def piNatInvFun (X : Over unitCat) (Y : Over natCat)
    (k : X ⟶ piNatFunctor.obj Y) : (Over.pullback natToUnit).obj X ⟶ Y :=
  (overPullbackIso natToUnit X).hom ≫ piNatInvCore X Y k

private noncomputable def piNatAdj : Over.pullback natToUnit ⊣ piNatFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := piNatToFun X Y
          invFun := piNatInvFun X Y
          left_inv := fun g => by
            let g' : Over.mk (expPbSnd X.hom natToUnit) ⟶ Y := (overPullbackIso natToUnit X).inv ≫ g
            have hcore : piNatInvCore X Y (piNatToFun X Y g) = g' := by
              apply Over.OverMorphism.ext
              refine catHom_ext
                (fun s => by
                  cases s with | mk s1 s2 s3 =>
                  change g'.left.toFunctor.obj (expPbNatObj X s1 (s2 : Discrete ℕ).as) =
                    g'.left.toFunctor.obj ⟨s1, s2, s3⟩
                  rfl)
                (fun {s t} u => by
                  cases s with | mk s1 s2 s3 =>
                  cases t with | mk t1 t2 t3 =>
                  have hs : s2 = t2 := catDiscrete_eq_of_hom u.snd
                  subst hs
                  have hu : expPbNatHom X u.fst (s2 : Discrete ℕ).as = u :=
                    expPbHom_ext rfl (catDiscrete_hom_eq _ _)
                  exact (congrArg (· ≫ eqToHom rfl) (congrArg g'.left.toFunctor.map hu)).trans
                    ((Category.comp_id _).trans (eqToHom_rfl_wrap _)))
            dsimp [piNatInvFun]
            rw [hcore]
            dsimp [g']
            rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
          right_inv := fun k => by
            apply Over.OverMorphism.ext
            have hinv : (overPullbackIso natToUnit X).inv ≫ piNatInvFun X Y k =
                piNatInvCore X Y k := by
              dsimp [piNatInvFun]; rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
            have hobj : ∀ x : ↑X.left, (piNatToFun X Y (piNatInvFun X Y k)).left.toFunctor.obj x =
                k.left.toFunctor.obj x := fun x => funext fun n => Subtype.ext
              (catHom_eq_obj (congrArg CommaMorphism.left hinv) (expPbNatObj X x n))
            refine catHom_ext hobj (fun {x₁ x₂} u =>
              piNat_hom_eq (hobj x₁) (hobj x₂) _ _ fun n => ?_)
            have hmap := catHom_eq_map (congrArg CommaMorphism.left hinv) (expPbNatHom X u n)
            have hrhs : (piNatInvCore X Y k).left.toFunctor.map (expPbNatHom X u n) =
                k.left.toFunctor.map u n := by
              change k.left.toFunctor.map u n ≫ eqToHom rfl = k.left.toFunctor.map u n; simp
            rw [hrhs] at hmap
            exact hmap }
      homEquiv_naturality_left_symm := fun {X' X Y} f k => by
        dsimp [piNatInvFun]
        apply Over.OverMorphism.ext
        simp only [Over.comp_left]
        rw [← Category.assoc, overPullbackIso_nat]
        simp only [Category.assoc]
        congr 1
      homEquiv_naturality_right := fun {X Y Y'} g h => by
        apply Over.OverMorphism.ext
        have hassoc : (overPullbackIso natToUnit X).inv ≫ (g ≫ h) =
            ((overPullbackIso natToUnit X).inv ≫ g) ≫ h := (Category.assoc _ _ _).symm
        have hobj : ∀ x : ↑X.left, (piNatToFun X Y' (g ≫ h)).left.toFunctor.obj x =
            (piNatToFun X Y g ≫ piNatFunctor.map h).left.toFunctor.obj x :=
          fun x => funext fun n => Subtype.ext
            (catHom_eq_obj (congrArg CommaMorphism.left hassoc) (expPbNatObj X x n))
        exact catHom_ext hobj (fun {x₁ x₂} u => piNat_hom_eq (hobj x₁) (hobj x₂) _ _ fun n =>
          catHom_eq_map (congrArg CommaMorphism.left hassoc) (expPbNatHom X u n)) }

private lemma not_always_strong :
    ¬ (∀ (B A : Cat.{0, 0}) (f : B ⟶ A),
      (Over.pullback f).IsLeftAdjoint → IsStrongPiProf f) := by
  intro hAll
  have hStrong : IsStrongPiProf natToUnit := hAll natCat unitCat natToUnit piNatAdj.isLeftAdjoint
  have hFin : Finite (Fiber natToUnit (⟨()⟩ : Discrete PUnit)) :=
    ((isStrongPiProf_imp_strongCond natToUnit hStrong).1 (⟨()⟩ : Discrete PUnit)).1
  let e : ℕ ≃ Fiber natToUnit (⟨()⟩ : Discrete PUnit) :=
    { toFun := fun n => ⟨⟨n⟩, rfl⟩
      invFun := fun b => (b.1 : Discrete ℕ).as
      left_inv := fun _ => rfl
      right_inv := fun b => Subtype.ext rfl }
  have : Finite ℕ := @Finite.of_equiv _ _ hFin e.symm
  exact not_finite ℕ

private lemma main_proof :
    (∀ (B A : Cat.{0, 0}) (f : B ⟶ A),
      (Over.pullback f).IsLeftAdjoint → (IsStrongPiProf f ↔ StrongCond f)) ∧
    ¬ (∀ (B A : Cat.{0, 0}) (f : B ⟶ A),
      (Over.pullback f).IsLeftAdjoint → IsStrongPiProf f) :=
  ⟨fun _ _ f hAdj => ⟨isStrongPiProf_imp_strongCond f, strongCond_imp_isStrongPiProf f hAdj⟩,
    not_always_strong⟩

end Mo268167Proof

theorem OMA.solution : type_of% @OMA.S_mo_268167.main :=
  Mo268167Proof.main_proof
