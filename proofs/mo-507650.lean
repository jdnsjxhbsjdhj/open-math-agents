import OMAStatements.S_mo_507650

namespace OMA.P_mo_507650

universe u v u' w t

open OMA.S_mo_507650 CategoryTheory Limits Opposite

section res
variable {P : Type u} [Category.{v} P] (X : Pᵒᵖ ⥤ Type w)

lemma res_id {S : P} (x : X.obj (op S)) : res X (𝟙 S) x = x := by
  show X.map (𝟙 S).op x = x
  rw [op_id, X.map_id]; rfl

lemma res_res {S S' S'' : P} (f : S' ⟶ S) (g : S'' ⟶ S') (x : X.obj (op S)) : res X g (res X f x) = res X (g ≫ f) x := by
  show X.map g.op (X.map f.op x) = X.map (g ≫ f).op x
  rw [op_comp, X.map_comp]; rfl

lemma res_bij {S S' : P} (f : S' ⟶ S) (g : S ⟶ S') (h1 : f ≫ g = 𝟙 _) (h2 : g ≫ f = 𝟙 _) : Function.Bijective (res X f) :=
  Function.bijective_iff_has_inverse.2 ⟨res X g, fun x => by rw [res_res, h2, res_id], fun x => by rw [res_res, h1, res_id]⟩

end res

section main
variable {P : Type u} [Category.{v} P] [HasFiniteProducts P] {C : Type u'} [Enriched.{u, v, u', w} P C]

/-- Morphisms with parameter in S. -/
abbrev H (A B : C) (S : P) : Type w := (Enriched.Hom (P := P) (C := C) A B).obj (op S)

/-- An object, seen in the underlying category. -/
abbrev un (P : Type u) [Category.{v} P] [HasFiniteProducts P] {C : Type u'} [Enriched.{u, v, u', w} P C] (A : C) : Underlying P C := A

/-- A family over the point, seen as a morphism of the underlying category. -/
abbrev mor {A B : C} (a : H (P := P) A B (⊤_ P)) : un P A ⟶ un P B := a

/-- The map to the point. -/
noncomputable abbrev pt (S : P) : S ⟶ ⊤_ P := terminal.from S

/-- The identification of a test object with its product with the point. -/
noncomputable abbrev jj (S : P) : S ⟶ (⊤_ P) ⨯ S := prod.lift (pt S) (𝟙 S)

lemma jj_bij (X : Pᵒᵖ ⥤ Type w) (S : P) : Function.Bijective (res X (jj S)) :=
  res_bij X _ prod.snd (prod.lift_snd _ _) (Limits.prod.hom_ext (Subsingleton.elim _ _) (by rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp]))

/-- The universal property of the power, for families over the point. -/
lemma pow_bij {B : C} {S : P} {E : C} {e : H (P := P) E B S} (h : IsPower P B S E e) (A : C) :
    Function.Bijective fun k : H (P := P) A E (⊤_ P) => (Enriched.comp (res _ (pt S) k) e : H (P := P) A B S) := by
  have h1 := (jj_bij (Enriched.Hom (P := P) A B) S).comp (h A (⊤_ P))
  convert h1 using 1
  funext k
  show _ = res _ (jj S) (Enriched.comp _ _)
  rw [Enriched.res_comp, res_res, res_res, prod.lift_fst, prod.lift_snd, res_id]

lemma pres_bij {F : PresheafFunctor.{u, v, u', w, t} P C} (hF : PreservesPowers P C F) {B : C} {S : P} {E : C} {e : H (P := P) E B S}
    (h : IsPower P B S E e) :
    Function.Bijective fun x : (F.obj E).obj (op (⊤_ P)) => (F.act e (res _ (pt S) x) : (F.obj B).obj (op S)) := by
  have h1 := (jj_bij (F.obj B) S).comp (hF B S E e h (⊤_ P))
  convert h1 using 1
  funext k
  show _ = res _ (jj S) (F.act _ _)
  rw [F.res_act, res_res, res_res, prod.lift_fst, prod.lift_snd, res_id]

variable (hC : HasPowers P C)

/-- A chosen power. -/
noncomputable def pw (B : C) (S : P) : C := (hC B S).choose
noncomputable def ev (B : C) (S : P) : H (P := P) (pw hC B S) B S := (hC B S).choose_spec.choose
lemma pw_spec (B : C) (S : P) : IsPower P B S (pw hC B S) (ev hC B S) := (hC B S).choose_spec.choose_spec

noncomputable def lift {A B : C} {S : P} (a : H (P := P) A B S) : H (P := P) A (pw hC B S) (⊤_ P) :=
  ((pow_bij (pw_spec hC B S) A).2 a).choose

lemma lift_ev {A B : C} {S : P} (a : H (P := P) A B S) : Enriched.comp (res _ (pt S) (lift hC a)) (ev hC B S) = a :=
  ((pow_bij (pw_spec hC B S) A).2 a).choose_spec

lemma lift_uniq {A B : C} {S : P} {k k' : H (P := P) A (pw hC B S) (⊤_ P)}
    (h : (Enriched.comp (res _ (pt S) k) (ev hC B S) : H (P := P) A B S) = Enriched.comp (res _ (pt S) k') (ev hC B S)) : k = k' :=
  (pow_bij (pw_spec hC B S) A).1 h

lemma pt_pt {S S' : P} (f : S' ⟶ S) : f ≫ pt S = pt S' := Subsingleton.elim _ _

/-! ### Fully faithful -/

section ff
variable {F G : PresheafFunctor.{u, v, u', w, t} P C} (hF : PreservesPowers P C F)

/-- The values of a transformation of the underlying functors. -/
def sg (σ : (restriction P C).obj F ⟶ (restriction P C).obj G) {A : C} (x : (F.obj A).obj (op (⊤_ P))) : (G.obj A).obj (op (⊤_ P)) :=
  σ.app (un P A) x

lemma sg_act (σ : (restriction P C).obj F ⟶ (restriction P C).obj G) {A B : C} (a : H (P := P) A B (⊤_ P))
    (x : (F.obj A).obj (op (⊤_ P))) : sg σ (F.act a x) = G.act a (sg σ x) :=
  ConcreteCategory.congr_hom (σ.naturality (mor a)) x

include hF hC in
/-- An element which has two representations by families over the point. -/
lemma well (σ : (restriction P C).obj F ⟶ (restriction P C).obj G) {E E' A : C} {S : P} (a : H (P := P) E A S) (a' : H (P := P) E' A S)
    (x : (F.obj E).obj (op (⊤_ P))) (x' : (F.obj E').obj (op (⊤_ P)))
    (h : F.act a (res _ (pt S) x) = F.act a' (res _ (pt S) x')) :
    G.act a (res _ (pt S) (sg σ x)) = G.act a' (res _ (pt S) (sg σ x')) := by
  have key : ∀ (K : PresheafFunctor.{u, v, u', w, t} P C) {E : C} (a : H (P := P) E A S) (x : (K.obj E).obj (op (⊤_ P))),
      K.act a (res _ (pt S) x) = K.act (ev hC A S) (res _ (pt S) (K.act (lift hC a) x)) := by
    intro K E a x
    rw [K.res_act, ← K.comp_act, lift_ev]
  rw [key F a, key F a'] at h
  rw [key G a, key G a', ← sg_act, ← sg_act, (pres_bij hF (pw_spec hC A S)).1 h]

noncomputable def rep {A : C} {S : P} (y : (F.obj A).obj (op S)) : (F.obj (pw hC A S)).obj (op (⊤_ P)) :=
  ((pres_bij hF (pw_spec hC A S)).2 y).choose

lemma rep_spec {A : C} {S : P} (y : (F.obj A).obj (op S)) : F.act (ev hC A S) (res _ (pt S) (rep hC hF y)) = y :=
  ((pres_bij hF (pw_spec hC A S)).2 y).choose_spec

noncomputable def extApp (σ : (restriction P C).obj F ⟶ (restriction P C).obj G) {A : C} {S : P} (y : (F.obj A).obj (op S)) :
    (G.obj A).obj (op S) := G.act (ev hC A S) (res _ (pt S) (sg σ (rep hC hF y)))

lemma extApp_eq (σ : (restriction P C).obj F ⟶ (restriction P C).obj G) {E A : C} {S : P} (a : H (P := P) E A S)
    (x : (F.obj E).obj (op (⊤_ P))) : extApp hC hF σ (F.act a (res _ (pt S) x)) = G.act a (res _ (pt S) (sg σ x)) :=
  well hC hF σ _ _ _ _ (rep_spec hC hF _)

noncomputable def ext (σ : (restriction P C).obj F ⟶ (restriction P C).obj G) : F ⟶ G where
  app := extApp hC hF σ
  res_app {A S S'} f y := by
    obtain ⟨x, rfl⟩ : ∃ x, F.act (ev hC A S) (res _ (pt S) x) = y := ⟨_, rep_spec hC hF y⟩
    rw [extApp_eq, F.res_act, G.res_act, res_res, res_res, pt_pt, extApp_eq]
  act_app {A B S} a y := by
    obtain ⟨x, rfl⟩ : ∃ x, F.act (ev hC A S) (res _ (pt S) x) = y := ⟨_, rep_spec hC hF y⟩
    rw [extApp_eq, ← F.comp_act, ← G.comp_act, extApp_eq]

lemma pt_top (X : Pᵒᵖ ⥤ Type t) (x : X.obj (op (⊤_ P))) : res X (pt (⊤_ P)) x = x := by
  have : pt (⊤_ P) = 𝟙 _ := Subsingleton.elim _ _
  rw [this, res_id]

lemma ext_aux (σ : (restriction P C).obj F ⟶ (restriction P C).obj G) (A : C) (x : (F.obj A).obj (op (⊤_ P))) :
    extApp hC hF σ x = sg σ x := by
  have := extApp_eq hC hF σ (Enriched.one A (⊤_ P)) x
  rwa [F.one_act, G.one_act, pt_top, pt_top] at this

lemma ext_restrict (σ : (restriction P C).obj F ⟶ (restriction P C).obj G) : (restriction P C).map (ext hC hF σ) = σ := by
  apply NatTrans.ext
  funext A
  exact ConcreteCategory.hom_ext _ _ fun x => ext_aux hC hF σ A x

omit [HasFiniteProducts P] in
lemma nt_ext : ∀ σ τ : PresheafNatTrans P C F G, @PresheafNatTrans.app _ _ _ _ _ _ σ = @PresheafNatTrans.app _ _ _ _ _ _ τ → σ = τ
  | ⟨_, _, _⟩, ⟨_, _, _⟩, h => by cases h; rfl

include hC hF in
lemma faith (σ τ : F ⟶ G) (h : (restriction P C).map σ = (restriction P C).map τ) : σ = τ := by
  have h' : ∀ (A : C) (x : (F.obj A).obj (op (⊤_ P))), σ.app x = τ.app x := by
    intro A x
    have h2 : ((restriction P C).map σ).app (un P A) = ((restriction P C).map τ).app (un P A) := by rw [h]
    exact ConcreteCategory.congr_hom h2 x
  have : @PresheafNatTrans.app _ _ _ _ _ _ σ = @PresheafNatTrans.app _ _ _ _ _ _ τ := by
    funext A S y
    obtain ⟨x, rfl⟩ : ∃ x, F.act (ev hC A S) (res _ (pt S) x) = y := ⟨_, rep_spec hC hF y⟩
    rw [σ.act_app, τ.act_app, ← σ.res_app, ← τ.res_app, h']
  exact nt_ext σ τ this

end ff

/-! ### Essentially surjective -/

section ess
variable (G : Underlying P C ⥤ Type t)

/-- The value of an ordinary functor on a morphism. -/
abbrev gm {A B : C} (a : H (P := P) A B (⊤_ P)) (x : G.obj (un P A)) : G.obj (un P B) :=
  G.map (mor a) x

lemma gm_comp {A B D : C} (a : H (P := P) A B (⊤_ P)) (b : H (P := P) B D (⊤_ P)) (x : G.obj (un P A)) :
    gm G b (gm G a x) = gm G (Enriched.comp a b) x :=
  (ConcreteCategory.congr_hom (G.map_comp (mor a) (mor b)) x).symm

lemma gm_one {A : C} (x : G.obj (un P A)) : gm G (Enriched.one A (⊤_ P)) x = x :=
  ConcreteCategory.congr_hom (G.map_id (un P A)) x

/-- Precomposition of a lift. -/
lemma lift_comp {A B D : C} {S : P} (k : H (P := P) A B (⊤_ P)) (a : H (P := P) B D S) :
    Enriched.comp k (lift hC a) = lift hC (Enriched.comp (res _ (pt S) k) a) := by
  apply lift_uniq
  rw [lift_ev, Enriched.res_comp, Enriched.assoc, lift_ev]

lemma lift_ev_one (A : C) (S : P) : lift hC (ev hC A S) = Enriched.one _ (⊤_ P) := by
  apply lift_uniq
  rw [lift_ev, Enriched.res_one, Enriched.one_comp]

noncomputable def back : PresheafFunctor.{u, v, u', w, t} P C where
  obj A := {
    obj := fun S => G.obj (un P (pw hC A S.unop))
    map := fun {S S'} f => TypeCat.ofHom fun x => gm G (lift hC (res _ f.unop (ev hC A S.unop))) x
    map_id := fun S => by
      ext x
      show gm G (lift hC (res _ (𝟙 S.unop) (ev hC A S.unop))) x = x
      rw [res_id, lift_ev_one, gm_one]
    map_comp := fun {S S' S''} f g => by
      ext x
      show gm G (lift hC (res _ (g.unop ≫ f.unop) (ev hC A S.unop))) x
        = gm G (lift hC (res _ g.unop (ev hC A S'.unop))) (gm G (lift hC (res _ f.unop (ev hC A S.unop))) x)
      rw [gm_comp, lift_comp]
      congr 2
      have h : ∀ k : H (P := P) (pw hC A S.unop) (pw hC A S'.unop) (⊤_ P), res _ (pt S''.unop) k = res _ g.unop (res _ (pt S'.unop) k) :=
        fun k => by rw [res_res, pt_pt]
      rw [h, ← Enriched.res_comp, lift_ev, res_res] }
  act {A B S} a x := gm G (lift hC (Enriched.comp (ev hC A S) a)) x
  res_act {A B S S'} f a x := by
    show gm G (lift hC (res _ f (ev hC B S))) (gm G (lift hC (Enriched.comp (ev hC A S) a)) x)
      = gm G (lift hC (Enriched.comp (ev hC A S') (res _ f a))) (gm G (lift hC (res _ f (ev hC A S))) x)
    rw [gm_comp, gm_comp, lift_comp, lift_comp]
    congr 2
    rw [← Enriched.assoc, lift_ev, ← Enriched.res_comp, ← pt_pt f, ← res_res, ← Enriched.res_comp, lift_ev]
  one_act {A S} x := by rw [Enriched.comp_one, lift_ev_one, gm_one]
  comp_act {A B D S} a b x := by
    rw [gm_comp, lift_comp, ← Enriched.assoc, ← Enriched.assoc, lift_ev]

lemma back_act {A B : C} {S : P} (a : H (P := P) A B S) (x : G.obj (un P (pw hC A S))) :
    (back hC G).act a x = gm G (lift hC (Enriched.comp (ev hC A S) a)) x := rfl

lemma back_res {A : C} {S S' : P} (f : S' ⟶ S) (x : G.obj (un P (pw hC A S))) :
    res ((back hC G).obj A) f x = gm G (lift hC (res _ f (ev hC A S))) x := rfl

/-- An invertible morphism acts bijectively. -/
lemma gm_bij {A B : C} (a : H (P := P) A B (⊤_ P)) (b : H (P := P) B A (⊤_ P)) (h1 : Enriched.comp a b = Enriched.one A (⊤_ P))
    (h2 : Enriched.comp b a = Enriched.one B (⊤_ P)) : Function.Bijective (gm G a) :=
  Function.bijective_iff_has_inverse.2 ⟨gm G b, fun x => by rw [gm_comp, h1, gm_one], fun x => by rw [gm_comp, h2, gm_one]⟩

lemma back_pres : PreservesPowers P C (back hC G) := by
  intro B S E e he T
  let k : H (P := P) (pw hC E T) (pw hC B (T ⨯ S)) (⊤_ P) :=
    lift hC (Enriched.comp (res _ (prod.fst : T ⨯ S ⟶ T) (ev hC E T)) (res _ (prod.snd : T ⨯ S ⟶ S) e))
  obtain ⟨h, hh⟩ := (he (pw hC B (T ⨯ S)) T).2 (ev hC B (T ⨯ S))
  have hh : Enriched.comp (res _ (prod.fst : T ⨯ S ⟶ T) h) (res _ (prod.snd : T ⨯ S ⟶ S) e) = ev hC B (T ⨯ S) := hh
  have h1 : Enriched.comp k (lift hC h) = Enriched.one _ (⊤_ P) := by
    rw [lift_comp, ← lift_ev_one]
    congr 1
    apply (he _ T).1
    show Enriched.comp (res _ (prod.fst : T ⨯ S ⟶ T) (Enriched.comp (res _ (pt T) k) h)) (res _ (prod.snd : T ⨯ S ⟶ S) e) = _
    rw [Enriched.res_comp, Enriched.assoc, hh, res_res, pt_pt, lift_ev]
  have h2 : Enriched.comp (lift hC h) k = Enriched.one _ (⊤_ P) := by
    rw [lift_comp, ← lift_ev_one]
    congr 1
    rw [← Enriched.assoc, ← pt_pt (prod.fst : T ⨯ S ⟶ T), ← res_res, ← Enriched.res_comp, lift_ev, hh]
  have e1 : ∀ x : G.obj (un P (pw hC E T)), (back hC G).act (res _ (prod.snd : T ⨯ S ⟶ S) e)
      (res ((back hC G).obj E) (prod.fst : T ⨯ S ⟶ T) x) = gm G k x := by
    intro x
    rw [back_res, back_act, gm_comp, lift_comp, ← Enriched.assoc, lift_ev]
  have e2 : (fun x : G.obj (un P (pw hC E T)) => (back hC G).act (res _ (prod.snd : T ⨯ S ⟶ S) e)
      (res ((back hC G).obj E) (prod.fst : T ⨯ S ⟶ T) x)) = gm G k := funext e1
  exact e2 ▸ gm_bij G k _ h1 h2

lemma back_bij (A : C) : Function.Bijective (gm G (ev hC A (⊤_ P))) := by
  refine gm_bij G _ (lift hC (Enriched.one A (⊤_ P))) ?_ ?_
  · rw [lift_comp, ← lift_ev_one, Enriched.comp_one, pt_top]
  · have := lift_ev hC (Enriched.one (P := P) A (⊤_ P))
    rwa [pt_top] at this

lemma back_nat {A B : C} (a : H (P := P) A B (⊤_ P)) (x : G.obj (un P (pw hC A (⊤_ P)))) :
    gm G (ev hC B (⊤_ P)) ((back hC G).act a x) = gm G a (gm G (ev hC A (⊤_ P)) x) := by
  rw [back_act, gm_comp, gm_comp]
  congr 1
  have := lift_ev hC (Enriched.comp (ev hC A (⊤_ P)) a)
  rwa [pt_top] at this

noncomputable def backIso : (restriction P C).obj (back hC G) ≅ G :=
  NatIso.ofComponents (fun A => (Equiv.ofBijective _ (back_bij hC G A)).toIso)
    (fun a => ConcreteCategory.hom_ext _ _ fun x => back_nat hC G a x)

end ess

lemma equivalence (hC : HasPowers P C) : ((PreservesPowers.{u, v, u', w, t} P C).ι ⋙ restriction P C).IsEquivalence where
  faithful := ⟨fun {F G} σ τ h => by
    apply (PreservesPowers P C).ι.map_injective
    exact faith hC F.property _ _ h⟩
  full := ⟨fun {F G} σ => ⟨(PreservesPowers P C).homMk (ext hC F.property σ), ext_restrict hC F.property σ⟩⟩
  essSurj := ⟨fun G => ⟨⟨back hC G, back_pres hC G⟩, ⟨backIso hC G⟩⟩⟩

end main

/-! ### Rings -/

section rings
variable (P : Type u) [Category.{v} P] [HasFiniteProducts P] (Q : (Pᵒᵖ ⥤ CommRingCat.{w}) → Prop)

omit [HasFiniteProducts P] in
lemma fam_ext {A B : Pᵒᵖ ⥤ CommRingCat.{w}} {S : P} {a b : Family A B S} (h : ∀ (T : P) (s : T ⟶ S), a.app s = b.app s) : a = b := by
  cases a; cases b; congr; funext T s; exact h T s

variable {P} {A B : Pᵒᵖ ⥤ CommRingCat.{w}} {S T : P}

/-- A family with values B(U x S) is determined by its image in the families over T x S. -/
lemma recover (k : ∀ {U : P}, (U ⟶ T) → (A.obj (op U) ⟶ B.obj (op (U ⨯ S))))
    (nat : ∀ {U U' : P} (g : U' ⟶ U) (s : U ⟶ T), A.map g.op ≫ k (g ≫ s) = k s ≫ B.map (prod.map g (𝟙 S)).op) {U : P} (s : U ⟶ T) :
    k s = A.map (prod.fst : U ⨯ S ⟶ U).op ≫
      (k (prod.map s (𝟙 S) ≫ prod.fst) ≫ B.map (prod.lift (𝟙 (U ⨯ S)) (prod.map s (𝟙 S) ≫ prod.snd)).op) := by
  have e1 : prod.lift (𝟙 (U ⨯ S)) (prod.map s (𝟙 S) ≫ prod.snd) ≫ prod.map (prod.fst : U ⨯ S ⟶ U) (𝟙 S) = 𝟙 (U ⨯ S) := by
    ext <;> simp
  rw [prod.map_fst, ← Category.assoc, nat, Category.assoc, ← B.map_comp, ← op_comp, e1, op_id, B.map_id, Category.comp_id]

lemma build_nat (g : Family A B (T ⨯ S)) {U U' : P} (f : U' ⟶ U) (s : U ⟶ T) :
    A.map f.op ≫ (A.map (prod.fst : U' ⨯ S ⟶ U').op ≫ g.app (prod.map (f ≫ s) (𝟙 S)))
      = (A.map (prod.fst : U ⨯ S ⟶ U).op ≫ g.app (prod.map s (𝟙 S))) ≫ B.map (prod.map f (𝟙 S)).op := by
  have n := g.nat (prod.map f (𝟙 S)) (prod.map s (𝟙 S))
  have e1 : prod.map (f ≫ s) (𝟙 S) = prod.map f (𝟙 S) ≫ prod.map s (𝟙 S) := by ext <;> simp
  rw [Category.assoc, ← n, e1, ← Category.assoc, ← Category.assoc, ← A.map_comp, ← A.map_comp, ← op_comp, ← op_comp, prod.map_fst]

lemma build_eq (g : Family A B (T ⨯ S)) {U : P} (s : U ⟶ T ⨯ S) :
    (A.map (prod.fst : U ⨯ S ⟶ U).op ≫ g.app (prod.map (s ≫ prod.fst) (𝟙 S))) ≫ B.map (prod.lift (𝟙 U) (s ≫ prod.snd)).op = g.app s := by
  have n := g.nat (prod.lift (𝟙 U) (s ≫ prod.snd)) (prod.map (s ≫ prod.fst) (𝟙 S))
  have e1 : prod.lift (𝟙 U) (s ≫ prod.snd) ≫ prod.map (s ≫ prod.fst) (𝟙 S) = s := by
    ext <;> simp <;> first | exact prod.lift_fst _ _ | exact prod.lift_snd _ _
  rw [Category.assoc, ← n, e1, ← Category.assoc, ← A.map_comp, ← op_comp, prod.lift_fst, op_id, A.map_id, Category.id_comp]

/-- The evaluation from B(- x S) to B, with parameter in S. -/
noncomputable def evalFam (B : Pᵒᵖ ⥤ CommRingCat.{w}) (S : P) : Family ((prod.functor.flip.obj S).op ⋙ B) B S where
  app {T} s := B.map (prod.lift (𝟙 T) s).op
  nat {T T'} g s := (B.map_comp (prod.map g (𝟙 S)).op (prod.lift (𝟙 T') (g ≫ s)).op).symm.trans
    ((congrArg B.map (by rw [← op_comp, ← op_comp]; congr 1; ext <;> simp)).trans (B.map_comp (prod.lift (𝟙 T) s).op g.op))

lemma rings (hQ : ∀ (B : Pᵒᵖ ⥤ CommRingCat.{w}) (S : P), Q B → Q ((prod.functor.flip.obj S).op ⋙ B)) : HasPowers P (RingObj P Q) := by
  intro B S
  refine ⟨⟨(prod.functor.flip.obj S).op ⋙ B.1, hQ _ _ B.2⟩, evalFam B.1 S, fun A T => ⟨?_, ?_⟩⟩
  · intro (h : Family A.1 ((prod.functor.flip.obj S).op ⋙ B.1) T) (h' : Family A.1 ((prod.functor.flip.obj S).op ⋙ B.1) T) hh
    refine fam_ext P fun U s => ?_
    refine (recover (B := B.1) (S := S) (fun s => h.app s) (fun g s => h.nat g s) s).trans
      (Eq.trans ?_ (recover (B := B.1) (S := S) (fun s => h'.app s) (fun g s => h'.nat g s) s).symm)
    exact congrArg (fun k => A.1.map (prod.fst : U ⨯ S ⟶ U).op ≫ k) (congrArg (fun a : Family A.1 B.1 (T ⨯ S) => a.app (prod.map s (𝟙 S))) hh)
  · intro (g : Family A.1 B.1 (T ⨯ S))
    exact ⟨(⟨fun {U} s => A.1.map (prod.fst : U ⨯ S ⟶ U).op ≫ g.app (prod.map s (𝟙 S)), fun f s => build_nat g f s⟩ :
      Family A.1 ((prod.functor.flip.obj S).op ⋙ B.1) T), fam_ext P fun U s => build_eq g s⟩

end rings

/-! ### The condition on powers is needed -/

section ex

/-- The trivial enriched category with one object. -/
abbrev triv : Enriched.{1, 0, 0, 0} Type Unit where
  Hom _ _ := (Functor.const _).obj Unit
  one _ _ := ()
  comp _ _ := ()
  res_one _ _ _ _ := rfl
  res_comp _ _ _ := rfl
  one_comp _ := rfl
  comp_one _ := rfl
  assoc _ _ _ := rfl

/-- The constant functor. -/
def constF (X : Typeᵒᵖ ⥤ Type) : @PresheafFunctor.{1, 0, 0, 0, 0} Type _ Unit triv :=
  letI := triv
  { obj := fun _ => X
    act := fun _ x => x
    res_act := fun _ _ _ => rfl
    one_act := fun _ => rfl
    comp_act := fun _ _ _ => rfl }

lemma example_case : ∃ (P : Type 1) (_ : Category.{0} P) (_ : HasFiniteProducts P) (C : Type) (_ : Enriched.{1, 0, 0, 0} P C)
      (F G : PresheafFunctor.{1, 0, 0, 0, 0} P C), HasPowers P C ∧
      Nonempty ((restriction P C).obj F ≅ (restriction P C).obj G) ∧ IsEmpty (F ≅ G) := by
  let _ := triv
  have e : (⊤_ Type) ≃ Unit := (terminalIsoIsTerminal Types.isTerminalPUnit).toEquiv
  refine ⟨Type, inferInstance, inferInstance, Unit, triv, constF ((Functor.const _).obj Bool), constF (yoneda.obj Bool), ?_, ⟨?_⟩, ⟨?_⟩⟩
  · intro _ S
    exact ⟨(), (), fun _ _ => ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩⟩
  · refine NatIso.ofComponents (fun _ => Equiv.toIso (?_ : Bool ≃ ((⊤_ Type) ⟶ Bool))) (fun _ => ?_)
    · exact ((Equiv.funUnique Unit Bool).symm.trans (e.symm.arrowCongr (Equiv.refl _))).trans TypeCat.homEquiv.symm
    · rfl
  · intro i
    let f : Bool → (Bool ⟶ Bool) := fun b => i.hom.app (A := ()) (S := (Bool : Type)) b
    have hf : Function.Surjective f := fun y => ⟨i.inv.app (A := ()) (S := (Bool : Type)) y, by
      have := congrArg (fun κ : constF (yoneda.obj Bool) ⟶ constF (yoneda.obj Bool) => κ.app (A := ()) (S := (Bool : Type)) y) i.inv_hom_id
      exact this⟩
    have hg : Function.Surjective fun b => (TypeCat.homEquiv (f b) : Bool → Bool) := TypeCat.homEquiv.surjective.comp hf
    have := Fintype.card_le_of_surjective _ hg
    simp at this

end ex

end OMA.P_mo_507650

theorem OMA.solution : type_of% @OMA.S_mo_507650.main :=
  ⟨fun _ _ _ _ _ h => OMA.P_mo_507650.equivalence h, fun _ _ _ Q h => OMA.P_mo_507650.rings Q h, OMA.P_mo_507650.example_case⟩
