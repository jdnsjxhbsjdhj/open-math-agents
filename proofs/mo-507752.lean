import OMAStatements.S_mo_507752
import Mathlib

open CategoryTheory Opposite Limits CompHausLike CompHausLike.LocallyConstant TopologicalSpace
  OMA.S_mo_507752

universe u

namespace S507752

section glue

variable {S : CompHaus.{u}} {Z : Type (u + 1)} (r : LocallyConstant S Z) (Y : CondensedSet.{u})

abbrev fib (a : Function.Fiber r) : CompHaus.{u} := fiber.{u, u + 1} (P := fun _ => True) r a

abbrev inc (a : Function.Fiber r) : fib r a ⟶ S :=
  sigmaIncl.{u, u + 1} (P := fun _ => True) r a

lemma comp_apply' (y : Y.obj.obj (op S)) (a : Function.Fiber r) :
    Y.obj.map (inc r a).op y =
      ConcreteCategory.hom (CompHausLike.sigmaComparison.{u, u + 1} Y.obj (fun a => (fib r a).1))
        (ConcreteCategory.hom (Y.obj.mapIso (sigmaIso.{u, u + 1} (P := fun _ => True) r).op).hom y) a :=
  (ConcreteCategory.congr_hom
    (sigmaComparison_comp_sigmaIso.{u, u + 1} (P := fun _ => True) r a Y.obj) y).symm

lemma sec_ext {y z : Y.obj.obj (op S)}
    (h : ∀ a, Y.obj.map (inc r a).op y = Y.obj.map (inc r a).op z) : y = z := by
  apply injective_of_mono (Y.obj.mapIso (sigmaIso.{u, u + 1} (P := fun _ => True) r).op).hom
  apply injective_of_mono (CompHausLike.sigmaComparison.{u, u + 1} Y.obj (fun a => (fib r a).1))
  funext a
  rw [← comp_apply', ← comp_apply']
  exact h a

lemma exists_glue (x : ∀ a : Function.Fiber r, Y.obj.obj (op (fib r a))) :
    ∃ y : Y.obj.obj (op S), ∀ a, Y.obj.map (inc r a).op y = x a := by
  obtain ⟨w, hw⟩ := (asIso (CompHausLike.sigmaComparison.{u, u + 1} Y.obj (fun a => (fib r a).1))).toEquiv.surjective x
  obtain ⟨y, hy⟩ := (Y.obj.mapIso (sigmaIso.{u, u + 1} (P := fun _ => True) r).op).toEquiv.surjective w
  refine ⟨y, fun a => ?_⟩
  rw [comp_apply']
  have h1 : (Y.obj.mapIso (sigmaIso.{u, u + 1} (P := fun _ => True) r).op).hom y = w := hy
  rw [h1]
  exact congrFun hw a

lemma sec_id (y : Y.obj.obj (op S)) : Y.obj.map (𝟙 S).op y = y := by
  rw [op_id]
  exact ConcreteCategory.congr_hom (Y.obj.map_id (op S)) y

lemma inc_val (a : Function.Fiber r) (s : fib r a) : r ((inc r a) s) = a.image :=
  Function.Fiber.map_eq_image r a s

end glue

section extend

variable {G : Type (u + 1)} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

abbrev lc [DiscreteTopology G] {S : CompHaus.{u}} (f : C(S, G)) : LocallyConstant S G :=
  ⟨f, (IsLocallyConstant.iff_continuous f).2 f.2⟩

abbrev lc2 [DiscreteTopology G] {S : CompHaus.{u}} (f g : C(S, G)) : LocallyConstant S (G × G) :=
  ⟨fun s => (f s, g s), (lc f).2.prodMk (lc g).2⟩

variable (D : SingleObj G ⥤ CondensedSet.{u})

abbrev rho (g : G) (S : CompHaus.{u}) (x : (D.obj (SingleObj.star G)).obj.obj (op S)) :
    (D.obj (SingleObj.star G)).obj.obj (op S) :=
  (D.map (X := SingleObj.star G) (Y := SingleObj.star G) g).hom.app (op S) x

lemma rho_one (S : CompHaus.{u}) (x) : rho D 1 S x = x := by
  have h := D.map_id (SingleObj.star G)
  have h2 := NatTrans.congr_app (congrArg (fun q => q.hom) h) (op S)
  exact ConcreteCategory.congr_hom h2 x

lemma rho_mul (g h : G) (S : CompHaus.{u}) (x) : rho D (g * h) S x = rho D g S (rho D h S x) := by
  have e := D.map_comp (X := SingleObj.star G) (Y := SingleObj.star G) (Z := SingleObj.star G) h g
  have h2 := NatTrans.congr_app (congrArg (fun q => q.hom) e) (op S)
  exact ConcreteCategory.congr_hom h2 x

lemma rho_nat (g : G) {S T : CompHaus.{u}} (t : T ⟶ S) (x) :
    (D.obj (SingleObj.star G)).obj.map t.op (rho D g S x) =
      rho D g T ((D.obj (SingleObj.star G)).obj.map t.op x) :=
  (ConcreteCategory.congr_hom
    ((D.map (X := SingleObj.star G) (Y := SingleObj.star G) g).hom.naturality t.op) x).symm

variable [DiscreteTopology G]

lemma exists_act (S : CompHaus.{u}) (f : C(S, G)) (x : (D.obj (SingleObj.star G)).obj.obj (op S)) :
    ∃ y : (D.obj (SingleObj.star G)).obj.obj (op S),
      ∀ (T : CompHaus.{u}) (t : T ⟶ S) (g : G), (∀ s, f (t s) = g) →
        (D.obj (SingleObj.star G)).obj.map t.op y =
          rho D g T ((D.obj (SingleObj.star G)).obj.map t.op x) := by
  obtain ⟨y, hy⟩ := exists_glue (lc f) (D.obj (SingleObj.star G)) (fun a =>
    rho D a.image _ ((D.obj (SingleObj.star G)).obj.map (inc (lc f) a).op x))
  refine ⟨y, fun T t g hg => ?_⟩
  apply sec_ext ((lc f).comap t.hom.hom)
  intro b
  rw [rho_nat, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp]
  let c : fib ((lc f).comap t.hom.hom) b ⟶ fib (lc f) (Function.Fiber.mk (lc f) (t b.preimage)) :=
    ConcreteCategory.ofHom
      { toFun := fun s => ⟨t s.val, by
          have h1 : f (t s.val) = g := hg _
          have h2 : f (t b.preimage) = g := hg _
          change f (t s.val) = f (t b.preimage)
          rw [h1, h2]⟩
        continuous_toFun := by fun_prop }
  have hc : inc ((lc f).comap t.hom.hom) b ≫ t = c ≫ inc (lc f) _ := rfl
  rw [hc, op_comp, Functor.map_comp_apply, hy, rho_nat, Functor.map_comp_apply]
  congr 1
  have h3 := inc_val (lc f) (Function.Fiber.mk (lc f) (t b.preimage)) ⟨t b.preimage, rfl⟩
  rw [← h3]
  exact hg _

noncomputable def extAct : EnrichedPresheaf G where
  X := D.obj (SingleObj.star G)
  act S f x := (exists_act D S f x).choose
  one_act S x := by
    have h := (exists_act D S 1 x).choose_spec S (𝟙 S) 1 (fun _ => rfl)
    rw [rho_one, sec_id, sec_id] at h
    exact h
  mul_act S f g x := by
    apply sec_ext (lc2 f g)
    intro a
    set i := inc (lc2 f g) a
    have h1 : ∀ s, f (i s) = a.image.1 := fun s => congrArg Prod.fst (inc_val _ a s)
    have h2 : ∀ s, g (i s) = a.image.2 := fun s => congrArg Prod.snd (inc_val _ a s)
    rw [(exists_act D S (f * g) x).choose_spec _ i (a.image.1 * a.image.2)
        (fun s => by rw [ContinuousMap.mul_apply, h1, h2]),
      (exists_act D S f _).choose_spec _ i _ h1, (exists_act D S g x).choose_spec _ i _ h2,
      rho_mul]
  natural {S T} t f x := by
    apply sec_ext (lc (f.comp t.hom.hom))
    intro a
    set i := inc (lc (f.comp t.hom.hom)) a
    have h1 : ∀ s, f (t (i s)) = a.image := fun s => inc_val (lc (f.comp t.hom.hom)) a s
    rw [(exists_act D T (f.comp t.hom.hom) _).choose_spec _ i _ h1, ← Functor.map_comp_apply,
      ← Functor.map_comp_apply, ← op_comp, (exists_act D S f x).choose_spec _ (i ≫ t) _ h1]

lemma extAct_const (S : CompHaus.{u}) (g : G) (x : (D.obj (SingleObj.star G)).obj.obj (op S)) :
    (extAct D).act S (ContinuousMap.const _ g) x = rho D g S x := by
  have h := (exists_act D S (ContinuousMap.const _ g) x).choose_spec S (𝟙 S) g (fun _ => rfl)
  rw [sec_id, sec_id] at h
  exact h

instance : (restrict G).EssSurj where
  mem_essImage D := ⟨extAct D, ⟨NatIso.ofComponents (fun _ => Iso.refl (D.obj (SingleObj.star G)))
    (fun {_ _} (g : G) => by
      apply ObjectProperty.hom_ext
      ext S x
      exact extAct_const D S.unop g x)⟩⟩

instance : (restrict G).Full where
  map_surjective {A B} φ := by
    refine ⟨⟨φ.app (SingleObj.star G), fun S f x => ?_⟩, ?_⟩
    · have nat : ∀ {T : CompHaus.{u}} (t : T ⟶ S) (z : A.X.obj.obj (op S)),
          B.X.obj.map t.op ((φ.app (SingleObj.star G)).hom.app (op S) z) =
            (φ.app (SingleObj.star G)).hom.app (op T) (A.X.obj.map t.op z) := fun t z =>
        (ConcreteCategory.congr_hom ((φ.app (SingleObj.star G)).hom.naturality t.op) z).symm
      have eqv : ∀ (T : CompHaus.{u}) (g : G) (z : A.X.obj.obj (op T)),
          (φ.app (SingleObj.star G)).hom.app (op T) (A.act T (ContinuousMap.const _ g) z) =
            B.act T (ContinuousMap.const _ g) ((φ.app (SingleObj.star G)).hom.app (op T) z) := by
        intro T g z
        have e := φ.naturality (X := SingleObj.star G) (Y := SingleObj.star G) g
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (congrArg (fun q => q.hom) e) (op T)) z
      apply sec_ext (lc f)
      intro a
      have h1 : f.comp (inc (lc f) a).hom.hom = ContinuousMap.const _ a.image :=
        ContinuousMap.ext fun s => inc_val (lc f) a s
      have e1 := A.natural (inc (lc f) a) f x
      have e2 := B.natural (inc (lc f) a) f ((φ.app (SingleObj.star G)).hom.app (op S) x)
      rw [h1] at e1 e2
      refine (nat _ _).trans ((congrArg _ e1).trans ((eqv _ _ _).trans ?_))
      exact (congrArg _ (nat _ _).symm).trans e2.symm
    · ext x
      rfl

end extend

section general

variable {G : Type (u + 1)} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

instance : (restrict G).Faithful where
  map_injective {A B} φ ψ h := Subtype.ext (NatTrans.congr_app h (SingleObj.star G))

abbrev ev {T : CompHaus.{u}} (q : (CondensedSet.LocallyConstant.functor.{u}.obj G).obj.obj (op T)) :
    LocallyConstant T G := q

lemma discrete_of_iso [UCompactlyGeneratedSpace.{u} G] (A : EnrichedPresheaf G)
    (e : (restrict G).obj A ≅ translation G) : DiscreteTopology G := by
  let ψ : A.X ⟶ CondensedSet.LocallyConstant.functor.{u}.obj G := e.hom.app (SingleObj.star G)
  let χ : CondensedSet.LocallyConstant.functor.{u}.obj G ⟶ A.X := e.inv.app (SingleObj.star G)
  have hχ : ∀ (S : CompHaus.{u}) (z : LocallyConstant S G),
      ψ.hom.app (op S) (χ.hom.app (op S) z) = z := fun S z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun q => q.hom) (NatTrans.congr_app e.inv_hom_id (SingleObj.star G))) (op S)) z
  have eqv : ∀ (T : CompHaus.{u}) (g : G) (z : A.X.obj.obj (op T)) (s : T),
      (ev (ψ.hom.app (op T) (A.act T (ContinuousMap.const _ g) z))) s =
        g * (ev (ψ.hom.app (op T) z)) s := by
    intro T g z s
    have e := e.hom.naturality (X := SingleObj.star G) (Y := SingleObj.star G) g
    have e2 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun q => q.hom) e) (op T)) z
    exact congrArg (fun q : LocallyConstant T G => q s) e2
  have nat : ∀ {S T : CompHaus.{u}} (t : T ⟶ S) (z : A.X.obj.obj (op S)) (s : T),
      (ev (ψ.hom.app (op S) z)) (t s) =
        (ev (ψ.hom.app (op T) (A.X.obj.map t.op z))) s := fun {S T} t z s =>
    congrArg (fun q : LocallyConstant T G => q s)
      (ConcreteCategory.congr_hom (ψ.hom.naturality t.op) z).symm
  have key : ∀ (S : CompHaus.{u}) (f : C(S, G)), IsLocallyConstant f := by
    intro S f
    let one : LocallyConstant S G := LocallyConstant.const S 1
    let x := χ.hom.app (op S) one
    let h : LocallyConstant S G := ψ.hom.app (op S) (A.act S f x)
    have hh : (h : S → G) = f := by
      funext s
      let t : CompHaus.of PUnit.{u + 1} ⟶ S := CompHausLike.ofHom _ (ContinuousMap.const _ s)
      have h1 : f.comp t.hom.hom = ContinuousMap.const _ (f s) := rfl
      have h2 : h s = _ := nat t (A.act S f x) PUnit.unit
      rw [h2, A.natural, h1, eqv, ← nat t x PUnit.unit]
      have h3 : (ev (ψ.hom.app (op S) x)) = one := hχ S one
      rw [h3]
      exact mul_one _
    rw [← hh]
    exact h.isLocallyConstant
  have hc : @Continuous G G _ ⊥ id := by
    refine @continuous_from_uCompactlyGeneratedSpace G G _ ⊥ _ id fun S g => ?_
    exact @IsLocallyConstant.continuous _ G _ ⊥ g (key S g)
  exact ⟨le_antisymm (continuous_id_iff_le.1 hc) bot_le⟩

end general

end S507752

theorem OMA.solution : type_of% @OMA.S_mo_507752.main := by
  intro G _ _ _ _
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h ⟨A, ⟨e⟩⟩ => h (S507752.discrete_of_iso A e)⟩
  · exact S507752.discrete_of_iso _ ((OMA.S_mo_507752.restrict G).objObjPreimageIso
      (OMA.S_mo_507752.translation G))
  · exact { }
