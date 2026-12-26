import Mathlib

/-!
# Representability of the diagonal of a classifying stack and representability of torsors

Source: https://mathoverflow.net/questions/385913

The post recalls that the diagonal of the stack M_1 of genus one curves is not representable by schemes because there is a
torsor X under an elliptic curve E which is not a scheme, and X embeds into Isom(E, X). Question 1.1 asks whether in
general the existence of objects which are not schemes (only locally schemes for the topology) should force the diagonal not to be
representable by schemes, and whether the converse holds.

We prove the exact principle for the stacks for which the mechanism of the post operates, the classifying stacks BG of sheaves of
commutative groups G on the category of schemes, for an arbitrary Grothendieck topology (etale, fppf, fpqc, ...). The objects of BG over
a scheme S are the G-torsors over S. The diagonal of a stack is representable by schemes iff for any two objects P, Q
over a scheme S the sheaf Isom(P, Q) on schemes over S is represented by a scheme over S. The theorem says

* for a G-torsor P over S, the torsor P is a scheme iff Isom(G_S, P) is a scheme, where G_S is the trivial torsor;
* the diagonal of BG is representable by schemes iff every G-torsor over every scheme is a scheme.

So for these stacks both the implication and its converse in Question 1.1 hold. All group sheaves and torsors take values in
sets of the universe Type 1 (the size of the category of schemes); smaller ones are included by lifting. A presheaf is
called representable when it has a universal element.
-/

open CategoryTheory Opposite

namespace OMA.S_mo_385913

/-- A torsor on a site (C, K) under a presheaf of commutative groups: a sheaf of sets with a compatible action of the
groups, simply transitive on sections, which locally has sections. -/
structure Torsor {C : Type 1} [Category.{0} C] (K : GrothendieckTopology C) (G : Cᵒᵖ ⥤ CommGrpCat.{1}) where
  /-- the underlying presheaf of sets -/
  sec : Cᵒᵖ ⥤ Type 1
  isSheaf : Presieve.IsSheaf K sec
  /-- the action -/
  act : ∀ {U : C}, G.obj (op U) → sec.obj (op U) → sec.obj (op U)
  one_act : ∀ {U : C} (p : sec.obj (op U)), act 1 p = p
  mul_act : ∀ {U : C} (g h : G.obj (op U)) (p : sec.obj (op U)), act (g * h) p = act g (act h p)
  map_act : ∀ {U V : C} (f : V ⟶ U) (g : G.obj (op U)) (p : sec.obj (op U)),
    sec.map f.op (act g p) = act (G.map f.op g) (sec.map f.op p)
  simplyTransitive : ∀ {U : C} (p q : sec.obj (op U)), ∃! g, act g p = q
  locallyNonempty : ∀ U : C, ∃ R ∈ K U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f → Nonempty (sec.obj (op V))

/-- An isomorphism of the restrictions of two torsors to an object T of the site: bijections on the sections over all
objects over T, compatible with restrictions and with the action. -/
structure IsoOver {C : Type 1} [Category.{0} C] {K : GrothendieckTopology C} {G : Cᵒᵖ ⥤ CommGrpCat.{1}}
    (P Q : Torsor K G) (T : C) where
  /-- the bijections -/
  app : ∀ U : C, (U ⟶ T) → P.sec.obj (op U) → Q.sec.obj (op U)
  bijective : ∀ (U : C) (f : U ⟶ T), Function.Bijective (app U f)
  map_app : ∀ (U V : C) (h : V ⟶ U) (f : U ⟶ T) (p : P.sec.obj (op U)),
    Q.sec.map h.op (app U f p) = app V (h ≫ f) (P.sec.map h.op p)
  app_act : ∀ (U : C) (f : U ⟶ T) (g : G.obj (op U)) (p : P.sec.obj (op U)),
    app U f (P.act g p) = Q.act g (app U f p)

/-- The presheaf Isom(P, Q). -/
def isom {C : Type 1} [Category.{0} C] {K : GrothendieckTopology C} {G : Cᵒᵖ ⥤ CommGrpCat.{1}}
    (P Q : Torsor K G) : Cᵒᵖ ⥤ Type 1 where
  obj T := IsoOver P Q T.unop
  map {T T'} t := ↾fun φ =>
    { app := fun U f => φ.app U (f ≫ t.unop)
      bijective := fun U f => φ.bijective U (f ≫ t.unop)
      map_app := fun U V h f p => by rw [φ.map_app, Category.assoc]
      app_act := fun U f g p => φ.app_act U (f ≫ t.unop) g p }
  map_id T := by
    have h : ∀ x y : IsoOver P Q T.unop, x.app = y.app → x = y := by
      rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl
      rfl
    refine ConcreteCategory.hom_ext _ _ fun φ => h _ _ ?_
    funext U f
    exact congrArg (φ.app U) (Category.comp_id f)
  map_comp {_ _ T''} s t := by
    have h : ∀ x y : IsoOver P Q T''.unop, x.app = y.app → x = y := by
      rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl
      rfl
    refine ConcreteCategory.hom_ext _ _ fun φ => h _ _ ?_
    funext U f
    exact congrArg (φ.app U) (Category.assoc f t.unop s.unop).symm

/-- A presheaf is representable when it has a universal element. -/
def Representable {C : Type 1} [Category.{0} C] (F : Cᵒᵖ ⥤ Type 1) : Prop :=
  ∃ (X : C) (x : F.obj (op X)), ∀ (T : C) (y : F.obj (op T)), ∃! f : T ⟶ X, F.map f.op x = y

/-- The restriction of a presheaf of groups on schemes to the schemes over S. -/
def restrict (G : AlgebraicGeometry.Scheme.{0}ᵒᵖ ⥤ CommGrpCat.{1}) (S : AlgebraicGeometry.Scheme.{0}) :
    (Over S)ᵒᵖ ⥤ CommGrpCat.{1} := (Over.forget S).op ⋙ G

/-- The G-torsors over the scheme S, that is, the objects of BG over S. -/
abbrev TorsorOver (J : GrothendieckTopology AlgebraicGeometry.Scheme.{0})
    (G : AlgebraicGeometry.Scheme.{0}ᵒᵖ ⥤ CommGrpCat.{1}) (S : AlgebraicGeometry.Scheme.{0}) :=
  Torsor (J.over S) (restrict G S)

/-- The diagonal of BG is representable by schemes. -/
def DiagonalRepresentable (J : GrothendieckTopology AlgebraicGeometry.Scheme.{0})
    (G : AlgebraicGeometry.Scheme.{0}ᵒᵖ ⥤ CommGrpCat.{1}) : Prop :=
  ∀ (S : AlgebraicGeometry.Scheme.{0}) (P Q : TorsorOver J G S), Representable (isom P Q)

theorem main :
    ∀ (J : GrothendieckTopology AlgebraicGeometry.Scheme.{0}) (G : AlgebraicGeometry.Scheme.{0}ᵒᵖ ⥤ CommGrpCat.{1}),
      Presieve.IsSheaf J (G ⋙ forget CommGrpCat.{1}) →
      (∀ S : AlgebraicGeometry.Scheme.{0}, ∃ E : TorsorOver J G S,
        E.sec = restrict G S ⋙ forget CommGrpCat.{1} ∧
        ∀ P : TorsorOver J G S, Representable P.sec ↔ Representable (isom E P)) ∧
      (DiagonalRepresentable J G ↔
        ∀ (S : AlgebraicGeometry.Scheme.{0}) (P : TorsorOver J G S), Representable P.sec) := by
  sorry

end OMA.S_mo_385913
