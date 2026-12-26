import Mathlib

/-!
# Plain and enriched presheaves in condensed mathematics agree only for discrete hom objects

Source: https://mathoverflow.net/questions/507752

The post compares plain, enriched and internal category theory over condensed sets (anima), in
particular the three resulting notions of a presheaf category.

Here the comparison is settled for categories with one object. A topological group `G` gives a
category `BG` with one object which is enriched in (and internal to) condensed sets: its hom object is
the condensed group `S ↦ C(S, G)`. A presheaf on `BG` with values in condensed sets is

* in the enriched (equivalently, internal) sense a condensed set `X` with an action
  `C(S, G) × X(S) → X(S)` natural in the compact Hausdorff space `S` (`EnrichedPresheaf G`);
* in the plain sense a functor from the ordinary category `SingleObj G`, which only remembers the
  points of the hom object, to condensed sets.

(Left actions are used; passing to inverses identifies them with right actions, that is with
contravariant functors.)

Restricting the action to constant maps gives a comparison functor `restrict G` from enriched to
plain presheaves. The theorem says that for a compactly generated topological group `G`, for example
for a locally compact Hausdorff or a metrizable group, this functor is an equivalence if and only if
`G` is discrete; when `G` is not discrete, the translation action of `G` on its underlying discrete
set is a plain presheaf which does not come from an enriched one.
-/

namespace OMA.S_mo_507752

open CategoryTheory Opposite

universe u

variable (G : Type (u + 1)) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A presheaf of condensed sets on `BG` in the sense of enriched category theory: a condensed set
with an action of the condensed group `S ↦ C(S, G)`. -/
structure EnrichedPresheaf where
  /-- the underlying condensed set -/
  X : CondensedSet.{u}
  /-- the action on sections over a compact Hausdorff space -/
  act : ∀ S : CompHaus.{u}, C(S, G) → X.obj.obj (op S) → X.obj.obj (op S)
  one_act : ∀ (S : CompHaus.{u}) (x : X.obj.obj (op S)), act S 1 x = x
  mul_act : ∀ (S : CompHaus.{u}) (f g : C(S, G)) (x : X.obj.obj (op S)),
    act S (f * g) x = act S f (act S g x)
  natural : ∀ {S T : CompHaus.{u}} (t : T ⟶ S) (f : C(S, G)) (x : X.obj.obj (op S)),
    X.obj.map t.op (act S f x) = act T (f.comp t.hom.hom) (X.obj.map t.op x)

variable {G}

/-- Morphisms of enriched presheaves: maps of condensed sets compatible with the actions. -/
def EnrichedPresheaf.Hom (A B : EnrichedPresheaf G) : Type (u + 1) :=
  { φ : A.X ⟶ B.X // ∀ (S : CompHaus.{u}) (f : C(S, G)) (x : A.X.obj.obj (op S)),
      φ.hom.app (op S) (A.act S f x) = B.act S f (φ.hom.app (op S) x) }

/-- The category of enriched presheaves on `BG`. -/
instance : Category.{u + 1} (EnrichedPresheaf G) where
  Hom A B := EnrichedPresheaf.Hom A B
  id A := ⟨𝟙 A.X, fun _ _ _ => rfl⟩
  comp {A B C} φ ψ := ⟨φ.1 ≫ ψ.1, fun S f x =>
    (congrArg (ψ.1.hom.app (op S)) (φ.2 S f x)).trans (ψ.2 S f _)⟩
  id_comp φ := Subtype.ext (Category.id_comp φ.1)
  comp_id φ := Subtype.ext (Category.comp_id φ.1)
  assoc φ ψ χ := Subtype.ext (Category.assoc φ.1 ψ.1 χ.1)

variable (G)

/-- The comparison functor from enriched to plain presheaves on `BG`: only the action of the
constant maps, that is of the points of `G`, is kept. -/
def restrict : EnrichedPresheaf G ⥤ (SingleObj G ⥤ CondensedSet.{u}) where
  obj A :=
    { obj := fun _ => A.X
      map := fun {_ _} (g : G) =>
        ⟨{ app := fun S => ↾(A.act S.unop (ContinuousMap.const _ g))
           naturality := fun S T t => by
             ext x
             exact (A.natural t.unop (ContinuousMap.const _ g) x).symm }⟩
      map_id := fun _ => by
        apply ObjectProperty.hom_ext
        ext S x
        exact A.one_act _ x
      map_comp := fun {_ _ _} (g h : G) => by
        apply ObjectProperty.hom_ext
        ext S x
        exact A.mul_act S.unop (ContinuousMap.const _ h) (ContinuousMap.const _ g) x }
  map {A B} φ :=
    { app := fun _ => φ.1
      naturality := fun {_ _} (g : G) => by
        apply ObjectProperty.hom_ext
        ext S x
        exact φ.2 S.unop (ContinuousMap.const _ g) x }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The translation action of `G` on its underlying discrete set, a plain presheaf on `BG`. The
condensed set attached to a set `M` has the locally constant maps `S → M` as sections over `S`. -/
noncomputable def translation : SingleObj G ⥤ CondensedSet.{u} where
  obj _ := CondensedSet.LocallyConstant.functor.{u}.obj G
  map {_ _} (g : G) := CondensedSet.LocallyConstant.functor.{u}.map (↾fun h : G => g * h)
  map_id _ := by
    rw [← CategoryTheory.Functor.map_id]
    congr 1
    ext h
    exact one_mul h
  map_comp {_ _ _} (g h : G) := by
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    ext k
    exact mul_assoc h g k

/-- For a compactly generated topological group `G`, enriched presheaves of condensed sets on `BG`
are the same as plain ones if and only if `G` is discrete, and if `G` is not discrete then the
translation action on the underlying discrete set of `G` is a plain presheaf without an enriched
structure. -/
theorem main :
    ∀ (G : Type (u + 1)) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [UCompactlyGeneratedSpace.{u} G],
      ((restrict G).IsEquivalence ↔ DiscreteTopology G) ∧
      (¬ DiscreteTopology G →
        ¬ ∃ A : EnrichedPresheaf G, Nonempty ((restrict G).obj A ≅ translation G)) := by
  sorry

end OMA.S_mo_507752
