import Mathlib

/-!
# Sheaves of sets do not embed localic `∞`-groupoids

Source: https://mathoverflow.net/questions/458622
Credit: @Kay0k1

Localic groupoids embed, after localization, into 1-topoi. The post asks for the definition of the
`∞`-topos of sheaves on a localic `∞`-groupoid, that is, on a simplicial locale, and whether it gives
a full embedding into `∞`-topoi.

The theorem shows what a definition must avoid, already for simplicial locales which are discrete in each
degree, that is, for simplicial sets `X`. A sheaf of sets on `X` is a family of sheaves on the levels
`X n` compatible with all structure maps. For discrete levels this is a map `F ⟶ X` all of whose
naturality squares are pullbacks.
1. If `X` has one vertex and one edge, then the category of sheaves of sets on `X` is equivalent to the
   category of sets, by the functor of constant sheaves. So its 1-topos is that of the point.
2. Some `X` of this kind has a second cohomology class with integer coefficients which is not zero,
   although all such classes on a one-point simplicial set vanish. The example is the classifying
   object `K(ℤ, 2)`.
Hence the 1-topos of sheaves of sets does not determine a localic `∞`-groupoid. The `∞`-topos of sheaves of
spaces is not defined here, and the full embedding is not decided.
-/

namespace OMA.S_mo_458622

open CategoryTheory Simplicial Opposite

/-- The naturality squares of `p : F ⟶ X` are pullbacks: an element of `F` is determined by its image in
`X` together with any one of its restrictions, and all compatible pairs occur. -/
def IsSheaf (X : SSet.{0}) : ObjectProperty (Over X) := fun F =>
  ∀ (a b : SimplexCategoryᵒᵖ) (α : a ⟶ b) (x : X.obj a) (y : F.left.obj b),
    F.hom.app b y = X.map α x → ∃! z : F.left.obj a, F.hom.app a z = x ∧ F.left.map α z = y

/-- The category of sheaves of sets on the levelwise discrete localic `∞`-groupoid `X`. -/
abbrev Sh (X : SSet.{0}) : Type 1 := (IsSheaf X).FullSubcategory

/-- The product of a set and a simplicial set. -/
def prodSet (S : Type) (X : SSet.{0}) : SSet.{0} where
  obj n := S × X.obj n
  map α := ↾fun s => (s.1, X.map α s.2)
  map_id n := by
    ext s
    · rfl
    · exact X.map_id_apply n s.2
  map_comp α β := by
    ext s
    · rfl
    · exact X.map_comp_apply α β s.2

/-- The product with `X`, as an object over `X`. -/
def constOver (X : SSet.{0}) : Type ⥤ Over X where
  obj S := Over.mk (Y := prodSet S X) { app := fun _ => ↾fun s => s.2 }
  map f := Over.homMk { app := fun _ => ↾fun s => (f s.1, s.2) }

/-- The functor of constant sheaves. -/
def constSheaf (X : SSet.{0}) : Type ⥤ Sh X :=
  (IsSheaf X).lift (constOver X) fun S a b α x y h => by
    refine ⟨(y.1, x), ⟨rfl, Prod.ext rfl h.symm⟩, ?_⟩
    rintro ⟨s, x'⟩ ⟨h1, h2⟩
    have h3 : ((s, X.map α x') : S × X.obj b) = y := h2
    have h4 := congrArg Prod.fst h3
    exact Prod.ext h4 h1

/-- Simplicial 2-cocycles with integer coefficients. -/
def IsCocycle (X : SSet.{0}) (c : X _⦋2⦌ → ℤ) : Prop :=
  ∀ t : X _⦋3⦌, c (X.δ 0 t) - c (X.δ 1 t) + c (X.δ 2 t) - c (X.δ 3 t) = 0

/-- Simplicial 2-coboundaries with integer coefficients. -/
def IsCoboundary (X : SSet.{0}) (c : X _⦋2⦌ → ℤ) : Prop :=
  ∃ b : X _⦋1⦌ → ℤ, ∀ t : X _⦋2⦌, c t = b (X.δ 0 t) - b (X.δ 1 t) + b (X.δ 2 t)

/-- The simplicial set has one vertex and one edge. -/
def OneEdge (X : SSet.{0}) : Prop :=
  (∃ v : X _⦋0⦌, ∀ w, w = v) ∧ ∃ e : X _⦋1⦌, ∀ w, w = e

theorem main : (∀ X : SSet.{0}, OneEdge X → (constSheaf X).IsEquivalence) ∧
    (∀ X : SSet.{0}, (∀ n, ∃ v : X.obj n, ∀ w, w = v) → ∀ c, IsCocycle X c → IsCoboundary X c) ∧
    ∃ X : SSet.{0}, OneEdge X ∧ ∃ c, IsCocycle X c ∧ ¬ IsCoboundary X c := by
  sorry

end OMA.S_mo_458622
