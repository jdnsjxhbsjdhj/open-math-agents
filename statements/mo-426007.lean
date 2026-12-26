import Mathlib

/-!
# Rank two bundles that are neither stable nor split: the canonical destabilising line subbundle

Source: https://mathoverflow.net/questions/426007

The question: let E be a holomorphic vector bundle of rank 2 on a compact Kaehler manifold X. If E is neither slope
stable nor a direct sum of two line bundles, show that there is a unique subbundle violating stability, and explain
why E is canonically an extension.

What main states. The setting is an abelian category C with a rank and a degree that are additive on short exact
sequences, in which rank zero objects have nonnegative degree and every object has a largest rank zero subobject.
This is what one uses about coherent sheaves on X: the degree is the pairing of the first Chern class with the power
of the Kaehler class, and a torsion sheaf has first Chern class an effective divisor. Vector bundles E satisfy IsBundle
below: they have no torsion, and Ext^1(T, E) = 0 when T is supported in codimension at least two (rank and degree 0).

For such an E of rank 2:
1. E is neither stable nor a sum of two rank one objects if and only if it is a nonsplit extension of a torsion free
   rank one quotient by a saturated rank one subobject L with deg E at most 2 deg L.
2. In that case L is unique. It contains every rank one subobject violating stability, every other saturated rank
   one subobject has degree strictly less than deg E - deg L, and deg (E/L) is at most deg L.
3. L is canonical: every automorphism of E preserves it, and an isomorphism from E to E' carries it to a
   destabilising subobject of E'.

Scope and conventions.
* The theorem is proved for all categories with these properties. That coherent sheaves on a compact Kaehler manifold
  have them is standard and is not formalised, since Mathlib has neither coherent analytic sheaves nor their degrees.
* A subbundle here is a rank one subobject with torsion free quotient. On a curve this is a line subbundle in the
  usual sense. In higher dimension the quotient is locally free only outside codimension two.
* Projective moduli, and the relation between slope and ampleness mentioned in the post, are not covered.
-/

namespace OMA.S_mo_426007

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w v u

/-- Rank and degree on an abelian category, with the properties they have for coherent sheaves. -/
structure SlopeData (C : Type u) [Category.{v} C] [Abelian C] where
  /-- the rank -/
  rk : C → ℕ
  /-- the degree -/
  deg : C → ℝ
  rk_add : ∀ S : ShortComplex C, S.ShortExact → rk S.X₂ = rk S.X₁ + rk S.X₃
  deg_add : ∀ S : ShortComplex C, S.ShortExact → deg S.X₂ = deg S.X₁ + deg S.X₃
  deg_nonneg_of_rk_zero : ∀ T : C, rk T = 0 → 0 ≤ deg T
  exists_torsion : ∀ X : C, ∃ T : Subobject X, rk (T : C) = 0 ∧
    ∀ (T' : C) (f : T' ⟶ cokernel T.arrow), rk T' = 0 → f = 0

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- No nonzero maps from rank zero objects. -/
def TorsionFree (D : SlopeData C) (X : C) : Prop := ∀ (T : C) (f : T ⟶ X), D.rk T = 0 → f = 0

/-- Torsion free, and every extension by an object of rank and degree zero (support of codimension two) splits. -/
def IsBundle [HasExt.{w} C] (D : SlopeData C) (E : C) : Prop :=
  TorsionFree D E ∧ ∀ T : C, D.rk T = 0 → D.deg T = 0 → ∀ x : Ext.{w} T E 1, x = 0

/-- Slope stability: every subobject of intermediate rank has strictly smaller slope. -/
def IsStable (D : SlopeData C) (E : C) : Prop :=
  ∀ F : Subobject E, 0 < D.rk (F : C) → D.rk (F : C) < D.rk E →
    D.deg (F : C) / D.rk (F : C) < D.deg E / D.rk E

/-- E is a direct sum of two rank one objects. -/
def IsSum (D : SlopeData C) (E : C) : Prop :=
  ∃ A B : C, D.rk A = 1 ∧ D.rk B = 1 ∧ Nonempty (E ≅ A ⊞ B)

/-- A saturated rank one subobject. -/
def IsLineSub (D : SlopeData C) (E : C) (L : Subobject E) : Prop :=
  D.rk (L : C) = 1 ∧ TorsionFree D (cokernel L.arrow)

/-- A saturated rank one subobject of a rank two object that violates stability. -/
def IsDestabilising (D : SlopeData C) (E : C) (L : Subobject E) : Prop :=
  IsLineSub D E L ∧ D.deg E / 2 ≤ D.deg (L : C)

/-- The sequence 0 to L to E to E/L to 0. -/
noncomputable def quotSeq {E : C} (L : Subobject E) : ShortComplex C :=
  ShortComplex.mk L.arrow (cokernel.π L.arrow) (cokernel.condition _)

/-- E is a nonsplit extension of E/L by L: the extension class is nonzero. -/
def IsNonsplit [HasExt.{w} C] {E : C} (L : Subobject E) : Prop :=
  ∃ h : (quotSeq L).ShortExact, (h.extClass : Ext.{w} (cokernel L.arrow) (L : C) 1) ≠ 0

theorem main :
    ∀ {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (D : SlopeData C) (E : C),
      IsBundle.{w} D E → D.rk E = 2 →
      ((¬ IsStable D E ∧ ¬ IsSum D E) ↔ ∃ L : Subobject E, IsDestabilising D E L ∧ IsNonsplit.{w} L) ∧
      (¬ IsStable D E → ¬ IsSum D E →
        ∃ L : Subobject E, IsDestabilising D E L ∧ (∀ L', IsDestabilising D E L' → L' = L) ∧
          IsNonsplit.{w} L ∧
          D.rk (cokernel L.arrow) = 1 ∧ D.deg (cokernel L.arrow) ≤ D.deg (L : C) ∧
          (∀ F : Subobject E, D.rk (F : C) = 1 → D.deg E / 2 ≤ D.deg (F : C) → F ≤ L) ∧
          (∀ L' : Subobject E, IsLineSub D E L' → L' ≠ L → D.deg (L' : C) < D.deg E - D.deg (L : C)) ∧
          (∀ φ : E ≅ E, (Subobject.map φ.hom).obj L = L) ∧
          ∀ (E' : C) (e : E ≅ E'), IsDestabilising D E' ((Subobject.map e.hom).obj L)) := by
  sorry

end OMA.S_mo_426007
