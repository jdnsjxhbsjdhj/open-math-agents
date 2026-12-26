import Mathlib

/-!
# Type 3 `Ext¹` vanishing for intersection-cohomology-like objects via t-structures (MO 492711)

Source: https://mathoverflow.net/questions/492711
Claim lives in: the answer to the question (Type 3 `Ext¹` vanishing between minimal extensions
`IC(S; A)` and `IC(R; B)` on incomparable strata via the perverse t-structure and localization
triangles `i_* i^! → id → j_* j^*`).

Conventions mapped to Mathlib:
- Ambient derived/triangulated categories are modeled by `CategoryTheory.Pretriangulated`
  categories with additive integer shifts `[HasShift _ ℤ]`, `[∀ n : ℤ, (shiftFunctor _ n).Additive]`.
- Perverse t-structures are modeled by `CategoryTheory.Triangulated.TStructure`.
- Derived `Ext¹(L, M)` is modeled by morphisms `L ⟶ M⟦(1 : ℤ)⟧` (and `Ext^k` by `L ⟶ M⟦k⟧`).
- Distinguished localization triangles `i_* i^! M → M → j_* j^* M → (i_* i^! M)⟦1⟧` are given as
  membership in `Pretriangulated.distTriang`.
- Adjunctions `i^* ⊣ i_*` and `j^* ⊣ j_*` are modeled by `CategoryTheory.Adjunction`.

Statement:
For any universe `u` and hom-universe `v`:
1. **t-structure `Ext^k` vanishing:** For any pretriangulated category `D` with t-structure `t`,
   objects `X, Y : D` with `t.le (-1) X` and `t.ge 1 Y`, and any integer `k ≤ 1`, every morphism
   `X ⟶ Y⟦k⟧` is zero.
2. **Stratification devissage:** For any pretriangulated category `D`, object `L : D`, and finite
   filtration `M : Fin (m + 1) → D` with distinguished triangles
   `M r.castSucc ⟶ M r.succ ⟶ Q r ⟶ (M r.castSucc)⟦1⟧` and `IsZero (M 0)`, if every morphism
   `L ⟶ (Q r)⟦k⟧` is zero (for all `r : Fin m`), then every morphism `L ⟶ (M (Fin.last m))⟦k⟧`
   is zero.
3. **Two-strata Type 3 `Ext¹` vanishing (answer's exact argument):** Given pretriangulated
   categories `D`, `D_Z`, `D_Y`, `D_R` with a t-structure `t_Y` on `D_Y`, additive shift-commuting
   adjunctions `iStar ⊣ iPush` (`D ⇄ D_Z`), `iYStar ⊣ iYPush` (`D_Z ⇄ D_Y`), and `jRStar ⊣ jRPush`
   (`D_Z ⇄ D_R`), objects `L, M : D`, a localization triangle
   `iYPush (iYShriek (iShriek M)) ⟶ iShriek M ⟶ jRPush (jRStar (iShriek M)) ⟶ ...` in `D_Z` with
   `M ≅ iPush (iShriek M)`, if `jRStar (iStar L)` is zero (disjoint support on the open stratum
   `R`), `t_Y.le (-1) (iYStar (iStar L))`, and `t_Y.ge 1 (iYShriek (iShriek M))` (minimal extension
   bounds on `Y`), then every morphism `L ⟶ M⟦(1 : ℤ)⟧` in `D` is zero.

What is not stated:
This formalizes the abstract triangulated / t-structure / recollement devissage proved in the
answer for Type 3 `Ext¹` vanishing. It does not construct the category of constructible sheaves
on a Whitney/PL stratified space, the perverse t-structure, or address Types 1 and 2 in the main
question.

Credit: @yhay81
-/

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated CategoryTheory.Pretriangulated

namespace OMA.S_mo_492711

theorem main : (∀ {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (t : TStructure D) {X Y : D}, t.le (-1) X → t.ge 1 Y → ∀ (k : ℤ), k ≤ 1 → ∀ (f : X ⟶ Y⟦k⟧), f = 0) ∧ (∀ {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {m : ℕ} (L : D) (k : ℤ) (M : Fin (m + 1) → D) (Q : Fin m → D), IsZero (M 0) → (∀ r : Fin m, ∃ (a : M r.castSucc ⟶ M r.succ) (b : M r.succ ⟶ Q r) (c : Q r ⟶ (M r.castSucc)⟦(1 : ℤ)⟧), Triangle.mk a b c ∈ distTriang D) → (∀ (r : Fin m) (f : L ⟶ (Q r)⟦k⟧), f = 0) → ∀ (f : L ⟶ (M (Fin.last m))⟦k⟧), f = 0) ∧ (∀ {D D_Z D_Y D_R : Type u} [Category.{v} D] [Category.{v} D_Z] [Category.{v} D_Y] [Category.{v} D_R] [Preadditive D] [Preadditive D_Z] [Preadditive D_Y] [Preadditive D_R] [HasZeroObject D] [HasZeroObject D_Z] [HasZeroObject D_Y] [HasZeroObject D_R] [HasShift D ℤ] [HasShift D_Z ℤ] [HasShift D_Y ℤ] [HasShift D_R ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D_Z n).Additive] [∀ n : ℤ, (shiftFunctor D_Y n).Additive] [∀ n : ℤ, (shiftFunctor D_R n).Additive] [Pretriangulated D] [Pretriangulated D_Z] [Pretriangulated D_Y] [Pretriangulated D_R] (t_Y : TStructure D_Y) (iStar : D ⥤ D_Z) (iPush : D_Z ⥤ D) (_ : iStar ⊣ iPush) [iPush.CommShift ℤ] (iYStar : D_Z ⥤ D_Y) (iYPush : D_Y ⥤ D_Z) (_ : iYStar ⊣ iYPush) [iYPush.CommShift ℤ] (jRStar : D_Z ⥤ D_R) (jRPush : D_R ⥤ D_Z) (_ : jRStar ⊣ jRPush) [jRPush.CommShift ℤ] (L M : D) (iShriekM : D_Z) (_ : M ≅ iPush.obj iShriekM) (iYShriekM : D_Y) (a : iYPush.obj iYShriekM ⟶ iShriekM) (b : iShriekM ⟶ jRPush.obj (jRStar.obj iShriekM)) (c : jRPush.obj (jRStar.obj iShriekM) ⟶ (iYPush.obj iYShriekM)⟦(1 : ℤ)⟧), Triangle.mk a b c ∈ distTriang D_Z → IsZero (jRStar.obj (iStar.obj L)) → t_Y.le (-1) (iYStar.obj (iStar.obj L)) → t_Y.ge 1 iYShriekM → ∀ (f : L ⟶ M⟦(1 : ℤ)⟧), f = 0) := by sorry

end OMA.S_mo_492711
