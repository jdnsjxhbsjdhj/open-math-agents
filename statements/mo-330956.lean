import Mathlib

/-!
# Two-cell complexes, Toda brackets and differentials in Adams spectral sequences

Source: https://mathoverflow.net/questions/330956

The post asks (Question 1) for a systematic connection between the action of s-th order
operations on two-cell complexes and persistence of elements on the s-line of an Adams spectral
sequence, and (Question 2) whether d_2 is bounded from above by the secondary operation
attached to the relation d_1 d_1 = 0, so that vanishing of the latter forces vanishing of d_2.

The setting is an arbitrary pretriangulated category (for instance the stable homotopy
category) and an arbitrary Adams tower Y_0 <- Y_1 <- Y_2 <- ..., with triangles
Y_(s+1) -> Y_s -> I_s -> Y_(s+1)[1]. The only property of the layers that is used is that every
map Y_s -> I_t factors through j_s : Y_s -> I_s, as in an Adams resolution, where the I_t are
relatively injective and the j_s are relatively monic. An element of the s-line is a map
x : X -> I_s, for X any object (a sphere in the classical case), and d_1 x = x followed by d_s.

For composable maps f, g, h the set Toda f g h consists of the maps X[1] -> W obtained as
follows: extend g over the cone of f (the two-cell complex when X and Y are spheres), apply h,
and factor the result through the pinch map to the top cell X[1]. main states

1. Toda f g h is nonempty iff fg = 0 and gh = 0; it is a full coset of the usual
   indeterminacy; it can be computed on any one cone of f; and it does not contain zero iff the
   operation h acts nontrivially on every extension of g to the two-cell complex.
2. (Question 1, all lines.) For every s: x on the (s+1)-line is a permanent cycle, that is
   x comes from a map X -> Y_(s+1), iff there is a map a : X -> Y_s with a j_s = 0 such that x is
   the value of the operation d_s on the two-cell complex of a. A map a : X -> Y_s with a j_s = 0
   does not lift to Y_(s+2) iff d_s acts nontrivially on the two-cell complex of a.
3. (Question 2.) For x on the s-line, d_2 x is defined iff d_1 x = 0, and minus the suspension of
   every value of d_2 x lies in the bracket of x, d_s, d_(s+1): this is the bound from above.
   Consequently, if this secondary operation does not contain zero, x does not survive to E_3.
   If it contains zero, then some value of d_2 x is a primary operation I_s -> I_(s+2)[1] applied
   to x. If all its elements are d_1-boundaries, then x survives to E_3.

Scope: existence of the classical Adams resolution, the identification of the E_2 page with Ext
over the Steenrod algebra, the elements h_j and h_i h_j, and the differentials d_n for n at
least 3 are not formalized. Compositions are written in diagrammatic order.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace OMA.S_mo_330956

variable {C : Type 1} [Category.{0} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- beta is a value of the operation h on the extension u of g to the cone K of f. -/
def ValueOn {X Y Z W : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) {K : C} (i : Y ⟶ K)
    (q : K ⟶ X⟦(1 : ℤ)⟧) (β : X⟦(1 : ℤ)⟧ ⟶ W) : Prop :=
  Triangle.mk f i q ∈ distTriang C ∧ ∃ u : K ⟶ Z, i ≫ u = g ∧ u ≫ h = q ≫ β

/-- The Toda bracket of three composable maps. -/
def Toda {X Y Z W : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) : Set (X⟦(1 : ℤ)⟧ ⟶ W) :=
  {β | ∃ (K : C) (i : Y ⟶ K) (q : K ⟶ X⟦(1 : ℤ)⟧), ValueOn f g h i q β}

/-- An Adams tower. -/
structure Tower (C : Type 1) [Category.{0} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] where
  Y : ℕ → C
  I : ℕ → C
  p : ∀ s, Y (s + 1) ⟶ Y s
  j : ∀ s, Y s ⟶ I s
  δ : ∀ s, I s ⟶ (Y (s + 1))⟦(1 : ℤ)⟧
  dist : ∀ s, Triangle.mk (p s) (j s) (δ s) ∈ distTriang C
  factor : ∀ s t (b : Y s ⟶ I t), ∃ c : I s ⟶ I t, b = j s ≫ c

/-- The operation inducing the first differential. -/
def Tower.d (T : Tower C) (s : ℕ) : T.I s ⟶ (T.I (s + 1))⟦(1 : ℤ)⟧ :=
  T.δ s ≫ (T.j (s + 1))⟦(1 : ℤ)⟧'

/-- y is a value of the second differential on x. -/
def Tower.IsD2 (T : Tower C) (s : ℕ) {X : C} (x : X ⟶ T.I s)
    (y : X ⟶ (T.I (s + 2))⟦(1 : ℤ)⟧) : Prop :=
  ∃ w : X ⟶ (T.Y (s + 2))⟦(1 : ℤ)⟧,
    w ≫ (T.p (s + 1))⟦(1 : ℤ)⟧' = x ≫ T.δ s ∧ w ≫ (T.j (s + 2))⟦(1 : ℤ)⟧' = y

/-- x survives to the third page: its boundary lifts to stage s + 3 of the tower. -/
def Tower.SurvivesToE3 (T : Tower C) (s : ℕ) {X : C} (x : X ⟶ T.I s) : Prop :=
  ∃ z : X ⟶ (T.Y (s + 3))⟦(1 : ℤ)⟧,
    z ≫ (T.p (s + 2))⟦(1 : ℤ)⟧' ≫ (T.p (s + 1))⟦(1 : ℤ)⟧' = x ≫ T.δ s

theorem main : ∀ (C : Type 1) [Category.{0} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C],
    (∀ (X Y Z W : C) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W),
      ((Toda f g h).Nonempty ↔ f ≫ g = 0 ∧ g ≫ h = 0) ∧
      (∀ β₀ ∈ Toda f g h, ∀ β, β ∈ Toda f g h ↔
        ∃ (a : X⟦(1 : ℤ)⟧ ⟶ Z) (b : Y⟦(1 : ℤ)⟧ ⟶ W), β = β₀ + a ≫ h + f⟦(1 : ℤ)⟧' ≫ b) ∧
      (∀ (K : C) (i : Y ⟶ K) (q : K ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f i q ∈ distTriang C →
        (∀ β, β ∈ Toda f g h ↔ ValueOn f g h i q β) ∧
        (0 ∉ Toda f g h ↔ ∀ u : K ⟶ Z, i ≫ u = g → u ≫ h ≠ 0))) ∧
    (∀ (T : Tower C) (s : ℕ) (X : C),
      (∀ x : X ⟶ T.I (s + 1),
        (x ≫ T.δ (s + 1) = 0 ↔ ∃ a : X ⟶ T.Y (s + 1), a ≫ T.j (s + 1) = x) ∧
        (x ≫ T.δ (s + 1) = 0 ↔ ∃ a : X ⟶ T.Y s, a ≫ T.j s = 0 ∧
          x⟦(1 : ℤ)⟧' ∈ Toda a (T.j s) (T.d s))) ∧
      (∀ a : X ⟶ T.Y s, a ≫ T.j s = 0 →
        ((¬ ∃ b : X ⟶ T.Y (s + 2), b ≫ T.p (s + 1) ≫ T.p s = a) ↔
          ∀ (K : C) (i : T.Y s ⟶ K) (q : K ⟶ X⟦(1 : ℤ)⟧), Triangle.mk a i q ∈ distTriang C →
            ∀ u : K ⟶ T.I s, i ≫ u = T.j s → u ≫ T.d s ≠ 0))) ∧
    (∀ (T : Tower C) (s : ℕ) (X : C) (x : X ⟶ T.I s),
      ((∃ y, T.IsD2 s x y) ↔ x ≫ T.d s = 0) ∧
      (∀ y, T.IsD2 s x y →
        -(y⟦(1 : ℤ)⟧') ∈ Toda x (T.d s) ((T.d (s + 1))⟦(1 : ℤ)⟧')) ∧
      (T.SurvivesToE3 s x ↔ T.IsD2 s x 0) ∧
      (0 ∉ Toda x (T.d s) ((T.d (s + 1))⟦(1 : ℤ)⟧') → ¬ T.SurvivesToE3 s x) ∧
      (0 ∈ Toda x (T.d s) ((T.d (s + 1))⟦(1 : ℤ)⟧') →
        ∃ b : T.I s ⟶ (T.I (s + 2))⟦(1 : ℤ)⟧, T.IsD2 s x (x ≫ b)) ∧
      (x ≫ T.d s = 0 →
        (∀ β ∈ Toda x (T.d s) ((T.d (s + 1))⟦(1 : ℤ)⟧'),
          ∃ a : X ⟶ T.I (s + 1), β = (a ≫ T.d (s + 1))⟦(1 : ℤ)⟧') → T.SurvivesToE3 s x)) := by
  sorry

end OMA.S_mo_330956
