import Mathlib

/-!
# Line bundles algebraically equivalent to zero are the translation invariant ones, from the theorem of the cube

Source: https://mathoverflow.net/questions/451760

Mumford defines Pic^0(A) of an abelian variety A as the set of line bundles L with t_a^* L = L for all points a. The post
asks for a proof, without representability results, that these are the line bundles algebraically equivalent to zero, and
gets stuck on one step: if a family C on a parameter variety T times A deforms L to the trivial bundle, why is every
fibre of C, in particular L, invariant under translations?

We prove that this follows directly from the theorem of the cube, applied on T x A x A to
  (1 x m)^* C - (1 x p_1)^* C - (1 x p_2)^* C.
The setting contains just what the proof uses. V is a category with finite products (varieties over an algebraically
closed field k), Pic is a contravariant functor to abelian groups which vanishes on the point, A is a group object, and
Param is the class of connected parameter varieties. The theorem of the cube is used in its standard form: a class on
T x A x A which is zero on {t} x A x A, on T x {0} x A and on T x A x {0} is zero.

1. If M on T x A is zero over a point t_0, then for EVERY point t the fibre L = M_t satisfies
   m^* L = p_1^* L + p_2^* L, is additive for the addition of maps to A, and is invariant under all translations.
2. For the converse we use the fact quoted in the post: for some K (an ample bundle), each translation invariant L is
   t_a^* K - K for a point a. The family m^* K - p^* K on A x A deforms it to zero.
3. So for line bundles on A the three conditions are equivalent: algebraically equivalent to zero, translation
   invariant, and m^* L = p_1^* L + p_2^* L.

The theorem of the cube and Mumford's theorem on t_a^* K - K are the classical inputs; neither is reproved. No Picard scheme
and no representability is used.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe v u w

namespace OMA.S_mo_451760

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]

/-- Pull back of line bundle classes along f. -/
def pb (Pic : Vᵒᵖ ⥤ AddCommGrpCat.{w}) {X Y : V} (f : X ⟶ Y) : Pic.obj (Opposite.op Y) →+ Pic.obj (Opposite.op X) :=
  (Pic.map f.op).hom

/-- The translation x -> x + a of the group object A by a point a. -/
def translation {A : V} [GrpObj A] (a : 𝟙_ V ⟶ A) : A ⟶ A := lift (𝟙 A) (toUnit A ≫ a) ≫ μ

/-- The inclusion of the fibre {t} x A in T x A. -/
def fibre {T : V} (A : V) (t : 𝟙_ V ⟶ T) : A ⟶ T ⊗ A := lift (toUnit A ≫ t) (𝟙 A)

/-- The theorem of the cube on T x A x A. -/
def CubeTheorem (Pic : Vᵒᵖ ⥤ AddCommGrpCat.{w}) (A : V) [GrpObj A] (T : V) : Prop :=
  ∀ (t : 𝟙_ V ⟶ T) (N : Pic.obj (Opposite.op (T ⊗ (A ⊗ A)))),
    pb Pic (fibre (A ⊗ A) t) N = 0 →
    pb Pic (T ◁ lift (toUnit A ≫ η) (𝟙 A)) N = 0 →
    pb Pic (T ◁ lift (𝟙 A) (toUnit A ≫ η)) N = 0 → N = 0

/-- L is a fibre of a family over a parameter variety which has a zero fibre. -/
def AlgEquivZero (Pic : Vᵒᵖ ⥤ AddCommGrpCat.{w}) (Param : V → Prop) (A : V) (L : Pic.obj (Opposite.op A)) : Prop :=
  ∃ (T : V) (_ : Param T) (t₀ t₁ : 𝟙_ V ⟶ T) (M : Pic.obj (Opposite.op (T ⊗ A))),
    pb Pic (fibre A t₀) M = 0 ∧ pb Pic (fibre A t₁) M = L

/-- Mumford's definition of Pic^0: L is invariant under all translations. -/
def TranslationInvariant (Pic : Vᵒᵖ ⥤ AddCommGrpCat.{w}) (A : V) [GrpObj A] (L : Pic.obj (Opposite.op A)) : Prop :=
  ∀ a : 𝟙_ V ⟶ A, pb Pic (translation a) L = L

/-- L is primitive: m^* L = p_1^* L + p_2^* L. -/
def Primitive (Pic : Vᵒᵖ ⥤ AddCommGrpCat.{w}) (A : V) [GrpObj A] (L : Pic.obj (Opposite.op A)) : Prop :=
  pb Pic (μ : A ⊗ A ⟶ A) L = pb Pic (fst A A) L + pb Pic (snd A A) L

theorem main :
    ∀ (V : Type u) [Category.{v} V] [CartesianMonoidalCategory V] (Pic : Vᵒᵖ ⥤ AddCommGrpCat.{w}) (Param : V → Prop)
      (A : V) [GrpObj A],
      (∀ P : Pic.obj (Opposite.op (𝟙_ V)), P = 0) →
      (∀ T : V, Param T → CubeTheorem Pic A T) →
      (∀ (T : V) (_ : Param T) (t₀ t : 𝟙_ V ⟶ T) (M : Pic.obj (Opposite.op (T ⊗ A))), pb Pic (fibre A t₀) M = 0 →
        Primitive Pic A (pb Pic (fibre A t) M) ∧ TranslationInvariant Pic A (pb Pic (fibre A t) M) ∧
        ∀ (B : V) (f g : B ⟶ A), pb Pic (lift f g ≫ μ) (pb Pic (fibre A t) M) =
          pb Pic f (pb Pic (fibre A t) M) + pb Pic g (pb Pic (fibre A t) M)) ∧
      (Param A → ∀ K : Pic.obj (Opposite.op A),
        (∀ L, TranslationInvariant Pic A L → ∃ a : 𝟙_ V ⟶ A, L = pb Pic (translation a) K - K) →
        ∀ L, (AlgEquivZero Pic Param A L ↔ TranslationInvariant Pic A L) ∧
          (TranslationInvariant Pic A L ↔ Primitive Pic A L)) := by
  sorry

end OMA.S_mo_451760
