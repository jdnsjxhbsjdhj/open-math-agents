import Mathlib

/-!
# Effective epimorphisms of presentable categories: the posetal case, and a symmetric monoidal counterexample

Source: https://mathoverflow.net/questions/342206

A presentable infinity-category which is a poset is the same thing as a complete lattice, and a morphism of Pr^R between two of them is
a map r with a left adjoint l. Limits in Pr^R and in Pr^L are computed on underlying categories, so for such r the Cech nerve
consists of posets and its geometric realization in Pr^R is the limit, along left adjoints, of a cosimplicial poset, written out below.

Questions 1, 2 and 3 are answered for these morphisms: r is an effective epimorphism if and only if its left adjoint is conservative,
and in particular every colocalization is an effective epimorphism.

Question 4 asks for the same in commutative algebras of Pr^L, where the poset objects are the commutative quantales (frames are the case
where the product is the meet). There conservativity of the left adjoint is not enough: the inclusion of the open sets of the
Sierpinski space in all its subsets is conservative and not surjective, but it is an epimorphism of commutative quantales. So its Cech conerve
is constant and the limit of the conerve is the target, not the source.
-/

namespace OMA.S_mo_342206

/-- The n-th level of the Cech nerve of r : the (n+1)-fold fibre power of U over X, computed on underlying categories. -/
def Cech {U X : Type*} (r : U → X) (n : ℕ) : Type _ :=
  {u : Fin (n + 1) → U // ∀ i j, r (u i) = r (u j)}

/-- The order of the fibre power is pointwise. -/
instance {U X : Type*} [PartialOrder U] (r : U → X) (n : ℕ) : PartialOrder (Cech r n) :=
  inferInstanceAs (PartialOrder {u : Fin (n + 1) → U // ∀ i j, r (u i) = r (u j)})

/-- The simplicial structure of the Cech nerve. -/
def Cech.pull {U X : Type*} (r : U → X) {m n : ℕ} (φ : Fin (m + 1) →o Fin (n + 1)) (w : Cech r n) : Cech r m :=
  ⟨fun i => w.1 (φ i), fun i j => w.2 (φ i) (φ j)⟩

/-- The limit over the simplex category of the levels of the Cech nerve along the left adjoints of the simplicial structure maps:
a compatible family x, where compatibility for φ says that x n is the value at x m of the left adjoint of pull φ,
that is, the least w with x m ≤ pull φ w. -/
def Tot {U X : Type*} [PartialOrder U] (r : U → X) : Type _ :=
  {x : ∀ n, Cech r n // ∀ (m n : ℕ) (φ : Fin (m + 1) →o Fin (n + 1)), IsLeast {w : Cech r n | x m ≤ Cech.pull r φ w} (x n)}

/-- Families are compared levelwise. -/
instance {U X : Type*} [PartialOrder U] (r : U → X) : PartialOrder (Tot r) :=
  inferInstanceAs (PartialOrder {x : ∀ n, Cech r n //
    ∀ (m n : ℕ) (φ : Fin (m + 1) →o Fin (n + 1)), IsLeast {w : Cech r n | x m ≤ Cech.pull r φ w} (x n)})

/-- r, with left adjoint l, is an effective epimorphism: the comparison map from X to the limit, which sends y to the constant families l y,
is an isomorphism of posets. -/
def IsEffectiveEpi {U X : Type*} [PartialOrder U] [PartialOrder X] (l : X → U) (r : U → X) : Prop :=
  ∃ e : X ≃o Tot r, ∀ y n i, ((e y).1 n).1 i = l y

/-- A functor is conservative if a morphism whose image is invertible is invertible. -/
def Conservative {X U : Type*} [PartialOrder X] (l : X → U) : Prop :=
  ∀ x y, x ≤ y → l x = l y → x = y

/-- Strong monoidal left adjoints from a frame, with the meet as product, to a commutative quantale. -/
structure IsQuantaleHom {B Q : Type*} [Order.Frame B] [CompleteLattice Q] [CommMonoid Q] (g : B → Q) : Prop where
  map_one : g ⊤ = 1
  map_mul : ∀ a b, g (a ⊓ b) = g a * g b
  map_sSup : ∀ s : Set B, g (sSup s) = sSup (g '' s)

theorem main :
    (∀ (U X : Type) [CompleteLattice U] [CompleteLattice X] (l : X → U) (r : U → X), GaloisConnection l r →
      (∀ (m n : ℕ) (φ : Fin (m + 1) →o Fin (n + 1)), ∃ push : Cech r m → Cech r n, GaloisConnection push (Cech.pull r φ)) ∧
      (∀ x : Tot r, ∃ y : X, ∀ n i, (x.1 n).1 i = l y) ∧
      (IsEffectiveEpi l r ↔ Conservative l) ∧
      (IsEffectiveEpi l r ↔ Function.Surjective r) ∧
      ((∀ x y, l x ≤ l y → x ≤ y) → IsEffectiveEpi l r)) ∧
    ∃ (A B : Type) (_ : Order.Frame A) (_ : Order.Frame B) (i : FrameHom A B),
      Conservative i ∧ ¬ Function.Surjective i ∧
      ∀ (Q : Type) [CompleteLattice Q] [CommMonoid Q] [IsQuantale Q] (g h : B → Q), IsQuantaleHom g → IsQuantaleHom h →
        (∀ a, g (i a) = h (i a)) → g = h := by
  sorry

end OMA.S_mo_342206
