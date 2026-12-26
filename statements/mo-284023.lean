import Mathlib

/-!
# Derived equivalences preserve Serre functors and pluricanonical rings

Source: https://mathoverflow.net/questions/284023

The post asks whether K-stability is invariant under equivalence of derived categories, and whether
derived equivalent K-stable Fano varieties are K-equivalent.

`C` and `D` play the roles of D^b(Coh X) and D^b(Coh Y). For a smooth projective X of dimension n the
Serre functor is `S = - ⊗ ω_X[n]`, so `T = S[-n]` is the twist by ω_X, and for a line bundle `L` the
spaces Hom(T^m L, L) = H^0(X, -m K_X) with the product `antiMul` form the anticanonical ring, while
Hom(L, T^m L) = H^0(X, m K_X) with `canMul` form the canonical ring.
-/

namespace OMA.S_mo_284023

open CategoryTheory

/-- A Serre functor on a `k`-linear category with finite dimensional Hom spaces: an autoequivalence `S`
with isomorphisms Hom(X, Y) = Hom(Y, S X)^* natural in `X` and `Y`. -/
structure Serre (k : Type*) [Field k] (C : Type*) [Category C] [Preadditive C] [Linear k C] where
  S : C ⥤ C
  equiv : S.IsEquivalence
  finite : ∀ X Y : C, Module.Finite k (X ⟶ Y)
  dual : ∀ X Y : C, (X ⟶ Y) ≃ₗ[k] Module.Dual k (Y ⟶ S.obj X)
  left : ∀ {X X' Y : C} (f : X' ⟶ X) (g : X ⟶ Y) (h : Y ⟶ S.obj X'),
    dual X' Y (f ≫ g) h = dual X Y g (h ≫ S.map f)
  right : ∀ {X Y Y' : C} (g : X ⟶ Y) (u : Y ⟶ Y') (h : Y' ⟶ S.obj X),
    dual X Y' (g ≫ u) h = dual X Y g (u ≫ h)

/-- The functor `S[-n]`. -/
def Serre.twist {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
    [HasShift C ℤ] (s : Serre k C) (n : ℤ) : C ⥤ C :=
  s.S ⋙ shiftFunctor C (-n)

section

variable {C : Type*} [Category C]

/-- The powers of an endofunctor. -/
def pow (T : C ⥤ C) : ℕ → (C ⥤ C)
  | 0 => 𝟭 C
  | m + 1 => pow T m ⋙ T

/-- `T^(b+a) X = T^a (T^b X)`. -/
def powAdd (T : C ⥤ C) (b : ℕ) (X : C) :
    ∀ a, (pow T (b + a)).obj X ≅ (pow T a).obj ((pow T b).obj X)
  | 0 => Iso.refl _
  | a + 1 => T.mapIso (powAdd T b X a)

/-- The product of `x : T^a L ⟶ L` and `y : T^b L ⟶ L`. -/
def antiMul (T : C ⥤ C) {L : C} {a b : ℕ} (x : (pow T a).obj L ⟶ L) (y : (pow T b).obj L ⟶ L) :
    (pow T (b + a)).obj L ⟶ L :=
  (powAdd T b L a).hom ≫ (pow T a).map y ≫ x

/-- The product of `x : L ⟶ T^a L` and `y : L ⟶ T^b L`. -/
def canMul (T : C ⥤ C) {L : C} {a b : ℕ} (x : L ⟶ (pow T a).obj L) (y : L ⟶ (pow T b).obj L) :
    L ⟶ (pow T (b + a)).obj L :=
  x ≫ (pow T a).map y ≫ (powAdd T b L a).inv

end

theorem main :
    ∀ {k : Type*} [Field k] {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
      [Linear k C] [Linear k D] [HasShift C ℤ] [HasShift D ℤ] (s : Serre k C) (t : Serre k D)
      (F : C ⥤ D) [F.IsEquivalence] [F.Additive] [F.Linear k] [F.CommShift ℤ],
      -- an equivalence commutes with the Serre functors
      Nonempty (s.S ⋙ F ≅ F ⋙ t.S) ∧
      ∀ (n : ℤ) (L : C),
        -- it induces an isomorphism of anticanonical rings, computed at `L` and at `F L`
        (∃ φ : ∀ m, ((pow (s.twist n) m).obj L ⟶ L) ≃ₗ[k]
            ((pow (t.twist n) m).obj (F.obj L) ⟶ F.obj L),
          φ 0 (𝟙 L) = 𝟙 (F.obj L) ∧
          ∀ a b x y, φ (b + a) (antiMul (s.twist n) x y) = antiMul (t.twist n) (φ a x) (φ b y)) ∧
        -- and an isomorphism of canonical rings
        (∃ φ : ∀ m, (L ⟶ (pow (s.twist n) m).obj L) ≃ₗ[k]
            (F.obj L ⟶ (pow (t.twist n) m).obj (F.obj L)),
          φ 0 (𝟙 L) = 𝟙 (F.obj L) ∧
          ∀ a b x y, φ (b + a) (canMul (s.twist n) x y) = canMul (t.twist n) (φ a x) (φ b y)) := by
  sorry

end OMA.S_mo_284023
