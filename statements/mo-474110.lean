import Mathlib

/-!
# A Bondal-Orlov theorem for noncommutative projective schemes, given the image of one ample object

Source: https://mathoverflow.net/questions/474110

The post asks whether an equivalence D^b(qgr A) = D^b(qgr B) implies qgr A = qgr B when both noncommutative projective
schemes (Artin-Zhang) are smooth with ample or anti-ample canonical sheaf. In the proof of Bondal and Orlov one first shows
that the equivalence sends a line bundle to a line bundle up to a shift, and then recovers the variety from the canonical
bimodule. We prove that the second part works without commutativity.

Setting. C and D are triangulated categories (with the octahedral axiom), linear over a field k, with Serre functors and with bounded t-structures;
the hearts play the role of qgr A and qgr B. The canonical functor is omega = S[-n]. An object E is ample for a
functor U when, as for the twists O(-a) of the structure sheaf: all U^a E lie in the heart; for each M in the heart,
Ext^i(U^a E, M) = 0 for all i > 0 and all large a; and each nonzero M in the heart has nonzero maps from U^a E for
arbitrarily large a. For anti-ample canonical sheaf one takes U = omega, for ample canonical sheaf U = omega^(-1).

We prove:

1. every k-linear equivalence commutes with the Serre functors, up to an isomorphism of functors;
2. let F : C -> D be a k-linear exact equivalence (only its compatibility with shifts is used). If F(E) is isomorphic to a
   shift E'[s], where E is ample for C and E' is ample for D, both for omega or both for omega^(-1), then
   (a) the dimensions n which occur in omega are equal, if the heart of C is not zero;
   (b) F[-s] maps the heart of C onto the heart of D, so the two hearts are equivalent.

So the claim in the post holds as soon as the equivalence takes one ample object to a shift of an ample object.
In the commutative case this is what Bondal and Orlov deduce from the classification of point objects. Whether it is
automatic for all noncommutative projective schemes is not decided here.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated

universe w v₁ v₂ u₁ u₂

namespace OMA.S_mo_474110

/-- A Serre functor on a k-linear category, given by its traces Hom(X, S X) -> k: the pairing
Hom(X, Y) x Hom(Y, S X) -> k, (h, f) -> tr (h f), identifies Hom(Y, S X) with the dual space of Hom(X, Y). -/
structure SerreFunctor (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] where
  S : C ⥤ C
  tr : ∀ X : C, (X ⟶ S.obj X) →ₗ[k] k
  tr_comm : ∀ {X Y : C} (u : X ⟶ Y) (f : Y ⟶ S.obj X), tr X (u ≫ f) = tr Y (f ≫ S.map u)
  perfect : ∀ X Y : C,
    Function.Bijective (fun f : Y ⟶ S.obj X => (tr X ∘ₗ Linear.rightComp k X f : (X ⟶ Y) →ₗ[k] k))

/-- The canonical functor omega = S[-n]. -/
noncomputable def SerreFunctor.canonical {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [Linear k C] [HasShift C ℤ] (𝒮 : SerreFunctor k C) (n : ℤ) : C ⥤ C := 𝒮.S ⋙ shiftFunctor C (-n)

/-- The twist U^a E. -/
def twist {C : Type u₁} [Category.{v₁} C] (U : C ⥤ C) (E : C) : ℕ → C
  | 0 => E
  | a + 1 => U.obj (twist U E a)

section

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- E is ample for U: the twists U^a E behave like the sheaves O(-a). A map from (U^a E)[j] to M is an element of
Ext^(-j)(U^a E, M). -/
structure IsAmple (t : TStructure C) (U : C ⥤ C) (E : C) : Prop where
  mem_heart : ∀ a, t.heart (twist U E a)
  vanishing : ∀ M, t.heart M → ∃ a₀, ∀ a ≥ a₀, ∀ j : ℤ, j < 0 → ∀ f : (twist U E a)⟦j⟧ ⟶ M, f = 0
  detecting : ∀ M, t.heart M → ¬ IsZero M → ∀ a₀, ∃ a ≥ a₀, ∃ f : twist U E a ⟶ M, f ≠ 0

end

theorem main :
    ∀ (k : Type w) [Field k]
      (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [HasZeroObject C] [HasShift C ℤ]
      [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k] [Pretriangulated C] [IsTriangulated C]
      (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [HasZeroObject D] [HasShift D ℤ]
      [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D n).Linear k] [Pretriangulated D] [IsTriangulated D]
      (𝒮 : SerreFunctor k C) (𝒮' : SerreFunctor k D) (F : C ⥤ D) [F.IsEquivalence] [F.Additive] [F.Linear k],
      Nonempty (𝒮.S ⋙ F ≅ F ⋙ 𝒮'.S) ∧
      ∀ [F.CommShift ℤ] (t : TStructure C) (t' : TStructure D), (∀ M, t.bounded M) → (∀ N, t'.bounded N) →
        ∀ (n n' : ℤ) (U : C ≌ C) (U' : D ≌ D),
          (Nonempty (U.functor ≅ 𝒮.canonical n) ∧ Nonempty (U'.functor ≅ 𝒮'.canonical n')) ∨
            (Nonempty (U.inverse ≅ 𝒮.canonical n) ∧ Nonempty (U'.inverse ≅ 𝒮'.canonical n')) →
          ∀ (E : C) (E' : D), IsAmple t U.functor E → IsAmple t' U'.functor E' →
            ∀ s : ℤ, Nonempty (F.obj E ≅ E'⟦s⟧) → (∃ M, t.heart M ∧ ¬ IsZero M) →
              n = n' ∧ (∀ M : C, t.heart M ↔ t'.heart ((F.obj M)⟦-s⟧)) ∧
                Nonempty (t.heart.FullSubcategory ≌ t'.heart.FullSubcategory) := by
  sorry

end OMA.S_mo_474110
