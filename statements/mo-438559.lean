import Mathlib

/-!
# Morphisms of kernels and natural transformations of Fourier-Mukai functors

Source: https://mathoverflow.net/questions/438559

A morphism P1 to P2 of kernels on X x X induces a natural transformation between the Fourier-Mukai functors. For an
elliptic curve and the kernels O_Delta and O_Delta[2] a nonzero morphism induces the zero transformation from the identity
to [2]. The question asks how this fits with dg functors, where kernels and functors have the same morphisms, and whether
for kernels which are coherent sheaves a nonzero morphism induces a nonzero transformation.

`main` has two parts. (1) In a category with shift where every object is a finite sum of shifts of objects a with
Hom (a, a[m]) = 0 every natural transformation from the identity to [m] is zero. This applies to the bounded derived
category of a smooth projective curve and m = 2, so that every kernel morphism from O_Delta to O_Delta[2] is lost.
(2) For sheaf kernels the answer is yes, given the theorems of Serre. Let `Phi` be a functor from an abelian category of
kernels to functors, L d the powers of an ample line bundle and `h` the zeroth cohomology sheaf. The functors
P to h (Phi P (L d)), that is P to q_* (P tensor p^* L^d), preserve monomorphisms, preserve any given epimorphism for large
d and do not kill a given nonzero sheaf for large d. Under these assumptions a nonzero morphism of kernels induces a
transformation which is nonzero on L d for all large d.
-/

namespace OMA.S_mo_438559

open CategoryTheory CategoryTheory.Limits

/-- The object `X` is a finite sum of shifts of objects satisfying `P` (or a summand of such a sum): the identity of `X`
is a finite sum of morphisms which factor through shifts of objects satisfying `P`. -/
def SumOfShifts {C : Type} [SmallCategory C] [Preadditive C] [HasShift C ℤ] (P : C → Prop) (X : C) : Prop :=
  ∃ (k : ℕ) (a : Fin k → C) (n : Fin k → ℤ) (u : (i : Fin k) → (X ⟶ (a i)⟦n i⟧))
    (v : (i : Fin k) → ((a i)⟦n i⟧ ⟶ X)), (∀ i, P (a i)) ∧ ∑ i, u i ≫ v i = 𝟙 X

/-- The functor `P ↦ h (Phi P (L d))` on kernels. -/
def twisted {K S T D : Type} [SmallCategory K] [SmallCategory S] [SmallCategory T] [SmallCategory D]
    (Phi : K ⥤ (S ⥤ T)) (h : T ⥤ D) (L : ℕ → S) (d : ℕ) : K ⥤ D :=
  Phi ⋙ (evaluation S T).obj (L d) ⋙ h

theorem main :
    (∀ (C : Type) [SmallCategory C] [Preadditive C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
      (P : C → Prop) (m : ℤ), (∀ a, P a → ∀ f : a ⟶ a⟦m⟧, f = 0) → (∀ X : C, SumOfShifts P X) →
      ∀ (t : 𝟭 C ⟶ shiftFunctor C m) (X : C), t.app X = 0) ∧
    (∀ (K S T D : Type) [SmallCategory K] [SmallCategory S] [SmallCategory T] [SmallCategory D]
      [Abelian K] [Abelian D] [Preadditive T] (Phi : K ⥤ (S ⥤ T)) (h : T ⥤ D) (L : ℕ → S)
      [h.PreservesZeroMorphisms],
      (∀ (d : ℕ) (P Q : K) (f : P ⟶ Q), Mono f → Mono ((twisted Phi h L d).map f)) →
      (∀ (P Q : K) (f : P ⟶ Q), Epi f → ∃ d0, ∀ d, d0 ≤ d → Epi ((twisted Phi h L d).map f)) →
      (∀ P : K, ¬ IsZero P → ∃ d0, ∀ d, d0 ≤ d → ¬ IsZero ((twisted Phi h L d).obj P)) →
      ∀ (P1 P2 : K) (f : P1 ⟶ P2), f ≠ 0 → ∃ d0, ∀ d, d0 ≤ d → (Phi.map f).app (L d) ≠ 0) := by
  sorry

end OMA.S_mo_438559
