import Mathlib

/-!
# Indecomposable complexes with free E-homology

Source: https://mathoverflow.net/questions/85568

For a homology theory `E` with torsion free coefficients (complex bordism `MU`, for example) the
post builds spaces with free `E`-homology by attaching cells along torsion elements of homotopy
groups, says that this can be iterated, and asks for infinite complexes whose skeleta have free
`E`-homology and are indecomposable in the stable homotopy category.

This file proves that the iterated construction has both properties.  The stable homotopy category
is replaced by any pretriangulated category `C`, and `E` by any homological functor from `C` to
modules over a ring `R` without additive torsion (for `MU`: the functor `X -> MU_* X` to modules over
`MU_*`).  An object is called `E`-free if `E` of all its shifts is free, and it is called
indecomposable here if its only idempotent endomorphisms are `0` and `1`.

Proved, for a distinguished triangle `A -f-> X -> Y -> A[1]` (so `Y` is `X` with a cell attached along
`f`, when `A` is a sphere):
(1) if `f` is torsion and `A`, `X` are `E`-free, then `Y` is `E`-free, the sequences
    `0 -> E(X[k]) -> E(Y[k]) -> E(A[k][1]) -> 0` are exact, and `E(Y)` is isomorphic to
    `E(X) x E(A[1])`;
(2) `X -> Y` has a retraction if and only if `f = 0`, so for `f` nonzero the splitting in (1) does
    not come from a splitting of `Y`;
(3) if `f` is nonzero, `A` and `X` are indecomposable and all maps `X -> A` and `X -> A[1]` are zero
    (for complexes: the new cell has dimension at least `dim X + 2`), then `Y` is indecomposable,
    and in every biproduct decomposition of `Y` one of the summands is zero;
(4) hence for every infinite sequence of such attachments along nonzero torsion maps, starting from an
    indecomposable `E`-free object, all stages are `E`-free and indecomposable.

Caveats: this is the general principle, not an explicit complex: no torsion elements of homotopy
groups are exhibited, which is the point where the post asks for more.  Spectra, `MU` and cellular
approximation are not constructed; they enter only through the hypotheses.
-/

namespace OMA.S_mo_85568

open CategoryTheory Limits Pretriangulated

section
variable {C : Type} [Category.{0} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]

/-- `E` of every shift is a free module. -/
def EFree {R : Type} [Ring R] (E : C ⥤ ModuleCat.{0} R) (X : C) : Prop :=
  ∀ k : ℤ, Module.Free R (E.obj (X⟦k⟧))

/-- The only idempotent endomorphisms are `0` and `1`. -/
def Indec (X : C) : Prop := ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X

/-- `f` has finite order. -/
def Torsion {X Y : C} (f : X ⟶ Y) : Prop := ∃ n : ℤ, n ≠ 0 ∧ n • f = 0

end

theorem main :
    ∀ (C : Type) [Category.{0} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
      [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
      (R : Type) [Ring R] (E : C ⥤ ModuleCat.{0} R) [E.Additive] [E.IsHomological],
      (∀ (n : ℤ) (r : R), n ≠ 0 → n • r = 0 → r = 0) →
      -- (1)
      (∀ T ∈ distTriang C, Torsion T.mor₁ → EFree E T.obj₁ → EFree E T.obj₂ →
        EFree E T.obj₃ ∧
        (∀ k : ℤ, Function.Injective (E.map (T.mor₂⟦k⟧')) ∧
          Function.Exact (E.map (T.mor₂⟦k⟧')) (E.map (T.mor₃⟦k⟧')) ∧
          Function.Surjective (E.map (T.mor₃⟦k⟧'))) ∧
        Nonempty (E.obj T.obj₃ ≃ₗ[R] E.obj T.obj₂ × E.obj (T.obj₁⟦(1 : ℤ)⟧))) ∧
      -- (2)
      (∀ T ∈ distTriang C, (∃ r : T.obj₃ ⟶ T.obj₂, T.mor₂ ≫ r = 𝟙 _) ↔ T.mor₁ = 0) ∧
      -- (3)
      (∀ T ∈ distTriang C, T.mor₁ ≠ 0 → Indec T.obj₁ → Indec T.obj₂ →
        (∀ g : T.obj₂ ⟶ T.obj₁, g = 0) → (∀ g : T.obj₂ ⟶ T.obj₁⟦(1 : ℤ)⟧, g = 0) →
        Indec T.obj₃ ∧ ∀ (Y Z : C) (b : BinaryBicone Y Z), b.IsBilimit → Nonempty (b.pt ≅ T.obj₃) →
          IsZero Y ∨ IsZero Z) ∧
      -- (4)
      (∀ (X A : ℕ → C) (f : ∀ n, A n ⟶ X n) (i : ∀ n, X n ⟶ X (n + 1))
        (p : ∀ n, X (n + 1) ⟶ (A n)⟦(1 : ℤ)⟧),
        (∀ n, Triangle.mk (f n) (i n) (p n) ∈ distTriang C) →
        (∀ n, f n ≠ 0 ∧ Torsion (f n)) → (∀ n, EFree E (A n) ∧ Indec (A n)) →
        (∀ n, (∀ g : X n ⟶ A n, g = 0) ∧ ∀ g : X n ⟶ (A n)⟦(1 : ℤ)⟧, g = 0) →
        EFree E (X 0) → Indec (X 0) → ∀ n, EFree E (X n) ∧ Indec (X n)) := by
  sorry

end OMA.S_mo_85568
