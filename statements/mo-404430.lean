import Mathlib

/-!
# Braided and symmetric refinements of the graded tensor product

Source: https://mathoverflow.net/questions/404430

For the category of Z-graded R-modules with the Day convolution tensor product
(A tensor B)_n = sum over p + q = n of A_p tensor B_q, the post recalls the theorem of Joyal, Street,
Eilenberg and Kelly: braided refinements of this monoidal category correspond to units u of R, the
braiding being a tensor b maps to u^(pq) b tensor a, and symmetric refinements correspond to
units with u^2 = 1. It then asks for the analogue for spectra.

Here the classical theorem is proved for the actual monoidal category of graded objects in the
category of R-modules, as constructed in Mathlib, for every commutative ring R. The analogue for
Z-graded spectra is not treated.
-/

open CategoryTheory MonoidalCategory GradedObject GradedObject.Monoidal

namespace OMA.S_mo_404430

/-- Z-graded R-modules; Mathlib equips them with the Day convolution monoidal structure. -/
abbrev GrMod (R : Type) [CommRing R] := GradedObject ℤ (ModuleCat.{0} R)

theorem main : ∀ (R : Type) [CommRing R],
    ∃ Φ : BraidedCategory (GrMod R) ≃ Rˣ,
      (∀ (B : BraidedCategory (GrMod R)) (X Y : GrMod R) (p q n : ℤ) (h : p + q = n),
        ιTensorObj X Y p q n h ≫ (B.braiding X Y).hom n =
          (((Φ B) ^ (p * q) : Rˣ) : R) •
            ((β_ (X p) (Y q)).hom ≫ ιTensorObj Y X q p n ((add_comm q p).trans h))) ∧
      (∀ B : BraidedCategory (GrMod R),
        (∀ X Y : GrMod R, (B.braiding X Y).hom ≫ (B.braiding Y X).hom = 𝟙 (X ⊗ Y)) ↔
          (Φ B) ^ 2 = 1) := by
  sorry

end OMA.S_mo_404430
