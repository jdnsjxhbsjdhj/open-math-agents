import Mathlib

/- K zero obstruction for representations of the based loop group of the circle, namely finite dimensional representations of the integers over a field. The characteristic polynomial is multiplicative on extensions, so it is an additive invariant of this category. It is not determined by rank and determinant, the data predicted by degree zero cohomology of the circle with values in the K theory spectrum of the field. Distinct multisets of rank one characters have distinct invariants. No spectra, DG categories, negative K theory or universal property are formalized. -/
namespace OMA.S_mo_226723

open Polynomial

theorem main : ∀ (F : Type) [Field F],
    (∀ (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
      (A : Matrix m m F) (B : Matrix m n F) (D : Matrix n n F),
      (Matrix.fromBlocks A B 0 D).charpoly = A.charpoly * D.charpoly) ∧
    (∃ M N : Matrix (Fin 2) (Fin 2) F, M.det = 1 ∧ N.det = 1 ∧ M.charpoly ≠ N.charpoly) ∧
    (¬ ∃ g : F → F[X], ∀ M : Matrix (Fin 2) (Fin 2) F, IsUnit M.det → M.charpoly = g M.det) ∧
    (∀ s t : Multiset Fˣ,
      (s.map fun a : Fˣ => X - C (a : F)).prod = (t.map fun a : Fˣ => X - C (a : F)).prod → s = t) := by
  sorry

end OMA.S_mo_226723
