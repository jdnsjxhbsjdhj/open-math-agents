import Mathlib

/- Pluecker coordinates for the full flag variety of GL n, over an arbitrary commutative ring. The i-th family consists of all i by i minors of the first i columns. Two invertible matrices have unit proportional families for every i exactly when they differ by an upper triangular matrix on the right. So the product of Pluecker maps is a monomorphism on points of G mod B. General reductive groups and the closedness of the image are not treated. -/
namespace OMA.S_mo_304036

def pl {R : Type} [CommRing R] {n : ℕ} (g : Matrix (Fin n) (Fin n) R) (i : ℕ) (hi : i ≤ n)
    (I : Fin i → Fin n) : R :=
  (g.submatrix I (Fin.castLE hi)).det

theorem main : ∀ (R : Type) [CommRing R] (n : ℕ) (g h : Matrix (Fin n) (Fin n) R),
    IsUnit g.det → IsUnit h.det →
    ((∀ (i : ℕ) (hi : i ≤ n), ∃ c : Rˣ, ∀ I : Fin i → Fin n, pl g i hi I = (c : R) * pl h i hi I) ↔
      ∃ b : Matrix (Fin n) (Fin n) R, (∀ l j : Fin n, j < l → b l j = 0) ∧ IsUnit b.det ∧ g = h * b) := by
  sorry

end OMA.S_mo_304036
