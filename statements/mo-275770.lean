import Mathlib

namespace OMA.S_mo_275770

/-- The cube of the class a, for the triple intersection form T on degree two cohomology. -/
def cube {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) (a : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, T i j k * a i * a j * a k

/-- Matrix of multiplication by a from degree two to degree four, read through Poincare
duality as a bilinear form on degree two cohomology. -/
def lefschetzMatrix {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) (a : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∑ k, T i j k * a k

/-- Hard Lefschetz for the class a on a compact oriented six manifold with vanishing first
Betti number: the cube of a is nonzero and multiplication by a is an isomorphism from degree two
to degree four. -/
def HardLefschetz {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) (a : Fin n → ℝ) : Prop :=
  cube T a ≠ 0 ∧ (lefschetzMatrix T a).det ≠ 0

/- Hessian criterion for the hard Lefschetz property of a threefold with second Betti number n
and vanishing first Betti number, for an arbitrary triple intersection form T. Some class has the
hard Lefschetz property exactly when the cubic form is not identically zero and the Hessian
determinant is not identically zero. In rank one with T equal to d minus k cubed (a flop of a
degree k curve on a degree d model) this recovers failure exactly when d equals k cubed, as for
d = 8 and k = 2. Existence of the corresponding Moishezon manifolds is not formalised. -/
theorem main : ∀ (n : ℕ) (T : Fin n → Fin n → Fin n → ℝ),
    (∃ a, HardLefschetz T a) ↔
      (∃ a, cube T a ≠ 0) ∧ (∃ a, (lefschetzMatrix T a).det ≠ 0) := by
  sorry

end OMA.S_mo_275770
