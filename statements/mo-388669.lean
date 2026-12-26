import Mathlib

namespace OMA.S_mo_388669

-- In an increasing tower of subrings, solvability in the union for any finite list of fixed polynomial equations stabilizes at a common finite stage. Coefficients and evaluations use a common ambient ring. This gives no effective stopping bound or decision procedure.
def solvable {R : Type} [CommRing R] {n : ℕ} (S : Set R)
    (p : MvPolynomial (Fin n) R) : Prop :=
  ∃ x : Fin n → R, (∀ i, x i ∈ S) ∧ MvPolynomial.eval x p = 0

theorem main : ∀ (R : Type) [CommRing R] (n k : ℕ) (A : ℕ → Subring R),
    Monotone A → ∀ p : Fin k → MvPolynomial (Fin n) R,
    ∃ N : ℕ, ∀ m ≥ N, ∀ j,
      solvable (⋃ l, (A l : Set R)) (p j) ↔ solvable (A m : Set R) (p j) := by sorry

end OMA.S_mo_388669
