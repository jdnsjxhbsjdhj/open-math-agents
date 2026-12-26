import Mathlib

/-!
# Invariant regular functions on the symmetric space of SL_n are constant

Source: https://mathoverflow.net/questions/412607

Model case G = SL_n over Q (n arbitrary, so non-Hermitian groups such as SL_3 are included),
K = SO(n), and Gamma any finite index subgroup of SL_n(Z) (every arithmetic subgroup of
SL_n(Q) contained in SL_n(Z), in particular every congruence subgroup).

The symmetric space G(R)/K is realised as the real semialgebraic set of positive definite
symmetric matrices S (of determinant one), with g acting by S |-> g S g^T; this is the
natural real algebraic model of G(R)/K. A regular function is a real polynomial F in the
n^2 matrix entries. The theorem proves a polynomial Borel density statement: if F is
invariant under Gamma on the positive definite cone, then F is invariant under all of
SL_n(R) there, and in particular F is constant on the symmetric space
X = { g g^T : det g = 1 }.

Consequently the ring of Gamma-invariant regular functions on the algebraic model of
G(R)/K is reduced to constants, so the quotient Gamma \ X does not inherit a real algebraic
structure from the ambient algebraic structure of G(R)/K by invariant theory.
-/

namespace OMA.S_mo_412607

/-- Value of a polynomial in the matrix entries at a real matrix. -/
noncomputable def entryEval {n : ℕ} (F : MvPolynomial (Fin n × Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  MvPolynomial.eval (fun p => S p.1 p.2) F

/-- Congruence action of an element of SL_n(Z) on real matrices: S |-> g S g^T. -/
def intAct {n : ℕ} (γ : Matrix.SpecialLinearGroup (Fin n) ℤ)
    (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((γ : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) * S *
    ((γ : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)).transpose

theorem main : ∀ (n : ℕ) (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℤ))
    (F : MvPolynomial (Fin n × Fin n) ℝ),
    Γ.FiniteIndex →
    (∀ γ ∈ Γ, ∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosDef →
      entryEval F (intAct γ S) = entryEval F S) →
    (∀ g : Matrix (Fin n) (Fin n) ℝ, g.det = 1 → ∀ S : Matrix (Fin n) (Fin n) ℝ, S.PosDef →
      entryEval F (g * S * g.transpose) = entryEval F S) ∧
    (∀ g : Matrix (Fin n) (Fin n) ℝ, g.det = 1 →
      entryEval F (g * g.transpose) = entryEval F 1) := by
  sorry

end OMA.S_mo_412607
