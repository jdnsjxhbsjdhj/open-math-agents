import Mathlib

/- Linear-algebraic symplectic core of the modular degree map
π ∘ π^∨ : A_f^∨ → A_f for a quotient π : J_0(N) → A_f of a principally
polarized Jacobian. Representing π by an integer matrix P with respect to
standard symplectic bases J_g and J_m, the pullback form P J_g P^T is
skew-symmetric, the composition matrix P J_g P^T J_m^T has the same determinant
as P J_g P^T, for m = g this determinant equals (det P)^2, for m = 1 (elliptic
curves) it equals d^2 where d is the symplectic pairing of the two rows of P,
and for any symplectic normal form with elementary divisors d_i it equals
(∏ d_i)^2. Does not formalize the global algebraic-geometric comparison with
deg(X_0(N) → A_f) for dim A_f > 1. -/
namespace OMA.S_mo_253673

open scoped Matrix

def J (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ :=
  Matrix.fromBlocks 0 1 (-1) 0

def inducedForm {m g : ℕ} (P : Matrix (Fin m ⊕ Fin m) (Fin g ⊕ Fin g) ℤ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ :=
  P * J g * Pᵀ

def compMap {m g : ℕ} (P : Matrix (Fin m ⊕ Fin m) (Fin g ⊕ Fin g) ℤ) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℤ :=
  inducedForm P * (J m)ᵀ

theorem main :
    (∀ (n : ℕ), (J n)ᵀ = -J n ∧ (J n).det = 1) ∧
    (∀ {m g : ℕ} (P : Matrix (Fin m ⊕ Fin m) (Fin g ⊕ Fin g) ℤ),
      (inducedForm P)ᵀ = -inducedForm P ∧ (compMap P).det = (inducedForm P).det) ∧
    (∀ {g : ℕ} (P : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
      (compMap P).det = P.det ^ 2) ∧
    (∀ {g : ℕ} (P : Matrix (Fin 1 ⊕ Fin 1) (Fin g ⊕ Fin g) ℤ),
      (compMap P).det = (inducedForm P (Sum.inl 0) (Sum.inr 0)) ^ 2) ∧
    (∀ (m : ℕ) (d : Fin m → ℤ),
      (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (Matrix.diagonal d)
        (-Matrix.diagonal d) 0).det = (∏ i : Fin m, d i) ^ 2) := by
  sorry

end OMA.S_mo_253673
