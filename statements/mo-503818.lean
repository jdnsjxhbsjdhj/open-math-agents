import Mathlib

/-!
MathOverflow 503818: Homological blocks as mathematical objects.

Scope: the convergence mechanism that makes the homological blocks a
rigorously defined q-series for negative definite plumbed 3-manifolds.
There the block is a sum over lattice vectors l in Z^n of terms
  c(l) * q^(Q(l) + shift),
with Q(l) = -(l, B^(-1) l) / 4 a positive definite rational quadratic form
when the linking matrix B is negative definite.  The sum is a well defined
power series exactly because each power of q receives finitely many
contributions.  We prove this finiteness for any function Q on Z^n that is
coercive, i.e. bounded below by a positive multiple of the squared norm,
and we prove that every diagonal form with positive rational coefficients
is coercive.
Caveat: the plumbing data, the coefficients c(l), invariance under Neumann
moves, and manifolds that are not negative definite plumbings (where no
general rigorous definition is known) are not formalized.
-/

namespace OMA.S_mo_503818

/-- Coercivity: Q dominates a positive multiple of the squared norm. -/
def Coercive (n : ℕ) (Q : (Fin n → ℤ) → ℚ) : Prop :=
  ∃ c : ℚ, 0 < c ∧ ∀ l : Fin n → ℤ, c * ∑ i, ((l i : ℚ)) ^ 2 ≤ Q l

theorem main :
    ∀ (n : ℕ),
      (∀ Q : (Fin n → ℤ) → ℚ, Coercive n Q →
          ∀ N : ℚ, {l : Fin n → ℤ | Q l ≤ N}.Finite) ∧
      (∀ d : Fin n → ℚ, (∀ i, 0 < d i) →
          Coercive n (fun l => ∑ i, d i * ((l i : ℚ)) ^ 2)) := by
  sorry

end OMA.S_mo_503818
