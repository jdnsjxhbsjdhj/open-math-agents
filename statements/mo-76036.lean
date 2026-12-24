import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The product of p over all permutations of the eigenvalues, case n = 2

Source: https://mathoverflow.net/questions/76036
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

For an `n × n` matrix `(x_ij)` put `p(T_1,...,T_n) = det (x_ij - δ_ij T_i)` and let `λ_1,...,λ_n` be
the eigenvalues with algebraic multiplicity. The question asks for a nice formula for
`∏_{σ ∈ S_n} p(λ_σ(1),...,λ_σ(n))`, and states that for `n = 2` it equals `x_12 x_21 Δ`, where
`Δ = (λ_1 - λ_2)^2` is the discriminant of the characteristic polynomial.

Formalization notes:
* Only the stated case `n = 2` is formalized, over `ℂ` (0-indexed: `x_12 = M 0 1`, `x_21 = M 1 0`).
  The eigenvalues are given by `M.charpoly = (X - λ_1)(X - λ_2)`.
* The case `n = 1` (the product vanishes identically) and the general-`n` question are NOT formalized.
-/

namespace OMA.S_mo_76036

open Polynomial

namespace Orbit

variable {n : ℕ} {R : Type*} [CommRing R]

noncomputable def detPoly (M : Matrix (Fin n) (Fin n) R) : MvPolynomial (Fin n) R :=
  (M.map MvPolynomial.C - Matrix.diagonal MvPolynomial.X).det

noncomputable def orbit (p : MvPolynomial (Fin n) R) :=
  ∏ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ p

/-- Elementary symmetric data read directly from the characteristic polynomial. -/
noncomputable def data (M : Matrix (Fin n) (Fin n) R) (i : Fin n) : R :=
  (-1 : R) ^ (i.val + 1) * M.charpoly.coeff (n - (i.val + 1))

end Orbit

theorem main : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (l : Fin 2 → ℂ),
    M.charpoly = (X - C (l 0)) * (X - C (l 1)) →
    ∏ σ : Equiv.Perm (Fin 2), (M - Matrix.diagonal (fun i => l (σ i))).det =
      M 0 1 * M 1 0 * (l 0 - l 1) ^ 2 := by sorry

end OMA.S_mo_76036

