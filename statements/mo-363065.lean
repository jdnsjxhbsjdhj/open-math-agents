import Mathlib

/-!
# The Nijenhuis tensor as the source of the holomorphic volume form

Source: https://mathoverflow.net/questions/363065
Credit: @Kay0k1

Question 2 of the post asks about the statement that NS-2 branes are a source for the lack of integrability of the complex structure in the
B-model: is such a brane charged under the Nijenhuis tensor, for instance as a three dimensional place where the integral of the
pulled back Nijenhuis tensor is not zero?

The theorem gives the exact local relation between the Nijenhuis tensor `N` of an almost complex structure `J` and a form `Ω` of type `(3,0)`,
on an open subset `U` of a real vector space `E` (a chart).  `Ω` has values in `ℂ` and `Ω (J a, b, c) = i Ω (a, b, c)`.

`N J x a b` is the Nijenhuis tensor `[X, Y] + J [J X, Y] + J [X, J Y] - [J X, J Y]` at `x` for the constant fields `X = a`, `Y = b`.
`dbar Ω J x a b u v` is the value of the complex multilinear extension of `dΩ` on `a + i J a`, `b + i J b`, `u`, `v`.  The first two
vectors have type `(0,1)`, so this is the part of `dΩ` with two antiholomorphic indices.

(1) That part of `dΩ` is `- Ω (N (a, b), u, v)`.
(2) If `Ω` is nondegenerate at `x`, then `N = 0` at `x` if and only if that part of `dΩ` vanishes at `x`.
(3) So if `dΩ = 0` on `U`, then `N = 0` on `U`; a point where `N` is not zero is a point where `dΩ` is not zero.
(4) `N` is an alternating 2-form with values in tangent vectors, and it is of type `(0,2)`: `N (J a, b) = - J N (a, b)`.
    So `N` itself is not a 3-form that can be integrated on a three dimensional submanifold.  The scalar form that it determines with `Ω` is the
    4-form in (1).
-/

namespace OMA.S_mo_363065

open VectorField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Nijenhuis tensor at `x`, computed with constant vector fields. -/
noncomputable def N (J : E → E →L[ℝ] E) (x a b : E) : E :=
  lieBracket ℝ (fun _ => a) (fun _ => b) x + J x (lieBracket ℝ (fun y => J y a) (fun _ => b) x) +
    J x (lieBracket ℝ (fun _ => a) (fun y => J y b) x) - lieBracket ℝ (fun y => J y a) (fun y => J y b) x

/-- The part of `dΩ` with two antiholomorphic indices. -/
noncomputable def dbar (Ω : E → E [⋀^Fin 3]→L[ℝ] ℂ) (J : E → E →L[ℝ] E) (x a b u v : E) : ℂ :=
  extDeriv Ω x ![a, b, u, v] + Complex.I * extDeriv Ω x ![J x a, b, u, v] +
    Complex.I * extDeriv Ω x ![a, J x b, u, v] - extDeriv Ω x ![J x a, J x b, u, v]

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E) (J : E → E →L[ℝ] E)
      (Ω : E → E [⋀^Fin 3]→L[ℝ] ℂ), IsOpen U → DifferentiableOn ℝ J U → DifferentiableOn ℝ Ω U →
      (∀ x ∈ U, ∀ a, J x (J x a) = -a) →
      (∀ x ∈ U, ∀ a b c, Ω x ![J x a, b, c] = Complex.I * Ω x ![a, b, c]) →
      -- (1)
      (∀ x ∈ U, ∀ a b u v, dbar Ω J x a b u v = -Ω x ![N J x a b, u, v]) ∧
      -- (2)
      (∀ x ∈ U, (∀ a, (∀ u v, Ω x ![a, u, v] = 0) → a = 0) →
        ((∀ a b, N J x a b = 0) ↔ ∀ a b u v, dbar Ω J x a b u v = 0)) ∧
      -- (3)
      ((∀ x ∈ U, ∀ a, (∀ u v, Ω x ![a, u, v] = 0) → a = 0) → (∀ x ∈ U, extDeriv Ω x = 0) →
        ∀ x ∈ U, ∀ a b, N J x a b = 0) ∧
      -- (4)
      (∀ x ∈ U, ∀ a b, N J x b a = -N J x a b ∧ N J x (J x a) b = -J x (N J x a b)) := by
  sorry

end OMA.S_mo_363065
