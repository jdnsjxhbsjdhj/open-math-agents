import Mathlib

/-!
# Algebraic Function Field Representation via a Primitive Element

Source: https://mathoverflow.net/questions/70459 (question body asking
whether a compact Riemann surface arises as the algebraic function defined by
an irreducible monic polynomial `P(T) ∈ ℳ(ℙ¹)[T]`).

As the exact algebraic core (once a primitive element `α` of `ℳ(X) / ℳ(ℙ¹)`
is given): for any finite field extension `L / K` and any primitive element
`α : L` (satisfying `Algebra.adjoin K {α} = ⊤`), its minimal polynomial
`P := minpoly K α : Polynomial K` satisfies:
1. `P` is monic and irreducible.
2. `Polynomial.aeval α P = 0`.
3. `P.natDegree = Module.finrank K L`.
4. `K[X] ⧸ (P)` is `K`-algebra isomorphic to `L`.

What is not formalized: the Riemann existence theorem constructing the
meromorphic function field `ℳ(X)` and realizing `X` as a branched cover of
`ℙ¹`.

Credit: @yhay81
-/

namespace OMA.S_mo_70459

theorem main : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (α : L), Algebra.adjoin K ({α} : Set L) = ⊤ → let P := minpoly K α; P.Monic ∧ Irreducible P ∧ Polynomial.aeval α P = 0 ∧ P.natDegree = Module.finrank K L ∧ Nonempty ((Polynomial K ⧸ Ideal.span {P}) ≃ₐ[K] L) := by sorry

end OMA.S_mo_70459
