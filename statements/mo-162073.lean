import Mathlib

/-!
# Atiyah–Bott–Shapiro Restriction Map `Cl(Q) → Cl(Q ⊕ x²)`

Source: https://mathoverflow.net/questions/162073 (question body recalling the
Atiyah–Bott–Shapiro restriction map `M(V ⊕ 1) → M(V)` induced by the inclusion
`V → V ⊕ 1`, `v ↦ (v, 0)`).

For any commutative ring `R`, `R`-module `V`, and quadratic form
`Q : QuadraticForm R V`, let `Q' := QuadraticMap.prod Q (QuadraticMap.sq (R := R) (A := R))`
be the orthogonal direct sum quadratic form on `V × R` sending `(v, t) ↦ Q v + t²`.
This statement proves:
1. The inclusion `v ↦ (v, 0)` is a quadratic-form isometry `Q →qᵢ Q'`, inducing
   an `R`-algebra homomorphism `φ := CliffordAlgebra.map incl : CliffordAlgebra Q →ₐ[R] CliffordAlgebra Q'`.
2. The unit basis vector `e₀ := CliffordAlgebra.ι Q' (0, 1)` satisfies
   `e₀ * e₀ = 1`.
3. `e₀` anticommutes with every image generator:
   `e₀ * φ (CliffordAlgebra.ι Q v) + φ (CliffordAlgebra.ι Q v) * e₀ = 0`.
4. `φ (ι Q v) * φ (ι Q v) = algebraMap R _ (Q v)`.

What is not formalized: topological `K`-theory of Thom spaces, `ℤ/2`-graded
Clifford module bundle group completions `M(V)`, or the complex-quadratic ABS
map.

Credit: @yhay81
-/

namespace OMA.S_mo_162073

theorem main : ∀ (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] (Q : QuadraticForm R V), let Q' : QuadraticForm R (V × R) := QuadraticMap.prod Q (QuadraticMap.sq (R := R) (A := R)); ∃ (incl : Q →qᵢ Q'), (∀ v : V, incl v = (v, 0)) ∧ let φ := CliffordAlgebra.map incl; let e₀ := CliffordAlgebra.ι Q' (0, 1); e₀ * e₀ = 1 ∧ (∀ v : V, e₀ * φ (CliffordAlgebra.ι Q v) + φ (CliffordAlgebra.ι Q v) * e₀ = 0) ∧ (∀ v : V, φ (CliffordAlgebra.ι Q v) * φ (CliffordAlgebra.ι Q v) = algebraMap R (CliffordAlgebra Q') (Q v)) := by sorry

end OMA.S_mo_162073
