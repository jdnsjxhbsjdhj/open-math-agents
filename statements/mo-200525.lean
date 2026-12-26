import Mathlib

/- Source question: a form on a principal G-bundle that restricts to the invariant volume on the fibres is, for circle
bundles, a connection form whose differential is the pull back of the Euler class. Do higher dimensional examples have
the same topological meaning and generalise the global angular form?

The computation is carried out in the Weil algebra, the universal model of forms built from a connection: the exterior
algebra on the connection 1-forms over the polynomial ring in their differentials, with differential the contraction
sending each connection form to its differential. Every principal bundle with connection receives it.
For G = SU(2) the answer is yes: the volume form corrected by the connection-curvature pairing is a global angular
form, its differential is minus the second Chern form, the sum of the squares of the curvatures.
For the torus of rank two the answer is no: no correction of the fibre volume form has a differential which is basic. -/
namespace OMA.S_mo_200525

open MvPolynomial ExteriorAlgebra

variable (K : Type) [Field K] (r : ℕ)

/-- Polynomials in the differentials of the connection forms. -/
abbrev P := MvPolynomial (Fin r) K

/-- The Weil algebra: exterior algebra in the connection forms over P. -/
abbrev W := ExteriorAlgebra (P K r) (Fin r → P K r)

/-- The connection 1-forms. -/
noncomputable def θ (a : Fin r) : W K r := ι (P K r) (Pi.single a 1)

/-- The differential: the antiderivation sending the connection form θ_a to the variable X_a. -/
noncomputable def d : W K r →ₗ[P K r] W K r :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm (P K r) (Fin r → P K r)))
    (∑ a, (X a : P K r) • (LinearMap.proj a : (Fin r → P K r) →ₗ[P K r] P K r))

/-- Curvature of an su(2) connection, Ω = dθ + θ ∧ θ. -/
noncomputable def Ω (a : Fin 3) : W K 3 := algebraMap (P K 3) (W K 3) (X a) + θ K 3 (a + 1) * θ K 3 (a + 2)

theorem main :
    ∀ (K : Type) [Field K],
      (∀ (r : ℕ) (x : W K r), d K r (d K r x) = 0) ∧
      (∀ a : Fin 3, d K 3 (θ K 3 a) = Ω K a - θ K 3 (a + 1) * θ K 3 (a + 2)) ∧
      d K 3 (θ K 3 0 * θ K 3 1 * θ K 3 2 - ∑ a, θ K 3 a * Ω K a) = -∑ a, Ω K a * Ω K a ∧
      ∑ a, Ω K a * Ω K a ≠ 0 ∧
      (∀ (v : Fin 2 → P K 2) (b c : P K 2),
        d K 2 (θ K 2 0 * θ K 2 1 + ι (P K 2) v + algebraMap (P K 2) (W K 2) b) ≠ algebraMap (P K 2) (W K 2) c) := by
  sorry

end OMA.S_mo_200525
