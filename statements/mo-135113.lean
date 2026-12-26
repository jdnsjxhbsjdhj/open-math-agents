import Mathlib

/-!
# A compact complex and symplectic threefold with trivial canonical bundle and no Kähler structure

Source: https://mathoverflow.net/questions/135113

The post asks whether there are complex or symplectic manifolds with trivial canonical bundle and no compatible Kähler
structure. The statement gives an explicit one, X = C³ / Γ, the product of a primary Kodaira surface and an elliptic
curve. The group Γ = Z[i]³ (as a set) acts by (w_0 + a, w_1 + conj(a) w_0 + b, w_2 + c).

* Γ is a group of maps, acts freely and properly discontinuously with a compact set of representatives, so X is a
  compact manifold.
* The action is holomorphic with Jacobian determinant one, so X is a complex threefold and dw_0 dw_1 dw_2 descends to a
  nowhere zero holomorphic volume form.
* X has a symplectic form.
* X has no symplectic form that is positive on complex lines, in particular no Kähler form.

Differential forms on X are the Γ-invariant smooth forms on C³.
-/

namespace OMA.S_mo_135113

abbrev E := Fin 3 → ℂ

abbrev Gam := GaussianInt × GaussianInt × GaussianInt

noncomputable def act (g : Gam) (p : E) : E :=
  ![p 0 + g.1.toComplex, p 1 + starRingEnd ℂ g.1.toComplex * p 0 + g.2.1.toComplex, p 2 + g.2.2.toComplex]

/-- Smooth closed 2-forms on `C³ / Γ`. -/
def ClosedForm (ω : E → E [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ω ∧ extDeriv ω = 0 ∧
    ∀ g p, (ω (act g p)).compContinuousLinearMap (fderiv ℝ (act g) p) = ω p

theorem main :
    ((∀ p, act 0 p = p) ∧ (∀ g h, ∃ k, ∀ p, act g (act h p) = act k p) ∧ (∀ g, ∃ h, ∀ p, act h (act g p) = p)) ∧
    (∀ g p, act g p = p → g = 0) ∧
    (∀ K : Set E, IsCompact K → {g | (act g '' K ∩ K).Nonempty}.Finite) ∧
    (∃ K : Set E, IsCompact K ∧ ∀ p, ∃ g, act g p ∈ K) ∧
    (∀ g, Differentiable ℂ (act g) ∧ ∀ p, (fderiv ℂ (act g) p).det = 1) ∧
    (∃ ω, ClosedForm ω ∧ ∀ p v, (∀ w, ω p ![v, w] = 0) → v = 0) ∧
    ¬ ∃ ω, ClosedForm ω ∧ ∀ p v, v ≠ 0 → 0 < ω p ![v, Complex.I • v] := by
  sorry

end OMA.S_mo_135113
