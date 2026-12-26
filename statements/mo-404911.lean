import Mathlib

/-!
# Holomorphic leaves and smooth holonomy do not make a foliation holomorphic

Source: https://mathoverflow.net/questions/404911
Credit: @Kay0k1

The post asks whether the usual definitions of a holomorphic foliation (tangent holomorphic
vector field, holomorphic foliation charts, immersed leaves with uniformly regular holonomy)
are equivalent. In the reading where the third definition asks for complex leaves and smooth
holonomy, it is strictly weaker than the chart definition.

On D = {(z, w) : |z| < 1} take the complex lines w = a + z * conj a, one for every a in ℂ.
`leafMap (z, a)` is the point of the leaf a over z. The theorem says:

1. leafMap is a bijection of D onto D, real smooth with real smooth inverse, so it is a smooth
   foliation chart whose plaques are z ↦ leafMap (z, a);
2. every leaf is holomorphic in z;
3. holonomy a ↦ a + z1 * conj a between the transversals z = 0 and z = z1 is real smooth,
   and for z1 ≠ 0 it is not complex differentiable at any point;
4. a holomorphic function on an open subset U of D whose derivative vanishes in the leaf
   direction (1, conj a) has zero derivative at every point of U. Hence there is no local
   holomorphic first integral, and so no holomorphic foliation chart anywhere.
-/

namespace OMA.S_mo_404911

open ComplexConjugate

def D : Set (ℂ × ℂ) := {p | ‖p.1‖ < 1}

/-- The point over z = p.1 of the leaf with parameter a = p.2. -/
noncomputable def leafMap (p : ℂ × ℂ) : ℂ × ℂ := (p.1, p.2 + p.1 * conj p.2)

/-- The parameter of the leaf through p. -/
noncomputable def leafParam (p : ℂ × ℂ) : ℂ :=
  (p.2 - p.1 * conj p.2) / (1 - p.1 * conj p.1)

noncomputable def chartInv (p : ℂ × ℂ) : ℂ × ℂ := (p.1, leafParam p)

theorem main :
    (Set.BijOn leafMap D D ∧ Set.InvOn chartInv leafMap D D ∧
      ContDiff ℝ (⊤ : ℕ∞) leafMap ∧ ContDiffOn ℝ (⊤ : ℕ∞) chartInv D) ∧
    (∀ a : ℂ, Differentiable ℂ (fun z => (leafMap (z, a)).2)) ∧
    (∀ z1 : ℂ, ContDiff ℝ (⊤ : ℕ∞) (fun a => (leafMap (z1, a)).2) ∧
      (z1 ≠ 0 → ∀ a : ℂ, ¬ DifferentiableAt ℂ (fun b => (leafMap (z1, b)).2) a)) ∧
    (∀ U : Set (ℂ × ℂ), IsOpen U → U ⊆ D → ∀ f : ℂ × ℂ → ℂ, DifferentiableOn ℂ f U →
      (∀ p ∈ U, fderiv ℂ f p (1, conj (leafParam p)) = 0) →
      ∀ p ∈ U, fderiv ℂ f p = 0) := by
  sorry

end OMA.S_mo_404911
