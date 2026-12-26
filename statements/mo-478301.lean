import Mathlib

/-!
# The radial part of the local calculation behind the Cheeger-Goresky-MacPherson conjecture

Source: https://mathoverflow.net/questions/478301
Credit: @Kay0k1

The conjecture says that the L^2 cohomology of the regular part of a singular projective variety is dual to its intersection
homology.  The reason to expect it is a local calculation of Cheeger for metric cones: near a cone point the L^2 cohomology is the
cohomology of the link in low degrees, and 0 in the other degrees, exactly as for intersection cohomology with middle perversity.
main proves the radial part of this calculation.

Let the cone 0 < r < 1 have the metric dr^2 + r^2 g over a compact link L of real dimension 2m - 1.  This is the metric model of an
isolated singularity of complex dimension m.  Let V be the space of harmonic forms of degree i on L; it is the cohomology of L in degree i.
Forms on the cone of type f(r), and of type dr ∧ g(r), with values in V have the square norm given by the integral of |f(r)|^2 r^(2m - 1 - 2i).
The differential maps f to dr ∧ f'.  The function f is smooth on 0 < r < 1.
1. A closed form of degree i of this type with finite norm is constant, and it is 0 if i ≥ m.
2. If i < m each constant form has finite norm.
   So the L^2 cohomology of this complex in degree i is V for i < m and 0 for i ≥ m.  This is the truncation in the definition of the
   intersection complex of middle perversity.
3. Each form dr ∧ g(r) of finite norm is the differential of a form f(r) of finite norm.  So nothing else contributes.
-/

namespace OMA.S_mo_478301

open MeasureTheory Set

/-- Finite L^2 norm on the cone over a link of dimension 2 m - 1, for forms which come from forms of degree i on the link. -/
def FiniteNorm {V : Type} [NormedAddCommGroup V] (m i : ℕ) (f : ℝ → V) : Prop :=
  IntegrableOn (fun r => ‖f r‖ ^ 2 * r ^ (2 * (m : ℤ) - 1 - 2 * (i : ℤ))) (Ioo 0 1)

theorem main :
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (m i : ℕ),
      (∀ f : ℝ → V, ContDiffOn ℝ (⊤ : ℕ∞) f (Ioo 0 1) → (∀ r ∈ Ioo (0 : ℝ) 1, deriv f r = 0) → FiniteNorm m i f →
        ∃ v : V, (∀ r ∈ Ioo (0 : ℝ) 1, f r = v) ∧ (m ≤ i → v = 0)) ∧
      (i < m → ∀ v : V, FiniteNorm m i (fun _ => v)) ∧
      (∀ g : ℝ → V, ContDiffOn ℝ (⊤ : ℕ∞) g (Ioo 0 1) → FiniteNorm m i g →
        ∃ f : ℝ → V, ContDiffOn ℝ (⊤ : ℕ∞) f (Ioo 0 1) ∧ FiniteNorm m i f ∧
          ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g r) r) := by
  sorry

end OMA.S_mo_478301
