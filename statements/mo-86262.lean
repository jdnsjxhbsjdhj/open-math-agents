import Mathlib

/-!
# Two point functions from conformal covariance

Source: https://mathoverflow.net/questions/86262

The question asks for a derivation of the law that the two point function of an operator of
scaling dimension D with its conjugate behaves like |x - y| to the power -2D. main gives the
kinematic derivation in Euclidean space of dimension d + 1. A function G of two points which is
invariant under translations and orthogonal maps, scales with weight -(D1 + D2) and transforms
under the inversion x to x / |x|^2 with weights D1 and D2 is a constant times |x - y| to the
power -(D1 + D2) off the diagonal, and the constant vanishes unless D1 = D2. So a nonzero
correlator pairs operators of equal dimension and equals C |x - y|^(-2D). Second, the U(1)
selection rule: a correlator of total charge q1 + q2 different from zero vanishes, so a complex
operator must be paired with its conjugate.
-/

namespace OMA.S_mo_86262

theorem main :
    (∀ (d : ℕ) (D₁ D₂ : ℝ)
      (G : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ),
      (∀ a x y, G (x + a) (y + a) = G x y) →
      (∀ (R : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) x y,
        G (R x) (R y) = G x y) →
      (∀ (t : ℝ) x y, 0 < t → G (t • x) (t • y) = ((t ^ (-(D₁ + D₂)) : ℝ) : ℂ) * G x y) →
      (∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y →
        G ((‖x‖ ^ 2)⁻¹ • x) ((‖y‖ ^ 2)⁻¹ • y) =
          ((‖x‖ ^ (2 * D₁) * ‖y‖ ^ (2 * D₂) : ℝ) : ℂ) * G x y) →
      (∀ x y, x ≠ y →
        G x y = G (EuclideanSpace.single 0 1) 0 * ((‖x - y‖ ^ (-(D₁ + D₂)) : ℝ) : ℂ)) ∧
      (G (EuclideanSpace.single 0 1) 0 ≠ 0 → D₁ = D₂)) ∧
    (∀ (d : ℕ) (q₁ q₂ : ℤ)
      (G : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) → ℂ),
      q₁ + q₂ ≠ 0 →
      (∀ (θ : ℝ) x y, G x y = Complex.exp (((q₁ + q₂ : ℤ) : ℂ) * θ * Complex.I) * G x y) →
      ∀ x y, G x y = 0) := by
  sorry

end OMA.S_mo_86262
