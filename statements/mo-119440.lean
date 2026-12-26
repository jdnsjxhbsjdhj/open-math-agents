import Mathlib

/-!
# Non-symmetric Macdonald polynomials of rank one admit no positive orthogonality measure

Source: https://mathoverflow.net/questions/119440

The post asks (question 2) whether the complex Cherednik measure can be replaced by a positive
measure for which the non-symmetric Macdonald polynomials are orthogonal, and why this is possible
in the Jacobi limit but apparently not for Macdonald polynomials or in the p-adic limit q = 0.

Rank one (type A1), with r the square root of q. DL is the Demazure-Lusztig operator and Y the
Cherednik operator (Y f)(x) = (DL f)(r / x), acting on functions of x. main states, for real
0 < t < 1: (a) for 0 < r < 1 the Laurent polynomials E0 = 1, E1 = x, Em1 = 1/x + c x and
E2 = x^2 + q c, with c = (1 - t)/(1 - q t), are eigenfunctions of Y with eigenvalues t, 1/r, t r,
1/q, and the coefficients c and q c are forced by the eigenfunction property; (b) the involution
inverting q and t sends c to q c, which is why bi-orthogonality is consistent; (c) for 0 <= r < 1
(including the p-adic limit r = 0) there is no nonzero finite positive measure on the unit circle
for which E1 is orthogonal to Em1 and E2 is orthogonal to E0 in the Hermitian sense.
-/

namespace OMA.S_mo_119440

/-- The Demazure-Lusztig operator of type A1 on functions of x:
(T f)(x) = t f(1/x) + (t - 1) (f(x) - f(1/x)) / (1 - x^2). -/
noncomputable def DL (t : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  t * f x⁻¹ + (t - 1) * (f x - f x⁻¹) / (1 - x ^ 2)

/-- The Cherednik operator of type A1: (Y f)(x) = (T f)(r / x), where r ^ 2 = q. -/
noncomputable def Y (r t : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ := DL t f (r / x)

/-- The coefficient c = (1 - t) / (1 - q t), q = r ^ 2. -/
noncomputable def cc (r t : ℂ) : ℂ := (1 - t) / (1 - r ^ 2 * t)

/-- E_0 = 1. -/
def E0 : ℂ → ℂ := fun _ => 1

/-- E_1 = x. -/
def E1 : ℂ → ℂ := fun x => x

/-- E_{-1} = 1/x + c x. -/
noncomputable def Em1 (r t : ℂ) : ℂ → ℂ := fun x => x⁻¹ + cc r t * x

/-- E_2 = x^2 + q c. -/
noncomputable def E2 (r t : ℂ) : ℂ → ℂ := fun x => x ^ 2 + r ^ 2 * cc r t

theorem main : ∀ r t : ℝ, 0 < t → t < 1 →
    (0 < r → r < 1 →
      (∀ x : ℂ, x ≠ 0 → x ^ 2 ≠ (r : ℂ) ^ 2 →
        Y r t E0 x = (t : ℂ) * E0 x ∧
        Y r t E1 x = (r : ℂ)⁻¹ * E1 x ∧
        Y r t (Em1 r t) x = ((t : ℂ) * r) * Em1 r t x ∧
        Y r t (E2 r t) x = ((r : ℂ) ^ 2)⁻¹ * E2 r t x) ∧
      (∀ a lam : ℂ, (∀ x : ℂ, x ≠ 0 → x ^ 2 ≠ (r : ℂ) ^ 2 →
          Y r t (fun y => y⁻¹ + a * y) x = lam * (x⁻¹ + a * x)) → a = cc r t) ∧
      (∀ b lam : ℂ, (∀ x : ℂ, x ≠ 0 → x ^ 2 ≠ (r : ℂ) ^ 2 →
          Y r t (fun y => y ^ 2 + b) x = lam * (x ^ 2 + b)) → b = (r : ℂ) ^ 2 * cc r t) ∧
      cc (r : ℂ)⁻¹ (t : ℂ)⁻¹ = (r : ℂ) ^ 2 * cc r t) ∧
    (0 ≤ r → r < 1 →
      ¬ ∃ μ : MeasureTheory.Measure ℂ, MeasureTheory.IsFiniteMeasure μ ∧ μ ≠ 0 ∧
        μ {z : ℂ | ‖z‖ ≠ 1} = 0 ∧
        ∫ z, E1 z * (starRingEnd ℂ) (Em1 r t z) ∂μ = 0 ∧
        ∫ z, E2 r t z * (starRingEnd ℂ) (E0 z) ∂μ = 0) := by
  sorry

end OMA.S_mo_119440
