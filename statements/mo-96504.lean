import Mathlib

/-!
# Lower order terms: removable at simple characteristics, an invariant at a critical point

Source: https://mathoverflow.net/questions/96504

Formal model on germs at the origin: Q⟦X⟧ (formal power series in x), D = d/dx, and zeroth order
perturbations R given by multiplication by a power series.

* Real principal type model. The principal symbol xi of D has nonvanishing differential, and
  every zeroth order perturbation D + R is conjugate to D by an elliptic zeroth order operator,
  namely multiplication by a unit e of Q⟦X⟧: e⁻¹ (D + R) e = D.
* Critical point model. The principal symbol x xi of x D has vanishing differential at the
  origin, the simplest situation outside the elliptic and real principal type classes. For the
  perturbations L R = x D + R the conjugacy class is determined by the value R(0) and nothing
  else: x D + R and x D + R' are conjugate by some invertible Q-linear map of Q⟦X⟧ (any
  operator at all, not only zeroth order ones) if and only if R(0) = R'(0). So the lower order
  term carries a genuine invariant, which is the subprincipal symbol at the critical point.
-/

namespace OMA.S_mo_96504

open PowerSeries

/-- The critical point model operator f ↦ x f' + R f on Q⟦X⟧. -/
noncomputable def crit (R : PowerSeries ℚ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  X * d⁄dX ℚ f + R * f

theorem main :
    (∀ R : PowerSeries ℚ, ∃ e : (PowerSeries ℚ)ˣ, ∀ f : PowerSeries ℚ,
      ((e⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * (d⁄dX ℚ ((e : PowerSeries ℚ) * f) +
        R * ((e : PowerSeries ℚ) * f)) = d⁄dX ℚ f) ∧
    (∀ R : PowerSeries ℚ, constantCoeff R = 0 → ∃ e : (PowerSeries ℚ)ˣ, ∀ f : PowerSeries ℚ,
      ((e⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * crit R ((e : PowerSeries ℚ) * f) =
        crit 0 f) ∧
    (∀ R R' : PowerSeries ℚ,
      (∃ E : PowerSeries ℚ ≃ₗ[ℚ] PowerSeries ℚ, ∀ f, E (crit R f) = crit R' (E f)) ↔
        constantCoeff R = constantCoeff R') := by
  sorry

end OMA.S_mo_96504
