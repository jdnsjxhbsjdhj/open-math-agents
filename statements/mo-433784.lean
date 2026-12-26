import Mathlib

/-!
Source: https://mathoverflow.net/questions/433784
Credit: @Kay0k1

For the reduced Weyl energy of a product of constant curvature surfaces, stationarity under relative scaling forces equal absolute curvatures. The energy formula and necessity of stationarity for Bach flatness are geometric inputs. No obstruction for arbitrary metrics.
-/

namespace OMA.S_mo_433784

theorem main :
  ∀ a b t : ℝ, 0 < t →
    (deriv (fun u : ℝ => a^2 / u + 2*a*b + b^2*u) t = 0 ↔
      a / t = b ∨ a / t = -b) := by
  sorry

end OMA.S_mo_433784
