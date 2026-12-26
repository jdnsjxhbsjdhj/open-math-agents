import Mathlib

namespace OMA.S_mo_109450

/- Numerical wall crossing for coherent systems with polarized degree, rank and section count. A subsystem of smaller ordinary slope but larger section density has a unique positive stability wall. The calculation applies on K3 surfaces but does not construct moduli spaces or test all subsystems. -/

theorem main :
    ∀ (r s d e k l : ℝ), 0 < r → 0 < s → e*r < d*s → k*s < l*r →
      ∃! w : ℝ, 0 < w ∧
        (∀ a : ℝ, (e + a*l)/s < (d + a*k)/r ↔ a < w) ∧
        (e + w*l)/s = (d + w*k)/r := by
  sorry

end OMA.S_mo_109450
