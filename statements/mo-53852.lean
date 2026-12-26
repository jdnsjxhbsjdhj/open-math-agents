import Mathlib

/-!
Source: https://mathoverflow.net/questions/53852
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Circular billiard caustic. A chord direction v with unit norm hitting
the boundary circle at q is reflected to v - 2 (v.q) q. The impact parameter
q x v is preserved up to sign by reflection, and every point of the line through
q with direction v has norm at least |q x v|. Hence the open disc of radius
below |q x v| is never visited: a concrete orbit-avoided region. Scope: circular
billiard only, not genericity of incompatible regions.
-/

namespace OMA.S_mo_53852

theorem main : ∀ (qx qy vx vy : ℝ), qx^2 + qy^2 = 1 → vx^2 + vy^2 = 1 →
    (let d := vx*qx + vy*qy
     let wx := vx - 2*d*qx
     let wy := vy - 2*d*qy
     wx^2 + wy^2 = 1 ∧ |qx*wy - qy*wx| = |qx*vy - qy*vx|) ∧
    (∀ t : ℝ, (qx*vy - qy*vx)^2 ≤ (qx + t*vx)^2 + (qy + t*vy)^2) := by
  sorry

end OMA.S_mo_53852
