import Mathlib

/-!
# A vector field on the closed disc that is not structurally stable

Source: https://mathoverflow.net/questions/325642

The post asks for a Peixoto type description of structurally stable vector fields on a compact
surface with boundary. main gives a concrete obstruction on the closed unit disc of the complex
plane. The linear fields X_e(z) = (e + i) z have the explicit flows exp((e + i) t) z (first two
parts). The field X_0 is a centre whose boundary circle is a trajectory, and X_e is as close to
X_0 as one likes in the C^1 sense: the difference X_e - X_0 has sup norm at most |e| on the disc
and Lipschitz constant at most |e| (third and fourth parts). Nevertheless, for every e different
from 0 there is no homeomorphism of the disc carrying trajectory arcs of X_0 inside the disc onto
trajectory arcs of X_e inside the disc (last part). So X_0 is not structurally stable on this
surface with boundary, whichever orientation convention is used for the equivalence.
-/

namespace OMA.S_mo_325642

/-- The closed unit disc. -/
def Disc : Set ℂ := Metric.closedBall 0 1

/-- The linear vector field X_e(z) = (e + i) z. -/
noncomputable def field (e : ℝ) (z : ℂ) : ℂ := ((e : ℂ) + Complex.I) * z

/-- The flow of X_e. -/
noncomputable def flow (e : ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((e : ℂ) + Complex.I) * (t : ℂ)) * z

/-- The point w lies on the trajectory of z under X_e, and the trajectory arc from z to w
stays in the disc. -/
def Reach (e : ℝ) (z w : ℂ) : Prop :=
  ∃ t : ℝ, w = flow e t z ∧ ∀ s ∈ Set.uIcc 0 t, flow e s z ∈ Disc

theorem main :
    (∀ (e t : ℝ) (z : ℂ), HasDerivAt (fun s : ℝ => flow e s z) (field e (flow e t z)) t) ∧
    (∀ (e : ℝ) (z : ℂ), flow e 0 z = z) ∧
    (∀ (e : ℝ) (z w : ℂ),
        ‖(field e z - field 0 z) - (field e w - field 0 w)‖ ≤ |e| * ‖z - w‖) ∧
    (∀ (e : ℝ), ∀ z ∈ Disc, ‖field e z - field 0 z‖ ≤ |e|) ∧
    (∀ e : ℝ, e ≠ 0 → ¬ ∃ h : Disc ≃ₜ Disc, ∀ z w : Disc,
        Reach 0 z w ↔ Reach e (h z) (h w)) := by
  sorry

end OMA.S_mo_325642
