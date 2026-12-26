import Mathlib

/-!
# The framing of a 3-manifold induced by surgery on an even link

Source: https://mathoverflow.net/questions/272294

Let X be obtained from the 4-ball by attaching 2-handles along a framed link with even framings.
The post asks how the framing of X looks on the boundary 3-manifold M: away from the link, and in
the glued solid tori.

Away from the link it is the constant framing of the 4-ball in ℝ⁴. The question is what happens
across a 2-handle. The 4-ball is modelled by the bidisc in ℂ × ℂ, the attaching circle by the
unknot (z, 0), |z| = 1, and the handle D² × D² with framing n is glued by the map attach n below,
defined near the circle; it turns the second factor n times. main states:

1. along the attaching circle the derivative of the gluing map is the rotation matrix transMat n z,
   which compares the constant framing of the handle with the constant framing of the 4-ball;
2. the constant framing of the 4-ball extends over the handle as an orthonormal oriented framing,
   that is, the loop z ↦ transMat n z extends to a continuous map from the unit disc to SO(4), if and
   only if n is even;
3. for n = 2 m an extension is given by an explicit formula: at the point d of the core disc it
   is x ↦ a x b in quaternions, with a = leftQ m d and b = rightQ m d unit quaternions. So in the
   solid torus D² × S¹ glued into M the (stable) framing, compared to the product one, is the
   explicit family frameExt m d, d in D².

Conventions. ℂ × ℂ is identified with ℝ⁴ by real and imaginary parts and with the quaternions by
(u, v) ↦ u + v j. In the formula for attach n the core coordinate z is inverted in the unit circle,
since the outward radial direction of the handle points into the 4-ball, and the second coordinate
is conjugated so that the gluing preserves orientation.

Scope: this is the local model along one unknotted component, with the framing of the
4-dimensional tangent bundle, so on M it is a stable framing. A general component needs in addition
a tubular chart of the knot. The uniqueness of the extension up to homotopy is not treated.
-/

namespace OMA.S_mo_272294

open Complex

/-- Real coordinates on ℂ × ℂ. -/
def coords (p : ℂ × ℂ) : Fin 4 → ℝ := ![p.1.re, p.1.im, p.2.re, p.2.im]

/-- The gluing map of a 2-handle with framing n along the unknot, near |z| = 1. -/
noncomputable def attach (n : ℤ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 / ((‖p.1‖ ^ 2 : ℝ) : ℂ), (p.1 / (‖p.1‖ : ℂ)) ^ n * (starRingEnd ℂ) p.2)

/-- The matrix of (u, v) ↦ (- z² conj u, z^n conj v). -/
noncomputable def transMat (n : ℤ) (z : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(z ^ 2).re, -(z ^ 2).im, 0, 0;
     -(z ^ 2).im, (z ^ 2).re, 0, 0;
     0, 0, (z ^ n).re, (z ^ n).im;
     0, 0, (z ^ n).im, -(z ^ n).re]

/-- The constant framing of the 4-ball extends over the core disc of the handle. -/
def FramingExtends (n : ℤ) : Prop :=
  ∃ A : ℂ → Matrix (Fin 4) (Fin 4) ℝ, ContinuousOn A (Metric.closedBall 0 1) ∧
    (∀ d ∈ Metric.closedBall (0 : ℂ) 1, A d ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) ∧
    ∀ z : ℂ, ‖z‖ = 1 → A z = transMat n z

/-- Left multiplication by the quaternion q 0 + q 1 i + q 2 j + q 3 k. -/
def Lq (q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![q 0, -q 1, -q 2, -q 3; q 1, q 0, -q 3, q 2; q 2, q 3, q 0, -q 1; q 3, -q 2, q 1, q 0]

/-- Right multiplication by the quaternion q 0 + q 1 i + q 2 j + q 3 k. -/
def Rq (q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![q 0, -q 1, -q 2, -q 3; q 1, q 0, q 3, -q 2; q 2, -q 3, q 0, q 1; q 3, q 2, -q 1, q 0]

/-- The point r e^{iθ} is sent to r e^{ikθ}. -/
noncomputable def pw (k : ℤ) (d : ℂ) : ℂ := (‖d‖ : ℂ) * (d / (‖d‖ : ℂ)) ^ k

/-- The left factor of the framing. -/
noncomputable def leftQ (m : ℤ) (d : ℂ) : Fin 4 → ℝ :=
  ![0, -Real.sqrt (1 - ‖d‖ ^ 2), -(pw (m + 1) d).im, (pw (m + 1) d).re]

/-- The right factor of the framing. -/
noncomputable def rightQ (m : ℤ) (d : ℂ) : Fin 4 → ℝ :=
  ![0, Real.sqrt (1 - ‖d‖ ^ 2), (pw (1 - m) d).im, (pw (1 - m) d).re]

/-- The framing over the core disc for n = 2 m. -/
noncomputable def frameExt (m : ℤ) (d : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Lq (leftQ m d) * Rq (rightQ m d)

theorem main :
    (∀ (n : ℤ) (z : ℂ), ‖z‖ = 1 →
      attach n (z, 0) = (z, 0) ∧
      transMat n z ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ ∧
      ∃ L : ℂ × ℂ →L[ℝ] ℂ × ℂ, HasFDerivAt (attach n) L (z, 0) ∧
        ∀ p, coords (L p) = (transMat n z).mulVec (coords p)) ∧
    (∀ n : ℤ, FramingExtends n ↔ Even n) ∧
    (∀ m : ℤ, ContinuousOn (frameExt m) (Metric.closedBall 0 1) ∧
      (∀ d ∈ Metric.closedBall (0 : ℂ) 1,
        frameExt m d ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) ∧
      ∀ z : ℂ, ‖z‖ = 1 → frameExt m z = transMat (2 * m) z) := by
  sorry

end OMA.S_mo_272294
