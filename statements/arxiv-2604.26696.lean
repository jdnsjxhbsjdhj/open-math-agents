import Mathlib

/-!
# Simultaneous rotation of the adapted Kähler frame

Andrzej Derdzinski, Sinhwi Kim, and JeongHyeong Park,
*Scalar-flat Kähler surfaces whose Weyl tensor annihilates the Ricci form*, Lemma 3.3.
https://arxiv.org/abs/2604.26696

In an adapted orthonormal frame, the metric and complex structure in (1.4) and
the full curvature normal form in (1.5) are preserved by simultaneous rotation
of the two coordinate planes. The statement is pointwise, so the rotation can
vary with the point as in the lemma.
-/

namespace OMA.S_arxiv_2604_26696

noncomputable section

abbrev FrameVector := Fin 4 → ℝ

def rotate (c s : ℝ) (x : FrameVector) : FrameVector :=
  ![c * x 0 - s * x 1, s * x 0 + c * x 1, c * x 2 - s * x 3, s * x 2 + c * x 3]

def complexStructure (x : FrameVector) : FrameVector :=
  ![-x 1, x 0, -x 3, x 2]

def metric (x y : FrameVector) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

/-- The coordinates of a decomposable bivector in the adapted frame. -/
def wedgeCoord (x y : FrameVector) (i j : Fin 4) : ℝ := x i * y j - x j * y i

/-- Formula (1.5) as a symmetric bilinear form on bivectors. -/
def curvature (lam σ : ℝ) (x y z w : FrameVector) : ℝ :=
  let p := wedgeCoord x y
  let q := wedgeCoord z w
  lam * p 2 3 * q 2 3 - lam * p 0 1 * q 0 1 +
    σ * (p 0 2 + p 1 3) * (q 0 2 + q 1 3) -
    σ * (p 0 3 - p 1 2) * (q 0 3 - q 1 2)

theorem main :
    ∀ (lam σ c s : ℝ), c ^ 2 + s ^ 2 = 1 →
    (∀ x y, metric (rotate c s x) (rotate c s y) = metric x y) ∧
    (∀ x, rotate c s (complexStructure x) = complexStructure (rotate c s x)) ∧
    (∀ x y z w, curvature lam σ (rotate c s x) (rotate c s y)
      (rotate c s z) (rotate c s w) = curvature lam σ x y z w) := by
  sorry

end

end OMA.S_arxiv_2604_26696
