import Mathlib

/-!
# The shortest-vector coordinates on an open part of PSL(2, ℝ)

Source: https://mathoverflow.net/questions/415046
Credit: @treybeathard-jpg

Bacher's foliation in the upper half-plane coordinates is the restriction of the
unoriented geodesic-flow foliation. The hyperbolic geodesics in the half-plane
are the vertical lines and the semicircles orthogonal to the real axis.
We represent a direction by a nonzero Euclidean vector up to nonzero real
multiplication. In the conformal half-plane model this encodes exactly the same
direction as a hyperbolic unit vector up to sign.
-/

namespace OMA.S_mo_415046

/-- A pair of complex columns is a real matrix of determinant one. -/
def area (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

def latticeVector (z : ℂ) (k : ℤ × ℤ) : ℂ := k.1 + k.2 * z

/-- A shortest index with equality only for its two signs. -/
def uniqueShortest (z : ℂ) (k : ℤ × ℤ) : Prop :=
  k ≠ 0 ∧ ∀ j : ℤ × ℤ, j ≠ 0 →
    Complex.normSq (latticeVector z k) ≤ Complex.normSq (latticeVector z j) ∧
    (Complex.normSq (latticeVector z k) = Complex.normSq (latticeVector z j) →
      j = k ∨ j = -k)

def sameDirection (u v : ℂ) : Prop :=
  ∃ t : ℝ, t ≠ 0 ∧ v = (t : ℂ) * u

/-- Parameters of an unoriented complete geodesic of the upper half-plane. -/
inductive Geodesic where
  | vertical (abscissa : ℝ)
  | semicircle (center radius : ℝ)

/-- Incidence with the positive-imaginary part and tangency with the indicated
line. The circle radius is positive and its center lies on the real axis. -/
def tangentTo (z u : ℂ) : Geodesic → Prop
  | .vertical x => z.im > 0 ∧ u ≠ 0 ∧ z.re = x ∧ u.re = 0
  | .semicircle x r => z.im > 0 ∧ u ≠ 0 ∧ r > 0 ∧
      (z.re - x)^2 + z.im^2 = r^2 ∧ (z.re - x) * u.re + z.im * u.im = 0

/- The markings identify the unique-shortest locus modulo the overall sign
of the representative with the indicated open part of the projective tangent
bundle. Keeping the geodesic fixed is exactly the orbit relation of geodesic
flow there, with local leaves its connected components. -/
theorem main :
    (∀ a b : ℂ, area a b = 1 → 0 < (b / a).im) ∧
    (∀ z u : ℂ, 0 < z.im → u ≠ 0 → (∃ k, uniqueShortest z k) →
      ∃ a b : ℂ, area a b = 1 ∧ b / a = z ∧
        (∀ k, uniqueShortest z k → sameDirection u (a * latticeVector z k)) ∧
        ∀ a' b' : ℂ, area a' b' = 1 → b' / a' = z →
          (∃ k, uniqueShortest z k ∧ sameDirection u (a' * latticeVector z k)) →
          (a' = a ∧ b' = b) ∨ (a' = -a ∧ b' = -b)) ∧
    IsOpen {z : ℂ | 0 < z.im ∧ ∃ k, uniqueShortest z k} ∧
    (∀ z u : ℂ, 0 < z.im → u ≠ 0 → ∃! g, tangentTo z u g) ∧
    (∀ z u v : ℂ, ∀ g, tangentTo z u g → tangentTo z v g → sameDirection u v) ∧
    (∀ a z : ℂ, ∀ k : ℤ × ℤ,
      Complex.normSq ((k.1 : ℂ) * a + (k.2 : ℂ) * (a * z)) =
        Complex.normSq a * Complex.normSq (latticeVector z k)) ∧
    (∀ z u v : ℂ, sameDirection u v → ∀ g, tangentTo z u g ↔ tangentTo z v g) ∧
    (∀ z : ℂ, 0 < z.im → ∀ g : Geodesic,
      (∃ u, tangentTo z u g) ↔
        match g with
        | .vertical x => z.re = x
        | .semicircle x r => r > 0 ∧ (z.re - x)^2 + z.im^2 = r^2) := by
  sorry

end OMA.S_mo_415046
