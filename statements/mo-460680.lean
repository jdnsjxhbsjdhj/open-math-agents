import Mathlib

/-
MathOverflow 460680: compare the James filtration of pi_* S^n (images of pi_* J_k S^(n-1)) with the
filtration by the length L(alpha) of paths on S^n from e1 to e2 needed to represent alpha.

Write n = m + 1 with m >= 1, so S^n is the unit sphere in R^(m+2) and e1, e2 are the first two basis
vectors.  J_k S^m has one cell in each dimension 0, m, 2m, ..., k m.
(1) Critical points.  geo v c is the unit great circle arc cos(ct) e1 + sin(ct) v with speed c, v a unit
    vector orthogonal to e1.  It ends at e2 at time 1 iff c = (k + 1/2) pi and v = (-1)^k e2 for some k.
    So there is exactly one geodesic for every k = 0, 1, 2, ..., of length (k + 1/2) pi.
(2) Index.  Normal Jacobi fields along the k-th geodesic which vanish at time 0 are sin(ct) w with w
    orthogonal to e1 and e2, a space of dimension m.  The number of conjugate points in (0, 1) is k.
    By the Morse index theorem the index is k m, the dimension of the top cell of J_k S^m.
(3) Cycles.  For unit vectors x_1, ..., x_k orthogonal to e1 let brk x be the path which runs through k
    half circles in directions x_1, ..., x_k and then through a quarter circle to e2.  This is a
    continuous family over (S^m)^k of paths on S^n from e1 to e2, each of length at most (k + 1/2) pi,
    and at x_i = (-1)^k e2 it is the k-th geodesic.  So the k-fold product (S^m)^k, whose image in the
    James construction is J_k S^m, is swept out below the k-th critical length.
This supports L(alpha) <= (k + 1/2) pi for alpha in the k-th James filtration, the two filtrations
having the same cells at the same levels.

Caveats: the Morse index theorem and the cell structure of the James construction are quoted.  The paths
brk x have corners, and the smoothing by paths of almost the same length is not carried out.  It is not
proved that the family in (3) factors through J_k S^m up to homotopy, nor the inequality for L, nor
that the two filtrations of homotopy groups agree.
-/

namespace OMA.S_mo_460680

open Real

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin (m + 2))

noncomputable def e1 (m : ℕ) : E m := EuclideanSpace.single 0 1
noncomputable def e2 (m : ℕ) : E m := EuclideanSpace.single 1 1

/-- Unit tangent direction at e1. -/
def IsDir {m : ℕ} (v : E m) : Prop := ‖v‖ = 1 ∧ inner ℝ (e1 m) v = 0

/-- Great circle arc of speed c from e1 in direction v. -/
noncomputable def geo {m : ℕ} (v : E m) (c t : ℝ) : E m := cos (c * t) • e1 m + sin (c * t) • v

/-- Common normal space of the arcs from e1 to e2. -/
noncomputable def N (m : ℕ) : Submodule ℝ (E m) := (Submodule.span ℝ {e1 m, e2 m})ᗮ

/-- Normal Jacobi field on the unit sphere along an arc of speed c, vanishing at time 0. -/
def IsJacobi {m : ℕ} (c : ℝ) (J : ℝ → E m) : Prop :=
  (∃ J' : ℝ → E m, (∀ t, HasDerivAt J (J' t) t) ∧ ∀ t, HasDerivAt J' (-(c ^ 2) • J t) t) ∧
    (∀ t, J t ∈ N m) ∧ J 0 = 0

/-- Broken geodesic: on [i pi, (i+1) pi] it is cos s e1 + sin s x_i, and after k pi it is
cos s e1 + sin s ((-1)^k e2).  Terms outside their interval vanish since sin (j pi) = 0. -/
noncomputable def brk {m k : ℕ} (x : Fin k → E m) (s : ℝ) : E m :=
  cos s • e1 m + ∑ i : Fin k, sin (max (i * π) (min s ((i + 1) * π))) • x i +
    sin (max (k * π) s) • ((-1 : ℝ) ^ k • e2 m)

theorem main : ∀ m : ℕ, 1 ≤ m →
    (∀ (c : ℝ) (v : E m), 0 < c → IsDir v →
      (∀ t, ‖geo v c t‖ = 1 ∧ ∃ w, HasDerivAt (geo v c) w t ∧ ‖w‖ = c) ∧ geo v c 0 = e1 m ∧
      (geo v c 1 = e2 m ↔ ∃ k : ℕ, c = (k + 1 / 2) * π ∧ v = (-1 : ℝ) ^ k • e2 m)) ∧
    (Module.finrank ℝ (N m) = m ∧ ∀ (k : ℕ) (c : ℝ), c = (k + 1 / 2) * π →
      (∀ J : ℝ → E m, IsJacobi c J ↔ ∃ w ∈ N m, J = fun t => sin (c * t) • w) ∧
      {t : ℝ | 0 < t ∧ t < 1 ∧ ∃ J : ℝ → E m, IsJacobi c J ∧ J ≠ 0 ∧ J t = 0}.ncard = k) ∧
    (∀ k : ℕ, Continuous (fun p : (Fin k → E m) × ℝ => brk p.1 p.2) ∧
      ∀ x : Fin k → E m, (∀ i, IsDir (x i)) →
        (∀ i : Fin k, ∀ s, i * π ≤ s → s ≤ (i + 1) * π → brk x s = cos s • e1 m + sin s • x i) ∧
        (∀ s, 0 ≤ s → ‖brk x s‖ = 1) ∧ brk x 0 = e1 m ∧ brk x ((k + 1 / 2) * π) = e2 m ∧
        eVariationOn (brk x) (Set.Icc 0 ((k + 1 / 2) * π)) ≤ ENNReal.ofReal ((k + 1 / 2) * π) ∧
        ((∀ i, x i = (-1 : ℝ) ^ k • e2 m) → ∀ t, 0 ≤ t →
          brk x ((k + 1 / 2) * π * t) = geo ((-1 : ℝ) ^ k • e2 m) ((k + 1 / 2) * π) t)) := by
  sorry

end OMA.S_mo_460680
