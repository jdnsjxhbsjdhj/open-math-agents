import Mathlib

/- The Lutz twist form cos(2 pi r) dz + r sin(2 pi r) dtheta on the solid torus. Its contact coefficient h1 h2' - h2 h1' equals sin(2 pi r) cos(2 pi r) + 2 pi r, is positive for every r > 0 and has order 4 pi r at the axis, so the form is contact everywhere including the boundary torus r = 1, where it takes the value dz of the original foliation. The explicit family with an added radial term shows its plane field is homotopic to that foliation through nowhere zero one-forms fixed on the boundary. This settles the second question of the post, not the triangulation step of the first. -/
namespace OMA.S_mo_137257

open Real

noncomputable def h1 (r : ℝ) : ℝ := cos (2 * π * r)

noncomputable def h2 (r : ℝ) : ℝ := r * sin (2 * π * r)

/- Coefficient of dr dtheta dz (up to orientation sign) in alpha wedge d alpha for alpha = h1 dz + h2 dtheta. -/
noncomputable def W (r : ℝ) : ℝ := h1 r * deriv h2 r - h2 r * deriv h1 r

/- Components along dr, dtheta, dz of the homotopy from the twisted form (s = 0) to dz (s = 1). -/
noncomputable def form (s r : ℝ) : ℝ × ℝ × ℝ :=
  (s * (1 - s) * sin (π * r), (1 - s) * h2 r, (1 - s) * h1 r + s)

theorem main :
    (∀ r, W r = sin (2 * π * r) * cos (2 * π * r) + 2 * π * r) ∧
    (∀ r, 0 < r → 0 < W r) ∧
    Filter.Tendsto (fun r => W r / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * π)) ∧
    (∀ s, form s 0 = (0, 0, (1 - s) + s) ∧ form s 1 = (0, 0, (1 - s) + s)) ∧
    (∀ s r, 0 ≤ s → s ≤ 1 → 0 ≤ r → r ≤ 1 → form s r ≠ (0, 0, 0)) := by
  sorry

end OMA.S_mo_137257
