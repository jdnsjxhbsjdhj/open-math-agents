import OMAReductions.R_Erdos101_erdos_101_R57
import Mathlib

/-!
# Erdos101.erdos_101.R57.H1: Gauss-Bodenmiller powers and the Steiner orthocentre line

Each perpendicularity hypothesis, applied to the other points of the same line, moves one factor of a
power `(H - P)·(H - Q)` along a line, so the three powers of `H` (and of `H'`) agree by linear
combinations. The power differences are affine in the point, which gives the midpoint relations, and
two vectors orthogonal to the same nonzero vector `m` in the plane have zero cross product, by the
identity `(p × q) |m|² = (p·m)(m × q) + (q·m)(p × m)`.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R57.H1 := by
  intro S B hB L₁ _ L₂ _ L₃ _ L₄ _ A₁ A₂ B₁ B₂ C₁ C₂ H H' _ _ a _ _ b _ c d e f _ p1 p2 p3 p4 p5 p6
  have E1 : (H 0 - A₁ 0) * (H 0 - A₂ 0) + (H 1 - A₁ 1) * (H 1 - A₂ 1) =
      (H 0 - B₁ 0) * (H 0 - B₂ 0) + (H 1 - B₁ 1) * (H 1 - B₂ 1) := by
    linear_combination p2 B₂ b - p1 A₂ d
  have F1 : (H' 0 - A₁ 0) * (H' 0 - A₂ 0) + (H' 1 - A₁ 1) * (H' 1 - A₂ 1) =
      (H' 0 - B₁ 0) * (H' 0 - B₂ 0) + (H' 1 - B₁ 1) * (H' 1 - B₂ 1) := by
    linear_combination p6 B₂ b - p5 A₂ d
  refine ⟨⟨E1, ?_⟩, ⟨F1, ?_⟩, ⟨by linear_combination F1 - E1, ?_⟩, ?_⟩
  · linear_combination p1 C₂ c - p2 B₂ b + p3 C₁ a
  · linear_combination p5 C₂ c - p4 B₂ f + p4 C₁ e
  · linear_combination p5 C₂ c - p4 B₂ f + p4 C₁ e - p1 C₂ c + p2 B₂ b - p3 C₁ a
  intro H'' hm hH
  apply mul_right_cancel₀ hm
  rw [zero_mul]
  linear_combination
    (((A₁ 0 + A₂ 0) - (B₁ 0 + B₂ 0)) * (H'' 1 - H 1) -
      ((A₁ 1 + A₂ 1) - (B₁ 1 + B₂ 1)) * (H'' 0 - H 0)) * (E1 - F1) +
    ((H' 0 - H 0) * ((A₁ 1 + A₂ 1) - (B₁ 1 + B₂ 1)) -
      (H' 1 - H 1) * ((A₁ 0 + A₂ 0) - (B₁ 0 + B₂ 0))) * (E1 - hH)
