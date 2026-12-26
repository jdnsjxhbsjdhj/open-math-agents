import OMAStatements.S_wp_reinhardt_s_conjecture

-- Credit: @bigdegenenergy

namespace OMA.R_wp_reinhardt_s_conjecture_R2

open MeasureTheory OMA.S_wp_reinhardt_s_conjecture

private theorem octagon_le_triangular :
    smoothedOctagonDensity ≤ Real.pi / (2 * Real.sqrt 3) := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h2p := Real.sqrt_nonneg (2 : ℝ)
  have h3p := Real.sqrt_nonneg (3 : ℝ)
  have hs2 : (1414 : ℝ) / 1000 ≤ Real.sqrt 2 := by nlinarith
  have hs3 : Real.sqrt 3 ≤ (1733 : ℝ) / 1000 := by nlinarith
  have hl : (693 : ℝ) / 1000 ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hp : (314 : ℝ) / 100 ≤ Real.pi := by linarith [Real.pi_gt_d2]
  calc
    smoothedOctagonDensity ≤ (904 : ℝ) / 1000 := by
      unfold smoothedOctagonDensity
      apply (div_le_iff₀ (by linarith : 0 < 2 * Real.sqrt 2 - 1)).2
      linarith
    _ ≤ Real.pi / (2 * Real.sqrt 3) := by
      apply (le_div_iff₀ (by nlinarith : 0 < 2 * Real.sqrt 3)).2
      linarith

/-- Every solid ellipse is an affine image of the closed unit disk. The triangular
packing gives the same density for each such image. -/
def H1 : Prop :=
  ∀ (c : E) (A : E ≃L[ℝ] E),
    Real.pi / (2 * Real.sqrt 3) ≤
      latticePackingDensity ((fun x => c + A x) '' Metric.closedBall (0 : E) 1)

/-- The remaining bound for centrally symmetric convex bodies that are not solid ellipses. -/
def H2 : Prop :=
  ∀ K : Set E, IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (∀ x ∈ K, -x ∈ K) →
    (¬ ∃ (c : E) (A : E ≃L[ℝ] E),
      K = (fun x => c + A x) '' Metric.closedBall (0 : E) 1) →
    smoothedOctagonDensity ≤ latticePackingDensity K

/-- Apply the explicit ellipse bound in the affine disk case and the remaining
conjectural bound otherwise. -/
theorem main : H1 → H2 → type_of% @OMA.S_wp_reinhardt_s_conjecture.main := by
  intro h₁ h₂ K hc hv hi hn
  by_cases he : ∃ (c : E) (A : E ≃L[ℝ] E),
      K = (fun x => c + A x) '' Metric.closedBall (0 : E) 1
  · obtain ⟨c, A, rfl⟩ := he
    exact octagon_le_triangular.trans (h₁ c A)
  · exact h₂ K hc hv hi hn he

end OMA.R_wp_reinhardt_s_conjecture_R2
