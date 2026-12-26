import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Reduction Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @bigdegenenergy

/-!
Wolff range plus the post-Wolff self-improvement

`Loc ε` (written out in both hypotheses, exactly as in the parent step) is the localized
shaded tube-union estimate with loss `δ ^ ε`.

- `H1`: Wolff range. `Loc ε` holds for every `ε > 1/2`. This is the set form of the Wolff
  hairbrush bound (T. Wolff, An improved bound for Kakeya type maximal functions, Rev. Mat.
  Iberoam. 11 (1995)): the Kakeya maximal estimate at `p = 5/2` with loss `δ ^ (-1/5 - ε)`,
  applied to the indicator of the union of the shadings, gives
  `|⋃ Y| ≳ δ ^ (1/2 + ε + 5η/2) * card * δ ^ 2`.
- `H2`: self-improvement of the exponent on `(0, 1/2]`, beyond dimension `5/2`. This is the
  part of the Wang-Zahl theorem (arXiv:2502.17655) that is not covered by classical results.
- `main`: on `(1/2, 1]` the conclusion of the parent step follows from `H1` with the exponent
  `(ε + 1/2) / 2`. On `(0, 1/2]` it is exactly `H2`.
-/

namespace OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1

open MeasureTheory Metric

/-- Wolff range: the localized estimate holds for every exponent above `1/2`. -/
def H1 : Prop :=
  let Loc : ℝ → Prop := fun ε =>
  ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : EuclideanSpace ℝ (Fin 3)) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))),
      ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v)) ∧
        ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (Y v)) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)
  ∀ ε : ℝ, 1 / 2 < ε → Loc ε

/-- Self-improvement of the exponent on `(0, 1/2]` (the post-Wolff Wang-Zahl step). -/
def H2 : Prop :=
  let Loc : ℝ → Prop := fun ε =>
  ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : EuclideanSpace ℝ (Fin 3)) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))),
      ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v)) ∧
        ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (Y v)) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (∀ ε' : ℝ, ε < ε' → Loc ε') →
    ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < ε ∧ Loc ε''

/-- Abstract range split of the self-improvement step at `1/2`. -/
theorem split_half (Loc : ℝ → Prop) (h1 : ∀ ε : ℝ, 1 / 2 < ε → Loc ε)
    (h2 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (∀ ε' : ℝ, ε < ε' → Loc ε') →
      ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < ε ∧ Loc ε'') :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (∀ ε' : ℝ, ε < ε' → Loc ε') →
      ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < ε ∧ Loc ε'' := by
  intro ε hε _ hup
  by_cases hh : ε ≤ 1 / 2
  · exact h2 ε hε hh hup
  · have hgt : 1 / 2 < ε := lt_of_not_ge hh
    refine ⟨(ε + 1 / 2) / 2, by linarith, by linarith, h1 _ (by linarith)⟩

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  exact split_half _ h1 h2

end OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1
