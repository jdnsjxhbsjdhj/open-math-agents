import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1 of step Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @bigdegenenergy

/-!
Wolff range split by the number of tubes

The parent step asks for the localized shaded tube-union estimate `Loc ε` for every `ε > 1/2`.
We split by the cardinality `N` of the direction set against the threshold `N * δ = 1`.

- `H1`: sparse regime `N * δ ≤ 1`. This is the classical L2 (Cordoba) argument with a sharper
  row count: for `δ`-separated directions in a cap, `∑_{w ≠ v} 1 / |v - w| ≲ δ ^ (-1) * N ^ (1/2)`,
  so the double sum of the pairwise shading overlaps is `≲ N * δ ^ (3/2)` and the union has
  volume `≳ δ ^ (2 η) * N * δ ^ (5/2)`. This covers every `ε > 1/2` when `N ≤ δ ^ (-1)`.
- `H2`: dense regime `N * δ > 1`. This is the genuine Wolff hairbrush regime (T. Wolff, An
  improved bound for Kakeya type maximal functions, Rev. Mat. Iberoam. 11 (1995)).
- `main`: takes the smaller shading exponent and the smaller scale bound, and splits on
  `N * δ ≤ 1`.
-/

namespace OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

open MeasureTheory Metric

/-- Sparse regime `N * δ ≤ 1` of the Wolff range: the sharpened L2 (Cordoba) bound. -/
def H1 : Prop :=
  ∀ ε : ℝ, 1 / 2 < ε →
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
      (V.card : ℝ) * δ ≤ 1 →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)

/-- Dense regime `N * δ > 1` of the Wolff range: the hairbrush bound. -/
def H2 : Prop :=
  ∀ ε : ℝ, 1 / 2 < ε →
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
      1 < (V.card : ℝ) * δ →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2
  dsimp only [OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1]
  intro ε hε
  obtain ⟨η₁, hη₁, d₁, hd₁, G1⟩ := h1 ε hε
  obtain ⟨η₂, hη₂, d₂, hd₂, G2⟩ := h2 ε hε
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, min (min d₁ d₂) 1, lt_min (lt_min hd₁ hd₂) one_pos, ?_⟩
  intro δ hδ hlt u V a Y hu hV hs ha hY
  have hδ1 : δ < 1 := hlt.trans_le (min_le_right _ _)
  have hlt1 : δ < d₁ := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hlt2 : δ < d₂ := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hYi : ∀ η' : ℝ, min η₁ η₂ ≤ η' → ∀ v ∈ V, MeasurableSet (Y v) ∧
      Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v)) ∧
      ENNReal.ofReal (δ ^ η' * δ ^ 2) ≤ volume (Y v) := by
    intro η' hη' v hv
    obtain ⟨m, hsub, hvol⟩ := hY v hv
    refine ⟨m, hsub, le_trans (ENNReal.ofReal_le_ofReal ?_) hvol⟩
    have hp : δ ^ η' ≤ δ ^ (min η₁ η₂) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le hη'
    have h2p : 0 ≤ δ ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_right hp h2p
  by_cases hc : (V.card : ℝ) * δ ≤ 1
  · exact G1 δ hδ hlt1 u V a Y hu hV hs ha (hYi η₁ (min_le_left _ _)) hc
  · exact G2 δ hδ hlt2 u V a Y hu hV hs ha (hYi η₂ (min_le_right _ _)) (lt_of_not_ge hc)

end OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
