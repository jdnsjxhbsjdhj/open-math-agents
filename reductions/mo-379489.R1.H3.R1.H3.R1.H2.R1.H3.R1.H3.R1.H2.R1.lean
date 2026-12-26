import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal

private abbrev TubeParam := Direction 3 × Space 3

private def tube (r : ℝ) (p : TubeParam) : Set (Space 3) :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ r}

private def normCWA (δ η : ℝ) (T : Finset TubeParam) (V : Set (Space 3)) : Prop :=
  MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧
  (∀ p ∈ T, ∀ q ∈ T, p ≠ q →
    δ ≤ dist (p.1 : Space 3) (q.1 : Space 3) ∨ δ ≤ dist p.2 q.2) ∧
  (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2 ∧
  (∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
    0 < a₀ → 0 < a₁ → 0 < a₂ →
    ∀ T' ⊆ T, (∀ p ∈ T', tube δ p ⊆
      (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
      (T'.card : ℝ) ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ)) ∧
  (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (tube δ p ∩ V))

private def tubeSparse (s σ δ : ℝ) (T : Finset TubeParam) : Prop :=
  ∀ q, ({p | p ∈ T ∧ tube δ p ⊆ tube (δ ^ s) q}.ncard : ℝ) ≤
    δ ^ σ * (δ ^ s) ^ 2 * (T.card : ℝ)

private def ballSparse (s σ δ : ℝ) (T : Finset TubeParam) : Prop :=
  ∀ q, ({p | p ∈ T ∧ dist p q ≤ δ ^ s}.ncard : ℝ) ≤
    δ ^ σ * (δ ^ s) ^ 2 * (T.card : ℝ)

private def uniform (M : ℕ) (η δ : ℝ) (T : Finset TubeParam) : Prop :=
  ∀ j ∈ Finset.Ioo 0 M, ∃ N : ℝ, 0 < N ∧ ∀ p ∈ T,
    N ≤ ({q | q ∈ T ∧ dist q p ≤ δ ^ ((j : ℝ) / (M : ℝ))}.ncard : ℝ) ∧
    ({q | q ∈ T ∧ dist q p ≤ δ ^ ((j : ℝ) / (M : ℝ))}.ncard : ℝ) ≤ δ ^ (-η) * N

private def bound (e : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ T V, normCWA δ η T V → ENNReal.ofReal (C * δ ^ e) ≤ volume V

/-- Transfer tube and parameter ball counts to a finer rational scale. -/
def H1 : Prop :=
  ∀ s σ : ℝ, 0 < s → s < 1 → 0 < σ →
    ∃ u τ : ℚ, (0 : ℝ) < u ∧ (u : ℝ) < 1 ∧ (0 : ℝ) < τ ∧
      (τ : ℝ) < 1 - (u : ℝ) ∧
      ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
        ∀ T, tubeSparse s σ δ T → tubeSparse u τ δ T ∧ ballSparse u τ δ T

/-- The prism condition gives a lower cardinality bound from one tube. -/
def H2 : Prop :=
  ∀ δ η : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ T V, normCWA δ η T V →
    δ ^ η ≤ 8 * δ ^ 2 * (T.card : ℝ)

/-- The analytic gain with tube and parameter ball counts at one rational scale. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (∀ ε' > ε, bound ε') →
    ∀ u τ : ℚ, (0 : ℝ) < u → (u : ℝ) < 1 → (0 : ℝ) < τ →
      (τ : ℝ) < 1 - (u : ℝ) → ∃ M : ℕ, ∃ e : ℝ, 0 < e ∧ e < ε ∧
      ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
          ∀ T V, normCWA δ η T V → δ ^ η ≤ 8 * δ ^ 2 * (T.card : ℝ) →
            tubeSparse u τ δ T → ballSparse u τ δ T →
            uniform M η δ T →
            ENNReal.ofReal (C * δ ^ e) ≤ volume V

theorem main : H1 → H2 → H3 → OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro h₁ h₂ h₃ ε hε hhalf habove s σ hs hlt hσ
  obtain ⟨u, τ, hu, hu₁, hτ, hτ₁, d, hd, htransfer⟩ := h₁ s σ hs hlt hσ
  obtain ⟨M, e, he, heε, η, hη, d', hd', C, hC, hgain⟩ :=
    h₃ ε hε hhalf habove u τ hu hu₁ hτ hτ₁
  refine ⟨M, e, he, heε, η, hη, min (min d d') (1 / 2), lt_min (lt_min hd hd') (by norm_num), C, hC, ?_⟩
  intro δ hδ hle T V hnorm hsparse huni
  obtain ⟨htube, hball⟩ := htransfer δ hδ ((hle.trans (min_le_left _ _)).trans (min_le_left _ _)) T hsparse
  exact hgain δ hδ ((hle.trans (min_le_left _ _)).trans (min_le_right _ _)) T V hnorm
    (h₂ δ η hδ (hle.trans (min_le_right _ _)) T V hnorm)
    htube hball huni

end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
