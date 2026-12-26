import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1
import Mathlib

/-!
# Infimal-exponent split of the 3D Convex Wolff Axiom volume estimate

We split `OMA.R_mo_379489_R1_H3_R1_H3_R1.H2` (Wang-Zahl 2025, Theorem 1.2) into three ranges
for the volume loss exponent `ε > 0` in the shaded `δ`-tube estimate under the rectangular prism
Convex Wolff Axiom:
- `H1`: base `L^2` (Cordoba-Bush) range `ε > 1` (dimension `≥ 2`);
- `H2`: Wolff range self-improvement on `(1/2, 1]` (dimension `2` to `5/2`);
- `H3`: post-Wolff Wang-Zahl self-improvement on `(0, 1/2]` (dimension `5/2` to `3`).

Since the estimate is monotone in `ε`, taking the infimum `ε₀` of valid positive exponents gives
`0 ≤ ε₀ ≤ 1` from `H1`, and rules out `1/2 < ε₀ ≤ 1` via `H2` and `0 < ε₀ ≤ 1/2` via `H3`,
yielding `ε₀ = 0` and hence the estimate for every `ε > 0`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal

/-- Base `L^2` (Cordoba-Bush) range: the rectangular prism Convex Wolff Axiom volume estimate
holds for every exponent `ε > 1`. -/
def H1 : Prop :=
  let CWAEst : ℝ → Prop := fun ε =>
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∀ (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3)),
          MeasurableSet V →
          T.Nonempty →
          (∀ p ∈ T, ‖p.2‖ ≤ 2) →
          (∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
            0 < a₀ → 0 < a₁ → 0 < a₂ →
            ∀ T' : Finset (Direction 3 × Space 3), T' ⊆ T →
              (∀ p ∈ T',
                {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆
                (fun z : Space 3 => U z + x₀) ''
                  {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
              (T'.card : ℝ) ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ)) →
          (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤
            volume ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ∩ V)) →
          ENNReal.ofReal (C * δ ^ ε) ≤ volume V
  ∀ ε : ℝ, 1 < ε → CWAEst ε

/-- Wolff range self-improvement on `(1/2, 1]` for the Convex Wolff Axiom volume estimate. -/
def H2 : Prop :=
  let CWAEst : ℝ → Prop := fun ε =>
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∀ (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3)),
          MeasurableSet V →
          T.Nonempty →
          (∀ p ∈ T, ‖p.2‖ ≤ 2) →
          (∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
            0 < a₀ → 0 < a₁ → 0 < a₂ →
            ∀ T' : Finset (Direction 3 × Space 3), T' ⊆ T →
              (∀ p ∈ T',
                {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆
                (fun z : Space 3 => U z + x₀) ''
                  {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
              (T'.card : ℝ) ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ)) →
          (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤
            volume ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ∩ V)) →
          ENNReal.ofReal (C * δ ^ ε) ≤ volume V
  ∀ ε : ℝ, 1 / 2 < ε → ε ≤ 1 → (∀ ε' : ℝ, ε < ε' → CWAEst ε') →
    ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < ε ∧ CWAEst ε''

/-- Post-Wolff self-improvement on `(0, 1/2]` for the Convex Wolff Axiom volume estimate
(Wang-Zahl 2025). -/
def H3 : Prop :=
  let CWAEst : ℝ → Prop := fun ε =>
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∀ (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3)),
          MeasurableSet V →
          T.Nonempty →
          (∀ p ∈ T, ‖p.2‖ ≤ 2) →
          (∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
            0 < a₀ → 0 < a₁ → 0 < a₂ →
            ∀ T' : Finset (Direction 3 × Space 3), T' ⊆ T →
              (∀ p ∈ T',
                {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆
                (fun z : Space 3 => U z + x₀) ''
                  {z : Space 3 | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
              (T'.card : ℝ) ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ)) →
          (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤
            volume ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ∩ V)) →
          ENNReal.ofReal (C * δ ^ ε) ≤ volume V
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (∀ ε' : ℝ, ε < ε' → CWAEst ε') →
    ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < ε ∧ CWAEst ε''

theorem inf_elim (P : ℝ → Prop)
    (hmono : ∀ {a b : ℝ}, a ≤ b → P a → P b)
    (h1 : ∀ ε : ℝ, 1 < ε → P ε)
    (h2 : ∀ ε : ℝ, 1 / 2 < ε → ε ≤ 1 → (∀ ε' : ℝ, ε < ε' → P ε') →
      ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < ε ∧ P ε'')
    (h3 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (∀ ε' : ℝ, ε < ε' → P ε') →
      ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < ε ∧ P ε'') :
    ∀ ε : ℝ, 0 < ε → P ε := by
  let S : Set ℝ := {ε : ℝ | 0 < ε ∧ P ε}
  have hSne : S.Nonempty := ⟨2, by norm_num, h1 2 (by norm_num)⟩
  have hSbdd : BddBelow S := ⟨0, fun _ hx => hx.1.le⟩
  let ε₀ : ℝ := sInf S
  have hε₀_nonneg : 0 ≤ ε₀ := le_csInf hSne (fun _ hx => hx.1.le)
  have hε₀_le1 : ε₀ ≤ 1 := by
    refine le_of_forall_pos_le_add fun r hr => ?_
    exact csInf_le hSbdd ⟨by linarith, h1 (1 + r) (by linarith)⟩
  have hup : ∀ ε' : ℝ, ε₀ < ε' → P ε' := by
    intro ε' hlt
    obtain ⟨ε₁, hε₁S, hε₁lt⟩ := (csInf_lt_iff hSbdd hSne).mp hlt
    exact hmono hε₁lt.le hε₁S.2
  have hε₀_zero : ε₀ = 0 := by
    by_contra hne
    have hε₀_pos : 0 < ε₀ := lt_of_le_of_ne hε₀_nonneg (Ne.symm hne)
    by_cases hhalf : ε₀ ≤ 1 / 2
    · obtain ⟨ε'', hε''pos, hε''lt, hP⟩ := h3 ε₀ hε₀_pos hhalf hup
      exact not_lt_of_ge (csInf_le hSbdd ⟨hε''pos, hP⟩) hε''lt
    · have hgt : 1 / 2 < ε₀ := lt_of_not_ge hhalf
      obtain ⟨ε'', hε''pos, hε''lt, hP⟩ := h2 ε₀ hgt hε₀_le1 hup
      exact not_lt_of_ge (csInf_le hSbdd ⟨hε''pos, hP⟩) hε''lt
  intro ε hε
  exact hup ε (by rw [hε₀_zero]; exact hε)

theorem main : H1 → H2 → H3 → OMA.R_mo_379489_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3
  refine inf_elim _ ?_ h1 h2 h3
  intro a b hab ⟨η, hη, δ₀, hδ₀, C, hC, hbound⟩
  refine ⟨η, hη, min δ₀ 1, lt_min hδ₀ one_pos, C, hC, ?_⟩
  intro δ hδpos hδle T V hVmeas hTne hTbd hWolff hShade
  have hδle₀ : δ ≤ δ₀ := hδle.trans (min_le_left _ _)
  have hδle₁ : δ ≤ 1 := hδle.trans (min_le_right _ _)
  have hpow : δ ^ b ≤ δ ^ a := Real.rpow_le_rpow_of_exponent_ge hδpos hδle₁ hab
  have hmul : C * δ ^ b ≤ C * δ ^ a := mul_le_mul_of_nonneg_left hpow hC.le
  exact (ENNReal.ofReal_le_ofReal hmul).trans
    (hbound δ hδpos hδle₀ T V hVmeas hTne hTbd hWolff hShade)

end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1
