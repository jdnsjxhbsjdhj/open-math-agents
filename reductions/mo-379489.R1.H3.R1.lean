import OMAReductions.R_mo_379489_R1
import Mathlib

/-!
# Reduction of mo-379489.R1.H3 to the bounded 3D shaded Kakeya delta-tube estimate

We reduce the three-dimensional compact Kakeya dimension lower bound (`mo-379489.R1.H3`) into:
- `H1`: dyadic Hausdorff-cover pigeonholing and `δ`-separated shaded tube extraction in `ℝ³`;
- `H2`: spatial localization of a finite `δ`-separated tube family into `‖c' ω‖ ≤ 2` via a
  `5 × 5 × 5` integer grid coloring;
- `H3`: the Wang-Zahl (2025) bounded 3D shaded Kakeya `δ`-tube volume lower bound.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1

open OMA.S_mo_379489 OMA.R_mo_379489_R1 MeasureTheory Set Metric
open scoped ENNReal NNReal

/-- Dyadic Hausdorff-cover pigeonholing and `δ`-separated shaded tube extraction in `ℝ³`. -/
def H1 : Prop :=
  ∀ (E : Set (Direction 3)) (c : Direction 3 → Space 3),
    IsCompact E → 0 < (volume : Measure (Space 3)).toSphere E → ContinuousOn c E →
    ∀ (s : ℝ≥0), (2 : ℝ) < (s : ℝ) → (s : ℝ) < 3 →
    μH[(s : ℝ)] {x : Space 3 | ∃ ω ∈ E, ∃ t ∈ Set.Icc (0 : ℝ) 1, c ω + t • (ω : Space 3) = x} = 0 →
    ∀ (η δ₀ τ : ℝ), 0 < η → 0 < δ₀ → 0 < τ →
      ∃ (δ : ℝ) (Ω : Finset (Direction 3)) (V : Set (Space 3)),
        0 < δ ∧ δ ≤ δ₀ ∧ MeasurableSet V ∧
        (∀ ω₁ ∈ Ω, ∀ ω₂ ∈ Ω, ω₁ ≠ ω₂ → δ ≤ dist (ω₁ : Space 3) (ω₂ : Space 3)) ∧
        δ ^ η ≤ δ ^ 2 * (Ω.card : ℝ) ∧
        (∀ ω ∈ Ω, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤
          volume ({x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (c ω + t • (ω : Space 3)) ≤ δ} ∩ V)) ∧
        volume V ≤ ENNReal.ofReal (τ * δ ^ (3 - (s : ℝ)))

/-- Spatial localization of a finite `δ`-separated tube family via a `5 × 5 × 5` grid coloring. -/
def H2 : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
    ∀ (Ω : Finset (Direction 3)) (c : Direction 3 → Space 3) (V : Set (Space 3)),
      MeasurableSet V →
      (∀ ω₁ ∈ Ω, ∀ ω₂ ∈ Ω, ω₁ ≠ ω₂ → δ ≤ dist (ω₁ : Space 3) (ω₂ : Space 3)) →
      ∃ (Ω' : Finset (Direction 3)) (c' : Direction 3 → Space 3) (V' : Set (Space 3)),
        Ω' ⊆ Ω ∧ MeasurableSet V' ∧ volume V' ≤ volume V ∧
        (∀ ω ∈ Ω', ‖c' ω‖ ≤ 2) ∧
        (Ω.card : ℝ) / 125 ≤ (Ω'.card : ℝ) ∧
        (∀ ω ∈ Ω',
          volume ({x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (c ω + t • (ω : Space 3)) ≤ δ} ∩ V) ≤
          volume ({x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (c' ω + t • (ω : Space 3)) ≤ δ} ∩ V'))

/-- Three-dimensional bounded shaded Kakeya `δ`-tube volume estimate (Wang-Zahl 2025). -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∀ (Ω : Finset (Direction 3)) (c : Direction 3 → Space 3) (V : Set (Space 3)),
          MeasurableSet V →
          (∀ ω ∈ Ω, ‖c ω‖ ≤ 2) →
          (∀ ω₁ ∈ Ω, ∀ ω₂ ∈ Ω, ω₁ ≠ ω₂ → δ ≤ dist (ω₁ : Space 3) (ω₂ : Space 3)) →
          δ ^ η ≤ δ ^ 2 * (Ω.card : ℝ) →
          (∀ ω ∈ Ω, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤
            volume ({x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (c ω + t • (ω : Space 3)) ≤ δ} ∩ V)) →
          ENNReal.ofReal (C * δ ^ ε) ≤ volume V

theorem main : H1 → H2 → H3 → OMA.R_mo_379489_R1.H3 := by
  intro h1 h2 h3 E c hEc hEpos hcont
  let K : Set (Space 3) :=
    {x : Space 3 | ∃ ω ∈ E, ∃ t ∈ Set.Icc (0 : ℝ) 1, c ω + t • (ω : Space 3) = x}
  by_contra hlt
  push Not at hlt
  obtain ⟨d, hd1, hd2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  let s : ℝ≥0 := max d (5 / 2 : ℝ≥0)
  have hs2 : (2 : ℝ) < (s : ℝ) := by
    have h : ((5 / 2 : ℝ≥0) : ℝ) ≤ (s : ℝ) := by exact_mod_cast le_max_right d (5 / 2 : ℝ≥0)
    norm_num at h ⊢
    linarith
  have hs3 : (s : ℝ) < 3 := by
    have hd_lt : (d : ℝ) < 3 := by exact_mod_cast hd2
    have h52 : ((5 / 2 : ℝ≥0) : ℝ) < 3 := by norm_num
    exact max_lt hd_lt h52
  have hdim_lt : dimH K < (s : ℝ≥0∞) :=
    lt_of_lt_of_le hd1 (ENNReal.coe_le_coe.mpr (le_max_left d (5 / 2 : ℝ≥0)))
  have hμ0 : μH[(s : ℝ)] K = 0 := hausdorffMeasure_of_dimH_lt hdim_lt
  let ε : ℝ := (3 - (s : ℝ)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨η, hη, δ₀, hδ₀, C, hC, hWZ⟩ := h3 ε hε
  let η' : ℝ := η / 2
  have hη' : 0 < η' := by dsimp [η']; linarith
  let δ₁ : ℝ := min δ₀ (min (1 / 2 : ℝ) ((1 / 125 : ℝ) ^ (2 / η)))
  have hδ₁ : 0 < δ₁ := by
    dsimp [δ₁]
    refine lt_min hδ₀ (lt_min (by norm_num) ?_)
    exact Real.rpow_pos_of_pos (by norm_num) _
  let τ : ℝ := C / 2
  have hτ : 0 < τ := by dsimp [τ]; linarith
  obtain ⟨δ, Ω, V, hδpos, hδle, hVmeas, hsep, hcard, htube, hVvol⟩ :=
    h1 E c hEc hEpos hcont s hs2 hs3 hμ0 η' δ₁ τ hη' hδ₁ hτ
  have hδ_δ₀ : δ ≤ δ₀ := hδle.trans (min_le_left _ _)
  have hδ_half : δ ≤ 1 / 2 := (hδle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_125 : δ ≤ (1 / 125 : ℝ) ^ (2 / η) :=
    (hδle.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδ_le1 : δ ≤ 1 := hδ_half.trans (by norm_num)
  obtain ⟨Ω', c', V', hsub, hV'meas, hV'vol, hc'bound, hcard', htube'⟩ :=
    h2 δ hδpos hδ_half Ω c V hVmeas hsep
  have hsep' : ∀ ω₁ ∈ Ω', ∀ ω₂ ∈ Ω', ω₁ ≠ ω₂ → δ ≤ dist (ω₁ : Space 3) (ω₂ : Space 3) :=
    fun ω₁ h₁ ω₂ h₂ hne => hsep ω₁ (hsub h₁) ω₂ (hsub h₂) hne
  have hδ_pow_le : δ ^ η' ≤ 1 / 125 := by
    calc δ ^ η'
        ≤ ((1 / 125 : ℝ) ^ (2 / η)) ^ η' := Real.rpow_le_rpow hδpos.le hδ_125 hη'.le
      _ = (1 / 125 : ℝ) ^ ((2 / η) * η') := (Real.rpow_mul (by norm_num) _ _).symm
      _ = (1 / 125 : ℝ) ^ (1 : ℝ) := by
          congr 1; dsimp [η']; field_simp [hη.ne']
      _ = 1 / 125 := Real.rpow_one _
  have hcard'' : δ ^ η ≤ δ ^ 2 * (Ω'.card : ℝ) := by
    have hsplit : δ ^ η = δ ^ η' * δ ^ η' := by
      rw [← Real.rpow_add hδpos]; congr 1; dsimp [η']; ring
    calc δ ^ η
        = δ ^ η' * δ ^ η' := hsplit
      _ ≤ (1 / 125 : ℝ) * δ ^ η' :=
          mul_le_mul_of_nonneg_right hδ_pow_le (Real.rpow_nonneg hδpos.le _)
      _ ≤ (1 / 125 : ℝ) * (δ ^ 2 * (Ω.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard (by norm_num)
      _ = δ ^ 2 * ((Ω.card : ℝ) / 125) := by ring
      _ ≤ δ ^ 2 * (Ω'.card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard' (sq_nonneg δ)
  have htube'' : ∀ ω ∈ Ω', ENNReal.ofReal (δ ^ η * δ ^ 2) ≤
      volume ({x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (c' ω + t • (ω : Space 3)) ≤ δ} ∩ V') := by
    intro ω hω
    have hpow : δ ^ η ≤ δ ^ η' :=
      Real.rpow_le_rpow_of_exponent_ge hδpos hδ_le1 (by dsimp [η']; linarith)
    have hle : ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ ENNReal.ofReal (δ ^ η' * δ ^ 2) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpow (sq_nonneg δ))
    exact (hle.trans (htube ω (hsub hω))).trans (htube' ω hω)
  have hWZ_bound : ENNReal.ofReal (C * δ ^ ε) ≤ volume V' :=
    hWZ δ hδpos hδ_δ₀ Ω' c' V' hV'meas hc'bound hsep' hcard'' htube''
  have hchain : ENNReal.ofReal (C * δ ^ ε) ≤ ENNReal.ofReal (τ * δ ^ (3 - (s : ℝ))) :=
    (hWZ_bound.trans hV'vol).trans hVvol
  have hreal : C * δ ^ ε ≤ τ * δ ^ (3 - (s : ℝ)) := by
    have hpos_rhs : 0 ≤ τ * δ ^ (3 - (s : ℝ)) := by positivity
    exact (ENNReal.ofReal_le_ofReal_iff hpos_rhs).mp hchain
  have hexp : δ ^ (3 - (s : ℝ)) ≤ δ ^ ε :=
    Real.rpow_le_rpow_of_exponent_ge hδpos hδ_le1 (by dsimp [ε]; linarith)
  have hbound : τ * δ ^ (3 - (s : ℝ)) ≤ (C / 2) * δ ^ ε :=
    mul_le_mul_of_nonneg_left hexp (by dsimp [τ]; linarith)
  have hpos_lhs : 0 < C * δ ^ ε := by positivity
  linarith

end OMA.R_mo_379489_R1_H3_R1
