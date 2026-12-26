import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
Reduction of mo-379489.R1.H3.R1.H3.R1.H2.R1.H3 to regularization and the
Wang-Zahl multi-scale sticky vs. non-sticky dichotomy.

We split the post-Wolff Convex Wolff volume self-improvement step into:
- H1: probabilistic thinning and maximal delta-separation reducing general
  Convex Wolff tube families to normalized delta-separated families of size
  at most delta^(-eta) / delta^2;
- H2: the Wang-Zahl (2022) multi-scale sticky Convex Wolff volume estimate;
- H3: the Wang-Zahl (2025) non-sticky post-Wolff self-improvement estimate.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal

/-- Regularization (probabilistic thinning and maximal `δ`-separation): the normalized
volume estimate implies the unrestricted rectangular prism Convex Wolff volume estimate. -/
def H1 : Prop :=
  let tube : ℝ → Direction 3 × Space 3 → Set (Space 3) := fun r p =>
    {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ r}
  let prism : (Space 3 ≃ₗᵢ[ℝ] Space 3) → Space 3 → ℝ → ℝ → ℝ → Set (Space 3) :=
    fun U x₀ a₀ a₁ a₂ =>
      (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}
  let CWA : ℝ → ℝ → Finset (Direction 3 × Space 3) → Set (Space 3) → Prop := fun δ η T V =>
    MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧
    (∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a₀ a₁ a₂, 0 < a₀ → 0 < a₁ → 0 < a₂ →
      ∀ T' ⊆ T, (∀ p ∈ T', tube δ p ⊆ prism U x₀ a₀ a₁ a₂) →
        (T'.card : ℝ) ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ)) ∧
    (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (tube δ p ∩ V))
  ∀ ε : ℝ, 0 < ε →
    (∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ T V, CWA δ η T V →
        (∀ p ∈ T, ∀ q ∈ T, p ≠ q →
          δ ≤ dist (p.1 : Space 3) (q.1 : Space 3) ∨ δ ≤ dist p.2 q.2) →
        (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2 → ENNReal.ofReal (C * δ ^ ε) ≤ volume V) →
    (∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ T V, CWA δ η T V → ENNReal.ofReal (C * δ ^ ε) ≤ volume V)

/-- Multi-scale sticky Convex Wolff volume estimate (Wang-Zahl 2022): for every target
loss exponent `γ > 0`, sufficiently fine multi-scale sticky normalized tube families
have union volume at least `C * δ ^ γ`. -/
def H2 : Prop :=
  let tube : ℝ → Direction 3 × Space 3 → Set (Space 3) := fun r p =>
    {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ r}
  let prism : (Space 3 ≃ₗᵢ[ℝ] Space 3) → Space 3 → ℝ → ℝ → ℝ → Set (Space 3) :=
    fun U x₀ a₀ a₁ a₂ =>
      (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}
  let NormCWA : ℝ → ℝ → Finset (Direction 3 × Space 3) → Set (Space 3) → Prop := fun δ η T V =>
    MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧
    (∀ p ∈ T, ∀ q ∈ T, p ≠ q →
      δ ≤ dist (p.1 : Space 3) (q.1 : Space 3) ∨ δ ≤ dist p.2 q.2) ∧
    (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2 ∧
    (∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a₀ a₁ a₂, 0 < a₀ → 0 < a₁ → 0 < a₂ →
      ∀ T' ⊆ T, (∀ p ∈ T', tube δ p ⊆ prism U x₀ a₀ a₁ a₂) →
        (T'.card : ℝ) ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ)) ∧
    (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (tube δ p ∩ V))
  let Sticky : ℕ → ℝ → ℝ → Finset (Direction 3 × Space 3) → Prop := fun m σ δ T =>
    ∃ T₀ ⊆ T, (T.card : ℝ) / 2 ≤ (T₀.card : ℝ) ∧ ∀ k ∈ Finset.Ioo 0 m,
      let ρ := δ ^ ((k : ℝ) / (m : ℝ))
      ∃ Q : Finset (Direction 3 × Space 3),
        (Q.card : ℝ) ≤ δ ^ (-σ) / ρ ^ 2 ∧ ∀ p ∈ T₀, ∃ q ∈ Q, tube δ p ⊆ tube ρ q
  ∀ γ : ℝ, 0 < γ →
    ∃ m : ℕ, 2 ≤ m ∧ ∃ σ : ℝ, 0 < σ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∀ T V, NormCWA δ η T V → Sticky m σ δ T → ENNReal.ofReal (C * δ ^ γ) ≤ volume V

/-- Non-sticky post-Wolff self-improvement (Wang-Zahl 2025): for `ε ∈ (0, 1 / 2]` with
the normalized estimate holding for all `ε' > ε`, normalized tube families that fail
multi-scale `σ`-stickiness at scale count `m` satisfy a strictly smaller exponent `ε'' < ε`. -/
def H3 : Prop :=
  let tube : ℝ → Direction 3 × Space 3 → Set (Space 3) := fun r p =>
    {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ r}
  let prism : (Space 3 ≃ₗᵢ[ℝ] Space 3) → Space 3 → ℝ → ℝ → ℝ → Set (Space 3) :=
    fun U x₀ a₀ a₁ a₂ =>
      (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}
  let NormCWA : ℝ → ℝ → Finset (Direction 3 × Space 3) → Set (Space 3) → Prop := fun δ η T V =>
    MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧
    (∀ p ∈ T, ∀ q ∈ T, p ≠ q →
      δ ≤ dist (p.1 : Space 3) (q.1 : Space 3) ∨ δ ≤ dist p.2 q.2) ∧
    (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2 ∧
    (∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a₀ a₁ a₂, 0 < a₀ → 0 < a₁ → 0 < a₂ →
      ∀ T' ⊆ T, (∀ p ∈ T', tube δ p ⊆ prism U x₀ a₀ a₁ a₂) →
        (T'.card : ℝ) ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ)) ∧
    (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (tube δ p ∩ V))
  let Sticky : ℕ → ℝ → ℝ → Finset (Direction 3 × Space 3) → Prop := fun m σ δ T =>
    ∃ T₀ ⊆ T, (T.card : ℝ) / 2 ≤ (T₀.card : ℝ) ∧ ∀ k ∈ Finset.Ioo 0 m,
      let ρ := δ ^ ((k : ℝ) / (m : ℝ))
      ∃ Q : Finset (Direction 3 × Space 3),
        (Q.card : ℝ) ≤ δ ^ (-σ) / ρ ^ 2 ∧ ∀ p ∈ T₀, ∃ q ∈ Q, tube δ p ⊆ tube ρ q
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    (∀ ε' > ε, ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ T V, NormCWA δ η T V → ENNReal.ofReal (C * δ ^ ε') ≤ volume V) →
    ∀ m : ℕ, 2 ≤ m → ∀ σ : ℝ, 0 < σ → ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < ε ∧
      ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∀ T V, NormCWA δ η T V → ¬ Sticky m σ δ T → ENNReal.ofReal (C * δ ^ ε'') ≤ volume V

theorem main : H1 → H2 → H3 → OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 ε hεpos hεhalf habove
  have habove_norm :
      ∀ ε' > ε, ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∀ (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3)),
          (MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧
          (∀ p ∈ T, ∀ q ∈ T, p ≠ q →
            δ ≤ dist (p.1 : Space 3) (q.1 : Space 3) ∨ δ ≤ dist p.2 q.2) ∧
          (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2 ∧
          (∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a₀ a₁ a₂, 0 < a₀ → 0 < a₁ → 0 < a₂ →
            ∀ T' ⊆ T, (∀ p ∈ T',
              {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆
              (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
              (T'.card : ℝ) ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ)) ∧
          (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤
            volume ({x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ∩ V))) →
          ENNReal.ofReal (C * δ ^ ε') ≤ volume V := by
    intro ε' hε'
    obtain ⟨η, hη, δ₀, hδ₀, C, hC, hbound⟩ := habove ε' hε'
    refine ⟨η, hη, δ₀, hδ₀, C, hC, ?_⟩
    intro δ hδpos hδle T V ⟨hVmeas, hTne, hTbd, _, _, hTwolff, hTshade⟩
    exact hbound δ hδpos hδle T V hVmeas hTne hTbd hTwolff hTshade
  obtain ⟨m, hm, σ, hσ, ηs, hηs, δs, hδs, Cs, hCs, hsticky⟩ := h2 (ε / 2) (by linarith)
  obtain ⟨ε₂, hε₂pos, hε₂lt, ηn, hηn, δn, hδn, Cn, hCn, hnonsticky⟩ :=
    h3 ε hεpos hεhalf habove_norm m hm σ hσ
  let εf : ℝ := max (ε / 2) ε₂
  have hεfpos : 0 < εf := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hεflt : εf < ε := max_lt (by linarith) hε₂lt
  have hfinal_cwa :
      ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∀ (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3)),
          (MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧
          (∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a₀ a₁ a₂, 0 < a₀ → 0 < a₁ → 0 < a₂ →
            ∀ T' ⊆ T, (∀ p ∈ T',
              {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆
              (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
              (T'.card : ℝ) ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ)) ∧
          (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤
            volume ({x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ∩ V))) →
          ENNReal.ofReal (C * δ ^ εf) ≤ volume V := by
    apply h1 εf hεfpos
    refine ⟨min ηs ηn, lt_min hηs hηn, min (min δs δn) 1,
      lt_min (lt_min hδs hδn) one_pos, min Cs Cn, lt_min hCs hCn, ?_⟩
    intro δ hδpos hδle T V ⟨hVmeas, hTne, hTbd, hTwolff, hTshade⟩ hTsep hTcard
    have hδle_s : δ ≤ δs := (hδle.trans (min_le_left _ _)).trans (min_le_left _ _)
    have hδle_n : δ ≤ δn := (hδle.trans (min_le_left _ _)).trans (min_le_right _ _)
    have hδle1 : δ ≤ 1 := hδle.trans (min_le_right _ _)
    let η : ℝ := min ηs ηn
    by_cases hst :
        ∃ T₀ ⊆ T, (T.card : ℝ) / 2 ≤ (T₀.card : ℝ) ∧ ∀ k ∈ Finset.Ioo 0 m,
          let ρ := δ ^ ((k : ℝ) / (m : ℝ))
          ∃ Q : Finset (Direction 3 × Space 3),
            (Q.card : ℝ) ≤ δ ^ (-σ) / ρ ^ 2 ∧ ∀ p ∈ T₀, ∃ q ∈ Q,
              {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆
              {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (q.2 + t • (q.1 : Space 3)) ≤ ρ}
    · have hneg : δ ^ (-η) ≤ δ ^ (-ηs) :=
        Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (by dsimp [η]; linarith [min_le_left ηs ηn])
      have hpos : δ ^ ηs ≤ δ ^ η :=
        Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (min_le_left _ _)
      have hcard_s : (T.card : ℝ) ≤ δ ^ (-ηs) / δ ^ 2 :=
        hTcard.trans (div_le_div_of_nonneg_right hneg (sq_nonneg δ))
      have hwolff_s :
          ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a₀ a₁ a₂, 0 < a₀ → 0 < a₁ → 0 < a₂ →
            ∀ T' ⊆ T, (∀ p ∈ T',
              {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆
              (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
              (T'.card : ℝ) ≤ δ ^ (-ηs) * (a₀ * a₁ * a₂) * (T.card : ℝ) := by
        intro U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in
        refine (hTwolff U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in).trans ?_
        have hnonneg : 0 ≤ (a₀ * a₁ * a₂) * (T.card : ℝ) := by positivity
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hneg hnonneg
      have hshade_s : ∀ p ∈ T, ENNReal.ofReal (δ ^ ηs * δ ^ 2) ≤
          volume ({x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ∩ V) := by
        intro p hp
        have hle : ENNReal.ofReal (δ ^ ηs * δ ^ 2) ≤ ENNReal.ofReal (δ ^ η * δ ^ 2) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpos (sq_nonneg δ))
        exact hle.trans (hTshade p hp)
      have hvol : ENNReal.ofReal (Cs * δ ^ (ε / 2)) ≤ volume V :=
        hsticky δ hδpos hδle_s T V ⟨hVmeas, hTne, hTbd, hTsep, hcard_s, hwolff_s, hshade_s⟩ hst
      have hpow : δ ^ εf ≤ δ ^ (ε / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (le_max_left _ _)
      have hmul : min Cs Cn * δ ^ εf ≤ Cs * δ ^ (ε / 2) :=
        mul_le_mul (min_le_left _ _) hpow (Real.rpow_nonneg hδpos.le _) hCs.le
      exact (ENNReal.ofReal_le_ofReal hmul).trans hvol
    · have hneg : δ ^ (-η) ≤ δ ^ (-ηn) :=
        Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (by dsimp [η]; linarith [min_le_right ηs ηn])
      have hpos : δ ^ ηn ≤ δ ^ η :=
        Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (min_le_right _ _)
      have hcard_n : (T.card : ℝ) ≤ δ ^ (-ηn) / δ ^ 2 :=
        hTcard.trans (div_le_div_of_nonneg_right hneg (sq_nonneg δ))
      have hwolff_n :
          ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a₀ a₁ a₂, 0 < a₀ → 0 < a₁ → 0 < a₂ →
            ∀ T' ⊆ T, (∀ p ∈ T',
              {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆
              (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
              (T'.card : ℝ) ≤ δ ^ (-ηn) * (a₀ * a₁ * a₂) * (T.card : ℝ) := by
        intro U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in
        refine (hTwolff U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in).trans ?_
        have hnonneg : 0 ≤ (a₀ * a₁ * a₂) * (T.card : ℝ) := by positivity
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right hneg hnonneg
      have hshade_n : ∀ p ∈ T, ENNReal.ofReal (δ ^ ηn * δ ^ 2) ≤
          volume ({x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ∩ V) := by
        intro p hp
        have hle : ENNReal.ofReal (δ ^ ηn * δ ^ 2) ≤ ENNReal.ofReal (δ ^ η * δ ^ 2) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpos (sq_nonneg δ))
        exact hle.trans (hTshade p hp)
      have hvol : ENNReal.ofReal (Cn * δ ^ ε₂) ≤ volume V :=
        hnonsticky δ hδpos hδle_n T V ⟨hVmeas, hTne, hTbd, hTsep, hcard_n, hwolff_n, hshade_n⟩ hst
      have hpow : δ ^ εf ≤ δ ^ ε₂ :=
        Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (le_max_right _ _)
      have hmul : min Cs Cn * δ ^ εf ≤ Cn * δ ^ ε₂ :=
        mul_le_mul (min_le_right _ _) hpow (Real.rpow_nonneg hδpos.le _) hCn.le
      exact (ENNReal.ofReal_le_ofReal hmul).trans hvol
  obtain ⟨η, hη, δ₀, hδ₀, C, hC, hbound⟩ := hfinal_cwa
  refine ⟨εf, hεfpos, hεflt, η, hη, δ₀, hδ₀, C, hC, ?_⟩
  intro δ hδpos hδle T V hVmeas hTne hTbd hTwolff hTshade
  exact hbound δ hδpos hδle T V ⟨hVmeas, hTne, hTbd, hTwolff, hTshade⟩

end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1
