import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
Reduction of mo-379489.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2 (non-plany multi-scale
sticky self-improvement at angle exponent alpha < eps / 4) to:
- H1: Broad (s x r)-rectangle 3D multilinear Kakeya estimate (via Guth 2015
  standard-basis multilinear Kakeya, anisotropic rescaling, and plank slicing);
- H2: Non-plany (s x r)-rectangle net decomposition on S^2 with overlap O(s/r),
  broad triple lower bound on each measurable piece W i, and dyadic scale
  pigeonholing.

Combining H1 and H2 with L^(3/2)-L^3 Holder yields
  vol(V) >= C * delta^(4*alpha + O(eta + zeta)) >= C * delta^(eps'')
for eps'' = 4*alpha + (eps - 4*alpha)/2 < eps.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1

open OMA.S_mo_379489 OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

/-- Broad (s x r)-rectangle 3D multilinear Kakeya estimate for bounded delta-tube families
with directions in an (s x r)-rectangle. -/
def H1 : Prop :=
  open Classical in
  let tb (δ : ℝ) (p : Direction 3 × Space 3) :=
    {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}
  ∀ ζ : ℝ, 0 < ζ → ∀ c₀ : ℝ, 0 < c₀ → ∃ C : ℝ, 0 < C ∧
    ∀ (δ s r : ℝ), 0 < δ → δ ≤ 1 → 0 < r → r ≤ s → s ≤ 1 →
      ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (T : Finset (Direction 3 × Space 3)),
        (∀ p ∈ T, ‖p.2‖ ≤ 2) →
        (∀ p ∈ T, |(U (p.1 : Space 3)) 1| ≤ s ∧ |(U (p.1 : Space 3)) 2| ≤ r) →
        ∫⁻ x, (∑ p ∈ T, ∑ q ∈ T, ∑ w ∈ T,
          if c₀ * s * r ≤ |Matrix.det ![(p.1 : Space 3).ofLp, (q.1 : Space 3).ofLp, (w.1 : Space 3).ofLp]|
          then (tb δ p).indicator (1 : Space 3 → ℝ≥0∞) x *
               (tb δ q).indicator (1 : Space 3 → ℝ≥0∞) x *
               (tb δ w).indicator (1 : Space 3 → ℝ≥0∞) x
          else 0) ^ ((1 : ℝ) / 2) ≤
        ENNReal.ofReal (C * (1 / (δ * r)) ^ ζ * (s * r) ^ (-(1 : ℝ) / 2) * δ ^ 3 *
          (T.card : ℝ) ^ ((3 : ℝ) / 2))

/-- Non-plany (s x r)-rectangle net decomposition on S^2 with overlap O(s/r), broad
triple lower bound on each measurable piece W i, and dyadic scale pigeonholing. -/
def H2 : Prop :=
  open Classical in
  let tb (δ : ℝ) (p : Direction 3 × Space 3) :=
    {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ (δ α : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < α → α ≤ 1 →
      ∀ (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3)), MeasurableSet V →
        (∀ x ∈ V, ∀ n : Direction 3,
          8 * (T.filter fun p => x ∈ tb δ p ∧ |⟪(p.1 : Space 3), (n : Space 3)⟫| ≤ δ ^ α).card <
            (T.filter fun p => x ∈ tb δ p).card) →
        ∃ (s r : ℝ) (N : ℕ) (U : Fin N → Space 3 ≃ₗᵢ[ℝ] Space 3) (W : Fin N → Set (Space 3)),
          δ ^ α ≤ r ∧ r ≤ s ∧ s ≤ 1 ∧ (∀ i, MeasurableSet (W i) ∧ W i ⊆ V) ∧
          (∀ p ∈ T, ((Finset.univ.filter fun i =>
            |(U i (p.1 : Space 3)) 1| ≤ s ∧ |(U i (p.1 : Space 3)) 2| ≤ r).card : ℝ) ≤ C₁ * (s / r)) ∧
          (∀ i, ∀ x ∈ W i, let Ti := T.filter fun p =>
              |(U i (p.1 : Space 3)) 1| ≤ s ∧ |(U i (p.1 : Space 3)) 2| ≤ r
            (∑ p ∈ T, (tb δ p).indicator (1 : Space 3 → ℝ≥0∞) x) ^ 3 ≤
              ENNReal.ofReal (C₂ * (Real.log (1 / δ) + 1) ^ 2) *
                ∑ p ∈ Ti, ∑ q ∈ Ti, ∑ w ∈ Ti,
                  if c₀ * s * r ≤ |Matrix.det ![(p.1 : Space 3).ofLp, (q.1 : Space 3).ofLp, (w.1 : Space 3).ofLp]|
                  then (tb δ p).indicator (1 : Space 3 → ℝ≥0∞) x *
                       (tb δ q).indicator (1 : Space 3 → ℝ≥0∞) x *
                       (tb δ w).indicator (1 : Space 3 → ℝ≥0∞) x
                  else 0) ∧
          ∫⁻ x in V, ∑ p ∈ T, (tb δ p).indicator (1 : Space 3 → ℝ≥0∞) x ≤
            ENNReal.ofReal (C₂ * (Real.log (1 / δ) + 1) ^ 2) *
              ∑ i, ∫⁻ x in W i, ∑ p ∈ T, (tb δ p).indicator (1 : Space 3 → ℝ≥0∞) x

lemma log_add_one_le_rpow {δ κ : ℝ} (hδpos : 0 < δ) (hδle1 : δ ≤ 1) (hκ : 0 < κ) :
    Real.log (1 / δ) + 1 ≤ (1 / κ + 1) * δ ^ (-κ) := by
  have hinv_pos : 0 < 1 / δ := one_div_pos.mpr hδpos
  have hpow_pos : 0 < (1 / δ) ^ κ := Real.rpow_pos_of_pos hinv_pos κ
  have hlog : Real.log ((1 / δ) ^ κ) ≤ (1 / δ) ^ κ - 1 := Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow hinv_pos] at hlog
  have hpow_eq : (1 / δ) ^ κ = δ ^ (-κ) := by
    rw [one_div, Real.inv_rpow hδpos.le, ← Real.rpow_neg hδpos.le]
  rw [hpow_eq] at hlog
  have hlog_le : Real.log (1 / δ) ≤ (1 / κ) * δ ^ (-κ) := by
    have h1 : κ * Real.log (1 / δ) ≤ δ ^ (-κ) := by linarith
    have h2 : Real.log (1 / δ) ≤ δ ^ (-κ) / κ := (le_div_iff₀' hκ).mpr h1
    simpa [div_eq_mul_inv, mul_comm] using h2
  have hone_le : (1 : ℝ) ≤ δ ^ (-κ) := by
    have h := Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (by linarith : -κ ≤ 0)
    simpa using h
  nlinarith

lemma measurable_tube_sum (δ : ℝ) (T : Finset (Direction 3 × Space 3)) :
    Measurable fun x : Space 3 =>
      ∑ p ∈ T, ({y : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
        dist y (p.2 + t • (p.1 : Space 3)) ≤ δ}).indicator (1 : Space 3 → ℝ≥0∞) x := by
  refine Finset.measurable_sum T fun p _ => ?_
  exact measurable_const.indicator (measurableSet_tube δ p)

lemma holder_3_2_lintegral {W : Set (Space 3)} {f : Space 3 → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x in W, f x ≤ (∫⁻ x in W, f x ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) * (volume W) ^ ((1 : ℝ) / 3) := by
  have hconj : Real.HolderConjugate ((3 : ℝ) / 2) 3 := by
    constructor <;> norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict W) hconj
    hf.aemeasurable measurable_const.aemeasurable (g := fun _ => (1 : ℝ≥0∞))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, MeasurableSet.univ,
    Measure.restrict_apply, Set.univ_inter] at h
  have hdiv : (1 : ℝ) / ((3 : ℝ) / 2) = (2 : ℝ) / 3 := by norm_num
  rw [hdiv] at h
  simpa [one_mul] using h

lemma real_vol_bound {C₀ C₁ C₂ α ζ η κ ε'' δ s r tcard v : ℝ}
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hαpos : 0 < α) (hαle1 : α ≤ 1) (hζ : 0 < ζ) (hκ : 0 < κ)
    (hδpos : 0 < δ) (hδle1 : δ ≤ 1)
    (hr_ge : δ ^ α ≤ r) (hr_le_s : r ≤ s) (hs_le1 : s ≤ 1)
    (htpos : 0 < tcard) (hv_nonneg : 0 ≤ v)
    (hexp : 3 * η + 8 * κ + 4 * ζ + 4 * α ≤ ε'')
    (hreal : tcard * (δ ^ η * δ ^ 2) / 2 ≤
      (C₂ * (Real.log (1 / δ) + 1) ^ 2) *
        ((((C₂ * (Real.log (1 / δ) + 1) ^ 2) ^ ((1 : ℝ) / 2) *
          (C₀ * (1 / (δ * r)) ^ ζ * (s * r) ^ (-(1 : ℝ) / 2) * δ ^ 3)) ^ ((2 : ℝ) / 3)) *
          (C₁ * (s / r) * tcard) * v ^ ((1 : ℝ) / 3))) :
    (1 / (2 * C₂ * C₁ * C₂ ^ ((1 : ℝ) / 3) * C₀ ^ ((2 : ℝ) / 3) * (1 / κ + 1) ^ ((8 : ℝ) / 3)) ^ 3) *
      δ ^ ε'' ≤ v := by
  have hr_pos : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hδpos α) hr_ge
  have hs_pos : 0 < s := lt_of_lt_of_le hr_pos hr_le_s
  set L : ℝ := Real.log (1 / δ) + 1
  have hLpos : 0 < L := by
    have h1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδpos).mpr hδle1
    have hlog0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg h1
    linarith
  have hL_le : L ≤ (1 / κ + 1) * δ ^ (-κ) := log_add_one_le_rpow hδpos hδle1 hκ
  set Klog : ℝ := 1 / κ + 1
  have hKlog : 0 < Klog := by positivity
  set M : ℝ := 2 * C₂ * C₁ * C₂ ^ ((1 : ℝ) / 3) * C₀ ^ ((2 : ℝ) / 3) * Klog ^ ((8 : ℝ) / 3)
  have hMpos : 0 < M := by positivity
  have hA23 :
      ((C₂ * L ^ 2) ^ ((1 : ℝ) / 2) *
        (C₀ * (1 / (δ * r)) ^ ζ * (s * r) ^ (-(1 : ℝ) / 2) * δ ^ 3)) ^ ((2 : ℝ) / 3) =
      C₂ ^ ((1 : ℝ) / 3) * L ^ ((2 : ℝ) / 3) * C₀ ^ ((2 : ℝ) / 3) *
        (1 / (δ * r)) ^ ((2 : ℝ) * ζ / 3) * (s * r) ^ (-(1 : ℝ) / 3) * δ ^ 2 := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    rw [← Real.rpow_mul (by positivity)]
    have h1 : ((1 : ℝ) / 2) * ((2 : ℝ) / 3) = (1 : ℝ) / 3 := by norm_num
    rw [h1, Real.mul_rpow hC₂.le (sq_nonneg L)]
    have hL2 : (L ^ 2) ^ ((1 : ℝ) / 3) = L ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hLpos.le]; norm_num
    rw [hL2]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hC₀.le (by positivity)]
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    have hδ3 : (δ ^ 3) ^ ((2 : ℝ) / 3) = δ ^ 2 := by
      rw [← Real.rpow_natCast δ 3, ← Real.rpow_mul hδpos.le]
      have : (3 : ℕ) * ((2 : ℝ) / 3) = (2 : ℕ) := by norm_num
      rw [this, Real.rpow_natCast]
    rw [hδ3]
    have hsr : (-(1 : ℝ) / 2) * ((2 : ℝ) / 3) = -(1 : ℝ) / 3 := by norm_num
    have hζ23 : ζ * ((2 : ℝ) / 3) = 2 * ζ / 3 := by ring
    rw [hsr, hζ23]
    ring
  rw [hA23] at hreal
  have hTd2 : 0 < tcard * δ ^ 2 := by positivity
  have hcancel : δ ^ η ≤
      (2 * C₂ * C₁ * C₂ ^ ((1 : ℝ) / 3) * C₀ ^ ((2 : ℝ) / 3)) *
        L ^ ((8 : ℝ) / 3) * (1 / (δ * r)) ^ ((2 : ℝ) * ζ / 3) *
        ((s * r) ^ (-(1 : ℝ) / 3) * (s / r)) * v ^ ((1 : ℝ) / 3) := by
    have hL83 : L ^ 2 * L ^ ((2 : ℝ) / 3) = L ^ ((8 : ℝ) / 3) := by
      rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLpos]; norm_num
    have hmul : tcard * δ ^ 2 * δ ^ η ≤
        tcard * δ ^ 2 *
          ((2 * C₂ * C₁ * C₂ ^ ((1 : ℝ) / 3) * C₀ ^ ((2 : ℝ) / 3)) *
            L ^ ((8 : ℝ) / 3) * (1 / (δ * r)) ^ ((2 : ℝ) * ζ / 3) *
            ((s * r) ^ (-(1 : ℝ) / 3) * (s / r)) * v ^ ((1 : ℝ) / 3)) := by
      have h2 := mul_le_mul_of_nonneg_left hreal (by norm_num : (0 : ℝ) ≤ 2)
      calc tcard * δ ^ 2 * δ ^ η
          = 2 * (tcard * (δ ^ η * δ ^ 2) / 2) := by ring
        _ ≤ 2 * ((C₂ * L ^ 2) * ((C₂ ^ ((1 : ℝ) / 3) * L ^ ((2 : ℝ) / 3) * C₀ ^ ((2 : ℝ) / 3) *
              (1 / (δ * r)) ^ ((2 : ℝ) * ζ / 3) * (s * r) ^ (-(1 : ℝ) / 3) * δ ^ 2) *
              (C₁ * (s / r) * tcard) * v ^ ((1 : ℝ) / 3))) := h2
        _ = tcard * δ ^ 2 *
              ((2 * C₂ * C₁ * C₂ ^ ((1 : ℝ) / 3) * C₀ ^ ((2 : ℝ) / 3)) *
                (L ^ 2 * L ^ ((2 : ℝ) / 3)) * (1 / (δ * r)) ^ ((2 : ℝ) * ζ / 3) *
                ((s * r) ^ (-(1 : ℝ) / 3) * (s / r)) * v ^ ((1 : ℝ) / 3)) := by ring
        _ = _ := by rw [hL83]
    exact le_of_mul_le_mul_left hmul hTd2
  have hLpow : L ^ ((8 : ℝ) / 3) ≤ Klog ^ ((8 : ℝ) / 3) * δ ^ (-(8 : ℝ) * κ / 3) := by
    calc L ^ ((8 : ℝ) / 3)
        ≤ (Klog * δ ^ (-κ)) ^ ((8 : ℝ) / 3) :=
          Real.rpow_le_rpow hLpos.le hL_le (by norm_num)
      _ = Klog ^ ((8 : ℝ) / 3) * (δ ^ (-κ)) ^ ((8 : ℝ) / 3) :=
          Real.mul_rpow hKlog.le (Real.rpow_nonneg hδpos.le _)
      _ = Klog ^ ((8 : ℝ) / 3) * δ ^ (-(8 : ℝ) * κ / 3) := by
          rw [← Real.rpow_mul hδpos.le]; congr 2; ring
  have hδr_ge : δ ^ 2 ≤ δ * r := by
    have hr1 : δ ≤ r := by
      have h := Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 hαle1
      rw [Real.rpow_one] at h
      exact h.trans hr_ge
    nlinarith [sq δ]
  have hζpow : (1 / (δ * r)) ^ ((2 : ℝ) * ζ / 3) ≤ δ ^ (-(4 : ℝ) * ζ / 3) := by
    have hinv : 1 / (δ * r) ≤ 1 / δ ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hδpos) hδr_ge
    calc (1 / (δ * r)) ^ ((2 : ℝ) * ζ / 3)
        ≤ (1 / δ ^ 2) ^ ((2 : ℝ) * ζ / 3) :=
          Real.rpow_le_rpow (by positivity) hinv (by positivity)
      _ = (δ ^ (-2 : ℝ)) ^ ((2 : ℝ) * ζ / 3) := by
          congr 1
          rw [one_div, ← Real.rpow_natCast δ 2, ← Real.rpow_neg hδpos.le]
          norm_num
      _ = δ ^ (-(4 : ℝ) * ζ / 3) := by
          rw [← Real.rpow_mul hδpos.le]; congr 1; ring
  have hsr_pow : (s * r) ^ (-(1 : ℝ) / 3) * (s / r) ≤ δ ^ (-(4 : ℝ) * α / 3) := by
    have hsr_eq : (s * r) ^ (-(1 : ℝ) / 3) * (s / r) =
        s ^ ((2 : ℝ) / 3) * r ^ (-(4 : ℝ) / 3) := by
      rw [Real.mul_rpow hs_pos.le hr_pos.le]
      have hs1 : s ^ (-(1 : ℝ) / 3) * s = s ^ ((2 : ℝ) / 3) := by
        calc s ^ (-(1 : ℝ) / 3) * s
            = s ^ (-(1 : ℝ) / 3) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = s ^ (-(1 : ℝ) / 3 + 1) := (Real.rpow_add hs_pos _ _).symm
          _ = s ^ ((2 : ℝ) / 3) := by norm_num
      have hr1 : r ^ (-(1 : ℝ) / 3) * r⁻¹ = r ^ (-(4 : ℝ) / 3) := by
        rw [← Real.rpow_neg_one r, ← Real.rpow_add hr_pos]; norm_num
      calc s ^ (-(1 : ℝ) / 3) * r ^ (-(1 : ℝ) / 3) * (s / r)
          = (s ^ (-(1 : ℝ) / 3) * s) * (r ^ (-(1 : ℝ) / 3) * r⁻¹) := by
            rw [div_eq_mul_inv]; ring
        _ = s ^ ((2 : ℝ) / 3) * r ^ (-(4 : ℝ) / 3) := by rw [hs1, hr1]
    rw [hsr_eq]
    have hs23 : s ^ ((2 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hs_pos.le hs_le1 (by norm_num)
    have hr43 : r ^ (-(4 : ℝ) / 3) ≤ δ ^ (-(4 : ℝ) * α / 3) := by
      have h1 : r ^ (-(4 : ℝ) / 3) ≤ (δ ^ α) ^ (-(4 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hδpos α) hr_ge (by norm_num)
      rw [← Real.rpow_mul hδpos.le] at h1
      convert h1 using 2; ring
    calc s ^ ((2 : ℝ) / 3) * r ^ (-(4 : ℝ) / 3)
        ≤ 1 * δ ^ (-(4 : ℝ) * α / 3) :=
          mul_le_mul hs23 hr43 (Real.rpow_nonneg hr_pos.le _) zero_le_one
      _ = δ ^ (-(4 : ℝ) * α / 3) := one_mul _
  have hstep : δ ^ η ≤
      M * δ ^ (-(8 : ℝ) * κ / 3 - 4 * ζ / 3 - 4 * α / 3) * v ^ ((1 : ℝ) / 3) := by
    have hcomb :
        L ^ ((8 : ℝ) / 3) * (1 / (δ * r)) ^ ((2 : ℝ) * ζ / 3) *
          ((s * r) ^ (-(1 : ℝ) / 3) * (s / r)) ≤
        Klog ^ ((8 : ℝ) / 3) * δ ^ (-(8 : ℝ) * κ / 3 - 4 * ζ / 3 - 4 * α / 3) := by
      calc L ^ ((8 : ℝ) / 3) * (1 / (δ * r)) ^ ((2 : ℝ) * ζ / 3) *
            ((s * r) ^ (-(1 : ℝ) / 3) * (s / r))
          ≤ (Klog ^ ((8 : ℝ) / 3) * δ ^ (-(8 : ℝ) * κ / 3)) *
              δ ^ (-(4 : ℝ) * ζ / 3) * δ ^ (-(4 : ℝ) * α / 3) := by
            have h12 := mul_le_mul hLpow hζpow (by positivity) (by positivity)
            exact mul_le_mul h12 hsr_pow (by positivity) (by positivity)
        _ = Klog ^ ((8 : ℝ) / 3) *
              (δ ^ (-(8 : ℝ) * κ / 3) * δ ^ (-(4 : ℝ) * ζ / 3) * δ ^ (-(4 : ℝ) * α / 3)) := by ring
        _ = Klog ^ ((8 : ℝ) / 3) * δ ^ (-(8 : ℝ) * κ / 3 - 4 * ζ / 3 - 4 * α / 3) := by
            rw [← Real.rpow_add hδpos, ← Real.rpow_add hδpos]; congr 2; ring
    refine hcancel.trans ?_
    have hnn1 : 0 ≤ 2 * C₂ * C₁ * C₂ ^ ((1 : ℝ) / 3) * C₀ ^ ((2 : ℝ) / 3) := by positivity
    have hnn2 : 0 ≤ v ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hv_nonneg _
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb hnn1) hnn2
    have heqM :
        (2 * C₂ * C₁ * C₂ ^ ((1 : ℝ) / 3) * C₀ ^ ((2 : ℝ) / 3)) *
          (Klog ^ ((8 : ℝ) / 3) * δ ^ (-(8 : ℝ) * κ / 3 - 4 * ζ / 3 - 4 * α / 3)) *
          v ^ ((1 : ℝ) / 3) =
        M * δ ^ (-(8 : ℝ) * κ / 3 - 4 * ζ / 3 - 4 * α / 3) * v ^ ((1 : ℝ) / 3) := by
      change _ = (2 * C₂ * C₁ * C₂ ^ ((1 : ℝ) / 3) * C₀ ^ ((2 : ℝ) / 3) * Klog ^ ((8 : ℝ) / 3)) *
        δ ^ (-(8 : ℝ) * κ / 3 - 4 * ζ / 3 - 4 * α / 3) * v ^ ((1 : ℝ) / 3)
      ring
    linarith [hmul, heqM]
  have hrearr : (1 / M) * δ ^ (η + 8 * κ / 3 + 4 * ζ / 3 + 4 * α / 3) ≤ v ^ ((1 : ℝ) / 3) := by
    have hpos_pow : 0 < δ ^ (-(8 : ℝ) * κ / 3 - 4 * ζ / 3 - 4 * α / 3) :=
      Real.rpow_pos_of_pos hδpos _
    have hdiv := (div_le_iff₀' (mul_pos hMpos hpos_pow)).mpr hstep
    refine le_trans (le_of_eq ?_) hdiv
    have heq : δ ^ (η + 8 * κ / 3 + 4 * ζ / 3 + 4 * α / 3) =
        δ ^ η / δ ^ (-(8 : ℝ) * κ / 3 - 4 * ζ / 3 - 4 * α / 3) := by
      rw [← Real.rpow_sub hδpos]; congr 1; ring
    rw [heq]
    ring
  have hcube : (1 / M ^ 3) * δ ^ (3 * η + 8 * κ + 4 * ζ + 4 * α) ≤ v := by
    have h3 := pow_le_pow_left₀ (by positivity) hrearr 3
    have hv3 : (v ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = v := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hv_nonneg]
      norm_num
    rw [hv3, mul_pow, one_div_pow] at h3
    have hδ3 : (δ ^ (η + 8 * κ / 3 + 4 * ζ / 3 + 4 * α / 3)) ^ (3 : ℕ) =
        δ ^ (3 * η + 8 * κ + 4 * ζ + 4 * α) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hδpos.le]
      congr 1; push_cast; ring
    rw [hδ3] at h3
    exact h3
  have hδpow : δ ^ ε'' ≤ δ ^ (3 * η + 8 * κ + 4 * ζ + 4 * α) :=
    Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 hexp
  exact (mul_le_mul_of_nonneg_left hδpow (by positivity)).trans hcube

theorem main : H1 → H2 → OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 ε hεpos hεle1 _habove α hαpos hαlt
  classical
  obtain ⟨c₀, hc₀, C₁, hC₁, C₂, hC₂, hdecomp⟩ := h2
  let Δ : ℝ := ε - 4 * α
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith
  let ε'' : ℝ := 4 * α + Δ / 2
  have hε''pos : 0 < ε'' := by dsimp [ε'']; linarith
  have hε''lt : ε'' < ε := by dsimp [ε'', Δ]; linarith
  let ζ : ℝ := Δ / 32
  have hζ : 0 < ζ := by dsimp [ζ]; linarith
  let η : ℝ := Δ / 32
  have hη : 0 < η := by dsimp [η]; linarith
  let κ : ℝ := Δ / 64
  have hκ : 0 < κ := by dsimp [κ]; linarith
  obtain ⟨C₀, hC₀, hMK⟩ := h1 ζ hζ c₀ hc₀
  let C : ℝ := 1 / (2 * C₂ * C₁ * C₂ ^ ((1 : ℝ) / 3) * C₀ ^ ((2 : ℝ) / 3) *
    (1 / κ + 1) ^ ((8 : ℝ) / 3)) ^ 3
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨ε'', hε''pos, hε''lt, 2, le_rfl, 1, one_pos, η, hη, 1 / 2, by norm_num, C, hCpos, ?_⟩
  intro δ hδpos hδle T V hNC _hSt hnonplany
  rcases hNC with ⟨hVmeas, hTne, hTbd, _, _, _, _⟩
  have hδle1 : δ ≤ 1 := hδle.trans (by norm_num)
  have hαle1 : α ≤ 1 := by linarith
  by_cases hVtop : volume V = ⊤
  · rw [hVtop]
    exact le_top
  let tube : Direction 3 × Space 3 → Set (Space 3) := fun p =>
    {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}
  let f : Space 3 → ℝ≥0∞ := fun x => ∑ p ∈ T, (tube p).indicator (1 : Space 3 → ℝ≥0∞) x
  let Vp : Set (Space 3) := {x ∈ V | ∃ n : Direction 3,
    (T.filter fun p => x ∈ tube p).card ≤
      8 * (T.filter fun p => x ∈ tube p ∧ |⟪(p.1 : Space 3), (n : Space 3)⟫| ≤ δ ^ α).card}
  let Vnp : Set (Space 3) := V \ Vp
  have hVnp_meas : MeasurableSet Vnp :=
    hVmeas.diff (measurableSet_planySet δ (δ ^ α) T V hVmeas)
  have hVnp_sub : Vnp ⊆ V := Set.sdiff_subset
  have hVnp_cond : ∀ x ∈ Vnp, ∀ n : Direction 3,
      8 * (T.filter fun p => x ∈ tube p ∧ |⟪(p.1 : Space 3), (n : Space 3)⟫| ≤ δ ^ α).card <
        (T.filter fun p => x ∈ tube p).card := by
    intro x hx n
    have hnot : ¬ (∃ n : Direction 3, (T.filter fun p => x ∈ tube p).card ≤
        8 * (T.filter fun p => x ∈ tube p ∧ |⟪(p.1 : Space 3), (n : Space 3)⟫| ≤ δ ^ α).card) :=
      fun h => hx.2 ⟨hx.1, h⟩
    push Not at hnot
    exact hnot n
  obtain ⟨s, r, N, U, W, hr_ge, hr_le_s, hs_le1, hWprop, hOverlap, hTriples, hMass⟩ :=
    hdecomp δ α hδpos hδle hαpos hαle1 T Vnp hVnp_meas hVnp_cond
  have hr_pos : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hδpos α) hr_ge
  have hs_pos : 0 < s := lt_of_lt_of_le hr_pos hr_le_s
  let L : ℝ := Real.log (1 / δ) + 1
  have hLpos : 0 < L := by
    have h1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδpos).mpr hδle1
    have hlog0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg h1
    dsimp [L]; linarith
  have hf_meas : Measurable f := measurable_tube_sum δ T
  let A_base : ℝ := (C₂ * L ^ 2) ^ ((1 : ℝ) / 2) *
    (C₀ * (1 / (δ * r)) ^ ζ * (s * r) ^ (-(1 : ℝ) / 2) * δ ^ 3)
  have hA_nonneg : 0 ≤ A_base := by dsimp [A_base]; positivity
  have hpiece : ∀ i : Fin N,
      let Ti := T.filter fun p => |(U i (p.1 : Space 3)) 1| ≤ s ∧ |(U i (p.1 : Space 3)) 2| ≤ r
      ∫⁻ x in W i, f x ≤
        ENNReal.ofReal (A_base ^ ((2 : ℝ) / 3)) * ENNReal.ofReal (Ti.card : ℝ) *
          (volume V) ^ ((1 : ℝ) / 3) := by
    intro i
    let Ti : Finset (Direction 3 × Space 3) :=
      T.filter fun p => |(U i (p.1 : Space 3)) 1| ≤ s ∧ |(U i (p.1 : Space 3)) 2| ≤ r
    let G : Space 3 → ℝ≥0∞ := fun x =>
      ∑ p₁ ∈ Ti, ∑ p₂ ∈ Ti, ∑ p₃ ∈ Ti,
        if c₀ * s * r ≤ |Matrix.det ![(p₁.1 : Space 3).ofLp, (p₂.1 : Space 3).ofLp, (p₃.1 : Space 3).ofLp]|
        then (tube p₁).indicator (1 : Space 3 → ℝ≥0∞) x *
             (tube p₂).indicator (1 : Space 3 → ℝ≥0∞) x *
             (tube p₃).indicator (1 : Space 3 → ℝ≥0∞) x
        else 0
    have hpt : ∀ x ∈ W i, f x ^ ((3 : ℝ) / 2) ≤
        ENNReal.ofReal ((C₂ * L ^ 2) ^ ((1 : ℝ) / 2)) * (G x) ^ ((1 : ℝ) / 2) := by
      intro x hx
      have h3x : (f x) ^ (3 : ℕ) ≤ ENNReal.ofReal (C₂ * L ^ 2) * G x := hTriples i x hx
      have hrpow := ENNReal.rpow_le_rpow h3x (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
      rw [← ENNReal.rpow_natCast (f x) 3, ← ENNReal.rpow_mul (f x)] at hrpow
      have hexp : (3 : ℕ) * ((1 : ℝ) / 2) = (3 : ℝ) / 2 := by norm_num
      rw [hexp] at hrpow
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)] at hrpow
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC₂.le (sq_nonneg L)) (by norm_num)] at hrpow
      exact hrpow
    have hint32 : ∫⁻ x in W i, f x ^ ((3 : ℝ) / 2) ≤
        ENNReal.ofReal (A_base * (Ti.card : ℝ) ^ ((3 : ℝ) / 2)) := by
      have h1_int : ∫⁻ x in W i, f x ^ ((3 : ℝ) / 2) ≤
          ∫⁻ x in W i, ENNReal.ofReal ((C₂ * L ^ 2) ^ ((1 : ℝ) / 2)) * (G x) ^ ((1 : ℝ) / 2) :=
        setLIntegral_mono' (hWprop i).1 hpt
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1_int
      have h2_int : ∫⁻ x in W i, (G x) ^ ((1 : ℝ) / 2) ≤ ∫⁻ x : Space 3, (G x) ^ ((1 : ℝ) / 2) :=
        setLIntegral_le_lintegral (W i) _
      have hMK_i : ∫⁻ x : Space 3, (G x) ^ ((1 : ℝ) / 2) ≤
          ENNReal.ofReal (C₀ * (1 / (δ * r)) ^ ζ * (s * r) ^ (-(1 : ℝ) / 2) * δ ^ 3 *
            (Ti.card : ℝ) ^ ((3 : ℝ) / 2)) := by
        refine hMK δ s r hδpos hδle1 hr_pos hr_le_s hs_le1 (U i) Ti ?_ ?_
        · intro p hp
          exact hTbd p (Finset.mem_filter.mp hp).1
        · intro p hp
          exact (Finset.mem_filter.mp hp).2
      have hmul_step :
          ENNReal.ofReal ((C₂ * L ^ 2) ^ ((1 : ℝ) / 2)) * (∫⁻ x in W i, (G x) ^ ((1 : ℝ) / 2)) ≤
          ENNReal.ofReal ((C₂ * L ^ 2) ^ ((1 : ℝ) / 2)) *
            ENNReal.ofReal (C₀ * (1 / (δ * r)) ^ ζ * (s * r) ^ (-(1 : ℝ) / 2) * δ ^ 3 *
              (Ti.card : ℝ) ^ ((3 : ℝ) / 2)) := by
        gcongr
        exact h2_int.trans hMK_i
      refine h1_int.trans (hmul_step.trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [A_base]
      linarith [le_of_eq (mul_assoc ((C₂ * L ^ 2) ^ ((1 : ℝ) / 2))
        (C₀ * (1 / (δ * r)) ^ ζ * (s * r) ^ (-(1 : ℝ) / 2) * δ ^ 3) ((Ti.card : ℝ) ^ ((3 : ℝ) / 2)))]
    have hhold := holder_3_2_lintegral (W := W i) hf_meas
    have hpow23 : (∫⁻ x in W i, f x ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) ≤
        ENNReal.ofReal (A_base ^ ((2 : ℝ) / 3)) * ENNReal.ofReal (Ti.card : ℝ) := by
      have hAT_nn : 0 ≤ A_base * (Ti.card : ℝ) ^ ((3 : ℝ) / 2) :=
        mul_nonneg hA_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hA23_nn : 0 ≤ A_base ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hA_nonneg _
      calc (∫⁻ x in W i, f x ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3)
          ≤ (ENNReal.ofReal (A_base * (Ti.card : ℝ) ^ ((3 : ℝ) / 2))) ^ ((2 : ℝ) / 3) :=
            ENNReal.rpow_le_rpow hint32 (by norm_num)
        _ = ENNReal.ofReal ((A_base * (Ti.card : ℝ) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg hAT_nn (by norm_num)]
        _ = ENNReal.ofReal (A_base ^ ((2 : ℝ) / 3) * (Ti.card : ℝ)) := by
            congr 1
            rw [Real.mul_rpow hA_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
              ← Real.rpow_mul (Nat.cast_nonneg _)]
            norm_num
        _ = ENNReal.ofReal (A_base ^ ((2 : ℝ) / 3)) * ENNReal.ofReal (Ti.card : ℝ) :=
            ENNReal.ofReal_mul hA23_nn
    have hvol_le : (volume (W i)) ^ ((1 : ℝ) / 3) ≤ (volume V) ^ ((1 : ℝ) / 3) :=
      ENNReal.rpow_le_rpow (measure_mono ((hWprop i).2.trans hVnp_sub)) (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
    exact hhold.trans (mul_le_mul' hpow23 hvol_le)
  have hsum_card : (∑ i : Fin N,
      ((T.filter fun p => |(U i (p.1 : Space 3)) 1| ≤ s ∧ |(U i (p.1 : Space 3)) 2| ≤ r).card : ℝ)) ≤
      C₁ * (s / r) * (T.card : ℝ) := by
    have hswap :
        (∑ i : Fin N,
          ((T.filter fun p => |(U i (p.1 : Space 3)) 1| ≤ s ∧ |(U i (p.1 : Space 3)) 2| ≤ r).card : ℝ)) =
        ∑ p ∈ T, ((Finset.univ.filter fun i : Fin N =>
          |(U i (p.1 : Space 3)) 1| ≤ s ∧ |(U i (p.1 : Space 3)) 2| ≤ r).card : ℝ) := by
      simp only [Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_comm]
    rw [hswap]
    calc ∑ p ∈ T, ((Finset.univ.filter fun i : Fin N =>
            |(U i (p.1 : Space 3)) 1| ≤ s ∧ |(U i (p.1 : Space 3)) 2| ≤ r).card : ℝ)
        ≤ ∑ _p ∈ T, (C₁ * (s / r)) := Finset.sum_le_sum fun p hp => hOverlap p hp
      _ = (T.card : ℝ) * (C₁ * (s / r)) := by simp
      _ = C₁ * (s / r) * (T.card : ℝ) := by ring
  let v : ℝ := (volume V).toReal
  have hv_nonneg : 0 ≤ v := ENNReal.toReal_nonneg
  have hv_eq : ENNReal.ofReal v = volume V := ENNReal.ofReal_toReal hVtop
  have hA23_nn : 0 ≤ A_base ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hA_nonneg _
  have hC1_nn : 0 ≤ C₁ * (s / r) * (T.card : ℝ) :=
    mul_nonneg (mul_nonneg hC₁.le (div_nonneg hs_pos.le hr_pos.le)) (Nat.cast_nonneg _)
  have hC2L_nn : 0 ≤ C₂ * L ^ 2 := mul_nonneg hC₂.le (sq_nonneg L)
  have hv13_nn : 0 ≤ v ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hv_nonneg _
  have hsum_int : ∑ i : Fin N, ∫⁻ x in W i, f x ≤
      ENNReal.ofReal (A_base ^ ((2 : ℝ) / 3) * (C₁ * (s / r) * (T.card : ℝ)) * v ^ ((1 : ℝ) / 3)) := by
    calc ∑ i : Fin N, ∫⁻ x in W i, f x
        ≤ ∑ i : Fin N, (ENNReal.ofReal (A_base ^ ((2 : ℝ) / 3)) *
            ENNReal.ofReal ((T.filter fun p =>
              |(U i (p.1 : Space 3)) 1| ≤ s ∧ |(U i (p.1 : Space 3)) 2| ≤ r).card : ℝ) *
            (volume V) ^ ((1 : ℝ) / 3)) := Finset.sum_le_sum fun i _ => hpiece i
      _ = ENNReal.ofReal (A_base ^ ((2 : ℝ) / 3)) *
            (∑ i : Fin N, ENNReal.ofReal ((T.filter fun p =>
              |(U i (p.1 : Space 3)) 1| ≤ s ∧ |(U i (p.1 : Space 3)) 2| ≤ r).card : ℝ)) *
            (volume V) ^ ((1 : ℝ) / 3) := by
            rw [← Finset.sum_mul, Finset.mul_sum]
      _ = ENNReal.ofReal (A_base ^ ((2 : ℝ) / 3)) *
            ENNReal.ofReal (∑ i : Fin N, ((T.filter fun p =>
              |(U i (p.1 : Space 3)) 1| ≤ s ∧ |(U i (p.1 : Space 3)) 2| ≤ r).card : ℝ)) *
            ENNReal.ofReal (v ^ ((1 : ℝ) / 3)) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
            rw [← hv_eq, ENNReal.ofReal_rpow_of_nonneg hv_nonneg (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)]
      _ ≤ ENNReal.ofReal (A_base ^ ((2 : ℝ) / 3)) *
            ENNReal.ofReal (C₁ * (s / r) * (T.card : ℝ)) *
            ENNReal.ofReal (v ^ ((1 : ℝ) / 3)) := by
            gcongr
      _ = ENNReal.ofReal (A_base ^ ((2 : ℝ) / 3) * (C₁ * (s / r) * (T.card : ℝ)) * v ^ ((1 : ℝ) / 3)) := by
            rw [← ENNReal.ofReal_mul hA23_nn, ← ENNReal.ofReal_mul (mul_nonneg hA23_nn hC1_nn)]
  have hchain :
      ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2) ≤
      ENNReal.ofReal ((C₂ * L ^ 2) * (A_base ^ ((2 : ℝ) / 3) *
        (C₁ * (s / r) * (T.card : ℝ)) * v ^ ((1 : ℝ) / 3))) := by
    refine hnonplany.trans (hMass.trans ?_)
    rw [ENNReal.ofReal_mul hC2L_nn]
    exact mul_le_mul_of_nonneg_left hsum_int zero_le
  have hreal : (T.card : ℝ) * (δ ^ η * δ ^ 2) / 2 ≤
      (C₂ * L ^ 2) * (A_base ^ ((2 : ℝ) / 3) * (C₁ * (s / r) * (T.card : ℝ)) * v ^ ((1 : ℝ) / 3)) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC2L_nn (mul_nonneg (mul_nonneg hA23_nn hC1_nn) hv13_nn))).mp hchain
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
  have hexp_le : 3 * η + 8 * κ + 4 * ζ + 4 * α ≤ ε'' := by
    dsimp [η, κ, ζ, ε'', Δ]; linarith
  have hfinal : C * δ ^ ε'' ≤ v :=
    real_vol_bound hC₀ hC₁ hC₂ hαpos hαle1 hζ hκ hδpos hδle1 hr_ge hr_le_s hs_le1
      hTpos hv_nonneg hexp_le hreal
  rw [← hv_eq]
  exact ENNReal.ofReal_le_ofReal hfinal

end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
