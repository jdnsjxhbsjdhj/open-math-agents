import OMAReductions.R_mo_265431_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of `OMA.R_mo_265431_R1_H4_R1_H3_R1.H1` to Centroid-Shift Lipschitz Bound and Volume Lower Bound

Decomposes uniform deterministic inner-radius stability into two modular steps:
- `H1`: Centroid-shift vs. volume-loss Lipschitz inequality for nested compact subsets of a ball.
- `H2`: Uniform deterministic volume lower bound for unit centroid-centered `δ`-near-disks.
-/

namespace OMA.R_mo_265431_R1_H4_R1_H3_R1_H1_R1

open OMA.S_mo_265431 MeasureTheory
open scoped ENNReal

private lemma continuous_rotateAbout (c : ℂ) (α : ℝ) : Continuous (rotateAbout c α) := by
  unfold rotateAbout
  fun_prop

private lemma isCompact_region {R : Set ℂ} (hK : IsCompact R) (θ : ℕ → ℝ) :
    ∀ n : ℕ, IsCompact (region R θ n)
  | 0 => hK
  | n + 1 => by
    have ih := isCompact_region hK θ n
    dsimp [region]
    split_ifs
    · exact ih.inter (ih.image (continuous_rotateAbout _ _))
    · exact isCompact_empty

private lemma region_antitone (R : Set ℂ) (θ : ℕ → ℝ) : Antitone (region R θ) := by
  refine antitone_nat_of_succ_le fun n => ?_
  dsimp [region]
  split_ifs
  · exact Set.inter_subset_left
  · exact Set.empty_subset _

private lemma norm_exp_real_mul_I (α : ℝ) : ‖Complex.exp ((α : ℂ) * Complex.I)‖ = 1 := by
  simp [Complex.norm_exp_ofReal_mul_I]

private lemma rotateAbout_neg_cancel (c : ℂ) (α : ℝ) (z : ℂ) :
    rotateAbout c α (rotateAbout c (-α) z) = z := by
  unfold rotateAbout
  have hexp : Complex.exp ((α : ℂ) * Complex.I) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    push_cast
    have h0 : (α : ℂ) * Complex.I + -(α : ℂ) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero]
  calc
    c + Complex.exp ((α : ℂ) * Complex.I) *
        (c + Complex.exp (((-α : ℝ) : ℂ) * Complex.I) * (z - c) - c)
      = c + (Complex.exp ((α : ℂ) * Complex.I) *
          Complex.exp (((-α : ℝ) : ℂ) * Complex.I)) * (z - c) := by ring
    _ = c + 1 * (z - c) := by rw [hexp]
    _ = z := by ring

private lemma dist_rotateAbout_center (c : ℂ) (α : ℝ) (z : ℂ) :
    dist (rotateAbout c α z) c = dist z c := by
  unfold rotateAbout
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_exp_real_mul_I, one_mul]

private lemma closedBall_subset_inter_rotateAbout {S : Set ℂ} {c : ℂ} {r : ℝ} (α : ℝ)
    (hball : Metric.closedBall c r ⊆ S) :
    Metric.closedBall c r ⊆ S ∩ rotateAbout c α '' S := by
  intro z hz
  refine ⟨hball hz, ?_⟩
  refine ⟨rotateAbout c (-α) z, hball ?_, rotateAbout_neg_cancel c α z⟩
  rw [Metric.mem_closedBall, dist_rotateAbout_center]
  exact hz

private lemma closedBall_shift_subset {c c' : ℂ} {r : ℝ} :
    Metric.closedBall c' (r - ‖c' - c‖) ⊆ Metric.closedBall c r := by
  intro z hz
  rw [Metric.mem_closedBall] at hz ⊢
  have htri : dist z c ≤ dist z c' + dist c' c := dist_triangle z c' c
  rw [dist_eq_norm c' c] at htri
  linarith

/-- Centroid-shift vs. volume-loss Lipschitz inequality for nested compact subsets of a ball. -/
def H1 : Prop :=
  ∀ (S S' : Set ℂ) (M : ℝ), 0 < M → IsCompact S → IsCompact S' →
    S' ⊆ S → S ⊆ Metric.closedBall (0 : ℂ) M → 0 < volume S' →
      ‖centroid S' - centroid S‖ ≤
        (2 * M / (volume S').toReal) * ((volume S).toReal - (volume S').toReal)

/-- Uniform deterministic volume lower bound for unit centroid-centered `δ`-near-disks. -/
def H2 : Prop :=
  ∃ (δ₀ C : ℝ), 0 < δ₀ ∧ 0 < C ∧
    ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ∀ R : Set ℂ, IsCompact R → Convex ℝ R →
        Metric.closedBall (0 : ℂ) 1 ⊆ R → R ⊆ Metric.closedBall (0 : ℂ) (1 + δ) →
        centroid R = 0 →
          ∀ (θ : ℕ → ℝ) (n : ℕ),
            ENNReal.ofReal (Real.pi * (1 - C * δ)) ≤ volume (region R θ n)

theorem main : H1 → H2 → OMA.R_mo_265431_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2
  rcases h2 with ⟨δ₁, C, hδ₁, hC, hVol⟩
  set δ₀ : ℝ := min δ₁ (min 1 (1 / (2 * C)))
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁ (lt_min zero_lt_one (by positivity))
  have hδ₀_le_δ₁ : δ₀ ≤ δ₁ := min_le_left _ _
  have hδ₀_le_one : δ₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h2Cδ₀ : 2 * C * δ₀ ≤ 1 := by
    have hle : δ₀ ≤ 1 / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
    have h2C : 0 < 2 * C := by positivity
    exact (le_div_iff₀' h2C).mp hle
  set K : ℝ := max 1 (8 * (3 + C))
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_ge : 8 * (3 + C) ≤ K := le_max_right _ _
  refine ⟨δ₀, K, hδ₀_pos, hK_ge1, ?_⟩
  intro δ hδ_pos hδ_le R hKR hCR hballR hsubR hcentR θ
  have hδ_le_δ₁ : δ ≤ δ₁ := hδ_le.trans hδ₀_le_δ₁
  have hδ_le_one : δ ≤ 1 := hδ_le.trans hδ₀_le_one
  have h2Cδ : 2 * C * δ ≤ 1 := by nlinarith
  have h1Cδ_ge : (1 / 2 : ℝ) ≤ 1 - C * δ := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hvol_lb : ∀ k : ℕ, ENNReal.ofReal (Real.pi * (1 - C * δ)) ≤ volume (region R θ k) :=
    fun k => hVol δ hδ_pos hδ_le_δ₁ R hKR hCR hballR hsubR hcentR θ k
  have hvol_fin : ∀ k : ℕ, volume (region R θ k) < ∞ :=
    fun k => (isCompact_region hKR θ k).measure_lt_top
  have hvol_pos : ∀ k : ℕ, 0 < volume (region R θ k) := by
    intro k
    have hpos_r : 0 < Real.pi * (1 - C * δ) := by positivity
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpos_r) (hvol_lb k)
  have hvol_toReal_lb : ∀ k : ℕ, Real.pi * (1 - C * δ) ≤ (volume (region R θ k)).toReal := by
    intro k
    have h1 := ENNReal.toReal_mono (hvol_fin k).ne (hvol_lb k)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hvol_toReal_half : ∀ k : ℕ, Real.pi / 2 ≤ (volume (region R θ k)).toReal := by
    intro k
    have h1 := hvol_toReal_lb k
    nlinarith
  have hreg_succ : ∀ k : ℕ,
      region R θ (k + 1) =
        region R θ k ∩ rotateAbout (centroid (region R θ k)) (θ k) '' region R θ k := by
    intro k
    dsimp only [region]
    rw [if_pos ⟨hvol_pos k, hvol_fin k⟩]
  have hball_ind : ∀ n : ℕ,
      Metric.closedBall (centroid (region R θ n))
        (1 - ∑ k ∈ Finset.range n, ‖centroid (region R θ (k + 1)) - centroid (region R θ k)‖) ⊆
        region R θ n := by
    intro n
    induction n with
    | zero =>
      simpa [region, hcentR] using hballR
    | succ n ih =>
      rw [Finset.sum_range_succ, ← sub_sub, hreg_succ n]
      exact closedBall_shift_subset.trans (closedBall_subset_inter_rotateAbout (θ n) ih)
  have hstep_bound : ∀ k : ℕ,
      ‖centroid (region R θ (k + 1)) - centroid (region R θ k)‖ ≤
        (8 / Real.pi) *
          ((volume (region R θ k)).toReal - (volume (region R θ (k + 1))).toReal) := by
    intro k
    have hSk_sub : region R θ k ⊆ Metric.closedBall (0 : ℂ) 2 := by
      refine (region_antitone R θ (Nat.zero_le k)).trans (hsubR.trans ?_)
      exact Metric.closedBall_subset_closedBall (by linarith)
    have hSk1_sub : region R θ (k + 1) ⊆ region R θ k :=
      region_antitone R θ (Nat.le_succ k)
    have hlip := h1 (region R θ k) (region R θ (k + 1)) 2 (by norm_num)
      (isCompact_region hKR θ k) (isCompact_region hKR θ (k + 1))
      hSk1_sub hSk_sub (hvol_pos (k + 1))
    have hdiff_nonneg :
        0 ≤ (volume (region R θ k)).toReal - (volume (region R θ (k + 1))).toReal := by
      have hle : volume (region R θ (k + 1)) ≤ volume (region R θ k) := measure_mono hSk1_sub
      have hle' := ENNReal.toReal_mono (hvol_fin k).ne hle
      linarith
    have hcoeff_le : 2 * 2 / (volume (region R θ (k + 1))).toReal ≤ 8 / Real.pi := by
      have hv_pos : 0 < (volume (region R θ (k + 1))).toReal := by
        linarith [hvol_toReal_half (k + 1)]
      rw [div_le_div_iff₀ hv_pos hpi_pos]
      linarith [hvol_toReal_half (k + 1)]
    exact hlip.trans (mul_le_mul_of_nonneg_right hcoeff_le hdiff_nonneg)
  intro n
  have hsum_le :
      ∑ k ∈ Finset.range n, ‖centroid (region R θ (k + 1)) - centroid (region R θ k)‖ ≤
        K * δ := by
    have h1 :
        ∑ k ∈ Finset.range n, ‖centroid (region R θ (k + 1)) - centroid (region R θ k)‖ ≤
          ∑ k ∈ Finset.range n,
            (8 / Real.pi) *
              ((volume (region R θ k)).toReal - (volume (region R θ (k + 1))).toReal) :=
      Finset.sum_le_sum fun k _ => hstep_bound k
    have htele :
        ∑ k ∈ Finset.range n,
          ((volume (region R θ k)).toReal - (volume (region R θ (k + 1))).toReal) =
          (volume R).toReal - (volume (region R θ n)).toReal := by
      simpa [region] using
        (Finset.sum_range_sub' (fun k => (volume (region R θ k)).toReal) n)
    have hvolR_le : (volume R).toReal ≤ Real.pi * (1 + δ) ^ 2 := by
      have hsub_vol : volume R ≤ volume (Metric.closedBall (0 : ℂ) (1 + δ)) :=
        measure_mono hsubR
      rw [Complex.volume_closedBall] at hsub_vol
      have hfin_ball : ENNReal.ofReal (1 + δ) ^ 2 * (NNReal.pi : ℝ≥0∞) ≠ ∞ := by
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
      have htoReal := ENNReal.toReal_mono hfin_ball hsub_vol
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith),
        ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm] at htoReal
      exact htoReal
    have hvolR_lin : (volume R).toReal ≤ Real.pi * (1 + 3 * δ) := by
      have hsq : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith
      nlinarith
    have hdiff_le :
        (volume R).toReal - (volume (region R θ n)).toReal ≤ Real.pi * (3 + C) * δ := by
      have hlb := hvol_toReal_lb n
      nlinarith
    have h8pi_nonneg : 0 ≤ 8 / Real.pi := by positivity
    calc
      ∑ k ∈ Finset.range n, ‖centroid (region R θ (k + 1)) - centroid (region R θ k)‖
        ≤ (8 / Real.pi) *
            ∑ k ∈ Finset.range n,
              ((volume (region R θ k)).toReal - (volume (region R θ (k + 1))).toReal) := by
          rw [Finset.mul_sum]; exact h1
      _ = (8 / Real.pi) * ((volume R).toReal - (volume (region R θ n)).toReal) := by
          rw [htele]
      _ ≤ (8 / Real.pi) * (Real.pi * (3 + C) * δ) :=
          mul_le_mul_of_nonneg_left hdiff_le h8pi_nonneg
      _ = 8 * (3 + C) * δ := by
          field_simp [hpi_pos.ne']
      _ ≤ K * δ := mul_le_mul_of_nonneg_right hK_ge hδ_pos.le
  exact (Metric.closedBall_subset_closedBall (by linarith)).trans (hball_ind n)

end OMA.R_mo_265431_R1_H4_R1_H3_R1_H1_R1
