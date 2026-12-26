import OMAReductions.R_mo_454107_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Complex-Gaussian Laplace-to-Laguerre Reduction of mo-454107.R1.H3

We reduce the existence of rapidly decaying Laguerre-Gaussian coefficients for a sharp
self-dual 2D Cohn-Elkies function (OMA.R_mo_454107_R1.H3) to three clean analytic pieces:
- H1: A uniform linear-in-k bound |L_k(u)| exp(-u/2) <= 3(k+1) on [0, infinity).
- H2: The complex-Gaussian Laguerre generating identity on the right half-plane Re(z) > 0:
      sum_{k=0}^inf (2/(z+1)) ((z-1)/(z+1))^k L_k(u) exp(-u/2) = exp(-z u / 2).
- H3: Existence of a complex-Gaussian Laplace kernel (w, z) on Re(z) > 0 whose real
      superposition g(u) and Fourier dual ghat(u) satisfy the sharp planar sign and
      normalization conditions.

The Fourier dual identity for (-1)^k follows from H2 by the involution z -> z^(-1) on
the right half-plane, and the weighted summability sum (k+1)^2 |c_k| < infinity follows
from the explicit geometric-series envelope ||z+1||^5 / (2 (Re z)^3).
-/

namespace OMA.R_mo_454107_R1_H3_R1

open MeasureTheory Real

/-- Standard Laguerre polynomial L_k(u), matching OMA.R_mo_454107_R1.H3. -/
private noncomputable def laguerre (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)

private lemma laguerre_zero (k : ℕ) : laguerre k 0 = 1 := by
  unfold laguerre
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · simp

private lemma hasSum_sq_succ_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * r ^ k) ((1 + r) / (1 - r) ^ 3) := by
  have hr_norm : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  have h1 := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hr_norm
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 hr_norm
  have hcomb := (h2.mul_left 2).sub h1
  have hfun : (fun k : ℕ => 2 * (↑((k + 2).choose 2) * r ^ k) - ↑((k + 1).choose 1) * r ^ k) =
      (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * r ^ k) := by
    ext k
    have hc1 : ((k + 1).choose 1 : ℝ) = (k : ℝ) + 1 := by
      simp
    have hc2_nat : 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := by
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ (k + 2) * (k + 2 - 1) := by
        simpa [Nat.mul_comm] using Nat.even_mul_pred_self (k + 2) |>.two_dvd
      have hmul := Nat.mul_div_cancel' hdvd
      simpa using hmul
    have hc2 : (2 : ℝ) * ((k + 2).choose 2 : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) := by
      exact_mod_cast hc2_nat
    rw [hc1]
    calc
      2 * (↑((k + 2).choose 2) * r ^ k) - ((k : ℝ) + 1) * r ^ k
          = (2 * ((k + 2).choose 2 : ℝ)) * r ^ k - ((k : ℝ) + 1) * r ^ k := by ring
      _ = (((k : ℝ) + 2) * ((k : ℝ) + 1)) * r ^ k - ((k : ℝ) + 1) * r ^ k := by rw [hc2]
      _ = ((k : ℝ) + 1) ^ 2 * r ^ k := by ring
  rw [hfun] at hcomb
  have hval : 2 * (1 / (1 - r) ^ (2 + 1)) - 1 / (1 - r) ^ (1 + 1) = (1 + r) / (1 - r) ^ 3 := by
    have hne : (1 - r) ≠ 0 := sub_ne_zero.mpr hr1.ne'
    field_simp [hne]
    ring
  rwa [hval] at hcomb

private lemma complex_laguerre_weight_bound {z : ℂ} (hz : 0 < z.re) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ‖(2 / (z + 1)) * ((z - 1) / (z + 1)) ^ k‖) ∧
    (∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * ‖(2 / (z + 1)) * ((z - 1) / (z + 1)) ^ k‖) ≤
      ‖z + 1‖ ^ 5 / (2 * z.re ^ 3) := by
  have hz1_pos : 0 < ‖z + 1‖ := by
    refine norm_pos_iff.mpr ?_
    intro h0
    have hre : (z + 1).re = 0 := by rw [h0]; simp
    simp at hre
    linarith
  have hsq_diff : ‖z + 1‖ ^ 2 - ‖z - 1‖ ^ 2 = 4 * z.re := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      Complex.sub_re, Complex.sub_im]
    ring
  set r : ℝ := ‖(z - 1) / (z + 1)‖
  have hr_eq : r = ‖z - 1‖ / ‖z + 1‖ := norm_div _ _
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := by
    rw [hr_eq, div_lt_one hz1_pos]
    have hsq_lt : ‖z - 1‖ ^ 2 < ‖z + 1‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (z - 1), norm_nonneg (z + 1)]
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1mr_ge : 2 * z.re / ‖z + 1‖ ^ 2 ≤ 1 - r := by
    have h1mr2 : 1 - r ^ 2 = 4 * z.re / ‖z + 1‖ ^ 2 := by
      rw [hr_eq, div_pow]
      have hne : ‖z + 1‖ ^ 2 ≠ 0 := (pow_pos hz1_pos 2).ne'
      field_simp [hne]
      linarith
    have hprod : (1 - r) * (1 + r) = 4 * z.re / ‖z + 1‖ ^ 2 := by
      linarith
    have hle2 : 1 + r ≤ 2 := by linarith
    have hmul : (1 - r) * (1 + r) ≤ (1 - r) * 2 := by nlinarith
    have h4 : 4 * z.re / ‖z + 1‖ ^ 2 = 2 * (2 * z.re / ‖z + 1‖ ^ 2) := by ring
    linarith
  have hsum_r := hasSum_sq_succ_mul_pow hr0 hr1
  have hterm_eq : (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * ‖(2 / (z + 1)) * ((z - 1) / (z + 1)) ^ k‖) =
      (fun k : ℕ => (2 / ‖z + 1‖) * (((k : ℝ) + 1) ^ 2 * r ^ k)) := by
    ext k
    rw [norm_mul, norm_div, norm_pow]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    ring
  rw [hterm_eq]
  refine ⟨hsum_r.summable.mul_left _, ?_⟩
  rw [tsum_mul_left, hsum_r.tsum_eq]
  have hlow_pos : 0 < 2 * z.re / ‖z + 1‖ ^ 2 := by positivity
  have hpow_le : (2 * z.re / ‖z + 1‖ ^ 2) ^ 3 ≤ (1 - r) ^ 3 :=
    pow_le_pow_left₀ hlow_pos.le h1mr_ge 3
  have hfrac_le : (1 + r) / (1 - r) ^ 3 ≤ 2 / (2 * z.re / ‖z + 1‖ ^ 2) ^ 3 := by
    calc
      (1 + r) / (1 - r) ^ 3 ≤ 2 / (1 - r) ^ 3 := by
        gcongr
        linarith
      _ ≤ 2 / (2 * z.re / ‖z + 1‖ ^ 2) ^ 3 := by
        gcongr
  have hsimp : (2 / ‖z + 1‖) * (2 / (2 * z.re / ‖z + 1‖ ^ 2) ^ 3) =
      ‖z + 1‖ ^ 5 / (2 * z.re ^ 3) := by
    have hne1 : ‖z + 1‖ ≠ 0 := hz1_pos.ne'
    have hne2 : z.re ≠ 0 := hz.ne'
    field_simp [hne1, hne2]
  calc
    (2 / ‖z + 1‖) * ((1 + r) / (1 - r) ^ 3)
        ≤ (2 / ‖z + 1‖) * (2 / (2 * z.re / ‖z + 1‖ ^ 2) ^ 3) := by gcongr
    _ = ‖z + 1‖ ^ 5 / (2 * z.re ^ 3) := hsimp

private lemma dual_generating_identity
    (hgen : ∀ (z : ℂ) (u : ℝ), 0 < z.re → 0 ≤ u →
      HasSum
        (fun k : ℕ =>
          (2 / (z + 1)) * ((z - 1) / (z + 1)) ^ k * ((laguerre k u * Real.exp (-(u / 2)) : ℝ) : ℂ))
        (Complex.exp (-(z * (u : ℂ) / 2))))
    {z : ℂ} (hz : 0 < z.re) {u : ℝ} (hu : 0 ≤ u) :
    HasSum
      (fun k : ℕ =>
        ((-1 : ℝ) ^ k : ℂ) * (2 / (z + 1)) * ((z - 1) / (z + 1)) ^ k *
          ((laguerre k u * Real.exp (-(u / 2)) : ℝ) : ℂ))
      ((1 / z) * Complex.exp (-((u : ℂ) / (2 * z)))) := by
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0] at hz
    simp at hz
  have hz1_ne : z + 1 ≠ 0 := by
    intro h0
    have hre : (z + 1).re = 0 := by rw [h0]; simp
    simp at hre
    linarith
  have hinv_re : 0 < (z⁻¹).re := by
    rw [Complex.inv_re]
    have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz_ne
    exact div_pos hz hns
  have hinv := hgen z⁻¹ u hinv_re hu
  have hmul := hinv.mul_left (1 / z)
  have h1z_ne : 1 + z ≠ 0 := by rwa [add_comm]
  have hzinv1 : z⁻¹ + 1 ≠ 0 := by
    intro h0
    have hre : (z⁻¹ + 1).re = 0 := by rw [h0]; simp
    rw [Complex.add_re, Complex.one_re] at hre
    linarith
  have hfun : (fun k : ℕ =>
      (1 / z) * ((2 / (z⁻¹ + 1)) * ((z⁻¹ - 1) / (z⁻¹ + 1)) ^ k *
        ((laguerre k u * Real.exp (-(u / 2)) : ℝ) : ℂ))) =
      (fun k : ℕ =>
        ((-1 : ℝ) ^ k : ℂ) * (2 / (z + 1)) * ((z - 1) / (z + 1)) ^ k *
          ((laguerre k u * Real.exp (-(u / 2)) : ℝ) : ℂ)) := by
    ext k
    have h1 : (1 / z) * (2 / (z⁻¹ + 1)) = 2 / (z + 1) := by
      field_simp [hz_ne, hz1_ne, h1z_ne, hzinv1]
      ring
    have h2 : (z⁻¹ - 1) / (z⁻¹ + 1) = -((z - 1) / (z + 1)) := by
      field_simp [hz_ne, hz1_ne, h1z_ne, hzinv1]
      ring
    rw [h2, neg_eq_neg_one_mul, mul_pow]
    calc
      1 / z * (2 / (z⁻¹ + 1) * ((-1) ^ k * ((z - 1) / (z + 1)) ^ k) *
          ↑(laguerre k u * Real.exp (-(u / 2))))
          = ((1 / z) * (2 / (z⁻¹ + 1))) * ((-1) ^ k * ((z - 1) / (z + 1)) ^ k) *
              ↑(laguerre k u * Real.exp (-(u / 2))) := by ring
      _ = (2 / (z + 1)) * ((-1) ^ k * ((z - 1) / (z + 1)) ^ k) *
            ↑(laguerre k u * Real.exp (-(u / 2))) := by rw [h1]
      _ = ((-1 : ℝ) ^ k : ℂ) * (2 / (z + 1)) * ((z - 1) / (z + 1)) ^ k *
            ↑(laguerre k u * Real.exp (-(u / 2))) := by push_cast; ring
  have harg : -(z⁻¹ * (u : ℂ) / 2) = -((u : ℂ) / (2 * z)) := by
    field_simp [hz_ne]
  have hmul' : HasSum
      (fun k : ℕ =>
        (1 / z) * ((2 / (z⁻¹ + 1)) * ((z⁻¹ - 1) / (z⁻¹ + 1)) ^ k *
          ((laguerre k u * Real.exp (-(u / 2)) : ℝ) : ℂ)))
      ((1 / z) * Complex.exp (-((u : ℂ) / (2 * z)))) := by
    simpa [harg] using hmul
  rwa [hfun] at hmul'

/-- H1: Uniform polynomial bound |L_k(u)| exp(-u/2) <= 3(k+1) for all k and u >= 0. -/
def H1 : Prop :=
  let L : ℕ → ℝ → ℝ := fun k u =>
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)
  ∀ (k : ℕ) (u : ℝ), 0 ≤ u → |L k u| * Real.exp (-(u / 2)) ≤ 3 * ((k : ℝ) + 1)

/-- H2: Complex-Gaussian Laguerre generating identity on Re(z) > 0, u >= 0. -/
def H2 : Prop :=
  let L : ℕ → ℝ → ℝ := fun k u =>
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)
  ∀ (z : ℂ) (u : ℝ), 0 < z.re → 0 ≤ u →
    HasSum
      (fun k : ℕ =>
        (2 / (z + 1)) * ((z - 1) / (z + 1)) ^ k * ((L k u * Real.exp (-(u / 2)) : ℝ) : ℂ))
      (Complex.exp (-(z * (u : ℂ) / 2)))

/-- H3: Existence of a sharp complex-Gaussian Laplace certificate for the hexagonal lattice. -/
def H3 : Prop :=
  ∃ w z : ℝ → ℂ,
    AEStronglyMeasurable w volume ∧
    AEStronglyMeasurable z volume ∧
    (∀ t : ℝ, 0 < (z t).re) ∧
    Integrable (fun t : ℝ => ‖w t‖ * ‖z t + 1‖ ^ 5 / (z t).re ^ 3) ∧
    (∫ t : ℝ, (w t).re) = 1 ∧
    (∫ t : ℝ, (w t / z t).re) = 1 ∧
    (∀ u : ℝ, 4 * Real.pi / Real.sqrt 3 ≤ u →
      (∫ t : ℝ, (w t * Complex.exp (-(z t * (u : ℂ) / 2))).re) ≤ 0) ∧
    (∀ u : ℝ, 0 ≤ u →
      0 ≤ (∫ t : ℝ, (w t / z t * Complex.exp (-((u : ℂ) / (2 * z t)))).re))

theorem main : H1 → H2 → H3 → OMA.R_mo_454107_R1.H3 := by
  intro hH1 hH2 hH3
  rcases hH3 with ⟨w, z, hw_meas, hz_meas, hz_re, hM_int, hval0, hfval0, hle, hge⟩
  let M : ℝ → ℝ := fun t => ‖w t‖ * ‖z t + 1‖ ^ 5 / (z t).re ^ 3
  let coeff : ℕ → ℝ → ℝ := fun k t =>
    (w t * (2 / (z t + 1)) * ((z t - 1) / (z t + 1)) ^ k).re
  let c : ℕ → ℝ := fun k => ∫ t : ℝ, coeff k t
  have hM_nonneg : ∀ t : ℝ, 0 ≤ M t := fun t => by
    dsimp [M]
    have hre := hz_re t
    positivity
  have hcoeff_meas : ∀ k : ℕ, AEStronglyMeasurable (coeff k) volume := by
    intro k
    have hz1 : AEMeasurable (fun t => z t + 1) volume :=
      hz_meas.aemeasurable.add aemeasurable_const
    have hzm1 : AEMeasurable (fun t => z t - 1) volume :=
      hz_meas.aemeasurable.sub aemeasurable_const
    have hq1 : AEMeasurable (fun t => (2 : ℂ) / (z t + 1)) volume :=
      aemeasurable_const.div hz1
    have hq2 : AEMeasurable (fun t => ((z t - 1) / (z t + 1)) ^ k) volume :=
      (hzm1.div hz1).pow_const k
    have hprod : AEMeasurable
        (fun t => w t * (2 / (z t + 1)) * ((z t - 1) / (z t + 1)) ^ k) volume :=
      (hw_meas.aemeasurable.mul hq1).mul hq2
    exact Complex.continuous_re.comp_aestronglyMeasurable hprod.aestronglyMeasurable
  have hpt_sum_le : ∀ (N : ℕ) (t : ℝ),
      ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 * ‖coeff k t‖ ≤ M t := by
    intro N t
    obtain ⟨hsum_z, hle_z⟩ := complex_laguerre_weight_bound (hz_re t)
    have hterm_le : ∀ k : ℕ,
        ((k : ℝ) + 1) ^ 2 * ‖coeff k t‖ ≤
          ‖w t‖ * (((k : ℝ) + 1) ^ 2 * ‖(2 / (z t + 1)) * ((z t - 1) / (z t + 1)) ^ k‖) := by
      intro k
      have hre_le : ‖coeff k t‖ ≤ ‖w t * (2 / (z t + 1)) * ((z t - 1) / (z t + 1)) ^ k‖ := by
        simpa [coeff, Real.norm_eq_abs] using
          Complex.abs_re_le_norm (w t * (2 / (z t + 1)) * ((z t - 1) / (z t + 1)) ^ k)
      calc
        ((k : ℝ) + 1) ^ 2 * ‖coeff k t‖
            ≤ ((k : ℝ) + 1) ^ 2 * ‖w t * (2 / (z t + 1)) * ((z t - 1) / (z t + 1)) ^ k‖ := by
              gcongr
        _ = ‖w t‖ * (((k : ℝ) + 1) ^ 2 * ‖(2 / (z t + 1)) * ((z t - 1) / (z t + 1)) ^ k‖) := by
              rw [mul_assoc, norm_mul]
              ring
    calc
      ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ 2 * ‖coeff k t‖
          ≤ ∑ k ∈ Finset.range N,
              ‖w t‖ * (((k : ℝ) + 1) ^ 2 * ‖(2 / (z t + 1)) * ((z t - 1) / (z t + 1)) ^ k‖) :=
            Finset.sum_le_sum fun k _ => hterm_le k
      _ ≤ ∑' k : ℕ,
            ‖w t‖ * (((k : ℝ) + 1) ^ 2 * ‖(2 / (z t + 1)) * ((z t - 1) / (z t + 1)) ^ k‖) := by
            exact Summable.sum_le_tsum (Finset.range N) (fun k _ => by positivity) (hsum_z.mul_left _)
      _ = ‖w t‖ * ∑' k : ℕ,
            ((k : ℝ) + 1) ^ 2 * ‖(2 / (z t + 1)) * ((z t - 1) / (z t + 1)) ^ k‖ := tsum_mul_left
      _ ≤ ‖w t‖ * (‖z t + 1‖ ^ 5 / (2 * (z t).re ^ 3)) := by gcongr
      _ ≤ ‖w t‖ * (‖z t + 1‖ ^ 5 / (z t).re ^ 3) := by
            have hre := hz_re t
            have hhalf : ‖z t + 1‖ ^ 5 / (2 * (z t).re ^ 3) ≤ ‖z t + 1‖ ^ 5 / (z t).re ^ 3 := by
              have hdiv : ‖z t + 1‖ ^ 5 / (2 * (z t).re ^ 3) =
                  (1 / 2) * (‖z t + 1‖ ^ 5 / (z t).re ^ 3) := by ring
              rw [hdiv]
              have hnn : 0 ≤ ‖z t + 1‖ ^ 5 / (z t).re ^ 3 := by positivity
              linarith
            gcongr
      _ = M t := by dsimp [M]; ring
  have hsingle_le : ∀ (k : ℕ) (t : ℝ), ((k : ℝ) + 1) ^ 2 * ‖coeff k t‖ ≤ M t := by
    intro k t
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    calc
      ((k : ℝ) + 1) ^ 2 * ‖coeff k t‖
          ≤ ∑ j ∈ Finset.range (k + 1), ((j : ℝ) + 1) ^ 2 * ‖coeff j t‖ :=
            Finset.single_le_sum (f := fun j : ℕ => ((j : ℝ) + 1) ^ 2 * ‖coeff j t‖)
              (fun j _ => by positivity) hmem
      _ ≤ M t := hpt_sum_le (k + 1) t
  have hcoeff_int : ∀ k : ℕ, Integrable (coeff k) volume := by
    intro k
    refine hM_int.mono' (hcoeff_meas k) (Filter.Eventually.of_forall fun t => ?_)
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    calc
      ‖coeff k t‖ = 1 * ‖coeff k t‖ := (one_mul _).symm
      _ ≤ ((k : ℝ) + 1) ^ 2 * ‖coeff k t‖ := by gcongr
      _ ≤ M t := hsingle_le k t
  have hwt_int_sum : Summable (fun k : ℕ => ∫ t : ℝ, ((k : ℝ) + 1) ^ 2 * ‖coeff k t‖) := by
    refine summable_of_sum_range_le (c := ∫ t : ℝ, M t)
      (fun k => integral_nonneg fun t => by positivity) fun N => ?_
    have hint_k : ∀ k ∈ Finset.range N,
        Integrable (fun t : ℝ => ((k : ℝ) + 1) ^ 2 * ‖coeff k t‖) volume :=
      fun k _ => (hcoeff_int k).norm.const_mul _
    rw [← integral_finsetSum _ hint_k]
    exact integral_mono (integrable_finsetSum _ hint_k) hM_int (hpt_sum_le N)
  have hc_sum : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * |c k|) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hwt_int_sum
    have hnorm : |c k| ≤ ∫ t : ℝ, ‖coeff k t‖ := by
      simpa [c, Real.norm_eq_abs] using norm_integral_le_integral_norm (coeff k)
    calc
      ((k : ℝ) + 1) ^ 2 * |c k|
          ≤ ((k : ℝ) + 1) ^ 2 * ∫ t : ℝ, ‖coeff k t‖ := by gcongr
      _ = ∫ t : ℝ, ((k : ℝ) + 1) ^ 2 * ‖coeff k t‖ := (integral_const_mul _ _).symm
  have hH2' : ∀ (z0 : ℂ) (u : ℝ), 0 < z0.re → 0 ≤ u →
      HasSum
        (fun k : ℕ =>
          (2 / (z0 + 1)) * ((z0 - 1) / (z0 + 1)) ^ k *
            ((laguerre k u * Real.exp (-(u / 2)) : ℝ) : ℂ))
        (Complex.exp (-(z0 * (u : ℂ) / 2))) := by
    intro z0 u hz0 hu
    simpa [laguerre] using hH2 z0 u hz0 hu
  have hg_eval : ∀ u : ℝ, 0 ≤ u →
      (∑' k : ℕ, c k * laguerre k u * Real.exp (-(u / 2))) =
        ∫ t : ℝ, (w t * Complex.exp (-(z t * (u : ℂ) / 2))).re := by
    intro u hu
    let F : ℕ → ℝ → ℝ := fun k t => coeff k t * (laguerre k u * Real.exp (-(u / 2)))
    have hF_int : ∀ k : ℕ, Integrable (F k) volume :=
      fun k => (hcoeff_int k).mul_const _
    have hF_norm_sum : Summable (fun k : ℕ => ∫ t : ℝ, ‖F k t‖) := by
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun t => norm_nonneg _)
        (fun k => ?_) (hwt_int_sum.mul_left 3)
      have hL_le : |laguerre k u * Real.exp (-(u / 2))| ≤ 3 * ((k : ℝ) + 1) ^ 2 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 := hH1 k u hu
        have hk : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
        dsimp [laguerre]
        linarith
      have hpt : ∀ t : ℝ, ‖F k t‖ ≤ 3 * (((k : ℝ) + 1) ^ 2 * ‖coeff k t‖) := by
        intro t
        dsimp [F]
        rw [abs_mul]
        calc
          |coeff k t| * |laguerre k u * Real.exp (-(u / 2))|
              ≤ |coeff k t| * (3 * ((k : ℝ) + 1) ^ 2) := by gcongr
          _ = 3 * (((k : ℝ) + 1) ^ 2 * |coeff k t|) := by ring
      calc
        ∫ t : ℝ, ‖F k t‖
            ≤ ∫ t : ℝ, 3 * (((k : ℝ) + 1) ^ 2 * ‖coeff k t‖) :=
              integral_mono (hF_int k).norm (((hcoeff_int k).norm.const_mul _).const_mul 3) hpt
        _ = 3 * ∫ t : ℝ, ((k : ℝ) + 1) ^ 2 * ‖coeff k t‖ := integral_const_mul _ _
    have hhas := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
    have hterm_eq : (fun k : ℕ => ∫ t : ℝ, F k t) =
        (fun k : ℕ => c k * laguerre k u * Real.exp (-(u / 2))) := by
      ext k
      dsimp [F, c]
      rw [integral_mul_const]
      ring
    have hpt_sum : ∀ t : ℝ, (∑' k : ℕ, F k t) = (w t * Complex.exp (-(z t * (u : ℂ) / 2))).re := by
      intro t
      have hgen := (hH2' (z t) u (hz_re t) hu).mul_left (w t)
      have hre_has := Complex.reCLM.hasSum hgen
      have hre_eq : (fun k : ℕ =>
          Complex.reCLM (w t * ((2 / (z t + 1)) * ((z t - 1) / (z t + 1)) ^ k *
            ((laguerre k u * Real.exp (-(u / 2)) : ℝ) : ℂ)))) = (fun k : ℕ => F k t) := by
        ext k
        dsimp [F, coeff]
        have hassoc : w t * ((2 / (z t + 1)) * ((z t - 1) / (z t + 1)) ^ k *
            ↑(laguerre k u * Real.exp (-(u / 2)))) =
            (w t * (2 / (z t + 1)) * ((z t - 1) / (z t + 1)) ^ k) *
              ↑(laguerre k u * Real.exp (-(u / 2))) := by ring
        rw [hassoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hre_has' : HasSum (fun k : ℕ => F k t)
          (w t * Complex.exp (-(z t * (u : ℂ) / 2))).re := by
        rw [hre_eq, Complex.reCLM_apply] at hre_has
        exact hre_has
      exact hre_has'.tsum_eq
    rw [← hterm_eq, hhas.tsum_eq]
    congr 1 with t
    exact hpt_sum t
  have hgh_eval : ∀ u : ℝ, 0 ≤ u →
      (∑' k : ℕ, (-1 : ℝ) ^ k * c k * laguerre k u * Real.exp (-(u / 2))) =
        ∫ t : ℝ, (w t / z t * Complex.exp (-((u : ℂ) / (2 * z t)))).re := by
    intro u hu
    let F : ℕ → ℝ → ℝ := fun k t =>
      (-1 : ℝ) ^ k * coeff k t * (laguerre k u * Real.exp (-(u / 2)))
    have hF_int : ∀ k : ℕ, Integrable (F k) volume :=
      fun k => ((hcoeff_int k).const_mul _).mul_const _
    have hF_norm_sum : Summable (fun k : ℕ => ∫ t : ℝ, ‖F k t‖) := by
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun t => norm_nonneg _)
        (fun k => ?_) (hwt_int_sum.mul_left 3)
      have hL_le : |laguerre k u * Real.exp (-(u / 2))| ≤ 3 * ((k : ℝ) + 1) ^ 2 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have h1 := hH1 k u hu
        have hk : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
        dsimp [laguerre]
        linarith
      have hpt : ∀ t : ℝ, ‖F k t‖ ≤ 3 * (((k : ℝ) + 1) ^ 2 * ‖coeff k t‖) := by
        intro t
        dsimp [F]
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        calc
          |coeff k t| * |laguerre k u * Real.exp (-(u / 2))|
              ≤ |coeff k t| * (3 * ((k : ℝ) + 1) ^ 2) := by gcongr
          _ = 3 * (((k : ℝ) + 1) ^ 2 * |coeff k t|) := by ring
      calc
        ∫ t : ℝ, ‖F k t‖
            ≤ ∫ t : ℝ, 3 * (((k : ℝ) + 1) ^ 2 * ‖coeff k t‖) :=
              integral_mono (hF_int k).norm (((hcoeff_int k).norm.const_mul _).const_mul 3) hpt
        _ = 3 * ∫ t : ℝ, ((k : ℝ) + 1) ^ 2 * ‖coeff k t‖ := integral_const_mul _ _
    have hhas := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
    have hterm_eq : (fun k : ℕ => ∫ t : ℝ, F k t) =
        (fun k : ℕ => (-1 : ℝ) ^ k * c k * laguerre k u * Real.exp (-(u / 2))) := by
      ext k
      dsimp [F, c]
      rw [integral_mul_const, integral_const_mul]
      ring
    have hpt_sum : ∀ t : ℝ,
        (∑' k : ℕ, F k t) = (w t / z t * Complex.exp (-((u : ℂ) / (2 * z t)))).re := by
      intro t
      have hgen := (dual_generating_identity hH2' (hz_re t) hu).mul_left (w t)
      have hre_has := Complex.reCLM.hasSum hgen
      have hre_eq : (fun k : ℕ =>
          Complex.reCLM (w t * (((-1 : ℝ) ^ k : ℂ) * (2 / (z t + 1)) *
            ((z t - 1) / (z t + 1)) ^ k * ((laguerre k u * Real.exp (-(u / 2)) : ℝ) : ℂ)))) =
          (fun k : ℕ => F k t) := by
        ext k
        dsimp [F, coeff]
        have hassoc : w t * (((-1 : ℝ) ^ k : ℂ) * (2 / (z t + 1)) *
            ((z t - 1) / (z t + 1)) ^ k * ↑(laguerre k u * Real.exp (-(u / 2)))) =
            (w t * (2 / (z t + 1)) * ((z t - 1) / (z t + 1)) ^ k) *
              ↑(((-1 : ℝ) ^ k) * (laguerre k u * Real.exp (-(u / 2)))) := by
          push_cast
          ring
        rw [hassoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have htarget : w t * ((1 / z t) * Complex.exp (-((u : ℂ) / (2 * z t)))) =
          w t / z t * Complex.exp (-((u : ℂ) / (2 * z t))) := by ring
      have hre_has' : HasSum (fun k : ℕ => F k t)
          (w t / z t * Complex.exp (-((u : ℂ) / (2 * z t)))).re := by
        rw [hre_eq, Complex.reCLM_apply, htarget] at hre_has
        exact hre_has
      exact hre_has'.tsum_eq
    rw [← hterm_eq, hhas.tsum_eq]
    congr 1 with t
    exact hpt_sum t
  refine ⟨c, hc_sum, ?_, ?_, ?_, ?_⟩
  · have h0 := hg_eval 0 le_rfl
    simp only [laguerre_zero, mul_one, zero_div, neg_zero, Real.exp_zero,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h0
    exact h0.trans hval0
  · have h0 := hgh_eval 0 le_rfl
    simp only [laguerre_zero, mul_one, zero_div, neg_zero, Real.exp_zero,
      Complex.ofReal_zero, Complex.exp_zero] at h0
    exact h0.trans hfval0
  · intro u hu
    have hu0 : 0 ≤ u := le_trans (by positivity) hu
    have hev := hg_eval u hu0
    simpa [laguerre] using hev.le.trans (hle u hu)
  · intro u hu
    have hev := hgh_eval u hu
    simpa [laguerre] using (hge u hu).trans hev.symm.le

end OMA.R_mo_454107_R1_H3_R1
