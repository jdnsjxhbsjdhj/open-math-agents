import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of R1.H1: unconditional quantitative persistence of well-separated,
well-conditioned Maxwell equilibria under site perturbations of radius
rho = r / (C0 * M^2), via Newton contraction and Banach fixed point theorem.
-/

namespace OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H1

open Arxiv.«2607.27197» Filter InnerProductSpace Metric Set
open scoped Topology Gradient RealInnerProductSpace BigOperators NNReal

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def K (v : E) : E := (‖v‖ ^ 3)⁻¹ • v

noncomputable def dK (v : E) : E →L[ℝ] E :=
  (‖v‖ ^ 3)⁻¹ • (ContinuousLinearMap.id ℝ E - (3 / ‖v‖ ^ 2) • (innerSL ℝ v).smulRight v)

noncomputable def field {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (y : E) : E :=
  ∑ j, (q j / ‖y - a j‖ ^ 3) • (y - a j)

noncomputable def dField {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) : E →L[ℝ] E :=
  ∑ j, q j • dK (x - a j)

lemma field_eq_sum_K {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (y : E) :
    field q a y = ∑ j, q j • K (y - a j) := by
  simp only [field, K, smul_smul, div_eq_mul_inv]

lemma grad_zero {V : E → ℝ} {x : E} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ _).map_eq_zero_iff.symm

lemma dist_derivative (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => dist y a) ((dist x a)⁻¹ • innerSL ℝ (x - a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : HasFDerivAt (fun y : E => ‖y - a‖ ^ 2) (2 • innerSL ℝ (x - a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

noncomputable def dCharge (q : ℝ) (a x : E) : E →L[ℝ] ℝ :=
  (-q / dist x a ^ 3) • innerSL ℝ (x - a)

lemma charge_derivative (q : ℝ) (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a) (dCharge q a x) x := by
  have hn : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hd := dist_derivative a x h
  convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q using 1
  dsimp [dCharge]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

lemma deriv_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = (innerSL ℝ) (-field q a x) := by
  have hpot : fderiv ℝ (potential q a) x = ∑ j, dCharge (q j) (a j) x :=
    (HasFDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => charge_derivative (q j) (a j) x (hx j))).fderiv
  rw [hpot, field_eq_sum_K, map_neg, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [dCharge, K, map_smul, smul_smul, dist_eq_norm, div_eq_mul_inv]

lemma mem_eq {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ (∀ j, x ≠ a j) ∧ field q a x = 0 := by
  change (x ∉ Set.range a ∧ _) ↔ _
  have haway : x ∉ Set.range a ↔ ∀ j, x ≠ a j := by simp [eq_comm]
  rw [haway]
  apply and_congr_right
  intro hx
  rw [grad_zero, deriv_force q a hx]
  change (toDual ℝ E) (-field q a x) = 0 ↔ _
  simp

lemma hasFDerivAt_norm_sq' (v : E) :
    HasFDerivAt (fun y : E => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ v) v := by
  simpa [← Nat.cast_smul_eq_nsmul ℝ] using (hasFDerivAt_id v).norm_sq

lemma hasFDerivAt_norm' {v : E} (hv : v ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖) (‖v‖⁻¹ • innerSL ℝ v) v := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hs := (hasFDerivAt_norm_sq' v).sqrt (pow_ne_zero 2 hn)
  convert! hs using 1
  · funext y
    exact (Real.sqrt_sq (norm_nonneg y)).symm
  · ext w
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, Real.sqrt_sq (norm_nonneg v)]
    field_simp
    ring

lemma hasFDerivAt_K {v : E} (hv : v ≠ 0) : HasFDerivAt K (dK v) v := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have h1 := (hasFDerivAt_norm' hv).pow 3
  have h2 := (hasDerivAt_inv (pow_ne_zero 3 hn)).comp_hasFDerivAt v h1
  have h3 := h2.smul (hasFDerivAt_id v)
  convert! h3 using 1
  apply ContinuousLinearMap.ext
  intro w
  simp only [dK, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.add_apply, innerSL_apply_apply,
    Function.comp_apply, id_eq, nsmul_eq_mul, Nat.cast_ofNat]
  rw [sub_eq_add_neg, smul_add, smul_neg]
  simp only [smul_smul, ← neg_smul]
  congr 1
  congr 1
  simp only [show (3 - 1 : ℕ) = 2 from rfl, smul_eq_mul]
  field_simp [hn]

lemma hasFDerivAt_field {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) : HasFDerivAt (field q a) (dField q a x) x := by
  have heq : field q a = fun y => ∑ j, q j • K (y - a j) := funext (field_eq_sum_K q a)
  rw [heq]
  unfold dField
  apply HasFDerivAt.fun_sum
  intro j _
  have hsub : HasFDerivAt (fun y : E => y - a j) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const (a j)
  have hcomp := (hasFDerivAt_K (sub_ne_zero.mpr (hx j))).comp x hsub
  have hsmul : HasFDerivAt (fun y : E => q j • K (y - a j))
      (q j • ((dK (x - a j)).comp (ContinuousLinearMap.id ℝ E))) x :=
    hcomp.const_smul (q j)
  simpa using hsmul

/- Section 2: Elementary Lipschitz bounds for K and dK on half-balls -/

lemma norm_in_half_ball {v₀ v : E} (hv₀ : v₀ ≠ 0)
    (hv : v ∈ Metric.closedBall v₀ (‖v₀‖ / 2)) :
    ‖v₀‖ / 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 3 * ‖v₀‖ / 2 ∧ v ≠ 0 := by
  have hd : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  have hdist : ‖v - v₀‖ ≤ ‖v₀‖ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
  have h1 : ‖v₀‖ - ‖v‖ ≤ ‖v - v₀‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le v₀ v
  have h2 : ‖v‖ - ‖v₀‖ ≤ ‖v - v₀‖ := norm_sub_norm_le v v₀
  exact ⟨by linarith, by linarith, norm_pos_iff.mp (by linarith)⟩

lemma norm_dK_le {v : E} (hv : v ≠ 0) : ‖dK v‖ ≤ 4 / ‖v‖ ^ 3 := by
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  simp only [dK, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hr 3))]
  have hinner : |⟪v, w⟫| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
  have hsub : ‖w - (3 / ‖v‖ ^ 2) • (⟪v, w⟫ • v)‖ ≤ 4 * ‖w‖ := by
    calc ‖w - (3 / ‖v‖ ^ 2) • (⟪v, w⟫ • v)‖
        ≤ ‖w‖ + ‖(3 / ‖v‖ ^ 2) • (⟪v, w⟫ • v)‖ := norm_sub_le _ _
      _ = ‖w‖ + (3 / ‖v‖ ^ 2) * (|⟪v, w⟫| * ‖v‖) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (by positivity : (0 : ℝ) < 3 / ‖v‖ ^ 2)]
      _ ≤ ‖w‖ + (3 / ‖v‖ ^ 2) * ((‖v‖ * ‖w‖) * ‖v‖) := by gcongr
      _ = 4 * ‖w‖ := by field_simp [hr.ne']; ring
  calc (‖v‖ ^ 3)⁻¹ * ‖w - (3 / ‖v‖ ^ 2) • (⟪v, w⟫ • v)‖
      ≤ (‖v‖ ^ 3)⁻¹ * (4 * ‖w‖) := by gcongr
    _ = 4 / ‖v‖ ^ 3 * ‖w‖ := by ring

lemma K_lipschitz_on_half_ball {v₀ v₁ v₂ : E} (hv₀ : v₀ ≠ 0)
    (h1 : v₁ ∈ Metric.closedBall v₀ (‖v₀‖ / 2))
    (h2 : v₂ ∈ Metric.closedBall v₀ (‖v₀‖ / 2)) :
    ‖K v₁ - K v₂‖ ≤ (32 / ‖v₀‖ ^ 3) * ‖v₁ - v₂‖ := by
  have hd : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  have hconv : Convex ℝ (Metric.closedBall v₀ (‖v₀‖ / 2)) := convex_closedBall v₀ (‖v₀‖ / 2)
  have hf : ∀ v ∈ Metric.closedBall v₀ (‖v₀‖ / 2),
      HasFDerivWithinAt K (dK v) (Metric.closedBall v₀ (‖v₀‖ / 2)) v := by
    intro v hv
    exact (hasFDerivAt_K (norm_in_half_ball hv₀ hv).2.2).hasFDerivWithinAt
  have hbd : ∀ v ∈ Metric.closedBall v₀ (‖v₀‖ / 2), ‖dK v‖ ≤ 32 / ‖v₀‖ ^ 3 := by
    intro v hv
    obtain ⟨hlo, _, hvnz⟩ := norm_in_half_ball hv₀ hv
    have hr : 0 < ‖v‖ := norm_pos_iff.mpr hvnz
    calc ‖dK v‖ ≤ 4 / ‖v‖ ^ 3 := norm_dK_le hvnz
      _ ≤ 4 / (‖v₀‖ / 2) ^ 3 := by gcongr
      _ = 32 / ‖v₀‖ ^ 3 := by field_simp [hd.ne']; ring
  exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hf hbd h2 h1

lemma dK_apply_expand {v : E} (hv : v ≠ 0) (w : E) :
    dK v w = (‖v‖ ^ 3)⁻¹ • w - (3 : ℝ) • ((‖v‖ ^ 5)⁻¹ • (⟪v, w⟫ • v)) := by
  have hr : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  simp only [dK, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have hcoef : (‖v‖ ^ 3)⁻¹ * (3 / ‖v‖ ^ 2) = 3 * (‖v‖ ^ 5)⁻¹ := by
    field_simp [hr]
  rw [smul_sub, smul_smul, hcoef, ← smul_smul]

lemma inv_cube_sub_bound {d r₁ r₂ : ℝ} (hd : 0 < d)
    (h1lo : d / 2 ≤ r₁) (h1hi : r₁ ≤ 3 * d / 2)
    (h2lo : d / 2 ≤ r₂) (h2hi : r₂ ≤ 3 * d / 2) :
    |(r₁ ^ 3)⁻¹ - (r₂ ^ 3)⁻¹| ≤ (432 / d ^ 4) * |r₁ - r₂| := by
  have hr1 : 0 < r₁ := by linarith
  have hr2 : 0 < r₂ := by linarith
  have heq : (r₁ ^ 3)⁻¹ - (r₂ ^ 3)⁻¹ =
      (r₂ - r₁) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) / (r₁ ^ 3 * r₂ ^ 3) := by
    field_simp [hr1.ne', hr2.ne']
    ring
  rw [heq, abs_div, abs_mul, abs_sub_comm r₂ r₁]
  have hq_pos : 0 ≤ r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 := by positivity
  have hden_pos : 0 < r₁ ^ 3 * r₂ ^ 3 := by positivity
  rw [abs_of_nonneg hq_pos, abs_of_pos hden_pos]
  have hq_hi : r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 ≤ 27 / 4 * d ^ 2 := by nlinarith
  have hden_lo : d ^ 6 / 64 ≤ r₁ ^ 3 * r₂ ^ 3 := by
    have h1 : d ^ 3 / 8 ≤ r₁ ^ 3 := by
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ d / 2) h1lo 3
      linarith
    have h2 : d ^ 3 / 8 ≤ r₂ ^ 3 := by
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ d / 2) h2lo 3
      linarith
    have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith [show d ^ 3 / 8 * (d ^ 3 / 8) = d ^ 6 / 64 by ring]
  have hfrac : (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) / (r₁ ^ 3 * r₂ ^ 3) ≤ 432 / d ^ 4 := by
    calc (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) / (r₁ ^ 3 * r₂ ^ 3)
        ≤ (27 / 4 * d ^ 2) / (d ^ 6 / 64) :=
          div_le_div₀ (by positivity) hq_hi (by positivity) hden_lo
      _ = 432 / d ^ 4 := by field_simp [hd.ne']; ring
  calc |r₁ - r₂| * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) / (r₁ ^ 3 * r₂ ^ 3)
      = ((r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) / (r₁ ^ 3 * r₂ ^ 3)) * |r₁ - r₂| := by ring
    _ ≤ (432 / d ^ 4) * |r₁ - r₂| := by gcongr

lemma inv_five_sub_bound {d r₁ r₂ : ℝ} (hd : 0 < d)
    (h1lo : d / 2 ≤ r₁) (h1hi : r₁ ≤ 3 * d / 2)
    (h2lo : d / 2 ≤ r₂) (h2hi : r₂ ≤ 3 * d / 2) :
    |(r₁ ^ 5)⁻¹ - (r₂ ^ 5)⁻¹| * r₂ ^ 2 ≤ (6480 / d ^ 4) * |r₁ - r₂| := by
  have hr1 : 0 < r₁ := by linarith
  have hr2 : 0 < r₂ := by linarith
  let P : ℝ := r₁ ^ 4 + r₁ ^ 3 * r₂ + r₁ ^ 2 * r₂ ^ 2 + r₁ * r₂ ^ 3 + r₂ ^ 4
  have heq : ((r₁ ^ 5)⁻¹ - (r₂ ^ 5)⁻¹) * r₂ ^ 2 = (r₂ - r₁) * P / (r₁ ^ 5 * r₂ ^ 3) := by
    dsimp only [P]
    field_simp [hr1.ne', hr2.ne']
    ring
  have hP_nonneg : 0 ≤ P := by dsimp only [P]; positivity
  have hden_pos : 0 < r₁ ^ 5 * r₂ ^ 3 := by positivity
  have hrewrite : |(r₁ ^ 5)⁻¹ - (r₂ ^ 5)⁻¹| * r₂ ^ 2 = |r₁ - r₂| * P / (r₁ ^ 5 * r₂ ^ 3) := by
    rw [← abs_of_pos (pow_pos hr2 2), ← abs_mul, heq, abs_div, abs_mul,
      abs_sub_comm r₂ r₁, abs_of_nonneg hP_nonneg, abs_of_pos hden_pos]
  rw [hrewrite]
  have h1p4 : r₁ ^ 4 ≤ (3 * d / 2) ^ 4 := pow_le_pow_left₀ hr1.le h1hi 4
  have h2p4 : r₂ ^ 4 ≤ (3 * d / 2) ^ 4 := pow_le_pow_left₀ hr2.le h2hi 4
  have h1p3 : r₁ ^ 3 ≤ (3 * d / 2) ^ 3 := pow_le_pow_left₀ hr1.le h1hi 3
  have h2p3 : r₂ ^ 3 ≤ (3 * d / 2) ^ 3 := pow_le_pow_left₀ hr2.le h2hi 3
  have h1p2 : r₁ ^ 2 ≤ (3 * d / 2) ^ 2 := pow_le_pow_left₀ hr1.le h1hi 2
  have h2p2 : r₂ ^ 2 ≤ (3 * d / 2) ^ 2 := pow_le_pow_left₀ hr2.le h2hi 2
  have hP_hi : P ≤ 405 / 16 * d ^ 4 := by
    dsimp only [P]
    have ht1 : r₁ ^ 3 * r₂ ≤ (3 * d / 2) ^ 3 * (3 * d / 2) :=
      mul_le_mul h1p3 h2hi hr2.le (by positivity)
    have ht2 : r₁ ^ 2 * r₂ ^ 2 ≤ (3 * d / 2) ^ 2 * (3 * d / 2) ^ 2 :=
      mul_le_mul h1p2 h2p2 (by positivity) (by positivity)
    have ht3 : r₁ * r₂ ^ 3 ≤ (3 * d / 2) * (3 * d / 2) ^ 3 :=
      mul_le_mul h1hi h2p3 (by positivity) (by positivity)
    linarith [show (3 * d / 2) ^ 4 = 81 / 16 * d ^ 4 by ring,
              show (3 * d / 2) ^ 3 * (3 * d / 2) = 81 / 16 * d ^ 4 by ring,
              show (3 * d / 2) ^ 2 * (3 * d / 2) ^ 2 = 81 / 16 * d ^ 4 by ring,
              show (3 * d / 2) * (3 * d / 2) ^ 3 = 81 / 16 * d ^ 4 by ring]
  have hden_lo : d ^ 8 / 256 ≤ r₁ ^ 5 * r₂ ^ 3 := by
    have h1 : (d / 2) ^ 5 ≤ r₁ ^ 5 := pow_le_pow_left₀ (by positivity) h1lo 5
    have h2 : (d / 2) ^ 3 ≤ r₂ ^ 3 := pow_le_pow_left₀ (by positivity) h2lo 3
    have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith [show (d / 2) ^ 5 * (d / 2) ^ 3 = d ^ 8 / 256 by ring]
  have hfrac : P / (r₁ ^ 5 * r₂ ^ 3) ≤ 6480 / d ^ 4 := by
    calc P / (r₁ ^ 5 * r₂ ^ 3)
        ≤ (405 / 16 * d ^ 4) / (d ^ 8 / 256) :=
          div_le_div₀ (by positivity) hP_hi (by positivity) hden_lo
      _ = 6480 / d ^ 4 := by field_simp [hd.ne']; ring
  calc |r₁ - r₂| * P / (r₁ ^ 5 * r₂ ^ 3)
      = (P / (r₁ ^ 5 * r₂ ^ 3)) * |r₁ - r₂| := by ring
    _ ≤ (6480 / d ^ 4) * |r₁ - r₂| := by gcongr

lemma dK_lipschitz_on_half_ball {v₀ v₁ v₂ : E} (hv₀ : v₀ ≠ 0)
    (h1 : v₁ ∈ Metric.closedBall v₀ (‖v₀‖ / 2))
    (h2 : v₂ ∈ Metric.closedBall v₀ (‖v₀‖ / 2)) :
    ‖dK v₁ - dK v₂‖ ≤ (20480 / ‖v₀‖ ^ 4) * ‖v₁ - v₂‖ := by
  have hd : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  obtain ⟨h1lo, h1hi, hv1nz⟩ := norm_in_half_ball hv₀ h1
  obtain ⟨h2lo, h2hi, hv2nz⟩ := norm_in_half_ball hv₀ h2
  have hr1 : 0 < ‖v₁‖ := norm_pos_iff.mpr hv1nz
  have hr2 : 0 < ‖v₂‖ := norm_pos_iff.mpr hv2nz
  have hdiff : |‖v₁‖ - ‖v₂‖| ≤ ‖v₁ - v₂‖ := abs_norm_sub_norm_le v₁ v₂
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [ContinuousLinearMap.sub_apply, dK_apply_expand hv1nz w, dK_apply_expand hv2nz w]
  have hsplit : ((‖v₁‖ ^ 3)⁻¹ • w - (3 : ℝ) • ((‖v₁‖ ^ 5)⁻¹ • (⟪v₁, w⟫ • v₁))) -
      ((‖v₂‖ ^ 3)⁻¹ • w - (3 : ℝ) • ((‖v₂‖ ^ 5)⁻¹ • (⟪v₂, w⟫ • v₂))) =
      ((‖v₁‖ ^ 3)⁻¹ - (‖v₂‖ ^ 3)⁻¹) • w -
      (3 : ℝ) • ((‖v₁‖ ^ 5)⁻¹ • (⟪v₁ - v₂, w⟫ • v₁) +
        (‖v₁‖ ^ 5)⁻¹ • (⟪v₂, w⟫ • (v₁ - v₂)) +
        ((‖v₁‖ ^ 5)⁻¹ - (‖v₂‖ ^ 5)⁻¹) • (⟪v₂, w⟫ • v₂)) := by
    simp only [inner_sub_left, sub_smul, smul_sub, smul_add]
    abel
  rw [hsplit]
  have ht0 : ‖((‖v₁‖ ^ 3)⁻¹ - (‖v₂‖ ^ 3)⁻¹) • w‖ ≤ (432 / ‖v₀‖ ^ 4) * ‖v₁ - v₂‖ * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hb := inv_cube_sub_bound hd h1lo h1hi h2lo h2hi
    calc |(‖v₁‖ ^ 3)⁻¹ - (‖v₂‖ ^ 3)⁻¹| * ‖w‖
        ≤ (432 / ‖v₀‖ ^ 4 * |‖v₁‖ - ‖v₂‖|) * ‖w‖ := by gcongr
      _ ≤ (432 / ‖v₀‖ ^ 4 * ‖v₁ - v₂‖) * ‖w‖ := by gcongr
  have ht1 : ‖(‖v₁‖ ^ 5)⁻¹ • (⟪v₁ - v₂, w⟫ • v₁)‖ ≤ (16 / ‖v₀‖ ^ 4) * ‖v₁ - v₂‖ * ‖w‖ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (pow_pos hr1 5))]
    have hinner := abs_real_inner_le_norm (v₁ - v₂) w
    have hr1p4 : (‖v₀‖ / 2) ^ 4 ≤ ‖v₁‖ ^ 4 := pow_le_pow_left₀ (by positivity) h1lo 4
    calc (‖v₁‖ ^ 5)⁻¹ * (|⟪v₁ - v₂, w⟫| * ‖v₁‖)
        ≤ (‖v₁‖ ^ 5)⁻¹ * ((‖v₁ - v₂‖ * ‖w‖) * ‖v₁‖) := by gcongr
      _ = (1 / ‖v₁‖ ^ 4) * ‖v₁ - v₂‖ * ‖w‖ := by field_simp [hr1.ne']
      _ ≤ (1 / (‖v₀‖ / 2) ^ 4) * ‖v₁ - v₂‖ * ‖w‖ := by gcongr
      _ = (16 / ‖v₀‖ ^ 4) * ‖v₁ - v₂‖ * ‖w‖ := by field_simp [hd.ne']; ring
  have ht2 : ‖(‖v₁‖ ^ 5)⁻¹ • (⟪v₂, w⟫ • (v₁ - v₂))‖ ≤ (48 / ‖v₀‖ ^ 4) * ‖v₁ - v₂‖ * ‖w‖ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (pow_pos hr1 5))]
    have hinner := abs_real_inner_le_norm v₂ w
    have hr1p5 : (‖v₀‖ / 2) ^ 5 ≤ ‖v₁‖ ^ 5 := pow_le_pow_left₀ (by positivity) h1lo 5
    calc (‖v₁‖ ^ 5)⁻¹ * (|⟪v₂, w⟫| * ‖v₁ - v₂‖)
        ≤ (‖v₁‖ ^ 5)⁻¹ * ((‖v₂‖ * ‖w‖) * ‖v₁ - v₂‖) := by gcongr
      _ = (‖v₂‖ / ‖v₁‖ ^ 5) * ‖v₁ - v₂‖ * ‖w‖ := by ring
      _ ≤ ((3 * ‖v₀‖ / 2) / (‖v₀‖ / 2) ^ 5) * ‖v₁ - v₂‖ * ‖w‖ := by
          gcongr
      _ = (48 / ‖v₀‖ ^ 4) * ‖v₁ - v₂‖ * ‖w‖ := by field_simp [hd.ne']; ring
  have ht3 : ‖((‖v₁‖ ^ 5)⁻¹ - (‖v₂‖ ^ 5)⁻¹) • (⟪v₂, w⟫ • v₂)‖ ≤
      (6480 / ‖v₀‖ ^ 4) * ‖v₁ - v₂‖ * ‖w‖ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hinner := abs_real_inner_le_norm v₂ w
    have hb := inv_five_sub_bound hd h1lo h1hi h2lo h2hi
    calc |(‖v₁‖ ^ 5)⁻¹ - (‖v₂‖ ^ 5)⁻¹| * (|⟪v₂, w⟫| * ‖v₂‖)
        ≤ |(‖v₁‖ ^ 5)⁻¹ - (‖v₂‖ ^ 5)⁻¹| * ((‖v₂‖ * ‖w‖) * ‖v₂‖) := by gcongr
      _ = (|(‖v₁‖ ^ 5)⁻¹ - (‖v₂‖ ^ 5)⁻¹| * ‖v₂‖ ^ 2) * ‖w‖ := by ring
      _ ≤ (6480 / ‖v₀‖ ^ 4 * |‖v₁‖ - ‖v₂‖|) * ‖w‖ := by gcongr
      _ ≤ (6480 / ‖v₀‖ ^ 4 * ‖v₁ - v₂‖) * ‖w‖ := by gcongr
  have hsum : ‖(‖v₁‖ ^ 5)⁻¹ • (⟪v₁ - v₂, w⟫ • v₁) +
      (‖v₁‖ ^ 5)⁻¹ • (⟪v₂, w⟫ • (v₁ - v₂)) +
      ((‖v₁‖ ^ 5)⁻¹ - (‖v₂‖ ^ 5)⁻¹) • (⟪v₂, w⟫ • v₂)‖ ≤
      (6544 / ‖v₀‖ ^ 4) * ‖v₁ - v₂‖ * ‖w‖ := by
    calc _ ≤ ‖(‖v₁‖ ^ 5)⁻¹ • (⟪v₁ - v₂, w⟫ • v₁) +
              (‖v₁‖ ^ 5)⁻¹ • (⟪v₂, w⟫ • (v₁ - v₂))‖ +
            ‖((‖v₁‖ ^ 5)⁻¹ - (‖v₂‖ ^ 5)⁻¹) • (⟪v₂, w⟫ • v₂)‖ := norm_add_le _ _
      _ ≤ (‖(‖v₁‖ ^ 5)⁻¹ • (⟪v₁ - v₂, w⟫ • v₁)‖ +
            ‖(‖v₁‖ ^ 5)⁻¹ • (⟪v₂, w⟫ • (v₁ - v₂))‖) +
            ‖((‖v₁‖ ^ 5)⁻¹ - (‖v₂‖ ^ 5)⁻¹) • (⟪v₂, w⟫ • v₂)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ((16 / ‖v₀‖ ^ 4) * ‖v₁ - v₂‖ * ‖w‖ + (48 / ‖v₀‖ ^ 4) * ‖v₁ - v₂‖ * ‖w‖) +
            (6480 / ‖v₀‖ ^ 4) * ‖v₁ - v₂‖ * ‖w‖ := by gcongr
      _ = (6544 / ‖v₀‖ ^ 4) * ‖v₁ - v₂‖ * ‖w‖ := by ring
  calc ‖((‖v₁‖ ^ 3)⁻¹ - (‖v₂‖ ^ 3)⁻¹) • w -
        (3 : ℝ) • ((‖v₁‖ ^ 5)⁻¹ • (⟪v₁ - v₂, w⟫ • v₁) +
          (‖v₁‖ ^ 5)⁻¹ • (⟪v₂, w⟫ • (v₁ - v₂)) +
          ((‖v₁‖ ^ 5)⁻¹ - (‖v₂‖ ^ 5)⁻¹) • (⟪v₂, w⟫ • v₂))‖
      ≤ ‖((‖v₁‖ ^ 3)⁻¹ - (‖v₂‖ ^ 3)⁻¹) • w‖ +
        ‖(3 : ℝ) • ((‖v₁‖ ^ 5)⁻¹ • (⟪v₁ - v₂, w⟫ • v₁) +
          (‖v₁‖ ^ 5)⁻¹ • (⟪v₂, w⟫ • (v₁ - v₂)) +
          ((‖v₁‖ ^ 5)⁻¹ - (‖v₂‖ ^ 5)⁻¹) • (⟪v₂, w⟫ • v₂))‖ := norm_sub_le _ _
    _ = ‖((‖v₁‖ ^ 3)⁻¹ - (‖v₂‖ ^ 3)⁻¹) • w‖ +
        3 * ‖(‖v₁‖ ^ 5)⁻¹ • (⟪v₁ - v₂, w⟫ • v₁) +
          (‖v₁‖ ^ 5)⁻¹ • (⟪v₂, w⟫ • (v₁ - v₂)) +
          ((‖v₁‖ ^ 5)⁻¹ - (‖v₂‖ ^ 5)⁻¹) • (⟪v₂, w⟫ • v₂)‖ := by
        congr 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ (432 / ‖v₀‖ ^ 4) * ‖v₁ - v₂‖ * ‖w‖ +
        3 * ((6544 / ‖v₀‖ ^ 4) * ‖v₁ - v₂‖ * ‖w‖) := by gcongr
    _ = (20064 / ‖v₀‖ ^ 4) * ‖v₁ - v₂‖ * ‖w‖ := by ring
    _ ≤ (20480 / ‖v₀‖ ^ 4) * ‖v₁ - v₂‖ * ‖w‖ := by
        have hnn : 0 ≤ ‖v₁ - v₂‖ * ‖w‖ / ‖v₀‖ ^ 4 := by positivity
        nlinarith [show (20064 / ‖v₀‖ ^ 4) * ‖v₁ - v₂‖ * ‖w‖ =
                     20064 * (‖v₁ - v₂‖ * ‖w‖ / ‖v₀‖ ^ 4) by ring,
                   show (20480 / ‖v₀‖ ^ 4) * ‖v₁ - v₂‖ * ‖w‖ =
                     20480 * (‖v₁ - v₂‖ * ‖w‖ / ‖v₀‖ ^ 4) by ring]

/- Section 3: Invertibility from conditioning and Newton contraction -/

lemma invertible_of_lower_bound {L : E →L[ℝ] E} {c : ℝ} (hc : 0 < c)
    (hbd : ∀ v : E, c * ‖v‖ ≤ ‖L v‖) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = L ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ c⁻¹ := by
  have hinj : Function.Injective L := by
    intro u v huv
    have hsub : L (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have h0 : c * ‖u - v‖ ≤ 0 := by simpa [hsub] using hbd (u - v)
    have hnorm : ‖u - v‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (u - v)]) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  have hsur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) rfl).mp hinj
  let e : E ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsur)
  refine ⟨e, rfl, ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le)
  intro w
  have hw := hbd (e.symm w)
  have heq : L (e.symm w) = w := e.apply_symm_apply w
  rw [heq] at hw
  have h1 := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hc.le)
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h1
  exact h1

lemma field_perturb_bound {n : ℕ} (q : Fin n → ℝ) (a₀ a : Fin n → E)
    {x : E} {r_x ρ : ℝ} (hrx : 0 < r_x) (hρ : 0 ≤ ρ)
    (hmin : ∀ j, r_x ≤ ‖x - a₀ j‖)
    (hρhalf : ρ ≤ r_x / 2)
    (ha : ∀ j, dist (a j) (a₀ j) ≤ ρ) :
    ‖field q a x - field q a₀ x‖ ≤
      (32 * ρ / r_x) * (∑ j, |q j| / ‖x - a₀ j‖ ^ 2) := by
  have hrew : field q a x - field q a₀ x = ∑ j, q j • (K (x - a j) - K (x - a₀ j)) := by
    rw [field_eq_sum_K, field_eq_sum_K, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_sub]
  rw [hrew]
  calc ‖∑ j, q j • (K (x - a j) - K (x - a₀ j))‖
      ≤ ∑ j, ‖q j • (K (x - a j) - K (x - a₀ j))‖ := norm_sum_le _ _
    _ = ∑ j, |q j| * ‖K (x - a j) - K (x - a₀ j)‖ := by
        apply Finset.sum_congr rfl; intro j _; rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j, |q j| * ((32 / ‖x - a₀ j‖ ^ 3) * ρ) := by
        apply Finset.sum_le_sum
        intro j _
        have hdj : 0 < ‖x - a₀ j‖ := lt_of_lt_of_le hrx (hmin j)
        have hvnz : x - a₀ j ≠ 0 := norm_pos_iff.mp hdj
        have hdiff_eq : (x - a j) - (x - a₀ j) = a₀ j - a j := by abel
        have hnorm_diff : ‖(x - a j) - (x - a₀ j)‖ ≤ ρ := by
          rw [hdiff_eq, norm_sub_rev, ← dist_eq_norm]
          exact ha j
        have hmem1 : x - a j ∈ Metric.closedBall (x - a₀ j) (‖x - a₀ j‖ / 2) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          linarith [hmin j]
        have hmem2 : x - a₀ j ∈ Metric.closedBall (x - a₀ j) (‖x - a₀ j‖ / 2) :=
          Metric.mem_closedBall_self (by positivity)
        have hlip := K_lipschitz_on_half_ball hvnz hmem1 hmem2
        have hstep : ‖K (x - a j) - K (x - a₀ j)‖ ≤ (32 / ‖x - a₀ j‖ ^ 3) * ρ :=
          hlip.trans (mul_le_mul_of_nonneg_left hnorm_diff (by positivity))
        exact mul_le_mul_of_nonneg_left hstep (abs_nonneg _)
    _ ≤ ∑ j, (32 * ρ / r_x) * (|q j| / ‖x - a₀ j‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        have hdj : 0 < ‖x - a₀ j‖ := lt_of_lt_of_le hrx (hmin j)
        have h1 : 1 / ‖x - a₀ j‖ ≤ 1 / r_x := one_div_le_one_div_of_le hrx (hmin j)
        have hmul := mul_le_mul_of_nonneg_left h1
          (show 0 ≤ 32 * ρ * (|q j| / ‖x - a₀ j‖ ^ 2) by positivity)
        have hlhs : 32 * ρ * (|q j| / ‖x - a₀ j‖ ^ 2) * (1 / ‖x - a₀ j‖) =
            |q j| * (32 / ‖x - a₀ j‖ ^ 3 * ρ) := by field_simp [hdj.ne']; try ring
        have hrhs : 32 * ρ * (|q j| / ‖x - a₀ j‖ ^ 2) * (1 / r_x) =
            32 * ρ / r_x * (|q j| / ‖x - a₀ j‖ ^ 2) := by field_simp [hrx.ne']
        linarith
    _ = (32 * ρ / r_x) * (∑ j, |q j| / ‖x - a₀ j‖ ^ 2) := (Finset.mul_sum _ _ _).symm

lemma dField_perturb_bound {n : ℕ} (q : Fin n → ℝ) (a₀ a : Fin n → E)
    {x y : E} {r_x δ ρ : ℝ} (hrx : 0 < r_x) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hmin : ∀ j, r_x ≤ ‖x - a₀ j‖)
    (hsum_half : δ + ρ ≤ r_x / 2)
    (hy : ‖y - x‖ ≤ δ)
    (ha : ∀ j, dist (a j) (a₀ j) ≤ ρ) :
    ‖dField q a₀ x - dField q a y‖ ≤
      (20480 * (δ + ρ) / r_x ^ 2) * (∑ j, |q j| / ‖x - a₀ j‖ ^ 2) := by
  have hrew : dField q a₀ x - dField q a y = ∑ j, q j • (dK (x - a₀ j) - dK (y - a j)) := by
    unfold dField
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_sub]
  rw [hrew]
  calc ‖∑ j, q j • (dK (x - a₀ j) - dK (y - a j))‖
      ≤ ∑ j, ‖q j • (dK (x - a₀ j) - dK (y - a j))‖ := norm_sum_le _ _
    _ = ∑ j, |q j| * ‖dK (x - a₀ j) - dK (y - a j)‖ := by
        apply Finset.sum_congr rfl; intro j _; rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j, |q j| * ((20480 / ‖x - a₀ j‖ ^ 4) * (δ + ρ)) := by
        apply Finset.sum_le_sum
        intro j _
        have hdj : 0 < ‖x - a₀ j‖ := lt_of_lt_of_le hrx (hmin j)
        have hvnz : x - a₀ j ≠ 0 := norm_pos_iff.mp hdj
        have hnorm_diff : ‖(x - a₀ j) - (y - a j)‖ ≤ δ + ρ := by
          have heq : (x - a₀ j) - (y - a j) = (x - y) + (a j - a₀ j) := by abel
          rw [heq]
          calc ‖(x - y) + (a j - a₀ j)‖
              ≤ ‖x - y‖ + ‖a j - a₀ j‖ := norm_add_le _ _
            _ = ‖y - x‖ + dist (a j) (a₀ j) := by rw [norm_sub_rev, dist_eq_norm]
            _ ≤ δ + ρ := add_le_add hy (ha j)
        have hmem1 : x - a₀ j ∈ Metric.closedBall (x - a₀ j) (‖x - a₀ j‖ / 2) :=
          Metric.mem_closedBall_self (by positivity)
        have hmem2 : y - a j ∈ Metric.closedBall (x - a₀ j) (‖x - a₀ j‖ / 2) := by
          rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
          linarith [hmin j]
        have hlip := dK_lipschitz_on_half_ball hvnz hmem1 hmem2
        have hstep := hlip.trans (mul_le_mul_of_nonneg_left hnorm_diff (by positivity))
        exact mul_le_mul_of_nonneg_left hstep (abs_nonneg _)
    _ ≤ ∑ j, (20480 * (δ + ρ) / r_x ^ 2) * (|q j| / ‖x - a₀ j‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        have hdj : 0 < ‖x - a₀ j‖ := lt_of_lt_of_le hrx (hmin j)
        have h1 : 1 / ‖x - a₀ j‖ ^ 2 ≤ 1 / r_x ^ 2 :=
          one_div_le_one_div_of_le (pow_pos hrx 2) (pow_le_pow_left₀ hrx.le (hmin j) 2)
        have hmul := mul_le_mul_of_nonneg_left h1
          (show 0 ≤ 20480 * (δ + ρ) * (|q j| / ‖x - a₀ j‖ ^ 2) by positivity)
        have hlhs : 20480 * (δ + ρ) * (|q j| / ‖x - a₀ j‖ ^ 2) * (1 / ‖x - a₀ j‖ ^ 2) =
            |q j| * (20480 / ‖x - a₀ j‖ ^ 4 * (δ + ρ)) := by field_simp [hdj.ne']; try ring
        have hrhs : 20480 * (δ + ρ) * (|q j| / ‖x - a₀ j‖ ^ 2) * (1 / r_x ^ 2) =
            20480 * (δ + ρ) / r_x ^ 2 * (|q j| / ‖x - a₀ j‖ ^ 2) := by field_simp [hrx.ne']
        linarith
    _ = (20480 * (δ + ρ) / r_x ^ 2) * (∑ j, |q j| / ‖x - a₀ j‖ ^ 2) := (Finset.mul_sum _ _ _).symm

lemma newton_lipschitz {n : ℕ} (q : Fin n → ℝ) (a₀ a : Fin n → E)
    {x : E} {r_x M δ ρ : ℝ} (hn : 0 < n) (hq : ∀ j, q j ≠ 0)
    (hrx : 0 < r_x) (hM1 : 1 ≤ M) (hδ : 0 < δ) (hρ : 0 ≤ ρ)
    (hmin : ∀ j, r_x ≤ ‖x - a₀ j‖)
    (hsum_half : δ + ρ ≤ r_x / 2)
    (hcontr_bd : 20480 * M * (δ + ρ) ≤ r_x / 2)
    (ha : ∀ j, dist (a j) (a₀ j) ≤ ρ)
    (e : E ≃L[ℝ] E) (he : (e : E →L[ℝ] E) = dField q a₀ x)
    (hinv : ‖(e.symm : E →L[ℝ] E)‖ ≤ M * r_x / (∑ j, |q j| / ‖x - a₀ j‖ ^ 2)) :
    let N : E → E := fun y => y - e.symm (field q a y)
    ∀ y₁ ∈ Metric.closedBall x δ, ∀ y₂ ∈ Metric.closedBall x δ,
      ‖N y₁ - N y₂‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
  intro N y₁ hy₁ y₂ hy₂
  let A : ℝ := ∑ j, |q j| / ‖x - a₀ j‖ ^ 2
  have hApos : 0 < A := by
    have hj0 : 0 < |q ⟨0, hn⟩| / ‖x - a₀ ⟨0, hn⟩‖ ^ 2 :=
      div_pos (abs_pos.mpr (hq ⟨0, hn⟩)) (pow_pos (lt_of_lt_of_le hrx (hmin ⟨0, hn⟩)) 2)
    exact lt_of_lt_of_le hj0 (Finset.single_le_sum (f := fun j => |q j| / ‖x - a₀ j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  have hconv : Convex ℝ (Metric.closedBall x δ) := convex_closedBall x δ
  let dN : E → (E →L[ℝ] E) :=
    fun y => (e.symm : E →L[ℝ] E).comp (dField q a₀ x - dField q a y)
  have hf : ∀ y ∈ Metric.closedBall x δ, HasFDerivWithinAt N (dN y) (Metric.closedBall x δ) y := by
    intro y hy
    have hyx : ‖y - x‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hy_away : ∀ j, y ≠ a j := by
      intro j hya
      have h1 : ‖x - a₀ j‖ ≤ ‖y - x‖ + dist (a j) (a₀ j) := by
        have heq : x - a₀ j = (x - y) + (a j - a₀ j) := by rw [hya]; abel
        rw [heq]
        calc ‖(x - y) + (a j - a₀ j)‖ ≤ ‖x - y‖ + ‖a j - a₀ j‖ := norm_add_le _ _
          _ = ‖y - x‖ + dist (a j) (a₀ j) := by rw [norm_sub_rev, dist_eq_norm]
      linarith [hmin j, ha j]
    have h1 := (hasFDerivAt_id y).sub
      ((e.symm : E →L[ℝ] E).hasFDerivAt.comp y (hasFDerivAt_field q a hy_away))
    have hderiv_eq : ContinuousLinearMap.id ℝ E - (e.symm : E →L[ℝ] E).comp (dField q a y) = dN y := by
      ext w : 1
      simp only [dN, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, map_sub, ← he]
      change w - e.symm (dField q a y w) = e.symm (e w) - e.symm (dField q a y w)
      rw [e.symm_apply_apply]
    rw [hderiv_eq] at h1
    exact h1.hasFDerivWithinAt
  have hbd : ∀ y ∈ Metric.closedBall x δ, ‖dN y‖ ≤ (1 / 2 : ℝ) := by
    intro y hy
    have hyx : ‖y - x‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hdF := dField_perturb_bound q a₀ a hrx hδ.le hρ hmin hsum_half hyx ha
    calc ‖dN y‖ ≤ ‖(e.symm : E →L[ℝ] E)‖ * ‖dField q a₀ x - dField q a y‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (M * r_x / A) * ((20480 * (δ + ρ) / r_x ^ 2) * A) := by
          exact mul_le_mul hinv hdF (norm_nonneg _) (by positivity)
      _ = (20480 * M * (δ + ρ)) / r_x := by field_simp [hApos.ne', hrx.ne']
      _ ≤ (r_x / 2) / r_x := by gcongr
      _ = 1 / 2 := by field_simp [hrx.ne']
  exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hf hbd hy₂ hy₁

lemma exists_perturbed_eq {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (a₀ a : Fin n → E)
    {R r M ρ : ℝ} (hq : ∀ j, q j ≠ 0) (hr : 0 < r) (hM1 : 1 ≤ M)
    (hρpos : 0 < ρ) (hρbd : ρ ≤ r / (16777216 * M ^ 2))
    (ha₀half : ∀ j, a₀ j ∈ Metric.ball 0 (R / 2))
    (hdist_a : ∀ j, dist (a j) (a₀ j) ≤ ρ)
    {x : E} (hxeq : x ∈ equilibria q a₀) (hxball : x ∈ Metric.ball 0 (R / 2))
    (hxr : ∀ j, r ≤ dist x (a₀ j))
    (hxcond : ∀ (v : E) (j : Fin n),
      (∑ i, |q i| / ‖x - a₀ i‖ ^ 2) * ‖v‖ ≤ M * ‖x - a₀ j‖ * ‖fderiv ℝ (field q a₀) x v‖)
    {r_x : ℝ} {j₀ : Fin n} (hj₀ : ‖x - a₀ j₀‖ = r_x) (hmin : ∀ j, r_x ≤ ‖x - a₀ j‖) :
    ∃ y ∈ Metric.closedBall x (r_x / (100000 * M)), y ∈ equilibria q a ∧ y ∈ Metric.ball 0 R := by
  have hMpos : 0 < M := by linarith
  have hrx_ge_r : r ≤ r_x := by
    rw [← hj₀, ← dist_eq_norm]
    exact hxr j₀
  have hrx_pos : 0 < r_x := lt_of_lt_of_le hr hrx_ge_r
  have hrx_lt_R : r_x < R := by
    have h0 : r_x ≤ ‖x - a₀ ⟨0, hn⟩‖ := hmin ⟨0, hn⟩
    have h1 : ‖x‖ < R / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hxball
    have h2 : ‖a₀ ⟨0, hn⟩‖ < R / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using ha₀half ⟨0, hn⟩
    have h3 : ‖x - a₀ ⟨0, hn⟩‖ ≤ ‖x‖ + ‖a₀ ⟨0, hn⟩‖ := norm_sub_le _ _
    linarith
  let δ : ℝ := r_x / (100000 * M)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hx_away : ∀ j, x ≠ a₀ j := ((mem_eq q a₀ x).mp hxeq).1
  have hx_zero : field q a₀ x = 0 := ((mem_eq q a₀ x).mp hxeq).2
  let A : ℝ := ∑ j, |q j| / ‖x - a₀ j‖ ^ 2
  have hApos : 0 < A := by
    have h0 : 0 < |q ⟨0, hn⟩| / ‖x - a₀ ⟨0, hn⟩‖ ^ 2 :=
      div_pos (abs_pos.mpr (hq ⟨0, hn⟩)) (pow_pos (lt_of_lt_of_le hrx_pos (hmin ⟨0, hn⟩)) 2)
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (f := fun j => |q j| / ‖x - a₀ j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  have hfderiv_eq : fderiv ℝ (field q a₀) x = dField q a₀ x :=
    (hasFDerivAt_field q a₀ hx_away).fderiv
  have hlow : ∀ v : E, (A / (M * r_x)) * ‖v‖ ≤ ‖dField q a₀ x v‖ := by
    intro v
    have hc : A * ‖v‖ ≤ M * ‖x - a₀ j₀‖ * ‖fderiv ℝ (field q a₀) x v‖ := hxcond v j₀
    rw [hj₀, hfderiv_eq] at hc
    have hmr : 0 < M * r_x := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hmr]
    linarith
  obtain ⟨e, he, hinv⟩ := invertible_of_lower_bound (div_pos hApos (mul_pos hMpos hrx_pos)) hlow
  have hinv' : ‖(e.symm : E →L[ℝ] E)‖ ≤ M * r_x / A := by simpa [inv_div] using hinv
  have hρ_le_rx : ρ ≤ r_x / (16777216 * M ^ 2) :=
    hρbd.trans (div_le_div_of_nonneg_right hrx_ge_r (by positivity))
  have hρ_le_rxM : ρ ≤ r_x / (16777216 * M) :=
    hρ_le_rx.trans (div_le_div_of_nonneg_left hrx_pos.le (by positivity) (by nlinarith))
  have hsum_half : δ + ρ ≤ r_x / 2 := by
    have h1 : δ ≤ r_x / 100000 :=
      div_le_div_of_nonneg_left hrx_pos.le (by positivity) (by nlinarith)
    have h2 : ρ ≤ r_x / 16777216 :=
      hρ_le_rxM.trans (div_le_div_of_nonneg_left hrx_pos.le (by positivity) (by nlinarith))
    linarith
  have hcontr_bd : 20480 * M * (δ + ρ) ≤ r_x / 2 := by
    have h1 : M * δ = r_x / 100000 := by dsimp only [δ]; field_simp [hMpos.ne']
    have h2 : M * ρ ≤ r_x / 16777216 := by
      calc M * ρ ≤ M * (r_x / (16777216 * M)) := mul_le_mul_of_nonneg_left hρ_le_rxM hMpos.le
        _ = r_x / 16777216 := by field_simp [hMpos.ne']
    nlinarith
  let N : E → E := fun y => y - e.symm (field q a y)
  have hN_lip := newton_lipschitz q a₀ a hn hq hrx_pos hM1 hδ_pos hρpos.le hmin
    hsum_half hcontr_bd hdist_a e he hinv'
  have hNx_dist : ‖N x - x‖ ≤ δ / 2 := by
    have hsub : N x - x = -e.symm (field q a x - field q a₀ x) := by
      dsimp only [N]; rw [hx_zero, sub_zero]; abel
    rw [hsub, norm_neg]
    have hfp := field_perturb_bound q a₀ a hrx_pos hρpos.le hmin (by linarith) hdist_a
    calc ‖e.symm (field q a x - field q a₀ x)‖
        ≤ ‖(e.symm : E →L[ℝ] E)‖ * ‖field q a x - field q a₀ x‖ :=
          ContinuousLinearMap.le_opNorm (e.symm : E →L[ℝ] E) (field q a x - field q a₀ x)
      _ ≤ (M * r_x / A) * ((32 * ρ / r_x) * A) :=
          mul_le_mul hinv' hfp (norm_nonneg _) (div_nonneg (mul_nonneg hMpos.le hrx_pos.le) hApos.le)
      _ = 32 * M * ρ := by field_simp [hApos.ne', hrx_pos.ne']
      _ ≤ 32 * M * (r_x / (16777216 * M ^ 2)) :=
          mul_le_mul_of_nonneg_left hρ_le_rx (by positivity)
      _ = r_x / (524288 * M) := by field_simp [hMpos.ne']; try ring
      _ ≤ δ / 2 := by
          dsimp only [δ]
          have h1 : 0 ≤ r_x / M := by positivity
          linarith [show r_x / (524288 * M) = (1 / 524288) * (r_x / M) by ring,
                    show r_x / (100000 * M) / 2 = (1 / 200000) * (r_x / M) by ring]
  let s : Set E := Metric.closedBall x δ
  have hmaps : MapsTo N s s := by
    intro y hy
    have hyx : ‖y - x‖ ≤ δ := by simpa [s, Metric.mem_closedBall, dist_eq_norm] using hy
    have hxmem : x ∈ s := Metric.mem_closedBall_self hδ_pos.le
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖N y - x‖ = ‖(N y - N x) + (N x - x)‖ := by congr 1; abel
      _ ≤ ‖N y - N x‖ + ‖N x - x‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖y - x‖ + δ / 2 := add_le_add (hN_lip y hy x hxmem) hNx_dist
      _ ≤ (1 / 2 : ℝ) * δ + δ / 2 := by gcongr
      _ = δ := by ring
  let K₀ : ℝ≥0 := ⟨(1 : ℝ) / 2, by norm_num⟩
  have hK₀ : K₀ < 1 := by
    change ((1 : ℝ) / 2) < (1 : ℝ)
    norm_num
  have hlip : LipschitzWith K₀ (hmaps.restrict N s s) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    change dist (N u.1) (N v.1) ≤ ((1 : ℝ) / 2) * dist u.1 v.1
    rw [dist_eq_norm, dist_eq_norm]
    exact hN_lip u.1 u.2 v.1 v.2
  have hcontr : ContractingWith K₀ (hmaps.restrict N s s) := ⟨hK₀, hlip⟩
  obtain ⟨y, hy_mem, hy_fix, _, _⟩ :=
    ContractingWith.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete)
      hmaps hcontr (Metric.mem_closedBall_self hδ_pos.le) (edist_ne_top x (N x))
  have hyx : ‖y - x‖ ≤ δ := by simpa [s, Metric.mem_closedBall, dist_eq_norm] using hy_mem
  have hy_away : ∀ j, y ≠ a j := by
    intro j hya
    have h1 : ‖x - a₀ j‖ ≤ ‖y - x‖ + dist (a j) (a₀ j) := by
      have heq : x - a₀ j = (x - y) + (a j - a₀ j) := by rw [hya]; abel
      rw [heq]
      calc ‖(x - y) + (a j - a₀ j)‖ ≤ ‖x - y‖ + ‖a j - a₀ j‖ := norm_add_le _ _
        _ = ‖y - x‖ + dist (a j) (a₀ j) := by rw [norm_sub_rev, dist_eq_norm]
    linarith [hmin j, hdist_a j]
  have hy_fz : field q a y = 0 := by
    have h1 : e.symm (field q a y) = 0 := by
      have h2 : y - e.symm (field q a y) = y := hy_fix
      exact sub_eq_self.mp h2
    have h3 := congrArg e h1
    simpa using h3
  have hy_ball : y ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]
    have hxnorm : ‖x‖ < R / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hxball
    have hδ_lt : δ < R / 2 := by
      dsimp only [δ]
      have h1 : r_x / (100000 * M) ≤ r_x / 100000 :=
        div_le_div_of_nonneg_left hrx_pos.le (by positivity) (by nlinarith)
      linarith
    calc ‖y‖ = ‖(y - x) + x‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ < R / 2 + R / 2 := by linarith
      _ = R := by ring
  exact ⟨y, hy_mem, (mem_eq q a y).mpr ⟨hy_away, hy_fz⟩, hy_ball⟩

lemma eq_of_dist_le_two_delta {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (a₀ : Fin n → E)
    {r M : ℝ} (hq : ∀ j, q j ≠ 0) (hr : 0 < r) (hM1 : 1 ≤ M)
    {x₁ x₂ : E} (hx₁eq : x₁ ∈ equilibria q a₀) (hx₂eq : x₂ ∈ equilibria q a₀)
    (hx₁r : ∀ j, r ≤ dist x₁ (a₀ j))
    (hx₁cond : ∀ (v : E) (j : Fin n),
      (∑ i, |q i| / ‖x₁ - a₀ i‖ ^ 2) * ‖v‖ ≤ M * ‖x₁ - a₀ j‖ * ‖fderiv ℝ (field q a₀) x₁ v‖)
    {r_x : ℝ} {j₀ : Fin n} (hj₀ : ‖x₁ - a₀ j₀‖ = r_x) (hmin : ∀ j, r_x ≤ ‖x₁ - a₀ j‖)
    (hclose : ‖x₂ - x₁‖ ≤ 2 * (r_x / (100000 * M))) :
    x₂ = x₁ := by
  have hMpos : 0 < M := by linarith
  have hrx_ge_r : r ≤ r_x := by
    rw [← hj₀, ← dist_eq_norm]
    exact hx₁r j₀
  have hrx_pos : 0 < r_x := lt_of_lt_of_le hr hrx_ge_r
  let δ : ℝ := r_x / (100000 * M)
  have h2δ_pos : 0 < 2 * δ := by dsimp only [δ]; positivity
  have hx₁_away : ∀ j, x₁ ≠ a₀ j := ((mem_eq q a₀ x₁).mp hx₁eq).1
  have hx₁_zero : field q a₀ x₁ = 0 := ((mem_eq q a₀ x₁).mp hx₁eq).2
  have hx₂_zero : field q a₀ x₂ = 0 := ((mem_eq q a₀ x₂).mp hx₂eq).2
  let A : ℝ := ∑ j, |q j| / ‖x₁ - a₀ j‖ ^ 2
  have hApos : 0 < A := by
    have h0 : 0 < |q ⟨0, hn⟩| / ‖x₁ - a₀ ⟨0, hn⟩‖ ^ 2 :=
      div_pos (abs_pos.mpr (hq ⟨0, hn⟩)) (pow_pos (lt_of_lt_of_le hrx_pos (hmin ⟨0, hn⟩)) 2)
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (f := fun j => |q j| / ‖x₁ - a₀ j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  have hfderiv_eq : fderiv ℝ (field q a₀) x₁ = dField q a₀ x₁ :=
    (hasFDerivAt_field q a₀ hx₁_away).fderiv
  have hlow : ∀ v : E, (A / (M * r_x)) * ‖v‖ ≤ ‖dField q a₀ x₁ v‖ := by
    intro v
    have hc : A * ‖v‖ ≤ M * ‖x₁ - a₀ j₀‖ * ‖fderiv ℝ (field q a₀) x₁ v‖ := hx₁cond v j₀
    rw [hj₀, hfderiv_eq] at hc
    have hmr : 0 < M * r_x := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hmr]
    linarith
  obtain ⟨e, he, hinv⟩ := invertible_of_lower_bound (div_pos hApos (mul_pos hMpos hrx_pos)) hlow
  have hinv' : ‖(e.symm : E →L[ℝ] E)‖ ≤ M * r_x / A := by simpa [inv_div] using hinv
  have hsum_half : 2 * δ + 0 ≤ r_x / 2 := by
    dsimp only [δ]
    have h1 : r_x / (100000 * M) ≤ r_x / 100000 :=
      div_le_div_of_nonneg_left hrx_pos.le (by positivity) (by nlinarith)
    linarith
  have hcontr_bd : 20480 * M * (2 * δ + 0) ≤ r_x / 2 := by
    have h1 : M * δ = r_x / 100000 := by dsimp only [δ]; field_simp [hMpos.ne']
    nlinarith
  have hlip := newton_lipschitz q a₀ a₀ hn hq hrx_pos hM1 h2δ_pos le_rfl hmin
    hsum_half hcontr_bd (fun j => by simp) e he hinv'
  have hx₁_mem : x₁ ∈ Metric.closedBall x₁ (2 * δ) := Metric.mem_closedBall_self h2δ_pos.le
  have hx₂_mem : x₂ ∈ Metric.closedBall x₁ (2 * δ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hclose
  have hstep := hlip x₂ hx₂_mem x₁ hx₁_mem
  dsimp only at hstep
  rw [hx₁_zero, hx₂_zero, map_zero, sub_zero, sub_zero] at hstep
  have h0 : ‖x₂ - x₁‖ = 0 := le_antisymm (by linarith [norm_nonneg (x₂ - x₁)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

theorem main_proof :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1.H1 := by
  classical
  refine ⟨16777216, by norm_num, ?_⟩
  intro n hn q a₀ R r M S hq _hR hr hM1 ha₀half _hsepr hSeq hScond
  dsimp only
  intro a hamem
  have hMpos : 0 < M := by linarith
  let ρ : ℝ := r / ((16777216 : ℝ) * M ^ 2)
  have hρpos : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ_eq : r / (((16777216 : ℕ) : ℝ) * M ^ 2) = ρ := by
    dsimp only [ρ]; norm_num
  have hdist_a : ∀ j, dist (a j) (a₀ j) ≤ ρ := fun j => by
    have hj := Metric.mem_ball.mp (hamem j)
    rw [hρ_eq] at hj
    exact hj.le
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let rOf : E → ℝ := fun x =>
    (Finset.univ.image (fun j : Fin n => ‖x - a₀ j‖)).min' (huniv.image _)
  have hrOf_le : ∀ (x : E) (j : Fin n), rOf x ≤ ‖x - a₀ j‖ := fun x j =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hrOf_attained : ∀ x : E, ∃ j : Fin n, ‖x - a₀ j‖ = rOf x := fun x =>
    Finset.mem_image.mp (Finset.min'_mem _ (huniv.image _)) |>.imp fun j hj => hj.2
  let δOf : E → ℝ := fun x => rOf x / (100000 * M)
  have hpoint : ∀ x ∈ S,
      ∃ y ∈ Metric.closedBall x (δOf x), y ∈ equilibria q a ∧ y ∈ Metric.ball 0 R := by
    intro x hx
    obtain ⟨hxeq, hxball, hxr⟩ := hSeq x hx
    obtain ⟨j₀, hj₀⟩ := hrOf_attained x
    exact exists_perturbed_eq hn q a₀ a hq hr hM1 hρpos le_rfl ha₀half hdist_a
      hxeq hxball hxr (hScond x hx) hj₀ (hrOf_le x)
  have huniq : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ‖x₂ - x₁‖ ≤ 2 * δOf x₁ → x₂ = x₁ := by
    intro x₁ hx₁ x₂ hx₂ hclose
    obtain ⟨hx₁eq, _, hx₁r⟩ := hSeq x₁ hx₁
    obtain ⟨hx₂eq, _, _⟩ := hSeq x₂ hx₂
    obtain ⟨j₀, hj₀⟩ := hrOf_attained x₁
    exact eq_of_dist_le_two_delta hn q a₀ hq hr hM1 hx₁eq hx₂eq hx₁r (hScond x₁ hx₁)
      hj₀ (hrOf_le x₁) hclose
  choose y hy_ball hy_eq hy_R using fun x : S => hpoint x.1 x.2
  have hy_inj : Function.Injective y := by
    intro u v huv
    apply Subtype.ext
    have hdist : ‖u.1 - v.1‖ ≤ δOf u.1 + δOf v.1 := by
      have hu : ‖y u - u.1‖ ≤ δOf u.1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hy_ball u
      have hv : ‖y v - v.1‖ ≤ δOf v.1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hy_ball v
      rw [← huv] at hv
      have heq : u.1 - v.1 = (y u - v.1) - (y u - u.1) := by abel
      rw [heq]
      calc ‖(y u - v.1) - (y u - u.1)‖ ≤ ‖y u - v.1‖ + ‖y u - u.1‖ := norm_sub_le _ _
        _ ≤ δOf v.1 + δOf u.1 := add_le_add hv hu
        _ = δOf u.1 + δOf v.1 := add_comm _ _
    rcases le_total (δOf u.1) (δOf v.1) with hle | hle
    · exact huniq v.1 v.2 u.1 u.2 (by linarith)
    · exact (huniq u.1 u.2 v.1 v.2 (by rw [norm_sub_rev]; linarith)).symm
  let T : Finset E := Finset.univ.image y
  refine ⟨T, ?_, ?_⟩
  · intro z hz
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨hy_eq u, hy_R u⟩
  · rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_coe]

end OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H1

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1.H1 :=
  OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H1.main_proof
