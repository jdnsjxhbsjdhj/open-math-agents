import OMAReductions.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

open OMA.S_mo_375198 OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Manifold Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Vec (N : ℕ) := EuclideanSpace ℝ (Fin N)

private def b0 : Coordinates := EuclideanSpace.single 0 1
private def b1 : Coordinates := EuclideanSpace.single 1 1

private lemma coord_decomp (v : Coordinates) : v = v 0 • b0 + v 1 • b1 := by
  ext i
  fin_cases i <;> simp [b0, b1]

private lemma norm_coord_sq (a b : ℝ) : ‖a • b0 + b • b1‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, b0, b1]

private def rank1 {N : ℕ} (a b : Vec N) : Vec N →L[ℝ] Vec N :=
  (innerSL ℝ a).smulRight b

private lemma rank1_apply {N : ℕ} (a b v : Vec N) :
    rank1 a b v = @inner ℝ _ _ v a • b := by
  simp [rank1, real_inner_comm]

private lemma norm_rank1_le {N : ℕ} (a b : Vec N) :
    ‖rank1 a b‖ ≤ ‖a‖ * ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  rw [rank1_apply, norm_smul, Real.norm_eq_abs]
  calc |@inner ℝ _ _ v a| * ‖b‖ ≤ (‖v‖ * ‖a‖) * ‖b‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v a) (norm_nonneg b)
    _ = ‖a‖ * ‖b‖ * ‖v‖ := by ring

private lemma norm_rank1_sub_le {N : ℕ} (a b a' b' : Vec N) :
    ‖rank1 a b - rank1 a' b'‖ ≤ ‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖ := by
  have hsplit : rank1 a b - rank1 a' b' = rank1 (a - a') b + rank1 a' (b - b') := by
    ext v
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, rank1_apply,
      inner_sub_right, sub_smul, smul_sub]
    abel
  rw [hsplit]
  exact le_trans (norm_add_le _ _) (add_le_add (norm_rank1_le _ _) (norm_rank1_le _ _))

private def gs1 {N : ℕ} (v1 : Vec N) : Vec N := (‖v1‖⁻¹ : ℝ) • v1

private def gs2W {N : ℕ} (v1 v2 : Vec N) : Vec N :=
  v2 - (@inner ℝ _ _ v2 (gs1 v1)) • gs1 v1

private def gs2 {N : ℕ} (v1 v2 : Vec N) : Vec N :=
  (‖gs2W v1 v2‖⁻¹ : ℝ) • gs2W v1 v2

private def projOp {N : ℕ} (v1 v2 : Vec N) : Vec N →L[ℝ] Vec N :=
  rank1 (gs1 v1) (gs1 v1) + rank1 (gs2 v1 v2) (gs2 v1 v2)

private def rotOp {N : ℕ} (v1 v2 : Vec N) : Vec N →L[ℝ] Vec N :=
  rank1 (gs1 v1) (gs2 v1 v2) - rank1 (gs2 v1 v2) (gs1 v1)

private lemma norm_normalize_sub_le {N : ℕ} {v v' : Vec N} {c : ℝ}
    (hc : 0 < c) (hv : c ≤ ‖v‖) (hv' : c ≤ ‖v'‖) :
    ‖(‖v‖⁻¹ : ℝ) • v - (‖v'‖⁻¹ : ℝ) • v'‖ ≤ (2 / c) * ‖v - v'‖ := by
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le hc hv
  have hv'_pos : 0 < ‖v'‖ := lt_of_lt_of_le hc hv'
  have hsplit : (‖v‖⁻¹ : ℝ) • v - (‖v'‖⁻¹ : ℝ) • v' =
      (‖v‖⁻¹ : ℝ) • (v - v') + (‖v‖⁻¹ - ‖v'‖⁻¹) • v' := by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  have h1 : ‖(‖v‖⁻¹ : ℝ) • (v - v')‖ = ‖v‖⁻¹ * ‖v - v'‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos)]
  have h2 : ‖(‖v‖⁻¹ - ‖v'‖⁻¹) • v'‖ = |‖v'‖ - ‖v‖| / ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hinv : ‖v‖⁻¹ - ‖v'‖⁻¹ = (‖v'‖ - ‖v‖) / (‖v‖ * ‖v'‖) := by
      field_simp [hv_pos.ne', hv'_pos.ne']
    rw [hinv, abs_div, abs_of_pos (mul_pos hv_pos hv'_pos)]
    field_simp [hv_pos.ne', hv'_pos.ne']
  have h3 : |‖v'‖ - ‖v‖| ≤ ‖v - v'‖ := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le v v'
  have hinv_le : ‖v‖⁻¹ ≤ c⁻¹ := inv_anti₀ hc hv
  calc ‖(‖v‖⁻¹ : ℝ) • (v - v') + (‖v‖⁻¹ - ‖v'‖⁻¹) • v'‖
      ≤ ‖(‖v‖⁻¹ : ℝ) • (v - v')‖ + ‖(‖v‖⁻¹ - ‖v'‖⁻¹) • v'‖ := norm_add_le _ _
    _ = ‖v‖⁻¹ * ‖v - v'‖ + |‖v'‖ - ‖v‖| / ‖v‖ := by rw [h1, h2]
    _ ≤ c⁻¹ * ‖v - v'‖ + ‖v - v'‖ / c := by
        refine add_le_add (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)) ?_
        calc |‖v'‖ - ‖v‖| / ‖v‖ ≤ ‖v - v'‖ / ‖v‖ :=
              div_le_div_of_nonneg_right h3 hv_pos.le
          _ ≤ ‖v - v'‖ / c := div_le_div_of_nonneg_left (norm_nonneg _) hc hv
    _ = (2 / c) * ‖v - v'‖ := by ring

private lemma gs_orthonormal {N : ℕ} {v1 v2 : Vec N}
    (hv1 : v1 ≠ 0) (hw : gs2W v1 v2 ≠ 0) :
    ‖gs1 v1‖ = 1 ∧ ‖gs2 v1 v2‖ = 1 ∧ @inner ℝ _ _ (gs1 v1) (gs2 v1 v2) = 0 := by
  have h1 : ‖gs1 v1‖ = 1 := by
    dsimp [gs1]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hv1),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv1)]
  have h2 : ‖gs2 v1 v2‖ = 1 := by
    dsimp [gs2]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hw),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have h3 : @inner ℝ _ _ (gs1 v1) (gs2 v1 v2) = 0 := by
    dsimp [gs2, gs2W]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, h1]
    rw [real_inner_comm v2 (gs1 v1)]
    ring
  exact ⟨h1, h2, h3⟩

private lemma gs_decomp {N : ℕ} {v1 v2 : Vec N}
    (hv1 : v1 ≠ 0) (hw : gs2W v1 v2 ≠ 0) :
    v1 = ‖v1‖ • gs1 v1 ∧
    v2 = (@inner ℝ _ _ v2 (gs1 v1)) • gs1 v1 + ‖gs2W v1 v2‖ • gs2 v1 v2 := by
  refine ⟨?_, ?_⟩
  · dsimp [gs1]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv1), one_smul]
  · dsimp [gs2]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
    dsimp [gs2W]
    abel

private lemma projOp_on_span {N : ℕ} {v1 v2 : Vec N}
    (hv1 : v1 ≠ 0) (hw : gs2W v1 v2 ≠ 0) (a b : ℝ) :
    projOp v1 v2 (a • v1 + b • v2) = a • v1 + b • v2 := by
  obtain ⟨h1, h2, h12⟩ := gs_orthonormal hv1 hw
  obtain ⟨dv1, dv2⟩ := gs_decomp hv1 hw
  have h11 : @inner ℝ _ _ (gs1 v1) (gs1 v1) = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have h22 : @inner ℝ _ _ (gs2 v1 v2) (gs2 v1 v2) = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have h21 : @inner ℝ _ _ (gs2 v1 v2) (gs1 v1) = 0 := by rw [real_inner_comm, h12]
  have hp1 : projOp v1 v2 (gs1 v1) = gs1 v1 := by
    simp [projOp, rank1_apply, h12, h1]
  have hp2 : projOp v1 v2 (gs2 v1 v2) = gs2 v1 v2 := by
    simp [projOp, rank1_apply, h21, h2]
  have hpv1 : projOp v1 v2 v1 = v1 := by
    calc projOp v1 v2 v1 = projOp v1 v2 (‖v1‖ • gs1 v1) := congrArg (projOp v1 v2) dv1
      _ = ‖v1‖ • projOp v1 v2 (gs1 v1) := map_smul _ _ _
      _ = ‖v1‖ • gs1 v1 := by rw [hp1]
      _ = v1 := dv1.symm
  have hpv2 : projOp v1 v2 v2 = v2 := by
    calc projOp v1 v2 v2 = projOp v1 v2 ((@inner ℝ _ _ v2 (gs1 v1)) • gs1 v1 + ‖gs2W v1 v2‖ • gs2 v1 v2) :=
          congrArg (projOp v1 v2) dv2
      _ = (@inner ℝ _ _ v2 (gs1 v1)) • projOp v1 v2 (gs1 v1) + ‖gs2W v1 v2‖ • projOp v1 v2 (gs2 v1 v2) := by
          rw [map_add, map_smul, map_smul]
      _ = (@inner ℝ _ _ v2 (gs1 v1)) • gs1 v1 + ‖gs2W v1 v2‖ • gs2 v1 v2 := by rw [hp1, hp2]
      _ = v2 := dv2.symm
  rw [map_add, map_smul, map_smul, hpv1, hpv2]

private lemma norm_sub_projOp_le {N : ℕ} {v1 v2 : Vec N}
    (hv1 : v1 ≠ 0) (hw : gs2W v1 v2 ≠ 0) (v : Vec N) :
    ‖v - projOp v1 v2 v‖ ≤ ‖v‖ := by
  obtain ⟨h1, h2, h12⟩ := gs_orthonormal hv1 hw
  have h11 : @inner ℝ _ _ (gs1 v1) (gs1 v1) = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have h22 : @inner ℝ _ _ (gs2 v1 v2) (gs2 v1 v2) = 1 := by rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have h21 : @inner ℝ _ _ (gs2 v1 v2) (gs1 v1) = 0 := by rw [real_inner_comm, h12]
  have horth : @inner ℝ _ _ (v - projOp v1 v2 v) (projOp v1 v2 v) = 0 := by
    simp only [projOp, ContinuousLinearMap.add_apply, rank1_apply]
    rw [inner_sub_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial, h11, h22, h12, h21]
    ring
  have hsq : ‖v‖ ^ 2 = ‖v - projOp v1 v2 v‖ ^ 2 + ‖projOp v1 v2 v‖ ^ 2 := by
    have hsum : v = (v - projOp v1 v2 v) + projOp v1 v2 v := by abel
    conv_lhs => rw [hsum]
    rw [norm_add_sq_real, horth]
    ring
  have hle : ‖v - projOp v1 v2 v‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [norm_nonneg (projOp v1 v2 v)]
  nlinarith [norm_nonneg v, norm_nonneg (v - projOp v1 v2 v)]

private lemma projOp_rotOp_invariant {N : ℕ} {v1 v2 v1' v2' : Vec N}
    (hv1 : v1 ≠ 0) (hw : gs2W v1 v2 ≠ 0) (hv1' : v1' ≠ 0) (hw' : gs2W v1' v2' ≠ 0)
    {a b c d : ℝ} (hdet : 0 < a * d - b * c)
    (hv1'_eq : v1' = a • v1 + c • v2) (hv2'_eq : v2' = b • v1 + d • v2) :
    projOp v1' v2' = projOp v1 v2 ∧ rotOp v1' v2' = rotOp v1 v2 := by
  set u1 := gs1 v1
  set u2 := gs2 v1 v2
  set u1' := gs1 v1'
  set u2' := gs2 v1' v2'
  obtain ⟨hu1, hu2, hu12⟩ := gs_orthonormal hv1 hw
  obtain ⟨hu1', hu2', hu12'⟩ := gs_orthonormal hv1' hw'
  obtain ⟨dv1, dv2⟩ := gs_decomp hv1 hw
  obtain ⟨dv1', dv2'⟩ := gs_decomp hv1' hw'
  have h11 : @inner ℝ _ _ u1 u1 = 1 := by rw [real_inner_self_eq_norm_sq, hu1]; norm_num
  have h22 : @inner ℝ _ _ u2 u2 = 1 := by rw [real_inner_self_eq_norm_sq, hu2]; norm_num
  have h12 : @inner ℝ _ _ u1 u2 = 0 := hu12
  have h21 : @inner ℝ _ _ u2 u1 = 0 := by rw [real_inner_comm, h12]
  have hp_u1' : projOp v1 v2 u1' = u1' := by
    change projOp v1 v2 ((‖v1'‖⁻¹ : ℝ) • v1') = (‖v1'‖⁻¹ : ℝ) • v1'
    rw [map_smul, hv1'_eq, projOp_on_span hv1 hw]
  have hp_u2' : projOp v1 v2 u2' = u2' := by
    have h2 : projOp v1 v2 v2' = v2' := by rw [hv2'_eq]; exact projOp_on_span hv1 hw b d
    change projOp v1 v2 ((‖gs2W v1' v2'‖⁻¹ : ℝ) • (v2' - @inner ℝ _ _ v2' u1' • u1')) =
      (‖gs2W v1' v2'‖⁻¹ : ℝ) • (v2' - @inner ℝ _ _ v2' u1' • u1')
    rw [map_smul, map_sub, map_smul, h2, hp_u1']
  set c1 := @inner ℝ _ _ u1' u1
  set c2 := @inner ℝ _ _ u1' u2
  set d1 := @inner ℝ _ _ u2' u1
  set d2 := @inner ℝ _ _ u2' u2
  have hu1'_exp : u1' = c1 • u1 + c2 • u2 := by
    have := hp_u1'.symm
    simpa [projOp, rank1_apply, u1, u2, c1, c2] using this
  have hu2'_exp : u2' = d1 • u1 + d2 • u2 := by
    have := hp_u2'.symm
    simpa [projOp, rank1_apply, u1, u2, d1, d2] using this
  have hcc : c1 ^ 2 + c2 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq u1'
    rw [hu1', one_pow] at h
    conv_lhs at h => rw [hu1'_exp]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right] at h
    simp only [conj_trivial, h11, h22, h12, h21] at h
    linarith
  have hdd : d1 ^ 2 + d2 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq u2'
    rw [hu2', one_pow] at h
    conv_lhs at h => rw [hu2'_exp]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right] at h
    simp only [conj_trivial, h11, h22, h12, h21] at h
    linarith
  have hcd : c1 * d1 + c2 * d2 = 0 := by
    have h : @inner ℝ _ _ u1' u2' = 0 := hu12'
    rw [hu1'_exp, hu2'_exp] at h
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right] at h
    simp only [conj_trivial, h11, h22, h12, h21] at h
    linarith
  set r11 := ‖v1‖
  set r12 := @inner ℝ _ _ v2 u1
  set r22 := ‖gs2W v1 v2‖
  set s11 := ‖v1'‖
  set s12 := @inner ℝ _ _ v2' u1'
  set s22 := ‖gs2W v1' v2'‖
  have dv1u : v1 = r11 • u1 := dv1
  have dv2u : v2 = r12 • u1 + r22 • u2 := dv2
  have dv1u' : v1' = s11 • u1' := dv1'
  have dv2u' : v2' = s12 • u1' + s22 • u2' := dv2'
  have h1a : @inner ℝ _ _ v1' u1 = a * r11 + c * r12 := by
    rw [hv1'_eq, dv1u, dv2u]
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_add_left,
      inner_smul_left, inner_smul_left]
    simp only [conj_trivial, h11, h21]; ring
  have h1b : @inner ℝ _ _ v1' u2 = c * r22 := by
    rw [hv1'_eq, dv1u, dv2u]
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_add_left,
      inner_smul_left, inner_smul_left]
    simp only [conj_trivial, h12, h22]; ring
  have h2a : @inner ℝ _ _ v2' u1 = b * r11 + d * r12 := by
    rw [hv2'_eq, dv1u, dv2u]
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_add_left,
      inner_smul_left, inner_smul_left]
    simp only [conj_trivial, h11, h21]; ring
  have h2b : @inner ℝ _ _ v2' u2 = d * r22 := by
    rw [hv2'_eq, dv1u, dv2u]
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_add_left,
      inner_smul_left, inner_smul_left]
    simp only [conj_trivial, h12, h22]; ring
  have h1a' : @inner ℝ _ _ v1' u1 = s11 * c1 := by
    rw [dv1u', inner_smul_left]; simp [c1]
  have h1b' : @inner ℝ _ _ v1' u2 = s11 * c2 := by
    rw [dv1u', inner_smul_left]; simp [c2]
  have h2a' : @inner ℝ _ _ v2' u1 = s12 * c1 + s22 * d1 := by
    rw [dv2u', inner_add_left, inner_smul_left, inner_smul_left]; simp [c1, d1]
  have h2b' : @inner ℝ _ _ v2' u2 = s12 * c2 + s22 * d2 := by
    rw [dv2u', inner_add_left, inner_smul_left, inner_smul_left]; simp [c2, d2]
  have hdet_eq : s11 * s22 * (c1 * d2 - c2 * d1) = (a * d - b * c) * (r11 * r22) := by
    have e1 : s11 * c1 = a * r11 + c * r12 := h1a'.symm.trans h1a
    have e2 : s11 * c2 = c * r22 := h1b'.symm.trans h1b
    have e3 : s12 * c1 + s22 * d1 = b * r11 + d * r12 := h2a'.symm.trans h2a
    have e4 : s12 * c2 + s22 * d2 = d * r22 := h2b'.symm.trans h2b
    linear_combination (s12 * c2 + s22 * d2) * e1 - (s12 * c1 + s22 * d1) * e2
      + (a * r11 + c * r12) * e4 - (c * r22) * e3
  have hr11 : 0 < r11 := norm_pos_iff.mpr hv1
  have hr22 : 0 < r22 := norm_pos_iff.mpr hw
  have hs11 : 0 < s11 := norm_pos_iff.mpr hv1'
  have hs22 : 0 < s22 := norm_pos_iff.mpr hw'
  have hdet_sq : (c1 * d2 - c2 * d1) ^ 2 = 1 := by
    have hlag : (c1 * d2 - c2 * d1) ^ 2 + (c1 * d1 + c2 * d2) ^ 2 =
        (c1 ^ 2 + c2 ^ 2) * (d1 ^ 2 + d2 ^ 2) := by ring
    rw [hcc, hdd, hcd] at hlag
    linarith
  have hdet_pos : 0 < c1 * d2 - c2 * d1 := by
    have hprod : 0 < (s11 * s22) * (c1 * d2 - c2 * d1) := by
      rw [hdet_eq]; exact mul_pos hdet (mul_pos hr11 hr22)
    exact pos_of_mul_pos_right hprod (mul_pos hs11 hs22).le
  have hdet1 : c1 * d2 - c2 * d1 = 1 := by
    rcases sq_eq_one_iff.mp hdet_sq with h | h
    · exact h
    · linarith
  have hsq0 : (d1 + c2) ^ 2 + (d2 - c1) ^ 2 = 0 := by
    linear_combination hcc + hdd - 2 * hdet1
  have hd1_eq : d1 = -c2 := by
    have h0 : (d1 + c2) ^ 2 = 0 := by nlinarith only [hsq0, sq_nonneg (d1 + c2), sq_nonneg (d2 - c1)]
    have h1 : d1 + c2 = 0 := sq_eq_zero_iff.mp h0
    linarith
  have hd2_eq : d2 = c1 := by
    have h0 : (d2 - c1) ^ 2 = 0 := by nlinarith only [hsq0, sq_nonneg (d1 + c2), sq_nonneg (d2 - c1)]
    have h1 : d2 - c1 = 0 := sq_eq_zero_iff.mp h0
    linarith
  have hu2'_rot : u2' = (-c2) • u1 + c1 • u2 := by rw [hu2'_exp, hd1_eq, hd2_eq]
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    simp only [projOp, ContinuousLinearMap.add_apply, rank1_apply]
    change @inner ℝ _ _ v u1' • u1' + @inner ℝ _ _ v u2' • u2' =
      @inner ℝ _ _ v u1 • u1 + @inner ℝ _ _ v u2 • u2
    rw [hu1'_exp, hu2'_rot, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    set x := @inner ℝ _ _ v u1
    set y := @inner ℝ _ _ v u2
    have hcoeff1 : (c1 * x + c2 * y) * c1 + (-c2 * x + c1 * y) * -c2 = x := by
      linear_combination x * hcc
    have hcoeff2 : (c1 * x + c2 * y) * c2 + (-c2 * x + c1 * y) * c1 = y := by
      linear_combination y * hcc
    calc ((c1 * x + c2 * y) * c1) • u1 + ((c1 * x + c2 * y) * c2) • u2 +
          (((-c2 * x + c1 * y) * -c2) • u1 + ((-c2 * x + c1 * y) * c1) • u2)
        = ((c1 * x + c2 * y) * c1 + (-c2 * x + c1 * y) * -c2) • u1 +
          ((c1 * x + c2 * y) * c2 + (-c2 * x + c1 * y) * c1) • u2 := by
          rw [add_smul, add_smul]; abel
      _ = x • u1 + y • u2 := by rw [hcoeff1, hcoeff2]
  · apply ContinuousLinearMap.ext
    intro v
    simp only [rotOp, ContinuousLinearMap.sub_apply, rank1_apply]
    change @inner ℝ _ _ v u1' • u2' - @inner ℝ _ _ v u2' • u1' =
      @inner ℝ _ _ v u1 • u2 - @inner ℝ _ _ v u2 • u1
    rw [hu1'_exp, hu2'_rot, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    set x := @inner ℝ _ _ v u1
    set y := @inner ℝ _ _ v u2
    have hcoeff1 : (c1 * x + c2 * y) * -c2 - (-c2 * x + c1 * y) * c1 = -y := by
      linear_combination -y * hcc
    have hcoeff2 : (c1 * x + c2 * y) * c1 - (-c2 * x + c1 * y) * c2 = x := by
      linear_combination x * hcc
    calc ((c1 * x + c2 * y) * -c2) • u1 + ((c1 * x + c2 * y) * c1) • u2 -
          (((-c2 * x + c1 * y) * c1) • u1 + ((-c2 * x + c1 * y) * c2) • u2)
        = ((c1 * x + c2 * y) * -c2 - (-c2 * x + c1 * y) * c1) • u1 +
          ((c1 * x + c2 * y) * c1 - (-c2 * x + c1 * y) * c2) • u2 := by
          rw [sub_smul, sub_smul]; abel
      _ = (-y) • u1 + x • u2 := by rw [hcoeff1, hcoeff2]
      _ = x • u2 - y • u1 := by rw [neg_smul]; abel

/-- On a closed ball in R^2, if a C^2 map g : R^2 -> R^N has uniformly lower-bounded
derivative and Lipschitz derivative, then we obtain local quadratic normal bound,
Lipschitz tangent operators, and uniform tangent-plane surjectivity via Banach fixed point. -/
private lemma local_ball_surj {N : ℕ}
    {g : Coordinates → Vec N} {u : Coordinates} {ρ c M : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hM : 0 ≤ M)
    (hMC : M * ρ ≤ c / 4)
    (hdiff : ∀ z ∈ Metric.closedBall u ρ, DifferentiableAt ℝ g z)
    (hlip : ∀ z₁ ∈ Metric.closedBall u ρ, ∀ z₂ ∈ Metric.closedBall u ρ,
      ‖fderiv ℝ g z₁ - fderiv ℝ g z₂‖ ≤ M * ‖z₁ - z₂‖)
    (hlow : ∀ v : Coordinates, c * ‖v‖ ≤ ‖fderiv ℝ g u v‖) :
    let v1 := fderiv ℝ g u b0
    let v2 := fderiv ℝ g u b1
    ∀ w : Vec N, projOp v1 v2 w = w → ‖w‖ < c * ρ / 2 →
      ∃ z ∈ Metric.closedBall u ρ,
        ‖g z - g u‖ ≤ (‖fderiv ℝ g u‖ + c / 4) * (2 / c) * ‖w‖ ∧
        projOp v1 v2 (g z - g u) = w := by
  intro v1 v2 w hwP hwnorm
  have hv1 : v1 ≠ 0 := by
    have hb0 : ‖b0‖ = 1 := by simp [b0]
    have h := hlow b0
    rw [hb0, mul_one] at h
    exact norm_pos_iff.mp (lt_of_lt_of_le hc h)
  have hw_ne : gs2W v1 v2 ≠ 0 := by
    set α := @inner ℝ _ _ v2 (gs1 v1) / ‖v1‖
    have hEq : gs2W v1 v2 = fderiv ℝ g u (b1 - α • b0) := by
      rw [map_sub, map_smul]
      dsimp [gs2W, gs1, v1, v2, α]
      rw [smul_smul, div_eq_mul_inv]
    have hnorm_b : 1 ≤ ‖b1 - α • b0‖ := by
      have hsq : ‖b1 - α • b0‖ ^ 2 = (-α) ^ 2 + 1 ^ 2 := by
        have : b1 - α • b0 = (-α) • b0 + (1 : ℝ) • b1 := by rw [one_smul, neg_smul]; abel
        rw [this, norm_coord_sq]
      nlinarith [norm_nonneg (b1 - α • b0)]
    have := hlow (b1 - α • b0)
    rw [← hEq] at this
    intro h0; rw [h0, norm_zero] at this; nlinarith
  -- Construct explicit right inverse Ainv : Vec N ->L[ℝ] Coordinates of fderiv ℝ g u on range(projOp)
  set A := fderiv ℝ g u
  set r11 := ‖v1‖
  set r12 := @inner ℝ _ _ v2 (gs1 v1)
  set r22 := ‖gs2W v1 v2‖
  have hr11 : 0 < r11 := norm_pos_iff.mpr hv1
  have hr22 : 0 < r22 := norm_pos_iff.mpr hw_ne
  let Ainv : Vec N →L[ℝ] Coordinates :=
    (r11⁻¹ • innerSL ℝ (gs1 v1) - (r12 / (r11 * r22)) • innerSL ℝ (gs2 v1 v2)).smulRight b0 +
    (r22⁻¹ • innerSL ℝ (gs2 v1 v2)).smulRight b1
  have hA_Ainv : ∀ y : Vec N, A (Ainv y) = projOp v1 v2 y := by
    intro y
    obtain ⟨dv1, dv2⟩ := gs_decomp hv1 hw_ne
    have hA1 : A b0 = r11 • gs1 v1 := dv1
    have hA2 : A b1 = r12 • gs1 v1 + r22 • gs2 v1 v2 := dv2
    simp only [Ainv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, map_add, map_smul,
      hA1, hA2, projOp, rank1_apply, innerSL_apply_apply, real_inner_comm]
    set x1 := @inner ℝ _ _ y (gs1 v1)
    set x2 := @inner ℝ _ _ y (gs2 v1 v2)
    rw [smul_add, smul_smul, smul_smul, smul_smul]
    have hc1 : (r11⁻¹ * x1 - r12 / (r11 * r22) * x2) * r11 + r22⁻¹ * x2 * r12 = x1 := by
      field_simp [hr11.ne', hr22.ne']; ring
    have hc2 : r22⁻¹ * x2 * r22 = x2 := by
      field_simp [hr22.ne']
    have hstep1 : ((r11⁻¹ * x1 - r12 / (r11 * r22) * x2) * r11) • gs1 v1 +
          ((r22⁻¹ * x2 * r12) • gs1 v1 + (r22⁻¹ * x2 * r22) • gs2 v1 v2) =
        x1 • gs1 v1 + x2 • gs2 v1 v2 := by
      calc ((r11⁻¹ * x1 - r12 / (r11 * r22) * x2) * r11) • gs1 v1 +
            ((r22⁻¹ * x2 * r12) • gs1 v1 + (r22⁻¹ * x2 * r22) • gs2 v1 v2)
          = ((r11⁻¹ * x1 - r12 / (r11 * r22) * x2) * r11 + r22⁻¹ * x2 * r12) • gs1 v1 +
            (r22⁻¹ * x2 * r22) • gs2 v1 v2 := by rw [add_smul]; abel
        _ = x1 • gs1 v1 + x2 • gs2 v1 v2 := by rw [hc1, hc2]
    exact hstep1
  have hAinv_A : ∀ v : Coordinates, Ainv (A v) = v := by
    intro v
    have h1 : A (Ainv (A v)) = A v := by
      rw [hA_Ainv, coord_decomp v, map_add, map_smul, map_smul]
      exact projOp_on_span hv1 hw_ne (v 0) (v 1)
    have hsub : A (Ainv (A v) - v) = 0 := by rw [map_sub, h1, sub_self]
    have h0 := hlow (Ainv (A v) - v)
    rw [hsub, norm_zero] at h0
    have hnorm0 : ‖Ainv (A v) - v‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hAinv_norm : ∀ y : Vec N, ‖Ainv y‖ ≤ (1 / c) * ‖y‖ := by
    intro y
    have h1 := hlow (Ainv y)
    rw [hA_Ainv] at h1
    have hPnorm : ‖projOp v1 v2 y‖ ≤ ‖y‖ := by
      obtain ⟨h1', h2', h12'⟩ := gs_orthonormal hv1 hw_ne
      have h11 : @inner ℝ _ _ (gs1 v1) (gs1 v1) = 1 := by rw [real_inner_self_eq_norm_sq, h1']; norm_num
      have h22 : @inner ℝ _ _ (gs2 v1 v2) (gs2 v1 v2) = 1 := by rw [real_inner_self_eq_norm_sq, h2']; norm_num
      have h21 : @inner ℝ _ _ (gs2 v1 v2) (gs1 v1) = 0 := by rw [real_inner_comm, h12']
      have horth : @inner ℝ _ _ (y - projOp v1 v2 y) (projOp v1 v2 y) = 0 := by
        simp only [projOp, ContinuousLinearMap.add_apply, rank1_apply]
        rw [inner_sub_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, inner_smul_right, inner_add_left, inner_add_left,
          inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
        simp only [conj_trivial, h11, h22, h12', h21]
        ring
      have hsq : ‖y‖ ^ 2 = ‖y - projOp v1 v2 y‖ ^ 2 + ‖projOp v1 v2 y‖ ^ 2 := by
        have hsum : y = (y - projOp v1 v2 y) + projOp v1 v2 y := by abel
        conv_lhs => rw [hsum]
        rw [norm_add_sq_real, horth]; ring
      nlinarith [norm_nonneg y, norm_nonneg (projOp v1 v2 y), norm_nonneg (y - projOp v1 v2 y)]
    have : c * ‖Ainv y‖ ≤ ‖y‖ := le_trans h1 hPnorm
    rw [one_div_mul_eq_div, le_div_iff₀ hc]
    linarith
  -- Apply Banach fixed point to T(z) = u + Ainv (w - (g z - g u - A (z - u))) on closedBall u ρ
  let T : Coordinates → Coordinates := fun z =>
    u + Ainv (w - (g z - g u - A (z - u)))
  have hT_lip : ∀ z₁ ∈ Metric.closedBall u ρ, ∀ z₂ ∈ Metric.closedBall u ρ,
      ‖T z₁ - T z₂‖ ≤ (1 / 2) * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have hsub : T z₁ - T z₂ = Ainv (-(g z₁ - g z₂ - A (z₁ - z₂))) := by
      dsimp [T]
      rw [add_sub_add_left_eq_sub, ← map_sub]
      congr 1
      rw [map_sub, map_sub, map_sub]
      abel
    rw [hsub]
    have hrem : ‖g z₁ - g z₂ - A (z₁ - z₂)‖ ≤ (M * ρ) * ‖z₁ - z₂‖ := by
      have hconv : Convex ℝ (Metric.closedBall u ρ) := convex_closedBall u ρ
      have hbound : ∀ z ∈ Metric.closedBall u ρ, ‖fderiv ℝ g z - A‖ ≤ M * ρ := by
        intro z hz
        calc ‖fderiv ℝ g z - fderiv ℝ g u‖ ≤ M * ‖z - u‖ :=
              hlip z hz u (Metric.mem_closedBall_self hρ.le)
          _ ≤ M * ρ := mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hz) hM
      have h := Convex.norm_image_sub_le_of_norm_fderiv_le' hdiff hbound hconv hz₂ hz₁
      exact h
    calc ‖Ainv (-(g z₁ - g z₂ - A (z₁ - z₂)))‖
        ≤ (1 / c) * ‖-(g z₁ - g z₂ - A (z₁ - z₂))‖ := hAinv_norm _
      _ = (1 / c) * ‖g z₁ - g z₂ - A (z₁ - z₂)‖ := by rw [norm_neg]
      _ ≤ (1 / c) * ((M * ρ) * ‖z₁ - z₂‖) :=
          mul_le_mul_of_nonneg_left hrem (by positivity)
      _ ≤ (1 / c) * ((c / 4) * ‖z₁ - z₂‖) := by
          gcongr
      _ = (1 / 4) * ‖z₁ - z₂‖ := by field_simp [hc.ne']
      _ ≤ (1 / 2) * ‖z₁ - z₂‖ := by linarith [norm_nonneg (z₁ - z₂)]
  have hT_maps : MapsTo T (Metric.closedBall u ρ) (Metric.closedBall u ρ) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hTu : T u - u = Ainv w := by simp [T]
    have h1 : ‖T u - u‖ ≤ ρ / 2 := by
      rw [hTu]
      calc ‖Ainv w‖ ≤ (1 / c) * ‖w‖ := hAinv_norm w
        _ ≤ (1 / c) * (c * ρ / 2) := mul_le_mul_of_nonneg_left hwnorm.le (by positivity)
        _ = ρ / 2 := by field_simp [hc.ne']
    have h2 : ‖T z - T u‖ ≤ (1 / 2) * ‖z - u‖ := hT_lip z hz u (Metric.mem_closedBall_self hρ.le)
    have hz_le : ‖z - u‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have htri : ‖T z - u‖ ≤ ‖T z - T u‖ + ‖T u - u‖ := by
      have : T z - u = (T z - T u) + (T u - u) := by abel
      rw [this]; exact norm_add_le _ _
    linarith
  let Knn : NNReal := ⟨1 / 2, by norm_num⟩
  have hKlt : Knn < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  have hcontr : ContractingWith Knn (hT_maps.restrict T (Metric.closedBall u ρ) (Metric.closedBall u ρ)) := by
    refine ⟨hKlt, LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    change ‖T x.1 - T y.1‖ ≤ (1 / 2 : ℝ) * ‖x.1 - y.1‖
    exact hT_lip x.1 x.2 y.1 y.2
  have hcomp : IsComplete (Metric.closedBall u ρ) := Metric.isClosed_closedBall.isComplete
  obtain ⟨z, hz_mem, hz_fix, _, _⟩ :=
    hcontr.exists_fixedPoint' hcomp hT_maps (Metric.mem_closedBall_self hρ.le) (edist_ne_top u (T u))
  have hTz : T z = z := hz_fix
  have hA_eq : A (z - u) = projOp v1 v2 (w - (g z - g u - A (z - u))) := by
    have hsub : z - u = Ainv (w - (g z - g u - A (z - u))) := by
      calc z - u = T z - u := by rw [hTz]
        _ = Ainv (w - (g z - g u - A (z - u))) := by dsimp [T]; abel
    conv_lhs => rw [hsub]
    rw [hA_Ainv]
  have hP_Av : projOp v1 v2 (A (z - u)) = A (z - u) := by
    rw [coord_decomp (z - u), map_add, map_smul, map_smul]
    exact projOp_on_span hv1 hw_ne _ _
  have hP_eq : projOp v1 v2 (g z - g u) = w := by
    rw [map_sub (projOp v1 v2), map_sub (projOp v1 v2), hwP, hP_Av] at hA_eq
    have h0 : w - (projOp v1 v2 (g z - g u) - A (z - u)) - A (z - u) = 0 := by
      rw [← hA_eq, sub_self]
    have hneg : projOp v1 v2 (g z - g u) - w =
        -(w - (projOp v1 v2 (g z - g u) - A (z - u)) - A (z - u)) := by abel
    exact sub_eq_zero.mp (by rw [hneg, h0, neg_zero])
  -- Bound ‖z - u‖ ≤ (2 / c) * ‖w‖ and hence ‖g z - g u‖
  have hzu : ‖z - u‖ ≤ (2 / c) * ‖w‖ := by
    have hsub : z - u = (T z - T u) + (T u - u) := by rw [hTz]; abel
    have htri : ‖z - u‖ ≤ ‖T z - T u‖ + ‖T u - u‖ := by rw [hsub]; exact norm_add_le _ _
    have h1 : ‖T z - T u‖ ≤ (1 / 2) * ‖z - u‖ :=
      hT_lip z hz_mem u (Metric.mem_closedBall_self hρ.le)
    have h2 : ‖T u - u‖ ≤ (1 / c) * ‖w‖ := by
      have : T u - u = Ainv w := by simp [T]
      rw [this]; exact hAinv_norm w
    have hscale : 2 * ((1 / c) * ‖w‖) = (2 / c) * ‖w‖ := by ring
    linarith
  have hg_bound : ‖g z - g u‖ ≤ (‖A‖ + c / 4) * (2 / c) * ‖w‖ := by
    have hrem : ‖g z - g u - A (z - u)‖ ≤ (c / 4) * ‖z - u‖ := by
      have hconv : Convex ℝ (Metric.closedBall u ρ) := convex_closedBall u ρ
      have hbound : ∀ x ∈ Metric.closedBall u ρ, ‖fderiv ℝ g x - A‖ ≤ c / 4 := by
        intro x hx
        calc ‖fderiv ℝ g x - fderiv ℝ g u‖ ≤ M * ‖x - u‖ :=
              hlip x hx u (Metric.mem_closedBall_self hρ.le)
          _ ≤ M * ρ := mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hx) hM
          _ ≤ c / 4 := hMC
      exact Convex.norm_image_sub_le_of_norm_fderiv_le' hdiff hbound hconv
        (Metric.mem_closedBall_self hρ.le) hz_mem
    have htri : ‖g z - g u‖ ≤ ‖A (z - u)‖ + ‖g z - g u - A (z - u)‖ := by
      have : g z - g u = A (z - u) + (g z - g u - A (z - u)) := by abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    have hA_le : ‖A (z - u)‖ ≤ ‖A‖ * ‖z - u‖ := ContinuousLinearMap.le_opNorm A (z - u)
    have hnorm_sum : ‖g z - g u‖ ≤ (‖A‖ + c / 4) * ‖z - u‖ := by linarith
    have hpos : 0 ≤ ‖A‖ + c / 4 := by positivity
    calc ‖g z - g u‖ ≤ (‖A‖ + c / 4) * ‖z - u‖ := hnorm_sum
      _ ≤ (‖A‖ + c / 4) * ((2 / c) * ‖w‖) := mul_le_mul_of_nonneg_left hzu hpos
      _ = (‖A‖ + c / 4) * (2 / c) * ‖w‖ := by ring
  exact ⟨z, hz_mem, hg_bound, hP_eq⟩

private lemma norm_projOp_rotOp_sub_le {N : ℕ} {v1 v2 v1' v2' : Vec N} {c B : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B)
    (hv1 : c ≤ ‖v1‖) (hv1' : c ≤ ‖v1'‖)
    (hw : c ≤ ‖gs2W v1 v2‖) (hw' : c ≤ ‖gs2W v1' v2'‖)
    (hb2 : ‖v2‖ ≤ B) (hb2' : ‖v2'‖ ≤ B) :
    let L := 12 / c + 16 * B / c ^ 2
    ‖projOp v1 v2 - projOp v1' v2'‖ ≤ L * max ‖v1 - v1'‖ ‖v2 - v2'‖ ∧
    ‖rotOp v1 v2 - rotOp v1' v2'‖ ≤ L * max ‖v1 - v1'‖ ‖v2 - v2'‖ := by
  intro L
  have hv1_ne : v1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc hv1)
  have hv1'_ne : v1' ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc hv1')
  have hw_ne : gs2W v1 v2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc hw)
  have hw'_ne : gs2W v1' v2' ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc hw')
  obtain ⟨hu1, hu2, _⟩ := gs_orthonormal hv1_ne hw_ne
  obtain ⟨hu1', hu2', _⟩ := gs_orthonormal hv1'_ne hw'_ne
  set d := max ‖v1 - v1'‖ ‖v2 - v2'‖
  have hd_nn : 0 ≤ d := le_trans (norm_nonneg _) (le_max_left _ _)
  have hd1 : ‖v1 - v1'‖ ≤ d := le_max_left _ _
  have hd2 : ‖v2 - v2'‖ ≤ d := le_max_right _ _
  have hdu1 : ‖gs1 v1 - gs1 v1'‖ ≤ (2 / c) * d := by
    calc ‖gs1 v1 - gs1 v1'‖ ≤ (2 / c) * ‖v1 - v1'‖ := norm_normalize_sub_le hc hv1 hv1'
      _ ≤ (2 / c) * d := mul_le_mul_of_nonneg_left hd1 (by positivity)
  have hdw : ‖gs2W v1 v2 - gs2W v1' v2'‖ ≤ (2 + 4 * B / c) * d := by
    have hsplit : gs2W v1 v2 - gs2W v1' v2' =
        (v2 - v2') - (@inner ℝ _ _ (v2 - v2') (gs1 v1) + @inner ℝ _ _ v2' (gs1 v1 - gs1 v1')) • gs1 v1 -
        (@inner ℝ _ _ v2' (gs1 v1')) • (gs1 v1 - gs1 v1') := by
      dsimp [gs2W]
      rw [inner_sub_left, inner_sub_right, smul_sub, add_smul, sub_smul, sub_smul]
      abel
    rw [hsplit]
    have ht1 : ‖(@inner ℝ _ _ (v2 - v2') (gs1 v1) + @inner ℝ _ _ v2' (gs1 v1 - gs1 v1')) • gs1 v1‖
        ≤ d + B * ((2 / c) * d) := by
      rw [norm_smul, hu1, mul_one, Real.norm_eq_abs]
      calc |@inner ℝ _ _ (v2 - v2') (gs1 v1) + @inner ℝ _ _ v2' (gs1 v1 - gs1 v1')|
          ≤ |@inner ℝ _ _ (v2 - v2') (gs1 v1)| + |@inner ℝ _ _ v2' (gs1 v1 - gs1 v1')| := abs_add_le _ _
        _ ≤ ‖v2 - v2'‖ * ‖gs1 v1‖ + ‖v2'‖ * ‖gs1 v1 - gs1 v1'‖ :=
            add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        _ ≤ d * 1 + B * ((2 / c) * d) := by
            rw [hu1]
            exact add_le_add (by linarith) (mul_le_mul hb2' hdu1 (norm_nonneg _) hB)
        _ = d + B * ((2 / c) * d) := by ring
    have ht2 : ‖(@inner ℝ _ _ v2' (gs1 v1')) • (gs1 v1 - gs1 v1')‖ ≤ B * ((2 / c) * d) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |@inner ℝ _ _ v2' (gs1 v1')| * ‖gs1 v1 - gs1 v1'‖
          ≤ (‖v2'‖ * ‖gs1 v1'‖) * ‖gs1 v1 - gs1 v1'‖ :=
            mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
        _ ≤ (B * 1) * ((2 / c) * d) := by
            rw [hu1']
            exact mul_le_mul (by linarith) hdu1 (norm_nonneg _) (by positivity)
        _ = B * ((2 / c) * d) := by ring
    calc ‖(v2 - v2') - _ - _‖
        ≤ ‖(v2 - v2') - _‖ + ‖(@inner ℝ _ _ v2' (gs1 v1')) • (gs1 v1 - gs1 v1')‖ := norm_sub_le _ _
      _ ≤ (‖v2 - v2'‖ + ‖(@inner ℝ _ _ (v2 - v2') (gs1 v1) + @inner ℝ _ _ v2' (gs1 v1 - gs1 v1')) • gs1 v1‖) +
          ‖(@inner ℝ _ _ v2' (gs1 v1')) • (gs1 v1 - gs1 v1')‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (d + (d + B * ((2 / c) * d))) + B * ((2 / c) * d) := by linarith
      _ = (2 + 4 * B / c) * d := by ring
  have hdu2 : ‖gs2 v1 v2 - gs2 v1' v2'‖ ≤ (2 / c) * ((2 + 4 * B / c) * d) := by
    calc ‖gs2 v1 v2 - gs2 v1' v2'‖ ≤ (2 / c) * ‖gs2W v1 v2 - gs2W v1' v2'‖ :=
          norm_normalize_sub_le hc hw hw'
      _ ≤ (2 / c) * ((2 + 4 * B / c) * d) := mul_le_mul_of_nonneg_left hdw (by positivity)
  have hsum_bound : 2 * ‖gs1 v1 - gs1 v1'‖ + 2 * ‖gs2 v1 v2 - gs2 v1' v2'‖ ≤ L * d := by
    have hL : 2 * (2 / c) + 2 * ((2 / c) * (2 + 4 * B / c)) = L := by
      dsimp [L]; ring
    nlinarith [hdu1, hdu2]
  constructor
  · have hsplit : projOp v1 v2 - projOp v1' v2' =
        (rank1 (gs1 v1) (gs1 v1) - rank1 (gs1 v1') (gs1 v1')) +
        (rank1 (gs2 v1 v2) (gs2 v1 v2) - rank1 (gs2 v1' v2') (gs2 v1' v2')) := by
      dsimp [projOp]; abel
    rw [hsplit]
    calc ‖_ + _‖ ≤ ‖rank1 (gs1 v1) (gs1 v1) - rank1 (gs1 v1') (gs1 v1')‖ +
            ‖rank1 (gs2 v1 v2) (gs2 v1 v2) - rank1 (gs2 v1' v2') (gs2 v1' v2')‖ := norm_add_le _ _
      _ ≤ (‖gs1 v1 - gs1 v1'‖ * ‖gs1 v1‖ + ‖gs1 v1'‖ * ‖gs1 v1 - gs1 v1'‖) +
          (‖gs2 v1 v2 - gs2 v1' v2'‖ * ‖gs2 v1 v2‖ + ‖gs2 v1' v2'‖ * ‖gs2 v1 v2 - gs2 v1' v2'‖) :=
          add_le_add (norm_rank1_sub_le _ _ _ _) (norm_rank1_sub_le _ _ _ _)
      _ = 2 * ‖gs1 v1 - gs1 v1'‖ + 2 * ‖gs2 v1 v2 - gs2 v1' v2'‖ := by
          rw [hu1, hu1', hu2, hu2']; ring
      _ ≤ L * d := hsum_bound
  · have hsplit : rotOp v1 v2 - rotOp v1' v2' =
        (rank1 (gs1 v1) (gs2 v1 v2) - rank1 (gs1 v1') (gs2 v1' v2')) -
        (rank1 (gs2 v1 v2) (gs1 v1) - rank1 (gs2 v1' v2') (gs1 v1')) := by
      dsimp [rotOp]; abel
    rw [hsplit]
    calc ‖_ - _‖ ≤ ‖rank1 (gs1 v1) (gs2 v1 v2) - rank1 (gs1 v1') (gs2 v1' v2')‖ +
            ‖rank1 (gs2 v1 v2) (gs1 v1) - rank1 (gs2 v1' v2') (gs1 v1')‖ := norm_sub_le _ _
      _ ≤ (‖gs1 v1 - gs1 v1'‖ * ‖gs2 v1 v2‖ + ‖gs1 v1'‖ * ‖gs2 v1 v2 - gs2 v1' v2'‖) +
          (‖gs2 v1 v2 - gs2 v1' v2'‖ * ‖gs1 v1‖ + ‖gs2 v1' v2'‖ * ‖gs1 v1 - gs1 v1'‖) :=
          add_le_add (norm_rank1_sub_le _ _ _ _) (norm_rank1_sub_le _ _ _ _)
      _ = 2 * ‖gs1 v1 - gs1 v1'‖ + 2 * ‖gs2 v1 v2 - gs2 v1' v2'‖ := by
          rw [hu1, hu1', hu2, hu2']; ring
      _ ≤ L * d := hsum_bound

private lemma gs_lower_of_fderiv_lower {N : ℕ} {A : Coordinates →L[ℝ] Vec N} {c : ℝ}
    (hc : 0 < c) (hlow : ∀ v : Coordinates, c * ‖v‖ ≤ ‖A v‖) :
    c ≤ ‖A b0‖ ∧ c ≤ ‖gs2W (A b0) (A b1)‖ := by
  have hb0 : ‖b0‖ = 1 := by simp [b0]
  have h1 : c ≤ ‖A b0‖ := by simpa [hb0] using hlow b0
  have hv1 : A b0 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc h1)
  set α := @inner ℝ _ _ (A b1) (gs1 (A b0)) / ‖A b0‖
  have hEq : gs2W (A b0) (A b1) = A (b1 - α • b0) := by
    rw [map_sub, map_smul]
    dsimp [gs2W, gs1, α]
    rw [smul_smul, div_eq_mul_inv]
  have hnorm_b : 1 ≤ ‖b1 - α • b0‖ := by
    have hsq : ‖b1 - α • b0‖ ^ 2 = (-α) ^ 2 + 1 ^ 2 := by
      have : b1 - α • b0 = (-α) • b0 + (1 : ℝ) • b1 := by rw [one_smul, neg_smul]; abel
      rw [this, norm_coord_sq]
    nlinarith [norm_nonneg (b1 - α • b0)]
  have h2 : c ≤ ‖gs2W (A b0) (A b1)‖ := by
    rw [hEq]
    calc c = c * 1 := (mul_one c).symm
      _ ≤ c * ‖b1 - α • b0‖ := mul_le_mul_of_nonneg_left hnorm_b hc.le
      _ ≤ ‖A (b1 - α • b0)‖ := hlow (b1 - α • b0)
  exact ⟨h1, h2⟩

private lemma local_ball_bounds {N : ℕ}
    {g : Coordinates → Vec N} {u0 : Coordinates} {ρ c M B : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hMC : M * (2 * ρ) ≤ c / 2)
    (hdiff : ∀ z ∈ Metric.closedBall u0 ρ, DifferentiableAt ℝ g z)
    (hlip : ∀ z₁ ∈ Metric.closedBall u0 ρ, ∀ z₂ ∈ Metric.closedBall u0 ρ,
      ‖fderiv ℝ g z₁ - fderiv ℝ g z₂‖ ≤ M * ‖z₁ - z₂‖)
    (hlow : ∀ z ∈ Metric.closedBall u0 ρ, ∀ v : Coordinates, c * ‖v‖ ≤ ‖fderiv ℝ g z v‖)
    (hup : ∀ z ∈ Metric.closedBall u0 ρ, ‖fderiv ℝ g z‖ ≤ B) :
    let L := 12 / c + 16 * B / c ^ 2
    let Kloc := max (4 * M / c ^ 2) (2 * L * M / c)
    ∀ z₁ ∈ Metric.closedBall u0 ρ, ∀ z₂ ∈ Metric.closedBall u0 ρ,
      let v1 := fderiv ℝ g z₁ b0
      let v2 := fderiv ℝ g z₁ b1
      let v1' := fderiv ℝ g z₂ b0
      let v2' := fderiv ℝ g z₂ b1
      ‖(g z₂ - g z₁) - projOp v1 v2 (g z₂ - g z₁)‖ ≤ Kloc * ‖g z₂ - g z₁‖ ^ 2 ∧
      ‖projOp v1' v2' - projOp v1 v2‖ ≤ Kloc * ‖g z₂ - g z₁‖ ∧
      ‖rotOp v1' v2' - rotOp v1 v2‖ ≤ Kloc * ‖g z₂ - g z₁‖ := by
  intro L Kloc z₁ hz₁ z₂ hz₂ v1 v2 v1' v2'
  have hconv : Convex ℝ (Metric.closedBall u0 ρ) := convex_closedBall u0 ρ
  have hseg_sub : segment ℝ z₁ z₂ ⊆ Metric.closedBall u0 ρ := hconv.segment_subset hz₁ hz₂
  have hrem : ‖g z₂ - g z₁ - fderiv ℝ g z₁ (z₂ - z₁)‖ ≤ M * ‖z₂ - z₁‖ ^ 2 := by
    have hbound : ∀ z ∈ segment ℝ z₁ z₂, ‖fderiv ℝ g z - fderiv ℝ g z₁‖ ≤ M * ‖z₂ - z₁‖ := by
      intro z hz
      have hzm := hseg_sub hz
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      have hsub : a • z₁ + b • z₂ - z₁ = b • (z₂ - z₁) := by
        have ha' : a = 1 - b := by linarith
        rw [ha', sub_smul, one_smul, smul_sub]; abel
      have hle : ‖a • z₁ + b • z₂ - z₁‖ ≤ ‖z₂ - z₁‖ := by
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
        have hb1 : b ≤ 1 := by linarith
        nlinarith [norm_nonneg (z₂ - z₁)]
      calc ‖fderiv ℝ g (a • z₁ + b • z₂) - fderiv ℝ g z₁‖
          ≤ M * ‖a • z₁ + b • z₂ - z₁‖ := hlip _ hzm z₁ hz₁
        _ ≤ M * ‖z₂ - z₁‖ := mul_le_mul_of_nonneg_left hle hM
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => hdiff z (hseg_sub hz)) hbound (convex_segment z₁ z₂)
      (left_mem_segment ℝ z₁ z₂) (right_mem_segment ℝ z₁ z₂)
    calc ‖g z₂ - g z₁ - fderiv ℝ g z₁ (z₂ - z₁)‖
        ≤ M * ‖z₂ - z₁‖ * ‖z₂ - z₁‖ := h
      _ = M * ‖z₂ - z₁‖ ^ 2 := by ring
  have hdist_le : ‖z₂ - z₁‖ ≤ 2 * ρ := by
    have h1 : ‖z₁ - u0‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz₁
    have h2 : ‖z₂ - u0‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz₂
    have hsub : z₂ - z₁ = (z₂ - u0) - (z₁ - u0) := by abel
    rw [hsub]
    calc ‖(z₂ - u0) - (z₁ - u0)‖ ≤ ‖z₂ - u0‖ + ‖z₁ - u0‖ := norm_sub_le _ _
      _ ≤ ρ + ρ := add_le_add h2 h1
      _ = 2 * ρ := by ring
  have hbilip : (c / 2) * ‖z₂ - z₁‖ ≤ ‖g z₂ - g z₁‖ := by
    have hA : c * ‖z₂ - z₁‖ ≤ ‖fderiv ℝ g z₁ (z₂ - z₁)‖ := hlow z₁ hz₁ (z₂ - z₁)
    have htri : ‖fderiv ℝ g z₁ (z₂ - z₁)‖ ≤
        ‖g z₂ - g z₁‖ + ‖g z₂ - g z₁ - fderiv ℝ g z₁ (z₂ - z₁)‖ := by
      have : fderiv ℝ g z₁ (z₂ - z₁) = (g z₂ - g z₁) - (g z₂ - g z₁ - fderiv ℝ g z₁ (z₂ - z₁)) := by abel
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    have hrem2 : M * ‖z₂ - z₁‖ ^ 2 ≤ (c / 2) * ‖z₂ - z₁‖ := by
      calc M * ‖z₂ - z₁‖ ^ 2 = (M * ‖z₂ - z₁‖) * ‖z₂ - z₁‖ := by ring
        _ ≤ (M * (2 * ρ)) * ‖z₂ - z₁‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist_le hM) (norm_nonneg _)
        _ ≤ (c / 2) * ‖z₂ - z₁‖ := mul_le_mul_of_nonneg_right hMC (norm_nonneg _)
    linarith
  have hdz_le : ‖z₂ - z₁‖ ≤ (2 / c) * ‖g z₂ - g z₁‖ := by
    have : ‖z₂ - z₁‖ * (c / 2) ≤ ‖g z₂ - g z₁‖ := by linarith
    calc ‖z₂ - z₁‖ = (2 / c) * ((c / 2) * ‖z₂ - z₁‖) := by field_simp [hc.ne']
      _ ≤ (2 / c) * ‖g z₂ - g z₁‖ := mul_le_mul_of_nonneg_left hbilip (by positivity)
  obtain ⟨hv1, hw1⟩ := gs_lower_of_fderiv_lower hc (hlow z₁ hz₁)
  obtain ⟨hv1', hw1'⟩ := gs_lower_of_fderiv_lower hc (hlow z₂ hz₂)
  have hv1_ne : v1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc hv1)
  have hw1_ne : gs2W v1 v2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc hw1)
  have hquad : ‖(g z₂ - g z₁) - projOp v1 v2 (g z₂ - g z₁)‖ ≤ Kloc * ‖g z₂ - g z₁‖ ^ 2 := by
    have hPA : projOp v1 v2 (fderiv ℝ g z₁ (z₂ - z₁)) = fderiv ℝ g z₁ (z₂ - z₁) := by
      rw [coord_decomp (z₂ - z₁), map_add, map_smul, map_smul]
      exact projOp_on_span hv1_ne hw1_ne _ _
    have hsub : (g z₂ - g z₁) - projOp v1 v2 (g z₂ - g z₁) =
        (g z₂ - g z₁ - fderiv ℝ g z₁ (z₂ - z₁)) -
          projOp v1 v2 (g z₂ - g z₁ - fderiv ℝ g z₁ (z₂ - z₁)) := by
      conv_rhs => rw [map_sub (projOp v1 v2), hPA]
      abel
    rw [hsub]
    calc ‖_ - projOp v1 v2 _‖
        ≤ ‖g z₂ - g z₁ - fderiv ℝ g z₁ (z₂ - z₁)‖ := norm_sub_projOp_le hv1_ne hw1_ne _
      _ ≤ M * ‖z₂ - z₁‖ ^ 2 := hrem
      _ ≤ M * ((2 / c) * ‖g z₂ - g z₁‖) ^ 2 := by
          gcongr
      _ = (4 * M / c ^ 2) * ‖g z₂ - g z₁‖ ^ 2 := by ring
      _ ≤ Kloc * ‖g z₂ - g z₁‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have hb0_norm : ‖b0‖ = 1 := by simp [b0]
  have hb1_norm : ‖b1‖ = 1 := by simp [b1]
  have hv2_le : ‖v2‖ ≤ B := by
    calc ‖fderiv ℝ g z₁ b1‖ ≤ ‖fderiv ℝ g z₁‖ * ‖b1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ B * 1 := by rw [hb1_norm]; exact mul_le_mul_of_nonneg_right (hup z₁ hz₁) (by norm_num)
      _ = B := mul_one B
  have hv2'_le : ‖v2'‖ ≤ B := by
    calc ‖fderiv ℝ g z₂ b1‖ ≤ ‖fderiv ℝ g z₂‖ * ‖b1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ B * 1 := by rw [hb1_norm]; exact mul_le_mul_of_nonneg_right (hup z₂ hz₂) (by norm_num)
      _ = B := mul_one B
  obtain ⟨hPdiff, hJdiff⟩ := norm_projOp_rotOp_sub_le hc hB hv1' hv1 hw1' hw1 hv2'_le hv2_le
  have hmax_le : max ‖v1' - v1‖ ‖v2' - v2‖ ≤ M * ‖z₂ - z₁‖ := by
    refine max_le ?_ ?_
    · calc ‖fderiv ℝ g z₂ b0 - fderiv ℝ g z₁ b0‖
          = ‖(fderiv ℝ g z₂ - fderiv ℝ g z₁) b0‖ := rfl
        _ ≤ ‖fderiv ℝ g z₂ - fderiv ℝ g z₁‖ * ‖b0‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖z₂ - z₁‖ := by rw [hb0_norm, mul_one]; exact hlip z₂ hz₂ z₁ hz₁
    · calc ‖fderiv ℝ g z₂ b1 - fderiv ℝ g z₁ b1‖
          = ‖(fderiv ℝ g z₂ - fderiv ℝ g z₁) b1‖ := rfl
        _ ≤ ‖fderiv ℝ g z₂ - fderiv ℝ g z₁‖ * ‖b1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖z₂ - z₁‖ := by rw [hb1_norm, mul_one]; exact hlip z₂ hz₂ z₁ hz₁
  have hLnn : 0 ≤ L := by dsimp [L]; positivity
  have hLM_le : L * max ‖v1' - v1‖ ‖v2' - v2‖ ≤ Kloc * ‖g z₂ - g z₁‖ := by
    calc L * max ‖v1' - v1‖ ‖v2' - v2‖
        ≤ L * (M * ‖z₂ - z₁‖) := mul_le_mul_of_nonneg_left hmax_le hLnn
      _ ≤ L * (M * ((2 / c) * ‖g z₂ - g z₁‖)) := by gcongr
      _ = (2 * L * M / c) * ‖g z₂ - g z₁‖ := by ring
      _ ≤ Kloc * ‖g z₂ - g z₁‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  exact ⟨hquad, le_trans hPdiff hLM_le, le_trans hJdiff hLM_le⟩

private lemma exists_lower_bound_of_injective {N : ℕ} (A : Coordinates →L[ℝ] Vec N)
    (hinj : Function.Injective A) :
    ∃ c > 0, ∀ v : Coordinates, c * ‖v‖ ≤ ‖A v‖ := by
  have hcomp : IsCompact (Metric.sphere (0 : Coordinates) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : Coordinates) 1).Nonempty := ⟨b0, by simp [b0]⟩
  have hcont : ContinuousOn (fun v : Coordinates => ‖A v‖) (Metric.sphere 0 1) :=
    (A.continuous.norm).continuousOn
  obtain ⟨v0, hv0_mem, hv0_min⟩ := hcomp.exists_isMinOn hne hcont
  have hv0_norm : ‖v0‖ = 1 := mem_sphere_zero_iff_norm.mp hv0_mem
  have hv0_ne : v0 ≠ 0 := by intro h; rw [h, norm_zero] at hv0_norm; norm_num at hv0_norm
  have hc_pos : 0 < ‖A v0‖ := by
    rw [norm_pos_iff]
    intro h0
    exact hv0_ne (hinj (h0.trans (map_zero A).symm))
  refine ⟨‖A v0‖, hc_pos, fun v => ?_⟩
  by_cases hv : v = 0
  · rw [hv, map_zero, norm_zero, mul_zero]
    exact norm_nonneg _
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : Coordinates := (‖v‖⁻¹ : ℝ) • v
    have hu_mem : u ∈ Metric.sphere (0 : Coordinates) 1 := by
      rw [mem_sphere_zero_iff_norm]
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    have hmin : ‖A v0‖ ≤ ‖A u‖ := hv0_min hu_mem
    have hAu : ‖A u‖ = ‖v‖⁻¹ * ‖A v‖ := by
      dsimp [u]
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos]
    rw [hAu] at hmin
    have hmul := mul_le_mul_of_nonneg_right hmin hv_pos.le
    have hcancel : ‖v‖⁻¹ * ‖A v‖ * ‖v‖ = ‖A v‖ := by
      rw [mul_comm (‖v‖⁻¹ * ‖A v‖), ← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul]
    linarith

private lemma det_coord_clm (T : Coordinates →L[ℝ] Coordinates) :
    LinearMap.det T.toLinearMap = (T b0) 0 * (T b1) 1 - (T b1) 0 * (T b0) 1 := by
  let eb := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix eb T.toLinearMap, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix eb eb T.toLinearMap 0 0 = (T b0) 0 := by
    simp [LinearMap.toMatrix_apply, eb, b0, EuclideanSpace.basisFun_apply]
  have h11 : LinearMap.toMatrix eb eb T.toLinearMap 1 1 = (T b1) 1 := by
    simp [LinearMap.toMatrix_apply, eb, b1, EuclideanSpace.basisFun_apply]
  have h01 : LinearMap.toMatrix eb eb T.toLinearMap 0 1 = (T b1) 0 := by
    simp [LinearMap.toMatrix_apply, eb, b1, EuclideanSpace.basisFun_apply]
  have h10 : LinearMap.toMatrix eb eb T.toLinearMap 1 0 = (T b0) 1 := by
    simp [LinearMap.toMatrix_apply, eb, b0, EuclideanSpace.basisFun_apply]
  rw [h00, h11, h01, h10]

private lemma exists_local_ball_of_contDiff {N : ℕ}
    {g : Coordinates → Vec N} {u0 : Coordinates} {Tgt : Set Coordinates}
    (hopen : IsOpen Tgt) (hu0 : u0 ∈ Tgt)
    (hcd : ∀ u ∈ Tgt, ContDiffAt ℝ ∞ g u)
    (hinj : Function.Injective (fderiv ℝ g u0)) :
    ∃ (ρ c M B : ℝ), 0 < ρ ∧ 0 < c ∧ 0 ≤ M ∧ 0 ≤ B ∧
      M * (4 * ρ) ≤ c / 4 ∧
      Metric.closedBall u0 (2 * ρ) ⊆ Tgt ∧
      (∀ z ∈ Metric.closedBall u0 (2 * ρ), DifferentiableAt ℝ g z) ∧
      (∀ z₁ ∈ Metric.closedBall u0 (2 * ρ), ∀ z₂ ∈ Metric.closedBall u0 (2 * ρ),
        ‖fderiv ℝ g z₁ - fderiv ℝ g z₂‖ ≤ M * ‖z₁ - z₂‖) ∧
      (∀ z ∈ Metric.closedBall u0 (2 * ρ), ∀ v : Coordinates,
        c * ‖v‖ ≤ ‖fderiv ℝ g z v‖) ∧
      (∀ z ∈ Metric.closedBall u0 (2 * ρ), ‖fderiv ℝ g z‖ ≤ B) := by
  obtain ⟨c2, hc2, hlow0⟩ := exists_lower_bound_of_injective (fderiv ℝ g u0) hinj
  let c := c2 / 2
  have hc : 0 < c := by positivity
  have hfd_inf : ContDiffAt ℝ ∞ (fderiv ℝ g) u0 := (hcd u0 hu0).fderiv_right (by simp)
  have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ g) u0 := hfd_inf.of_le (by simp)
  have hfd2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ g)) u0 :=
    hfd_cd.continuousAt_fderiv (by simp)
  let M : ℝ := ‖fderiv ℝ (fderiv ℝ g) u0‖ + 1
  have hM_nn : 0 ≤ M := by positivity
  have hM_pos : 0 < M := by positivity
  have hnhd1 : {z | ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ M} ∈ 𝓝 u0 := by
    have hball : Metric.ball (fderiv ℝ (fderiv ℝ g) u0) 1 ∈ 𝓝 (fderiv ℝ (fderiv ℝ g) u0) :=
      Metric.ball_mem_nhds (fderiv ℝ (fderiv ℝ g) u0) zero_lt_one
    filter_upwards [hfd2_cont.preimage_mem_nhds hball] with z hz
    have hlt : dist (fderiv ℝ (fderiv ℝ g) z) (fderiv ℝ (fderiv ℝ g) u0) < 1 :=
      Metric.mem_ball.mp hz
    have h0 : dist (fderiv ℝ (fderiv ℝ g) z) 0 ≤
        dist (fderiv ℝ (fderiv ℝ g) z) (fderiv ℝ (fderiv ℝ g) u0) +
        dist (fderiv ℝ (fderiv ℝ g) u0) 0 :=
      dist_triangle _ _ _
    have hn1 : ‖fderiv ℝ (fderiv ℝ g) z‖ = dist (fderiv ℝ (fderiv ℝ g) z) 0 :=
      (dist_zero_right (fderiv ℝ (fderiv ℝ g) z)).symm
    have hn2 : ‖fderiv ℝ (fderiv ℝ g) u0‖ = dist (fderiv ℝ (fderiv ℝ g) u0) 0 :=
      (dist_zero_right (fderiv ℝ (fderiv ℝ g) u0)).symm
    change ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ M
    dsimp [M]; linarith
  have hnhd2 : {z | DifferentiableAt ℝ (fderiv ℝ g) z} ∈ 𝓝 u0 :=
    (hfd_cd.eventually (by simp)).mono (fun _ hz => hz.differentiableAt_one)
  have hnhd3 : Tgt ∈ 𝓝 u0 := hopen.mem_nhds hu0
  have hnhd := Filter.inter_mem (Filter.inter_mem hnhd1 hnhd2) hnhd3
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hnhd
  let ρ : ℝ := min (δ / 4) (c / (16 * M))
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hsub_ball : Metric.closedBall u0 (2 * ρ) ⊆ Metric.ball u0 δ := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    have h1 : ρ ≤ δ / 4 := min_le_left _ _
    linarith
  have hMC : M * (4 * ρ) ≤ c / 4 := by
    have h1 : ρ ≤ c / (16 * M) := min_le_right _ _
    have h2 : 16 * M * ρ ≤ c := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 16 * M)
      rwa [mul_div_cancel₀ _ (by positivity : 16 * M ≠ 0)] at this
    linarith
  have hlip : ∀ z₁ ∈ Metric.closedBall u0 (2 * ρ), ∀ z₂ ∈ Metric.closedBall u0 (2 * ρ),
      ‖fderiv ℝ g z₁ - fderiv ℝ g z₂‖ ≤ M * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have hdiff_fd : ∀ z ∈ Metric.closedBall u0 (2 * ρ), DifferentiableAt ℝ (fderiv ℝ g) z :=
      fun z hz => (hδ_ball (hsub_ball hz)).1.2
    have hbound_fd : ∀ z ∈ Metric.closedBall u0 (2 * ρ), ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ M :=
      fun z hz => (hδ_ball (hsub_ball hz)).1.1
    exact Convex.norm_image_sub_le_of_norm_fderiv_le hdiff_fd hbound_fd
      (convex_closedBall u0 (2 * ρ)) hz₂ hz₁
  have hlow : ∀ z ∈ Metric.closedBall u0 (2 * ρ), ∀ v : Coordinates,
      c * ‖v‖ ≤ ‖fderiv ℝ g z v‖ := by
    intro z hz v
    have hd : ‖fderiv ℝ g z - fderiv ℝ g u0‖ ≤ c := by
      calc ‖fderiv ℝ g z - fderiv ℝ g u0‖
          ≤ M * ‖z - u0‖ := hlip z hz u0 (Metric.mem_closedBall_self (by positivity))
        _ ≤ M * (2 * ρ) := mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hz) hM_nn
        _ ≤ c := by linarith
    have h1 : c2 * ‖v‖ ≤ ‖fderiv ℝ g u0 v‖ := hlow0 v
    have h2 : ‖fderiv ℝ g u0 v - fderiv ℝ g z v‖ ≤ c * ‖v‖ := by
      have : fderiv ℝ g u0 v - fderiv ℝ g z v = -(fderiv ℝ g z - fderiv ℝ g u0) v := by simp
      rw [this, norm_neg]
      exact le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right hd (norm_nonneg v))
    have htri : ‖fderiv ℝ g u0 v‖ ≤ ‖fderiv ℝ g z v‖ + ‖fderiv ℝ g u0 v - fderiv ℝ g z v‖ := by
      have : fderiv ℝ g u0 v = fderiv ℝ g z v + (fderiv ℝ g u0 v - fderiv ℝ g z v) := by abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    dsimp [c] at *; linarith
  let B : ℝ := ‖fderiv ℝ g u0‖ + c
  have hB_nn : 0 ≤ B := by positivity
  have hup : ∀ z ∈ Metric.closedBall u0 (2 * ρ), ‖fderiv ℝ g z‖ ≤ B := by
    intro z hz
    have hd : ‖fderiv ℝ g z - fderiv ℝ g u0‖ ≤ c := by
      calc ‖fderiv ℝ g z - fderiv ℝ g u0‖
          ≤ M * ‖z - u0‖ := hlip z hz u0 (Metric.mem_closedBall_self (by positivity))
        _ ≤ M * (2 * ρ) := mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hz) hM_nn
        _ ≤ c := by linarith
    have htri : ‖fderiv ℝ g z‖ ≤ ‖fderiv ℝ g u0‖ + ‖fderiv ℝ g z - fderiv ℝ g u0‖ := by
      have : fderiv ℝ g z = fderiv ℝ g u0 + (fderiv ℝ g z - fderiv ℝ g u0) := by abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    dsimp [B]; linarith
  exact ⟨ρ, c, M, B, hρ_pos, hc, hM_nn, hB_nn, hMC,
    fun z hz => (hδ_ball (hsub_ball hz)).2,
    fun z hz => (hcd z (hδ_ball (hsub_ball hz)).2).differentiableAt (by simp),
    hlip, hlow, hup⟩

private lemma exists_off_diag_sep {S : Type} [TopologicalSpace S] [CompactSpace S]
    {N : ℕ} {e : S → Vec N} (he_cont : Continuous e) (he_inj : Function.Injective e)
    {Udiag : Set (S × S)} (hopen : IsOpen Udiag) (hdiag : ∀ x : S, (x, x) ∈ Udiag) :
    ∃ δ > 0, ∀ x y : S, (x, y) ∉ Udiag → δ ≤ ‖e y - e x‖ := by
  by_cases hemp : Udiagᶜ = ∅
  · refine ⟨1, zero_lt_one, fun x y hnot => ?_⟩
    have : (x, y) ∈ (∅ : Set (S × S)) := hemp ▸ hnot
    exact this.elim
  · have hne : Udiagᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hcomp : IsCompact Udiagᶜ := hopen.isClosed_compl.isCompact
    have hcont : ContinuousOn (fun q : S × S => ‖e q.2 - e q.1‖) Udiagᶜ :=
      (((he_cont.comp continuous_snd).sub (he_cont.comp continuous_fst)).norm).continuousOn
    obtain ⟨⟨x0, y0⟩, hxy_mem, hxy_min⟩ := hcomp.exists_isMinOn hne hcont
    have hxy_ne : x0 ≠ y0 := fun h => hxy_mem (h ▸ hdiag x0)
    have hpos : 0 < ‖e y0 - e x0‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      exact fun h => hxy_ne (he_inj h.symm)
    exact ⟨‖e y0 - e x0‖, hpos, fun x y hnot => isMinOn_iff.mp hxy_min (x, y) hnot⟩

private lemma build_global_reach {S : Type} [TopologicalSpace S] [CompactSpace S]
    {N : ℕ} (e : S → Vec N) (he_cont : Continuous e) (he_inj : Function.Injective e)
    (charts : S → OpenPartialHomeomorph S Coordinates)
    (hcharts_mem : ∀ p : S, p ∈ (charts p).source)
    (P J : S → (Vec N →L[ℝ] Vec N))
    (hPJ_chart : ∀ p x : S, x ∈ (charts p).source →
      let A := fderiv ℝ (e ∘ (charts p).symm) (charts p x)
      P x = projOp (A b0) (A b1) ∧ J x = rotOp (A b0) (A b1))
    (ρOf cOf MOf BOf : S → ℝ)
    (hloc_spec : ∀ p : S,
      0 < ρOf p ∧ 0 < cOf p ∧ 0 ≤ MOf p ∧ 0 ≤ BOf p ∧
      MOf p * (4 * ρOf p) ≤ cOf p / 4 ∧
      Metric.closedBall (charts p p) (2 * ρOf p) ⊆ (charts p).target ∧
      (∀ z ∈ Metric.closedBall (charts p p) (2 * ρOf p), DifferentiableAt ℝ (e ∘ (charts p).symm) z) ∧
      (∀ z₁ ∈ Metric.closedBall (charts p p) (2 * ρOf p),
        ∀ z₂ ∈ Metric.closedBall (charts p p) (2 * ρOf p),
        ‖fderiv ℝ (e ∘ (charts p).symm) z₁ - fderiv ℝ (e ∘ (charts p).symm) z₂‖ ≤ MOf p * ‖z₁ - z₂‖) ∧
      (∀ z ∈ Metric.closedBall (charts p p) (2 * ρOf p), ∀ v : Coordinates,
        cOf p * ‖v‖ ≤ ‖fderiv ℝ (e ∘ (charts p).symm) z v‖) ∧
      (∀ z ∈ Metric.closedBall (charts p p) (2 * ρOf p),
        ‖fderiv ℝ (e ∘ (charts p).symm) z‖ ≤ BOf p)) :
    ∃ (K r₀ : ℝ),
      0 < K ∧ 0 < r₀ ∧ Continuous e ∧ Function.Injective e ∧ Continuous P ∧ Continuous J ∧
      (∀ x : S, ∃ e₁ e₂ : Vec N,
        ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ @inner ℝ _ _ e₁ e₂ = 0 ∧
        (∀ v, P x v = @inner ℝ _ _ v e₁ • e₁ + @inner ℝ _ _ v e₂ • e₂) ∧
        (∀ v, J x v = @inner ℝ _ _ v e₁ • e₂ - @inner ℝ _ _ v e₂ • e₁)) ∧
      (∀ x y : S, ‖(e y - e x) - P x (e y - e x)‖ ≤ K * ‖e y - e x‖ ^ 2) ∧
      (∀ x y : S, ‖P y - P x‖ ≤ K * ‖e y - e x‖) ∧
      (∀ x y : S, ‖J y - J x‖ ≤ K * ‖e y - e x‖) ∧
      (∀ x : S, ∀ w : Vec N, P x w = w → ‖w‖ < r₀ →
        ∃ y : S, ‖e y - e x‖ < 2 * r₀ ∧ P x (e y - e x) = w) := by
  let W (p : S) : Set S := (charts p).symm '' Metric.ball (charts p p) (ρOf p)
  have hW_open : ∀ p : S, IsOpen (W p) := by
    intro p
    have hsub : Metric.ball (charts p p) (ρOf p) ⊆ (charts p).target := by
      intro z hz
      apply (hloc_spec p).2.2.2.2.2.1
      rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hz; linarith [(hloc_spec p).1]
    exact (charts p).symm.isOpen_image_of_subset_source Metric.isOpen_ball hsub
  have hW_mem : ∀ p : S, p ∈ W p := by
    intro p
    exact ⟨charts p p, Metric.mem_ball_self (hloc_spec p).1, (charts p).left_inv (hcharts_mem p)⟩
  have hW_sub_src : ∀ p : S, W p ⊆ (charts p).source := by
    rintro p x ⟨z, hz, rfl⟩
    have hzt : z ∈ (charts p).target := (hloc_spec p).2.2.2.2.2.1 (by
      rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hz; linarith [(hloc_spec p).1])
    exact (charts p).map_target hzt
  have hW_chart_ball : ∀ p x, x ∈ W p → charts p x ∈ Metric.ball (charts p p) (ρOf p) := by
    rintro p x ⟨z, hz, rfl⟩
    have hzt : z ∈ (charts p).target := (hloc_spec p).2.2.2.2.2.1 (by
      rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hz; linarith [(hloc_spec p).1])
    rwa [(charts p).right_inv hzt]
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover W hW_open
    (fun x _ => mem_iUnion.mpr ⟨x, hW_mem x⟩)
  have hF_mem : ∀ x : S, ∃ p ∈ F, x ∈ W p := by
    intro x; simpa using hF_cov (mem_univ x)
  let LOf (p : S) : ℝ := 12 / cOf p + 16 * BOf p / (cOf p) ^ 2
  let KOf (p : S) : ℝ := max (4 * MOf p / (cOf p) ^ 2) (2 * LOf p * MOf p / cOf p)
  have hKOf_nn : ∀ p : S, 0 ≤ KOf p := by
    intro p; have hs := hloc_spec p
    exact le_trans (div_nonneg (mul_nonneg (by norm_num) hs.2.2.1) (sq_nonneg _)) (le_max_left _ _)
  let Udiag : Set (S × S) := ⋃ p ∈ F, W p ×ˢ W p
  have hUdiag_open : IsOpen Udiag :=
    isOpen_biUnion (fun p _ => (hW_open p).prod (hW_open p))
  have hδ_off_ex : ∃ δ > 0, ∀ x y : S, (x, y) ∉ Udiag → δ ≤ ‖e y - e x‖ :=
    exists_off_diag_sep he_cont he_inj hUdiag_open (fun x => by
      obtain ⟨p, hpF, hxp⟩ := hF_mem x
      exact mem_biUnion hpF ⟨hxp, hxp⟩)
  obtain ⟨δ_off, hδ_off_pos, hδ_off⟩ := hδ_off_ex
  let K : ℝ := (∑ p ∈ F, KOf p) + 4 / δ_off + 1
  have hK_pos : 0 < K := by
    have hsum : 0 ≤ ∑ p ∈ F, KOf p := Finset.sum_nonneg (fun p _ => hKOf_nn p)
    have hdiv : 0 < 4 / δ_off := div_pos (by norm_num) hδ_off_pos
    dsimp [K]; linarith
  have hKOf_le_K : ∀ p ∈ F, KOf p ≤ K := by
    intro p hpF
    have h1 : KOf p ≤ ∑ q ∈ F, KOf q :=
      Finset.single_le_sum (fun q _ => hKOf_nn q) hpF
    dsimp [K]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) hδ_off_pos]
  let invR (p : S) : ℝ := 2 / (cOf p * ρOf p) + (BOf p + cOf p / 4) * (2 / cOf p) * (2 * K)
  have hinvR_nn : ∀ p : S, 0 ≤ invR p := by
    intro p; have hs := hloc_spec p
    have h1 : 0 ≤ 2 / (cOf p * ρOf p) :=
      div_nonneg (by norm_num) (mul_nonneg hs.2.1.le hs.1.le)
    have h2 : 0 ≤ (BOf p + cOf p / 4) * (2 / cOf p) * (2 * K) :=
      mul_nonneg (mul_nonneg (add_nonneg hs.2.2.2.1 (div_nonneg hs.2.1.le (by norm_num)))
        (div_nonneg (by norm_num) hs.2.1.le)) (mul_nonneg (by norm_num) hK_pos.le)
    exact add_nonneg h1 h2
  let Rden : ℝ := (∑ p ∈ F, invR p) + 1
  have hRden_pos : 0 < Rden := by
    have hsum : 0 ≤ ∑ p ∈ F, invR p := Finset.sum_nonneg (fun p _ => hinvR_nn p)
    dsimp [Rden]; linarith
  let r₀ : ℝ := 1 / Rden
  have hr0_pos : 0 < r₀ := div_pos zero_lt_one hRden_pos
  have hr0_le : ∀ p ∈ F,
      r₀ ≤ cOf p * ρOf p / 2 ∧
      (BOf p + cOf p / 4) * (2 / cOf p) * r₀ ≤ 1 / (2 * K) := by
    intro p hpF
    have hs := hloc_spec p
    have hle_sum : invR p ≤ Rden := by
      have h1 : invR p ≤ ∑ q ∈ F, invR q := Finset.single_le_sum (fun q _ => hinvR_nn q) hpF
      dsimp [Rden]; linarith
    have h1pos : 0 < 2 / (cOf p * ρOf p) :=
      div_pos (by norm_num) (mul_pos hs.2.1 hs.1)
    have h2pos : 0 < (BOf p + cOf p / 4) * (2 / cOf p) * (2 * K) :=
      mul_pos (mul_pos (add_pos_of_nonneg_of_pos hs.2.2.2.1 (div_pos hs.2.1 (by norm_num)))
        (div_pos (by norm_num) hs.2.1)) (mul_pos (by norm_num) hK_pos)
    have h1le : 2 / (cOf p * ρOf p) ≤ Rden := by dsimp [invR] at hle_sum; linarith
    have h2le : (BOf p + cOf p / 4) * (2 / cOf p) * (2 * K) ≤ Rden := by
      dsimp [invR] at hle_sum; linarith
    refine ⟨?_, ?_⟩
    · dsimp [r₀]
      rw [div_le_iff₀ hRden_pos]
      have hcr_nn : 0 ≤ cOf p * ρOf p / 2 :=
        div_nonneg (mul_nonneg hs.2.1.le hs.1.le) (by norm_num)
      have := mul_le_mul_of_nonneg_left h1le hcr_nn
      have hcancel : cOf p * ρOf p / 2 * (2 / (cOf p * ρOf p)) = 1 := by
        field_simp [hs.1.ne', hs.2.1.ne']
      linarith
    · dsimp [r₀]
      have hmul : (BOf p + cOf p / 4) * (2 / cOf p) * (1 / Rden) ≤ 1 / (2 * K) := by
        rw [mul_one_div, div_le_div_iff₀ hRden_pos (mul_pos (by norm_num) hK_pos)]
        linarith
      exact hmul
  have hframe_all : ∀ x : S, ∃ e₁ e₂ : Vec N,
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ @inner ℝ _ _ e₁ e₂ = 0 ∧
      (∀ v, P x v = @inner ℝ _ _ v e₁ • e₁ + @inner ℝ _ _ v e₂ • e₂) ∧
      (∀ v, J x v = @inner ℝ _ _ v e₁ • e₂ - @inner ℝ _ _ v e₂ • e₁) := by
    intro x
    have hsx := hloc_spec x
    have hlow_x := hsx.2.2.2.2.2.2.2.2.1 (charts x x)
      (Metric.mem_closedBall_self (by linarith [hsx.1]))
    obtain ⟨hv1, hw1⟩ := gs_lower_of_fderiv_lower hsx.2.1 hlow_x
    obtain ⟨h1, h2, h12⟩ := gs_orthonormal
      (norm_pos_iff.mp (lt_of_lt_of_le hsx.2.1 hv1))
      (norm_pos_iff.mp (lt_of_lt_of_le hsx.2.1 hw1))
    obtain ⟨hPx, hJx⟩ := hPJ_chart x x (hcharts_mem x)
    refine ⟨gs1 (fderiv ℝ (e ∘ (charts x).symm) (charts x x) b0),
      gs2 (fderiv ℝ (e ∘ (charts x).symm) (charts x x) b0)
          (fderiv ℝ (e ∘ (charts x).symm) (charts x x) b1),
      h1, h2, h12, fun v => ?_, fun v => ?_⟩
    · rw [hPx]; simp [projOp, rank1_apply]
    · rw [hJx]; simp [rotOp, rank1_apply]
  have hP_norm_le : ∀ x : S, ‖P x‖ ≤ 2 := by
    intro x
    obtain ⟨e₁, e₂, h1, h2, _, hP, _⟩ := hframe_all x
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun v => ?_)
    rw [hP v]
    calc ‖@inner ℝ _ _ v e₁ • e₁ + @inner ℝ _ _ v e₂ • e₂‖
        ≤ ‖@inner ℝ _ _ v e₁ • e₁‖ + ‖@inner ℝ _ _ v e₂ • e₂‖ := norm_add_le _ _
      _ = |@inner ℝ _ _ v e₁| * ‖e₁‖ + |@inner ℝ _ _ v e₂| * ‖e₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖v‖ * 1 + ‖v‖ * 1 := by
          rw [h1, h2, mul_one, mul_one]
          exact add_le_add (by simpa [h1] using abs_real_inner_le_norm v e₁)
            (by simpa [h2] using abs_real_inner_le_norm v e₂)
      _ = 2 * ‖v‖ := by ring
  have hJ_norm_le : ∀ x : S, ‖J x‖ ≤ 2 := by
    intro x
    obtain ⟨e₁, e₂, h1, h2, _, _, hJ⟩ := hframe_all x
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun v => ?_)
    rw [hJ v]
    calc ‖@inner ℝ _ _ v e₁ • e₂ - @inner ℝ _ _ v e₂ • e₁‖
        ≤ ‖@inner ℝ _ _ v e₁ • e₂‖ + ‖@inner ℝ _ _ v e₂ • e₁‖ := norm_sub_le _ _
      _ = |@inner ℝ _ _ v e₁| * ‖e₂‖ + |@inner ℝ _ _ v e₂| * ‖e₁‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖v‖ * 1 + ‖v‖ * 1 := by
          rw [h1, h2, mul_one, mul_one]
          exact add_le_add (by simpa [h1] using abs_real_inner_le_norm v e₁)
            (by simpa [h2] using abs_real_inner_le_norm v e₂)
      _ = 2 * ‖v‖ := by ring
  have hglobal : ∀ x y : S,
      ‖(e y - e x) - P x (e y - e x)‖ ≤ K * ‖e y - e x‖ ^ 2 ∧
      ‖P y - P x‖ ≤ K * ‖e y - e x‖ ∧
      ‖J y - J x‖ ≤ K * ‖e y - e x‖ := by
    intro x y
    by_cases hmem : (x, y) ∈ Udiag
    · obtain ⟨p, hpF, hxp, hyp⟩ := Set.mem_iUnion₂.mp hmem
      have hs := hloc_spec p
      have hx_ball : charts p x ∈ Metric.closedBall (charts p p) (2 * ρOf p) := by
        have h1 := hW_chart_ball p x hxp
        rw [Metric.mem_ball] at h1; rw [Metric.mem_closedBall]; linarith [hs.1]
      have hy_ball : charts p y ∈ Metric.closedBall (charts p p) (2 * ρOf p) := by
        have h1 := hW_chart_ball p y hyp
        rw [Metric.mem_ball] at h1; rw [Metric.mem_closedBall]; linarith [hs.1]
      have hMC2 : MOf p * (2 * (2 * ρOf p)) ≤ cOf p / 2 := by linarith [hs.2.2.2.2.1]
      have hb := local_ball_bounds (by linarith [hs.1] : 0 < 2 * ρOf p) hs.2.1 hs.2.2.1 hs.2.2.2.1
        hMC2 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2
        (charts p x) hx_ball (charts p y) hy_ball
      have hgx : (e ∘ (charts p).symm) (charts p x) = e x := by
        simp [(charts p).left_inv (hW_sub_src p hxp)]
      have hgy : (e ∘ (charts p).symm) (charts p y) = e y := by
        simp [(charts p).left_inv (hW_sub_src p hyp)]
      obtain ⟨hPx, hJx⟩ := hPJ_chart p x (hW_sub_src p hxp)
      obtain ⟨hPy, hJy⟩ := hPJ_chart p y (hW_sub_src p hyp)
      have hb' :
          ‖e y - e x - P x (e y - e x)‖ ≤ KOf p * ‖e y - e x‖ ^ 2 ∧
          ‖P y - P x‖ ≤ KOf p * ‖e y - e x‖ ∧
          ‖J y - J x‖ ≤ KOf p * ‖e y - e x‖ := by
        dsimp only [KOf, LOf]
        rw [hPx, hPy, hJx, hJy, ← hgx, ← hgy]
        exact hb
      have hKle := hKOf_le_K p hpF
      exact ⟨le_trans hb'.1 (mul_le_mul_of_nonneg_right hKle (sq_nonneg _)),
        le_trans hb'.2.1 (mul_le_mul_of_nonneg_right hKle (norm_nonneg _)),
        le_trans hb'.2.2 (mul_le_mul_of_nonneg_right hKle (norm_nonneg _))⟩
    · have hsep := hδ_off x y hmem
      have hsx := hloc_spec x
      have hlow_x := hsx.2.2.2.2.2.2.2.2.1 (charts x x)
        (Metric.mem_closedBall_self (by linarith [hsx.1]))
      obtain ⟨hv1, hw1⟩ := gs_lower_of_fderiv_lower hsx.2.1 hlow_x
      obtain ⟨hPx, _⟩ := hPJ_chart x x (hcharts_mem x)
      have h4_le_K : 4 / δ_off ≤ K := by
        have hsum : 0 ≤ ∑ p ∈ F, KOf p := Finset.sum_nonneg (fun p _ => hKOf_nn p)
        dsimp [K]; linarith
      have h1_le_K : 1 / δ_off ≤ K := by
        have : 1 / δ_off ≤ 4 / δ_off := by gcongr; norm_num
        linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [hPx]
        calc ‖(e y - e x) - projOp _ _ (e y - e x)‖
            ≤ ‖e y - e x‖ := norm_sub_projOp_le
                (norm_pos_iff.mp (lt_of_lt_of_le hsx.2.1 hv1))
                (norm_pos_iff.mp (lt_of_lt_of_le hsx.2.1 hw1)) _
          _ ≤ (1 / δ_off) * ‖e y - e x‖ ^ 2 := by
              have h1 : 1 ≤ (1 / δ_off) * ‖e y - e x‖ := by
                rw [one_div_mul_eq_div, one_le_div hδ_off_pos]; exact hsep
              nlinarith [norm_nonneg (e y - e x)]
          _ ≤ K * ‖e y - e x‖ ^ 2 := mul_le_mul_of_nonneg_right h1_le_K (sq_nonneg _)
      · calc ‖P y - P x‖ ≤ ‖P y‖ + ‖P x‖ := norm_sub_le _ _
          _ ≤ 2 + 2 := add_le_add (hP_norm_le y) (hP_norm_le x)
          _ = 4 := by norm_num
          _ ≤ (4 / δ_off) * ‖e y - e x‖ := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hδ_off_pos]; linarith
          _ ≤ K * ‖e y - e x‖ := mul_le_mul_of_nonneg_right h4_le_K (norm_nonneg _)
      · calc ‖J y - J x‖ ≤ ‖J y‖ + ‖J x‖ := norm_sub_le _ _
          _ ≤ 2 + 2 := add_le_add (hJ_norm_le y) (hJ_norm_le x)
          _ = 4 := by norm_num
          _ ≤ (4 / δ_off) * ‖e y - e x‖ := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hδ_off_pos]; linarith
          _ ≤ K * ‖e y - e x‖ := mul_le_mul_of_nonneg_right h4_le_K (norm_nonneg _)
  have hP_cont : Continuous P := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff']
    intro ε hε
    have he_nhd := (Metric.continuousAt_iff'.mp (he_cont.continuousAt (x := x)))
      (ε / K) (div_pos hε hK_pos)
    filter_upwards [he_nhd] with y hy
    rw [dist_eq_norm] at hy ⊢
    calc ‖P y - P x‖ ≤ K * ‖e y - e x‖ := (hglobal x y).2.1
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hy hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  have hJ_cont : Continuous J := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff']
    intro ε hε
    have he_nhd := (Metric.continuousAt_iff'.mp (he_cont.continuousAt (x := x)))
      (ε / K) (div_pos hε hK_pos)
    filter_upwards [he_nhd] with y hy
    rw [dist_eq_norm] at hy ⊢
    calc ‖J y - J x‖ ≤ K * ‖e y - e x‖ := (hglobal x y).2.2
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hy hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  refine ⟨K, r₀, hK_pos, hr0_pos, he_cont, he_inj, hP_cont, hJ_cont,
    hframe_all, fun x y => (hglobal x y).1, fun x y => (hglobal x y).2.1, fun x y => (hglobal x y).2.2, ?_⟩
  intro x w hwP hwnorm
  obtain ⟨p, hpF, hxp⟩ := hF_mem x
  have hs := hloc_spec p
  have hball_sub : Metric.closedBall (charts p x) (ρOf p) ⊆ Metric.closedBall (charts p p) (2 * ρOf p) := by
    intro z hz
    have h1 := hW_chart_ball p x hxp
    rw [Metric.mem_ball] at h1
    rw [Metric.mem_closedBall] at hz ⊢
    calc dist z (charts p p) ≤ dist z (charts p x) + dist (charts p x) (charts p p) := dist_triangle _ _ _
      _ ≤ ρOf p + ρOf p := add_le_add hz h1.le
      _ = 2 * ρOf p := by ring
  obtain ⟨hPx, _⟩ := hPJ_chart p x (hW_sub_src p hxp)
  have hr0p := hr0_le p hpF
  have hMC1 : MOf p * ρOf p ≤ cOf p / 4 := by linarith [hs.2.2.2.2.1, hs.1]
  have hsurj := local_ball_surj hs.1 hs.2.1 hs.2.2.1 hMC1
    (fun z hz => hs.2.2.2.2.2.2.1 z (hball_sub hz))
    (fun z₁ hz₁ z₂ hz₂ => hs.2.2.2.2.2.2.2.1 z₁ (hball_sub hz₁) z₂ (hball_sub hz₂))
    (hs.2.2.2.2.2.2.2.2.1 (charts p x) (hball_sub (Metric.mem_closedBall_self hs.1.le)))
    w (by rwa [← hPx]) (lt_of_lt_of_le hwnorm hr0p.1)
  obtain ⟨z, hz_mem, hz_bound, hz_proj⟩ := hsurj
  have hzt : z ∈ (charts p).target := hs.2.2.2.2.2.1 (hball_sub hz_mem)
  let y : S := (charts p).symm z
  have hgx : (e ∘ (charts p).symm) (charts p x) = e x := by
    simp [(charts p).left_inv (hW_sub_src p hxp)]
  have hgy : (e ∘ (charts p).symm) z = e y := rfl
  rw [hgx, hgy, ← hPx] at hz_proj
  rw [hgx, hgy] at hz_bound
  have hA_le : ‖fderiv ℝ (e ∘ (charts p).symm) (charts p x)‖ ≤ BOf p :=
    hs.2.2.2.2.2.2.2.2.2 (charts p x) (hball_sub (Metric.mem_closedBall_self hs.1.le))
  have hnorm_le_half : ‖e y - e x‖ ≤ 1 / (2 * K) := by
    have hfac1 : (‖fderiv ℝ (e ∘ (charts p).symm) (charts p x)‖ + cOf p / 4) * (2 / cOf p) ≤
        (BOf p + cOf p / 4) * (2 / cOf p) :=
      mul_le_mul_of_nonneg_right (add_le_add hA_le le_rfl) (div_nonneg (by norm_num) hs.2.1.le)
    have hfac2_nn : 0 ≤ (BOf p + cOf p / 4) * (2 / cOf p) :=
      mul_nonneg (add_nonneg hs.2.2.2.1 (div_nonneg hs.2.1.le (by norm_num)))
        (div_nonneg (by norm_num) hs.2.1.le)
    calc ‖e y - e x‖ ≤ (‖fderiv ℝ (e ∘ (charts p).symm) (charts p x)‖ + cOf p / 4) * (2 / cOf p) * ‖w‖ := hz_bound
      _ ≤ (BOf p + cOf p / 4) * (2 / cOf p) * r₀ :=
          mul_le_mul hfac1 hwnorm.le (norm_nonneg w) hfac2_nn
      _ ≤ 1 / (2 * K) := hr0p.2
  have hquad_xy : ‖(e y - e x) - w‖ ≤ K * ‖e y - e x‖ ^ 2 := by
    rw [← hz_proj]; exact (hglobal x y).1
  have htri : ‖e y - e x‖ ≤ ‖w‖ + ‖(e y - e x) - w‖ := by
    have hsplit : e y - e x = w + ((e y - e x) - w) := by abel
    conv_lhs => rw [hsplit]
    exact norm_add_le _ _
  have hKsq : K * ‖e y - e x‖ ^ 2 ≤ (1 / 2) * ‖e y - e x‖ := by
    have h1 : K * ‖e y - e x‖ ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hnorm_le_half hK_pos.le
      have hcancel : K * (1 / (2 * K)) = 1 / 2 := by field_simp [hK_pos.ne']
      linarith
    nlinarith [norm_nonneg (e y - e x)]
  exact ⟨y, by linarith, hz_proj⟩

lemma prove_H1 :
    ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
      [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S],
      IsOrientableSurface (S := S) →
      ∃ (N : ℕ) (e : S → Vec N) (P J : S → (Vec N →L[ℝ] Vec N)) (K r₀ : ℝ),
        0 < K ∧ 0 < r₀ ∧ Continuous e ∧ Function.Injective e ∧ Continuous P ∧ Continuous J ∧
        (∀ x : S, ∃ e₁ e₂ : Vec N,
          ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ @inner ℝ _ _ e₁ e₂ = 0 ∧
          (∀ v, P x v = @inner ℝ _ _ v e₁ • e₁ + @inner ℝ _ _ v e₂ • e₂) ∧
          (∀ v, J x v = @inner ℝ _ _ v e₁ • e₂ - @inner ℝ _ _ v e₂ • e₁)) ∧
        (∀ x y : S, ‖(e y - e x) - P x (e y - e x)‖ ≤ K * ‖e y - e x‖ ^ 2) ∧
        (∀ x y : S, ‖P y - P x‖ ≤ K * ‖e y - e x‖) ∧
        (∀ x y : S, ‖J y - J x‖ ≤ K * ‖e y - e x‖) ∧
        (∀ x : S, ∀ w : Vec N, P x w = w → ‖w‖ < r₀ →
          ∃ y : S, ‖e y - e x‖ < 2 * r₀ ∧ P x (e y - e x) = w) := by
  classical
  intro S _ _ _ _ _ _ hOrient
  obtain ⟨N, e, he_sm, he_emb, he_imm⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := S)
  obtain ⟨charts, hcharts_sm, hcharts_det⟩ := hOrient
  have hg_cdiff : ∀ p u, u ∈ (charts p).target → ContDiffAt ℝ ∞ (e ∘ (charts p).symm) u := by
    intro p u hu
    have hmd : ContMDiffAt (𝓡 2) 𝓘(ℝ, Vec N) ∞ (e ∘ (charts p).symm) u :=
      (he_sm.comp_contMDiffOn (hcharts_sm p).2.2 u hu).contMDiffAt
        ((charts p).open_target.mem_nhds hu)
    exact (contMDiffAt_iff_contDiffAt).mp hmd
  have hg_inj : ∀ p u, u ∈ (charts p).target → Function.Injective (fderiv ℝ (e ∘ (charts p).symm) u) := by
    intro p u hu
    let φ := charts p
    let ψ : Coordinates → S := φ.symm
    let x := ψ u
    have hx : x ∈ φ.source := φ.map_target hu
    have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Vec N) e x := he_sm.mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) ψ u :=
      (((hcharts_sm p).2.2 u hu).contMDiffAt (φ.open_target.mem_nhds hu)).mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt (𝓡 2) (𝓡 2) φ x :=
      (((hcharts_sm p).2.1 x hx).contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    have hfeq : φ ∘ ψ =ᶠ[𝓝 u] id := by
      filter_upwards [φ.open_target.mem_nhds hu] with z hz
      exact φ.right_inv hz
    have hcomp1 : mfderiv (𝓡 2) (𝓡 2) (φ ∘ ψ) u =
        (mfderiv (𝓡 2) (𝓡 2) φ x).comp (mfderiv (𝓡 2) (𝓡 2) ψ u) := mfderiv_comp u h3 h2
    have hmf_id : mfderiv (𝓡 2) (𝓡 2) (φ ∘ ψ) u = mfderiv (𝓡 2) (𝓡 2) id u :=
      hfeq.mfderiv_eq
    have hsymm_inj : Function.Injective (mfderiv (𝓡 2) (𝓡 2) ψ u) := by
      intro a b hab
      have hcomp_ab : (mfderiv (𝓡 2) (𝓡 2) (φ ∘ ψ) u) a = (mfderiv (𝓡 2) (𝓡 2) (φ ∘ ψ) u) b := by
        rw [hcomp1]
        change mfderiv (𝓡 2) (𝓡 2) φ x (mfderiv (𝓡 2) (𝓡 2) ψ u a) =
          mfderiv (𝓡 2) (𝓡 2) φ x (mfderiv (𝓡 2) (𝓡 2) ψ u b)
        rw [hab]
      rw [hmf_id, mfderiv_id] at hcomp_ab
      exact hcomp_ab
    have hcomp2 : mfderiv (𝓡 2) 𝓘(ℝ, Vec N) (e ∘ ψ) u =
        (mfderiv (𝓡 2) 𝓘(ℝ, Vec N) e x).comp (mfderiv (𝓡 2) (𝓡 2) ψ u) := mfderiv_comp u h1 h2
    have hmf_eq : (mfderiv (𝓡 2) 𝓘(ℝ, Vec N) (e ∘ ψ) u : Coordinates → Vec N) =
        (fderiv ℝ (e ∘ ψ) u : Coordinates → Vec N) := by
      rw [mfderiv_eq_fderiv]; rfl
    change Function.Injective (fderiv ℝ (e ∘ ψ) u : Coordinates → Vec N)
    rw [← hmf_eq]
    intro a b hab
    have h' : mfderiv (𝓡 2) 𝓘(ℝ, Vec N) e x (mfderiv (𝓡 2) (𝓡 2) ψ u a) =
        mfderiv (𝓡 2) 𝓘(ℝ, Vec N) e x (mfderiv (𝓡 2) (𝓡 2) ψ u b) := by
      have h1' : (mfderiv (𝓡 2) 𝓘(ℝ, Vec N) (e ∘ ψ) u) a =
          (mfderiv (𝓡 2) 𝓘(ℝ, Vec N) (e ∘ ψ) u) b := hab
      rw [hcomp2] at h1'
      exact h1'
    exact hsymm_inj (he_imm x h')
  let P : S → (Vec N →L[ℝ] Vec N) := fun x =>
    let A := fderiv ℝ (e ∘ (charts x).symm) (charts x x)
    projOp (A b0) (A b1)
  let J : S → (Vec N →L[ℝ] Vec N) := fun x =>
    let A := fderiv ℝ (e ∘ (charts x).symm) (charts x x)
    rotOp (A b0) (A b1)
  have hPJ_chart : ∀ p x, x ∈ (charts p).source →
      let A := fderiv ℝ (e ∘ (charts p).symm) (charts p x)
      P x = projOp (A b0) (A b1) ∧ J x = rotOp (A b0) (A b1) := by
    intro p x hxp A
    have hxx : x ∈ (charts x).source := (hcharts_sm x).1
    have hup : charts p x ∈ (charts p).target := (charts p).map_source hxp
    have hux : charts x x ∈ (charts x).target := (charts x).map_source hxx
    let τ : Coordinates → Coordinates := fun z => charts p ((charts x).symm z)
    have hτ_nhd : (charts x).target ∩ (charts x).symm ⁻¹' (charts p).source ∈ 𝓝 (charts x x) := by
      have h1 : (charts x).target ∈ 𝓝 (charts x x) := (charts x).open_target.mem_nhds hux
      have h2 : (charts x).symm ⁻¹' (charts p).source ∈ 𝓝 (charts x x) := by
        have hcont : ContinuousAt (charts x).symm (charts x x) :=
          (charts x).symm.continuousOn.continuousAt h1
        exact hcont.preimage_mem_nhds ((charts p).open_source.mem_nhds (by simpa [(charts x).left_inv hxx] using hxp))
      exact Filter.inter_mem h1 h2
    have hτ_diff : DifferentiableAt ℝ τ (charts x x) := by
      have hmd1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (charts x).symm (charts x x) :=
        ((hcharts_sm x).2.2 (charts x x) hux).contMDiffAt ((charts x).open_target.mem_nhds hux)
      have hmd2 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (charts p) ((charts x).symm (charts x x)) := by
        rw [(charts x).left_inv hxx]
        exact ((hcharts_sm p).2.1 x hxp).contMDiffAt ((charts p).open_source.mem_nhds hxp)
      have hmd : ContMDiffAt (𝓡 2) (𝓡 2) ∞ τ (charts x x) := hmd2.comp (charts x x) hmd1
      exact ((contMDiffAt_iff_contDiffAt).mp hmd).differentiableAt (by simp)
    have hfeq : (e ∘ (charts x).symm) =ᶠ[𝓝 (charts x x)] (e ∘ (charts p).symm) ∘ τ := by
      filter_upwards [hτ_nhd] with z hz
      change e ((charts x).symm z) = e ((charts p).symm (charts p ((charts x).symm z)))
      rw [(charts p).left_inv hz.2]
    have hgp_diff : DifferentiableAt ℝ (e ∘ (charts p).symm) (τ (charts x x)) := by
      have hτx : τ (charts x x) = charts p x := by dsimp [τ]; rw [(charts x).left_inv hxx]
      rw [hτx]
      exact (hg_cdiff p (charts p x) hup).differentiableAt (by simp)
    have hchain : fderiv ℝ (e ∘ (charts x).symm) (charts x x) = A.comp (fderiv ℝ τ (charts x x)) := by
      rw [hfeq.fderiv_eq, fderiv_comp (charts x x) hgp_diff hτ_diff]
      have hτx : τ (charts x x) = charts p x := by dsimp [τ]; rw [(charts x).left_inv hxx]
      rw [hτx]
    set T := fderiv ℝ τ (charts x x)
    have hdet : 0 < (T b0) 0 * (T b1) 1 - (T b1) 0 * (T b0) 1 := by
      rw [← det_coord_clm T]
      exact hcharts_det x p x hxx hxp
    obtain ⟨cp, hcp, hlow_p⟩ := exists_lower_bound_of_injective A (hg_inj p (charts p x) hup)
    obtain ⟨cx, hcx, hlow_x⟩ := exists_lower_bound_of_injective
      (fderiv ℝ (e ∘ (charts x).symm) (charts x x)) (hg_inj x (charts x x) hux)
    obtain ⟨hv1p, hwp⟩ := gs_lower_of_fderiv_lower hcp hlow_p
    obtain ⟨hv1x, hwx⟩ := gs_lower_of_fderiv_lower hcx hlow_x
    have hv1x_eq : fderiv ℝ (e ∘ (charts x).symm) (charts x x) b0 =
        (T b0) 0 • A b0 + (T b0) 1 • A b1 := by
      rw [hchain, ContinuousLinearMap.comp_apply]
      conv_lhs => rw [coord_decomp (T b0)]
      rw [map_add, map_smul, map_smul]
    have hv2x_eq : fderiv ℝ (e ∘ (charts x).symm) (charts x x) b1 =
        (T b1) 0 • A b0 + (T b1) 1 • A b1 := by
      rw [hchain, ContinuousLinearMap.comp_apply]
      conv_lhs => rw [coord_decomp (T b1)]
      rw [map_add, map_smul, map_smul]
    exact projOp_rotOp_invariant
      (norm_pos_iff.mp (lt_of_lt_of_le hcp hv1p))
      (norm_pos_iff.mp (lt_of_lt_of_le hcp hwp))
      (norm_pos_iff.mp (lt_of_lt_of_le hcx hv1x))
      (norm_pos_iff.mp (lt_of_lt_of_le hcx hwx))
      hdet hv1x_eq hv2x_eq
  have hlocal : ∀ p : S,
      ∃ (ρ c M B : ℝ), 0 < ρ ∧ 0 < c ∧ 0 ≤ M ∧ 0 ≤ B ∧
        M * (4 * ρ) ≤ c / 4 ∧
        Metric.closedBall (charts p p) (2 * ρ) ⊆ (charts p).target ∧
        (∀ z ∈ Metric.closedBall (charts p p) (2 * ρ), DifferentiableAt ℝ (e ∘ (charts p).symm) z) ∧
        (∀ z₁ ∈ Metric.closedBall (charts p p) (2 * ρ),
          ∀ z₂ ∈ Metric.closedBall (charts p p) (2 * ρ),
          ‖fderiv ℝ (e ∘ (charts p).symm) z₁ - fderiv ℝ (e ∘ (charts p).symm) z₂‖ ≤ M * ‖z₁ - z₂‖) ∧
        (∀ z ∈ Metric.closedBall (charts p p) (2 * ρ), ∀ v : Coordinates,
          c * ‖v‖ ≤ ‖fderiv ℝ (e ∘ (charts p).symm) z v‖) ∧
        (∀ z ∈ Metric.closedBall (charts p p) (2 * ρ),
          ‖fderiv ℝ (e ∘ (charts p).symm) z‖ ≤ B) :=
    fun p => exists_local_ball_of_contDiff (charts p).open_target
      ((charts p).map_source (hcharts_sm p).1) (hg_cdiff p)
      (hg_inj p (charts p p) ((charts p).map_source (hcharts_sm p).1))
  let ρOf (p : S) : ℝ := Classical.choose (hlocal p)
  let cOf (p : S) : ℝ := Classical.choose (Classical.choose_spec (hlocal p))
  let MOf (p : S) : ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec (hlocal p)))
  let BOf (p : S) : ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hlocal p))))
  have hloc_spec : ∀ p : S,
      0 < ρOf p ∧ 0 < cOf p ∧ 0 ≤ MOf p ∧ 0 ≤ BOf p ∧
      MOf p * (4 * ρOf p) ≤ cOf p / 4 ∧
      Metric.closedBall (charts p p) (2 * ρOf p) ⊆ (charts p).target ∧
      (∀ z ∈ Metric.closedBall (charts p p) (2 * ρOf p), DifferentiableAt ℝ (e ∘ (charts p).symm) z) ∧
      (∀ z₁ ∈ Metric.closedBall (charts p p) (2 * ρOf p),
        ∀ z₂ ∈ Metric.closedBall (charts p p) (2 * ρOf p),
        ‖fderiv ℝ (e ∘ (charts p).symm) z₁ - fderiv ℝ (e ∘ (charts p).symm) z₂‖ ≤ MOf p * ‖z₁ - z₂‖) ∧
      (∀ z ∈ Metric.closedBall (charts p p) (2 * ρOf p), ∀ v : Coordinates,
        cOf p * ‖v‖ ≤ ‖fderiv ℝ (e ∘ (charts p).symm) z v‖) ∧
      (∀ z ∈ Metric.closedBall (charts p p) (2 * ρOf p),
        ‖fderiv ℝ (e ∘ (charts p).symm) z‖ ≤ BOf p) :=
    fun p => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hlocal p))))
  obtain ⟨K, r₀, hrest⟩ := build_global_reach e he_emb.continuous he_emb.injective
    charts (fun p => (hcharts_sm p).1) P J hPJ_chart ρOf cOf MOf BOf hloc_spec
  exact ⟨N, e, P, J, K, r₀, hrest⟩

end

end OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.P_mo_375198_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.prove_H1
