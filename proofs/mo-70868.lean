import OMAStatements.S_mo_70868
import Mathlib

namespace OMA.P_mo_70868

open OMA.S_mo_70868

lemma w_one_r {K A : Type} [Field K] [AddCommGroup A] {w : Kˣ → Kˣ → A}
    (hw : IsAltBimult w) (a : Kˣ) : w a 1 = 0 := by
  have h := congrArg (fun z => z - w a 1) (hw.2.1 a 1 1)
  rw [mul_one, add_sub_cancel_right, sub_self] at h
  exact h.symm

lemma w_one_l {K A : Type} [Field K] [AddCommGroup A] {w : Kˣ → Kˣ → A}
    (hw : IsAltBimult w) (a : Kˣ) : w 1 a = 0 := by
  have h := congrArg (fun z => z - w 1 a) (hw.1 1 1 a)
  rw [mul_one, add_sub_cancel_right, sub_self] at h
  exact h.symm

lemma w_skew {K A : Type} [Field K] [AddCommGroup A] {w : Kˣ → Kˣ → A}
    (hw : IsAltBimult w) (a b : Kˣ) : w a b = -w b a := by
  have h := hw.2.2 (a * b)
  rw [hw.1, hw.2.1, hw.2.1, hw.2.2 a, hw.2.2 b, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

lemma w_inv_l {K A : Type} [Field K] [AddCommGroup A] {w : Kˣ → Kˣ → A}
    (hw : IsAltBimult w) (a b : Kˣ) : w a⁻¹ b = -w a b := by
  have h := hw.1 a⁻¹ a b
  rw [inv_mul_cancel, w_one_l hw] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma w_inv_r {K A : Type} [Field K] [AddCommGroup A] {w : Kˣ → Kˣ → A}
    (hw : IsAltBimult w) (a b : Kˣ) : w a b⁻¹ = -w a b := by
  have h := hw.2.1 a b⁻¹ b
  rw [inv_mul_cancel, w_one_r hw] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma w_div_l {K A : Type} [Field K] [AddCommGroup A] {w : Kˣ → Kˣ → A}
    (hw : IsAltBimult w) (a b c : Kˣ) : w (a / b) c = w a c - w b c := by
  rw [div_eq_mul_inv, hw.1, w_inv_l hw, sub_eq_add_neg]

lemma w_div_r {K A : Type} [Field K] [AddCommGroup A] {w : Kˣ → Kˣ → A}
    (hw : IsAltBimult w) (a b c : Kˣ) : w a (b / c) = w a b - w a c := by
  rw [div_eq_mul_inv, hw.2.1, w_inv_r hw, sub_eq_add_neg]

lemma rogers_five_term (x y : ℝ) (hy : 0 < y) (hyx : y < x) (hx : x < 1) :
    rogersFiveTermDeriv x y = 0 := by
  have hx0 : 0 < x := lt_trans hy hyx
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  have h1y : 0 < 1 - y := sub_pos.mpr (lt_trans hyx hx)
  have hxy : 0 < x - y := sub_pos.mpr hyx
  have h1x_ne : 1 - x ≠ 0 := ne_of_gt h1x
  have h1y_ne : 1 - y ≠ 0 := ne_of_gt h1y
  have hx_ne : x ≠ 0 := ne_of_gt hx0
  have hy_ne : y ≠ 0 := ne_of_gt hy
  have hxy_ne : x - y ≠ 0 := ne_of_gt hxy
  have h1yi : 1 - y⁻¹ = -(1 - y) / y := by field_simp [hy_ne]; ring
  have h1xi : 1 - x⁻¹ = -(1 - x) / x := by field_simp [hx_ne]; ring
  have hu : (1 - x⁻¹) / (1 - y⁻¹) = y * (1 - x) / (x * (1 - y)) := by
    rw [h1xi, h1yi]; field_simp [hx_ne, hy_ne, h1y_ne]
  have h1u : 1 - (1 - x⁻¹) / (1 - y⁻¹) = (x - y) / (x * (1 - y)) := by
    rw [hu]; field_simp [hx_ne, h1y_ne]; ring
  have h1v : 1 - (1 - x) / (1 - y) = (x - y) / (1 - y) := by
    field_simp [h1y_ne]
    try ring
  have h1yx : 1 - y / x = (x - y) / x := by
    field_simp [hx_ne]
    try ring
  have hlu : Real.log ((1 - x⁻¹) / (1 - y⁻¹)) =
      Real.log y + Real.log (1 - x) - Real.log x - Real.log (1 - y) := by
    rw [hu, Real.log_div (mul_ne_zero hy_ne h1x_ne) (mul_ne_zero hx_ne h1y_ne),
      Real.log_mul hy_ne h1x_ne, Real.log_mul hx_ne h1y_ne]; ring
  have hl1u : Real.log (1 - (1 - x⁻¹) / (1 - y⁻¹)) =
      Real.log (x - y) - Real.log x - Real.log (1 - y) := by
    rw [h1u, Real.log_div hxy_ne (mul_ne_zero hx_ne h1y_ne),
      Real.log_mul hx_ne h1y_ne]; ring
  have hlv : Real.log ((1 - x) / (1 - y)) = Real.log (1 - x) - Real.log (1 - y) :=
    Real.log_div h1x_ne h1y_ne
  have hl1v : Real.log (1 - (1 - x) / (1 - y)) = Real.log (x - y) - Real.log (1 - y) := by
    rw [h1v, Real.log_div hxy_ne h1y_ne]
  have hlyx : Real.log (y / x) = Real.log y - Real.log x := Real.log_div hy_ne hx_ne
  have hl1yx : Real.log (1 - y / x) = Real.log (x - y) - Real.log x := by
    rw [h1yx, Real.log_div hxy_ne hx_ne]
  simp only [rogersFiveTermDeriv, rogersDeriv]
  rw [hl1u, hlu, hl1v, hlv, hl1yx, hlyx, h1u, hu, h1v, h1yx, h1yi]
  field_simp [hx_ne, hy_ne, h1x_ne, h1y_ne, hxy_ne]
  ring

end OMA.P_mo_70868

open OMA.P_mo_70868 OMA.S_mo_70868 in
theorem OMA.solution : type_of% @OMA.S_mo_70868.main := by
  intro K A _ _ w
  refine ⟨?_, rogers_five_term⟩
  intro hw
  refine ⟨w_skew hw, fun a => ⟨w_one_r hw a, w_one_l hw a⟩,
    fun a b => ⟨w_inv_l hw a b, w_inv_r hw a b⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx0 hy0 hx1 hy1 hyx0 hyx1 hu0 hu1 hv0 hv1
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
    have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
    have hxy : x - y ≠ 0 := by
      intro h; apply hyx1; rw [div_eq_one_iff_eq hx0]; linear_combination -h
    let ux : Kˣ := Units.mk0 x hx0
    let uy : Kˣ := Units.mk0 y hy0
    let u1x : Kˣ := Units.mk0 (1 - x) h1x
    let u1y : Kˣ := Units.mk0 (1 - y) h1y
    let uxy : Kˣ := Units.mk0 (x - y) hxy
    have h_yxa : Units.mk0 (y / x) hyx0 = uy / ux := by ext; simp [ux, uy]
    have h_yxb : Units.mk0 (1 - y / x) (sub_ne_zero.mpr hyx1.symm) = uxy / ux := by
      ext; simp [uxy, ux]; field_simp [hx0]
    have h_va : Units.mk0 ((1 - x) / (1 - y)) hv0 = u1x / u1y := by ext; simp [u1x, u1y]
    have h_vb : Units.mk0 (1 - (1 - x) / (1 - y)) (sub_ne_zero.mpr hv1.symm) = uxy / u1y := by
      ext; simp [uxy, u1y]; field_simp [h1y]; ring
    have h_ua : Units.mk0 ((1 - x⁻¹) / (1 - y⁻¹)) hu0 = (uy / ux) * (u1x / u1y) := by
      ext; simp [ux, uy, u1x, u1y]; field_simp [hx0, hy0, h1y]; ring
    have h_ub : Units.mk0 (1 - (1 - x⁻¹) / (1 - y⁻¹)) (sub_ne_zero.mpr hu1.symm) =
        (uxy / u1y) / ux := by
      ext; simp [ux, u1y, uxy]; field_simp [hx0, hy0, h1y]; ring
    unfold blochDelta
    rw [h_yxa, h_yxb, h_va, h_vb, h_ua, h_ub]
    change w ux u1x - w uy u1y + w (uy / ux) (uxy / ux) -
      w ((uy / ux) * (u1x / u1y)) ((uxy / u1y) / ux) + w (u1x / u1y) (uxy / u1y) = 0
    simp only [hw.1, w_div_l hw, w_div_r hw, hw.2.2]
    have s1 : w u1x ux = -w ux u1x := w_skew hw u1x ux
    have s2 : w u1y ux = -w ux u1y := w_skew hw u1y ux
    rw [s1, s2]
    abel
  · intro x hx0 hx1 h1x0 h1x1
    unfold blochDelta
    have h1 : Units.mk0 (1 - (1 - x)) (sub_ne_zero.mpr h1x1.symm) = Units.mk0 x hx0 := by
      ext; ring
    rw [h1, w_skew hw (Units.mk0 (1 - x) h1x0) (Units.mk0 x hx0)]
    exact add_neg_cancel _
  · intro x hx0 hx1 hix0 hix1
    have hneg : Units.mk0 (1 - x⁻¹) (sub_ne_zero.mpr hix1.symm) =
        (-1 : Kˣ) * Units.mk0 (1 - x) (sub_ne_zero.mpr hx1.symm) * (Units.mk0 x hx0)⁻¹ := by
      ext; simp; field_simp [hx0]; ring
    have hinv : Units.mk0 x⁻¹ hix0 = (Units.mk0 x hx0)⁻¹ := by ext; rfl
    have h2w : 2 • w (Units.mk0 x hx0) (-1) = 0 := by
      have h2 : 2 • w (Units.mk0 x hx0) (-1) = w (Units.mk0 x hx0) ((-1 : Kˣ) * (-1)) := by
        rw [two_nsmul, ← hw.2.1]
      rw [h2, show (-1 : Kˣ) * (-1) = 1 by ext; simp, w_one_r hw]
    have heq : blochDelta w x hx0 hx1 + blochDelta w x⁻¹ hix0 hix1 =
        w (Units.mk0 x hx0) (-1) := by
      have hneg' : blochDelta w x hx0 hx1 + blochDelta w x⁻¹ hix0 hix1 =
          -w (Units.mk0 x hx0) (-1) := by
        unfold blochDelta
        rw [hinv, hneg, w_inv_l hw, hw.2.1, hw.2.1, w_inv_r hw, hw.2.2]
        abel
      rw [hneg', neg_eq_iff_add_eq_zero, ← two_nsmul]
      exact h2w
    exact ⟨heq, heq ▸ h2w⟩
  · intro z hz0 hz1 hpoly
    unfold blochDelta
    have h1z : Units.mk0 (1 - z) (sub_ne_zero.mpr hz1.symm) = (Units.mk0 z hz0)⁻¹ := by
      ext; simp only [Units.val_mk0, Units.val_inv_eq_inv_val]
      field_simp [hz0]; linear_combination -hpoly
    rw [h1z, w_inv_r hw, hw.2.2, neg_zero]
  · intro φ hφ0 hφ1 hφi0 hφi1 hpoly
    unfold blochDelta
    have h1p : Units.mk0 (1 - φ⁻¹) (sub_ne_zero.mpr hφi1.symm) =
        (Units.mk0 φ⁻¹ hφi0) * (Units.mk0 φ⁻¹ hφi0) := by
      ext; simp only [Units.val_mk0, Units.val_mul]
      field_simp [hφ0]; linear_combination hpoly
    rw [h1p, hw.2.1, hw.2.2, add_zero]
