import OMAStatements.S_mo_181838
import Mathlib

namespace OMA.P_mo_181838

open OMA.S_mo_181838

lemma sl2J_ne_zero (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    sl2J g τ ≠ 0 := by
  intro h
  have him : (sl2J g τ).im = 0 := by rw [h]; simp
  have hre : (sl2J g τ).re = 0 := by rw [h]; simp
  simp only [sl2J, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.add_re, Complex.mul_re, sub_zero] at him hre
  have hc : g.1 1 0 = 0 := by nlinarith
  have hd : g.1 1 1 = 0 := by rw [hc] at hre; linarith
  have hdet : g.1.det = 1 := g.2
  rw [Matrix.det_fin_two, hc, hd] at hdet
  norm_num at hdet

lemma sl2Act_im (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    (sl2Act g τ).im = τ.im / ‖sl2J g τ‖ ^ 2 := by
  have hj := sl2J_ne_zero g τ hτ
  have hns : (g.1 1 0 * τ.re + g.1 1 1) ^ 2 + (g.1 1 0 * τ.im) ^ 2 ≠ 0 := by
    intro h0
    have h1 : g.1 1 0 * τ.im = 0 := by nlinarith
    have h2 : g.1 1 0 * τ.re + g.1 1 1 = 0 := by nlinarith
    apply hj; apply Complex.ext
    · simpa [sl2J] using h2
    · simpa [sl2J] using h1
  rw [sl2Act, Complex.div_im]
  simp only [sl2J, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero, Complex.normSq_apply]
  have hns' : (g.1 1 0 * τ.re + g.1 1 1) * (g.1 1 0 * τ.re + g.1 1 1) +
      g.1 1 0 * τ.im * (g.1 1 0 * τ.im) ≠ 0 := by
    simpa [sq] using hns
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have := g.2; rwa [Matrix.det_fin_two] at this
  have hns_sq : ‖(g.1 1 0 : ℂ) * τ + (g.1 1 1 : ℂ)‖ ^ 2 =
      (g.1 1 0 * τ.re + g.1 1 1) * (g.1 1 0 * τ.re + g.1 1 1) +
      g.1 1 0 * τ.im * (g.1 1 0 * τ.im) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  rw [hns_sq, ← sub_div]
  congr 1
  calc g.1 0 0 * τ.im * (g.1 1 0 * τ.re + g.1 1 1) -
        (g.1 0 0 * τ.re + g.1 0 1) * (g.1 1 0 * τ.im)
      = (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) * τ.im := by ring
    _ = 1 * τ.im := by rw [hdet]
    _ = τ.im := one_mul _

lemma sl2J_mul (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (τ : ℂ) (hτ : 0 < τ.im) :
    sl2J (g₁ * g₂) τ = sl2J g₁ (sl2Act g₂ τ) * sl2J g₂ τ := by
  have hj2 : (g₂.1 1 0 : ℂ) * τ + (g₂.1 1 1 : ℂ) ≠ 0 := sl2J_ne_zero g₂ τ hτ
  simp only [sl2J, sl2Act]
  have hm10 : (g₁ * g₂).1 1 0 = g₁.1 1 0 * g₂.1 0 0 + g₁.1 1 1 * g₂.1 1 0 := by
    change (g₁.1 * g₂.1) 1 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hm11 : (g₁ * g₂).1 1 1 = g₁.1 1 0 * g₂.1 0 1 + g₁.1 1 1 * g₂.1 1 1 := by
    change (g₁.1 * g₂.1) 1 1 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hm10, hm11]
  push_cast
  field_simp [hj2]
  ring

lemma lap_log_linear (c d x y : ℝ) (h : (c * x + d) ^ 2 + (c * y) ^ 2 ≠ 0) :
    deriv (fun s => deriv (fun t => Real.log ((c * t + d) ^ 2 + (c * y) ^ 2)) s) x +
      deriv (fun s => deriv (fun t => Real.log ((c * x + d) ^ 2 + (c * t) ^ 2)) s) y = 0 := by
  have hx_open : ∀ᶠ s in nhds x, (c * s + d) ^ 2 + (c * y) ^ 2 ≠ 0 := by
    have hcont : Continuous (fun s : ℝ => (c * s + d) ^ 2 + (c * y) ^ 2) := by continuity
    exact hcont.continuousAt.eventually_ne h
  have hy_open : ∀ᶠ s in nhds y, (c * x + d) ^ 2 + (c * s) ^ 2 ≠ 0 := by
    have hcont : Continuous (fun s : ℝ => (c * x + d) ^ 2 + (c * s) ^ 2) := by continuity
    exact hcont.continuousAt.eventually_ne h
  have hdx1 : ∀ s, (c * s + d) ^ 2 + (c * y) ^ 2 ≠ 0 →
      deriv (fun t => Real.log ((c * t + d) ^ 2 + (c * y) ^ 2)) s =
        2 * c * (c * s + d) / ((c * s + d) ^ 2 + (c * y) ^ 2) := fun s hs => by
    have hf : HasDerivAt (fun t => (c * t + d) ^ 2 + (c * y) ^ 2) (2 * c * (c * s + d)) s := by
      have hlin : HasDerivAt (fun t => c * t + d) c s := by
        simpa using ((hasDerivAt_id s).const_mul c).add_const d
      exact ((hlin.pow 2).add_const ((c * y) ^ 2)).congr_deriv (by ring)
    simpa [div_eq_inv_mul, mul_comm] using (hf.log hs).deriv
  have hdy1 : ∀ s, (c * x + d) ^ 2 + (c * s) ^ 2 ≠ 0 →
      deriv (fun t => Real.log ((c * x + d) ^ 2 + (c * t) ^ 2)) s =
        2 * c * (c * s) / ((c * x + d) ^ 2 + (c * s) ^ 2) := fun s hs => by
    have hf : HasDerivAt (fun t => (c * x + d) ^ 2 + (c * t) ^ 2) (2 * c * (c * s)) s := by
      have hlin : HasDerivAt (fun t => c * t) c s := by
        simpa using (hasDerivAt_id s).const_mul c
      exact ((hlin.pow 2).const_add ((c * x + d) ^ 2)).congr_deriv (by ring)
    simpa [div_eq_inv_mul, mul_comm] using (hf.log hs).deriv
  have hdxx : deriv (fun s => deriv (fun t => Real.log ((c * t + d) ^ 2 + (c * y) ^ 2)) s) x =
      (2 * c ^ 2 * ((c * y) ^ 2 - (c * x + d) ^ 2)) / ((c * x + d) ^ 2 + (c * y) ^ 2) ^ 2 := by
    have heq : (fun s => deriv (fun t => Real.log ((c * t + d) ^ 2 + (c * y) ^ 2)) s) =ᶠ[nhds x]
        fun s => 2 * c * (c * s + d) / ((c * s + d) ^ 2 + (c * y) ^ 2) :=
      hx_open.mono hdx1
    rw [heq.deriv_eq]
    have hn : HasDerivAt (fun s => 2 * c * (c * s + d)) (2 * c ^ 2) x := by
      have hlin : HasDerivAt (fun s => c * s + d) c x := by
        simpa using ((hasDerivAt_id x).const_mul c).add_const d
      exact (hlin.const_mul (2 * c)).congr_deriv (by ring)
    have hd : HasDerivAt (fun s => (c * s + d) ^ 2 + (c * y) ^ 2) (2 * c * (c * x + d)) x := by
      have hlin : HasDerivAt (fun s => c * s + d) c x := by
        simpa using ((hasDerivAt_id x).const_mul c).add_const d
      exact ((hlin.pow 2).add_const ((c * y) ^ 2)).congr_deriv (by ring)
    exact (hn.div hd h).deriv.trans (by ring)
  have hdyy : deriv (fun s => deriv (fun t => Real.log ((c * x + d) ^ 2 + (c * t) ^ 2)) s) y =
      (2 * c ^ 2 * ((c * x + d) ^ 2 - (c * y) ^ 2)) / ((c * x + d) ^ 2 + (c * y) ^ 2) ^ 2 := by
    have heq : (fun s => deriv (fun t => Real.log ((c * x + d) ^ 2 + (c * t) ^ 2)) s) =ᶠ[nhds y]
        fun s => 2 * c * (c * s) / ((c * x + d) ^ 2 + (c * s) ^ 2) :=
      hy_open.mono hdy1
    rw [heq.deriv_eq]
    have hn : HasDerivAt (fun s => 2 * c * (c * s)) (2 * c ^ 2) y := by
      have hlin : HasDerivAt (fun s => c * s) c y := by
        simpa using (hasDerivAt_id y).const_mul c
      exact (hlin.const_mul (2 * c)).congr_deriv (by ring)
    have hd : HasDerivAt (fun s => (c * x + d) ^ 2 + (c * s) ^ 2) (2 * c * (c * y)) y := by
      have hlin : HasDerivAt (fun s => c * s) c y := by
        simpa using (hasDerivAt_id y).const_mul c
      exact ((hlin.pow 2).const_add ((c * x + d) ^ 2)).congr_deriv (by ring)
    exact (hn.div hd h).deriv.trans (by ring)
  rw [hdxx, hdyy]
  field_simp [h]
  ring

end OMA.P_mo_181838

open OMA.P_mo_181838 OMA.S_mo_181838 in
theorem OMA.solution : type_of% @OMA.S_mo_181838.main := by
  intro Γ X _ _ n f u
  refine ⟨?_, ?_, ?_, lap_log_linear⟩
  · intro hf
    have h1 : ∀ x, f 1 x = 1 := fun x => by
      have := hf 1 1 x
      rw [one_mul, one_smul] at this
      exact mul_left_cancel (this.symm.trans (mul_one _).symm)
    refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
    · intro γ x
      have := hf γ γ⁻¹ x
      rw [mul_inv_cancel, h1] at this
      exact eq_inv_of_mul_eq_one_right this.symm
    · intro p
      simp only [twistAct, one_smul, h1, Units.val_one, Matrix.one_mulVec]
    · intro γ η p
      simp only [twistAct, mul_smul]
      rw [hf γ η p.1, Units.val_mul, Matrix.mulVec_mulVec]
    · intro γ η x
      simp only [gaugeTransform, mul_smul]
      rw [hf γ η x]
      group
    · intro γ x v
      simp only [gaugeTransform, Units.val_mul]
      have hcancel : (u x)⁻¹.1 * (u x).1 = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hcancel, Matrix.mul_one,
        Matrix.mulVec_mulVec]
  · intro g₁ g₂ τ hτ
    have hj1 := sl2J_ne_zero g₁ τ hτ
    have him := sl2Act_im g₁ τ hτ
    have hpos : 0 < (sl2Act g₁ τ).im := by
      rw [him]; exact div_pos hτ (pow_pos (norm_pos_iff.mpr hj1) 2)
    have hmul := sl2J_mul g₁ g₂ τ hτ
    refine ⟨hj1, him, hpos, hmul, fun k => ⟨?_, ?_⟩⟩
    · rw [hmul, mul_zpow]
    · rw [him, div_eq_mul_inv, mul_zpow]
      have hpow : (‖sl2J g₁ τ‖ ^ 2)⁻¹ ^ k = ‖sl2J g₁ τ‖ ^ (-2 * k) := by
        rw [inv_zpow, ← zpow_natCast, ← zpow_mul, ← zpow_neg]; congr 1; ring
      rw [hpow, mul_comm]
  · intro k x y hy
    have hx0 : deriv (fun s => deriv (fun _ => k * Real.log y) s) x = 0 := by
      simp [deriv_const]
    have hy_open : ∀ᶠ s in nhds y, s ≠ 0 := by
      exact isOpen_ne.mem_nhds (ne_of_gt hy)
    have hd1 : (fun s => deriv (fun t => k * Real.log t) s) =ᶠ[nhds y] fun s => k / s :=
      hy_open.mono fun s hs => by
        simpa [div_eq_mul_inv] using ((Real.hasDerivAt_log hs).const_mul k).deriv
    have hy2 : deriv (fun s => deriv (fun t => k * Real.log t) s) y = -k / y ^ 2 := by
      rw [hd1.deriv_eq]
      have hd := ((hasDerivAt_inv (ne_of_gt hy)).const_mul k).deriv
      have heq : (fun s : ℝ => k / s) = fun s => k * s⁻¹ := by funext s; rw [div_eq_mul_inv]
      rw [heq, hd]; ring
    rw [hx0, hy2]; ring
