import OMAStatements.S_mo_158857
import Mathlib

namespace OMA_H_S

noncomputable def phi (α u : ℝ) : ℝ := |u| ^ (α - 1) * u

lemma phi_nonneg (α : ℝ) (hα : 0 < α) (u : ℝ) (hu : 0 ≤ u) : phi α u = u ^ α := by
  rw [phi, abs_of_nonneg hu]
  conv_rhs => rw [← sub_add_cancel α 1, Real.rpow_add' hu (by simpa using hα.ne'), Real.rpow_one]

lemma phi_neg (α u : ℝ) : phi α (-u) = -phi α u := by
  simp [phi]

lemma phi_holder (α : ℝ) (hα : 0 < α) (h1 : α < 1) (a b : ℝ) :
    |phi α a - phi α b| ≤ 2 * |a - b| ^ α := by
  have same : ∀ a b : ℝ, 0 ≤ b → b ≤ a → |phi α a - phi α b| ≤ (a - b) ^ α := fun a b hb hab => by
    have := Real.rpow_add_le_add_rpow (sub_nonneg.2 hab) hb hα.le h1.le
    rw [sub_add_cancel] at this
    rw [phi_nonneg α hα a (hb.trans hab), phi_nonneg α hα b hb,
      abs_of_nonneg (by linarith [Real.rpow_le_rpow hb hab hα.le])]
    linarith
  have key : ∀ a b : ℝ, b ≤ a → |phi α a - phi α b| ≤ 2 * |a - b| ^ α := fun a b hab => by
    rw [abs_of_nonneg (sub_nonneg.2 hab)]
    have hp := Real.rpow_nonneg (sub_nonneg.2 hab) α
    rcases le_total 0 b with hb | hb
    · linarith [same a b hb hab]
    rcases le_total a 0 with ha | ha
    · have := same (-b) (-a) (by linarith) (by linarith)
      rw [phi_neg, phi_neg, neg_sub_neg, neg_sub_neg] at this
      linarith
    · have e := phi_neg α (-b)
      rw [neg_neg, phi_nonneg α hα (-b) (by linarith)] at e
      rw [phi_nonneg α hα a ha, e, abs_le]
      constructor <;> linarith [Real.rpow_le_rpow ha (by linarith : a ≤ a - b) hα.le,
        Real.rpow_le_rpow (by linarith : 0 ≤ -b) (by linarith : -b ≤ a - b) hα.le,
        Real.rpow_nonneg ha α, Real.rpow_nonneg (by linarith : 0 ≤ -b) α]
  exact (le_total b a).elim (key a b) fun h => by rw [abs_sub_comm, abs_sub_comm a]; exact key b a h

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_158857.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d A₀ hA
    have hc : Continuous fun t : ℝ => (1 + t • A₀).det := by fun_prop
    obtain ⟨ε, hε, h⟩ :=
      Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually_ne (x := 0) (y := 0) (by simp))
    have hu : ∀ t : ℝ, |t| < ε → IsUnit (1 + t • A₀).det := fun t ht => (h (by simpa using ht)).isUnit
    have hcomm : ∀ t : ℝ, |t| < ε → (1 + t • A₀)⁻¹ * A₀ = A₀ * (1 + t • A₀)⁻¹ := fun t ht => by
      nth_rw 2 [← Matrix.mul_nonsing_inv_cancel_right _ A₀ (hu t ht)]
      rw [show A₀ * (1 + t • A₀) = (1 + t • A₀) * A₀ by simp [mul_add, add_mul], Matrix.mul_assoc,
        Matrix.nonsing_inv_mul_cancel_left _ _ (hu t ht)]
    refine ⟨ε, hε, ?_⟩
    intro A
    refine ⟨by simp [A], fun t ht => ?_, fun t ht i j => ?_⟩
    · simp only [A, Matrix.IsSymm, Matrix.transpose_mul, (Matrix.isSymm_one.add (hA.smul t)).inv.eq,
        hA.eq, hcomm t ht]
    have hM : ∀ a b : Fin d, DifferentiableAt ℝ (fun s : ℝ => (1 + s • A₀) a b) t := fun a b => by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
    have hdet : ∀ M : ℝ → Matrix (Fin d) (Fin d) ℝ, (∀ a b, DifferentiableAt ℝ (fun s => M s a b) t) →
        DifferentiableAt ℝ (fun s => (M s).det) t := fun M hM => by
      simp only [Matrix.det_apply']
      exact DifferentiableAt.fun_sum fun σ _ =>
        (DifferentiableAt.fun_finsetProd fun k _ => hM (σ k) k).const_mul _
    let D : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => deriv (fun s => A s i j) t
    have hD : ∀ i j, HasDerivAt (fun s => A s i j) (D i j) t := fun i j => by
      refine DifferentiableAt.hasDerivAt ?_
      simp only [A, Matrix.mul_apply, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
        Ring.inverse_eq_inv', Matrix.adjugate_apply]
      refine DifferentiableAt.fun_sum fun k _ =>
        (((hdet _ hM).inv (hu t ht).ne_zero).mul (hdet _ fun x y => ?_)).const_mul _
      simp only [Matrix.updateRow_apply]
      split
      exacts [differentiableAt_const _, hM x y]
    have key : D * (1 + t • A₀) + A t * A₀ = 0 := by
      ext a b
      have h2 : HasDerivAt (fun s => ∑ k, A s a k * (1 + s • A₀) k b) 0 t := by
        refine (hasDerivAt_const t (A₀ a b)).congr_of_eventuallyEq ?_
        filter_upwards [(continuous_abs.continuousAt).eventually_lt_const ht] with s hs
        rw [← Matrix.mul_apply]
        simp only [A]
        rw [Matrix.nonsing_inv_mul_cancel_right _ _ (hu s hs)]
      have := (HasDerivAt.fun_sum fun k _ => (hD a k).mul
        ((hasDerivAt_mul_const (A₀ k b)).const_add ((1 : Matrix (Fin d) (Fin d) ℝ) k b))).unique h2
      rw [Finset.sum_add_distrib] at this
      simpa [Matrix.mul_apply] using this
    have e2 := congrArg (fun M => M * (1 + t • A₀)⁻¹) (eq_neg_of_add_eq_zero_left key)
    rw [Matrix.mul_nonsing_inv_cancel_right _ _ (hu t ht), Matrix.neg_mul, Matrix.mul_assoc] at e2
    exact (e2 ▸ hD) i j
  · intro d κ
    obtain ⟨s, c, h1, h2, h3, h4⟩ : ∃ s c : ℝ → ℝ, s 0 = 0 ∧ c 0 = 1 ∧ (∀ r, HasDerivAt s (c r) r) ∧
        ∀ r, HasDerivAt c (-κ * s r) r := by
      rcases lt_trichotomy κ 0 with h | rfl | h
      · obtain ⟨w, hw0, hw2⟩ : ∃ w : ℝ, w ≠ 0 ∧ w ^ 2 = -κ :=
          ⟨_, (Real.sqrt_pos.2 (by linarith)).ne', Real.sq_sqrt (by linarith)⟩
        exact ⟨fun r => Real.sinh (r * w) / w, fun r => Real.cosh (r * w), by simp, by simp,
          fun r => ((hasDerivAt_mul_const w).sinh.div_const w).congr_deriv (by field_simp),
          fun r => (hasDerivAt_mul_const w).cosh.congr_deriv (by rw [← hw2]; field_simp)⟩
      · exact ⟨id, fun _ => 1, rfl, rfl, hasDerivAt_id, fun r => by simpa using hasDerivAt_const r (1:ℝ)⟩
      · obtain ⟨w, hw0, hw2⟩ : ∃ w : ℝ, w ≠ 0 ∧ w ^ 2 = κ :=
          ⟨_, (Real.sqrt_pos.2 h).ne', Real.sq_sqrt h.le⟩
        exact ⟨fun r => Real.sin (r * w) / w, fun r => Real.cos (r * w), by simp, by simp,
          fun r => ((hasDerivAt_mul_const w).sin.div_const w).congr_deriv (by field_simp),
          fun r => (hasDerivAt_mul_const w).cos.congr_deriv (by rw [← hw2]; field_simp)⟩
    refine ⟨s, c, h1, h2, h3, h4, ?_⟩
    intro r hr A i j
    have := ((h4 r).div (h3 r) hr).mul_const ((1 : Matrix (Fin d) (Fin d) ℝ) i j)
    simp only [A, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
    refine this.congr_deriv ?_
    field_simp
    ring
  · intro d A A₀ h0 hA hs hd
    refine ⟨Matrix.of (fun i j => deriv (fun t => A t i j) 0) + A₀ * A₀, fun i j => ⟨by simp, ?_⟩,
      fun B hB => ?_⟩
    · exact (Matrix.IsSymm.ext fun a b => by simp [fun t => (hs t).apply a b]).add
        (by simp [Matrix.IsSymm, hA.eq])
    · ext i j
      simp [(hB i j).1]
  · intro α hα h1 g
    have hD : ∀ x, HasDerivAt g ((1 + α) / 2 * (OMA_H_S.phi α (Real.sin (x/2)) * Real.cos (x/2))) x := by
      intro x
      have := ((hasDerivAt_abs_rpow (Real.sin (x/2)) (by linarith : 1 < 1 + α)).comp x
        ((hasDerivAt_id' x).div_const 2).sin).const_add 2
      refine this.congr_deriv ?_
      rw [OMA_H_S.phi, show 1 + α - 2 = α - 1 by ring]
      ring
    have hde := fun x => (hD x).deriv
    refine ⟨fun x => ?_, fun x => le_add_of_nonneg_right (by positivity),
      fun x => (hD x).differentiableAt, ?_, ?_⟩
    · simp only [g]
      rw [show (x + 2 * Real.pi) / 2 = x / 2 + Real.pi by ring, Real.sin_add_pi, abs_neg]
    · refine ⟨4, by norm_num, fun x y => ?_⟩
      rw [hde, hde, ← mul_sub, abs_mul, abs_of_pos (by linarith : (0:ℝ) < (1 + α) / 2)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans ?_
      have hsin : |Real.sin (x/2) - Real.sin (y/2)| ≤ |x - y| := by
        have := Real.abs_sin_sub_sin_le (x/2) (y/2)
        rw [← sub_div, abs_div, abs_two] at this
        linarith [abs_nonneg (x - y)]
      have hcos : |Real.cos (x/2) - Real.cos (y/2)| ≤ 2 * |x - y| ^ α := by
        rcases le_total (|x - y|) 1 with h | h
        · have := Real.abs_cos_sub_cos_le (x/2) (y/2)
          rw [← sub_div, abs_div, abs_two] at this
          linarith [Real.self_le_rpow_of_le_one (abs_nonneg (x - y)) h h1.le, abs_nonneg (x - y)]
        · linarith [Real.one_le_rpow h hα.le, abs_sub (Real.cos (x/2)) (Real.cos (y/2)),
            Real.abs_cos_le_one (x/2), Real.abs_cos_le_one (y/2)]
      have hb : |OMA_H_S.phi α (Real.sin (y/2))| ≤ 1 := by
        have := OMA_H_S.phi_nonneg α hα _ (abs_nonneg (Real.sin (y/2)))
        rw [OMA_H_S.phi, abs_abs] at this
        rw [OMA_H_S.phi, abs_mul, abs_of_nonneg (by positivity), this]
        exact Real.rpow_le_one (abs_nonneg _) (Real.abs_sin_le_one _) hα.le
      rw [show ∀ P Q a b : ℝ, P * a - Q * b = (P - Q) * a + Q * (a - b) from fun _ _ _ _ => by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      linarith [mul_le_mul ((OMA_H_S.phi_holder α hα h1 _ _).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hsin hα.le) (by norm_num))) (Real.abs_cos_le_one (x/2))
        (abs_nonneg _) (by positivity), mul_le_mul hb hcos (abs_nonneg _) zero_le_one]
    · rintro ⟨L, -, δ, hδ, h⟩
      obtain ⟨y, hK, hy0, hym⟩ := (((tendsto_rpow_neg_nhdsGT_zero (by linarith : α - 1 < 0)).eventually_gt_atTop
        (16 * L)).and (Ioo_mem_nhdsGT (lt_min (by linarith : 0 < δ / 4) one_half_pos))).exists
      obtain ⟨hyδ, hy1⟩ := lt_min_iff.1 hym
      rw [Real.rpow_sub_one hy0.ne', lt_div_iff₀ hy0] at hK
      have hs : y ≤ Real.sin (4 * y / 2) := by
        have := Real.mul_le_sin (by linarith : 0 ≤ 4 * y / 2) (by linarith [Real.pi_gt_three])
        have e : (1:ℝ) / 2 ≤ 2 / Real.pi :=
          (div_le_div_iff₀ two_pos Real.pi_pos).2 (by linarith [Real.pi_lt_four])
        linarith [mul_le_mul_of_nonneg_right e hy0.le]
      have hc : 1 / 2 ≤ Real.cos (4 * y / 2) := by
        nlinarith [Real.one_sub_sq_div_two_le_cos (x := 4 * y / 2)]
      have h2 := h (4 * y) 0 (abs_lt.2 ⟨by linarith, by linarith⟩) (by simpa using hδ)
      have d0 : deriv g 0 = 0 := by simp [hde, OMA_H_S.phi]
      rw [d0, sub_zero, sub_zero, hde, OMA_H_S.phi_nonneg α hα _ (hy0.le.trans hs),
        abs_of_pos (by linarith : (0:ℝ) < 4 * y)] at h2
      linarith [le_of_abs_le h2, mul_le_mul (by linarith : (1:ℝ) / 2 ≤ (1 + α) / 2)
        (mul_le_mul (Real.rpow_le_rpow hy0.le hs hα.le) hc (by norm_num)
          (Real.rpow_nonneg (hy0.le.trans hs) _)) (by positivity) (by linarith)]
