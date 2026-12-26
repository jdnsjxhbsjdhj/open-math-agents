import OMAStatements.S_mo_249251

open OMA.S_mo_249251 MeasureTheory Metric Set

namespace OMA.P249251

section brouwer

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- `det (1 + t A)` is a polynomial of degree at most 4 in `t`, given by Lagrange interpolation. -/
theorem det_interp (A : E4 →L[ℝ] E4) (t : ℝ) :
    (ContinuousLinearMap.id ℝ E4 + t • A).det = ∑ j ∈ Finset.range 5,
      (ContinuousLinearMap.id ℝ E4 + (j : ℝ) • A).det * (Lagrange.basis (Finset.range 5) (fun j : ℕ => (j : ℝ)) j).eval t := by
  classical
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let M : Matrix (Fin 4) (Fin 4) ℝ := LinearMap.toMatrix b b (A : E4 →ₗ[ℝ] E4)
  let p : Polynomial ℝ := ((Polynomial.X : Polynomial ℝ) • M.map Polynomial.C + (1 : Matrix (Fin 4) (Fin 4) ℝ).map Polynomial.C).det
  have hp : ∀ t : ℝ, p.eval t = (ContinuousLinearMap.id ℝ E4 + t • A).det := by
    intro t
    have h1 : (ContinuousLinearMap.id ℝ E4 + t • A).det = (1 + t • M).det := by
      change LinearMap.det ((ContinuousLinearMap.id ℝ E4 + t • A : E4 →L[ℝ] E4) : E4 →ₗ[ℝ] E4) = _
      rw [← LinearMap.det_toMatrix b]
      congr 1
      have : ((ContinuousLinearMap.id ℝ E4 + t • A : E4 →L[ℝ] E4) : E4 →ₗ[ℝ] E4) =
          LinearMap.id + t • (A : E4 →ₗ[ℝ] E4) := rfl
      rw [this, map_add, map_smul, LinearMap.toMatrix_id]
    rw [h1]
    change Polynomial.evalRingHom t p = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [Matrix.one_apply, hij]; ring
  have hd : p.degree < (Finset.range 5).card := by
    have h1 : p.natDegree ≤ Fintype.card (Fin 4) := Polynomial.natDegree_det_X_add_C_le M 1
    rw [Fintype.card_fin] at h1
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    rw [Finset.card_range]
    exact_mod_cast Nat.lt_succ_of_le h1
  have hi := Lagrange.eq_interpolate (s := Finset.range 5) (v := fun j : ℕ => (j : ℝ))
    (fun a _ b _ h => Nat.cast_injective h) hd
  rw [← hp t]
  conv_lhs => rw [hi]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, hp]

theorem cross {x y : E4} (hx : ‖x‖ ≤ 1) (hy : 1 ≤ ‖y‖) : ∃ s : E4, ‖s‖ = 1 ∧ ‖x - s‖ ≤ ‖x - y‖ := by
  have hc : ContinuousOn (fun t : ℝ => ‖x + t • (y - x)‖) (Icc 0 1) := by fun_prop
  have h0 : ‖x + (0 : ℝ) • (y - x)‖ ≤ 1 := by simpa using hx
  have h1 : 1 ≤ ‖x + (1 : ℝ) • (y - x)‖ := by simpa using hy
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc zero_le_one hc ⟨h0, h1⟩
  refine ⟨x + t • (y - x), h, ?_⟩
  have : x - (x + t • (y - x)) = t • (x - y) := by rw [smul_sub, smul_sub]; abel
  rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- No `C¹` retraction of the ball onto the sphere. -/
theorem no_smooth_retraction (f : E4 → E4) (U : Set E4) (hU : IsOpen U) (hBU : closedBall (0 : E4) 1 ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (h1 : ∀ x, ‖x‖ = 1 → f x = x) (h2 : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ = 1) : False := by
  classical
  let g : E4 → E4 := fun x => f x - x
  have hfd : ∀ x ∈ closedBall (0 : E4) 1, HasFDerivAt f (fderiv ℝ f x) x := fun x hx =>
    ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hBU hx))).hasFDerivAt
  let g' : E4 → E4 →L[ℝ] E4 := fun x => fderiv ℝ f x - ContinuousLinearMap.id ℝ E4
  have hgd : ∀ x ∈ closedBall (0 : E4) 1, HasFDerivAt g (g' x) x := fun x hx => (hfd x hx).sub (hasFDerivAt_id x)
  have hg'c : ContinuousOn g' (closedBall 0 1) :=
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hBU).sub continuousOn_const
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn hg'c
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  have hgs : ∀ x, ‖x‖ = 1 → g x = 0 := fun x hx => by simp only [g, h1 x hx, sub_self]
  have hL : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖g x - g y‖ ≤ C * ‖x - y‖ := fun x y hx hy =>
    (convex_closedBall (0 : E4) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hgd z hz).hasFDerivWithinAt) hC (by simpa using hy) (by simpa using hx)
  -- extension by zero
  let G : E4 → E4 := fun x => if ‖x‖ ≤ 1 then g x else 0
  have hGin : ∀ x, ‖x‖ ≤ 1 → G x = g x := fun x hx => if_pos hx
  have hGout : ∀ x, 1 ≤ ‖x‖ → G x = 0 := fun x hx => by
    by_cases h : ‖x‖ ≤ 1
    · rw [hGin x h, hgs x (le_antisymm h hx)]
    · exact if_neg h
  have hGL1 : ∀ x y, ‖x‖ ≤ 1 → 1 ≤ ‖y‖ → ‖G x - G y‖ ≤ C * ‖x - y‖ := fun x y hx hy => by
    obtain ⟨s, hs, hxs⟩ := cross hx hy
    rw [hGin x hx, hGout y hy]
    have := hL x s hx hs.le
    rw [hgs s hs] at this
    exact this.trans (mul_le_mul_of_nonneg_left hxs hC0)
  have hGL : ∀ x y, ‖G x - G y‖ ≤ C * ‖x - y‖ := fun x y => by
    rcases le_total ‖x‖ 1 with hx | hx <;> rcases le_total ‖y‖ 1 with hy | hy
    · rw [hGin x hx, hGin y hy]; exact hL x y hx hy
    · exact hGL1 x y hx hy
    · rw [norm_sub_rev, norm_sub_rev x y]; exact hGL1 y x hy hx
    · rw [hGout x hx, hGout y hy, sub_zero, norm_zero]; positivity
  -- the volume function
  let V : ℝ → ℝ := fun t => ∫ x in ball (0 : E4) 1, (ContinuousLinearMap.id ℝ E4 + t • g' x).det
  let P : Polynomial ℝ := ∑ j ∈ Finset.range 5,
    Polynomial.C (V j) * Lagrange.basis (Finset.range 5) (fun j : ℕ => (j : ℝ)) j
  have hdet : ∀ t : ℝ, IntegrableOn (fun x => (ContinuousLinearMap.id ℝ E4 + t • g' x).det) (ball (0 : E4) 1) := fun t => by
    refine IntegrableOn.mono_set ?_ ball_subset_closedBall
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) ?_
    exact ContinuousLinearMap.continuous_det.comp_continuousOn (continuousOn_const.add (hg'c.const_smul t))
  have hVP : ∀ t, V t = P.eval t := fun t => by
    have : V t = ∫ x in ball (0 : E4) 1, ∑ j ∈ Finset.range 5, (ContinuousLinearMap.id ℝ E4 + (j : ℝ) • g' x).det *
        (Lagrange.basis (Finset.range 5) (fun j : ℕ => (j : ℝ)) j).eval t := by
      simp only [V]; congr 1; funext x; exact det_interp _ t
    rw [this, integral_finset_sum (Finset.range 5) (fun j _ => (hdet (j : ℝ)).mul_const _), Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, Polynomial.eval_mul, Polynomial.eval_C]
  -- small times
  have hsmall : ∀ t : ℝ, 0 < t → t < 1 → t * C < 1 → V t = volume.real (ball (0 : E4) 1) := by
    intro t ht0 ht1 htC
    let F : E4 → E4 := fun x => x + t • g x
    have hFd : ∀ x ∈ ball (0 : E4) 1, HasFDerivWithinAt F (ContinuousLinearMap.id ℝ E4 + t • g' x) (ball 0 1) x :=
      fun x hx => ((hasFDerivAt_id x).add ((hgd x (ball_subset_closedBall hx)).const_smul t)).hasFDerivWithinAt
    have hinj : InjOn F (ball 0 1) := by
      intro x hx y hy hxy
      have hx' := (mem_ball_zero_iff.1 hx).le
      have hy' := (mem_ball_zero_iff.1 hy).le
      have e : x - y = -(t • (g x - g y)) := by
        have : x + t • g x = y + t • g y := hxy
        rw [smul_sub, neg_sub, sub_eq_sub_iff_add_eq_add, this, add_comm]
      have h3 : ‖x - y‖ ≤ t * C * ‖x - y‖ := by
        conv_lhs => rw [e]
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hL x y hx' hy') ht0.le
      have h4 : ‖x - y‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        nlinarith
      exact sub_eq_zero.1 (norm_eq_zero.1 h4)
    have himg : F '' ball 0 1 = ball 0 1 := by
      apply Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        have hx' := mem_ball_zero_iff.1 hx
        have e : F x = (1 - t) • x + t • f x := by simp only [F, g, smul_sub, sub_smul, one_smul]; abel
        rw [mem_ball_zero_iff, e]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_smul, norm_smul, h2 x hx'.le, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0,
          abs_of_pos (by linarith)]
        nlinarith
      · intro y hy
        have hy' := mem_ball_zero_iff.1 hy
        have hK : ContractingWith ⟨t * C, by positivity⟩ fun x => y - t • G x := by
          refine ⟨by exact_mod_cast htC, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
          rw [dist_eq_norm, dist_eq_norm]
          have : y - t • G a - (y - t • G b) = -(t • (G a - G b)) := by rw [smul_sub]; abel
          rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
          change _ ≤ t * C * _
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hGL a b) ht0.le
        obtain ⟨x, hx⟩ : ∃ x, y - t • G x = x := ⟨_, hK.fixedPoint_isFixedPt⟩
        have hxb : ‖x‖ < 1 := by
          by_contra hge
          push Not at hge
          rw [hGout x hge, smul_zero, sub_zero] at hx
          rw [hx] at hy'; linarith
        refine ⟨x, mem_ball_zero_iff.2 hxb, ?_⟩
        rw [hGin x hxb.le] at hx
        change x + t • g x = y
        nth_rewrite 1 [← hx]
        exact sub_add_cancel _ _
    have hpos : ∀ x ∈ ball (0 : E4) 1, 0 < (ContinuousLinearMap.id ℝ E4 + t • g' x).det := by
      intro x hx
      have hx' := hC x (ball_subset_closedBall hx)
      have hne : ∀ s ∈ Icc (0 : ℝ) t, (ContinuousLinearMap.id ℝ E4 + s • g' x).det ≠ 0 := by
        intro s hs h0
        have h0' : LinearMap.det ((ContinuousLinearMap.id ℝ E4 + s • g' x : E4 →L[ℝ] E4) : E4 →ₗ[ℝ] E4) = 0 := h0
        have hk := LinearMap.bot_lt_ker_of_det_eq_zero h0'
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk.ne'
        have hv' : v + s • g' x v = 0 := hv
        have h3 : ‖v‖ ≤ s * C * ‖v‖ := by
          have e : v = -(s • g' x v) := eq_neg_of_add_eq_zero_left hv'
          conv_lhs => rw [e]
          rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, mul_assoc]
          exact mul_le_mul_of_nonneg_left (((g' x).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right hx' (norm_nonneg _))) hs.1
        have h4 : 0 < ‖v‖ := norm_pos_iff.2 hv0
        have h5 : s * C ≤ t * C := mul_le_mul_of_nonneg_right hs.2 hC0
        nlinarith
      by_contra hle
      push Not at hle
      have hc : ContinuousOn (fun s : ℝ => (ContinuousLinearMap.id ℝ E4 + s • g' x).det) (Icc 0 t) :=
        (ContinuousLinearMap.continuous_det.comp (by fun_prop)).continuousOn
      have h0 : (0 : ℝ) ≤ (ContinuousLinearMap.id ℝ E4 + (0 : ℝ) • g' x).det := by
        have e : ContinuousLinearMap.id ℝ E4 + (0 : ℝ) • g' x = ContinuousLinearMap.id ℝ E4 := by
          ext v; simp
        rw [e]
        change (0 : ℝ) ≤ LinearMap.det (LinearMap.id : E4 →ₗ[ℝ] E4)
        rw [LinearMap.det_id]; exact zero_le_one
      obtain ⟨s, hs, h⟩ := intermediate_value_Icc' ht0.le hc ⟨hle, h0⟩
      exact hne s hs h
    have hcv := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball hFd hinj (fun _ => (1 : ℝ))
    rw [himg] at hcv
    have hr : ∫ x in ball (0 : E4) 1, |(ContinuousLinearMap.id ℝ E4 + t • g' x).det| • (1 : ℝ) = V t := by
      refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
      simp only [smul_eq_mul, mul_one]
      exact abs_of_pos (hpos x hx)
    rw [hr] at hcv
    rw [← hcv]; simp
  -- the polynomial is constant
  have hconst : P = Polynomial.C (volume.real (ball (0 : E4) 1)) := by
    let δ := 1 / (C + 1)
    have hδ : 0 < δ := by positivity
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (s := Ioo 0 (min δ 1)) ?_ (Ioo_infinite (lt_min hδ one_pos)))
    intro t ht
    have h3 : t < δ := ht.2.trans_le (min_le_left _ _)
    have h4 : t < 1 := ht.2.trans_le (min_le_right _ _)
    have h5 : t * C < 1 := by
      have : t * (C + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at h3
      nlinarith [ht.1]
    change P.eval t = _
    rw [← hVP, hsmall t ht.1 h4 h5, Polynomial.eval_C]
  -- at time one the determinant vanishes
  have hV1 : V 1 = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hx' := mem_ball_zero_iff.1 hx
    have e : ContinuousLinearMap.id ℝ E4 + (1 : ℝ) • g' x = fderiv ℝ f x := by simp only [g', one_smul]; abel
    rw [e]
    by_contra hne
    have hu : IsUnit (LinearMap.det (fderiv ℝ f x : E4 →ₗ[ℝ] E4)) := isUnit_iff_ne_zero.2 hne
    have hsurj : Function.Surjective (fderiv ℝ f x) :=
      ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det (fderiv ℝ f x : E4 →ₗ[ℝ] E4)).2 hu)).2
    obtain ⟨v, hv⟩ := hsurj (f x)
    have hd := hfd x (ball_subset_closedBall hx)
    have hi : HasFDerivAt (fun y => inner ℝ (f y) (f y)) _ x := hd.inner ℝ hd
    have hc : (fun y => inner ℝ (f y) (f y)) =ᶠ[nhds x] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      rw [real_inner_self_eq_norm_sq, h2 y (mem_ball_zero_iff.1 hy).le, one_pow]
    have h0 := hi.unique ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hc)
    have h3 := DFunLike.congr_fun h0 v
    simp [hv, real_inner_self_eq_norm_sq, h2 x hx'.le] at h3
  have hvol : 0 < volume.real (ball (0 : E4) 1) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨measure_ball_pos _ _ one_pos, measure_ball_lt_top⟩
  have := hVP 1
  rw [hV1, hconst, Polynomial.eval_C] at this
  linarith

/-- No continuous retraction of the ball onto the sphere. -/
theorem no_retraction (r : E4 → E4) (hr : ContinuousOn r (closedBall 0 1)) (h1 : ∀ x, ‖x‖ = 1 → r x = x)
    (h2 : ∀ x, ‖x‖ ≤ 1 → ‖r x‖ = 1) : False := by
  -- a nowhere zero extension that is the identity outside the half ball
  let R : E4 → E4 := fun x => if ‖x‖ ≤ 1 / 2 then (1 / 2 : ℝ) • r ((2 : ℝ) • x) else x
  have hRc : Continuous R := by
    refine continuous_if_le continuous_norm continuous_const ?_ continuousOn_id ?_
    · refine ContinuousOn.const_smul (hr.comp (continuous_id.const_smul (2 : ℝ)).continuousOn fun x hx => ?_) (1 / 2 : ℝ)
      have hx' : ‖x‖ ≤ 1 / 2 := hx
      change (2 : ℝ) • x ∈ closedBall (0 : E4) 1
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]; linarith
    · intro x hx
      have : ‖(2 : ℝ) • x‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, hx]; norm_num
      rw [h1 _ this, smul_smul]; norm_num
  have hRn : ∀ x, 1 / 2 ≤ ‖R x‖ := fun x => by
    by_cases hx : ‖x‖ ≤ 1 / 2
    · have h3 : ‖(2 : ℝ) • x‖ ≤ 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]; linarith
      simp only [R, if_pos hx, norm_smul, h2 _ h3]; norm_num
    · simp only [R, if_neg hx]; exact (not_le.1 hx).le
  let w : E4 → E4 := fun x => (max (1 - ‖x‖ ^ 2) (3 / 4))⁻¹ • (R x - x)
  have hw : Continuous w := by
    refine Continuous.smul (Continuous.inv₀ ((continuous_const.sub (continuous_norm.pow 2)).max continuous_const) fun x => ?_) (hRc.sub continuous_id)
    exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) (le_max_right _ _)).ne'
  have hwR : ∀ x, x + (1 - ‖x‖ ^ 2) • w x = R x := fun x => by
    by_cases hx : ‖x‖ ≤ 1 / 2
    · have h3 : (3 / 4 : ℝ) ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      simp only [w, max_eq_left h3]
      rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]; abel
    · have : R x = x := if_neg hx
      simp only [w, this, sub_self, smul_zero, add_zero]
  obtain ⟨p, hp, hpw, -⟩ := hw.exists_contDiff_approx 1 (ε := fun _ => 1 / 4) continuous_const fun _ => by norm_num
  let h : E4 → E4 := fun x => x + (1 - ‖x‖ ^ 2) • p x
  have hh : ContDiff ℝ 1 h := contDiff_id.add ((contDiff_const.sub (contDiff_norm_sq ℝ)).smul (by exact_mod_cast hp))
  have hhne : ∀ x, ‖x‖ ≤ 1 → h x ≠ 0 := fun x hx h0 => by
    have e : R x = (1 - ‖x‖ ^ 2) • (w x - p x) := by
      rw [← sub_zero (R x), ← h0, ← hwR x]; simp only [h, smul_sub]; abel
    have h3 := hRn x
    have h4 := hpw x
    rw [dist_eq_norm, norm_sub_rev] at h4
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [norm_nonneg x])] at h3
    nlinarith [norm_nonneg x, norm_nonneg (w x - p x)]
  refine no_smooth_retraction (fun x => ‖h x‖⁻¹ • h x) {x | h x ≠ 0} (isOpen_ne_fun hh.continuous continuous_const)
    (fun x hx => hhne x (mem_closedBall_zero_iff.1 hx)) ?_ ?_ ?_
  · intro x hx
    exact (((hh.contDiffAt.norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul hh.contDiffAt).contDiffWithinAt
  · intro x hx
    have : h x = x := by simp only [h, hx]; simp
    simp only [this, hx]; simp
  · intro x hx
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hhne x hx))]

end brouwer

open scoped ZeroAtInfty

/-! ### Coordinates on the three sphere -/

abbrev S3 := sphere (0 : E4) 1
abbrev R3 := EuclideanSpace ℝ (Fin 3)

noncomputable def J (a b : ℂ) : E4 := !₂[a.re, a.im, b.re, b.im]
def al (y : E4) : ℂ := ⟨y 0, y 1⟩
def be (y : E4) : ℂ := ⟨y 2, y 3⟩

theorem al_cont : Continuous al := by
  have : al = fun y : E4 => ((y 0 : ℝ) : ℂ) + (y 1 : ℝ) * Complex.I := by
    funext y; apply Complex.ext <;> simp [al]
  rw [this]; fun_prop
theorem be_cont : Continuous be := by
  have : be = fun y : E4 => ((y 2 : ℝ) : ℂ) + (y 3 : ℝ) * Complex.I := by
    funext y; apply Complex.ext <;> simp [be]
  rw [this]; fun_prop

theorem J_al_be (y : E4) : J (al y) (be y) = y := by
  ext i; fin_cases i <;> rfl

theorem J_cont : Continuous fun p : ℂ × ℂ => J p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Complex.continuous_re.comp continuous_fst
  · exact Complex.continuous_im.comp continuous_fst
  · exact Complex.continuous_re.comp continuous_snd
  · exact Complex.continuous_im.comp continuous_snd

theorem J_norm (a b : ℂ) : ‖J a b‖ ^ 2 = Complex.normSq a + Complex.normSq b := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Complex.normSq_apply, Complex.normSq_apply]
  simp [J]; ring

theorem J_one {a b : ℂ} (h : Complex.normSq a + Complex.normSq b = 1) : ‖J a b‖ = 1 := by
  have h1 := J_norm a b
  rw [h] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg (J a b)) two_ne_zero).1 h1

theorem al_be_norm (y : S3) : Complex.normSq (al y) + Complex.normSq (be y) = 1 := by
  rw [← J_norm, J_al_be, mem_sphere_zero_iff_norm.1 y.2, one_pow]

noncomputable def v : S3 := ⟨J 1 0, mem_sphere_zero_iff_norm.2 (J_one (by simp))⟩

instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

noncomputable def st : OpenPartialHomeomorph S3 R3 := stereographic' 3 v

theorem st_source : st.source = {v}ᶜ := stereographic'_source v
theorem st_target : st.target = univ := stereographic'_target v

noncomputable def u (x : R3) : S3 := st.symm x

theorem u_cont : Continuous u := by
  have h := st.continuousOn_symm
  rw [st_target, continuousOn_univ] at h
  exact h

theorem u_st {p : S3} (hp : p ≠ v) : u (st p) = p := st.left_inv (by rw [st_source]; exact hp)
theorem st_u (x : R3) : st (u x) = x := st.right_inv (by rw [st_target]; trivial)
theorem u_ne (x : R3) : u x ≠ v := by
  have := st.map_target (x := x) (by rw [st_target]; trivial)
  rw [st_source] at this; exact this

theorem u_lim : Filter.Tendsto u (Filter.cocompact R3) (nhds v) := by
  intro N hN
  obtain ⟨O, hON, hO, hv⟩ := _root_.mem_nhds_iff.1 hN
  have hK : IsCompact (st '' Oᶜ) := by
    refine hO.isClosed_compl.isCompact.image_of_continuousOn (st.continuousOn.mono ?_)
    rw [st_source]
    intro p hp hpv
    rw [mem_singleton_iff] at hpv
    exact hp (hpv ▸ hv)
  rw [Filter.mem_map]
  refine Filter.mem_of_superset hK.compl_mem_cocompact fun x hx => hON ?_
  by_contra hne
  exact hx ⟨u x, hne, st_u x⟩

/-! ### The morphism -/

noncomputable def fA : C₀(R3, ℂ) where
  toFun x := al (u x) - 1
  continuous_toFun := (al_cont.comp (continuous_subtype_val.comp u_cont)).sub continuous_const
  zero_at_infty' := by
    have h := ((al_cont.comp continuous_subtype_val).sub (continuous_const (y := (1 : ℂ)))).tendsto v |>.comp u_lim
    have e : al (v : E4) - 1 = 0 := by apply Complex.ext <;> simp [al, v, J]
    exact e ▸ h

noncomputable def fB : C₀(R3, ℂ) where
  toFun x := be (u x)
  continuous_toFun := be_cont.comp (continuous_subtype_val.comp u_cont)
  zero_at_infty' := by
    have h := (be_cont.comp continuous_subtype_val).tendsto v |>.comp u_lim
    have e : be (v : E4) = 0 := by apply Complex.ext <;> simp [be, v, J]
    exact e ▸ h

theorem rel (x : R3) : starRingEnd ℂ (fA x + 1) * (fA x + 1) + starRingEnd ℂ (fB x) * fB x = 1 := by
  have h := al_be_norm (u x)
  have e1 : fA x + 1 = al (u x) := sub_add_cancel _ _
  have e2 : fB x = be (u x) := rfl
  rw [e1, e2, ← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self]
  exact_mod_cast h

noncomputable def WW : Coef 3 2 := CStarMatrix.ofMatrix !![fA, -star fB; fB, star fA]

theorem WW_rel : star WW * WW + WW + star WW = 0 := by
  refine CStarMatrix.ext fun i j => ZeroAtInftyContinuousMap.ext fun x => ?_
  have h := rel x
  rw [map_add, map_one] at h
  fin_cases i <;> fin_cases j <;>
    simp [WW, CStarMatrix.add_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two] <;>
    first | linear_combination h | ring

theorem WW_rel' : WW * star WW + WW + star WW = 0 := by
  refine CStarMatrix.ext fun i j => ZeroAtInftyContinuousMap.ext fun x => ?_
  have h := rel x
  rw [map_add, map_one] at h
  fin_cases i <;> fin_cases j <;>
    simp [WW, CStarMatrix.add_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two] <;>
    first | linear_combination h | ring

theorem WW_normal : IsStarNormal WW := by
  refine ⟨?_⟩
  have h : star WW * WW = WW * star WW := by
    have := WW_rel.trans WW_rel'.symm
    exact add_right_cancel (add_right_cancel this)
  exact h

noncomputable instance ord : PartialOrder C₀(R3, ℂ) := CStarAlgebra.spectralOrder _
instance sord : StarOrderedRing C₀(R3, ℂ) := CStarAlgebra.spectralOrderedRing _

/-- The quasispectrum of `WW` lies on the unit circle centred at `-1`. -/
theorem quasi_circle (z : quasispectrum ℂ WW) : ‖(z : ℂ) + 1‖ = 1 := by
  let c := cfcₙHom (R := ℂ) WW_normal
  let i : ContinuousMapZero (quasispectrum ℂ WW) ℂ := .id (quasispectrum ℂ WW)
  have hi : c i = WW := cfcₙHom_id (R := ℂ) WW_normal
  have h : c (star i * i + i + star i) = c 0 := by
    rw [map_add, map_add, map_mul, map_star, hi, map_zero]; exact WW_rel
  have h2 := DFunLike.congr_fun (cfcₙHom_injective (R := ℂ) WW_normal h) z
  have h3 : starRingEnd ℂ (z : ℂ) * z + z + starRingEnd ℂ (z : ℂ) = 0 := h2
  have h4 : Complex.normSq ((z : ℂ) + 1) = 1 := by
    have : ((Complex.normSq ((z : ℂ) + 1) : ℝ) : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self, map_add, map_one]; linear_combination h3
    exact_mod_cast this
  rw [Complex.normSq_eq_norm_sq] at h4
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg ((z : ℂ) + 1)) two_ne_zero).1 h4

noncomputable def toCirc (z : quasispectrum ℂ WW) : Circle := ⟨(z : ℂ) + 1, mem_sphere_zero_iff_norm.2 (quasi_circle z)⟩

theorem toCirc_cont : Continuous toCirc := Continuous.subtype_mk (continuous_subtype_val.add continuous_const) _

noncomputable def tau : pointed Circle 1 →⋆ₙₐ[ℂ] ContinuousMapZero (quasispectrum ℂ WW) ℂ where
  toFun f := ⟨⟨fun z => f.1 (toCirc z), f.1.continuous.comp toCirc_cont⟩, by
    change f.1 (toCirc 0) = 0
    have : toCirc 0 = 1 := by apply Subtype.ext; simp [toCirc]
    rw [this]; exact f.2⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

noncomputable def phi : Mor Circle 1 3 2 := (cfcₙHom (R := ℂ) WW_normal).comp tau

/-- The generator `z - 1`. -/
noncomputable def f0 : pointed Circle 1 :=
  ⟨{ toFun := fun z => (z : ℂ) - 1
     continuous_toFun := by fun_prop
     zero_at_infty' := by rw [Filter.cocompact_eq_bot]; exact Filter.tendsto_bot }, by
    change ((1 : Circle) : ℂ) - 1 = 0; simp⟩

theorem f0_rel : star f0 * f0 + f0 + star f0 = 0 := by
  refine Subtype.ext (ZeroAtInftyContinuousMap.ext fun z => ?_)
  change starRingEnd ℂ ((z : ℂ) - 1) * ((z : ℂ) - 1) + ((z : ℂ) - 1) + starRingEnd ℂ ((z : ℂ) - 1) = 0
  have h : starRingEnd ℂ (z : ℂ) * z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe]; simp
  rw [map_sub, map_one]; linear_combination h

theorem phi_f0 : phi f0 = WW := by
  have : tau f0 = .id (quasispectrum ℂ WW) := by
    refine ContinuousMapZero.ext fun z => ?_
    change ((z : ℂ) + 1) - 1 = z
    ring
  change cfcₙHom (R := ℂ) WW_normal (tau f0) = WW
  rw [this]; exact cfcₙHom_id (R := ℂ) WW_normal

/-! ### Extension of functions to the sphere -/

open Classical in
noncomputable def ext0 (c : C₀(R3, ℂ)) (p : S3) : ℂ := if p = v then 0 else c (st p)

theorem ext0_cont (c : C₀(R3, ℂ)) : Continuous (ext0 c) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p = v
  · subst hp
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have h := c.zero_at_infty'
    rw [Metric.tendsto_nhds] at h
    obtain ⟨K, hK, hKc⟩ := Filter.mem_cocompact.1 (h ε hε)
    have hcl : IsClosed (u '' K) := (hK.image u_cont).isClosed
    have hv : v ∈ (u '' K)ᶜ := by rintro ⟨x, -, hx⟩; exact u_ne x hx
    filter_upwards [hcl.isOpen_compl.mem_nhds hv] with p hp
    have e : ext0 c v = 0 := if_pos rfl
    rw [e]
    by_cases h1 : p = v
    · rw [h1, e, dist_self]; exact hε
    · rw [ext0, if_neg h1]
      exact hKc fun hx => hp ⟨st p, hx, u_st h1⟩
  · have h1 : ContinuousAt st p := st.continuousAt (by rw [st_source]; exact hp)
    refine (c.continuous.continuousAt.comp h1).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hp] with p' hp'
    exact (if_neg hp').symm

noncomputable def extC (c : C₀(R3, ℂ)) : C(S3, ℂ) := ⟨ext0 c, ext0_cont c⟩

theorem extC_cont : Continuous extC := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun c c' => ?_)
  rw [NNReal.coe_one, one_mul]
  refine (ContinuousMap.dist_le dist_nonneg).2 fun p => ?_
  change dist (ext0 c p) (ext0 c' p) ≤ _
  by_cases h1 : p = v
  · rw [ext0, ext0, if_pos h1, if_pos h1, dist_self]; exact dist_nonneg
  · rw [ext0, ext0, if_neg h1, if_neg h1]
    exact BoundedContinuousFunction.dist_coe_le_dist (f := c.toBCF) (g := c'.toBCF) (st p)

/-! ### From a homotopy to a retraction -/

noncomputable def nrm (x : E4) : S3 :=
  if h : x = 0 then v else ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)])⟩

theorem nrm_cont {x : E4} (hx : x ≠ 0) : ContinuousAt nrm x := by
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  have h : ContinuousAt (fun x : E4 => ‖x‖⁻¹ • x) x :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hx)).smul continuousAt_id
  refine h.congr ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  have hy' : y ≠ 0 := hy
  simp [nrm, hy']

theorem no_contraction (H : unitInterval × S3 → S3) (hH : Continuous H) (h0 : ∀ p, H (0, p) = p)
    (h1 : ∀ p, H (1, p) = v) : False := by
  let τ : E4 → unitInterval := fun x => projIcc 0 1 zero_le_one (1 - ‖x‖)
  have hτ : Continuous τ := continuous_projIcc.comp (continuous_const.sub continuous_norm)
  have hτ0 : τ 0 = 1 := by simp [τ]
  refine no_retraction (fun x => (H (τ x, nrm x) : E4)) (Continuous.continuousOn ?_) ?_ ?_
  · refine continuous_subtype_val.comp (continuous_iff_continuousAt.2 fun x => ?_)
    by_cases hx : x = 0
    · subst hx
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hu := CompactSpace.uniformContinuous_of_continuous hH
      obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 hu ε hε
      have ht := Metric.tendsto_nhds.1 (hτ.tendsto 0) δ hδ
      filter_upwards [ht] with x hx
      rw [hτ0, h1, ← h1 (nrm x)]
      refine hd ?_
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, ← hτ0]
      exact hx
    · exact hH.continuousAt.comp (hτ.continuousAt.prodMk (nrm_cont hx))
  · intro x hx
    have hx0 : x ≠ 0 := by rintro rfl; rw [norm_zero] at hx; exact zero_ne_one hx
    have : τ x = 0 := by simp [τ, hx]
    simp only [this, h0]
    simp [nrm, hx0, hx]
  · intro x _
    exact mem_sphere_zero_iff_norm.1 (H (τ x, nrm x)).2

theorem entry_rel (T : Coef 3 2) (hT : star T * T + T + star T = 0) (x : R3) :
    Complex.normSq (1 + T 0 0 x) + Complex.normSq (T 1 0 x) = 1 := by
  have h := congrArg (fun M : Coef 3 2 => M 0 0 x) hT
  simp [CStarMatrix.add_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two] at h
  have : ((Complex.normSq (1 + T 0 0 x) + Complex.normSq (T 1 0 x) : ℝ) : ℂ) = 1 := by
    push_cast
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self, map_add, map_one]
    linear_combination h
  exact_mod_cast this

theorem entry_cont {T : unitInterval → Coef 3 2} (h : Continuous T) (i j : Fin 2) : Continuous fun t => T t i j :=
  (continuous_apply j).comp ((continuous_apply i).comp h)

end OMA.P249251

open OMA.P249251 in
theorem OMA.solution : type_of% @OMA.S_mo_249251.main := by
  refine ⟨phi, ?_⟩
  rintro ⟨Φ, hc, h0, h1⟩
  let T : unitInterval → Coef 3 2 := fun t => Φ t f0
  have hT : ∀ t, star (T t) * T t + T t + star (T t) = 0 := fun t => by
    have h := congrArg (Φ t) f0_rel
    rw [map_add, map_add, map_mul, map_star, map_zero] at h
    exact h
  let a : unitInterval × S3 → ℂ := fun q => extC (T q.1 0 0) q.2
  let b : unitInterval × S3 → ℂ := fun q => extC (T q.1 1 0) q.2
  have ha : Continuous a :=
    ((extC_cont.comp (entry_cont (hc f0) 0 0)).comp continuous_fst).eval continuous_snd
  have hb : Continuous b :=
    ((extC_cont.comp (entry_cont (hc f0) 1 0)).comp continuous_fst).eval continuous_snd
  have hn : ∀ q, Complex.normSq (1 + a q) + Complex.normSq (b q) = 1 := by
    rintro ⟨t, p⟩
    change Complex.normSq (1 + ext0 _ p) + Complex.normSq (ext0 _ p) = 1
    by_cases hp : p = v
    · rw [ext0, ext0, if_pos hp, if_pos hp]; simp
    · rw [ext0, ext0, if_neg hp, if_neg hp]; exact entry_rel _ (hT t) _
  let H : unitInterval × S3 → S3 := fun q => ⟨J (1 + a q) (b q), mem_sphere_zero_iff_norm.2 (J_one (hn q))⟩
  have hH : Continuous H :=
    Continuous.subtype_mk (J_cont.comp ((continuous_const.add ha).prodMk hb)) _
  refine no_contraction H hH (fun p => Subtype.ext ?_) fun p => Subtype.ext ?_
  · have e : T 0 = WW := by change Φ 0 f0 = WW; rw [h0, phi_f0]
    change J (1 + ext0 (T 0 0 0) p) (ext0 (T 0 1 0) p) = p
    rw [e]
    by_cases hp : p = v
    · rw [ext0, ext0, if_pos hp, if_pos hp, add_zero, hp]; rfl
    · rw [ext0, ext0, if_neg hp, if_neg hp]
      have e1 : 1 + (WW 0 0) (st p) = al p := by
        change 1 + (al (u (st p)) - 1) = al p
        rw [u_st hp]; ring
      have e2 : (WW 1 0) (st p) = be p := by
        change be (u (st p)) = be p
        rw [u_st hp]
      rw [e1, e2, J_al_be]
  · have e : T 1 = 0 := by change Φ 1 f0 = 0; rw [h1]; rfl
    change J (1 + ext0 (T 1 0 0) p) (ext0 (T 1 1 0) p) = v
    rw [e]
    have z0 : ∀ i j : Fin 2, ext0 ((0 : Coef 3 2) i j) p = 0 := fun i j => by
      by_cases hp : p = v
      · exact if_pos hp
      · rw [ext0, if_neg hp]; rfl
    rw [z0, z0, add_zero]; rfl
