import OMAStatements.S_mo_462221
open OMA.S_mo_462221
open MeasureTheory Real Filter Topology
private lemma taylor (x : ℝ) :
    exp x - (1 + x + x ^ 2 / 2) ≤ |x| ^ 3 * exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 3
  norm_num [Finset.sum_range_succ, Nat.factorial, ← Complex.ofReal_exp,
    ← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_add,
    ← Complex.ofReal_sub] at h
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  push_cast at h
  exact h

private lemma paths_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (hc : Continuous F) (S : Submodule ℝ E) (v : E) (hv : v ∈ S)
    (r a : ℝ) (hr : 0 < r) (hv' : r < ‖v‖) (hb : ∀ x : E, ‖x‖ = r → a ≤ F x) :
    a ≤ passLevel F S v := by
  unfold passLevel
  refine le_csInf ?_ ?_
  · refine ⟨_, Path.segment 0 v, ?_, rfl⟩
    intro t
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module, smul_zero, zero_add]
    exact S.smul_mem _ hv
  · rintro b ⟨γ, _, rfl⟩
    have h : r ∈ Set.range (fun t => ‖γ t‖) := by
      apply intermediate_value_univ 0 1 γ.continuous.norm
      exact ⟨by simpa using hr.le, by simpa using hv'.le⟩
    obtain ⟨t, ht⟩ := h
    exact (hb (γ t) ht).trans (le_csSup (isCompact_range (hc.comp γ.continuous)).bddAbove
      ⟨t, rfl⟩)

private lemma pointwise (r z : ℝ) (hr : 0 < r) (hr' : r < 1) :
    exp (r * z) ≤ 1 + r * z + (r * z) ^ 2 / 2 + (6 * r ^ 3) * exp (2 * |z|) := by
  have h := taylor (r * z)
  rw [abs_mul, abs_of_pos hr, mul_pow r |z|] at h
  have h3 := Real.pow_div_factorial_le_exp _ (abs_nonneg z) 3
  norm_num [Nat.factorial] at h3
  rw [add_comm, ← sub_le_iff_le_add]
  refine h.trans ?_
  calc
    _ ≤ r ^ 3 * (6 * exp |z|) * exp |z| := by
      gcongr
      · linarith
      · exact mul_le_of_le_one_left (abs_nonneg _) hr'.le
    _ = _ := by rw [two_mul, exp_add]; ring

theorem OMA.solution : type_of% @OMA.S_mo_462221.main := by
  intro M E _ μ _ _ _ _ U k l L hk hl gap hi hz hs hp he S v hv hn F hc hneg
  have hL := lt_trans (mul_pos hk hl) gap
  have h0 : F 0 = 0 := by simp [F, meanEnergy]
  let J := fun x => ∫ p, exp (k * U x p) ∂μ
  have jp (x : E) : 0 < J x := by
    unfold J
    rw [integral_pos_iff_support_of_nonneg (fun p => (exp_pos _).le) (he x)]
    simp [Function.support, exp_ne_zero]
  have jc : Continuous J := by
    have eq : J = fun x : E => exp ((‖x‖ ^ 2 / 2 - F x) / (l / k)) := by
      funext x
      change J x = exp ((‖x‖ ^ 2 / 2 - (‖x‖ ^ 2 / 2 - l / k * log (J x))) / (l / k))
      rw [sub_sub_cancel, mul_div_cancel_left₀ _ (div_pos hl hk).ne', exp_log (jp x)]
    rw [eq]
    have := hc.continuous
    fun_prop
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.mp
    ((jc.tendsto 0).eventually (gt_mem_nhds (lt_add_one (J 0))))
  let d := ε / 2
  have hd0 : 0 < d := half_pos hε
  let C := 2 * (J 0 + 1)
  have small (y : E) (hy : ‖y‖ = d) : J y < J 0 + 1 :=
    hsmall (by rw [dist_zero_right, hy]; exact half_lt_self hε)
  let D := fun t : ℝ => 1 / 2 - l / k * (k ^ 2 / (2 * L) + 6 * (2 / d) ^ 3 * t * C)
  have hd : 0 < D 0 := by
    simp only [D, mul_zero, zero_mul, add_zero]
    field_simp
    nlinarith
  have hd' : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < D t :=
    (show Continuous D by unfold D; fun_prop).continuousWithinAt.eventually (lt_mem_nhds hd)
  have hevr : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < d / 2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hd0))
  obtain ⟨r, hdr, hr, hr', hr2⟩ := (hd'.and (hevr.and (hev1.and hev2))).exists
  change 0 < r at hr
  change r < 1 at hr'
  let a := r ^ 2 * D r
  have ha : 0 < a := mul_pos (pow_pos hr _) hdr
  have hb : ∀ x, ‖x‖ = r → a ≤ F x := by
    intro x hx
    let y := (d / r) • x
    have hy : ‖y‖ = d := by
      unfold y
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hd0 hr), hx,
        div_mul_cancel₀ _ hr.ne']
    let Y := fun p => exp (k * U y p) + exp (k * U (-y) p)
    have hiY : Integrable Y μ := (he y).add (he (-y))
    have hY : (∫ p, Y p ∂μ) ≤ C := by
      unfold Y
      rw [integral_add (he y) (he (-y))]
      change J y + J (-y) ≤ 2 * (J 0 + 1)
      linarith [small y hy, small (-y) (by rwa [norm_neg])]
    have ht : 2 * r / d < 1 := by rw [div_lt_iff₀ hd0]; linarith
    have hi1 : Integrable (fun p => 1 + k * U x p) μ := (integrable_const (μ := μ) (1 : ℝ)).add ((hi x).const_mul k)
    have hi2 := (hs x).const_mul (k ^ 2 / 2)
    have hi3 := hiY.const_mul (6 * (2 * r / d) ^ 3)
    have bound : (∫ p, exp (k * U x p) ∂μ) ≤
        ∫ p, (1 + k * U x p + k ^ 2 / 2 * U x p ^ 2 + 6 * (2 * r / d) ^ 3 * Y p) ∂μ := by
      apply integral_mono (he x) ((hi1.add hi2).add hi3)
      intro p
      simp only [Pi.add_apply]
      have eq : 2 * r / d * (k * U y p / 2) = k * U x p := by
        simp only [y, map_smul, Pi.smul_apply, smul_eq_mul]
        field_simp
      have h := pointwise _ (k * U y p / 2) (by positivity) ht
      rw [eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), show ∀ z : ℝ, 2 * (z / 2) = z from fun z => by ring] at h
      have haux : exp |k * U y p| ≤ Y p := by
        simp only [Y, map_neg, Pi.neg_apply, mul_neg]
        rcases le_total 0 (k * U y p) with hp' | hp'
        · rw [abs_of_nonneg hp']; exact le_add_of_nonneg_right (exp_pos _).le
        · rw [abs_of_nonpos hp']; exact le_add_of_nonneg_left (exp_pos _).le
      linarith [mul_le_mul_of_nonneg_left haux (show 0 ≤ 6 * (2 * r / d) ^ 3 by positivity)]
    have hi12 : Integrable (fun p => 1 + k * U x p + k ^ 2 / 2 * U x p ^ 2) μ := hi1.add hi2
    rw [integral_add hi12 hi3, integral_add hi1 hi2,
        integral_add (integrable_const _) ((hi x).const_mul k),
        integral_const, integral_const_mul, integral_const_mul, integral_const_mul, hz] at bound
    simp only [probReal_univ, one_smul, mul_zero, add_zero] at bound
    have pos := jp x
    unfold J at pos
    have hsp : (∫ p, U x p ^ 2 ∂μ) ≤ r ^ 2 / L := by
      rw [le_div_iff₀ hL, mul_comm, ← hx]
      exact hp x
    have est : log (∫ p, exp (k * U x p) ∂μ) ≤
        r ^ 2 * (k ^ 2 / (2 * L) + 6 * (2 / d) ^ 3 * r * C) := by
      refine (log_le_sub_one_of_pos pos).trans ((sub_le_sub bound (le_refl (1 : ℝ))).trans ?_)
      calc
        _ ≤ 1 + k ^ 2 / 2 * (r ^ 2 / L) + 6 * (2 * r / d) ^ 3 * C - 1 := by
          gcongr
        _ = _ := by ring
    dsimp [F, meanEnergy, a, D]
    rw [hx]
    linarith [mul_le_mul_of_nonneg_left est (div_pos hl hk).le]
  have hlevel := paths_bound F hc.continuous S v hv r a hr (hr'.trans_le hn) hb
  refine ⟨h0, r, a, hr, ha, hb, hr'.trans_le hn, hneg.le, hlevel, ?_⟩
  intro w u hw hf hg
  have eq := tendsto_nhds_unique ((hc.continuous.tendsto u).comp hw) hf
  refine ⟨?_, eq, tendsto_nhds_unique (((hc.continuous_fderiv one_ne_zero).tendsto u).comp hw) hg⟩
  intro hu
  rw [hu, h0] at eq
  exact (ha.trans_le hlevel).ne eq
