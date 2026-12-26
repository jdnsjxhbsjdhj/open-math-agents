import OMAStatements.S_mo_403106
import Mathlib

namespace OMA_H_S
open Real

noncomputable def g (t : ℝ) : ℝ := t / cosh t
noncomputable def f (t : ℝ) : ℝ := t / (cosh t)^2 + tanh t
noncomputable def p (t : ℝ) : ℝ := 2 * t - 1 - exp (-2 * t)

lemma dr (c : ℝ) (hc : c ≠ 0) : deriv (fun w => c * cosh (w / c)) = fun w => sinh (w / c) := by
  funext w
  rw [(((hasDerivAt_id' w).div_const c).cosh.const_mul c).deriv]
  field_simp

lemma dg (t : ℝ) : HasDerivAt g ((cosh t - t * sinh t) / cosh t ^ 2) t :=
  ((hasDerivAt_id' t).div (hasDerivAt_cosh t) (cosh_pos t).ne').congr_deriv (by ring)

-- k(t) = cosh t - t sinh t has k' = -t cosh t < 0 on (0, ∞)
lemma ka {a b : ℝ} (h0 : 0 ≤ a) (h : a < b) : cosh b - b * sinh b < cosh a - a * sinh a :=
  strictAntiOn_of_deriv_neg (f := fun t => cosh t - t * sinh t) (convex_Ici 0) (by fun_prop) (fun t ht => by
    rw [interior_Ici] at ht
    rw [((hasDerivAt_cosh t).fun_sub ((hasDerivAt_id' t).fun_mul (hasDerivAt_sinh t))).deriv]
    linarith [mul_pos ht (cosh_pos t)]) h0 (h0.trans h.le) h

lemma pm : StrictMono p := fun a b h => by
  unfold p
  linarith [exp_lt_exp.2 (by linarith : -2 * b < -2 * a)]

-- f t - 1 has the sign of the increasing function p
lemma fe (t : ℝ) : f t = 1 + p t / (2 * cosh t ^ 2) := by
  unfold f p
  rw [tanh_eq_sinh_div_cosh, cosh_eq, sinh_eq, show -2 * t = -t + -t by ring, exp_add, exp_neg]
  field_simp
  ring

end OMA_H_S

open OMA_H_S Real in
theorem OMA.solution : type_of% @OMA.S_mo_403106.main := by
  intro g' f' catArea
  have area : ∀ c h, 0 < c → catArea c h = 2 * π * (c * cosh (h / c)) ^ 2 * f (h / c) := by
    intro c h hc
    have h1 := fun z => (hasDerivAt_id' z).div_const c
    simp only [catArea, dr c hc.ne', ← cosh_sq', sqrt_sq (cosh_pos _).le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => (((hasDerivAt_id' z).add
      (((h1 z).sinh.mul (h1 z).cosh).const_mul c)).const_mul (π * c)).congr_deriv ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · simp only [f, neg_div, sinh_neg, cosh_neg, tanh_eq_sinh_div_cosh, Pi.add_apply, Pi.mul_apply]
      field_simp
      ring
    · field_simp
      rw [sinh_sq]
      ring
  refine ⟨fun c hc z => ?_, fun c h hc _ => area c h hc, ?_⟩
  · simp only [dr c hc, ((hasDerivAt_id' z).div_const c).sinh.deriv, ← cosh_sq']
    field_simp
  obtain ⟨tm, ⟨htm, -⟩, htm0⟩ : ∃ tm ∈ Set.Ioo (1:ℝ) 2, cosh tm - tm * sinh tm = 0 :=
    intermediate_value_Ioo' one_le_two (by fun_prop)
      ⟨by rw [cosh_eq, sinh_eq]; linarith [add_one_le_exp (2:ℝ), exp_lt_one_iff.2 (neg_lt_zero.2 two_pos)],
        by simp [exp_pos]⟩
  obtain ⟨t0, ⟨ht0, ht1⟩, ht0p⟩ : ∃ t0 ∈ Set.Ioo (0:ℝ) 1, p t0 = 0 :=
    intermediate_value_Ioo zero_le_one (by unfold p; fun_prop) ⟨by norm_num [p], by norm_num [p]⟩
  have gc : Continuous g := continuous_iff_continuousAt.2 fun t => (dg t).continuousAt
  have gm : StrictMonoOn g (Set.Icc 0 tm) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) gc.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      exact (dg t).deriv ▸ div_pos (htm0 ▸ ka ht.1.le ht.2) (by positivity)
  have gmax : ∀ t, 0 < t → t ≠ tm → g t < g tm := fun t ht hne => hne.lt_or_gt.elim
    (fun h => gm ⟨ht.le, h.le⟩ ⟨by linarith, le_rfl⟩ h) fun h =>
    strictAntiOn_of_deriv_neg (convex_Ici tm) gc.continuousOn (fun t ht => by
      rw [interior_Ici] at ht
      exact (dg t).deriv ▸ div_neg_of_neg_of_pos (htm0 ▸ ka (by linarith) ht) (by positivity))
      Set.self_mem_Ici h.le h
  have F1 : ∀ u, t0 < u → 1 < f u := fun u h =>
    fe u ▸ lt_add_of_pos_right _ (div_pos (ht0p ▸ pm h) (by positivity))
  have F2 : ∀ u, u < t0 → f u < 1 := fun u h =>
    fe u ▸ add_lt_of_neg_right _ (div_neg_of_neg_of_pos (ht0p ▸ pm h) (by positivity))
  have ht0f : f t0 = 1 := by rw [fe, ht0p, zero_div, add_zero]
  refine ⟨tm, t0, htm, by rw [tanh_eq_sinh_div_cosh]; field_simp; linarith, gmax, ht0, by linarith,
    ht0f, fun t _ h => le_antisymm (not_lt.1 fun a => (F1 t a).ne' h)
    (not_lt.1 fun a => (F2 t a).ne h), ?_⟩
  intro R hR h0 c0
  have h0pos : 0 < h0 := mul_pos hR (div_pos ht0 (cosh_pos _))
  have hdiv : ∀ u, R * g u / (R / cosh u) = u := fun u => by unfold g; field_simp
  have span : ∀ u, R / cosh u * cosh (R * g u / (R / cosh u)) = R := fun u => by
    rw [hdiv]; field_simp
  have A : ∀ c h, 0 < c → c * cosh (h / c) = R → catArea c h = 2 * π * R ^ 2 * f (h / c) :=
    fun c h hc e => e ▸ area c h hc
  have G : ∀ c h, 0 < c → c * cosh (h / c) = R → R * g (h / c) = h := fun c h hc e => by
    rw [← e, g]; field_simp
  have P : 0 < 2 * π * R ^ 2 := by positivity
  -- a spanning catenoid with h ≥ h₀ and h / c ≠ t₀ has h / c > t₀, hence area > 2πR²
  have big : ∀ c h, 0 < c → c * cosh (h / c) = R → h0 ≤ h → h / c ≠ t0 →
      2 * π * R ^ 2 < catArea c h := fun c h hc e hh hne => by
    rw [A c h hc e]
    refine lt_mul_of_one_lt_right P (F1 _ ((not_lt.1 fun hl => ?_).lt_of_ne hne.symm))
    exact not_lt.2 hh (G c h hc e ▸ mul_lt_mul_of_pos_left
      (gm ⟨(div_pos (by linarith) hc).le, by linarith⟩ ⟨ht0.le, by linarith⟩ hl) hR)
  refine ⟨h0pos, div_pos hR (cosh_pos _), span t0,
    (A _ _ (div_pos hR (cosh_pos _)) (span t0)).trans (by rw [hdiv, ht0f, mul_one]),
    fun c hc hne e => big c h0 hc e le_rfl fun h => hne (eq_div_of_mul_eq (cosh_pos _).ne' (h ▸ e)),
    fun h hh hlt => ?_, fun h hlt _ c hc e => big c h hc e hlt.le fun hx =>
    hlt.ne' (hx ▸ G c h hc e).symm, fun h hlt ⟨c, hc, e⟩ => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo ht0.le (continuous_const.mul gc).continuousOn
      ⟨by simp [g, hh], hlt⟩
    exact ⟨R / cosh u, by positivity, span u, (A _ _ (by positivity) (span u)).trans_lt
      (by rw [hdiv]; exact mul_lt_of_lt_one_right P (F2 u hu.2))⟩
  · have hu : 0 < h / c := div_pos ((mul_pos hR (div_pos (by linarith) (cosh_pos tm))).trans hlt) hc
    rcases eq_or_ne (h / c) tm with hx | hx
    · exact hlt.ne (hx ▸ G c h hc e)
    · exact lt_asymm hlt (G c h hc e ▸ mul_lt_mul_of_pos_left (gmax _ hu hx) hR)
