import OMAStatements.S_mo_298716
import Mathlib

namespace OMA_Helpers
open MeasureTheory Filter Real Topology

noncomputable def g (t y : ℝ) : ℝ := ∫ u in (0:ℝ)..y, exp (-u ^ 2 / (2 * t))

lemma g_cont (t : ℝ) : Continuous (fun u : ℝ => exp (-u ^ 2 / (2 * t))) := by fun_prop

lemma g_deriv (t y : ℝ) : HasDerivAt (g t) (exp (-y ^ 2 / (2 * t))) y :=
  intervalIntegral.integral_hasDerivAt_right ((g_cont t).intervalIntegrable _ _)
    ((g_cont t).stronglyMeasurableAtFilter _ _) (g_cont t).continuousAt

lemma g_neg (t y : ℝ) : g t (-y) = - g t y := by
  unfold g
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := y)
    (fun u : ℝ => exp (-u ^ 2 / (2 * t)))
  simp only [neg_sq, neg_zero] at h
  rw [h, intervalIntegral.integral_symm]

lemma g_top (t : ℝ) (ht : 0 < t) : Tendsto (g t) atTop (𝓝 (sqrt (2 * π * t) / 2)) := by
  have hb : 0 < 1 / (2 * t) := by positivity
  have e : (fun u : ℝ => exp (-u ^ 2 / (2 * t))) = fun u => exp (-(1 / (2 * t)) * u ^ 2) := by
    funext u; congr 1; ring
  have h := intervalIntegral_tendsto_integral_Ioi (μ := volume) (0:ℝ)
    (integrable_exp_neg_mul_sq hb).integrableOn tendsto_id
  rw [integral_gaussian_Ioi] at h
  have e2 : π / (1 / (2 * t)) = 2 * π * t := by field_simp
  rw [e2] at h
  unfold g
  simp only [fun u : ℝ => congrFun e u]
  exact h

lemma g_bot (t : ℝ) (ht : 0 < t) : Tendsto (g t) atBot (𝓝 (-(sqrt (2 * π * t) / 2))) := by
  have h := ((g_top t ht).comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun y => ?_
  simp [g_neg]

lemma Z_eq (s s' : ℝ → ℝ) (hs : ∀ x, HasDerivAt s (s' x) x) (t : ℝ)
    (hi : Integrable (fun x => s' x * exp (-(s x) ^ 2 / (2 * t)))) (a b : ℝ)
    (ha : Tendsto (fun x => g t (s x)) atBot (𝓝 a))
    (hb : Tendsto (fun x => g t (s x)) atTop (𝓝 b)) :
    OMA.S_mo_298716.Z s s' t = (b - a) / sqrt (2 * π * t) := by
  unfold OMA.S_mo_298716.Z
  rw [integral_div]
  congr 1
  refine integral_of_hasDerivAt_of_tendsto (f := fun x => g t (s x)) (fun x => ?_) hi ha hb
  have := (g_deriv t (s x)).comp x (hs x)
  rw [mul_comm]
  exact this

lemma nozero (s : ℝ → ℝ) (hc : Continuous s) (c d : ℝ) (hcd : c ≤ d)
    (h : ∀ x, c ≤ x → x ≤ d → s x ≠ 0) : 0 < s c * s d := by
  by_contra hn
  have h0 : (0:ℝ) ∈ Set.uIcc (s c) (s d) := by
    rw [Set.mem_uIcc]
    rcases mul_nonpos_iff.1 (not_lt.1 hn) with h | h
    · exact Or.inr ⟨h.2, h.1⟩
    · exact Or.inl h
  obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc hc.continuousOn h0
  rw [Set.uIcc_of_le hcd] at hx
  exact h x hx.1 hx.2 hx0

lemma near (s : ℝ → ℝ) (m z : ℝ) (h : HasDerivAt s m z) (hz : s z = 0) (hm : m ≠ 0) :
    ∀ᶠ x in 𝓝[≠] z, 0 < (x - z) * (s x * m) := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h).mul_const m
  have h2 := h1.eventually (lt_mem_nhds (mul_self_pos.2 hm))
  filter_upwards [h2, self_mem_nhdsWithin] with x hx hne
  have hne' : x - z ≠ 0 := sub_ne_zero.2 hne
  rw [slope_def_field, hz, sub_zero] at hx
  have : (x - z) * (s x * m) = (x - z) ^ 2 * (s x / (x - z) * m) := by field_simp
  rw [this]
  positivity

lemma sgn_eq {a b : ℝ} (h : 0 < a * b) : (SignType.sign a : ℝ) = SignType.sign b := by
  rcases mul_pos_iff.1 h with h | h
  · rw [sign_pos h.1, sign_pos h.2]
  · rw [sign_neg h.1, sign_neg h.2]

lemma sgn_ne {a b : ℝ} (h : a * b < 0) : (SignType.sign a : ℝ) = - SignType.sign b := by
  rcases mul_neg_iff.1 h with h | h
  · rw [sign_pos h.1, sign_neg h.2]; simp
  · rw [sign_neg h.1, sign_pos h.2]; simp

lemma sgn_eps {e a : ℝ} (he : e = 1 ∨ e = -1) (h : 0 < e * a) : (SignType.sign a : ℝ) = e := by
  rcases he with rfl | rfl
  · rw [sign_pos (by linarith)]; simp
  · rw [sign_neg (by linarith)]; simp

lemma count (s s' : ℝ → ℝ) (hs : ∀ x, HasDerivAt s (s' x) x) (e : ℝ) (he : e = 1 ∨ e = -1)
    (hbot : Tendsto (fun x => e * s x) atBot atTop) (F : Finset ℝ) :
    ∀ b, s b ≠ 0 → (∀ x, x < b → (s x = 0 ↔ x ∈ F)) → (∀ x ∈ F, x < b) →
      (∀ x ∈ F, s' x ≠ 0) →
      ∑ x ∈ F, (SignType.sign (s' x) : ℝ) = ((SignType.sign (s b) : ℝ) - e) / 2 := by
  have hc : Continuous s := continuous_iff_continuousAt.2 fun x => (hs x).continuousAt
  induction F using Finset.induction_on_max with
  | empty =>
    intro b hb hz _ _
    obtain ⟨a, ha, hab⟩ := ((hbot.eventually_gt_atTop 0).and (eventually_lt_atBot b)).exists
    have := nozero s hc a b hab.le fun x _ hx => by
      rcases hx.lt_or_eq with h | rfl
      · simpa using hz x h
      · exact hb
    rw [← sgn_eq this, sgn_eps he ha]
    simp
  | insert z F hF ih =>
    intro b hb hz hlt hne
    have hzF : z ∉ F := fun h => lt_irrefl _ (hF z h)
    have hzb : z < b := hlt z (by simp)
    have hz0 : s z = 0 := (hz z hzb).2 (by simp)
    have hm : s' z ≠ 0 := hne z (by simp)
    have hn := near s (s' z) z (hs z) hz0 hm
    have hl : ∀ᶠ x in 𝓝[<] z, 0 < (x - z) * (s x * s' z) :=
      hn.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
    have hr : ∀ᶠ x in 𝓝[>] z, 0 < (x - z) * (s x * s' z) :=
      hn.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
    have hFe : ∀ᶠ x in 𝓝[<] z, ∀ y ∈ F, y < x :=
      ((Finset.eventually_all F).2 fun y hy => lt_mem_nhds (hF y hy)).filter_mono nhdsWithin_le_nhds
    obtain ⟨c, ⟨hc1, hc2⟩, hcz⟩ := ((hl.and hFe).and self_mem_nhdsWithin).exists
    obtain ⟨d, ⟨hd1, hd2⟩, hdz⟩ := ((hr.and
      ((gt_mem_nhds hzb).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
    have hcz : c < z := hcz
    have hdz : z < d := hdz
    have hc3 : s c * s' z < 0 := by
      by_contra h
      nlinarith [mul_nonneg (sub_nonneg.2 hcz.le) (not_lt.1 h)]
    have hd3 : 0 < s d * s' z := by
      by_contra h
      nlinarith [mul_nonneg (sub_nonneg.2 hdz.le) (neg_nonneg.2 (not_lt.1 h))]
    have hdb := nozero s hc d b hd2.le fun x hx1 hx => by
      rcases hx.lt_or_eq with h | rfl
      · intro h0
        rcases Finset.mem_insert.1 ((hz x h).1 h0) with h' | h'
        · linarith
        · linarith [hF x h']
      · exact hb
    have hI := ih c (fun h => by simp [h] at hc3) (fun x hx => by
      rw [hz x (by linarith), Finset.mem_insert]
      exact ⟨fun h => h.resolve_left (ne_of_lt (hx.trans hcz)), Or.inr⟩) hc2
      (fun x hx => hne x (Finset.mem_insert_of_mem hx))
    rw [Finset.sum_insert hzF, hI, sgn_ne hc3, ← sgn_eq hdb, sgn_eq hd3]
    ring

end OMA_Helpers

open MeasureTheory Filter Real Topology OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_298716.main := by
  intro s s' hs _ t ht hi
  have hK : sqrt (2 * π * t) ≠ 0 := by positivity
  have h1 : Tendsto s atBot atBot → Tendsto s atTop atTop → OMA.S_mo_298716.Z s s' t = 1 := by
    intro ha hb
    rw [Z_eq s s' hs t hi _ _ ((g_bot t ht).comp ha) ((g_top t ht).comp hb)]
    field_simp; ring
  have h2 : Tendsto s atBot atTop → Tendsto s atTop atBot → OMA.S_mo_298716.Z s s' t = -1 := by
    intro ha hb
    rw [Z_eq s s' hs t hi _ _ ((g_top t ht).comp ha) ((g_bot t ht).comp hb)]
    field_simp; ring
  have h3 : Tendsto s atBot atTop → Tendsto s atTop atTop → OMA.S_mo_298716.Z s s' t = 0 := by
    intro ha hb
    rw [Z_eq s s' hs t hi _ _ ((g_top t ht).comp ha) ((g_top t ht).comp hb)]
    simp
  have h4 : Tendsto s atBot atBot → Tendsto s atTop atBot → OMA.S_mo_298716.Z s s' t = 0 := by
    intro ha hb
    rw [Z_eq s s' hs t hi _ _ ((g_bot t ht).comp ha) ((g_bot t ht).comp hb)]
    simp
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro F hF hne em ep hem hep hm hp
  obtain ⟨b, hb, hbF⟩ := ((hp.eventually_gt_atTop 0).and
    ((Finset.eventually_all F).2 fun y _ => eventually_gt_atTop y)).exists
  rw [count s s' hs em hem hm F b (fun h => by simp [h] at hb) (fun x _ => hF x) hbF hne,
    sgn_eps hep hb]
  rcases hem with rfl | rfl <;> rcases hep with rfl | rfl <;>
    simp only [one_mul, neg_one_mul, tendsto_neg_atTop_iff] at hm hp
  · rw [h3 hm hp]; norm_num
  · rw [h2 hm hp]; norm_num
  · rw [h1 hm hp]; norm_num
  · rw [h4 hm hp]; norm_num
