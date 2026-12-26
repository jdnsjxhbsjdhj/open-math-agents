import OMAStatements.S_mo_283299
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_283299 Complex

noncomputable def W (v : ℝ × ℝ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := pd v u p / u p

lemma pd_cd (v : ℝ × ℝ) {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (pd v u) := by
  unfold pd
  exact (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma W_cd (v : ℝ × ℝ) {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 2 u) (h0 : ∀ p, u p ≠ 0) :
    ContDiff ℝ 1 (W v u) := by
  have h1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have e : W v u = fun p => pd v u p * (u p)⁻¹ := by
    funext p
    exact div_eq_mul_inv _ _
  rw [e]
  exact (pd_cd v hu).mul (h1.inv h0)

lemma pd_symm (v w : ℝ × ℝ) {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 2 u) (p : ℝ × ℝ) :
    pd v (pd w u) p = pd w (pd v u) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) p :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) p
  have key : ∀ a b : ℝ × ℝ, pd a (pd b u) p = fderiv ℝ (fderiv ℝ u) p a b := by
    intro a b
    unfold pd
    rw [fderiv_clm_apply hd (differentiableAt_const b)]
    simp
  rw [key, key]
  exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)) v w

lemma pd_mul (v : ℝ × ℝ) {f g : ℝ × ℝ → ℂ} (p : ℝ × ℝ) (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) :
    pd v (fun q => f q * g q) p = pd v f p * g p + f p * pd v g p := by
  unfold pd
  rw [fderiv_fun_mul hf hg]
  simp
  ring

lemma W_symm (v w : ℝ × ℝ) {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 2 u) (h0 : ∀ p, u p ≠ 0)
    (p : ℝ × ℝ) : pd v (W w u) p = pd w (W v u) p := by
  have key : ∀ a b : ℝ × ℝ, pd a (pd b u) p = pd a (W b u) p * u p + W b u p * (W a u p * u p) := by
    intro a b
    have e : pd b u = fun q => W b u q * u q := by
      funext q
      unfold W
      field_simp [h0 q]
    have e2 : W a u p * u p = pd a u p := by
      unfold W
      field_simp [h0 p]
    rw [e2]
    conv_lhs => rw [e]
    exact pd_mul a p ((W_cd b hu h0).differentiable (by norm_num) p)
      (hu.differentiable (by norm_num) p)
  have h := pd_symm v w hu p
  rw [key, key] at h
  apply mul_right_cancel₀ (h0 p)
  linear_combination h

lemma pd_re (v : ℝ × ℝ) {f : ℝ × ℝ → ℂ} (p : ℝ × ℝ) (hf : DifferentiableAt ℝ f p) :
    pd v (fun q => (f q).re) p = (pd v f p).re := by
  unfold pd
  have := (reCLM.hasFDerivAt.comp p hf.hasFDerivAt).fderiv
  have e : (fun q => (f q).re) = (reCLM ∘ f) := rfl
  rw [e, this]; rfl

lemma pd_im (v : ℝ × ℝ) {f : ℝ × ℝ → ℂ} (p : ℝ × ℝ) (hf : DifferentiableAt ℝ f p) :
    pd v (fun q => (f q).im) p = (pd v f p).im := by
  unfold pd
  have := (imCLM.hasFDerivAt.comp p hf.hasFDerivAt).fderiv
  have e : (fun q => (f q).im) = (imCLM ∘ f) := rfl
  rw [e, this]; rfl

lemma curv {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 2 u) (h0 : ∀ p, u p ≠ 0) {A1 A2 : ℝ × ℝ → ℝ}
    (h1 : ∀ p, A1 p = (W (1, 0) u p).im + (W (0, 1) u p).re)
    (h2 : ∀ p, A2 p = (W (0, 1) u p).im - (W (1, 0) u p).re) (p : ℝ × ℝ) :
    curvature A1 A2 p = -((pd (1, 0) (W (1, 0) u) p).re + (pd (0, 1) (W (0, 1) u) p).re) := by
  have d1 := (W_cd (1, 0) hu h0).differentiable (by norm_num) p
  have d2 := (W_cd (0, 1) hu h0).differentiable (by norm_num) p
  have r1 : DifferentiableAt ℝ (fun q => (W (1, 0) u q).re) p := reCLM.differentiableAt.comp p d1
  have r2 : DifferentiableAt ℝ (fun q => (W (0, 1) u q).re) p := reCLM.differentiableAt.comp p d2
  have i1 : DifferentiableAt ℝ (fun q => (W (1, 0) u q).im) p := imCLM.differentiableAt.comp p d1
  have i2 : DifferentiableAt ℝ (fun q => (W (0, 1) u q).im) p := imCLM.differentiableAt.comp p d2
  have a1 : pd (0, 1) A1 p = (pd (0, 1) (W (1, 0) u) p).im + (pd (0, 1) (W (0, 1) u) p).re := by
    rw [← pd_im _ p d1, ← pd_re _ p d2, funext h1]
    unfold pd
    rw [fderiv_fun_add i1 r2]; rfl
  have a2 : pd (1, 0) A2 p = (pd (1, 0) (W (0, 1) u) p).im - (pd (1, 0) (W (1, 0) u) p).re := by
    rw [← pd_im _ p d2, ← pd_re _ p d1, funext h2]
    unfold pd
    rw [fderiv_fun_sub i2 r1]; rfl
  unfold curvature
  rw [a1, a2, W_symm (0, 1) (1, 0) hu h0 p]
  ring

lemma line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E} (p v : ℝ × ℝ)
    (t : ℝ) (hf : DifferentiableAt ℝ f (p + t • v)) :
    HasDerivAt (fun s : ℝ => f (p + s • v)) (pd v f (p + t • v)) t := by
  have h : HasDerivAt (fun s : ℝ => p + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add p
  exact hf.hasFDerivAt.comp_hasDerivAt t h

lemma logd {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) (h0 : g t ≠ 0) :
    HasDerivAt (fun s => Real.log ‖g s‖) (g' / g t).re t := by
  have hr : HasDerivAt (fun s => (g s).re) g'.re t := reCLM.hasFDerivAt.comp_hasDerivAt t hg
  have hi : HasDerivAt (fun s => (g s).im) g'.im t := imCLM.hasFDerivAt.comp_hasDerivAt t hg
  have hn : normSq (g t) ≠ 0 := by simpa using h0
  have e : (fun s => Real.log ‖g s‖) =
      fun s => (1 / 2) * Real.log ((g s).re * (g s).re + (g s).im * (g s).im) := by
    funext s
    rw [← normSq_apply, normSq_eq_norm_sq, Real.log_pow]
    push_cast; ring
  rw [e]
  have hn' := hn
  rw [normSq_apply] at hn'
  refine ((((hr.fun_mul hr).fun_add (hi.fun_mul hi)).log hn').const_mul (1 / 2)).congr_deriv ?_
  rw [div_re, normSq_apply]
  field_simp
  ring

lemma snd_max {g h : ℝ → ℝ} {c : ℝ} (hg : ∀ t, HasDerivAt g (h t) t) (hh : HasDerivAt h c 0)
    (hm : ∀ t, g t ≤ g 0) : c ≤ 0 := by
  by_contra hc
  push Not at hc
  have e : deriv g = h := funext fun t => (hg t).deriv
  have hM : IsLocalMax g 0 := Filter.Eventually.of_forall hm
  have hmin : IsLocalMin g 0 := isLocalMin_of_deriv_deriv_pos (by rw [e, hh.deriv]; exact hc)
    hM.deriv_eq_zero (hg 0).continuousAt
  have hcst : g =ᶠ[nhds 0] fun _ => g 0 := by
    filter_upwards [hmin] with t ht using le_antisymm (hm t) ht
  have h2 : deriv (deriv g) 0 = 0 := by
    rw [hcst.deriv.deriv_eq]; simp
  rw [e, hh.deriv] at h2
  linarith

lemma snd_min {g h : ℝ → ℝ} {c : ℝ} (hg : ∀ t, HasDerivAt g (h t) t) (hh : HasDerivAt h c 0)
    (hm : ∀ t, g 0 ≤ g t) : 0 ≤ c := by
  have := snd_max (g := fun t => - g t) (h := fun t => - h t) (c := -c)
    (fun t => (hg t).neg) hh.neg (fun t => neg_le_neg (hm t))
  linarith

lemma lines {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 2 u) (h0 : ∀ p, u p ≠ 0) (p v : ℝ × ℝ) :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.log ‖u (p + s • v)‖) (W v u (p + t • v)).re t) ∧
    HasDerivAt (fun s : ℝ => (W v u (p + s • v)).re) (pd v (W v u) p).re 0 := by
  constructor
  · intro t
    exact logd (line p v t (hu.differentiable (by norm_num) _)) (h0 _)
  · have := line p v 0 ((W_cd v hu h0).differentiable (by norm_num) _)
    have h2 : HasDerivAt (fun s : ℝ => (W v u (p + s • v)).re)
      (pd v (W v u) (p + (0 : ℝ) • v)).re 0 := reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) this
    rwa [zero_smul, add_zero] at h2

lemma forward {Λ : AddSubgroup (ℝ × ℝ)}
    (hK : ∃ K : Set (ℝ × ℝ), IsCompact K ∧ ∀ p, ∃ l ∈ Λ, p + l ∈ K) {τ : ℝ}
    {A1 A2 : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hper : ∀ l ∈ Λ, ∀ p, ‖u (p + l)‖ = ‖u p‖) (h : IsLogVortex τ A1 A2 u) :
    ∀ p, ‖u p‖ = Real.exp τ ∧ pd (1, 0) u p = I * A1 p * u p ∧ pd (0, 1) u p = I * A2 p * u p := by
  obtain ⟨h0, hd, hc⟩ := h
  obtain ⟨K, hK, hKp⟩ := hK
  have hW : ∀ p, (W (1, 0) u p - I * A1 p) + I * (W (0, 1) u p - I * A2 p) = 0 := by
    intro p
    have h3 := h0 p
    have := hd p
    unfold W
    field_simp
    linear_combination this
  have h1 : ∀ p, A1 p = (W (1, 0) u p).im + (W (0, 1) u p).re := by
    intro p
    have := congrArg Complex.im (hW p)
    simp at this
    linarith
  have h2 : ∀ p, A2 p = (W (0, 1) u p).im - (W (1, 0) u p).re := by
    intro p
    have := congrArg Complex.re (hW p)
    simp at this
    linarith
  have hcont : Continuous fun p => Real.log ‖u p‖ :=
    hu.continuous.norm.log fun p => norm_ne_zero_iff.2 (h0 p)
  have hne : K.Nonempty := by
    obtain ⟨l, _, hl⟩ := hKp 0
    exact ⟨_, hl⟩
  have hlog : ∀ p, Real.log ‖u p‖ = τ := by
    intro p
    apply le_antisymm
    · obtain ⟨q, _, hq⟩ := hK.exists_isMaxOn hne hcont.continuousOn
      have hq' : ∀ r, Real.log ‖u r‖ ≤ Real.log ‖u q‖ := by
        intro r
        obtain ⟨l, hl, hr⟩ := hKp r
        rw [← hper l hl r]
        exact hq hr
      have c : ∀ v, (pd v (W v u) q).re ≤ 0 := fun v =>
        snd_max (lines hu h0 q v).1 (lines hu h0 q v).2
          (fun t => by simpa only [zero_smul, add_zero] using hq' (q + t • v))
      have := hc q
      rw [curv hu h0 h1 h2 q] at this
      linarith [hq' p, c (1, 0), c (0, 1)]
    · obtain ⟨q, _, hq⟩ := hK.exists_isMinOn hne hcont.continuousOn
      have hq' : ∀ r, Real.log ‖u q‖ ≤ Real.log ‖u r‖ := by
        intro r
        obtain ⟨l, hl, hr⟩ := hKp r
        rw [← hper l hl r]
        exact hq hr
      have c : ∀ v, 0 ≤ (pd v (W v u) q).re := fun v =>
        snd_min (lines hu h0 q v).1 (lines hu h0 q v).2
          (fun t => by simpa only [zero_smul, add_zero] using hq' (q + t • v))
      have := hc q
      rw [curv hu h0 h1 h2 q] at this
      linarith [hq' p, c (1, 0), c (0, 1)]
  have hre : ∀ v p, (W v u p).re = 0 := by
    intro v p
    have h3 := (lines hu h0 p v).1 0
    simp only [hlog, zero_smul, add_zero] at h3
    exact h3.unique (hasDerivAt_const (0 : ℝ) τ)
  intro p
  have e : ∀ v, pd v u p = W v u p * u p := by
    intro v
    unfold W
    field_simp [h0 p]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hlog p, Real.exp_log (norm_pos_iff.2 (h0 p))]
  · rw [e]
    congr 1
    apply Complex.ext <;> simp [h1, hre]
  · rw [e]
    congr 1
    apply Complex.ext <;> simp [h2, hre]

lemma backward {τ : ℝ} {A1 A2 : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (h : ∀ p, ‖u p‖ = Real.exp τ ∧ pd (1, 0) u p = I * A1 p * u p ∧
      pd (0, 1) u p = I * A2 p * u p) : IsLogVortex τ A1 A2 u := by
  have h0 : ∀ p, u p ≠ 0 := fun p => norm_ne_zero_iff.1 (by rw [(h p).1]; positivity)
  have w1 : ∀ p, W (1, 0) u p = I * A1 p := fun p => by
    unfold W; rw [(h p).2.1, mul_div_cancel_right₀ _ (h0 p)]
  have w2 : ∀ p, W (0, 1) u p = I * A2 p := fun p => by
    unfold W; rw [(h p).2.2, mul_div_cancel_right₀ _ (h0 p)]
  refine ⟨h0, fun p => by rw [(h p).2.1, (h p).2.2]; ring, fun p => ?_⟩
  rw [curv hu h0 (by simp [w1, w2]) (by simp [w1, w2]) p, (h p).1, Real.log_exp,
    ← pd_re _ p ((W_cd (1, 0) hu h0).differentiable (by norm_num) p),
    ← pd_re _ p ((W_cd (0, 1) hu h0).differentiable (by norm_num) p)]
  simp [w1, w2, pd]

end OMA_Helpers

open OMA.S_mo_283299 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_283299.main := by
  intro Λ hK τ
  refine ⟨fun A1 A2 u _ _ hu hper => ⟨⟨forward hK hu hper, backward hu⟩, fun h p => ?_⟩, ?_⟩
  · have h1 := (forward hK hu hper h p).1
    have h2 := h.2.2 p
    rw [h1, Real.log_exp] at h2
    linarith
  · apply backward contDiff_const
    intro p
    refine ⟨?_, ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos τ)]
    · simp [pd]
    · simp [pd]
