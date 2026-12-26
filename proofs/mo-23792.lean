import OMAStatements.S_mo_23792
import Mathlib

open OMA.S_mo_23792

private lemma hasDerivAt_conj_of_hasDerivAt {u : ℝ → ℂ} {d : ℂ} {x : ℝ}
    (hu : HasDerivAt u d x) : HasDerivAt (fun t => starRingEnd ℂ (u t)) (starRingEnd ℂ d) x := by
  exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hu)

private lemma wronsk_const {q : ℝ → ℝ} {k : ℝ} {u v : ℝ → ℂ}
    (hu : isSchrSol q k u) (hv : isSchrSol q k v) (x y : ℝ) :
    wronsk u v x = wronsk u v y := by
  obtain ⟨hdu, hddu, heu⟩ := hu
  obtain ⟨hdv, hddv, hev⟩ := hv
  have hderiv : ∀ t : ℝ, HasDerivAt (wronsk u v) 0 t := by
    intro t
    have h1 := (hdu t).hasDerivAt.mul (hddv t).hasDerivAt
    have h2 := (hddu t).hasDerivAt.mul (hdv t).hasDerivAt
    have hsub := h1.sub h2
    have hval : deriv u t * deriv v t + u t * deriv (deriv v) t -
        (deriv (deriv u) t * v t + deriv u t * deriv v t) = 0 := by
      have eu : deriv (deriv u) t = ((q t : ℂ) - (k : ℂ) ^ 2) * u t := by
        linear_combination -(heu t)
      have ev : deriv (deriv v) t = ((q t : ℂ) - (k : ℂ) ^ 2) * v t := by
        linear_combination -(hev t)
      rw [eu, ev]; ring
    rw [hval] at hsub
    exact hsub
  exact is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
    (fun t => (hderiv t).deriv) x y

theorem OMA.solution : type_of% @OMA.S_mo_23792.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Wronskian constancy
    intro q k u v hu hv x y
    exact wronsk_const hu hv x y
  · -- (2) Conjugation symmetry & purely imaginary self-Wronskian
    intro q k u hu
    obtain ⟨hdu, hddu, heu⟩ := hu
    have hconj_d : ∀ t : ℝ, deriv (fun s => starRingEnd ℂ (u s)) t =
        starRingEnd ℂ (deriv u t) := fun t =>
      (hasDerivAt_conj_of_hasDerivAt (hdu t).hasDerivAt).deriv
    have hconj_dd : ∀ t : ℝ, deriv (deriv (fun s => starRingEnd ℂ (u s))) t =
        starRingEnd ℂ (deriv (deriv u) t) := fun t => by
      have hfun : deriv (fun s => starRingEnd ℂ (u s)) = fun s => starRingEnd ℂ (deriv u s) :=
        funext hconj_d
      rw [hfun]
      exact (hasDerivAt_conj_of_hasDerivAt (hddu t).hasDerivAt).deriv
    have hcu : isSchrSol q k (fun s => starRingEnd ℂ (u s)) := by
      refine ⟨fun t => (hasDerivAt_conj_of_hasDerivAt (hdu t).hasDerivAt).differentiableAt,
        fun t => ?_, fun t => ?_⟩
      · have hfun : deriv (fun s => starRingEnd ℂ (u s)) = fun s => starRingEnd ℂ (deriv u s) :=
          funext hconj_d
        rw [hfun]
        exact (hasDerivAt_conj_of_hasDerivAt (hddu t).hasDerivAt).differentiableAt
      · rw [hconj_dd t]
        have := congrArg (starRingEnd ℂ) (heu t)
        simpa [map_add, map_neg, map_mul, map_pow, Complex.conj_ofReal] using this
    refine ⟨hcu, fun x y => wronsk_const ⟨hdu, hddu, heu⟩ hcu x y, fun x => ?_⟩
    unfold wronsk
    rw [hconj_d x]
    simp only [Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · -- (3) Scattering unitarity |a|^2 - |b|^2 = 1 and |R|^2 + |T|^2 = 1
    intro k fp fm a b hk hdp hdm hWp hWm hrel
    have hcf : ∀ t : ℝ, HasDerivAt (fun s => starRingEnd ℂ (fm s))
        (starRingEnd ℂ (deriv fm t)) t := fun t =>
      hasDerivAt_conj_of_hasDerivAt (hdm t).hasDerivAt
    have hdp_eq : deriv fp 0 = a * starRingEnd ℂ (deriv fm 0) + b * deriv fm 0 := by
      have hfun : fp = fun s => a * starRingEnd ℂ (fm s) + b * fm s := funext hrel
      rw [hfun]
      exact (((hcf 0).const_mul a).add ((hdm 0).hasDerivAt.const_mul b)).deriv
    have hcd_eq : deriv (fun s => starRingEnd ℂ (fp s)) 0 = starRingEnd ℂ (deriv fp 0) :=
      (hasDerivAt_conj_of_hasDerivAt (hdp 0).hasDerivAt).deriv
    have hcdm_eq : deriv (fun s => starRingEnd ℂ (fm s)) 0 = starRingEnd ℂ (deriv fm 0) :=
      (hcf 0).deriv
    have hWcalc : wronsk fp (fun t => starRingEnd ℂ (fp t)) 0 =
        (starRingEnd ℂ b * b - starRingEnd ℂ a * a) *
        wronsk fm (fun t => starRingEnd ℂ (fm t)) 0 := by
      unfold wronsk
      simp only [hcd_eq, hcdm_eq, hrel 0, hdp_eq, map_add, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    have hnorm : ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [hWp, hWm] at hWcalc
      have h2ik : (2 : ℂ) * Complex.I * (k : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) ?_
        exact Complex.ofReal_ne_zero.mpr hk
      have haa : starRingEnd ℂ a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hbb : starRingEnd ℂ b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [haa, hbb] at hWcalc
      have hfac : ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) * (2 * Complex.I * (k : ℂ)) =
          1 * (2 * Complex.I * (k : ℂ)) := by
        rw [Complex.ofReal_sub]
        linear_combination hWcalc
      exact mul_right_cancel₀ h2ik hfac
    have hdiff : ‖a‖ ^ 2 - ‖b‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hnorm)
    have ha_pos : 0 < ‖a‖ ^ 2 := by linarith [sq_nonneg ‖b‖]
    have ha_ne : a ≠ 0 := by
      intro h0; rw [h0, norm_zero] at ha_pos; norm_num at ha_pos
    have ha_npos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
    have hunit : ‖b / a‖ ^ 2 + ‖(1 : ℂ) / a‖ ^ 2 = 1 := by
      rw [norm_div, norm_div, norm_one, div_pow, div_pow]
      field_simp [ha_npos.ne']
      linarith
    have hRle : ‖b / a‖ ≤ 1 := by
      have hsq : ‖b / a‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖(1 : ℂ) / a‖]
      nlinarith [norm_nonneg (b / a)]
    have hWpm : wronsk fp fm 0 = -2 * Complex.I * (k : ℂ) * a := by
      unfold wronsk at hWm ⊢
      rw [hcdm_eq] at hWm
      rw [hrel 0, hdp_eq]
      linear_combination -a * hWm
    exact ⟨hdiff, ha_ne, hunit, hRle, hWpm⟩
  · -- (4) Free-potential Jost functions
    intro k
    dsimp only
    have hd_exp : ∀ (c : ℂ) (x : ℝ),
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
      intro c x
      have hlin : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      simpa [mul_comm] using hlin.cexp
    have hsol : ∀ c : ℂ, c ^ 2 = -(k : ℂ) ^ 2 →
        isSchrSol (fun _ => 0) k (fun t : ℝ => Complex.exp (c * (t : ℂ))) := by
      intro c hc
      have hderiv : deriv (fun t : ℝ => Complex.exp (c * (t : ℂ))) =
          fun t : ℝ => c * Complex.exp (c * (t : ℂ)) := funext fun t => (hd_exp c t).deriv
      refine ⟨fun t => (hd_exp c t).differentiableAt, fun t => ?_, fun t => ?_⟩
      · rw [hderiv]; exact ((hd_exp c t).const_mul c).differentiableAt
      · rw [hderiv, ((hd_exp c t).const_mul c).deriv]
        have : - (c * (c * Complex.exp (c * (t : ℂ)))) = -(c ^ 2) * Complex.exp (c * (t : ℂ)) := by
          ring
        simp only [Complex.ofReal_zero, zero_mul, add_zero, this, hc, neg_neg]
    refine ⟨hsol (Complex.I * (k : ℂ)) (by rw [mul_pow, Complex.I_sq]; ring),
            hsol (-Complex.I * (k : ℂ)) (by rw [mul_pow, neg_sq, Complex.I_sq]; ring),
            fun x => ?_⟩
    unfold wronsk
    rw [(hd_exp (Complex.I * (k : ℂ)) x).deriv, (hd_exp (-Complex.I * (k : ℂ)) x).deriv]
    have hprod : Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    linear_combination -2 * Complex.I * (k : ℂ) * hprod
