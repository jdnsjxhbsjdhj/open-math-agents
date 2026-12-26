import OMAStatements.S_mo_461615
import Mathlib

namespace OMA_Helpers
open MeasureTheory Complex OMA.S_mo_461615

lemma integ (ω : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun s : ℝ => (f s : ℂ) * Complex.exp (I * ω * s)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · fun_prop
  · have h : HasCompactSupport (fun s : ℝ => (f s : ℂ)) :=
      hc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
    exact h.mul_right

lemma conj_hat (ω : ℝ) (f : ℝ → ℝ) : starRingEnd ℂ (hat ω f) = hat (-ω) f := by
  unfold hat
  rw [← integral_conj]
  congr 1
  funext s
  simp [← Complex.exp_conj]

lemma fact (ω : ℝ) (a b : ℂ) (f g : ℝ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    (∫ s : ℝ, ∫ t : ℝ, (f s : ℂ) * (g t : ℂ) *
      (a * Complex.exp (-(I * ω * (s - t))) + b * Complex.exp (I * ω * (s - t))))
    = a * (hat (-ω) f * hat ω g) + b * (hat ω f * hat (-ω) g) := by
  have h1 : ∀ s : ℝ, (∫ t : ℝ, (f s : ℂ) * (g t : ℂ) *
      (a * Complex.exp (-(I * ω * (s - t))) + b * Complex.exp (I * ω * (s - t))))
      = (a * hat ω g) * ((f s : ℂ) * Complex.exp (I * (-ω : ℝ) * s))
        + (b * hat (-ω) g) * ((f s : ℂ) * Complex.exp (I * ω * s)) := by
    intro s
    have h2 : ∀ t : ℝ, (f s : ℂ) * (g t : ℂ) *
      (a * Complex.exp (-(I * ω * (s - t))) + b * Complex.exp (I * ω * (s - t)))
      = (a * ((f s : ℂ) * Complex.exp (I * (-ω : ℝ) * s))) * ((g t : ℂ) * Complex.exp (I * ω * t))
       + (b * ((f s : ℂ) * Complex.exp (I * ω * s))) *
          ((g t : ℂ) * Complex.exp (I * (-ω : ℝ) * t)) := by
      intro t
      have e1 : Complex.exp (-(I * ω * (s - t)))
          = Complex.exp (I * (-ω : ℝ) * s) * Complex.exp (I * ω * t) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have e2 : Complex.exp (I * ω * (s - t))
          = Complex.exp (I * ω * s) * Complex.exp (I * (-ω : ℝ) * t) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [e1, e2]; ring
    simp_rw [h2]
    rw [integral_add ((integ ω g hg hgc).const_mul _) ((integ (-ω) g hg hgc).const_mul _),
      integral_const_mul, integral_const_mul]
    unfold hat
    ring
  simp_rw [h1]
  rw [integral_add ((integ (-ω) f hf hfc).const_mul _) ((integ ω f hf hfc).const_mul _),
      integral_const_mul, integral_const_mul]
  change a * hat ω g * hat (-ω) f + b * hat (-ω) g * hat ω f = _
  ring

lemma W_eq (ω a b : ℝ) (f g : ℝ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    W ω a b f g = a * (hat (-ω) f * hat ω g) + b * (hat ω f * hat (-ω) g) :=
  fact ω a b f g hf hfc hg hgc

lemma eom (ω : ℝ) (h : ℝ → ℝ) (hh : Test h) :
    Continuous (fun t => deriv (deriv h) t + ω ^ 2 * h t) ∧
    HasCompactSupport (fun t => deriv (deriv h) t + ω ^ 2 * h t) ∧
    ∀ c : ℝ, c ^ 2 = ω ^ 2 → hat c (fun t => deriv (deriv h) t + ω ^ 2 * h t) = 0 := by
  obtain ⟨hs, hc⟩ := hh
  have hs1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv h) := (contDiff_infty_iff_deriv.1 hs).2
  have hs2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv (deriv h)) :=
    (contDiff_infty_iff_deriv.1 hs1).2
  have c0 := hs.continuous
  have c1 := hs1.continuous
  have c2 := hs2.continuous
  have k1 : HasCompactSupport (deriv h) := hc.deriv
  have k2 : HasCompactSupport (deriv (deriv h)) := k1.deriv
  have kk : HasCompactSupport (fun t => deriv (deriv h) t + ω ^ 2 * h t) :=
    k2.add (hc.mul_left (f := fun _ => ω ^ 2))
  have cc : Continuous (fun t => deriv (deriv h) t + ω ^ 2 * h t) := by fun_prop
  refine ⟨cc, kk, fun c hcω => ?_⟩
  have hi := (integ c _ c1 k1).sub ((integ c _ c0 hc).const_mul (I * c))
  refine integral_eq_zero_of_hasDerivAt_of_integrable (fun x => ?_) (integ c _ cc kk) hi
  have d0 : HasDerivAt (fun x : ℝ => (h x : ℂ)) ((deriv h x : ℝ) : ℂ) x :=
    ((contDiff_infty_iff_deriv.1 hs).1 x).hasDerivAt.ofReal_comp
  have d1 : HasDerivAt (fun x : ℝ => ((deriv h x : ℝ) : ℂ)) ((deriv (deriv h) x : ℝ) : ℂ) x :=
    ((contDiff_infty_iff_deriv.1 hs1).1 x).hasDerivAt.ofReal_comp
  have de : HasDerivAt (fun x : ℝ => Complex.exp (I * c * x))
      (Complex.exp (I * c * x) * (I * c * 1)) x :=
    ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (I * (c : ℂ))).cexp
  have hcc : (c : ℂ) ^ 2 = (ω : ℂ) ^ 2 := by exact_mod_cast hcω
  refine ((d1.mul de).sub ((d0.mul de).const_mul (I * (c : ℂ)))).congr_deriv ?_
  push_cast
  rw [← hcc]
  linear_combination (-(c : ℂ) ^ 2 * h x * Complex.exp (I * c * x)) * Complex.I_sq

lemma exists_ne (ω : ℝ) (hω : 0 < ω) : ∃ f, Test f ∧ hat ω f ≠ 0 := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / (2 * ω), 1 / ω, by positivity, by
    rw [div_lt_div_iff₀ (by positivity) hω]; linarith⟩
  refine ⟨φ, ⟨φ.contDiff, φ.hasCompactSupport⟩, fun h0 => ?_⟩
  have hre : (hat ω φ).re = ∫ s : ℝ, φ s * Real.cos (ω * s) := by
    have := integral_re (integ ω φ φ.continuous φ.hasCompactSupport)
    unfold hat
    refine Eq.trans this.symm ?_
    congr 1
    funext s
    have : I * (ω : ℂ) * s = ((ω * s : ℝ) : ℂ) * I := by push_cast; ring
    rw [this]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hpos : 0 < ∫ s : ℝ, φ s * Real.cos (ω * s) := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    · have := φ.continuous
      fun_prop
    · exact φ.hasCompactSupport.mul_right
    · intro s
      by_cases hs : |s| < 1 / ω
      · apply mul_nonneg φ.nonneg
        rw [lt_div_iff₀ hω] at hs
        have h2 : |ω * s| < 1 := by rw [abs_mul, abs_of_pos hω]; linarith
        have h3 := abs_lt.1 h2
        have := Real.pi_gt_three
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      · have : φ s = 0 := φ.zero_of_le_dist (by
          rw [Real.dist_eq, sub_zero]; exact not_lt.1 hs)
        simp [this]
    · have : φ 0 = 1 := φ.one_of_mem_closedBall (by
        simp only [Metric.mem_closedBall, dist_self]; exact φ.rIn_pos.le)
      simp [this]
  rw [← hre, h0] at hpos
  simp at hpos

end OMA_Helpers

open MeasureTheory Complex OMA.S_mo_461615 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_461615.main := by
  intro ω hω
  have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have pos : ∀ a b : ℝ, ∀ f, Test f →
      W ω a b f f = (((a + b) * Complex.normSq (hat ω f) : ℝ) : ℂ) := by
    intro a b f hf
    rw [W_eq ω a b f f hf.1.continuous hf.2 hf.1.continuous hf.2, ← conj_hat]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self]
    ring
  refine ⟨?_, ?_, fun a b _ _ f hf => pos a b f hf, ?_, ?_⟩
  · intro a b f g hf hg
    rw [conj_hat, conj_hat]
    exact W_eq ω a b f g hf.1.continuous hf.2 hg.1.continuous hg.2
  · intro b f g hf hg
    rw [W_eq ω _ b f g hf.1.continuous hf.2 hg.1.continuous hg.2,
      W_eq ω _ b g f hg.1.continuous hg.2 hf.1.continuous hf.2]
    have key := fact ω (1 / (2 * I * ω)) (-(1 / (2 * I * ω))) f g
      hf.1.continuous hf.2 hg.1.continuous hg.2
    have e : ∀ s t : ℝ, ((f s * g t * (Real.sin (ω * (t - s)) / ω) : ℝ) : ℂ)
        = (f s : ℂ) * (g t : ℂ) * (1 / (2 * I * ω) * Complex.exp (-(I * ω * (s - t)))
          + -(1 / (2 * I * ω)) * Complex.exp (I * ω * (s - t))) := by
      intro s t
      push_cast
      rw [Complex.sin]
      have e1 : -((ω : ℂ) * (t - s)) * I = I * ω * (s - t) := by ring
      have e2 : ((ω : ℂ) * (t - s)) * I = -(I * ω * (s - t)) := by ring
      rw [e1, e2]
      field_simp
      ring_nf
      simp only [Complex.I_sq]
      ring
    simp_rw [e]
    rw [key]
    push_cast
    field_simp
    ring
  · intro a b f h hf hh
    obtain ⟨c, k, z⟩ := eom ω h hh
    rw [W_eq ω a b f _ hf.1.continuous hf.2 c k, z ω rfl, z (-ω) (by ring)]
    simp
  · obtain ⟨f, hf, hne⟩ := exists_ne ω hω
    refine ⟨f, hf, fun b b' h => ?_⟩
    rw [pos _ _ f hf, pos _ _ f hf] at h
    have h' := mul_right_cancel₀ (Complex.normSq_pos.2 hne).ne' (Complex.ofReal_injective h)
    linarith
