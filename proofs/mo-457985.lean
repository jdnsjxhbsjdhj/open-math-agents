import OMAStatements.S_mo_457985

open OMA.S_mo_457985
open MeasureTheory Set Complex

lemma p457_ae_ne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
  rw [ae_iff]
  simp

lemma p457_abs (h : ℝ → ℂ) (hh : IntegrableOn h (Ioi 0)) :
    Integrable (fun x : ℝ => h |x|) ∧ ∫ x : ℝ, h |x| = 2 * ∫ x in Ioi (0:ℝ), h x := by
  set g : ℝ → ℂ := (Ioi (0:ℝ)).indicator h with hg
  have gi : Integrable g := hh.integrable_indicator measurableSet_Ioi
  have gn : Integrable (fun x => g (-x)) := gi.comp_neg
  have hae : (fun x : ℝ => h |x|) =ᵐ[volume] (fun x => g x + g (-x)) := by
    filter_upwards [p457_ae_ne] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have h1 : x ∉ Ioi (0:ℝ) := fun h' => absurd (mem_Ioi.1 h') (not_lt.2 hlt.le)
      have h2 : -x ∈ Ioi (0:ℝ) := mem_Ioi.2 (neg_pos.2 hlt)
      rw [hg, indicator_of_notMem h1, indicator_of_mem h2, abs_of_neg hlt, zero_add]
    · have h1 : x ∈ Ioi (0:ℝ) := mem_Ioi.2 hgt
      have h2 : -x ∉ Ioi (0:ℝ) := fun h' => absurd (mem_Ioi.1 h') (by linarith)
      rw [hg, indicator_of_mem h1, indicator_of_notMem h2, abs_of_pos hgt, add_zero]
  refine ⟨(gi.add gn).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_add gi gn, integral_neg_eq_self,
    integral_indicator measurableSet_Ioi]
  ring

lemma p457_sign (h : ℝ → ℂ) (hh : IntegrableOn h (Ioi 0)) :
    Integrable (fun x : ℝ => ((Real.sign x : ℝ) : ℂ) * h |x|) ∧
      ∫ x : ℝ, ((Real.sign x : ℝ) : ℂ) * h |x| = 0 := by
  set g : ℝ → ℂ := (Ioi (0:ℝ)).indicator h with hg
  have gi : Integrable g := hh.integrable_indicator measurableSet_Ioi
  have gn : Integrable (fun x => g (-x)) := gi.comp_neg
  have hae : (fun x : ℝ => ((Real.sign x : ℝ) : ℂ) * h |x|) =ᵐ[volume]
      (fun x => g x - g (-x)) := by
    filter_upwards [p457_ae_ne] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have h1 : x ∉ Ioi (0:ℝ) := fun h' => absurd (mem_Ioi.1 h') (not_lt.2 hlt.le)
      have h2 : -x ∈ Ioi (0:ℝ) := mem_Ioi.2 (neg_pos.2 hlt)
      rw [hg, indicator_of_notMem h1, indicator_of_mem h2, abs_of_neg hlt, Real.sign_of_neg hlt]
      push_cast
      ring
    · have h1 : x ∈ Ioi (0:ℝ) := mem_Ioi.2 hgt
      have h2 : -x ∉ Ioi (0:ℝ) := fun h' => absurd (mem_Ioi.1 h') (by linarith)
      rw [hg, indicator_of_mem h1, indicator_of_notMem h2, abs_of_pos hgt, Real.sign_of_pos hgt]
      push_cast
      ring
  refine ⟨(gi.sub gn).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_sub gi gn, integral_neg_eq_self, sub_self]

lemma p457_half_re {z : ℂ} (hz : 0 < z.re) : 0 < (z / 2).re := by
  have e : z / 2 = ((1 / 2 : ℝ) : ℂ) * z := by push_cast; ring
  rw [e, re_ofReal_mul]
  positivity

lemma p457_gauss_conv {z : ℂ} (hz : 0 < z.re) :
    MellinConvergent (fun t : ℝ => ((Real.exp (-Real.pi * t ^ 2) : ℝ) : ℂ)) z := by
  have h2 := p457_half_re hz
  have hG : MellinConvergent (fun u : ℝ => ((Real.exp (-u) : ℝ) : ℂ)) (z / 2) := by
    refine (Complex.GammaIntegral_convergent h2).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [smul_eq_mul, ofReal_exp, ofReal_neg]
    ring
  have hF : MellinConvergent (fun u : ℝ => ((Real.exp (-Real.pi * u) : ℝ) : ℂ)) (z / 2) := by
    have := (MellinConvergent.comp_mul_left (f := fun u : ℝ => ((Real.exp (-u) : ℝ) : ℂ))
      (s := z / 2) Real.pi_pos).mpr hG
    simpa only [neg_mul] using this
  have hF2 : MellinConvergent (fun u : ℝ => ((Real.exp (-Real.pi * u) : ℝ) : ℂ))
      (z / ((2 : ℝ) : ℂ)) := by
    rw [ofReal_ofNat]
    exact hF
  have := (MellinConvergent.comp_rpow (f := fun u : ℝ => ((Real.exp (-Real.pi * u) : ℝ) : ℂ))
    (s := z) (a := 2) two_ne_zero).mpr hF2
  simpa only [Real.rpow_two] using this

lemma p457_gauss_mellin {z : ℂ} (hz : 0 < z.re) :
    mellin (fun t : ℝ => ((Real.exp (-Real.pi * t ^ 2) : ℝ) : ℂ)) z = Gammaℝ z / 2 := by
  have h2 := p457_half_re hz
  have e1 := mellin_comp_rpow (fun u : ℝ => ((Real.exp (-Real.pi * u) : ℝ) : ℂ)) z 2
  simp only [Real.rpow_two] at e1
  have e2 : mellin (fun u : ℝ => ((Real.exp (-Real.pi * u) : ℝ) : ℂ)) (z / 2) =
      (1 / (Real.pi : ℂ)) ^ (z / 2) * Gamma (z / 2) := by
    rw [← integral_cpow_mul_exp_neg_mul_Ioi h2 Real.pi_pos]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [smul_eq_mul, ofReal_exp, ofReal_neg, ofReal_mul, neg_mul]
  have harg : (Real.pi : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_ne_zero.symm
  rw [e1, ofReal_ofNat, e2, Gammaℝ_def, one_div, inv_cpow _ _ harg,
    ← cpow_neg, abs_two, real_smul, neg_div]
  push_cast
  ring

lemma p457_shift (z : ℂ) (hz : 0 < z.re) (m : ℕ) :
    Gammaℝ (z + 2 * m) = Gammaℝ z * ∏ j ∈ Finset.range m, ((z + 2 * j) / (2 * Real.pi)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hne : z + 2 * (m : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      have : (0:ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih,
      show z + 2 * ((m + 1 : ℕ) : ℂ) = (z + 2 * m) + 2 by push_cast; ring, Gammaℝ_add_two hne]
    ring

lemma p457_par_even {ε k : ℕ} (hε : ε ≤ 1) (he : Even (k + ε)) (x : ℝ) :
    x ^ k * Real.sign x ^ ε = |x| ^ k := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    interval_cases ε
    · have hk : Even k := by simpa using he
      rw [hk.neg_pow]
      simp
    · have hk : Odd k := by
        rcases Nat.even_or_odd k with h1 | h1
        · exact absurd he (by rw [Nat.even_add_one]; exact not_not.2 h1)
        · exact h1
      rw [hk.neg_pow]
      ring
  · subst h
    interval_cases ε
    · simp
    · have hk : k ≠ 0 := by
        rintro rfl
        simp at he
      simp [Real.sign_zero, zero_pow hk]
  · rw [Real.sign_of_pos h, abs_of_pos h]
    simp

lemma p457_par_odd {ε k : ℕ} (hε : ε ≤ 1) (ho : Odd (k + ε)) (x : ℝ) :
    x ^ k * Real.sign x ^ ε = Real.sign x * |x| ^ k := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    interval_cases ε
    · have hk : Odd k := by simpa using ho
      rw [hk.neg_pow]
      ring
    · have hk : Even k := by
        rcases Nat.even_or_odd k with h1 | h1
        · exact h1
        · exact absurd ho (by rw [Nat.odd_add_one, not_not]; exact h1)
      rw [hk.neg_pow]
      ring
  · subst h
    interval_cases ε
    · have hk : k ≠ 0 := by
        rintro rfl
        simp at ho
      simp [Real.sign_zero, zero_pow hk]
    · simp [Real.sign_zero]
  · rw [Real.sign_of_pos h, abs_of_pos h]
    simp

/-- Monomial integrand x^k exp(-pi x^2) sgn(x)^eps |x|^(w-1). -/
noncomputable def p457_qf (ε k : ℕ) (w : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ k * ((Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) * ((Real.sign x : ℝ) : ℂ) ^ ε *
    ((|x| : ℝ) : ℂ) ^ (w - 1)

noncomputable def p457_phi (k : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (k : ℂ) • ((Real.exp (-Real.pi * t ^ 2) : ℝ) : ℂ)

lemma p457_phi_mellin (k : ℕ) {w : ℂ} (hw : 0 < w.re) :
    MellinConvergent (p457_phi k) w ∧ mellin (p457_phi k) w = Gammaℝ (w + k) / 2 := by
  have hz : 0 < (w + k).re := by
    simp only [add_re, natCast_re]
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  exact ⟨MellinConvergent.cpow_smul.mpr (p457_gauss_conv hz),
    by
      rw [show p457_phi k = fun t : ℝ => (t : ℂ) ^ (k : ℂ) • ((Real.exp (-Real.pi * t ^ 2) : ℝ) : ℂ)
        from rfl, mellin_cpow_smul, p457_gauss_mellin hz]⟩

lemma p457_mono_even {ε k : ℕ} (hε : ε ≤ 1) (he : Even (k + ε)) {w : ℂ} (hw : 0 < w.re) :
    Integrable (p457_qf ε k w) ∧ ∫ x, p457_qf ε k w x = Gammaℝ (w + k) := by
  obtain ⟨hc, hm⟩ := p457_phi_mellin k hw
  have hfun : p457_qf ε k w = fun x => (fun t : ℝ => (t : ℂ) ^ (w - 1) • p457_phi k t) |x| := by
    funext x
    have hp : (x : ℂ) ^ k * ((Real.sign x : ℝ) : ℂ) ^ ε = ((|x| : ℝ) : ℂ) ^ k := by
      have := congrArg Complex.ofReal (p457_par_even hε he x)
      simpa only [ofReal_mul, ofReal_pow] using this
    simp only [p457_qf, p457_phi, smul_eq_mul, cpow_natCast, sq_abs]
    linear_combination (((Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) * ((|x| : ℝ) : ℂ) ^ (w - 1)) * hp
  obtain ⟨hi, hv⟩ := p457_abs _ hc
  refine ⟨by rw [hfun]; exact hi, ?_⟩
  rw [hfun, hv]
  have : (∫ x in Ioi (0:ℝ), (x : ℂ) ^ (w - 1) • p457_phi k x) = mellin (p457_phi k) w := rfl
  rw [this, hm]
  ring

lemma p457_mono_odd {ε k : ℕ} (hε : ε ≤ 1) (ho : Odd (k + ε)) {w : ℂ} (hw : 0 < w.re) :
    Integrable (p457_qf ε k w) ∧ ∫ x, p457_qf ε k w x = 0 := by
  obtain ⟨hc, -⟩ := p457_phi_mellin k hw
  have hfun : p457_qf ε k w = fun x => ((Real.sign x : ℝ) : ℂ) *
      (fun t : ℝ => (t : ℂ) ^ (w - 1) • p457_phi k t) |x| := by
    funext x
    have hp : (x : ℂ) ^ k * ((Real.sign x : ℝ) : ℂ) ^ ε =
        ((Real.sign x : ℝ) : ℂ) * ((|x| : ℝ) : ℂ) ^ k := by
      have := congrArg Complex.ofReal (p457_par_odd hε ho x)
      simpa only [ofReal_mul, ofReal_pow] using this
    simp only [p457_qf, p457_phi, smul_eq_mul, cpow_natCast, sq_abs]
    linear_combination (((Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) * ((|x| : ℝ) : ℂ) ^ (w - 1)) * hp
  obtain ⟨hi, hv⟩ := p457_sign _ hc
  exact ⟨by rw [hfun]; exact hi, by rw [hfun, hv]⟩

/-- The monic polynomial prod_{j < m} (X + mu + eps + 2 j). -/
noncomputable def p457_q (ε : ℕ) (μ : ℂ) (m : ℕ) : Polynomial ℂ :=
  ∏ j ∈ Finset.range m, (Polynomial.X + Polynomial.C (μ + ε + 2 * j))

lemma p457_q_eval (ε : ℕ) (μ s : ℂ) (m : ℕ) :
    (p457_q ε μ m).eval s = ∏ j ∈ Finset.range m, (s + μ + ε + 2 * j) := by
  simp only [p457_q, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  ring

lemma p457_q_monic (ε : ℕ) (μ : ℂ) (m : ℕ) : (p457_q ε μ m).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_add_C _)

lemma p457_q_natDegree (ε : ℕ) (μ : ℂ) (m : ℕ) : (p457_q ε μ m).natDegree = m := by
  rw [p457_q, Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_add_C _)]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one]

/-- The integral of the monomial x^(eps + 2m). -/
lemma p457_mono_val {ε : ℕ} (hε : ε ≤ 1) (μ : ℂ) (m : ℕ) {s : ℂ} (hs : 0 < (s + μ).re) :
    Integrable (p457_qf ε (ε + 2 * m) (s + μ)) ∧
      ∫ x, p457_qf ε (ε + 2 * m) (s + μ) x =
        ((2 * Real.pi : ℂ) ^ m)⁻¹ * (p457_q ε μ m).eval s * Gammaℝ (s + μ + ε) := by
  have he : Even (ε + 2 * m + ε) := ⟨ε + m, by ring⟩
  obtain ⟨hi, hv⟩ := p457_mono_even hε he hs
  refine ⟨hi, ?_⟩
  have hz : 0 < (s + μ + ε).re := by
    simp only [add_re, natCast_re]
    have : (0:ℝ) ≤ ε := Nat.cast_nonneg ε
    simp only [add_re] at hs
    linarith
  rw [hv, show s + μ + ((ε + 2 * m : ℕ) : ℂ) = (s + μ + ε) + 2 * m by push_cast; ring,
    p457_shift _ hz m, p457_q_eval, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_range]
  have h2 : (2 * Real.pi : ℂ) ^ m ≠ 0 := by
    apply pow_ne_zero
    exact mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
  field_simp

lemma p457_integrand_add (ε : ℕ) (μ s : ℂ) (p q : Polynomial ℂ) :
    tateIntegrand ε μ s (p + q) = fun x => tateIntegrand ε μ s p x + tateIntegrand ε μ s q x := by
  funext x
  simp only [tateIntegrand, Polynomial.eval_add]
  ring

lemma p457_integrand_monomial (ε : ℕ) (μ s : ℂ) (n : ℕ) (a : ℂ) :
    tateIntegrand ε μ s (Polynomial.monomial n a) = fun x => a * p457_qf ε n (s + μ) x := by
  funext x
  simp only [tateIntegrand, p457_qf, Polynomial.eval_monomial]
  ring

lemma p457_integrand_Cmul (ε : ℕ) (μ s : ℂ) (p : Polynomial ℂ) (a : ℂ) :
    tateIntegrand ε μ s (Polynomial.C a * p) = fun x => a * tateIntegrand ε μ s p x := by
  funext x
  simp only [tateIntegrand, Polynomial.eval_mul, Polynomial.eval_C]
  ring

lemma p457_part1 {ε : ℕ} (hε : ε ≤ 1) (μ : ℂ) (P : Polynomial ℂ) :
    ∃ Q : Polynomial ℂ, ∀ s : ℂ, 0 < (s + μ).re →
      Integrable (tateIntegrand ε μ s P) ∧
        tateIntegral ε μ s P = Q.eval s * Gammaℝ (s + μ + ε) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨Qp, hQp⟩ := hp
    obtain ⟨Qq, hQq⟩ := hq
    refine ⟨Qp + Qq, fun s hs => ?_⟩
    obtain ⟨ip, vp⟩ := hQp s hs
    obtain ⟨iq, vq⟩ := hQq s hs
    refine ⟨by rw [p457_integrand_add]; exact ip.add iq, ?_⟩
    rw [tateIntegral, p457_integrand_add, integral_add ip iq]
    rw [tateIntegral] at vp vq
    rw [vp, vq, Polynomial.eval_add]
    ring
  | monomial n a =>
    rcases Nat.even_or_odd (n + ε) with he | ho
    · obtain ⟨r, hr⟩ := he
      have hn : n = ε + 2 * (r - ε) := by omega
      refine ⟨Polynomial.C (a * ((2 * Real.pi : ℂ) ^ (r - ε))⁻¹) * p457_q ε μ (r - ε),
        fun s hs => ?_⟩
      obtain ⟨hi, hv⟩ := p457_mono_val hε μ (r - ε) hs
      rw [← hn] at hi hv
      refine ⟨by rw [p457_integrand_monomial]; exact hi.const_mul a, ?_⟩
      rw [tateIntegral, p457_integrand_monomial, integral_const_mul, hv, Polynomial.eval_mul,
        Polynomial.eval_C]
      ring
    · refine ⟨0, fun s hs => ?_⟩
      obtain ⟨hi, hv⟩ := p457_mono_odd hε ho hs
      refine ⟨by rw [p457_integrand_monomial]; exact hi.const_mul a, ?_⟩
      rw [tateIntegral, p457_integrand_monomial, integral_const_mul, hv]
      simp

lemma p457_part2 {ε : ℕ} (hε : ε ≤ 1) (μ : ℂ) (Q : Polynomial ℂ) :
    ∃ P : Polynomial ℂ, ∀ s : ℂ, 0 < (s + μ).re →
      tateIntegral ε μ s P = Q.eval s * Gammaℝ (s + μ + ε) := by
  let S : Polynomial ℂ → Prop := fun Q => ∃ P : Polynomial ℂ, ∀ s : ℂ, 0 < (s + μ).re →
      tateIntegral ε μ s P = Q.eval s * Gammaℝ (s + μ + ε)
  have hint : ∀ P : Polynomial ℂ, ∀ s : ℂ, 0 < (s + μ).re → Integrable (tateIntegrand ε μ s P) :=
    fun P s hs => by
      obtain ⟨_, h⟩ := p457_part1 hε μ P
      exact (h s hs).1
  have hadd : ∀ Q1 Q2, S Q1 → S Q2 → S (Q1 + Q2) := by
    rintro Q1 Q2 ⟨P1, h1⟩ ⟨P2, h2⟩
    refine ⟨P1 + P2, fun s hs => ?_⟩
    rw [tateIntegral, p457_integrand_add, integral_add (hint P1 s hs) (hint P2 s hs)]
    have e1 := h1 s hs
    have e2 := h2 s hs
    rw [tateIntegral] at e1 e2
    rw [e1, e2, Polynomial.eval_add]
    ring
  have hsmul : ∀ (a : ℂ) Q1, S Q1 → S (Polynomial.C a * Q1) := by
    rintro a Q1 ⟨P1, h1⟩
    refine ⟨Polynomial.C a * P1, fun s hs => ?_⟩
    rw [tateIntegral, p457_integrand_Cmul, integral_const_mul]
    have e1 := h1 s hs
    rw [tateIntegral] at e1
    rw [e1, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  have hq : ∀ m, S (p457_q ε μ m) := by
    intro m
    refine ⟨Polynomial.monomial (ε + 2 * m) ((2 * Real.pi : ℂ) ^ m), fun s hs => ?_⟩
    obtain ⟨_, hv⟩ := p457_mono_val hε μ m hs
    rw [tateIntegral, p457_integrand_monomial, integral_const_mul, hv]
    have h2 : (2 * Real.pi : ℂ) ^ m ≠ 0 := by
      apply pow_ne_zero
      exact mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
    field_simp
  have key : ∀ n : ℕ, ∀ Q : Polynomial ℂ, Q.natDegree ≤ n → S Q := by
    intro n
    induction n with
    | zero =>
      intro Q hQ
      rw [Polynomial.eq_C_of_natDegree_le_zero hQ]
      have := hsmul (Q.coeff 0) _ (hq 0)
      simpa [p457_q] using this
    | succ n ih =>
      intro Q hQ
      set c := Q.coeff (n + 1)
      have hR : (Q - Polynomial.C c * p457_q ε μ (n + 1)).natDegree ≤ n := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        rcases Nat.lt_or_ge (n + 1) N with h1 | h1
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ h1),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [p457_q_natDegree]; exact h1)]
          ring
        · have hN' : N = n + 1 := by omega
          subst hN'
          have h3 : (p457_q ε μ (n + 1)).coeff (n + 1) = 1 := by
            have := (p457_q_monic ε μ (n + 1)).coeff_natDegree
            rwa [p457_q_natDegree] at this
          rw [h3]
          ring
      have := hadd _ _ (ih _ hR) (hsmul c _ (hq (n + 1)))
      simpa using this
  exact key Q.natDegree Q le_rfl

theorem OMA.solution : type_of% @OMA.S_mo_457985.main := by
  intro ε hε μ
  exact ⟨fun P => p457_part1 hε μ P, fun Q => p457_part2 hε μ Q⟩
