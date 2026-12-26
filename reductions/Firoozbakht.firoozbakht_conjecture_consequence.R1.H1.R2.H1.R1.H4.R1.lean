import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1.H4`:
we decompose the finite-height oscillatory zero-sum bound up to `3 * 10^12` on
`9990 ≤ x ≤ exp 40 * exp (1/1000)` into four decoupled leaves:
- `H1`: Finite Riemann Hypothesis up to height `3 * 10^12` (Platt-Trudgian 2021).
- `H2`: Explicit Riemann-von Mangoldt zero-counting upper bound `N_±(u) ≤ u * log u` for `u ≥ 10^5`.
- `H3`: Purely real critical-line oscillatory zero-sum bound on `9990 ≤ x ≤ 10^8` with
  effective cutoff `2400 * √x` and real sinc kernel, bounded by `945 / 1000`.
- `H4`: Purely real critical-line oscillatory zero-sum bound on `10^8 ≤ x ≤ exp 40 * exp (1/1000)`
  with effective cutoff `2400 * √x` and real sinc kernel, bounded by `9497 / 10000`.

Inside this reduction we prove unconditionally that `riemannZeta` has no zeros on `(0, 1)`,
that nontrivial zeros and their analytic orders are conjugation-symmetric, that the complex
boxcar kernel `(sinh(a ρ) / (a ρ))^16` approximates the real sinc kernel `(sin(a γ) / (a γ))^16`
to within `10 * a^2 * ‖ρ‖` on the critical line, and that the dyadic tail above `2400 * √x` is
at most `10^(-5) * √x`.
-/

namespace OMA.FiroozbakhtH4R1Helpers

open Real Complex MeasureTheory Set Filter
open scoped Topology

/- Nonvanishing of `riemannZeta` on `(0, 1)` -/

private lemma f_modif_nonneg_real {x : ℝ} (hx : 0 < x) :
    let P := HurwitzZeta.hurwitzEvenFEPair 0
    (P.f_modif x).im = 0 ∧ 0 ≤ (P.f_modif x).re := by
  intro P
  have hgt1 : ∀ y : ℝ, 1 < y → (P.f_modif y).im = 0 ∧ 0 ≤ (P.f_modif y).re := by
    intro y hy
    have hnot : y ∉ Set.Ioo (0 : ℝ) 1 := Set.notMem_Ioo_of_ge hy.le
    have hmem : y ∈ Set.Ioi (1 : ℝ) := hy
    have hval : P.f_modif y = ((HurwitzZeta.evenKernel 0 y - 1 : ℝ) : ℂ) := by
      simp [P, WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair, hmem, hnot]
    rw [hval, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, ?_⟩
    have hsum := HurwitzZeta.hasSum_int_evenKernel₀ (0 : ℝ) (by linarith : 0 < y)
    have hzero : ((0 : ℝ) : UnitAddCircle) = 0 := rfl
    simp only [hzero, ↓reduceIte] at hsum
    exact hsum.nonneg fun n => by split_ifs <;> positivity
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · have hinv_gt1 : 1 < 1 / x := (one_lt_div hx).mpr hx1
    have hfe := P.hf_modif_FE (1 / x) (by positivity)
    rw [one_div_one_div] at hfe
    have hsym : P.g_modif (1 / x) = P.f_modif (1 / x) := by
      change P.symm.f_modif (1 / x) = P.f_modif (1 / x)
      rw [show P.symm = P from HurwitzZeta.hurwitzEvenFEPair_zero_symm]
    rw [hsym] at hfe
    have hk : P.k = 1 / 2 := rfl
    have heps : P.ε = 1 := rfl
    rw [hk, heps, one_mul, smul_eq_mul] at hfe
    obtain ⟨him, hre⟩ := hgt1 (1 / x) hinv_gt1
    rw [hfe, Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, him]
    exact ⟨by ring, by nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ 1 / x) (1 / 2 : ℝ)]⟩
  · have h1 : P.f_modif 1 = 0 := by simp [WeakFEPair.f_modif]
    simp [h1]
  · exact hgt1 x hx1

private lemma completedRiemannZeta₀_two_re_le :
    (completedRiemannZeta₀ (2 : ℂ)).re ≤ 1 := by
  have hcrz : completedRiemannZeta 2 = (Real.pi : ℂ) / 6 := by
    have h2 : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two
    have hg : Complex.Gammaℝ 2 = (Real.pi : ℂ)⁻¹ := by
      rw [Complex.Gammaℝ_def, show (-(2 : ℂ) / 2) = -1 by ring,
        show ((2 : ℂ) / 2) = 1 by ring, Complex.Gamma_one, mul_one, Complex.cpow_neg_one]
    have hne : Complex.Gammaℝ 2 ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
    have hmul : completedRiemannZeta 2 = riemannZeta 2 * Complex.Gammaℝ 2 := by
      rw [riemannZeta_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
      exact (div_mul_cancel₀ _ hne).symm
    rw [hmul, h2, hg]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  have h0 : completedRiemannZeta₀ 2 = completedRiemannZeta 2 + 1 / 2 + 1 / (1 - 2) := by
    have := completedRiemannZeta_eq (2 : ℂ)
    linear_combination -this
  rw [h0, hcrz]
  norm_num
  linarith [Real.pi_lt_four]

private lemma completedRiemannZeta₀_re_le_two_of_mem {σ : ℝ} (hlo : -1 ≤ σ) (hhi : σ ≤ 2) :
    (completedRiemannZeta₀ (σ : ℂ)).re ≤ 2 := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  have hint : ∀ r : ℝ, IntegrableOn (fun x : ℝ => x ^ (r / 2 - 1) * (P.f_modif x).re)
      (Set.Ioi 0) volume := by
    intro r
    have h1 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (((r : ℂ) / 2) - 1) • P.f_modif x)
        (Set.Ioi 0) volume := (P.isStrongFEPair_toStrongFEPair.hasMellin _).1
    have h2 : IntegrableOn (fun x : ℝ => Complex.reCLM ((x : ℂ) ^ (((r : ℂ) / 2) - 1) • P.f_modif x))
        (Set.Ioi 0) volume := Complex.reCLM.integrable_comp h1
    refine h2.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx_pos : 0 < x := hx
    have hcpow : ((x : ℂ) ^ (((r : ℂ) / 2) - 1)) = ((x ^ (r / 2 - 1) : ℝ) : ℂ) := by
      rw [show ((r : ℂ) / 2 - 1) = ((r / 2 - 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hx_pos.le]
    simp [Complex.reCLM_apply, smul_eq_mul, hcpow]
  have hre_eq : ∀ r : ℝ, (completedRiemannZeta₀ (r : ℂ)).re =
      (∫ x in Set.Ioi (0 : ℝ), x ^ (r / 2 - 1) * (P.f_modif x).re) / 2 := by
    intro r
    have h1 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (((r : ℂ) / 2) - 1) • P.f_modif x)
        (Set.Ioi 0) volume := (P.isStrongFEPair_toStrongFEPair.hasMellin _).1
    change ((mellin P.f_modif ((r : ℂ) / 2)) / 2).re = _
    rw [show ((mellin P.f_modif ((r : ℂ) / 2)) / 2).re =
        (mellin P.f_modif ((r : ℂ) / 2)).re / 2 by simp]
    congr 1
    rw [mellin, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM h1]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx_pos : 0 < x := hx
    have hcpow : ((x : ℂ) ^ (((r : ℂ) / 2) - 1)) = ((x ^ (r / 2 - 1) : ℝ) : ℂ) := by
      rw [show ((r : ℂ) / 2 - 1) = ((r / 2 - 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hx_pos.le]
    simp [Complex.reCLM_apply, smul_eq_mul, hcpow]
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ),
      x ^ (σ / 2 - 1) * (P.f_modif x).re ≤
        x ^ ((2 : ℝ) / 2 - 1) * (P.f_modif x).re + x ^ ((-1 : ℝ) / 2 - 1) * (P.f_modif x).re := by
    intro x hx
    have hx_pos : 0 < x := hx
    have hf_nn : 0 ≤ (P.f_modif x).re := (f_modif_nonneg_real hx_pos).2
    have hpow : x ^ (σ / 2 - 1) ≤ x ^ ((2 : ℝ) / 2 - 1) + x ^ ((-1 : ℝ) / 2 - 1) := by
      by_cases hx1 : x ≤ 1
      · have h1 := Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 (by linarith : (-1 : ℝ) / 2 - 1 ≤ σ / 2 - 1)
        have h0 : 0 ≤ x ^ ((2 : ℝ) / 2 - 1) := Real.rpow_nonneg hx_pos.le _
        exact le_add_of_nonneg_of_le h0 h1
      · push Not at hx1
        have h1 := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith : σ / 2 - 1 ≤ (2 : ℝ) / 2 - 1)
        have h0 : 0 ≤ x ^ ((-1 : ℝ) / 2 - 1) := Real.rpow_nonneg hx_pos.le _
        exact le_add_of_le_of_nonneg h1 h0
    nlinarith
  have hint_le :
      (∫ x in Set.Ioi (0 : ℝ), x ^ (σ / 2 - 1) * (P.f_modif x).re) ≤
        (∫ x in Set.Ioi (0 : ℝ), x ^ ((2 : ℝ) / 2 - 1) * (P.f_modif x).re) +
        (∫ x in Set.Ioi (0 : ℝ), x ^ ((-1 : ℝ) / 2 - 1) * (P.f_modif x).re) := by
    rw [← MeasureTheory.integral_add (hint 2) (hint (-1))]
    exact MeasureTheory.setIntegral_mono_on (hint σ) ((hint 2).add (hint (-1)))
      measurableSet_Ioi hpt
  have hsym : completedRiemannZeta₀ ((-1 : ℝ) : ℂ) = completedRiemannZeta₀ ((2 : ℝ) : ℂ) := by
    have := completedRiemannZeta₀_one_sub (2 : ℂ)
    norm_num at this ⊢
    exact this
  have hle_sum : (completedRiemannZeta₀ (σ : ℂ)).re ≤
      (completedRiemannZeta₀ ((2 : ℝ) : ℂ)).re + (completedRiemannZeta₀ ((-1 : ℝ) : ℂ)).re := by
    rw [hre_eq σ, hre_eq 2, hre_eq (-1)]
    linarith
  rw [hsym] at hle_sum
  have h2le : (completedRiemannZeta₀ ((2 : ℝ) : ℂ)).re ≤ 1 := by
    simpa using completedRiemannZeta₀_two_re_le
  linarith

lemma riemannZeta_ne_zero_of_Ioo {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  intro hz
  have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hσ1 : (1 : ℂ) - (σ : ℂ) ≠ 0 := by
    intro h
    have : 1 - σ = 0 := by simpa using congrArg Complex.re h
    linarith
  have hcrz : completedRiemannZeta (σ : ℂ) = 0 := by
    have hdef := riemannZeta_def_of_ne_zero hσ0
    rw [hz] at hdef
    have hgam : Complex.Gammaℝ (σ : ℂ) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using h0)
    exact (div_eq_zero_iff.mp hdef.symm).resolve_right hgam
  have h0eq : completedRiemannZeta₀ (σ : ℂ) = 1 / (σ : ℂ) + 1 / (1 - (σ : ℂ)) := by
    have := completedRiemannZeta_eq (σ : ℂ)
    rw [hcrz] at this
    linear_combination -this
  have hre : (completedRiemannZeta₀ (σ : ℂ)).re = 1 / σ + 1 / (1 - σ) := by
    rw [h0eq]
    have h1' : (1 : ℂ) / (σ : ℂ) = ((1 / σ : ℝ) : ℂ) := by push_cast; rfl
    have h2' : (1 : ℂ) / (1 - (σ : ℂ)) = ((1 / (1 - σ) : ℝ) : ℂ) := by push_cast; rfl
    rw [h1', h2', Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
  have hle2 := completedRiemannZeta₀_re_le_two_of_mem (σ := σ) (by linarith) (by linarith)
  rw [hre] at hle2
  have hge4 : (4 : ℝ) ≤ 1 / σ + 1 / (1 - σ) := by
    have hsum : 1 / σ + 1 / (1 - σ) = 1 / (σ * (1 - σ)) := by
      field_simp [h0.ne', (show 1 - σ ≠ 0 by linarith)]
      ring
    rw [hsum, le_div_iff₀ (mul_pos h0 (by linarith))]
    nlinarith [sq_nonneg (2 * σ - 1)]
  linarith

lemma im_ne_zero_of_nontrivial_zero {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : ρ.im ≠ 0 := by
  intro him
  have hreal : ρ = (ρ.re : ℂ) := Complex.ext rfl (by simpa using him)
  rw [hreal] at hz
  exact riemannZeta_ne_zero_of_Ioo h0 h1 hz

/- Conjugation symmetry of analytic order -/

private lemma hasDerivAt_conj_conj {f : ℂ → ℂ} {d w : ℂ}
    (hf : HasDerivAt f d (starRingEnd ℂ w)) :
    HasDerivAt (fun z : ℂ => starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ d) w := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hf ⊢
  rw [Asymptotics.isLittleO_iff] at hf ⊢
  intro c hc
  have hfc := hf hc
  rw [Metric.eventually_nhds_iff] at hfc ⊢
  obtain ⟨ε, hε, hball⟩ := hfc
  refine ⟨ε, hε, fun h hh => ?_⟩
  have hconj_mem : starRingEnd ℂ h ∈ Metric.ball (0 : ℂ) ε := by
    simpa [Metric.mem_ball, dist_eq_norm, Complex.norm_conj] using hh
  have hbd := hball hconj_mem
  have heq : starRingEnd ℂ (f (starRingEnd ℂ (w + h))) - starRingEnd ℂ (f (starRingEnd ℂ w)) -
      h • starRingEnd ℂ d =
      starRingEnd ℂ (f (starRingEnd ℂ w + starRingEnd ℂ h) - f (starRingEnd ℂ w) -
        (starRingEnd ℂ h) • d) := by
    simp [map_add, map_sub, map_mul, smul_eq_mul]
  rw [heq, Complex.norm_conj]
  simpa [Complex.norm_conj] using hbd

private lemma deriv_conj_conj {f : ℂ → ℂ} {w : ℂ}
    (hf : DifferentiableAt ℂ f (starRingEnd ℂ w)) :
    deriv (fun z : ℂ => starRingEnd ℂ (f (starRingEnd ℂ z))) w =
      starRingEnd ℂ (deriv f (starRingEnd ℂ w)) :=
  (hasDerivAt_conj_conj hf.hasDerivAt).deriv

private lemma iteratedDeriv_riemannZeta_conj (k : ℕ) {ρ : ℂ} (hρ : ρ ≠ 1) :
    iteratedDeriv k riemannZeta (starRingEnd ℂ ρ) =
      starRingEnd ℂ (iteratedDeriv k riemannZeta ρ) := by
  induction k generalizing ρ with
  | zero =>
    simp [iteratedDeriv_zero, riemannZeta_conj]
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    have hopen : IsOpen {z : ℂ | z ≠ 1} := isOpen_ne
    have hconj_ne1 : starRingEnd ℂ ρ ≠ 1 := by
      intro h
      apply hρ
      have := congrArg (starRingEnd ℂ) h
      simpa using this
    have hev : iteratedDeriv k riemannZeta =ᶠ[𝓝 (starRingEnd ℂ ρ)]
        fun z => starRingEnd ℂ (iteratedDeriv k riemannZeta (starRingEnd ℂ z)) := by
      filter_upwards [hopen.mem_nhds hconj_ne1] with z hz
      have hz' : starRingEnd ℂ z ≠ 1 := by
        intro h
        apply hz
        have := congrArg (starRingEnd ℂ) h
        simpa using this
      have hrec := ih hz'
      simp only [RingHomCompTriple.comp_apply, RingHom.id_apply] at hrec
      simpa using hrec
    rw [hev.deriv_eq]
    have hdiff : DifferentiableAt ℂ (iteratedDeriv k riemannZeta) ρ := by
      have hana : AnalyticOnNhd ℂ riemannZeta {z : ℂ | z ≠ 1} := by
        intro z hz
        have hdiffOn : DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} :=
          fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
        exact hdiffOn.analyticAt (isOpen_ne.mem_nhds hz)
      rw [iteratedDeriv_eq_iterate]
      exact ((hana ρ hρ).iterated_deriv k).differentiableAt
    have hd := deriv_conj_conj (f := iteratedDeriv k riemannZeta) (w := starRingEnd ℂ ρ) (by simpa using hdiff)
    simpa using hd

lemma analyticOrderAt_riemannZeta_conj {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderAt riemannZeta (starRingEnd ℂ ρ) = analyticOrderAt riemannZeta ρ := by
  have hconj_ne1 : starRingEnd ℂ ρ ≠ 1 := by
    intro h
    apply hρ
    have := congrArg (starRingEnd ℂ) h
    simpa using this
  have hana : AnalyticAt ℂ riemannZeta ρ := by
    have hdiffOn : DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} :=
      fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
    exact hdiffOn.analyticAt (isOpen_ne.mem_nhds hρ)
  have hana' : AnalyticAt ℂ riemannZeta (starRingEnd ℂ ρ) := by
    have hdiffOn : DifferentiableOn ℂ riemannZeta {w : ℂ | w ≠ 1} :=
      fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
    exact hdiffOn.analyticAt (isOpen_ne.mem_nhds hconj_ne1)
  have hiff : ∀ n : ℕ, (n : ℕ∞) ≤ analyticOrderAt riemannZeta (starRingEnd ℂ ρ) ↔
      (n : ℕ∞) ≤ analyticOrderAt riemannZeta ρ := by
    intro n
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hana',
      natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hana]
    constructor
    · intro h i hi
      have h0 := h i hi
      rw [iteratedDeriv_riemannZeta_conj i hρ] at h0
      exact (map_eq_zero (starRingEnd ℂ)).mp h0
    · intro h i hi
      rw [iteratedDeriv_riemannZeta_conj i hρ, h i hi, map_zero]
  cases h1 : analyticOrderAt riemannZeta (starRingEnd ℂ ρ) with
  | top =>
    cases h2 : analyticOrderAt riemannZeta ρ with
    | top => rfl
    | coe m =>
      have hbad : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := by
        rw [← h2, ← hiff (m + 1), h1]
        exact le_top
      exact absurd (ENat.natCast_le_natCast.mp hbad) (by omega)
  | coe n =>
    cases h2 : analyticOrderAt riemannZeta ρ with
    | top =>
      have hbad : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by
        rw [← h1, hiff (n + 1), h2]
        exact le_top
      exact absurd (ENat.natCast_le_natCast.mp hbad) (by omega)
    | coe m =>
      have hnm : n ≤ m := ENat.natCast_le_natCast.mp (by rw [← h2, ← hiff n, h1])
      have hmn : m ≤ n := ENat.natCast_le_natCast.mp (by rw [← h1, hiff m, h2])
      exact congrArg Nat.cast (le_antisymm hnm hmn)

/- Complex-to-real sinc kernel approximation on the critical line -/

lemma sinh_div_eq_integral {z : ℂ} (hz : z ≠ 0) :
    Complex.sinh z / z = (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1, Complex.exp ((t : ℂ) * z) := by
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * z) / z) (Complex.exp ((t : ℂ) * z)) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * z))
        (Complex.exp ((t : ℂ) * z) * z) t := hlin.cexp
    have hdiv := hexp.div_const z
    simpa [mul_div_cancel_right₀ _ hz] using hdiv
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp ((t : ℂ) * z)) volume (-1) 1 :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).intervalIntegrable _ _
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hval]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul]
  change (Complex.exp z - Complex.exp (-z)) / 2 / z = _
  field_simp [hz]

lemma complex_sinh_mul_I_div {u : ℝ} (hu : u ≠ 0) :
    Complex.sinh ((u : ℂ) * Complex.I) / ((u : ℂ) * Complex.I) = ((Real.sin u / u : ℝ) : ℂ) := by
  rw [Complex.sinh_mul_I, Complex.ofReal_div, Complex.ofReal_sin]
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  field_simp [hI, huC]

lemma norm_sinh_div_le_cosh_re_of_integral {h u : ℝ} (hh : 0 < h) :
    ‖Complex.sinh ((h : ℂ) + (u : ℂ) * Complex.I) / ((h : ℂ) + (u : ℂ) * Complex.I)‖ ≤
      Real.sinh h / h := by
  let z : ℂ := (h : ℂ) + (u : ℂ) * Complex.I
  have hz : z ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp [z] at this
    linarith
  rw [sinh_div_eq_integral hz, norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  have hnorm_int : ‖∫ t in (-1 : ℝ)..1, Complex.exp ((t : ℂ) * z)‖ ≤
      ∫ t in (-1 : ℝ)..1, Real.exp (t * h) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (-1 : ℝ)) (b := 1)
      (f := fun t : ℝ => Complex.exp ((t : ℂ) * z)) (by norm_num)
    refine h1.trans_eq ?_
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Complex.norm_exp]
    have hre : ((t : ℂ) * z).re = t * h := by simp [z]
    rw [hre]
  have hreal_int : (∫ t in (-1 : ℝ)..1, Real.exp (t * h)) = 2 * Real.sinh h / h := by
    have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Real.exp (s * h) / h) (Real.exp (t * h)) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ => s * h) h t := by
        simpa using (hasDerivAt_id t).mul_const h
      have hexp := hlin.exp
      have hdiv := hexp.div_const h
      simpa [mul_div_cancel_right₀ _ hh.ne'] using hdiv
    have hint : IntervalIntegrable (fun t : ℝ => Real.exp (t * h)) volume (-1) 1 :=
      (Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.sinh_eq]
    field_simp [hh.ne']
  rw [hreal_int] at hnorm_int
  have hhalf : (1 / 2 : ℝ) * (2 * Real.sinh h / h) = Real.sinh h / h := by ring
  linarith

lemma norm_sinh_div_sub_sinc_le {h u : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 100) (hu : u ≠ 0) :
    ‖Complex.sinh ((h : ℂ) + (u : ℂ) * Complex.I) / ((h : ℂ) + (u : ℂ) * Complex.I) -
      ((Real.sin u / u : ℝ) : ℂ)‖ ≤
      (1 / 2 : ℝ) * h ^ 2 + (11 / 30 : ℝ) * h * |u| := by
  let z : ℂ := (h : ℂ) + (u : ℂ) * Complex.I
  let w : ℂ := (u : ℂ) * Complex.I
  have hz : z ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [z] at this; linarith
  have hw : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) Complex.I_ne_zero
  rw [← complex_sinh_mul_I_div hu, sinh_div_eq_integral hz, sinh_div_eq_integral hw, ← mul_sub]
  have hint_z : IntervalIntegrable (fun t : ℝ => Complex.exp ((t : ℂ) * z)) volume (-1) 1 :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).intervalIntegrable _ _
  have hint_w : IntervalIntegrable (fun t : ℝ => Complex.exp ((t : ℂ) * w)) volume (-1) 1 :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hint_z hint_w]
  let F : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * z) - Complex.exp ((t : ℂ) * w)
  have hF_cont : Continuous F := by
    dsimp [F]
    exact (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).sub
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hsplit : (∫ t in (-1 : ℝ)..1, F t) = ∫ t in (0 : ℝ)..1, (F t + F (-t)) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := volume) (-1) 0) (hF_cont.intervalIntegrable (μ := volume) 0 1)).symm
    rw [h1]
    have hneg : (∫ t in (-1 : ℝ)..0, F t) = ∫ t in (0 : ℝ)..1, F (-t) := by
      have hc := intervalIntegral.integral_comp_neg (f := F) (a := (0 : ℝ)) (b := 1)
      simp only [neg_zero] at hc
      exact hc.symm
    have hneg_int : IntervalIntegrable (fun t : ℝ => F (-t)) volume 0 1 :=
      (hF_cont.comp continuous_neg).intervalIntegrable 0 1
    rw [hneg, ← intervalIntegral.integral_add hneg_int (hF_cont.intervalIntegrable (μ := volume) 0 1)]
    refine intervalIntegral.integral_congr fun t _ => by ring
  have hpair : ∀ t : ℝ, (1 / 2 : ℂ) * (F t + F (-t)) =
      (((Real.cosh (t * h) - 1) * Real.cos (t * u) : ℝ) : ℂ) +
      (((Real.sinh (t * h) * Real.sin (t * u) : ℝ) : ℂ) * Complex.I) := by
    intro t
    have he1 : Complex.exp ((t : ℂ) * z) =
        ((Real.exp (t * h) : ℝ) : ℂ) *
          (((Real.cos (t * u) : ℝ) : ℂ) + ((Real.sin (t * u) : ℝ) : ℂ) * Complex.I) := by
      have : (t : ℂ) * z = ((t * h : ℝ) : ℂ) + ((t * u : ℝ) : ℂ) * Complex.I := by
        dsimp [z]; push_cast; ring
      rw [this, Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I,
        Complex.ofReal_cos, Complex.ofReal_sin]
    have he2 : Complex.exp (((-t : ℝ) : ℂ) * z) =
        ((Real.exp (-(t * h)) : ℝ) : ℂ) *
          (((Real.cos (t * u) : ℝ) : ℂ) - ((Real.sin (t * u) : ℝ) : ℂ) * Complex.I) := by
      have : ((-t : ℝ) : ℂ) * z = ((-(t * h) : ℝ) : ℂ) + ((-(t * u) : ℝ) : ℂ) * Complex.I := by
        dsimp [z]; push_cast; ring
      rw [this, Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
    have hw1 : Complex.exp ((t : ℂ) * w) =
        ((Real.cos (t * u) : ℝ) : ℂ) + ((Real.sin (t * u) : ℝ) : ℂ) * Complex.I := by
      have : (t : ℂ) * w = ((t * u : ℝ) : ℂ) * Complex.I := by dsimp [w]; push_cast; ring
      rw [this, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hw2 : Complex.exp (((-t : ℝ) : ℂ) * w) =
        ((Real.cos (t * u) : ℝ) : ℂ) - ((Real.sin (t * u) : ℝ) : ℂ) * Complex.I := by
      have : ((-t : ℝ) : ℂ) * w = ((-(t * u) : ℝ) : ℂ) * Complex.I := by dsimp [w]; push_cast; ring
      rw [this, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
    dsimp [F]
    rw [he1, he2, hw1, hw2, Real.cosh_eq, Real.sinh_eq]
    push_cast
    ring
  change ‖(1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1, F t‖ ≤ _
  rw [hsplit, ← intervalIntegral.integral_const_mul]
  have hcongr : (∫ t in (0 : ℝ)..1, (1 / 2 : ℂ) * (F t + F (-t))) =
      ∫ t in (0 : ℝ)..1,
        ((((Real.cosh (t * h) - 1) * Real.cos (t * u) : ℝ) : ℂ) +
        (((Real.sinh (t * h) * Real.sin (t * u) : ℝ) : ℂ) * Complex.I)) :=
    intervalIntegral.integral_congr fun t _ => hpair t
  rw [hcongr]
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ => ‖(((Real.cosh (t * h) - 1) * Real.cos (t * u) : ℝ) : ℂ) +
        (((Real.sinh (t * h) * Real.sin (t * u) : ℝ) : ℂ) * Complex.I)‖) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    continuity
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ => ((3 / 2 : ℝ) * h ^ 2 + (11 / 10 : ℝ) * h * |u|) * t ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(((Real.cosh (t * h) - 1) * Real.cos (t * u) : ℝ) : ℂ) +
        (((Real.sinh (t * h) * Real.sin (t * u) : ℝ) : ℂ) * Complex.I)‖ ≤
      ((3 / 2 : ℝ) * h ^ 2 + (11 / 10 : ℝ) * h * |u|) * t ^ 2 := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hth0 : 0 ≤ t * h := mul_nonneg ht0 hh0.le
    have hth1 : t * h ≤ 1 / 100 := by nlinarith
    have htri := norm_add_le
      (((Real.cosh (t * h) - 1) * Real.cos (t * u) : ℝ) : ℂ)
      ((((Real.sinh (t * h) * Real.sin (t * u) : ℝ) : ℂ) * Complex.I))
    have hn1 : ‖(((Real.cosh (t * h) - 1) * Real.cos (t * u) : ℝ) : ℂ)‖ ≤
        (3 / 2 : ℝ) * (t * h) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hcos : |Real.cos (t * u)| ≤ 1 := Real.abs_cos_le_one _
      have hch_ge : 0 ≤ Real.cosh (t * h) - 1 := by linarith [Real.one_le_cosh (t * h)]
      have hch_le : Real.cosh (t * h) - 1 ≤ (3 / 2 : ℝ) * (t * h) ^ 2 := by
        rw [Real.cosh_eq]
        have he1 := OMA.FiroozbakhtPsiR1Helpers.exp_le_one_add_add_sq hth0 (by linarith)
        have he2 := OMA.FiroozbakhtPsiR1Helpers.exp_neg_le hth0
        linarith
      rw [abs_of_nonneg hch_ge]
      nlinarith
    have hn2 : ‖(((Real.sinh (t * h) * Real.sin (t * u) : ℝ) : ℂ) * Complex.I)‖ ≤
        (11 / 10 : ℝ) * h * |u| * t ^ 2 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hsh_ge : 0 ≤ Real.sinh (t * h) :=
        le_trans hth0 (OMA.FiroozbakhtPsiR1Helpers.sinh_ge_self hth0)
      have hsh_le : Real.sinh (t * h) ≤ (11 / 10 : ℝ) * (t * h) := by
        have hcube := OMA.FiroozbakhtPsiR1Helpers.sinh_le_self_add_cube hth0 (by linarith)
        have hsq : (t * h) ^ 3 ≤ (1 / 10 : ℝ) * (t * h) := by
          have : (t * h) ^ 2 ≤ (1 / 10 : ℝ) := by nlinarith
          nlinarith
        linarith
      have hsin : |Real.sin (t * u)| ≤ t * |u| := by
        calc
          |Real.sin (t * u)| ≤ |t * u| := Real.abs_sin_le_abs
          _ = |t| * |u| := abs_mul t u
          _ = t * |u| := by rw [abs_of_nonneg ht0]
      rw [abs_of_nonneg hsh_ge]
      have hmul := mul_le_mul hsh_le hsin (abs_nonneg _) (by positivity)
      linarith
    have hcomb : (3 / 2 : ℝ) * (t * h) ^ 2 + (11 / 10 : ℝ) * h * |u| * t ^ 2 =
        ((3 / 2 : ℝ) * h ^ 2 + (11 / 10 : ℝ) * h * |u|) * t ^ 2 := by ring
    linarith
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint_lhs hint_rhs hpt
  have hval_rhs : (∫ t in (0 : ℝ)..1,
      ((3 / 2 : ℝ) * h ^ 2 + (11 / 10 : ℝ) * h * |u|) * t ^ 2) =
      (1 / 2 : ℝ) * h ^ 2 + (11 / 30 : ℝ) * h * |u| := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  exact hmono.trans_eq hval_rhs

lemma norm_pow16_sub_le {z w : ℂ} {M : ℝ} (hM : 0 ≤ M) (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖z ^ 16 - w ^ 16‖ ≤ 16 * M ^ 15 * ‖z - w‖ := by
  have haux : ∀ n : ℕ, ‖z ^ n - w ^ n‖ ≤ (n : ℝ) * M ^ (n - 1) * ‖z - w‖ := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => simp
      | succ m =>
        have hdecomp : z ^ (m + 2) - w ^ (m + 2) =
            (z - w) * z ^ (m + 1) + w * (z ^ (m + 1) - w ^ (m + 1)) := by ring
        rw [hdecomp]
        have htri := norm_add_le ((z - w) * z ^ (m + 1)) (w * (z ^ (m + 1) - w ^ (m + 1)))
        have h1 : ‖(z - w) * z ^ (m + 1)‖ ≤ M ^ (m + 1) * ‖z - w‖ := by
          rw [norm_mul, norm_pow]
          have hzpow : ‖z‖ ^ (m + 1) ≤ M ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg z) hz (m + 1)
          nlinarith [norm_nonneg (z - w)]
        have h2 : ‖w * (z ^ (m + 1) - w ^ (m + 1))‖ ≤
            M * (((m + 1 : ℕ) : ℝ) * M ^ m * ‖z - w‖) := by
          rw [norm_mul]
          have := mul_le_mul hw ih (norm_nonneg _) hM
          exact this
        have hpow : M * M ^ m = M ^ (m + 1) := by rw [pow_succ']
        have h2' : M * (((m + 1 : ℕ) : ℝ) * M ^ m * ‖z - w‖) =
            ((m + 1 : ℕ) : ℝ) * M ^ (m + 1) * ‖z - w‖ := by
          rw [← hpow]; ring
        have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        have hsub : m + 2 - 1 = m + 1 := by omega
        rw [hsub, hcast]
        nlinarith [h1, h2, h2', htri]
  simpa using haux 16

lemma kernel_diff_div_norm_le {a γ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 10000) (hγ : γ ≠ 0) :
    let ρ : ℂ := ((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I
    ‖(Complex.sinh ((a : ℂ) * ρ) / ((a : ℂ) * ρ)) ^ 16 -
      ((Real.sin (a * γ) / (a * γ) : ℝ) : ℂ) ^ 16‖ / ‖ρ‖ ≤ 10 * a ^ 2 := by
  intro ρ
  let h : ℝ := a / 2
  let u : ℝ := a * γ
  have hh0 : 0 < h := by dsimp [h]; positivity
  have hh1 : h ≤ 1 / 100 := by dsimp [h]; linarith
  have hu : u ≠ 0 := mul_ne_zero ha0.ne' hγ
  have haρ : (a : ℂ) * ρ = (h : ℂ) + (u : ℂ) * Complex.I := by
    dsimp [ρ, h, u]; push_cast; ring
  rw [haρ]
  let z : ℂ := Complex.sinh ((h : ℂ) + (u : ℂ) * Complex.I) / ((h : ℂ) + (u : ℂ) * Complex.I)
  let w : ℂ := ((Real.sin u / u : ℝ) : ℂ)
  have hz_le : ‖z‖ ≤ 1 + h ^ 2 := by
    have h1 := norm_sinh_div_le_cosh_re_of_integral (u := u) hh0
    have h2 : Real.sinh h / h ≤ 1 + h ^ 2 := by
      rw [div_le_iff₀ hh0]
      have hcube := OMA.FiroozbakhtPsiR1Helpers.sinh_le_self_add_cube hh0.le (by linarith)
      nlinarith
    exact h1.trans h2
  have hw_le : ‖w‖ ≤ 1 + h ^ 2 := by
    have h1 : ‖w‖ ≤ 1 := by
      dsimp [w]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
      exact (div_le_one (abs_pos.mpr hu)).mpr Real.abs_sin_le_abs
    nlinarith [sq_nonneg h]
  have h16 := norm_pow16_sub_le (M := 1 + h ^ 2) (by positivity) hz_le hw_le
  have hM15 : 16 * (1 + h ^ 2) ^ 15 ≤ (161 / 10 : ℝ) := by
    have hh2 : h ^ 2 ≤ (1 / 1000000 : ℝ) := by dsimp [h]; nlinarith
    have h1 : (1 + h ^ 2) ^ 15 ≤ (1 + (1 / 1000000 : ℝ)) ^ 15 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 15
    have h2 : 16 * (1 + (1 / 1000000 : ℝ)) ^ 15 ≤ (161 / 10 : ℝ) := by norm_num
    nlinarith
  have hdiff := norm_sinh_div_sub_sinc_le hh0 hh1 hu
  have hdiff_a : ‖z - w‖ ≤ (1 / 8 : ℝ) * a ^ 2 + (11 / 60 : ℝ) * a ^ 2 * |γ| := by
    have hu_abs : |u| = a * |γ| := by dsimp [u]; rw [abs_mul, abs_of_pos ha0]
    have hrew : (1 / 2 : ℝ) * h ^ 2 + (11 / 30 : ℝ) * h * |u| =
        (1 / 8 : ℝ) * a ^ 2 + (11 / 60 : ℝ) * a ^ 2 * |γ| := by
      rw [hu_abs]; dsimp [h]; ring
    linarith
  have hρ_re : (1 / 2 : ℝ) ≤ ‖ρ‖ := by
    have h1 := Complex.abs_re_le_norm ρ
    have hre : ρ.re = 1 / 2 := by simp [ρ]
    rw [hre, abs_of_pos (by norm_num)] at h1
    exact h1
  have hρ_im : |γ| ≤ ‖ρ‖ := by
    have h1 := Complex.abs_im_le_norm ρ
    have him : ρ.im = γ := by simp [ρ]
    rw [him] at h1
    exact h1
  have hρ_pos : 0 < ‖ρ‖ := by linarith
  have hdiv_le : ((1 / 8 : ℝ) * a ^ 2 + (11 / 60 : ℝ) * a ^ 2 * |γ|) / ‖ρ‖ ≤
      (37 / 60 : ℝ) * a ^ 2 := by
    rw [div_le_iff₀ hρ_pos]
    by_cases hle1 : |γ| ≤ 1
    · nlinarith [sq_nonneg a]
    · push Not at hle1
      have h1 : (1 / 8 : ℝ) * a ^ 2 ≤ (1 / 8 : ℝ) * a ^ 2 * |γ| := by nlinarith [sq_nonneg a]
      nlinarith [sq_nonneg a]
  calc
    ‖z ^ 16 - w ^ 16‖ / ‖ρ‖
      ≤ (16 * (1 + h ^ 2) ^ 15 * ‖z - w‖) / ‖ρ‖ := div_le_div_of_nonneg_right h16 hρ_pos.le
    _ ≤ ((161 / 10 : ℝ) * ((1 / 8 : ℝ) * a ^ 2 + (11 / 60 : ℝ) * a ^ 2 * |γ|)) / ‖ρ‖ := by
        apply div_le_div_of_nonneg_right _ hρ_pos.le
        exact mul_le_mul hM15 hdiff_a (norm_nonneg _) (by norm_num)
    _ = (161 / 10 : ℝ) * (((1 / 8 : ℝ) * a ^ 2 + (11 / 60 : ℝ) * a ^ 2 * |γ|) / ‖ρ‖) := by ring
    _ ≤ (161 / 10 : ℝ) * ((37 / 60 : ℝ) * a ^ 2) :=
        mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
    _ ≤ 10 * a ^ 2 := by nlinarith [sq_nonneg a]

/- Elementary real inequalities for cutoff and error bounds -/

lemma log_div_le_of_exp_one_le {a x : ℝ} (ha : Real.exp 1 ≤ a) (hax : a ≤ x) :
    Real.log x / x ≤ Real.log a / a := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have ha_pos : 0 < a := lt_of_lt_of_le he_pos ha
  have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hax
  have hloga : 1 ≤ Real.log a := (Real.le_log_iff_exp_le ha_pos).mpr ha
  let g : ℝ → ℝ := fun u => (Real.log a / a) * u - Real.log u
  have hcont : ContinuousOn g (Set.Ici a) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu
    exact ((continuousAt_const.mul continuousAt_id).sub (Real.continuousAt_log hu_pos.ne')).continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Set.Ici a)) := by
    intro u hu
    rw [interior_Ici] at hu
    have hu_pos : 0 < u := lt_trans ha_pos hu
    exact (((differentiableAt_const _).mul differentiableAt_id).sub (Real.differentiableAt_log hu_pos.ne')).differentiableWithinAt
  have hderiv : ∀ u ∈ interior (Set.Ici a), 0 ≤ deriv g u := by
    intro u hu
    rw [interior_Ici] at hu
    have hu_pos : 0 < u := lt_trans ha_pos hu
    have hd : HasDerivAt g (Real.log a / a - u⁻¹) u := by
      have h1 : HasDerivAt (fun z : ℝ => (Real.log a / a) * z) (Real.log a / a) u := by
        simpa using (hasDerivAt_id u).const_mul (Real.log a / a)
      exact h1.sub (Real.hasDerivAt_log hu_pos.ne')
    rw [hd.deriv]
    have hinv : u⁻¹ ≤ a⁻¹ := inv_anti₀ ha_pos (le_of_lt hu)
    have h1a : a⁻¹ ≤ Real.log a / a := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right hloga ha_pos.le
    linarith
  have hmono : MonotoneOn g (Set.Ici a) := monotoneOn_of_deriv_nonneg (convex_Ici a) hcont hdiff hderiv
  have hle : g a ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hax hax
  have hga : g a = 0 := by
    dsimp [g]
    field_simp [ha_pos.ne']
    ring
  rw [hga] at hle
  dsimp [g] at hle
  rw [div_le_iff₀ hx_pos]
  linarith

lemma cutoff_le_T0 {x : ℝ} (hx_hi : x ≤ Real.exp 40 * Real.exp (1 / 1000)) :
    2400 * Real.sqrt x ≤ (3 * 10 ^ 12 : ℝ) := by
  have hsq : Real.sqrt x ≤ Real.exp 20 * Real.exp (1 / 2000) := by
    rw [Real.sqrt_le_left (by positivity)]
    calc
      x ≤ Real.exp 40 * Real.exp (1 / 1000) := hx_hi
      _ = (Real.exp 20 * Real.exp (1 / 2000)) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        norm_num
  have he20 : Real.exp 20 ≤ (5 * 10 ^ 8 : ℝ) := by
    have he1 : Real.exp 1 ≤ (272 / 100 : ℝ) :=
      le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    rw [show Real.exp 20 = (Real.exp 1) ^ 20 by simp [← Real.exp_nat_mul]]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1 20).trans (by norm_num)
  have he_sm : Real.exp (1 / 2000) ≤ (2 : ℝ) := by
    have h1 := OMA.FiroozbakhtPsiR1Helpers.exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ 1 / 2000) (by norm_num)
    linarith
  have hprod : Real.exp 20 * Real.exp (1 / 2000) ≤ (10 ^ 9 : ℝ) := by
    nlinarith [Real.exp_pos (1 / 2000)]
  nlinarith

lemma log_T0_le_30 : Real.log (3 * 10 ^ 12 : ℝ) ≤ 30 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 :=
    le_of_lt ((by norm_num : (27 / 10 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9)
  have hpow : (27 / 10 : ℝ) ^ 30 ≤ Real.exp 30 := by
    rw [show Real.exp 30 = (Real.exp 1) ^ 30 by simp [← Real.exp_nat_mul]]
    exact pow_le_pow_left₀ (by norm_num) he1 30
  exact (by norm_num : (3 * 10 ^ 12 : ℝ) ≤ (27 / 10 : ℝ) ^ 30).trans hpow

/- Dyadic tail bound on `2400 * √x < |ρ.im| ≤ 3 * 10^12` -/

lemma tail_mid_sum_le
    (h1 : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ (3 * 10 ^ 12 : ℝ) →
      ρ.re = 1 / 2)
    (h2 : ∀ u : ℝ, (10 ^ 5 : ℝ) ≤ u →
      Summable (fun ρ : ℂ => if |ρ.im| ≤ u then
        (if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
          ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) else 0) ∧
      (∑' ρ : ℂ, if |ρ.im| ≤ u then
        (if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
          ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) else 0) ≤ u * Real.log u)
    {x : ℝ} (hx_lo : 9990 ≤ x) (hx_hi : x ≤ Real.exp 40 * Real.exp (1 / 1000)) :
    let δ : ℝ := 1 / (50 * Real.sqrt x)
    let m : ℂ → ℝ := fun ρ => if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
      ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0
    let zterm : ℂ → ℂ := fun ρ => (m ρ : ℂ) * (((x : ℂ) ^ ρ) / ρ) *
      (Complex.sinh (((δ / 16 : ℝ) : ℂ) * ρ) / (((δ / 16 : ℝ) : ℂ) * ρ)) ^ 16
    (∑' ρ : ℂ, if 2400 * Real.sqrt x < |ρ.im| ∧ |ρ.im| ≤ (3 * 10 ^ 12 : ℝ) then ‖zterm ρ‖ else 0) ≤
      (1 / 100000 : ℝ) * Real.sqrt x := by
  intro δ m zterm
  let Tx : ℝ := 2400 * Real.sqrt x
  let T0 : ℝ := 3 * 10 ^ 12
  let a : ℝ := δ / 16
  have hx_pos : 0 < x := by linarith
  have hsq_ge : (99 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx_pos.le]; norm_num; linarith
  have hsq_pos : 0 < Real.sqrt x := by linarith
  have hTx_ge : (10 ^ 5 : ℝ) ≤ Tx := by dsimp [Tx]; linarith
  have hTx_pos : 0 < Tx := by linarith
  have hTx_le_T0 : Tx ≤ T0 := cutoff_le_T0 hx_hi
  have ha_eq : a = 1 / (800 * Real.sqrt x) := by dsimp [a, δ]; ring
  have ha_pos : 0 < a := by rw [ha_eq]; positivity
  have ha_le : a ≤ 1 / 10000 := by
    rw [ha_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have haTx : a * Tx = 3 := by
    rw [ha_eq]; dsimp [Tx]; field_simp [hsq_pos.ne']; ring
  have hlog2_le : Real.log 2 ≤ Real.log Tx :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlogTx_le : Real.log Tx ≤ 30 :=
    (Real.log_le_log hTx_pos hTx_le_T0).trans log_T0_le_30
  have hpt_bd : ∀ ρ : ℂ, Tx < |ρ.im| → |ρ.im| ≤ T0 →
      ‖zterm ρ‖ ≤ m ρ * Real.sqrt x * ((101 / 100 : ℝ) / a) ^ 16 / |ρ.im| ^ 17 := by
    intro ρ hgt hle
    by_cases hzero : riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1
    · have hre : ρ.re = 1 / 2 := h1 ρ hzero.1 hzero.2.1 hzero.2.2 hle
      have him_pos : 0 < |ρ.im| := lt_trans hTx_pos hgt
      have hρ_im_le : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
      have hρ_pos : 0 < ‖ρ‖ := lt_of_lt_of_le him_pos hρ_im_le
      have hmult_nn : 0 ≤ m ρ := by dsimp [m]; rw [if_pos hzero]; positivity
      have hcpow : ‖(x : ℂ) ^ ρ‖ = Real.sqrt x := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hre, Real.sqrt_eq_rpow]
      have hdiv_ρ : ‖((x : ℂ) ^ ρ) / ρ‖ ≤ Real.sqrt x / |ρ.im| := by
        rw [norm_div, hcpow]
        exact div_le_div_of_nonneg_left hsq_pos.le him_pos hρ_im_le
      have hre_aρ : ((a : ℂ) * ρ).re = a / 2 := by
        simp [Complex.mul_re, hre]; ring
      have hcosh : Real.cosh (((a : ℂ) * ρ).re) ≤ (101 / 100 : ℝ) := by
        rw [hre_aρ]
        have h1' := OMA.FiroozbakhtPsiR1Helpers.cosh_le_one_add_three_sq (by positivity : 0 ≤ a / 2) (by linarith)
        nlinarith
      have hsinh : ‖Complex.sinh ((a : ℂ) * ρ)‖ ≤ (101 / 100 : ℝ) :=
        (OMA.FiroozbakhtPsiR1Helpers.norm_complex_sinh_le_cosh_re _).trans hcosh
      have hden_ge : a * |ρ.im| ≤ ‖(a : ℂ) * ρ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
        exact mul_le_mul_of_nonneg_left hρ_im_le ha_pos.le
      have hden_pos : 0 < a * |ρ.im| := mul_pos ha_pos him_pos
      have hfac1 : ‖Complex.sinh ((a : ℂ) * ρ) / ((a : ℂ) * ρ)‖ ≤ ((101 / 100 : ℝ) / a) / |ρ.im| := by
        rw [norm_div]
        calc
          ‖Complex.sinh ((a : ℂ) * ρ)‖ / ‖(a : ℂ) * ρ‖
            ≤ (101 / 100 : ℝ) / ‖(a : ℂ) * ρ‖ :=
              div_le_div_of_nonneg_right hsinh (lt_of_lt_of_le hden_pos hden_ge).le
          _ ≤ (101 / 100 : ℝ) / (a * |ρ.im|) :=
              div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ge
          _ = ((101 / 100 : ℝ) / a) / |ρ.im| := by field_simp [ha_pos.ne', him_pos.ne']
      have hkf : ‖(Complex.sinh ((a : ℂ) * ρ) / ((a : ℂ) * ρ)) ^ 16‖ ≤
          (((101 / 100 : ℝ) / a) / |ρ.im|) ^ 16 := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hfac1 16
      have hnorm : ‖zterm ρ‖ = m ρ * ‖((x : ℂ) ^ ρ) / ρ‖ *
          ‖(Complex.sinh ((a : ℂ) * ρ) / ((a : ℂ) * ρ)) ^ 16‖ := by
        dsimp [zterm, a]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hmult_nn]
      rw [hnorm]
      calc
        m ρ * ‖((x : ℂ) ^ ρ) / ρ‖ * ‖(Complex.sinh ((a : ℂ) * ρ) / ((a : ℂ) * ρ)) ^ 16‖
          ≤ m ρ * (Real.sqrt x / |ρ.im|) * (((101 / 100 : ℝ) / a) / |ρ.im|) ^ 16 := by gcongr
        _ = m ρ * Real.sqrt x * ((101 / 100 : ℝ) / a) ^ 16 / |ρ.im| ^ 17 := by
            rw [div_pow]; field_simp [him_pos.ne']
    · have hz : m ρ = 0 := by dsimp [m]; rw [if_neg hzero]
      simp [zterm, hz]
  let C : ℝ := Real.sqrt x * ((101 / 100 : ℝ) / a) ^ 16
  have hC_nn : 0 ≤ C := by positivity
  have htsum_bd :
      (∑' ρ : ℂ, if Tx < |ρ.im| ∧ |ρ.im| ≤ T0 then ‖zterm ρ‖ else 0) ≤
        C * (6 * Real.log Tx / Tx ^ 16) := by
    refine Real.tsum_le_of_sum_le (fun ρ => by split_ifs <;> positivity) (fun s => ?_)
    have hexN : ∃ N : ℕ, ∀ ρ ∈ s, |ρ.im| ≤ (2 : ℝ) ^ N * Tx := by
      by_cases hs : s.Nonempty
      · let M := (s.image (fun ρ => |ρ.im|)).max' (hs.image _)
        obtain ⟨N, hN⟩ := exists_nat_gt (M / Tx)
        refine ⟨N, fun ρ hρ => ?_⟩
        have hρM : |ρ.im| ≤ M :=
          Finset.le_max' (s.image (fun ρ : ℂ => |ρ.im|)) |ρ.im|
            (Finset.mem_image_of_mem (fun ρ : ℂ => |ρ.im|) hρ)
        have h2N : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
        have hM : M < (N : ℝ) * Tx := (div_lt_iff₀ hTx_pos).mp hN
        have hNT : (N : ℝ) * Tx ≤ (2 : ℝ) ^ N * Tx := mul_le_mul_of_nonneg_right h2N hTx_pos.le
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        exact ⟨0, by simp [hs]⟩
    obtain ⟨N, hN⟩ := hexN
    have hpart :
        ∑ ρ ∈ s, (if Tx < |ρ.im| ∧ |ρ.im| ≤ T0 then ‖zterm ρ‖ else 0) ≤
          ∑ n ∈ Finset.range N,
            ∑ ρ ∈ s, (if (2 : ℝ) ^ n * Tx < |ρ.im| ∧ |ρ.im| ≤ (2 : ℝ) ^ (n + 1) * Tx ∧ |ρ.im| ≤ T0
              then ‖zterm ρ‖ else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      by_cases hgt : Tx < |ρ.im| ∧ |ρ.im| ≤ T0
      · rw [if_pos hgt]
        have hleN : |ρ.im| ≤ (2 : ℝ) ^ N * Tx := hN ρ hρ
        have hexk : ∀ M : ℕ, |ρ.im| ≤ (2 : ℝ) ^ M * Tx →
            ∃ k < M, (2 : ℝ) ^ k * Tx < |ρ.im| ∧ |ρ.im| ≤ (2 : ℝ) ^ (k + 1) * Tx := by
          intro M
          induction M with
          | zero => intro h0; simp at h0; linarith [hgt.1]
          | succ j ihj =>
            intro hsj
            by_cases hmid : (2 : ℝ) ^ j * Tx < |ρ.im|
            · exact ⟨j, Nat.lt_succ_self j, hmid, hsj⟩
            · push Not at hmid
              obtain ⟨k, hk, h1', h2'⟩ := ihj hmid
              exact ⟨k, Nat.lt_succ_of_lt hk, h1', h2'⟩
        obtain ⟨k, hkN, hk1, hk2⟩ := hexk N hleN
        have hmem : k ∈ Finset.range N := Finset.mem_range.mpr hkN
        calc
          ‖zterm ρ‖
            = if (2 : ℝ) ^ k * Tx < |ρ.im| ∧ |ρ.im| ≤ (2 : ℝ) ^ (k + 1) * Tx ∧ |ρ.im| ≤ T0
                then ‖zterm ρ‖ else 0 := (if_pos ⟨hk1, hk2, hgt.2⟩).symm
          _ ≤ ∑ n ∈ Finset.range N,
                if (2 : ℝ) ^ n * Tx < |ρ.im| ∧ |ρ.im| ≤ (2 : ℝ) ^ (n + 1) * Tx ∧ |ρ.im| ≤ T0
                then ‖zterm ρ‖ else 0 :=
              Finset.single_le_sum
                (f := fun n => if (2 : ℝ) ^ n * Tx < |ρ.im| ∧ |ρ.im| ≤ (2 : ℝ) ^ (n + 1) * Tx ∧ |ρ.im| ≤ T0
                  then ‖zterm ρ‖ else 0)
                (fun _ _ => by split_ifs <;> positivity) hmem
      · rw [if_neg hgt]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hshell : ∀ n ∈ Finset.range N,
        (∑ ρ ∈ s, if (2 : ℝ) ^ n * Tx < |ρ.im| ∧ |ρ.im| ≤ (2 : ℝ) ^ (n + 1) * Tx ∧ |ρ.im| ≤ T0
          then ‖zterm ρ‖ else 0) ≤
        C * (2 * Real.log Tx / Tx ^ 16) * (((n : ℝ) + 2) / ((2 : ℝ) ^ 16) ^ n) := by
      intro n _
      let u : ℝ := (2 : ℝ) ^ (n + 1) * Tx
      have hu_ge : (10 ^ 5 : ℝ) ≤ u := by
        dsimp [u]
        have h1' : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      obtain ⟨hsum_u, hcnt_u⟩ := h2 u hu_ge
      have hterm_le : ∀ ρ ∈ s,
          (if (2 : ℝ) ^ n * Tx < |ρ.im| ∧ |ρ.im| ≤ u ∧ |ρ.im| ≤ T0 then ‖zterm ρ‖ else 0) ≤
          (C / ((2 : ℝ) ^ n * Tx) ^ 17) * (if |ρ.im| ≤ u then m ρ else 0) := by
        intro ρ _
        by_cases hcond : (2 : ℝ) ^ n * Tx < |ρ.im| ∧ |ρ.im| ≤ u ∧ |ρ.im| ≤ T0
        · rw [if_pos hcond, if_pos hcond.2.1]
          have hpos_lo : 0 < (2 : ℝ) ^ n * Tx := by positivity
          have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          have hTx_lt : Tx < |ρ.im| := lt_of_le_of_lt (by nlinarith) hcond.1
          have hbd := hpt_bd ρ hTx_lt hcond.2.2
          have hpow_le : ((2 : ℝ) ^ n * Tx) ^ 17 ≤ |ρ.im| ^ 17 :=
            pow_le_pow_left₀ hpos_lo.le hcond.1.le 17
          have hmult_nn : 0 ≤ m ρ := by dsimp [m]; split_ifs <;> positivity
          calc
            ‖zterm ρ‖ ≤ m ρ * Real.sqrt x * ((101 / 100 : ℝ) / a) ^ 16 / |ρ.im| ^ 17 := hbd
            _ = (C * m ρ) / |ρ.im| ^ 17 := by dsimp [C]; ring
            _ ≤ (C * m ρ) / ((2 : ℝ) ^ n * Tx) ^ 17 :=
              div_le_div_of_nonneg_left (mul_nonneg hC_nn hmult_nn) (by positivity) hpow_le
            _ = (C / ((2 : ℝ) ^ n * Tx) ^ 17) * m ρ := by ring
        · rw [if_neg hcond]
          have hmult_nn : 0 ≤ (if |ρ.im| ≤ u then m ρ else 0) := by
            dsimp [m]; split_ifs <;> positivity
          exact mul_nonneg (by positivity) hmult_nn
      have hsum1 :
          (∑ ρ ∈ s, if (2 : ℝ) ^ n * Tx < |ρ.im| ∧ |ρ.im| ≤ u ∧ |ρ.im| ≤ T0 then ‖zterm ρ‖ else 0) ≤
            (C / ((2 : ℝ) ^ n * Tx) ^ 17) * ∑ ρ ∈ s, (if |ρ.im| ≤ u then m ρ else 0) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm_le
      have hsum2 : (∑ ρ ∈ s, if |ρ.im| ≤ u then m ρ else 0) ≤ u * Real.log u := by
        have hle := hsum_u.sum_le_tsum s (fun ρ _ => by split_ifs <;> positivity)
        exact hle.trans hcnt_u
      have hlogu : Real.log u ≤ ((n : ℝ) + 2) * Real.log Tx := by
        dsimp [u]
        rw [Real.log_mul (by positivity) hTx_pos.ne', Real.log_pow]
        push_cast
        nlinarith [hlog2_le]
      have hprod : u * Real.log u ≤ (2 : ℝ) ^ (n + 1) * Tx * (((n : ℝ) + 2) * Real.log Tx) :=
        mul_le_mul_of_nonneg_left hlogu (by positivity)
      calc
        (∑ ρ ∈ s, if (2 : ℝ) ^ n * Tx < |ρ.im| ∧ |ρ.im| ≤ u ∧ |ρ.im| ≤ T0 then ‖zterm ρ‖ else 0)
          ≤ (C / ((2 : ℝ) ^ n * Tx) ^ 17) * (u * Real.log u) :=
            hsum1.trans (mul_le_mul_of_nonneg_left hsum2 (by positivity))
        _ ≤ (C / ((2 : ℝ) ^ n * Tx) ^ 17) * ((2 : ℝ) ^ (n + 1) * Tx * (((n : ℝ) + 2) * Real.log Tx)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = C * (2 * Real.log Tx / Tx ^ 16) * (((n : ℝ) + 2) / ((2 : ℝ) ^ 16) ^ n) := by
            have h16n : (2 : ℝ) ^ (16 * n) * (2 : ℝ) ^ n = (2 : ℝ) ^ (17 * n) := by
              rw [← pow_add]; congr 1; ring
            have h2p : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := pow_succ (2 : ℝ) n
            have h17 : ((2 : ℝ) ^ n * Tx) ^ 17 = (2 : ℝ) ^ (17 * n) * Tx ^ 17 := by
              rw [mul_pow, ← pow_mul, mul_comm n 17]
            have h16 : ((2 : ℝ) ^ 16) ^ n = (2 : ℝ) ^ (16 * n) := by rw [← pow_mul]
            rw [h17, h16, h2p]
            field_simp [hTx_pos.ne']
            rw [← h16n]
            ring
    calc
      ∑ ρ ∈ s, (if Tx < |ρ.im| ∧ |ρ.im| ≤ T0 then ‖zterm ρ‖ else 0)
        ≤ ∑ n ∈ Finset.range N,
            C * (2 * Real.log Tx / Tx ^ 16) * (((n : ℝ) + 2) / ((2 : ℝ) ^ 16) ^ n) :=
          hpart.trans (Finset.sum_le_sum hshell)
      _ = C * (2 * Real.log Tx / Tx ^ 16) *
            ∑ n ∈ Finset.range N, (((n : ℝ) + 2) / ((2 : ℝ) ^ 16) ^ n) := by
          rw [← Finset.mul_sum]
      _ ≤ C * (2 * Real.log Tx / Tx ^ 16) * 3 := by
          have hlogTx_nn : 0 ≤ Real.log Tx := Real.log_nonneg (by linarith)
          exact mul_le_mul_of_nonneg_left (OMA.FiroozbakhtPsiR1Helpers.dyadic_linear_sum_le N) (by positivity)
      _ = C * (6 * Real.log Tx / Tx ^ 16) := by ring
  have hC_simp : C * (6 * Real.log Tx / Tx ^ 16) =
      Real.sqrt x * ((101 / 300 : ℝ) ^ 16 * (6 * Real.log Tx)) := by
    dsimp [C]
    have hpow : ((101 / 100 : ℝ) / a) ^ 16 / Tx ^ 16 = (101 / 300 : ℝ) ^ 16 := by
      rw [← div_pow]
      congr 1
      field_simp [ha_pos.ne', hTx_pos.ne']
      linarith [haTx]
    calc
      Real.sqrt x * ((101 / 100 : ℝ) / a) ^ 16 * (6 * Real.log Tx / Tx ^ 16)
        = Real.sqrt x * ((((101 / 100 : ℝ) / a) ^ 16 / Tx ^ 16) * (6 * Real.log Tx)) := by ring
      _ = Real.sqrt x * ((101 / 300 : ℝ) ^ 16 * (6 * Real.log Tx)) := by rw [hpow]
  have hnum : (101 / 300 : ℝ) ^ 16 * (6 * Real.log Tx) ≤ (1 / 100000 : ℝ) := by
    have h1' : (101 / 300 : ℝ) ^ 16 * (6 * 30) ≤ (1 / 100000 : ℝ) := by norm_num
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 101 / 300) 16]
  calc
    (∑' ρ : ℂ, if Tx < |ρ.im| ∧ |ρ.im| ≤ T0 then ‖zterm ρ‖ else 0)
      ≤ C * (6 * Real.log Tx / Tx ^ 16) := htsum_bd
    _ = Real.sqrt x * ((101 / 300 : ℝ) ^ 16 * (6 * Real.log Tx)) := hC_simp
    _ ≤ (1 / 100000 : ℝ) * Real.sqrt x := by nlinarith

/- Conjugate pairing of the critical-line real-kernel sum -/

lemma real_part_x_cpow_div {x γ : ℝ} (hx : 0 < x) :
    (((x : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)) /
      (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)).re =
    Real.sqrt x * ((γ * Real.sin (γ * Real.log x) + (1 / 2 : ℝ) * Real.cos (γ * Real.log x)) /
      (γ ^ 2 + 1 / 4)) := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hxC, ← Complex.ofReal_log hx.le]
  have hexp_eq : Complex.exp (((Real.log x : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)) =
      ((Real.sqrt x : ℝ) : ℂ) *
        (((Real.cos (γ * Real.log x) : ℝ) : ℂ) + ((Real.sin (γ * Real.log x) : ℝ) : ℂ) * Complex.I) := by
    have harg : ((Real.log x : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) =
        ((Real.log x / 2 : ℝ) : ℂ) + ((γ * Real.log x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hsq : Real.exp (Real.log x / 2) = Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]; ring_nf
    rw [hsq]
  rw [hexp_eq, Complex.div_re]
  have hnormSq : Complex.normSq (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) = γ ^ 2 + 1 / 4 := by
    rw [Complex.normSq_apply]
    simp
    ring
  rw [hnormSq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, zero_mul, add_zero, mul_one, zero_add]
  ring

lemma finite_zeros_in_box (T : ℝ) :
    {ρ : ℂ | |ρ.im| ≤ T ∧ riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}.Finite := by
  let S : Set ℂ := Metric.closedBall (0 : ℂ) (|T| + 2)
  have hsub : {ρ : ℂ | |ρ.im| ≤ T ∧ riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} ⊆
      S ∩ riemannZetaZeros := by
    intro ρ ⟨him, hz, h0, h1⟩
    refine ⟨?_, hz⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre_abs : |ρ.re| ≤ 1 := by rw [abs_of_pos h0]; exact h1.le
    have him_abs : |ρ.im| ≤ |T| := him.trans (le_abs_self T)
    have hnorm := Complex.norm_le_abs_re_add_abs_im ρ
    linarith
  exact ((isCompact_closedBall (0 : ℂ) (|T| + 2)).inter_riemannZetaZeros_finite).subset hsub

lemma sum_real_kernel_eq_two_mul_pos
    (h1 : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ (3 * 10 ^ 12 : ℝ) →
      ρ.re = 1 / 2)
    {x : ℝ} (hx_lo : 9990 ≤ x) (hx_hi : x ≤ Real.exp 40 * Real.exp (1 / 1000)) :
    let Tx : ℝ := 2400 * Real.sqrt x
    let a : ℝ := 1 / (800 * Real.sqrt x)
    let m : ℂ → ℝ := fun ρ => if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
      ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0
    let rterm : ℂ → ℂ := fun ρ =>
      (m ρ : ℂ) * (((x : ℂ) ^ ρ) / ρ) * ((Real.sin (a * ρ.im) / (a * ρ.im) : ℝ) : ℂ) ^ 16
    (∑' ρ : ℂ, if |ρ.im| ≤ Tx then rterm ρ else 0).re =
      (2 * Real.sqrt x) *
        ∑' γ : ℝ,
          if 0 < γ ∧ γ ≤ Tx then
            (if riemannZeta (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) = 0 then
                ((analyticOrderAt riemannZeta (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)).toNat : ℝ) else 0) *
              ((γ * Real.sin (γ * Real.log x) + (1 / 2 : ℝ) * Real.cos (γ * Real.log x)) / (γ ^ 2 + 1 / 4)) *
              (Real.sin (γ / (800 * Real.sqrt x)) / (γ / (800 * Real.sqrt x))) ^ 16
          else 0 := by
  intro Tx a m rterm
  have hx_pos : 0 < x := by linarith
  have hTx_le : Tx ≤ (3 * 10 ^ 12 : ℝ) := cutoff_le_T0 hx_hi
  have hfinC : (Function.support (fun ρ : ℂ => if |ρ.im| ≤ Tx then rterm ρ else 0)).Finite := by
    refine (finite_zeros_in_box Tx).subset fun ρ hρ => ?_
    rw [Function.mem_support] at hρ
    by_contra hnot
    apply hρ
    by_cases hle : |ρ.im| ≤ Tx
    · have hnz : ¬ (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1) := fun h => hnot ⟨hle, h⟩
      simp [rterm, m, hle, hnz]
    · simp [hle]
  let S : Finset ℂ := hfinC.toFinset
  have htsumC : (∑' ρ : ℂ, if |ρ.im| ≤ Tx then rterm ρ else 0) =
      ∑ ρ ∈ S, (if |ρ.im| ≤ Tx then rterm ρ else 0) :=
    tsum_eq_sum fun ρ hρ => by
      by_contra hne
      exact hρ (hfinC.mem_toFinset.mpr hne)
  rw [htsumC, Complex.re_sum]
  let Spos : Finset ℝ := (S.filter fun ρ => 0 < ρ.im).image Complex.im
  let gR : ℝ → ℝ := fun γ =>
    if 0 < γ ∧ γ ≤ Tx then
      (if riemannZeta (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) = 0 then
          ((analyticOrderAt riemannZeta (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)).toNat : ℝ) else 0) *
        ((γ * Real.sin (γ * Real.log x) + (1 / 2 : ℝ) * Real.cos (γ * Real.log x)) / (γ ^ 2 + 1 / 4)) *
        (Real.sin (γ / (800 * Real.sqrt x)) / (γ / (800 * Real.sqrt x))) ^ 16
    else 0
  have hsupp_gR : ∀ γ : ℝ, γ ∉ Spos → gR γ = 0 := by
    intro γ hγ
    by_contra hne
    apply hγ
    by_cases hcond : 0 < γ ∧ γ ≤ Tx
    · dsimp [gR] at hne
      rw [if_pos hcond] at hne
      by_cases hz : riemannZeta (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) = 0
      · rw [if_pos hz] at hne
        let ρ : ℂ := ((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I
        have hρ_re : ρ.re = 1 / 2 := by simp [ρ]
        have hρ_im : ρ.im = γ := by simp [ρ]
        have hρ_abs : |ρ.im| ≤ Tx := by rw [hρ_im, abs_of_pos hcond.1]; exact hcond.2
        have hρ_mem : ρ ∈ S := by
          rw [Set.Finite.mem_toFinset, Function.mem_support]
          intro h0
          rw [if_pos hρ_abs] at h0
          have hre0 := congrArg Complex.re h0
          have hrterm_re : (rterm ρ).re =
              Real.sqrt x *
                (((analyticOrderAt riemannZeta ρ).toNat : ℝ) *
                  ((γ * Real.sin (γ * Real.log x) + (1 / 2 : ℝ) * Real.cos (γ * Real.log x)) / (γ ^ 2 + 1 / 4)) *
                  (Real.sin (γ / (800 * Real.sqrt x)) / (γ / (800 * Real.sqrt x))) ^ 16) := by
            have hm_eq : m ρ = ((analyticOrderAt riemannZeta ρ).toNat : ℝ) := by
              dsimp [m]; rw [if_pos ⟨hz, by linarith, by linarith⟩]
            have ha_gam : a * ρ.im = γ / (800 * Real.sqrt x) := by
              rw [hρ_im]; dsimp [a]; ring
            dsimp [rterm]
            rw [hm_eq, ha_gam, ← Complex.ofReal_pow, mul_assoc, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, mul_zero, sub_zero, real_part_x_cpow_div hx_pos]
            ring
          rw [hrterm_re] at hre0
          have hsq_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
          exact hne ((mul_eq_zero.mp hre0).resolve_left hsq_ne)
        exact Finset.mem_image.mpr ⟨ρ, Finset.mem_filter.mpr ⟨hρ_mem, by rw [hρ_im]; exact hcond.1⟩, hρ_im⟩
      · rw [if_neg hz] at hne
        simp at hne
    · dsimp [gR] at hne
      rw [if_neg hcond] at hne
      exact absurd rfl hne
  rw [tsum_eq_sum (s := Spos) hsupp_gR]
  let embPos : ℝ → ℂ := fun γ => ((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I
  let embNeg : ℝ → ℂ := fun γ => ((1 / 2 : ℝ) : ℂ) + ((-γ : ℝ) : ℂ) * Complex.I
  let S1 : Finset ℂ := Spos.image embPos
  let S2 : Finset ℂ := Spos.image embNeg
  have hSpos_pos : ∀ γ ∈ Spos, 0 < γ := by
    intro γ hγ
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hγ
    exact (Finset.mem_filter.mp hρ).2
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro ρ h1' h2'
    obtain ⟨γ1, hγ1, rfl⟩ := Finset.mem_image.mp h1'
    obtain ⟨γ2, hγ2, heq⟩ := Finset.mem_image.mp h2'
    have him := congrArg Complex.im heq
    simp [embPos, embNeg] at him
    have := hSpos_pos γ1 hγ1
    have := hSpos_pos γ2 hγ2
    linarith
  have hsub : S ⊆ S1 ∪ S2 := by
    intro ρ hρ
    have hmem : ρ ∈ Function.support (fun z : ℂ => if |z.im| ≤ Tx then rterm z else 0) :=
      hfinC.mem_toFinset.mp hρ
    rw [Function.mem_support] at hmem
    have hle : |ρ.im| ≤ Tx := by
      by_contra hnot
      exact hmem (if_neg hnot)
    have hzero : riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 := by
      by_contra hnot
      exact hmem (by simp [rterm, m, hle, hnot])
    have hre : ρ.re = 1 / 2 := h1 ρ hzero.1 hzero.2.1 hzero.2.2 (hle.trans hTx_le)
    have him_ne : ρ.im ≠ 0 := im_ne_zero_of_nontrivial_zero hzero.1 hzero.2.1 hzero.2.2
    rcases lt_or_gt_of_ne him_ne with hlt | hgt
    · apply Finset.mem_union_right
      have hconj_in_S : starRingEnd ℂ ρ ∈ S := by
        rw [Set.Finite.mem_toFinset, Function.mem_support]
        have hcz : riemannZeta (starRingEnd ℂ ρ) = 0 := by rw [riemannZeta_conj, hzero.1, map_zero]
        have hcre : (starRingEnd ℂ ρ).re = 1 / 2 := by simp [hre]
        have hcim : (starRingEnd ℂ ρ).im = -ρ.im := by simp
        have hcle : |(starRingEnd ℂ ρ).im| ≤ Tx := by simpa [hcim] using hle
        rw [if_pos hcle]
        have horder : analyticOrderAt riemannZeta (starRingEnd ℂ ρ) = analyticOrderAt riemannZeta ρ :=
          analyticOrderAt_riemannZeta_conj (by intro h; have := congrArg Complex.re h; simp [hre] at this)
        have hconj_rterm : rterm (starRingEnd ℂ ρ) = starRingEnd ℂ (rterm ρ) := by
          have hm_eq : m (starRingEnd ℂ ρ) = m ρ := by
            dsimp [m]
            rw [if_pos ⟨hcz, by linarith, by linarith⟩, if_pos hzero, horder]
          have hcpow : (x : ℂ) ^ (starRingEnd ℂ ρ) = starRingEnd ℂ ((x : ℂ) ^ ρ) := by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
              ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hx_pos.le, Complex.conj_ofReal]
          have hsinc : Real.sin (a * (-ρ.im)) / (a * (-ρ.im)) = Real.sin (a * ρ.im) / (a * ρ.im) := by
            rw [mul_neg, Real.sin_neg, neg_div_neg_eq]
          dsimp [rterm]
          rw [hm_eq, hcpow, hsinc]
          simp only [map_mul, map_div₀, map_pow, Complex.conj_ofReal]
        rw [hconj_rterm]
        intro h0
        apply hmem
        rw [if_pos hle]
        exact (map_eq_zero (starRingEnd ℂ)).mp h0
      have hneg_in : -ρ.im ∈ Spos :=
        Finset.mem_image.mpr ⟨starRingEnd ℂ ρ, Finset.mem_filter.mpr ⟨hconj_in_S, by simp; linarith⟩, by simp⟩
      refine Finset.mem_image.mpr ⟨-ρ.im, hneg_in, ?_⟩
      apply Complex.ext <;> simp [embNeg, hre]
    · apply Finset.mem_union_left
      have him_in : ρ.im ∈ Spos :=
        Finset.mem_image.mpr ⟨ρ, Finset.mem_filter.mpr ⟨hρ, hgt⟩, rfl⟩
      refine Finset.mem_image.mpr ⟨ρ.im, him_in, ?_⟩
      apply Complex.ext <;> simp [embPos, hre]
  have hsum_eq :
      ∑ ρ ∈ S, (if |ρ.im| ≤ Tx then rterm ρ else 0).re =
        ∑ ρ ∈ S1 ∪ S2, (if |ρ.im| ≤ Tx then rterm ρ else 0).re := by
    refine Finset.sum_subset hsub fun ρ _ hnot => ?_
    have h0 : (if |ρ.im| ≤ Tx then rterm ρ else 0) = 0 := by
      by_contra hne
      exact hnot (hfinC.mem_toFinset.mpr hne)
    simp [h0]
  rw [hsum_eq, Finset.sum_union hdisj]
  have hinj1 : Set.InjOn embPos (Spos : Set ℝ) := by
    intro γ1 _ γ2 _ heq
    have := congrArg Complex.im heq
    simpa [embPos] using this
  have hinj2 : Set.InjOn embNeg (Spos : Set ℝ) := by
    intro γ1 _ γ2 _ heq
    have := congrArg Complex.im heq
    simp [embNeg] at this
    linarith
  rw [Finset.sum_image hinj1, Finset.sum_image hinj2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hγ_pos : 0 < γ := hSpos_pos γ hγ
  have hconj_eq : embNeg γ = starRingEnd ℂ (embPos γ) := by
    apply Complex.ext <;> simp [embNeg, embPos]
  have hneg_re : (if |(embNeg γ).im| ≤ Tx then rterm (embNeg γ) else 0).re =
      (if |(embPos γ).im| ≤ Tx then rterm (embPos γ) else 0).re := by
    have him1 : |(embNeg γ).im| = γ := by simp [embNeg, abs_of_pos hγ_pos]
    have him2 : |(embPos γ).im| = γ := by simp [embPos, abs_of_pos hγ_pos]
    rw [him1, him2]
    by_cases hle : γ ≤ Tx
    · rw [if_pos hle, if_pos hle, hconj_eq]
      have hre_pos : (embPos γ).re = 1 / 2 := by simp [embPos]
      have hne1 : embPos γ ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp [embPos] at this
      have hm_eq : m (starRingEnd ℂ (embPos γ)) = m (embPos γ) := by
        dsimp [m]
        have hz_iff : riemannZeta (starRingEnd ℂ (embPos γ)) = 0 ↔ riemannZeta (embPos γ) = 0 := by
          rw [riemannZeta_conj]; exact map_eq_zero (starRingEnd ℂ)
        have hre_c : (starRingEnd ℂ (embPos γ)).re = (embPos γ).re := by simp
        simp only [hz_iff, analyticOrderAt_riemannZeta_conj hne1]
      have hcpow : (x : ℂ) ^ (starRingEnd ℂ (embPos γ)) = starRingEnd ℂ ((x : ℂ) ^ (embPos γ)) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
          ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hx_pos.le, Complex.conj_ofReal]
      have hsinc : Real.sin (a * -(embPos γ).im) / (a * -(embPos γ).im) =
          Real.sin (a * (embPos γ).im) / (a * (embPos γ).im) := by
        rw [mul_neg, Real.sin_neg, neg_div_neg_eq]
      have hrc : rterm (starRingEnd ℂ (embPos γ)) = starRingEnd ℂ (rterm (embPos γ)) := by
        dsimp [rterm]
        rw [hm_eq, hcpow, hsinc]
        simp only [map_mul, map_div₀, map_pow, Complex.conj_ofReal]
      rw [hrc, Complex.conj_re]
    · rw [if_neg hle, if_neg hle]
  rw [hneg_re]
  have him2 : |(embPos γ).im| = γ := by simp [embPos, abs_of_pos hγ_pos]
  rw [him2]
  by_cases hle : γ ≤ Tx
  · rw [if_pos hle]
    dsimp [gR]
    rw [if_pos ⟨hγ_pos, hle⟩]
    have hre_pos : (embPos γ).re = 1 / 2 := by simp [embPos]
    have him_pos : (embPos γ).im = γ := by simp [embPos]
    have hm_val : m (embPos γ) =
        if riemannZeta (embPos γ) = 0 then ((analyticOrderAt riemannZeta (embPos γ)).toNat : ℝ) else 0 := by
      dsimp [m]
      by_cases hz : riemannZeta (embPos γ) = 0
      · rw [if_pos ⟨hz, by linarith, by linarith⟩, if_pos hz]
      · rw [if_neg (fun h => hz h.1), if_neg hz]
    have ha_gam : a * (embPos γ).im = γ / (800 * Real.sqrt x) := by
      rw [him_pos]; dsimp [a]; ring
    have hrterm_re : (rterm (embPos γ)).re =
        Real.sqrt x *
          ((if riemannZeta (embPos γ) = 0 then ((analyticOrderAt riemannZeta (embPos γ)).toNat : ℝ) else 0) *
            ((γ * Real.sin (γ * Real.log x) + (1 / 2 : ℝ) * Real.cos (γ * Real.log x)) / (γ ^ 2 + 1 / 4)) *
            (Real.sin (γ / (800 * Real.sqrt x)) / (γ / (800 * Real.sqrt x))) ^ 16) := by
      dsimp [rterm]
      rw [hm_val, ha_gam, ← Complex.ofReal_pow, mul_assoc, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      dsimp [embPos]
      rw [real_part_x_cpow_div hx_pos]
      ring
    rw [hrterm_re]
    ring
  · rw [if_neg hle]
    dsimp [gR]
    rw [if_neg (fun h => hle h.2)]
    simp

end OMA.FiroozbakhtH4R1Helpers

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1_H4_R1

open Real OMA.FiroozbakhtH4R1Helpers

/-- Finite Riemann Hypothesis up to height `3 * 10^12` (Platt-Trudgian 2021). -/
def H1 : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ (3 * 10 ^ 12 : ℝ) →
    ρ.re = 1 / 2

/-- Classical explicit zero-counting upper bound for `u ≥ 10^5`. -/
def H2 : Prop :=
  ∀ u : ℝ, (10 ^ 5 : ℝ) ≤ u →
    Summable (fun ρ : ℂ => if |ρ.im| ≤ u then
      (if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) else 0) ∧
    (∑' ρ : ℂ, if |ρ.im| ≤ u then
      (if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) else 0) ≤ u * Real.log u

/-- Purely real critical-line oscillatory zero-sum bound on medium range `9990 ≤ x ≤ 10^8`. -/
def H3 : Prop :=
  ∀ x : ℝ, 9990 ≤ x → x ≤ (10 ^ 8 : ℝ) →
    |2 * ∑' γ : ℝ,
      if 0 < γ ∧ γ ≤ 2400 * Real.sqrt x then
        (if riemannZeta (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) = 0 then
            ((analyticOrderAt riemannZeta (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)).toNat : ℝ) else 0) *
          ((γ * Real.sin (γ * Real.log x) + (1 / 2 : ℝ) * Real.cos (γ * Real.log x)) / (γ ^ 2 + 1 / 4)) *
          (Real.sin (γ / (800 * Real.sqrt x)) / (γ / (800 * Real.sqrt x))) ^ 16
      else 0| ≤ (945 / 1000 : ℝ)

/-- Purely real critical-line oscillatory zero-sum bound on large range `10^8 ≤ x ≤ exp 40 * exp (1/1000)`. -/
def H4 : Prop :=
  ∀ x : ℝ, (10 ^ 8 : ℝ) ≤ x → x ≤ Real.exp 40 * Real.exp (1 / 1000) →
    |2 * ∑' γ : ℝ,
      if 0 < γ ∧ γ ≤ 2400 * Real.sqrt x then
        (if riemannZeta (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) = 0 then
            ((analyticOrderAt riemannZeta (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)).toNat : ℝ) else 0) *
          ((γ * Real.sin (γ * Real.log x) + (1 / 2 : ℝ) * Real.cos (γ * Real.log x)) / (γ ^ 2 + 1 / 4)) *
          (Real.sin (γ / (800 * Real.sqrt x)) / (γ / (800 * Real.sqrt x))) ^ 16
      else 0| ≤ (9497 / 10000 : ℝ)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1.H4 := by
  intro h1 h2 h3 h4 x hx_lo hx_hi
  let δ : ℝ := 1 / (50 * Real.sqrt x)
  let a : ℝ := 1 / (800 * Real.sqrt x)
  let Tx : ℝ := 2400 * Real.sqrt x
  let T0 : ℝ := 3 * 10 ^ 12
  let m : ℂ → ℝ := fun ρ => if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
    ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0
  let zterm : ℂ → ℂ := fun ρ =>
    (m ρ : ℂ) * (((x : ℂ) ^ ρ) / ρ) *
      (Complex.sinh (((δ / 16 : ℝ) : ℂ) * ρ) / (((δ / 16 : ℝ) : ℂ) * ρ)) ^ 16
  let rterm : ℂ → ℂ := fun ρ =>
    (m ρ : ℂ) * (((x : ℂ) ^ ρ) / ρ) *
      ((Real.sin (a * ρ.im) / (a * ρ.im) : ℝ) : ℂ) ^ 16
  have hx_pos : 0 < x := by linarith
  have hsq_ge : (99 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx_pos.le]; norm_num; linarith
  have hsq_pos : 0 < Real.sqrt x := by linarith
  have hTx_ge : (10 ^ 5 : ℝ) ≤ Tx := by dsimp [Tx]; linarith
  have hTx_le : Tx ≤ T0 := cutoff_le_T0 hx_hi
  have ha_eq : δ / 16 = a := by dsimp [δ, a]; ring
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_le : a ≤ 1 / 10000 := by
    dsimp [a]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  -- Finite support of all truncated sums
  have hfin_T0 : (Function.support (fun ρ : ℂ => if |ρ.im| ≤ T0 then zterm ρ else 0)).Finite := by
    refine (finite_zeros_in_box T0).subset fun ρ hρ => ?_
    rw [Function.mem_support] at hρ
    by_contra hnot
    apply hρ
    by_cases hle : |ρ.im| ≤ T0
    · have hnz : ¬ (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1) := fun h => hnot ⟨hle, h⟩
      simp [zterm, m, hle, hnz]
    · simp [hle]
  have hfin_lo : (Function.support (fun ρ : ℂ => if |ρ.im| ≤ Tx then zterm ρ else 0)).Finite := by
    refine hfin_T0.subset fun ρ hρ => ?_
    rw [Function.mem_support] at hρ ⊢
    by_cases hle : |ρ.im| ≤ Tx
    · rw [if_pos hle] at hρ
      rw [if_pos (hle.trans hTx_le)]
      exact hρ
    · exfalso; exact hρ (if_neg hle)
  have hfin_hi : (Function.support (fun ρ : ℂ => if Tx < |ρ.im| ∧ |ρ.im| ≤ T0 then zterm ρ else 0)).Finite := by
    refine hfin_T0.subset fun ρ hρ => ?_
    rw [Function.mem_support] at hρ ⊢
    by_cases hc : Tx < |ρ.im| ∧ |ρ.im| ≤ T0
    · rw [if_pos hc] at hρ
      rw [if_pos hc.2]
      exact hρ
    · exfalso; exact hρ (if_neg hc)
  have hfin_r : (Function.support (fun ρ : ℂ => if |ρ.im| ≤ Tx then rterm ρ else 0)).Finite := by
    refine (finite_zeros_in_box Tx).subset fun ρ hρ => ?_
    rw [Function.mem_support] at hρ
    by_contra hnot
    apply hρ
    by_cases hle : |ρ.im| ≤ Tx
    · have hnz : ¬ (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1) := fun h => hnot ⟨hle, h⟩
      simp [rterm, m, hle, hnz]
    · simp [hle]
  have hsum_lo : Summable (fun ρ : ℂ => if |ρ.im| ≤ Tx then zterm ρ else 0) :=
    summable_of_ne_finset_zero (s := hfin_lo.toFinset) fun ρ hρ => by
      by_contra hne; exact hρ (hfin_lo.mem_toFinset.mpr hne)
  have hsum_hi : Summable (fun ρ : ℂ => if Tx < |ρ.im| ∧ |ρ.im| ≤ T0 then zterm ρ else 0) :=
    summable_of_ne_finset_zero (s := hfin_hi.toFinset) fun ρ hρ => by
      by_contra hne; exact hρ (hfin_hi.mem_toFinset.mpr hne)
  have hsum_hi_norm : Summable (fun ρ : ℂ => ‖if Tx < |ρ.im| ∧ |ρ.im| ≤ T0 then zterm ρ else 0‖) :=
    hsum_hi.norm
  have hsum_r : Summable (fun ρ : ℂ => if |ρ.im| ≤ Tx then rterm ρ else 0) :=
    summable_of_ne_finset_zero (s := hfin_r.toFinset) fun ρ hρ => by
      by_contra hne; exact hρ (hfin_r.mem_toFinset.mpr hne)
  -- Split `|ρ.im| ≤ T0` into `|ρ.im| ≤ Tx` and `Tx < |ρ.im| ≤ T0`
  have hsplit : (∑' ρ : ℂ, if |ρ.im| ≤ T0 then zterm ρ else 0) =
      (∑' ρ : ℂ, if |ρ.im| ≤ Tx then zterm ρ else 0) +
      (∑' ρ : ℂ, if Tx < |ρ.im| ∧ |ρ.im| ≤ T0 then zterm ρ else 0) := by
    rw [← hsum_lo.tsum_add hsum_hi]
    congr 1; funext ρ
    by_cases h1' : |ρ.im| ≤ Tx
    · rw [if_pos (h1'.trans hTx_le), if_pos h1', if_neg (fun h => not_lt.mpr h1' h.1), add_zero]
    · rw [if_neg h1', zero_add]
      by_cases h2' : |ρ.im| ≤ T0
      · rw [if_pos h2', if_pos ⟨lt_of_not_ge h1', h2'⟩]
      · rw [if_neg h2', if_neg (fun h => h2' h.2)]
  -- Tail bound on `Tx < |ρ.im| ≤ T0`
  have htail : |(∑' ρ : ℂ, if Tx < |ρ.im| ∧ |ρ.im| ≤ T0 then zterm ρ else 0).re| ≤
      (1 / 100000 : ℝ) * Real.sqrt x := by
    calc
      |(∑' ρ : ℂ, if Tx < |ρ.im| ∧ |ρ.im| ≤ T0 then zterm ρ else 0).re|
        ≤ ‖∑' ρ : ℂ, if Tx < |ρ.im| ∧ |ρ.im| ≤ T0 then zterm ρ else 0‖ := Complex.abs_re_le_norm _
      _ ≤ ∑' ρ : ℂ, ‖if Tx < |ρ.im| ∧ |ρ.im| ≤ T0 then zterm ρ else 0‖ :=
          norm_tsum_le_tsum_norm hsum_hi_norm
      _ = ∑' ρ : ℂ, (if Tx < |ρ.im| ∧ |ρ.im| ≤ T0 then ‖zterm ρ‖ else 0) := by
          congr 1; funext ρ; split_ifs <;> simp
      _ ≤ (1 / 100000 : ℝ) * Real.sqrt x := tail_mid_sum_le h1 h2 hx_lo hx_hi
  -- Kernel replacement error on `|ρ.im| ≤ Tx`
  obtain ⟨hsum_m, hcnt_m⟩ := h2 Tx hTx_ge
  have hker_pt : ∀ ρ : ℂ,
      ‖(if |ρ.im| ≤ Tx then zterm ρ else 0) - (if |ρ.im| ≤ Tx then rterm ρ else 0)‖ ≤
      (10 * a ^ 2 * Real.sqrt x) * (if |ρ.im| ≤ Tx then m ρ else 0) := by
    intro ρ
    by_cases hle : |ρ.im| ≤ Tx
    · rw [if_pos hle, if_pos hle, if_pos hle]
      by_cases hzero : riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1
      · have hre : ρ.re = 1 / 2 := h1 ρ hzero.1 hzero.2.1 hzero.2.2 (hle.trans hTx_le)
        have him_ne : ρ.im ≠ 0 := im_ne_zero_of_nontrivial_zero hzero.1 hzero.2.1 hzero.2.2
        have hρ_eq : ρ = ((1 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [hre]
        have hmult_nn : 0 ≤ m ρ := by dsimp [m]; rw [if_pos hzero]; positivity
        have hcpow : ‖(x : ℂ) ^ ρ‖ = Real.sqrt x := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hre, Real.sqrt_eq_rpow]
        have hfac : zterm ρ - rterm ρ =
            (m ρ : ℂ) * (((x : ℂ) ^ ρ) / ρ) *
              ((Complex.sinh ((a : ℂ) * ρ) / ((a : ℂ) * ρ)) ^ 16 -
                ((Real.sin (a * ρ.im) / (a * ρ.im) : ℝ) : ℂ) ^ 16) := by
          dsimp [zterm, rterm]; rw [ha_eq]; ring
        rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hmult_nn,
          norm_div, hcpow]
        have hk := kernel_diff_div_norm_le ha_pos ha_le him_ne
        rw [← hρ_eq] at hk
        have hrew : m ρ * (Real.sqrt x / ‖ρ‖) *
            ‖(Complex.sinh ((a : ℂ) * ρ) / ((a : ℂ) * ρ)) ^ 16 -
              ((Real.sin (a * ρ.im) / (a * ρ.im) : ℝ) : ℂ) ^ 16‖ =
            m ρ * Real.sqrt x *
              (‖(Complex.sinh ((a : ℂ) * ρ) / ((a : ℂ) * ρ)) ^ 16 -
                ((Real.sin (a * ρ.im) / (a * ρ.im) : ℝ) : ℂ) ^ 16‖ / ‖ρ‖) := by ring
        rw [hrew]
        have hmul := mul_le_mul_of_nonneg_left hk (mul_nonneg hmult_nn hsq_pos.le)
        linarith
      · have hz : m ρ = 0 := by dsimp [m]; rw [if_neg hzero]
        simp [zterm, rterm, hz]
    · rw [if_neg hle, if_neg hle, if_neg hle]
      simp
  have hker_err :
      |((∑' ρ : ℂ, if |ρ.im| ≤ Tx then zterm ρ else 0) -
        (∑' ρ : ℂ, if |ρ.im| ≤ Tx then rterm ρ else 0)).re| ≤
      (3 * Real.log Tx / (80 * Real.sqrt x)) * Real.sqrt x := by
    have hdiff_sum : (∑' ρ : ℂ, if |ρ.im| ≤ Tx then zterm ρ else 0) -
        (∑' ρ : ℂ, if |ρ.im| ≤ Tx then rterm ρ else 0) =
        ∑' ρ : ℂ, ((if |ρ.im| ≤ Tx then zterm ρ else 0) - (if |ρ.im| ≤ Tx then rterm ρ else 0)) :=
      (hsum_lo.tsum_sub hsum_r).symm
    rw [hdiff_sum]
    have hsum_diff_norm : Summable (fun ρ : ℂ =>
        ‖(if |ρ.im| ≤ Tx then zterm ρ else 0) - (if |ρ.im| ≤ Tx then rterm ρ else 0)‖) :=
      (hsum_lo.sub hsum_r).norm
    have h1' : |((∑' ρ : ℂ, ((if |ρ.im| ≤ Tx then zterm ρ else 0) -
        (if |ρ.im| ≤ Tx then rterm ρ else 0)))).re| ≤
        ∑' ρ : ℂ, (10 * a ^ 2 * Real.sqrt x) * (if |ρ.im| ≤ Tx then m ρ else 0) := by
      calc
        |((∑' ρ : ℂ, ((if |ρ.im| ≤ Tx then zterm ρ else 0) -
            (if |ρ.im| ≤ Tx then rterm ρ else 0)))).re|
          ≤ ‖∑' ρ : ℂ, ((if |ρ.im| ≤ Tx then zterm ρ else 0) -
              (if |ρ.im| ≤ Tx then rterm ρ else 0))‖ := Complex.abs_re_le_norm _
        _ ≤ ∑' ρ : ℂ, ‖(if |ρ.im| ≤ Tx then zterm ρ else 0) -
              (if |ρ.im| ≤ Tx then rterm ρ else 0)‖ := norm_tsum_le_tsum_norm hsum_diff_norm
        _ ≤ ∑' ρ : ℂ, (10 * a ^ 2 * Real.sqrt x) * (if |ρ.im| ≤ Tx then m ρ else 0) :=
            hsum_diff_norm.tsum_le_tsum hker_pt (hsum_m.mul_left _)
    rw [tsum_mul_left] at h1'
    have h2' : (10 * a ^ 2 * Real.sqrt x) * (∑' ρ : ℂ, if |ρ.im| ≤ Tx then m ρ else 0) ≤
        (10 * a ^ 2 * Real.sqrt x) * (Tx * Real.log Tx) :=
      mul_le_mul_of_nonneg_left hcnt_m (by positivity)
    have h3' : (10 * a ^ 2 * Real.sqrt x) * (Tx * Real.log Tx) =
        (3 * Real.log Tx / (80 * Real.sqrt x)) * Real.sqrt x := by
      dsimp [a, Tx]
      field_simp [hsq_pos.ne']
      ring
    linarith
  -- Conjugate-paired real-kernel sum
  have hr_eq := sum_real_kernel_eq_two_mul_pos h1 hx_lo hx_hi
  change (∑' ρ : ℂ, if |ρ.im| ≤ Tx then rterm ρ else 0).re = _ at hr_eq
  -- Combine all three bounds by case split on `x ≤ 10^8`
  have hmain_split :
      |(∑' ρ : ℂ, if |ρ.im| ≤ T0 then zterm ρ else 0).re| ≤
      |(∑' ρ : ℂ, if |ρ.im| ≤ Tx then rterm ρ else 0).re| +
      |((∑' ρ : ℂ, if |ρ.im| ≤ Tx then zterm ρ else 0) -
        (∑' ρ : ℂ, if |ρ.im| ≤ Tx then rterm ρ else 0)).re| +
      |(∑' ρ : ℂ, if Tx < |ρ.im| ∧ |ρ.im| ≤ T0 then zterm ρ else 0).re| := by
    rw [hsplit, Complex.add_re]
    have hsub_eq : (∑' ρ : ℂ, if |ρ.im| ≤ Tx then zterm ρ else 0).re =
        (∑' ρ : ℂ, if |ρ.im| ≤ Tx then rterm ρ else 0).re +
        ((∑' ρ : ℂ, if |ρ.im| ≤ Tx then zterm ρ else 0) -
          (∑' ρ : ℂ, if |ρ.im| ≤ Tx then rterm ρ else 0)).re := by
      rw [Complex.sub_re]; ring
    rw [hsub_eq]
    have t1 := abs_add_le
      ((∑' ρ : ℂ, if |ρ.im| ≤ Tx then rterm ρ else 0).re +
        ((∑' ρ : ℂ, if |ρ.im| ≤ Tx then zterm ρ else 0) -
          (∑' ρ : ℂ, if |ρ.im| ≤ Tx then rterm ρ else 0)).re)
      (∑' ρ : ℂ, if Tx < |ρ.im| ∧ |ρ.im| ≤ T0 then zterm ρ else 0).re
    have t2 := abs_add_le
      (∑' ρ : ℂ, if |ρ.im| ≤ Tx then rterm ρ else 0).re
      ((∑' ρ : ℂ, if |ρ.im| ≤ Tx then zterm ρ else 0) -
        (∑' ρ : ℂ, if |ρ.im| ≤ Tx then rterm ρ else 0)).re
    linarith
  change |(∑' ρ : ℂ, if |ρ.im| ≤ T0 then zterm ρ else 0).re| ≤ (19 / 20 : ℝ) * Real.sqrt x
  by_cases hmed : x ≤ (10 ^ 8 : ℝ)
  · have hosc : |(∑' ρ : ℂ, if |ρ.im| ≤ Tx then rterm ρ else 0).re| ≤
        (945 / 1000 : ℝ) * Real.sqrt x := by
      rw [hr_eq]
      have h3x := h3 x hx_lo hmed
      have hrew : (2 * Real.sqrt x) *
          (∑' γ : ℝ,
            if 0 < γ ∧ γ ≤ Tx then
              (if riemannZeta (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) = 0 then
                  ((analyticOrderAt riemannZeta (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)).toNat : ℝ) else 0) *
                ((γ * Real.sin (γ * Real.log x) + (1 / 2 : ℝ) * Real.cos (γ * Real.log x)) / (γ ^ 2 + 1 / 4)) *
                (Real.sin (γ / (800 * Real.sqrt x)) / (γ / (800 * Real.sqrt x))) ^ 16
            else 0) =
          Real.sqrt x * (2 * ∑' γ : ℝ,
            if 0 < γ ∧ γ ≤ Tx then
              (if riemannZeta (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) = 0 then
                  ((analyticOrderAt riemannZeta (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)).toNat : ℝ) else 0) *
                ((γ * Real.sin (γ * Real.log x) + (1 / 2 : ℝ) * Real.cos (γ * Real.log x)) / (γ ^ 2 + 1 / 4)) *
                (Real.sin (γ / (800 * Real.sqrt x)) / (γ / (800 * Real.sqrt x))) ^ 16
            else 0) := by ring
      rw [hrew, abs_mul, abs_of_pos hsq_pos]
      nlinarith
    have hk_med : 3 * Real.log Tx / (80 * Real.sqrt x) ≤ (49 / 10000 : ℝ) := by
      have he1_le : Real.exp 1 ≤ (237600 : ℝ) := by
        have := Real.exp_one_lt_d9
        linarith
      have hTx_lo : (237600 : ℝ) ≤ Tx := by dsimp [Tx]; linarith
      have hmono := log_div_le_of_exp_one_le he1_le hTx_lo
      have hlog_237600 : Real.log (237600 : ℝ) ≤ (125 / 10 : ℝ) := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have he1 : (271 / 100 : ℝ) ≤ Real.exp 1 :=
          le_of_lt ((by norm_num : (271 / 100 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9)
        have hpow : (271 / 100 : ℝ) ^ 25 ≤ Real.exp 25 := by
          rw [show Real.exp 25 = (Real.exp 1) ^ 25 by simp [← Real.exp_nat_mul]]
          exact pow_le_pow_left₀ (by norm_num) he1 25
        have hsq_exp : (237600 : ℝ) ^ 2 ≤ (Real.exp (125 / 10 : ℝ)) ^ 2 := by
          rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (125 / 10 : ℝ) = 25 by norm_num]
          exact (by norm_num : (237600 : ℝ) ^ 2 ≤ (271 / 100 : ℝ) ^ 25).trans hpow
        nlinarith [Real.exp_pos (125 / 10 : ℝ)]
      have hrew : 3 * Real.log Tx / (80 * Real.sqrt x) = 90 * (Real.log Tx / Tx) := by
        dsimp [Tx]; field_simp [hsq_pos.ne']; ring
      rw [hrew]
      have hstep : Real.log Tx / Tx ≤ (125 / 10 : ℝ) / 237600 :=
        hmono.trans (div_le_div_of_nonneg_right hlog_237600 (by norm_num))
      linarith
    have hk_med' : (3 * Real.log Tx / (80 * Real.sqrt x)) * Real.sqrt x ≤
        (49 / 10000 : ℝ) * Real.sqrt x :=
      mul_le_mul_of_nonneg_right hk_med hsq_pos.le
    calc
      |(∑' ρ : ℂ, if |ρ.im| ≤ T0 then zterm ρ else 0).re|
        ≤ |(∑' ρ : ℂ, if |ρ.im| ≤ Tx then rterm ρ else 0).re| +
            |((∑' ρ : ℂ, if |ρ.im| ≤ Tx then zterm ρ else 0) -
              (∑' ρ : ℂ, if |ρ.im| ≤ Tx then rterm ρ else 0)).re| +
            |(∑' ρ : ℂ, if Tx < |ρ.im| ∧ |ρ.im| ≤ T0 then zterm ρ else 0).re| := hmain_split
      _ ≤ (945 / 1000 : ℝ) * Real.sqrt x + (49 / 10000 : ℝ) * Real.sqrt x +
            (1 / 100000 : ℝ) * Real.sqrt x :=
          add_le_add (add_le_add hosc (hker_err.trans hk_med')) htail
      _ ≤ (19 / 20 : ℝ) * Real.sqrt x := by linarith only [hsq_pos]
  · push Not at hmed
    have hosc : |(∑' ρ : ℂ, if |ρ.im| ≤ Tx then rterm ρ else 0).re| ≤
        (9497 / 10000 : ℝ) * Real.sqrt x := by
      rw [hr_eq]
      have h4x := h4 x hmed.le hx_hi
      have hrew : (2 * Real.sqrt x) *
          (∑' γ : ℝ,
            if 0 < γ ∧ γ ≤ Tx then
              (if riemannZeta (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) = 0 then
                  ((analyticOrderAt riemannZeta (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)).toNat : ℝ) else 0) *
                ((γ * Real.sin (γ * Real.log x) + (1 / 2 : ℝ) * Real.cos (γ * Real.log x)) / (γ ^ 2 + 1 / 4)) *
                (Real.sin (γ / (800 * Real.sqrt x)) / (γ / (800 * Real.sqrt x))) ^ 16
            else 0) =
          Real.sqrt x * (2 * ∑' γ : ℝ,
            if 0 < γ ∧ γ ≤ Tx then
              (if riemannZeta (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I) = 0 then
                  ((analyticOrderAt riemannZeta (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I)).toNat : ℝ) else 0) *
                ((γ * Real.sin (γ * Real.log x) + (1 / 2 : ℝ) * Real.cos (γ * Real.log x)) / (γ ^ 2 + 1 / 4)) *
                (Real.sin (γ / (800 * Real.sqrt x)) / (γ / (800 * Real.sqrt x))) ^ 16
            else 0) := by ring
      rw [hrew, abs_mul, abs_of_pos hsq_pos]
      nlinarith
    have hsq_large : (10000 : ℝ) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) hx_pos.le]; norm_num; linarith
    have hlogTx_le : Real.log Tx ≤ 30 :=
      (Real.log_le_log (by linarith) hTx_le).trans log_T0_le_30
    have hk_large : 3 * Real.log Tx / (80 * Real.sqrt x) ≤ (2 / 10000 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hk_large' : (3 * Real.log Tx / (80 * Real.sqrt x)) * Real.sqrt x ≤
        (2 / 10000 : ℝ) * Real.sqrt x :=
      mul_le_mul_of_nonneg_right hk_large hsq_pos.le
    calc
      |(∑' ρ : ℂ, if |ρ.im| ≤ T0 then zterm ρ else 0).re|
        ≤ |(∑' ρ : ℂ, if |ρ.im| ≤ Tx then rterm ρ else 0).re| +
            |((∑' ρ : ℂ, if |ρ.im| ≤ Tx then zterm ρ else 0) -
              (∑' ρ : ℂ, if |ρ.im| ≤ Tx then rterm ρ else 0)).re| +
            |(∑' ρ : ℂ, if Tx < |ρ.im| ∧ |ρ.im| ≤ T0 then zterm ρ else 0).re| := hmain_split
      _ ≤ (9497 / 10000 : ℝ) * Real.sqrt x + (2 / 10000 : ℝ) * Real.sqrt x +
            (1 / 100000 : ℝ) * Real.sqrt x :=
          add_le_add (add_le_add hosc (hker_err.trans hk_large')) htail
      _ ≤ (19 / 20 : ℝ) * Real.sqrt x := by linarith only [hsq_pos]

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1_H4_R1
