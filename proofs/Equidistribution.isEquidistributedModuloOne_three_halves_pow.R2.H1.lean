import OMAReductions.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R2

-- Proof of Equidistribution.isEquidistributedModuloOne_three_halves_pow.R2.H1 (Weyl criterion)
-- Credit: @Cameron-Lyons

open scoped BigOperators Topology
open Filter MeasureTheory

namespace WeylEquidistributionCriterion

private def WeylCond (u : ℕ → ℝ) : Prop :=
  ∀ h : ℤ, h ≠ 0 →
    Tendsto (fun N : ℕ =>
      ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (u n : ℂ))) atTop (nhds 0)

private lemma weylCond_shift {u : ℕ → ℝ} (hu : WeylCond u) (α : ℝ) :
    WeylCond (fun n => u n + α) := by
  intro h hh
  have hmul : (fun N : ℕ =>
      ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u n + α : ℝ) : ℂ))) =
      (fun N : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (α : ℂ)) *
          (((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N,
            Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (u n : ℂ)))) := by
    ext N
    have hsum : ∑ n ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * ((u n + α : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (α : ℂ)) *
          ∑ n ∈ Finset.range N, Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (u n : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.ofReal_add, ← Complex.exp_add]
      congr 1; ring
    rw [hsum]; ring
  rw [hmul]
  simpa using (hu h hh).const_mul (Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (α : ℂ)))

private lemma coe_fract_addCircle (y : ℝ) :
    ((Int.fract y : ℝ) : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) := by
  rw [QuotientAddGroup.eq]
  exact ⟨⌊y⌋, by simp [← Int.self_sub_floor]⟩

private lemma integral_fourier_eq_zero (h : ℤ) (hh : h ≠ 0) :
    ∫ x in (0 : ℝ)..1, fourier (T := (1 : ℝ)) h (x : AddCircle (1 : ℝ)) = 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have h1 := fourierCoeff_eq_intervalIntegral (T := (1 : ℝ)) (f := fourier (T := (1 : ℝ)) h) 0 0
  simp only [neg_zero, fourier_zero, one_smul, zero_add, div_one] at h1
  rw [← h1]
  unfold fourierCoeff
  simp only [neg_zero, fourier_zero, one_smul]
  exact MeasureTheory.integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
    (fourier_add_half_inv_index hh zero_lt_one)

private lemma weyl_trig_poly {u : ℕ → ℝ} (hu : WeylCond u)
    {P : C(AddCircle (1 : ℝ), ℂ)}
    (hP : P ∈ Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))) :
    Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, P (u n : AddCircle (1 : ℝ)))
      atTop (nhds (∫ x in (0 : ℝ)..1, P (x : AddCircle (1 : ℝ)))) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
  · rintro _ ⟨h, rfl⟩
    by_cases hh : h = 0
    · subst hh
      simp only [fourier_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        intervalIntegral.integral_const, sub_zero, one_smul]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (inv_mul_cancel₀ hN0).symm
    · rw [integral_fourier_eq_zero h hh]
      convert hu h hh using 1
      ext N
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [fourier_coe_apply, Complex.ofReal_one, div_one]
  · simp
  · intro P Q _ _ hPt hQt
    have hPc : IntervalIntegrable (fun x : ℝ => P (x : AddCircle (1 : ℝ))) volume 0 1 :=
      (P.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
    have hQc : IntervalIntegrable (fun x : ℝ => Q (x : AddCircle (1 : ℝ))) volume 0 1 :=
      (Q.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
    have hfun : (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, (P + Q) (u n : AddCircle (1 : ℝ))) =
        (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, P (u n : AddCircle (1 : ℝ)) +
          ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, Q (u n : AddCircle (1 : ℝ))) := by
      ext N
      simp only [ContinuousMap.add_apply, Finset.sum_add_distrib, mul_add]
    rw [hfun]
    have hint : (∫ x in (0 : ℝ)..1, (P + Q) (x : AddCircle (1 : ℝ))) =
        (∫ x in (0 : ℝ)..1, P (x : AddCircle (1 : ℝ))) +
          ∫ x in (0 : ℝ)..1, Q (x : AddCircle (1 : ℝ)) :=
      intervalIntegral.integral_add hPc hQc
    rw [hint]
    exact hPt.add hQt
  · intro c P _ hPt
    have hfun : (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, (c • P) (u n : AddCircle (1 : ℝ))) =
        (fun N : ℕ => c * (((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, P (u n : AddCircle (1 : ℝ)))) := by
      ext N
      simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
    rw [hfun]
    have hint : (∫ x in (0 : ℝ)..1, (c • P) (x : AddCircle (1 : ℝ))) =
        c * ∫ x in (0 : ℝ)..1, P (x : AddCircle (1 : ℝ)) := by
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      exact intervalIntegral.integral_smul (a := (0 : ℝ)) (b := (1 : ℝ)) c
        (fun x : ℝ => P (x : AddCircle (1 : ℝ)))
    rw [hint]
    exact hPt.const_mul c

private lemma weyl_continuous_complex {u : ℕ → ℝ} (hu : WeylCond u)
    (f : C(AddCircle (1 : ℝ), ℂ)) :
    Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, f (u n : AddCircle (1 : ℝ)))
      atTop (nhds (∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ)))) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmem : f ∈ closure (Submodule.span ℂ (Set.range (@fourier (1 : ℝ))) :
      Set C(AddCircle (1 : ℝ), ℂ)) := by
    have htop := span_fourier_closure_eq_top (T := (1 : ℝ))
    have : f ∈ (Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))).topologicalClosure := by
      rw [htop]; trivial
    exact this
  obtain ⟨P, hPmem, hdist⟩ := Metric.mem_closure_iff.mp hmem (ε / 3) (by positivity)
  have hpt : ∀ x : AddCircle (1 : ℝ), ‖f x - P x‖ ≤ ε / 3 := fun x => by
    have h1 : ‖(f - P) x‖ ≤ ‖f - P‖ := ContinuousMap.norm_coe_le_norm (f - P) x
    rw [dist_eq_norm] at hdist
    exact h1.trans hdist.le
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (weyl_trig_poly hu hPmem) (ε / 3) (by positivity)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : dist (((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, f (u n : AddCircle (1 : ℝ)))
      (((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, P (u n : AddCircle (1 : ℝ))) ≤ ε / 3 := by
    rw [dist_eq_norm, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ n ∈ Finset.range N, (f (u n : AddCircle (1 : ℝ)) - P (u n : AddCircle (1 : ℝ)))‖ ≤
        (N : ℝ) * (ε / 3) := by
      calc
        ‖∑ n ∈ Finset.range N, (f (u n : AddCircle (1 : ℝ)) - P (u n : AddCircle (1 : ℝ)))‖
          ≤ ∑ n ∈ Finset.range N, ‖f (u n : AddCircle (1 : ℝ)) - P (u n : AddCircle (1 : ℝ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.range N, (ε / 3) := Finset.sum_le_sum fun n _ => hpt _
        _ = (N : ℝ) * (ε / 3) := by simp
    calc
      (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, (f (u n : AddCircle (1 : ℝ)) - P (u n : AddCircle (1 : ℝ)))‖
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (ε / 3)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ε / 3 := inv_mul_cancel_left₀ hNpos.ne' (ε / 3)
  have h2 : dist (((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, P (u n : AddCircle (1 : ℝ)))
      (∫ x in (0 : ℝ)..1, P (x : AddCircle (1 : ℝ))) < ε / 3 :=
    hN₀ N (le_trans (le_max_left _ _) hN)
  have h3 : dist (∫ x in (0 : ℝ)..1, P (x : AddCircle (1 : ℝ)))
      (∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ))) ≤ ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    have hfc : IntervalIntegrable (fun x : ℝ => f (x : AddCircle (1 : ℝ))) volume 0 1 :=
      (f.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
    have hPc : IntervalIntegrable (fun x : ℝ => P (x : AddCircle (1 : ℝ))) volume 0 1 :=
      (P.continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_sub hfc hPc]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (1 : ℝ))
      (C := ε / 3) (f := fun x : ℝ => f (x : AddCircle (1 : ℝ)) - P (x : AddCircle (1 : ℝ)))
      (fun x _ => hpt (x : AddCircle (1 : ℝ)))
    simpa using hle
  have htri := dist_triangle4
    (((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, f (u n : AddCircle (1 : ℝ)))
    (((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, P (u n : AddCircle (1 : ℝ)))
    (∫ x in (0 : ℝ)..1, P (x : AddCircle (1 : ℝ)))
    (∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ)))
  linarith

private lemma weyl_continuous_real {u : ℕ → ℝ} (hu : WeylCond u)
    (g : C(AddCircle (1 : ℝ), ℝ)) :
    Tendsto (fun N : ℕ => ((N : ℝ)⁻¹) * ∑ n ∈ Finset.range N, g (u n : AddCircle (1 : ℝ)))
      atTop (nhds (∫ x in (0 : ℝ)..1, g (x : AddCircle (1 : ℝ)))) := by
  let f : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hre := (Complex.continuous_re.continuousAt.tendsto).comp (weyl_continuous_complex hu f)
  have hlhs : (fun N : ℕ =>
      ((((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, f (u n : AddCircle (1 : ℝ))).re)) =
      (fun N : ℕ => ((N : ℝ)⁻¹) * ∑ n ∈ Finset.range N, g (u n : AddCircle (1 : ℝ))) := by
    ext N
    have hcast : ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, f (u n : AddCircle (1 : ℝ)) =
        ((((N : ℝ)⁻¹) * ∑ n ∈ Finset.range N, g (u n : AddCircle (1 : ℝ)) : ℝ) : ℂ) := by
      simp [f]
    rw [hcast, Complex.ofReal_re]
  have hrhs : (∫ x in (0 : ℝ)..1, f (x : AddCircle (1 : ℝ))).re =
      ∫ x in (0 : ℝ)..1, g (x : AddCircle (1 : ℝ)) := by
    change (∫ x in (0 : ℝ)..1, ((g (x : AddCircle (1 : ℝ)) : ℝ) : ℂ)).re = _
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  simpa only [Function.comp_def, hlhs, hrhs] using hre

private lemma weyl_liftIco_real {u : ℕ → ℝ} (hu : WeylCond u)
    {f : ℝ → ℝ} (hfc : Continuous f) (hf01 : f 0 = f 1) :
    Tendsto (fun N : ℕ => ((N : ℝ)⁻¹) * ∑ n ∈ Finset.range N, f (Int.fract (u n)))
      atTop (nhds (∫ x in (0 : ℝ)..1, f x)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let g : C(AddCircle (1 : ℝ), ℝ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 f, AddCircle.liftIco_zero_continuous hf01 hfc.continuousOn⟩
  have hg_eval : ∀ y : ℝ, g (y : AddCircle (1 : ℝ)) = f (Int.fract y) := fun y => by
    change AddCircle.liftIco (1 : ℝ) 0 f (y : AddCircle (1 : ℝ)) = f (Int.fract y)
    rw [← coe_fract_addCircle y, AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩]
  have hg_int : (∫ x in (0 : ℝ)..1, g (x : AddCircle (1 : ℝ))) = ∫ x in (0 : ℝ)..1, f x := by
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x hx => ?_
    change AddCircle.liftIco (1 : ℝ) 0 f (x : AddCircle (1 : ℝ)) = f x
    exact AddCircle.liftIco_zero_coe_apply ⟨hx.1.le, hx.2⟩
  have hlim := weyl_continuous_real hu g
  rw [hg_int] at hlim
  simpa only [hg_eval] using hlim

private noncomputable def trap (a b δ x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - (a - δ)) / δ) (((b + δ) - x) / δ)))

private lemma trap_continuous (a b δ : ℝ) : Continuous (trap a b δ) := by
  unfold trap
  fun_prop

private lemma trap_nonneg (a b δ x : ℝ) : 0 ≤ trap a b δ x :=
  le_max_left _ _

private lemma trap_le_one (a b δ x : ℝ) : trap a b δ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma trap_eq_one_of_mem {a b δ x : ℝ} (hδ : 0 < δ) (hax : a ≤ x) (hxb : x ≤ b) :
    trap a b δ x = 1 := by
  unfold trap
  have h1 : 1 ≤ (x - (a - δ)) / δ := by rw [one_le_div hδ]; linarith
  have h2 : 1 ≤ ((b + δ) - x) / δ := by rw [one_le_div hδ]; linarith
  rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

private lemma trap_eq_zero_of_le {a b δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ a - δ) :
    trap a b δ x = 0 := by
  unfold trap
  have h1 : (x - (a - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h2 : min 1 (min ((x - (a - δ)) / δ) (((b + δ) - x) / δ)) ≤ 0 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans h1)
  exact max_eq_left h2

private lemma trap_eq_zero_of_ge {a b δ x : ℝ} (hδ : 0 < δ) (hx : b + δ ≤ x) :
    trap a b δ x = 0 := by
  unfold trap
  have h1 : ((b + δ) - x) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have h2 : min 1 (min ((x - (a - δ)) / δ) (((b + δ) - x) / δ)) ≤ 0 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans h1)
  exact max_eq_left h2

private lemma integral_trap_le {a b δ : ℝ} (hδ : 0 < δ) (h0 : 0 ≤ a - δ) (hab : a ≤ b)
    (h1 : b + δ ≤ 1) :
    (∫ x in (0 : ℝ)..1, trap a b δ x) ≤ (b - a) + 2 * δ := by
  have hc := trap_continuous a b δ
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (a - δ))
    (hc.intervalIntegrable (μ := volume) (a - δ) (b + δ))).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (b + δ))
    (hc.intervalIntegrable (μ := volume) (b + δ) 1)).symm
  rw [hsplit2, hsplit1]
  have i1 : (∫ x in (0 : ℝ)..(a - δ), trap a b δ x) ≤ 0 := by
    have hle : (∫ x in (0 : ℝ)..(a - δ), trap a b δ x) ≤ ∫ _x in (0 : ℝ)..(a - δ), (0 : ℝ) :=
      intervalIntegral.integral_mono_on h0 (hc.intervalIntegrable (μ := volume) 0 (a - δ))
        intervalIntegrable_const (fun x hx => (trap_eq_zero_of_le hδ hx.2).le)
    simpa using hle
  have i2 : (∫ x in (a - δ)..(b + δ), trap a b δ x) ≤ (b - a) + 2 * δ := by
    have hle : (∫ x in (a - δ)..(b + δ), trap a b δ x) ≤ ∫ _x in (a - δ)..(b + δ), (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith)
        (hc.intervalIntegrable (μ := volume) (a - δ) (b + δ))
        intervalIntegrable_const (fun x _ => trap_le_one a b δ x)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
    linarith
  have i3 : (∫ x in (b + δ)..1, trap a b δ x) ≤ 0 := by
    have hle : (∫ x in (b + δ)..1, trap a b δ x) ≤ ∫ _x in (b + δ)..1, (0 : ℝ) :=
      intervalIntegral.integral_mono_on h1 (hc.intervalIntegrable (μ := volume) (b + δ) 1)
        intervalIntegrable_const (fun x hx => (trap_eq_zero_of_ge hδ hx.1).le)
    simpa using hle
  linarith

private lemma integral_trap_ge {p q δ : ℝ} (hδ : 0 < δ) (h0 : 0 ≤ p) (hpq : p ≤ q) (h1 : q ≤ 1) :
    q - p ≤ ∫ x in (0 : ℝ)..1, trap p q δ x := by
  have hc := trap_continuous p q δ
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 p)
    (hc.intervalIntegrable (μ := volume) p q)).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 q)
    (hc.intervalIntegrable (μ := volume) q 1)).symm
  rw [hsplit2, hsplit1]
  have i1 : 0 ≤ ∫ x in (0 : ℝ)..p, trap p q δ x := by
    have hge : (∫ _x in (0 : ℝ)..p, (0 : ℝ)) ≤ ∫ x in (0 : ℝ)..p, trap p q δ x :=
      intervalIntegral.integral_mono_on h0 intervalIntegrable_const
        (hc.intervalIntegrable (μ := volume) 0 p) (fun x _ => trap_nonneg p q δ x)
    simpa using hge
  have i2 : q - p ≤ ∫ x in p..q, trap p q δ x := by
    have hge : (∫ _x in p..q, (1 : ℝ)) ≤ ∫ x in p..q, trap p q δ x :=
      intervalIntegral.integral_mono_on hpq intervalIntegrable_const
        (hc.intervalIntegrable (μ := volume) p q) (fun x hx => (trap_eq_one_of_mem hδ hx.1 hx.2).ge)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hge
    exact hge
  have i3 : 0 ≤ ∫ x in q..1, trap p q δ x := by
    have hge : (∫ _x in q..1, (0 : ℝ)) ≤ ∫ x in q..1, trap p q δ x :=
      intervalIntegral.integral_mono_on h1 intervalIntegrable_const
        (hc.intervalIntegrable (μ := volume) q 1) (fun x _ => trap_nonneg p q δ x)
    simpa using hge
  linarith

private lemma weyl_interior_Icc {u : ℕ → ℝ} (hu : WeylCond u)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc a b).card : ℝ) / (N : ℝ))
      atTop (nhds (b - a)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Upper bound via `trap a b δ₁`
  set δ₁ : ℝ := min (ε / 4) (min a (1 - b))
  have hδ₁ : 0 < δ₁ := lt_min (by positivity) (lt_min ha (by linarith))
  have haδ₁ : 0 ≤ a - δ₁ := by
    have : δ₁ ≤ a := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hbδ₁ : b + δ₁ ≤ 1 := by
    have : δ₁ ≤ 1 - b := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hhi01 : trap a b δ₁ 0 = trap a b δ₁ 1 := by
    rw [trap_eq_zero_of_le hδ₁ haδ₁, trap_eq_zero_of_ge hδ₁ hbδ₁]
  have hhi_lim := weyl_liftIco_real hu (trap_continuous a b δ₁) hhi01
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hhi_lim (ε / 2) (by positivity)
  have hhi_int : (∫ x in (0 : ℝ)..1, trap a b δ₁ x) ≤ (b - a) + ε / 2 := by
    have hle := integral_trap_le hδ₁ haδ₁ hab hbδ₁
    have hδle : δ₁ ≤ ε / 4 := min_le_left _ _
    linarith
  have hupper : ∀ N ≥ max N₁ 1,
      (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc a b).card : ℝ) / (N : ℝ) <
        (b - a) + ε := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by have := le_trans (le_max_right N₁ 1) hN; omega)
    have hcard_le : ((((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc a b).card : ℝ)) ≤
        ∑ m ∈ Finset.range N, trap a b δ₁ (Int.fract (u m)) := by
      have hrewrite : ((((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc a b).card : ℝ)) =
          ∑ m ∈ Finset.range N, if Int.fract (u m) ∈ Set.Icc a b then (1 : ℝ) else 0 := by
        simp [Finset.sum_boole]
      rw [hrewrite]
      refine Finset.sum_le_sum fun m _ => ?_
      split_ifs with hm
      · exact (trap_eq_one_of_mem hδ₁ hm.1 hm.2).ge
      · exact trap_nonneg a b δ₁ _
    have havg_le : (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc a b).card : ℝ) / (N : ℝ) ≤
        ((N : ℝ)⁻¹) * ∑ m ∈ Finset.range N, trap a b δ₁ (Int.fract (u m)) := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hcard_le (by positivity)
    have hd := hN₁ N (le_trans (le_max_left N₁ 1) hN)
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  -- Lower bound via `trap (a + δ₂) (b - δ₂) δ₂` when `a < b`, trivial when `a = b`
  have hlower_ex : ∃ N₂ : ℕ, ∀ N ≥ N₂,
      (b - a) - ε <
        (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc a b).card : ℝ) / (N : ℝ) := by
    by_cases hlt : a < b
    · set δ₂ : ℝ := min (ε / 4) ((b - a) / 2)
      have hδ₂ : 0 < δ₂ := lt_min (by positivity) (by linarith)
      have hpq : a + δ₂ ≤ b - δ₂ := by
        have : δ₂ ≤ (b - a) / 2 := min_le_right _ _
        linarith
      have hlo01 : trap (a + δ₂) (b - δ₂) δ₂ 0 = trap (a + δ₂) (b - δ₂) δ₂ 1 := by
        rw [trap_eq_zero_of_le hδ₂ (by linarith), trap_eq_zero_of_ge hδ₂ (by linarith)]
      have hlo_lim := weyl_liftIco_real hu (trap_continuous (a + δ₂) (b - δ₂) δ₂) hlo01
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hlo_lim (ε / 2) (by positivity)
      have hlo_int : (b - a) - ε / 2 ≤ ∫ x in (0 : ℝ)..1, trap (a + δ₂) (b - δ₂) δ₂ x := by
        have hge := integral_trap_ge hδ₂ (by linarith) hpq (by linarith)
        have hδle : δ₂ ≤ ε / 4 := min_le_left _ _
        linarith
      refine ⟨max N₂ 1, fun N hN => ?_⟩
      have hcard_ge : ∑ m ∈ Finset.range N, trap (a + δ₂) (b - δ₂) δ₂ (Int.fract (u m)) ≤
          (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc a b).card : ℝ) := by
        have hrewrite : ((((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc a b).card : ℝ)) =
            ∑ m ∈ Finset.range N, if Int.fract (u m) ∈ Set.Icc a b then (1 : ℝ) else 0 := by
          simp [Finset.sum_boole]
        rw [hrewrite]
        refine Finset.sum_le_sum fun m _ => ?_
        split_ifs with hm
        · exact trap_le_one _ _ _ _
        · rw [Set.mem_Icc, not_and_or] at hm
          rcases hm with hlt' | hgt'
          · exact (trap_eq_zero_of_le hδ₂ (by linarith)).le
          · exact (trap_eq_zero_of_ge hδ₂ (by linarith)).le
      have havg_ge : ((N : ℝ)⁻¹) * ∑ m ∈ Finset.range N, trap (a + δ₂) (b - δ₂) δ₂ (Int.fract (u m)) ≤
          (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc a b).card : ℝ) / (N : ℝ) := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hcard_ge (by positivity)
      have hd := hN₂ N (le_trans (le_max_left N₂ 1) hN)
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    · have heq : a = b := le_antisymm hab (not_lt.mp hlt)
      refine ⟨0, fun N _ => ?_⟩
      have hnn : (0 : ℝ) ≤
          (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc a b).card : ℝ) / (N : ℝ) := by
        positivity
      linarith
  obtain ⟨N₂, hN₂⟩ := hlower_ex
  refine ⟨max (max N₁ 1) N₂, fun N hN => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have hu1 := hupper N (le_trans (le_max_left _ _) hN)
  have hl1 := hN₂ N (le_trans (le_max_right _ _) hN)
  constructor <;> linarith

private lemma fract_mem_Icc_zero_iff_shift {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (x : ℝ) :
    Int.fract x ∈ Set.Icc 0 d ↔
      Int.fract (x + (1 - d) / 2) ∈ Set.Icc ((1 - d) / 2) (d + (1 - d) / 2) := by
  set α : ℝ := (1 - d) / 2 with hα
  set t : ℝ := Int.fract x
  have ht0 : 0 ≤ t := Int.fract_nonneg x
  have ht1 : t < 1 := Int.fract_lt_one x
  have hα0 : 0 < α := by linarith
  by_cases hlt : t + α < 1
  · have hfr : Int.fract (x + α) = t + α := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, hlt, ⌊x⌋, ?_⟩
      simp only [t, Int.fract]; ring
    rw [hfr, Set.mem_Icc, Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith
  · push Not at hlt
    have hfr : Int.fract (x + α) = t + α - 1 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⌊x⌋ + 1, ?_⟩
      simp only [t, Int.fract, Int.cast_add, Int.cast_one]; ring
    rw [hfr, Set.mem_Icc, Set.mem_Icc]
    constructor <;> intro h <;> linarith

private lemma weyl_zero_Icc {u : ℕ → ℝ} (hu : WeylCond u) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc 0 d).card : ℝ) / (N : ℝ))
      atTop (nhds d) := by
  set α : ℝ := (1 - d) / 2 with hα
  have hshift := weyl_interior_Icc (weylCond_shift hu α) (a := α) (b := d + α)
    (by linarith) (by linarith) (by linarith)
  have heq : (fun N : ℕ =>
      (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc 0 d).card : ℝ) / (N : ℝ)) =
      (fun N : ℕ =>
        (((Finset.range N).filter fun m =>
          Int.fract (u m + α) ∈ Set.Icc α (d + α)).card : ℝ) / (N : ℝ)) := by
    ext N
    congr 3
    refine Finset.filter_congr fun m _ => fract_mem_Icc_zero_iff_shift hd0 hd1 (u m)
  rw [heq]
  simpa [add_sub_cancel_right] using hshift

private lemma weyl_Icc_one {u : ℕ → ℝ} (hu : WeylCond u) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc c 1).card : ℝ) / (N : ℝ))
      atTop (nhds (1 - c)) := by
  by_cases hceq : c = 1
  · subst hceq
    have hzero : (fun N : ℕ =>
        (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc 1 1).card : ℝ) / (N : ℝ)) =
        fun _ => (0 : ℝ) := by
      ext N
      have hempty : ((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc 1 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro m _ hm
        linarith [Int.fract_lt_one (u m), hm.1]
      rw [hempty]; simp
    rw [hzero, sub_self]
    exact tendsto_const_nhds
  · have hclt : c < 1 := lt_of_le_of_ne hc1 hceq
    have hlt_lim : Tendsto (fun N : ℕ =>
        (((Finset.range N).filter fun m => Int.fract (u m) < c).card : ℝ) / (N : ℝ))
        atTop (nhds c) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set c' : ℝ := c - min (c / 2) (ε / 2) with hc'
      have hc'0 : 0 ≤ c' := by have : min (c / 2) (ε / 2) ≤ c / 2 := min_le_left _ _; linarith
      have hc'lt : c' < c := by
        have : 0 < min (c / 2) (ε / 2) := lt_min (by linarith) (by linarith)
        linarith
      have hc'1 : c' < 1 := lt_trans hc'lt hclt
      have hc'diff : c - c' ≤ ε / 2 := by
        have : min (c / 2) (ε / 2) ≤ ε / 2 := min_le_right _ _
        linarith
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (weyl_zero_Icc hu hc0.le hclt) (ε / 2) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (weyl_zero_Icc hu hc'0 hc'1) (ε / 2) (by positivity)
      refine ⟨max N₁ N₂, fun N hN => ?_⟩
      have hsub1 : ((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc 0 c') ⊆
          ((Finset.range N).filter fun m => Int.fract (u m) < c) := by
        intro m hm
        rw [Finset.mem_filter] at hm ⊢
        exact ⟨hm.1, lt_of_le_of_lt hm.2.2 hc'lt⟩
      have hsub2 : ((Finset.range N).filter fun m => Int.fract (u m) < c) ⊆
          ((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc 0 c) := by
        intro m hm
        rw [Finset.mem_filter] at hm ⊢
        exact ⟨hm.1, Int.fract_nonneg _, hm.2.le⟩
      have hle1 : (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc 0 c').card : ℝ) / (N : ℝ) ≤
          (((Finset.range N).filter fun m => Int.fract (u m) < c).card : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub1)) (Nat.cast_nonneg _)
      have hle2 : (((Finset.range N).filter fun m => Int.fract (u m) < c).card : ℝ) / (N : ℝ) ≤
          (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc 0 c).card : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub2)) (Nat.cast_nonneg _)
      have hd1 := hN₁ N (le_trans (le_max_left _ _) hN)
      have hd2 := hN₂ N (le_trans (le_max_right _ _) hN)
      rw [Real.dist_eq, abs_lt] at hd1 hd2 ⊢
      constructor <;> linarith
    have hcomp := tendsto_const_nhds (x := (1 : ℝ)).sub hlt_lim
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpart : ((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc c 1).card +
        ((Finset.range N).filter fun m => Int.fract (u m) < c).card = N := by
      rw [← Finset.card_union_of_disjoint]
      · have hunion : ((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc c 1) ∪
            ((Finset.range N).filter fun m => Int.fract (u m) < c) = Finset.range N := by
          ext m
          simp only [Finset.mem_union, Finset.mem_filter, Set.mem_Icc]
          constructor
          · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
          · intro hm
            rcases lt_or_ge (Int.fract (u m)) c with hlt | hge
            · exact Or.inr ⟨hm, hlt⟩
            · exact Or.inl ⟨hm, hge, (Int.fract_lt_one _).le⟩
        rw [hunion, Finset.card_range]
      · rw [Finset.disjoint_left]
        intro m hm1 hm2
        rw [Finset.mem_filter] at hm1 hm2
        linarith [hm1.2.1, hm2.2]
    have hpartR : (((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc c 1).card : ℝ) +
        (((Finset.range N).filter fun m => Int.fract (u m) < c).card : ℝ) = (N : ℝ) := by
      exact_mod_cast hpart
    field_simp [hNpos]
    linarith

end WeylEquidistributionCriterion

theorem OMA.solution :
    OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R2.H1 := by
  intro u hu c d hcd hsub
  have hc0 : 0 ≤ c := (hsub ⟨le_rfl, hcd⟩).1
  have hd1 : d ≤ 1 := (hsub ⟨hcd, le_rfl⟩).2
  simp only [sub_zero, div_one]
  by_cases hc : c = 0
  · subst hc
    by_cases hd : d = 1
    · subst hd
      simp only [sub_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hall : ((Finset.range N).filter fun m => Int.fract (u m) ∈ Set.Icc (0 : ℝ) 1) =
          Finset.range N := by
        rw [Finset.filter_eq_self]
        intro m _
        exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hall, Finset.card_range, div_self hN0]
    · simp only [sub_zero]
      exact WeylEquidistributionCriterion.weyl_zero_Icc hu hcd (lt_of_le_of_ne hd1 hd)
  · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
    by_cases hd : d = 1
    · subst hd
      exact WeylEquidistributionCriterion.weyl_Icc_one hu hcpos (by linarith)
    · exact WeylEquidistributionCriterion.weyl_interior_Icc hu hcpos hcd (lt_of_le_of_ne hd1 hd)
