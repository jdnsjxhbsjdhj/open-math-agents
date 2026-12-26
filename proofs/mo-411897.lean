import OMAStatements.S_mo_411897

namespace OMA.P_mo_411897

open OMA.S_mo_411897

/-! ### Part 1: Banach-Space-Valued Cauchy Integral Theorem and Formula -/

lemma cauchy_integral_theorem
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (c : ℂ) (R : ℝ) (f : ℂ → E) (hR : 0 ≤ R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall c R)) :
    (∮ z in C(c, R), f z) = 0 := by
  have hdiff : ∀ z ∈ Metric.ball c R \ ∅, DifferentiableAt ℂ f z := fun z hz =>
    hf.differentiableAt (Metric.closedBall_mem_nhds_of_mem hz.1)
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
    hR Set.countable_empty hf.continuousOn hdiff

lemma cauchy_integral_formula
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (c w : ℂ) (R : ℝ) (f : ℂ → E)
    (hw : w ∈ Metric.ball c R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall c R)) :
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, R), (z - w)⁻¹ • f z) = f w := by
  have hdiff : ∀ z ∈ Metric.ball c R \ ∅, DifferentiableAt ℂ f z := fun z hz =>
    hf.differentiableAt (Metric.closedBall_mem_nhds_of_mem hz.1)
  exact Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    Set.countable_empty hw hf.continuousOn hdiff

/-! ### Part 2: Banach Algebra Spectral Theory & Resolvent Holomorphicity -/

lemma neumann_series_of_norm_lt_one {A : Type} [NormedRing A] [CompleteSpace A]
    (a : A) (ha : ‖a‖ < 1) :
    ∃ u : Aˣ, (u : A) = 1 - a ∧ (↑u⁻¹ : A) = ∑' n : ℕ, a ^ n := by
  have hsumm_pow : Summable (fun n : ℕ => a ^ n) := by
    have hgeom : Summable (fun n : ℕ => max ‖(1 : A)‖ 1 * ‖a‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg a) ha).mul_left _
    refine Summable.of_norm_bounded hgeom fun n => ?_
    cases n with
    | zero =>
        simp only [pow_zero, mul_one]
        exact le_max_left _ _
    | succ k =>
        calc
          ‖a ^ (k + 1)‖ ≤ ‖a‖ ^ (k + 1) := norm_pow_le' a (Nat.succ_pos k)
          _ = 1 * ‖a‖ ^ (k + 1) := (one_mul _).symm
          _ ≤ max ‖(1 : A)‖ 1 * ‖a‖ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg a) _)
  set s : A := ∑' n : ℕ, a ^ n
  have hshift : s = 1 + a * s := by
    have h1 : s = a ^ 0 + ∑' n : ℕ, a ^ (n + 1) := hsumm_pow.tsum_eq_zero_add
    have h2 : a * s = ∑' n : ℕ, a ^ (n + 1) := by
      have hmul : HasSum (fun n : ℕ => a * a ^ n) (a * s) :=
        hsumm_pow.hasSum.mul_left a
      have hpow : (fun n : ℕ => a * a ^ n) = (fun n : ℕ => a ^ (n + 1)) := by
        funext n; rw [pow_succ']
      rw [hpow] at hmul
      exact hmul.tsum_eq.symm
    conv_lhs => rw [h1]
    rw [pow_zero, h2]
  have hshift_r : s = 1 + s * a := by
    have h1 : s = a ^ 0 + ∑' n : ℕ, a ^ (n + 1) := hsumm_pow.tsum_eq_zero_add
    have h2 : s * a = ∑' n : ℕ, a ^ (n + 1) := by
      have hmul : HasSum (fun n : ℕ => a ^ n * a) (s * a) :=
        hsumm_pow.hasSum.mul_right a
      have hpow : (fun n : ℕ => a ^ n * a) = (fun n : ℕ => a ^ (n + 1)) := by
        funext n; rw [pow_succ]
      rw [hpow] at hmul
      exact hmul.tsum_eq.symm
    conv_lhs => rw [h1]
    rw [pow_zero, h2]
  have hmulL : (1 - a) * s = 1 := by
    rw [sub_mul, one_mul, sub_eq_iff_eq_add]
    exact hshift
  have hmulR : s * (1 - a) = 1 := by
    rw [mul_sub, mul_one, sub_eq_iff_eq_add]
    exact hshift_r
  exact ⟨⟨1 - a, s, hmulL, hmulR⟩, rfl, rfl⟩

lemma neumann_series_norm_bound
    (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
    (a : A) (ha : ‖a‖ < 1) :
    ∃ u : Aˣ,
      (u : A) = 1 - a ∧
      (↑u⁻¹ : A) = ∑' n : ℕ, a ^ n ∧
      ‖(↑u⁻¹ : A)‖ ≤ (1 - ‖a‖)⁻¹ := by
  obtain ⟨u, hu1, hu2⟩ := neumann_series_of_norm_lt_one a ha
  refine ⟨u, hu1, hu2, ?_⟩
  rw [hu2]
  have hgeom : Summable (fun n : ℕ => ‖a‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg a) ha
  have hle : ∀ n : ℕ, ‖a ^ n‖ ≤ ‖a‖ ^ n := fun n => norm_pow_le a n
  have hsumm_norm : Summable (fun n : ℕ => ‖a ^ n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle hgeom
  calc
    ‖∑' n : ℕ, a ^ n‖ ≤ ∑' n : ℕ, ‖a ^ n‖ := norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' n : ℕ, ‖a‖ ^ n := hsumm_norm.tsum_le_tsum hle hgeom
    _ = (1 - ‖a‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg a) ha

lemma banach_spectrum_properties
    (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Nontrivial A]
    (a : A) :
    IsCompact (spectrum ℂ a) ∧
    (spectrum ℂ a).Nonempty ∧
    ∀ z ∈ spectrum ℂ a, ‖z‖ ≤ ‖a‖ := by
  refine ⟨spectrum.isCompact a, spectrum.nonempty a, fun z hz => ?_⟩
  by_contra hlt
  push Not at hlt
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (norm_nonneg a) hlt
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hnorm_lt : ‖z⁻¹ • a‖ < 1 := by
    rw [norm_smul, norm_inv]
    exact (inv_mul_lt_iff₀ hz_pos).mpr (by simpa using hlt)
  obtain ⟨u, hu, _⟩ := neumann_series_of_norm_lt_one (z⁻¹ • a) hnorm_lt
  have hisUnit : IsUnit (algebraMap ℂ A z - a) := by
    have heq : algebraMap ℂ A z - a = algebraMap ℂ A z * (1 - z⁻¹ • a) := by
      rw [mul_sub, mul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        smul_smul, mul_inv_cancel₀ hz_ne, one_smul]
    rw [heq, ← hu]
    exact ((IsUnit.mk0 z hz_ne).map (algebraMap ℂ A)).mul u.isUnit
  exact hz hisUnit

lemma resolvent_identity_and_differentiable
    (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (a : A) :
    (∀ z w : ℂ, z ∈ resolventSet ℂ a → w ∈ resolventSet ℂ a →
      resolvent a z - resolvent a w = (w - z) • (resolvent a z * resolvent a w)) ∧
    DifferentiableOn ℂ (resolvent a) (resolventSet ℂ a) := by
  refine ⟨fun z w hz hw => ?_, fun z hz =>
    (spectrum.hasDerivAt_resolvent_const_left hz).differentiableAt.differentiableWithinAt⟩
  rcases hz with ⟨uz, huz⟩
  rcases hw with ⟨uw, huw⟩
  unfold resolvent
  rw [← huz, ← huw, Ring.inverse_unit, Ring.inverse_unit]
  have hsub : (uw : A) - (uz : A) = (w - z) • (1 : A) := by
    rw [huz, huw, sub_sub_sub_cancel_right, ← map_sub, Algebra.algebraMap_eq_smul_one]
  calc
    (↑uz⁻¹ : A) - (↑uw⁻¹ : A)
      = (↑uz⁻¹ : A) * ((uw : A) - (uz : A)) * (↑uw⁻¹ : A) := by
        rw [mul_sub, sub_mul, mul_assoc (↑uz⁻¹ : A) (uw : A), Units.mul_inv, mul_one,
          Units.inv_mul, one_mul]
    _ = (↑uz⁻¹ : A) * ((w - z) • (1 : A)) * (↑uw⁻¹ : A) := by rw [hsub]
    _ = (w - z) • ((↑uz⁻¹ : A) * (↑uw⁻¹ : A)) := by
        rw [mul_smul_comm, smul_mul_assoc, mul_one]

/-! ### Part 3: Dunford–Riesz Holomorphic Functional Calculus -/

lemma resolvent_eq_neumann_on_circle
    {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (a : A) {z : ℂ} (hz : ‖a‖ < ‖z‖) :
    resolvent a z = ∑' k : ℕ, z ^ (-(k : ℤ) - 1) • a ^ k := by
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (norm_nonneg a) hz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hnorm_lt : ‖z⁻¹ • a‖ < 1 := by
    rw [norm_smul, norm_inv]
    exact (inv_mul_lt_iff₀ hz_pos).mpr (by simpa using hz)
  obtain ⟨u, hu1, hu2⟩ := neumann_series_of_norm_lt_one (z⁻¹ • a) hnorm_lt
  have hfac : algebraMap ℂ A z - a = algebraMap ℂ A z * (u : A) := by
    rw [hu1, mul_sub, mul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_smul, mul_inv_cancel₀ hz_ne, one_smul]
  have hres : resolvent a z = z⁻¹ • (↑u⁻¹ : A) := by
    unfold resolvent
    let uz : Aˣ := (Units.mk0 z hz_ne).map (algebraMap ℂ A).toMonoidHom
    have hfac' : algebraMap ℂ A z - a = ↑(uz * u) := by
      simpa [uz] using hfac
    rw [hfac', Ring.inverse_unit, mul_inv_rev, Units.val_mul]
    change (↑u⁻¹ : A) * algebraMap ℂ A z⁻¹ = z⁻¹ • (↑u⁻¹ : A)
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  rw [hres, hu2]
  have hsumm : Summable (fun k : ℕ => (z⁻¹ • a) ^ k) := by
    have hgeom : Summable (fun n : ℕ => max ‖(1 : A)‖ 1 * ‖z⁻¹ • a‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg _) hnorm_lt).mul_left _
    refine Summable.of_norm_bounded hgeom fun n => ?_
    cases n with
    | zero => simp only [pow_zero, mul_one]; exact le_max_left _ _
    | succ k =>
        calc
          ‖(z⁻¹ • a) ^ (k + 1)‖ ≤ ‖z⁻¹ • a‖ ^ (k + 1) := norm_pow_le' _ (Nat.succ_pos k)
          _ = 1 * ‖z⁻¹ • a‖ ^ (k + 1) := (one_mul _).symm
          _ ≤ max ‖(1 : A)‖ 1 * ‖z⁻¹ • a‖ ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg _) _)
  have hsmul := (hsumm.hasSum.const_smul z⁻¹).tsum_eq.symm
  rw [hsmul]
  congr 1
  funext k
  rw [smul_pow, smul_smul]
  congr 1
  rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_neg_one, ← zpow_add₀ hz_ne]
  congr 1
  ring

lemma holoFuncCalc_monomial
    {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
    (a : A) {R : ℝ} (hR : ‖a‖ < R) (n : ℕ) :
    holoFuncCalc a R (fun z => z ^ n) = a ^ n := by
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg a) hR
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hcircle_norm : ∀ θ : ℝ, ‖circleMap 0 R θ‖ = R := fun θ => by
    simp [circleMap, abs_of_pos hR_pos]
  have hcircle_ne : ∀ θ : ℝ, circleMap 0 R θ ≠ 0 := fun θ => by
    rw [← norm_pos_iff, hcircle_norm θ]
    exact hR_pos
  have hderiv_norm : ∀ θ : ℝ, ‖deriv (circleMap 0 R) θ‖ = R := fun θ => by
    rw [deriv_circleMap]
    simp [circleMap, abs_of_pos hR_pos]
  -- Define the `k`-th integrand term as a function of `θ : ℝ`.
  let term : ℕ → ℝ → A := fun k θ =>
    deriv (circleMap 0 R) θ • ((circleMap 0 R θ) ^ ((n : ℤ) - (k : ℤ) - 1) • a ^ k)
  -- Pointwise equality of the full integrand with `∑' k, term k θ`.
  have hpoint : ∀ θ : ℝ,
      deriv (circleMap 0 R) θ • ((circleMap 0 R θ) ^ n • resolvent a (circleMap 0 R θ)) =
      ∑' k : ℕ, term k θ := by
    intro θ
    set z := circleMap 0 R θ
    have hz_gt : ‖a‖ < ‖z‖ := by rw [hcircle_norm θ]; exact hR
    have hz_ne : z ≠ 0 := hcircle_ne θ
    rw [resolvent_eq_neumann_on_circle a hz_gt]
    have hsumm : Summable (fun k : ℕ => z ^ (-(k : ℤ) - 1) • a ^ k) := by
      have hgeom : Summable (fun k : ℕ => R⁻¹ * (‖a‖ / R) ^ k) :=
        (summable_geometric_of_lt_one (div_nonneg (norm_nonneg a) (le_of_lt hR_pos))
          ((div_lt_one hR_pos).mpr hR)).mul_left R⁻¹
      refine Summable.of_norm_bounded hgeom fun k => ?_
      rw [norm_smul, norm_zpow, hcircle_norm θ]
      have hpow_eq : R ^ (-(k : ℤ) - 1) = R⁻¹ * (R⁻¹) ^ k := by
        rw [sub_eq_add_neg, zpow_add₀ hR_ne, zpow_neg, zpow_natCast, zpow_neg_one, inv_pow, mul_comm]
      rw [hpow_eq, mul_assoc, div_eq_mul_inv, mul_pow]
      calc
        R⁻¹ * ((R⁻¹) ^ k * ‖a ^ k‖) ≤ R⁻¹ * ((R⁻¹) ^ k * ‖a‖ ^ k) := by
          gcongr
          exact norm_pow_le a k
        _ = R⁻¹ * (‖a‖ ^ k * (R⁻¹) ^ k) := by ring
    have h1 := (hsumm.hasSum.const_smul (z ^ n)).tsum_eq.symm
    have h2 := ((hsumm.const_smul (z ^ n)).hasSum.const_smul (deriv (circleMap 0 R) θ)).tsum_eq.symm
    rw [h1, h2]
    congr 1
    funext k
    dsimp only [term]
    congr 1
    rw [smul_smul]
    congr 1
    rw [← zpow_natCast, ← zpow_add₀ hz_ne]
    congr 1
    ring
  -- Continuity and uniform norm bound for each `term k`.
  have hcont_term : ∀ k : ℕ, Continuous (term k) := fun k => by
    dsimp only [term]
    have hc1 : Continuous (deriv (circleMap 0 R)) := by
      have hfn : deriv (circleMap 0 R) = fun θ => circleMap 0 R θ * Complex.I := by
        funext θ; exact deriv_circleMap 0 R θ
      rw [hfn]
      exact (continuous_circleMap 0 R).mul continuous_const
    have hc2 : Continuous (fun θ => (circleMap 0 R θ) ^ ((n : ℤ) - (k : ℤ) - 1)) :=
      Continuous.zpow₀ (continuous_circleMap 0 R) _ (fun θ => Or.inl (hcircle_ne θ))
    exact hc1.smul (hc2.smul continuous_const)
  have hnorm_term : ∀ k : ℕ, ∀ θ : ℝ, ‖term k θ‖ ≤ R ^ n * (‖a‖ / R) ^ k := fun k θ => by
    dsimp only [term]
    rw [norm_smul, norm_smul, hderiv_norm θ, norm_zpow, hcircle_norm θ]
    have hpow : R * R ^ ((n : ℤ) - (k : ℤ) - 1) = R ^ n * (R⁻¹) ^ k := by
      have h1 : R * R ^ ((n : ℤ) - (k : ℤ) - 1) = R ^ ((1 : ℤ) + ((n : ℤ) - (k : ℤ) - 1)) := by
        rw [zpow_add₀ hR_ne, zpow_one]
      have h2 : (1 : ℤ) + ((n : ℤ) - (k : ℤ) - 1) = (n : ℤ) + -(k : ℤ) := by ring
      rw [h1, h2, zpow_add₀ hR_ne, zpow_natCast, zpow_neg, zpow_natCast, inv_pow]
    rw [← mul_assoc, hpow, div_eq_mul_inv, mul_pow]
    calc
      R ^ n * (R⁻¹) ^ k * ‖a ^ k‖ ≤ R ^ n * (R⁻¹) ^ k * ‖a‖ ^ k := by
        gcongr
        exact norm_pow_le a k
      _ = R ^ n * (‖a‖ ^ k * (R⁻¹) ^ k) := by ring
  -- Apply `MeasureTheory.integral_tsum` on `μ := volume.restrict (Set.Ioc 0 (2 * Real.pi))`.
  set μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hmeas : ∀ k : ℕ, MeasureTheory.AEStronglyMeasurable (term k) μ := fun k =>
    (hcont_term k).aestronglyMeasurable
  have hsum_lintegral : (∑' k : ℕ, ∫⁻ θ, ‖term k θ‖ₑ ∂μ) ≠ ⊤ := by
    have hbd_en : ∀ k : ℕ, ∫⁻ θ, ‖term k θ‖ₑ ∂μ ≤
        ENNReal.ofReal (R ^ n * (‖a‖ / R) ^ k) * ENNReal.ofReal (2 * Real.pi) := fun k => by
      calc
        ∫⁻ θ, ‖term k θ‖ₑ ∂μ
          ≤ ∫⁻ _θ, ENNReal.ofReal (R ^ n * (‖a‖ / R) ^ k) ∂μ := by
            refine MeasureTheory.lintegral_mono fun θ => ?_
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hnorm_term k θ)
        _ = ENNReal.ofReal (R ^ n * (‖a‖ / R) ^ k) * μ Set.univ := by
            rw [MeasureTheory.lintegral_const]
        _ = ENNReal.ofReal (R ^ n * (‖a‖ / R) ^ k) * ENNReal.ofReal (2 * Real.pi) := by
            simp [μ, Real.volume_Ioc]
    have hgeom : Summable (fun k : ℕ => R ^ n * (‖a‖ / R) ^ k) :=
      (summable_geometric_of_lt_one (div_nonneg (norm_nonneg a) (le_of_lt hR_pos))
        ((div_lt_one hR_pos).mpr hR)).mul_left (R ^ n)
    have htsum_lt :
        (∑' k : ℕ, ENNReal.ofReal (R ^ n * (‖a‖ / R) ^ k) * ENNReal.ofReal (2 * Real.pi)) < ⊤ := by
      rw [ENNReal.tsum_mul_right]
      have h1 : (∑' k : ℕ, ENNReal.ofReal (R ^ n * (‖a‖ / R) ^ k)) < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun k => mul_nonneg (pow_nonneg (le_of_lt hR_pos) n)
            (pow_nonneg (div_nonneg (norm_nonneg a) (le_of_lt hR_pos)) k)) hgeom]
        exact ENNReal.ofReal_lt_top
      exact ENNReal.mul_lt_top h1 ENNReal.ofReal_lt_top
    exact ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hbd_en) htsum_lt)
  have hint_tsum : (∫ θ, ∑' k : ℕ, term k θ ∂μ) = ∑' k : ℕ, ∫ θ, term k θ ∂μ :=
    MeasureTheory.integral_tsum hmeas hsum_lintegral
  -- Evaluate each term integral `∫ θ, term k θ ∂μ`.
  have hterm_eval : ∀ k : ℕ,
      (∫ θ, term k θ ∂μ) = (∮ z in C(0, R), (z - 0) ^ ((n : ℤ) - (k : ℤ) - 1)) • a ^ k := by
    intro k
    have hIoc : (∫ θ, term k θ ∂μ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), term k θ :=
      (intervalIntegral.integral_of_le (by positivity)).symm
    rw [hIoc]
    have hsmul_eq : (fun θ => term k θ) =
        (fun θ => (deriv (circleMap 0 R) θ * (circleMap 0 R θ) ^ ((n : ℤ) - (k : ℤ) - 1)) • a ^ k) := by
      funext θ
      dsimp only [term]
      rw [smul_smul]
    rw [hsmul_eq, intervalIntegral.integral_smul_const]
    congr 1
    simp [circleIntegral]
  -- Evaluate the circle integrals for `k ≠ n` and `k = n`.
  have hcircle_zero : ∀ k : ℕ, k ≠ n →
      (∮ z in C(0, R), (z - 0) ^ ((n : ℤ) - (k : ℤ) - 1)) = 0 := by
    intro k hne
    have hexp_ne : (n : ℤ) - (k : ℤ) - 1 ≠ -1 := by omega
    exact circleIntegral.integral_sub_zpow_of_ne hexp_ne 0 0 R
  have hcircle_one :
      (∮ z in C(0, R), (z - 0) ^ ((n : ℤ) - (n : ℤ) - 1)) = 2 * Real.pi * Complex.I := by
    have hexp : (n : ℤ) - (n : ℤ) - 1 = -1 := by omega
    rw [hexp]
    simp only [zpow_neg_one]
    have hmem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simp [hR_pos]
    exact circleIntegral.integral_sub_inv_of_mem_ball hmem
  -- Put everything together.
  unfold holoFuncCalc circleIntegral
  rw [intervalIntegral.integral_of_le (by positivity)]
  change (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      (∫ θ, deriv (circleMap 0 R) θ • ((circleMap 0 R θ) ^ n • resolvent a (circleMap 0 R θ)) ∂μ) = a ^ n
  have hfun_eq : (fun θ => deriv (circleMap 0 R) θ •
      ((circleMap 0 R θ) ^ n • resolvent a (circleMap 0 R θ))) = fun θ => ∑' k : ℕ, term k θ :=
    funext hpoint
  rw [hfun_eq, hint_tsum]
  have hsingle : (∑' k : ℕ, ∫ θ, term k θ ∂μ) = (2 * Real.pi * Complex.I : ℂ) • a ^ n := by
    rw [tsum_eq_single n]
    · rw [hterm_eval n, hcircle_one]
    · intro k hne
      rw [hterm_eval k, hcircle_zero k hne, zero_smul]
  rw [hsingle, smul_smul, inv_mul_cancel₀ h2pi_ne, one_smul]

lemma circleIntegrable_mul_resolvent
    {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (a : A) {R : ℝ} (hR : ‖a‖ < R) {f : ℂ → ℂ} (hf : Continuous f) :
    CircleIntegrable (fun z => f z • resolvent a z) 0 R := by
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg a) hR
  have hsub : Metric.sphere (0 : ℂ) R ⊆ resolventSet ℂ a := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hlt : ‖a‖ < ‖z‖ := by rw [hz]; exact hR
    have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (norm_nonneg a) hlt
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
    have hnorm_lt : ‖z⁻¹ • a‖ < 1 := by
      rw [norm_smul, norm_inv]
      exact (inv_mul_lt_iff₀ hz_pos).mpr (by simpa using hlt)
    obtain ⟨u, hu, _⟩ := neumann_series_of_norm_lt_one (z⁻¹ • a) hnorm_lt
    have heq : algebraMap ℂ A z - a = algebraMap ℂ A z * (1 - z⁻¹ • a) := by
      rw [mul_sub, mul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        smul_smul, mul_inv_cancel₀ hz_ne, one_smul]
    change IsUnit (algebraMap ℂ A z - a)
    rw [heq, ← hu]
    exact ((IsUnit.mk0 z hz_ne).map (algebraMap ℂ A)).mul u.isUnit
  have hcont_res : ContinuousOn (resolvent a) (Metric.sphere (0 : ℂ) R) :=
    ((resolvent_identity_and_differentiable A a).2.continuousOn).mono hsub
  exact (hf.continuousOn.smul hcont_res).circleIntegrable (le_of_lt hR_pos)

lemma holoFuncCalc_polynomial
    (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
    (a : A) (R : ℝ) (hR : ‖a‖ < R) :
    (∀ n : ℕ, holoFuncCalc a R (fun z => z ^ n) = a ^ n) ∧
    (∀ p : Polynomial ℂ,
      holoFuncCalc a R (fun z => p.eval z) = Polynomial.aeval a p) ∧
    (∀ p q : Polynomial ℂ,
      holoFuncCalc a R (fun z => (p * q).eval z) =
        holoFuncCalc a R (fun z => p.eval z) * holoFuncCalc a R (fun z => q.eval z)) := by
  have hmono : ∀ n : ℕ, holoFuncCalc a R (fun z => z ^ n) = a ^ n :=
    fun n => holoFuncCalc_monomial a hR n
  have hpoly : ∀ p : Polynomial ℂ,
      holoFuncCalc a R (fun z => p.eval z) = Polynomial.aeval a p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
        have hadd_fn : (fun z => (p + q).eval z • resolvent a z) =
            (fun z => p.eval z • resolvent a z + q.eval z • resolvent a z) := by
          funext z; simp [Polynomial.eval_add, add_smul]
        have hp_int := circleIntegrable_mul_resolvent a hR p.continuous
        have hq_int := circleIntegrable_mul_resolvent a hR q.continuous
        unfold holoFuncCalc
        rw [hadd_fn, circleIntegral.integral_add hp_int hq_int, smul_add]
        rw [map_add, ← ihp, ← ihq]
        rfl
    | monomial n c =>
        have hfn : (fun z => (Polynomial.monomial n c).eval z • resolvent a z) =
            (fun z => c • (z ^ n • resolvent a z)) := by
          funext z
          simp [Polynomial.eval_monomial, smul_smul]
        unfold holoFuncCalc
        rw [hfn, circleIntegral.integral_smul, smul_comm]
        have hmn := hmono n
        unfold holoFuncCalc at hmn
        rw [hmn, Polynomial.aeval_monomial, Algebra.smul_def]
  refine ⟨hmono, hpoly, fun p q => ?_⟩
  rw [hpoly (p * q), hpoly p, hpoly q, map_mul]

end OMA.P_mo_411897

open OMA.S_mo_411897 OMA.P_mo_411897

theorem OMA.solution : type_of% @OMA.S_mo_411897.main :=
  ⟨⟨cauchy_integral_theorem, cauchy_integral_formula⟩,
   ⟨neumann_series_norm_bound,
    banach_spectrum_properties,
    resolvent_identity_and_differentiable⟩,
   holoFuncCalc_polynomial⟩
