import OMAStatements.S_mo_267643

open OMA.S_mo_267643 MeasureTheory ProbabilityTheory
open scoped NNReal Nat

section dyson
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Dyson series terms. -/
noncomputable def dys (L : ℝ → E →L[ℂ] E) (x₀ : E) : ℕ → ℝ → E
  | 0 => fun _ => x₀
  | n + 1 => fun t => ∫ s in (0 : ℝ)..t, L s (dys L x₀ n s)

lemma prim_deriv {g : ℝ → E} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, g s) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

lemma prim_cont {g : ℝ → E} (hg : Continuous g) : Continuous fun t => ∫ s in (0 : ℝ)..t, g s :=
  continuous_iff_continuousAt.2 fun t => (prim_deriv hg t).continuousAt

lemma dys_cont {L : ℝ → E →L[ℂ] E} (hL : Continuous L) (x₀ : E) (n : ℕ) :
    Continuous (dys L x₀ n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact prim_cont (hL.clm_apply ih)

lemma pow_int_nonneg {g : ℝ → E} (C : ℝ) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ s, 0 ≤ s → s ≤ t → ‖g s‖ ≤ C * s ^ n) :
    ‖∫ s in (0 : ℝ)..t, g s‖ ≤ C * (t ^ (n + 1) / (n + 1)) := by
  have h1 : ‖∫ s in (0 : ℝ)..t, g s‖ ≤ ∫ s in (0 : ℝ)..t, C * s ^ n :=
    intervalIntegral.norm_integral_le_of_norm_le ht
      (Filter.Eventually.of_forall fun s hs => h s hs.1.le hs.2)
      ((continuous_const.mul (continuous_pow n)).intervalIntegrable _ _)
  refine h1.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp

lemma pow_int {g : ℝ → E} (C : ℝ) (n : ℕ) (t : ℝ)
    (h : ∀ s, |s| ≤ |t| → ‖g s‖ ≤ C * |s| ^ n) :
    ‖∫ s in (0 : ℝ)..t, g s‖ ≤ C * (|t| ^ (n + 1) / (n + 1)) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    refine pow_int_nonneg C n t ht fun s hs hs' => ?_
    have := h s (by rwa [abs_of_nonneg hs, abs_of_nonneg ht])
    rwa [abs_of_nonneg hs] at this
  · rw [abs_of_nonpos ht]
    have h1 : ∫ s in (0 : ℝ)..t, g s = -∫ s in (0 : ℝ)..(-t), g (-s) := by
      rw [intervalIntegral.integral_comp_neg, neg_neg, neg_zero, intervalIntegral.integral_symm]
    rw [h1, norm_neg]
    refine pow_int_nonneg C n (-t) (by linarith) fun s hs hs' => ?_
    have := h (-s) (by rwa [abs_neg, abs_of_nonneg hs, abs_of_nonpos ht])
    rwa [abs_neg, abs_of_nonneg hs] at this

lemma dys_bound {L : ℝ → E →L[ℂ] E} (x₀ : E) (T M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ s, |s| ≤ T → ‖L s‖ ≤ M) (n : ℕ) :
    ∀ t, |t| ≤ T → ‖dys L x₀ n t‖ ≤ ‖x₀‖ * (M ^ n / n !) * |t| ^ n := by
  induction n with
  | zero => intro t _; simp [dys]
  | succ n ih =>
    intro t ht
    have h := pow_int (g := fun s => L s (dys L x₀ n s)) (M * (‖x₀‖ * (M ^ n / n !))) n t
      (fun s hs => by
        refine ((L s).le_opNorm _).trans ?_
        rw [mul_assoc]
        exact mul_le_mul (hb s (hs.trans ht)) (ih s (hs.trans ht)) (norm_nonneg _) hM)
    refine h.trans (le_of_eq ?_)
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (n ! : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma dys_bound' {L : ℝ → E →L[ℂ] E} (x₀ : E) (T M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ s, |s| ≤ T → ‖L s‖ ≤ M) (n : ℕ) (t : ℝ) (ht : |t| ≤ T) :
    ‖dys L x₀ n t‖ ≤ ‖x₀‖ * ((M * T) ^ n / n !) := by
  refine (dys_bound x₀ T M hM hb n t ht).trans ?_
  have h : |t| ^ n ≤ T ^ n := pow_le_pow_left₀ (abs_nonneg _) ht n
  calc ‖x₀‖ * (M ^ n / n !) * |t| ^ n ≤ ‖x₀‖ * (M ^ n / n !) * T ^ n := by gcongr
    _ = _ := by rw [mul_pow]; ring

lemma summable_bound (x₀ : E) (c : ℝ) : Summable fun n : ℕ => ‖x₀‖ * (c ^ n / n !) :=
  (Real.summable_pow_div_factorial c).mul_left _

lemma exists_bound {L : ℝ → E →L[ℂ] E} (hL : Continuous L) (T : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ s, |s| ≤ T → ‖L s‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hL.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun s hs => (hM s (abs_le.1 hs)).trans (le_max_left _ _)⟩

/-- The sum of the Dyson series. -/
noncomputable def dsol (L : ℝ → E →L[ℂ] E) (x₀ : E) (t : ℝ) : E := ∑' n, dys L x₀ n t

lemma dsol_zero (L : ℝ → E →L[ℂ] E) (x₀ : E) : dsol L x₀ 0 = x₀ := by
  rw [dsol, tsum_eq_single 0]
  · rfl
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [dys]

lemma dsol_deriv {L : ℝ → E →L[ℂ] E} (hL : Continuous L) (x₀ : E) (t : ℝ) :
    HasDerivAt (dsol L x₀) (L t (dsol L x₀ t)) t := by
  obtain ⟨M, hM, hb⟩ := exists_bound hL (|t| + 1)
  have hsum : ∀ s, |s| ≤ |t| + 1 → Summable fun n => dys L x₀ n s := fun s hs =>
    Summable.of_norm_bounded (summable_bound x₀ (M * (|t| + 1)))
      fun n => dys_bound' x₀ _ M hM hb n s hs
  let g' : ℕ → ℝ → E := fun n s => Nat.casesOn n 0 fun k => L s (dys L x₀ k s)
  let v : ℕ → ℝ := fun n => Nat.casesOn n 0 fun k => M * (‖x₀‖ * ((M * (|t| + 1)) ^ k / k !))
  have hv : Summable v :=
    (summable_nat_add_iff 1).1 ((summable_bound x₀ (M * (|t| + 1))).mul_left M)
  have htm : t ∈ Set.Ioo (-(|t| + 1)) (|t| + 1) := by
    constructor
    · linarith [neg_abs_le t]
    · linarith [le_abs_self t]
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun n => dys L x₀ n) (g' := g') (y₀ := t)
    (y := t) hv isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun n y _ => by
      cases n with
      | zero => exact hasDerivAt_const y x₀
      | succ n => exact prim_deriv (hL.clm_apply (dys_cont hL x₀ n)) y)
    (fun n y hy => by
      cases n with
      | zero => simp [g', v]
      | succ n =>
        have hy' : |y| ≤ |t| + 1 := (abs_lt.2 hy).le
        exact ((L y).le_opNorm _).trans
          (mul_le_mul (hb y hy') (dys_bound' x₀ _ M hM hb n y hy') (norm_nonneg _) hM))
    htm (hsum t (by linarith)) htm
  refine key.congr_deriv ?_
  have hs := hsum t (by linarith)
  have hs' : Summable fun n => L t (dys L x₀ n t) := hs.mapL (L t)
  have hg : Summable fun n => g' n t := (summable_nat_add_iff 1).1 hs'
  rw [hg.tsum_eq_zero_add, dsol, (L t).map_tsum hs]
  simp [g']

lemma sol_unique {L : ℝ → E →L[ℂ] E} (hL : Continuous L) (u v : ℝ → E) (h0 : u 0 = v 0)
    (hu : ∀ t, HasDerivAt u (L t (u t)) t) (hv : ∀ t, HasDerivAt v (L t (v t)) t) : u = v := by
  funext t
  obtain ⟨M, hM, hb⟩ := exists_bound hL (|t| + 1)
  have h := ODE_solution_unique_of_mem_Ioo (v := fun t x => L t x) (s := fun _ => Set.univ)
    (K := M.toNNReal) (f := u) (g := v) (a := -(|t| + 1)) (b := |t| + 1) (t₀ := 0)
    (fun s hs => (((L s).lipschitz).weaken (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hM]
      exact hb s (abs_lt.2 hs).le)).lipschitzOnWith)
    ⟨by have := abs_nonneg t; linarith, by have := abs_nonneg t; linarith⟩
    (fun s _ => ⟨hu s, trivial⟩) (fun s _ => ⟨hv s, trivial⟩) h0
  exact h ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

/-- Each term of the series is a polynomial in the parameter. -/
lemma dys_poly {P Q : ℝ → E →L[ℂ] E} (hP : Continuous P) (hQ : Continuous Q) (x₀ : E) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ) (c : ι → ℝ → E), (∀ i, Continuous (c i)) ∧
      ∀ (z : ℂ) (t : ℝ), dys (fun s => P s + z • Q s) x₀ n t = ∑ i, z ^ e i • c i t := by
  induction n with
  | zero =>
    exact ⟨Unit, inferInstance, fun _ => 0, fun _ _ => x₀, fun _ => continuous_const,
      fun z t => by simp [dys]⟩
  | succ n ih =>
    obtain ⟨ι, _, e, c, hc, h⟩ := ih
    refine ⟨ι ⊕ ι, inferInstance, Sum.elim e fun i => e i + 1,
      Sum.elim (fun i t => ∫ s in (0 : ℝ)..t, P s (c i s))
        (fun i t => ∫ s in (0 : ℝ)..t, Q s (c i s)), ?_, ?_⟩
    · rintro (i | i)
      · exact prim_cont (hP.clm_apply (hc i))
      · exact prim_cont (hQ.clm_apply (hc i))
    · intro z t
      have h1 : ∀ s, (P s + z • Q s) (dys (fun s => P s + z • Q s) x₀ n s) =
          ∑ i, (z ^ e i • P s (c i s) + z ^ (e i + 1) • Q s (c i s)) := by
        intro s
        rw [h, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, add_apply, smul_apply, smul_add, smul_smul, pow_succ]
      change ∫ s in (0 : ℝ)..t, (P s + z • Q s) (dys (fun s => P s + z • Q s) x₀ n s) = _
      simp only [h1]
      have hi1 : ∀ i, Continuous fun s => z ^ e i • P s (c i s) := fun i =>
        (hP.clm_apply (hc i)).const_smul _
      have hi2 : ∀ i, Continuous fun s => z ^ (e i + 1) • Q s (c i s) := fun i =>
        (hQ.clm_apply (hc i)).const_smul _
      have hi3 : ∀ i, Continuous fun s =>
          z ^ e i • P s (c i s) + z ^ (e i + 1) • Q s (c i s) := fun i => (hi1 i).add (hi2 i)
      rw [intervalIntegral.integral_finsetSum fun i _ => (hi3 i).intervalIntegrable _ _, Fintype.sum_sum_type,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_add ((hi1 i).intervalIntegrable _ _)
        ((hi2 i).intervalIntegrable _ _), intervalIntegral.integral_smul,
        intervalIntegral.integral_smul]
      rfl

lemma dsol_entire {P Q : ℝ → E →L[ℂ] E} (hP : Continuous P) (hQ : Continuous Q) (x₀ : E)
    (t : ℝ) : Differentiable ℂ fun z : ℂ => dsol (fun s => P s + z • Q s) x₀ t := by
  intro z
  obtain ⟨M, hM, hb⟩ := exists_bound hP |t|
  obtain ⟨N, hN, hb'⟩ := exists_bound hQ |t|
  have hR : 0 ≤ ‖z‖ + 1 := by positivity
  have h := Complex.differentiableOn_tsum_of_summable_norm (U := Metric.ball (0 : ℂ) (‖z‖ + 1))
    (F := fun n (z : ℂ) => dys (fun s => P s + z • Q s) x₀ n t)
    (summable_bound x₀ ((M + (‖z‖ + 1) * N) * |t|))
    (fun n => by
      obtain ⟨ι, _, e, c, -, hc⟩ := dys_poly hP hQ x₀ n
      simp only [hc]
      exact (Differentiable.fun_sum fun i _ =>
        (differentiable_id.pow (e i)).smul_const (c i t)).differentiableOn)
    Metric.isOpen_ball
    (fun n w hw => dys_bound' x₀ |t| _ (by positivity) (fun s hs => by
      have hw' : ‖w‖ ≤ ‖z‖ + 1 := by simpa using (mem_ball_zero_iff.1 hw).le
      refine (norm_add_le _ _).trans (add_le_add (hb s hs) ?_)
      rw [norm_smul]
      exact mul_le_mul hw' (hb' s hs) (norm_nonneg _) hR) n t le_rfl)
  exact (h z (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

lemma growth {L : ℝ → E →L[ℂ] E} (ph : ℝ → ℝ) (hp : Continuous ph) (u : ℝ → E)
    (hu : ∀ t, HasDerivAt u (L t (u t)) t) (t : ℝ) (ht : 0 ≤ t)
    (hb : ∀ s ∈ Set.Icc 0 t, ‖L s‖ ≤ ph s) :
    ‖u t‖ ≤ ‖u 0‖ * Real.exp (∫ s in (0 : ℝ)..t, ph s) := by
  have key : ∀ ε > 0, ‖u t‖ ≤ (‖u 0‖ + ε) * Real.exp ((∫ s in (0 : ℝ)..t, ph s) + ε * t) := by
    intro ε hε
    have hd : ∀ x, HasDerivAt (fun x => (‖u 0‖ + ε) * Real.exp ((∫ s in (0 : ℝ)..x, ph s) + ε * x))
        ((‖u 0‖ + ε) * (Real.exp ((∫ s in (0 : ℝ)..x, ph s) + ε * x) * (ph x + ε))) x := by
      intro x
      have h1 : HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, ph s) (ph x) x :=
        intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable _ _)
          hp.stronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt
      have h2 : HasDerivAt (fun x : ℝ => ε * x) ε x := by
        simpa using (hasDerivAt_id x).const_mul ε
      exact ((h1.add h2).exp).const_mul _
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary' (f := u) (a := 0) (b := t)
      (HasDerivAt.continuousOn fun x _ => hu x) (fun x _ => (hu x).hasDerivWithinAt) ?_
      (HasDerivAt.continuousOn fun x _ => hd x) (fun x _ => (hd x).hasDerivWithinAt) ?_
      ⟨ht, le_rfl⟩
    · simp [hε.le]
    · intro x hx heq
      have h1 : ‖L x (u x)‖ ≤ ph x * ‖u x‖ := ((L x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hb x ⟨hx.1, hx.2.le⟩) (norm_nonneg _))
      rw [heq] at h1
      have h2 : 0 < (‖u 0‖ + ε) * Real.exp ((∫ s in (0 : ℝ)..x, ph s) + ε * x) := by positivity
      have h3 := mul_pos hε h2
      nlinarith
  have hc : Filter.Tendsto (fun ε : ℝ => (‖u 0‖ + ε) * Real.exp ((∫ s in (0 : ℝ)..t, ph s) + ε * t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((‖u 0‖ + 0) *
        Real.exp ((∫ s in (0 : ℝ)..t, ph s) + 0 * t))) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact (Continuous.tendsto (by fun_prop) 0)
  have := ge_of_tendsto hc (eventually_nhdsWithin_of_forall key)
  simpa using this

end dyson

section gauss
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

lemma exp_moment (hW : IsPreBrownianReal W P) {ι : Type} [Fintype ι] (w : ι → ℝ) (r : ι → ℝ≥0) :
    ∫ ω, Real.exp (∑ i, w i * W (r i) ω) ∂P =
      Real.exp ((∑ i, ∑ j, w i * w j * (min (r i) (r j) : ℝ≥0)) / 2) := by
  have hG := hW.isGaussianProcess
  have hprob : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hY : IsGaussianProcess (fun i ω => w i * W (r i) ω) P := (hG.comp_right r).smul w
  have hZ : HasGaussianLaw (fun ω => ∑ i, w i * W (r i) ω) P :=
    hY.hasGaussianLaw_fun_sum (I := Finset.univ)
  have hint : ∀ i, Integrable (fun ω => w i * W (r i) ω) P := fun i =>
    (hW.integrable_eval (r i)).const_mul _
  have hmem : ∀ i, MemLp (fun ω => w i * W (r i) ω) 2 P := fun i =>
    (hY.hasGaussianLaw_eval i).memLp_two
  have hmean : ∫ ω, ∑ i, w i * W (r i) ω ∂P = 0 := by
    rw [integral_finsetSum _ fun i _ => hint i]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, hW.integral_eval, mul_zero]
  have hvar : Var[fun ω => ∑ i, w i * W (r i) ω; P] =
      ∑ i, ∑ j, w i * w j * (min (r i) (r j) : ℝ≥0) := by
    rw [variance_fun_sum' fun i _ => hmem i]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hW.covariance_fun_eval]
    ring
  have h := mgf_gaussianReal hZ.map_eq_gaussianReal 1
  rw [mgf, hmean, Real.coe_toNNReal _ (variance_nonneg _ _), hvar] at h
  simpa using h

lemma min_cons (n : ℕ) (c : Fin n → ℝ) (r : Fin n → ℝ≥0) (β : ℝ) (t : ℝ≥0) :
    ∑ i : Option (Fin n), ∑ j : Option (Fin n), (i.elim β c) * (j.elim β c) *
      (min (i.elim t r) (j.elim t r) : ℝ≥0) =
      β ^ 2 * t + 2 * β * ∑ i, c i * (min t (r i) : ℝ≥0) +
        ∑ i, ∑ j, c i * c j * (min (r i) (r j) : ℝ≥0) := by
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, min_self,
    Finset.sum_add_distrib]
  have h1 : ∑ i, c i * β * ((min (r i) t : ℝ≥0) : ℝ) = β * ∑ i, c i * ((min t (r i) : ℝ≥0) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [min_comm]; ring
  have h2 : ∑ i, β * c i * ((min t (r i) : ℝ≥0) : ℝ) = β * ∑ i, c i * ((min t (r i) : ℝ≥0) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h1, h2]
  ring

/-- S-transform of an exponential of the Brownian motion. -/
lemma sTransform_exp (hW : IsPreBrownianReal W P) (n : ℕ) (c : Fin n → ℝ) (r : Fin n → ℝ≥0)
    (k α β : ℝ) (t : ℝ≥0) :
    sTransform P W (fun ω => k * Real.exp (α + β * W t ω)) c r =
      k * Real.exp (α + β ^ 2 * t / 2 + β * ∑ i, c i * (min t (r i) : ℝ≥0)) := by
  have h := exp_moment hW (ι := Option (Fin n)) (fun i => i.elim β c) (fun i => i.elim t r)
  rw [min_cons] at h
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some] at h
  rw [sTransform]
  set q := ∑ i, ∑ j, c i * c j * ((min (r i) (r j) : ℝ≥0) : ℝ)
  have h1 : ∀ ω, k * Real.exp (α + β * W t ω) * Real.exp (∑ i, c i * W (r i) ω - q / 2) =
      (k * Real.exp (α - q / 2)) * Real.exp (β * W t ω + ∑ i, c i * W (r i) ω) := by
    intro ω
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  simp only [h1]
  rw [integral_const_mul, h, mul_assoc, ← Real.exp_add]
  congr 2
  ring

end gauss

section steps

lemma step_prim_deriv {n : ℕ} (a b : ℝ) (c : Fin n → ℝ) (r : Fin n → ℝ≥0) (s : ℝ)
    (hs : ∀ i, s ≠ (r i : ℝ)) :
    HasDerivAt (fun s : ℝ => a * s + b * ∑ i, c i * min s (r i : ℝ)) (a + b * stepFn c r s) s := by
  have h1 : ∀ i, HasDerivAt (fun s : ℝ => c i * min s (r i)) (if s ≤ r i then c i else 0) s := by
    intro i
    rcases lt_or_gt_of_ne (hs i) with h | h
    · rw [if_pos h.le]
      have : (fun s : ℝ => c i * min s (r i)) =ᶠ[nhds s] fun s => c i * s := by
        filter_upwards [gt_mem_nhds h] with x hx
        rw [min_eq_left (le_of_lt hx)]
      simpa using ((hasDerivAt_id s).const_mul (c i)).congr_of_eventuallyEq this
    · rw [if_neg (not_le.2 h)]
      have : (fun s : ℝ => c i * min s (r i)) =ᶠ[nhds s] fun _ => c i * r i := by
        filter_upwards [lt_mem_nhds h] with x hx
        rw [min_eq_right (le_of_lt hx)]
      exact (hasDerivAt_const s (c i * (r i : ℝ))).congr_of_eventuallyEq this
  have h2 : HasDerivAt (fun s : ℝ => a * s) a s := by
    simpa using (hasDerivAt_id s).const_mul a
  exact h2.add ((HasDerivAt.fun_sum fun i _ => h1 i).const_mul b)

lemma stepFn_meas {n : ℕ} (c : Fin n → ℝ) (r : Fin n → ℝ≥0) : Measurable (stepFn c r) := by
  unfold stepFn
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma stepFn_bound {n : ℕ} (c : Fin n → ℝ) (r : Fin n → ℝ≥0) (s : ℝ) :
    ‖stepFn c r s‖ ≤ ∑ i, |c i| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs <;> simp

lemma step_integrable {n : ℕ} (a b : ℝ) (c : Fin n → ℝ) (r : Fin n → ℝ≥0) (g : ℝ → ℝ)
    (hg : Continuous g) (x y : ℝ) :
    IntervalIntegrable (fun s => (a + b * stepFn c r s) * g s) volume x y := by
  have h1 : IntervalIntegrable (fun s => a + b * stepFn c r s) volume x y := by
    refine (intervalIntegrable_const (c := |a| + |b| * ∑ i, |c i|)).mono_fun
      ((measurable_const.add (measurable_const.mul (stepFn_meas c r))).aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun s => ?_
    have h2 := stepFn_bound c r s
    have h3 : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ |a| + |b| * ∑ i, |c i|)]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  exact h1.mul_continuousOn hg.continuousOn

lemma step_ftc {n : ℕ} (a b : ℝ) (c : Fin n → ℝ) (r : Fin n → ℝ≥0) (F f : ℝ → ℝ)
    (hF : Continuous F)
    (hd : ∀ s : ℝ, (∀ i, s ≠ (r i : ℝ)) → HasDerivAt F (f s) s)
    (t : ℝ) (hi : IntervalIntegrable f volume 0 t) :
    ∫ s in (0 : ℝ)..t, f s = F t - F 0 :=
  integral_eq_of_hasDerivAt_off_countable F f (s := Set.range fun i => (r i : ℝ))
    (Set.countable_range _) hF.continuousOn
    (fun s hs => hd s fun i h => hs.2 ⟨i, h.symm⟩) hi

lemma step_cont {n : ℕ} (a b : ℝ) (c : Fin n → ℝ) (r : Fin n → ℝ≥0) :
    Continuous fun s : ℝ => a * s + b * ∑ i, c i * min s (r i) := by
  fun_prop

lemma step_int {n : ℕ} (a b : ℝ) (c : Fin n → ℝ) (r : Fin n → ℝ≥0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (a + b * stepFn c r s) = a * t + b * ∑ i, c i * min t (r i) := by
  have hi := step_integrable a b c r (fun _ => 1) continuous_const 0 t
  simp only [mul_one] at hi
  rw [step_ftc a b c r _ _ (step_cont a b c r) (step_prim_deriv a b c r) t hi]
  simp

end steps

theorem OMA.solution : type_of% @OMA.S_mo_267643.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ _ A B hA hB x₀
    have hLc : ∀ ζ : ℝ → ℂ, Continuous ζ → Continuous fun s => A s + ζ s • B s := fun ζ hζ =>
      hA.add (hζ.smul hB)
    have hsol : ∀ ζ u, IsSSolution A B ζ x₀ u →
        u 0 = x₀ ∧ ∀ t, HasDerivAt u ((A t + ζ t • B t) (u t)) t := fun ζ u h => ⟨h.1, h.2⟩
    refine ⟨fun ζ hζ => ?_, fun ζ η hζ hη U hU t => ?_, fun ζ hζ u hu t ht a b hab => ?_⟩
    · refine ⟨dsol (fun s => A s + ζ s • B s) x₀,
        ⟨dsol_zero _ _, fun t => dsol_deriv (hLc ζ hζ) x₀ t⟩, fun u hu => ?_⟩
      exact sol_unique (hLc ζ hζ) _ _ (by rw [hu.1, dsol_zero]) (hsol ζ u hu).2
        (dsol_deriv (hLc ζ hζ) x₀)
    · have h := dsol_entire (hLc ζ hζ) (hη.smul hB) x₀ t
      have he : (fun z => U z t) =
          fun z => dsol (fun s => (A s + ζ s • B s) + z • (η s • B s)) x₀ t := by
        funext z
        have hz : Continuous fun s => ζ s + z * η s := hζ.add (continuous_const.mul hη)
        have e1 : (fun s => (A s + ζ s • B s) + z • (η s • B s)) =
            fun s => A s + (ζ s + z * η s) • B s := by
          funext s
          rw [add_smul, mul_smul, add_assoc]
        rw [e1]
        exact congrFun (sol_unique (hLc _ hz) _ _ (by rw [(hU z).1, dsol_zero]) (hsol _ _ (hU z)).2
          (dsol_deriv (hLc _ hz) x₀)) t
      rw [he]
      exact h
    · have hc2 : Continuous fun s => ‖ζ s‖ ^ 2 / 2 := by fun_prop
      have h := growth (L := fun s => A s + ζ s • B s) (fun s => (a + b ^ 2 / 2) + ‖ζ s‖ ^ 2 / 2)
        (continuous_const.add hc2) u (hsol ζ u hu).2 t ht (fun s hs => by
          obtain ⟨h1, h2⟩ := hab s hs
          have h3 : ‖ζ s • B s‖ ≤ ‖ζ s‖ * b := by
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          refine (norm_add_le _ _).trans ?_
          nlinarith [sq_nonneg (‖ζ s‖ - b)])
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _), intervalIntegral.integral_const,
        intervalIntegral.integral_div, Real.exp_add, ← mul_assoc, hu.1] at h
      simpa [mul_comm t] using h
  · intro a b x₀ ζ hζ u hu
    have hg : Continuous fun s => a + b * ζ s := by fun_prop
    have hL : Continuous fun s => (a • ContinuousLinearMap.id ℂ ℂ) +
        ζ s • (b • ContinuousLinearMap.id ℂ ℂ) := continuous_const.add (hζ.smul continuous_const)
    refine congrFun (sol_unique hL _ (fun t => x₀ * Complex.exp (∫ s in (0 : ℝ)..t, (a + b * ζ s)))
      (by simp [hu.1]) hu.2 fun t => ?_)
    refine (((prim_deriv hg t).cexp).const_mul x₀).congr_deriv ?_
    simp
    ring
  · intro Ω _ P W hW x₀ a b n c r
    have hS : ∀ t : ℝ≥0, sTransform P W (gbm W x₀ a b t) c r =
        x₀ * Real.exp (a * t + b * ∑ i, c i * min (t : ℝ) (r i)) := by
      intro t
      have h := sTransform_exp hW n c r x₀ ((a - b ^ 2 / 2) * t) b t
      have e : gbm W x₀ a b t = fun ω => x₀ * Real.exp ((a - b ^ 2 / 2) * t + b * W t ω) := rfl
      rw [e, h]
      congr 2
      simp only [NNReal.coe_min]
      ring
    refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
    · rw [hS, step_int]
    · have hF : Continuous fun s : ℝ => x₀ * Real.exp (a * s + b * ∑ i, c i * min s (r i)) :=
        continuous_const.mul (Real.continuous_exp.comp (step_cont a b c r))
      have h1 := step_ftc a b c r (fun s : ℝ => x₀ * Real.exp (a * s + b * ∑ i, c i * min s (r i : ℝ)))
        (fun s : ℝ => (a + b * stepFn c r s) *
          (x₀ * Real.exp (a * s + b * ∑ i, c i * min s (r i : ℝ)))) hF
        (fun s hs => (((step_prim_deriv a b c r s hs).exp).const_mul x₀).congr_deriv (by ring))
        t (step_integrable a b c r _ hF 0 t)
      have h2 : ∫ s in (0 : ℝ)..t, (a + b * stepFn c r s) *
          sTransform P W (gbm W x₀ a b s.toNNReal) c r =
          ∫ s in (0 : ℝ)..t, (a + b * stepFn c r s) *
          (x₀ * Real.exp (a * s + b * ∑ i, c i * min s (r i))) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.2)] at hs
        simp only [hS, Real.coe_toNNReal s hs.1]
      rw [h2, h1, hS]
      simp
    · have h := sTransform_exp hW n c r (x₀ ^ 2) (2 * ((a - b ^ 2 / 2) * t)) (2 * b) t
      have e : (fun ω => gbm W x₀ a b t ω ^ 2) =
          fun ω => x₀ ^ 2 * Real.exp (2 * ((a - b ^ 2 / 2) * t) + 2 * b * W t ω) := by
        funext ω
        rw [gbm, mul_pow, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
      have h3 : ∀ y : ℝ, (x₀ * Real.exp y) ^ 2 = x₀ ^ 2 * Real.exp (2 * y) := by
        intro y
        rw [mul_pow, ← Real.exp_nat_mul]
        norm_num
      rw [e, h, hS, h3, mul_left_comm (Real.exp _) (x₀ ^ 2), ← Real.exp_add]
      congr 2
      simp only [NNReal.coe_min]
      ring
