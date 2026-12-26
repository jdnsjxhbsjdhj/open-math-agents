import OMAStatements.S_mo_35616
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_35616

namespace OMA_Helpers

lemma levy_exists (μ : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (f : ℝ → ℂ)
    (hf : ContinuousAt f 0) (h : ∀ t, Tendsto (fun n ↦ charFun (μ n) t) atTop (𝓝 (f t))) :
    ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν), ∀ t, charFun ν t = f t := by
  have ht := isTightMeasureSet_of_tendsto_charFun hf h
  let M : ℕ → ProbabilityMeasure ℝ := fun n => ⟨μ n, inferInstance⟩
  have hc : IsCompact (closure (Set.range M)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert ht using 1
    ext x
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨_, ⟨n, rfl⟩, rfl⟩
  let U := Filter.hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨ν, -, hν⟩ := hc.ultrafilter_le_nhds (U.map M) (by
    refine le_trans ?_ (monotone_principal subset_closure)
    simp)
  have hν' : Tendsto M U (𝓝 ν) := hν
  refine ⟨ν, inferInstance, fun t => ?_⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at hν'
  have h2 := hν' (BoundedContinuousFunction.innerProbChar t)
  simp_rw [← charFun_eq_integral_innerProbChar] at h2
  exact tendsto_nhds_unique h2 ((h t).mono_left hU)

lemma pow_exists (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) :
    ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν), ∀ t, charFun ν t = charFun μ t ^ k := by
  induction k with
  | zero => exact ⟨Measure.dirac 0, inferInstance, fun t => by simp⟩
  | succ k ih =>
    obtain ⟨ν, _, h⟩ := ih
    exact ⟨ν ∗ μ, inferInstance, fun t => by rw [charFun_conv, h, pow_succ]⟩

lemma expo_cont (α : ℝ) (hα : 0 < α) (c : ℂ) : ContinuousAt (expo α c) 0 := by
  have h0 : expo α c 0 = 0 := by simp [expo, Real.zero_rpow hα.ne']
  rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
  have : (fun t => ‖expo α c t‖) = fun t => |t| ^ α * ‖c‖ := by
    ext t
    unfold expo
    split_ifs with h
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), abs_of_nonneg h]
    · push Not at h
      have : 0 ≤ -t := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), abs_of_neg h]
      simp
  rw [this]
  have h1 : ContinuousAt (fun t : ℝ => |t| ^ α * ‖c‖) 0 :=
    (continuous_abs.continuousAt.rpow_const (Or.inr hα.le)).mul_const _
  simpa [ContinuousAt, Real.zero_rpow hα.ne'] using h1

lemma key_pos (α : ℝ) (hα : 0 < α) (c : ℂ) (μ : Measure ℝ) (hA : Attracted α c μ)
    (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => (n : ℂ) * (charFun μ ((n : ℝ) ^ (-(1 / α)) * t) - 1)) atTop
      (𝓝 (-(((t ^ α : ℝ) : ℂ) * c))) := by
  have hu : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / α)) * t) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have := ((tendsto_rpow_neg_atTop (y := 1 / α) (by positivity)).comp
        tendsto_natCast_atTop_atTop).mul_const t
      simpa using this
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      exact mul_pos (Real.rpow_pos_of_pos this _) ht
  have h1 := ((Tendsto.comp hA hu).const_mul ((t ^ α : ℝ) : ℂ)).neg
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ((n : ℝ) ^ (-(1 / α)) * t) ^ α = t ^ α / n := by
    rw [Real.mul_rpow (by positivity) ht.le, ← Real.rpow_mul hn'.le]
    have : -(1 / α) * α = -1 := by field_simp
    rw [this, Real.rpow_neg_one]
    field_simp
  simp only [Function.comp]
  rw [e]
  have h3 : ((t ^ α : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos ht α).ne'
  have h4 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.ofReal_div, Complex.ofReal_natCast]
  field_simp
  ring

lemma key_all (α : ℝ) (hα : 0 < α) (c : ℂ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hA : Attracted α c μ) (t : ℝ) :
    Tendsto (fun n : ℕ => (n : ℂ) * (charFun μ ((n : ℝ) ^ (-(1 / α)) * t) - 1)) atTop
      (𝓝 (-expo α c t)) := by
  rcases lt_trichotomy t 0 with h | h | h
  · have h1 := key_pos α hα c μ hA (-t) (by linarith)
    have h2 := (Complex.continuous_conj.tendsto _).comp h1
    have e : -expo α c t = (starRingEnd ℂ) (-(((((-t) ^ α : ℝ)) : ℂ) * c)) := by
      simp only [expo, if_neg (not_le.2 h), map_neg, map_mul, Complex.conj_ofReal]
    rw [e]
    refine h2.congr fun n => ?_
    simp only [Function.comp, map_mul, map_sub, map_one, Complex.conj_natCast]
    rw [← charFun_neg]
    simp
  · subst h
    simp [expo, Real.zero_rpow hα.ne']
  · have h1 := key_pos α hα c μ hA t h
    simpa only [expo, if_pos h.le] using h1

lemma key_pow (α : ℝ) (hα : 0 < α) (c : ℂ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hA : Attracted α c μ) (t : ℝ) (N : ℕ → ℕ) (s : ℝ)
    (hN : Tendsto (fun n : ℕ => (N n : ℝ) / n) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ => charFun μ ((n : ℝ) ^ (-(1 / α)) * t) ^ N n) atTop
      (𝓝 (Complex.exp (-((s : ℂ) * expo α c t)))) := by
  have h1 := key_all α hα c μ hA t
  have h2 := Complex.tendsto_nat_mul_log_one_add_of_tendsto h1
  have h3 : Tendsto (fun n : ℕ => ((N n / n : ℝ) : ℂ)) atTop (𝓝 (s : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp hN
  have h4 := (Complex.continuous_exp.tendsto _).comp (h3.mul h2)
  rw [mul_neg] at h4
  refine h4.congr' ?_
  have h5 : Tendsto (fun n : ℕ => charFun μ ((n : ℝ) ^ (-(1 / α)) * t) - 1) atTop (𝓝 0) := by
    have h6 := h1.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ))
    rw [mul_zero] at h6
    refine h6.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h4 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  filter_upwards [eventually_gt_atTop 0, h5.eventually_ne (show (0 : ℂ) ≠ -1 by simp)] with n hn hne
  have h4 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h7 : charFun μ ((n : ℝ) ^ (-(1 / α)) * t) ≠ 0 := by
    intro h; apply hne; rw [h]; simp
  simp only [Function.comp, add_sub_cancel]
  rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, ← mul_assoc,
    div_mul_cancel₀ _ h4, Complex.exp_nat_mul, Complex.exp_log h7]

lemma weights (φ : ℝ → ℂ) (h0 : φ 0 = 1) (p : ℕ → ℕ) (hp : Monotone p) (θ : ℕ → ℝ) (m : ℕ) :
    ∃ w : ℕ → ℝ, (∀ x : ℕ → ℝ, ∑ j ∈ Finset.range m, θ j * ∑ k ∈ Finset.Ico (p j) (p (j + 1)), x k
      = ∑ k ∈ Finset.range (p m), w k * x k) ∧
      ∏ k ∈ Finset.range (p m), φ (w k) = ∏ j ∈ Finset.range m, φ (θ j) ^ (p (j + 1) - p j) := by
  induction m with
  | zero => exact ⟨0, by simp, by simp [h0]⟩
  | succ m ih =>
    obtain ⟨w, h1, h2⟩ := ih
    refine ⟨fun k => if k < p m then w k else θ m, fun x => ?_, ?_⟩
    · rw [Finset.sum_range_succ, h1, ← Finset.sum_range_add_sum_Ico _ (hp (Nat.le_succ m)),
        Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun k hk => by simp only [if_pos (Finset.mem_range.1 hk)]
      · exact Finset.sum_congr rfl fun k hk => by
          simp only [if_neg (not_lt.2 (Finset.mem_Ico.1 hk).1)]
    · rw [Finset.prod_range_succ, ← h2, ← Finset.prod_range_mul_prod_Ico _ (hp (Nat.le_succ m))]
      congr 1
      · exact Finset.prod_congr rfl fun k hk => by simp only [if_pos (Finset.mem_range.1 hk)]
      · rw [Finset.prod_congr rfl (g := fun _ => φ (θ m)) fun k hk => by
          simp only [if_neg (not_lt.2 (Finset.mem_Ico.1 hk).1)]]
        simp

lemma lin_char {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (μ : Measure ℝ) (hX : iIndepFun X P) (hL : ∀ i, HasLaw (X i) μ P)
    (w : ℕ → ℝ) (s : Finset ℕ) (t : ℝ) :
    charFun (P.map fun ω => ∑ k ∈ s, w k * X k ω) t = ∏ k ∈ s, charFun μ (w k * t) := by
  have hm : ∀ i, AEMeasurable (X i) P := fun i => (hL i).aemeasurable
  have h1 : iIndepFun (fun i ω => w i * X i ω) P :=
    hX.comp (fun i x => w i * x) (fun i => by fun_prop)
  rw [(h1.restrict _).charFun_map_fun_finsetSum_eq_prod (fun i _ => (hm i).const_mul _),
    Finset.prod_apply]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [charFun_map_mul_comp (hm k), (hL k).map_eq]

lemma part1 (α : ℝ) (c : ℂ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (hα : 0 < α)
    (hA : Attracted α c μ) :
      ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν), (∀ t, charFun ν t = Complex.exp (-expo α c t)) ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ),
          iIndepFun X P → (∀ i, HasLaw (X i) μ P) →
          TendstoInDistribution (fun (n : ℕ) ω => (n : ℝ) ^ (-(1 / α)) * ∑ k ∈ Finset.range n, X k ω) atTop
            (id : ℝ → ℝ) (fun _ => P) ν ∧
          ∀ τ : ℕ → ℝ, Monotone τ → 0 ≤ τ 0 → ∀ (θ : ℕ → ℝ) (m : ℕ),
            Tendsto (fun n : ℕ => ∫ ω, Complex.exp (((∑ j ∈ Finset.range m, θ j * ((n : ℝ) ^ (-(1 / α)) *
                ∑ k ∈ Finset.Ico ⌊τ j * n⌋₊ ⌊τ (j + 1) * n⌋₊, X k ω) : ℝ) : ℂ) * Complex.I) ∂P) atTop
              (𝓝 (∏ j ∈ Finset.range m, Complex.exp (-(((τ (j + 1) - τ j : ℝ) : ℂ) * expo α c (θ j))))) := by
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hk : ∀ t, Tendsto (fun n : ℕ => charFun μ ((n : ℝ) ^ (-(1 / α)) * t) ^ n) atTop
      (𝓝 (Complex.exp (-expo α c t))) := fun t => by
    simpa using key_pow α hα c μ hA t (fun n => n) 1 hone
  obtain ⟨ν, hν, hc⟩ : ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
      ∀ t, charFun ν t = Complex.exp (-expo α c t) := by
    choose ρ hρ hρc using fun n : ℕ => pow_exists μ n
    have : ∀ n : ℕ, IsProbabilityMeasure ((ρ n).map (fun x => (n : ℝ) ^ (-(1 / α)) * x)) :=
      fun n => Measure.isProbabilityMeasure_map (by fun_prop)
    refine levy_exists (fun n : ℕ => (ρ n).map (fun x => (n : ℝ) ^ (-(1 / α)) * x)) _ ?_ ?_
    · exact Complex.continuous_exp.continuousAt.comp (expo_cont α hα c).neg
    · intro t
      simp only [charFun_map_mul, hρc]
      exact hk t
  refine ⟨ν, hν, hc, ?_⟩
  intro Ω _ P _ X hX hL
  have hm : ∀ i, AEMeasurable (X i) P := fun i => (hL i).aemeasurable
  refine ⟨⟨fun n => (Finset.aemeasurable_fun_sum _ fun i _ => hm i).const_mul _, by fun_prop, ?_⟩, ?_⟩
  · refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id, hc]
    refine (hk t).congr fun n => ?_
    have := lin_char P X μ hX hL (fun _ => (n : ℝ) ^ (-(1 / α))) (Finset.range n) t
    simp only [← Finset.mul_sum, Finset.prod_const, Finset.card_range] at this
    exact this.symm
  · intro τ hτ h0 θ m
    have hτ0 : ∀ j, 0 ≤ τ j := fun j => h0.trans (hτ (Nat.zero_le j))
    have hp : ∀ n : ℕ, Monotone fun j => ⌊τ j * n⌋₊ := fun n i j hij =>
      Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ hij) (Nat.cast_nonneg n))
    have e : ∀ n : ℕ, ∫ ω, Complex.exp (((∑ j ∈ Finset.range m, θ j * ((n : ℝ) ^ (-(1 / α)) *
                ∑ k ∈ Finset.Ico ⌊τ j * n⌋₊ ⌊τ (j + 1) * n⌋₊, X k ω) : ℝ) : ℂ) * Complex.I) ∂P =
        ∏ j ∈ Finset.range m, charFun μ ((n : ℝ) ^ (-(1 / α)) * θ j) ^
          (⌊τ (j + 1) * n⌋₊ - ⌊τ j * n⌋₊) := by
      intro n
      obtain ⟨w, h1, h2⟩ := weights (charFun μ) (by simp) _ (hp n)
        (fun j => (n : ℝ) ^ (-(1 / α)) * θ j) m
      have h3 := lin_char P X μ hX hL w (Finset.range ⌊τ m * n⌋₊) 1
      simp only [mul_one] at h3
      rw [← h2, ← h3, charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
      congr 1
      ext ω
      rw [← h1]
      simp only [Complex.ofReal_one, one_mul]
      congr 4
      ext j
      ring
    simp_rw [e]
    refine tendsto_finsetProd _ fun j _ => ?_
    refine key_pow α hα c μ hA (θ j) (fun n => ⌊τ (j + 1) * n⌋₊ - ⌊τ j * n⌋₊) _ ?_
    have f : ∀ j, Tendsto (fun n : ℕ => (⌊τ j * n⌋₊ : ℝ) / n) atTop (𝓝 (τ j)) := fun j =>
      (tendsto_nat_floor_mul_div_atTop (hτ0 j)).comp tendsto_natCast_atTop_atTop
    refine ((f (j + 1)).sub (f j)).congr fun n => ?_
    rw [Nat.cast_sub (hp n (Nat.le_succ j)), sub_div]

lemma part2a (α : ℝ) (c : ℂ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hA : Attracted α c μ) (h1 : α < 1) (hc : c ≠ 0) : ¬ Integrable id μ := by
  intro hi
  have hd : DifferentiableAt ℝ (charFun μ) 0 := by
    have := contDiff_charFun (μ := μ) (n := 1) (by simpa using (memLp_one_iff_integrable.2 hi))
    exact (this.differentiable (by simp)).differentiableAt
  have h2 := hd.hasDerivAt.tendsto_slope_zero_right
  have h3 : Tendsto (fun t : ℝ => ((t ^ (1 - α) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun t : ℝ => ((t ^ (1 - α) : ℝ) : ℂ)) 0 :=
      Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_rpow_const _ _ (Or.inr (by linarith)))
    have h := this.tendsto
    simp only [Real.zero_rpow (show 1 - α ≠ 0 by linarith), Complex.ofReal_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h4 := (h2.neg).mul h3
  rw [mul_zero] at h4
  refine hc (tendsto_nhds_unique hA (h4.congr' ?_))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : (0 : ℝ) < t := ht
  have h5 : ((t ^ α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos ht α).ne'
  have h6 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [Real.rpow_sub ht, Real.rpow_one, Complex.ofReal_div]
  simp only [zero_add, charFun_zero, probReal_univ, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_one]
  field_simp
  ring

lemma part2b (α : ℝ) (c : ℂ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hA : Attracted α c μ) (h1 : α < 2) (hc : c.re ≠ 0) : ¬ MemLp id 2 μ := by
  intro hi
  have hi2 : Integrable (fun x : ℝ => x ^ 2) μ := hi.integrable_sq
  have hre : ∀ t : ℝ, (1 - charFun μ t).re = ∫ x, (1 - Real.cos (t * x)) ∂μ := by
    intro t
    have hint : Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) μ := by
      refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    have h := integral_re hint
    rw [charFun_apply_real, Complex.sub_re, Complex.one_re]
    rw [integral_sub (integrable_const _) (Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun x => by simpa using Real.abs_cos_le_one _))]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    congr 1
    refine Eq.trans h.symm ?_
    congr 1
    ext x
    rw [← Complex.ofReal_mul]
    exact Complex.exp_ofReal_mul_I_re _
  have h2 : Tendsto (fun t : ℝ => ((1 - charFun μ t) / ((t ^ α : ℝ) : ℂ)).re) (𝓝[>] 0) (𝓝 c.re) :=
    (Complex.continuous_re.tendsto _).comp hA
  have h3 : Tendsto (fun t : ℝ => t ^ (2 - α) * ((∫ x, x ^ 2 ∂μ) / 2)) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun t : ℝ => t ^ (2 - α) * ((∫ x, x ^ 2 ∂μ) / 2)) 0 :=
        (Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))).mul_const _
    have h := this.tendsto
    simp only [Real.zero_rpow (show 2 - α ≠ 0 by linarith), zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine hc (tendsto_nhds_unique h2 (squeeze_zero' ?_ ?_ h3))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : (0 : ℝ) < t := ht
    rw [Complex.div_ofReal_re, hre]
    exact div_nonneg (integral_nonneg fun x => by simpa using Real.cos_le_one _) (by positivity)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : (0 : ℝ) < t := ht
    rw [Complex.div_ofReal_re, hre, div_le_iff₀ (by positivity)]
    have e : t ^ (2 - α) * ((∫ x, x ^ 2 ∂μ) / 2) * t ^ α = ∫ x, t ^ 2 / 2 * x ^ 2 ∂μ := by
      rw [integral_const_mul]
      have : t ^ (2 - α) * t ^ α = t ^ 2 := by
        rw [← Real.rpow_add ht]; norm_num
      linear_combination ((∫ x, x ^ 2 ∂μ) / 2) * this
    rw [e]
    refine integral_mono (Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun x => ?_))
      (hi2.const_mul _) fun x => ?_
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Real.cos_le_one (t * x), Real.neg_one_le_cos (t * x)]
    · have := Real.one_sub_sq_div_two_le_cos (x := t * x)
      simp only
      nlinarith

noncomputable def b (α : ℝ) (n : ℕ) : ℝ := (-1) ^ n * Ring.choose α (n + 1)

lemma b_nonneg (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (n : ℕ) : 0 ≤ b α n := by
  induction n with
  | zero => simpa [b, Ring.choose_one_right] using h0.le
  | succ n ih =>
    have h := Ring.choose_smul_choose α (Nat.le_succ (n + 1))
    simp only [Nat.succ_eq_add_one, Nat.choose_succ_self_right, Nat.add_sub_cancel_left,
      Ring.choose_one_right, nsmul_eq_mul] at h
    have h2 : ((n + 1 + 1 : ℕ) : ℝ) * b α (n + 1) = b α n * ((n + 1 : ℕ) - α) := by
      unfold b
      rw [pow_succ]
      linear_combination (-(-1) ^ n) * h
    have h3 : 0 ≤ b α n * ((n + 1 : ℕ) - α) := by
      refine mul_nonneg ih ?_
      push_cast
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [← h2] at h3
    exact nonneg_of_mul_nonneg_right h3 (by positivity)

lemma hs1 (α : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n => (b α n : ℂ) * z ^ (n + 1)) (1 - (1 - z) ^ (α : ℂ)) := by
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (α : ℂ))).hasSum (y := -z)
    (by simpa [← ENNReal.ofReal_one, Metric.eball_ofReal] using hz)
  rw [← hasSum_nat_add_iff' 1] at h
  have h2 := h.neg
  have e1 : ∀ n, (b α n : ℂ) * z ^ (n + 1) =
      -(binomialSeries ℂ (α : ℂ) (n + 1)) fun _ => -z := by
    intro n
    simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, b]
    rw [← Complex.ofReal_choose, neg_pow z]
    push_cast
    ring
  have e2 : 1 - (1 - z) ^ (α : ℂ) = -((1 + (0 + -z)) ^ (α : ℂ) -
      ∑ i ∈ Finset.range 1, (binomialSeries ℂ (α : ℂ) i) fun _ => -z) := by
    rw [Finset.sum_range_one, binomialSeries_apply, Ring.choose_zero_right]
    simp [sub_eq_add_neg]
  rw [funext e1, e2]
  exact h2

lemma G_cont (α : ℝ) (h0 : 0 < α) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Tendsto (fun r : ℝ => 1 - (1 - (r : ℂ) * z) ^ (α : ℂ)) (𝓝[<] 1) (𝓝 (1 - (1 - z) ^ (α : ℂ))) := by
  have h1 : ContinuousAt (fun w : ℂ => w ^ (α : ℂ)) (1 - z) := by
    refine Complex.continuousAt_cpow_const_of_re_pos (Or.inl ?_) (by simpa using h0)
    have := (Complex.re_le_norm z).trans hz
    simpa using this
  have h2 : Tendsto (fun r : ℝ => 1 - (r : ℂ) * z) (𝓝[<] 1) (𝓝 (1 - z)) := by
    have : Continuous (fun r : ℝ => 1 - (r : ℂ) * z) := by fun_prop
    have h := this.tendsto 1
    simp only [Complex.ofReal_one, one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact (h1.tendsto.comp h2).const_sub 1

lemma b_summable (α : ℝ) (h0 : 0 < α) (h1 : α < 1) : Summable (b α) := by
  refine summable_of_sum_range_le (c := 1) (b_nonneg α h0 h1) fun N => ?_
  have h2 : Tendsto (fun r : ℝ => ∑ n ∈ Finset.range N, b α n * r ^ (n + 1)) (𝓝[<] 1)
      (𝓝 (∑ n ∈ Finset.range N, b α n)) := by
    have : Continuous (fun r : ℝ => ∑ n ∈ Finset.range N, b α n * r ^ (n + 1)) := by fun_prop
    have h := this.tendsto 1
    simp only [one_pow, mul_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto h2 ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  have h3 := hs1 α (r : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2)
  have e : (1 - (1 - (r : ℂ)) ^ (α : ℂ)) = ((1 - (1 - r) ^ α : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_cpow (by linarith [hr.2])]
    simp
  rw [e] at h3
  have h4 : HasSum (fun n => b α n * r ^ (n + 1)) (1 - (1 - r) ^ α) := by
    rw [← Complex.hasSum_ofReal]
    simpa using h3
  refine (sum_le_hasSum _ (fun n _ => mul_nonneg (b_nonneg α h0 h1 n) (pow_nonneg hr.1.le _)) h4).trans ?_
  have : 0 ≤ (1 - r) ^ α := Real.rpow_nonneg (by linarith [hr.2]) _
  linarith

lemma b_tsum (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ∑' n, (b α n : ℂ) * z ^ (n + 1) = 1 - (1 - z) ^ (α : ℂ) := by
  refine tendsto_nhds_unique ?_ (G_cont α h0 z hz)
  have h2 : Tendsto (fun r : ℝ => ∑' n, (b α n : ℂ) * ((r : ℂ) * z) ^ (n + 1)) (𝓝[<] 1)
      (𝓝 (∑' n, (b α n : ℂ) * z ^ (n + 1))) := by
    refine tendsto_tsum_of_dominated_convergence (b_summable α h0 h1) (fun n => ?_) ?_
    · have : Continuous (fun r : ℝ => (b α n : ℂ) * ((r : ℂ) * z) ^ (n + 1)) := by fun_prop
      have h := this.tendsto 1
      simp only [Complex.ofReal_one, one_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr n
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (b_nonneg α h0 h1 n), norm_pow, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      refine mul_le_of_le_one_right (b_nonneg α h0 h1 n) (pow_le_one₀ ?_ ?_)
      · exact mul_nonneg hr.1.le (norm_nonneg _)
      · exact mul_le_one₀ hr.2.le (norm_nonneg _) hz
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  refine (hs1 α _ ?_).tsum_eq
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  exact (mul_le_of_le_one_right hr.1.le hz).trans_lt hr.2

lemma b_one (α : ℝ) (h0 : 0 < α) (h1 : α < 1) : HasSum (b α) 1 := by
  have h := b_tsum α h0 h1 1 (by simp)
  have h2 : ((∑' n, b α n : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_tsum]
    simpa [Complex.zero_cpow (show (α : ℂ) ≠ 0 by exact_mod_cast h0.ne')] using h
  have h3 : ∑' n, b α n = 1 := by exact_mod_cast h2
  exact h3 ▸ (b_summable α h0 h1).hasSum

lemma asym (α : ℝ) (h0 : 0 < α) :
    Tendsto (fun t : ℝ => (1 - Complex.exp (t * Complex.I)) ^ (α : ℂ) / ((t ^ α : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (Complex.exp (-((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I))) := by
  have hd : HasDerivAt (fun t : ℝ => 1 - Complex.exp (t * Complex.I)) (-Complex.I) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
    simpa using (h1.cexp).const_sub 1
  have h2 := hd.tendsto_slope_zero_right
  have hI : -Complex.I ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
  have h3 := (continuousAt_cpow_const (b := (α : ℂ)) hI).tendsto.comp h2
  have e : (-Complex.I) ^ (α : ℂ) = Complex.exp (-((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (by simp), Complex.log_neg_I]
    congr 1
    push_cast
    ring
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : (0 : ℝ) < t := ht
  have h6 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Function.comp, zero_add, Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self,
    sub_zero, Complex.real_smul]
  by_cases hw : 1 - Complex.exp (t * Complex.I) = 0
  · have : (α : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    simp [hw, Complex.zero_cpow this]
  · rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by simpa using h6) hw),
      Complex.log_ofReal_mul (inv_pos.2 ht) hw, add_mul, Complex.exp_add,
      ← Complex.cpow_def_of_ne_zero hw, Real.log_inv, Real.rpow_def_of_pos ht, Complex.ofReal_exp,
      div_eq_mul_inv, ← Complex.exp_neg, mul_comm]
    congr 2
    push_cast
    ring

lemma part3 (α : ℝ) (h0 : 0 < α) (h1 : α < 1) : ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
      μ (Set.range fun n : ℕ => ((n + 1 : ℕ) : ℝ))ᶜ = 0 ∧
        Attracted α (Complex.exp (-((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I)) μ := by
  let p : PMF ℕ := ⟨fun n => ENNReal.ofReal (b α n), by
    have := ENNReal.summable.hasSum (f := fun n => ENNReal.ofReal (b α n))
    rwa [← ENNReal.ofReal_tsum_of_nonneg (b_nonneg α h0 h1) (b_summable α h0 h1),
      (b_one α h0 h1).tsum_eq, ENNReal.ofReal_one] at this⟩
  have hp : ∀ n, (p n).toReal = b α n := fun n => ENNReal.toReal_ofReal (b_nonneg α h0 h1 n)
  have hm : Measurable (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) := measurable_of_countable _
  refine ⟨p.toMeasure.map (fun n : ℕ => ((n + 1 : ℕ) : ℝ)),
    Measure.isProbabilityMeasure_map hm.aemeasurable, ?_, ?_⟩
  · rw [Measure.map_apply hm (Set.countable_range _).measurableSet.compl]
    convert measure_empty (μ := p.toMeasure)
    ext n
    simp
  · have hc : ∀ t : ℝ, 1 - charFun (p.toMeasure.map (fun n : ℕ => ((n + 1 : ℕ) : ℝ))) t =
        (1 - Complex.exp (t * Complex.I)) ^ (α : ℂ) := by
      intro t
      rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop), PMF.integral_eq_tsum]
      · have h := b_tsum α h0 h1 (Complex.exp (t * Complex.I)) (by simp [Complex.norm_exp_ofReal_mul_I])
        have e : ∀ n : ℕ, (p n).toReal • Complex.exp (t * ((n + 1 : ℕ) : ℝ) * Complex.I) =
            (b α n : ℂ) * Complex.exp (t * Complex.I) ^ (n + 1) := by
          intro n
          rw [hp, Complex.real_smul, ← Complex.exp_nat_mul]
          congr 2
          push_cast
          ring
        simp_rw [e]
        rw [h]
        ring
      · refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
          (ae_of_all _ fun x => ?_)
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    unfold Attracted
    simp_rw [hc]
    exact asym α h0

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_35616.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α c μ _ hα hA
    exact OMA_Helpers.part1 α c μ hα hA
  · intro α c μ _ hA
    exact ⟨OMA_Helpers.part2a α c μ hA, OMA_Helpers.part2b α c μ hA⟩
  · intro α h0 h1
    exact OMA_Helpers.part3 α h0 h1
