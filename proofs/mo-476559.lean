import OMAStatements.S_mo_476559

-- Credit: @pankajarm

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

open OMA.S_mo_476559

namespace OMA.P_mo_476559

open MeasureTheory ProbabilityTheory Complex
open scoped InnerProductSpace ENNReal NNReal

variable {Ω ι : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ι → ℝ}

lemma X_meas (hm : m = MeasurableSpace.comap X inferInstance) : Measurable X := by
  rw [measurable_iff_comap_le, hm]

lemma Y_meas (hm : m = MeasurableSpace.comap X inferInstance) (s : Finset ι) :
    Measurable (fun ω => s.restrict (X ω)) :=
  (Finset.measurable_restrict s).comp (X_meas hm)

lemma field_meas (hm : m = MeasurableSpace.comap X inferInstance) {u : Ω → ℝ}
    (hu : field X u) : Measurable u := by
  obtain ⟨s, L, rfl⟩ := hu
  exact L.continuous.measurable.comp (Y_meas hm s)

lemma field_gauss (hX : IsGaussianProcess (fun i ω => X ω i) μ) {u : Ω → ℝ}
    (hu : field X u) : HasGaussianLaw u μ := by
  obtain ⟨s, L, rfl⟩ := hu
  have := hX.hasGaussianLaw s
  exact this.map_fun L

lemma memLp_prod (hX : IsGaussianProcess (fun i ω => X ω i) μ) [IsProbabilityMeasure μ]
    {n : ℕ} {f : Fin n → Ω → ℝ} (hf : ∀ j, field X (f j)) :
    MemLp (fun ω => ∏ j, f j ω) 2 μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (memLp_const (1 : ℝ) : MemLp (fun _ : Ω => (1 : ℝ)) 2 μ)
  · have hp : (2 * n : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top n)
    have := MemLp.prod' (s := Finset.univ) (p := fun _ => (2 * n : ℝ≥0∞)) (μ := μ) (f := f)
      (fun j _ => (field_gauss hX (hf j)).memLp hp)
    convert this using 1
    have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm (2 : ℝ≥0∞)⁻¹,
      ← mul_assoc, ENNReal.mul_inv_cancel hn' (ENNReal.natCast_ne_top n), one_mul, inv_inv]

lemma memLp_exp {v : Ω → ℝ} (hv : HasGaussianLaw v μ) :
    MemLp (fun ω => Real.exp (v ω)) 2 μ := by
  have hmeas : AEMeasurable v μ := hv.aemeasurable
  refine (memLp_two_iff_integrable_sq
    (Real.continuous_exp.measurable.comp_aemeasurable hmeas).aestronglyMeasurable).2 ?_
  have h1 : Integrable (fun x => Real.exp (2 * x)) (μ.map v) := by
    rw [hv.map_eq_gaussianReal]; exact integrable_exp_mul_gaussianReal 2
  have h2 := (integrable_map_measure (by fun_prop) hmeas).1 h1
  refine h2.congr (ae_of_all _ fun ω => ?_)
  show Real.exp (2 * v ω) = Real.exp (v ω) ^ 2
  rw [sq, ← Real.exp_add, two_mul]

lemma char_zero (hm : m = MeasurableSpace.comap X inferInstance)
    (hX : IsGaussianProcess (fun i ω => X ω i) μ) [IsProbabilityMeasure μ]
    (a : Ω → ℝ) (ha : MemLp a 2 μ) (ham : Measurable a)
    (h0 : ∀ u, field X u → ∀ k : ℕ, ∫ ω, u ω ^ k * a ω ∂μ = 0)
    (u : Ω → ℝ) (hu : field X u) :
    ∫ ω, cexp ((u ω : ℂ) * I) * (a ω : ℂ) ∂μ = 0 := by
  have hum := field_meas hm hu
  have hpow : ∀ k : ℕ, MemLp (fun ω => u ω ^ k) 2 μ := fun k => by
    simpa using memLp_prod hX (f := fun _ : Fin k => u) (fun _ => hu)
  have hint : ∀ k : ℕ, Integrable (fun ω => u ω ^ k * a ω) μ := fun k =>
    (hpow k).integrable_mul ha
  let F : ℕ → Ω → ℂ := fun N ω =>
    (∑ k ∈ Finset.range N, ((u ω : ℂ) * I) ^ k / (k.factorial : ℂ)) * (a ω : ℂ)
  have hF0 : ∀ N, ∫ ω, F N ω ∂μ = 0 := by
    intro N
    have e : ∀ ω, F N ω = ∑ k ∈ Finset.range N,
        (I ^ k / (k.factorial : ℂ)) * ((u ω ^ k * a ω : ℝ) : ℂ) := by
      intro ω
      simp only [F, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    simp_rw [e]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [integral_const_mul, integral_complex_ofReal, h0 u hu k]; simp
    · intro k _
      exact ((hint k).ofReal).const_mul _
  have hexpu := memLp_exp (field_gauss hX hu)
  have hexpnu := memLp_exp (field_gauss hX hu).fun_neg
  have hbound : Integrable (fun ω => (Real.exp (u ω) + Real.exp (-u ω)) * ‖a ω‖) μ :=
    (hexpu.add hexpnu).integrable_mul ha.norm
  have hlim := tendsto_integral_of_dominated_convergence
    (fun ω => (Real.exp (u ω) + Real.exp (-u ω)) * ‖a ω‖) (F := F)
    (f := fun ω => cexp ((u ω : ℂ) * I) * (a ω : ℂ))
    (fun N => by
      apply Measurable.aestronglyMeasurable
      simp only [F]
      fun_prop)
    hbound
    (fun N => ae_of_all _ fun ω => by
      simp only [F]
      rw [norm_mul, Complex.norm_real]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖∑ k ∈ Finset.range N, ((u ω : ℂ) * I) ^ k / (k.factorial : ℂ)‖
          ≤ ∑ k ∈ Finset.range N, ‖((u ω : ℂ) * I) ^ k / (k.factorial : ℂ)‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range N, |u ω| ^ k / (k.factorial : ℝ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_natCast]
        _ ≤ Real.exp |u ω| := Real.sum_le_exp_of_nonneg (abs_nonneg _) N
        _ ≤ Real.exp (u ω) + Real.exp (-u ω) := by
          rcases abs_cases (u ω) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
            linarith [Real.exp_pos (u ω), Real.exp_pos (-u ω)])
    (ae_of_all _ fun ω => by
      have hs := NormedSpace.expSeries_div_hasSum_exp ((u ω : ℂ) * I)
      rw [← Complex.exp_eq_exp_ℂ] at hs
      exact hs.tendsto_sum_nat.mul_const _)
  rw [show (fun N => ∫ ω, F N ω ∂μ) = fun _ => (0 : ℂ) from funext hF0] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

lemma maxsub (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

lemma real_zero (hm : m = MeasurableSpace.comap X inferInstance)
    (hX : IsGaussianProcess (fun i ω => X ω i) μ) [IsProbabilityMeasure μ]
    (a : Ω → ℝ) (ha : MemLp a 2 μ) (ham : Measurable a)
    (h0 : ∀ u, field X u → ∀ k : ℕ, ∫ ω, u ω ^ k * a ω ∂μ = 0) :
    a =ᵐ[μ] 0 := by
  have hchar := char_zero hm hX a ha ham h0
  have haint : Integrable a μ := ha.integrable one_le_two
  have h1f : IsFiniteMeasure (μ.withDensity (fun ω => ENNReal.ofReal (a ω))) :=
    isFiniteMeasure_withDensity_ofReal haint.2
  have h2f : IsFiniteMeasure (μ.withDensity (fun ω => ENNReal.ofReal (-a ω))) :=
    isFiniteMeasure_withDensity_ofReal haint.neg.2
  have hmap : ∀ s : Finset ι,
      (μ.withDensity (fun ω => ENNReal.ofReal (a ω))).map (fun ω => s.restrict (X ω)) =
      (μ.withDensity (fun ω => ENNReal.ofReal (-a ω))).map (fun ω => s.restrict (X ω)) := by
    intro s
    have hY := Y_meas hm s
    apply Measure.ext_of_charFunDual
    funext L
    have hLY : Measurable (fun ω => L (s.restrict (X ω))) := L.continuous.measurable.comp hY
    rw [charFunDual_apply, charFunDual_apply, integral_map hY.aemeasurable (by fun_prop),
      integral_map hY.aemeasurable (by fun_prop),
      integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hI : ∀ b : Ω → ℝ, Measurable b → (∀ ω, max (b ω) 0 ≤ |a ω|) →
        Integrable (fun ω => (ENNReal.ofReal (b ω)).toReal • cexp (↑(L (s.restrict (X ω))) * I)) μ := by
      intro b hb hbd
      refine Integrable.mono' haint.norm (Measurable.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun ω => ?_)
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, ENNReal.toReal_ofReal',
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact hbd ω
    rw [← sub_eq_zero, ← integral_sub (hI a ham fun ω => max_le (le_abs_self _) (abs_nonneg _))
      (hI (fun ω => -a ω) ham.neg fun ω => max_le (neg_le_abs _) (abs_nonneg _))]
    refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans
      (hchar (fun ω => L (s.restrict (X ω))) ⟨s, L, rfl⟩)
    simp only [ENNReal.toReal_ofReal', Complex.real_smul]
    rw [← sub_mul, ← Complex.ofReal_sub, maxsub, mul_comm]
  have hν : μ.withDensity (fun ω => ENNReal.ofReal (a ω)) =
      μ.withDensity (fun ω => ENNReal.ofReal (-a ω)) := by
    refine ext_of_generate_finite {A | ∃ t ∈ measurableCylinders (fun _ : ι => ℝ), X ⁻¹' t = A}
      ?_ (isPiSystem_measurableCylinders.comap X) ?_ ?_
    · rw [hm, ← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]
      rfl
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders t).1 ht
      have := congrArg (fun ν => ν S) (hmap s)
      rwa [Measure.map_apply (Y_meas hm s) hS, Measure.map_apply (Y_meas hm s) hS] at this
    · have := congrArg (fun ν => ν Set.univ) (hmap ∅)
      rwa [Measure.map_apply (Y_meas hm ∅) MeasurableSet.univ,
        Measure.map_apply (Y_meas hm ∅) MeasurableSet.univ, Set.preimage_univ] at this
  have hfin : ∫⁻ ω, ENNReal.ofReal (a ω) ∂μ ≠ ∞ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
    exact measure_ne_top _ _
  have hae := (withDensity_eq_iff (by fun_prop) (by fun_prop) hfin).1 hν
  filter_upwards [hae] with ω hω
  have e := congrArg ENNReal.toReal hω
  simp only [ENNReal.toReal_ofReal'] at e
  show a ω = 0
  rcases le_total 0 (a ω) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)] at e; exact e
  · rw [max_eq_right h, max_eq_left (by linarith)] at e; linarith

end OMA.P_mo_476559

open OMA.P_mo_476559 in
theorem OMA.solution : type_of% @OMA.S_mo_476559.main := by
  intro Ω ι m μ X hm hX
  have : IsProbabilityMeasure μ := (hX.hasGaussianLaw ∅).isProbabilityMeasure
  have hmono : Monotone (below μ X) := fun n n' h =>
    Submodule.topologicalClosure_mono (Submodule.span_mono
      (Set.iUnion₂_mono' fun k hk => ⟨k, lt_of_lt_of_le hk h, le_rfl⟩))
  have hclosed : ∀ n, IsClosed (below μ X n : Set (Lp ℂ 2 μ)) := fun n =>
    Submodule.isClosed_topologicalClosure _
  have hcomp : ∀ n, CompleteSpace (below μ X n) := fun n => (hclosed n).completeSpace_coe
  have hsclosed : ∀ n, IsClosed (sector μ X n : Set (Lp ℂ 2 μ)) := fun n => by
    show IsClosed (((below μ X n)ᗮ ⊓ below μ X (n + 1) : Submodule ℂ (Lp ℂ 2 μ)) : Set (Lp ℂ 2 μ))
    rw [Submodule.coe_inf]
    exact (Submodule.isClosed_orthogonal _).inter (hclosed _)
  have hscomp : ∀ n, CompleteSpace (sector μ X n) := fun n => (hsclosed n).completeSpace_coe
  have hmon_mem : ∀ n v, v ∈ monomials μ X n → v ∈ below μ X (n + 1) := fun n v hv =>
    Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_iUnion₂.2 ⟨n, Nat.lt_succ_self n, hv⟩))
  have hdecomp : ∀ n v, v ∈ below μ X (n + 1) →
      v - (below μ X n).starProjection v ∈ sector μ X n := fun n v hv =>
    Submodule.mem_inf.2 ⟨Submodule.sub_starProjection_mem_orthogonal v,
      Submodule.sub_mem _ hv (hmono (Nat.le_succ n) (Submodule.starProjection_apply_mem _ v))⟩
  refine ⟨IsHilbertSum.mkInternal _ ?_ ?_, ?_⟩
  · rw [orthogonalFamily_iff_pairwise]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (Submodule.isOrtho_orthogonal_right (below μ X j)).mono
        (inf_le_right.trans (hmono (Nat.succ_le_of_lt h))) inf_le_left
    · exact ((Submodule.isOrtho_orthogonal_right (below μ X i)).mono
        (inf_le_right.trans (hmono (Nat.succ_le_of_lt h))) inf_le_left).symm
  · set T := (⨆ n, sector μ X n).topologicalClosure with hT
    have hbelow : ∀ n, below μ X n ≤ T := by
      intro n
      induction n with
      | zero =>
        exact Submodule.topologicalClosure_minimal _
          (Submodule.span_le.2 (Set.iUnion₂_subset fun k hk => absurd hk (Nat.not_lt_zero k)))
          (Submodule.isClosed_topologicalClosure _)
      | succ n ih =>
        intro v hv
        rw [← add_sub_cancel ((below μ X n).starProjection v) v]
        exact T.add_mem (ih (Submodule.starProjection_apply_mem _ v))
          (Submodule.le_topologicalClosure _ ((le_iSup (sector μ X) n) (hdecomp n v hv)))
    have hdense : (Submodule.span ℂ (⋃ k, monomials μ X k)).topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro g hg
      have key : ∀ u, field X u → ∀ k : ℕ,
          ∫ ω, ((u ω ^ k : ℝ) : ℂ) * g ω ∂μ = 0 := by
        intro u hu k
        have hL := memLp_prod hX (f := fun _ : Fin k => u) (fun _ => hu)
        have hP : (MemLp.ofReal (K := ℂ) hL).toLp _ ∈
            Submodule.span ℂ (⋃ k, monomials μ X k) :=
          Submodule.subset_span (Set.mem_iUnion.2 ⟨k, fun _ => u, fun _ => hu, MemLp.coeFn_toLp _⟩)
        have h0 := (Submodule.mem_orthogonal _ _).1 hg _ hP
        rw [MeasureTheory.L2.inner_def] at h0
        refine Eq.trans (integral_congr_ae ?_) h0
        filter_upwards [MemLp.coeFn_toLp (MemLp.ofReal (K := ℂ) hL)] with ω hω
        rw [hω, RCLike.inner_apply']
        simp [Finset.prod_const]
      have hint : ∀ u, field X u → ∀ k : ℕ,
          Integrable (fun ω => ((u ω ^ k : ℝ) : ℂ) * g ω) μ := by
        intro u hu k
        have hL := memLp_prod hX (f := fun _ : Fin k => u) (fun _ => hu)
        have hL' : MemLp (fun ω => u ω ^ k) 2 μ := by simpa using hL
        exact (MemLp.ofReal (K := ℂ) hL').integrable_mul (Lp.memLp g)
      have hgm := (Lp.stronglyMeasurable g).measurable
      have hre := real_zero hm hX (fun ω => (g ω).re) (Lp.memLp g).re
        (Complex.measurable_re.comp hgm) (fun u hu k => by
          have := integral_re (hint u hu k)
          rw [key u hu k, map_zero] at this
          refine Eq.trans ?_ this
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          exact (Complex.re_ofReal_mul _ _).symm)
      have him := real_zero hm hX (fun ω => (g ω).im) (Lp.memLp g).im
        (Complex.measurable_im.comp hgm) (fun u hu k => by
          have := integral_im (hint u hu k)
          rw [key u hu k, map_zero] at this
          refine Eq.trans ?_ this
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          exact (Complex.im_ofReal_mul _ _).symm)
      rw [Lp.eq_zero_iff_ae_eq_zero]
      filter_upwards [hre, him] with ω h1 h2
      exact Complex.ext (by simpa using h1) (by simpa using h2)
    rw [← hdense]
    exact Submodule.topologicalClosure_minimal _
      (Submodule.span_le.2 (Set.iUnion_subset fun k v hv => hbelow (k + 1) (hmon_mem k v hv)))
      (Submodule.isClosed_topologicalClosure _)
  · intro n f hf
    have hL := memLp_prod hX hf
    have hv_mem : (MemLp.ofReal (K := ℂ) hL).toLp _ ∈ below μ X (n + 1) :=
      hmon_mem n _ ⟨f, hf, MemLp.coeFn_toLp _⟩
    refine ⟨(MemLp.ofReal (K := ℂ) hL).toLp _,
      (MemLp.ofReal (K := ℂ) hL).toLp _ - (below μ X n).starProjection
        ((MemLp.ofReal (K := ℂ) hL).toLp _), ?_, hdecomp n _ hv_mem, ?_⟩
    · intro σ
      filter_upwards [MemLp.coeFn_toLp (MemLp.ofReal (K := ℂ) hL)] with ω hω
      rw [hω]
      congr 1
      exact (Equiv.prod_comp σ (fun j => f j ω)).symm
    · rw [sub_sub_cancel]
      exact Submodule.starProjection_apply_mem _ _
