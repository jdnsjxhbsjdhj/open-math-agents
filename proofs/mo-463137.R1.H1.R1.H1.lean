-- Credit: @longvvy
import OMAReductions.R_mo_463137_R1_H1_R1

/-!
Copyright notices for adapted lemmas:
`local_poles`,`exists_blaschke_factorization`,`exists_holomorphic_log_ball`,
and `borelCaratheodory_sub_center` are adapted (Apache-2.0) from
`ChebyshevBias.knapowski_turan_natural_density_false.R1.H1.R1.H1.lean`
(Arithmetica4 commit `023f6441c22a9ca0db1670e351e8ac44f00555ea` by @nil-commits,
via @marcusbuffett PR #5370 and `oeis-a007097.lean`).
-/

namespace OMA.MO463137.Analytic
open Complex MeasureTheory Set Filter Topology Metric
lemma zeta_euler_maclaurin_term_bound {s:ℂ} (n:ℕ) (hn:1 ≤ n) :
 ‖∫ t in (n:ℝ)..(n+1:ℝ),((t-n:ℝ):ℂ)*(t:ℂ)^(-(s+1))‖ ≤
  ∫ t in (n:ℝ)..(n+1:ℝ),t^(-(s.re+1)):=by
 have hn_pos:(0:ℝ) < n:=by exact_mod_cast hn
 calc ‖∫ t in (n:ℝ)..(n+1:ℝ),((t-n:ℝ):ℂ)*(t:ℂ)^(-(s+1))‖
     ≤ ∫ t in (n:ℝ)..(n+1:ℝ),‖((t-n:ℝ):ℂ)*(t:ℂ)^(-(s+1))‖:=
       intervalIntegral.norm_integral_le_integral_norm (by linarith)
   _ ≤ ∫ t in (n:ℝ)..(n+1:ℝ),t^(-(s.re+1)):=by
       apply intervalIntegral.integral_mono_on (by linarith)
       · apply ContinuousOn.intervalIntegrable
         rw [Set.uIcc_of_le (by linarith:(n:ℝ) ≤ n+1)]
         refine (ContinuousOn.mul ?_ ?_).norm
         · fun_prop
         · refine ContinuousOn.cpow_const (continuous_ofReal.continuousOn) fun t ht => ?_
           exact Or.inl (by simp;linarith [ht.1])
       · apply ContinuousOn.intervalIntegrable
         rw [Set.uIcc_of_le (by linarith:(n:ℝ) ≤ n+1)]
         exact ContinuousOn.rpow_const continuousOn_id fun t ht=>Or.inl (by linarith [ht.1])
       · intro t ht
         have ht_pos:0 < t:=by linarith [ht.1]
         rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ht.1),
             Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
         simp only [Complex.neg_re,Complex.add_re,Complex.one_re]
         exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _) (by linarith [ht.2])
lemma riemannZeta_bound_half :
 ∃ C:ℝ,0 < C∧∀ s:ℂ,1/2 < s.re → ‖s-1‖ ≥ 1/2 →
  ‖riemannZeta s‖ ≤ C*(‖s‖+1):=by
 let g (n:ℕ) (s:ℂ):ℂ:=
  ∫ t in (n+1:ℝ)..(n+2:ℝ),((t-(n+1):ℝ):ℂ)*(t:ℂ)^(-(s+1))
 let F (s:ℂ):ℂ:=s/(s-1)-s * ∑' n:ℕ,g n s
 have hterm_norm (n:ℕ) (s:ℂ) (hσ : 1/2 ≤ s.re) :
  ‖g n s‖ ≤ ((n+1:ℝ)^(-(1/2:ℝ))-(n+2:ℝ)^(-(1/2:ℝ)))*2:=by
  have h1:=zeta_euler_maclaurin_term_bound (s:=s) (n+1) (by omega)
  have h2:∫ t in (n+1:ℝ)..(n+2:ℝ),t^(-(s.re+1)) ≤
   ∫ t in (n+1:ℝ)..(n+2:ℝ),t^(-(3/2:ℝ)):=by
   apply intervalIntegral.integral_mono_on (by linarith)
   · apply ContinuousOn.intervalIntegrable
     rw [Set.uIcc_of_le (by linarith:(n+1:ℝ) ≤ n+2)]
     exact ContinuousOn.rpow_const continuousOn_id fun t ht=>Or.inl (by linarith [ht.1])
   · apply ContinuousOn.intervalIntegrable
     rw [Set.uIcc_of_le (by linarith:(n+1:ℝ) ≤ n+2)]
     exact ContinuousOn.rpow_const continuousOn_id fun t ht=>Or.inl (by linarith [ht.1])
   · intro t ht
     have ht1:1 ≤ t:=by linarith [ht.1]
     exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have h3:∫ t in (n+1:ℝ)..(n+2:ℝ),t^(-(3/2:ℝ)) =
   2*((n+1:ℝ)^(-(1/2:ℝ))-(n+2:ℝ)^(-(1/2:ℝ))):=by
   have hpos1:(0:ℝ) < n+1:=by positivity
   have hpos2:(0:ℝ) < n+2:=by positivity
   have hne:(-(3/2:ℝ))≠-1:=by norm_num
   rw [integral_rpow (Or.inr ⟨hne,by
    rw [Set.uIcc_of_le (by linarith:(n+1:ℝ) ≤ n+2)]
    intro h0;linarith [h0.1]⟩)]
   norm_num;ring
  have hg_eq:g n s = ∫ t in ((n+1:ℕ):ℝ)..(((n+1:ℕ):ℝ)+1),
   ((t-((n+1:ℕ):ℝ):ℝ):ℂ)*(t:ℂ)^(-(s+1)):=by
   dsimp [g];push_cast;ring_nf
  rw [hg_eq]
  refine h1.trans ?_
  calc ∫ t in ((n+1:ℕ):ℝ)..(((n+1:ℕ):ℝ)+1),t^(-(s.re+1))
      = ∫ t in (n+1:ℝ)..(n+2:ℝ),t^(-(s.re+1)):=by push_cast;ring_nf
    _ ≤ ∫ t in (n+1:ℝ)..(n+2:ℝ),t^(-(3/2:ℝ)):=h2
    _ = ((n+1:ℝ)^(-(1/2:ℝ))-(n+2:ℝ)^(-(1/2:ℝ)))*2:=by linarith
 have htel_hasSum:HasSum (fun n:ℕ =>
  ((n+1:ℝ)^(-(1/2:ℝ))-(n+2:ℝ)^(-(1/2:ℝ)))*2) 2:=by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => ?_) 2).mpr ?_
  · have:(n+2:ℝ)^(-(1/2:ℝ)) ≤ (n+1:ℝ)^(-(1/2:ℝ)):=
     Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    linarith
  · have heq (N:ℕ):∑ n∈Finset.range N,
     ((n+1:ℝ)^(-(1/2:ℝ))-(n+2:ℝ)^(-(1/2:ℝ)))*2 =
     2*(1-(N+1:ℝ)^(-(1/2:ℝ))):=by
     induction N with
     | zero=>norm_num
     | succ N ih=>rw [Finset.sum_range_succ,ih];push_cast;ring
    simp_rw [heq]
    have htend:Tendsto (fun N:ℕ => (N+1:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0):=
     (tendsto_rpow_neg_atTop (by norm_num:(0:ℝ) < 1/2)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub htend).const_mul 2
 have htel_sum:Summable fun n:ℕ =>
  ((n+1:ℝ)^(-(1/2:ℝ))-(n+2:ℝ)^(-(1/2:ℝ)))*2:=htel_hasSum.summable
 have htel_tsum:∑' n:ℕ,
  ((n+1:ℝ)^(-(1/2:ℝ))-(n+2:ℝ)^(-(1/2:ℝ)))*2=2:=htel_hasSum.tsum_eq
 have hg_diff (n:ℕ):DifferentiableOn ℂ (g n) {s:ℂ | 0 < s.re}:=by
  intro s hs
  refine (DifferentiableAt.differentiableWithinAt ?_)
  have h:=intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (a:=(n+1:ℝ)) (b:=(n+2:ℝ))
   (μ:=volume)
   (F:=fun w t=>((t-(n+1):ℝ):ℂ)*(t:ℂ)^(-(w+1)))
   (F':=fun w t=>-((t-(n+1):ℝ):ℂ)*(Complex.log t)*(t:ℂ)^(-(w+1)))
   (s:=Metric.ball s (s.re/2))
   (bound:=fun _=>Real.log (n+2))
   (Metric.ball_mem_nhds s (by linarith [show 0 < s.re from hs]))
   (Filter.Eventually.of_forall fun w=>by
    refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc)
    rw [Set.uIoc_of_le (by linarith:(n+1:ℝ) ≤ n+2)]
    refine ContinuousOn.mul (by fun_prop) ?_
    exact ContinuousOn.cpow_const continuous_ofReal.continuousOn fun t ht=>Or.inl (by simp;linarith [ht.1]))
   (by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith:(n+1:ℝ) ≤ n+2)]
    refine ContinuousOn.mul (by fun_prop) ?_
    exact ContinuousOn.cpow_const continuous_ofReal.continuousOn fun t ht=>Or.inl (by simp;linarith [ht.1]))
   (by
    refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc)
    rw [Set.uIoc_of_le (by linarith:(n+1:ℝ) ≤ n+2)]
    refine ContinuousOn.mul (ContinuousOn.mul (by fun_prop) ?_) ?_
    · exact ContinuousOn.clog continuous_ofReal.continuousOn fun t ht=>Or.inl (by simp;linarith [ht.1])
    · exact ContinuousOn.cpow_const continuous_ofReal.continuousOn fun t ht=>Or.inl (by simp;linarith [ht.1]))
   (Filter.Eventually.of_forall fun t ht w hw=>by
    rw [Set.uIoc_of_le (by linarith:(n+1:ℝ) ≤ n+2)] at ht
    have ht1:1 ≤ t:=by linarith [ht.1]
    have ht_pos:0 < t:=by linarith
    have hw_re:0 < w.re:=by
     have h1:‖w-s‖ < s.re/2:=by simpa [mem_ball,dist_eq_norm] using hw
     have h2 : |w.re-s.re| ≤ ‖w-s‖:=Complex.abs_re_le_norm (w-s)
     have h3:=(abs_le.mp h2).1
     have h4:0 < s.re:=hs
     linarith
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ht.1.le),
     ← Complex.ofReal_log ht_pos.le,Complex.norm_real,Real.norm_of_nonneg (Real.log_nonneg ht1),
     Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    simp only [Complex.neg_re,Complex.add_re,Complex.one_re]
    have hpow:t^(-(w.re+1)) ≤ 1:=Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
    have hlog:Real.log t ≤ Real.log (n+2):=Real.log_le_log ht_pos ht.2
    calc (t-(n+1))*Real.log t*t^(-(w.re+1))
        ≤ 1*Real.log (n+2)*1:=by
          apply mul_le_mul
          · exact mul_le_mul (by linarith [ht.2]) hlog (Real.log_nonneg ht1) (by linarith)
          · exact hpow
          · exact Real.rpow_nonneg ht_pos.le _
          · exact mul_nonneg zero_le_one (Real.log_nonneg (by linarith))
      _ = Real.log (n+2):=by ring)
   intervalIntegrable_const
   (Filter.Eventually.of_forall fun t ht w _=>by
    rw [Set.uIoc_of_le (by linarith:(n+1:ℝ) ≤ n+2)] at ht
    have ht_pos:0 < t:=by linarith [ht.1]
    have hcp:HasDerivAt (fun w:ℂ => (t:ℂ)^(-(w+1)))
     ((t:ℂ)^(-(w+1))*Complex.log (t:ℂ)*(-1)) w:=by
     have hd:HasDerivAt (fun w:ℂ => -(w+1)) (-1) w:=((hasDerivAt_id w).add_const (1:ℂ)).neg
     exact (HasDerivAt.const_cpow (c:=(t:ℂ)) hd (Or.inl (Complex.ofReal_ne_zero.mpr ht_pos.ne')))
    refine (hcp.const_mul ((t-(n+1):ℝ):ℂ)).congr_deriv ?_
    ring)
  exact h.2.differentiableAt
 have hF_eq_gt1 (s:ℂ) (hs:1 < s.re):F s=riemannZeta s:=by
  have hs0:s≠0:=by intro h;rw [h] at hs;simp at hs;linarith
  have hs1:s-1≠0:=sub_ne_zero.mpr (by intro h;rw [h] at hs;simp at hs)
  have hstep (n:ℕ):s*g n s =
   ((n+1:ℝ)^(1-s)-(n+2:ℝ)^(1-s))/(s-1)-(n+2:ℂ)^(-s):=by
   have hn1:(0:ℝ) < n+1:=by positivity
   have hn2:(0:ℝ) < n+2:=by positivity
   have hprim (t:ℝ) (ht:t∈Set.uIcc (n+1:ℝ) (n+2:ℝ)) :
    HasDerivAt (fun t:ℝ =>
     -(((t-(n+1):ℝ):ℂ)*(t:ℂ)^(-s))-(t:ℂ)^(1-s)/(s-1))
     (s*(((t-(n+1):ℝ):ℂ)*(t:ℂ)^(-(s+1)))) t:=by
    rw [Set.uIcc_of_le (by linarith:(n+1:ℝ) ≤ n+2)] at ht
    have ht_pos:0 < t:=by linarith [ht.1]
    have hd1:HasDerivAt (fun t:ℝ => ((t-(n+1):ℝ):ℂ)) 1 t:=
     ((hasDerivAt_id t).sub_const _).ofReal_comp
    have hd2:HasDerivAt (fun t:ℝ => (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-s-1)) t:=by
     have:=((hasDerivAt_id (t:ℂ)).cpow_const (c:=-s) (Or.inl (by simp;linarith))).comp_ofReal
     exact this.congr_deriv (by dsimp [id];ring)
    have hd3:HasDerivAt (fun t:ℝ => (t:ℂ)^(1-s)) ((1-s)*(t:ℂ)^((1-s)-1)) t:=by
     have:=((hasDerivAt_id (t:ℂ)).cpow_const (c:=1-s) (Or.inl (by simp;linarith))).comp_ofReal
     exact this.congr_deriv (by dsimp [id];ring)
    have hd:HasDerivAt (fun t:ℝ =>
     -(((t-(n+1):ℝ):ℂ)*(t:ℂ)^(-s))-(t:ℂ)^(1-s)/(s-1))
     (-((1:ℂ)*(t:ℂ)^(-s)+((t-(n+1):ℝ):ℂ)*((-s)*(t:ℂ)^(-s-1))) -
      ((1-s)*(t:ℂ)^((1-s)-1))/(s-1)) t:=
     (hd1.mul hd2).neg.sub (hd3.div_const (s-1))
    refine hd.congr_deriv ?_
    have h1:(1-s)-1=-s:=by ring
    have h2:-s-1=-(s+1):=by ring
    rw [h1,h2]
    field_simp [hs1]
    ring
   have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith:(n+1:ℝ) ≤ n+2)]
    refine (ContinuousOn.mul (by fun_prop) ?_).const_mul s
    exact ContinuousOn.cpow_const continuous_ofReal.continuousOn fun t ht=>Or.inl (by simp;linarith [ht.1]))
   dsimp [g]
   rw [← intervalIntegral.integral_const_mul,hftc]
   simp only [sub_self,Complex.ofReal_zero,zero_mul,neg_zero,zero_sub]
   rw [show ((n+2:ℝ)-(n+1:ℝ))=1 by ring,Complex.ofReal_one,one_mul]
   push_cast;ring
  have hsum_g:Summable fun n:ℕ => g n s:=by
   refine Summable.of_norm_bounded (htel_sum) fun n=>hterm_norm n s (by linarith)
  have hpart (N:ℕ):s * ∑ n∈Finset.range N,g n s =
   (1-((N+1:ℝ):ℂ)^(1-s))/(s-1) -
   ∑ n∈Finset.range N,((n+2:ℕ):ℂ)^(-s):=by
   rw [Finset.mul_sum];simp_rw [hstep,Finset.sum_sub_distrib]
   congr 1
   · induction N with
     | zero=>simp
     | succ N ih=>rw [Finset.sum_range_succ,ih];push_cast;ring
   · exact Finset.sum_congr rfl fun n _=>by push_cast;rfl
  have hlim_pow:Tendsto (fun N:ℕ => ((N+1:ℝ):ℂ)^(1-s)) atTop (𝓝 0):=by
   rw [tendsto_zero_iff_norm_tendsto_zero]
   have heq (N:ℕ):‖((N+1:ℝ):ℂ)^(1-s)‖=(N+1:ℝ)^(-(s.re-1)):=by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp [Complex.sub_re]
   simp_rw [heq]
   exact (tendsto_rpow_neg_atTop (by linarith:0 < s.re-1)).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsum_zeta:HasSum (fun n:ℕ => ((n+2:ℕ):ℂ)^(-s)) (riemannZeta s-1):=by
   have hz:=LSeries_one_eq_riemannZeta hs
   have hsumm:LSeriesSummable 1 s:=LSeriesSummable_one_iff.mpr hs
   have hhas:HasSum (fun n:ℕ => LSeries.term 1 s n) (riemannZeta s):=by
    rw [← hz];exact hsumm.hasSum
   have h1:=(hasSum_nat_add_iff' 2).mpr hhas
   have hterm_eq:(fun n:ℕ => ((n+2:ℕ):ℂ)^(-s))=fun n=>LSeries.term 1 s (n+2):=by
    ext n;rw [LSeries.term_of_ne_zero (by omega),Pi.one_apply,one_div,Complex.cpow_neg]
   have hsum2:∑ i∈Finset.range 2,LSeries.term 1 s i=1:=by
    rw [Finset.sum_range_succ,Finset.sum_range_one]
    simp [LSeries.term_zero,LSeries.term_of_ne_zero]
   rw [hterm_eq];rwa [hsum2] at h1
  have hlim_lhs:Tendsto (fun N:ℕ => s * ∑ n∈Finset.range N,g n s) atTop (𝓝 (s * ∑' n:ℕ,g n s)):=
   (hsum_g.hasSum.tendsto_sum_nat).const_mul s
  have hlim_rhs:Tendsto (fun N:ℕ =>
   (1-((N+1:ℝ):ℂ)^(1-s))/(s-1) -
   ∑ n∈Finset.range N,((n+2:ℕ):ℂ)^(-s)) atTop
   (𝓝 (1/(s-1)-(riemannZeta s-1))):=by
   have hp1:Tendsto (fun N:ℕ => (1-((N+1:ℝ):ℂ)^(1-s))/(s-1)) atTop (𝓝 (1/(s-1))):=by
    simpa using ((tendsto_const_nhds (x:=(1:ℂ))).sub hlim_pow).div_const (s-1)
   exact hp1.sub hsum_zeta.tendsto_sum_nat
  simp_rw [hpart] at hlim_lhs
  have heq:=tendsto_nhds_unique hlim_lhs hlim_rhs
  dsimp [F];rw [heq];field_simp [hs1];ring
 have hF_diff:DifferentiableOn ℂ F {s:ℂ | 1/2 < s.re∧s≠1}:=by
  have hs_diff:DifferentiableOn ℂ (fun s:ℂ => ∑' n:ℕ,g n s) {s:ℂ | 1/2 < s.re}:=
   differentiableOn_tsum_of_summable_norm htel_sum
    (fun n=>(hg_diff n).mono (fun s hs=>by change 0 < s.re;change 1/2 < s.re at hs;linarith))
    (isOpen_lt continuous_const Complex.continuous_re)
    (fun n s hs=>hterm_norm n s (le_of_lt hs))
  refine ((differentiableOn_id.div (differentiableOn_id.sub (differentiableOn_const 1)) ?_).sub
   (differentiableOn_id.mul (hs_diff.mono fun s hs=>hs.1)))
  intro s hs;exact sub_ne_zero.mpr hs.2
 have hF_eq:∀ s:ℂ,1/2 < s.re → s≠1 → F s=riemannZeta s:=by
  let U:Set ℂ:={s:ℂ | 1/2 < s.re∧s≠1}
  have hU_open:IsOpen U:=
   (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  have hU_conn:IsPreconnected U:=by
   let U1:Set ℂ:={s:ℂ | 1 < s.re}
   let U2:Set ℂ:={s:ℂ | 1/2 < s.re∧0 < s.im}
   let U3:Set ℂ:={s:ℂ | 1/2 < s.re∧s.im < 0}
   let U4:Set ℂ:={s:ℂ | 1/2 < s.re∧s.re < 1}
   have hc1:Convex ℝ U1:=convex_halfSpace_gt Complex.reLm.isLinear 1
   have hc2:Convex ℝ U2:=(convex_halfSpace_gt Complex.reLm.isLinear (1/2)).inter (convex_halfSpace_gt Complex.imLm.isLinear 0)
   have hc3:Convex ℝ U3:=(convex_halfSpace_gt Complex.reLm.isLinear (1/2)).inter (convex_halfSpace_lt Complex.imLm.isLinear 0)
   have hc4:Convex ℝ U4:=(convex_halfSpace_gt Complex.reLm.isLinear (1/2)).inter (convex_halfSpace_lt Complex.reLm.isLinear 1)
   have h12:IsPreconnected (U1∪U2):=
    hc1.isPreconnected.union (2+I) (by simp [U1]) (by simp [U2];norm_num) hc2.isPreconnected
   have h123:IsPreconnected ((U1∪U2)∪U3):=
    h12.union (2-I) (Or.inl (by simp [U1])) (by simp [U3];norm_num) hc3.isPreconnected
   have h1234:IsPreconnected (((U1∪U2)∪U3)∪U4):=
    h123.union (3/4+I) (Or.inl (Or.inr (by simp [U2];norm_num))) (by simp [U4];norm_num) hc4.isPreconnected
   have heqU:U=((U1∪U2)∪U3)∪U4:=by
    ext s;simp only [U,U1,U2,U3,U4,Set.mem_ofPred_eq,Set.mem_union]
    constructor
    · rintro ⟨hre,hne⟩
      by_cases h1:1 < s.re
      · exact Or.inl (Or.inl (Or.inl h1))
      by_cases h2:s.re < 1
      · exact Or.inr ⟨hre,h2⟩
      have hre1:s.re=1:=by linarith
      have him:s.im≠0:=fun hi=>hne (Complex.ext hre1 hi)
      rcases lt_or_gt_of_ne him with hl | hg
      · exact Or.inl (Or.inr ⟨hre,hl⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨hre,hg⟩))
    · rintro (((h1 | ⟨h2,hi⟩) | ⟨h3,hi⟩) | ⟨h4,hlt⟩)
      · exact ⟨by linarith,fun h=>by rw [h] at h1;norm_num at h1⟩
      · exact ⟨h2,fun h=>by rw [h] at hi;norm_num at hi⟩
      · exact ⟨h3,fun h=>by rw [h] at hi;norm_num at hi⟩
      · exact ⟨h4,fun h=>by rw [h] at hlt;norm_num at hlt⟩
   rwa [heqU]
  have h1:AnalyticOnNhd ℂ F U:=hF_diff.analyticOnNhd hU_open
  have h2:AnalyticOnNhd ℂ riemannZeta U:=
   DifferentiableOn.analyticOnNhd (fun s hs=>(differentiableAt_riemannZeta hs.2).differentiableWithinAt) hU_open
  have hev:F =ᶠ[𝓝 (2:ℂ)] riemannZeta:=by
   filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (1:ℝ) < (2:ℂ).re by norm_num)] with s hs
   exact hF_eq_gt1 s hs
  exact fun s hs hne=>h1.eqOn_of_preconnected_of_eventuallyEq h2 hU_conn ⟨by norm_num,by norm_num⟩ hev ⟨hs,hne⟩
 refine ⟨4,by norm_num,fun s hgt hs1 => ?_⟩
 have hσ : 1/2 ≤ s.re:=hgt.le
 have hne:s≠1:=by intro h;rw [h] at hs1;simp at hs1;norm_num at hs1
 rw [← hF_eq s hgt hne]
 dsimp [F]
 have hsum_bd:‖∑' n:ℕ,g n s‖ ≤ 2:=by
  have hns:Summable (fun n:ℕ => ‖g n s‖):=
   Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>hterm_norm n s hσ) htel_sum
  calc ‖∑' n:ℕ,g n s‖
      ≤ ∑' n:ℕ,‖g n s‖:=norm_tsum_le_tsum_norm hns
    _ ≤ ∑' n:ℕ,((n+1:ℝ)^(-(1/2:ℝ))-(n+2:ℝ)^(-(1/2:ℝ)))*2:=
        hns.tsum_le_tsum (fun n=>hterm_norm n s hσ) htel_sum
    _ = 2:=htel_tsum
 calc ‖s/(s-1)-s * ∑' n:ℕ,g n s‖
     ≤ ‖s/(s-1)‖+‖s * ∑' n:ℕ,g n s‖:=norm_sub_le _ _
   _ = ‖s‖/‖s-1‖+‖s‖*‖∑' n:ℕ,g n s‖:=by rw [norm_div,norm_mul]
   _ ≤ ‖s‖/(1/2)+‖s‖*2:=by gcongr
   _ = 4*‖s‖:=by ring
   _ ≤ 4*(‖s‖+1):=by linarith
end OMA.MO463137.Analytic
namespace OMA.MO463137.Perron
open Complex MeasureTheory Set Filter Topology Real
noncomputable def Kh (h:ℝ) (z:ℂ):ℂ:=(Complex.exp ((h:ℂ)*z)-1)/((h:ℂ)*z^2)
noncomputable def phiH (h y:ℝ):ℝ:=
 if 1 ≤ y then 1 else if Real.exp (-h) ≤ y then 1+Real.log y/h else 0
lemma phiH_eq_diff {h y:ℝ} (hh:0 < h) (hy:0 < y) :
 phiH h y=(max (Real.log y+h) 0-max (Real.log y) 0)/h:=by
 unfold phiH
 split_ifs with h1 h2
 · have hl:0 ≤ Real.log y:=Real.log_nonneg h1
   rw [max_eq_left (by linarith),max_eq_left hl];field_simp [hh.ne'];ring
 · have hl_lt:Real.log y < 0:=Real.log_neg hy (lt_of_not_ge h1)
   have hl_ge:-h ≤ Real.log y:=by
    have:=Real.log_le_log (Real.exp_pos (-h)) h2
    rwa [Real.log_exp] at this
   rw [max_eq_left (by linarith),max_eq_right hl_lt.le];field_simp [hh.ne'];ring
 · have hl_lt:Real.log y < -h:=by
    have:=Real.log_lt_log hy (lt_of_not_ge h2)
    rwa [Real.log_exp] at this
   rw [max_eq_right (by linarith),max_eq_right (by linarith)];simp
lemma phiH_nonneg {h y:ℝ} (hh:0 < h) (hy:0 < y):0 ≤ phiH h y:=by
 rw [phiH_eq_diff hh hy]
 exact div_nonneg (sub_nonneg.mpr (max_le_max (by linarith) le_rfl)) hh.le
lemma phiH_le_one {h y:ℝ} (hh:0 < h) (hy:0 < y):phiH h y ≤ 1:=by
 rw [phiH_eq_diff hh hy,div_le_one hh]
 by_cases h1:0 ≤ Real.log y
 · rw [max_eq_left (by linarith),max_eq_left h1];linarith
 · push Not at h1;rw [max_eq_right h1.le,sub_zero];exact max_le (by linarith) hh.le
lemma norm_Kh_le {h:ℝ} (hh:0 < h) {z:ℂ} (hz:z.re ≤ 0) :
 ‖Kh h z‖ ≤ 2/(h*‖z‖^2):=by
 unfold Kh
 rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hh.le]
 gcongr
 calc ‖Complex.exp ((h:ℂ)*z)-1‖
     ≤ ‖Complex.exp ((h:ℂ)*z)‖+‖(1:ℂ)‖:=norm_sub_le _ _
   _ = Real.exp (h*z.re)+1:=by rw [Complex.norm_exp,norm_one];simp [Complex.mul_re]
   _ ≤ 1+1:=by gcongr;exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hh.le hz)
   _ = 2:=by norm_num
lemma norm_Kh_le_of_re_le {h c:ℝ} (hh:0 < h) {z:ℂ} (hz:z.re ≤ c) :
 ‖Kh h z‖ ≤ (Real.exp (h*c)+1)/(h*‖z‖^2):=by
 unfold Kh
 rw [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hh.le]
 gcongr
 calc ‖Complex.exp ((h:ℂ)*z)-1‖
     ≤ ‖Complex.exp ((h:ℂ)*z)‖+‖(1:ℂ)‖:=norm_sub_le _ _
   _ = Real.exp (h*z.re)+1:=by rw [Complex.norm_exp,norm_one];simp [Complex.mul_re]
   _ ≤ Real.exp (h*c)+1:=by gcongr
lemma norm_inv_sq_le {σ t:ℝ} :
 1/‖(σ : ℂ)+(t:ℂ)*I‖^2=1/(σ ^ 2+t^2):=by
 congr 1
 rw [Complex.sq_norm,Complex.normSq_apply]
 simp [Complex.add_re,Complex.add_im]
 ring
lemma integrable_inv_sq_add {c:ℝ} (hc:0 < c) :
 Integrable (fun t:ℝ => 1/(c^2+t^2)) volume:=by
 have heq:(fun t:ℝ => 1/(c^2+t^2)) =
  (fun t:ℝ => c⁻¹ ^ 2*(1+(c⁻¹ * t)^2)⁻¹):=by
  ext t;field_simp [hc.ne']
 rw [heq]
 exact ((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hc.ne')).const_mul (c⁻¹ ^ 2))
lemma integrable_mellin_sq {c:ℝ} (hc:0 < c) (a:ℝ) :
 Integrable (fun t:ℝ => Complex.exp ((a:ℂ)*((c:ℂ)+(t:ℂ)*I))/((c:ℂ)+(t:ℂ)*I)^2) volume:=by
 refine ((integrable_inv_sq_add hc).const_mul (Real.exp (a*c))).mono' ?_ ?_
 · refine Continuous.aestronglyMeasurable ?_
   refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
   exact pow_ne_zero 2 (fun h0=>by have:=congr_arg Complex.re h0;simp at this;linarith)
 · filter_upwards with t
   rw [norm_div,Complex.norm_exp,norm_pow]
   have hre:((a:ℂ)*((c:ℂ)+(t:ℂ)*I)).re=a*c:=by simp [Complex.mul_re]
   rw [hre,Complex.sq_norm,Complex.normSq_apply]
   simp [Complex.add_re,Complex.add_im]
   rw [show c*c+t*t=c^2+t^2 by ring,div_eq_mul_inv]
lemma rect_integral_inv_z {x₁ x₂ y₁ y₂ : ℝ} (hx1:x₁ < 0) (hx2:0 < x₂)
 (hy1:y₁ < 0) (hy2:0 < y₂) :
 ((∫ x in x₁..x₂,(1:ℂ)/((x:ℂ)+(y₁ : ℂ)*I)) -
  (∫ x in x₁..x₂,(1:ℂ)/((x:ℂ)+(y₂ : ℂ)*I))) +
 I • (∫ y in y₁..y₂,(1:ℂ)/((x₂ : ℂ)+(y:ℂ)*I)) -
 I • (∫ y in y₁..y₂,(1:ℂ)/((x₁ : ℂ)+(y:ℂ)*I))=2*Real.pi*I:=by
 have hint_h (y:ℝ) (hy:y≠0) :
  ∫ x in x₁..x₂,(1:ℂ)/((x:ℂ)+(y:ℂ)*I) =
   (Real.log (x₂ ^ 2+y^2)-Real.log (x₁ ^ 2+y^2))/2 -
   I*(Real.arctan (x₂ / y)-Real.arctan (x₁ / y)):=by
  have hprim (x:ℝ) (_hx:x∈Set.uIcc x₁ x₂) :
   HasDerivAt (fun x:ℝ => (Real.log (x^2+y^2)/2:ℂ) -
    I*(Real.arctan (x/y):ℂ)) ((1:ℂ)/((x:ℂ)+(y:ℂ)*I)) x:=by
   have hpos:0 < x^2+y^2:=by positivity
   have h1:HasDerivAt (fun x:ℝ => Real.log (x^2+y^2)/2) (x/(x^2+y^2)) x:=by
    have:=((hasDerivAt_pow 2 x).add_const (y^2)).log hpos.ne'
    refine (this.div_const 2).congr_deriv ?_
    field_simp [hpos.ne'];ring
   have h2:HasDerivAt (fun x:ℝ => Real.arctan (x/y)) (y/(x^2+y^2)) x:=by
    have h:=((hasDerivAt_id x).div_const y).arctan
    refine h.congr_deriv ?_
    have hsq:x^2+y^2≠0:=hpos.ne'
    change 1/(1+(x/y)^2)*(1/y)=y/(x^2+y^2)
    rw [div_pow,show 1+x^2/y^2=(y^2+x^2)/y^2 by field_simp [hy]]
    field_simp [hy,hsq];ring
   have h12:HasDerivAt (fun x:ℝ => ((Real.log (x^2+y^2)/2:ℝ):ℂ) -
    I*(Real.arctan (x/y):ℂ))
    (((x/(x^2+y^2):ℝ):ℂ)-I*((y/(x^2+y^2):ℝ):ℂ)) x:=
    h1.ofReal_comp.sub (h2.ofReal_comp.const_mul I)
   refine (h12.congr_of_eventuallyEq (Eventually.of_forall fun u=>by push_cast;rfl)).congr_deriv ?_
   have hden:(x:ℂ)+(y:ℂ)*I≠0:=fun h=>hy (by simpa using congr_arg Complex.im h)
   have hposC:(x:ℂ)^2+(y:ℂ)^2≠0:=by exact_mod_cast hpos.ne'
   push_cast;field_simp [hden,hposC];ring_nf;rw [Complex.I_sq];ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (Continuous.intervalIntegrable (by
   refine continuous_const.div (by fun_prop) fun x h=>hy (by simpa using congr_arg Complex.im h)) _ _)]
  push_cast;ring
 have hint_v (x:ℝ) (hx:x≠0) :
  I • ∫ y in y₁..y₂,(1:ℂ)/((x:ℂ)+(y:ℂ)*I) =
   I*((Real.log (x^2+y₂ ^ 2)-Real.log (x^2+y₁ ^ 2))/2*(-I)) +
   I*(Real.arctan (y₂ / x)-Real.arctan (y₁ / x)):=by
  have hprim (y:ℝ) (_hy:y∈Set.uIcc y₁ y₂) :
   HasDerivAt (fun y:ℝ => -I*(Real.log (x^2+y^2)/2:ℂ) +
    (Real.arctan (y/x):ℂ)) ((1:ℂ)/((x:ℂ)+(y:ℂ)*I)) y:=by
   have hpos:0 < x^2+y^2:=by positivity
   have h1:HasDerivAt (fun y:ℝ => Real.log (x^2+y^2)/2) (y/(x^2+y^2)) y:=by
    have:=((hasDerivAt_pow 2 y).const_add (x^2)).log hpos.ne'
    refine (this.div_const 2).congr_deriv ?_
    field_simp [hpos.ne'];ring
   have h2:HasDerivAt (fun y:ℝ => Real.arctan (y/x)) (x/(x^2+y^2)) y:=by
    have h:=((hasDerivAt_id y).div_const x).arctan
    refine h.congr_deriv ?_
    have hsq:x^2+y^2≠0:=hpos.ne'
    change 1/(1+(y/x)^2)*(1/x)=x/(x^2+y^2)
    rw [div_pow,show 1+y^2/x^2=(x^2+y^2)/x^2 by field_simp [hx]]
    field_simp [hx,hsq]
   have h12:HasDerivAt (fun y:ℝ => -I*((Real.log (x^2+y^2)/2:ℝ):ℂ) +
    (Real.arctan (y/x):ℂ))
    (-I*((y/(x^2+y^2):ℝ):ℂ)+((x/(x^2+y^2):ℝ):ℂ)) y:=
    (h1.ofReal_comp.const_mul (-I)).add h2.ofReal_comp
   refine (h12.congr_of_eventuallyEq (Eventually.of_forall fun u=>by push_cast;rfl)).congr_deriv ?_
   have hden:(x:ℂ)+(y:ℂ)*I≠0:=fun h=>hx (by simpa using congr_arg Complex.re h)
   have hposC:(x:ℂ)^2+(y:ℂ)^2≠0:=by exact_mod_cast hpos.ne'
   have hmul:((x:ℂ)+(y:ℂ)*I)*((x:ℂ)-(y:ℂ)*I)=(x:ℂ)^2+(y:ℂ)^2:=by
    ring_nf;rw [Complex.I_sq];ring
   push_cast;rw [eq_div_iff hden]
   calc (-I*((y:ℂ)/((x:ℂ)^2+(y:ℂ)^2))+(x:ℂ)/((x:ℂ)^2+(y:ℂ)^2)) *
         ((x:ℂ)+(y:ℂ)*I)
       = (((x:ℂ)-(y:ℂ)*I)*((x:ℂ)+(y:ℂ)*I))/((x:ℂ)^2+(y:ℂ)^2):=by ring
     _ = ((x:ℂ)^2+(y:ℂ)^2)/((x:ℂ)^2+(y:ℂ)^2):=by rw [mul_comm,hmul]
     _ = 1:=div_self hposC
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (Continuous.intervalIntegrable (by
   refine continuous_const.div (by fun_prop) fun y h=>hx (by simpa using congr_arg Complex.re h)) _ _)]
  simp only [smul_eq_mul];push_cast;ring
 rw [hint_h y₁ hy1.ne,hint_h y₂ hy2.ne',hint_v x₂ hx2.ne',hint_v x₁ hx1.ne]
 have ha_pp:Real.arctan (x₂ / y₂)+Real.arctan (y₂ / x₂)=Real.pi/2:=by
  have:=Real.arctan_inv_of_pos (div_pos hx2 hy2)
  rw [inv_div] at this;linarith
 have ha_pm:Real.arctan (x₂ / y₁)+Real.arctan (y₁ / x₂)=-(Real.pi/2):=by
  have hpos:0 < x₂ / (-y₁):=div_pos hx2 (by linarith)
  have:=Real.arctan_inv_of_pos hpos
  rw [inv_div,div_neg,neg_div,Real.arctan_neg,Real.arctan_neg] at this;linarith
 have ha_mp:Real.arctan (x₁ / y₂)+Real.arctan (y₂ / x₁)=-(Real.pi/2):=by
  have hpos:0 < (-x₁)/y₂:=div_pos (by linarith) hy2
  have:=Real.arctan_inv_of_pos hpos
  rw [inv_div,div_neg,neg_div,Real.arctan_neg,Real.arctan_neg] at this;linarith
 have ha_mm:Real.arctan (x₁ / y₁)+Real.arctan (y₁ / x₁)=Real.pi/2:=by
  have hpos:0 < (-x₁)/(-y₁):=div_pos (by linarith) (by linarith)
  have:=Real.arctan_inv_of_pos hpos
  rw [inv_div,neg_div_neg_eq,neg_div_neg_eq] at this;linarith
 have hlog_cancel:(Real.log (x₂ ^ 2+y₁ ^ 2)-Real.log (x₁ ^ 2+y₁ ^ 2))/2 -
  (Real.log (x₂ ^ 2+y₂ ^ 2)-Real.log (x₁ ^ 2+y₂ ^ 2))/2 +
  (Real.log (x₂ ^ 2+y₂ ^ 2)-Real.log (x₂ ^ 2+y₁ ^ 2))/2 -
  (Real.log (x₁ ^ 2+y₂ ^ 2)-Real.log (x₁ ^ 2+y₁ ^ 2))/2=0:=by ring
 have harc_sum:-(Real.arctan (x₂ / y₁)-Real.arctan (x₁ / y₁)) +
  (Real.arctan (x₂ / y₂)-Real.arctan (x₁ / y₂)) +
  (Real.arctan (y₂ / x₂)-Real.arctan (y₁ / x₂)) -
  (Real.arctan (y₂ / x₁)-Real.arctan (y₁ / x₁))=2*Real.pi:=by linarith
 have hlog_eq :
  (((Real.log (x₂ ^ 2+y₁ ^ 2):ℂ)-Real.log (x₁ ^ 2+y₁ ^ 2))/2 -
   ((Real.log (x₂ ^ 2+y₂ ^ 2):ℂ)-Real.log (x₁ ^ 2+y₂ ^ 2))/2) +
  (((Real.log (x₂ ^ 2+y₂ ^ 2):ℂ)-Real.log (x₂ ^ 2+y₁ ^ 2))/2 -
   ((Real.log (x₁ ^ 2+y₂ ^ 2):ℂ)-Real.log (x₁ ^ 2+y₁ ^ 2))/2)=0:=by ring
 have harc_C:(-(Real.arctan (x₂ / y₁)-Real.arctan (x₁ / y₁)) +
  (Real.arctan (x₂ / y₂)-Real.arctan (x₁ / y₂)) +
  (Real.arctan (y₂ / x₂)-Real.arctan (y₁ / x₂)) -
  (Real.arctan (y₂ / x₁)-Real.arctan (y₁ / x₁)):ℂ)=2*Real.pi:=by
  exact_mod_cast harc_sum
 have hI2:I*(-I)=1:=by rw [mul_neg,Complex.I_mul_I,neg_neg]
 calc _=((((Real.log (x₂ ^ 2+y₁ ^ 2):ℂ)-Real.log (x₁ ^ 2+y₁ ^ 2))/2 -
           ((Real.log (x₂ ^ 2+y₂ ^ 2):ℂ)-Real.log (x₁ ^ 2+y₂ ^ 2))/2) +
           (I*(-I))*(((Real.log (x₂ ^ 2+y₂ ^ 2):ℂ)-Real.log (x₂ ^ 2+y₁ ^ 2))/2 -
           ((Real.log (x₁ ^ 2+y₂ ^ 2):ℂ)-Real.log (x₁ ^ 2+y₁ ^ 2))/2)) +
           I*(-(Real.arctan (x₂ / y₁)-Real.arctan (x₁ / y₁)) +
                (Real.arctan (x₂ / y₂)-Real.arctan (x₁ / y₂)) +
                (Real.arctan (y₂ / x₂)-Real.arctan (y₁ / x₂)) -
                (Real.arctan (y₂ / x₁)-Real.arctan (y₁ / x₁)):ℂ):=by ring
   _ = 0+I*(2*Real.pi):=by rw [hI2,one_mul,hlog_eq,harc_C]
   _ = 2*Real.pi*I:=by ring
theorem mellin_sq {c:ℝ} (hc:0 < c) (a:ℝ) :
 (1/(2*Real.pi:ℂ)) *
  ∫ t:ℝ,Complex.exp ((a:ℂ)*((c:ℂ)+(t:ℂ)*I))/((c:ℂ)+(t:ℂ)*I)^2 =
  ((max a 0:ℝ):ℂ):=by
 let f (z:ℂ):ℂ:=Complex.exp ((a:ℂ)*z)/z^2
 have hdiff_off0:∀ z:ℂ,z≠0 → DifferentiableAt ℂ f z:=fun z hz =>
  (Complex.differentiableAt_exp.comp z (differentiableAt_id.const_mul _)).div
   (differentiableAt_pow 2) (pow_ne_zero 2 hz)
 have hlim_eq:Tendsto (fun T:ℝ => ∫ t in (-T)..T,f ((c:ℂ)+(t:ℂ)*I)) atTop
  (𝓝 (∫ t:ℝ,f ((c:ℂ)+(t:ℂ)*I))):=
  intervalIntegral_tendsto_integral (integrable_mellin_sq hc a) tendsto_neg_atTop_atBot tendsto_id
 have hrect_inv_z:=@rect_integral_inv_z
 by_cases ha:a ≤ 0
 · rw [max_eq_right ha]
   have hzero:∫ t:ℝ,f ((c:ℂ)+(t:ℂ)*I)=0:=by
    have hrect_zero (R T:ℝ) (hR:c < R) (hT:0 < T) :
     (∫ t in (-T)..T,f ((c:ℂ)+(t:ℂ)*I)) =
     (∫ t in (-T)..T,f ((R:ℂ)+(t:ℂ)*I)) +
     ((∫ x in c..R,f ((x:ℂ)+((-T):ℂ)*I)) -
      (∫ x in c..R,f ((x:ℂ)+(T:ℂ)*I)))*(-I):=by
     have hdiff:DifferentiableOn ℂ f (Set.uIcc c R ×ℂ Set.uIcc (-T) T):=fun z hz=>by
      refine (hdiff_off0 z ?_).differentiableWithinAt
      intro h0;have:=hz.1;rw [h0,Set.uIcc_of_le hR.le] at this;simp at this;linarith
     have hvan:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((c:ℂ)+((-T):ℂ)*I) ((R:ℂ)+(T:ℂ)*I) (by
       simpa [Complex.add_re,Complex.add_im] using hdiff)
     simp only [Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,
      Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,
      sub_zero,add_zero,zero_add,neg_zero,smul_eq_mul] at hvan
     push_cast at hvan
     have hI:I*(-I)=1:=by rw [mul_neg,Complex.I_mul_I,neg_neg]
     have h1:I*(∫ t in (-T)..T,f ((c:ℂ)+(t:ℂ)*I)) =
      I*(∫ t in (-T)..T,f ((R:ℂ)+(t:ℂ)*I)) +
      ((∫ x in c..R,f ((x:ℂ)+(-↑T)*I))-(∫ x in c..R,f ((x:ℂ)+(↑T)*I))):=by
      have:(∫ x in c..R,f ((x:ℂ)+(-↑T)*I))-(∫ x in c..R,f ((x:ℂ)+(↑T)*I)) +
       I*(∫ y in (-T)..T,f ((R:ℂ)+(y:ℂ)*I)) -
       I*(∫ y in (-T)..T,f ((c:ℂ)+(y:ℂ)*I))=0:=hvan
      have h0:=(sub_eq_zero.mp this).symm
      rw [add_comm] at h0
      exact h0
     generalize (∫ t in (-T)..T,f ((c:ℂ)+(t:ℂ)*I))=Ic at h1 ⊢
     generalize (∫ t in (-T)..T,f ((R:ℂ)+(t:ℂ)*I))=Ir at h1 ⊢
     generalize ((∫ x in c..R,f ((x:ℂ)+(-↑T)*I))-(∫ x in c..R,f ((x:ℂ)+(↑T)*I)))=H at h1 ⊢
     calc Ic=(-I)*(I*Ic):=by rw [← mul_assoc,show (-I)*I=1 by rw [neg_mul,Complex.I_mul_I,neg_neg],one_mul]
       _ = (-I)*(I*Ir+H):=by rw [h1]
       _ = (-I)*I*Ir+H*(-I):=by ring
       _ = Ir+H*(-I):=by rw [show (-I)*I=1 by rw [neg_mul,Complex.I_mul_I,neg_neg],one_mul]
    have hbd_rect (T:ℝ) (hT:c+1 ≤ T) :
     ‖∫ t in (-T)..T,f ((c:ℂ)+(t:ℂ)*I)‖ ≤
      2*Real.pi/T+2*(1/T):=by
     rw [hrect_zero T T (by linarith) (by linarith)]
     have hv:‖∫ t in (-T)..T,f ((T:ℂ)+(t:ℂ)*I)‖ ≤ 2/T:=by
      calc ‖∫ t in (-T)..T,f ((T:ℂ)+(t:ℂ)*I)‖
          ≤ ∫ t in (-T)..T,‖f ((T:ℂ)+(t:ℂ)*I)‖:=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ _t in (-T)..T,(1/T^2:ℝ):=by
            apply intervalIntegral.integral_mono_on (by linarith)
            · refine (Continuous.intervalIntegrable ?_ _ _).norm
              refine Continuous.div (by fun_prop) (by fun_prop) fun t=>pow_ne_zero 2 fun h=>by
                have:=congr_arg Complex.re h;simp at this;linarith
            · exact intervalIntegrable_const
            · intro t _
              dsimp [f]
              rw [norm_div,Complex.norm_exp,norm_pow]
              have hre:((a:ℂ)*((T:ℂ)+(t:ℂ)*I)).re=a*T:=by simp [Complex.mul_re]
              rw [hre,Complex.sq_norm,Complex.normSq_apply]
              simp [Complex.add_re,Complex.add_im]
              have hTpos:0 < T:=by linarith
              have hexp:Real.exp (a*T) ≤ 1:=
                Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha hTpos.le)
              exact (div_le_div₀ zero_le_one hexp (pow_pos hTpos 2) (by nlinarith)).trans_eq (one_div _)
        _ = (T-(-T))*(1/T^2):=by simp
        _ = 2/T:=by field_simp [show T≠0 by linarith];ring
     have hh (y:ℝ) (hy : |y| = T) :
      ‖∫ x in c..T,f ((x:ℂ)+(y:ℂ)*I)‖ ≤ 1/T:=by
      calc ‖∫ x in c..T,f ((x:ℂ)+(y:ℂ)*I)‖
          ≤ ∫ x in c..T,‖f ((x:ℂ)+(y:ℂ)*I)‖:=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ _x in c..T,(1/T^2:ℝ):=by
            apply intervalIntegral.integral_mono_on (by linarith)
            · refine (Continuous.intervalIntegrable ?_ _ _).norm
              refine Continuous.div (by fun_prop) (by fun_prop) fun x=>pow_ne_zero 2 fun h=>by
                have:=congr_arg Complex.im h;simp at this;rw [this,abs_zero] at hy;linarith
            · exact intervalIntegrable_const
            · intro x hx
              dsimp [f]
              rw [norm_div,Complex.norm_exp,norm_pow]
              have hre:((a:ℂ)*((x:ℂ)+(y:ℂ)*I)).re=a*x:=by simp [Complex.mul_re]
              rw [hre,Complex.sq_norm,Complex.normSq_apply]
              simp [Complex.add_re,Complex.add_im]
              have hy2:y*y=T^2:=by rw [← sq,← sq_abs,hy]
              have hexp:Real.exp (a*x) ≤ 1:=
                Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha (by linarith [hx.1]))
              have hTpos:0 < T:=by linarith
              have hden_ge:T^2 ≤ x*x+y*y:=by nlinarith
              exact (div_le_div₀ zero_le_one hexp (pow_pos hTpos 2) hden_ge).trans_eq (one_div _)
        _ = (T-c)*(1/T^2):=by simp
        _ ≤ T*(1/T^2):=by gcongr;linarith
        _ = 1/T:=by field_simp [show T≠0 by linarith]
     have h1:=hh (-T) (by rw [abs_neg,abs_of_pos (by linarith)])
     have h2:=hh T (abs_of_pos (by linarith))
     have h1':‖∫ x in c..T,f ((x:ℂ)+(-↑T)*I)‖ ≤ 1/T:=by simpa using h1
     have hsub:=norm_sub_le (∫ x in c..T,f ((x:ℂ)+(-↑T)*I)) (∫ x in c..T,f ((x:ℂ)+(↑T)*I))
     have hadd:=norm_add_le (∫ t in (-T)..T,f ((T:ℂ)+(t:ℂ)*I))
      (((∫ x in c..T,f ((x:ℂ)+(-↑T)*I))-(∫ x in c..T,f ((x:ℂ)+(↑T)*I)))*(-I))
     rw [norm_mul,norm_neg,Complex.norm_I,mul_one] at hadd
     have hpi:=Real.two_le_pi
     have hTpos:0 < T:=by linarith
     have:2/T ≤ 2*Real.pi/T:=by gcongr;linarith
     linarith
    have hnorm_lim:Tendsto (fun T:ℝ => ‖∫ t in (-T)..T,f ((c:ℂ)+(t:ℂ)*I)‖) atTop
     (𝓝 ‖∫ t:ℝ,f ((c:ℂ)+(t:ℂ)*I)‖):=hlim_eq.norm
    have h0_lim:Tendsto (fun T:ℝ => 2*Real.pi/T+2*(1/T)) atTop (𝓝 0):=by
     have h1:Tendsto (fun T:ℝ => (1:ℝ)/T) atTop (𝓝 0):=
      tendsto_const_nhds.div_atTop tendsto_id
     have h2:Tendsto (fun T:ℝ => (2*Real.pi)*(1/T)+2*(1/T)) atTop (𝓝 0):=by
      simpa using (h1.const_mul (2*Real.pi)).add (h1.const_mul 2)
     refine h2.congr fun T=>by ring
    have hle0:‖∫ t:ℝ,f ((c:ℂ)+(t:ℂ)*I)‖ ≤ 0:=
     le_of_tendsto_of_tendsto hnorm_lim h0_lim (by filter_upwards [eventually_ge_atTop (c+1)] with T hT;exact hbd_rect T hT)
    exact norm_le_zero_iff.mp hle0
   simpa [f] using hzero
 · push Not at ha
   rw [max_eq_left ha.le]
   let h1:ℂ → ℂ:=dslope (fun w=>Complex.exp ((a:ℂ)*w)) 0
   let h2:ℂ → ℂ:=dslope h1 0
   have hh1_diff:Differentiable ℂ h1:=by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
     (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).differentiableOn
   have hh2_diff:Differentiable ℂ h2:=by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hh1_diff.differentiableOn
   have hh1_0:h1 0=(a:ℂ):=by
    have hd:HasDerivAt (fun w:ℂ => Complex.exp ((a:ℂ)*w)) (a:ℂ) 0:=by
     have h0:HasDerivAt (fun w:ℂ => (a:ℂ)*w) (a:ℂ) 0:=by
      simpa using (hasDerivAt_id (0:ℂ)).const_mul (a:ℂ)
     exact ((Complex.hasDerivAt_exp ((a:ℂ)*0)).comp 0 h0).congr_deriv (by simp)
    change dslope (fun w=>Complex.exp ((a:ℂ)*w)) 0 0=(a:ℂ)
    rw [dslope_same,hd.deriv]
   have hsplit (z:ℂ) (hz:z≠0):f z=h2 z+1/z^2+(a:ℂ)/z:=by
    have hh1_z:h1 z=(Complex.exp ((a:ℂ)*z)-1)/z:=by
     simp [h1,dslope_of_ne _ hz,slope_def_field]
    have hh2_z:h2 z=(h1 z-(a:ℂ))/z:=by
     simp [h2,dslope_of_ne _ hz,slope_def_field,hh1_0]
    dsimp [f];rw [hh2_z,hh1_z];field_simp [hz];ring
   have hrect_f {R T:ℝ} (hR:0 < R) (hT:0 < T) :
    ((∫ x in (-R)..c,f ((x:ℂ)+((-T):ℂ)*I)) -
     (∫ x in (-R)..c,f ((x:ℂ)+(T:ℂ)*I))) +
    I • (∫ y in (-T)..T,f ((c:ℂ)+(y:ℂ)*I)) -
    I • (∫ y in (-T)..T,f (((-R):ℂ)+(y:ℂ)*I))=2*Real.pi*I*(a:ℂ):=by
    have hne_h (y:ℝ) (hy:y≠0) (x:ℝ):(x:ℂ)+(y:ℂ)*I≠0:=
     fun h=>hy (by simpa using congr_arg Complex.im h)
    have hne_v (x:ℝ) (hx:x≠0) (y:ℝ):(x:ℂ)+(y:ℂ)*I≠0:=
     fun h=>hx (by simpa using congr_arg Complex.re h)
    have hr_h2:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn h2
     (((-R):ℂ)+((-T):ℂ)*I) ((c:ℂ)+(T:ℂ)*I) hh2_diff.differentiableOn
    simp only [Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,
     Complex.ofReal_re,Complex.ofReal_im,
     Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,
     sub_zero,add_zero,zero_add,neg_zero] at hr_h2
    push_cast at hr_h2
    have hinv2_h (y:ℝ) (hy:y≠0) :
     ∫ x in (-R)..c,(1:ℂ)/((x:ℂ)+(y:ℂ)*I)^2 =
      -(1/((c:ℂ)+(y:ℂ)*I))+1/(((-R):ℂ)+(y:ℂ)*I):=by
     have hp (x:ℝ) (_:x∈Set.uIcc (-R) c) :
      HasDerivAt (fun x:ℝ => -(1/((x:ℂ)+(y:ℂ)*I)))
       ((1:ℂ)/((x:ℂ)+(y:ℂ)*I)^2) x:=by
      have hd:HasDerivAt (fun x:ℝ => (x:ℂ)+(y:ℂ)*I) 1 x:=
       (hasDerivAt_id x).ofReal_comp.add_const _
      exact ((hd.inv (hne_h y hy x)).neg.congr_of_eventuallyEq
       (Eventually.of_forall fun u=>by simp [one_div])).congr_deriv (by ring)
     rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hp (Continuous.intervalIntegrable (by
      refine continuous_const.div (by fun_prop) fun x=>pow_ne_zero 2 (hne_h y hy x)) _ _)]
     push_cast;ring
    have hinv2_v (x:ℝ) (hx:x≠0) :
     I • ∫ y in (-T)..T,(1:ℂ)/((x:ℂ)+(y:ℂ)*I)^2 =
      -(1/((x:ℂ)+(T:ℂ)*I))+1/((x:ℂ)+((-T):ℂ)*I):=by
     have hp (y:ℝ) (_:y∈Set.uIcc (-T) T) :
      HasDerivAt (fun y:ℝ => -(1/((x:ℂ)+(y:ℂ)*I)))
       (I*((1:ℂ)/((x:ℂ)+(y:ℂ)*I)^2)) y:=by
      have hd:HasDerivAt (fun y:ℝ => (x:ℂ)+(y:ℂ)*I) I y:=by
       have:=((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (x:ℂ)
       exact this.congr_deriv (by simp)
      exact ((hd.inv (hne_v x hx y)).neg.congr_of_eventuallyEq
       (Eventually.of_forall fun u=>by simp [one_div])).congr_deriv (by ring)
     rw [smul_eq_mul,← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hp (Continuous.intervalIntegrable (by
       refine continuous_const.mul (continuous_const.div (by fun_prop)
        fun y=>pow_ne_zero 2 (hne_v x hx y))) _ _)]
     push_cast;ring
    have hr_inv:=hrect_inv_z (x₁:=-R) (x₂:=c) (y₁:=-T) (y₂:=T)
     (by linarith) hc (by linarith) hT
    have hsplit_h (y:ℝ) (hy:y≠0) :
     ∫ x in (-R)..c,f ((x:ℂ)+(y:ℂ)*I) =
     (∫ x in (-R)..c,h2 ((x:ℂ)+(y:ℂ)*I)) +
     (∫ x in (-R)..c,(1:ℂ)/((x:ℂ)+(y:ℂ)*I)^2) +
     (a:ℂ) * ∫ x in (-R)..c,(1:ℂ)/((x:ℂ)+(y:ℂ)*I):=by
     have hc1:IntervalIntegrable (fun x:ℝ => h2 ((x:ℂ)+(y:ℂ)*I)) volume (-R) c:=
      (hh2_diff.continuous.comp (by fun_prop)).intervalIntegrable _ _
     have hc2:IntervalIntegrable (fun x:ℝ => (1:ℂ)/((x:ℂ)+(y:ℂ)*I)^2) volume (-R) c:=
      (continuous_const.div (by fun_prop) fun x=>pow_ne_zero 2 (hne_h y hy x)).intervalIntegrable _ _
     have hc3:IntervalIntegrable (fun x:ℝ => (a:ℂ)/((x:ℂ)+(y:ℂ)*I)) volume (-R) c:=
      (continuous_const.div (by fun_prop) fun x=>hne_h y hy x).intervalIntegrable _ _
     have heq:(fun x:ℝ => f ((x:ℂ)+(y:ℂ)*I))=fun x:ℝ =>
      h2 ((x:ℂ)+(y:ℂ)*I)+1/((x:ℂ)+(y:ℂ)*I)^2+(a:ℂ)/((x:ℂ)+(y:ℂ)*I):=by
      ext x;exact hsplit _ (hne_h y hy x)
     rw [heq,intervalIntegral.integral_add (hc1.add hc2) hc3,intervalIntegral.integral_add hc1 hc2]
     congr 1;simp_rw [← intervalIntegral.integral_const_mul]
     exact intervalIntegral.integral_congr fun x _=>by ring
    have hsplit_v (x:ℝ) (hx:x≠0) :
     I • ∫ y in (-T)..T,f ((x:ℂ)+(y:ℂ)*I) =
     I • (∫ y in (-T)..T,h2 ((x:ℂ)+(y:ℂ)*I)) +
     I • (∫ y in (-T)..T,(1:ℂ)/((x:ℂ)+(y:ℂ)*I)^2) +
     (a:ℂ)*(I • ∫ y in (-T)..T,(1:ℂ)/((x:ℂ)+(y:ℂ)*I)):=by
     have hc1:IntervalIntegrable (fun y:ℝ => h2 ((x:ℂ)+(y:ℂ)*I)) volume (-T) T:=
      (hh2_diff.continuous.comp (by fun_prop)).intervalIntegrable _ _
     have hc2:IntervalIntegrable (fun y:ℝ => (1:ℂ)/((x:ℂ)+(y:ℂ)*I)^2) volume (-T) T:=
      (continuous_const.div (by fun_prop) fun y=>pow_ne_zero 2 (hne_v x hx y)).intervalIntegrable _ _
     have hc3:IntervalIntegrable (fun y:ℝ => (a:ℂ)/((x:ℂ)+(y:ℂ)*I)) volume (-T) T:=
      (continuous_const.div (by fun_prop) fun y=>hne_v x hx y).intervalIntegrable _ _
     have heq:(fun y:ℝ => f ((x:ℂ)+(y:ℂ)*I))=fun y:ℝ =>
      h2 ((x:ℂ)+(y:ℂ)*I)+1/((x:ℂ)+(y:ℂ)*I)^2+(a:ℂ)/((x:ℂ)+(y:ℂ)*I):=by
      ext y;exact hsplit _ (hne_v x hx y)
     rw [heq,intervalIntegral.integral_add (hc1.add hc2) hc3,intervalIntegral.integral_add hc1 hc2,
      smul_add,smul_add]
     congr 1;simp_rw [smul_eq_mul,← intervalIntegral.integral_const_mul]
     exact intervalIntegral.integral_congr fun y _=>by ring
    push_cast at hr_h2 hr_inv hinv2_h hinv2_v hsplit_h hsplit_v ⊢
    have h_s1:=hsplit_h (-T) (by linarith);push_cast at h_s1
    have h_s2:=hsplit_h T hT.ne';push_cast at h_s2
    have h_s3:=hsplit_v c hc.ne';push_cast at h_s3
    have h_s4:=hsplit_v (-R) (by linarith);push_cast at h_s4
    have h_i1:=hinv2_h (-T) (by linarith);push_cast at h_i1
    have h_i2:=hinv2_h T hT.ne';push_cast at h_i2
    have h_i3:=hinv2_v c hc.ne';push_cast at h_i3
    have h_i4:=hinv2_v (-R) (by linarith);push_cast at h_i4
    rw [h_s1,h_s2,h_s3,h_s4,h_i1,h_i2,h_i3,h_i4]
    linear_combination hr_h2+(a:ℂ)*hr_inv
   have hbd (T:ℝ) (hT:max 1 c ≤ T) :
    ‖(1/(2*Real.pi:ℂ))*(∫ t in (-T)..T,f ((c:ℂ)+(t:ℂ)*I))-(a:ℂ)‖ ≤
     Real.exp (-a*T)/T+2*Real.exp (a*c)/T:=by
    have hT1:1 ≤ T:=(le_max_left 1 c).trans hT
    have hcT:c ≤ T:=(le_max_right 1 c).trans hT
    have hTpos:0 < T:=by linarith
    have hr:=hrect_f hTpos hTpos
    have hI_eq:I • (∫ y in (-T)..T,f ((c:ℂ)+(y:ℂ)*I))-2*Real.pi*I*(a:ℂ) =
     I • (∫ y in (-T)..T,f (((-T):ℂ)+(y:ℂ)*I)) +
     ((∫ x in (-T)..c,f ((x:ℂ)+(T:ℂ)*I)) -
      (∫ x in (-T)..c,f ((x:ℂ)+((-T):ℂ)*I))):=by
     simp only [smul_eq_mul] at hr ⊢
     linear_combination hr
    have hdiv_eq:(1/(2*Real.pi:ℂ))*(∫ t in (-T)..T,f ((c:ℂ)+(t:ℂ)*I))-(a:ℂ) =
     (1/(2*Real.pi*I:ℂ)) *
     (I • (∫ y in (-T)..T,f (((-T):ℂ)+(y:ℂ)*I)) +
      ((∫ x in (-T)..c,f ((x:ℂ)+(T:ℂ)*I)) -
       (∫ x in (-T)..c,f ((x:ℂ)+((-T):ℂ)*I)))):=by
     rw [← hI_eq,smul_eq_mul]
     have hpi:(Real.pi:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
     have hrew:(1/(2*Real.pi*I:ℂ))*(I*(∫ t in (-T)..T,f ((c:ℂ)+(t:ℂ)*I))-2*Real.pi*I*(a:ℂ)) =
      (1/(2*Real.pi:ℂ))*(∫ t in (-T)..T,f ((c:ℂ)+(t:ℂ)*I))-(a:ℂ):=by
      generalize (∫ t in (-T)..T,f ((c:ℂ)+(t:ℂ)*I))=J
      field_simp [hpi,Complex.I_ne_zero]
     exact hrew.symm
    rw [hdiv_eq,norm_mul]
    have hpref:‖(1/(2*Real.pi*I:ℂ))‖=1/(2*Real.pi):=by
     rw [norm_div,norm_one,norm_mul,norm_mul,Complex.norm_ofNat,
      Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,Complex.norm_I,mul_one]
    rw [hpref]
    have hv:‖∫ y in (-T)..T,f (((-T):ℂ)+(y:ℂ)*I)‖ ≤ 2*Real.exp (-a*T)/T:=by
     calc ‖∫ y in (-T)..T,f (((-T):ℂ)+(y:ℂ)*I)‖
         ≤ ∫ y in (-T)..T,‖f (((-T):ℂ)+(y:ℂ)*I)‖:=
           intervalIntegral.norm_integral_le_integral_norm (by linarith)
       _ ≤ ∫ _y in (-T)..T,(Real.exp (-a*T)/T^2:ℝ):=by
           apply intervalIntegral.integral_mono_on (by linarith)
           · refine (Continuous.intervalIntegrable ?_ _ _).norm
             exact (Complex.continuous_exp.comp (by fun_prop)).div (by fun_prop)
               fun y=>pow_ne_zero 2 (fun h0=>by have:=congr_arg Complex.re h0;simp at this;linarith)
           · exact intervalIntegrable_const
           · intro y _
             dsimp [f];rw [norm_div,Complex.norm_exp,norm_pow]
             have hre:((a:ℂ)*(((-T):ℂ)+(y:ℂ)*I)).re=-a*T:=by simp [Complex.mul_re]
             rw [hre,Complex.sq_norm,Complex.normSq_apply];simp [Complex.add_re,Complex.add_im]
             exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by nlinarith) (by nlinarith)
       _ = (T-(-T))*(Real.exp (-a*T)/T^2):=by simp [mul_div_assoc]
       _ = 2*Real.exp (-a*T)/T:=by field_simp [hTpos.ne'];ring
    have hh (y:ℝ) (hy : |y| = T) :
     ‖∫ x in (-T)..c,f ((x:ℂ)+(y:ℂ)*I)‖ ≤ 2*Real.exp (a*c)/T:=by
     calc ‖∫ x in (-T)..c,f ((x:ℂ)+(y:ℂ)*I)‖
         ≤ ∫ x in (-T)..c,‖f ((x:ℂ)+(y:ℂ)*I)‖:=
           intervalIntegral.norm_integral_le_integral_norm (by linarith)
       _ ≤ ∫ _x in (-T)..c,(Real.exp (a*c)/T^2:ℝ):=by
           apply intervalIntegral.integral_mono_on (by linarith)
           · refine (Continuous.intervalIntegrable ?_ _ _).norm
             exact (Complex.continuous_exp.comp (by fun_prop)).div (by fun_prop)
               fun x=>pow_ne_zero 2 (fun h0=>by
                 have:=congr_arg Complex.im h0;simp at this;rw [this,abs_zero] at hy;linarith)
           · exact intervalIntegrable_const
           · intro x hx
             dsimp [f];rw [norm_div,Complex.norm_exp,norm_pow]
             have hre:((a:ℂ)*((x:ℂ)+(y:ℂ)*I)).re=a*x:=by simp [Complex.mul_re]
             rw [hre,Complex.sq_norm,Complex.normSq_apply];simp [Complex.add_re,Complex.add_im]
             have hy2:y*y=T^2:=by rw [← sq,← sq_abs,hy]
             exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 ha.le))
               (by nlinarith) (by nlinarith)
       _ = (c-(-T))*(Real.exp (a*c)/T^2):=by simp [mul_div_assoc]
       _ ≤ (2*T)*(Real.exp (a*c)/T^2):=by gcongr;linarith
       _ = 2*Real.exp (a*c)/T:=by field_simp [hTpos.ne']
    have htot:‖I • (∫ y in (-T)..T,f (((-T):ℂ)+(y:ℂ)*I)) +
     ((∫ x in (-T)..c,f ((x:ℂ)+(T:ℂ)*I)) -
      (∫ x in (-T)..c,f ((x:ℂ)+((-T):ℂ)*I)))‖ ≤
     2*Real.exp (-a*T)/T+4*Real.exp (a*c)/T:=by
     have h1:=hh T (abs_of_pos hTpos)
     have h2:‖∫ x in (-T)..c,f ((x:ℂ)+(-↑T)*I)‖ ≤ 2*Real.exp (a*c)/T:=by
      simpa using hh (-T) (by rw [abs_neg,abs_of_pos hTpos])
     have h3:=norm_sub_le (∫ x in (-T)..c,f ((x:ℂ)+(T:ℂ)*I))
      (∫ x in (-T)..c,f ((x:ℂ)+(-↑T)*I))
     have h4:=norm_add_le (I • ∫ y in (-T)..T,f ((-↑T)+(y:ℂ)*I))
      ((∫ x in (-T)..c,f ((x:ℂ)+(T:ℂ)*I)) -
       (∫ x in (-T)..c,f ((x:ℂ)+(-↑T)*I)))
     rw [norm_smul,Complex.norm_I,one_mul] at h4
     calc _ ≤ ‖∫ y in (-T)..T,f ((-↑T)+(y:ℂ)*I)‖ +
           (‖∫ x in (-T)..c,f ((x:ℂ)+(T:ℂ)*I)‖ +
            ‖∫ x in (-T)..c,f ((x:ℂ)+(-↑T)*I)‖):=h4.trans (by linarith [h3])
       _ ≤ 2*Real.exp (-a*T)/T+(2*Real.exp (a*c)/T+2*Real.exp (a*c)/T):=by
           exact add_le_add hv (add_le_add h1 h2)
       _ = 2*Real.exp (-a*T)/T+4*Real.exp (a*c)/T:=by ring
    have hpi2:1 ≤ Real.pi:=by linarith [Real.two_le_pi]
    calc 1/(2*Real.pi)*‖_‖
        ≤ 1/2*(2*Real.exp (-a*T)/T+4*Real.exp (a*c)/T):=by
          apply mul_le_mul (by gcongr;linarith) htot (norm_nonneg _) (by positivity)
      _ = Real.exp (-a*T)/T+2*Real.exp (a*c)/T:=by ring
   have hlim_lhs:Tendsto (fun T:ℝ => ‖(1/(2*Real.pi:ℂ)) *
    (∫ t in (-T)..T,f ((c:ℂ)+(t:ℂ)*I))-(a:ℂ)‖) atTop
    (𝓝 ‖(1/(2*Real.pi:ℂ))*(∫ t:ℝ,f ((c:ℂ)+(t:ℂ)*I))-(a:ℂ)‖):=
    ((hlim_eq.const_mul _).sub tendsto_const_nhds).norm
   have hlim_rhs:Tendsto (fun T:ℝ => Real.exp (-a*T)/T+2*Real.exp (a*c)/T) atTop (𝓝 0):=by
    have h1:Tendsto (fun T:ℝ => Real.exp (-a*T)/T) atTop (𝓝 0):=by
     refine squeeze_zero' (by filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT;positivity)
      (by filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT;exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith)) (by linarith))
      (tendsto_const_nhds.div_atTop tendsto_id)
    have h2:Tendsto (fun T:ℝ => 2*Real.exp (a*c)/T) atTop (𝓝 0):=
     tendsto_const_nhds.div_atTop tendsto_id
    simpa using h1.add h2
   have hle0:=le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (by filter_upwards [eventually_ge_atTop (max 1 c)] with T hT;exact hbd T hT)
   exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
theorem mellin_Kh {c h y:ℝ} (hc:0 < c) (hh:0 < h) (hy:0 < y) :
 (1/(2*Real.pi:ℂ)) *
  ∫ t:ℝ,(y:ℂ)^((c:ℂ)+(t:ℂ)*I)*Kh h ((c:ℂ)+(t:ℂ)*I) =
  (phiH h y:ℂ):=by
 have heq (t:ℝ):(y:ℂ)^((c:ℂ)+(t:ℂ)*I)*Kh h ((c:ℂ)+(t:ℂ)*I) =
  (1/(h:ℂ)) *
   (Complex.exp (((Real.log y+h:ℝ):ℂ)*((c:ℂ)+(t:ℂ)*I))/((c:ℂ)+(t:ℂ)*I)^2 -
    Complex.exp (((Real.log y:ℝ):ℂ)*((c:ℂ)+(t:ℂ)*I))/((c:ℂ)+(t:ℂ)*I)^2):=by
  unfold Kh
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
   ← Complex.ofReal_log hy.le]
  have hhC:(h:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hh.ne'
  have hz:(c:ℂ)+(t:ℂ)*I≠0:=fun h0=>by have:=congr_arg Complex.re h0;simp at this;linarith
  push_cast;field_simp [hhC,hz]
  rw [mul_sub,mul_one,← Complex.exp_add];congr 1;ring
 simp_rw [heq]
 rw [integral_const_mul,integral_sub (integrable_mellin_sq hc _) (integrable_mellin_sq hc _)]
 have h1:=mellin_sq hc (Real.log y+h)
 have h2:=mellin_sq hc (Real.log y)
 rw [phiH_eq_diff hh hy]
 push_cast
 have hrhs:(1/(2*Real.pi:ℂ)) *
  (∫ t:ℝ,Complex.exp (((Real.log y+h:ℝ):ℂ)*((c:ℂ)+(t:ℂ)*I))/((c:ℂ)+(t:ℂ)*I)^2) -
  (1/(2*Real.pi:ℂ)) *
  (∫ t:ℝ,Complex.exp (((Real.log y:ℝ):ℂ)*((c:ℂ)+(t:ℂ)*I))/((c:ℂ)+(t:ℂ)*I)^2) =
  ((max (Real.log y+h) 0:ℝ):ℂ)-((max (Real.log y) 0:ℝ):ℂ):=by rw [h1,h2]
 have hrew:(1/(2*Real.pi:ℂ)) *
  ((1/(h:ℂ)) *
   ((∫ t:ℝ,Complex.exp (((Real.log y+h:ℝ):ℂ)*((c:ℂ)+(t:ℂ)*I))/((c:ℂ)+(t:ℂ)*I)^2) -
    (∫ t:ℝ,Complex.exp (((Real.log y:ℝ):ℂ)*((c:ℂ)+(t:ℂ)*I))/((c:ℂ)+(t:ℂ)*I)^2))) =
  (1/(h:ℂ)) *
   ((1/(2*Real.pi:ℂ)) *
    (∫ t:ℝ,Complex.exp (((Real.log y+h:ℝ):ℂ)*((c:ℂ)+(t:ℂ)*I))/((c:ℂ)+(t:ℂ)*I)^2) -
    (1/(2*Real.pi:ℂ)) *
     (∫ t:ℝ,Complex.exp (((Real.log y:ℝ):ℂ)*((c:ℂ)+(t:ℂ)*I))/((c:ℂ)+(t:ℂ)*I)^2)):=by ring
 push_cast at hrew hrhs
 rw [hrew,hrhs];ring
end OMA.MO463137.Perron
noncomputable section
namespace OMA.MO463137.Local
open Complex MeasureTheory Set Filter Topology Metric
theorem borelCaratheodory_sub_center {f:ℂ → ℂ} {z₀ z:ℂ} {M R r:ℝ}
 (hR:0 < R) (hrR:r < R)
 (hf:DifferentiableOn ℂ f (Metric.ball z₀ R))
 (hre:∀ w∈Metric.ball z₀ R,(f w).re ≤ M)
 (hz:‖z-z₀‖ ≤ r) :
 ‖f z-f z₀‖ ≤ (2*r/(R-r))*(M-(f z₀).re):=by
 have hz_ball:z-z₀∈Metric.ball (0:ℂ) R:=by
  rw [mem_ball,dist_zero_right]
  exact lt_of_le_of_lt hz hrR
 have hz₀_mem:z₀∈Metric.ball z₀ R:=mem_ball_self hR
 have hA_nonneg:0 ≤ M-(f z₀).re:=sub_nonneg.mpr (hre z₀ hz₀_mem)
 set g:ℂ → ℂ:=fun w=>f (z₀ + w)-f z₀
 have hg_diff:DifferentiableOn ℂ g (Metric.ball (0:ℂ) R):=by
  refine (hf.comp (differentiableOn_const z₀ |>.fun_add differentiableOn_id) ?_).sub
   (differentiableOn_const (f z₀))
  intro w hw
  simpa [mem_ball,dist_eq_norm] using hw
 have hg0:g 0=0:=by simp [g]
 have hε : ∀ ε : ℝ,0 < ε →
  ‖f z-f z₀‖ ≤ (2*r/(R-r))*(M-(f z₀).re + ε):=by
  intro ε hε0
  have hM':0 < M-(f z₀).re + ε:=by linarith
  have hmaps:Set.MapsTo g (Metric.ball (0:ℂ) R) {w:ℂ | w.re ≤ M-(f z₀).re + ε}:=by
   intro w hw
   have hw':z₀ + w∈Metric.ball z₀ R:=by
    rw [mem_ball,dist_zero_right] at hw
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact hw
   show (f (z₀ + w)-f z₀).re ≤ M-(f z₀).re + ε
   rw [Complex.sub_re]
   linarith [hre (z₀ + w) hw']
  have hbc:=Complex.borelCaratheodory_zero hM' hg_diff hmaps hR hz_ball hg0
  have hgz:g (z-z₀)=f z-f z₀:=by simp [g]
  rw [hgz] at hbc
  have hmono:2*(M-(f z₀).re + ε)*‖z-z₀‖/(R-‖z-z₀‖) ≤
   (2*r/(R-r))*(M-(f z₀).re + ε):=by
   have hden1:0 < R-‖z-z₀‖:=by linarith
   have hden2:0 < R-r:=by linarith
   have h1:‖z-z₀‖/(R-‖z-z₀‖) ≤ r/(R-r):=by
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith [norm_nonneg (z-z₀)]
   have h2:=mul_le_mul_of_nonneg_left h1 (by linarith:0 ≤ 2*(M-(f z₀).re + ε))
   linarith [show 2*(M-(f z₀).re + ε)*(‖z-z₀‖/(R-‖z-z₀‖)) =
    2*(M-(f z₀).re + ε)*‖z-z₀‖/(R-‖z-z₀‖) by ring,
    show 2*(M-(f z₀).re + ε)*(r/(R-r)) =
     (2*r/(R-r))*(M-(f z₀).re + ε) by ring]
  exact hbc.trans hmono
 by_contra hlt
 push Not at hlt
 set gap:ℝ:=‖f z-f z₀‖-(2*r/(R-r))*(M-(f z₀).re)
 have hgap:0 < gap:=sub_pos.mpr hlt
 have hr_nonneg:0 ≤ r:=le_trans (norm_nonneg (z-z₀)) hz
 have hcoeff_nonneg:0 ≤ 2*r/(R-r):=div_nonneg (by linarith) (by linarith)
 set ε : ℝ:=gap/(2*(2*r/(R-r)+1))
 have hε0:0 < ε:=by positivity
 have hbd:=hε ε hε0
 have hmul:(2*r/(R-r)) * ε ≤ gap/2:=by
  dsimp only [ε]
  have hden:0 < 2*(2*r/(R-r)+1):=by positivity
  rw [mul_div_assoc',div_le_div_iff₀ hden two_pos]
  nlinarith
 linarith [show (2*r/(R-r))*(M-(f z₀).re + ε) =
  (2*r/(R-r))*(M-(f z₀).re)+(2*r/(R-r)) * ε by ring]
def blaschkeFactor (s₀ : ℂ) (R:ℝ) (ρ z:ℂ):ℂ:=
 (R:ℂ)*(z - ρ)/((R:ℂ)^2-starRingEnd ℂ (ρ - s₀)*(z-s₀))
lemma blaschkeFactor_denom_ne_zero {s₀ ρ z:ℂ} {R:ℝ}
 (hR:0 < R) (hρ : ‖ρ - s₀‖ < R) (hz:‖z-s₀‖ ≤ R) :
 (R:ℂ)^2-starRingEnd ℂ (ρ - s₀)*(z-s₀)≠0:=by
 intro h0
 have heq:(R:ℂ)^2=starRingEnd ℂ (ρ - s₀)*(z-s₀):=sub_eq_zero.mp h0
 have hn:=congrArg norm heq
 rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg hR.le,norm_mul,Complex.norm_conj] at hn
 have hlt:‖ρ - s₀‖*‖z-s₀‖ < R^2:=by nlinarith [norm_nonneg (ρ - s₀),norm_nonneg (z-s₀)]
 linarith
theorem blaschkeFactor_norm_eq_one_on_sphere {s₀ ρ z:ℂ} {R:ℝ}
 (hR:0 < R) (hρ : ‖ρ - s₀‖ < R) (hz:z∈Metric.sphere s₀ R) :
 ‖blaschkeFactor s₀ R ρ z‖=1:=by
 rw [Metric.mem_sphere,dist_eq_norm] at hz
 have hden:=blaschkeFactor_denom_ne_zero hR hρ hz.le
 unfold blaschkeFactor
 rw [norm_div,div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
 have hsq:‖(R:ℂ)*(z - ρ)‖^2=‖(R:ℂ)^2-starRingEnd ℂ (ρ - s₀)*(z-s₀)‖^2:=by
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  set a:ℂ:=ρ - s₀
  set w:ℂ:=z-s₀
  have hzr:z - ρ = w-a:=by simp [a,w]
  have hw_sq:Complex.normSq w=R^2:=by
   rw [Complex.normSq_eq_norm_sq,hz]
  rw [hzr,map_mul,Complex.normSq_ofReal]
  have h1:Complex.normSq (w-a)=Complex.normSq w-2*(w*starRingEnd ℂ a).re+Complex.normSq a:=by
   rw [Complex.normSq_sub,Complex.normSq_apply,Complex.normSq_apply]
   simp [Complex.mul_re];ring
  have h2:Complex.normSq ((R:ℂ)^2-starRingEnd ℂ a*w) =
   R^4-2*R^2*(w*starRingEnd ℂ a).re+Complex.normSq a*Complex.normSq w:=by
   rw [Complex.normSq_sub,map_pow,Complex.normSq_ofReal,map_mul,Complex.normSq_conj]
   have hre:((R:ℂ)^2*starRingEnd ℂ (starRingEnd ℂ a*w)).re =
    R^2*(w*starRingEnd ℂ a).re:=by
    rw [map_mul,Complex.conj_conj]
    have hR2:((R:ℂ)^2)=((R^2:ℝ):ℂ):=by push_cast;rfl
    rw [hR2,Complex.re_ofReal_mul]
    have hconj:(a*starRingEnd ℂ w).re=(w*starRingEnd ℂ a).re:=by
     have:=Complex.conj_re (a*starRingEnd ℂ w)
     rw [map_mul,Complex.conj_conj,mul_comm] at this
     exact this.symm
    rw [hconj]
   rw [hre];ring
  rw [h1,h2,hw_sq];ring
 nlinarith [norm_nonneg ((R:ℂ)*(z - ρ)),
  norm_nonneg ((R:ℂ)^2-starRingEnd ℂ (ρ - s₀)*(z-s₀))]
theorem blaschkeFactor_eval_center {s₀ ρ : ℂ} {R:ℝ} (hR:0 < R) :
 blaschkeFactor s₀ R ρ s₀ = -(ρ - s₀)/(R:ℂ):=by
 unfold blaschkeFactor
 have hRne:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hR.ne'
 simp only [sub_self,mul_zero,sub_zero]
 field_simp [hRne]
 ring
theorem blaschkeFactor_norm_center {s₀ ρ : ℂ} {R:ℝ} (hR:0 < R) :
 ‖blaschkeFactor s₀ R ρ s₀‖=‖ρ - s₀‖/R:=by
 rw [blaschkeFactor_eval_center hR,norm_div,norm_neg,Complex.norm_real,
  Real.norm_of_nonneg hR.le]
theorem exists_blaschke_factorization {g:ℂ → ℂ} {s₀ : ℂ} {R r M₀ : ℝ}
 (hr:0 < r) (hrR:r < R)
 (hg:AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
 (hg0:g s₀≠0)
 (hM₀ : ∀ z∈Metric.sphere s₀ R,‖g z‖ ≤ M₀) :
 ∃ (L:List ℂ) (h:ℂ → ℂ),
  (∀ ρ∈L,ρ∈Metric.closedBall s₀ r∧ρ≠s₀∧g ρ = 0) ∧
  (∀ ρ∈Metric.closedBall s₀ r,g ρ = 0 → ρ∈L) ∧
  AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
  (∀ z∈Metric.closedBall s₀ r,h z≠0) ∧
  (∀ z∈Metric.closedBall s₀ R,
   g z=h z*(L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod) ∧
  (∀ z∈Metric.closedBall s₀ R,‖h z‖ ≤ M₀):=by
 have hR:0 < R:=lt_trans hr hrR
 set q:ℝ:=R/r with hq_def
 have hq1:1 < q:=(one_lt_div hr).mpr hrR
 have hg0_pos:0 < ‖g s₀‖:=norm_pos_iff.mpr hg0
 obtain ⟨N,hN⟩:∃ N:ℕ,M₀ < ‖g s₀‖*q^N:=by
  have hev:=(tendsto_pow_atTop_atTop_of_one_lt hq1).eventually
   (Filter.eventually_gt_atTop (M₀ / ‖g s₀‖))
  obtain ⟨N,hN⟩:=hev.exists
  exact ⟨N,by have:=(div_lt_iff₀ hg0_pos).mp hN;linarith⟩
 have hfr_sub:frontier (Metric.ball s₀ R)⊆Metric.sphere s₀ R:=by
  intro z hz
  rw [Metric.mem_sphere]
  have hcl:z∈Metric.closedBall s₀ R:=by
   rw [← closure_ball s₀ hR.ne']
   exact hz.1
  have hnot:z∉Metric.ball s₀ R:=by
   rw [← interior_eq_iff_isOpen.mpr isOpen_ball]
   exact hz.2
  rw [mem_closedBall] at hcl
  rw [mem_ball,not_lt] at hnot
  exact le_antisymm hcl hnot
 have hpeel:∀ (n:ℕ) (f:ℂ → ℂ),
  AnalyticOnNhd ℂ f (Metric.closedBall s₀ R) →
  f s₀≠0 →
  (∀ z∈Metric.sphere s₀ R,‖f z‖ ≤ M₀) →
  M₀ < ‖f s₀‖*q^n →
  ∃ (L:List ℂ) (h:ℂ → ℂ),
   (∀ ρ∈L,ρ∈Metric.closedBall s₀ r∧ρ≠s₀) ∧
   AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
   (∀ z∈Metric.closedBall s₀ r,h z≠0) ∧
   (∀ z∈Metric.closedBall s₀ R,
    f z=h z*(L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod) ∧
   (∀ z∈Metric.closedBall s₀ R,‖h z‖ ≤ M₀):=by
  intro n
  induction n with
  | zero =>
   intro f hf _ hfM hlt
   simp only [pow_zero,mul_one] at hlt
   have hdc:DiffContOnCl ℂ f (Metric.ball s₀ R):=by
    refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn,?_⟩
    rw [closure_ball s₀ hR.ne']
    exact hf.continuousOn
   have hmax:=Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
    (fun z hz=>hfM z (hfr_sub hz))
    (by rw [closure_ball s₀ hR.ne'];exact mem_closedBall_self hR.le)
   linarith
  | succ k ih =>
   intro f hf hf0 hfM hlt
   by_cases hnz:∀ z∈Metric.closedBall s₀ r,f z≠0
   · have hdc:DiffContOnCl ℂ f (Metric.ball s₀ R):=by
      refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn,?_⟩
      rw [closure_ball s₀ hR.ne']
      exact hf.continuousOn
     have hmax:∀ z∈Metric.closedBall s₀ R,‖f z‖ ≤ M₀:=fun z hz =>
      Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
       (fun w hw=>hfM w (hfr_sub hw))
       (by rwa [closure_ball s₀ hR.ne'])
     exact ⟨[],f,by simp,hf,hnz,fun z _=>by simp,hmax⟩
   · push Not at hnz
     obtain ⟨ρ,hρ_mem,hρ_zero⟩:=hnz
     have hρ_ne : ρ≠s₀:=fun h=>hf0 (h▸hρ_zero)
     have hρ_norm:‖ρ - s₀‖ ≤ r:=by simpa [mem_closedBall,dist_eq_norm] using hρ_mem
     have hρ_lt:‖ρ - s₀‖ < R:=lt_of_le_of_lt hρ_norm hrR
     set f₁ : ℂ → ℂ:=fun z =>
      (((R:ℂ)^2-starRingEnd ℂ (ρ - s₀)*(z-s₀))/(R:ℂ))*dslope f ρ z
     have hf₁_an:AnalyticOnNhd ℂ f₁ (Metric.closedBall s₀ R):=by
      have hopen_ex:∃ U:Set ℂ,IsOpen U∧Metric.closedBall s₀ R⊆U ∧
       DifferentiableOn ℂ f U:=by
       refine ⟨{z | AnalyticAt ℂ f z},isOpen_analyticAt ℂ f,fun z hz=>hf z hz,
        fun z hz=>hz.differentiableAt.differentiableWithinAt⟩
      obtain ⟨U,hU_open,hU_sub,hfU⟩:=hopen_ex
      have hρU:U∈𝓝 ρ:=
       hU_open.mem_nhds (hU_sub (Metric.closedBall_subset_closedBall hrR.le hρ_mem))
      have hdsU:DifferentiableOn ℂ (dslope f ρ) U:=
       (Complex.differentiableOn_dslope hρU).mpr hfU
      have hds_an:AnalyticOnNhd ℂ (dslope f ρ) (Metric.closedBall s₀ R):=
       (hdsU.analyticOnNhd hU_open).mono hU_sub
      have hlin_an:AnalyticOnNhd ℂ
       (fun z:ℂ => ((R:ℂ)^2-starRingEnd ℂ (ρ - s₀)*(z-s₀))/(R:ℂ))
       (Metric.closedBall s₀ R):=by
       refine (((analyticOnNhd_const.sub
        (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))).div
        analyticOnNhd_const) fun z _=>Complex.ofReal_ne_zero.mpr hR.ne')
      exact hlin_an.mul hds_an
     have hfac:∀ z∈Metric.closedBall s₀ R,f z=f₁ z*blaschkeFactor s₀ R ρ z:=by
      intro z hz
      have hRne:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hR.ne'
      have hden:=blaschkeFactor_denom_ne_zero hR hρ_lt
       (by simpa [mem_closedBall,dist_eq_norm] using hz)
      have hds_eq:(z - ρ)*dslope f ρ z=f z:=by
       have:=sub_smul_dslope f ρ z
       rw [hρ_zero,sub_zero,smul_eq_mul] at this
       exact this
      dsimp only [f₁,blaschkeFactor]
      calc f z=(z - ρ)*dslope f ρ z:=hds_eq.symm
        _ = (((R:ℂ)^2-starRingEnd ℂ (ρ - s₀)*(z-s₀))/(R:ℂ)*dslope f ρ z) *
            ((R:ℂ)*(z - ρ)/((R:ℂ)^2-starRingEnd ℂ (ρ - s₀)*(z-s₀))):=by
            field_simp [hRne,hden]
     have hf₁0:f₁ s₀≠0:=by
      intro h0
      have:=hfac s₀ (mem_closedBall_self hR.le)
      rw [h0,zero_mul] at this
      exact hf0 this
     have hf₁M:∀ z∈Metric.sphere s₀ R,‖f₁ z‖ ≤ M₀:=by
      intro z hz
      have h1:=congrArg norm (hfac z (sphere_subset_closedBall hz))
      rw [norm_mul,blaschkeFactor_norm_eq_one_on_sphere hR hρ_lt hz,mul_one] at h1
      rw [← h1]
      exact hfM z hz
     have hgrowth:‖f s₀‖*q ≤ ‖f₁ s₀‖:=by
      have h1:=congrArg norm (hfac s₀ (mem_closedBall_self hR.le))
      rw [norm_mul,blaschkeFactor_norm_center hR] at h1
      have hle:‖ρ - s₀‖/R ≤ r/R:=div_le_div_of_nonneg_right hρ_norm hR.le
      have h2:‖f s₀‖ ≤ ‖f₁ s₀‖*(r/R):=by
       rw [h1]
       exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      rw [hq_def,mul_div_assoc',div_le_iff₀ hr]
      have h3:=mul_le_mul_of_nonneg_right h2 hR.le
      have h4:‖f₁ s₀‖*(r/R)*R=‖f₁ s₀‖*r:=by field_simp [hR.ne']
      linarith
     have hlt₁ : M₀ < ‖f₁ s₀‖*q^k:=by
      have hq_pow_nonneg:0 ≤ q^k:=pow_nonneg (by positivity) k
      calc M₀ < ‖f s₀‖*q^(k+1):=hlt
        _ = (‖f s₀‖*q)*q^k:=by rw [pow_succ'];ring
        _ ≤ ‖f₁ s₀‖*q^k:=mul_le_mul_of_nonneg_right hgrowth hq_pow_nonneg
     obtain ⟨L₁,h,hL₁,hh_an,hh_nz,hh_eq,hh_M⟩:=ih f₁ hf₁_an hf₁0 hf₁M hlt₁
     refine ⟨ρ :: L₁,h,?_,hh_an,hh_nz,?_,hh_M⟩
     · intro w hw
       rcases List.mem_cons.mp hw with rfl | hw'
       · exact ⟨hρ_mem,hρ_ne⟩
       · exact hL₁ w hw'
     · intro z hz
       rw [hfac z hz,hh_eq z hz,List.map_cons,List.prod_cons]
       ring
 obtain ⟨L,h,hL,hh_an,hh_nz,hh_eq,hh_M⟩:=hpeel N g hg hg0 hM₀ hN
 refine ⟨L,h,?_,?_,hh_an,hh_nz,hh_eq,hh_M⟩
 · intro ρ hρ
   obtain ⟨hρ_mem,hρ_ne⟩:=hL ρ hρ
   refine ⟨hρ_mem,hρ_ne,?_⟩
   rw [hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)]
   have hzero_fac:blaschkeFactor s₀ R ρ ρ = 0:=by simp [blaschkeFactor]
   have hprod_zero:(L.map (fun w=>blaschkeFactor s₀ R w ρ)).prod=0:=
    List.prod_eq_zero (List.mem_map.mpr ⟨ρ,hρ,hzero_fac⟩)
   rw [hprod_zero,mul_zero]
 · intro ρ hρ_mem hρ_zero
   have hprod:=hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)
   rw [hρ_zero] at hprod
   have h0:(L.map (fun w=>blaschkeFactor s₀ R w ρ)).prod=0:=
    (mul_eq_zero.mp hprod.symm).resolve_left (hh_nz ρ hρ_mem)
   obtain ⟨w,hwL,hBw⟩:=List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
   have hden:=blaschkeFactor_denom_ne_zero hR
    (lt_of_le_of_lt (by simpa [mem_closedBall,dist_eq_norm] using (hL w hwL).1) hrR)
    (by simpa [mem_closedBall,dist_eq_norm] using
     Metric.closedBall_subset_closedBall hrR.le hρ_mem)
   unfold blaschkeFactor at hBw
   have hnum:(R:ℂ)*(ρ - w)=0:=(div_eq_zero_iff.mp hBw).resolve_right hden
   have hρw : ρ = w:=sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left
    (Complex.ofReal_ne_zero.mpr hR.ne'))
   exact hρw▸hwL
theorem hasDerivAt_radial_primitive_ball {H:ℂ → ℂ} {s₀ z:ℂ} {r:ℝ}
 (hH:DifferentiableOn ℂ H (Metric.ball s₀ r)) (hz:z∈Metric.ball s₀ r) :
 HasDerivAt (fun w:ℂ => ∫ u in (0:ℝ)..1,(w-s₀)*H (s₀ + (u:ℂ)*(w-s₀))) (H z) z:=by
 have hH_an:AnalyticOnNhd ℂ H (Metric.ball s₀ r):=hH.analyticOnNhd isOpen_ball
 have hH_cont:ContinuousOn H (Metric.ball s₀ r):=hH_an.continuousOn
 have hH'_an:AnalyticOnNhd ℂ (deriv H) (Metric.ball s₀ r):=fun w hw=>(hH_an w hw).deriv
 have hH'_cont:ContinuousOn (deriv H) (Metric.ball s₀ r):=hH'_an.continuousOn
 set δ : ℝ:=(r-‖z-s₀‖)/2 with hδ_def
 have hδ0:0 < δ:=by
  rw [mem_ball,dist_eq_norm] at hz
  linarith
 have hmem_ball:∀ w∈Metric.closedBall z δ,∀ u∈Set.Icc (0:ℝ) 1,
  s₀ + (u:ℂ)*(w-s₀)∈Metric.ball s₀ r:=by
  intro w hw u hu
  rw [mem_closedBall,dist_eq_norm] at hw
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
   Real.norm_of_nonneg hu.1]
  have hws:‖w-s₀‖ ≤ ‖z-s₀‖ + δ:=by
   have htri:=norm_add_le (w-z) (z-s₀)
   rw [sub_add_sub_cancel] at htri
   linarith
  have hlt:‖z-s₀‖ + δ < r:=by
   rw [mem_ball,dist_eq_norm] at hz;linarith
  calc u*‖w-s₀‖ ≤ 1*‖w-s₀‖:=mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
    _ = ‖w-s₀‖:=one_mul _
    _ ≤ ‖z-s₀‖ + δ:=hws
    _ < r:=hlt
 set Φ : ℂ × ℝ → ℂ:=fun p=>s₀ + (p.2:ℂ)*(p.1-s₀)
 have hΦ_cont:Continuous Φ:=by fun_prop
 set K:Set ℂ:=Φ '' (Metric.closedBall z δ ×ˢ Set.Icc (0:ℝ) 1)
 have hK_comp:IsCompact K:=((isCompact_closedBall z δ).prod isCompact_Icc).image hΦ_cont
 have hK_sub:K⊆Metric.ball s₀ r:=by
  rintro _ ⟨⟨w,u⟩,⟨hw,hu⟩,rfl⟩
  exact hmem_ball w hw u hu
 obtain ⟨M₁,hM₁⟩:=hK_comp.exists_bound_of_continuousOn (hH_cont.mono hK_sub)
 obtain ⟨M₂,hM₂⟩:=hK_comp.exists_bound_of_continuousOn (hH'_cont.mono hK_sub)
 set B:ℝ:=|M₁| + (‖z-s₀‖ + δ) * |M₂|
 have hstep:HasDerivAt
  (fun w:ℂ => ∫ u in (0:ℝ)..1,(w-s₀)*H (s₀ + (u:ℂ)*(w-s₀)))
  (∫ u in (0:ℝ)..1,
   (H (s₀ + (u:ℂ)*(z-s₀))+(z-s₀)*((u:ℂ)*deriv H (s₀ + (u:ℂ)*(z-s₀))))) z:=by
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
   (F:=fun w u=>(w-s₀)*H (s₀ + (u:ℂ)*(w-s₀)))
   (F':=fun w u=>H (s₀ + (u:ℂ)*(w-s₀)) +
    (w-s₀)*((u:ℂ)*deriv H (s₀ + (u:ℂ)*(w-s₀))))
   (bound:=fun _:ℝ => B)
   (Metric.ball_mem_nhds z hδ0) ?_ ?_ ?_ ?_ (intervalIntegrable_const (c:=B)) ?_).2
  · filter_upwards [Metric.ball_mem_nhds z hδ0] with w hw
    have hcw:ContinuousOn (fun u:ℝ => (w-s₀)*H (s₀ + (u:ℂ)*(w-s₀))) (Set.uIcc 0 1):=by
     rw [Set.uIcc_of_le zero_le_one]
     refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
      hmem_ball w (Metric.ball_subset_closedBall hw) u hu)
     exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
    exact (hcw.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · have hcz:ContinuousOn (fun u:ℝ => (z-s₀)*H (s₀ + (u:ℂ)*(z-s₀))) (Set.uIcc 0 1):=by
     rw [Set.uIcc_of_le zero_le_one]
     refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
      hmem_ball z (mem_closedBall_self hδ0.le) u hu)
     exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
    exact hcz.intervalIntegrable
  · have hcz':ContinuousOn (fun u:ℝ =>
     H (s₀ + (u:ℂ)*(z-s₀)) +
      (z-s₀)*((u:ℂ)*deriv H (s₀ + (u:ℂ)*(z-s₀)))) (Set.uIcc 0 1):=by
     rw [Set.uIcc_of_le zero_le_one]
     have hcomp:ContinuousOn (fun u:ℝ => s₀ + (u:ℂ)*(z-s₀)) (Set.Icc 0 1):=
      continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
     exact (hH_cont.comp hcomp fun u hu=>hmem_ball z (mem_closedBall_self hδ0.le) u hu).add
      (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
       (hH'_cont.comp hcomp fun u hu=>hmem_ball z (mem_closedBall_self hδ0.le) u hu)))
    exact (hcz'.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall fun u hu w hw => ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu_cc:u∈Set.Icc (0:ℝ) 1:=⟨hu.1.le,hu.2⟩
    have hw_cb:w∈Metric.closedBall z δ:=Metric.ball_subset_closedBall hw
    have hKmem:s₀ + (u:ℂ)*(w-s₀)∈K:=
     ⟨(w,u),⟨hw_cb,hu_cc⟩,rfl⟩
    have h1:‖H (s₀ + (u:ℂ)*(w-s₀))‖ ≤ |M₁|:=
     (hM₁ _ hKmem).trans (le_abs_self M₁)
    have h2:‖deriv H (s₀ + (u:ℂ)*(w-s₀))‖ ≤ |M₂|:=
     (hM₂ _ hKmem).trans (le_abs_self M₂)
    have hws:‖w-s₀‖ ≤ ‖z-s₀‖ + δ:=by
     have htri:=norm_add_le (w-z) (z-s₀)
     rw [sub_add_sub_cancel] at htri
     rw [mem_closedBall,dist_eq_norm] at hw_cb
     linarith
    have huM2:u*‖deriv H (s₀ + (u:ℂ)*(w-s₀))‖ ≤ 1 * |M₂|:=
     mul_le_mul hu_cc.2 h2 (norm_nonneg _) zero_le_one
    calc ‖H (s₀ + (u:ℂ)*(w-s₀)) +
            (w-s₀)*((u:ℂ)*deriv H (s₀ + (u:ℂ)*(w-s₀)))‖
        ≤ ‖H (s₀ + (u:ℂ)*(w-s₀))‖ +
          ‖w-s₀‖*(u*‖deriv H (s₀ + (u:ℂ)*(w-s₀))‖):=by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu_cc.1]
      _ ≤ |M₁| + (‖z-s₀‖ + δ)*(1 * |M₂|):=by
          gcongr
          exact mul_nonneg hu_cc.1 (norm_nonneg _)
      _ = B:=by dsimp only [B];ring
  · refine Eventually.of_forall fun u hu w hw => ?_
    rw [Set.uIoc_of_le zero_le_one] at hu
    have hu_cc:u∈Set.Icc (0:ℝ) 1:=⟨hu.1.le,hu.2⟩
    have hmem:=hmem_ball w (Metric.ball_subset_closedBall hw) u hu_cc
    have hH_at:HasDerivAt H (deriv H (s₀ + (u:ℂ)*(w-s₀))) (s₀ + (u:ℂ)*(w-s₀)):=
     (hH.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
    have hlin:HasDerivAt (fun x:ℂ => s₀ + (u:ℂ)*(x-s₀)) (u:ℂ) w:=by
     simpa using (hasDerivAt_const w s₀).fun_add (((hasDerivAt_id w).sub_const s₀).const_mul (u:ℂ))
    have hcomp:=hH_at.comp w hlin
    have hmul:=((hasDerivAt_id w).sub_const s₀).fun_mul hcomp
    refine hmul.congr_deriv ?_
    dsimp [Function.comp]
    ring
 have hftc:∫ u in (0:ℝ)..1,
  (H (s₀ + (u:ℂ)*(z-s₀))+(z-s₀)*((u:ℂ)*deriv H (s₀ + (u:ℂ)*(z-s₀)))) =
  H z:=by
  have hderiv_u:∀ u∈Set.uIcc (0:ℝ) 1,
   HasDerivAt (fun t:ℝ => (t:ℂ)*H (s₀ + (t:ℂ)*(z-s₀)))
    (H (s₀ + (u:ℂ)*(z-s₀))+(z-s₀)*((u:ℂ)*deriv H (s₀ + (u:ℂ)*(z-s₀)))) u:=by
   intro u hu
   rw [Set.uIcc_of_le zero_le_one] at hu
   have hmem:=hmem_ball z (mem_closedBall_self hδ0.le) u hu
   have hH_at:HasDerivAt H (deriv H (s₀ + (u:ℂ)*(z-s₀))) (s₀ + (u:ℂ)*(z-s₀)):=
    (hH.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
   have hlin:HasDerivAt (fun t:ℝ => s₀ + (t:ℂ)*(z-s₀)) (z-s₀) u:=by
    have hof:HasDerivAt (fun t:ℝ => (t:ℂ)) 1 u:=(hasDerivAt_id u).ofReal_comp
    simpa using (hasDerivAt_const u s₀).fun_add (hof.mul_const (z-s₀))
   have hcomp:HasDerivAt (fun t:ℝ => H (s₀ + (t:ℂ)*(z-s₀)))
    (deriv H (s₀ + (u:ℂ)*(z-s₀))*(z-s₀)) u:=
    HasDerivAt.comp u hH_at hlin
   have hof:HasDerivAt (fun t:ℝ => (t:ℂ)) 1 u:=(hasDerivAt_id u).ofReal_comp
   refine (hof.fun_mul hcomp).congr_deriv ?_
   ring
  have hcont_u:ContinuousOn (fun u:ℝ =>
   H (s₀ + (u:ℂ)*(z-s₀))+(z-s₀)*((u:ℂ)*deriv H (s₀ + (u:ℂ)*(z-s₀))))
   (Set.uIcc 0 1):=by
   rw [Set.uIcc_of_le zero_le_one]
   have hcomp:ContinuousOn (fun u:ℝ => s₀ + (u:ℂ)*(z-s₀)) (Set.Icc 0 1):=
    continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
   exact (hH_cont.comp hcomp fun u hu=>hmem_ball z (mem_closedBall_self hδ0.le) u hu).add
    (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
     (hH'_cont.comp hcomp fun u hu=>hmem_ball z (mem_closedBall_self hδ0.le) u hu)))
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hcont_u.intervalIntegrable
  simpa using h
 rwa [hftc] at hstep
theorem exists_holomorphic_log_ball {h:ℂ → ℂ} {s₀ : ℂ} {r:ℝ} (hr:0 < r)
 (hh:DifferentiableOn ℂ h (Metric.ball s₀ r))
 (hnz:∀ z∈Metric.ball s₀ r,h z≠0) :
 ∃ L:ℂ → ℂ,L s₀ = 0 ∧
  (∀ z∈Metric.ball s₀ r,HasDerivAt L (deriv h z/h z) z) ∧
  (∀ z∈Metric.ball s₀ r,cexp (L z)=h z/h s₀):=by
 set H:ℂ → ℂ:=fun z=>deriv h z/h z
 have hH_diff:DifferentiableOn ℂ H (Metric.ball s₀ r):=
  (hh.deriv isOpen_ball).div hh hnz
 set L:ℂ → ℂ:=fun w=>∫ u in (0:ℝ)..1,(w-s₀)*H (s₀ + (u:ℂ)*(w-s₀))
 have hL0:L s₀ = 0:=by simp [L]
 have hL_deriv:∀ z∈Metric.ball s₀ r,HasDerivAt L (H z) z:=
  fun z hz=>hasDerivAt_radial_primitive_ball hH_diff hz
 refine ⟨L,hL0,hL_deriv,fun z hz => ?_⟩
 set q:ℂ → ℂ:=fun w=>h w*cexp (-L w)
 have hq_deriv:∀ w∈Metric.ball s₀ r,HasDerivAt q 0 w:=by
  intro w hw
  have hh_at:HasDerivAt h (deriv h w) w:=
   (hh.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  have hL_at:HasDerivAt L (deriv h w/h w) w:=hL_deriv w hw
  have hexp:HasDerivAt (fun x=>cexp (-L x)) (cexp (-L w) * -(deriv h w/h w)) w:=
   hL_at.neg.cexp
  refine (hh_at.mul hexp).congr_deriv ?_
  have hne:=hnz w hw
  field_simp [hne]
  ring
 have hq_const:q z=q s₀:=by
  have hconv:Convex ℝ (Metric.ball s₀ r):=convex_ball s₀ r
  refine hconv.is_const_of_fderivWithin_eq_zero
   (fun w hw=>((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt) ?_
   hz (mem_ball_self hr)
  intro w hw
  rw [fderivWithin_of_isOpen isOpen_ball hw,
   ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).fderiv]
  simp
 have hqs₀ : q s₀ = h s₀:=by simp [q,hL0]
 have hhz₀ : h s₀≠0:=hnz s₀ (mem_ball_self hr)
 rw [hqs₀] at hq_const
 dsimp only [q] at hq_const
 have hmul:h z=h s₀ * cexp (L z):=by
  calc h z=(h z*cexp (-L z))*cexp (L z):=by
        rw [mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]
    _ = h s₀ * cexp (L z):=by rw [hq_const]
 rw [hmul,mul_div_cancel_left₀ _ hhz₀]
private lemma hasDerivAt_logDeriv_list_prod {s₀ : ℂ} {L:List ℂ} {F:ℂ → ℂ → ℂ} {F':ℂ → ℂ}
 (hd:∀ ρ∈L,HasDerivAt (F ρ) (F' ρ) s₀)
 (hnz:∀ ρ∈L,F ρ s₀≠0) :
 HasDerivAt (fun z=>(L.map (fun ρ => F ρ z)).prod)
  ((L.map (fun ρ => F ρ s₀)).prod*(L.map (fun ρ => F' ρ / F ρ s₀)).sum) s₀:=by
 induction L with
 | nil=>simp [hasDerivAt_const]
 | cons a t ih =>
  have ha_d:HasDerivAt (F a) (F' a) s₀:=hd a (List.mem_cons_self ..)
  have ha_nz:F a s₀≠0:=hnz a (List.mem_cons_self ..)
  have ht_ih:=ih (fun ρ hρ => hd ρ (List.mem_cons_of_mem a hρ))
   (fun ρ hρ => hnz ρ (List.mem_cons_of_mem a hρ))
  have hfun:(fun z=>((a :: t).map (fun ρ => F ρ z)).prod) =
   fun z=>F a z*(t.map (fun ρ => F ρ z)).prod:=by
   funext z;simp
  rw [hfun]
  refine (ha_d.fun_mul ht_ih).congr_deriv ?_
  simp only [List.map_cons,List.prod_cons,List.sum_cons]
  field_simp [ha_nz]
private lemma norm_center_prod {c:ℂ} (Z:List ℂ)
 (hZ:∀ ρ∈Z,ρ∈closedBall c (11/6)) :
 ‖(Z.map (fun ρ => blaschkeFactor c (15/8) ρ c)).prod‖ ≤ (44/45:ℝ)^Z.length:=by
 induction Z with
 | nil=>simp
 | cons a Z ih =>
  simp only [List.map_cons,List.prod_cons,norm_mul,List.length_cons,pow_succ]
  rw [mul_comm,blaschkeFactor_norm_center (by norm_num)]
  apply mul_le_mul (ih (fun ρ hρ => hZ _ (List.mem_cons_of_mem _ hρ))) _ (by positivity)
   (by positivity)
  have h:=hZ a (List.mem_cons_self ..)
  rw [mem_closedBall,dist_eq_norm] at h
  linarith
private lemma deriv_zero_free_factor {h:ℂ → ℂ} {c z:ℂ} {A:ℝ}
 (hd:DifferentiableOn ℂ h (ball c (11/6)))
 (hn:∀ w∈ball c (11/6),h w≠0)
 (hA:∀ w∈ball c (11/6),‖h w‖ ≤ A*‖h c‖)
 (hz:z∈closedBall c (7/4)) :
 ‖deriv h z/h z‖ ≤ 5000*Real.log A:=by
 obtain ⟨L,h0,hL,he⟩:=exists_holomorphic_log_ball (by norm_num) hd hn
 have hLd:DifferentiableOn ℂ L (ball c (11/6)):=
  fun w hw=>(hL w hw).differentiableAt.differentiableWithinAt
 have hc:0 < ‖h c‖:=norm_pos_iff.mpr (hn _ (mem_ball_self (by norm_num)))
 have hre:∀ w∈ball c (11/6),(L w).re ≤ Real.log A:=by
  intro w hw
  have hpos:=norm_pos_iff.mpr (div_ne_zero (hn _ hw) (norm_pos_iff.mp hc))
  have hh:‖h w/h c‖ ≤ A:=by rw [norm_div,div_le_iff₀ hc];exact hA _ hw
  have hh':=Real.log_le_log hpos hh
  rwa [← he w hw,Complex.norm_exp,Real.log_exp] at hh'
 have hsub:closedBall z (1/24)⊆ball c (11/6):=by
  intro w hw
  rw [mem_ball]
  linarith [dist_triangle w z c,mem_closedBall.mp hw,mem_closedBall.mp hz]
 have hdiff:=hLd.diffContOnCl_ball hsub
 have hbound:∀ w∈sphere z (1/24),‖L w‖ ≤ 86*Real.log A:=by
  intro w hw
  have hw':‖w-c‖ ≤ 43/24:=by
   rw [← dist_eq_norm]
   linarith [dist_triangle w z c,mem_sphere.mp hw,mem_closedBall.mp hz]
  have hh:=borelCaratheodory_sub_center (by norm_num) (by norm_num) hLd hre hw'
  rw [h0,sub_zero,zero_re,sub_zero] at hh
  norm_num at hh
  linarith
 have hh:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hdiff hbound
 have hz':z∈ball c (11/6):=hsub (mem_closedBall_self (by norm_num))
 rw [(hL _ hz').deriv] at hh
 linarith [hre c (mem_ball_self (by norm_num)),show (L c).re=0 by simp [h0]]
private def reflectionTerm (c ρ z:ℂ):=
 starRingEnd ℂ (ρ - c)/((15/8:ℂ)^2-starRingEnd ℂ (ρ - c)*(z-c))
private lemma norm_reflectionTerm {c ρ z:ℂ} (hρ : ρ∈closedBall c (11/6))
 (hz:z∈closedBall c (7/4)):‖reflectionTerm c ρ z‖ ≤ 8:=by
 rw [mem_closedBall,dist_eq_norm] at hρ hz
 have hm:=mul_le_mul hρ hz (norm_nonneg _) (by norm_num)
 have h:=norm_sub_norm_le ((15/8:ℂ)^2) (starRingEnd ℂ (ρ - c)*(z-c))
 rw [norm_pow,norm_mul,Complex.norm_conj] at h
 norm_num only [Complex.norm_div,Complex.norm_ofNat,Nat.cast_ofNat] at h
 unfold reflectionTerm
 rw [norm_div,Complex.norm_conj,div_le_iff₀ (by linarith)]
 linarith
private lemma factor_deriv {c ρ z:ℂ} (hρ : ρ∈closedBall c (11/6))
 (hz:z∈closedBall c (7/4)) (hn:z≠ρ) :
 HasDerivAt (blaschkeFactor c (15/8) ρ)
  (blaschkeFactor c (15/8) ρ z*(1/(z - ρ)+reflectionTerm c ρ z)) z:=by
 rw [mem_closedBall,dist_eq_norm] at hρ hz
 have hden:=blaschkeFactor_denom_ne_zero (R:=15/8) (by norm_num)
  (lt_of_le_of_lt hρ (by norm_num)) (hz.trans (by norm_num))
 push_cast at hden
 have h:=((((hasDerivAt_id z).sub_const ρ).const_mul (15/8:ℂ)).div
  ((((hasDerivAt_id z).sub_const c).const_mul (starRingEnd ℂ (ρ - c))).const_sub ((15/8:ℂ)^2))
  hden)
 unfold blaschkeFactor
 push_cast
 apply h.congr_deriv
 let D:=(15/8:ℂ)^2-starRingEnd ℂ (ρ - c)*(z-c)
 let u:=z - ρ
 let v:=starRingEnd ℂ (ρ - c)
 change (15/8*1*D-15/8*u * -(v*1))/D^2=(15/8*u/D)*(1/u+v/D)
 have hD:D≠0:=hden
 have hu:u≠0:=sub_ne_zero.mpr hn
 field_simp [hD,hu]
 ring
private lemma sum_reflections_bound {c z:ℂ} (Z:List ℂ)
 (hZ:∀ ρ∈Z,ρ∈closedBall c (11/6)) (hz:z∈closedBall c (7/4)) :
 ‖(Z.map (fun ρ => reflectionTerm c ρ z)).sum‖ ≤ 8*Z.length:=by
 induction Z with
 | nil=>simp
 | cons a Z ih =>
  simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
  have h:=ih (fun ρ hρ => hZ _ (List.mem_cons_of_mem _ hρ))
  linarith [norm_add_le (reflectionTerm c a z) ((Z.map (fun ρ => reflectionTerm c ρ z)).sum),
   norm_reflectionTerm (hZ _ (List.mem_cons_self ..)) hz]
theorem local_poles {f:ℂ → ℂ} {c:ℂ} {A:ℝ} (hA:1 ≤ A)
 (hf:AnalyticOnNhd ℂ f (closedBall c (15/8))) (hc:f c≠0)
 (hmax:∀ w∈sphere c (15/8),‖f w‖ ≤ A*‖f c‖) :
 ∃ Z:List ℂ,
  (∀ ρ∈Z,ρ∈closedBall c (11/6)∧f ρ = 0) ∧
  (∀ ρ∈closedBall c (11/6),f ρ = 0 → ρ∈Z) ∧
  (Z.length:ℝ) ≤ Real.log A/Real.log (45/44) ∧
  ∀ z∈closedBall c (7/4),f z≠0 →
   ‖deriv f z/f z-(Z.map (fun ρ => 1/(z - ρ))).sum‖ ≤
    (5000+8/Real.log (45/44))*Real.log A:=by
 obtain ⟨Z,h,hZ,hZ_mem,hhol,hnz,hfac,hbound⟩:=exists_blaschke_factorization
  (r:=11/6) (by norm_num) (by norm_num) hf hc hmax
 let P:=fun w=>(Z.map (fun ρ => blaschkeFactor c (15/8) ρ w)).prod
 have hcen:f c=h c*P c:=hfac _ (mem_closedBall_self (by norm_num))
 have hncen:=congrArg norm hcen
 rw [norm_mul] at hncen
 have hZr:=fun ρ hρ => (hZ ρ hρ).1
 have hP:=norm_center_prod Z hZr
 change ‖P c‖ ≤ _ at hP
 have hP1:(44/45:ℝ)^Z.length ≤ 1:=pow_le_one₀ (by norm_num) (by norm_num)
 have hch:‖f c‖ ≤ ‖h c‖:=by
  rw [hncen];exact mul_le_of_le_one_right (norm_nonneg _) (hP.trans hP1)
 have hA':=hbound c (mem_closedBall_self (by norm_num))
 have hunit:1 ≤ A*(44/45:ℝ)^Z.length:=by
  apply le_of_mul_le_mul_left (a:=‖f c‖) _ (norm_pos_iff.mpr hc)
  rw [mul_one]
  calc
   ‖f c‖=‖h c‖*‖P c‖:=hncen
   _ ≤ (A*‖f c‖)*(44/45:ℝ)^Z.length:=
    mul_le_mul hA' hP (norm_nonneg _) (by positivity)
   _ = _:=by ring
 have hlog:=Real.log_le_log zero_lt_one hunit
 rw [Real.log_one,Real.log_mul (by linarith) (by positivity),Real.log_pow,
  show Real.log (44/45)=-Real.log (45/44) by
   rw [← Real.log_inv];congr 1;norm_num] at hlog
 have hlength:(Z.length:ℝ) ≤ Real.log A/Real.log (45/44):=by
  rw [le_div_iff₀ (Real.log_pos (by norm_num))];linarith
 refine ⟨Z,fun ρ hρ => ⟨hZr _ hρ,(hZ _ hρ).2.2⟩,hZ_mem,hlength,?_⟩
 intro z hz hfz
 have hsmall:ball c (11/6)⊆closedBall c (15/8):=
  ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
 have hzbig:z∈ball c (15/8):=
  closedBall_subset_ball (by norm_num:(7/4:ℝ) < 15/8) hz
 have hhz:=hnz z (closedBall_subset_closedBall (by norm_num) hz)
 have hhd:=(hhol _ (ball_subset_closedBall hzbig)).differentiableAt
 have hb:=deriv_zero_free_factor (hhol.differentiableOn.mono hsmall)
  (fun w hw=>hnz w (ball_subset_closedBall hw))
  (fun w hw=>(hbound w (hsmall hw)).trans (mul_le_mul_of_nonneg_left hch (by linarith))) hz
 let B:=fun ρ => blaschkeFactor c (15/8) ρ
 let d:=fun ρ => 1/(z - ρ)+reflectionTerm c ρ z
 have hzp (ρ : ℂ) (hρ : ρ∈Z):z≠ρ:=fun he=>hfz (he▸(hZ _ hρ).2.2)
 have hden (ρ : ℂ) (hρ : ρ∈Z):B ρ z≠0:=by
  have hr:‖ρ - c‖ ≤ 11/6:=by simpa [mem_closedBall,dist_eq_norm] using hZr _ hρ
  have hzB:‖z-c‖ ≤ 15/8:=by simpa [dist_eq_norm] using (mem_ball.mp hzbig).le
  have hd:=blaschkeFactor_denom_ne_zero (R:=15/8) (by norm_num)
   (lt_of_le_of_lt hr (by norm_num)) hzB
  exact div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (hzp _ hρ))) hd
 have hPd:=hasDerivAt_logDeriv_list_prod (L:=Z) (s₀:=z) (F:=B)
  (F':=fun ρ => B ρ z*d ρ) (fun ρ hρ => factor_deriv (hZr _ hρ) hz (hzp _ hρ)) hden
 have heq:(Z.map (fun ρ => B ρ z*d ρ / B ρ z))=Z.map d:=
  List.map_congr_left fun ρ hρ => mul_div_cancel_left₀ _ (hden _ hρ)
 rw [heq] at hPd
 have hev:f =ᶠ[𝓝 z] fun w=>h w*P w:=
  Filter.eventually_of_mem (isOpen_ball.mem_nhds hzbig) fun w hw=>hfac _ (ball_subset_closedBall hw)
 have hd:=(hhd.hasDerivAt.mul hPd).congr_of_eventuallyEq hev
 have hfact:f z=h z*P z:=hev.eq_of_nhds
 have hpnz:P z≠0:=right_ne_zero_of_mul (hfact▸hfz)
 have hsplit:(Z.map d).sum=(Z.map (fun ρ => 1/(z - ρ))).sum +
  (Z.map (fun ρ => reflectionTerm c ρ z)).sum:=by
  simp [d,List.sum_map_add]
 have hrewrite:deriv f z/f z-(Z.map (fun ρ => 1/(z - ρ))).sum =
  deriv h z/h z+(Z.map (fun ρ => reflectionTerm c ρ z)).sum:=by
  rw [hd.deriv,hfact]
  change (deriv h z*P z+h z*(P z*(Z.map d).sum))/_-_=_
  rw [hsplit];field_simp;ring
 rw [hrewrite]
 have hn:=sum_reflections_bound Z hZr hz
 linarith [norm_add_le (deriv h z/h z) ((Z.map (fun ρ => reflectionTerm c ρ z)).sum),
  show 8*(Real.log A/Real.log (45/44))=(8/Real.log (45/44))*Real.log A by ring]
end OMA.MO463137.Local
namespace OMA.MO463137.ZeroFree
open Complex MeasureTheory Set Filter Topology Metric OMA.MO463137.Local
lemma three_four_one (θ : ℝ):0 ≤ 3+4*Real.cos θ + Real.cos (2 * θ):=by
 have h:3+4*Real.cos θ + Real.cos (2 * θ)=2*(1+Real.cos θ)^2:=by
  rw [Real.cos_two_mul];ring
 rw [h];positivity
lemma exists_neg_logDeriv_zeta_le :
 ∃ C:ℝ,0 < C∧∀ σ : ℝ,1 < σ → σ ≤ 2 →
  (-deriv riemannZeta (σ : ℂ)/riemannZeta (σ : ℂ)).re ≤ 1/(σ - 1)+C:=by
 let g₀ : ℂ → ℂ:=Function.update (fun s:ℂ => (s-1)*riemannZeta s) 1 1
 have hg₀_eq (s:ℂ) (hs:s≠1):g₀ s=(s-1)*riemannZeta s:=Function.update_of_ne hs _ _
 have hres:Tendsto (fun s:ℂ => (s-1)*riemannZeta s) (𝓝[≠] 1) (𝓝 1):=riemannZeta_residue_one
 have hg₀_cont1:ContinuousAt g₀ 1:=by
  rw [ContinuousAt,show g₀ 1=1 by simp [g₀],tendsto_iff_norm_sub_tendsto_zero]
  have hres':∀ ε > 0,∀ᶠ s in 𝓝 1,s≠1 → ‖(s-1)*riemannZeta s-1‖ < ε:=by
   intro ε hε
   have:=Metric.tendsto_nhds.mp (tendsto_iff_norm_sub_tendsto_zero.mp hres) ε hε
   rw [eventually_nhdsWithin_iff] at this
   filter_upwards [this] with s hs hne
   simpa [Real.dist_eq,abs_of_nonneg (norm_nonneg _)] using hs hne
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hres' ε hε] with s hs
  by_cases h1:s=1
  · subst h1;simpa [g₀] using hε
  · simpa [hg₀_eq s h1,Real.dist_eq,abs_of_nonneg (norm_nonneg _)] using hs h1
 have hg₀_diff:Differentiable ℂ g₀:=by
  have hdo:DifferentiableOn ℂ g₀ {1}ᶜ:=fun s hs =>
   (((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq
    (by filter_upwards [isOpen_ne.mem_nhds hs] with w hw;exact hg₀_eq w hw)).differentiableWithinAt
  intro s
  by_cases hs:s=1
  · subst hs
    have hsub:DifferentiableOn ℂ g₀ (Metric.ball (1:ℂ) 1 \ {1}):=
     hdo.mono (fun w hw=>hw.2)
    have hda:DifferentiableOn ℂ g₀ (Metric.ball (1:ℂ) 1):=
     (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (Metric.ball_mem_nhds 1 zero_lt_one)).mp
      ⟨hsub,hg₀_cont1⟩
    exact hda.differentiableAt (Metric.ball_mem_nhds 1 zero_lt_one)
  · exact (hdo.differentiableAt (isOpen_ne.mem_nhds hs))
 have hg₀_nz (σ : ℝ) (h1:1 ≤ σ):g₀ (σ : ℂ)≠0:=by
  by_cases he : σ = 1
  · subst he;simp [g₀]
  · rw [hg₀_eq (σ : ℂ) (by intro h;apply he;exact_mod_cast h)]
    exact mul_ne_zero (sub_ne_zero.mpr (by intro h;apply he;exact_mod_cast h))
     (riemannZeta_ne_zero_of_one_le_re (by simp;linarith))
 have hcont_ld:ContinuousOn (fun σ : ℝ => (-deriv g₀ (σ : ℂ)/g₀ (σ : ℂ)).re) (Set.Icc 1 2):=by
  refine Complex.continuous_re.comp_continuousOn (ContinuousOn.div ?_ ?_ (fun x hx=>hg₀_nz x hx.1))
  · exact (((hg₀_diff.contDiff (n:=1)).continuous_deriv le_rfl).neg.comp Complex.continuous_ofReal).continuousOn
  · exact (hg₀_diff.continuous.comp Complex.continuous_ofReal).continuousOn
 obtain ⟨M,hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hcont_ld
 refine ⟨max M 1,by positivity,fun σ hσ1 hσ2 => ?_⟩
 have hne:(σ : ℂ)≠1:=by intro h;have:=congr_arg Complex.re h;simp at this;linarith
 have hev:g₀ =ᶠ[𝓝 (σ : ℂ)] fun s=>(s-1)*riemannZeta s:=by
  filter_upwards [isOpen_ne.mem_nhds hne] with w hw;exact hg₀_eq w hw
 have hdg:deriv g₀ (σ : ℂ)=riemannZeta (σ : ℂ)+((σ : ℂ)-1)*deriv riemannZeta (σ : ℂ):=by
  have hd:=((hasDerivAt_id (σ : ℂ)).sub_const 1).mul (differentiableAt_riemannZeta hne).hasDerivAt
  exact (hd.congr_of_eventuallyEq hev).deriv.trans (by simp [id])
 have hζ_ne:riemannZeta (σ : ℂ)≠0:=riemannZeta_ne_zero_of_one_le_re (by simp;linarith)
 have hsub_ne:(σ : ℂ)-1≠0:=sub_ne_zero.mpr hne
 have hsplit:-deriv riemannZeta (σ : ℂ)/riemannZeta (σ : ℂ) =
  1/((σ : ℂ)-1)+(-deriv g₀ (σ : ℂ)/g₀ (σ : ℂ)):=by
  rw [hdg,hg₀_eq (σ : ℂ) hne]
  field_simp [hζ_ne,hsub_ne];ring
 rw [hsplit,Complex.add_re]
 have hre1:(1/((σ : ℂ)-1)).re=1/(σ - 1):=by
  have:((σ : ℂ)-1)=((σ - 1:ℝ):ℂ):=by push_cast;rfl
  rw [this,show (1:ℂ)/((σ - 1:ℝ):ℂ)=((1/(σ - 1):ℝ):ℂ) by push_cast;rfl,
   Complex.ofReal_re]
 rw [hre1]
 have hbd:=hM σ ⟨hσ1.le,hσ2⟩
 rw [Real.norm_eq_abs] at hbd
 linarith [le_abs_self (-deriv g₀ (σ : ℂ)/g₀ (σ : ℂ)).re,le_max_left M 1]
lemma log_norm_diff_eq_integral {f:ℂ → ℂ} {σ σ₁ t:ℝ} (hle : σ ≤ σ₁)
 (hf:∀ u∈Set.Icc σ σ₁,AnalyticAt ℂ f ((u:ℂ)+(t:ℂ)*I) ∧
  f ((u:ℂ)+(t:ℂ)*I)≠0) :
 Real.log ‖f ((σ₁ : ℂ)+(t:ℂ)*I)‖-Real.log ‖f ((σ : ℂ)+(t:ℂ)*I)‖ =
  ∫ u in σ..σ₁,(deriv f ((u:ℂ)+(t:ℂ)*I)/f ((u:ℂ)+(t:ℂ)*I)).re:=by
 have hderiv (u:ℝ) (hu:u∈Set.uIcc σ σ₁) :
  HasDerivAt (fun x:ℝ => Real.log ‖f ((x:ℂ)+(t:ℂ)*I)‖)
   (deriv f ((u:ℂ)+(t:ℂ)*I)/f ((u:ℂ)+(t:ℂ)*I)).re u:=by
  rw [Set.uIcc_of_le hle] at hu
  obtain ⟨ha,hne⟩:=hf u hu
  have hcomp:HasDerivAt (fun x:ℝ => f ((x:ℂ)+(t:ℂ)*I))
   (deriv f ((u:ℂ)+(t:ℂ)*I)) u:=by
   have hlin:HasDerivAt (fun x:ℝ => (x:ℂ)+(t:ℂ)*I) (1:ℂ) u:=
    (hasDerivAt_id u).ofReal_comp.add_const _
   have h1:HasFDerivAt f (ContinuousLinearMap.smulRight (1:ℂ →L[ℂ] ℂ) (deriv f ((u:ℂ)+(t:ℂ)*I)))
    ((u:ℂ)+(t:ℂ)*I):=ha.differentiableAt.hasDerivAt.hasFDerivAt
   exact ((h1.restrictScalars ℝ).comp_hasDerivAt u hlin).congr_deriv (by simp)
  have hre:HasDerivAt (fun x:ℝ => (f ((x:ℂ)+(t:ℂ)*I)).re)
   (deriv f ((u:ℂ)+(t:ℂ)*I)).re u:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hcomp
  have him:HasDerivAt (fun x:ℝ => (f ((x:ℂ)+(t:ℂ)*I)).im)
   (deriv f ((u:ℂ)+(t:ℂ)*I)).im u:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hcomp
  have hns_pos:0 < Complex.normSq (f ((u:ℂ)+(t:ℂ)*I)):=
   Complex.normSq_pos.mpr hne
  have hns:HasDerivAt (fun x:ℝ => Complex.normSq (f ((x:ℂ)+(t:ℂ)*I)))
   (2*(f ((u:ℂ)+(t:ℂ)*I)).re*(deriv f ((u:ℂ)+(t:ℂ)*I)).re +
    2*(f ((u:ℂ)+(t:ℂ)*I)).im*(deriv f ((u:ℂ)+(t:ℂ)*I)).im) u:=by
   have heq:(fun x:ℝ => Complex.normSq (f ((x:ℂ)+(t:ℂ)*I))) =
    fun x:ℝ => (f ((x:ℂ)+(t:ℂ)*I)).re^2+(f ((x:ℂ)+(t:ℂ)*I)).im^2:=by
    funext x;rw [Complex.normSq_apply];ring
   rw [heq]
   exact ((hre.pow 2).add (him.pow 2)).congr_deriv (by ring)
  have hlog:=(hns.log hns_pos.ne').const_mul (1/2:ℝ)
  have hfun:(fun x:ℝ => Real.log ‖f ((x:ℂ)+(t:ℂ)*I)‖) =
   fun x:ℝ => (1/2:ℝ)*Real.log (Complex.normSq (f ((x:ℂ)+(t:ℂ)*I))):=by
   funext x;rw [Complex.normSq_eq_norm_sq,Real.log_pow];ring
  rw [hfun]
  refine hlog.congr_deriv ?_
  rw [Complex.div_re,Complex.normSq_apply] at *
  have hd_pos:(f ((u:ℂ)+(t:ℂ)*I)).re*(f ((u:ℂ)+(t:ℂ)*I)).re +
   (f ((u:ℂ)+(t:ℂ)*I)).im*(f ((u:ℂ)+(t:ℂ)*I)).im≠0:=by
   exact hns_pos.ne'
  have hns_ne:Complex.normSq (f ((u:ℂ)+(t:ℂ)*I))≠0:=by
   rwa [Complex.normSq_apply]
  field_simp [hd_pos,hns_ne]
 have hcont:ContinuousOn
  (fun u:ℝ => (deriv f ((u:ℂ)+(t:ℂ)*I)/f ((u:ℂ)+(t:ℂ)*I)).re)
  (Set.uIcc σ σ₁):=by
  rw [Set.uIcc_of_le hle]
  intro u hu
  obtain ⟨ha,hne⟩:=hf u hu
  have hlin:ContinuousAt (fun x:ℝ => (x:ℂ)+(t:ℂ)*I) u:=by fun_prop
  have hc:ContinuousAt (fun x:ℝ => (deriv f ((x:ℂ)+(t:ℂ)*I) /
   f ((x:ℂ)+(t:ℂ)*I)).re) u:=by
   have hq:ContinuousAt (fun w:ℂ => deriv f w/f w) ((u:ℂ)+(t:ℂ)*I):=
    ha.deriv.continuousAt.div ha.continuousAt hne
   exact Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (g:=fun w:ℂ => deriv f w/f w) hq hlin)
  exact hc.continuousWithinAt
 exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable).symm
lemma tendsto_mul_neg_logDeriv_of_zero {f:ℂ → ℂ} {β t:ℝ}
 (hf:AnalyticAt ℂ f ((β : ℂ)+(t:ℂ)*I))
 (hnotzero:∃ᶠ w in 𝓝 ((β : ℂ)+(t:ℂ)*I),f w≠0) :
 ∃ m:ℕ,(f ((β : ℂ)+(t:ℂ)*I)=0 → 1 ≤ m) ∧
  Tendsto (fun σ : ℝ => (σ - β)*(-deriv f ((σ : ℂ)+(t:ℂ)*I)/f ((σ : ℂ)+(t:ℂ)*I)).re)
   (𝓝[>] β) (𝓝 (-(m:ℝ))):=by
 let s₀ : ℂ:=(β : ℂ)+(t:ℂ)*I
 have hne_ev:¬ ∀ᶠ w in 𝓝 s₀,f w=0:=fun h=>hnotzero (h.mono fun _ hw=>not_not.mpr hw)
 obtain ⟨m,u,hu_an,hu_ne,heq⟩:=(hf.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hne_ev
 simp only [smul_eq_mul] at heq
 have hm_pos:f s₀ = 0 → 1 ≤ m:=by
  intro h0
  by_contra hm0
  have hm_eq:m=0:=by omega
  subst hm_eq
  have:=heq.self_of_nhds
  simp only [pow_zero,one_mul] at this
  rw [h0] at this
  exact hu_ne this.symm
 refine ⟨m,hm_pos,?_⟩
 have hld_eq:∀ᶠ σ : ℝ in 𝓝[>] β,
  (σ - β)*(-deriv f ((σ : ℂ)+(t:ℂ)*I)/f ((σ : ℂ)+(t:ℂ)*I)).re =
  -(m:ℝ)+(σ - β)*(-deriv u ((σ : ℂ)+(t:ℂ)*I)/u ((σ : ℂ)+(t:ℂ)*I)).re:=by
  have hmap:Tendsto (fun σ : ℝ => (σ : ℂ)+(t:ℂ)*I) (𝓝[>] β) (𝓝 s₀):=by
   have:Continuous (fun σ : ℝ => (σ : ℂ)+(t:ℂ)*I):=by fun_prop
   exact (this.tendsto β).mono_left nhdsWithin_le_nhds
  have h1:=hmap.eventually heq.eventually_nhds
  have h2:=hmap.eventually (hu_an.continuousAt.eventually_ne hu_ne)
  have h3:=hmap.eventually (hu_an.eventually_analyticAt)
  filter_upwards [self_mem_nhdsWithin,h1,h2,h3] with σ hσ hfac hunz huan
  have hsub_ne:((σ : ℂ)+(t:ℂ)*I)-s₀≠0:=by
   intro h;have hre:=congr_arg Complex.re h
   simp only [s₀,Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,Complex.zero_re] at hre
   have : β < σ:=hσ
   linarith
  have hd:HasDerivAt f
   ((m:ℂ)*(((σ : ℂ)+(t:ℂ)*I)-s₀)^(m-1)*u ((σ : ℂ)+(t:ℂ)*I) +
    (((σ : ℂ)+(t:ℂ)*I)-s₀)^m*deriv u ((σ : ℂ)+(t:ℂ)*I))
   ((σ : ℂ)+(t:ℂ)*I):=by
   have hpow:HasDerivAt (fun w:ℂ => (w-s₀)^m)
    ((m:ℂ)*(((σ : ℂ)+(t:ℂ)*I)-s₀)^(m-1)) ((σ : ℂ)+(t:ℂ)*I):=by
    have hsub:HasDerivAt (fun w:ℂ => w-s₀) 1 ((σ : ℂ)+(t:ℂ)*I):=
     (hasDerivAt_id ((σ : ℂ)+(t:ℂ)*I)).sub_const s₀
    exact ((hsub.pow m).congr_deriv (by ring))
   exact (hpow.mul huan.differentiableAt.hasDerivAt).congr_of_eventuallyEq hfac
  have hf_val:=hfac.self_of_nhds
  have hdiv:-deriv f ((σ : ℂ)+(t:ℂ)*I)/f ((σ : ℂ)+(t:ℂ)*I) =
   -(m:ℂ)/(((σ : ℂ)+(t:ℂ)*I)-s₀) +
   (-deriv u ((σ : ℂ)+(t:ℂ)*I)/u ((σ : ℂ)+(t:ℂ)*I)):=by
   rw [hd.deriv,hf_val]
   have hs0_eq:((σ : ℂ)+(t:ℂ)*I)-((β : ℂ)+(t:ℂ)*I)=((σ : ℂ)+(t:ℂ)*I)-s₀:=rfl
   rw [hs0_eq]
   cases m with
   | zero=>simp
   | succ k =>
    simp only [Nat.add_sub_cancel,pow_succ]
    have hpk:(((σ : ℂ)+(t:ℂ)*I)-s₀)^k≠0:=pow_ne_zero k hsub_ne
    field_simp [hpk,hsub_ne,hunz];ring
  rw [hdiv,Complex.add_re]
  have hre1:(-(m:ℂ)/(((σ : ℂ)+(t:ℂ)*I)-s₀)).re=-(m:ℝ)/(σ - β):=by
   have:(((σ : ℂ)+(t:ℂ)*I)-s₀)=((σ - β : ℝ):ℂ):=by simp [s₀]
   rw [this,show -(m:ℂ)/((σ - β : ℝ):ℂ)=((-(m:ℝ)/(σ - β):ℝ):ℂ) by push_cast;rfl,
    Complex.ofReal_re]
  rw [hre1]
  have hσβ_ne : σ - β≠0:=by have : β < σ:=hσ;linarith
  field_simp [hσβ_ne]
 have hlim_rem:Tendsto (fun σ : ℝ => (σ - β) *
  (-deriv u ((σ : ℂ)+(t:ℂ)*I)/u ((σ : ℂ)+(t:ℂ)*I)).re) (𝓝[>] β) (𝓝 0):=by
  have hsub:Tendsto (fun σ : ℝ => σ - β) (𝓝[>] β) (𝓝 0):=by
   have:Continuous (fun σ : ℝ => σ - β):=by fun_prop
   simpa using (this.tendsto β).mono_left nhdsWithin_le_nhds
  have hld_cont:Tendsto (fun σ : ℝ =>
   (-deriv u ((σ : ℂ)+(t:ℂ)*I)/u ((σ : ℂ)+(t:ℂ)*I)).re)
   (𝓝[>] β) (𝓝 (-deriv u s₀ / u s₀).re):=by
   have hlin:Continuous (fun σ : ℝ => (σ : ℂ)+(t:ℂ)*I):=by fun_prop
   have hc:ContinuousAt (fun w:ℂ => (-deriv u w/u w).re) s₀:=
    Complex.continuous_re.continuousAt.comp
     (hu_an.deriv.continuousAt.neg.div hu_an.continuousAt hu_ne)
   have hlin_at:ContinuousAt (fun σ : ℝ => (σ : ℂ)+(t:ℂ)*I) β:=hlin.continuousAt
   have hcomp:ContinuousAt (fun σ : ℝ => (-deriv u ((σ : ℂ)+(t:ℂ)*I)/u ((σ : ℂ)+(t:ℂ)*I)).re) β:=
    ContinuousAt.comp (f:=fun σ : ℝ => (σ : ℂ)+(t:ℂ)*I) (g:=fun w:ℂ => (-deriv u w/u w).re) hc hlin_at
   exact hcomp.tendsto.mono_left nhdsWithin_le_nhds
  simpa using hsub.mul hld_cont
 simpa using (tendsto_const_nhds.add hlim_rem).congr' (hld_eq.mono fun _ h=>h.symm)
private lemma real_kernel_cmp {x y z K:ℝ} (hx:0 < x) (hxy:x ≤ y) (hyK:y ≤ K*x) (hK:1 ≤ K) :
 x/(x*x+z*z) ≤ K^2*(y/(y*y+z*z)):=by
 have hd1:0 < x*x+z*z:=by nlinarith [sq_nonneg z]
 have hd2:0 < y*y+z*z:=by nlinarith [sq_nonneg z]
 have hstep:y*y+z*z ≤ K^2*(x*x+z*z):=by
  have h1:y*y ≤ (K*x)*(K*x):=mul_le_mul hyK hyK (by linarith) (by nlinarith)
  have h2:z*z ≤ K^2*(z*z):=le_mul_of_one_le_left (mul_self_nonneg z) (by nlinarith)
  linarith
 rw [mul_div_assoc',div_le_div_iff₀ hd1 hd2]
 calc x*(y*y+z*z)
     ≤ x*(K^2*(x*x+z*z)):=mul_le_mul_of_nonneg_left hstep hx.le
   _ = K^2*x*(x*x+z*z):=by ring
   _ ≤ K^2*y*(x*x+z*z):=
       mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy (sq_nonneg K)) hd1.le
private lemma inv_bound_step {Φ : ℂ → ℂ} {c₀ C_inv C_ζ M_p:ℝ}
 (hc₀_pos:0 < c₀) (hc₀_le16:c₀ ≤ 1/16)
 (hCinv_pos:0 < C_inv) (hCζ_pos:0 < C_ζ) (hMp_nn:0 ≤ M_p)
 (hopen_dom:IsOpen {s:ℂ | 1/2 < s.re∧s≠1})
 (hdiff:DifferentiableOn ℂ Φ {s:ℂ | 1/2 < s.re∧s≠1})
 (han:AnalyticOnNhd ℂ Φ {s:ℂ | 1/2 < s.re∧s≠1})
 (hCinv:∀ s:ℂ,1 < s.re → s.re ≤ 3 → ‖1 / Φ s‖ ≤ C_inv/(s.re-1)^3)
 (hld_ne:∀ s:ℂ,1 < s.re → Φ s≠0)
 (hld_norm_le:∀ σ t:ℝ,1 < σ → σ ≤ 2 →
  ‖deriv Φ ((σ : ℂ)+(t:ℂ)*I) / Φ ((σ : ℂ)+(t:ℂ)*I)‖ ≤ 3*C_ζ + 3/(σ - 1))
 (hlocal:∀ t:ℝ,3 ≤ |t| → ∃ Z:List ℂ,
  (∀ ρ∈Z,ρ∈Metric.closedBall ((5/2:ℂ)+(t:ℂ)*I) 2∧Φ ρ = 0) ∧
  (∀ w∈Metric.closedBall ((5/2:ℂ)+(t:ℂ)*I) (7/4),Φ w≠0 →
   ‖deriv Φ w / Φ w-(Z.map fun ρ => 1/(w - ρ)).sum‖ ≤ M_p*Real.log (|t| + 2)))
 (hzf:∀ s:ℂ,1-c₀ / Real.log (|s.im| + 2) ≤ s.re → s≠1 → Φ s≠0) :
 ∃ C_final:ℝ,0 < C_final ∧
  ∀ s:ℂ,1-c₀ / (8*Real.log (|s.im| + 2)) ≤ s.re → s.re ≤ 2 → ‖s-1‖ ≥ 1/2 →
   ‖1 / Φ s‖ ≤ C_final*(Real.log (|s.im| + 2))^3:=by
 have hlog2_pos:0 < Real.log 2:=Real.log_pos (by norm_num)
 let K_cmp:ℝ:=1+16/(3*c₀)
 let C_hi:ℝ:=Real.exp ((K_cmp^2*(3+3*C_ζ + M_p)+M_p)*2)*C_inv
 let K_box:Set ℂ:=(Set.Icc (1-c₀ / (8*Real.log 2)) 2 ×ℂ Set.Icc (-3) 3)∩{w | 1/2 ≤ ‖w-1‖}
 have hKb_comp:IsCompact K_box:=
  (isCompact_Icc.reProdIm isCompact_Icc).of_isClosed_subset
   ((isCompact_Icc.reProdIm isCompact_Icc).isClosed.inter
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
   Set.inter_subset_left
 have hKb_nz:∀ w∈K_box,Φ w≠0:=by
  rintro w ⟨⟨⟨hre1,_⟩,himw⟩,hn⟩
  have hne:w≠1:=fun h=>by subst h;simp at hn;norm_num at hn
  refine hzf w ?_ hne
  have hL_ge:Real.log 2 ≤ Real.log (|w.im| + 2):=Real.log_le_log (by norm_num) (by linarith [abs_nonneg w.im])
  have hlog5:Real.log (|w.im| + 2) ≤ 8*Real.log 2:=by
   have hw3 : |w.im| ≤ 3:=abs_le.mpr himw
   calc Real.log (|w.im| + 2) ≤ Real.log 5:=Real.log_le_log (by linarith [abs_nonneg w.im]) (by linarith)
     _ ≤ Real.log ((2:ℝ)^(8:ℕ)):=Real.log_le_log (by norm_num) (by norm_num)
     _ = 8*Real.log 2:=by rw [Real.log_pow];ring
  have:c₀ / Real.log (|w.im| + 2) ≥ c₀ / (8*Real.log 2):=
   div_le_div_of_nonneg_left hc₀_pos.le (Real.log_pos (by linarith [abs_nonneg w.im])) hlog5
  linarith
 have hinv_contK:ContinuousOn (fun w:ℂ => ‖1 / Φ w‖) K_box:=fun w hw=>by
  have h1:ContinuousWithinAt Φ K_box w:=(hdiff.differentiableAt (hopen_dom.mem_nhds ⟨by
   have hL:1/2 ≤ Real.log 2:=by linarith [Real.log_two_gt_d9]
   have hden:(0:ℝ) < 8*Real.log 2:=by linarith
   have:c₀ / (8*Real.log 2) ≤ 1/64:=by
    rw [div_le_div_iff₀ hden (by norm_num)];linarith [hc₀_le16]
   have hw_re:=hw.1.1.1
   have h12:1/2 < w.re:=by linarith
   exact h12,fun h=>by
    have h2:1/2 ≤ ‖w-1‖:=hw.2
    rw [h] at h2;simp at h2;norm_num at h2⟩)).continuousAt.continuousWithinAt
  have h2:ContinuousWithinAt (fun u:ℂ => 1 / Φ u) K_box w:=
   continuousWithinAt_const.div h1 (hKb_nz w hw)
  exact continuous_norm.continuousAt.comp_continuousWithinAt h2
 obtain ⟨M_box,hM_box⟩:=hKb_comp.exists_bound_of_continuousOn hinv_contK
 have hM_box_le:∀ w∈K_box,‖1 / Φ w‖ ≤ M_box:=fun w hw=>by
  have h:=hM_box w hw
  rwa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at h
 let C_final:ℝ:=max (max C_inv C_hi) (max 1 M_box/(Real.log 2)^3)
 have hCfinal_pos:0 < C_final:=
  lt_of_lt_of_le hCinv_pos ((le_max_left _ _).trans (le_max_left _ _))
 have hCfinal_inv:C_inv ≤ C_final:=(le_max_left _ _).trans (le_max_left _ _)
 have hCfinal_hi:C_hi ≤ C_final:=(le_max_right _ _).trans (le_max_left _ _)
 have hCfinal_box:max 1 M_box/(Real.log 2)^3 ≤ C_final:=le_max_right _ _
 have hinv_box_aux:∀ (s:ℂ),1-c₀ / (8*Real.log (|s.im| + 2)) ≤ s.re →
  s.re ≤ 2 → |s.im| ≤ 3 → ‖s-1‖ ≥ 1/2 → ‖1 / Φ s‖ ≤ C_final*(Real.log (|s.im| + 2))^3:=by
  intro s hs_re hs_le2 ht3 hs_n
  have hL_ge:Real.log 2 ≤ Real.log (|s.im| + 2):=
   Real.log_le_log (by norm_num:(0:ℝ) < 2) (by linarith [abs_nonneg s.im])
  have hdiv:c₀ / (8*Real.log (|s.im| + 2)) ≤ c₀ / (8*Real.log 2):=
   div_le_div_of_nonneg_left hc₀_pos.le (mul_pos (by norm_num:(0:ℝ) < 8) hlog2_pos)
    (mul_le_mul_of_nonneg_left hL_ge (by norm_num:(0:ℝ) ≤ 8))
  have hs_in:s∈K_box:=⟨⟨⟨(sub_le_sub_left hdiv 1).trans hs_re,hs_le2⟩,abs_le.mp ht3⟩,hs_n⟩
  have hb:‖1 / Φ s‖ ≤ max 1 M_box:=(hM_box_le s hs_in).trans (le_max_right _ _)
  have heq:max 1 M_box=(max 1 M_box/(Real.log 2)^3)*(Real.log 2)^3:=
   (div_mul_cancel₀ _ (pow_ne_zero 3 hlog2_pos.ne')).symm
  exact (hb.trans_eq heq).trans
   (mul_le_mul hCfinal_box (pow_le_pow_left₀ hlog2_pos.le hL_ge 3) (pow_nonneg hlog2_pos.le 3) hCfinal_pos.le)
 refine ⟨C_final,hCfinal_pos,fun s hs_re hs_le2 hs_n => ?_⟩
 set L:=Real.log (|s.im| + 2)
 have hL_ge:Real.log 2 ≤ L:=Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
 have hL_pos:0 < L:=lt_of_lt_of_le hlog2_pos hL_ge
 let σ₁ : ℝ:=1+1/L
 by_cases hhi : σ₁ ≤ s.re
 · have hsub:1/L ≤ s.re-1:=by dsimp [σ₁] at hhi;linarith [hhi]
   have h1L_pos:0 < 1/L:=div_pos one_pos hL_pos
   have hCinv_s:=hCinv s (by linarith [h1L_pos,hsub]) (by linarith [hs_le2])
   have hstep1:C_inv/(s.re-1)^3 ≤ C_inv/(1/L)^3:=
    div_le_div_of_nonneg_left hCinv_pos.le (pow_pos h1L_pos 3)
     (pow_le_pow_left₀ h1L_pos.le hsub 3)
   have hstep2:C_inv/(1/L)^3=C_inv*L^3:=by field_simp [hL_pos.ne']
   exact (hCinv_s.trans hstep1).trans (hstep2.trans_le
    (mul_le_mul_of_nonneg_right hCfinal_inv (pow_nonneg hL_pos.le 3)))
 · push Not at hhi
   by_cases ht3 : |s.im| ≤ 3
   · exact hinv_box_aux s hs_re hs_le2 ht3 hs_n
   · push Not at ht3
     obtain ⟨Z,hZ,hbd⟩:=hlocal s.im ht3.le
     have hρ_re (ρ : ℂ) (hρ : ρ∈Z) : ρ.re < 1-c₀ / (2*L):=by
      have hmem:=(hZ ρ hρ).1
      have h0:=(hZ ρ hρ).2
      have hne1 : ρ≠1:=by
       intro h;subst h;rw [mem_closedBall,dist_eq_norm] at hmem
       have:=(Complex.abs_im_le_norm _).trans hmem
       simp at this;linarith
      by_contra hge;push Not at hge
      have hlog_ρ : Real.log (|ρ.im| + 2) ≤ 2*L:=by
       rw [mem_closedBall,dist_eq_norm] at hmem
       have him:=(Complex.abs_im_le_norm _).trans hmem
       have h52:((5/2:ℂ)).im=0:=by norm_num
       simp only [Complex.sub_im,Complex.add_im,h52,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
        mul_zero,mul_one,zero_add,add_zero] at him
       have hρim : |ρ.im| ≤ |s.im| + 2:=by
        have htri:=abs_add_le (ρ.im-s.im) s.im
        rw [sub_add_cancel] at htri;linarith
       have hsq : |ρ.im| + 2 ≤ (|s.im| + 2)^2:=by nlinarith [abs_nonneg s.im]
       calc Real.log (|ρ.im| + 2) ≤ Real.log ((|s.im| + 2)^2):=
             Real.log_le_log (by linarith [abs_nonneg ρ.im]) hsq
         _ = 2*L:=by rw [Real.log_pow];ring
      have hlog_ρ_pos:0 < Real.log (|ρ.im| + 2):=
       Real.log_pos (by linarith [abs_nonneg ρ.im])
      have hre_ge:1-c₀ / Real.log (|ρ.im| + 2) ≤ ρ.re:=by
       have:c₀ / (2*L) ≤ c₀ / Real.log (|ρ.im| + 2):=
        div_le_div_of_nonneg_left hc₀_pos.le hlog_ρ_pos hlog_ρ
       linarith
      exact hzf ρ hre_ge hne1 h0
     have hcmp_pt (u:ℝ) (hu1:s.re ≤ u) (hu2:u ≤ σ₁) :
      (deriv Φ ((u:ℂ)+(s.im:ℂ)*I) / Φ ((u:ℂ)+(s.im:ℂ)*I)).re ≤
      (K_cmp^2*(3+3*C_ζ + M_p)+M_p)*L:=by
      have hne_u : Φ ((u:ℂ)+(s.im:ℂ)*I)≠0:=by
       refine hzf _ ?_ (fun h=>by
        have:=congr_arg Complex.im h;simp at this;rw [this,abs_zero] at ht3;norm_num at ht3)
       rw [show ((u:ℂ)+(s.im:ℂ)*I).re=u by simp,
        show ((u:ℂ)+(s.im:ℂ)*I).im=s.im by simp]
       have:c₀ / (8*L) ≤ c₀ / L:=div_le_div_of_nonneg_left hc₀_pos.le hL_pos (by linarith)
       exact (sub_le_sub_left this 1).trans (hs_re.trans hu1)
      have hσ₁_le2 : σ₁ ≤ 2:=by
       have h1L:1 ≤ L:=by
        have h2:=Real.log_two_gt_d9
        have h4:2*Real.log 2 ≤ Real.log (|s.im| + 2):=by
         rw [show (2:ℝ)*Real.log 2=Real.log ((2:ℝ)^(2:ℕ)) by rw [Real.log_pow];norm_num]
         exact Real.log_le_log (by norm_num) (by linarith)
        linarith
       have:1/L ≤ 1:=div_le_one_of_le₀ h1L hL_pos.le
       dsimp [σ₁];linarith
      have hu_in:((u:ℂ)+(s.im:ℂ)*I)∈Metric.closedBall ((5/2:ℂ)+(s.im:ℂ)*I) (7/4):=by
       rw [mem_closedBall,dist_eq_norm]
       have:((u:ℂ)+(s.im:ℂ)*I)-((5/2:ℂ)+(s.im:ℂ)*I)=((u-5/2:ℝ):ℂ):=by
        push_cast;ring
       rw [this,Complex.norm_real,Real.norm_eq_abs,abs_le]
       have hc8:c₀ / (8*L) ≤ 1/64:=by
        have hL12:1/2 ≤ L:=by linarith [Real.log_two_gt_d9]
        have hden:0 < 8*L:=by linarith
        rw [div_le_div_iff₀ hden (by norm_num)];nlinarith [hc₀_le16]
       constructor <;> linarith
      have hσ1_in:((σ₁ : ℂ)+(s.im:ℂ)*I)∈Metric.closedBall ((5/2:ℂ)+(s.im:ℂ)*I) (7/4):=by
       rw [mem_closedBall,dist_eq_norm]
       have:((σ₁ : ℂ)+(s.im:ℂ)*I)-((5/2:ℂ)+(s.im:ℂ)*I)=((σ₁ - 5/2:ℝ):ℂ):=by
        push_cast;ring
       rw [this,Complex.norm_real,Real.norm_eq_abs,abs_le]
       have hσ1_gt:1 < σ₁:=by dsimp [σ₁];linarith [div_pos (one_pos (α:=ℝ)) hL_pos]
       constructor <;> linarith
      have hne_σ1:=hld_ne ((σ₁ : ℂ)+(s.im:ℂ)*I) (by simp [σ₁];positivity)
      have hbu:=(abs_le.mp ((Complex.abs_re_le_norm _).trans (hbd _ hu_in hne_u))).2
      have hb1:=(abs_le.mp ((Complex.abs_re_le_norm _).trans (hbd _ hσ1_in hne_σ1))).1
      rw [Complex.sub_re] at hbu hb1
      have hlist_cmp:∀ W:List ℂ,(∀ ρ∈W,ρ.re < 1-c₀ / (2*L)) →
       ((W.map (fun ρ => 1/(((u:ℂ)+(s.im:ℂ)*I) - ρ))).sum).re ≤
       K_cmp^2*((W.map (fun ρ => 1/(((σ₁ : ℂ)+(s.im:ℂ)*I) - ρ))).sum).re:=by
       intro W
       induction W with
       | nil=>intro _;simp
       | cons ρ W ih =>
        intro hW
        simp only [List.map_cons,List.sum_cons,Complex.add_re]
        have hρb:=hW ρ (List.mem_cons_self ..)
        have hdu:3*c₀ / (8*L) ≤ u - ρ.re:=by
         have:c₀ / (2*L)-c₀ / (8*L)=3*c₀ / (8*L):=by ring
         linarith
        have hdu_pos:0 < u - ρ.re:=lt_of_lt_of_le (by positivity) hdu
        have hdv_le : σ₁ - ρ.re ≤ K_cmp*(u - ρ.re):=by
         have hdiff_uv : σ₁ - u ≤ 2/L:=by
          have hc8:c₀ / (8*L) ≤ 1/L:=
           (div_le_div_iff₀ (by positivity) hL_pos).mpr (by nlinarith)
          have hsr:=hs_re
          have h2L:(1/L:ℝ)+1/L=2/L:=by ring
          dsimp [σ₁];linarith
         calc σ₁ - ρ.re=(u - ρ.re)+(σ₁ - u):=by ring
           _ ≤ (u - ρ.re)+2/L:=by linarith
           _ ≤ (u - ρ.re)+(16/(3*c₀))*(u - ρ.re):=by
               gcongr
               have:(16/(3*c₀))*(3*c₀ / (8*L))=2/L:=by
                 field_simp [hc₀_pos.ne',hL_pos.ne'];ring
               rw [← this];exact mul_le_mul_of_nonneg_left hdu (by positivity)
           _ = K_cmp*(u - ρ.re):=by dsimp [K_cmp];ring
        have hpt:(1/(((u:ℂ)+(s.im:ℂ)*I) - ρ)).re ≤
         K_cmp^2*(1/(((σ₁ : ℂ)+(s.im:ℂ)*I) - ρ)).re:=by
         have hre1:(1/(((u:ℂ)+(s.im:ℂ)*I) - ρ)).re =
          (u - ρ.re)/((u - ρ.re)*(u - ρ.re)+(s.im - ρ.im)*(s.im - ρ.im)):=by
          rw [Complex.div_re];simp [Complex.normSq_apply]
         have hre2:(1/(((σ₁ : ℂ)+(s.im:ℂ)*I) - ρ)).re =
          (σ₁ - ρ.re)/((σ₁ - ρ.re)*(σ₁ - ρ.re)+(s.im - ρ.im)*(s.im - ρ.im)):=by
          rw [Complex.div_re];simp [Complex.normSq_apply]
         rw [hre1,hre2]
         have hK1:1 ≤ K_cmp:=by dsimp [K_cmp];linarith [show 0 < 16/(3*c₀) by positivity]
         exact real_kernel_cmp hdu_pos (by linarith) hdv_le hK1
        linarith [ih fun q hq=>hW q (List.mem_cons_of_mem ρ hq)]
      have hsum_cmp:=hlist_cmp Z hρ_re
      have hld_σ1:(deriv Φ ((σ₁ : ℂ)+(s.im:ℂ)*I) / Φ ((σ₁ : ℂ)+(s.im:ℂ)*I)).re ≤
       (3+3*C_ζ)*L:=by
       have h1:=(abs_le.mp ((Complex.abs_re_le_norm _).trans
        (hld_norm_le σ₁ s.im (by dsimp [σ₁];linarith [div_pos one_pos hL_pos]) hσ₁_le2))).2
       have hL1:1 ≤ L:=by
        rw [show (1:ℝ)=Real.log (Real.exp 1) by rw [Real.log_exp]]
        exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
       have hinv:1/(σ₁ - 1)=L:=by dsimp [σ₁];ring_nf;field_simp [hL_pos.ne']
       rw [show 3/(σ₁ - 1)=3*(1/(σ₁ - 1)) by ring,hinv] at h1
       nlinarith
      have hKsq_ge:1 ≤ K_cmp^2:=by
       have:1 ≤ K_cmp:=by dsimp [K_cmp];linarith [show 0 < 16/(3*c₀) by positivity]
       nlinarith
      nlinarith
     have hlog_diff:=log_norm_diff_eq_integral (f:=Φ) (σ:=s.re) (σ₁:=σ₁) (t:=s.im) hhi.le
      (fun u hu=>by
       have hre_u:1/2 < u:=by
        have:c₀ / (8*L) ≤ 1/64:=by
         have:1/2 ≤ L:=by linarith [Real.log_two_gt_d9]
         rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
        linarith [hu.1]
       have hne_u:((u:ℂ)+(s.im:ℂ)*I)≠1:=fun h=>by
        have:=congr_arg Complex.im h;simp at this;rw [this,abs_zero] at ht3;norm_num at ht3
       refine ⟨han _ ⟨by simp;linarith,hne_u⟩,?_⟩
       refine hzf _ ?_ hne_u
       rw [show ((u:ℂ)+(s.im:ℂ)*I).re=u by simp,
        show ((u:ℂ)+(s.im:ℂ)*I).im=s.im by simp]
       have:c₀ / (8*L) ≤ c₀ / L:=div_le_div_of_nonneg_left hc₀_pos.le hL_pos (by linarith)
       exact (sub_le_sub_left this 1).trans (hs_re.trans hu.1))
     have hlog_bd:Real.log ‖Φ ((σ₁ : ℂ)+(s.im:ℂ)*I)‖-Real.log ‖Φ s‖ ≤
      (K_cmp^2*(3+3*C_ζ + M_p)+M_p)*2:=by
      have hs_eq:((s.re:ℂ)+(s.im:ℂ)*I)=s:=Complex.ext (by simp) (by simp)
      rw [hs_eq] at hlog_diff
      rw [hlog_diff]
      have hlen : σ₁ - s.re ≤ 2/L:=by
       have:c₀ / (8*L) ≤ 1/L:=by
        rw [div_le_div_iff₀ (by linarith) hL_pos];nlinarith
       dsimp [σ₁];rw [show (2:ℝ)/L=1/L+1/L by ring];linarith
      calc ∫ u in s.re..σ₁,(deriv Φ ((u:ℂ)+(s.im:ℂ)*I) / Φ ((u:ℂ)+(s.im:ℂ)*I)).re
          ≤ ∫ _u in s.re..σ₁,(K_cmp^2*(3+3*C_ζ + M_p)+M_p)*L:=by
            apply intervalIntegral.integral_mono_on hhi.le
            ·
              have hcont:ContinuousOn
                  (fun u:ℝ => (deriv Φ ((u:ℂ)+(s.im:ℂ)*I) / Φ ((u:ℂ)+(s.im:ℂ)*I)).re)
                  (Set.Icc s.re σ₁):=fun u hu=>by
                have hne_u:((u:ℂ)+(s.im:ℂ)*I)≠1:=fun h=>by
                  have:=congr_arg Complex.im h;simp at this;rw [this,abs_zero] at ht3;norm_num at ht3
                have hre_u:1/2 < u:=by
                  have:c₀ / (8*L) ≤ 1/64:=by
                    have:1/2 ≤ L:=by linarith [Real.log_two_gt_d9]
                    rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
                  linarith [hu.1]
                have hanz:=han _ ⟨by simp;linarith,hne_u⟩
                have hnz : Φ ((u:ℂ)+(s.im:ℂ)*I)≠0:=hzf _ (by
                  simp;linarith [hu.1,div_le_div_of_nonneg_left hc₀_pos.le hL_pos (by linarith:L ≤ 8*L)]) hne_u
                have hlin:ContinuousAt (fun x:ℝ => (x:ℂ)+(s.im:ℂ)*I) u:=by fun_prop
                exact (ContinuousAt.comp (f:=fun x:ℝ => (x:ℂ)+(s.im:ℂ)*I)
                  (g:=fun w:ℂ => (deriv Φ w / Φ w).re)
                  (Complex.continuous_re.continuousAt.comp
                    (hanz.deriv.continuousAt.div hanz.continuousAt hnz)) hlin).continuousWithinAt
              exact hcont.intervalIntegrable_of_Icc hhi.le
            · exact intervalIntegrable_const
            · intro u hu;exact hcmp_pt u hu.1 hu.2
        _ = (σ₁ - s.re)*((K_cmp^2*(3+3*C_ζ + M_p)+M_p)*L):=by simp;ring
        _ ≤ (2/L)*((K_cmp^2*(3+3*C_ζ + M_p)+M_p)*L):=
            mul_le_mul_of_nonneg_right hlen (by positivity)
        _ = (K_cmp^2*(3+3*C_ζ + M_p)+M_p)*2:=by field_simp [hL_pos.ne']
     have hΦs_ne : Φ s≠0:=hzf s (by linarith [div_le_div_of_nonneg_left hc₀_pos.le hL_pos (by linarith:L ≤ 8*L)])
      (fun h=>by subst h;simp at ht3;norm_num at ht3)
     have hΦ1_ne:=hld_ne ((σ₁ : ℂ)+(s.im:ℂ)*I) (by simp [σ₁];positivity)
     have hratio:‖Φ ((σ₁ : ℂ)+(s.im:ℂ)*I)‖/‖Φ s‖ ≤
      Real.exp ((K_cmp^2*(3+3*C_ζ + M_p)+M_p)*2):=by
      rw [← Real.exp_log (div_pos (norm_pos_iff.mpr hΦ1_ne) (norm_pos_iff.mpr hΦs_ne)),
       Real.log_div (norm_pos_iff.mpr hΦ1_ne).ne' (norm_pos_iff.mpr hΦs_ne).ne']
      exact Real.exp_le_exp.mpr hlog_bd
     have hinv_σ1:‖1 / Φ ((σ₁ : ℂ)+(s.im:ℂ)*I)‖ ≤ C_inv*L^3:=by
      have hσ₁_le3:((σ₁ : ℂ)+(s.im:ℂ)*I).re ≤ 3:=by
       have:1/L ≤ 1:=div_le_one_of_le₀ (by
        rw [show (1:ℝ)=Real.log (Real.exp 1) by rw [Real.log_exp]]
        exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])) hL_pos.le
       rw [show ((σ₁ : ℂ)+(s.im:ℂ)*I).re = σ₁ by simp];dsimp [σ₁];linarith
      have h1:=hCinv ((σ₁ : ℂ)+(s.im:ℂ)*I) (by simp [σ₁];positivity) hσ₁_le3
      have hre:((σ₁ : ℂ)+(s.im:ℂ)*I).re-1=1/L:=by simp [σ₁]
      rw [hre] at h1
      exact h1.trans_eq (by field_simp [hL_pos.ne'])
     calc ‖1 / Φ s‖=(‖Φ ((σ₁ : ℂ)+(s.im:ℂ)*I)‖/‖Φ s‖)*‖1 / Φ ((σ₁ : ℂ)+(s.im:ℂ)*I)‖:=by
           simp only [norm_div,norm_one]
           field_simp [(norm_pos_iff.mpr hΦ1_ne).ne',(norm_pos_iff.mpr hΦs_ne).ne']
       _ ≤ Real.exp ((K_cmp^2*(3+3*C_ζ + M_p)+M_p)*2)*(C_inv*L^3):=
           mul_le_mul hratio hinv_σ1 (norm_nonneg _) (Real.exp_pos _).le
       _ = C_hi*L^3:=by dsimp [C_hi];ring
       _ ≤ C_final*L^3:=mul_le_mul_of_nonneg_right
             ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)
theorem zero_free_and_inv_bound {Φ : ℂ → ℂ} {ΛK:ℕ → ℝ}
 (hdiff:DifferentiableOn ℂ Φ {s:ℂ | 1/2 < s.re∧s≠1})
 (hgrow:∃ A₁ : ℝ,0 < A₁∧∀ s:ℂ,3/5 ≤ s.re → ‖s-1‖ ≥ 1/2 →
  ‖Φ s‖ ≤ A₁ * (‖s‖+1)^2)
 (hld:∀ s:ℂ,1 < s.re → Φ s≠0 ∧
  -(deriv Φ s / Φ s)=LSeries (fun n=>(ΛK n:ℂ)) s)
 (hΛ : ∀ n:ℕ,0 ≤ ΛK n∧ΛK n ≤ 3*ArithmeticFunction.vonMangoldt n)
 (hinv:∃ C_inv:ℝ,0 < C_inv∧∀ s:ℂ,1 < s.re → s.re ≤ 3 →
  ‖1 / Φ s‖ ≤ C_inv/(s.re-1)^3)
 (hres:∃ L₀ : ℂ,L₀≠0∧Tendsto (fun s:ℂ => (s-1) * Φ s) (𝓝[≠] 1) (𝓝 L₀)) :
 ∃ c₀ C:ℝ,0 < c₀∧c₀ ≤ 1/16∧0 < C ∧
  (∀ s:ℂ,1-c₀ / Real.log (|s.im| + 2) ≤ s.re → s≠1 → Φ s≠0) ∧
  (∀ s:ℂ,1-c₀ / (8*Real.log (|s.im| + 2)) ≤ s.re → s.re ≤ 2 → ‖s-1‖ ≥ 1/2 →
   ‖1 / Φ s‖ ≤ C*(Real.log (|s.im| + 2))^3):=by
 obtain ⟨A₁,hA₁_pos,hA₁⟩:=hgrow
 obtain ⟨C_inv,hCinv_pos,hCinv⟩:=hinv
 obtain ⟨L₀,hL₀_ne,hL₀⟩:=hres
 obtain ⟨C_ζ,hCζ_pos,hCζ⟩:=exists_neg_logDeriv_zeta_le
 have hopen_dom:IsOpen {s:ℂ | 1/2 < s.re∧s≠1}:=
  (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
 have han:AnalyticOnNhd ℂ Φ {s:ℂ | 1/2 < s.re∧s≠1}:=hdiff.analyticOnNhd hopen_dom
 let Ψ : ℂ → ℂ:=Function.update (fun s=>(s-1) * Φ s) 1 L₀
 have hΨ_eq (s:ℂ) (hs:s≠1) : Ψ s=(s-1) * Φ s:=Function.update_of_ne hs _ _
 have hΨ_cont1:ContinuousAt Ψ 1:=by
  rw [ContinuousAt,show Ψ 1=L₀ by simp [Ψ],tendsto_iff_norm_sub_tendsto_zero]
  have hL₀':∀ ε > 0,∀ᶠ s in 𝓝 1,s≠1 → ‖(s-1) * Φ s-L₀‖ < ε:=by
   intro ε hε
   have:=Metric.tendsto_nhds.mp (tendsto_iff_norm_sub_tendsto_zero.mp hL₀) ε hε
   rw [eventually_nhdsWithin_iff] at this
   filter_upwards [this] with s hs hne
   simpa [Real.dist_eq,abs_of_nonneg (norm_nonneg _)] using hs hne
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hL₀' ε hε] with s hs
  by_cases h1:s=1
  · subst h1;simpa [Ψ] using hε
  · simpa [hΨ_eq s h1,Real.dist_eq,abs_of_nonneg (norm_nonneg _)] using hs h1
 have hΨ_diff:DifferentiableOn ℂ Ψ {s:ℂ | 1/2 < s.re}:=by
  intro s hs
  by_cases h1:s=1
  · subst h1
    have hsub:DifferentiableOn ℂ Ψ (Metric.ball (1:ℂ) (1/4) \ {1}):=fun w hw=>by
     have hw_re:1/2 < w.re:=by
      have:=norm_le_norm_sub_add w (1:ℂ)
      have hball:‖w-1‖ < 1/4:=by simpa [mem_ball,dist_eq_norm] using hw.1
      have:=Complex.abs_re_le_norm (w-1)
      have hre:=(abs_le.mp this).1
      simp only [Complex.sub_re,Complex.one_re] at hre
      linarith
     exact (((differentiableAt_id.sub_const 1).mul
      (hdiff.differentiableAt (hopen_dom.mem_nhds ⟨hw_re,hw.2⟩))).congr_of_eventuallyEq
      (by filter_upwards [isOpen_ne.mem_nhds hw.2] with u hu;exact hΨ_eq u hu)).differentiableWithinAt
    have hda:=(Complex.differentiableOn_compl_singleton_and_continuousAt_iff
     (Metric.ball_mem_nhds (1:ℂ) (by norm_num:(0:ℝ) < 1/4))).mp ⟨hsub,hΨ_cont1⟩
    exact (hda.differentiableAt (Metric.ball_mem_nhds 1 (by norm_num))).differentiableWithinAt
  · exact (((differentiableAt_id.sub_const 1).mul
     (hdiff.differentiableAt (hopen_dom.mem_nhds ⟨hs,h1⟩))).congr_of_eventuallyEq
     (by filter_upwards [isOpen_ne.mem_nhds h1] with u hu;exact hΨ_eq u hu)).differentiableWithinAt
 have hΨ_an:AnalyticOnNhd ℂ Ψ {s:ℂ | 1/2 < s.re}:=
  hΨ_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
 have hld_norm_le (σ t:ℝ) (hσ1:1 < σ) (hσ2 : σ ≤ 2) :
  ‖deriv Φ ((σ : ℂ)+(t:ℂ)*I) / Φ ((σ : ℂ)+(t:ℂ)*I)‖ ≤
   3/(σ - 1)+3*C_ζ:=by
  have hs_re:1 < ((σ : ℂ)+(t:ℂ)*I).re:=by simp;linarith
  have hσ_re:1 < (σ : ℂ).re:=by simp;linarith
  have heq:=(hld ((σ : ℂ)+(t:ℂ)*I) hs_re).2
  have hnorm_neg:‖deriv Φ ((σ : ℂ)+(t:ℂ)*I) / Φ ((σ : ℂ)+(t:ℂ)*I)‖ =
   ‖LSeries (fun n=>(ΛK n:ℂ)) ((σ : ℂ)+(t:ℂ)*I)‖:=by
   rw [← norm_neg,heq]
  rw [hnorm_neg]
  have hsumm_vm:Summable (fun n:ℕ => ‖LSeries.term (fun k=>(ArithmeticFunction.vonMangoldt k:ℂ)) (σ : ℂ) n‖):=
   (ArithmeticFunction.LSeriesSummable_vonMangoldt hσ_re).norm
  have hterm_le (n:ℕ) :
   ‖LSeries.term (fun k=>(ΛK k:ℂ)) ((σ : ℂ)+(t:ℂ)*I) n‖ ≤
   3*‖LSeries.term (fun k=>(ArithmeticFunction.vonMangoldt k:ℂ)) (σ : ℂ) n‖:=by
   by_cases hn:n=0
   · simp [hn,LSeries.term]
   · simp only [LSeries.term_of_ne_zero hn,norm_div,Complex.norm_real,
      Real.norm_of_nonneg (hΛ n).1,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
     have hre_eq:((σ : ℂ)+(t:ℂ)*I).re = σ:=by simp
     rw [hre_eq,Complex.ofReal_re,← mul_div_assoc]
     exact div_le_div_of_nonneg_right (hΛ n).2 (by positivity)
  have h1:=norm_tsum_le_tsum_norm (by
   exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hterm_le (hsumm_vm.mul_left 3))
  have h2:∑' n,‖LSeries.term (fun k=>(ΛK k:ℂ)) ((σ : ℂ)+(t:ℂ)*I) n‖ ≤
   3 * ∑' n,‖LSeries.term (fun k=>(ArithmeticFunction.vonMangoldt k:ℂ)) (σ : ℂ) n‖:=by
   rw [← tsum_mul_left]
   exact (Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hterm_le (hsumm_vm.mul_left 3)).tsum_le_tsum
    hterm_le (hsumm_vm.mul_left 3)
  have h3:∑' n,‖LSeries.term (fun k=>(ArithmeticFunction.vonMangoldt k:ℂ)) (σ : ℂ) n‖ =
   (-deriv riemannZeta (σ : ℂ)/riemannZeta (σ : ℂ)).re:=by
   have hterm_eq (n:ℕ) :
    ‖LSeries.term (fun k=>(ArithmeticFunction.vonMangoldt k:ℂ)) (σ : ℂ) n‖ =
    (LSeries.term (fun k=>(ArithmeticFunction.vonMangoldt k:ℂ)) (σ : ℂ) n).re:=by
    by_cases hn:n=0
    · simp [hn,LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn,
       Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have hcp:((n:ℂ)^(σ : ℂ))=(((n:ℝ) ^ σ : ℝ):ℂ):=by
       rw [Complex.ofReal_cpow (Nat.cast_nonneg n)];simp
      rw [hcp,show ((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)/(((n:ℝ) ^ σ : ℝ):ℂ) =
       ((ArithmeticFunction.vonMangoldt n/(n:ℝ) ^ σ : ℝ):ℂ) by push_cast;rfl,
       Complex.norm_real,Complex.ofReal_re,
       Real.norm_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
   simp_rw [hterm_eq]
   rw [← Complex.re_tsum (ArithmeticFunction.LSeriesSummable_vonMangoldt hσ_re)]
   change (LSeries (fun k=>(ArithmeticFunction.vonMangoldt k:ℂ)) (σ : ℂ)).re=_
   rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσ_re]
  calc ‖LSeries (fun n=>(ΛK n:ℂ)) ((σ : ℂ)+(t:ℂ)*I)‖
      ≤ 3*(-deriv riemannZeta (σ : ℂ)/riemannZeta (σ : ℂ)).re:=by rw [← h3];exact h1.trans h2
    _ ≤ 3*(1/(σ - 1)+C_ζ):=mul_le_mul_of_nonneg_left (hCζ σ hσ1 hσ2) (by norm_num)
    _ = 3/(σ - 1)+3*C_ζ:=by ring
 have h341 (σ t:ℝ) (hσ1:1 < σ) :
  0 ≤ 3*(-deriv Φ (σ : ℂ) / Φ (σ : ℂ)).re +
   4*(-deriv Φ ((σ : ℂ)+(t:ℂ)*I) / Φ ((σ : ℂ)+(t:ℂ)*I)).re +
   (-deriv Φ ((σ : ℂ)+(2*t:ℂ)*I) / Φ ((σ : ℂ)+(2*t:ℂ)*I)).re:=by
  have hre_term (y:ℝ) :
   (-deriv Φ ((σ : ℂ)+(y:ℂ)*I) / Φ ((σ : ℂ)+(y:ℂ)*I)).re =
   ∑' n:ℕ,(ΛK n/(n:ℝ) ^ σ)*Real.cos (y*Real.log n):=by
   have hs_re:1 < ((σ : ℂ)+(y:ℂ)*I).re:=by simp;linarith
   rw [show -deriv Φ ((σ : ℂ)+(y:ℂ)*I) / Φ ((σ : ℂ)+(y:ℂ)*I) =
    LSeries (fun n=>(ΛK n:ℂ)) ((σ : ℂ)+(y:ℂ)*I) by rw [neg_div];exact (hld _ hs_re).2]
   have hsum:LSeriesSummable (fun n=>(ΛK n:ℂ)) ((σ : ℂ)+(y:ℂ)*I):=by
    have hvm:=(ArithmeticFunction.LSeriesSummable_vonMangoldt (show 1 < (σ : ℂ).re by simp;linarith)).norm
    refine Summable.of_norm_bounded (hvm.mul_left 3) fun n => ?_
    by_cases hn:n=0
    · simp [hn,LSeries.term]
    have hre_eq:((σ : ℂ)+(y:ℂ)*I).re = σ:=by simp
    simp only [LSeries.term_of_ne_zero hn,norm_div,Complex.norm_real,
     Real.norm_of_nonneg (hΛ n).1,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
     Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),hre_eq,Complex.ofReal_re]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hΛ n).2 (Real.rpow_nonneg (Nat.cast_nonneg n) _)
   change (∑' n,LSeries.term (fun n=>(ΛK n:ℂ)) ((σ : ℂ)+(y:ℂ)*I) n).re=_
   rw [Complex.re_tsum hsum]
   refine tsum_congr fun n => ?_
   by_cases hn:n=0
   · subst hn;simp [LSeries.term,Real.zero_rpow (by linarith : σ≠0)]
   · have hnpos:(0:ℝ) < n:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
     simp only [LSeries.term_of_ne_zero hn]
     have hcp:(n:ℂ)^(-((σ : ℂ)+(y:ℂ)*I)) =
      (((n:ℝ)^(-σ):ℝ):ℂ)*Complex.exp (-(y*Real.log n)*I):=by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
       show (Complex.log (n:ℂ))=((Real.log (n:ℝ):ℝ):ℂ) by
        rw [← Complex.ofReal_natCast,Complex.ofReal_log hnpos.le],
       show ((Real.log (n:ℝ):ℝ):ℂ) * -((σ : ℂ)+(y:ℂ)*I) =
        ((-σ * Real.log (n:ℝ):ℝ):ℂ)+((-(y*Real.log (n:ℝ)):ℝ):ℂ)*I by
         push_cast;ring,
       Complex.exp_add,← Complex.ofReal_exp,Real.rpow_def_of_pos hnpos]
      congr 2
      · push_cast;ring
      · push_cast;ring
     rw [div_eq_mul_inv,← Complex.cpow_neg,hcp,← mul_assoc,
      show ((ΛK n:ℂ))*(((n:ℝ)^(-σ):ℝ):ℂ)=((ΛK n/(n:ℝ) ^ σ : ℝ):ℂ) by
       rw [Real.rpow_neg hnpos.le];push_cast;ring,
      Complex.re_ofReal_mul,show (-(y*Real.log n):ℂ)*I=((-(y*Real.log n):ℝ):ℂ)*I by push_cast;rfl,
      Complex.exp_ofReal_mul_I_re,Real.cos_neg]
  have hsumm_y (y:ℝ):Summable (fun n:ℕ => (ΛK n/(n:ℝ) ^ σ)*Real.cos (y*Real.log n)):=by
   have hvm:=(ArithmeticFunction.LSeriesSummable_vonMangoldt (show 1 < (σ : ℂ).re by simp;linarith)).norm
   refine Summable.of_norm_bounded (hvm.mul_left 3) fun n => ?_
   by_cases hn:n=0
   · subst hn;simp [LSeries.term,Real.zero_rpow (by linarith : σ≠0)]
   · simp only [LSeries.term_of_ne_zero hn,norm_div,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (hΛ n).1,Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),Complex.ofReal_re,
      Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
     calc (ΛK n/(n:ℝ) ^ σ) * |Real.cos (y*Real.log n)|
         ≤ (ΛK n/(n:ℝ) ^ σ)*1:=
           mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (div_nonneg (hΛ n).1 (by positivity))
       _ = ΛK n/(n:ℝ) ^ σ:=mul_one _
       _ ≤ 3*(ArithmeticFunction.vonMangoldt n/(n:ℝ) ^ σ):=by
           rw [← mul_div_assoc];exact div_le_div_of_nonneg_right (hΛ n).2 (by positivity)
  have h0:=hre_term 0;simp only [Complex.ofReal_zero,zero_mul,add_zero] at h0
  have h2t:=hre_term (2*t);push_cast at h2t
  rw [h0,hre_term t,h2t]
  have h_eq1:3 * ∑' n:ℕ,ΛK n/(n:ℝ) ^ σ * Real.cos 0 +
   4 * ∑' n:ℕ,ΛK n/(n:ℝ) ^ σ * Real.cos (t*Real.log n) =
   ∑' n:ℕ,(3*(ΛK n/(n:ℝ) ^ σ * Real.cos 0) +
    4*(ΛK n/(n:ℝ) ^ σ * Real.cos (t*Real.log n))):=by
   rw [← tsum_mul_left,← tsum_mul_left,← ((hsumm_y 0).congr fun n=>by simp).mul_left 3 |>.tsum_add ((hsumm_y t).mul_left 4)]
  have h_eq2:∑' n:ℕ,(3*(ΛK n/(n:ℝ) ^ σ * Real.cos 0) +
   4*(ΛK n/(n:ℝ) ^ σ * Real.cos (t*Real.log n))) +
   ∑' n:ℕ,ΛK n/(n:ℝ) ^ σ * Real.cos (2*t*Real.log n) =
   ∑' n:ℕ,(3*(ΛK n/(n:ℝ) ^ σ * Real.cos 0) +
    4*(ΛK n/(n:ℝ) ^ σ * Real.cos (t*Real.log n)) +
    ΛK n/(n:ℝ) ^ σ * Real.cos (2*t*Real.log n)):=
   (((hsumm_y 0).congr fun n=>by simp).mul_left 3 |>.add ((hsumm_y t).mul_left 4)).tsum_add (hsumm_y (2*t)) |>.symm
  rw [h_eq1,h_eq2]
  refine tsum_nonneg fun n => ?_
  have hnn:0 ≤ ΛK n/(n:ℝ) ^ σ:=div_nonneg (hΛ n).1 (by positivity)
  have htrig:=three_four_one (t*Real.log n)
  simp only [Real.cos_zero,mul_one]
  have heq2:2*t*Real.log n=2*(t*Real.log n):=by ring
  rw [heq2]
  nlinarith
 have hne_line1 (t:ℝ) (ht:t≠0) : Φ (1+(t:ℂ)*I)≠0:=by
  intro h0
  have hfreq (y:ℝ) (hy:y≠0):∃ᶠ w in 𝓝 ((1:ℂ)+(y:ℂ)*I),Φ w≠0:=by
   rw [Filter.frequently_iff]
   intro U hU
   obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp hU
   refine ⟨((1+r/2:ℝ):ℂ)+(y:ℂ)*I,hball ?_,(hld _ (by simp;linarith)).1⟩
   rw [mem_ball,dist_eq_norm]
   have:(((1+r/2:ℝ):ℂ)+(y:ℂ)*I)-((1:ℂ)+(y:ℂ)*I)=((r/2:ℝ):ℂ):=by
    push_cast;ring
   rw [this,Complex.norm_real,Real.norm_of_nonneg (by linarith)];linarith
  have han_y (y:ℝ) (hy:y≠0):AnalyticAt ℂ Φ ((1:ℂ)+(y:ℂ)*I):=
   han _ ⟨by simp;norm_num,fun h=>hy (by have:=congr_arg Complex.im h;simpa using this)⟩
  obtain ⟨m1,hm1_pos,hm1_lim⟩:=tendsto_mul_neg_logDeriv_of_zero (han_y t ht) (hfreq t ht)
  obtain ⟨m2,_,hm2_lim⟩:=tendsto_mul_neg_logDeriv_of_zero (han_y (2*t) (by intro h;apply ht;linarith)) (hfreq (2*t) (by intro h;apply ht;linarith))
  have hm1_ge:1 ≤ m1:=hm1_pos h0
  have h0_lim:Tendsto (fun σ : ℝ => (σ - 1)*(-deriv Φ (σ : ℂ) / Φ (σ : ℂ)).re) (𝓝[>] 1) (𝓝 1):=by
   have hΨ_an1:AnalyticAt ℂ Ψ 1:=hΨ_an 1 (by simp;norm_num)
   have hld_eq:∀ᶠ σ : ℝ in 𝓝[>] 1,
    (σ - 1)*(-deriv Φ (σ : ℂ) / Φ (σ : ℂ)).re =
    1+(σ - 1)*(-deriv Ψ (σ : ℂ) / Ψ (σ : ℂ)).re:=by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ_gt:1 < σ:=hσ
    have hne:(σ : ℂ)≠1:=by intro h;have:=congr_arg Complex.re h;simp at this;linarith
    have hev : Ψ =ᶠ[𝓝 (σ : ℂ)] fun w=>(w-1) * Φ w:=by
     filter_upwards [isOpen_ne.mem_nhds hne] with w hw;exact hΨ_eq w hw
    have hdΨ : deriv Ψ (σ : ℂ) = Φ (σ : ℂ)+((σ : ℂ)-1)*deriv Φ (σ : ℂ):=by
     have hd:=((hasDerivAt_id (σ : ℂ)).sub_const 1).mul
      (hdiff.differentiableAt (hopen_dom.mem_nhds ⟨by simp;linarith,hne⟩)).hasDerivAt
     exact (hd.congr_of_eventuallyEq hev).deriv.trans (by simp [id])
    have hΦ_ne:=(hld (σ : ℂ) (by simp;linarith)).1
    have hsub_ne:(σ : ℂ)-1≠0:=sub_ne_zero.mpr hne
    have hsplit:-deriv Φ (σ : ℂ) / Φ (σ : ℂ) =
     1/((σ : ℂ)-1)+(-deriv Ψ (σ : ℂ) / Ψ (σ : ℂ)):=by
     rw [hdΨ,hΨ_eq (σ : ℂ) hne];field_simp [hΦ_ne,hsub_ne];ring
    rw [hsplit,Complex.add_re]
    have hre1:(1/((σ : ℂ)-1)).re=1/(σ - 1):=by
     have:((σ : ℂ)-1)=((σ - 1:ℝ):ℂ):=by push_cast;rfl
     rw [this,show (1:ℂ)/((σ - 1:ℝ):ℂ)=((1/(σ - 1):ℝ):ℂ) by push_cast;rfl,
      Complex.ofReal_re]
    rw [hre1];field_simp [show σ - 1≠0 by linarith]
   have hrem:Tendsto (fun σ : ℝ => (σ - 1)*(-deriv Ψ (σ : ℂ) / Ψ (σ : ℂ)).re) (𝓝[>] 1) (𝓝 0):=by
    have hsub:Tendsto (fun σ : ℝ => σ - 1) (𝓝[>] 1) (𝓝 0):=by
     have:Continuous (fun σ : ℝ => σ - 1):=by fun_prop
     simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    have hΨ1_ne : Ψ 1≠0:=by simpa [Ψ] using hL₀_ne
    have hc:ContinuousAt (fun σ : ℝ => (-deriv Ψ (σ : ℂ) / Ψ (σ : ℂ)).re) 1:=
     Complex.continuous_re.continuousAt.comp
      (ContinuousAt.comp (g:=fun w:ℂ => -deriv Ψ w / Ψ w)
       (hΨ_an1.deriv.continuousAt.neg.div hΨ_an1.continuousAt hΨ1_ne)
       (Complex.continuous_ofReal.continuousAt (x:=(1:ℝ))))
    simpa using hsub.mul (hc.tendsto.mono_left nhdsWithin_le_nhds)
   simpa using (tendsto_const_nhds.add hrem).congr' (hld_eq.mono fun _ h=>h.symm)
  have hlim_tot:Tendsto (fun σ : ℝ =>
   3*((σ - 1)*(-deriv Φ (σ : ℂ) / Φ (σ : ℂ)).re) +
   4*((σ - 1)*(-deriv Φ ((σ : ℂ)+(t:ℂ)*I) / Φ ((σ : ℂ)+(t:ℂ)*I)).re) +
   ((σ - 1)*(-deriv Φ ((σ : ℂ)+(2*t:ℂ)*I) / Φ ((σ : ℂ)+(2*t:ℂ)*I)).re))
   (𝓝[>] 1) (𝓝 (3*1+4*(-(m1:ℝ))+(-(m2:ℝ)))):=
   ((h0_lim.const_mul 3).add (hm1_lim.const_mul 4)).add (by simpa [Complex.ofReal_mul] using hm2_lim)
  have hnn_tot:∀ᶠ σ : ℝ in 𝓝[>] 1,
   0 ≤ 3*((σ - 1)*(-deriv Φ (σ : ℂ) / Φ (σ : ℂ)).re) +
    4*((σ - 1)*(-deriv Φ ((σ : ℂ)+(t:ℂ)*I) / Φ ((σ : ℂ)+(t:ℂ)*I)).re) +
    ((σ - 1)*(-deriv Φ ((σ : ℂ)+(2*t:ℂ)*I) / Φ ((σ : ℂ)+(2*t:ℂ)*I)).re):=by
   filter_upwards [self_mem_nhdsWithin] with σ hσ
   have hpos:0 < σ - 1:=sub_pos.mpr hσ
   have h:=h341 σ t hσ
   nlinarith
  have hge0:=ge_of_tendsto hlim_tot hnn_tot
  have hm1_r:(1:ℝ) ≤ m1:=by exact_mod_cast hm1_ge
  have hm2_r:(0:ℝ) ≤ m2:=Nat.cast_nonneg m2
  linarith
 obtain ⟨C_p,hCp_pos,hCp⟩:∃ C_p:ℝ,0 < C_p∧∀ σ : ℝ,1 < σ → σ ≤ 2 →
  (-deriv Φ (σ : ℂ) / Φ (σ : ℂ)).re ≤ 1/(σ - 1)+C_p:=by
  have hΨ_nz:∀ σ∈Set.Icc (1:ℝ) 2,Ψ (σ : ℂ)≠0:=by
   intro σ ⟨h1,_⟩
   by_cases he : σ = 1
   · subst he;simp [Ψ,hL₀_ne]
   · rw [hΨ_eq (σ : ℂ) (by intro h;apply he;exact_mod_cast h)]
     exact mul_ne_zero (sub_ne_zero.mpr (by intro h;apply he;exact_mod_cast h))
      (hld (σ : ℂ) (by simp;have:1 < σ:=lt_of_le_of_ne h1 (Ne.symm he);linarith)).1
  have hcont:ContinuousOn (fun σ : ℝ => (-deriv Ψ (σ : ℂ) / Ψ (σ : ℂ)).re) (Set.Icc 1 2):=by
   intro σ hσ
   have hΨa:AnalyticAt ℂ Ψ (σ : ℂ):=hΨ_an _ (by simp;linarith [hσ.1])
   exact (Complex.continuous_re.continuousAt.comp
    ((hΨa.deriv.continuousAt.neg.div hΨa.continuousAt (hΨ_nz σ hσ)).comp
     Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨M,hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M 1,by positivity,fun σ hσ1 hσ2 => ?_⟩
  have hne:(σ : ℂ)≠1:=by intro h;have:=congr_arg Complex.re h;simp at this;linarith
  have hev : Ψ =ᶠ[𝓝 (σ : ℂ)] fun w=>(w-1) * Φ w:=by
   filter_upwards [isOpen_ne.mem_nhds hne] with w hw;exact hΨ_eq w hw
  have hdΨ : deriv Ψ (σ : ℂ) = Φ (σ : ℂ)+((σ : ℂ)-1)*deriv Φ (σ : ℂ):=by
   have hd:=((hasDerivAt_id (σ : ℂ)).sub_const 1).mul
    (hdiff.differentiableAt (hopen_dom.mem_nhds ⟨by simp;linarith,hne⟩)).hasDerivAt
   exact (hd.congr_of_eventuallyEq hev).deriv.trans (by simp [id])
  have hΦ_ne:=(hld (σ : ℂ) (by simp;linarith)).1
  have hsub_ne:(σ : ℂ)-1≠0:=sub_ne_zero.mpr hne
  have hsplit:-deriv Φ (σ : ℂ) / Φ (σ : ℂ) =
   1/((σ : ℂ)-1)+(-deriv Ψ (σ : ℂ) / Ψ (σ : ℂ)):=by
   rw [hdΨ,hΨ_eq (σ : ℂ) hne];field_simp [hΦ_ne,hsub_ne];ring
  rw [hsplit,Complex.add_re]
  have hre1:(1/((σ : ℂ)-1)).re=1/(σ - 1):=by
   have:((σ : ℂ)-1)=((σ - 1:ℝ):ℂ):=by push_cast;rfl
   rw [this,show (1:ℂ)/((σ - 1:ℝ):ℂ)=((1/(σ - 1):ℝ):ℂ) by push_cast;rfl,
    Complex.ofReal_re]
  rw [hre1]
  have hb:=hM σ ⟨hσ1.le,hσ2⟩;rw [Real.norm_eq_abs] at hb
  linarith [le_abs_self (-deriv Ψ (σ : ℂ) / Ψ (σ : ℂ)).re,le_max_left M 1]
 let K_err:ℝ:=5000+8/Real.log (45/44)
 let K_A:ℝ:=max 1 (Real.log (max 1 (A₁ * C_inv))/Real.log 2+4)
 let M_p:ℝ:=max 1 (K_err*K_A)
 have hlog2_pos:0 < Real.log 2:=Real.log_pos (by norm_num)
 have hlocal (t:ℝ) (ht:3 ≤ |t|) :
  ∃ Z:List ℂ,
   (∀ ρ∈Z,ρ∈Metric.closedBall ((5/2:ℂ)+(t:ℂ)*I) (11/6)∧Φ ρ = 0) ∧
   (∀ ρ∈Metric.closedBall ((5/2:ℂ)+(t:ℂ)*I) (11/6),Φ ρ = 0 → ρ∈Z) ∧
   ∀ z∈Metric.closedBall ((5/2:ℂ)+(t:ℂ)*I) (7/4),Φ z≠0 →
    ‖deriv Φ z / Φ z-(Z.map (fun ρ => 1/(z - ρ))).sum‖ ≤ M_p*Real.log (|t| + 2):=by
  let c:ℂ:=(5/2:ℂ)+(t:ℂ)*I
  have hball_sub (w:ℂ) (hw:w∈Metric.closedBall c (15/8)) :
   3/5 ≤ w.re∧1/2 ≤ ‖w-1‖:=by
   rw [mem_closedBall,dist_eq_norm] at hw
   have hre_sub:(w-c).re=w.re-5/2:=by simp [c]
   have him_sub:(w-c).im=w.im-t:=by simp [c]
   have hre_b:=(abs_le.mp ((Complex.abs_re_le_norm (w-c)).trans hw)).1
   have him_b:=abs_le.mp ((Complex.abs_im_le_norm (w-c)).trans hw)
   have hwim:1 ≤ |w.im|:=by
    have h1:t-15/8 ≤ w.im:=by linarith [him_b.1,him_sub]
    have h2:w.im ≤ t+15/8:=by linarith [him_b.2,him_sub]
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h] at ht;rw [abs_of_nonneg (by linarith)];linarith
    · rw [abs_of_neg h] at ht;rw [abs_of_neg (by linarith)];linarith
   have hnorm_ge:1 ≤ ‖w-1‖:=by
    have h1:=Complex.abs_im_le_norm (w-1)
    have h2:(w-1).im=w.im:=by simp
    rwa [h2] at h1 |> fun h=>hwim.trans h
   have hre_ge:3/5 ≤ w.re:=by linarith [hre_b,hre_sub]
   exact ⟨hre_ge,by linarith⟩
  have hΦ_an:AnalyticOnNhd ℂ Φ (Metric.closedBall c (15/8)):=fun w hw=>by
   obtain ⟨hre,hn⟩:=hball_sub w hw
   exact han w ⟨by linarith,fun h=>by subst h;simp at hn;norm_num at hn⟩
  have hcen_ne : Φ c≠0:=(hld c (by simp [c];norm_num)).1
  have hcen_ge:(1/C_inv) ≤ ‖Φ c‖:=by
   have h1:=hCinv c (by simp [c];norm_num) (by simp [c];norm_num)
   simp only [c,Complex.add_re,Complex.div_ofNat_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,
    norm_div,norm_one] at h1
   have hpos:0 < ‖Φ c‖:=norm_pos_iff.mpr hcen_ne
   have hcube:(1:ℝ) ≤ (5/2-1:ℝ)^3:=by norm_num
   have hle:1/‖Φ c‖ ≤ C_inv:=h1.trans (div_le_self hCinv_pos.le hcube)
   rw [div_le_iff₀ hCinv_pos];rw [div_le_iff₀ hpos] at hle;linarith
  let A:ℝ:=max 1 (A₁ * C_inv*(|t| + 2)^4)
  have hmax (w:ℂ) (hw:w∈Metric.sphere c (15/8)):‖Φ w‖ ≤ A*‖Φ c‖:=by
   obtain ⟨hre,hn⟩:=hball_sub w (sphere_subset_closedBall hw)
   have hw_norm:‖w‖+1 ≤ (|t| + 2)^2:=by
    have hd:‖w-c‖=15/8:=by simpa [Metric.mem_sphere,dist_eq_norm] using hw
    have hc_n:‖c‖ ≤ 5/2 + |t|:=by
     calc ‖c‖ ≤ ‖(5/2:ℂ)‖+‖(t:ℂ)*I‖:=norm_add_le _ _
       _ = 5/2 + |t|:=by simp [Complex.norm_real]
    have htri:=norm_le_norm_sub_add w c
    nlinarith [abs_nonneg t]
   have hΦw:‖Φ w‖ ≤ A₁ * (|t| + 2)^4:=by
    calc ‖Φ w‖ ≤ A₁ * (‖w‖+1)^2:=hA₁ w hre hn
      _ ≤ A₁ * ((|t| + 2)^2)^2:=by gcongr
      _ = A₁ * (|t| + 2)^4:=by ring
   have hA_ge:A₁ * C_inv*(|t| + 2)^4 ≤ A:=le_max_right _ _
   calc ‖Φ w‖ ≤ A₁ * (|t| + 2)^4:=hΦw
     _ = (A₁ * C_inv*(|t| + 2)^4)*(1/C_inv):=by field_simp [hCinv_pos.ne']
     _ ≤ A*‖Φ c‖:=mul_le_mul hA_ge hcen_ge (by positivity) (by positivity)
  have hlogA:Real.log A ≤ K_A*Real.log (|t| + 2):=by
   have hL_ge:Real.log 2 ≤ Real.log (|t| + 2):=Real.log_le_log (by norm_num) (by linarith)
   have hA_le:A ≤ max 1 (A₁ * C_inv)*(|t| + 2)^4:=by
    apply max_le
    · calc (1:ℝ)=1*1:=by ring
        _ ≤ max 1 (A₁ * C_inv)*(|t| + 2)^4:=
          mul_le_mul (le_max_left _ _) (one_le_pow₀ (by linarith)) (by norm_num) (by positivity)
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
   calc Real.log A ≤ Real.log (max 1 (A₁ * C_inv)*(|t| + 2)^4):=
         Real.log_le_log (by positivity) hA_le
     _ = Real.log (max 1 (A₁ * C_inv))+4*Real.log (|t| + 2):=by
         rw [Real.log_mul (by positivity) (by positivity),Real.log_pow];ring
     _ ≤ (Real.log (max 1 (A₁ * C_inv))/Real.log 2)*Real.log (|t| + 2)+4*Real.log (|t| + 2):=by
         gcongr
         rw [div_mul_eq_mul_div,le_div_iff₀ hlog2_pos]
         exact mul_le_mul_of_nonneg_left hL_ge (Real.log_nonneg (le_max_left _ _))
     _ = (Real.log (max 1 (A₁ * C_inv))/Real.log 2+4)*Real.log (|t| + 2):=by ring
     _ ≤ K_A*Real.log (|t| + 2):=mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  obtain ⟨Z,hZ,hZ_mem,_,hbd⟩:=local_poles (le_max_left _ _) hΦ_an hcen_ne hmax
  refine ⟨Z,hZ,hZ_mem,fun z hz hfz => ?_⟩
  have hK_nn:0 ≤ K_err:=by
   dsimp [K_err];have:0 < Real.log (45/44):=Real.log_pos (by norm_num);positivity
  calc ‖deriv Φ z / Φ z-(Z.map (fun ρ => 1/(z - ρ))).sum‖
      ≤ K_err*Real.log A:=hbd z hz hfz
    _ ≤ K_err*(K_A*Real.log (|t| + 2)):=mul_le_mul_of_nonneg_left hlogA hK_nn
    _ = (K_err*K_A)*Real.log (|t| + 2):=by ring
    _ ≤ M_p*Real.log (|t| + 2):=mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.log_nonneg (by linarith))
 have hre_sum_nn (Z:List ℂ) (hZ:∀ ρ∈Z,ρ.re ≤ 1) (z:ℂ) (hz:1 < z.re) :
  0 ≤ ((Z.map (fun ρ => 1/(z - ρ))).sum).re:=by
  induction Z with
  | nil=>simp
  | cons a Z ih =>
   simp only [List.map_cons,List.sum_cons,Complex.add_re]
   have ha:0 ≤ (1/(z-a)).re:=by
    rw [Complex.div_re,Complex.one_re,Complex.one_im]
    simp only [one_mul,zero_mul,add_zero,zero_div,Complex.sub_re]
    exact div_nonneg (by linarith [hZ a (List.mem_cons_self ..)]) (Complex.normSq_nonneg _)
   linarith [ih fun ρ hρ => hZ ρ (List.mem_cons_of_mem a hρ)]
 have hre_sum_ge (Z:List ℂ) (hZ:∀ ρ∈Z,ρ.re ≤ 1) {s z:ℂ} (hs:s∈Z) (hz:1 < z.re) :
  (1/(z-s)).re ≤ ((Z.map (fun ρ => 1/(z - ρ))).sum).re:=by
  induction Z with
  | nil=>cases hs
  | cons a Z ih =>
   simp only [List.map_cons,List.sum_cons,Complex.add_re]
   rcases List.mem_cons.mp hs with rfl | hs'
   · linarith [hre_sum_nn Z (fun ρ hρ => hZ ρ (List.mem_cons_of_mem s hρ)) z hz]
   · have ha:0 ≤ (1/(z-a)).re:=by
      rw [Complex.div_re,Complex.one_re,Complex.one_im]
      simp only [one_mul,zero_mul,add_zero,zero_div,Complex.sub_re]
      exact div_nonneg (by linarith [hZ a (List.mem_cons_self ..)]) (Complex.normSq_nonneg _)
     linarith [ih (fun ρ hρ => hZ ρ (List.mem_cons_of_mem a hρ)) hs']
 let c₀_hi:ℝ:=1/(400*M_p)
 let L₀_cut:ℝ:=max 2 ((3*C_p+M_p)/(15*M_p)+1)
 let T₀ : ℝ:=max 3 (Real.exp L₀_cut)
 have hzf_hi (s:ℂ) (ht:T₀ ≤ |s.im|) (hs_re:1-c₀_hi/Real.log (|s.im| + 2) ≤ s.re) :
  Φ s≠0:=by
  intro h0
  have hM_ge:1 ≤ M_p:=le_max_left _ _
  have ht3:3 ≤ |s.im|:=(le_max_left _ _).trans ht
  have hL_ge:L₀_cut ≤ Real.log (|s.im| + 2):=by
   calc L₀_cut=Real.log (Real.exp L₀_cut):=(Real.log_exp _).symm
     _ ≤ Real.log (|s.im| + 2):=Real.log_le_log (Real.exp_pos _) (by linarith [(le_max_right 3 _).trans ht])
  have hL2:2 ≤ Real.log (|s.im| + 2):=(le_max_left _ _).trans hL_ge
  have hL_pos:0 < Real.log (|s.im| + 2):=by linarith
  set L:=Real.log (|s.im| + 2)
  have hβ_le:s.re ≤ 1:=by
   by_contra hgt;push Not at hgt;exact (hld s hgt).1 h0
  let σ : ℝ:=1+1/(100*M_p*L)
  have hσ1:1 < σ:=by dsimp [σ];linarith [div_pos (one_pos (α:=ℝ)) (by positivity:0 < 100*M_p*L)]
  have hσ2 : σ ≤ 2:=by
   dsimp [σ]
   have:1/(100*M_p*L) ≤ 1:=div_le_one_of_le₀ (by nlinarith) (by positivity)
   linarith
  obtain ⟨Z1,hZ1,hZ1_mem,hbd1⟩:=hlocal s.im ht3
  obtain ⟨Z2,hZ2,_,hbd2⟩:=hlocal (2*s.im) (by rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2)];linarith)
  have hs_in:s∈Metric.closedBall ((5/2:ℂ)+(s.im:ℂ)*I) (11/6):=by
   rw [mem_closedBall,dist_eq_norm]
   have heq:s-((5/2:ℂ)+(s.im:ℂ)*I)=((s.re-5/2:ℝ):ℂ):=by
    apply Complex.ext <;> simp
   rw [heq,Complex.norm_real,Real.norm_eq_abs,abs_le]
   have hc0_le:c₀_hi/L ≤ 1/400:=by
    dsimp [c₀_hi];rw [div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
   constructor <;> linarith
  have hs_mem:s∈Z1:=hZ1_mem s hs_in h0
  have hz1_in:((σ : ℂ)+(s.im:ℂ)*I)∈Metric.closedBall ((5/2:ℂ)+(s.im:ℂ)*I) (7/4):=by
   rw [mem_closedBall,dist_eq_norm]
   have:((σ : ℂ)+(s.im:ℂ)*I)-((5/2:ℂ)+(s.im:ℂ)*I)=((σ - 5/2:ℝ):ℂ):=by
    push_cast;ring
   rw [this,Complex.norm_real,Real.norm_eq_abs,abs_le];constructor <;> linarith
  have hz2_in:((σ : ℂ)+(2*s.im:ℂ)*I)∈Metric.closedBall ((5/2:ℂ)+((2*s.im:ℝ):ℂ)*I) (7/4):=by
   rw [mem_closedBall,dist_eq_norm]
   have:((σ : ℂ)+(2*s.im:ℂ)*I)-((5/2:ℂ)+((2*s.im:ℝ):ℂ)*I)=((σ - 5/2:ℝ):ℂ):=by
    push_cast;ring
   rw [this,Complex.norm_real,Real.norm_eq_abs,abs_le];constructor <;> linarith
  have hre1:(-deriv Φ ((σ : ℂ)+(s.im:ℂ)*I) / Φ ((σ : ℂ)+(s.im:ℂ)*I)).re ≤
   -1/(σ - s.re)+M_p*L:=by
   have hne1:=(hld ((σ : ℂ)+(s.im:ℂ)*I) (by simp;linarith)).1
   have hnorm:=hbd1 _ hz1_in hne1
   have hdiff_re:=(abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)).1
   rw [Complex.sub_re] at hdiff_re
   have hsum_ge:=hre_sum_ge Z1 (fun ρ hρ => by
    by_contra hgt;push Not at hgt;exact (hld ρ hgt).1 (hZ1 ρ hρ).2) hs_mem
    (show (1:ℝ) < ((σ : ℂ)+(s.im:ℂ)*I).re by simp;linarith)
   have hterm_s:(1/(((σ : ℂ)+(s.im:ℂ)*I)-s)).re=1/(σ - s.re):=by
    have:((σ : ℂ)+(s.im:ℂ)*I)-s=((σ - s.re:ℝ):ℂ):=by apply Complex.ext <;> simp
    rw [this,show (1:ℂ)/((σ - s.re:ℝ):ℂ)=((1/(σ - s.re):ℝ):ℂ) by push_cast;rfl,
     Complex.ofReal_re]
   rw [neg_div,Complex.neg_re,neg_div];linarith
  have hre2:(-deriv Φ ((σ : ℂ)+(2*s.im:ℂ)*I) / Φ ((σ : ℂ)+(2*s.im:ℂ)*I)).re ≤
   M_p*(L+1):=by
   have hne2:=(hld ((σ : ℂ)+(2*s.im:ℂ)*I) (by simp;linarith)).1
   have hnorm:=hbd2 _ hz2_in hne2
   have hdiff_re:=(abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)).1
   rw [Complex.sub_re] at hdiff_re
   have hsum_nn:=hre_sum_nn Z2 (fun ρ hρ => by
    by_contra hgt;push Not at hgt;exact (hld ρ hgt).1 (hZ2 ρ hρ).2) _
    (show (1:ℝ) < ((σ : ℂ)+(2*s.im:ℂ)*I).re by simp;linarith)
   have hlog2t:Real.log (|2*s.im| + 2) ≤ L+1:=by
    have hle : |2*s.im| + 2 ≤ Real.exp 1*(|s.im| + 2):=by
     rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 2)]
     have he:2 ≤ Real.exp 1:=by linarith [Real.add_one_le_exp (1:ℝ)]
     nlinarith [abs_nonneg s.im]
    calc Real.log (|2*s.im| + 2) ≤ Real.log (Real.exp 1*(|s.im| + 2)):=
          Real.log_le_log (by positivity) hle
      _ = 1+L:=by rw [Real.log_mul (Real.exp_pos _).ne' (by linarith),Real.log_exp]
      _ = L+1:=by ring
   rw [neg_div,Complex.neg_re]
   nlinarith
  have hre0:=hCp σ hσ1 hσ2
  have h341_s:=h341 σ s.im hσ1
  have h1_eq:1/(σ - 1)=100*M_p*L:=by
   dsimp [σ];ring_nf;field_simp [show (100:ℝ)*M_p*L≠0 by positivity]
  have hsub_le : σ - s.re ≤ 5/(400*M_p*L):=by
   dsimp [σ,c₀_hi] at hs_re ⊢;rw [div_div] at hs_re
   have:1/(100*M_p*L)+1/(400*M_p*L)=5/(400*M_p*L):=by
    field_simp [show M_p*L≠0 by positivity];ring
   linarith
  have hinv_ge:80*M_p*L ≤ 1/(σ - s.re):=by
   have hpos:0 < σ - s.re:=by linarith
   rw [le_div_iff₀ hpos]
   calc 80*M_p*L*(σ - s.re) ≤ 80*M_p*L*(5/(400*M_p*L)):=
         mul_le_mul_of_nonneg_left hsub_le (by positivity)
     _ = 1:=by field_simp [show M_p*L≠0 by positivity];ring
  have hneg_lt:3*C_p+M_p < 15*M_p*L:=by
   have:=(le_max_right (2:ℝ) _).trans hL_ge
   have hgt:(3*C_p+M_p)/(15*M_p) < L:=by linarith
   have hmul:=(div_lt_iff₀ (by positivity:0 < 15*M_p)).mp hgt
   linarith
  have h1_neg:4*(-1/(σ - s.re))=-(4*(1/(σ - s.re))):=by ring
  linarith [h341_s,hre0,hre1,hre2,h1_eq,hinv_ge,hneg_lt,h1_neg]
 have hzf_lo:∃ ε : ℝ,0 < ε∧ε ≤ 1/4 ∧
  ∀ s:ℂ,1 - ε ≤ s.re → |s.im| ≤ T₀ → s≠1 → Φ s≠0:=by
  let K:Set ℂ:=Set.Icc (3/4:ℝ) 1 ×ℂ Set.Icc (-T₀) T₀
  have hK_comp:IsCompact K:=isCompact_Icc.reProdIm isCompact_Icc
  have hΨ_contK:ContinuousOn Ψ K:=
   hΨ_diff.continuousOn.mono fun w hw=>by
    have h1:(3/4:ℝ) ≤ w.re:=hw.1.1
    change 1/2 < w.re;linarith
  have hline_nz (s:ℂ) (hs:s.re=1) : Ψ s≠0:=by
   by_cases h1:s=1
   · subst h1;simp [Ψ,hL₀_ne]
   · rw [hΨ_eq s h1]
     have him_ne:s.im≠0:=fun hi=>h1 (Complex.ext hs hi)
     have heq:s=1+(s.im:ℂ)*I:=Complex.ext (by simpa using hs) (by simp)
     exact mul_ne_zero (sub_ne_zero.mpr h1) (heq▸hne_line1 s.im him_ne)
  let Z_K:Set ℂ:=K∩{w | Ψ w=0}
  have hZK_comp:IsCompact Z_K:=hK_comp.of_isClosed_subset
   (hΨ_contK.preimage_isClosed_of_isClosed hK_comp.isClosed (isClosed_singleton (x:=(0:ℂ))))
   Set.inter_subset_left
  by_cases hempty:Z_K = ∅
  · refine ⟨1/4,by norm_num,le_rfl,fun s hre him hne => ?_⟩
    by_cases hgt:1 < s.re
    · exact (hld s hgt).1
    · have hsK:s∈K:=⟨⟨by linarith,by linarith⟩,abs_le.mp him⟩
      have hΨne : Ψ s≠0:=fun hz=>by
       have:s∈Z_K:=⟨hsK,hz⟩;rw [hempty] at this;exact this
      rw [hΨ_eq s hne] at hΨne;exact right_ne_zero_of_mul hΨne
  · have hne_ZK:Z_K.Nonempty:=Set.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨w₀,hw₀_mem,hw₀_max⟩:=hZK_comp.exists_isMaxOn hne_ZK Complex.continuous_re.continuousOn
    have hw₀_lt:w₀.re < 1:=by
     have hle:w₀.re ≤ 1:=hw₀_mem.1.1.2
     exact lt_of_le_of_ne hle fun he=>hline_nz w₀ he hw₀_mem.2
    refine ⟨min (1/4) ((1-w₀.re)/2),lt_min (by norm_num) (by linarith),min_le_left _ _,
     fun s hre him hne => ?_⟩
    by_cases hgt:1 < s.re
    · exact (hld s hgt).1
    · intro h0
      have hsK:s∈K:=⟨⟨by linarith [min_le_left (1/4) ((1-w₀.re)/2)],by linarith⟩,
       abs_le.mp him⟩
      have hsZK:s∈Z_K:=⟨hsK,by change Ψ s=0;rw [hΨ_eq s hne,h0,mul_zero]⟩
      have hle:s.re ≤ w₀.re:=hw₀_max hsZK
      linarith [min_le_right (1/4) ((1-w₀.re)/2)]
 obtain ⟨ε,hε_pos,hε_le,hzf_ε⟩:=hzf_lo
 let c₀ : ℝ:=min (1/16) (min c₀_hi (ε * Real.log 2))
 have hc₀_pos:0 < c₀:=lt_min (by norm_num) (lt_min (by dsimp [c₀_hi];positivity) (mul_pos hε_pos hlog2_pos))
 have hc₀_le16:c₀ ≤ 1/16:=min_le_left _ _
 have hzf (s:ℂ) (hs_re:1-c₀ / Real.log (|s.im| + 2) ≤ s.re) (hne:s≠1) : Φ s≠0:=by
  have hL_ge:Real.log 2 ≤ Real.log (|s.im| + 2):=Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  by_cases ht:T₀ ≤ |s.im|
  · refine hzf_hi s ht ?_
    have hc:c₀ ≤ c₀_hi:=(min_le_right _ _).trans (min_le_left _ _)
    linarith [div_le_div_of_nonneg_right hc (by linarith:0 ≤ Real.log (|s.im| + 2))]
  · push Not at ht
    refine hzf_ε s ?_ ht.le hne
    have hc:c₀ ≤ ε * Real.log 2:=(min_le_right _ _).trans (min_le_right _ _)
    have:c₀ / Real.log (|s.im| + 2) ≤ ε:=
     (div_le_iff₀ (by linarith)).mpr (hc.trans (mul_le_mul_of_nonneg_left hL_ge hε_pos.le))
    linarith
 obtain ⟨C_final,hCfinal_pos,hinv_final⟩:=inv_bound_step hc₀_pos hc₀_le16 hCinv_pos hCζ_pos
  (by dsimp [M_p];linarith [le_max_left (1:ℝ) (K_err*K_A)]) hopen_dom hdiff han hCinv
  (fun s hs=>(hld s hs).1) (fun σ t h1 h2=>(hld_norm_le σ t h1 h2).trans_eq (add_comm _ _))
  (fun t ht=>let ⟨Z,h1,_,h2⟩:=hlocal t ht;
   ⟨Z,fun ρ hρ => ⟨Metric.closedBall_subset_closedBall (by norm_num) (h1 ρ hρ).1,(h1 ρ hρ).2⟩,h2⟩) hzf
 exact ⟨c₀,C_final,hc₀_pos,hc₀_le16,hCfinal_pos,hzf,hinv_final⟩
end OMA.MO463137.ZeroFree
namespace OMA.MO463137
open Finset ArithmeticFunction
def Fpoly (u:ℕ):ℕ:=243*u^3+162*u^2+36*u+2
def rho (d:ℕ):ℕ:=((range d).filter fun u=>d ∣ Fpoly u).card
lemma Fpoly_cast_zmod (d:ℕ) (u:ℕ) :
 (Fpoly u:ZMod d)=243*(u:ZMod d)^3+162*(u:ZMod d)^2+36*(u:ZMod d)+2:=by
 unfold Fpoly;push_cast;ring
lemma dvd_Fpoly_iff_zmod (d u:ℕ) :
 d ∣ Fpoly u↔(243*(u:ZMod d)^3+162*(u:ZMod d)^2+36*(u:ZMod d)+2:ZMod d)=0:=by
 rw [← Fpoly_cast_zmod,ZMod.natCast_eq_zero_iff]
lemma rho_eq_card_zmod (d:ℕ) [NeZero d] :
 rho d=(Finset.univ.filter fun u:ZMod d =>
  243*u^3+162*u^2+36*u+2=0).card:=by
 unfold rho
 refine Finset.card_bij (fun u _=>(u:ZMod d)) ?_ ?_ ?_
 · intro u hu
   simp only [mem_filter,mem_range,mem_univ,true_and] at hu ⊢
   exact (dvd_Fpoly_iff_zmod d u).mp hu.2
 · intro a ha b hb hab
   simp only [mem_filter,mem_range] at ha hb
   have:=congr_arg ZMod.val hab
   rwa [ZMod.val_natCast_of_lt ha.1,ZMod.val_natCast_of_lt hb.1] at this
 · intro x hx
   simp only [mem_filter,mem_univ,true_and] at hx
   refine ⟨x.val,?_,ZMod.natCast_zmod_val x⟩
   simp only [mem_filter,mem_range]
   exact ⟨ZMod.val_lt x,(dvd_Fpoly_iff_zmod d x.val).mpr (by simpa using hx)⟩
lemma rho_one:rho 1=1:=by decide
lemma rho_two:rho 2=1:=by decide
lemma rho_three:rho 3=0:=by decide
lemma rho_mul_coprime {m n:ℕ} (h:m.Coprime n):rho (m*n)=rho m*rho n:=by
 by_cases hm:m=0
 · subst hm;simp at h;subst h;simp [rho]
 by_cases hn:n=0
 · subst hn;simp at h;subst h;simp [rho]
 have:NeZero m:=⟨hm⟩
 have:NeZero n:=⟨hn⟩
 have:NeZero (m*n):=⟨Nat.mul_ne_zero hm hn⟩
 rw [rho_eq_card_zmod (m*n),rho_eq_card_zmod m,rho_eq_card_zmod n,← Finset.card_product]
 let e:=ZMod.chineseRemainder h
 let P (R:Type) [CommRing R] (u:R):R:=243*u^3+162*u^2+36*u+2
 refine Finset.card_bij (fun x _=>e x) ?_ ?_ ?_
 · intro x hx
   simp only [mem_filter,mem_univ,true_and,mem_product] at hx ⊢
   have hmap:P (ZMod m × ZMod n) (e x)=0:=by
    have:=congr_arg e hx
    simp only [P,map_add,map_mul,map_pow,map_ofNat,_root_.map_zero] at this ⊢
    exact this
   exact ⟨congr_arg Prod.fst hmap,congr_arg Prod.snd hmap⟩
 · intro a _ b _ hab;exact e.injective hab
 · intro y hy
   simp only [mem_filter,mem_univ,true_and,mem_product] at hy
   refine ⟨e.symm y,?_,e.apply_symm_apply y⟩
   simp only [mem_filter,mem_univ,true_and]
   apply e.injective
   rw [_root_.map_zero]
   have h1:P (ZMod m × ZMod n) (e (e.symm y))=e (P (ZMod (m*n)) (e.symm y)):=by
    simp [P,map_ofNat]
   rw [← h1,e.apply_symm_apply]
   ext
   · exact hy.1
   · exact hy.2
lemma rho_prime_ge5_eq {p:ℕ} (hp:p.Prime) (h5:5 ≤ p) :
 rho p=(letI:NeZero p:=⟨hp.ne_zero⟩;Finset.univ.filter fun y:ZMod p=>y^3=2).card:=by
 haveI:Fact p.Prime:=⟨hp⟩
 rw [rho_eq_card_zmod p]
 have h3:(3:ZMod p)≠0:=by
  intro h0
  have:=(ZMod.natCast_eq_zero_iff 3 p).mp h0
  have:=Nat.le_of_dvd (by decide) this;omega
 have h9:(9:ZMod p)≠0:=by
  have:(9:ZMod p)=3*3:=by norm_num
  rw [this];exact mul_ne_zero h3 h3
 refine Finset.card_bij (fun u _=>9*u+2) ?_ ?_ ?_
 · intro u hu
   simp only [mem_filter,mem_univ,true_and] at hu ⊢
   have hrel:(9*u+2)^3-2=3*(243*u^3+162*u^2+36*u+2):=by ring
   rw [hu,mul_zero] at hrel
   exact sub_eq_zero.mp hrel
 · intro a _ b _ hab
   have:9*a=9*b:=add_right_cancel hab
   exact mul_left_cancel₀ h9 this
 · intro y hy
   simp only [mem_filter,mem_univ,true_and] at hy
   refine ⟨9⁻¹ * (y-2),?_,by field_simp [h9];ring⟩
   simp only [mem_filter,mem_univ,true_and]
   have hrel:3*(243*(9⁻¹ * (y-2))^3+162*(9⁻¹ * (y-2))^2 +
    36*(9⁻¹ * (y-2))+2)=(9*(9⁻¹ * (y-2))+2)^3-2:=by ring
   have hsimp:9*(9⁻¹ * (y-2))+2=y:=by field_simp [h9];ring
   rw [hsimp,hy,sub_self] at hrel
   exact (mul_eq_zero.mp hrel).resolve_left h3
lemma cube_roots_card_le_three {p:ℕ} (hp:p.Prime) :
 (letI:NeZero p:=⟨hp.ne_zero⟩;Finset.univ.filter fun y:ZMod p=>y^3=2).card ≤ 3:=by
 haveI:Fact p.Prime:=⟨hp⟩
 let q:Polynomial (ZMod p):=Polynomial.X^3-Polynomial.C 2
 have hq:q≠0:=by
  intro h0
  have:=congr_arg (fun f=>f.coeff 3) h0
  simp [q] at this
 have hdeg:q.natDegree ≤ 3:=by
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  simp [Polynomial.natDegree_C]
 have hsub:(Finset.univ.filter fun y:ZMod p=>y^3=2)⊆q.roots.toFinset:=by
  intro y hy
  simp only [mem_filter,mem_univ,true_and] at hy
  simp only [Multiset.mem_toFinset,Polynomial.mem_roots hq,Polynomial.IsRoot.def,q,
   Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,hy,sub_self]
 exact ((Finset.card_le_card hsub).trans q.roots.toFinset_card_le).trans
  (q.card_roots'.trans hdeg)
lemma rho_prime_mod3_eq2 {p:ℕ} (hp:p.Prime) (hmod:p % 3=2) (h5:5 ≤ p) :
 rho p=1:=by
 haveI:Fact p.Prime:=⟨hp⟩
 rw [rho_prime_ge5_eq hp h5]
 have hcop:Nat.Coprime 3 (p-1):=by
  have hnd:¬ 3 ∣ (p-1):=by
   intro hd;obtain ⟨q,hq⟩:=hd;omega
  exact Nat.prime_three.coprime_iff_not_dvd.mpr hnd
 have hinv_exists:∃ d:ℕ,3*d ≡ 1 [MOD p-1]:=by
  have hg:=Nat.gcd_eq_gcd_ab 3 (p-1)
  rw [hcop.gcd_eq_one] at hg
  let d:ℕ:=(Nat.gcdA 3 (p-1) % (p-1:ℤ)).toNat
  refine ⟨d,?_⟩
  have hpos:(0:ℤ) < p-1:=by omega
  have hmod_int:((3*d:ℕ):ℤ) ≡ 1 [ZMOD (p-1:ℤ)]:=by
   have hd:(d:ℤ)=Nat.gcdA 3 (p-1) % (p-1:ℤ):=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
   push_cast;rw [hd]
   have h1:(3:ℤ)*(Nat.gcdA 3 (p-1) % (p-1:ℤ)) ≡ 3*Nat.gcdA 3 (p-1) [ZMOD (p-1:ℤ)]:=
    (Int.ModEq.refl 3).mul (Int.mod_modEq _ _)
   have h2:(3:ℤ)*Nat.gcdA 3 (p-1) ≡ 1 [ZMOD (p-1:ℤ)]:=by
    rw [Int.modEq_iff_dvd]
    exact ⟨Nat.gcdB 3 (p-1),by
     have hg':(1:ℤ)=3*Nat.gcdA 3 (p-1)+(p-1:ℤ)*Nat.gcdB 3 (p-1):=by
      push_cast at hg;rw [Int.natCast_sub (by omega:1 ≤ p)] at hg;exact hg
     linarith⟩
   exact h1.trans h2
  exact Int.natCast_modEq_iff.mp (by simpa [Int.natCast_sub (by omega:1 ≤ p)] using hmod_int)
 obtain ⟨d,hd⟩:=hinv_exists
 have hpow_id (x:ZMod p):(x^3)^d=x:=by
  by_cases hx:x=0
  · subst hx
    have hd_pos:0 < d:=by
     by_contra h0;push Not at h0;interval_cases d
     simp [Nat.ModEq] at hd;omega
    simp [zero_pow hd_pos.ne']
  · rw [← pow_mul]
    have hq:∃ k:ℕ,3*d=1+k*(p-1):=by
     have h1_le:1 ≤ 3*d:=by
      by_contra h0;push Not at h0
      have:3*d=0:=by omega
      rw [this] at hd
      have:=Nat.modEq_zero_iff_dvd.mp hd.symm
      have:=Nat.le_of_dvd (by decide:0 < 1) this;omega
     have hdvd:=(Nat.modEq_iff_dvd' h1_le).mp hd.symm
     obtain ⟨k,hk⟩:=hdvd
     have hmul:3*d-1=k*(p-1):=by rw [hk,Nat.mul_comm]
     exact ⟨k,by omega⟩
    obtain ⟨k,hk⟩:=hq
    rw [hk,pow_add,pow_one,Nat.mul_comm,pow_mul,ZMod.pow_card_sub_one_eq_one hx,one_pow,mul_one]
 have hpow_id' (y:ZMod p):(y^d)^3=y:=by
  rw [← pow_mul,Nat.mul_comm,pow_mul];exact hpow_id y
 refine Finset.card_eq_one.mpr ⟨(2:ZMod p)^d,?_⟩
 ext y
 simp only [mem_filter,mem_univ,true_and,mem_singleton]
 constructor
 · intro hy;rw [← hy,hpow_id]
 · intro hy;rw [hy,hpow_id']
lemma rho_prime_mod3_eq1_iff {p:ℕ} (hp:p.Prime) (hmod:p % 3=1) :
 ((∃ y:ZMod p,y^3=2) → rho p=3) ∧
 ((¬ ∃ y:ZMod p,y^3=2) → rho p=0):=by
 haveI:Fact p.Prime:=⟨hp⟩
 have h5:5 ≤ p:=by
  have h2:=hp.two_le
  have h4:p≠4:=fun h=>by subst h;exact absurd hp (by decide)
  omega
 rw [rho_prime_ge5_eq hp h5]
 constructor
 · rintro ⟨y₀,hy₀⟩
   have hy₀_ne:y₀≠0:=by
    rintro rfl
    have:(2:ZMod p)=0:=by simpa using hy₀.symm
    have:=(ZMod.natCast_eq_zero_iff 2 p).mp this
    have:=Nat.le_of_dvd (by decide) this;omega
   obtain ⟨g,hg⟩:=IsCyclic.exists_generator (α:=(ZMod p)ˣ)
   have hord:orderOf g=p-1:=by
    have h1:orderOf g=Fintype.card (ZMod p)ˣ:=by
     rw [← Nat.card_eq_fintype_card];exact orderOf_eq_card_of_forall_mem_zpowers hg
    rw [h1,ZMod.card_units_eq_totient,Nat.totient_prime hp]
   set k:=(p-1)/3
   have hk_eq:3*k=p-1:=by omega
   let ω : ZMod p:=((g^k:(ZMod p)ˣ):ZMod p)
   have hω3 : ω ^ 3=1:=by
    change (((g^k:(ZMod p)ˣ)^3:(ZMod p)ˣ):ZMod p)=1
    rw [← pow_mul,Nat.mul_comm,hk_eq,← hord,pow_orderOf_eq_one,Units.val_one]
   have hω_ne1 : ω≠1:=by
    intro h1
    have hu:g^k=1:=Units.ext h1
    have:=orderOf_dvd_of_pow_eq_one hu
    rw [hord] at this
    have hpos:0 < k:=by omega
    have:=Nat.le_of_dvd hpos this
    omega
   have hω2_ne1 : ω ^ 2≠1:=by
    intro h1
    have hsub:(ω - 1)*(ω + 1)=0:=by linear_combination h1
    have hω_eq : ω = -1:=by
     have:=(mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hω_ne1)
     linear_combination this
    have:(-1:ZMod p)^3=1:=hω_eq▸hω3
    have h2:(2:ZMod p)=0:=by linear_combination -this
    have:=(ZMod.natCast_eq_zero_iff 2 p).mp h2
    have:=Nat.le_of_dvd (by decide) this;omega
   have hω2_ne : ω ^ 2≠ω:=by
    intro h
    have : ω * (ω - 1)=0:=by linear_combination h
    have hω_ne0 : ω≠0:=Units.ne_zero _
    exact hω_ne1 (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hω_ne0))
   have hsub:({y₀,ω * y₀,ω ^ 2*y₀} : Finset (ZMod p)) ⊆
    Finset.univ.filter fun y:ZMod p=>y^3=2:=by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    simp only [mem_filter,mem_univ,true_and]
    rcases hy with rfl | rfl | rfl
    · exact hy₀
    · rw [mul_pow,hω3,one_mul,hy₀]
    · rw [mul_pow,← pow_mul,show 2*3=3*2 by ring,pow_mul,hω3,one_pow,one_mul,hy₀]
   have hcard3:({y₀,ω * y₀,ω ^ 2*y₀} : Finset (ZMod p)).card=3:=by
    rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_singleton]
    · simp only [mem_singleton]
      intro h;exact hω2_ne (mul_right_cancel₀ hy₀_ne h.symm)
    · simp only [mem_insert,mem_singleton,not_or]
      refine ⟨fun h=>hω_ne1 (mul_right_cancel₀ hy₀_ne (by simpa using h.symm)),
       fun h=>hω2_ne1 (mul_right_cancel₀ hy₀_ne (by simpa using h.symm))⟩
   exact le_antisymm (cube_roots_card_le_three hp) (hcard3▸Finset.card_le_card (by convert hsub))
 · intro hne
   rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
   intro y _;exact fun hy=>hne ⟨y,hy⟩
structure Eis where
 a:ℤ
 b:ℤ
deriving DecidableEq,Repr
namespace Eis
lemma ext {x y:Eis} (ha:x.a=y.a) (hb:x.b=y.b):x=y:=by
 cases x;cases y;congr
lemma ext_iff {x y:Eis} : x=y↔x.a=y.a∧x.b=y.b:=
 ⟨fun h=>⟨congr_arg Eis.a h,congr_arg Eis.b h⟩,fun ⟨ha,hb⟩=>Eis.ext ha hb⟩
instance:Zero Eis:=⟨⟨0,0⟩⟩
instance:One Eis:=⟨⟨1,0⟩⟩
instance:Add Eis:=⟨fun x y=>⟨x.a+y.a,x.b+y.b⟩⟩
instance:Neg Eis:=⟨fun x=>⟨-x.a,-x.b⟩⟩
instance:Sub Eis:=⟨fun x y=>⟨x.a-y.a,x.b-y.b⟩⟩
instance:Mul Eis:=⟨fun x y=>⟨x.a*y.a-x.b*y.b,x.a*y.b+x.b*y.a-x.b*y.b⟩⟩
@[simp] lemma zero_a:(0:Eis).a=0:=rfl
@[simp] lemma zero_b:(0:Eis).b=0:=rfl
@[simp] lemma one_a:(1:Eis).a=1:=rfl
@[simp] lemma one_b:(1:Eis).b=0:=rfl
@[simp] lemma add_a (x y:Eis):(x+y).a=x.a+y.a:=rfl
@[simp] lemma add_b (x y:Eis):(x+y).b=x.b+y.b:=rfl
@[simp] lemma neg_a (x:Eis):(-x).a=-x.a:=rfl
@[simp] lemma neg_b (x:Eis):(-x).b=-x.b:=rfl
@[simp] lemma sub_a (x y:Eis):(x-y).a=x.a-y.a:=rfl
@[simp] lemma sub_b (x y:Eis):(x-y).b=x.b-y.b:=rfl
@[simp] lemma mul_a (x y:Eis):(x*y).a=x.a*y.a-x.b*y.b:=rfl
@[simp] lemma mul_b (x y:Eis):(x*y).b=x.a*y.b+x.b*y.a-x.b*y.b:=rfl
instance:CommRing Eis where
 add:=(· + ·)
 zero:=0
 neg:=Neg.neg
 sub:=(· - ·)
 mul:=(· * ·)
 one:=1
 nsmul:=nsmulRec
 zsmul:=zsmulRec
 add_assoc:=fun x y z=>by apply Eis.ext <;> simp <;> ring
 zero_add:=fun x=>by apply Eis.ext <;> simp
 add_zero:=fun x=>by apply Eis.ext <;> simp
 add_comm:=fun x y=>by apply Eis.ext <;> simp <;> ring
 neg_add_cancel:=fun x=>by apply Eis.ext <;> simp
 sub_eq_add_neg:=fun x y=>by apply Eis.ext <;> simp <;> ring
 mul_assoc:=fun x y z=>by apply Eis.ext <;> simp <;> ring
 one_mul:=fun x=>by apply Eis.ext <;> simp
 mul_one:=fun x=>by apply Eis.ext <;> simp
 mul_comm:=fun x y=>by apply Eis.ext <;> simp <;> ring
 left_distrib:=fun x y z=>by apply Eis.ext <;> simp <;> ring
 right_distrib:=fun x y z=>by apply Eis.ext <;> simp <;> ring
 zero_mul:=fun x=>by apply Eis.ext <;> simp
 mul_zero:=fun x=>by apply Eis.ext <;> simp
@[simp] lemma natCast_a (n:ℕ):(n:Eis).a=n:=by
 induction n with
 | zero=>rfl
 | succ k ih=>simp [Nat.cast_add,ih]
@[simp] lemma natCast_b (n:ℕ):(n:Eis).b=0:=by
 induction n with
 | zero=>rfl
 | succ k ih=>simp [Nat.cast_add,ih]
@[simp] lemma intCast_a (n:ℤ):(n:Eis).a=n:=by
 cases n with
 | ofNat k=>exact natCast_a k
 | negSucc k=>simp [Int.cast_negSucc,Int.negSucc_eq]
@[simp] lemma intCast_b (n:ℤ):(n:Eis).b=0:=by
 cases n with
 | ofNat k=>exact natCast_b k
 | negSucc k=>simp [Int.cast_negSucc]
def ω : Eis:=⟨0,1⟩
lemma ω_cube : ω ^ 3=1:=by apply Eis.ext <;> decide
lemma ω_sq : ω ^ 2=⟨-1,-1⟩:=by apply Eis.ext <;> decide
lemma ω_sum:(1:Eis) + ω + ω ^ 2=0:=by apply Eis.ext <;> decide
def conj (x:Eis):Eis:=⟨x.a-x.b,-x.b⟩
@[simp] lemma conj_a (x:Eis):(conj x).a=x.a-x.b:=rfl
@[simp] lemma conj_b (x:Eis):(conj x).b=-x.b:=rfl
lemma conj_conj (x:Eis):conj (conj x)=x:=by apply Eis.ext <;> simp
lemma conj_add (x y:Eis):conj (x+y)=conj x+conj y:=by apply Eis.ext <;> simp <;> ring
lemma conj_neg (x:Eis):conj (-x)=-conj x:=by apply Eis.ext <;> simp <;> ring
lemma conj_mul (x y:Eis):conj (x*y)=conj x*conj y:=by apply Eis.ext <;> simp <;> ring
lemma conj_one:conj 1=1:=by apply Eis.ext <;> simp
lemma conj_zero:conj 0=0:=by apply Eis.ext <;> simp
lemma conj_ω : conj ω = ω ^ 2:=by apply Eis.ext <;> decide
def normZ (x:Eis):ℤ:=x.a^2-x.a*x.b+x.b^2
def norm (x:Eis):ℕ:=(normZ x).toNat
lemma normZ_nonneg (x:Eis):0 ≤ normZ x:=by
 unfold normZ;nlinarith [sq_nonneg (2*x.a-x.b),sq_nonneg x.b]
lemma norm_coe (x:Eis):(x.norm:ℤ)=x.normZ:=Int.toNat_of_nonneg (normZ_nonneg x)
lemma mul_conj (x:Eis):x*conj x=(x.normZ:Eis):=by
 apply Eis.ext
 · simp only [mul_a,conj_a,conj_b,intCast_a,normZ];ring
 · simp only [mul_b,conj_a,conj_b,intCast_b];ring
lemma normZ_mul (x y:Eis):normZ (x*y)=normZ x*normZ y:=by
 unfold normZ;simp;ring
lemma norm_mul (x y:Eis):norm (x*y)=norm x*norm y:=by
 have h:((norm (x*y):ℕ):ℤ)=((norm x*norm y:ℕ):ℤ):=by
  rw [Nat.cast_mul,norm_coe,norm_coe,norm_coe,normZ_mul]
 exact_mod_cast h
lemma norm_one:norm 1=1:=by decide
lemma norm_zero:norm 0=0:=by decide
lemma norm_neg (x:Eis):norm (-x)=norm x:=by
 unfold norm normZ;simp
lemma norm_conj (x:Eis):norm (conj x)=norm x:=by
 have h:((norm (conj x):ℕ):ℤ)=((norm x:ℕ):ℤ):=by
  rw [norm_coe,norm_coe];unfold normZ;simp;ring
 exact_mod_cast h
lemma norm_natCast (n:ℕ):norm (n:Eis)=n*n:=by
 have h:((norm (n:Eis):ℕ):ℤ)=((n*n:ℕ):ℤ):=by
  rw [norm_coe];unfold normZ;simp;ring
 exact_mod_cast h
lemma norm_eq_zero_iff (x:Eis):x.norm=0↔x=0:=by
 constructor
 · intro h
   have hz:normZ x=0:=by rw [← norm_coe,h];rfl
   unfold normZ at hz
   have hb:x.b=0:=by nlinarith [sq_nonneg (2*x.a-x.b),sq_nonneg x.b]
   have ha:x.a=0:=by nlinarith
   apply Eis.ext <;> assumption
 · rintro rfl;exact norm_zero
lemma norm_eq_one_iff (x:Eis):x.norm=1↔IsUnit x:=by
 constructor
 · intro h
   have hz:x*conj x=1:=by
    rw [mul_conj,← norm_coe,h];norm_cast
   exact IsUnit.of_mul_eq_one (conj x) hz
 · rintro ⟨u,rfl⟩
   have hmul:norm u.val*norm u.inv=1:=by
    rw [← norm_mul,u.val_inv,norm_one]
   exact Nat.eq_one_of_mul_eq_one_right hmul
lemma norm_eq_one_list (x:Eis) (h:x.norm=1) :
 x=1∨x=-1∨x = ω∨x=-ω∨x = ω ^ 2∨x=-ω ^ 2:=by
 have hz:x.a^2-x.a*x.b+x.b^2=1:=by
  have:=norm_coe x;rw [h] at this;unfold normZ at this;exact this.symm
 have hb2:x.b^2 ≤ 1:=by nlinarith [sq_nonneg (2*x.a-x.b)]
 have ha2:x.a^2 ≤ 1:=by nlinarith [sq_nonneg (2*x.b-x.a)]
 have hb1:-1 ≤ x.b:=by nlinarith
 have hb2':x.b ≤ 1:=by nlinarith
 have ha1:-1 ≤ x.a:=by nlinarith
 have ha2':x.a ≤ 1:=by nlinarith
 have hba:x.b=-1∨x.b=0∨x.b=1:=by omega
 have haa:x.a=-1∨x.a=0∨x.a=1:=by omega
 rcases haa with ha | ha | ha <;> rcases hba with hb | hb | hb <;>
  simp_all [Eis.ext_iff,ω] <;> decide
private lemma exists_nearest_int (n d:ℤ) (hd:0 < d) :
 ∃ q:ℤ,2 * |n-q*d| ≤ d:=by
 let q:=(2*n+d)/(2*d)
 refine ⟨q,?_⟩
 have h2d:0 < 2*d:=by omega
 have hdiv:=Int.mul_ediv_add_emod (2*n+d) (2*d)
 have hrem_lo:0 ≤ (2*n+d)-q*(2*d):=by
  have:=Int.emod_nonneg (2*n+d) h2d.ne'
  dsimp [q] at *;linarith
 have hrem_hi:(2*n+d)-q*(2*d) < 2*d:=by
  have:=Int.emod_lt_of_pos (2*n+d) h2d
  dsimp [q] at *;linarith
 have h1:2*(n-q*d) ≤ d:=by linarith
 have h2:-d ≤ 2*(n-q*d):=by linarith
 have h3 : |2*(n-q*d)| ≤ d:=abs_le.mpr ⟨h2,h1⟩
 rwa [abs_mul,abs_of_pos (by decide:(0:ℤ) < 2)] at h3
lemma exists_div_mod (x y:Eis) (hy:y≠0) :
 ∃ q r:Eis,x=q*y+r∧r.norm < y.norm:=by
 have hd:0 < y.normZ:=by
  have hne:y.norm≠0:=mt (norm_eq_zero_iff y).mp hy
  have:=norm_coe y;omega
 let z:=x*conj y
 obtain ⟨qa,hqa⟩:=exists_nearest_int z.a y.normZ hd
 obtain ⟨qb,hqb⟩:=exists_nearest_int z.b y.normZ hd
 let q:Eis:=⟨qa,qb⟩
 let r:Eis:=x-q*y
 refine ⟨q,r,by ring,?_⟩
 have hrel:r*conj y=⟨z.a-qa*y.normZ,z.b-qb*y.normZ⟩:=by
  have hz:x*conj y=q*(y.normZ:Eis)+⟨z.a-qa*y.normZ,z.b-qb*y.normZ⟩:=by
   apply Eis.ext <;> simp [z,q]
  dsimp [r];rw [sub_mul,mul_assoc,mul_conj,hz];ring
 have hnorm_rel:r.normZ*y.normZ =
  (z.a-qa*y.normZ)^2-(z.a-qa*y.normZ)*(z.b-qb*y.normZ) +
  (z.b-qb*y.normZ)^2:=by
  have:=congr_arg normZ hrel
  rw [normZ_mul,show normZ (conj y)=y.normZ by unfold normZ;simp;ring] at this
  exact this
 have hbound:r.normZ*y.normZ < y.normZ*y.normZ:=by
  set u:=z.a-qa*y.normZ
  set v:=z.b-qb*y.normZ
  have hua:-y.normZ ≤ 2*u∧2*u ≤ y.normZ:=by
   have:=abs_le.mp (show |2*u| ≤ y.normZ by
    rw [abs_mul,abs_of_pos (by decide:(0:ℤ) < 2)];exact hqa)
   exact this
  have hva:-y.normZ ≤ 2*v∧2*v ≤ y.normZ:=by
   have:=abs_le.mp (show |2*v| ≤ y.normZ by
    rw [abs_mul,abs_of_pos (by decide:(0:ℤ) < 2)];exact hqb)
   exact this
  have hu:4*u^2 ≤ y.normZ^2:=by nlinarith
  have hv:4*v^2 ≤ y.normZ^2:=by nlinarith
  have huv:4*(-u*v) ≤ y.normZ^2:=by nlinarith [sq_nonneg (u+v)]
  have h4:4*(r.normZ*y.normZ) ≤ 3*y.normZ^2:=by linarith
  nlinarith
 have hlt:r.normZ < y.normZ:=lt_of_mul_lt_mul_right hbound hd.le
 rw [← norm_coe,← norm_coe] at hlt
 exact_mod_cast hlt
instance:NoZeroDivisors Eis where
 eq_zero_or_eq_zero_of_mul_eq_zero:=by
  intro a b hab
  have hn:a.norm*b.norm=0:=by rw [← norm_mul,hab,norm_zero]
  rcases mul_eq_zero.mp hn with ha | hb
  · exact Or.inl ((norm_eq_zero_iff a).mp ha)
  · exact Or.inr ((norm_eq_zero_iff b).mp hb)
instance:Nontrivial Eis:=⟨⟨0,1,by decide⟩⟩
instance:IsDomain Eis:=NoZeroDivisors.to_isDomain Eis
lemma bezout (x y:Eis):∃ u v d:Eis,d=u*x+v*y∧d ∣ x∧d ∣ y:=by
 have h:∀ n:ℕ,∀ x y:Eis,y.norm=n → ∃ u v d:Eis,d=u*x+v*y∧d ∣ x∧d ∣ y:=by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
   intro x y hy
   by_cases hy0:y=0
   · subst hy0;exact ⟨1,0,x,by ring,dvd_refl x,dvd_zero x⟩
   obtain ⟨q,r,hqr,hlt⟩:=exists_div_mod x y hy0
   obtain ⟨u,v,d,hd,hdy,hdr⟩:=ih r.norm (hy▸hlt) y r rfl
   refine ⟨v,u-v*q,d,?_,?_,hdy⟩
   · rw [hd,show r=x-q*y by linear_combination -hqr];ring
   · rw [hqr];exact dvd_add (dvd_mul_of_dvd_right hdy q) hdr
 exact h y.norm x y rfl
lemma prime_of_irreducible {p:Eis} (hirr:Irreducible p):Prime p:=by
 refine ⟨hirr.ne_zero,hirr.not_isUnit,fun x y hxy => ?_⟩
 by_contra h
 push_neg at h
 obtain ⟨u,v,d,hd,hdp,hdx⟩:=bezout p x
 have hd_unit:IsUnit d:=by
  obtain ⟨c,hc⟩:=hdp
  rcases hirr.isUnit_or_isUnit hc with hdu | hcu
  · exact hdu
  · exfalso;apply h.1
    obtain ⟨u,rfl⟩:=hcu
    have:p ∣ d:=⟨(u⁻¹ : Eisˣ).val,by
     rw [hc,mul_assoc,show u.val*(u⁻¹ : Eisˣ).val=1 from u.val_inv,mul_one]⟩
    exact this.trans hdx
 obtain ⟨w,hw⟩:=hd_unit
 have h1:1=(w⁻¹.val*u)*p+(w⁻¹.val*v)*x:=by
  have:w.val=u*p+v*x:=by simpa [hw] using hd
  calc (1:Eis)=w⁻¹.val*w.val:=by simp
    _ = w⁻¹.val*(u*p+v*x):=by rw [this]
    _ = (w⁻¹.val*u)*p+(w⁻¹.val*v)*x:=by ring
 apply h.2
 have hy:y=(w⁻¹.val*u)*(p*y)+(w⁻¹.val*v)*(x*y):=by
  calc y=1*y:=(one_mul y).symm
    _ = ((w⁻¹.val*u)*p+(w⁻¹.val*v)*x)*y:=by rw [← h1]
    _ = (w⁻¹.val*u)*(p*y)+(w⁻¹.val*v)*(x*y):=by ring
 rw [hy]
 exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right p y) _) (dvd_mul_of_dvd_right hxy _)
lemma irreducible_of_norm_prime {p:Eis} (hp:p.norm.Prime):Irreducible p:=by
 refine ⟨fun hu => ?_,fun a b hab => ?_⟩
 · have h1:=(norm_eq_one_iff p).mpr hu;have h2:=hp.two_le;omega
 · have hmul:a.norm*b.norm=p.norm:=by rw [← norm_mul,← hab]
   rcases hp.eq_one_or_self_of_dvd a.norm ⟨b.norm,hmul.symm⟩ with ha | ha
   · exact Or.inl ((norm_eq_one_iff a).mp ha)
   · have hb:b.norm=1:=by
      have h1:p.norm*b.norm=p.norm*1:=by
       calc p.norm*b.norm=a.norm*b.norm:=by rw [ha]
         _ = p.norm:=hmul
         _ = p.norm*1:=(mul_one _).symm
      exact mul_left_cancel₀ hp.ne_zero h1
     exact Or.inr ((norm_eq_one_iff b).mp hb)
def isPrimary (x:Eis):Prop:=x.a % 3=1∧x.b % 3=0
lemma isPrimary_one:isPrimary 1:=by unfold isPrimary;simp
lemma isPrimary_ne_zero {x:Eis} (hx:isPrimary x):x≠0:=by
 intro h;subst h;simp [isPrimary] at hx
lemma isPrimary_mul {x y:Eis} (hx:isPrimary x) (hy:isPrimary y):isPrimary (x*y):=by
 unfold isPrimary at *;simp only [mul_a,mul_b]
 constructor
 · rw [Int.sub_emod,Int.mul_emod x.a y.a,Int.mul_emod x.b y.b,hx.1,hy.1,hx.2,hy.2];norm_num
 · rw [Int.sub_emod,Int.add_emod,Int.mul_emod x.a y.b,Int.mul_emod x.b y.a,Int.mul_emod x.b y.b,
    hx.1,hy.1,hx.2,hy.2];norm_num
lemma isPrimary_conj {x:Eis} (hx:isPrimary x):isPrimary (conj x):=by
 unfold isPrimary at *;simp only [conj_a,conj_b]
 constructor
 · rw [Int.sub_emod,hx.1,hx.2];norm_num
 · omega
lemma isPrimary_pow {x:Eis} (hx:isPrimary x) (k:ℕ):isPrimary (x^k):=by
 induction k with
 | zero=>simpa using isPrimary_one
 | succ k ih=>rw [pow_succ];exact isPrimary_mul ih hx
lemma isPrimary_unit_eq_one {u:Eis} (hp:isPrimary u) (hu:IsUnit u):u=1:=by
 rcases norm_eq_one_list u ((norm_eq_one_iff u).mpr hu) with
  rfl | rfl | rfl | rfl | rfl | rfl
 · rfl
 · exfalso;unfold isPrimary at hp;simp at hp
 · exfalso;unfold isPrimary at hp;simp [ω] at hp
 · exfalso;unfold isPrimary at hp;simp [ω] at hp
 · exfalso;unfold isPrimary at hp;simp [ω_sq] at hp
 · exfalso;unfold isPrimary at hp;simp [ω_sq] at hp
lemma isPrimary_of_associated {x y:Eis} (hx:isPrimary x) (hy:isPrimary y)
 (hxy:Associated x y):x=y:=by
 obtain ⟨u,hu⟩:=hxy
 have hu_prim:isPrimary u.val:=by
  have ha:=hx.1;have hb:=hx.2
  have hya:=hy.1;have hyb:=hy.2
  rw [← hu] at hya hyb
  simp only [mul_a,mul_b] at hya hyb
  have hma:(x.a*u.val.a-x.b*u.val.b) % 3=u.val.a % 3:=by
   rw [Int.sub_emod,Int.mul_emod x.a u.val.a,Int.mul_emod x.b u.val.b,ha,hb];simp
  have hmb:(x.a*u.val.b+x.b*u.val.a-x.b*u.val.b) % 3=u.val.b % 3:=by
   rw [Int.sub_emod,Int.add_emod,Int.mul_emod x.a u.val.b,Int.mul_emod x.b u.val.a,
    Int.mul_emod x.b u.val.b,ha,hb];simp
  rw [hma] at hya;rw [hmb] at hyb
  exact ⟨hya,hyb⟩
 rw [isPrimary_unit_eq_one hu_prim u.isUnit,mul_one] at hu
 exact hu
lemma norm_mod_three_of_isPrimary {x:Eis} (hx:isPrimary x):x.norm % 3=1:=by
 have hz:x.normZ % 3=1:=by
  unfold normZ
  rw [Int.add_emod,Int.sub_emod,sq,sq,Int.mul_emod x.a x.a,Int.mul_emod x.a x.b,
   Int.mul_emod x.b x.b,hx.1,hx.2]
  norm_num
 have h:(x.norm:ℤ) % 3=1:=by rw [norm_coe];exact hz
 exact_mod_cast h
lemma exists_primary_assoc {x:Eis} (h3:¬ 3 ∣ x.norm) :
 ∃ u:Eis,IsUnit u∧isPrimary (u*x):=by
 have hmod:x.normZ % 3≠0:=by
  intro h0;apply h3
  have:(x.norm:ℤ) % 3=0:=by rw [norm_coe];exact h0
  exact Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero this)
 have hnorm_mod:x.normZ % 3=(x.a % 3*(x.a % 3)-x.a % 3*(x.b % 3)+x.b % 3*(x.b % 3)) % 3:=by
  unfold normZ
  rw [sq,sq]
  simp only [Int.add_emod,Int.sub_emod,Int.mul_emod,Int.emod_emod]
 have ha0:=Int.emod_nonneg x.a (by decide:(3:ℤ)≠0)
 have ha3:=Int.emod_lt_of_pos x.a (by decide:(0:ℤ) < 3)
 have hb0:=Int.emod_nonneg x.b (by decide:(3:ℤ)≠0)
 have hb3:=Int.emod_lt_of_pos x.b (by decide:(0:ℤ) < 3)
 have hma (u:Eis):(u*x).a % 3=(u.a % 3*(x.a % 3)-u.b % 3*(x.b % 3)) % 3:=by
  simp only [mul_a,Int.sub_emod,Int.mul_emod,Int.emod_emod]
 have hmb (u:Eis):(u*x).b % 3=(u.a % 3*(x.b % 3)+u.b % 3*(x.a % 3)-u.b % 3*(x.b % 3)) % 3:=by
  simp only [mul_b,Int.sub_emod,Int.add_emod,Int.mul_emod,Int.emod_emod]
 have ha_cases:x.a % 3=0∨x.a % 3=1∨x.a % 3=2:=by omega
 have hb_cases:x.b % 3=0∨x.b % 3=1∨x.b % 3=2:=by omega
 rcases ha_cases with ha | ha | ha <;> rcases hb_cases with hb | hb | hb
 · exfalso;apply hmod;rw [hnorm_mod,ha,hb];norm_num
 · exact ⟨ω ^ 2,(norm_eq_one_iff _).mp (by decide),by unfold isPrimary;rw [hma,hmb,ha,hb];norm_num [ω_sq]⟩
 · exact ⟨-ω ^ 2,((norm_eq_one_iff _).mp (by decide)).neg,by unfold isPrimary;rw [hma,hmb,ha,hb];norm_num [ω_sq]⟩
 · exact ⟨1,isUnit_one,by unfold isPrimary;rw [hma,hmb,ha,hb];norm_num⟩
 · exact ⟨-ω,((norm_eq_one_iff _).mp (by decide)).neg,by unfold isPrimary;rw [hma,hmb,ha,hb];norm_num [ω]⟩
 · exfalso;apply hmod;rw [hnorm_mod,ha,hb];norm_num
 · exact ⟨-1,isUnit_one.neg,by unfold isPrimary;rw [hma,hmb,ha,hb];norm_num⟩
 · exfalso;apply hmod;rw [hnorm_mod,ha,hb];norm_num
 · exact ⟨ω,(norm_eq_one_iff _).mp (by decide),by unfold isPrimary;rw [hma,hmb,ha,hb];norm_num [ω]⟩
lemma isPrimary_dvd_of_primary {x y:Eis} (hx:isPrimary x) (hy:isPrimary y) (h:x ∣ y) :
 ∃ z:Eis,isPrimary z∧y=x*z:=by
 obtain ⟨z,hz⟩:=h
 refine ⟨z,?_,hz⟩
 have hya:=hy.1;have hyb:=hy.2
 rw [hz] at hya hyb
 simp only [mul_a,mul_b] at hya hyb
 have hma:(x.a*z.a-x.b*z.b) % 3=z.a % 3:=by
  rw [Int.sub_emod,Int.mul_emod x.a z.a,Int.mul_emod x.b z.b,hx.1,hx.2];simp
 have hmb:(x.a*z.b+x.b*z.a-x.b*z.b) % 3=z.b % 3:=by
  rw [Int.sub_emod,Int.add_emod,Int.mul_emod x.a z.b,Int.mul_emod x.b z.a,
   Int.mul_emod x.b z.b,hx.1,hx.2];simp
 rw [hma] at hya;rw [hmb] at hyb
 exact ⟨hya,hyb⟩
lemma exists_primary_factor_of_nonunit {x:Eis} (hx:isPrimary x) (hnu:¬ IsUnit x) :
 ∃ π : Eis,isPrimary π∧Irreducible π∧π ∣ x:=by
 have h:∀ n:ℕ,∀ x:Eis,x.norm=n → isPrimary x → ¬ IsUnit x →
  ∃ π : Eis,isPrimary π∧Irreducible π∧π ∣ x:=by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
   intro x hn hx hnu
   by_cases hi:Irreducible x
   · exact ⟨x,hx,hi,dvd_refl x⟩
   · have hx0:x≠0:=isPrimary_ne_zero hx
     have hfact:∃ a b:Eis,x=a*b∧¬ IsUnit a∧¬ IsUnit b:=by
      by_contra hall;push_neg at hall
      apply hi;refine ⟨hnu,fun a b hab => ?_⟩
      by_cases ha:IsUnit a
      · exact Or.inl ha
      · exact Or.inr (hall a b hab ha)
     obtain ⟨a,b,hab,hau,hbu⟩:=hfact
     have h3a:¬ 3 ∣ a.norm:=by
      intro h3;have:=norm_mod_three_of_isPrimary hx
      have:3 ∣ x.norm:=by rw [hab,norm_mul];exact dvd_mul_of_dvd_left h3 b.norm
      omega
     obtain ⟨u,hu,hua⟩:=exists_primary_assoc h3a
     have hua_nu:¬ IsUnit (u*a):=fun h=>hau (isUnit_of_mul_isUnit_right h)
     have hna_pos:1 < (u*a).norm:=by
      have h0:(u*a).norm≠0:=mt (norm_eq_zero_iff _).mp (isPrimary_ne_zero hua)
      have h1:(u*a).norm≠1:=mt (norm_eq_one_iff _).mp hua_nu
      omega
     have hnb_pos:1 < b.norm:=by
      have h0:b.norm≠0:=mt (norm_eq_zero_iff _).mp (fun h0=>hx0 (by rw [hab,h0,mul_zero]))
      have h1:b.norm≠1:=mt (norm_eq_one_iff _).mp hbu
      omega
     have hnorm_u:u.norm=1:=(norm_eq_one_iff u).mpr hu
     have hlt:(u*a).norm < n:=by
      rw [← hn,hab,norm_mul,norm_mul,hnorm_u,one_mul]
      have heq_a:(u*a).norm=a.norm:=by rw [norm_mul,hnorm_u,one_mul]
      exact lt_mul_of_one_lt_right (by rw [heq_a] at hna_pos;omega) hnb_pos
     obtain ⟨π,hπp,hπi,hπd⟩:=ih (u*a).norm hlt (u*a) rfl hua hua_nu
     refine ⟨π,hπp,hπi,?_⟩
     obtain ⟨w,hw⟩:=hu
     have ha_dvd:u*a ∣ x:=⟨(w⁻¹ : Eisˣ).val*b,by
      rw [hab,← hw]
      symm
      calc w.val*a*((w⁻¹ : Eisˣ).val*b)=(w.val*(w⁻¹ : Eisˣ).val)*(a*b):=by ring
        _ = a*b:=by simp⟩
     exact hπd.trans ha_dvd
 exact h x.norm x rfl hx hnu
noncomputable def ωC:ℂ:=-1/2+(Real.sqrt 3/2)*Complex.I
lemma ωC_sq : ωC^2=-1/2-(Real.sqrt 3/2)*Complex.I:=by
 unfold ωC
 have h3:(Real.sqrt 3:ℂ)^2=3:=by
  norm_cast;exact Real.sq_sqrt (by norm_num)
 ring_nf
 rw [Complex.I_sq,h3]
 ring
lemma ωC_cube : ωC^3=1:=by
 rw [pow_succ,ωC_sq];unfold ωC
 have h3:(Real.sqrt 3:ℂ)^2=3:=by
  norm_cast;exact Real.sq_sqrt (by norm_num)
 ring_nf
 rw [Complex.I_sq,h3]
 ring
lemma ωC_sum:(1:ℂ) + ωC + ωC^2=0:=by
 rw [ωC_sq];unfold ωC;ring
lemma ωC_conj:starRingEnd ℂ ωC = ωC^2:=by
 rw [ωC_sq];unfold ωC
 simp only [map_add,map_div₀,map_neg,map_one,map_ofNat,map_mul,
  Complex.conj_ofReal,Complex.conj_I]
 ring
lemma ωC_norm:‖ωC‖=1:=by
 have hsq:‖ωC‖^2=1:=by
  rw [Complex.sq_norm,Complex.normSq_apply]
  unfold ωC
  have h3:Real.sqrt 3*Real.sqrt 3=3:=Real.mul_self_sqrt (by norm_num)
  simp [Complex.add_re,Complex.add_im]
  linarith
 nlinarith [norm_nonneg ωC]
lemma ωC_ne_one : ωC≠1:=by
 intro h
 have:=congr_arg Complex.re h
 unfold ωC at this
 simp at this
 norm_num at this
lemma ωC_sq_ne_one : ωC^2≠1:=by
 intro h
 have:=congr_arg Complex.re h
 rw [ωC_sq] at this
 simp at this
 norm_num at this
noncomputable def chi (x:Eis):ℂ:=
 match x.a % 2,x.b % 2 with
 | 1,0=>1
 | 0,1 => ωC
 | 1,1 => ωC^2
 | _,_=>0
lemma chi_eq_of_mod2 {x y:Eis} (ha:x.a % 2=y.a % 2) (hb:x.b % 2=y.b % 2) :
 chi x=chi y:=by
 unfold chi;rw [ha,hb]
lemma chi_one:chi 1=1:=by unfold chi;simp
lemma chi_neg (x:Eis):chi (-x)=chi x:=by
 apply chi_eq_of_mod2 <;> simp <;> omega
lemma chi_mul (x y:Eis):chi (x*y)=chi x*chi y:=by
 have ha1:=Int.emod_nonneg x.a (by decide:(2:ℤ)≠0)
 have ha2:=Int.emod_lt_of_pos x.a (by decide:(0:ℤ) < 2)
 have hb1:=Int.emod_nonneg x.b (by decide:(2:ℤ)≠0)
 have hb2:=Int.emod_lt_of_pos x.b (by decide:(0:ℤ) < 2)
 have hc1:=Int.emod_nonneg y.a (by decide:(2:ℤ)≠0)
 have hc2:=Int.emod_lt_of_pos y.a (by decide:(0:ℤ) < 2)
 have hd1:=Int.emod_nonneg y.b (by decide:(2:ℤ)≠0)
 have hd2:=Int.emod_lt_of_pos y.b (by decide:(0:ℤ) < 2)
 unfold chi
 simp only [mul_a,mul_b]
 have hx:x.a % 2=0∨x.a % 2=1:=by omega
 have hy:x.b % 2=0∨x.b % 2=1:=by omega
 have hz:y.a % 2=0∨y.a % 2=1:=by omega
 have hw:y.b % 2=0∨y.b % 2=1:=by omega
 have hm1:(x.a*y.a-x.b*y.b) % 2=(x.a % 2*(y.a % 2)+x.b % 2*(y.b % 2)) % 2:=by
  simp only [Int.sub_emod,Int.add_emod,Int.mul_emod,Int.emod_emod]
  omega
 have hm2:(x.a*y.b+x.b*y.a-x.b*y.b) % 2 =
  (x.a % 2*(y.b % 2)+x.b % 2*(y.a % 2)+x.b % 2*(y.b % 2)) % 2:=by
  simp only [Int.sub_emod,Int.add_emod,Int.mul_emod,Int.emod_emod]
  omega
 rw [hm1,hm2]
 rcases hx with hx | hx <;> rcases hy with hy | hy <;>
  rcases hz with hz | hz <;> rcases hw with hw | hw <;>
  simp only [hx,hy,hz,hw] <;> norm_num <;>
  first
  | rfl
  | (rw [← pow_two];done)
  | linear_combination ωC_cube
  | linear_combination -ωC_cube
  | linear_combination -ωC * ωC_cube
  | linear_combination ωC * ωC_cube
lemma chi_conj (x:Eis):chi (conj x)=starRingEnd ℂ (chi x):=by
 have ha1:=Int.emod_nonneg x.a (by decide:(2:ℤ)≠0)
 have ha2:=Int.emod_lt_of_pos x.a (by decide:(0:ℤ) < 2)
 have hb1:=Int.emod_nonneg x.b (by decide:(2:ℤ)≠0)
 have hb2:=Int.emod_lt_of_pos x.b (by decide:(0:ℤ) < 2)
 unfold chi;simp only [conj_a,conj_b]
 have hx:x.a % 2=0∨x.a % 2=1:=by omega
 have hy:x.b % 2=0∨x.b % 2=1:=by omega
 have hm1:(x.a-x.b) % 2=(x.a % 2+x.b % 2) % 2:=by omega
 have hm2:(-x.b) % 2=x.b % 2:=by omega
 rw [hm1,hm2]
 rcases hx with hx | hx <;> rcases hy with hy | hy <;>
  simp only [hx,hy] <;> norm_num
 · exact ωC_conj.symm
 · rw [ωC_conj,show (ωC^2)^2 = ωC^3 * ωC by ring,ωC_cube,one_mul]
lemma norm_chi_le_one (x:Eis):‖chi x‖ ≤ 1:=by
 have ha:=Int.emod_nonneg x.a (by decide:(2:ℤ)≠0)
 have ha2:=Int.emod_lt_of_pos x.a (by decide:(0:ℤ) < 2)
 have hb:=Int.emod_nonneg x.b (by decide:(2:ℤ)≠0)
 have hb2:=Int.emod_lt_of_pos x.b (by decide:(0:ℤ) < 2)
 unfold chi
 have hx:x.a % 2=0∨x.a % 2=1:=by omega
 have hy:x.b % 2=0∨x.b % 2=1:=by omega
 rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx,hy,ωC_norm]
lemma chi_eq_zero_iff_even (x:Eis):chi x=0↔(2:Eis) ∣ x:=by
 have hdvd:(2:Eis) ∣ x↔x.a % 2=0∧x.b % 2=0:=by
  constructor
  · rintro ⟨y,hy⟩;rw [hy];simp only [mul_a,mul_b,show (2:Eis).a=2 by rfl,show (2:Eis).b=0 by rfl];omega
  · rintro ⟨ha,hb⟩;exact ⟨⟨x.a/2,x.b/2⟩,by apply Eis.ext <;> simp only [mul_a,mul_b,show (2:Eis).a=2 by rfl,show (2:Eis).b=0 by rfl] <;> omega⟩
 rw [hdvd]
 have ha:=Int.emod_nonneg x.a (by decide:(2:ℤ)≠0)
 have ha2:=Int.emod_lt_of_pos x.a (by decide:(0:ℤ) < 2)
 have hb:=Int.emod_nonneg x.b (by decide:(2:ℤ)≠0)
 have hb2:=Int.emod_lt_of_pos x.b (by decide:(0:ℤ) < 2)
 unfold chi
 have hx:x.a % 2=0∨x.a % 2=1:=by omega
 have hy:x.b % 2=0∨x.b % 2=1:=by omega
 have hω0 : ωC≠0:=by intro h;have h1:=ωC_norm;rw [h,_root_.norm_zero] at h1;norm_num at h1
 rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx,hy,hω0]
lemma chi_pow_eq (x:Eis) (k:ℕ):chi (x^k)=chi x^k:=by
 induction k with
 | zero=>simp [chi_one]
 | succ k ih=>rw [pow_succ,chi_mul,ih,pow_succ]
noncomputable def toC:Eis →+* ℂ where
 toFun x:=(x.a:ℂ)+(x.b:ℂ) * ωC
 map_one':=by simp
 map_zero':=by simp
 map_add' x y:=by simp;ring
 map_mul' x y:=by
  simp only [mul_a,mul_b,Int.cast_sub,Int.cast_add,Int.cast_mul]
  linear_combination -((x.b:ℂ)*(y.b:ℂ)) * ωC_sum
lemma toC_conj (x:Eis):toC (conj x)=starRingEnd ℂ (toC x):=by
 simp only [toC,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,conj_a,conj_b,
  Int.cast_sub,Int.cast_neg,map_add,map_mul,map_intCast,ωC_conj]
 linear_combination -(x.b:ℂ) * ωC_sum
lemma normSq_toC (x:Eis):Complex.normSq (toC x)=(x.norm:ℝ):=by
 have h:toC x*starRingEnd ℂ (toC x)=(x.norm:ℂ):=by
  rw [← toC_conj,← map_mul,mul_conj,← norm_coe]
  simp [toC]
 rw [Complex.mul_conj] at h
 exact_mod_cast h
theorem cubic_reciprocity_two {p:ℕ} (hp:p.Prime) (hmod:p % 3=1) :
 ∃ π : Eis,isPrimary π∧π.norm=p∧(p:Eis) = π * conj π∧π≠conj π ∧
  (chi π = 1↔∃ y:ZMod p,y^3=2):=by
 haveI:Fact p.Prime:=⟨hp⟩
 have hp_pos:0 < p:=hp.pos
 have h5:5 ≤ p:=by
  have h2:=hp.two_le
  have h4:p≠4:=fun h=>by subst h;exact absurd hp (by decide)
  omega
 obtain ⟨g,hg⟩:=IsCyclic.exists_generator (α:=(ZMod p)ˣ)
 have hord:orderOf g=p-1:=by
  have hcard:Nat.card (ZMod p)ˣ = p-1:=by
   rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp]
  rw [orderOf_eq_card_of_forall_mem_zpowers hg,hcard]
 have hpow_surj (x:ZMod p) (hx:x≠0):∃ k:ℕ,k < p-1∧((g^k:(ZMod p)ˣ):ZMod p)=x:=by
  let u:(ZMod p)ˣ:=Units.mk0 x hx
  obtain ⟨m,hm⟩:=hg u
  let k:=(m % (p-1:ℤ)).toNat
  have hpos:(0:ℤ) < p-1:=by omega
  refine ⟨k,?_,?_⟩
  · have:=Int.emod_lt_of_pos m hpos
    have:=Int.emod_nonneg m hpos.ne'
    omega
  · have hk:(k:ℤ)=m % (p-1:ℤ):=Int.toNat_of_nonneg (Int.emod_nonneg m hpos.ne')
    have hgk:g^k=u:=by
     have h1:g^(k:ℤ)=g^m:=by
      rw [hk,show ((p:ℤ)-1)=(orderOf g:ℤ) by rw [hord,Int.natCast_sub (by omega:1 ≤ p)];simp,
       zpow_mod_orderOf]
     rw [zpow_natCast] at h1
     exact h1.trans hm
    exact congr_arg Units.val hgk
 let ψ : ZMod p → Eis:=fun x =>
  if hx:x=0 then 0 else ω ^ ((Classical.choose (hpow_surj x hx)) % 3)
 have hψ_zero : ψ 0=0:=by simp [ψ]
 have hψ_pow_eq (k:ℕ) : ψ ((g^k:(ZMod p)ˣ):ZMod p) = ω ^ (k % 3):=by
  have hne:((g^k:(ZMod p)ˣ):ZMod p)≠0:=Units.ne_zero _
  simp only [ψ,dif_neg hne]
  set j:=Classical.choose (hpow_surj _ hne)
  have hj:=(Classical.choose_spec (hpow_surj _ hne)).2
  have hu:g^j=g^k:=Units.ext hj
  have hdvd:((p-1:ℕ):ℤ) ∣ ((j:ℤ)-(k:ℤ)):=by
   have:g^((j:ℤ)-(k:ℤ))=1:=by
    rw [zpow_sub,zpow_natCast,zpow_natCast,hu,mul_inv_cancel]
   have:=orderOf_dvd_iff_zpow_eq_one.mpr this
   rwa [hord] at this
  have h3:(3:ℤ) ∣ ((j:ℤ)-(k:ℤ)):=
   dvd_trans (by
    have:(3:ℕ) ∣ (p-1):=by omega
    exact_mod_cast this) hdvd
  have hmod3:j % 3=k % 3:=by omega
  rw [hmod3]
 have hψ_one : ψ 1=1:=by
  have:=hψ_pow_eq 0;simpa using this
 have hψ_mul (x y:ZMod p) : ψ (x*y) = ψ x * ψ y:=by
  by_cases hx:x=0
  · simp [hx,hψ_zero]
  by_cases hy:y=0
  · simp [hy,hψ_zero]
  obtain ⟨k,_,hk⟩:=hpow_surj x hx
  obtain ⟨m,_,hm⟩:=hpow_surj y hy
  rw [← hk,← hm,← Units.val_mul,← pow_add,hψ_pow_eq,hψ_pow_eq,hψ_pow_eq,← pow_add]
  have hω : ∀ n:ℕ,ω ^ n = ω ^ (n % 3):=by
   intro n
   have hdiv:=(Nat.div_add_mod n 3).symm
   calc ω ^ n = ω ^ (3*(n/3)+n % 3):=congr_arg (ω ^ ·) hdiv
     _ = (ω ^ 3)^(n/3) * ω ^ (n % 3):=by rw [pow_add,pow_mul]
     _ = ω ^ (n % 3):=by rw [ω_cube,one_pow,one_mul]
  calc ω ^ ((k+m) % 3) = ω ^ (k+m):=(hω (k+m)).symm
    _ = ω ^ ((k+m) % 3):=hω (k+m)
    _ = ω ^ ((k % 3+m % 3) % 3):=by rw [Nat.add_mod]
    _ = ω ^ (k % 3+m % 3):=(hω (k % 3+m % 3)).symm
 have hψ_conj (x:ZMod p):conj (ψ x) = ψ x^2:=by
  by_cases hx:x=0
  · simp [hx,hψ_zero,conj_zero]
  obtain ⟨k,_,hk⟩:=hpow_surj x hx
  rw [← hk,hψ_pow_eq]
  have:k % 3=0∨k % 3=1∨k % 3=2:=by omega
  rcases this with h | h | h <;> rw [h]
  · simp [conj_one]
  · simp [conj_ω]
  · rw [pow_two,conj_mul,conj_ω];apply Eis.ext <;> decide
 have hψ_mul_conj (x:ZMod p) (hx:x≠0) : ψ x*conj (ψ x)=1:=by
  rw [hψ_conj,show ψ x * ψ x^2 = ψ x^3 by ring]
  obtain ⟨k,_,hk⟩:=hpow_surj x hx
  rw [← hk,hψ_pow_eq,← pow_mul,Nat.mul_comm,pow_mul,ω_cube,one_pow]
 have hψ_inv (x:ZMod p) : ψ x⁻¹ = conj (ψ x):=by
  by_cases hx:x=0
  · simp [hx,hψ_zero,conj_zero]
  have h:=hψ_mul x x⁻¹
  rw [mul_inv_cancel₀ hx,hψ_one] at h
  calc ψ x⁻¹ = ψ x⁻¹ * (ψ x*conj (ψ x)):=by rw [hψ_mul_conj x hx,mul_one]
    _ = (ψ x * ψ x⁻¹)*conj (ψ x):=by ring
    _ = conj (ψ x):=by rw [← h,one_mul]
 have hψ_neg_one : ψ (-1)=1:=by
  have h2 : ψ (-1) = ψ ((g^((p-1)/2):(ZMod p)ˣ):ZMod p):=by
   congr 1
   have hsq:((g^((p-1)/2):(ZMod p)ˣ):ZMod p)^2=1:=by
    change (((g^((p-1)/2):(ZMod p)ˣ)^2:(ZMod p)ˣ):ZMod p)=1
    rw [← pow_mul,show (p-1)/2*2=p-1 by
     have hodd:p % 2=1:=(hp.eq_two_or_odd).resolve_left (by omega)
     omega,← hord,pow_orderOf_eq_one,Units.val_one]
   have hne1:((g^((p-1)/2):(ZMod p)ˣ):ZMod p)≠1:=by
    intro he
    have hd:=orderOf_dvd_of_pow_eq_one (Units.ext he)
    rw [hord] at hd
    have:=Nat.le_of_dvd (by omega:0 < (p-1)/2) hd;omega
   have hsub:(((g^((p-1)/2):(ZMod p)ˣ):ZMod p)-1) *
    (((g^((p-1)/2):(ZMod p)ˣ):ZMod p)+1)=0:=by linear_combination hsq
   have:=(mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)
   linear_combination -this
  rw [h2,hψ_pow_eq]
  have hdiv3:3 ∣ (p-1)/2:=by
   have hodd:p % 2=1:=(hp.eq_two_or_odd).resolve_left (by omega)
   omega
  rw [Nat.mod_eq_zero_of_dvd hdiv3,pow_zero]
 have hψ_eq_one_iff (x:ZMod p) (hx:x≠0) : ψ x=1↔∃ y:ZMod p,y^3=x:=by
  constructor
  · intro h1
    obtain ⟨k,_,hk⟩:=hpow_surj x hx
    rw [← hk,hψ_pow_eq] at h1
    have hk3:k % 3=0:=by
     have:k % 3=0∨k % 3=1∨k % 3=2:=by omega
     rcases this with h | h | h
     · exact h
     · exfalso;rw [h] at h1;exact absurd (congr_arg Eis.a h1) (by decide)
     · exfalso;rw [h,ω_sq] at h1;exact absurd (congr_arg Eis.a h1) (by decide)
    refine ⟨((g^(k/3):(ZMod p)ˣ):ZMod p),?_⟩
    change (((g^(k/3):(ZMod p)ˣ)^3:(ZMod p)ˣ):ZMod p)=x
    rw [← pow_mul,show k/3*3=k by omega,hk]
  · rintro ⟨y,rfl⟩
    rw [show y^3=y*y*y by ring,hψ_mul,hψ_mul]
    have hy:y≠0:=by rintro rfl;simp at hx
    obtain ⟨k,_,hk⟩:=hpow_surj y hy
    rw [← hk,hψ_pow_eq,show ω ^ (k % 3) * ω ^ (k % 3) * ω ^ (k % 3)=(ω ^ (k % 3))^3 by ring,
     ← pow_mul,Nat.mul_comm,pow_mul,ω_cube,one_pow]
 have hψ_sum_zero:∑ x:ZMod p,ψ x=0:=by
  have hinv:(g:ZMod p)≠0:=Units.ne_zero g
  have hg_ne1 : ψ (g:ZMod p)≠1:=by
   have:=hψ_pow_eq 1;simp at this;rw [this];intro h;exact absurd (congr_arg Eis.a h) (by decide)
  have hshift : ψ (g:ZMod p) * ∑ x:ZMod p,ψ x = ∑ x:ZMod p,ψ x:=by
   rw [Finset.mul_sum]
   refine Finset.sum_bij (fun x _=>(g:ZMod p)*x) (fun _ _=>mem_univ _)
    (fun a _ b _ h=>mul_left_cancel₀ hinv h)
    (fun y _=>⟨((g⁻¹ : (ZMod p)ˣ):ZMod p)*y,mem_univ _,by
     rw [← mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]⟩)
    (fun x _=>(hψ_mul (g:ZMod p) x).symm)
  have:(ψ (g:ZMod p)-1) * ∑ x:ZMod p,ψ x=0:=by linear_combination hshift
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hg_ne1)
 have hψ2_sum_zero:∑ x:ZMod p,ψ x^2=0:=by
  have:∑ x:ZMod p,ψ x^2=conj (∑ x:ZMod p,ψ x):=by
   have hconj_sum:∀ (s:Finset (ZMod p)),conj (∑ x∈s,ψ x) = ∑ x∈s,conj (ψ x):=by
    intro s;induction s using Finset.cons_induction with
    | empty=>simp [conj_zero]
    | cons a s ha ih=>simp only [Finset.sum_cons,conj_add,ih]
   rw [hconj_sum];exact Finset.sum_congr rfl fun x _=>(hψ_conj x).symm
  rw [this,hψ_sum_zero,conj_zero]
 let J:Eis:=∑ x:ZMod p,ψ x * ψ (1-x)
 have hconv (m:ZMod p):∑ x:ZMod p,ψ x * ψ (m-x)=J*conj (ψ m):=by
  by_cases hm:m=0
  · subst hm
    simp only [zero_sub,hψ_zero,conj_zero,mul_zero]
    have:∀ x:ZMod p,ψ x * ψ (-x) = ψ x^2:=by
     intro x;rw [show -x=(-1)*x by ring,hψ_mul,hψ_neg_one,one_mul,pow_two]
    simp_rw [this];exact hψ2_sum_zero
  · have h1:∑ x:ZMod p,ψ x * ψ (m-x) = ψ m^2*J:=by
     rw [Finset.mul_sum]
     refine Finset.sum_bij (fun x _=>m⁻¹ * x) (fun _ _=>mem_univ _)
      (fun a _ b _ h=>mul_left_cancel₀ (inv_ne_zero hm) h)
      (fun y _=>⟨m*y,mem_univ _,by simp [mul_assoc,hm]⟩) ?_
     intro x _
     have hx1:m*(m⁻¹ * x)=x:=by simp [← mul_assoc,hm]
     have hx2:m*(1-m⁻¹ * x)=m-x:=by rw [mul_sub,mul_one,hx1]
     have heq1 : ψ x = ψ m * ψ (m⁻¹ * x):=by conv_lhs=>rw [← hx1];exact hψ_mul m (m⁻¹ * x)
     have heq2 : ψ (m-x) = ψ m * ψ (1-m⁻¹ * x):=by conv_lhs=>rw [← hx2];exact hψ_mul m (1-m⁻¹ * x)
     rw [heq1,heq2];ring
    rw [h1,hψ_conj,mul_comm]
 let ζ : ℂ:=Complex.exp (2*Real.pi*Complex.I/p)
 have hζ_pow (a b:ZMod p) : ζ ^ a.val * ζ ^ b.val = ζ ^ (a+b).val:=by
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add]
  have hdiv:((a.val+b.val:ℕ):ℤ)=(a+b).val+p*((a.val+b.val)/p):=by
   rw [ZMod.val_add];exact_mod_cast (Nat.mod_add_div (a.val+b.val) p).symm
  have hcast:((a.val:ℂ)+(b.val:ℂ))=((a+b).val:ℂ)+(p:ℂ)*(((a.val+b.val)/p:ℕ):ℂ):=by
   exact_mod_cast hdiv
  have heq:(a.val:ℂ)*(2*Real.pi*Complex.I/p) +
   (b.val:ℂ)*(2*Real.pi*Complex.I/p) =
   ((a+b).val:ℂ)*(2*Real.pi*Complex.I/p) +
   (((a.val+b.val)/p:ℕ):ℂ)*(2*Real.pi*Complex.I):=by
   have hpC:(p:ℂ)≠0:=Nat.cast_ne_zero.mpr hp.ne_zero
   field_simp [hpC]
   exact hcast
  rw [heq,Complex.exp_add,Complex.exp_nat_mul_two_pi_mul_I,mul_one]
 have hζ_sum (m:ZMod p):∑ x:ZMod p,ζ ^ (m*x).val=if m=0 then (p:ℂ) else 0:=by
  by_cases hm:m=0
  · simp [hm]
  · simp only [if_neg hm]
    have hζm_ne : ζ ^ m.val≠1:=by
     dsimp [ζ]
     rw [← Complex.exp_nat_mul,Complex.exp_eq_one_iff]
     rintro ⟨k,hk⟩
     have hpi:(2*Real.pi*Complex.I:ℂ)≠0:=by
      simp [Real.pi_ne_zero,Complex.I_ne_zero]
     have hpC:(p:ℂ)≠0:=Nat.cast_ne_zero.mpr hp.ne_zero
     have hm_eq:(m.val:ℂ)=(k:ℂ)*p:=by
      have:=congr_arg (fun z=>z*p/(2*Real.pi*Complex.I)) hk
      rw [show (m.val:ℂ)*(2*Real.pi*Complex.I/p)*p/(2*Real.pi*Complex.I)=m.val by
       field_simp [hpi,hpC]] at this
      rw [show (k:ℂ)*(2*Real.pi*Complex.I)*p/(2*Real.pi*Complex.I)=(k:ℂ)*p by
       field_simp [hpi]] at this
      exact this
     have hm_int:(m.val:ℤ)=k*(p:ℤ):=by exact_mod_cast hm_eq
     have hlt:m.val < p:=ZMod.val_lt m
     have hpos:0 < m.val:=ZMod.val_pos.mpr hm
     have hk_cases:k ≤ 0∨1 ≤ k:=by omega
     rcases hk_cases with hkl | hkg <;> nlinarith
    have hshift : ζ ^ m.val * ∑ x:ZMod p,ζ ^ (m*x).val = ∑ x:ZMod p,ζ ^ (m*x).val:=by
     rw [Finset.mul_sum]
     refine Finset.sum_bij (fun x _=>x+1) (fun _ _=>mem_univ _)
      (fun a _ b _ h=>add_right_cancel h)
      (fun y _=>⟨y-1,mem_univ _,by ring⟩)
      (fun x _=>by rw [hζ_pow];congr 2;ring)
    have:(ζ ^ m.val-1) * ∑ x:ZMod p,ζ ^ (m*x).val=0:=by linear_combination hshift
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hζm_ne)
 let gC:ℂ:=∑ x:ZMod p,toC (ψ x) * ζ ^ x.val
 let gC_bar:ℂ:=∑ x:ZMod p,toC (conj (ψ x)) * ζ ^ x.val
 have hζ_conj (x:ZMod p):starRingEnd ℂ (ζ ^ x.val) = ζ ^ (-x).val:=by
  rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_conj]
  have hc:starRingEnd ℂ ((x.val:ℂ)*(2*Real.pi*Complex.I/p)) =
   ((-x).val:ℂ)*(2*Real.pi*Complex.I/p) -
   ((if x=0 then (0:ℤ) else 1):ℂ)*(2*Real.pi*Complex.I):=by
   have hpC:(p:ℂ)≠0:=Nat.cast_ne_zero.mpr hp.ne_zero
   by_cases hx:x=0
   · subst hx;simp
   · simp only [if_neg hx,ZMod.neg_val,if_neg hx,Int.cast_one,one_mul,
      map_mul,map_div₀,map_natCast,map_ofNat,Complex.conj_ofReal,Complex.conj_I]
     rw [Nat.cast_sub (ZMod.val_lt x).le]
     field_simp [hpC];ring
  rw [hc,sub_eq_add_neg,Complex.exp_add]
  by_cases hx:x=0
  · simp [hx]
  · simp [if_neg hx,Complex.exp_neg,Complex.exp_two_pi_mul_I]
 have hgC_sq_norm:gC*starRingEnd ℂ gC=(p:ℂ):=by
  have hconj:starRingEnd ℂ gC = ∑ y:ZMod p,toC (conj (ψ y)) * ζ ^ (-y).val:=by
   simp only [gC,map_sum,map_mul,toC_conj,hζ_conj]
  rw [hconj]
  calc (∑ x:ZMod p,toC (ψ x) * ζ ^ x.val)*(∑ y:ZMod p,toC (conj (ψ y)) * ζ ^ (-y).val)
      = ∑ y:ZMod p,∑ m:ZMod p,toC (ψ (m+y)*conj (ψ y)) * ζ ^ m.val:=by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        refine Finset.sum_bij (fun x _=>x-y) (fun _ _=>mem_univ _)
          (fun a _ b _ h=>by linear_combination h)
          (fun m _=>⟨m+y,mem_univ _,by ring⟩) ?_
        intro x _
        rw [show x-y+y=x by ring,map_mul]
        calc toC (ψ x) * ζ ^ x.val*(toC (conj (ψ y)) * ζ ^ (-y).val)
            = toC (ψ x)*toC (conj (ψ y))*(ζ ^ x.val * ζ ^ (-y).val):=by ring
          _ = toC (ψ x)*toC (conj (ψ y)) * ζ ^ (x-y).val:=by
              rw [hζ_pow,show x+(-y)=x-y by ring]
    _ = ∑ m:ZMod p,(∑ y:ZMod p,toC (ψ (m+y)*conj (ψ y))) * ζ ^ m.val:=by
        rw [Finset.sum_comm];exact Finset.sum_congr rfl fun m _=>(Finset.sum_mul _ _ _).symm
    _ = ∑ m:ZMod p,(if m=0 then ((p:ℂ)-1) else -1) * ζ ^ m.val:=by
        refine Finset.sum_congr rfl fun m _ => ?_
        congr 1
        by_cases hm:m=0
        · subst hm
          have h1:∀ y:ZMod p,toC (ψ (0+y)*conj (ψ y))=if y=0 then 0 else 1:=by
            intro y;rw [zero_add]
            by_cases hy:y=0
            · simp [hy,hψ_zero]
            · simp [if_neg hy,hψ_mul_conj y hy]
          have hcard:(Finset.univ.erase (0:ZMod p)).card=p-1:=by
            rw [Finset.card_erase_of_mem (mem_univ _),Finset.card_univ,ZMod.card]
          have hsum_eq:(∑ x:ZMod p,if x=0 then (0:ℂ) else 1) =
              ((Finset.univ.erase (0:ZMod p)).card:ℂ):=by
            rw [Finset.sum_ite,Finset.sum_const_zero,zero_add,Finset.sum_const,nsmul_eq_mul,mul_one]
            congr 2;ext x;simp [Finset.mem_erase]
          rw [show (∑ y:ZMod p,toC (ψ (0+y)*conj (ψ y))) =
              ∑ y:ZMod p,if y=0 then (0:ℂ) else 1 from Finset.sum_congr rfl fun y _=>h1 y]
          rw [hsum_eq,hcard,Nat.cast_sub (by omega:1 ≤ p),Nat.cast_one]
          simp
        · have h1:∑ y∈Finset.univ.erase (0:ZMod p),toC (ψ (1+m*y⁻¹)) =
              (∑ z:ZMod p,toC (ψ z))-toC (ψ 1):=by
            have hbij:∑ y∈Finset.univ.erase (0:ZMod p),toC (ψ (1+m*y⁻¹)) =
                ∑ z∈Finset.univ.erase (1:ZMod p),toC (ψ z):=by
              refine Finset.sum_bij (fun y _=>1+m*y⁻¹) ?_ ?_ ?_ (fun _ _=>rfl)
              · intro y hy
                have hy0:y≠0:=(Finset.mem_erase.mp hy).1
                simp [Finset.mem_erase,hm,inv_ne_zero hy0]
              · intro a _ b _ h
                have:m*a⁻¹ = m*b⁻¹:=add_left_cancel h
                exact inv_injective (mul_left_cancel₀ hm this)
              · intro z hz
                have hz1:z≠1:=(Finset.mem_erase.mp hz).1
                have hzm:z-1≠0:=sub_ne_zero.mpr hz1
                refine ⟨m*(z-1)⁻¹,?_,?_⟩
                · simp [Finset.mem_erase,hm,hzm]
                · field_simp [hm,hzm];ring
            have hadd:=Finset.sum_erase_add (s:=Finset.univ) (f:=fun z:ZMod p=>toC (ψ z)) (a:=(1:ZMod p)) (mem_univ _)
            rw [hbij];linear_combination hadd
          have hsum0:∑ z:ZMod p,toC (ψ z)=0:=by
            rw [← _root_.map_sum,hψ_sum_zero,_root_.map_zero]
          calc ∑ y:ZMod p,toC (ψ (m+y)*conj (ψ y))
              = ∑ y∈Finset.univ.erase (0:ZMod p),toC (ψ (m+y)*conj (ψ y)):=by
                rw [← Finset.sum_erase_add _ _ (mem_univ (0:ZMod p)),hψ_zero,conj_zero,mul_zero,
                    _root_.map_zero,add_zero]
            _ = ∑ y∈Finset.univ.erase (0:ZMod p),toC (ψ (1+m*y⁻¹)):=by
                refine Finset.sum_congr rfl fun y hy => ?_
                have hy0:y≠0:=(Finset.mem_erase.mp hy).1
                rw [← hψ_inv,← hψ_mul];congr 2;field_simp [hy0];ring
            _ = (∑ z:ZMod p,toC (ψ z))-toC (ψ 1):=h1
            _ = -1:=by rw [hsum0,hψ_one,map_one];ring
            _ = if m=0 then (p:ℂ)-1 else -1:=(if_neg hm).symm
    _ = (p:ℂ) - ∑ m:ZMod p,ζ ^ m.val:=by
        have:∀ m:ZMod p,(if m=0 then ((p:ℂ)-1) else -1) * ζ ^ m.val =
            (if m=0 then (p:ℂ) else 0) - ζ ^ m.val:=by
          intro m;by_cases hm:m=0 <;> simp [hm]
        simp_rw [this,Finset.sum_sub_distrib,Finset.sum_ite_eq',mem_univ,if_true]
    _ = (p:ℂ):=by
        have h0:=hζ_sum 1
        simp at h0
        rw [h0,sub_zero]
 have hgC_sq:gC*gC=toC J*gC_bar:=by
  calc (∑ x:ZMod p,toC (ψ x) * ζ ^ x.val)*(∑ y:ZMod p,toC (ψ y) * ζ ^ y.val)
      = ∑ x:ZMod p,∑ m:ZMod p,toC (ψ x * ψ (m-x)) * ζ ^ m.val:=by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.sum_bij (fun y _=>x+y) (fun _ _=>mem_univ _)
          (fun a _ b _ h=>add_left_cancel h)
          (fun m _=>⟨m-x,mem_univ _,by ring⟩) ?_
        intro y _
        rw [show x+y-x=y by ring,map_mul,← hζ_pow]
        ring
    _ = ∑ m:ZMod p,(∑ x:ZMod p,toC (ψ x * ψ (m-x))) * ζ ^ m.val:=by
        rw [Finset.sum_comm];exact Finset.sum_congr rfl fun m _=>(Finset.sum_mul _ _ _).symm
    _ = ∑ m:ZMod p,toC (J*conj (ψ m)) * ζ ^ m.val:=by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← map_sum,hconv m]
    _ = toC J*gC_bar:=by
        simp only [gC_bar,map_mul,Finset.mul_sum,mul_assoc]
 have hgC_bar_eq:gC_bar=starRingEnd ℂ gC:=by
  simp only [gC,gC_bar,map_sum,map_mul,toC_conj,hζ_conj]
  refine Finset.sum_bij (fun x _=>-x) (fun _ _=>mem_univ _)
   (fun a _ b _ h=>neg_injective h)
   (fun y _=>⟨-y,mem_univ _,neg_neg y⟩) ?_
  intro x _
  rw [neg_neg,show -x=(-1)*x by ring,hψ_mul,hψ_neg_one,one_mul]
 have hJ_norm:J.norm=p:=by
  have hpC_ne:(p:ℂ)≠0:=Nat.cast_ne_zero.mpr hp.ne_zero
  have hg_ne:gC≠0:=by
   intro h0;rw [h0,zero_mul] at hgC_sq_norm;exact hpC_ne hgC_sq_norm.symm
  have h1:Complex.normSq (gC*gC)=Complex.normSq (toC J*starRingEnd ℂ gC):=by
   rw [hgC_sq,hgC_bar_eq]
  rw [map_mul,map_mul,Complex.normSq_conj] at h1
  have hgn:Complex.normSq gC=(p:ℝ):=by
   rw [Complex.mul_conj] at hgC_sq_norm
   have:=congr_arg Complex.re hgC_sq_norm
   simpa using this
  rw [hgn,normSq_toC] at h1
  have:(J.norm:ℝ)=(p:ℝ):=mul_right_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) (by linarith)
  exact_mod_cast this
 have hJ_mod3:J.a % 3=2∧J.b % 3=0:=by
  let S:Finset (ZMod p):=(Finset.univ.erase 0).erase 1
  let σ : ZMod p → ZMod p:=fun x=>1-x⁻¹
  have hS_term (x:ZMod p) (hx:x∈S) : ψ (σ x) * ψ (1 - σ x) = ψ x * ψ (1-x):=by
   have hx1:x≠1:=(Finset.mem_erase.mp hx).1
   have hx0:x≠0:=(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
   have h1x:1-x≠0:=sub_ne_zero.mpr hx1.symm
   have heq1 : σ x=-(1-x)*x⁻¹:=by dsimp [σ];field_simp [hx0];ring
   have heq2:1 - σ x=x⁻¹:=by dsimp [σ];ring
   rw [heq2,heq1,hψ_mul,show -(1-x)=(-1)*(1-x) by ring,hψ_mul,hψ_neg_one,one_mul,
    hψ_inv,hψ_conj]
   calc ψ (1-x) * ψ x^2 * ψ x^2 = ψ (1-x)*(ψ x^3 * ψ x):=by ring
     _ = ψ (1-x)*(1 * ψ x):=by
       obtain ⟨k,_,hk⟩:=hpow_surj x hx0
       rw [← hk,hψ_pow_eq,← pow_mul,Nat.mul_comm,pow_mul,ω_cube,one_pow]
     _ = ψ x * ψ (1-x):=by ring
  have hσ_mem (x:ZMod p) (hx:x∈S) : σ x∈S:=by
   have hx1:x≠1:=(Finset.mem_erase.mp hx).1
   have hx0:x≠0:=(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
   simp only [S,Finset.mem_erase,mem_univ,and_true]
   refine ⟨?_,?_⟩
   · intro h;dsimp [σ] at h;exact inv_ne_zero hx0 (by linear_combination -h)
   · intro h;dsimp [σ] at h
     have:x⁻¹ = 1:=by linear_combination -h
     exact hx1 (inv_eq_one.mp this)
  have hσ_order3 (x:ZMod p) (hx:x∈S) : σ (σ (σ x))=x:=by
   have hx1:x≠1:=(Finset.mem_erase.mp hx).1
   have hx0:x≠0:=(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
   have h1x:x-1≠0:=sub_ne_zero.mpr hx1
   have h2x:1-x⁻¹≠0:=by
    intro h0;exact hx1 (inv_eq_one.mp (by linear_combination -h0))
   dsimp [σ];field_simp [hx0,h1x,h2x];ring
  have hσ_fix_iff (x:ZMod p) (hx:x∈S) : σ x=x↔x^2-x+1=0:=by
   have hx0:x≠0:=(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
   dsimp [σ];constructor
   · intro h;have:=congr_arg (· * x) h;field_simp [hx0] at this;linear_combination -this
   · intro h;field_simp [hx0];linear_combination -h
  have hσ_fix_eq_σ2 (x:ZMod p) (hx:x∈S) (h : σ (σ x)=x) : σ x=x:=by
   have h3:=hσ_order3 x hx
   rw [h] at h3;exact h3
  set k:=(p-1)/3
  let u:ZMod p:=((g^k:(ZMod p)ˣ):ZMod p)
  have hu3:u^3=1:=by
   change (((g^k:(ZMod p)ˣ)^3:(ZMod p)ˣ):ZMod p)=1
   rw [← pow_mul,show k*3=p-1 by omega,← hord,pow_orderOf_eq_one,Units.val_one]
  have hu_ne1:u≠1:=by
   intro h1;have hd:=orderOf_dvd_of_pow_eq_one (Units.ext h1)
   rw [hord] at hd;have:=Nat.le_of_dvd (by omega:0 < k) hd;omega
  have hu_quad:u^2+u+1=0:=
   (mul_eq_zero.mp (by linear_combination hu3:(u-1)*(u^2+u+1)=0)).resolve_left
    (sub_ne_zero.mpr hu_ne1)
  let r₁ : ZMod p:=-u
  let r₂ : ZMod p:=-u^2
  have hr₁_eq:r₁ ^ 2-r₁ + 1=0:=by dsimp [r₁];linear_combination hu_quad
  have hr₂_eq:r₂ ^ 2-r₂ + 1=0:=by
   dsimp [r₂];linear_combination u*hu3+hu_quad
  have hr_ne:r₁≠r₂:=by
   intro h
   have:u*(u-1)=0:=by dsimp [r₁,r₂] at h;linear_combination h
   exact hu_ne1 (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (Units.ne_zero _)))
  have hfix_set:S.filter (fun x=>x^2-x+1=0) = {r₁,r₂}:=by
   ext x
   simp only [Finset.mem_filter,mem_insert,mem_singleton]
   constructor
   · rintro ⟨_,hx⟩
     have hfac:(x-r₁)*(x-r₂)=0:=by
      dsimp [r₁,r₂];linear_combination hx+x*hu_quad+hu3
     rcases mul_eq_zero.mp hfac with h | h
     · exact Or.inl (sub_eq_zero.mp h)
     · exact Or.inr (sub_eq_zero.mp h)
   · rintro (rfl | rfl)
     · refine ⟨?_,hr₁_eq⟩
       simp only [S,Finset.mem_erase,mem_univ,and_true]
       refine ⟨fun h=>by rw [h] at hr₁_eq;norm_num at hr₁_eq,
        fun h=>by rw [h] at hr₁_eq;norm_num at hr₁_eq⟩
     · refine ⟨?_,hr₂_eq⟩
       simp only [S,Finset.mem_erase,mem_univ,and_true]
       refine ⟨fun h=>by rw [h] at hr₂_eq;norm_num at hr₂_eq,
        fun h=>by rw [h] at hr₂_eq;norm_num at hr₂_eq⟩
  let T:Finset (ZMod p):=S.filter (fun x=>x^2-x+1≠0)
  have hJ_split:J=(2:Eis) + ∑ x∈T,ψ x * ψ (1-x):=by
   have hJS:J = ∑ x∈S,ψ x * ψ (1-x):=by
    dsimp [J,S]
    rw [← Finset.sum_erase_add _ _ (mem_univ (0:ZMod p)),hψ_zero,zero_mul,add_zero,
     ← Finset.sum_erase_add _ _ (by simp [Finset.mem_erase]:(1:ZMod p)∈Finset.univ.erase 0),
     sub_self,hψ_zero,mul_zero,add_zero]
   rw [hJS,← Finset.sum_filter_add_sum_filter_not S (fun x=>x^2-x+1=0)]
   rw [hfix_set,Finset.sum_pair hr_ne]
   have hf1 : ψ r₁ * ψ (1-r₁)=1:=by
    rw [← hψ_mul,show r₁ * (1-r₁)=1 by linear_combination -hr₁_eq,hψ_one]
   have hf2 : ψ r₂ * ψ (1-r₂)=1:=by
    rw [← hψ_mul,show r₂ * (1-r₂)=1 by linear_combination -hr₂_eq,hψ_one]
   rw [hf1,hf2];ring
  have h3_dvd_sum:(3:ℤ) ∣ (∑ x∈T,ψ x * ψ (1-x)).a∧(3:ℤ) ∣ (∑ x∈T,ψ x * ψ (1-x)).b:=by
   let f:ZMod p → Eis:=fun x => ψ x * ψ (1-x)
   have hT_σ (x:ZMod p) (hx:x∈T) : σ x∈T:=by
    obtain ⟨hxS,hne⟩:=Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hσ_mem x hxS,fun h0=>hne ?_⟩
    have hfix : σ (σ x) = σ x:=(hσ_fix_iff (σ x) (hσ_mem x hxS)).mpr h0
    have h3:=hσ_order3 x hxS
    have heq : σ x=x:=by rw [hfix,hfix] at h3;exact h3
    exact (hσ_fix_iff x hxS).mp heq
   let R:Finset (ZMod p):=T.filter fun x=>x.val < (σ x).val∧x.val < (σ (σ x)).val
   have hdisj_sum:∑ x∈T,f x=3 * ∑ x∈R,f x:=by
    have hT_eq:T=R∪R.image σ∪R.image (σ ∘ σ):=by
     ext x;constructor
     · intro hx
       obtain ⟨hxS,hne⟩:=Finset.mem_filter.mp hx
       have h12:x≠σ x:=fun h=>hne ((hσ_fix_iff x hxS).mp h.symm)
       have h13:x≠σ (σ x):=fun h=>hne ((hσ_fix_iff x hxS).mp (hσ_fix_eq_σ2 x hxS h.symm))
       have h23 : σ x≠σ (σ x):=fun h=>hne ((hσ_fix_iff x hxS).mp (by
        have h3:=hσ_order3 x hxS
        rw [← h,← h] at h3;exact h3))
       have hv12:x.val≠(σ x).val:=fun h=>h12 (ZMod.val_injective p h)
       have hv13:x.val≠(σ (σ x)).val:=fun h=>h13 (ZMod.val_injective p h)
       have hv23:(σ x).val≠(σ (σ x)).val:=fun h=>h23 (ZMod.val_injective p h)
       simp only [Finset.mem_union,Finset.mem_image,Function.comp_apply,R,Finset.mem_filter]
       by_cases ha:x.val < (σ x).val∧x.val < (σ (σ x)).val
       · exact Or.inl (Or.inl ⟨hx,ha⟩)
       · by_cases hb:(σ x).val < (σ (σ x)).val
         · right;refine ⟨σ x,⟨hT_σ x hx,hb,?_⟩,hσ_order3 x hxS⟩
           rw [hσ_order3 x hxS];omega
         · left;right;refine ⟨σ (σ x),⟨hT_σ (σ x) (hT_σ x hx),?_,?_⟩,hσ_order3 x hxS⟩
           · rw [hσ_order3 x hxS];omega
           · rw [hσ_order3 (σ x) (hσ_mem x hxS)];omega
     · intro hx
       simp only [Finset.mem_union,Finset.mem_image,Function.comp_apply] at hx
       rcases hx with (hx | ⟨y,hy,rfl⟩) | ⟨y,hy,rfl⟩
       · exact (Finset.mem_filter.mp hx).1
       · exact hT_σ y (Finset.mem_filter.mp hy).1
       · exact hT_σ (σ y) (hT_σ y (Finset.mem_filter.mp hy).1)
    have hd1:Disjoint R (R.image σ):=by
     rw [Finset.disjoint_left];intro x hx1 hx2
     obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx2
     have h1:=(Finset.mem_filter.mp hx1).2.2
     have h2:=(Finset.mem_filter.mp hy).2.1
     have h3:=(Finset.mem_filter.mp hx1).2.1
     rw [hσ_order3 y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1] at h1
     have h1':=(Finset.mem_filter.mp hx1).2.2
     rw [hσ_order3 y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1] at h1'
     omega
    have hd2:Disjoint (R∪R.image σ) (R.image (σ ∘ σ)):=by
     rw [Finset.disjoint_left];intro x hx1 hx2
     obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx2
     dsimp [Function.comp] at hx1 ⊢
     rcases Finset.mem_union.mp hx1 with h1 | h1
     · have ha:=(Finset.mem_filter.mp h1).2.1
       have hb:=(Finset.mem_filter.mp hy).2.2
       rw [hσ_order3 y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1] at ha
       omega
     · obtain ⟨z,hz,hzy⟩:=Finset.mem_image.mp h1
       have hyS:=(Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
       have hzS:=(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
       have hzy':z = σ y:=by
        have:=congr_arg (σ ∘ σ) hzy
        dsimp [Function.comp] at this
        rw [hσ_order3 z hzS,hσ_order3 (σ y) (hσ_mem y hyS)] at this
        exact this
       have ha:=(Finset.mem_filter.mp hz).2.2
       have hb:=(Finset.mem_filter.mp hy).2.1
       rw [hzy',hσ_order3 y hyS] at ha
       omega
    have hinj1:Set.InjOn σ (R:Set (ZMod p)):=by
     intro a ha b hb h
     have haS:=(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
     have hbS:=(Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
     have:=congr_arg (σ ∘ σ) h;dsimp [Function.comp] at this
     rw [hσ_order3 a haS,hσ_order3 b hbS] at this;exact this
    have hinj2:Set.InjOn (σ ∘ σ) (R:Set (ZMod p)):=by
     intro a ha b hb h
     have haS:=(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
     have hbS:=(Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
     have:=congr_arg σ h;dsimp [Function.comp] at this
     rw [hσ_order3 a haS,hσ_order3 b hbS] at this;exact this
    rw [hT_eq,Finset.sum_union hd2,Finset.sum_union hd1,
     Finset.sum_image hinj1,Finset.sum_image hinj2]
    have hs1:∑ x∈R,f (σ x) = ∑ x∈R,f x:=
     Finset.sum_congr rfl fun x hx=>hS_term x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    have hs2:∑ x∈R,f ((σ ∘ σ) x) = ∑ x∈R,f x:=
     Finset.sum_congr rfl fun x hx=>by
      have hxS:=(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      exact (hS_term (σ x) (hσ_mem x hxS)).trans (hS_term x hxS)
    rw [hs1,hs2];ring
   rw [hdisj_sum]
   refine ⟨⟨(∑ x∈R,f x).a,?_⟩,⟨(∑ x∈R,f x).b,?_⟩⟩
   · simp only [mul_a,show (3:Eis).a=3 by rfl,show (3:Eis).b=0 by rfl];ring
   · simp only [mul_b,show (3:Eis).a=3 by rfl,show (3:Eis).b=0 by rfl];ring
  rw [hJ_split]
  obtain ⟨⟨ka,hka⟩,⟨kb,hkb⟩⟩:=h3_dvd_sum
  simp only [add_a,add_b,hka,hkb,show (2:Eis).a=2 by rfl,show (2:Eis).b=0 by rfl]
  omega
 have hJ_mod2:J.a % 2=(ψ 2).a % 2∧J.b % 2=(ψ 2).b % 2:=by
  have h2ne:(2:ZMod p)≠0:=by
   intro h0
   have:=(ZMod.natCast_eq_zero_iff 2 p).mp h0
   have:=Nat.le_of_dvd (by decide) this;omega
  let x₀ : ZMod p:=(2:ZMod p)⁻¹
  have hx₀_fix:1-x₀ = x₀:=by dsimp [x₀];field_simp [h2ne];ring
  have hpair:∑ x∈Finset.univ.erase x₀,ψ x * ψ (1-x) =
   2 * ∑ x∈(Finset.univ.erase x₀).filter (fun x=>x.val < (1-x).val),ψ x * ψ (1-x):=by
   let A:=(Finset.univ.erase x₀).filter (fun x=>x.val < (1-x).val)
   let B:=A.image (fun x=>1-x)
   have hU:Finset.univ.erase x₀ = A∪B:=by
    ext x;constructor
    · intro hx
      have hne:x≠1-x:=by
       intro h;apply (Finset.mem_erase.mp hx).1
       have h2x:2*x=1:=by linear_combination h
       dsimp [x₀];exact eq_inv_of_mul_eq_one_right h2x
      have hv:x.val≠(1-x).val:=fun h=>hne (ZMod.val_injective p h)
      simp only [Finset.mem_union,A,B,Finset.mem_filter,Finset.mem_image]
      by_cases hlt:x.val < (1-x).val
      · exact Or.inl ⟨hx,hlt⟩
      · right;refine ⟨1-x,⟨?_,?_⟩,by ring⟩
        · simp only [Finset.mem_erase,mem_univ,and_true]
          intro h;apply (Finset.mem_erase.mp hx).1;linear_combination hx₀_fix-h
        · rw [show 1-(1-x)=x by ring];omega
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_filter.mp h).1
      · obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp h
        simp only [Finset.mem_erase,mem_univ,and_true]
        intro he;exact (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1
         (by linear_combination hx₀_fix-he)
   have hdisj:Disjoint A B:=by
    rw [Finset.disjoint_left];intro x hx1 hx2
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx2
    have h1:=(Finset.mem_filter.mp hx1).2
    have h2:=(Finset.mem_filter.mp hy).2
    rw [show 1-(1-y)=y by ring] at h1;omega
   have hinj:Set.InjOn (fun x:ZMod p=>1-x) (A:Set (ZMod p)):=
    fun a _ b _ h=>by linear_combination -h
   change ∑ x∈Finset.univ.erase x₀,ψ x * ψ (1-x)=2 * ∑ x∈A,ψ x * ψ (1-x)
   rw [hU,Finset.sum_union hdisj,Finset.sum_image hinj]
   have hsame:∑ x∈A,ψ (1-x) * ψ (1-(1-x)) = ∑ x∈A,ψ x * ψ (1-x):=
    Finset.sum_congr rfl fun x _=>by rw [show 1-(1-x)=x by ring,mul_comm]
   rw [hsame];ring
  have hJ_eq:J = ψ 2+2 * ∑ x∈(Finset.univ.erase x₀).filter (fun x=>x.val < (1-x).val),
   ψ x * ψ (1-x):=by
   dsimp [J]
   rw [← Finset.sum_erase_add _ _ (mem_univ x₀),hpair,hx₀_fix,← hψ_mul,
    show x₀ * x₀ = 2*((2:ZMod p)⁻¹ ^ 3) by dsimp [x₀];field_simp [h2ne]]
   rw [hψ_mul]
   have hinv3 : ψ (x₀ ^ 3)=1:=
    (hψ_eq_one_iff (x₀ ^ 3) (pow_ne_zero 3 (inv_ne_zero h2ne))).mpr ⟨x₀,rfl⟩
   rw [show (2:ZMod p)⁻¹ ^ 3=x₀ ^ 3 by rfl,hinv3,mul_one,add_comm]
  rw [hJ_eq]
  simp only [add_a,add_b,mul_a,mul_b,show (2:Eis).a=2 by rfl,show (2:Eis).b=0 by rfl]
  omega
 let π : Eis:=-J
 refine ⟨π,?_,?_,?_,?_,?_⟩
 · unfold isPrimary;simp [π];omega
 · rw [show π = -J from rfl,norm_neg,hJ_norm]
 · rw [show π = -J from rfl,conj_neg,neg_mul_neg,mul_conj,← norm_coe,hJ_norm,Int.cast_natCast]
 · intro h
   have hb : π.b=0:=by
    have:=congr_arg Eis.b h;simp [conj] at this;omega
   have hnorm_sq : π.a^2=p:=by
    have:=norm_coe π;rw [show π = -J from rfl,norm_neg,hJ_norm] at this
    unfold normZ at this;rw [hb] at this;linarith
   have hp_sq:(π.a.natAbs)^2=p:=by
    have:(π.a.natAbs:ℤ)^2 = π.a^2:=by simp
    exact_mod_cast this.trans hnorm_sq
   have : π.a.natAbs ∣ p:=⟨π.a.natAbs,by linarith [sq π.a.natAbs]⟩
   rcases hp.eq_one_or_self_of_dvd _ this with h1 | hs
   · rw [h1] at hp_sq;omega
   · rw [hs] at hp_sq;nlinarith [hp.two_le]
 · rw [show π = -J from rfl,chi_neg,← hψ_eq_one_iff 2 (by
    intro h0
    have:=(ZMod.natCast_eq_zero_iff 2 p).mp h0
    have:=Nat.le_of_dvd (by decide) this;omega)]
   rw [chi_eq_of_mod2 hJ_mod2.1 hJ_mod2.2]
   have h2ne:(2:ZMod p)≠0:=by
    intro h0;have:=(ZMod.natCast_eq_zero_iff 2 p).mp h0
    have:=Nat.le_of_dvd (by decide) this;omega
   obtain ⟨k,_,hk⟩:=hpow_surj 2 h2ne
   rw [← hk,hψ_pow_eq]
   have:k % 3=0∨k % 3=1∨k % 3=2:=by omega
   rcases this with h | h | h <;> rw [h]
   · simp [chi_one]
   · simp [chi,ω];exact ⟨fun h=>absurd h ωC_ne_one,fun h=>absurd (congr_arg Eis.a h) (by decide)⟩
   · simp [chi,ω_sq]
     exact ⟨fun h=>by
      rcases h with h1 | h1
      · exact absurd h1 ωC_ne_one
      · have h_im:=congr_arg Complex.im h1;unfold ωC at h_im;simp at h_im,
      fun h=>absurd (congr_arg Eis.a h) (by decide)⟩
end Eis
end OMA.MO463137
noncomputable section
namespace OMA.MO463137.Part3
open Complex MeasureTheory Set Filter Topology ArithmeticFunction
open scoped BigOperators
open OMA.MO463137
instance:DecidableEq Eis:=fun x y =>
 decidable_of_iff (x.a=y.a∧x.b=y.b)
  ⟨fun ⟨h1,h2⟩=>Eis.ext h1 h2,fun h=>⟨congr_arg Eis.a h,congr_arg Eis.b h⟩⟩
instance:DecidablePred Eis.isPrimary:=fun x=>by
 unfold Eis.isPrimary;infer_instance
lemma eis_norm_pow (x:Eis) (k:ℕ):(x^k).norm=x.norm^k:=by
 induction k with
 | zero=>simp [Eis.norm,Eis.normZ]
 | succ k ih=>rw [pow_succ,Eis.norm_mul,ih,pow_succ]
lemma eis_norm_natCast_sq (n:ℕ):(n:Eis).norm=n^2:=by
 rw [Eis.norm_natCast,sq]
lemma eis_gcd_mul_gcd_eq {d m n:ℕ} (hcop:Nat.Coprime m n) (hd:d ∣ m*n) :
 Nat.gcd d m*Nat.gcd d n=d:=by
 by_cases hd0:d=0
 · subst hd0;simp only [zero_dvd_iff,mul_eq_zero] at hd
   rcases hd with rfl | rfl <;> simp
 have hc:Nat.Coprime (Nat.gcd d m) (Nat.gcd d n):=
  (hcop.coprime_dvd_left (Nat.gcd_dvd_right d m)).coprime_dvd_right (Nat.gcd_dvd_right d n)
 refine Nat.dvd_antisymm (hc.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d m) (Nat.gcd_dvd_left d n)) ?_
 have hg_pos:0 < Nat.gcd d m:=Nat.pos_of_ne_zero fun h0=>hd0 (Nat.gcd_eq_zero_iff.mp h0).1
 have h2:d/Nat.gcd d m ∣ Nat.gcd d n:=by
  refine Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d m)) ?_
  have hdm:d/Nat.gcd d m ∣ (m/Nat.gcd d m)*n:=by
   obtain ⟨q,hq⟩:=hd
   refine ⟨q,mul_left_cancel₀ hg_pos.ne' ?_⟩
   have ha:=Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)
   have hb:=Nat.mul_div_cancel' (Nat.gcd_dvd_right d m)
   calc Nat.gcd d m*(m/Nat.gcd d m*n)=(Nat.gcd d m*(m/Nat.gcd d m))*n:=by ring
     _ = m*n:=by rw [hb]
     _ = d*q:=hq
     _ = (Nat.gcd d m*(d/Nat.gcd d m))*q:=by rw [ha]
     _ = Nat.gcd d m*(d/Nat.gcd d m*q):=by ring
  exact (Nat.coprime_div_gcd_div_gcd hg_pos).dvd_of_dvd_mul_left hdm
 calc d=Nat.gcd d m*(d/Nat.gcd d m):=(Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)).symm
   _ ∣ Nat.gcd d m*Nat.gcd d n:=mul_dvd_mul_left _ h2
def primNorm (n:ℕ):Finset Eis:=
 let B:=Finset.Icc (-(2*(n:ℤ))) (2*(n:ℤ))
 ((B ×ˢ B).image (fun p=>Eis.mk p.1 p.2)).filter (fun x=>Eis.isPrimary x∧x.norm=n)
lemma norm_bounds (x:Eis) (n:ℕ) (h:x.norm=n) :
 -(2*(n:ℤ)) ≤ x.a∧x.a ≤ 2*(n:ℤ)∧-(2*(n:ℤ)) ≤ x.b∧x.b ≤ 2*(n:ℤ):=by
 have h1:x.normZ=(n:ℤ):=by
  have:(x.norm:ℤ)=(n:ℤ):=congr_arg Nat.cast h
  rwa [Eis.norm_coe] at this
 unfold Eis.normZ at h1
 have hb:3*x.b^2 ≤ 4*(n:ℤ):=by nlinarith [sq_nonneg (2*x.a-x.b)]
 have ha:3*x.a^2 ≤ 4*(n:ℤ):=by nlinarith [sq_nonneg (2*x.b-x.a)]
 have hnb:x.b^2 ≤ (2*(n:ℤ))^2:=by nlinarith
 have hna:x.a^2 ≤ (2*(n:ℤ))^2:=by nlinarith
 exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩
lemma mem_primNorm_iff {n:ℕ} {x:Eis} : x∈primNorm n↔Eis.isPrimary x∧x.norm=n:=by
 unfold primNorm
 simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_product,Finset.mem_Icc]
 constructor
 · exact fun ⟨_,h⟩=>h
 · rintro ⟨hp,hn⟩
   obtain ⟨ha1,ha2,hb1,hb2⟩:=norm_bounds x n hn
   exact ⟨⟨(x.a,x.b),⟨⟨ha1,ha2⟩,⟨hb1,hb2⟩⟩,by cases x;rfl⟩,hp,hn⟩
lemma primNorm_zero:primNorm 0 = ∅:=by
 ext x;simp only [mem_primNorm_iff,Finset.notMem_empty,iff_false]
 rintro ⟨hp,hn⟩
 exact Eis.isPrimary_ne_zero hp ((Eis.norm_eq_zero_iff x).mp hn)
lemma primNorm_one:primNorm 1 = {1}:=by
 ext x;simp only [mem_primNorm_iff,Finset.mem_singleton]
 constructor
 · rintro ⟨hp,hn⟩
   have hu:IsUnit x:=(Eis.norm_eq_one_iff x).mp hn
   have h1:=Eis.isPrimary_of_associated (x:=1) (y:=x)
    (by unfold Eis.isPrimary;decide) hp ⟨hu.unit,by simp⟩
   exact h1.symm
 · rintro rfl;exact ⟨by unfold Eis.isPrimary;decide,by decide⟩
lemma norm_dvd_of_dvd {x y:Eis} (h:x ∣ y):x.norm ∣ y.norm:=by
 obtain ⟨z,hz⟩:=h;exact ⟨z.norm,by rw [hz,Eis.norm_mul]⟩
lemma prime_dvd_natCast_exists {π : Eis} (hπ : Irreducible π) :
 ∀ n:ℕ,n≠0 → π ∣ (n:Eis) → ∃ p:ℕ,p.Prime∧p ∣ n∧π ∣ (p:Eis):=by
 intro n
 induction n using Nat.strongRecOn with
 | ind n ih =>
  intro hn0 hd
  have hpr:=Eis.prime_of_irreducible hπ
  by_cases hn1:n=1
  · subst hn1;exfalso;exact hπ.not_isUnit (isUnit_of_dvd_one (by simpa using hd))
  by_cases hp:n.Prime
  · exact ⟨n,hp,dvd_refl n,hd⟩
  · obtain ⟨p,hpp,hpd⟩:=Nat.exists_prime_and_dvd hn1
    obtain ⟨k,hk⟩:=hpd
    have hk_pos:0 < k:=by
     by_contra h0;push Not at h0
     have:k=0:=Nat.eq_zero_of_le_zero h0
     subst this;simp at hk;exact hn0 hk
    have hk_lt:k < n:=by
     rw [hk];exact lt_mul_of_one_lt_left hk_pos hpp.one_lt
    have hd_mul : π ∣ (p:Eis)*(k:Eis):=by
     have:(n:Eis)=(p:Eis)*(k:Eis):=by rw [hk,Nat.cast_mul]
     rwa [← this]
    rcases hpr.dvd_or_dvd hd_mul with h1 | h2
    · exact ⟨p,hpp,⟨k,hk⟩,h1⟩
    · obtain ⟨q,hqp,hqk,hqπ⟩:=ih k hk_lt hk_pos.ne' h2
      exact ⟨q,hqp,hqk.trans ⟨p,by rw [hk,mul_comm]⟩,hqπ⟩
lemma prime_norm_eq_p_or_sq {π : Eis} (hπ : Irreducible π) :
 ∃ p:ℕ,p.Prime∧(π.norm=p∨π.norm=p^2):=by
 have hd : π ∣ (π.norm:Eis):=by
  refine ⟨Eis.conj π,?_⟩
  rw [Eis.mul_conj,← Eis.norm_coe];rfl
 have hn0 : π.norm≠0:=mt (Eis.norm_eq_zero_iff π).mp hπ.ne_zero
 obtain ⟨p,hp,hpd,hπp⟩:=prime_dvd_natCast_exists hπ π.norm hn0 hd
 refine ⟨p,hp,?_⟩
 obtain ⟨c,hc⟩:=hπp
 have hmul : π.norm*c.norm=p^2:=by rw [← Eis.norm_mul,← hc,eis_norm_natCast_sq]
 have h1:1 < π.norm:=by
  have h1' : π.norm≠1:=mt (Eis.norm_eq_one_iff π).mp hπ.not_isUnit
  omega
 have hd2 : π.norm ∣ p^2:=⟨c.norm,hmul.symm⟩
 rw [Nat.dvd_prime_pow hp] at hd2
 obtain ⟨k,hk,heq⟩:=hd2
 have:k=1∨k=2:=by
  have:k≠0:=by intro h;subst h;simp at heq;omega
  omega
 rcases this with rfl | rfl
 · exact Or.inl (by simpa using heq)
 · exact Or.inr heq
def aEis (n:ℕ):ℂ:=∑ x∈primNorm n,Eis.chi x
lemma aEis_one:aEis 1=1:=by simp [aEis,primNorm_one,Eis.chi_one]
lemma exists_primary_factor_list {x:Eis} (hx:Eis.isPrimary x) :
 ∃ L:List Eis,(∀ π∈L,Eis.isPrimary π∧Irreducible π)∧x=L.prod:=by
 have h:∀ k:ℕ,∀ x:Eis,x.norm=k → Eis.isPrimary x →
  ∃ L:List Eis,(∀ π∈L,Eis.isPrimary π∧Irreducible π)∧x=L.prod:=by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
   intro x hk hx
   by_cases hu:IsUnit x
   · have h1:=Eis.isPrimary_of_associated (x:=1) (y:=x)
      (by unfold Eis.isPrimary;decide) hx ⟨hu.unit,by simp⟩
     exact ⟨[],by simp,h1.symm⟩
   · obtain ⟨π,hπp,hπi,hπd⟩:=Eis.exists_primary_factor_of_nonunit hx hu
     obtain ⟨z,hzp,hxz⟩:=Eis.isPrimary_dvd_of_primary hπp hx hπd
     have hπ_gt:1 < π.norm:=by
      have h0 : π.norm≠0:=mt (Eis.norm_eq_zero_iff π).mp (Eis.isPrimary_ne_zero hπp)
      have h1 : π.norm≠1:=mt (Eis.norm_eq_one_iff π).mp hπi.not_isUnit
      omega
     have hz_pos:0 < z.norm:=Nat.pos_of_ne_zero (mt (Eis.norm_eq_zero_iff z).mp (Eis.isPrimary_ne_zero hzp))
     have hlt:z.norm < k:=by
      rw [← hk,hxz,Eis.norm_mul];exact lt_mul_of_one_lt_left hz_pos hπ_gt
     obtain ⟨L,hL,hzL⟩:=ih z.norm hlt z rfl hzp
     exact ⟨π :: L,fun q hq=>by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨hπp,hπi⟩
      · exact hL q hq',by rw [List.prod_cons,← hzL,hxz]⟩
 exact h x.norm x rfl hx
lemma list_prod_isPrimary {L:List Eis} (hL:∀ π∈L,Eis.isPrimary π) :
 Eis.isPrimary L.prod:=by
 induction L with
 | nil=>unfold Eis.isPrimary;decide
 | cons a t ih =>
  rw [List.prod_cons]
  exact Eis.isPrimary_mul (hL a (List.mem_cons_self ..)) (ih fun q hq=>hL q (List.mem_cons_of_mem a hq))
lemma list_prod_norm {L:List Eis} : L.prod.norm=(L.map Eis.norm).prod:=by
 induction L with
 | nil=>decide
 | cons a t ih=>rw [List.prod_cons,Eis.norm_mul,List.map_cons,List.prod_cons,ih]
lemma primary_split_coprime {x:Eis} {m n:ℕ} (hx:Eis.isPrimary x)
 (hnorm:x.norm=m*n) (hcop:Nat.Coprime m n) :
 ∃ a b:Eis,Eis.isPrimary a∧Eis.isPrimary b∧a.norm=m∧b.norm=n∧x=a*b:=by
 obtain ⟨L,hL,hxL⟩:=exists_primary_factor_list hx
 have hpi_norm_dich (π : Eis) (hπ_mem : π∈L) (hπ : Irreducible π) :
  Nat.Coprime π.norm m∨Nat.Coprime π.norm n:=by
  obtain ⟨p,hp,hpp⟩:=prime_norm_eq_p_or_sq hπ
  have hpd_π : p ∣ π.norm:=by
   rcases hpp with h | h
   · rw [h]
   · rw [h];exact dvd_pow_self p (by decide)
  have hpd_mn:p ∣ m*n:=hpd_π.trans (by
   rw [← hnorm,hxL,list_prod_norm]
   exact List.dvd_prod (List.mem_map.mpr ⟨π,hπ_mem,rfl⟩))
  have hd_or:Nat.Coprime p m∨Nat.Coprime p n:=by
   by_contra h;push Not at h
   have hpm:p ∣ m:=not_not.mp (hp.coprime_iff_not_dvd.not.mp h.1)
   have hpn:p ∣ n:=not_not.mp (hp.coprime_iff_not_dvd.not.mp h.2)
   have:=Nat.dvd_gcd hpm hpn;rw [hcop.gcd_eq_one] at this
   exact absurd (Nat.le_of_dvd one_pos this) (by have:=hp.two_le;omega)
  rcases hd_or with hm | hn
  · left;rcases hpp with h | h <;> rw [h]
    · exact hm
    · exact hm.pow_left 2
  · right;rcases hpp with h | h <;> rw [h]
    · exact hn
    · exact hn.pow_left 2
 classical
 let L₁:=L.filter (fun π => decide (Nat.Coprime π.norm n))
 let L₂:=L.filter (fun π => !decide (Nat.Coprime π.norm n))
 have hL₁_p:Eis.isPrimary L₁.prod:=
  list_prod_isPrimary fun π hπ => (hL π (List.mem_of_mem_filter hπ)).1
 have hL₂_p:Eis.isPrimary L₂.prod:=
  list_prod_isPrimary fun π hπ => (hL π (List.mem_of_mem_filter hπ)).1
 have hperm:L.Perm (L₁ ++ L₂):=(List.filter_append_perm _ L).symm
 have hx_eq:x=L₁.prod*L₂.prod:=by
  rw [hxL,hperm.prod_eq,List.prod_append]
 have hc1:Nat.Coprime L₁.prod.norm n:=by
  rw [list_prod_norm]
  have h:∀ M:List Eis,(∀ π∈M,Nat.Coprime π.norm n) → Nat.Coprime (M.map Eis.norm).prod n:=by
   intro M;induction M with
   | nil=>intro _;simp
   | cons a M ih =>
    intro hM;simp only [List.map_cons,List.prod_cons]
    exact (hM a (List.mem_cons_self ..)).mul_left (ih fun q hq=>hM q (List.mem_cons_of_mem a hq))
  exact h L₁ fun π hπ => of_decide_eq_true (List.mem_filter.mp hπ).2
 have hc2:Nat.Coprime L₂.prod.norm m:=by
  rw [list_prod_norm]
  have h:∀ M:List Eis,(∀ π∈M,Nat.Coprime π.norm m) → Nat.Coprime (M.map Eis.norm).prod m:=by
   intro M;induction M with
   | nil=>intro _;simp
   | cons a M ih =>
    intro hM;simp only [List.map_cons,List.prod_cons]
    exact (hM a (List.mem_cons_self ..)).mul_left (ih fun q hq=>hM q (List.mem_cons_of_mem a hq))
  exact h L₂ fun π hπ => by
   have h1:=List.mem_filter.mp hπ
   have hnn:¬ Nat.Coprime π.norm n:=by simpa using h1.2
   exact (hpi_norm_dich π h1.1 (hL π h1.1).2).resolve_right hnn
 have hprod_norm:L₁.prod.norm*L₂.prod.norm=m*n:=by
  rw [← Eis.norm_mul,← hx_eq,hnorm]
 have hdm:L₁.prod.norm ∣ m:=hc1.dvd_of_dvd_mul_right ⟨L₂.prod.norm,hprod_norm.symm⟩
 have hdn:L₂.prod.norm ∣ n:=hc2.dvd_of_dvd_mul_left ⟨L₁.prod.norm,by rw [← hprod_norm,mul_comm]⟩
 have hpos1:0 < L₁.prod.norm:=Nat.pos_of_ne_zero (mt (Eis.norm_eq_zero_iff _).mp (Eis.isPrimary_ne_zero hL₁_p))
 have hpos2:0 < L₂.prod.norm:=Nat.pos_of_ne_zero (mt (Eis.norm_eq_zero_iff _).mp (Eis.isPrimary_ne_zero hL₂_p))
 have hm_eq:L₁.prod.norm=m:=by
  obtain ⟨k₁,hk₁⟩:=hdm;obtain ⟨k₂,hk₂⟩:=hdn
  have hkk:k₁ * k₂ = 1:=mul_left_cancel₀ (Nat.mul_pos hpos1 hpos2).ne' (by
   calc L₁.prod.norm*L₂.prod.norm*(k₁ * k₂)=(L₁.prod.norm*k₁)*(L₂.prod.norm*k₂):=by ring
     _ = m*n:=by rw [← hk₁,← hk₂]
     _ = L₁.prod.norm*L₂.prod.norm*1:=by rw [hprod_norm,mul_one])
  rw [hk₁,(mul_eq_one.mp hkk).1,mul_one]
 have hn_eq:L₂.prod.norm=n:=mul_left_cancel₀ (hm_eq▸hpos1).ne' (by rwa [hm_eq] at hprod_norm)
 exact ⟨L₁.prod,L₂.prod,hL₁_p,hL₂_p,hm_eq,hn_eq,hx_eq⟩
lemma primary_split_unique {a₁ b₁ a₂ b₂ : Eis} {m n:ℕ}
 (ha₁ : Eis.isPrimary a₁) (hb₁ : Eis.isPrimary b₁)
 (ha₂ : Eis.isPrimary a₂) (hb₂ : Eis.isPrimary b₂)
 (hna₁ : a₁.norm=m) (hnb₁ : b₁.norm=n)
 (hna₂ : a₂.norm=m) (hnb₂ : b₂.norm=n)
 (hcop:Nat.Coprime m n) (heq:a₁ * b₁ = a₂ * b₂):a₁ = a₂∧b₁ = b₂:=by
 have hlist_dvd:∀ (L:List Eis) (a₂ : Eis),
  (∀ π∈L,Eis.isPrimary π∧Irreducible π) → Eis.isPrimary a₂ →
  L.prod.norm ∣ m → L.prod ∣ a₂ * b₂ → L.prod ∣ a₂:=by
  intro L
  induction L with
  | nil=>intro _ _ _ _ _;exact one_dvd _
  | cons π t ih =>
   intro a₂ hL ha₂ hd hprod
   have ⟨hπp,hπi⟩:=hL π (List.mem_cons_self ..)
   rw [List.prod_cons] at hprod hd
   have hπ_dvd : π ∣ a₂ * b₂:=(dvd_mul_right π t.prod).trans hprod
   have hπ_a₂ : π ∣ a₂:=by
    rcases (Eis.prime_of_irreducible hπi).dvd_or_dvd hπ_dvd with ha | hb
    · exact ha
    · exfalso
      have h1 : π.norm ∣ m:=(by rw [Eis.norm_mul];exact dvd_mul_right _ _ : π.norm ∣ (π * t.prod).norm).trans hd
      have h2 : π.norm ∣ n:=by rw [← hnb₂];exact norm_dvd_of_dvd hb
      have h3:=Nat.dvd_gcd h1 h2;rw [hcop.gcd_eq_one] at h3
      have hle:=Nat.le_of_dvd one_pos h3
      have h0 : π.norm≠0:=mt (Eis.norm_eq_zero_iff π).mp (Eis.isPrimary_ne_zero hπp)
      exact hπi.not_isUnit ((Eis.norm_eq_one_iff π).mp (by omega))
   obtain ⟨a₂',ha₂'p,ha₂'e⟩:=Eis.isPrimary_dvd_of_primary hπp ha₂ hπ_a₂
   have ht_dvd:t.prod ∣ a₂'*b₂:=by
    obtain ⟨q,hq⟩:=hprod
    exact ⟨q,mul_left_cancel₀ (Eis.isPrimary_ne_zero hπp) (by
     calc π * (a₂'*b₂)=(π * a₂')*b₂:=by ring
       _ = a₂ * b₂:=by rw [← ha₂'e]
       _ = π * t.prod*q:=hq
       _ = π * (t.prod*q):=by ring)⟩
   have ht_m:t.prod.norm ∣ m:=
    (by rw [Eis.norm_mul];exact dvd_mul_left _ _:t.prod.norm ∣ (π * t.prod).norm).trans hd
   have hta₂':=ih a₂' (fun q hq=>hL q (List.mem_cons_of_mem π hq)) ha₂'p ht_m ht_dvd
   rw [ha₂'e];exact mul_dvd_mul_left π hta₂'
 obtain ⟨L₁,hL₁,h1⟩:=exists_primary_factor_list ha₁
 have hdvd:a₁ ∣ a₂:=by rw [h1];exact hlist_dvd L₁ a₂ hL₁ ha₂ (by rw [← h1,hna₁]) (by rw [← h1];exact (dvd_mul_right a₁ b₁).trans (by rw [heq]))
 obtain ⟨c,_,hce⟩:=Eis.isPrimary_dvd_of_primary ha₁ ha₂ hdvd
 have hpos:0 < m:=by
  rw [← hna₁];exact Nat.pos_of_ne_zero (mt (Eis.norm_eq_zero_iff _).mp (Eis.isPrimary_ne_zero ha₁))
 have hcn:c.norm=1:=mul_left_cancel₀ hpos.ne' (show m*c.norm=m*1 by
  calc m*c.norm=a₁.norm*c.norm:=by rw [hna₁]
    _ = (a₁ * c).norm:=(Eis.norm_mul a₁ c).symm
    _ = a₂.norm:=by rw [← hce]
    _ = m*1:=by rw [hna₂,mul_one])
 have ha_eq:a₁ = a₂:=Eis.isPrimary_of_associated ha₁ ha₂ ⟨((Eis.norm_eq_one_iff c).mp hcn).unit,by
  change a₁ * c=a₂;exact hce.symm⟩
 have hb_eq:b₁ = b₂:=by
  have hmul:a₂ * b₁ = a₂ * b₂:=by rwa [ha_eq] at heq
  exact mul_left_cancel₀ (Eis.isPrimary_ne_zero ha₂) hmul
 exact ⟨ha_eq,hb_eq⟩
lemma aEis_mul_coprime {m n:ℕ} (hcop:Nat.Coprime m n):aEis (m*n)=aEis m*aEis n:=by
 unfold aEis
 rw [Finset.sum_mul]
 simp_rw [Finset.mul_sum]
 rw [← Finset.sum_product']
 symm
 refine Finset.sum_bij (fun p _=>p.1*p.2) ?_ ?_ ?_ ?_
 · rintro ⟨a,b⟩ hp
   simp only [Finset.mem_product,mem_primNorm_iff] at hp ⊢
   exact ⟨Eis.isPrimary_mul hp.1.1 hp.2.1,by rw [Eis.norm_mul,hp.1.2,hp.2.2]⟩
 · rintro ⟨a₁,b₁⟩ h1 ⟨a₂,b₂⟩ h2 heq
   simp only [Finset.mem_product,mem_primNorm_iff] at h1 h2
   have ⟨ha,hb⟩:=primary_split_unique h1.1.1 h1.2.1 h2.1.1 h2.2.1 h1.1.2 h1.2.2 h2.1.2 h2.2.2 hcop heq
   exact Prod.ext ha hb
 · intro x hx
   rw [mem_primNorm_iff] at hx
   obtain ⟨a,b,ha,hb,hna,hnb,hxe⟩:=primary_split_coprime hx.1 hx.2 hcop
   exact ⟨(a,b),by simp [mem_primNorm_iff,ha,hb,hna,hnb],hxe.symm⟩
 · rintro ⟨a,b⟩ _;exact (Eis.chi_mul a b).symm
lemma not_exists_norm_two:¬ ∃ x:Eis,x.norm=2:=by
 rintro ⟨x,hx⟩
 have h1:x.a^2-x.a*x.b+x.b^2=2:=by
  have:(x.norm:ℤ)=2:=by rw [hx];rfl
  rw [Eis.norm_coe] at this;unfold Eis.normZ at this;exact this
 have hm:=congr_arg (· % 4) h1
 have ha:=Int.emod_nonneg x.a (by decide:(4:ℤ)≠0)
 have ha2:=Int.emod_lt_of_pos x.a (by decide:(0:ℤ) < 4)
 have hb:=Int.emod_nonneg x.b (by decide:(4:ℤ)≠0)
 have hb2:=Int.emod_lt_of_pos x.b (by decide:(0:ℤ) < 4)
 have hm':((x.a % 4)^2-(x.a % 4)*(x.b % 4)+(x.b % 4)^2) % 4=2:=by
  have:(x.a^2-x.a*x.b+x.b^2) % 4=2:=by rw [hm];decide
  rw [← this];simp [pow_two,Int.add_emod,Int.sub_emod,Int.mul_emod]
 have hx4:x.a % 4=0∨x.a % 4=1∨x.a % 4=2∨x.a % 4=3:=by omega
 have hy4:x.b % 4=0∨x.b % 4=1∨x.b % 4=2∨x.b % 4=3:=by omega
 rcases hx4 with h | h | h | h <;> rcases hy4 with k | k | k | k <;> rw [h,k] at hm' <;> norm_num at hm'
lemma not_exists_norm_mod3_eq2 {p:ℕ} (hp:p.Prime) (hmod:p % 3=2) :
 ¬ ∃ x:Eis,x.norm=p:=by
 by_cases h2:p=2
 · subst h2;exact not_exists_norm_two
 haveI:Fact p.Prime:=⟨hp⟩
 have hp_odd:p≠2:=h2
 have hp3:p≠3:=by omega
 rintro ⟨x,hx⟩
 have h1:x.a^2-x.a*x.b+x.b^2=(p:ℤ):=by
  have:(x.norm:ℤ)=(p:ℤ):=congr_arg Nat.cast hx
  rw [Eis.norm_coe] at this;unfold Eis.normZ at this;exact this
 have h4:(2*x.a-x.b)^2+3*x.b^2=4*(p:ℤ):=by linarith
 have hb_ne:((x.b:ℤ):ZMod p)≠0:=by
  intro hb0
  have hpd_b:(p:ℤ) ∣ x.b:=(ZMod.intCast_zmod_eq_zero_iff_dvd x.b p).mp hb0
  have hpd_a:(p:ℤ) ∣ 2*x.a-x.b:=by
   have:(p:ℤ) ∣ (2*x.a-x.b)^2:=by
    have hsq:(p:ℤ) ∣ 3*x.b^2:=dvd_mul_of_dvd_right (dvd_pow hpd_b (by decide)) 3
    have h4p:(p:ℤ) ∣ 4*(p:ℤ):=dvd_mul_left _ _
    have:(2*x.a-x.b)^2=4*(p:ℤ)-3*x.b^2:=by linarith
    rw [this];exact dvd_sub h4p hsq
   have hpr:Prime (p:ℤ):=Nat.prime_iff_prime_int.mp hp
   exact hpr.dvd_of_dvd_pow this
  have hp_sq_dvd:(p:ℤ)^2 ∣ 4*(p:ℤ):=by
   rw [← h4];exact dvd_add (pow_dvd_pow_of_dvd hpd_a 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpd_b 2) 3)
  have hp_dvd_4:(p:ℤ) ∣ 4:=by
   obtain ⟨k,hk⟩:=hp_sq_dvd
   refine ⟨k,mul_left_cancel₀ (show (p:ℤ)≠0 by exact_mod_cast hp.ne_zero) ?_⟩
   linarith
  have:p ≤ 4:=Int.ofNat_le.mp (Int.le_of_dvd (by decide) hp_dvd_4)
  have:=hp.two_le;omega
 have hsq_neg3:IsSquare (-3:ZMod p):=by
  refine ⟨((2*x.a-x.b:ℤ):ZMod p)*((x.b:ℤ):ZMod p)⁻¹,?_⟩
  have hz:(((2*x.a-x.b:ℤ):ZMod p))^2+3*(((x.b:ℤ):ZMod p))^2=0:=by
   have:(((2*x.a-x.b)^2+3*x.b^2:ℤ):ZMod p)=((4*(p:ℤ):ℤ):ZMod p):=
    congr_arg Int.cast h4
   simpa using this
  have hinv:(((x.b:ℤ):ZMod p)*((x.b:ℤ):ZMod p)⁻¹)=1:=mul_inv_cancel₀ hb_ne
  calc (-3:ZMod p)=(-3)*(((x.b:ℤ):ZMod p)*((x.b:ℤ):ZMod p)⁻¹)^2:=by rw [hinv];simp
    _ = (-(3*(((x.b:ℤ):ZMod p))^2))*(((x.b:ℤ):ZMod p)⁻¹)^2:=by ring
    _ = (((2*x.a-x.b:ℤ):ZMod p))^2*(((x.b:ℤ):ZMod p)⁻¹)^2:=by
        have:-(3*(((x.b:ℤ):ZMod p))^2)=(((2*x.a-x.b:ℤ):ZMod p))^2:=by
          linear_combination -hz
        rw [this]
    _ = _:=by ring
 obtain ⟨t,ht⟩:=hsq_neg3
 have h2ne:(2:ZMod p)≠0:=by
  intro h0;have:=(ZMod.natCast_eq_zero_iff 2 p).mp h0
  have:=Nat.le_of_dvd (by decide) this;have:=hp.two_le;omega
 let w:ZMod p:=(-1+t)*(2:ZMod p)⁻¹
 have hw_quad:w^2+w+1=0:=by
  dsimp [w];field_simp [h2ne];linear_combination -ht
 have hw_cube:w^3=1:=by linear_combination (w-1)*hw_quad
 have hw_ne1:w≠1:=by
  intro h1;rw [h1] at hw_quad
  have h30:(3:ZMod p)=0:=by linear_combination hw_quad
  have h3d:p ∣ 3:=(ZMod.natCast_eq_zero_iff 3 p).mp h30
  exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide:Nat.Prime 3)).mp h3d)
 have hw_ne0:w≠0:=by intro h0;rw [h0] at hw_cube;norm_num at hw_cube
 let wu:(ZMod p)ˣ:=Units.mk0 w hw_ne0
 have hord:orderOf wu=3:=by
  have hd:orderOf wu ∣ 3:=orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [wu] using hw_cube))
  have hne1:orderOf wu≠1:=fun h=>hw_ne1 (congr_arg Units.val (orderOf_eq_one_iff.mp h))
  rcases (by decide:Nat.Prime 3).eq_one_or_self_of_dvd _ hd with h | h
  · exact absurd h hne1
  · exact h
 have hdiv:3 ∣ p-1:=by
  rw [← hord,show p-1=Fintype.card (ZMod p)ˣ by rw [ZMod.card_units_eq_totient,Nat.totient_prime hp]]
  exact orderOf_dvd_card
 omega
lemma irred_of_not_exists_norm_p {p:ℕ} (hp:p.Prime) (hno:¬ ∃ x:Eis,x.norm=p) :
 Irreducible (p:Eis):=by
 refine ⟨fun hu => ?_,fun a b hab => ?_⟩
 · have:=(Eis.norm_eq_one_iff (p:Eis)).mpr hu
   rw [eis_norm_natCast_sq] at this
   have:=hp.two_le;nlinarith
 · have hmul:a.norm*b.norm=p^2:=by rw [← Eis.norm_mul,← hab,eis_norm_natCast_sq]
   have hd:a.norm ∣ p^2:=⟨b.norm,hmul.symm⟩
   rw [Nat.dvd_prime_pow hp] at hd
   obtain ⟨k,hk,heq⟩:=hd
   have hk_cases:k=0∨k=1∨k=2:=by omega
   rcases hk_cases with rfl | rfl | rfl
   · exact Or.inl ((Eis.norm_eq_one_iff a).mp (by simpa using heq))
   · exact absurd ⟨a,by simpa using heq⟩ hno
   · have hb:b.norm=1:=mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
      (by rw [← heq,hmul,mul_one];exact heq.symm)
     exact Or.inr ((Eis.norm_eq_one_iff b).mp hb)
lemma aEis_inert_prime_pow {p:ℕ} (hp:p.Prime) (hmod:p % 3=2) (k:ℕ) :
 aEis (p^k)=if Even k then (Eis.chi (-(p:Eis)))^(k/2) else 0:=by
 have hirr:Irreducible (p:Eis):=irred_of_not_exists_norm_p hp (not_exists_norm_mod3_eq2 hp hmod)
 have hpp:Eis.isPrimary (-(p:Eis)):=by
  unfold Eis.isPrimary;simp;omega
 have hpn:(-(p:Eis)).norm=p^2:=by rw [Eis.norm_neg,eis_norm_natCast_sq]
 have hirr':Irreducible (-(p:Eis)):=(Associated.neg_right (Associated.refl (p:Eis))).irreducible hirr
 have hprim_eq:∀ x:Eis,Eis.isPrimary x → x.norm=p^k → Even k∧x=(-(p:Eis))^(k/2):=by
  intro x hxp hxn
  obtain ⟨L,hL,hxL⟩:=exists_primary_factor_list hxp
  have hall:∀ π∈L,π = -(p:Eis):=by
   intro π hπ
   have ⟨hπp,hπi⟩:=hL π hπ
   have hπd : π.norm ∣ p^k:=by
    rw [← hxn,hxL,list_prod_norm]
    exact List.dvd_prod (List.mem_map.mpr ⟨π,hπ,rfl⟩)
   rw [Nat.dvd_prime_pow hp] at hπd
   obtain ⟨j,_,hj⟩:=hπd
   have hπp_dvd : π ∣ (-(p:Eis)):=by
    obtain ⟨q,hq,hqq⟩:=prime_norm_eq_p_or_sq hπi
    have hqp:q=p:=by
     have:q ∣ p^k:=by
      have hq_d:q ∣ π.norm:=by
       rcases hqq with h | h
       · rw [h]
       · rw [h];exact dvd_pow_self q (by decide)
      have hq_j : π.norm ∣ p^k:=by
       rw [hj];exact pow_dvd_pow p (by omega:j ≤ k)
      exact hq_d.trans hq_j
     exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow this)
    subst hqp
    have : π ∣ (q:Eis):=by
     have hd_pk : π ∣ (q^k:ℕ):=by
      refine ⟨Eis.conj π * (((q^k / π.norm:ℕ):Eis)),?_⟩
      have hdiv : π.norm*(q^k / π.norm)=q^k:=
       Nat.mul_div_cancel' (by rw [hj];exact pow_dvd_pow q (by omega:j ≤ k))
      rw [← mul_assoc,Eis.mul_conj]
      have h1:(π.normZ:Eis)=((π.norm:ℕ):Eis):=by
       rw [← Eis.norm_coe];rfl
      rw [h1,← Nat.cast_mul,hdiv]
     have hpr:=Eis.prime_of_irreducible hπi
     have : π ∣ (q:Eis)^k:=by simpa [Nat.cast_pow] using hd_pk
     exact hpr.dvd_of_dvd_pow this
    exact this.trans (dvd_neg.mpr (dvd_refl _))
   obtain ⟨c,_,hce⟩:=Eis.isPrimary_dvd_of_primary hπp hpp hπp_dvd
   have hcu:IsUnit c:=(hirr'.isUnit_or_isUnit hce).resolve_left hπi.not_isUnit
   exact Eis.isPrimary_of_associated hπp hpp ⟨hcu.unit,by rw [hce];simp⟩
  have hL_rep:L=List.replicate L.length (-(p:Eis)):=List.eq_replicate_iff.mpr ⟨rfl,hall⟩
  have hx_pow:x=(-(p:Eis))^L.length:=by
   have:L.prod=(-(p:Eis))^L.length:=by
    rw [hL_rep,List.prod_replicate,List.length_replicate]
   rw [hxL,this]
  have hnorm_eq:p^(2*L.length)=p^k:=by
   rw [← hxn,hx_pow,eis_norm_pow,hpn,← pow_mul]
  have hk_eq:k=2*L.length:=(Nat.pow_right_injective hp.two_le hnorm_eq).symm
  exact ⟨⟨L.length,by omega⟩,by rw [hx_pow,hk_eq,Nat.mul_div_cancel_left _ (by decide)]⟩
 unfold aEis
 by_cases hev:Even k
 · rw [if_pos hev]
   have hset:primNorm (p^k) = {(-(p:Eis))^(k/2)}:=by
    ext x;simp only [mem_primNorm_iff,Finset.mem_singleton]
    constructor
    · rintro ⟨hxp,hxn⟩;exact (hprim_eq x hxp hxn).2
    · rintro rfl;refine ⟨Eis.isPrimary_pow hpp _,?_⟩
      rw [eis_norm_pow,hpn,← pow_mul];congr 1
      obtain ⟨m,rfl⟩:=hev;omega
   rw [hset,Finset.sum_singleton,Eis.chi_pow_eq]
 · rw [if_neg hev]
   have hset:primNorm (p^k) = ∅:=by
    ext x;simp only [mem_primNorm_iff,Finset.notMem_empty,iff_false]
    rintro ⟨hxp,hxn⟩;exact hev (hprim_eq x hxp hxn).1
   rw [hset,Finset.sum_empty]
lemma aEis_two_pow (k:ℕ):aEis (2^k)=if k=0 then 1 else 0:=by
 rw [aEis_inert_prime_pow Nat.prime_two (by decide) k]
 by_cases hk:k=0
 · subst hk;simp
 · rw [if_neg hk]
   split_ifs with hev
   · have hk2:k/2≠0:=by obtain ⟨m,rfl⟩:=hev;omega
     have hchi2:Eis.chi (-((2:ℕ):Eis))=0:=by
      rw [Eis.chi_neg];exact (Eis.chi_eq_zero_iff_even ((2:ℕ):Eis)).mpr (dvd_refl _)
     rw [hchi2,zero_pow hk2]
   · rfl
lemma aEis_three_pow (k:ℕ):aEis (3^k)=if k=0 then 1 else 0:=by
 by_cases hk:k=0
 · subst hk;simp [aEis_one]
 · rw [if_neg hk];unfold aEis
   have hset:primNorm (3^k) = ∅:=by
    ext x;simp only [mem_primNorm_iff,Finset.notMem_empty,iff_false]
    rintro ⟨hxp,hxn⟩
    have h1:=Eis.norm_mod_three_of_isPrimary hxp
    rw [hxn] at h1
    have h3:3 ∣ 3^k:=dvd_pow_self 3 hk
    omega
   rw [hset,Finset.sum_empty]
lemma aEis_mod3_eq2_pow {p:ℕ} (hp:p.Prime) (hmod:p % 3=2) (h2:p≠2) (k:ℕ) :
 aEis (p^k)=if Even k then 1 else 0:=by
 rw [aEis_inert_prime_pow hp hmod k]
 have hodd:p % 2=1:=hp.eq_two_or_odd.resolve_left h2
 have hchi:Eis.chi (-(p:Eis))=1:=by
  rw [Eis.chi_neg];unfold Eis.chi
  simp [show (p:ℤ) % 2=1 by omega]
 simp [hchi]
lemma aEis_mod3_eq1_pow {p:ℕ} (hp:p.Prime) (hmod:p % 3=1) (k:ℕ) :
 aEis (p^k) =
  haveI:=Classical.propDecidable
  if ∃ y:ZMod p,y^3=2 then (k+1:ℂ)
  else if k % 3=0 then 1 else if k % 3=1 then -1 else 0:=by
 obtain ⟨π,hπp,hπn,hpeq,hne_conj,hrec⟩:=Eis.cubic_reciprocity_two hp hmod
 have hπcp:Eis.isPrimary (Eis.conj π):=Eis.isPrimary_conj hπp
 have hπcn:(Eis.conj π).norm=p:=by rw [Eis.norm_conj,hπn]
 have hπi:Irreducible π:=Eis.irreducible_of_norm_prime (by rwa [hπn])
 have hπci:Irreducible (Eis.conj π):=Eis.irreducible_of_norm_prime (by rwa [hπcn])
 have hπ_pr:=Eis.prime_of_irreducible hπi
 have hπc_pr:=Eis.prime_of_irreducible hπci
 have hprim_mem (x:Eis):x∈primNorm (p^k)↔∃ j ≤ k,x = π ^ j*(Eis.conj π)^(k-j):=by
  rw [mem_primNorm_iff]
  constructor
  · rintro ⟨hxp,hxn⟩
    obtain ⟨L,hL,hxL⟩:=exists_primary_factor_list hxp
    have hall:∀ q∈L,q = π∨q=Eis.conj π:=by
     intro q hq
     have ⟨hqp,hqi⟩:=hL q hq
     have hqd:q ∣ (p:Eis)^k:=by
      have:q ∣ x:=hxL▸List.dvd_prod hq
      have:q.norm ∣ p^k:=by rw [← hxn];exact norm_dvd_of_dvd this
      rw [Nat.dvd_prime_pow hp] at this
      obtain ⟨j,_,hj⟩:=this
      have hq_div_pk:q ∣ (p^k:ℕ):=by
       refine ⟨Eis.conj q*((p^k/q.norm:ℕ):Eis),?_⟩
       have hdiv:q.norm*(p^k/q.norm)=p^k:=
        Nat.mul_div_cancel' (by rw [hj];exact pow_dvd_pow p (by omega:j ≤ k))
       rw [← mul_assoc,Eis.mul_conj]
       have h1:(q.normZ:Eis)=((q.norm:ℕ):Eis):=by
        rw [← Eis.norm_coe];rfl
       rw [h1,← Nat.cast_mul,hdiv]
      simpa [Nat.cast_pow] using hq_div_pk
     have hq_p:q ∣ (p:Eis):=(Eis.prime_of_irreducible hqi).dvd_of_dvd_pow hqd
     rw [hpeq] at hq_p
     rcases (Eis.prime_of_irreducible hqi).dvd_or_dvd hq_p with h1 | h2
     · obtain ⟨c,_,hce⟩:=Eis.isPrimary_dvd_of_primary hqp hπp h1
       have hcu:=(hπi.isUnit_or_isUnit hce).resolve_left hqi.not_isUnit
       exact Or.inl (Eis.isPrimary_of_associated hqp hπp ⟨hcu.unit,by rw [hce];simp⟩)
     · obtain ⟨c,_,hce⟩:=Eis.isPrimary_dvd_of_primary hqp hπcp h2
       have hcu:=(hπci.isUnit_or_isUnit hce).resolve_left hqi.not_isUnit
       exact Or.inr (Eis.isPrimary_of_associated hqp hπcp ⟨hcu.unit,by rw [hce];simp⟩)
    classical
    let L₁:=L.filter (· == π)
    let L₂:=L.filter (fun q => !(q == π))
    have hperm:L.Perm (L₁ ++ L₂):=(List.filter_append_perm _ L).symm
    have hL₁_eq:L₁ = List.replicate L₁.length π:=
     List.eq_replicate_iff.mpr ⟨rfl,fun q hq=>by simpa using (List.mem_filter.mp hq).2⟩
    have hL₂_eq:L₂ = List.replicate L₂.length (Eis.conj π):=
     List.eq_replicate_iff.mpr ⟨rfl,fun q hq=>by
      have h1:=List.mem_filter.mp hq
      have hne:q≠π:=by simpa using h1.2
      exact (hall q h1.1).resolve_left hne⟩
    have hx_eq:x = π ^ L₁.length*(Eis.conj π)^L₂.length:=by
     calc x=L.prod:=hxL
       _ = (L₁ ++ L₂).prod:=hperm.prod_eq
       _ = L₁.prod*L₂.prod:=List.prod_append
       _ = π ^ L₁.length*(Eis.conj π)^L₂.length:=by
           congr 1
           · rw [hL₁_eq,List.prod_replicate,List.length_replicate]
           · rw [hL₂_eq,List.prod_replicate,List.length_replicate]
    have hlen:L₁.length+L₂.length=k:=by
     have h1:p^(L₁.length+L₂.length)=p^k:=by
      rw [← hxn,hx_eq,Eis.norm_mul,eis_norm_pow,eis_norm_pow,hπn,hπcn,← pow_add]
     exact Nat.pow_right_injective hp.two_le h1
    exact ⟨L₁.length,by omega,by rw [hx_eq,show L₂.length=k-L₁.length by omega]⟩
  · rintro ⟨j,hj,rfl⟩
    refine ⟨Eis.isPrimary_mul (Eis.isPrimary_pow hπp j) (Eis.isPrimary_pow hπcp (k-j)),?_⟩
    rw [Eis.norm_mul,eis_norm_pow,eis_norm_pow,hπn,hπcn,← pow_add,show j+(k-j)=k by omega]
 have hinj:∀ j₁ j₂ : ℕ,j₁ ≤ k → j₂ ≤ k →
  π ^ j₁ * (Eis.conj π)^(k-j₁) = π ^ j₂ * (Eis.conj π)^(k-j₂) → j₁ = j₂:=by
  intro j₁ j₂ hj₁ hj₂ heq
  have hnot_dvd:¬ π ∣ Eis.conj π:=by
   intro hd
   obtain ⟨c,_,hce⟩:=Eis.isPrimary_dvd_of_primary hπp hπcp hd
   have hcu:=(hπci.isUnit_or_isUnit hce).resolve_left hπi.not_isUnit
   exact hne_conj (Eis.isPrimary_of_associated hπp hπcp ⟨hcu.unit,by rw [hce];simp⟩)
  by_contra hne
  have hlt:j₁ < j₂∨j₂ < j₁:=lt_or_gt_of_ne hne
  have hstep (a b:ℕ) (ha:a ≤ k) (hb:b ≤ k) (hab:a < b)
   (h : π ^ a*(Eis.conj π)^(k-a) = π ^ b*(Eis.conj π)^(k-b)):False:=by
   have h1 : π ^ a*(Eis.conj π)^(k-a) = π ^ a*(π ^ (b-a)*(Eis.conj π)^(k-b)):=by
    rw [← mul_assoc,← pow_add,show a+(b-a)=b by omega,h]
   have h2:=mul_left_cancel₀ (pow_ne_zero a (Eis.isPrimary_ne_zero hπp)) h1
   have h3 : π ∣ (Eis.conj π)^(k-a):=by
    rw [h2]
    exact (dvd_pow_self π (by omega:b-a≠0)).trans (dvd_mul_right _ _)
   exact hnot_dvd (hπ_pr.dvd_of_dvd_pow h3)
  rcases hlt with h | h
  · exact hstep j₁ j₂ hj₁ hj₂ h heq
  · exact hstep j₂ j₁ hj₂ hj₁ h heq.symm
 unfold aEis
 have hsum_eq:∑ x∈primNorm (p^k),Eis.chi x =
  ∑ j∈Finset.range (k+1),Eis.chi π ^ j*(starRingEnd ℂ (Eis.chi π))^(k-j):=by
  symm
  refine Finset.sum_bij (fun j _ => π ^ j*(Eis.conj π)^(k-j)) ?_ ?_ ?_ ?_
  · intro j hj;exact (hprim_mem _).mpr ⟨j,Nat.lt_succ_iff.mp (Finset.mem_range.mp hj),rfl⟩
  · intro j₁ h₁ j₂ h₂ heq
    exact hinj j₁ j₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp h₁))
     (Nat.lt_succ_iff.mp (Finset.mem_range.mp h₂)) heq
  · intro x hx;obtain ⟨j,hj,rfl⟩:=(hprim_mem x).mp hx
    exact ⟨j,Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj),rfl⟩
  · intro j _;rw [Eis.chi_mul,Eis.chi_pow_eq,Eis.chi_pow_eq,Eis.chi_conj]
 rw [hsum_eq]
 by_cases hcube:∃ y:ZMod p,y^3=2
 · rw [if_pos hcube,hrec.mpr hcube];simp
 · rw [if_neg hcube]
   have hchi_ne1:Eis.chi π≠1:=mt hrec.mp hcube
   have hchi_ne0:Eis.chi π≠0:=by
    intro h0
    have hd:=(Eis.chi_eq_zero_iff_even π).mp h0
    have h4d:4 ∣ p:=by
     rw [← hπn];simpa [show (2:Eis).norm=4 by decide] using norm_dvd_of_dvd hd
    have hp4:=hp.eq_one_or_self_of_dvd 4 h4d
    rcases hp4 with h | h
    · norm_num at h
    · subst h;exact absurd hp (by decide)
   have hchi_cube:Eis.chi π ^ 3=1:=by
    have ha:=Int.emod_nonneg π.a (by decide:(2:ℤ)≠0)
    have ha2:=Int.emod_lt_of_pos π.a (by decide:(0:ℤ) < 2)
    have hb:=Int.emod_nonneg π.b (by decide:(2:ℤ)≠0)
    have hb2:=Int.emod_lt_of_pos π.b (by decide:(0:ℤ) < 2)
    unfold Eis.chi at hchi_ne0 ⊢
    have hx2 : π.a % 2=0∨π.a % 2=1:=by omega
    have hy2 : π.b % 2=0∨π.b % 2=1:=by omega
    rcases hx2 with h | h <;> rcases hy2 with m | m <;> simp only [h,m] at hchi_ne0 ⊢
    · exact absurd rfl hchi_ne0
    · norm_num;exact Eis.ωC_cube
    · norm_num
    · norm_num;linear_combination (Eis.ωC^3+1)*Eis.ωC_cube
   have hsum_w:1+Eis.chi π + Eis.chi π ^ 2=0:=by
    have hfac:(Eis.chi π - 1)*(1+Eis.chi π + Eis.chi π ^ 2)=0:=by
     linear_combination hchi_cube
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hchi_ne1)
   have hconj_eq:starRingEnd ℂ (Eis.chi π)=Eis.chi π ^ 2:=by
    have h1:=hchi_cube
    have h2:=Eis.chi_conj π
    have hmul:Eis.chi π * starRingEnd ℂ (Eis.chi π)=1:=by
     rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
     have hn:‖Eis.chi π‖=1:=by
      have ha:=Int.emod_nonneg π.a (by decide:(2:ℤ)≠0)
      have ha2:=Int.emod_lt_of_pos π.a (by decide:(0:ℤ) < 2)
      have hb:=Int.emod_nonneg π.b (by decide:(2:ℤ)≠0)
      have hb2:=Int.emod_lt_of_pos π.b (by decide:(0:ℤ) < 2)
      unfold Eis.chi at hchi_ne0 ⊢
      have hx2 : π.a % 2=0∨π.a % 2=1:=by omega
      have hy2 : π.b % 2=0∨π.b % 2=1:=by omega
      rcases hx2 with h | h <;> rcases hy2 with m | m
      · exfalso;simp [h,m] at hchi_ne0
      · simp [h,m,Eis.ωC_norm]
      · simp [h,m]
      · simp [h,m,Eis.ωC_norm]
     simp [hn]
    exact mul_left_cancel₀ hchi_ne0 (by linear_combination hmul-h1)
   simp_rw [hconj_eq]
   have hterm (j:ℕ) (hj:j∈Finset.range (k+1)) :
    Eis.chi π ^ j*(Eis.chi π ^ 2)^(k-j)=Eis.chi π ^ (2*k-j):=by
    rw [← pow_mul,← pow_add];congr 1;have:=Finset.mem_range.mp hj;omega
   have hterm_eq:∀ j∈Finset.range (k+1),
    Eis.chi π ^ j*(Eis.chi π ^ 2)^(k-j)=Eis.chi π ^ (2*k)*(Eis.chi π ^ 2)^j:=by
    intro j hj
    rw [hterm j hj,← pow_mul,← pow_add]
    have hpow_mod (n:ℕ):Eis.chi π ^ n=Eis.chi π ^ (n % 3):=by
     conv_lhs=>rw [← Nat.div_add_mod n 3]
     rw [pow_add,pow_mul,hchi_cube,one_pow,one_mul]
    rw [hpow_mod (2*k-j),hpow_mod (2*k+2*j)]
    have hjk:j ≤ k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub_mod:(2*k-j) % 3=(2*k+2*j) % 3:=by omega
    rw [hsub_mod]
   rw [Finset.sum_congr rfl hterm_eq,← Finset.mul_sum]
   set w:=Eis.chi π
   have hpow_mod (n:ℕ):w^n=w^(n % 3):=by
    conv_lhs=>rw [← Nat.div_add_mod n 3]
    rw [pow_add,pow_mul,hchi_cube,one_pow,one_mul]
   have hgeom:∀ m:ℕ,∑ j∈Finset.range (m+1),(w^2)^j =
    if m % 3=0 then 1 else if m % 3=1 then -w else 0:=by
    intro m
    induction m with
    | zero=>simp
    | succ m ih =>
     rw [Finset.sum_range_succ,ih]
     have hm3:m % 3=0∨m % 3=1∨m % 3=2:=by omega
     rcases hm3 with h | h | h
     · rw [if_pos h,if_neg (by omega),if_pos (by omega)]
       rw [← pow_mul,hpow_mod,show (2*(m+1)) % 3=2 by omega];linear_combination hsum_w
     · rw [if_neg (by omega),if_pos h,if_neg (by omega),if_neg (by omega)]
       rw [← pow_mul,hpow_mod,show (2*(m+1)) % 3=1 by omega];simp
     · rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]
       rw [← pow_mul,hpow_mod,show (2*(m+1)) % 3=0 by omega];simp
   rw [hgeom k]
   have hk3:k % 3=0∨k % 3=1∨k % 3=2:=by omega
   rcases hk3 with h | h | h
   · rw [if_pos h,if_pos h,hpow_mod,show (2*k) % 3=0 by omega];simp
   · rw [if_neg (by omega),if_pos h,if_neg (by omega),if_pos h,hpow_mod,
      show (2*k) % 3=2 by omega]
     linear_combination -hchi_cube
   · simp [h]
def isCubeTwo (p:ℕ):Prop:=∃ y:ZMod p,y^3=2
def cK (n:ℕ):ℂ:=∑ d∈n.divisors,aEis d
lemma cK_zero:cK 0=0:=by simp [cK]
lemma cK_one:cK 1=1:=by simp [cK,aEis_one]
lemma cK_mul_coprime {m n:ℕ} (hcop:Nat.Coprime m n):cK (m*n)=cK m*cK n:=by
 unfold cK
 rw [Finset.sum_mul]
 simp_rw [Finset.mul_sum]
 rw [← Finset.sum_product']
 symm
 refine Finset.sum_bij (fun p _=>p.1*p.2) ?_ ?_ ?_ ?_
 · rintro ⟨a,b⟩ hp
   simp only [Finset.mem_product,Nat.mem_divisors] at hp ⊢
   exact ⟨Nat.mul_dvd_mul hp.1.1 hp.2.1,mul_ne_zero hp.1.2 hp.2.2⟩
 · rintro ⟨a₁,b₁⟩ h1 ⟨a₂,b₂⟩ h2 heq
   simp only [Finset.mem_product,Nat.mem_divisors] at h1 h2
   have hca:Nat.Coprime a₁ b₂:=(hcop.coprime_dvd_left h1.1.1).coprime_dvd_right h2.2.1
   have hcb:Nat.Coprime b₁ a₂:=(hcop.symm.coprime_dvd_left h1.2.1).coprime_dvd_right h2.1.1
   have hd1:a₁ ∣ a₂:=hca.dvd_of_dvd_mul_right ⟨b₁,heq.symm⟩
   have hd2:a₂ ∣ a₁:=hcb.symm.dvd_of_dvd_mul_right ⟨b₂,heq⟩
   have ha:a₁ = a₂:=Nat.dvd_antisymm hd1 hd2
   have hb:b₁ = b₂:=by
    have ha1_pos:0 < a₁:=Nat.pos_of_dvd_of_pos h1.1.1 (Nat.pos_of_ne_zero fun hm0=>by
     subst hm0;exact h1.1.2 (by simp))
    have heq':a₁ * b₁ = a₁ * b₂:=by
     have h0:a₁ * b₁ = a₂ * b₂:=heq
     rwa [← ha] at h0
    exact mul_left_cancel₀ ha1_pos.ne' heq'
   exact Prod.ext ha hb
 · intro d hd
   simp only [Nat.mem_divisors] at hd
   refine ⟨(Nat.gcd d m,Nat.gcd d n),?_,?_⟩
   · simp only [Finset.mem_product,Nat.mem_divisors]
     exact ⟨⟨Nat.gcd_dvd_right d m,fun hm0=>hd.2 (by simp [hm0])⟩,
      ⟨Nat.gcd_dvd_right d n,fun hn0=>hd.2 (by simp [hn0])⟩⟩
   · exact eis_gcd_mul_gcd_eq hcop hd.1
 · rintro ⟨a,b⟩ hp
   simp only [Finset.mem_product,Nat.mem_divisors] at hp
   exact (aEis_mul_coprime ((hcop.coprime_dvd_left hp.1.1).coprime_dvd_right hp.2.1)).symm
lemma cK_prime_pow_sum {p:ℕ} (hp:p.Prime) (k:ℕ) :
 cK (p^k) = ∑ j∈Finset.range (k+1),aEis (p^j):=by
 unfold cK
 rw [Nat.divisors_prime_pow hp,Finset.sum_map]
 rfl
lemma cK_two_pow (k:ℕ):cK (2^k)=1:=by
 rw [cK_prime_pow_sum Nat.prime_two]
 simp_rw [aEis_two_pow]
 rw [Finset.sum_ite_eq' _ 0]
 simp
lemma cK_three_pow (k:ℕ):cK (3^k)=1:=by
 rw [cK_prime_pow_sum (by decide:Nat.Prime 3)]
 simp_rw [aEis_three_pow]
 rw [Finset.sum_ite_eq' _ 0]
 simp
lemma cK_mod3_eq2_pow {p:ℕ} (hp:p.Prime) (hmod:p % 3=2) (h2:p≠2) (k:ℕ) :
 cK (p^k)=((k/2+1:ℕ):ℂ):=by
 rw [cK_prime_pow_sum hp]
 induction k with
 | zero=>simp [aEis_one]
 | succ k ih =>
  rw [Finset.sum_range_succ,ih,aEis_mod3_eq2_pow hp hmod h2 (k+1)]
  by_cases hev:Even (k+1)
  · rw [if_pos hev];obtain ⟨m,hm⟩:=hev
    have:(k+1)/2=k/2+1:=by omega
    rw [this];push_cast;ring
  · rw [if_neg hev,add_zero]
    have:(k+1)/2=k/2:=by
     have:Odd (k+1):=Nat.not_even_iff_odd.mp hev
     obtain ⟨m,hm⟩:=this;omega
    rw [this]
lemma cK_mod3_eq1_nocube_pow {p:ℕ} (hp:p.Prime) (hmod:p % 3=1) (hnc:¬ isCubeTwo p) (k:ℕ) :
 cK (p^k)=if k % 3=0 then 1 else 0:=by
 classical
 rw [cK_prime_pow_sum hp]
 induction k with
 | zero=>simp [aEis_one]
 | succ k ih =>
  rw [Finset.sum_range_succ,ih,aEis_mod3_eq1_pow hp hmod (k+1)]
  have hnc':¬ ∃ y:ZMod p,y^3=2:=hnc
  simp only [hnc',if_false]
  have hk3:k % 3=0∨k % 3=1∨k % 3=2:=by omega
  rcases hk3 with h | h | h <;> simp [h,show (k+1) % 3=(k % 3+1) % 3 by omega]
lemma cK_mod3_eq1_cube_pow {p:ℕ} (hp:p.Prime) (hmod:p % 3=1) (hc:isCubeTwo p) (k:ℕ) :
 cK (p^k)=(((k+1)*(k+2)/2:ℕ):ℂ):=by
 classical
 rw [cK_prime_pow_sum hp]
 induction k with
 | zero=>simp [aEis_one]
 | succ k ih =>
  rw [Finset.sum_range_succ,ih,aEis_mod3_eq1_pow hp hmod (k+1)]
  have hc':∃ y:ZMod p,y^3=2:=hc
  simp only [hc',if_true]
  have hnat:(k+1)*(k+2)/2+(k+2)=(k+2)*(k+3)/2:=by
   have h1:2*((k+1)*(k+2)/2)=(k+1)*(k+2):=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k+1)))
   have h2:2*((k+2)*(k+3)/2)=(k+2)*(k+3):=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k+2)))
   have:2*((k+1)*(k+2)/2+(k+2))=2*((k+2)*(k+3)/2):=by
    linarith
   exact mul_left_cancel₀ (by decide:(2:ℕ)≠0) this
  have hcast:(((k+1)*(k+2)/2:ℕ):ℂ)+((k+1:ℕ)+1:ℂ) =
   (((k+2)*(k+3)/2:ℕ):ℂ):=by exact_mod_cast hnat
  simpa [add_assoc] using hcast
lemma rho_mod3_eq2_eq {p:ℕ} (hp:p.Prime) (hmod:p % 3=2) (h2:p≠2):rho p=1:=
 rho_prime_mod3_eq2 hp hmod (by
  have h2':=hp.two_le
  have h3:p≠3:=by omega
  have h4:p≠4:=fun h=>by subst h;exact absurd hp (by decide)
  omega)
lemma rho_mod3_eq1_eq {p:ℕ} (hp:p.Prime) (hmod:p % 3=1) :
 haveI:=Classical.propDecidable
 rho p=if isCubeTwo p then 3 else 0:=by
 have h1:=rho_prime_mod3_eq1_iff hp hmod
 unfold isCubeTwo
 split_ifs with h
 · exact h1.1 h
 · exact h1.2 h
def fCoef (n:ℕ):ℂ:=(moebius n:ℂ)*(rho n:ℂ)
def hCoef (n:ℕ):ℂ:=LSeries.convolution fCoef cK n
lemma hCoef_zero:hCoef 0=0:=by
 simp [hCoef,LSeries.convolution]
lemma hCoef_one:hCoef 1=1:=by
 unfold hCoef LSeries.convolution
 rw [ArithmeticFunction.mul_apply,Nat.divisorsAntidiagonal_one,Finset.sum_singleton]
 change (if (1:ℕ)=0 then 0 else fCoef 1)*(if (1:ℕ)=0 then 0 else cK 1)=1
 simp [fCoef,cK_one,rho_one]
lemma hCoef_prime_pow {p:ℕ} (hp:p.Prime) (k:ℕ) (hk:1 ≤ k) :
 hCoef (p^k)=cK (p^k)-(rho p:ℂ)*cK (p^(k-1)):=by
 unfold hCoef LSeries.convolution
 rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y =>
  (toArithmeticFunction fCoef) x*(toArithmeticFunction cK) y)]
 rw [Nat.divisors_prime_pow hp,Finset.sum_map]
 have hsub (j:ℕ) (hj:j ≤ k):p^k/p^j=p^(k-j):=by
  rw [Nat.pow_div hj hp.pos]
 simp only [Function.Embedding.coeFn_mk]
 have hterm (j:ℕ) (hj:j∈Finset.range (k+1)) :
  (toArithmeticFunction fCoef) (p^j)*(toArithmeticFunction cK) (p^k/p^j) =
   if j=0 then cK (p^k) else if j=1 then -(rho p:ℂ)*cK (p^(k-1)) else 0:=by
  have hjle:j ≤ k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hsub j hjle]
  have hq_ne:p^(k-j)≠0:=pow_ne_zero _ hp.ne_zero
  have hp_ne:p^j≠0:=pow_ne_zero _ hp.ne_zero
  change (if p^j=0 then 0 else fCoef (p^j))*(if p^(k-j)=0 then 0 else cK (p^(k-j)))=_
  rw [if_neg hp_ne,if_neg hq_ne]
  cases j with
  | zero=>simp [fCoef,rho_one]
  | succ j =>
   cases j with
   | zero =>
    simp [fCoef,moebius_apply_prime hp]
   | succ j =>
    have hnsq:¬ Squarefree (p^(j+2)):=by
     intro hsq
     exact hp.not_isUnit (hsq p ⟨p^j,by ring⟩)
    simp [fCoef,moebius_eq_zero_of_not_squarefree hnsq]
 rw [Finset.sum_congr rfl hterm]
 have hsplit:∑ j∈Finset.range (k+1),
  (if j=0 then cK (p^k) else if j=1 then -(rho p:ℂ)*cK (p^(k-1)) else 0) =
  cK (p^k) + -(rho p:ℂ)*cK (p^(k-1)):=by
  rw [Finset.sum_ite,Finset.filter_eq' _ 0,if_pos (Finset.mem_range.mpr (by omega)),
   Finset.sum_singleton]
  congr 1
  rw [Finset.sum_ite]
  have hfilt:((Finset.range (k+1)).filter (fun x=>¬ x=0)).filter (fun x=>x=1) = {1}:=by
   ext x;simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
   constructor
   · exact fun ⟨_,hx⟩=>hx
   · rintro rfl;exact ⟨⟨by omega,by decide⟩,rfl⟩
  rw [hfilt,Finset.sum_singleton,Finset.sum_const_zero,add_zero]
 rw [hsplit];ring
lemma hCoef_prime_pow_eval {p:ℕ} (hp:p.Prime) (k:ℕ) :
 haveI:=Classical.propDecidable
 hCoef (p^k) =
  if k=0 then 1
  else if p=2 then 0
  else if p=3 then 1
  else if p % 3=2 then (if Even k then 1 else 0)
  else if isCubeTwo p then (1-(k:ℂ)^2)
  else (if 3 ∣ k then 1 else 0):=by
 by_cases hk:k=0
 · subst hk;simp [hCoef_one]
 rw [if_neg hk,hCoef_prime_pow hp k (by omega)]
 by_cases h2:p=2
 · subst h2;simp [cK_two_pow,rho_two]
 rw [if_neg h2]
 by_cases h3:p=3
 · subst h3;simp [cK_three_pow,rho_three]
 rw [if_neg h3]
 have hmod:p % 3=1∨p % 3=2:=by
  have h0:p % 3≠0:=fun h0=>h3 ((Nat.prime_dvd_prime_iff_eq (by decide:Nat.Prime 3) hp).mp
   (Nat.dvd_of_mod_eq_zero h0)).symm
  omega
 rcases hmod with h1 | h2m
 · rw [if_neg (by omega:p % 3≠2),rho_mod3_eq1_eq hp h1]
   by_cases hc:isCubeTwo p
   · rw [if_pos hc,if_pos hc,cK_mod3_eq1_cube_pow hp h1 hc k,cK_mod3_eq1_cube_pow hp h1 hc (k-1)]
     have hnat1:2*((k+1)*(k+2)/2)=(k+1)*(k+2):=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k+1)))
     have hnat2:2*((k-1+1)*(k-1+2)/2)=k*(k+1):=by
      have h1':k-1+1=k:=by omega
      have h2':k-1+2=k+1:=by omega
      rw [h1',h2']
      exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
     have hc1:(2:ℂ)*(((k+1)*(k+2)/2:ℕ):ℂ)=((k:ℂ)+1)*((k:ℂ)+2):=by
      exact_mod_cast hnat1
     have hc2:(2:ℂ)*(((k-1+1)*(k-1+2)/2:ℕ):ℂ)=(k:ℂ)*((k:ℂ)+1):=by
      exact_mod_cast hnat2
     push_cast;linear_combination (1/2:ℂ)*hc1-(3/2:ℂ)*hc2
   · rw [if_neg hc,if_neg hc,cK_mod3_eq1_nocube_pow hp h1 hc k]
     simp only [Nat.cast_zero,zero_mul,sub_zero]
     have:k % 3=0↔3 ∣ k:=⟨Nat.dvd_of_mod_eq_zero,Nat.mod_eq_zero_of_dvd⟩
     simp [this]
 · rw [if_pos h2m,rho_mod3_eq2_eq hp h2m h2,cK_mod3_eq2_pow hp h2m h2 k,
    cK_mod3_eq2_pow hp h2m h2 (k-1)]
   by_cases hev:Even k
   · rw [if_pos hev];obtain ⟨m,rfl⟩:=hev
     have hm1:1 ≤ m:=by omega
     have hnat:(m+m)/2+1=((m+m-1)/2+1)+1:=by omega
     have hC:(((m+m)/2+1:ℕ):ℂ)=(((m+m-1)/2+1:ℕ):ℂ)+1:=by
      exact_mod_cast hnat
     linear_combination hC
   · rw [if_neg hev]
     have hodd:Odd k:=Nat.not_even_iff_odd.mp hev
     obtain ⟨m,rfl⟩:=hodd
     have hnat:(2*m+1)/2+1=(2*m)/2+1:=by omega
     have hC:(((2*m+1)/2+1:ℕ):ℂ)=(((2*m+1-1)/2+1:ℕ):ℂ):=by
      exact_mod_cast (by omega:(2*m+1)/2+1=(2*m+1-1)/2+1)
     linear_combination hC
lemma hCoef_prime_ne_three {p:ℕ} (hp:p.Prime) (h3:p≠3):hCoef p=0:=by
 have h:=hCoef_prime_pow_eval hp 1
 simp only [pow_one,one_ne_zero,if_false,h3] at h
 rw [h]
 split_ifs with h1 h2 h3 h4 <;> norm_num at *
lemma norm_hCoef_prime_pow_le {p:ℕ} (hp:p.Prime) (k:ℕ) :
 ‖hCoef (p^k)‖ ≤ ((k:ℝ)+1)^2:=by
 rw [hCoef_prime_pow_eval hp k]
 have h1le (m:ℕ):(1:ℝ) ≤ ((m:ℝ)+1)^2:=by nlinarith [Nat.cast_nonneg (α:=ℝ) m]
 split_ifs with hk h2 h3 h2m hev hc hd
 · simpa using h1le k
 · simp;positivity
 · simpa using h1le k
 · simpa using h1le k
 · simp;positivity
 · have h1:‖(1:ℂ)-(k:ℂ)^2‖ ≤ 1+(k:ℝ)^2:=by
    calc _ ≤ ‖(1:ℂ)‖+‖(k:ℂ)^2‖:=norm_sub_le _ _
      _ = 1+(k:ℝ)^2:=by simp
   nlinarith [Nat.cast_nonneg (α:=ℝ) k]
 · simpa using h1le k
 · simp;positivity
lemma conv_mul_coprime {f g:ℕ → ℂ} (hf1:f 1=1) (hg1:g 1=1)
 (hf:∀ m n,Nat.Coprime m n → f (m*n)=f m*f n)
 (hg:∀ m n,Nat.Coprime m n → g (m*n)=g m*g n)
 {m n:ℕ} (hcop:Nat.Coprime m n) :
 LSeries.convolution f g (m*n)=LSeries.convolution f g m*LSeries.convolution f g n:=by
 have hconv_eq (k:ℕ):LSeries.convolution f g k = ∑ d∈k.divisors,f d*g (k/d):=by
  unfold LSeries.convolution
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y =>
   (toArithmeticFunction f) x*(toArithmeticFunction g) y)]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨hdvd,hk0⟩:=Nat.mem_divisors.mp hd
  have hd0:d≠0:=(Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hk0)).ne'
  have hq0:k/d≠0:=(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd)
   (Nat.pos_of_ne_zero hd0)).ne'
  change (if d=0 then 0 else f d)*(if k/d=0 then 0 else g (k/d))=f d*g (k/d)
  simp [hd0,hq0]
 rw [hconv_eq,hconv_eq,hconv_eq]
 rw [Finset.sum_mul]
 simp_rw [Finset.mul_sum]
 rw [← Finset.sum_product']
 symm
 refine Finset.sum_bij (fun p _=>p.1*p.2) ?_ ?_ ?_ ?_
 · rintro ⟨a,b⟩ hp
   simp only [Finset.mem_product,Nat.mem_divisors] at hp ⊢
   exact ⟨Nat.mul_dvd_mul hp.1.1 hp.2.1,mul_ne_zero hp.1.2 hp.2.2⟩
 · rintro ⟨a₁,b₁⟩ h1 ⟨a₂,b₂⟩ h2 heq
   simp only [Finset.mem_product,Nat.mem_divisors] at h1 h2
   have hca:Nat.Coprime a₁ b₂:=(hcop.coprime_dvd_left h1.1.1).coprime_dvd_right h2.2.1
   have hcb:Nat.Coprime b₁ a₂:=(hcop.symm.coprime_dvd_left h1.2.1).coprime_dvd_right h2.1.1
   have ha:a₁ = a₂:=Nat.dvd_antisymm
    (hca.dvd_of_dvd_mul_right ⟨b₁,heq.symm⟩) (hcb.symm.dvd_of_dvd_mul_right ⟨b₂,heq⟩)
   have hb:b₁ = b₂:=by
    have ha1_pos:0 < a₁:=Nat.pos_of_dvd_of_pos h1.1.1 (Nat.pos_of_ne_zero h1.1.2)
    have heq':a₁ * b₁ = a₁ * b₂:=by
     have h0:a₁ * b₁ = a₂ * b₂:=heq
     rwa [← ha] at h0
    exact mul_left_cancel₀ ha1_pos.ne' heq'
   exact Prod.ext ha hb
 · intro d hd
   simp only [Nat.mem_divisors] at hd
   refine ⟨(Nat.gcd d m,Nat.gcd d n),?_,?_⟩
   · simp only [Finset.mem_product,Nat.mem_divisors]
     exact ⟨⟨Nat.gcd_dvd_right d m,fun hm0=>hd.2 (by simp [hm0])⟩,
      ⟨Nat.gcd_dvd_right d n,fun hn0=>hd.2 (by simp [hn0])⟩⟩
   · exact eis_gcd_mul_gcd_eq hcop hd.1
 · rintro ⟨a,b⟩ hp
   simp only [Finset.mem_product,Nat.mem_divisors] at hp
   have hcop_ab:Nat.Coprime a b:=(hcop.coprime_dvd_left hp.1.1).coprime_dvd_right hp.2.1
   have hcop_q:Nat.Coprime (m/a) (n/b):=
    (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hp.1.1)).coprime_dvd_right (Nat.div_dvd_of_dvd hp.2.1)
   have hdiv_eq:m*n/(a*b)=(m/a)*(n/b):=by
    have ha:=Nat.mul_div_cancel' hp.1.1
    have hb:=Nat.mul_div_cancel' hp.2.1
    have hpos:0 < a*b:=Nat.mul_pos
     (Nat.pos_of_dvd_of_pos hp.1.1 (Nat.pos_of_ne_zero hp.1.2))
     (Nat.pos_of_dvd_of_pos hp.2.1 (Nat.pos_of_ne_zero hp.2.2))
    exact Nat.div_eq_of_eq_mul_left hpos (by
     calc m*n=(a*(m/a))*(b*(n/b)):=by rw [ha,hb]
       _ = (m/a)*(n/b)*(a*b):=by ring)
   rw [hdiv_eq,hf a b hcop_ab,hg (m/a) (n/b) hcop_q]
   ring
lemma hCoef_mul_coprime_clean {m n:ℕ} (hcop:Nat.Coprime m n) :
 hCoef (m*n)=hCoef m*hCoef n:=by
 refine conv_mul_coprime (by simp [fCoef,rho_one]) cK_one ?_ (fun _ _ h=>cK_mul_coprime h) hcop
 intro a b hab
 simp only [fCoef,isMultiplicative_moebius.map_mul_of_coprime hab,Int.cast_mul,rho_mul_coprime hab,Nat.cast_mul]
 ring
def blkNorm00 (k m:ℤ):ℕ:=(Eis.mk (1+6*k) (6*m)).norm
def blkNorm01 (k m:ℤ):ℕ:=(Eis.mk (1+6*k) (6*m+3)).norm
def blkNorm11 (k m:ℤ):ℕ:=(Eis.mk (1+6*k+3) (6*m+3)).norm
lemma blkNorm_pos (k m:ℤ) :
 1 ≤ blkNorm00 k m∧1 ≤ blkNorm01 k m∧1 ≤ blkNorm11 k m:=by
 have hp (a b:ℤ) (ha:a≠0):1 ≤ (Eis.mk a b).norm:=by
  have h0:(Eis.mk a b).norm≠0:=mt (Eis.norm_eq_zero_iff _).mp (fun h=>ha (congr_arg Eis.a h))
  omega
 exact ⟨hp _ _ (by omega),hp _ _ (by omega),hp _ _ (by omega)⟩
def blk (k m:ℤ) (s:ℂ):ℂ:=
 (Eis.ωC^2)*((blkNorm01 k m:ℂ)^(-s)-(blkNorm00 k m:ℂ)^(-s)) +
 Eis.ωC*((blkNorm11 k m:ℂ)^(-s)-(blkNorm00 k m:ℂ)^(-s))
def Lchi (s:ℂ):ℂ:=∑' p:ℤ × ℤ,blk p.1 p.2 s
lemma blk_re_one (k m:ℤ) :
 (blk k m 1).re =
  1/(blkNorm00 k m:ℝ)-1/(2*(blkNorm01 k m:ℝ))-1/(2*(blkNorm11 k m:ℝ)):=by
 unfold blk
 have hcp (n:ℕ) (hn:1 ≤ n):((n:ℂ)^(-(1:ℂ)))=((1/(n:ℝ):ℝ):ℂ):=by
  rw [Complex.cpow_neg_one];push_cast;rw [one_div]
 obtain ⟨h0,h1,h2⟩:=blkNorm_pos k m
 rw [hcp _ h0,hcp _ h1,hcp _ h2,Eis.ωC_sq]
 unfold Eis.ωC
 simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
  Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.neg_re,Complex.one_re,Complex.I_re,
  Complex.I_im,Complex.sub_im,Complex.add_im,Complex.mul_im,mul_zero,mul_one,zero_sub,sub_self]
 ring
lemma eis_norm_ge_three_quarters (a b:ℤ) :
 3*(a:ℝ)^2 ≤ 4*((Eis.mk a b).norm:ℝ) ∧
 3*(b:ℝ)^2 ≤ 4*((Eis.mk a b).norm:ℝ):=by
 have h:((Eis.mk a b).norm:ℝ)=(a:ℝ)^2-(a:ℝ)*(b:ℝ)+(b:ℝ)^2:=by
  have hz:((Eis.mk a b).norm:ℤ)=a^2-a*b+b^2:=by
   rw [Eis.norm_coe];rfl
  exact_mod_cast hz
 rw [h]
 exact ⟨by nlinarith [sq_nonneg (2*(b:ℝ)-(a:ℝ))],
  by nlinarith [sq_nonneg (2*(a:ℝ)-(b:ℝ))]⟩
lemma blk_norm_shell_ge {k m:ℤ} (hr:4 ≤ max |k| |m|) :
 let r:ℝ:=((max |k| |m| : ℤ):ℝ)
 18*r^2 ≤ (blkNorm00 k m:ℝ) ∧
 18*r^2 ≤ (blkNorm01 k m:ℝ) ∧
 18*r^2 ≤ (blkNorm11 k m:ℝ):=by
 intro r
 have hr_ge:(4:ℝ) ≤ r:=by change (4:ℝ) ≤ ((max |k| |m| : ℤ):ℝ);exact_mod_cast hr
 have hmax:(max |k| |m| : ℤ) = |k|∨(max |k| |m| : ℤ) = |m|:=max_choice |k| |m|
 have hstep (a b:ℤ) (h:5*r ≤ |(a:ℝ)|∨5*r ≤ |(b:ℝ)|) :
  18*r^2 ≤ ((Eis.mk a b).norm:ℝ):=by
  obtain ⟨ha,hb⟩:=eis_norm_ge_three_quarters a b
  rcases h with h | h
  · have hsq:25*r^2 ≤ (a:ℝ)^2:=by nlinarith [sq_abs (a:ℝ)]
    linarith
  · have hsq:25*r^2 ≤ (b:ℝ)^2:=by nlinarith [sq_abs (b:ℝ)]
    linarith
 have h5_of_6 (x:ℤ) (hx : |(x:ℝ)| = r) (d:ℤ) (hd : |d| ≤ 4) :
  5*r ≤ |((6*x+d:ℤ):ℝ)|:=by
  have htri:=abs_add_le ((6*x+d:ℤ):ℝ) (-(d:ℝ))
  have hd_r : |(d:ℝ)| ≤ 4:=by exact_mod_cast hd
  rw [abs_neg] at htri
  have h6 : |((6*x:ℤ):ℝ)| = 6*r:=by
   push_cast;rw [abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 6),hx]
  have heq:((6*x+d:ℤ):ℝ) + -(d:ℝ)=((6*x:ℤ):ℝ):=by push_cast;ring
  rw [heq,h6] at htri
  linarith
 rcases hmax with hk | hm
 · have hkr : |(k:ℝ)| = r:=by
    change |(k:ℝ)| = ((max |k| |m| : ℤ):ℝ)
    rw [hk];simp [Int.cast_abs]
   refine ⟨hstep _ _ (Or.inl (by simpa [add_comm] using h5_of_6 k hkr 1 (by decide))),
    hstep _ _ (Or.inl (by simpa [add_comm] using h5_of_6 k hkr 1 (by decide))),
    hstep _ _ (Or.inl (by
     have h:=h5_of_6 k hkr 4 (by decide)
     have heq:((6*k+4:ℤ):ℝ)=((1+6*k+3:ℤ):ℝ):=by push_cast;ring
     rwa [heq] at h))⟩
 · have hmr : |(m:ℝ)| = r:=by
    change |(m:ℝ)| = ((max |k| |m| : ℤ):ℝ)
    rw [hm];simp [Int.cast_abs]
   refine ⟨hstep _ _ (Or.inr (by simpa using h5_of_6 m hmr 0 (by decide))),
    hstep _ _ (Or.inr (h5_of_6 m hmr 3 (by decide))),
    hstep _ _ (Or.inr (h5_of_6 m hmr 3 (by decide)))⟩
lemma blk_diff_shell_le {k m:ℤ} (hr:4 ≤ max |k| |m|) :
 let r:ℝ:=((max |k| |m| : ℤ):ℝ)
 |(blkNorm01 k m:ℝ)-(blkNorm00 k m:ℝ)| ≤ 57*r ∧
 |(blkNorm11 k m:ℝ)-(blkNorm00 k m:ℝ)| ≤ 39*r:=by
 intro r
 have hr_ge:(4:ℝ) ≤ r:=by change (4:ℝ) ≤ ((max |k| |m| : ℤ):ℝ);exact_mod_cast hr
 have hk_le : |(k:ℝ)| ≤ r:=by
  change |(k:ℝ)| ≤ ((max |k| |m| : ℤ):ℝ)
  have : |k| ≤ max |k| |m|:=le_max_left _ _
  have hR:((|k| : ℤ):ℝ) ≤ ((max |k| |m| : ℤ):ℝ):=by exact_mod_cast this
  simpa [Int.cast_abs] using hR
 have hm_le : |(m:ℝ)| ≤ r:=by
  change |(m:ℝ)| ≤ ((max |k| |m| : ℤ):ℝ)
  have : |m| ≤ max |k| |m|:=le_max_right _ _
  have hR:((|m| : ℤ):ℝ) ≤ ((max |k| |m| : ℤ):ℝ):=by exact_mod_cast this
  simpa [Int.cast_abs] using hR
 have hn (a b:ℤ):((Eis.mk a b).norm:ℝ)=(a:ℝ)^2-(a:ℝ)*(b:ℝ)+(b:ℝ)^2:=by
  have hz:((Eis.mk a b).norm:ℤ)=a^2-a*b+b^2:=by rw [Eis.norm_coe];rfl
  exact_mod_cast hz
 have hd1:(blkNorm01 k m:ℝ)-(blkNorm00 k m:ℝ) =
  36*(m:ℝ)-18*(k:ℝ)+6:=by
  unfold blkNorm01 blkNorm00;rw [hn,hn];push_cast;ring
 have hd2:(blkNorm11 k m:ℝ)-(blkNorm00 k m:ℝ) =
  18*(k:ℝ)+18*(m:ℝ)+12:=by
  unfold blkNorm11 blkNorm00;rw [hn,hn];push_cast;ring
 constructor
 · rw [hd1]
   have:=abs_add_le (36*(m:ℝ)-18*(k:ℝ)) 6
   have:=abs_sub (36*(m:ℝ)) (18*(k:ℝ))
   simp only [abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 36),
    abs_of_pos (by norm_num:(0:ℝ) < 18),abs_of_pos (by norm_num:(0:ℝ) < 6)] at *
   linarith
 · rw [hd2]
   have:=abs_add_le (18*(k:ℝ)+18*(m:ℝ)) 12
   have:=abs_add_le (18*(k:ℝ)) (18*(m:ℝ))
   simp only [abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 18),
    abs_of_pos (by norm_num:(0:ℝ) < 12)] at *
   linarith
lemma norm_cpow_diff_le {a b:ℕ} {s:ℂ} (ha:1 ≤ a) (hb:1 ≤ b) (hs:0 < s.re) :
 ‖(b:ℂ)^(-s)-(a:ℂ)^(-s)‖ ≤ ‖s‖ * |(b:ℝ)-(a:ℝ)| / ((min a b:ℝ)^(s.re+1)):=by
 have ha_pos:(0:ℝ) < a:=by exact_mod_cast ha
 have hb_pos:(0:ℝ) < b:=by exact_mod_cast hb
 have hm_pos:(0:ℝ) < min (a:ℝ) (b:ℝ):=lt_min ha_pos hb_pos
 have hderiv (t:ℝ) (ht:t∈Set.uIcc (a:ℝ) (b:ℝ)) :
  HasDerivAt (fun x:ℝ => (x:ℂ)^(-s)) ((-s)*(t:ℂ)^(-s-1)) t:=by
  have ht_pos:0 < t:=lt_of_lt_of_le hm_pos (by
   rcases le_total (a:ℝ) (b:ℝ) with h | h
   · rw [Set.uIcc_of_le h] at ht;exact le_trans (min_le_left _ _) ht.1
   · rw [Set.uIcc_of_ge h] at ht;exact le_trans (min_le_right _ _) ht.1)
  have h1:HasDerivAt (fun x:ℂ => x^(-s)) ((-s)*(t:ℂ)^(-s-1)) (t:ℂ):=
   (hasDerivAt_id (t:ℂ)).cpow_const (c:=-s) (Or.inl (by simp;exact ht_pos))
    |>.congr_deriv (by dsimp [id];ring)
  simpa using h1.comp_ofReal
 have hnorm_d (t:ℝ) (ht:t∈Set.uIcc (a:ℝ) (b:ℝ)) :
  ‖(-s)*(t:ℂ)^(-s-1)‖ ≤ ‖s‖/((min a b:ℝ)^(s.re+1)):=by
  have ht_ge:(min a b:ℝ) ≤ t:=by
   rcases le_total (a:ℝ) (b:ℝ) with h | h
   · rw [Set.uIcc_of_le h] at ht;exact le_trans (min_le_left _ _) ht.1
   · rw [Set.uIcc_of_ge h] at ht;exact le_trans (min_le_right _ _) ht.1
  have ht_pos:0 < t:=lt_of_lt_of_le hm_pos ht_ge
  rw [norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
  simp only [Complex.sub_re,Complex.neg_re,Complex.one_re]
  rw [show -s.re-1=-(s.re+1) by ring,Real.rpow_neg ht_pos.le,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (norm_nonneg s) (Real.rpow_pos_of_pos hm_pos _)
   (Real.rpow_le_rpow hm_pos.le ht_ge (by linarith))
 have hcont:ContinuousOn (fun t:ℝ => (-s)*(t:ℂ)^(-s-1)) (Set.uIcc (a:ℝ) (b:ℝ)):=by
  refine continuousOn_const.mul (ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const ?_)
  intro t ht
  have ht_ge:(min a b:ℝ) ≤ t:=by
   rcases le_total (a:ℝ) (b:ℝ) with h | h
   · rw [Set.uIcc_of_le h] at ht;exact le_trans (min_le_left _ _) ht.1
   · rw [Set.uIcc_of_ge h] at ht;exact le_trans (min_le_right _ _) ht.1
  exact Or.inl (by simp;linarith)
 have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
 rw [show (b:ℂ)^(-s)-(a:ℂ)^(-s)=((b:ℝ):ℂ)^(-s)-((a:ℝ):ℂ)^(-s) by push_cast;rfl,← hftc]
 calc ‖∫ t in (a:ℝ)..(b:ℝ),(-s)*(t:ℂ)^(-s-1)‖
     ≤ (‖s‖/(min a b:ℝ)^(s.re+1)) * |(b:ℝ)-(a:ℝ)|:=
       intervalIntegral.norm_integral_le_of_norm_le_const fun t ht =>
         hnorm_d t (Set.uIoc_subset_uIcc ht)
   _ = ‖s‖ * |(b:ℝ)-(a:ℝ)| / (min a b:ℝ)^(s.re+1):=by ring
lemma norm_blk_shell_le {k m:ℤ} {s:ℂ} (hr:4 ≤ max |k| |m|) (hs:1/2 ≤ s.re) :
 ‖blk k m s‖ ≤ 100*‖s‖/((max |k| |m| : ℤ):ℝ)^(2*s.re+1):=by
 let r:ℝ:=((max |k| |m| : ℤ):ℝ)
 have hr_ge:(4:ℝ) ≤ r:=by change (4:ℝ) ≤ ((max |k| |m| : ℤ):ℝ);exact_mod_cast hr
 have hr_pos:0 < r:=by linarith
 obtain ⟨h0,h1,h2⟩:=blkNorm_pos k m
 obtain ⟨hn0,hn1,hn2⟩:=blk_norm_shell_ge hr
 obtain ⟨hd1,hd2⟩:=blk_diff_shell_le hr
 have hmin1:r^2 ≤ (min (blkNorm00 k m) (blkNorm01 k m):ℝ):=by
  change r^2 ≤ min (blkNorm00 k m:ℝ) (blkNorm01 k m:ℝ)
  exact le_min (by linarith) (by linarith)
 have hmin2:r^2 ≤ (min (blkNorm00 k m) (blkNorm11 k m):ℝ):=by
  change r^2 ≤ min (blkNorm00 k m:ℝ) (blkNorm11 k m:ℝ)
  exact le_min (by linarith) (by linarith)
 have hω1:‖Eis.ωC‖=1:=Eis.ωC_norm
 have hω2:‖Eis.ωC^2‖=1:=by rw [norm_pow,hω1,one_pow]
 have hp_ge:r^(2*(s.re+1))=(r^2)^(s.re+1):=by
  rw [← Real.rpow_natCast r 2,← Real.rpow_mul hr_pos.le];push_cast;rfl
 have hterm (b:ℕ) (hb:1 ≤ b) (hd : |(b:ℝ)-(blkNorm00 k m:ℝ)| ≤ 57*r)
  (hmin:r^2 ≤ (min (blkNorm00 k m) b:ℝ)) :
  ‖(b:ℂ)^(-s)-(blkNorm00 k m:ℂ)^(-s)‖ ≤ 57*‖s‖/r^(2*s.re+1):=by
  calc _ ≤ ‖s‖ * |(b:ℝ)-(blkNorm00 k m:ℝ)| / (min (blkNorm00 k m) b:ℝ)^(s.re+1):=
        norm_cpow_diff_le h0 hb (by linarith)
    _ ≤ ‖s‖*(57*r)/(r^2)^(s.re+1):=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hd (norm_nonneg s))
          (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hmin (by linarith))
    _ = 57*‖s‖*r/r^(2*s.re+2):=by rw [← hp_ge];ring_nf
    _ = 57*‖s‖/r^(2*s.re+1):=by
        rw [show (2*s.re+2:ℝ)=(2*s.re+1)+1 by ring,Real.rpow_add hr_pos,Real.rpow_one]
        field_simp [hr_pos.ne',(Real.rpow_pos_of_pos hr_pos _).ne']
 have hb1:=hterm (blkNorm01 k m) h1 hd1 hmin1
 have hb2:=hterm (blkNorm11 k m) h2 (by linarith) hmin2
 have htri:‖blk k m s‖ ≤ ‖(blkNorm01 k m:ℂ)^(-s)-(blkNorm00 k m:ℂ)^(-s)‖ +
  ‖(blkNorm11 k m:ℂ)^(-s)-(blkNorm00 k m:ℂ)^(-s)‖:=by
  unfold blk
  calc _ ≤ ‖Eis.ωC^2*_‖+‖Eis.ωC*_‖:=norm_add_le _ _
    _ = _:=by rw [norm_mul,norm_mul,hω1,hω2,one_mul,one_mul]
 have hsum_le:‖blk k m s‖ ≤ 96*‖s‖/r^(2*s.re+1):=by
  have hb2_tight:‖(blkNorm11 k m:ℂ)^(-s)-(blkNorm00 k m:ℂ)^(-s)‖ ≤
   39*‖s‖/r^(2*s.re+1):=by
   calc _ ≤ ‖s‖ * |(blkNorm11 k m:ℝ)-(blkNorm00 k m:ℝ)| /
           (min (blkNorm00 k m) (blkNorm11 k m):ℝ)^(s.re+1):=
         norm_cpow_diff_le h0 h2 (by linarith)
     _ ≤ ‖s‖*(39*r)/(r^2)^(s.re+1):=
         div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hd2 (norm_nonneg s))
           (Real.rpow_pos_of_pos (by positivity) _)
           (Real.rpow_le_rpow (by positivity) hmin2 (by linarith))
     _ = 39*‖s‖*r/r^(2*s.re+2):=by rw [← hp_ge];ring_nf
     _ = 39*‖s‖/r^(2*s.re+1):=by
         rw [show (2*s.re+2:ℝ)=(2*s.re+1)+1 by ring,Real.rpow_add hr_pos,Real.rpow_one]
         field_simp [hr_pos.ne',(Real.rpow_pos_of_pos hr_pos _).ne']
  calc ‖blk k m s‖ ≤ _:=htri
    _ ≤ 57*‖s‖/r^(2*s.re+1)+39*‖s‖/r^(2*s.re+1):=add_le_add hb1 hb2_tight
    _ = 96*‖s‖/r^(2*s.re+1):=by ring
 have h96:96*‖s‖/r^(2*s.re+1) ≤ 100*‖s‖/r^(2*s.re+1):=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num:(96:ℝ) ≤ 100) (norm_nonneg s))
   (Real.rpow_pos_of_pos hr_pos _).le
 exact hsum_le.trans h96
def shellFinset (r:ℕ):Finset (ℤ × ℤ):=
 ((Finset.Icc (-(r:ℤ)) (r:ℤ)) ×ˢ (Finset.Icc (-(r:ℤ)) (r:ℤ))).filter
  (fun p=>max |p.1| |p.2| = (r:ℤ))
lemma mem_shellFinset_iff {r:ℕ} {p:ℤ × ℤ} :
 p∈shellFinset r↔max |p.1| |p.2| = (r:ℤ):=by
 unfold shellFinset
 simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
 constructor
 · exact fun ⟨_,h⟩=>h
 · intro h
   have h1 : |p.1| ≤ (r:ℤ):=(le_max_left _ _).trans_eq h
   have h2 : |p.2| ≤ (r:ℤ):=(le_max_right _ _).trans_eq h
   exact ⟨⟨abs_le.mp h1,abs_le.mp h2⟩,h⟩
lemma card_shellFinset_le_12 (r:ℕ) (hr:1 ≤ r):(shellFinset r).card ≤ 12*r:=by
 let I:=Finset.Icc (-(r:ℤ)) (r:ℤ)
 have hI_card:I.card=2*r+1:=by simp [I];omega
 let S1:=I.image (fun m=>((r:ℤ),m))
 let S2:=I.image (fun m=>(-(r:ℤ),m))
 let S3:=I.image (fun k=>(k,(r:ℤ)))
 let S4:=I.image (fun k=>(k,-(r:ℤ)))
 have hsub:shellFinset r⊆S1∪S2∪S3∪S4:=by
  intro p hp
  rw [mem_shellFinset_iff] at hp
  have h1 : |p.1| ≤ (r:ℤ):=(le_max_left _ _).trans_eq hp
  have h2 : |p.2| ≤ (r:ℤ):=(le_max_right _ _).trans_eq hp
  have hp1:p.1∈I:=Finset.mem_Icc.mpr (abs_le.mp h1)
  have hp2:p.2∈I:=Finset.mem_Icc.mpr (abs_le.mp h2)
  have hch : |p.1| = (r:ℤ)∨|p.2| = (r:ℤ):=by
   rcases max_choice |p.1| |p.2| with h | h
   · exact Or.inl (h.symm.trans hp)
   · exact Or.inr (h.symm.trans hp)
  simp only [Finset.mem_union,Finset.mem_image,S1,S2,S3,S4]
  rcases hch with h | h
  · rcases abs_eq (by omega:(0:ℤ) ≤ r) |>.mp h with hpos | hneg
    · exact Or.inl (Or.inl (Or.inl ⟨p.2,hp2,by ext <;> simp [hpos]⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨p.2,hp2,by ext <;> simp [hneg]⟩))
  · rcases abs_eq (by omega:(0:ℤ) ≤ r) |>.mp h with hpos | hneg
    · exact Or.inl (Or.inr ⟨p.1,hp1,by ext <;> simp [hpos]⟩)
    · exact Or.inr ⟨p.1,hp1,by ext <;> simp [hneg]⟩
 calc (shellFinset r).card
     ≤ (S1∪S2∪S3∪S4).card:=Finset.card_le_card hsub
   _ ≤ S1.card+S2.card+S3.card+S4.card:=by
       have:=Finset.card_union_le (S1∪S2∪S3) S4
       have:=Finset.card_union_le (S1∪S2) S3
       have:=Finset.card_union_le S1 S2
       omega
   _ ≤ I.card+I.card+I.card+I.card:=by
       gcongr <;> exact Finset.card_image_le
   _ = 4*(2*r+1):=by rw [hI_card];ring
   _ ≤ 12*r:=by omega
lemma tsum_inv_sq_ge_four_le:∑' r:ℕ,(if 4 ≤ r then (1:ℝ)/(r:ℝ)^2 else 0) ≤ 1/3:=by
 have hsum:Summable (fun r:ℕ => if 4 ≤ r then (1:ℝ)/(r:ℝ)^2 else 0):=
  (Real.summable_one_div_nat_pow.mpr (by decide:1 < 2)).of_nonneg_of_le
   (fun r=>by split_ifs <;> positivity) (fun r=>by split_ifs <;> simp [positivity])
 refine hsum.tsum_le_of_sum_range_le fun N => ?_
 have htele (M:ℕ) (hM:4 ≤ M) :
  ∑ r∈Finset.Ico 4 M,(1:ℝ)/(r:ℝ)^2 ≤ 1/3-1/((M-1:ℕ):ℝ):=by
  induction M,hM using Nat.le_induction with
  | base=>simp
  | succ k hk ih =>
   rw [Finset.sum_Ico_succ_top hk]
   have hk_pos:(0:ℝ) < (k-1:ℕ):=by exact_mod_cast (by omega:0 < k-1)
   have hk_pos':(0:ℝ) < k:=by exact_mod_cast (by omega:0 < k)
   have hk_r:(4:ℝ) ≤ (k:ℝ):=by exact_mod_cast hk
   have hstep:(1:ℝ)/(k:ℝ)^2 ≤ 1/((k-1:ℕ):ℝ)-1/(k:ℝ):=by
    rw [show ((k-1:ℕ):ℝ)=(k:ℝ)-1 by rw [Nat.cast_sub (by omega:1 ≤ k)];simp]
    rw [div_sub_div _ _ (by linarith) hk_pos'.ne']
    rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
    nlinarith
   rw [show k+1-1=k by omega]
   linarith
 by_cases hN:N ≤ 4
 · have:∑ r∈Finset.range N,(if 4 ≤ r then (1:ℝ)/(r:ℝ)^2 else 0)=0:=
    Finset.sum_eq_zero fun r hr=>if_neg (by have:=Finset.mem_range.mp hr;omega)
   rw [this];norm_num
 · push Not at hN
   have heq:∑ r∈Finset.range N,(if 4 ≤ r then (1:ℝ)/(r:ℝ)^2 else 0) =
    ∑ r∈Finset.Ico 4 N,(1:ℝ)/(r:ℝ)^2:=by
    rw [Finset.sum_ite,Finset.sum_const_zero,add_zero]
    congr 1;ext r;simp [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico];omega
   rw [heq]
   have ht:=htele N hN.le
   have hnn:(0:ℝ) ≤ 1/((N-1:ℕ):ℝ):=by positivity
   linarith
lemma summable_shell_rpow_inv {α : ℝ} (hα : 2 < α) :
 Summable (fun p:ℤ × ℤ => if 4 ≤ max |p.1| |p.2| then (1:ℝ)/((max |p.1| |p.2| : ℤ):ℝ) ^ α else 0):=by
 let f:ℤ × ℤ → ℝ:=fun p=>if 4 ≤ max |p.1| |p.2| then 1/((max |p.1| |p.2| : ℤ):ℝ) ^ α else 0
 have hf_nn:∀ p,0 ≤ f p:=fun p=>by dsimp [f];split_ifs <;> positivity
 have hbound (N:ℕ) (S:Finset (ℤ × ℤ)) :
  ∑ p∈S,f p ≤ 12 * ∑' r:ℕ,(if 4 ≤ r then (1:ℝ)/(r:ℝ)^(α - 1) else 0):=by
  let R:=S.sup (fun p=>(max |p.1| |p.2|).toNat)
  have hsub:S.filter (fun p=>4 ≤ max |p.1| |p.2|) ⊆
   (Finset.Icc 4 R).biUnion shellFinset:=by
   intro p hp
   obtain ⟨hpS,hp4⟩:=Finset.mem_filter.mp hp
   refine Finset.mem_biUnion.mpr ⟨(max |p.1| |p.2|).toNat,Finset.mem_Icc.mpr ⟨by omega,
    Finset.le_sup (f:=fun q=>(max |q.1| |q.2|).toNat) hpS⟩,?_⟩
   rw [mem_shellFinset_iff];omega
  have hsum_eq:∑ p∈S,f p = ∑ p∈S.filter (fun p=>4 ≤ max |p.1| |p.2|),f p:=by
   rw [Finset.sum_filter]
   refine Finset.sum_congr rfl fun p _ => ?_
   dsimp [f];split_ifs <;> rfl
  have hdisj:Set.PairwiseDisjoint (Finset.Icc 4 R:Set ℕ) shellFinset:=by
   intro a _ b _ hab
   refine Finset.disjoint_left.mpr fun p hpa hpb=>hab ?_
   rw [mem_shellFinset_iff] at hpa hpb
   omega
  have hs:Summable (fun r:ℕ => if 4 ≤ r then (1:ℝ)/(r:ℝ)^(α - 1) else 0):=
   (Real.summable_one_div_nat_rpow (p:=α - 1) |>.mpr (by linarith)).of_nonneg_of_le
    (fun r=>by split_ifs <;> positivity) (fun r=>by split_ifs <;> [exact le_rfl;positivity])
  calc ∑ p∈S,f p
      = ∑ p∈S.filter (fun p=>4 ≤ max |p.1| |p.2|),f p:=hsum_eq
    _ ≤ ∑ p∈(Finset.Icc 4 R).biUnion shellFinset,f p:=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _=>hf_nn _
    _ = ∑ r∈Finset.Icc 4 R,∑ p∈shellFinset r,f p:=Finset.sum_biUnion hdisj
    _ ≤ ∑ r∈Finset.Icc 4 R,12*(if 4 ≤ r then (1:ℝ)/(r:ℝ)^(α - 1) else 0):=by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr4:4 ≤ r:=(Finset.mem_Icc.mp hr).1
        have hterm (p:ℤ × ℤ) (hp:p∈shellFinset r):f p=1/(r:ℝ) ^ α:=by
          rw [mem_shellFinset_iff] at hp;dsimp [f];rw [if_pos (by omega),hp];simp
        rw [Finset.sum_congr rfl hterm,Finset.sum_const,nsmul_eq_mul,if_pos hr4]
        have hc:((shellFinset r).card:ℝ) ≤ 12*(r:ℝ):=by
          exact_mod_cast card_shellFinset_le_12 r (by omega)
        have hr_pos:(0:ℝ) < r:=by exact_mod_cast (by omega:0 < r)
        calc ((shellFinset r).card:ℝ)*(1/(r:ℝ) ^ α)
            ≤ (12*(r:ℝ))*(1/(r:ℝ) ^ α):=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ = 12*(1/(r:ℝ)^(α - 1)):=by
              rw [Real.rpow_sub hr_pos,Real.rpow_one]
              field_simp [hr_pos.ne',(Real.rpow_pos_of_pos hr_pos α).ne']
    _ = 12 * ∑ r∈Finset.Icc 4 R,(if 4 ≤ r then (1:ℝ)/(r:ℝ)^(α - 1) else 0):=by
        rw [← Finset.mul_sum]
    _ ≤ 12 * ∑' r:ℕ,(if 4 ≤ r then (1:ℝ)/(r:ℝ)^(α - 1) else 0):=by
        exact mul_le_mul_of_nonneg_left
          (hs.sum_le_tsum (Finset.Icc 4 R) fun r _=>by split_ifs <;> positivity) (by norm_num)
 exact summable_of_sum_le hf_nn fun S=>hbound 0 S
theorem Lchi_differentiableOn:DifferentiableOn ℂ Lchi {s:ℂ | 1/2 < s.re}:=by
 intro s₀ hs₀
 have hs₀':1/2 < s₀.re:=hs₀
 let ε : ℝ:=(s₀.re-1/2)/2
 have hε : 0 < ε:=by dsimp [ε];linarith
 let σ₀ : ℝ:=s₀.re - ε
 have hσ₀ : 1/2 < σ₀:=by dsimp [σ₀,ε];linarith
 let U:Set ℂ:=Metric.ball s₀ ε
 have hU_sub:U⊆{s:ℂ | σ₀ < s.re∧‖s‖ ≤ ‖s₀‖ + ε}:=by
  intro w hw
  have hd:‖w-s₀‖ < ε:=by
   have hw':w∈Metric.ball s₀ ε:=hw
   simpa [Metric.mem_ball,dist_eq_norm] using hw'
  have hre:=(abs_le.mp (Complex.abs_re_le_norm (w-s₀))).1
  have hn:=norm_le_norm_sub_add w s₀
  have hw_re : σ₀ < w.re:=by simp at hre;dsimp [σ₀];linarith
  exact ⟨hw_re,by linarith⟩
 let u:ℤ × ℤ → ℝ:=fun p =>
  if 4 ≤ max |p.1| |p.2| then 100*(‖s₀‖ + ε)/((max |p.1| |p.2| : ℤ):ℝ)^(2 * σ₀ + 1)
  else 4
 have hu_sum:Summable u:=by
  have htail:=(summable_shell_rpow_inv (α:=2 * σ₀ + 1) (by linarith)).mul_left (100*(‖s₀‖ + ε))
  let F:Finset (ℤ × ℤ):=Finset.Icc (-3) 3 ×ˢ Finset.Icc (-3) 3
  refine Summable.of_nonneg_of_le (fun p=>by dsimp [u];split_ifs <;> positivity) (fun p => ?_)
   ((summable_of_ne_finset_zero (s:=F) (f:=fun p=>if p∈F then (4:ℝ) else 0)
    fun p hp=>if_neg hp).add htail)
  dsimp [u]
  have htail_eq:100*(‖s₀‖ + ε)*(if 4 ≤ max |p.1| |p.2| then 1/((max |p.1| |p.2| : ℤ):ℝ)^(2 * σ₀ + 1) else 0) =
   if 4 ≤ max |p.1| |p.2| then 100*(‖s₀‖ + ε)/((max |p.1| |p.2| : ℤ):ℝ)^(2 * σ₀ + 1) else 0:=by
   split_ifs <;> ring
  change (if 4 ≤ max |p.1| |p.2| then 100*(‖s₀‖ + ε)/((max |p.1| |p.2| : ℤ):ℝ)^(2 * σ₀ + 1) else 4) ≤
   (if p∈F then (4:ℝ) else 0) +
   100*(‖s₀‖ + ε)*(if 4 ≤ max |p.1| |p.2| then 1/((max |p.1| |p.2| : ℤ):ℝ)^(2 * σ₀ + 1) else 0)
  rw [htail_eq]
  by_cases h:4 ≤ max |p.1| |p.2|
  · rw [if_pos h,if_pos h]
    have:0 ≤ (if p∈F then (4:ℝ) else 0):=by split_ifs <;> norm_num
    linarith
  · have hpF:p∈F:=by
     simp only [F,Finset.mem_product,Finset.mem_Icc]
     have hlt:max |p.1| |p.2| ≤ 3:=by omega
     exact ⟨abs_le.mp (le_trans (le_max_left _ _) hlt),abs_le.mp (le_trans (le_max_right _ _) hlt)⟩
    rw [if_neg h,if_neg h,if_pos hpF,add_zero]
 have hblk_diff (p:ℤ × ℤ):DifferentiableOn ℂ (blk p.1 p.2) U:=by
  intro w _
  obtain ⟨h0,h1,h2⟩:=blkNorm_pos p.1 p.2
  have hcp (n:ℕ) (hn:1 ≤ n):DifferentiableAt ℂ (fun z:ℂ => (n:ℂ)^(-z)) w:=
   (differentiableAt_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr (by omega))))
  exact (((hcp _ h1).sub (hcp _ h0)).const_mul _ |>.add
   (((hcp _ h2).sub (hcp _ h0)).const_mul _)).differentiableWithinAt
 have hbd (p:ℤ × ℤ) (w:ℂ) (hw:w∈U):‖blk p.1 p.2 w‖ ≤ u p:=by
  obtain ⟨hw_re,hw_n⟩:=hU_sub hw
  dsimp [u]
  split_ifs with h4
  · have h1:=norm_blk_shell_le h4 (by linarith:1/2 ≤ w.re)
    have hr_ge:(4:ℝ) ≤ ((max |p.1| |p.2| : ℤ):ℝ):=by exact_mod_cast h4
    have hr_pos:(0:ℝ) < ((max |p.1| |p.2| : ℤ):ℝ):=by linarith
    calc ‖blk p.1 p.2 w‖
        ≤ 100*‖w‖/((max |p.1| |p.2| : ℤ):ℝ)^(2*w.re+1):=h1
      _ ≤ 100*(‖s₀‖ + ε)/((max |p.1| |p.2| : ℤ):ℝ)^(2 * σ₀ + 1):=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hw_n (by norm_num))
            (Real.rpow_pos_of_pos hr_pos _)
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  · obtain ⟨h0,h1,h2⟩:=blkNorm_pos p.1 p.2
    have hcp_le (n:ℕ) (hn:1 ≤ n):‖(n:ℂ)^(-w)‖ ≤ 1:=by
     have hnp:(0:ℝ) < n:=by exact_mod_cast hn
     rw [Complex.norm_natCast_cpow_of_pos (by omega:0 < n),Complex.neg_re,Real.rpow_neg hnp.le]
     exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hn) (by linarith))
    unfold blk
    calc _ ≤ ‖Eis.ωC^2*_‖+‖Eis.ωC*_‖:=norm_add_le _ _
      _ = ‖(blkNorm01 p.1 p.2:ℂ)^(-w)-(blkNorm00 p.1 p.2:ℂ)^(-w)‖ +
          ‖(blkNorm11 p.1 p.2:ℂ)^(-w)-(blkNorm00 p.1 p.2:ℂ)^(-w)‖:=by
          rw [norm_mul,norm_mul,norm_pow,Eis.ωC_norm,one_pow,one_mul,one_mul]
      _ ≤ (1+1)+(1+1):=by
          linarith [norm_sub_le ((blkNorm01 p.1 p.2:ℂ)^(-w)) ((blkNorm00 p.1 p.2:ℂ)^(-w)),
                    norm_sub_le ((blkNorm11 p.1 p.2:ℂ)^(-w)) ((blkNorm00 p.1 p.2:ℂ)^(-w)),
                    hcp_le _ h0,hcp_le _ h1,hcp_le _ h2]
      _ = 4:=by norm_num
 have hdo:DifferentiableOn ℂ Lchi U:=
  differentiableOn_tsum_of_summable_norm hu_sum hblk_diff Metric.isOpen_ball hbd
 exact (hdo.differentiableAt (Metric.ball_mem_nhds s₀ hε)).differentiableWithinAt
theorem Lchi_bound:∃ C:ℝ,0 < C∧∀ s:ℂ,3/5 ≤ s.re → ‖Lchi s‖ ≤ C*(‖s‖+1):=by
 let S:ℝ:=∑' p:ℤ × ℤ,if 4 ≤ max |p.1| |p.2| then (1:ℝ)/((max |p.1| |p.2| : ℤ):ℝ)^(11/5:ℝ) else 0
 have hS_sum:Summable (fun p:ℤ × ℤ =>
  if 4 ≤ max |p.1| |p.2| then (1:ℝ)/((max |p.1| |p.2| : ℤ):ℝ)^(11/5:ℝ) else 0):=
  summable_shell_rpow_inv (by norm_num)
 let F:Finset (ℤ × ℤ):=Finset.Icc (-3) 3 ×ˢ Finset.Icc (-3) 3
 refine ⟨100*S+4*(F.card:ℝ)+1,by
  have:0 ≤ S:=tsum_nonneg fun p=>by split_ifs <;> positivity
  positivity,fun s hs => ?_⟩
 have hu_sum:Summable (fun p:ℤ × ℤ =>
  (if p∈F then (4:ℝ) else 0) +
  100*‖s‖*(if 4 ≤ max |p.1| |p.2| then (1:ℝ)/((max |p.1| |p.2| : ℤ):ℝ)^(11/5:ℝ) else 0)):=
  (summable_of_ne_finset_zero fun p hp=>if_neg hp).add (hS_sum.mul_left _)
 have hbd (p:ℤ × ℤ):‖blk p.1 p.2 s‖ ≤
  (if p∈F then (4:ℝ) else 0) +
  100*‖s‖*(if 4 ≤ max |p.1| |p.2| then (1:ℝ)/((max |p.1| |p.2| : ℤ):ℝ)^(11/5:ℝ) else 0):=by
  by_cases h4:4 ≤ max |p.1| |p.2|
  · have h1:=norm_blk_shell_le h4 (by linarith:1/2 ≤ s.re)
    have hr_ge:(4:ℝ) ≤ (max |p.1| |p.2| : ℤ):=by exact_mod_cast h4
    have hr_pos:(0:ℝ) < (max |p.1| |p.2| : ℤ):=by linarith
    have hle:‖blk p.1 p.2 s‖ ≤ 100*‖s‖/((max |p.1| |p.2| : ℤ):ℝ)^(11/5:ℝ):=
     h1.trans (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hr_pos _)
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)))
    rw [if_pos h4]
    have:0 ≤ (if p∈F then (4:ℝ) else 0):=by split_ifs <;> norm_num
    linarith [show 100*‖s‖*(1/((max |p.1| |p.2| : ℤ):ℝ)^(11/5:ℝ)) =
     100*‖s‖/((max |p.1| |p.2| : ℤ):ℝ)^(11/5:ℝ) by ring]
  · have hpF:p∈F:=by
     simp only [F,Finset.mem_product,Finset.mem_Icc]
     have hlt:max |p.1| |p.2| ≤ 3:=by omega
     exact ⟨abs_le.mp (le_trans (le_max_left _ _) hlt),abs_le.mp (le_trans (le_max_right _ _) hlt)⟩
    obtain ⟨h0,h1,h2⟩:=blkNorm_pos p.1 p.2
    have hcp_le (n:ℕ) (hn:1 ≤ n):‖(n:ℂ)^(-s)‖ ≤ 1:=by
     have hnp:(0:ℝ) < n:=by exact_mod_cast hn
     rw [Complex.norm_natCast_cpow_of_pos (by omega:0 < n),Complex.neg_re,Real.rpow_neg hnp.le]
     exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hn) (by linarith))
    have h4le:‖blk p.1 p.2 s‖ ≤ 4:=by
     unfold blk
     calc _ ≤ ‖Eis.ωC^2*_‖+‖Eis.ωC*_‖:=norm_add_le _ _
       _ = ‖(blkNorm01 p.1 p.2:ℂ)^(-s)-(blkNorm00 p.1 p.2:ℂ)^(-s)‖ +
           ‖(blkNorm11 p.1 p.2:ℂ)^(-s)-(blkNorm00 p.1 p.2:ℂ)^(-s)‖:=by
           rw [norm_mul,norm_mul,norm_pow,Eis.ωC_norm,one_pow,one_mul,one_mul]
       _ ≤ (1+1)+(1+1):=by
           linarith [norm_sub_le ((blkNorm01 p.1 p.2:ℂ)^(-s)) ((blkNorm00 p.1 p.2:ℂ)^(-s)),
                     norm_sub_le ((blkNorm11 p.1 p.2:ℂ)^(-s)) ((blkNorm00 p.1 p.2:ℂ)^(-s)),
                     hcp_le _ h0,hcp_le _ h1,hcp_le _ h2]
       _ = 4:=by norm_num
    simp only [if_pos hpF,if_neg h4,mul_zero,add_zero]
    exact h4le
 have htsum_le:=(norm_tsum_le_tsum_norm (hu_sum.of_nonneg_of_le (fun _=>norm_nonneg _) hbd)).trans
  ((hu_sum.of_nonneg_of_le (fun _=>norm_nonneg _) hbd).tsum_le_tsum hbd hu_sum)
 have hsum_F:∑' p:ℤ × ℤ,(if p∈F then (4:ℝ) else 0)=4*(F.card:ℝ):=by
  rw [tsum_eq_sum fun p hp=>if_neg hp]
  simp [mul_comm]
 rw [(summable_of_ne_finset_zero fun p hp=>if_neg hp).tsum_add (hS_sum.mul_left _),
  hsum_F,tsum_mul_left] at htsum_le
 have hS_nn:0 ≤ S:=tsum_nonneg fun p=>by split_ifs <;> positivity
 change ‖Lchi s‖ ≤ _
 calc ‖Lchi s‖ ≤ 4*(F.card:ℝ)+100*‖s‖*S:=htsum_le
   _ ≤ (100*S+4*(F.card:ℝ)+1)*(‖s‖+1):=by nlinarith [norm_nonneg s]
def blkReFloor (k m:ℤ):ℤ:=
 let n00:ℤ:=(blkNorm00 k m:ℤ)
 let n01:ℤ:=(blkNorm01 k m:ℤ)
 let n11:ℤ:=(blkNorm11 k m:ℤ)
 10000/n00-(10000+2*n01-1)/(2*n01)-(10000+2*n11-1)/(2*n11)
lemma blkReFloor_le (k m:ℤ):(blkReFloor k m:ℝ)/10000 ≤ (blk k m 1).re:=by
 rw [blk_re_one]
 obtain ⟨h0,h1,h2⟩:=blkNorm_pos k m
 have hp0:(0:ℝ) < blkNorm00 k m:=by exact_mod_cast h0
 have hp1:(0:ℝ) < 2*(blkNorm01 k m:ℝ):=by positivity
 have hp2:(0:ℝ) < 2*(blkNorm11 k m:ℝ):=by positivity
 have hi0:((10000/(blkNorm00 k m:ℤ):ℤ):ℝ)/10000 ≤ 1/(blkNorm00 k m:ℝ):=by
  have hd:(10000/(blkNorm00 k m:ℤ))*(blkNorm00 k m:ℤ) ≤ 10000:=
   Int.ediv_mul_le _ (by omega)
  have hdr:((10000/(blkNorm00 k m:ℤ):ℤ):ℝ)*(blkNorm00 k m:ℝ) ≤ 10000:=by
   exact_mod_cast hd
  rw [div_le_div_iff₀ (by norm_num) hp0];linarith
 have hceil (n:ℕ) (hn:1 ≤ n) :
  1/(2*(n:ℝ)) ≤ (((10000+2*(n:ℤ)-1)/(2*(n:ℤ)):ℤ):ℝ)/10000:=by
  have hd:(10000:ℤ) ≤ ((10000+2*(n:ℤ)-1)/(2*(n:ℤ)))*(2*(n:ℤ)):=by
   have hrem:=Int.emod_lt_of_pos (10000+2*(n:ℤ)-1) (by omega:(0:ℤ) < 2*n)
   have hdiv:=Int.mul_ediv_add_emod (10000+2*(n:ℤ)-1) (2*(n:ℤ))
   linarith
  have hdr:(10000:ℝ) ≤ (((10000+2*(n:ℤ)-1)/(2*(n:ℤ)):ℤ):ℝ)*(2*(n:ℝ)):=by
   exact_mod_cast hd
  rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
 have h1c:=hceil (blkNorm01 k m) h1
 have h2c:=hceil (blkNorm11 k m) h2
 unfold blkReFloor;push_cast
 linarith
lemma blkReFloor_sum_ge :
 (8000:ℤ) ≤ ∑ p∈Finset.Icc (-3:ℤ) 3 ×ˢ Finset.Icc (-3:ℤ) 3,blkReFloor p.1 p.2:=by
 decide
lemma abs_blk_re_one_shell_le {k m:ℤ} (hr:4 ≤ max |k| |m|) :
 |(blk k m 1).re| ≤ 4/(27*((max |k| |m| : ℤ):ℝ)^3):=by
 rw [blk_re_one]
 let r:ℝ:=((max |k| |m| : ℤ):ℝ)
 have hr_ge:(4:ℝ) ≤ r:=by change (4:ℝ) ≤ ((max |k| |m| : ℤ):ℝ);exact_mod_cast hr
 have hr_pos:0 < r:=by linarith
 obtain ⟨hn0,hn1,hn2⟩:=blk_norm_shell_ge hr
 obtain ⟨hd1,hd2⟩:=blk_diff_shell_le hr
 have hrew:1/(blkNorm00 k m:ℝ)-1/(2*(blkNorm01 k m:ℝ))-1/(2*(blkNorm11 k m:ℝ)) =
  (1/2:ℝ)*(((blkNorm01 k m:ℝ)-(blkNorm00 k m:ℝ))/((blkNorm00 k m:ℝ)*(blkNorm01 k m:ℝ)) +
   ((blkNorm11 k m:ℝ)-(blkNorm00 k m:ℝ))/((blkNorm00 k m:ℝ)*(blkNorm11 k m:ℝ))):=by
  have h0:(blkNorm00 k m:ℝ)≠0:=by nlinarith
  have h1:(blkNorm01 k m:ℝ)≠0:=by nlinarith
  have h2:(blkNorm11 k m:ℝ)≠0:=by nlinarith
  field_simp [h0,h1,h2];ring
 rw [hrew,abs_mul,abs_of_pos (by norm_num:(0:ℝ) < 1/2)]
 have htri:=abs_add_le
  (((blkNorm01 k m:ℝ)-(blkNorm00 k m:ℝ))/((blkNorm00 k m:ℝ)*(blkNorm01 k m:ℝ)))
  (((blkNorm11 k m:ℝ)-(blkNorm00 k m:ℝ))/((blkNorm00 k m:ℝ)*(blkNorm11 k m:ℝ)))
 have hp01:(18*r^2)^2 ≤ (blkNorm00 k m:ℝ)*(blkNorm01 k m:ℝ):=by nlinarith
 have hp02:(18*r^2)^2 ≤ (blkNorm00 k m:ℝ)*(blkNorm11 k m:ℝ):=by nlinarith
 have hq1 : |((blkNorm01 k m:ℝ)-(blkNorm00 k m:ℝ))/((blkNorm00 k m:ℝ)*(blkNorm01 k m:ℝ))| ≤
  57*r/(18*r^2)^2:=by
  have hden_pos:0 < (blkNorm00 k m:ℝ)*(blkNorm01 k m:ℝ):=lt_of_lt_of_le (by positivity) hp01
  rw [abs_div,abs_of_pos hden_pos]
  exact div_le_div₀ (by positivity) hd1 (by positivity) hp01
 have hq2 : |((blkNorm11 k m:ℝ)-(blkNorm00 k m:ℝ))/((blkNorm00 k m:ℝ)*(blkNorm11 k m:ℝ))| ≤
  39*r/(18*r^2)^2:=by
  have hden_pos:0 < (blkNorm00 k m:ℝ)*(blkNorm11 k m:ℝ):=lt_of_lt_of_le (by positivity) hp02
  rw [abs_div,abs_of_pos hden_pos]
  exact div_le_div₀ (by positivity) hd2 (by positivity) hp02
 have hcalc:(1/2:ℝ)*(57*r/(18*r^2)^2+39*r/(18*r^2)^2) =
  4/(27*r^3):=by
  field_simp [hr_pos.ne'];ring
 linarith
theorem Lchi_one_re_pos:1/5 ≤ (Lchi 1).re:=by
 let F:Finset (ℤ × ℤ):=Finset.Icc (-3) 3 ×ˢ Finset.Icc (-3) 3
 have hsum:Summable (fun p:ℤ × ℤ => blk p.1 p.2 1):=by
  have hs:=(summable_shell_rpow_inv (α:=3) (by norm_num)).mul_left 100
  refine Summable.of_norm_bounded
   ((summable_of_ne_finset_zero (s:=F) (f:=fun p=>if p∈F then (4:ℝ) else 0)
    fun p hp=>if_neg hp).add hs) fun p => ?_
  by_cases h4:4 ≤ max |p.1| |p.2|
  · have h1:=norm_blk_shell_le (s:=1) h4 (by norm_num)
    have hr:(4:ℝ) ≤ ((max |p.1| |p.2| : ℤ):ℝ):=by exact_mod_cast h4
    have hrp:(0:ℝ) < ((max |p.1| |p.2| : ℤ):ℝ):=by linarith
    simp only [norm_one,mul_one,Complex.one_re,show (2*(1:ℝ)+1)=3 by norm_num] at h1
    have hnn:0 ≤ (if p∈F then (4:ℝ) else 0):=by split_ifs <;> norm_num
    rw [if_pos h4]
    linarith [show (100:ℝ)*(1/((max |p.1| |p.2| : ℤ):ℝ)^(3:ℝ)) =
     100/((max |p.1| |p.2| : ℤ):ℝ)^(3:ℝ) by ring]
  · have hpF:p∈F:=by
     simp only [F,Finset.mem_product,Finset.mem_Icc]
     have hlt:max |p.1| |p.2| ≤ 3:=by omega
     exact ⟨abs_le.mp (le_trans (le_max_left _ _) hlt),abs_le.mp (le_trans (le_max_right _ _) hlt)⟩
    obtain ⟨h0,h1,h2⟩:=blkNorm_pos p.1 p.2
    have hcp (n:ℕ) (hn:1 ≤ n):‖(n:ℂ)^(-(1:ℂ))‖ ≤ 1:=by
     rw [Complex.cpow_neg_one,norm_inv,Complex.norm_natCast]
     exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    have hle4:‖blk p.1 p.2 1‖ ≤ 4:=by
     unfold blk
     calc _ ≤ ‖Eis.ωC^2*_‖+‖Eis.ωC*_‖:=norm_add_le _ _
       _ = ‖(blkNorm01 p.1 p.2:ℂ)^(-(1:ℂ))-(blkNorm00 p.1 p.2:ℂ)^(-(1:ℂ))‖ +
           ‖(blkNorm11 p.1 p.2:ℂ)^(-(1:ℂ))-(blkNorm00 p.1 p.2:ℂ)^(-(1:ℂ))‖:=by
           rw [norm_mul,norm_mul,norm_pow,Eis.ωC_norm,one_pow,one_mul,one_mul]
       _ ≤ (1+1)+(1+1):=by
           linarith [norm_sub_le ((blkNorm01 p.1 p.2:ℂ)^(-(1:ℂ))) ((blkNorm00 p.1 p.2:ℂ)^(-(1:ℂ))),
                     norm_sub_le ((blkNorm11 p.1 p.2:ℂ)^(-(1:ℂ))) ((blkNorm00 p.1 p.2:ℂ)^(-(1:ℂ))),
                     hcp _ h0,hcp _ h1,hcp _ h2]
       _ = 4:=by norm_num
    simp [hpF,h4,hle4]
 have hre_eq:(Lchi 1).re = ∑' p:ℤ × ℤ,(blk p.1 p.2 1).re:=Complex.re_tsum hsum
 have hsum_re:Summable (fun p:ℤ × ℤ => (blk p.1 p.2 1).re):=Complex.reCLM.summable hsum
 rw [hre_eq,← hsum_re.sum_add_tsum_compl (s:=F)]
 have hhead:4/5 ≤ ∑ p∈F,(blk p.1 p.2 1).re:=by
  calc (4/5:ℝ)=(8000:ℝ)/10000:=by norm_num
    _ ≤ ((∑ p∈F,blkReFloor p.1 p.2:ℤ):ℝ)/10000:=by
        exact div_le_div_of_nonneg_right (by exact_mod_cast blkReFloor_sum_ge) (by norm_num)
    _ = ∑ p∈F,(blkReFloor p.1 p.2:ℝ)/10000:=by push_cast;rw [Finset.sum_div]
    _ ≤ ∑ p∈F,(blk p.1 p.2 1).re:=Finset.sum_le_sum fun p _=>blkReFloor_le p.1 p.2
 have htail : |∑' p:(Fᶜ : Set (ℤ × ℤ)),(blk p.1.1 p.1.2 1).re| ≤ 16/27:=by
  have hsum_c:Summable (fun p:(Fᶜ : Set (ℤ × ℤ))=>(blk p.1.1 p.1.2 1).re):=
   hsum_re.subtype _
  have hmaj:Summable (fun p:(Fᶜ : Set (ℤ × ℤ)) =>
   (4/27:ℝ)/((max |p.1.1| |p.1.2| : ℤ):ℝ)^3):=by
   have hs:=(summable_shell_rpow_inv (α:=3) (by norm_num)).mul_left (4/27)
   refine (hs.subtype (Fᶜ : Set (ℤ × ℤ))).congr fun p => ?_
   have h4:4 ≤ max |p.1.1| |p.1.2|:=by
    have hp:p.1∉F:=p.2
    have hmem:=mt (show p.1.1∈Finset.Icc (-3) 3∧p.1.2∈Finset.Icc (-3) 3 → p.1∈F from
     fun h=>Finset.mem_product.mpr h) hp
    rw [Finset.mem_Icc,Finset.mem_Icc] at hmem
    by_contra hlt;push Not at hlt
    have hle3:max |p.1.1| |p.1.2| ≤ 3:=by omega
    exact hmem ⟨abs_le.mp (le_trans (le_max_left _ _) hle3),
     abs_le.mp (le_trans (le_max_right _ _) hle3)⟩
   change (4/27:ℝ)*(if 4 ≤ max |p.1.1| |p.1.2| then 1/((max |p.1.1| |p.1.2| : ℤ):ℝ)^(3:ℝ) else 0)=_
   rw [if_pos h4,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast];ring
  have hbd (p:(Fᶜ : Set (ℤ × ℤ))) :
   |(blk p.1.1 p.1.2 1).re| ≤ (4/27:ℝ)/((max |p.1.1| |p.1.2| : ℤ):ℝ)^3:=by
   have h4:4 ≤ max |p.1.1| |p.1.2|:=by
    have hp:p.1∉F:=p.2
    have hmem:=mt (show p.1.1∈Finset.Icc (-3) 3∧p.1.2∈Finset.Icc (-3) 3 → p.1∈F from
     fun h=>Finset.mem_product.mpr h) hp
    rw [Finset.mem_Icc,Finset.mem_Icc] at hmem
    by_contra hlt;push Not at hlt
    have hle3:max |p.1.1| |p.1.2| ≤ 3:=by omega
    exact hmem ⟨abs_le.mp (le_trans (le_max_left _ _) hle3),
     abs_le.mp (le_trans (le_max_right _ _) hle3)⟩
   have:=abs_blk_re_one_shell_le h4
   linarith [show 4/(27*((max |p.1.1| |p.1.2| : ℤ):ℝ)^3) =
    (4/27:ℝ)/((max |p.1.1| |p.1.2| : ℤ):ℝ)^3 by ring]
  have h1:=(norm_tsum_le_tsum_norm hsum_c.norm).trans (hsum_c.norm.tsum_le_tsum hbd hmaj)
  have h2:∑' p:(Fᶜ : Set (ℤ × ℤ)),(4/27:ℝ)/((max |p.1.1| |p.1.2| : ℤ):ℝ)^3 ≤ 16/27:=by
   refine hmaj.tsum_le_of_sum_le fun S => ?_
   let T:=S.image Subtype.val
   let R:=T.sup (fun p=>(max |p.1| |p.2|).toNat)
   have hsub:T⊆(Finset.Icc 4 R).biUnion shellFinset:=by
    intro p hp
    obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp hp
    have h4:4 ≤ max |q.1.1| |q.1.2|:=by
     have hq:=q.2;simp only [Set.mem_compl_iff,Finset.mem_coe,F,Finset.mem_product,Finset.mem_Icc] at hq
     by_contra hlt;push Not at hlt
     have hle3:max |q.1.1| |q.1.2| ≤ 3:=by omega
     exact hq ⟨abs_le.mp (le_trans (le_max_left _ _) hle3),
      abs_le.mp (le_trans (le_max_right _ _) hle3)⟩
    refine Finset.mem_biUnion.mpr ⟨(max |q.1.1| |q.1.2|).toNat,Finset.mem_Icc.mpr ⟨by omega,
     Finset.le_sup (f:=fun z=>(max |z.1| |z.2|).toNat) hp⟩,?_⟩
    rw [mem_shellFinset_iff];omega
   have hdisj:Set.PairwiseDisjoint (Finset.Icc 4 R:Set ℕ) shellFinset:=by
    intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun p hpa hpb=>hab (by
     rw [mem_shellFinset_iff] at hpa hpb;omega)
   have hs2:Summable (fun r:ℕ => if 4 ≤ r then (1:ℝ)/(r:ℝ)^2 else 0):=
    (Real.summable_one_div_nat_pow.mpr (by decide:1 < 2)).of_nonneg_of_le
     (fun r=>by split_ifs <;> positivity) (fun r=>by split_ifs <;> simp [positivity])
   calc ∑ q∈S,(4/27:ℝ)/((max |q.1.1| |q.1.2| : ℤ):ℝ)^3
       = ∑ p∈T,(4/27:ℝ)/((max |p.1| |p.2| : ℤ):ℝ)^3:=
         (Finset.sum_image (f:=fun p:ℤ × ℤ => (4/27:ℝ)/((max |p.1| |p.2| : ℤ):ℝ)^3)
           fun _ _ _ _ h=>Subtype.ext h).symm
     _ ≤ ∑ p∈(Finset.Icc 4 R).biUnion shellFinset,(4/27:ℝ)/((max |p.1| |p.2| : ℤ):ℝ)^3:=
         Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _=>by positivity
     _ = ∑ r∈Finset.Icc 4 R,∑ p∈shellFinset r,(4/27:ℝ)/((max |p.1| |p.2| : ℤ):ℝ)^3:=
         Finset.sum_biUnion hdisj
     _ ≤ ∑ r∈Finset.Icc 4 R,(16/9:ℝ)*(if 4 ≤ r then (1:ℝ)/(r:ℝ)^2 else 0):=by
         refine Finset.sum_le_sum fun r hr => ?_
         have hr4:4 ≤ r:=(Finset.mem_Icc.mp hr).1
         have hterm (p:ℤ × ℤ) (hp:p∈shellFinset r) :
             (4/27:ℝ)/((max |p.1| |p.2| : ℤ):ℝ)^3=(4/27:ℝ)/(r:ℝ)^3:=by
           rw [mem_shellFinset_iff] at hp;rw [hp];simp
         rw [Finset.sum_congr rfl hterm,Finset.sum_const,nsmul_eq_mul,if_pos hr4]
         have hc:((shellFinset r).card:ℝ) ≤ 12*(r:ℝ):=by
           exact_mod_cast card_shellFinset_le_12 r (by omega)
         have hr_pos:(0:ℝ) < r:=by exact_mod_cast (by omega:0 < r)
         calc ((shellFinset r).card:ℝ)*((4/27:ℝ)/(r:ℝ)^3)
             ≤ (12*(r:ℝ))*((4/27:ℝ)/(r:ℝ)^3):=
               mul_le_mul_of_nonneg_right hc (by positivity)
           _ = (16/9:ℝ)*(1/(r:ℝ)^2):=by field_simp [hr_pos.ne'];ring
     _ = (16/9:ℝ) * ∑ r∈Finset.Icc 4 R,(if 4 ≤ r then (1:ℝ)/(r:ℝ)^2 else 0):=by
         rw [← Finset.mul_sum]
     _ ≤ (16/9:ℝ)*(1/3):=
         mul_le_mul_of_nonneg_left
           ((hs2.sum_le_tsum (Finset.Icc 4 R) fun r _=>by split_ifs <;> positivity).trans
             tsum_inv_sq_ge_four_le) (by norm_num)
     _ = 16/27:=by norm_num
  rw [Real.norm_eq_abs] at h1
  exact h1.trans h2
 have hneg:=(abs_le.mp htail).1
 linarith
lemma aEis_conj_eq (n:ℕ):starRingEnd ℂ (aEis n)=aEis n:=by
 unfold aEis
 rw [map_sum]
 refine Finset.sum_bij (fun x _=>Eis.conj x) ?_ ?_ ?_ ?_
 · intro x hx;rw [mem_primNorm_iff] at hx ⊢
   exact ⟨Eis.isPrimary_conj hx.1,by rw [Eis.norm_conj,hx.2]⟩
 · intro x _ y _ h;rw [← Eis.conj_conj x,← Eis.conj_conj y,h]
 · intro y hy;rw [mem_primNorm_iff] at hy
   exact ⟨Eis.conj y,by rw [mem_primNorm_iff];exact ⟨Eis.isPrimary_conj hy.1,by rw [Eis.norm_conj,hy.2]⟩,
    Eis.conj_conj y⟩
 · intro x _;exact (Eis.chi_conj x).symm
lemma aEis_im_zero (n:ℕ):(aEis n).im=0:=by
 have h:=congr_arg Complex.im (aEis_conj_eq n)
 simp [Complex.conj_im] at h;linarith
def cKInvPP (p k:ℕ):ℂ:=
 haveI:=Classical.propDecidable
 if k=0 then 1
 else if p=2∨p=3 then if k=1 then -1 else 0
 else if p % 3=2 then
  match k with
  | 1=>-1 | 2=>-1 | 3=>1 | _=>0
 else if isCubeTwo p then
  match k with
  | 1=>-3 | 2=>3 | 3=>-1 | _=>0
 else
  if k=3 then -1 else 0
def cKInv (n:ℕ):ℂ:=
 if n=0 then 0 else n.factorization.prod fun p k=>cKInvPP p k
lemma cK_conv_cKInv_pp {p:ℕ} (hp:p.Prime) (k:ℕ) :
 ∑ j∈Finset.range (k+1),cK (p^j)*cKInvPP p (k-j)=if k=0 then 1 else 0:=by
 by_cases hk:k=0
 · subst hk;simp [cK_one,cKInvPP]
 rw [if_neg hk]
 have h23:p=2∨p=3∨(p≠2∧p≠3∧(p % 3=2∨(p % 3=1∧isCubeTwo p)∨(p % 3=1∧¬ isCubeTwo p))):=by
  by_cases h2:p=2;· exact Or.inl h2
  by_cases h3:p=3;· exact Or.inr (Or.inl h3)
  have hmod:p % 3≠0:=fun h0=>h3 ((Nat.prime_dvd_prime_iff_eq (by decide:Nat.Prime 3) hp).mp
   (Nat.dvd_of_mod_eq_zero h0)).symm
  have h12:p % 3=1∨p % 3=2:=by omega
  rcases h12 with h1 | h2m
  · by_cases hc:isCubeTwo p
    · exact Or.inr (Or.inr ⟨h2,h3,Or.inr (Or.inl ⟨h1,hc⟩)⟩)
    · exact Or.inr (Or.inr ⟨h2,h3,Or.inr (Or.inr ⟨h1,hc⟩)⟩)
  · exact Or.inr (Or.inr ⟨h2,h3,Or.inl h2m⟩)
 have hzero (m:ℕ) (hm:4 ≤ m):cKInvPP p m=0:=by
  unfold cKInvPP;split_ifs <;> try omega
  all_goals match m,hm with | m+4,_=>rfl
 rcases h23 with rfl | rfl | ⟨h2,h3,hcases⟩
 ·
  have hsum:∑ j∈Finset.range (k+1),cKInvPP 2 (k-j) =
   ∑ m∈Finset.range (k+1),cKInvPP 2 m:=Finset.sum_range_reflect _ (k+1)
  simp_rw [cK_two_pow,one_mul]
  rw [show ∑ j∈Finset.range (k+1),cKInvPP 2 (k-j) =
   ∑ m∈Finset.range (k+1),cKInvPP 2 m from Finset.sum_range_reflect (cKInvPP 2) (k+1)]
  cases k with
  | zero=>exact absurd rfl hk
  | succ k =>
   rw [Finset.sum_range_succ',Finset.sum_range_succ']
   have:∑ i∈Finset.range k,cKInvPP 2 (i+2)=0:=
    Finset.sum_eq_zero fun i _=>by simp [cKInvPP]
   simp [cKInvPP,this]
 ·
  have hsum:∑ j∈Finset.range (k+1),cKInvPP 3 (k-j) =
   ∑ m∈Finset.range (k+1),cKInvPP 3 m:=Finset.sum_range_reflect _ _
  simp_rw [cK_three_pow,one_mul];rw [hsum]
  cases k with
  | zero=>exact absurd rfl hk
  | succ k =>
   rw [Finset.sum_range_succ',Finset.sum_range_succ']
   have:∑ i∈Finset.range k,cKInvPP 3 (i+2)=0:=
    Finset.sum_eq_zero fun i _=>by simp [cKInvPP]
   simp [cKInvPP,this]
 · rcases hcases with h2m | ⟨h1,hc⟩ | ⟨h1,hnc⟩
   ·
    have hterm (j:ℕ):cK (p^j)=((j/2+1:ℕ):ℂ):=cK_mod3_eq2_pow hp h2m h2 j
    have hI (m:ℕ):cKInvPP p m=match m with | 0=>1 | 1=>-1 | 2=>-1 | 3=>1 | _=>0:=by
     unfold cKInvPP
     by_cases hm:m=0
     · subst hm;simp
     · rw [if_neg hm,if_neg (by omega),if_pos h2m]
       cases m with | zero=>exact absurd rfl hm | succ m=>cases m with | zero=>rfl | succ m=>cases m with | zero=>rfl | succ m=>cases m with | zero=>rfl | succ m=>rfl
    by_cases hk1:k=1;· subst hk1;simp [Finset.sum_range_succ,hterm,hI]
    by_cases hk2:k=2;· subst hk2;simp [Finset.sum_range_succ,hterm,hI]
    by_cases hk3:k=3;· subst hk3;simp [Finset.sum_range_succ,hterm,hI]
    have hk4:4 ≤ k:=by omega
    have hfilt:∑ j∈Finset.range (k+1),cK (p^j)*cKInvPP p (k-j) =
     cK (p^k)*1+cK (p^(k-1))*(-1)+cK (p^(k-2))*(-1)+cK (p^(k-3))*1:=by
     let S:Finset ℕ:={k-3,k-2,k-1,k}
     have hsub:S⊆Finset.range (k+1):=by
      intro j hj;simp only [S,Finset.mem_insert,Finset.mem_singleton] at hj
      exact Finset.mem_range.mpr (by omega)
     rw [← Finset.sum_subset hsub]
     · have h1:k-3∉({k-2,k-1,k} : Finset ℕ):=by simp;omega
       have h2':k-2∉({k-1,k} : Finset ℕ):=by simp;omega
       have h3':k-1∉({k} : Finset ℕ):=by simp;omega
       simp only [S,Finset.sum_insert h1,Finset.sum_insert h2',Finset.sum_insert h3',
        Finset.sum_singleton,hI,show k-(k-3)=3 by omega,
        show k-(k-2)=2 by omega,show k-(k-1)=1 by omega,show k-k=0 by omega]
       ring
     · intro j hj hnot
       have hjle:j ≤ k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
       have:4 ≤ k-j:=by
        simp only [S,Finset.mem_insert,Finset.mem_singleton] at hnot;omega
       rw [hzero (k-j) this,mul_zero]
    rw [hfilt,hterm,hterm,hterm,hterm]
    have hnat:((k/2+1:ℤ)-((k-1)/2+1)-((k-2)/2+1)+((k-3)/2+1))=0:=by omega
    have hc0:(((k/2+1:ℕ):ℂ)-(((k-1)/2+1:ℕ):ℂ) -
     (((k-2)/2+1:ℕ):ℂ)+(((k-3)/2+1:ℕ):ℂ))=0:=by
     have hz:((k/2+1:ℕ):ℤ)-((k-1)/2+1:ℕ) -
      ((k-2)/2+1:ℕ)+((k-3)/2+1:ℕ)=0:=by omega
     have hC:=congr_arg (Int.cast (R:=ℂ)) hz
     simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_zero] at hC
     exact hC
    linear_combination hc0
   ·
    have hterm (j:ℕ):cK (p^j)=(((j+1)*(j+2)/2:ℕ):ℂ):=cK_mod3_eq1_cube_pow hp h1 hc j
    have hI (m:ℕ):cKInvPP p m=match m with | 0=>1 | 1=>-3 | 2=>3 | 3=>-1 | _=>0:=by
     unfold cKInvPP;by_cases hm:m=0;· subst hm;simp
     rw [if_neg hm,if_neg (by omega),if_neg (by omega),if_pos hc]
     cases m with | zero=>exact absurd rfl hm | succ m=>cases m with | zero=>rfl | succ m=>cases m with | zero=>rfl | succ m=>cases m with | zero=>rfl | succ m=>rfl
    by_cases hk1:k=1;· subst hk1;simp [Finset.sum_range_succ,hterm,hI]
    by_cases hk2:k=2;· subst hk2;simp [Finset.sum_range_succ,hterm,hI];norm_num
    by_cases hk3:k=3;· subst hk3;simp [Finset.sum_range_succ,hterm,hI];norm_num
    have hk4:4 ≤ k:=by omega
    let S:Finset ℕ:={k-3,k-2,k-1,k}
    have hsub:S⊆Finset.range (k+1):=by
     intro j hj;simp only [S,Finset.mem_insert,Finset.mem_singleton] at hj
     exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · have h1':k-3∉({k-2,k-1,k} : Finset ℕ):=by simp;omega
      have h2':k-2∉({k-1,k} : Finset ℕ):=by simp;omega
      have h3':k-1∉({k} : Finset ℕ):=by simp;omega
      simp only [S,Finset.sum_insert h1',Finset.sum_insert h2',Finset.sum_insert h3',
       Finset.sum_singleton,hI,show k-(k-3)=3 by omega,
       show k-(k-2)=2 by omega,show k-(k-1)=1 by omega,show k-k=0 by omega,hterm]
      have htri (m:ℕ):(2:ℂ)*(((m+1)*(m+2)/2:ℕ):ℂ)=((m:ℂ)+1)*((m:ℂ)+2):=by
       exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (m+1)))
      have hc0:=htri k
      have hc1:=htri (k-1);have hk1r:((k-1:ℕ):ℂ)=(k:ℂ)-1:=by rw [Nat.cast_sub (by omega:1 ≤ k)];simp
      have hc2:=htri (k-2);have hk2r:((k-2:ℕ):ℂ)=(k:ℂ)-2:=by rw [Nat.cast_sub (by omega:2 ≤ k)];simp
      have hc3:=htri (k-3);have hk3r:((k-3:ℕ):ℂ)=(k:ℂ)-3:=by rw [Nat.cast_sub (by omega:3 ≤ k)];simp
      rw [hk1r] at hc1;rw [hk2r] at hc2;rw [hk3r] at hc3
      linear_combination (1/2:ℂ)*hc0-(3/2:ℂ)*hc1+(3/2:ℂ)*hc2-(1/2:ℂ)*hc3
    · intro j hj hnot
      have hjle:j ≤ k:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have:4 ≤ k-j:=by simp only [S,Finset.mem_insert,Finset.mem_singleton] at hnot;omega
      rw [hzero (k-j) this,mul_zero]
   ·
    have hterm (j:ℕ):cK (p^j)=if j % 3=0 then 1 else 0:=cK_mod3_eq1_nocube_pow hp h1 hnc j
    have hI (m:ℕ):cKInvPP p m=if m=0 then 1 else if m=3 then -1 else 0:=by
     unfold cKInvPP;by_cases hm:m=0;· subst hm;simp
     rw [if_neg hm,if_neg (by omega),if_neg (by omega),if_neg hnc]
     simp [hm]
    by_cases hk3:k < 3
    · rw [Finset.sum_eq_single k]
      · simp [hterm,hI,show k % 3≠0 by omega]
      · intro j hj hne;have hjle:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp [hI,show k-j≠0 by omega,show k-j≠3 by omega]
      · intro h;exact absurd (Finset.mem_range.mpr (by omega)) h
    · have hsub:({k-3,k} : Finset ℕ)⊆Finset.range (k+1):=by
       intro j hj;simp only [Finset.mem_insert,Finset.mem_singleton] at hj
       exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      · have hne':k-3∉({k} : Finset ℕ):=by simp;omega
        simp only [Finset.sum_insert hne',Finset.sum_singleton,hI,
         show k-(k-3)=3 by omega,show k-k=0 by omega,hterm]
        have hmod3:(k-3) % 3=k % 3:=by omega
        by_cases hm0:k % 3=0
        · simp [hm0,show (k-3) % 3=0 by omega]
        · simp [hm0,show (k-3) % 3≠0 by omega]
      · intro j hj hnot
        have hjle:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [Finset.mem_insert,Finset.mem_singleton] at hnot
        simp [hI,show k-j≠0 by omega,show k-j≠3 by omega]
def d3 (n:ℕ):ℕ:=n.factorization.prod fun _ k=>(k+1)*(k+2)/2
lemma norm_cKInvPP_le (p k:ℕ):‖cKInvPP p k‖ ≤ (((k+1)*(k+2)/2:ℕ):ℝ):=by
 have h1:(1:ℝ) ≤ (((k+1)*(k+2)/2:ℕ):ℝ):=by
  have:1 ≤ (k+1)*(k+2)/2:=Nat.div_pos (by nlinarith) (by decide)
  exact_mod_cast this
 unfold cKInvPP
 split_ifs
 · simpa using h1
 · simpa using h1
 · simp
 · match k with
   | 0=>norm_num | 1=>norm_num | 2=>norm_num | 3=>norm_num | n+4=>simp
 · match k with
   | 0=>norm_num | 1=>norm_num | 2=>norm_num | 3=>norm_num | n+4=>simp
 · simpa using h1
 · simp
def multK (n:ℕ):ℕ:=
 haveI:=Classical.propDecidable
 let p:=n.minFac
 let k:=n.factorization p
 if p=2∨p=3 then 1
 else if p % 3=2 then if Even k then 3 else 1
 else if isCubeTwo p then 3
 else if 3 ∣ k then 3 else 0
def LambdaK (n:ℕ):ℝ:=(multK n:ℝ)*ArithmeticFunction.vonMangoldt n
lemma LambdaK_bounds (n:ℕ):0 ≤ LambdaK n∧LambdaK n ≤ 3*ArithmeticFunction.vonMangoldt n:=by
 have hm:multK n ≤ 3:=by
  unfold multK;dsimp only;split_ifs <;> omega
 refine ⟨mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg,?_⟩
 exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) ArithmeticFunction.vonMangoldt_nonneg
lemma norm_hCoef_tail_le {p:ℕ} (hp:p.Prime) (h3:p≠3) {σ : ℝ} (hσ : 3/5 ≤ σ) :
 ∑' k:ℕ,‖hCoef (p^k)‖/(p:ℝ)^(k * σ) ≤ 1+200/(p:ℝ)^(2 * σ):=by
 have hp_ge:(2:ℝ) ≤ p:=by exact_mod_cast hp.two_le
 have hp_pos:(0:ℝ) < p:=by linarith
 let q:ℝ:=(p:ℝ)^(-σ)
 have hq_nn:0 ≤ q:=Real.rpow_nonneg hp_pos.le _
 have hq_le:q ≤ (2:ℝ)^(-(3/5:ℝ)):=by
  calc (p:ℝ)^(-σ) ≤ (p:ℝ)^(-(3/5:ℝ)):=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ ≤ (2:ℝ)^(-(3/5:ℝ)):=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp_ge (by norm_num)
 have hq_lt1:q < 1:=lt_of_le_of_lt hq_le (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
 have hq_le_23:q ≤ 2/3:=by
  have hpow:((2:ℝ)^(-(3/5:ℝ)))^(5:ℕ) ≤ (2/3:ℝ)^(5:ℕ):=by
   rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num:(0:ℝ) ≤ 2)]
   norm_num
  exact hq_le.trans (le_of_pow_le_pow_left₀ (by decide) (by norm_num) hpow)
 have hpoly3 (m:ℕ):((m:ℝ)+3)^2 ≤ 16*(4/3:ℝ)^m:=by
  induction m with
  | zero=>norm_num
  | succ m ih =>
   by_cases hm:m < 8
   · have hv:m=0∨m=1∨m=2∨m=3∨m=4∨m=5∨m=6∨m=7:=by omega
     rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
   · push Not at hm
     have hm8:(8:ℝ) ≤ m:=by exact_mod_cast hm
     have hstep:((m:ℝ)+4)^2 ≤ (4/3:ℝ)*((m:ℝ)+3)^2:=by nlinarith
     calc (((m+1:ℕ):ℝ)+3)^2=((m:ℝ)+4)^2:=by push_cast;ring
       _ ≤ (4/3:ℝ)*((m:ℝ)+3)^2:=hstep
       _ ≤ (4/3:ℝ)*(16*(4/3:ℝ)^m):=mul_le_mul_of_nonneg_left ih (by norm_num)
       _ = 16*(4/3:ℝ)^(m+1):=by rw [pow_succ];ring
 have hbd_m (m:ℕ):((m:ℝ)+3)^2*q^m ≤ 16*(8/9:ℝ)^m:=by
  calc ((m:ℝ)+3)^2*q^m
      ≤ (16*(4/3:ℝ)^m)*(2/3:ℝ)^m:=
        mul_le_mul (hpoly3 m) (pow_le_pow_left₀ hq_nn hq_le_23 m) (pow_nonneg hq_nn m) (by positivity)
    _ = 16*((4/3:ℝ)*(2/3:ℝ))^m:=by rw [mul_assoc,← mul_pow]
    _ = 16*(8/9:ℝ)^m:=by norm_num
 have hmaj (k:ℕ):‖hCoef (p^k)‖/(p:ℝ)^(k * σ) ≤
  if k=0 then 1 else if k=1 then 0 else ((k:ℝ)+1)^2*q^k:=by
  split_ifs with h0 h1
  · subst h0;simp [hCoef_one]
  · subst h1;simp [hCoef_prime_ne_three hp h3]
  · have:=norm_hCoef_prime_pow_le hp k
    have hqp:q^k=1/(p:ℝ)^(k * σ):=by
     dsimp [q];rw [← Real.rpow_natCast,← Real.rpow_mul hp_pos.le,mul_comm (-σ),
      mul_neg,Real.rpow_neg hp_pos.le,one_div]
    rw [hqp,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right this (by positivity)
 have hsum_m:Summable (fun m:ℕ => ((m:ℝ)+3)^2*q^m):=
  Summable.of_nonneg_of_le (fun _=>by positivity) hbd_m
   ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 16)
 have htsum_m:∑' m:ℕ,((m:ℝ)+3)^2*q^m ≤ 144:=by
  calc ∑' m:ℕ,((m:ℝ)+3)^2*q^m
      ≤ ∑' m:ℕ,16*(8/9:ℝ)^m:=
        hsum_m.tsum_le_tsum hbd_m ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 16)
    _ = 16 * ∑' m:ℕ,(8/9:ℝ)^m:=tsum_mul_left
    _ = 16*(1-(8/9:ℝ))⁻¹:=by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 144:=by norm_num
 have hq2:q^2=1/(p:ℝ)^(2 * σ):=by
  dsimp [q];rw [← Real.rpow_natCast,← Real.rpow_mul hp_pos.le,
   show -σ * (2:ℕ)=-(2 * σ) by push_cast;ring,Real.rpow_neg hp_pos.le,one_div]
 let tail:ℕ → ℝ:=fun k=>if k=0∨k=1 then 0 else ((k:ℝ)+1)^2*q^k
 have htail_eq_m (m:ℕ):tail (m+2)=q^2*(((m:ℝ)+3)^2*q^m):=by
  change (if m+2=0∨m+2=1 then (0:ℝ) else (((m+2:ℕ):ℝ)+1)^2*q^(m+2))=_
  rw [if_neg (by omega:¬(m+2=0∨m+2=1))];push_cast;rw [pow_add];ring
 have hsum_tail2:Summable (fun m:ℕ => tail (m+2)):=
  (hsum_m.mul_left (q^2)).congr fun m=>(htail_eq_m m).symm
 have hsum_tail:Summable tail:=(summable_nat_add_iff 2).mp hsum_tail2
 have htail_le:∑' k:ℕ,tail k ≤ 200/(p:ℝ)^(2 * σ):=by
  have hsplit:∑' k:ℕ,tail k = ∑ k∈Finset.range 2,tail k + ∑' m:ℕ,tail (m+2):=
   (hsum_tail.sum_add_tsum_nat_add 2).symm
  rw [hsplit,show ∑ k∈Finset.range 2,tail k=0 by
   simp [Finset.sum_range_succ,tail],zero_add]
  rw [show (fun m:ℕ => tail (m+2))=fun m:ℕ => q^2*(((m:ℝ)+3)^2*q^m) from
   funext htail_eq_m,tsum_mul_left,hq2]
  calc (1/(p:ℝ)^(2 * σ)) * ∑' m:ℕ,((m:ℝ)+3)^2*q^m
      ≤ (1/(p:ℝ)^(2 * σ))*144:=mul_le_mul_of_nonneg_left htsum_m (by positivity)
    _ ≤ 200/(p:ℝ)^(2 * σ):=by
        rw [show (1/(p:ℝ)^(2 * σ))*144=144/(p:ℝ)^(2 * σ) by ring]
        exact div_le_div_of_nonneg_right (by norm_num:(144:ℝ) ≤ 200) (by positivity)
 have hsum_rhs1:Summable (fun k:ℕ => if k=0 then (1:ℝ) else 0):=
  summable_of_ne_finset_zero (s:={0}) fun k hk=>if_neg (by simpa using hk)
 have hmaj' (k:ℕ):‖hCoef (p^k)‖/(p:ℝ)^(k * σ) ≤
  (if k=0 then (1:ℝ) else 0)+tail k:=by
  have hmk:=hmaj k
  dsimp [tail]
  by_cases h0:k=0
  · simpa [h0] using hmk
  · by_cases h1:k=1 <;> simpa [h0,h1] using hmk
 have hsum_lhs:Summable (fun k:ℕ => ‖hCoef (p^k)‖/(p:ℝ)^(k * σ)):=
  Summable.of_nonneg_of_le (fun _=>by positivity) hmaj' (hsum_rhs1.add hsum_tail)
 have hle:=hsum_lhs.tsum_le_tsum hmaj' (hsum_rhs1.add hsum_tail)
 rw [hsum_rhs1.tsum_add hsum_tail,show ∑' k:ℕ,(if k=0 then (1:ℝ) else 0)=1 by
  rw [tsum_eq_single 0] <;> simp] at hle
 linarith
def H (s:ℂ):ℂ:=LSeries hCoef s
lemma localH_cube_ge_exp {p:ℕ} (hp:7 ≤ p) :
 Real.exp (-12/(p:ℝ)^2) ≤ (1-3/(p:ℝ))/(1-1/(p:ℝ))^3:=by
 have hpr:(7:ℝ) ≤ p:=by exact_mod_cast hp
 have hp_pos:(0:ℝ) < p:=by linarith
 have hden_pos:(0:ℝ) < (1-1/(p:ℝ))^3:=pow_pos (by
  rw [sub_pos,div_lt_one hp_pos];linarith) 3
 have h1:1-6/(p:ℝ)^2 ≤ (1-3/(p:ℝ))/(1-1/(p:ℝ))^3:=by
  rw [le_div_iff₀ hden_pos]
  have hmul:(1-6/(p:ℝ)^2)*(1-1/(p:ℝ))^3 ≤ 1-3/(p:ℝ) ↔
   0 ≤ 3*(p:ℝ)^3-17*(p:ℝ)^2+18*(p:ℝ)-6:=by
   have hp5:(p:ℝ)^5≠0:=pow_ne_zero 5 hp_pos.ne'
   have hdiff:(1-3/(p:ℝ))-(1-6/(p:ℝ)^2)*(1-1/(p:ℝ))^3 =
    (3*(p:ℝ)^3-17*(p:ℝ)^2+18*(p:ℝ)-6)/(p:ℝ)^5:=by
    field_simp [hp_pos.ne'];ring
   constructor <;> intro h
   · have hpos:0 ≤ (1-3/(p:ℝ))-(1-6/(p:ℝ)^2)*(1-1/(p:ℝ))^3:=by linarith
     rw [hdiff,div_nonneg_iff] at hpos
     rcases hpos with ⟨ha,_⟩ | ⟨_,hb⟩
     · exact ha
     · exfalso;linarith [pow_pos hp_pos 5]
   · have:0 ≤ (3*(p:ℝ)^3-17*(p:ℝ)^2+18*(p:ℝ)-6)/(p:ℝ)^5:=
      div_nonneg h (pow_pos hp_pos 5).le
     linarith
  rw [hmul]
  nlinarith [sq_nonneg ((p:ℝ)-7)]
 have h2:Real.exp (-12/(p:ℝ)^2) ≤ 1-6/(p:ℝ)^2:=by
  let x:ℝ:=6/(p:ℝ)^2
  have hx0:0 ≤ x:=by positivity
  have hx_le:x ≤ 1/2:=by
   dsimp [x];rw [div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith
  have hexp:1+2*x ≤ Real.exp (2*x):=by linarith [Real.add_one_le_exp (2*x)]
  have hprod:1 ≤ Real.exp (2*x)*(1-x):=by
   calc (1:ℝ) ≤ (1+2*x)*(1-x):=by nlinarith
     _ ≤ Real.exp (2*x)*(1-x):=
         mul_le_mul_of_nonneg_right hexp (by linarith)
  have hrew:-12/(p:ℝ)^2=-(2*x):=by dsimp [x];ring
  rw [hrew,Real.exp_neg]
  calc (Real.exp (2*x))⁻¹
      ≤ (Real.exp (2*x))⁻¹ * (Real.exp (2*x)*(1-x)):=
        le_mul_of_one_le_right (inv_nonneg.mpr (Real.exp_pos _).le) hprod
    _ = 1-x:=by field_simp [(Real.exp_pos (2*x)).ne']
 exact h2.trans h1
def primEquiv:(ℤ × ℤ × Fin 4) ≃ {x:Eis // Eis.isPrimary x} where
 toFun p:=
  match p.2.2 with
  | 0=>⟨Eis.mk (1+6*p.1) (6*p.2.1),by unfold Eis.isPrimary;simp;omega⟩
  | 1=>⟨Eis.mk (1+6*p.1) (6*p.2.1+3),by unfold Eis.isPrimary;simp;omega⟩
  | 2=>⟨Eis.mk (1+6*p.1+3) (6*p.2.1),by unfold Eis.isPrimary;simp;omega⟩
  | 3=>⟨Eis.mk (1+6*p.1+3) (6*p.2.1+3),by unfold Eis.isPrimary;simp;omega⟩
 invFun x:=
  let k:=(x.1.a-1)/6
  let m:=x.1.b/6
  let r1:=(x.1.a-1) % 6
  let r2:=x.1.b % 6
  (k,m,if r1=0 then (if r2=0 then 0 else 1) else (if r2=0 then 2 else 3))
 left_inv:=by
  rintro ⟨k,m,i⟩
  have hd1 (x:ℤ):(1+6*x-1)/6=x:=by omega
  have hm1 (x:ℤ):(1+6*x-1) % 6=0:=by omega
  have hd2 (x:ℤ):(1+6*x+3-1)/6=x:=by omega
  have hm2 (x:ℤ):(1+6*x+3-1) % 6=3:=by omega
  have hd3 (x:ℤ):(6*x)/6=x:=by omega
  have hm3 (x:ℤ):(6*x) % 6=0:=by omega
  have hd4 (x:ℤ):(6*x+3)/6=x:=by omega
  have hm4 (x:ℤ):(6*x+3) % 6=3:=by omega
  fin_cases i <;> simp [hd1,hm1,hd2,hm2,hd3,hm3,hd4,hm4]
 right_inv:=by
  rintro ⟨⟨a,b⟩,hx⟩
  unfold Eis.isPrimary at hx
  dsimp only at hx
  have ha:(a-1) % 6=0∨(a-1) % 6=3:=by
   have ha3:(a-1) % 3=0:=by have h:=hx.1;omega
   have hdiv:a-1=3*((a-1)/3):=by omega
   have hpar:((a-1)/3) % 2=0∨((a-1)/3) % 2=1:=by omega
   rcases hpar with h0 | h1 <;> [exact Or.inl (by omega);exact Or.inr (by omega)]
  have hb:b % 6=0∨b % 6=3:=by
   have hb3:b % 3=0:=hx.2
   have hdiv:b=3*(b/3):=by omega
   have hpar:(b/3) % 2=0∨(b/3) % 2=1:=by omega
   rcases hpar with h0 | h1 <;> [exact Or.inl (by omega);exact Or.inr (by omega)]
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · apply Subtype.ext;dsimp;simp only [ha,hb,↓reduceIte];congr 1 <;> omega
  · apply Subtype.ext;dsimp;simp only [ha,hb,↓reduceIte,show (3:ℤ)≠0 by decide];congr 1 <;> omega
  · apply Subtype.ext;dsimp;simp only [ha,hb,↓reduceIte,show (3:ℤ)≠0 by decide];congr 1 <;> omega
  · apply Subtype.ext;dsimp;simp only [ha,hb,↓reduceIte,show (3:ℤ)≠0 by decide];congr 1 <;> omega
lemma chi_primEquiv (k m:ℤ) (i:Fin 4) :
 Eis.chi (primEquiv (k,m,i)).1 =
  match i with | 0=>1 | 1=>Eis.ωC^2 | 2=>0 | 3=>Eis.ωC:=by
 fin_cases i <;> (dsimp [primEquiv,Eis.chi];simp only [
  show (1+6*k) % 2=1 by omega,show (6*m) % 2=0 by omega,
  show (6*m+3) % 2=1 by omega,show (1+6*k+3) % 2=0 by omega];try norm_num)
lemma norm_primEquiv_ge_max {k m:ℤ} {i:Fin 4} (hr:4 ≤ max |k| |m|) :
 18*((max |k| |m| : ℤ):ℝ)^2 ≤ ((primEquiv (k,m,i)).1.norm:ℝ):=by
 obtain ⟨h00,h01,h11⟩:=blk_norm_shell_ge hr
 fin_cases i
 · exact h00
 · exact h01
 · have hstep (a b:ℤ) (h:5*((max |k| |m| : ℤ):ℝ) ≤ |(a:ℝ)|∨5*((max |k| |m| : ℤ):ℝ) ≤ |(b:ℝ)|) :
    18*((max |k| |m| : ℤ):ℝ)^2 ≤ ((Eis.mk a b).norm:ℝ):=by
    obtain ⟨ha,hb⟩:=eis_norm_ge_three_quarters a b
    have hrm:(0:ℝ) ≤ ((max |k| |m| : ℤ):ℝ):=by exact_mod_cast (by omega:(0:ℤ) ≤ max |k| |m|)
    rcases h with h | h
    · have hsq:(5*((max |k| |m| : ℤ):ℝ))^2 ≤ |(a:ℝ)| ^ 2:=
       pow_le_pow_left₀ (by linarith) h 2
      rw [sq_abs] at hsq;linarith
    · have hsq:(5*((max |k| |m| : ℤ):ℝ))^2 ≤ |(b:ℝ)| ^ 2:=
       pow_le_pow_left₀ (by linarith) h 2
      rw [sq_abs] at hsq;linarith
   have h5 (x:ℤ) (hx : |(x:ℝ)| = ((max |k| |m| : ℤ):ℝ)) (d:ℤ) (hd : |d| ≤ 4) :
    5*((max |k| |m| : ℤ):ℝ) ≤ |((6*x+d:ℤ):ℝ)|:=by
    have hr4:(4:ℝ) ≤ ((max |k| |m| : ℤ):ℝ):=by exact_mod_cast hr
    have htri:=abs_add_le ((6*x+d:ℤ):ℝ) (-(d:ℝ))
    have hd_r : |(d:ℝ)| ≤ 4:=by exact_mod_cast hd
    rw [abs_neg] at htri
    have h6 : |((6*x:ℤ):ℝ)| = 6*((max |k| |m| : ℤ):ℝ):=by
     rw [Int.cast_mul,abs_mul,show |((6:ℤ):ℝ)| = 6 by norm_num,hx]
    have heq:((6*x+d:ℤ):ℝ) + -(d:ℝ)=((6*x:ℤ):ℝ):=by push_cast;ring
    rw [heq,h6] at htri;linarith
   rcases max_choice |k| |m| with hk | hm
   · have hkr : |(k:ℝ)| = ((max |k| |m| : ℤ):ℝ):=by rw [hk];simp [Int.cast_abs]
     exact hstep _ _ (Or.inl (by
      have h:=h5 k hkr 4 (by decide)
      have heq:((6*k+4:ℤ):ℝ)=((1+6*k+3:ℤ):ℝ):=by push_cast;ring
      rwa [heq] at h))
   · have hmr : |(m:ℝ)| = ((max |k| |m| : ℤ):ℝ):=by rw [hm];simp [Int.cast_abs]
     exact hstep _ _ (Or.inr (by simpa using h5 m hmr 0 (by decide)))
 · exact h11
lemma summable_primary_norm_rpow {σ : ℝ} (hσ : 1 < σ) :
 Summable (fun x : {x:Eis // Eis.isPrimary x} => (x.1.norm:ℝ)^(-σ)):=by
 have hsum_fin (i:Fin 4):Summable (fun p:ℤ × ℤ =>
  ((primEquiv (p.1,p.2,i)).1.norm:ℝ)^(-σ)):=by
  let F:Finset (ℤ × ℤ):=Finset.Icc (-3) 3 ×ˢ Finset.Icc (-3) 3
  refine Summable.of_nonneg_of_le (fun _=>by positivity) (fun p => ?_)
   ((summable_of_ne_finset_zero (s:=F) (f:=fun q=>if q∈F then (1:ℝ) else 0)
    fun _ h=>if_neg h).add (summable_shell_rpow_inv (α:=2 * σ) (by linarith)))
  have hpos:1 ≤ (primEquiv (p.1,p.2,i)).1.norm:=by
   have h0:(primEquiv (p.1,p.2,i)).1.norm≠0:=
    mt (Eis.norm_eq_zero_iff _).mp (Eis.isPrimary_ne_zero (primEquiv (p.1,p.2,i)).2)
   omega
  by_cases h4:4 ≤ max |p.1| |p.2|
  · have hge:=norm_primEquiv_ge_max (i:=i) h4
    have hr_ge:(4:ℝ) ≤ ((max |p.1| |p.2| : ℤ):ℝ):=by exact_mod_cast h4
    have hr_pos:(0:ℝ) < ((max |p.1| |p.2| : ℤ):ℝ):=by linarith
    have hsq:((max |p.1| |p.2| : ℤ):ℝ)^2 ≤ ((primEquiv (p.1,p.2,i)).1.norm:ℝ):=by nlinarith
    have hbd:((primEquiv (p.1,p.2,i)).1.norm:ℝ)^(-σ) ≤
     1/((max |p.1| |p.2| : ℤ):ℝ)^(2 * σ):=by
     rw [Real.rpow_neg (Nat.cast_nonneg _),one_div]
     refine inv_anti₀ (Real.rpow_pos_of_pos hr_pos _) ?_
     calc ((max |p.1| |p.2| : ℤ):ℝ)^(2 * σ)
         = (((max |p.1| |p.2| : ℤ):ℝ)^(2:ℕ)) ^ σ:=by
             rw [← Real.rpow_natCast,← Real.rpow_mul hr_pos.le];norm_num
       _ ≤ ((primEquiv (p.1,p.2,i)).1.norm:ℝ) ^ σ:=
             Real.rpow_le_rpow (by positivity) hsq (by linarith)
    rw [if_pos h4]
    have hF_nn:0 ≤ (if p∈F then (1:ℝ) else 0):=by split_ifs <;> norm_num
    linarith
  · have hpF:p∈F:=by
     simp only [F,Finset.mem_product,Finset.mem_Icc]
     have hlt:max |p.1| |p.2| ≤ 3:=by omega
     exact ⟨abs_le.mp (le_trans (le_max_left _ _) hlt),abs_le.mp (le_trans (le_max_right _ _) hlt)⟩
    rw [if_pos hpF,if_neg h4,add_zero,Real.rpow_neg (Nat.cast_nonneg _)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hpos) (by linarith))
 have hprod:Summable (fun p:(ℤ × ℤ) × Fin 4=>((primEquiv (p.1.1,p.1.2,p.2)).1.norm:ℝ)^(-σ)):=by
  refine (summable_prod_of_nonneg (fun _=>by positivity)).mpr
   ⟨fun _=>(hasSum_fintype _).summable,?_⟩
  rw [show (fun p:ℤ × ℤ => ∑' i:Fin 4,((primEquiv (p.1,p.2,i)).1.norm:ℝ)^(-σ)) =
   fun p=>∑ i:Fin 4,((primEquiv (p.1,p.2,i)).1.norm:ℝ)^(-σ) from
   funext fun _=>tsum_fintype _]
  exact summable_sum fun i _=>hsum_fin i
 let assoc:((ℤ × ℤ) × Fin 4) ≃ (ℤ × ℤ × Fin 4):=Equiv.prodAssoc ℤ ℤ (Fin 4)
 exact primEquiv.summable_iff.mp (assoc.summable_iff.mp hprod)
lemma norm_chi_le_one (x:Eis):‖Eis.chi x‖ ≤ 1:=by
 unfold Eis.chi
 have ha:x.a % 2=0∨x.a % 2=1:=by omega
 have hb:x.b % 2=0∨x.b % 2=1:=by omega
 rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> simp [h1,h2,Eis.ωC_norm]
lemma norm_primary_term_le {s:ℂ} (x : {x:Eis // Eis.isPrimary x}) :
 ‖Eis.chi x.1*(x.1.norm:ℂ)^(-s)‖ ≤ (x.1.norm:ℝ)^(-s.re):=by
 have hpos:0 < x.1.norm:=Nat.pos_of_ne_zero
  (mt (Eis.norm_eq_zero_iff _).mp (Eis.isPrimary_ne_zero x.2))
 rw [norm_mul,Complex.norm_natCast_cpow_of_pos hpos,Complex.neg_re]
 exact mul_le_of_le_one_left (by positivity) (norm_chi_le_one x.1)
lemma summable_primary_term {s:ℂ} (hs:1 < s.re) :
 Summable (fun x : {x:Eis // Eis.isPrimary x} =>
  Eis.chi x.1*(x.1.norm:ℂ)^(-s)):=
 Summable.of_norm_bounded (summable_primary_norm_rpow hs) norm_primary_term_le
def normFiberEquiv:(Σ n:ℕ,{x:Eis // Eis.isPrimary x∧x.norm=n}) ≃ {x:Eis // Eis.isPrimary x} where
 toFun z:=⟨z.2.1,z.2.2.1⟩
 invFun x:=⟨x.1.norm,⟨x.1,x.2,rfl⟩⟩
 left_inv:=fun ⟨_,⟨_,_,h⟩⟩=>by subst h;rfl
 right_inv:=fun _=>rfl
lemma LSeriesSummable_aEis {s:ℂ} (hs:1 < s.re):LSeriesSummable aEis s:=by
 have hnorm_sum:Summable (fun z : Σ n:ℕ,{x:Eis // Eis.isPrimary x∧x.norm=n} =>
  ((normFiberEquiv z).1.norm:ℝ)^(-s.re)):=
  normFiberEquiv.summable_iff.mpr (summable_primary_norm_rpow hs)
 have hbd_n (n:ℕ):‖LSeries.term aEis s n‖ ≤
  ∑' x : {x:Eis // Eis.isPrimary x∧x.norm=n},(x.1.norm:ℝ)^(-s.re):=by
  by_cases hn:n=0
  · subst hn;simp [LSeries.term_zero]
    exact tsum_nonneg fun _=>by positivity
  · rw [LSeries.term_of_ne_zero hn,norm_div,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
     div_eq_mul_inv,← Real.rpow_neg (Nat.cast_nonneg n)]
    haveI:Fintype {x:Eis // Eis.isPrimary x∧x.norm=n}:=
     Fintype.ofEquiv {x // x∈primNorm n}
      { toFun:=fun x=>⟨x.1,mem_primNorm_iff.mp x.2⟩
        invFun:=fun x=>⟨x.1,mem_primNorm_iff.mpr x.2⟩
        left_inv:=fun _=>rfl
        right_inv:=fun _=>rfl }
    rw [tsum_fintype]
    have hcard:‖aEis n‖ ≤ ∑ x : {x:Eis // Eis.isPrimary x∧x.norm=n},(1:ℝ):=by
     unfold aEis
     calc ‖∑ x∈primNorm n,Eis.chi x‖
         ≤ ∑ x∈primNorm n,‖Eis.chi x‖:=norm_sum_le _ _
       _ ≤ ∑ _x∈primNorm n,(1:ℝ):=Finset.sum_le_sum fun x _=>norm_chi_le_one x
       _ = ∑ _x : {x:Eis // Eis.isPrimary x∧x.norm=n},(1:ℝ):=by
             refine Finset.sum_bij (fun x hx=>⟨x,mem_primNorm_iff.mp hx⟩)
               (fun _ _=>Finset.mem_univ _)
               (fun _ _ _ _ h=>congr_arg Subtype.val h)
               (fun y _=>⟨y.1,mem_primNorm_iff.mpr y.2,rfl⟩)
               (fun _ _=>rfl)
    calc ‖aEis n‖*(n:ℝ)^(-s.re)
        ≤ (∑ _x : {x:Eis // Eis.isPrimary x∧x.norm=n},(1:ℝ))*(n:ℝ)^(-s.re):=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ _x : {x:Eis // Eis.isPrimary x∧x.norm=n},(n:ℝ)^(-s.re):=by
          rw [Finset.sum_mul];simp
      _ = ∑ x : {x:Eis // Eis.isPrimary x∧x.norm=n},(x.1.norm:ℝ)^(-s.re):=
          Finset.sum_congr rfl fun x _=>by rw [x.2.2]
 have hsum_sigma:Summable (fun n:ℕ =>
  ∑' x : {x:Eis // Eis.isPrimary x∧x.norm=n},(x.1.norm:ℝ)^(-s.re)):=
  (summable_sigma_of_nonneg (fun _=>by positivity)).mp hnorm_sum |>.2
 exact Summable.of_norm_bounded hsum_sigma hbd_n
theorem Lchi_eq_LSeries {s:ℂ} (hs:1 < s.re):Lchi s=LSeries aEis s:=by
 let g (x : {x:Eis // Eis.isPrimary x}):ℂ:=Eis.chi x.1*(x.1.norm:ℂ)^(-s)
 have hg:Summable g:=summable_primary_term hs
 have hlhs:∑' x,g x=Lchi s:=by
  let e':((ℤ × ℤ) × Fin 4) ≃ {x:Eis // Eis.isPrimary x}:=(Equiv.prodAssoc ℤ ℤ (Fin 4)).trans primEquiv
  rw [← e'.tsum_eq g]
  have hsum_e:Summable (g ∘ e'):=e'.summable_iff.mpr hg
  have hprod_eq:∑' p:(ℤ × ℤ) × Fin 4,g (e' p) =
   ∑' p:ℤ × ℤ,∑' i:Fin 4,g (e' (p,i)):=
   hsum_e.tsum_prod' (fun _=>(hasSum_fintype _).summable)
  rw [hprod_eq]
  unfold Lchi
  refine tsum_congr fun p => ?_
  rw [tsum_fintype,Fin.sum_univ_four]
  simp only [e',Equiv.trans_apply,Equiv.prodAssoc_apply,g,chi_primEquiv,zero_mul,add_zero,one_mul]
  unfold blk
  change ((blkNorm00 p.1 p.2:ℂ)^(-s)+Eis.ωC^2*(blkNorm01 p.1 p.2:ℂ)^(-s) +
   Eis.ωC*(blkNorm11 p.1 p.2:ℂ)^(-s)) =
   Eis.ωC^2*((blkNorm01 p.1 p.2:ℂ)^(-s)-(blkNorm00 p.1 p.2:ℂ)^(-s)) +
    Eis.ωC*((blkNorm11 p.1 p.2:ℂ)^(-s)-(blkNorm00 p.1 p.2:ℂ)^(-s))
  linear_combination (blkNorm00 p.1 p.2:ℂ)^(-s)*Eis.ωC_sum
 have hrhs:∑' x,g x=LSeries aEis s:=by
  rw [← normFiberEquiv.tsum_eq g]
  haveI (n:ℕ):Fintype {x:Eis // Eis.isPrimary x∧x.norm=n}:=
   Fintype.ofEquiv {x // x∈primNorm n}
    { toFun:=fun x=>⟨x.1,mem_primNorm_iff.mp x.2⟩
      invFun:=fun x=>⟨x.1,mem_primNorm_iff.mpr x.2⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  have he:Summable (fun z=>g (normFiberEquiv z)):=normFiberEquiv.summable_iff.mpr hg
  rw [he.tsum_sigma' (fun _=>(hasSum_fintype _).summable)]
  unfold LSeries
  refine tsum_congr fun n => ?_
  by_cases hn:n=0
  · subst hn;simp only [LSeries.term_zero]
    have hz (x : {x:Eis // Eis.isPrimary x∧x.norm=0}):False:=
     Eis.isPrimary_ne_zero x.2.1 (Eis.norm_eq_zero_iff x.1 |>.mp x.2.2)
    haveI:IsEmpty {x:Eis // Eis.isPrimary x∧x.norm=0}:=⟨hz⟩
    simp
  · rw [LSeries.term_of_ne_zero hn,div_eq_mul_inv,← Complex.cpow_neg]
    haveI:Fintype {x:Eis // Eis.isPrimary x∧x.norm=n}:=
     Fintype.ofEquiv {x // x∈primNorm n}
      { toFun:=fun x=>⟨x.1,mem_primNorm_iff.mp x.2⟩
        invFun:=fun x=>⟨x.1,mem_primNorm_iff.mpr x.2⟩
        left_inv:=fun _=>rfl
        right_inv:=fun _=>rfl }
    rw [tsum_fintype]
    unfold aEis
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun x _=>x.1)
     (fun x _=>mem_primNorm_iff.mpr x.2)
     (fun _ _ _ _ h=>Subtype.ext h)
     (fun y hy=>⟨⟨y,mem_primNorm_iff.mp hy⟩,Finset.mem_univ _,rfl⟩)
     (fun x _=>by simp [g,normFiberEquiv,x.2.2])
 rw [← hlhs,hrhs]
lemma Lchi_one_im_zero:(Lchi 1).im=0:=by
 have hcont:ContinuousAt Lchi 1:=
  (Lchi_differentiableOn.differentiableAt
   ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp;norm_num))).continuousAt
 have hlim:Tendsto (fun σ : ℝ => (Lchi (σ : ℂ)).im) (𝓝[>] 1) (𝓝 (Lchi 1).im):=
  (Complex.continuous_im.continuousAt.comp (ContinuousAt.comp (f:=fun σ : ℝ => (σ : ℂ))
   (g:=Lchi) hcont Complex.continuous_ofReal.continuousAt)).tendsto.mono_left nhdsWithin_le_nhds
 have hev:∀ᶠ σ : ℝ in 𝓝[>] 1,(Lchi (σ : ℂ)).im=0:=by
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ1:(1:ℝ) < (σ : ℂ).re:=by simp;exact hσ
  rw [Lchi_eq_LSeries hσ1]
  unfold LSeries
  rw [Complex.im_tsum (LSeriesSummable_aEis hσ1)]
  have hstep (n:ℕ) (hn0:n≠0):(LSeries.term aEis (σ : ℂ) n).im=0:=by
   rw [LSeries.term_of_ne_zero hn0,div_eq_mul_inv,← Complex.cpow_neg]
   have hcp:(n:ℂ)^(-(σ : ℂ))=(((n:ℝ)^(-σ):ℝ):ℂ):=by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_neg,← Complex.ofReal_cpow (Nat.cast_nonneg n)]
   rw [hcp,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,aEis_im_zero n];ring
  have hall:(fun n:ℕ => (LSeries.term aEis (σ : ℂ) n).im)=fun _=>(0:ℝ):=
   funext fun n=>by
    by_cases hn:n=0
    · simp [hn,LSeries.term]
    · exact hstep n hn
  rw [hall,tsum_zero]
 exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h=>h.symm))
lemma cKInv_one:cKInv 1=1:=by simp [cKInv]
lemma cKInvPP_zero (p:ℕ):cKInvPP p 0=1:=by simp [cKInvPP]
lemma cKInv_mul_coprime {m n:ℕ} (hcop:Nat.Coprime m n) :
 cKInv (m*n)=cKInv m*cKInv n:=by
 by_cases hm:m=0;· subst hm;simp [cKInv]
 by_cases hn:n=0;· subst hn;simp [cKInv]
 unfold cKInv
 rw [if_neg (mul_ne_zero hm hn),if_neg hm,if_neg hn,Nat.factorization_mul hm hn]
 have hdisj:Disjoint m.factorization.support n.factorization.support:=by
  rw [Finset.disjoint_left]
  intro p hpm hpn
  have h1:=(Nat.support_factorization m▸hpm)
  have h2:=(Nat.support_factorization n▸hpn)
  have hp:=(Nat.mem_primeFactors.mp h1).1
  exact hp.not_dvd_one (hcop.gcd_eq_one▸Nat.dvd_gcd (Nat.mem_primeFactors.mp h1).2.1 (Nat.mem_primeFactors.mp h2).2.1)
 exact Finsupp.prod_add_index_of_disjoint hdisj (fun p k=>cKInvPP p k)
lemma cK_conv_cKInv_eq {n:ℕ} :
 LSeries.convolution cK cKInv n=if n=1 then 1 else 0:=by
 by_cases hn0:n=0
 · subst hn0;simp [LSeries.convolution]
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  by_cases h1:n=1
  · subst h1;unfold LSeries.convolution
    rw [ArithmeticFunction.mul_apply,Nat.divisorsAntidiagonal_one,Finset.sum_singleton]
    change (if (1:ℕ)=0 then 0 else cK 1)*(if (1:ℕ)=0 then 0 else cKInv 1)=1
    simp [cK_one,cKInv_one]
  · rw [if_neg h1]
    let p:=n.minFac
    have hp:p.Prime:=Nat.minFac_prime h1
    let k:=n.factorization p
    have hk:1 ≤ k:=(hp.dvd_iff_one_le_factorization hn0).mp (Nat.minFac_dvd n)
    let m:=n/p^k
    have hpk_dvd:p^k ∣ n:=Nat.ordProj_dvd n p
    have hmul:p^k*m=n:=Nat.mul_div_cancel' hpk_dvd
    have hcop:Nat.Coprime (p^k) m:=by
     refine (Nat.coprime_pow_left_iff (by omega) p m).mpr ?_
     exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hn0)
    have hpp:LSeries.convolution cK cKInv (p^k)=0:=by
     unfold LSeries.convolution
     rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y =>
      (toArithmeticFunction cK) x*(toArithmeticFunction cKInv) y),
      Nat.divisors_prime_pow hp,Finset.sum_map]
     simp only [Function.Embedding.coeFn_mk]
     have hsum:∑ j∈Finset.range (k+1),
      (toArithmeticFunction cK) (p^j)*(toArithmeticFunction cKInv) (p^k/p^j) =
      ∑ j∈Finset.range (k+1),cK (p^j)*cKInvPP p (k-j):=by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.pow_div hjle hp.pos]
      have h1':p^j≠0:=pow_ne_zero _ hp.ne_zero
      have h2':p^(k-j)≠0:=pow_ne_zero _ hp.ne_zero
      change (if p^j=0 then 0 else cK (p^j))*(if p^(k-j)=0 then 0 else cKInv (p^(k-j)))=_
      rw [if_neg h1',if_neg h2']
      congr 1
      by_cases hkj:k-j=0
      · simp [hkj,cKInv,cKInvPP]
      · unfold cKInv;rw [if_neg h2',hp.factorization_pow]
        rw [Finsupp.prod_single_index (cKInvPP_zero p)]
     rw [hsum,cK_conv_cKInv_pp hp k,if_neg (by omega)]
    rw [← hmul,conv_mul_coprime cK_one cKInv_one (fun _ _ h=>cK_mul_coprime h)
     (fun _ _ h=>cKInv_mul_coprime h) hcop,hpp,zero_mul]
lemma d3_eq_conv_ones {n:ℕ} (hn0:n≠0) :
 (d3 n:ℂ)=LSeries.convolution 1 (LSeries.convolution 1 1) n:=by
 have hd3_mul:∀ a b,Nat.Coprime a b → a≠0 → b≠0 → (d3 (a*b):ℂ)=(d3 a:ℂ)*(d3 b:ℂ):=by
  intro a b hab ha hb
  unfold d3;rw [Nat.factorization_mul ha hb]
  have hdisj:Disjoint a.factorization.support b.factorization.support:=by
   rw [Finset.disjoint_left];intro p hpa hpb
   have h1:=(Nat.support_factorization a▸hpa)
   have h2:=(Nat.support_factorization b▸hpb)
   exact (Nat.mem_primeFactors.mp h1).1.not_dvd_one
    (hab.gcd_eq_one▸Nat.dvd_gcd (Nat.mem_primeFactors.mp h1).2.1 (Nat.mem_primeFactors.mp h2).2.1)
  exact_mod_cast (Finsupp.prod_add_index_of_disjoint hdisj (fun _ k=>(k+1)*(k+2)/2))
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  by_cases h1:n=1
  · subst h1
    have h11:LSeries.convolution (1:ℕ → ℂ) 1 1=1:=by
     unfold LSeries.convolution
     rw [ArithmeticFunction.mul_apply,Nat.divisorsAntidiagonal_one,Finset.sum_singleton]
     change (if (1:ℕ)=0 then 0 else (1:ℂ))*(if (1:ℕ)=0 then 0 else (1:ℂ))=1
     simp
    have hd1:(d3 1:ℂ)=1:=by simp [d3]
    rw [hd1]
    unfold LSeries.convolution
    rw [ArithmeticFunction.mul_apply,Nat.divisorsAntidiagonal_one,Finset.sum_singleton]
    change (1:ℂ)=(if (1:ℕ)=0 then 0 else (1:ℂ)) *
     (if (1:ℕ)=0 then 0 else LSeries.convolution (1:ℕ → ℂ) 1 1)
    simp [h11]
  · let p:=n.minFac
    have hp:p.Prime:=Nat.minFac_prime h1
    let k:=n.factorization p
    have hk:1 ≤ k:=(hp.dvd_iff_one_le_factorization hn0).mp (Nat.minFac_dvd n)
    let m:=n/p^k
    have hmul:p^k*m=n:=Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
    have hcop:Nat.Coprime (p^k) m:=
     (Nat.coprime_pow_left_iff (by omega) p m).mpr
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hn0))
    have h11_1:LSeries.convolution (1:ℕ → ℂ) 1 1=1:=by
     unfold LSeries.convolution
     rw [ArithmeticFunction.mul_apply,Nat.divisorsAntidiagonal_one,Finset.sum_singleton]
     change (if (1:ℕ)=0 then 0 else (1:ℂ))*(if (1:ℕ)=0 then 0 else (1:ℂ))=1
     simp
    have h11_mul:∀ a b,Nat.Coprime a b →
     LSeries.convolution (1:ℕ → ℂ) 1 (a*b) =
     LSeries.convolution (1:ℕ → ℂ) 1 a*LSeries.convolution (1:ℕ → ℂ) 1 b:=
     fun _ _ h=>conv_mul_coprime rfl rfl (fun _ _ _=>by simp) (fun _ _ _=>by simp) h
    have h11_pp (j:ℕ):LSeries.convolution (1:ℕ → ℂ) 1 (p^j)=(j+1:ℂ):=by
     unfold LSeries.convolution
     rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y =>
      (toArithmeticFunction (1:ℕ → ℂ)) x*(toArithmeticFunction (1:ℕ → ℂ)) y),
      Nat.divisors_prime_pow hp,Finset.sum_map]
     simp only [Function.Embedding.coeFn_mk]
     have hterm (i:ℕ) (hi:i∈Finset.range (j+1)) :
      (toArithmeticFunction (1:ℕ → ℂ)) (p^i)*(toArithmeticFunction (1:ℕ → ℂ)) (p^j/p^i)=1:=by
      have hi':=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.pow_div hi' hp.pos]
      change (if p^i=0 then 0 else (1:ℂ))*(if p^(j-i)=0 then 0 else (1:ℂ))=1
      rw [if_neg (pow_ne_zero _ hp.ne_zero),if_neg (pow_ne_zero _ hp.ne_zero),one_mul]
     rw [Finset.sum_congr rfl hterm,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
     push_cast;rfl
    have hpp:(d3 (p^k):ℂ)=LSeries.convolution (1:ℕ → ℂ) (LSeries.convolution 1 1) (p^k):=by
     have hd3_pp:(d3 (p^k):ℂ)=(((k+1)*(k+2)/2:ℕ):ℂ):=by
      unfold d3;rw [hp.factorization_pow]
      rw [Finsupp.prod_single_index (by decide)]
     rw [hd3_pp]
     change _=(toArithmeticFunction (1:ℕ → ℂ) *
      toArithmeticFunction (LSeries.convolution (1:ℕ → ℂ) 1)) (p^k)
     rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y =>
      (toArithmeticFunction (1:ℕ → ℂ)) x*(toArithmeticFunction (LSeries.convolution (1:ℕ → ℂ) 1)) y),
      Nat.divisors_prime_pow hp,Finset.sum_map]
     simp only [Function.Embedding.coeFn_mk]
     have hterm (i:ℕ) (hi:i∈Finset.range (k+1)) :
      (toArithmeticFunction (1:ℕ → ℂ)) (p^i) *
       (toArithmeticFunction (LSeries.convolution (1:ℕ → ℂ) 1)) (p^k/p^i) =
       ((k-i+1:ℕ):ℂ):=by
      have hi':=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.pow_div hi' hp.pos]
      change (if p^i=0 then 0 else (1:ℂ)) *
       (if p^(k-i)=0 then 0 else LSeries.convolution (1:ℕ → ℂ) 1 (p^(k-i)))=_
      rw [if_neg (pow_ne_zero _ hp.ne_zero),if_neg (pow_ne_zero _ hp.ne_zero),one_mul,h11_pp]
      push_cast;rfl
     rw [Finset.sum_congr rfl hterm]
     have hrefl:∑ i∈Finset.range (k+1),((k-i+1:ℕ):ℂ) =
      ∑ j∈Finset.range (k+1),((j+1:ℕ):ℂ):=
      Finset.sum_range_reflect (fun j=>((j+1:ℕ):ℂ)) (k+1)
     rw [hrefl]
     have hsum_nat:∑ j∈Finset.range (k+1),(j+1)=(k+1)*(k+2)/2:=by
      induction k with
      | zero=>simp
      | succ k ihk =>
       rw [Finset.sum_range_succ,ihk]
       have h1':=Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k+1)))
       have h2':=Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k+2)))
       rw [show k+1+1=k+2 by omega] at h1' ⊢
       rw [show k+2+1=k+3 by omega] at h2' ⊢
       apply Nat.eq_of_mul_eq_mul_left (by norm_num:0 < 2)
       linarith
     exact_mod_cast hsum_nat.symm
    by_cases hm1:m=1
    · have heq:n=p^k:=by rw [← hmul,hm1,mul_one]
      rw [heq];exact hpp
    · have hm_pos:0 < m:=Nat.pos_of_ne_zero fun h0=>hn0 (by rw [← hmul,h0,mul_zero])
      have hm_lt:m < n:=by
       rw [← hmul];exact lt_mul_of_one_lt_left hm_pos (one_lt_pow₀ hp.one_lt (by omega))
      rw [← hmul,hd3_mul _ _ hcop (pow_ne_zero _ hp.ne_zero) hm_pos.ne',hpp,
       conv_mul_coprime rfl h11_1 (fun _ _ _=>by simp) h11_mul hcop,ih m hm_lt hm_pos.ne']
lemma norm_cKInv_le_d3 (n:ℕ):‖cKInv n‖ ≤ (d3 n:ℝ):=by
 by_cases hn0:n=0
 · subst hn0;simp [cKInv,d3]
 unfold cKInv d3
 rw [if_neg hn0,Finsupp.prod,Finsupp.prod,norm_prod,Nat.cast_prod]
 exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun p _=>norm_cKInvPP_le p _)
def Phi (s:ℂ):ℂ:=riemannZeta s*Lchi s
def G (s:ℂ):ℂ:=Function.update (fun w=>H w/Phi w) 1 0 s
lemma zeta_real_le {σ : ℝ} (hσ : 1 < σ) :
 ∑' n:ℕ,(if n=0 then (0:ℝ) else 1/(n:ℝ) ^ σ) ≤ 1+1/(σ - 1):=by
 have hsum:Summable (fun n:ℕ => if n=0 then (0:ℝ) else 1/(n:ℝ) ^ σ):=
  (Real.summable_one_div_nat_rpow.mpr hσ).congr fun n=>by
   by_cases hn:n=0
   · subst hn;simp [Real.zero_rpow (by linarith : σ≠0)]
   · simp [hn]
 refine hsum.tsum_le_of_sum_range_le fun N => ?_
 by_cases hN:N ≤ 1
 · interval_cases N <;> simp <;> positivity
 · have hsplit:∑ n∈Finset.range N,(if n=0 then (0:ℝ) else 1/(n:ℝ) ^ σ) =
    1 + ∑ n∈Finset.Ico 2 N,1/(n:ℝ) ^ σ:=by
    have:Finset.range N=insert 0 (insert 1 (Finset.Ico 2 N)):=by
     ext x;simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Ico];omega
    rw [this,Finset.sum_insert (by simp),Finset.sum_insert (by simp)]
    simp only [if_true,one_ne_zero,if_false,Nat.cast_one,Real.one_rpow,div_one,zero_add]
    congr 1
    refine Finset.sum_congr rfl fun n hn=>by
     rw [if_neg (by have:=(Finset.mem_Ico.mp hn).1;omega)]
   rw [hsplit]
   have hstep (k:ℕ) (hk:2 ≤ k) :
    1/(k:ℝ) ^ σ ≤ ((k-1:ℕ):ℝ)^(1 - σ)/(σ - 1)-(k:ℝ)^(1 - σ)/(σ - 1):=by
    have hk1_pos:(0:ℝ) < (k-1:ℕ):=by exact_mod_cast (by omega:0 < k-1)
    have hk_pos:(0:ℝ) < k:=by exact_mod_cast (by omega:0 < k)
    have hderiv (t:ℝ) (ht:t∈Set.uIcc ((k-1:ℕ):ℝ) (k:ℝ)) :
     HasDerivAt (fun x:ℝ => -x^(1 - σ)/(σ - 1)) (t^(-σ)) t:=by
     rw [Set.uIcc_of_le (by exact_mod_cast (by omega:k-1 ≤ k))] at ht
     have htp:0 < t:=lt_of_lt_of_le hk1_pos ht.1
     have h1:=((hasDerivAt_id t).rpow_const (p:=1 - σ) (Or.inl htp.ne')).neg.div_const (σ - 1)
     refine h1.congr_deriv ?_
     have hsub:1 - σ - 1=-σ:=by ring
     rw [hsub];dsimp [id];field_simp [show σ - 1≠0 by linarith];ring
    have hcont:ContinuousOn (fun t:ℝ => t^(-σ)) (Set.uIcc ((k-1:ℕ):ℝ) (k:ℝ)):=by
     rw [Set.uIcc_of_le (by exact_mod_cast (by omega:k-1 ≤ k))]
     exact ContinuousOn.rpow_const continuousOn_id fun t ht=>Or.inl (lt_of_lt_of_le hk1_pos ht.1).ne'
    have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have hle_int:∫ _t in ((k-1:ℕ):ℝ)..(k:ℝ),(1/(k:ℝ) ^ σ : ℝ) ≤
     ∫ t in ((k-1:ℕ):ℝ)..(k:ℝ),t^(-σ):=by
     refine intervalIntegral.integral_mono_on (by exact_mod_cast (by omega:k-1 ≤ k))
      intervalIntegrable_const hcont.intervalIntegrable fun t ht => ?_
     have htp:0 < t:=lt_of_lt_of_le hk1_pos ht.1
     rw [one_div,← Real.rpow_neg hk_pos.le]
     exact Real.rpow_le_rpow_of_nonpos htp ht.2 (by linarith)
    have hlen:(k:ℝ)-((k-1:ℕ):ℝ)=1:=by
     rw [Nat.cast_sub (by omega:1 ≤ k)];simp
    simp only [intervalIntegral.integral_const,hlen,smul_eq_mul,one_mul] at hle_int
    have hsub_eq:-((k:ℝ)^(1 - σ))/(σ - 1) - -(((k-1:ℕ):ℝ)^(1 - σ))/(σ - 1) =
     ((k-1:ℕ):ℝ)^(1 - σ)/(σ - 1)-(k:ℝ)^(1 - σ)/(σ - 1):=by ring
    linarith [hftc,hsub_eq]
   have htele (M:ℕ) (hM:2 ≤ M) :
    ∑ n∈Finset.Ico 2 M,1/(n:ℝ) ^ σ ≤ 1/(σ - 1)-((M-1:ℕ):ℝ)^(1 - σ)/(σ - 1):=by
    induction M,hM using Nat.le_induction with
    | base=>simp [Real.one_rpow]
    | succ k hk ih =>
     rw [Finset.sum_Ico_succ_top hk,Nat.add_sub_cancel]
     linarith [hstep k hk]
   have hnn:0 ≤ ((N-1:ℕ):ℝ)^(1 - σ)/(σ - 1):=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith)
   linarith [htele N (by omega)]
lemma LSeriesSummable_cKInv {s:ℂ} (hs:1 < s.re):LSeriesSummable cKInv s:=by
 have h1:LSeriesSummable (1:ℕ → ℂ) s:=LSeriesSummable_one_iff.mpr hs
 have h11:LSeriesSummable (LSeries.convolution (1:ℕ → ℂ) 1) s:=h1.convolution h1
 have h111:LSeriesSummable (LSeries.convolution (1:ℕ → ℂ) (LSeries.convolution 1 1)) s:=
  h1.convolution h11
 refine Summable.of_norm_bounded h111.norm fun n => ?_
 by_cases hn:n=0
 · simp [hn,LSeries.term_zero]
 · simp only [LSeries.term_of_ne_zero hn,norm_div]
   refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
   rw [← d3_eq_conv_ones hn,Complex.norm_natCast]
   exact norm_cKInv_le_d3 n
lemma LSeriesSummable_cK {s:ℂ} (hs:1 < s.re):LSeriesSummable cK s:=by
 have h1:LSeriesSummable (1:ℕ → ℂ) s:=LSeriesSummable_one_iff.mpr hs
 have ha:LSeriesSummable aEis s:=LSeriesSummable_aEis hs
 have hconv:LSeriesSummable (LSeries.convolution (1:ℕ → ℂ) aEis) s:=h1.convolution ha
 refine hconv.congr fun n => ?_
 by_cases hn:n=0
 · simp [hn,LSeries.term_zero]
 · simp only [LSeries.term_of_ne_zero hn]
   congr 1
   unfold LSeries.convolution
   rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y =>
    (toArithmeticFunction (1:ℕ → ℂ)) x*(toArithmeticFunction aEis) y)]
   unfold cK
   rw [← Nat.sum_div_divisors n aEis]
   refine Finset.sum_congr rfl fun d hd => ?_
   obtain ⟨hdvd,_⟩:=Nat.mem_divisors.mp hd
   have hd0:d≠0:=(Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn)).ne'
   have hq0:n/d≠0:=(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)
    (Nat.pos_of_ne_zero hd0)).ne'
   change (if d=0 then 0 else (1:ℂ))*(if n/d=0 then 0 else aEis (n/d))=aEis (n/d)
   simp [hd0,hq0]
lemma LSeries_cK_eq_Phi {s:ℂ} (hs:1 < s.re):LSeries cK s=Phi s:=by
 have hcK_eq:∀ n:ℕ,cK n=LSeries.convolution (1:ℕ → ℂ) aEis n:=fun n=>by
  by_cases hn:n=0
  · simp [hn,cK_zero,LSeries.convolution]
  · unfold LSeries.convolution cK
    rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y =>
     (toArithmeticFunction (1:ℕ → ℂ)) x*(toArithmeticFunction aEis) y),
     ← Nat.sum_div_divisors n aEis]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hdvd,_⟩:=Nat.mem_divisors.mp hd
    have hd0:d≠0:=(Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn)).ne'
    have hq0:n/d≠0:=(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)
     (Nat.pos_of_ne_zero hd0)).ne'
    change aEis (n/d)=(if d=0 then 0 else (1:ℂ))*(if n/d=0 then 0 else aEis (n/d))
    simp [hd0,hq0]
 have hconv_eq:LSeries cK s=LSeries (LSeries.convolution (1:ℕ → ℂ) aEis) s:=by
  unfold LSeries;refine tsum_congr fun n => ?_
  by_cases hn:n=0;· simp [hn,LSeries.term_zero]
  · simp only [LSeries.term_of_ne_zero hn,hcK_eq n]
 rw [hconv_eq,LSeries_convolution' (LSeriesSummable_one_iff.mpr hs) (LSeriesSummable_aEis hs),
  LSeries_one_eq_riemannZeta hs,← Lchi_eq_LSeries hs]
 rfl
theorem inv_Phi_bound {s:ℂ} (hs:1 < s.re) (hs3:s.re ≤ 3) :
 Phi s≠0∧‖1/Phi s‖ ≤ 27/(s.re-1)^3:=by
 have hprod:LSeries cK s*LSeries cKInv s=1:=by
  rw [← LSeries_convolution' (LSeriesSummable_cK hs) (LSeriesSummable_cKInv hs)]
  have heq:(fun n:ℕ => LSeries.term (LSeries.convolution cK cKInv) s n) =
   fun n:ℕ => if n=1 then (1:ℂ) else 0:=by
   ext n
   by_cases hn0:n=0;· simp [hn0,LSeries.term_zero]
   by_cases hn1:n=1;· subst hn1;simp [LSeries.term_of_ne_zero,cK_conv_cKInv_eq]
   simp [LSeries.term_of_ne_zero hn0,cK_conv_cKInv_eq,hn1]
  unfold LSeries;rw [heq,tsum_eq_single 1] <;> simp
 rw [LSeries_cK_eq_Phi hs] at hprod
 have hne:Phi s≠0:=left_ne_zero_of_mul (by rw [hprod];exact one_ne_zero)
 have hinv_eq:1/Phi s=LSeries cKInv s:=by
  field_simp [hne];exact hprod.symm
 refine ⟨hne,?_⟩
 rw [hinv_eq]
 have hsum_d3:‖LSeries cKInv s‖ ≤ ∑' n:ℕ,(d3 n:ℝ)/(n:ℝ)^s.re:=by
  have hs_real:Summable (fun n:ℕ => (d3 n:ℝ)/(n:ℝ)^s.re):=by
   have h1:LSeriesSummable (1:ℕ → ℂ) (s.re:ℂ):=LSeriesSummable_one_iff.mpr (by simpa using hs)
   have h111:=(h1.convolution (h1.convolution h1)).norm
   refine h111.congr fun n => ?_
   by_cases hn:n=0
   · subst hn;simp [d3,LSeries.term_zero,Real.zero_rpow (by linarith:s.re≠0)]
   · simp only [LSeries.term_of_ne_zero hn,norm_div,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.ofReal_re,← d3_eq_conv_ones hn,Complex.norm_natCast]
  refine (norm_tsum_le_tsum_norm (LSeriesSummable_cKInv hs).norm).trans
   ((LSeriesSummable_cKInv hs).norm.tsum_le_tsum (fun n => ?_) hs_real)
  by_cases hn:n=0
  · subst hn;simp [LSeries.term_zero,d3,Real.zero_rpow (by linarith:s.re≠0)]
  · simp only [LSeries.term_of_ne_zero hn,norm_div,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    exact div_le_div_of_nonneg_right (norm_cKInv_le_d3 n) (by positivity)
 have hd3_eq_cube:∑' n:ℕ,(d3 n:ℝ)/(n:ℝ)^s.re =
  (∑' n:ℕ,if n=0 then (0:ℝ) else 1/(n:ℝ)^s.re)^3:=by
  have h1:LSeriesSummable (1:ℕ → ℂ) (s.re:ℂ):=LSeriesSummable_one_iff.mpr (by simpa using hs)
  have hC:LSeries (fun n=>(d3 n:ℂ)) (s.re:ℂ)=(LSeries (1:ℕ → ℂ) (s.re:ℂ))^3:=by
   have hcongr:LSeries (fun n=>(d3 n:ℂ)) (s.re:ℂ) =
    LSeries (LSeries.convolution (1:ℕ → ℂ) (LSeries.convolution 1 1)) (s.re:ℂ):=by
    unfold LSeries;refine tsum_congr fun n => ?_
    by_cases hn:n=0;· simp [hn,LSeries.term_zero]
    · simp only [LSeries.term_of_ne_zero hn,d3_eq_conv_ones hn]
   rw [hcongr,LSeries_convolution' h1 (h1.convolution h1),LSeries_convolution' h1 h1];ring
  have hre:=congr_arg Complex.re hC
  have hlhs_re:(LSeries (fun n=>(d3 n:ℂ)) (s.re:ℂ)).re =
   ∑' n:ℕ,(d3 n:ℝ)/(n:ℝ)^s.re:=by
   have hsC:LSeriesSummable (fun n=>(d3 n:ℂ)) (s.re:ℂ):=
    (h1.convolution (h1.convolution h1)).congr fun n=>by
     by_cases hn:n=0;· simp [hn,LSeries.term_zero]
     · simp [LSeries.term_of_ne_zero hn,d3_eq_conv_ones hn]
   unfold LSeries;rw [Complex.re_tsum hsC]
   refine tsum_congr fun n => ?_
   by_cases hn:n=0
   · subst hn;simp [LSeries.term_zero,Real.zero_rpow (by linarith:s.re≠0)]
   · rw [LSeries.term_of_ne_zero hn,← Complex.ofReal_natCast (d3 n),
      ← Complex.ofReal_natCast n,← Complex.ofReal_cpow (Nat.cast_nonneg n),
      ← Complex.ofReal_div,Complex.ofReal_re]
  have hrhs_eq:LSeries (1:ℕ → ℂ) (s.re:ℂ) =
   ((∑' n:ℕ,if n=0 then (0:ℝ) else 1/(n:ℝ)^s.re:ℝ):ℂ):=by
   have hreal:Summable (fun n:ℕ => if n=0 then (0:ℝ) else 1/(n:ℝ)^s.re):=
    (Real.summable_one_div_nat_rpow.mpr hs).congr fun n=>by
     by_cases hn:n=0;· subst hn;simp [Real.zero_rpow (by linarith:s.re≠0)]
     · simp [hn]
   rw [Complex.ofReal_tsum]
   unfold LSeries
   refine tsum_congr fun n => ?_
   by_cases hn:n=0
   · simp [hn,LSeries.term_zero]
   · simp only [LSeries.term_of_ne_zero hn,Pi.one_apply,if_neg hn]
     rw [← Complex.ofReal_natCast n,← Complex.ofReal_cpow (Nat.cast_nonneg n),
      ← Complex.ofReal_one,← Complex.ofReal_div]
  rw [hlhs_re,hrhs_eq,← Complex.ofReal_pow,Complex.ofReal_re] at hre
  exact hre
 have hzeta_bd:∑' n:ℕ,(if n=0 then (0:ℝ) else 1/(n:ℝ)^s.re) ≤ 3/(s.re-1):=by
  have h1:=zeta_real_le hs
  have h2:1+1/(s.re-1) ≤ 3/(s.re-1):=by
   have hpos:0 < s.re-1:=by linarith
   rw [show 1+1/(s.re-1)=s.re/(s.re-1) by field_simp [hpos.ne'];ring]
   exact div_le_div_of_nonneg_right hs3 hpos.le
  linarith
 calc ‖LSeries cKInv s‖
     ≤ ∑' n:ℕ,(d3 n:ℝ)/(n:ℝ)^s.re:=hsum_d3
   _ = (∑' n:ℕ,if n=0 then (0:ℝ) else 1/(n:ℝ)^s.re)^3:=hd3_eq_cube
   _ ≤ (3/(s.re-1))^3:=pow_le_pow_left₀ (tsum_nonneg fun _=>by split_ifs <;> positivity) hzeta_bd 3
   _ = 27/(s.re-1)^3:=by rw [div_pow];norm_num
lemma multK_prime_pow {p:ℕ} (hp:p.Prime) {m:ℕ} (hm:1 ≤ m) :
 multK (p^m) =
  haveI:=Classical.propDecidable
  if p=2∨p=3 then 1
  else if p % 3=2 then if Even m then 3 else 1
  else if isCubeTwo p then 3
  else if 3 ∣ m then 3 else 0:=by
 unfold multK
 have hmf:(p^m).minFac=p:=by
  have hdvd:(p^m).minFac ∣ p:=
   (Nat.minFac_prime (by intro h1;have:=one_lt_pow₀ hp.one_lt (by omega:m≠0);omega)).prime.dvd_of_dvd_pow (Nat.minFac_dvd (p^m))
  exact (Nat.prime_dvd_prime_iff_eq (Nat.minFac_prime (by have:=one_lt_pow₀ hp.one_lt (by omega:m≠0);omega)) hp).mp hdvd
 have hfac:(p^m).factorization p=m:=by rw [hp.factorization_pow];simp
 dsimp only;rw [hmf,hfac]
lemma LambdaK_prime_pow {p:ℕ} (hp:p.Prime) {m:ℕ} (hm:1 ≤ m) :
 LambdaK (p^m)=(multK (p^m):ℝ)*Real.log (p:ℝ):=by
 unfold LambdaK
 have hvm:ArithmeticFunction.vonMangoldt (p^m)=Real.log (p:ℝ):=by
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega:m≠0),
   ArithmeticFunction.vonMangoldt_apply_prime hp]
 rw [hvm]
lemma LambdaK_eq_zero_of_not_isPrimePow {n:ℕ} (hn:¬ IsPrimePow n):LambdaK n=0:=by
 unfold LambdaK
 rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn,mul_zero]
lemma cK_conv_LambdaK_pp {p:ℕ} (hp:p.Prime) (k:ℕ) :
 ∑ j∈Finset.range (k+1),cK (p^j)*(LambdaK (p^(k-j)):ℂ) =
  cK (p^k)*((Real.log ((p^k:ℕ):ℝ):ℝ):ℂ):=by
 by_cases hk:k=0
 · subst hk;simp [LambdaK]
 have hlog:((Real.log ((p^k:ℕ):ℝ):ℝ):ℂ)=(k:ℂ)*((Real.log (p:ℝ):ℝ):ℂ):=by
  rw [Nat.cast_pow,Real.log_pow];push_cast;rfl
 rw [hlog]
 have hterm (j:ℕ) (hj:j∈Finset.range (k+1)) :
  cK (p^j)*(LambdaK (p^(k-j)):ℂ) =
  (if j=k then 0 else cK (p^j)*(multK (p^(k-j)):ℂ))*((Real.log (p:ℝ):ℝ):ℂ):=by
  have hjle:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hjk:j=k
  · subst hjk;simp [LambdaK]
  · rw [if_neg hjk,LambdaK_prime_pow hp (by omega)];push_cast;ring
 rw [Finset.sum_congr rfl hterm,← Finset.sum_mul,
  show ∑ j∈Finset.range (k+1),(if j=k then (0:ℂ) else cK (p^j)*(multK (p^(k-j)):ℂ)) =
   ∑ j∈Finset.range k,cK (p^j)*(multK (p^(k-j)):ℂ) by
    rw [Finset.sum_range_succ,if_pos rfl,add_zero]
    refine Finset.sum_congr rfl fun j hj=>if_neg (by have:=Finset.mem_range.mp hj;omega)]
 suffices hsum:∑ j∈Finset.range k,cK (p^j)*(multK (p^(k-j)):ℂ) =
  cK (p^k)*(k:ℂ) by rw [hsum];ring
 have hrefl:∑ j∈Finset.range k,cK (p^j)*(multK (p^(k-j)):ℂ) =
  ∑ m∈Finset.range k,cK (p^(k-1-m))*(multK (p^(m+1)):ℂ):=by
  have:=Finset.sum_range_reflect (fun m=>cK (p^(k-1-m))*(multK (p^(m+1)):ℂ)) k
  refine (Finset.sum_congr rfl fun j hj => ?_).trans this
  have hlt:=Finset.mem_range.mp hj
  have h1':j=k-1-(k-1-j):=by omega
  have h2':k-j=(k-1-j)+1:=by omega
  rw [← h1',← h2']
 by_cases h2:p=2
 · subst h2
   have h1:∀ j∈Finset.range k,cK (2^j)*(multK (2^(k-j)):ℂ)=1:=fun j hj=>by
    have hlt:=Finset.mem_range.mp hj
    rw [cK_two_pow,multK_prime_pow Nat.prime_two (by omega)];simp
   rw [Finset.sum_congr rfl h1,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,cK_two_pow,one_mul]
 by_cases h3:p=3
 · subst h3
   have h1:∀ j∈Finset.range k,cK (3^j)*(multK (3^(k-j)):ℂ)=1:=fun j hj=>by
    have hlt:=Finset.mem_range.mp hj
    rw [cK_three_pow,multK_prime_pow (by decide) (by omega)];simp
   rw [Finset.sum_congr rfl h1,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,cK_three_pow,one_mul]
 have hmod:p % 3=1∨p % 3=2:=by
  have:p % 3≠0:=fun h0=>h3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp
   (Nat.dvd_of_mod_eq_zero h0)).symm
  omega
 rcases hmod with h1 | h2m
 · by_cases hc:isCubeTwo p
   ·
    have hterm':∀ j∈Finset.range k,
     cK (p^j)*(multK (p^(k-j)):ℂ)=3*(((j+1)*(j+2)/2:ℕ):ℂ):=fun j hj=>by
     have hlt:=Finset.mem_range.mp hj
     rw [cK_mod3_eq1_cube_pow hp h1 hc j,multK_prime_pow hp (by omega)]
     simp [h2,h3,show p % 3≠2 by omega,hc,mul_comm]
    rw [Finset.sum_congr rfl hterm',cK_mod3_eq1_cube_pow hp h1 hc k]
    have hnat:∀ n:ℕ,3 * ∑ j∈Finset.range n,(j+1)*(j+2)/2 =
     n*((n+1)*(n+2)/2):=by
     intro n;induction n with
     | zero=>simp
     | succ n ihn =>
      rw [Finset.sum_range_succ,mul_add,ihn]
      have h1':=Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (n+1)))
      have h2':=Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (n+2)))
      rw [show n+1+1=n+2 by omega] at h1' ⊢
      rw [show n+2+1=n+3 by omega] at h2' ⊢
      apply Nat.eq_of_mul_eq_mul_left (by norm_num:0 < 2)
      nlinarith
    have hC:=congr_arg (Nat.cast (R:=ℂ)) (hnat k)
    rw [← Finset.mul_sum];push_cast at hC ⊢;linear_combination hC
   ·
    have hterm':∀ j∈Finset.range k,
     cK (p^j)*(multK (p^(k-j)):ℂ) =
     if j % 3=0∧3 ∣ (k-j) then 3 else 0:=fun j hj=>by
     have hlt:=Finset.mem_range.mp hj
     rw [cK_mod3_eq1_nocube_pow hp h1 hc j,multK_prime_pow hp (by omega)]
     simp only [h2,h3,show p % 3≠2 by omega,hc,or_self,if_false]
     split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hterm',cK_mod3_eq1_nocube_pow hp h1 hc k]
    by_cases hk3:k % 3=0
    · rw [if_pos hk3,one_mul]
      have hnat:∀ q:ℕ,∑ j∈Finset.range (3*q),(if j % 3=0 then (3:ℕ) else 0)=3*q:=by
       intro q;induction q with
       | zero=>simp
       | succ q ihq =>
        rw [show 3*(q+1)=3*q+1+1+1 by omega,
         Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,ihq]
        simp [show (3*q) % 3=0 by omega,show (3*q+1) % 3≠0 by omega,
         show (3*q+2) % 3≠0 by omega]
      have hk_eq:k=3*(k/3):=by omega
      have hcond:∀ j∈Finset.range k,
       (if j % 3=0∧3 ∣ (k-j) then (3:ℂ) else 0) =
       (if j % 3=0 then (3:ℂ) else 0):=fun j hj=>by
       have hlt:=Finset.mem_range.mp hj
       by_cases hj3:j % 3=0 <;> simp [hj3,show 3 ∣ (k-j)↔j % 3=0 by omega]
      rw [Finset.sum_congr rfl hcond]
      have hC:=congr_arg (Nat.cast (R:=ℂ)) (hnat (k/3))
      rw [← hk_eq] at hC;exact_mod_cast hC
    · rw [if_neg hk3,zero_mul]
      exact Finset.sum_eq_zero fun j hj=>by
       have hlt:=Finset.mem_range.mp hj
       rw [if_neg (by rintro ⟨h1',h2'⟩;omega)]
 ·
  have hterm':∀ j∈Finset.range k,
   cK (p^j)*(multK (p^(k-j)):ℂ) =
   (((j/2+1)*(if Even (k-j) then 3 else 1):ℕ):ℂ):=fun j hj=>by
   have hlt:=Finset.mem_range.mp hj
   rw [cK_mod3_eq2_pow hp h2m h2 j,multK_prime_pow hp (by omega)]
   simp only [h2,h3,h2m,or_self,if_false,if_true]
   split_ifs <;> push_cast <;> rfl
  rw [Finset.sum_congr rfl hterm',cK_mod3_eq2_pow hp h2m h2 k]
  have hnat:∀ n:ℕ,∑ j∈Finset.range n,(j/2+1)*(if Even (n-j) then 3 else 1) =
   (n/2+1)*n:=by
   intro n;induction n using Nat.strong_induction_on with
   | _ n ihn =>
    match n with
    | 0=>simp
    | 1=>simp [Finset.sum_range_succ]
    | m+2 =>
     have hsplit:∑ j∈Finset.range (m+2),(j/2+1)*(if Even (m+2-j) then 3 else 1) =
      ∑ j∈Finset.range m,(j/2+1)*(if Even (m-j) then 3 else 1) +
      (m/2+1)*3+((m+1)/2+1)*1:=by
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      have hev_eq:∀ j∈Finset.range m,
       Even (m+2-j)↔Even (m-j):=fun j hj=>by
       have hlt:=Finset.mem_range.mp hj
       rw [show m+2-j=(m-j)+2 by omega]
       exact ⟨fun ⟨r,hr⟩=>⟨r-1,by omega⟩,fun ⟨r,hr⟩=>⟨r+1,by omega⟩⟩
      have hcongr:∑ j∈Finset.range m,(j/2+1)*(if Even (m+2-j) then 3 else 1) =
       ∑ j∈Finset.range m,(j/2+1)*(if Even (m-j) then 3 else 1):=
       Finset.sum_congr rfl fun j hj=>by simp [hev_eq j hj]
      rw [hcongr]
      simp [show m+2-m=2 by omega,show m+2-(m+1)=1 by omega]
     rw [hsplit,ihn m (by omega)]
     have hm_par:m % 2=0∨m % 2=1:=by omega
     rcases hm_par with h0 | h1'
     · obtain ⟨q,hq⟩:∃ q,m=2*q:=⟨m/2,by omega⟩
       subst hq
       have:(2*q)/2=q:=by omega
       have:(2*q+1)/2=q:=by omega
       have:(2*q+2)/2=q+1:=by omega
       simp only [‹(2*q)/2=q›,‹(2*q+1)/2=q›,‹(2*q+2)/2=q+1›];ring
     · obtain ⟨q,hq⟩:∃ q,m=2*q+1:=⟨m/2,by omega⟩
       subst hq
       have:(2*q+1)/2=q:=by omega
       have:(2*q+1+1)/2=q+1:=by omega
       have:(2*q+1+2)/2=q+1:=by omega
       simp only [‹(2*q+1)/2=q›,‹(2*q+1+1)/2=q+1›,‹(2*q+1+2)/2=q+1›];ring
  exact_mod_cast hnat k
lemma cK_conv_LambdaK_eq (n:ℕ) :
 LSeries.convolution cK (fun k=>(LambdaK k:ℂ)) n =
  cK n*((Real.log (n:ℝ):ℝ):ℂ):=by
 by_cases hn0:n=0
 · subst hn0;simp [cK_zero,LSeries.convolution]
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  by_cases h1:n=1
  · subst h1;unfold LSeries.convolution
    rw [ArithmeticFunction.mul_apply,Nat.divisorsAntidiagonal_one,Finset.sum_singleton]
    change (if (1:ℕ)=0 then 0 else cK 1)*(if (1:ℕ)=0 then 0 else (LambdaK 1:ℂ))=_
    simp [LambdaK]
  · let p:=n.minFac
    have hp:p.Prime:=Nat.minFac_prime h1
    let k:=n.factorization p
    have hk:1 ≤ k:=(hp.dvd_iff_one_le_factorization hn0).mp (Nat.minFac_dvd n)
    let m:=n/p^k
    have hmul:p^k*m=n:=Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
    have hcop:Nat.Coprime (p^k) m:=
     (Nat.coprime_pow_left_iff (by omega) p m).mpr
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hn0))
    have hm_pos:0 < m:=Nat.pos_of_ne_zero fun h0=>hn0 (by rw [← hmul,h0,mul_zero])
    have hpp:LSeries.convolution cK (fun j=>(LambdaK j:ℂ)) (p^k) =
     cK (p^k)*((Real.log ((p^k:ℕ):ℝ):ℝ):ℂ):=by
     unfold LSeries.convolution
     rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y =>
      (toArithmeticFunction cK) x*(toArithmeticFunction (fun j=>(LambdaK j:ℂ))) y),
      Nat.divisors_prime_pow hp,Finset.sum_map]
     simp only [Function.Embedding.coeFn_mk]
     have hsum:∑ j∈Finset.range (k+1),
      (toArithmeticFunction cK) (p^j)*(toArithmeticFunction (fun r=>(LambdaK r:ℂ))) (p^k/p^j) =
      ∑ j∈Finset.range (k+1),cK (p^j)*(LambdaK (p^(k-j)):ℂ):=by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.pow_div hjle hp.pos]
      change (if p^j=0 then 0 else cK (p^j)) *
       (if p^(k-j)=0 then 0 else (LambdaK (p^(k-j)):ℂ))=_
      simp [hp.ne_zero]
     rw [hsum,cK_conv_LambdaK_pp hp k]
    by_cases hm1:m=1
    · have heq:n=p^k:=by rw [← hmul,hm1,mul_one]
      rw [heq];exact hpp
    · have hm_lt:m < n:=by
       rw [← hmul];exact lt_mul_of_one_lt_left hm_pos (one_lt_pow₀ hp.one_lt (by omega))
      have hsplit_conv :
       LSeries.convolution cK (fun j=>(LambdaK j:ℂ)) (p^k*m) =
       LSeries.convolution cK (fun j=>(LambdaK j:ℂ)) (p^k)*cK m +
       cK (p^k)*LSeries.convolution cK (fun j=>(LambdaK j:ℂ)) m:=by
       have hconv_eq (r:ℕ):LSeries.convolution cK (fun j=>(LambdaK j:ℂ)) r =
        ∑ d∈r.divisors,cK (r/d)*(LambdaK d:ℂ):=by
        unfold LSeries.convolution
        rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y =>
         (toArithmeticFunction cK) x*(toArithmeticFunction (fun j=>(LambdaK j:ℂ))) y),
         ← Nat.sum_div_divisors r (fun d=>cK (r/d)*(LambdaK d:ℂ))]
        refine Finset.sum_congr rfl fun d hd => ?_
        obtain ⟨hdvd,hr0⟩:=Nat.mem_divisors.mp hd
        have hd0:d≠0:=(Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hr0)).ne'
        have hq0:r/d≠0:=(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hdvd)
         (Nat.pos_of_ne_zero hd0)).ne'
        change (if d=0 then 0 else cK d)*(if r/d=0 then 0 else (LambdaK (r/d):ℂ))=_
        have hqq:r/(r/d)=d:=Nat.div_div_self hdvd hr0
        simp [hd0,hq0,hqq]
       rw [hconv_eq (p^k*m),hconv_eq (p^k),hconv_eq m]
       have hfilt_eq (r:ℕ) (f:ℕ → ℂ) :
        ∑ d∈r.divisors,f d*(LambdaK d:ℂ) =
        ∑ d∈r.divisors.filter IsPrimePow,f d*(LambdaK d:ℂ):=by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
        have hnp:¬ IsPrimePow d:=fun hp=>hnot (Finset.mem_filter.mpr ⟨hd,hp⟩)
        rw [LambdaK_eq_zero_of_not_isPrimePow hnp];simp [Complex.ofReal_zero]
       rw [hfilt_eq (p^k*m) (fun d=>cK (p^k*m/d)),
        hfilt_eq (p^k) (fun d=>cK (p^k/d)),
        hfilt_eq m (fun d=>cK (m/d)),
        Finset.sum_mul,Finset.mul_sum]
       let S1:=(p^k).divisors.filter IsPrimePow
       let S2:=m.divisors.filter IsPrimePow
       have hdisj:Disjoint S1 S2:=by
        rw [Finset.disjoint_left];intro d hd1 hd2
        obtain ⟨h1d,hppd⟩:=Finset.mem_filter.mp hd1
        obtain ⟨h2d,_⟩:=Finset.mem_filter.mp hd2
        obtain ⟨q,e,hq,he,rfl⟩:=(isPrimePow_nat_iff d).mp hppd
        have hq1:q ∣ p^k:=(dvd_pow_self q (by omega:e≠0)).trans (Nat.mem_divisors.mp h1d).1
        have hq2:q ∣ m:=(dvd_pow_self q (by omega:e≠0)).trans (Nat.mem_divisors.mp h2d).1
        exact hq.not_dvd_one (hcop.gcd_eq_one▸Nat.dvd_gcd hq1 hq2)
       have hunion:(p^k*m).divisors.filter IsPrimePow=S1∪S2:=by
        ext d
        simp only [S1,S2,Finset.mem_union,Finset.mem_filter,Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hd,hne⟩,hppd⟩
          obtain ⟨q,e,hq,he,rfl⟩:=(isPrimePow_nat_iff d).mp hppd
          rcases hq.dvd_or_dvd ((dvd_pow_self q (by omega:e≠0)).trans hd) with hqp | hqm
          · have hcop_m:Nat.Coprime (q^e) m:=
             (Nat.coprime_pow_left_iff (by omega) q m).mpr
              (hq.coprime_iff_not_dvd.mpr fun hqm' =>
               hq.not_dvd_one (hcop.gcd_eq_one▸Nat.dvd_gcd
                (by have hqp':=hq.prime.dvd_of_dvd_pow hqp;have heq:=(Nat.prime_dvd_prime_iff_eq hq hp).mp hqp';exact heq▸dvd_pow_self p (by omega:k≠0)) hqm'))
            exact Or.inl ⟨⟨hcop_m.dvd_of_dvd_mul_right hd,pow_ne_zero _ hp.ne_zero⟩,hppd⟩
          · have hcop_p:Nat.Coprime (q^e) (p^k):=
             (Nat.coprime_pow_left_iff (by omega) q (p^k)).mpr
              (hq.coprime_iff_not_dvd.mpr fun hqp' =>
               hq.not_dvd_one (hcop.gcd_eq_one▸Nat.dvd_gcd hqp' hqm))
            exact Or.inr ⟨⟨hcop_p.dvd_of_dvd_mul_left hd,hm_pos.ne'⟩,hppd⟩
        · rintro (⟨⟨hd,_⟩,hppd⟩ | ⟨⟨hd,_⟩,hppd⟩)
          · exact ⟨⟨hd.trans (dvd_mul_right _ _),mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm_pos.ne'⟩,hppd⟩
          · exact ⟨⟨hd.trans (dvd_mul_left _ _),mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm_pos.ne'⟩,hppd⟩
       rw [hunion,Finset.sum_union hdisj]
       congr 1
       · refine Finset.sum_congr rfl fun d hd => ?_
         have hd1:=(Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
         have hcop_dm:Nat.Coprime (p^k/d) m:=
          hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd1)
         rw [Nat.mul_div_right_comm hd1 m,cK_mul_coprime hcop_dm];ring
       · refine Finset.sum_congr rfl fun d hd => ?_
         have hd2:=(Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
         have hcop_pd:Nat.Coprime (p^k) (m/d):=
          hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hd2)
         rw [mul_comm (p^k) m,Nat.mul_div_right_comm hd2 (p^k),mul_comm (m/d) (p^k),
          cK_mul_coprime hcop_pd];ring
      rw [← hmul,hsplit_conv,hpp,ih m hm_lt hm_pos.ne',cK_mul_coprime hcop,
       Nat.cast_mul,Real.log_mul (by exact_mod_cast (pow_ne_zero k hp.ne_zero)) (by exact_mod_cast hm_pos.ne')]
      push_cast;ring
lemma poly_sq_le_mul_pow {ρ : ℝ} (hρ : 1 < ρ) (c:ℝ) (hc:0 ≤ c) :
 ∃ C:ℝ,1 ≤ C∧∀ m:ℕ,((m:ℝ)+c)^2 ≤ C * ρ ^ m:=by
 obtain ⟨M,hM⟩:=exists_nat_gt (3/(ρ - 1)+1)
 let C:ℝ:=max 1 (((M:ℝ)+c)^2)
 refine ⟨C,le_max_left _ _,fun m => ?_⟩
 by_cases hm:m < M
 · calc ((m:ℝ)+c)^2 ≤ ((M:ℝ)+c)^2:=by
         have:(m:ℝ) ≤ M:=Nat.cast_le.mpr hm.le;nlinarith
     _ ≤ C:=le_max_right _ _
     _ ≤ C * ρ ^ m:=le_mul_of_one_le_right (by linarith [le_max_left (1:ℝ) (((M:ℝ)+c)^2)])
           (one_le_pow₀ hρ.le)
 · push Not at hm
   induction m,hm using Nat.le_induction with
   | base =>
    exact (le_max_right _ _).trans (le_mul_of_one_le_right
     (by linarith [le_max_left (1:ℝ) (((M:ℝ)+c)^2)]) (one_le_pow₀ hρ.le))
   | succ m hm ihm =>
    have hpos:0 < ρ - 1:=by linarith
    have hm_r:3/(ρ - 1)+1 ≤ (m:ℝ):=hM.le.trans (Nat.cast_le.mpr hm)
    have hm1:(1:ℝ) ≤ (m:ℝ)+c:=by linarith [div_pos (by norm_num:(0:ℝ) < 3) hpos]
    have h3:3 < (ρ - 1)*((m:ℝ)+c):=by
     have:=(div_lt_iff₀ hpos).mp (by linarith:3/(ρ - 1) < (m:ℝ)+c);linarith
    have hst:((m:ℝ)+c+1)^2 ≤ ρ * ((m:ℝ)+c)^2:=by nlinarith
    calc (((m+1:ℕ):ℝ)+c)^2=((m:ℝ)+c+1)^2:=by push_cast;ring
      _ ≤ ρ * ((m:ℝ)+c)^2:=hst
      _ ≤ ρ * (C * ρ ^ m):=mul_le_mul_of_nonneg_left ihm (by linarith)
      _ = C * ρ ^ (m+1):=by rw [pow_succ];ring
private lemma norm_cK_le_d3 (n:ℕ):‖cK n‖ ≤ (d3 n:ℝ):=by
 by_cases hn0:n=0
 · subst hn0;simp [cK_zero,d3]
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  by_cases h1:n=1
  · subst h1;simp [cK_one,d3]
  · let p:=n.minFac
    have hp:p.Prime:=Nat.minFac_prime h1
    let k:=n.factorization p
    have hk:1 ≤ k:=(hp.dvd_iff_one_le_factorization hn0).mp (Nat.minFac_dvd n)
    let m:=n/p^k
    have hmul:p^k*m=n:=Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
    have hcop:Nat.Coprime (p^k) m:=
     (Nat.coprime_pow_left_iff (by omega) p m).mpr
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hn0))
    have hm_pos:0 < m:=Nat.pos_of_ne_zero fun h0=>hn0 (by rw [← hmul,h0,mul_zero])
    have hpp_le:‖cK (p^k)‖ ≤ (d3 (p^k):ℝ):=by
     have hd3_pp:(d3 (p^k):ℝ)=(((k+1)*(k+2)/2:ℕ):ℝ):=by
      unfold d3;rw [hp.factorization_pow]
      rw [Finsupp.prod_single_index (by simp:(0+1)*(0+2)/2=1)]
     rw [hd3_pp]
     have h1le:(1:ℝ) ≤ (((k+1)*(k+2)/2:ℕ):ℝ):=by
      exact_mod_cast (Nat.div_pos (by nlinarith) (by decide):1 ≤ (k+1)*(k+2)/2)
     by_cases h2:p=2;· rw [h2];simpa [cK_two_pow] using h1le
     by_cases h3:p=3;· rw [h3];simpa [cK_three_pow] using h1le
     have hm3:p % 3=1∨p % 3=2:=by
      have:p % 3≠0:=fun h0=>h3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp
       (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
     rcases hm3 with hm1 | hm2
     · by_cases hc:isCubeTwo p
       · rw [cK_mod3_eq1_cube_pow hp hm1 hc k,Complex.norm_natCast]
       · rw [cK_mod3_eq1_nocube_pow hp hm1 hc k];split_ifs <;> simp [h1le]
     · rw [cK_mod3_eq2_pow hp hm2 h2 k,Complex.norm_natCast]
       have hle_nat:k/2+1 ≤ (k+1)*(k+2)/2:=by
        have h1':=Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k+1)))
        rw [show k+1+1=k+2 by omega] at h1'
        have h2':2*(k/2) ≤ k:=Nat.mul_div_le k 2
        apply Nat.le_of_mul_le_mul_left _ (by norm_num:0 < 2);nlinarith
       exact_mod_cast hle_nat
    by_cases hm1:m=1
    · rw [← hmul,hm1,mul_one];exact hpp_le
    · have hm_lt:m < n:=by
       rw [← hmul];exact lt_mul_of_one_lt_left hm_pos (one_lt_pow₀ hp.one_lt (by omega))
      have hd3_mul:(d3 (p^k*m):ℝ)=(d3 (p^k):ℝ)*(d3 m:ℝ):=by
       unfold d3;rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm_pos.ne']
       have hdisj:Disjoint (p^k).factorization.support m.factorization.support:=by
        rw [Finset.disjoint_left];intro q hq1 hq2
        have h1':=(Nat.support_factorization (p^k)▸hq1)
        have h2':=(Nat.support_factorization m▸hq2)
        exact (Nat.mem_primeFactors.mp h1').1.not_dvd_one
         (hcop.gcd_eq_one▸Nat.dvd_gcd (Nat.mem_primeFactors.mp h1').2.1 (Nat.mem_primeFactors.mp h2').2.1)
       exact_mod_cast (Finsupp.prod_add_index_of_disjoint hdisj (fun _ r=>(r+1)*(r+2)/2))
      rw [← hmul,cK_mul_coprime hcop,norm_mul,hd3_mul]
      exact mul_le_mul hpp_le (ih m hm_lt hm_pos.ne') (norm_nonneg _) (Nat.cast_nonneg _)
lemma LSeriesSummable_LambdaK {s:ℂ} (hs:1 < s.re) :
 LSeriesSummable (fun n=>(LambdaK n:ℂ)) s:=by
 have hvm:=(ArithmeticFunction.LSeriesSummable_vonMangoldt (show 1 < (s.re:ℂ).re by simpa using hs)).norm
 refine Summable.of_norm_bounded (hvm.mul_left 3) fun n => ?_
 by_cases hn:n=0
 · simp [hn,LSeries.term_zero]
 · simp only [LSeries.term_of_ne_zero hn,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (LambdaK_bounds n).1,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),Complex.ofReal_re]
   rw [← mul_div_assoc]
   exact div_le_div_of_nonneg_right (LambdaK_bounds n).2 (Real.rpow_nonneg (Nat.cast_nonneg n) _)
lemma hasDerivAt_LSeries_cK {s:ℂ} (hs:1 < s.re) :
 HasDerivAt (LSeries cK) (-LSeries (fun n=>cK n*((Real.log (n:ℝ):ℝ):ℂ)) s) s:=by
 let σ₀ : ℝ:=(1+s.re)/2
 have hσ₀ : 1 < σ₀:=by dsimp [σ₀];linarith
 let ε : ℝ:=(s.re-1)/2
 have hε : 0 < ε:=by dsimp [ε];linarith
 let δ : ℝ:=(σ₀ - 1)/2
 have hδ : 0 < δ:=by dsimp [δ];linarith
 have hlog_bd (n:ℕ) (hn:1 ≤ n):Real.log (n:ℝ) ≤ (1 / δ)*(n:ℝ) ^ δ:=by
  have hn_pos:(0:ℝ) < n:=by exact_mod_cast hn
  have h1:=Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos δ)
  rw [Real.log_rpow hn_pos] at h1
  have : δ * Real.log (n:ℝ) ≤ (n:ℝ) ^ δ:=by linarith
  calc Real.log (n:ℝ)=(1 / δ)*(δ * Real.log (n:ℝ)):=by field_simp [hδ.ne']
    _ ≤ (1 / δ)*(n:ℝ) ^ δ:=mul_le_mul_of_nonneg_left this (by positivity)
 have hsum_u:Summable (fun n:ℕ => if n=0 then (0:ℝ) else
  (1 / δ)*((d3 n:ℝ)/(n:ℝ)^(σ₀ - δ))):=by
  have hs1:1 < σ₀ - δ:=by dsimp [δ];linarith
  have h1:LSeriesSummable (1:ℕ → ℂ) ((σ₀ - δ : ℝ):ℂ):=
   LSeriesSummable_one_iff.mpr (by simpa using hs1)
  have h111:=(h1.convolution (h1.convolution h1)).norm.mul_left (1 / δ)
  refine h111.congr fun n => ?_
  by_cases hn:n=0
  · simp [hn,LSeries.term_zero]
  · simp only [if_neg hn,LSeries.term_of_ne_zero hn,norm_div,
     Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
     Complex.ofReal_re,← d3_eq_conv_ones hn,Complex.norm_natCast]
 have h:=hasDerivAt_tsum_of_isPreconnected (𝕜:=ℂ)
  (g:=fun n w=>LSeries.term cK w n)
  (g':=fun n w=>-LSeries.term (fun k=>cK k*((Real.log (k:ℝ):ℝ):ℂ)) w n)
  (u:=fun n=>if n=0 then (0:ℝ) else (1 / δ)*((d3 n:ℝ)/(n:ℝ)^(σ₀ - δ)))
  (t:=Metric.ball s ε)
  hsum_u Metric.isOpen_ball (convex_ball s ε).isPreconnected
  (fun n w _=>by
   by_cases hn:n=0
   · subst hn
     have heq0:(fun z:ℂ => LSeries.term cK z 0)=fun _=>(0:ℂ):=
      funext fun z=>LSeries.term_zero cK z
     rw [heq0,LSeries.term_zero,neg_zero];exact hasDerivAt_const w (0:ℂ)
   · have hnpos:(0:ℝ) < n:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
     have hd:HasDerivAt (fun z:ℂ => (n:ℂ)^(-z))
      (-(n:ℂ)^(-w)*Complex.log (n:ℂ)) w:=by
      have:=(hasDerivAt_id w).neg.const_cpow (c:=(n:ℂ)) (Or.inl (Nat.cast_ne_zero.mpr hn))
      exact this.congr_deriv (by simp [mul_comm])
     refine (hd.const_mul (cK n) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun z=>by
       dsimp only
       rw [LSeries.term_of_ne_zero hn,div_eq_mul_inv,← Complex.cpow_neg])).congr_deriv ?_
     rw [LSeries.term_of_ne_zero hn,div_eq_mul_inv,← Complex.cpow_neg,
      show Complex.log (n:ℂ)=((Real.log (n:ℝ):ℝ):ℂ) by
       rw [← Complex.ofReal_natCast,Complex.ofReal_log hnpos.le]]
     ring)
  (fun n w hw=>by
   by_cases hn:n=0
   · simp [hn,LSeries.term_zero]
   · have hnpos:(0:ℝ) < n:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
     have hw_re : σ₀ ≤ w.re:=by
      have hd:‖w-s‖ < ε:=by simpa [Metric.mem_ball,dist_eq_norm] using hw
      have h1:=(abs_le.mp (Complex.abs_re_le_norm (w-s))).1
      rw [Complex.sub_re] at h1;dsimp [σ₀,ε] at *;linarith
     simp only [if_neg hn,norm_neg,LSeries.term_of_ne_zero hn,norm_div,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn))),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
     calc ‖cK n‖*Real.log (n:ℝ)/(n:ℝ)^w.re
         ≤ (d3 n:ℝ)*((1 / δ)*(n:ℝ) ^ δ)/(n:ℝ) ^ σ₀:=
           div_le_div₀ (by positivity)
             (mul_le_mul (norm_cK_le_d3 n) (hlog_bd n (Nat.pos_of_ne_zero hn))
               (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn))) (Nat.cast_nonneg _))
             (Real.rpow_pos_of_pos hnpos _)
             (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)) hw_re)
       _ = (1 / δ)*((d3 n:ℝ)/(n:ℝ)^(σ₀ - δ)):=by
           rw [Real.rpow_sub hnpos];field_simp [hnpos.ne',(Real.rpow_pos_of_pos hnpos _).ne'])
  (Metric.mem_ball_self hε)
  (LSeriesSummable_cK hs)
  (Metric.mem_ball_self hε)
 rw [tsum_neg] at h
 exact h
theorem neg_logDeriv_Phi_eq_LSeries_LambdaK {s:ℂ} (hs:1 < s.re) :
 Phi s≠0∧-(deriv Phi s/Phi s)=LSeries (fun n=>(LambdaK n:ℂ)) s:=by
 have hne:Phi s≠0:=by
  have hprod:LSeries cK s*LSeries cKInv s=1:=by
   rw [← LSeries_convolution' (LSeriesSummable_cK hs) (LSeriesSummable_cKInv hs)]
   have heq:(fun n:ℕ => LSeries.term (LSeries.convolution cK cKInv) s n) =
    fun n:ℕ => if n=1 then (1:ℂ) else 0:=by
    ext n
    by_cases hn0:n=0;· simp [hn0,LSeries.term_zero]
    by_cases hn1:n=1;· subst hn1;simp [LSeries.term_of_ne_zero,cK_conv_cKInv_eq]
    simp [LSeries.term_of_ne_zero hn0,cK_conv_cKInv_eq,hn1]
   unfold LSeries;rw [heq,tsum_eq_single 1] <;> simp
  rw [LSeries_cK_eq_Phi hs] at hprod
  exact left_ne_zero_of_mul (by rw [hprod];exact one_ne_zero)
 refine ⟨hne,?_⟩
 have hev:Phi =ᶠ[𝓝 s] LSeries cK:=by
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
  exact (LSeries_cK_eq_Phi hw).symm
 have hd:HasDerivAt Phi (-LSeries (fun n=>cK n*((Real.log (n:ℝ):ℝ):ℂ)) s) s:=
  (hasDerivAt_LSeries_cK hs).congr_of_eventuallyEq hev
 have hprod:Phi s*LSeries (fun n=>(LambdaK n:ℂ)) s =
  LSeries (fun n=>cK n*((Real.log (n:ℝ):ℝ):ℂ)) s:=by
  rw [← LSeries_cK_eq_Phi hs,
   ← LSeries_convolution' (LSeriesSummable_cK hs) (LSeriesSummable_LambdaK hs)]
  unfold LSeries;refine tsum_congr fun n => ?_
  by_cases hn:n=0;· simp [hn,LSeries.term_zero]
  · simp only [LSeries.term_of_ne_zero hn,cK_conv_LambdaK_eq n]
 rw [hd.deriv,neg_div,neg_neg,← hprod]
 field_simp [hne]
lemma hCoef_mul_coprime {m n:ℕ} (hcop:Nat.Coprime m n) :
 hCoef (m*n)=hCoef m*hCoef n:=hCoef_mul_coprime_clean hcop
lemma norm_hCoef_tail_le_of_gt_half {σ₀ : ℝ} (hσ₀ : 1/2 < σ₀) :
 ∃ K:ℝ,0 < K∧∀ {p:ℕ},p.Prime → p≠3 → ∀ {σ : ℝ},σ₀ ≤ σ →
  ∑' k:ℕ,‖hCoef (p^k)‖/(p:ℝ)^(k * σ) ≤ 1+K/(p:ℝ)^(2 * σ):=by
 let r:ℝ:=(2:ℝ)^(-σ₀)
 have hr_pos:0 < r:=Real.rpow_pos_of_pos (by norm_num) _
 have hr_lt1:r < 1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
 let α : ℝ:=(1+r)/2
 have hα_pos:0 < α:=by dsimp [α];linarith
 have hα_lt1 : α < 1:=by dsimp [α];linarith
 let ρ : ℝ:=α / r
 have hρ_gt1:1 < ρ:=by dsimp [ρ,α];rw [one_lt_div hr_pos];linarith
 have hpoly_aux:∃ C:ℝ,1 ≤ C∧∀ m:ℕ,((m:ℝ)+3)^2 ≤ C * ρ ^ m:=
  poly_sq_le_mul_pow hρ_gt1 3 (by norm_num)
 obtain ⟨C,hC1,hC⟩:=hpoly_aux
 refine ⟨C/(1 - α)+1,by positivity,fun {p} hp h3 {σ} hσ => ?_⟩
 have hp_ge:(2:ℝ) ≤ p:=by exact_mod_cast hp.two_le
 have hp_pos:(0:ℝ) < p:=by linarith
 let q:ℝ:=(p:ℝ)^(-σ)
 have hq_nn:0 ≤ q:=Real.rpow_nonneg hp_pos.le _
 have hq_le_r:q ≤ r:=
  (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
   (Real.rpow_le_rpow_of_nonpos (by norm_num) hp_ge (by linarith))
 have hbd_m (m:ℕ):((m:ℝ)+3)^2*q^m ≤ C * α ^ m:=by
  calc ((m:ℝ)+3)^2*q^m
      ≤ (C * ρ ^ m)*r^m:=
        mul_le_mul (hC m) (pow_le_pow_left₀ hq_nn hq_le_r m) (pow_nonneg hq_nn m) (by positivity)
    _ = C*(ρ * r)^m:=by rw [mul_assoc,← mul_pow]
    _ = C * α ^ m:=by dsimp [ρ];rw [div_mul_cancel₀ _ hr_pos.ne']
 have hsum_m:Summable (fun m:ℕ => ((m:ℝ)+3)^2*q^m):=
  Summable.of_nonneg_of_le (fun _=>by positivity) hbd_m
   ((summable_geometric_of_lt_one hα_pos.le hα_lt1).mul_left C)
 have htsum_m:∑' m:ℕ,((m:ℝ)+3)^2*q^m ≤ C/(1 - α):=by
  calc _ ≤ ∑' m:ℕ,C * α ^ m:=
        hsum_m.tsum_le_tsum hbd_m ((summable_geometric_of_lt_one hα_pos.le hα_lt1).mul_left C)
    _ = C * ∑' m:ℕ,α ^ m:=tsum_mul_left
    _ = C*(1 - α)⁻¹:=by rw [tsum_geometric_of_lt_one hα_pos.le hα_lt1]
    _ = C/(1 - α):=by rw [div_eq_mul_inv]
 let tail:ℕ → ℝ:=fun k=>if k=0∨k=1 then 0 else ((k:ℝ)+1)^2*q^k
 have hq2:q^2=1/(p:ℝ)^(2 * σ):=by
  dsimp [q];rw [← Real.rpow_natCast,← Real.rpow_mul hp_pos.le,
   show -σ * (2:ℕ)=-(2 * σ) by push_cast;ring,Real.rpow_neg hp_pos.le,one_div]
 have htail_eq_m (m:ℕ):tail (m+2)=q^2*(((m:ℝ)+3)^2*q^m):=by
  change (if m+2=0∨m+2=1 then (0:ℝ) else (((m+2:ℕ):ℝ)+1)^2*q^(m+2))=_
  rw [if_neg (by omega:¬(m+2=0∨m+2=1))];push_cast;rw [pow_add];ring
 have hsum_tail2:Summable (fun m:ℕ => tail (m+2)):=
  (hsum_m.mul_left (q^2)).congr fun m=>(htail_eq_m m).symm
 have hsum_tail:Summable tail:=(summable_nat_add_iff 2).mp hsum_tail2
 have htail_le:∑' k:ℕ,tail k ≤ (C/(1 - α)+1)/(p:ℝ)^(2 * σ):=by
  have hsplit:∑' k:ℕ,tail k = ∑ k∈Finset.range 2,tail k + ∑' m:ℕ,tail (m+2):=
   (hsum_tail.sum_add_tsum_nat_add 2).symm
  rw [hsplit,show ∑ k∈Finset.range 2,tail k=0 by simp [Finset.sum_range_succ,tail],zero_add]
  rw [show (fun m:ℕ => tail (m+2))=fun m:ℕ => q^2*(((m:ℝ)+3)^2*q^m) from
   funext htail_eq_m,tsum_mul_left,hq2]
  calc (1/(p:ℝ)^(2 * σ)) * ∑' m:ℕ,((m:ℝ)+3)^2*q^m
      ≤ (1/(p:ℝ)^(2 * σ))*(C/(1 - α)):=mul_le_mul_of_nonneg_left htsum_m (by positivity)
    _ ≤ (C/(1 - α)+1)/(p:ℝ)^(2 * σ):=by
        rw [show (1/(p:ℝ)^(2 * σ))*(C/(1 - α))=(C/(1 - α))/(p:ℝ)^(2 * σ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
 have hsum_rhs1:Summable (fun k:ℕ => if k=0 then (1:ℝ) else 0):=
  summable_of_ne_finset_zero (s:={0}) fun k hk=>if_neg (by simpa using hk)
 have hmaj (k:ℕ):‖hCoef (p^k)‖/(p:ℝ)^(k * σ) ≤
  (if k=0 then (1:ℝ) else 0)+tail k:=by
  dsimp [tail]
  by_cases h0:k=0
  · subst h0;simp [hCoef_one]
  · by_cases h1:k=1
    · subst h1;simp [hCoef_prime_ne_three hp h3]
    · simp only [if_neg h0,if_neg (show ¬(k=0∨k=1) by omega),zero_add]
      have hqp:q^k=1/(p:ℝ)^(k * σ):=by
       dsimp [q];rw [← Real.rpow_natCast,← Real.rpow_mul hp_pos.le,mul_comm (-σ),
        mul_neg,Real.rpow_neg hp_pos.le,one_div]
      rw [hqp,div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right (norm_hCoef_prime_pow_le hp k) (by positivity)
 have hsum_lhs:Summable (fun k:ℕ => ‖hCoef (p^k)‖/(p:ℝ)^(k * σ)):=
  Summable.of_nonneg_of_le (fun _=>by positivity) hmaj (hsum_rhs1.add hsum_tail)
 have hle:=hsum_lhs.tsum_le_tsum hmaj (hsum_rhs1.add hsum_tail)
 rw [hsum_rhs1.tsum_add hsum_tail,show ∑' k:ℕ,(if k=0 then (1:ℝ) else 0)=1 by
  rw [tsum_eq_single 0] <;> simp] at hle
 linarith
lemma hCoef_eq_prod_factorization {n:ℕ} (hn:n≠0) :
 hCoef n=n.factorization.prod fun p k=>hCoef (p^k):=by
 induction n using Nat.strong_induction_on with
 | _ n ih =>
  by_cases h1:n=1
  · subst h1;simp [hCoef_one]
  · let p:=n.minFac
    have hp:p.Prime:=Nat.minFac_prime h1
    let k:=n.factorization p
    have hk:1 ≤ k:=(hp.dvd_iff_one_le_factorization hn).mp (Nat.minFac_dvd n)
    let m:=n/p^k
    have hmul:p^k*m=n:=Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
    have hm_pos:0 < m:=Nat.pos_of_ne_zero fun h0=>hn (by rw [← hmul,h0,mul_zero])
    have hcop:Nat.Coprime (p^k) m:=
     (Nat.coprime_pow_left_iff (by omega) p m).mpr
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hn))
    have hdisj:Disjoint (p^k).factorization.support m.factorization.support:=by
     rw [Finset.disjoint_left];intro q hq1 hq2
     have h1':=(Nat.support_factorization (p^k)▸hq1)
     have h2':=(Nat.support_factorization m▸hq2)
     exact (Nat.mem_primeFactors.mp h1').1.not_dvd_one
      (hcop.gcd_eq_one▸Nat.dvd_gcd (Nat.mem_primeFactors.mp h1').2.1 (Nat.mem_primeFactors.mp h2').2.1)
    have hfac_eq:n.factorization=(p^k).factorization+m.factorization:=by
     rw [← hmul,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm_pos.ne']
    rw [hfac_eq,Finsupp.prod_add_index_of_disjoint hdisj (fun q r=>hCoef (q^r)),
     hp.factorization_pow,Finsupp.prod_single_index (by simp [hCoef_one])]
    by_cases hm1:m=1
    · rw [← hmul,hm1,mul_one];simp [hCoef_one]
    · have hm_lt:m < n:=by
       rw [← hmul];exact lt_mul_of_one_lt_left hm_pos (one_lt_pow₀ hp.one_lt (by omega))
      rw [← hmul,hCoef_mul_coprime hcop,ih m hm_lt hm_pos.ne']
lemma prod_prime_sum_eq_finset {P:Finset ℕ} (hP:∀ p∈P,p.Prime) (M:ℕ) (f:ℕ → ℂ)
 (hf1:f 1=1) (hfmul:∀ a b,Nat.Coprime a b → f (a*b)=f a*f b) :
 ∏ p∈P,∑ k∈Finset.range (M+1),f (p^k) =
  ∑ n∈((Finset.pi P fun _=>Finset.range (M+1)).image
   (fun e=>∏ p∈P.attach,p.1^e p.1 p.2)),f n:=by
 let S:=Finset.pi P fun _=>Finset.range (M+1)
 have hprod_sum:∏ p∈P,∑ k∈Finset.range (M+1),f (p^k) =
  ∑ e∈S,∏ p∈P.attach,f (p.1^e p.1 p.2):=by
  rw [Finset.prod_sum]
 rw [hprod_sum]
 have hinj:Set.InjOn (fun e:∀ p∈P,ℕ => ∏ p∈P.attach,p.1^e p.1 p.2) (S:Set _):=by
  intro e₁ h1 e₂ h2 heq
  funext p hp
  have hfac (e:∀ p∈P,ℕ) :
   (∏ q∈P.attach,q.1^e q.1 q.2).factorization p=e p hp:=by
   have hne:∀ q∈P.attach,q.1^e q.1 q.2≠0:=
    fun q _=>pow_ne_zero _ (hP q.1 q.2).ne_zero
   rw [Nat.factorization_prod hne]
   simp only [Finsupp.finset_sum_apply]
   rw [Finset.sum_eq_single ⟨p,hp⟩]
   · rw [(hP p hp).factorization_pow];simp
   · intro q _ hne'
     rw [(hP q.1 q.2).factorization_pow,Finsupp.single_eq_of_ne]
     intro hq;exact hne' (Subtype.ext hq.symm)
   · intro h;exact absurd (Finset.mem_attach P ⟨p,hp⟩) h
  have:=congr_arg (fun n=>n.factorization p) heq
  rwa [hfac e₁,hfac e₂] at this
 rw [Finset.sum_image hinj]
 refine Finset.sum_congr rfl fun e _ => ?_
 have hprod_f:∀ T:Finset {p // p∈P},
  ∏ q∈T,f (q.1^e q.1 q.2)=f (∏ q∈T,q.1^e q.1 q.2):=by
  intro T;induction T using Finset.induction_on with
  | empty=>simp [hf1]
  | @insert a T ha ihT =>
   rw [Finset.prod_insert ha,Finset.prod_insert ha,ihT]
   refine (hfmul _ _ ?_).symm
   refine Nat.Coprime.prod_right fun q hq => ?_
   have hne:a.1≠q.1:=fun h=>ha (by convert hq;exact Subtype.ext h)
   exact ((Nat.coprime_primes (hP a.1 a.2) (hP q.1 q.2)).mpr hne).pow _ _
 exact hprod_f P.attach
theorem H_summable_bound {σ₀ : ℝ} (hσ₀ : 1/2 < σ₀) :
 ∃ M_H:ℝ,0 < M_H∧∀ s:ℂ,σ₀ ≤ s.re →
  LSeriesSummable hCoef s∧(∑' n:ℕ,‖LSeries.term hCoef s n‖) ≤ M_H:=by
 obtain ⟨K,hK_pos,hK⟩:=norm_hCoef_tail_le_of_gt_half hσ₀
 let S2:ℝ:=∑' n:ℕ,if 2 ≤ n then (1:ℝ)/(n:ℝ)^(2 * σ₀) else 0
 have hS2_sum:Summable (fun n:ℕ => if 2 ≤ n then (1:ℝ)/(n:ℝ)^(2 * σ₀) else 0):=
  (Real.summable_one_div_nat_rpow (p:=2 * σ₀) |>.mpr (by linarith)).of_nonneg_of_le
   (fun _=>by split_ifs <;> positivity) (fun _=>by split_ifs <;> [exact le_rfl;positivity])
 have h3_bd:(1-(3:ℝ)^(-σ₀))⁻¹ ≤ (1-(3:ℝ)^(-(1/2:ℝ)))⁻¹:=by
  have h1:(3:ℝ)^(-σ₀) ≤ (3:ℝ)^(-(1/2:ℝ)):=
   Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2:(3:ℝ)^(-(1/2:ℝ)) < 1:=
   Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  exact inv_anti₀ (by linarith) (by linarith)
 let M_H:ℝ:=(1-(3:ℝ)^(-(1/2:ℝ)))⁻¹ * Real.exp (K*S2)+1
 have hM_pos:0 < M_H:=by
  have:0 < 1-(3:ℝ)^(-(1/2:ℝ)):=
   sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  positivity
 refine ⟨M_H,hM_pos,fun s hs => ?_⟩
 let g (n:ℕ):ℝ:=if n=0 then 0 else ‖hCoef n‖/(n:ℝ)^s.re
 have hg_eq (n:ℕ):‖LSeries.term hCoef s n‖=g n:=by
  by_cases hn:n=0
  · simp [hn,LSeries.term_zero,g]
  · simp only [LSeries.term_of_ne_zero hn,norm_div,g,if_neg hn,
     Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
 have hg_nn:∀ n,0 ≤ g n:=fun n=>by dsimp [g];split_ifs <;> positivity
 have hg_1:g 1=1:=by simp [g,hCoef_one]
 have hg_mul:∀ a b,Nat.Coprime a b → g (a*b)=g a*g b:=by
  intro a b hab
  by_cases ha:a=0;· subst ha;simp [g]
  by_cases hb:b=0;· subst hb;simp [g]
  simp only [g,if_neg (mul_ne_zero ha hb),if_neg ha,if_neg hb,
   hCoef_mul_coprime hab,norm_mul,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring
 have hfin_bd (F:Finset ℕ):∑ n∈F,g n ≤ M_H:=by
  let N:=F.sup id
  let P:=(Finset.Icc 1 N).filter Nat.Prime
  let img:=(Finset.pi P fun _=>Finset.range (N+1)).image
   (fun e=>∏ p∈P.attach,p.1^e p.1 p.2)
  have hsub:F.filter (fun n=>n≠0)⊆img:=by
   intro n hn
   obtain ⟨hnF,hn0⟩:=Finset.mem_filter.mp hn
   have hn_le:n ≤ N:=Finset.le_sup (f:=id) hnF
   let e:∀ p∈P,ℕ:=fun p _=>n.factorization p
   refine Finset.mem_image.mpr ⟨e,Finset.mem_pi.mpr fun p hp => ?_,?_⟩
   · refine Finset.mem_range.mpr ?_
     have hlt:=Nat.factorization_lt p hn0
     exact lt_of_lt_of_le (Nat.lt_succ_of_lt hlt) (Nat.succ_le_succ hn_le)
   · have hprod_eq:∏ p∈P.attach,p.1^n.factorization p.1 =
      n.factorization.prod (fun p k=>p^k):=by
      rw [Finsupp.prod]
      symm
      refine Finset.prod_subset (fun p hp=>by
       have h1:=(Nat.support_factorization n▸hp)
       have hpr:=(Nat.mem_primeFactors.mp h1).1
       have hd:=(Nat.mem_primeFactors.mp h1).2.1
       exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos,
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd).trans hn_le⟩,hpr⟩)
       (fun p _ hnot=>by
        have:n.factorization p=0:=Finsupp.notMem_support_iff.mp hnot
        rw [this,pow_zero]) |>.trans ?_
      exact (Finset.prod_attach P (fun p=>p^n.factorization p)).symm
     rw [hprod_eq,Nat.factorization_prod_pow_eq_self hn0]
  have hsum_img:∑ n∈img,g n =
   (∏ p∈P,∑ k∈Finset.range (N+1),g (p^k)):=by
   have hC:=prod_prime_sum_eq_finset (P:=P) (fun p hp=>(Finset.mem_filter.mp hp).2) N
    (fun n=>(g n:ℂ)) (by exact_mod_cast hg_1) (fun a b h=>by exact_mod_cast hg_mul a b h)
   have hre:=congr_arg Complex.re hC
   simp_rw [← Complex.ofReal_sum,← Complex.ofReal_prod] at hre
   rw [Complex.ofReal_re,Complex.ofReal_re] at hre
   exact hre.symm
  have hfac_bd (p:ℕ) (hp:p∈P) :
   ∑ k∈Finset.range (N+1),g (p^k) ≤
    if p=3 then (1-(3:ℝ)^(-(1/2:ℝ)))⁻¹
    else Real.exp (K*(if 2 ≤ p then 1/(p:ℝ)^(2 * σ₀) else 0)):=by
   have hpr:=(Finset.mem_filter.mp hp).2
   have hterm_eq (k:ℕ):g (p^k)=‖hCoef (p^k)‖/(p:ℝ)^(k*s.re):=by
    simp only [g,if_neg (pow_ne_zero k hpr.ne_zero),Nat.cast_pow,
     ← Real.rpow_natCast (p:ℝ) k,← Real.rpow_mul (Nat.cast_nonneg p)]
   simp_rw [hterm_eq]
   by_cases h3:p=3
   · subst h3;rw [if_pos rfl]
     let q:ℝ:=(3:ℝ)^(-s.re)
     have hq_nn:0 ≤ q:=by positivity
     have hq_lt1:q < 1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
     have hsum3:Summable (fun k:ℕ => q^k):=summable_geometric_of_lt_one hq_nn hq_lt1
     have hteq (k:ℕ):‖hCoef (3^k)‖/((3:ℕ):ℝ)^((k:ℝ)*s.re)=q^k:=by
      have:hCoef (3^k)=1:=by
       rw [hCoef_prime_pow_eval (by decide:Nat.Prime 3) k]
       by_cases hk:k=0 <;> simp [hk]
      rw [this,norm_one];dsimp [q]
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num:(0:ℝ) ≤ 3),
       mul_comm (-s.re),mul_neg,Real.rpow_neg (by norm_num:(0:ℝ) ≤ 3),one_div]
     rw [Finset.sum_congr rfl fun k _=>hteq k]
     calc ∑ k∈Finset.range (N+1),q^k
         ≤ ∑' k:ℕ,q^k:=hsum3.sum_le_tsum _ fun _ _=>by positivity
       _ = (1-q)⁻¹:=tsum_geometric_of_lt_one hq_nn hq_lt1
       _ ≤ (1-(3:ℝ)^(-(1/2:ℝ)))⁻¹:=by
             have h1:q ≤ (3:ℝ)^(-(1/2:ℝ)):=
               Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
             have h2:(3:ℝ)^(-(1/2:ℝ)) < 1:=
               Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
             exact inv_anti₀ (by linarith) (by linarith)
   · rw [if_neg h3,if_pos hpr.two_le]
     have hK_p:=hK hpr h3 hs
     have hsum_p:Summable (fun k:ℕ => ‖hCoef (p^k)‖/(p:ℝ)^(k*s.re)):=by
      obtain ⟨K',_,_⟩:=norm_hCoef_tail_le_of_gt_half hσ₀
      have hq_lt1:(p:ℝ)^(-s.re) < 1:=
       Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpr.one_lt) (by linarith)
      exact Summable.of_nonneg_of_le (fun _=>by positivity) (fun k=>by
       rw [div_eq_mul_one_div,show 1/(p:ℝ)^(k*s.re)=((p:ℝ)^(-s.re))^k by
        rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg p),mul_comm (-s.re),
         mul_neg,Real.rpow_neg (Nat.cast_nonneg p),one_div]])
       (by
        let r:=(p:ℝ)^(-s.re)
        have hr_pos:0 < r:=Real.rpow_pos_of_pos (Nat.cast_pos.mpr hpr.pos) _
        have hr_nn:0 ≤ r:=hr_pos.le
        let α:=(1+r)/2
        have hα_pos:0 < α:=by dsimp [α];linarith
        have hα_lt1 : α < 1:=by dsimp [α];linarith
        have hρ_gt1:1 < α / r:=by dsimp [α];rw [one_lt_div hr_pos];linarith
        obtain ⟨C,_,hC⟩:=poly_sq_le_mul_pow hρ_gt1 1 (by norm_num)
        refine Summable.of_nonneg_of_le (fun _=>by positivity) (fun k => ?_)
         ((summable_geometric_of_lt_one hα_pos.le hα_lt1).mul_left C)
        calc ‖hCoef (p^k)‖*r^k
            ≤ ((k:ℝ)+1)^2*r^k:=mul_le_mul_of_nonneg_right (norm_hCoef_prime_pow_le hpr k) (by positivity)
          _ ≤ (C*(α / r)^k)*r^k:=mul_le_mul_of_nonneg_right (hC k) (by positivity)
          _ = C*((α / r)*r)^k:=by rw [mul_assoc,← mul_pow]
          _ = C * α ^ k:=by rw [div_mul_cancel₀ _ hr_pos.ne'])
     have hpow_le:(p:ℝ)^(2 * σ₀) ≤ (p:ℝ)^(2*s.re):=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_lt.le) (by linarith)
     calc ∑ k∈Finset.range (N+1),‖hCoef (p^k)‖/(p:ℝ)^(k*s.re)
         ≤ ∑' k:ℕ,‖hCoef (p^k)‖/(p:ℝ)^(k*s.re):=
           hsum_p.sum_le_tsum _ fun _ _=>by positivity
       _ ≤ 1+K/(p:ℝ)^(2*s.re):=hK_p
       _ ≤ 1+K/(p:ℝ)^(2 * σ₀):=by
             have:=div_le_div_of_nonneg_left hK_pos.le
               (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hpr.pos) _) hpow_le
             linarith
       _ ≤ Real.exp (K*(1/(p:ℝ)^(2 * σ₀))):=by
             rw [mul_one_div];linarith [Real.add_one_le_exp (K/(p:ℝ)^(2 * σ₀))]
  have hprod_le:∏ p∈P,∑ k∈Finset.range (N+1),g (p^k) ≤
   (1-(3:ℝ)^(-(1/2:ℝ)))⁻¹ * Real.exp (K*S2):=by
   have h1:=Finset.prod_le_prod (fun p _=>Finset.sum_nonneg fun _ _=>hg_nn _) hfac_bd
   have h3_ge:(1:ℝ) ≤ (1-(3:ℝ)^(-(1/2:ℝ)))⁻¹:=by
    have hpos:0 < 1-(3:ℝ)^(-(1/2:ℝ)):=
     sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
    exact one_le_inv₀ hpos |>.mpr (by linarith [Real.rpow_pos_of_pos (by norm_num:(0:ℝ) < 3) (-(1/2:ℝ))])
   have hprod_split:∏ p∈P,(if p=3 then (1-(3:ℝ)^(-(1/2:ℝ)))⁻¹
    else Real.exp (K*(if 2 ≤ p then 1/(p:ℝ)^(2 * σ₀) else 0))) ≤
    (1-(3:ℝ)^(-(1/2:ℝ)))⁻¹ *
     ∏ p∈P,Real.exp (K*(if 2 ≤ p then 1/(p:ℝ)^(2 * σ₀) else 0)):=by
    by_cases h3P:3∈P
    · rw [← Finset.mul_prod_erase P _ h3P,if_pos rfl,
       ← Finset.mul_prod_erase P (fun p=>Real.exp (K*(if 2 ≤ p then 1/(p:ℝ)^(2 * σ₀) else 0))) h3P]
      have heq:∏ p∈P.erase 3,(if p=3 then (1-(3:ℝ)^(-(1/2:ℝ)))⁻¹
       else Real.exp (K*(if 2 ≤ p then 1/(p:ℝ)^(2 * σ₀) else 0))) =
       ∏ p∈P.erase 3,Real.exp (K*(if 2 ≤ p then 1/(p:ℝ)^(2 * σ₀) else 0)):=
       Finset.prod_congr rfl fun p hp=>if_neg (Finset.mem_erase.mp hp).1
      rw [heq]
      refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
       (Finset.prod_nonneg fun _ _=>(Real.exp_pos _).le)
       (Real.one_le_exp (by split_ifs <;> positivity))) (by positivity)
    · have heq:∏ p∈P,(if p=3 then (1-(3:ℝ)^(-(1/2:ℝ)))⁻¹
       else Real.exp (K*(if 2 ≤ p then 1/(p:ℝ)^(2 * σ₀) else 0))) =
       ∏ p∈P,Real.exp (K*(if 2 ≤ p then 1/(p:ℝ)^(2 * σ₀) else 0)):=
       Finset.prod_congr rfl fun p hp=>if_neg (fun h=>h3P (by rwa [← h]))
      rw [heq]
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _=>(Real.exp_pos _).le) h3_ge
   calc _ ≤ _:=h1.trans hprod_split
     _ = (1-(3:ℝ)^(-(1/2:ℝ)))⁻¹ *
           Real.exp (∑ p∈P,K*(if 2 ≤ p then 1/(p:ℝ)^(2 * σ₀) else 0)):=by
           rw [Real.exp_sum]
     _ ≤ (1-(3:ℝ)^(-(1/2:ℝ)))⁻¹ * Real.exp (K*S2):=by
           rw [← Finset.mul_sum]
           gcongr
           exact hS2_sum.sum_le_tsum P fun _ _=>by split_ifs <;> positivity
  calc ∑ n∈F,g n
      = ∑ n∈F.filter (fun n=>n≠0),g n:=by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _=>by by_cases hn:n=0 <;> simp [hn,g]
    _ ≤ ∑ n∈img,g n:=Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _=>hg_nn _
    _ = ∏ p∈P,∑ k∈Finset.range (N+1),g (p^k):=hsum_img
    _ ≤ (1-(3:ℝ)^(-(1/2:ℝ)))⁻¹ * Real.exp (K*S2):=hprod_le
    _ ≤ M_H:=by dsimp [M_H];linarith
 have hsum_g:Summable g:=summable_of_sum_le hg_nn hfin_bd
 refine ⟨Summable.of_norm (hsum_g.congr fun n=>(hg_eq n).symm),?_⟩
 simp_rw [hg_eq]
 exact hsum_g.tsum_le_of_sum_le hfin_bd
theorem H_bound:∃ M_H:ℝ,0 < M_H∧∀ s:ℂ,3/5 ≤ s.re → ‖H s‖ ≤ M_H:=by
 obtain ⟨M_H,hM_pos,hM⟩:=H_summable_bound (by norm_num:(1/2:ℝ) < 3/5)
 refine ⟨M_H,hM_pos,fun s hs => ?_⟩
 obtain ⟨hsum,hbd⟩:=hM s hs
 exact (norm_tsum_le_tsum_norm hsum.norm).trans hbd
theorem H_differentiableOn:DifferentiableOn ℂ H {s:ℂ | 1/2 < s.re}:=by
 intro s₀ hs₀
 have hs₀':1/2 < s₀.re:=hs₀
 let ε : ℝ:=(s₀.re-1/2)/2
 have hε : 0 < ε:=by dsimp [ε];linarith
 let σ₀ : ℝ:=s₀.re - ε
 have hσ₀ : 1/2 < σ₀:=by dsimp [σ₀,ε];linarith
 obtain ⟨M_H,_,hM⟩:=H_summable_bound hσ₀
 let u (n:ℕ):ℝ:=if n=0 then 0 else ‖hCoef n‖/(n:ℝ) ^ σ₀
 have hu_sum:Summable u:=by
  obtain ⟨hsum,_⟩:=hM (σ₀ : ℂ) (by simp)
  refine hsum.norm.congr fun n => ?_
  by_cases hn:n=0
  · simp [hn,LSeries.term_zero,u]
  · simp only [LSeries.term_of_ne_zero hn,norm_div,u,if_neg hn,
     Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),Complex.ofReal_re]
 have hdo:DifferentiableOn ℂ H (Metric.ball s₀ ε):=
  differentiableOn_tsum_of_summable_norm hu_sum
   (fun n w _=>by
    by_cases hn:n=0
    · subst hn;simp only [LSeries.term_zero];exact differentiableWithinAt_const 0
    · have heq:(fun z:ℂ => LSeries.term hCoef z n)=fun z=>hCoef n/(n:ℂ)^z:=
       funext fun z=>LSeries.term_of_ne_zero hn _ z
      rw [heq]
      exact ((differentiableAt_const _).div
       (differentiableAt_id.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn)))
       (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn)))).differentiableWithinAt)
   Metric.isOpen_ball
   (fun n w hw=>by
    have hw_re : σ₀ ≤ w.re:=by
     have hd:‖w-s₀‖ < ε:=by simpa [Metric.mem_ball,dist_eq_norm] using hw
     have h1:=(abs_le.mp (Complex.abs_re_le_norm (w-s₀))).1
     simp at h1;dsimp [σ₀];linarith
    by_cases hn:n=0
    · simp [hn,LSeries.term_zero,u]
    · simp only [u,if_neg hn,LSeries.term_of_ne_zero hn,norm_div,
       Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _)
       (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega:1 ≤ n)) hw_re))
 exact (hdo.differentiableAt (Metric.ball_mem_nhds s₀ hε)).differentiableWithinAt
lemma tsum_one_sub_sq_mul_pow {x:ℝ} (hx0:0 ≤ x) (hx1:x < 1) :
 ∑' k:ℕ,(1-(k:ℝ)^2)*x^k=(1-3*x)/(1-x)^3:=by
 have h1x:0 < 1-x:=sub_pos.mpr hx1
 have hgeom:HasSum (fun k:ℕ => x^k) (1-x)⁻¹:=
  hasSum_geometric_of_lt_one hx0 hx1
 have hsum_sq:Summable (fun k:ℕ => (k:ℝ)^2*x^k):=by
  let α : ℝ:=(1+x)/2
  have hα_pos:0 < α:=by dsimp [α];linarith
  have hα_lt1 : α < 1:=by dsimp [α];linarith
  by_cases hx_z:x=0
  · subst hx_z;refine summable_of_ne_finset_zero (s:={0}) fun k hk=>by
     simp [zero_pow (by simpa using hk:k≠0)]
  have hx_pos:0 < x:=lt_of_le_of_ne hx0 (Ne.symm hx_z)
  have hρ : 1 < α / x:=by dsimp [α];rw [one_lt_div hx_pos];linarith
  obtain ⟨C,_,hC⟩:=poly_sq_le_mul_pow hρ 0 le_rfl
  refine Summable.of_nonneg_of_le (fun _=>by positivity) (fun k => ?_)
   ((summable_geometric_of_lt_one hα_pos.le hα_lt1).mul_left C)
  calc (k:ℝ)^2*x^k ≤ (C*(α / x)^k)*x^k:=
        mul_le_mul_of_nonneg_right (by simpa using hC k) (by positivity)
    _ = C*((α / x)*x)^k:=by rw [mul_assoc,← mul_pow]
    _ = C * α ^ k:=by rw [div_mul_cancel₀ _ hx_pos.ne']
 have hsum_f:Summable (fun k:ℕ => (1-(k:ℝ)^2)*x^k):=
  (hgeom.summable.sub hsum_sq).congr fun k=>by ring
 set S:=∑' k:ℕ,(1-(k:ℝ)^2)*x^k
 have hshift (j:ℕ) :
  x^j*S = ∑' k:ℕ,if k < j then (0:ℝ) else (1-((k-j:ℕ):ℝ)^2)*x^k:=by
  have hsp:=(hsum_f.comp_injective (add_left_injective j))
  have htot:Summable (fun k:ℕ => if k < j then (0:ℝ) else (1-((k-j:ℕ):ℝ)^2)*x^k):=
   (summable_nat_add_iff j).mp (hsum_f.mul_left (x^j) |>.congr fun m=>by
    rw [if_neg (by omega:¬ m+j < j),Nat.add_sub_cancel,pow_add];ring)
  have h1:=(htot.sum_add_tsum_nat_add j).symm
  rw [h1,Finset.sum_eq_zero (fun k hk=>if_pos (Finset.mem_range.mp hk)),zero_add]
  have h2:(fun m:ℕ => if m+j < j then (0:ℝ) else (1-((m+j-j:ℕ):ℝ)^2)*x^(m+j)) =
   fun m:ℕ => x^j*((1-(m:ℝ)^2)*x^m):=by
   ext m;rw [if_neg (by omega:¬ m+j < j),Nat.add_sub_cancel,pow_add];ring
  rw [h2,tsum_mul_left]
 let g (j k:ℕ):ℝ:=if k < j then 0 else (1-((k-j:ℕ):ℝ)^2)*x^k
 have hgs (j:ℕ):Summable (g j):=
  (summable_nat_add_iff j).mp (hsum_f.mul_left (x^j) |>.congr fun m=>by
   dsimp [g];rw [if_neg (by omega:¬ m+j < j),Nat.add_sub_cancel,pow_add];ring)
 have hmul_eq:(1-x)^3*S=1-3*x:=by
  have hcomb:(1-x)^3*S =
   S-3*(x*S)+3*(x^2*S)-x^3*S:=by ring
  have h0:S = ∑' k,g 0 k:=by simp [g];rfl
  have h1:x*S = ∑' k,g 1 k:=by
   have:=hshift 1;simp only [pow_one] at this;exact this
  have h2:x^2*S = ∑' k,g 2 k:=hshift 2
  have h3:x^3*S = ∑' k,g 3 k:=hshift 3
  rw [hcomb,h1,h2,h3,h0]
  have hlin:(∑' k,g 0 k)-3*(∑' k,g 1 k)+3*(∑' k,g 2 k)-(∑' k,g 3 k) =
   ∑' k,(g 0 k-3*g 1 k+3*g 2 k-g 3 k):=by
   rw [← tsum_mul_left,← tsum_mul_left,
    ← (hgs 0).tsum_sub ((hgs 1).mul_left 3),
    ← ((hgs 0).sub ((hgs 1).mul_left 3)).tsum_add ((hgs 2).mul_left 3),
    ← (((hgs 0).sub ((hgs 1).mul_left 3)).add ((hgs 2).mul_left 3)).tsum_sub (hgs 3)]
  rw [show (∑' k,g 0 k)-3*(∑' k,g 1 k)+3*(∑' k,g 2 k)-(∑' k,g 3 k) =
   ∑' k,(g 0 k-3*g 1 k+3*g 2 k-g 3 k) from hlin,
   tsum_eq_sum (s:=Finset.range 4)]
  · simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,g,zero_add]
    norm_num;ring
  · intro k hk
    have hk4:4 ≤ k:=by have:=mt Finset.mem_range.mpr hk;omega
    have h1:((k-1:ℕ):ℝ)=(k:ℝ)-1:=by rw [Nat.cast_sub (by omega:1 ≤ k)];simp
    have h2:((k-2:ℕ):ℝ)=(k:ℝ)-2:=by rw [Nat.cast_sub (by omega:2 ≤ k)];simp
    have h3:((k-3:ℕ):ℝ)=(k:ℝ)-3:=by rw [Nat.cast_sub (by omega:3 ≤ k)];simp
    dsimp [g];simp only [show ¬ k < 0 by omega,show ¬ k < 1 by omega,show ¬ k < 2 by omega,show ¬ k < 3 by omega,if_false]
    rw [h1,h2,h3];ring
 field_simp [h1x.ne'];linarith
lemma localH_ge_exp {p:ℕ} (hp:p.Prime) :
 Real.exp (-12/(p:ℝ)^2) ≤ (∑' k:ℕ,hCoef (p^k)/((p^k:ℕ):ℂ)).re ∧
 (∑' k:ℕ,hCoef (p^k)/((p^k:ℕ):ℂ)).im=0:=by
 have hp_pos:(0:ℝ) < p:=by exact_mod_cast hp.pos
 have h1p_lt1:1/(p:ℝ) < 1:=(div_lt_one hp_pos).mpr (by exact_mod_cast hp.one_lt)
 have hreal (f:ℕ → ℝ) (hf:∀ k,hCoef (p^k)/((p^k:ℕ):ℂ)=(f k:ℂ))
  (hs:Summable f) :
  (∑' k:ℕ,hCoef (p^k)/((p^k:ℕ):ℂ)).re = ∑' k,f k ∧
  (∑' k:ℕ,hCoef (p^k)/((p^k:ℕ):ℂ)).im=0:=by
  simp_rw [hf];rw [← Complex.ofReal_tsum];exact ⟨Complex.ofReal_re _,Complex.ofReal_im _⟩
 by_cases h2:p=2
 · subst h2
   have hf:∀ k,hCoef (2^k)/((2^k:ℕ):ℂ)=((if k=0 then (1:ℝ) else 0:ℝ):ℂ):=fun k=>by
    rw [hCoef_prime_pow_eval Nat.prime_two k];by_cases hk:k=0 <;> simp [hk]
   have ⟨hre,him⟩:=hreal _ hf (summable_of_ne_finset_zero (s:={0}) fun k hk=>if_neg (by simpa using hk))
   refine ⟨?_,him⟩
   rw [hre,show ∑' k:ℕ,(if k=0 then (1:ℝ) else 0)=1 by rw [tsum_eq_single 0] <;> simp]
   exact Real.exp_le_one_iff.mpr (by norm_num)
 by_cases h3:p=3
 · subst h3
   have hf:∀ k,hCoef (3^k)/((3^k:ℕ):ℂ)=(((1/3:ℝ)^k:ℝ):ℂ):=fun k=>by
    have:hCoef (3^k)=1:=by
     rw [hCoef_prime_pow_eval (by decide) k];by_cases hk:k=0 <;> simp [hk]
    rw [this];push_cast;rw [one_div_pow]
   have ⟨hre,him⟩:=hreal _ hf (summable_geometric_of_lt_one (by norm_num) (by norm_num))
   refine ⟨?_,him⟩
   rw [hre,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
   exact (Real.exp_le_one_iff.mpr (by norm_num)).trans (by norm_num)
 have hm3:p % 3=1∨p % 3=2:=by
  have:p % 3≠0:=fun h0=>h3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp
   (Nat.dvd_of_mod_eq_zero h0)).symm
  omega
 rcases hm3 with h1 | h2m
 · by_cases hc:isCubeTwo p
   · have hp7:7 ≤ p:=by
      have h2':=hp.two_le
      have h4:p≠4:=fun h=>by subst h;exact absurd hp (by decide)
      omega
     let x:ℝ:=1/(p:ℝ)
     have hx0:0 ≤ x:=by positivity
     have hx1:x < 1:=h1p_lt1
     have hf:∀ k:ℕ,hCoef (p^k)/((p^k:ℕ):ℂ)=(((1-(k:ℝ)^2)*x^k:ℝ):ℂ):=fun k=>by
      rw [hCoef_prime_pow_eval hp k]
      by_cases hk:k=0
      · subst hk;simp
      · simp only [if_neg hk,if_neg h2,if_neg h3,if_neg (by omega:p % 3≠2),if_pos hc]
        dsimp [x];push_cast;rw [one_div,inv_pow,div_eq_mul_inv]
     have hsum_f:Summable (fun k:ℕ => (1-(k:ℝ)^2)*x^k):=by
      have hgeom:=summable_geometric_of_lt_one hx0 hx1
      let α:=(1+x)/2
      have hα_pos:0 < α:=by dsimp [α];linarith
      have hα_lt1 : α < 1:=by dsimp [α];linarith
      have hx_pos:0 < x:=by positivity
      have hρ : 1 < α / x:=by dsimp [α];rw [one_lt_div hx_pos];linarith
      obtain ⟨C,_,hC⟩:=poly_sq_le_mul_pow hρ 0 le_rfl
      have hsq:Summable (fun k:ℕ => (k:ℝ)^2*x^k):=
       Summable.of_nonneg_of_le (fun _=>by positivity) (fun k=>by
        calc (k:ℝ)^2*x^k ≤ (C*(α / x)^k)*x^k:=
              mul_le_mul_of_nonneg_right (by simpa using hC k) (by positivity)
          _ = C*((α / x)*x)^k:=by rw [mul_assoc,← mul_pow]
          _ = C * α ^ k:=by rw [div_mul_cancel₀ _ hx_pos.ne'])
        ((summable_geometric_of_lt_one hα_pos.le hα_lt1).mul_left C)
      exact (hgeom.sub hsq).congr fun k=>by ring
     have ⟨hre,him⟩:=hreal _ hf hsum_f
     refine ⟨?_,him⟩
     rw [hre,tsum_one_sub_sq_mul_pow hx0 hx1]
     have h:=localH_cube_ge_exp hp7
     rw [show (3:ℝ)/(p:ℝ)=3*x by dsimp [x];ring,
      show (1:ℝ)/(p:ℝ)=x by rfl] at h
     exact h
   · have hf:∀ k,hCoef (p^k)/((p^k:ℕ):ℂ) =
      ((if 3 ∣ k then (1/(p:ℝ))^k else 0:ℝ):ℂ):=fun k=>by
      rw [hCoef_prime_pow_eval hp k]
      by_cases hk:k=0
      · subst hk;simp
      · simp only [if_neg hk,if_neg h2,if_neg h3,if_neg (by omega:p % 3≠2),if_neg hc]
        split_ifs <;> push_cast <;> simp [one_div,inv_pow]
     have hsum_f:Summable (fun k:ℕ => if 3 ∣ k then (1/(p:ℝ))^k else 0):=
      (summable_geometric_of_lt_one (by positivity) h1p_lt1).of_nonneg_of_le
       (fun _=>by split_ifs <;> positivity) (fun _=>by split_ifs <;> [exact le_rfl;positivity])
     have ⟨hre,him⟩:=hreal _ hf hsum_f
     refine ⟨?_,him⟩
     rw [hre]
     have hge1:1 ≤ ∑' k:ℕ,if 3 ∣ k then (1/(p:ℝ))^k else 0:=by
      simpa using hsum_f.le_tsum 0 (fun _ _=>by split_ifs <;> positivity)
     exact (Real.exp_le_one_iff.mpr (by
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))).trans hge1
 · have hf:∀ k,hCoef (p^k)/((p^k:ℕ):ℂ) =
    ((if Even k then (1/(p:ℝ))^k else 0:ℝ):ℂ):=fun k=>by
    rw [hCoef_prime_pow_eval hp k]
    by_cases hk:k=0
    · subst hk;simp
    · simp only [if_neg hk,if_neg h2,if_neg h3,if_pos h2m]
      split_ifs <;> push_cast <;> simp [one_div,inv_pow]
   have hsum_f:Summable (fun k:ℕ => if Even k then (1/(p:ℝ))^k else 0):=
    (summable_geometric_of_lt_one (by positivity) h1p_lt1).of_nonneg_of_le
     (fun _=>by split_ifs <;> positivity) (fun _=>by split_ifs <;> [exact le_rfl;positivity])
   have ⟨hre,him⟩:=hreal _ hf hsum_f
   refine ⟨?_,him⟩
   rw [hre]
   have hge1:1 ≤ ∑' k:ℕ,if Even k then (1/(p:ℝ))^k else 0:=by
    simpa using hsum_f.le_tsum 0 (fun _ _=>by split_ifs <;> positivity)
   exact (Real.exp_le_one_iff.mpr (by
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))).trans hge1
lemma H_one_real_and_pos:(H 1).im=0∧Real.exp (-12) ≤ (H 1).re:=by
 have hsum1:LSeriesSummable hCoef 1:=
  let ⟨M,hM⟩:=H_summable_bound (by norm_num:(1/2:ℝ) < 1)
  (hM.2 1 (by simp)).1
 have hh_im (n:ℕ):(hCoef n).im=0:=by
  by_cases hn0:n=0;· simp [hn0,hCoef_zero]
  rw [hCoef_eq_prod_factorization hn0]
  have hreal_prod (S:Finset ℕ) (f:ℕ → ℂ) (hf:∀ p∈S,(f p).im=0):(∏ p∈S,f p).im=0:=by
   induction S using Finset.induction_on with
   | empty=>simp
   | @insert a S ha ihS =>
    rw [Finset.prod_insert ha,Complex.mul_im,hf a (Finset.mem_insert_self _ _),
     ihS (fun p hp=>hf p (Finset.mem_insert_of_mem hp))];ring
  refine hreal_prod _ _ fun p hp => ?_
  have hpr:=(Nat.mem_primeFactors.mp (Nat.support_factorization n▸hp)).1
  dsimp only;rw [hCoef_prime_pow_eval hpr _]
  split_ifs <;> simp [Complex.sub_im,← Complex.ofReal_natCast,← Complex.ofReal_pow]
 have him:(H 1).im=0:=by
  unfold H LSeries;rw [Complex.im_tsum hsum1]
  have hall:(fun n:ℕ => (LSeries.term hCoef 1 n).im)=fun _=>(0:ℝ):=
   funext fun n=>by
    by_cases hn:n=0;· simp [hn,LSeries.term_zero]
    · simp [LSeries.term_of_ne_zero hn,hh_im n]
  rw [hall,tsum_zero]
 refine ⟨him,?_⟩
 have hsum_abs:Summable (fun n:ℕ => if n=0 then (0:ℝ) else ‖hCoef n‖/(n:ℝ)):=
  hsum1.norm.congr fun n=>by
   by_cases hn:n=0;· simp [hn,LSeries.term_zero]
   · simp [LSeries.term_of_ne_zero hn,norm_div,hn]
 have htsum_sq_le_one:∑' n:ℕ,(if 2 ≤ n then (1:ℝ)/(n:ℝ)^2 else 0) ≤ 1:=by
  have hs:Summable (fun n:ℕ => if 2 ≤ n then (1:ℝ)/(n:ℝ)^2 else 0):=
   (Real.summable_one_div_nat_pow.mpr (by decide:1 < 2)).of_nonneg_of_le
    (fun _=>by split_ifs <;> positivity) (fun _=>by split_ifs <;> [exact le_rfl;positivity])
  refine hs.tsum_le_of_sum_range_le fun N => ?_
  by_cases hN:N ≤ 2
  · interval_cases N <;> norm_num [Finset.sum_range_succ]
  · have htele (M:ℕ) (hM:2 ≤ M) :
     ∑ r∈Finset.Ico 2 M,(1:ℝ)/(r:ℝ)^2 ≤ 1-1/((M-1:ℕ):ℝ):=by
     induction M,hM using Nat.le_induction with
     | base=>simp
     | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk,Nat.add_sub_cancel]
      have hk1_pos:(0:ℝ) < (k-1:ℕ):=by exact_mod_cast (by omega:0 < k-1)
      have hk_pos:(0:ℝ) < k:=by exact_mod_cast (by omega:0 < k)
      have hkr:(2:ℝ) ≤ k:=by exact_mod_cast hk
      have hstep:(1:ℝ)/(k:ℝ)^2 ≤ 1/((k-1:ℕ):ℝ)-1/(k:ℝ):=by
       rw [show ((k-1:ℕ):ℝ)=(k:ℝ)-1 by rw [Nat.cast_sub (by omega:1 ≤ k)];simp]
       rw [div_sub_div _ _ (by linarith) hk_pos.ne',
        div_le_div_iff₀ (by positivity) (by nlinarith)];nlinarith
      linarith
    have heq:∑ r∈Finset.range N,(if 2 ≤ r then (1:ℝ)/(r:ℝ)^2 else 0) =
     ∑ r∈Finset.Ico 2 N,(1:ℝ)/(r:ℝ)^2:=by
     rw [Finset.sum_ite,Finset.sum_const_zero,add_zero]
     congr 1;ext r;simp [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico];omega
    rw [heq];linarith [htele N (by omega),show (0:ℝ) ≤ 1/((N-1:ℕ):ℝ) by positivity]
 refine le_of_forall_pos_le_add fun ε hε => ?_
 have htend_tail:Tendsto (fun N:ℕ => ∑' n:ℕ,if n ≤ N then (0:ℝ) else ‖hCoef n‖/(n:ℝ))
  atTop (𝓝 0):=by
  have hsplit (N:ℕ):(∑' n:ℕ,if n ≤ N then (0:ℝ) else ‖hCoef n‖/(n:ℝ)) =
   (∑' n:ℕ,if n=0 then (0:ℝ) else ‖hCoef n‖/(n:ℝ)) -
   ∑ n∈Finset.range (N+1),if n=0 then (0:ℝ) else ‖hCoef n‖/(n:ℝ):=by
   have h:=(hsum_abs.sum_add_tsum_nat_add (N+1)).symm
   have htail_eq:∑' m:ℕ,(if m+(N+1)=0 then (0:ℝ) else ‖hCoef (m+(N+1))‖/((m+(N+1):ℕ):ℝ)) =
    ∑' n:ℕ,if n ≤ N then (0:ℝ) else ‖hCoef n‖/(n:ℝ):=by
    have hst:Summable (fun n:ℕ => if n ≤ N then (0:ℝ) else ‖hCoef n‖/(n:ℝ)):=
     hsum_abs.of_nonneg_of_le (fun _=>by split_ifs <;> positivity) (fun n=>by
      by_cases hn:n=0;· simp [hn]
      · split_ifs <;> [positivity;exact le_rfl])
    rw [← hst.sum_add_tsum_nat_add (N+1),
     Finset.sum_eq_zero (fun k hk=>if_pos (by have:=Finset.mem_range.mp hk;omega)),zero_add]
    refine tsum_congr fun m=>by simp [show ¬ m+(N+1) ≤ N by omega,show m+(N+1)≠0 by omega]
   linarith
  simp_rw [hsplit]
  have h0:=(tendsto_const_nhds (x:=∑' n:ℕ,if n=0 then (0:ℝ) else ‖hCoef n‖/(n:ℝ))).sub
   (hsum_abs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  rwa [sub_self] at h0
 obtain ⟨N,hN_lt⟩:=(htend_tail.eventually (gt_mem_nhds (by linarith:(0:ℝ) < ε / 2))).exists
 let P:=(Finset.Icc 1 N).filter Nat.Prime
 let locR (p:ℕ):ℝ:=(∑' k:ℕ,hCoef (p^k)/((p^k:ℕ):ℂ)).re
 have hprod_ge:Real.exp (-12) ≤ ∏ p∈P,locR p:=by
  have h1:∏ p∈P,Real.exp (-12/(p:ℝ)^2) ≤ ∏ p∈P,locR p:=
   Finset.prod_le_prod (fun p _=>(Real.exp_pos (-12/(p:ℝ)^2)).le)
    (fun p hp=>(localH_ge_exp (Finset.mem_filter.mp hp).2).1)
  rw [← Real.exp_sum] at h1
  refine le_trans ?_ h1
  refine Real.exp_le_exp.mpr ?_
  have hsum_le:∑ p∈P,(1/(p:ℝ)^2) ≤ 1:=by
   calc ∑ p∈P,(1/(p:ℝ)^2)
       = ∑ p∈P,(if 2 ≤ p then (1:ℝ)/(p:ℝ)^2 else 0):=
         Finset.sum_congr rfl fun p hp=>by rw [if_pos (Finset.mem_filter.mp hp).2.two_le]
     _ ≤ ∑' n:ℕ,(if 2 ≤ n then (1:ℝ)/(n:ℝ)^2 else 0):=
         (Real.summable_one_div_nat_pow.mpr (by decide:1 < 2) |>.of_nonneg_of_le
           (fun _=>by split_ifs <;> positivity) (fun _=>by split_ifs <;> [exact le_rfl;positivity])).sum_le_tsum
           P fun _ _=>by split_ifs <;> positivity
     _ ≤ 1:=htsum_sq_le_one
  have hrew:∑ p∈P,(-12/(p:ℝ)^2)=-12 * ∑ p∈P,(1/(p:ℝ)^2):=by
   rw [Finset.mul_sum];refine Finset.sum_congr rfl fun _ _=>by ring
  linarith
 have hloc_tend (p:ℕ) (hp:p∈P) :
  Tendsto (fun M:ℕ => ∑ k∈Finset.range (M+1),(hCoef (p^k)/((p^k:ℕ):ℂ)).re)
   atTop (𝓝 (locR p)):=by
  have hpr:=(Finset.mem_filter.mp hp).2
  have hsum_p:Summable (fun k:ℕ => hCoef (p^k)/((p^k:ℕ):ℂ)):=
   hsum1.comp_injective (Nat.pow_right_injective hpr.two_le) |>.congr fun k=>by
    simp [LSeries.term_of_ne_zero (pow_ne_zero k hpr.ne_zero)]
  have hre:=Complex.reCLM.summable hsum_p
  change Tendsto _ _ (𝓝 (∑' k:ℕ,hCoef (p^k)/((p^k:ℕ):ℂ)).re)
  rw [Complex.re_tsum hsum_p]
  exact hre.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
 have hprod_tend:Tendsto (fun M:ℕ =>
  ∏ p∈P,∑ k∈Finset.range (M+1),(hCoef (p^k)/((p^k:ℕ):ℂ)).re)
  atTop (𝓝 (∏ p∈P,locR p)):=
  tendsto_finset_prod P fun p hp=>hloc_tend p hp
 obtain ⟨M,hMN,hM_close⟩:=
  ((eventually_ge_atTop N).and (hprod_tend.eventually (Metric.ball_mem_nhds _ (by linarith:(0:ℝ) < ε / 2)))).exists
 let img:=(Finset.pi P fun _=>Finset.range (M+1)).image
  (fun e=>∏ p∈P.attach,p.1^e p.1 p.2)
 have hprod_eq:∏ p∈P,∑ k∈Finset.range (M+1),(hCoef (p^k)/((p^k:ℕ):ℂ)).re =
  ∑ n∈img,(hCoef n/(n:ℂ)).re:=by
  have hf1:hCoef 1/((1:ℕ):ℂ)=1:=by simp [hCoef_one]
  have hfmul:∀ a b,Nat.Coprime a b →
   hCoef (a*b)/((a*b:ℕ):ℂ)=(hCoef a/(a:ℂ))*(hCoef b/(b:ℂ)):=fun a b h=>by
   rw [hCoef_mul_coprime h,Nat.cast_mul];ring
  have hC:=prod_prime_sum_eq_finset (P:=P) (fun p hp=>(Finset.mem_filter.mp hp).2) M
   (fun n=>hCoef n/(n:ℂ)) hf1 hfmul
  have hre:=congr_arg Complex.re hC
  have hlhs:(∏ p∈P,∑ k∈Finset.range (M+1),hCoef (p^k)/((p^k:ℕ):ℂ)).re =
   ∏ p∈P,∑ k∈Finset.range (M+1),(hCoef (p^k)/((p^k:ℕ):ℂ)).re:=by
   have hterm_re (p:ℕ) (hp:p∈P) (k:ℕ) :
    hCoef (p^k)/((p^k:ℕ):ℂ)=(((hCoef (p^k)/((p^k:ℕ):ℂ)).re:ℝ):ℂ):=by
    apply Complex.ext
    · simp
    · rw [← Complex.ofReal_natCast,Complex.div_ofReal_im,hh_im (p^k),zero_div,Complex.ofReal_im]
   have hprod_c:∏ p∈P,∑ k∈Finset.range (M+1),hCoef (p^k)/((p^k:ℕ):ℂ) =
    ((∏ p∈P,∑ k∈Finset.range (M+1),(hCoef (p^k)/((p^k:ℕ):ℂ)).re:ℝ):ℂ):=by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _=>hterm_re p hp k
   rw [hprod_c,Complex.ofReal_re]
  rw [hlhs,Complex.re_sum] at hre
  exact hre
 have hdiff_H : |(H 1).re - ∑ n∈img,(hCoef n/(n:ℂ)).re| < ε / 2:=by
  have hH_re:(H 1).re = ∑' n:ℕ,(LSeries.term hCoef 1 n).re:=by
   unfold H LSeries;exact Complex.re_tsum hsum1
  have hre_sum:Summable (fun n:ℕ => (LSeries.term hCoef 1 n).re):=Complex.reCLM.summable hsum1
  have himg_eq:∑ n∈img,(hCoef n/(n:ℂ)).re = ∑ n∈img,(LSeries.term hCoef 1 n).re:=by
   refine Finset.sum_congr rfl fun n hn => ?_
   obtain ⟨e,_,rfl⟩:=Finset.mem_image.mp hn
   have hne:(∏ p∈P.attach,p.1^e p.1 p.2)≠0:=
    Finset.prod_ne_zero_iff.mpr fun p _=>pow_ne_zero _ (Finset.mem_filter.mp p.2).2.ne_zero
   simp [LSeries.term_of_ne_zero hne]
  rw [hH_re,himg_eq,← hre_sum.sum_add_tsum_compl (s:=img),add_sub_cancel_left]
  have htail_le : |∑' n:(imgᶜ : Set ℕ),(LSeries.term hCoef 1 n.1).re| ≤
   ∑' n:ℕ,if n ≤ N then (0:ℝ) else ‖hCoef n‖/(n:ℝ):=by
   have hsc:Summable (fun n:(imgᶜ : Set ℕ)=>(LSeries.term hCoef 1 n.1).re):=hre_sum.subtype _
   have hst:Summable (fun n:ℕ => if n ≤ N then (0:ℝ) else ‖hCoef n‖/(n:ℝ)):=
    hsum_abs.of_nonneg_of_le (fun _=>by split_ifs <;> positivity) (fun n=>by
     by_cases hn:n=0;· simp [hn]
     · split_ifs <;> [positivity;exact le_rfl])
   refine (norm_tsum_le_tsum_norm hsc.norm).trans ?_
   have hsub_le (n:(imgᶜ : Set ℕ)):‖(LSeries.term hCoef 1 n.1).re‖ ≤
    if n.1 ≤ N then (0:ℝ) else ‖hCoef n.1‖/(n.1:ℝ):=by
    by_cases hn0:n.1=0
    · simp [hn0,LSeries.term_zero]
    · have hgt:N < n.1:=by
       by_contra hle;push Not at hle
       have hmem:n.1∈img:=by
        let e:∀ p∈P,ℕ:=fun p _=>n.1.factorization p
        refine Finset.mem_image.mpr ⟨e,Finset.mem_pi.mpr fun p _ =>
         Finset.mem_range.mpr (lt_of_lt_of_le (Nat.factorization_lt p hn0) (by omega)),?_⟩
        have hp_eq:∏ p∈P.attach,p.1^n.1.factorization p.1 =
         n.1.factorization.prod (fun p k=>p^k):=by
         rw [Finsupp.prod];symm
         refine Finset.prod_subset (fun p hp=>by
          have h1:=(Nat.support_factorization n.1▸hp)
          have hpr:=(Nat.mem_primeFactors.mp h1).1
          have hd:=(Nat.mem_primeFactors.mp h1).2.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos,
           (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd).trans hle⟩,hpr⟩)
          (fun p _ hnot=>by rw [Finsupp.notMem_support_iff.mp hnot,pow_zero]) |>.trans
          (Finset.prod_attach P (fun p=>p^n.1.factorization p)).symm
        rw [hp_eq,Nat.factorization_prod_pow_eq_self hn0]
       exact n.2 hmem
      rw [if_neg (not_le_of_gt hgt),LSeries.term_of_ne_zero hn0,Complex.cpow_one]
      exact (Complex.abs_re_le_norm _).trans (by rw [norm_div,Complex.norm_natCast])
   exact (hsc.norm.tsum_le_tsum hsub_le (hst.subtype _)).trans
    (Summable.tsum_subtype_le (fun n:ℕ => if n ≤ N then (0:ℝ) else ‖hCoef n‖/(n:ℝ))
     (imgᶜ : Set ℕ) (fun _=>by split_ifs <;> positivity) hst)
  exact lt_of_le_of_lt htail_le hN_lt
 have hM_dist : |∏ p∈P,∑ k∈Finset.range (M+1),(hCoef (p^k)/((p^k:ℕ):ℂ)).re -
  ∏ p∈P,locR p| < ε / 2:=by
  simpa [Metric.mem_ball,Real.dist_eq] using hM_close
 rw [hprod_eq] at hM_dist
 have h1:=(abs_lt.mp hdiff_H).1
 have h2:=(abs_lt.mp hM_dist).1
 linarith [hprod_ge]
lemma LSeriesSummable_fCoef {s:ℂ} (hs:1 < s.re):LSeriesSummable fCoef s:=by
 have h1:LSeriesSummable (1:ℕ → ℂ) s:=LSeriesSummable_one_iff.mpr hs
 have h111:=(h1.convolution (h1.convolution h1)).norm
 refine Summable.of_norm_bounded h111 fun n => ?_
 by_cases hn:n=0
 · simp [hn,LSeries.term_zero]
 · simp only [LSeries.term_of_ne_zero hn,norm_div]
   refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
   rw [← d3_eq_conv_ones hn,Complex.norm_natCast]
   by_cases hsq:Squarefree n
   ·
    have hrho_le:∀ d:ℕ,Squarefree d → rho d ≤ 3^d.primeFactors.card:=by
     intro d hd
     have hd_pos:0 < d:=Nat.pos_of_ne_zero hd.ne_zero
     induction d using Nat.strong_induction_on with
     | _ d ih =>
      by_cases h1d:d=1
      · subst h1d;simp [rho_one]
      · let p:=d.minFac
        have hp:p.Prime:=Nat.minFac_prime h1d
        have hpd:p ∣ d:=Nat.minFac_dvd d
        let q:=d/p
        have hmul:p*q=d:=Nat.mul_div_cancel' hpd
        have hcop:Nat.Coprime p q:=hp.coprime_iff_not_dvd.mpr fun hpq =>
         hp.not_isUnit (hd p (by rw [← hmul];exact mul_dvd_mul_left p hpq))
        have hq_sq:Squarefree q:=hd.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd)
        have hq_lt:q < d:=Nat.div_lt_self hd_pos hp.one_lt
        have hrho_p:rho p ≤ 3:=by
         by_cases h2:p=2;· rw [h2];simp [rho_two]
         by_cases h3:p=3;· rw [h3];simp [rho_three]
         have hm:p % 3=1∨p % 3=2:=by
          have:p % 3≠0:=fun h0=>h3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp
           (Nat.dvd_of_mod_eq_zero h0)).symm
          omega
         rcases hm with hm1 | hm2
         · by_cases hy:∃ y:ZMod p,y^3=2
           · rw [(rho_prime_mod3_eq1_iff hp hm1).1 hy]
           · rw [(rho_prime_mod3_eq1_iff hp hm1).2 hy];decide
         · rw [rho_prime_mod3_eq2 hp hm2 (by have:=hp.two_le;omega)];decide
        have hpf:d.primeFactors=insert p q.primeFactors:=by
         rw [← hmul,Nat.primeFactors_mul hp.ne_zero hq_sq.ne_zero,Nat.Prime.primeFactors hp];simp
        have hp_not:p∉q.primeFactors:=fun hmem =>
         hp.not_isUnit (hd p (by rw [← hmul];exact mul_dvd_mul_left p (Nat.mem_primeFactors.mp hmem).2.1))
        calc rho d=rho p*rho q:=by rw [← hmul,rho_mul_coprime hcop]
          _ ≤ 3*3^q.primeFactors.card:=Nat.mul_le_mul hrho_p (ih q hq_lt hq_sq (Nat.pos_of_ne_zero hq_sq.ne_zero))
          _ = 3^d.primeFactors.card:=by rw [hpf,Finset.card_insert_of_notMem hp_not,pow_succ']
    have hd3_eq:d3 n=3^n.primeFactors.card:=by
     unfold d3;rw [Finsupp.prod]
     have hterm:∀ p∈n.factorization.support,(n.factorization p+1)*(n.factorization p+2)/2=3:=by
      intro p hp
      have hpr:=(Nat.mem_primeFactors.mp (Nat.support_factorization n▸hp)).1
      have hpd:=(Nat.mem_primeFactors.mp (Nat.support_factorization n▸hp)).2.1
      have hge1:1 ≤ n.factorization p:=(hpr.dvd_iff_one_le_factorization hn).mp hpd
      have hlt2:n.factorization p < 2:=by
       by_contra h2;push Not at h2
       exact hpr.not_isUnit (hsq p ((pow_two p▸pow_dvd_pow p h2).trans (Nat.ordProj_dvd n p)))
      have heq1:n.factorization p=1:=by omega
      rw [heq1]
     rw [Finset.prod_congr rfl hterm,Finset.prod_const,Nat.support_factorization]
    have hmu:‖(moebius n:ℂ)‖ ≤ 1:=by
     rw [show (moebius n:ℂ)=((moebius n:ℤ):ℂ) by rfl,Complex.norm_intCast]
     exact_mod_cast abs_moebius_le_one
    calc ‖fCoef n‖=‖(moebius n:ℂ)‖*(rho n:ℝ):=by unfold fCoef;simp [norm_mul]
      _ ≤ 1*(rho n:ℝ):=mul_le_mul_of_nonneg_right hmu (Nat.cast_nonneg _)
      _ ≤ (3^n.primeFactors.card:ℝ):=by rw [one_mul];exact_mod_cast hrho_le n hsq
      _ = (d3 n:ℝ):=by exact_mod_cast hd3_eq.symm
   · simp [fCoef,moebius_eq_zero_of_not_squarefree hsq]
theorem LSeries_fCoef_eq_G {s:ℂ} (hs:1 < s.re):LSeries fCoef s=G s:=by
 have hprod:LSeries fCoef s*Phi s=H s:=by
  rw [← LSeries_cK_eq_Phi hs,
   ← LSeries_convolution' (LSeriesSummable_fCoef hs) (LSeriesSummable_cK hs)]
  rfl
 have hne:Phi s≠0:=(neg_logDeriv_Phi_eq_LSeries_LambdaK hs).1
 have hs1:s≠1:=fun h=>by subst h;simp at hs
 rw [G,Function.update_of_ne hs1];field_simp [hne];exact hprod
theorem Phi_residue:Tendsto (fun s:ℂ => (s-1)*Phi s) (𝓝[≠] 1) (𝓝 (Lchi 1)):=by
 have hL:Tendsto Lchi (𝓝[≠] 1) (𝓝 (Lchi 1)):=
  (Lchi_differentiableOn.differentiableAt
   ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp;norm_num))).continuousAt.tendsto.mono_left
   nhdsWithin_le_nhds
 simpa [Phi,mul_assoc] using riemannZeta_residue_one.mul hL
theorem deriv_G_one :
 deriv G 1=H 1/Lchi 1∧(deriv G 1).im=0∧0 < (deriv G 1).re:=by
 have hL_re:0 < (Lchi 1).re:=by linarith [Lchi_one_re_pos]
 have hL_im:(Lchi 1).im=0:=Lchi_one_im_zero
 have hL_ne:Lchi 1≠0:=fun h=>by rw [h] at hL_re;simp at hL_re
 have hH_re:0 < (H 1).re:=lt_of_lt_of_le (Real.exp_pos _) H_one_real_and_pos.2
 have hH_im:(H 1).im=0:=H_one_real_and_pos.1
 let Ψ : ℂ → ℂ:=Function.update (fun s=>(s-1)*Phi s) 1 (Lchi 1)
 have hΨ_cont1:ContinuousAt Ψ 1:=by
  rw [ContinuousAt,show Ψ 1=Lchi 1 by simp [Ψ],tendsto_iff_norm_sub_tendsto_zero]
  have hL':∀ ε > 0,∀ᶠ s in 𝓝 1,s≠1 → ‖(s-1)*Phi s-Lchi 1‖ < ε:=fun ε hε => by
   have:=Metric.tendsto_nhds.mp (tendsto_iff_norm_sub_tendsto_zero.mp Phi_residue) ε hε
   rw [eventually_nhdsWithin_iff] at this
   filter_upwards [this] with s hs hne
   simpa [Real.dist_eq,abs_of_nonneg (norm_nonneg _)] using hs hne
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hL' ε hε] with s hs
  by_cases h1:s=1
  · subst h1;simpa [Ψ] using hε
  · simpa [Ψ,Function.update_of_ne h1,Real.dist_eq,abs_of_nonneg (norm_nonneg _)] using hs h1
 have hH_at1:DifferentiableAt ℂ H 1:=
  H_differentiableOn.differentiableAt
   ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp;norm_num))
 have hG_lim:Tendsto (fun s:ℂ => (G s-G 1)/(s-1)) (𝓝[≠] 1) (𝓝 (H 1/Lchi 1)):=by
  have hG1:G 1=0:=Function.update_self 1 0 _
  have heq:∀ᶠ s:ℂ in 𝓝[≠] 1,(G s-G 1)/(s-1)=H s/((s-1)*Phi s):=by
   filter_upwards [self_mem_nhdsWithin] with s hs
   have hne:s≠1:=hs
   rw [hG1,sub_zero,G,Function.update_of_ne hne,div_div,mul_comm]
  have hlim:=hH_at1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.div Phi_residue hL_ne
  exact hlim.congr' (heq.mono fun _ h=>h.symm)
 have hd:HasDerivAt G (H 1/Lchi 1) 1:=by
  refine hasDerivAt_iff_tendsto_slope.mpr (hG_lim.congr fun s => ?_)
  rw [slope_def_field]
 have heq:deriv G 1=H 1/Lchi 1:=hd.deriv
 rw [heq]
 have hdiv_eq:H 1/Lchi 1=(((H 1).re/(Lchi 1).re:ℝ):ℂ):=by
  have hHc:H 1=((H 1).re:ℂ):=Complex.ext rfl (by simp [hH_im])
  have hLc:Lchi 1=((Lchi 1).re:ℂ):=Complex.ext rfl (by simp [hL_im])
  rw [hHc,hLc];push_cast;rfl
 rw [hdiv_eq]
 exact ⟨rfl,Complex.ofReal_im _,by rw [Complex.ofReal_re];exact div_pos hH_re hL_re⟩
end OMA.MO463137.Part3
end
noncomputable section
namespace OMA.MO463137.Part5
open Complex MeasureTheory Set Filter Topology ArithmeticFunction
open scoped BigOperators
open OMA.MO463137 OMA.MO463137.Perron OMA.MO463137.Part3
lemma harmonic_le_one_add_log {N:ℕ} (hN:1 ≤ N) :
 ∑ k∈Finset.Icc 1 N,(1:ℝ)/(k:ℝ) ≤ 1+Real.log (N:ℝ):=by
 induction N,hN using Nat.le_induction with
 | base=>simp
 | succ k hk ih =>
  rw [show Finset.Icc 1 (k+1)=insert (k+1) (Finset.Icc 1 k) by
   ext x;simp only [Finset.mem_Icc,Finset.mem_insert];omega,
   Finset.sum_insert (by simp)]
  have hk_pos:(0:ℝ) < k:=by exact_mod_cast (by omega:0 < k)
  have hstep:(1:ℝ)/((k+1:ℕ):ℝ) ≤ Real.log ((k+1:ℕ):ℝ)-Real.log (k:ℝ):=by
   have h1:Real.log ((k:ℝ)/((k+1:ℕ):ℝ)) ≤ (k:ℝ)/((k+1:ℕ):ℝ)-1:=
    Real.log_le_sub_one_of_pos (by positivity)
   rw [Real.log_div hk_pos.ne' (by positivity)] at h1
   have:(k:ℝ)/((k+1:ℕ):ℝ)-1=-(1/((k+1:ℕ):ℝ)):=by
    push_cast;field_simp [show (k:ℝ)+1≠0 by linarith];ring
   linarith
  linarith
def dr (r n:ℕ):ℕ:=
 match r with
 | 0=>if n=1 then 1 else 0
 | r+1=>∑ d∈n.divisors,dr r (n/d)
lemma sum_dr_div_le (r N:ℕ) (hN:1 ≤ N) :
 ∑ n∈Finset.Icc 1 N,(dr r n:ℝ)/(n:ℝ) ≤
  (∑ k∈Finset.Icc 1 N,(1:ℝ)/(k:ℝ))^r:=by
 induction r with
 | zero =>
  simp only [pow_zero]
  have:∑ n∈Finset.Icc 1 N,(dr 0 n:ℝ)/(n:ℝ)=1:=by
   rw [Finset.sum_eq_single 1]
   · simp [dr]
   · intro n _ hne;simp [dr,hne]
   · intro h;exact absurd (Finset.mem_Icc.mpr ⟨le_rfl,hN⟩) h
  linarith
 | succ r ih =>
  have hrew:∑ n∈Finset.Icc 1 N,(dr (r+1) n:ℝ)/(n:ℝ) =
   ∑ n∈Finset.Icc 1 N,∑ d∈n.divisors,(1:ℝ)/(d:ℝ)*((dr r (n/d):ℝ)/((n/d:ℕ):ℝ)):=by
   refine Finset.sum_congr rfl fun n hn => ?_
   have hn1:1 ≤ n:=(Finset.mem_Icc.mp hn).1
   rw [dr];push_cast;rw [Finset.sum_div]
   refine Finset.sum_congr rfl fun d hd => ?_
   have hdvd:=(Nat.mem_divisors.mp hd).1
   have hd_pos:0 < d:=Nat.pos_of_dvd_of_pos hdvd (by omega)
   have hq_pos:0 < n/d:=Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
   have hmul:(d:ℝ)*((n/d:ℕ):ℝ)=(n:ℝ):=by
    exact_mod_cast Nat.mul_div_cancel' hdvd
   rw [← hmul];field_simp [Nat.cast_ne_zero.mpr hd_pos.ne',Nat.cast_ne_zero.mpr hq_pos.ne']
  rw [hrew,pow_succ']
  let S:=(Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)
  have hprod_eq:(∑ k∈Finset.Icc 1 N,(1:ℝ)/(k:ℝ)) *
   (∑ m∈Finset.Icc 1 N,(dr r m:ℝ)/(m:ℝ)) =
   ∑ p∈S,(1:ℝ)/(p.1:ℝ)*((dr r p.2:ℝ)/(p.2:ℝ)):=by
   rw [Finset.sum_mul];simp_rw [Finset.mul_sum];rw [← Finset.sum_product']
  have hle:∑ n∈Finset.Icc 1 N,∑ d∈n.divisors,
   (1:ℝ)/(d:ℝ)*((dr r (n/d):ℝ)/((n/d:ℕ):ℝ)) ≤
   ∑ p∈S,(1:ℝ)/(p.1:ℝ)*((dr r p.2:ℝ)/(p.2:ℝ)):=by
   let T:Finset (Σ _n:ℕ,ℕ):=(Finset.Icc 1 N).sigma fun n=>n.divisors
   have hsig:∑ n∈Finset.Icc 1 N,∑ d∈n.divisors,
    (1:ℝ)/(d:ℝ)*((dr r (n/d):ℝ)/((n/d:ℕ):ℝ)) =
    ∑ x∈T,(1:ℝ)/(x.2:ℝ)*((dr r (x.1/x.2):ℝ)/((x.1/x.2:ℕ):ℝ)):=
    (Finset.sum_sigma (Finset.Icc 1 N) (fun n=>n.divisors)
     (fun x=>(1:ℝ)/(x.2:ℝ)*((dr r (x.1/x.2):ℝ)/((x.1/x.2:ℕ):ℝ)))).symm
   rw [hsig]
   let img:Finset (ℕ × ℕ):=T.image fun x=>(x.2,x.1/x.2)
   have hinj:Set.InjOn (fun x : Σ _n:ℕ,ℕ => (x.2,x.1/x.2)) (T:Set _):=by
    intro x hx y hy hxy
    have h1:x.2=y.2:=congr_arg Prod.fst hxy
    have h2:x.1/x.2=y.1/y.2:=congr_arg Prod.snd hxy
    have hx_dvd:x.2 ∣ x.1:=(Nat.mem_divisors.mp (Finset.mem_sigma.mp hx).2).1
    have hy_dvd:y.2 ∣ y.1:=(Nat.mem_divisors.mp (Finset.mem_sigma.mp hy).2).1
    have hx_eq:x.1=y.1:=by
     rw [← Nat.mul_div_cancel' hx_dvd,← Nat.mul_div_cancel' hy_dvd,h2,h1]
    exact Sigma.ext hx_eq (heq_of_eq h1)
   have hsub:img⊆S:=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨hn,hd⟩:=Finset.mem_sigma.mp hx
    obtain ⟨hn1,hnN⟩:=Finset.mem_Icc.mp hn
    obtain ⟨hdvd,_⟩:=Nat.mem_divisors.mp hd
    have hd_pos:0 < x.2:=Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hd_le:x.2 ≤ x.1:=Nat.le_of_dvd (by omega) hdvd
    have hq_pos:0 < x.1/x.2:=Nat.div_pos hd_le hd_pos
    have hq_le:x.1/x.2 ≤ x.1:=Nat.div_le_self _ _
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos,hd_le.trans hnN⟩,
     Finset.mem_Icc.mpr ⟨hq_pos,hq_le.trans hnN⟩⟩
   calc ∑ x∈T,(1:ℝ)/(x.2:ℝ)*((dr r (x.1/x.2):ℝ)/((x.1/x.2:ℕ):ℝ))
       = ∑ p∈img,(1:ℝ)/(p.1:ℝ)*((dr r p.2:ℝ)/(p.2:ℝ)):=by
           rw [Finset.sum_image hinj]
     _ ≤ ∑ p∈S,(1:ℝ)/(p.1:ℝ)*((dr r p.2:ℝ)/(p.2:ℝ)):=
           Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _=>by positivity
  exact hle.trans (hprod_eq.symm.trans_le (mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _=>by positivity)))
lemma pow_card_primeFactors_le_dr (r:ℕ) {d:ℕ} (hd:Squarefree d) :
 r^d.primeFactors.card ≤ dr r d:=by
 induction r generalizing d with
 | zero =>
  by_cases h1:d=1
  · subst h1;simp [dr]
  · have hne:d.primeFactors.Nonempty:=Nat.nonempty_primeFactors.mpr (by
     have h0:d≠0:=hd.ne_zero;omega)
    have hpos:0 < d.primeFactors.card:=hne.card_pos
    rw [zero_pow hpos.ne'];exact Nat.zero_le _
 | succ r ih =>
  have hd_pos:0 < d:=Nat.pos_of_ne_zero hd.ne_zero
  have hprod_pf:d.primeFactors.prod id=d:=by
   simpa using Nat.prod_primeFactors_of_squarefree hd
  have hpow_bin (s:Finset ℕ):(r+1)^s.card = ∑ t∈s.powerset,r^t.card:=by
   induction s using Finset.induction_on with
   | empty=>simp
   | @insert a s ha ihs =>
    rw [Finset.card_insert_of_notMem ha,pow_succ,Finset.powerset_insert,
     Finset.sum_union]
    · rw [Finset.sum_image]
      · have hsum:∑ t∈s.powerset,r^(insert a t).card =
         ∑ t∈s.powerset,r*r^t.card:=
         Finset.sum_congr rfl fun t ht=>by
          have hat:a∉t:=fun h=>ha (Finset.mem_powerset.mp ht h)
          rw [Finset.card_insert_of_notMem hat,pow_succ']
        rw [hsum,← Finset.mul_sum,← ihs];ring
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1:a∉t₁:=fun h=>ha (Finset.mem_powerset.mp ht₁ h)
        have h2:a∉t₂:=fun h=>ha (Finset.mem_powerset.mp ht₂ h)
        ext x
        by_cases hxa:x=a
        · subst hxa;simp [h1,h2]
        · have:=congr_arg (x∈·) heq;simpa [hxa] using this
    · refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
      obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp ht2
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))
  have hdiv_prod (t:Finset ℕ) (ht:t⊆d.primeFactors) :
   t.prod id ∣ d∧Squarefree (t.prod id)∧(t.prod id).primeFactors=t:=by
   have hdvd:t.prod id ∣ d:=by
    rw [← hprod_pf]
    exact Finset.prod_dvd_prod_of_subset t d.primeFactors id ht
   have hsq:Squarefree (t.prod id):=hd.squarefree_of_dvd hdvd
   have hpf:(t.prod id).primeFactors=t:=by
    ext p
    simp only [Nat.mem_primeFactors,id_eq]
    constructor
    · rintro ⟨hp,hpd,_⟩
      have:∃ q∈t,p ∣ q:=hp.prime.dvd_finset_prod_iff id |>.mp hpd
      obtain ⟨q,hqt,hpq⟩:=this
      have hqp:q.Prime:=(Nat.mem_primeFactors.mp (ht hqt)).1
      rwa [(Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq]
    · intro hpt
      have hp:=(Nat.mem_primeFactors.mp (ht hpt)).1
      exact ⟨hp,Finset.dvd_prod_of_mem id hpt,hsq.ne_zero⟩
   exact ⟨hdvd,hsq,hpf⟩
  unfold dr
  calc (r+1)^d.primeFactors.card
      = ∑ t∈d.primeFactors.powerset,r^t.card:=hpow_bin d.primeFactors
    _ ≤ ∑ t∈d.primeFactors.powerset,dr r (t.prod id):=by
        refine Finset.sum_le_sum fun t ht => ?_
        obtain ⟨_,hsq,hpf⟩:=hdiv_prod t (Finset.mem_powerset.mp ht)
        have:=ih hsq
        rwa [hpf] at this
    _ = ∑ e∈d.divisors,dr r e:=by
        refine Finset.sum_bij_ne_zero (fun t _ _=>t.prod id) ?_ ?_ ?_ ?_
        · intro t ht _
          exact Nat.mem_divisors.mpr ⟨(hdiv_prod t (Finset.mem_powerset.mp ht)).1,hd_pos.ne'⟩
        · intro t₁ ht₁ _ t₂ ht₂ _ heq
          have h1:=(hdiv_prod t₁ (Finset.mem_powerset.mp ht₁)).2.2
          have h2:=(hdiv_prod t₂ (Finset.mem_powerset.mp ht₂)).2.2
          rw [← h1,← h2,heq]
        · intro e he _
          have hed:e ∣ d:=(Nat.mem_divisors.mp he).1
          have he_sq:Squarefree e:=hd.squarefree_of_dvd hed
          have hsub:e.primeFactors⊆d.primeFactors:=fun p hp=>by
            obtain ⟨hpr,hpe,_⟩:=Nat.mem_primeFactors.mp hp
            exact Nat.mem_primeFactors.mpr ⟨hpr,hpe.trans hed,hd_pos.ne'⟩
          have he_eq:e.primeFactors.prod id=e:=by
            simpa using Nat.prod_primeFactors_of_squarefree he_sq
          exact ⟨e.primeFactors,Finset.mem_powerset.mpr hsub,by
            intro h0;exact absurd (by rwa [he_eq] at h0) (by assumption),he_eq⟩
        · intro _ _ _;rfl
    _ = ∑ e∈d.divisors,dr r (d/e):=by
        exact (Nat.sum_div_divisors d (dr r)).symm
lemma sum_sqfree_nine_omega_div_le {N:ℕ} (hN:1 ≤ N) :
 ∑ d∈Finset.Icc 1 N,(if Squarefree d then (9:ℝ)^d.primeFactors.card else 0)/(d:ℝ) ≤
  (1+Real.log (N:ℝ))^9:=by
 calc ∑ d∈Finset.Icc 1 N,(if Squarefree d then (9:ℝ)^d.primeFactors.card else 0)/(d:ℝ)
     ≤ ∑ d∈Finset.Icc 1 N,(dr 9 d:ℝ)/(d:ℝ):=by
         refine Finset.sum_le_sum fun d _ => ?_
         refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg d)
         split_ifs with hsq
         · exact_mod_cast pow_card_primeFactors_le_dr 9 hsq
         · exact Nat.cast_nonneg _
   _ ≤ (∑ k∈Finset.Icc 1 N,(1:ℝ)/(k:ℝ))^9:=sum_dr_div_le 9 N hN
   _ ≤ (1+Real.log (N:ℝ))^9:=
       pow_le_pow_left₀ (Finset.sum_nonneg fun _ _=>by positivity) (harmonic_le_one_add_log hN) 9
lemma rho_le_three_pow_omega {d:ℕ} (hd:Squarefree d) :
 rho d ≤ 3^d.primeFactors.card:=by
 have hd_pos:0 < d:=Nat.pos_of_ne_zero hd.ne_zero
 induction d using Nat.strong_induction_on with
 | _ d ih =>
  by_cases h1:d=1
  · subst h1;simp [rho_one]
  · let p:=d.minFac
    have hp:p.Prime:=Nat.minFac_prime h1
    have hpd:p ∣ d:=Nat.minFac_dvd d
    let q:=d/p
    have hmul:p*q=d:=Nat.mul_div_cancel' hpd
    have hcop:Nat.Coprime p q:=hp.coprime_iff_not_dvd.mpr fun hpq =>
     hp.not_isUnit (hd p (by rw [← hmul];exact mul_dvd_mul_left p hpq))
    have hq_sq:Squarefree q:=hd.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd)
    have hq_lt:q < d:=Nat.div_lt_self hd_pos hp.one_lt
    have hrho_p:rho p ≤ 3:=by
     by_cases h2:p=2;· rw [h2];simp [rho_two]
     by_cases h3:p=3;· rw [h3];simp [rho_three]
     have hm:p % 3=1∨p % 3=2:=by
      have:p % 3≠0:=fun h0=>h3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp
       (Nat.dvd_of_mod_eq_zero h0)).symm
      omega
     rcases hm with hm1 | hm2
     · by_cases hy:∃ y:ZMod p,y^3=2
       · rw [(rho_prime_mod3_eq1_iff hp hm1).1 hy]
       · rw [(rho_prime_mod3_eq1_iff hp hm1).2 hy];decide
     · rw [rho_prime_mod3_eq2 hp hm2 (by have:=hp.two_le;omega)];decide
    have hpf:d.primeFactors=insert p q.primeFactors:=by
     rw [← hmul,Nat.primeFactors_mul hp.ne_zero hq_sq.ne_zero,Nat.Prime.primeFactors hp];simp
    have hp_not:p∉q.primeFactors:=by
     intro hmem;have hqp:=(Nat.mem_primeFactors.mp hmem).2.1
     exact hp.not_isUnit (hd p (by rw [← hmul];exact mul_dvd_mul_left p hqp))
    calc rho d=rho p*rho q:=by rw [← hmul,rho_mul_coprime hcop]
      _ ≤ 3*3^q.primeFactors.card:=Nat.mul_le_mul hrho_p (ih q hq_lt hq_sq (Nat.pos_of_ne_zero hq_sq.ne_zero))
      _ = 3^(q.primeFactors.card+1):=by rw [pow_succ']
      _ = 3^d.primeFactors.card:=by rw [hpf,Finset.card_insert_of_notMem hp_not]
theorem smoothing_error_bound {M:ℕ} (hM:3 ≤ M) {h:ℝ} (hh0:0 < h) (hh1:h ≤ 1/2) :
 let X:ℝ:=(M:ℝ)
 let a (d:ℕ):ℝ:=-(moebius d:ℝ)*Real.log (d:ℝ)*((rho d:ℝ)/(d:ℝ))
 |∑' d:ℕ,a d*phiH h (X/(d:ℝ)) - ∑ d∈Finset.Icc 1 M,a d| ≤
  2*Real.sqrt h*(1+Real.log (2*X))^(5.5:ℝ):=by
 intro X a
 have hX_pos:0 < X:=Nat.cast_pos.mpr (by omega)
 have hexp_le2:Real.exp h ≤ 2:=by
  have:Real.exp (1/2:ℝ) ≤ 2:=by
   have h1:Real.exp 1 < 4:=lt_trans Real.exp_one_lt_d9 (by norm_num)
   have hsq:Real.exp (1/2:ℝ)^2=Real.exp 1:=by
    rw [← Real.exp_nat_mul];norm_num
   nlinarith [Real.exp_pos (1/2:ℝ)]
  exact (Real.exp_le_exp.mpr hh1).trans this
 let N:ℕ:=Nat.floor (X*Real.exp h)
 have hMN:M ≤ N:=Nat.le_floor (by nlinarith [Real.one_le_exp hh0.le])
 have hN_le:N ≤ 2*M:=by
  have:(N:ℝ) ≤ X*Real.exp h:=Nat.floor_le (by positivity)
  have:(N:ℝ) ≤ (2*M:ℕ):=by push_cast;nlinarith
  exact_mod_cast this
 have htsum_eq:∑' d:ℕ,a d*phiH h (X/(d:ℝ)) =
  ∑ d∈Finset.Icc 1 N,a d*phiH h (X/(d:ℝ)):=by
  refine tsum_eq_sum fun d hd => ?_
  by_cases hd0:d=0
  · subst hd0;simp [a]
  · have hgt:N < d:=by
     simp only [Finset.mem_Icc,not_and,not_le] at hd
     exact hd (by omega)
    have hd_gt:X*Real.exp h < (d:ℝ):=(Nat.floor_lt (by positivity)).mp hgt
    have hratio:X/(d:ℝ) < Real.exp (-h):=by
     rw [Real.exp_neg,div_lt_iff₀ (by exact_mod_cast (by omega:0 < d))]
     rw [show (Real.exp h)⁻¹ * (d:ℝ)=(d:ℝ)/Real.exp h by ring,
      lt_div_iff₀ (Real.exp_pos h)]
     exact hd_gt
    have hnot1:¬ (1 ≤ X/(d:ℝ)):=by
     have:Real.exp (-h) < 1:=Real.exp_lt_one_iff.mpr (by linarith)
     linarith
    have hphi0:phiH h (X/(d:ℝ))=0:=by
     unfold phiH;rw [if_neg hnot1,if_neg (not_le_of_gt hratio)]
    rw [hphi0,mul_zero]
 rw [htsum_eq]
 have hsplit:Finset.Icc 1 N=Finset.Icc 1 M∪Finset.Ioc M N:=by
  ext d;simp only [Finset.mem_Icc,Finset.mem_union,Finset.mem_Ioc];omega
 have hdisj:Disjoint (Finset.Icc 1 M) (Finset.Ioc M N):=
  Finset.disjoint_left.mpr fun d h1 h2=>by
   simp only [Finset.mem_Icc,Finset.mem_Ioc] at h1 h2;omega
 rw [hsplit,Finset.sum_union hdisj]
 have hfirst:∑ d∈Finset.Icc 1 M,a d*phiH h (X/(d:ℝ)) = ∑ d∈Finset.Icc 1 M,a d:=by
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨hd1,hdM⟩:=Finset.mem_Icc.mp hd
  have hge1:1 ≤ X/(d:ℝ):=(one_le_div (Nat.cast_pos.mpr hd1)).mpr (Nat.cast_le.mpr hdM)
  simp [phiH,hge1]
 rw [hfirst,add_sub_cancel_left]
 let S:=(Finset.Ioc M N).filter Squarefree
 have htri : |∑ d∈Finset.Ioc M N,a d*phiH h (X/(d:ℝ))| ≤
  Real.log (2*X) * ∑ d∈S,(3:ℝ)^d.primeFactors.card/(d:ℝ):=by
  calc |∑ d∈Finset.Ioc M N,a d*phiH h (X/(d:ℝ))|
      ≤ ∑ d∈Finset.Ioc M N,|a d*phiH h (X/(d:ℝ))|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d∈Finset.Ioc M N,
          if Squarefree d then Real.log (2*X)*((3:ℝ)^d.primeFactors.card/(d:ℝ)) else 0:=by
        refine Finset.sum_le_sum fun d hd => ?_
        obtain ⟨hdM,hdN⟩:=Finset.mem_Ioc.mp hd
        have hd_pos:0 < d:=by omega
        have hdR_pos:(0:ℝ) < d:=by exact_mod_cast hd_pos
        by_cases hsq:Squarefree d
        · rw [if_pos hsq,abs_mul]
          have hphi_nn:=phiH_nonneg hh0 (div_pos hX_pos hdR_pos)
          have hphi_le:=phiH_le_one hh0 (div_pos hX_pos hdR_pos)
          rw [abs_of_nonneg hphi_nn]
          have hmu : |(moebius d:ℝ)| ≤ 1:=by
            rw [show (moebius d:ℝ)=((moebius d:ℤ):ℝ) by rfl,← Int.cast_abs]
            exact_mod_cast abs_moebius_le_one
          have hlog_nn:0 ≤ Real.log (d:ℝ):=Real.log_nonneg (by exact_mod_cast (by omega:1 ≤ d))
          have hlog_le:Real.log (d:ℝ) ≤ Real.log (2*X):=
            Real.log_le_log hdR_pos (by
              have:(d:ℝ) ≤ ((2*M:ℕ):ℝ):=Nat.cast_le.mpr (hdN.trans hN_le)
              dsimp [X];push_cast at this;linarith)
          have hrho_le:(rho d:ℝ) ≤ (3:ℝ)^d.primeFactors.card:=by
            exact_mod_cast rho_le_three_pow_omega hsq
          calc |a d| * phiH h (X/(d:ℝ))
              ≤ |a d| * 1:=mul_le_mul_of_nonneg_left hphi_le (abs_nonneg _)
            _ = |(moebius d:ℝ)| * Real.log (d:ℝ)*((rho d:ℝ)/(d:ℝ)):=by
                simp [a,abs_mul,abs_neg,abs_of_nonneg hlog_nn,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hdR_pos.le)]
            _ ≤ 1*Real.log (2*X)*((3:ℝ)^d.primeFactors.card/(d:ℝ)):=by
                refine mul_le_mul (mul_le_mul hmu hlog_le hlog_nn zero_le_one)
                  (div_le_div_of_nonneg_right hrho_le hdR_pos.le) (by positivity) (by
                    have:(1:ℝ) ≤ M:=Nat.one_le_cast.mpr (by omega)
                    have:0 ≤ Real.log (2*X):=Real.log_nonneg (by dsimp [X];linarith)
                    linarith)
            _ = _:=by ring
        · rw [if_neg hsq]
          have hmu0:moebius d=0:=moebius_eq_zero_of_not_squarefree hsq
          simp [a,hmu0]
    _ = ∑ d∈S,Real.log (2*X)*((3:ℝ)^d.primeFactors.card/(d:ℝ)):=by
        rw [← Finset.sum_filter]
    _ = Real.log (2*X) * ∑ d∈S,(3:ℝ)^d.primeFactors.card/(d:ℝ):=by
        rw [← Finset.mul_sum]
 have hcs:(∑ d∈S,(3:ℝ)^d.primeFactors.card/(d:ℝ))^2 ≤
  (∑ d∈S,(9:ℝ)^d.primeFactors.card/(d:ℝ))*(∑ d∈S,(1:ℝ)/(d:ℝ)):=by
  have h:=Finset.sum_mul_sq_le_sq_mul_sq S
   (fun d=>(3:ℝ)^d.primeFactors.card/Real.sqrt (d:ℝ))
   (fun d=>1/Real.sqrt (d:ℝ))
  have hlhs:∑ d∈S,((3:ℝ)^d.primeFactors.card/Real.sqrt (d:ℝ))*(1/Real.sqrt (d:ℝ)) =
   ∑ d∈S,(3:ℝ)^d.primeFactors.card/(d:ℝ):=
   Finset.sum_congr rfl fun d _=>by
    rw [div_mul_div_comm,mul_one,Real.mul_self_sqrt (Nat.cast_nonneg d)]
  have hr1:∑ d∈S,((3:ℝ)^d.primeFactors.card/Real.sqrt (d:ℝ))^2 =
   ∑ d∈S,(9:ℝ)^d.primeFactors.card/(d:ℝ):=
   Finset.sum_congr rfl fun d _=>by
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg d),← pow_mul,mul_comm,pow_mul];norm_num
  have hr2:∑ d∈S,(1/Real.sqrt (d:ℝ))^2 = ∑ d∈S,(1:ℝ)/(d:ℝ):=
   Finset.sum_congr rfl fun d _=>by
    rw [div_pow,one_pow,Real.sq_sqrt (Nat.cast_nonneg d)]
  rwa [hlhs,hr1,hr2] at h
 have hf1:∑ d∈S,(9:ℝ)^d.primeFactors.card/(d:ℝ) ≤ (1+Real.log (2*X))^9:=by
  calc ∑ d∈S,(9:ℝ)^d.primeFactors.card/(d:ℝ)
      ≤ ∑ d∈Finset.Icc 1 (2*M),
          (if Squarefree d then (9:ℝ)^d.primeFactors.card else 0)/(d:ℝ):=by
          have hsub:S⊆Finset.Icc 1 (2*M):=fun d hd=>by
            obtain ⟨hdI,_⟩:=Finset.mem_filter.mp hd
            obtain ⟨hdM,hdN⟩:=Finset.mem_Ioc.mp hdI
            exact Finset.mem_Icc.mpr ⟨by omega,hdN.trans hN_le⟩
          calc _ = ∑ d∈S,(if Squarefree d then (9:ℝ)^d.primeFactors.card else 0)/(d:ℝ):=
                  Finset.sum_congr rfl fun d hd=>by rw [if_pos (Finset.mem_filter.mp hd).2]
            _ ≤ _:=Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _=>by split_ifs <;> positivity
    _ ≤ (1+Real.log ((2*M:ℕ):ℝ))^9:=sum_sqfree_nine_omega_div_le (by omega)
    _ = (1+Real.log (2*X))^9:=by push_cast;rfl
 have hf2:∑ d∈S,(1:ℝ)/(d:ℝ) ≤ h:=by
  have htele (k:ℕ) (hk:M ≤ k) :
   ∑ d∈Finset.Ioc M k,(1:ℝ)/(d:ℝ) ≤ Real.log (k:ℝ)-Real.log (M:ℝ):=by
   induction k,hk using Nat.le_induction with
   | base=>simp
   | succ k hk ih =>
    rw [show Finset.Ioc M (k+1)=insert (k+1) (Finset.Ioc M k) by
     ext x;simp only [Finset.mem_Ioc,Finset.mem_insert];omega,
     Finset.sum_insert (by simp)]
    have hk_pos:(0:ℝ) < k:=by exact_mod_cast (by omega:0 < k)
    have hstep:(1:ℝ)/((k+1:ℕ):ℝ) ≤ Real.log ((k+1:ℕ):ℝ)-Real.log (k:ℝ):=by
     have h1:=Real.log_le_sub_one_of_pos (div_pos hk_pos (by positivity:(0:ℝ) < (k+1:ℕ)))
     rw [Real.log_div hk_pos.ne' (by positivity)] at h1
     have:(k:ℝ)/((k+1:ℕ):ℝ)-1=-(1/((k+1:ℕ):ℝ)):=by
      push_cast;field_simp [show (k:ℝ)+1≠0 by linarith];ring
     linarith
    linarith
  calc ∑ d∈S,(1:ℝ)/(d:ℝ)
      ≤ ∑ d∈Finset.Ioc M N,(1:ℝ)/(d:ℝ):=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _=>by positivity
    _ ≤ Real.log (N:ℝ)-Real.log X:=htele N hMN
    _ ≤ Real.log (X*Real.exp h)-Real.log X:=by
          gcongr
          · exact_mod_cast (by omega:0 < N)
          · exact Nat.floor_le (by positivity)
    _ = h:=by rw [Real.log_mul hX_pos.ne' (Real.exp_pos h).ne',Real.log_exp];ring
 have hL_ge:1 ≤ 1+Real.log (2*X):=by
  have:(1:ℝ) ≤ M:=Nat.one_le_cast.mpr (by omega)
  linarith [Real.log_nonneg (by dsimp [X];linarith:(1:ℝ) ≤ 2*X)]
 have hcs_sqrt:∑ d∈S,(3:ℝ)^d.primeFactors.card/(d:ℝ) ≤
  Real.sqrt h*(1+Real.log (2*X))^(9/2:ℝ):=by
  have hprod_le:(∑ d∈S,(3:ℝ)^d.primeFactors.card/(d:ℝ))^2 ≤
   (Real.sqrt h*(1+Real.log (2*X))^(9/2:ℝ))^2:=by
   rw [mul_pow,Real.sq_sqrt hh0.le,← Real.rpow_natCast ((1+Real.log (2*X))^(9/2:ℝ)) 2,
    ← Real.rpow_mul (by linarith:0 ≤ 1+Real.log (2*X))]
   norm_num
   rw [mul_comm h]
   exact hcs.trans (mul_le_mul hf1 hf2 (Finset.sum_nonneg fun _ _=>by positivity) (by positivity))
  exact le_of_sq_le_sq hprod_le (by positivity)
 have hlog_le_1:Real.log (2*X) ≤ 1+Real.log (2*X):=by linarith
 calc |∑ d∈Finset.Ioc M N,a d*phiH h (X/(d:ℝ))|
     ≤ Real.log (2*X) * ∑ d∈S,(3:ℝ)^d.primeFactors.card/(d:ℝ):=htri
   _ ≤ (1+Real.log (2*X))*(Real.sqrt h*(1+Real.log (2*X))^(9/2:ℝ)):=
       mul_le_mul hlog_le_1 hcs_sqrt (Finset.sum_nonneg fun _ _=>by positivity) (by linarith)
   _ = Real.sqrt h*(1+Real.log (2*X))^(5.5:ℝ):=by
       rw [show (1+Real.log (2*X))*(Real.sqrt h*(1+Real.log (2*X))^(9/2:ℝ)) =
           Real.sqrt h*((1+Real.log (2*X))^(1:ℝ)*(1+Real.log (2*X))^(9/2:ℝ)) by
         rw [Real.rpow_one];ring,← Real.rpow_add (by linarith:0 < 1+Real.log (2*X))]
       norm_num
   _ ≤ 2*Real.sqrt h*(1+Real.log (2*X))^(5.5:ℝ):=by
       nlinarith [Real.sqrt_nonneg h,Real.rpow_nonneg (by linarith:0 ≤ 1+Real.log (2*X)) (5.5:ℝ)]
open OMA.MO463137.ZeroFree
lemma norm_fCoef_le_d3 (n:ℕ):‖fCoef n‖ ≤ (d3 n:ℝ):=by
 by_cases hn:n=0
 · subst hn;simp [fCoef,d3]
 by_cases hsq:Squarefree n
 · have hd3_eq:d3 n=3^n.primeFactors.card:=by
    unfold d3;rw [Finsupp.prod]
    have hterm:∀ p∈n.factorization.support,(n.factorization p+1)*(n.factorization p+2)/2=3:=by
     intro p hp
     have hpr:=(Nat.mem_primeFactors.mp (Nat.support_factorization n▸hp)).1
     have hpd:=(Nat.mem_primeFactors.mp (Nat.support_factorization n▸hp)).2.1
     have hge1:1 ≤ n.factorization p:=(hpr.dvd_iff_one_le_factorization hn).mp hpd
     have hlt2:n.factorization p < 2:=by
      by_contra h2;push Not at h2
      exact hpr.not_isUnit (hsq p ((pow_two p▸pow_dvd_pow p h2).trans (Nat.ordProj_dvd n p)))
     have heq1:n.factorization p=1:=by omega
     rw [heq1]
    rw [Finset.prod_congr rfl hterm,Finset.prod_const,Nat.support_factorization]
   have hmu:‖(moebius n:ℂ)‖ ≤ 1:=by
    rw [show (moebius n:ℂ)=((moebius n:ℤ):ℂ) by rfl,Complex.norm_intCast]
    exact_mod_cast abs_moebius_le_one
   calc ‖fCoef n‖=‖(moebius n:ℂ)‖*(rho n:ℝ):=by unfold fCoef;simp [norm_mul]
     _ ≤ 1*(rho n:ℝ):=mul_le_mul_of_nonneg_right hmu (Nat.cast_nonneg _)
     _ ≤ (3^n.primeFactors.card:ℝ):=by rw [one_mul];exact_mod_cast rho_le_three_pow_omega hsq
     _ = (d3 n:ℝ):=by exact_mod_cast hd3_eq.symm
 · simp [fCoef,moebius_eq_zero_of_not_squarefree hsq]
lemma hasDerivAt_LSeries_fCoef {s:ℂ} (hs:1 < s.re) :
 HasDerivAt (LSeries fCoef) (-LSeries (fun n=>fCoef n*((Real.log (n:ℝ):ℝ):ℂ)) s) s:=by
 let σ₀ : ℝ:=(1+s.re)/2
 let ε : ℝ:=(s.re-1)/2
 let δ : ℝ:=(σ₀ - 1)/2
 have hε : 0 < ε:=by dsimp [ε];linarith
 have hδ : 0 < δ:=by dsimp [δ,σ₀];linarith
 have hlog_bd (n:ℕ) (hn:1 ≤ n):Real.log (n:ℝ) ≤ (1 / δ)*(n:ℝ) ^ δ:=by
  have hnpos:(0:ℝ) < n:=by exact_mod_cast hn
  have h1:=Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnpos δ)
  rw [Real.log_rpow hnpos] at h1
  calc Real.log (n:ℝ)=(1 / δ)*(δ * Real.log (n:ℝ)):=by field_simp [hδ.ne']
    _ ≤ (1 / δ)*(n:ℝ) ^ δ:=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
 have hsum_u:Summable (fun n:ℕ => if n=0 then (0:ℝ) else
  (1 / δ)*((d3 n:ℝ)/(n:ℝ)^(σ₀ - δ))):=by
  have hs1:1 < σ₀ - δ:=by dsimp [δ,σ₀];linarith
  have h1:LSeriesSummable (1:ℕ → ℂ) ((σ₀ - δ : ℝ):ℂ):=
   LSeriesSummable_one_iff.mpr (by simpa using hs1)
  refine ((h1.convolution (h1.convolution h1)).norm.mul_left (1 / δ)).congr fun n => ?_
  by_cases hn:n=0
  · simp [hn,LSeries.term_zero]
  · simp only [if_neg hn,LSeries.term_of_ne_zero hn,norm_div,
     Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
     Complex.ofReal_re,← d3_eq_conv_ones hn,Complex.norm_natCast]
 have h:=hasDerivAt_tsum_of_isPreconnected (𝕜:=ℂ)
  (g:=fun n w=>LSeries.term fCoef w n)
  (g':=fun n w=>-LSeries.term (fun k=>fCoef k*((Real.log (k:ℝ):ℝ):ℂ)) w n)
  (u:=fun n=>if n=0 then (0:ℝ) else (1 / δ)*((d3 n:ℝ)/(n:ℝ)^(σ₀ - δ)))
  (t:=Metric.ball s ε)
  hsum_u Metric.isOpen_ball (convex_ball s ε).isPreconnected
  (fun n w _=>by
   by_cases hn:n=0
   · subst hn
     have heq0:(fun z:ℂ => LSeries.term fCoef z 0)=fun _=>(0:ℂ):=
      funext fun z=>LSeries.term_zero fCoef z
     rw [heq0,LSeries.term_zero,neg_zero];exact hasDerivAt_const w (0:ℂ)
   · have hnpos:(0:ℝ) < n:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
     have hd:HasDerivAt (fun z:ℂ => (n:ℂ)^(-z))
      (-(n:ℂ)^(-w)*Complex.log (n:ℂ)) w:=
      ((hasDerivAt_id w).neg.const_cpow (c:=(n:ℂ)) (Or.inl (Nat.cast_ne_zero.mpr hn))).congr_deriv (by simp [mul_comm])
     refine (hd.const_mul (fCoef n) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun z=>by
       dsimp only;rw [LSeries.term_of_ne_zero hn,div_eq_mul_inv,← Complex.cpow_neg])).congr_deriv ?_
     rw [LSeries.term_of_ne_zero hn,div_eq_mul_inv,← Complex.cpow_neg,
      show Complex.log (n:ℂ)=((Real.log (n:ℝ):ℝ):ℂ) by
       rw [← Complex.ofReal_natCast,Complex.ofReal_log hnpos.le]];ring)
  (fun n w hw=>by
   by_cases hn:n=0
   · simp [hn,LSeries.term_zero]
   · have hnpos:(0:ℝ) < n:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
     have hw_re : σ₀ ≤ w.re:=by
      have hd:‖w-s‖ < ε:=by simpa [Metric.mem_ball,dist_eq_norm] using hw
      have h1:=(abs_le.mp (Complex.abs_re_le_norm (w-s))).1
      rw [Complex.sub_re] at h1;dsimp [σ₀,ε] at *;linarith
     simp only [if_neg hn,norm_neg,LSeries.term_of_ne_zero hn,norm_div,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn))),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
     calc ‖fCoef n‖*Real.log (n:ℝ)/(n:ℝ)^w.re
         ≤ (d3 n:ℝ)*((1 / δ)*(n:ℝ) ^ δ)/(n:ℝ) ^ σ₀:=
           div_le_div₀ (by positivity)
             (mul_le_mul (norm_fCoef_le_d3 n) (hlog_bd n (Nat.pos_of_ne_zero hn))
               (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn))) (Nat.cast_nonneg _))
             (Real.rpow_pos_of_pos hnpos _)
             (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)) hw_re)
       _ = (1 / δ)*((d3 n:ℝ)/(n:ℝ)^(σ₀ - δ)):=by
           rw [Real.rpow_sub hnpos];field_simp [hnpos.ne',(Real.rpow_pos_of_pos hnpos _).ne'])
  (Metric.mem_ball_self hε) (LSeriesSummable_fCoef hs) (Metric.mem_ball_self hε)
 rwa [tsum_neg] at h
lemma deriv_G_eq_tsum {s:ℂ} (hs:1 < s.re) :
 let a (d:ℕ):ℝ:=-(moebius d:ℝ)*Real.log (d:ℝ)*((rho d:ℝ)/(d:ℝ))
 deriv G s = ∑' d:ℕ,if d=0 then (0:ℂ) else (a d:ℂ)/(d:ℂ)^(s-1):=by
 intro a
 have hev:G =ᶠ[𝓝 s] LSeries fCoef:=by
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
  exact (LSeries_fCoef_eq_G hw).symm
 rw [((hasDerivAt_LSeries_fCoef hs).congr_of_eventuallyEq hev).deriv]
 unfold LSeries;rw [← tsum_neg]
 refine tsum_congr fun d => ?_
 by_cases hd:d=0
 · simp [hd,LSeries.term_zero]
 · simp only [if_neg hd,LSeries.term_of_ne_zero hd,fCoef,a]
   have hd_ne:(d:ℂ)≠0:=Nat.cast_ne_zero.mpr hd
   rw [show (d:ℂ)^s=(d:ℂ)*(d:ℂ)^(s-1) by
    conv_rhs=>rw [show (d:ℂ)*(d:ℂ)^(s-1)=(d:ℂ)^(1:ℂ)*(d:ℂ)^(s-1) by simp]
    rw [← Complex.cpow_add _ _ hd_ne];congr 1;ring]
   push_cast;field_simp [hd_ne,Complex.cpow_ne_zero_iff.mpr (Or.inl hd_ne)]
lemma norm_deriv_G_right_le {c t:ℝ} (hc:0 < c) (hc1:c ≤ 1/2) :
 ‖deriv G ((1+c:ℝ)+(t:ℂ)*I)‖ ≤ 108/c^4:=by
 have hs:1 < ((1+c:ℝ)+(t:ℂ)*I).re:=by simp;linarith
 rw [deriv_G_eq_tsum hs]
 have hlog_bd (d:ℕ) (hd:1 ≤ d):Real.log (d:ℝ) ≤ (2/c)*(d:ℝ)^(c/2):=by
  have hd_pos:(0:ℝ) < d:=by exact_mod_cast hd
  have h1:=Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd_pos (c/2))
  rw [Real.log_rpow hd_pos] at h1
  calc Real.log (d:ℝ)=(2/c)*((c/2)*Real.log (d:ℝ)):=by field_simp [hc.ne']
    _ ≤ (2/c)*(d:ℝ)^(c/2):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
 have hσ : 1 < 1+c/2:=by linarith
 have h1:LSeriesSummable (1:ℕ → ℂ) ((1+c/2:ℝ):ℂ):=
  LSeriesSummable_one_iff.mpr (by simpa using hσ)
 have hsum_d3:Summable (fun d:ℕ => (d3 d:ℝ)/(d:ℝ)^(1+c/2)):=
  (h1.convolution (h1.convolution h1)).norm.congr fun d=>by
   by_cases hd:d=0
   · simp [hd,LSeries.term_zero,d3,Real.zero_rpow (by linarith:(1+c/2:ℝ)≠0)]
   · simp only [LSeries.term_of_ne_zero hd,norm_div,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hd),
      Complex.ofReal_re,← d3_eq_conv_ones hd,Complex.norm_natCast]
 have hterm_bd (d:ℕ) :
  ‖if d=0 then (0:ℂ) else ((-(moebius d:ℝ)*Real.log (d:ℝ)*((rho d:ℝ)/(d:ℝ)):ℝ):ℂ) /
   (d:ℂ)^(((1+c:ℝ)+(t:ℂ)*I)-1)‖ ≤
  (2/c)*((d3 d:ℝ)/(d:ℝ)^(1+c/2)):=by
  by_cases hd:d=0
  · simp [hd];positivity
  · have hd_pos:(0:ℝ) < d:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hre:(((1+c:ℝ)+(t:ℂ)*I)-1).re=c:=by simp
    rw [if_neg hd,norm_div,Complex.norm_real,Real.norm_eq_abs,
     Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hd),hre]
    have hf:=norm_fCoef_le_d3 d
    have habs : |-(moebius d:ℝ)*Real.log (d:ℝ)*((rho d:ℝ)/(d:ℝ))| =
     ‖fCoef d‖*Real.log (d:ℝ)/(d:ℝ):=by
     have h1:‖fCoef d‖ = |(moebius d:ℝ)| * (rho d:ℝ):=by
      unfold fCoef
      rw [norm_mul,show (moebius d:ℂ)=((moebius d:ℝ):ℂ) by push_cast;rfl,
       Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
     have hl:0 ≤ Real.log (d:ℝ):=Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd))
     rw [h1,abs_mul,abs_mul,abs_neg,abs_of_nonneg hl,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hd_pos.le)];ring
    rw [habs]
    calc ‖fCoef d‖*Real.log (d:ℝ)/(d:ℝ)/(d:ℝ)^c
        ≤ (d3 d:ℝ)*((2/c)*(d:ℝ)^(c/2))/(d:ℝ)/(d:ℝ)^c:=by
            gcongr
            · exact hlog_bd d (Nat.pos_of_ne_zero hd)
      _ = (2/c)*((d3 d:ℝ)/(d:ℝ)^(1+c/2)):=by
            rw [show (1+c/2:ℝ)=1+c-c/2 by ring,Real.rpow_sub hd_pos,
                Real.rpow_add hd_pos,Real.rpow_one]
            field_simp [hd_pos.ne',(Real.rpow_pos_of_pos hd_pos c).ne',
              (Real.rpow_pos_of_pos hd_pos (c/2)).ne']
 have hd3_cube:∑' d:ℕ,(d3 d:ℝ)/(d:ℝ)^(1+c/2) ≤ (1+2/c)^3:=by
  have hC:LSeries (fun n=>(d3 n:ℂ)) ((1+c/2:ℝ):ℂ) =
   (LSeries (1:ℕ → ℂ) ((1+c/2:ℝ):ℂ))^3:=by
   have hcongr:LSeries (fun n=>(d3 n:ℂ)) ((1+c/2:ℝ):ℂ) =
    LSeries (LSeries.convolution (1:ℕ → ℂ) (LSeries.convolution 1 1)) ((1+c/2:ℝ):ℂ):=by
    unfold LSeries;refine tsum_congr fun n => ?_
    by_cases hn:n=0;· simp [hn,LSeries.term_zero]
    · simp only [LSeries.term_of_ne_zero hn,d3_eq_conv_ones hn]
   rw [hcongr,LSeries_convolution' h1 (h1.convolution h1),LSeries_convolution' h1 h1];ring
  have hre:=congr_arg Complex.re hC
  have hsC:LSeriesSummable (fun n=>(d3 n:ℂ)) ((1+c/2:ℝ):ℂ):=
   (h1.convolution (h1.convolution h1)).congr fun n=>by
    by_cases hn:n=0;· simp [hn,LSeries.term_zero]
    · simp [LSeries.term_of_ne_zero hn,d3_eq_conv_ones hn]
  have hlhs:(LSeries (fun n=>(d3 n:ℂ)) ((1+c/2:ℝ):ℂ)).re =
   ∑' n:ℕ,(d3 n:ℝ)/(n:ℝ)^(1+c/2):=by
   unfold LSeries;rw [Complex.re_tsum hsC]
   refine tsum_congr fun n => ?_
   by_cases hn:n=0
   · subst hn;simp [LSeries.term_zero,Real.zero_rpow (by linarith:(1+c/2:ℝ)≠0)]
   · rw [LSeries.term_of_ne_zero hn,← Complex.ofReal_natCast (d3 n),← Complex.ofReal_natCast n,
      ← Complex.ofReal_cpow (Nat.cast_nonneg n),← Complex.ofReal_div,Complex.ofReal_re]
  have hrhs:LSeries (1:ℕ → ℂ) ((1+c/2:ℝ):ℂ) =
   ((∑' n:ℕ,if n=0 then (0:ℝ) else 1/(n:ℝ)^(1+c/2):ℝ):ℂ):=by
   rw [Complex.ofReal_tsum];unfold LSeries;refine tsum_congr fun n => ?_
   by_cases hn:n=0;· simp [hn,LSeries.term_zero]
   · simp only [LSeries.term_of_ne_zero hn,Pi.one_apply,if_neg hn]
     rw [← Complex.ofReal_natCast n,← Complex.ofReal_cpow (Nat.cast_nonneg n),
      ← Complex.ofReal_one,← Complex.ofReal_div]
  rw [hlhs,hrhs,← Complex.ofReal_pow,Complex.ofReal_re] at hre
  rw [hre]
  have hz:=zeta_real_le hσ
  rw [show 1+c/2-1=c/2 by ring,show 1/(c/2)=2/c by field_simp [hc.ne']] at hz
  exact pow_le_pow_left₀ (tsum_nonneg fun _=>by split_ifs <;> positivity) hz 3
 calc _ ≤ ∑' d:ℕ,(2/c)*((d3 d:ℝ)/(d:ℝ)^(1+c/2)):=
       (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hterm_bd (hsum_d3.mul_left _))).trans
         ((Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hterm_bd (hsum_d3.mul_left _)).tsum_le_tsum hterm_bd (hsum_d3.mul_left _))
   _ = (2/c) * ∑' d:ℕ,(d3 d:ℝ)/(d:ℝ)^(1+c/2):=tsum_mul_left
   _ ≤ (2/c)*(1+2/c)^3:=mul_le_mul_of_nonneg_left hd3_cube (by positivity)
   _ ≤ (2/c)*(3/c)^3:=by
       gcongr;have:(1:ℝ) ≤ 1/c:=(one_le_div hc).mpr (by linarith)
       rw [show (3:ℝ)/c=1/c+2/c by ring];linarith
   _ = 54/c^4:=by field_simp [hc.ne'];ring
   _ ≤ 108/c^4:=by gcongr;norm_num
lemma smooth_sum_eq_perron {M:ℕ} (hM:1 ≤ M) {c h:ℝ} (hc:0 < c) (hh:0 < h) :
 let X:ℝ:=(M:ℝ)
 let a (d:ℕ):ℝ:=-(moebius d:ℝ)*Real.log (d:ℝ)*((rho d:ℝ)/(d:ℝ))
 ((∑' d:ℕ,a d*phiH h (X/(d:ℝ)):ℝ):ℂ) =
  (1/(2*Real.pi:ℂ)) *
   ∫ t:ℝ,deriv G ((1+c:ℝ)+(t:ℂ)*I)*(X:ℂ)^((c:ℂ)+(t:ℂ)*I) *
    Kh h ((c:ℂ)+(t:ℂ)*I):=by
 intro X a
 have hX_pos:0 < X:=Nat.cast_pos.mpr hM
 let term (d:ℕ) (t:ℝ):ℂ:=
  if d=0 then 0 else (a d:ℂ)*((X/(d:ℝ):ℝ):ℂ)^((c:ℂ)+(t:ℂ)*I) *
   Kh h ((c:ℂ)+(t:ℂ)*I)
 have hsum_a:Summable (fun d:ℕ => if d=0 then (0:ℝ) else |a d| / (d:ℝ)^c):=by
  have hσ : 1 < 1+c/2:=by linarith
  have h1:LSeriesSummable (1:ℕ → ℂ) ((1+c/2:ℝ):ℂ):=
   LSeriesSummable_one_iff.mpr (by simpa using hσ)
  have hsum_d3:Summable (fun d:ℕ => (2/c)*((d3 d:ℝ)/(d:ℝ)^(1+c/2))):=
   ((h1.convolution (h1.convolution h1)).norm.mul_left (2/c)).congr fun d=>by
    by_cases hd:d=0
    · simp [hd,LSeries.term_zero,d3,Real.zero_rpow (by linarith:(1+c/2:ℝ)≠0)]
    · simp only [LSeries.term_of_ne_zero hd,norm_div,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hd),
       Complex.ofReal_re,← d3_eq_conv_ones hd,Complex.norm_natCast]
  refine Summable.of_nonneg_of_le (fun d=>by split_ifs <;> positivity) (fun d => ?_) hsum_d3
  by_cases hd:d=0
  · simp [hd];positivity
  · rw [if_neg hd]
    have hd_pos:(0:ℝ) < d:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hlog_bd:Real.log (d:ℝ) ≤ (2/c)*(d:ℝ)^(c/2):=by
     have h1':=Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hd_pos (c/2))
     rw [Real.log_rpow hd_pos] at h1'
     calc Real.log (d:ℝ)=(2/c)*((c/2)*Real.log (d:ℝ)):=by field_simp [hc.ne']
       _ ≤ (2/c)*(d:ℝ)^(c/2):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hfc : |a d| = ‖fCoef d‖*Real.log (d:ℝ)/(d:ℝ):=by
     have h1':‖fCoef d‖ = |(moebius d:ℝ)| * (rho d:ℝ):=by
      unfold fCoef
      rw [norm_mul,show (moebius d:ℂ)=((moebius d:ℝ):ℂ) by push_cast;rfl,
       Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
     have hl:0 ≤ Real.log (d:ℝ):=Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd))
     rw [h1'];dsimp [a];rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hl,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hd_pos.le)];ring
    rw [hfc]
    calc ‖fCoef d‖*Real.log (d:ℝ)/(d:ℝ)/(d:ℝ)^c
        ≤ (d3 d:ℝ)*((2/c)*(d:ℝ)^(c/2))/(d:ℝ)/(d:ℝ)^c:=by
            gcongr;exact norm_fCoef_le_d3 d
      _ = (2/c)*((d3 d:ℝ)/(d:ℝ)^(1+c/2)):=by
            rw [show (1+c/2:ℝ)=1+c-c/2 by ring,Real.rpow_sub hd_pos,
                Real.rpow_add hd_pos,Real.rpow_one]
            field_simp [hd_pos.ne',(Real.rpow_pos_of_pos hd_pos c).ne',
              (Real.rpow_pos_of_pos hd_pos (c/2)).ne']
 have hKh_int:Integrable (fun t:ℝ => ‖Kh h ((c:ℂ)+(t:ℂ)*I)‖) volume:=by
  refine ((integrable_inv_sq_add hc).const_mul ((Real.exp (h*c)+1)/h)).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    refine Continuous.norm ?_
    unfold Kh
    refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne')
     (pow_ne_zero 2 fun h0=>by have:=congr_arg Complex.re h0;simp at this;linarith)
  · filter_upwards with t
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h1:=norm_Kh_le_of_re_le hh (z:=(c:ℂ)+(t:ℂ)*I) (c:=c) (by simp)
    rw [show (Real.exp (h*c)+1)/(h*‖(c:ℂ)+(t:ℂ)*I‖^2) =
     (Real.exp (h*c)+1)/h*(1/‖(c:ℂ)+(t:ℂ)*I‖^2) by ring,
     norm_inv_sq_le] at h1
    exact h1
 have hterm_int (d:ℕ):Integrable (term d) volume:=by
  by_cases hd:d=0
  · simp [term,hd]
  · have hd_pos:(0:ℝ) < d:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    refine (hKh_int.const_mul (|a d| * (X/(d:ℝ))^c)).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      have heq:term d=fun t:ℝ => (a d:ℂ)*((X/(d:ℝ):ℝ):ℂ)^((c:ℂ)+(t:ℂ)*I) *
       Kh h ((c:ℂ)+(t:ℂ)*I):=funext fun t=>if_neg hd
      rw [heq]
      refine (continuous_const.mul (Continuous.congr (Continuous.cexp (by fun_prop:Continuous fun t:ℝ =>
       Complex.log ((X/(d:ℝ):ℝ):ℂ)*((c:ℂ)+(t:ℂ)*I)))
       fun t=>(Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hX_pos hd_pos).ne') _).symm)).mul ?_
      unfold Kh
      refine Continuous.div (by fun_prop) (by fun_prop) fun t =>
       mul_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne')
        (pow_ne_zero 2 fun h0=>by have:=congr_arg Complex.re h0;simp at this;linarith)
    · filter_upwards with t
      simp only [term,if_neg hd,norm_mul,Complex.norm_real,Real.norm_eq_abs,
       Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hX_pos hd_pos)]
      rw [show ((c:ℂ)+(t:ℂ)*I).re=c by simp]
 have htsum_int:Summable (fun d:ℕ => ∫ t:ℝ,‖term d t‖):=by
  let IK:ℝ:=∫ t:ℝ,‖Kh h ((c:ℂ)+(t:ℂ)*I)‖
  refine (hsum_a.mul_left (X^c*IK)).congr fun d => ?_
  by_cases hd:d=0
  · simp [term,hd]
  · have hd_pos:(0:ℝ) < d:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    simp only [term,if_neg hd,norm_mul,Complex.norm_real,Real.norm_eq_abs,
     Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hX_pos hd_pos),
     Real.div_rpow hX_pos.le hd_pos.le]
    simp_rw [show ∀ t:ℝ,((c:ℂ)+(t:ℂ)*I).re=c by intro t;simp]
    rw [integral_const_mul];ring
 have hswap:∫ t:ℝ,∑' d:ℕ,term d t = ∑' d:ℕ,∫ t:ℝ,term d t:=
  integral_tsum (fun d=>(hterm_int d).aestronglyMeasurable) (by
   have:∑' d:ℕ,∫⁻ t:ℝ,‖term d t‖ₑ =
    ENNReal.ofReal (∑' d:ℕ,∫ t:ℝ,‖term d t‖):=by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>integral_nonneg fun _=>norm_nonneg _) htsum_int]
    refine tsum_congr fun d => ?_
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hterm_int d)]
   rw [this];exact ENNReal.ofReal_ne_top)
 have hpt (t:ℝ) :
  deriv G ((1+c:ℝ)+(t:ℂ)*I)*(X:ℂ)^((c:ℂ)+(t:ℂ)*I) *
   Kh h ((c:ℂ)+(t:ℂ)*I) = ∑' d:ℕ,term d t:=by
  have hs:1 < ((1+c:ℝ)+(t:ℂ)*I).re:=by simp;linarith
  rw [deriv_G_eq_tsum hs,← tsum_mul_right,← tsum_mul_right]
  refine tsum_congr fun d => ?_
  by_cases hd:d=0
  · simp [term,hd]
  · have hd_pos:(0:ℝ) < d:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    simp only [term,if_neg hd]
    have hsub:((1+c:ℝ)+(t:ℂ)*I)-1=(c:ℂ)+(t:ℂ)*I:=by push_cast;ring
    rw [hsub,show ((X/(d:ℝ):ℝ):ℂ)^((c:ℂ)+(t:ℂ)*I) =
     (X:ℂ)^((c:ℂ)+(t:ℂ)*I)/(d:ℂ)^((c:ℂ)+(t:ℂ)*I) by
     rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hX_pos hd_pos).ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX_pos.ne'),
      Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hd),
      ← Complex.ofReal_log (div_pos hX_pos hd_pos).le,
      Real.log_div hX_pos.ne' hd_pos.ne',Complex.ofReal_sub,
      ← Complex.ofReal_log hX_pos.le,
      ← Complex.ofReal_natCast,← Complex.ofReal_log hd_pos.le,
      sub_mul,Complex.exp_sub]]
    ring
 simp_rw [hpt]
 rw [hswap,← tsum_mul_left]
 rw [Complex.ofReal_tsum]
 refine tsum_congr fun d => ?_
 by_cases hd:d=0
 · simp [term,hd,a]
 · have hd_pos:(0:ℝ) < d:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
   have hteq:term d=fun t:ℝ => (a d:ℂ) *
    (((X/(d:ℝ):ℝ):ℂ)^((c:ℂ)+(t:ℂ)*I)*Kh h ((c:ℂ)+(t:ℂ)*I)):=
    funext fun t=>by simp [term,hd,mul_assoc]
   rw [hteq,integral_const_mul,
    show (1/(2*Real.pi:ℂ))*((a d:ℂ) * ∫ t:ℝ,_) =
     (a d:ℂ)*((1/(2*Real.pi:ℂ)) * ∫ t:ℝ,_) by ring,
    mellin_Kh hc hh (div_pos hX_pos hd_pos),Complex.ofReal_mul]
private lemma isOpen_zf (c₀ : ℝ) :
 IsOpen {s:ℂ | 1-c₀ / Real.log (|s.im| + 2) < s.re}:=
 isOpen_lt
  (continuous_const.sub (continuous_const.div
   (Real.continuousOn_log.comp_continuous
    (Complex.continuous_im.abs.add continuous_const)
    (fun s=>(by linarith [abs_nonneg s.im] : |s.im| + 2≠0)))
   (fun s=>(Real.log_pos (by linarith [abs_nonneg s.im])).ne')))
  Complex.continuous_re
lemma phi_zero_free_and_inv_bound :
 ∃ c₀ C:ℝ,0 < c₀∧c₀ ≤ 1/16∧0 < C ∧
  (∀ s:ℂ,1-c₀ / Real.log (|s.im| + 2) ≤ s.re → s≠1 → Phi s≠0) ∧
  (∀ s:ℂ,1-c₀ / (8*Real.log (|s.im| + 2)) ≤ s.re → s.re ≤ 2 → ‖s-1‖ ≥ 1/2 →
   ‖1/Phi s‖ ≤ C*(Real.log (|s.im| + 2))^3):=by
 have hdiff:DifferentiableOn ℂ Phi {s:ℂ | 1/2 < s.re∧s≠1}:=by
  intro s hs
  exact ((differentiableAt_riemannZeta hs.2).mul
   (Lchi_differentiableOn.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs.1))).differentiableWithinAt
 have hgrow:∃ A₁ : ℝ,0 < A₁∧∀ s:ℂ,3/5 ≤ s.re → ‖s-1‖ ≥ 1/2 →
  ‖Phi s‖ ≤ A₁ * (‖s‖+1)^2:=by
  obtain ⟨C₁,hC₁,hζ⟩:=OMA.MO463137.Analytic.riemannZeta_bound_half
  obtain ⟨C₂,hC₂,hL⟩:=Lchi_bound
  refine ⟨C₁ * C₂,mul_pos hC₁ hC₂,fun s hs hn => ?_⟩
  unfold Phi;rw [norm_mul]
  calc ‖riemannZeta s‖*‖Lchi s‖
      ≤ (C₁ * (‖s‖+1))*(C₂ * (‖s‖+1)):=
        mul_le_mul (hζ s (by linarith) hn) (hL s hs) (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ * (‖s‖+1)^2:=by ring
 have hres:∃ L₀ : ℂ,L₀≠0∧Tendsto (fun s:ℂ => (s-1)*Phi s) (𝓝[≠] 1) (𝓝 L₀):=
  ⟨Lchi 1,fun h=>by have:=Lchi_one_re_pos;rw [h] at this;simp at this;linarith,Phi_residue⟩
 exact zero_free_and_inv_bound hdiff hgrow
  (fun _ hs=>neg_logDeriv_Phi_eq_LSeries_LambdaK hs) LambdaK_bounds
  ⟨27,by norm_num,fun _ hs h3=>(inv_Phi_bound hs h3).2⟩ hres
lemma G_differentiableOn {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀16:c₀ ≤ 1/16)
 (hzf:∀ s:ℂ,1-c₀ / Real.log (|s.im| + 2) ≤ s.re → s≠1 → Phi s≠0) :
 DifferentiableOn ℂ G {s:ℂ | 1-c₀ / Real.log (|s.im| + 2) < s.re}:=by
 let U:Set ℂ:={s:ℂ | 1-c₀ / Real.log (|s.im| + 2) < s.re}
 have hU_open:IsOpen U:=isOpen_zf c₀
 have hre_half (s:ℂ) (hs:s∈U):1/2 < s.re:=by
  have hL:1/2 ≤ Real.log (|s.im| + 2):=by
   have:=Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im]:(2:ℝ) ≤ |s.im| + 2)
   linarith [Real.log_two_gt_d9]
  have hdiv:c₀ / Real.log (|s.im| + 2) ≤ 1/8:=by
   rw [div_le_div_iff₀ (by linarith) (by norm_num)];linarith
  exact lt_trans (by linarith) hs
 have hdiff_ne:∀ s∈U,s≠1 → DifferentiableAt ℂ G s:=by
  intro s hs hne
  have hU':U∩{1}ᶜ∈𝓝 s:=(hU_open.inter isOpen_ne).mem_nhds ⟨hs,hne⟩
  have hH:DifferentiableAt ℂ H s:=
   H_differentiableOn.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (hre_half s hs))
  have hP:DifferentiableAt ℂ Phi s:=
   (differentiableAt_riemannZeta hne).mul
    (Lchi_differentiableOn.differentiableAt
     ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (hre_half s hs)))
  have hG_at:=hH.div hP (hzf s hs.le hne)
  exact hG_at.congr_of_eventuallyEq
   (Filter.eventually_of_mem (isOpen_ne.mem_nhds hne) fun w hw=>by
    rw [G,Function.update_of_ne (show w≠1 from hw)];rfl)
 have h1_in:(1:ℂ)∈U:=by
  simp only [U,Set.mem_setOf_eq,Complex.one_re,Complex.one_im,abs_zero,zero_add]
  linarith [div_pos hc₀ (Real.log_pos (by norm_num:(1:ℝ) < 2))]
 have hdiff_at1:DifferentiableAt ℂ G 1:=by
  have ⟨_,_,_⟩:=deriv_G_one
  have hL_ne:Lchi 1≠0:=fun h=>by have:=Lchi_one_re_pos;rw [h] at this;simp at this;linarith
  have hH_at1:DifferentiableAt ℂ H 1:=
   H_differentiableOn.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp;norm_num))
  have hG_lim:Tendsto (slope G 1) (𝓝[≠] 1) (𝓝 (H 1/Lchi 1)):=by
   have heq:∀ᶠ s:ℂ in 𝓝[≠] 1,slope G 1 s=H s/((s-1)*Phi s):=by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne:s≠1:=hs
    have hG1:G 1=0:=Function.update_self 1 0 _
    rw [slope_def_field,hG1,sub_zero,G,Function.update_of_ne hne,div_div,mul_comm]
   exact ((hH_at1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div Phi_residue hL_ne).congr'
    (heq.mono fun _ h=>h.symm)
  exact (hasDerivAt_iff_tendsto_slope.mpr hG_lim).differentiableAt
 intro s hs
 by_cases h1:s=1
 · subst h1;exact hdiff_at1.differentiableWithinAt
 · exact (hdiff_ne s hs h1).differentiableWithinAt
lemma norm_deriv_G_rect_bound :
 ∃ c₀ C_dG:ℝ,0 < c₀∧c₀ ≤ 1/16∧0 < C_dG ∧
  (∀ s:ℂ,1-c₀ / Real.log (|s.im| + 2) ≤ s.re → s≠1 → Phi s≠0) ∧
  (∀ T:ℝ,3 ≤ T → ∀ z:ℂ,
   -c₀ / (32*Real.log (T+3)) ≤ z.re → z.re ≤ 1/2 → |z.im| ≤ T →
   ‖deriv G (1+z)‖ ≤ C_dG*(Real.log (T+3))^4):=by
 obtain ⟨c₀,C_inv,hc₀,hc₀16,hCinv_pos,hzf,hinv⟩:=phi_zero_free_and_inv_bound
 obtain ⟨M_H,hMH_pos,hMH⟩:=H_bound
 have hG_diff:=G_differentiableOn hc₀ hc₀16 hzf
 let K:Set ℂ:=Metric.closedBall 1 (1/2)∩{w:ℂ | 1-c₀ / (8*Real.log (|w.im| + 2)) ≤ w.re}
 have hK_comp:IsCompact K:=(isCompact_closedBall 1 (1/2)).of_isClosed_subset
  (Metric.isClosed_closedBall.inter (isClosed_le
   (continuous_const.sub (continuous_const.div
    (continuous_const.mul (Real.continuousOn_log.comp_continuous
     (Complex.continuous_im.abs.add continuous_const)
     (fun w=>(by linarith [abs_nonneg w.im] : |w.im| + 2≠0))))
    (fun w=>(mul_pos (by norm_num) (Real.log_pos (by linarith [abs_nonneg w.im]))).ne')))
   Complex.continuous_re))
  Set.inter_subset_left
 have hK_sub:K⊆{s:ℂ | 1-c₀ / Real.log (|s.im| + 2) < s.re}:=by
  intro w hw
  have hL:0 < Real.log (|w.im| + 2):=Real.log_pos (by linarith [abs_nonneg w.im])
  have hlt:c₀ / (8*Real.log (|w.im| + 2)) < c₀ / Real.log (|w.im| + 2):=
   div_lt_div_of_pos_left hc₀ hL (by linarith)
  exact lt_of_lt_of_le (sub_lt_sub_left hlt 1) hw.2
 obtain ⟨M₁,hM₁⟩:=hK_comp.exists_bound_of_continuousOn (hG_diff.continuousOn.mono hK_sub)
 have hlog_eq:∀ s:ℂ,1-c₀ / (8*Real.log (|s.im| + 2)) ≤ s.re → 0 < Real.log (|s.im| + 2):=
  fun s _=>Real.log_pos (by linarith [abs_nonneg s.im])
 have hL_ge2 (w:ℂ):Real.log 2 ≤ Real.log (|w.im| + 2):=
  Real.log_le_log (by norm_num) (by linarith [abs_nonneg w.im])
 have hlog2_pos:0 < Real.log 2:=Real.log_pos (by norm_num)
 let C_G:ℝ:=max (M_H*C_inv) (max 1 M₁ / (Real.log 2)^3)
 have hCG_pos:0 < C_G:=lt_of_lt_of_le (mul_pos hMH_pos hCinv_pos) (le_max_left _ _)
 have hG_bd (w:ℂ) (hre:1-c₀ / (8*Real.log (|w.im| + 2)) ≤ w.re) (hre2:w.re ≤ 2) :
  ‖G w‖ ≤ C_G*(Real.log (|w.im| + 2))^3:=by
  have hL_ge:Real.log 2 ≤ Real.log (|w.im| + 2):=
   Real.log_le_log (by norm_num) (by linarith [abs_nonneg w.im])
  by_cases hn:1/2 ≤ ‖w-1‖
  · have hne1:w≠1:=fun h=>by subst h;simp at hn;norm_num at hn
    have h35:3/5 ≤ w.re:=by
     have hL12:1/2 ≤ Real.log (|w.im| + 2):=by linarith [Real.log_two_gt_d9]
     have:c₀ / (8*Real.log (|w.im| + 2)) ≤ 1/64:=by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)];linarith
     linarith
    rw [G,Function.update_of_ne hne1,div_eq_mul_one_div,norm_mul]
    calc ‖H w‖*‖1/Phi w‖
        ≤ M_H*(C_inv*(Real.log (|w.im| + 2))^3):=
          mul_le_mul (hMH w h35) (hinv w hre hre2 hn) (norm_nonneg _) hMH_pos.le
      _ = M_H*C_inv*(Real.log (|w.im| + 2))^3:=by ring
      _ ≤ C_G*(Real.log (|w.im| + 2))^3:=
          mul_le_mul_of_nonneg_right (le_max_left _ _)
            (pow_nonneg (Real.log_pos (by linarith [abs_nonneg w.im])).le 3)
  · push Not at hn
    have hwK:w∈K:=⟨by rw [Metric.mem_closedBall,dist_eq_norm];exact hn.le,hre⟩
    have hb:‖G w‖ ≤ max 1 M₁:=(hM₁ w hwK).trans (le_max_right _ _)
    have heq:max 1 M₁ = (max 1 M₁ / (Real.log 2)^3)*(Real.log 2)^3:=
     (div_mul_cancel₀ _ (pow_ne_zero 3 hlog2_pos.ne')).symm
    exact (hb.trans_eq heq).trans
     (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ hlog2_pos.le hL_ge 3)
      (pow_nonneg hlog2_pos.le 3) hCG_pos.le)
 refine ⟨c₀,32*C_G/c₀,hc₀,hc₀16,by positivity,hzf,fun T hT z hz1 hz2 hz_im => ?_⟩
 let r:ℝ:=c₀ / (32*Real.log (T+3))
 have hLT_pos:0 < Real.log (T+3):=Real.log_pos (by linarith)
 have hLT_ge1:1 ≤ Real.log (T+3):=by
  rw [show (1:ℝ)=Real.log (Real.exp 1) by rw [Real.log_exp]]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
 have hr_pos:0 < r:=by positivity
 have hr_le:r ≤ 1/2:=by
  dsimp [r];rw [div_le_div_iff₀ (by linarith) (by norm_num)];linarith
 have hball_sub:∀ w∈Metric.closedBall (1+z) r,
  1-c₀ / (8*Real.log (|w.im| + 2)) ≤ w.re∧w.re ≤ 2 ∧
  Real.log (|w.im| + 2) ≤ Real.log (T+3):=by
  intro w hw
  rw [Metric.mem_closedBall,dist_eq_norm] at hw
  have hre_d:=(abs_le.mp ((Complex.abs_re_le_norm _).trans hw)).1
  have hre_u:=(abs_le.mp ((Complex.abs_re_le_norm _).trans hw)).2
  have him_d:=(abs_le.mp ((Complex.abs_im_le_norm _).trans hw)).2
  rw [Complex.sub_re,Complex.add_re,Complex.one_re] at hre_d hre_u
  have him_le : |w.im| ≤ T+1:=by
   have htri:=abs_add_le (w.im-(1+z).im) (1+z).im
   rw [sub_add_cancel,Complex.add_im,Complex.one_im,zero_add] at htri
   have him_abs:=(Complex.abs_im_le_norm (w-(1+z))).trans hw
   rw [Complex.sub_im,Complex.add_im,Complex.one_im,zero_add] at him_abs
   have him_abs' : |w.im-(1+z).im| ≤ r:=by simpa [Complex.sub_im] using him_abs
   linarith
  have hL_le:Real.log (|w.im| + 2) ≤ Real.log (T+3):=
   Real.log_le_log (by linarith [abs_nonneg w.im]) (by linarith)
  have hL_pos:0 < Real.log (|w.im| + 2):=Real.log_pos (by linarith [abs_nonneg w.im])
  refine ⟨?_,by linarith,hL_le⟩
  have h1:c₀ / (8*Real.log (T+3)) ≤ c₀ / (8*Real.log (|w.im| + 2)):=
   div_le_div_of_nonneg_left hc₀.le (by linarith) (by linarith)
  have h2:c₀ / (32*Real.log (T+3))+r=c₀ / (16*Real.log (T+3)):=by
   dsimp [r];ring
  have h3:c₀ / (16*Real.log (T+3)) ≤ c₀ / (8*Real.log (T+3)):=
   div_le_div_of_nonneg_left hc₀.le (by linarith) (by linarith)
  have h4:c₀ / (32*Real.log (T+3))+r ≤ c₀ / (8*Real.log (|w.im| + 2)):=
   h2.le.trans (h3.trans h1)
  have hz1':-(c₀ / (32*Real.log (T+3))) ≤ z.re:=by rwa [← neg_div]
  linarith [hre_d,hz1',h4]
 have hdiff_ball:DiffContOnCl ℂ G (Metric.ball (1+z) r):=by
  refine (hG_diff.mono fun w hw => ?_).diffContOnCl
  rw [closure_ball (1+z) hr_pos.ne'] at hw
  obtain ⟨hre,_,_⟩:=hball_sub w hw
  have hLw:0 < Real.log (|w.im| + 2):=Real.log_pos (by linarith [abs_nonneg w.im])
  exact lt_of_lt_of_le (sub_lt_sub_left (div_lt_div_of_pos_left hc₀ hLw (by linarith)) 1) hre
 have hcauchy:‖deriv G (1+z)‖ ≤ (C_G*(Real.log (T+3))^3)/r:=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos hdiff_ball fun w hw=>by
   obtain ⟨hre,hre2,hL_le⟩:=hball_sub w (Metric.sphere_subset_closedBall hw)
   exact (hG_bd w hre hre2).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.log_pos (by linarith [abs_nonneg w.im])).le hL_le 3) hCG_pos.le)
 calc ‖deriv G (1+z)‖ ≤ (C_G*(Real.log (T+3))^3)/r:=hcauchy
   _ = 32*C_G/c₀ * (Real.log (T+3))^4:=by
       dsimp [r];field_simp [hc₀.ne',hLT_pos.ne']
private lemma norm_Kh_tail_bd {h c t:ℝ} (hh:0 < h) (hhc:Real.exp (h*c)+1 ≤ 3)
 (ht:t≠0):‖Kh h ((c:ℂ)+(t:ℂ)*I)‖ ≤ 3/h*(1/t^2):=by
 have hK:=norm_Kh_le_of_re_le hh (z:=(c:ℂ)+(t:ℂ)*I) (c:=c) (by simp)
 have hrew:(Real.exp (h*c)+1)/(h*‖(c:ℂ)+(t:ℂ)*I‖^2) =
  (Real.exp (h*c)+1)/h*(1/‖(c:ℂ)+(t:ℂ)*I‖^2):=by ring
 rw [hrew,norm_inv_sq_le] at hK
 have ht_pos:0 < t^2:=by positivity
 exact hK.trans (mul_le_mul (div_le_div_of_nonneg_right hhc hh.le)
  (div_le_div_of_nonneg_left zero_le_one ht_pos (by nlinarith [sq_nonneg c]))
  (by positivity) (by positivity))
private lemma tail_integral_bound {X c h T L:ℝ} (hX_pos:0 < X) (hc_pos:0 < c) (hc_le:c ≤ 1/2)
 (hh_pos:0 < h) (hT_ge3:3 ≤ T) (hXc:X^c=Real.exp 1) (hc_eq:c=1/L)
 (hhc_le:Real.exp (h*c)+1 ≤ 3)
 (hF_int:Integrable (fun t:ℝ =>
  deriv G (1+((c:ℂ)+(t:ℂ)*I))*(X:ℂ)^((c:ℂ)+(t:ℂ)*I) *
   Kh h ((c:ℂ)+(t:ℂ)*I)) volume) :
 ‖(1/(2*Real.pi:ℂ)) * ∫ t in (Set.Icc (-T) T)ᶜ,
  deriv G (1+((c:ℂ)+(t:ℂ)*I))*(X:ℂ)^((c:ℂ)+(t:ℂ)*I) *
   Kh h ((c:ℂ)+(t:ℂ)*I)‖ ≤
 (1/(2*Real.pi))*(6*108*Real.exp 1*L^(4:ℝ)/(h*T)):=by
 let F (t:ℝ):ℂ:=deriv G (1+((c:ℂ)+(t:ℂ)*I)) *
  (X:ℂ)^((c:ℂ)+(t:ℂ)*I)*Kh h ((c:ℂ)+(t:ℂ)*I)
 have hT0:0 < T:=lt_of_lt_of_le (by norm_num) hT_ge3
 have hcompl_eq:(Set.Icc (-T) T)ᶜ = Set.Iio (-T)∪Set.Ioi T:=by
  ext t;simp only [Set.mem_compl_iff,Set.mem_Icc,Set.mem_union,Set.mem_Iio,Set.mem_Ioi]
  exact ⟨fun h=>by by_cases h1:t < -T;exact Or.inl h1;exact Or.inr (lt_of_not_ge fun h2=>h ⟨not_lt.mp h1,h2⟩),
   fun h ⟨h1,h2⟩=>h.elim (fun hlt=>by linarith) (fun hgt=>by linarith)⟩
 have hi1:IntegrableOn (fun t:ℝ => 1/t^2) (Set.Ioi T) volume:=
  (integrableOn_Ioi_rpow_of_lt (by norm_num:(-2:ℝ) < -1) hT0).congr_fun
   (fun t ht=>by
    dsimp only
    rw [Real.rpow_neg (by linarith [Set.mem_Ioi.mp ht]),show (2:ℝ)=((2:ℕ):ℝ) by norm_num,
     Real.rpow_natCast,one_div])
   measurableSet_Ioi
 have hi2:IntegrableOn (fun t:ℝ => 1/t^2) (Set.Iio (-T)) volume:=by
  have:=hi1.comp_neg;simpa using this
 have hmaj_int:IntegrableOn (fun t:ℝ => (108*Real.exp 1*L^(4:ℝ)*3/h)*(1/t^2))
  (Set.Icc (-T) T)ᶜ volume:=by
  rw [hcompl_eq];exact (hi2.union hi1).const_mul _
 have htail_val:∫ t in (Set.Icc (-T) T)ᶜ,(1/t^2:ℝ)=2/T:=by
  have hdisj:Disjoint (Set.Iio (-T)) (Set.Ioi T):=
   Set.disjoint_left.mpr fun t h1 h2=>by linarith [Set.mem_Iio.mp h1,Set.mem_Ioi.mp h2]
  have hIoi:∫ t in Set.Ioi T,(1/t^2:ℝ)=1/T:=by
   have hm:=integral_Ioi_rpow_of_lt (by norm_num:(-2:ℝ) < -1) hT0
   have hcongr:∫ t in Set.Ioi T,(1/t^2:ℝ) = ∫ t in Set.Ioi T,t^(-2:ℝ):=
    setIntegral_congr_fun measurableSet_Ioi fun t ht=>by
     rw [Real.rpow_neg (by linarith [Set.mem_Ioi.mp ht]),show (2:ℝ)=((2:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,one_div]
   rw [hcongr,hm,show (-2:ℝ)+1=-1 by norm_num,Real.rpow_neg_one];field_simp [hT0.ne']
  have hIio:∫ t in Set.Iio (-T),(1/t^2:ℝ)=1/T:=by
   have h1:∫ t in Set.Iio (-T),(1/t^2:ℝ) = ∫ t in Set.Ioi T,(1/(-t)^2:ℝ):=by
    rw [← integral_Iic_eq_integral_Iio,← integral_comp_neg_Ioi]
   rw [h1];simpa using hIoi
  rw [hcompl_eq,setIntegral_union hdisj measurableSet_Ioi hi2 hi1,hIio,hIoi];ring
 have hpt_bd:∀ t∈(Set.Icc (-T) T)ᶜ,
  ‖F t‖ ≤ (108*Real.exp 1*L^(4:ℝ)*3/h)*(1/t^2):=by
  intro t ht
  have hT_lt:T < |t|:=by
   rw [hcompl_eq] at ht
   rcases ht with hlt | hgt
   · rw [abs_of_neg (lt_trans hlt (neg_lt_zero.mpr hT0))];exact lt_neg_of_lt_neg hlt
   · rw [abs_of_pos (lt_trans hT0 hgt)];exact hgt
  have ht_ne:t≠0:=fun h0=>by rw [h0,abs_zero] at hT_lt;linarith
  dsimp [F]
  have harg:(1:ℂ)+((c:ℂ)+(t:ℂ)*I)=((1+c:ℝ):ℂ)+(t:ℂ)*I:=by
   rw [Complex.ofReal_add,Complex.ofReal_one,add_assoc]
  have hre_ct:((c:ℂ)+(t:ℂ)*I).re=c:=by simp
  rw [norm_mul,norm_mul,harg,Complex.norm_cpow_eq_rpow_re_of_pos hX_pos,hre_ct,hXc]
  have hc4:108/c^4=108*L^(4:ℝ):=by
   rw [hc_eq,one_div,inv_pow,div_inv_eq_mul,← Real.rpow_natCast];norm_num
  have hK':=norm_Kh_tail_bd (h:=h) (c:=c) (t:=t) hh_pos hhc_le ht_ne
  calc _ ≤ (108/c^4)*Real.exp 1*(3/h*(1/t^2)):=
        mul_le_mul (mul_le_mul_of_nonneg_right (norm_deriv_G_right_le hc_pos hc_le) (Real.exp_pos 1).le)
          hK' (norm_nonneg _) (by positivity)
    _ = (108*Real.exp 1*L^(4:ℝ)*3/h)*(1/t^2):=by rw [hc4];ring
 rw [norm_mul,show ‖(1/(2*Real.pi:ℂ))‖=1/(2*Real.pi) by
  rw [norm_div,norm_one,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]]
 calc (1/(2*Real.pi))*‖∫ t in (Set.Icc (-T) T)ᶜ,F t‖
     ≤ (1/(2*Real.pi)) * ∫ t in (Set.Icc (-T) T)ᶜ,‖F t‖:=by
         gcongr;exact norm_integral_le_integral_norm _
   _ ≤ (1/(2*Real.pi)) * ∫ t in (Set.Icc (-T) T)ᶜ,(108*Real.exp 1*L^(4:ℝ)*3/h)*(1/t^2):=
         mul_le_mul_of_nonneg_left
           (setIntegral_mono_on hF_int.norm.integrableOn hmaj_int measurableSet_Icc.compl hpt_bd)
           (by positivity)
   _ = (1/(2*Real.pi))*(6*108*Real.exp 1*L^(4:ℝ)/(h*T)):=by
         rw [integral_const_mul,htail_val];ring
private lemma contour_shift_bound {X c h T δ c₀ C_dG c_main:ℝ}
 (hX_pos:0 < X) (hX_ge1:1 ≤ X)
 (hc_pos:0 < c) (hc_le:c ≤ 1/2)
 (hh_pos:0 < h) (hT_ge3:3 ≤ T)
 (hδ_pos:0 < δ) (hδ_le : δ ≤ 1/2)
 (hδ_eq : δ = c₀ / (32*Real.log (T+3)))
 (hc₀ : 0 < c₀) (hLT_pos:0 < Real.log (T+3))
 (hXc:X^c=Real.exp 1)
 (hhc_le:Real.exp (h*c)+1 ≤ 3)
 (hG_diff:DifferentiableOn ℂ G {s:ℂ | 1-c₀ / Real.log (|s.im| + 2) < s.re})
 (hdG_bd:∀ T':ℝ,3 ≤ T' → ∀ z:ℂ,
  -c₀ / (32*Real.log (T'+3)) ≤ z.re → z.re ≤ 1/2 → |z.im| ≤ T' →
  ‖deriv G (1+z)‖ ≤ C_dG*(Real.log (T'+3))^4)
 (hCdG_pos:0 < C_dG)
 (hleft_bd:(1/(2*Real.pi))*(X^(-δ)*C_dG*(Real.log (T+3))^4 *
  (2*Real.pi/(h * δ))) ≤ c_main/8)
 (hhor_bd:(1/(2*Real.pi))*(2*Real.exp 1*C_dG*(Real.log (T+3))^4*3 /
  (h*T^2)) ≤ c_main/8) :
 ‖(1/(2*Real.pi:ℂ))*(∫ t in (-T)..T,
  deriv G (1+((c:ℂ)+(t:ℂ)*I))*(X:ℂ)^((c:ℂ)+(t:ℂ)*I) *
  Kh h ((c:ℂ)+(t:ℂ)*I))-deriv G 1‖ ≤ c_main/8+c_main/8:=by
 let F (z:ℂ):ℂ:=deriv G (1+z)*(X:ℂ)^z*Kh h z
 change ‖(1/(2*Real.pi:ℂ))*(∫ t in (-T)..T,F ((c:ℂ)+(t:ℂ)*I))-deriv G 1‖ ≤ _
 let rect:=Set.uIcc (-δ) c ×ℂ Set.uIcc (-T) T
 have hrect_sub:∀ z∈rect,(1+z)∈{s:ℂ | 1-c₀ / Real.log (|s.im| + 2) < s.re}:=by
  intro z hz
  change z.re∈Set.uIcc (-δ) c∧z.im∈Set.uIcc (-T) T at hz
  rw [Set.uIcc_of_le (by linarith),Set.uIcc_of_le (by linarith)] at hz
  have hL_le:Real.log (|(1+z).im| + 2) ≤ Real.log (T+3):=by
   simp only [Complex.add_im,Complex.one_im,zero_add]
   exact Real.log_le_log (by linarith [abs_nonneg z.im]) (by linarith [abs_le.mpr hz.2])
  have hL_pos:0 < Real.log (|(1+z).im| + 2):=Real.log_pos (by linarith [abs_nonneg (1+z).im])
  simp only [Set.mem_setOf_eq,Complex.add_re,Complex.one_re]
  have hlt : δ < c₀ / Real.log (|(1+z).im| + 2):=by
   calc δ = c₀ / (32*Real.log (T+3)):=hδ_eq
     _ < c₀ / Real.log (T+3):=div_lt_div_of_pos_left hc₀ hLT_pos (by linarith)
     _ ≤ c₀ / Real.log (|(1+z).im| + 2):=div_le_div_of_nonneg_left hc₀.le hL_pos hL_le
  linarith [hz.1.1]
 have hU_open:=isOpen_zf c₀
 have hF_diff:∀ z∈rect,z≠0 → DifferentiableAt ℂ F z:=fun z hz hnz=>by
  have hdG:DifferentiableAt ℂ (fun w=>deriv G (1+w)) z:=
   ((hG_diff.analyticOnNhd hU_open (1+z) (hrect_sub z hz)).deriv.differentiableAt).comp z
    (differentiableAt_id.const_add 1)
  have hX_d:DifferentiableAt ℂ (fun w:ℂ => (X:ℂ)^w) z:=
   differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX_pos.ne'))
  have hK_d:DifferentiableAt ℂ (Kh h) z:=by
   unfold Kh
   exact ((Complex.differentiableAt_exp.comp z (differentiableAt_id.const_mul _)).sub
    (differentiableAt_const 1)).div ((differentiableAt_pow 2).const_mul _)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hh_pos.ne') (pow_ne_zero 2 hnz))
  exact (hdG.mul hX_d).mul hK_d
 let k₁ : ℂ → ℂ:=fun w=>dslope (fun u=>Complex.exp ((h:ℂ)*u)) 0 w/(h:ℂ)
 let g₁ : ℂ → ℂ:=fun w=>deriv G (1+w)*(X:ℂ)^w*k₁ w
 let f_rem:ℂ → ℂ:=dslope g₁ 0
 have hk₁_diff:Differentiable ℂ k₁:=by
  refine Differentiable.div_const ?_ _
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr
   (Complex.differentiable_exp.comp (differentiable_id.const_mul _)).differentiableOn
 have hk₁_0:k₁ 0=1:=by
  have hd:HasDerivAt (fun u:ℂ => Complex.exp ((h:ℂ)*u)) (h:ℂ) 0:=
   ((Complex.hasDerivAt_exp ((h:ℂ)*0)).comp 0
    (by simpa using (hasDerivAt_id (0:ℂ)).const_mul (h:ℂ))).congr_deriv (by simp)
  simp only [k₁,dslope_same,hd.deriv,div_self (Complex.ofReal_ne_zero.mpr hh_pos.ne')]
 have hg₁_0:g₁ 0=deriv G 1:=by simp [g₁,hk₁_0]
 have hfrem_diff:DifferentiableOn ℂ f_rem rect:=by
  intro z hz
  have hV_open:IsOpen {w:ℂ | 1+w∈{s:ℂ | 1-c₀ / Real.log (|s.im| + 2) < s.re}}:=
   hU_open.preimage (continuous_const.add continuous_id)
  have hV_diff:DifferentiableOn ℂ g₁ {w:ℂ | 1+w∈{s:ℂ | 1-c₀ / Real.log (|s.im| + 2) < s.re}}:=by
   intro w hw
   have hdG:DifferentiableAt ℂ (fun u=>deriv G (1+u)) w:=
    ((hG_diff.analyticOnNhd hU_open (1+w) hw).deriv.differentiableAt).comp w
     (differentiableAt_id.const_add 1)
   have hX_d:DifferentiableAt ℂ (fun u:ℂ => (X:ℂ)^u) w:=
    differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX_pos.ne'))
   exact ((hdG.mul hX_d).mul (hk₁_diff w)).differentiableWithinAt
  have h0_mem:(0:ℂ)∈{w:ℂ | 1+w∈{s:ℂ | 1-c₀ / Real.log (|s.im| + 2) < s.re}}:=by
   simp only [Set.mem_setOf_eq,add_zero,Complex.one_re,Complex.one_im,abs_zero,zero_add]
   linarith [div_pos hc₀ (Real.log_pos (by norm_num:(1:ℝ) < 2))]
  exact (((Complex.differentiableOn_dslope (hV_open.mem_nhds h0_mem)).mpr hV_diff).differentiableAt
   (hV_open.mem_nhds (hrect_sub z hz))).differentiableWithinAt
 have hF_split (z:ℂ) (hz:z≠0):F z=f_rem z+deriv G 1/z:=by
  have hk:k₁ z=(Complex.exp ((h:ℂ)*z)-1)/((h:ℂ)*z):=by
   simp [k₁,dslope_of_ne _ hz,slope_def_field];ring
  have hf:f_rem z=(g₁ z-deriv G 1)/z:=by
   simp [f_rem,dslope_of_ne _ hz,slope_def_field,hg₁_0]
  rw [hf];dsimp [F,g₁,Kh];rw [hk]
  field_simp [hz,Complex.ofReal_ne_zero.mpr hh_pos.ne'];ring
 have hrect_rem:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn f_rem
  (((-δ):ℂ)+((-T):ℂ)*I) ((c:ℂ)+(T:ℂ)*I) (by
   simpa [rect,Complex.add_re,Complex.add_im] using hfrem_diff)
 have hrect_inv:=rect_integral_inv_z (x₁:=-δ) (x₂:=c) (y₁:=-T) (y₂:=T)
  (by linarith) hc_pos (by linarith) (by linarith)
 simp only [Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,
  Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
  Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,zero_add,neg_zero] at hrect_rem
 push_cast at hrect_rem
 have hshift_eq:(1/(2*Real.pi:ℂ)) * ∫ t in (-T)..T,F ((c:ℂ)+(t:ℂ)*I) =
  deriv G 1+(1/(2*Real.pi:ℂ)) *
   ((∫ t in (-T)..T,F (((-δ):ℂ)+(t:ℂ)*I)) +
    I*((∫ x in (-δ)..c,F ((x:ℂ)+((-T):ℂ)*I)) -
     (∫ x in (-δ)..c,F ((x:ℂ)+(T:ℂ)*I)))):=by
  have hsplit_h (y:ℝ) (hy : |y| = T) :
   ∫ x in (-δ)..c,F ((x:ℂ)+(y:ℂ)*I) =
   (∫ x in (-δ)..c,f_rem ((x:ℂ)+(y:ℂ)*I)) +
   deriv G 1 * ∫ x in (-δ)..c,(1:ℂ)/((x:ℂ)+(y:ℂ)*I):=by
   have hy0:y≠0:=fun h=>by rw [h,abs_zero] at hy;linarith
   have hne (x:ℝ):(x:ℂ)+(y:ℂ)*I≠0:=fun h0=>hy0 (by simpa using congr_arg Complex.im h0)
   have hcont_h:Continuous (fun x:ℝ => (x:ℂ)+(y:ℂ)*I):=
    Complex.continuous_ofReal.add continuous_const
   have hc1:IntervalIntegrable (fun x:ℝ => f_rem ((x:ℂ)+(y:ℂ)*I)) volume (-δ) c:=
    (hfrem_diff.continuousOn.comp hcont_h.continuousOn fun x hx =>
     ⟨by simpa using hx,by rw [Set.uIcc_of_le (by linarith)];simpa using abs_le.mp hy.le⟩).intervalIntegrable
   have hc2:IntervalIntegrable (fun x:ℝ => deriv G 1/((x:ℂ)+(y:ℂ)*I)) volume (-δ) c:=
    (continuous_const.div hcont_h hne).intervalIntegrable _ _
   have heq:(fun x:ℝ => F ((x:ℂ)+(y:ℂ)*I)) =
    fun x:ℝ => f_rem ((x:ℂ)+(y:ℂ)*I)+deriv G 1/((x:ℂ)+(y:ℂ)*I):=
    funext fun x=>hF_split _ (hne x)
   rw [heq,intervalIntegral.integral_add hc1 hc2,← intervalIntegral.integral_const_mul]
   exact congr_arg _ (intervalIntegral.integral_congr fun x _=>by ring)
  have hsplit_v (x:ℝ) (hx:x≠0) (hx_in:x∈Set.uIcc (-δ) c) :
   ∫ y in (-T)..T,F ((x:ℂ)+(y:ℂ)*I) =
   (∫ y in (-T)..T,f_rem ((x:ℂ)+(y:ℂ)*I)) +
   deriv G 1 * ∫ y in (-T)..T,(1:ℂ)/((x:ℂ)+(y:ℂ)*I):=by
   have hne (y:ℝ):(x:ℂ)+(y:ℂ)*I≠0:=fun h0=>hx (by simpa using congr_arg Complex.re h0)
   have hcont_v:Continuous (fun y:ℝ => (x:ℂ)+(y:ℂ)*I):=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
   have hc1:IntervalIntegrable (fun y:ℝ => f_rem ((x:ℂ)+(y:ℂ)*I)) volume (-T) T:=
    (hfrem_diff.continuousOn.comp hcont_v.continuousOn fun y hy=>⟨by simpa using hx_in,by simpa using hy⟩).intervalIntegrable
   have hc2:IntervalIntegrable (fun y:ℝ => deriv G 1/((x:ℂ)+(y:ℂ)*I)) volume (-T) T:=
    (continuous_const.div hcont_v hne).intervalIntegrable _ _
   have heq:(fun y:ℝ => F ((x:ℂ)+(y:ℂ)*I)) =
    fun y:ℝ => f_rem ((x:ℂ)+(y:ℂ)*I)+deriv G 1/((x:ℂ)+(y:ℂ)*I):=
    funext fun y=>hF_split _ (hne y)
   rw [heq,intervalIntegral.integral_add hc1 hc2,← intervalIntegral.integral_const_mul]
   exact congr_arg _ (intervalIntegral.integral_congr fun y _=>by ring)
  have hr_F:((∫ x in (-δ)..c,F ((x:ℂ)+((-T):ℂ)*I)) -
   (∫ x in (-δ)..c,F ((x:ℂ)+(T:ℂ)*I))) +
   I*(∫ y in (-T)..T,F ((c:ℂ)+(y:ℂ)*I)) -
   I*(∫ y in (-T)..T,F (((-δ):ℂ)+(y:ℂ)*I))=2*Real.pi*I*deriv G 1:=by
   have h1:=hsplit_h (-T) (by rw [abs_neg,abs_of_pos (by linarith)])
   have h2:=hsplit_h T (abs_of_pos (by linarith))
   have h3:=hsplit_v c hc_pos.ne' (by rw [Set.uIcc_of_le (by linarith)];exact ⟨by linarith,le_rfl⟩)
   have h4:=hsplit_v (-δ) (by linarith) (by rw [Set.uIcc_of_le (by linarith)];exact ⟨le_rfl,by linarith⟩)
   push_cast at h1 h4 hrect_inv
   rw [h1,h2,h3,h4]
   simp only [smul_eq_mul] at hrect_rem hrect_inv
   linear_combination hrect_rem+deriv G 1*hrect_inv
  have hmul:(∫ y in (-T)..T,F ((c:ℂ)+(y:ℂ)*I)) =
   2*Real.pi*deriv G 1 +
   ((∫ y in (-T)..T,F (((-δ):ℂ)+(y:ℂ)*I)) +
    I*((∫ x in (-δ)..c,F ((x:ℂ)+((-T):ℂ)*I)) -
     (∫ x in (-δ)..c,F ((x:ℂ)+(T:ℂ)*I)))):=by
   have h:=congr_arg (fun w:ℂ => (-I)*w) hr_F
   have hII:I*I=-1:=Complex.I_mul_I
   linear_combination h+((∫ y in (-T)..T,F ((c:ℂ)+(y:ℂ)*I)) -
    (∫ y in (-T)..T,F (((-δ):ℂ)+(y:ℂ)*I))-2 * ↑Real.pi*deriv G 1)*hII
  have h2pi:(2*Real.pi:ℂ)≠0:=
   mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  rw [hmul,mul_add,← mul_assoc,one_div_mul_cancel h2pi,one_mul]
 have hhor_each (y:ℝ) (hy : |y| = T) :
  ‖∫ x in (-δ)..c,F ((x:ℂ)+(y:ℂ)*I)‖ ≤
   Real.exp 1*C_dG*(Real.log (T+3))^4*(3/(h*T^2)):=by
  have hlen:c-(-δ) ≤ 1:=by linarith
  have hcont_h:Continuous (fun u:ℝ => (u:ℂ)+(y:ℂ)*I):=
   Complex.continuous_ofReal.add continuous_const
  calc _ ≤ ∫ x in (-δ)..c,‖F ((x:ℂ)+(y:ℂ)*I)‖:=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ _x in (-δ)..c,Real.exp 1*C_dG*(Real.log (T+3))^4*(3/(h*T^2)):=by
        apply intervalIntegral.integral_mono_on (by linarith)
        · refine (ContinuousOn.intervalIntegrable ?_).norm
          intro x hx
          rw [Set.uIcc_of_le (by linarith)] at hx
          have hne:(x:ℂ)+(y:ℂ)*I≠0:=fun h0=>by
            have:=congr_arg Complex.im h0;simp at this;rw [this,abs_zero] at hy;linarith
          exact (ContinuousAt.comp (g:=F) (f:=fun u:ℝ => (u:ℂ)+(y:ℂ)*I)
            (hF_diff _ ⟨by rw [Set.uIcc_of_le (by linarith)];simpa using hx,
              by rw [Set.uIcc_of_le (by linarith)];simpa using abs_le.mp hy.le⟩ hne).continuousAt
            hcont_h.continuousAt).continuousWithinAt
        · exact intervalIntegrable_const
        · intro x hx
          dsimp [F];rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hX_pos,
            show ((x:ℂ)+(y:ℂ)*I).re=x by simp]
          have h1:=hdG_bd T hT_ge3 ((x:ℂ)+(y:ℂ)*I)
            (by simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,Complex.ofReal_im];linarith [hx.1,show -δ = -c₀ / (32*Real.log (T+3)) by rw [hδ_eq,neg_div]])
            (by simp;linarith [hx.2]) (by simp;exact hy.le)
          have h2:X^x ≤ Real.exp 1:=(Real.rpow_le_rpow_of_exponent_le hX_ge1 hx.2).trans_eq hXc
          have h3:=norm_Kh_le_of_re_le hh_pos (z:=(x:ℂ)+(y:ℂ)*I) (c:=c) (by simp;exact hx.2)
          have hy2:T^2 ≤ ‖(x:ℂ)+(y:ℂ)*I‖^2:=by
            rw [Complex.sq_norm,Complex.normSq_apply];simp
            have:y*y=T^2:=by rw [← sq,← sq_abs,hy]
            nlinarith
          have h3':‖Kh h ((x:ℂ)+(y:ℂ)*I)‖ ≤ 3/(h*T^2):=
            h3.trans (div_le_div₀ (by norm_num) hhc_le (by positivity) (by gcongr))
          calc _ ≤ (C_dG*(Real.log (T+3))^4)*Real.exp 1*(3/(h*T^2)):=
                mul_le_mul (mul_le_mul h1 h2 (Real.rpow_nonneg hX_pos.le _) (by positivity)) h3' (norm_nonneg _) (by positivity)
            _ = _:=by ring
    _ = (c-(-δ))*(Real.exp 1*C_dG*(Real.log (T+3))^4*(3/(h*T^2))):=by
          rw [intervalIntegral.integral_const,smul_eq_mul]
    _ ≤ 1*_:=by gcongr
    _ = _:=one_mul _
 have hleft_seg:‖∫ t in (-T)..T,F (((-δ):ℂ)+(t:ℂ)*I)‖ ≤
  X^(-δ)*C_dG*(Real.log (T+3))^4*(2*Real.pi/(h * δ)):=by
  have hcont_v:Continuous (fun u:ℝ => ((-δ):ℂ)+(u:ℂ)*I):=
   continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hI_le:∫ t in (-T)..T,(1/(δ ^ 2+t^2):ℝ) ≤ Real.pi / δ:=by
   have hderiv:∀ t∈Set.uIcc (-T) T,
    HasDerivAt (fun u:ℝ => Real.arctan (u / δ) / δ) (1/(δ ^ 2+t^2)) t:=fun t _=>by
    have h1:HasDerivAt (fun u:ℝ => u / δ) (1 / δ) t:=by
     simpa using (hasDerivAt_id t).div_const δ
    have h2:=((Real.hasDerivAt_arctan (t / δ)).comp t h1).div_const δ
    refine h2.congr_deriv ?_
    field_simp [hδ_pos.ne']
   rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (integrable_inv_sq_add hδ_pos).intervalIntegrable]
   have h1:=Real.arctan_lt_pi_div_two (T / δ)
   have h2:=Real.neg_pi_div_two_lt_arctan ((-T) / δ)
   rw [show Real.arctan (T / δ) / δ - Real.arctan (-T / δ) / δ =
    (Real.arctan (T / δ)-Real.arctan (-T / δ)) / δ by ring]
   exact div_le_div_of_nonneg_right (by linarith) hδ_pos.le
  calc _ ≤ ∫ t in (-T)..T,‖F (((-δ):ℂ)+(t:ℂ)*I)‖:=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ t in (-T)..T,X^(-δ)*C_dG*(Real.log (T+3))^4*(2/h)*(1/(δ ^ 2+t^2)):=by
        apply intervalIntegral.integral_mono_on (by linarith)
        · refine (ContinuousOn.intervalIntegrable ?_).norm
          intro t ht
          rw [Set.uIcc_of_le (by linarith)] at ht
          have hne:((-δ):ℂ)+(t:ℂ)*I≠0:=fun h0=>by
            have:=congr_arg Complex.re h0;simp at this;linarith
          exact (ContinuousAt.comp (g:=F) (f:=fun u:ℝ => ((-δ):ℂ)+(u:ℂ)*I)
            (hF_diff _ ⟨by rw [Set.uIcc_of_le (by linarith)];simp;linarith,
              by rw [Set.uIcc_of_le (by linarith)];simpa using ht⟩ hne).continuousAt
            hcont_v.continuousAt).continuousWithinAt
        · exact (integrable_inv_sq_add hδ_pos).intervalIntegrable.const_mul _
        · intro t ht
          dsimp [F];rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hX_pos,
            show (((-δ):ℂ)+(t:ℂ)*I).re=-δ by simp]
          have h1:=hdG_bd T hT_ge3 (((-δ):ℂ)+(t:ℂ)*I)
            (by simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,Complex.ofReal_im];linarith [show -δ = -c₀ / (32*Real.log (T+3)) by rw [hδ_eq,neg_div]])
            (by simp;linarith) (by simp;exact abs_le.mpr ht)
          have h3:=norm_Kh_le hh_pos (z:=((-δ):ℂ)+(t:ℂ)*I) (by simp;linarith)
          rw [show (2:ℝ)/(h*‖((-δ):ℂ)+(t:ℂ)*I‖^2) =
              (2/h)*(1/‖(((-δ : ℝ):ℂ)+(t:ℂ)*I)‖^2) by push_cast;ring,norm_inv_sq_le] at h3
          calc _ ≤ (C_dG*(Real.log (T+3))^4)*X^(-δ)*((2/h)*(1/((-δ)^2+t^2))):=
                mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hX_pos.le _)) h3 (norm_nonneg _) (by positivity)
            _ = _:=by rw [neg_sq];ring
    _ = X^(-δ)*C_dG*(Real.log (T+3))^4*(2/h) * ∫ t in (-T)..T,(1/(δ ^ 2+t^2):ℝ):=by
        rw [intervalIntegral.integral_const_mul]
    _ ≤ X^(-δ)*C_dG*(Real.log (T+3))^4*(2/h)*(Real.pi / δ):=by gcongr
    _ = _:=by ring
 rw [hshift_eq,add_sub_cancel_left,mul_add]
 have hnorm_inv2pi:‖(1/(2*Real.pi:ℂ))‖=1/(2*Real.pi):=by
  rw [norm_div,norm_one,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
 have hL_term:‖(1/(2*Real.pi:ℂ)) * ∫ t in (-T)..T,F (((-δ):ℂ)+(t:ℂ)*I)‖ ≤ c_main/8:=by
  rw [norm_mul,hnorm_inv2pi]
  exact (mul_le_mul_of_nonneg_left hleft_seg (by positivity)).trans hleft_bd
 have hH_term:‖(1/(2*Real.pi:ℂ))*(I*((∫ x in (-δ)..c,F ((x:ℂ)+((-T):ℂ)*I)) -
  (∫ x in (-δ)..c,F ((x:ℂ)+(T:ℂ)*I))))‖ ≤ c_main/8:=by
  rw [norm_mul,hnorm_inv2pi,norm_mul,Complex.norm_I,one_mul]
  calc _ ≤ (1/(2*Real.pi))*(‖∫ x in (-δ)..c,F ((x:ℂ)+((-T):ℂ)*I)‖ +
          ‖∫ x in (-δ)..c,F ((x:ℂ)+(T:ℂ)*I)‖):=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ (1/(2*Real.pi))*(Real.exp 1*C_dG*(Real.log (T+3))^4*(3/(h*T^2)) +
          Real.exp 1*C_dG*(Real.log (T+3))^4*(3/(h*T^2))):=
        mul_le_mul_of_nonneg_left
          (add_le_add
            (by simpa using hhor_each (-T) (by rw [abs_neg,abs_of_pos (by linarith)]))
            (hhor_each T (abs_of_pos (by linarith))))
          (by positivity)
    _ = (1/(2*Real.pi))*(2*Real.exp 1*C_dG*(Real.log (T+3))^4*3/(h*T^2)):=by ring
    _ ≤ c_main/8:=hhor_bd
 exact (norm_add_le _ _).trans (add_le_add hL_term hH_term)
theorem main_result:OMA.R_mo_463137_R1_H1_R1.H1:=by
 have hG1:=deriv_G_one
 let c_main:ℝ:=(deriv G 1).re
 have hc_main_pos:0 < c_main:=hG1.2.2
 obtain ⟨c₀,C_dG,hc₀,hc₀16,hCdG_pos,hzf,hdG_bd⟩:=norm_deriv_G_rect_bound
 have hG_diff:=G_differentiableOn hc₀ hc₀16 hzf
 refine ⟨c_main/2,by linarith,?_⟩
 have hlog_atTop:Tendsto (fun M:ℕ => Real.log (M:ℝ)) atTop atTop:=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have hev_M:∀ᶠ M:ℕ in atTop,
  let L:=Real.log (M:ℝ)
  10 ≤ L∧3 ≤ M ∧
  2*Real.sqrt (L^(-13:ℝ))*(1+Real.log (2*(M:ℝ)))^(5.5:ℝ) ≤ c_main/8 ∧
  (1/(2*Real.pi))*(6*108*Real.exp 1*L^(4:ℝ)/(L^(-13:ℝ)*L^(30:ℝ))) ≤ c_main/8 ∧
  (1/(2*Real.pi))*(2*Real.exp 1*C_dG*(Real.log (L^(30:ℝ)+3))^4*3 /
   (L^(-13:ℝ)*(L^(30:ℝ))^2)) ≤ c_main/8 ∧
  (1/(2*Real.pi))*(Real.exp (-c₀ * L/(32*Real.log (L^(30:ℝ)+3))) *
   C_dG*(Real.log (L^(30:ℝ)+3))^4 *
   (2*Real.pi/(L^(-13:ℝ)*(c₀ / (32*Real.log (L^(30:ℝ)+3)))))) ≤ c_main/8:=by
  have h1:∀ᶠ L:ℝ in atTop,
   10 ≤ L ∧
   2*Real.sqrt (L^(-13:ℝ))*(2+L)^(5.5:ℝ) ≤ c_main/8 ∧
   (1/(2*Real.pi))*(6*108*Real.exp 1*L^(4:ℝ)/(L^(-13:ℝ)*L^(30:ℝ))) ≤ c_main/8 ∧
   (1/(2*Real.pi))*(2*Real.exp 1*C_dG*(Real.log (L^(30:ℝ)+3))^4*3 /
    (L^(-13:ℝ)*(L^(30:ℝ))^2)) ≤ c_main/8 ∧
   (1/(2*Real.pi))*(Real.exp (-c₀ * L/(32*Real.log (L^(30:ℝ)+3))) *
    C_dG*(Real.log (L^(30:ℝ)+3))^4 *
    (2*Real.pi/(L^(-13:ℝ)*(c₀ / (32*Real.log (L^(30:ℝ)+3)))))) ≤ c_main/8:=by
   have hlogL_le:∀ᶠ L:ℝ in atTop,Real.log L ≤ L^(1/4:ℝ):=by
    have h:=isLittleO_log_rpow_atTop (by norm_num:(0:ℝ) < 1/4)
    filter_upwards [h.bound one_pos,eventually_ge_atTop (1:ℝ)] with L hL h1
    have hpos:0 < L^(4⁻¹ : ℝ):=Real.rpow_pos_of_pos (by linarith) _
    have h':=(abs_le.mp (by simpa [Real.norm_eq_abs,one_div] using hL)).2
    rw [abs_of_pos hpos] at h';simpa [one_div] using h'
   have hlogT_le:∀ᶠ L:ℝ in atTop,Real.log (L^(30:ℝ)+3) ≤ 32*Real.log L:=by
    filter_upwards [eventually_ge_atTop (10:ℝ)] with L hL
    have hpow:L^(30:ℝ)+3 ≤ L^(32:ℝ):=by
     have:(3:ℝ) ≤ L^(30:ℝ):=by
      calc (3:ℝ) ≤ 10:=by norm_num
        _ = (10:ℝ)^(1:ℝ):=(Real.rpow_one 10).symm
        _ ≤ (10:ℝ)^(30:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ L^(30:ℝ):=Real.rpow_le_rpow (by norm_num) hL (by norm_num)
     have hL2:(2:ℝ) ≤ L^(2:ℝ):=by
      rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast];push_cast;nlinarith
     calc L^(30:ℝ)+3 ≤ 2*L^(30:ℝ):=by linarith
       _ ≤ L^(2:ℝ)*L^(30:ℝ):=mul_le_mul_of_nonneg_right hL2 (by positivity)
       _ = L^(32:ℝ):=by rw [← Real.rpow_add (by linarith)];norm_num
    exact (Real.log_le_log (by positivity) hpow).trans_eq (by rw [Real.log_rpow (by linarith)])
   have hlim_sm:Tendsto (fun L:ℝ => 2*(2:ℝ)^(6:ℝ)/L^(1/2:ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
   have hlim_tail:Tendsto (fun L:ℝ =>
    (1/(2*Real.pi))*(6*108*Real.exp 1)/L^(13:ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
   have hlim_hor:Tendsto (fun L:ℝ =>
    (1/(2*Real.pi))*(6*Real.exp 1*C_dG*(32:ℝ)^4)/L^(46:ℝ)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
   have hlim_left:Tendsto (fun L:ℝ =>
    (32*C_dG/c₀)*(32:ℝ)^5/L) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop tendsto_id
   filter_upwards [eventually_ge_atTop (10:ℝ),hlogL_le,hlogT_le,
    hlim_sm.eventually (ge_mem_nhds (by linarith:0 < c_main/8)),
    hlim_tail.eventually (ge_mem_nhds (by linarith:0 < c_main/8)),
    hlim_hor.eventually (ge_mem_nhds (by linarith:0 < c_main/8)),
    hlim_left.eventually (ge_mem_nhds (by linarith:0 < c_main/8)),
    (isLittleO_log_rpow_atTop (by norm_num:(0:ℝ) < 1/2)).bound
     (by positivity:0 < c₀ / (1024*19))] with L hL hlogL hlogT hsm ht hh hl hsq_o
   have hLpos:0 < L:=by linarith
   refine ⟨hL,?_,?_,?_,?_⟩
   ·
    have hsqrt:Real.sqrt (L^(-13:ℝ))=L^(-13/2:ℝ):=by
     rw [Real.sqrt_eq_rpow,← Real.rpow_mul hLpos.le];norm_num
    have h2L:(2+L)^(5.5:ℝ) ≤ (2:ℝ)^(6:ℝ)*L^(6:ℝ):=by
     have:2+L ≤ 2*L:=by linarith
     calc (2+L)^(5.5:ℝ) ≤ (2*L)^(5.5:ℝ):=Real.rpow_le_rpow (by linarith) this (by norm_num)
       _ ≤ (2*L)^(6:ℝ):=Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
       _ = (2:ℝ)^(6:ℝ)*L^(6:ℝ):=Real.mul_rpow (by norm_num) hLpos.le
    calc 2*Real.sqrt (L^(-13:ℝ))*(2+L)^(5.5:ℝ)
        ≤ 2*L^(-13/2:ℝ)*((2:ℝ)^(6:ℝ)*L^(6:ℝ)):=by
            rw [hsqrt];gcongr
      _ = 2*(2:ℝ)^(6:ℝ)*(L^(-13/2:ℝ)*L^(6:ℝ)):=by ring
      _ = 2*(2:ℝ)^(6:ℝ)/L^(1/2:ℝ):=by
            rw [← Real.rpow_add hLpos,show (-13/2:ℝ)+6=-(1/2) by norm_num,
                Real.rpow_neg hLpos.le,← div_eq_mul_inv]
      _ ≤ c_main/8:=hsm
   ·
    have heq:L^(4:ℝ)/(L^(-13:ℝ)*L^(30:ℝ))=1/L^(13:ℝ):=by
     rw [← Real.rpow_add hLpos,show (-13:ℝ)+30=17 by norm_num,
      ← Real.rpow_sub hLpos,show (4:ℝ)-17=-13 by norm_num,
      Real.rpow_neg hLpos.le,one_div]
    calc _=(1/(2*Real.pi))*(6*108*Real.exp 1)/L^(13:ℝ):=by
          rw [show (1/(2*Real.pi))*(6*108*Real.exp 1*L^(4:ℝ)/(L^(-13:ℝ)*L^(30:ℝ))) =
              (1/(2*Real.pi))*(6*108*Real.exp 1)*(L^(4:ℝ)/(L^(-13:ℝ)*L^(30:ℝ))) by ring,
              heq,mul_one_div]
      _ ≤ c_main/8:=ht
   ·
    have hlt_nn:0 ≤ Real.log (L^(30:ℝ)+3):=
     Real.log_nonneg (by linarith [Real.rpow_nonneg hLpos.le (30:ℝ)])
    have hlt_bd:Real.log (L^(30:ℝ)+3) ≤ 32*L^(1/4:ℝ):=
     hlogT.trans (mul_le_mul_of_nonneg_left hlogL (by norm_num))
    have hlt4:(Real.log (L^(30:ℝ)+3))^4 ≤ (32:ℝ)^4*L:=by
     calc (Real.log (L^(30:ℝ)+3))^4
         ≤ (32*L^(1/4:ℝ))^4:=pow_le_pow_left₀ hlt_nn hlt_bd 4
       _ = (32:ℝ)^4*(L^(1/4:ℝ))^(4:ℕ):=by rw [mul_pow]
       _ = (32:ℝ)^4*L:=by
           congr 1;rw [← Real.rpow_natCast (L^(1/4:ℝ)) 4,← Real.rpow_mul hLpos.le];norm_num
    have hden:L^(-13:ℝ)*(L^(30:ℝ))^2=L^(47:ℝ):=by
     rw [← Real.rpow_natCast (L^(30:ℝ)) 2,← Real.rpow_mul hLpos.le,← Real.rpow_add hLpos];norm_num
    calc _ ≤ (1/(2*Real.pi))*(2*Real.exp 1*C_dG*((32:ℝ)^4*L)*3/L^(47:ℝ)):=by
          rw [hden];gcongr
      _ = (1/(2*Real.pi))*(6*Real.exp 1*C_dG*(32:ℝ)^4)/L^(46:ℝ):=by
          rw [show (47:ℝ)=1+46 by norm_num,Real.rpow_add hLpos,Real.rpow_one]
          field_simp [hLpos.ne',Real.pi_pos.ne',(Real.rpow_pos_of_pos hLpos 46).ne'];ring
      _ ≤ c_main/8:=hh
   ·
    have hlogL_pos:0 < Real.log L:=Real.log_pos (by linarith)
    have hlt_pos:0 < Real.log (L^(30:ℝ)+3):=
     Real.log_pos (by linarith [Real.rpow_nonneg hLpos.le (30:ℝ)])
    have hexp_bd:Real.exp (-c₀ * L/(32*Real.log (L^(30:ℝ)+3))) ≤
     Real.exp (-c₀ * L/(1024*Real.log L)):=by
     refine Real.exp_le_exp.mpr ?_
     rw [show -c₀ * L/(32*Real.log (L^(30:ℝ)+3))=-(c₀ * L/(32*Real.log (L^(30:ℝ)+3))) by ring,
      show -c₀ * L/(1024*Real.log L)=-(c₀ * L/(1024*Real.log L)) by ring,neg_le_neg_iff]
     exact div_le_div_of_nonneg_left (mul_nonneg hc₀.le hLpos.le) (by linarith) (by linarith)
    have hlog_bd_sq:19*Real.log L ≤ c₀ * L/(1024*Real.log L):=by
     have h1':Real.log L ≤ c₀ / (1024*19)*L^(1/2:ℝ):=by
      have hpos:0 < L^(2⁻¹ : ℝ):=Real.rpow_pos_of_pos hLpos _
      have h':=(abs_le.mp (by simpa [Real.norm_eq_abs,one_div] using hsq_o)).2
      rw [abs_of_pos hpos] at h';simpa [one_div] using h'
     have hsq:(Real.log L)^2 ≤ c₀ / (1024*19)*L:=by
      have:=mul_le_mul h1' (hlogL.trans (by
       exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num:(1/4:ℝ) ≤ 1/2)))
       hlogL_pos.le (by positivity)
      nlinarith [show L^(1/2:ℝ)*L^(1/2:ℝ)=L by
       rw [← Real.rpow_add hLpos];norm_num]
     rw [le_div_iff₀ (by linarith)]
     nlinarith
    have hexp_dom:Real.exp (-c₀ * L/(1024*Real.log L)) ≤ L^(-19:ℝ):=by
     rw [Real.rpow_def_of_pos hLpos]
     exact Real.exp_le_exp.mpr (by
      have h1':-(c₀ * L/(1024*Real.log L)) ≤ -(19*Real.log L):=by linarith
      have heq1:-c₀ * L/(1024*Real.log L)=-(c₀ * L/(1024*Real.log L)):=by ring
      have heq2:Real.log L * -19=-(19*Real.log L):=by ring
      rw [heq1,heq2];exact h1')
    have hlog5:(Real.log (L^(30:ℝ)+3))^5 ≤ (32:ℝ)^5*L^(5:ℝ):=by
     have h1':Real.log (L^(30:ℝ)+3) ≤ 32*L:=
      hlogT.trans (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hLpos |>.trans (by linarith)) (by norm_num))
     calc (Real.log (L^(30:ℝ)+3))^5 ≤ (32*L)^5:=pow_le_pow_left₀ hlt_pos.le h1' 5
       _ = (32:ℝ)^5*L^(5:ℝ):=by rw [mul_pow,← Real.rpow_natCast L 5];norm_num
    have hrew:(1/(2*Real.pi))*(Real.exp (-c₀ * L/(32*Real.log (L^(30:ℝ)+3))) *
     C_dG*(Real.log (L^(30:ℝ)+3))^4 *
     (2*Real.pi/(L^(-13:ℝ)*(c₀ / (32*Real.log (L^(30:ℝ)+3)))))) =
     (32*C_dG/c₀)*Real.exp (-c₀ * L/(32*Real.log (L^(30:ℝ)+3))) *
      (Real.log (L^(30:ℝ)+3))^5/L^(-13:ℝ):=by
     field_simp [Real.pi_pos.ne',hc₀.ne',hlt_pos.ne',(Real.rpow_pos_of_pos hLpos (-13)).ne']
    rw [hrew]
    calc _ ≤ (32*C_dG/c₀)*L^(-19:ℝ)*((32:ℝ)^5*L^(5:ℝ))/L^(-13:ℝ):=by
            gcongr;exact hexp_bd.trans hexp_dom
      _ = (32*C_dG/c₀)*(32:ℝ)^5*(L^(-19:ℝ)*L^(5:ℝ)/L^(-13:ℝ)):=by ring
      _ = (32*C_dG/c₀)*(32:ℝ)^5/L:=by
            rw [← Real.rpow_add hLpos,← Real.rpow_sub hLpos,
                show (-19:ℝ)+5-(-13)=-1 by norm_num,Real.rpow_neg_one,← div_eq_mul_inv]
      _ ≤ c_main/8:=hl
  filter_upwards [hlog_atTop.eventually h1,eventually_ge_atTop 3] with M hM hM3
  refine ⟨hM.1,hM3,?_,hM.2.2.1,hM.2.2.2.1,hM.2.2.2.2⟩
  have hlog2M:1+Real.log (2*(M:ℝ)) ≤ 2+Real.log (M:ℝ):=by
   have hMpos:(0:ℝ) < M:=Nat.cast_pos.mpr (by omega)
   rw [Real.log_mul (by norm_num) hMpos.ne']
   linarith [Real.log_two_lt_d9]
  exact (mul_le_mul_of_nonneg_left
   (Real.rpow_le_rpow (by linarith [Real.log_nonneg (by have:(1:ℝ) ≤ (2*M:ℕ):=Nat.one_le_cast.mpr (by omega);push_cast at this;exact this:(1:ℝ) ≤ 2*(M:ℝ))])
    hlog2M (by norm_num)) (by positivity)).trans hM.2.1
 filter_upwards [hev_M] with M hM
 obtain ⟨hL10,hM3,hsm_bd,htail_bd,hhor_bd,hleft_bd⟩:=hM
 set X:ℝ:=(M:ℝ)
 set L:ℝ:=Real.log X
 set c:ℝ:=1/L
 set h:ℝ:=L^(-13:ℝ)
 set T:ℝ:=L^(30:ℝ)
 set δ : ℝ:=c₀ / (32*Real.log (T+3))
 have hX_pos:0 < X:=Nat.cast_pos.mpr (by omega)
 have hL_pos:0 < L:=by linarith
 have hc_pos:0 < c:=by positivity
 have hc_le:c ≤ 1/2:=by dsimp [c];rw [div_le_div_iff₀ hL_pos (by norm_num)];linarith
 have hh_pos:0 < h:=by positivity
 have hh_le:h ≤ 1/2:=by
  calc L^(-13:ℝ) ≤ (10:ℝ)^(-13:ℝ):=Real.rpow_le_rpow_of_nonpos (by norm_num) hL10 (by norm_num)
    _ ≤ (10:ℝ)^(-1:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ ≤ 1/2:=by norm_num
 have hT_ge3:3 ≤ T:=by
  calc (3:ℝ) ≤ 10:=by norm_num
    _ = (10:ℝ)^(1:ℝ):=by simp
    _ ≤ L^(30:ℝ):=(Real.rpow_le_rpow (by norm_num) hL10 (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
 have hLT_pos:0 < Real.log (T+3):=Real.log_pos (by linarith)
 have hδ_pos:0 < δ:=by positivity
 have hδ_le : δ ≤ 1/2:=by
  have h1:1 ≤ Real.log (T+3):=by
   rw [show (1:ℝ)=Real.log (Real.exp 1) by rw [Real.log_exp]]
   exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  dsimp [δ];rw [div_le_div_iff₀ (by linarith) (by norm_num)];linarith
 have hXc:X^c=Real.exp 1:=by
  rw [Real.rpow_def_of_pos hX_pos];dsimp [c,L];rw [mul_one_div_cancel hL_pos.ne']
 have hXδ : X^(-δ)=Real.exp (-c₀ * L/(32*Real.log (T+3))):=by
  rw [Real.rpow_def_of_pos hX_pos];congr 1;dsimp [δ,L];ring
 have hhc_le:Real.exp (h*c)+1 ≤ 3:=by
  have h1:h*c ≤ 1/4:=by nlinarith
  have h2:Real.exp (1/4:ℝ) ≤ 2:=by
   have:=Real.exp_le_exp.mpr (by norm_num:(1/4:ℝ) ≤ 1/2)
   have hsq:Real.exp (1/2:ℝ)^2=Real.exp 1:=by rw [← Real.exp_nat_mul];norm_num
   nlinarith [Real.exp_pos (1/2:ℝ),Real.exp_one_lt_d9]
  linarith [Real.exp_le_exp.mpr h1]
 let a (d:ℕ):ℝ:=-(moebius d:ℝ)*Real.log (d:ℝ)*((rho d:ℝ)/(d:ℝ))
 have htarget_eq:-∑ d∈Finset.Icc 1 M,(moebius d:ℝ)*Real.log (d:ℝ) *
  (((Finset.range d).filter fun u=>d ∣ (243*u^3+162*u^2+36*u+2)).card/(d:ℝ)) =
  ∑ d∈Finset.Icc 1 M,a d:=by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [a,rho,Fpoly];ring
 rw [htarget_eq]
 have hsm:=(abs_le.mp (smoothing_error_bound hM3 hh_pos hh_le)).2
 set S_h:ℝ:=∑' d:ℕ,a d*phiH h (X/(d:ℝ))
 let F (z:ℂ):ℂ:=deriv G (1+z)*(X:ℂ)^z*Kh h z
 have hperron:(S_h:ℂ)=(1/(2*Real.pi:ℂ)) * ∫ t:ℝ,F ((c:ℂ)+(t:ℂ)*I):=by
  have hp:=smooth_sum_eq_perron (M:=M) (by omega) hc_pos hh_pos
  refine hp.trans ?_;congr 1;congr 1;ext t;dsimp [F];congr 2;push_cast;ring
 have hF_int:Integrable (fun t:ℝ => F ((c:ℂ)+(t:ℂ)*I)) volume:=by
  refine ((integrable_inv_sq_add hc_pos).const_mul ((108/c^4)*Real.exp 1*(3/h))).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    have hdG_c:Continuous (fun t:ℝ => deriv G (1+((c:ℂ)+(t:ℂ)*I))):=
     continuous_iff_continuousAt.mpr fun t =>
      ContinuousAt.comp (f:=fun u:ℝ => 1+((c:ℂ)+(u:ℂ)*I))
       (g:=deriv G)
       ((hG_diff.analyticOnNhd (isOpen_zf c₀) _ (by
        simp only [Set.mem_setOf_eq,show (1+((c:ℂ)+(t:ℂ)*I)).re=1+c by simp]
        linarith [div_pos hc₀ (Real.log_pos (by linarith [abs_nonneg ((1+((c:ℂ)+(t:ℂ)*I)).im)]:(1:ℝ) < |(1+((c:ℂ)+(t:ℂ)*I)).im| + 2))])).deriv.continuousAt)
       (by fun_prop)
    refine (hdG_c.mul (Continuous.congr (Continuous.cexp (by fun_prop:Continuous fun t:ℝ =>
     Complex.log (X:ℂ)*((c:ℂ)+(t:ℂ)*I)))
     fun t=>(Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX_pos.ne') _).symm)).mul ?_
    unfold Kh;exact Continuous.div (by fun_prop) (by fun_prop) fun t =>
     mul_ne_zero (Complex.ofReal_ne_zero.mpr hh_pos.ne')
      (pow_ne_zero 2 fun h0=>by have:=congr_arg Complex.re h0;simp at this;linarith)
  · filter_upwards with t
    dsimp [F]
    have harg:(1:ℂ)+((c:ℂ)+(t:ℂ)*I)=((1+c:ℝ):ℂ)+(t:ℂ)*I:=by push_cast;ring
    rw [norm_mul,norm_mul,harg,
     Complex.norm_cpow_eq_rpow_re_of_pos hX_pos,
     show ((c:ℂ)+(t:ℂ)*I).re=c by simp,hXc]
    have hK:=norm_Kh_le_of_re_le hh_pos (z:=(c:ℂ)+(t:ℂ)*I) (c:=c) (by simp)
    rw [show (Real.exp (h*c)+1)/(h*‖(c:ℂ)+(t:ℂ)*I‖^2) =
     (Real.exp (h*c)+1)/h*(1/‖(c:ℂ)+(t:ℂ)*I‖^2) by ring,
     norm_inv_sq_le] at hK
    have hK':‖Kh h ((c:ℂ)+(t:ℂ)*I)‖ ≤ 3/h*(1/(c^2+t^2)):=
     hK.trans (by gcongr)
    calc ‖deriv G (((1+c:ℝ):ℂ)+(t:ℂ)*I)‖*Real.exp 1*‖Kh h ((c:ℂ)+(t:ℂ)*I)‖
        ≤ (108/c^4)*Real.exp 1*(3/h*(1/(c^2+t^2))):=
          mul_le_mul (mul_le_mul_of_nonneg_right (norm_deriv_G_right_le hc_pos hc_le) (Real.exp_pos 1).le)
            hK' (norm_nonneg _) (by positivity)
      _ = (108/c^4)*Real.exp 1*(3/h)*(1/(c^2+t^2)):=by ring
 have hsplit_int:∫ t:ℝ,F ((c:ℂ)+(t:ℂ)*I) =
  (∫ t in (-T)..T,F ((c:ℂ)+(t:ℂ)*I)) +
  ∫ t in (Set.Icc (-T) T)ᶜ,F ((c:ℂ)+(t:ℂ)*I):=by
  have h1:=integral_add_compl (s:=Set.Icc (-T) T) measurableSet_Icc hF_int
  rw [intervalIntegral.integral_of_le (by linarith),
   integral_Ioc_eq_integral_Ioo,← integral_Icc_eq_integral_Ioo]
  exact h1.symm
 have htail_norm:‖(1/(2*Real.pi:ℂ)) * ∫ t in (Set.Icc (-T) T)ᶜ,F ((c:ℂ)+(t:ℂ)*I)‖ ≤
  c_main/8:=
  (tail_integral_bound hX_pos hc_pos hc_le hh_pos hT_ge3 hXc rfl hhc_le hF_int).trans htail_bd
 have hshift_bd:‖(1/(2*Real.pi:ℂ))*(∫ t in (-T)..T,F ((c:ℂ)+(t:ℂ)*I))-deriv G 1‖ ≤
  c_main/8+c_main/8:=
  contour_shift_bound hX_pos (by dsimp [X];linarith [show (1:ℝ) ≤ (M:ℝ) by exact_mod_cast (by omega:1 ≤ M)]) hc_pos hc_le hh_pos hT_ge3
   hδ_pos hδ_le rfl hc₀ hLT_pos hXc hhc_le hG_diff hdG_bd hCdG_pos
   (by rwa [hXδ]) hhor_bd
 have herr_sum:‖(S_h:ℂ)-deriv G 1‖ ≤ c_main/8+c_main/8+c_main/8:=by
  rw [hperron,hsplit_int,mul_add,
   show (1/(2*Real.pi:ℂ))*(∫ t in (-T)..T,F ((c:ℂ)+(t:ℂ)*I)) +
    (1/(2*Real.pi:ℂ))*(∫ t in (Set.Icc (-T) T)ᶜ,F ((c:ℂ)+(t:ℂ)*I))-deriv G 1 =
    ((1/(2*Real.pi:ℂ))*(∫ t in (-T)..T,F ((c:ℂ)+(t:ℂ)*I))-deriv G 1) +
    (1/(2*Real.pi:ℂ))*(∫ t in (Set.Icc (-T) T)ᶜ,F ((c:ℂ)+(t:ℂ)*I)) by ring]
  exact (norm_add_le _ _).trans (add_le_add hshift_bd htail_norm)
 have hre_err:=(abs_le.mp ((Complex.abs_re_le_norm _).trans herr_sum)).1
 simp only [Complex.sub_re,Complex.ofReal_re] at hre_err
 linarith
end OMA.MO463137.Part5
end
theorem OMA.solution : OMA.R_mo_463137_R1_H1_R1.H1 := OMA.MO463137.Part5.main_result
