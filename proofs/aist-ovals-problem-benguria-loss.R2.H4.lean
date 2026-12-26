import OMAReductions.R_aist_ovals_problem_benguria_loss_R2

/-!
# Step Proof for the Benguria-Loss Ovals Conjecture (H4)

Source: https://arxiv.org/abs/2609.10775 (problem statement)
Proof follows:
- Durvudkhan Suragan, *A Proof of the Ovals Conjecture*, arXiv:2611.31665 (2026)
- Jochen Denzler, *Existence and Regularity for a Curvature Dependent Variational Problem*,
  arXiv:1301.6322 (2013) / Trans. Amer. Math. Soc. 367 (2015), 3829-3845

Self-contained Lean 4 / Mathlib proof of `H4`.
-/
open scoped BigOperators Real
open Filter Topology MeasureTheory Set intervalIntegral
namespace OvalsProof
lemma linear_ode_unique_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ t₁ : ℝ} (_hle : t₀ ≤ t₁) (A : ℝ → E →L[ℝ] E) (g : ℝ → E) {x y : ℝ → E}
    (hA : ContinuousOn A (Icc t₀ t₁))
    (hx : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (A t (x t)+g t) (Icc t₀ t₁) t)
    (hy : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt y (A t (y t)+g t) (Icc t₀ t₁) t)
    (h0 : x t₀=y t₀) : EqOn x y (Icc t₀ t₁):=by
  obtain ⟨M, hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hA
  set K : NNReal:=⟨max M 0, le_max_right M 0⟩
  let f : ℝ → E:=fun t => x t-y t
  have hf_cont : ContinuousOn f (Icc t₀ t₁):=fun t ht =>
    ((hx t ht).sub (hy t ht)).continuousWithinAt
  have hf_deriv : ∀ t ∈ Ico t₀ t₁, HasDerivWithinAt f (A t (f t)) (Ici t) t:=by
    intro t ht
    have hd:=(hx t ⟨ht.1, ht.2.le⟩).sub (hy t ⟨ht.1, ht.2.le⟩)
    have hsub_eq : (A t (x t)+g t)-(A t (y t)+g t)=A t (f t):=by
      simp [f, map_sub]
    rw [hsub_eq] at hd
    exact hd.mono_of_mem_nhdsWithin (by
      have : Icc t t₁ ∈ 𝓝[≥] t:=Icc_mem_nhdsGE ht.2
      exact Filter.mem_of_superset this (Icc_subset_Icc_left ht.1))
  have hbd : ∀ t ∈ Ico t₀ t₁, ‖A t (f t)‖ ≤ (K : ℝ)*‖f t‖:=by
    intro t ht
    calc ‖A t (f t)‖ ≤ ‖A t‖*‖f t‖:=ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K : ℝ)*‖f t‖:=mul_le_mul_of_nonneg_right
          ((hM t ⟨ht.1, ht.2.le⟩).trans (le_max_left M 0)) (norm_nonneg _)
  have hgron:=norm_le_gronwallBound_of_norm_deriv_right_le (δ:=0) (K:=K) (ε:=0)
    hf_cont hf_deriv (by simp [f, h0]) (fun t ht => by simpa using hbd t ht)
  intro t ht
  have:=hgron t ht
  simp only [gronwallBound_ε0_δ0, norm_le_zero_iff] at this
  exact sub_eq_zero.mp this
lemma antitoneOn_Icc_hd {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hnp : ∀ x ∈ Ioo a b, f' x ≤ 0) : AntitoneOn f (Icc a b):=by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => by
      have hi : x ∈ Ioo a b:=by simpa [interior_Icc] using hx
      exact ((hd x (Ioo_subset_Icc_self hi)).hasDerivAt (Icc_mem_nhds hi.1 hi.2)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hi : x ∈ Ioo a b:=by simpa [interior_Icc] using hx
      rw [((hd x (Ioo_subset_Icc_self hi)).hasDerivAt (Icc_mem_nhds hi.1 hi.2)).deriv]
      exact hnp x hi)
lemma hda_neg {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun u => -f u) (-f') s:=by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  refine hf.neg.congr fun t => ?_
  simp only [smul_eq_mul]; ring
lemma hda_const_sub {f : ℝ → ℝ} {f' : ℝ} (c s : ℝ) (hf : HasDerivAt f f' s) :
    HasDerivAt (fun u => c-f u) (-f') s:=by
  simpa [sub_eq_add_neg] using (hda_neg hf).const_add c
section RelaxedVar
lemma clm_comp_memLp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure ℝ}
    (L : E →L[ℝ] F) {f : ℝ → E} (hf : MemLp f 2 μ) : MemLp (fun x => L (f x)) 2 μ :=
  (hf.norm.const_mul ‖L‖).mono' (L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x => L.le_opNorm (f x))
lemma memLp_inner_int {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure ℝ} {f g : ℝ → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun s => inner ℝ (f s) (g s)) μ :=
  (hf.norm.integrable_mul hg.norm).mono'
    ((continuous_inner (𝕜:=ℝ)).comp_aestronglyMeasurable (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable))
    (Eventually.of_forall fun s => norm_inner_le_norm (f s) (g s))
lemma memLp_union_set {E : Type*} [NormedAddCommGroup E] {μ : Measure ℝ}
    {s t : Set ℝ} (hs_m : MeasurableSet s) (ht_m : MeasurableSet t) {f : ℝ → E}
    (hs : MemLp f 2 (μ.restrict s)) (ht : MemLp f 2 (μ.restrict t)) :
    MemLp f 2 (μ.restrict (s ∪ t)):=by
  have h1 : MemLp (Set.indicator s f) 2 (μ.restrict (s ∪ t)):=by
    rw [memLp_indicator_iff_restrict hs_m, Measure.restrict_restrict hs_m,
      Set.inter_eq_self_of_subset_left Set.subset_union_left]
    exact hs
  have h2 : MemLp (Set.indicator sᶜ f) 2 (μ.restrict (s ∪ t)):=by
    rw [memLp_indicator_iff_restrict hs_m.compl, Measure.restrict_restrict hs_m.compl]
    exact ht.mono_measure (Measure.restrict_mono (show sᶜ ∩ (s ∪ t) ⊆ t from fun x ⟨hx2, hx1⟩ => hx1.resolve_left hx2) le_rfl)
  exact (h1.add h2).ae_eq (Eventually.of_forall fun x => by
    by_cases hxs : x ∈ s <;> simp [Set.indicator, hxs])
lemma continuousOn_memLp_Ioc {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) : MemLp f 2 (volume.restrict (Ioc a b)):=by
  obtain ⟨M, hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hM x (Ioc_subset_Icc_self hx)
end RelaxedVar
section RelaxedVarB
lemma h1_ibp {a b : ℝ} (hab : a ≤ b) {g h h' : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc a b))
    (hh : ∀ s ∈ Icc a b, HasDerivAt h (h' s) s)
    (hh' : ContinuousOn h' (Icc a b)) :
    ∫ s in a..b, h' s*(∫ t in a..s, g t) =
      h b*(∫ t in a..b, g t) - ∫ t in a..b, h t*g t:=by
  let μI : Measure ℝ:=volume.restrict (Ioc a b)
  let K : ℝ → ℝ → ℝ:=fun s t => if t ≤ s then h' s*g t else 0
  obtain ⟨M, hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hh'
  set M' : ℝ:=max M 0
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μI.prod μI):=by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => h' p.1) (μI.prod μI) :=
      (hh'.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self).comp_fst
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.2) (μI.prod μI) :=
      hg.aestronglyMeasurable.comp_snd
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      isClosed_le continuous_snd continuous_fst |>.measurableSet
    exact (h1.mul h2).indicator hset |>.congr (Eventually.of_forall fun p => by
      simp [Function.uncurry, K, Set.indicator])
  have hK_int : Integrable (Function.uncurry K) (μI.prod μI):=by
    have hdom : Integrable (fun p : ℝ × ℝ => M'*‖g p.2‖) (μI.prod μI) :=
      (integrable_const M').mul_prod hg.norm
    refine hdom.mono' hK_meas ?_
    have hmem1 : ∀ᵐ p ∂(μI.prod μI), p.1 ∈ Ioc a b :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hmem1] with p hp
    simp only [Function.uncurry, K]
    split_ifs
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        ((hM p.1 (Ioc_subset_Icc_self hp)).trans (le_max_left M 0)) (norm_nonneg _)
    · rw [norm_zero]; positivity
  have hswap:=integral_integral_swap hK_int
  have hlhs : ∫ s, ∫ t, K s t ∂μI ∂μI = ∫ s in a..b, h' s*(∫ t in a..s, g t):=by
    rw [integral_of_le hab]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsub : ∫ t, K s t ∂μI = ∫ t in Ioc a s, h' s*g t:=by
      have : ∫ t, K s t ∂μI = ∫ t, Set.indicator (Iic s) (fun t => h' s*g t) t ∂μI:=by
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
        by_cases ht : t ≤ s <;> simp [K, Set.indicator, ht]
      rw [this, MeasureTheory.integral_indicator measurableSet_Iic]
      congr 1; simp only [μI, Measure.restrict_restrict measurableSet_Iic]
      congr 1; ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hs.2⟩⟩
    rw [hsub, MeasureTheory.integral_const_mul, ← integral_of_le hs.1.le]
  have hrhs : ∫ t, ∫ s, K s t ∂μI ∂μI=h b*(∫ t in a..b, g t) - ∫ t in a..b, h t*g t:=by
    have hinner : ∫ t, ∫ s, K s t ∂μI ∂μI = ∫ t in Ioc a b, (h b-h t)*g t:=by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hsub : ∫ s, K s t ∂μI = ∫ s in Ioc t b, h' s*g t:=by
        have h1 : ∫ s, K s t ∂μI = ∫ s, Set.indicator (Ici t) (fun s => h' s*g t) s ∂μI:=by
          refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s => ?_)
          by_cases hs : t ≤ s <;> simp [K, Set.indicator, hs]
        rw [h1, MeasureTheory.integral_indicator measurableSet_Ici]
        have hset_eq : Ici t ∩ Ioc a b=Ico t b ∪ {b}:=by
          ext s; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_union, mem_Ico, mem_singleton_iff]
          constructor
          · rintro ⟨h1, _, h3⟩
            rcases h3.eq_or_lt with rfl | hlt
            · exact Or.inr rfl
            · exact Or.inl ⟨h1, hlt⟩
          · rintro (⟨h1, h2⟩ | rfl)
            · exact ⟨h1, lt_of_lt_of_le ht.1 h1, h2.le⟩
            · exact ⟨ht.2, lt_of_lt_of_le ht.1 ht.2, le_rfl⟩
        have hvol_eq : (volume.restrict (Ici t ∩ Ioc a b))=volume.restrict (Ioc t b):=by
          rw [show volume.restrict (Ici t ∩ Ioc a b)=volume.restrict (Icc t b) by
            congr 1; ext s; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
            exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, lt_of_lt_of_le ht.1 h1, h2⟩⟩]
          exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
        simp only [μI, Measure.restrict_restrict measurableSet_Ici, hvol_eq]
      rw [hsub, MeasureTheory.integral_mul_const, ← integral_of_le ht.2]
      have hftc:=integral_eq_sub_of_hasDerivAt_of_le ht.2
        (fun s hs => (hh s ⟨ht.1.le.trans hs.1, hs.2⟩).continuousAt.continuousWithinAt)
        (fun s hs => hh s ⟨ht.1.le.trans hs.1.le, hs.2.le⟩)
        ((hh'.mono (Icc_subset_Icc_left ht.1.le)).intervalIntegrable_of_Icc ht.2)
      rw [hftc]
    rw [hinner]
    have h1 : IntegrableOn (fun t => h b*g t) (Ioc a b):=hg.const_mul (h b)
    have hhc : ContinuousOn h (Icc a b):=fun s hs => (hh s hs).continuousAt.continuousWithinAt
    have h2 : IntegrableOn (fun t => h t*g t) (Ioc a b):=by
      obtain ⟨H, hH⟩:=isCompact_Icc.exists_bound_of_continuousOn hhc
      refine (hg.norm.const_mul (max H 0)).mono'
        ((hhc.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioc_subset_Icc_self).mul hg.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hH t (Ioc_subset_Icc_self ht)).trans (le_max_left H 0)) (norm_nonneg _)
    have heq : (fun t => (h b-h t)*g t)=fun t => h b*g t-h t*g t:=by ext t; ring
    rw [heq, MeasureTheory.integral_sub h1 h2, MeasureTheory.integral_const_mul,
      integral_of_le hab, integral_of_le hab]
  rw [← hlhs, ← hrhs]
  exact hswap
end RelaxedVarB
section RelaxedVarC
structure H1Per (m : ℕ) where
  ψ₀ : EuclideanSpace ℝ (Fin m)
  g : ℝ → EuclideanSpace ℝ (Fin m)
  hg_per : Function.Periodic g (2*π)
  hg_mem : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) (2*π)))
  hmean : ∫ t in (0 : ℝ)..2*π, g t=0
noncomputable def perWrap {E : Type*} (g : ℝ → E) (s : ℝ) : E :=
  g (toIcoMod Real.two_pi_pos 0 s)
lemma perWrap_periodic {E : Type*} (g : ℝ → E) : Function.Periodic (perWrap g) (2*π):=by
  intro s
  simp only [perWrap, toIcoMod_add_right]
lemma perWrap_eq_on_Ico {E : Type*} (g : ℝ → E) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) (2*π)) :
    perWrap g s=g s:=by
  have hs' : s ∈ Ico (0 : ℝ) (0+2*π):=by simpa [zero_add] using hs
  simp only [perWrap, (toIcoMod_eq_self Real.two_pi_pos).mpr hs']
lemma perWrap_ae_eq {E : Type*} (g : ℝ → E) :
    perWrap g =ᵐ[volume.restrict (Ioc (0 : ℝ) (2*π))] g:=by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact perWrap_eq_on_Ico g ⟨hs.1.le, hs.2⟩
namespace H1Per
variable {m : ℕ}
noncomputable def eval (ψ : H1Per m) (s : ℝ) : EuclideanSpace ℝ (Fin m) :=
  ψ.ψ₀ + ∫ t in (0 : ℝ)..s, ψ.g t
lemma hg_int_Ioc (ψ : H1Per m) : IntegrableOn ψ.g (Ioc (0 : ℝ) (2*π)) :=
  ψ.hg_mem.integrable one_le_two
lemma hg_int_any (ψ : H1Per m) (a b : ℝ) : IntervalIntegrable ψ.g volume a b:=by
  have hint_per : ∀ k : ℤ, IntervalIntegrable ψ.g volume (k*(2*π)) ((k+1)*(2*π)):=by
    intro k
    have h0 : IntervalIntegrable ψ.g volume 0 (2*π) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr ψ.hg_int_Ioc
    have hshift:=h0.comp_sub_right (k*(2*π))
    have heq : (fun t => ψ.g (t-(k : ℝ)*(2*π))) = ψ.g:=funext fun t => by
      have hp:=ψ.hg_per.int_mul (-k) t
      simpa [zsmul_eq_mul, sub_eq_add_neg] using hp
    rw [heq] at hshift
    simpa [add_mul, one_mul, zero_add, add_comm] using hshift
  have hint_floor : ∀ n : ℕ, IntervalIntegrable ψ.g volume (-(n : ℝ)*(2*π)) ((n : ℝ)*(2*π)):=by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hL : IntervalIntegrable ψ.g volume (-((n : ℝ)+1)*(2*π)) (-(n : ℝ)*(2*π)):=by
        have hp:=hint_per (-(n : ℤ)-1)
        push_cast at hp
        convert hp using 2 <;> ring
      have hR : IntervalIntegrable ψ.g volume ((n : ℝ)*(2*π)) (((n : ℝ)+1)*(2*π)):=by
        have hp:=hint_per (n : ℤ)
        push_cast at hp
        exact hp
      have hcat:=(hL.trans ih).trans hR
      simpa [Nat.cast_succ] using hcat
  obtain ⟨N, hN⟩:=exists_nat_ge (max |a| |b| / (2*π))
  have h2pi : (0 : ℝ) < 2*π:=Real.two_pi_pos
  have ha_mem : a ∈ uIcc (-(N : ℝ)*(2*π)) ((N : ℝ)*(2*π)):=by
    rw [uIcc_of_le (by nlinarith)]
    have habs : |a| ≤ (N : ℝ)*(2*π):=by
      have:=(div_le_iff₀ h2pi).mp ((div_le_div_of_nonneg_right (le_max_left |a| |b|) h2pi.le).trans hN)
      linarith
    exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩
  have hb_mem : b ∈ uIcc (-(N : ℝ)*(2*π)) ((N : ℝ)*(2*π)):=by
    rw [uIcc_of_le (by nlinarith)]
    have habs : |b| ≤ (N : ℝ)*(2*π):=by
      have:=(div_le_iff₀ h2pi).mp ((div_le_div_of_nonneg_right (le_max_right |a| |b|) h2pi.le).trans hN)
      linarith
    exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2⟩
  exact (hint_floor N).mono_set (uIcc_subset_uIcc ha_mem hb_mem)
lemma eval_sub (ψ : H1Per m) (a b : ℝ) : ψ.eval b - ψ.eval a = ∫ t in a..b, ψ.g t:=by
  dsimp only [eval]
  rw [add_sub_add_left_eq_sub, ← integral_add_adjacent_intervals
    (ψ.hg_int_any 0 a) (ψ.hg_int_any a b), add_sub_cancel_left]
lemma eval_periodic (ψ : H1Per m) : Function.Periodic ψ.eval (2*π):=by
  intro s
  have hdiff : ψ.eval (s+2*π) - ψ.eval s = ∫ t in s..s+2*π, ψ.g t :=
    ψ.eval_sub s (s+2*π)
  have hper:=ψ.hg_per.intervalIntegral_add_eq s 0
  rw [zero_add, ψ.hmean] at hper
  exact sub_eq_zero.mp (hdiff.trans hper)
lemma eval_continuous (ψ : H1Per m) : Continuous ψ.eval:=by
  rw [continuous_iff_continuousAt]
  intro s
  have hprim:=continuousOn_primitive_interval (μ:=volume)
    (a:=s-1) (b:=s+1)
    (by
      rw [uIcc_of_le (by linarith)]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        (ψ.hg_int_any (s-1) (s+1))).congr_set_ae Ioc_ae_eq_Icc.symm)
  have hcont : ContinuousAt (fun x => ψ.eval (s-1) + ∫ t in (s-1)..x, ψ.g t) s :=
    continuousAt_const.add ((hprim.continuousAt (by
      rw [uIcc_of_le (by linarith)]
      exact Icc_mem_nhds (by linarith) (by linarith))))
  have heq' : ψ.eval=fun x => ψ.eval (s-1) + ∫ t in (s-1)..x, ψ.g t :=
    funext fun x => eq_add_of_sub_eq' (ψ.eval_sub (s-1) x)
  rw [heq']; exact hcont
noncomputable def energy (ψ : H1Per m) : ℝ :=
  ∫ s in (0 : ℝ)..2*π, ‖ψ.g s‖ ^ 2
noncomputable def mass (ψ : H1Per m) : ℝ :=
  ∫ s in (0 : ℝ)..2*π, ‖ψ.eval s‖ ^ 2
lemma H1Per.hg_mem_Ioc {m : ℕ} (ψ : H1Per m) (a b : ℝ) :
    MemLp ψ.g 2 (volume.restrict (Ioc a b)):=by
  have h2pi:=Real.two_pi_pos
  have hcov : ∀ k : ℤ, MemLp ψ.g 2 (volume.restrict (Ioc ((k : ℝ)*(2*π)) (((k : ℝ)+1)*(2*π)))):=by
    intro k
    have hmp:=(measurePreserving_add_right volume (-(k : ℝ)*(2*π))).restrict_preimage_emb
      (measurableEmbedding_addRight _)
    have hset : (fun x : ℝ => x + -(k : ℝ)*(2*π)) ⁻¹' Ioc (0 : ℝ) (2*π) =
        Ioc ((k : ℝ)*(2*π)) (((k : ℝ)+1)*(2*π)):=by
      ext x; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmp' : MeasurePreserving (fun x : ℝ => x + -(k : ℝ)*(2*π))
        (volume.restrict (Ioc ((k : ℝ)*(2*π)) (((k : ℝ)+1)*(2*π))))
        (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
      have h0:=(measurePreserving_add_right volume (-(k : ℝ)*(2*π))).restrict_preimage_emb
        (measurableEmbedding_addRight (-(k : ℝ)*(2*π))) (Ioc (0 : ℝ) (2*π))
      rw [show (· + -(k : ℝ)*(2*π)) ⁻¹' Ioc (0 : ℝ) (2*π) =
        Ioc ((k : ℝ)*(2*π)) (((k : ℝ)+1)*(2*π)) from hset] at h0
      exact h0
    have hpull : MemLp (fun x => ψ.g (x + -(k : ℝ)*(2*π))) 2
        (volume.restrict (Ioc ((k : ℝ)*(2*π)) (((k : ℝ)+1)*(2*π)))) :=
      ψ.hg_mem.comp_measurePreserving hmp'
    exact hpull.ae_eq (Eventually.of_forall fun x => by
      have hp:=ψ.hg_per.int_mul (-k) x
      simpa [zsmul_eq_mul, neg_mul] using hp)
  obtain ⟨N, hN⟩:=exists_nat_ge (max |a| |b| / (2*π))
  have hfin : ∀ n : ℕ, MemLp ψ.g 2 (volume.restrict (Ioc (-(n : ℝ)*(2*π)) ((n : ℝ)*(2*π)))):=by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hL : MemLp ψ.g 2 (volume.restrict (Ioc (-((n : ℝ)+1)*(2*π)) (-(n : ℝ)*(2*π)))):=by
        have hp:=hcov (-(n : ℤ)-1); push_cast at hp
        have h1 : (-(n : ℝ)-1)*(2*π) = -((n : ℝ)+1)*(2*π):=by ring
        have h2 : (-(n : ℝ)-1+1)*(2*π) = -(n : ℝ)*(2*π):=by ring
        rwa [h1, h2] at hp
      have hR : MemLp ψ.g 2 (volume.restrict (Ioc ((n : ℝ)*(2*π)) (((n : ℝ)+1)*(2*π)))):=by
        have hp:=hcov (n : ℤ); push_cast at hp; exact hp
      have hU:=memLp_union_set measurableSet_Ioc (measurableSet_Ioc.union measurableSet_Ioc) hL
        (memLp_union_set measurableSet_Ioc measurableSet_Ioc ih hR)
      refine hU.mono_measure (Measure.restrict_mono (show Ioc (-((n : ℕ).succ : ℝ)*(2*π)) (((n : ℕ).succ : ℝ)*(2*π)) ⊆ _ from fun x ⟨hx1, hx2⟩ => ?_) le_rfl)
      push_cast at hx1 hx2
      by_cases h1 : x ≤ -(n : ℝ)*(2*π)
      · exact Or.inl ⟨by linarith, h1⟩
      · by_cases h2 : x ≤ (n : ℝ)*(2*π)
        · exact Or.inr (Or.inl ⟨lt_of_not_ge h1, h2⟩)
        · exact Or.inr (Or.inr ⟨lt_of_not_ge h2, by linarith⟩)
  refine (hfin N).mono_measure (Measure.restrict_mono (show Ioc a b ⊆ Ioc (-(N : ℝ)*(2*π)) ((N : ℝ)*(2*π)) from fun x ⟨hx1, hx2⟩ => ?_) le_rfl)
  have ha_bd : |a| ≤ (N : ℝ)*(2*π) :=
    (div_le_iff₀ h2pi).mp ((div_le_div_of_nonneg_right (le_max_left |a| |b|) h2pi.le).trans hN)
  have hb_bd : |b| ≤ (N : ℝ)*(2*π) :=
    (div_le_iff₀ h2pi).mp ((div_le_div_of_nonneg_right (le_max_right |a| |b|) h2pi.le).trans hN)
  exact ⟨by linarith [(abs_le.mp ha_bd).1], by linarith [(abs_le.mp hb_bd).2]⟩
noncomputable def shift (ψ : H1Per m) (t₀ : ℝ) : H1Per m where
  ψ₀:=ψ.eval t₀
  g:=fun s => ψ.g (s+t₀)
  hg_per:=fun s => by simpa [add_assoc, add_comm, add_left_comm] using ψ.hg_per (s+t₀)
  hg_mem:=by
    have hmp:=(measurePreserving_add_right volume t₀).restrict_preimage_emb (measurableEmbedding_addRight t₀)
    have hset : (fun s : ℝ => s+t₀) ⁻¹' Ioc t₀ (t₀+2*π)=Ioc 0 (2*π):=by
      ext s; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmp' : MeasurePreserving (fun s : ℝ => s+t₀)
        (volume.restrict (Ioc (0 : ℝ) (2*π))) (volume.restrict (Ioc t₀ (t₀+2*π))):=by
      have h0:=(measurePreserving_add_right volume t₀).restrict_preimage_emb
        (measurableEmbedding_addRight t₀) (Ioc t₀ (t₀+2*π))
      rw [show (· + t₀) ⁻¹' Ioc t₀ (t₀+2*π)=Ioc (0 : ℝ) (2*π) from hset] at h0
      exact h0
    exact (H1Per.hg_mem_Ioc ψ t₀ (t₀+2*π)).comp_measurePreserving hmp'
  hmean:=by
    have h:=integral_comp_add_right ψ.g t₀ (a:=(0 : ℝ)) (b:=2*π)
    rw [zero_add, add_comm (2*π) t₀, ψ.hg_per.intervalIntegral_add_eq t₀ 0, zero_add, ψ.hmean] at h
    exact h
lemma shift_eval (ψ : H1Per m) (t₀ s : ℝ) : (ψ.shift t₀).eval s = ψ.eval (s+t₀):=by
  have h:=integral_comp_add_right ψ.g t₀ (a:=(0 : ℝ)) (b:=s)
  rw [zero_add] at h
  have hsub:=ψ.eval_sub t₀ (s+t₀)
  change ψ.eval t₀ + ∫ t in (0 : ℝ)..s, ψ.g (t+t₀) = ψ.eval (s+t₀)
  rw [h, ← hsub, add_sub_cancel]
lemma shift_energy (ψ : H1Per m) (t₀ : ℝ) : (ψ.shift t₀).energy = ψ.energy:=by
  have h:=integral_comp_add_right (fun s => ‖ψ.g s‖ ^ 2) t₀ (a:=(0 : ℝ)) (b:=2*π)
  have hper : Function.Periodic (fun s => ‖ψ.g s‖ ^ 2) (2*π):=fun s => by simp [ψ.hg_per s]
  rw [zero_add, add_comm (2*π) t₀, hper.intervalIntegral_add_eq t₀ 0, zero_add] at h
  exact h
lemma shift_mass (ψ : H1Per m) (t₀ : ℝ) : (ψ.shift t₀).mass = ψ.mass:=by
  have hper : Function.Periodic (fun s => ‖ψ.eval s‖ ^ 2) (2*π):=fun s => by simp [ψ.eval_periodic s]
  dsimp only [mass]
  simp_rw [shift_eval]
  have h:=integral_comp_add_right (fun s => ‖ψ.eval s‖ ^ 2) t₀ (a:=(0 : ℝ)) (b:=2*π)
  rw [zero_add, add_comm (2*π) t₀, hper.intervalIntegral_add_eq t₀ 0, zero_add] at h
  exact h
noncomputable def signVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) : E :=
  open Classical in if v=0 then 0 else ‖v‖⁻¹ • v
def Admissible (ψ : H1Per m) : Prop :=
  ψ.mass=1 ∧ ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
    AEStronglyMeasurable u (volume.restrict (Ioc (0 : ℝ) (2*π))) ∧
    (∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ‖u s‖ ≤ 1) ∧
    (∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ψ.eval s ≠ 0 → u s=signVec (ψ.eval s)) ∧
    ∫ s in (0 : ℝ)..2*π, u s=0
lemma Admissible.shift {ψ : H1Per m} (hψ : ψ.Admissible) (t₀ : ℝ) : (ψ.shift t₀).Admissible:=by
  obtain ⟨hmass, u, hum, hubd, husgn, huint⟩:=hψ
  let uExt:=perWrap u
  refine ⟨by rw [shift_mass]; exact hmass, fun s => uExt (s+t₀), ?_, ?_, ?_, ?_⟩
  ·
    have hqmp : MeasurePreserving (fun s : ℝ => s+t₀)
        (volume.restrict (Ioc 0 (2*π))) (volume.restrict (Ioc t₀ (t₀+2*π))):=by
      have hm:=(measurePreserving_add_right volume t₀).restrict_preimage_emb
        (measurableEmbedding_addRight t₀) (Ioc t₀ (t₀+2*π))
      rw [show (· + t₀) ⁻¹' Ioc t₀ (t₀+2*π)=Ioc (0 : ℝ) (2*π) from by
        ext s; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at hm
      exact hm
    have h2pi:=Real.two_pi_pos
    have hu_per : Function.Periodic uExt (2*π):=perWrap_periodic u
    have hu_ae : uExt =ᵐ[volume.restrict (Ioc (0 : ℝ) (2*π))] u:=perWrap_ae_eq u
    have hu_meas : AEStronglyMeasurable uExt (volume.restrict (Ioc (0 : ℝ) (2*π))):=hum.congr hu_ae.symm
    have hcov : ∀ k : ℤ, AEStronglyMeasurable uExt
        (volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π))):=by
      intro k
      have hm : MeasurePreserving (fun x : ℝ => x + -(k : ℝ)*(2*π))
          (volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π)))
          (volume.restrict (Ioc 0 (2*π))):=by
        have h0:=(measurePreserving_add_right volume (-(k : ℝ)*(2*π))).restrict_preimage_emb
          (measurableEmbedding_addRight (-(k : ℝ)*(2*π))) (Ioc (0 : ℝ) (2*π))
        rw [show (· + -(k : ℝ)*(2*π)) ⁻¹' Ioc (0 : ℝ) (2*π) =
          Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) from by
          ext x; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at h0
        exact h0
      have h:=hu_meas.comp_quasiMeasurePreserving hm.quasiMeasurePreserving
      exact h.congr (Eventually.of_forall fun x => by
        have hp:=hu_per.int_mul (-k) x; simpa [zsmul_eq_mul, neg_mul] using hp)
    let k : ℤ:=⌊t₀/(2*π)⌋
    have hk_le : (k : ℝ)*(2*π) ≤ t₀:=(le_div_iff₀ h2pi).mp (Int.floor_le _)
    have hk_gt : t₀ < ((k : ℝ)+1)*(2*π):=(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    have hsub_u : Ioc t₀ (t₀+2*π) ⊆
        Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) ∪
        Ioc (((k : ℝ)+1)*(2*π)) (((k : ℝ)+1)*(2*π)+2*π):=by
      intro x ⟨hx1, hx2⟩
      by_cases hx : x ≤ ((k : ℝ)+1)*(2*π)
      · exact Or.inl ⟨lt_of_le_of_lt hk_le hx1, by linarith⟩
      · exact Or.inr ⟨lt_of_not_ge hx, by linarith⟩
    have hm_t0 : AEStronglyMeasurable uExt (volume.restrict (Ioc t₀ (t₀+2*π))):=by
      let s1:=Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π)
      let s2:=Ioc (((k : ℝ)+1)*(2*π)) (((k : ℝ)+1)*(2*π)+2*π)
      have h1 : AEStronglyMeasurable (Set.indicator s1 uExt) (volume.restrict (s1 ∪ s2)):=by
        rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_self_of_subset_left Set.subset_union_left]
        exact hcov k
      have h2 : AEStronglyMeasurable (Set.indicator s1ᶜ uExt) (volume.restrict (s1 ∪ s2)):=by
        rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc.compl, Measure.restrict_restrict measurableSet_Ioc.compl]
        exact (by simpa [Int.cast_add, Int.cast_one] using hcov (k+1) : AEStronglyMeasurable uExt (volume.restrict s2)).mono_measure
          (Measure.restrict_mono (show s1ᶜ ∩ (s1 ∪ s2) ⊆ s2 from fun x ⟨hx2, hx1⟩ => hx1.resolve_left hx2) le_rfl)
      have hu:=(h1.add h2).congr (Eventually.of_forall fun x => by
        by_cases hx : x ∈ s1
        · change Set.indicator s1 uExt x+Set.indicator s1ᶜ uExt x=uExt x
          rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (by simp [hx]), add_zero]
        · change Set.indicator s1 uExt x+Set.indicator s1ᶜ uExt x=uExt x
          rw [Set.indicator_of_notMem hx, Set.indicator_of_mem (by simp [hx]), zero_add])
      exact hu.mono_measure (Measure.restrict_mono hsub_u le_rfl)
    exact hm_t0.comp_quasiMeasurePreserving hqmp.quasiMeasurePreserving
  ·
    have h2pi:=Real.two_pi_pos
    have hu_per : Function.Periodic uExt (2*π):=perWrap_periodic u
    have hbd0 : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ‖uExt s‖ ≤ 1:=by
      filter_upwards [perWrap_ae_eq u, hubd] with s hs hb; change ‖perWrap u s‖ ≤ 1; rwa [hs]
    have hcov : ∀ k : ℤ, ∀ᵐ s ∂(volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π))),
        ‖uExt s‖ ≤ 1:=by
      intro k
      have hm : MeasurePreserving (fun x : ℝ => x + -(k : ℝ)*(2*π))
          (volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π)))
          (volume.restrict (Ioc 0 (2*π))):=by
        have h0:=(measurePreserving_add_right volume (-(k : ℝ)*(2*π))).restrict_preimage_emb
          (measurableEmbedding_addRight (-(k : ℝ)*(2*π))) (Ioc (0 : ℝ) (2*π))
        rw [show (· + -(k : ℝ)*(2*π)) ⁻¹' Ioc (0 : ℝ) (2*π) =
          Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) from by
          ext x; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at h0
        exact h0
      filter_upwards [hm.quasiMeasurePreserving.ae hbd0] with x hx
      have hp : uExt (x + -(k : ℝ)*(2*π))=uExt x:=by
        have:=hu_per.int_mul (-k) x; simpa [zsmul_eq_mul, neg_mul] using this
      rwa [hp] at hx
    let k : ℤ:=⌊t₀/(2*π)⌋
    have hk_le : (k : ℝ)*(2*π) ≤ t₀:=(le_div_iff₀ h2pi).mp (Int.floor_le _)
    have hk_gt : t₀ < ((k : ℝ)+1)*(2*π):=(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    have hsub_u : Ioc t₀ (t₀+2*π) ⊆
        Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) ∪
        Ioc (((k : ℝ)+1)*(2*π)) (((k : ℝ)+1)*(2*π)+2*π):=by
      intro x ⟨hx1, hx2⟩
      by_cases hx : x ≤ ((k : ℝ)+1)*(2*π)
      · exact Or.inl ⟨lt_of_le_of_lt hk_le hx1, by linarith⟩
      · exact Or.inr ⟨lt_of_not_ge hx, by linarith⟩
    have h_u : ∀ᵐ x ∂(volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) ∪
        Ioc (((k : ℝ)+1)*(2*π)) (((k : ℝ)+1)*(2*π)+2*π))), ‖uExt x‖ ≤ 1:=by
      rw [ae_restrict_union_iff]; exact ⟨hcov k, by simpa [Int.cast_add, Int.cast_one] using hcov (k+1)⟩
    have h_t0 : ∀ᵐ x ∂(volume.restrict (Ioc t₀ (t₀+2*π))), ‖uExt x‖ ≤ 1 :=
      ae_mono (Measure.restrict_mono hsub_u le_rfl) h_u
    have hmp : MeasurePreserving (fun s : ℝ => s+t₀)
        (volume.restrict (Ioc 0 (2*π))) (volume.restrict (Ioc t₀ (t₀+2*π))):=by
      have h0:=(measurePreserving_add_right volume t₀).restrict_preimage_emb
        (measurableEmbedding_addRight t₀) (Ioc t₀ (t₀+2*π))
      rw [show (· + t₀) ⁻¹' Ioc t₀ (t₀+2*π)=Ioc (0 : ℝ) (2*π) from by
        ext s; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at h0
      exact h0
    exact hmp.quasiMeasurePreserving.ae h_t0
  ·
    have h2pi:=Real.two_pi_pos
    have hu_per : Function.Periodic uExt (2*π):=perWrap_periodic u
    have hsgn0 : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ψ.eval s ≠ 0 → uExt s=signVec (ψ.eval s):=by
      filter_upwards [perWrap_ae_eq u, husgn] with s hs hsg hne; change perWrap u s=_; rw [hs]; exact hsg hne
    have hcov : ∀ k : ℤ, ∀ᵐ s ∂(volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π))),
        ψ.eval s ≠ 0 → uExt s=signVec (ψ.eval s):=by
      intro k
      have hm : MeasurePreserving (fun x : ℝ => x + -(k : ℝ)*(2*π))
          (volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π)))
          (volume.restrict (Ioc 0 (2*π))):=by
        have h0:=(measurePreserving_add_right volume (-(k : ℝ)*(2*π))).restrict_preimage_emb
          (measurableEmbedding_addRight (-(k : ℝ)*(2*π))) (Ioc (0 : ℝ) (2*π))
        rw [show (· + -(k : ℝ)*(2*π)) ⁻¹' Ioc (0 : ℝ) (2*π) =
          Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) from by
          ext x; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at h0
        exact h0
      filter_upwards [hm.quasiMeasurePreserving.ae hsgn0] with x hx
      have h1 : uExt (x + -(k : ℝ)*(2*π))=uExt x:=by
        have:=hu_per.int_mul (-k) x; simpa [zsmul_eq_mul, neg_mul] using this
      have h2 : ψ.eval (x + -(k : ℝ)*(2*π)) = ψ.eval x:=by
        have:=ψ.eval_periodic.int_mul (-k) x; simpa [zsmul_eq_mul, neg_mul] using this
      rwa [h1, h2] at hx
    let k : ℤ:=⌊t₀/(2*π)⌋
    have hk_le : (k : ℝ)*(2*π) ≤ t₀:=(le_div_iff₀ h2pi).mp (Int.floor_le _)
    have hk_gt : t₀ < ((k : ℝ)+1)*(2*π):=(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    have hsub_u : Ioc t₀ (t₀+2*π) ⊆
        Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) ∪
        Ioc (((k : ℝ)+1)*(2*π)) (((k : ℝ)+1)*(2*π)+2*π):=by
      intro x ⟨hx1, hx2⟩
      by_cases hx : x ≤ ((k : ℝ)+1)*(2*π)
      · exact Or.inl ⟨lt_of_le_of_lt hk_le hx1, by linarith⟩
      · exact Or.inr ⟨lt_of_not_ge hx, by linarith⟩
    have h_u : ∀ᵐ x ∂(volume.restrict (Ioc ((k : ℝ)*(2*π)) ((k : ℝ)*(2*π)+2*π) ∪
        Ioc (((k : ℝ)+1)*(2*π)) (((k : ℝ)+1)*(2*π)+2*π))),
        ψ.eval x ≠ 0 → uExt x=signVec (ψ.eval x):=by
      rw [ae_restrict_union_iff]; exact ⟨hcov k, by simpa [Int.cast_add, Int.cast_one] using hcov (k+1)⟩
    have h_t0 : ∀ᵐ x ∂(volume.restrict (Ioc t₀ (t₀+2*π))), ψ.eval x ≠ 0 → uExt x=signVec (ψ.eval x) :=
      ae_mono (Measure.restrict_mono hsub_u le_rfl) h_u
    have hmp : MeasurePreserving (fun s : ℝ => s+t₀)
        (volume.restrict (Ioc 0 (2*π))) (volume.restrict (Ioc t₀ (t₀+2*π))):=by
      have h0:=(measurePreserving_add_right volume t₀).restrict_preimage_emb
        (measurableEmbedding_addRight t₀) (Ioc t₀ (t₀+2*π))
      rw [show (· + t₀) ⁻¹' Ioc t₀ (t₀+2*π)=Ioc (0 : ℝ) (2*π) from by
        ext s; simp only [mem_preimage, mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith] at h0
      exact h0
    have h:=hmp.quasiMeasurePreserving.ae h_t0
    filter_upwards [h] with s hs; simpa [shift_eval] using hs
  ·
    have h:=integral_comp_add_right uExt t₀ (a:=(0 : ℝ)) (b:=2*π)
    rw [zero_add, add_comm (2*π) t₀, (perWrap_periodic u).intervalIntegral_add_eq t₀ 0, zero_add] at h
    rw [h, integral_of_le Real.two_pi_pos.le,
      MeasureTheory.integral_congr_ae (perWrap_ae_eq u),
      ← integral_of_le Real.two_pi_pos.le, huint]
end H1Per
end RelaxedVarC
section RelaxedVarD
lemma H1Per.signVec_norm_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    ‖H1Per.signVec v‖ ≤ 1:=by
  classical
  unfold H1Per.signVec
  split_ifs with h
  · simp
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
lemma H1Per.signVec_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E} (hv : v ≠ 0) :
    H1Per.signVec v=‖v‖⁻¹ • v:=by
  classical
  simp [H1Per.signVec, hv]
lemma H1Per.signVec_smul_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c) (v : E) :
    H1Per.signVec (c • v)=H1Per.signVec v:=by
  classical
  unfold H1Per.signVec
  by_cases hv : v=0
  · simp [hv]
  · have hcv : c • v ≠ 0:=smul_ne_zero hc.ne' hv
    simp only [hv, hcv, ↓reduceIte, norm_smul, Real.norm_of_nonneg hc.le, mul_inv_rev, smul_smul]
    congr 1; field_simp [hc.ne']
noncomputable def H1Per.smul {m : ℕ} (c : ℝ) (ψ : H1Per m) : H1Per m where
  ψ₀:=c • ψ.ψ₀
  g:=fun s => c • ψ.g s
  hg_per:=fun s => by simp [ψ.hg_per s]
  hg_mem:=ψ.hg_mem.const_smul c
  hmean:=by rw [intervalIntegral.integral_smul, ψ.hmean, smul_zero]
lemma H1Per.smul_eval {m : ℕ} (c : ℝ) (ψ : H1Per m) (s : ℝ) :
    (ψ.smul c).eval s=c • ψ.eval s:=by
  simp only [H1Per.eval, H1Per.smul, intervalIntegral.integral_smul, smul_add]
lemma H1Per.smul_mass {m : ℕ} (c : ℝ) (ψ : H1Per m) :
    (ψ.smul c).mass=c ^ 2 * ψ.mass:=by
  simp only [H1Per.mass, H1Per.smul_eval, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    intervalIntegral.integral_const_mul]
lemma H1Per.smul_energy {m : ℕ} (c : ℝ) (ψ : H1Per m) :
    (ψ.smul c).energy=c ^ 2 * ψ.energy:=by
  simp only [H1Per.energy, H1Per.smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    intervalIntegral.integral_const_mul]
lemma H1Per.Admissible.smul_pos {m : ℕ} {ψ : H1Per m} {c : ℝ} (hc : 0 < c)
    (hm : (ψ.smul c).mass=1)
    (hu : ∃ u : ℝ → EuclideanSpace ℝ (Fin m),
      AEStronglyMeasurable u (volume.restrict (Ioc (0 : ℝ) (2*π))) ∧
      (∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ‖u s‖ ≤ 1) ∧
      (∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ψ.eval s ≠ 0 → u s=H1Per.signVec (ψ.eval s)) ∧
      ∫ s in (0 : ℝ)..2*π, u s=0) :
    (ψ.smul c).Admissible:=by
  obtain ⟨u, hum, hubd, husgn, huint⟩:=hu
  refine ⟨hm, u, hum, hubd, ?_, huint⟩
  filter_upwards [husgn] with s hs hne
  rw [H1Per.smul_eval] at hne ⊢
  have hv : ψ.eval s ≠ 0:=fun h => hne (by simp [h])
  rw [hs hv, H1Per.signVec_smul_pos hc]
end RelaxedVarD
section EulerLagrange
lemma du_bois_reymond_Icc {m : ℕ} {c d : ℝ} (hcd : c < d)
    {g f : ℝ → EuclideanSpace ℝ (Fin m)}
    (hg : MemLp g 2 (volume.restrict (Ioc c d)))
    (hf : ContinuousOn f (Icc c d))
    (hvar : ∀ h : ℝ → EuclideanSpace ℝ (Fin m),
      MemLp h 2 (volume.restrict (Ioc c d)) →
      ∫ t in c..d, h t=0 →
      ∫ s in c..d, inner ℝ (g s) (h s) = ∫ s in c..d, inner ℝ (f s) (∫ t in c..s, h t)) :
    ∃ avg : EuclideanSpace ℝ (Fin m),
      ∀ᵐ s ∂(volume.restrict (Ioc c d)), g s=avg - ∫ t in c..s, f t:=by
  let F : ℝ → EuclideanSpace ℝ (Fin m):=fun s => ∫ t in c..s, f t
  have hF_d : ∀ s ∈ Icc c d, HasDerivWithinAt F (f s) (Icc c d) s:=fun s hs => by
    let fExt : ℝ → EuclideanSpace ℝ (Fin m):=fun x => f (max c (min d x))
    have hclamp_cont : Continuous (fun x : ℝ => max c (min d x)) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ x : ℝ, max c (min d x) ∈ Icc c d:=fun x =>
      ⟨le_max_left c _, max_le hcd.le (min_le_left d x)⟩
    have hfExt_cont : Continuous fExt:=hf.comp_continuous hclamp_cont hclamp_mem
    have hhd:=integral_hasDerivAt_right (hfExt_cont.intervalIntegrable c s)
      (hfExt_cont.stronglyMeasurableAtFilter _ _) hfExt_cont.continuousAt
    have heq_s : fExt s=f s:=by simp [fExt, min_eq_right hs.2, max_eq_right hs.1]
    have hhd' : HasDerivWithinAt (fun x => ∫ t in c..x, fExt t) (f s) (Icc c d) s:=by
      rw [heq_s] at hhd; exact hhd.hasDerivWithinAt
    refine hhd'.congr (fun x hx => integral_congr fun t ht => ?_) ?_
    · rw [uIcc_of_le hx.1] at ht; simp [fExt, min_eq_right (ht.2.trans hx.2), max_eq_right ht.1]
    · exact integral_congr fun t ht => by
        rw [uIcc_of_le hs.1] at ht; simp [fExt, min_eq_right (ht.2.trans hs.2), max_eq_right ht.1]
  have hF_cont : ContinuousOn F (Icc c d):=fun s hs => (hF_d s hs).continuousWithinAt
  have hF_mem : MemLp F 2 (volume.restrict (Ioc c d)):=continuousOn_memLp_Ioc hF_cont
  have hibp_vec : ∀ h : ℝ → EuclideanSpace ℝ (Fin m),
      MemLp h 2 (volume.restrict (Ioc c d)) →
      ∫ t in c..d, h t=0 →
      ∫ s in c..d, inner ℝ (f s) (∫ t in c..s, h t) = -(∫ s in c..d, inner ℝ (F s) (h s)):=by
    intro h hh h0
    have hh_L1 : IntegrableOn h (Ioc c d):=hh.integrable one_le_two
    have hcoord_ibp : ∀ i : Fin m,
        ∫ s in c..d, f s i*(∫ t in c..s, h t i) = -(∫ s in c..d, F s i*h s i):=by
      intro i
      let fExt : ℝ → ℝ:=fun x => f (max c (min d x)) i
      have hclamp_cont : Continuous (fun x : ℝ => max c (min d x)) :=
        continuous_const.max (continuous_const.min continuous_id)
      have hclamp_mem : ∀ x : ℝ, max c (min d x) ∈ Icc c d:=fun x =>
        ⟨le_max_left c _, max_le hcd.le (min_le_left d x)⟩
      have hfExt_cont : Continuous fExt :=
        ((EuclideanSpace.proj i).continuous.comp_continuousOn hf).comp_continuous hclamp_cont hclamp_mem
      let FExt : ℝ → ℝ:=fun x => ∫ t in c..x, fExt t
      have hFExt_d : ∀ s ∈ Icc c d, HasDerivAt FExt (f s i) s:=fun s hs => by
        have hd:=integral_hasDerivAt_right (hfExt_cont.intervalIntegrable c s)
          (hfExt_cont.stronglyMeasurableAtFilter _ _) hfExt_cont.continuousAt
        have heq : fExt s=f s i:=by simp [fExt, min_eq_right hs.2, max_eq_right hs.1]
        rwa [heq] at hd
      have hFExt_eq : ∀ s ∈ Icc c d, FExt s=F s i:=fun s hs => by
        have hc_eq : FExt s = ∫ t in c..s, f t i :=
          integral_congr fun t ht => by
            rw [uIcc_of_le hs.1] at ht
            simp [fExt, min_eq_right (ht.2.trans hs.2), max_eq_right ht.1]
        rw [hc_eq]
        exact ((EuclideanSpace.proj i).intervalIntegral_comp_comm
          ((hf.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable (μ:=volume)))
      have hhi : IntegrableOn (fun t => h t i) (Ioc c d) :=
        (clm_comp_memLp (EuclideanSpace.proj i) hh).integrable one_le_two
      have hfi_c : ContinuousOn (fun s => f s i) (Icc c d):=(EuclideanSpace.proj i).continuous.comp_continuousOn hf
      have h_ibp:=h1_ibp hcd.le hhi hFExt_d hfi_c
      have hhi0 : ∫ t in c..d, h t i=0:=by
        have:=(EuclideanSpace.proj i).intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr hh_L1)
        simpa [h0] using this
      rw [hhi0, mul_zero, zero_sub] at h_ibp
      have hcongr : ∫ s in c..d, FExt s*h s i = ∫ s in c..d, F s i*h s i :=
        integral_congr fun s hs => by rw [uIcc_of_le hcd.le] at hs; rw [hFExt_eq s hs]
      rwa [hcongr] at h_ibp
    have hi_L : ∀ i : Fin m, IntervalIntegrable (fun s => f s i*(∫ t in c..s, h t i)) volume c d:=fun i => by
      have hprim_c : ContinuousOn (fun s => ∫ t in c..s, h t i) (Icc c d):=by
        have hi_i : IntegrableOn (fun t => h t i) (uIcc c d) volume:=by
          rw [uIcc_of_le hcd.le]
          exact IntegrableOn.congr_set_ae ((clm_comp_memLp (EuclideanSpace.proj i) hh).integrable one_le_two) Ioc_ae_eq_Icc.symm
        have:=continuousOn_primitive_interval (μ:=volume) hi_i
        rwa [uIcc_of_le hcd.le] at this
      exact (((EuclideanSpace.proj i).continuous.comp_continuousOn hf).mul hprim_c).intervalIntegrable_of_Icc hcd.le
    have hi_R : ∀ i : Fin m, IntervalIntegrable (fun s => F s i*h s i) volume c d:=fun i =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr
        ((clm_comp_memLp (EuclideanSpace.proj i) hF_mem).integrable_mul (clm_comp_memLp (EuclideanSpace.proj i) hh))
    have hL_sum : ∫ s in c..d, inner ℝ (f s) (∫ t in c..s, h t) =
        ∑ i : Fin m, ∫ s in c..d, f s i*(∫ t in c..s, h t i):=by
      rw [← intervalIntegral.integral_finset_sum fun i _ => hi_L i]
      refine integral_congr fun s hs => ?_
      rw [uIcc_of_le hcd.le] at hs
      have heq_coord : ∀ i : Fin m, (∫ t in c..s, h t) i = ∫ t in c..s, h t i:=fun i =>
        ((EuclideanSpace.proj i).intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr (hh_L1.mono_set (Ioc_subset_Ioc_right hs.2)))).symm
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm, heq_coord]
    have hR_sum : ∫ s in c..d, inner ℝ (F s) (h s) =
        ∑ i : Fin m, ∫ s in c..d, F s i*h s i:=by
      rw [← intervalIntegral.integral_finset_sum fun i _ => hi_R i]
      refine integral_congr fun s _ => ?_
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hL_sum, hR_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hcoord_ibp i
  let k : ℝ → EuclideanSpace ℝ (Fin m):=fun s => g s+F s
  have hk_mem : MemLp k 2 (volume.restrict (Ioc c d)):=hg.add hF_mem
  have hdc_pos : 0 < d-c:=sub_pos.mpr hcd
  let avg : EuclideanSpace ℝ (Fin m):=(d-c)⁻¹ • ∫ t in c..d, k t
  let h : ℝ → EuclideanSpace ℝ (Fin m):=fun s => k s-avg
  have hh_mem : MemLp h 2 (volume.restrict (Ioc c d)):=hk_mem.sub (memLp_const avg)
  have hh_int0 : ∫ t in c..d, h t=0:=by
    rw [intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (hk_mem.integrable one_le_two))
      intervalIntegrable_const, intervalIntegral.integral_const]
    dsimp only [avg]; rw [smul_smul, mul_inv_cancel₀ hdc_pos.ne', one_smul, sub_self]
  have h0_eq : ∫ s in c..d, inner ℝ (k s) (h s)=0:=by
    have hv:=hvar h hh_mem hh_int0
    rw [hibp_vec h hh_mem hh_int0] at hv
    have hi1 : IntervalIntegrable (fun s => inner ℝ (g s) (h s)) volume c d :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (memLp_inner_int hg hh_mem)
    have hi2 : IntervalIntegrable (fun s => inner ℝ (F s) (h s)) volume c d :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (memLp_inner_int hF_mem hh_mem)
    have hadd : ∫ s in c..d, inner ℝ (k s) (h s) =
        (∫ s in c..d, inner ℝ (g s) (h s)) + ∫ s in c..d, inner ℝ (F s) (h s):=by
      rw [← intervalIntegral.integral_add hi1 hi2]
      exact integral_congr fun s _ => inner_add_left _ _ _
    linarith
  have havg_0 : ∫ s in c..d, inner ℝ avg (h s)=0:=by
    have hclm:=(innerSL ℝ avg).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (hh_mem.integrable one_le_two))
    have : ∫ s in c..d, inner ℝ avg (h s)=inner ℝ avg (∫ s in c..d, h s):=by
      simpa [innerSL_apply_apply] using hclm
    rw [this, hh_int0, inner_zero_right]
  have hnorm0 : ∫ s in Ioc c d, ‖h s‖ ^ 2=0:=by
    rw [← integral_of_le hcd.le]
    have hi1 : IntervalIntegrable (fun s => inner ℝ (k s) (h s)) volume c d :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (memLp_inner_int hk_mem hh_mem)
    have hi2 : IntervalIntegrable (fun s => inner ℝ avg (h s)) volume c d :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mpr (memLp_inner_int (memLp_const avg) hh_mem)
    have hsub : ∫ s in c..d, (inner ℝ (k s) (h s)-inner ℝ avg (h s))=0:=by
      rw [intervalIntegral.integral_sub hi1 hi2, h0_eq, havg_0, sub_self]
    rw [← hsub]
    exact integral_congr fun s _ => by
      dsimp only [h]; rw [← inner_sub_left]; exact (real_inner_self_eq_norm_sq _).symm
  have hae:=(MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (hh_mem.integrable_norm_pow two_ne_zero)).mp hnorm0
  refine ⟨avg, hae.mono fun s hs => ?_⟩
  have h0 : k s-avg=0:=norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
  have hkeq : g s+F s=avg:=sub_eq_zero.mp h0
  exact eq_sub_of_add_eq hkeq
noncomputable def forceTerm {m : ℕ} (μ v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ‖v‖⁻¹ • (μ - inner ℝ (H1Per.signVec v) μ • H1Per.signVec v)
noncomputable def dSign {m : ℕ} (v w : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  ‖v‖⁻¹ • (w-inner ℝ (H1Per.signVec v) w • H1Per.signVec v)
lemma continuousAt_signVec {m : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin m)} {s : ℝ}
    (hf : ContinuousAt f s) (hne : f s ≠ 0) :
    ContinuousAt (fun t => H1Per.signVec (f t)) s :=
  ((hf.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul hf).congr
    ((hf.eventually_ne hne).mono fun t ht => (H1Per.signVec_of_ne_zero ht).symm)
lemma continuousAt_dSign {m : ℕ} {f g : ℝ → EuclideanSpace ℝ (Fin m)} {s : ℝ}
    (hf : ContinuousAt f s) (hg : ContinuousAt g s) (hne : f s ≠ 0) :
    ContinuousAt (fun t => dSign (f t) (g t)) s:=by
  have hsgn : ContinuousAt (fun t => H1Per.signVec (f t)) s:=continuousAt_signVec hf hne
  have hsc : ContinuousAt (fun t => inner ℝ (H1Per.signVec (f t)) (g t)) s:=hsgn.inner hg
  exact (hf.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul (hg.sub (hsc.smul hsgn))
lemma continuousAt_forceTerm {m : ℕ} {μ : EuclideanSpace ℝ (Fin m)}
    {f : ℝ → EuclideanSpace ℝ (Fin m)} {s : ℝ}
    (hf : ContinuousAt f s) (hne : f s ≠ 0) :
    ContinuousAt (fun t => forceTerm μ (f t)) s:=by
  have hsgn : ContinuousAt (fun t => H1Per.signVec (f t)) s:=continuousAt_signVec hf hne
  have hsc : ContinuousAt (fun t => inner ℝ (H1Per.signVec (f t)) μ) s:=hsgn.inner continuousAt_const
  exact (hf.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul (continuousAt_const.sub (hsc.smul hsgn))
lemma dSign_self_adjoint {m : ℕ} (μ v w : EuclideanSpace ℝ (Fin m)) :
    inner ℝ μ (dSign v w)=inner ℝ (forceTerm μ v) w:=by
  dsimp only [dSign, forceTerm]
  rw [real_inner_smul_right, real_inner_smul_left, inner_sub_right, inner_sub_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_comm μ (H1Per.signVec v)]
  ring
lemma hasDerivAt_signVec {m : ℕ} {v w : EuclideanSpace ℝ (Fin m)} (hv : v ≠ 0) :
    HasDerivAt (fun t : ℝ => H1Per.signVec (v+t • w)) (dSign v w) 0:=by
  have hlin : HasDerivAt (fun t : ℝ => v+t • w) w 0:=by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have hnorm_pos : 0 < ‖v‖:=norm_pos_iff.mpr hv
  have hsq : HasDerivAt (fun t : ℝ => ‖v+t • w‖ ^ 2) (2*inner ℝ v w) 0:=by
    have heq : (fun t : ℝ => ‖v+t • w‖ ^ 2)=fun t => inner ℝ (v+t • w) (v+t • w):=by
      ext t; exact (real_inner_self_eq_norm_sq _).symm
    rw [heq]
    exact (hlin.inner ℝ hlin).congr_deriv (by
      simp only [zero_smul, add_zero, real_inner_comm w v]; ring)
  have hnorm : HasDerivAt (fun t : ℝ => ‖v+t • w‖) (inner ℝ v w/‖v‖) 0:=by
    have heq : (fun t : ℝ => ‖v+t • w‖)=fun t => √ (‖v+t • w‖ ^ 2):=by
      ext t; exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq]
    exact (hsq.sqrt (by simpa [zero_smul, add_zero] using (sq_pos_of_pos hnorm_pos).ne')).congr_deriv (by
      simp only [zero_smul, add_zero, Real.sqrt_sq hnorm_pos.le]; field_simp [hnorm_pos.ne'])
  have hinv : HasDerivAt (fun t : ℝ => ‖v+t • w‖⁻¹) (-(inner ℝ v w/‖v‖)/‖v‖ ^ 2) 0 :=
    (hnorm.inv (by simp [hnorm_pos.ne'])).congr_deriv (by simp)
  have hsmul : HasDerivAt (fun t : ℝ => ‖v+t • w‖⁻¹ • (v+t • w)) (dSign v w) 0:=by
    refine (hinv.smul hlin).congr_deriv ?_
    simp only [zero_smul, add_zero, dSign, H1Per.signVec_of_ne_zero hv, smul_sub, smul_smul,
      real_inner_smul_left]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hnorm_pos.ne']
    ring
  have hev : (fun t : ℝ => H1Per.signVec (v+t • w)) =ᶠ[𝓝 0] (fun t : ℝ => ‖v+t • w‖⁻¹ • (v+t • w)):=by
    have hcont : ContinuousAt (fun t : ℝ => v+t • w) 0:=hlin.continuousAt
    have hne_ev : ∀ᶠ t in 𝓝 (0 : ℝ), v+t • w ≠ 0 :=
      (hcont.eventually_ne (by simp [hv]))
    exact hne_ev.mono fun t ht => H1Per.signVec_of_ne_zero ht
  exact hsmul.congr_of_eventuallyEq hev
lemma el_energy_const {m : ℕ} {a b lam : ℝ} {μ : EuclideanSpace ℝ (Fin m)}
    {ψ ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd1 : ∀ s ∈ Ioo a b, HasDerivAt ψ (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo a b, HasDerivAt ψ' (-(lam • ψ s)-forceTerm μ (ψ s)) s)
    (hnz : ∀ s ∈ Ioo a b, ψ s ≠ 0) :
    ∃ E : ℝ, ∀ s ∈ Ioo a b,
      (1/2)*‖ψ' s‖ ^ 2+(lam/2)*‖ψ s‖ ^ 2+inner ℝ μ (H1Per.signVec (ψ s))=E:=by
  let En : ℝ → ℝ:=fun s => (1/2)*‖ψ' s‖ ^ 2+(lam/2)*‖ψ s‖ ^ 2+inner ℝ μ (H1Per.signVec (ψ s))
  have hderiv : ∀ s ∈ Ioo a b, HasDerivAt En 0 s:=fun s hs => by
    have h1 : HasDerivAt (fun t => (1/2)*‖ψ' t‖ ^ 2) (inner ℝ (ψ' s) (-(lam • ψ s)-forceTerm μ (ψ s))) s:=by
      have hsq : HasDerivAt (fun t => inner ℝ (ψ' t) (ψ' t)) (2*inner ℝ (ψ' s) (-(lam • ψ s)-forceTerm μ (ψ s))) s :=
        ((hd2 s hs).inner ℝ (hd2 s hs)).congr_deriv (by rw [real_inner_comm (-(lam • ψ s)-forceTerm μ (ψ s))]; ring)
      have heq : (fun t => (1/2)*‖ψ' t‖ ^ 2)=fun t => (1/2)*inner ℝ (ψ' t) (ψ' t):=by
        ext t; rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact (hsq.const_mul (1/2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t => (lam/2)*‖ψ t‖ ^ 2) (lam*inner ℝ (ψ s) (ψ' s)) s:=by
      have hsq : HasDerivAt (fun t => inner ℝ (ψ t) (ψ t)) (2*inner ℝ (ψ s) (ψ' s)) s :=
        ((hd1 s hs).inner ℝ (hd1 s hs)).congr_deriv (by rw [real_inner_comm (ψ' s)]; ring)
      have heq : (fun t => (lam/2)*‖ψ t‖ ^ 2)=fun t => (lam/2)*inner ℝ (ψ t) (ψ t):=by
        ext t; rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact (hsq.const_mul (lam/2)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t => inner ℝ μ (H1Per.signVec (ψ t))) (inner ℝ (forceTerm μ (ψ s)) (ψ' s)) s:=by
      have hnorm_p : 0 < ‖ψ s‖:=norm_pos_iff.mpr (hnz s hs)
      have hsq : HasDerivAt (fun t => ‖ψ t‖ ^ 2) (2*inner ℝ (ψ s) (ψ' s)) s:=by
        have heq : (fun t => ‖ψ t‖ ^ 2)=fun t => inner ℝ (ψ t) (ψ t):=by
          ext t; exact (real_inner_self_eq_norm_sq _).symm
        rw [heq]; exact ((hd1 s hs).inner ℝ (hd1 s hs)).congr_deriv (by rw [real_inner_comm (ψ' s)]; ring)
      have hn : HasDerivAt (fun t => ‖ψ t‖) (inner ℝ (ψ s) (ψ' s)/‖ψ s‖) s:=by
        have heq : (fun t => ‖ψ t‖)=fun t => √ (‖ψ t‖ ^ 2):=by
          ext t; exact (Real.sqrt_sq (norm_nonneg _)).symm
        rw [heq]; exact (hsq.sqrt (by positivity : ‖ψ s‖ ^ 2 ≠ 0)).congr_deriv (by
          rw [Real.sqrt_sq hnorm_p.le]; field_simp [hnorm_p.ne'])
      have hsd : HasDerivAt (fun t => ‖ψ t‖⁻¹ • ψ t) (dSign (ψ s) (ψ' s)) s:=by
        refine ((hn.inv hnorm_p.ne').smul (hd1 s hs)).congr_deriv ?_
        ext i
        have hne_s:=hnz s hs
        simp only [dSign, H1Per.signVec_of_ne_zero hne_s,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_left]
        dsimp only [Pi.inv_apply]
        have : ‖ψ s‖ ≠ 0:=hnorm_p.ne'
        field_simp [this]
        ring
      have hev : (fun t => H1Per.signVec (ψ t)) =ᶠ[𝓝 s] (fun t => ‖ψ t‖⁻¹ • ψ t) :=
        ((hd1 s hs).continuousAt.eventually_ne (hnz s hs)).mono fun t ht => H1Per.signVec_of_ne_zero ht
      have hinner:=(hasDerivAt_const s μ).inner ℝ (hsd.congr_of_eventuallyEq hev)
      refine hinner.congr_deriv ?_
      rw [inner_zero_left, add_zero, dSign_self_adjoint]
    refine ((h1.add h2).add h3).congr_deriv ?_
    rw [inner_sub_right, inner_neg_right, real_inner_smul_right,
      real_inner_comm (ψ' s) (ψ s), real_inner_comm (ψ' s) (forceTerm μ (ψ s))]
    ring
  by_cases hne : (Ioo a b).Nonempty
  · obtain ⟨s₀, hs₀⟩:=hne
    refine ⟨En s₀, fun s hs => ?_⟩
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hderiv t ht).deriv) hs hs₀
  · exact ⟨0, fun s hs => absurd ⟨s, hs⟩ hne⟩
lemma el_stays_in_span3 {m : ℕ} {a b lam : ℝ} {μ : EuclideanSpace ℝ (Fin m)}
    {ψ ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd1 : ∀ s ∈ Ioo a b, HasDerivAt ψ (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo a b, HasDerivAt ψ' (-(lam • ψ s)-forceTerm μ (ψ s)) s)
    (hnz : ∀ s ∈ Ioo a b, ψ s ≠ 0)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    {w : EuclideanSpace ℝ (Fin m)}
    (hw1 : inner ℝ w (ψ s₀)=0)
    (hw2 : inner ℝ w (ψ' s₀)=0)
    (hw3 : inner ℝ w μ = 0) :
    ∀ s ∈ Ioo a b, inner ℝ w (ψ s)=0:=by
  have hode_dir_gen : ∀ {a' b' : ℝ} {φ φ' : ℝ → EuclideanSpace ℝ (Fin m)},
      (∀ t ∈ Ioo a' b', HasDerivAt φ (φ' t) t) →
      (∀ t ∈ Ioo a' b', HasDerivAt φ' (-(lam • φ t)-forceTerm μ (φ t)) t) →
      (∀ t ∈ Ioo a' b', φ t ≠ 0) →
      ∀ (c d : ℝ), c ≤ d → Icc c d ⊆ Ioo a' b' →
      (inner ℝ w (φ c)=0 ∧ inner ℝ w (φ' c)=0) →
      ∀ s ∈ Icc c d, inner ℝ w (φ s)=0 ∧ inner ℝ w (φ' s)=0:=by
    intro a' b' φ φ' hd1' hd2' hnz' c d hcd hsub ⟨h0, h0'⟩
    let q : ℝ → ℝ:=fun t => -lam+(inner ℝ (H1Per.signVec (φ t)) μ)/‖φ t‖ ^ 2
    have hq_cont : ContinuousOn q (Icc c d):=by
      intro t ht
      have hne : φ t ≠ 0:=hnz' t (hsub ht)
      have hn : ContinuousAt (fun x => ‖φ x‖) t:=(hd1' t (hsub ht)).continuousAt.norm
      have hsgn : ContinuousAt (fun x => H1Per.signVec (φ x)) t :=
        ((hn.inv₀ (norm_ne_zero_iff.mpr hne)).smul (hd1' t (hsub ht)).continuousAt).congr
          (((hd1' t (hsub ht)).continuousAt.eventually_ne hne).mono fun x hx => (H1Per.signVec_of_ne_zero hx).symm)
      exact (continuousAt_const.add ((hsgn.inner continuousAt_const).div (hn.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)))).continuousWithinAt
    let A : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ):=fun t =>
      { toFun:=fun v => (v.2, q t*v.1)
        map_add':=fun u v => by ext <;> simp <;> ring
        map_smul':=fun r v => by ext <;> simp <;> ring
        cont:=by fun_prop }
    have hA_cont : ContinuousOn (fun t => A (c+t)) (Icc 0 (d-c)):=by
      rw [Metric.continuousOn_iff]
      intro t ht ε hε
      have hqc : ContinuousOn (fun x => q (c+x)) (Icc 0 (d-c)) :=
        hq_cont.comp (continuous_const.add continuous_id).continuousOn (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      obtain ⟨δ, hδ, hqd⟩:=Metric.continuousOn_iff.mp hqc t ht ε hε
      refine ⟨δ, hδ, fun x hx hdx => ?_⟩
      have hdiff : ‖A (c+x)-A (c+t)‖ ≤ |q (c+x)-q (c+t)| :=
        ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => by
          have hv1 : ‖(A (c+x)-A (c+t)) v‖ = |q (c+x)-q (c+t)| * |v.1|:=by
            show max ‖(v.2-v.2 : ℝ)‖ ‖q (c+x)*v.1-q (c+t)*v.1‖=_
            rw [sub_self, norm_zero, show q (c+x)*v.1-q (c+t)*v.1=(q (c+x)-q (c+t))*v.1 by ring,
              Real.norm_eq_abs, abs_mul, max_eq_right (by positivity)]
          rw [hv1]; exact mul_le_mul_of_nonneg_left (norm_fst_le v) (abs_nonneg _)
      rw [dist_eq_norm]; exact hdiff.trans_lt (by simpa [Real.dist_eq] using hqd x hx hdx)
    have hcomp_add : ∀ {f : ℝ → EuclideanSpace ℝ (Fin m)} {f' : EuclideanSpace ℝ (Fin m)} (t : ℝ),
        HasDerivAt f f' (c+t) → HasDerivAt (fun x => f (c+x)) f' t:=fun t hf => by
      simpa [Function.comp_def, one_smul] using HasDerivAt.scomp (𝕜:=ℝ) t hf ((hasDerivAt_id t).const_add c)
    let X : ℝ → ℝ × ℝ:=fun t => (inner ℝ w (φ (c+t)), inner ℝ w (φ' (c+t)))
    have hX_d : ∀ t ∈ Icc 0 (d-c), HasDerivWithinAt X (A (c+t) (X t)+0) (Icc 0 (d-c)) t:=by
      intro t ht
      have htm : c+t ∈ Icc c d:=⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h1 : HasDerivAt (fun x => inner ℝ w (φ (c+x))) (inner ℝ w (φ' (c+t))) t:=by
        simpa [inner_zero_left] using (hasDerivAt_const t w).inner ℝ (hcomp_add t (hd1' (c+t) (hsub htm)))
      have h2 : HasDerivAt (fun x => inner ℝ w (φ' (c+x))) (q (c+t)*inner ℝ w (φ (c+t))) t:=by
        have hd:=(hasDerivAt_const t w).inner ℝ (hcomp_add t (hd2' (c+t) (hsub htm)))
        refine hd.congr_deriv ?_
        have hne : φ (c+t) ≠ 0:=hnz' (c+t) (hsub htm)
        rw [inner_zero_left, add_zero, inner_sub_right, inner_neg_right, real_inner_smul_right]
        dsimp only [forceTerm, q]
        rw [real_inner_smul_right, inner_sub_right, hw3, zero_sub,
          real_inner_smul_right, H1Per.signVec_of_ne_zero hne, real_inner_smul_right]
        field_simp [norm_ne_zero_iff.mpr hne]; ring
      exact (h1.prodMk h2).hasDerivWithinAt.congr_deriv (by simp [A, X])
    have h0_sol : ∀ t ∈ Icc 0 (d-c), HasDerivWithinAt (fun _ : ℝ => ((0 : ℝ), (0 : ℝ)))
        (A (c+t) (0, 0)+0) (Icc 0 (d-c)) t:=fun t _ =>
      (hasDerivWithinAt_const t (Icc 0 (d-c)) ((0 : ℝ), (0 : ℝ))).congr_deriv (by ext <;> simp [A])
    have huniq:=linear_ode_unique_Icc (sub_nonneg.mpr hcd) (fun t => A (c+t)) (fun _ => 0)
      hA_cont hX_d h0_sol (by simp [X, h0, h0'])
    intro s hs
    have heq:=huniq (show s-c ∈ Icc (0 : ℝ) (d-c) from ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 c⟩)
    exact ⟨by simpa [X, add_sub_cancel] using congrArg Prod.fst heq,
           by simpa [X, add_sub_cancel] using congrArg Prod.snd heq⟩
  intro s hs
  by_cases hle : s₀ ≤ s
  · exact (hode_dir_gen hd1 hd2 hnz s₀ s hle (fun t ht => ⟨lt_of_lt_of_le hs₀.1 ht.1, lt_of_le_of_lt ht.2 hs.2⟩) ⟨hw1, hw2⟩
      s ⟨hle, le_rfl⟩).1
  · push_neg at hle
    have h:=(hode_dir_gen (a' := -b) (b' := -a) (φ:=fun t => ψ (-t)) (φ':=fun t => -ψ' (-t))
      (fun t ht => by
        have hd:=HasDerivAt.scomp (𝕜:=ℝ) t (hd1 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (hasDerivAt_id t).neg
        exact (by simpa [Function.comp_def, neg_one_smul] using hd : HasDerivAt (fun x => ψ (-x)) (-ψ' (-t)) t))
      (fun t ht => by
        have hd:=HasDerivAt.scomp (𝕜:=ℝ) t (hd2 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) (hasDerivAt_id t).neg
        have hd' : HasDerivAt (fun x => ψ' (-x)) (-(-(lam • ψ (-t))-forceTerm μ (ψ (-t)))) t:=by
          simpa [Function.comp_def, neg_one_smul] using hd
        exact hd'.neg.congr_deriv (by rw [neg_neg]))
      (fun t ht => hnz (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (-s₀) (-s) (by linarith) (fun t ht => ⟨by linarith [ht.1, hs₀.2], by linarith [ht.2, hs.1]⟩)
      ⟨by simpa using hw1, by simp [hw2]⟩ (-s) ⟨by linarith, le_rfl⟩).1
    simpa using h
end EulerLagrange
section LagrangeMult
lemma norm_signVec_sub_le {m : ℕ} {r : ℝ} (hr : 0 < r) {u v : EuclideanSpace ℝ (Fin m)}
    (hu : r ≤ ‖u‖) (hv : r ≤ ‖v‖) :
    ‖H1Per.signVec u-H1Per.signVec v‖ ≤ 2/r*‖u-v‖:=by
  have hune : u ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le hr hu)
  have hvne : v ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le hr hv)
  rw [H1Per.signVec_of_ne_zero hune, H1Per.signVec_of_ne_zero hvne]
  have hsplit : ‖u‖⁻¹ • u-‖v‖⁻¹ • v=‖u‖⁻¹ • (u-v)+(‖u‖⁻¹ - ‖v‖⁻¹) • v:=by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  have h1 : ‖‖u‖⁻¹ • (u-v)‖ ≤ (1/r)*‖u-v‖:=by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)), one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hr hu) (norm_nonneg _)
  have h2 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ ≤ (1/r)*‖u-v‖:=by
    rw [norm_smul, Real.norm_eq_abs]
    have hinv : |‖u‖⁻¹ - ‖v‖⁻¹| = |‖v‖-‖u‖| / (‖u‖*‖v‖):=by
      rw [inv_sub_inv (norm_ne_zero_iff.mpr hune) (norm_ne_zero_iff.mpr hvne), abs_div,
        abs_of_pos (mul_pos (norm_pos_iff.mpr hune) (norm_pos_iff.mpr hvne))]
    rw [hinv, div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hvne), one_div]
    calc |‖v‖-‖u‖| / ‖u‖ ≤ ‖u-v‖/‖u‖:=by
          rw [abs_sub_comm]; exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le u v) (norm_nonneg u)
      _ ≤ ‖u-v‖/r:=div_le_div_of_nonneg_left (norm_nonneg _) hr hu
      _=r⁻¹ * ‖u-v‖:=by ring
  calc ‖‖u‖⁻¹ • (u-v)+(‖u‖⁻¹ - ‖v‖⁻¹) • v‖
      ≤ ‖‖u‖⁻¹ • (u-v)‖+‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖:=norm_add_le _ _
    _ ≤ (1/r)*‖u-v‖+(1/r)*‖u-v‖:=add_le_add h1 h2
    _=2/r*‖u-v‖:=by ring
lemma norm_dSign_sub_le {m : ℕ} {r : ℝ} (hr : 0 < r) {u v w : EuclideanSpace ℝ (Fin m)}
    (hu : r ≤ ‖u‖) (hv : r ≤ ‖v‖) :
    ‖dSign u w-dSign v w‖ ≤ 6/r ^ 2*‖u-v‖*‖w‖:=by
  have hune : u ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le hr hu)
  have hvne : v ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le hr hv)
  set su:=H1Per.signVec u
  set sv:=H1Per.signVec v
  have hsu : ‖su‖ ≤ 1:=H1Per.signVec_norm_le_one u
  have hsv : ‖sv‖ ≤ 1:=H1Per.signVec_norm_le_one v
  have hsd : ‖su-sv‖ ≤ 2/r*‖u-v‖:=norm_signVec_sub_le hr hu hv
  have hinv_d : |‖u‖⁻¹ - ‖v‖⁻¹| ≤ 1/r ^ 2*‖u-v‖:=by
    rw [inv_sub_inv (norm_ne_zero_iff.mpr hune) (norm_ne_zero_iff.mpr hvne), abs_div,
      abs_of_pos (mul_pos (norm_pos_iff.mpr hune) (norm_pos_iff.mpr hvne)), abs_sub_comm]
    calc |‖u‖-‖v‖| / (‖u‖*‖v‖)
        ≤ ‖u-v‖/(‖u‖*‖v‖):=div_le_div_of_nonneg_right (abs_norm_sub_norm_le u v) (by positivity)
      _ ≤ ‖u-v‖/(r*r):=div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            (mul_le_mul hu hv hr.le (norm_nonneg u))
      _=1/r ^ 2*‖u-v‖:=by ring
  let pu:=w-inner ℝ su w • su
  let pv:=w-inner ℝ sv w • sv
  have hpu_bd : ‖pu‖ ≤ 2*‖w‖:=by
    calc ‖w-inner ℝ su w • su‖ ≤ ‖w‖ + |inner ℝ su w| * ‖su‖:=by
          simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le w (inner ℝ su w • su)
      _ ≤ ‖w‖+(‖su‖*‖w‖)*‖su‖:=by
          gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ ‖w‖+(1*‖w‖)*1:=by gcongr
      _=2*‖w‖:=by ring
  have hpdiff : ‖pu-pv‖ ≤ 4/r*‖u-v‖*‖w‖:=by
    have heq : pu-pv = -(inner ℝ (su-sv) w • su+inner ℝ sv w • (su-sv)):=by
      dsimp only [pu, pv]; rw [inner_sub_left, sub_smul, smul_sub]; abel
    rw [heq, norm_neg]
    have ht1 : ‖inner ℝ (su-sv) w • su‖ ≤ 2/r*‖u-v‖*‖w‖:=by
      rw [norm_smul, Real.norm_eq_abs]
      calc |inner ℝ (su-sv) w| * ‖su‖ ≤ (‖su-sv‖*‖w‖)*1 :=
            mul_le_mul (abs_real_inner_le_norm _ _) hsu (norm_nonneg _) (by positivity)
        _ ≤ (2/r*‖u-v‖*‖w‖)*1:=by gcongr
        _=_:=mul_one _
    have ht2 : ‖inner ℝ sv w • (su-sv)‖ ≤ 2/r*‖u-v‖*‖w‖:=by
      rw [norm_smul, Real.norm_eq_abs]
      calc |inner ℝ sv w| * ‖su-sv‖ ≤ (1*‖w‖)*(2/r*‖u-v‖) :=
            mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hsv (norm_nonneg _)))
              hsd (norm_nonneg _) (by positivity)
        _=2/r*‖u-v‖*‖w‖:=by ring
    calc ‖inner ℝ (su-sv) w • su+inner ℝ sv w • (su-sv)‖
        ≤ ‖inner ℝ (su-sv) w • su‖+‖inner ℝ sv w • (su-sv)‖:=norm_add_le _ _
      _ ≤ 2/r*‖u-v‖*‖w‖+2/r*‖u-v‖*‖w‖:=add_le_add ht1 ht2
      _=4/r*‖u-v‖*‖w‖:=by ring
  have hsplit : dSign u w-dSign v w=(‖u‖⁻¹ - ‖v‖⁻¹) • pu+‖v‖⁻¹ • (pu-pv):=by
    dsimp only [dSign, pu, pv, su, sv]; rw [sub_smul, smul_sub]; abel_nf; module
  rw [hsplit]
  have h1 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • pu‖ ≤ 2/r ^ 2*‖u-v‖*‖w‖:=by
    rw [norm_smul, Real.norm_eq_abs]
    calc |‖u‖⁻¹ - ‖v‖⁻¹| * ‖pu‖ ≤ (1/r ^ 2*‖u-v‖)*(2*‖w‖) :=
          mul_le_mul hinv_d hpu_bd (norm_nonneg _) (by positivity)
      _=2/r ^ 2*‖u-v‖*‖w‖:=by ring
  have h2 : ‖‖v‖⁻¹ • (pu-pv)‖ ≤ 4/r ^ 2*‖u-v‖*‖w‖:=by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
    calc ‖v‖⁻¹ * ‖pu-pv‖ ≤ r⁻¹ * (4/r*‖u-v‖*‖w‖) :=
          mul_le_mul (inv_anti₀ hr hv) hpdiff (norm_nonneg _) (inv_nonneg.mpr hr.le)
      _=4/r ^ 2*‖u-v‖*‖w‖:=by ring
  calc ‖(‖u‖⁻¹ - ‖v‖⁻¹) • pu+‖v‖⁻¹ • (pu-pv)‖
      ≤ ‖(‖u‖⁻¹ - ‖v‖⁻¹) • pu‖+‖‖v‖⁻¹ • (pu-pv)‖:=norm_add_le _ _
    _ ≤ 2/r ^ 2*‖u-v‖*‖w‖+4/r ^ 2*‖u-v‖*‖w‖:=add_le_add h1 h2
    _=6/r ^ 2*‖u-v‖*‖w‖:=by ring
lemma norm_signVec_taylor_le {m : ℕ} {r : ℝ} (hr : 0 < r) {x h : EuclideanSpace ℝ (Fin m)}
    (hx : r ≤ ‖x‖) (hh : ‖h‖ ≤ r/2) :
    ‖H1Per.signVec (x+h)-H1Per.signVec x-dSign x h‖ ≤ 12/r ^ 2*‖h‖ ^ 2:=by
  have hball : ∀ s ∈ Icc (0 : ℝ) 1, r/2 ≤ ‖x+s • h‖:=fun s hs => by
    have htri:=norm_sub_norm_le x (-(s • h))
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg hs.1] at htri
    have hsh : s*‖h‖ ≤ r/2:=(mul_le_of_le_one_left (norm_nonneg h) hs.2).trans hh
    linarith
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => H1Per.signVec (x+t • h)) (dSign (x+s • h) h) s:=by
    intro s hs
    have hne : x+s • h ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hball s hs))
    have h0:=hasDerivAt_signVec (v:=x+s • h) (w:=h) hne
    have hshift : HasDerivAt (fun t : ℝ => t-s) 1 s:=by simpa using (hasDerivAt_id s).sub_const s
    have h0' : HasDerivAt (fun t : ℝ => H1Per.signVec (x+s • h+t • h)) (dSign (x+s • h) h) ((fun u : ℝ => u-s) s):=by
      simpa [sub_self] using h0
    have hcomp : HasDerivAt (fun t : ℝ => H1Per.signVec (x+s • h+(t-s) • h)) (dSign (x+s • h) h) s:=by
      have hc:=HasDerivAt.scomp (𝕜:=ℝ) (h:=fun u : ℝ => u-s) s h0' hshift
      simpa [Function.comp_def, one_smul] using hc
    have heq : (fun t : ℝ => H1Per.signVec (x+s • h+(t-s) • h))=fun t => H1Per.signVec (x+t • h):=by
      funext t; congr 1; rw [sub_smul]; abel
    rwa [heq] at hcomp
  have hcont : ContinuousOn (fun s : ℝ => dSign (x+s • h) h) (Icc 0 1):=by
    intro s hs
    have h1:=fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) => norm_dSign_sub_le (r:=r/2) (by linarith) (hball t ht) (hball s hs) (w:=h)
    refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
    set C:=6/(r/2) ^ 2*‖h‖*‖h‖+1
    refine ⟨ε / C, div_pos hε (by positivity), fun t ht hdt => ?_⟩
    rw [dist_eq_norm]
    have heq : x+t • h-(x+s • h)=(t-s) • h:=by rw [sub_smul]; abel
    have hstep:=h1 t ht
    rw [heq, norm_smul, Real.norm_eq_abs] at hstep
    rw [Real.dist_eq] at hdt
    calc ‖dSign (x+t • h) h-dSign (x+s • h) h‖
        ≤ (6/(r/2) ^ 2*‖h‖*‖h‖) * |t-s|:=by linarith only [hstep]
      _ ≤ C * |t-s|:=mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (abs_nonneg _)
      _ < C*(ε / C):=mul_lt_mul_of_pos_left hdt (by positivity)
      _ = ε:=mul_div_cancel₀ ε (by positivity)
  have hftc:=integral_eq_sub_of_hasDerivAt (fun s hs => hd s (by rwa [uIcc_of_le zero_le_one] at hs))
    (hcont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  simp only [one_smul, zero_smul, add_zero] at hftc
  have hdiff : H1Per.signVec (x+h)-H1Per.signVec x-dSign x h =
      ∫ s in (0 : ℝ)..1, (dSign (x+s • h) h-dSign x h):=by
    rw [intervalIntegral.integral_sub (hcont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      intervalIntegrable_const, hftc, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hdiff]
  have hnb : ‖∫ s in (0 : ℝ)..1, (dSign (x+s • h) h-dSign x h)‖ ≤
      ∫ s in (0 : ℝ)..1, (24/r ^ 2*‖h‖ ^ 2*s):=by
    refine intervalIntegral.norm_integral_le_integral_norm zero_le_one |>.trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hcont.sub continuousOn_const).norm.intervalIntegrable_of_Icc zero_le_one)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1) fun s hs => ?_
    have h1:=norm_dSign_sub_le (r:=r/2) (by linarith) (hball s hs) (show r/2 ≤ ‖x‖ by linarith [hx, hr]) (w:=h)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1] at h1
    calc ‖dSign (x+s • h) h-dSign x h‖
        ≤ 6/(r/2) ^ 2*(s*‖h‖)*‖h‖:=h1
      _=24/r ^ 2*‖h‖ ^ 2*s:=by ring
  have hint_s : ∫ s in (0 : ℝ)..1, (24/r ^ 2*‖h‖ ^ 2*s)=12/r ^ 2*‖h‖ ^ 2:=by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  linarith only [hnb, hint_s]
lemma exists_bump_H1Per {m : ℕ} {c d : ℝ} (hc0 : 0 ≤ c) (hcd : c < d) (hd2 : d ≤ 2*π)
    (z : EuclideanSpace ℝ (Fin m)) :
    ∃ v : H1Per m,
      (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) ∧
      (∀ s ∈ Ioo c d, v.eval s=(Real.sin (π*(s-c)/(d-c))) • z):=by
  set ω : ℝ:=π/(d-c)
  have hdc_pos : 0 < d-c:=sub_pos.mpr hcd
  let g0 : ℝ → EuclideanSpace ℝ (Fin m):=fun s =>
    if s ∈ Ioo c d then (ω * Real.cos (ω * (s-c))) • z else 0
  let g : ℝ → EuclideanSpace ℝ (Fin m):=perWrap g0
  have hg0_bd : ∀ s, ‖g0 s‖ ≤ ω * ‖z‖:=fun s => by
    dsimp only [g0]; split_ifs
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos Real.pi_pos hdc_pos)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (div_pos Real.pi_pos hdc_pos).le (Real.abs_cos_le_one _)) (norm_nonneg z)
    · rw [norm_zero]; positivity
  have hg0_meas : AEStronglyMeasurable g0 (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
    have heq : g0=Set.indicator (Ioo c d) (fun s => (ω * Real.cos (ω * (s-c))) • z):=by
      ext s; simp [g0, Set.indicator]
    rw [heq]; exact ((by fun_prop : Continuous _).aestronglyMeasurable).indicator isOpen_Ioo.measurableSet
  have hg0_mem : MemLp g0 2 (volume.restrict (Ioc (0 : ℝ) (2*π))) :=
    MemLp.of_bound hg0_meas (ω * ‖z‖) (Eventually.of_forall hg0_bd)
  have hg_mem : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) (2*π))) :=
    hg0_mem.ae_eq (perWrap_ae_eq g0).symm
  have hprim_eval : ∀ s ∈ Icc (0 : ℝ) (2*π),
      ∫ t in (0 : ℝ)..s, g t=if s ∈ Ioo c d then (Real.sin (ω * (s-c))) • z else 0:=by
    intro s hs
    rw [integral_of_le hs.1,
      MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl) (perWrap_ae_eq g0)),
      ← integral_of_le hs.1]
    have hftc : ∀ u v : ℝ, c ≤ u → u ≤ v → v ≤ d →
        ∫ t in u..v, (ω * Real.cos (ω * (t-c))) • z =
          (Real.sin (ω * (v-c))-Real.sin (ω * (u-c))) • z:=fun u v _ _ _ => by
      rw [intervalIntegral.integral_smul_const]
      congr 1
      have hd : ∀ t ∈ uIcc u v, HasDerivAt (fun x => Real.sin (ω * (x-c))) (ω * Real.cos (ω * (t-c))) t:=fun t _ => by
        have hl : HasDerivAt (fun x : ℝ => ω * (x-c)) ω t:=by
          simpa [mul_one] using ((hasDerivAt_id t).sub_const c).const_mul ω
        exact ((Real.hasDerivAt_sin (ω * (t-c))).comp t hl).congr_deriv (mul_comm _ _)
      exact integral_eq_sub_of_hasDerivAt hd ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable u v)
    by_cases h1 : s ≤ c
    · have hnot : s ∉ Ioo c d:=fun h => not_lt_of_ge h1 h.1
      simp only [hnot, ↓reduceIte]
      rw [integral_of_le hs.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have : ∫ t in Ioo 0 s, g0 t = ∫ _ in Ioo 0 s, (0 : EuclideanSpace ℝ (Fin m)) :=
        setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
          dsimp only [g0]; rw [if_neg (fun h => by linarith [ht.2, h.1, h1])]
      rw [this, MeasureTheory.integral_zero]
    · push_neg at h1
      by_cases h2 : s < d
      · have hin : s ∈ Ioo c d:=⟨h1, h2⟩
        simp only [hin, ↓reduceIte]
        rw [← integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc0).mpr (IntegrableOn.mono_set (hg0_mem.integrable one_le_two) (Ioc_subset_Ioc le_rfl (hcd.le.trans hd2))))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le h1.le).mpr (IntegrableOn.mono_set (hg0_mem.integrable one_le_two) (Ioc_subset_Ioc hc0 (h2.le.trans hd2))))]
        have hL : ∫ t in (0 : ℝ)..c, g0 t=0:=by
          rw [integral_of_le hc0, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo 0 c, g0 t = ∫ _ in Ioo 0 c, (0 : EuclideanSpace ℝ (Fin m)) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_neg (fun h => by linarith [ht.2, h.1])]
          rw [this, MeasureTheory.integral_zero]
        have hR : ∫ t in c..s, g0 t = ∫ t in c..s, (ω * Real.cos (ω * (t-c))) • z:=by
          rw [integral_of_le h1.le, integral_of_le h1.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
            dsimp only [g0]; rw [if_pos ⟨ht.1, ht.2.trans h2⟩]
        rw [hL, zero_add, hR, hftc c s le_rfl h1.le h2.le]; simp
      · push_neg at h2
        have hnot : s ∉ Ioo c d:=fun h => not_lt_of_ge h2 h.2
        simp only [hnot, ↓reduceIte]
        have hi : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 2*π → IntervalIntegrable g0 volume u v:=fun u v hu huv hv =>
          (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr (IntegrableOn.mono_set (hg0_mem.integrable one_le_two) (Ioc_subset_Ioc hu hv))
        rw [← integral_add_adjacent_intervals (hi 0 c le_rfl hc0 (hcd.le.trans hd2)) (hi c s hc0 (hcd.le.trans h2) hs.2),
            ← integral_add_adjacent_intervals (hi c d hc0 hcd.le hd2) (hi d s (hc0.trans hcd.le) h2 hs.2)]
        have hL : ∫ t in (0 : ℝ)..c, g0 t=0:=by
          rw [integral_of_le hc0, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo 0 c, g0 t = ∫ _ in Ioo 0 c, (0 : EuclideanSpace ℝ (Fin m)) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_neg (fun h => by linarith [ht.2, h.1])]
          rw [this, MeasureTheory.integral_zero]
        have hM : ∫ t in c..d, g0 t=0:=by
          rw [integral_of_le hcd.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo c d, g0 t = ∫ t in Ioo c d, (ω * Real.cos (ω * (t-c))) • z :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by dsimp only [g0]; rw [if_pos ht]
          rw [this, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le hcd.le,
            hftc c d le_rfl hcd.le le_rfl]
          have hωd : ω * (d-c)=π:=div_mul_cancel₀ π hdc_pos.ne'
          simp [hωd]
        have hR : ∫ t in d..s, g0 t=0:=by
          rw [integral_of_le h2, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo d s, g0 t = ∫ _ in Ioo d s, (0 : EuclideanSpace ℝ (Fin m)) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_neg (fun h => by linarith [ht.1, h.2])]
          rw [this, MeasureTheory.integral_zero]
        rw [hL, hM, hR, add_zero, add_zero]
  let v : H1Per m :=
    { ψ₀:=0
      g:=g
      hg_per:=perWrap_periodic g0
      hg_mem:=hg_mem
      hmean:=by simpa [show ¬ (2*π) ∈ Ioo c d from fun h => not_lt_of_ge hd2 h.2] using
        hprim_eval (2*π) ⟨Real.two_pi_pos.le, le_rfl⟩ }
  refine ⟨v, fun s hs hnot => ?_, fun s hs => ?_⟩
  · change 0 + ∫ t in (0 : ℝ)..s, g t=0; rw [zero_add, hprim_eval s hs, if_neg hnot]
  · change 0 + ∫ t in (0 : ℝ)..s, g t=_
    rw [zero_add, hprim_eval s ⟨hc0.trans hs.1.le, hs.2.le.trans hd2⟩, if_pos hs]
    congr 2; dsimp only [ω]; ring
lemma dSign_integral_surj {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL_pos : 0 < L) (hL_le : L ≤ 2*π)
    (ψs : H1Per m) (hnz : ∀ s ∈ Ioo 0 L, ψs.eval s ≠ 0)
    (hmean : ∫ s in (0 : ℝ)..L, H1Per.signVec (ψs.eval s)=0) :
    ∃ (w : Fin m → H1Per m) (c d : ℝ),
      0 < c ∧ c < d ∧ d < L ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → (w i).eval s=0) ∧
      (∀ i, ∫ s in c..d, dSign (ψs.eval s) ((w i).eval s)=EuclideanSpace.single i (1 : ℝ)):=by
  let S : Set (EuclideanSpace ℝ (Fin m)) :=
    {y | ∃ (c d : ℝ) (v : H1Per m), 0 < c ∧ c < d ∧ d < L ∧
      (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) ∧
      ∫ s in c..d, dSign (ψs.eval s) (v.eval s)=y}
  let spanS : Submodule ℝ (EuclideanSpace ℝ (Fin m)):=Submodule.span ℝ S
  have htop : spanS = ⊤:=by
    by_contra hne_top
    have horth_ne : ∃ η : EuclideanSpace ℝ (Fin m), η ≠ 0 ∧ ∀ y ∈ spanS, inner ℝ η y=0:=by
      have hne_c : spanSᗮ ≠ ⊥:=by
        intro hbot
        exact hne_top (by rw [← Submodule.orthogonal_orthogonal spanS, hbot, Submodule.bot_orthogonal_eq_top])
      obtain ⟨η, hη_mem, hη_ne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hne_c
      exact ⟨η, hη_ne, fun y hy => by rw [real_inner_comm]; exact hη_mem y hy⟩
    obtain ⟨η, hη_ne, hη_orth⟩:=horth_ne
    have hpar : ∀ s ∈ Ioo 0 L, forceTerm η (ψs.eval s)=0:=by
      intro s hs
      by_contra hfnz
      have hft_pos : 0 < ‖forceTerm η (ψs.eval s)‖ ^ 2:=sq_pos_of_pos (norm_pos_iff.mpr hfnz)
      have hft_cont : ContinuousAt (fun t => inner ℝ (forceTerm η (ψs.eval t)) (forceTerm η (ψs.eval s))) s:=by
        have hne_s:=hnz s hs
        have hn : ContinuousAt (fun t => ‖ψs.eval t‖) s:=ψs.eval_continuous.norm.continuousAt
        have hsgn : ContinuousAt (fun t => H1Per.signVec (ψs.eval t)) s:=by
          refine ((hn.inv₀ (norm_ne_zero_iff.mpr hne_s)).smul ψs.eval_continuous.continuousAt).congr ?_
          exact (ψs.eval_continuous.continuousAt.eventually_ne hne_s).mono fun t ht => (H1Per.signVec_of_ne_zero ht).symm
        have hft : ContinuousAt (fun t => forceTerm η (ψs.eval t)) s:=by
          have hc_sc : ContinuousAt (fun t => inner ℝ (H1Per.signVec (ψs.eval t)) η) s:=hsgn.inner continuousAt_const
          exact (hn.inv₀ (norm_ne_zero_iff.mpr hne_s)).smul (continuousAt_const.sub (hc_sc.smul hsgn))
        exact hft.inner continuousAt_const
      have hpos_val : 0 < inner ℝ (forceTerm η (ψs.eval s)) (forceTerm η (ψs.eval s)):=by
        rwa [real_inner_self_eq_norm_sq]
      obtain ⟨δ, hδ_pos, hδ⟩:=Metric.continuousAt_iff.mp hft_cont _ hpos_val
      set r:=min δ (min (s/2) ((L-s)/2))
      have hr_pos : 0 < r:=lt_min hδ_pos (lt_min (by linarith [hs.1]) (by linarith [hs.2]))
      have hc_pos : 0 < s-r:=by linarith [min_le_right δ (min (s/2) ((L-s)/2)), min_le_left (s/2) ((L-s)/2)]
      have hd_lt : s+r < L:=by linarith [min_le_right δ (min (s/2) ((L-s)/2)), min_le_right (s/2) ((L-s)/2)]
      obtain ⟨v, hv_supp, hv_eq⟩:=exists_bump_H1Per hc_pos.le (by linarith : s-r < s+r) (hd_lt.le.trans hL_le)
        (forceTerm η (ψs.eval s))
      have hy_mem : (∫ t in (s-r)..(s+r), dSign (ψs.eval t) (v.eval t)) ∈ spanS :=
        Submodule.subset_span ⟨s-r, s+r, v, hc_pos, by linarith, hd_lt, hv_supp, rfl⟩
      have horth0:=hη_orth _ hy_mem
      have hcont_ds : ContinuousOn (fun t => dSign (ψs.eval t) (v.eval t)) (Icc (s-r) (s+r)) :=
        fun t ht => (continuousAt_dSign ψs.eval_continuous.continuousAt v.eval_continuous.continuousAt
          (hnz t ⟨lt_of_lt_of_le hc_pos ht.1, lt_of_le_of_lt ht.2 hd_lt⟩)).continuousWithinAt
      have hclm:=(innerSL ℝ η).intervalIntegral_comp_comm
        (hcont_ds.intervalIntegrable_of_Icc (μ:=volume) (by linarith))
      have hint_pos : 0 < ∫ t in (s-r)..(s+r), inner ℝ η (dSign (ψs.eval t) (v.eval t)):=by
        have hcont_in : ContinuousOn (fun t => inner ℝ η (dSign (ψs.eval t) (v.eval t))) (Icc (s-r) (s+r)) :=
          continuousOn_const.inner hcont_ds
        have hnn : ∀ t ∈ Icc (s-r) (s+r), 0 ≤ inner ℝ η (dSign (ψs.eval t) (v.eval t)):=fun t ht => by
          rcases ht.1.eq_or_lt with hL | hL
          · rw [← hL, hv_supp (s-r) ⟨hc_pos.le, by linarith [hd_lt, hL_le]⟩ (by simp)]
            simp [dSign]
          rcases ht.2.eq_or_lt with hR | hR
          · rw [hR, hv_supp (s+r) ⟨by linarith [hc_pos], hd_lt.le.trans hL_le⟩ (by simp)]
            simp [dSign]
          · rw [dSign_self_adjoint, hv_eq t ⟨hL, hR⟩, real_inner_smul_right]
            have hsin_nn : 0 ≤ Real.sin (π*(t-(s-r))/(s+r-(s-r))) :=
              Real.sin_nonneg_of_nonneg_of_le_pi
                (div_nonneg (mul_nonneg Real.pi_pos.le (by linarith [hL])) (by linarith))
                (by rw [div_le_iff₀ (by linarith)]; nlinarith [hR, Real.pi_pos])
            have hdt : dist t s < δ:=by
              rw [Real.dist_eq, abs_lt]
              have hr_le : r ≤ δ:=min_le_left _ _
              exact ⟨by linarith, by linarith⟩
            have:=hδ hdt; rw [Real.dist_eq] at this
            exact mul_nonneg hsin_nn (by linarith [(abs_lt.mp this).1])
        have hpos_s : 0 < inner ℝ η (dSign (ψs.eval s) (v.eval s)):=by
          rw [dSign_self_adjoint, hv_eq s ⟨by linarith, by linarith⟩, real_inner_smul_right]
          have harg : π*(s-(s-r))/(s+r-(s-r))=π/2:=by
            field_simp [hr_pos.ne']; ring
          rw [harg, Real.sin_pi_div_two, one_mul]; exact hpos_val
        have hge_half:=hcont_in.continuousAt (Icc_mem_nhds (sub_lt_self s hr_pos) (lt_add_of_pos_right s hr_pos))
        obtain ⟨ρ, hρ_pos, hρ⟩:=Metric.continuousAt_iff.mp hge_half (inner ℝ η (dSign (ψs.eval s) (v.eval s))/2) (by linarith)
        set ρ':=min (ρ / 2) (r/2)
        have hρ'_pos : 0 < ρ':=lt_min (by linarith only [hρ_pos]) (by linarith only [hr_pos])
        have hρ'_le_ρ : ρ' ≤ ρ / 2:=min_le_left _ _
        have hρ'_le_r : ρ' ≤ r/2:=min_le_right _ _
        have hρ'_lt_r : ρ' < r:=by linarith only [hρ'_le_r, hr_pos]
        have hsub_i : Icc (s - ρ') (s + ρ') ⊆ Icc (s-r) (s+r) :=
          Icc_subset_Icc (by linarith only [hρ'_lt_r]) (by linarith only [hρ'_lt_r])
        have hmid_lb : ∀ t ∈ Icc (s - ρ') (s + ρ'),
            inner ℝ η (dSign (ψs.eval s) (v.eval s))/2 ≤ inner ℝ η (dSign (ψs.eval t) (v.eval t)):=fun t ht => by
          have hdist : dist t s ≤ ρ':=by
            rw [Real.dist_eq, abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hd:=hρ (lt_of_le_of_lt hdist (by linarith only [hρ'_le_ρ, hρ_pos]))
          rw [Real.dist_eq, abs_lt] at hd; linarith
        have hlo_int : ∫ _ in (s - ρ')..(s + ρ'), inner ℝ η (dSign (ψs.eval s) (v.eval s))/2 ≤
            ∫ t in (s - ρ')..(s + ρ'), inner ℝ η (dSign (ψs.eval t) (v.eval t)) :=
          intervalIntegral.integral_mono_on (by linarith only [hρ'_pos]) intervalIntegrable_const
            ((hcont_in.mono hsub_i).intervalIntegrable_of_Icc (by linarith only [hρ'_pos])) hmid_lb
        have hsplit1:=integral_add_adjacent_intervals (a:=s-r) (b:=s - ρ') (c:=s+r)
          ((hcont_in.mono (Icc_subset_Icc_right (by linarith only [hρ'_pos, hρ'_lt_r]))).intervalIntegrable_of_Icc (by linarith only [hρ'_lt_r]))
          ((hcont_in.mono (Icc_subset_Icc_left (by linarith only [hρ'_lt_r]))).intervalIntegrable_of_Icc (μ:=volume) (by linarith only [hρ'_pos, hr_pos]))
        have hsplit2:=integral_add_adjacent_intervals (a:=s - ρ') (b:=s + ρ') (c:=s+r)
          ((hcont_in.mono hsub_i).intervalIntegrable_of_Icc (by linarith only [hρ'_pos]))
          ((hcont_in.mono (Icc_subset_Icc_left (by linarith only [hρ'_pos, hρ'_lt_r]))).intervalIntegrable_of_Icc (μ:=volume) (by linarith only [hρ'_lt_r]))
        have hnnL : 0 ≤ ∫ t in (s-r)..(s - ρ'), inner ℝ η (dSign (ψs.eval t) (v.eval t)) :=
          intervalIntegral.integral_nonneg (by linarith only [hρ'_lt_r]) fun t ht =>
            hnn t ⟨ht.1, ht.2.trans (by linarith only [hρ'_pos, hr_pos])⟩
        have hnnR : 0 ≤ ∫ t in (s + ρ')..(s+r), inner ℝ η (dSign (ψs.eval t) (v.eval t)) :=
          intervalIntegral.integral_nonneg (by linarith only [hρ'_lt_r]) fun t ht =>
            hnn t ⟨le_trans (by linarith only [hρ'_pos, hr_pos]) ht.1, ht.2⟩
        rw [intervalIntegral.integral_const, smul_eq_mul] at hlo_int
        linarith [mul_pos (by linarith : (0 : ℝ) < (s + ρ')-(s - ρ')) (by linarith : 0 < inner ℝ η (dSign (ψs.eval s) (v.eval s))/2)]
      have : ∫ t in (s-r)..(s+r), inner ℝ η (dSign (ψs.eval t) (v.eval t))=0:=by
        simpa [innerSL_apply_apply, horth0] using hclm
      linarith
    let e : EuclideanSpace ℝ (Fin m):=H1Per.signVec η
    have hcoeff : ∀ s ∈ Ioo 0 L, H1Per.signVec (ψs.eval s)=(inner ℝ e (H1Per.signVec (ψs.eval s))) • e ∧
        |inner ℝ e (H1Per.signVec (ψs.eval s))| = 1:=fun s hs => by
      have hne_s:=hnz s hs
      have hf0:=hpar s hs
      dsimp only [forceTerm] at hf0
      have hsub0 : η - inner ℝ (H1Per.signVec (ψs.eval s)) η • H1Per.signVec (ψs.eval s)=0 :=
        (smul_eq_zero.mp hf0).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hne_s))
      have hη_eq : η = inner ℝ (H1Per.signVec (ψs.eval s)) η • H1Per.signVec (ψs.eval s):=sub_eq_zero.mp hsub0
      set α:=inner ℝ (H1Per.signVec (ψs.eval s)) η
      have hα_ne : α ≠ 0:=fun h => hη_ne (by simpa [h] using hη_eq)
      have hsn : ‖H1Per.signVec (ψs.eval s)‖=1:=by
        rw [H1Per.signVec_of_ne_zero hne_s, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne_s)]
      have he_eq : e=(α / |α|) • H1Per.signVec (ψs.eval s):=by
        dsimp only [e]; rw [H1Per.signVec_of_ne_zero hη_ne, hη_eq, norm_smul, Real.norm_eq_abs, hsn, mul_one, smul_smul]
        congr 1; ring
      have hin : inner ℝ e (H1Per.signVec (ψs.eval s)) = α / |α|:=by
        rw [he_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, hsn]; ring
      have habs : abs (α / |α|)=1:=by rw [abs_div, abs_abs, div_self (abs_ne_zero.mpr hα_ne)]
      refine ⟨?_, by rwa [hin]⟩
      rw [hin, he_eq, smul_smul, show (α / |α|)*(α / |α|)=1 by
        have:=congrArg (· ^ 2) habs; simpa [sq, sq_abs] using this, one_smul]
    let sc : ℝ → ℝ:=fun s => inner ℝ e (H1Per.signVec (ψs.eval s))
    have hsc_cont : ContinuousOn sc (Ioo 0 L):=fun s hs => by
      have hne_s:=hnz s hs
      have hn : ContinuousAt (fun t => ‖ψs.eval t‖) s:=ψs.eval_continuous.norm.continuousAt
      have hsgn : ContinuousAt (fun t => H1Per.signVec (ψs.eval t)) s:=by
        refine ((hn.inv₀ (norm_ne_zero_iff.mpr hne_s)).smul ψs.eval_continuous.continuousAt).congr ?_
        exact (ψs.eval_continuous.continuousAt.eventually_ne hne_s).mono fun t ht => (H1Per.signVec_of_ne_zero ht).symm
      exact (continuousAt_const.inner hsgn).continuousWithinAt
    have hsc_pm : ∀ s ∈ Ioo 0 L, sc s=1 ∨ sc s = -1:=fun s hs => abs_eq one_pos.le |>.mp (hcoeff s hs).2
    have hconst : ∀ s ∈ Ioo 0 L, sc s=sc (L/2):=by
      have hmid : L/2 ∈ Ioo 0 L:=⟨by linarith, by linarith⟩
      intro s hs
      have hno0 : ∀ t ∈ Ioo 0 L, sc t ≠ 0:=fun t ht hz => by
        rcases hsc_pm t ht with h | h <;> linarith
      by_contra hne_sc
      have hord : (sc s < 0 ∧ 0 < sc (L/2)) ∨ (sc (L/2) < 0 ∧ 0 < sc s):=by
        rcases hsc_pm s hs with h1 | h1 <;> rcases hsc_pm (L/2) hmid with h2 | h2
        · exact absurd (h1.trans h2.symm) hne_sc
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact absurd (h1.trans h2.symm) hne_sc
      have hsub : Icc (min s (L/2)) (max s (L/2)) ⊆ Ioo 0 L :=
        fun x hx => ⟨lt_of_lt_of_le (lt_min hs.1 hmid.1) hx.1, lt_of_le_of_lt hx.2 (max_lt hs.2 hmid.2)⟩
      have hconn:=isPreconnected_Icc.image sc (hsc_cont.mono hsub)
      have hs_mem : sc s ∈ sc '' Icc (min s (L/2)) (max s (L/2)) :=
        ⟨s, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
      have hm_mem : sc (L/2) ∈ sc '' Icc (min s (L/2)) (max s (L/2)) :=
        ⟨L/2, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
      have h0_mem : (0 : ℝ) ∈ sc '' Icc (min s (L/2)) (max s (L/2)):=by
        rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hconn.Icc_subset hs_mem hm_mem ⟨h1.le, h2.le⟩
        · exact hconn.Icc_subset hm_mem hs_mem ⟨h1.le, h2.le⟩
      obtain ⟨t, ht, htz⟩:=h0_mem
      exact hno0 t (hsub ht) htz
    have hval : ∫ s in (0 : ℝ)..L, H1Per.signVec (ψs.eval s)=(L*sc (L/2)) • e:=by
      rw [integral_of_le hL_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have : ∫ s in Ioo 0 L, H1Per.signVec (ψs.eval s) = ∫ _ in Ioo 0 L, (sc (L/2)) • e :=
        setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by
          rw [(hcoeff s hs).1]; change sc s • e=_; rw [hconst s hs]
      rw [this, setIntegral_const, Real.volume_real_Ioo_of_le hL_pos.le, sub_zero, smul_smul]
    rw [hmean] at hval
    have hn_val:=congrArg norm hval.symm
    have he_n : ‖e‖=1:=by
      rw [show e=‖η‖⁻¹ • η from H1Per.signVec_of_ne_zero hη_ne, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη_ne)]
    rw [norm_zero, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hL_pos,
      (hcoeff (L/2) ⟨by linarith, by linarith⟩).2, mul_one, he_n, mul_one] at hn_val
    linarith
  have hmem_e : ∀ i : Fin m, ∃ (F : Finset (EuclideanSpace ℝ (Fin m))) (a : EuclideanSpace ℝ (Fin m) → ℝ),
      (∀ y ∈ F, y ∈ S) ∧ ∑ y ∈ F, a y • y=EuclideanSpace.single i (1 : ℝ):=by
    intro i
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ Submodule.span ℝ S:=by
      change EuclideanSpace.single i (1 : ℝ) ∈ spanS; rw [htop]; trivial
    classical
    rw [Finsupp.mem_span_iff_linearCombination] at hmem
    obtain ⟨l, hl_eq⟩:=hmem
    refine ⟨l.support.image Subtype.val, fun y => if h : y ∈ S then l ⟨y, h⟩ else 0, ?_, ?_⟩
    · intro y hy; obtain ⟨z, _, rfl⟩:=Finset.mem_image.mp hy; exact z.2
    · rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
      rw [← hl_eq, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only; rw [dif_pos z.2]
  choose Fi ai hFi_mem hFi_sum using hmem_e
  let Fall : Finset (EuclideanSpace ℝ (Fin m)):=Finset.univ.biUnion Fi
  have hS_wit : ∀ y : EuclideanSpace ℝ (Fin m), y ∈ Fall →
      ∃ (cy dy : ℝ) (vy : H1Per m), 0 < cy ∧ cy < dy ∧ dy < L ∧
        (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo cy dy → vy.eval s=0) ∧
        ∫ s in cy..dy, dSign (ψs.eval s) (vy.eval s)=y:=by
    intro y hy
    obtain ⟨i, _, hi⟩:=Finset.mem_biUnion.mp hy
    exact hFi_mem i y hi
  choose cy dy vy hcy_pos hcd_y hdy_lt hvy_supp hvy_int using hS_wit
  have hm_ne : Nonempty (Fin m):=⟨⟨0, hm⟩⟩
  have hFall_ne : Fall.Nonempty:=by
    obtain ⟨i0⟩:=hm_ne
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hF0 : Fi i0 = ∅:=Finset.subset_empty.mp (by rw [← hempty]; exact Finset.subset_biUnion_of_mem Fi (Finset.mem_univ i0))
    have hbad:=hFi_sum i0; rw [hF0, Finset.sum_empty] at hbad
    have:=congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i0) hbad
    simp [EuclideanSpace.single_apply] at this
  set c : ℝ:=Fall.inf' hFall_ne (fun y => if h : y ∈ Fall then cy y h else L/2)
  set d : ℝ:=Fall.sup' hFall_ne (fun y => if h : y ∈ Fall then dy y h else L/2)
  have hc_pos : 0 < c:=by
    obtain ⟨y, hy, heq⟩:=Finset.exists_mem_eq_inf' hFall_ne (fun y => if h : y ∈ Fall then cy y h else L/2)
    change 0 < Fall.inf' _ _; rw [heq, dif_pos hy]; exact hcy_pos y hy
  have hd_lt : d < L:=by
    obtain ⟨y, hy, heq⟩:=Finset.exists_mem_eq_sup' hFall_ne (fun y => if h : y ∈ Fall then dy y h else L/2)
    change Fall.sup' _ _ < L; rw [heq, dif_pos hy]; exact hdy_lt y hy
  have hcd : c < d:=by
    obtain ⟨y, hy⟩:=hFall_ne
    have h1 : c ≤ cy y hy:=by
      have:=Finset.inf'_le (f:=fun y => if h : y ∈ Fall then cy y h else L/2) hy; simpa [hy] using this
    have h2 : dy y hy ≤ d:=by
      have:=Finset.le_sup' (f:=fun y => if h : y ∈ Fall then dy y h else L/2) hy; simpa [hy] using this
    linarith [hcd_y y hy]
  let mkSum : Finset (EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin m) → ℝ) → H1Per m :=
    fun F a =>
      { ψ₀:=∑ y ∈ F, if h : y ∈ Fall then a y • (vy y h).ψ₀ else 0
        g:=fun s => ∑ y ∈ F, if h : y ∈ Fall then a y • (vy y h).g s else 0
        hg_per:=fun s => Finset.sum_congr rfl fun y _ => by split_ifs with h <;> [simp [(vy y h).hg_per s]; rfl]
        hg_mem:=memLp_finset_sum F fun y _ => by
          split_ifs with h
          · exact (vy y h).hg_mem.const_smul (a y)
          · exact memLp_const 0
        hmean:=by
          rw [intervalIntegral.integral_finset_sum fun y _ => by
            split_ifs with h
            · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
                (((vy y h).hg_int_Ioc).smul (a y))
            · exact intervalIntegrable_const]
          exact Finset.sum_eq_zero fun y _ => by
            split_ifs with h
            · rw [intervalIntegral.integral_smul, (vy y h).hmean, smul_zero]
            · exact intervalIntegral.integral_zero }
  let w : Fin m → H1Per m:=fun i => mkSum (Fi i) (ai i)
  have hw_eval : ∀ i s, (w i).eval s = ∑ y ∈ Fi i, if h : y ∈ Fall then ai i y • (vy y h).eval s else 0:=by
    intro i s
    change (∑ y ∈ Fi i, _) + ∫ t in (0 : ℝ)..s, (∑ y ∈ Fi i, _)=_
    rw [intervalIntegral.integral_finset_sum fun y _ => by
      split_ifs with h
      · exact ((vy y h).hg_int_any 0 s).smul (ai i y)
      · exact intervalIntegrable_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · rw [intervalIntegral.integral_smul, ← smul_add]; rfl
    · simp
  refine ⟨w, c, d, hc_pos, hcd, hd_lt, ?_, ?_⟩
  · intro i s hs hnot
    rw [hw_eval]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hyF : y ∈ Fall:=Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hy⟩
    rw [dif_pos hyF]
    have h1 : c ≤ cy y hyF:=by
      have:=Finset.inf'_le (f:=fun y => if h : y ∈ Fall then cy y h else L/2) hyF; simpa [hyF] using this
    have h2 : dy y hyF ≤ d:=by
      have:=Finset.le_sup' (f:=fun y => if h : y ∈ Fall then dy y h else L/2) hyF; simpa [hyF] using this
    rw [hvy_supp y hyF s hs (fun hin => hnot ⟨lt_of_le_of_lt h1 hin.1, lt_of_lt_of_le hin.2 h2⟩), smul_zero]
  · intro i
    have hlin : ∀ s, dSign (ψs.eval s) ((w i).eval s) =
        ∑ y ∈ Fi i, if h : y ∈ Fall then ai i y • dSign (ψs.eval s) ((vy y h).eval s) else 0:=fun s => by
      rw [hw_eval]
      have hd_add : ∀ (F : Finset (EuclideanSpace ℝ (Fin m))) (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
          dSign (ψs.eval s) (∑ y ∈ F, f y) = ∑ y ∈ F, dSign (ψs.eval s) (f y):=by
        intro F f; classical
        induction F using Finset.induction_on with
        | empty => simp [dSign]
        | @insert x F hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]
          ext j; simp only [dSign, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_add_right]; ring
      rw [hd_add]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with h
      · ext j
        simp only [dSign, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_right]
        ring
      · simp [dSign]
    simp_rw [hlin]
    have hds_cont : ∀ y (hy : y ∈ Fall), ContinuousOn (fun s => dSign (ψs.eval s) ((vy y hy).eval s)) (Icc c d) :=
      fun y hy s hs => (continuousAt_dSign ψs.eval_continuous.continuousAt (vy y hy).eval_continuous.continuousAt
        (hnz s ⟨lt_of_lt_of_le hc_pos hs.1, lt_of_le_of_lt hs.2 hd_lt⟩)).continuousWithinAt
    rw [intervalIntegral.integral_finset_sum fun y _ => by
      split_ifs with h
      · exact ((hds_cont y h).const_smul (ai i y)).intervalIntegrable_of_Icc hcd.le
      · exact intervalIntegrable_const]
    rw [← hFi_sum i]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyF : y ∈ Fall:=Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hy⟩
    simp only [dif_pos hyF]; rw [intervalIntegral.integral_smul]
    congr 1
    have h1 : c ≤ cy y hyF:=by
      have:=Finset.inf'_le (f:=fun y => if h : y ∈ Fall then cy y h else L/2) hyF; simpa [hyF] using this
    have h2 : dy y hyF ≤ d:=by
      have:=Finset.le_sup' (f:=fun y => if h : y ∈ Fall then dy y h else L/2) hyF; simpa [hyF] using this
    refine Eq.trans ?_ (hvy_int y hyF)
    have hi : ∀ u v, c ≤ u → u ≤ v → v ≤ d →
        IntervalIntegrable (fun s => dSign (ψs.eval s) ((vy y hyF).eval s)) volume u v:=fun u v hu huv hv =>
      ((hds_cont y hyF).mono (Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
    rw [← integral_add_adjacent_intervals (hi c (cy y hyF) le_rfl h1 ((hcd_y y hyF).le.trans h2))
          (hi (cy y hyF) d h1 ((hcd_y y hyF).le.trans h2) le_rfl),
        ← integral_add_adjacent_intervals (hi (cy y hyF) (dy y hyF) h1 (hcd_y y hyF).le h2)
          (hi (dy y hyF) d (h1.trans (hcd_y y hyF).le) h2 le_rfl)]
    have hL0 : ∫ s in c..cy y hyF, dSign (ψs.eval s) ((vy y hyF).eval s)=0:=by
      have : ∫ s in c..cy y hyF, dSign (ψs.eval s) ((vy y hyF).eval s) = ∫ _ in c..cy y hyF, (0 : EuclideanSpace ℝ (Fin m)) :=
        integral_congr fun s hs => by
          rw [uIcc_of_le h1] at hs
          rw [hvy_supp y hyF s ⟨hc_pos.le.trans hs.1, (hs.2.trans ((hcd_y y hyF).le.trans (hdy_lt y hyF).le)).trans hL_le⟩
            (fun h => not_lt_of_ge hs.2 h.1)]; simp [dSign]
      rw [this, intervalIntegral.integral_zero]
    have hR0 : ∫ s in dy y hyF..d, dSign (ψs.eval s) ((vy y hyF).eval s)=0:=by
      have : ∫ s in dy y hyF..d, dSign (ψs.eval s) ((vy y hyF).eval s) = ∫ _ in dy y hyF..d, (0 : EuclideanSpace ℝ (Fin m)) :=
        integral_congr fun s hs => by
          rw [uIcc_of_le h2] at hs
          rw [hvy_supp y hyF s ⟨(hc_pos.le.trans (h1.trans (hcd_y y hyF).le)).trans hs.1, (hs.2.trans hd_lt.le).trans hL_le⟩
            (fun h => not_lt_of_ge hs.1 h.2)]; simp [dSign]
      rw [this, intervalIntegral.integral_zero]
    rw [hL0, hR0, zero_add, add_zero]
end LagrangeMult
section MultiplierRegularity
set_option maxHeartbeats 800000 in
lemma banach_multiplier_step {m : ℕ} {c d : ℝ} (hc0 : 0 ≤ c) (hcd : c < d) (hd2 : d ≤ 2*π)
    {ψs : H1Per m} (hadm : ψs.Admissible)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    (hnz : ∀ s ∈ Icc c d, ψs.eval s ≠ 0)
    (w : Fin m → H1Per m)
    (hw_supp : ∀ i, ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → (w i).eval s=0)
    (hw_int : ∀ i, ∫ s in c..d, dSign (ψs.eval s) ((w i).eval s)=EuclideanSpace.single i (1 : ℝ))
    (v₀ : H1Per m)
    (hv₀_supp : ∀ s ∈ Ioo (0 : ℝ) (2*π), s ∉ Ioo c d → v₀.eval s=0) :
    let lam:=ψs.energy
    let L2:=fun v : H1Per m =>
      (∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s)) -
      lam*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s))
    let μ : EuclideanSpace ℝ (Fin m):=∑ i : Fin m, L2 (w i) • EuclideanSpace.single i (1 : ℝ)
    L2 v₀=inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v₀.eval s)):=by
  intro lam L2 μ
  have h2pi:=Real.two_pi_pos
  have hdc_pos : 0 < d-c:=sub_pos.mpr hcd
  obtain ⟨tm, htm, htm_min⟩:=isCompact_Icc.exists_isMinOn ⟨c, le_rfl, hcd.le⟩ ψs.eval_continuous.norm.continuousOn
  set r : ℝ:=‖ψs.eval tm‖
  have hr_pos : 0 < r:=norm_pos_iff.mpr (hnz tm htm)
  have hr_lb : ∀ s ∈ Icc c d, r ≤ ‖ψs.eval s‖:=fun s hs => htm_min hs
  obtain ⟨M0, hM0⟩:=isCompact_Icc.exists_bound_of_continuousOn v₀.eval_continuous.continuousOn
  have hMi_ex : ∀ i : Fin m, ∃ Mi : ℝ, ∀ s ∈ Icc c d, ‖(w i).eval s‖ ≤ Mi:=fun i =>
    isCompact_Icc.exists_bound_of_continuousOn (w i).eval_continuous.continuousOn
  choose Mi hMi using hMi_ex
  set M : ℝ:=max (max M0 0) (∑ i : Fin m, max (Mi i) 0)+1
  have hM_pos : 0 < M:=by
    have : 0 ≤ ∑ i : Fin m, max (Mi i) 0:=Finset.sum_nonneg fun i _ => le_max_right _ _
    dsimp only [M]; linarith [le_max_right M0 0, le_max_left (max M0 0) (∑ i : Fin m, max (Mi i) 0)]
  have hv0_bd : ∀ s ∈ Icc c d, ‖v₀.eval s‖ ≤ M:=fun s hs => by
    have h1:=(hM0 s hs).trans (le_max_left M0 0)
    exact h1.trans ((le_max_left _ _).trans (by linarith))
  have hsum_w_bd : ∀ (α : EuclideanSpace ℝ (Fin m)) (s : ℝ), s ∈ Icc c d →
      ‖∑ i : Fin m, α i • (w i).eval s‖ ≤ M*‖α‖:=fun α s hs => by
    calc ‖∑ i : Fin m, α i • (w i).eval s‖
        ≤ ∑ i : Fin m, |α i| * ‖(w i).eval s‖:=(norm_sum_le _ _).trans
            (Finset.sum_le_sum fun i _ => by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ∑ i : Fin m, ‖α‖*max (Mi i) 0:=Finset.sum_le_sum fun i _ =>
            mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le α i)
              ((hMi i s hs).trans (le_max_left _ _)) (norm_nonneg _) (norm_nonneg _)
      _=(∑ i : Fin m, max (Mi i) 0)*‖α‖:=by rw [← Finset.mul_sum, mul_comm]
      _ ≤ M*‖α‖:=mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (by linarith)) (norm_nonneg _)
  let mkPert : ℝ → EuclideanSpace ℝ (Fin m) → H1Per m:=fun t α =>
    { ψ₀:=ψs.ψ₀+t • v₀.ψ₀ + ∑ i : Fin m, α i • (w i).ψ₀
      g:=fun s => ψs.g s+t • v₀.g s + ∑ i : Fin m, α i • (w i).g s
      hg_per:=fun s => by simp [ψs.hg_per s, v₀.hg_per s, fun i => (w i).hg_per s]
      hg_mem:=(ψs.hg_mem.add (v₀.hg_mem.const_smul t)).add
        (memLp_finset_sum Finset.univ fun i _ => (w i).hg_mem.const_smul (α i))
      hmean:=by
        have hi1 : IntervalIntegrable ψs.g volume 0 (2*π) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ψs.hg_int_Ioc
        have hi2 : IntervalIntegrable (fun x => t • v₀.g x) volume 0 (2*π) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (v₀.hg_int_Ioc.smul t)
        have hi12 : IntervalIntegrable (fun x => ψs.g x+t • v₀.g x) volume 0 (2*π):=hi1.add hi2
        have hi_sum : ∀ i ∈ (Finset.univ : Finset (Fin m)),
            IntervalIntegrable (fun s => α i • (w i).g s) volume 0 (2*π):=fun i _ =>
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((w i).hg_int_Ioc.smul (α i))
        have hi3 : IntervalIntegrable (fun s => ∑ i : Fin m, α i • (w i).g s) volume 0 (2*π) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
            (integrable_finset_sum Finset.univ fun i _ => (w i).hg_int_Ioc.smul (α i))
        change ∫ x in (0 : ℝ)..2*π, ((ψs.g x+t • v₀.g x) + ∑ i : Fin m, α i • (w i).g x)=0
        rw [intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
          ψs.hmean, intervalIntegral.integral_smul, v₀.hmean, smul_zero, add_zero, zero_add,
          intervalIntegral.integral_finset_sum hi_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [intervalIntegral.integral_smul, (w i).hmean, smul_zero] }
  have hpert_eval : ∀ t α s, (mkPert t α).eval s =
      ψs.eval s+t • v₀.eval s + ∑ i : Fin m, α i • (w i).eval s:=by
    intro t α s
    change (ψs.ψ₀+t • v₀.ψ₀ + ∑ i, α i • (w i).ψ₀) +
      ∫ x in (0 : ℝ)..s, ((ψs.g x+t • v₀.g x) + ∑ i, α i • (w i).g x)=_
    have hi1 : IntervalIntegrable ψs.g volume 0 s:=ψs.hg_int_any 0 s
    have hi2 : IntervalIntegrable (fun x => t • v₀.g x) volume 0 s:=(v₀.hg_int_any 0 s).smul t
    have hi12 : IntervalIntegrable (fun x => ψs.g x+t • v₀.g x) volume 0 s:=hi1.add hi2
    have hi_sum : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        IntervalIntegrable (fun x => α i • (w i).g x) volume 0 s:=fun i _ => ((w i).hg_int_any 0 s).smul (α i)
    have hi3 : IntervalIntegrable (fun x => ∑ i : Fin m, α i • (w i).g x) volume 0 s:=by
      have h:=IntervalIntegrable.sum Finset.univ (f:=fun i x => α i • (w i).g x) hi_sum
      have hfn : (∑ i : Fin m, fun x => α i • (w i).g x)=fun x => ∑ i : Fin m, α i • (w i).g x:=by
        funext x; simp
      rwa [hfn] at h
    rw [intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_smul, intervalIntegral.integral_finset_sum hi_sum]
    simp_rw [intervalIntegral.integral_smul]
    simp only [H1Per.eval, smul_add, Finset.sum_add_distrib]
    abel
  let Φ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m):=fun t α =>
    ∫ s in c..d, (H1Per.signVec ((mkPert t α).eval s)-H1Per.signVec (ψs.eval s))
  set Tv₀ : EuclideanSpace ℝ (Fin m):=∫ s in c..d, dSign (ψs.eval s) (v₀.eval s)
  set K_lip : ℝ:=(d-c)*(6/(r/2) ^ 2)*(2*M)*M
  have hK_nn : 0 ≤ K_lip:=by positivity
  set rad : ℝ:=min (r/(4*M)) (1/(2*(K_lip+1)))
  have hrad_pos : 0 < rad:=lt_min (by positivity) (by positivity)
  have hpert_lb : ∀ t α, |t| ≤ rad → ‖α‖ ≤ rad → ∀ s ∈ Icc c d, r/2 ≤ ‖(mkPert t α).eval s‖:=by
    intro t α ht hα s hs
    have hpert : ‖t • v₀.eval s + ∑ i : Fin m, α i • (w i).eval s‖ ≤ r/2:=by
      have h1 : ‖t • v₀.eval s‖ ≤ rad*M:=by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul ht (hv0_bd s hs) (norm_nonneg _) hrad_pos.le
      have h2 : ‖∑ i : Fin m, α i • (w i).eval s‖ ≤ rad*M :=
        (hsum_w_bd α s hs).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hα hM_pos.le)
      have hradM : rad*M ≤ r/4:=by
        calc rad*M ≤ (r/(4*M))*M:=mul_le_mul_of_nonneg_right (min_le_left _ _) hM_pos.le
          _=r/4:=by field_simp [hM_pos.ne']
      exact (norm_add_le _ _).trans (by linarith)
    rw [hpert_eval, add_assoc]
    have:=norm_sub_norm_le (ψs.eval s) (-(t • v₀.eval s + ∑ i : Fin m, α i • (w i).eval s))
    rw [sub_neg_eq_add, norm_neg] at this
    linarith [hr_lb s hs]
  have hds_cont_sum : ∀ (h : H1Per m), ContinuousOn (fun s => dSign (ψs.eval s) (h.eval s)) (Icc c d) :=
    fun h s hs => (continuousAt_dSign ψs.eval_continuous.continuousAt h.eval_continuous.continuousAt (hnz s hs)).continuousWithinAt
  have hΦ_diff : ∀ t α α', |t| ≤ rad → ‖α‖ ≤ rad → ‖α'‖ ≤ rad →
      ‖(Φ t α' - Φ t α)-(α' - α)‖ ≤ (1/2)*‖α' - α‖:=by
    intro t α α' ht hα hα'
    let D : ℝ → EuclideanSpace ℝ (Fin m):=fun s => ∑ i : Fin m, (α' i - α i) • (w i).eval s
    have hD_bd : ∀ s ∈ Icc c d, ‖D s‖ ≤ M*‖α' - α‖:=fun s hs => by
      have : D s = ∑ i : Fin m, (α' - α) i • (w i).eval s:=by ext j; simp [D]
      rw [this]; exact hsum_w_bd (α' - α) s hs
    have hα_lin : ∫ s in c..d, dSign (ψs.eval s) (D s) = α' - α:=by
      have hlin : ∀ s, dSign (ψs.eval s) (D s) = ∑ i : Fin m, (α' i - α i) • dSign (ψs.eval s) ((w i).eval s):=by
        intro s
        have hadd : ∀ (F : Finset (Fin m)) (f : Fin m → EuclideanSpace ℝ (Fin m)),
            dSign (ψs.eval s) (∑ i ∈ F, f i) = ∑ i ∈ F, dSign (ψs.eval s) (f i):=by
          intro F f; classical
          induction F using Finset.induction_on with
          | empty => simp [dSign]
          | @insert x F hx ih =>
            rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]
            ext j; simp only [dSign, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_add_right]; ring
        rw [hadd]; refine Finset.sum_congr rfl fun i _ => ?_
        ext j; simp only [dSign, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_right]; ring
      simp_rw [hlin]
      have hsum_int : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          IntervalIntegrable (fun s => (α' i - α i) • dSign (ψs.eval s) ((w i).eval s)) volume c d:=fun i _ =>
        ((hds_cont_sum (w i)).const_smul (α' i - α i)).intervalIntegrable_of_Icc hcd.le
      rw [intervalIntegral.integral_finset_sum hsum_int]
      ext j
      simp_rw [intervalIntegral.integral_smul, hw_int]
      simp [Pi.single_apply]
    have hpt : ∀ s ∈ Icc c d,
        ‖(H1Per.signVec ((mkPert t α').eval s)-H1Per.signVec ((mkPert t α).eval s)) -
          dSign (ψs.eval s) (D s)‖ ≤ (6/(r/2) ^ 2)*(2*M*rad)*(M*‖α' - α‖):=by
      intro s hs
      have hseg : ∀ u ∈ Icc (0 : ℝ) 1, r/2 ≤ ‖(mkPert t (α + u • (α' - α))).eval s‖:=fun u hu => by
        have hnorm_u : ‖α + u • (α' - α)‖ ≤ rad:=by
          have : α + u • (α' - α)=(1-u) • α + u • α':=by rw [sub_smul, one_smul, smul_sub]; abel
          rw [this]
          calc ‖(1-u) • α + u • α'‖ ≤ (1-u)*‖α‖+u*‖α'‖ :=
                (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu.2), Real.norm_of_nonneg hu.1])
            _ ≤ (1-u)*rad+u*rad:=add_le_add (mul_le_mul_of_nonneg_left hα (sub_nonneg.mpr hu.2)) (mul_le_mul_of_nonneg_left hα' hu.1)
            _=rad:=by ring
        exact hpert_lb t _ ht hnorm_u s hs
      have hdiff_eq : (mkPert t α').eval s-(mkPert t α).eval s=D s:=by
        rw [hpert_eval, hpert_eval]
        have : ∑ i : Fin m, α' i • (w i).eval s - ∑ i : Fin m, α i • (w i).eval s=D s:=by
          dsimp only [D]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
        rw [← this]; abel
      have hseg_eq : ∀ u : ℝ, (mkPert t (α + u • (α' - α))).eval s=(mkPert t α).eval s+u • D s:=fun u => by
        rw [hpert_eval, hpert_eval]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib, D,
          mul_smul, Finset.smul_sum]; abel
      have hcont_u : ContinuousOn (fun u : ℝ => dSign ((mkPert t α).eval s+u • D s) (D s)) (Icc 0 1):=by
        intro u hu
        have hne_u : (mkPert t α).eval s+u • D s ≠ 0:=by
          rw [← hseg_eq u]; exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hseg u hu))
        exact (continuousAt_dSign (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
          continuousAt_const hne_u).continuousWithinAt
      have hftc : H1Per.signVec ((mkPert t α').eval s)-H1Per.signVec ((mkPert t α).eval s) =
          ∫ u in (0 : ℝ)..1, dSign ((mkPert t α).eval s+u • D s) (D s):=by
        have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun x : ℝ => H1Per.signVec ((mkPert t α).eval s+x • D s))
              (dSign ((mkPert t α).eval s+u • D s) (D s)) u:=fun u hu => by
          rw [uIcc_of_le zero_le_one] at hu
          have hne : (mkPert t α).eval s+u • D s ≠ 0:=by
            rw [← hseg_eq u]; exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hseg u hu))
          have h0 : HasDerivAt (fun x : ℝ => H1Per.signVec ((mkPert t α).eval s+u • D s+x • D s))
              (dSign ((mkPert t α).eval s+u • D s) (D s)) ((fun x : ℝ => x-u) u):=by
            simpa [sub_self] using hasDerivAt_signVec (v:=(mkPert t α).eval s+u • D s) (w:=D s) hne
          have hcomp:=HasDerivAt.scomp (𝕜:=ℝ) (h:=fun x : ℝ => x-u) u h0
            (by simpa using (hasDerivAt_id u).sub_const u)
          have heq : (fun x : ℝ => H1Per.signVec ((mkPert t α).eval s+u • D s+(x-u) • D s)) =
              fun x => H1Per.signVec ((mkPert t α).eval s+x • D s):=by
            funext x; congr 1; rw [sub_smul]; abel
          simpa [Function.comp_def, heq, one_smul] using hcomp
        have hcont_u : ContinuousOn (fun u : ℝ => dSign ((mkPert t α).eval s+u • D s) (D s)) (Icc 0 1):=by
          intro u hu
          refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
          set C:=6/(r/2) ^ 2*‖D s‖*‖D s‖+1
          refine ⟨ε / C, div_pos hε (by positivity), fun x hx hxd => ?_⟩
          have hx_lb : r/2 ≤ ‖(mkPert t α).eval s+x • D s‖:=by rw [← hseg_eq x]; exact hseg x hx
          have hu_lb : r/2 ≤ ‖(mkPert t α).eval s+u • D s‖:=by rw [← hseg_eq u]; exact hseg u hu
          have hstep:=norm_dSign_sub_le (r:=r/2) (by linarith) hx_lb hu_lb (w:=D s)
          have heq : (mkPert t α).eval s+x • D s-((mkPert t α).eval s+u • D s)=(x-u) • D s:=by
            rw [sub_smul]; abel
          rw [heq, norm_smul, Real.norm_eq_abs] at hstep
          rw [dist_eq_norm]; rw [Real.dist_eq] at hxd
          calc _ ≤ (6/(r/2) ^ 2*‖D s‖*‖D s‖) * |x-u|:=by linarith only [hstep]
            _ ≤ C * |x-u|:=mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (abs_nonneg _)
            _ < C*(ε / C):=mul_lt_mul_of_pos_left hxd (by positivity)
            _ = ε:=mul_div_cancel₀ ε (by positivity)
        have hf:=integral_eq_sub_of_hasDerivAt hd
          (hcont_u.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
        simp only [one_smul, zero_smul, add_zero] at hf
        rw [← hdiff_eq, add_sub_cancel] at *
        exact hf.symm
      rw [hftc, show dSign (ψs.eval s) (D s) = ∫ _ in (0 : ℝ)..1, dSign (ψs.eval s) (D s) by simp,
        ← intervalIntegral.integral_sub]
      · refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=(6/(r/2) ^ 2)*(2*M*rad)*(M*‖α' - α‖)) fun u hu => ?_).trans (by simp)
        rw [uIoc_of_le zero_le_one] at hu
        have hu_lb : r/2 ≤ ‖(mkPert t α).eval s+u • D s‖:=by rw [← hseg_eq u]; exact hseg u ⟨hu.1.le, hu.2⟩
        have hψ_lb : r/2 ≤ ‖ψs.eval s‖:=by linarith [hr_lb s hs, hr_pos]
        have hstep:=norm_dSign_sub_le (r:=r/2) (by linarith) hu_lb hψ_lb (w:=D s)
        have hdist_u : ‖(mkPert t α).eval s+u • D s - ψs.eval s‖ ≤ 2*M*rad:=by
          rw [← hseg_eq u, hpert_eval, add_assoc, add_sub_cancel_left]
          have hnorm_u : ‖α + u • (α' - α)‖ ≤ rad:=by
            have : α + u • (α' - α)=(1-u) • α + u • α':=by rw [sub_smul, one_smul, smul_sub]; abel
            rw [this]
            exact (norm_add_le _ _).trans (by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu.2), Real.norm_of_nonneg hu.1.le]
              have ha1:=mul_le_mul_of_nonneg_left hα (sub_nonneg.mpr hu.2)
              have ha2:=mul_le_mul_of_nonneg_left hα' hu.1.le
              linarith only [ha1, ha2])
          have h1 : ‖t • v₀.eval s‖ ≤ M*rad:=by
            rw [norm_smul, Real.norm_eq_abs, mul_comm]; exact mul_le_mul (hv0_bd s hs) ht (abs_nonneg _) hM_pos.le
          have h2 : ‖∑ i : Fin m, (α + u • (α' - α)) i • (w i).eval s‖ ≤ M*rad :=
            (hsum_w_bd _ s hs).trans (mul_le_mul_of_nonneg_left hnorm_u hM_pos.le)
          exact (norm_add_le _ _).trans (by linarith)
        exact hstep.trans (mul_le_mul (mul_le_mul_of_nonneg_left hdist_u (by positivity)) (hD_bd s hs) (norm_nonneg _) (by positivity))
      · exact (hcont_u.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      · exact intervalIntegrable_const
    have hnb : ‖(Φ t α' - Φ t α)-(α' - α)‖ ≤ K_lip*rad*‖α' - α‖:=by
      conv_lhs => rw [← hα_lin]
      have hsc_c : ∀ β, ‖β‖ ≤ rad → ContinuousOn (fun s => H1Per.signVec ((mkPert t β).eval s)-H1Per.signVec (ψs.eval s)) (Icc c d):=fun β hβ s hs => by
        have hne : (mkPert t β).eval s ≠ 0:=norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb t β ht hβ s hs))
        exact ((continuousAt_signVec (mkPert t β).eval_continuous.continuousAt hne).sub
          (continuousAt_signVec ψs.eval_continuous.continuousAt (hnz s hs))).continuousWithinAt
      have hsc_diff : ContinuousOn (fun s => H1Per.signVec ((mkPert t α').eval s)-H1Per.signVec ((mkPert t α).eval s)) (Icc c d) :=
        fun s hs =>
          ((continuousAt_signVec (mkPert t α').eval_continuous.continuousAt
              (norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb t α' ht hα' s hs)))).sub
           (continuousAt_signVec (mkPert t α).eval_continuous.continuousAt
              (norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb t α ht hα s hs))))).continuousWithinAt
      have hiD : ContinuousOn (fun s => dSign (ψs.eval s) (D s)) (Icc c d):=fun s hs =>
        (continuousAt_dSign ψs.eval_continuous.continuousAt
          (continuous_finset_sum Finset.univ fun i _ => (w i).eval_continuous.const_smul (α' i - α i)).continuousAt
          (hnz s hs)).continuousWithinAt
      rw [show Φ t α' - Φ t α = ∫ s in c..d, (H1Per.signVec ((mkPert t α').eval s)-H1Per.signVec ((mkPert t α).eval s)) by
        dsimp only [Φ]; rw [← intervalIntegral.integral_sub ((hsc_c α' hα').intervalIntegrable_of_Icc hcd.le)
          ((hsc_c α hα).intervalIntegrable_of_Icc hcd.le)]
        exact integral_congr fun s _ => by abel,
        ← intervalIntegral.integral_sub (hsc_diff.intervalIntegrable_of_Icc hcd.le) (hiD.intervalIntegrable_of_Icc hcd.le)]
      have hbd:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=c) (b:=d)
        (C:=(6/(r/2) ^ 2)*(2*M*rad)*(M*‖α' - α‖)) (fun s hs => by
          rw [uIoc_of_le hcd.le] at hs; exact hpt s ⟨hs.1.le, hs.2⟩)
      rw [abs_of_pos hdc_pos] at hbd
      calc _ ≤ _:=hbd
        _=K_lip*rad*‖α' - α‖:=by dsimp only [K_lip]; ring
    have hKrad : K_lip*rad ≤ 1/2:=by
      calc K_lip*rad ≤ K_lip*(1/(2*(K_lip+1))):=mul_le_mul_of_nonneg_left (min_le_right _ _) hK_nn
        _ ≤ (K_lip+1)*(1/(2*(K_lip+1))):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _=1/2:=by field_simp [(by positivity : (0 : ℝ) < K_lip+1).ne']
    exact hnb.trans (mul_le_mul_of_nonneg_right hKrad (norm_nonneg _))
  set δt : ℝ:=min rad (rad/(2*((d-c)*(2/(r/2)*M)+1)))
  have hδt_pos : 0 < δt:=by positivity
  have hΦ_t0 : ∀ t, |t| ≤ rad → ‖Φ t 0‖ ≤ (d-c)*(2/(r/2)*M) * |t|:=fun t ht => by
    dsimp only [Φ]
    have hbd:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=c) (b:=d)
      (C:=2/(r/2)*M * |t|) (fun s hs => by
        rw [uIoc_of_le hcd.le] at hs
        have hsI : s ∈ Icc c d:=⟨hs.1.le, hs.2⟩
        have hstep:=norm_signVec_sub_le (r:=r/2) (v:=ψs.eval s) (by linarith only [hr_pos])
          (hpert_lb t 0 ht (by simp [hrad_pos.le]) s hsI) (by linarith only [hr_lb s hsI, hr_pos])
        simp only [hpert_eval, PiLp.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs] at hstep ⊢
        exact hstep.trans (by
          calc 2/(r/2)*(|t| * ‖v₀.eval s‖) ≤ 2/(r/2)*(|t| * M) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv0_bd s hsI) (abs_nonneg _)) (by positivity)
            _=2/(r/2)*M * |t|:=by ring))
    rw [abs_of_pos hdc_pos] at hbd
    simpa [hpert_eval] using hbd.trans_eq (by ring)
  have hex_α : ∀ t, |t| ≤ δt → ∃ α : EuclideanSpace ℝ (Fin m), ‖α‖ ≤ rad ∧ Φ t α = 0:=by
    intro t ht
    have ht_rad : |t| ≤ rad:=ht.trans (min_le_left _ _)
    let G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m):=fun α => α - Φ t α
    have hmaps : Set.MapsTo G (Metric.closedBall 0 rad) (Metric.closedBall 0 rad):=by
      intro α hα
      rw [Metric.mem_closedBall, dist_zero_right] at hα ⊢
      have h1 : ‖G α - G 0‖ ≤ (1/2)*‖α‖:=by
        have:=hΦ_diff t 0 α ht_rad (by simp [hrad_pos.le]) hα
        have heq : (Φ t α - Φ t 0)-(α - 0) = -(G α - G 0):=by dsimp only [G]; abel
        rw [heq, norm_neg, sub_zero] at this; exact this
      have h2 : ‖G 0‖ ≤ rad/2:=by
        dsimp only [G]; rw [zero_sub, norm_neg]
        calc ‖Φ t 0‖ ≤ (d-c)*(2/(r/2)*M) * |t|:=hΦ_t0 t ht_rad
          _ ≤ ((d-c)*(2/(r/2)*M)+1)*(rad/(2*((d-c)*(2/(r/2)*M)+1))) :=
              mul_le_mul (by linarith) (ht.trans (min_le_right _ _)) (abs_nonneg _) (by positivity)
          _=rad/2:=by field_simp [(by positivity : (0 : ℝ) < (d-c)*(2/(r/2)*M)+1).ne']
      calc ‖G α‖=‖(G α - G 0)+G 0‖:=by abel_nf
        _ ≤ ‖G α - G 0‖+‖G 0‖:=norm_add_le _ _
        _ ≤ (1/2)*rad+rad/2:=add_le_add (h1.trans (mul_le_mul_of_nonneg_left hα (by norm_num))) h2
        _=rad:=by ring
    have hcontr : ContractingWith (1/2 : NNReal) (hmaps.restrict G _ _):=by
      refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun ⟨α, hα⟩ ⟨α', hα'⟩ => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hα hα'
      have:=hΦ_diff t α α' ht_rad hα hα'
      have heq : (Φ t α' - Φ t α)-(α' - α) = -(G α'-G α):=by dsimp only [G]; abel
      rw [heq, norm_neg] at this
      show dist (G α) (G α') ≤ ((1/2 : NNReal) : ℝ)*dist α α'
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (G α), norm_sub_rev α]
      exact this
    obtain ⟨α, hα, hfix, _, _⟩:=ContractingWith.exists_fixedPoint'
      (Metric.isClosed_closedBall.isComplete) hmaps hcontr (x:=0) (by simp [Metric.mem_closedBall, hrad_pos.le])
      (by rw [edist_dist]; exact ENNReal.ofReal_ne_top)
    refine ⟨α, by rwa [Metric.mem_closedBall, dist_zero_right] at hα, ?_⟩
    exact sub_eq_self.mp hfix
  have hineq : ∀ sgn : ℝ, sgn=1 ∨ sgn = -1 →
      0 ≤ sgn*(L2 v₀-inner ℝ μ Tv₀):=by
    intro sgn hsgn
    have hdir : ∀ t : ℝ, 0 < t → t ≤ δt →
        ∃ α : EuclideanSpace ℝ (Fin m), ‖α‖ ≤ rad ∧ Φ (sgn*t) α = 0:=fun t ht htl =>
      hex_α (sgn*t) (by rwa [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos ht])
    choose αf hαf_bd hαf_zero using fun n : ℕ =>
      hdir (min δt (1/((n : ℝ)+1))) (lt_min hδt_pos (by positivity)) (min_le_left _ _)
    let tn : ℕ → ℝ:=fun n => min δt (1/((n : ℝ)+1))
    have htn_pos : ∀ n, 0 < tn n:=fun n => lt_min hδt_pos (by positivity)
    have htn_lim : Tendsto tn atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
        (fun n => (htn_pos n).le) (fun n => min_le_right _ _)
    set K0 : ℝ:=(d-c)*(2/(r/2)*M)
    have hK0_nn : 0 ≤ K0:=by positivity
    have hα_O : ∀ n, ‖αf n‖ ≤ 2*K0*tn n:=fun n => by
      have ht_rad : |sgn*tn n| ≤ rad:=by
        rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)]
        exact (min_le_left _ _).trans (min_le_left _ _)
      have h1:=hΦ_diff (sgn*tn n) 0 (αf n) ht_rad (by simp [hrad_pos.le]) (hαf_bd n)
      rw [hαf_zero n, zero_sub, sub_zero] at h1
      have h2:=hΦ_t0 (sgn*tn n) ht_rad
      rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)] at h2
      have htri : ‖αf n‖ ≤ ‖-Φ (sgn*tn n) 0 - αf n‖+‖Φ (sgn*tn n) 0‖:=by
        have:=norm_sub_le (-Φ (sgn*tn n) 0 - αf n) (-Φ (sgn*tn n) 0)
        have heq : (-Φ (sgn*tn n) 0 - αf n)-(-Φ (sgn*tn n) 0) = -αf n:=by abel
        rw [heq, norm_neg, norm_neg] at this; exact this
      linarith
    set Ctay : ℝ:=(d-c)*(12/r ^ 2)*(M*(1+2*K0)) ^ 2
    have hα_tay : ∀ n, ‖αf n+(sgn*tn n) • Tv₀‖ ≤ Ctay*(tn n) ^ 2:=fun n => by
      have ht_rad : |sgn*tn n| ≤ rad:=by
        rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)]
        exact (min_le_left _ _).trans (min_le_left _ _)
      let hn_vec : ℝ → EuclideanSpace ℝ (Fin m):=fun s =>
        (sgn*tn n) • v₀.eval s + ∑ i : Fin m, (αf n i) • (w i).eval s
      have hhn_bd : ∀ s ∈ Icc c d, ‖hn_vec s‖ ≤ M*(1+2*K0)*tn n:=fun s hs => by
        have h1 : ‖(sgn*tn n) • v₀.eval s‖ ≤ M*tn n:=by
          rw [norm_smul, Real.norm_eq_abs, abs_mul,
            show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n), mul_comm]
          exact mul_le_mul_of_nonneg_right (hv0_bd s hs) (htn_pos n).le
        have h2 : ‖∑ i : Fin m, (αf n i) • (w i).eval s‖ ≤ M*(2*K0*tn n) :=
          (hsum_w_bd (αf n) s hs).trans (mul_le_mul_of_nonneg_left (hα_O n) hM_pos.le)
        exact (norm_add_le _ _).trans (by linarith)
      have hhn_half : ∀ s ∈ Icc c d, ‖hn_vec s‖ ≤ r/2:=fun s hs => by
        have h1 : ‖(sgn*tn n) • v₀.eval s‖ ≤ rad*M:=by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul ht_rad (hv0_bd s hs) (norm_nonneg _) hrad_pos.le
        have h2 : ‖∑ i : Fin m, (αf n i) • (w i).eval s‖ ≤ rad*M :=
          (hsum_w_bd (αf n) s hs).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hαf_bd n) hM_pos.le)
        have hradM : rad*M ≤ r/4:=by
          calc rad*M ≤ (r/(4*M))*M:=mul_le_mul_of_nonneg_right (min_le_left _ _) hM_pos.le
            _=r/4:=by field_simp [hM_pos.ne']
        exact (norm_add_le _ _).trans (by linarith)
      have hlin_int : ∫ s in c..d, dSign (ψs.eval s) (hn_vec s)=(sgn*tn n) • Tv₀ + αf n:=by
        have hpt_l : ∀ s, dSign (ψs.eval s) (hn_vec s) =
            (sgn*tn n) • dSign (ψs.eval s) (v₀.eval s) + ∑ i : Fin m, (αf n i) • dSign (ψs.eval s) ((w i).eval s):=fun s => by
          have hd_add : ∀ (x y : EuclideanSpace ℝ (Fin m)), dSign (ψs.eval s) (x+y)=dSign (ψs.eval s) x+dSign (ψs.eval s) y:=fun x y => by
            ext j; simp only [dSign, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_add_right]; ring
          have hd_smul : ∀ (a : ℝ) (x : EuclideanSpace ℝ (Fin m)), dSign (ψs.eval s) (a • x)=a • dSign (ψs.eval s) x:=fun a x => by
            ext j; simp only [dSign, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_right]; ring
          have hd_sum : ∀ (F : Finset (Fin m)) (f : Fin m → EuclideanSpace ℝ (Fin m)),
              dSign (ψs.eval s) (∑ i ∈ F, f i) = ∑ i ∈ F, dSign (ψs.eval s) (f i):=fun F f => by
            classical
            induction F using Finset.induction_on with
            | empty => simp [dSign]
            | @insert x F hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hd_add, ih]
          dsimp only [hn_vec]; rw [hd_add, hd_smul, hd_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ => hd_smul _ _
        simp_rw [hpt_l]
        have hsum_i : ∀ i ∈ (Finset.univ : Finset (Fin m)),
            IntervalIntegrable (fun s => αf n i • dSign (ψs.eval s) ((w i).eval s)) volume c d:=fun i _ =>
          ((hds_cont_sum (w i)).const_smul (αf n i)).intervalIntegrable_of_Icc hcd.le
        have hsum_tot : IntervalIntegrable (fun s => ∑ i : Fin m, αf n i • dSign (ψs.eval s) ((w i).eval s)) volume c d:=by
          have h:=IntervalIntegrable.sum Finset.univ hsum_i
          have hfn : (∑ i : Fin m, fun s => αf n i • dSign (ψs.eval s) ((w i).eval s)) =
              fun s => ∑ i : Fin m, αf n i • dSign (ψs.eval s) ((w i).eval s):=by funext s; simp
          rwa [hfn] at h
        have hv0_i : IntervalIntegrable (fun s => (sgn*tn n) • dSign (ψs.eval s) (v₀.eval s)) volume c d :=
          ((hds_cont_sum v₀).const_smul (sgn*tn n)).intervalIntegrable_of_Icc hcd.le
        rw [intervalIntegral.integral_add hv0_i hsum_tot,
          intervalIntegral.integral_smul, intervalIntegral.integral_finset_sum hsum_i]
        congr 1; ext j
        simp_rw [intervalIntegral.integral_smul, hw_int]
        simp [Pi.single_apply]
      have hdiff_eq : -((sgn*tn n) • Tv₀ + αf n) =
          ∫ s in c..d, (H1Per.signVec (ψs.eval s+hn_vec s)-H1Per.signVec (ψs.eval s)-dSign (ψs.eval s) (hn_vec s)):=by
        have h0:=hαf_zero n
        dsimp only [Φ] at h0
        have heq_f : ∀ s, (mkPert (sgn*tn n) (αf n)).eval s = ψs.eval s+hn_vec s:=fun s => by
          rw [hpert_eval]; dsimp only [hn_vec]; abel
        have h0' : ∫ s in c..d, (H1Per.signVec (ψs.eval s+hn_vec s)-H1Per.signVec (ψs.eval s))=0:=by
          change ∫ s in c..d, (H1Per.signVec ((mkPert (sgn*tn n) (αf n)).eval s)-H1Per.signVec (ψs.eval s))=0 at h0
          simpa only [heq_f] using h0
        have hcs1 : ContinuousOn (fun s => H1Per.signVec (ψs.eval s+hn_vec s)-H1Per.signVec (ψs.eval s)) (Icc c d):=fun s hs => by
          have hne1 : ψs.eval s+hn_vec s ≠ 0:=by rw [← heq_f s]; exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb _ _ ht_rad (hαf_bd n) s hs))
          have hhn_c : ContinuousAt hn_vec s :=
            (v₀.eval_continuous.continuousAt.const_smul (sgn*tn n)).add
              (continuous_finset_sum Finset.univ fun i _ => (w i).eval_continuous.const_smul (αf n i)).continuousAt
          exact ((continuousAt_signVec (ψs.eval_continuous.continuousAt.add hhn_c) hne1).sub
            (continuousAt_signVec ψs.eval_continuous.continuousAt (hnz s hs))).continuousWithinAt
        have hcs2 : ContinuousOn (fun s => dSign (ψs.eval s) (hn_vec s)) (Icc c d):=fun s hs => by
          have hhn_c : ContinuousAt hn_vec s :=
            (v₀.eval_continuous.continuousAt.const_smul (sgn*tn n)).add
              (continuous_finset_sum Finset.univ fun i _ => (w i).eval_continuous.const_smul (αf n i)).continuousAt
          exact (continuousAt_dSign ψs.eval_continuous.continuousAt hhn_c (hnz s hs)).continuousWithinAt
        rw [intervalIntegral.integral_sub (hcs1.intervalIntegrable_of_Icc hcd.le) (hcs2.intervalIntegrable_of_Icc hcd.le),
          h0', zero_sub, hlin_int]
      rw [show αf n+(sgn*tn n) • Tv₀=(sgn*tn n) • Tv₀ + αf n by abel, ← norm_neg, hdiff_eq]
      have hbd:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=c) (b:=d)
        (C:=12/r ^ 2*(M*(1+2*K0)*tn n) ^ 2) (fun s hs => by
          rw [uIoc_of_le hcd.le] at hs
          have hsI : s ∈ Icc c d:=⟨hs.1.le, hs.2⟩
          exact (norm_signVec_taylor_le hr_pos (hr_lb s hsI) (hhn_half s hsI)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hhn_bd s hsI) 2) (by positivity)))
      rw [abs_of_pos hdc_pos] at hbd
      calc _ ≤ _:=hbd
        _=Ctay*(tn n) ^ 2:=by dsimp only [Ctay]; ring
    have hα_lim : Tendsto (fun n => (tn n)⁻¹ • αf n) atTop (𝓝 (-(sgn • Tv₀))):=by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hle : ∀ n, ‖(tn n)⁻¹ • αf n-(-(sgn • Tv₀))‖ ≤ Ctay*tn n:=fun n => by
        rw [sub_neg_eq_add, show (tn n)⁻¹ • αf n+sgn • Tv₀=(tn n)⁻¹ • (αf n+(sgn*tn n) • Tv₀) by
          rw [smul_add, smul_smul, show (tn n)⁻¹ * (sgn*tn n)=sgn by field_simp [(htn_pos n).ne']],
          norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (htn_pos n).le)]
        calc (tn n)⁻¹ * ‖αf n+(sgn*tn n) • Tv₀‖
            ≤ (tn n)⁻¹ * (Ctay*(tn n) ^ 2):=mul_le_mul_of_nonneg_left (hα_tay n) (inv_nonneg.mpr (htn_pos n).le)
          _=Ctay*tn n:=by field_simp [(htn_pos n).ne']
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [mul_zero] using htn_lim.const_mul Ctay) (fun _ => norm_nonneg _) hle
    have hge_n : ∀ n, 0 ≤ ((mkPert (sgn*tn n) (αf n)).energy-lam*(mkPert (sgn*tn n) (αf n)).mass)/tn n:=by
      intro n
      let ψn:=mkPert (sgn*tn n) (αf n)
      have hψn_out : ∀ s ∈ Ioo (0 : ℝ) (2*π), s ∉ Ioo c d → ψn.eval s = ψs.eval s:=fun s hs hnot => by
        rw [hpert_eval, hv₀_supp s hs hnot, smul_zero, add_zero]
        have : ∑ i : Fin m, αf n i • (w i).eval s=0 :=
          Finset.sum_eq_zero fun i _ => by rw [hw_supp i s (Ioo_subset_Icc_self hs) hnot, smul_zero]
        rw [this, add_zero]
      have hmass_pos : 0 < ψn.mass:=by
        have ht_rad : |sgn*tn n| ≤ rad:=by
          rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)]
          exact (min_le_left _ _).trans (min_le_left _ _)
        have h1 : ∫ s in c..d, (r/2) ^ 2 ≤ ∫ s in c..d, ‖ψn.eval s‖ ^ 2 :=
          intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const
            ((ψn.eval_continuous.norm.pow 2).intervalIntegrable c d) fun s hs =>
              pow_le_pow_left₀ (by linarith) (hpert_lb _ _ ht_rad (hαf_bd n) s hs) 2
        have h2 : ∫ s in c..d, ‖ψn.eval s‖ ^ 2 ≤ ψn.mass:=by
          dsimp only [H1Per.mass]
          rw [integral_of_le hcd.le, integral_of_le h2pi.le]
          exact setIntegral_mono_set
            (((ψn.eval_continuous.norm.pow 2).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
            (Eventually.of_forall fun _ => sq_nonneg _)
            (Ioc_subset_Ioc hc0 hd2).eventuallyLE
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        exact lt_of_lt_of_le (mul_pos hdc_pos (by positivity)) (h1.trans h2)
      obtain ⟨_, u, hum, hubd, husgn, huint⟩:=hadm
      let un : ℝ → EuclideanSpace ℝ (Fin m):=fun s => if s ∈ Ioo c d then H1Per.signVec (ψn.eval s) else u s
      have hψn_adm : (ψn.smul (√ ψn.mass)⁻¹).Admissible:=by
        refine H1Per.Admissible.smul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hmass_pos)) ?_ ⟨un, ?_, ?_, ?_, ?_⟩
        · rw [H1Per.smul_mass, inv_pow, Real.sq_sqrt hmass_pos.le, inv_mul_cancel₀ hmass_pos.ne']
        · have h1 : AEStronglyMeasurable (fun s => H1Per.signVec (ψn.eval s)) (volume.restrict (Ioo c d)):=by
            have ht_rad : |sgn*tn n| ≤ rad:=by
              rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)]
              exact (min_le_left _ _).trans (min_le_left _ _)
            have hc_s : ContinuousOn (fun s => H1Per.signVec (ψn.eval s)) (Icc c d):=fun s hs =>
              (continuousAt_signVec ψn.eval_continuous.continuousAt
                (norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb _ _ ht_rad (hαf_bd n) s hs)))).continuousWithinAt
            exact (hc_s.aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
          have heq : un=Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s))+Set.indicator (Ioo c d)ᶜ u:=by
            ext s; dsimp only [un, Pi.add_apply]; by_cases hs : s ∈ Ioo c d
            · rw [if_pos hs, Set.indicator_of_mem hs, Set.indicator_of_notMem (by simp [hs]), add_zero]
            · rw [if_neg hs, Set.indicator_of_notMem hs, Set.indicator_of_mem (by simp [hs]), zero_add]
          rw [heq]
          have hsub_u : Ioo c d ⊆ Ioc (0 : ℝ) (2*π):=fun s hs => ⟨lt_of_le_of_lt hc0 hs.1, hs.2.le.trans hd2⟩
          have h1' : AEStronglyMeasurable (Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s)))
              (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
            rw [aestronglyMeasurable_indicator_iff isOpen_Ioo.measurableSet,
              Measure.restrict_restrict isOpen_Ioo.measurableSet, inter_eq_self_of_subset_left hsub_u]
            exact h1
          exact h1'.add (hum.indicator isOpen_Ioo.measurableSet.compl)
        · filter_upwards [hubd] with s hb
          dsimp only [un]; split_ifs
          · exact H1Per.signVec_norm_le_one _
          · exact hb
        · have hIoo : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), s ∈ Ioo (0 : ℝ) (2*π):=by
            rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            exact ae_restrict_mem measurableSet_Ioo
          filter_upwards [husgn, hIoo] with s hs hsm hne
          dsimp only [un]; split_ifs with hin
          · rfl
          · rw [hψn_out s hsm hin] at hne ⊢; exact hs hne
        · have hdiff_0 : ∫ s in (0 : ℝ)..2*π, (un s-u s)=0:=by
            rw [integral_of_le h2pi.le]
            have hsupp : ∫ s in Ioc (0 : ℝ) (2*π), (un s-u s) = ∫ s in Ioo c d, (H1Per.signVec (ψn.eval s)-H1Per.signVec (ψs.eval s)):=by
              have hsub_u : Ioo c d ⊆ Ioc (0 : ℝ) (2*π):=fun s hs => ⟨lt_of_le_of_lt hc0 hs.1, hs.2.le.trans hd2⟩
              have heq_ae : (fun s => un s-u s) =ᵐ[volume.restrict (Ioc (0 : ℝ) (2*π))]
                  Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s)-H1Per.signVec (ψs.eval s)):=by
                filter_upwards [husgn, ae_restrict_mem measurableSet_Ioc] with s hs hsm
                by_cases hin : s ∈ Ioo c d
                · dsimp only [un]; rw [if_pos hin, Set.indicator_of_mem hin, hs (hnz s ⟨hin.1.le, hin.2.le⟩)]
                · dsimp only [un]; rw [if_neg hin, Set.indicator_of_notMem hin, sub_self]
              rw [MeasureTheory.integral_congr_ae heq_ae, MeasureTheory.integral_indicator isOpen_Ioo.measurableSet,
                Measure.restrict_restrict isOpen_Ioo.measurableSet, inter_eq_self_of_subset_left hsub_u]
            rw [hsupp, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le hcd.le]
            exact hαf_zero n
          have h1 : ∫ s in (0 : ℝ)..2*π, un s=(∫ s in (0 : ℝ)..2*π, (un s-u s)) + ∫ s in (0 : ℝ)..2*π, u s:=by
            have hu_int : IntervalIntegrable u volume 0 (2*π) :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
                (MemLp.of_bound hum 1 hubd |>.integrable one_le_two)
            have hun_int : IntervalIntegrable un volume 0 (2*π):=by
              have hun_m : AEStronglyMeasurable un (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
                have ht_rad : |sgn*tn n| ≤ rad:=by
                  rw [abs_mul, show |sgn| = 1 by rcases hsgn with rfl | rfl <;> norm_num, one_mul, abs_of_pos (htn_pos n)]
                  exact (min_le_left _ _).trans (min_le_left _ _)
                have hc_s : ContinuousOn (fun s => H1Per.signVec (ψn.eval s)) (Icc c d):=fun s hs =>
                  (continuousAt_signVec ψn.eval_continuous.continuousAt
                    (norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hpert_lb _ _ ht_rad (hαf_bd n) s hs)))).continuousWithinAt
                have hsub_u : Ioo c d ⊆ Ioc (0 : ℝ) (2*π):=fun s hs => ⟨lt_of_le_of_lt hc0 hs.1, hs.2.le.trans hd2⟩
                have heq : un=Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s))+Set.indicator (Ioo c d)ᶜ u:=by
                  ext s; dsimp only [un, Pi.add_apply]; by_cases hs : s ∈ Ioo c d
                  · rw [if_pos hs, Set.indicator_of_mem hs, Set.indicator_of_notMem (by simp [hs]), add_zero]
                  · rw [if_neg hs, Set.indicator_of_notMem hs, Set.indicator_of_mem (by simp [hs]), zero_add]
                rw [heq]
                have h1' : AEStronglyMeasurable (Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s)))
                    (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
                  rw [aestronglyMeasurable_indicator_iff isOpen_Ioo.measurableSet,
                    Measure.restrict_restrict isOpen_Ioo.measurableSet, inter_eq_self_of_subset_left hsub_u]
                  exact (hc_s.aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
                exact h1'.add (hum.indicator isOpen_Ioo.measurableSet.compl)
              have hun_b : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ‖un s‖ ≤ 1:=by
                filter_upwards [hubd] with s hb; dsimp only [un]; split_ifs <;> [exact H1Per.signVec_norm_le_one _; exact hb]
              exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
                (MemLp.of_bound hun_m 1 hun_b |>.integrable one_le_two)
            rw [← intervalIntegral.integral_add (hun_int.sub hu_int) hu_int]
            exact integral_congr fun s _ => by abel
          rw [h1, hdiff_0, huint, add_zero]
      have hmin_n:=hmin _ hψn_adm
      rw [H1Per.smul_energy, inv_pow, Real.sq_sqrt hmass_pos.le] at hmin_n
      have:=(le_inv_mul_iff₀ hmass_pos).mp hmin_n
      exact div_nonneg (by linarith) (htn_pos n).le
    let βn : ℕ → EuclideanSpace ℝ (Fin m):=fun n => (tn n)⁻¹ • αf n
    have hβ_bd : ∀ n, ‖βn n‖ ≤ 2*K0:=fun n => by
      dsimp only [βn]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (htn_pos n).le)]
      calc (tn n)⁻¹ * ‖αf n‖ ≤ (tn n)⁻¹ * (2*K0*tn n):=mul_le_mul_of_nonneg_left (hα_O n) (inv_nonneg.mpr (htn_pos n).le)
        _=2*K0:=by field_simp [(htn_pos n).ne']
    have hbilin : ∀ (a b : ℝ → EuclideanSpace ℝ (Fin m)),
        MemLp a 2 (volume.restrict (Ioc 0 (2*π))) →
        MemLp b 2 (volume.restrict (Ioc 0 (2*π))) →
        ∀ t : ℝ, (∫ s in (0 : ℝ)..2*π, ‖a s+t • b s‖ ^ 2)-(∫ s in (0 : ℝ)..2*π, ‖a s‖ ^ 2) =
          2*t*(∫ s in (0 : ℝ)..2*π, inner ℝ (a s) (b s))+t ^ 2*(∫ s in (0 : ℝ)..2*π, ‖b s‖ ^ 2):=by
      intro a b ha hb t
      have hi1 : IntervalIntegrable (fun s => ‖a s‖ ^ 2) volume 0 (2*π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (ha.integrable_norm_pow two_ne_zero)
      have hi2 : IntervalIntegrable (fun s => 2*t*inner ℝ (a s) (b s)) volume 0 (2*π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((memLp_inner_int ha hb).const_mul (2*t))
      have hi3 : IntervalIntegrable (fun s => t ^ 2*‖b s‖ ^ 2) volume 0 (2*π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((hb.integrable_norm_pow two_ne_zero).const_mul (t ^ 2))
      have heq : ∫ s in (0 : ℝ)..2*π, ‖a s+t • b s‖ ^ 2 =
          (∫ s in (0 : ℝ)..2*π, ‖a s‖ ^ 2) +
          2*t*(∫ s in (0 : ℝ)..2*π, inner ℝ (a s) (b s)) +
          t ^ 2*(∫ s in (0 : ℝ)..2*π, ‖b s‖ ^ 2):=by
        have hstep_c : ∀ s, ‖a s+t • b s‖ ^ 2=(‖a s‖ ^ 2+2*t*inner ℝ (a s) (b s))+t ^ 2*‖b s‖ ^ 2:=fun s => by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]; ring
        have hi12 : IntervalIntegrable (fun s => ‖a s‖ ^ 2+2*t*inner ℝ (a s) (b s)) volume 0 (2*π):=hi1.add hi2
        rw [integral_congr (fun s _ => hstep_c s),
          intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      linarith
    have hlim_val : Tendsto (fun n =>
        ((mkPert (sgn*tn n) (αf n)).energy-lam*(mkPert (sgn*tn n) (αf n)).mass)/tn n)
        atTop (𝓝 (2*sgn*(L2 v₀-inner ℝ μ Tv₀))):=by
      have hterm_eq : ∀ n,
          ((mkPert (sgn*tn n) (αf n)).energy-lam*(mkPert (sgn*tn n) (αf n)).mass)/tn n =
          2*(sgn*L2 v₀ + ∑ i : Fin m, βn n i*L2 (w i)) +
          tn n*((∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2) -
            lam*(∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2)):=by
        intro n
        let dg : ℝ → EuclideanSpace ℝ (Fin m):=fun s => sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s
        let dv : ℝ → EuclideanSpace ℝ (Fin m):=fun s => sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s
        have hdg_mem : MemLp dg 2 (volume.restrict (Ioc 0 (2*π))) :=
          (v₀.hg_mem.const_smul sgn).add (memLp_finset_sum Finset.univ fun i _ => (w i).hg_mem.const_smul (βn n i))
        have hdv_cont : Continuous dv :=
          (v₀.eval_continuous.const_smul sgn).add (continuous_finset_sum Finset.univ fun i _ =>
            (w i).eval_continuous.const_smul (βn n i))
        have hdv_mem : MemLp dv 2 (volume.restrict (Ioc 0 (2*π))):=by
          obtain ⟨C, hC⟩:=isCompact_Icc.exists_bound_of_continuousOn hdv_cont.continuousOn
          exact MemLp.of_bound hdv_cont.aestronglyMeasurable C
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hC s (Ioc_subset_Icc_self hs))
        have hψ_mem : MemLp ψs.eval 2 (volume.restrict (Ioc 0 (2*π))):=by
          obtain ⟨C, hC⟩:=isCompact_Icc.exists_bound_of_continuousOn ψs.eval_continuous.continuousOn
          exact MemLp.of_bound ψs.eval_continuous.aestronglyMeasurable C
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => hC s (Ioc_subset_Icc_self hs))
        have hg_eq : ∀ s, (mkPert (sgn*tn n) (αf n)).g s = ψs.g s+tn n • dg s:=fun s => by
          change ψs.g s+(sgn*tn n) • v₀.g s + ∑ i, αf n i • (w i).g s=_
          simp only [dg, βn, smul_add, Finset.smul_sum, smul_smul, PiLp.smul_apply, smul_eq_mul]
          have h1 : tn n*sgn=sgn*tn n:=mul_comm _ _
          have h2 : ∀ i, tn n*((tn n)⁻¹ * αf n i) = αf n i:=fun i => by field_simp [(htn_pos n).ne']
          simp_rw [h1, h2]; abel
        have hv_eq : ∀ s, (mkPert (sgn*tn n) (αf n)).eval s = ψs.eval s+tn n • dv s:=fun s => by
          rw [hpert_eval]
          simp only [dv, βn, smul_add, Finset.smul_sum, smul_smul, PiLp.smul_apply, smul_eq_mul]
          have h1 : tn n*sgn=sgn*tn n:=mul_comm _ _
          have h2 : ∀ i, tn n*((tn n)⁻¹ * αf n i) = αf n i:=fun i => by field_simp [(htn_pos n).ne']
          simp_rw [h1, h2]; abel
        have hE:=hbilin ψs.g dg ψs.hg_mem hdg_mem (tn n)
        have hM:=hbilin ψs.eval dv hψ_mem hdv_mem (tn n)
        have hE_eq : (mkPert (sgn*tn n) (αf n)).energy = ∫ s in (0 : ℝ)..2*π, ‖ψs.g s+tn n • dg s‖ ^ 2 :=
          integral_congr fun s _ => by rw [hg_eq s]
        have hM_eq : (mkPert (sgn*tn n) (αf n)).mass = ∫ s in (0 : ℝ)..2*π, ‖ψs.eval s+tn n • dv s‖ ^ 2 :=
          integral_congr fun s _ => by rw [hv_eq s]
        have hcross_g : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (dg s) =
            sgn*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v₀.g s)) +
            ∑ i : Fin m, βn n i*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) ((w i).g s)):=by
          simp_rw [dg, inner_add_right, real_inner_smul_right, inner_sum, real_inner_smul_right]
          have hig_sum : ∀ i ∈ (Finset.univ : Finset (Fin m)),
              IntervalIntegrable (fun s => βn n i*inner ℝ (ψs.g s) ((w i).g s)) volume 0 (2*π):=fun i _ =>
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((memLp_inner_int ψs.hg_mem (w i).hg_mem).const_mul (βn n i))
          have hig_tot : IntervalIntegrable (fun s => ∑ i : Fin m, βn n i*inner ℝ (ψs.g s) ((w i).g s)) volume 0 (2*π) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
              (integrable_finset_sum Finset.univ fun i _ => (memLp_inner_int ψs.hg_mem (w i).hg_mem).const_mul (βn n i))
          have hig_v0 : IntervalIntegrable (fun s => sgn*inner ℝ (ψs.g s) (v₀.g s)) volume 0 (2*π) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((memLp_inner_int ψs.hg_mem v₀.hg_mem).const_mul sgn)
          rw [intervalIntegral.integral_add hig_v0 hig_tot,
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finset_sum hig_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
        have hcross_v : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (dv s) =
            sgn*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v₀.eval s)) +
            ∑ i : Fin m, βn n i*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) ((w i).eval s)):=by
          simp_rw [dv, inner_add_right, real_inner_smul_right, inner_sum, real_inner_smul_right]
          have hiv_sum : ∀ i ∈ (Finset.univ : Finset (Fin m)),
              IntervalIntegrable (fun s => βn n i*inner ℝ (ψs.eval s) ((w i).eval s)) volume 0 (2*π):=fun i _ =>
            (Continuous.mul continuous_const (ψs.eval_continuous.inner (w i).eval_continuous)).intervalIntegrable (μ:=volume) 0 (2*π)
          have hiv_tot : IntervalIntegrable (fun s => ∑ i : Fin m, βn n i*inner ℝ (ψs.eval s) ((w i).eval s)) volume 0 (2*π) :=
            (continuous_finset_sum Finset.univ fun i _ => Continuous.mul continuous_const (ψs.eval_continuous.inner (w i).eval_continuous)).intervalIntegrable (μ:=volume) 0 (2*π)
          have hiv_v0 : IntervalIntegrable (fun s => sgn*inner ℝ (ψs.eval s) (v₀.eval s)) volume 0 (2*π) :=
            (Continuous.mul continuous_const (ψs.eval_continuous.inner v₀.eval_continuous)).intervalIntegrable (μ:=volume) 0 (2*π)
          rw [intervalIntegral.integral_add hiv_v0 hiv_tot,
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finset_sum hiv_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
        have hlam0 : ψs.energy-lam * ψs.mass=0:=by rw [hadm.1, mul_one]; dsimp only [lam]; ring
        have hlin_comb : (∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (dg s)) -
            lam*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (dv s)) =
            sgn*L2 v₀ + ∑ i : Fin m, βn n i*L2 (w i):=by
          rw [hcross_g, hcross_v]; dsimp only [L2]
          rw [mul_add, Finset.mul_sum]
          have : (∑ i : Fin m, βn n i * ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) ((w i).g s)) -
              ∑ i : Fin m, lam*(βn n i * ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) ((w i).eval s)) =
              ∑ i : Fin m, βn n i*((∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) ((w i).g s)) -
                lam * ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) ((w i).eval s)):=by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
          linarith
        have hnum : (mkPert (sgn*tn n) (αf n)).energy-lam*(mkPert (sgn*tn n) (αf n)).mass =
            tn n*(2*(sgn*L2 v₀ + ∑ i : Fin m, βn n i*L2 (w i)) +
              tn n*((∫ s in (0 : ℝ)..2*π, ‖dg s‖ ^ 2) -
                lam*(∫ s in (0 : ℝ)..2*π, ‖dv s‖ ^ 2))):=by
          rw [hE_eq, hM_eq]
          dsimp only [H1Per.energy, H1Per.mass] at hlam0
          have hsub_em : ((∫ s in (0 : ℝ)..2*π, ‖ψs.g s+tn n • dg s‖ ^ 2) -
              lam*(∫ s in (0 : ℝ)..2*π, ‖ψs.eval s+tn n • dv s‖ ^ 2)) =
              2*tn n*((∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (dg s)) -
                lam*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (dv s))) +
              (tn n) ^ 2*((∫ s in (0 : ℝ)..2*π, ‖dg s‖ ^ 2) -
                lam*(∫ s in (0 : ℝ)..2*π, ‖dv s‖ ^ 2)):=by
            have:=congrArg₂ (· - lam * ·) hE hM
            linarith only [this, hlam0]
          rw [hsub_em, hlin_comb]; ring
        rw [hnum, mul_div_cancel_left₀ _ (htn_pos n).ne']
      simp_rw [hterm_eq]
      have hquad_bd : ∃ Q : ℝ, ∀ n, |(∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2) -
          lam*(∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2)| ≤ Q:=by
        have hvec_sq : ∀ (x : EuclideanSpace ℝ (Fin m)) (y : Fin m → EuclideanSpace ℝ (Fin m)) (β : EuclideanSpace ℝ (Fin m)),
            ‖β‖ ≤ 2*K0 → ‖sgn • x + ∑ i : Fin m, β i • y i‖ ^ 2 ≤
              ((m : ℝ)+1)*(‖x‖ ^ 2+(2*K0) ^ 2 * ∑ i : Fin m, ‖y i‖ ^ 2):=fun x y β hβ => by
          have hsgn1 : |sgn| = 1:=by rcases hsgn with rfl | rfl <;> norm_num
          have h1 : ‖sgn • x + ∑ i : Fin m, β i • y i‖ ≤ ‖x‖ + ∑ i : Fin m, (2*K0)*‖y i‖:=by
            calc _ ≤ ‖sgn • x‖ + ∑ i : Fin m, ‖β i • y i‖ :=
                  (norm_add_le _ _).trans (by linarith only [norm_sum_le Finset.univ (fun i => β i • y i)])
              _ ≤ ‖x‖ + ∑ i : Fin m, (2*K0)*‖y i‖:=by
                  refine add_le_add (by rw [norm_smul, Real.norm_eq_abs, hsgn1, one_mul]) (Finset.sum_le_sum fun i _ => ?_)
                  rw [norm_smul, Real.norm_eq_abs]
                  have hbi : |β i| ≤ 2*K0 :=
                    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le β i : |β i| ≤ ‖β‖).trans hβ
                  exact mul_le_mul_of_nonneg_right hbi (norm_nonneg _)
          have hcs:=sq_sum_le_card_mul_sum_sq (s:=(Finset.univ : Finset (Option (Fin m))))
            (f:=fun o => match o with | none => ‖x‖ | some i => (2*K0)*‖y i‖)
          have hcard : (Finset.univ : Finset (Option (Fin m))).card=m+1:=by rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
          rw [hcard, Fintype.sum_option, Fintype.sum_option] at hcs
          refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (hcs.trans_eq ?_)
          simp only [Nat.cast_add, Nat.cast_one, mul_pow, ← Finset.mul_sum]
        set Qg : ℝ:=((m : ℝ)+1)*(v₀.energy+(2*K0) ^ 2 * ∑ i : Fin m, (w i).energy)
        set Qv : ℝ:=((m : ℝ)+1)*(v₀.mass+(2*K0) ^ 2 * ∑ i : Fin m, (w i).mass)
        have hlam_nn : 0 ≤ lam:=intervalIntegral.integral_nonneg h2pi.le fun _ _ => sq_nonneg _
        refine ⟨Qg+lam*Qv, fun n => ?_⟩
        have hQg : ∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2 ≤ Qg:=by
          have hlhs_lp : MemLp (fun s => sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s) 2 (volume.restrict (Ioc 0 (2*π))) :=
            (v₀.hg_mem.const_smul sgn).add (memLp_finset_sum Finset.univ fun i _ => (w i).hg_mem.const_smul (βn n i))
          have hi_l : IntervalIntegrable (fun s => ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2) volume 0 (2*π) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (hlhs_lp.integrable_norm_pow two_ne_zero)
          have hi_v0 : IntervalIntegrable (fun s => ‖v₀.g s‖ ^ 2) volume 0 (2*π) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (v₀.hg_mem.integrable_norm_pow two_ne_zero)
          have hi_wi : ∀ i ∈ (Finset.univ : Finset (Fin m)),
              IntervalIntegrable (fun s => ‖(w i).g s‖ ^ 2) volume 0 (2*π):=fun i _ =>
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((w i).hg_mem.integrable_norm_pow two_ne_zero)
          have hi_wsum : IntervalIntegrable (fun s => (2*K0) ^ 2 * ∑ i : Fin m, ‖(w i).g s‖ ^ 2) volume 0 (2*π) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
              ((integrable_finset_sum Finset.univ fun i _ => (w i).hg_mem.integrable_norm_pow two_ne_zero).const_mul ((2*K0) ^ 2))
          have hi_r : IntervalIntegrable (fun s => ((m : ℝ)+1)*(‖v₀.g s‖ ^ 2+(2*K0) ^ 2 * ∑ i : Fin m, ‖(w i).g s‖ ^ 2)) volume 0 (2*π) :=
            (hi_v0.add hi_wsum).const_mul ((m : ℝ)+1)
          refine (intervalIntegral.integral_mono_on h2pi.le hi_l hi_r
            fun s _ => hvec_sq (v₀.g s) (fun i => (w i).g s) (βn n) (hβ_bd n)).trans_eq ?_
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi_v0 hi_wsum,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum hi_wi]
          rfl
        have hQv : ∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2 ≤ Qv:=by
          have hc_l : Continuous (fun s => ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2) :=
            ((v₀.eval_continuous.const_smul sgn).add (continuous_finset_sum Finset.univ fun i _ =>
              (w i).eval_continuous.const_smul (βn n i))).norm.pow 2
          have hc_v0 : Continuous (fun s => ‖v₀.eval s‖ ^ 2):=v₀.eval_continuous.norm.pow 2
          have hc_wi : ∀ i : Fin m, Continuous (fun s => ‖(w i).eval s‖ ^ 2):=fun i => (w i).eval_continuous.norm.pow 2
          have hc_wsum : Continuous (fun s => (2*K0) ^ 2 * ∑ i : Fin m, ‖(w i).eval s‖ ^ 2) :=
            continuous_const.mul (continuous_finset_sum Finset.univ fun i _ => hc_wi i)
          have hc_r : Continuous (fun s => ((m : ℝ)+1)*(‖v₀.eval s‖ ^ 2+(2*K0) ^ 2 * ∑ i : Fin m, ‖(w i).eval s‖ ^ 2)) :=
            continuous_const.mul (hc_v0.add hc_wsum)
          refine (intervalIntegral.integral_mono_on h2pi.le
            (hc_l.intervalIntegrable (μ:=volume) 0 (2*π))
            (hc_r.intervalIntegrable (μ:=volume) 0 (2*π))
            fun s _ => hvec_sq (v₀.eval s) (fun i => (w i).eval s) (βn n) (hβ_bd n)).trans_eq ?_
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add (hc_v0.intervalIntegrable (μ:=volume) 0 (2*π))
              (hc_wsum.intervalIntegrable (μ:=volume) 0 (2*π)),
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finset_sum fun i _ => (hc_wi i).intervalIntegrable (μ:=volume) 0 (2*π)]
          rfl
        have hg_nn : 0 ≤ ∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2 :=
          intervalIntegral.integral_nonneg h2pi.le fun _ _ => sq_nonneg _
        have hv_nn : 0 ≤ ∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2 :=
          intervalIntegral.integral_nonneg h2pi.le fun _ _ => sq_nonneg _
        rw [abs_le]; constructor <;> nlinarith [hQg, hQv]
      obtain ⟨Q, hQ⟩:=hquad_bd
      have hterm2 : Tendsto (fun n => tn n*((∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.g s + ∑ i : Fin m, βn n i • (w i).g s‖ ^ 2) -
          lam*(∫ s in (0 : ℝ)..2*π, ‖sgn • v₀.eval s + ∑ i : Fin m, βn n i • (w i).eval s‖ ^ 2))) atTop (𝓝 0):=by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa [mul_zero] using htn_lim.mul_const Q) (fun _ => norm_nonneg _) fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (htn_pos n)]
        exact mul_le_mul_of_nonneg_left (hQ n) (htn_pos n).le
      have hterm1 : Tendsto (fun n => 2*(sgn*L2 v₀ + ∑ i : Fin m, βn n i*L2 (w i)))
          atTop (𝓝 (2*sgn*(L2 v₀-inner ℝ μ Tv₀))):=by
        have hβi : ∀ i : Fin m, Tendsto (fun n => βn n i) atTop (𝓝 (-(sgn*Tv₀ i))):=fun i => by
          simpa [Function.comp_def, βn] using (EuclideanSpace.proj i).continuous.continuousAt.tendsto.comp hα_lim
        have hsum_lim:=tendsto_finset_sum Finset.univ fun i _ => (hβi i).mul_const (L2 (w i))
        have hμ_eq : inner ℝ μ Tv₀ = ∑ i : Fin m, L2 (w i)*Tv₀ i:=by
          dsimp only [μ]; simp [sum_inner, real_inner_smul_left, EuclideanSpace.inner_single_left]
        convert (tendsto_const_nhds.add hsum_lim).const_mul 2 using 1
        rw [hμ_eq]
        have : ∑ i : Fin m, -(sgn*Tv₀ i)*L2 (w i) = -sgn * ∑ i : Fin m, L2 (w i)*Tv₀ i:=by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [this]; ring
      simpa [add_zero] using hterm1.add hterm2
    linarith only [ge_of_tendsto hlim_val (Eventually.of_forall hge_n)]
  have h1:=hineq 1 (Or.inl rfl)
  have h2:=hineq (-1) (Or.inr rfl)
  linarith
end MultiplierRegularity
section ELComplete
lemma harmonic_vec_eq {m : ℕ} {a b lam : ℝ} (hlam : 0 < lam)
    {ψ ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd1 : ∀ s ∈ Ioo a b, HasDerivAt ψ (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo a b, HasDerivAt ψ' (-(lam • ψ s)) s)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b) :
    let ω:=√ lam
    ∀ s ∈ Ioo a b,
      ψ s=Real.cos (ω * (s-s₀)) • ψ s₀+(Real.sin (ω * (s-s₀)) / ω) • ψ' s₀:=by
  intro ω s hs
  have hω_pos : 0 < ω:=Real.sqrt_pos.mpr hlam
  have hω_sq : ω ^ 2=lam:=Real.sq_sqrt hlam.le
  let φ : ℝ → EuclideanSpace ℝ (Fin m):=fun t =>
    Real.cos (ω * (t-s₀)) • ψ s₀+(Real.sin (ω * (t-s₀)) / ω) • ψ' s₀
  let φ' : ℝ → EuclideanSpace ℝ (Fin m):=fun t =>
    (-(ω * Real.sin (ω * (t-s₀)))) • ψ s₀+Real.cos (ω * (t-s₀)) • ψ' s₀
  have hφ1 : ∀ t, HasDerivAt φ (φ' t) t:=fun t => by
    have hl : HasDerivAt (fun x : ℝ => ω * (x-s₀)) ω t:=by
      simpa [mul_one] using ((hasDerivAt_id t).sub_const s₀).const_mul ω
    have hc : HasDerivAt (fun x => Real.cos (ω * (x-s₀)) • ψ s₀) ((-(ω * Real.sin (ω * (t-s₀)))) • ψ s₀) t:=by
      refine (((Real.hasDerivAt_cos (ω * (t-s₀))).comp t hl).smul_const (ψ s₀)).congr_deriv ?_
      congr 1; ring
    have hsn : HasDerivAt (fun x => (Real.sin (ω * (x-s₀)) / ω) • ψ' s₀) (Real.cos (ω * (t-s₀)) • ψ' s₀) t:=by
      refine ((((Real.hasDerivAt_sin (ω * (t-s₀))).comp t hl).div_const ω).smul_const (ψ' s₀)).congr_deriv ?_
      congr 1; field_simp [hω_pos.ne']
    exact hc.add hsn
  have hφ2 : ∀ t, HasDerivAt φ' (-(lam • φ t)) t:=fun t => by
    have hl : HasDerivAt (fun x : ℝ => ω * (x-s₀)) ω t:=by
      simpa [mul_one] using ((hasDerivAt_id t).sub_const s₀).const_mul ω
    have h1 : HasDerivAt (fun x => (-(ω * Real.sin (ω * (x-s₀)))) • ψ s₀)
        ((-ω * (Real.cos (ω * (t-s₀)) * ω)) • ψ s₀) t :=
      ((((Real.hasDerivAt_sin (ω * (t-s₀))).comp t hl).const_mul (-ω)).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by dsimp only [Function.comp_def]; ring)).smul_const (ψ s₀)
    have h2 : HasDerivAt (fun x => Real.cos (ω * (x-s₀)) • ψ' s₀)
        ((-Real.sin (ω * (t-s₀)) * ω) • ψ' s₀) t:=by
      have hcos : HasDerivAt (fun x : ℝ => Real.cos (ω * (x-s₀))) (-Real.sin (ω * (t-s₀)) * ω) t :=
        ((Real.hasDerivAt_cos (ω * (t-s₀))).comp t hl).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
      exact hcos.smul_const (ψ' s₀)
    refine (h1.add h2).congr_deriv ?_
    ext i
    simp only [φ, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← hω_sq]; field_simp [hω_pos.ne']; ring
  let δ : ℝ → EuclideanSpace ℝ (Fin m):=fun t => ψ t - φ t
  let δ' : ℝ → EuclideanSpace ℝ (Fin m):=fun t => ψ' t - φ' t
  let E : ℝ → ℝ:=fun t => ‖δ' t‖ ^ 2+lam*‖δ t‖ ^ 2
  have hEd : ∀ t ∈ Ioo a b, HasDerivAt E 0 t:=fun t ht => by
    have hδ1 : HasDerivAt δ (δ' t) t:=(hd1 t ht).sub (hφ1 t)
    have hδ2 : HasDerivAt δ' (-(lam • δ t)) t :=
      ((hd2 t ht).sub (hφ2 t)).congr_deriv (by dsimp only [δ]; rw [smul_sub]; abel)
    have h1 : HasDerivAt (fun x => ‖δ' x‖ ^ 2) (2*inner ℝ (δ' t) (-(lam • δ t))) t:=by
      have heq : (fun x => ‖δ' x‖ ^ 2)=fun x => inner ℝ (δ' x) (δ' x):=by ext x; exact (real_inner_self_eq_norm_sq _).symm
      rw [heq]; exact (hδ2.inner ℝ hδ2).congr_deriv (by rw [real_inner_comm (-(lam • δ t))]; ring)
    have h2 : HasDerivAt (fun x => lam*‖δ x‖ ^ 2) (2*lam*inner ℝ (δ t) (δ' t)) t:=by
      have heq : (fun x => lam*‖δ x‖ ^ 2)=fun x => lam*inner ℝ (δ x) (δ x):=by ext x; rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact ((hδ1.inner ℝ hδ1).const_mul lam).congr_deriv (by rw [real_inner_comm (δ' t)]; ring)
    exact (h1.add h2).congr_deriv (by rw [inner_neg_right, real_inner_smul_right, real_inner_comm (δ' t)]; ring)
  have hEs:=isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hEd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hEd t ht).deriv) hs hs₀
  have hE0 : E s₀=0:=by simp [E, δ, δ', φ, φ']
  rw [hE0] at hEs
  have hδ_0 : ‖δ s‖ ^ 2=0:=by nlinarith [sq_nonneg ‖δ' s‖, sq_nonneg ‖δ s‖, hlam, hEs]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hδ_0))
lemma el_zero_force_dirichlet {m : ℕ} {ℓ lam : ℝ}
    (hℓ_gt : π < ℓ) (hℓ_le : ℓ ≤ 2*π)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    {ψ ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hcont : ContinuousOn ψ (Icc 0 ℓ))
    (h0 : ψ 0=0) (hψℓ : ψ ℓ = 0)
    (hd1 : ∀ s ∈ Ioo 0 ℓ, HasDerivAt ψ (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo 0 ℓ, HasDerivAt ψ' (-(lam • ψ s)) s)
    (hnz : ∀ s ∈ Ioo 0 ℓ, ψ s ≠ 0)
    (hw_bd : ‖∫ s in (0 : ℝ)..ℓ, H1Per.signVec (ψ s)‖ ≤ 2*π - ℓ) : False:=by
  have hℓ_pos : 0 < ℓ:=lt_trans Real.pi_pos hℓ_gt
  set ω:=√ lam
  have hω_pos : 0 < ω:=Real.sqrt_pos.mpr hlam_pos
  have hω_lt : ω < 1:=by have:=Real.sqrt_lt_sqrt hlam_pos.le hlam_lt; simpa using this
  have hsol:=harmonic_vec_eq hlam_pos hd1 hd2 (s₀:=ℓ / 2) ⟨by linarith, by linarith⟩
  let φ : ℝ → EuclideanSpace ℝ (Fin m):=fun s =>
    Real.cos (ω * (s - ℓ / 2)) • ψ (ℓ / 2)+(Real.sin (ω * (s - ℓ / 2)) / ω) • ψ' (ℓ / 2)
  have hφ_cont : Continuous φ:=by fun_prop
  have hφ_eq : ∀ s ∈ Icc 0 ℓ, ψ s = φ s:=fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h1
    · have hlim_l : Tendsto ψ (𝓝[Ioo 0 ℓ] 0) (𝓝 (ψ 0)):=(hcont 0 ⟨le_rfl, hℓ_pos.le⟩).mono Ioo_subset_Icc_self
      have hlim_r : Tendsto φ (𝓝[Ioo 0 ℓ] 0) (𝓝 (φ 0)):=hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ψ =ᶠ[𝓝[Ioo 0 ℓ] 0] φ:=eventually_of_mem self_mem_nhdsWithin hsol
      haveI : (𝓝[Ioo 0 ℓ] (0 : ℝ)).NeBot:=left_nhdsWithin_Ioo_neBot hℓ_pos
      exact tendsto_nhds_unique hlim_l (hlim_r.congr' hev.symm)
    rcases hs.2.eq_or_lt with h_eq | h2
    · rw [h_eq]
      have hlim_l : Tendsto ψ (𝓝[Ioo 0 ℓ] ℓ) (𝓝 (ψ ℓ)):=(hcont ℓ ⟨hℓ_pos.le, le_rfl⟩).mono Ioo_subset_Icc_self
      have hlim_r : Tendsto φ (𝓝[Ioo 0 ℓ] ℓ) (𝓝 (φ ℓ)):=hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ψ =ᶠ[𝓝[Ioo 0 ℓ] ℓ] φ:=eventually_of_mem self_mem_nhdsWithin hsol
      haveI : (𝓝[Ioo 0 ℓ] ℓ).NeBot:=right_nhdsWithin_Ioo_neBot hℓ_pos
      exact tendsto_nhds_unique hlim_l (hlim_r.congr' hev.symm)
    · exact hsol s ⟨h1, h2⟩
  have hφ0 : φ 0=0:=by rw [← hφ_eq 0 ⟨le_rfl, hℓ_pos.le⟩, h0]
  have hφℓ : φ ℓ = 0:=by rw [← hφ_eq ℓ ⟨hℓ_pos.le, le_rfl⟩, hψℓ]
  set α:=ω * (ℓ / 2)
  have hα_pos : 0 < α:=mul_pos hω_pos (by linarith)
  have hα_lt : α < π:=by
    have : ω * ℓ < 2*π:=by nlinarith [Real.pi_pos, hω_lt, hℓ_le]
    dsimp only [α]; linarith
  have hsum : (2*Real.cos α) • ψ (ℓ / 2)=0:=by
    have:=congrArg₂ (· + ·) hφ0 hφℓ
    dsimp only [φ] at this
    rw [show ω * (0 - ℓ / 2) = -α by dsimp only [α]; ring,
        show ω * (ℓ - ℓ / 2) = α by dsimp only [α]; ring,
        Real.cos_neg, Real.sin_neg] at this
    rw [show (2*Real.cos α) • ψ (ℓ / 2) =
      (Real.cos α • ψ (ℓ / 2)+(-(Real.sin α) / ω) • ψ' (ℓ / 2)) +
      (Real.cos α • ψ (ℓ / 2)+(Real.sin α / ω) • ψ' (ℓ / 2)) by
      rw [neg_div, neg_smul, two_mul, add_smul]; abel, this, add_zero]
  have hdiff : (2*Real.sin α / ω) • ψ' (ℓ / 2)=0:=by
    have:=congrArg₂ (· - ·) hφℓ hφ0
    dsimp only [φ] at this
    rw [show ω * (0 - ℓ / 2) = -α by dsimp only [α]; ring,
        show ω * (ℓ - ℓ / 2) = α by dsimp only [α]; ring,
        Real.cos_neg, Real.sin_neg] at this
    rw [show (2*Real.sin α / ω) • ψ' (ℓ / 2) =
      (Real.cos α • ψ (ℓ / 2)+(Real.sin α / ω) • ψ' (ℓ / 2)) -
      (Real.cos α • ψ (ℓ / 2)+(-(Real.sin α) / ω) • ψ' (ℓ / 2)) by
      rw [neg_div, neg_smul, show 2*Real.sin α / ω = Real.sin α / ω + Real.sin α / ω by ring, add_smul]; abel,
      this, sub_zero]
  have hsin_pos : 0 < Real.sin α:=Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  have hψ'_0 : ψ' (ℓ / 2)=0:=(smul_eq_zero.mp hdiff).resolve_left (by positivity)
  have hψ_ne : ψ (ℓ / 2) ≠ 0:=hnz (ℓ / 2) ⟨by linarith, by linarith⟩
  have hcos_0 : Real.cos α = 0:=by
    have:=(smul_eq_zero.mp hsum).resolve_right hψ_ne; linarith
  have hα_eq : α = π/2:=by
    rcases Real.cos_eq_zero_iff.mp hcos_0 with ⟨k, hk⟩
    have hk0 : k=0:=by
      have : -1 < (k : ℝ):=by nlinarith [Real.pi_pos, hk]
      have : (k : ℝ) < 1:=by nlinarith [Real.pi_pos, hk]
      have : -1 < k:=by exact_mod_cast (by assumption : (-1 : ℝ) < k)
      have : k < 1:=by exact_mod_cast (by assumption : (k : ℝ) < 1)
      omega
    subst hk0; simpa using hk
  have hval : ∫ s in (0 : ℝ)..ℓ, H1Per.signVec (ψ s) = ℓ • H1Per.signVec (ψ (ℓ / 2)):=by
    rw [integral_of_le hℓ_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have : ∫ s in Ioo 0 ℓ, H1Per.signVec (ψ s) = ∫ _ in Ioo 0 ℓ, H1Per.signVec (ψ (ℓ / 2)):=by
      refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => ?_
      rw [hsol s hs, hψ'_0, smul_zero, add_zero]
      have harg_lo : -(π/2) < ω * (s - ℓ / 2):=by
        have : -(ℓ / 2) < s - ℓ / 2:=by linarith [hs.1]
        have:=mul_lt_mul_of_pos_left this hω_pos
        linarith [show ω * (-(ℓ / 2)) = -α by dsimp only [α]; ring, hα_eq]
      have harg_hi : ω * (s - ℓ / 2) < π/2:=by
        have : s - ℓ / 2 < ℓ / 2:=by linarith [hs.2]
        have:=mul_lt_mul_of_pos_left this hω_pos
        linarith [show ω * (ℓ / 2) = α by rfl, hα_eq]
      exact H1Per.signVec_smul_pos (Real.cos_pos_of_mem_Ioo ⟨harg_lo, harg_hi⟩) _
    rw [this, setIntegral_const, Real.volume_real_Ioo_of_le hℓ_pos.le, sub_zero]
  rw [hval, norm_smul, Real.norm_of_nonneg hℓ_pos.le, H1Per.signVec_of_ne_zero hψ_ne,
    norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hψ_ne), mul_one] at hw_bd
  linarith
lemma el_regularity_Ioo {m : ℕ} {a b lam : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb2 : b ≤ 2*π)
    {ψs : H1Per m} {μ : EuclideanSpace ℝ (Fin m)}
    (hnz : ∀ s ∈ Ioo a b, ψs.eval s ≠ 0)
    (hvar_supp : ∀ (c d : ℝ) (v : H1Per m), a < c → c < d → d < b →
      (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) →
      (∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s)) -
        lam*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s)) =
      inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s))) :
    ∃ ψ' : ℝ → EuclideanSpace ℝ (Fin m),
      (∀ s ∈ Ioo a b, HasDerivAt ψs.eval (ψ' s) s) ∧
      (∀ s ∈ Ioo a b, HasDerivAt ψ' (-(lam • ψs.eval s)-forceTerm μ (ψs.eval s)) s):=by
  let f : ℝ → EuclideanSpace ℝ (Fin m):=fun s => lam • ψs.eval s+forceTerm μ (ψs.eval s)
  have hf_cont : ∀ c d, a < c → d < b → ContinuousOn f (Icc c d):=fun c d hca hdb s hs =>
    (((ψs.eval_continuous.continuousAt (x:=s)).const_smul lam).add
      (continuousAt_forceTerm ψs.eval_continuous.continuousAt (hnz s ⟨lt_of_lt_of_le hca hs.1, lt_of_le_of_lt hs.2 hdb⟩))).continuousWithinAt
  have hloc : ∀ c d, a < c → c < d → d < b →
      ∃ avg : EuclideanSpace ℝ (Fin m),
        (∀ s ∈ Icc c d, ψs.eval s = ψs.eval c + ∫ t in c..s, (avg - ∫ u in c..t, f u)) ∧
        (∀ s ∈ Ioo c d, HasDerivAt ψs.eval (avg - ∫ u in c..s, f u) s) ∧
        (∀ s ∈ Ioo c d, HasDerivAt (fun t => avg - ∫ u in c..t, f u) (-f s) s):=by
    intro c d hca hcd hdb
    have hg_cd : MemLp ψs.g 2 (volume.restrict (Ioc c d)) :=
      ψs.hg_mem.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc (ha0.trans hca.le) (hdb.le.trans hb2)) le_rfl)
    obtain ⟨avg, havg_ae⟩:=du_bois_reymond_Icc hcd hg_cd (hf_cont c d hca hdb) (fun h hh h0 => by
      let h0_ext : ℝ → EuclideanSpace ℝ (Fin m):=fun s => if s ∈ Ioo c d then h s else 0
      let h_per : ℝ → EuclideanSpace ℝ (Fin m):=perWrap h0_ext
      have hh0_mem : MemLp h0_ext 2 (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
        have hsub : Ioo c d ⊆ Ioc (0 : ℝ) (2*π):=fun s hs => ⟨lt_of_le_of_lt (ha0.trans hca.le) hs.1, (hs.2.le.trans hdb.le).trans hb2⟩
        have heq : h0_ext=Set.indicator (Ioo c d) h:=by ext s; simp [h0_ext, Set.indicator]
        rw [heq]
        exact (memLp_indicator_iff_restrict isOpen_Ioo.measurableSet).mpr
          (by rw [Measure.restrict_restrict isOpen_Ioo.measurableSet, inter_eq_self_of_subset_left hsub]
              exact hh.mono_measure (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl))
      have hh_per_mem : MemLp h_per 2 (volume.restrict (Ioc (0 : ℝ) (2*π))) :=
        hh0_mem.ae_eq (perWrap_ae_eq h0_ext).symm
      have hv_prim : ∀ s ∈ Icc (0 : ℝ) (2*π),
          ∫ t in (0 : ℝ)..s, h_per t=if s ∈ Ioo c d then ∫ t in c..s, h t else 0:=by
        intro s hs
        rw [integral_of_le hs.1,
          MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl) (perWrap_ae_eq h0_ext)),
          ← integral_of_le hs.1]
        have hi : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 2*π → IntervalIntegrable h0_ext volume u v:=fun u v hu huv hv =>
          (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr (IntegrableOn.mono_set (hh0_mem.integrable one_le_two) (Ioc_subset_Ioc hu hv))
        by_cases h1 : s ≤ c
        · have hnot : s ∉ Ioo c d:=fun hn => not_lt_of_ge h1 hn.1
          simp only [hnot, ↓reduceIte]
          rw [integral_of_le hs.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo 0 s, h0_ext t = ∫ _ in Ioo 0 s, (0 : EuclideanSpace ℝ (Fin m)) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [h0_ext]; rw [if_neg (fun hn => by linarith [ht.2, hn.1, h1])]
          rw [this, MeasureTheory.integral_zero]
        · push_neg at h1
          by_cases h2 : s < d
          · have hin : s ∈ Ioo c d:=⟨h1, h2⟩
            simp only [hin, ↓reduceIte]
            rw [← integral_add_adjacent_intervals (hi 0 c le_rfl (ha0.trans hca.le) ((hcd.le.trans hdb.le).trans hb2))
              (hi c s (ha0.trans hca.le) h1.le hs.2)]
            have hL : ∫ t in (0 : ℝ)..c, h0_ext t=0:=by
              rw [integral_of_le (ha0.trans hca.le), Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
              have : ∫ t in Ioo 0 c, h0_ext t = ∫ _ in Ioo 0 c, (0 : EuclideanSpace ℝ (Fin m)) :=
                setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
                  dsimp only [h0_ext]; rw [if_neg (fun hn => by linarith [ht.2, hn.1])]
              rw [this, MeasureTheory.integral_zero]
            have hR : ∫ t in c..s, h0_ext t = ∫ t in c..s, h t:=by
              rw [integral_of_le h1.le, integral_of_le h1.le,
                Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
              exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
                dsimp only [h0_ext]; rw [if_pos ⟨ht.1, ht.2.trans h2⟩]
            rw [hL, zero_add, hR]
          · push_neg at h2
            have hnot : s ∉ Ioo c d:=fun hn => not_lt_of_ge h2 hn.2
            simp only [hnot, ↓reduceIte]
            rw [← integral_add_adjacent_intervals (hi 0 c le_rfl (ha0.trans hca.le) ((hcd.le.trans hdb.le).trans hb2))
                  (hi c s (ha0.trans hca.le) (hcd.le.trans h2) hs.2),
                ← integral_add_adjacent_intervals (hi c d (ha0.trans hca.le) hcd.le (hdb.le.trans hb2))
                  (hi d s ((ha0.trans hca.le).trans hcd.le) h2 hs.2)]
            have hL : ∫ t in (0 : ℝ)..c, h0_ext t=0:=by
              rw [integral_of_le (ha0.trans hca.le), Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
              have : ∫ t in Ioo 0 c, h0_ext t = ∫ _ in Ioo 0 c, (0 : EuclideanSpace ℝ (Fin m)) :=
                setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
                  dsimp only [h0_ext]; rw [if_neg (fun hn => by linarith [ht.2, hn.1])]
              rw [this, MeasureTheory.integral_zero]
            have hM : ∫ t in c..d, h0_ext t=0:=by
              rw [integral_of_le hcd.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
              have : ∫ t in Ioo c d, h0_ext t = ∫ t in Ioo c d, h t :=
                setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by dsimp only [h0_ext]; rw [if_pos ht]
              rw [this, Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le hcd.le, h0]
            have hR : ∫ t in d..s, h0_ext t=0:=by
              rw [integral_of_le h2, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
              have : ∫ t in Ioo d s, h0_ext t = ∫ _ in Ioo d s, (0 : EuclideanSpace ℝ (Fin m)) :=
                setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
                  dsimp only [h0_ext]; rw [if_neg (fun hn => by linarith [ht.1, hn.2])]
              rw [this, MeasureTheory.integral_zero]
            rw [hL, hM, hR, add_zero, add_zero]
      let v : H1Per m :=
        { ψ₀:=0
          g:=h_per
          hg_per:=perWrap_periodic h0_ext
          hg_mem:=hh_per_mem
          hmean:=by
            have h:=hv_prim (2*π) ⟨Real.two_pi_pos.le, le_rfl⟩
            rwa [if_neg (fun hn => by linarith [hn.2, hdb, hb2])] at h }
      have hv_eval : ∀ s ∈ Icc (0 : ℝ) (2*π), v.eval s=if s ∈ Ioo c d then ∫ t in c..s, h t else 0 :=
        fun s hs => by change 0 + ∫ t in (0 : ℝ)..s, h_per t=_; rw [zero_add, hv_prim s hs]
      have hvar:=hvar_supp c d v hca hcd hdb (fun s hs hnot => by rw [hv_eval s hs, if_neg hnot])
      have hg_eq : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s) = ∫ s in c..d, inner ℝ (ψs.g s) (h s):=by
        rw [integral_of_le Real.two_pi_pos.le, integral_of_le hcd.le]
        have heq_ae : (fun s => inner ℝ (ψs.g s) (h_per s)) =ᵐ[volume.restrict (Ioc 0 (2*π))]
            Set.indicator (Ioo c d) (fun s => inner ℝ (ψs.g s) (h s)):=by
          filter_upwards [perWrap_ae_eq h0_ext] with s hs
          change inner ℝ (ψs.g s) (perWrap h0_ext s)=_; rw [hs]
          by_cases hin : s ∈ Ioo c d
          · dsimp only [h0_ext]; rw [if_pos hin, Set.indicator_of_mem hin]
          · dsimp only [h0_ext]; rw [if_neg hin, Set.indicator_of_notMem hin, inner_zero_right]
        rw [MeasureTheory.integral_congr_ae heq_ae, MeasureTheory.integral_indicator isOpen_Ioo.measurableSet,
          Measure.restrict_restrict isOpen_Ioo.measurableSet,
          inter_eq_self_of_subset_left (show Ioo c d ⊆ Ioc 0 (2*π) from fun s hs => ⟨lt_of_le_of_lt (ha0.trans hca.le) hs.1, (hs.2.le.trans hdb.le).trans hb2⟩),
          Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hrhs_eq : lam*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s)) +
          inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s)) =
          ∫ s in c..d, inner ℝ (f s) (∫ t in c..s, h t):=by
        have h1 : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s) =
            ∫ s in c..d, inner ℝ (ψs.eval s) (∫ t in c..s, h t):=by
          rw [integral_of_le Real.two_pi_pos.le, integral_of_le hcd.le]
          conv_rhs => rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have heq : ∫ s in Ioc 0 (2*π), inner ℝ (ψs.eval s) (v.eval s) =
              ∫ s in Ioo c d, inner ℝ (ψs.eval s) (∫ t in c..s, h t):=by
            have heq_f : ∀ s ∈ Ioc 0 (2*π), inner ℝ (ψs.eval s) (v.eval s) =
                Set.indicator (Ioo c d) (fun s => inner ℝ (ψs.eval s) (∫ t in c..s, h t)) s:=fun s hs => by
              rw [hv_eval s (Ioc_subset_Icc_self hs)]
              by_cases hin : s ∈ Ioo c d <;> simp [hin, Set.indicator]
            rw [setIntegral_congr_fun measurableSet_Ioc heq_f,
              MeasureTheory.integral_indicator isOpen_Ioo.measurableSet, Measure.restrict_restrict isOpen_Ioo.measurableSet,
              inter_eq_self_of_subset_left (show Ioo c d ⊆ Ioc 0 (2*π) from fun s hs => ⟨lt_of_le_of_lt (ha0.trans hca.le) hs.1, (hs.2.le.trans hdb.le).trans hb2⟩)]
          exact heq
        have h2 : inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s)) =
            ∫ s in c..d, inner ℝ (forceTerm μ (ψs.eval s)) (∫ t in c..s, h t):=by
          have hds_c : ContinuousOn (fun s => dSign (ψs.eval s) (v.eval s)) (Icc c d) :=
            fun s hs => (continuousAt_dSign ψs.eval_continuous.continuousAt v.eval_continuous.continuousAt
              (hnz s ⟨lt_of_lt_of_le hca hs.1, lt_of_le_of_lt hs.2 hdb⟩)).continuousWithinAt
          have hclm:=(innerSL ℝ μ).intervalIntegral_comp_comm (hds_c.intervalIntegrable_of_Icc (μ:=volume) hcd.le)
          rw [show inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s)) =
            ∫ s in c..d, inner ℝ μ (dSign (ψs.eval s) (v.eval s)) by simpa [innerSL_apply_apply] using hclm.symm]
          rw [integral_of_le hcd.le, integral_of_le hcd.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by
            rw [dSign_self_adjoint, hv_eval s ⟨(ha0.trans hca.le).trans hs.1.le, (hs.2.le.trans hdb.le).trans hb2⟩, if_pos hs]
        rw [h1, h2, ← intervalIntegral.integral_const_mul]
        have hprim_c : ContinuousOn (fun s => ∫ t in c..s, h t) (Icc c d):=by
          have hh_int : IntegrableOn h (uIcc c d) volume:=by
            rw [uIcc_of_le hcd.le, IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
            exact hh.integrable one_le_two
          have:=continuousOn_primitive_interval (μ:=volume) hh_int
          rwa [uIcc_of_le hcd.le] at this
        have hi1 : IntervalIntegrable (fun s => lam*inner ℝ (ψs.eval s) (∫ t in c..s, h t)) volume c d :=
          (continuousOn_const.mul (ψs.eval_continuous.continuousOn.inner hprim_c)).intervalIntegrable_of_Icc hcd.le
        have hi2 : IntervalIntegrable (fun s => inner ℝ (forceTerm μ (ψs.eval s)) (∫ t in c..s, h t)) volume c d:=by
          have hft_c : ContinuousOn (fun s => forceTerm μ (ψs.eval s)) (Icc c d):=fun s hs =>
            (continuousAt_forceTerm ψs.eval_continuous.continuousAt
              (hnz s ⟨lt_of_lt_of_le hca hs.1, lt_of_le_of_lt hs.2 hdb⟩)).continuousWithinAt
          exact (hft_c.inner hprim_c).intervalIntegrable_of_Icc hcd.le
        rw [← intervalIntegral.integral_add hi1 hi2]
        refine integral_congr fun s _ => ?_
        dsimp only [f]; rw [inner_add_left, real_inner_smul_left]
      linarith [hvar, hg_eq, hrhs_eq])
    have hF_d : ∀ s ∈ Ioo c d, HasDerivAt (fun t => ∫ u in c..t, f u) (f s) s:=fun s hs => by
      have hf_c : ContinuousOn f (Icc c d):=hf_cont c d hca hdb
      have hsm : StronglyMeasurableAtFilter f (𝓝 s) volume:=by
        have:=hf_c.stronglyMeasurableAtFilter_nhdsWithin (μ:=volume) measurableSet_Icc s
        rwa [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hs.1 hs.2)] at this
      exact integral_hasDerivAt_right
        ((hf_c.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
        hsm (hf_c.continuousAt (Icc_mem_nhds hs.1 hs.2))
    have hψ_eq : ∀ s ∈ Icc c d, ψs.eval s = ψs.eval c + ∫ t in c..s, (avg - ∫ u in c..t, f u):=fun s hs => by
      have:=ψs.eval_sub c s
      have heq_int : ∫ t in c..s, ψs.g t = ∫ t in c..s, (avg - ∫ u in c..t, f u):=by
        rw [integral_of_le hs.1, integral_of_le hs.1]
        exact MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl) havg_ae)
      rw [heq_int] at this; exact eq_add_of_sub_eq' this
    have hψ'_cont : ContinuousOn (fun t => avg - ∫ u in c..t, f u) (Icc c d):=by
      have hprim:=continuousOn_primitive_interval (μ:=volume)
        (by rw [uIcc_of_le hcd.le]; exact (hf_cont c d hca hdb).integrableOn_Icc)
      rw [uIcc_of_le hcd.le] at hprim
      exact continuousOn_const.sub hprim
    refine ⟨avg, hψ_eq, fun s hs => ?_, fun s hs => ?_⟩
    · have hd:=integral_hasDerivAt_right
        ((hψ'_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
        (hψ'_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s |>.filter_mono
          (by rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hs.1 hs.2)]))
        (hψ'_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
      have hev : ψs.eval =ᶠ[𝓝 s] fun x => ψs.eval c + ∫ t in c..x, (avg - ∫ u in c..t, f u) :=
        eventually_of_mem (Icc_mem_nhds hs.1 hs.2) hψ_eq
      exact (hd.const_add (ψs.eval c)).congr_of_eventuallyEq hev
    · exact ((hF_d s hs).const_sub avg).congr_deriv (by simp)
  refine ⟨deriv ψs.eval, fun s hs => ?_, fun s hs => ?_⟩
  · let c:=(a+s)/2
    let d:=(s+b)/2
    have hca : a < c:=by dsimp only [c]; linarith [hs.1]
    have hcd : c < d:=by dsimp only [c, d]; linarith [hs.1, hs.2]
    have hdb : d < b:=by dsimp only [d]; linarith [hs.2]
    obtain ⟨avg, _, hd1, _⟩:=hloc c d hca hcd hdb
    have hs_cd : s ∈ Ioo c d:=⟨by dsimp only [c]; linarith [hs.1], by dsimp only [d]; linarith [hs.2]⟩
    have h:=hd1 s hs_cd
    rw [h.deriv]; exact h
  · let c:=(a+s)/2
    let d:=(s+b)/2
    have hca : a < c:=by dsimp only [c]; linarith [hs.1]
    have hcd : c < d:=by dsimp only [c, d]; linarith [hs.1, hs.2]
    have hdb : d < b:=by dsimp only [d]; linarith [hs.2]
    obtain ⟨avg, _, hd1, hd2⟩:=hloc c d hca hcd hdb
    have hs_cd : s ∈ Ioo c d:=⟨by dsimp only [c]; linarith [hs.1], by dsimp only [d]; linarith [hs.2]⟩
    have hev : deriv ψs.eval =ᶠ[𝓝 s] fun t => avg - ∫ u in c..t, f u :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hs_cd) fun t ht => (hd1 t ht).deriv
    exact ((hd2 s hs_cd).congr_of_eventuallyEq hev).congr_deriv (by dsimp only [f]; abel)
end ELComplete
private def H1Per.add {m : ℕ} (u v : H1Per m) : H1Per m :=
  { ψ₀:=u.ψ₀+v.ψ₀
    g:=fun s => u.g s+v.g s
    hg_per:=fun s => by dsimp only; rw [u.hg_per s, v.hg_per s]
    hg_mem:=u.hg_mem.add v.hg_mem
    hmean:=by
      rw [intervalIntegral.integral_add
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr u.hg_int_Ioc)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr v.hg_int_Ioc),
        u.hmean, v.hmean, add_zero] }
private lemma H1Per.add_eval {m : ℕ} (u v : H1Per m) (s : ℝ) :
    (H1Per.add u v).eval s=u.eval s+v.eval s:=by
  change (u.ψ₀+v.ψ₀) + ∫ x in (0 : ℝ)..s, (u.g x+v.g x)=_
  rw [intervalIntegral.integral_add (u.hg_int_any 0 s) (v.hg_int_any 0 s)]
  simp only [H1Per.eval]; abel
section ELTheorems
set_option maxHeartbeats 800000 in
lemma el_caseB_interval {m : ℕ} (hm : 1 ≤ m) {ℓ : ℝ} (hℓ_gt : π < ℓ) (hℓ_le : ℓ ≤ 2*π)
    {ψs : H1Per m} (hadm : ψs.Admissible) (hlt : ψs.energy < 1) (hpos : 0 < ψs.energy)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    (hnz : ∀ s ∈ Ioo 0 ℓ, ψs.eval s ≠ 0)
    (hzero : ∀ s ∈ Icc ℓ (2*π), ψs.eval s=0)
    (hψ0 : ψs.eval 0=0) :
    ∃ (μ : EuclideanSpace ℝ (Fin m)) (ψ' : ℝ → EuclideanSpace ℝ (Fin m)) (E : ℝ),
      μ ≠ 0 ∧
      (∀ s ∈ Ioo 0 ℓ, HasDerivAt ψs.eval (ψ' s) s) ∧
      (∀ s ∈ Ioo 0 ℓ, HasDerivAt ψ' (-(ψs.energy • ψs.eval s)-forceTerm μ (ψs.eval s)) s) ∧
      (∫ s in (0 : ℝ)..ℓ, H1Per.signVec (ψs.eval s) = -(2*π - ℓ) • H1Per.signVec μ) ∧
      (∀ s ∈ Ioo 0 ℓ, (1/2)*‖ψ' s‖ ^ 2+(ψs.energy/2)*‖ψs.eval s‖ ^ 2 +
        inner ℝ μ (H1Per.signVec (ψs.eval s))=E):=by
  have h2pi:=Real.two_pi_pos
  have hℓ_pos : 0 < ℓ:=lt_trans Real.pi_pos hℓ_gt
  set w₀ : EuclideanSpace ℝ (Fin m):=∫ s in (0 : ℝ)..ℓ, H1Per.signVec (ψs.eval s)
  have hw₀_bd : ‖w₀‖ ≤ 2*π - ℓ:=by
    obtain ⟨_, u, hum, hubd, husgn, huint⟩:=hadm
    have hu_int : IntervalIntegrable u volume 0 (2*π) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
        ((MemLp.of_bound hum 1 hubd).integrable one_le_two)
    have hsplit : (∫ s in (0 : ℝ)..ℓ, u s) + ∫ s in ℓ..2*π, u s=0:=by
      rw [integral_add_adjacent_intervals
        (hu_int.mono_set (by rw [uIcc_of_le hℓ_pos.le, uIcc_of_le h2pi.le]; exact Icc_subset_Icc_right hℓ_le))
        (hu_int.mono_set (by rw [uIcc_of_le hℓ_le, uIcc_of_le h2pi.le]; exact Icc_subset_Icc_left hℓ_pos.le)),
        huint]
    have h1 : ∫ s in (0 : ℝ)..ℓ, u s=w₀:=by
      dsimp only [w₀]
      rw [integral_of_le hℓ_pos.le, integral_of_le hℓ_pos.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono (Measure.restrict_mono (show Ioo 0 ℓ ⊆ Ioc 0 (2*π) from fun s hs => ⟨hs.1, hs.2.le.trans hℓ_le⟩) le_rfl) husgn] with s hsm hs
      exact hs (hnz s hsm)
    have hbd : ‖∫ s in ℓ..2*π, u s‖ ≤ 2*π - ℓ:=by
      rw [integral_of_le hℓ_le]
      calc ‖∫ s in Ioc ℓ (2*π), u s‖ ≤ ∫ s in Ioc ℓ (2*π), ‖u s‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioc ℓ (2*π), (1 : ℝ) :=
            MeasureTheory.integral_mono_ae
              (IntegrableOn.mono_set ((MemLp.of_bound hum 1 hubd).integrable one_le_two).norm (Ioc_subset_Ioc_left hℓ_pos.le))
              (integrableOn_const (hs:=measure_Ioc_lt_top.ne))
              (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_left hℓ_pos.le) le_rfl) hubd)
        _=2*π - ℓ:=by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le hℓ_le, smul_eq_mul, mul_one]
    have heq : w₀ = -(∫ s in ℓ..2*π, u s):=eq_neg_of_add_eq_zero_left (by rwa [← h1])
    rw [heq, norm_neg]; exact hbd
  let L2 : H1Per m → ℝ:=fun v =>
    (∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s)) -
    ψs.energy*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s))
  have hvar_pos_dir : ∀ (c d : ℝ) (v : H1Per m), 0 < c → c < d → d < ℓ →
      (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), ‖w₀ + ∫ s in c..d, (H1Per.signVec (ψs.eval s+t • v.eval s)-H1Per.signVec (ψs.eval s))‖ ≤ 2*π - ℓ) →
      0 ≤ L2 v:=by
    intro c d v hc hcd hd hv_supp hball_ev
    obtain ⟨tm, htm, htm_min⟩:=isCompact_Icc.exists_isMinOn ⟨c, le_rfl, hcd.le⟩ ψs.eval_continuous.norm.continuousOn
    set r : ℝ:=‖ψs.eval tm‖
    have hr_pos : 0 < r:=norm_pos_iff.mpr (hnz tm ⟨lt_of_lt_of_le hc htm.1, lt_of_le_of_lt htm.2 hd⟩)
    obtain ⟨Mv, hMv⟩:=isCompact_Icc.exists_bound_of_continuousOn v.eval_continuous.continuousOn
    set M:=max Mv 0+1
    have hM_pos : 0 < M:=by dsimp only [M]; linarith [le_max_right Mv 0]
    have hge_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ 2*L2 v+t*(v.energy - ψs.energy*v.mass):=by
      filter_upwards [hball_ev, self_mem_nhdsWithin, Ioo_mem_nhdsGT (div_pos hr_pos (by linarith : (0 : ℝ) < 2*M))] with t hbt ht_pos ht_sm
      have ht_small : t < r/(2*M):=ht_sm.2
      let ψn : H1Per m :=
        { ψ₀:=ψs.ψ₀+t • v.ψ₀
          g:=fun s => ψs.g s+t • v.g s
          hg_per:=fun s => by simp [ψs.hg_per s, v.hg_per s]
          hg_mem:=ψs.hg_mem.add (v.hg_mem.const_smul t)
          hmean:=by
            have hi1 : IntervalIntegrable ψs.g volume 0 (2*π) :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ψs.hg_int_Ioc
            have hi2 : IntervalIntegrable (fun x => t • v.g x) volume 0 (2*π) :=
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr v.hg_int_Ioc).smul t
            rw [intervalIntegral.integral_add hi1 hi2, ψs.hmean, intervalIntegral.integral_smul, v.hmean, smul_zero, add_zero] }
      have hψn_eval : ∀ s, ψn.eval s = ψs.eval s+t • v.eval s:=fun s => by
        change (ψs.ψ₀+t • v.ψ₀) + ∫ x in (0 : ℝ)..s, (ψs.g x+t • v.g x)=_
        have hi2 : IntervalIntegrable (fun x => t • v.g x) volume 0 s:=(v.hg_int_any 0 s).smul t
        rw [intervalIntegral.integral_add (ψs.hg_int_any 0 s) hi2,
          intervalIntegral.integral_smul]; simp [H1Per.eval, smul_add]; abel
      have hψn_out : ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → ψn.eval s = ψs.eval s:=fun s hs hnot => by
        rw [hψn_eval, hv_supp s hs hnot, smul_zero, add_zero]
      have hψn_lb : ∀ s ∈ Icc c d, r/2 ≤ ‖ψn.eval s‖:=fun s hs => by
        rw [hψn_eval]
        have h1 : ‖t • v.eval s‖ ≤ r/2:=by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          have hM1 : ‖v.eval s‖ ≤ M:=((hMv s hs).trans (le_max_left Mv 0)).trans (by linarith)
          calc t*‖v.eval s‖ ≤ (r/(2*M))*M:=mul_le_mul ht_small.le hM1 (norm_nonneg _) (by positivity)
            _=r/2:=by field_simp [(by positivity : (0 : ℝ) < M).ne']
        have htri:=norm_sub_norm_le (ψs.eval s) (-(t • v.eval s))
        rw [sub_neg_eq_add, norm_neg] at htri
        have hmin_s : r ≤ ‖ψs.eval s‖:=htm_min hs
        linarith only [htri, hmin_s, h1]
      have hψn_nz : ∀ s ∈ Ioo 0 ℓ, ψn.eval s ≠ 0:=fun s hs => by
        by_cases hin : s ∈ Ioo c d
        · exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hψn_lb s ⟨hin.1.le, hin.2.le⟩))
        · rw [hψn_out s ⟨hs.1.le, hs.2.le.trans hℓ_le⟩ hin]; exact hnz s hs
      have hmass_pos : 0 < ψn.mass:=by
        have h1 : ∫ s in c..d, (r/2) ^ 2 ≤ ∫ s in c..d, ‖ψn.eval s‖ ^ 2 :=
          intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const
            ((ψn.eval_continuous.norm.pow 2).intervalIntegrable c d) fun s hs => pow_le_pow_left₀ (by linarith) (hψn_lb s hs) 2
        have h2 : ∫ s in c..d, ‖ψn.eval s‖ ^ 2 ≤ ψn.mass:=by
          dsimp only [H1Per.mass]; rw [integral_of_le hcd.le, integral_of_le h2pi.le]
          exact setIntegral_mono_set ((ψn.eval_continuous.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (Eventually.of_forall fun _ => sq_nonneg _) (Ioc_subset_Ioc hc.le (hd.le.trans hℓ_le)).eventuallyLE
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hcd) (by positivity)) (h1.trans h2)
      set wn : EuclideanSpace ℝ (Fin m):=∫ s in (0 : ℝ)..ℓ, H1Per.signVec (ψn.eval s)
      have hwn_eq : wn=w₀ + ∫ s in c..d, (H1Per.signVec (ψs.eval s+t • v.eval s)-H1Per.signVec (ψs.eval s)):=by
        have hds_c : ContinuousOn (fun s => H1Per.signVec (ψn.eval s)) (Icc c d):=fun s hs => by
          have hne:=norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hψn_lb s hs))
          have hn:=ψn.eval_continuous.norm.continuousAt (x:=s)
          exact (((hn.inv₀ (norm_ne_zero_iff.mpr hne)).smul ψn.eval_continuous.continuousAt).congr
            ((ψn.eval_continuous.continuousAt.eventually_ne hne).mono fun x hx => (H1Per.signVec_of_ne_zero hx).symm)).continuousWithinAt
        have hsc : ContinuousOn (fun s => H1Per.signVec (ψs.eval s)) (Icc c d):=fun s hs => by
          have hne:=hnz s ⟨lt_of_lt_of_le hc hs.1, lt_of_le_of_lt hs.2 hd⟩
          have hn:=ψs.eval_continuous.norm.continuousAt (x:=s)
          exact (((hn.inv₀ (norm_ne_zero_iff.mpr hne)).smul ψs.eval_continuous.continuousAt).congr
            ((ψs.eval_continuous.continuousAt.eventually_ne hne).mono fun x hx => (H1Per.signVec_of_ne_zero hx).symm)).continuousWithinAt
        have hdiff_eq : wn-w₀ = ∫ s in (0 : ℝ)..ℓ, (H1Per.signVec (ψn.eval s)-H1Per.signVec (ψs.eval s)):=by
          have hcont_n : ContinuousOn (fun s => H1Per.signVec (ψn.eval s)) (Ioo 0 ℓ) :=
            fun s hs => (continuousAt_signVec ψn.eval_continuous.continuousAt (hψn_nz s hs)).continuousWithinAt
          have hcont_s : ContinuousOn (fun s => H1Per.signVec (ψs.eval s)) (Ioo 0 ℓ) :=
            fun s hs => (continuousAt_signVec ψs.eval_continuous.continuousAt (hnz s hs)).continuousWithinAt
          have hi_n : IntervalIntegrable (fun s => H1Per.signVec (ψn.eval s)) volume 0 ℓ :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ_pos.le).mpr
              ((MemLp.of_bound (by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact hcont_n.aestronglyMeasurable isOpen_Ioo.measurableSet) 1
                (Eventually.of_forall fun _ => H1Per.signVec_norm_le_one _)).integrable one_le_two)
          have hi_s : IntervalIntegrable (fun s => H1Per.signVec (ψs.eval s)) volume 0 ℓ :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ_pos.le).mpr
              ((MemLp.of_bound (by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact hcont_s.aestronglyMeasurable isOpen_Ioo.measurableSet) 1
                (Eventually.of_forall fun _ => H1Per.signVec_norm_le_one _)).integrable one_le_two)
          exact (intervalIntegral.integral_sub hi_n hi_s).symm
        have hsupp_eq : ∫ s in (0 : ℝ)..ℓ, (H1Per.signVec (ψn.eval s)-H1Per.signVec (ψs.eval s)) =
            ∫ s in c..d, (H1Per.signVec (ψs.eval s+t • v.eval s)-H1Per.signVec (ψs.eval s)):=by
          rw [integral_of_le hℓ_pos.le, integral_of_le hcd.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have hsub : Ioo c d ⊆ Ioo 0 ℓ:=fun s hs => ⟨lt_trans hc hs.1, lt_trans hs.2 hd⟩
          have : ∫ s in Ioo 0 ℓ, (H1Per.signVec (ψn.eval s)-H1Per.signVec (ψs.eval s)) =
              ∫ s in Ioo 0 ℓ, Set.indicator (Ioo c d) (fun s => H1Per.signVec (ψn.eval s)-H1Per.signVec (ψs.eval s)) s :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by
              by_cases hin : s ∈ Ioo c d
              · simp [hin, Set.indicator]
              · simp [hin, Set.indicator, hψn_out s ⟨hs.1.le, hs.2.le.trans hℓ_le⟩ hin]
          rw [this, MeasureTheory.integral_indicator isOpen_Ioo.measurableSet,
            Measure.restrict_restrict isOpen_Ioo.measurableSet, inter_eq_self_of_subset_left hsub]
          exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun s _ => by rw [hψn_eval]
        rw [hsupp_eq] at hdiff_eq; exact eq_add_of_sub_eq' hdiff_eq
      have hwn_bd : ‖wn‖ ≤ 2*π - ℓ:=by rwa [hwn_eq]
      let tail : EuclideanSpace ℝ (Fin m):=if 2*π - ℓ = 0 then 0 else (-(2*π - ℓ)⁻¹) • wn
      let un : ℝ → EuclideanSpace ℝ (Fin m):=fun s => if s ∈ Ioo 0 ℓ then H1Per.signVec (ψn.eval s) else tail
      have hψn_adm : (ψn.smul (√ ψn.mass)⁻¹).Admissible:=by
        refine H1Per.Admissible.smul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hmass_pos)) ?_ ⟨un, ?_, ?_, ?_, ?_⟩
        · rw [H1Per.smul_mass, inv_pow, Real.sq_sqrt hmass_pos.le, inv_mul_cancel₀ hmass_pos.ne']
        · have hcont_n : ContinuousOn (fun s => H1Per.signVec (ψn.eval s)) (Ioo 0 ℓ) :=
            fun s hs => (continuousAt_signVec ψn.eval_continuous.continuousAt (hψn_nz s hs)).continuousWithinAt
          have heq : un=Set.indicator (Ioo 0 ℓ) (fun s => H1Per.signVec (ψn.eval s))+Set.indicator (Ioo 0 ℓ)ᶜ (fun _ => tail):=by
            ext s; dsimp only [un, Pi.add_apply]; by_cases hs : s ∈ Ioo 0 ℓ
            · rw [if_pos hs, Set.indicator_of_mem hs, Set.indicator_of_notMem (by simp [hs]), add_zero]
            · rw [if_neg hs, Set.indicator_of_notMem hs, Set.indicator_of_mem (by simp [hs]), zero_add]
          rw [heq]
          have h1' : AEStronglyMeasurable (Set.indicator (Ioo 0 ℓ) (fun s => H1Per.signVec (ψn.eval s)))
              (volume.restrict (Ioc 0 (2*π))):=by
            rw [aestronglyMeasurable_indicator_iff isOpen_Ioo.measurableSet,
              Measure.restrict_restrict isOpen_Ioo.measurableSet,
              inter_eq_self_of_subset_left (show Ioo 0 ℓ ⊆ Ioc 0 (2*π) from fun s hs => ⟨hs.1, hs.2.le.trans hℓ_le⟩)]
            exact hcont_n.aestronglyMeasurable isOpen_Ioo.measurableSet
          exact h1'.add (aestronglyMeasurable_const.indicator isOpen_Ioo.measurableSet.compl)
        · refine Eventually.of_forall fun s => ?_
          dsimp only [un]; split_ifs
          · exact H1Per.signVec_norm_le_one _
          · dsimp only [tail]; split_ifs with h0
            · simp
            · have hp : 0 < 2*π - ℓ:=lt_of_le_of_ne (sub_nonneg.mpr hℓ_le) (Ne.symm h0)
              rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
              exact (inv_mul_le_iff₀ hp).mpr (by linarith)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hsm hne
          have hin : s ∈ Ioo 0 ℓ:=by
            by_contra hnot
            have : ℓ ≤ s:=by
              by_contra hlt'; exact hnot ⟨hsm.1, lt_of_not_ge hlt'⟩
            have h0:=hzero s ⟨this, hsm.2⟩
            have : s ∉ Ioo c d:=fun hn => by linarith [hn.2, hd, this]
            rw [hψn_out s (Ioc_subset_Icc_self hsm) this, h0] at hne; exact hne rfl
          dsimp only [un]; rw [if_pos hin]
        · have hcont_n : ContinuousOn (fun s => H1Per.signVec (ψn.eval s)) (Ioo 0 ℓ) :=
            fun s hs => (continuousAt_signVec ψn.eval_continuous.continuousAt (hψn_nz s hs)).continuousWithinAt
          have hui : IntervalIntegrable un volume 0 (2*π):=by
            have hum' : AEStronglyMeasurable un (volume.restrict (Ioc 0 (2*π))):=by
              have heq : un=Set.indicator (Ioo 0 ℓ) (fun s => H1Per.signVec (ψn.eval s))+Set.indicator (Ioo 0 ℓ)ᶜ (fun _ => tail):=by
                ext s; dsimp only [un, Pi.add_apply]; by_cases hs : s ∈ Ioo 0 ℓ
                · rw [if_pos hs, Set.indicator_of_mem hs, Set.indicator_of_notMem (by simp [hs]), add_zero]
                · rw [if_neg hs, Set.indicator_of_notMem hs, Set.indicator_of_mem (by simp [hs]), zero_add]
              rw [heq]
              have h1' : AEStronglyMeasurable (Set.indicator (Ioo 0 ℓ) (fun s => H1Per.signVec (ψn.eval s)))
                  (volume.restrict (Ioc 0 (2*π))):=by
                rw [aestronglyMeasurable_indicator_iff isOpen_Ioo.measurableSet,
                  Measure.restrict_restrict isOpen_Ioo.measurableSet,
                  inter_eq_self_of_subset_left (show Ioo 0 ℓ ⊆ Ioc 0 (2*π) from fun s hs => ⟨hs.1, hs.2.le.trans hℓ_le⟩)]
                exact hcont_n.aestronglyMeasurable isOpen_Ioo.measurableSet
              exact h1'.add (aestronglyMeasurable_const.indicator isOpen_Ioo.measurableSet.compl)
            exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
              ((MemLp.of_bound hum' 1 (Eventually.of_forall fun s => by
                dsimp only [un]; split_ifs
                · exact H1Per.signVec_norm_le_one _
                · dsimp only [tail]; split_ifs with h0
                  · simp
                  · have hp : 0 < 2*π - ℓ:=lt_of_le_of_ne (sub_nonneg.mpr hℓ_le) (Ne.symm h0)
                    rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
                    exact (inv_mul_le_iff₀ hp).mpr (by linarith))).integrable one_le_two)
          rw [← integral_add_adjacent_intervals
            (hui.mono_set (by rw [uIcc_of_le hℓ_pos.le, uIcc_of_le h2pi.le]; exact Icc_subset_Icc_right hℓ_le))
            (hui.mono_set (by rw [uIcc_of_le hℓ_le, uIcc_of_le h2pi.le]; exact Icc_subset_Icc_left hℓ_pos.le))]
          have hL : ∫ s in (0 : ℝ)..ℓ, un s=wn:=by
            dsimp only [wn]
            rw [integral_of_le hℓ_pos.le, integral_of_le hℓ_pos.le,
              Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by dsimp only [un]; rw [if_pos hs]
          have hR : ∫ s in ℓ..2*π, un s=(2*π - ℓ) • tail:=by
            rw [integral_of_le hℓ_le]
            have : ∫ s in Ioc ℓ (2*π), un s = ∫ _ in Ioc ℓ (2*π), tail :=
              setIntegral_congr_fun measurableSet_Ioc fun s hs => by
                dsimp only [un]; rw [if_neg (fun h => not_lt_of_ge hs.1.le h.2)]
            rw [this, setIntegral_const, Real.volume_real_Ioc_of_le hℓ_le]
          rw [hL, hR]; dsimp only [tail]; split_ifs with h0
          · rw [h0, zero_smul, add_zero]; exact norm_eq_zero.mp (le_antisymm (h0 ▸ hwn_bd) (norm_nonneg _))
          · rw [smul_smul, mul_neg, mul_inv_cancel₀ h0, neg_one_smul, add_neg_cancel]
      have hmin_n:=hmin _ hψn_adm
      rw [H1Per.smul_energy, inv_pow, Real.sq_sqrt hmass_pos.le] at hmin_n
      have hge:=(le_inv_mul_iff₀ hmass_pos).mp hmin_n
      have hE_exp : ψn.energy = ψs.energy+2*t*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s))+t ^ 2*v.energy:=by
        have hi1:=(intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (ψs.hg_mem.integrable_norm_pow two_ne_zero)
        have hi2:=(intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((memLp_inner_int ψs.hg_mem v.hg_mem).const_mul (2*t))
        have hi3:=(intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((v.hg_mem.integrable_norm_pow two_ne_zero).const_mul (t ^ 2))
        change ∫ s in (0 : ℝ)..2*π, ‖ψs.g s+t • v.g s‖ ^ 2=_
        have hstep_g : ∀ s, ‖ψs.g s+t • v.g s‖ ^ 2=(‖ψs.g s‖ ^ 2+2*t*inner ℝ (ψs.g s) (v.g s))+t ^ 2*‖v.g s‖ ^ 2:=fun s => by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]; ring
        have hi12 : IntervalIntegrable (fun s => ‖ψs.g s‖ ^ 2+2*t*inner ℝ (ψs.g s) (v.g s)) volume 0 (2*π):=hi1.add hi2
        rw [integral_congr (fun s _ => hstep_g s),
          intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; rfl
      have hM_exp : ψn.mass = ψs.mass+2*t*(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s))+t ^ 2*v.mass:=by
        have hi1 : IntervalIntegrable (fun s => ‖ψs.eval s‖ ^ 2) volume 0 (2*π) :=
          (ψs.eval_continuous.norm.pow 2).intervalIntegrable (μ:=volume) 0 (2*π)
        have hi2 : IntervalIntegrable (fun s => 2*t*inner ℝ (ψs.eval s) (v.eval s)) volume 0 (2*π) :=
          (Continuous.mul continuous_const (ψs.eval_continuous.inner v.eval_continuous)).intervalIntegrable (μ:=volume) 0 (2*π)
        have hi3 : IntervalIntegrable (fun s => t ^ 2*‖v.eval s‖ ^ 2) volume 0 (2*π) :=
          (Continuous.mul continuous_const (v.eval_continuous.norm.pow 2)).intervalIntegrable (μ:=volume) 0 (2*π)
        change ∫ s in (0 : ℝ)..2*π, ‖ψn.eval s‖ ^ 2=_
        have hstep_v : ∀ s, ‖ψn.eval s‖ ^ 2=(‖ψs.eval s‖ ^ 2+2*t*inner ℝ (ψs.eval s) (v.eval s))+t ^ 2*‖v.eval s‖ ^ 2:=fun s => by
          rw [hψn_eval, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]; ring
        have hi12 : IntervalIntegrable (fun s => ‖ψs.eval s‖ ^ 2+2*t*inner ℝ (ψs.eval s) (v.eval s)) volume 0 (2*π):=hi1.add hi2
        rw [integral_congr (fun s _ => hstep_v s),
          intervalIntegral.integral_add hi12 hi3, intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; rfl
      rw [hE_exp, hM_exp, hadm.1] at hge
      have : 0 ≤ t*(2*L2 v+t*(v.energy - ψs.energy*v.mass)):=by dsimp only [L2]; linarith
      exact nonneg_of_mul_nonneg_right this ht_pos
    have hlim : Tendsto (fun t : ℝ => 2*L2 v+t*(v.energy - ψs.energy*v.mass)) (𝓝[>] 0) (𝓝 (2*L2 v)):=by
      have : Tendsto (fun t : ℝ => 2*L2 v+t*(v.energy - ψs.energy*v.mass)) (𝓝 0) (𝓝 (2*L2 v+0*(v.energy - ψs.energy*v.mass))) :=
        tendsto_const_nhds.add (tendsto_id.mul_const _)
      simpa using this.mono_left nhdsWithin_le_nhds
    linarith [ge_of_tendsto hlim hge_ev]
  have hfinish : ∀ (μ : EuclideanSpace ℝ (Fin m)),
      (∀ (c d : ℝ) (v : H1Per m), 0 < c → c < d → d < ℓ →
        (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) →
        L2 v=inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s))) →
      w₀ = -(2*π - ℓ) • H1Per.signVec μ →
      ∃ (μ : EuclideanSpace ℝ (Fin m)) (ψ' : ℝ → EuclideanSpace ℝ (Fin m)) (E : ℝ),
        μ ≠ 0 ∧
        (∀ s ∈ Ioo 0 ℓ, HasDerivAt ψs.eval (ψ' s) s) ∧
        (∀ s ∈ Ioo 0 ℓ, HasDerivAt ψ' (-(ψs.energy • ψs.eval s)-forceTerm μ (ψs.eval s)) s) ∧
        (∫ s in (0 : ℝ)..ℓ, H1Per.signVec (ψs.eval s) = -(2*π - ℓ) • H1Per.signVec μ) ∧
        (∀ s ∈ Ioo 0 ℓ, (1/2)*‖ψ' s‖ ^ 2+(ψs.energy/2)*‖ψs.eval s‖ ^ 2 +
          inner ℝ μ (H1Per.signVec (ψs.eval s))=E):=by
    intro μ hvar hwμ
    obtain ⟨ψ', hd1, hd2⟩:=el_regularity_Ioo le_rfl hℓ_pos hℓ_le hnz hvar
    have hμ_ne : μ ≠ 0:=by
      intro h0
      exact el_zero_force_dirichlet hℓ_gt hℓ_le hpos hlt ψs.eval_continuous.continuousOn
        hψ0 (hzero ℓ ⟨le_rfl, hℓ_le⟩) hd1 (fun s hs => by simpa [h0, forceTerm] using hd2 s hs) hnz hw₀_bd
    obtain ⟨E, hE⟩:=el_energy_const hd1 hd2 hnz
    exact ⟨μ, ψ', E, hμ_ne, hd1, hd2, hwμ, hE⟩
  rcases hw₀_bd.lt_or_eq with hstrict | hbd_eq
  · exfalso
    have hvar0 : ∀ (c d : ℝ) (v : H1Per m), 0 < c → c < d → d < ℓ →
        (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) →
        L2 v=inner ℝ (0 : EuclideanSpace ℝ (Fin m)) (∫ s in c..d, dSign (ψs.eval s) (v.eval s)):=by
      intro c d v hc hcd hd hv_supp
      rw [inner_zero_left]
      have hside : ∀ (sgn : ℝ), sgn=1 ∨ sgn = -1 → 0 ≤ sgn*L2 v:=by
        intro sgn hsgn
        let vs : H1Per m:=v.smul sgn
        have hvs_supp : ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → vs.eval s=0:=fun s hs hnot => by
          rw [H1Per.smul_eval, hv_supp s hs hnot, smul_zero]
        have hge:=hvar_pos_dir c d vs hc hcd hd hvs_supp (by
          obtain ⟨tm, htm, htm_min⟩:=isCompact_Icc.exists_isMinOn ⟨c, le_rfl, hcd.le⟩ ψs.eval_continuous.norm.continuousOn
          set r:=‖ψs.eval tm‖
          have hr_pos : 0 < r:=norm_pos_iff.mpr (hnz tm ⟨lt_of_lt_of_le hc htm.1, lt_of_le_of_lt htm.2 hd⟩)
          obtain ⟨Mv, hMv⟩:=isCompact_Icc.exists_bound_of_continuousOn vs.eval_continuous.continuousOn
          set M:=max Mv 0+1
          set gap:=(2*π - ℓ)-‖w₀‖
          have hgap : 0 < gap:=sub_pos.mpr hstrict
          set η:=min (r/(2*M)) (gap/((d-c)*(2/(r/2)*M)+1))
          have hη : 0 < η:=lt_min (by positivity) (by positivity)
          filter_upwards [Ioo_mem_nhdsGT hη] with t ⟨ht_pos, ht_lt⟩
          have ht_r : t < r/(2*M):=lt_of_lt_of_le ht_lt (min_le_left _ _)
          have hbd_int:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=c) (b:=d)
            (C:=2/(r/2)*M*t) (fun s hs => by
              rw [uIoc_of_le hcd.le] at hs
              have hsI : s ∈ Icc c d:=⟨hs.1.le, hs.2⟩
              have hM1 : ‖vs.eval s‖ ≤ M:=((hMv s hsI).trans (le_max_left Mv 0)).trans (by linarith)
              have hpert : ‖t • vs.eval s‖ ≤ r/2:=by
                rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
                calc t*‖vs.eval s‖ ≤ (r/(2*M))*M:=mul_le_mul ht_r.le hM1 (norm_nonneg _) (by positivity)
                  _=r/2:=by field_simp [(by positivity : (0 : ℝ) < M).ne']
              have hmin_s : r ≤ ‖ψs.eval s‖:=htm_min hsI
              have hlb : r/2 ≤ ‖ψs.eval s+t • vs.eval s‖:=by
                have:=norm_sub_norm_le (ψs.eval s) (-(t • vs.eval s)); rw [sub_neg_eq_add, norm_neg] at this
                linarith only [this, hmin_s, hpert]
              have hstep:=norm_signVec_sub_le (r:=r/2) (v:=ψs.eval s) (by linarith only [hr_pos]) hlb (by linarith only [hmin_s, hr_pos])
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at hstep
              exact hstep.trans (by
                calc 2/(r/2)*(t*‖vs.eval s‖) ≤ 2/(r/2)*(t*M) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM1 ht_pos.le) (by positivity)
                  _=2/(r/2)*M*t:=by ring))
          rw [abs_of_pos (sub_pos.mpr hcd)] at hbd_int
          have hsmall : 2/(r/2)*M*t*(d-c) ≤ gap:=by
            have ht_g : t ≤ gap/((d-c)*(2/(r/2)*M)+1):=(lt_of_lt_of_le ht_lt (min_le_right _ _)).le
            calc 2/(r/2)*M*t*(d-c)
                = ((d-c)*(2/(r/2)*M))*t:=by ring
              _ ≤ ((d-c)*(2/(r/2)*M)+1)*(gap/((d-c)*(2/(r/2)*M)+1)) :=
                  mul_le_mul (by linarith) ht_g ht_pos.le (by positivity)
              _=gap:=mul_div_cancel₀ gap (by positivity)
          exact (norm_add_le _ _).trans (by linarith [hbd_int, hsmall]))
        have hL2_s : L2 vs=sgn*L2 v:=by
          dsimp only [L2]
          have h1 : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (vs.g s) =
              sgn * ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s):=by
            have heq : ∀ s, inner ℝ (ψs.g s) (vs.g s)=sgn*inner ℝ (ψs.g s) (v.g s) :=
              fun s => real_inner_smul_right _ _ _
            simp_rw [heq]; exact intervalIntegral.integral_const_mul _ _
          have h2 : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (vs.eval s) =
              sgn * ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s):=by
            have heq : ∀ s, inner ℝ (ψs.eval s) (vs.eval s)=sgn*inner ℝ (ψs.eval s) (v.eval s) :=
              fun s => by rw [show vs.eval s=sgn • v.eval s from H1Per.smul_eval sgn v s, real_inner_smul_right]
            simp_rw [heq]; exact intervalIntegral.integral_const_mul _ _
          rw [h1, h2]; ring
        linarith
      linarith [hside 1 (Or.inl rfl), hside (-1) (Or.inr rfl)]
    obtain ⟨ψ', hd1, hd2⟩:=el_regularity_Ioo le_rfl hℓ_pos hℓ_le hnz hvar0
    exact el_zero_force_dirichlet hℓ_gt hℓ_le hpos hlt ψs.eval_continuous.continuousOn
      hψ0 (hzero ℓ ⟨le_rfl, hℓ_le⟩) hd1 (fun s hs => by simpa [forceTerm] using hd2 s hs) hnz hw₀_bd
  · by_cases hgap0 : 2*π - ℓ = 0
    ·
      have hℓ_eq : ℓ = 2*π:=by linarith
      have hw0_eq : w₀=0:=norm_eq_zero.mp (by linarith)
      obtain ⟨w, c₀, d₀, hc₀, hc₀d₀, hd₀, hw_supp, hw_int⟩ :=
        dSign_integral_surj hm hℓ_pos hℓ_le ψs hnz (by simpa [w₀] using hw0_eq)
      let μ : EuclideanSpace ℝ (Fin m):=∑ i : Fin m, L2 (w i) • EuclideanSpace.single i (1 : ℝ)
      have hvar : ∀ (c d : ℝ) (v : H1Per m), 0 < c → c < d → d < ℓ →
          (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) →
          L2 v=inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s)):=by
        intro c d v hc hcd hd hv_supp
        set C:=min c₀ c; set D:=max d₀ d
        have hC_pos : 0 < C:=lt_min hc₀ hc
        have hCD : C < D:=lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hc₀d₀ (le_max_left _ _))
        have hD_lt : D < ℓ:=max_lt hd₀ hd
        have hw_supp' : ∀ i, ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo C D → (w i).eval s=0 :=
          fun i s hs hnot => hw_supp i s hs (fun hin => hnot ⟨lt_of_le_of_lt (min_le_left _ _) hin.1, lt_of_lt_of_le hin.2 (le_max_left _ _)⟩)
        have hv_supp' : ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo C D → v.eval s=0 :=
          fun s hs hnot => hv_supp s hs (fun hin => hnot ⟨lt_of_le_of_lt (min_le_right _ _) hin.1, lt_of_lt_of_le hin.2 (le_max_right _ _)⟩)
        have htrim : ∀ (a b : ℝ) (u : H1Per m), C ≤ a → a < b → b ≤ D →
            (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo a b → u.eval s=0) →
            ∫ s in C..D, dSign (ψs.eval s) (u.eval s) = ∫ s in a..b, dSign (ψs.eval s) (u.eval s):=by
          intro a b u hCa hab hbD hu_supp
          have hds_c : ContinuousOn (fun s => dSign (ψs.eval s) (u.eval s)) (Icc C D):=fun s hs =>
            (continuousAt_dSign ψs.eval_continuous.continuousAt u.eval_continuous.continuousAt
              (hnz s ⟨lt_of_lt_of_le hC_pos hs.1, lt_of_le_of_lt hs.2 hD_lt⟩)).continuousWithinAt
          have hi : ∀ x y, C ≤ x → x ≤ y → y ≤ D → IntervalIntegrable (fun s => dSign (ψs.eval s) (u.eval s)) volume x y :=
            fun x y hx hxy hy => (hds_c.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy
          rw [← integral_add_adjacent_intervals (hi C a le_rfl hCa (hab.le.trans hbD)) (hi a D hCa (hab.le.trans hbD) le_rfl),
              ← integral_add_adjacent_intervals (hi a b hCa hab.le hbD) (hi b D (hCa.trans hab.le) hbD le_rfl)]
          have hL0 : ∫ s in C..a, dSign (ψs.eval s) (u.eval s)=0 :=
            (integral_congr fun s hs => by
              rw [uIcc_of_le hCa] at hs
              rw [hu_supp s ⟨hC_pos.le.trans hs.1, (hs.2.trans (hab.le.trans (hbD.trans (hD_lt.le.trans hℓ_le))))⟩
                (fun h => not_lt_of_ge hs.2 h.1)]; simp [dSign]).trans intervalIntegral.integral_zero
          have hR0 : ∫ s in b..D, dSign (ψs.eval s) (u.eval s)=0 :=
            (integral_congr fun s hs => by
              rw [uIcc_of_le hbD] at hs
              rw [hu_supp s ⟨(hC_pos.le.trans (hCa.trans hab.le)).trans hs.1, (hs.2.trans (hD_lt.le.trans hℓ_le))⟩
                (fun h => not_lt_of_ge hs.1 h.2)]; simp [dSign]).trans intervalIntegral.integral_zero
          rw [hL0, hR0, zero_add, add_zero]
        have hstep:=banach_multiplier_step hC_pos.le hCD (hD_lt.le.trans hℓ_le) hadm hmin
          (fun s hs => hnz s ⟨lt_of_lt_of_le hC_pos hs.1, lt_of_le_of_lt hs.2 hD_lt⟩)
          w hw_supp' (fun i => by rw [htrim c₀ d₀ (w i) (min_le_left _ _) hc₀d₀ (le_max_left _ _) (hw_supp i), hw_int i])
          v (fun s hs hnot => hv_supp' s (Ioo_subset_Icc_self hs) hnot)
        simpa [htrim c d v (min_le_right _ _) hcd (le_max_right _ _) hv_supp] using hstep
      exact hfinish μ hvar (by simp [hw0_eq, hgap0])
    ·
      have hgap_pos : 0 < 2*π - ℓ:=lt_of_le_of_ne (sub_nonneg.mpr hℓ_le) (Ne.symm hgap0)
      have hw0_ne : w₀ ≠ 0:=norm_pos_iff.mp (by linarith)
      let e₀ : EuclideanSpace ℝ (Fin m):=H1Per.signVec w₀
      have he0_eq : w₀=(2*π - ℓ) • e₀:=by
        dsimp only [e₀]; rw [H1Per.signVec_of_ne_zero hw0_ne, smul_smul, ← hbd_eq, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0_ne), one_smul]
      have hex_neg : ∃ (c_s d_s : ℝ) (vs : H1Per m), 0 < c_s ∧ c_s < d_s ∧ d_s < ℓ ∧
          (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c_s d_s → vs.eval s=0) ∧
          inner ℝ e₀ (∫ s in c_s..d_s, dSign (ψs.eval s) (vs.eval s)) = -1:=by
        by_contra hno
        push_neg at hno
        have hpar : ∀ s ∈ Ioo 0 ℓ, forceTerm e₀ (ψs.eval s)=0:=fun s hs => by
          by_contra hfnz
          have hpos_v : 0 < inner ℝ (forceTerm e₀ (ψs.eval s)) (forceTerm e₀ (ψs.eval s)):=by
            rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hfnz)
          have hcont_f : ContinuousAt (fun t => inner ℝ (forceTerm e₀ (ψs.eval t)) (forceTerm e₀ (ψs.eval s))) s :=
            (continuousAt_forceTerm ψs.eval_continuous.continuousAt (hnz s hs)).inner continuousAt_const
          obtain ⟨δ, hδ_pos, hδ⟩:=Metric.continuousAt_iff.mp hcont_f _ hpos_v
          set r:=min δ (min (s/2) ((ℓ - s)/2))
          have hr_pos : 0 < r:=lt_min hδ_pos (lt_min (by linarith [hs.1]) (by linarith [hs.2]))
          have hc_p : 0 < s-r:=by linarith [min_le_right δ (min (s/2) ((ℓ - s)/2)), min_le_left (s/2) ((ℓ - s)/2)]
          have hd_l : s+r < ℓ:=by linarith [min_le_right δ (min (s/2) ((ℓ - s)/2)), min_le_right (s/2) ((ℓ - s)/2)]
          obtain ⟨vb, hvb_supp, hvb_eq⟩:=exists_bump_H1Per hc_p.le (by linarith : s-r < s+r) (hd_l.le.trans hℓ_le) (forceTerm e₀ (ψs.eval s))
          have hds_c : ContinuousOn (fun t => dSign (ψs.eval t) (vb.eval t)) (Icc (s-r) (s+r)):=fun t ht =>
            (continuousAt_dSign ψs.eval_continuous.continuousAt vb.eval_continuous.continuousAt
              (hnz t ⟨lt_of_lt_of_le hc_p ht.1, lt_of_le_of_lt ht.2 hd_l⟩)).continuousWithinAt
          have hint_pos : 0 < inner ℝ e₀ (∫ t in (s-r)..(s+r), dSign (ψs.eval t) (vb.eval t)):=by
            have hclm:=(innerSL ℝ e₀).intervalIntegral_comp_comm (hds_c.intervalIntegrable_of_Icc (μ:=volume) (by linarith))
            rw [show inner ℝ e₀ (∫ t in (s-r)..(s+r), dSign (ψs.eval t) (vb.eval t)) =
              ∫ t in (s-r)..(s+r), inner ℝ e₀ (dSign (ψs.eval t) (vb.eval t)) by simpa [innerSL_apply_apply] using hclm.symm]
            have hcont_in : ContinuousOn (fun t => inner ℝ e₀ (dSign (ψs.eval t) (vb.eval t))) (Icc (s-r) (s+r)) :=
              continuousOn_const.inner hds_c
            have hnn : ∀ t ∈ Icc (s-r) (s+r), 0 ≤ inner ℝ e₀ (dSign (ψs.eval t) (vb.eval t)):=fun t ht => by
              rcases ht.1.eq_or_lt with hL | hL
              · rw [← hL, hvb_supp (s-r) ⟨hc_p.le, by linarith [hd_l, hℓ_le]⟩ (by simp)]; simp [dSign]
              rcases ht.2.eq_or_lt with hR | hR
              · rw [hR, hvb_supp (s+r) ⟨by linarith [hc_p], hd_l.le.trans hℓ_le⟩ (by simp)]; simp [dSign]
              · rw [dSign_self_adjoint, hvb_eq t ⟨hL, hR⟩, real_inner_smul_right]
                have hsn : 0 ≤ Real.sin (π*(t-(s-r))/(s+r-(s-r))) :=
                  Real.sin_nonneg_of_nonneg_of_le_pi
                    (div_nonneg (mul_nonneg Real.pi_pos.le (by linarith only [hL])) (by linarith only [hr_pos]))
                    (by rw [div_le_iff₀ (by linarith only [hr_pos])]; nlinarith only [hR, Real.pi_pos])
                have hdt : dist t s < δ:=by
                  rw [Real.dist_eq, abs_lt]
                  have hrδ : r ≤ δ:=min_le_left _ _
                  exact ⟨by linarith only [hL, hrδ], by linarith only [hR, hrδ]⟩
                exact mul_nonneg hsn (by linarith only [(abs_lt.mp (by simpa [Real.dist_eq] using hδ hdt)).1])
            have hpos_s : 0 < inner ℝ e₀ (dSign (ψs.eval s) (vb.eval s)):=by
              rw [dSign_self_adjoint, hvb_eq s ⟨by linarith only [hr_pos], by linarith only [hr_pos]⟩, real_inner_smul_right,
                show π*(s-(s-r))/(s+r-(s-r))=π/2 by field_simp [hr_pos.ne']; ring,
                Real.sin_pi_div_two, one_mul]; exact hpos_v
            have hca:=hcont_in.continuousAt (Icc_mem_nhds (sub_lt_self s hr_pos) (lt_add_of_pos_right s hr_pos))
            obtain ⟨ρ, hρ_pos, hρ⟩:=Metric.continuousAt_iff.mp hca (inner ℝ e₀ (dSign (ψs.eval s) (vb.eval s))/2) (by linarith only [hpos_s])
            set ρ':=min (ρ / 2) (r/2)
            have hρ'_pos : 0 < ρ':=lt_min (by linarith only [hρ_pos]) (by linarith only [hr_pos])
            have hρ'_le_ρ : ρ' ≤ ρ / 2:=min_le_left _ _
            have hρ'_le_r : ρ' ≤ r/2:=min_le_right _ _
            have hρ'_lt_r : ρ' < r:=by linarith only [hρ'_le_r, hr_pos]
            have hsub_i : Icc (s - ρ') (s + ρ') ⊆ Icc (s-r) (s+r) :=
              Icc_subset_Icc (by linarith only [hρ'_lt_r]) (by linarith only [hρ'_lt_r])
            have hmid_lb : ∀ t ∈ Icc (s - ρ') (s + ρ'),
                inner ℝ e₀ (dSign (ψs.eval s) (vb.eval s))/2 ≤ inner ℝ e₀ (dSign (ψs.eval t) (vb.eval t)):=fun t ht => by
              have hdist : dist t s ≤ ρ':=by rw [Real.dist_eq, abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
              have hd:=hρ (lt_of_le_of_lt hdist (by linarith only [hρ'_le_ρ, hρ_pos]))
              rw [Real.dist_eq, abs_lt] at hd; linarith
            have hlo_int : ∫ _ in (s - ρ')..(s + ρ'), inner ℝ e₀ (dSign (ψs.eval s) (vb.eval s))/2 ≤
                ∫ t in (s - ρ')..(s + ρ'), inner ℝ e₀ (dSign (ψs.eval t) (vb.eval t)) :=
              intervalIntegral.integral_mono_on (by linarith only [hρ'_pos]) intervalIntegrable_const
                ((hcont_in.mono hsub_i).intervalIntegrable_of_Icc (μ:=volume) (by linarith only [hρ'_pos])) hmid_lb
            have hsplit1:=integral_add_adjacent_intervals (a:=s-r) (b:=s - ρ') (c:=s+r)
              ((hcont_in.mono (Icc_subset_Icc_right (by linarith only [hρ'_pos, hρ'_lt_r]))).intervalIntegrable_of_Icc (μ:=volume) (by linarith only [hρ'_lt_r]))
              ((hcont_in.mono (Icc_subset_Icc_left (by linarith only [hρ'_lt_r]))).intervalIntegrable_of_Icc (μ:=volume) (by linarith only [hρ'_pos, hr_pos]))
            have hsplit2:=integral_add_adjacent_intervals (a:=s - ρ') (b:=s + ρ') (c:=s+r)
              ((hcont_in.mono hsub_i).intervalIntegrable_of_Icc (μ:=volume) (by linarith only [hρ'_pos]))
              ((hcont_in.mono (Icc_subset_Icc_left (by linarith only [hρ'_pos, hρ'_lt_r]))).intervalIntegrable_of_Icc (μ:=volume) (by linarith only [hρ'_lt_r]))
            have hnnL : 0 ≤ ∫ t in (s-r)..(s - ρ'), inner ℝ e₀ (dSign (ψs.eval t) (vb.eval t)) :=
              intervalIntegral.integral_nonneg (by linarith only [hρ'_lt_r]) fun t ht =>
                hnn t ⟨ht.1, ht.2.trans (by linarith only [hρ'_pos, hr_pos])⟩
            have hnnR : 0 ≤ ∫ t in (s + ρ')..(s+r), inner ℝ e₀ (dSign (ψs.eval t) (vb.eval t)) :=
              intervalIntegral.integral_nonneg (by linarith only [hρ'_lt_r]) fun t ht =>
                hnn t ⟨le_trans (by linarith only [hρ'_pos, hr_pos]) ht.1, ht.2⟩
            rw [intervalIntegral.integral_const, smul_eq_mul] at hlo_int
            linarith only [hlo_int, hsplit1, hsplit2, hnnL, hnnR,
              mul_pos (by linarith only [hρ'_pos] : (0 : ℝ) < (s + ρ')-(s - ρ'))
                (by linarith only [hpos_s] : 0 < inner ℝ e₀ (dSign (ψs.eval s) (vb.eval s))/2)]
          set α := -(inner ℝ e₀ (∫ t in (s-r)..(s+r), dSign (ψs.eval t) (vb.eval t)))⁻¹
          have hbad:=hno (s-r) (s+r) (vb.smul α) hc_p (by linarith) hd_l
            (fun t ht hnot => by rw [H1Per.smul_eval, hvb_supp t ht hnot, smul_zero])
          have hval : inner ℝ e₀ (∫ t in (s-r)..(s+r), dSign (ψs.eval t) ((vb.smul α).eval t)) = -1:=by
            have hlin : ∀ t, dSign (ψs.eval t) ((vb.smul α).eval t) = α • dSign (ψs.eval t) (vb.eval t):=fun t => by
              rw [H1Per.smul_eval]; ext j; simp only [dSign, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_right]; ring
            simp_rw [hlin]; rw [intervalIntegral.integral_smul, real_inner_smul_right]
            dsimp only [α]; rw [neg_mul, inv_mul_cancel₀ hint_pos.ne']
          exact hbad hval
        have he0_n : ‖e₀‖=1:=by
          rw [show e₀=‖w₀‖⁻¹ • w₀ from H1Per.signVec_of_ne_zero hw0_ne, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0_ne)]
        have he0_ne : e₀ ≠ 0:=norm_pos_iff.mp (by linarith)
        let sc : ℝ → ℝ:=fun s => inner ℝ e₀ (H1Per.signVec (ψs.eval s))
        have hcoeff : ∀ s ∈ Ioo 0 ℓ, H1Per.signVec (ψs.eval s)=sc s • e₀ ∧ |sc s| = 1:=fun s hs => by
          have hf0:=hpar s hs; dsimp only [forceTerm] at hf0
          have hsub0 : e₀-inner ℝ (H1Per.signVec (ψs.eval s)) e₀ • H1Per.signVec (ψs.eval s)=0 :=
            (smul_eq_zero.mp hf0).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (hnz s hs)))
          have heq : e₀=sc s • H1Per.signVec (ψs.eval s):=by
            have:=sub_eq_zero.mp hsub0; rwa [real_inner_comm] at this
          have hsn : ‖H1Per.signVec (ψs.eval s)‖=1:=by
            rw [H1Per.signVec_of_ne_zero (hnz s hs), norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hnz s hs))]
          have habs : |sc s| = 1:=by
            have:=congrArg norm heq; rwa [he0_n, norm_smul, Real.norm_eq_abs, hsn, mul_one, eq_comm] at this
          refine ⟨?_, habs⟩
          have hsc2 : sc s*sc s=1:=by have:=congrArg (· ^ 2) habs; simpa [sq, sq_abs] using this
          rw [heq, smul_smul, hsc2, one_smul]
        have hsc_cont : ContinuousOn sc (Ioo 0 ℓ):=fun s hs =>
          (continuousAt_const.inner (continuousAt_signVec ψs.eval_continuous.continuousAt (hnz s hs))).continuousWithinAt
        have hconst : ∀ s ∈ Ioo 0 ℓ, sc s=sc (ℓ / 2):=by
          have hmid : ℓ / 2 ∈ Ioo 0 ℓ:=⟨by linarith, by linarith⟩
          intro s hs; by_contra hne_sc
          have hpm : ∀ t ∈ Ioo 0 ℓ, sc t=1 ∨ sc t = -1:=fun t ht => (abs_eq one_pos.le).mp (hcoeff t ht).2
          have hsub : Icc (min s (ℓ / 2)) (max s (ℓ / 2)) ⊆ Ioo 0 ℓ :=
            fun x hx => ⟨lt_of_lt_of_le (lt_min hs.1 hmid.1) hx.1, lt_of_le_of_lt hx.2 (max_lt hs.2 hmid.2)⟩
          have hconn:=isPreconnected_Icc.image sc (hsc_cont.mono hsub)
          have h0_mem : (0 : ℝ) ∈ sc '' Icc (min s (ℓ / 2)) (max s (ℓ / 2)):=by
            rcases hpm s hs with h1 | h1 <;> rcases hpm (ℓ / 2) hmid with h2 | h2
            · exact absurd (h1.trans h2.symm) hne_sc
            · exact hconn.Icc_subset ⟨ℓ / 2, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩ ⟨s, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩ ⟨by linarith, by linarith⟩
            · exact hconn.Icc_subset ⟨s, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩ ⟨ℓ / 2, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩ ⟨by linarith, by linarith⟩
            · exact absurd (h1.trans h2.symm) hne_sc
          obtain ⟨t, ht, htz⟩:=h0_mem
          rcases hpm t (hsub ht) with h | h <;> linarith
        have hw_eq : w₀=(ℓ * sc (ℓ / 2)) • e₀:=by
          dsimp only [w₀]; rw [integral_of_le hℓ_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ s in Ioo 0 ℓ, H1Per.signVec (ψs.eval s) = ∫ _ in Ioo 0 ℓ, sc (ℓ / 2) • e₀ :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by rw [(hcoeff s hs).1, hconst s hs]
          rw [this, setIntegral_const, Real.volume_real_Ioo_of_le hℓ_pos.le, sub_zero, smul_smul]
        have hn:=congrArg norm hw_eq
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hℓ_pos,
          (hcoeff (ℓ / 2) ⟨by linarith, by linarith⟩).2, mul_one, he0_n, mul_one] at hn
        linarith
      obtain ⟨cs, ds, vs, hcs, hcsds, hds, hvs_supp, hvs_L1⟩:=hex_neg
      have hL1_imp : ∀ (c d : ℝ) (u : H1Per m), 0 < c → c < d → d < ℓ →
          (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → u.eval s=0) →
          inner ℝ e₀ (∫ s in c..d, dSign (ψs.eval s) (u.eval s)) < 0 → 0 ≤ L2 u:=by
        intro c d u hc hcd hd hu_supp hneg
        refine hvar_pos_dir c d u hc hcd hd hu_supp ?_
        obtain ⟨tm, htm, htm_min⟩:=isCompact_Icc.exists_isMinOn ⟨c, le_rfl, hcd.le⟩ ψs.eval_continuous.norm.continuousOn
        set r:=‖ψs.eval tm‖
        have hr_pos : 0 < r:=norm_pos_iff.mpr (hnz tm ⟨lt_of_lt_of_le hc htm.1, lt_of_le_of_lt htm.2 hd⟩)
        obtain ⟨Mu, hMu⟩:=isCompact_Icc.exists_bound_of_continuousOn u.eval_continuous.continuousOn
        set M:=max Mu 0+1
        set L1u:=inner ℝ e₀ (∫ s in c..d, dSign (ψs.eval s) (u.eval s))
        set Du:=∫ s in c..d, dSign (ψs.eval s) (u.eval s)
        set Ct:=(d-c)*(12/r ^ 2)*M ^ 2
        set δ:=min 1 (min (r/(2*M)) ((-(2*(2*π - ℓ)*L1u))/(2*(2*π - ℓ)*Ct+(‖Du‖+Ct) ^ 2+1)))
        have hδ_pos : 0 < δ:=lt_min zero_lt_one (lt_min (by positivity)
          (div_pos (by nlinarith only [hgap_pos, hneg]) (by positivity)))
        filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ⟨ht_pos, ht_lt⟩
        have ht1 : t ≤ 1:=(lt_of_lt_of_le ht_lt (min_le_left _ _)).le
        have ht_r : t < r/(2*M):=lt_of_lt_of_le ht_lt ((min_le_right _ _).trans (min_le_left _ _))
        have ht_sm2 : t ≤ (-(2*(2*π - ℓ)*L1u))/(2*(2*π - ℓ)*Ct+(‖Du‖+Ct) ^ 2+1) :=
          (lt_of_lt_of_le ht_lt ((min_le_right _ _).trans (min_le_right _ _))).le
        set rem:=(∫ s in c..d, (H1Per.signVec (ψs.eval s+t • u.eval s)-H1Per.signVec (ψs.eval s)))-t • Du
        have hrem_bd : ‖rem‖ ≤ Ct*t ^ 2:=by
          have hds_c : ContinuousOn (fun s => dSign (ψs.eval s) (u.eval s)) (Icc c d):=fun s hs =>
            (continuousAt_dSign ψs.eval_continuous.continuousAt u.eval_continuous.continuousAt
              (hnz s ⟨lt_of_lt_of_le hc hs.1, lt_of_le_of_lt hs.2 hd⟩)).continuousWithinAt
          have hcs1 : ContinuousOn (fun s => H1Per.signVec (ψs.eval s+t • u.eval s)-H1Per.signVec (ψs.eval s)) (Icc c d):=fun s hs => by
            have hM1 : ‖u.eval s‖ ≤ M:=((hMu s hs).trans (le_max_left Mu 0)).trans (by linarith)
            have hp : ‖t • u.eval s‖ ≤ r/2:=by
              rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
              calc t*‖u.eval s‖ ≤ (r/(2*M))*M:=mul_le_mul ht_r.le hM1 (norm_nonneg _) (by positivity)
                _=r/2:=by field_simp [(by positivity : (0 : ℝ) < M).ne']
            have hmin_s : r ≤ ‖ψs.eval s‖:=htm_min hs
            have hne1 : ψs.eval s+t • u.eval s ≠ 0:=by
              have:=norm_sub_norm_le (ψs.eval s) (-(t • u.eval s)); rw [sub_neg_eq_add, norm_neg] at this
              exact norm_pos_iff.mp (by linarith only [this, hmin_s, hp, hr_pos])
            have hc_sum : ContinuousAt (fun x => ψs.eval x+t • u.eval x) s :=
              ψs.eval_continuous.continuousAt.add (u.eval_continuous.continuousAt.const_smul t)
            exact ((continuousAt_signVec hc_sum hne1).sub
              (continuousAt_signVec ψs.eval_continuous.continuousAt (hnz s ⟨lt_of_lt_of_le hc hs.1, lt_of_le_of_lt hs.2 hd⟩))).continuousWithinAt
          have heq : rem = ∫ s in c..d, (H1Per.signVec (ψs.eval s+t • u.eval s)-H1Per.signVec (ψs.eval s)-dSign (ψs.eval s) (t • u.eval s)):=by
            dsimp only [rem, Du]
            have hsmul_d : t • Du = ∫ s in c..d, t • dSign (ψs.eval s) (u.eval s) :=
              (intervalIntegral.integral_smul t (fun s => dSign (ψs.eval s) (u.eval s))).symm
            have hsub_d : (∫ s in c..d, (H1Per.signVec (ψs.eval s+t • u.eval s)-H1Per.signVec (ψs.eval s))) -
                (∫ s in c..d, t • dSign (ψs.eval s) (u.eval s)) =
                ∫ s in c..d, ((H1Per.signVec (ψs.eval s+t • u.eval s)-H1Per.signVec (ψs.eval s)) -
                  t • dSign (ψs.eval s) (u.eval s)) :=
              (intervalIntegral.integral_sub (hcs1.intervalIntegrable_of_Icc (μ:=volume) hcd.le)
                ((hds_c.const_smul t).intervalIntegrable_of_Icc (μ:=volume) hcd.le)).symm
            rw [hsmul_d, hsub_d]
            refine integral_congr fun s _ => ?_
            congr 1; ext j; simp only [dSign, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, real_inner_smul_right]; ring
          rw [heq]
          have hbd:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=c) (b:=d) (C:=12/r ^ 2*(M*t) ^ 2) fun s hs => by
            rw [uIoc_of_le hcd.le] at hs; have hsI : s ∈ Icc c d:=⟨hs.1.le, hs.2⟩
            have hM1 : ‖u.eval s‖ ≤ M:=((hMu s hsI).trans (le_max_left Mu 0)).trans (by linarith)
            have hp : ‖t • u.eval s‖ ≤ M*t:=by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_comm]; exact mul_le_mul_of_nonneg_right hM1 ht_pos.le
            have hph : ‖t • u.eval s‖ ≤ r/2:=by
              rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
              calc t*‖u.eval s‖ ≤ (r/(2*M))*M:=mul_le_mul ht_r.le hM1 (norm_nonneg _) (by positivity)
                _=r/2:=by field_simp [(by positivity : (0 : ℝ) < M).ne']
            exact (norm_signVec_taylor_le hr_pos (htm_min hsI) hph).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp 2) (by positivity))
          rw [abs_of_pos (sub_pos.mpr hcd)] at hbd
          calc _ ≤ _:=hbd
            _=Ct*t ^ 2:=by dsimp only [Ct]; ring
        have hsq_le : ‖w₀+(t • Du+rem)‖ ^ 2 ≤ (2*π - ℓ) ^ 2:=by
          have h1 : ‖t • Du+rem‖ ≤ (‖Du‖+Ct)*t:=by
            calc ‖t • Du+rem‖ ≤ t*‖Du‖+Ct*t ^ 2:=(norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]; linarith [hrem_bd])
              _ ≤ t*‖Du‖+Ct*t:=by
                  have hCt_nn : 0 ≤ Ct:=by positivity
                  have ht_sq : t ^ 2 ≤ t:=by nlinarith only [ht_pos, ht1]
                  linarith only [mul_le_mul_of_nonneg_left ht_sq hCt_nn]
              _=(‖Du‖+Ct)*t:=by ring
          have hin : inner ℝ w₀ (t • Du+rem) ≤ t*(2*π - ℓ)*L1u+(2*π - ℓ)*Ct*t ^ 2:=by
            rw [inner_add_right, real_inner_smul_right, he0_eq, real_inner_smul_left]
            have hrm : inner ℝ ((2*π - ℓ) • e₀) rem ≤ (2*π - ℓ)*Ct*t ^ 2:=by
              have hle:=real_inner_le_norm ((2*π - ℓ) • e₀) rem
              have he0_n : ‖e₀‖=1:=by
                rw [show e₀=‖w₀‖⁻¹ • w₀ from H1Per.signVec_of_ne_zero hw0_ne, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0_ne)]
              rw [norm_smul, Real.norm_of_nonneg hgap_pos.le, he0_n, mul_one] at hle
              exact hle.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrem_bd hgap_pos.le)
            linarith [he0_eq]
          rw [norm_add_sq_real, hbd_eq]
          have hden_pos : 0 < 2*(2*π - ℓ)*Ct+(‖Du‖+Ct) ^ 2+1:=by positivity
          have hmul_t : (2*(2*π - ℓ)*Ct+(‖Du‖+Ct) ^ 2)*t ≤ -(2*(2*π - ℓ)*L1u):=by
            have hle_d:=(le_div_iff₀ hden_pos).mp ht_sm2
            linarith only [hle_d, ht_pos]
          have hquad : 2*(2*π - ℓ)*Ct*t ^ 2+((‖Du‖+Ct)*t) ^ 2 ≤ -(2*(2*π - ℓ)*L1u)*t:=by
            have:=mul_le_mul_of_nonneg_right hmul_t ht_pos.le
            linarith only [this]
          have h1_sq : ‖t • Du+rem‖ ^ 2 ≤ ((‖Du‖+Ct)*t) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          linarith only [hin, h1_sq, hquad]
        rw [show w₀ + ∫ s in c..d, (H1Per.signVec (ψs.eval s+t • u.eval s)-H1Per.signVec (ψs.eval s))=w₀+(t • Du+rem) by dsimp only [rem]; abel]
        nlinarith only [hsq_le, norm_nonneg (w₀+(t • Du+rem)), hgap_pos]
      set cmul : ℝ:=L2 vs
      have hcmul_nn : 0 ≤ cmul:=hL1_imp cs ds vs hcs hcsds hds hvs_supp (by linarith [hvs_L1])
      let μ : EuclideanSpace ℝ (Fin m) := -(cmul • e₀)
      have hvar_b2 : ∀ (c d : ℝ) (v : H1Per m), 0 < c → c < d → d < ℓ →
          (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c d → v.eval s=0) →
          L2 v=inner ℝ μ (∫ s in c..d, dSign (ψs.eval s) (v.eval s)):=by
        intro c d v hc hcd hd hv_supp
        set c':=min cs c; set d':=max ds d
        have hc'_pos : 0 < c':=lt_min hcs hc
        have hd'_lt : d' < ℓ:=max_lt hds hd
        have hc'_lt : c' < d':=lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hcsds (le_max_left _ _))
        have hlin_L2 : ∀ (a : ℝ) (u₁ u₂ : H1Per m), L2 (u₁.add (u₂.smul a))=L2 u₁+a*L2 u₂:=by
          intro a u₁ u₂; dsimp only [L2]
          have h1 : ∀ x, inner ℝ (ψs.g x) ((u₁.add (u₂.smul a)).g x)=inner ℝ (ψs.g x) (u₁.g x)+a*inner ℝ (ψs.g x) (u₂.g x) :=
            fun x => by
              change inner ℝ (ψs.g x) (u₁.g x+a • u₂.g x)=_
              rw [inner_add_right, real_inner_smul_right]
          have h2 : ∀ x, inner ℝ (ψs.eval x) ((u₁.add (u₂.smul a)).eval x)=inner ℝ (ψs.eval x) (u₁.eval x)+a*inner ℝ (ψs.eval x) (u₂.eval x) :=
            fun x => by rw [H1Per.add_eval, H1Per.smul_eval, inner_add_right, real_inner_smul_right]
          have hi1 : IntervalIntegrable (fun x => inner ℝ (ψs.g x) (u₁.g x)) volume 0 (2*π) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (memLp_inner_int ψs.hg_mem u₁.hg_mem)
          have hi2 : IntervalIntegrable (fun x => inner ℝ (ψs.g x) (u₂.g x)) volume 0 (2*π) :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr (memLp_inner_int ψs.hg_mem u₂.hg_mem)
          have hj1 : IntervalIntegrable (fun x => inner ℝ (ψs.eval x) (u₁.eval x)) volume 0 (2*π) :=
            (ψs.eval_continuous.inner u₁.eval_continuous).intervalIntegrable (μ:=volume) 0 (2*π)
          have hj2 : IntervalIntegrable (fun x => inner ℝ (ψs.eval x) (u₂.eval x)) volume 0 (2*π) :=
            (ψs.eval_continuous.inner u₂.eval_continuous).intervalIntegrable (μ:=volume) 0 (2*π)
          simp_rw [h1, h2]
          rw [intervalIntegral.integral_add hi1 (hi2.const_mul a), intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add hj1 (hj2.const_mul a), intervalIntegral.integral_const_mul]
          ring
        have hlin_L1 : ∀ (a : ℝ) (u₁ u₂ : H1Per m),
            (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c' d' → u₁.eval s=0) →
            (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c' d' → u₂.eval s=0) →
            inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) ((u₁.add (u₂.smul a)).eval s)) =
              inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) (u₁.eval s)) +
              a*inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) (u₂.eval s)):=by
          intro a u₁ u₂ _ _
          have hds_c : ∀ (u : H1Per m), ContinuousOn (fun s => dSign (ψs.eval s) (u.eval s)) (Icc c' d'):=fun u s hs =>
            (continuousAt_dSign ψs.eval_continuous.continuousAt u.eval_continuous.continuousAt
              (hnz s ⟨lt_of_lt_of_le hc'_pos hs.1, lt_of_le_of_lt hs.2 hd'_lt⟩)).continuousWithinAt
          have heq_f : ∀ s, dSign (ψs.eval s) ((u₁.add (u₂.smul a)).eval s) =
              dSign (ψs.eval s) (u₁.eval s)+a • dSign (ψs.eval s) (u₂.eval s):=fun s => by
            rw [H1Per.add_eval, H1Per.smul_eval]
            ext j; simp only [dSign, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_add_right, real_inner_smul_right]; ring
          simp_rw [heq_f]
          have hu1_i : IntervalIntegrable (fun s => dSign (ψs.eval s) (u₁.eval s)) volume c' d' :=
            (hds_c u₁).intervalIntegrable_of_Icc hc'_lt.le
          have hu2_i : IntervalIntegrable (fun s => a • dSign (ψs.eval s) (u₂.eval s)) volume c' d' :=
            ((hds_c u₂).const_smul a).intervalIntegrable_of_Icc hc'_lt.le
          rw [intervalIntegral.integral_add hu1_i hu2_i,
            intervalIntegral.integral_smul, inner_add_right, real_inner_smul_right]
        have hvs_ext : ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c' d' → vs.eval s=0:=fun s hs hnot =>
          hvs_supp s hs fun h => hnot ⟨lt_of_le_of_lt (min_le_left _ _) h.1, lt_of_lt_of_le h.2 (le_max_left _ _)⟩
        have hv_ext : ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c' d' → v.eval s=0:=fun s hs hnot =>
          hv_supp s hs fun h => hnot ⟨lt_of_le_of_lt (min_le_right _ _) h.1, lt_of_lt_of_le h.2 (le_max_right _ _)⟩
        have hI_ext : ∀ (a₁ b₁ : ℝ) (u : H1Per m), c' ≤ a₁ → a₁ < b₁ → b₁ ≤ d' →
            (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo a₁ b₁ → u.eval s=0) →
            ∫ s in c'..d', dSign (ψs.eval s) (u.eval s) = ∫ s in a₁..b₁, dSign (ψs.eval s) (u.eval s):=by
          intro a₁ b₁ u ha₁ hab₁ hb₁ hu_s
          have hds_c : ContinuousOn (fun s => dSign (ψs.eval s) (u.eval s)) (Icc c' d'):=fun s hs =>
            (continuousAt_dSign ψs.eval_continuous.continuousAt u.eval_continuous.continuousAt
              (hnz s ⟨lt_of_lt_of_le hc'_pos hs.1, lt_of_le_of_lt hs.2 hd'_lt⟩)).continuousWithinAt
          have hi : ∀ x y, c' ≤ x → x ≤ y → y ≤ d' → IntervalIntegrable (fun s => dSign (ψs.eval s) (u.eval s)) volume x y :=
            fun x y hx hxy hy => (hds_c.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy
          rw [← integral_add_adjacent_intervals (hi c' a₁ le_rfl ha₁ (hab₁.le.trans hb₁))
                (hi a₁ d' ha₁ (hab₁.le.trans hb₁) le_rfl),
              ← integral_add_adjacent_intervals (hi a₁ b₁ ha₁ hab₁.le hb₁)
                (hi b₁ d' (ha₁.trans hab₁.le) hb₁ le_rfl)]
          have hL0 : ∫ s in c'..a₁, dSign (ψs.eval s) (u.eval s)=0 :=
            (integral_congr fun s hs => by
              rw [uIcc_of_le ha₁] at hs
              rw [hu_s s ⟨hc'_pos.le.trans hs.1, (hs.2.trans (hab₁.le.trans hb₁)).trans (hd'_lt.le.trans hℓ_le)⟩
                (fun h => not_lt_of_ge hs.2 h.1)]; simp [dSign]).trans intervalIntegral.integral_zero
          have hR0 : ∫ s in b₁..d', dSign (ψs.eval s) (u.eval s)=0 :=
            (integral_congr fun s hs => by
              rw [uIcc_of_le hb₁] at hs
              rw [hu_s s ⟨(hc'_pos.le.trans (ha₁.trans hab₁.le)).trans hs.1, hs.2.trans (hd'_lt.le.trans hℓ_le)⟩
                (fun h => not_lt_of_ge hs.1 h.2)]; simp [dSign]).trans intervalIntegral.integral_zero
          rw [hL0, hR0, zero_add, add_zero]
        have hvs_I : inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) (vs.eval s)) = -1:=by
          rw [hI_ext cs ds vs (min_le_left _ _) hcsds (le_max_left _ _) hvs_supp, hvs_L1]
        have hge : ∀ (w : H1Per m), (∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c' d' → w.eval s=0) →
            0 ≤ L2 w+cmul*inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) (w.eval s)):=by
          intro w hw_s
          set L1w:=inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) (w.eval s))
          have hε_ineq : ∀ ε : ℝ, 0 < ε → 0 ≤ L2 w+(L1w + ε)*cmul:=fun ε hε => by
            have hneg_e : inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) ((w.add (vs.smul (L1w + ε))).eval s)) < 0:=by
              rw [hlin_L1 (L1w + ε) w vs hw_s hvs_ext, hvs_I]; linarith
            have hsupp_e : ∀ s ∈ Icc (0 : ℝ) (2*π), s ∉ Ioo c' d' → (w.add (vs.smul (L1w + ε))).eval s=0 :=
              fun s hs hnot => by rw [H1Per.add_eval, H1Per.smul_eval, hw_s s hs hnot, hvs_ext s hs hnot, smul_zero, add_zero]
            have hnn:=hL1_imp c' d' (w.add (vs.smul (L1w + ε))) hc'_pos hc'_lt hd'_lt hsupp_e hneg_e
            rwa [hlin_L2 (L1w + ε) w vs] at hnn
          have hlim : Tendsto (fun k : ℕ => L2 w+(L1w+1/((k : ℝ)+1))*cmul) atTop (𝓝 (L2 w+cmul*L1w)):=by
            have h1 : Tendsto (fun k : ℕ => L1w+1/((k : ℝ)+1)) atTop (𝓝 (L1w+0)) :=
              (tendsto_const_nhds (x:=L1w)).add tendsto_one_div_add_atTop_nhds_zero_nat
            simpa [mul_comm, add_zero] using (h1.mul_const cmul).const_add (L2 w)
          exact ge_of_tendsto hlim (Eventually.of_forall fun k => hε_ineq (1/((k : ℝ)+1)) (by positivity))
        have hpos_v:=hge v hv_ext
        have hneg_v:=hge (v.smul (-1)) (fun s hs hnot => by rw [H1Per.smul_eval, hv_ext s hs hnot, smul_zero])
        have hL2_neg : L2 (v.smul (-1)) = -L2 v:=by
          dsimp only [L2]
          have h1 : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) ((v.smul (-1)).g s) =
              -(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.g s) (v.g s)):=by
            have : ∀ s, inner ℝ (ψs.g s) ((v.smul (-1)).g s) = -inner ℝ (ψs.g s) (v.g s):=fun s => by
              change inner ℝ (ψs.g s) ((-1 : ℝ) • v.g s)=_; rw [real_inner_smul_right]; ring
            simp_rw [this, intervalIntegral.integral_neg]
          have h2 : ∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) ((v.smul (-1)).eval s) =
              -(∫ s in (0 : ℝ)..2*π, inner ℝ (ψs.eval s) (v.eval s)):=by
            have : ∀ s, inner ℝ (ψs.eval s) ((v.smul (-1)).eval s) = -inner ℝ (ψs.eval s) (v.eval s):=fun s => by
              rw [H1Per.smul_eval, real_inner_smul_right]; ring
            simp_rw [this, intervalIntegral.integral_neg]
          rw [h1, h2]; ring
        have hL1_neg : inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) ((v.smul (-1)).eval s)) =
            -(inner ℝ e₀ (∫ s in c'..d', dSign (ψs.eval s) (v.eval s))):=by
          have : ∀ s, dSign (ψs.eval s) ((v.smul (-1)).eval s) = -(dSign (ψs.eval s) (v.eval s)):=fun s => by
            rw [H1Per.smul_eval, neg_one_smul]
            ext j; simp only [dSign, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_neg_right]; ring
          simp_rw [this, intervalIntegral.integral_neg, inner_neg_right]
        rw [hL2_neg, hL1_neg] at hneg_v
        rw [hI_ext c d v (min_le_right _ _) hcd (le_max_right _ _) hv_supp] at hpos_v hneg_v
        dsimp only [μ]; rw [inner_neg_left, real_inner_smul_left]; linarith
      have hcmul_ne : cmul ≠ 0:=by
        intro hc0
        have hμ0 : μ = 0:=by simp [μ, hc0]
        obtain ⟨ψ', hd1, hd2⟩:=el_regularity_Ioo le_rfl hℓ_pos hℓ_le hnz hvar_b2
        exact el_zero_force_dirichlet hℓ_gt hℓ_le hpos hlt ψs.eval_continuous.continuousOn
          hψ0 (hzero ℓ ⟨le_rfl, hℓ_le⟩) hd1 (fun s hs => by simpa [hμ0, forceTerm] using hd2 s hs) hnz hw₀_bd
      exact hfinish μ hvar_b2 (by
        rw [he0_eq]
        have hcp : 0 < cmul:=lt_of_le_of_ne hcmul_nn (Ne.symm hcmul_ne)
        have he0_n : ‖e₀‖=1:=by
          rw [show e₀=‖w₀‖⁻¹ • w₀ from H1Per.signVec_of_ne_zero hw0_ne, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0_ne)]
        dsimp only [μ]
        rw [H1Per.signVec_of_ne_zero (neg_ne_zero.mpr (smul_ne_zero hcp.ne' (norm_pos_iff.mp (by linarith)))),
          norm_neg, norm_smul, Real.norm_of_nonneg hcp.le, he0_n, mul_one,
          smul_neg, smul_smul, inv_mul_cancel₀ hcp.ne', one_smul, neg_smul, smul_neg, neg_neg])
end ELTheorems
section PlanarityA
noncomputable def reflectVec {m : ℕ} (n v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  v-(2*inner ℝ n v) • n
lemma reflectVec_invol {m : ℕ} {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖=1) (v : EuclideanSpace ℝ (Fin m)) :
    reflectVec n (reflectVec n v)=v:=by
  dsimp only [reflectVec]
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  rw [show 2*(inner ℝ n v-2*inner ℝ n v) = -(2*inner ℝ n v) by ring, neg_smul, sub_neg_eq_add, sub_add_cancel]
lemma reflectVec_norm {m : ℕ} {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖=1) (v : EuclideanSpace ℝ (Fin m)) :
    ‖reflectVec n v‖=‖v‖:=by
  have hsq : ‖reflectVec n v‖ ^ 2=‖v‖ ^ 2:=by
    dsimp only [reflectVec]
    rw [norm_sub_sq_real, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_comm v n]; ring
  nlinarith [norm_nonneg (reflectVec n v), norm_nonneg v]
lemma reflectVec_add {m : ℕ} (n u v : EuclideanSpace ℝ (Fin m)) :
    reflectVec n (u+v)=reflectVec n u+reflectVec n v:=by
  dsimp only [reflectVec]; rw [inner_add_right, mul_add, add_smul]; abel
lemma reflectVec_smul {m : ℕ} (n : EuclideanSpace ℝ (Fin m)) (a : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    reflectVec n (a • v)=a • reflectVec n v:=by
  dsimp only [reflectVec]; rw [real_inner_smul_right, smul_sub, smul_smul]; congr 1; congr 1; ring
lemma reflectVec_signVec {m : ℕ} {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖=1) (v : EuclideanSpace ℝ (Fin m)) :
    reflectVec n (H1Per.signVec v)=H1Per.signVec (reflectVec n v):=by
  unfold H1Per.signVec
  by_cases hv : v=0
  · simp [hv, reflectVec]
  · have hrv : reflectVec n v ≠ 0:=fun h => hv (by rw [← reflectVec_invol hn v, h]; simp [reflectVec])
    simp only [hv, hrv, ↓reduceIte, reflectVec_smul, reflectVec_norm hn]
lemma reflectVec_eq_self_iff {m : ℕ} {n v : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖=1) :
    reflectVec n v=v ↔ inner ℝ n v=0:=by
  dsimp only [reflectVec]
  rw [sub_eq_self, smul_eq_zero]
  have hne : n ≠ 0:=norm_pos_iff.mp (by linarith)
  simp [hne]
noncomputable def reflectCLM {m : ℕ} (n : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun:=reflectVec n
      map_add':=reflectVec_add n
      map_smul':=fun a v => by simp [reflectVec_smul] }
lemma reflect_minimizer_orth {m : ℕ} (hm : 1 ≤ m) {L : ℝ} (hL_gt : π < L) (hL_le : L ≤ 2*π)
    {ψs : H1Per m} (hadm : ψs.Admissible) (hlt : ψs.energy < 1) (hpos : 0 < ψs.energy)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    {μ : EuclideanSpace ℝ (Fin m)} {ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd1 : ∀ s ∈ Ioo 0 L, HasDerivAt ψs.eval (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo 0 L, HasDerivAt ψ' (-(ψs.energy • ψs.eval s)-forceTerm μ (ψs.eval s)) s)
    (hnz : ∀ s ∈ Ioo 0 L, ψs.eval s ≠ 0)
    (hzero : ∀ s ∈ Icc L (2*π), ψs.eval s=0)
    (hψ0 : L < 2*π → ψs.eval 0=0)
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hum : AEStronglyMeasurable u (volume.restrict (Ioc (0 : ℝ) (2*π))))
    (hubd : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ‖u s‖ ≤ 1)
    (husgn : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) (2*π))), ψs.eval s ≠ 0 → u s=H1Per.signVec (ψs.eval s))
    (huint : ∫ s in (0 : ℝ)..2*π, u s=0)
    {n : EuclideanSpace ℝ (Fin m)} (hn : ‖n‖=1)
    {a b s₁ : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb2 : b ≤ 2*π)
    (hs₁_mem : s₁ ∈ Ioo 0 L)
    (hs₁_end : s₁=a ∨ s₁=b)
    (hψa : inner ℝ n (ψs.eval a)=0)
    (hψb : inner ℝ n (ψs.eval b)=0)
    (hchord : inner ℝ n (∫ s in a..b, u s)=0) :
    (∀ s ∈ Ioo 0 L, inner ℝ n (ψs.eval s)=0) ∧ inner ℝ n μ = 0:=by
  have h2pi:=Real.two_pi_pos
  have hL_pos : 0 < L:=lt_trans Real.pi_pos hL_gt
  classical
  let g0 : ℝ → EuclideanSpace ℝ (Fin m):=fun s => if s ∈ Ioo a b then reflectVec n (ψs.g s) else ψs.g s
  let gR : ℝ → EuclideanSpace ℝ (Fin m):=perWrap g0
  have hg0_mem : MemLp g0 2 (volume.restrict (Ioc 0 (2*π))):=by
    have heq : g0=Set.indicator (Ioo a b) (fun s => reflectCLM n (ψs.g s))+Set.indicator (Ioo a b)ᶜ ψs.g:=by
      ext s; dsimp only [g0]; by_cases hs : s ∈ Ioo a b <;> simp [reflectCLM, hs, Set.indicator]
    rw [heq]
    exact ((clm_comp_memLp (reflectCLM n) ψs.hg_mem).indicator isOpen_Ioo.measurableSet).add
      (ψs.hg_mem.indicator isOpen_Ioo.measurableSet.compl)
  have hgR_mem : MemLp gR 2 (volume.restrict (Ioc 0 (2*π))) :=
    hg0_mem.ae_eq (perWrap_ae_eq g0).symm
  have hprim : ∀ s ∈ Icc (0 : ℝ) (2*π),
      ψs.eval 0 + ∫ t in (0 : ℝ)..s, gR t=if s ∈ Ioo a b then reflectVec n (ψs.eval s) else ψs.eval s:=by
    intro s hs
    have heq_g : ∫ t in (0 : ℝ)..s, gR t = ∫ t in (0 : ℝ)..s, g0 t:=by
      rw [integral_of_le hs.1, integral_of_le hs.1]
      exact MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl) (perWrap_ae_eq g0))
    rw [heq_g]
    have hi : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 2*π → IntervalIntegrable g0 volume x y:=fun x y hx hxy hy =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (IntegrableOn.mono_set (hg0_mem.integrable one_le_two) (Ioc_subset_Ioc hx hy))
    have hRa : reflectVec n (ψs.eval a) = ψs.eval a:=(reflectVec_eq_self_iff hn).mpr hψa
    have hRb : reflectVec n (ψs.eval b) = ψs.eval b:=(reflectVec_eq_self_iff hn).mpr hψb
    by_cases h1 : s ≤ a
    · have hnot : s ∉ Ioo a b:=fun h => not_lt_of_ge h1 h.1
      rw [if_neg hnot]
      have : ∫ t in (0 : ℝ)..s, g0 t = ∫ t in (0 : ℝ)..s, ψs.g t :=
        integral_congr fun t ht => by
          rw [uIcc_of_le hs.1] at ht
          dsimp only [g0]; rw [if_neg (fun h => by linarith [ht.2, h.1, h1])]
      rw [this]
      have hsub:=ψs.eval_sub 0 s
      exact (eq_add_of_sub_eq' hsub).symm
    · push_neg at h1
      by_cases h2 : s < b
      · have hin : s ∈ Ioo a b:=⟨h1, h2⟩
        rw [if_pos hin, ← integral_add_adjacent_intervals (hi 0 a le_rfl ha0 (hab.le.trans hb2)) (hi a s ha0 h1.le hs.2)]
        have hL : ∫ t in (0 : ℝ)..a, g0 t = ∫ t in (0 : ℝ)..a, ψs.g t :=
          integral_congr fun t ht => by
            rw [uIcc_of_le ha0] at ht
            dsimp only [g0]; rw [if_neg (fun h => not_lt_of_ge ht.2 h.1)]
        have hM : ∫ t in a..s, g0 t=reflectVec n (∫ t in a..s, ψs.g t):=by
          rw [integral_of_le h1.le, integral_of_le h1.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo a s, g0 t = ∫ t in Ioo a s, reflectCLM n (ψs.g t) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_pos ⟨ht.1, ht.2.trans h2⟩]; rfl
          rw [this, (reflectCLM n).integral_comp_comm ((ψs.hg_int_Ioc.mono_set (Ioc_subset_Ioc ha0 hs.2)).mono_set Ioo_subset_Ioc_self)]; rfl
        rw [hL, hM, ← ψs.eval_sub 0 a, ← ψs.eval_sub a s]
        have : reflectVec n (ψs.eval s - ψs.eval a)=reflectVec n (ψs.eval s)-reflectVec n (ψs.eval a):=by
          dsimp only [reflectVec]; rw [inner_sub_right, mul_sub, sub_smul]; abel
        rw [this, hRa]; abel
      · push_neg at h2
        have hnot : s ∉ Ioo a b:=fun h => not_lt_of_ge h2 h.2
        rw [if_neg hnot,
          ← integral_add_adjacent_intervals (hi 0 a le_rfl ha0 (hab.le.trans hb2)) (hi a s ha0 (hab.le.trans h2) hs.2),
          ← integral_add_adjacent_intervals (hi a b ha0 hab.le hb2) (hi b s (ha0.trans hab.le) h2 hs.2)]
        have hL : ∫ t in (0 : ℝ)..a, g0 t = ∫ t in (0 : ℝ)..a, ψs.g t :=
          integral_congr fun t ht => by
            rw [uIcc_of_le ha0] at ht
            dsimp only [g0]; rw [if_neg (fun h => not_lt_of_ge ht.2 h.1)]
        have hM : ∫ t in a..b, g0 t=reflectVec n (∫ t in a..b, ψs.g t):=by
          rw [integral_of_le hab.le, integral_of_le hab.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo a b, g0 t = ∫ t in Ioo a b, reflectCLM n (ψs.g t) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_pos ht]; rfl
          rw [this, (reflectCLM n).integral_comp_comm ((ψs.hg_int_Ioc.mono_set (Ioc_subset_Ioc ha0 hb2)).mono_set Ioo_subset_Ioc_self)]; rfl
        have hR : ∫ t in b..s, g0 t = ∫ t in b..s, ψs.g t :=
          integral_congr fun t ht => by
            rw [uIcc_of_le h2] at ht
            dsimp only [g0]; rw [if_neg (fun h => not_lt_of_ge ht.1 h.2)]
        rw [hL, hM, hR, ← ψs.eval_sub 0 a, ← ψs.eval_sub a b, ← ψs.eval_sub b s]
        have : reflectVec n (ψs.eval b - ψs.eval a)=reflectVec n (ψs.eval b)-reflectVec n (ψs.eval a):=by
          dsimp only [reflectVec]; rw [inner_sub_right, mul_sub, sub_smul]; abel
        rw [this, hRa, hRb]; abel
  let ψR : H1Per m :=
    { ψ₀:=ψs.eval 0
      g:=gR
      hg_per:=perWrap_periodic g0
      hg_mem:=hgR_mem
      hmean:=by
        have h:=hprim (2*π) ⟨h2pi.le, le_rfl⟩
        rw [if_neg (fun hn' => not_lt_of_ge hb2 hn'.2), show ψs.eval (2*π) = ψs.eval 0 by simpa using ψs.eval_periodic 0] at h
        exact add_left_cancel (h.trans (add_zero _).symm) }
  have hψR_eval : ∀ s ∈ Icc (0 : ℝ) (2*π),
      ψR.eval s=if s ∈ Ioo a b then reflectVec n (ψs.eval s) else ψs.eval s:=hprim
  have hψR_mass : ψR.mass=1:=by
    rw [← hadm.1]; dsimp only [H1Per.mass]
    refine integral_congr fun s hs => ?_
    rw [uIcc_of_le h2pi.le] at hs; rw [hψR_eval s hs]; split_ifs <;> simp [reflectVec_norm hn]
  have hψR_energy : ψR.energy = ψs.energy:=by
    dsimp only [H1Per.energy]
    rw [integral_of_le h2pi.le, integral_of_le h2pi.le]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [perWrap_ae_eq g0] with s hs
    rw [show ψR.g s=g0 s from hs]; dsimp only [g0]; split_ifs <;> simp [reflectVec_norm hn]
  let uR : ℝ → EuclideanSpace ℝ (Fin m):=fun s => if s ∈ Ioo a b then reflectVec n (u s) else u s
  have hψR_adm : ψR.Admissible:=by
    refine ⟨hψR_mass, uR, ?_, ?_, ?_, ?_⟩
    · have heq : uR=Set.indicator (Ioo a b) (fun s => reflectCLM n (u s))+Set.indicator (Ioo a b)ᶜ u:=by
        funext s; dsimp only [uR, Pi.add_apply]; by_cases hs : s ∈ Ioo a b
        · rw [if_pos hs, Set.indicator_of_mem hs, Set.indicator_of_notMem (by simp [hs]), add_zero]; rfl
        · rw [if_neg hs, Set.indicator_of_notMem hs, Set.indicator_of_mem (by simp [hs]), zero_add]
      rw [heq]
      exact (((reflectCLM n).continuous.comp_aestronglyMeasurable hum).indicator isOpen_Ioo.measurableSet).add
        (hum.indicator isOpen_Ioo.measurableSet.compl)
    · filter_upwards [hubd] with s hb; dsimp only [uR]; split_ifs <;> [rwa [reflectVec_norm hn]; exact hb]
    · filter_upwards [husgn, ae_restrict_mem measurableSet_Ioc] with s hs hsm hne
      rw [hψR_eval s (Ioc_subset_Icc_self hsm)] at hne ⊢
      dsimp only [uR]; split_ifs at hne ⊢ with hin
      · have hvs : ψs.eval s ≠ 0:=fun hz => hne (by simp [hz, reflectVec])
        rw [hs hvs, reflectVec_signVec hn]
      · exact hs hne
    · have hu_int : IntervalIntegrable u volume 0 (2*π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((MemLp.of_bound hum 1 hubd).integrable one_le_two)
      have hdiff : ∫ s in (0 : ℝ)..2*π, (uR s-u s)=0:=by
        rw [integral_of_le h2pi.le]
        have heq_f : (fun s => uR s-u s)=Set.indicator (Ioo a b) (fun s => (-(2*inner ℝ n (u s))) • n):=by
          funext s; dsimp only [uR]; by_cases hs : s ∈ Ioo a b
          · rw [if_pos hs, Set.indicator_of_mem hs]; dsimp only [reflectVec]; rw [neg_smul]; abel
          · rw [if_neg hs, Set.indicator_of_notMem hs, sub_self]
        rw [heq_f, MeasureTheory.integral_indicator isOpen_Ioo.measurableSet,
          Measure.restrict_restrict isOpen_Ioo.measurableSet,
          inter_eq_self_of_subset_left (show Ioo a b ⊆ Ioc 0 (2*π) from fun s hs => ⟨lt_of_le_of_lt ha0 hs.1, hs.2.le.trans hb2⟩),
          _root_.integral_smul_const, MeasureTheory.integral_neg, MeasureTheory.integral_const_mul]
        have hclm:=(innerSL ℝ n).integral_comp_comm (IntegrableOn.mono_set (show IntegrableOn u (Ioc 0 (2*π)) volume from (MemLp.of_bound hum 1 hubd).integrable one_le_two)
          (show Ioo a b ⊆ Ioc 0 (2*π) from fun s hs => ⟨lt_of_le_of_lt ha0 hs.1, hs.2.le.trans hb2⟩))
        have hin0 : ∫ s in Ioo a b, inner ℝ n (u s)=0:=by
          rw [show ∫ s in Ioo a b, inner ℝ n (u s)=inner ℝ n (∫ s in Ioo a b, u s) by simpa [innerSL_apply_apply] using hclm,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le hab.le, hchord]
        rw [hin0, mul_zero, neg_zero, zero_smul]
      have huR_m : AEStronglyMeasurable uR (volume.restrict (Ioc 0 (2*π))):=by
        have heq : uR=Set.indicator (Ioo a b) (fun s => reflectCLM n (u s))+Set.indicator (Ioo a b)ᶜ u:=by
          funext s; by_cases hs : s ∈ Ioo a b
          · simp only [uR, if_pos hs, Pi.add_apply, Set.indicator_of_mem hs, Set.indicator_of_notMem (show s ∉ (Ioo a b)ᶜ from not_not.mpr hs), add_zero]; rfl
          · simp only [uR, if_neg hs, Pi.add_apply, Set.indicator_of_notMem hs, Set.indicator_of_mem (show s ∈ (Ioo a b)ᶜ from hs), zero_add]
        rw [heq]
        exact (((reflectCLM n).continuous.comp_aestronglyMeasurable hum).indicator isOpen_Ioo.measurableSet).add
          (hum.indicator isOpen_Ioo.measurableSet.compl)
      have huR_int : IntervalIntegrable uR volume 0 (2*π) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr
          ((MemLp.of_bound huR_m 1 (hubd.mono fun s hb => by dsimp only [uR]; split_ifs <;> [rwa [reflectVec_norm hn]; exact hb])).integrable one_le_two)
      have : ∫ s in (0 : ℝ)..2*π, uR s=(∫ s in (0 : ℝ)..2*π, (uR s-u s)) + ∫ s in (0 : ℝ)..2*π, u s:=by
        rw [← intervalIntegral.integral_add (huR_int.sub hu_int) hu_int]
        exact integral_congr fun s _ => by abel
      rw [this, hdiff, huint, add_zero]
  have hψR_min : ∀ ψ : H1Per m, ψ.Admissible → ψR.energy ≤ ψ.energy:=fun ψ hψ => hψR_energy.symm ▸ hmin ψ hψ
  have hψR_nz : ∀ s ∈ Ioo 0 L, ψR.eval s ≠ 0:=fun s hs => by
    rw [hψR_eval s ⟨hs.1.le, hs.2.le.trans hL_le⟩]
    split_ifs
    · exact fun hz => hnz s hs (by rw [← reflectVec_invol hn (ψs.eval s), hz]; simp [reflectVec])
    · exact hnz s hs
  have hψR_C2 : ∃ (μR : EuclideanSpace ℝ (Fin m)) (ψR' : ℝ → EuclideanSpace ℝ (Fin m)),
      (∀ s ∈ Ioo 0 L, HasDerivAt ψR.eval (ψR' s) s) ∧
      (∀ s ∈ Ioo 0 L, HasDerivAt ψR' (-(ψs.energy • ψR.eval s)-forceTerm μR (ψR.eval s)) s):=by
    have hψR_zero : ∀ s ∈ Icc L (2*π), ψR.eval s=0:=fun s hs => by
      rw [hψR_eval s ⟨hL_pos.le.trans hs.1, hs.2⟩, hzero s hs]; split_ifs <;> simp [reflectVec]
    have hψR_0 : ψR.eval 0=0:=by
      by_cases hltL : L < 2*π
      · rw [hψR_eval 0 ⟨le_rfl, h2pi.le⟩, if_neg (fun h => not_lt_of_ge ha0 h.1)]; exact hψ0 hltL
      · have h:=hzero (2*π) ⟨hL_le, le_rfl⟩
        have hp : ψs.eval (2*π) = ψs.eval 0:=by simpa using ψs.eval_periodic 0
        rw [hψR_eval 0 ⟨le_rfl, h2pi.le⟩, if_neg (fun h' => not_lt_of_ge ha0 h'.1), ← hp, h]
    obtain ⟨μR, ψR', _, _, h1, h2, _, _⟩:=el_caseB_interval hm hL_gt hL_le hψR_adm (hψR_energy ▸ hlt) (hψR_energy ▸ hpos) hψR_min hψR_nz hψR_zero hψR_0
    exact ⟨μR, ψR', h1, fun s hs => hψR_energy ▸ h2 s hs⟩
  obtain ⟨μR, ψR', hRd1, hRd2⟩:=hψR_C2
  have h1_side : (∀ᶠ s in 𝓝[<] s₁, ψR.eval s = ψs.eval s) ∧ (∀ᶠ s in 𝓝[>] s₁, ψR.eval s=reflectVec n (ψs.eval s)) ∨
      (∀ᶠ s in 𝓝[<] s₁, ψR.eval s=reflectVec n (ψs.eval s)) ∧ (∀ᶠ s in 𝓝[>] s₁, ψR.eval s = ψs.eval s):=by
    rcases hs₁_end with rfl | rfl
    · refine Or.inl ⟨?_, ?_⟩
      · filter_upwards [Ioo_mem_nhdsLT hs₁_mem.1] with s hs
        rw [hψR_eval s ⟨hs.1.le, (hs.2.le.trans hs₁_mem.2.le).trans hL_le⟩, if_neg (fun h => not_lt_of_ge hs.2.le h.1)]
      · filter_upwards [Ioo_mem_nhdsGT (lt_min hab hs₁_mem.2)] with s hs
        rw [hψR_eval s ⟨(ha0.trans hs.1.le), (hs.2.le.trans (min_le_right _ _)).trans hL_le⟩,
          if_pos ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩]
    · refine Or.inr ⟨?_, ?_⟩
      · filter_upwards [Ioo_mem_nhdsLT (max_lt hab hs₁_mem.1 : max a 0 < s₁)] with s hs
        rw [hψR_eval s ⟨(le_max_right a 0).trans hs.1.le, hs.2.le.trans hb2⟩,
          if_pos ⟨lt_of_le_of_lt (le_max_left a 0) hs.1, hs.2⟩]
      · filter_upwards [Ioo_mem_nhdsGT hs₁_mem.2] with s hs
        rw [hψR_eval s ⟨(hs₁_mem.1.le.trans hs.1.le), hs.2.le.trans hL_le⟩, if_neg (fun h => not_lt_of_ge hs.1.le h.2)]
  have hmatch : ψ' s₁=reflectVec n (ψ' s₁) ∧
      -(ψs.energy • ψs.eval s₁)-forceTerm μ (ψs.eval s₁) =
        reflectVec n (-(ψs.energy • ψs.eval s₁)-forceTerm μ (ψs.eval s₁)):=by
    have hside_eq : ∀ (S : Set ℝ) (hSo : IsOpen S) [(𝓝[S] s₁).NeBot]
        (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)),
        (∀ᶠ s in 𝓝[S] s₁, s ∈ Ioo 0 L ∧ s ≠ s₁ ∧ ψR.eval s=T (ψs.eval s)) →
        (ψR' s₁=T (ψ' s₁)) ∧
        (-(ψs.energy • ψR.eval s₁)-forceTerm μR (ψR.eval s₁) =
          T (-(ψs.energy • ψs.eval s₁)-forceTerm μ (ψs.eval s₁))):=by
      intro S hSo _ T hev
      have hψs1_eq : ψR.eval s₁=T (ψs.eval s₁):=by
        have hl1 : Tendsto ψR.eval (𝓝[S] s₁) (𝓝 (ψR.eval s₁)) :=
          (hRd1 s₁ hs₁_mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hl2 : Tendsto (fun s => T (ψs.eval s)) (𝓝[S] s₁) (𝓝 (T (ψs.eval s₁))) :=
          (T.continuous.continuousAt.comp (hd1 s₁ hs₁_mem).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
        exact tendsto_nhds_unique hl1 (hl2.congr' (hev.mono fun s h => h.2.2.symm))
      have hTd : HasDerivAt (fun s => T (ψs.eval s)) (T (ψ' s₁)) s₁:=T.hasFDerivAt.comp_hasDerivAt s₁ (hd1 s₁ hs₁_mem)
      have hTd2 : HasDerivAt (fun s => T (ψ' s)) (T (-(ψs.energy • ψs.eval s₁)-forceTerm μ (ψs.eval s₁))) s₁ :=
        T.hasFDerivAt.comp_hasDerivAt s₁ (hd2 s₁ hs₁_mem)
      have hev_ne : 𝓝[S] s₁ ≤ 𝓝[≠] s₁:=le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hev.mono fun s h => h.2.1))
      have hlimR : Tendsto (fun s => (s-s₁)⁻¹ • (ψR.eval s - ψR.eval s₁)) (𝓝[S] s₁) (𝓝 (ψR' s₁)) :=
        (hasDerivAt_iff_tendsto_slope.mp (hRd1 s₁ hs₁_mem)).mono_left hev_ne
      have hlimT : Tendsto (fun s => (s-s₁)⁻¹ • (T (ψs.eval s)-T (ψs.eval s₁))) (𝓝[S] s₁) (𝓝 (T (ψ' s₁))) :=
        (hasDerivAt_iff_tendsto_slope.mp hTd).mono_left hev_ne
      have heq1 : ψR' s₁=T (ψ' s₁):=tendsto_nhds_unique hlimR
        (hlimT.congr' (hev.mono fun s h => by simp [slope_def_module, h.2.2, hψs1_eq]))
      have hev' : ∀ᶠ s in 𝓝[S] s₁, ψR' s=T (ψ' s):=by
        obtain ⟨U, hU_mem, hU_sub⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
        obtain ⟨V, hV_sub, hVo, hV_mem⟩:=mem_nhds_iff.mp hU_mem
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hV_mem), self_mem_nhdsWithin] with s hsV hsS
        have hs_in : s ∈ Ioo 0 L:=(hU_sub ⟨hV_sub hsV, hsS⟩).1
        have hloc : ψR.eval =ᶠ[𝓝 s] fun t => T (ψs.eval t) :=
          eventually_of_mem ((hVo.inter hSo).mem_nhds ⟨hsV, hsS⟩) fun t ht => (hU_sub ⟨hV_sub ht.1, ht.2⟩).2.2
        exact (hRd1 s hs_in).unique ((T.hasFDerivAt.comp_hasDerivAt s (hd1 s hs_in)).congr_of_eventuallyEq hloc)
      have hlimR2 : Tendsto (fun s => (s-s₁)⁻¹ • (ψR' s - ψR' s₁)) (𝓝[S] s₁)
          (𝓝 (-(ψs.energy • ψR.eval s₁)-forceTerm μR (ψR.eval s₁))) :=
        (hasDerivAt_iff_tendsto_slope.mp (hRd2 s₁ hs₁_mem)).mono_left hev_ne
      have hlimT2 : Tendsto (fun s => (s-s₁)⁻¹ • (T (ψ' s)-T (ψ' s₁))) (𝓝[S] s₁)
          (𝓝 (T (-(ψs.energy • ψs.eval s₁)-forceTerm μ (ψs.eval s₁)))) :=
        (hasDerivAt_iff_tendsto_slope.mp hTd2).mono_left hev_ne
      have heq2:=tendsto_nhds_unique hlimR2
        (hlimT2.congr' (hev'.mono fun s h => by simp [slope_def_module, h, heq1]))
      exact ⟨heq1, heq2⟩
    rcases h1_side with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · have h1:=hside_eq (Iio s₁) isOpen_Iio (ContinuousLinearMap.id ℝ _)
        (by filter_upwards [hL, Ioo_mem_nhdsLT hs₁_mem.1] with s hs hi; exact ⟨⟨hi.1, hi.2.trans hs₁_mem.2⟩, hi.2.ne, hs⟩)
      have h2:=hside_eq (Ioi s₁) isOpen_Ioi (reflectCLM n)
        (by filter_upwards [hR, Ioo_mem_nhdsGT hs₁_mem.2] with s hs hi; exact ⟨⟨hs₁_mem.1.trans hi.1, hi.2⟩, hi.1.ne', hs⟩)
      exact ⟨h1.1.symm.trans h2.1, by
        have hψ_eq : ψR.eval s₁ = ψs.eval s₁:=by
          rw [hψR_eval s₁ ⟨hs₁_mem.1.le, hs₁_mem.2.le.trans hL_le⟩]
          split_ifs <;> [exact (reflectVec_eq_self_iff hn).mpr (by rcases hs₁_end with rfl | rfl <;> assumption); rfl]
        rw [hψ_eq] at h1 h2; exact h1.2.symm.trans h2.2⟩
    · have h1:=hside_eq (Iio s₁) isOpen_Iio (reflectCLM n)
        (by filter_upwards [hL, Ioo_mem_nhdsLT hs₁_mem.1] with s hs hi; exact ⟨⟨hi.1, hi.2.trans hs₁_mem.2⟩, hi.2.ne, hs⟩)
      have h2:=hside_eq (Ioi s₁) isOpen_Ioi (ContinuousLinearMap.id ℝ _)
        (by filter_upwards [hR, Ioo_mem_nhdsGT hs₁_mem.2] with s hs hi; exact ⟨⟨hs₁_mem.1.trans hi.1, hi.2⟩, hi.1.ne', hs⟩)
      exact ⟨h2.1.symm.trans h1.1, by
        have hψ_eq : ψR.eval s₁ = ψs.eval s₁:=by
          rw [hψR_eval s₁ ⟨hs₁_mem.1.le, hs₁_mem.2.le.trans hL_le⟩]
          split_ifs <;> [exact (reflectVec_eq_self_iff hn).mpr (by rcases hs₁_end with rfl | rfl <;> assumption); rfl]
        rw [hψ_eq] at h1 h2; exact h2.2.symm.trans h1.2⟩
  have hψ'_orth : inner ℝ n (ψ' s₁)=0:=(reflectVec_eq_self_iff hn).mp hmatch.1.symm
  have hμ_orth : inner ℝ n μ = 0:=by
    have hψ_s1 : inner ℝ n (ψs.eval s₁)=0:=by rcases hs₁_end with rfl | rfl <;> assumption
    have heq:=hmatch.2
    have hRψ : reflectVec n (-(ψs.energy • ψs.eval s₁)) = -(ψs.energy • ψs.eval s₁) :=
      (reflectVec_eq_self_iff hn).mpr (by rw [inner_neg_right, real_inner_smul_right, hψ_s1, mul_zero, neg_zero])
    have hsub : reflectVec n (-(ψs.energy • ψs.eval s₁)-forceTerm μ (ψs.eval s₁)) =
        -(ψs.energy • ψs.eval s₁)-reflectVec n (forceTerm μ (ψs.eval s₁)):=by
      have : ∀ x y, reflectVec n (x-y)=reflectVec n x-reflectVec n y:=fun x y => by
        dsimp only [reflectVec]; rw [inner_sub_right, mul_sub, sub_smul]; abel
      rw [this, hRψ]
    rw [hsub] at heq
    have hft : reflectVec n (forceTerm μ (ψs.eval s₁))=forceTerm μ (ψs.eval s₁):=by
      have:=congrArg (fun v => -(ψs.energy • ψs.eval s₁)-v) heq
      simpa [sub_sub_cancel] using this.symm
    have hft_orth : inner ℝ n (forceTerm μ (ψs.eval s₁))=0:=(reflectVec_eq_self_iff hn).mp hft
    dsimp only [forceTerm] at hft_orth
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      H1Per.signVec_of_ne_zero (hnz s₁ hs₁_mem), real_inner_smul_right, hψ_s1, mul_zero, mul_zero, sub_zero] at hft_orth
    exact (mul_eq_zero.mp hft_orth).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (hnz s₁ hs₁_mem)))
  have hψ_s1 : inner ℝ n (ψs.eval s₁)=0:=by rcases hs₁_end with rfl | rfl <;> assumption
  exact ⟨el_stays_in_span3 hd1 hd2 hnz hs₁_mem hψ_s1 hψ'_orth hμ_orth, hμ_orth⟩
end PlanarityA
section DShapeAsy
set_option maxHeartbeats 800000 in
lemma dshape_asy_at_zero {ℓ lam μ₀ E θ₀ : ℝ}
    (hℓ : 0 < ℓ) (hlam : 0 < lam) (hμ₀ : 0 < μ₀)
    {R R' θ : ℝ → ℝ}
    (hR_pos : ∀ s ∈ Ioo 0 ℓ, 0 < R s)
    (hR_lim : Tendsto R (𝓝[>] 0) (𝓝 0))
    (hRd : ∀ s ∈ Ioo 0 ℓ, HasDerivAt R (R' s) s)
    (hR'd : ∀ s ∈ Ioo 0 ℓ, HasDerivAt R' (R s*(deriv θ s) ^ 2-lam*R s) s)
    (hθd : ∀ s ∈ Ioo 0 ℓ, HasDerivAt θ (deriv θ s) s)
    (hθ'_pos : ∀ s ∈ Ioo 0 ℓ, 0 < deriv θ s)
    (hθ_lim : Tendsto θ (𝓝[>] 0) (𝓝 θ₀))
    (hθ_cont : ContinuousOn (deriv θ) (Ioo 0 ℓ))
    (hJ_d : ∀ s ∈ Ioo 0 ℓ, HasDerivAt (fun t => (R t) ^ 2*deriv θ t) (μ₀*Real.sin (θ s)) s)
    (hE : ∀ s ∈ Ioo 0 ℓ, (1/2)*((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) +
      (lam/2)*(R s) ^ 2 + μ₀*Real.cos (θ s)=E) :
    Real.sin θ₀=0 ∧
    (θ₀=0 →
      0 < E - μ₀ ∧
      let a:=√ (2*(E - μ₀))
      Tendsto (fun s => R s/s) (𝓝[>] 0) (𝓝 a) ∧
      Tendsto R' (𝓝[>] 0) (𝓝 a)):=by
  have hE_ge : μ₀*Real.cos θ₀ ≤ E:=by
    have hlim : Tendsto (fun s => μ₀*Real.cos (θ s)) (𝓝[>] 0) (𝓝 (μ₀*Real.cos θ₀)) :=
      (Real.continuous_cos.continuousAt.tendsto.comp hθ_lim).const_mul μ₀
    exact le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT hℓ) fun s hs => by
      have:=hE s hs; nlinarith [sq_nonneg (R' s), sq_nonneg (R s*deriv θ s), sq_nonneg (R s), hlam])
  set L : ℝ:=√ (2*(max E 0 + μ₀))
  have hL_pos : 0 < L:=Real.sqrt_pos.mpr (by linarith [le_max_right E 0, hμ₀])
  have hkin_bd : ∀ s ∈ Ioo 0 ℓ, (R' s) ^ 2+(R s*deriv θ s) ^ 2 ≤ L ^ 2:=fun s hs => by
    rw [Real.sq_sqrt (by linarith [le_max_right E 0, hμ₀])]
    have:=hE s hs
    have hcos : -1 ≤ Real.cos (θ s):=Real.neg_one_le_cos _
    nlinarith [sq_nonneg (R s), hlam, le_max_left E 0]
  have hR'_bd : ∀ s ∈ Ioo 0 ℓ, |R' s| ≤ L:=fun s hs => by
    have hsq : (R' s) ^ 2 ≤ L ^ 2:=by linarith [hkin_bd s hs, sq_nonneg (R s*deriv θ s)]
    exact (Real.sqrt_sq_eq_abs _ ▸ Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hL_pos.le)
  have hRθ'_bd : ∀ s ∈ Ioo 0 ℓ, R s*deriv θ s ≤ L:=fun s hs => by
    have hsq : (R s*deriv θ s) ^ 2 ≤ L ^ 2:=by linarith [hkin_bd s hs, sq_nonneg (R' s)]
    nlinarith [mul_pos (hR_pos s hs) (hθ'_pos s hs), hL_pos]
  have hR_lin : ∀ s ∈ Ioo 0 ℓ, R s ≤ L*s:=fun s hs => by
    have hdiff_bd : ∀ ε ∈ Ioo 0 s, R s-R ε ≤ L*(s - ε):=fun ε hε => by
      have hanti:=antitoneOn_Icc_hd (f:=fun t => R t-L*t) (f':=fun t => R' t-L) (a:=ε) (b:=s)
        (fun t ht => ((hRd t ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 hs.2⟩).sub
          (((hasDerivAt_id t).const_mul L).congr_deriv (mul_one L))).hasDerivWithinAt)
        (fun t ht => by
          have:=(abs_le.mp (hR'_bd t ⟨lt_trans hε.1 ht.1, lt_trans ht.2 hs.2⟩)).2
          linarith)
      have:=hanti ⟨le_rfl, hε.2.le⟩ ⟨hε.2.le, le_rfl⟩ hε.2.le
      linarith
    have hlim_l : Tendsto (fun ε => R s-R ε) (𝓝[>] 0) (𝓝 (R s-0)):=tendsto_const_nhds.sub hR_lim
    have hlim_r : Tendsto (fun ε => L*(s - ε)) (𝓝[>] 0) (𝓝 (L*(s-0))) :=
      (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).const_mul L
    have:=le_of_tendsto_of_tendsto hlim_l hlim_r (eventually_of_mem (Ioo_mem_nhdsGT hs.1) hdiff_bd)
    simpa using this
  have hJ_lim : Tendsto (fun s => (R s) ^ 2*deriv θ s) (𝓝[>] 0) (𝓝 0):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [mul_zero] using hR_lim.mul_const L)
      (eventually_of_mem (Ioo_mem_nhdsGT hℓ) fun s hs => (mul_pos (sq_pos_of_pos (hR_pos s hs)) (hθ'_pos s hs)).le)
      (eventually_of_mem (Ioo_mem_nhdsGT hℓ) fun s hs => by
        rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left (hRθ'_bd s hs) (hR_pos s hs).le)
  have hJ_eq : ∀ s ∈ Ioo 0 ℓ, (R s) ^ 2*deriv θ s = ∫ t in (0 : ℝ)..s, μ₀*Real.sin (θ t):=fun s hs => by
    have hftc : ∀ ε ∈ Ioo 0 s, (R s) ^ 2*deriv θ s-(R ε) ^ 2*deriv θ ε = ∫ t in ε..s, μ₀*Real.sin (θ t) :=
      fun ε hε => (integral_eq_sub_of_hasDerivAt
        (fun t ht => by
          rw [uIcc_of_le hε.2.le] at ht
          exact hJ_d t ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 hs.2⟩)
        (ContinuousOn.intervalIntegrable_of_Icc hε.2.le fun t ht =>
          (continuousAt_const.mul (Real.continuous_sin.continuousAt.comp
            (hθd t ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 hs.2⟩).continuousAt)).continuousWithinAt)).symm
    have hlim_l : Tendsto (fun ε => (R s) ^ 2*deriv θ s-(R ε) ^ 2*deriv θ ε) (𝓝[>] 0) (𝓝 ((R s) ^ 2*deriv θ s-0)) :=
      tendsto_const_nhds.sub hJ_lim
    have hcont_s : ContinuousOn (fun t => μ₀*Real.sin (θ t)) (Ioo 0 ℓ):=fun t ht =>
      (continuousAt_const.mul (Real.continuous_sin.continuousAt.comp (hθd t ht).continuousAt)).continuousWithinAt
    have hInt_s : IntegrableOn (fun t => μ₀*Real.sin (θ t)) (Ioc 0 s):=by
      refine (integrableOn_const (C:=μ₀) (hs:=measure_Ioc_lt_top.ne)).mono'
        ((hcont_s.mono fun t ht => ⟨ht.1, ht.2.trans_lt hs.2⟩).aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hμ₀]
      exact mul_le_of_le_one_right hμ₀.le (Real.abs_sin_le_one _)
    have hlim_r : Tendsto (fun ε => ∫ t in ε..s, μ₀*Real.sin (θ t)) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..s, μ₀*Real.sin (θ t))):=by
      have hsub_eq : ∀ ε ∈ Ioo 0 s, ∫ t in ε..s, μ₀*Real.sin (θ t) =
          (∫ t in (0 : ℝ)..s, μ₀*Real.sin (θ t)) - ∫ t in (0 : ℝ)..ε, μ₀*Real.sin (θ t):=fun ε hε => by
        have:=integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε.1.le).mpr (hInt_s.mono_set (Ioc_subset_Ioc_right hε.2.le)))
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hε.2.le).mpr (hInt_s.mono_set (Ioc_subset_Ioc_left hε.1.le)))
        linarith
      have hzero_lim : Tendsto (fun ε => ∫ t in (0 : ℝ)..ε, μ₀*Real.sin (θ t)) (𝓝[>] 0) (𝓝 0):=by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hμ_id : Tendsto (fun ε : ℝ => μ₀ * ε) (𝓝[>] 0) (𝓝 0):=by
          have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
          simpa only [mul_zero, id_eq] using hid.const_mul μ₀
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hμ_id
          (Eventually.of_forall fun _ => norm_nonneg _)
          (eventually_of_mem (Ioo_mem_nhdsGT hs.1) fun ε hε => by
            have hbd:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun t => μ₀*Real.sin (θ t)) (a:=(0 : ℝ)) (b:=ε) (C:=μ₀) (fun t _ => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos hμ₀]; exact mul_le_of_le_one_right hμ₀.le (Real.abs_sin_le_one (θ t)))
            rwa [sub_zero, abs_of_pos hε.1] at hbd)
      have hsub0 : Tendsto (fun ε => (∫ t in (0 : ℝ)..s, μ₀*Real.sin (θ t)) - ∫ t in (0 : ℝ)..ε, μ₀*Real.sin (θ t)) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..s, μ₀*Real.sin (θ t))):=by
        simpa only [sub_zero] using tendsto_const_nhds.sub hzero_lim
      exact hsub0.congr' (eventually_of_mem (Ioo_mem_nhdsGT hs.1) fun ε hε => (hsub_eq ε hε).symm)
    simpa [sub_zero] using tendsto_nhds_unique hlim_l (hlim_r.congr' (eventually_of_mem (Ioo_mem_nhdsGT hs.1) fun ε hε => (hftc ε hε).symm))
  have hsin0 : Real.sin θ₀=0:=by
    by_contra hne
    have hsin_lim : Tendsto (fun s => μ₀*Real.sin (θ s)) (𝓝[>] 0) (𝓝 (μ₀*Real.sin θ₀)) :=
      (Real.continuous_sin.continuousAt.tendsto.comp hθ_lim).const_mul μ₀
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hev:=hsin_lim.eventually (gt_mem_nhds (mul_neg_of_pos_of_neg hμ₀ hneg))
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩:=Metric.eventually_nhds_iff.mp hev
      set s:=min δ (ℓ / 2)
      have hs_mem : s ∈ Ioo 0 ℓ:=⟨lt_min hδ_pos (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
      have hJ_pos : 0 < (R s) ^ 2*deriv θ s:=mul_pos (sq_pos_of_pos (hR_pos s hs_mem)) (hθ'_pos s hs_mem)
      rw [hJ_eq s hs_mem] at hJ_pos
      have hJ_le : ∫ t in (0 : ℝ)..s, μ₀*Real.sin (θ t) ≤ 0:=by
        rw [integral_of_le hs_mem.1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact setIntegral_nonpos isOpen_Ioo.measurableSet fun t ht =>
          (hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact lt_of_lt_of_le ht.2 (min_le_left _ _)) ht.1).le
      linarith
    · have hhalf : 0 < μ₀*Real.sin θ₀/2:=by positivity
      have hev:=hsin_lim.eventually (lt_mem_nhds (by linarith : μ₀*Real.sin θ₀/2 < μ₀*Real.sin θ₀))
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩:=Metric.eventually_nhds_iff.mp hev
      set δ':=min δ (ℓ / 2)
      have hδ'_pos : 0 < δ':=lt_min hδ_pos (by linarith)
      have hθ'_lb : ∀ s ∈ Ioo 0 δ', (μ₀*Real.sin θ₀/(2*L ^ 2))/s ≤ deriv θ s:=fun s hs => by
        have hs_ℓ : s ∈ Ioo 0 ℓ:=⟨hs.1, lt_of_lt_of_le hs.2 ((min_le_right _ _).trans (by linarith))⟩
        have hJ_lb : (μ₀*Real.sin θ₀/2)*s ≤ (R s) ^ 2*deriv θ s:=by
          rw [hJ_eq s hs_ℓ]
          have h1 : ∫ _ in (0 : ℝ)..s, (μ₀*Real.sin θ₀/2) ≤ ∫ t in (0 : ℝ)..s, μ₀*Real.sin (θ t):=by
            rw [integral_of_le hs.1.le, integral_of_le hs.1.le,
              Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            refine setIntegral_mono_on (integrableOn_const (hs:=measure_Ioo_lt_top.ne)) ?_ isOpen_Ioo.measurableSet fun t ht =>
              (hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact lt_of_lt_of_le (lt_trans ht.2 hs.2) (min_le_left _ _)) ht.1).le
            exact (integrableOn_const (C:=μ₀) (hs:=measure_Ioo_lt_top.ne)).mono'
              ((ContinuousOn.aestronglyMeasurable (fun t ht => (continuousAt_const.mul (Real.continuous_sin.continuousAt.comp
                (hθd t ⟨ht.1, lt_of_lt_of_le (lt_trans ht.2 hs.2) ((min_le_right _ _).trans (by linarith))⟩).continuousAt)).continuousWithinAt) isOpen_Ioo.measurableSet))
              (Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos hμ₀]; exact mul_le_of_le_one_right hμ₀.le (Real.abs_sin_le_one _))
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at h1; exact h1
        have hR2_ub : (R s) ^ 2 ≤ L ^ 2*s ^ 2:=by
          have:=pow_le_pow_left₀ (hR_pos s hs_ℓ).le (hR_lin s hs_ℓ) 2; linarith
        have hpos_R2 : 0 < (R s) ^ 2:=sq_pos_of_pos (hR_pos s hs_ℓ)
        rw [div_le_iff₀ hs.1]
        have:=mul_le_mul_of_nonneg_right hR2_ub (hθ'_pos s hs_ℓ).le
        have hne_L : L ^ 2 ≠ 0:=(sq_pos_of_pos hL_pos).ne'
        have hne_s : s ≠ 0:=hs.1.ne'
        have hdiv : μ₀*Real.sin θ₀/(2*L ^ 2)*L ^ 2 = μ₀*Real.sin θ₀/2:=by field_simp [hne_L]
        have hstep : μ₀*Real.sin θ₀/(2*L ^ 2)*(L ^ 2*s) ≤ deriv θ s*(L ^ 2*s ^ 2):=by
          calc μ₀*Real.sin θ₀/(2*L ^ 2)*(L ^ 2*s)
              = (μ₀*Real.sin θ₀/(2*L ^ 2)*L ^ 2)*s:=by ring
            _=(μ₀*Real.sin θ₀/2)*s:=by rw [hdiv]
            _ ≤ (R s) ^ 2*deriv θ s:=hJ_lb
            _ ≤ (L ^ 2*s ^ 2)*deriv θ s:=this
            _=deriv θ s*(L ^ 2*s ^ 2):=by ring
        have hstep2 : μ₀*Real.sin θ₀/(2*L ^ 2)*(L ^ 2*s) ≤ (deriv θ s*s)*(L ^ 2*s):=by
          linarith only [hstep]
        exact le_of_mul_le_mul_right hstep2 (mul_pos (sq_pos_of_pos hL_pos) hs.1)
      set c:=μ₀*Real.sin θ₀/(2*L ^ 2)
      have hc_pos : 0 < c:=by positivity
      set s₁:=δ'/2
      have hs₁_p : 0 < s₁:=by dsimp only [s₁]; linarith only [hδ'_pos]
      have hlog_bd : ∀ ε ∈ Ioo 0 s₁, c*Real.log (s₁ / ε) ≤ θ s₁ - θ ε:=fun ε hε => by
        have hanti:=antitoneOn_Icc_hd (f:=fun t => c*Real.log t - θ t) (f':=fun t => c/t-deriv θ t) (a:=ε) (b:=s₁)
          (fun t ht => by
            have htp : 0 < t:=lt_of_lt_of_le hε.1 ht.1
            have htℓ : t ∈ Ioo 0 ℓ:=⟨htp, lt_of_le_of_lt ht.2 (by dsimp only [s₁]; linarith [min_le_right δ (ℓ / 2)])⟩
            exact ((((Real.hasDerivAt_log htp.ne').const_mul c).sub (hθd t htℓ)).congr_deriv (by ring)).hasDerivWithinAt)
          (fun t ht => by
            have h1:=hθ'_lb t ⟨lt_trans hε.1 ht.1, lt_of_lt_of_le ht.2 (by dsimp only [s₁]; linarith)⟩
            linarith)
        have h1:=hanti ⟨le_rfl, hε.2.le⟩ ⟨hε.2.le, le_rfl⟩ hε.2.le
        rw [Real.log_div hs₁_p.ne' hε.1.ne']; linarith
      set ε:=min (s₁/2) (s₁*Real.exp (-(max (θ s₁ - θ₀) 0+1)/c))
      have hε_mem : ε ∈ Ioo 0 s₁:=⟨lt_min (by linarith) (by positivity), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
      have hbig : max (θ s₁ - θ₀) 0+1 ≤ θ s₁ - θ ε:=by
        have hle_e : ε ≤ s₁*Real.exp (-(max (θ s₁ - θ₀) 0+1)/c):=min_le_right _ _
        have hratio : Real.exp ((max (θ s₁ - θ₀) 0+1)/c) ≤ s₁ / ε:=by
          rw [le_div_iff₀ hε_mem.1]
          have:=mul_le_mul_of_nonneg_left hle_e (Real.exp_pos ((max (θ s₁ - θ₀) 0+1)/c)).le
          have hexp1 : Real.exp ((max (θ s₁ - θ₀) 0+1)/c)*Real.exp (-(max (θ s₁ - θ₀) 0+1)/c)=1:=by
            rw [← Real.exp_add, show (max (θ s₁ - θ₀) 0+1)/c + -(max (θ s₁ - θ₀) 0+1)/c=0 by ring, Real.exp_zero]
          nlinarith
        have hlog:=Real.log_le_log (Real.exp_pos _) hratio
        rw [Real.log_exp] at hlog
        have:=mul_le_mul_of_nonneg_left hlog hc_pos.le
        rw [mul_div_cancel₀ _ hc_pos.ne'] at this
        exact this.trans (hlog_bd ε hε_mem)
      have hmono : StrictMonoOn θ (Ioo 0 ℓ):=strictMonoOn_of_deriv_pos (convex_Ioo 0 ℓ)
        (fun t ht => (hθd t ht).continuousAt.continuousWithinAt) (fun t ht => hθ'_pos t (by simpa [interior_Ioo] using ht))
      have hθ0_le : θ₀ ≤ θ ε:=le_of_tendsto hθ_lim (eventually_of_mem (Ioo_mem_nhdsGT hε_mem.1) fun t ht =>
        (hmono ⟨ht.1, lt_trans ht.2 (lt_of_lt_of_le hε_mem.2 (by dsimp only [s₁]; linarith [min_le_right δ (ℓ / 2)]))⟩
          ⟨hε_mem.1, lt_of_lt_of_le hε_mem.2 (by dsimp only [s₁]; linarith [min_le_right δ (ℓ / 2)])⟩ ht.2).le)
      linarith [le_max_left (θ s₁ - θ₀) 0]
  refine ⟨hsin0, fun hθ0 => ?_⟩
  subst hθ0
  have hE_sub_nn : 0 ≤ E - μ₀:=by simpa using hE_ge
  have hE_sub_pos : 0 < E - μ₀:=by
    by_contra hnp
    have hE_eq : E = μ₀:=by linarith
    have hθ_sm_ev:=hθ_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))
    rw [eventually_nhdsWithin_iff] at hθ_sm_ev
    obtain ⟨δ, hδ_pos, hδ⟩:=Metric.eventually_nhds_iff.mp hθ_sm_ev
    set s_star : ℝ:=min (δ / 2) (ℓ / 2)
    have hs_pos : 0 < s_star:=lt_min (by linarith) (by linarith)
    have hs_lt_ℓ : s_star < ℓ:=lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hmono : StrictMonoOn θ (Ioo 0 ℓ):=strictMonoOn_of_deriv_pos (convex_Ioo 0 ℓ)
      (fun t ht => (hθd t ht).continuousAt.continuousWithinAt) (fun t ht => hθ'_pos t (by simpa [interior_Ioo] using ht))
    have hθ_range : ∀ s ∈ Ioc 0 s_star, 0 < θ s ∧ θ s ≤ 1/4:=fun s hs => by
      have hsℓ : s ∈ Ioo 0 ℓ:=⟨hs.1, lt_of_le_of_lt hs.2 hs_lt_ℓ⟩
      have hpos_θ : 0 < θ s:=by
        have hs2_m : s/2 ∈ Ioo 0 ℓ:=⟨by linarith only [hs.1], by linarith only [hs.1, hsℓ.2]⟩
        have hle : 0 ≤ θ (s/2):=le_of_tendsto hθ_lim (eventually_of_mem (Ioo_mem_nhdsGT hs2_m.1) fun t ht =>
          (hmono ⟨ht.1, lt_trans ht.2 hs2_m.2⟩ hs2_m ht.2).le)
        exact lt_of_le_of_lt hle (hmono ⟨by linarith [hs.1], lt_trans (by linarith [hs.1]) hsℓ.2⟩ hsℓ (by linarith [hs.1]))
      have hub_θ : θ s < 1/4:=hδ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
        exact lt_of_le_of_lt hs.2 (lt_of_le_of_lt (min_le_left _ _) (by linarith))) hs.1
      exact ⟨hpos_θ, hub_θ.le⟩
    have hR'_le_θ : ∀ s ∈ Ioc 0 s_star, |R' s| ≤ √ μ₀ * θ s:=fun s hs => by
      have hsℓ : s ∈ Ioo 0 ℓ:=⟨hs.1, lt_of_le_of_lt hs.2 hs_lt_ℓ⟩
      have h1:=hE s hsℓ; rw [hE_eq] at h1
      have hcos_lb : 1-(θ s) ^ 2/2 ≤ Real.cos (θ s):=by
        have hc:=Real.cos_two_mul (θ s/2); rw [show 2*(θ s/2) = θ s by ring] at hc
        have hsn:=Real.abs_sin_le_abs (x:=θ s/2)
        have hsq : Real.sin (θ s/2) ^ 2 ≤ (θ s/2) ^ 2:=by
          rw [← sq_abs (Real.sin _), ← sq_abs (θ s/2)]; exact pow_le_pow_left₀ (abs_nonneg _) hsn 2
        linarith [Real.cos_sq_add_sin_sq (θ s/2)]
      have hR'sq : (R' s) ^ 2 ≤ μ₀*(θ s) ^ 2:=by
        nlinarith [sq_nonneg (R s*deriv θ s), sq_nonneg (R s), hlam, hμ₀, hcos_lb]
      calc |R' s| = √ ((R' s) ^ 2):=(Real.sqrt_sq_eq_abs _).symm
        _ ≤ √ (μ₀*(θ s) ^ 2):=Real.sqrt_le_sqrt hR'sq
        _=√ μ₀ * θ s:=by rw [Real.sqrt_mul hμ₀.le, Real.sqrt_sq (hθ_range s hs).1.le]
    have hR'_q : ∀ s ∈ Ioc 0 s_star, |R' s| ≤ √ μ₀/4:=fun s hs =>
      (hR'_le_θ s hs).trans (by nlinarith [Real.sqrt_nonneg μ₀, (hθ_range s hs).2])
    have hind : ∀ n : ℕ, ∀ s ∈ Ioc 0 s_star, R s ≤ √ μ₀/(2 : ℝ) ^ (n+2)*s:=by
      intro n
      induction n with
      | zero =>
        intro s hs
        have hdiff : ∀ ε ∈ Ioo 0 s, R s-R ε ≤ (√ μ₀/4)*(s - ε):=fun ε hε => by
          have hanti:=antitoneOn_Icc_hd (f:=fun t => R t-(√ μ₀/4)*t)
            (f':=fun t => R' t-√ μ₀/4) (a:=ε) (b:=s)
            (fun t ht => ((hRd t ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 (lt_of_le_of_lt hs.2 hs_lt_ℓ)⟩).sub
              (((hasDerivAt_id t).const_mul _).congr_deriv (mul_one _))).hasDerivWithinAt)
            (fun t ht => by linarith [(abs_le.mp (hR'_q t ⟨lt_trans hε.1 ht.1, ht.2.le.trans hs.2⟩)).2])
          linarith [hanti ⟨le_rfl, hε.2.le⟩ ⟨hε.2.le, le_rfl⟩ hε.2.le]
        have hl:=(tendsto_const_nhds (x:=R s)).sub hR_lim
        have hr : Tendsto (fun ε : ℝ => (√ μ₀/4)*(s - ε)) (𝓝[>] 0) (𝓝 ((√ μ₀/4)*(s-0))):=by
          have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
          exact ((tendsto_const_nhds (x:=s)).sub hid).const_mul (√ μ₀/4)
        have:=le_of_tendsto_of_tendsto hl hr (eventually_of_mem (Ioo_mem_nhdsGT hs.1) hdiff)
        simpa [pow_two, show (2 : ℝ)*2=4 by norm_num] using this
      | succ n ih =>
        set c : ℝ:=(2 : ℝ) ^ (n+1)
        have hc_ge : 2 ≤ c:=by
          have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n+1):=pow_le_pow_right₀ (by norm_num) (by omega)
          simpa using this
        have hc_pos : 0 < c:=by linarith
        let W : ℝ → ℝ:=fun s => (R s) ^ 2*(deriv θ s*s ^ c - θ s*(c*s ^ (c-1)))
        have hW_mono : ∀ t s, 0 < t → t ≤ s → s ≤ s_star → W t ≤ W s:=by
          intro t s ht hts hss
          have hWd : ∀ x ∈ Icc t s, HasDerivWithinAt W
              ((μ₀*Real.sin (θ x) - θ x*((R x) ^ 2*c*(c-1)/x ^ 2+2*R x*R' x*c/x))*x ^ c) (Icc t s) x:=by
            intro x hx
            have hxp : 0 < x:=lt_of_lt_of_le ht hx.1
            have hxℓ : x ∈ Ioo 0 ℓ:=⟨hxp, lt_of_le_of_lt (hx.2.trans hss) hs_lt_ℓ⟩
            have hxc:=Real.hasDerivAt_rpow_const (Or.inl hxp.ne') (p:=c)
            have hxc1:=Real.hasDerivAt_rpow_const (Or.inl hxp.ne') (p:=c-1)
            have hR2d : HasDerivAt (fun y => (R y) ^ 2) (2*R x*R' x) x:=((hRd x hxℓ).pow 2).congr_deriv (by ring)
            have heq : W=fun y => ((R y) ^ 2*deriv θ y)*y ^ c-((R y) ^ 2 * θ y)*(c*y ^ (c-1)):=by
              ext y; dsimp only [W]; ring
            rw [heq]
            refine ((((hJ_d x hxℓ).mul hxc).sub (((hR2d.mul (hθd x hxℓ)).mul (hxc1.const_mul c)))).congr_deriv ?_).hasDerivWithinAt
            have hp1 : x ^ (c-1)=x ^ c/x:=by rw [Real.rpow_sub hxp, Real.rpow_one]
            have hp2 : x ^ (c-1-1)=x ^ c/x ^ 2:=by
              rw [show c-1-1=c-2 by ring, Real.rpow_sub hxp, Real.rpow_two]
            simp only [mul_one, add_sub_cancel_right, Pi.mul_apply, hp1, hp2]; field_simp [hxp.ne']; ring
          have hanti:=antitoneOn_Icc_hd (f:=fun x => -W x)
            (f':=fun x => -((μ₀*Real.sin (θ x) - θ x*((R x) ^ 2*c*(c-1)/x ^ 2+2*R x*R' x*c/x))*x ^ c))
            (fun x hx => (hWd x hx).neg) (fun x hx => by
              have hxI : x ∈ Ioc 0 s_star:=⟨lt_trans ht hx.1, hx.2.le.trans hss⟩
              have hxp : 0 < x:=hxI.1
              have hsin_lb : θ x/2 ≤ Real.sin (θ x):=by
                have hsg:=Real.sin_gt_sub_cube (hθ_range x hxI).1
                have hθ_pos:=(hθ_range x hxI).1
                have hθ_ub:=(hθ_range x hxI).2
                have hsq_le : (θ x) ^ 2 ≤ 3:=by nlinarith only [hθ_pos, hθ_ub]
                nlinarith only [hsg, hθ_pos, hsq_le]
              have hR_ub:=ih x hxI
              have hR'_ub:=(abs_le.mp (hR'_q x hxI)).2
              have hR'_lb:=(abs_le.mp (hR'_q x hxI)).1
              have h1 : (R x) ^ 2*c*(c-1)/x ^ 2 ≤ μ₀/4:=by
                have hR2 : (R x) ^ 2 ≤ (μ₀/(2*c) ^ 2)*x ^ 2:=by
                  have hsq:=pow_le_pow_left₀ (hR_pos x ⟨hxp, lt_of_le_of_lt hxI.2 hs_lt_ℓ⟩).le hR_ub 2
                  have hpow : (2 : ℝ) ^ (n+2)=2*c:=by dsimp only [c]; ring
                  rw [hpow] at hsq
                  calc _ ≤ _:=hsq
                    _=(μ₀/(2*c) ^ 2)*x ^ 2:=by rw [mul_pow, div_pow, Real.sq_sqrt hμ₀.le]
                rw [div_le_iff₀ (sq_pos_of_pos hxp)]
                have hc2 : c*(c-1) ≤ c ^ 2:=by nlinarith
                calc (R x) ^ 2*c*(c-1) ≤ (μ₀/(2*c) ^ 2)*x ^ 2*c ^ 2:=by
                      rw [mul_assoc]; exact mul_le_mul hR2 hc2 (mul_nonneg hc_pos.le (by linarith only [hc_ge])) (by positivity)
                  _=(μ₀/4)*x ^ 2:=by field_simp [hc_pos.ne']; ring
              have h2 : 2*R x*R' x*c/x ≤ μ₀/4:=by
                have hpow : (2 : ℝ) ^ (n+2)=2*c:=by dsimp only [c]; ring
                rw [hpow] at hR_ub
                rw [div_le_iff₀ hxp]
                calc 2*R x*R' x*c ≤ 2*(√ μ₀/(2*c)*x)*(√ μ₀/4)*c:=by
                      by_cases hnn : 0 ≤ R' x
                      · exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hR_ub two_pos.le) hR'_ub hnn (by positivity)) hc_pos.le
                      · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg two_pos.le (hR_pos x ⟨hxp, lt_of_le_of_lt hxI.2 hs_lt_ℓ⟩).le) (le_of_not_ge hnn)) hc_pos.le).trans (by positivity)
                  _=(μ₀/4)*x:=by
                      have:=Real.mul_self_sqrt hμ₀.le
                      field_simp [hc_pos.ne']; nlinarith
              have hbr : 0 ≤ μ₀*Real.sin (θ x) - θ x*((R x) ^ 2*c*(c-1)/x ^ 2+2*R x*R' x*c/x):=by
                nlinarith [(hθ_range x hxI).1, hsin_lb, h1, h2, hμ₀]
              have:=mul_nonneg hbr (Real.rpow_nonneg hxp.le c)
              linarith)
          linarith [hanti ⟨le_rfl, hts⟩ ⟨hts, le_rfl⟩ hts]
        have hW_lim : Tendsto W (𝓝[>] 0) (𝓝 0):=by
          have h1 : Tendsto (fun s => ((R s) ^ 2*deriv θ s)*s ^ c) (𝓝[>] 0) (𝓝 0):=by
            have hsc : Tendsto (fun s : ℝ => s ^ c) (𝓝[>] 0) (𝓝 0):=by
              have h1:=(Real.continuousAt_rpow_const 0 c (Or.inr hc_pos.le)).tendsto
              rw [Real.zero_rpow hc_pos.ne'] at h1
              exact h1.mono_left nhdsWithin_le_nhds
            simpa [mul_zero] using hJ_lim.mul hsc
          have h2 : Tendsto (fun s => (R s) ^ 2 * θ s*(c*s ^ (c-1))) (𝓝[>] 0) (𝓝 0):=by
            have hsc1 : Tendsto (fun s : ℝ => c*s ^ (c-1)) (𝓝[>] 0) (𝓝 0):=by
              have h1:=(Real.continuousAt_rpow_const 0 (c-1) (Or.inr (by linarith only [hc_ge] : (0 : ℝ) ≤ c-1))).tendsto
              rw [Real.zero_rpow (by linarith only [hc_ge] : c-1 ≠ 0)] at h1
              simpa only [mul_zero] using (h1.mono_left nhdsWithin_le_nhds).const_mul c
            simpa [mul_zero] using (((hR_lim.pow 2).mul hθ_lim).mul hsc1)
          have h12 : Tendsto (fun s => ((R s) ^ 2*deriv θ s)*s ^ c-(R s) ^ 2 * θ s*(c*s ^ (c-1))) (𝓝[>] 0) (𝓝 0):=by
            simpa only [sub_zero] using h1.sub h2
          exact h12.congr fun s => by dsimp only [W]; ring
        have hratio_lb : ∀ s ∈ Ioc 0 s_star, c/s ≤ deriv θ s / θ s:=fun s hs => by
          have hWs : 0 ≤ W s:=le_of_tendsto hW_lim (eventually_of_mem (Ioo_mem_nhdsGT hs.1) fun t ht => hW_mono t s ht.1 ht.2.le hs.2)
          have hR2p : 0 < (R s) ^ 2:=sq_pos_of_pos (hR_pos s ⟨hs.1, lt_of_le_of_lt hs.2 hs_lt_ℓ⟩)
          have hbr : 0 ≤ deriv θ s*s ^ c - θ s*(c*s ^ (c-1)):=nonneg_of_mul_nonneg_right hWs hR2p
          rw [show s ^ (c-1)=s ^ c/s by rw [Real.rpow_sub hs.1, Real.rpow_one]] at hbr
          have hsc_p : 0 < s ^ c:=Real.rpow_pos_of_pos hs.1 c
          have hbr' : c/s * θ s ≤ deriv θ s:=by
            have : 0 ≤ (deriv θ s-c/s * θ s)*s ^ c:=by field_simp [hs.1.ne'] at hbr ⊢; linarith
            linarith [nonneg_of_mul_nonneg_left this hsc_p]
          exact (le_div_iff₀ (hθ_range s hs).1).mpr hbr'
        have hθ_ub : ∀ s ∈ Ioc 0 s_star, θ s ≤ (1/4)*(s/s_star) ^ c:=fun s hs => by
          have hanti:=antitoneOn_Icc_hd (f:=fun x => c*Real.log x-Real.log (θ x))
            (f':=fun x => c/x-deriv θ x / θ x) (a:=s) (b:=s_star)
            (fun x hx => by
              have hxp : 0 < x:=lt_of_lt_of_le hs.1 hx.1
              have hxI : x ∈ Ioc 0 s_star:=⟨hxp, hx.2⟩
              exact ((((Real.hasDerivAt_log hxp.ne').const_mul c).sub
                ((Real.hasDerivAt_log (hθ_range x hxI).1.ne').comp x (hθd x ⟨hxp, lt_of_le_of_lt hx.2 hs_lt_ℓ⟩))).congr_deriv
                (by simp only [Function.comp_apply, div_eq_mul_inv]; ring)).hasDerivWithinAt)
            (fun x hx => by linarith [hratio_lb x ⟨lt_trans hs.1 hx.1, hx.2.le⟩])
          have h1:=hanti ⟨le_rfl, hs.2⟩ ⟨hs.2, le_rfl⟩ hs.2
          have hlog : Real.log (θ s) ≤ Real.log (θ s_star*(s/s_star) ^ c):=by
            rw [Real.log_mul (hθ_range s_star ⟨hs_pos, le_rfl⟩).1.ne' (Real.rpow_pos_of_pos (div_pos hs.1 hs_pos) c).ne',
              Real.log_rpow (div_pos hs.1 hs_pos), Real.log_div hs.1.ne' hs_pos.ne']
            linarith
          have hθs:=(Real.log_le_log_iff (hθ_range s hs).1 (mul_pos (hθ_range s_star ⟨hs_pos, le_rfl⟩).1 (Real.rpow_pos_of_pos (div_pos hs.1 hs_pos) c))).mp hlog
          exact hθs.trans (mul_le_mul_of_nonneg_right (hθ_range s_star ⟨hs_pos, le_rfl⟩).2 (Real.rpow_nonneg (div_pos hs.1 hs_pos).le c))
        intro s hs
        have hdiff : ∀ ε ∈ Ioo 0 s, R s-R ε ≤ √ μ₀/(4*(c+1))*s_star*((s/s_star) ^ (c+1)-(ε / s_star) ^ (c+1)):=fun ε hε => by
          let F : ℝ → ℝ:=fun t => √ μ₀/(4*(c+1))*s_star*(t/s_star) ^ (c+1)
          have hanti:=antitoneOn_Icc_hd (f:=fun t => R t-F t)
            (f':=fun t => R' t-(√ μ₀/4)*(t/s_star) ^ c) (a:=ε) (b:=s)
            (fun t ht => by
              have htp : 0 < t:=lt_of_lt_of_le hε.1 ht.1
              have hFd : HasDerivAt F ((√ μ₀/4)*(t/s_star) ^ c) t:=by
                have hd1:=((hasDerivAt_id t).div_const s_star)
                have hd2:=Real.hasDerivAt_rpow_const (Or.inl (div_pos htp hs_pos).ne') (p:=c+1)
                have hcomp:=(hd2.comp t hd1).const_mul (√ μ₀/(4*(c+1))*s_star)
                refine hcomp.congr_deriv ?_
                simp only [Function.comp_apply, add_sub_cancel_right]
                field_simp [(by linarith : c+1 ≠ 0), hs_pos.ne']
              exact ((hRd t ⟨htp, lt_of_le_of_lt (ht.2.trans hs.2) hs_lt_ℓ⟩).sub hFd).hasDerivWithinAt)
            (fun t ht => by
              have htI : t ∈ Ioc 0 s_star:=⟨lt_trans hε.1 ht.1, ht.2.le.trans hs.2⟩
              have h1:=(abs_le.mp (hR'_le_θ t htI)).2
              have h2:=mul_le_mul_of_nonneg_left (hθ_ub t htI) (Real.sqrt_nonneg μ₀)
              linarith)
          have:=hanti ⟨le_rfl, hε.2.le⟩ ⟨hε.2.le, le_rfl⟩ hε.2.le
          dsimp only [F] at this; linarith
        have hl:=(tendsto_const_nhds (x:=R s)).sub hR_lim
        have hr : Tendsto (fun ε => √ μ₀/(4*(c+1))*s_star*((s/s_star) ^ (c+1)-(ε / s_star) ^ (c+1))) (𝓝[>] 0)
            (𝓝 (√ μ₀/(4*(c+1))*s_star*(s/s_star) ^ (c+1))):=by
          have h0 : Tendsto (fun ε : ℝ => (ε / s_star) ^ (c+1)) (𝓝[>] 0) (𝓝 0):=by
            have hcp : (0 : ℝ) ≤ c+1:=by linarith only [hc_pos]
            have h0c : Tendsto (fun ε : ℝ => ε / s_star) (𝓝[>] 0) (𝓝 0):=by
              have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
              simpa only [zero_div, id_eq] using hid.div_const s_star
            have hpow:=(Real.continuousAt_rpow_const 0 (c+1) (Or.inr hcp)).tendsto.comp h0c
            simpa only [Function.comp_def, Real.zero_rpow (by linarith only [hc_pos] : c+1 ≠ 0)] using hpow
          simpa [sub_zero] using (tendsto_const_nhds.sub h0).const_mul (√ μ₀/(4*(c+1))*s_star)
        have hres:=le_of_tendsto_of_tendsto hl hr (eventually_of_mem (Ioo_mem_nhdsGT hs.1) hdiff)
        rw [sub_zero] at hres
        have hratio_le : (s/s_star) ^ (c+1) ≤ s/s_star:=by
          rw [Real.rpow_add (div_pos hs.1 hs_pos), Real.rpow_one]
          exact mul_le_of_le_one_left (div_pos hs.1 hs_pos).le (Real.rpow_le_one (div_pos hs.1 hs_pos).le ((div_le_one hs_pos).mpr hs.2) hc_pos.le)
        calc R s ≤ √ μ₀/(4*(c+1))*s_star*(s/s_star):=hres.trans
              (mul_le_mul_of_nonneg_left hratio_le (by positivity))
          _=√ μ₀/(4*(c+1))*s:=by field_simp [hs_pos.ne']
          _ ≤ √ μ₀/(2 : ℝ) ^ (n+1+2)*s:=by
              refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (Real.sqrt_nonneg μ₀) (by positivity) ?_) hs.1.le
              have : (2 : ℝ) ^ (n+1+2)=4*c:=by dsimp only [c]; ring
              linarith
    have hlim_0 : Tendsto (fun n : ℕ => √ μ₀/(2 : ℝ) ^ (n+2)*s_star) atTop (𝓝 0):=by
      have hgeom : Tendsto (fun n : ℕ => ((1/2 : ℝ) ^ n)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have heq : (fun n : ℕ => √ μ₀/(2 : ℝ) ^ (n+2)*s_star) =
          fun n => (√ μ₀/4*s_star)*(1/2 : ℝ) ^ n:=by
        ext n; rw [one_div_pow, pow_add]; ring
      rw [heq]; simpa [mul_zero] using hgeom.const_mul (√ μ₀/4*s_star)
    have hle0 : R s_star ≤ 0:=ge_of_tendsto hlim_0 (Eventually.of_forall fun n => hind n s_star ⟨hs_pos, le_rfl⟩)
    linarith [hR_pos s_star ⟨hs_pos, hs_lt_ℓ⟩]
  refine ⟨hE_sub_pos, ?_⟩
  set a : ℝ:=√ (2*(E - μ₀))
  have ha_pos : 0 < a:=Real.sqrt_pos.mpr (by linarith)
  have ha_sq : a ^ 2=2*(E - μ₀):=Real.sq_sqrt (by linarith)
  have hf_lim : Tendsto (fun s => 2*(a ^ 2+2 * μ₀*(1-Real.cos (θ s))-2*lam*(R s) ^ 2)) (𝓝[>] 0) (𝓝 (2*a ^ 2)):=by
    have h1 : Tendsto (fun s => Real.cos (θ s)) (𝓝[>] 0) (𝓝 1):=by
      have hc0 : Tendsto Real.cos (𝓝 0) (𝓝 1):=by simpa only [Real.cos_zero] using (Real.continuous_cos.continuousAt (x:=0)).tendsto
      exact hc0.comp hθ_lim
    have h2 : Tendsto (fun s => (R s) ^ 2) (𝓝[>] 0) (𝓝 0):=by simpa using hR_lim.pow 2
    have hlim:=(((tendsto_const_nhds (x:=a ^ 2)).add (((tendsto_const_nhds (x:=(1 : ℝ))).sub h1).const_mul (2 * μ₀))).sub (h2.const_mul (2*lam))).const_mul 2
    simpa only [sub_self, mul_zero, add_zero, sub_zero] using hlim
  have hR2_dd : ∀ s ∈ Ioo 0 ℓ, HasDerivAt (fun t => 2*R t*R' t)
      (2*(a ^ 2+2 * μ₀*(1-Real.cos (θ s))-2*lam*(R s) ^ 2)) s:=fun s hs => by
    have hd:=((hRd s hs).const_mul 2).mul (hR'd s hs)
    refine hd.congr_deriv ?_
    have he:=hE s hs
    have hkin : (R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2=a ^ 2+2 * μ₀*(1-Real.cos (θ s))-lam*(R s) ^ 2:=by
      linarith [ha_sq, he]
    linarith
  have hRR'_0 : Tendsto (fun s => 2*R s*R' s) (𝓝[>] 0) (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [mul_zero] using hR_lim.const_mul (2*L)) (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_of_mem (Ioo_mem_nhdsGT hℓ) fun s hs => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (hR_pos s hs)]
        nlinarith [hR'_bd s hs, hR_pos s hs])
  have hRR'_div : Tendsto (fun s => R s*R' s/s) (𝓝[>] 0) (𝓝 (a ^ 2)):=by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η' hη'
    set η : ℝ:=η'/2
    have hη : 0 < η:=by positivity
    have hev:=hf_lim.eventually (Metric.ball_mem_nhds (2*a ^ 2) (by linarith : 0 < 2 * η))
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩:=Metric.eventually_nhds_iff.mp hev
    refine ⟨min δ ℓ, lt_min hδ_pos hℓ, fun s hs hds => ?_⟩
    have hs_pos : 0 < s:=hs
    have hs_lt_δ : s < δ:=by rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hds; exact lt_of_lt_of_le hds (min_le_left _ _)
    have hs_lt_ℓ : s < ℓ:=by rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hds; exact lt_of_lt_of_le hds (min_le_right _ _)
    have hsub_bd : ∀ u ∈ Ioo 0 s,
        (2*(a ^ 2 - η))*(s-u) ≤ 2*R s*R' s-2*R u*R' u ∧
        2*R s*R' s-2*R u*R' u ≤ (2*(a ^ 2 + η))*(s-u):=fun u hu => by
      have hlo:=antitoneOn_Icc_hd (f:=fun x => (2*(a ^ 2 - η))*x-2*R x*R' x)
        (f':=fun x => 2*(a ^ 2 - η)-2*(a ^ 2+2 * μ₀*(1-Real.cos (θ x))-2*lam*(R x) ^ 2))
        (fun x hx => ((((hasDerivAt_id x).const_mul _).congr_deriv (mul_one _)).sub (hR2_dd x ⟨lt_of_lt_of_le hu.1 hx.1, lt_of_le_of_lt hx.2 hs_lt_ℓ⟩)).hasDerivWithinAt)
        (fun x hx => by
          have hd:=hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos (lt_trans hu.1 hx.1)]; exact lt_trans hx.2 hs_lt_δ) (lt_trans hu.1 hx.1)
          rw [Real.dist_eq, abs_lt] at hd; linarith only [hd.1])
      have hhi:=antitoneOn_Icc_hd (f:=fun x => 2*R x*R' x-(2*(a ^ 2 + η))*x)
        (f':=fun x => 2*(a ^ 2+2 * μ₀*(1-Real.cos (θ x))-2*lam*(R x) ^ 2)-2*(a ^ 2 + η))
        (fun x hx => ((hR2_dd x ⟨lt_of_lt_of_le hu.1 hx.1, lt_of_le_of_lt hx.2 hs_lt_ℓ⟩).sub (((hasDerivAt_id x).const_mul _).congr_deriv (mul_one _))).hasDerivWithinAt)
        (fun x hx => by
          have hd:=hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos (lt_trans hu.1 hx.1)]; exact lt_trans hx.2 hs_lt_δ) (lt_trans hu.1 hx.1)
          rw [Real.dist_eq, abs_lt] at hd; linarith only [hd.2])
      exact ⟨by linarith [hlo ⟨le_rfl, hu.2.le⟩ ⟨hu.2.le, le_rfl⟩ hu.2.le],
             by linarith [hhi ⟨le_rfl, hu.2.le⟩ ⟨hu.2.le, le_rfl⟩ hu.2.le]⟩
    have hl_lim:=(tendsto_const_nhds (x:=2*R s*R' s)).sub hRR'_0
    have hlo_s : (2*(a ^ 2 - η))*s ≤ 2*R s*R' s:=by
      simpa using le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).const_mul (2*(a ^ 2 - η)))
        hl_lim (eventually_of_mem (Ioo_mem_nhdsGT hs_pos) fun u hu => (hsub_bd u hu).1)
    have hhi_s : 2*R s*R' s ≤ (2*(a ^ 2 + η))*s:=by
      simpa using le_of_tendsto_of_tendsto hl_lim
        ((tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).const_mul (2*(a ^ 2 + η)))
        (eventually_of_mem (Ioo_mem_nhdsGT hs_pos) fun u hu => (hsub_bd u hu).2)
    rw [Real.dist_eq, abs_lt]; constructor
    · have:=(le_div_iff₀ hs_pos).mpr (by linarith only [hlo_s] : (a ^ 2 - η)*s ≤ R s*R' s); dsimp only [η] at this; linarith only [this, hη']
    · have:=(div_le_iff₀ hs_pos).mpr (by linarith only [hhi_s] : R s*R' s ≤ (a ^ 2 + η)*s); dsimp only [η] at this; linarith only [this, hη']
  have hR_asy : Tendsto (fun s => R s/s) (𝓝[>] 0) (𝓝 a):=by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set η : ℝ:=min (a ^ 2/2) (a * ε / 2)
    have hη_pos : 0 < η:=lt_min (by positivity) (by positivity)
    have hev:=hRR'_div.eventually (Metric.ball_mem_nhds (a ^ 2) hη_pos)
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩:=Metric.eventually_nhds_iff.mp hev
    refine ⟨min δ ℓ, lt_min hδ_pos hℓ, fun s hs hds => ?_⟩
    have hs_pos : 0 < s:=hs
    have hs_lt_δ : s < δ:=by rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hds; exact lt_of_lt_of_le hds (min_le_left _ _)
    have hs_lt_ℓ : s < ℓ:=by rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hds; exact lt_of_lt_of_le hds (min_le_right _ _)
    have hsub_bd : ∀ u ∈ Ioo 0 s,
        (a ^ 2 - η)*(s ^ 2-u ^ 2) ≤ (R s) ^ 2-(R u) ^ 2 ∧
        (R s) ^ 2-(R u) ^ 2 ≤ (a ^ 2 + η)*(s ^ 2-u ^ 2):=fun u hu => by
      have hlo:=antitoneOn_Icc_hd (f:=fun x => (a ^ 2 - η)*x ^ 2-(R x) ^ 2)
        (f':=fun x => 2*(a ^ 2 - η)*x-2*R x*R' x)
        (fun x hx => ((((hasDerivAt_id x).pow 2).const_mul (a ^ 2 - η)).congr_deriv (by norm_num; ring) |>.sub
          (((hRd x ⟨lt_of_lt_of_le hu.1 hx.1, lt_of_le_of_lt hx.2 hs_lt_ℓ⟩).pow 2).congr_deriv (by norm_num))).hasDerivWithinAt)
        (fun x hx => by
          have hx_pos : 0 < x:=lt_trans hu.1 hx.1
          have hd:=hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]; exact lt_trans hx.2 hs_lt_δ) hx_pos
          rw [Real.dist_eq, abs_lt] at hd
          have:=(le_div_iff₀ hx_pos).mp (by linarith only [hd.1] : a ^ 2 - η ≤ R x*R' x/x); linarith only [this])
      have hhi:=antitoneOn_Icc_hd (f:=fun x => (R x) ^ 2-(a ^ 2 + η)*x ^ 2)
        (f':=fun x => 2*R x*R' x-2*(a ^ 2 + η)*x)
        (fun x hx => ((((hRd x ⟨lt_of_lt_of_le hu.1 hx.1, lt_of_le_of_lt hx.2 hs_lt_ℓ⟩).pow 2).congr_deriv (by norm_num)).sub
          ((((hasDerivAt_id x).pow 2).const_mul (a ^ 2 + η)).congr_deriv (by norm_num; ring))).hasDerivWithinAt)
        (fun x hx => by
          have hx_pos : 0 < x:=lt_trans hu.1 hx.1
          have hd:=hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]; exact lt_trans hx.2 hs_lt_δ) hx_pos
          rw [Real.dist_eq, abs_lt] at hd
          have:=(div_le_iff₀ hx_pos).mp (by linarith only [hd.2] : R x*R' x/x ≤ a ^ 2 + η); linarith only [this])
      exact ⟨by linarith [hlo ⟨le_rfl, hu.2.le⟩ ⟨hu.2.le, le_rfl⟩ hu.2.le],
             by linarith [hhi ⟨le_rfl, hu.2.le⟩ ⟨hu.2.le, le_rfl⟩ hu.2.le]⟩
    have hl_lim : Tendsto (fun u => (R s) ^ 2-(R u) ^ 2) (𝓝[>] 0) (𝓝 ((R s) ^ 2-0)) :=
      tendsto_const_nhds.sub (by simpa using hR_lim.pow 2)
    have hlo2 : (a ^ 2 - η)*s ^ 2 ≤ (R s) ^ 2:=by
      simpa using le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2)).const_mul (a ^ 2 - η))
        hl_lim (eventually_of_mem (Ioo_mem_nhdsGT hs_pos) fun u hu => (hsub_bd u hu).1)
    have hhi2 : (R s) ^ 2 ≤ (a ^ 2 + η)*s ^ 2:=by
      simpa using le_of_tendsto_of_tendsto hl_lim
        ((tendsto_const_nhds.sub ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2)).const_mul (a ^ 2 + η))
        (eventually_of_mem (Ioo_mem_nhdsGT hs_pos) fun u hu => (hsub_bd u hu).2)
    have hq_sq : |(R s/s) ^ 2-a ^ 2| ≤ η:=by
      rw [div_pow, abs_le]; constructor
      · rw [le_sub_iff_add_le]; have:=(le_div_iff₀ (sq_pos_of_pos hs_pos)).mpr hlo2; linarith
      · rw [sub_le_iff_le_add]; have:=(div_le_iff₀ (sq_pos_of_pos hs_pos)).mpr hhi2; linarith
    rw [Real.dist_eq]
    have hsum_gt : a < R s/s+a:=by linarith only [div_pos (hR_pos s ⟨hs_pos, hs_lt_ℓ⟩) hs_pos]
    have hfac : |R s/s-a| * (R s/s+a) = |(R s/s) ^ 2-a ^ 2|:=by
      rw [show (R s/s) ^ 2-a ^ 2=(R s/s-a)*(R s/s+a) by ring, abs_mul,
        abs_of_pos (lt_trans ha_pos hsum_gt)]
    have hcalc : |R s/s-a| * a < ε * a:=calc
      |R s/s-a| * a ≤ |R s/s-a| * (R s/s+a):=mul_le_mul_of_nonneg_left hsum_gt.le (abs_nonneg _)
      _ = |(R s/s) ^ 2-a ^ 2|:=hfac
      _ ≤ η:=hq_sq
      _ ≤ a * ε / 2:=min_le_right _ _
      _ < ε * a:=by linarith only [mul_pos ha_pos hε]
    exact lt_of_mul_lt_mul_right hcalc ha_pos.le
  have hR'_asy : Tendsto R' (𝓝[>] 0) (𝓝 a):=by
    have hquot : Tendsto (fun s => (R s*R' s/s)/(R s/s)) (𝓝[>] 0) (𝓝 (a ^ 2/a)) :=
      hRR'_div.div hR_asy ha_pos.ne'
    have hdiv_a : a ^ 2/a=a:=by rw [sq, mul_div_cancel_right₀ _ ha_pos.ne']
    rw [hdiv_a] at hquot
    refine hquot.congr' (eventually_of_mem (Ioo_mem_nhdsGT hℓ) fun s hs => ?_)
    field_simp [(hR_pos s hs).ne', hs.1.ne']
  exact ⟨hR_asy, hR'_asy⟩
end DShapeAsy
section ConvexPolar
lemma exists_angle_lift_C1_Ioo {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    {x y x' y' : ℝ → ℝ}
    (hxd : ∀ t ∈ Ioo a b, HasDerivAt x (x' t) t)
    (hyd : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hx'c : ContinuousOn x' (Ioo a b))
    (hy'c : ContinuousOn y' (Ioo a b))
    (hunit : ∀ t ∈ Ioo a b, (x t) ^ 2+(y t) ^ 2=1) :
    ∃ θ : ℝ → ℝ,
      (∀ t ∈ Ioo a b, HasDerivAt θ (x t*y' t-y t*x' t) t) ∧
      (∀ t ∈ Ioo a b, x t=Real.cos (θ t) ∧ y t=Real.sin (θ t)):=by
  let ω : ℝ → ℝ:=fun t => x t*y' t-y t*x' t
  have hxc : ContinuousOn x (Ioo a b):=fun t ht => (hxd t ht).continuousAt.continuousWithinAt
  have hyc : ContinuousOn y (Ioo a b):=fun t ht => (hyd t ht).continuousAt.continuousWithinAt
  have hωc : ContinuousOn ω (Ioo a b):=(hxc.mul hy'c).sub (hyc.mul hx'c)
  let z₀ : ℂ:=⟨x t₀, y t₀⟩
  have hz₀_n : ‖z₀‖=1:=by
    have hsq : ‖z₀‖ ^ 2=1:=by
      rw [Complex.sq_norm, Complex.normSq_apply]; simpa [z₀, sq] using hunit t₀ ht₀
    nlinarith [norm_nonneg z₀]
  let θ₀ : ℝ:=Complex.arg z₀
  have hθ₀ : x t₀=Real.cos θ₀ ∧ y t₀=Real.sin θ₀:=by
    have h:=Complex.norm_mul_cos_arg z₀
    have h2:=Complex.norm_mul_sin_arg z₀
    rw [hz₀_n, one_mul] at h h2
    exact ⟨h.symm, h2.symm⟩
  let θ : ℝ → ℝ:=fun t => θ₀ + ∫ s in t₀..t, ω s
  have hθd : ∀ t ∈ Ioo a b, HasDerivAt θ (ω t) t:=fun t ht => by
    have hsub : Icc (min t₀ t) (max t₀ t) ⊆ Ioo a b:=fun s hs =>
      ⟨lt_of_lt_of_le (lt_min ht₀.1 ht.1) hs.1, lt_of_le_of_lt hs.2 (max_lt ht₀.2 ht.2)⟩
    have hInt : IntervalIntegrable ω volume t₀ t :=
      (hωc.mono (by rw [uIcc]; exact hsub)).intervalIntegrable
    have hcontAt : ContinuousAt ω t:=hωc.continuousAt (isOpen_Ioo.mem_nhds ht)
    have hsm : StronglyMeasurableAtFilter ω (𝓝 t) volume:=by
      have:=hωc.stronglyMeasurableAtFilter_nhdsWithin (μ:=volume) measurableSet_Ioo t
      rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds ht)] at this
    have hprim:=integral_hasDerivAt_right hInt hsm hcontAt
    exact ((hasDerivAt_const t θ₀).add hprim).congr_deriv (zero_add _)
  let f : ℝ → ℝ:=fun t => x t*Real.cos (θ t)+y t*Real.sin (θ t)
  let g : ℝ → ℝ:=fun t => y t*Real.cos (θ t)-x t*Real.sin (θ t)
  have hxy_orth : ∀ t ∈ Ioo a b, x t*x' t+y t*y' t=0:=fun t ht => by
    have hd : HasDerivAt (fun s => (x s) ^ 2+(y s) ^ 2) (2*(x t*x' t+y t*y' t)) t :=
      (((hxd t ht).pow 2).add ((hyd t ht).pow 2)).congr_deriv (by ring)
    have hz:=hd.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => hunit s hs))
    linarith
  have hfd : ∀ t ∈ Ioo a b, HasDerivAt f 0 t:=fun t ht => by
    refine (((hxd t ht).mul ((Real.hasDerivAt_cos (θ t)).comp t (hθd t ht))).add
      ((hyd t ht).mul ((Real.hasDerivAt_sin (θ t)).comp t (hθd t ht)))).congr_deriv ?_
    dsimp only [ω]
    have hu:=hunit t ht; have ho:=hxy_orth t ht
    set ωt : ℝ:=x t*y' t-y t*x' t
    have h1 : x' t = -ωt*y t:=by dsimp only [ωt]; linear_combination -x' t*hu+x t*ho
    have h2 : y' t = ωt*x t:=by dsimp only [ωt]; linear_combination -y' t*hu+y t*ho
    dsimp only [Function.comp_apply]; rw [h1, h2]; ring
  have hgd : ∀ t ∈ Ioo a b, HasDerivAt g 0 t:=fun t ht => by
    refine (((hyd t ht).mul ((Real.hasDerivAt_cos (θ t)).comp t (hθd t ht))).sub
      ((hxd t ht).mul ((Real.hasDerivAt_sin (θ t)).comp t (hθd t ht)))).congr_deriv ?_
    dsimp only [ω]
    have hu:=hunit t ht; have ho:=hxy_orth t ht
    set ωt : ℝ:=x t*y' t-y t*x' t
    have h1 : x' t = -ωt*y t:=by dsimp only [ωt]; linear_combination -x' t*hu+x t*ho
    have h2 : y' t = ωt*x t:=by dsimp only [ωt]; linear_combination -y' t*hu+y t*ho
    dsimp only [Function.comp_apply]; rw [h1, h2]; ring
  have hf_eq : ∀ t ∈ Ioo a b, f t=1:=fun t ht => by
    have hc:=isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hfd s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hfd s hs).deriv) ht ht₀
    have h0 : f t₀=1:=by dsimp only [f]; dsimp only [θ]; simp only [integral_same, add_zero]; rw [← hθ₀.1, ← hθ₀.2]; nlinarith [hunit t₀ ht₀]
    rw [hc, h0]
  have hg_eq : ∀ t ∈ Ioo a b, g t=0:=fun t ht => by
    have hc:=isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hgd s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hgd s hs).deriv) ht ht₀
    have h0 : g t₀=0:=by dsimp only [g]; dsimp only [θ]; simp only [integral_same, add_zero]; rw [← hθ₀.1, ← hθ₀.2]; ring
    rw [hc, h0]
  refine ⟨θ, hθd, fun t ht => ?_⟩
  have hf1:=hf_eq t ht; have hg0:=hg_eq t ht
  dsimp only [f, g] at hf1 hg0
  have hcs:=Real.cos_sq_add_sin_sq (θ t)
  have he1 : x t-Real.cos (θ t)=0:=by
    have hsq : (x t-Real.cos (θ t)) ^ 2+(y t-Real.sin (θ t)) ^ 2=0:=by
      nlinarith [hunit t ht, hcs, hf1]
    nlinarith [sq_nonneg (x t-Real.cos (θ t)), sq_nonneg (y t-Real.sin (θ t)), hsq]
  have he2 : y t-Real.sin (θ t)=0:=by
    have hsq : (x t-Real.cos (θ t)) ^ 2+(y t-Real.sin (θ t)) ^ 2=0:=by
      nlinarith [hunit t ht, hcs, hf1]
    nlinarith [sq_nonneg (x t-Real.cos (θ t)), sq_nonneg (y t-Real.sin (θ t)), hsq]
  exact ⟨sub_eq_zero.mp he1, sub_eq_zero.mp he2⟩
lemma strictMonoOrAnti_of_continuousOn_injOn {S : Set ℝ} (hS : Convex ℝ S) {f : ℝ → ℝ}
    (hc : ContinuousOn f S) (hinj : Set.InjOn f S) :
    StrictMonoOn f S ∨ StrictAntiOn f S:=by
  have hno_mid : ∀ a b c, a ∈ S → b ∈ S → c ∈ S → a < b → b < c →
      (f a < f b ∧ f b < f c) ∨ (f c < f b ∧ f b < f a):=by
    intro a b c ha hb hc' hab hbc
    have hne1 : f a ≠ f b:=fun h => hab.ne (hinj ha hb h)
    have hne2 : f b ≠ f c:=fun h => hbc.ne (hinj hb hc' h)
    have hne3 : f a ≠ f c:=fun h => (hab.trans hbc).ne (hinj ha hc' h)
    rcases lt_or_gt_of_ne hne1 with h1 | h1 <;> rcases lt_or_gt_of_ne hne2 with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exfalso
      rcases lt_or_gt_of_ne hne3 with h3 | h3
      · obtain ⟨t, ht, hft⟩:=intermediate_value_Icc hab.le (hc.mono (hS.ordConnected.out ha hb)) ⟨h3.le, h2.le⟩
        have : t=c:=hinj (hS.ordConnected.out ha hb ht) hc' hft
        linarith [ht.2]
      · obtain ⟨t, ht, hft⟩:=intermediate_value_Icc' hbc.le (hc.mono (hS.ordConnected.out hb hc')) ⟨h3.le, h1.le⟩
        have : t=a:=hinj (hS.ordConnected.out hb hc' ht) ha hft
        linarith [ht.1]
    · exfalso
      rcases lt_or_gt_of_ne hne3 with h3 | h3
      · obtain ⟨t, ht, hft⟩:=intermediate_value_Icc hbc.le (hc.mono (hS.ordConnected.out hb hc')) ⟨h1.le, h3.le⟩
        have : t=a:=hinj (hS.ordConnected.out hb hc' ht) ha hft
        linarith [ht.1]
      · obtain ⟨t, ht, hft⟩:=intermediate_value_Icc' hab.le (hc.mono (hS.ordConnected.out ha hb)) ⟨h2.le, h3.le⟩
        have : t=c:=hinj (hS.ordConnected.out ha hb ht) hc' hft
        linarith [ht.2]
    · exact Or.inr ⟨h2, h1⟩
  by_cases hex : ∃ a b, a ∈ S ∧ b ∈ S ∧ a < b
  · obtain ⟨a₀, b₀, ha₀, hb₀, hab₀⟩:=hex
    have hcomp : ∀ x y z w, x ∈ S → y ∈ S → z ∈ S → w ∈ S → x < y → z < w → (f x < f y ↔ f z < f w):=by
      have hsame_l : ∀ p q r, p ∈ S → q ∈ S → r ∈ S → p < q → q < r → (f p < f q ↔ f q < f r):=fun p q r hp hq hr h1 h2 => by
        rcases hno_mid p q r hp hq hr h1 h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> constructor <;> intro _ <;> linarith
      have hsame_a : ∀ p q r, p ∈ S → q ∈ S → r ∈ S → p < q → p < r → (f p < f q ↔ f p < f r):=fun p q r hp hq hr h1 h2 => by
        rcases lt_trichotomy q r with hqr | rfl | hrq
        · have h:=hsame_l p q r hp hq hr h1 hqr
          constructor <;> intro hi
          · exact hi.trans (h.mp hi)
          · by_contra hn; push_neg at hn
            have hqp : f q < f p:=lt_of_le_of_ne hn (fun heq => h1.ne' (hinj hq hp heq))
            have hrq : f r < f q:=by
              rcases hno_mid p q r hp hq hr h1 hqr with ⟨h', _⟩ | ⟨h', _⟩
              · linarith
              · exact h'
            linarith
        · exact Iff.rfl
        · have h:=hsame_l p r q hp hr hq h2 hrq
          constructor <;> intro hi
          · by_contra hn; push_neg at hn
            have hlt : f r < f p:=lt_of_le_of_ne hn (fun heq => h2.ne' (hinj hr hp heq))
            have : f q < f r:=by linarith [(hno_mid p r q hp hr hq h2 hrq).resolve_left (fun ⟨h', _⟩ => by linarith)]
            linarith
          · exact hi.trans (h.mp hi)
      intro x y z w hx hy hz hw hxy hzw
      let hi:=max y w
      have hhi : hi ∈ S:=by dsimp only [hi]; rcases max_choice y w with h | h <;> rwa [h]
      have h1 : f x < f y ↔ f x < f hi:=by
        dsimp only [hi]; rcases max_choice y w with h | h
        · rw [h]
        · rw [h]; exact hsame_a x y w hx hy hw hxy (lt_of_lt_of_le hxy (h ▸ le_max_left y w))
      have h2 : f z < f w ↔ f z < f hi:=by
        dsimp only [hi]; rcases max_choice y w with h | h
        · rw [h]; exact hsame_a z w y hz hw hy hzw (lt_of_lt_of_le hzw (h ▸ le_max_right y w))
        · rw [h]
      have hsame_r : ∀ p q r, p ∈ S → q ∈ S → r ∈ S → p < r → q < r → (f p < f r ↔ f q < f r):=fun p q r hp hq hr h1 h2 => by
        rcases lt_trichotomy p q with hpq | rfl | hqp
        · have h:=hsame_l p q r hp hq hr hpq h2
          constructor <;> intro hh
          · rcases hno_mid p q r hp hq hr hpq h2 with ⟨_, hb⟩ | ⟨ha, _⟩ <;> [exact hb; linarith]
          · exact (h.mpr hh).trans hh
        · exact Iff.rfl
        · have h:=hsame_l q p r hq hp hr hqp h1
          constructor <;> intro hh
          · exact (h.mpr hh).trans hh
          · rcases hno_mid q p r hq hp hr hqp h1 with ⟨_, hb⟩ | ⟨ha, _⟩ <;> [exact hb; linarith]
      rw [h1, h2]
      exact hsame_r x z hi hx hz hhi (lt_of_lt_of_le hxy (le_max_left y w)) (lt_of_lt_of_le hzw (le_max_right y w))
    rcases lt_or_gt_of_ne (fun h => hab₀.ne (hinj ha₀ hb₀ h)) with hinc | hdec
    · exact Or.inl fun x hx y hy hxy => (hcomp x y a₀ b₀ hx hy ha₀ hb₀ hxy hab₀).mpr hinc
    · exact Or.inr fun x hx y hy hxy => lt_of_le_of_ne
        (not_lt.mp fun h => not_lt.mpr hdec.le ((hcomp x y a₀ b₀ hx hy ha₀ hb₀ hxy hab₀).mp h))
        (fun h => hxy.ne' (hinj hy hx h))
  · push_neg at hex
    exact Or.inl fun x hx y hy hxy => absurd hxy (not_lt_of_ge (hex x y hx hy))
lemma eq_add_int_mul_two_pi_of_cos_sin {a b : ℝ}
    (hc : Real.cos a=Real.cos b) (hs : Real.sin a=Real.sin b) :
    ∃ k : ℤ, a=b+(k : ℝ)*(2*π):=by
  have hsub : Real.cos (a-b)=1:=by rw [Real.cos_sub, hc, hs]; linarith [Real.cos_sq_add_sin_sq b]
  rw [Real.cos_eq_one_iff] at hsub
  obtain ⟨k, hk⟩:=hsub
  exact ⟨k, by linarith⟩
end ConvexPolar
section ConvexPolarB
set_option maxHeartbeats 1200000 in
lemma convex_polar_caseB {m : ℕ} (hm : 2 ≤ m) {L : ℝ} (hL_gt : π < L) (hL_le : L ≤ 2*π)
    {ψs : H1Per m} (hadm : ψs.Admissible) (hlt : ψs.energy < 1) (hpos : 0 < ψs.energy)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    {μ : EuclideanSpace ℝ (Fin m)} {ψ' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hd1 : ∀ s ∈ Ioo 0 L, HasDerivAt ψs.eval (ψ' s) s)
    (hd2 : ∀ s ∈ Ioo 0 L, HasDerivAt ψ' (-(ψs.energy • ψs.eval s)-forceTerm μ (ψs.eval s)) s)
    (hnz : ∀ s ∈ Ioo 0 L, ψs.eval s ≠ 0)
    (hzero : ∀ s ∈ Icc L (2*π), ψs.eval s=0)
    (hψ0 : ψs.eval 0=0)
    {e₁ e₂₀ : EuclideanSpace ℝ (Fin m)} {μ₀ : ℝ}
    (he₁ : ‖e₁‖=1) (he₂₀ : ‖e₂₀‖=1) (h12₀ : inner ℝ e₁ e₂₀=0)
    (hμ₀_pos : 0 < μ₀) (hμ_eq : μ = μ₀ • e₁)
    (hplan : ∀ s ∈ Ioo 0 L, ψs.eval s=inner ℝ e₁ (ψs.eval s) • e₁+inner ℝ e₂₀ (ψs.eval s) • e₂₀)
    (hplan' : ∀ s ∈ Ioo 0 L, ψ' s=inner ℝ e₁ (ψ' s) • e₁+inner ℝ e₂₀ (ψ' s) • e₂₀)
    (hmean_B : ∫ s in (0 : ℝ)..L, H1Per.signVec (ψs.eval s)=(-(2*π-L)) • e₁)
    (hmass_B : ∫ s in (0 : ℝ)..L, ‖ψs.eval s‖ ^ 2=1)
    (henergy_B : ∫ s in (0 : ℝ)..L, ‖ψ' s‖ ^ 2 = ψs.energy) :
    ∃ (e₂ : EuclideanSpace ℝ (Fin m)) (R R' θ : ℝ → ℝ) (E : ℝ),
      ‖e₂‖=1 ∧ inner ℝ e₁ e₂=0 ∧
      (∀ s ∈ Ioo 0 L, 0 < R s) ∧
      Tendsto R (𝓝[>] 0) (𝓝 0) ∧
      Tendsto R (𝓝[<] L) (𝓝 0) ∧
      (∀ s ∈ Ioo 0 L, HasDerivAt R (R' s) s) ∧
      (∀ s ∈ Ioo 0 L, HasDerivAt R' (R s*(deriv θ s) ^ 2 - ψs.energy*R s) s) ∧
      (∀ s ∈ Ioo 0 L, HasDerivAt θ (deriv θ s) s) ∧
      (∀ s ∈ Ioo 0 L, 0 < deriv θ s) ∧
      Tendsto θ (𝓝[>] 0) (𝓝 0) ∧
      Tendsto θ (𝓝[<] L) (𝓝 (2*π)) ∧
      ContinuousOn (deriv θ) (Ioo 0 L) ∧
      (∀ s ∈ Ioo 0 L, HasDerivAt (fun t => (R t) ^ 2*deriv θ t) (μ₀*Real.sin (θ s)) s) ∧
      (∀ s ∈ Ioo 0 L, (1/2)*((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) +
        (ψs.energy/2)*(R s) ^ 2 + μ₀*Real.cos (θ s)=E) ∧
      (∫ s in (0 : ℝ)..L, Real.cos (θ s) = -(2*π-L)) ∧
      (∫ s in (0 : ℝ)..L, Real.sin (θ s)=0) ∧
      (∫ s in (0 : ℝ)..L, (R s) ^ 2=1) ∧
      (∫ s in (0 : ℝ)..L, ((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) = ψs.energy):=by
  have h2pi:=Real.two_pi_pos
  have hL_pos : 0 < L:=lt_trans Real.pi_pos hL_gt
  have ⟨_, u, hum, hubd, husgn, huint⟩:=hadm
  have hu_int : IntervalIntegrable u volume 0 (2*π) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h2pi.le).mpr ((MemLp.of_bound hum 1 hubd).integrable one_le_two)
  have hu_eq_e1_out : ∀ᵐ s ∂(volume.restrict (Ioc L (2*π))), u s=e₁:=by
    have hL_int : ∫ s in (0 : ℝ)..L, u s=(-(2*π-L)) • e₁:=by
      rw [← hmean_B, integral_of_le hL_pos.le, integral_of_le hL_pos.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hL_le)) le_rfl) husgn,
        ae_restrict_mem measurableSet_Ioo] with s hs hsm
      exact hs (hnz s hsm)
    have htail_int : ∫ s in L..2*π, u s=(2*π-L) • e₁:=by
      have hadj:=integral_add_adjacent_intervals
        (hu_int.mono_set (by rw [uIcc_of_le hL_pos.le, uIcc_of_le h2pi.le]; exact Icc_subset_Icc_right hL_le))
        (hu_int.mono_set (by rw [uIcc_of_le hL_le, uIcc_of_le h2pi.le]; exact Icc_subset_Icc_left hL_pos.le))
      rw [huint, hL_int] at hadj
      have hneg:=eq_neg_of_add_eq_zero_right hadj
      rw [hneg, ← neg_smul, neg_neg]
    have htail_L1 : IntegrableOn u (Ioc L (2*π)) :=
      IntegrableOn.mono_set ((MemLp.of_bound hum 1 hubd).integrable one_le_two) (Ioc_subset_Ioc_left hL_pos.le)
    have hbd_tail : ∀ᵐ s ∂(volume.restrict (Ioc L (2*π))), ‖u s‖ ≤ 1 :=
      ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_left hL_pos.le) le_rfl) hubd
    have hdiff_int : IntegrableOn (fun s => 1-inner ℝ e₁ (u s)) (Ioc L (2*π)) :=
      (integrableOn_const (C:=(1 : ℝ)) (hs:=measure_Ioc_lt_top.ne)).sub
        ((innerSL ℝ e₁).integrable_comp htail_L1)
    have hnn : ∀ᵐ s ∂(volume.restrict (Ioc L (2*π))), 0 ≤ 1-inner ℝ e₁ (u s) :=
      hbd_tail.mono fun s hb => by
        have hle : inner ℝ e₁ (u s) ≤ 1:=(real_inner_le_norm e₁ (u s)).trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg e₁)).trans_eq (by rw [he₁, one_mul]))
        linarith only [hle]
    have hzero_int : ∫ s in Ioc L (2*π), (1-inner ℝ e₁ (u s))=0:=by
      rw [MeasureTheory.integral_sub (integrableOn_const (C:=(1 : ℝ)) (hs:=measure_Ioc_lt_top.ne))
            (by simpa [innerSL_apply_apply] using (innerSL ℝ e₁).integrable_comp htail_L1),
        setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hL_le]
      have hclm : ∫ s in Ioc L (2*π), inner ℝ e₁ (u s)=inner ℝ e₁ (∫ s in Ioc L (2*π), u s) :=
        (innerSL ℝ e₁).integral_comp_comm htail_L1
      rw [hclm, ← integral_of_le hL_le, htail_int, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he₁, one_pow, mul_one, sub_self]
    have hae0:=(MeasureTheory.integral_eq_zero_iff_of_nonneg_ae hnn hdiff_int).mp hzero_int
    filter_upwards [hae0, hbd_tail] with s hs hb
    have hin1 : inner ℝ e₁ (u s)=1:=by change 1-inner ℝ e₁ (u s)=0 at hs; linarith only [hs]
    have hsq : ‖u s-e₁‖ ^ 2 ≤ 0:=by
      rw [norm_sub_sq_real, he₁, one_pow, show inner ℝ (u s) e₁=inner ℝ e₁ (u s) from real_inner_comm e₁ (u s), hin1]
      nlinarith [norm_nonneg (u s), hb]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u s-e₁)]))
  classical
  let uB0 : ℝ → EuclideanSpace ℝ (Fin m):=fun s => if s ∈ Ioo 0 L then H1Per.signVec (ψs.eval s) else e₁
  let uB : ℝ → EuclideanSpace ℝ (Fin m):=perWrap uB0
  have huB_ae : uB =ᵐ[volume.restrict (Ioc 0 (2*π))] u:=by
    have h1 : ∀ᵐ s ∂(volume.restrict (Ioc 0 L)), uB0 s=u s:=by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hL_le)) le_rfl) husgn,
        ae_restrict_mem measurableSet_Ioo] with s hs hsm
      dsimp only [uB0]; rw [if_pos hsm]; exact (hs (hnz s hsm)).symm
    have h2 : ∀ᵐ s ∂(volume.restrict (Ioc L (2*π))), uB0 s=u s:=by
      filter_upwards [hu_eq_e1_out, ae_restrict_mem measurableSet_Ioc] with s hs hsm
      dsimp only [uB0]; rw [if_neg (fun h => not_lt_of_ge hsm.1.le h.2)]; exact hs.symm
    have hu_split : uB0 =ᵐ[volume.restrict (Ioc 0 (2*π))] u:=by
      have heq : Ioc (0 : ℝ) (2*π)=Ioc 0 L ∪ Ioc L (2*π):=(Ioc_union_Ioc_eq_Ioc hL_pos.le hL_le).symm
      rw [heq, EventuallyEq, ae_restrict_union_iff]; exact ⟨h1, h2⟩
    exact (perWrap_ae_eq uB0).trans hu_split
  have huB_norm : ∀ s, ‖uB s‖ ≤ 1:=fun s => by
    dsimp only [uB, perWrap, uB0]
    split_ifs
    · exact H1Per.signVec_norm_le_one _
    · exact he₁.le
  have huB_per : Function.Periodic uB (2*π):=perWrap_periodic uB0
  have huB_int_0 : ∫ s in (0 : ℝ)..2*π, uB s=0:=by
    rw [integral_of_le h2pi.le, MeasureTheory.integral_congr_ae huB_ae,
      ← integral_of_le h2pi.le, huint]
  have huB_int_Icc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2*π → IntervalIntegrable uB volume a b:=fun a b ha hab hb =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (IntegrableOn.mono_set (show IntegrableOn uB (Ioc 0 (2*π)) volume from Integrable.congr ((MemLp.of_bound hum 1 hubd).integrable one_le_two) huB_ae.symm) (Ioc_subset_Ioc ha hb))
  have huB_cont_Ioo : ContinuousOn (fun s => H1Per.signVec (ψs.eval s)) (Ioo 0 L):=fun s hs => by
    have hne:=hnz s hs
    exact (((ψs.eval_continuous.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hne)).smul ψs.eval_continuous.continuousAt).congr
      ((ψs.eval_continuous.continuousAt.eventually_ne hne).mono fun t ht => (H1Per.signVec_of_ne_zero ht).symm)).continuousWithinAt
  have huB_eq_Ioo : ∀ s ∈ Ioo 0 L, uB s=H1Per.signVec (ψs.eval s):=fun s hs => by
    dsimp only [uB]; rw [perWrap_eq_on_Ico uB0 ⟨hs.1.le, hs.2.trans_le hL_le⟩]; dsimp only [uB0]; rw [if_pos hs]
  let Γ : ℝ → EuclideanSpace ℝ (Fin m):=fun s => ∫ t in (0 : ℝ)..s, uB t
  have hΓ_0 : Γ 0=0:=integral_same
  have hΓ_2pi : Γ (2*π)=0:=huB_int_0
  have hΓ_on_tail : ∀ s ∈ Icc L (2*π), Γ s=(s-2*π) • e₁:=fun s hs => by
    have h1:=integral_add_adjacent_intervals
      (huB_int_Icc 0 s (le_rfl) (hL_pos.le.trans hs.1) hs.2)
      (huB_int_Icc s (2*π) (hL_pos.le.trans hs.1) hs.2 le_rfl)
    have htail : ∫ t in s..2*π, uB t=(2*π-s) • e₁:=by
      rw [integral_of_le hs.2, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have : ∫ t in Ioo s (2*π), uB t = ∫ _ in Ioo s (2*π), e₁ :=
        setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
          dsimp only [uB]
          rw [perWrap_eq_on_Ico uB0 ⟨(hL_pos.le.trans hs.1).trans ht.1.le, ht.2⟩]
          dsimp only [uB0]; rw [if_neg (fun h => not_lt_of_ge (hs.1.trans ht.1.le) h.2)]
      rw [this, setIntegral_const, Real.volume_real_Ioo_of_le hs.2]
    rw [htail, huB_int_0] at h1
    change ∫ t in (0 : ℝ)..s, uB t=_
    have:=eq_neg_of_add_eq_zero_left h1
    rw [this, ← neg_smul]; congr 1; ring
  have hΓ_L : Γ L=(-(2*π-L)) • e₁:=by
    have:=hΓ_on_tail L ⟨le_rfl, hL_le⟩; rw [this]; congr 1; ring
  have hΓ_d : ∀ s ∈ Ioo 0 L, HasDerivAt Γ (H1Per.signVec (ψs.eval s)) s:=fun s hs => by
    have hInt : IntervalIntegrable uB volume 0 s:=huB_int_Icc 0 s le_rfl hs.1.le (hs.2.le.trans hL_le)
    have hcontAt : ContinuousAt (fun t => H1Per.signVec (ψs.eval t)) s:=huB_cont_Ioo.continuousAt (isOpen_Ioo.mem_nhds hs)
    have hev : uB =ᶠ[𝓝 s] fun t => H1Per.signVec (ψs.eval t) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => huB_eq_Ioo t ht
    have hsm0 : StronglyMeasurableAtFilter (fun t => H1Per.signVec (ψs.eval t)) (𝓝 s) volume:=by
      have h1:=huB_cont_Ioo.stronglyMeasurableAtFilter_nhdsWithin (μ:=volume) isOpen_Ioo.measurableSet s
      rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hs)] at h1
    have hsmB : StronglyMeasurableAtFilter uB (𝓝 s) volume:=by
      obtain ⟨U, hU, hsmU⟩:=hsm0
      refine ⟨U ∩ Ioo 0 L, Filter.inter_mem hU (isOpen_Ioo.mem_nhds hs), ?_⟩
      refine (hsmU.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).congr ?_
      exact (ae_mono (Measure.restrict_mono inter_subset_right le_rfl)
          ((ae_restrict_mem isOpen_Ioo.measurableSet).mono fun t ht => (huB_eq_Ioo t ht).symm))
    exact (integral_hasDerivAt_right hInt hsmB (hcontAt.congr hev.symm)).congr_deriv (huB_eq_Ioo s hs)
  have hΓ_cont : ContinuousOn Γ (Icc 0 (2*π)):=by
    have hL1 : IntegrableOn uB (uIcc 0 (2*π)) volume:=by
      rw [uIcc_of_le h2pi.le]
      exact IntegrableOn.congr_set_ae (((MemLp.of_bound hum 1 hubd).integrable one_le_two).congr huB_ae.symm) Ioc_ae_eq_Icc.symm
    have:=continuousOn_primitive_interval (μ:=volume) hL1
    rwa [uIcc_of_le h2pi.le] at this
  let R : ℝ → ℝ:=fun s => ‖ψs.eval s‖
  let R' : ℝ → ℝ:=fun s => inner ℝ (ψs.eval s) (ψ' s)/R s
  have hR_pos : ∀ s ∈ Ioo 0 L, 0 < R s:=fun s hs => norm_pos_iff.mpr (hnz s hs)
  have hRd : ∀ s ∈ Ioo 0 L, HasDerivAt R (R' s) s:=fun s hs => by
    have hsq : HasDerivAt (fun t => ‖ψs.eval t‖ ^ 2) (2*inner ℝ (ψs.eval s) (ψ' s)) s:=by
      have heq : (fun t => ‖ψs.eval t‖ ^ 2)=fun t => inner ℝ (ψs.eval t) (ψs.eval t):=by
        ext t; exact (real_inner_self_eq_norm_sq _).symm
      rw [heq]; exact ((hd1 s hs).inner ℝ (hd1 s hs)).congr_deriv (by rw [real_inner_comm (ψ' s)]; ring)
    have heq : R=fun t => √ (‖ψs.eval t‖ ^ 2):=by ext t; exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq]; exact (hsq.sqrt (pow_ne_zero 2 (hR_pos s hs).ne')).congr_deriv (by
      dsimp only [R', R]; rw [Real.sqrt_sq (norm_nonneg _)]; field_simp [(hR_pos s hs).ne'])
  have hR_lim0 : Tendsto R (𝓝[>] 0) (𝓝 0):=by
    have h1:=(ψs.eval_continuous.norm.continuousAt (x:=0)).tendsto
    rw [hψ0, norm_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hR_limL : Tendsto R (𝓝[<] L) (𝓝 0):=by
    have h1:=(ψs.eval_continuous.norm.continuousAt (x:=L)).tendsto
    rw [hzero L ⟨le_rfl, hL_le⟩, norm_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have build_polar_B : ∀ (e₂ : EuclideanSpace ℝ (Fin m)), ‖e₂‖=1 → inner ℝ e₁ e₂=0 →
      (∀ s ∈ Ioo 0 L, ψs.eval s=inner ℝ e₁ (ψs.eval s) • e₁+inner ℝ e₂ (ψs.eval s) • e₂) →
      (∀ s ∈ Ioo 0 L, ψ' s=inner ℝ e₁ (ψ' s) • e₁+inner ℝ e₂ (ψ' s) • e₂) →
      ∃ θ : ℝ → ℝ,
        (∀ s ∈ Ioo 0 L, HasDerivAt θ (deriv θ s) s) ∧
        (∀ s ∈ Ioo 0 L, deriv θ s=(inner ℝ e₁ (ψs.eval s)*inner ℝ e₂ (ψ' s) -
          inner ℝ e₂ (ψs.eval s)*inner ℝ e₁ (ψ' s))/(R s) ^ 2) ∧
        ContinuousOn (deriv θ) (Ioo 0 L) ∧
        (∀ s ∈ Ioo 0 L, HasDerivAt (fun t => (R t) ^ 2*deriv θ t) (μ₀*Real.sin (θ s)) s) ∧
        (∀ s ∈ Ioo 0 L, inner ℝ e₁ (ψs.eval s)=R s*Real.cos (θ s) ∧
          inner ℝ e₂ (ψs.eval s)=R s*Real.sin (θ s)) ∧
        (∀ s ∈ Ioo 0 L, HasDerivAt R' (R s*(deriv θ s) ^ 2 - ψs.energy*R s) s) ∧
        (∀ s ∈ Ioo 0 L, (R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2=‖ψ' s‖ ^ 2):=by
    intro e₂ he₂ h12 hp hp'
    let ψ₁ : ℝ → ℝ:=fun s => inner ℝ e₁ (ψs.eval s)
    let ψ₂ : ℝ → ℝ:=fun s => inner ℝ e₂ (ψs.eval s)
    let ψ₁' : ℝ → ℝ:=fun s => inner ℝ e₁ (ψ' s)
    let ψ₂' : ℝ → ℝ:=fun s => inner ℝ e₂ (ψ' s)
    have h11 : inner ℝ e₁ e₁=1:=by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
    have h22 : inner ℝ e₂ e₂=1:=by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
    have h21 : inner ℝ e₂ e₁=0:=by rw [real_inner_comm]; exact h12
    have hR_sq : ∀ s ∈ Ioo 0 L, (ψ₁ s) ^ 2+(ψ₂ s) ^ 2=(R s) ^ 2:=fun s hs => by
      dsimp only [R]; rw [← real_inner_self_eq_norm_sq, hp s hs]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h11, h22, h12, h21]; dsimp only [ψ₁, ψ₂]; ring
    have hψ'_sq : ∀ s ∈ Ioo 0 L, (ψ₁' s) ^ 2+(ψ₂' s) ^ 2=‖ψ' s‖ ^ 2:=fun s hs => by
      rw [← real_inner_self_eq_norm_sq, hp' s hs]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h11, h22, h12, h21]; dsimp only [ψ₁', ψ₂']; ring
    have hψ₁_d : ∀ s ∈ Ioo 0 L, HasDerivAt ψ₁ (ψ₁' s) s:=fun s hs => by
      simpa [inner_zero_left] using (hasDerivAt_const s e₁).inner ℝ (hd1 s hs)
    have hψ₂_d : ∀ s ∈ Ioo 0 L, HasDerivAt ψ₂ (ψ₂' s) s:=fun s hs => by
      simpa [inner_zero_left] using (hasDerivAt_const s e₂).inner ℝ (hd1 s hs)
    have hψ₁'_d : ∀ s ∈ Ioo 0 L, HasDerivAt ψ₁' (-ψs.energy * ψ₁ s - μ₀*(ψ₂ s) ^ 2/(R s) ^ 3) s:=fun s hs => by
      have hd:=(hasDerivAt_const s e₁).inner ℝ (hd2 s hs)
      refine hd.congr_deriv ?_
      rw [inner_zero_left, add_zero, inner_sub_right, inner_neg_right, real_inner_smul_right]
      dsimp only [forceTerm]
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, H1Per.signVec_of_ne_zero (hnz s hs),
        real_inner_smul_right, hμ_eq, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he₁, one_pow, mul_one]
      have hne:=(hR_pos s hs).ne'
      have hsq:=hR_sq s hs
      have h1e : inner ℝ (ψs.eval s) e₁ = ψ₁ s:=real_inner_comm _ _
      rw [real_inner_smul_left, h1e]
      dsimp only [R, ψ₁, ψ₂] at hne hsq ⊢; field_simp [hne]
      linear_combination μ₀*hsq
    have hψ₂'_d : ∀ s ∈ Ioo 0 L, HasDerivAt ψ₂' (-ψs.energy * ψ₂ s + μ₀ * ψ₁ s * ψ₂ s/(R s) ^ 3) s:=fun s hs => by
      have hd:=(hasDerivAt_const s e₂).inner ℝ (hd2 s hs)
      refine hd.congr_deriv ?_
      rw [inner_zero_left, add_zero, inner_sub_right, inner_neg_right, real_inner_smul_right]
      dsimp only [forceTerm]
      have h1e : inner ℝ (ψs.eval s) e₁ = ψ₁ s:=real_inner_comm _ _
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, H1Per.signVec_of_ne_zero (hnz s hs),
        real_inner_smul_right, hμ_eq, real_inner_smul_right, real_inner_smul_right,
        h21, mul_zero, zero_sub, real_inner_smul_left, h1e]
      have hne:=(hR_pos s hs).ne'
      dsimp only [ψ₁, ψ₂, R]; field_simp [hne]; ring
    let x : ℝ → ℝ:=fun s => ψ₁ s/R s
    let y : ℝ → ℝ:=fun s => ψ₂ s/R s
    let x' : ℝ → ℝ:=fun s => (ψ₁' s*R s - ψ₁ s*R' s)/(R s) ^ 2
    let y' : ℝ → ℝ:=fun s => (ψ₂' s*R s - ψ₂ s*R' s)/(R s) ^ 2
    have hxd : ∀ s ∈ Ioo 0 L, HasDerivAt x (x' s) s:=fun s hs => (hψ₁_d s hs).div (hRd s hs) (hR_pos s hs).ne'
    have hyd : ∀ s ∈ Ioo 0 L, HasDerivAt y (y' s) s:=fun s hs => (hψ₂_d s hs).div (hRd s hs) (hR_pos s hs).ne'
    have hR'c : ContinuousOn R' (Ioo 0 L):=fun s hs => by
      have h1 : ContinuousAt ψs.eval s:=(hd1 s hs).continuousAt
      have h2 : ContinuousAt ψ' s:=(hd2 s hs).continuousAt
      exact ((h1.inner h2).div h1.norm (hR_pos s hs).ne').continuousWithinAt
    have hRc : ContinuousOn R (Ioo 0 L):=fun s hs => (hRd s hs).continuousAt.continuousWithinAt
    have hψ₁c : ContinuousOn ψ₁ (Ioo 0 L):=fun s hs => (hψ₁_d s hs).continuousAt.continuousWithinAt
    have hψ₂c : ContinuousOn ψ₂ (Ioo 0 L):=fun s hs => (hψ₂_d s hs).continuousAt.continuousWithinAt
    have hψ₁'c : ContinuousOn ψ₁' (Ioo 0 L):=fun s hs => (hψ₁'_d s hs).continuousAt.continuousWithinAt
    have hψ₂'c : ContinuousOn ψ₂' (Ioo 0 L):=fun s hs => (hψ₂'_d s hs).continuousAt.continuousWithinAt
    have hx'c : ContinuousOn x' (Ioo 0 L) :=
      ((hψ₁'c.mul hRc).sub (hψ₁c.mul hR'c)).div (hRc.pow 2) (fun s hs => pow_ne_zero 2 (hR_pos s hs).ne')
    have hy'c : ContinuousOn y' (Ioo 0 L) :=
      ((hψ₂'c.mul hRc).sub (hψ₂c.mul hR'c)).div (hRc.pow 2) (fun s hs => pow_ne_zero 2 (hR_pos s hs).ne')
    have hunit : ∀ s ∈ Ioo 0 L, (x s) ^ 2+(y s) ^ 2=1:=fun s hs => by
      dsimp only [x, y]; rw [div_pow, div_pow, ← add_div, hR_sq s hs, div_self (pow_ne_zero 2 (hR_pos s hs).ne')]
    obtain ⟨θ, hθ_raw, hxy_cs⟩:=exists_angle_lift_C1_Ioo (t₀:=L/2) ⟨by linarith, by linarith⟩ hxd hyd hx'c hy'c hunit
    have hω_eq : ∀ s ∈ Ioo 0 L, x s*y' s-y s*x' s=(ψ₁ s * ψ₂' s - ψ₂ s * ψ₁' s)/(R s) ^ 2:=fun s hs => by
      dsimp only [x, y, x', y']; field_simp [(hR_pos s hs).ne']; ring
    have hθd : ∀ s ∈ Ioo 0 L, HasDerivAt θ ((ψ₁ s * ψ₂' s - ψ₂ s * ψ₁' s)/(R s) ^ 2) s:=fun s hs =>
      (hθ_raw s hs).congr_deriv (hω_eq s hs)
    have hθ_deriv : ∀ s ∈ Ioo 0 L, deriv θ s=(ψ₁ s * ψ₂' s - ψ₂ s * ψ₁' s)/(R s) ^ 2:=fun s hs => (hθd s hs).deriv
    have hpol : ∀ s ∈ Ioo 0 L, ψ₁ s=R s*Real.cos (θ s) ∧ ψ₂ s=R s*Real.sin (θ s):=fun s hs =>
      ⟨((div_eq_iff (hR_pos s hs).ne').mp (hxy_cs s hs).1).trans (mul_comm _ _),
       ((div_eq_iff (hR_pos s hs).ne').mp (hxy_cs s hs).2).trans (mul_comm _ _)⟩
    have hθc : ContinuousOn (deriv θ) (Ioo 0 L) :=
      (((hψ₁c.mul hψ₂'c).sub (hψ₂c.mul hψ₁'c)).div (hRc.pow 2)
        (fun s hs => pow_ne_zero 2 (hR_pos s hs).ne')).congr hθ_deriv
    have hJ_d : ∀ s ∈ Ioo 0 L, HasDerivAt (fun t => (R t) ^ 2*deriv θ t) (μ₀*Real.sin (θ s)) s:=fun s hs => by
      have hev : (fun t => (R t) ^ 2*deriv θ t) =ᶠ[𝓝 s] fun t => ψ₁ t * ψ₂' t - ψ₂ t * ψ₁' t :=
        eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => by
          change (R t) ^ 2*deriv θ t=_; rw [hθ_deriv t ht]; exact mul_div_cancel₀ _ (pow_ne_zero 2 (hR_pos t ht).ne')
      refine ((((hψ₁_d s hs).mul (hψ₂'_d s hs)).sub ((hψ₂_d s hs).mul (hψ₁'_d s hs))).congr_of_eventuallyEq hev).congr_deriv ?_
      have hne:=(hR_pos s hs).ne'; have hsq:=hR_sq s hs
      have hterm : ψ₁ s*(-ψs.energy * ψ₂ s + μ₀ * ψ₁ s * ψ₂ s/R s ^ 3) - ψ₂ s*(-ψs.energy * ψ₁ s - μ₀ * ψ₂ s ^ 2/R s ^ 3) = μ₀ * ψ₂ s/R s:=by field_simp [hne]; linear_combination μ₀ * ψ₂ s*hsq
      calc ψ₁' s * ψ₂' s + ψ₁ s*(-ψs.energy * ψ₂ s + μ₀ * ψ₁ s * ψ₂ s/R s ^ 3) -
            (ψ₂' s * ψ₁' s + ψ₂ s*(-ψs.energy * ψ₁ s - μ₀ * ψ₂ s ^ 2/R s ^ 3))
          = ψ₁ s*(-ψs.energy * ψ₂ s + μ₀ * ψ₁ s * ψ₂ s/R s ^ 3) -
            ψ₂ s*(-ψs.energy * ψ₁ s - μ₀ * ψ₂ s ^ 2/R s ^ 3):=by ring
        _ = μ₀ * ψ₂ s/R s:=hterm
        _ = μ₀*Real.sin (θ s):=by rw [(hpol s hs).2]; field_simp [hne]
    have hkin : ∀ s ∈ Ioo 0 L, (R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2=‖ψ' s‖ ^ 2:=fun s hs => by
      have hR'eq : R' s=(ψ₁ s * ψ₁' s + ψ₂ s * ψ₂' s)/R s:=by
        dsimp only [R']; rw [hp s hs, hp' s hs]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          h11, h22, h12, h21]; dsimp only [ψ₁, ψ₂, ψ₁', ψ₂']; ring
      rw [hR'eq, hθ_deriv s hs, ← hψ'_sq s hs]
      have hne:=(hR_pos s hs).ne'; have hsq:=hR_sq s hs
      field_simp [hne]; linear_combination ((ψ₁' s) ^ 2+(ψ₂' s) ^ 2)*hsq
    have hR'd : ∀ s ∈ Ioo 0 L, HasDerivAt R' (R s*(deriv θ s) ^ 2 - ψs.energy*R s) s:=fun s hs => by
      have hev : R' =ᶠ[𝓝 s] fun t => (ψ₁ t * ψ₁' t + ψ₂ t * ψ₂' t)/R t :=
        eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => by
          dsimp only [R']; rw [hp t ht, hp' t ht]
          simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
            h11, h22, h12, h21]; dsimp only [ψ₁, ψ₂, ψ₁', ψ₂']; ring
      have hnum_d:=((hψ₁_d s hs).mul (hψ₁'_d s hs)).add ((hψ₂_d s hs).mul (hψ₂'_d s hs))
      refine ((hnum_d.div (hRd s hs) (hR_pos s hs).ne').congr_of_eventuallyEq hev).congr_deriv ?_
      have hne:=(hR_pos s hs).ne'; have hsq:=hR_sq s hs
      have hk:=hkin s hs; rw [← hψ'_sq s hs] at hk
      have hR'eq : R' s=(ψ₁ s * ψ₁' s + ψ₂ s * ψ₂' s)/R s:=hev.self_of_nhds
      have hRR' : ψ₁ s * ψ₁' s + ψ₂ s * ψ₂' s=R s*R' s:=by
        rw [hR'eq]; exact (mul_div_cancel₀ _ hne).symm
      have hval : (ψ₁' s * ψ₁' s + ψ₁ s*(-ψs.energy * ψ₁ s - μ₀ * ψ₂ s ^ 2/R s ^ 3)) +
          (ψ₂' s * ψ₂' s + ψ₂ s*(-ψs.energy * ψ₂ s + μ₀ * ψ₁ s * ψ₂ s/R s ^ 3)) =
          (ψ₁' s ^ 2 + ψ₂' s ^ 2) - ψs.energy*R s ^ 2:=by
        rw [← hsq]; field_simp [hne]; ring
      dsimp only [Pi.add_apply, Pi.mul_apply]
      rw [hval, hRR']
      exact (div_eq_iff (pow_ne_zero 2 hne)).mpr (by rw [← hk]; ring)
    exact ⟨θ, fun s hs => hθ_deriv s hs ▸ hθd s hs, hθ_deriv, hθc, hJ_d, hpol, hR'd, hkin⟩
  obtain ⟨θ₀, hθ₀d, hθ₀_deriv, hθ₀c, hJ₀d, hpol₀, hR'd0, hkin0⟩:=build_polar_B e₂₀ he₂₀ h12₀ hplan hplan'
  let nvec : ℝ → EuclideanSpace ℝ (Fin m):=fun α => Real.cos α • e₁+Real.sin α • e₂₀
  have hnvec_norm : ∀ α, ‖nvec α‖=1:=fun α => by
    have hsq : ‖nvec α‖ ^ 2=1:=by
      dsimp only [nvec]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        he₁, he₂₀, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, h12₀]
      linarith [Real.cos_sq_add_sin_sq α]
    nlinarith [norm_nonneg (nvec α)]
  have hnot_1d : ∀ α : ℝ, ¬ (∀ s ∈ Ioo 0 L, inner ℝ (nvec α) (ψs.eval s)=0):=by
    intro α hall
    let v₀:=(-Real.sin α) • e₁+Real.cos α • e₂₀
    have hv₀ : ‖v₀‖=1:=by
      have hsq : ‖v₀‖ ^ 2=1:=by
        dsimp only [v₀]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          he₁, he₂₀, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, h12₀]
        linarith [Real.cos_sq_add_sin_sq α]
      nlinarith [norm_nonneg v₀]
    have hspan : ∀ s ∈ Ioo 0 L, ψs.eval s=inner ℝ v₀ (ψs.eval s) • v₀:=fun s hs => by
      have hc0 : Real.cos α * inner ℝ e₁ (ψs.eval s)+Real.sin α * inner ℝ e₂₀ (ψs.eval s)=0:=by
        have:=hall s hs; dsimp only [nvec] at this; rwa [inner_add_left, real_inner_smul_left, real_inner_smul_left] at this
      have hcv : inner ℝ v₀ (ψs.eval s) = -Real.sin α * inner ℝ e₁ (ψs.eval s)+Real.cos α * inner ℝ e₂₀ (ψs.eval s):=by
        dsimp only [v₀]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hcs:=Real.cos_sq_add_sin_sq α
      conv_lhs => rw [hplan s hs]
      rw [hcv]; dsimp only [v₀]; rw [smul_add, smul_smul, smul_smul]
      congr 1
      · congr 1; linear_combination inner ℝ e₁ (ψs.eval s)*(-hcs)+Real.cos α * hc0
      · congr 1; linear_combination inner ℝ e₂₀ (ψs.eval s)*(-hcs)+Real.sin α * hc0
    have hnz_f : ∀ s ∈ Ioo 0 L, inner ℝ v₀ (ψs.eval s) ≠ 0:=fun s hs hz => hnz s hs (by rw [hspan s hs, hz, zero_smul])
    have hmid : L/2 ∈ Ioo 0 L:=⟨by linarith, by linarith⟩
    have hc_f : Continuous (fun s => inner ℝ v₀ (ψs.eval s)):=continuous_const.inner ψs.eval_continuous
    have hconst_sgn : (∀ s ∈ Ioo 0 L, 0 < inner ℝ v₀ (ψs.eval s)) ∨ (∀ s ∈ Ioo 0 L, inner ℝ v₀ (ψs.eval s) < 0):=by
      by_cases hp : 0 < inner ℝ v₀ (ψs.eval (L/2))
      · left; intro s hs; by_contra hle; push_neg at hle
        have hlt_s:=lt_of_le_of_ne hle (hnz_f s hs)
        obtain ⟨t, ht, h0⟩:=intermediate_value_uIcc (a:=s) (b:=L/2) hc_f.continuousOn
          (by rw [Set.mem_uIcc]; exact Or.inl ⟨hlt_s.le, hp.le⟩)
        have ht_in : t ∈ Ioo 0 L:=⟨lt_of_lt_of_le (lt_min hs.1 hmid.1) ht.1, lt_of_le_of_lt ht.2 (max_lt hs.2 hmid.2)⟩
        exact hnz_f t ht_in h0
      · right; push_neg at hp; have hn0:=lt_of_le_of_ne hp (hnz_f (L/2) hmid)
        intro s hs; by_contra hge; push_neg at hge
        have hpos_s:=lt_of_le_of_ne hge (hnz_f s hs).symm
        obtain ⟨t, ht, h0⟩:=intermediate_value_uIcc (a:=L/2) (b:=s) hc_f.continuousOn
          (by rw [Set.mem_uIcc]; exact Or.inl ⟨hn0.le, hpos_s.le⟩)
        have ht_in : t ∈ Ioo 0 L:=⟨lt_of_lt_of_le (lt_min hmid.1 hs.1) ht.1, lt_of_le_of_lt ht.2 (max_lt hmid.2 hs.2)⟩
        exact hnz_f t ht_in h0
    have hnorm_eq : L=2*π-L:=by
      rcases hconst_sgn with hpf | hnf
      · have h1 : ∫ s in (0 : ℝ)..L, H1Per.signVec (ψs.eval s)=L • v₀:=by
          rw [integral_of_le hL_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ s in Ioo 0 L, H1Per.signVec (ψs.eval s) = ∫ _ in Ioo 0 L, v₀ :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by
              rw [H1Per.signVec_of_ne_zero (hnz s hs), hspan s hs, norm_smul, hv₀, mul_one,
                Real.norm_of_nonneg (hpf s hs).le, smul_smul, inv_mul_cancel₀ (hpf s hs).ne', one_smul]
          rw [this, setIntegral_const, Real.volume_real_Ioo_of_le hL_pos.le, sub_zero]
        rw [hmean_B] at h1
        have:=congrArg norm h1
        rw [norm_smul, norm_smul, hv₀, he₁, mul_one, mul_one,
          Real.norm_of_nonneg hL_pos.le, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith only [hL_le] : 0 ≤ 2*π-L)] at this
        exact this.symm
      · have h1 : ∫ s in (0 : ℝ)..L, H1Per.signVec (ψs.eval s)=(-L) • v₀:=by
          rw [integral_of_le hL_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ s in Ioo 0 L, H1Per.signVec (ψs.eval s) = ∫ _ in Ioo 0 L, (-v₀) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by
              rw [H1Per.signVec_of_ne_zero (hnz s hs), hspan s hs, norm_smul, hv₀, mul_one,
                Real.norm_of_nonpos (hnf s hs).le, smul_smul,
                show (-(inner ℝ v₀ (ψs.eval s)))⁻¹ * inner ℝ v₀ (ψs.eval s) = -1 by have hne:=(hnf s hs).ne'; field_simp [hne], neg_one_smul]
          rw [this, setIntegral_const, Real.volume_real_Ioo_of_le hL_pos.le, sub_zero, smul_neg, neg_smul]
        rw [hmean_B] at h1
        have:=congrArg norm h1
        rw [norm_smul, norm_smul, hv₀, he₁, mul_one, mul_one] at this
        simp only [Real.norm_eq_abs, abs_neg, abs_of_nonneg hL_pos.le, abs_of_nonneg (by linarith only [hL_le] : 0 ≤ 2*π-L)] at this
        exact this.symm
    linarith [hL_gt]
  let h : ℝ → ℝ → ℝ:=fun α s => inner ℝ (nvec α) (Γ s)
  have hh_cont : ContinuousOn (Function.uncurry h) (Set.univ ×ˢ Icc (0 : ℝ) (2*π)) :=
    (((Real.continuous_cos.comp continuous_fst).smul continuous_const |>.add
      ((Real.continuous_sin.comp continuous_fst).smul continuous_const)).continuousOn).inner
      (hΓ_cont.comp continuous_snd.continuousOn (fun p hp => hp.2))
  have hh_α_c : ∀ s ∈ Icc (0 : ℝ) (2*π), Continuous (fun α => h α s):=fun s _ =>
    ((Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)).inner continuous_const
  let M : ℝ → ℝ:=fun α => sSup (h α '' Icc 0 (2*π))
  have hM_le : ∀ α s, s ∈ Icc (0 : ℝ) (2*π) → h α s ≤ M α:=fun α s hs =>
    le_csSup (isCompact_Icc.image_of_continuousOn (hh_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨mem_univ α, ht⟩))).bddAbove ⟨s, hs, rfl⟩
  have hM_att : ∀ α, ∃ s ∈ Icc (0 : ℝ) (2*π), h α s=M α:=fun α =>
    (isCompact_Icc.image_of_continuousOn (hh_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨mem_univ α, ht⟩))).sSup_mem ⟨h α 0, 0, ⟨le_rfl, h2pi.le⟩, rfl⟩
  have hh_diff : ∀ α β s, s ∈ Icc (0 : ℝ) (2*π) → |h β s-h α s| ≤ 2*(2*π) * |β - α|:=fun α β s hs => by
    dsimp only [h]; rw [← inner_sub_left]
    have hΓ_bd : ‖Γ s‖ ≤ 2*π:=by
      dsimp only [Γ]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) fun x _ => huB_norm x).trans
        (by rw [one_mul, sub_zero, abs_of_nonneg hs.1]; exact hs.2)
    have hn_d : ‖nvec β - nvec α‖ ≤ 2 * |β - α|:=by
      dsimp only [nvec]
      rw [show Real.cos β • e₁+Real.sin β • e₂₀-(Real.cos α • e₁+Real.sin α • e₂₀) =
        (Real.cos β - Real.cos α) • e₁+(Real.sin β - Real.sin α) • e₂₀ by rw [sub_smul, sub_smul]; abel]
      exact (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, he₁, he₂₀, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
        linarith [show |Real.cos β - Real.cos α| ≤ |β - α| by simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul β α,
                  show |Real.sin β - Real.sin α| ≤ |β - α| by simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul β α])
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hn_d hΓ_bd (norm_nonneg _) (by positivity) |>.trans_eq (by ring))
  have hM_cont : Continuous M:=by
    rw [Metric.continuous_iff]; intro α ε hε
    refine ⟨ε / (4*π+1), by positivity, fun β hβ => ?_⟩
    rw [Real.dist_eq, abs_lt] at *
    obtain ⟨s₁, hs₁, hm1⟩:=hM_att β
    obtain ⟨s₂, hs₂, hm2⟩:=hM_att α
    have h1:=hh_diff α β s₁ hs₁; have h2:=hh_diff α β s₂ hs₂
    have hmul : 2*(2*π) * |β - α| < ε:=by
      have habs : |β - α| < ε / (4*π+1):=abs_lt.mpr hβ
      calc 2*(2*π) * |β - α| ≤ (4*π+1) * |β - α|:=mul_le_mul_of_nonneg_right (by linarith only []) (abs_nonneg (β - α))
        _ < (4*π+1)*(ε / (4*π+1)):=mul_lt_mul_of_pos_left habs (by positivity)
        _ = ε:=mul_div_cancel₀ ε (by positivity)
    exact ⟨by linarith [hM_le β s₂ hs₂, (abs_le.mp h2).1], by linarith [hM_le α s₁ hs₁, (abs_le.mp h1).2]⟩
  have hh_d : ∀ α s, s ∈ Ioo 0 L → HasDerivAt (h α) (Real.cos (θ₀ s - α)) s:=fun α s hs => by
    refine ((hasDerivAt_const s (nvec α)).inner ℝ (hΓ_d s hs)).congr_deriv ?_
    rw [inner_zero_left, add_zero]; dsimp only [nvec]
    rw [H1Per.signVec_of_ne_zero (hnz s hs), inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, (hpol₀ s hs).1, (hpol₀ s hs).2, Real.cos_sub]
    have hne : ‖ψs.eval s‖ ≠ 0:=norm_ne_zero_iff.mpr (hnz s hs)
    field_simp [hne]; ring
  have hstat : ∀ α s, s ∈ Ioo 0 L → h α s=M α → inner ℝ (nvec α) (ψs.eval s)=0:=fun α s hs hms => by
    have hloc : IsLocalMax (h α) s:=eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => by
      rw [hms]; exact hM_le α t ⟨ht.1.le, ht.2.le.trans hL_le⟩
    have hc0:=hloc.hasDerivAt_eq_zero (hh_d α s hs)
    have heq : inner ℝ (nvec α) (H1Per.signVec (ψs.eval s))=Real.cos (θ₀ s - α):=by
      dsimp only [nvec]
      rw [H1Per.signVec_of_ne_zero (hnz s hs), inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, (hpol₀ s hs).1, (hpol₀ s hs).2, Real.cos_sub]
      have hne : ‖ψs.eval s‖ ≠ 0:=norm_ne_zero_iff.mpr (hnz s hs)
      field_simp [hne]; ring
    rw [← heq, H1Per.signVec_of_ne_zero (hnz s hs), real_inner_smul_right] at hc0
    exact (mul_eq_zero.mp hc0).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (hnz s hs)))
  have hno_ds : ∀ α a b, 0 ≤ a → a < b → b ≤ L → (a ∈ Ioo 0 L ∨ b ∈ Ioo 0 L) →
      h α a=M α → h α b=M α → False:=fun α a b ha hab hb hor hma hmb => by
    have hψa : inner ℝ (nvec α) (ψs.eval a)=0:=by
      rcases ha.eq_or_lt with rfl | hpos_a
      · rw [hψ0, inner_zero_right]
      · exact hstat α a ⟨hpos_a, hab.trans_le hb⟩ hma
    have hψb : inner ℝ (nvec α) (ψs.eval b)=0:=by
      rcases hb.eq_or_lt with rfl | hlt_b
      · rw [hzero b ⟨le_rfl, hL_le⟩, inner_zero_right]
      · exact hstat α b ⟨lt_of_le_of_lt ha hab, hlt_b⟩ hmb
    have hchord : inner ℝ (nvec α) (∫ s in a..b, u s)=0:=by
      have heq_u : ∫ s in a..b, u s = Γ b - Γ a:=by
        rw [integral_of_le hab.le]
        have hu_eq : ∫ s in Ioc a b, u s = ∫ s in Ioc a b, uB s :=
          MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc ha (hb.trans hL_le)) le_rfl) huB_ae.symm)
        rw [hu_eq, ← integral_of_le hab.le]
        exact eq_sub_of_add_eq' (integral_add_adjacent_intervals
          (huB_int_Icc 0 a le_rfl ha (hab.le.trans (hb.trans hL_le)))
          (huB_int_Icc a b ha hab.le (hb.trans hL_le)))
      rw [heq_u, inner_sub_right]; change h α b-h α a=0; rw [hmb, hma, sub_self]
    have hpair : ∃ s₁ ∈ Ioo 0 L, s₁=a ∨ s₁=b:=by
      rcases hor with ha' | hb'
      · exact ⟨a, ha', Or.inl rfl⟩
      · exact ⟨b, hb', Or.inr rfl⟩
    obtain ⟨s₁, hs₁, hend⟩:=hpair
    have horth:=(reflect_minimizer_orth (by omega : 1 ≤ m) hL_gt hL_le hadm hlt hpos hmin hd1 hd2 hnz hzero (fun _ => hψ0)
      hum hubd husgn huint (hnvec_norm α) ha hab (hb.trans hL_le) hs₁ hend hψa hψb hchord).1
    exact hnot_1d α horth
  let N : Set ℝ:={α : ℝ | max (h α 0) (h α L) < M α}
  have hN_open : IsOpen N :=
    isOpen_lt
      ((((Real.continuous_cos.smul (continuous_const (y:=e₁))).add (Real.continuous_sin.smul (continuous_const (y:=e₂₀)))).inner (continuous_const (y:=Γ 0))).max
       (((Real.continuous_cos.smul (continuous_const (y:=e₁))).add (Real.continuous_sin.smul (continuous_const (y:=e₂₀)))).inner (continuous_const (y:=Γ L))))
      hM_cont
  have hN_iff : ∀ α, α ∈ N ↔ ∃ s ∈ Ioo 0 L, h α s=M α:=fun α => by
    constructor
    · intro hltN
      dsimp only [N, mem_setOf_eq] at hltN
      obtain ⟨s, hs, hms⟩:=hM_att α
      refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun h0 => absurd hms (ne_of_lt (by rw [← h0]; exact (le_max_left (h α 0) (h α L)).trans_lt hltN)), ?_⟩, hms⟩
      by_contra hge; push_neg at hge
      have hlin : h α s=(s-2*π)*Real.cos α:=by
        dsimp only [h, nvec]; rw [hΓ_on_tail s ⟨hge, hs.2⟩, real_inner_smul_right,
          inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, he₁, one_pow, mul_one, real_inner_comm e₁ e₂₀, h12₀, mul_zero, add_zero]
      have h0_val : h α 0=0:=by dsimp only [h]; rw [hΓ_0, inner_zero_right]
      have hL_val : h α L=(L-2*π)*Real.cos α:=by
        dsimp only [h, nvec]; rw [hΓ_L, real_inner_smul_right, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, he₁, one_pow, mul_one, real_inner_comm e₁ e₂₀, h12₀, mul_zero, add_zero]; ring
      have hle_end : h α s ≤ max (h α 0) (h α L):=by
        rw [hlin, h0_val, hL_val]
        rcases le_total (Real.cos α) 0 with hc | hc
        · exact (show (s-2*π)*Real.cos α ≤ (L-2*π)*Real.cos α by nlinarith).trans (le_max_right _ _)
        · exact (show (s-2*π)*Real.cos α ≤ 0 by nlinarith [hs.2]).trans (le_max_left _ _)
      exact absurd hms (ne_of_lt (hle_end.trans_lt hltN))
    · rintro ⟨s, hs, hms⟩
      exact max_lt
        (lt_of_le_of_ne (hM_le α 0 ⟨le_rfl, h2pi.le⟩) fun h0 => hno_ds α 0 s le_rfl hs.1 hs.2.le (Or.inr hs) h0 hms)
        (lt_of_le_of_ne (hM_le α L ⟨hL_pos.le, hL_le⟩) fun hL => hno_ds α s L hs.1.le hs.2 le_rfl (Or.inl hs) hms hL)
  have hN_per : ∀ (k : ℤ) α, α + (k : ℝ)*(2*π) ∈ N ↔ α ∈ N:=fun k α => by
    have hpe : ∀ s, h (α + (k : ℝ)*(2*π)) s=h α s:=fun s => by
      dsimp only [h, nvec]; rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    have hMp : M (α + (k : ℝ)*(2*π))=M α:=by dsimp only [M]; congr 1; ext y; simp [hpe]
    simp only [N, mem_setOf_eq, hpe, hMp]
  have hN_ne : N.Nonempty:=by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hle1 : ∀ s ∈ Ioo 0 L, h (π/2) s ≤ 0:=fun s hs => by
      have hnot : π/2 ∉ N:=by rw [hemp]; exact Set.notMem_empty _
      simp only [N, mem_setOf_eq, not_lt] at hnot
      have h0 : h (π/2) 0=0:=by dsimp only [h]; rw [hΓ_0, inner_zero_right]
      have hLv : h (π/2) L=0:=by
        dsimp only [h, nvec]; rw [hΓ_L, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add,
          real_inner_smul_right, real_inner_comm e₁ e₂₀, h12₀, mul_zero]
      rw [h0, hLv, max_self] at hnot
      exact (hM_le (π/2) s ⟨hs.1.le, hs.2.le.trans hL_le⟩).trans hnot
    have hle2 : ∀ s ∈ Ioo 0 L, 0 ≤ h (π/2) s:=fun s hs => by
      have hnot : -(π/2) ∉ N:=by rw [hemp]; exact Set.notMem_empty _
      simp only [N, mem_setOf_eq, not_lt] at hnot
      have h0 : h (-(π/2)) 0=0:=by dsimp only [h]; rw [hΓ_0, inner_zero_right]
      have hLv : h (-(π/2)) L=0:=by
        dsimp only [h, nvec]; rw [hΓ_L, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
          zero_smul, zero_add, real_inner_smul_right, real_inner_smul_left, real_inner_comm e₁ e₂₀, h12₀, mul_zero, mul_zero]
      rw [h0, hLv, max_self] at hnot
      have hneg : h (-(π/2)) s = -h (π/2) s:=by
        dsimp only [h, nvec]; rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp [inner_neg_left]
      have:=(hM_le (-(π/2)) s ⟨hs.1.le, hs.2.le.trans hL_le⟩).trans hnot
      linarith
    refine hnot_1d (π/2) fun s hs => ?_
    have hz:=(hh_d (π/2) s hs).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => le_antisymm (hle1 t ht) (hle2 t ht)))
    have heq : inner ℝ (nvec (π/2)) (H1Per.signVec (ψs.eval s))=Real.cos (θ₀ s-π/2):=by
      dsimp only [nvec]
      rw [H1Per.signVec_of_ne_zero (hnz s hs), inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, (hpol₀ s hs).1, (hpol₀ s hs).2, Real.cos_sub]
      have hne : ‖ψs.eval s‖ ≠ 0:=norm_ne_zero_iff.mpr (hnz s hs)
      field_simp [hne]; ring
    rw [← heq, H1Per.signVec_of_ne_zero (hnz s hs), real_inner_smul_right] at hz
    exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (hR_pos s hs).ne')
  let f : ℝ → ℝ:=fun α => if hα : α ∈ N then ((hN_iff α).mp hα).choose else L/2
  have hf_spec : ∀ α ∈ N, f α ∈ Ioo 0 L ∧ h α (f α)=M α:=fun α hα => by
    dsimp only [f]; rw [dif_pos hα]; exact ((hN_iff α).mp hα).choose_spec
  have hf_uniq : ∀ α s, α ∈ N → s ∈ Ioo 0 L → h α s=M α → s=f α:=fun α s hα hs hms => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno_ds α s (f α) hs.1.le hlt (hf_spec α hα).1.2.le (Or.inl hs) hms (hf_spec α hα).2
    · exact hno_ds α (f α) s (hf_spec α hα).1.1.le hgt hs.2.le (Or.inl (hf_spec α hα).1) (hf_spec α hα).2 hms
  have hf_cont : ContinuousOn f N:=by
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_iff_continuousAt.mpr fun ⟨α, hα⟩ => ?_
    by_contra hnc; rw [Metric.continuousAt_iff] at hnc; push_neg at hnc
    obtain ⟨δ, hδ_pos, hδ⟩:=hnc
    choose y hy_d hy_far using fun n : ℕ => hδ (1/((n : ℝ)+1)) (by positivity)
    obtain ⟨tlim, htlim_m, φ, hφ, htlim⟩:=isCompact_Icc.tendsto_subseq
      (x:=fun n => f (y n).1) (fun n => Ioo_subset_Icc_self (hf_spec (y n).1 (y n).2).1)
    have hy_lim : Tendsto (fun n => (y (φ n)).1) atTop (𝓝 α):=by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop) (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun n => (hy_d (φ n)).le.trans_eq' (by simp [Subtype.dist_eq, Real.dist_eq]))
    have htl_max : h α tlim=M α:=tendsto_nhds_unique
      ((hh_cont.continuousWithinAt ⟨mem_univ α, Icc_subset_Icc_right hL_le htlim_m⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hy_lim.prodMk_nhds htlim)
          (Eventually.of_forall fun n => ⟨mem_univ _, Icc_subset_Icc_right hL_le (Ioo_subset_Icc_self (hf_spec _ (y (φ n)).2).1)⟩))
        |>.congr fun n => (hf_spec _ (y (φ n)).2).2)
      (hM_cont.continuousAt.tendsto.comp hy_lim)
    have htl_in : tlim ∈ Ioo 0 L :=
      ⟨lt_of_le_of_ne htlim_m.1 fun h0 => hno_ds α 0 (f α) le_rfl (hf_spec α hα).1.1 (hf_spec α hα).1.2.le
          (Or.inr (hf_spec α hα).1) (h0 ▸ htl_max) (hf_spec α hα).2,
       lt_of_le_of_ne htlim_m.2 fun hL => hno_ds α (f α) L (hf_spec α hα).1.1.le (hf_spec α hα).1.2 le_rfl
          (Or.inl (hf_spec α hα).1) (hf_spec α hα).2 (hL ▸ htl_max)⟩
    have hteq : tlim=f α:=hf_uniq α tlim hα htl_in htl_max
    rw [hteq] at htlim
    obtain ⟨n, hn⟩:=(htlim.eventually (Metric.ball_mem_nhds (f α) hδ_pos)).exists
    have hfar:=hy_far (φ n); dsimp only [Set.domRestrict_apply] at hfar; dsimp only [Function.comp_apply] at hn; rw [Real.dist_eq] at hfar; rw [Real.dist_eq] at hn; linarith only [hfar, hn]
  have h2nd : ∀ α ∈ N, Real.cos (θ₀ (f α) - α)=0 ∧ 0 ≤ Real.sin (θ₀ (f α) - α)*deriv θ₀ (f α):=fun α hα => by
    have hs:=(hf_spec α hα).1; have hms:=(hf_spec α hα).2
    have hloc : IsLocalMax (h α) (f α):=eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => by
      rw [hms]; exact hM_le α t ⟨ht.1.le, ht.2.le.trans hL_le⟩
    have hc0 : Real.cos (θ₀ (f α) - α)=0:=hloc.hasDerivAt_eq_zero (hh_d α (f α) hs)
    refine ⟨hc0, ?_⟩
    by_contra hneg; push_neg at hneg
    have hsd : HasDerivAt (fun t => Real.cos (θ₀ t - α)) (-Real.sin (θ₀ (f α) - α)*deriv θ₀ (f α)) (f α):=by
      have h1 : HasDerivAt (fun t => θ₀ t - α) (deriv θ₀ (f α)) (f α):=(hθ₀d (f α) hs).sub_const α
      exact (Real.hasDerivAt_cos (θ₀ (f α) - α)).comp (f α) h1
    have hlimR:=(hasDerivAt_iff_tendsto_slope.mp hsd).mono_left (nhdsWithin_mono (f α) fun x hx => ne_of_gt hx)
    have hev_p : ∀ᶠ t in 𝓝[>] (f α), 0 < Real.cos (θ₀ t - α):=by
      filter_upwards [hlimR.eventually (lt_mem_nhds (by linarith : 0 < -Real.sin (θ₀ (f α) - α)*deriv θ₀ (f α))),
        self_mem_nhdsWithin] with t ht hgt
      rw [slope_def_field, hc0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hgt)] at ht; exact ht
    rw [eventually_nhdsWithin_iff] at hev_p
    obtain ⟨δ, hδ, hδp⟩:=Metric.eventually_nhds_iff.mp hev_p
    set r:=min (δ / 2) ((L-f α)/2)
    have hr_pos : 0 < r:=lt_min (by linarith) (by linarith [hs.2])
    have hinc:=strictMonoOn_of_deriv_pos (convex_Icc (f α) (f α + r))
      (fun t ht => (hh_d α t ⟨lt_of_lt_of_le hs.1 ht.1, lt_of_le_of_lt ht.2 (by linarith [min_le_right (δ / 2) ((L-f α)/2), hs.2])⟩).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hh_d α t ⟨lt_trans hs.1 ht.1, lt_trans ht.2 (by linarith [min_le_right (δ / 2) ((L-f α)/2), hs.2])⟩).deriv]
        exact hδp (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2, min_le_left (δ / 2) ((L-f α)/2)]) ht.1)
    have hlt':=hinc ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    linarith [hM_le α (f α + r) ⟨by linarith [hs.1], by linarith [min_le_right (δ / 2) ((L-f α)/2), hs.2, hL_le]⟩]
  obtain ⟨α₀, hα₀⟩:=hN_ne
  let sgn : ℝ → ℝ:=fun α => Real.sin (θ₀ (f α) - α)
  have hsgn_pm : ∀ α ∈ N, sgn α = 1 ∨ sgn α = -1:=fun α hα => by
    have hc0:=(h2nd α hα).1
    have hcs:=Real.cos_sq_add_sin_sq (θ₀ (f α) - α)
    rw [hc0] at hcs
    exact sq_eq_one_iff.mp (by dsimp only [sgn]; linarith only [hcs])
  have hsgn_const_on : ∀ {I : Set ℝ}, IsPreconnected I → I ⊆ N → ∀ α β, α ∈ I → β ∈ I → sgn α = sgn β:=by
    intro I hIc hIN α β hαI hβI
    have hθ_c0 : ContinuousOn θ₀ (Ioo 0 L):=fun s hs => (hθ₀d s hs).continuousAt.continuousWithinAt
    have hsc : ContinuousOn sgn I:=Real.continuous_sin.comp_continuousOn
      ((hθ_c0.comp (hf_cont.mono hIN) (fun x hx => (hf_spec x (hIN hx)).1)).sub continuousOn_id)
    have himg_c : IsPreconnected (sgn '' I):=hIc.image sgn hsc
    by_contra hne
    have hmid : (0 : ℝ) ∈ sgn '' I:=by
      rcases hsgn_pm α (hIN hαI) with h1 | h1 <;> rcases hsgn_pm β (hIN hβI) with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · exact himg_c.Icc_subset ⟨β, hβI, h2⟩ ⟨α, hαI, h1⟩ ⟨by norm_num, by norm_num⟩
      · exact himg_c.Icc_subset ⟨α, hαI, h1⟩ ⟨β, hβI, h2⟩ ⟨by norm_num, by norm_num⟩
      · exact absurd (h1.trans h2.symm) hne
    obtain ⟨γ, hγI, hγ0⟩:=hmid
    rcases hsgn_pm γ (hIN hγI) with h1 | h1 <;> linarith
  have hNc_ne : (Icc α₀ (α₀+2*π) \ N).Nonempty:=by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hemp
    have hinj_Ico : ∀ {p q : ℝ}, p ≤ q → q-p < 2*π → Icc p q ⊆ N → Set.InjOn f (Icc p q) :=
      fun {p q} _ hlen hsub α₁ h1 α₂ h2 heq => by
        have hc1:=(h2nd α₁ (hsub h1)).1; have hc2:=(h2nd α₂ (hsub h2)).1
        have hs1:=hsgn_const_on isPreconnected_Icc hsub α₁ α₂ h1 h2
        dsimp only [sgn] at hs1
        rw [heq] at hc1 hs1
        obtain ⟨k, hk⟩:=eq_add_int_mul_two_pi_of_cos_sin (hc1.trans hc2.symm) hs1
        have hsub_eq : α₂ - α₁=(k : ℝ)*(2*π):=by linarith
        have hk1 : -1 < k:=by exact_mod_cast (by nlinarith [h1.2, h2.1, hlen, h2pi] : (-1 : ℝ) < k)
        have hk2 : k < 1:=by exact_mod_cast (by nlinarith [h1.1, h2.2, hlen, h2pi] : (k : ℝ) < 1)
        linarith [show α₂ - α₁=0 by rw [hsub_eq, show k=0 by omega]; simp]
    have hL_sub : Icc α₀ (α₀+π) ⊆ N:=fun x hx => hemp ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
    have hR_sub : Icc (α₀+π) (α₀+2*π) ⊆ N:=fun x hx => hemp ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have h_same_dir : (StrictMonoOn f (Icc α₀ (α₀+π)) ∧ StrictMonoOn f (Icc (α₀+π) (α₀+2*π))) ∨
        (StrictAntiOn f (Icc α₀ (α₀+π)) ∧ StrictAntiOn f (Icc (α₀+π) (α₀+2*π))):=by
      have hmid_mem : α₀+π ∈ N:=hemp ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hsL:=strictMonoOrAnti_of_continuousOn_injOn (convex_Icc _ _) (hf_cont.mono hL_sub) (hinj_Ico (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hL_sub)
      have hsR:=strictMonoOrAnti_of_continuousOn_injOn (convex_Icc _ _) (hf_cont.mono hR_sub) (hinj_Ico (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hR_sub)
      have hM_sub : Icc (α₀+π/2) (α₀+3*π/2) ⊆ N:=fun x hx => hemp ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
      have hsM:=strictMonoOrAnti_of_continuousOn_injOn (convex_Icc _ _) (hf_cont.mono hM_sub) (hinj_Ico (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hM_sub)
      rcases hsL with h1 | h1 <;> rcases hsR with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exfalso
        have hlt1 : f (α₀+π/2) < f (α₀+π):=h1 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [Real.pi_pos])
        have hlt2 : f (α₀+3*π/2) < f (α₀+π):=h2 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
        rcases hsM with hm | ha
        · linarith only [hlt2, hm ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos] : α₀+π < α₀+3*π/2)]
        · linarith only [hlt1, ha ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos] : α₀+π/2 < α₀+π)]
      · exfalso
        have hlt1 : f (α₀+π) < f (α₀+π/2):=h1 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [Real.pi_pos])
        have hlt2 : f (α₀+π) < f (α₀+3*π/2):=h2 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
        rcases hsM with hm | ha
        · linarith only [hlt1, hm ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos] : α₀+π/2 < α₀+π)]
        · linarith only [hlt2, ha ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos] : α₀+π < α₀+3*π/2)]
      · exact Or.inr ⟨h1, h2⟩
    have hf_per : f (α₀+2*π)=f α₀:=by
      have hm : α₀+2*π ∈ N:=by simpa using (hN_per 1 α₀).mpr hα₀
      have hpe : ∀ s, h (α₀+2*π) s=h α₀ s:=fun s => by dsimp only [h, nvec]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
      have hMp : M (α₀+2*π)=M α₀:=by dsimp only [M]; congr 1; ext y; simp [hpe]
      exact (hf_uniq (α₀+2*π) (f α₀) hm (hf_spec α₀ hα₀).1 (by rw [hpe, hMp]; exact (hf_spec α₀ hα₀).2)).symm
    rcases h_same_dir with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith [h1 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [Real.pi_pos]),
        h2 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [Real.pi_pos])]
    · linarith [h1 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [Real.pi_pos]),
        h2 ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [Real.pi_pos])]
  obtain ⟨α₁, hα₁_m, hα₁_out⟩:=hNc_ne
  let SL : Set ℝ:={α : ℝ | α ≤ α₀ ∧ α ∉ N}
  let SR : Set ℝ:={α : ℝ | α₀ ≤ α ∧ α ∉ N}
  have hSL_ne : SL.Nonempty:=⟨α₁-2*π, by linarith [hα₁_m.2], fun hmem => hα₁_out (by
    simpa [sub_add_cancel] using (hN_per 1 (α₁-2*π)).mpr hmem)⟩
  have hSR_ne : SR.Nonempty:=⟨α₁, hα₁_m.1, hα₁_out⟩
  have hSL_cl : IsClosed SL:=isClosed_Iic.inter hN_open.isClosed_compl
  have hSR_cl : IsClosed SR:=isClosed_Ici.inter hN_open.isClosed_compl
  set a : ℝ:=sSup SL
  set b : ℝ:=sInf SR
  have ha_mem : a ∈ SL:=hSL_cl.csSup_mem hSL_ne ⟨α₀, fun _ hx => hx.1⟩
  have hb_mem : b ∈ SR:=hSR_cl.csInf_mem hSR_ne ⟨α₀, fun _ hx => hx.1⟩
  have ha_lt : a < α₀:=lt_of_le_of_ne ha_mem.1 fun heq => ha_mem.2 (heq ▸ hα₀)
  have hb_gt : α₀ < b:=lt_of_le_of_ne hb_mem.1 fun heq => hb_mem.2 (heq.symm ▸ hα₀)
  have hab_len : b-a ≤ 2*π:=by
    have h1 : α₁-2*π ≤ a:=le_csSup ⟨α₀, fun _ hx => hx.1⟩ ⟨by linarith [hα₁_m.2], fun hmem => hα₁_out (by
      simpa [sub_add_cancel] using (hN_per 1 (α₁-2*π)).mpr hmem)⟩
    have h2 : b ≤ α₁:=csInf_le ⟨α₀, fun _ hx => hx.1⟩ ⟨hα₁_m.1, hα₁_out⟩
    linarith
  have hIoo_sub : Ioo a b ⊆ N:=fun α hα => by
    by_contra hnot
    rcases le_total α α₀ with hle | hge
    · linarith [le_csSup ⟨α₀, fun _ hx => hx.1⟩ (show α ∈ SL from ⟨hle, hnot⟩), hα.1]
    · linarith [csInf_le ⟨α₀, fun _ hx => hx.1⟩ (show α ∈ SR from ⟨hge, hnot⟩), hα.2]
  have hsgn_ab : ∀ α ∈ Ioo a b, sgn α = sgn α₀:=fun α hα =>
    hsgn_const_on isPreconnected_Ioo hIoo_sub α α₀ hα ⟨ha_lt, hb_gt⟩
  have hf_inj : Set.InjOn f (Ioo a b):=fun α₁ h1 α₂ h2 heq => by
    have hc1:=(h2nd α₁ (hIoo_sub h1)).1; have hc2:=(h2nd α₂ (hIoo_sub h2)).1
    have hs1:=(hsgn_ab α₁ h1).trans (hsgn_ab α₂ h2).symm
    dsimp only [sgn] at hs1
    rw [heq] at hc1 hs1
    obtain ⟨k, hk⟩:=eq_add_int_mul_two_pi_of_cos_sin (hc1.trans hc2.symm) hs1
    have hsub : α₂ - α₁=(k : ℝ)*(2*π):=by linarith
    have hk1 : -1 < k:=by exact_mod_cast (by nlinarith [h1.2, h2.1, hab_len, h2pi] : (-1 : ℝ) < k)
    have hk2 : k < 1:=by exact_mod_cast (by nlinarith [h1.1, h2.2, hab_len, h2pi] : (k : ℝ) < 1)
    linarith [show α₂ - α₁=0 by rw [hsub, show k=0 by omega]; simp]
  have hθ_lin : ∃ c₀ : ℝ, ∀ α ∈ Ioo a b, θ₀ (f α) = α + c₀:=by
    have hθ_c0 : ContinuousOn θ₀ (Ioo 0 L):=fun s hs => (hθ₀d s hs).continuousAt.continuousWithinAt
    have hdiff_c : ContinuousOn (fun α => θ₀ (f α) - α) (Ioo a b) :=
      (hθ_c0.comp (hf_cont.mono hIoo_sub) (fun x hx => (hf_spec x (hIoo_sub hx)).1)).sub continuousOn_id
    have hloc_c : ∀ α ∈ Ioo a b, ∀ᶠ β in 𝓝 α, θ₀ (f β) - β = θ₀ (f α) - α:=fun α hα => by
      have hc:=(hdiff_c.continuousAt (isOpen_Ioo.mem_nhds hα))
      obtain ⟨δ, hδ, hδc⟩:=Metric.continuousAt_iff.mp hc π Real.pi_pos
      filter_upwards [isOpen_Ioo.mem_nhds hα, Metric.ball_mem_nhds α hδ] with β hβ hclose
      have h1:=(h2nd α (hIoo_sub hα)).1; have h2:=(h2nd β (hIoo_sub hβ)).1
      have hs:=(hsgn_ab α hα).trans (hsgn_ab β hβ).symm
      obtain ⟨k, hk⟩:=eq_add_int_mul_two_pi_of_cos_sin (h1.trans h2.symm) hs
      have hd : |(θ₀ (f β) - β)-(θ₀ (f α) - α)| < π:=by
        have hr:=hδc (Metric.mem_ball.mp hclose)
        rw [Real.dist_eq] at hr; exact hr
      have hk1 : -1 < k:=by exact_mod_cast (by nlinarith only [hk, (abs_lt.mp hd).2, Real.pi_pos] : (-1 : ℝ) < k)
      have hk2 : k < 1:=by exact_mod_cast (by nlinarith only [hk, (abs_lt.mp hd).1, Real.pi_pos] : (k : ℝ) < 1)
      have hk0 : k=0:=by omega
      rw [hk, hk0]; simp
    refine ⟨θ₀ (f α₀) - α₀, fun α hα => ?_⟩
    have hc:=isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => ((hasDerivAt_const x (θ₀ (f x)-x)).congr_of_eventuallyEq (hloc_c x hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => ((hasDerivAt_const x (θ₀ (f x)-x)).congr_of_eventuallyEq (hloc_c x hx)).deriv) hα ⟨ha_lt, hb_gt⟩
    linarith
  obtain ⟨c₀, hc₀⟩:=hθ_lin
  have hf_surj : f '' Ioo a b=Ioo 0 L:=by
    have hsub_img : f '' Ioo a b ⊆ Ioo 0 L:=by rintro _ ⟨α, hα, rfl⟩; exact (hf_spec α (hIoo_sub hα)).1
    have hlim_end : ∀ (α_end : ℝ) (s_end : ℝ), (𝓝[Ioo a b] α_end).NeBot → α_end ∉ N →
        Tendsto f (𝓝[Ioo a b] α_end) (𝓝 s_end) → s_end=0 ∨ s_end=L:=fun α_end s_end hne_b hout hlim => by
      haveI:=hne_b
      have hm : s_end ∈ Icc 0 L:=isClosed_Icc.mem_of_tendsto hlim
        (eventually_of_mem self_mem_nhdsWithin fun α hα => Ioo_subset_Icc_self (hf_spec α (hIoo_sub hα)).1)
      have hmax : h α_end s_end=M α_end:=tendsto_nhds_unique
        ((hh_cont.continuousWithinAt ⟨mem_univ α_end, Icc_subset_Icc_right hL_le hm⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hlim)
            (eventually_of_mem self_mem_nhdsWithin fun α hα => ⟨mem_univ _, Icc_subset_Icc_right hL_le (Ioo_subset_Icc_self (hf_spec α (hIoo_sub hα)).1)⟩))
          |>.congr' (eventually_of_mem self_mem_nhdsWithin fun α hα => (hf_spec α (hIoo_sub hα)).2))
        (hM_cont.continuousAt.tendsto.comp (tendsto_id.mono_left nhdsWithin_le_nhds))
      by_contra hne; push_neg at hne
      exact hout ((hN_iff α_end).mpr ⟨s_end, ⟨lt_of_le_of_ne hm.1 (Ne.symm hne.1), lt_of_le_of_ne hm.2 hne.2⟩, hmax⟩)
    have hnb_a : (𝓝[Ioo a b] a).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by linarith only [ha_lt, hb_gt])]; exact ⟨le_rfl, by linarith only [ha_lt, hb_gt]⟩)
    have hnb_b : (𝓝[Ioo a b] b).NeBot:=mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by linarith only [ha_lt, hb_gt])]; exact ⟨by linarith only [ha_lt, hb_gt], le_rfl⟩)
    have hne_img : (f '' Ioo a b).Nonempty:=⟨f α₀, α₀, ⟨ha_lt, hb_gt⟩, rfl⟩
    rcases strictMonoOrAnti_of_continuousOn_injOn (convex_Ioo a b) (hf_cont.mono hIoo_sub) hf_inj with hmono | hanti
    · have hbdd_l : BddBelow (f '' Ioo a b):=⟨0, by rintro _ ⟨α, hα, rfl⟩; exact (hf_spec α (hIoo_sub hα)).1.1.le⟩
      have hbdd_r : BddAbove (f '' Ioo a b):=⟨L, by rintro _ ⟨α, hα, rfl⟩; exact (hf_spec α (hIoo_sub hα)).1.2.le⟩
      set sa:=sInf (f '' Ioo a b); set sb:=sSup (f '' Ioo a b)
      have hsa_lim : Tendsto f (𝓝[Ioo a b] a) (𝓝 sa) :=
        tendsto_order.mpr ⟨fun y hy => eventually_of_mem self_mem_nhdsWithin fun α hα =>
            hy.trans_le (csInf_le hbdd_l ⟨α, hα, rfl⟩),
          fun y hy => by
            obtain ⟨_, ⟨β, hβ, rfl⟩, hlt⟩:=exists_lt_of_csInf_lt hne_img hy
            filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hβ.1), self_mem_nhdsWithin] with α hltα hα
            exact (hmono hα hβ hltα).trans hlt⟩
      have hsb_lim : Tendsto f (𝓝[Ioo a b] b) (𝓝 sb) :=
        tendsto_order.mpr ⟨fun y hy => by
            obtain ⟨_, ⟨β, hβ, rfl⟩, hgt⟩:=exists_lt_of_lt_csSup hne_img hy
            filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hβ.2), self_mem_nhdsWithin] with α hgtα hα
            exact hgt.trans (hmono hβ hα hgtα),
          fun y hy => eventually_of_mem self_mem_nhdsWithin fun α hα =>
            (le_csSup hbdd_r ⟨α, hα, rfl⟩).trans_lt hy⟩
      have hsa_le : sa < sb:=lt_of_le_of_lt (csInf_le hbdd_l ⟨(a + α₀)/2, ⟨by linarith only [ha_lt], by linarith only [ha_lt, hb_gt]⟩, rfl⟩)
        (lt_of_lt_of_le (hmono ⟨by linarith only [ha_lt], by linarith only [ha_lt, hb_gt]⟩ ⟨ha_lt, hb_gt⟩ (by linarith only [ha_lt])) (le_csSup hbdd_r ⟨α₀, ⟨ha_lt, hb_gt⟩, rfl⟩))
      have hsa_0 : sa=0:=(hlim_end a sa hnb_a ha_mem.2 hsa_lim).resolve_right fun hL => by
        linarith only [hsa_le, hL, csSup_le hne_img (by rintro _ ⟨α, hα, rfl⟩; exact (hf_spec α (hIoo_sub hα)).1.2.le)]
      have hsb_L : sb=L:=(hlim_end b sb hnb_b hb_mem.2 hsb_lim).resolve_left fun h0 => by
        linarith only [hsa_le, h0, le_csInf hne_img (by rintro _ ⟨α, hα, rfl⟩; exact (hf_spec α (hIoo_sub hα)).1.1.le)]
      refine Set.Subset.antisymm hsub_img fun s hs => ?_
      obtain ⟨_, ⟨β₁, hβ₁, rfl⟩, h1⟩:=exists_lt_of_csInf_lt hne_img (hsa_0 ▸ hs.1)
      obtain ⟨_, ⟨β₂, hβ₂, rfl⟩, h2⟩:=exists_lt_of_lt_csSup hne_img (hsb_L ▸ hs.2)
      have hleβ : β₁ ≤ β₂:=by
        by_contra hgt; push_neg at hgt; linarith only [h1, h2, hmono hβ₂ hβ₁ hgt]
      obtain ⟨α, hα, hfs⟩:=intermediate_value_Icc hleβ
        ((hf_cont.mono hIoo_sub).mono (fun x hx => ⟨hβ₁.1.trans_le hx.1, hx.2.trans_lt hβ₂.2⟩)) ⟨h1.le, h2.le⟩
      exact ⟨α, ⟨hβ₁.1.trans_le hα.1, hα.2.trans_lt hβ₂.2⟩, hfs⟩
    · have hbdd_l : BddBelow (f '' Ioo a b):=⟨0, by rintro _ ⟨α, hα, rfl⟩; exact (hf_spec α (hIoo_sub hα)).1.1.le⟩
      have hbdd_r : BddAbove (f '' Ioo a b):=⟨L, by rintro _ ⟨α, hα, rfl⟩; exact (hf_spec α (hIoo_sub hα)).1.2.le⟩
      set sa:=sSup (f '' Ioo a b); set sb:=sInf (f '' Ioo a b)
      have hsa_lim : Tendsto f (𝓝[Ioo a b] a) (𝓝 sa) :=
        tendsto_order.mpr ⟨fun y hy => by
            obtain ⟨_, ⟨β, hβ, rfl⟩, hgt⟩:=exists_lt_of_lt_csSup hne_img hy
            filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hβ.1), self_mem_nhdsWithin] with α hltα hα
            exact hgt.trans (hanti hα hβ hltα),
          fun y hy => eventually_of_mem self_mem_nhdsWithin fun α hα =>
            (le_csSup hbdd_r ⟨α, hα, rfl⟩).trans_lt hy⟩
      have hsb_lim : Tendsto f (𝓝[Ioo a b] b) (𝓝 sb) :=
        tendsto_order.mpr ⟨fun y hy => eventually_of_mem self_mem_nhdsWithin fun α hα =>
            hy.trans_le (csInf_le hbdd_l ⟨α, hα, rfl⟩),
          fun y hy => by
            obtain ⟨_, ⟨β, hβ, rfl⟩, hlt⟩:=exists_lt_of_csInf_lt hne_img hy
            filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hβ.2), self_mem_nhdsWithin] with α hgtα hα
            exact (hanti hβ hα hgtα).trans hlt⟩
      have hsb_lt : sb < sa:=lt_of_le_of_lt (csInf_le hbdd_l ⟨α₀, ⟨ha_lt, hb_gt⟩, rfl⟩)
        (lt_of_lt_of_le (hanti ⟨by linarith only [ha_lt], by linarith only [ha_lt, hb_gt]⟩ ⟨ha_lt, hb_gt⟩ (by linarith only [ha_lt])) (le_csSup hbdd_r ⟨(a + α₀)/2, ⟨by linarith only [ha_lt], by linarith only [ha_lt, hb_gt]⟩, rfl⟩))
      have hsa_L : sa=L:=(hlim_end a sa hnb_a ha_mem.2 hsa_lim).resolve_left fun h0 => by
        linarith only [hsb_lt, h0, le_csInf hne_img (by rintro _ ⟨α, hα, rfl⟩; exact (hf_spec α (hIoo_sub hα)).1.1.le)]
      have hsb_0 : sb=0:=(hlim_end b sb hnb_b hb_mem.2 hsb_lim).resolve_right fun hL => by
        linarith only [hsb_lt, hL, csSup_le hne_img (by rintro _ ⟨α, hα, rfl⟩; exact (hf_spec α (hIoo_sub hα)).1.2.le)]
      refine Set.Subset.antisymm hsub_img fun s hs => ?_
      obtain ⟨_, ⟨β₁, hβ₁, rfl⟩, h1⟩:=exists_lt_of_lt_csSup hne_img (hsa_L ▸ hs.2)
      obtain ⟨_, ⟨β₂, hβ₂, rfl⟩, h2⟩:=exists_lt_of_csInf_lt hne_img (hsb_0 ▸ hs.1)
      have hleβ : β₁ ≤ β₂:=by
        by_contra hgt; push_neg at hgt; linarith only [h1, h2, hanti hβ₂ hβ₁ hgt]
      obtain ⟨α, hα, hfs⟩:=intermediate_value_Icc' hleβ
        ((hf_cont.mono hIoo_sub).mono (fun x hx => ⟨hβ₁.1.trans_le hx.1, hx.2.trans_lt hβ₂.2⟩)) ⟨h2.le, h1.le⟩
      exact ⟨α, ⟨hβ₁.1.trans_le hα.1, hα.2.trans_lt hβ₂.2⟩, hfs⟩
  have hθ₀_strict : (∀ s ∈ Ioo 0 L, 0 < deriv θ₀ s) ∨ (∀ s ∈ Ioo 0 L, deriv θ₀ s < 0):=by
    have hnon_zero : ∀ s ∈ Ioo 0 L, ((∀ t ∈ Ioo 0 L, 0 ≤ deriv θ₀ t) ∨ (∀ t ∈ Ioo 0 L, deriv θ₀ t ≤ 0)) →
        deriv θ₀ s ≠ 0:=fun s hs hsign h0 => by
      have hsin0 : Real.sin (θ₀ s)=0:=by
        rcases hsign with hnn | hnp
        · have hloc : IsLocalMin (fun t => (R t) ^ 2*deriv θ₀ t) s :=
            eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => by
              dsimp only; rw [h0, mul_zero]; exact mul_nonneg (sq_nonneg _) (hnn t ht)
          exact (mul_eq_zero.mp (hloc.hasDerivAt_eq_zero (hJ₀d s hs))).resolve_left hμ₀_pos.ne'
        · have hloc : IsLocalMax (fun t => (R t) ^ 2*deriv θ₀ t) s :=
            eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => by
              dsimp only; rw [h0, mul_zero]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hnp t ht)
          exact (mul_eq_zero.mp (hloc.hasDerivAt_eq_zero (hJ₀d s hs))).resolve_left hμ₀_pos.ne'
      have hψ2_0 : inner ℝ e₂₀ (ψs.eval s)=0:=by rw [(hpol₀ s hs).2, hsin0, mul_zero]
      have hψ2'_0 : inner ℝ e₂₀ (ψ' s)=0:=by
        have h1:=hθ₀_deriv s hs; rw [h0, hψ2_0, zero_mul, sub_zero] at h1
        have h2:=(div_eq_zero_iff.mp h1.symm).resolve_right (pow_ne_zero 2 (hR_pos s hs).ne')
        have hcos_ne : Real.cos (θ₀ s) ≠ 0:=fun hc => by
          have hcs:=Real.cos_sq_add_sin_sq (θ₀ s); rw [hsin0, hc] at hcs; norm_num at hcs
        exact (mul_eq_zero.mp h2).resolve_left (by rw [(hpol₀ s hs).1]; exact mul_ne_zero (hR_pos s hs).ne' hcos_ne)
      have hμ_o : inner ℝ e₂₀ μ = 0:=by rw [hμ_eq, real_inner_smul_right, real_inner_comm e₁ e₂₀, h12₀, mul_zero]
      exact hnot_1d (π/2) fun t ht => by
        dsimp only [nvec]; rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add]
        exact el_stays_in_span3 hd1 hd2 hnz hs hψ2_0 hψ2'_0 hμ_o t ht
    rcases hsgn_pm α₀ hα₀ with hp | hn
    · have hnn : ∀ s ∈ Ioo 0 L, 0 ≤ deriv θ₀ s:=fun s hs => by
        obtain ⟨α, hα, rfl⟩:=hf_surj.symm ▸ hs
        have h2:=(h2nd α (hIoo_sub hα)).2
        change 0 ≤ sgn α * deriv θ₀ (f α) at h2
        rw [hsgn_ab α hα, hp, one_mul] at h2; exact h2
      exact Or.inl fun s hs => lt_of_le_of_ne (hnn s hs) (hnon_zero s hs (Or.inl hnn)).symm
    · have hnp : ∀ s ∈ Ioo 0 L, deriv θ₀ s ≤ 0:=fun s hs => by
        obtain ⟨α, hα, rfl⟩:=hf_surj.symm ▸ hs
        have h2:=(h2nd α (hIoo_sub hα)).2
        change 0 ≤ sgn α * deriv θ₀ (f α) at h2
        rw [hsgn_ab α hα, hn, neg_one_mul] at h2; linarith
      exact Or.inr fun s hs => lt_of_le_of_ne (hnp s hs) (hnon_zero s hs (Or.inr hnp))
  have finish_pos : ∀ (e₂ : EuclideanSpace ℝ (Fin m)) (θ₁ : ℝ → ℝ),
      ‖e₂‖=1 → inner ℝ e₁ e₂=0 →
      (∀ s ∈ Ioo 0 L, HasDerivAt θ₁ (deriv θ₁ s) s) →
      (∀ s ∈ Ioo 0 L, 0 < deriv θ₁ s) →
      ContinuousOn (deriv θ₁) (Ioo 0 L) →
      (∀ s ∈ Ioo 0 L, HasDerivAt (fun t => (R t) ^ 2*deriv θ₁ t) (μ₀*Real.sin (θ₁ s)) s) →
      (∀ s ∈ Ioo 0 L, inner ℝ e₁ (ψs.eval s)=R s*Real.cos (θ₁ s) ∧
        inner ℝ e₂ (ψs.eval s)=R s*Real.sin (θ₁ s)) →
      (∀ s ∈ Ioo 0 L, HasDerivAt R' (R s*(deriv θ₁ s) ^ 2 - ψs.energy*R s) s) →
      (∀ s ∈ Ioo 0 L, (R' s) ^ 2+(R s) ^ 2*(deriv θ₁ s) ^ 2=‖ψ' s‖ ^ 2) →
      (∀ s ∈ Ioo 0 L, ∃ α ∈ Ioo a b, θ₁ s = θ₀ (f α) ∨ θ₁ s = -θ₀ (f α)) →
      (θ₁ '' Ioo 0 L ⊆ Ioo (a+c₀) (b+c₀) ∨ θ₁ '' Ioo 0 L ⊆ Ioo (-(b+c₀)) (-(a+c₀))) →
      ∃ (e₂' : EuclideanSpace ℝ (Fin m)) (R_ : ℝ → ℝ) (R'_ : ℝ → ℝ) (θ : ℝ → ℝ) (E : ℝ),
        ‖e₂'‖=1 ∧ inner ℝ e₁ e₂'=0 ∧
        (∀ s ∈ Ioo 0 L, 0 < R_ s) ∧
        Tendsto R_ (𝓝[>] 0) (𝓝 0) ∧ Tendsto R_ (𝓝[<] L) (𝓝 0) ∧
        (∀ s ∈ Ioo 0 L, HasDerivAt R_ (R'_ s) s) ∧
        (∀ s ∈ Ioo 0 L, HasDerivAt R'_ (R_ s*(deriv θ s) ^ 2 - ψs.energy*R_ s) s) ∧
        (∀ s ∈ Ioo 0 L, HasDerivAt θ (deriv θ s) s) ∧
        (∀ s ∈ Ioo 0 L, 0 < deriv θ s) ∧
        Tendsto θ (𝓝[>] 0) (𝓝 0) ∧ Tendsto θ (𝓝[<] L) (𝓝 (2*π)) ∧
        ContinuousOn (deriv θ) (Ioo 0 L) ∧
        (∀ s ∈ Ioo 0 L, HasDerivAt (fun t => (R_ t) ^ 2*deriv θ t) (μ₀*Real.sin (θ s)) s) ∧
        (∀ s ∈ Ioo 0 L, (1/2)*((R'_ s) ^ 2+(R_ s) ^ 2*(deriv θ s) ^ 2) +
          (ψs.energy/2)*(R_ s) ^ 2 + μ₀*Real.cos (θ s)=E) ∧
        (∫ s in (0 : ℝ)..L, Real.cos (θ s) = -(2*π-L)) ∧
        (∫ s in (0 : ℝ)..L, Real.sin (θ s)=0) ∧
        (∫ s in (0 : ℝ)..L, (R_ s) ^ 2=1) ∧
        (∫ s in (0 : ℝ)..L, ((R'_ s) ^ 2+(R_ s) ^ 2*(deriv θ s) ^ 2) = ψs.energy):=by
    intro e₂ θ₁ he₂ h12 hθ₁d hθ₁_pos hθ₁c hJ₁d hpol₁ hR'₁d hkin₁ _ hbdd_img
    have hθ₁_mono : StrictMonoOn θ₁ (Ioo 0 L):=strictMonoOn_of_deriv_pos (convex_Ioo 0 L)
      (fun s hs => (hθ₁d s hs).continuousAt.continuousWithinAt) (fun s hs => hθ₁_pos s (by simpa [interior_Ioo] using hs))
    have hspan_le : ∃ lo hi : ℝ, hi-lo ≤ 2*π ∧ θ₁ '' Ioo 0 L ⊆ Ioo lo hi:=by
      rcases hbdd_img with h | h
      · exact ⟨a+c₀, b+c₀, by linarith, h⟩
      · exact ⟨-(b+c₀), -(a+c₀), by linarith, h⟩
    obtain ⟨lo, hi, hlen, hsub_lh⟩:=hspan_le
    have hbdd_l : BddBelow (θ₁ '' Ioo 0 L):=⟨lo, by rintro _ ⟨s, hs, rfl⟩; exact (hsub_lh ⟨s, hs, rfl⟩).1.le⟩
    have hbdd_r : BddAbove (θ₁ '' Ioo 0 L):=⟨hi, by rintro _ ⟨s, hs, rfl⟩; exact (hsub_lh ⟨s, hs, rfl⟩).2.le⟩
    set θlo:=sInf (θ₁ '' Ioo 0 L); set θhi:=sSup (θ₁ '' Ioo 0 L)
    have hθ_ne : (θ₁ '' Ioo 0 L).Nonempty:=⟨θ₁ (L/2), L/2, ⟨by linarith, by linarith⟩, rfl⟩
    have hθlo_lim : Tendsto θ₁ (𝓝[>] 0) (𝓝 θlo) :=
      tendsto_order.mpr ⟨fun y hy => by
          filter_upwards [Ioo_mem_nhdsGT hL_pos] with s hs; exact hy.trans_le (csInf_le hbdd_l ⟨s, hs, rfl⟩),
        fun y hy => by
          obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩:=exists_lt_of_csInf_lt hθ_ne hy
          filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
          exact (hθ₁_mono ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2).trans hlt⟩
    have hθhi_lim : Tendsto θ₁ (𝓝[<] L) (𝓝 θhi) :=
      tendsto_order.mpr ⟨fun y hy => by
          obtain ⟨_, ⟨t, ht, rfl⟩, hgt⟩:=exists_lt_of_lt_csSup hθ_ne hy
          filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
          exact hgt.trans (hθ₁_mono ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1),
        fun y hy => by
          filter_upwards [Ioo_mem_nhdsLT hL_pos] with s hs; exact (le_csSup hbdd_r ⟨s, hs, rfl⟩).trans_lt hy⟩
    have hθ_diff_pos : 0 < θhi - θlo:=by
      have h1 : θlo ≤ θ₁ (L/3):=csInf_le hbdd_l ⟨L/3, ⟨by linarith, by linarith⟩, rfl⟩
      have h2 : θ₁ (L/3) < θ₁ (2*L/3):=hθ₁_mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have h3 : θ₁ (2*L/3) ≤ θhi:=le_csSup hbdd_r ⟨2*L/3, ⟨by linarith, by linarith⟩, rfl⟩
      linarith
    have hθ_diff_le : θhi - θlo ≤ 2*π:=by
      have h1 : lo ≤ θlo:=le_csInf hθ_ne (by rintro _ ⟨s, hs, rfl⟩; exact (hsub_lh ⟨s, hs, rfl⟩).1.le)
      have h2 : θhi ≤ hi:=csSup_le hθ_ne (by rintro _ ⟨s, hs, rfl⟩; exact (hsub_lh ⟨s, hs, rfl⟩).2.le)
      linarith
    obtain ⟨E, hE_raw⟩:=el_energy_const hd1 hd2 hnz
    have hE : ∀ s ∈ Ioo 0 L, (1/2)*((R' s) ^ 2+(R s) ^ 2*(deriv θ₁ s) ^ 2) +
        (ψs.energy/2)*(R s) ^ 2 + μ₀*Real.cos (θ₁ s)=E:=fun s hs => by
      have he:=hE_raw s hs
      rw [hkin₁ s hs]
      have hμs : inner ℝ μ (H1Per.signVec (ψs.eval s)) = μ₀*Real.cos (θ₁ s):=by
        rw [hμ_eq, real_inner_smul_left, H1Per.signVec_of_ne_zero (hnz s hs), real_inner_smul_right,
          (hpol₁ s hs).1]; dsimp only [R]; rw [inv_mul_cancel_left₀ (hR_pos s hs).ne']
      rwa [hμs] at he
    have hsin_lo : Real.sin θlo=0 :=
      (dshape_asy_at_zero hL_pos hpos hμ₀_pos hR_pos hR_lim0 hRd hR'₁d hθ₁d hθ₁_pos hθlo_lim hθ₁c hJ₁d hE).1
    have hsin_hi : Real.sin θhi=0:=by
      let Rr : ℝ → ℝ:=fun t => R (L-t)
      let Rr' : ℝ → ℝ:=fun t => -R' (L-t)
      let θr : ℝ → ℝ:=fun t => -θ₁ (L-t)
      have hrm : ∀ t ∈ Ioo 0 L, L-t ∈ Ioo 0 L:=fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hsd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => L-x) (-1) t:=fun t => by
        have:=(hasDerivAt_const t L).sub (hasDerivAt_id t); rwa [zero_sub] at this
      have hθr_d : ∀ t ∈ Ioo 0 L, HasDerivAt θr (deriv θ₁ (L-t)) t:=fun t ht => by
        have h1:=HasDerivAt.scomp (𝕜:=ℝ) t (hθ₁d (L-t) (hrm t ht)) (hsd t)
        exact (hda_neg (by simpa [Function.comp_def, neg_one_smul] using h1)).congr_deriv (neg_neg _)
      have hθr_der : ∀ t ∈ Ioo 0 L, deriv θr t=deriv θ₁ (L-t):=fun t ht => (hθr_d t ht).deriv
      have hsub_lim : Tendsto (fun t : ℝ => L-t) (𝓝[>] 0) (𝓝[<] L) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
              simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x:=L)).sub hid)
          (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) => by show L-t < L; linarith only [ht])
      have h1:=dshape_asy_at_zero (R:=Rr) (R':=Rr') (θ:=θr) (E:=E) hL_pos hpos hμ₀_pos
        (fun t ht => hR_pos (L-t) (hrm t ht))
        (hR_limL.comp hsub_lim)
        (fun t ht => (HasDerivAt.scomp (𝕜:=ℝ) t (hRd (L-t) (hrm t ht)) (hsd t)).congr_deriv (by dsimp only [Rr']; simp only [neg_one_smul]))
        (fun t ht => by
          have h1s : HasDerivAt (fun x => R' (L-x)) (-(R (L-t)*(deriv θ₁ (L-t)) ^ 2 - ψs.energy*R (L-t))) t:=by
            simpa [Function.comp_def, neg_one_smul] using HasDerivAt.scomp (𝕜:=ℝ) t (hR'₁d (L-t) (hrm t ht)) (hsd t)
          exact (hda_neg h1s).congr_deriv (by rw [hθr_der t ht, neg_neg]))
        (fun t ht => by rw [hθr_der t ht]; exact hθr_d t ht)
        (fun t ht => by rw [hθr_der t ht]; exact hθ₁_pos _ (hrm t ht))
        (by exact (hθhi_lim.comp hsub_lim).neg)
        ((hθ₁c.comp (continuous_const.sub continuous_id).continuousOn hrm).congr (fun t ht => hθr_der t ht))
        (fun t ht => by
          have hev : (fun x => (Rr x) ^ 2*deriv θr x) =ᶠ[𝓝 t] fun x => (R (L-x)) ^ 2*deriv θ₁ (L-x) :=
            eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun x hx => by dsimp only [Rr]; rw [hθr_der x hx]
          have hcomp : HasDerivAt (fun x => (R (L-x)) ^ 2*deriv θ₁ (L-x)) (-(μ₀*Real.sin (θ₁ (L-t)))) t:=by
            simpa [Function.comp_def, neg_one_smul] using HasDerivAt.scomp (𝕜:=ℝ) t (hJ₁d (L-t) (hrm t ht)) (hsd t)
          exact (hcomp.congr_of_eventuallyEq hev).congr_deriv (by dsimp only [θr]; rw [Real.sin_neg]; ring))
        (fun t ht => by simp only [Rr, Rr', θr, hθr_der t ht, neg_sq, Real.cos_neg]; exact hE _ (hrm t ht))
      simpa [Real.sin_neg] using h1.1
    have hJ_lim0 : Tendsto (fun s => (R s) ^ 2*deriv θ₁ s) (𝓝[>] 0) (𝓝 0):=by
      set B : ℝ:=√ (2*(max E 0 + μ₀))
      have hbd : ∀ s ∈ Ioo 0 L, |(R s) ^ 2*deriv θ₁ s| ≤ R s*B:=fun s hs => by
        rw [abs_of_pos (mul_pos (sq_pos_of_pos (hR_pos s hs)) (hθ₁_pos s hs))]
        have hsq : (R s*deriv θ₁ s) ^ 2 ≤ B ^ 2:=by
          rw [Real.sq_sqrt (by linarith [le_max_right E 0, hμ₀_pos])]
          have:=hE s hs; have:=Real.neg_one_le_cos (θ₁ s)
          nlinarith [sq_nonneg (R' s), sq_nonneg (R s), hpos, le_max_left E 0]
        have h1 : R s*deriv θ₁ s ≤ B:=by nlinarith [mul_nonneg (hR_pos s hs).le (hθ₁_pos s hs).le, Real.sqrt_nonneg (2*(max E 0 + μ₀))]
        calc (R s) ^ 2*deriv θ₁ s=R s*(R s*deriv θ₁ s):=by ring
          _ ≤ R s*B:=mul_le_mul_of_nonneg_left h1 (hR_pos s hs).le
      exact squeeze_zero_norm' (eventually_of_mem (Ioo_mem_nhdsGT hL_pos) fun s hs => by simpa [Real.norm_eq_abs] using hbd s hs)
        (by simpa [zero_mul] using hR_lim0.mul_const B)
    obtain ⟨klo, hklo⟩:=Real.sin_eq_zero_iff.mp hsin_lo
    obtain ⟨khi, hkhi⟩:=Real.sin_eq_zero_iff.mp hsin_hi
    have hklo_even : Even klo:=by
      by_contra hodd; rw [Int.not_even_iff_odd] at hodd
      have hθ_ev:=hθlo_lim.eventually (gt_mem_nhds (by linarith [Real.pi_pos] : θlo < θlo+π))
      rw [eventually_nhdsWithin_iff] at hθ_ev
      obtain ⟨δ, hδ, hδp⟩:=Metric.eventually_nhds_iff.mp hθ_ev
      set s₁:=min (δ / 2) (L/2)
      have hs₁_in : s₁ ∈ Ioo 0 L:=⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
      have hneg_sin : ∀ t ∈ Ioo 0 s₁, Real.sin (θ₁ t) < 0:=fun t ht => by
        have hlo_t : θlo < θ₁ t:=lt_of_le_of_lt (csInf_le hbdd_l ⟨t/2, ⟨by linarith [ht.1], by linarith [ht.2, hs₁_in.2]⟩, rfl⟩)
          (hθ₁_mono ⟨by linarith [ht.1], by linarith [ht.2, hs₁_in.2]⟩ ⟨ht.1, ht.2.trans hs₁_in.2⟩ (by linarith [ht.1]))
        have hhi_t : θ₁ t < θlo+π:=hδp (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2, min_le_left (δ / 2) (L/2)]) ht.1
        obtain ⟨j, rfl⟩:=hodd
        rw [← hklo] at hlo_t hhi_t
        have : θ₁ t=(θ₁ t-2*((j : ℝ)+1)*π)+((j+1 : ℤ) : ℝ)*(2*π):=by push_cast; ring
        rw [this, Real.sin_add_int_mul_two_pi]
        push_cast at hlo_t hhi_t
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith only [hhi_t]) (by linarith only [hlo_t])
      have hJ_dec : ∀ t ∈ Ioo 0 s₁, HasDerivAt (fun x => (R x) ^ 2*deriv θ₁ x) (μ₀*Real.sin (θ₁ t)) t :=
        fun t ht => hJ₁d t ⟨ht.1, ht.2.trans hs₁_in.2⟩
      have hanti : StrictAntiOn (fun x => (R x) ^ 2*deriv θ₁ x) (Ioo 0 s₁) :=
        strictAntiOn_of_deriv_neg (convex_Ioo 0 s₁)
          (fun t ht => (hJ_dec t ht).continuousAt.continuousWithinAt)
          (fun t ht => by
            have ht' : t ∈ Ioo 0 s₁:=by simpa [interior_Ioo] using ht
            rw [(hJ_dec t ht').deriv]; exact mul_neg_of_pos_of_neg hμ₀_pos (hneg_sin t ht'))
      have hle_0 : (R (s₁/2)) ^ 2*deriv θ₁ (s₁/2) ≤ 0 :=
        ge_of_tendsto hJ_lim0 (eventually_of_mem (Ioo_mem_nhdsGT (by linarith [hs₁_in.1] : 0 < s₁/2)) fun t ht =>
          (hanti ⟨ht.1, by linarith [ht.2, hs₁_in.1]⟩ ⟨by linarith [hs₁_in.1], by linarith [hs₁_in.1]⟩ ht.2).le)
      linarith [mul_pos (sq_pos_of_pos (hR_pos (s₁/2) ⟨by linarith [hs₁_in.1], by linarith [hs₁_in.2]⟩))
        (hθ₁_pos (s₁/2) ⟨by linarith [hs₁_in.1], by linarith [hs₁_in.2]⟩)]
    obtain ⟨k0, rfl⟩:=hklo_even
    let θ : ℝ → ℝ:=fun s => θ₁ s-(k0 : ℝ)*(2*π)
    have hθ_lo : Tendsto θ (𝓝[>] 0) (𝓝 0):=by
      have h0 : θlo=(k0 : ℝ)*(2*π):=by rw [← hklo]; push_cast; ring
      simpa [θ, h0, sub_self] using hθlo_lim.sub_const ((k0 : ℝ)*(2*π))
    have hθ_hi_eq : θhi-(k0 : ℝ)*(2*π)=π ∨ θhi-(k0 : ℝ)*(2*π)=2*π:=by
      have h0 : θlo=(k0 : ℝ)*(2*π):=by rw [← hklo]; push_cast; ring
      have hd_eq : θhi-(k0 : ℝ)*(2*π)=((khi-2*k0 : ℤ) : ℝ)*π:=by
        rw [← hkhi]; push_cast; ring
      have h1 : (0 : ℤ) < khi-2*k0:=by exact_mod_cast (by nlinarith [hθ_diff_pos, h0, hd_eq, Real.pi_pos] : (0 : ℝ) < (khi-2*k0 : ℤ))
      have h2 : khi-2*k0 ≤ 2:=by exact_mod_cast (by nlinarith [hθ_diff_le, h0, hd_eq, Real.pi_pos] : ((khi-2*k0 : ℤ) : ℝ) ≤ 2)
      have : khi-2*k0=1 ∨ khi-2*k0=2:=by omega
      rcases this with h | h <;> rw [hd_eq, h] <;> simp
    have hcos_eq : ∫ s in (0 : ℝ)..L, Real.cos (θ s) = -(2*π-L):=by
      have hclm:=(innerSL ℝ e₁).intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL_pos.le).mpr
          (((MemLp.of_bound hum 1 hubd).integrable one_le_two).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hL_le) le_rfl) |>.congr
            (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hL_le) le_rfl) huB_ae.symm)))
      have heq_l : ∫ s in (0 : ℝ)..L, inner ℝ e₁ (uB s) = ∫ s in (0 : ℝ)..L, Real.cos (θ s):=by
        rw [integral_of_le hL_pos.le, integral_of_le hL_pos.le,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => ?_
        rw [huB_eq_Ioo s hs, H1Per.signVec_of_ne_zero (hnz s hs), real_inner_smul_right, (hpol₁ s hs).1]
        dsimp only [θ, R]; rw [Real.cos_sub_int_mul_two_pi, inv_mul_cancel_left₀ (hR_pos s hs).ne']
      rw [← heq_l, show ∫ s in (0 : ℝ)..L, inner ℝ e₁ (uB s)=inner ℝ e₁ (∫ s in (0 : ℝ)..L, uB s) by simpa [innerSL_apply_apply] using hclm,
        show ∫ s in (0 : ℝ)..L, uB s = Γ L from rfl, hΓ_L, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁, one_pow, mul_one]
    have hsin_eq : ∫ s in (0 : ℝ)..L, Real.sin (θ s)=0:=by
      have hclm:=(innerSL ℝ e₂).intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL_pos.le).mpr
          (((MemLp.of_bound hum 1 hubd).integrable one_le_two).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hL_le) le_rfl) |>.congr
            (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hL_le) le_rfl) huB_ae.symm)))
      have heq_l : ∫ s in (0 : ℝ)..L, inner ℝ e₂ (uB s) = ∫ s in (0 : ℝ)..L, Real.sin (θ s):=by
        rw [integral_of_le hL_pos.le, integral_of_le hL_pos.le,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => ?_
        rw [huB_eq_Ioo s hs, H1Per.signVec_of_ne_zero (hnz s hs), real_inner_smul_right, (hpol₁ s hs).2]
        dsimp only [θ, R]; rw [Real.sin_sub_int_mul_two_pi, inv_mul_cancel_left₀ (hR_pos s hs).ne']
      rw [← heq_l, show ∫ s in (0 : ℝ)..L, inner ℝ e₂ (uB s)=inner ℝ e₂ (∫ s in (0 : ℝ)..L, uB s) by simpa [innerSL_apply_apply] using hclm,
        show ∫ s in (0 : ℝ)..L, uB s = Γ L from rfl, hΓ_L, real_inner_smul_right, real_inner_comm e₁ e₂, h12, mul_zero]
    have hθ_hi_2pi : θhi-(k0 : ℝ)*(2*π)=2*π:=hθ_hi_eq.resolve_left fun hpi => by
      have hpos_sin : ∀ s ∈ Ioo 0 L, 0 < Real.sin (θ s):=fun s hs => by
        have h0 : θlo=(k0 : ℝ)*(2*π):=by rw [← hklo]; push_cast; ring
        have h1 : 0 < θ s:=by
          have:=lt_of_le_of_lt (csInf_le hbdd_l ⟨s/2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩)
            (hθ₁_mono ⟨by linarith [hs.1], by linarith [hs.2]⟩ hs (by linarith [hs.1]))
          dsimp only [θ]; linarith
        have h2 : θ s < π:=by
          have:=lt_of_lt_of_le (hθ₁_mono hs ⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩ (by linarith [hs.2] : s < (s+L)/2))
            (le_csSup hbdd_r ⟨(s+L)/2, ⟨by linarith [hs.1, hs.2], by linarith [hs.2]⟩, rfl⟩)
          dsimp only [θ]; linarith
        exact Real.sin_pos_of_pos_of_lt_pi h1 h2
      have hgt0 : 0 < ∫ s in (0 : ℝ)..L, Real.sin (θ s):=by
        rw [integral_of_le hL_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        have hθ_i : IntegrableOn (fun s => Real.sin (θ s)) (Ioo 0 L) :=
          IntegrableOn.mono_set (integrableOn_const (C:=1) (hs:=measure_Ioo_lt_top.ne)) Subset.rfl |>.mono'
            ((Real.continuous_sin.comp_continuousOn (fun s hs => ((hθ₁d s hs).sub_const _).continuousAt.continuousWithinAt)).aestronglyMeasurable isOpen_Ioo.measurableSet)
            (Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)
        refine setIntegral_pos_iff_support_of_nonneg_ae
          ((ae_restrict_mem isOpen_Ioo.measurableSet).mono fun s hs => (hpos_sin s hs).le) hθ_i |>.mpr ?_
        have hsub : Ioo 0 L ⊆ Function.support (fun s => Real.sin (θ s)) ∩ Ioo 0 L:=fun s hs => ⟨(hpos_sin s hs).ne', hs⟩
        exact lt_of_lt_of_le (by rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.mpr hL_pos) (measure_mono hsub)
      linarith
    have hθ_hi : Tendsto θ (𝓝[<] L) (𝓝 (2*π)):=by
      simpa [θ, hθ_hi_2pi] using hθhi_lim.sub_const ((k0 : ℝ)*(2*π))
    have hθ_der : ∀ s ∈ Ioo 0 L, deriv θ s=deriv θ₁ s:=fun s hs => ((hθ₁d s hs).sub_const _).deriv
    have hmass_eq : ∫ s in (0 : ℝ)..L, (R s) ^ 2=1:=hmass_B
    have henergy_eq : ∫ s in (0 : ℝ)..L, ((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) = ψs.energy:=by
      rw [← henergy_B, integral_of_le hL_pos.le, integral_of_le hL_pos.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by rw [hθ_der s hs, hkin₁ s hs]
    exact ⟨e₂, R, R', θ, E, he₂, h12, hR_pos, hR_lim0, hR_limL, hRd,
      fun s hs => by rw [hθ_der s hs]; exact hR'₁d s hs,
      fun s hs => by rw [hθ_der s hs]; exact (hθ₁d s hs).sub_const _,
      fun s hs => by rw [hθ_der s hs]; exact hθ₁_pos s hs,
      hθ_lo, hθ_hi, hθ₁c.congr hθ_der,
      fun s hs => by
        have hev : (fun t => (R t) ^ 2*deriv θ t) =ᶠ[𝓝 s] fun t => (R t) ^ 2*deriv θ₁ t :=
          eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => by dsimp only; rw [hθ_der t ht]
        exact ((hJ₁d s hs).congr_of_eventuallyEq hev).congr_deriv (by dsimp only [θ]; rw [Real.sin_sub_int_mul_two_pi]),
      fun s hs => by rw [hθ_der s hs]; dsimp only [θ]; rw [Real.cos_sub_int_mul_two_pi]; exact hE s hs,
      hcos_eq, hsin_eq, hmass_eq, henergy_eq⟩
  rcases hθ₀_strict with hpos' | hneg'
  · have hθ_img : θ₀ '' Ioo 0 L ⊆ Ioo (a+c₀) (b+c₀):=by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨α, hα, rfl⟩:=hf_surj.symm ▸ hs
      rw [hc₀ α hα]; exact ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hθ_ex : ∀ s ∈ Ioo 0 L, ∃ α ∈ Ioo a b, θ₀ s = θ₀ (f α) ∨ θ₀ s = -θ₀ (f α):=fun s hs => by
      obtain ⟨α, hα, rfl⟩:=hf_surj.symm ▸ hs; exact ⟨α, hα, Or.inl rfl⟩
    exact finish_pos e₂₀ θ₀ he₂₀ h12₀ hθ₀d hpos' hθ₀c hJ₀d hpol₀ hR'd0 hkin0 hθ_ex (Or.inl hθ_img)
  · have hθ_img : (fun s => -θ₀ s) '' Ioo 0 L ⊆ Ioo (-(b+c₀)) (-(a+c₀)):=by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨α, hα, rfl⟩:=hf_surj.symm ▸ hs
      dsimp only; rw [hc₀ α hα]; exact ⟨by linarith [hα.2], by linarith [hα.1]⟩
    have hθ_ex : ∀ s ∈ Ioo 0 L, ∃ α ∈ Ioo a b, -θ₀ s = θ₀ (f α) ∨ -θ₀ s = -θ₀ (f α):=fun s hs => by
      obtain ⟨α, hα, rfl⟩:=hf_surj.symm ▸ hs; exact ⟨α, hα, Or.inr rfl⟩
    exact finish_pos (-e₂₀) (fun s => -θ₀ s) (by rw [norm_neg, he₂₀]) (by rw [inner_neg_right, h12₀, neg_zero])
      (fun s hs => (hda_neg (hθ₀d s hs)).congr_deriv (hda_neg (hθ₀d s hs)).deriv.symm)
      (fun s hs => by rw [(hda_neg (hθ₀d s hs)).deriv]; linarith [hneg' s hs])
      (hθ₀c.neg.congr fun s hs => (hda_neg (hθ₀d s hs)).deriv)
      (fun s hs => by
        have hev : (fun t => (R t) ^ 2*deriv (fun x => -θ₀ x) t) =ᶠ[𝓝 s] fun t => -((R t) ^ 2*deriv θ₀ t) :=
          eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht => by dsimp only; rw [(hda_neg (hθ₀d t ht)).deriv]; ring
        exact ((hda_neg (hJ₀d s hs)).congr_of_eventuallyEq hev).congr_deriv (by rw [Real.sin_neg]; ring))
      (fun s hs => ⟨by rw [Real.cos_neg]; exact (hpol₀ s hs).1, by rw [inner_neg_left, Real.sin_neg, mul_neg, (hpol₀ s hs).2]⟩)
      (fun s hs => by
        have heq_d : deriv (fun x => -θ₀ x) s = -deriv θ₀ s:=(hda_neg (hθ₀d s hs)).deriv
        rw [heq_d, neg_sq]; exact hR'd0 s hs)
      (fun s hs => by
        have heq_d : deriv (fun x => -θ₀ x) s = -deriv θ₀ s:=(hda_neg (hθ₀d s hs)).deriv
        rw [heq_d, neg_sq]; exact hkin0 s hs)
      hθ_ex (Or.inr hθ_img)
end ConvexPolarB
section DShapeSpline
set_option maxHeartbeats 800000 in
lemma cubic_spline_arc {σ R₀ θ_σ : ℝ} (hσ : 0 < σ) (hR₀ : 0 < R₀)
    (hθ_nn : 0 ≤ θ_σ) (hθ_sm : θ_σ ≤ 1/200)
    {θ : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Icc 0 σ))
    (hθ_bd : ∀ s ∈ Icc 0 σ, 0 ≤ θ s ∧ θ s ≤ θ_σ) (hθ_end : θ σ = θ_σ) :
    ∃ (L_spl : ℝ) (ψ g : ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < L_spl ∧
      |L_spl - σ| ≤ 10000 * σ * θ_σ ^ 2 ∧
      ContinuousOn g (Icc 0 L_spl) ∧
      (∀ u ∈ Icc 0 L_spl, ψ u = ψ 0 + ∫ t in (0 : ℝ)..u, g t) ∧
      ψ 0=R₀ • EuclideanSpace.single 0 (1 : ℝ) ∧
      ψ L_spl=R₀ • (Real.cos θ_σ • EuclideanSpace.single 0 (1 : ℝ) +
        Real.sin θ_σ • EuclideanSpace.single 1 (1 : ℝ)) ∧
      (∀ u ∈ Icc 0 L_spl, ‖ψ u‖=R₀) ∧
      (∫ u in (0 : ℝ)..L_spl, H1Per.signVec (ψ u) =
        (∫ s in (0 : ℝ)..σ, Real.cos (θ s)) • EuclideanSpace.single 0 (1 : ℝ) +
        (∫ s in (0 : ℝ)..σ, Real.sin (θ s)) • EuclideanSpace.single 1 (1 : ℝ)) ∧
      ∫ u in (0 : ℝ)..L_spl, ‖g u‖ ^ 2 ≤ 500000*(R₀ / σ) ^ 2 * σ * θ_σ ^ 2:=by
  set x₀ : ℝ:=∫ s in (0 : ℝ)..σ, Real.cos (θ s)
  set y₀ : ℝ:=∫ s in (0 : ℝ)..σ, Real.sin (θ s)
  set m : ℝ:=Real.tan θ_σ
  have hcos_lb : ∀ s ∈ Icc 0 σ, 1 - θ_σ ^ 2/2 ≤ Real.cos (θ s):=fun s hs => by
    have hc:=Real.cos_two_mul (θ s/2); rw [show 2*(θ s/2) = θ s by ring] at hc
    have hsn:=Real.abs_sin_le_abs (x:=θ s/2)
    have hsq : Real.sin (θ s/2) ^ 2 ≤ (θ s/2) ^ 2:=by
      rw [← sq_abs (Real.sin _), ← sq_abs (θ s/2)]; exact pow_le_pow_left₀ (abs_nonneg _) hsn 2
    have hθ2 : (θ s) ^ 2 ≤ θ_σ ^ 2:=pow_le_pow_left₀ (hθ_bd s hs).1 (hθ_bd s hs).2 2
    linarith [Real.cos_sq_add_sin_sq (θ s/2)]
  have hcos_θσ : 1/2 ≤ Real.cos θ_σ:=by
    have:=hcos_lb σ ⟨hσ.le, le_rfl⟩; rw [hθ_end] at this; nlinarith
  have hx₀_lb : σ * (1 - θ_σ ^ 2/2) ≤ x₀:=by
    have:=intervalIntegral.integral_mono_on hσ.le (intervalIntegrable_const (μ:=volume))
      ((Real.continuous_cos.comp_continuousOn hθ_cont).intervalIntegrable_of_Icc hσ.le) hcos_lb
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this; exact this
  have hθ2_le : θ_σ ^ 2 ≤ (1/200 : ℝ) ^ 2:=pow_le_pow_left₀ hθ_nn hθ_sm 2
  have hx₀_half : σ / 2 ≤ x₀:=by nlinarith only [hx₀_lb, hσ, hθ2_le]
  have hx₀_pos : 0 < x₀:=by linarith
  have hx₀_ub : x₀ ≤ σ:=by
    have:=intervalIntegral.integral_mono_on hσ.le
      ((Real.continuous_cos.comp_continuousOn hθ_cont).intervalIntegrable_of_Icc hσ.le)
      (intervalIntegrable_const (μ:=volume)) fun s _ => Real.cos_le_one _
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at this; exact this
  have hy₀_nn : 0 ≤ y₀:=intervalIntegral.integral_nonneg hσ.le fun s hs =>
    Real.sin_nonneg_of_nonneg_of_le_pi (hθ_bd s hs).1 (by linarith [(hθ_bd s hs).2, Real.pi_gt_three])
  have hy₀_ub : y₀ ≤ σ * θ_σ:=by
    have:=intervalIntegral.integral_mono_on hσ.le
      ((Real.continuous_sin.comp_continuousOn hθ_cont).intervalIntegrable_of_Icc hσ.le)
      (intervalIntegrable_const (μ:=volume)) fun s hs =>
        (Real.sin_le (hθ_bd s hs).1).trans (hθ_bd s hs).2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this; exact this
  have hm_nn : 0 ≤ m:=by dsimp only [m]; rw [Real.tan_eq_sin_div_cos]; exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn (by linarith only [hθ_sm, Real.pi_gt_three])) (by linarith only [hcos_θσ])
  have hm_ub : m ≤ 2 * θ_σ:=by
    dsimp only [m]; rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith only [hcos_θσ] : 0 < Real.cos θ_σ)]
    have hsn : Real.sin θ_σ ≤ θ_σ:=Real.sin_le hθ_nn
    nlinarith
  set k₂ : ℝ:=(3*y₀-m*x₀)/x₀ ^ 2
  set k₃ : ℝ:=(m*x₀-2*y₀)/x₀ ^ 3
  let f : ℝ → ℝ:=fun x => k₂*x ^ 2+k₃*x ^ 3
  let f' : ℝ → ℝ:=fun x => 2*k₂*x+3*k₃*x ^ 2
  let f'' : ℝ → ℝ:=fun x => 2*k₂+6*k₃*x
  have hk₂_bd : |k₂| ≤ 20 * θ_σ / σ:=by
    dsimp only [k₂]; rw [abs_div, abs_of_pos (sq_pos_of_pos hx₀_pos)]
    have hnum : |3*y₀-m*x₀| ≤ 5 * σ * θ_σ:=by
      rw [abs_le]; constructor <;> nlinarith
    calc |3*y₀-m*x₀| / x₀ ^ 2 ≤ (5 * σ * θ_σ)/(σ / 2) ^ 2 :=
          div_le_div₀ (by positivity) hnum (by positivity) (pow_le_pow_left₀ (by linarith) hx₀_half 2)
      _=20 * θ_σ / σ:=by field_simp [hσ.ne']; ring
  have hk₃_bd : |k₃| ≤ 32 * θ_σ / σ ^ 2:=by
    dsimp only [k₃]; rw [abs_div, abs_of_pos (pow_pos hx₀_pos 3)]
    have hnum : |m*x₀-2*y₀| ≤ 4 * σ * θ_σ:=by
      rw [abs_le]; constructor <;> nlinarith
    calc |m*x₀-2*y₀| / x₀ ^ 3 ≤ (4 * σ * θ_σ)/(σ / 2) ^ 3 :=
          div_le_div₀ (by positivity) hnum (by positivity) (pow_le_pow_left₀ (by linarith) hx₀_half 3)
      _=32 * θ_σ / σ ^ 2:=by field_simp [hσ.ne']; ring
  have hf'_bd : ∀ x ∈ Icc 0 x₀, |f' x| ≤ 136 * θ_σ:=fun x hx => by
    have hx_le : x ≤ σ:=hx.2.trans hx₀_ub
    calc |2*k₂*x+3*k₃*x ^ 2|
        ≤ 2 * |k₂| * x+3 * |k₃| * x ^ 2:=by
          refine (abs_add_le _ _).trans (by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (by norm_num : (0 : ℝ) < 3),
              abs_of_nonneg hx.1, abs_of_nonneg (sq_nonneg x)])
      _ ≤ 2*(20 * θ_σ / σ) * σ + 3*(32 * θ_σ / σ ^ 2) * σ ^ 2 :=
          add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hk₂_bd two_pos.le) hx_le hx.1 (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left hk₃_bd (by norm_num)) (pow_le_pow_left₀ hx.1 hx_le 2) (sq_nonneg x) (by positivity))
      _=136 * θ_σ:=by field_simp [hσ.ne']; ring
  have hf''_bd : ∀ x ∈ Icc 0 x₀, |f'' x| ≤ 232 * θ_σ / σ:=fun x hx => by
    have hx_le : x ≤ σ:=hx.2.trans hx₀_ub
    calc |2*k₂+6*k₃*x|
        ≤ 2 * |k₂| + 6 * |k₃| * x:=by
          refine (abs_add_le _ _).trans (by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (by norm_num : (0 : ℝ) < 6),
              abs_of_nonneg hx.1])
      _ ≤ 2*(20 * θ_σ / σ)+6*(32 * θ_σ / σ ^ 2) * σ :=
          add_le_add (mul_le_mul_of_nonneg_left hk₂_bd two_pos.le)
            (mul_le_mul (mul_le_mul_of_nonneg_left hk₃_bd (by norm_num)) hx_le hx.1 (by positivity))
      _=232 * θ_σ / σ:=by field_simp [hσ.ne']; ring
  have hf_d : ∀ x, HasDerivAt f (f' x) x:=fun x =>
    ((((hasDerivAt_id x).pow 2).const_mul k₂).add (((hasDerivAt_id x).pow 3).const_mul k₃)).congr_deriv (by dsimp only [f']; norm_num; ring)
  have hf'_d : ∀ x, HasDerivAt f' (f'' x) x:=fun x =>
    (((hasDerivAt_id x).const_mul (2*k₂)).add (((hasDerivAt_id x).pow 2).const_mul (3*k₃))).congr_deriv (by dsimp only [f'']; norm_num; ring)
  let spd : ℝ → ℝ:=fun x => √ (1+(f' x) ^ 2)
  have hspd_ge : ∀ x, 1 ≤ spd x:=fun x => by
    rw [show (1 : ℝ)=√ 1 by simp]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (f' x)])
  have hspd_cont : Continuous spd:=by fun_prop
  let sMap : ℝ → ℝ:=fun x => ∫ t in (0 : ℝ)..x, spd t
  have hsMap_d : ∀ x, HasDerivAt sMap (spd x) x:=fun x =>
    integral_hasDerivAt_right (hspd_cont.intervalIntegrable 0 x)
      (hspd_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hspd_cont.continuousAt
  have hsMap_mono : StrictMono sMap:=strictMono_of_deriv_pos fun x => by
    rw [(hsMap_d x).deriv]; linarith [hspd_ge x]
  set L_spl : ℝ:=sMap x₀
  have hL_ge : x₀ ≤ L_spl:=by
    have:=intervalIntegral.integral_mono_on (μ:=volume) hx₀_pos.le intervalIntegrable_const
      (hspd_cont.intervalIntegrable 0 x₀) fun x _ => hspd_ge x
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at this; exact this
  have hL_pos : 0 < L_spl:=lt_of_lt_of_le hx₀_pos hL_ge
  have hL_ub : L_spl ≤ x₀+9248 * σ * θ_σ ^ 2:=by
    have hpt : ∀ x ∈ Icc 0 x₀, spd x ≤ 1+(f' x) ^ 2/2:=fun x _ => by
      have hnn : 0 ≤ 1+(f' x) ^ 2/2:=by positivity
      calc spd x=√ (1+(f' x) ^ 2):=rfl
        _ ≤ √ ((1+(f' x) ^ 2/2) ^ 2):=Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((f' x) ^ 2)])
        _=1+(f' x) ^ 2/2:=Real.sqrt_sq hnn
    have h1 : L_spl ≤ ∫ x in (0 : ℝ)..x₀, (1+(136 * θ_σ) ^ 2/2) :=
      intervalIntegral.integral_mono_on hx₀_pos.le (hspd_cont.intervalIntegrable 0 x₀) intervalIntegrable_const fun x hx =>
        (hpt x hx).trans (by
          have:=pow_le_pow_left₀ (abs_nonneg _) (hf'_bd x hx) 2; rw [sq_abs] at this; linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    nlinarith [hx₀_ub, sq_nonneg θ_σ]
  have hL_diff : |L_spl - σ| ≤ 10000 * σ * θ_σ ^ 2:=by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg θ_σ]
  have hL_le_2σ : L_spl ≤ 2 * σ:=by nlinarith [sq_nonneg θ_σ]
  have hsurj : ∀ u ∈ Icc 0 L_spl, ∃ x ∈ Icc 0 x₀, sMap x=u:=fun u hu =>
    intermediate_value_Icc hx₀_pos.le (continuous_iff_continuousAt.mpr fun x => (hsMap_d x).continuousAt).continuousOn
      (by simpa [sMap] using hu)
  let xOf : ℝ → ℝ:=fun u =>
    if h : u ∈ Icc 0 L_spl then (hsurj u h).choose else 0
  have hxOf_spec : ∀ u ∈ Icc 0 L_spl, xOf u ∈ Icc 0 x₀ ∧ sMap (xOf u)=u:=fun u hu => by
    simp only [xOf, dif_pos hu]; exact (hsurj u hu).choose_spec
  have hxOf_0 : xOf 0=0:=hsMap_mono.injective (by rw [(hxOf_spec 0 ⟨le_rfl, hL_pos.le⟩).2]; simp [sMap])
  have hxOf_L : xOf L_spl=x₀:=hsMap_mono.injective (by rw [(hxOf_spec L_spl ⟨hL_pos.le, le_rfl⟩).2])
  have hxOf_cont : ContinuousOn xOf (Icc 0 L_spl):=by
    rw [continuousOn_iff_continuous_restrict]
    have hsMap_cont : Continuous sMap:=continuous_iff_continuousAt.mpr fun x => (hsMap_d x).continuousAt
    let f : Icc (0 : ℝ) x₀ → Icc (0 : ℝ) L_spl:=fun x =>
      ⟨sMap x.1, by simpa [sMap] using hsMap_mono.monotone x.2.1, hsMap_mono.monotone x.2.2⟩
    have hf_cont : Continuous f:=hsMap_cont.comp continuous_subtype_val |>.subtype_mk _
    have hf_bij : Function.Bijective f :=
      ⟨fun a b h => Subtype.ext (hsMap_mono.injective (congrArg Subtype.val h)),
       fun u => let ⟨x, hx, hux⟩:=hsurj u.1 u.2; ⟨⟨x, hx⟩, Subtype.ext hux⟩⟩
    let e:=Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f hf_bij) hf_cont
    have heq : (Icc (0 : ℝ) L_spl).restrict xOf=fun u => (e.symm u).1:=by
      ext u
      have h1 : sMap (e.symm u).1=u.1:=congrArg Subtype.val (e.apply_symm_apply u)
      exact hsMap_mono.injective ((hxOf_spec u.1 u.2).2.trans h1.symm)
    change Continuous ((Icc (0 : ℝ) L_spl).restrict xOf); rw [heq]; exact continuous_subtype_val.comp e.symm.continuous
  have hxOf_d : ∀ u ∈ Ioo 0 L_spl, HasDerivAt xOf (1/spd (xOf u)) u:=fun u hu => by
    have hpos_s : spd (xOf u) ≠ 0:=by linarith [hspd_ge (xOf u)]
    exact (one_div (spd (xOf u))) ▸ HasDerivAt.of_local_left_inverse
      (hxOf_cont.continuousAt (Icc_mem_nhds hu.1 hu.2)) (hsMap_d (xOf u)) hpos_s
      (eventually_of_mem (Icc_mem_nhds hu.1 hu.2) fun v hv => (hxOf_spec v hv).2)
  let e0 : EuclideanSpace ℝ (Fin 2):=EuclideanSpace.single 0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2):=EuclideanSpace.single 1 (1 : ℝ)
  let Tvec : ℝ → EuclideanSpace ℝ (Fin 2):=fun x => (1/spd x) • e0+(f' x/spd x) • e1
  let ψ : ℝ → EuclideanSpace ℝ (Fin 2):=fun u => R₀ • Tvec (xOf u)
  let g : ℝ → EuclideanSpace ℝ (Fin 2):=fun u =>
    let x:=xOf u
    (R₀*f'' x/(spd x) ^ 4) • (-(f' x) • e0+e1)
  have hT_norm : ∀ x, ‖Tvec x‖=1:=fun x => by
    have hsq : ‖Tvec x‖ ^ 2=1:=by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Tvec, e0, e1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        Fin.isValue, ↓reduceIte, Fin.zero_ne_one, (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, add_zero, zero_add,
        Real.norm_eq_abs, sq_abs]
      have hsp_sq : (spd x) ^ 2=1+(f' x) ^ 2:=Real.sq_sqrt (by positivity)
      field_simp [(by linarith [hspd_ge x] : spd x ≠ 0)]; linarith only [hsp_sq]
    nlinarith [norm_nonneg (Tvec x)]
  have hg_cont : ContinuousOn g (Icc 0 L_spl):=by
    have hspd_c : ContinuousOn (fun u => spd (xOf u)) (Icc 0 L_spl):=hspd_cont.comp_continuousOn hxOf_cont
    have hf'_c : ContinuousOn (fun u => f' (xOf u)) (Icc 0 L_spl):=(by fun_prop : Continuous f').comp_continuousOn hxOf_cont
    have hf''_c : ContinuousOn (fun u => f'' (xOf u)) (Icc 0 L_spl):=(by fun_prop : Continuous f'').comp_continuousOn hxOf_cont
    exact ((continuousOn_const.mul hf''_c).div (hspd_c.pow 4) (fun u _ => pow_ne_zero 4 (by linarith [hspd_ge (xOf u)]))).smul
      ((hf'_c.neg.smul continuousOn_const).add continuousOn_const)
  have hψ_d : ∀ u ∈ Ioo 0 L_spl, HasDerivAt ψ (g u) u:=fun u hu => by
    set x:=xOf u
    have hsp_ne : spd x ≠ 0:=by linarith [hspd_ge x]
    have hsp_sq : (spd x) ^ 2=1+(f' x) ^ 2:=Real.sq_sqrt (by positivity)
    have hsp_d : HasDerivAt spd (f' x*f'' x/spd x) x:=by
      have h1 : HasDerivAt (fun y => 1+(f' y) ^ 2) (2*f' x*f'' x) x :=
        ((((hf'_d x).pow 2).const_add 1).congr_deriv (by ring))
      exact (h1.sqrt (by positivity : 1+(f' x) ^ 2 ≠ 0)).congr_deriv (by dsimp only [spd]; field_simp [hsp_ne])
    have hc1 : HasDerivAt (fun y => 1/spd y) (-(f' x*f'' x)/(spd x) ^ 3) x :=
      ((hasDerivAt_const x (1 : ℝ)).div hsp_d hsp_ne).congr_deriv (by field_simp [hsp_ne]; ring)
    have hc2 : HasDerivAt (fun y => f' y/spd y) (f'' x/(spd x) ^ 3) x :=
      ((hf'_d x).div hsp_d hsp_ne).congr_deriv (by field_simp [hsp_ne]; linear_combination f'' x*hsp_sq)
    have hT_d : HasDerivAt Tvec ((f'' x/(spd x) ^ 3) • (-(f' x) • e0+e1)) x :=
      ((hc1.smul_const e0).add (hc2.smul_const e1)).congr_deriv (by
        ext i; fin_cases i <;> simp [e0, e1, PiLp.single_apply] <;> ring)
    have hcomp:=(HasDerivAt.scomp (𝕜:=ℝ) u hT_d (hxOf_d u hu)).const_smul R₀
    refine hcomp.congr_deriv ?_
    dsimp only [g, x]; simp only [smul_smul]; congr 1; field_simp [hsp_ne]
  have hψ_cont : ContinuousOn ψ (Icc 0 L_spl) :=
    (continuousOn_const (c:=R₀)).smul ((((continuousOn_const (c:=(1 : ℝ))).div (hspd_cont.comp_continuousOn hxOf_cont)
      (fun u _ => ne_of_gt (lt_of_lt_of_le one_pos (hspd_ge (xOf u))))).smul (continuousOn_const (c:=e0))).add
      (((by fun_prop : Continuous f').comp_continuousOn hxOf_cont |>.div (hspd_cont.comp_continuousOn hxOf_cont)
        (fun u _ => ne_of_gt (lt_of_lt_of_le one_pos (hspd_ge (xOf u))))).smul (continuousOn_const (c:=e1))))
  have hψ_ftc : ∀ u ∈ Icc 0 L_spl, ψ u = ψ 0 + ∫ t in (0 : ℝ)..u, g t:=fun u hu => by
    have:=integral_eq_sub_of_hasDerivAt_of_le hu.1 (hψ_cont.mono (Icc_subset_Icc_right hu.2))
      (fun t ht => hψ_d t ⟨ht.1, lt_of_lt_of_le ht.2 hu.2⟩)
      ((hg_cont.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1)
    rw [this, add_sub_cancel]
  refine ⟨L_spl, ψ, g, hL_pos, hL_diff, hg_cont, hψ_ftc, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [ψ, Tvec]; rw [hxOf_0]; simp [f', spd, e0]
  · dsimp only [ψ, Tvec]; rw [hxOf_L]
    have hfx : f' x₀=m:=by dsimp only [f', k₂, k₃]; field_simp [hx₀_pos.ne']; ring
    have hsp_eq : spd x₀=1/Real.cos θ_σ:=by
      dsimp only [spd]; rw [hfx]; dsimp only [m]; rw [Real.tan_eq_sin_div_cos,
        show 1+(Real.sin θ_σ / Real.cos θ_σ) ^ 2=(1/Real.cos θ_σ) ^ 2 by
          field_simp [(by linarith : Real.cos θ_σ ≠ 0)]; linarith [Real.cos_sq_add_sin_sq θ_σ],
        Real.sqrt_sq (div_nonneg zero_le_one (by linarith))]
    rw [hfx, hsp_eq]; dsimp only [m]; rw [Real.tan_eq_sin_div_cos]
    ext i; fin_cases i <;> simp [e0, e1, PiLp.single_apply] <;>
      (left; field_simp [(by linarith : Real.cos θ_σ ≠ 0)])
  · intro u _; dsimp only [ψ]; rw [norm_smul, Real.norm_of_nonneg hR₀.le, hT_norm, mul_one]
  ·
    have hψ_nz : ∀ v, ψ v ≠ 0:=fun v => norm_pos_iff.mp (by
      change 0 < ‖R₀ • Tvec (xOf v)‖; rw [norm_smul, Real.norm_of_nonneg hR₀.le, hT_norm, mul_one]; exact hR₀)
    have hsg_cont : ContinuousOn (fun u => H1Per.signVec (ψ u)) (Icc 0 L_spl) :=
      ((hψ_cont.norm.inv₀ fun v _ => norm_ne_zero_iff.mpr (hψ_nz v)).smul hψ_cont).congr
        fun v _ => H1Per.signVec_of_ne_zero (hψ_nz v)
    have hs_eq_Icc : sMap '' uIcc 0 x₀=Icc 0 L_spl:=by
      rw [uIcc_of_le hx₀_pos.le]; ext u; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨by simpa [sMap] using hsMap_mono.monotone hx.1, hsMap_mono.monotone hx.2⟩
      · intro hu; exact hsurj u hu
    have hchg : ∫ x in (0 : ℝ)..x₀, spd x • H1Per.signVec (ψ (sMap x)) = ∫ u in (0 : ℝ)..L_spl, H1Per.signVec (ψ u):=by
      ext i
      have hL_i:=((EuclideanSpace.proj (𝕜:=ℝ) i).intervalIntegral_comp_comm
        (((hspd_cont.continuousOn.smul (hsg_cont.comp (continuous_iff_continuousAt.mpr fun x => (hsMap_d x).continuousAt).continuousOn (fun x hx => ⟨by simpa [sMap] using hsMap_mono.monotone hx.1, hsMap_mono.monotone hx.2⟩))).intervalIntegrable_of_Icc (μ:=volume) hx₀_pos.le))).symm
      have hR_i:=((EuclideanSpace.proj (𝕜:=ℝ) i).intervalIntegral_comp_comm (hsg_cont.intervalIntegrable_of_Icc (μ:=volume) hL_pos.le)).symm
      have hci:=integral_comp_mul_deriv' (a:=(0 : ℝ)) (b:=x₀)
        (f:=sMap) (f':=spd) (g:=fun u => (H1Per.signVec (ψ u)) i)
        (fun x _ => hsMap_d x) hspd_cont.continuousOn
        (by rw [hs_eq_Icc]; exact (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp_continuousOn hsg_cont)
      change (EuclideanSpace.proj (𝕜:=ℝ) i) (∫ x in (0 : ℝ)..x₀, spd x • H1Per.signVec (ψ (sMap x))) =
        (EuclideanSpace.proj (𝕜:=ℝ) i) (∫ u in (0 : ℝ)..L_spl, H1Per.signVec (ψ u))
      refine hL_i.trans (Eq.trans ?_ hR_i.symm)
      have h0s : sMap 0=0:=integral_same
      have hx0s : sMap x₀=L_spl:=rfl
      rw [h0s, hx0s] at hci
      convert hci using 1
      · exact integral_congr fun x _ => by
          change spd x*(H1Per.signVec (ψ (sMap x))).ofLp i=(H1Per.signVec (ψ (sMap x))).ofLp i*spd x
          exact mul_comm _ _
      · rfl
    have heq_in : ∀ x ∈ Icc 0 x₀, spd x • H1Per.signVec (ψ (sMap x))=e0+f' x • e1:=fun x hx => by
      have hx_eq : xOf (sMap x)=x:=hsMap_mono.injective (hxOf_spec (sMap x)
        ⟨by simpa [sMap] using hsMap_mono.monotone hx.1, hsMap_mono.monotone hx.2⟩).2
      dsimp only [ψ]; rw [hx_eq, H1Per.signVec_smul_pos hR₀, H1Per.signVec_of_ne_zero
        (norm_pos_iff.mp (by rw [hT_norm]; exact one_pos)), hT_norm, inv_one, one_smul]
      dsimp only [Tvec]; rw [smul_add, smul_smul, smul_smul]
      have hsp_ne : spd x ≠ 0:=by linarith [hspd_ge x]
      rw [mul_one_div_cancel hsp_ne, mul_div_cancel₀ _ hsp_ne, one_smul]
    have hRHS : ∫ x in (0 : ℝ)..x₀, (e0+f' x • e1)=x₀ • e0+y₀ • e1:=by
      rw [intervalIntegral.integral_add intervalIntegrable_const ((by fun_prop : Continuous (fun x => f' x • e1)).intervalIntegrable 0 x₀),
        intervalIntegral.integral_const, sub_zero, intervalIntegral.integral_smul_const,
        integral_eq_sub_of_hasDerivAt (fun x _ => hf_d x) ((by fun_prop : Continuous f').intervalIntegrable 0 x₀)]
      have hfx0 : f x₀=y₀:=by dsimp only [f, k₂, k₃]; field_simp [hx₀_pos.ne']; ring
      simp [f, hfx0]
    rw [← hRHS, ← hchg]
    exact integral_congr fun x hx => by rw [uIcc_of_le hx₀_pos.le] at hx; exact heq_in x hx
  ·
    have hbd_g : ∀ u ∈ uIoc 0 L_spl, ‖g u‖ ^ 2 ≤ (232*(R₀ / σ) * θ_σ) ^ 2:=fun u hu => by
      rw [uIoc_of_le hL_pos.le] at hu
      have hxI : xOf u ∈ Icc 0 x₀:=(hxOf_spec u ⟨hu.1.le, hu.2⟩).1
      have hsp : 1 ≤ spd (xOf u):=hspd_ge (xOf u)
      have hn_vec : ‖-(f' (xOf u)) • e0+e1‖=spd (xOf u):=by
        have hsq : ‖-(f' (xOf u)) • e0+e1‖ ^ 2=(spd (xOf u)) ^ 2:=by
          rw [Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [e0, e1, PiLp.single_apply, add_comm]
        nlinarith [norm_nonneg (-(f' (xOf u)) • e0+e1), hsp]
      have hn_g : ‖g u‖ ≤ 232*(R₀ / σ) * θ_σ:=by
        dsimp only [g]
        rw [norm_smul, hn_vec, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hR₀,
          abs_of_pos (pow_pos (by linarith : 0 < spd (xOf u)) 4)]
        calc R₀ * |f'' (xOf u)| / (spd (xOf u)) ^ 4*spd (xOf u)
            = R₀ * |f'' (xOf u)| / (spd (xOf u)) ^ 3:=by field_simp [(by linarith : spd (xOf u) ≠ 0)]
          _ ≤ R₀*(232 * θ_σ / σ)/1:=div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left (hf''_bd _ hxI) hR₀.le) one_pos (one_le_pow₀ hsp)
          _=232*(R₀ / σ) * θ_σ:=by ring
      exact pow_le_pow_left₀ (norm_nonneg _) hn_g 2
    have h1:=intervalIntegral.integral_mono_on (μ:=volume) hL_pos.le
      ((hg_cont.norm.pow 2).intervalIntegrable_of_Icc hL_pos.le)
      (intervalIntegrable_const (c:=(232*(R₀ / σ) * θ_σ) ^ 2))
      fun u hu => by
        rcases hu.1.eq_or_lt with rfl | hpos
        · have hxI : xOf 0 ∈ Icc 0 x₀:=(hxOf_spec 0 ⟨le_rfl, hL_pos.le⟩).1
          have hsp : 1 ≤ spd (xOf 0):=hspd_ge (xOf 0)
          have hn_vec : ‖-(f' (xOf 0)) • e0+e1‖=spd (xOf 0):=by
            have hsq : ‖-(f' (xOf 0)) • e0+e1‖ ^ 2=(spd (xOf 0)) ^ 2:=by
              rw [Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp [e0, e1, PiLp.single_apply, add_comm]
            nlinarith [norm_nonneg (-(f' (xOf 0)) • e0+e1), hsp]
          change ‖g 0‖ ^ 2 ≤ (232*(R₀ / σ) * θ_σ) ^ 2
          dsimp only [g]; rw [norm_smul, hn_vec, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hR₀,
            abs_of_pos (pow_pos (by linarith : 0 < spd (xOf 0)) 4)]
          have hng : R₀ * |f'' (xOf 0)| / spd (xOf 0) ^ 4*spd (xOf 0) ≤ 232*(R₀ / σ) * θ_σ :=
            calc R₀ * |f'' (xOf 0)| / spd (xOf 0) ^ 4*spd (xOf 0)
                = R₀ * |f'' (xOf 0)| / spd (xOf 0) ^ 3:=by field_simp [(by linarith : spd (xOf 0) ≠ 0)]
              _ ≤ R₀*(232 * θ_σ / σ)/1:=div_le_div₀ (by positivity)
                    (mul_le_mul_of_nonneg_left (hf''_bd _ hxI) hR₀.le) one_pos (one_le_pow₀ hsp)
              _=232*(R₀ / σ) * θ_σ:=by ring
          exact pow_le_pow_left₀ (by positivity) hng 2
        · exact hbd_g u (by rw [uIoc_of_le hL_pos.le]; exact ⟨hpos, hu.2⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    change ∫ u in (0 : ℝ)..L_spl, ‖g u‖ ^ 2 ≤ L_spl*(232*(R₀ / σ) * θ_σ) ^ 2 at h1
    nlinarith [hL_le_2σ, sq_nonneg (R₀ / σ * θ_σ)]
end DShapeSpline
section DShapeGlue
private lemma memLp_scale_embed_Ioc {m : ℕ} {Ltot : ℝ} (hLtot_pos : 0 < Ltot)
    (embC : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (g : ℝ → EuclideanSpace ℝ (Fin 2)) (hg : MemLp g 2 (volume.restrict (Ioc 0 Ltot))) :
    let α : ℝ:=Ltot/(2*π)
    MemLp (fun t => α • embC (g (α * t))) 2 (volume.restrict (Ioc 0 (2*π))):=by
  intro α
  have h2pi:=Real.two_pi_pos
  have hα_pos : 0 < α:=div_pos hLtot_pos h2pi
  have hα2 : α * (2*π)=Ltot:=div_mul_cancel₀ Ltot h2pi.ne'
  have hqmp : MeasurePreserving (fun t : ℝ => α * t) (volume.restrict (Ioc 0 (2*π)))
      ((ENNReal.ofReal α⁻¹) • volume.restrict (Ioc 0 Ltot)):=by
    refine ⟨by fun_prop, ?_⟩
    have hpre : (fun t : ℝ => α * t) ⁻¹' Ioc 0 Ltot=Ioc 0 (2*π):=by
      ext t; simp only [mem_preimage, mem_Ioc]
      constructor <;> intro ⟨h1, h2⟩
      · exact ⟨(mul_pos_iff_of_pos_left hα_pos).mp h1, by nlinarith only [h2, hα2, hα_pos]⟩
      · exact ⟨mul_pos hα_pos h1, by nlinarith only [h2, hα2, hα_pos]⟩
    have hmap : Measure.map (fun t : ℝ => α * t) (volume.restrict (Ioc 0 (2*π))) =
        (Measure.map (fun t : ℝ => α * t) volume).restrict (Ioc 0 Ltot):=by
      rw [Measure.restrict_map (by fun_prop) measurableSet_Ioc, hpre]
    rw [hmap, Real.map_volume_mul_left hα_pos.ne', Measure.restrict_smul, abs_of_pos (inv_pos.mpr hα_pos)]
  have hcomp : MemLp (fun t => g (α * t)) 2 (volume.restrict (Ioc 0 (2*π))) :=
    (hg.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hqmp
  have hemb : MemLp (fun t => embC (g (α * t))) 2 (volume.restrict (Ioc 0 (2*π))) :=
    (hcomp.norm.const_mul ‖embC‖).mono'
      (embC.continuous.comp_aestronglyMeasurable hcomp.aestronglyMeasurable)
      (Eventually.of_forall fun t => embC.le_opNorm (g (α * t)))
  exact hemb.const_smul α
private lemma test_curve_rescale {m : ℕ} {Ltot lam : ℝ} (hLtot_pos : 0 < Ltot)
    {ψs : H1Per m} (hψs_e : ψs.energy=lam)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    (embC : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (hemb_norm : ∀ v, ‖embC v‖=‖v‖)
    (hemb_sign : ∀ v, H1Per.signVec (embC v)=embC (H1Per.signVec v))
    (ψ₀ : EuclideanSpace ℝ (Fin 2))
    (gP2 ψP2 : ℝ → EuclideanSpace ℝ (Fin 2))
    (hgP2_mem : MemLp gP2 2 (volume.restrict (Ioc 0 Ltot)))
    (hψP2_eq : ∀ u, ψP2 u = ψ₀ + ∫ t in (0 : ℝ)..u, gP2 t)
    (hψP2_closed : ψP2 Ltot = ψ₀)
    (hψP2_nz : ∀ u ∈ Icc 0 Ltot, ψP2 u ≠ 0)
    (hψP2_sgn : ∫ u in (0 : ℝ)..Ltot, H1Per.signVec (ψP2 u)=0) :
    lam*(∫ u in (0 : ℝ)..Ltot, ‖ψP2 u‖ ^ 2) ≤
      (Ltot/(2*π)) ^ 2*(∫ u in (0 : ℝ)..Ltot, ‖gP2 u‖ ^ 2):=by
  have h2pi:=Real.two_pi_pos
  set α : ℝ:=Ltot/(2*π)
  have hα_pos : 0 < α:=div_pos hLtot_pos h2pi
  have hα2 : α * (2*π)=Ltot:=div_mul_cancel₀ Ltot h2pi.ne'
  have hgP2_int : ∀ x y, 0 ≤ x → x ≤ y → y ≤ Ltot → IntervalIntegrable gP2 volume x y:=fun x y hx hxy hy =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
      ((hgP2_mem.integrable one_le_two).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hx hy) le_rfl))
  let gSc : ℝ → EuclideanSpace ℝ (Fin m):=fun t => α • embC (gP2 (α * t))
  have hgSc_mem : MemLp gSc 2 (volume.restrict (Ioc 0 (2*π))) :=
    memLp_scale_embed_Ioc hLtot_pos embC gP2 hgP2_mem
  have hmean_gSc : ∫ t in (0 : ℝ)..2*π, gSc t=0:=by
    have h1:=integral_comp_mul_left (fun u => embC (gP2 u)) hα_pos.ne' (a:=(0 : ℝ)) (b:=2*π)
    rw [mul_zero, hα2] at h1
    have h2 : ∫ t in (0 : ℝ)..2*π, gSc t = α • ∫ t in (0 : ℝ)..2*π, embC (gP2 (α * t)) :=
      intervalIntegral.integral_smul _ _
    rw [h2, h1, smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul,
      embC.intervalIntegral_comp_comm (hgP2_int 0 Ltot le_rfl hLtot_pos.le le_rfl)]
    have hcl:=hψP2_closed; rw [hψP2_eq Ltot] at hcl
    rw [add_eq_left.mp hcl, map_zero]
  let ψT : H1Per m :=
    { ψ₀:=embC ψ₀
      g:=perWrap gSc
      hg_per:=perWrap_periodic gSc
      hg_mem:=hgSc_mem.ae_eq (perWrap_ae_eq gSc).symm
      hmean:=by
        rw [integral_of_le h2pi.le, MeasureTheory.integral_congr_ae (perWrap_ae_eq gSc),
          ← integral_of_le h2pi.le, hmean_gSc] }
  have hψT_eval : ∀ t ∈ Icc (0 : ℝ) (2*π), ψT.eval t=embC (ψP2 (α * t)):=fun t ht => by
    change embC ψ₀ + ∫ x in (0 : ℝ)..t, perWrap gSc x=_
    rw [integral_of_le ht.1,
      MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) (perWrap_ae_eq gSc)),
      ← integral_of_le ht.1]
    have h1:=integral_comp_mul_left (fun u => embC (gP2 u)) hα_pos.ne' (a:=(0 : ℝ)) (b:=t)
    rw [mul_zero] at h1
    change embC ψ₀ + ∫ x in (0 : ℝ)..t, α • embC (gP2 (α * x))=_
    rw [intervalIntegral.integral_smul, h1, smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul,
      embC.intervalIntegral_comp_comm (hgP2_int 0 (α * t) le_rfl (mul_nonneg hα_pos.le ht.1)
        ((mul_le_mul_of_nonneg_left ht.2 hα_pos.le).trans_eq hα2)),
      ← map_add, ← hψP2_eq (α * t)]
  have hψT_nz : ∀ t ∈ Icc (0 : ℝ) (2*π), ψT.eval t ≠ 0:=fun t ht => by
    rw [hψT_eval t ht]; intro hz
    exact hψP2_nz (α * t) ⟨mul_nonneg hα_pos.le ht.1, (mul_le_mul_of_nonneg_left ht.2 hα_pos.le).trans_eq hα2⟩
      (norm_eq_zero.mp (by rw [← hemb_norm, hz, norm_zero]))
  have hmp : 0 < ψT.mass:=by
    obtain ⟨tm, htm, htm_min⟩:=isCompact_Icc.exists_isMinOn ⟨0, le_rfl, h2pi.le⟩ ψT.eval_continuous.norm.continuousOn
    have hpos_m : 0 < ‖ψT.eval tm‖ ^ 2:=sq_pos_of_pos (norm_pos_iff.mpr (hψT_nz tm htm))
    refine lt_of_lt_of_le (mul_pos h2pi hpos_m) ?_
    have:=intervalIntegral.integral_mono_on (μ:=volume) h2pi.le intervalIntegrable_const
      ((ψT.eval_continuous.norm.pow 2).intervalIntegrable 0 (2*π)) fun t ht => pow_le_pow_left₀ (norm_nonneg _) (htm_min ht) 2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
    exact this
  have hψT_adm : (ψT.smul (√ ψT.mass)⁻¹).Admissible:=by
    refine H1Per.Admissible.smul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hmp))
      (by rw [H1Per.smul_mass, inv_pow, Real.sq_sqrt hmp.le, inv_mul_cancel₀ hmp.ne'])
      ⟨fun t => H1Per.signVec (ψT.eval t), ?_, Eventually.of_forall fun _ => H1Per.signVec_norm_le_one _,
       Eventually.of_forall fun _ _ => rfl, ?_⟩
    · have hc : ContinuousOn (fun t => H1Per.signVec (ψT.eval t)) (Icc 0 (2*π)):=fun t ht =>
        (continuousAt_signVec ψT.eval_continuous.continuousAt (hψT_nz t ht)).continuousWithinAt
      exact (hc.aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    · rw [integral_of_le h2pi.le,
        setIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [hψT_eval t (Ioc_subset_Icc_self ht), hemb_sign],
        ← integral_of_le h2pi.le]
      have h1:=integral_comp_mul_left (fun u => embC (H1Per.signVec (ψP2 u))) hα_pos.ne' (a:=(0 : ℝ)) (b:=2*π)
      rw [mul_zero, hα2] at h1
      have hψP2_sgn_c : ContinuousOn (fun u => H1Per.signVec (ψP2 u)) (Icc 0 Ltot):=by
        have h_u : IntegrableOn gP2 (uIcc 0 Ltot) volume:=by
          rw [uIcc_of_le hLtot_pos.le]
          exact IntegrableOn.congr_set_ae (hgP2_mem.integrable one_le_two) Ioc_ae_eq_Icc.symm
        have hc : ContinuousOn ψP2 (Icc 0 Ltot):=by
          have hpr:=continuousOn_primitive_interval h_u
          rw [uIcc_of_le hLtot_pos.le] at hpr
          exact (continuousOn_const.add hpr).congr fun u _ => hψP2_eq u
        exact ((hc.norm.inv₀ fun v hv => norm_ne_zero_iff.mpr (hψP2_nz v hv)).smul hc).congr
          fun v hv => H1Per.signVec_of_ne_zero (hψP2_nz v hv)
      rw [h1, embC.intervalIntegral_comp_comm (hψP2_sgn_c.intervalIntegrable_of_Icc (μ:=volume) hLtot_pos.le),
        hψP2_sgn, map_zero, smul_zero]
  have hmin_T:=hmin _ hψT_adm
  rw [H1Per.smul_energy, inv_pow, Real.sq_sqrt hmp.le, hψs_e] at hmin_T
  have hle_RQ : lam * ψT.mass ≤ ψT.energy:=by rw [mul_comm]; exact (le_inv_mul_iff₀ hmp).mp hmin_T
  have hE_scale : ψT.energy = α * ∫ u in (0 : ℝ)..Ltot, ‖gP2 u‖ ^ 2:=by
    dsimp only [H1Per.energy, ψT]
    rw [integral_of_le h2pi.le,
      MeasureTheory.integral_congr_ae ((perWrap_ae_eq gSc).mono fun t ht => by rw [ht]),
      ← integral_of_le h2pi.le]
    have heq : ∀ t, ‖gSc t‖ ^ 2 = α ^ 2*‖gP2 (α * t)‖ ^ 2:=fun t => by
      simp [gSc, norm_smul, Real.norm_of_nonneg hα_pos.le, hemb_norm, mul_pow]
    rw [integral_congr (g:=fun t => α ^ 2*‖gP2 (α * t)‖ ^ 2) fun t _ => heq t,
      intervalIntegral.integral_const_mul]
    have hch:=integral_comp_mul_left (fun u => ‖gP2 u‖ ^ 2) hα_pos.ne' (a:=(0 : ℝ)) (b:=2*π)
    rw [mul_zero, hα2, smul_eq_mul] at hch
    rw [hch]; field_simp [hα_pos.ne']
  have hM_scale : ψT.mass = α⁻¹ * ∫ u in (0 : ℝ)..Ltot, ‖ψP2 u‖ ^ 2:=by
    dsimp only [H1Per.mass]
    rw [integral_congr (g:=fun t => ‖ψP2 (α * t)‖ ^ 2) fun t ht => by
      rw [uIcc_of_le h2pi.le] at ht; rw [hψT_eval t ht, hemb_norm]]
    have hch:=integral_comp_mul_left (fun u => ‖ψP2 u‖ ^ 2) hα_pos.ne' (a:=(0 : ℝ)) (b:=2*π)
    rw [mul_zero, hα2, smul_eq_mul] at hch
    exact hch
  rw [hE_scale, hM_scale] at hle_RQ
  have hmul:=mul_le_mul_of_nonneg_left hle_RQ hα_pos.le
  have h1 : α * (lam*(α⁻¹ * ∫ u in (0 : ℝ)..Ltot, ‖ψP2 u‖ ^ 2))=lam * ∫ u in (0 : ℝ)..Ltot, ‖ψP2 u‖ ^ 2:=by
    field_simp [hα_pos.ne']
  have h2 : α * (α * ∫ u in (0 : ℝ)..Ltot, ‖gP2 u‖ ^ 2) = α ^ 2 * ∫ u in (0 : ℝ)..Ltot, ‖gP2 u‖ ^ 2:=by ring
  linarith only [hmul, h1, h2]
private lemma plane_embed {m : ℕ} (e₁ e₂ : EuclideanSpace ℝ (Fin m))
    (he₁ : ‖e₁‖=1) (he₂ : ‖e₂‖=1) (h12 : inner ℝ e₁ e₂=0) :
    ∃ embC : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin m),
      (∀ v, ‖embC v‖=‖v‖) ∧
      (∀ v, H1Per.signVec (embC v)=embC (H1Per.signVec v)):=by
  let emb : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun:=fun v => v 0 • e₁+v 1 • e₂
      map_add':=fun u v => by simp [add_smul]; abel
      map_smul':=fun r v => by simp [smul_add, smul_smul] }
  let embC : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin m):=emb.toContinuousLinearMap
  have hemb_norm : ∀ v : EuclideanSpace ℝ (Fin 2), ‖embC v‖=‖v‖:=fun v => by
    have hsq : ‖embC v‖ ^ 2=‖v‖ ^ 2:=by
      change ‖v 0 • e₁+v 1 • e₂‖ ^ 2=_
      rw [norm_add_sq_real, norm_smul, norm_smul, he₁, he₂, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, h12,
        mul_zero, mul_zero, mul_zero, add_zero, sq_abs, sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    nlinarith only [norm_nonneg (embC v), norm_nonneg v, hsq]
  have hemb_sign : ∀ v : EuclideanSpace ℝ (Fin 2), H1Per.signVec (embC v)=embC (H1Per.signVec v):=fun v => by
    unfold H1Per.signVec
    by_cases hv : v=0
    · simp [hv]
    · have hev : embC v ≠ 0:=fun h => hv (norm_eq_zero.mp (by rw [← hemb_norm v, h, norm_zero]))
      simp [hv, hev, hemb_norm v]
  exact ⟨embC, hemb_norm, hemb_sign⟩
private lemma reflect_y_map :
    ∃ refY : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ v, refY v=v 0 • EuclideanSpace.single 0 (1 : ℝ)-v 1 • EuclideanSpace.single 1 (1 : ℝ)) ∧
      (∀ v, ‖refY v‖=‖v‖):=by
  let refY : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun:=fun v => v 0 • EuclideanSpace.single 0 (1 : ℝ)-v 1 • EuclideanSpace.single 1 (1 : ℝ)
        map_add':=fun u v => by simp [add_smul]; abel
        map_smul':=fun r v => by simp [smul_sub, smul_smul] }
  have hrefY_apply : ∀ v, refY v=v 0 • EuclideanSpace.single 0 (1 : ℝ)-v 1 • EuclideanSpace.single 1 (1 : ℝ):=fun _ => rfl
  have hrefY_norm : ∀ v, ‖refY v‖=‖v‖:=fun v => by
    have hsq : ‖refY v‖ ^ 2=‖v‖ ^ 2:=by
      rw [hrefY_apply, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [sq_abs]
    nlinarith only [norm_nonneg (refY v), norm_nonneg v, hsq]
  exact ⟨refY, hrefY_apply, hrefY_norm⟩
set_option maxHeartbeats 800000 in
lemma dshape_impossible {m : ℕ} (hm : 2 ≤ m) {ℓ lam μ₀ E : ℝ}
    (hℓ_gt : π < ℓ) (hℓ_le : ℓ ≤ 2*π)
    (hlam_pos : 0 < lam) (hlam_lt : lam < 1) (hμ₀_pos : 0 < μ₀)
    {ψs : H1Per m} (hψs_e : ψs.energy=lam)
    (hmin : ∀ ψ : H1Per m, ψ.Admissible → ψs.energy ≤ ψ.energy)
    (e₁ e₂ : EuclideanSpace ℝ (Fin m))
    (he₁ : ‖e₁‖=1) (he₂ : ‖e₂‖=1) (h12 : inner ℝ e₁ e₂=0)
    {R R' θ : ℝ → ℝ}
    (hR_pos : ∀ s ∈ Ioo 0 ℓ, 0 < R s)
    (hR_lim0 : Tendsto R (𝓝[>] 0) (𝓝 0))
    (hR_limℓ : Tendsto R (𝓝[<] ℓ) (𝓝 0))
    (hRd : ∀ s ∈ Ioo 0 ℓ, HasDerivAt R (R' s) s)
    (hR'd : ∀ s ∈ Ioo 0 ℓ, HasDerivAt R' (R s*(deriv θ s) ^ 2-lam*R s) s)
    (hθd : ∀ s ∈ Ioo 0 ℓ, HasDerivAt θ (deriv θ s) s)
    (hθ'_pos : ∀ s ∈ Ioo 0 ℓ, 0 < deriv θ s)
    (hθ_lim0 : Tendsto θ (𝓝[>] 0) (𝓝 0))
    (hθ_limℓ : Tendsto θ (𝓝[<] ℓ) (𝓝 (2*π)))
    (hθ_cont : ContinuousOn (deriv θ) (Ioo 0 ℓ))
    (hJ_d : ∀ s ∈ Ioo 0 ℓ, HasDerivAt (fun t => (R t) ^ 2*deriv θ t) (μ₀*Real.sin (θ s)) s)
    (hE : ∀ s ∈ Ioo 0 ℓ, (1/2)*((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) +
      (lam/2)*(R s) ^ 2 + μ₀*Real.cos (θ s)=E)
    (hcos_int : ∫ s in (0 : ℝ)..ℓ, Real.cos (θ s) = -(2*π - ℓ))
    (hsin_int : ∫ s in (0 : ℝ)..ℓ, Real.sin (θ s)=0)
    (hmass_eq : ∫ s in (0 : ℝ)..ℓ, (R s) ^ 2=1)
    (henergy_eq : ∫ s in (0 : ℝ)..ℓ, ((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2)=lam) :
    False:=by
  have hℓ_pos : 0 < ℓ:=lt_trans Real.pi_pos hℓ_gt
  have h2pi:=Real.two_pi_pos
  have ⟨_, hasy0⟩:=dshape_asy_at_zero hℓ_pos hlam_pos hμ₀_pos hR_pos hR_lim0 hRd hR'd hθd hθ'_pos hθ_lim0 hθ_cont hJ_d hE
  obtain ⟨hE_pos, hR0_asy, hR'0_asy⟩:=hasy0 rfl
  let Rrev : ℝ → ℝ:=fun t => R (ℓ - t)
  let Rrev' : ℝ → ℝ:=fun t => -R' (ℓ - t)
  let θrev : ℝ → ℝ:=fun t => 2*π - θ (ℓ - t)
  have hrev_mem : ∀ t ∈ Ioo 0 ℓ, ℓ - t ∈ Ioo 0 ℓ:=fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsub_d : ∀ t : ℝ, HasDerivAt (fun x : ℝ => ℓ - x) (-1) t:=fun t => by
    have:=(hasDerivAt_const t ℓ).sub (hasDerivAt_id t); rwa [zero_sub] at this
  have hRrev_d : ∀ t ∈ Ioo 0 ℓ, HasDerivAt Rrev (Rrev' t) t:=fun t ht =>
    (HasDerivAt.scomp (𝕜:=ℝ) t (hRd (ℓ - t) (hrev_mem t ht)) (hsub_d t)).congr_deriv (by dsimp only [Rrev']; ring)
  have hθrev_d : ∀ t ∈ Ioo 0 ℓ, HasDerivAt θrev (deriv θ (ℓ - t)) t:=fun t ht => by
    have h1:=HasDerivAt.scomp (𝕜:=ℝ) t (hθd (ℓ - t) (hrev_mem t ht)) (hsub_d t)
    exact (hda_const_sub (2*π) t (by simpa [Function.comp_def, neg_one_smul] using h1)).congr_deriv (neg_neg _)
  have hθrev_deriv : ∀ t ∈ Ioo 0 ℓ, deriv θrev t=deriv θ (ℓ - t):=fun t ht => (hθrev_d t ht).deriv
  have hRrev'd : ∀ t ∈ Ioo 0 ℓ, HasDerivAt Rrev' (Rrev t*(deriv θrev t) ^ 2-lam*Rrev t) t:=fun t ht => by
    have h1:=HasDerivAt.scomp (𝕜:=ℝ) t (hR'd (ℓ - t) (hrev_mem t ht)) (hsub_d t)
    exact (hda_neg (by simpa [Function.comp_def, neg_one_smul] using h1)).congr_deriv (by rw [hθrev_deriv t ht]; ring)
  have hsub_lim : Tendsto (fun t : ℝ => ℓ - t) (𝓝[>] 0) (𝓝[<] ℓ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
          simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x:=ℓ)).sub hid)
      (eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) => by show ℓ - t < ℓ; linarith only [ht])
  have hRrev_lim : Tendsto Rrev (𝓝[>] 0) (𝓝 0):=hR_limℓ.comp hsub_lim
  have hθrev_lim : Tendsto θrev (𝓝[>] 0) (𝓝 0):=by
    have ht1 : Tendsto (fun t => θ (ℓ - t)) (𝓝[>] 0) (𝓝 (2*π)):=hθ_limℓ.comp hsub_lim
    simpa only [θrev, sub_self] using (tendsto_const_nhds (x:=2*π)).sub ht1
  have hJrev_d : ∀ t ∈ Ioo 0 ℓ, HasDerivAt (fun x => (Rrev x) ^ 2*deriv θrev x) (μ₀*Real.sin (θrev t)) t:=fun t ht => by
    have hev : (fun x => (Rrev x) ^ 2*deriv θrev x) =ᶠ[𝓝 t] fun x => (R (ℓ - x)) ^ 2*deriv θ (ℓ - x) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun x hx => by dsimp only [Rrev]; rw [hθrev_deriv x hx]
    have h1 : HasDerivAt (fun x => (R (ℓ - x)) ^ 2*deriv θ (ℓ - x)) (-(μ₀*Real.sin (θ (ℓ - t)))) t:=by
      simpa [Function.comp_def, neg_one_smul] using HasDerivAt.scomp (𝕜:=ℝ) t (hJ_d (ℓ - t) (hrev_mem t ht)) (hsub_d t)
    refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [θrev]; rw [Real.sin_two_pi_sub]; ring
  have hErev : ∀ t ∈ Ioo 0 ℓ, (1/2)*((Rrev' t) ^ 2+(Rrev t) ^ 2*(deriv θrev t) ^ 2) +
      (lam/2)*(Rrev t) ^ 2 + μ₀*Real.cos (θrev t)=E:=fun t ht => by
    dsimp only [Rrev, Rrev', θrev]; rw [hθrev_deriv t ht, neg_sq, Real.cos_two_pi_sub]
    exact hE (ℓ - t) (hrev_mem t ht)
  have hθrev_cont : ContinuousOn (deriv θrev) (Ioo 0 ℓ) :=
    (hθ_cont.comp (continuous_const.sub continuous_id).continuousOn hrev_mem).congr (fun t ht => hθrev_deriv t ht)
  have ⟨_, hasyℓ⟩:=dshape_asy_at_zero hℓ_pos hlam_pos hμ₀_pos
    (fun t ht => hR_pos (ℓ - t) (hrev_mem t ht)) hRrev_lim hRrev_d hRrev'd
    (fun t ht => by rw [hθrev_deriv t ht]; exact hθrev_d t ht)
    (fun t ht => by rw [hθrev_deriv t ht]; exact hθ'_pos (ℓ - t) (hrev_mem t ht))
    hθrev_lim hθrev_cont hJrev_d hErev
  obtain ⟨_, hRℓ_asy, hR'ℓ_asy⟩:=hasyℓ rfl
  set a : ℝ:=√ (2*(E - μ₀))
  have ha_pos : 0 < a:=Real.sqrt_pos.mpr (by linarith)
  have hmono_θ : StrictMonoOn θ (Ioo 0 ℓ):=strictMonoOn_of_deriv_pos (convex_Ioo 0 ℓ)
    (fun t ht => (hθd t ht).continuousAt.continuousWithinAt) (fun t ht => hθ'_pos t (by simpa [interior_Ioo] using ht))
  have hmono_θrev : StrictMonoOn θrev (Ioo 0 ℓ):=strictMonoOn_of_deriv_pos (convex_Ioo 0 ℓ)
    (fun t ht => (hθrev_d t ht).continuousAt.continuousWithinAt)
    (fun t ht => by rw [hθrev_deriv t (by simpa [interior_Ioo] using ht)]; exact hθ'_pos _ (hrev_mem _ (by simpa [interior_Ioo] using ht)))
  set ε_θ : ℝ:=min (1/100000) (a/100000)
  have hεθ_pos : 0 < ε_θ:=lt_min (by norm_num) (by positivity)
  have hR0_ev:=hR0_asy.eventually (Metric.ball_mem_nhds a (by linarith : 0 < a/2))
  have hRℓ_ev:=hRℓ_asy.eventually (Metric.ball_mem_nhds a (by linarith : 0 < a/2))
  have hR'0_ev:=hR'0_asy.eventually (lt_mem_nhds (by linarith : 3*a/4 < a))
  have hR'ℓ_ev:=hR'ℓ_asy.eventually (lt_mem_nhds (by linarith : 3*a/4 < a))
  have hθ0_ev:=hθ_lim0.eventually (gt_mem_nhds hεθ_pos)
  have hθℓ_ev:=hθrev_lim.eventually (gt_mem_nhds hεθ_pos)
  have hall_ev:=hR0_ev.and (hRℓ_ev.and (hR'0_ev.and (hR'ℓ_ev.and (hθ0_ev.and hθℓ_ev))))
  rw [eventually_nhdsWithin_iff] at hall_ev
  obtain ⟨δ0, hδ0_pos, hδ0⟩:=Metric.eventually_nhds_iff.mp hall_ev
  set δ : ℝ:=min (δ0/2) (ℓ / 4)
  have hδ_pos : 0 < δ:=lt_min (by linarith) (by linarith)
  have hδ_ℓ : δ < ℓ / 2:=lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hgood : ∀ s ∈ Ioc 0 δ,
      (a/2*s ≤ R s ∧ R s ≤ 2*a*s) ∧ (a/2*s ≤ Rrev s ∧ Rrev s ≤ 2*a*s) ∧
      3*a/4 ≤ R' s ∧ 3*a/4 ≤ Rrev' s ∧
      (0 < θ s ∧ θ s ≤ ε_θ) ∧ (0 < θrev s ∧ θrev s ≤ ε_θ):=fun s hs => by
    have hd : dist s 0 < δ0:=by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact lt_of_le_of_lt hs.2 (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    obtain ⟨h1, h2, h3, h4, h5, h6⟩:=hδ0 hd hs.1
    rw [Real.dist_eq, abs_lt] at h1 h2
    have hθp : 0 < θ s:=by
      have hsℓ : s ∈ Ioo 0 ℓ:=⟨hs.1, by linarith [hs.2, hδ_ℓ]⟩
      have hs2 : s/2 ∈ Ioo 0 ℓ:=⟨by linarith only [hs.1], by linarith only [hs.1, hsℓ.2]⟩
      have h0 : 0 ≤ θ (s/2):=le_of_tendsto hθ_lim0 (eventually_of_mem (Ioo_mem_nhdsGT hs2.1) fun t ht =>
        (hmono_θ ⟨ht.1, lt_trans ht.2 hs2.2⟩ hs2 ht.2).le)
      exact lt_of_le_of_lt h0 (hmono_θ hs2 hsℓ (by linarith only [hs.1]))
    have hθrp : 0 < θrev s:=by
      have hsℓ : s ∈ Ioo 0 ℓ:=⟨hs.1, by linarith [hs.2, hδ_ℓ]⟩
      have hs2 : s/2 ∈ Ioo 0 ℓ:=⟨by linarith only [hs.1], by linarith only [hs.1, hsℓ.2]⟩
      have h0 : 0 ≤ θrev (s/2):=le_of_tendsto hθrev_lim (eventually_of_mem (Ioo_mem_nhdsGT hs2.1) fun t ht =>
        (hmono_θrev ⟨ht.1, lt_trans ht.2 hs2.2⟩ hs2 ht.2).le)
      exact lt_of_le_of_lt h0 (hmono_θrev hs2 hsℓ (by linarith only [hs.1]))
    refine ⟨⟨by have:=(lt_div_iff₀ hs.1).mp (by linarith : a/2 < R s/s); linarith,
             by have:=(div_lt_iff₀ hs.1).mp (by linarith : R s/s < 2*a); linarith⟩,
            ⟨by have:=(lt_div_iff₀ hs.1).mp (by linarith : a/2 < Rrev s/s); linarith,
             by have:=(div_lt_iff₀ hs.1).mp (by linarith : Rrev s/s < 2*a); linarith⟩,
            h3.le, h4.le, ⟨hθp, h5.le⟩, ⟨hθrp, h6.le⟩⟩
  set σ : ℝ:=min (δ / 8) (1/(100*(a+1)))
  have hσ_pos : 0 < σ:=lt_min (by linarith) (by positivity)
  have hσ_mem : σ ∈ Ioc 0 δ:=⟨hσ_pos, (min_le_left _ _).trans (by linarith)⟩
  set R₀ : ℝ:=R σ
  have hR₀_lo : a/2 * σ ≤ R₀:=(hgood σ hσ_mem).1.1
  have hR₀_hi : R₀ ≤ 2*a * σ:=(hgood σ hσ_mem).1.2
  have hR₀_pos : 0 < R₀:=lt_of_lt_of_le (by positivity) hR₀_lo
  have hlo_rev : Rrev (σ / 8) < R₀:=by
    have h1:=(hgood (σ / 8) ⟨by linarith, by linarith [hσ_mem.2]⟩).2.1.2
    linarith
  have hhi_rev : R₀ < Rrev δ:=by
    have h1:=(hgood δ ⟨hδ_pos, le_rfl⟩).2.1.1
    have hσ_δ : σ ≤ δ / 8:=min_le_left _ _
    nlinarith
  obtain ⟨σ', hσ'_mem, hRrev_eq⟩:=intermediate_value_Icc (by linarith [hσ_mem.2] : σ / 8 ≤ δ)
    (fun t ht => (hRrev_d t ⟨by linarith [ht.1], by linarith [ht.2, hδ_ℓ]⟩).continuousAt.continuousWithinAt)
    ⟨hlo_rev.le, hhi_rev.le⟩
  have hσ'_Ioc : σ' ∈ Ioc 0 δ:=⟨by linarith [hσ'_mem.1], hσ'_mem.2⟩
  have hσ'_lo : σ / 4 ≤ σ':=by
    have h1:=(hgood σ' hσ'_Ioc).2.1.2; rw [hRrev_eq] at h1; nlinarith
  have hσ'_hi : σ' ≤ 4 * σ:=by
    have h1:=(hgood σ' hσ'_Ioc).2.1.1; rw [hRrev_eq] at h1; nlinarith
  have hσ_sum_lt : σ + σ' < ℓ:=by linarith [hσ_mem.2, hσ'_Ioc.2, hδ_ℓ]
  let θE : ℝ → ℝ:=fun s => if s ≤ 0 then 0 else θ s
  let θrE : ℝ → ℝ:=fun s => if s ≤ 0 then 0 else θrev s
  have hθE_cont : ContinuousOn θE (Icc 0 σ):=fun s hs => by
    rcases hs.1.eq_or_lt with rfl | hpos
    · rw [ContinuousWithinAt]; simp only [θE, le_rfl, ↓reduceIte]
      refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε => ?_
      obtain ⟨η, hη_pos, hη⟩:=Metric.tendsto_nhdsWithin_nhds.mp hθ_lim0 ε hε
      refine ⟨η, hη_pos, fun x hx hdx => ?_⟩
      rcases hx.1.eq_or_lt with rfl | hp
      · simp [θE, hε]
      · simpa [θE, not_le_of_gt hp] using hη hp hdx
    · have hc : ContinuousAt θ s:=(hθd s ⟨hpos, by linarith [hs.2, hδ_ℓ]⟩).continuousAt
      have hev : θE =ᶠ[𝓝 s] θ:=eventually_of_mem (Ioi_mem_nhds hpos) fun x (hx : 0 < x) => by simp [θE, not_le_of_gt hx]
      exact (hc.congr hev.symm).continuousWithinAt
  have hθrE_cont : ContinuousOn θrE (Icc 0 σ'):=fun s hs => by
    rcases hs.1.eq_or_lt with rfl | hpos
    · rw [ContinuousWithinAt]; simp only [θrE, le_rfl, ↓reduceIte]
      refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε => ?_
      obtain ⟨η, hη_pos, hη⟩:=Metric.tendsto_nhdsWithin_nhds.mp hθrev_lim ε hε
      refine ⟨η, hη_pos, fun x hx hdx => ?_⟩
      rcases hx.1.eq_or_lt with rfl | hp
      · simp [θrE, hε]
      · simpa [θrE, not_le_of_gt hp] using hη hp hdx
    · have hc : ContinuousAt θrev s:=(hθrev_d s ⟨hpos, by linarith [hs.2, hδ_ℓ]⟩).continuousAt
      have hev : θrE =ᶠ[𝓝 s] θrev:=eventually_of_mem (Ioi_mem_nhds hpos) fun x (hx : 0 < x) => by simp [θrE, not_le_of_gt hx]
      exact (hc.congr hev.symm).continuousWithinAt
  have hεθ_200 : ε_θ ≤ 1/200:=(min_le_left _ _).trans (by norm_num)
  obtain ⟨L1, ψ1, g1, hL1_pos, hL1_diff, hg1_cont, hψ1_ftc, hψ1_0, hψ1_end, hψ1_norm, hψ1_sgn, hψ1_en⟩ :=
    cubic_spline_arc hσ_pos hR₀_pos (hgood σ hσ_mem).2.2.2.2.1.1.le
      ((hgood σ hσ_mem).2.2.2.2.1.2.trans hεθ_200)
      hθE_cont (fun s hs => by
        rcases hs.1.eq_or_lt with rfl | hp
        · simp [θE, (hgood σ hσ_mem).2.2.2.2.1.1.le]
        · simp only [θE, not_le_of_gt hp, ↓reduceIte]
          exact ⟨(hgood s ⟨hp, hs.2.trans hσ_mem.2⟩).2.2.2.2.1.1.le,
                 (hmono_θ.monotoneOn ⟨hp, by linarith [hs.2, hδ_ℓ]⟩ ⟨hσ_pos, by linarith [hσ_mem.2, hδ_ℓ]⟩ hs.2)⟩)
      (by simp [θE, not_le_of_gt hσ_pos])
  obtain ⟨L2, ψ2, g2, hL2_pos, hL2_diff, hg2_cont, hψ2_ftc, hψ2_0, hψ2_end, hψ2_norm, hψ2_sgn, hψ2_en⟩ :=
    cubic_spline_arc hσ'_Ioc.1 hR₀_pos (hgood σ' hσ'_Ioc).2.2.2.2.2.1.le
      ((hgood σ' hσ'_Ioc).2.2.2.2.2.2.trans hεθ_200)
      hθrE_cont (fun s hs => by
        rcases hs.1.eq_or_lt with rfl | hp
        · simp [θrE, (hgood σ' hσ'_Ioc).2.2.2.2.2.1.le]
        · simp only [θrE, not_le_of_gt hp, ↓reduceIte]
          exact ⟨(hgood s ⟨hp, hs.2.trans hσ'_Ioc.2⟩).2.2.2.2.2.1.le,
                 (hmono_θrev.monotoneOn ⟨hp, by linarith [hs.2, hδ_ℓ]⟩ ⟨hσ'_Ioc.1, by linarith [hσ'_Ioc.2, hδ_ℓ]⟩ hs.2)⟩)
      (by simp [θrE, not_le_of_gt hσ'_Ioc.1])
  obtain ⟨embC, hemb_norm, hemb_sign⟩:=plane_embed e₁ e₂ he₁ he₂ h12
  obtain ⟨refY, hrefY_apply, hrefY_norm⟩:=reflect_y_map
  set Lm : ℝ:=ℓ - σ - σ'
  have hLm_pos : 0 < Lm:=by linarith
  set t1 : ℝ:=L1
  set t2 : ℝ:=L1+Lm
  set t3 : ℝ:=t2+L2
  set Ltot : ℝ:=t3+(2*π - ℓ)
  have ht1_le_t2 : t1 ≤ t2:=by linarith
  have ht2_le_t3 : t2 ≤ t3:=by linarith
  have ht3_le_L : t3 ≤ Ltot:=by linarith
  have hLtot_diff : |Ltot-2*π| ≤ 50000 * σ * ε_θ ^ 2:=by
    have heq : Ltot-2*π=(L1 - σ)+(L2 - σ'):=by dsimp only [Ltot, t3, t2, t1, Lm]; ring
    rw [heq]
    have h1 : |L1 - σ| ≤ 10000 * σ * ε_θ ^ 2:=hL1_diff.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hgood σ hσ_mem).2.2.2.2.1.1.le (hgood σ hσ_mem).2.2.2.2.1.2 2) (by positivity))
    have h2 : |L2 - σ'| ≤ 40000 * σ * ε_θ ^ 2:=by
      have htmp:=hL2_diff.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hgood σ' hσ'_Ioc).2.2.2.2.2.1.le (hgood σ' hσ'_Ioc).2.2.2.2.2.2 2) (mul_nonneg (by norm_num) hσ'_Ioc.1.le))
      have h4 : 40000 * σ * ε_θ ^ 2=10000*(4 * σ) * ε_θ ^ 2:=by ring
      nlinarith only [htmp, h4, hσ'_hi, sq_nonneg ε_θ]
    exact (abs_add_le _ _).trans (by linarith)
  have hLtot_pos : 0 < Ltot:=by
    have hε2 : ε_θ ^ 2 ≤ (1/100000 : ℝ) ^ 2:=pow_le_pow_left₀ hεθ_pos.le (min_le_left _ _) 2
    have hσ1 : σ ≤ 1/100:=(min_le_right _ _).trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [ha_pos]))
    have:=(abs_le.mp hLtot_diff).1; nlinarith [Real.pi_gt_three]
  let φM : ℝ → EuclideanSpace ℝ (Fin 2):=fun s =>
    R s • (Real.cos (θ s) • EuclideanSpace.single 0 (1 : ℝ)+Real.sin (θ s) • EuclideanSpace.single 1 (1 : ℝ))
  let gM : ℝ → EuclideanSpace ℝ (Fin 2):=fun s =>
    (R' s*Real.cos (θ s)-R s*deriv θ s*Real.sin (θ s)) • EuclideanSpace.single 0 (1 : ℝ) +
    (R' s*Real.sin (θ s)+R s*deriv θ s*Real.cos (θ s)) • EuclideanSpace.single 1 (1 : ℝ)
  have hφM_d : ∀ s ∈ Ioo 0 ℓ, HasDerivAt φM (gM s) s:=fun s hs => by
    have h1:=((hRd s hs).mul ((Real.hasDerivAt_cos (θ s)).comp s (hθd s hs))).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have h2:=((hRd s hs).mul ((Real.hasDerivAt_sin (θ s)).comp s (hθd s hs))).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have heq : φM=fun t => (R t*Real.cos (θ t)) • EuclideanSpace.single 0 (1 : ℝ)+(R t*Real.sin (θ t)) • EuclideanSpace.single 1 (1 : ℝ):=by
      ext t i; simp [φM, smul_add, smul_smul]
    rw [heq]; exact (h1.add h2).congr_deriv (by
      ext i; fin_cases i <;> simp [gM, PiLp.single_apply, Function.comp_apply] <;> ring)
  have hgM_cont : ContinuousOn gM (Icc σ (ℓ - σ')):=fun s hs => by
    have hsℓ : s ∈ Ioo 0 ℓ:=⟨by linarith [hσ_pos, hs.1], by linarith [hσ'_Ioc.1, hs.2]⟩
    have hRc:=(hRd s hsℓ).continuousAt; have hR'c:=(hR'd s hsℓ).continuousAt
    have hθc:=(hθd s hsℓ).continuousAt; have hθ'c:=hθ_cont.continuousAt (isOpen_Ioo.mem_nhds hsℓ)
    have hcosc : ContinuousAt (fun t => Real.cos (θ t)) s:=Real.continuous_cos.continuousAt.comp hθc
    have hsinc : ContinuousAt (fun t => Real.sin (θ t)) s:=Real.continuous_sin.continuousAt.comp hθc
    exact ((((hR'c.mul hcosc).sub ((hRc.mul hθ'c).mul hsinc)).smul continuousAt_const).add
      (((hR'c.mul hsinc).add ((hRc.mul hθ'c).mul hcosc)).smul continuousAt_const)).continuousWithinAt
  let gP2 : ℝ → EuclideanSpace ℝ (Fin 2):=fun u =>
    if u < t1 then g1 u
    else if u < t2 then gM (σ + (u-t1))
    else if u < t3 then -(refY (g2 (L2-(u-t2))))
    else 0
  have hgP2_bd : ∃ B : ℝ, ∀ u ∈ Icc 0 Ltot, ‖gP2 u‖ ≤ B:=by
    obtain ⟨B1, hB1⟩:=isCompact_Icc.exists_bound_of_continuousOn hg1_cont
    obtain ⟨B2, hB2⟩:=isCompact_Icc.exists_bound_of_continuousOn hgM_cont
    obtain ⟨B3, hB3⟩:=isCompact_Icc.exists_bound_of_continuousOn hg2_cont
    refine ⟨max (max B1 0) (max (max B2 0) (max B3 0)), fun u hu => ?_⟩
    dsimp only [gP2]; split_ifs with h1 h2 h3
    · exact ((hB1 u ⟨hu.1, h1.le⟩).trans (le_max_left _ _)).trans (le_max_left _ _)
    · exact ((hB2 _ ⟨by linarith [not_lt.mp h1], by linarith [h2]⟩).trans (le_max_left _ _)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [norm_neg, hrefY_norm]
      exact ((hB3 _ ⟨by linarith [h3], by linarith [not_lt.mp h2]⟩).trans (le_max_left _ _)).trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [norm_zero]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hgP2_meas : AEStronglyMeasurable gP2 (volume.restrict (Ioc 0 Ltot)):=by
    have hcongr : gP2 =ᵐ[volume.restrict (Ioc 0 Ltot)]
        Set.indicator (Ico 0 t1) g1 +
        Set.indicator (Ico t1 t2) (fun u => gM (σ + (u-t1))) +
        Set.indicator (Ico t2 t3) (fun u => -(refY (g2 (L2-(u-t2))))):=by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 ≤ u:=hu.1.le
      by_cases h1 : u < t1
      · simp [gP2, h1, Set.indicator, hu0, show ¬ t1 ≤ u by linarith, show ¬ t2 ≤ u by linarith]
      · by_cases h2 : u < t2
        · simp [gP2, h1, h2, Set.indicator, not_lt.mp h1, show ¬ t2 ≤ u by linarith]
        · by_cases h3 : u < t3
          · simp [gP2, h1, h2, h3, Set.indicator, not_lt.mp h2]
          · simp [gP2, h1, h2, h3, Set.indicator]
    refine AEStronglyMeasurable.congr ?_ hcongr.symm
    have m1 : AEStronglyMeasurable (Set.indicator (Ico 0 t1) g1) (volume.restrict (Ioc 0 Ltot)):=by
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
      exact (hg1_cont.aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono (show Ico 0 t1 ∩ Ioc 0 Ltot ⊆ Icc 0 L1 from fun x hx => ⟨hx.1.1, hx.1.2.le⟩) le_rfl)
    have m2 : AEStronglyMeasurable (Set.indicator (Ico t1 t2) (fun u => gM (σ + (u-t1)))) (volume.restrict (Ioc 0 Ltot)):=by
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
      have hsub : Ico t1 t2 ∩ Ioc 0 Ltot ⊆ Icc t1 t2:=fun x hx => ⟨hx.1.1, hx.1.2.le⟩
      have hc2 : ContinuousOn (fun u => gM (σ + (u-t1))) (Icc t1 t2) :=
        hgM_cont.comp (continuous_const.add (continuous_id.sub continuous_const)).continuousOn
          (fun x hx => ⟨by dsimp only [t1] at hx; linarith [hx.1], by dsimp only [t2, t1, Lm] at hx; linarith [hx.2]⟩)
      exact (hc2.aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono hsub le_rfl)
    have m3 : AEStronglyMeasurable (Set.indicator (Ico t2 t3) (fun u => -(refY (g2 (L2-(u-t2)))))) (volume.restrict (Ioc 0 Ltot)):=by
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico]
      have hsub : Ico t2 t3 ∩ Ioc 0 Ltot ⊆ Icc t2 t3:=fun x hx => ⟨hx.1.1, hx.1.2.le⟩
      have hc3 : ContinuousOn (fun u => -(refY (g2 (L2-(u-t2))))) (Icc t2 t3) :=
        (refY.continuous.comp_continuousOn (hg2_cont.comp (continuous_const.sub (continuous_id.sub continuous_const)).continuousOn
          (fun x hx => ⟨by dsimp only [Pi.sub_apply, id_eq, t3, t2, t1, Lm] at hx ⊢; linarith only [hx.2],
                        by dsimp only [Pi.sub_apply, id_eq, t2, t1, Lm] at hx ⊢; linarith only [hx.1]⟩))).neg
      exact (hc3.aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono hsub le_rfl)
    exact (m1.add m2).add m3
  obtain ⟨Bg, hBg⟩:=hgP2_bd
  have hgP2_mem : MemLp gP2 2 (volume.restrict (Ioc 0 Ltot)) :=
    MemLp.of_bound hgP2_meas Bg (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; exact hBg u (Ioc_subset_Icc_self hu))
  have hgP2_int : ∀ x y, 0 ≤ x → x ≤ y → y ≤ Ltot → IntervalIntegrable gP2 volume x y:=fun x y hx hxy hy =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (IntegrableOn.mono_set (hgP2_mem.integrable one_le_two) (Ioc_subset_Ioc hx hy))
  let ψP2 : ℝ → EuclideanSpace ℝ (Fin 2):=fun u => ψ1 0 + ∫ t in (0 : ℝ)..u, gP2 t
  have hpiece1 : ∀ u ∈ Icc 0 t1, ψP2 u = ψ1 u:=fun u hu => by
    have : ∫ t in (0 : ℝ)..u, gP2 t = ∫ t in (0 : ℝ)..u, g1 t:=by
      rw [integral_of_le hu.1, integral_of_le hu.1,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by simp [gP2, lt_of_lt_of_le ht.2 hu.2]
    dsimp only [ψP2]; rw [this, ← hψ1_ftc u hu]
  have hψ1_eq_φM : ψ1 L1 = φM σ:=by
    rw [hψ1_end]
  have hpiece2 : ∀ u ∈ Icc t1 t2, ψP2 u = φM (σ + (u-t1)):=fun u hu => by
    dsimp only [ψP2]
    rw [← integral_add_adjacent_intervals (hgP2_int 0 t1 le_rfl hL1_pos.le (by linarith))
          (hgP2_int t1 u hL1_pos.le hu.1 (by linarith [hu.2])), ← add_assoc,
        show ψ1 0 + ∫ t in (0 : ℝ)..t1, gP2 t = ψP2 t1 from rfl, hpiece1 t1 ⟨hL1_pos.le, le_rfl⟩, hψ1_eq_φM]
    have hmid : ∫ t in t1..u, gP2 t = ∫ s in σ..(σ + (u-t1)), gM s:=by
      have h1 : ∫ t in t1..u, gP2 t = ∫ t in t1..u, gM (σ + (t-t1)):=by
        rw [integral_of_le hu.1, integral_of_le hu.1,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
          simp [gP2, not_lt.mpr ht.1.le, lt_of_lt_of_le ht.2 hu.2]
      rw [h1]
      have h2:=integral_comp_add_left (fun x => gM (σ + x)) (-t1) (a:=t1) (b:=u)
      have h3:=integral_comp_add_left gM σ (a:=0) (b:=u-t1)
      rw [show -t1+t1=0 by ring, show -t1+u=u-t1 by ring] at h2
      rw [add_zero] at h3
      rw [← h3, ← h2]
      exact integral_congr fun x _ => by congr 1; ring
    rw [hmid, integral_eq_sub_of_hasDerivAt (fun s hs => by
      rw [uIcc_of_le (by linarith [hu.1])] at hs
      exact hφM_d s ⟨by linarith [hσ_pos, hs.1], by linarith [hσ'_Ioc.1, hu.2, hs.2]⟩)
      ((hgM_cont.mono (Icc_subset_Icc le_rfl (by linarith [hu.2]))).intervalIntegrable_of_Icc (by linarith [hu.1])),
      add_sub_cancel]
  have hrefY_ψ2_end : refY (ψ2 L2) = φM (ℓ - σ'):=by
    rw [hψ2_end]; dsimp only [φM]; rw [show R (ℓ - σ')=R₀ from hRrev_eq,
      show θrev σ'=2*π - θ (ℓ - σ') from rfl,
      Real.cos_two_pi_sub, Real.sin_two_pi_sub, hrefY_apply]
    ext i; fin_cases i <;> simp [PiLp.single_apply]
  have hpiece3 : ∀ u ∈ Icc t2 t3, ψP2 u=refY (ψ2 (L2-(u-t2))):=fun u hu => by
    dsimp only [ψP2]
    rw [← integral_add_adjacent_intervals (hgP2_int 0 t2 le_rfl (by linarith) (by linarith))
          (hgP2_int t2 u (by linarith) hu.1 (by linarith [hu.2])), ← add_assoc,
        show ψ1 0 + ∫ t in (0 : ℝ)..t2, gP2 t = ψP2 t2 from rfl, hpiece2 t2 ⟨ht1_le_t2, le_rfl⟩,
        show σ + (t2-t1) = ℓ - σ' by dsimp only [t2, t1, Lm]; ring, ← hrefY_ψ2_end]
    have hmid : ∫ t in t2..u, gP2 t = -(refY (∫ s in (L2-(u-t2))..L2, g2 s)):=by
      have h1 : ∫ t in t2..u, gP2 t = ∫ t in t2..u, -(refY (g2 (L2-(t-t2)))):=by
        rw [integral_of_le hu.1, integral_of_le hu.1,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
          simp [gP2, not_lt.mpr (ht1_le_t2.trans ht.1.le), not_lt.mpr ht.1.le, lt_of_lt_of_le ht.2 hu.2]
      rw [h1, intervalIntegral.integral_neg]; congr 1
      have hu2_le : u ≤ t2+L2:=hu.2
      have h0_le_lo : 0 ≤ L2-(u-t2):=by linarith only [hu2_le]
      have hlo_le_L2 : L2-(u-t2) ≤ L2:=by linarith only [hu.1]
      have hclm:=refY.intervalIntegral_comp_comm ((hg2_cont.mono (Icc_subset_Icc h0_le_lo le_rfl)).intervalIntegrable_of_Icc (μ:=volume) hlo_le_L2)
      rw [← hclm]
      have hsub:=integral_comp_sub_left (fun s => refY (g2 s)) (L2+t2) (a:=t2) (b:=u)
      simp only [show L2+t2-t2=L2 by ring, show L2+t2-u=L2-(u-t2) by ring,
        show ∀ t, L2+t2-t=L2-(t-t2) by intro t; ring] at hsub
      exact hsub
    rw [hmid]
    have hftc : ∫ s in (L2-(u-t2))..L2, g2 s = ψ2 L2 - ψ2 (L2-(u-t2)):=by
      have h1:=hψ2_ftc L2 ⟨hL2_pos.le, le_rfl⟩
      have hu2_le : u ≤ t2+L2:=hu.2
      have h0_le_lo : 0 ≤ L2-(u-t2):=by linarith only [hu2_le]
      have hlo_le_L2 : L2-(u-t2) ≤ L2:=by linarith only [hu.1]
      have h2:=hψ2_ftc (L2-(u-t2)) ⟨h0_le_lo, hlo_le_L2⟩
      have:=integral_add_adjacent_intervals
        ((hg2_cont.mono (Icc_subset_Icc_right hlo_le_L2)).intervalIntegrable_of_Icc (μ:=volume) h0_le_lo)
        ((hg2_cont.mono (Icc_subset_Icc h0_le_lo le_rfl)).intervalIntegrable_of_Icc (μ:=volume) hlo_le_L2)
      have:=eq_sub_of_add_eq' (show ψ2 (L2-(u-t2)) + ∫ s in (L2-(u-t2))..L2, g2 s = ψ2 L2 by
        rw [h2, h1, add_assoc, this])
      exact this
    rw [hftc, map_sub]; abel
  have hpiece4 : ∀ u ∈ Icc t3 Ltot, ψP2 u = ψ1 0:=fun u hu => by
    dsimp only [ψP2]
    rw [← integral_add_adjacent_intervals (hgP2_int 0 t3 le_rfl (by linarith) ht3_le_L)
          (hgP2_int t3 u (by linarith) hu.1 hu.2), ← add_assoc,
        show ψ1 0 + ∫ t in (0 : ℝ)..t3, gP2 t = ψP2 t3 from rfl, hpiece3 t3 ⟨ht2_le_t3, le_rfl⟩,
        show L2-(t3-t2)=0 by dsimp only [t3]; ring, hψ2_0, hψ1_0]
    have h0 : ∫ t in t3..u, gP2 t=0:=by
      rw [integral_of_le hu.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have : ∫ t in Ioo t3 u, gP2 t = ∫ _ in Ioo t3 u, (0 : EuclideanSpace ℝ (Fin 2)) :=
        setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
          simp [gP2, not_lt.mpr ((ht1_le_t2.trans ht2_le_t3).trans ht.1.le),
            not_lt.mpr (ht2_le_t3.trans ht.1.le), not_lt.mpr ht.1.le]
      rw [this, MeasureTheory.integral_zero]
    rw [h0, add_zero, hrefY_apply]; ext i; fin_cases i <;> simp [PiLp.single_apply]
  set α : ℝ:=Ltot/(2*π)
  have hα_pos : 0 < α:=div_pos hLtot_pos h2pi
  have hψP2_nz : ∀ u ∈ Icc 0 Ltot, ψP2 u ≠ 0:=fun u hu h0 => by
    by_cases h1 : u ≤ t1
    · rw [hpiece1 u ⟨hu.1, h1⟩] at h0; have:=hψ1_norm u ⟨hu.1, h1⟩; rw [h0, norm_zero] at this; linarith only [this, hR₀_pos]
    by_cases h2 : u ≤ t2
    · rw [hpiece2 u ⟨le_of_not_ge h1, h2⟩] at h0
      have hsq : ‖φM (σ + (u-t1))‖ ^ 2=(R (σ + (u-t1))) ^ 2:=by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [φM, PiLp.single_apply, mul_pow, sq_abs]
        linear_combination (R (σ + (u-t1))) ^ 2*Real.cos_sq_add_sin_sq (θ (σ + (u-t1)))
      rw [h0, norm_zero] at hsq
      have hRp:=hR_pos (σ + (u-t1)) ⟨by dsimp only [t1] at h1; linarith only [hσ_pos, h1],
        by dsimp only [t2, t1, Lm] at h2; linarith only [hσ'_Ioc.1, h2]⟩
      nlinarith only [hsq, hRp]
    by_cases h3 : u ≤ t3
    · rw [hpiece3 u ⟨le_of_not_ge h2, h3⟩] at h0
      have hn:=hrefY_norm (ψ2 (L2-(u-t2))); rw [h0, norm_zero] at hn
      have h2n:=hψ2_norm (L2-(u-t2)) ⟨by dsimp only [t3] at h3; linarith only [h3], by linarith only [not_le.mp h2]⟩
      linarith only [hn, h2n, hR₀_pos]
    · rw [hpiece4 u ⟨le_of_not_ge h3, hu.2⟩] at h0; have:=hψ1_norm 0 ⟨le_rfl, hL1_pos.le⟩; rw [h0, norm_zero] at this; linarith only [this, hR₀_pos]
  have hψP2_sgn : ∫ u in (0 : ℝ)..Ltot, H1Per.signVec (ψP2 u)=0:=by
    have hs_c : ContinuousOn (fun u => H1Per.signVec (ψP2 u)) (Icc 0 Ltot):=by
      have h_u : IntegrableOn gP2 (uIcc 0 Ltot) volume:=by
        rw [uIcc_of_le hLtot_pos.le]
        exact IntegrableOn.congr_set_ae (hgP2_mem.integrable one_le_two) Ioc_ae_eq_Icc.symm
      have hc : ContinuousOn ψP2 (Icc 0 Ltot):=by
        have hpr:=continuousOn_primitive_interval h_u
        rw [uIcc_of_le hLtot_pos.le] at hpr; exact continuousOn_const.add hpr
      exact ((hc.norm.inv₀ fun v hv => norm_ne_zero_iff.mpr (hψP2_nz v hv)).smul hc).congr
        fun v hv => H1Per.signVec_of_ne_zero (hψP2_nz v hv)
    have hi : ∀ x y, 0 ≤ x → x ≤ y → y ≤ Ltot → IntervalIntegrable (fun u => H1Per.signVec (ψP2 u)) volume x y :=
      fun x y hx hxy hy => (hs_c.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy
    rw [← integral_add_adjacent_intervals (hi 0 t1 le_rfl hL1_pos.le (by linarith)) (hi t1 Ltot hL1_pos.le (by linarith) le_rfl),
        ← integral_add_adjacent_intervals (hi t1 t2 hL1_pos.le ht1_le_t2 (by linarith)) (hi t2 Ltot (by linarith) (by linarith) le_rfl),
        ← integral_add_adjacent_intervals (hi t2 t3 (by linarith) ht2_le_t3 ht3_le_L) (hi t3 Ltot (by linarith) ht3_le_L le_rfl)]
    have hI1 : ∫ u in (0 : ℝ)..t1, H1Per.signVec (ψP2 u) =
        (∫ s in (0 : ℝ)..σ, Real.cos (θ s)) • EuclideanSpace.single 0 (1 : ℝ) +
        (∫ s in (0 : ℝ)..σ, Real.sin (θ s)) • EuclideanSpace.single 1 (1 : ℝ):=by
      rw [integral_congr (g:=fun u => H1Per.signVec (ψ1 u)) fun u hu => by
        rw [uIcc_of_le hL1_pos.le] at hu; exact congrArg H1Per.signVec (hpiece1 u hu)]
      change ∫ u in (0 : ℝ)..L1, H1Per.signVec (ψ1 u)=_
      rw [hψ1_sgn]
      congr 1
      · congr 1; rw [integral_of_le hσ_pos.le, integral_of_le hσ_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by simp [θE, not_le_of_gt hs.1]
      · congr 1; rw [integral_of_le hσ_pos.le, integral_of_le hσ_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by simp [θE, not_le_of_gt hs.1]
    have hI2 : ∫ u in t1..t2, H1Per.signVec (ψP2 u) =
        (∫ s in σ..(ℓ - σ'), Real.cos (θ s)) • EuclideanSpace.single 0 (1 : ℝ) +
        (∫ s in σ..(ℓ - σ'), Real.sin (θ s)) • EuclideanSpace.single 1 (1 : ℝ):=by
      rw [integral_congr (g:=fun u => Real.cos (θ (σ + (u-t1))) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          Real.sin (θ (σ + (u-t1))) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) fun u hu => by
        rw [uIcc_of_le ht1_le_t2] at hu; rw [hpiece2 u hu]
        dsimp only [φM]; rw [H1Per.signVec_smul_pos (hR_pos _ ⟨by linarith only [hσ_pos, hu.1], by linarith only [hσ'_Ioc.1, hu.2]⟩),
          H1Per.signVec_of_ne_zero (by intro h; have h0:=congrArg (fun v => v 0 ^ 2+v 1 ^ 2) h; simp [PiLp.single_apply] at h0)]
        have hn1 : ‖Real.cos (θ (σ + (u-t1))) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)+Real.sin (θ (σ + (u-t1))) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖=1:=by
          have hsq : ‖Real.cos (θ (σ + (u-t1))) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)+Real.sin (θ (σ + (u-t1))) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ^ 2=1:=by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [PiLp.single_apply, Real.cos_sq_add_sin_sq]
          nlinarith only [norm_nonneg (Real.cos (θ (σ + (u-t1))) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)+Real.sin (θ (σ + (u-t1))) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)), hsq]
        rw [hn1, inv_one, one_smul]]
      have hsh:=integral_comp_add_left (fun s => Real.cos (θ s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)+Real.sin (θ s) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (σ - t1) (a:=t1) (b:=t2)
      simp only [show σ - t1+t1 = σ by ring, show σ - t1+t2 = ℓ - σ' by dsimp only [t2, t1, Lm]; ring,
        show ∀ u, σ - t1+u = σ + (u-t1) by intro u; ring] at hsh
      have hσ_le_end : σ ≤ ℓ - σ':=by linarith only [hσ_sum_lt]
      have hθ_sub : ∀ s ∈ Icc σ (ℓ - σ'), s ∈ Ioo 0 ℓ:=fun s hs =>
        ⟨by linarith only [hσ_pos, hs.1], by linarith only [hσ'_Ioc.1, hs.2]⟩
      have hci1 : IntervalIntegrable (fun s => Real.cos (θ s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) volume σ (ℓ - σ') :=
        ((Real.continuous_cos.comp_continuousOn fun s hs => (hθd s (hθ_sub s hs)).continuousAt.continuousWithinAt).smul continuousOn_const).intervalIntegrable_of_Icc (μ:=volume) hσ_le_end
      have hci2 : IntervalIntegrable (fun s => Real.sin (θ s) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) volume σ (ℓ - σ') :=
        ((Real.continuous_sin.comp_continuousOn fun s hs => (hθd s (hθ_sub s hs)).continuousAt.continuousWithinAt).smul continuousOn_const).intervalIntegrable_of_Icc (μ:=volume) hσ_le_end
      rw [hsh, intervalIntegral.integral_add hci1 hci2,
        intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
    have hI3 : ∫ u in t2..t3, H1Per.signVec (ψP2 u) =
        (∫ s in (ℓ - σ')..ℓ, Real.cos (θ s)) • EuclideanSpace.single 0 (1 : ℝ) +
        (∫ s in (ℓ - σ')..ℓ, Real.sin (θ s)) • EuclideanSpace.single 1 (1 : ℝ):=by
      have href_s : ∀ v, H1Per.signVec (refY v)=refY (H1Per.signVec v):=fun v => by
        unfold H1Per.signVec; by_cases hv : v=0
        · simp [hv]
        · have hrv : refY v ≠ 0:=fun h => hv (norm_eq_zero.mp (by rw [← hrefY_norm v, h, norm_zero]))
          simp [hv, hrv, hrefY_norm v]
      rw [integral_congr (g:=fun u => refY (H1Per.signVec (ψ2 (L2-(u-t2))))) fun u hu => by
        rw [uIcc_of_le ht2_le_t3] at hu; rw [hpiece3 u hu, href_s]]
      have hsub:=integral_comp_sub_left (fun x => refY (H1Per.signVec (ψ2 x))) (L2+t2) (a:=t2) (b:=t3)
      simp only [show L2+t2-t2=L2 by ring, show L2+t2-t3=0 by dsimp only [t3]; ring,
        show ∀ u, L2+t2-u=L2-(u-t2) by intro u; ring] at hsub
      have hψ2_cont : ContinuousOn ψ2 (Icc 0 L2):=by
        have h_u : IntegrableOn g2 (uIcc 0 L2) volume:=by
          rw [uIcc_of_le hL2_pos.le]; exact hg2_cont.integrableOn_Icc
        have hpr:=continuousOn_primitive_interval h_u
        rw [uIcc_of_le hL2_pos.le] at hpr
        exact (continuousOn_const.add hpr).congr fun x hx => hψ2_ftc x hx
      have hψ2_sgn_c : ContinuousOn (fun x => H1Per.signVec (ψ2 x)) (Icc 0 L2) :=
        ((hψ2_cont.norm.inv₀ fun x hx => by rw [hψ2_norm x hx]; exact hR₀_pos.ne').smul hψ2_cont).congr
          fun x hx => H1Per.signVec_of_ne_zero (norm_pos_iff.mp (by rw [hψ2_norm x hx]; exact hR₀_pos))
      rw [hsub, refY.intervalIntegral_comp_comm (hψ2_sgn_c.intervalIntegrable_of_Icc (μ:=volume) hL2_pos.le),
        hψ2_sgn, map_add, map_smul, map_smul]
      have hrc : ∫ t in (0 : ℝ)..σ', Real.cos (θrE t) = ∫ s in (ℓ - σ')..ℓ, Real.cos (θ s):=by
        rw [integral_of_le hσ'_Ioc.1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
          setIntegral_congr_fun (g:=fun t => Real.cos (θ (ℓ - t))) isOpen_Ioo.measurableSet
            fun t ht => by simp [θrE, not_le_of_gt ht.1, θrev, Real.cos_two_pi_sub],
          Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le hσ'_Ioc.1.le]
        have:=integral_comp_sub_left (fun s => Real.cos (θ s)) ℓ (a:=0) (b:=σ')
        simpa [sub_zero] using this
      have hrs : -(∫ t in (0 : ℝ)..σ', Real.sin (θrE t)) = ∫ s in (ℓ - σ')..ℓ, Real.sin (θ s):=by
        rw [integral_of_le hσ'_Ioc.1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
          setIntegral_congr_fun (g:=fun t => -Real.sin (θ (ℓ - t))) isOpen_Ioo.measurableSet
            fun t ht => by simp [θrE, not_le_of_gt ht.1, θrev, Real.sin_two_pi_sub],
          Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le hσ'_Ioc.1.le,
          intervalIntegral.integral_neg, neg_neg]
        have:=integral_comp_sub_left (fun s => Real.sin (θ s)) ℓ (a:=0) (b:=σ')
        simpa [sub_zero] using this
      rw [hrc, show refY (EuclideanSpace.single 0 1)=EuclideanSpace.single 0 1 by rw [hrefY_apply]; ext i; fin_cases i <;> simp [PiLp.single_apply],
        show refY (EuclideanSpace.single 1 1) = -(EuclideanSpace.single 1 1) by rw [hrefY_apply]; ext i; fin_cases i <;> simp [PiLp.single_apply],
        smul_neg, ← neg_smul, hrs]
    have hI4 : ∫ u in t3..Ltot, H1Per.signVec (ψP2 u)=(2*π - ℓ) • EuclideanSpace.single 0 (1 : ℝ):=by
      rw [integral_congr (g:=fun _ => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) fun u hu => by
        rw [uIcc_of_le ht3_le_L] at hu; rw [hpiece4 u hu, hψ1_0, H1Per.signVec_smul_pos hR₀_pos,
        H1Per.signVec_of_ne_zero (by intro h; have:=congrArg (fun v => v 0) h; simp [PiLp.single_apply] at this)]
        have hn : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖=1:=by
          have hsq : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2=1:=by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [PiLp.single_apply]
          nlinarith only [norm_nonneg (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)), hsq]
        rw [hn, inv_one, one_smul]]
      rw [intervalIntegral.integral_const, show Ltot-t3=2*π - ℓ by dsimp only [Ltot]; ring]
    rw [hI1, hI2, hI3, hI4]
    have hcs_sum : (∫ s in (0 : ℝ)..σ, Real.cos (θ s))+(∫ s in σ..(ℓ - σ'), Real.cos (θ s)) +
        (∫ s in (ℓ - σ')..ℓ, Real.cos (θ s)) = -(2*π - ℓ):=by
      rw [← hcos_int]
      have hcos_all : IntegrableOn (fun s => Real.cos (θ s)) (Ioc 0 ℓ) volume:=by
        have hm : AEStronglyMeasurable (fun s => Real.cos (θ s)) (volume.restrict (Ioc 0 ℓ)):=by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact (Real.continuous_cos.comp_continuousOn fun s hs => (hθd s hs).continuousAt.continuousWithinAt).aestronglyMeasurable isOpen_Ioo.measurableSet
        exact (integrableOn_const (C:=(1 : ℝ)) (hs:=measure_Ioc_lt_top.ne)).mono' hm
          (Eventually.of_forall fun _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
      have hi : ∀ x y, 0 ≤ x → x ≤ y → y ≤ ℓ → IntervalIntegrable (fun s => Real.cos (θ s)) volume x y :=
        fun x y hx hxy hy => (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (hcos_all.mono_set (Ioc_subset_Ioc hx hy))
      calc (∫ s in (0 : ℝ)..σ, Real.cos (θ s))+(∫ s in σ..(ℓ - σ'), Real.cos (θ s))+(∫ s in (ℓ - σ')..ℓ, Real.cos (θ s))
          = (∫ s in (0 : ℝ)..(ℓ - σ'), Real.cos (θ s))+(∫ s in (ℓ - σ')..ℓ, Real.cos (θ s)):=by
            rw [integral_add_adjacent_intervals (hi 0 σ le_rfl hσ_pos.le (by linarith only [hσ_sum_lt, hσ'_Ioc.1])) (hi σ (ℓ - σ') hσ_pos.le (by linarith only [hσ_sum_lt]) (by linarith only [hσ'_Ioc.1]))]
        _ = ∫ s in (0 : ℝ)..ℓ, Real.cos (θ s) :=
            integral_add_adjacent_intervals (hi 0 (ℓ - σ') le_rfl (by linarith only [hσ_pos, hσ_sum_lt]) (by linarith only [hσ'_Ioc.1])) (hi (ℓ - σ') ℓ (by linarith only [hσ_pos, hσ_sum_lt]) (by linarith only [hσ'_Ioc.1]) le_rfl)
    have hsn_sum : (∫ s in (0 : ℝ)..σ, Real.sin (θ s))+(∫ s in σ..(ℓ - σ'), Real.sin (θ s)) +
        (∫ s in (ℓ - σ')..ℓ, Real.sin (θ s))=0:=by
      have hsin_all : IntegrableOn (fun s => Real.sin (θ s)) (Ioc 0 ℓ) volume:=by
        have hm : AEStronglyMeasurable (fun s => Real.sin (θ s)) (volume.restrict (Ioc 0 ℓ)):=by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact (Real.continuous_sin.comp_continuousOn fun s hs => (hθd s hs).continuousAt.continuousWithinAt).aestronglyMeasurable isOpen_Ioo.measurableSet
        exact (integrableOn_const (C:=(1 : ℝ)) (hs:=measure_Ioc_lt_top.ne)).mono' hm
          (Eventually.of_forall fun _ => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)
      have hi : ∀ x y, 0 ≤ x → x ≤ y → y ≤ ℓ → IntervalIntegrable (fun s => Real.sin (θ s)) volume x y :=
        fun x y hx hxy hy => (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (hsin_all.mono_set (Ioc_subset_Ioc hx hy))
      calc (∫ s in (0 : ℝ)..σ, Real.sin (θ s))+(∫ s in σ..(ℓ - σ'), Real.sin (θ s))+(∫ s in (ℓ - σ')..ℓ, Real.sin (θ s))
          = (∫ s in (0 : ℝ)..(ℓ - σ'), Real.sin (θ s))+(∫ s in (ℓ - σ')..ℓ, Real.sin (θ s)):=by
            rw [integral_add_adjacent_intervals (hi 0 σ le_rfl hσ_pos.le (by linarith only [hσ_sum_lt, hσ'_Ioc.1])) (hi σ (ℓ - σ') hσ_pos.le (by linarith only [hσ_sum_lt]) (by linarith only [hσ'_Ioc.1]))]
        _ = ∫ s in (0 : ℝ)..ℓ, Real.sin (θ s) :=
            integral_add_adjacent_intervals (hi 0 (ℓ - σ') le_rfl (by linarith only [hσ_pos, hσ_sum_lt]) (by linarith only [hσ'_Ioc.1])) (hi (ℓ - σ') ℓ (by linarith only [hσ_pos, hσ_sum_lt]) (by linarith only [hσ'_Ioc.1]) le_rfl)
        _=0:=hsin_int
    ext i; fin_cases i <;> simp [PiLp.single_apply] <;> linarith
  set Ntilde : ℝ:=∫ u in (0 : ℝ)..Ltot, ‖gP2 u‖ ^ 2
  set Dtilde : ℝ:=∫ u in (0 : ℝ)..Ltot, ‖ψP2 u‖ ^ 2
  have hRQ_ineq : lam*Dtilde ≤ α ^ 2*Ntilde :=
    test_curve_rescale hLtot_pos hψs_e hmin embC hemb_norm hemb_sign (ψ1 0) gP2 ψP2 hgP2_mem
      (fun _ => rfl) (hpiece4 Ltot ⟨ht3_le_L, le_rfl⟩) hψP2_nz hψP2_sgn
  have hN_ub : Ntilde ≤ lam-(1/4)*a ^ 2 * σ:=by
    have hi : ∀ x y, 0 ≤ x → x ≤ y → y ≤ Ltot → IntervalIntegrable (fun u => ‖gP2 u‖ ^ 2) volume x y :=
      fun x y hx hxy hy => (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr
        ((hgP2_mem.integrable_norm_pow two_ne_zero).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hx hy) le_rfl))
    have hsp : Ntilde=(∫ u in (0 : ℝ)..t1, ‖gP2 u‖ ^ 2)+(∫ u in t1..t2, ‖gP2 u‖ ^ 2) +
        (∫ u in t2..t3, ‖gP2 u‖ ^ 2) + ∫ u in t3..Ltot, ‖gP2 u‖ ^ 2:=by
      dsimp only [Ntilde]
      rw [← integral_add_adjacent_intervals (hi 0 t1 le_rfl hL1_pos.le (by linarith)) (hi t1 Ltot hL1_pos.le (by linarith) le_rfl),
          ← integral_add_adjacent_intervals (hi t1 t2 hL1_pos.le ht1_le_t2 (by linarith)) (hi t2 Ltot (by linarith) (by linarith) le_rfl),
          ← integral_add_adjacent_intervals (hi t2 t3 (by linarith) ht2_le_t3 ht3_le_L) (hi t3 Ltot (by linarith) ht3_le_L le_rfl)]
      ring
    have hE1 : ∫ u in (0 : ℝ)..t1, ‖gP2 u‖ ^ 2 ≤ 2000000*a ^ 2 * σ * ε_θ ^ 2:=by
      have : ∫ u in (0 : ℝ)..t1, ‖gP2 u‖ ^ 2 = ∫ u in (0 : ℝ)..L1, ‖g1 u‖ ^ 2:=by
        rw [integral_of_le hL1_pos.le, integral_of_le hL1_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun u hu => by simp [gP2, hu.2]
      rw [this]
      have hrat : (R₀ / σ) ^ 2 ≤ (2*a) ^ 2:=pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hσ_pos).mpr hR₀_hi) 2
      have hθ2 : (θ σ) ^ 2 ≤ ε_θ ^ 2 :=
        pow_le_pow_left₀ (hgood σ hσ_mem).2.2.2.2.1.1.le (hgood σ hσ_mem).2.2.2.2.1.2 2
      exact hψ1_en.trans (by
        calc 500000*(R₀ / σ) ^ 2 * σ * (θ σ) ^ 2
            ≤ 500000*(2*a) ^ 2 * σ * ε_θ ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by norm_num)) hσ_pos.le)
                hθ2 (sq_nonneg _) (by positivity)
          _=2000000*a ^ 2 * σ * ε_θ ^ 2:=by ring)
    have hE3 : ∫ u in t2..t3, ‖gP2 u‖ ^ 2 ≤ 128000000*a ^ 2 * σ * ε_θ ^ 2:=by
      have : ∫ u in t2..t3, ‖gP2 u‖ ^ 2 = ∫ s in (0 : ℝ)..L2, ‖g2 s‖ ^ 2:=by
        rw [integral_of_le ht2_le_t3, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
          setIntegral_congr_fun (g:=fun u => ‖g2 (L2-(u-t2))‖ ^ 2) isOpen_Ioo.measurableSet
            fun u hu => by simp [gP2, not_lt.mpr (ht1_le_t2.trans hu.1.le), not_lt.mpr hu.1.le, hu.2, norm_neg, hrefY_norm],
          Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le ht2_le_t3]
        have hsub:=integral_comp_sub_left (fun s => ‖g2 s‖ ^ 2) (L2+t2) (a:=t2) (b:=t3)
        simpa [show L2+t2-t2=L2 by ring, show L2+t2-t3=0 by dsimp only [t3]; ring,
          show ∀ u, L2+t2-u=L2-(u-t2) by intro u; ring] using hsub
      rw [this]
      have hrat : (R₀ / σ') ^ 2 ≤ (8*a) ^ 2:=pow_le_pow_left₀ (div_nonneg hR₀_pos.le hσ'_Ioc.1.le)
        ((div_le_iff₀ hσ'_Ioc.1).mpr (by nlinarith only [hR₀_hi, hσ'_lo, ha_pos])) 2
      have hθ2 : (θrev σ') ^ 2 ≤ ε_θ ^ 2 :=
        pow_le_pow_left₀ (hgood σ' hσ'_Ioc).2.2.2.2.2.1.le (hgood σ' hσ'_Ioc).2.2.2.2.2.2 2
      exact hψ2_en.trans (by
        calc 500000*(R₀ / σ') ^ 2 * σ'*(θrev σ') ^ 2
            ≤ 500000*(8*a) ^ 2*(4 * σ) * ε_θ ^ 2 :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hrat (by norm_num)) hσ'_hi hσ'_Ioc.1.le (by positivity))
                hθ2 (sq_nonneg _) (by positivity)
          _=128000000*a ^ 2 * σ * ε_θ ^ 2:=by ring)
    have hE4 : ∫ u in t3..Ltot, ‖gP2 u‖ ^ 2=0:=by
      rw [integral_of_le ht3_le_L, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have : ∫ u in Ioo t3 Ltot, ‖gP2 u‖ ^ 2 = ∫ _ in Ioo t3 Ltot, (0 : ℝ) :=
        setIntegral_congr_fun isOpen_Ioo.measurableSet fun u hu => by
          simp only [gP2, not_lt.mpr ((ht1_le_t2.trans ht2_le_t3).trans hu.1.le),
            not_lt.mpr (ht2_le_t3.trans hu.1.le), not_lt.mpr hu.1.le, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      rw [this, MeasureTheory.integral_zero]
    have hE2 : ∫ u in t1..t2, ‖gP2 u‖ ^ 2 ≤ lam-(1/2)*a ^ 2 * σ:=by
      have hmid_eq : ∫ u in t1..t2, ‖gP2 u‖ ^ 2 = ∫ s in σ..(ℓ - σ'), ((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2):=by
        rw [integral_of_le ht1_le_t2, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
          setIntegral_congr_fun (g:=fun u => (R' (σ + (u-t1))) ^ 2+(R (σ + (u-t1))) ^ 2*(deriv θ (σ + (u-t1))) ^ 2)
            isOpen_Ioo.measurableSet fun u hu => by
              simp only [gP2, not_lt.mpr hu.1.le, hu.2, ↓reduceIte]
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [gM, PiLp.single_apply, mul_pow]
              have hcs:=Real.cos_sq_add_sin_sq (θ (σ + (u-t1)))
              linear_combination ((R' (σ + (u-t1))) ^ 2+(R (σ + (u-t1))) ^ 2*(deriv θ (σ + (u-t1))) ^ 2)*hcs,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_of_le ht1_le_t2]
        have hsh:=integral_comp_add_left (fun s => (R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) (σ - t1) (a:=t1) (b:=t2)
        simpa [show σ - t1+t1 = σ by ring, show σ - t1+t2 = ℓ - σ' by dsimp only [t2, t1, Lm]; ring,
          show ∀ u, σ - t1+u = σ + (u-t1) by intro u; ring] using hsh
      rw [hmid_eq]
      have hkin_int : ∀ x y, 0 ≤ x → x ≤ y → y ≤ ℓ →
          IntegrableOn (fun s => (R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) (Ioc x y):=fun x y hx hxy hy => by
        have hcont : ContinuousOn (fun s => (R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) (Ioo 0 ℓ):=fun s hs =>
          ((((hR'd s hs).continuousAt.pow 2).add
            (((hRd s hs).continuousAt.pow 2).mul ((hθ_cont.continuousAt (isOpen_Ioo.mem_nhds hs)).pow 2)))).continuousWithinAt
        have hbdd : ∀ s ∈ Ioo 0 ℓ, ‖(R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2‖ ≤ 2*(max E 0 + μ₀):=fun s hs => by
          rw [Real.norm_of_nonneg (by positivity)]
          have hEs:=hE s hs; have hcos:=Real.neg_one_le_cos (θ s)
          nlinarith only [hEs, hcos, sq_nonneg (R s), hlam_pos, hμ₀_pos, le_max_left E 0, le_max_right E 0]
        have hm_all : AEStronglyMeasurable (fun s => (R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) (volume.restrict (Ioc 0 ℓ)):=by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact hcont.aestronglyMeasurable isOpen_Ioo.measurableSet
        refine (integrableOn_const (C:=2*(max E 0 + μ₀)) (hs:=measure_Ioc_lt_top.ne)).mono'
          (hm_all.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hx hy) le_rfl)) ?_
        filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hx hy) le_rfl)
          (by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact ae_restrict_mem isOpen_Ioo.measurableSet)] with s hs
        exact hbdd s hs
      have hleft : (9/16)*a ^ 2 * σ ≤ ∫ s in (0 : ℝ)..σ, ((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2):=by
        rw [integral_of_le hσ_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        have h1:=setIntegral_mono_on (integrableOn_const (C:=(9/16)*a ^ 2) (hs:=measure_Ioo_lt_top.ne))
          ((hkin_int 0 σ le_rfl hσ_pos.le (by linarith only [hσ_mem.2, hδ_ℓ, hℓ_pos])).mono_set Ioo_subset_Ioc_self)
          isOpen_Ioo.measurableSet fun s hs => by
            have hg:=(hgood s ⟨hs.1, hs.2.le.trans hσ_mem.2⟩).2.2.1
            nlinarith only [hg, sq_nonneg (R s*deriv θ s), ha_pos]
        simpa [setIntegral_const, Real.volume_real_Ioo_of_le hσ_pos.le, mul_comm] using h1
      have hright : (9/64)*a ^ 2 * σ ≤ ∫ s in (ℓ - σ')..ℓ, ((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2):=by
        have hch:=integral_comp_sub_left (fun s => (R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) ℓ (a:=0) (b:=σ')
        rw [sub_zero] at hch; rw [← hch, integral_of_le hσ'_Ioc.1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        have hpre : (fun t : ℝ => ℓ - t) ⁻¹' Ioc (ℓ - σ') ℓ = Ico 0 σ':=by
          ext t; simp only [mem_preimage, mem_Ioc, mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]
        have hmp : MeasurePreserving (fun t : ℝ => ℓ - t) (volume.restrict (Ico 0 σ')) (volume.restrict (Ioc (ℓ - σ') ℓ)):=by
          rw [← hpre]; exact (Measure.measurePreserving_sub_left volume ℓ).restrict_preimage_emb (measurableEmbedding_subLeft ℓ) _
        have hint_rev : IntegrableOn (fun t => (R' (ℓ - t)) ^ 2+(R (ℓ - t)) ^ 2*(deriv θ (ℓ - t)) ^ 2) (Ioo 0 σ') :=
          (hmp.integrable_comp_of_integrable
            (hkin_int (ℓ - σ') ℓ (by linarith only [hσ'_Ioc.2, hδ_ℓ, hℓ_pos]) (by linarith only [hσ'_Ioc.1]) le_rfl)).mono_measure (Measure.restrict_mono Ioo_subset_Ico_self le_rfl)
        have h1:=setIntegral_mono_on (integrableOn_const (C:=(9/16)*a ^ 2) (hs:=measure_Ioo_lt_top.ne))
          hint_rev isOpen_Ioo.measurableSet fun t ht => by
            have hg:=(hgood t ⟨ht.1, ht.2.le.trans hσ'_Ioc.2⟩).2.2.2.1; dsimp only [Rrev'] at hg
            nlinarith only [hg, sq_nonneg (R (ℓ - t)*deriv θ (ℓ - t)), ha_pos]
        simp only [setIntegral_const, Real.volume_real_Ioo_of_le hσ'_Ioc.1.le, sub_zero, smul_eq_mul] at h1
        nlinarith only [h1, hσ'_lo, sq_nonneg a]
      have hspl : ∫ s in (0 : ℝ)..ℓ, ((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) =
          (∫ s in (0 : ℝ)..σ, ((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2)) +
          (∫ s in σ..(ℓ - σ'), ((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2)) +
          (∫ s in (ℓ - σ')..ℓ, ((R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2)):=by
        have hi : ∀ x y, 0 ≤ x → x ≤ y → y ≤ ℓ →
            IntervalIntegrable (fun s => (R' s) ^ 2+(R s) ^ 2*(deriv θ s) ^ 2) volume x y :=
          fun x y hx hxy hy => (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (hkin_int x y hx hxy hy)
        rw [integral_add_adjacent_intervals (hi 0 σ le_rfl hσ_pos.le (by linarith only [hσ_mem.2, hδ_ℓ, hℓ_pos]))
              (hi σ (ℓ - σ') hσ_pos.le (by linarith only [hσ_mem.2, hσ'_Ioc.2, hδ_ℓ, hℓ_pos]) (by linarith only [hσ'_Ioc.1])),
            integral_add_adjacent_intervals (hi 0 (ℓ - σ') le_rfl (by linarith only [hσ_mem.2, hσ'_Ioc.2, hδ_ℓ, hℓ_pos]) (by linarith only [hσ'_Ioc.1]))
              (hi (ℓ - σ') ℓ (by linarith only [hσ'_Ioc.2, hδ_ℓ, hℓ_pos]) (by linarith only [hσ'_Ioc.1]) le_rfl)]
      nlinarith only [henergy_eq, hspl, hleft, hright, sq_nonneg a, hσ_pos]
    have hε2 : ε_θ ^ 2 ≤ (1/100000 : ℝ) ^ 2:=pow_le_pow_left₀ hεθ_pos.le (min_le_left _ _) 2
    have h13 : (130000000 : ℝ) * ε_θ ^ 2 ≤ 1/4:=by linarith only [hε2]
    have ha2σ : 0 ≤ a ^ 2 * σ:=by positivity
    nlinarith only [hsp, hE1, hE2, hE3, hE4, h13, ha2σ]
  have hD_lb : 1-(1/16)*a ^ 2 * σ ≤ Dtilde:=by
    have hmid_le : ∫ u in t1..t2, ‖ψP2 u‖ ^ 2 ≤ Dtilde:=by
      dsimp only [Dtilde]; rw [integral_of_le ht1_le_t2, integral_of_le hLtot_pos.le]
      have hc : ContinuousOn (fun u => ‖ψP2 u‖ ^ 2) (Icc 0 Ltot):=by
        have h_u : IntegrableOn gP2 (uIcc 0 Ltot) volume:=by
          rw [uIcc_of_le hLtot_pos.le]
          exact IntegrableOn.congr_set_ae (hgP2_mem.integrable one_le_two) Ioc_ae_eq_Icc.symm
        have:=continuousOn_primitive_interval h_u
        rw [uIcc_of_le hLtot_pos.le] at this; exact (continuousOn_const.add this).norm.pow 2
      exact setIntegral_mono_set (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ => sq_nonneg _) (Ioc_subset_Ioc hL1_pos.le (by linarith only [ht2_le_t3, ht3_le_L])).eventuallyLE
    have hmid_eq : ∫ u in t1..t2, ‖ψP2 u‖ ^ 2 = ∫ s in σ..(ℓ - σ'), (R s) ^ 2:=by
      rw [integral_congr (g:=fun u => (R (σ + (u-t1))) ^ 2) fun u hu => by
        rw [uIcc_of_le ht1_le_t2] at hu; rw [hpiece2 u hu]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [φM, PiLp.single_apply, mul_pow]
        have hcs:=Real.cos_sq_add_sin_sq (θ (σ + (u-t1)))
        linear_combination (R (σ + (u-t1))) ^ 2*hcs]
      have hsh:=integral_comp_add_left (fun s => (R s) ^ 2) (σ - t1) (a:=t1) (b:=t2)
      simpa [show σ - t1+t1 = σ by ring, show σ - t1+t2 = ℓ - σ' by dsimp only [t2, t1, Lm]; ring,
        show ∀ u, σ - t1+u = σ + (u-t1) by intro u; ring] using hsh
    have hR2_int : ∀ x y, 0 ≤ x → x ≤ y → y ≤ ℓ → IntegrableOn (fun s => (R s) ^ 2) (Ioc x y):=fun x y hx hxy hy => by
      have hcont : ContinuousOn (fun s => (R s) ^ 2) (Ioo 0 ℓ):=fun s hs => ((hRd s hs).continuousAt.pow 2).continuousWithinAt
      have hR_ub_all : ∀ s ∈ Ioo 0 ℓ, (R s) ^ 2 ≤ 2*(max E 0 + μ₀)/lam:=fun s hs => by
        have hEs:=hE s hs; have hcos:=Real.neg_one_le_cos (θ s)
        rw [le_div_iff₀ hlam_pos]
        nlinarith only [hEs, hcos, sq_nonneg (R' s), sq_nonneg (R s*deriv θ s), le_max_left E 0, hμ₀_pos]
      have hm_all : AEStronglyMeasurable (fun s => (R s) ^ 2) (volume.restrict (Ioc 0 ℓ)):=by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact hcont.aestronglyMeasurable isOpen_Ioo.measurableSet
      refine (integrableOn_const (C:=2*(max E 0 + μ₀)/lam) (hs:=measure_Ioc_lt_top.ne)).mono'
        (hm_all.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc hx hy) le_rfl)) ?_
      filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hx hy) le_rfl)
        (by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact ae_restrict_mem isOpen_Ioo.measurableSet)] with s hs
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hR_ub_all s hs
    have hL_ub : ∫ s in (0 : ℝ)..σ, (R s) ^ 2 ≤ 4*a ^ 2 * σ ^ 3:=by
      rw [integral_of_le hσ_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have h1:=setIntegral_mono_on ((hR2_int 0 σ le_rfl hσ_pos.le (by linarith only [hσ_mem.2, hδ_ℓ, hℓ_pos])).mono_set Ioo_subset_Ioc_self)
        (integrableOn_const (C:=4*a ^ 2 * σ ^ 2) (hs:=measure_Ioo_lt_top.ne)) isOpen_Ioo.measurableSet fun s hs => by
          have hg:=(hgood s ⟨hs.1, hs.2.le.trans hσ_mem.2⟩).1.2
          have hRp:=hR_pos s ⟨hs.1, by linarith only [hs.2, hσ_mem.2, hδ_ℓ, hℓ_pos]⟩
          have hRs : R s ≤ 2*a * σ:=hg.trans (by nlinarith only [hs.2, ha_pos])
          nlinarith only [hRs, hRp]
      simp only [setIntegral_const, Real.volume_real_Ioo_of_le hσ_pos.le, sub_zero, smul_eq_mul] at h1
      linarith only [h1, show σ * (4*a ^ 2 * σ ^ 2)=4*a ^ 2 * σ ^ 3 by ring]
    have hR_ub : ∫ s in (ℓ - σ')..ℓ, (R s) ^ 2 ≤ 256*a ^ 2 * σ ^ 3:=by
      have hch:=integral_comp_sub_left (fun s => (R s) ^ 2) ℓ (a:=0) (b:=σ')
      rw [sub_zero] at hch; rw [← hch, integral_of_le hσ'_Ioc.1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      have hpre : (fun t : ℝ => ℓ - t) ⁻¹' Ioc (ℓ - σ') ℓ = Ico 0 σ':=by
        ext t; simp only [mem_preimage, mem_Ioc, mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]
      have hmp : MeasurePreserving (fun t : ℝ => ℓ - t) (volume.restrict (Ico 0 σ')) (volume.restrict (Ioc (ℓ - σ') ℓ)):=by
        rw [← hpre]; exact (Measure.measurePreserving_sub_left volume ℓ).restrict_preimage_emb (measurableEmbedding_subLeft ℓ) _
      have hint_rev : IntegrableOn (fun t => (R (ℓ - t)) ^ 2) (Ioo 0 σ') :=
        (hmp.integrable_comp_of_integrable
          (hR2_int (ℓ - σ') ℓ (by linarith only [hσ'_Ioc.2, hδ_ℓ, hℓ_pos]) (by linarith only [hσ'_Ioc.1]) le_rfl)).mono_measure (Measure.restrict_mono Ioo_subset_Ico_self le_rfl)
      have h1:=setIntegral_mono_on hint_rev
        (integrableOn_const (C:=4*a ^ 2 * σ' ^ 2) (hs:=measure_Ioo_lt_top.ne)) isOpen_Ioo.measurableSet fun t ht => by
          have hg:=(hgood t ⟨ht.1, ht.2.le.trans hσ'_Ioc.2⟩).2.1.2; dsimp only [Rrev] at hg
          have hRp:=hR_pos (ℓ - t) ⟨by linarith only [ht.2, hσ'_Ioc.2, hδ_ℓ, hℓ_pos], by linarith only [ht.1]⟩
          have hRs : R (ℓ - t) ≤ 2*a * σ':=hg.trans (by nlinarith only [ht.2, ha_pos])
          nlinarith only [hRs, hRp]
      simp only [setIntegral_const, Real.volume_real_Ioo_of_le hσ'_Ioc.1.le, sub_zero, smul_eq_mul] at h1
      have hc : σ' ^ 3 ≤ (4 * σ) ^ 3:=pow_le_pow_left₀ hσ'_Ioc.1.le hσ'_hi 3
      have h1' : ∫ t in Ioo 0 σ', (R (ℓ - t)) ^ 2 ≤ 4*a ^ 2 * σ' ^ 3:=by
        linarith only [h1, show σ'*(4*a ^ 2 * σ' ^ 2)=4*a ^ 2 * σ' ^ 3 by ring]
      nlinarith only [h1', hc, sq_nonneg a]
    have hσ_bd : 260 * σ ^ 2 ≤ 1/16:=by
      have h1 : σ ≤ 1/100:=(min_le_right _ _).trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [ha_pos]))
      nlinarith only [h1, hσ_pos]
    have hspl : ∫ s in (0 : ℝ)..ℓ, (R s) ^ 2=(∫ s in (0 : ℝ)..σ, (R s) ^ 2)+(∫ s in σ..(ℓ - σ'), (R s) ^ 2)+(∫ s in (ℓ - σ')..ℓ, (R s) ^ 2):=by
      have hi : ∀ x y, 0 ≤ x → x ≤ y → y ≤ ℓ → IntervalIntegrable (fun s => (R s) ^ 2) volume x y :=
        fun x y hx hxy hy => (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (hR2_int x y hx hxy hy)
      rw [integral_add_adjacent_intervals (hi 0 σ le_rfl hσ_pos.le (by linarith only [hσ_mem.2, hδ_ℓ, hℓ_pos]))
            (hi σ (ℓ - σ') hσ_pos.le (by linarith only [hσ_mem.2, hσ'_Ioc.2, hδ_ℓ, hℓ_pos]) (by linarith only [hσ'_Ioc.1])),
          integral_add_adjacent_intervals (hi 0 (ℓ - σ') le_rfl (by linarith only [hσ_mem.2, hσ'_Ioc.2, hδ_ℓ, hℓ_pos]) (by linarith only [hσ'_Ioc.1]))
            (hi (ℓ - σ') ℓ (by linarith only [hσ'_Ioc.2, hδ_ℓ, hℓ_pos]) (by linarith only [hσ'_Ioc.1]) le_rfl)]
    have h260 : 260*a ^ 2 * σ ^ 3 ≤ (1/16)*a ^ 2 * σ:=by
      have hm:=mul_le_mul_of_nonneg_right hσ_bd (by positivity : 0 ≤ a ^ 2 * σ)
      linarith only [hm, show 260*a ^ 2 * σ ^ 3=260 * σ ^ 2*(a ^ 2 * σ) by ring, show (1/16 : ℝ)*a ^ 2 * σ = 1/16*(a ^ 2 * σ) by ring]
    linarith only [hmid_le, hmid_eq, hL_ub, hR_ub, hspl, hmass_eq, h260]
  have hα_err : α ^ 2-1 ≤ (1/16)*a ^ 2 * σ:=by
    have h1 : |α - 1| ≤ 10000 * σ * ε_θ ^ 2:=by
      have : α - 1=(Ltot-2*π)/(2*π):=by dsimp only [α]; field_simp [h2pi.ne']
      rw [this, abs_div, abs_of_pos h2pi]
      calc |Ltot-2*π| / (2*π) ≤ (50000 * σ * ε_θ ^ 2)/6 :=
            div_le_div₀ (by positivity) hLtot_diff (by norm_num) (by linarith only [Real.pi_gt_three])
        _ ≤ 10000 * σ * ε_θ ^ 2:=by nlinarith only [hσ_pos, sq_nonneg ε_θ]
    have hεa : ε_θ ≤ a/100000:=min_le_right _ _
    have hε1 : ε_θ ≤ 1/100000:=min_le_left _ _
    have hσ1 : σ ≤ 1/100:=(min_le_right _ _).trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [ha_pos]))
    have hε1_sq : ε_θ ^ 2 ≤ (1/100000 : ℝ) ^ 2:=pow_le_pow_left₀ hεθ_pos.le hε1 2
    have hsm_err : 10000 * σ * ε_θ ^ 2 ≤ 1:=by nlinarith only [hσ_pos, hσ1, hε1_sq]
    have hα_ub : α + 1 ≤ 3:=by linarith only [(abs_le.mp h1).2, hsm_err]
    have hα_nn : 0 ≤ α + 1:=by linarith only [(abs_le.mp h1).1, hsm_err]
    have hsq : α ^ 2-1=(α - 1)*(α + 1):=by ring
    rw [hsq]
    have hprod : (α - 1)*(α + 1) ≤ (10000 * σ * ε_θ ^ 2)*3:=by
      by_cases hn : 0 ≤ α - 1
      · exact mul_le_mul (abs_le.mp h1).2 hα_ub hα_nn (by positivity)
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) hα_nn).trans (by positivity)
    have hε2 : ε_θ ^ 2 ≤ a ^ 2/10000000000:=by
      have hp:=pow_le_pow_left₀ hεθ_pos.le hεa 2
      linarith only [hp, show (a/100000 : ℝ) ^ 2=a ^ 2/10000000000 by ring]
    nlinarith only [hprod, hε2, hσ_pos]
  have hN_nn : 0 ≤ Ntilde:=intervalIntegral.integral_nonneg hLtot_pos.le fun _ _ => sq_nonneg _
  have hαN_lt : α ^ 2*Ntilde ≤ lam-(3/16)*a ^ 2 * σ:=by
    by_cases hneg : α ^ 2-1 ≤ 0
    · nlinarith only [hneg, hN_ub, hN_nn, hσ_pos, sq_nonneg a]
    · have hN_lt1 : Ntilde ≤ 1:=by nlinarith only [hN_ub, hlam_lt, hσ_pos, sq_nonneg a]
      have hpos_a : 0 ≤ α ^ 2-1:=by linarith only [hneg]
      nlinarith only [hN_ub, hα_err, hN_lt1, hN_nn, hpos_a]
  have h1 : lam*(1-(1/16)*a ^ 2 * σ) ≤ lam*Dtilde:=mul_le_mul_of_nonneg_left hD_lb hlam_pos.le
  have ha2σ_pos : 0 < a ^ 2 * σ:=mul_pos (sq_pos_of_pos ha_pos) hσ_pos
  have h2 : (1/16)*lam*(a ^ 2 * σ) < (3/16)*(a ^ 2 * σ):=by nlinarith only [hlam_lt, ha2σ_pos]
  linarith only [h1, hRQ_ineq, hαN_lt, h2, show lam*(1-(1/16)*a ^ 2 * σ)=lam-(1/16)*lam*(a ^ 2 * σ) by ring, show (3/16)*a ^ 2 * σ = (3/16)*(a ^ 2 * σ) by ring]
end DShapeGlue
end OvalsProof
set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_aist_ovals_problem_benguria_loss_R2.H4:=by
  intro m hm V p2 mu ev en sg adm fc q h ψ' e₁ e₂₀ μ₀ ℓ hadm_r hpos hlt hmin_r he₁ he₂₀ h12₀ hμ₀_pos hℓ_gt hℓ_le hIoo hψB_0 hzeroB hmean_r
  have h2pi : (0 : ℝ) < 2*π:=Real.two_pi_pos
  have hℓ_pos : 0 < ℓ:=lt_trans Real.pi_pos hℓ_gt
  have hsg_eq : ∀ v : V, OvalsProof.H1Per.signVec v=sg v:=fun v => by
    by_cases hv : v=0
    · subst hv; simp [OvalsProof.H1Per.signVec, sg]
    · exact OvalsProof.H1Per.signVec_of_ne_zero hv
  have hfc_eq : ∀ ν v : V, OvalsProof.forceTerm ν v=fc ν v:=fun ν v => by
    simp [OvalsProof.forceTerm, fc, hsg_eq]
  obtain ⟨h_per, h_mem, h_mean, hm1, u, hum, hubd, husgn, huint⟩:=hadm_r
  let ψB : OvalsProof.H1Per m:={ ψ₀:=q, g:=h, hg_per:=h_per, hg_mem:=h_mem, hmean:=h_mean }
  have hψB_adm : ψB.Admissible:=⟨hm1, u, hum, hubd, husgn.mono fun s hs hne => by
    have h1:=hs hne; rw [← hsg_eq] at h1; exact h1, huint⟩
  have hψB_min : ∀ ψ : OvalsProof.H1Per m, ψ.Admissible → ψB.energy ≤ ψ.energy:=fun ψ ⟨m1, u', hum', hubd', husgn', huint'⟩ =>
    hmin_r ψ.ψ₀ ψ.g ⟨ψ.hg_per, ψ.hg_mem, ψ.hmean, m1, u', hum', hubd', husgn'.mono fun s hs hne => by
      have h1:=hs hne; rw [hsg_eq] at h1; exact h1, huint'⟩
  have hzeroB' : ∀ s ∈ Icc ℓ (2*π), ψB.eval s=0:=fun s hs => by
    dsimp only [ev, p2] at hzeroB; exact hzeroB s hs
  have hψB_0' : ψB.eval 0=0:=by dsimp only [ev] at hψB_0; exact hψB_0
  have hnzB : ∀ s ∈ Ioo 0 ℓ, ψB.eval s ≠ 0:=fun s hs => (hIoo s hs).1
  have hd1 : ∀ s ∈ Ioo 0 ℓ, HasDerivAt ψB.eval (ψ' s) s:=fun s hs => (hIoo s hs).2.1
  have hd2 : ∀ s ∈ Ioo 0 ℓ, HasDerivAt ψ' (-(ψB.energy • ψB.eval s)-OvalsProof.forceTerm (μ₀ • e₁) (ψB.eval s)) s :=
    fun s hs => by have h:=(hIoo s hs).2.2.1; dsimp only [en, ev, p2] at h; rw [← hfc_eq] at h; exact h
  have hplan : ∀ s ∈ Ioo 0 ℓ, ψB.eval s=inner ℝ e₁ (ψB.eval s) • e₁+inner ℝ e₂₀ (ψB.eval s) • e₂₀ :=
    fun s hs => (hIoo s hs).2.2.2.1
  have hplan' : ∀ s ∈ Ioo 0 ℓ, ψ' s=inner ℝ e₁ (ψ' s) • e₁+inner ℝ e₂₀ (ψ' s) • e₂₀ :=
    fun s hs => (hIoo s hs).2.2.2.2
  have hmean_B : ∫ s in (0 : ℝ)..ℓ, OvalsProof.H1Per.signVec (ψB.eval s)=(-(2*π - ℓ)) • e₁:=by
    dsimp only [ev, p2] at hmean_r; simpa only [OvalsProof.H1Per.eval, ψB, hsg_eq] using hmean_r
  have hψB_e : ψB.energy = ψB.energy:=rfl
  have hμ_eq : μ₀ • e₁ = μ₀ • e₁:=rfl
  have hmass_B : ∫ s in (0 : ℝ)..ℓ, ‖ψB.eval s‖ ^ 2=1:=by
    have hm1:=hψB_adm.1; dsimp only [OvalsProof.H1Per.mass] at hm1
    have hcont_sq : Continuous (fun x => ‖ψB.eval x‖ ^ 2):=by
      exact (continuous_pow 2).comp ψB.eval_continuous.norm
    have hadj:=integral_add_adjacent_intervals
      (hcont_sq.intervalIntegrable (μ:=volume) 0 ℓ)
      (hcont_sq.intervalIntegrable (μ:=volume) ℓ (2*π))
    have htail : ∫ s in ℓ..2*π, ‖ψB.eval s‖ ^ 2=0:=by
      rw [integral_congr (g:=fun _ => (0 : ℝ)) fun s hs => by
        rw [Set.uIcc_of_le hℓ_le] at hs; simp [ψB, hzeroB' s hs],
        intervalIntegral.integral_zero]
    linarith only [hm1, hadj, htail]
  have henergy_B : ∫ s in (0 : ℝ)..ℓ, ‖ψ' s‖ ^ 2 = ψB.energy:=by
    have htail_0 : ∫ s in ℓ..2*π, ‖ψB.g s‖ ^ 2=0:=by
      let g0 : ℝ → EuclideanSpace ℝ (Fin m):=fun s => if s ∈ Ioo 0 ℓ then ψB.g s else 0
      let g1 : ℝ → EuclideanSpace ℝ (Fin m):=OvalsProof.perWrap g0
      have hg0_mem : MemLp g0 2 (volume.restrict (Ioc (0 : ℝ) (2*π))):=by
        have heq : g0=Set.indicator (Ioo 0 ℓ) ψB.g:=by
          classical
          ext s; dsimp only [g0]; by_cases hs : s ∈ Ioo 0 ℓ
          · rw [if_pos hs, Set.indicator_of_mem hs]
          · rw [if_neg hs, Set.indicator_of_notMem hs]
        rw [heq]; exact ψB.hg_mem.indicator isOpen_Ioo.measurableSet
      have hprim_eq : ∀ s ∈ Icc (0 : ℝ) (2*π), ∫ t in (0 : ℝ)..s, g1 t = ψB.eval s:=fun s hs => by
        rw [integral_of_le hs.1,
          MeasureTheory.integral_congr_ae (ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hs.2) le_rfl) (OvalsProof.perWrap_ae_eq g0)),
          ← integral_of_le hs.1]
        by_cases hle : s ≤ ℓ
        · rw [integral_of_le hs.1, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ t in Ioo 0 s, g0 t = ∫ t in Ioo 0 s, ψB.g t :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
              dsimp only [g0]; rw [if_pos ⟨ht.1, ht.2.trans_le hle⟩]
          rw [this, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
            ← integral_of_le hs.1, ← ψB.eval_sub 0 s, hψB_0', sub_zero]
        · push_neg at hle
          have hi : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 2*π → IntervalIntegrable g0 volume u v :=
            fun u v hu huv hv => (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
              (IntegrableOn.mono_set (hg0_mem.integrable one_le_two) (Set.Ioc_subset_Ioc hu hv))
          rw [← integral_add_adjacent_intervals (hi 0 ℓ le_rfl hℓ_pos.le hℓ_le) (hi ℓ s hℓ_pos.le hle.le hs.2)]
          have hL : ∫ t in (0 : ℝ)..ℓ, g0 t=0:=by
            rw [integral_of_le hℓ_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            have : ∫ t in Ioo 0 ℓ, g0 t = ∫ t in Ioo 0 ℓ, ψB.g t :=
              setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by dsimp only [g0]; rw [if_pos ht]
            rw [this, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
              ← integral_of_le hℓ_pos.le, ← ψB.eval_sub 0 ℓ, hψB_0', hzeroB' ℓ ⟨le_rfl, hℓ_le⟩, sub_self]
          have hR : ∫ t in ℓ..s, g0 t=0:=by
            rw [integral_of_le hle.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            have : ∫ t in Ioo ℓ s, g0 t = ∫ _ in Ioo ℓ s, (0 : EuclideanSpace ℝ (Fin m)) :=
              setIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => by
                dsimp only [g0]; rw [if_neg (fun h => not_lt_of_ge ht.1.le h.2)]
            rw [this, MeasureTheory.integral_zero]
          rw [hL, hR, add_zero, hzeroB' s ⟨hle.le, hs.2⟩]
      let ψ0 : OvalsProof.H1Per m :=
        { ψ₀:=0, g:=g1, hg_per:=OvalsProof.perWrap_periodic g0
          hg_mem:=hg0_mem.ae_eq (OvalsProof.perWrap_ae_eq g0).symm
          hmean:=by
            have:=hprim_eq (2*π) ⟨h2pi.le, le_rfl⟩
            rw [hzeroB' (2*π) ⟨hℓ_le, le_rfl⟩] at this; exact this }
      have hψ0_adm : ψ0.Admissible:=by
        obtain ⟨hm, u, hum, hubd, husgn, huint⟩:=hψB_adm
        refine ⟨by
          rw [← hm]; dsimp only [OvalsProof.H1Per.mass]
          exact integral_congr fun s hs => by
            rw [Set.uIcc_of_le h2pi.le] at hs; change ‖0 + ∫ t in (0 : ℝ)..s, g1 t‖ ^ 2=_
            rw [zero_add, hprim_eq s hs],
          u, hum, hubd, ?_, huint⟩
        filter_upwards [husgn, ae_restrict_mem measurableSet_Ioc] with s hs hsm hne
        have hev : ψ0.eval s = ψB.eval s:=by
          change 0 + ∫ t in (0 : ℝ)..s, g1 t=_; rw [zero_add, hprim_eq s (Set.Ioc_subset_Icc_self hsm)]
        rw [hev] at hne ⊢; exact hs hne
      have hmin0:=hψB_min ψ0 hψ0_adm
      have he0 : ψ0.energy = ∫ s in (0 : ℝ)..ℓ, ‖ψB.g s‖ ^ 2:=by
        dsimp only [OvalsProof.H1Per.energy]
        rw [integral_of_le h2pi.le,
          MeasureTheory.integral_congr_ae ((OvalsProof.perWrap_ae_eq g0).mono fun s hs => by
            change ‖OvalsProof.perWrap g0 s‖ ^ 2=_; rw [hs]),
          ← integral_of_le h2pi.le]
        have hi : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 2*π → IntervalIntegrable (fun s => ‖g0 s‖ ^ 2) volume u v :=
          fun u v hu huv hv => (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
            ((hg0_mem.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc hu hv) le_rfl)).integrable_norm_pow two_ne_zero)
        rw [← integral_add_adjacent_intervals (hi 0 ℓ le_rfl hℓ_pos.le hℓ_le) (hi ℓ (2*π) hℓ_pos.le hℓ_le le_rfl)]
        have hL : ∫ s in (0 : ℝ)..ℓ, ‖g0 s‖ ^ 2 = ∫ s in (0 : ℝ)..ℓ, ‖ψB.g s‖ ^ 2:=by
          rw [integral_of_le hℓ_pos.le, integral_of_le hℓ_pos.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by dsimp only [g0]; rw [if_pos hs]
        have hR : ∫ s in ℓ..2*π, ‖g0 s‖ ^ 2=0:=by
          rw [integral_of_le hℓ_le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          have : ∫ s in Ioo ℓ (2*π), ‖g0 s‖ ^ 2 = ∫ _ in Ioo ℓ (2*π), (0 : ℝ) :=
            setIntegral_congr_fun isOpen_Ioo.measurableSet fun s hs => by
              dsimp only [g0]; rw [if_neg (fun h => not_lt_of_ge hs.1.le h.2), norm_zero, zero_pow two_ne_zero]
          rw [this, MeasureTheory.integral_zero]
        rw [hL, hR, add_zero]
      have hsp:=integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ_pos.le).mpr
          ((ψB.hg_mem.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hℓ_le) le_rfl)).integrable_norm_pow two_ne_zero))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ_le).mpr
          ((ψB.hg_mem.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_left hℓ_pos.le) le_rfl)).integrable_norm_pow two_ne_zero))
      have hnn : 0 ≤ ∫ s in ℓ..2*π, ‖ψB.g s‖ ^ 2:=intervalIntegral.integral_nonneg hℓ_le fun _ _ => sq_nonneg _
      dsimp only [OvalsProof.H1Per.energy] at hmin0 he0
      linarith only [hmin0, he0, hsp, hnn]
    have hg_eq : ∫ s in (0 : ℝ)..ℓ, ‖ψ' s‖ ^ 2 = ∫ s in (0 : ℝ)..ℓ, ‖ψB.g s‖ ^ 2:=by
      have hg_ae_eq : ∀ᵐ s ∂(volume.restrict (Ioo 0 ℓ)), ψ' s = ψB.g s:=by
        have hleb:=(ψB.hg_int_any 0 ℓ).ae_hasDerivAt_integral
        rw [ae_restrict_iff' isOpen_Ioo.measurableSet]
        filter_upwards [hleb] with s hs hsm
        have h_eval : HasDerivAt (fun t => ∫ x in (0 : ℝ)..t, ψB.g x) (ψ' s) s:=by
          have heq : (fun t => ∫ x in (0 : ℝ)..t, ψB.g x)=fun t => ψB.eval t - ψB.ψ₀ :=
            funext fun t => by dsimp only [OvalsProof.H1Per.eval]; abel
          rw [heq]; exact (hd1 s hsm).sub_const ψB.ψ₀
        exact h_eval.unique (hs (Set.uIcc_of_le hℓ_pos.le ▸ Set.Ioo_subset_Icc_self hsm) 0
          (Set.uIcc_of_le hℓ_pos.le ▸ ⟨le_rfl, hℓ_pos.le⟩))
      rw [integral_of_le hℓ_pos.le, integral_of_le hℓ_pos.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact MeasureTheory.integral_congr_ae (hg_ae_eq.mono fun s hs => by dsimp only; rw [hs])
    exact hg_eq.trans (by
      have hsp:=integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ_pos.le).mpr
          ((ψB.hg_mem.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hℓ_le) le_rfl)).integrable_norm_pow two_ne_zero))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hℓ_le).mpr
          ((ψB.hg_mem.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_left hℓ_pos.le) le_rfl)).integrable_norm_pow two_ne_zero))
      dsimp only [OvalsProof.H1Per.energy]
      linarith only [hsp, htail_0])
  obtain ⟨e₂, R, R', θ, E', he₂, h12, hR_pos, hR_lim0, hR_limℓ, hRd, hR'd, hθd, hθ'_pos,
    hθ_lim0, hθ_limℓ, hθ_cont, hJ_d, hE', hcos_int, hsin_int, hmass_eq, henergy_eq⟩ :=
    OvalsProof.convex_polar_caseB hm hℓ_gt hℓ_le hψB_adm (hψB_e ▸ hlt) (hψB_e ▸ hpos) hψB_min
      hd1 hd2 hnzB hzeroB' hψB_0' he₁ he₂₀ h12₀ hμ₀_pos hμ_eq hplan hplan' hmean_B hmass_B henergy_B
  exact OvalsProof.dshape_impossible hm hℓ_gt hℓ_le (hψB_e ▸ hpos) (hψB_e ▸ hlt) hμ₀_pos rfl hψB_min
    e₁ e₂ he₁ he₂ h12 hR_pos hR_lim0 hR_limℓ hRd hR'd hθd hθ'_pos hθ_lim0 hθ_limℓ hθ_cont
    hJ_d hE' hcos_int hsin_int hmass_eq henergy_eq
