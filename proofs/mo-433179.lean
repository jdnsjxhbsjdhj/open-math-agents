import OMAStatements.S_mo_433179

section
open OMA.S_mo_433179 Filter Topology

lemma punct (z : ℂ) : ∀ᶠ s in 𝓝[≠] z, riemannZeta s ≠ 0 :=
  disjoint_principal_right.1
    (isClosed_and_discrete_iff.1 ⟨isClosed_riemannZetaZeros, isDiscrete_riemannZetaZeros⟩ z)

lemma dpt : Differentiable ℝ point := by unfold point; fun_prop

lemma inj : Function.Injective point := fun a b h => by
  simpa [point] using congrArg Complex.im h

lemma hv {f : ℝ → ℂ} (hc : Continuous f) (hi : Function.Injective f) :
    Tendsto f (𝓝[>] 0) (𝓝[≠] (f 0)) :=
  hc.continuousWithinAt.tendsto_nhdsWithin fun d (hd : 0 < d) (h : f d = f 0) => hd.ne' (hi h)

lemma hor (z : ℂ) : Tendsto (fun d : ℝ => z + d) (𝓝[>] 0) (𝓝[≠] z) := by
  simpa using hv (f := fun d : ℝ => z + d) (by fun_prop) fun a b h => by simpa using h

lemma vert : Tendsto point (𝓝[>] 0) (𝓝[≠] (point 0)) := hv dpt.continuous inj

lemma prodPhase {x y : ℂ} {a b : ℝ} (ha : polarAt x a) (hb : polarAt y b) :
    polarAt (x * y) (a + b) := by
  unfold polarAt at *
  rw [norm_mul, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add,
    mul_mul_mul_comm, ha, hb]

lemma phaseAux {f : ℝ → ℂ} (hf : DifferentiableAt ℝ f 0) (hn : f 0 ≠ 0)
    {u : ℝ} (hu : polarAt (f 0) u) :
    ∃ a : ℝ → ℝ, DifferentiableAt ℝ a 0 ∧ a 0 = u ∧ ∀ t, polarAt (f t) (a t) := by
  have hr : f 0 / f 0 = 1 := div_self hn
  have hl := (Complex.differentiableAt_log (z := f 0 / f 0) (by simp [hr])).restrictScalars ℝ
  refine ⟨fun t => (Complex.log (f t / f 0)).im + u,
    (Complex.imCLM.differentiableAt.comp 0
      (hl.comp (f := fun t => f t / f 0) 0 (hf.div_const _))).add_const u,
    by simp [hr], fun t => ?_⟩
  have h := prodPhase (Complex.norm_mul_exp_arg_mul_I (f t / f 0)) hu
  rwa [div_mul_cancel₀ _ hn, ← Complex.log_im] at h

lemma scalePhase {z : ℂ} {a d : ℝ} (hd : 0 < d) (n : ℕ) (h : polarAt z a) :
    polarAt ((d : ℂ) ^ n * z) a := by
  unfold polarAt at *
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg hd.le, Complex.ofReal_mul,
    Complex.ofReal_pow, mul_assoc, h]

lemma G {p : ℝ → ℂ} {c : ℂ} (hp : DifferentiableAt ℝ p 0) (hc : c ≠ 0) (h1 : p 0 ≠ 1)
    (hpc : ∀ s, p s - p 0 = s * c) :
    ∃ a : ℝ → ℝ, DifferentiableAt ℝ a 0 ∧ ∀ᶠ s in 𝓝[>] 0, polarAt (riemannZeta (p s)) (a s) := by
  obtain ⟨n,h,ha,hn,he⟩ :=
    (analyticOn_riemannZeta (p 0) h1).exists_eventuallyEq_pow_smul_nonzero_iff.2 fun h =>
      ((punct _).and (h.filter_mono nhdsWithin_le_nhds)).exists.elim fun _ h => h.1 h.2
  obtain ⟨a,da,-,pa⟩ := phaseAux (((ha.differentiableAt.restrictScalars ℝ).comp 0 hp).const_mul
    (c ^ n)) (mul_ne_zero (pow_ne_zero _ hc) hn) (Complex.norm_mul_exp_arg_mul_I _)
  refine ⟨a, da, ?_⟩
  filter_upwards [(hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually he,
    self_mem_nhdsWithin] with s es hs
  rw [es, smul_eq_mul, hpc, mul_pow, mul_assoc]
  exact scalePhase hs n (pa s)

lemma lim (t : ℝ) : ∃ u, zetaLimit t u := by
  obtain ⟨a, da, pa⟩ := G (p := fun d : ℝ => point t + d) (by fun_prop) one_ne_zero
    (by norm_num [point, Complex.ext_iff]) fun s => by simp
  exact ⟨a 0, a, pa, da.continuousAt.continuousWithinAt⟩

lemma near : ∃ a : ℝ → ℝ, DifferentiableAt ℝ a 0 ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), polarAt (riemannZeta (point t)) (a t) :=
  G (dpt 0) Complex.I_ne_zero (by norm_num [point, Complex.ext_iff]) fun s => by simp [point]

lemma mkBranch : ∃ a, branch a ∧ DifferentiableAt ℝ a 0 := by
  classical
  obtain ⟨a, da, pa⟩ := near
  refine ⟨fun t => if 0 < t → zetaLimit t (a t) then a t else (lim t).choose,
    fun t ht => ?_, da.congr_of_eventuallyEq ?_⟩
  · dsimp only
    split_ifs with h
    exacts [h ht, (lim t).choose_spec]
  · filter_upwards [eventually_nhdsWithin_iff.1 (pa.and (vert.eventually (punct _)))] with t h
    refine if_pos fun ht => ?_
    obtain ⟨v,dv,hv,pv⟩ := phaseAux (((differentiableAt_riemannZeta
      (by norm_num [point, Complex.ext_iff])).restrictScalars ℝ).comp
        (f := fun d : ℝ => point t + d) 0 (by fun_prop)) (by simpa using (h ht).2) (u := a t)
      (by simpa using (h ht).1)
    exact ⟨v, .of_forall pv, hv ▸ dv.continuousAt.continuousWithinAt⟩

lemma complete (t : ℝ) : ∀ᶠ d : ℝ in 𝓝[>] 0, completedRiemannZeta (point t + d) ≠ 0 := by
  filter_upwards [(hor (point t)).eventually (punct _), self_mem_nhdsWithin] with d hd h e
  exact hd (by rw [riemannZeta_def_of_ne_zero (Complex.ne_zero_of_re_pos (by
    norm_num [point]; linarith [show 0 < d from h])), e, zero_div])

lemma noPair (t : ℝ) : ¬ Tendsto (fun d : ℝ => pairB (point t + d)) (𝓝[>] 0) (𝓝 0) :=
  fun h => by simpa [pairB, completedRiemannZeta_one_sub, ← two_mul, Complex.norm_exp] using h.norm

lemma fin (x y : ℝ) : (lineZeros x y).Finite :=
  (((isCompact_Icc (a := x) (b := y)).image dpt.continuous).inter_riemannZetaZeros_finite.preimage
    inj.injOn).subset fun t ht => ⟨⟨t, ⟨ht.1.le, ht.2.1⟩, rfl⟩, ht.2.2⟩

lemma countAdd {x z y : ℝ} (hx : x ≤ z) (hy : z ≤ y) :
    (zeroCount x y : ℝ) = zeroCount x z + (zeroCount z y : ℝ) := by
  have he : lineZeros x y = lineZeros x z ∪ lineZeros z y := by
    ext t
    simp only [lineZeros, Set.mem_ofPred_eq, Set.mem_union]
    grind
  unfold zeroCount
  rw [he, finsum_mem_union (Set.disjoint_left.2 fun _ h k => k.1.not_ge h.2.1) (fin _ _) (fin _ _),
    Nat.cast_add]

lemma steps {D : Set ℝ} {F : ℝ → ℝ} (h : localSteps D F) (n : ℕ) :
    ∀ x ∈ D, ∀ y ∈ D, x < y → (lineZeros x y).ncard ≤ n → F y - F x = zeroCount x y := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a ha b hb hab hn
    refine (em _).elim (fun q => ?_) (h a ha b hb hab)
    obtain ⟨z,hz,az,zb,⟨u,hu⟩,⟨v,hv⟩⟩ := q
    have l : lineZeros a z ⊂ lineZeros a b :=
      ⟨fun _ h => ⟨h.1,h.2.1.trans zb.le,h.2.2⟩,
        fun e => hv.1.not_ge (e (show v ∈ lineZeros a b from ⟨az.trans hv.1,hv.2⟩)).2.1⟩
    have r : lineZeros z b ⊂ lineZeros a b :=
      ⟨fun _ h => ⟨az.trans h.1,h.2⟩,
        fun e => (e (show u ∈ lineZeros a b from ⟨hu.1,hu.2.1.trans zb.le,hu.2.2⟩)).1.not_ge hu.2.1⟩
    linarith [countAdd az.le zb.le,
      ih _ ((Set.ncard_lt_ncard l (fin _ _)).trans_le hn) a ha z hz az le_rfl,
      ih _ ((Set.ncard_lt_ncard r (fin _ _)).trans_le hn) z hz b hb zb le_rfl]

lemma equivSteps (D : Set ℝ) (hd : D ⊆ Set.Ioi 0) (F : ℝ → ℝ) :
    (∃ C : ℝ, ∀ t ∈ D, F t = (zeroCount 0 t : ℝ) + C) ↔ localSteps D F := by
  refine ⟨fun ⟨C,h⟩ x hx y hy xy _ => by
    linarith [h x hx, h y hy, countAdd (le_of_lt (hd hx)) xy.le], fun h => ?_⟩
  rcases D.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · exact ⟨0, by simp⟩
  refine ⟨F x - zeroCount 0 x, fun y hy => ?_⟩
  rcases lt_trichotomy x y with xy | rfl | xy
  · linarith [countAdd (le_of_lt (hd hx)) xy.le, steps h _ _ hx _ hy xy le_rfl]
  · ring
  · linarith [countAdd (le_of_lt (hd hy)) xy.le, steps h _ _ hy _ hx xy le_rfl]

lemma cont {a : ℝ → ℝ} (ha : ContinuousAt a 0) : ContinuousAt (lhs a) 0 := by
  let f := fun t : ℝ => t / (2 * Real.pi * Real.exp 1)
  have hf : Continuous f := by unfold f; fun_prop
  have he : lhs a = fun t => Real.exp 1 * (f t * Real.log (f t)) + a t / Real.pi := by
    funext t
    unfold lhs f
    field_simp
  rw [he]
  exact ((Real.continuous_mul_log.comp hf).continuousAt.const_mul _).add (ha.div_const _)

lemma down {a : ℝ → ℝ} (ha : DifferentiableAt ℝ a 0) {D : Set ℝ}
    (hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ D) : ¬ MonotoneOn (lhs a) D := fun hm => by
  obtain ⟨t,⟨htD,hts,htl⟩,ht⟩ := ((hd.and
    ((((hasDerivAt_iff_tendsto_slope.1 ha.hasDerivAt).mono_left
      (nhdsGT_le_nhdsNE 0)).eventually_lt_const (lt_add_one _)).and
        (Real.tendsto_log_nhdsGT_zero.eventually_lt_atBot
          (-2 * (deriv a 0 + 1) + Real.log (2 * Real.pi * Real.exp 1))))).and
          (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t)).exists
  have hl : lhs a 0 ≤ lhs a t :=
    le_of_tendsto ((cont ha.continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
      ((hd.and (Ioo_mem_nhdsGT ht)).mono fun s h => hm h.1 htD h.2.2.le)
  rw [slope_def_field, sub_zero, div_lt_iff₀ ht] at hts
  simp only [lhs, zero_div, zero_mul, zero_add] at hl
  field_simp at hl
  rw [mul_comm Real.pi (2 : ℝ), Real.log_div ht.ne' (by positivity)] at hl
  nlinarith [mul_lt_mul_of_pos_left htl ht]

lemma remNon {g : ℝ → ℝ} (hg : siegelPhase g) :
    ¬ ∀ᶠ t in atTop, remainder g t = 0 := fun he => by
  have ha : AnalyticOnNhd ℝ (remainder g) (Set.Ioi 0) := fun x (hx : 0 < x) => by
    unfold remainder lhs
    exact (((hg.1 x trivial).div_const).sub ((analyticAt_id.div_const.mul
      (analyticAt_id.div_const.log (div_pos hx (by positivity)))).add analyticAt_const)).add
        analyticAt_const
  obtain ⟨b,hb⟩ := eventually_atTop.1 he
  obtain ⟨t, ht, h1⟩ := ((((hg.1 0 trivial).continuousAt.div_const _).sub
    (cont continuousAt_const)).add continuousAt_const : ContinuousAt (remainder g) 0).eventually_ne
      (y := 0) (by norm_num [remainder, lhs, hg.2.1]) |>.exists_gt
  exact h1 (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi
    (show (0 : ℝ) < |b| + 1 by positivity) (by
      filter_upwards [lt_mem_nhds ((le_abs_self b).trans_lt (lt_add_one _))] with t ht
        using hb t ht.le) ht)

lemma corr (g a : ℝ → ℝ) (t : ℝ) :
    lhs a t + remainder g t = exactIndex g a t - 11/8 := by
  unfold remainder lhs exactIndex
  ring

lemma label {g : ℝ → ℝ} (a : ℝ → ℝ) (t n : ℝ) :
    g t + a t = (n - 3/2) * Real.pi ↔ lhs a t + remainder g t = n - 11/8 := by
  rw [corr, ← div_eq_iff Real.pi_ne_zero, sub_left_inj, eq_sub_iff_add_eq, exactIndex]

lemma monot {g a : ℝ → ℝ} {D : Set ℝ} (h : localSteps D (exactIndex g a)) :
    MonotoneOn (corrected g a) D ∧
    (MonotoneOn (lhs a) D ↔ ∀ x ∈ D, ∀ y ∈ D, x < y →
      remainder g y - remainder g x ≤ (zeroCount x y : ℝ)) :=
  ⟨monotoneOn_iff_forall_lt.2 fun x hx y hy xy => by
    show _ + _ ≤ _ + _
    linarith [corr g a x, corr g a y, steps h _ _ hx _ hy xy le_rfl],
   fun hm x hx y hy xy => by
    linarith [hm hx hy xy.le, corr g a x, corr g a y, steps h _ _ hx _ hy xy le_rfl],
   fun hm => monotoneOn_iff_forall_lt.2 fun x hx y hy xy => by
    linarith [hm x hx y hy xy, corr g a x, corr g a y, steps h _ _ hx _ hy xy le_rfl]⟩

lemma allConclusions {g a : ℝ → ℝ} (ha : branch a) : conclusions g a := by
  refine ⟨fun t ht => ?_, fun t _ n hn => ?_, ?_, fun _ h => monot h, fun da hs =>
    ⟨down da (Eventually.and self_mem_nhdsWithin (vert.eventually (punct _))), (monot hs).1⟩, ?_⟩
  · obtain ⟨v,pv,hv⟩ := ha t ht.1
    exact ⟨v, pv, hv, fun n => by
      unfold phaseLabel
      exact ⟨fun e => e ▸ hv.const_add (g t), tendsto_nhds_unique (hv.const_add (g t))⟩⟩
  · have := (label _ _ _).1 hn
    exact ⟨by linarith, by constructor <;> intro <;> linarith⟩
  · intro C hC
    filter_upwards [hC, eventually_gt_atTop 1, eventually_gt_atTop (96*C)] with t h ht hc _ n hn
    have tp : 0 < t := by linarith
    have small : C / (Real.pi * t ^ 3) < 1 / (96 * Real.pi * t) := by
      have H : 96 * C < t ^ 2 := by nlinarith
      field_simp
      linarith
    have b : |lhs a t - ((n : ℝ) - 11/8) + 1 / (48 * Real.pi * t)| ≤ C / (Real.pi * t ^ 3) := by
      rw [show lhs a t - ((n : ℝ) - 11/8) + 1 / (48 * Real.pi * t) =
          -(g t - (t / 2 * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 8)
            - 1 / (48 * t)) / Real.pi by
          rw [← (label _ _ _).1 hn]; unfold remainder lhs; field_simp; ring,
        abs_div, abs_neg, abs_of_pos Real.pi_pos, mul_comm Real.pi, ← div_div C]
      exact div_le_div_of_nonneg_right h Real.pi_pos.le
    have half : 1 / (48 * Real.pi * t) = 2 * (1 / (96 * Real.pi * t)) := by ring
    have lt := lt_of_le_of_lt (abs_le.mp b).2 small
    have p : 0 < 1 / (96 * Real.pi * t) := by positivity
    exact ⟨b, by linarith, by linarith⟩
  · rintro n₀ ints mono ⟨x,hx,hl⟩ unb split n hn
    have key : ∀ k : ℕ, ∀ x ∈ heights, ∀ y ∈ heights, ∀ l r : ℤ, corrected g a x = l - 11/8 →
        corrected g a y = r - 11/8 → l ≤ n → n ≤ r → r - l ≤ k →
          ∃ t ∈ heights, corrected g a t = n - 11/8 := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro x hx y hy l r hl hr hln hnr hkr
        rcases hln.eq_or_lt with e | e
        · exact ⟨x,hx,by rwa [← e]⟩
        rcases hnr.eq_or_lt with f | f
        · exact ⟨y,hy,by rwa [f]⟩
        have hr' : (l : ℝ) + 1 < (r : ℝ) := by exact_mod_cast (show l + 1 < r by omega)
        obtain ⟨z,hz,xz,zy⟩ := split x hx y hy ((mono.lt_iff_lt hx hy).1 (by linarith))
          (by linarith)
        obtain ⟨m,hm⟩ := ints z hz
        replace hm : corrected g a z = m - 11/8 := (label _ _ _).1 hm
        have lm : l < m := by exact_mod_cast (show (l : ℝ) < m by linarith [mono hx hz xz])
        have mr : m < r := by exact_mod_cast (show (m : ℝ) < r by linarith [mono hz hy zy])
        rcases le_total n m with h | h
        · exact ih (k-1) (by omega) x hx z hz l m hl hm e.le h (by omega)
        · exact ih (k-1) (by omega) z hz y hy m r hm hr h f.le (by omega)
    obtain ⟨y,hy,he⟩ := unb n
    obtain ⟨r,hr⟩ := ints y hy
    obtain ⟨t,ht,et⟩ := key (r-n₀).toNat x hx y hy n₀ r ((label _ _ _).1 hl) ((label _ _ _).1 hr) hn
      (by exact_mod_cast (show (n : ℝ) ≤ r by linarith [corr g a y, (label _ _ _).1 hr]))
      (by omega)
    exact ⟨t, ⟨ht,et⟩, fun s hs => mono.injOn hs.1 ht (hs.2.trans et.symm)⟩

theorem OMA.solution : type_of% @OMA.S_mo_433179.main := by
  refine ⟨mkBranch, fun _ _ _ ha => allConclusions ha, complete, noPair, lim, near,
    fun _ ha => down ha self_mem_nhdsWithin, ⟨(Real.exp · + 1), Real.exp_strictMono.add_const _,
      tendsto_atTop_add_const_right _ 1 Real.tendsto_exp_atTop, fun _ => by simp⟩,
    fun g hg => ⟨remNon hg, label, fun h D a N hn => ?_, ?_⟩, equivSteps⟩
  · exact EventuallyEq.trans_isBigO (eventually_inf_principal.2 (.of_forall fun t ht => by
      linarith [corr g a t, hn t ht])) (h.neg_left.mono inf_le_left)
  · rintro h a hs ⟨b,hb,eb⟩
    obtain ⟨C,hC⟩ := (equivSteps betweenZeros (fun _ ht => ht.1) _).2 hs
    exact EventuallyEq.trans_isBigO (eventually_inf_principal.2 (.of_forall fun t ht => by
      linarith [corr g a t, hC t ht, hC b hb])) (h.mono inf_le_left)

end
