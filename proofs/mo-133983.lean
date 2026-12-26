import OMAStatements.S_mo_133983

section
open Set Filter Topology Real OMA.S_mo_133983.Parabolic

private theorem leftMax {f : ℝ → ℝ} {t l : ℝ} (ht : 0 < t)
    (h : HasDerivAt f l t) (hm : ∀ s ∈ Icc 0 t, f s ≤ f t) : 0 ≤ l := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (hasDerivAt_iff_tendsto_slope_left_right.mp h).1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)]
    with s (hs : s < t) (hs' : 0 < s)
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm s ⟨hs'.le,hs.le⟩)) (sub_nonpos.mpr hs.le)

private theorem rightMax {f : ℝ → ℝ} {t l : ℝ}
    (h : HasDerivAt f l t) (hm : ∀ s, t ≤ s → f s ≤ f t) : l ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp h).2
  filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm s hs.le)) (sub_nonneg.mpr hs.le)

private theorem second {f : ℝ → ℝ} {x r : ℝ} (hm : IsLocalMax f x)
    (hc : ContinuousAt f x) (h : HasDerivAt (deriv f) r x) : r ≤ 0 := by
  by_contra! hr
  have he : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hm, isLocalMin_of_deriv_deriv_pos (h.deriv.symm ▸ hr : deriv (deriv f) x > 0)
      hm.deriv_eq_zero hc] with y hy hz using le_antisymm hy hz
  have hz := he.deriv.deriv_eq
  simp [h.deriv] at hz
  linarith

private theorem strictSign {k C E p r w q : ℝ}
    (hc : 0 < C) (hk : 2*C < |k|) (he : 0 < E)
    (hq : E * |k| < |q|) (h : E * (k*p) = q)
    (hw : |w| ≤ C * (1+p^2)) (hr : k*r + (k*p)^2 ≤ 0) :
    k * (r+w) < 0 := by
  rw [← h, abs_mul, abs_of_pos he, abs_mul] at hq
  have hkp := lt_of_mul_lt_mul_left hq he.le
  have hp : 1 < |p| := lt_of_not_ge fun hh => hkp.not_ge (mul_le_of_le_one_right (abs_nonneg _) hh)
  have hp2 : 1 < p^2 := by nlinarith [sq_abs p]
  have hw' : |w| < |k| * p^2 := by
    apply hw.trans_lt
    nlinarith [mul_pos hc (sub_pos.mpr hp2), mul_pos (sub_pos.mpr hk) (show 0 < p^2 by linarith)]
  have hkw := mul_lt_mul_of_pos_left hw' (show 0 < |k| by linarith)
  rw [← mul_assoc, ← sq, sq_abs, ← mul_pow, ← abs_mul] at hkw
  linarith [le_abs_self (k*w)]

private theorem spaceMax {f g : ℝ → ℝ} {x k q c C w : ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hg : ∀ z, HasDerivAt g q z)
    (hm : IsLocalMax (fun z => exp (k * (f z - c)) - 1 - g z) x)
    (hc : 0 < C) (hk : 2*C < |k|) (hq : exp (k * (f x - c)) * |k| < |q|)
    (hw : |w| ≤ C * (1+(deriv f x)^2)) : k * (deriv (deriv f) x + w) < 0 := by
  have h z := ((((hf z).hasDerivAt.sub_const c).const_mul k).exp.sub_const 1).sub (hg z)
  have hh := second hm (h x).continuousAt ((((((hf x).hasDerivAt.sub_const c).const_mul k).exp.mul
    ((hf' x).hasDerivAt.const_mul k)).sub_const q).congr_of_eventuallyEq
    (Eventually.of_forall fun z => (h z).deriv))
  exact strictSign hc hk (exp_pos _) hq (sub_eq_zero.mp (hm.hasDerivAt_eq_zero (h x))) hw
    (nonpos_of_mul_nonpos_right (by linarith) (exp_pos (k * (f x - c))))

private theorem noInterior {F : ℝ → ℝ → ℝ} {P b t k C L x y : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : Sol F P 0 b u) (ht : t ∈ Ioo 0 b) (hxy : y < x)
    (hc : 0 < C) (hk : 2*C < |k|)
    (hf : ∀ z, |F (u t z) (deriv (u t) z)| ≤ C * (1+(deriv (u t) z)^2))
    (hl : exp (k * (u t x - u t y)) * |k| < L)
    (hm : ∀ s ∈ Icc 0 t, ∀ a d, d ≤ a →
      exp (k * (u s a - u s d)) - 1 - L*(a-d) ≤
      exp (k * (u t x - u t y)) - 1 - L*(x-y)) : False := by
  have hst := hm t ⟨ht.1.le,le_rfl⟩
  have df := (hu.data t ⟨ht.1.le,ht.2⟩).2.differentiable one_ne_zero
  have sx := spaceMax df (hu.xx t ht) (g := fun z => L*(z-y))
    (fun z => by simpa using ((hasDerivAt_id' z).sub_const y).const_mul L)
    (by filter_upwards [Ioi_mem_nhds hxy] with z hz using hst z y (le_of_lt hz)) hc hk
    (hl.trans_le (le_abs_self L)) (hf x)
  have sy := spaceMax df (hu.xx t ht) (k := -k) (c := u t x) (g := fun z => L*(x-z)) (q := -L)
    (fun z => by simpa using ((hasDerivAt_id' z).const_sub x).const_mul L)
    (by
      filter_upwards [Iio_mem_nhds hxy] with z hz
      simpa only [neg_mul, ← mul_neg, neg_sub] using hst x z (le_of_lt hz))
    hc (by rwa [abs_neg])
    (by simpa only [abs_neg, neg_mul, ← mul_neg, neg_sub] using hl.trans_le (le_abs_self L)) (hf y)
  linarith [leftMax ht.1 (((hu.eqn t ht x).sub (hu.eqn t ht y)).const_mul k)
    fun s hs => exp_le_exp.mp ((sub_le_sub_iff_right _).mp ((sub_le_sub_iff_right _).mp
      (hm s hs x y hxy.le)))]

private theorem initial {f : ℝ → ℝ} {k R L A x y : ℝ}
    (df : Differentiable ℝ f) (hr : ∀ z, |deriv f z| ≤ R)
    (he : exp (k*(f x-f y)) ≤ A) (hl : A * (|k| * R) ≤ L) (hy : y < x) :
    exp (k*(f x-f y)) - 1 - L*(x-y) ≤ 0 := by
  obtain ⟨z,_,hz⟩ := exists_deriv_eq_slope f hy df.continuous.continuousOn df.differentiableOn
  have hd := (eq_div_iff (sub_pos.mpr hy).ne').mp hz
  have hx := sub_nonneg.mpr hy.le
  have hz' : k * (f x - f y) ≤ |k| * R * (x-y) := by
    rw [← hd, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by rw [abs_mul]; gcongr; exact hr z)) hx
  let a := k*(f x-f y)
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-a)) (exp_pos a).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h
  have h1 := mul_le_mul_of_nonneg_left hz' (exp_pos a).le
  have h2 := mul_le_mul_of_nonneg_right he
    (mul_nonneg (mul_nonneg (abs_nonneg k) ((abs_nonneg _).trans (hr z))) hx)
  have h3 := mul_le_mul_of_nonneg_right hl hx
  dsimp [a] at *
  linarith

private theorem slopeBound {F : ℝ → ℝ → ℝ} {P b T k C L A R : ℝ}
    {u : ℝ → ℝ → ℝ} (hp : 0 < P) (hu : Sol F P 0 b u) (ht : T ∈ Ico 0 b)
    (hc : 0 < C) (hk : 2*C < |k|)
    (hf : ∀ t ∈ Ico 0 b, ∀ z,
      |F (u t z) (deriv (u t) z)| ≤ C * (1+(deriv (u t) z)^2))
    (hr : ∀ z, |deriv (u 0) z| ≤ R)
    (ha : 0 < A) (he : ∀ t ∈ Ico 0 b, ∀ x y, exp (k*(u t x-u t y)) ≤ A)
    (hl : A * |k| < L) (hl' : A * (|k| * R) ≤ L) :
    ∀ z, k * deriv (u T) z ≤ L := by
  let W := fun t x y => exp (k*(u t x-u t y)) - 1 - L*(x-y)
  have subT : Icc 0 T ⊆ Ico 0 b := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  have hL : 0 < L := lt_of_le_of_lt (by positivity) hl
  have hw : ∀ x y, y ≤ x → W T x y ≤ 0 := by
    intro a d had
    by_contra! h
    let S := Icc 0 T ×ˢ (Icc 0 (A/L) ×ˢ Icc 0 P)
    have hcu (f : ℝ × ℝ × ℝ → ℝ) (c : Continuous f) : ContinuousOn (fun q => u q.1 (f q)) S :=
      hu.cont.comp (continuous_fst.prodMk c).continuousOn fun q hq => ⟨subT hq.1, mem_univ _⟩
    obtain ⟨⟨t, e, y⟩, hm, hmax⟩ := (show IsCompact S from
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_isMaxOn
      ⟨(0, 0, 0), ⟨le_rfl, ht.1⟩, ⟨le_rfl, (div_pos ha hL).le⟩, le_rfl, hp.le⟩
      (((((hcu _ (by fun_prop)).sub (hcu _ (by fun_prop))).const_mul k).rexp.sub
        continuousOn_const).sub (by fun_prop) :
        ContinuousOn (fun q : ℝ × ℝ × ℝ => W q.1 (q.2.1 + q.2.2) q.2.2) S)
    have bound (s) (hs : s ∈ Icc 0 T) (x w : ℝ) (hw : w ≤ x) (hx : 0 < W s x w) :
        W s x w ≤ W t (e + y) y := by
      have hD : x - w ≤ A/L := le_of_not_gt fun h => hx.not_ge (by
        unfold W; linarith [(div_lt_iff₀ hL).mp h, he s (subT hs) x w])
      obtain ⟨z, hz, hz'⟩ := (show Function.Periodic (fun z => W s (x - w + z) z) P from fun z => by
        simp only [W, ← add_assoc, (hu.data s (subT hs)).1 _, add_sub_add_right_eq_sub]).exists_mem_Ico₀ hp w
      simp only [sub_add_cancel] at hz'
      exact hz' ▸ isMaxOn_iff.mp hmax (s, x - w, z) ⟨hs, ⟨sub_nonneg.mpr hw, hD⟩, hz.1, hz.2.le⟩
    have hpos := h.trans_le (bound T ⟨ht.1, le_rfl⟩ a d had h)
    have hy : y < e + y := lt_add_of_pos_left y ((show 0 ≤ e from hm.2.1.1).lt_of_ne
      (by rintro rfl; simp [W] at hpos))
    have hs : t ∈ Icc 0 T := hm.1
    have st := subT hs
    rcases hs.1.eq_or_lt with h0|h0
    · subst t
      exact hpos.not_ge (initial ((hu.data 0 st).2.differentiable one_ne_zero) hr
        (he 0 st _ y) hl' hy)
    exact noInterior hu ⟨h0,st.2⟩ hy hc hk (hf t st)
      ((mul_le_mul_of_nonneg_right (he t st _ y) (abs_nonneg _)).trans_lt hl)
      fun s hs' x w hw => (le_or_gt (W s x w) 0).elim (·.trans hpos.le)
        (bound s ⟨hs'.1, hs'.2.trans hs.2⟩ x w hw)
  intro z
  have df := (hu.data T ht).2.differentiable one_ne_zero
  have hd := (((((df z).hasDerivAt.sub_const (u T z)).const_mul k).exp.sub_const 1).sub
    (((hasDerivAt_id' z).sub_const z).const_mul L))
  have h := rightMax hd (fun s hs => (hw s z hs).trans (by simp))
  simpa [sub_nonpos] using h

private theorem solPatches {F : ℝ → ℝ → ℝ} {P b : ℝ} {u : ℝ → ℝ → ℝ}
    (h : ∀ t ∈ Ico 0 b, ∃ (a c : ℝ) (v : ℝ → ℝ → ℝ), Sol F P a c v ∧
      (0 < t → a < t) ∧ (∀ᶠ s in 𝓝 t, 0 ≤ s → s ∈ Ico a c ∧ u s = v s)) :
    Sol F P 0 b u := by
  constructor
  · intro q hq
    obtain ⟨a,c,v,hv,_,he⟩ := h q.1 hq.1
    have hh : ∀ᶠ p in 𝓝[Ico 0 b ×ˢ univ] q, p.1 ∈ Ico a c ∧ u p.1 = v p.1 := by
      filter_upwards [(continuousWithinAt_fst (p := q) (s := Ico 0 b ×ˢ univ)).eventually he,
        self_mem_nhdsWithin] with p hp hp' using hp hp'.1.1
    have hs : Ico a c ×ˢ univ ∈ 𝓝[Ico 0 b ×ˢ univ] q := hh.mono fun p hp => ⟨hp.1, mem_univ _⟩
    exact ((hv.cont q ⟨(he.self_of_nhds hq.1.1).1, mem_univ _⟩).mono_of_mem_nhdsWithin
      hs).congr_of_eventuallyEq_of_mem (hh.mono fun p hp => congrFun hp.2 p.2) hq
  · intro t ht
    obtain ⟨a,c,v,hv,_,he⟩ := h t ht
    obtain ⟨hm,hu⟩ := he.self_of_nhds ht.1
    exact hu ▸ hv.data t hm
  all_goals
    intro t ht
    obtain ⟨a,c,v,hv,ha,he⟩ := h t ⟨ht.1.le, ht.2⟩
    obtain ⟨hm,hu⟩ := he.self_of_nhds ht.1.le
    rw [hu]
  · exact hv.xx t ⟨ha ht.1, hm.2⟩
  · intro x
    apply (hv.eqn t ⟨ha ht.1, hm.2⟩ x).congr_of_eventuallyEq
    filter_upwards [he, eventually_gt_nhds ht.1] with s hs hs'
    exact congrFun (hs hs'.le).2 x

private theorem restartSol {F : ℝ → ℝ → ℝ} {P b a c : ℝ} {u v : ℝ → ℝ → ℝ}
    (loc : LocalTheory F P) (hu : Sol F P 0 b u) (ha : a ∈ Ico 0 b)
    (hv : Sol F P a c v) (hv0 : v a = u a) :
    ∃ w, Sol F P 0 c w ∧ w 0 = u 0 := by
  have hr : Sol F P a b u := ⟨hu.cont.mono fun q hq => ⟨⟨ha.1.trans hq.1.1, hq.1.2⟩, hq.2⟩,
    fun t ht => hu.data t ⟨ha.1.trans ht.1,ht.2⟩, fun t ht => hu.xx t ⟨ha.1.trans_lt ht.1,ht.2⟩,
    fun t ht => hu.eqn t ⟨ha.1.trans_lt ht.1,ht.2⟩⟩
  let w : ℝ → ℝ → ℝ := fun t => if t < b then u t else v t
  refine ⟨w, solPatches fun t ht => ?_, if_pos (ha.1.trans_lt ha.2)⟩
  by_cases hb : t < b
  · refine ⟨0,b,u,hu,id,?_⟩
    filter_upwards [eventually_lt_nhds hb] with s hs h0 using ⟨⟨h0,hs⟩, if_pos hs⟩
  · have hat : a < t := ha.2.trans_le (le_of_not_gt hb)
    refine ⟨a,c,v,hv,fun _ => hat,?_⟩
    filter_upwards [eventually_gt_nhds hat, eventually_lt_nhds ht.2] with s hs hsc _
    exact ⟨⟨hs.le,hsc⟩, if hsb : s < b then (if_pos hsb : w s = u s).trans
      (loc.uniq hr hv hv0.symm s ⟨hs.le, lt_min hsb hsc⟩) else if_neg hsb⟩

theorem OMA.solution : type_of% @OMA.S_mo_133983.main := by
  constructor
  · refine fun lam M hM => ⟨|lam| * M + M + 1, by positivity, fun z p hz => (abs_add_le _ _).trans ?_⟩
    rw [abs_mul,abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hz (abs_nonneg lam), mul_le_mul hz
      (show |p| ≤ 1 + p^2 by nlinarith [sq_abs p, sq_nonneg (|p|-1)]) (abs_nonneg p) hM,
      mul_nonneg (mul_nonneg (abs_nonneg lam) hM) (sq_nonneg p)]
  intro F P g hp hq loc hg ap
  obtain ⟨R, hr, hR⟩ := (Function.Periodic.isBounded_of_continuous
    (f := fun x => (g x, deriv g x)) (fun x => by simp [hg.1 _, ← deriv_comp_add_const])
    hp.ne' (hg.2.continuous.prodMk (hg.2.continuous_deriv le_rfl))).exists_pos_norm_le
  have hgR (x) := norm_prod_le_iff.mp (hR _ ⟨x, rfl⟩)
  obtain ⟨e,he,seed⟩ := loc.existence R hr
  obtain ⟨v,hv,hv0⟩ := seed 0 g hg (fun x => (hgR x).1) (fun x => (hgR x).2)
  have reach (t : ℝ) : ∃ (b : ℝ) (u : ℝ → ℝ → ℝ), t < b ∧ Sol F P 0 b u ∧ u 0 = g := by
    obtain ⟨M,hM,hm⟩ := ap (max t 1) (by positivity)
    obtain ⟨C,hc,hF⟩ := hq M hM.le
    obtain ⟨K,hCK⟩ := exists_gt (2*C)
    have hK : 0 < K := by linarith
    let A := exp (K*(M+M))
    have hA : 0 < A := exp_pos _
    obtain ⟨L,hl,hl'⟩ : ∃ L, A*K < L ∧ A*(K*R) ≤ L :=
      ⟨A*K + A*(K*R), lt_add_of_pos_right _ (by positivity), le_add_of_nonneg_left (by positivity)⟩
    obtain ⟨d,hd,run⟩ := loc.existence (max M (L/K)) (by positivity)
    have steps (n : ℕ) : ∃ (b : ℝ) (u : ℝ → ℝ → ℝ),
        (max t 1 < b ∨ (n : ℝ) * (d / 2) < b) ∧ Sol F P 0 b u ∧ u 0 = g := by
      induction n with
      | zero => exact ⟨0+e,v,Or.inr (by simpa using he),hv,hv0⟩
      | succ n ih =>
        obtain ⟨b,u,hb,hu,hu0⟩ := ih
        by_cases h : max t 1 < b
        · exact ⟨b,u,Or.inl h,hu,hu0⟩
        have bound : ∀ s ∈ Ico 0 b, ∀ x, |u s x| ≤ M :=
          fun s hs => hm b u hu hu0 s hs (hs.2.le.trans (le_of_not_gt h))
        let a := (n : ℝ) * (d / 2)
        have ha : a ∈ Ico 0 b := ⟨by unfold a; positivity, hb.resolve_left h⟩
        have hs (k : ℝ) (hk : |k| = K) (z : ℝ) : k * deriv (u a) z ≤ L :=
          slopeBound hp hu ha hc (hk ▸ hCK) (fun s h x => hF _ _ (bound s h x))
            (fun x => hu0 ▸ (hgR x).2) hA
            (fun s h x y => exp_le_exp.mpr ((le_abs_self _).trans (by
              rw [abs_mul, hk]; gcongr; exact (abs_sub _ _).trans (add_le_add (bound s h x) (bound s h y)))))
            (hk ▸ hl) (hk ▸ hl') z
        obtain ⟨w,hw,hw0⟩ := run a (u a) (hu.data a ha)
          (fun x => le_max_of_le_left (bound a ha x))
          (fun x => le_max_of_le_right ((le_div_iff₀' hK).mpr (by
            rw [← abs_of_pos hK, ← abs_mul]
            exact abs_le.mpr ⟨by linarith [hs (-K) (by simp [abs_of_pos hK]) x], hs K (abs_of_pos hK) x⟩)))
        obtain ⟨z,hz,hz0⟩ := restartSol loc hu ha hw hw0
        refine ⟨a+d,z,Or.inr ?_,hz,hz0.trans hu0⟩
        unfold a
        push_cast
        linarith
    obtain ⟨n,hn⟩ := exists_nat_gt (max t 1 / (d / 2))
    obtain ⟨b,u,hb,hu,hu0⟩ := steps n
    exact ⟨b,u,(le_max_left t 1).trans_lt (hb.elim id ((div_lt_iff₀ (half_pos hd)).mp hn).trans),hu,hu0⟩
  choose c v' hc using reach
  refine ⟨fun t => v' t t, (hc 0).2.2, fun b _ => solPatches fun t ht => ⟨0,c t,v' t,(hc t).2.1,id,?_⟩⟩
  filter_upwards [eventually_lt_nhds (hc t).1] with s hs h0
  exact ⟨⟨h0,hs⟩,loc.uniq (hc s).2.1 (hc t).2.1 ((hc s).2.2.trans (hc t).2.2.symm)
    s ⟨h0, lt_min (hc s).1 hs⟩⟩

end
