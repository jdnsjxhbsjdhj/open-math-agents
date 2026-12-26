import OMAStatements.S_mo_84576

open OMA.S_mo_84576

namespace OMA.P_mo_84576

open Filter Topology ComplexConjugate

theorem den_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - conj a * z ≠ 0 := by
  intro h
  have h1 : conj a * z = 1 := (sub_eq_zero.1 h).symm
  have h2 : ‖a‖ * ‖z‖ = 1 := by rw [← RCLike.norm_conj a, ← norm_mul, h1, norm_one]
  nlinarith [norm_nonneg a, norm_nonneg z]

theorem disc_circle (x : Discs) {z : ℂ} (hz : ‖z‖ = 1) : ‖disc x z‖ = 1 := by
  obtain ⟨⟨l, a⟩, hl, ha⟩ := x
  simp only at hl ha
  have h0 := den_ne ha hz.le
  have hzz : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have h1 : ‖1 - conj a * z‖ = ‖z - a‖ := by
    have : 1 - conj a * z = z * conj (z - a) := by rw [map_sub, mul_sub, hzz]; ring
    rw [this, norm_mul, hz, one_mul, RCLike.norm_conj]
  unfold disc
  simp only
  rw [norm_div, norm_mul, hl, one_mul, h1, div_self]
  rw [← h1]; exact norm_ne_zero_iff.2 h0

theorem disc_diff (x : Discs) : DifferentiableOn ℂ (disc x) (Metric.closedBall 0 1) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  unfold disc
  refine DifferentiableAt.div (by fun_prop) (by fun_prop) (den_ne x.2.2 (by simpa using hz))

theorem disc_zero (x : Discs) : disc x 0 = -(x.1.1 * x.1.2) := by
  unfold disc; simp

theorem prod_le (x : Discs) : ‖(disc x 0 - disc x 1) * (disc x 0 - disc x (-1))‖ ≤ 1 - ‖x.1.2‖ ^ 2 := by
  obtain ⟨⟨l, a⟩, hl, ha⟩ := x
  simp only at hl ha
  have h1 := den_ne ha (z := 1) (by simp)
  have h2 := den_ne ha (z := -1) (by simp)
  have haa : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hs : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have e : (disc ⟨(l, a), hl, ha⟩ 0 - disc ⟨(l, a), hl, ha⟩ 1) * (disc ⟨(l, a), hl, ha⟩ 0 - disc ⟨(l, a), hl, ha⟩ (-1))
      = -(l ^ 2 * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ 2) / (1 - conj a ^ 2) := by
    have h3 : (1 - conj a ^ 2) ≠ 0 := by
      have : (1 - conj a ^ 2) = (1 - conj a * 1) * (1 - conj a * -1) := by ring
      rw [this]; exact mul_ne_zero h1 h2
    have h4 : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) = 1 - a * conj a := by rw [haa]; push_cast; ring
    rw [h4]
    unfold disc
    simp only
    have h1' : 1 - conj a ≠ 0 := by simpa using h1
    have h2' : 1 + conj a ≠ 0 := by simpa using h2
    simp only [mul_one, mul_zero, sub_zero, mul_neg, sub_neg_eq_add, div_one]
    field_simp
    ring
  change _ ≤ 1 - ‖a‖ ^ 2
  rw [e, norm_div, norm_neg, norm_mul, norm_pow, norm_pow, hl, Complex.norm_real, Real.norm_of_nonneg hs.le,
    one_pow, one_mul]
  have h5 : 1 - ‖a‖ ^ 2 ≤ ‖1 - conj a ^ 2‖ := by
    have := norm_sub_norm_le (1 : ℂ) (conj a ^ 2)
    rwa [norm_one, norm_pow, RCLike.norm_conj] at this
  rw [div_le_iff₀ (hs.trans_le h5)]
  nlinarith

theorem compact_r (r : ℝ) (hr : r < 1) : IsCompact {x : Discs | ‖x.1.2‖ ≤ r} := by
  rw [Subtype.isCompact_iff]
  have : Subtype.val '' {x : Discs | ‖x.1.2‖ ≤ r} = Metric.sphere (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) r := by
    ext ⟨l, a⟩
    simp only [Set.mem_image, Set.mem_setOf_eq, Subtype.exists, exists_and_right, exists_eq_right, Set.mem_prod,
      mem_sphere_zero_iff_norm, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨h.1, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨h, h'.trans_lt hr⟩, h'⟩
  rw [this]
  exact (isCompact_sphere _ _).prod (isCompact_closedBall _ _)

theorem compact_bound {K : Set Discs} (hK : IsCompact K) : ∃ r < 1, ∀ x ∈ K, ‖x.1.2‖ ≤ r := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, one_pos, by simp⟩
  · obtain ⟨y, hy, h⟩ := hK.exists_isMaxOn hne (f := fun x : Discs => ‖x.1.2‖) (by fun_prop)
    exact ⟨_, y.2.2, fun x hx => h hx⟩

theorem mem_limit_of_tendsto {Y : Type} [TopologicalSpace Y] {f : Discs → Y} {y : Y}
    (g : ℝ → Discs) (h1 : Tendsto (fun t => ‖(g t).1.2‖) (𝓝[>] 0) (𝓝 1)) (h2 : Tendsto (fun t => f (g t)) (𝓝[>] 0) (𝓝 y)) :
    y ∈ limitSet f := by
  unfold limitSet
  simp only [Set.mem_iInter]
  intro K hK
  obtain ⟨r, hr, hb⟩ := compact_bound hK
  apply mem_closure_of_tendsto h2
  filter_upwards [h1.eventually (lt_mem_nhds hr)] with t ht
  exact ⟨g t, fun hk => absurd (hb _ hk) (not_le.2 ht), rfl⟩

theorem closed_limit {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y] (f : M → Y) : IsClosed (limitSet f) :=
  isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_closure

/-- The family of discs that degenerates at s = 1 or s = -1. -/
theorem family {s : ℝ} (hs : s = 1 ∨ s = -1) {x c : ℂ} (hx : ‖x‖ = 1) (hc : ‖c‖ = 1) (hre : 0 < c.re) :
    ∃ g : ℝ → Discs, Tendsto (fun t => ‖(g t).1.2‖) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t => (disc (g t) s, disc (g t) (-s), disc (g t) 0)) (𝓝[>] 0) (𝓝 (x, -(x * c ^ 2), x)) := by
  have hss : (s : ℂ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsn : ‖(s : ℂ)‖ = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hcc : c * conj c = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
  have hlt : ∀ t : ℝ, 0 < t → t < c.re → ‖(s : ℂ) * (-1 + t * c)‖ < 1 := by
    intro t ht htc
    rw [norm_mul, hsn, one_mul]
    have h1 : ‖(-1 + t * c : ℂ)‖ ^ 2 < 1 := by
      have hcs : c.re ^ 2 + c.im ^ 2 = 1 := by
        have : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq, hc]; norm_num
        rw [Complex.normSq_apply] at this; nlinarith
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      nlinarith [mul_pos ht hre, mul_pos ht (sub_pos.2 htc)]
    nlinarith [norm_nonneg (-1 + t * c : ℂ)]
  classical
  let g : ℝ → Discs := fun t => if h : 0 < t ∧ t < c.re then
    ⟨((s : ℂ) * x, (s : ℂ) * (-1 + t * c)), by rw [norm_mul, hsn, hx, one_mul], hlt t h.1 h.2⟩
    else ⟨(1, 0), by simp, by simp⟩
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < c.re := by
    filter_upwards [Ioo_mem_nhdsGT hre] with t ht using ht
  have hg : ∀ t (h : 0 < t ∧ t < c.re), (g t).1 = ((s : ℂ) * x, (s : ℂ) * (-1 + t * c)) := by
    intro t h; simp only [g, dif_pos h]
  have h0 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 ((0 : ℝ) : ℂ)) := Complex.continuous_ofReal.tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine ⟨g, ?_, ?_⟩
  · have h1 : Tendsto (fun t : ℝ => ‖(s : ℂ) * (-1 + t * c)‖) (𝓝[>] 0) (𝓝 ‖(s : ℂ) * (-1 + 0 * c)‖) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.add (h0.mul tendsto_const_nhds))).norm
    have h2 : ‖(s : ℂ) * (-1 + 0 * c)‖ = 1 := by rw [norm_mul, hsn]; simp
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [hev] with t ht
    rw [hg t ht]
  · have h1 : Tendsto (fun t : ℝ => (x * (2 - t * c) / (2 - t * conj c), -(x * c ^ 2), x * (1 - t * c)))
        (𝓝[>] 0) (𝓝 (x * (2 - 0 * c) / (2 - 0 * conj c), -(x * c ^ 2), x * (1 - 0 * c))) := by
      refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds tendsto_const_nhds ?_)
      · refine Tendsto.div ?_ ?_ (by simp)
        · exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (h0.mul tendsto_const_nhds))
        · exact tendsto_const_nhds.sub (h0.mul tendsto_const_nhds)
      · exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (h0.mul tendsto_const_nhds))
    have h2 : (x * (2 - 0 * c) / (2 - 0 * conj c), -(x * c ^ 2), x * (1 - 0 * c)) = (x, -(x * c ^ 2), x) := by
      simp
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [hev] with t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    have hc0 : conj c ≠ 0 := right_ne_zero_of_mul_eq_one hcc
    unfold disc
    rw [hg t ht]
    simp only [map_mul, map_add, map_neg, map_one, Complex.conj_ofReal]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      congr 1
      · linear_combination (-(x * (2 - t * c))) * hss
      · linear_combination (-1 + t * conj c) * hss
    · simp only
      have hd : 1 - ↑s * (-1 + ↑t * conj c) * -↑s = t * conj c := by linear_combination (-1 + t * conj c) * hss
      rw [hd, eq_div_iff (mul_ne_zero ht0 hc0)]
      linear_combination (x * t * c) * hss - (x * t * c) * hcc
    · simp only
      rw [mul_zero, sub_zero, div_one]
      linear_combination (x * (-1 + t * c)) * hss

theorem swap_mem {s : ℝ} (hs : s = 1 ∨ s = -1) {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (x, y, x) ∈ limitSet (fun d : Discs => (disc d s, disc d (-s), disc d 0)) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  let P : ℝ → ℂ × ℂ × ℂ := fun θ => (x, -(x * Complex.exp (θ * Complex.I) ^ 2), x)
  have hP : Continuous P := by
    refine continuous_const.prodMk (Continuous.prodMk ?_ continuous_const); fun_prop
  have h1 : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ⊆
      P ⁻¹' limitSet (fun d : Discs => (disc d s, disc d (-s), disc d 0)) := by
    intro θ hθ
    obtain ⟨g, hg1, hg2⟩ := family hs hx (Complex.norm_exp_ofReal_mul_I θ)
      (by rw [Complex.exp_ofReal_mul_I_re]; exact Real.cos_pos_of_mem_Ioo hθ)
    exact mem_limit_of_tendsto g hg1 hg2
  have h2 := closure_minimal h1 ((closed_limit _).preimage hP)
  have hpi := Real.pi_pos
  rw [closure_Ioo (by linarith)] at h2
  let α := Complex.arg (-(y / x))
  have hα : Complex.exp (α * Complex.I) = -(y / x) := by
    have := Complex.norm_mul_exp_arg_mul_I (-(y / x))
    rwa [norm_neg, norm_div, hx, hy, div_one, Complex.ofReal_one, one_mul] at this
  have h3 := h2 (show α / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
    ⟨by linarith [Complex.neg_pi_lt_arg (-(y / x))], by linarith [Complex.arg_le_pi (-(y / x))]⟩)
  have h4 : P (α / 2) = (x, y, x) := by
    have : Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I) ^ 2 = -(y / x) := by
      rw [← hα, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp only [P]
    rw [this]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only
    field_simp
  rw [← h4]; exact h3

theorem limit_eq : limitSet ev = {w | ‖w.1‖ = 1 ∧ ‖w.2.1‖ = 1 ∧ (w.2.2 = w.1 ∨ w.2.2 = w.2.1)} := by
  apply Set.Subset.antisymm
  · intro w hw
    have hall : ∀ r : ℝ, r < 1 → w ∈ closure (ev '' {x : Discs | ‖x.1.2‖ ≤ r}ᶜ) := by
      intro r hr
      simp only [limitSet, Set.mem_iInter] at hw
      exact hw _ (compact_r r hr)
    have h1 : ‖w.1‖ = 1 := by
      have hc : IsClosed {w : ℂ × ℂ × ℂ | ‖w.1‖ = 1} := isClosed_eq (by fun_prop) (by fun_prop)
      refine closure_minimal ?_ hc (hall 0 one_pos)
      rintro _ ⟨x, -, rfl⟩
      exact disc_circle x (by simp)
    have h2 : ‖w.2.1‖ = 1 := by
      have hc : IsClosed {w : ℂ × ℂ × ℂ | ‖w.2.1‖ = 1} := isClosed_eq (by fun_prop) (by fun_prop)
      refine closure_minimal ?_ hc (hall 0 one_pos)
      rintro _ ⟨x, -, rfl⟩
      exact disc_circle x (by simp)
    have h3 : ∀ r : ℝ, 0 ≤ r → r < 1 → ‖(w.2.2 - w.1) * (w.2.2 - w.2.1)‖ ≤ 1 - r ^ 2 := by
      intro r hr0 hr
      have hc : IsClosed {w : ℂ × ℂ × ℂ | ‖(w.2.2 - w.1) * (w.2.2 - w.2.1)‖ ≤ 1 - r ^ 2} :=
        isClosed_le (by fun_prop) (by fun_prop)
      refine closure_minimal ?_ hc (hall r hr)
      rintro _ ⟨x, hx, rfl⟩
      have hx' : r < ‖x.1.2‖ := not_le.1 (show ¬ ‖x.1.2‖ ≤ r from hx)
      refine (prod_le x).trans ?_
      nlinarith
    have h4 : ‖(w.2.2 - w.1) * (w.2.2 - w.2.1)‖ ≤ 0 := by
      by_contra hcon
      push Not at hcon
      set N := ‖(w.2.2 - w.1) * (w.2.2 - w.2.1)‖
      have hN1 : N ≤ 1 := by simpa using h3 0 le_rfl one_pos
      have := h3 (1 - N / 4) (by linarith) (by linarith)
      nlinarith
    rw [norm_le_zero_iff, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h4
    exact ⟨h1, h2, h4⟩
  · rintro ⟨x, y, w⟩ ⟨hx, hy, hw⟩
    simp only at hx hy hw
    rcases hw with rfl | rfl
    · have := swap_mem (s := 1) (Or.inl rfl) hx hy
      have h : (fun d : Discs => (disc d ((1 : ℝ) : ℂ), disc d (-((1 : ℝ) : ℂ)), disc d 0)) = ev := by
        funext d; simp [ev]
      rwa [h] at this
    · have := swap_mem (s := -1) (Or.inr rfl) hy hx
      have hcont : Continuous fun q : ℂ × ℂ × ℂ => (q.2.1, q.1, q.2.2) := by fun_prop
      simp only [limitSet, Set.mem_iInter] at this ⊢
      intro K hK
      have h1 := image_closure_subset_closure_image hcont ⟨_, this K hK, rfl⟩
      rw [Set.image_image] at h1
      have h : (fun d : Discs => (disc d (-((-1 : ℝ) : ℂ)), disc d ((-1 : ℝ) : ℂ), disc d 0)) = ev := by
        funext d; simp [ev]
      rw [← h]; exact h1

theorem big (g : ℕ → ℝ → ℂ × ℂ × ℂ) (hg : ∀ i, ContDiff ℝ 1 (g i)) : ¬ limitSet ev ⊆ ⋃ i, Set.range (g i) := by
  intro h
  let L : ℂ × ℂ × ℂ →L[ℝ] ℝ × ℝ :=
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))).prod
      (Complex.reCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))))
  have h1 : dimH (limitSet ev) ≤ 1 := by
    refine (dimH_mono h).trans ?_
    rw [dimH_iUnion]
    refine iSup_le fun i => ?_
    simpa using (hg i).dimH_range_le
  have h2 : dimH (L '' limitSet ev) ≤ 1 := (L.lipschitz.dimH_image_le _).trans h1
  have h3 : Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-1 : ℝ) 1 ⊆ L '' limitSet ev := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    have hlift : ∀ u : ℝ, u ∈ Set.Ioo (-1 : ℝ) 1 → ∃ z : ℂ, ‖z‖ = 1 ∧ z.re = u := by
      intro u hu
      refine ⟨Complex.exp (Real.arccos u * Complex.I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
      rw [Complex.exp_ofReal_mul_I_re, Real.cos_arccos hu.1.le hu.2.le]
    obtain ⟨x, hx, hxu⟩ := hlift u hu
    obtain ⟨y, hy, hyv⟩ := hlift v hv
    refine ⟨(x, y, x), ?_, ?_⟩
    · rw [limit_eq]; exact ⟨hx, hy, Or.inl rfl⟩
    · exact Prod.ext hxu hyv
  have h4 : dimH (L '' limitSet ev) = 2 := by
    rw [Real.dimH_of_nonempty_interior]
    · simp
    · refine ⟨(0, 0), mem_interior.2 ⟨_, h3, isOpen_Ioo.prod isOpen_Ioo, ?_⟩⟩
      constructor <;> constructor <;> norm_num
  rw [h4] at h2
  norm_num at h2

theorem limit_zero : limitSet (fun x : Discs => disc x 0) = Metric.sphere (0 : ℂ) 1 := by
  apply Set.Subset.antisymm
  · intro w hw
    have hall : ∀ r : ℝ, r < 1 → w ∈ closure ((fun x : Discs => disc x 0) '' {x : Discs | ‖x.1.2‖ ≤ r}ᶜ) := by
      intro r hr
      simp only [limitSet, Set.mem_iInter] at hw
      exact hw _ (compact_r r hr)
    have hn : ∀ x : Discs, ‖disc x 0‖ = ‖x.1.2‖ := fun x => by
      rw [disc_zero, norm_neg, norm_mul, x.2.1, one_mul]
    rw [mem_sphere_zero_iff_norm]
    apply le_antisymm
    · refine closure_minimal ?_ (isClosed_le (by fun_prop) (by fun_prop) : IsClosed {w : ℂ | ‖w‖ ≤ 1}) (hall 0 one_pos)
      rintro _ ⟨x, -, rfl⟩
      exact (hn x).le.trans x.2.2.le
    · refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
      refine closure_minimal ?_ (isClosed_le (by fun_prop) (by fun_prop) : IsClosed {w : ℂ | r ≤ ‖w‖}) (hall r hr)
      rintro _ ⟨x, hx, rfl⟩
      exact (not_le.1 (show ¬ ‖x.1.2‖ ≤ r from hx)).le.trans (hn x).ge
  · intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    have h : (w, w, w) ∈ limitSet ev := by rw [limit_eq]; exact ⟨hw, hw, Or.inl rfl⟩
    have hcont : Continuous fun q : ℂ × ℂ × ℂ => q.2.2 := by fun_prop
    simp only [limitSet, Set.mem_iInter] at h ⊢
    intro K hK
    have h1 := image_closure_subset_closure_image hcont ⟨_, h K hK, rfl⟩
    rw [Set.image_image] at h1
    exact h1

theorem main :
    -- the discs are holomorphic, with boundary on the circle
    (∀ x : Discs, DifferentiableOn ℂ (disc x) (Metric.closedBall 0 1) ∧ ∀ z : ℂ, ‖z‖ = 1 → ‖disc x z‖ = 1) ∧
    -- the limit set of the evaluation map is the union of two tori
    limitSet ev = {w | ‖w.1‖ = 1 ∧ ‖w.2.1‖ = 1 ∧ (w.2.2 = w.1 ∨ w.2.2 = w.2.1)} ∧
    -- it is not covered by countably many smooth curves, so it does not have dimension at most 1 = 3 - 2
    (∀ g : ℕ → ℝ → ℂ × ℂ × ℂ, (∀ i, ContDiff ℝ 1 (g i)) → ¬ limitSet ev ⊆ ⋃ i, Set.range (g i)) ∧
    -- with the interior marked point alone the limit set is one circle, a smooth curve
    limitSet (fun x : Discs => disc x 0) = Metric.sphere (0 : ℂ) 1 ∧
    ∃ g : ℝ → ℂ, ContDiff ℝ 1 g ∧ Metric.sphere (0 : ℂ) 1 = Set.range g := by
  refine ⟨fun x => ⟨disc_diff x, fun z hz => disc_circle x hz⟩, limit_eq, big, limit_zero,
    fun t => Complex.exp (t * Complex.I), ?_, ?_⟩
  · exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff).mul contDiff_const)
  · ext w
    rw [mem_sphere_zero_iff_norm]
    constructor
    · intro hw
      refine ⟨Complex.arg w, ?_⟩
      have := Complex.norm_mul_exp_arg_mul_I w
      rwa [hw, Complex.ofReal_one, one_mul] at this
    · rintro ⟨t, rfl⟩; exact Complex.norm_exp_ofReal_mul_I t

end OMA.P_mo_84576

theorem OMA.solution : type_of% @OMA.S_mo_84576.main := by
  exact OMA.P_mo_84576.main
