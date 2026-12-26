import OMAStatements.S_mo_327026

open OMA.S_mo_327026 MeasureTheory Set Topology
open scoped ContDiff NNReal

namespace Work327026

/-- The measure of one period. -/
noncomputable abbrev μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

section ac
variable {X : Type} [PseudoMetricSpace X]

theorem acOf {f : ℝ → X} {G : ℝ → ℝ} {a b K : ℝ} (hK : 0 ≤ K)
    (hG : AbsolutelyContinuousOnInterval G a b)
    (h : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist (f x) (f y) ≤ K * dist (G x) (G y)) :
    AbsolutelyContinuousOnInterval f a b := by
  rw [absolutelyContinuousOnInterval_iff] at hG ⊢
  intro ε hε
  have hK1 : 0 < K + 1 := by linarith
  obtain ⟨δ, hδ, H⟩ := hG (ε / (K + 1)) (div_pos hε hK1)
  refine ⟨δ, hδ, fun E hE hl => ?_⟩
  have h1 := H E hE hl
  have h2 : ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) ≤
      K * ∑ i ∈ Finset.range E.1, dist (G (E.2 i).1) (G (E.2 i).2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => h _ (hE.1 i hi).1 _ (hE.1 i hi).2
  have h3 : 0 ≤ ∑ i ∈ Finset.range E.1, dist (G (E.2 i).1) (G (E.2 i).2) :=
    Finset.sum_nonneg fun _ _ => dist_nonneg
  rw [lt_div_iff₀ hK1] at h1
  nlinarith

end ac

section basic
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem perInt {g : ℝ → E} (hp : ∀ t, g (t + 1) = g t) (hg : MemLp g 2 μ) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  refine Function.Periodic.intervalIntegrable₀ (T := 1) hp one_ne_zero ?_ a b
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact hg.integrable (by norm_num)

theorem h1Int {c g : ℝ → E} (h : IsH1 c g) (a b : ℝ) : IntervalIntegrable g volume a b :=
  perInt h.2.1 h.2.2.1 a b

theorem h1Cont {c g : ℝ → E} (h : IsH1 c g) : Continuous c := by
  rw [funext h.2.2.2]
  exact continuous_const.add (intervalIntegral.continuous_primitive (h1Int h) 0)

theorem h1Sub {c g : ℝ → E} (h : IsH1 c g) (x y : ℝ) : c y - c x = ∫ s in x..y, g s := by
  rw [h.2.2.2 y, h.2.2.2 x, ← intervalIntegral.integral_add_adjacent_intervals
    (h1Int h 0 x) (h1Int h x y)]
  abel

theorem primAC {g : ℝ → E} (hg : ∀ a b, IntervalIntegrable g volume a b) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => ∫ s in (a)..x, g s) a b := by
  refine acOf zero_le_one ((hg a b).norm.absolutelyContinuousOnInterval_intervalIntegral
    (c := a) left_mem_uIcc) fun x _ y _ => ?_
  rw [one_mul, dist_comm, dist_comm (∫ s in (a)..x, ‖g s‖), dist_eq_norm, Real.dist_eq,
    intervalIntegral.integral_interval_sub_left (hg _ _) (hg _ _),
    intervalIntegral.integral_interval_sub_left (hg _ _).norm (hg _ _).norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

theorem bdd {G : Type} [NormedAddCommGroup G] {f : ℝ → G} (hf : Continuous f) :
    ∃ C, ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ C :=
  isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn

theorem bdd0 {G : Type} [NormedAddCommGroup G] {f : ℝ → G} (hf : Continuous f) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ C := by
  obtain ⟨C, h⟩ := bdd hf
  exact ⟨C, (norm_nonneg _).trans (h 0 ⟨le_rfl, zero_le_one⟩), h⟩

theorem mulLp {A : ℝ → E →L[ℝ] F} (hA : Continuous A) {g : ℝ → E} (hg : MemLp g 2 μ) :
    MemLp (fun t => A t (g t)) 2 μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hA.continuousOn
  refine hg.of_le_mul (c := C) ?_ ?_
  · exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
    exact (A t).le_of_opNorm_le (hC t ⟨ht.1.le, ht.2⟩) _

/-- Chain rule for `H^1` loops. -/
theorem chain {O : Set E} (hO : IsOpen O) {Ψ : E → F} (hΨ : ContDiffOn ℝ 1 Ψ O)
    {c g : ℝ → E} (h : IsH1 c g) (hc : ∀ t, c t ∈ O) :
    IsH1 (fun t => Ψ (c t)) (fun t => fderiv ℝ Ψ (c t) (g t)) := by
  have cc := h1Cont h
  have cA : Continuous fun t => fderiv ℝ Ψ (c t) :=
    (hΨ.continuousOn_fderiv_of_isOpen hO le_rfl).comp_continuous cc hc
  have hp : ∀ t, fderiv ℝ Ψ (c (t + 1)) (g (t + 1)) = fderiv ℝ Ψ (c t) (g t) := fun t => by
    rw [h.1, h.2.1]
  have hL : MemLp (fun t => fderiv ℝ Ψ (c t) (g t)) 2 μ := mulLp cA h.2.2.1
  have hq := perInt hp hL
  refine ⟨fun t => by simp only [h.1], hp, hL, fun t => ?_⟩
  have hcAC : AbsolutelyContinuousOnInterval (fun x => ∫ s in (0 : ℝ)..x, g s) 0 t :=
    primAC (h1Int h) 0 t
  have hK : IsCompact (c '' uIcc 0 t) := isCompact_uIcc.image cc
  have hloc : LocallyLipschitzOn (c '' uIcc 0 t) Ψ := by
    rintro _ ⟨x, _, rfl⟩
    obtain ⟨K, s, hs, hl⟩ :=
      ((hΨ.contDiffAt (hO.mem_nhds (hc x)))).exists_lipschitzOnWith
    exact ⟨K, s, mem_nhdsWithin_of_mem_nhds hs, hl⟩
  obtain ⟨K, hKl⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  have hac1 : AbsolutelyContinuousOnInterval (fun x => Ψ (c x)) 0 t := by
    have hG := (h1Int h 0 t).norm.absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) left_mem_uIcc
    refine acOf K.2 hG fun x hx y hy => ?_
    refine (hKl.dist_le_mul _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ K.2
    rw [dist_comm, dist_comm (∫ s in (0 : ℝ)..x, ‖g s‖), dist_eq_norm, Real.dist_eq, h1Sub h x y,
      intervalIntegral.integral_interval_sub_left (h1Int h _ _).norm (h1Int h _ _).norm]
    exact intervalIntegral.norm_integral_le_abs_integral_norm
  have hac := hac1.sub (primAC hq 0 t)
  have hder : ∀ᵐ x, x ∈ uIcc 0 t → HasDerivAt
      ((fun x => Ψ (c x)) - fun x => ∫ s in (0 : ℝ)..x, fderiv ℝ Ψ (c s) (g s)) 0 x := by
    filter_upwards [(h1Int h 0 t).ae_hasDerivAt_integral, (hq 0 t).ae_hasDerivAt_integral]
      with x h1 h2 hx
    have h3 : HasDerivAt c (g x) x := by
      rw [funext h.2.2.2]
      exact (h1 hx 0 left_mem_uIcc).const_add _
    have h4 : HasFDerivAt Ψ (fderiv ℝ Ψ (c x)) (c x) :=
      ((hΨ.contDiffAt (hO.mem_nhds (hc x))).differentiableAt one_ne_zero).hasFDerivAt
    have h5 := (h4.comp_hasDerivAt x h3).sub (h2 hx 0 left_mem_uIcc)
    rw [sub_self] at h5
    exact h5
  obtain ⟨C, hC⟩ := hac.const_of_ae_hasDerivAt_zero hder
  have e1 := hC 0 left_mem_uIcc
  have e2 := hC t right_mem_uIcc
  simp only [Pi.sub_apply, intervalIntegral.integral_same, sub_zero] at e1 e2
  change Ψ (c t) = Ψ (c 0) + ∫ s in (0 : ℝ)..t, fderiv ℝ Ψ (c s) (g s)
  rw [e1, ← e2]; abel

theorem h1Add {c g c' g' : ℝ → E} (h : IsH1 c g) (h' : IsH1 c' g') :
    IsH1 (fun t => c t + c' t) (fun t => g t + g' t) := by
  refine ⟨fun t => by simp only [h.1, h'.1], fun t => by simp only [h.2.1, h'.2.1],
    h.2.2.1.add h'.2.2.1, fun t => ?_⟩
  rw [intervalIntegral.integral_add (h1Int h _ _) (h1Int h' _ _)]
  change c t + c' t = c 0 + c' 0 + _
  rw [h.2.2.2 t, h'.2.2.2 t]
  abel

theorem h1Diff {c g c' g' : ℝ → E} (h : IsH1 c g) (h' : IsH1 c' g') :
    IsH1 (fun t => c t - c' t) (fun t => g t - g' t) := by
  refine ⟨fun t => by simp only [h.1, h'.1], fun t => by simp only [h.2.1, h'.2.1],
    h.2.2.1.sub h'.2.2.1, fun t => ?_⟩
  rw [intervalIntegral.integral_sub (h1Int h _ _) (h1Int h' _ _)]
  change c t - c' t = c 0 - c' 0 + _
  rw [h.2.2.2 t, h'.2.2.2 t]
  abel

theorem h1Pair {c g c' g' : ℝ → E} (h : IsH1 c g) (h' : IsH1 c' g') :
    IsH1 (fun t => (c t, c' t)) (fun t => (g t, g' t)) := by
  have hL : MemLp (fun t => (g t, g' t)) 2 μ := by
    refine (h.2.2.1.norm.add h'.2.2.1.norm).of_le
      (h.2.2.1.aestronglyMeasurable.prodMk h'.2.2.1.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
    rw [Prod.norm_mk, Pi.add_apply, Real.norm_of_nonneg (by positivity)]
    exact max_le (by linarith [norm_nonneg (g' t)]) (by linarith [norm_nonneg (g t)])
  have hp : ∀ t, (g (t + 1), g' (t + 1)) = (g t, g' t) := fun t => by rw [h.2.1, h'.2.1]
  refine ⟨fun t => by simp only [h.1, h'.1], hp, hL, fun t => ?_⟩
  have hi := perInt hp hL 0 t
  have e1 := (ContinuousLinearMap.fst ℝ E E).intervalIntegral_comp_comm hi
  have e2 := (ContinuousLinearMap.snd ℝ E E).intervalIntegral_comp_comm hi
  refine Prod.ext ?_ ?_
  · exact (h.2.2.2 t).trans (congrArg (fun z => c 0 + z) e1)
  · exact (h'.2.2.2 t).trans (congrArg (fun z => c' 0 + z) e2)

/-- Transport of `H^1` fields along an `H^1` loop. -/
theorem push {O : Set E} (hO : IsOpen O) {φ : E → F} (hφ : ContDiffOn ℝ ∞ φ O)
    {γ v σ w : ℝ → E} (h : IsH1 γ v) (hγ : ∀ t, γ t ∈ O) (hσ : IsH1 σ w) :
    IsH1 (fun t => fderiv ℝ φ (γ t) (σ t)) (pushDeriv φ γ v σ w) := by
  have hf : ContDiffOn ℝ 1 (fderiv ℝ φ) O := 
    (hφ.fderiv_of_isOpen (m := ∞) hO (by simp)).of_le (by simp)
  have hΦ : ContDiffOn ℝ 1 (fun p : E × E => fderiv ℝ φ p.1 p.2) (O ×ˢ univ) :=
    (hf.comp contDiffOn_fst fun p hp => hp.1).clm_apply contDiffOn_snd
  have h1 := chain (hO.prod isOpen_univ) hΦ (h1Pair h hσ) fun t => ⟨hγ t, mem_univ _⟩
  have e : (fun t => fderiv ℝ (fun p : E × E => fderiv ℝ φ p.1 p.2) (γ t, σ t) (v t, w t)) =
      pushDeriv φ γ v σ w := by
    funext t
    have d1 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) (γ t)) (γ t) :=
      ((hf.contDiffAt (hO.mem_nhds (hγ t))).differentiableAt one_ne_zero).hasFDerivAt
    have d2 : HasFDerivAt (fun p : E × E => fderiv ℝ φ p.1)
        ((fderiv ℝ (fderiv ℝ φ) (γ t)).comp (ContinuousLinearMap.fst ℝ E E)) (γ t, σ t) :=
      HasFDerivAt.comp (g := fderiv ℝ φ) (f := Prod.fst) (γ t, σ t) d1 hasFDerivAt_fst
    rw [(d2.clm_apply hasFDerivAt_snd).fderiv]
    simp [pushDeriv, add_comm]
  rw [e] at h1
  exact h1

/-- Integral of the squared norm over a period. -/
noncomputable def I2 (f : ℝ → E) : ℝ := ∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2

theorem i2nn (f : ℝ → E) : 0 ≤ I2 f :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity

theorem int2 {f : ℝ → E} (hf : MemLp f 2 μ) :
    IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact hf.norm.integrable_sq

theorem int1 {f : ℝ → E} (hf : MemLp f 2 μ) :
    IntervalIntegrable (fun t => ‖f t‖) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact hf.norm.integrable (by norm_num)

theorem intBound {G H K : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]
    [FiniteDimensional ℝ G] [FiniteDimensional ℝ H] [FiniteDimensional ℝ K]
    {f : ℝ → G} {g : ℝ → H} {h : ℝ → K} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hh : MemLp h 2 μ) {α β : ℝ}
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ^ 2 ≤ α * ‖g t‖ ^ 2 + β * ‖h t‖ ^ 2) :
    I2 f ≤ α * I2 g + β * I2 h := by
  unfold I2
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((int2 hg).const_mul _) ((int2 hh).const_mul _)]
  exact intervalIntegral.integral_mono_on zero_le_one (int2 hf)
    (((int2 hg).const_mul _).add ((int2 hh).const_mul _)) hb

theorem csq {f : ℝ → E} (hf : MemLp f 2 μ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (∫ t in a..b, ‖f t‖) ^ 2 ≤ (b - a) * I2 f := by
  have hs : uIcc a b ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hab.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb
  have h1 := (int1 hf).mono_set hs
  have h2 := (int2 hf).mono_set hs
  have h3 : ∫ t in a..b, ‖f t‖ ^ 2 ≤ I2 f :=
    intervalIntegral.integral_mono_interval ha hab.le hb (ae_of_all _ fun t => by positivity)
      (int2 hf)
  have hl : 0 < b - a := sub_pos.2 hab
  set J := ∫ t in a..b, ‖f t‖ with hJ
  have h4 : 0 ≤ ∫ t in a..b, (‖f t‖ - J / (b - a)) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _
  have h5 : ∫ t in a..b, (‖f t‖ - J / (b - a)) ^ 2 =
      (∫ t in a..b, ‖f t‖ ^ 2) - 2 * (J / (b - a)) * J + (J / (b - a)) ^ 2 * (b - a) := by
    have e : ∀ t, (‖f t‖ - J / (b - a)) ^ 2 =
        ‖f t‖ ^ 2 - 2 * (J / (b - a)) * ‖f t‖ + (J / (b - a)) ^ 2 := fun t => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (h2.sub (h1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub h2 (h1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, ← hJ]
    ring
  rw [h5] at h4
  have h6 : (J / (b - a)) * (b - a) = J := div_mul_cancel₀ _ hl.ne'
  set m := J / (b - a)
  have h8 : m ^ 2 * (b - a) = m * J := by rw [_root_.sq, mul_assoc, h6]
  have h7 : m * J ≤ I2 f := by linarith
  calc J ^ 2 = (b - a) * (m * J) := by rw [← h6]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h7 hl.le

/-- Sup bound for an `H^1` field in terms of a perturbed derivative. -/
theorem supB {σ w d v : ℝ → E} (hσ : IsH1 σ w) (hd : MemLp d 2 μ) (hv : MemLp v 2 μ) {m : ℝ}
    (hm : 0 ≤ m) (hw : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ ‖d t‖ + m * ‖v t‖ * ‖σ t‖) {N : ℝ}
    (hN : 1 ≤ N) (hNV : 4 * m ^ 2 * I2 v ≤ N) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖σ t‖ ^ 2 ≤ 8 * N * (I2 σ + I2 d) := by
  intro t ht
  have hN0 : 0 < N := by linarith
  have hNi : 0 < 1 / N := by positivity
  have hNi1 : 1 / N ≤ 1 := by rw [div_le_one hN0]; exact hN
  obtain ⟨a, ha0, hab, hat, htb⟩ : ∃ a, 0 ≤ a ∧ a + 1 / N ≤ 1 ∧ a ≤ t ∧ t ≤ a + 1 / N := by
    refine ⟨min t (1 - 1 / N), le_min ht.1 (by linarith), ?_, min_le_left _ _, ?_⟩
    · linarith [min_le_right t (1 - 1 / N)]
    · rcases le_total t (1 - 1 / N) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith [ht.2]
  set b := a + 1 / N with hb
  have hltab : a < b := by linarith
  have hba : b - a = 1 / N := by rw [hb]; ring
  have cσ := (h1Cont hσ).norm
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.2 hltab.le⟩
  obtain ⟨t1, ht1, hmax⟩ := isCompact_Icc.exists_isMaxOn hne cσ.continuousOn
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn hne cσ.continuousOn
  have hs : uIcc a b ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hltab.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha0 hab
  have hσL : IntervalIntegrable (fun t => ‖σ t‖ ^ 2) volume 0 1 :=
    (cσ.pow 2).intervalIntegrable _ _
  have hx : ‖σ t0‖ ^ 2 ≤ N * I2 σ := by
    have h1 : ∫ _t in a..b, ‖σ t0‖ ^ 2 ≤ ∫ t in a..b, ‖σ t‖ ^ 2 :=
      intervalIntegral.integral_mono_on hltab.le intervalIntegrable_const (hσL.mono_set hs)
        fun s hs => pow_le_pow_left₀ (norm_nonneg _) (hmin hs) 2
    have h2 : ∫ t in a..b, ‖σ t‖ ^ 2 ≤ I2 σ :=
      intervalIntegral.integral_mono_interval ha0 hltab.le hab
        (ae_of_all _ fun t => by positivity) hσL
    rw [intervalIntegral.integral_const, hba, smul_eq_mul] at h1
    have h3 := h1.trans h2
    rw [one_div, inv_mul_le_iff₀ hN0] at h3
    exact h3
  have hp := csq hd ha0 hltab hab
  have hr := csq hv ha0 hltab hab
  rw [hba] at hp hr
  set p := ∫ t in a..b, ‖d t‖
  set r := ∫ t in a..b, ‖v t‖
  have hp0 : 0 ≤ p := intervalIntegral.integral_nonneg hltab.le fun _ _ => norm_nonneg _
  have hr0 : 0 ≤ r := intervalIntegral.integral_nonneg hltab.le fun _ _ => norm_nonneg _
  set S := ‖σ t1‖
  have hS0 : 0 ≤ S := norm_nonneg _
  have hstep : S ≤ ‖σ t0‖ + (p + m * S * r) := by
    have h1 : ‖σ t1 - σ t0‖ ≤ ∫ t in a..b, ‖w t‖ := by
      rw [h1Sub hσ t0 t1]
      refine intervalIntegral.norm_integral_le_abs_integral_norm.trans ?_
      rw [← abs_of_nonneg (intervalIntegral.integral_nonneg hltab.le
        (f := fun t => ‖w t‖) (μ := volume) fun _ _ => norm_nonneg _)]
      refine intervalIntegral.abs_integral_mono_interval ?_ (ae_of_all _ fun t => norm_nonneg _)
        (h1Int hσ a b).norm
      rw [uIoc_of_le hltab.le]
      rcases le_total t0 t1 with h | h
      · rw [uIoc_of_le h]; exact Ioc_subset_Ioc ht0.1 ht1.2
      · rw [uIoc_of_ge h]; exact Ioc_subset_Ioc ht1.1 ht0.2
    have h2 : ∫ t in a..b, ‖w t‖ ≤ ∫ t in a..b, (‖d t‖ + m * S * ‖v t‖) := by
      refine intervalIntegral.integral_mono_on hltab.le (h1Int hσ a b).norm
        (((int1 hd).mono_set hs).add (((int1 hv).mono_set hs).const_mul _)) fun s hs' => ?_
      refine (hw s ⟨ha0.trans hs'.1, hs'.2.trans hab⟩).trans ?_
      have h3 : ‖σ s‖ ≤ S := hmax hs'
      have h4 : 0 ≤ m * ‖v s‖ := by positivity
      nlinarith
    rw [intervalIntegral.integral_add ((int1 hd).mono_set hs)
      (((int1 hv).mono_set hs).const_mul _), intervalIntegral.integral_const_mul] at h2
    have h5 : S ≤ ‖σ t0‖ + ‖σ t1 - σ t0‖ := by
      have := norm_add_le (σ t0) (σ t1 - σ t0)
      rwa [add_sub_cancel] at this
    linarith
  have hmr : m * r ≤ 1 / 2 := by
    have h1 : (m * r) ^ 2 ≤ (1 / 2) ^ 2 := by
      have h2 : m ^ 2 * r ^ 2 ≤ m ^ 2 * (1 / N * I2 v) :=
        mul_le_mul_of_nonneg_left hr (sq_nonneg _)
      have h3 : m ^ 2 * (1 / N * I2 v) ≤ 1 / 4 := by
        rw [show m ^ 2 * (1 / N * I2 v) = (m ^ 2 * I2 v) / N by ring, div_le_iff₀ hN0]
        linarith
      rw [mul_pow]; linarith
    exact le_of_sq_le_sq h1 (by norm_num)
  have hS : S ≤ 2 * (‖σ t0‖ + p) := by nlinarith
  have hS2 : S ^ 2 ≤ 8 * (‖σ t0‖ ^ 2 + p ^ 2) := by
    have h1 : S ^ 2 ≤ (2 * (‖σ t0‖ + p)) ^ 2 := pow_le_pow_left₀ hS0 hS 2
    nlinarith [sq_nonneg (‖σ t0‖ - p)]
  have hp2 : p ^ 2 ≤ N * I2 d := by
    refine hp.trans (mul_le_mul_of_nonneg_right (hNi1.trans hN) (i2nn d))
  have hfin : ‖σ t‖ ≤ S := hmax ⟨hat, htb⟩
  have := pow_le_pow_left₀ (norm_nonneg _) hfin 2
  nlinarith

theorem sup8 {σ w : ℝ → E} (hσ : IsH1 σ w) : ∀ t ∈ Icc (0 : ℝ) 1, ‖σ t‖ ^ 2 ≤ 8 * sq σ w := by
  have := supB hσ hσ.2.2.1 hσ.2.2.1 (m := 0) le_rfl (fun t _ => by simp) (N := 1) le_rfl (by simp)
  intro t ht
  have h1 := this t ht
  change ‖σ t‖ ^ 2 ≤ 8 * (I2 σ + I2 w)
  linarith

theorem sq_eq (c g : ℝ → E) : sq c g = I2 c + I2 g := rfl

theorem twoSq {x a b : ℝ} (h0 : 0 ≤ x) (h : x ≤ a + b) : x ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have := pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (a - b)]

theorem contLp {c : ℝ → E} (h : Continuous c) : MemLp c 2 μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    h.continuousOn
  refine MemLp.of_bound h.aestronglyMeasurable C ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => hC t ⟨ht.1.le, ht.2⟩)

/-- Equivalence of the covariant and the coordinate norm. -/
theorem covariant (Γ : E → E →L[ℝ] E →L[ℝ] E) (hΓ : Continuous Γ) (γ v : ℝ → E) (h : IsH1 γ v) :
    ∃ C : ℝ, ∀ σ w : ℝ → E, IsH1 σ w →
      MemLp (fun t => w t + Γ (γ t) (v t) (σ t)) 2 μ ∧
      sq σ (fun t => w t + Γ (γ t) (v t) (σ t)) ≤ C * sq σ w ∧
      sq σ w ≤ C * sq σ (fun t => w t + Γ (γ t) (v t) (σ t)) := by
  have cG : Continuous fun t => Γ (γ t) := hΓ.comp (h1Cont h)
  obtain ⟨m, hm0, hm⟩ := bdd0 (G := E →L[ℝ] E →L[ℝ] E) cG
  have hV := i2nn v
  set V := I2 v
  set N := 1 + 4 * m ^ 2 * V with hN
  have hmV : 0 ≤ m ^ 2 * V := by positivity
  have hN1 : 1 ≤ N := by rw [hN]; nlinarith
  refine ⟨3 + 16 * m ^ 2 * N * V, fun σ w hσ => ?_⟩
  set D : ℝ → E := fun t => w t + Γ (γ t) (v t) (σ t) with hD
  have hDL : MemLp D 2 μ := by
    refine hσ.2.2.1.add ?_
    have cA : Continuous fun t => (Γ (γ t)).flip (σ t) :=
      ((ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.comp cG).clm_apply (h1Cont hσ)
    exact mulLp cA h.2.2.1
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖Γ (γ t) (v t) (σ t)‖ ≤ m * ‖v t‖ * ‖σ t‖ := fun t ht =>
    ((Γ (γ t)).le_opNorm₂ (v t) (σ t)).trans (by gcongr; exact hm t ht)
  have hs8 := sup8 hσ
  have hsn : 0 ≤ sq σ w := add_nonneg (i2nn _) (i2nn _)
  have hdn : 0 ≤ sq σ D := add_nonneg (i2nn _) (i2nn _)
  have pt : ∀ (x y : ℝ → E) (R : ℝ), (∀ t ∈ Icc (0 : ℝ) 1, ‖x t‖ ≤ ‖y t‖ + m * ‖v t‖ * ‖σ t‖) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖σ t‖ ^ 2 ≤ R) →
      ∀ t ∈ Icc (0 : ℝ) 1, ‖x t‖ ^ 2 ≤ 2 * ‖y t‖ ^ 2 + (2 * m ^ 2 * R) * ‖v t‖ ^ 2 := by
    intro x y R h1 h2 t ht
    have h3 := twoSq (norm_nonneg _) (h1 t ht)
    have h4 : 0 ≤ m ^ 2 * ‖v t‖ ^ 2 := by positivity
    have h5 := mul_le_mul_of_nonneg_left (h2 t ht) h4
    nlinarith
  refine ⟨hDL, ?_, ?_⟩
  · have h1 := intBound hDL hσ.2.2.1 h.2.2.1 (pt D w (8 * sq σ w) (fun t ht =>
      (norm_add_le _ _).trans (by linarith [hb t ht])) hs8)
    have h2 := sq_eq σ D
    have h3 := sq_eq σ w
    have h4 := i2nn σ
    have h5 : m ^ 2 * V * sq σ w ≤ m ^ 2 * V * N * sq σ w := by
      have : m ^ 2 * V ≤ m ^ 2 * V * N := le_mul_of_one_le_right hmV hN1
      exact mul_le_mul_of_nonneg_right this hsn
    have h6 := i2nn w
    change I2 D ≤ 2 * I2 w + 2 * m ^ 2 * (8 * sq σ w) * V at h1
    nlinarith
  · have hw : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ≤ ‖D t‖ + m * ‖v t‖ * ‖σ t‖ := fun t ht => by
      have h1 : w t = D t - Γ (γ t) (v t) (σ t) :=
        (add_sub_cancel_right _ _).symm
      calc ‖w t‖ = ‖D t - Γ (γ t) (v t) (σ t)‖ := by rw [← h1]
        _ ≤ ‖D t‖ + ‖Γ (γ t) (v t) (σ t)‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [hb t ht]
    have hs := supB hσ hDL h.2.2.1 hm0 hw hN1 (by rw [hN]; linarith)
    have h1 := intBound hσ.2.2.1 hDL h.2.2.1 (pt w D (8 * N * sq σ D) hw hs)
    have h2 := sq_eq σ D
    have h3 := sq_eq σ w
    have h4 := i2nn σ
    have h6 := i2nn D
    change I2 w ≤ 2 * I2 D + 2 * m ^ 2 * (8 * N * sq σ D) * V at h1
    nlinarith

/-- Second order Taylor estimate on a ball. -/
theorem taylor {f : E → F} (hf : Differentiable ℝ f) {B : Set E} (hB : Convex ℝ B) {K : ℝ≥0}
    (hK : LipschitzOnWith K (fderiv ℝ f) B) {x s : E} (hx : x ∈ B) (hs : x + s ∈ B) :
    ‖f (x + s) - f x - fderiv ℝ f x s‖ ≤ K * ‖s‖ ^ 2 := by
  have hseg : segment ℝ x (x + s) ⊆ B := hB.segment_subset hx hs
  have h := (convex_segment x (x + s)).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := f)
    (φ := fderiv ℝ f x) (C := K * ‖s‖) (fun z _ => hf z) (fun z hz => ?_)
    (left_mem_segment ℝ x (x + s)) (right_mem_segment ℝ x (x + s))
  · rw [add_sub_cancel_left] at h
    calc _ ≤ _ := h
      _ = _ := by ring
  · have h1 := hK.dist_le_mul z (hseg hz) x hx
    rw [dist_eq_norm, dist_eq_norm] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.2)
    obtain ⟨θ, hθ, rfl⟩ := (segment_eq_image' ℝ x (x + s)).subset hz
    change ‖x + θ • (x + s - x) - x‖ ≤ ‖s‖
    rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hθ.2

theorem frechet (φ : E → F) (hφ : ContDiff ℝ ∞ φ) (γ v : ℝ → E) (h : IsH1 γ v) :
    ∃ C : ℝ, ∀ σ w : ℝ → E, IsH1 σ w →
      sq (fun t => fderiv ℝ φ (γ t) (σ t)) (pushDeriv φ γ v σ w) ≤ C * sq σ w ∧
      IsH1 (fun t => φ (γ t + σ t) - φ (γ t) - fderiv ℝ φ (γ t) (σ t))
        (fun t => fderiv ℝ φ (γ t + σ t) (v t + w t) - fderiv ℝ φ (γ t) (v t) -
          pushDeriv φ γ v σ w t) ∧
      (sq σ w ≤ 1 →
        sq (fun t => φ (γ t + σ t) - φ (γ t) - fderiv ℝ φ (γ t) (σ t))
          (fun t => fderiv ℝ φ (γ t + σ t) (v t + w t) - fderiv ℝ φ (γ t) (v t) -
            pushDeriv φ γ v σ w t) ≤ C * sq σ w ^ 2) := by
  have h1φ : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by exact_mod_cast le_rfl)
  have h2φ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ φ)) := h1φ.fderiv_right (by exact_mod_cast le_rfl)
  have cγ := h1Cont h
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    cγ.continuousOn
  obtain ⟨a, ha0, ha⟩ := bdd0 (G := E →L[ℝ] F) (h1φ.continuous.comp cγ)
  obtain ⟨b, hb0, hb⟩ := bdd0 (G := E →L[ℝ] E →L[ℝ] F) (h2φ.continuous.comp cγ)
  let B : Set E := Metric.closedBall 0 (R + 3)
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hBx : Convex ℝ B := convex_closedBall _ _
  obtain ⟨K1, hK1⟩ := (h1φ.contDiffOn (s := B)).exists_lipschitzOnWith (by simp) hBx hBc
  obtain ⟨K2, hK2⟩ := (h2φ.contDiffOn (s := B)).exists_lipschitzOnWith (by simp) hBx hBc
  set L : ℝ≥0 := max K1 K2
  have hL1 : LipschitzOnWith L (fderiv ℝ φ) B := hK1.weaken (le_max_left _ _)
  have hL2 : LipschitzOnWith L (fderiv ℝ (fderiv ℝ φ)) B := hK2.weaken (le_max_right _ _)
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hV := i2nn v
  set V := I2 v
  refine ⟨(3 * a ^ 2 + 16 * b ^ 2 * V) + (L : ℝ) ^ 2 * (24 + 128 * V), fun σ w hσ => ?_⟩
  have hs8 := sup8 hσ
  have hsn : 0 ≤ sq σ w := add_nonneg (i2nn _) (i2nn _)
  have hse := sq_eq σ w
  have hn1 := i2nn σ
  have hn2 := i2nn w
  have hP := push isOpen_univ hφ.contDiffOn h (fun _ => mem_univ _) hσ
  have hRem := h1Diff (h1Diff (chain isOpen_univ (hφ.of_le (by simp)).contDiffOn (h1Add h hσ)
    fun _ => mem_univ _) (chain isOpen_univ (hφ.of_le (by simp)).contDiffOn h
    fun _ => mem_univ _)) hP
  set s := sq σ w
  have nn1 : 0 ≤ (L : ℝ) ^ 2 * (24 + 128 * V) := by positivity
  have nn2 : 0 ≤ 3 * a ^ 2 + 16 * b ^ 2 * V := by positivity
  refine ⟨?_, hRem, fun hs1 => ?_⟩
  · have e1 : I2 (fun t => fderiv ℝ φ (γ t) (σ t)) ≤ a ^ 2 * I2 σ + 0 * I2 σ := by
      refine intBound (contLp (h1Cont hP)) (contLp (h1Cont hσ)) (contLp (h1Cont hσ)) fun t ht => ?_
      have := pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ φ (γ t)).le_of_opNorm_le (ha t ht) (σ t)) 2
      rw [mul_pow] at this
      linarith
    have e2 : I2 (pushDeriv φ γ v σ w) ≤ (2 * b ^ 2 * (8 * s)) * V + (2 * a ^ 2) * I2 w := by
      refine intBound hP.2.2.1 h.2.2.1 hσ.2.2.1 fun t ht => ?_
      have h3 : ‖fderiv ℝ (fderiv ℝ φ) (γ t) (v t) (σ t)‖ ≤ b * ‖v t‖ * ‖σ t‖ :=
        ((fderiv ℝ (fderiv ℝ φ) (γ t)).le_opNorm₂ (v t) (σ t)).trans (by gcongr; exact hb t ht)
      have h4 : ‖fderiv ℝ φ (γ t) (w t)‖ ≤ a * ‖w t‖ :=
        (fderiv ℝ φ (γ t)).le_of_opNorm_le (ha t ht) (w t)
      have h5 := twoSq (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add h3 h4))
      have h6 : 0 ≤ b ^ 2 * ‖v t‖ ^ 2 := by positivity
      have h7 := mul_le_mul_of_nonneg_left (hs8 t ht) h6
      change ‖_ + _‖ ^ 2 ≤ _
      nlinarith
    rw [sq_eq]
    have e3 : 0 ≤ (L : ℝ) ^ 2 * (24 + 128 * V) * s := mul_nonneg nn1 hsn
    have e4 : a ^ 2 * I2 σ ≤ a ^ 2 * s := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have e5 : a ^ 2 * I2 w ≤ a ^ 2 * s := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    nlinarith
  · have small : ∀ t ∈ Icc (0 : ℝ) 1, ‖σ t‖ ≤ 3 := fun t ht => by
      have := hs8 t ht
      nlinarith [norm_nonneg (σ t)]
    have m1 : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ B := fun t ht => by
      rw [mem_closedBall_zero_iff]; linarith [hR t ht]
    have m2 : ∀ t ∈ Icc (0 : ℝ) 1, γ t + σ t ∈ B := fun t ht => by
      rw [mem_closedBall_zero_iff]
      linarith [hR t ht, small t ht, norm_add_le (γ t) (σ t)]
    have e1 : I2 (fun t => φ (γ t + σ t) - φ (γ t) - fderiv ℝ φ (γ t) (σ t)) ≤
        ((L : ℝ) ^ 2 * (8 * s)) * I2 σ + 0 * I2 σ := by
      refine intBound (contLp (h1Cont hRem)) (contLp (h1Cont hσ)) (contLp (h1Cont hσ))
        fun t ht => ?_
      have h3 := taylor (hφ.differentiable (by simp)) hBx hL1 (m1 t ht) (m2 t ht)
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      have h5 : 0 ≤ (L : ℝ) ^ 2 * ‖σ t‖ ^ 2 := by positivity
      have h6 := mul_le_mul_of_nonneg_left (hs8 t ht) h5
      nlinarith
    have e2 : I2 (fun t => fderiv ℝ φ (γ t + σ t) (v t + w t) - fderiv ℝ φ (γ t) (v t) -
        pushDeriv φ γ v σ w t) ≤
        (2 * (L : ℝ) ^ 2 * (8 * s) ^ 2) * V + (2 * (L : ℝ) ^ 2 * (8 * s)) * I2 w := by
      refine intBound hRem.2.2.1 h.2.2.1 hσ.2.2.1 fun t ht => ?_
      have hsym : fderiv ℝ (fderiv ℝ φ) (γ t) (v t) (σ t) =
          fderiv ℝ (fderiv ℝ φ) (γ t) (σ t) (v t) :=
        ((contDiff_infty.1 hφ 2).contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
      have e : fderiv ℝ φ (γ t + σ t) (v t + w t) - fderiv ℝ φ (γ t) (v t) -
          pushDeriv φ γ v σ w t =
          (fderiv ℝ φ (γ t + σ t) - fderiv ℝ φ (γ t) -
            fderiv ℝ (fderiv ℝ φ) (γ t) (σ t)) (v t) +
          (fderiv ℝ φ (γ t + σ t) - fderiv ℝ φ (γ t)) (w t) := by
        unfold pushDeriv
        rw [hsym, map_add]
        have alg : ∀ a b c d e : F, a + b - c - (d + e) = a - c - d + (b - e) := by
          intros; abel
        exact alg _ _ _ _ _
      have h3 : ‖(fderiv ℝ φ (γ t + σ t) - fderiv ℝ φ (γ t) -
            fderiv ℝ (fderiv ℝ φ) (γ t) (σ t)) (v t)‖ ≤ (L * ‖σ t‖ ^ 2) * ‖v t‖ :=
        ContinuousLinearMap.le_of_opNorm_le _
          (taylor (h1φ.differentiable (by simp)) hBx hL2 (m1 t ht) (m2 t ht)) _
      have h4 : ‖(fderiv ℝ φ (γ t + σ t) - fderiv ℝ φ (γ t)) (w t)‖ ≤ (L * ‖σ t‖) * ‖w t‖ := by
        refine ContinuousLinearMap.le_of_opNorm_le _ ?_ _
        have := hL1.dist_le_mul _ (m2 t ht) _ (m1 t ht)
        rwa [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at this
      have h5 := twoSq (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add h3 h4))
      have h6 := hs8 t ht
      have h7 : (‖σ t‖ ^ 2) ^ 2 ≤ (8 * s) ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
      have h8 : 0 ≤ (L : ℝ) ^ 2 * ‖v t‖ ^ 2 := by positivity
      have h9 : 0 ≤ (L : ℝ) ^ 2 * ‖w t‖ ^ 2 := by positivity
      have h10 := mul_le_mul_of_nonneg_left h7 h8
      have h11 := mul_le_mul_of_nonneg_left h6 h9
      simp only [e]
      nlinarith
    rw [sq_eq]
    have e3 : 0 ≤ (3 * a ^ 2 + 16 * b ^ 2 * V) * s ^ 2 := mul_nonneg nn2 (sq_nonneg _)
    have e4 : (L : ℝ) ^ 2 * s * I2 σ ≤ (L : ℝ) ^ 2 * s * s :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e5 : (L : ℝ) ^ 2 * s * I2 w ≤ (L : ℝ) ^ 2 * s * s :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

end basic

end Work327026

open Work327026

theorem OMA.solution : type_of% @OMA.S_mo_327026.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E F _ _ _ _ _ _ O O' φ ψ hO hO' hφ hψ hm hinv γ v h hγ
    refine ⟨chain hO (hφ.of_le (by simp)) h hγ, fun σ w hσ => ⟨push hO hφ h hγ hσ, fun t => ?_⟩⟩
    have d1 : HasFDerivAt φ (fderiv ℝ φ (γ t)) (γ t) :=
      ((hφ.contDiffAt (hO.mem_nhds (hγ t))).differentiableAt (by simp)).hasFDerivAt
    have d2 : HasFDerivAt ψ (fderiv ℝ ψ (φ (γ t))) (φ (γ t)) :=
      ((hψ.contDiffAt (hO'.mem_nhds (hm (hγ t)))).differentiableAt (by simp)).hasFDerivAt
    have d3 := d2.comp (γ t) d1
    have d4 : HasFDerivAt (ψ ∘ φ) (ContinuousLinearMap.id ℝ E) (γ t) := by
      refine (hasFDerivAt_id (γ t)).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds (hγ t)] with x hx
      exact hinv x hx
    exact congrArg (fun A : E →L[ℝ] E => A (σ t)) (d3.unique d4)
  · intro E _ _ _ Γ hΓ γ v h
    exact covariant Γ hΓ γ v h
  · intro E F _ _ _ _ _ _ φ hφ γ v h
    exact frechet φ hφ γ v h
