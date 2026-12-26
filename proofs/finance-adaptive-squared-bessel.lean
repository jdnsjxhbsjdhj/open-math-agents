import OMAStatements.S_finance_adaptive_squared_bessel
import Mathlib

-- Problem: Do adaptive Brownian samples beat fixed grids for squared Bessel processes of dimension other than 1?
-- Credit: @Pampasgras (Claude Opus 5.6 via Claude Code)
-- The namespace RC (exponential inequalities for the general Ito integral) is copied from the proof of finance-rough-cev-critical-uniqueness by @asieke.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/finance-rough-cev-critical-uniqueness.lean

/-!
Answer: yes, for every dimension δ in (0, 2). The method runs a truncated Milstein scheme whose step is H c^θ at the value c, with θ slightly
below δ/2, H = n^(s-1), and c the current value cut to [a, 1], a = n^(-1-s). Below a the noise is ignored. The error is bounded in terms of the
occupation time of the scheme near 0 (section OCC), and the number of samples is at most n outside an event of tiny probability because the same
occupation time has an exponential moment. The rate obtained is q = δ/2 (1 + s/2), s = min(δ/2, 1 - δ/2)/8.
-/

section
open OMA.S_finance_adaptive_squared_bessel MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace RC

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {B : ℝ≥0 → Ω → ℝ}

lemma gauss_exp (c : ℝ) (δ : ℝ≥0) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (c*y - c^2*δ/2)) ∂(gaussianReal 0 δ) = 1 := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := δ)) c
  have hi := integrable_exp_mul_gaussianReal (μ := 0) (v := δ) c
  have e : ∀ y : ℝ, Real.exp (c*y - c^2*δ/2) = Real.exp (-(c^2*δ/2)) * Real.exp (c*y) := by
    intro y; rw [← Real.exp_add]; ring_nf
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · simp_rw [e]
    rw [integral_const_mul]
    have h' : ∫ y, Real.exp (c*y) ∂(gaussianReal 0 δ) = Real.exp (δ*c^2/2) := by
      simpa [mgf] using h
    rw [h', ← Real.exp_add]
    simp; ring
  · simp_rw [e]; exact hi.const_mul _
  · exact ae_of_all _ fun y => (Real.exp_pos _).le

lemma exp_step (hB : IsBrownianSetup P 𝓕 B) {s t : ℝ≥0} (hst : s ≤ t) (F : Ω → ℝ≥0∞)
    (hF : Measurable[𝓕 s] F) (c : Ω → ℝ) (hc : Measurable[𝓕 s] c) :
    ∫⁻ ω, F ω * ENNReal.ofReal (Real.exp (c ω * (B t ω - B s ω) - (c ω)^2*((t:ℝ)-s)/2)) ∂P
      = ∫⁻ ω, F ω ∂P := by
  have := hB.prob
  have hBm : ∀ u, Measurable (B u) := fun u => (hB.adapted u).mono (𝓕.le u) le_rfl
  set Δ : Ω → ℝ := fun ω => B t ω - B s ω with hΔ
  set Z : Ω → ℝ≥0∞ × ℝ := fun ω => (F ω, c ω) with hZ
  have hΔm : Measurable Δ := (hBm t).sub (hBm s)
  have hZs : Measurable[𝓕 s] Z := hF.prodMk hc
  have hZm : Measurable Z := hZs.mono (𝓕.le s) le_rfl
  have hind : IndepFun Δ Z P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (hB.indep s t hst) hZs.comap_le
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hΔm.aemeasurable hZm.aemeasurable).1 hind
  have hlaw : P.map Δ = gaussianReal 0 (t - s) := by
    have h := (hB.brownian.hasLaw_sub t s).map_eq
    have e : nndist t.1 s.1 = t - s := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub hst, coe_nndist, Real.dist_eq, abs_of_nonneg]
      · rfl
      · exact sub_nonneg.2 (by exact_mod_cast hst)
    rw [e] at h
    exact h
  let g : ℝ × (ℝ≥0∞ × ℝ) → ℝ≥0∞ := fun q =>
    q.2.1 * ENNReal.ofReal (Real.exp (q.2.2 * q.1 - (q.2.2)^2*((t:ℝ)-s)/2))
  have hg : Measurable g := by fun_prop
  have h1 : ∫⁻ ω, F ω * ENNReal.ofReal (Real.exp (c ω * (B t ω - B s ω) - (c ω)^2*((t:ℝ)-s)/2)) ∂P
      = ∫⁻ q, g q ∂(P.map (fun ω => (Δ ω, Z ω))) := by
    rw [lintegral_map hg (hΔm.prodMk hZm)]
  rw [h1, hmap, lintegral_prod_symm _ hg.aemeasurable, hlaw]
  have h2 : ∀ z : ℝ≥0∞ × ℝ, ∫⁻ y, g (y, z) ∂(gaussianReal 0 (t-s)) = z.1 := by
    intro z
    simp only [g]
    rw [lintegral_const_mul _ (by fun_prop)]
    have := gauss_exp z.2 (t-s)
    rw [NNReal.coe_sub hst] at this
    rw [this, mul_one]
  simp_rw [h2]
  rw [lintegral_map measurable_fst hZm]

lemma grid_exp (hB : IsBrownianSetup P 𝓕 B) (u : ℕ → ℝ≥0) (hu : Monotone u)
    (c : ℕ → Ω → ℝ) (hc : ∀ j, Measurable[𝓕 (u j)] (c j)) (N : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ j ∈ range N, (c j ω * (B (u (j+1)) ω - B (u j) ω)
      - (c j ω)^2*((u (j+1):ℝ)-u j)/2))) ∂P = 1 := by
  have := hB.prob
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← ih]
    simp_rw [sum_range_succ _ N, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine exp_step hB (hu (Nat.le_succ N)) _ ?_ _ (hc N)
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    refine Finset.measurable_sum _ fun j hj => ?_
    have hj' : j + 1 ≤ N := by simpa using hj
    have m1 : Measurable[𝓕 (u N)] (c j) := (hc j).mono (𝓕.mono (hu (by omega))) le_rfl
    have m2 : Measurable[𝓕 (u N)] (B (u (j+1))) := (hB.adapted _).mono (𝓕.mono (hu hj')) le_rfl
    have m3 : Measurable[𝓕 (u N)] (B (u j)) := (hB.adapted _).mono (𝓕.mono (hu (by omega))) le_rfl
    exact (m1.mul (m2.sub m3)).sub (((m1.pow_const 2).mul_const _).div_const _)

lemma exists_grid (S : Finset ℝ≥0) : ∃ (u : ℕ → ℝ≥0) (N : ℕ), Monotone u ∧
    (∀ j, u j ≤ S.sup id) ∧ ∀ x ∈ S, ∃ j ≤ N, u j = x := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, 0, monotone_const, by simp, by simp⟩
  | insert a S hS ih =>
    obtain ⟨u, N, hu, hb, hx⟩ := ih
    have hle : S.sup id ≤ a := Finset.sup_le fun x hx => (hS x hx).le
    have hsup : (insert a S).sup id = a := by simp [Finset.sup_insert, hle]
    refine ⟨fun j => if j ≤ N then u j else a, N+1, ?_, ?_, ?_⟩
    · intro i j hij
      dsimp only
      split_ifs with h1 h2 h2
      · exact hu hij
      · exact (hb i).trans hle
      · omega
      · exact le_rfl
    · intro j
      rw [hsup]
      dsimp only
      split_ifs
      · exact (hb j).trans hle
      · exact le_rfl
    · intro x hxS
      rcases Finset.mem_insert.1 hxS with rfl | h
      · exact ⟨N+1, le_rfl, by simp⟩
      · obtain ⟨j, hj, e⟩ := hx x h
        exact ⟨j, by omega, by simp [hj, e]⟩

lemma ind_split (u : ℕ → ℝ≥0) (hu : Monotone u) (p q : ℕ) (hpq : p ≤ q) (a s : ℝ) :
    (Set.Ioc (u p : ℝ) (u q)).indicator (fun _ => a) s
      = ∑ j ∈ Ico p q, (Set.Ioc (u j : ℝ) (u (j+1))).indicator (fun _ => a) s := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hq ih =>
    rw [Finset.sum_Ico_succ_top hq, ← ih]
    have h1 : (u p : ℝ) ≤ u q := by exact_mod_cast hu hq
    have h2 : (u q : ℝ) ≤ u (q+1) := by exact_mod_cast hu (Nat.le_succ q)
    simp only [Set.indicator, Set.mem_Ioc]
    split_ifs <;> first | (simp; done) | (exfalso; grind)

/-- Grid form of an elementary integrand, and its exponential inequality. -/
lemma simple_exp (hB : IsBrownianSetup P 𝓕 B) (V : SimpleProcess 𝓕) :
    ∃ q : Ω → ℝ, Measurable q ∧ (∀ ω, 0 ≤ q ω) ∧
      (∀ ω, ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((V.val s ω)^2) = ENNReal.ofReal (q ω)) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (V.integ B ω - q ω / 2)) ∂P = 1 := by
  obtain ⟨u, N, hu, -, hx⟩ := exists_grid (univ.image V.l ∪ univ.image V.r)
  have hl : ∀ i, ∃ j ≤ N, u j = V.l i := fun i => hx _ (by simp)
  have hr : ∀ i, ∃ j ≤ N, u j = V.r i := fun i => hx _ (by simp)
  choose p hpN hp using hl
  choose q' hqN hq' using hr
  -- make p ≤ q
  let q : Fin V.n → ℕ := fun i => max (p i) (q' i)
  have hq : ∀ i, u (q i) = V.r i := by
    intro i
    rcases le_total (p i) (q' i) with h | h
    · simp [q, h, hq']
    · have h1 : u (q' i) ≤ u (p i) := hu h
      have h2 := V.le i
      simp only [q, max_eq_left h]
      rw [hq', hp] at h1
      rw [hp]
      exact le_antisymm h2 h1
  have hpq : ∀ i, p i ≤ q i := fun i => le_max_left _ _
  have hqN' : ∀ i, q i ≤ N := fun i => max_le (hpN i) (hqN i)
  let c : ℕ → Ω → ℝ := fun j ω => ∑ i, if p i ≤ j ∧ j < q i then V.coef i ω else 0
  have hc : ∀ j, Measurable[𝓕 (u j)] (c j) := by
    intro j
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : p i ≤ j ∧ j < q i
    · simp only [h, and_self, if_true]
      refine (V.meas i).mono (𝓕.mono ?_) le_rfl
      rw [← hp]; exact hu h.1
    · simp only [h, if_false]; exact measurable_const
  have hsw : ∀ (g : ℕ → ℝ) (ω : Ω), ∑ j ∈ range N, c j ω * g j
      = ∑ i, V.coef i ω * ∑ j ∈ Ico (p i) (q i), g j := by
    intro g ω
    simp only [c, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    have : Ico (p i) (q i) = (range N).filter (fun j => p i ≤ j ∧ j < q i) := by
      ext j; simp only [mem_Ico, mem_filter, mem_range]
      have := hqN' i
      constructor <;> intro h <;> omega
    rw [this, sum_filter]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  have hint : ∀ ω, V.integ B ω = ∑ j ∈ range N, c j ω * (B (u (j+1)) ω - B (u j) ω) := by
    intro ω
    rw [hsw]
    unfold SimpleProcess.integ
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_Ico_sub (fun j => B (u j) ω) (hpq i), hq, hp]
  have hval : ∀ s ω, V.val s ω
      = ∑ j ∈ range N, (Set.Ioc (u j : ℝ) (u (j+1))).indicator (fun _ => c j ω) s := by
    intro s ω
    have h1 : ∀ j, (Set.Ioc (u j : ℝ) (u (j+1))).indicator (fun _ => c j ω) s
        = c j ω * (Set.Ioc (u j : ℝ) (u (j+1))).indicator (fun _ => (1:ℝ)) s := by
      intro j; simp only [Set.indicator]; split_ifs <;> simp
    simp_rw [h1]
    rw [hsw]
    unfold SimpleProcess.val
    refine sum_congr rfl fun i _ => ?_
    rw [← ind_split u hu _ _ (hpq i), hp, hq]
    simp only [Set.indicator]; split_ifs <;> simp
  have hsq : ∀ s ω, (V.val s ω)^2
      = ∑ j ∈ range N, (Set.Ioc (u j : ℝ) (u (j+1))).indicator (fun _ => (c j ω)^2) s := by
    intro s ω
    rw [hval, sq, sum_mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_eq_single_of_mem j hj]
    · simp only [Set.indicator]; split_ifs <;> simp [sq]
    · intro k _ hkj
      simp only [Set.indicator, Set.mem_Ioc]
      split_ifs with h1 h2 <;> try simp
      exfalso
      rcases lt_or_gt_of_ne hkj with h | h
      · have : (u (k+1) : ℝ) ≤ u j := by exact_mod_cast hu h
        linarith [h1.1, h2.2]
      · have : (u (j+1) : ℝ) ≤ u k := by exact_mod_cast hu h
        linarith [h1.2, h2.1]
  refine ⟨fun ω => ∑ j ∈ range N, (c j ω)^2*((u (j+1):ℝ)-u j), ?_, ?_, ?_, ?_⟩
  · refine Finset.measurable_sum _ fun j _ => ?_
    exact (((hc j).mono (𝓕.le _) le_rfl).pow_const 2).mul_const _
  · intro ω
    refine sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sub_nonneg.2 ?_)
    exact_mod_cast hu (Nat.le_succ j)
  · intro ω
    simp_rw [hsq]
    have h0 : ∀ s, ENNReal.ofReal (∑ j ∈ range N,
        (Set.Ioc (u j : ℝ) (u (j+1))).indicator (fun _ => (c j ω)^2) s)
        = ∑ j ∈ range N, (Set.Ioc (u j : ℝ) (u (j+1))).indicator
          (fun _ => ENNReal.ofReal ((c j ω)^2)) s := by
      intro s
      rw [ENNReal.ofReal_sum_of_nonneg]
      · refine sum_congr rfl fun j _ => ?_
        simp only [Set.indicator]; split_ifs <;> simp
      · intro j _; exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
    simp_rw [h0]
    rw [lintegral_finsetSum _ (fun j _ => measurable_const.indicator measurableSet_Ioc),
      ENNReal.ofReal_sum_of_nonneg]
    · refine sum_congr rfl fun j _ => ?_
      rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        lintegral_const, Set.inter_eq_left.2, ENNReal.ofReal_mul (sq_nonneg _)]
      · simp
      · intro s hs
        exact lt_of_le_of_lt (u j).2 hs.1
    · intro j _
      refine mul_nonneg (sq_nonneg _) (sub_nonneg.2 ?_)
      exact_mod_cast hu (Nat.le_succ j)
  · rw [← grid_exp hB u hu c hc N]
    refine lintegral_congr fun ω => ?_
    rw [hint, sum_sub_distrib, sum_div]


/-! ### General Itô integrals -/

/-- Squared `L²(0,∞)` size. -/
noncomputable def qv (G : ℝ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((G s ω)^2)

lemma val_meas (V : SimpleProcess 𝓕) : Measurable (Function.uncurry V.val) := by
  unfold SimpleProcess.val Function.uncurry
  refine Finset.measurable_sum _ fun i _ => ?_
  have h : (fun a : ℝ × Ω => (Set.Ioc (V.l i : ℝ) (V.r i)).indicator (fun _ => V.coef i a.2) a.1)
      = (Prod.fst ⁻¹' (Set.Ioc (V.l i : ℝ) (V.r i))).indicator (fun a : ℝ × Ω => V.coef i a.2) := by
    ext a; simp [Set.indicator]
  rw [h]
  exact (((V.meas i).mono (𝓕.le _) le_rfl).comp measurable_snd).indicator
    (measurable_fst measurableSet_Ioc)

lemma val_meas' (V : SimpleProcess 𝓕) (ω : Ω) : Measurable (fun s => V.val s ω) :=
  (val_meas V).comp (measurable_id.prodMk measurable_const)

lemma integ_meas (hB : IsBrownianSetup P 𝓕 B) (V : SimpleProcess 𝓕) :
    Measurable (V.integ B) := by
  unfold SimpleProcess.integ
  refine Finset.measurable_sum _ fun i _ => ?_
  exact ((V.meas i).mono (𝓕.le _) le_rfl).mul
    (((hB.adapted _).mono (𝓕.le _) le_rfl).sub ((hB.adapted _).mono (𝓕.le _) le_rfl))

/-- Multiplication of an elementary integrand by a sufficiently early random factor. -/
def smulF (V : SimpleProcess 𝓕) (η : Ω → ℝ) (h : ∀ i, Measurable[𝓕 (V.l i)] η) :
    SimpleProcess 𝓕 where
  n := V.n
  l := V.l
  r := V.r
  le := V.le
  coef := fun i ω => η ω * V.coef i ω
  meas := fun i => (h i).mul (V.meas i)

lemma smulF_val (V : SimpleProcess 𝓕) (η : Ω → ℝ) (h) (s ω) :
    (smulF V η h).val s ω = η ω * V.val s ω := by
  simp only [smulF, SimpleProcess.val, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Set.indicator]; split_ifs <;> simp

lemma smulF_integ (V : SimpleProcess 𝓕) (η : Ω → ℝ) (h) (ω) :
    (smulF V η h).integ B ω = η ω * V.integ B ω := by
  simp only [smulF, SimpleProcess.integ, mul_sum]
  exact sum_congr rfl fun i _ => by ring

def addS (V W : SimpleProcess 𝓕) : SimpleProcess 𝓕 where
  n := V.n + W.n
  l := Fin.append V.l W.l
  r := Fin.append V.r W.r
  le := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using V.le i
    · simpa using W.le i
  coef := Fin.append V.coef W.coef
  meas := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left]; exact V.meas i
    · rw [Fin.append_right, Fin.append_right]; exact W.meas i

lemma addS_val (V W : SimpleProcess 𝓕) (s ω) : (addS V W).val s ω = V.val s ω + W.val s ω := by
  change ∑ i : Fin (V.n + W.n), (Set.Ioc ((Fin.append V.l W.l i : ℝ≥0) : ℝ)
    ((Fin.append V.r W.r i : ℝ≥0) : ℝ)).indicator (fun _ => Fin.append V.coef W.coef i ω) s = _
  rw [Fin.sum_univ_add]
  simp [SimpleProcess.val]

lemma addS_integ (V W : SimpleProcess 𝓕) (ω) :
    (addS V W).integ B ω = V.integ B ω + W.integ B ω := by
  change ∑ i : Fin (V.n + W.n), Fin.append V.coef W.coef i ω *
    (B (Fin.append V.r W.r i) ω - B (Fin.append V.l W.l i) ω) = _
  rw [Fin.sum_univ_add]
  simp [SimpleProcess.integ]

lemma ofReal_sq_add (x y : ℝ) :
    ENNReal.ofReal ((x+y)^2) ≤ 2 * ENNReal.ofReal (x^2) + 2 * ENNReal.ofReal (y^2) := by
  have h2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x-y)])

lemma lint_sq_add {f g : ℝ → ℝ} (hf : Measurable f) :
    ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((f s + g s)^2)
      ≤ 2 * (∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((f s)^2))
        + 2 * (∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((g s)^2)) := by
  rw [← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp),
    ← lintegral_add_left (by fun_prop)]
  exact lintegral_mono fun s => ofReal_sq_add _ _

lemma ito_seq {G : ℝ → Ω → ℝ} {I : Ω → ℝ} (hI : IsItoIntegral P 𝓕 B G I) :
    ∃ V : ℕ → SimpleProcess 𝓕, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (((V n).val s ω - G s ω) ^ 2)
        < ENNReal.ofReal ((1/2)^n) ∧ |(V n).integ B ω - I ω| < (1/2)^n := by
  have h := fun n : ℕ => hI (ENNReal.ofReal ((1/2)^n)) (by simp)
  choose V h1 h2 using h
  have hs : ∑' n : ℕ, ENNReal.ofReal ((1/2 : ℝ)^n) ≠ ⊤ :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_ofReal_ne_top
  have a1 := ae_eventually_notMem (ne_top_of_le_ne_top hs (ENNReal.tsum_le_tsum h1))
  have a2 := ae_eventually_notMem (ne_top_of_le_ne_top hs (ENNReal.tsum_le_tsum h2))
  refine ⟨V, ?_⟩
  filter_upwards [a1, a2] with ω w1 w2
  filter_upwards [w1, w2] with n n1 n2
  simp only [Set.mem_ofPred_eq, not_le] at n1 n2
  exact ⟨n1, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 n2⟩

lemma ito_exp (hB : IsBrownianSetup P 𝓕 B) {G : ℝ → Ω → ℝ} {I : Ω → ℝ}
    (hG : ∀ ω, Measurable fun s => G s ω) (hI : IsItoIntegral P 𝓕 B G I)
    {E : Set Ω} (hE : MeasurableSet E) (q : Ω → ℝ) (hq0 : ∀ ω ∈ E, 0 ≤ q ω)
    (hq : ∀ ω ∈ E, qv G ω ≤ ENNReal.ofReal (q ω)) :
    ∫⁻ ω in E, ENNReal.ofReal (Real.exp (I ω - q ω)) ∂P ≤ 1 := by
  obtain ⟨V, hV⟩ := ito_seq hI
  choose Q hQm hQ0 hQ hQe using fun n => simple_exp hB (V n)
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (Real.exp ((V n).integ B ω - Q n ω / 2))
  have hfm : ∀ n, Measurable (f n) := fun n =>
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((integ_meas hB (V n)).sub ((hQm n).div_const _)))
  have key : ∀ᵐ ω ∂(P.restrict E), ENNReal.ofReal (Real.exp (I ω - q ω))
      ≤ liminf (fun n => f n ω) atTop := by
    rw [ae_restrict_iff' hE]
    filter_upwards [hV] with ω hω hωE
    have hpow : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (I ω - q ω - 2*(1/2)^n)))
        atTop (𝓝 (ENNReal.ofReal (Real.exp (I ω - q ω)))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ?_)
      simpa using tendsto_const_nhds.sub (hpow.const_mul 2)
    rw [← hlim.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [hω] with n hn
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 : ENNReal.ofReal (Q n ω) ≤ ENNReal.ofReal (2*(1/2)^n + 2 * q ω) := by
      rw [← hQ]
      have e : ∀ s, (V n).val s ω = ((V n).val s ω - G s ω) + G s ω := fun s => by ring
      calc ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal (((V n).val s ω)^2)
          = ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal ((((V n).val s ω - G s ω) + G s ω)^2) := by
            simp
        _ ≤ _ := lint_sq_add ((val_meas' (V n) ω).sub (hG ω))
        _ ≤ 2 * ENNReal.ofReal ((1/2)^n) + 2 * ENNReal.ofReal (q ω) := by
            gcongr
            · exact hn.1.le
            · exact hq ω hωE
        _ = _ := by
            have h2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by simp
            rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (by positivity) (by linarith [hq0 ω hωE])]
    have h2 := (ENNReal.ofReal_le_ofReal_iff
      (by have := hq0 ω hωE; positivity)).1 h1
    have h3 := (abs_lt.1 hn.2).1
    have : (0:ℝ) < (1/2)^n := by positivity
    linarith
  calc ∫⁻ ω in E, ENNReal.ofReal (Real.exp (I ω - q ω)) ∂P
      ≤ ∫⁻ ω in E, liminf (fun n => f n ω) atTop ∂P := lintegral_mono_ae key
    _ ≤ liminf (fun n => ∫⁻ ω in E, f n ω ∂P) atTop := lintegral_liminf_le hfm
    _ ≤ liminf (fun _ : ℕ => (1:ℝ≥0∞)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
        exact (setLIntegral_le_lintegral _ _).trans (hQe n).le
    _ = 1 := by simp

lemma ito_smul {G : ℝ → Ω → ℝ} {I : Ω → ℝ} (a : ℝ) (hI : IsItoIntegral P 𝓕 B G I) :
    IsItoIntegral P 𝓕 B (fun s ω => a * G s ω) (fun ω => a * I ω) := by
  intro ε hε
  set K : ℝ≥0∞ := ENNReal.ofReal (a^2) + ENNReal.ofReal |a| + 1 with hK
  have hK1 : 1 ≤ K := le_add_self
  have hKt : K ≠ ⊤ := by simp [hK]
  have hK0 : K ≠ 0 := (zero_lt_one.trans_le hK1).ne'
  obtain ⟨V, h1, h2⟩ := hI (ε / K) (ENNReal.div_pos hε.ne' hKt)
  have hle : ε / K ≤ ε := ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' hK1)
  refine ⟨smulF V (fun _ => a) (fun _ => measurable_const), ?_, ?_⟩
  · refine (measure_mono ?_).trans (h1.trans hle)
    intro ω hω
    simp only [Set.mem_ofPred_eq, smulF_val] at hω ⊢
    refine ENNReal.div_le_of_le_mul (hω.trans ?_)
    have e : ∀ s, ENNReal.ofReal ((a * V.val s ω - a * G s ω)^2)
        = ENNReal.ofReal (a^2) * ENNReal.ofReal ((V.val s ω - G s ω)^2) := fun s => by
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]; ring_nf
    simp_rw [e]
    rw [lintegral_const_mul' _ _ (by simp), mul_comm]
    gcongr
    rw [hK, add_assoc]; exact le_self_add
  · refine (measure_mono ?_).trans (h2.trans hle)
    intro ω hω
    simp only [Set.mem_ofPred_eq, smulF_integ] at hω ⊢
    refine ENNReal.div_le_of_le_mul (hω.trans ?_)
    rw [← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
    gcongr
    rw [hK, add_comm (ENNReal.ofReal (a^2)), add_assoc]; exact le_self_add

lemma ito_add {G G' : ℝ → Ω → ℝ} {I I' : Ω → ℝ} (hG : ∀ ω, Measurable fun s => G s ω)
    (hI : IsItoIntegral P 𝓕 B G I) (hI' : IsItoIntegral P 𝓕 B G' I') :
    IsItoIntegral P 𝓕 B (fun s ω => G s ω + G' s ω) (fun ω => I ω + I' ω) := by
  intro ε hε
  by_cases hεt : ε = ⊤
  · obtain ⟨V, -, -⟩ := hI 1 one_pos
    exact ⟨V, by simp [hεt], by simp [hεt]⟩
  have h4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨V, h1, h2⟩ := hI (ε/4) h4
  obtain ⟨W, h1', h2'⟩ := hI' (ε/4) h4
  have hquarter : ε/4 + ε/4 + (ε/4 + ε/4) = ε := by
    have : ε/4 = ε/2/2 := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc,
        ← ENNReal.mul_inv (by simp) (by simp)]
      norm_num
    rw [this, ENNReal.add_halves, ENNReal.add_halves]
  have hhalf : ε/4 + ε/4 ≤ ε := by
    calc ε/4 + ε/4 ≤ ε/4 + ε/4 + (ε/4 + ε/4) := le_self_add
      _ = ε := hquarter
  have h4t : ε/4 ≠ ⊤ := (ENNReal.div_lt_top hεt (by simp)).ne
  refine ⟨addS V W, ?_, ?_⟩
  · refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add h1 h1').trans hhalf))
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, addS_val] at hω ⊢
    by_contra hcon
    push Not at hcon
    have h5 : ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal
        ((V.val s ω + W.val s ω - (G s ω + G' s ω))^2) < ε := by
      calc _ = ∫⁻ s in Set.Ioi (0:ℝ), ENNReal.ofReal
            (((V.val s ω - G s ω) + (W.val s ω - G' s ω))^2) := by
            refine lintegral_congr fun s => ?_
            ring_nf
        _ ≤ _ := lint_sq_add ((val_meas' V ω).sub (hG ω))
        _ < (ε/4 + ε/4) + (ε/4 + ε/4) := by
            rw [two_mul, two_mul]
            exact ENNReal.add_lt_add (ENNReal.add_lt_add hcon.1 hcon.1)
              (ENNReal.add_lt_add hcon.2 hcon.2)
        _ = ε := hquarter
    exact absurd hω (not_le.2 h5)
  · refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add h2 h2').trans hhalf))
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, addS_integ] at hω ⊢
    by_contra hcon
    push Not at hcon
    have h5 : ENNReal.ofReal |V.integ B ω + W.integ B ω - (I ω + I' ω)| < ε := by
      calc _ ≤ ENNReal.ofReal (|V.integ B ω - I ω| + |W.integ B ω - I' ω|) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have := abs_add_le (V.integ B ω - I ω) (W.integ B ω - I' ω)
            refine le_trans (le_of_eq ?_) this
            ring_nf
        _ = _ := ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
        _ < ε/4 + ε/4 := ENNReal.add_lt_add hcon.1 hcon.2
        _ ≤ ε := hhalf
    exact absurd hω (not_le.2 h5)

lemma ito_abs_exp (hB : IsBrownianSetup P 𝓕 B) {G : ℝ → Ω → ℝ} {I : Ω → ℝ}
    (hG : ∀ ω, Measurable fun s => G s ω) (hI : IsItoIntegral P 𝓕 B G I)
    {E : Set Ω} (hE : MeasurableSet E) {w : ℝ} (hw : 0 < w)
    (hq : ∀ ω ∈ E, qv G ω ≤ ENNReal.ofReal (w^2)) (hIm : AEMeasurable I P) :
    ∫⁻ ω in E, ENNReal.ofReal (Real.exp (|I ω| / w)) ∂P ≤ ENNReal.ofReal (2 * Real.exp 1) := by
  have one : ∀ a : ℝ, a^2 = (1/w)^2 →
      ∫⁻ ω in E, ENNReal.ofReal (Real.exp (a * I ω)) ∂P ≤ ENNReal.ofReal (Real.exp 1) := by
    intro a ha
    have h := ito_exp hB (fun ω => (hG ω).const_mul a) (ito_smul a hI) hE (fun _ => 1)
      (fun _ _ => zero_le_one) (by
        intro ω hω
        have e : ∀ s, ENNReal.ofReal ((a * G s ω)^2)
            = ENNReal.ofReal (a^2) * ENNReal.ofReal ((G s ω)^2) := fun s => by
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]; ring_nf
        unfold qv
        simp_rw [e]
        rw [lintegral_const_mul' _ _ (by simp)]
        calc _ ≤ ENNReal.ofReal (a^2) * ENNReal.ofReal (w^2) := by gcongr; exact hq ω hω
          _ = ENNReal.ofReal 1 := by
            rw [← ENNReal.ofReal_mul (sq_nonneg _), ha]; congr 1; field_simp)
    have e : ∀ ω, ENNReal.ofReal (Real.exp (a * I ω))
        = ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (a * I ω - 1)) := fun ω => by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
    simp_rw [e]
    rw [lintegral_const_mul' _ _ (by simp)]
    calc _ ≤ ENNReal.ofReal (Real.exp 1) * 1 := by gcongr
      _ = _ := mul_one _
  calc ∫⁻ ω in E, ENNReal.ofReal (Real.exp (|I ω| / w)) ∂P
      ≤ ∫⁻ ω in E, (ENNReal.ofReal (Real.exp ((1/w) * I ω))
          + ENNReal.ofReal (Real.exp ((-(1/w)) * I ω))) ∂P := by
        refine lintegral_mono fun ω => ?_
        rcases abs_cases (I ω) with ⟨h, -⟩ | ⟨h, -⟩
        · rw [h]
          refine le_trans (le_of_eq ?_) le_self_add
          congr 2; ring
        · rw [h]
          refine le_trans (le_of_eq ?_) le_add_self
          congr 2; ring
    _ = _ + _ := lintegral_add_left' (by
        exact (ENNReal.measurable_ofReal.comp Real.measurable_exp).comp_aemeasurable
          (hIm.restrict.const_mul _)) _
    _ ≤ ENNReal.ofReal (Real.exp 1) + ENNReal.ofReal (Real.exp 1) :=
        add_le_add (one _ rfl) (one _ (by ring))
    _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

lemma ito_simple (V : SimpleProcess 𝓕) : IsItoIntegral P 𝓕 B V.val (V.integ B) := by
  intro ε hε
  exact ⟨V, by simp [hε.ne'], by simp [hε.ne']⟩


/-! ### Existence for continuous adapted integrands -/

lemma dq_meas (V : SimpleProcess 𝓕) {G : ℝ → Ω → ℝ} (hG : Measurable (Function.uncurry G)) :
    Measurable fun ω => ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((V.val s ω - G s ω) ^ 2) := by
  have h : Measurable fun a : ℝ × Ω => ENNReal.ofReal ((V.val a.1 a.2 - G a.1 a.2) ^ 2) :=
    ENNReal.measurable_ofReal.comp (((val_meas V).sub hG).pow_const 2)
  exact h.lintegral_prod_left'

lemma small_prob [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε)
    {δ : ℝ≥0∞} (hδ : 0 < δ) : ∀ᶠ n in atTop, P {ω | ε ≤ f n ω} ≤ δ := by
  have h1 : Tendsto (fun n => P {ω | ε ≤ f n ω}) atTop (𝓝 (P ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
      (fun n => measurableSet_le measurable_const (hf n)) ?_
    filter_upwards [h] with ω hω
    filter_upwards [hω.eventually_lt_const hε] with n hn
    simp [hn]
  rw [measure_empty] at h1
  exact (h1.eventually_lt_const hδ).mono fun n hn => hn.le

lemma ito_of_seq (hB : IsBrownianSetup P 𝓕 B) (V : ℕ → SimpleProcess 𝓕) {G : ℝ → Ω → ℝ}
    (hG : Measurable (Function.uncurry G)) {I : Ω → ℝ} (hI : Measurable I)
    (h1 : ∀ᵐ ω ∂P, Tendsto (fun n => ∫⁻ s in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (((V n).val s ω - G s ω) ^ 2)) atTop (𝓝 0))
    (h2 : ∀ᵐ ω ∂P, Tendsto (fun n => (V n).integ B ω) atTop (𝓝 (I ω))) :
    IsItoIntegral P 𝓕 B G I := by
  have := hB.prob
  intro ε hε
  have a1 := small_prob (fun n => dq_meas (V n) hG) h1 hε hε
  have a2 := small_prob (P := P) (f := fun n ω => ENNReal.ofReal |(V n).integ B ω - I ω|)
    (fun n => ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((integ_meas hB (V n)).sub hI))) (by
      filter_upwards [h2] with ω hω
      have h3 : Tendsto (fun n => |(V n).integ B ω - I ω|) atTop (𝓝 0) := by
        have := (hω.sub_const (I ω)).abs
        simpa using this
      have h4 := (ENNReal.continuous_ofReal.tendsto 0).comp h3
      rw [ENNReal.ofReal_zero] at h4
      exact h4) hε hε
  obtain ⟨n, n1, n2⟩ := (a1.and a2).exists
  exact ⟨V n, n1, n2⟩

lemma ito_exists (hB : IsBrownianSetup P 𝓕 B) (V : ℕ → SimpleProcess 𝓕) {G : ℝ → Ω → ℝ}
    (hG : Measurable (Function.uncurry G))
    (h1 : ∀ᵐ ω ∂P, Tendsto (fun n => ∫⁻ s in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (((V n).val s ω - G s ω) ^ 2)) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂P, ∃ l, Tendsto (fun n => (V (ns n)).integ B ω) atTop (𝓝 l) := by
  have := hB.prob
  have hG' : ∀ ω, Measurable fun s => G s ω := fun ω =>
    hG.comp (measurable_id.prodMk measurable_const)
  set d : ℕ → Ω → ℝ≥0∞ := fun n ω => ∫⁻ s in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (((V n).val s ω - G s ω) ^ 2) with hd
  have hdm : ∀ n, Measurable (d n) := fun n => dq_meas (V n) hG
  obtain ⟨ns, hns, hP⟩ := extraction_forall_of_eventually
    (P := fun k n => P {ω | ENNReal.ofReal (((1/4 : ℝ)^k)^2/64) ≤ d n ω} ≤ ENNReal.ofReal ((1/2)^k))
    (fun k => small_prob hdm h1 (by simp) (by simp))
  refine ⟨ns, hns, ?_⟩
  -- increments
  let U : ℕ → SimpleProcess 𝓕 := fun k =>
    addS (V (ns (k+1))) (smulF (V (ns k)) (fun _ => -1) (fun _ => measurable_const))
  have hUv : ∀ k s ω, (U k).val s ω = (V (ns (k+1))).val s ω - (V (ns k)).val s ω := by
    intro k s ω; simp only [U, addS_val, smulF_val]; ring
  have hUi : ∀ k ω, (U k).integ B ω = (V (ns (k+1))).integ B ω - (V (ns k)).integ B ω := by
    intro k ω; simp only [U, addS_integ, smulF_integ]; ring
  have hs1 : Summable fun k : ℕ => (1/2 : ℝ)^k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have b1 : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ {ω | ENNReal.ofReal (((1/4 : ℝ)^k)^2/64) ≤ d (ns k) ω} :=
    ae_eventually_notMem (ne_top_of_le_ne_top hs1.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hP))
  let E : ℕ → Set Ω := fun k => {ω | qv (U k).val ω ≤ ENNReal.ofReal (((1/4 : ℝ)^k)^2)}
  have hEm : ∀ k, MeasurableSet (E k) := by
    intro k
    have h : Measurable (qv (U k).val) := by
      have h : Measurable fun a : ℝ × Ω => ENNReal.ofReal (((U k).val a.1 a.2) ^ 2) :=
        ENNReal.measurable_ofReal.comp ((val_meas (U k)).pow_const 2)
      exact h.lintegral_prod_left'
    exact measurableSet_le h measurable_const
  have b2 : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∈ E k := by
    filter_upwards [b1] with ω hω
    filter_upwards [hω, (tendsto_add_atTop_nat 1).eventually hω] with k k1 k2
    simp only [Set.mem_ofPred_eq, not_le] at k1 k2
    change qv (U k).val ω ≤ _
    have e : qv (U k).val ω = ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal
        ((((V (ns (k+1))).val s ω - G s ω) + -((V (ns k)).val s ω - G s ω))^2) := by
      unfold qv
      refine lintegral_congr fun s => ?_
      rw [hUv]; ring_nf
    rw [e]
    refine (lint_sq_add ((val_meas' _ ω).sub (hG' ω))).trans ?_
    simp only [neg_sq]
    have h2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    calc _ ≤ 2 * ENNReal.ofReal (((1/4 : ℝ)^(k+1))^2/64) + 2 * ENNReal.ofReal (((1/4 : ℝ)^k)^2/64) := by
          gcongr
          exact k2.le
      _ = ENNReal.ofReal (2 * (((1/4 : ℝ)^(k+1))^2/64) + 2 * (((1/4 : ℝ)^k)^2/64)) := by
          rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [pow_succ (1/4 : ℝ) k]
          nlinarith [sq_nonneg ((1/4 : ℝ)^k)]
  have b3 : ∀ k, P (E k ∩ {ω | (1/2 : ℝ)^k ≤ |(U k).integ B ω|})
      ≤ ENNReal.ofReal (2 * Real.exp 1 * (1/2)^k) := by
    intro k
    have h := ito_abs_exp hB (fun ω => val_meas' (U k) ω) (ito_simple (U k)) (hEm k)
      (w := (1/4 : ℝ)^k) (by positivity) (fun ω hω => hω) (integ_meas hB _).aemeasurable
    have hm : MeasurableSet {ω | (1/2 : ℝ)^k ≤ |(U k).integ B ω|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp (integ_meas hB _))
    have h3 : ENNReal.ofReal (2^k) * P (E k ∩ {ω | (1/2 : ℝ)^k ≤ |(U k).integ B ω|})
        ≤ ENNReal.ofReal (2 * Real.exp 1) := by
      refine le_trans ?_ h
      rw [← setLIntegral_const]
      refine (setLIntegral_mono' ((hEm k).inter hm) fun ω hω => ?_).trans
        (lintegral_mono_set Set.inter_subset_left)
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : (2:ℝ)^k ≤ |(U k).integ B ω| / (1/4)^k := by
        rw [le_div_iff₀ (by positivity)]
        refine le_trans (le_of_eq ?_) hω.2
        rw [← mul_pow]; norm_num
      linarith [Real.add_one_le_exp (|(U k).integ B ω| / (1/4)^k)]
    have h2 : (0:ℝ) < 2^k := by positivity
    have h6 : P (E k ∩ {ω | (1/2 : ℝ)^k ≤ |(U k).integ B ω|})
        = ENNReal.ofReal ((1/2)^k) * (ENNReal.ofReal (2^k)
          * P (E k ∩ {ω | (1/2 : ℝ)^k ≤ |(U k).integ B ω|})) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      norm_num
    rw [h6]
    calc _ ≤ ENNReal.ofReal ((1/2)^k) * ENNReal.ofReal (2 * Real.exp 1) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
  have b4 := ae_eventually_notMem (ne_top_of_le_ne_top
    ((hs1.mul_left (2 * Real.exp 1)).tsum_ofReal_ne_top) (ENNReal.tsum_le_tsum b3))
  filter_upwards [b2, b4] with ω w1 w2
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist ?_)
  refine Summable.of_norm_bounded_eventually_nat hs1 ?_
  filter_upwards [w1, w2] with k k1 k2
  have : |(U k).integ B ω| < (1/2 : ℝ)^k := by
    by_contra hcon
    exact k2 ⟨k1, not_lt.1 hcon⟩
  rw [Real.norm_of_nonneg dist_nonneg, dist_comm, Real.dist_eq, ← hUi]
  exact this.le

/-- Riemann approximations of `1_(σ,ρ] H`. -/
noncomputable def riem (H : ℝ≥0 → Ω → ℝ) (hH : ∀ t, Measurable[𝓕 t] (H t)) (σ δ : ℝ≥0) (n : ℕ) :
    SimpleProcess 𝓕 where
  n := n
  l := fun i => σ + i * δ
  r := fun i => σ + (i+1) * δ
  le := fun i => by gcongr; exact le_self_add
  coef := fun i => H (σ + i * δ)
  meas := fun i => hH _

lemma riem_val (H : ℝ≥0 → Ω → ℝ) (hH : ∀ t, Measurable[𝓕 t] (H t)) (σ δ : ℝ≥0) (n : ℕ)
    (s : ℝ) (ω : Ω) :
    (s ∉ Set.Ioc (σ : ℝ) (σ + n * δ) → (riem (𝓕 := 𝓕) H hH σ δ n).val s ω = 0) ∧
    (s ∈ Set.Ioc (σ : ℝ) (σ + n * δ) → ∃ r : ℝ≥0, σ ≤ r ∧ (r : ℝ) < s ∧ s ≤ r + δ ∧
      (riem (𝓕 := 𝓕) H hH σ δ n).val s ω = H r ω) := by
  let u : ℕ → ℝ≥0 := fun j => σ + j * δ
  have hu : Monotone u := fun i j hij => by
    simp only [u]; gcongr
  have e : (riem (𝓕 := 𝓕) H hH σ δ n).val s ω
      = ∑ j ∈ range n, (Set.Ioc (u j : ℝ) (u (j+1))).indicator (fun _ => H (u j) ω) s := by
    rw [Finset.sum_range]
    change ∑ i : Fin n, _ = _
    refine sum_congr rfl fun i _ => ?_
    simp [riem, u]
  have h1 := ind_split u hu 0 n (Nat.zero_le _) 1 s
  rw [Nat.Ico_zero_eq_range] at h1
  have hu0 : (u 0 : ℝ) = σ := by simp [u]
  have hun : (u n : ℝ) = σ + n * δ := by simp [u]
  rw [hu0, hun] at h1
  constructor
  · intro hs
    rw [Set.indicator_of_notMem hs] at h1
    rw [e]
    refine sum_eq_zero fun j hj => ?_
    have h2 := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) s)).1 h1.symm j hj
    by_contra hcon
    have h3 := Set.mem_of_indicator_ne_zero hcon
    rw [Set.indicator_of_mem h3] at h2
    exact one_ne_zero h2
  · intro hs
    rw [Set.indicator_of_mem hs] at h1
    obtain ⟨j, hj, hj'⟩ := exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
    have h3 := Set.mem_of_indicator_ne_zero hj'
    refine ⟨u j, by simp [u], h3.1, ?_, ?_⟩
    · refine h3.2.trans (le_of_eq ?_)
      simp [u]; ring
    · rw [e, sum_eq_single_of_mem j hj, Set.indicator_of_mem h3]
      intro k _ hkj
      refine Set.indicator_of_notMem ?_ _
      intro h2
      rcases lt_or_gt_of_ne hkj with h | h
      · have : (u (k+1) : ℝ) ≤ u j := by exact_mod_cast hu h
        linarith [h3.1, h2.2]
      · have : (u (j+1) : ℝ) ≤ u k := by exact_mod_cast hu h
        linarith [h3.2, h2.1]

/-- `1_(σ,ρ] H` as an integrand on the real line. -/
noncomputable def stepG (H : ℝ≥0 → Ω → ℝ) (σ ρ : ℝ≥0) (s : ℝ) (ω : Ω) : ℝ :=
  (Set.Ioc (σ : ℝ) ρ).indicator (fun s => H s.toNNReal ω) s

lemma H_joint (H : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun t => H t ω)
    (hm : ∀ t, Measurable (H t)) : Measurable fun a : ℝ × Ω => H a.1.toNNReal a.2 := by
  have h : Measurable (Function.uncurry H) :=
    measurable_uncurry_of_continuous_of_measurable hc hm
  exact h.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

lemma stepG_meas (H : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun t => H t ω)
    (hm : ∀ t, Measurable (H t)) (σ ρ : ℝ≥0) : Measurable (Function.uncurry (stepG H σ ρ)) := by
  have e : Function.uncurry (stepG H σ ρ) = (Prod.fst ⁻¹' (Set.Ioc (σ:ℝ) ρ)).indicator
      (fun a : ℝ × Ω => H a.1.toNNReal a.2) := by
    ext a; simp [stepG, Set.indicator, Function.uncurry]
  rw [e]
  exact (H_joint H hc hm).indicator (measurable_fst measurableSet_Ioc)

lemma step_ito (hB : IsBrownianSetup P 𝓕 B) (H : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous fun t => H t ω) (hH : ∀ t, Measurable[𝓕 t] (H t))
    {σ ρ : ℝ≥0} (hσρ : σ ≤ ρ) :
    ∃ I : Ω → ℝ, Measurable[𝓕 ρ] I ∧ ∀ η : Ω → ℝ, Measurable[𝓕 σ] η →
      IsItoIntegral P 𝓕 B (fun s ω => η ω * stepG H σ ρ s ω) (fun ω => η ω * I ω) := by
  have := hB.prob
  have hm : ∀ t, Measurable (H t) := fun t => (hH t).mono (𝓕.le t) le_rfl
  let V : ℕ → SimpleProcess 𝓕 := fun n => riem H hH σ ((ρ - σ) / (n+1)) (n+1)
  have hend : ∀ n : ℕ, (σ : ℝ) + ((n+1 : ℕ) : ℝ) * (((ρ - σ) / (n+1) : ℝ≥0) : ℝ) = ρ := by
    intro n
    rw [NNReal.coe_div, NNReal.coe_sub hσρ]
    push_cast
    field_simp
    ring
  -- L² convergence
  have hconv : ∀ ω, Tendsto (fun n => ∫⁻ s in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (((V n).val s ω - stepG H σ ρ s ω) ^ 2)) atTop (𝓝 0) := by
    intro ω
    obtain ⟨M, hM⟩ : ∃ M, ∀ t ∈ Set.Icc σ ρ, |H t ω| ≤ M := by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := σ) (b := ρ)).exists_bound_of_continuousOn
        (hc ω).continuousOn
      exact ⟨M, fun t ht => hM t ht⟩
    have hz : ∫⁻ s in Set.Ioi (0 : ℝ), (0 : ℝ≥0∞) = 0 := by simp
    rw [← hz]
    refine tendsto_lintegral_of_dominated_convergence
      ((Set.Ioc (σ:ℝ) ρ).indicator fun _ => ENNReal.ofReal ((2*M)^2)) ?_ ?_ ?_ ?_
    · intro n
      exact ENNReal.measurable_ofReal.comp (((val_meas' (V n) ω).sub
        ((stepG_meas H hc hm σ ρ).comp (measurable_id.prodMk measurable_const))).pow_const 2)
    · intro n
      refine ae_of_all _ fun s => ?_
      have hr := riem_val (𝓕 := 𝓕) H hH σ ((ρ - σ) / (n+1)) (n+1) s ω
      rw [hend n] at hr
      by_cases hs : s ∈ Set.Ioc (σ:ℝ) ρ
      · obtain ⟨r, r1, r2, r3, r4⟩ := hr.2 hs
        simp only [stepG, Set.indicator_of_mem hs, V]
        rw [r4]
        refine ENNReal.ofReal_le_ofReal ?_
        have s0 : (0:ℝ) ≤ s := σ.2.trans hs.1.le
        have h1 := hM r ⟨r1, by exact_mod_cast (r2.le.trans hs.2)⟩
        have h2 := hM s.toNNReal ⟨by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s s0]; exact hs.1.le,
          by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s s0]; exact hs.2⟩
        rw [← sq_abs]
        have h3 := abs_sub (H r ω) (H s.toNNReal ω)
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      · simp only [stepG, Set.indicator_of_notMem hs, V]
        rw [hr.1 hs]; simp
    · rw [lintegral_indicator measurableSet_Ioc, lintegral_const]
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
      rw [Measure.restrict_restrict measurableSet_Ioc, Measure.restrict_apply_univ]
      exact ((measure_mono Set.inter_subset_left).trans_lt (by simp)).ne
    · refine ae_of_all _ fun s => ?_
      by_cases hs : s ∈ Set.Ioc (σ:ℝ) ρ
      · have s0 : (0:ℝ) ≤ s := σ.2.trans hs.1.le
        have hr := fun n : ℕ => by
          have hr := riem_val (𝓕 := 𝓕) H hH σ ((ρ - σ) / (n+1)) (n+1) s ω
          rw [hend n] at hr
          exact hr.2 hs
        choose r r1 r2 r3 r4 using hr
        have hδ : Tendsto (fun n : ℕ => (((ρ - σ) / (n+1) : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
          have := tendsto_const_div_atTop_nhds_zero_nat (((ρ - σ : ℝ≥0)) : ℝ)
          have := (tendsto_add_atTop_iff_nat 1).2 this
          refine this.congr fun n => ?_
          push_cast; rfl
        have hrt : Tendsto r atTop (𝓝 s.toNNReal) := by
          rw [← NNReal.tendsto_coe, Real.coe_toNNReal s s0]
          have : Tendsto (fun n : ℕ => s - (((ρ - σ) / (n+1) : ℝ≥0) : ℝ)) atTop (𝓝 s) := by
            simpa using tendsto_const_nhds.sub hδ
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le this tendsto_const_nhds
            (fun n => by have := r3 n; simp only; linarith) (fun n => (r2 n).le)
        have h5 := (((hc ω).tendsto s.toNNReal).comp hrt).sub_const (H s.toNNReal ω)
        have h6 := (h5.pow 2)
        simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h6
        have h7 := (ENNReal.continuous_ofReal.tendsto 0).comp h6
        rw [ENNReal.ofReal_zero] at h7
        refine h7.congr fun n => ?_
        simp only [Function.comp, stepG, Set.indicator_of_mem hs, V]
        rw [r4]
      · refine tendsto_const_nhds.congr fun n => ?_
        have hr := riem_val (𝓕 := 𝓕) H hH σ ((ρ - σ) / (n+1)) (n+1) s ω
        rw [hend n] at hr
        simp only [stepG, Set.indicator_of_notMem hs, V]
        rw [hr.1 hs]; simp
  have hGm := stepG_meas H hc hm σ ρ
  obtain ⟨ns, hns, hl⟩ := ito_exists hB V hGm (ae_of_all _ hconv)
  set A : Set Ω := {ω | ∃ l, Tendsto (fun n => (V (ns n)).integ B ω) atTop (𝓝 l)} with hA
  have hA0 : P Aᶜ = 0 := hl
  have hAm : MeasurableSet[𝓕 ρ] A := by
    have := 𝓕.mono (show (0:ℝ≥0) ≤ ρ from ρ.2) _ (hB.complete _ hA0)
    simpa using this.compl
  have hAt : ∀ ω, ∃ l, Tendsto (fun n => A.indicator ((V (ns n)).integ B) ω) atTop (𝓝 l) := by
    intro ω
    by_cases h : ω ∈ A
    · obtain ⟨l, hl⟩ := h
      exact ⟨l, by simpa [Set.indicator_of_mem (show ω ∈ A from ⟨l, hl⟩)] using hl⟩
    · exact ⟨0, by simp [Set.indicator_of_notMem h]⟩
  choose I hI using hAt
  have hVm : ∀ n, Measurable[𝓕 ρ] ((V n).integ B) := by
    intro n
    unfold SimpleProcess.integ
    refine Finset.measurable_sum _ fun i _ => ?_
    have hle : (V n).r i ≤ ρ := by
      have h1 : ((V n).r i : ℝ) ≤ ρ := by
        rw [← hend n]
        simp only [V, riem, NNReal.coe_add, NNReal.coe_mul]
        have : ((i : ℕ) : ℝ) + 1 ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast i.2
        gcongr
        simpa using this
      exact_mod_cast h1
    have hle' := (V n).le i
    exact (((V n).meas i).mono (𝓕.mono (hle'.trans hle)) le_rfl).mul
      (((hB.adapted _).mono (𝓕.mono hle) le_rfl).sub
        ((hB.adapted _).mono (𝓕.mono (hle'.trans hle)) le_rfl))
  have hIm : Measurable[𝓕 ρ] I := by
    refine @measurable_of_tendsto_metrizable _ _ (𝓕 ρ) _ _ _ _ _ _
      (fun n => (hVm (ns n)).indicator hAm) ?_
    exact tendsto_pi_nhds.2 hI
  have hIlim : ∀ᵐ ω ∂P, Tendsto (fun n => (V (ns n)).integ B ω) atTop (𝓝 (I ω)) := by
    filter_upwards [hl] with ω hω
    simpa [Set.indicator_of_mem (show ω ∈ A from hω)] using hI ω
  refine ⟨I, hIm, fun η hη => ?_⟩
  have hηm : Measurable η := hη.mono (𝓕.le σ) le_rfl
  have hηl : ∀ n i, Measurable[𝓕 ((V n).l i)] η := fun n i =>
    hη.mono (𝓕.mono (by simp only [V, riem]; exact le_self_add)) le_rfl
  refine ito_of_seq hB (fun n => smulF (V (ns n)) η (hηl _)) ?_
    (hηm.mul (hIm.mono (𝓕.le ρ) le_rfl)) ?_ ?_
  · exact (hηm.comp measurable_snd).mul hGm
  · refine ae_of_all _ fun ω => ?_
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((η ω)^2))
      ((hconv ω).comp hns.tendsto_atTop) (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    simp only [Function.comp]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun s => ?_
    rw [smulF_val, ← ENNReal.ofReal_mul (sq_nonneg _)]; ring_nf
  · filter_upwards [hIlim] with ω hω
    simp only [smulF_integ]
    exact hω.const_mul _



end RC
end

section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace SB

/-! ### The scheme -/

/-- Parameters: dimension `δ`, floor `a`, step scale `H`, exponent `θ`, cap `K`. -/
structure Par where
  δ : ℝ
  a : ℝ
  H : ℝ
  θ : ℝ
  K : ℝ

/-- The value `z` cut to `[a, 1]`. -/
noncomputable def Par.c (p : Par) (z : ℝ) : ℝ := min (max z p.a) 1

/-- The step size at the value `z`. -/
noncomputable def Par.h (p : Par) (z : ℝ) : ℝ := p.H * p.c z ^ p.θ

/-- The weight `c(z)^(-θ) ≥ 1`. -/
noncomputable def Par.g (p : Par) (z : ℝ) : ℝ := p.c z ^ (-p.θ)

/-- The step size in fine steps of length `1/L`. -/
noncomputable def Par.r (p : Par) (L : ℕ) (z : ℝ) : ℕ := max 1 ⌊p.h z * L⌋₊

/-- `M = a^(1-θ)/H`: for `z ≥ a` one has `h z ≤ z / M`. -/
noncomputable def Par.M (p : Par) : ℝ := p.a ^ (1 - p.θ) / p.H

open Classical in
/-- The diffusion coefficient of the scheme, `b` being the increment of `W` since the last sample. -/
noncomputable def Par.al (p : Par) (z b : ℝ) : ℝ := if z ≤ p.a then 0 else √z + b

open Classical in
/-- The value of the scheme at time `t` after the last sample. -/
noncomputable def Par.Y (p : Par) (z t b : ℝ) : ℝ :=
  if z ≤ p.a then z + p.δ * t else (√z + b) ^ 2 + (p.δ - 1) * t

/-- A state: index of the last sample on the fine grid, value there, value of `W` there. -/
abbrev St := ℕ × ℝ × ℝ

/-- Index of the next sample. -/
noncomputable def Par.nxt (p : Par) (L : ℕ) (s : St) : ℕ := min (s.1 + p.r L s.2.1) L

/-- The state after the next sample, at which the value `v` of `W` was observed. -/
noncomputable def Par.upd (p : Par) (L : ℕ) (s : St) (v : ℝ) : St :=
  (p.nxt L s, max (p.Y s.2.1 (((p.nxt L s - s.1 : ℕ) : ℝ) / L) (v - s.2.2)) 0, v)

open Classical in
/-- The state at the fine time `i`, along the path `w` (`w i` is `W (i/L)`). -/
noncomputable def Par.st (p : Par) (L : ℕ) (x : ℝ) (w : ℕ → ℝ) : ℕ → St
  | 0 => (0, x, 0)
  | i + 1 => if i + 1 = p.nxt L (p.st L x w i) then p.upd L (p.st L x w i) (w (i + 1))
      else p.st L x w i

open Classical in
/-- The number of samples (not counting time `0`) up to the fine time `i`. -/
noncomputable def Par.N (p : Par) (L : ℕ) (x : ℝ) (w : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => p.N L x w i + if i + 1 = p.nxt L (p.st L x w i) then 1 else 0

/-- Time since the last sample. -/
noncomputable def Par.tm (p : Par) (L : ℕ) (x : ℝ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((i - (p.st L x w i).1 : ℕ) : ℝ) / L

/-- Increment of `W` since the last sample. -/
noncomputable def Par.inc (p : Par) (L : ℕ) (x : ℝ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  w i - (p.st L x w i).2.2

/-- Value at the last sample. -/
noncomputable def Par.Z (p : Par) (L : ℕ) (x : ℝ) (w : ℕ → ℝ) (i : ℕ) : ℝ := (p.st L x w i).2.1

/-- The value of the scheme at the fine time `i`. -/
noncomputable def Par.Yp (p : Par) (L : ℕ) (x : ℝ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  p.Y (p.Z L x w i) (p.tm L x w i) (p.inc L x w i)

/-- The coefficient of the scheme on the fine step from `i` to `i + 1`. -/
noncomputable def Par.alp (p : Par) (L : ℕ) (x : ℝ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  p.al (p.Z L x w i) (p.inc L x w i)

/-- The next value, before the cut at `0` in a possible reset. -/
noncomputable def Par.Yn (p : Par) (L : ℕ) (x : ℝ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  p.Y (p.Z L x w i) (p.tm L x w i + 1 / L) (p.inc L x w i + (w (i + 1) - w i))

/-- The Brownian increment `b` is small for the value `z`. -/
def Par.Good (p : Par) (z b : ℝ) : Prop := z ≤ p.a ∨ |b| ≤ √z / 4

/-- No large increment and no large value up to the fine time `i`. -/
def Par.Alive (p : Par) (L : ℕ) (x : ℝ) (w : ℕ → ℝ) : ℕ → Prop
  | 0 => True
  | i + 1 => p.Alive L x w i ∧ p.Good (p.Z L x w i) (p.inc L x w i + (w (i + 1) - w i)) ∧
      p.Z L x w (i + 1) ≤ p.K

/-- The occupation functional. -/
noncomputable def Par.A (p : Par) (L : ℕ) (x : ℝ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ l ∈ range i, 1 / (L : ℝ) * p.g (p.Z L x w l)

/-- Standing assumptions on the parameters. -/
structure Par.Ok (p : Par) (x : ℝ) : Prop where
  δ0 : 0 < p.δ
  δ2 : p.δ < 2
  θ0 : 0 < p.θ
  θδ : 2 * p.θ < p.δ
  a0 : 0 < p.a
  a1 : p.a ≤ 1 / 2
  H0 : 0 < p.H
  H1 : p.H ≤ 1
  M1 : 32 ≤ p.M
  M2 : 8 / (p.δ - 2 * p.θ) ≤ p.M
  x0 : 0 < x
  xK : x ≤ p.K

/-! ### The driving noise -/

/-- `ξ i` is centred Gaussian with variance `1/L`, independent of `𝓖 i`, and known at time `i + 1`. -/
structure Noise {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) (𝓖 : ℕ → MeasurableSpace Ω)
    (L : ℕ) (ξ : ℕ → Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  le : ∀ i, 𝓖 i ≤ m
  mono : Monotone 𝓖
  meas : ∀ i, Measurable[𝓖 (i + 1)] (ξ i)
  indep : ∀ i, Indep (MeasurableSpace.comap (ξ i) inferInstance) (𝓖 i) P
  law : ∀ i, P.map (ξ i) = gaussianReal 0 (1 / (L : ℝ≥0))

/-- The path with increments `ξ`. -/
def pth {Ω : Type*} (ξ : ℕ → Ω → ℝ) (ω : Ω) (i : ℕ) : ℝ := ∑ l ∈ range i, ξ l ω

/-- The one-step remainder of the squared Bessel equation on the fine grid. -/
noncomputable def rem {Ω : Type*} (δ : ℝ) (L : ℕ) (ξ X : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  X (i + 1) ω - X i ω - δ / L - 2 * √(X i ω) * ξ i ω

/-- `X` is the squared Bessel process on the fine grid: second moments at most `C`, and one-step remainders that are
centred given the past and have second moment at most `C L^(-3/2)`. -/
structure Coupled {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) (𝓖 : ℕ → MeasurableSpace Ω)
    (δ x : ℝ) (L : ℕ) (C : ℝ) (ξ X : ℕ → Ω → ℝ) : Prop where
  C0 : 0 ≤ C
  meas : ∀ i, Measurable[𝓖 i] (X i)
  nonneg : ∀ i ω, 0 ≤ X i ω
  init : ∀ᵐ ω ∂P, X 0 ω = x
  sq_int : ∀ i ≤ L, Integrable (fun ω => X i ω ^ 2) P
  sq_le : ∀ i ≤ L, ∫ ω, X i ω ^ 2 ∂P ≤ C
  rem_int : ∀ i < L, Integrable (fun ω => rem δ L ξ X i ω ^ 2) P
  rem_le : ∀ i < L, ∫ ω, rem δ L ξ X i ω ^ 2 ∂P ≤ C * (1 / (L : ℝ)) ^ (3 / 2 : ℝ)
  rem_zero : ∀ i < L, ∀ ζ : Ω → ℝ, Measurable[𝓖 i] ζ → (∃ c, ∀ ω, |ζ ω| ≤ c) →
    ∫ ω, ζ ω * rem δ L ξ X i ω ∂P = 0

/-! ### Shared lemmas -/

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : ℕ → MeasurableSpace Ω}
  {L : ℕ} {ξ : ℕ → Ω → ℝ}

/-- Freezing: given the past, `ξ i` is a fresh Gaussian variable. -/
lemma freeze_lintegral (hN : Noise P 𝓖 L ξ) {E : Type*} [MeasurableSpace E] (i : ℕ) (U : Ω → E)
    (hU : Measurable[𝓖 i] U) (F : E × ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (U ω, ξ i ω) ∂P = ∫⁻ ω, ∫⁻ y, F (U ω, y) ∂(gaussianReal 0 (1 / (L : ℝ≥0))) ∂P := by
  have := hN.prob
  have hξ : Measurable (ξ i) := (hN.meas i).mono (hN.le _) le_rfl
  have hUm : Measurable U := hU.mono (hN.le i) le_rfl
  have hind : IndepFun U (ξ i) P := by
    rw [IndepFun_iff_Indep]
    exact (indep_of_indep_of_le_right (hN.indep i) hU.comap_le).symm
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hUm.aemeasurable hξ.aemeasurable).1 hind
  rw [← lintegral_map (f := F) (g := fun ω => (U ω, ξ i ω)) hF (hUm.prodMk hξ), hmap,
    lintegral_prod _ hF.aemeasurable, hN.law i, lintegral_map (hF.lintegral_prod_right') hUm]

lemma pth_zero (ω : Ω) : pth ξ ω 0 = 0 := by simp [pth]

lemma pth_succ (ω : Ω) (i : ℕ) : pth ξ ω (i + 1) = pth ξ ω i + ξ i ω := by
  simp [pth, sum_range_succ]

lemma pth_meas (hN : Noise P 𝓖 L ξ) (i : ℕ) : Measurable[𝓖 i] fun ω => pth ξ ω i := by
  unfold pth
  refine Finset.measurable_sum _ fun l hl => ?_
  exact (hN.meas l).mono (hN.mono (by simpa using hl)) le_rfl

section Meas

variable (p : Par) (L : ℕ) (x : ℝ)

lemma c_meas : Measurable p.c := by unfold Par.c; fun_prop
lemma h_meas : Measurable p.h := ((c_meas p).pow_const _).const_mul _
lemma g_meas : Measurable p.g := (c_meas p).pow_const _
lemma r_meas : Measurable (p.r L) :=
  measurable_const.max (Nat.measurable_floor.comp ((h_meas p).mul_const _))

lemma al_meas : Measurable fun q : ℝ × ℝ => p.al q.1 q.2 := by
  unfold Par.al
  exact Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const
    (by fun_prop)

lemma Y_meas : Measurable fun q : ℝ × ℝ × ℝ => p.Y q.1 q.2.1 q.2.2 := by
  unfold Par.Y
  exact Measurable.ite (measurableSet_le measurable_fst measurable_const) (by fun_prop)
    (by fun_prop)

lemma nxt_meas : Measurable (p.nxt L) := by
  unfold Par.nxt
  exact (measurable_fst.add ((r_meas p L).comp (measurable_fst.comp measurable_snd))).min
    measurable_const

lemma upd_meas : Measurable fun q : St × ℝ => p.upd L q.1 q.2 := by
  have h1 : Measurable fun q : St × ℝ => p.nxt L q.1 := (nxt_meas p L).comp measurable_fst
  have h2 : Measurable fun q : St × ℝ => (((p.nxt L q.1 - q.1.1 : ℕ) : ℝ) / L) :=
    ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp
      (h1.sub (measurable_fst.comp measurable_fst))).div_const _
  refine h1.prodMk (Measurable.prodMk (Measurable.max ?_ measurable_const) measurable_snd)
  exact (Y_meas p).comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
    (h2.prodMk (measurable_snd.sub (measurable_snd.comp (measurable_snd.comp measurable_fst)))))

end Meas

lemma st_meas (hN : Noise P 𝓖 L ξ) (p : Par) (x : ℝ) (i : ℕ) :
    Measurable[𝓖 i] fun ω => p.st L x (pth ξ ω) i := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have h1 : Measurable[𝓖 (i + 1)] fun ω => p.st L x (pth ξ ω) i :=
      ih.mono (hN.mono (Nat.le_succ i)) le_rfl
    have h2 : MeasurableSet[𝓖 (i + 1)] {ω | i + 1 = p.nxt L (p.st L x (pth ξ ω) i)} :=
      ((nxt_meas p L).comp h1) (measurableSet_singleton (i + 1)) |> fun h => by
        convert h using 1; ext ω; simp [eq_comm]
    simp only [Par.st]
    exact Measurable.ite h2 ((upd_meas p L).comp (h1.prodMk (pth_meas hN (i + 1)))) h1

lemma Z_meas (hN : Noise P 𝓖 L ξ) (p : Par) (x : ℝ) (i : ℕ) :
    Measurable[𝓖 i] fun ω => p.Z L x (pth ξ ω) i :=
  (measurable_fst.comp measurable_snd).comp (st_meas hN p x i)

lemma inc_meas (hN : Noise P 𝓖 L ξ) (p : Par) (x : ℝ) (i : ℕ) :
    Measurable[𝓖 i] fun ω => p.inc L x (pth ξ ω) i :=
  (pth_meas hN i).sub ((measurable_snd.comp measurable_snd).comp (st_meas hN p x i))

lemma tm_meas (hN : Noise P 𝓖 L ξ) (p : Par) (x : ℝ) (i : ℕ) :
    Measurable[𝓖 i] fun ω => p.tm L x (pth ξ ω) i :=
  (((measurable_from_top (f := fun n : ℕ => ((i - n : ℕ) : ℝ))).comp measurable_fst).comp
    (st_meas hN p x i)).div_const _

lemma Yp_meas (hN : Noise P 𝓖 L ξ) (p : Par) (x : ℝ) (i : ℕ) :
    Measurable[𝓖 i] fun ω => p.Yp L x (pth ξ ω) i :=
  (Y_meas p).comp ((Z_meas hN p x i).prodMk ((tm_meas hN p x i).prodMk (inc_meas hN p x i)))

lemma alp_meas (hN : Noise P 𝓖 L ξ) (p : Par) (x : ℝ) (i : ℕ) :
    Measurable[𝓖 i] fun ω => p.alp L x (pth ξ ω) i :=
  (al_meas p).comp ((Z_meas hN p x i).prodMk (inc_meas hN p x i))

lemma A_meas (hN : Noise P 𝓖 L ξ) (p : Par) (x : ℝ) (i : ℕ) :
    Measurable[𝓖 i] fun ω => p.A L x (pth ξ ω) i := by
  unfold Par.A
  refine Finset.measurable_sum _ fun l hl => ?_
  exact (((g_meas p).comp (Z_meas hN p x l)).const_mul _).mono
    (hN.mono (by have := mem_range.1 hl; omega)) le_rfl

lemma good_meas (p : Par) : MeasurableSet {q : ℝ × ℝ | p.Good q.1 q.2} := by
  have h1 : MeasurableSet {q : ℝ × ℝ | q.1 ≤ p.a} := measurableSet_le measurable_fst measurable_const
  have h2 : MeasurableSet {q : ℝ × ℝ | |q.2| ≤ √q.1 / 4} := by
    refine measurableSet_le (f := fun q : ℝ × ℝ => |q.2|) (g := fun q : ℝ × ℝ => √q.1 / 4) ?_ ?_
    · exact continuous_abs.measurable.comp measurable_snd
    · exact (Real.continuous_sqrt.measurable.comp measurable_fst).div_const _
  exact h1.union h2

lemma alive_meas (hN : Noise P 𝓖 L ξ) (p : Par) (x : ℝ) (i : ℕ) :
    MeasurableSet[𝓖 i] {ω | p.Alive L x (pth ξ ω) i} := by
  induction i with
  | zero => simp [Par.Alive]
  | succ i ih =>
    have hm := hN.mono (Nat.le_succ i)
    have h1 : Measurable[𝓖 (i + 1)] fun ω => (p.Z L x (pth ξ ω) i,
        p.inc L x (pth ξ ω) i + (pth ξ ω (i + 1) - pth ξ ω i)) :=
      ((Z_meas hN p x i).mono hm le_rfl).prodMk (((inc_meas hN p x i).mono hm le_rfl).add
        ((pth_meas hN (i + 1)).sub ((pth_meas hN i).mono hm le_rfl)))
    exact (hm _ ih).inter ((h1 (good_meas p)).inter
      ((Z_meas hN p x (i + 1)) measurableSet_Iic))

/-! ### Pathwise facts -/

section Path

variable {p : Par} {x : ℝ} {w : ℕ → ℝ}

/-- One fine step of the value, before a possible cut. -/
lemma Yn_eq (p : Par) (L : ℕ) (x : ℝ) (w : ℕ → ℝ) (i : ℕ) :
    p.Yn L x w i = p.Yp L x w i + (if p.Z L x w i ≤ p.a then p.δ / L else
      2 * p.alp L x w i * (w (i + 1) - w i) + (w (i + 1) - w i) ^ 2 + (p.δ - 1) / L) := by
  unfold Par.Yn Par.Yp Par.alp Par.Y Par.al
  split_ifs <;> ring

lemma st_inv (hL : 0 < L) (i : ℕ) (hi : i ≤ L) :
    (p.st L x w i).1 ≤ i ∧ (i < L → i < p.nxt L (p.st L x w i)) := by
  have hr : ∀ z, 1 ≤ p.r L z := fun z => le_max_left _ _
  induction i with
  | zero =>
    refine ⟨le_rfl, fun h => ?_⟩
    have := hr (p.st L x w 0).2.1
    simp only [Par.nxt, Par.st] at *
    omega
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h2 := h2 (by omega)
    simp only [Par.st]
    split_ifs with h
    · refine ⟨h.symm.le.trans le_rfl |> fun h' => by simpa [Par.upd] using h', fun h3 => ?_⟩
      have := hr (p.upd L (p.st L x w i) (w (i + 1))).2.1
      have e : (p.upd L (p.st L x w i) (w (i + 1))).1 = i + 1 := by simp [Par.upd, ← h]
      unfold Par.nxt
      rw [e]
      omega
    · exact ⟨by omega, fun _ => by omega⟩

end Path

end SB
end

section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace SB

/-! ### BASE (orchestrator): deterministic and pathwise facts -/
section Base
variable {p : Par} {x : ℝ} {L : ℕ} {w : ℕ → ℝ} {z t b : ℝ} {i : ℕ}

lemma c_mem (h : p.Ok x) (z : ℝ) : p.a ≤ p.c z ∧ p.c z ≤ 1 := by
  unfold Par.c
  have := h.a1
  exact ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
lemma M_pos (h : p.Ok x) : 0 < p.M := by linarith [h.M1]
lemma h_pos (h : p.Ok x) (z : ℝ) : 0 < p.h z := by
  have := (c_mem h z).1
  exact mul_pos h.H0 (Real.rpow_pos_of_pos (by linarith [h.a0]) _)
lemma h_le_one (h : p.Ok x) (z : ℝ) : p.h z ≤ 1 := by
  have h1 := c_mem h z
  have h2 : p.c z ^ p.θ ≤ 1 := Real.rpow_le_one (by linarith [h.a0]) h1.2 h.θ0.le
  have h3 : 0 ≤ p.c z ^ p.θ := Real.rpow_nonneg (by linarith [h.a0]) _
  unfold Par.h
  nlinarith [h.H0, h.H1]
lemma h_ge (h : p.Ok x) (z : ℝ) : p.H * p.a ^ p.θ ≤ p.h z := by
  have h1 := c_mem h z
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h.a0.le h1.1 h.θ0.le) h.H0.le
lemma h_le_div (h : p.Ok x) (hz : p.a ≤ z) : p.h z ≤ z / p.M := by
  have ha := h.a0
  have hz0 : 0 < z := by linarith
  have h1 := c_mem h z
  have hc0 : 0 < p.c z := by linarith
  have hcz : p.c z ≤ z := by unfold Par.c; rw [max_eq_left hz]; exact min_le_left _ _
  have hθ : p.θ < 1 := by linarith [h.θδ, h.δ2]
  have e1 : p.c z ^ p.θ * p.c z ^ (1 - p.θ) = p.c z := by
    rw [← Real.rpow_add hc0]; simp
  have e2 : p.a ^ (1 - p.θ) ≤ p.c z ^ (1 - p.θ) := Real.rpow_le_rpow ha.le h1.1 (by linarith)
  have e3 : 0 < p.c z ^ p.θ := Real.rpow_pos_of_pos hc0 _
  have e4 : 0 < p.a ^ (1 - p.θ) := Real.rpow_pos_of_pos ha _
  have hH := h.H0
  unfold Par.h Par.M
  rw [div_div_eq_mul_div, le_div_iff₀ e4]
  have : p.c z ^ p.θ * p.a ^ (1 - p.θ) ≤ z :=
    (mul_le_mul_of_nonneg_left e2 e3.le).trans (e1.le.trans hcz)
  nlinarith
lemma h_small (h : p.Ok x) (hz : z ≤ p.a) : p.h z = p.a / p.M := by
  have ha := h.a0
  have hc : p.c z = p.a := by
    unfold Par.c; rw [max_eq_right hz]; exact min_eq_left (by linarith [h.a1])
  have e1 : p.a ^ p.θ * p.a ^ (1 - p.θ) = p.a := by rw [← Real.rpow_add ha]; simp
  have e4 : 0 < p.a ^ (1 - p.θ) := Real.rpow_pos_of_pos ha _
  unfold Par.h Par.M
  rw [hc, div_div_eq_mul_div, eq_div_iff e4.ne']
  linear_combination p.H * e1
lemma g_ge_one (h : p.Ok x) (z : ℝ) : 1 ≤ p.g z := by
  have h1 := c_mem h z
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [h.a0]) h1.2 (by linarith [h.θ0])
lemma g_le (h : p.Ok x) (z : ℝ) : p.g z ≤ p.a ^ (-p.θ) := by
  have h1 := c_mem h z
  exact Real.rpow_le_rpow_of_nonpos h.a0 h1.1 (by linarith [h.θ0])
lemma h_mul_g (h : p.Ok x) (z : ℝ) : p.h z * p.g z = p.H := by
  have h1 := c_mem h z
  have hc0 : 0 < p.c z := by linarith [h.a0]
  unfold Par.h Par.g
  rw [mul_assoc, ← Real.rpow_add hc0]; simp
/-- big values: the coefficient and the value are comparable with `z`. -/
lemma det_big (h : p.Ok x) (hz : p.a < z) (hg : p.Good z b) (t0 : 0 ≤ t) (ht : t ≤ p.h z) :
    3 / 4 * √z ≤ p.al z b ∧ p.al z b ≤ 5 / 4 * √z ∧ z / 2 ≤ p.Y z t b ∧ p.Y z t b ≤ 2 * z ∧
      p.Y z t b = p.al z b ^ 2 + (p.δ - 1) * t := by
  have ha := h.a0
  have hz0 : 0 < z := by linarith
  have hb : |b| ≤ √z / 4 := by
    rcases hg with hg | hg
    · exact absurd hg (not_le.2 hz)
    · exact hg
  have hb' := abs_le.1 hb
  have hs : 0 < √z := Real.sqrt_pos.2 hz0
  have hsq : √z ^ 2 = z := Real.sq_sqrt hz0.le
  have hth : t ≤ z / 32 := by
    refine ht.trans ((h_le_div h hz.le).trans ?_)
    exact div_le_div_of_nonneg_left hz0.le (by norm_num) h.M1
  have e1 : p.al z b = √z + b := by unfold Par.al; rw [if_neg (not_le.2 hz)]
  have e2 : p.Y z t b = (√z + b) ^ 2 + (p.δ - 1) * t := by
    unfold Par.Y; rw [if_neg (not_le.2 hz)]
  have l1 : 3 / 4 * √z ≤ √z + b := by linarith
  have l2 : √z + b ≤ 5 / 4 * √z := by linarith
  have q1 : 9 / 16 * z ≤ (√z + b) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) l1 2
    nlinarith
  have q2 : (√z + b) ^ 2 ≤ 25 / 16 * z := by
    have := pow_le_pow_left₀ (by linarith) l2 2
    nlinarith
  have d1 : -t ≤ (p.δ - 1) * t := by nlinarith [h.δ0]
  have d2 : (p.δ - 1) * t ≤ t := by nlinarith [h.δ2]
  rw [e1, e2]
  exact ⟨l1, l2, by linarith, by linarith, rfl⟩
/-- small values: no noise, and the value stays below `2 a`. -/
lemma det_small (h : p.Ok x) (z0 : 0 ≤ z) (hz : z ≤ p.a) (t0 : 0 ≤ t) (ht : t ≤ p.h z) :
    p.al z b = 0 ∧ p.Y z t b = z + p.δ * t ∧ 0 ≤ p.Y z t b ∧ p.Y z t b ≤ 2 * p.a := by
  have ha := h.a0
  have hth : t ≤ p.a / 32 := by
    rw [h_small h hz] at ht
    exact ht.trans (div_le_div_of_nonneg_left ha.le (by norm_num) h.M1)
  have e2 : p.Y z t b = z + p.δ * t := by unfold Par.Y; rw [if_pos hz]
  have d1 : 0 ≤ p.δ * t := mul_nonneg h.δ0.le t0
  have d2 : p.δ * t ≤ 2 * t := mul_le_mul_of_nonneg_right h.δ2.le t0
  refine ⟨by unfold Par.al; rw [if_pos hz], e2, ?_, ?_⟩ <;> rw [e2] <;> linarith
lemma alive_state (h : p.Ok x) (w0 : w 0 = 0) (ha : p.Alive L x w i) :
    0 ≤ p.Z L x w i ∧ p.Z L x w i ≤ p.K ∧ p.Good (p.Z L x w i) (p.inc L x w i) := by
  have hb : ∀ v : ℝ, 0 ≤ v → p.Good v 0 := fun v hv => Or.inr (by
    rw [abs_zero]; positivity)
  induction i with
  | zero =>
    have e : p.inc L x w 0 = 0 := by simp [Par.inc, Par.st, w0]
    rw [e]
    simp only [Par.Z, Par.st]
    exact ⟨h.x0.le, h.xK, hb _ h.x0.le⟩
  | succ i ih =>
    obtain ⟨h1, h2, h3⟩ := ha
    obtain ⟨i1, i2, i3⟩ := ih h1
    refine ⟨?_, h3, ?_⟩
    · simp only [Par.Z, Par.st] at i1 ⊢
      split_ifs
      · exact le_max_right _ _
      · exact i1
    · by_cases hn : i + 1 = p.nxt L (p.st L x w i)
      · have e : p.inc L x w (i + 1) = 0 := by simp [Par.inc, Par.st, if_pos hn, Par.upd]
        have e' : 0 ≤ p.Z L x w (i + 1) := by
          simp only [Par.Z, Par.st, if_pos hn, Par.upd]; exact le_max_right _ _
        rw [e]; exact hb _ e'
      · have e : p.inc L x w (i + 1) = p.inc L x w i + (w (i + 1) - w i) := by
          simp only [Par.inc, Par.st, if_neg hn]; ring
        have e' : p.Z L x w (i + 1) = p.Z L x w i := by simp only [Par.Z, Par.st, if_neg hn]
        rw [e, e']; exact h2
lemma alive_mono (ha : p.Alive L x w (i + 1)) : p.Alive L x w i := ha.1
lemma tm_le (h : p.Ok x) (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) (hi : i < L) :
    0 ≤ p.tm L x w i ∧ p.tm L x w i + 1 / L ≤ p.h (p.Z L x w i) := by
  have hL0 : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  obtain ⟨h1, h2⟩ := st_inv (p := p) (x := x) (w := w) hL0 i hi.le
  have h2 := h2 hi
  have hge := h_ge h (p.Z L x w i)
  have hhL : 1 ≤ p.h (p.Z L x w i) * L := by
    rw [mul_comm]; exact hL.trans (mul_le_mul_of_nonneg_left hge hLr.le)
  have hr : (p.r L (p.Z L x w i) : ℝ) ≤ p.h (p.Z L x w i) * L := by
    unfold Par.r
    rw [max_eq_right (Nat.one_le_floor_iff _ |>.2 hhL)]
    exact Nat.floor_le (by linarith)
  have h3 : i - (p.st L x w i).1 + 1 ≤ p.r L (p.Z L x w i) := by
    unfold Par.nxt at h2
    unfold Par.Z
    omega
  have h4 : ((i - (p.st L x w i).1 : ℕ) : ℝ) + 1 ≤ p.r L (p.Z L x w i) := by exact_mod_cast h3
  unfold Par.tm
  refine ⟨by positivity, ?_⟩
  rw [← add_div, div_le_iff₀ hLr]
  linarith
/-- on the event alive the cut at `0` does nothing. -/
lemma alive_succ (h : p.Ok x) (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) (w0 : w 0 = 0) (hi : i < L)
    (ha : p.Alive L x w (i + 1)) : p.Yp L x w (i + 1) = p.Yn L x w i ∧ 0 < p.Yn L x w i := by
  have hL0 : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  obtain ⟨s1, s2⟩ := st_inv (p := p) (x := x) (w := w) hL0 i hi.le
  obtain ⟨z0, zK, -⟩ := alive_state h w0 ha.1
  obtain ⟨t0, t1⟩ := tm_le (w := w) h hL hi
  have hd : (0 : ℝ) < 1 / L := by positivity
  have hpos : 0 < p.Yn L x w i := by
    unfold Par.Yn
    rcases le_or_gt (p.Z L x w i) p.a with hz | hz
    · have := (det_small (b := p.inc L x w i + (w (i + 1) - w i)) h z0 hz (by linarith) t1).2.1
      rw [this]
      have := mul_pos h.δ0 (add_pos_of_nonneg_of_pos t0 hd)
      linarith
    · have := (det_big h hz ha.2.1 (by linarith) t1).2.2.1
      linarith [h.a0]
  refine ⟨?_, hpos⟩
  by_cases hn : i + 1 = p.nxt L (p.st L x w i)
  · have e0 : ((p.nxt L (p.st L x w i) - (p.st L x w i).1 : ℕ) : ℝ) / L
        = p.tm L x w i + 1 / L := by
      rw [← hn, Par.tm, Nat.succ_sub s1, Nat.cast_succ, add_div]
    have e1 : p.inc L x w (i + 1) = 0 := by simp [Par.inc, Par.st, if_pos hn, Par.upd]
    have e2 : p.tm L x w (i + 1) = 0 := by simp [Par.tm, Par.st, if_pos hn, Par.upd, ← hn]
    have e3 : p.Z L x w (i + 1) = p.Yn L x w i := by
      have : p.Z L x w (i + 1) = max (p.Yn L x w i) 0 := by
        simp only [Par.Z, Par.st, if_pos hn, Par.upd]
        rw [e0]
        simp only [Par.Yn, Par.Z, Par.inc]
        congr 2; ring
      rw [this, max_eq_left hpos.le]
    unfold Par.Yp
    rw [e1, e2, e3]
    unfold Par.Y
    split_ifs
    · ring
    · rw [add_zero, Real.sq_sqrt hpos.le]; ring
  · have e1 : p.inc L x w (i + 1) = p.inc L x w i + (w (i + 1) - w i) := by
      simp only [Par.inc, Par.st, if_neg hn]; ring
    have e2 : p.tm L x w (i + 1) = p.tm L x w i + 1 / L := by
      simp only [Par.tm, Par.st, if_neg hn]
      rw [Nat.succ_sub s1, Nat.cast_succ, add_div]
    have e3 : p.Z L x w (i + 1) = p.Z L x w i := by simp only [Par.Z, Par.st, if_neg hn]
    unfold Par.Yp Par.Yn
    rw [e1, e2, e3]
/-- time `1` is always a sample time. -/
lemma Yp_end (h : p.Ok x) (hL : 0 < L) (w0 : w 0 = 0) (ha : p.Alive L x w L) :
    p.Yp L x w L = p.Z L x w L := by
  obtain ⟨i, rfl⟩ : ∃ i, L = i + 1 := ⟨L - 1, by omega⟩
  obtain ⟨z0, -, -⟩ := alive_state h w0 ha
  obtain ⟨s1, s2⟩ := st_inv (p := p) (x := x) (w := w) hL i (by omega)
  have hn : i + 1 = p.nxt (i + 1) (p.st (i + 1) x w i) := by
    have h1 := s2 (by omega)
    have h2 : p.nxt (i + 1) (p.st (i + 1) x w i) ≤ i + 1 := min_le_right _ _
    omega
  have e1 : p.inc (i + 1) x w (i + 1) = 0 := by simp [Par.inc, Par.st, if_pos hn, Par.upd]
  have e2 : p.tm (i + 1) x w (i + 1) = 0 := by simp [Par.tm, Par.st, if_pos hn, Par.upd, ← hn]
  unfold Par.Yp
  rw [e1, e2]
  unfold Par.Y
  split_ifs
  · ring
  · rw [add_zero, Real.sq_sqrt z0]; ring
lemma Yp_zero (h : p.Ok x) (w0 : w 0 = 0) : p.Yp L x w 0 = x := by
  have e1 : p.inc L x w 0 = 0 := by simp [Par.inc, Par.st, w0]
  have e2 : p.tm L x w 0 = 0 := by simp [Par.tm]
  have e3 : p.Z L x w 0 = x := by simp [Par.Z, Par.st]
  unfold Par.Yp
  rw [e1, e2, e3]
  unfold Par.Y
  split_ifs
  · ring
  · rw [add_zero, Real.sq_sqrt h.x0.le]; ring
end Base

end SB
end

section
open OMA.S_finance_adaptive_squared_bessel MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace SB

/-! ### SDE, part 1: second moments of Itô integrals -/

section SdeIto

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {B : ℝ≥0 → Ω → ℝ} {G G' : ℝ → Ω → ℝ} {I I' : Ω → ℝ}

/-- an Itô integral is a.e. measurable -/
lemma sde_aem (hB : IsBrownianSetup P 𝓕 B) (h : IsItoIntegral P 𝓕 B G I) : AEMeasurable I P := by
  obtain ⟨V, hV⟩ := RC.ito_seq h
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => (RC.integ_meas hB (V n)).aemeasurable) ?_
  filter_upwards [hV] with ω hω
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) (hω.mono fun n hn => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
  rw [Real.dist_eq]; exact hn.2.le

lemma sde_congr (h : ∀ ω, ∀ᵐ s ∂(volume.restrict (Set.Ioi (0:ℝ))), G s ω = G' s ω)
    (hI : IsItoIntegral P 𝓕 B G I) : IsItoIntegral P 𝓕 B G' I := by
  intro ε hε
  obtain ⟨V, h1, h2⟩ := hI ε hε
  refine ⟨V, le_of_eq_of_le ?_ h1, h2⟩
  congr 1
  ext ω
  have : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((V.val s ω - G' s ω) ^ 2)
      = ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((V.val s ω - G s ω) ^ 2) :=
    lintegral_congr_ae (by filter_upwards [h ω] with s hs; rw [hs])
  simp only [Set.mem_ofPred_eq, this]

lemma sde_qv_smul (a : ℝ) (G : ℝ → Ω → ℝ) (ω : Ω) :
    RC.qv (fun s ω => a * G s ω) ω = ENNReal.ofReal (a^2) * RC.qv G ω := by
  unfold RC.qv
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun s => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]; ring_nf

lemma sde_qv_meas (hG : Measurable (Function.uncurry G)) : Measurable (RC.qv G) := by
  have h : Measurable fun a : ℝ × Ω => ENNReal.ofReal ((G a.1 a.2) ^ 2) :=
    ENNReal.measurable_ofReal.comp (hG.pow_const 2)
  exact h.lintegral_prod_left'

lemma sde_exp (hB : IsBrownianSetup P 𝓕 B) (hG : ∀ ω, Measurable fun s => G s ω)
    (h : IsItoIntegral P 𝓕 B G I) (hf : ∀ ω, RC.qv G ω ≠ ⊤) (a : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a * I ω - a^2 * (RC.qv G ω).toReal)) ∂P ≤ 1 := by
  have := RC.ito_exp hB (fun ω => (hG ω).const_mul a) (RC.ito_smul a h) MeasurableSet.univ
    (fun ω => a^2 * (RC.qv G ω).toReal) (fun ω _ => by positivity) (fun ω _ => by
      rw [sde_qv_smul, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal (hf ω)])
  simpa using this

lemma sde_real1 (y z : ℝ) :
    2 + y ^ 2 / 2 * Real.exp (-z) ≤ Real.exp (y - z) + Real.exp (-y - z) + 2 * z := by
  have h1 : 2 + y ^ 2 / 2 ≤ Real.exp y + Real.exp (-y) := by
    rcases le_total 0 y with h | h
    · have := Real.quadratic_le_exp_of_nonneg h
      have := Real.add_one_le_exp (-y)
      linarith
    · have := Real.quadratic_le_exp_of_nonneg (neg_nonneg.2 h)
      have := Real.add_one_le_exp y
      have e : (-y) ^ 2 = y ^ 2 := by ring
      rw [e] at *
      linarith
  have h2 : 1 - z ≤ Real.exp (-z) := by have := Real.add_one_le_exp (-z); linarith
  have h3 := Real.exp_pos (-z)
  have h4 : (2 + y ^ 2 / 2) * Real.exp (-z) ≤ (Real.exp y + Real.exp (-y)) * Real.exp (-z) :=
    mul_le_mul_of_nonneg_right h1 h3.le
  rw [sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add]
  linarith

/-- the second moment of an Itô integral -/
lemma sde_sq (hB : IsBrownianSetup P 𝓕 B) (hG : ∀ ω, Measurable fun s => G s ω)
    (h : IsItoIntegral P 𝓕 B G I) (hf : ∀ ω, RC.qv G ω ≠ ⊤) (hm : AEMeasurable (RC.qv G) P) :
    ∫⁻ ω, ENNReal.ofReal (I ω ^ 2) ∂P ≤ 4 * ∫⁻ ω, RC.qv G ω ∂P := by
  have := hB.prob
  have hIm := sde_aem hB h
  set Q : Ω → ℝ := fun ω => (RC.qv G ω).toReal with hQ
  have hQm : AEMeasurable Q P := hm.ennreal_toReal
  have hQ0 : ∀ ω, 0 ≤ Q ω := fun ω => ENNReal.toReal_nonneg
  have hQe : ∀ ω, ENNReal.ofReal (Q ω) = RC.qv G ω := fun ω => ENNReal.ofReal_toReal (hf ω)
  have key : ∀ a : ℝ, 0 < a →
      ∫⁻ ω, ENNReal.ofReal (I ω ^ 2 * Real.exp (-(a^2 * Q ω))) ∂P ≤ 4 * ∫⁻ ω, RC.qv G ω ∂P := by
    intro a ha
    have h1 := sde_exp hB hG h hf a
    have h2 := sde_exp hB hG h hf (-a)
    have ha2 : 0 < a ^ 2 := by positivity
    have hpt : ∀ ω, 2 + ENNReal.ofReal (a^2/2) * ENNReal.ofReal (I ω ^ 2 * Real.exp (-(a^2 * Q ω)))
        ≤ ENNReal.ofReal (Real.exp (a * I ω - a^2 * Q ω))
          + ENNReal.ofReal (Real.exp (-a * I ω - (-a)^2 * Q ω))
          + ENNReal.ofReal (2 * a^2) * RC.qv G ω := by
      intro ω
      have h0 : 0 ≤ a^2 * Q ω := mul_nonneg ha2.le (hQ0 ω)
      have e2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by simp
      rw [← hQe, e2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by have := hQ0 ω; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := sde_real1 (a * I ω) (a^2 * Q ω)
      have e3 : -a * I ω - (-a)^2 * Q ω = -(a * I ω) - a^2 * Q ω := by ring
      rw [e3]
      calc _ = 2 + (a * I ω)^2 / 2 * Real.exp (-(a^2 * Q ω)) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have m1 : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (a * I ω - a^2 * Q ω))) P := by
      fun_prop
    have m2 : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (-a * I ω - (-a)^2 * Q ω))) P := by
      fun_prop
    have m3 : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (a * I ω - a^2 * Q ω))
        + ENNReal.ofReal (Real.exp (-a * I ω - (-a)^2 * Q ω))) P := m1.add m2
    have h3 := lintegral_mono (μ := P) hpt
    rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left' m3, lintegral_add_left' m1,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h3
    simp only [lintegral_const, measure_univ, mul_one] at h3
    have h4 := h3.trans (add_le_add (add_le_add h1 h2) le_rfl)
    rw [one_add_one_eq_two] at h4
    have h5 := (ENNReal.add_le_add_iff_left (by simp)).1 h4
    have e4 : ENNReal.ofReal (2 * a^2) = ENNReal.ofReal (a^2/2) * 4 := by
      have e2 : (4:ℝ≥0∞) = ENNReal.ofReal 4 := by simp
      rw [e2, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    rw [e4, mul_assoc] at h5
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).1 h5
  have hlim : ∀ ω, Tendsto (fun n : ℕ => ENNReal.ofReal
      (I ω ^ 2 * Real.exp (-((1 / ((n:ℝ) + 1))^2 * Q ω)))) atTop (𝓝 (ENNReal.ofReal (I ω ^ 2))) := by
    intro ω
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h1 := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).mul_const (Q ω)).neg
    have h2 := ((Real.continuous_exp.tendsto _).comp h1).const_mul (I ω ^ 2)
    simpa using h2
  calc ∫⁻ ω, ENNReal.ofReal (I ω ^ 2) ∂P
      = ∫⁻ ω, liminf (fun n : ℕ => ENNReal.ofReal
          (I ω ^ 2 * Real.exp (-((1 / ((n:ℝ) + 1))^2 * Q ω)))) atTop ∂P :=
        lintegral_congr fun ω => (hlim ω).liminf_eq.symm
    _ ≤ liminf (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal
          (I ω ^ 2 * Real.exp (-((1 / ((n:ℝ) + 1))^2 * Q ω))) ∂P) atTop :=
        lintegral_liminf_le' fun n => by fun_prop
    _ ≤ liminf (fun _ : ℕ => 4 * ∫⁻ ω, RC.qv G ω ∂P) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n => key _ (by positivity))
    _ = _ := by simp

/-- first and second moment of an Itô integral -/
lemma sde_L2 (hB : IsBrownianSetup P 𝓕 B) (hG : ∀ ω, Measurable fun s => G s ω)
    (h : IsItoIntegral P 𝓕 B G I) (hf : ∀ ω, RC.qv G ω ≠ ⊤) (hm : AEMeasurable (RC.qv G) P)
    {c : ℝ} (hc : 0 ≤ c) (hq : ∫⁻ ω, RC.qv G ω ∂P ≤ ENNReal.ofReal c) :
    Integrable (fun ω => I ω ^ 2) P ∧ ∫ ω, I ω ^ 2 ∂P ≤ 4 * c ∧ Integrable I P ∧
      ∫ ω, I ω ∂P = 0 := by
  have := hB.prob
  have hIm := sde_aem hB h
  have h1 : ∫⁻ ω, ENNReal.ofReal (I ω ^ 2) ∂P ≤ ENNReal.ofReal (4 * c) := by
    refine (sde_sq hB hG h hf hm).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num)]
    simpa using mul_le_mul_right hq 4
  have hi2 : Integrable (fun ω => I ω ^ 2) P := by
    refine ⟨(hIm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  have hi : Integrable I P :=
    ((memLp_two_iff_integrable_sq hIm.aestronglyMeasurable).2 hi2).integrable one_le_two
  refine ⟨hi2, ?_, hi, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _)
      (hIm.pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  · set Q : Ω → ℝ := fun ω => (RC.qv G ω).toReal with hQ
    have hQm : AEMeasurable Q P := hm.ennreal_toReal
    have hQi : Integrable Q P :=
      integrable_toReal_of_lintegral_ne_top hm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq)
    have key : ∀ a : ℝ, a * ∫ ω, I ω ∂P ≤ a^2 * ∫ ω, Q ω ∂P := by
      intro a
      have h2 := sde_exp hB hG h hf a
      have m1 : AEStronglyMeasurable (fun ω => Real.exp (a * I ω - a^2 * Q ω)) P := by
        have : AEMeasurable (fun ω => Real.exp (a * I ω - a^2 * Q ω)) P := by fun_prop
        exact this.aestronglyMeasurable
      have he : Integrable (fun ω => Real.exp (a * I ω - a^2 * Q ω)) P := by
        refine ⟨m1, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => (Real.exp_pos _).le)]
        exact h2.trans_lt ENNReal.one_lt_top
      have he1 : ∫ ω, Real.exp (a * I ω - a^2 * Q ω) ∂P ≤ 1 := by
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (Real.exp_pos _).le) m1]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h2)
      have hl : Integrable (fun ω => a * I ω - a^2 * Q ω) P :=
        (hi.const_mul a).sub (hQi.const_mul _)
      have hl1 : Integrable (fun ω => a * I ω - a^2 * Q ω + 1) P := hl.add (integrable_const (1:ℝ))
      have h3 := integral_mono hl1 he (fun ω => Real.add_one_le_exp _)
      have e1 : ∫ ω, (a * I ω - a^2 * Q ω + 1) ∂P
          = a * ∫ ω, I ω ∂P - a^2 * ∫ ω, Q ω ∂P + 1 := by
        rw [integral_add hl (integrable_const _), integral_sub (hi.const_mul a) (hQi.const_mul _),
          integral_const_mul, integral_const_mul]
        simp
      rw [e1] at h3
      linarith
    have hq0 : 0 ≤ ∫ ω, Q ω ∂P := integral_nonneg fun ω => ENNReal.toReal_nonneg
    generalize ∫ ω, I ω ∂P = A at key ⊢
    generalize ∫ ω, Q ω ∂P = D at key hq0
    have k1 := key (A / (2 * (D + 1)))
    have hD : 0 < 2 * (D + 1) := by positivity
    by_contra hA
    have hA2 : 0 < A ^ 2 := by positivity
    have e1 : A / (2 * (D + 1)) * A = A^2 * (2 * (D + 1)) / (2 * (D + 1))^2 := by
      field_simp
    have e2 : (A / (2 * (D + 1)))^2 * D = A^2 * D / (2 * (D + 1))^2 := by
      field_simp
    rw [e1, e2, div_le_div_iff_of_pos_right (by positivity)] at k1
    have := le_of_mul_le_mul_left k1 hA2
    linarith

/-- the Itô integral is unique up to a null set -/
lemma sde_unique (hB : IsBrownianSetup P 𝓕 B) (hG : ∀ ω, Measurable fun s => G s ω)
    (h : IsItoIntegral P 𝓕 B G I) (h' : IsItoIntegral P 𝓕 B G I') : I =ᵐ[P] I' := by
  have hd := RC.ito_add hG h (RC.ito_smul (-1) h')
  have hz : RC.qv (fun s ω => G s ω + (-1) * G s ω) = fun _ => 0 := by
    ext ω; simp [RC.qv]
  have hGm : ∀ ω, Measurable fun s => G s ω + (-1) * G s ω :=
    fun ω => (hG ω).add ((hG ω).const_mul (-1))
  have h1 := sde_L2 hB hGm hd (fun ω => by rw [hz]; exact ENNReal.zero_ne_top)
    (by rw [hz]; exact aemeasurable_const) le_rfl (by rw [hz]; simp)
  have h2 : ∫ ω, (I ω + (-1) * I' ω) ^ 2 ∂P = 0 :=
    le_antisymm (by simpa using h1.2.1) (integral_nonneg fun ω => sq_nonneg _)
  rw [integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) h1.1] at h2
  filter_upwards [h2] with ω hω
  have : I ω + (-1) * I' ω = 0 := by simpa using hω
  linarith

end SdeIto

end SB
end

section
open OMA.S_finance_adaptive_squared_bessel MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace SB

/-! ### SDE, part 2: exponential moments of the squared Bessel process -/

section SdeMoment

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {W X : ℝ≥0 → Ω → ℝ} {δ x : ℝ}

/-- the square root of the process -/
noncomputable def sdeH (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := √(X t ω)

lemma sde_Hc (hX : IsSquaredBessel P 𝓕 W δ x X) (ω : Ω) : Continuous fun t => sdeH X t ω :=
  Real.continuous_sqrt.comp (hX.continuous ω)

lemma sde_Hm (hX : IsSquaredBessel P 𝓕 W δ x X) (t : ℝ≥0) : Measurable[𝓕 t] (sdeH X t) :=
  Real.continuous_sqrt.measurable.comp (hX.adapted t)

lemma sde_Hm' (hX : IsSquaredBessel P 𝓕 W δ x X) (t : ℝ≥0) : Measurable (sdeH X t) :=
  (sde_Hm hX t).mono (𝓕.le t) le_rfl

lemma sde_ind_meas (hX : IsSquaredBessel P 𝓕 W δ x X) (t : ℝ≥0) (ω : Ω) :
    Measurable fun s : ℝ => (Set.Ioo (0 : ℝ) t).indicator (fun s => √(X s.toNNReal ω)) s :=
  ((Real.continuous_sqrt.comp ((hX.continuous ω).comp
    continuous_real_toNNReal)).measurable).indicator measurableSet_Ioo

lemma sde_step_meas (hX : IsSquaredBessel P 𝓕 W δ x X) (σ ρ : ℝ≥0) (ω : Ω) :
    Measurable fun s : ℝ => RC.stepG (sdeH X) σ ρ s ω :=
  (RC.stepG_meas (sdeH X) (sde_Hc hX) (sde_Hm' hX) σ ρ).comp
    (measurable_id.prodMk measurable_const)

lemma sde_init (hB : IsBrownianSetup P 𝓕 W) (hX : IsSquaredBessel P 𝓕 W δ x X) :
    ∀ᵐ ω ∂P, X 0 ω = x := by
  obtain ⟨I, h, e⟩ := hX.equation 0 zero_le_one
  have h0 := sde_unique hB (sde_ind_meas hX 0) h
    (sde_congr (fun ω => ae_of_all _ fun s => by simp) (RC.ito_smul 0 h))
  filter_upwards [e, h0] with ω a b
  rw [a, b]; simp

/-- the increment of the process as an Itô integral -/
lemma sde_incr (hB : IsBrownianSetup P 𝓕 W) (hX : IsSquaredBessel P 𝓕 W δ x X) {σ ρ : ℝ≥0}
    (h : σ ≤ ρ) (hρ : ρ ≤ 1) : ∃ J : Ω → ℝ, (∀ η : Ω → ℝ, Measurable[𝓕 σ] η →
      IsItoIntegral P 𝓕 W (fun s ω => η ω * RC.stepG (sdeH X) σ ρ s ω) (fun ω => η ω * J ω)) ∧
      ∀ᵐ ω ∂P, X ρ ω = X σ ω + δ * (ρ - σ) + 2 * J ω := by
  obtain ⟨J, -, hJ⟩ := RC.step_ito hB (sdeH X) (sde_Hc hX) (sde_Hm hX) h
  obtain ⟨I0, h0, e0⟩ := hX.equation σ (h.trans hρ)
  obtain ⟨I1, h1, e1⟩ := hX.equation ρ hρ
  refine ⟨J, hJ, ?_⟩
  have hs := RC.ito_add (sde_ind_meas hX σ) h0 (hJ (fun _ => 1) measurable_const)
  have hs' : IsItoIntegral P 𝓕 W (fun s ω => (Set.Ioo (0 : ℝ) ρ).indicator
      (fun s => √(X s.toNNReal ω)) s) (fun ω => I0 ω + 1 * J ω) := by
    refine sde_congr (fun ω => ?_) hs
    have a1 : ∀ᵐ s : ℝ ∂(volume.restrict (Set.Ioi (0:ℝ))), s ≠ σ :=
      ae_restrict_of_ae (Measure.ae_ne volume _)
    have a2 : ∀ᵐ s : ℝ ∂(volume.restrict (Set.Ioi (0:ℝ))), s ≠ ρ :=
      ae_restrict_of_ae (Measure.ae_ne volume _)
    filter_upwards [a1, a2, ae_restrict_mem measurableSet_Ioi] with s s1 s2 s3
    have s3 : 0 < s := s3
    have h' : (σ:ℝ) ≤ ρ := by exact_mod_cast h
    simp only [RC.stepG, sdeH, Set.indicator, one_mul, Set.mem_Ioo, Set.mem_Ioc]
    rcases lt_or_gt_of_ne s1 with h1 | h1 <;> rcases lt_or_gt_of_ne s2 with h2 | h2
    · simp [s3, h1, h2, h1.not_gt]
    · linarith
    · simp [s3, h1, h2.le, h2, h1.not_gt]
    · simp [h1.not_gt, h2.not_gt, h2.not_ge]
  have hu := sde_unique hB (sde_ind_meas hX ρ) h1 hs'
  filter_upwards [e0, e1, hu] with ω a b c
  rw [b, c, a]; ring

lemma sde_qv_step (K : ℝ≥0 → Ω → ℝ) (σ ρ : ℝ≥0) (ω : Ω) :
    RC.qv (RC.stepG K σ ρ) ω
      = ∫⁻ s in Set.Ioc (σ:ℝ) ρ, ENNReal.ofReal (K s.toNNReal ω ^ 2) := by
  unfold RC.qv
  have e : ∀ s, ENNReal.ofReal (RC.stepG K σ ρ s ω ^ 2)
      = (Set.Ioc (σ:ℝ) ρ).indicator (fun s => ENNReal.ofReal (K s.toNNReal ω ^ 2)) s := by
    intro s; simp only [RC.stepG, Set.indicator]; split_ifs <;> simp
  simp_rw [e]
  rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.2]
  intro s hs
  exact lt_of_le_of_lt σ.2 hs.1

lemma sde_qv_fin (K : ℝ≥0 → Ω → ℝ) (σ ρ : ℝ≥0) (ω : Ω) (hc : Continuous fun t => K t ω) :
    RC.qv (RC.stepG K σ ρ) ω ≠ ⊤ := by
  rw [sde_qv_step]
  have h : Continuous fun s : ℝ => K s.toNNReal ω ^ 2 :=
    (hc.comp continuous_real_toNNReal).pow 2
  exact (h.integrableOn_Ioc (a := (σ:ℝ)) (b := ρ)).lintegral_lt_top.ne

lemma sde_qv_int (hX : IsSquaredBessel P 𝓕 W δ x X) (t : ℝ≥0) (ω : Ω) :
    (RC.qv (RC.stepG (sdeH X) 0 t) ω).toReal = ∫ s in (0:ℝ)..t, X s.toNNReal ω := by
  rw [sde_qv_step, intervalIntegral.integral_of_le (NNReal.coe_nonneg t),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun s => hX.nonneg _ _)
      ((hX.continuous ω).comp continuous_real_toNNReal).aestronglyMeasurable]
  simp [sdeH, Real.sq_sqrt (hX.nonneg _ _)]

/-! #### The grid -/

lemma sde_riemann (f : ℝ → ℝ) (hf : Continuous f) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∫ s in (0:ℝ)..t, f s
      ≤ t / (n+1) * ∑ j ∈ range (n+1), f (((j+1 : ℕ) : ℝ) * (t / (n+1))) + 1 := by
  have hu := (isCompact_Icc (a := (0:ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    hf.continuousOn
  obtain ⟨d, hd, H⟩ := Metric.uniformContinuousOn_iff.1 hu 1 one_pos
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hd]
    with n hn
  have hn0 : (0:ℝ) < n + 1 := by positivity
  set h : ℝ := t / (n+1) with hh
  have h0 : 0 ≤ h := by positivity
  have hd' : h < d := lt_of_le_of_lt (by rw [hh]; gcongr) hn
  have hN : ((n+1 : ℕ) : ℝ) * h = t := by rw [hh]; push_cast; field_simp
  have e := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f)
    (a := fun j : ℕ => (j:ℝ) * h) (n := n+1) (fun k _ => hf.intervalIntegrable _ _)
  rw [hN] at e
  simp only [Nat.cast_zero, zero_mul] at e
  rw [← e]
  have hstep : ∀ j ∈ range (n+1), ∫ s in ((j:ℝ) * h)..(((j+1 : ℕ) : ℝ) * h), f s
      ≤ h * (f (((j+1 : ℕ) : ℝ) * h) + 1) := by
    intro j hj
    have hj1 : ((j+1 : ℕ) : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast mem_range.1 hj
    have b1 : (j:ℝ) * h ≤ ((j+1 : ℕ) : ℝ) * h := by push_cast; nlinarith
    have b2 : ((j+1 : ℕ) : ℝ) * h ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hj1 h0
      linarith
    have b3 : (0:ℝ) ≤ (j:ℝ) * h := by positivity
    have b4 : ((j+1 : ℕ) : ℝ) * h - (j:ℝ) * h = h := by push_cast; ring
    calc _ ≤ ∫ s in ((j:ℝ) * h)..(((j+1 : ℕ) : ℝ) * h), (f (((j+1 : ℕ) : ℝ) * h) + 1) := by
          refine intervalIntegral.integral_mono_on b1 (hf.intervalIntegrable _ _)
            intervalIntegrable_const fun s hs => ?_
          have := H s ⟨b3.trans hs.1, hs.2.trans b2⟩ (((j+1 : ℕ) : ℝ) * h) ⟨b3.trans b1, b2⟩ (by
            rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
            linarith [hs.1])
          rw [Real.dist_eq] at this
          linarith [(abs_lt.1 this).2]
      _ = _ := by rw [intervalIntegral.integral_const, b4, smul_eq_mul]
  refine (sum_le_sum hstep).trans ?_
  rw [← mul_sum, sum_add_distrib, mul_add]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [mul_comm h ((n+1 : ℕ) : ℝ), hN]
  linarith

lemma sde_abel (u : ℕ → ℝ) (h : ℝ) (N : ℕ) :
    ∑ j ∈ range N, (1/8 - j * h / 16) * (u (j+1) - u j)
      = (1/8 - N * h / 16) * u N - 1/8 * u 0 + h / 16 * ∑ j ∈ range N, u (j+1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, sum_range_succ, ih]; push_cast; ring

/-- a discrete integration by parts as one Itô integral -/
lemma sde_grid (hB : IsBrownianSetup P 𝓕 W) (hX : IsSquaredBessel P 𝓕 W δ x X) (h : ℝ≥0) (k : ℕ)
    (hk : k * h ≤ 1) : ∃ (S : Ω → ℝ) (G : ℝ → Ω → ℝ), IsItoIntegral P 𝓕 W G S ∧
      (∀ ω, Measurable fun s => G s ω) ∧
      (∀ s ω, G s ω ^ 2 ≤ 1/16 * RC.stepG (sdeH X) 0 (k * h) s ω ^ 2) ∧
      ∀ᵐ ω ∂P, S ω = ∑ j ∈ range k, (1/8 - j * (h:ℝ) / 16) *
        (X ((j+1 : ℕ) * h) ω - X (j * h) ω - δ * h) := by
  induction k with
  | zero =>
    obtain ⟨I, hI, -⟩ := hX.equation 0 zero_le_one
    refine ⟨fun ω => 0 * I ω, fun s ω => 0 * _, RC.ito_smul 0 hI, ?_, ?_, ?_⟩
    · intro ω; simp only [zero_mul]; exact measurable_const
    · intro s ω
      calc _ = (0:ℝ) := by ring
        _ ≤ _ := by positivity
    · simp
  | succ k ih =>
    have hle : (k:ℝ≥0) * h ≤ ((k+1 : ℕ) : ℝ≥0) * h := by gcongr; simp
    obtain ⟨S, G, hG, hGm, hGs, hS⟩ := ih (hle.trans hk)
    obtain ⟨J, hJ, hJe⟩ := sde_incr hB hX hle hk
    have hk' : ((k+1 : ℕ) : ℝ) * (h:ℝ) ≤ 1 := by exact_mod_cast hk
    have hkh : (0:ℝ) ≤ k * h := by positivity
    have hh0 : (0:ℝ) ≤ h := h.2
    have hkh1 : (k:ℝ) * h ≤ 1 := by push_cast at hk'; linarith
    refine ⟨fun ω => S ω + 2 * (1/8 - k * (h:ℝ) / 16) * J ω, _,
      RC.ito_add hGm hG (hJ (fun _ => 2 * (1/8 - k * (h:ℝ) / 16)) measurable_const), ?_, ?_, ?_⟩
    · intro ω
      exact (hGm ω).add ((sde_step_meas hX _ _ ω).const_mul _)
    · intro s ω
      have h1 := hGs s ω
      have hle' : (((k:ℝ≥0) * h : ℝ≥0) : ℝ) ≤ ((((k+1 : ℕ) : ℝ≥0) * h : ℝ≥0) : ℝ) := by
        exact_mod_cast hle
      have hp : (0:ℝ) ≤ (((k:ℝ≥0) * h : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
      have hz : (((0:ℝ≥0)) : ℝ) = 0 := rfl
      simp only [RC.stepG, Set.indicator, Set.mem_Ioc, hz] at h1 ⊢
      by_cases c1 : s ≤ (((k:ℝ≥0) * h : ℝ≥0) : ℝ)
      · rw [if_neg (fun hh => absurd hh.1 (not_lt.2 c1))]
        rw [mul_zero, add_zero]
        refine h1.trans (le_of_eq ?_)
        by_cases c0 : 0 < s
        · rw [if_pos ⟨c0, c1⟩, if_pos ⟨c0, c1.trans hle'⟩]
        · rw [if_neg (fun hh => c0 hh.1), if_neg (fun hh => c0 hh.1)]
      · have c1' := not_le.1 c1
        rw [if_neg (fun hh => c1 hh.2)] at h1
        have h2 : G s ω = 0 := by nlinarith [sq_nonneg (G s ω)]
        rw [h2, zero_add]
        by_cases c2 : s ≤ ((((k+1 : ℕ) : ℝ≥0) * h : ℝ≥0) : ℝ)
        · rw [if_pos ⟨c1', c2⟩, if_pos ⟨hp.trans_lt c1', c2⟩, mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have b1 : 0 ≤ 2 * (1/8 - k * (h:ℝ) / 16) := by linarith
          have b2 : 2 * (1/8 - k * (h:ℝ) / 16) ≤ 1/4 := by linarith
          calc _ ≤ (1/4 : ℝ)^2 := pow_le_pow_left₀ b1 b2 2
            _ = _ := by norm_num
        · rw [if_neg (fun hh => c2 hh.2), if_neg (fun hh => c2 hh.2)]
          simp
    · filter_upwards [hS, hJe] with ω a b
      rw [sum_range_succ, ← a, b]
      push_cast
      ring

lemma sde_exp_grid (hB : IsBrownianSetup P 𝓕 W) (hX : IsSquaredBessel P 𝓕 W δ x X) (t : ℝ≥0)
    (ht : t ≤ 1) (n : ℕ) : ∃ S : Ω → ℝ, AEMeasurable S P ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (S ω
        - 1/16 * (RC.qv (RC.stepG (sdeH X) 0 t) ω).toReal)) ∂P ≤ 1 ∧
      ∀ᵐ ω ∂P, S ω = ∑ j ∈ range (n+1), (1/8 - j * ((t:ℝ) / (n+1)) / 16) *
        (X ((j+1 : ℕ) * (t / (n+1))) ω - X (j * (t / (n+1))) ω - δ * (t / (n+1))) := by
  have hN : ((n+1 : ℕ) : ℝ≥0) * (t / (n+1)) = t := by push_cast; field_simp
  obtain ⟨S, G, hG, hGm, hGs, hS⟩ := sde_grid hB hX (t / (n+1)) (n+1) (hN.trans_le ht)
  refine ⟨S, sde_aem hB hG, ?_, ?_⟩
  · rw [hN] at hGs
    have := RC.ito_exp hB hGm hG MeasurableSet.univ
      (fun ω => 1/16 * (RC.qv (RC.stepG (sdeH X) 0 t) ω).toReal) (fun ω _ => by positivity)
      (fun ω _ => by
        rw [ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_toReal (sde_qv_fin _ _ _ _ (sde_Hc hX ω))]
        unfold RC.qv
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun s => ?_
        rw [← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (hGs s ω))
    simpa using this
  · filter_upwards [hS] with ω h
    rw [h]
    simp

lemma sde_real2 {lN Xt U A h D δ x S : ℝ} (hl : 1/16 ≤ lN) (hX : 0 ≤ Xt)
    (hS : S = lN * Xt - 1/8 * x + h / 16 * U - D) (hD : D ≤ δ / 8) (hA : A ≤ h * U + 1) :
    Xt / 16 - ((x + δ) / 8 + 1) ≤ S - 1/16 * A := by
  have := mul_le_mul_of_nonneg_right hl hX
  rw [hS]; linarith

/-- an exponential moment, uniformly in `t ≤ 1` -/
theorem sde_expmom (hδ : 0 < δ) (hB : IsBrownianSetup P 𝓕 W) (hX : IsSquaredBessel P 𝓕 W δ x X)
    (t : ℝ≥0) (ht : t ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (X t ω / 16)) ∂P
      ≤ ENNReal.ofReal (Real.exp ((x + δ) / 8 + 1)) := by
  choose S hSm hSe hS using fun n => sde_exp_grid hB hX t ht n
  have ht' : (t:ℝ) ≤ 1 := by exact_mod_cast ht
  set A : Ω → ℝ := fun ω => (RC.qv (RC.stepG (sdeH X) 0 t) ω).toReal with hA
  have hAm : Measurable A :=
    (sde_qv_meas (RC.stepG_meas (sdeH X) (sde_Hc hX) (sde_Hm' hX) 0 t)).ennreal_toReal
  have key : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (X t ω / 16 - ((x + δ) / 8 + 1)))
      ≤ liminf (fun n => ENNReal.ofReal (Real.exp (S n ω - 1/16 * A ω))) atTop := by
    filter_upwards [ae_all_iff.2 hS, sde_init hB hX] with ω h1 h0
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [sde_riemann (fun s => X s.toNNReal ω)
      ((hX.continuous ω).comp continuous_real_toNNReal) (NNReal.coe_nonneg t) ht'] with n hn
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hn0 : (0:ℝ) < n + 1 := by positivity
    have hN : ((n+1 : ℕ) : ℝ≥0) * (t / (n+1)) = t := by push_cast; field_simp
    have hN' : ((n+1 : ℕ) : ℝ) * ((t:ℝ) / (n+1)) = t := by push_cast; field_simp
    have ab := sde_abel (fun j => X (j * (t / (n+1))) ω) ((t:ℝ) / (n+1)) (n+1)
    rw [hN'] at ab
    simp only [hN, Nat.cast_zero, zero_mul, h0] at ab
    have hU : ∀ j : ℕ, X (((j+1 : ℕ) : ℝ) * ((t:ℝ) / (n+1))).toNNReal ω
        = X (((j+1 : ℕ) : ℝ≥0) * (t / (n+1))) ω := by
      intro j
      congr 1
      rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by positivity)]
      push_cast; rfl
    refine sde_real2 (lN := 1/8 - t/16) (h := (t:ℝ) / (n+1))
      (U := ∑ j ∈ range (n+1), X (((j+1 : ℕ) : ℝ≥0) * (t / (n+1))) ω)
      (D := ∑ j ∈ range (n+1), (1/8 - j * ((t:ℝ) / (n+1)) / 16) * (δ * (t / (n+1))))
      (by linarith) (hX.nonneg _ _) ?_ ?_ ?_
    · rw [h1 n, ← ab, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    · calc _ ≤ ∑ j ∈ range (n+1), 1/8 * (δ * ((t:ℝ) / (n+1))) := by
            refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : (0:ℝ) ≤ j * ((t:ℝ) / (n+1)) := by positivity
            linarith
        _ = δ * t / 8 := by
            rw [sum_const, card_range, nsmul_eq_mul]
            linear_combination (δ / 8) * hN'
        _ ≤ _ := by nlinarith
    · change (RC.qv (RC.stepG (sdeH X) 0 t) ω).toReal ≤ _
      rw [sde_qv_int hX]
      refine hn.trans (le_of_eq ?_)
      simp only [hU]
  have hc : ENNReal.ofReal (Real.exp ((x + δ) / 8 + 1)) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (X t ω / 16)) ∂P
      = ENNReal.ofReal (Real.exp ((x + δ) / 8 + 1))
          * ∫⁻ ω, ENNReal.ofReal (Real.exp (X t ω / 16 - ((x + δ) / 8 + 1))) ∂P := by
        rw [← lintegral_const_mul' _ _ hc]
        refine lintegral_congr fun ω => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
    _ ≤ ENNReal.ofReal (Real.exp ((x + δ) / 8 + 1)) * 1 := by
        gcongr
        calc _ ≤ ∫⁻ ω, liminf (fun n => ENNReal.ofReal
                (Real.exp (S n ω - 1/16 * A ω))) atTop ∂P := lintegral_mono_ae key
          _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal
                (Real.exp (S n ω - 1/16 * A ω)) ∂P) atTop :=
              lintegral_liminf_le' fun n => by have := hSm n; fun_prop
          _ ≤ liminf (fun _ : ℕ => (1:ℝ≥0∞)) atTop :=
              liminf_le_liminf (Eventually.of_forall fun n => hSe n)
          _ = 1 := by simp
    _ = _ := mul_one _

/-- first and second moments, uniformly in `t ≤ 1` -/
lemma sde_mom (hδ : 0 < δ) (hB : IsBrownianSetup P 𝓕 W) (hX : IsSquaredBessel P 𝓕 W δ x X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, t ≤ 1 → ∫⁻ ω, ENNReal.ofReal (X t ω) ∂P ≤ ENNReal.ofReal C ∧
      ∫⁻ ω, ENNReal.ofReal (X t ω ^ 2) ∂P ≤ ENNReal.ofReal C := by
  refine ⟨512 * Real.exp ((x + δ) / 8 + 1), by positivity, fun t ht => ?_⟩
  have h := sde_expmom hδ hB hX t ht
  have h2 : ENNReal.ofReal 512 * ∫⁻ ω, ENNReal.ofReal (Real.exp (X t ω / 16)) ∂P
      ≤ ENNReal.ofReal (512 * Real.exp ((x + δ) / 8 + 1)) := by
    rw [ENNReal.ofReal_mul (by norm_num)]; gcongr
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h2
  constructor
  · refine (lintegral_mono fun ω => ?_).trans h2
    rw [← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := Real.add_one_le_exp (X t ω / 16)
    have := hX.nonneg t ω
    linarith
  · refine (lintegral_mono fun ω => ?_).trans h2
    rw [← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 := hX.nonneg t ω
    have := Real.quadratic_le_exp_of_nonneg (x := X t ω / 16) (by positivity)
    nlinarith

end SdeMoment

end SB
end

section
open OMA.S_finance_adaptive_squared_bessel MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace SB
universe u

/-! ### SDE, part 3: the squared Bessel process on the fine grid -/

section Sde

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {W X : ℝ≥0 → Ω → ℝ} {δ x : ℝ}

lemma sde_qv_mul (ζ : Ω → ℝ) (G : ℝ → Ω → ℝ) (ω : Ω) :
    RC.qv (fun s ω => ζ ω * G s ω) ω = ENNReal.ofReal (ζ ω ^ 2) * RC.qv G ω := by
  unfold RC.qv
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun s => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]; ring_nf

lemma sde_tonelli [IsProbabilityMeasure P] (K : ℝ≥0 → Ω → ℝ) (hK : ∀ ω, Continuous fun t => K t ω)
    (hm : ∀ t, Measurable (K t)) (σ ρ : ℝ≥0) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ s : ℝ≥0, σ ≤ s → s ≤ ρ → ∫⁻ ω, ENNReal.ofReal (K s ω ^ 2) ∂P ≤ ENNReal.ofReal c) :
    ∫⁻ ω, RC.qv (RC.stepG K σ ρ) ω ∂P ≤ ENNReal.ofReal (c * (ρ - σ)) := by
  simp_rw [sde_qv_step]
  rw [lintegral_lintegral_swap]
  · calc _ ≤ ∫⁻ _ in Set.Ioc (σ:ℝ) ρ, ENNReal.ofReal c := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          have s0 : 0 ≤ s := σ.2.trans hs.1.le
          exact hb s.toNNReal (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s s0]; exact hs.1.le)
            (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s s0]; exact hs.2)
      _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hc]
  · have h := ((RC.H_joint K hK hm).comp (measurable_swap (α := Ω) (β := ℝ))).pow_const 2
    exact (ENNReal.measurable_ofReal.comp h).aemeasurable

lemma sde_real3 {u r D J : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hδ : 0 < δ) (h : D = δ * u + 2 * J) :
    |D| ≤ (δ * u + r) + 1 / r * J ^ 2 := by
  have h1 : 2 * |J| ≤ r + 1 / r * J ^ 2 := by
    have e : r + 1 / r * J ^ 2 - 2 * |J| = (|J| - r) ^ 2 / r := by
      rw [← sq_abs J]; field_simp; ring
    have : 0 ≤ (|J| - r) ^ 2 / r := by positivity
    linarith
  have h2 : 0 ≤ δ * u := by positivity
  rw [h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg h2, abs_mul, abs_two]
  linarith

lemma sde_abs (hδ : 0 < δ) (hB : IsBrownianSetup P 𝓕 W) (hX : IsSquaredBessel P 𝓕 W δ x X)
    {C : ℝ} (hC : 0 ≤ C) (hC1 : ∀ t : ℝ≥0, t ≤ 1 → ∫⁻ ω, ENNReal.ofReal (X t ω) ∂P ≤ ENNReal.ofReal C)
    {σ s : ℝ≥0} (h : σ ≤ s) (hs : s ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal |X s ω - X σ ω| ∂P
      ≤ ENNReal.ofReal ((δ + 4 * C + 1) * √((s:ℝ) - σ)) := by
  have := hB.prob
  rcases h.eq_or_lt with rfl | hlt
  · simp
  have hu : (0:ℝ) < s - σ := sub_pos.2 (by exact_mod_cast hlt)
  have hs1 : (s:ℝ) ≤ 1 := by exact_mod_cast hs
  have hσ0 : (0:ℝ) ≤ σ := σ.2
  obtain ⟨J, hJ, hJe⟩ := sde_incr hB hX h hs
  have hJ1 : IsItoIntegral P 𝓕 W (RC.stepG (sdeH X) σ s) J := by
    simpa only [one_mul] using hJ (fun _ => 1) measurable_const
  have hsq := sde_sq hB (sde_step_meas hX σ s) hJ1 (fun ω => sde_qv_fin _ _ _ _ (sde_Hc hX ω))
    (sde_qv_meas (RC.stepG_meas (sdeH X) (sde_Hc hX) (sde_Hm' hX) σ s)).aemeasurable
  have hq := sde_tonelli (P := P) (sdeH X) (sde_Hc hX) (sde_Hm' hX) σ s hC (fun r _ hr => by
    simp only [sdeH, Real.sq_sqrt (hX.nonneg _ _)]
    exact hC1 r (hr.trans hs))
  set u : ℝ := (s:ℝ) - σ with hu'
  set r : ℝ := √u with hr'
  have hr : 0 < r := Real.sqrt_pos.2 hu
  have hrr : r * r = u := Real.mul_self_sqrt hu.le
  have hsq' : ∫⁻ ω, ENNReal.ofReal (J ω ^ 2) ∂P ≤ ENNReal.ofReal (4 * (C * u)) := by
    refine hsq.trans ?_
    rw [ENNReal.ofReal_mul (by norm_num)]
    simpa using mul_le_mul_right hq 4
  calc ∫⁻ ω, ENNReal.ofReal |X s ω - X σ ω| ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (δ * u + r)
          + ENNReal.ofReal (1 / r) * ENNReal.ofReal (J ω ^ 2)) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hJe] with ω hω
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        exact ENNReal.ofReal_le_ofReal (sde_real3 hr hu.le hδ (by rw [hω]; ring))
    _ = ENNReal.ofReal (δ * u + r)
          + ENNReal.ofReal (1 / r) * ∫⁻ ω, ENNReal.ofReal (J ω ^ 2) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp
    _ ≤ ENNReal.ofReal (δ * u + r) + ENNReal.ofReal (1 / r) * ENNReal.ofReal (4 * (C * u)) := by
        gcongr
    _ = ENNReal.ofReal (δ * u + r + 1 / r * (4 * (C * u))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : 1 / r * (4 * (C * u)) = 4 * C * r := by rw [← hrr]; field_simp
        have r1 : r ≤ 1 := by rw [hr']; exact Real.sqrt_le_one.2 (by linarith)
        have e2 : δ * u ≤ δ * r := by
          rw [← hrr]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hr.le r1) hδ.le
        rw [e1]; linarith

lemma sde_real4 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (√a - √b) ^ 2 ≤ |a - b| := by
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 := Real.sqrt_nonneg a
  have h4 := Real.sqrt_nonneg b
  have e : |a - b| = |√a - √b| * (√a + √b) := by
    rw [← abs_of_nonneg (add_nonneg h3 h4), ← abs_mul]
    congr 1
    linear_combination -h1 + h2
  have h5 : |√a - √b| ≤ √a + √b := abs_le.2 ⟨by linarith, by linarith⟩
  rw [e, ← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)

/-- the one-step remainder, multiplied by a bounded weight known at the start -/
lemma sde_rem (hδ : 0 < δ) (hB : IsBrownianSetup P 𝓕 W) (hX : IsSquaredBessel P 𝓕 W δ x X)
    {C : ℝ} (hC : 0 ≤ C) (hC1 : ∀ t : ℝ≥0, t ≤ 1 → ∫⁻ ω, ENNReal.ofReal (X t ω) ∂P ≤ ENNReal.ofReal C)
    {σ ρ : ℝ≥0} (h : σ ≤ ρ) (hρ : ρ ≤ 1) (ζ : Ω → ℝ) (hζ : Measurable[𝓕 σ] ζ) {c : ℝ}
    (hc : ∀ ω, |ζ ω| ≤ c) : ∃ I : Ω → ℝ,
      (∀ᵐ ω ∂P, ζ ω * (X ρ ω - X σ ω - δ * (ρ - σ) - 2 * √(X σ ω) * (W ρ ω - W σ ω)) = 2 * I ω) ∧
      Integrable (fun ω => I ω ^ 2) P ∧
      ∫ ω, I ω ^ 2 ∂P ≤ 4 * (c ^ 2 * ((δ + 4 * C + 1) * √((ρ:ℝ) - σ) * (ρ - σ))) ∧
      ∫ ω, I ω ∂P = 0 := by
  have := hB.prob
  have hu : (0:ℝ) ≤ ρ - σ := sub_nonneg.2 (by exact_mod_cast h)
  obtain ⟨J, hJ, hJe⟩ := sde_incr hB hX h hρ
  set K : ℝ≥0 → Ω → ℝ := fun t ω => sdeH X t ω - sdeH X σ ω with hK
  have hKc : ∀ ω, Continuous fun t => K t ω := fun ω => (sde_Hc hX ω).sub continuous_const
  have hKm : ∀ t, Measurable (K t) := fun t => (sde_Hm' hX t).sub (sde_Hm' hX σ)
  have hζm : Measurable ζ := hζ.mono (𝓕.le σ) le_rfl
  let V : SimpleProcess 𝓕 := ⟨1, fun _ => σ, fun _ => ρ, fun _ => h,
    fun _ ω => -(ζ ω * sdeH X σ ω), fun _ => (hζ.mul (sde_Hm hX σ)).neg⟩
  have hV := RC.ito_add (fun ω => (sde_step_meas hX σ ρ ω).const_mul (ζ ω)) (hJ ζ hζ)
    (RC.ito_simple (P := P) (B := W) V)
  have hI : IsItoIntegral P 𝓕 W (fun s ω => ζ ω * RC.stepG K σ ρ s ω)
      (fun ω => ζ ω * J ω + V.integ W ω) := by
    refine sde_congr (fun ω => ae_of_all _ fun s => ?_) hV
    simp only [V, SimpleProcess.val, RC.stepG, hK, Set.indicator, univ_unique, sum_const,
      card_singleton, one_smul]
    split_ifs <;> ring
  have hGm := RC.stepG_meas K hKc hKm σ ρ
  have hq := sde_tonelli (P := P) K hKc hKm σ ρ (c := (δ + 4 * C + 1) * √((ρ:ℝ) - σ))
    (by positivity) (fun s hs1 hs2 => by
      refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
        (sde_real4 (hX.nonneg s ω) (hX.nonneg σ ω))).trans
        ((sde_abs hδ hB hX hC hC1 hs1 (hs2.trans hρ)).trans (ENNReal.ofReal_le_ofReal ?_))
      have : (s:ℝ) ≤ ρ := by exact_mod_cast hs2
      gcongr)
  have hL := sde_L2 (c := c ^ 2 * ((δ + 4 * C + 1) * √((ρ:ℝ) - σ) * (ρ - σ))) hB
    (fun ω => (hGm.comp (measurable_id.prodMk measurable_const)).const_mul (ζ ω)) hI
    (fun ω => by
      rw [sde_qv_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (sde_qv_fin _ _ _ _ (hKc ω)))
    (sde_qv_meas ((hζm.comp measurable_snd).mul hGm)).aemeasurable (by positivity) (by
      simp_rw [sde_qv_mul]
      rw [ENNReal.ofReal_mul (sq_nonneg c)]
      refine le_trans (lintegral_mono fun ω => mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (sq_le_sq' (by linarith [(abs_le.1 (hc ω)).1]) (abs_le.1 (hc ω)).2)) _) ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      exact hq)
  refine ⟨_, ?_, hL.1, hL.2.1, hL.2.2.2⟩
  filter_upwards [hJe] with ω hω
  simp only [V, SimpleProcess.integ, sdeH, univ_unique, sum_const, card_singleton, one_smul]
  rw [hω]; ring

end Sde

theorem coupled {Ω : Type u} {m : MeasurableSpace Ω} (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
    (W X : ℝ≥0 → Ω → ℝ) (δ x : ℝ) (hδ : 0 < δ) (hx : 0 < x) (hB : IsBrownianSetup P 𝓕 W)
    (hX : IsSquaredBessel P 𝓕 W δ x X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 0 < L →
      Noise P (fun i => 𝓕 (i / L)) L (fun i ω => W ((i + 1 : ℕ) / L) ω - W (i / L) ω) ∧
      Coupled P (fun i => 𝓕 (i / L)) δ x L C (fun i ω => W ((i + 1 : ℕ) / L) ω - W (i / L) ω)
        (fun i => X (i / L)) := by
  have := hB.prob
  obtain ⟨C, hC, hCm⟩ := sde_mom hδ hB hX
  have hC2 : 0 ≤ 16 * (δ + 4 * C + 1) := by positivity
  refine ⟨C + 16 * (δ + 4 * C + 1), by positivity, fun L hL => ?_⟩
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hL0' : (0:ℝ≥0) < L := by exact_mod_cast hL
  have hmono : ∀ i j : ℕ, i ≤ j → ((i:ℝ≥0) / L) ≤ (j:ℝ≥0) / L := fun i j hij => by gcongr
  have hone : ∀ i : ℕ, i ≤ L → ((i:ℝ≥0) / L) ≤ 1 := fun i hi => by
    rw [div_le_one hL0']; exact_mod_cast hi
  have hdiff : ∀ i : ℕ, ((((i+1 : ℕ) : ℝ≥0) / L : ℝ≥0) : ℝ) - (((i:ℝ≥0) / L : ℝ≥0) : ℝ)
      = 1 / L := fun i => by push_cast; ring
  have hpow : √(1 / (L:ℝ)) * (1 / L) = (1 / (L:ℝ)) ^ (3 / 2 : ℝ) := by
    have h0 : (0:ℝ) < 1 / L := by positivity
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add h0, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hrem : ∀ i < L, ∀ ζ : Ω → ℝ, Measurable[𝓕 (i / L)] ζ → ∀ c, (∀ ω, |ζ ω| ≤ c) →
      ∃ I : Ω → ℝ, (∀ᵐ ω ∂P, ζ ω * rem δ L (fun i ω => W ((i + 1 : ℕ) / L) ω - W (i / L) ω)
        (fun i => X (i / L)) i ω = 2 * I ω) ∧ Integrable (fun ω => I ω ^ 2) P ∧
        ∫ ω, I ω ^ 2 ∂P ≤ 4 * (c ^ 2 * ((δ + 4 * C + 1) * (1 / (L : ℝ)) ^ (3 / 2 : ℝ))) ∧
        ∫ ω, I ω ∂P = 0 := by
    intro i hi ζ hζ c hc
    obtain ⟨I, h1, h2, h3, h4⟩ := sde_rem hδ hB hX hC (fun t ht => (hCm t ht).1)
      (hmono i (i+1) (Nat.le_succ i)) (hone (i+1) hi) ζ hζ hc
    refine ⟨I, ?_, h2, ?_, h4⟩
    · filter_upwards [h1] with ω hω
      rw [← hω, hdiff]
      simp only [rem]
      ring
    · rw [hdiff, mul_assoc (δ + 4 * C + 1), hpow] at h3
      exact h3
  have hsqm : ∀ t : ℝ≥0, Measurable fun ω => X t ω ^ 2 := fun t =>
    ((hX.adapted t).mono (𝓕.le t) le_rfl).pow_const 2
  refine ⟨⟨hB.prob, fun i => 𝓕.le _, fun i j hij => 𝓕.mono (hmono i j hij), fun i => ?_,
    fun i => hB.indep _ _ (hmono i (i+1) (Nat.le_succ i)), fun i => ?_⟩,
    ⟨by positivity, fun i => hX.adapted _, fun i ω => hX.nonneg _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (hB.adapted _).sub ((hB.adapted _).mono (𝓕.mono (hmono i (i+1) (Nat.le_succ i))) le_rfl)
  · have h := (hB.brownian.hasLaw_sub (((i+1 : ℕ) : ℝ≥0) / L) ((i:ℝ≥0) / L)).map_eq
    have e : nndist ((((i+1 : ℕ) : ℝ≥0) / L : ℝ≥0) : ℝ) (((i:ℝ≥0) / L : ℝ≥0) : ℝ)
        = 1 / (L : ℝ≥0) := by
      apply NNReal.coe_injective
      rw [coe_nndist, Real.dist_eq, hdiff, abs_of_nonneg (by positivity)]
      simp
    have h' : P.map (fun ω => W (((i+1 : ℕ) : ℝ≥0) / L) ω - W ((i:ℝ≥0) / L) ω)
        = gaussianReal 0 (nndist ((((i+1 : ℕ) : ℝ≥0) / L : ℝ≥0) : ℝ) (((i:ℝ≥0) / L : ℝ≥0) : ℝ)) := h
    rw [e] at h'
    exact h'
  · simpa using sde_init hB hX
  · intro i hi
    refine ⟨(hsqm _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)]
    exact (hCm _ (hone i hi)).2.trans_lt ENNReal.ofReal_lt_top
  · intro i hi
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg _)
      (hsqm _).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((hCm _ (hone i hi)).2.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  · intro i hi
    obtain ⟨I, h1, h2, -, -⟩ := hrem i hi (fun _ => 1) measurable_const 1 (by simp)
    refine (h2.const_mul 4).congr ?_
    filter_upwards [h1] with ω hω
    rw [one_mul] at hω
    rw [hω]; ring
  · intro i hi
    obtain ⟨I, h1, h2, h3, -⟩ := hrem i hi (fun _ => 1) measurable_const 1 (by simp)
    have e : ∫ ω, rem δ L (fun i ω => W ((i + 1 : ℕ) / L) ω - W (i / L) ω)
        (fun i => X (i / L)) i ω ^ 2 ∂P = 4 * ∫ ω, I ω ^ 2 ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [h1] with ω hω
      rw [one_mul] at hω
      rw [hω]; ring
    rw [e]
    have hp : 0 ≤ (1 / (L : ℝ)) ^ (3 / 2 : ℝ) := by positivity
    have := mul_nonneg hC hp
    linarith
  · intro i hi ζ hζ ⟨c, hc⟩
    obtain ⟨I, h1, -, -, h4⟩ := hrem i hi ζ hζ c hc
    rw [integral_congr_ae h1, integral_const_mul, h4, mul_zero]

end SB
end

section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace SB

/-! ### OCC: real analysis -/

/-- The test function `2 + y - (y + a)^(1 - θ)`. -/
noncomputable def occ_hh (a θ y : ℝ) : ℝ := 2 + y - (y + a) ^ (1 - θ)
/-- Its first derivative. -/
noncomputable def occ_h1 (a θ y : ℝ) : ℝ := 1 - (1 - θ) * (y + a) ^ (-θ)
/-- Its second derivative. -/
noncomputable def occ_h2 (a θ y : ℝ) : ℝ := (1 - θ) * θ * (y + a) ^ (-θ - 1)
/-- Its third derivative. -/
noncomputable def occ_h3 (a θ y : ℝ) : ℝ := (1 - θ) * θ * ((-θ - 1) * (y + a) ^ (-θ - 2))

lemma occ_hd0 {a θ y : ℝ} (h : 0 < y + a) : HasDerivAt (occ_hh a θ) (occ_h1 a θ y) y := by
  have h1 : HasDerivAt (fun y : ℝ => y + a) 1 y := (hasDerivAt_id y).add_const a
  have h2 := h1.rpow_const (p := 1 - θ) (Or.inl h.ne')
  have h3 := ((hasDerivAt_id y).const_add 2).sub h2
  have e : 1 - 1 * (1 - θ) * (y + a) ^ (1 - θ - 1) = occ_h1 a θ y := by
    unfold occ_h1
    rw [show 1 - θ - 1 = -θ by ring]; ring
  rw [← e]
  exact h3

lemma occ_hd1 {a θ y : ℝ} (h : 0 < y + a) : HasDerivAt (occ_h1 a θ) (occ_h2 a θ y) y := by
  have h1 : HasDerivAt (fun y : ℝ => y + a) 1 y := (hasDerivAt_id y).add_const a
  have h2 := h1.rpow_const (p := -θ) (Or.inl h.ne')
  have h3 := (h2.const_mul (1 - θ)).const_sub 1
  have e : -((1 - θ) * (1 * -θ * (y + a) ^ (-θ - 1))) = occ_h2 a θ y := by
    unfold occ_h2; ring
  rw [← e]
  exact h3

lemma occ_hd2 {a θ y : ℝ} (h : 0 < y + a) : HasDerivAt (occ_h2 a θ) (occ_h3 a θ y) y := by
  have h1 : HasDerivAt (fun y : ℝ => y + a) 1 y := (hasDerivAt_id y).add_const a
  have h2 := h1.rpow_const (p := -θ - 1) (Or.inl h.ne')
  have h3 := h2.const_mul ((1 - θ) * θ)
  have e : (1 - θ) * θ * (1 * (-θ - 1) * (y + a) ^ (-θ - 1 - 1)) = occ_h3 a θ y := by
    unfold occ_h3
    rw [show -θ - 1 - 1 = -θ - 2 by ring]; ring
  rw [← e]
  exact h3

/-- Taylor to the second order, with a crude constant. -/
lemma occ_taylor {f f1 f2 f3 : ℝ → ℝ} {C y v : ℝ}
    (h1 : ∀ u ∈ Set.uIcc y v, HasDerivAt f (f1 u) u)
    (h2 : ∀ u ∈ Set.uIcc y v, HasDerivAt f1 (f2 u) u)
    (h3 : ∀ u ∈ Set.uIcc y v, HasDerivAt f2 (f3 u) u)
    (hC : ∀ u ∈ Set.uIcc y v, |f3 u| ≤ C) :
    |f v - (f y + f1 y * (v - y) + f2 y * (v - y) ^ 2 / 2)| ≤ C * |v - y| ^ 3 := by
  have hy : y ∈ Set.uIcc y v := Set.left_mem_uIcc
  have hv : v ∈ Set.uIcc y v := Set.right_mem_uIcc
  have hc : Convex ℝ (Set.uIcc y v) := convex_uIcc y v
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC y hy)
  have hd : ∀ u ∈ Set.uIcc y v, |u - y| ≤ |v - y| := fun u hu => Set.abs_sub_left_of_mem_uIcc hu
  have s1 : ∀ u ∈ Set.uIcc y v, |f2 u - f2 y| ≤ C * |v - y| := fun u hu => by
    have := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (h3 x hx).hasDerivWithinAt) hC hy hu
    exact this.trans (mul_le_mul_of_nonneg_left (hd u hu) C0)
  have s2 : ∀ u ∈ Set.uIcc y v, |f1 u - f1 y - f2 y * (u - y)| ≤ C * |v - y| ^ 2 := fun u hu => by
    have hG : ∀ x ∈ Set.uIcc y v, HasDerivWithinAt (fun s => f1 s - f2 y * (s - y))
        (f2 x - f2 y) (Set.uIcc y v) x := fun x hx => by
      have a1 : HasDerivAt (fun s : ℝ => s - y) 1 x := (hasDerivAt_id x).sub_const y
      have := (h2 x hx).sub (a1.const_mul (f2 y))
      refine (this.congr_deriv ?_).hasDerivWithinAt
      ring
    have := hc.norm_image_sub_le_of_norm_hasDerivWithin_le hG s1 hy hu
    have e : f1 u - f1 y - f2 y * (u - y) = f1 u - f2 y * (u - y) - (f1 y - f2 y * (y - y)) := by
      ring
    rw [e]
    refine this.trans ?_
    calc C * |v - y| * ‖u - y‖ ≤ C * |v - y| * |v - y| :=
          mul_le_mul_of_nonneg_left (hd u hu) (by positivity)
      _ = C * |v - y| ^ 2 := by ring
  have hG : ∀ x ∈ Set.uIcc y v, HasDerivWithinAt
      (fun s => f s - f1 y * (s - y) - f2 y * (s - y) ^ 2 / 2)
      (f1 x - f1 y - f2 y * (x - y)) (Set.uIcc y v) x := fun x hx => by
    have a1 : HasDerivAt (fun s : ℝ => s - y) 1 x := (hasDerivAt_id x).sub_const y
    have := ((h1 x hx).sub (a1.const_mul (f1 y))).sub (((a1.pow 2).const_mul (f2 y)).div_const 2)
    refine (this.congr_deriv ?_).hasDerivWithinAt
    push_cast; ring
  have := hc.norm_image_sub_le_of_norm_hasDerivWithin_le hG s2 hy hv
  have e : f v - (f y + f1 y * (v - y) + f2 y * (v - y) ^ 2 / 2) =
      f v - f1 y * (v - y) - f2 y * (v - y) ^ 2 / 2 -
        (f y - f1 y * (y - y) - f2 y * (y - y) ^ 2 / 2) := by ring
  rw [e]
  refine this.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs]; ring

lemma occ_hh_ge {a θ y : ℝ} (a0 : 0 < a) (a1 : a ≤ 1 / 2) (θ0 : 0 < θ) (θ1 : θ < 1) (hy : 0 ≤ y) :
    1 / 2 ≤ occ_hh a θ y := by
  have h : (y + a) ^ (1 - θ) ≤ 1 + (y + a) := by
    rcases le_total (y + a) 1 with h | h
    · have := Real.rpow_le_one (by positivity) h (by linarith : (0 : ℝ) ≤ 1 - θ)
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le h (by linarith : 1 - θ ≤ 1)
      rw [Real.rpow_one] at this
      linarith
  unfold occ_hh
  linarith

lemma occ_hh_le {a θ y : ℝ} (a0 : 0 < a) (hy : 0 ≤ y) : occ_hh a θ y ≤ 2 + y := by
  have := Real.rpow_nonneg (by positivity : 0 ≤ y + a) (1 - θ)
  unfold occ_hh
  linarith

lemma occ_h2_nonneg {a θ y : ℝ} (a0 : 0 < a) (θ0 : 0 < θ) (θ1 : θ < 1) (hy : 0 ≤ y) :
    0 ≤ occ_h2 a θ y := by
  unfold occ_h2
  have := Real.rpow_nonneg (by positivity : 0 ≤ y + a) (-θ - 1)
  have : 0 < 1 - θ := by linarith
  positivity

lemma occ_h2_le {a θ y : ℝ} (a0 : 0 < a) (θ0 : 0 < θ) (θ1 : θ < 1) (hy : 0 ≤ y) :
    occ_h2 a θ y ≤ a ^ (-θ - 1) := by
  unfold occ_h2
  have h1 : (y + a) ^ (-θ - 1) ≤ a ^ (-θ - 1) :=
    Real.rpow_le_rpow_of_nonpos a0 (by linarith) (by linarith)
  have h2 := Real.rpow_nonneg (by positivity : 0 ≤ y + a) (-θ - 1)
  have h3 : (1 - θ) * θ ≤ 1 := by nlinarith
  calc (1 - θ) * θ * (y + a) ^ (-θ - 1) ≤ 1 * (y + a) ^ (-θ - 1) :=
        mul_le_mul_of_nonneg_right h3 h2
    _ ≤ _ := by rw [one_mul]; exact h1

lemma occ_h1_abs {a θ y : ℝ} (a0 : 0 < a) (θ0 : 0 < θ) (θ1 : θ < 1) (hy : 0 ≤ y) :
    |occ_h1 a θ y| ≤ 1 + a ^ (-θ) := by
  unfold occ_h1
  have h1 : (y + a) ^ (-θ) ≤ a ^ (-θ) :=
    Real.rpow_le_rpow_of_nonpos a0 (by linarith) (by linarith)
  have h2 := Real.rpow_nonneg (by positivity : 0 ≤ y + a) (-θ)
  have h3 : (1 - θ) * (y + a) ^ (-θ) ≤ 1 * (y + a) ^ (-θ) :=
    mul_le_mul_of_nonneg_right (by linarith) h2
  have h4 : 0 ≤ (1 - θ) * (y + a) ^ (-θ) := mul_nonneg (by linarith) h2
  rw [abs_le]
  constructor <;> linarith

lemma occ_h3_abs {a θ y : ℝ} (a0 : 0 < a) (θ0 : 0 < θ) (θ1 : θ < 1) (hy : 0 ≤ y) :
    |occ_h3 a θ y| ≤ 2 * a ^ (-θ - 2) := by
  unfold occ_h3
  have h1 : (y + a) ^ (-θ - 2) ≤ a ^ (-θ - 2) :=
    Real.rpow_le_rpow_of_nonpos a0 (by linarith) (by linarith)
  have h2 := Real.rpow_nonneg (by positivity : 0 ≤ y + a) (-θ - 2)
  have h3 : |(1 - θ) * θ| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have h4 : |-θ - 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_mul (-θ - 1), abs_of_nonneg h2]
  calc |(1 - θ) * θ| * (|-θ - 1| * (y + a) ^ (-θ - 2)) ≤ 1 * (2 * (y + a) ^ (-θ - 2)) := by
        gcongr
    _ ≤ _ := by linarith

/-- An affine lower bound turned into a cubic one. -/
lemma occ_cubic_pos {B q s : ℝ} (hB : 0 < B) (hq : 1 / 2 ≤ q) (hs : 0 ≤ s) :
    0 ≤ q - B * s + 4 * B ^ 3 * s ^ 3 := by
  have e : 4 * B ^ 3 * s ^ 3 = 4 * (B * s) ^ 3 := by ring
  have h0 : 0 ≤ B * s := by positivity
  rw [e]
  generalize B * s = r at *
  rcases le_total r (1 / 2) with h | h
  · have : 0 ≤ r ^ 3 := by positivity
    linarith
  · have : 0 ≤ r * ((2 * r - 1) * (2 * r + 1)) :=
      mul_nonneg h0 (mul_nonneg (by linarith) (by linarith))
    nlinarith

/-- The cubic majorant. -/
noncomputable def occ_Q (a θ C y d : ℝ) : ℝ :=
  occ_hh a θ y + occ_h1 a θ y * d + occ_h2 a θ y * d ^ 2 / 2 + C * |d| ^ 3

lemma occ_cubic {a θ : ℝ} (a0 : 0 < a) (a1 : a ≤ 1 / 2) (θ0 : 0 < θ) (θ1 : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 ≤ y → ∀ d : ℝ, 0 ≤ occ_Q a θ C y d ∧
      (0 ≤ y + d → occ_hh a θ (y + d) ≤ occ_Q a θ C y d) := by
  have hB : 0 < 1 + a ^ (-θ) := by have := Real.rpow_pos_of_pos a0 (-θ); linarith
  have hC1 : 0 ≤ 2 * a ^ (-θ - 2) := by have := Real.rpow_pos_of_pos a0 (-θ - 2); linarith
  refine ⟨2 * a ^ (-θ - 2) + 4 * (1 + a ^ (-θ)) ^ 3, by positivity, fun y hy d => ⟨?_, fun hd => ?_⟩⟩
  · have h1 := occ_cubic_pos (s := |d|) hB (occ_hh_ge a0 a1 θ0 θ1 hy) (abs_nonneg d)
    have h2 : -((1 + a ^ (-θ)) * |d|) ≤ occ_h1 a θ y * d := by
      have := mul_le_mul_of_nonneg_right (occ_h1_abs a0 θ0 θ1 hy) (abs_nonneg d)
      rw [← abs_mul] at this
      exact (neg_le_neg this).trans (neg_abs_le _)
    have h3 : 0 ≤ occ_h2 a θ y * d ^ 2 / 2 := by
      have := occ_h2_nonneg a0 θ0 θ1 hy
      positivity
    have h4 : 0 ≤ 2 * a ^ (-θ - 2) * |d| ^ 3 := by positivity
    unfold occ_Q
    rw [add_mul]
    linarith
  · have hpos : ∀ u ∈ Set.uIcc y (y + d), 0 ≤ u := fun u hu => by
      have := hu.1
      exact (le_min hy hd).trans this
    have := occ_taylor (f := occ_hh a θ) (f1 := occ_h1 a θ) (f2 := occ_h2 a θ) (f3 := occ_h3 a θ)
      (C := 2 * a ^ (-θ - 2)) (y := y) (v := y + d)
      (fun u hu => occ_hd0 (by have := hpos u hu; linarith))
      (fun u hu => occ_hd1 (by have := hpos u hu; linarith))
      (fun u hu => occ_hd2 (by have := hpos u hu; linarith))
      (fun u hu => occ_h3_abs a0 θ0 θ1 (hpos u hu))
    rw [add_sub_cancel_left] at this
    have h1 := (abs_le.1 this).2
    have h4 : 0 ≤ 4 * (1 + a ^ (-θ)) ^ 3 * |d| ^ 3 := by positivity
    unfold occ_Q
    rw [add_mul]
    linarith

/-! The generator inequality. -/

/-- The constant `c₁`. -/
noncomputable def Par.occ_c (p : Par) : ℝ := (1 - p.θ) * (p.δ - 2 * p.θ) / 6

lemma occ_th1 {p : Par} {x : ℝ} (h : p.Ok x) : p.θ < 1 := by
  have := h.θδ; have := h.δ2; linarith

lemma occ_c_pos {p : Par} {x : ℝ} (h : p.Ok x) : 0 < p.occ_c := by
  have h1 := occ_th1 h
  have h2 := h.θδ
  unfold Par.occ_c
  have : 0 < 1 - p.θ := by linarith
  have : 0 < p.δ - 2 * p.θ := by linarith
  positivity

lemma occ_c_le {p : Par} {x : ℝ} (h : p.Ok x) : p.occ_c ≤ 1 := by
  have h1 := occ_th1 h
  have h2 := h.θδ
  have h3 := h.δ2
  have h4 := h.θ0
  unfold Par.occ_c
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - p.θ) (by linarith : 0 ≤ p.δ - 2 * p.θ)]

/-- `u ≤ 3 c` gives `u^(-θ) ≥ c^(-θ)/3`. -/
lemma occ_pow_cmp {u c θ : ℝ} (hu : 0 < u) (hc : 0 < c) (huc : u ≤ 3 * c) (θ0 : 0 < θ) (θ1 : θ < 1) :
    c ^ (-θ) / 3 ≤ u ^ (-θ) := by
  have h1 : (3 * c) ^ (-θ) ≤ u ^ (-θ) := Real.rpow_le_rpow_of_nonpos hu huc (by linarith)
  rw [Real.mul_rpow (by norm_num) hc.le] at h1
  have h2 : (3 : ℝ) ^ (-1 : ℝ) ≤ 3 ^ (-θ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_neg_one] at h2
  have h3 : 0 < c ^ (-θ) := Real.rpow_pos_of_pos hc _
  have := mul_le_mul_of_nonneg_right h2 h3.le
  linarith

/-- The algebra of the generator for big values. -/
lemma occ_gen_alg {δ θ y a t A u : ℝ} (δ0 : 0 < δ) (θ0 : 0 < θ) (θ1 : θ < 1)
    (ha : 0 < a) (t0 : 0 ≤ t) (ht : 4 * t ≤ (δ - 2 * θ) * y)
    (hA : y = A + (δ - 1) * t) (hu : u = y + a) :
    (δ - 2 * θ) / 2 * u ≤ δ * u - 2 * θ * A := by
  have e : A = y - (δ - 1) * t := by linarith
  have h1 : -t ≤ (δ - 1) * t := by nlinarith
  have h2 : -(2 * θ * t) ≤ 2 * θ * ((δ - 1) * t) := by nlinarith
  have h3 : 2 * θ * t ≤ 2 * t := by nlinarith
  have h4 : 0 < δ * a := by positivity
  have h5 : 0 < θ * a := by positivity
  subst hu
  rw [e]
  nlinarith

lemma occ_gen {p : Par} {x z t b : ℝ} (h : p.Ok x) (z0 : 0 ≤ z) (hg : p.Good z b) (t0 : 0 ≤ t)
    (ht : t ≤ p.h z) :
    p.δ * occ_h1 p.a p.θ (p.Y z t b) + 2 * occ_h2 p.a p.θ (p.Y z t b) * p.al z b ^ 2
      ≤ p.δ + p.occ_c - p.occ_c * p.g z := by
  have hθ1 := occ_th1 h
  have hθδ := h.θδ
  have hθ0 := h.θ0
  have hδ0 := h.δ0
  have ha0 := h.a0
  have hc := occ_c_pos h
  have hβ : 0 < 1 - p.θ := by linarith
  have key : ∀ y, 0 ≤ y → p.δ * occ_h1 p.a p.θ y + 2 * occ_h2 p.a p.θ y * p.al z b ^ 2 =
      p.δ - (1 - p.θ) * (y + p.a) ^ (-p.θ - 1) * (p.δ * (y + p.a) - 2 * p.θ * p.al z b ^ 2) := by
    intro y hy
    have hu : 0 < y + p.a := by linarith
    have e : (y + p.a) ^ (-p.θ) = (y + p.a) ^ (-p.θ - 1) * (y + p.a) := by
      rw [Real.rpow_sub_one hu.ne']; field_simp
    unfold occ_h1 occ_h2
    rw [e]; ring
  rcases le_or_gt z p.a with hz | hz
  · obtain ⟨h1, h2, h3, h4⟩ := det_small (b := b) h z0 hz t0 ht
    have hgz : p.g z = p.a ^ (-p.θ) := by
      unfold Par.g Par.c
      rw [max_eq_right hz, min_eq_left (by have := h.a1; linarith)]
    rw [h1]
    have hu : 0 < p.Y z t b + p.a := by linarith
    have h5 := occ_pow_cmp hu ha0 (by linarith) hθ0 hθ1
    have h6 : p.occ_c * p.g z ≤ p.δ * ((1 - p.θ) * (p.Y z t b + p.a) ^ (-p.θ)) := by
      rw [hgz]
      have h7 : 0 < p.a ^ (-p.θ) := Real.rpow_pos_of_pos ha0 _
      calc p.occ_c * p.a ^ (-p.θ) ≤ p.δ * (1 - p.θ) / 3 * p.a ^ (-p.θ) := by
            refine mul_le_mul_of_nonneg_right ?_ h7.le
            unfold Par.occ_c
            nlinarith [mul_pos hβ hδ0, mul_pos hβ hθ0]
        _ = p.δ * (1 - p.θ) * (p.a ^ (-p.θ) / 3) := by ring
        _ ≤ p.δ * (1 - p.θ) * (p.Y z t b + p.a) ^ (-p.θ) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = _ := by ring
    unfold occ_h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    linarith
  · obtain ⟨h1, h2, h3, h4, h5⟩ := det_big h hz hg t0 ht
    have hy : 0 ≤ p.Y z t b := by linarith
    have hu : 0 < p.Y z t b + p.a := by linarith
    have hM := M_pos h
    have ht4 : 4 * t ≤ (p.δ - 2 * p.θ) * p.Y z t b := by
      have m1 := h_le_div h hz.le
      have m2 := h.M2
      have hdp : 0 < p.δ - 2 * p.θ := by linarith
      rw [div_le_iff₀ hdp] at m2
      rw [le_div_iff₀ hM] at m1
      have m3 : 8 * p.h z ≤ (p.δ - 2 * p.θ) * z := by
        have hh0 := h_pos h z
        have := mul_le_mul_of_nonneg_right m2 hh0.le
        have := mul_le_mul_of_nonneg_left m1 hdp.le
        nlinarith
      have m4 := mul_le_mul_of_nonneg_left h3 hdp.le
      linarith
    have ga := occ_gen_alg hδ0 hθ0 hθ1 ha0 t0 ht4 h5 rfl
    rw [key _ hy]
    have hv : 0 < (p.Y z t b + p.a) ^ (-p.θ - 1) := Real.rpow_pos_of_pos hu _
    have e : (p.Y z t b + p.a) ^ (-p.θ) = (p.Y z t b + p.a) ^ (-p.θ - 1) * (p.Y z t b + p.a) := by
      rw [Real.rpow_sub_one hu.ne']; field_simp
    have h7 : 3 * p.occ_c * (p.Y z t b + p.a) ^ (-p.θ) ≤ (1 - p.θ) * (p.Y z t b + p.a) ^ (-p.θ - 1) *
        (p.δ * (p.Y z t b + p.a) - 2 * p.θ * p.al z b ^ 2) := by
      have := mul_le_mul_of_nonneg_left ga (mul_pos hβ hv).le
      refine le_trans (le_of_eq ?_) this
      rw [e]; unfold Par.occ_c; ring
    have h8 : p.occ_c * (p.g z - 1) ≤ 3 * p.occ_c * (p.Y z t b + p.a) ^ (-p.θ) := by
      have h9 : 0 < (p.Y z t b + p.a) ^ (-p.θ) := Real.rpow_pos_of_pos hu _
      rcases le_total z 1 with hz1 | hz1
      · have hgz : p.g z = z ^ (-p.θ) := by
          unfold Par.g Par.c
          rw [max_eq_left hz.le, min_eq_left hz1]
        have := occ_pow_cmp hu (ha0.trans hz) (by linarith) hθ0 hθ1
        rw [hgz]
        have := mul_le_mul_of_nonneg_left this hc.le
        nlinarith
      · have hgz : p.g z = 1 := by
          unfold Par.g Par.c
          rw [min_eq_right (hz1.trans (le_max_left _ _)), Real.one_rpow]
        rw [hgz]
        have : 0 ≤ 3 * p.occ_c * (p.Y z t b + p.a) ^ (-p.θ) := by positivity
        linarith
    linarith

/-- For weights above `1` the value is small. -/
lemma occ_g_hh {p : Par} {x z t b : ℝ} (h : p.Ok x) (z0 : 0 ≤ z) (hg : p.Good z b) (t0 : 0 ≤ t)
    (ht : t ≤ p.h z) :
    p.occ_c / 4 * p.g z * occ_hh p.a p.θ (p.Y z t b) ≤
      p.occ_c * p.g z + p.occ_c / 4 * occ_hh p.a p.θ (p.Y z t b) := by
  have hc := occ_c_pos h
  have hg1 := g_ge_one h z
  have hh0 : ∀ y, 0 ≤ y → 0 ≤ occ_hh p.a p.θ y := fun y hy =>
    le_trans (by norm_num) (occ_hh_ge h.a0 h.a1 h.θ0 (occ_th1 h) hy)
  have small : 0 ≤ p.Y z t b → p.Y z t b ≤ 2 → p.occ_c / 4 * p.g z * occ_hh p.a p.θ (p.Y z t b) ≤
      p.occ_c * p.g z + p.occ_c / 4 * occ_hh p.a p.θ (p.Y z t b) := fun hy hy2 => by
    have h1 := occ_hh_le (θ := p.θ) h.a0 hy
    have h2 := hh0 _ hy
    have h3 : 0 ≤ p.occ_c / 4 * p.g z := by positivity
    have h4 := mul_le_mul_of_nonneg_left (h1.trans (by linarith : 2 + p.Y z t b ≤ 4)) h3
    have h5 : 0 ≤ p.occ_c / 4 * occ_hh p.a p.θ (p.Y z t b) := by positivity
    linarith
  rcases le_or_gt z p.a with hz | hz
  · obtain ⟨-, -, h3, h4⟩ := det_small (b := b) h z0 hz t0 ht
    exact small h3 (by have := h.a1; linarith)
  · obtain ⟨-, -, h3, h4, -⟩ := det_big h hz hg t0 ht
    rcases le_total z 1 with hz1 | hz1
    · exact small (by linarith) (by linarith)
    · have hgz : p.g z = 1 := by
        unfold Par.g Par.c
        rw [min_eq_right (hz1.trans (le_max_left _ _)), Real.one_rpow]
      rw [hgz]; linarith

/-- Bounds for the value and the coefficient. -/
lemma occ_Y_bd {p : Par} {x z t b : ℝ} (h : p.Ok x) (z0 : 0 ≤ z) (zK : z ≤ p.K) (hg : p.Good z b)
    (t0 : 0 ≤ t) (ht : t ≤ p.h z) :
    0 ≤ p.Y z t b ∧ p.Y z t b ≤ 2 * p.K + 1 ∧ |p.al z b| ≤ 5 / 4 * √p.K := by
  have hK : 0 ≤ p.K := h.x0.le.trans h.xK
  rcases le_or_gt z p.a with hz | hz
  · obtain ⟨h1, -, h3, h4⟩ := det_small (b := b) h z0 hz t0 ht
    refine ⟨h3, by have := h.a1; linarith, ?_⟩
    rw [h1, abs_zero]; positivity
  · obtain ⟨h1, h2, h3, h4, -⟩ := det_big h hz hg t0 ht
    have h5 : √z ≤ √p.K := Real.sqrt_le_sqrt zK
    have h6 : 0 ≤ √z := Real.sqrt_nonneg _
    refine ⟨by linarith, by linarith, ?_⟩
    rw [abs_of_nonneg (by linarith)]
    linarith

end SB
end

section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace SB

/-! ### OCC: one fine step from a frozen state -/

/-- A sixth absolute moment of the standard Gaussian law. -/
noncomputable def occ_m6 : ℝ := ∫ n, (1 + |n|) ^ 6 ∂(gaussianReal 0 1)

lemma occ_memLp_id (k : ℕ) : MemLp (fun n : ℝ => n) (k : ℝ≥0∞) (gaussianReal 0 1) :=
  memLp_id_gaussianReal' (k : ℝ≥0∞) (ENNReal.natCast_ne_top k)

lemma occ_memLp_abs (k : ℕ) : MemLp (fun n : ℝ => 1 + |n|) (k : ℝ≥0∞) (gaussianReal 0 1) := by
  have h1 := (occ_memLp_id k).abs
  have h2 : MemLp (fun _ : ℝ => (1 : ℝ)) (k : ℝ≥0∞) (gaussianReal 0 1) := memLp_const 1
  exact h2.add h1

lemma occ_pow_int (k : ℕ) (hk : k ≠ 0) :
    Integrable (fun n : ℝ => (1 + |n|) ^ k) (gaussianReal 0 1) := by
  have h1 : Integrable (fun n : ℝ => ‖1 + |n|‖ ^ k) (gaussianReal 0 1) :=
    (occ_memLp_abs k).integrable_norm_pow hk
  have e : (fun n : ℝ => (1 + |n|) ^ k) = fun n : ℝ => ‖1 + |n|‖ ^ k := by
    funext n
    rw [Real.norm_of_nonneg (by positivity)]
  rw [e]
  exact h1

lemma occ_m6_int : Integrable (fun n : ℝ => (1 + |n|) ^ 6) (gaussianReal 0 1) :=
  occ_pow_int 6 (by norm_num)

lemma occ_m6_nonneg : 0 ≤ occ_m6 := integral_nonneg fun n => by positivity

/-- Gaussian integral of the majorant. -/
lemma occ_lint (α β γ κ : ℝ) (h0 : ∀ n : ℝ, 0 ≤ α + β * n + γ * n ^ 2 + κ * (1 + |n|) ^ 6) :
    ∫⁻ n, ENNReal.ofReal (α + β * n + γ * n ^ 2 + κ * (1 + |n|) ^ 6) ∂(gaussianReal 0 1) =
      ENNReal.ofReal (α + γ + κ * occ_m6) := by
  have h1 : MemLp (fun n : ℝ => n) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)
  have i1 : Integrable (fun n : ℝ => β * n) (gaussianReal 0 1) :=
    (h1.integrable (by norm_num)).const_mul β
  have i2 : Integrable (fun n : ℝ => γ * n ^ 2) (gaussianReal 0 1) := h1.integrable_sq.const_mul γ
  have i3 : Integrable (fun n : ℝ => κ * (1 + |n|) ^ 6) (gaussianReal 0 1) :=
    occ_m6_int.const_mul κ
  have i0 : Integrable (fun _ : ℝ => α) (gaussianReal 0 1) := integrable_const α
  have e1 : ∫ n : ℝ, n ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  have e2 : ∫ n : ℝ, n ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h2 := variance_of_integral_eq_zero (X := fun n : ℝ => n) (μ := gaussianReal 0 1)
      measurable_id.aemeasurable e1
    rw [variance_fun_id_gaussianReal] at h2
    simpa using h2.symm
  have i4 : Integrable (fun n : ℝ => α + β * n + γ * n ^ 2 + κ * (1 + |n|) ^ 6) (gaussianReal 0 1) :=
    ((i0.add i1).add i2).add i3
  rw [← ofReal_integral_eq_lintegral_ofReal i4 (Eventually.of_forall h0)]
  congr 1
  have a1 := integral_add ((i0.add i1).add i2) i3
  have a2 := integral_add (i0.add i1) i2
  have a3 := integral_add i0 i1
  simp only [Pi.add_apply] at a1 a2 a3
  rw [a1, a2, a3, integral_const_mul, integral_const_mul, integral_const_mul, e1, e2]
  simp [occ_m6]

/-- The terms of second and third order. -/
lemma occ_poly {s n A v B C k e d : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (hA : |A| ≤ k)
    (v0 : 0 ≤ v) (vB : v ≤ B) (C0 : 0 ≤ C) (he : |e| ≤ 1)
    (hd : d = 2 * A * (s * n) + (s * n) ^ 2 + e * s ^ 2) :
    v * d ^ 2 / 2 + C * |d| ^ 3 ≤ 2 * v * A ^ 2 * s ^ 2 * n ^ 2 +
      (B / 2 * (4 * k + 1) + C * (2 * k + 1) ^ 3) * s ^ 3 * (1 + |n|) ^ 6 := by
  have k0 : 0 ≤ k := (abs_nonneg _).trans hA
  have hn := abs_nonneg n
  have hs3 : 0 ≤ s ^ 3 := by positivity
  obtain ⟨m, hm⟩ : ∃ m, m = 1 + |n| := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = n ^ 2 + e := ⟨_, rfl⟩
  rw [← hm]
  have m1 : 1 ≤ m := by linarith
  have m0 : 0 ≤ m := by linarith
  have nm : |n| ≤ m := by linarith
  have qm : |q| ≤ m ^ 2 := by
    rw [hq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg n), ← sq_abs n, hm]
    nlinarith
  have hAn : |A * n| ≤ k * m := by
    rw [abs_mul]; exact mul_le_mul hA nm hn k0
  have hd' : d = s * (2 * (A * n)) + s ^ 2 * q := by rw [hd, hq]; ring
  have m2 : m ≤ m ^ 2 := by nlinarith
  have hs2 : s ^ 2 ≤ s := by nlinarith
  have hdb : |d| ≤ s * (m ^ 2 * (2 * k + 1)) := by
    rw [hd']
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul s, abs_mul 2, abs_mul (s ^ 2), abs_of_nonneg s0, abs_of_nonneg (sq_nonneg s), abs_two]
    have b1 : s * (2 * |A * n|) ≤ s * (2 * (k * m ^ 2)) := by
      have : k * m ≤ k * m ^ 2 := mul_le_mul_of_nonneg_left m2 k0
      exact mul_le_mul_of_nonneg_left (by linarith) s0
    have b2 : s ^ 2 * |q| ≤ s * m ^ 2 := mul_le_mul hs2 qm (abs_nonneg _) s0
    calc _ ≤ s * (2 * (k * m ^ 2)) + s * m ^ 2 := add_le_add b1 b2
      _ = _ := by ring
  have h3 : |d| ^ 3 ≤ (2 * k + 1) ^ 3 * s ^ 3 * m ^ 6 := by
    calc |d| ^ 3 ≤ (s * (m ^ 2 * (2 * k + 1))) ^ 3 := pow_le_pow_left₀ (abs_nonneg d) hdb 3
      _ = _ := by ring
  have m36 : m ^ 3 ≤ m ^ 6 := pow_le_pow_right₀ m1 (by norm_num)
  have m46 : m ^ 4 ≤ m ^ 6 := pow_le_pow_right₀ m1 (by norm_num)
  have h2 : d ^ 2 ≤ 4 * A ^ 2 * s ^ 2 * n ^ 2 + (4 * k + 1) * s ^ 3 * m ^ 6 := by
    have e1 : d ^ 2 = 4 * A ^ 2 * s ^ 2 * n ^ 2 + s ^ 3 * (4 * (A * n * q)) + s * (s ^ 3 * q ^ 2) := by
      rw [hd']; ring
    have b1 : A * n * q ≤ k * m ^ 6 := by
      calc A * n * q ≤ |A * n * q| := le_abs_self _
        _ = |A * n| * |q| := abs_mul _ _
        _ ≤ k * m * m ^ 2 := mul_le_mul hAn qm (abs_nonneg _) (by positivity)
        _ = k * m ^ 3 := by ring
        _ ≤ k * m ^ 6 := mul_le_mul_of_nonneg_left m36 k0
    have b2 : q ^ 2 ≤ m ^ 6 := by
      calc q ^ 2 = |q| ^ 2 := (sq_abs q).symm
        _ ≤ (m ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg q) qm 2
        _ = m ^ 4 := by ring
        _ ≤ m ^ 6 := m46
    have b3 : s ^ 3 * (4 * (A * n * q)) ≤ s ^ 3 * (4 * (k * m ^ 6)) :=
      mul_le_mul_of_nonneg_left (by linarith) hs3
    have b4 : s * (s ^ 3 * q ^ 2) ≤ 1 * (s ^ 3 * m ^ 6) :=
      mul_le_mul s1 (mul_le_mul_of_nonneg_left b2 hs3) (by positivity) (by norm_num)
    rw [e1]
    calc _ ≤ 4 * A ^ 2 * s ^ 2 * n ^ 2 + s ^ 3 * (4 * (k * m ^ 6)) + 1 * (s ^ 3 * m ^ 6) := by
          linarith
      _ = _ := by ring
  have h4 := mul_le_mul_of_nonneg_left h3 C0
  have h5 := mul_le_mul_of_nonneg_left h2 v0
  have h6 : v * ((4 * k + 1) * s ^ 3 * m ^ 6) ≤ B * ((4 * k + 1) * s ^ 3 * m ^ 6) :=
    mul_le_mul_of_nonneg_right vB (by positivity)
  calc v * d ^ 2 / 2 + C * |d| ^ 3
      ≤ (v * (4 * A ^ 2 * s ^ 2 * n ^ 2) + B * ((4 * k + 1) * s ^ 3 * m ^ 6)) / 2 +
        C * ((2 * k + 1) ^ 3 * s ^ 3 * m ^ 6) := by
        rw [mul_add] at h5
        linarith
    _ = _ := by ring

/-- The scaled Gaussian law. -/
lemma occ_scale {L : ℕ} (hL : 0 < L) :
    gaussianReal 0 (1 / (L : ℝ≥0)) = (gaussianReal 0 1).map (fun n => 1 / √(L : ℝ) * n) := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    have : (0 : ℝ) < L := by exact_mod_cast hL
    simp [Real.sq_sqrt this.le]

/-- The value after the step on the event that the increment is small. -/
noncomputable def Par.occ_S (p : Par) (ι : ℝ) (q : (ℝ × ℝ × ℝ) × ℝ) : ℝ≥0∞ :=
  Set.indicator {q : (ℝ × ℝ × ℝ) × ℝ | p.Good q.1.1 (q.1.2.2 + q.2)}
    (fun q => ENNReal.ofReal (occ_hh p.a p.θ (p.Y q.1.1 (q.1.2.1 + ι) (q.1.2.2 + q.2)))) q

lemma occ_S_meas (p : Par) (ι : ℝ) : Measurable (p.occ_S ι) := by
  unfold Par.occ_S
  have h1 : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ => (q.1.1, q.1.2.2 + q.2) := by fun_prop
  have h2 : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ => (q.1.1, q.1.2.1 + ι, q.1.2.2 + q.2) := by fun_prop
  have h3 : Measurable (occ_hh p.a p.θ) := by unfold occ_hh; fun_prop
  exact ((h3.comp ((Y_meas p).comp h2)).ennreal_ofReal).indicator (h1 (good_meas p))

lemma occ_S_le {p : Par} {ι z t b y B : ℝ}
    (hB : p.Good z (b + y) → occ_hh p.a p.θ (p.Y z (t + ι) (b + y)) ≤ B) :
    p.occ_S ι ((z, t, b), y) ≤ ENNReal.ofReal B := by
  unfold Par.occ_S
  by_cases h : p.Good z (b + y)
  · rw [Set.indicator_of_mem (by exact h)]
    exact ENNReal.ofReal_le_ofReal (hB h)
  · rw [Set.indicator_of_notMem (by exact h)]
    exact zero_le

theorem occ_step {p : Par} {x : ℝ} (h : p.Ok x) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 0 < L →
    ∀ z t b : ℝ, 0 ≤ z → z ≤ p.K → p.Good z b → 0 ≤ t → t + 1 / L ≤ p.h z →
      ∫⁻ y, p.occ_S (1 / L) ((z, t, b), y) ∂(gaussianReal 0 (1 / (L : ℝ≥0))) ≤
        ENNReal.ofReal (occ_hh p.a p.θ (p.Y z t b) +
          1 / L * (p.δ + p.occ_c - p.occ_c * p.g z) + C * (1 / √(L : ℝ)) ^ 3) := by
  have hθ1 := occ_th1 h
  obtain ⟨C, C0, hC⟩ := occ_cubic h.a0 h.a1 h.θ0 hθ1
  have hB : 0 ≤ p.a ^ (-p.θ - 1) := Real.rpow_nonneg h.a0.le _
  have hk : 0 ≤ 5 / 4 * √p.K := by positivity
  have hm := occ_m6_nonneg
  set B := p.a ^ (-p.θ - 1) with hBdef
  set k := 5 / 4 * √p.K with hkdef
  refine ⟨(B / 2 * (4 * k + 1) + C * (2 * k + 1) ^ 3) * occ_m6 + (2 * B + 8 * C), by positivity,
    fun L hL z t b z0 zK hg t0 ht => ?_⟩
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hs2 : (1 / √(L : ℝ)) ^ 2 = 1 / L := by rw [div_pow, Real.sq_sqrt L0.le, one_pow]
  have s0 : 0 ≤ 1 / √(L : ℝ) := by positivity
  have s1 : 1 / √(L : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact Real.one_le_sqrt.2 L1
  have ht' : t ≤ p.h z := by
    have : 0 ≤ 1 / (L : ℝ) := by positivity
    linarith
  have t0' : 0 ≤ t + 1 / (L : ℝ) := by positivity
  obtain ⟨y0, -, hal⟩ := occ_Y_bd h z0 zK hg t0 ht'
  have gen := occ_gen h z0 hg t0 ht'
  have v0 := occ_h2_nonneg h.a0 h.θ0 hθ1 y0
  have vB := occ_h2_le h.a0 h.θ0 hθ1 y0
  rw [← hBdef] at vB
  rw [← hkdef] at hal
  set s := 1 / √(L : ℝ) with hs
  have hs3 : 0 ≤ s ^ 3 := by positivity
  rcases le_or_gt z p.a with hz | hz
  · -- small values: the step is deterministic
    have hY : ∀ y, p.Y z (t + 1 / L) (b + y) = p.Y z t b + p.δ * (1 / L) := fun y => by
      unfold Par.Y
      rw [if_pos hz, if_pos hz]; ring
    have h1 : ∀ y, p.occ_S (1 / L) ((z, t, b), y) ≤
        ENNReal.ofReal (occ_Q p.a p.θ C (p.Y z t b) (p.δ * (1 / L))) := fun y => by
      refine occ_S_le fun _ => ?_
      rw [hY]
      refine (hC _ y0 _).2 ?_
      have := h.δ0
      positivity
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hA : p.al z b = 0 := by unfold Par.al; rw [if_pos hz]
    rw [hA] at gen
    have g2 : 1 / (L : ℝ) * (p.δ * occ_h1 p.a p.θ (p.Y z t b)) ≤
        1 / (L : ℝ) * (p.δ + p.occ_c - p.occ_c * p.g z) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hδ0 := h.δ0
    have hδ2 := h.δ2
    have d2 : p.δ ^ 2 ≤ 4 := by nlinarith
    have d3 : p.δ ^ 3 ≤ 8 := by
      calc p.δ ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ hδ0.le hδ2.le 3
        _ = 8 := by norm_num
    have s43 : s ^ 4 ≤ s ^ 3 := pow_le_pow_of_le_one s0 s1 (by norm_num)
    have s63 : s ^ 6 ≤ s ^ 3 := pow_le_pow_of_le_one s0 s1 (by norm_num)
    have q1 : occ_h2 p.a p.θ (p.Y z t b) * (p.δ * (1 / L)) ^ 2 / 2 ≤ 2 * B * s ^ 3 := by
      rw [← hs2]
      have e : (p.δ * s ^ 2) ^ 2 = p.δ ^ 2 * s ^ 4 := by ring
      rw [e]
      have a1 : p.δ ^ 2 * s ^ 4 ≤ 4 * s ^ 3 := mul_le_mul d2 s43 (by positivity) (by norm_num)
      have a2 := mul_le_mul vB a1 (by positivity) hB
      linarith
    have q2 : C * |p.δ * (1 / L)| ^ 3 ≤ 8 * C * s ^ 3 := by
      rw [← hs2, abs_of_nonneg (by positivity)]
      have e : (p.δ * s ^ 2) ^ 3 = p.δ ^ 3 * s ^ 6 := by ring
      rw [e]
      have a1 : p.δ ^ 3 * s ^ 6 ≤ 8 * s ^ 3 := mul_le_mul d3 s63 (by positivity) (by norm_num)
      have a2 := mul_le_mul_of_nonneg_left a1 C0
      linarith
    have q3 : 0 ≤ (B / 2 * (4 * k + 1) + C * (2 * k + 1) ^ 3) * occ_m6 * s ^ 3 := by positivity
    unfold occ_Q
    calc _ ≤ occ_hh p.a p.θ (p.Y z t b) + 1 / (L : ℝ) * (p.δ + p.occ_c - p.occ_c * p.g z) +
          2 * B * s ^ 3 + 8 * C * s ^ 3 := by
          have e : occ_h1 p.a p.θ (p.Y z t b) * (p.δ * (1 / L)) =
            1 / (L : ℝ) * (p.δ * occ_h1 p.a p.θ (p.Y z t b)) := by ring
          rw [e]
          linarith
      _ ≤ _ := by
          rw [add_mul, add_mul]
          linarith
  · -- big values
    have hA : p.al z b = √z + b := by unfold Par.al; rw [if_neg (not_le.2 hz)]
    have hY : ∀ y, p.Y z (t + 1 / L) (b + y) =
        p.Y z t b + (2 * p.al z b * y + y ^ 2 + (p.δ - 1) * (1 / L)) := fun y => by
      unfold Par.Y
      rw [if_neg (not_le.2 hz), if_neg (not_le.2 hz), hA]; ring
    have h1 : ∀ y, p.occ_S (1 / L) ((z, t, b), y) ≤ ENNReal.ofReal (occ_Q p.a p.θ C (p.Y z t b)
        (2 * p.al z b * y + y ^ 2 + (p.δ - 1) * (1 / L))) := fun y => by
      refine occ_S_le fun hgy => ?_
      have := (occ_Y_bd h z0 zK hgy t0' ht).1
      rw [hY] at this ⊢
      exact (hC _ y0 _).2 this
    refine (lintegral_mono h1).trans ?_
    rw [occ_scale hL]
    refine (lintegral_map_le _ _).trans ?_
    rw [← hs]
    set κ := (B / 2 * (4 * k + 1) + C * (2 * k + 1) ^ 3) * s ^ 3 with hκ
    set A := p.al z b with hAdef
    set Y := p.Y z t b with hYdef
    have he : |p.δ - 1| ≤ 1 := by
      have := h.δ0; have := h.δ2
      rw [abs_le]; constructor <;> linarith
    have h2 : ∀ n : ℝ, occ_Q p.a p.θ C Y (2 * A * (s * n) + (s * n) ^ 2 + (p.δ - 1) * (1 / L)) ≤
        (occ_hh p.a p.θ Y + occ_h1 p.a p.θ Y * (p.δ - 1) * s ^ 2) +
        (occ_h1 p.a p.θ Y * 2 * A * s) * n +
        (occ_h1 p.a p.θ Y * s ^ 2 + 2 * occ_h2 p.a p.θ Y * A ^ 2 * s ^ 2) * n ^ 2 +
        κ * (1 + |n|) ^ 6 := fun n => by
      have := occ_poly (n := n) s0 s1 hal v0 vB C0 he
        (d := 2 * A * (s * n) + (s * n) ^ 2 + (p.δ - 1) * (1 / L)) (by rw [hs2])
      unfold occ_Q
      rw [← hκ] at this
      calc _ = occ_hh p.a p.θ Y +
            occ_h1 p.a p.θ Y * (2 * A * (s * n) + (s * n) ^ 2 + (p.δ - 1) * (1 / L)) +
            (occ_h2 p.a p.θ Y * (2 * A * (s * n) + (s * n) ^ 2 + (p.δ - 1) * (1 / L)) ^ 2 / 2 +
            C * |2 * A * (s * n) + (s * n) ^ 2 + (p.δ - 1) * (1 / L)| ^ 3) := by ring
        _ ≤ occ_hh p.a p.θ Y +
            occ_h1 p.a p.θ Y * (2 * A * (s * n) + (s * n) ^ 2 + (p.δ - 1) * (1 / L)) +
            (2 * occ_h2 p.a p.θ Y * A ^ 2 * s ^ 2 * n ^ 2 + κ * (1 + |n|) ^ 6) :=
            add_le_add le_rfl this
        _ = _ := by rw [← hs2]; ring
    refine (lintegral_mono fun n => ENNReal.ofReal_le_ofReal (h2 n)).trans ?_
    rw [occ_lint _ _ _ _ fun n => ((hC _ y0 _).1).trans (h2 n)]
    refine ENNReal.ofReal_le_ofReal ?_
    have g2 := mul_le_mul_of_nonneg_left gen (sq_nonneg s)
    have q3 : 0 ≤ (2 * B + 8 * C) * s ^ 3 := by positivity
    rw [← hs2]
    calc _ = occ_hh p.a p.θ Y +
          s ^ 2 * (p.δ * occ_h1 p.a p.θ Y + 2 * occ_h2 p.a p.θ Y * A ^ 2) + κ * occ_m6 := by ring
      _ ≤ occ_hh p.a p.θ Y + s ^ 2 * (p.δ + p.occ_c - p.occ_c * p.g z) + κ * occ_m6 := by linarith
      _ ≤ occ_hh p.a p.θ Y + s ^ 2 * (p.δ + p.occ_c - p.occ_c * p.g z) + κ * occ_m6 +
          (2 * B + 8 * C) * s ^ 3 := le_add_of_nonneg_right q3
      _ = _ := by rw [hκ]; ring

end SB
end

section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace SB
universe u

/-! ### OCC: the two bounds along the path -/

section OccPath

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : ℕ → MeasurableSpace Ω}
  {L : ℕ} {ξ : ℕ → Ω → ℝ} {p : Par} {x : ℝ}

/-- The test function along the path, on the event alive. -/
noncomputable def Par.occ_F (p : Par) (L : ℕ) (x : ℝ) (ξ : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ≥0∞ :=
  Set.indicator {ω | p.Alive L x (pth ξ ω) i}
    (fun ω => ENNReal.ofReal (occ_hh p.a p.θ (p.Yp L x (pth ξ ω) i))) ω

/-- The one-step bound at the fine time `i`. -/
noncomputable def Par.occ_R (p : Par) (L : ℕ) (x C : ℝ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  occ_hh p.a p.θ (p.Yp L x w i) + 1 / L * (p.δ + p.occ_c - p.occ_c * p.g (p.Z L x w i)) +
    C * (1 / √(L : ℝ)) ^ 3

/-- What `occ_step` says for one `L`. -/
def Par.occ_One (p : Par) (L : ℕ) (C : ℝ) : Prop :=
  ∀ z t b : ℝ, 0 ≤ z → z ≤ p.K → p.Good z b → 0 ≤ t → t + 1 / L ≤ p.h z →
    ∫⁻ y, p.occ_S (1 / L) ((z, t, b), y) ∂(gaussianReal 0 (1 / (L : ℝ≥0))) ≤
      ENNReal.ofReal (occ_hh p.a p.θ (p.Y z t b) +
        1 / L * (p.δ + p.occ_c - p.occ_c * p.g z) + C * (1 / √(L : ℝ)) ^ 3)

lemma occ_path_step (h : p.Ok x) {C : ℝ} (hC : p.occ_One L C)
    (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) (hN : Noise P 𝓖 L ξ) {i : ℕ} (hi : i < L)
    (W : Ω → ℝ≥0∞) (hW : Measurable[𝓖 i] W) (hW0 : ∀ ω, ¬ p.Alive L x (pth ξ ω) i → W ω = 0) :
    ∫⁻ ω, W ω * p.occ_F L x ξ (i + 1) ω ∂P ≤
      ∫⁻ ω, W ω * ENNReal.ofReal (p.occ_R L x C (pth ξ ω) i) ∂P := by
  have hU : Measurable[𝓖 i] fun ω => (W ω, (p.Z L x (pth ξ ω) i, p.tm L x (pth ξ ω) i,
      p.inc L x (pth ξ ω) i)) :=
    hW.prodMk ((Z_meas hN p x i).prodMk ((tm_meas hN p x i).prodMk (inc_meas hN p x i)))
  have hF : Measurable fun q : (ℝ≥0∞ × (ℝ × ℝ × ℝ)) × ℝ =>
      q.1.1 * p.occ_S (1 / L) (q.1.2, q.2) :=
    (measurable_fst.comp measurable_fst).mul ((occ_S_meas p _).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h1 : ∀ ω, W ω * p.occ_F L x ξ (i + 1) ω ≤ W ω * p.occ_S (1 / L)
      ((p.Z L x (pth ξ ω) i, p.tm L x (pth ξ ω) i, p.inc L x (pth ξ ω) i), ξ i ω) := fun ω => by
    refine mul_le_mul_right ?_ _
    unfold Par.occ_F
    by_cases ha : p.Alive L x (pth ξ ω) (i + 1)
    · rw [Set.indicator_of_mem (by exact ha)]
      have h2 := (alive_succ h hL (pth_zero ω) hi ha).1
      have h3 := ha.2.1
      have e : pth ξ ω (i + 1) - pth ξ ω i = ξ i ω := by rw [pth_succ]; ring
      rw [e] at h3
      unfold Par.occ_S
      rw [Set.indicator_of_mem (by exact h3), h2]
      unfold Par.Yn
      rw [e]
    · rw [Set.indicator_of_notMem (by exact ha)]
      exact zero_le
  refine (lintegral_mono h1).trans ?_
  rw [freeze_lintegral hN i _ hU _ hF]
  refine lintegral_mono fun ω => ?_
  by_cases ha : p.Alive L x (pth ξ ω) i
  · obtain ⟨z0, zK, hg⟩ := alive_state h (pth_zero ω) ha
    obtain ⟨t0, ht⟩ := tm_le (x := x) (w := pth ξ ω) h hL hi
    have hS : Measurable fun y : ℝ => p.occ_S (1 / L)
        ((p.Z L x (pth ξ ω) i, p.tm L x (pth ξ ω) i, p.inc L x (pth ξ ω) i), y) :=
      (occ_S_meas p _).comp (measurable_const.prodMk measurable_id)
    show ∫⁻ y, W ω * p.occ_S (1 / L)
        ((p.Z L x (pth ξ ω) i, p.tm L x (pth ξ ω) i, p.inc L x (pth ξ ω) i), y)
        ∂(gaussianReal 0 (1 / (L : ℝ≥0))) ≤ _
    rw [lintegral_const_mul _ hS]
    exact mul_le_mul_right (hC _ _ _ z0 zK hg t0 ht) _
  · simp [hW0 ω ha]

/-- Bounds for the test function while alive. -/
lemma occ_hh_state (h : p.Ok x) (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) {i : ℕ} (hi : i < L) {ω : Ω}
    (ha : p.Alive L x (pth ξ ω) i) :
    1 / 2 ≤ occ_hh p.a p.θ (p.Yp L x (pth ξ ω) i) ∧
    occ_hh p.a p.θ (p.Yp L x (pth ξ ω) i) ≤ 2 * p.K + 3 ∧
    p.occ_c / 4 * p.g (p.Z L x (pth ξ ω) i) * occ_hh p.a p.θ (p.Yp L x (pth ξ ω) i) ≤
      p.occ_c * p.g (p.Z L x (pth ξ ω) i) +
        p.occ_c / 4 * occ_hh p.a p.θ (p.Yp L x (pth ξ ω) i) := by
  obtain ⟨z0, zK, hg⟩ := alive_state h (pth_zero ω) ha
  obtain ⟨t0, ht⟩ := tm_le (x := x) (w := pth ξ ω) h hL hi
  have ht' : p.tm L x (pth ξ ω) i ≤ p.h (p.Z L x (pth ξ ω) i) := by
    have : (0 : ℝ) ≤ 1 / L := by positivity
    linarith
  obtain ⟨y0, y1, -⟩ := occ_Y_bd h z0 zK hg t0 ht'
  refine ⟨occ_hh_ge h.a0 h.a1 h.θ0 (occ_th1 h) y0, ?_, occ_g_hh h z0 hg t0 ht'⟩
  have := occ_hh_le (θ := p.θ) h.a0 y0
  unfold Par.Yp
  linarith

/-- The start. -/
lemma occ_F_zero (h : p.Ok x) (hN : Noise P 𝓖 L ξ) :
    ∫⁻ ω, p.occ_F L x ξ 0 ω ∂P ≤ ENNReal.ofReal (2 + x) := by
  have := hN.prob
  have h1 : ∀ ω, p.occ_F L x ξ 0 ω ≤ ENNReal.ofReal (2 + x) := fun ω => by
    unfold Par.occ_F
    refine (Set.indicator_le_self _ _ _).trans ?_
    rw [Yp_zero h (pth_zero ω)]
    exact ENNReal.ofReal_le_ofReal (occ_hh_le h.a0 h.x0.le)
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- The occupation term of one fine step. -/
noncomputable def Par.occ_G (p : Par) (L : ℕ) (x : ℝ) (ξ : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ≥0∞ :=
  Set.indicator {ω | p.Alive L x (pth ξ ω) i}
    (fun ω => ENNReal.ofReal (p.occ_c * (1 / L) * p.g (p.Z L x (pth ξ ω) i))) ω

lemma occ_G_meas (hN : Noise P 𝓖 L ξ) (i : ℕ) : Measurable (p.occ_G L x ξ i) := by
  unfold Par.occ_G
  exact ((((g_meas p).comp ((Z_meas hN p x i).mono (hN.le i) le_rfl))).const_mul _).ennreal_ofReal.indicator
    (hN.le i _ (alive_meas hN p x i))

lemma occ_lin_step (h : p.Ok x) {C : ℝ} (C0 : 0 ≤ C) (hC : p.occ_One L C)
    (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) (hLa : 2 * p.a ^ (-p.θ) ≤ L) (hN : Noise P 𝓖 L ξ)
    {i : ℕ} (hi : i < L) :
    ∫⁻ ω, p.occ_F L x ξ (i + 1) ω ∂P + ∫⁻ ω, p.occ_G L x ξ i ω ∂P ≤
      ∫⁻ ω, p.occ_F L x ξ i ω ∂P +
        ENNReal.ofReal (1 / L * (p.δ + p.occ_c) + C * (1 / √(L : ℝ)) ^ 3) := by
  have := hN.prob
  have L0 : (0 : ℝ) < L := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have c0 := occ_c_pos h
  have c1 := occ_c_le h
  have δ0 := h.δ0
  set W : Ω → ℝ≥0∞ := Set.indicator {ω | p.Alive L x (pth ξ ω) i} (fun _ => 1) with hW
  have hWm : Measurable[𝓖 i] W :=
    (@measurable_const _ _ _ (𝓖 i) (1 : ℝ≥0∞)).indicator (alive_meas hN p x i)
  have s1 := occ_path_step h hC hL hN hi W hWm
    (fun ω ha => Set.indicator_of_notMem (by exact ha) _)
  have s0 : ∫⁻ ω, p.occ_F L x ξ (i + 1) ω ∂P ≤ ∫⁻ ω, W ω * p.occ_F L x ξ (i + 1) ω ∂P := by
    refine lintegral_mono fun ω => ?_
    by_cases ha : p.Alive L x (pth ξ ω) (i + 1)
    · have : W ω = 1 := Set.indicator_of_mem (by exact alive_mono ha) _
      rw [this, one_mul]
    · unfold Par.occ_F
      rw [Set.indicator_of_notMem (by exact ha)]
      exact zero_le
  refine (add_le_add_left (s0.trans s1) _).trans ?_
  rw [← lintegral_add_right _ (occ_G_meas hN i)]
  have hc : ENNReal.ofReal (1 / L * (p.δ + p.occ_c) + C * (1 / √(L : ℝ)) ^ 3) =
      ∫⁻ _ : Ω, ENNReal.ofReal (1 / L * (p.δ + p.occ_c) + C * (1 / √(L : ℝ)) ^ 3) ∂P := by
    rw [lintegral_const, measure_univ, mul_one]
  rw [hc, ← lintegral_add_right _ measurable_const]
  refine lintegral_mono fun ω => ?_
  by_cases ha : p.Alive L x (pth ξ ω) i
  · have e1 : W ω = 1 := Set.indicator_of_mem (by exact ha) _
    obtain ⟨hh0, -, -⟩ := occ_hh_state h hL hi ha
    have g1 := g_ge_one h (p.Z L x (pth ξ ω) i)
    have g2 := g_le h (p.Z L x (pth ξ ω) i)
    unfold Par.occ_G Par.occ_F Par.occ_R
    rw [e1, one_mul, Set.indicator_of_mem (by exact ha), Set.indicator_of_mem (by exact ha)]
    have hsm : p.occ_c * (1 / L) * p.g (p.Z L x (pth ξ ω) i) ≤ 1 / 2 := by
      have e : p.occ_c * (1 / L) * p.g (p.Z L x (pth ξ ω) i) =
        p.occ_c * p.g (p.Z L x (pth ξ ω) i) / L := by ring
      rw [e, div_le_iff₀ L0]
      have := mul_le_mul c1 g2 (by linarith) (by norm_num)
      linarith
    have hr : 0 ≤ C * (1 / √(L : ℝ)) ^ 3 := by positivity
    have hd : 0 ≤ 1 / (L : ℝ) * (p.δ + p.occ_c) := by positivity
    have hg : 0 ≤ p.occ_c * (1 / L) * p.g (p.Z L x (pth ξ ω) i) := by positivity
    rw [← ENNReal.ofReal_add _ hg, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      ring
    · have e : 1 / (L : ℝ) * (p.δ + p.occ_c - p.occ_c * p.g (p.Z L x (pth ξ ω) i)) =
        1 / (L : ℝ) * (p.δ + p.occ_c) - p.occ_c * (1 / L) * p.g (p.Z L x (pth ξ ω) i) := by ring
      rw [e]
      linarith
  · have e1 : W ω = 0 := Set.indicator_of_notMem (by exact ha) _
    unfold Par.occ_G
    rw [e1, zero_mul, Set.indicator_of_notMem (by exact ha), zero_add]
    exact zero_le

lemma occ_lin_sum (h : p.Ok x) {C : ℝ} (C0 : 0 ≤ C) (hC : p.occ_One L C)
    (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) (hLa : 2 * p.a ^ (-p.θ) ≤ L) (hN : Noise P 𝓖 L ξ)
    (n : ℕ) (hn : n ≤ L) :
    ∫⁻ ω, p.occ_F L x ξ n ω ∂P + ∑ i ∈ range n, ∫⁻ ω, p.occ_G L x ξ i ω ∂P ≤
      ENNReal.ofReal (2 + x) +
        n * ENNReal.ofReal (1 / L * (p.δ + p.occ_c) + C * (1 / √(L : ℝ)) ^ 3) := by
  induction n with
  | zero => simpa using occ_F_zero h hN
  | succ n ih =>
    have h1 := occ_lin_step h C0 hC hL hLa hN (i := n) (by omega)
    have h2 := ih (by omega)
    rw [sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    calc _ = (∫⁻ ω, p.occ_F L x ξ (n + 1) ω ∂P + ∫⁻ ω, p.occ_G L x ξ n ω ∂P) +
          ∑ i ∈ range n, ∫⁻ ω, p.occ_G L x ξ i ω ∂P := by ring
      _ ≤ _ := add_le_add_left h1 _
      _ = (∫⁻ ω, p.occ_F L x ξ n ω ∂P + ∑ i ∈ range n, ∫⁻ ω, p.occ_G L x ξ i ω ∂P) +
          ENNReal.ofReal (1 / L * (p.δ + p.occ_c) + C * (1 / √(L : ℝ)) ^ 3) := by ring
      _ ≤ _ := add_le_add_left h2 _
      _ = _ := by ring

/-- `L` large makes the error terms small. -/
lemma occ_sqrt {D : ℝ} {L : ℕ} (L0 : (0 : ℝ) < L) (h : D ^ 2 ≤ L) : D * (1 / √(L : ℝ)) ≤ 1 := by
  rw [mul_one_div, div_le_one (Real.sqrt_pos.2 L0)]
  exact Real.le_sqrt_of_sq_le h

lemma occ_cube {D : ℝ} {L : ℕ} (L0 : (0 : ℝ) < L) :
    D * (1 / √(L : ℝ)) ^ 3 = 1 / L * (D * (1 / √(L : ℝ))) := by
  have : (1 / √(L : ℝ)) ^ 2 = 1 / L := by rw [div_pow, Real.sq_sqrt L0.le, one_pow]
  rw [← this]; ring

lemma occ_lin_L (h : p.Ok x) {C : ℝ} (C0 : 0 ≤ C) (hC : p.occ_One L C) (L0 : (0 : ℝ) < L)
    (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) (hLa : 2 * p.a ^ (-p.θ) ≤ L) (hLC : C ^ 2 ≤ L)
    (hN : Noise P 𝓖 L ξ) :
    ∑ i ∈ range L, 1 / (L : ℝ) * ∫ ω in {ω | p.Alive L x (pth ξ ω) i},
      p.g (p.Z L x (pth ξ ω) i) ∂P ≤ (3 + x + p.δ + p.occ_c) / p.occ_c := by
  have := hN.prob
  have c0 := occ_c_pos h
  have δ0 := h.δ0
  have x0 := h.x0
  have h1 := le_trans le_add_self (occ_lin_sum h C0 hC hL hLa hN L le_rfl)
  have e1 : ∀ i, ∫⁻ ω, p.occ_G L x ξ i ω ∂P = ENNReal.ofReal (p.occ_c * (1 / (L : ℝ) *
      ∫ ω in {ω | p.Alive L x (pth ξ ω) i}, p.g (p.Z L x (pth ξ ω) i) ∂P)) := fun i => by
    have hm := hN.le i _ (alive_meas hN p x i)
    have hgm : Measurable fun ω => p.g (p.Z L x (pth ξ ω) i) :=
      (g_meas p).comp ((Z_meas hN p x i).mono (hN.le i) le_rfl)
    have hgi : Integrable (fun ω => p.g (p.Z L x (pth ξ ω) i)) P := by
      refine Integrable.of_bound hgm.aestronglyMeasurable (p.a ^ (-p.θ))
        (Eventually.of_forall fun ω => ?_)
      have := g_ge_one h (p.Z L x (pth ξ ω) i)
      rw [Real.norm_of_nonneg (by linarith)]
      exact g_le h _
    unfold Par.occ_G
    rw [lintegral_indicator hm, ← mul_assoc, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hgi.const_mul _).integrableOn]
    exact Eventually.of_forall fun ω => by
      have := g_ge_one h (p.Z L x (pth ξ ω) i)
      show 0 ≤ p.occ_c * (1 / L) * p.g (p.Z L x (pth ξ ω) i)
      positivity
  have hpos : ∀ i, 0 ≤ p.occ_c * (1 / (L : ℝ) *
      ∫ ω in {ω | p.Alive L x (pth ξ ω) i}, p.g (p.Z L x (pth ξ ω) i) ∂P) := fun i => by
    have : 0 ≤ ∫ ω in {ω | p.Alive L x (pth ξ ω) i}, p.g (p.Z L x (pth ξ ω) i) ∂P :=
      integral_nonneg fun ω => by
        have := g_ge_one h (p.Z L x (pth ξ ω) i)
        show 0 ≤ p.g (p.Z L x (pth ξ ω) i)
        linarith
    positivity
  simp only [e1] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hpos i, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  rw [← mul_sum] at h2
  rw [le_div_iff₀ c0, mul_comm]
  refine h2.trans ?_
  rw [occ_cube L0]
  have h3 := occ_sqrt L0 hLC
  have e : (L : ℝ) * (1 / L * (p.δ + p.occ_c) + 1 / L * (C * (1 / √(L : ℝ)))) =
      p.δ + p.occ_c + C * (1 / √(L : ℝ)) := by field_simp
  rw [e]
  linarith

/-! The exponential bound. -/

/-- The algebra of the exponential step. -/
lemma occ_exp_alg {q g c D s C G Q : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (c0 : 0 < c)
    (q0 : 1 / 2 ≤ q) (qQ : q ≤ Q) (g1 : 1 ≤ g) (gG : g ≤ G) (D0 : 0 ≤ D) (C0 : 0 ≤ C)
    (hq : c / 4 * g * q ≤ c * g + c / 4 * q) (he : c / 4 * (s ^ 2 * G) ≤ 1)
    (hs : 2 * (C + c / 4 * G * (D + C) + (c / 4 * G) ^ 2 * (Q + D + C)) * s ≤ 1) :
    Real.exp (c / 4 * (s ^ 2 * g)) * (q + s ^ 2 * (D - c * g) + C * s ^ 3) ≤
      (1 + s ^ 2 * (c / 4 + 2 * D + 1)) * q := by
  obtain ⟨l, hl⟩ : ∃ l, l = c / 4 := ⟨_, rfl⟩
  rw [← hl] at hq he hs ⊢
  have l0 : 0 < l := by linarith
  have s20 : 0 ≤ s ^ 2 := by positivity
  have s2s : s ^ 2 ≤ s := by nlinarith
  have s21 : s ^ 2 ≤ 1 := s2s.trans s1
  have s30 : 0 ≤ s ^ 3 := by positivity
  have s31 : s ^ 3 ≤ 1 := pow_le_one₀ s0 s1
  have s43 : s ^ 4 ≤ s ^ 3 := pow_le_pow_of_le_one s0 s1 (by norm_num)
  have s3s : s ^ 3 ≤ s := by nlinarith
  have G0 : 0 ≤ G := by linarith
  rcases le_or_gt (q + s ^ 2 * (D - c * g) + C * s ^ 3) 0 with hR | hR
  · refine (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hR).trans ?_
    have : 0 ≤ q := by linarith
    positivity
  obtain ⟨e, hedef⟩ : ∃ e, e = l * (s ^ 2 * g) := ⟨_, rfl⟩
  rw [← hedef]
  have e0 : 0 ≤ e := by rw [hedef]; positivity
  have eG : e ≤ l * G * s ^ 2 := by
    rw [hedef]
    have := mul_le_mul_of_nonneg_left gG (mul_nonneg l0.le s20)
    linarith
  have e1 : e ≤ 1 := by linarith
  have hexp : Real.exp e ≤ 1 + e + e ^ 2 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := e) (by rwa [abs_of_nonneg e0]))).2
    linarith
  have hRle : q + s ^ 2 * (D - c * g) + C * s ^ 3 ≤ Q + D + C := by
    have a1 : s ^ 2 * (D - c * g) ≤ s ^ 2 * D :=
      mul_le_mul_of_nonneg_left (by have : 0 ≤ c * g := by positivity
                                    linarith) s20
    have a2 : s ^ 2 * D ≤ 1 * D := mul_le_mul_of_nonneg_right s21 D0
    have a3 : C * s ^ 3 ≤ C * 1 := mul_le_mul_of_nonneg_left s31 C0
    linarith
  have t1 : e ^ 2 * (q + s ^ 2 * (D - c * g) + C * s ^ 3) ≤
      (l * G) ^ 2 * (Q + D + C) * s ^ 3 := by
    have a1 : e ^ 2 ≤ (l * G) ^ 2 * s ^ 3 := by
      calc e ^ 2 ≤ (l * G * s ^ 2) ^ 2 := pow_le_pow_left₀ e0 eG 2
        _ = (l * G) ^ 2 * s ^ 4 := by ring
        _ ≤ (l * G) ^ 2 * s ^ 3 := mul_le_mul_of_nonneg_left s43 (by positivity)
    calc _ ≤ (l * G) ^ 2 * s ^ 3 * (Q + D + C) := mul_le_mul a1 hRle hR.le (by positivity)
      _ = _ := by ring
  have t2 : e * (s ^ 2 * (D - c * g) + C * s ^ 3) ≤ l * G * (D + C) * s ^ 3 := by
    have a1 : s ^ 2 * (D - c * g) + C * s ^ 3 ≤ s * (D + C) := by
      have b1 : s ^ 2 * (D - c * g) ≤ s ^ 2 * D :=
        mul_le_mul_of_nonneg_left (by have : 0 ≤ c * g := by positivity
                                      linarith) s20
      have b2 : s ^ 2 * D ≤ s * D := mul_le_mul_of_nonneg_right s2s D0
      have b3 : C * s ^ 3 ≤ C * s := mul_le_mul_of_nonneg_left s3s C0
      linarith
    calc _ ≤ e * (s * (D + C)) := mul_le_mul_of_nonneg_left a1 e0
      _ ≤ l * G * s ^ 2 * (s * (D + C)) := mul_le_mul_of_nonneg_right eG (by positivity)
      _ = _ := by ring
  have t3 : e * q ≤ s ^ 2 * (c * g + l * q) := by
    have := mul_le_mul_of_nonneg_left hq s20
    rw [hedef]
    linarith
  have t4 : (C + l * G * (D + C) + (l * G) ^ 2 * (Q + D + C)) * s ^ 3 ≤ s ^ 2 * q := by
    have := mul_le_mul_of_nonneg_left hs s20
    have a2 := mul_le_mul_of_nonneg_left q0 s20
    calc _ = s ^ 2 * (2 * (C + l * G * (D + C) + (l * G) ^ 2 * (Q + D + C)) * s) / 2 := by ring
      _ ≤ s ^ 2 * 1 / 2 := by linarith
      _ ≤ _ := by linarith
  have t5 : s ^ 2 * D ≤ s ^ 2 * (2 * D) * q := by
    have := mul_le_mul_of_nonneg_left q0 (by positivity : 0 ≤ s ^ 2 * (2 * D))
    linarith
  calc _ ≤ (1 + e + e ^ 2) * (q + s ^ 2 * (D - c * g) + C * s ^ 3) :=
        mul_le_mul_of_nonneg_right hexp hR.le
    _ = q + s ^ 2 * (D - c * g) + C * s ^ 3 + e * q + e * (s ^ 2 * (D - c * g) + C * s ^ 3) +
        e ^ 2 * (q + s ^ 2 * (D - c * g) + C * s ^ 3) := by ring
    _ ≤ q + s ^ 2 * (D - c * g) + C * s ^ 3 + s ^ 2 * (c * g + l * q) +
        l * G * (D + C) * s ^ 3 + (l * G) ^ 2 * (Q + D + C) * s ^ 3 := by linarith
    _ = q + s ^ 2 * D + s ^ 2 * l * q +
        (C + l * G * (D + C) + (l * G) ^ 2 * (Q + D + C)) * s ^ 3 := by ring
    _ ≤ q + s ^ 2 * (2 * D) * q + s ^ 2 * l * q + s ^ 2 * q := by linarith
    _ = _ := by ring

/-- The exponential functional along the path. -/
noncomputable def Par.occ_E (p : Par) (L : ℕ) (x : ℝ) (ξ : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ≥0∞ :=
  Set.indicator {ω | p.Alive L x (pth ξ ω) i}
    (fun ω => ENNReal.ofReal (Real.exp (p.occ_c / 4 * p.A L x (pth ξ ω) i) *
      occ_hh p.a p.θ (p.Yp L x (pth ξ ω) i))) ω

/-- The constant that `L` has to beat. -/
noncomputable def Par.occ_B (p : Par) (C : ℝ) : ℝ :=
  2 * (C + p.occ_c / 4 * p.a ^ (-p.θ) * (p.δ + p.occ_c + C) +
    (p.occ_c / 4 * p.a ^ (-p.θ)) ^ 2 * (2 * p.K + 3 + (p.δ + p.occ_c) + C))

lemma occ_exp_step (h : p.Ok x) {C : ℝ} (C0 : 0 ≤ C) (hC : p.occ_One L C) (L0 : (0 : ℝ) < L)
    (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) (hLa : 2 * p.a ^ (-p.θ) ≤ L) (hLB : p.occ_B C ^ 2 ≤ L)
    (hN : Noise P 𝓖 L ξ) {i : ℕ} (hi : i < L) :
    ∫⁻ ω, p.occ_E L x ξ (i + 1) ω ∂P ≤
      ENNReal.ofReal (1 + 1 / L * (p.occ_c / 4 + 2 * (p.δ + p.occ_c) + 1)) *
        ∫⁻ ω, p.occ_E L x ξ i ω ∂P := by
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have c0 := occ_c_pos h
  have c1 := occ_c_le h
  have δ0 := h.δ0
  have a0 : 0 < p.a ^ (-p.θ) := Real.rpow_pos_of_pos h.a0 _
  have hA : ∀ ω, p.A L x (pth ξ ω) (i + 1) =
      p.A L x (pth ξ ω) i + 1 / L * p.g (p.Z L x (pth ξ ω) i) := fun ω => by
    unfold Par.A; rw [sum_range_succ]
  have hAm : Measurable[𝓖 i] fun ω => p.A L x (pth ξ ω) (i + 1) := by
    simp only [hA]
    exact (A_meas hN p x i).add (((g_meas p).comp (Z_meas hN p x i)).const_mul _)
  set W : Ω → ℝ≥0∞ := Set.indicator {ω | p.Alive L x (pth ξ ω) i}
    (fun ω => ENNReal.ofReal (Real.exp (p.occ_c / 4 * p.A L x (pth ξ ω) (i + 1)))) with hW
  have hWm : Measurable[𝓖 i] W :=
    (Real.measurable_exp.comp (hAm.const_mul _)).ennreal_ofReal.indicator (alive_meas hN p x i)
  have s1 := occ_path_step h hC hL hN hi W hWm
    (fun ω ha => Set.indicator_of_notMem (by exact ha) _)
  have s0 : ∫⁻ ω, p.occ_E L x ξ (i + 1) ω ∂P ≤ ∫⁻ ω, W ω * p.occ_F L x ξ (i + 1) ω ∂P := by
    refine lintegral_mono fun ω => ?_
    by_cases ha : p.Alive L x (pth ξ ω) (i + 1)
    · have e : W ω = ENNReal.ofReal (Real.exp (p.occ_c / 4 * p.A L x (pth ξ ω) (i + 1))) :=
        Set.indicator_of_mem (by exact alive_mono ha) _
      unfold Par.occ_F Par.occ_E
      rw [e, Set.indicator_of_mem (by exact ha), Set.indicator_of_mem (by exact ha),
        ENNReal.ofReal_mul (Real.exp_pos _).le]
    · unfold Par.occ_E
      rw [Set.indicator_of_notMem (by exact ha)]
      exact zero_le
  refine (s0.trans s1).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  by_cases ha : p.Alive L x (pth ξ ω) i
  · have e : W ω = ENNReal.ofReal (Real.exp (p.occ_c / 4 * p.A L x (pth ξ ω) (i + 1))) :=
      Set.indicator_of_mem (by exact ha) _
    obtain ⟨q0, qQ, hq⟩ := occ_hh_state h hL hi ha
    have g1 := g_ge_one h (p.Z L x (pth ξ ω) i)
    have g2 := g_le h (p.Z L x (pth ξ ω) i)
    unfold Par.occ_E
    rw [e, Set.indicator_of_mem (by exact ha), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hs2 : (1 / √(L : ℝ)) ^ 2 = 1 / L := by rw [div_pow, Real.sq_sqrt L0.le, one_pow]
    have k1 := occ_exp_alg (s := 1 / √(L : ℝ)) (C := C) (D := p.δ + p.occ_c) (by positivity)
      (by rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.2 L1) c0 q0 qQ g1 g2
      (by positivity) C0 hq
      (by
        rw [hs2]
        have : p.occ_c / 4 * (1 / L * p.a ^ (-p.θ)) = p.occ_c / 4 * p.a ^ (-p.θ) / L := by ring
        rw [this, div_le_one L0]
        have := mul_le_mul_of_nonneg_right c1 a0.le
        linarith)
      (occ_sqrt L0 hLB)
    rw [hs2] at k1
    have k2 := mul_le_mul_of_nonneg_left k1 (Real.exp_pos (p.occ_c / 4 * p.A L x (pth ξ ω) i)).le
    rw [hA, mul_add, Real.exp_add]
    unfold Par.occ_R
    calc _ = _ := mul_assoc _ _ _
      _ ≤ _ := k2
      _ = _ := by ring
  · have e : W ω = 0 := Set.indicator_of_notMem (by exact ha) _
    rw [e, zero_mul]
    exact zero_le

lemma occ_exp_iter (h : p.Ok x) {C : ℝ} (C0 : 0 ≤ C) (hC : p.occ_One L C) (L0 : (0 : ℝ) < L)
    (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) (hLa : 2 * p.a ^ (-p.θ) ≤ L) (hLB : p.occ_B C ^ 2 ≤ L)
    (hN : Noise P 𝓖 L ξ) (n : ℕ) (hn : n ≤ L) :
    ∫⁻ ω, p.occ_E L x ξ n ω ∂P ≤
      ENNReal.ofReal (1 + 1 / L * (p.occ_c / 4 + 2 * (p.δ + p.occ_c) + 1)) ^ n *
        ENNReal.ofReal (2 + x) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    refine le_trans (le_of_eq ?_) (occ_F_zero h hN)
    refine lintegral_congr fun ω => ?_
    unfold Par.occ_E Par.occ_F Par.A
    simp
  | succ n ih =>
    refine (occ_exp_step h C0 hC L0 hL hLa hLB hN (i := n) (by omega)).trans ?_
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_right (ih (by omega)) _

lemma occ_exp_L (h : p.Ok x) {C : ℝ} (C0 : 0 ≤ C) (hC : p.occ_One L C) (L0 : (0 : ℝ) < L)
    (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) (hLa : 2 * p.a ^ (-p.θ) ≤ L) (hLB : p.occ_B C ^ 2 ≤ L)
    (hN : Noise P 𝓖 L ξ) (T : ℝ) :
    P.real {ω | p.Alive L x (pth ξ ω) L ∧ T ≤ p.A L x (pth ξ ω) L} ≤
      2 * Real.exp (p.occ_c / 4 + 2 * (p.δ + p.occ_c) + 1) * (2 + x) *
        Real.exp (-(p.occ_c / 4 * T)) := by
  have := hN.prob
  have c0 := occ_c_pos h
  have δ0 := h.δ0
  have x0 := h.x0
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = p.occ_c / 4 + 2 * (p.δ + p.occ_c) + 1 := ⟨_, rfl⟩
  have ρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have h1 := occ_exp_iter h C0 hC L0 hL hLa hLB hN L le_rfl
  rw [← hρ] at h1 ⊢
  have h2 : ENNReal.ofReal (1 + 1 / L * ρ) ^ L * ENNReal.ofReal (2 + x) ≤
      ENNReal.ofReal (Real.exp ρ * (2 + x)) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : 1 + 1 / L * ρ ≤ Real.exp (1 / L * ρ) := by
      have := Real.add_one_le_exp (1 / (L : ℝ) * ρ); linarith
    calc (1 + 1 / L * ρ) ^ L ≤ Real.exp (1 / L * ρ) ^ L := pow_le_pow_left₀ (by positivity) this L
      _ = Real.exp ρ := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp
  set S := {ω | p.Alive L x (pth ξ ω) L ∧ T ≤ p.A L x (pth ξ ω) L} with hS
  have hSm : MeasurableSet S :=
    (hN.le L _ (alive_meas hN p x L)).inter
      (measurableSet_le measurable_const ((A_meas hN p x L).mono (hN.le L) le_rfl))
  have h3 : ENNReal.ofReal (Real.exp (p.occ_c / 4 * T) * (1 / 2)) * P S ≤
      ∫⁻ ω, p.occ_E L x ξ L ω ∂P := by
    rw [← lintegral_indicator_const hSm]
    refine lintegral_mono fun ω => ?_
    by_cases hω : ω ∈ S
    · obtain ⟨ha, hT⟩ := hω
      unfold Par.occ_E
      rw [Set.indicator_of_mem (by exact ⟨ha, hT⟩), Set.indicator_of_mem (by exact ha)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hy : 0 ≤ p.Yp L x (pth ξ ω) L := by
        obtain ⟨j, hj⟩ : ∃ j, L = j + 1 :=
          ⟨L - 1, by have : 0 < L := by exact_mod_cast L0
                     omega⟩
        have ha' : p.Alive L x (pth ξ ω) (j + 1) := by rw [← hj]; exact ha
        have := alive_succ h hL (pth_zero ω) (by omega) ha'
        have e := this.1.symm ▸ this.2
        have e2 : p.Yp L x (pth ξ ω) L = p.Yp L x (pth ξ ω) (j + 1) := by rw [← hj]
        rw [e2]
        exact e.le
      refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hT (by positivity)))
        (occ_hh_ge h.a0 h.a1 h.θ0 (occ_th1 h) hy) (by norm_num) (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem hω]
      exact zero_le
  have h4 := (h3.trans h1).trans h2
  rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith

end OccPath

theorem occ_lin (δ θ x : ℝ) (hδ : 0 < δ) (hδ2 : δ < 2) (hθ : 0 < θ) (hθδ : 2 * θ < δ) (hx : 0 < x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Par, p.δ = δ → p.θ = θ → p.Ok x → ∃ L₀ : ℕ, ∀ L ≥ L₀,
      ∀ {Ω : Type u} {m : MeasurableSpace Ω} (P : Measure Ω) (𝓖 : ℕ → MeasurableSpace Ω)
        (ξ : ℕ → Ω → ℝ), Noise P 𝓖 L ξ →
        ∑ i ∈ range L, 1 / (L : ℝ) * ∫ ω in {ω | p.Alive L x (pth ξ ω) i},
          p.g (p.Z L x (pth ξ ω) i) ∂P ≤ C := by
  have hc : 0 < (1 - θ) * (δ - 2 * θ) / 6 :=
    div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  refine ⟨(3 + x + δ + (1 - θ) * (δ - 2 * θ) / 6) / ((1 - θ) * (δ - 2 * θ) / 6), by positivity,
    fun p e1 e2 h => ?_⟩
  obtain ⟨C, C0, hC⟩ := occ_step h
  have a0 : 0 < p.a ^ (-p.θ) := Real.rpow_pos_of_pos h.a0 _
  have b0 : 0 < p.H * p.a ^ p.θ := mul_pos h.H0 (Real.rpow_pos_of_pos h.a0 _)
  have b1 : 0 < 1 / (p.H * p.a ^ p.θ) := by positivity
  refine ⟨⌈1 / (p.H * p.a ^ p.θ) + 2 * p.a ^ (-p.θ) + C ^ 2⌉₊, fun L hL => ?_⟩
  intro Ω m P 𝓖 ξ hN
  have hL' := Nat.ceil_le.1 hL
  have C2 := sq_nonneg C
  have L0 : (0 : ℝ) < L := by linarith
  have := occ_lin_L h C0 (hC L (by exact_mod_cast L0)) L0
    (by rw [← div_le_iff₀ b0]; linarith) (by linarith) (by linarith) hN
  subst e1 e2
  exact this

theorem occ_exp (δ θ x : ℝ) (hδ : 0 < δ) (hδ2 : δ < 2) (hθ : 0 < θ) (hθδ : 2 * θ < δ) (hx : 0 < x) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ p : Par, p.δ = δ → p.θ = θ → p.Ok x → ∃ L₀ : ℕ, ∀ L ≥ L₀,
      ∀ {Ω : Type u} {m : MeasurableSpace Ω} (P : Measure Ω) (𝓖 : ℕ → MeasurableSpace Ω)
        (ξ : ℕ → Ω → ℝ), Noise P 𝓖 L ξ → ∀ T : ℝ,
        P.real {ω | p.Alive L x (pth ξ ω) L ∧ T ≤ p.A L x (pth ξ ω) L} ≤ C * Real.exp (-(c * T)) := by
  have hc : 0 < (1 - θ) * (δ - 2 * θ) / 6 :=
    div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  refine ⟨(1 - θ) * (δ - 2 * θ) / 6 / 4,
    2 * Real.exp ((1 - θ) * (δ - 2 * θ) / 6 / 4 + 2 * (δ + (1 - θ) * (δ - 2 * θ) / 6) + 1) * (2 + x),
    by positivity, by positivity, fun p e1 e2 h => ?_⟩
  obtain ⟨C, C0, hC⟩ := occ_step h
  have a0 : 0 < p.a ^ (-p.θ) := Real.rpow_pos_of_pos h.a0 _
  have b0 : 0 < p.H * p.a ^ p.θ := mul_pos h.H0 (Real.rpow_pos_of_pos h.a0 _)
  have b1 : 0 < 1 / (p.H * p.a ^ p.θ) := by positivity
  refine ⟨⌈1 / (p.H * p.a ^ p.θ) + 2 * p.a ^ (-p.θ) + p.occ_B C ^ 2⌉₊, fun L hL => ?_⟩
  intro Ω m P 𝓖 ξ hN T
  have hL' := Nat.ceil_le.1 hL
  have C2 := sq_nonneg (p.occ_B C)
  have L0 : (0 : ℝ) < L := by linarith
  have := occ_exp_L h C0 (hC L (by exact_mod_cast L0)) L0
    (by rw [← div_le_iff₀ b0]; linarith) (by linarith) (by linarith) hN T
  subst e1 e2
  exact this

end SB
end

section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace SB

/-! ### ERR, deterministic part: the smooth absolute value and the bound for the drift -/

/-- The smooth absolute value. -/
noncomputable def errV (a d : ℝ) : ℝ := √(d ^ 2 + a ^ 2)

lemma errV_sq (a d : ℝ) : errV a d ^ 2 = d ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)

lemma errV_nonneg (a d : ℝ) : 0 ≤ errV a d := Real.sqrt_nonneg _

lemma errV_pos {a : ℝ} (ha : 0 < a) (d : ℝ) : 0 < errV a d := Real.sqrt_pos.2 (by positivity)

lemma errV_ge {a : ℝ} (ha : 0 < a) (d : ℝ) : a ≤ errV a d :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg d])

lemma errV_abs (a d : ℝ) : |d| ≤ errV a d :=
  Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg a])

lemma errV_le {a : ℝ} (ha : 0 < a) (d : ℝ) : errV a d ≤ |d| + a := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have := abs_nonneg d
  nlinarith [sq_abs d, mul_nonneg this ha.le]

lemma errV_zero {a : ℝ} (ha : 0 < a) : errV a 0 = a := by
  unfold errV; rw [show (0 : ℝ) ^ 2 + a ^ 2 = a ^ 2 by ring]; exact Real.sqrt_sq ha.le

lemma errV_meas (a : ℝ) : Measurable (errV a) := by unfold errV; fun_prop

lemma err_dV {a : ℝ} (ha : 0 < a) (d : ℝ) : |d / errV a d| ≤ 1 := by
  rw [abs_div, abs_of_pos (errV_pos ha d), div_le_one (errV_pos ha d)]
  exact errV_abs a d

lemma err_ddV {a : ℝ} (ha : 0 < a) (d : ℝ) :
    0 ≤ a ^ 2 / errV a d ^ 3 ∧ a ^ 2 / errV a d ^ 3 ≤ 1 / a := by
  have h := errV_ge ha d
  have hv := errV_pos ha d
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) ha]
  calc a ^ 2 * a = a ^ 3 := by ring
    _ ≤ errV a d ^ 3 := by gcongr
    _ = _ := by ring

/-- Second order bound with a quadratic error. -/
lemma err_quad {a : ℝ} (ha : 0 < a) (y r : ℝ) :
    errV a (y + r) ≤ errV a y + y / errV a y * r + 1 / (2 * a) * r ^ 2 := by
  have hv := errV_pos ha y
  have h2 := errV_sq a y
  have hge := errV_ge ha y
  have h3 : errV a (y + r) ≤ errV a y + y / errV a y * r + 1 / (2 * errV a y) * r ^ 2 := by
    set v := errV a y with hvd
    have e : v + y / v * r + 1 / (2 * v) * r ^ 2 = (2 * v ^ 2 + 2 * y * r + r ^ 2) / (2 * v) := by
      field_simp
    have hn : 0 ≤ v + y / v * r + 1 / (2 * v) * r ^ 2 := by
      rw [e, h2]
      apply div_nonneg _ (by positivity)
      nlinarith [sq_nonneg (y + r), sq_nonneg y, sq_nonneg a]
    refine Real.sqrt_le_iff.2 ⟨hn, ?_⟩
    have e2 : (v + y / v * r + 1 / (2 * v) * r ^ 2) ^ 2
        = v ^ 2 + 2 * y * r + r ^ 2 + (y / v * r + 1 / (2 * v) * r ^ 2) ^ 2 := by
      field_simp
      ring
    rw [e2, h2]
    nlinarith [sq_nonneg (y / v * r + 1 / (2 * v) * r ^ 2)]
  have h4 : 1 / (2 * errV a y) * r ^ 2 ≤ 1 / (2 * a) * r ^ 2 := by gcongr
  linarith

/-- The first derivative is Lipschitz. -/
lemma err_lip {a : ℝ} (ha : 0 < a) (d e : ℝ) :
    |(d + e) / errV a (d + e) - d / errV a d| ≤ 2 / a * |e| := by
  have hv := errV_pos ha d
  have hu := errV_pos ha (d + e)
  have hd := errV_abs a d
  have hge := errV_ge ha (d + e)
  have key : |errV a d - errV a (d + e)| ≤ |e| := by
    have h1 := errV_sq a d
    have h2 := errV_sq a (d + e)
    have h3 := errV_abs a (d + e)
    have h4 : (errV a d - errV a (d + e)) * (errV a d + errV a (d + e)) = -(e * (d + (d + e))) := by
      nlinarith
    have h5 : |errV a d - errV a (d + e)| * (errV a d + errV a (d + e))
        ≤ |e| * (errV a d + errV a (d + e)) := by
      have : |errV a d - errV a (d + e)| * (errV a d + errV a (d + e)) = |e| * |d + (d + e)| := by
        rw [← abs_of_pos (add_pos hv hu), ← abs_mul, h4, abs_neg, abs_mul]
      rw [this]
      gcongr
      exact (abs_add_le _ _).trans (add_le_add hd h3)
    exact le_of_mul_le_mul_right h5 (add_pos hv hu)
  have e1 : (d + e) / errV a (d + e) - d / errV a d
      = (e + d / errV a d * (errV a d - errV a (d + e))) / errV a (d + e) := by
    field_simp
    ring
  rw [e1, abs_div, abs_of_pos hu, div_le_iff₀ hu]
  have h6 : |e + d / errV a d * (errV a d - errV a (d + e))| ≤ |e| + 1 * |e| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    gcongr
    exact err_dV ha d
  have h7 : 2 * |e| ≤ 2 / a * |e| * errV a (d + e) := by
    calc 2 * |e| = 2 / a * |e| * a := by field_simp
      _ ≤ _ := by gcongr
  linarith

/-- Second order bound with a cubic error. -/
lemma err_cub {a : ℝ} (ha : 0 < a) (d e : ℝ) :
    errV a (d + e) ≤ errV a d + d / errV a d * e + a ^ 2 / errV a d ^ 3 / 2 * e ^ 2
      + 8 / a ^ 2 * |e| ^ 3 := by
  have hv := errV_pos ha d
  have h2 := errV_sq a d
  have hge := errV_ge ha d
  have hd := errV_abs a d
  have hdv := err_dV ha d
  set v := errV a d with hvd
  set T := v + d / v * e + a ^ 2 / v ^ 3 / 2 * e ^ 2 with hT
  have he : 0 ≤ |e| := abs_nonneg e
  have hT1 : v - |e| ≤ T := by
    have h1 : -(|e|) ≤ d / v * e := by
      have : |d / v * e| ≤ 1 * |e| := by rw [abs_mul]; gcongr
      have := neg_abs_le (d / v * e)
      linarith
    have h3 : 0 ≤ a ^ 2 / v ^ 3 / 2 * e ^ 2 := by positivity
    linarith
  rcases le_total |e| (v / 2) with hs | hb
  · have hT2 : v / 2 ≤ T := by linarith
    have hC : 0 ≤ 8 / a ^ 2 * |e| ^ 3 := by positivity
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have e1 : T ^ 2 = v ^ 2 + 2 * d * e + (d ^ 2 + a ^ 2) / v ^ 2 * e ^ 2 + d * a ^ 2 / v ^ 4 * e ^ 3
        + a ^ 4 / (4 * v ^ 6) * e ^ 4 := by
      rw [hT]; field_simp; ring
    have e2 : (d ^ 2 + a ^ 2) / v ^ 2 = 1 := by rw [← h2]; field_simp
    rw [e2] at e1
    have h5 : -(v * (8 / a ^ 2 * |e| ^ 3)) ≤ d * a ^ 2 / v ^ 4 * e ^ 3 := by
      have h6 : |d * a ^ 2 / v ^ 4 * e ^ 3| ≤ v * (8 / a ^ 2 * |e| ^ 3) := by
        rw [abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : 0 < v ^ 4),
          abs_of_pos (by positivity : 0 < a ^ 2), abs_pow, ← mul_assoc]
        gcongr
        calc |d| * a ^ 2 / v ^ 4 ≤ v * v ^ 2 / v ^ 4 := by gcongr
          _ = v * (1 / v ^ 2) := by field_simp
          _ ≤ v * (8 / a ^ 2) := by gcongr; norm_num
      have := neg_abs_le (d * a ^ 2 / v ^ 4 * e ^ 3)
      linarith
    have h7 : v * (8 / a ^ 2 * |e| ^ 3) ≤ 2 * T * (8 / a ^ 2 * |e| ^ 3) := by
      gcongr; linarith
    have h8 : 0 ≤ a ^ 4 / (4 * v ^ 6) * e ^ 4 := by positivity
    have e3 : (d + e) ^ 2 + a ^ 2 = v ^ 2 + 2 * d * e + e ^ 2 := by rw [h2]; ring
    rw [e3]
    have h9 := sq_nonneg (8 / a ^ 2 * |e| ^ 3)
    have e4 : (T + 8 / a ^ 2 * |e| ^ 3) ^ 2
        = T ^ 2 + 2 * T * (8 / a ^ 2 * |e| ^ 3) + (8 / a ^ 2 * |e| ^ 3) ^ 2 := by ring
    rw [e4, e1]
    linarith
  · have h1 : errV a (d + e) ≤ v + |e| := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h3 : d * e ≤ v * |e| := by
        calc d * e ≤ |d * e| := le_abs_self _
          _ = |d| * |e| := abs_mul _ _
          _ ≤ v * |e| := by gcongr
      nlinarith [sq_abs e]
    have h3 : 2 * |e| ≤ 8 / a ^ 2 * |e| ^ 3 := by
      have h4 : a / 2 ≤ |e| := by linarith
      calc 2 * |e| = 8 / a ^ 2 * ((a / 2) ^ 2 * |e|) := by field_simp; ring
        _ ≤ 8 / a ^ 2 * (|e| ^ 2 * |e|) := by gcongr
        _ = _ := by ring
    linarith

/-- The one-step bound, with the mixed terms split by the weight `κ`. -/
lemma err_taylor {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) (d e r : ℝ) :
    errV a (d + e + r) ≤ errV a d + d / errV a d * e + a ^ 2 / errV a d ^ 3 / 2 * e ^ 2
      + d / errV a d * r + 4 / a ^ 2 * (κ ^ 2 * e ^ 2 + e ^ 4 / κ ^ 2)
      + 1 / a * (κ * e ^ 2 + r ^ 2 / κ) + 1 / (2 * a) * r ^ 2 := by
  have h1 := err_quad ha (d + e) r
  have h2 := err_cub ha d e
  have h3 : (d + e) / errV a (d + e) * r ≤ d / errV a d * r + 2 / a * |e| * |r| := by
    have := err_lip ha d e
    have h4 : ((d + e) / errV a (d + e) - d / errV a d) * r ≤ 2 / a * |e| * |r| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      gcongr
    linarith
  have h5 : 8 / a ^ 2 * |e| ^ 3 ≤ 4 / a ^ 2 * (κ ^ 2 * e ^ 2 + e ^ 4 / κ ^ 2) := by
    have h6 : 2 * |e| ^ 3 ≤ κ ^ 2 * e ^ 2 + e ^ 4 / κ ^ 2 := by
      have e1 : κ ^ 2 * e ^ 2 + e ^ 4 / κ ^ 2 - 2 * |e| ^ 3 = (κ * |e| - |e| ^ 2 / κ) ^ 2 := by
        rw [show e ^ 4 = |e| ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)], ← sq_abs e]
        field_simp
        ring
      have := sq_nonneg (κ * |e| - |e| ^ 2 / κ)
      linarith
    calc 8 / a ^ 2 * |e| ^ 3 = 4 / a ^ 2 * (2 * |e| ^ 3) := by ring
      _ ≤ _ := by gcongr
  have h7 : 2 / a * |e| * |r| ≤ 1 / a * (κ * e ^ 2 + r ^ 2 / κ) := by
    have h6 : 2 * (|e| * |r|) ≤ κ * e ^ 2 + r ^ 2 / κ := by
      have e1 : κ * e ^ 2 + r ^ 2 / κ - 2 * (|e| * |r|) = (κ * |e| - |r|) ^ 2 / κ := by
        rw [← sq_abs e, ← sq_abs r]
        field_simp
        ring
      have : 0 ≤ (κ * |e| - |r|) ^ 2 / κ := by positivity
      linarith
    calc 2 / a * |e| * |r| = 1 / a * (2 * (|e| * |r|)) := by ring
      _ ≤ _ := by gcongr
  linarith

/-! ### The drift of the smooth absolute value -/

/-- The weight in the final bound. -/
noncomputable def errQ (p : Par) : ℝ := p.a ^ p.θ + p.H ^ 2 / p.a * max 1 (p.a ^ (3 * p.θ - 1))

lemma errQ_nonneg {p : Par} {x : ℝ} (h : p.Ok x) : 0 ≤ errQ p := by
  have := h.a0; have := h.H0
  unfold errQ; positivity

lemma err_theta_big {p : Par} {x z : ℝ} (h : p.Ok x) (hz : p.a < z) :
    (p.a + p.h z ^ 2 / p.a) / z ≤ errQ p * p.g z := by
  have ha := h.a0
  have hz0 : 0 < z := ha.trans hz
  have hH := h.H0
  have hθ := h.θ0
  have hθ1 : p.θ < 1 := by have := h.θδ; have := h.δ2; linarith
  obtain ⟨c1, c2⟩ := c_mem h z
  have hcz : p.c z ≤ z := by unfold Par.c; rw [max_eq_left hz.le]; exact min_le_left _ _
  unfold Par.g Par.h errQ
  set c := p.c z
  have hc : 0 < c := ha.trans_le c1
  have h1 : p.a / z ≤ p.a ^ p.θ * c ^ (-p.θ) := by
    calc p.a / z ≤ p.a / c := by gcongr
      _ = p.a ^ p.θ * p.a ^ (1 - p.θ) / c := by
          rw [← Real.rpow_add ha]; norm_num
      _ ≤ p.a ^ p.θ * c ^ (1 - p.θ) / c := by
          have : 0 ≤ 1 - p.θ := by linarith
          gcongr
      _ = p.a ^ p.θ * c ^ (-p.θ) := by
          rw [mul_div_assoc]; congr 1
          rw [show -p.θ = (1 - p.θ) - 1 by ring, Real.rpow_sub_one hc.ne']
  have h2 : (p.H * c ^ p.θ) ^ 2 / p.a / z
      ≤ p.H ^ 2 / p.a * max 1 (p.a ^ (3 * p.θ - 1)) * c ^ (-p.θ) := by
    have h3 : c ^ (3 * p.θ - 1) ≤ max 1 (p.a ^ (3 * p.θ - 1)) := by
      rcases le_total 0 (3 * p.θ - 1) with h4 | h4
      · exact (Real.rpow_le_one hc.le c2 h4).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_nonpos ha c1 h4).trans (le_max_right _ _)
    calc (p.H * c ^ p.θ) ^ 2 / p.a / z ≤ (p.H * c ^ p.θ) ^ 2 / p.a / c := by gcongr
      _ = p.H ^ 2 / p.a * c ^ (3 * p.θ - 1) * c ^ (-p.θ) := by
          rw [mul_assoc, ← Real.rpow_add hc, show 3 * p.θ - 1 + -p.θ = (p.θ + p.θ) - 1 by ring,
            Real.rpow_sub_one hc.ne', Real.rpow_add hc]
          ring
      _ ≤ _ := by gcongr
  rw [add_div, add_mul]
  exact add_le_add h1 h2

/-- The drift: small and big values together. -/
lemma err_theta {p : Par} {x z b t X : ℝ} (h : p.Ok x) (z0 : 0 ≤ z) (hg : p.Good z b) (t0 : 0 ≤ t)
    (ht : t ≤ p.h z) (hX : 0 ≤ X) :
    2 * (p.a ^ 2 / errV p.a (X - p.Y z t b) ^ 3) * (√X - p.al z b) ^ 2 ≤ 8 * (errQ p * p.g z) := by
  have ha := h.a0
  have hg1 := g_ge_one h z
  have hdd := err_ddV ha (X - p.Y z t b)
  have hv := errV_pos ha (X - p.Y z t b)
  have hge := errV_ge ha (X - p.Y z t b)
  have habs := errV_abs p.a (X - p.Y z t b)
  have hsq := errV_sq p.a (X - p.Y z t b)
  rcases le_or_gt z p.a with hz | hz
  · obtain ⟨d1, d2, d3, d4⟩ := det_small (b := b) h z0 hz t0 ht
    rw [d1, sub_zero, Real.sq_sqrt hX]
    have hXl : X ≤ 3 * errV p.a (X - p.Y z t b) := by
      have := le_abs_self (X - p.Y z t b)
      linarith
    set v := errV p.a (X - p.Y z t b)
    have h1 : p.a ^ 2 / v ^ 3 * X ≤ 3 := by
      calc p.a ^ 2 / v ^ 3 * X ≤ v ^ 2 / v ^ 3 * (3 * v) := by gcongr
        _ = 3 := by field_simp
    have h2 : (1 : ℝ) ≤ errQ p * p.g z := by
      have e1 : p.g z = p.a ^ (-p.θ) := by
        unfold Par.g Par.c
        rw [max_eq_right hz, min_eq_left (h.a1.trans (by norm_num))]
      have hH := h.H0
      calc (1 : ℝ) = p.a ^ p.θ * p.a ^ (-p.θ) := by rw [← Real.rpow_add ha]; simp
        _ ≤ errQ p * p.g z := by
          rw [e1]; unfold errQ
          gcongr
          have : 0 ≤ p.H ^ 2 / p.a * max 1 (p.a ^ (3 * p.θ - 1)) := by positivity
          linarith
    linarith
  · obtain ⟨d1, d2, d3, d4, d5⟩ := det_big h hz hg t0 ht
    have hz0 : 0 < z := ha.trans hz
    have hbig := err_theta_big h hz
    have hsz : 0 < √z := Real.sqrt_pos.2 hz0
    set A := p.al z b
    set Y := p.Y z t b
    have hA : 0 < A := by linarith
    have hA2 : 9 / 16 * z ≤ A ^ 2 := by
      calc 9 / 16 * z = (3 / 4 * √z) ^ 2 := by rw [mul_pow, Real.sq_sqrt hz0.le]; norm_num
        _ ≤ A ^ 2 := by gcongr
    set D := X - Y with hD
    set H := p.h z
    have hH0 : 0 ≤ H := t0.trans ht
    have h1 : (√X - A) ^ 2 * A ^ 2 ≤ (D + (p.δ - 1) * t) ^ 2 := by
      have e1 : D + (p.δ - 1) * t = (√X - A) * (√X + A) := by
        have : (√X) ^ 2 = X := Real.sq_sqrt hX
        rw [hD, d5]; ring_nf; rw [this]; ring
      rw [e1, mul_pow]
      have : 0 ≤ √X := Real.sqrt_nonneg _
      gcongr
      linarith
    have h2 : (D + (p.δ - 1) * t) ^ 2 ≤ 2 * (D ^ 2 + H ^ 2) := by
      have h3 : ((p.δ - 1) * t) ^ 2 ≤ H ^ 2 := by
        have h4 : (p.δ - 1) ^ 2 ≤ 1 := by have := h.δ0; have := h.δ2; nlinarith
        calc ((p.δ - 1) * t) ^ 2 = (p.δ - 1) ^ 2 * t ^ 2 := by ring
          _ ≤ 1 * H ^ 2 := by gcongr
          _ = _ := one_mul _
      nlinarith [sq_nonneg (D - (p.δ - 1) * t)]
    have h3 : (√X - A) ^ 2 ≤ 32 / 9 * (D ^ 2 + H ^ 2) / z := by
      rw [le_div_iff₀ hz0]
      have h5 : (√X - A) ^ 2 * (9 / 16 * z) ≤ (√X - A) ^ 2 * A ^ 2 := by gcongr
      linarith
    set v := errV p.a D
    have h6 : p.a ^ 2 / v ^ 3 * D ^ 2 ≤ p.a := by
      calc p.a ^ 2 / v ^ 3 * D ^ 2 ≤ p.a * v / v ^ 3 * v ^ 2 := by
            rw [hsq]
            gcongr
            · nlinarith
            · nlinarith
        _ = p.a := by field_simp
    have h7 : p.a ^ 2 / v ^ 3 * H ^ 2 ≤ H ^ 2 / p.a := by
      calc _ ≤ 1 / p.a * H ^ 2 := mul_le_mul_of_nonneg_right hdd.2 (sq_nonneg _)
        _ = _ := by ring
    calc 2 * (p.a ^ 2 / v ^ 3) * (√X - A) ^ 2
        ≤ 2 * (p.a ^ 2 / v ^ 3) * (32 / 9 * (D ^ 2 + H ^ 2) / z) := by
          have := hdd.1
          gcongr
      _ = 64 / 9 * ((p.a ^ 2 / v ^ 3 * D ^ 2 + p.a ^ 2 / v ^ 3 * H ^ 2) / z) := by ring
      _ ≤ 8 * ((p.a + H ^ 2 / p.a) / z) := by gcongr; norm_num
      _ ≤ _ := by gcongr

end SB
end

section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace SB

/-! ### ERR, one fine step -/

section Moments

/-- Moments of the standard Gaussian law. -/
noncomputable def errM (k : ℕ) : ℝ := ∫ y, y ^ k ∂(gaussianReal 0 1)

lemma err_pow_int (v : ℝ≥0) (k : ℕ) : Integrable (fun y : ℝ => y ^ k) (gaussianReal 0 v) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h := (memLp_id_gaussianReal (μ := 0) (v := v) (k : ℝ≥0)).integrable_norm_pow
    (by simpa using hk.ne')
  refine h.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  simp

lemma errM_one : errM 1 = 0 := by simp [errM]

lemma errM_two : errM 2 = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa [errM] using h

lemma errM_three : errM 3 = 0 := by
  have h : ∫ y, y ^ 3 ∂((gaussianReal 0 1).map fun y : ℝ => -y) = errM 3 := by
    rw [gaussianReal_map_neg]; simp [errM]
  rw [integral_map (by fun_prop) (by fun_prop)] at h
  have h2 : ∫ y : ℝ, (-y) ^ 3 ∂(gaussianReal 0 1) = -errM 3 := by
    unfold errM
    rw [← integral_neg]
    congr 1; ext y; ring
  linarith

lemma errM_four : 0 ≤ errM 4 := integral_nonneg fun y => by positivity

lemma errM_eight : 0 ≤ errM 8 := integral_nonneg fun y => by positivity

lemma err_mom {κ : ℝ} {L : ℕ} (hκ : κ ^ 4 = 1 / (L : ℝ)) (k : ℕ) :
    ∫ y, y ^ k ∂(gaussianReal 0 (1 / (L : ℝ≥0))) = (κ ^ 2) ^ k * errM k := by
  have h : gaussianReal 0 (1 / (L : ℝ≥0)) = (gaussianReal 0 1).map (κ ^ 2 * ·) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      push_cast
      rw [← hκ]; ring
  rw [h, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow]
  rw [integral_const_mul, errM]

end Moments

/-- `f` is integrable with integral `c`. -/
def ErrI {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) (f : Ω → ℝ) (c : ℝ) : Prop :=
  Integrable f P ∧ ∫ ω, f ω ∂P = c

section ErrI

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {f g : Ω → ℝ} {c d : ℝ}

lemma ErrI.add (hf : ErrI P f c) (hg : ErrI P g d) : ErrI P (fun ω => f ω + g ω) (c + d) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

lemma ErrI.smul (hf : ErrI P f c) (k : ℝ) : ErrI P (fun ω => k * f ω) (k * c) :=
  ⟨hf.1.const_mul k, by rw [integral_const_mul, hf.2]⟩

lemma ErrI.const [IsProbabilityMeasure P] (k : ℝ) : ErrI P (fun _ => k) k :=
  ⟨integrable_const k, by simp⟩

lemma ErrI.congr (hf : ErrI P f c) (h : ∀ ω, g ω = f ω) (hc : c = d) : ErrI P g d := by
  have e : g = f := funext h
  rw [e, ← hc]; exact hf

lemma err_I (hf : Integrable f P) : ErrI P f (∫ ω, f ω ∂P) := ⟨hf, rfl⟩

/-- Domination. -/
lemma ErrI.dom (hg : ErrI P g d) (hf : Measurable f) (h0 : ∀ ω, 0 ≤ f ω) (h : ∀ ω, f ω ≤ g ω) :
    Integrable f P ∧ ∫ ω, f ω ∂P ≤ d := by
  have hi : Integrable f P := hg.1.mono' hf.aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]; exact h ω)
  exact ⟨hi, hg.2 ▸ integral_mono hi hg.1 h⟩

end ErrI

section Step

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : ℕ → MeasurableSpace Ω}
  {L : ℕ} {ξ : ℕ → Ω → ℝ} {κ : ℝ} {i : ℕ}

lemma err_fac (hN : Noise P 𝓖 L ξ) (hκ : κ ^ 4 = 1 / (L : ℝ)) (k : ℕ) {f : Ω → ℝ}
    (hf : Measurable[𝓖 i] f) (hfi : Integrable f P) :
    ErrI P (fun ω => f ω * ξ i ω ^ k) ((∫ ω, f ω ∂P) * ((κ ^ 2) ^ k * errM k)) := by
  have := hN.prob
  have hξ : Measurable (ξ i) := (hN.meas i).mono (hN.le _) le_rfl
  have hfm : Measurable f := hf.mono (hN.le i) le_rfl
  have hind : IndepFun f (ξ i) P := by
    rw [IndepFun_iff_Indep]
    exact (indep_of_indep_of_le_right (hN.indep i) hf.comap_le).symm
  have hind2 : IndepFun f (fun ω => ξ i ω ^ k) P :=
    hind.comp measurable_id (measurable_id.pow_const k)
  have hpow : Integrable (fun ω => ξ i ω ^ k) P := by
    have h := err_pow_int (1 / (L : ℝ≥0)) k
    rw [← hN.law i] at h
    exact h.comp_measurable hξ
  refine ⟨hind2.integrable_mul hfi hpow, ?_⟩
  rw [hind2.integral_fun_mul_eq_mul_integral hfi.aestronglyMeasurable hpow.aestronglyMeasurable,
    ← err_mom hκ k, ← hN.law i, integral_map hξ.aemeasurable (by fun_prop)]

variable {s β b₁ b₂ : Ω → ℝ} {B B₁ B₂ : ℝ}

/-- The one-step noise term. -/
noncomputable def errE (κ : ℝ) (s β y : Ω → ℝ) (ω : Ω) : ℝ :=
  2 * s ω * y ω - β ω * (y ω ^ 2 - κ ^ 4)

lemma err_int_of_bdd [IsFiniteMeasure P] {f g : Ω → ℝ} {c : ℝ} (hf : Measurable f)
    (hc : ∀ ω, |f ω| ≤ c) (hg : Integrable g P) : Integrable (fun ω => f ω * g ω) P := by
  refine (hg.norm.const_mul c).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hc ω) (norm_nonneg _)

/-- The noise term is centred. -/
lemma err_E1 (hN : Noise P 𝓖 L ξ) (hκ : κ ^ 4 = 1 / (L : ℝ))
    (hs : Measurable[𝓖 i] s) (hβ : Measurable[𝓖 i] β) (hb : Measurable[𝓖 i] b₁)
    (hsi : Integrable s P) (hβ1 : ∀ ω, |β ω| ≤ 1) (hb1 : ∀ ω, |b₁ ω| ≤ 1) :
    ErrI P (fun ω => b₁ ω * errE κ s β (ξ i) ω) 0 := by
  have := hN.prob
  have le := hN.le i
  have i1 : Integrable (fun ω => b₁ ω * s ω) P := err_int_of_bdd (hb.mono le le_rfl) hb1 hsi
  have i2 : Integrable (fun ω => b₁ ω * β ω) P := err_int_of_bdd (hb.mono le le_rfl) hb1
    (Integrable.of_bound (hβ.mono le le_rfl).aestronglyMeasurable 1 (ae_of_all _ hβ1))
  have a1 := err_fac hN hκ 1 (hb.mul hs) i1
  have c1 := err_fac hN hκ 2 (hb.mul hβ) i2
  refine (((a1.smul 2).add (c1.smul (-1))).add ((err_I i2).smul (κ ^ 4))).congr
    (fun ω => ?_) ?_
  · simp only [errE, Pi.mul_apply]; ring
  · simp only [Pi.mul_apply]
    rw [errM_one, errM_two]; ring

/-- The second order term. -/
lemma err_E2 (hN : Noise P 𝓖 L ξ) (hκ : κ ^ 4 = 1 / (L : ℝ))
    (hs : Measurable[𝓖 i] s) (hβ : Measurable[𝓖 i] β) (hb : Measurable[𝓖 i] b₂)
    (hsi : Integrable s P) (hs2 : Integrable (fun ω => s ω ^ 2) P)
    (hβ1 : ∀ ω, |β ω| ≤ 1) (hb0 : ∀ ω, 0 ≤ b₂ ω) (hb1 : ∀ ω, b₂ ω ≤ B) :
    Integrable (fun ω => b₂ ω * errE κ s β (ξ i) ω ^ 2) P ∧
      ∫ ω, b₂ ω * errE κ s β (ξ i) ω ^ 2 ∂P
        ≤ 4 * κ ^ 4 * ∫ ω, b₂ ω * s ω ^ 2 ∂P + κ ^ 8 * (B * errM 4) := by
  have := hN.prob
  have le := hN.le i
  have hb2 : ∀ ω, |b₂ ω| ≤ B := fun ω => by rw [abs_of_nonneg (hb0 ω)]; exact hb1 ω
  have hB : 0 ≤ B := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    exact (hb0 ω).trans (hb1 ω)
  have hbβ : ∀ ω, |b₂ ω * β ω| ≤ B := fun ω => by
    rw [abs_mul]
    calc |b₂ ω| * |β ω| ≤ B * 1 := mul_le_mul (hb2 ω) (hβ1 ω) (abs_nonneg _) hB
      _ = B := mul_one B
  have hβ2 : ∀ ω, β ω ^ 2 ≤ 1 := fun ω => by
    have := abs_le_one_iff_mul_self_le_one.1 (hβ1 ω)
    linarith [sq (β ω)]
  have i1 : Integrable (fun ω => b₂ ω * s ω ^ 2) P := err_int_of_bdd (hb.mono le le_rfl) hb2 hs2
  have i2 : Integrable (fun ω => b₂ ω * β ω * s ω) P :=
    err_int_of_bdd ((hb.mul hβ).mono le le_rfl) hbβ hsi
  have i3 : Integrable (fun ω => b₂ ω * β ω ^ 2) P := by
    refine err_int_of_bdd (hb.mono le le_rfl) hb2
      (Integrable.of_bound ((hβ.pow_const 2).mono le le_rfl).aestronglyMeasurable 1
        (ae_of_all _ fun ω => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hβ2 ω
  have a1 := err_fac hN hκ 2 (hb.mul (hs.pow_const 2)) i1
  have c1 := err_fac hN hκ 3 ((hb.mul hβ).mul hs) i2
  have d1 := err_fac hN hκ 1 ((hb.mul hβ).mul hs) i2
  have e1 := err_fac hN hκ 4 (hb.mul (hβ.pow_const 2)) i3
  have f1 := err_fac hN hκ 2 (hb.mul (hβ.pow_const 2)) i3
  have key : ErrI P (fun ω => b₂ ω * errE κ s β (ξ i) ω ^ 2)
      (4 * κ ^ 4 * ∫ ω, b₂ ω * s ω ^ 2 ∂P + κ ^ 8 * ((∫ ω, b₂ ω * β ω ^ 2 ∂P) * errM 4)
        - κ ^ 8 * ∫ ω, b₂ ω * β ω ^ 2 ∂P) := by
    refine (((((a1.smul 4).add (c1.smul (-4))).add (d1.smul (4 * κ ^ 4))).add e1).add
      (f1.smul (-2 * κ ^ 4))).add ((err_I i3).smul (κ ^ 8)) |>.congr (fun ω => ?_) ?_
    · simp only [errE, Pi.mul_apply]; ring
    · simp only [Pi.mul_apply]
      rw [errM_one, errM_two, errM_three]; ring
  refine ⟨key.1, ?_⟩
  have k1 : ∫ ω, b₂ ω * β ω ^ 2 ∂P ≤ B := by
    calc ∫ ω, b₂ ω * β ω ^ 2 ∂P ≤ ∫ _, B ∂P := by
          refine integral_mono i3 (integrable_const _) fun ω => ?_
          calc b₂ ω * β ω ^ 2 ≤ B * 1 := mul_le_mul (hb1 ω) (hβ2 ω) (sq_nonneg _) hB
            _ = B := mul_one B
      _ = B := by simp
  have k2 : 0 ≤ ∫ ω, b₂ ω * β ω ^ 2 ∂P := integral_nonneg fun ω =>
    mul_nonneg (hb0 ω) (sq_nonneg _)
  rw [key.2]
  have hm := errM_four
  have k3 : κ ^ 8 * ((∫ ω, b₂ ω * β ω ^ 2 ∂P) * errM 4) ≤ κ ^ 8 * (B * errM 4) := by gcongr
  have k4 : 0 ≤ κ ^ 8 * ∫ ω, b₂ ω * β ω ^ 2 ∂P := by positivity
  linarith

lemma errE_meas (hξ : Measurable (ξ i)) (hs : Measurable s) (hβ : Measurable β) :
    Measurable (errE κ s β (ξ i)) := by unfold errE; fun_prop

/-- Second and fourth moment of the noise term. -/
lemma err_E34 (hN : Noise P 𝓖 L ξ) (hκ : κ ^ 4 = 1 / (L : ℝ)) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hs : Measurable[𝓖 i] s) (hβ : Measurable[𝓖 i] β)
    (hs2 : Integrable (fun ω => s ω ^ 2) P) (hs4 : Integrable (fun ω => s ω ^ 4) P)
    (hB1 : ∫ ω, s ω ^ 2 ∂P ≤ B₁) (hB2 : ∫ ω, s ω ^ 4 ∂P ≤ B₂) (hβ1 : ∀ ω, |β ω| ≤ 1) :
    (Integrable (fun ω => errE κ s β (ξ i) ω ^ 2) P ∧
      ∫ ω, errE κ s β (ξ i) ω ^ 2 ∂P ≤ κ ^ 4 * (8 * B₁ + 2 * (errM 4 + 1))) ∧
    (Integrable (fun ω => errE κ s β (ξ i) ω ^ 4) P ∧
      ∫ ω, errE κ s β (ξ i) ω ^ 4 ∂P ≤ κ ^ 8 * (128 * (B₂ * errM 4) + 16 * (errM 8 + 1))) := by
  have := hN.prob
  have le := hN.le i
  have hξ : Measurable (ξ i) := (hN.meas i).mono (hN.le _) le_rfl
  have hEm := errE_meas (κ := κ) hξ (hs.mono le le_rfl) (hβ.mono le le_rfl)
  have hone : Integrable (fun _ : Ω => (1 : ℝ)) P := integrable_const _
  have m4 := errM_four
  have m8 := errM_eight
  have a1 := err_fac hN hκ 2 (hs.pow_const 2) hs2
  have b1 := err_fac (i := i) hN hκ 4 measurable_const hone
  have c1 := err_fac hN hκ 4 (hs.pow_const 4) hs4
  have d1 := err_fac (i := i) hN hκ 8 measurable_const hone
  have hβ2 : ∀ ω, β ω ^ 2 ≤ 1 := fun ω => by
    have := abs_le_one_iff_mul_self_le_one.1 (hβ1 ω)
    linarith [sq (β ω)]
  have hκ4 : (0 : ℝ) < κ ^ 4 := by positivity
  have p1 : ∀ ω, (β ω * (ξ i ω ^ 2 - κ ^ 4)) ^ 2 ≤ ξ i ω ^ 4 + κ ^ 8 := fun ω => by
    calc (β ω * (ξ i ω ^ 2 - κ ^ 4)) ^ 2 = β ω ^ 2 * (ξ i ω ^ 2 - κ ^ 4) ^ 2 := by ring
      _ ≤ 1 * (ξ i ω ^ 2 - κ ^ 4) ^ 2 := by gcongr; exact hβ2 ω
      _ = ξ i ω ^ 4 + κ ^ 8 - 2 * (ξ i ω ^ 2 * κ ^ 4) := by ring
      _ ≤ ξ i ω ^ 4 + κ ^ 8 := by
        have : 0 ≤ ξ i ω ^ 2 * κ ^ 4 := by positivity
        linarith
  have q1 : ∀ ω, errE κ s β (ξ i) ω ^ 2 ≤ 8 * (s ω ^ 2 * ξ i ω ^ 2) + 2 * (1 * ξ i ω ^ 4)
      + 2 * κ ^ 8 := fun ω => by
    have h := p1 ω
    have h2 := sq_nonneg (2 * s ω * ξ i ω + β ω * (ξ i ω ^ 2 - κ ^ 4))
    unfold errE
    nlinarith only [h, h2]
  have q2 : ∀ ω, errE κ s β (ξ i) ω ^ 4 ≤ 128 * (s ω ^ 4 * ξ i ω ^ 4) + 8 * (2 * (1 * ξ i ω ^ 8)
      + 2 * κ ^ 16) := fun ω => by
    have h := p1 ω
    have h3 : errE κ s β (ξ i) ω ^ 2
        ≤ 2 * (4 * (s ω ^ 2 * ξ i ω ^ 2)) + 2 * (ξ i ω ^ 4 + κ ^ 8) := by
      have := q1 ω; linarith
    calc errE κ s β (ξ i) ω ^ 4 = (errE κ s β (ξ i) ω ^ 2) ^ 2 := by ring
      _ ≤ (2 * (4 * (s ω ^ 2 * ξ i ω ^ 2)) + 2 * (ξ i ω ^ 4 + κ ^ 8)) ^ 2 := by gcongr
      _ ≤ _ := by
        nlinarith only [sq_nonneg (4 * (s ω ^ 2 * ξ i ω ^ 2) - (ξ i ω ^ 4 + κ ^ 8)),
          sq_nonneg (ξ i ω ^ 4 - κ ^ 8)]
  have r1 := ((a1.smul 8).add (b1.smul 2)).add (ErrI.const (P := P) (2 * κ ^ 8))
  have r2 := (c1.smul 128).add (((d1.smul 2).add (ErrI.const (P := P) (2 * κ ^ 16))).smul 8)
  have hk8 : κ ^ 8 ≤ κ ^ 4 := pow_le_pow_of_le_one hκ0.le hκ1 (by norm_num)
  have hk16 : κ ^ 16 ≤ κ ^ 8 := pow_le_pow_of_le_one hκ0.le hκ1 (by norm_num)
  obtain ⟨u1, u2⟩ := r1.dom (hEm.pow_const 2) (fun ω => by positivity) q1
  obtain ⟨v1, v2⟩ := r2.dom (hEm.pow_const 4) (fun ω => by positivity) q2
  have one : ∫ _ : Ω, (1 : ℝ) ∂P = 1 := by simp
  rw [one, errM_two] at u2
  rw [one] at v2
  refine ⟨⟨u1, u2.trans ?_⟩, v1, v2.trans ?_⟩
  · have k1 : κ ^ 4 * ∫ ω, s ω ^ 2 ∂P ≤ κ ^ 4 * B₁ := by gcongr
    have k2 : κ ^ 8 * (errM 4 + 1) ≤ κ ^ 4 * (errM 4 + 1) := by gcongr
    linarith
  · have k1 : κ ^ 8 * errM 4 * ∫ ω, s ω ^ 4 ∂P ≤ κ ^ 8 * errM 4 * B₂ := by gcongr
    have k2 : κ ^ 16 * (errM 8 + 1) ≤ κ ^ 8 * (errM 8 + 1) := by gcongr
    linarith

end Step

end SB
end

section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace SB

/-! ### ERR, one fine step of the smooth absolute value of the error -/

section Path

variable {p : Par} {x : ℝ} {L : ℕ} {w : ℕ → ℝ} {i : ℕ}

lemma err_Yp_le (h : p.Ok x) (hL0 : 0 < L) (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) (w0 : w 0 = 0)
    (hi : i ≤ L) (ha : p.Alive L x w i) : |p.Yp L x w i| ≤ 2 * p.K + 1 := by
  obtain ⟨z0, zK, hg⟩ := alive_state h w0 ha
  have hK : 0 < p.K := h.x0.trans_le h.xK
  have h1 := h.a1
  have h0 := h.a0
  rcases hi.lt_or_eq with hi | rfl
  · obtain ⟨t0, t1⟩ := tm_le (x := x) (w := w) h hL hi
    have ht : p.tm L x w i ≤ p.h (p.Z L x w i) := by
      have : (0 : ℝ) ≤ 1 / L := by positivity
      linarith
    unfold Par.Yp
    rw [abs_le]
    rcases le_or_gt (p.Z L x w i) p.a with hz | hz
    · obtain ⟨-, -, d3, d4⟩ := det_small (b := p.inc L x w i) h z0 hz t0 ht
      constructor <;> linarith
    · obtain ⟨-, -, d3, d4, -⟩ := det_big h hz hg t0 ht
      constructor <;> linarith
  · rw [Yp_end h hL0 w0 ha, abs_le]
    constructor <;> linarith

lemma err_alp_le (h : p.Ok x) (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) (w0 : w 0 = 0)
    (hi : i < L) (ha : p.Alive L x w i) : p.alp L x w i ^ 2 ≤ 2 * p.K := by
  obtain ⟨z0, zK, hg⟩ := alive_state h w0 ha
  have hK : 0 < p.K := h.x0.trans_le h.xK
  have h0 := h.a0
  obtain ⟨t0, t1⟩ := tm_le (x := x) (w := w) h hL hi
  have ht : p.tm L x w i ≤ p.h (p.Z L x w i) := by
    have : (0 : ℝ) ≤ 1 / L := by positivity
    linarith
  unfold Par.alp
  rcases le_or_gt (p.Z L x w i) p.a with hz | hz
  · obtain ⟨d1, -⟩ := det_small (b := p.inc L x w i) h z0 hz t0 ht
    rw [d1]; nlinarith
  · obtain ⟨d1, d2, -⟩ := det_big h hz hg t0 ht
    have hs := Real.sqrt_nonneg (p.Z L x w i)
    have hs2 := Real.sq_sqrt z0
    calc p.al (p.Z L x w i) (p.inc L x w i) ^ 2 ≤ (5 / 4 * √(p.Z L x w i)) ^ 2 := by
          have : 0 ≤ p.al (p.Z L x w i) (p.inc L x w i) := by linarith
          gcongr
      _ = 25 / 16 * p.Z L x w i := by rw [mul_pow, hs2]; norm_num
      _ ≤ _ := by linarith

lemma err_theta_path (h : p.Ok x) (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) (w0 : w 0 = 0)
    (hi : i < L) (ha : p.Alive L x w i) {X : ℝ} (hX : 0 ≤ X) :
    2 * (p.a ^ 2 / errV p.a (X - p.Yp L x w i) ^ 3) * (√X - p.alp L x w i) ^ 2
      ≤ 8 * (errQ p * p.g (p.Z L x w i)) := by
  obtain ⟨z0, zK, hg⟩ := alive_state h w0 ha
  obtain ⟨t0, t1⟩ := tm_le (x := x) (w := w) h hL hi
  have ht : p.tm L x w i ≤ p.h (p.Z L x w i) := by
    have : (0 : ℝ) ≤ 1 / L := by positivity
    linarith
  exact err_theta h z0 hg t0 ht hX

end Path

/-- Constants of one step. -/
noncomputable def errC3 (p : Par) (CX : ℝ) : ℝ := 8 * (2 * (CX + 1) + 4 * p.K) + 2 * (errM 4 + 1)
noncomputable def errC4 (p : Par) (CX : ℝ) : ℝ :=
  128 * ((8 * CX + 32 * p.K ^ 2) * errM 4) + 16 * (errM 8 + 1)
noncomputable def errC (p : Par) (CX : ℝ) : ℝ :=
  1 / p.a * errM 4 + (4 / p.a ^ 2 + 1 / p.a) * errC3 p CX + 4 / p.a ^ 2 * errC4 p CX
    + (1 / p.a + 1 / (2 * p.a)) * CX

lemma err_scal {a κ m c3 c4 c : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hm : 0 ≤ m)
    (h3 : 0 ≤ c3) (h4 : 0 ≤ c4) (hc : 0 ≤ c) :
    κ ^ 8 * (1 / a * m) + (4 / a ^ 2 * κ ^ 2 + 1 / a * κ) * (κ ^ 4 * c3)
      + 4 / a ^ 2 / κ ^ 2 * (κ ^ 8 * c4) + (1 / a / κ + 1 / (2 * a)) * (c * κ ^ 6)
      ≤ κ ^ 5 * (1 / a * m + (4 / a ^ 2 + 1 / a) * c3 + 4 / a ^ 2 * c4
          + (1 / a + 1 / (2 * a)) * c) := by
  have k8 : κ ^ 8 ≤ κ ^ 5 := pow_le_pow_of_le_one hκ.le hκ1 (by norm_num)
  have k6 : κ ^ 6 ≤ κ ^ 5 := pow_le_pow_of_le_one hκ.le hκ1 (by norm_num)
  have e : κ ^ 8 * (1 / a * m) + (4 / a ^ 2 * κ ^ 2 + 1 / a * κ) * (κ ^ 4 * c3)
      + 4 / a ^ 2 / κ ^ 2 * (κ ^ 8 * c4) + (1 / a / κ + 1 / (2 * a)) * (c * κ ^ 6)
      = κ ^ 8 * (1 / a * m) + κ ^ 6 * (4 / a ^ 2 * c3) + κ ^ 5 * (1 / a * c3)
        + κ ^ 6 * (4 / a ^ 2 * c4) + κ ^ 5 * (1 / a * c) + κ ^ 6 * (1 / (2 * a) * c) := by
    field_simp
    ring
  have j1 : κ ^ 8 * (1 / a * m) ≤ κ ^ 5 * (1 / a * m) := by gcongr
  have j2 : κ ^ 6 * (4 / a ^ 2 * c3) ≤ κ ^ 5 * (4 / a ^ 2 * c3) := by gcongr
  have j3 : κ ^ 6 * (4 / a ^ 2 * c4) ≤ κ ^ 5 * (4 / a ^ 2 * c4) := by gcongr
  have j4 : κ ^ 6 * (1 / (2 * a) * c) ≤ κ ^ 5 * (1 / (2 * a) * c) := by gcongr
  rw [e]
  linarith

section Step

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : ℕ → MeasurableSpace Ω}
  {p : Par} {x CX : ℝ} {L : ℕ} {ξ X : ℕ → Ω → ℝ} {κ : ℝ} {i : ℕ}

lemma err_X_le (hC : Coupled P 𝓖 p.δ x L CX ξ X) (i : ℕ) (ω : Ω) : X i ω ≤ X i ω ^ 2 + 1 := by
  nlinarith [sq_nonneg (X i ω - 1), hC.nonneg i ω]

/-- The error at the fine time `i`, on the event alive, is integrable. -/
lemma err_V_int (h : p.Ok x) (hN : Noise P 𝓖 L ξ) (hC : Coupled P 𝓖 p.δ x L CX ξ X)
    (hL0 : 0 < L) (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) (hi : i ≤ L) :
    IntegrableOn (fun ω => errV p.a (X i ω - p.Yp L x (pth ξ ω) i))
      {ω | p.Alive L x (pth ξ ω) i} P := by
  have := hN.prob
  have hS := hN.le i _ (alive_meas hN p x i)
  have hm : Measurable fun ω => errV p.a (X i ω - p.Yp L x (pth ξ ω) i) :=
    (errV_meas p.a).comp (((hC.meas i).sub (Yp_meas hN p x i)).mono (hN.le i) le_rfl)
  have hg : Integrable (fun ω => X i ω ^ 2 + (2 * p.K + 3)) P :=
    (hC.sq_int i hi).add (integrable_const _)
  refine hg.integrableOn.mono' hm.aestronglyMeasurable
    ((ae_restrict_iff' hS).2 (ae_of_all _ fun ω hω => ?_))
  have h1 := err_Yp_le h hL0 hL (pth_zero ω) hi hω
  have h2 := errV_le h.a0 (X i ω - p.Yp L x (pth ξ ω) i)
  have h3 := abs_sub (X i ω) (p.Yp L x (pth ξ ω) i)
  have h4 := err_X_le hC i ω
  have h5 := h.a1
  rw [abs_of_nonneg (hC.nonneg i ω)] at h3
  rw [Real.norm_eq_abs, abs_of_nonneg (errV_nonneg _ _)]
  linarith

lemma err_ind {S : Set Ω} (hS : MeasurableSet S) (f : Ω → ℝ) :
    ∫ ω, S.indicator (fun _ => (1 : ℝ)) ω * f ω ∂P = ∫ ω in S, f ω ∂P := by
  rw [← integral_indicator hS]
  congr 1; ext ω
  by_cases hω : ω ∈ S <;> simp [hω]

/-- One fine step of the smooth absolute value of the error. -/
lemma err_step (h : p.Ok x) (hN : Noise P 𝓖 L ξ) (hC : Coupled P 𝓖 p.δ x L CX ξ X)
    (hL0 : 0 < L) (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) (hκ : κ ^ 4 = 1 / (L : ℝ)) (hκ0 : 0 < κ)
    (hκ1 : κ ≤ 1) (hi : i < L) :
    ∫ ω in {ω | p.Alive L x (pth ξ ω) (i + 1)},
        errV p.a (X (i + 1) ω - p.Yp L x (pth ξ ω) (i + 1)) ∂P
      ≤ ∫ ω in {ω | p.Alive L x (pth ξ ω) i}, errV p.a (X i ω - p.Yp L x (pth ξ ω) i) ∂P
        + 8 * errQ p * (1 / (L : ℝ) * ∫ ω in {ω | p.Alive L x (pth ξ ω) i},
            p.g (p.Z L x (pth ξ ω) i) ∂P) + κ ^ 5 * errC p CX := by
  have := hN.prob
  have ha := h.a0
  have hK : 0 < p.K := h.x0.trans_le h.xK
  have le := hN.le i
  have hVi := err_V_int h hN hC hL0 hL hi.le
  have hS := alive_meas hN p x i
  have hS1 := hN.le _ _ (alive_meas hN p x (i + 1))
  set S := {ω | p.Alive L x (pth ξ ω) i} with hSdef
  have hS' : MeasurableSet S := le _ hS
  set J : Ω → ℝ := S.indicator fun _ => (1 : ℝ) with hJdef
  have hJ : Measurable[𝓖 i] J := measurable_const.indicator hS
  have hJ1 : ∀ ω ∈ S, J ω = 1 := fun ω hω => by simp [hJdef, hω]
  have hJ0 : ∀ ω ∉ S, J ω = 0 := fun ω hω => by simp [hJdef, hω]
  set D : Ω → ℝ := fun ω => X i ω - p.Yp L x (pth ξ ω) i with hDdef
  have hD : Measurable[𝓖 i] D := (hC.meas i).sub (Yp_meas hN p x i)
  have hVm : Measurable[𝓖 i] fun ω => errV p.a (D ω) := (errV_meas p.a).comp hD
  set s : Ω → ℝ := fun ω => J ω * (√(X i ω) - p.alp L x (pth ξ ω) i) with hsdef
  have hs : Measurable[𝓖 i] s := hJ.mul ((hC.meas i).sqrt.sub (alp_meas hN p x i))
  classical
  set β : Ω → ℝ := fun ω => J ω * (if p.Z L x (pth ξ ω) i ≤ p.a then 0 else 1) with hβdef
  have hβ : Measurable[𝓖 i] β := hJ.mul (Measurable.ite
    ((Z_meas hN p x i) measurableSet_Iic) measurable_const measurable_const)
  set b₁ : Ω → ℝ := fun ω => J ω * (D ω / errV p.a (D ω)) with hb1def
  have hb1 : Measurable[𝓖 i] b₁ := hJ.mul (hD.div hVm)
  set b₂ : Ω → ℝ := fun ω => J ω * (p.a ^ 2 / errV p.a (D ω) ^ 3 / 2) with hb2def
  have hb2 : Measurable[𝓖 i] b₂ :=
    hJ.mul ((measurable_const.div (hVm.pow_const 3)).div_const 2)
  -- bounds
  have hβ1 : ∀ ω, |β ω| ≤ 1 := fun ω => by
    by_cases hω : ω ∈ S
    · simp only [hβdef, hJ1 ω hω]; split_ifs <;> simp
    · simp [hβdef, hJ0 ω hω]
  have hb1' : ∀ ω, |b₁ ω| ≤ 1 := fun ω => by
    by_cases hω : ω ∈ S
    · simp only [hb1def, hJ1 ω hω, one_mul]; exact err_dV ha _
    · simp [hb1def, hJ0 ω hω]
  have hb20 : ∀ ω, 0 ≤ b₂ ω := fun ω => by
    have := (err_ddV ha (D ω)).1
    by_cases hω : ω ∈ S
    · simp only [hb2def, hJ1 ω hω, one_mul]; positivity
    · simp [hb2def, hJ0 ω hω]
  have hb21 : ∀ ω, b₂ ω ≤ 1 / p.a := fun ω => by
    have := err_ddV ha (D ω)
    by_cases hω : ω ∈ S
    · simp only [hb2def, hJ1 ω hω, one_mul]; linarith
    · simp only [hb2def, hJ0 ω hω, zero_mul]; positivity
  have hX0 := hC.nonneg i
  have hs2 : ∀ ω, s ω ^ 2 ≤ 2 * X i ω + 4 * p.K := fun ω => by
    have hx0 := hX0 ω
    by_cases hω : ω ∈ S
    · simp only [hsdef, hJ1 ω hω, one_mul]
      have h1 := err_alp_le h hL (pth_zero ω) hi hω
      have h2 := Real.sq_sqrt hx0
      nlinarith [sq_nonneg (√(X i ω) + p.alp L x (pth ξ ω) i)]
    · simp only [hsdef, hJ0 ω hω, zero_mul]
      have : (0 : ℝ) ^ 2 = 0 := by norm_num
      rw [this]; positivity
  have hs2' : ∀ ω, s ω ^ 2 ≤ 2 * X i ω ^ 2 + (2 + 4 * p.K) := fun ω => by
    have := hs2 ω; have := err_X_le hC i ω; linarith
  have hs4 : ∀ ω, s ω ^ 4 ≤ 8 * X i ω ^ 2 + 32 * p.K ^ 2 := fun ω => by
    calc s ω ^ 4 = (s ω ^ 2) ^ 2 := by ring
      _ ≤ (2 * X i ω + 4 * p.K) ^ 2 := by gcongr; exact hs2 ω
      _ ≤ _ := by nlinarith only [sq_nonneg (2 * X i ω - 4 * p.K)]
  have hsm := hs.mono le le_rfl
  have hXi := hC.sq_int i hi.le
  have hXl := hC.sq_le i hi.le
  have r2 := (hXi.const_mul 2).add (integrable_const (2 + 4 * p.K))
  have r4 := (hXi.const_mul 8).add (integrable_const (32 * p.K ^ 2))
  have is2 : Integrable (fun ω => s ω ^ 2) P :=
    r2.mono' (hsm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hs2' ω)
  have is4 : Integrable (fun ω => s ω ^ 4) P :=
    r4.mono' (hsm.pow_const 4).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hs4 ω)
  have is1 : Integrable s P := by
    refine (is2.add (integrable_const (1 : ℝ))).mono' hsm.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (s ω), sq_nonneg (|s ω| - 1), abs_nonneg (s ω)]
  have hB1 : ∫ ω, s ω ^ 2 ∂P ≤ 2 * (CX + 1) + 4 * p.K := by
    refine (integral_mono is2 r2 hs2').trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hXi.const_mul 2) (integrable_const _), integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  have hB2 : ∫ ω, s ω ^ 4 ∂P ≤ 8 * CX + 32 * p.K ^ 2 := by
    refine (integral_mono is4 r4 hs4).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hXi.const_mul 8) (integrable_const _), integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  -- the terms
  have E1 := err_E1 hN hκ hs hβ hb1 is1 hβ1 hb1'
  obtain ⟨E2, E2'⟩ := err_E2 hN hκ hs hβ hb2 is1 is2 hβ1 hb20 hb21
  obtain ⟨⟨E3, E3'⟩, E4, E4'⟩ := err_E34 hN hκ hκ0 hκ1 hs hβ is2 is4 hB1 hB2 hβ1
  set E := errE κ s β (ξ i) with hEdef
  set R := rem p.δ L ξ X i with hRdef
  have iR2 : Integrable (fun ω => R ω ^ 2) P := hC.rem_int i hi
  have hRm : Measurable R := by
    have m1 := (hC.meas (i + 1)).mono (hN.le _) le_rfl
    have m2 := (hC.meas i).mono (hN.le _) le_rfl
    have m3 := (hN.meas i).mono (hN.le _) le_rfl
    rw [hRdef]; unfold rem
    exact (((m1.sub m2).sub measurable_const).sub ((measurable_const.mul m2.sqrt).mul m3))
  have iR : Integrable R P := by
    refine (iR2.add (integrable_const (1 : ℝ))).mono' hRm.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (R ω), sq_nonneg (|R ω| - 1), abs_nonneg (R ω)]
  have hR0 : ∫ ω, b₁ ω * R ω ∂P = 0 := hC.rem_zero i hi b₁ hb1 ⟨1, hb1'⟩
  have ib1R : Integrable (fun ω => b₁ ω * R ω) P := err_int_of_bdd (hb1.mono le le_rfl) hb1' iR
  have hR2 : ∫ ω, R ω ^ 2 ∂P ≤ CX * κ ^ 6 := by
    have h1 := hC.rem_le i hi
    have h2 : (1 / (L : ℝ)) ^ (3 / 2 : ℝ) = κ ^ 6 := by
      rw [← hκ, ← Real.rpow_natCast κ 4, ← Real.rpow_mul hκ0.le, ← Real.rpow_natCast κ 6]
      norm_num
    rwa [h2] at h1
  have iJV : Integrable (fun ω => J ω * errV p.a (D ω)) P := by
    have := (integrable_indicator_iff hS').2 hVi
    refine this.congr (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ S <;> simp [hω, hJdef, hDdef]
  have hgm : Measurable fun ω => p.g (p.Z L x (pth ξ ω) i) :=
    ((g_meas p).comp (Z_meas hN p x i)).mono le le_rfl
  have ig : Integrable (fun ω => p.g (p.Z L x (pth ξ ω) i)) P := by
    refine Integrable.of_bound hgm.aestronglyMeasurable (p.a ^ (-p.θ)) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (g_ge_one h _))]
    exact g_le h _
  have iJg : Integrable (fun ω => J ω * p.g (p.Z L x (pth ξ ω) i)) P := by
    refine err_int_of_bdd (c := 1) (hJ.mono le le_rfl) (fun ω => ?_) ig
    by_cases hω : ω ∈ S
    · simp [hJ1 ω hω]
    · simp [hJ0 ω hω]
  have hth : 4 * ∫ ω, b₂ ω * s ω ^ 2 ∂P
      ≤ 8 * errQ p * ∫ ω in S, p.g (p.Z L x (pth ξ ω) i) ∂P := by
    rw [← err_ind hS', ← integral_const_mul, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => ?_) (iJg.const_mul _)
      (ae_of_all _ fun ω => ?_)
    · have := hb20 ω
      positivity
    · by_cases hω : ω ∈ S
      · have h1 := err_theta_path h hL (pth_zero ω) hi hω (hX0 ω)
        simp only [hb2def, hsdef, hDdef]
        rw [← hJdef, hJ1 ω hω]
        linarith
      · simp only [hb2def, hsdef]
        rw [← hJdef, hJ0 ω hω]
        simp
  -- the pointwise bound
  set c3 := 4 / p.a ^ 2 * κ ^ 2 + 1 / p.a * κ with hc3
  set c4 := 4 / p.a ^ 2 / κ ^ 2 with hc4
  set c5 := 1 / p.a / κ + 1 / (2 * p.a) with hc5
  have hc3' : 0 ≤ c3 := by positivity
  have hc4' : 0 ≤ c4 := by positivity
  have hc5' : 0 ≤ c5 := by positivity
  have hpt : ∀ ω ∈ S, errV p.a (D ω + E ω + R ω) ≤ J ω * errV p.a (D ω) + b₁ ω * E ω
      + b₂ ω * E ω ^ 2 + b₁ ω * R ω + c3 * E ω ^ 2 + c4 * E ω ^ 4 + c5 * R ω ^ 2 := by
    intro ω hω
    have h1 := err_taylor ha hκ0 (D ω) (E ω) (R ω)
    simp only [hb1def, hb2def, hJ1 ω hω, one_mul]
    refine h1.trans (le_of_eq ?_)
    rw [hc3, hc4, hc5]
    ring
  have hle : ∀ ω, ({ω | p.Alive L x (pth ξ ω) (i + 1)} : Set Ω).indicator
      (fun ω => errV p.a (X (i + 1) ω - p.Yp L x (pth ξ ω) (i + 1))) ω
      ≤ J ω * errV p.a (D ω) + b₁ ω * E ω
      + b₂ ω * E ω ^ 2 + b₁ ω * R ω + c3 * E ω ^ 2 + c4 * E ω ^ 4 + c5 * R ω ^ 2 := by
    intro ω
    by_cases h1 : ω ∈ {ω | p.Alive L x (pth ξ ω) (i + 1)}
    · rw [Set.indicator_of_mem h1]
      have hω : ω ∈ S := alive_mono h1
      refine le_trans (le_of_eq ?_) (hpt ω hω)
      congr 1
      rw [(alive_succ h hL (pth_zero ω) hi h1).1, Yn_eq, pth_succ]
      simp only [hDdef, hEdef, errE, hsdef, hβdef, hRdef, rem, hJ1 ω hω, one_mul]
      rw [hκ]
      split_ifs with hz
      · have : p.alp L x (pth ξ ω) i = 0 := by unfold Par.alp Par.al; rw [if_pos hz]
        rw [this]; ring
      · ring
    · rw [Set.indicator_of_notMem h1]
      by_cases hω : ω ∈ S
      · exact (errV_nonneg _ _).trans (hpt ω hω)
      · simp only [hb1def, hb2def, hJ0 ω hω, zero_mul, zero_add]
        positivity
  have j6 := ((((((err_I iJV).add E1).add (err_I E2)).add ⟨ib1R, hR0⟩).add
    ((err_I E3).smul c3)).add ((err_I E4).smul c4)).add ((err_I iR2).smul c5)
  rw [← integral_indicator hS1]
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => ?_) j6.1 (ae_of_all _ hle)).trans ?_
  · exact Set.indicator_nonneg (fun ω _ => errV_nonneg _ _) ω
  · rw [j6.2, err_ind hS']
    have m4 := errM_four
    have m8 := errM_eight
    have hCX := hC.C0
    have hsc := err_scal (c3 := errC3 p CX) (c4 := errC4 p CX) ha hκ0 hκ1 m4
      (by unfold errC3; positivity) (by unfold errC4; positivity) hCX
    have k1 : c3 * ∫ ω, E ω ^ 2 ∂P ≤ c3 * (κ ^ 4 * errC3 p CX) := by gcongr; exact E3'
    have k2 : c4 * ∫ ω, E ω ^ 4 ∂P ≤ c4 * (κ ^ 8 * errC4 p CX) := by gcongr; exact E4'
    have k3 : c5 * ∫ ω, R ω ^ 2 ∂P ≤ c5 * (CX * κ ^ 6) := by gcongr
    have k4 : κ ^ 4 * (4 * ∫ ω, b₂ ω * s ω ^ 2 ∂P)
        ≤ κ ^ 4 * (8 * errQ p * ∫ ω in S, p.g (p.Z L x (pth ξ ω) i) ∂P) := by gcongr
    rw [← hκ]
    unfold errC
    linarith

end Step

end SB
end

section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace SB
universe u


/-! ### ERR, the sum over all fine steps -/

lemma err_sum {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : ℕ → MeasurableSpace Ω}
    {p : Par} {x CX : ℝ} {L : ℕ} {ξ X : ℕ → Ω → ℝ} {κ : ℝ}
    (h : p.Ok x) (hN : Noise P 𝓖 L ξ) (hC : Coupled P 𝓖 p.δ x L CX ξ X)
    (hL0 : 0 < L) (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) (hκ : κ ^ 4 = 1 / (L : ℝ)) (hκ0 : 0 < κ)
    (hκ1 : κ ≤ 1) (i : ℕ) (hi : i ≤ L) :
    ∫ ω in {ω | p.Alive L x (pth ξ ω) i}, errV p.a (X i ω - p.Yp L x (pth ξ ω) i) ∂P
      ≤ p.a + 8 * errQ p * ∑ l ∈ range i, 1 / (L : ℝ) * ∫ ω in {ω | p.Alive L x (pth ξ ω) l},
            p.g (p.Z L x (pth ξ ω) l) ∂P + i * (κ ^ 5 * errC p CX) := by
  have := hN.prob
  induction i with
  | zero =>
    have e1 : {ω | p.Alive L x (pth ξ ω) 0} = Set.univ := by ext ω; simp [Par.Alive]
    have e2 : ∫ ω, errV p.a (X 0 ω - p.Yp L x (pth ξ ω) 0) ∂P = ∫ _, p.a ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hC.init] with ω hω
      rw [hω, Yp_zero h (pth_zero ω), sub_self, errV_zero h.a0]
    rw [e1, setIntegral_univ, e2]
    simp
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := err_step h hN hC hL0 hL hκ hκ0 hκ1 (show i < L by omega)
    rw [sum_range_succ]
    push_cast
    linarith

theorem err_bound (δ θ x : ℝ) (hδ : 0 < δ) (hδ2 : δ < 2) (hθ : 0 < θ) (hθδ : 2 * θ < δ) (hx : 0 < x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Par, p.δ = δ → p.θ = θ → p.Ok x → ∀ CX ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L ≥ L₀,
      ∀ {Ω : Type u} {m : MeasurableSpace Ω} (P : Measure Ω) (𝓖 : ℕ → MeasurableSpace Ω)
        (ξ X : ℕ → Ω → ℝ), Noise P 𝓖 L ξ → Coupled P 𝓖 δ x L CX ξ X →
        ∫ ω in {ω | p.Alive L x (pth ξ ω) L}, |X L ω - p.Z L x (pth ξ ω) L| ∂P
          ≤ p.a + C * (p.a ^ p.θ + p.H ^ 2 / p.a * max 1 (p.a ^ (3 * p.θ - 1))) + ε := by
  obtain ⟨C₀, hC₀, hocc⟩ := occ_lin.{u} δ θ x hδ hδ2 hθ hθδ hx
  refine ⟨8 * C₀, by positivity, fun p hpδ hpθ h CX ε hε => ?_⟩
  obtain ⟨L₁, hL₁⟩ := hocc p hpδ hpθ h
  subst hpδ
  have hr : 0 < p.H * p.a ^ p.θ := mul_pos h.H0 (Real.rpow_pos_of_pos h.a0 _)
  have t1 : Tendsto (fun L : ℕ => (1 / (L : ℝ)) ^ (1 / 4 : ℝ) * errC p CX) atTop (𝓝 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const
      (p := (1 / 4 : ℝ)) (Or.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at this
    simpa using this.mul_const (errC p CX)
  have t2 : Tendsto (fun L : ℕ => (L : ℝ) * (p.H * p.a ^ p.θ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hr
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1
    ((t1.eventually_le_const hε).and ((t2.eventually_ge_atTop 1).and (eventually_gt_atTop 0)))
  refine ⟨max L₁ L₂, fun L hL Ω m P 𝓖 ξ X hN hC => ?_⟩
  obtain ⟨b1, b2, b3⟩ := hL₂ L ((le_max_right _ _).trans hL)
  have hsum := hL₁ L ((le_max_left _ _).trans hL) P 𝓖 ξ hN
  have hLr : (0 : ℝ) < L := by exact_mod_cast b3
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast b3
  set κ : ℝ := (1 / (L : ℝ)) ^ (1 / 4 : ℝ) with hκd
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos (by positivity) _
  have hκ1 : κ ≤ 1 := Real.rpow_le_one (by positivity) (by rw [div_le_one hLr]; exact hL1)
    (by norm_num)
  have hκ : κ ^ 4 = 1 / (L : ℝ) := by
    rw [hκd, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hs := err_sum h hN hC b3 b2 hκ hκ0 hκ1 L le_rfl
  have hV := err_V_int h hN hC b3 b2 le_rfl
  have hS := hN.le _ _ (alive_meas hN p x L)
  have h1 : ∫ ω in {ω | p.Alive L x (pth ξ ω) L}, |X L ω - p.Z L x (pth ξ ω) L| ∂P
      ≤ ∫ ω in {ω | p.Alive L x (pth ξ ω) L}, errV p.a (X L ω - p.Yp L x (pth ξ ω) L) ∂P := by
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _) hV
      ((ae_restrict_iff' hS).2 (ae_of_all _ fun ω hω => ?_))
    simp only
    rw [Yp_end h b3 (pth_zero ω) hω]
    exact errV_abs _ _
  have h2 : (L : ℝ) * (κ ^ 5 * errC p CX) = κ * errC p CX := by
    rw [show (L : ℝ) * (κ ^ 5 * errC p CX) = L * κ ^ 4 * (κ * errC p CX) by ring, hκ]
    field_simp
  have h3 : 8 * errQ p * ∑ i ∈ range L, 1 / (L : ℝ) * ∫ ω in {ω | p.Alive L x (pth ξ ω) i},
      p.g (p.Z L x (pth ξ ω) i) ∂P ≤ 8 * errQ p * C₀ := by
    have := errQ_nonneg h
    gcongr
  have h4 : 8 * errQ p * C₀
      = 8 * C₀ * (p.a ^ p.θ + p.H ^ 2 / p.a * max 1 (p.a ^ (3 * p.θ - 1))) := by
    unfold errQ; ring
  rw [h2] at hs
  linarith

end SB
end

section
open OMA.S_finance_adaptive_squared_bessel MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace SB
universe u

/-! ### ALG, part 1: the scheme is an adaptive method -/

open Classical in
/-- The state after `k` samples, as a function of the `k` observed values. Nothing happens after
time `1`. -/
noncomputable def algo_sc (p : Par) (L : ℕ) (x : ℝ) : (k : ℕ) → (Fin k → ℝ) → St
  | 0, _ => (0, x, 0)
  | k + 1, v =>
    if (algo_sc p L x k (Fin.init v)).1 = L then algo_sc p L x k (Fin.init v)
    else p.upd L (algo_sc p L x k (Fin.init v)) (v (Fin.last k))

lemma algo_sc_meas (p : Par) (L : ℕ) (x : ℝ) (k : ℕ) : Measurable (algo_sc p L x k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have h0 : Measurable fun v : Fin (k + 1) → ℝ => (Fin.init v : Fin k → ℝ) :=
      measurable_pi_lambda _ fun j => measurable_pi_apply _
    have h1 : Measurable fun v : Fin (k + 1) → ℝ => algo_sc p L x k (Fin.init v) := ih.comp h0
    simp only [algo_sc]
    refine Measurable.ite ?_ h1 ((upd_meas p L).comp (h1.prodMk (measurable_pi_apply _)))
    exact (measurable_fst.comp h1) (measurableSet_singleton L)

open Classical in
/-- The state after `k` samples along the path `w`. -/
noncomputable def algo_run (p : Par) (L : ℕ) (x : ℝ) (w : ℝ≥0 → ℝ) : ℕ → St
  | 0 => (0, x, 0)
  | k + 1 =>
    if (algo_run p L x w k).1 = L then algo_run p L x w k
    else p.upd L (algo_run p L x w k) (w ((p.nxt L (algo_run p L x w k) : ℝ≥0) / L))

lemma algo_nxt_mem (p : Par) (L : ℕ) (s : St) :
    ((p.nxt L s : ℝ) / L) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast (min_le_right _ _ : p.nxt L s ≤ L)

/-- The adaptive method of the scheme, with the estimate cut to `[0, K₁]`. -/
noncomputable def algo_method (p : Par) (L : ℕ) (x : ℝ) (n : ℕ) (K₁ : ℝ) : AdaptiveMethod n where
  ψ k v := ⟨(p.nxt L (algo_sc p L x k v) : ℝ) / L, algo_nxt_mem p L _⟩
  measurable_ψ k := by
    refine Measurable.subtype_mk (Measurable.div_const ?_ _)
    exact (measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp
      ((nxt_meas p L).comp (algo_sc_meas p L x k))
  φ v := min (max (algo_sc p L x n v).2.1 0) K₁
  measurable_φ :=
    ((measurable_fst.comp (measurable_snd.comp (algo_sc_meas p L x n))).max
      measurable_const).min measurable_const

lemma algo_observed (p : Par) (L : ℕ) (x : ℝ) (n : ℕ) (K₁ : ℝ) (w : ℝ≥0 → ℝ) (k : ℕ)
    (hk : k ≤ n) :
    algo_sc p L x k ((algo_method p L x n K₁).observed w k hk) = algo_run p L x w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih := ih (Nat.le_of_succ_le hk)
    simp only [AdaptiveMethod.observed, algo_sc, algo_run, Fin.init_snoc, Fin.snoc_last, ih]
    have e : unitInterval.toNNReal ((algo_method p L x n K₁).ψ ⟨k, hk⟩
        ((algo_method p L x n K₁).observed w k (Nat.le_of_succ_le hk)))
        = (p.nxt L (algo_run p L x w k) : ℝ≥0) / L := by
      ext
      change (p.nxt L (algo_sc p L x k ((algo_method p L x n K₁).observed w k
        (Nat.le_of_succ_le hk))) : ℝ) / L = _
      rw [ih]
      simp
    rw [e]

lemma algo_run_const (p : Par) (L : ℕ) (x : ℝ) (w : ℝ≥0 → ℝ) (k j : ℕ)
    (h : (algo_run p L x w k).1 = L) : algo_run p L x w (k + j) = algo_run p L x w k := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc]
    simp only [algo_run]
    rw [ih, if_pos h]

lemma algo_st (p : Par) (L : ℕ) (hL : 0 < L) (x : ℝ) (w : ℝ≥0 → ℝ) (i : ℕ) (hi : i ≤ L) :
    p.st L x (fun i => w (i / L)) i = algo_run p L x w (p.N L x (fun i => w (i / L)) i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have ih := ih (by omega)
    have h1 := (st_inv (p := p) (x := x) (w := fun i => w (i / L)) hL i (by omega)).1
    simp only [Par.st, Par.N]
    split_ifs with h
    · simp only [algo_run]
      rw [← ih, if_neg (by omega), ← h]
    · exact ih

lemma alg_st_end (p : Par) (L : ℕ) (hL : 0 < L) (x : ℝ) (w : ℕ → ℝ) : (p.st L x w L).1 = L := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  have h := (st_inv (p := p) (x := x) (w := w) hL k (by omega)).2 (by omega)
  have h2 : p.nxt (k + 1) (p.st (k + 1) x w k) ≤ k + 1 := min_le_right _ _
  have h3 : k + 1 = p.nxt (k + 1) (p.st (k + 1) x w k) := by omega
  rw [Par.st, if_pos h3]
  exact h3.symm

theorem algo (p : Par) (x : ℝ) (L : ℕ) (hL : 0 < L) (n : ℕ) (K₁ : ℝ) (hK : 0 ≤ K₁) :
    ∃ A : AdaptiveMethod n, (∀ w : ℝ≥0 → ℝ, 0 ≤ A.estimate w ∧ A.estimate w ≤ K₁) ∧
      ∀ w : ℝ≥0 → ℝ, p.N L x (fun i => w (i / L)) L ≤ n →
        A.estimate w = min (max (p.Z L x (fun i => w (i / L)) L) 0) K₁ := by
  refine ⟨algo_method p L x n K₁, fun w => ⟨le_min (le_max_right _ _) hK, min_le_right _ _⟩,
    fun w hn => ?_⟩
  have h1 := algo_st p L hL x w L le_rfl
  have h2 := alg_st_end p L hL x (fun i => w (i / L))
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hn
  have h3 : algo_run p L x w n = p.st L x (fun i => w (i / L)) L := by
    rw [hj, algo_run_const, h1]
    rw [← h1]; exact h2
  have h4 := algo_observed p L x n K₁ w n le_rfl
  change min (max (algo_sc p L x n ((algo_method p L x n K₁).observed w n le_rfl)).2.1 0) K₁ = _
  rw [h4, h3]
  rfl

end SB
end

section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace SB
universe u

/-! ### ALG, part 2: the number of samples -/

section
variable {p : Par} {x : ℝ} {L : ℕ} {w : ℕ → ℝ} {i : ℕ}

lemma alg_grid (h : p.Ok x) : ∃ L₀ : ℕ, ∀ L ≥ L₀, 0 < L ∧ 1 ≤ L * (p.H * p.a ^ p.θ) := by
  have h1 : 0 < p.H * p.a ^ p.θ := mul_pos h.H0 (Real.rpow_pos_of_pos h.a0 _)
  refine ⟨⌈1 / (p.H * p.a ^ p.θ)⌉₊ + 1, fun L hL => ⟨by omega, ?_⟩⟩
  have h2 : 1 / (p.H * p.a ^ p.θ) ≤ L :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hL)
  rwa [div_le_iff₀ h1] at h2

lemma alg_floor {y : ℝ} (hy : 1 ≤ y) : y / 2 ≤ (max 1 ⌊y⌋₊ : ℕ) := by
  have h1 : 1 ≤ ⌊y⌋₊ := (Nat.one_le_floor_iff y).2 hy
  have h2 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have h3 : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast h1
  rw [max_eq_right h1]
  linarith

lemma alg_window (h : p.Ok x) (hL0 : 0 < L) (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) (z : ℝ) :
    p.H / 2 ≤ (p.r L z : ℝ) * (1 / L * p.g z) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  have h1 : 1 ≤ p.h z * L := by
    have := mul_le_mul_of_nonneg_left (h_ge h z) hLr.le
    linarith [mul_comm (p.h z) (L : ℝ)]
  have h2 : p.h z * L / 2 ≤ p.r L z := alg_floor h1
  have hg : 0 ≤ 1 / (L : ℝ) * p.g z := by have := g_ge_one h z; positivity
  have h3 := mul_le_mul_of_nonneg_right h2 hg
  have h4 : p.h z * L / 2 * (1 / L * p.g z) = p.H / 2 := by
    rw [← h_mul_g h z]; field_simp
  linarith

lemma alg_A_succ (i : ℕ) : p.A L x w (i + 1) = p.A L x w i + 1 / L * p.g (p.Z L x w i) := by
  simp [Par.A, sum_range_succ]

lemma alg_count_aux (h : p.Ok x) (hL0 : 0 < L) (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) (i : ℕ)
    (hi : i < L) :
    (p.N L x w i : ℝ) * (p.H / 2)
      + ((i - (p.st L x w i).1 : ℕ) : ℝ) * (1 / L * p.g (p.Z L x w i)) ≤ p.A L x w i := by
  induction i with
  | zero => simp [Par.N, Par.A]
  | succ i ih =>
    have ih := ih (by omega)
    have h1 := (st_inv (p := p) (x := x) (w := w) hL0 i (by omega)).1
    have e : ((i + 1 - (p.st L x w i).1 : ℕ) : ℝ) = ((i - (p.st L x w i).1 : ℕ) : ℝ) + 1 := by
      rw [Nat.succ_sub h1]; push_cast; ring
    rw [alg_A_succ]
    by_cases hc : i + 1 = p.nxt L (p.st L x w i)
    · have e1 : p.st L x w (i + 1) = p.upd L (p.st L x w i) (w (i + 1)) := by
        rw [Par.st, if_pos hc]
      have e2 : (p.st L x w (i + 1)).1 = i + 1 := by rw [e1]; exact hc.symm
      have e3 : p.N L x w (i + 1) = p.N L x w i + 1 := by rw [Par.N, if_pos hc]
      have e4 : i + 1 - (p.st L x w i).1 = p.r L (p.Z L x w i) := by
        unfold Par.nxt at hc; unfold Par.Z; omega
      have h2 := alg_window h hL0 hL (p.Z L x w i)
      rw [e4] at e
      rw [e2, e3, Nat.sub_self]
      push_cast
      rw [e] at h2
      nlinarith [h2, ih]
    · have e1 : p.st L x w (i + 1) = p.st L x w i := by rw [Par.st, if_neg hc]
      have e3 : p.N L x w (i + 1) = p.N L x w i := by rw [Par.N, if_neg hc, add_zero]
      have e5 : p.Z L x w (i + 1) = p.Z L x w i := by unfold Par.Z; rw [e1]
      rw [e1, e3, e5, e]
      linarith

lemma alg_count (h : p.Ok x) (hL0 : 0 < L) (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) :
    (p.N L x w L : ℝ) ≤ 1 + 2 * p.A L x w L / p.H := by
  obtain ⟨k, hk⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  have h1 := alg_count_aux (w := w) h hL0 hL k (by omega)
  have h2 : (p.N L x w (k + 1) : ℝ) ≤ p.N L x w k + 1 := by
    rw [Par.N]; split_ifs <;> simp
  have h3 := alg_A_succ (p := p) (x := x) (L := L) (w := w) k
  have hg : 0 ≤ 1 / (L : ℝ) * p.g (p.Z L x w k) := by
    have := g_ge_one h (p.Z L x w k); positivity
  have h4 : 0 ≤ ((k - (p.st L x w k).1 : ℕ) : ℝ) * (1 / L * p.g (p.Z L x w k)) := by positivity
  have hH := h.H0
  have h5 : (p.N L x w k : ℝ) * (p.H / 2) ≤ p.A L x w (k + 1) := by linarith
  have h6 : (p.N L x w k : ℝ) ≤ 2 * p.A L x w (k + 1) / p.H := by
    rw [le_div_iff₀ hH]; linarith
  have h7 : (p.N L x w (k + 1) : ℝ) ≤ 1 + 2 * p.A L x w (k + 1) / p.H := by linarith
  rwa [← hk] at h7

lemma alg_A_le (h : p.Ok x) (hL0 : 0 < L) : p.A L x w L ≤ p.a ^ (-p.θ) := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  calc p.A L x w L ≤ ∑ l ∈ range L, 1 / (L : ℝ) * p.a ^ (-p.θ) :=
        sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (g_le h _) (by positivity)
    _ = p.a ^ (-p.θ) := by
        rw [sum_const, card_range, nsmul_eq_mul]; field_simp

lemma alg_count' (h : p.Ok x) (hL0 : 0 < L) (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) :
    (p.N L x w L : ℝ) ≤ 1 + 2 / (p.H * p.a ^ p.θ) := by
  have h1 := alg_count (w := w) h hL0 hL
  have h2 := alg_A_le (w := w) h hL0
  have hH := h.H0
  have h3 : 2 * p.A L x w L / p.H ≤ 2 * p.a ^ (-p.θ) / p.H := by gcongr
  have h4 : 2 * p.a ^ (-p.θ) / p.H = 2 / (p.H * p.a ^ p.θ) := by
    rw [Real.rpow_neg h.a0.le]
    have := Real.rpow_pos_of_pos h.a0 p.θ
    field_simp
  linarith

end

theorem count_bound (p : Par) (x : ℝ) (hp : p.Ok x) : ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ w : ℕ → ℝ,
    (p.N L x w L : ℝ) ≤ 1 + 2 * p.A L x w L / p.H := by
  obtain ⟨L₀, h⟩ := alg_grid hp
  exact ⟨L₀, fun L hL w => alg_count hp (h L hL).1 (h L hL).2⟩

end SB
end

section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace SB
universe u

/-! ### ALG, part 3a: Gaussian integrals, the potential, one fine step -/

section Gauss
variable (v : ℝ≥0)

lemma alg_cosh_eq (μ b y : ℝ) : Real.cosh (μ * (b + y))
    = Real.exp (μ * b) / 2 * Real.exp (μ * y) + Real.exp (-(μ * b)) / 2 * Real.exp (-μ * y) := by
  rw [Real.cosh_eq, div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add,
    ← add_div]
  congr 3 <;> ring

lemma alg_cosh_int (μ b : ℝ) :
    Integrable (fun y => Real.cosh (μ * (b + y))) (gaussianReal 0 v) := by
  simp only [alg_cosh_eq]
  exact ((integrable_exp_mul_gaussianReal μ).const_mul _).add
    ((integrable_exp_mul_gaussianReal (-μ)).const_mul _)

lemma alg_cosh_integral (μ b : ℝ) : ∫ y, Real.cosh (μ * (b + y)) ∂(gaussianReal 0 v)
    = Real.cosh (μ * b) * Real.exp (v * μ ^ 2 / 2) := by
  have h (t : ℝ) : ∫ y, Real.exp (t * y) ∂(gaussianReal 0 v) = Real.exp (v * t ^ 2 / 2) := by
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) t
    simpa [mgf] using this
  simp only [alg_cosh_eq]
  rw [integral_add ((integrable_exp_mul_gaussianReal μ).const_mul _)
    ((integrable_exp_mul_gaussianReal (-μ)).const_mul _), integral_const_mul, integral_const_mul,
    h, h, neg_sq, Real.cosh_eq]
  ring

lemma alg_sq_int (s : ℝ) : Integrable (fun y => (s + y) ^ 2) (gaussianReal 0 v) := by
  have h1 : MemLp (fun y : ℝ => y) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  exact ((memLp_const s).add h1).integrable_sq

lemma alg_sq_integral (s : ℝ) : ∫ y, (s + y) ^ 2 ∂(gaussianReal 0 v) = s ^ 2 + v := by
  have h1 : MemLp (fun y : ℝ => y) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have i1 : Integrable (fun y : ℝ => y) (gaussianReal 0 v) := h1.integrable (by norm_num)
  have i2 : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 v) := h1.integrable_sq
  have e1 : ∫ y, y ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal
  have e2 : ∫ y, y ^ 2 ∂(gaussianReal 0 v) = v := by
    have := variance_eq_sub h1
    rw [variance_fun_id_gaussianReal, e1] at this
    simpa using this.symm
  have e : (fun y : ℝ => (s + y) ^ 2) = fun y => (s ^ 2 + 2 * s * y) + y ^ 2 := by
    funext y; ring
  have i3 : Integrable (fun y : ℝ => s ^ 2 + 2 * s * y) (gaussianReal 0 v) :=
    (integrable_const _).add (i1.const_mul _)
  rw [e, integral_add i3 i2, integral_add (integrable_const _) (i1.const_mul _), integral_const_mul, e1, e2]
  simp

end Gauss

section Pot
variable (p : Par)

/-- The rate of the exponential martingale at the value `z`. -/
noncomputable def alg_mu (z : ℝ) : ℝ := √z / (4 * p.h z)

open Classical in
/-- The potential of the current window, on the triple (value, time, increment). -/
noncomputable def alg_pot (q : ℝ × ℝ × ℝ) : ℝ :=
  if q.1 ≤ p.a then 1
  else Real.cosh (alg_mu p q.1 * q.2.2) * Real.exp (-(alg_mu p q.1 ^ 2 * q.2.1 / 2))

lemma alg_mu_meas : Measurable (alg_mu p) :=
  Real.continuous_sqrt.measurable.div ((h_meas p).const_mul _)

lemma alg_pot_meas : Measurable (alg_pot p) := by
  have h1 : Measurable fun q : ℝ × ℝ × ℝ => alg_mu p q.1 := (alg_mu_meas p).comp measurable_fst
  unfold alg_pot
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const ?_
  exact (Real.continuous_cosh.measurable.comp (h1.mul (measurable_snd.comp measurable_snd))).mul
    (Real.measurable_exp.comp
      (((h1.pow_const 2).mul (measurable_fst.comp measurable_snd)).div_const 2).neg)

lemma alg_pot_nonneg (q : ℝ × ℝ × ℝ) : 0 ≤ alg_pot p q := by
  unfold alg_pot
  split_ifs
  · exact zero_le_one
  · exact mul_nonneg (Real.cosh_pos _).le (Real.exp_pos _).le

lemma alg_pot_zero (z : ℝ) : alg_pot p (z, 0, 0) = 1 := by
  unfold alg_pot
  split_ifs <;> simp

/-- The potential is a martingale in the window. -/
lemma alg_pot_step (L : ℕ) (z t b : ℝ) :
    ∫⁻ y, ENNReal.ofReal (alg_pot p (z, t + 1 / L, b + y)) ∂(gaussianReal 0 (1 / (L : ℝ≥0)))
      = ENNReal.ofReal (alg_pot p (z, t, b)) := by
  unfold alg_pot
  by_cases hz : z ≤ p.a
  · simp [hz]
  · simp only [hz, if_false]
    rw [← ofReal_integral_eq_lintegral_ofReal ((alg_cosh_int _ _ _).mul_const _)
      (Eventually.of_forall fun y => mul_nonneg (Real.cosh_pos _).le (Real.exp_pos _).le),
      integral_mul_const, alg_cosh_integral, mul_assoc, ← Real.exp_add]
    congr 3
    push_cast
    ring

/-- When the increment first gets large, the potential is large. -/
lemma alg_pot_big {p : Par} {x z t b : ℝ} (h : p.Ok x) (hg : ¬ p.Good z b) (ht : t ≤ p.h z) :
    Real.exp (p.M / 32) / 2 ≤ alg_pot p (z, t, b) := by
  unfold Par.Good at hg
  push Not at hg
  obtain ⟨hz, hb⟩ := hg
  have hz0 : 0 < z := h.a0.trans hz
  have hh := h_pos h z
  have hM := M_pos h
  have hs : 0 < √z := Real.sqrt_pos.2 hz0
  have hsq : √z * √z = z := Real.mul_self_sqrt hz0.le
  have hmu : 0 < alg_mu p z := by unfold alg_mu; positivity
  have e1 : alg_mu p z * (√z / 4) = z / (16 * p.h z) := by
    unfold alg_mu
    rw [div_mul_div_comm, hsq]; congr 1; ring
  have e2 : alg_mu p z ^ 2 * p.h z / 2 = z / (32 * p.h z) := by
    unfold alg_mu
    rw [div_pow, sq √z, hsq]; field_simp; norm_num
  have e3 : z / (16 * p.h z) - z / (32 * p.h z) = z / p.h z / 32 := by field_simp; norm_num
  have h1 : p.M ≤ z / p.h z := by
    have := h_le_div h hz.le
    rw [le_div_iff₀ hM] at this
    rw [le_div_iff₀ hh]; linarith
  have h2 : z / (16 * p.h z) ≤ alg_mu p z * |b| := by
    rw [← e1]; exact mul_le_mul_of_nonneg_left hb.le hmu.le
  have h3 : alg_mu p z ^ 2 * t / 2 ≤ z / (32 * p.h z) := by
    rw [← e2]; gcongr
  have h4 : Real.exp (alg_mu p z * |b|) / 2 ≤ Real.cosh (alg_mu p z * b) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_pos hmu, Real.cosh_eq]
    have := Real.exp_pos (-(alg_mu p z * |b|))
    linarith
  rw [alg_pot, if_neg (not_le.2 hz)]
  calc Real.exp (p.M / 32) / 2
      ≤ Real.exp (alg_mu p z * |b| + -(alg_mu p z ^ 2 * t / 2)) / 2 := by
        gcongr; linarith
    _ = Real.exp (alg_mu p z * |b|) / 2 * Real.exp (-(alg_mu p z ^ 2 * t / 2)) := by
        rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le

/-- The value is at least `-1` in the window. -/
lemma alg_Y_ge {p : Par} {x z t : ℝ} (h : p.Ok x) (hz : 0 ≤ z) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (b : ℝ) : 0 ≤ p.Y z t b + 1 := by
  have h1 : 0 ≤ p.δ * t := mul_nonneg h.δ0.le t0
  unfold Par.Y
  split_ifs
  · linarith
  · nlinarith [sq_nonneg (√z + b)]

/-- The value minus `δ t` is a martingale in the window. -/
lemma alg_Y_step {p : Par} {x z t : ℝ} (h : p.Ok x) (L : ℕ) (hz : 0 ≤ z) (t0 : 0 ≤ t)
    (t1 : t + 1 / L ≤ 1) (b : ℝ) :
    ∫⁻ y, ENNReal.ofReal (p.Y z (t + 1 / L) (b + y) + 1) ∂(gaussianReal 0 (1 / (L : ℝ≥0)))
      = ENNReal.ofReal (p.Y z t b + 1 + p.δ / L) := by
  have hn : ∀ y, 0 ≤ p.Y z (t + 1 / L) (b + y) + 1 := fun y =>
    alg_Y_ge h hz (by positivity) t1 _
  by_cases hs : z ≤ p.a
  · have e : ∀ s c, p.Y z s c = z + p.δ * s := fun s c => by unfold Par.Y; rw [if_pos hs]
    simp only [e, lintegral_const, measure_univ, mul_one]
    congr 1; ring
  · have e : ∀ s c, p.Y z s c = (√z + c) ^ 2 + (p.δ - 1) * s := fun s c => by
      unfold Par.Y; rw [if_neg hs]
    have e' : ∀ y, p.Y z (t + 1 / L) (b + y) + 1
        = ((√z + b) + y) ^ 2 + ((p.δ - 1) * (t + 1 / L) + 1) := fun y => by rw [e]; ring
    simp only [e'] at hn ⊢
    have hi : Integrable (fun y => ((√z + b) + y) ^ 2 + ((p.δ - 1) * (t + 1 / L) + 1))
        (gaussianReal 0 (1 / (L : ℝ≥0))) := (alg_sq_int _ _).add (integrable_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn), integral_add (alg_sq_int _ _) (integrable_const _),
      alg_sq_integral, e]
    congr 1
    simp
    ring

end Pot

section Path
variable {p : Par} {x : ℝ} {L : ℕ} {w : ℕ → ℝ} {i : ℕ}

lemma alg_reset (hL : 0 < L) (hi : i < L) (hc : i + 1 = p.nxt L (p.st L x w i)) :
    p.tm L x w (i + 1) = 0 ∧ p.inc L x w (i + 1) = 0 ∧
      p.Z L x w (i + 1) = max (p.Yn L x w i) 0 := by
  have s1 := (st_inv (p := p) (x := x) (w := w) hL i hi.le).1
  have e0 : ((p.nxt L (p.st L x w i) - (p.st L x w i).1 : ℕ) : ℝ) / L
      = p.tm L x w i + 1 / L := by
    rw [← hc, Par.tm, Nat.succ_sub s1, Nat.cast_succ, add_div]
  refine ⟨by simp [Par.tm, Par.st, Par.upd, ← hc],
    by simp [Par.inc, Par.st, if_pos hc, Par.upd], ?_⟩
  simp only [Par.Z, Par.st, if_pos hc, Par.upd]
  rw [e0]
  simp only [Par.Yn, Par.Z, Par.inc]
  congr 2; ring

lemma alg_stay (hL : 0 < L) (hi : i < L) (hc : ¬ i + 1 = p.nxt L (p.st L x w i)) :
    p.tm L x w (i + 1) = p.tm L x w i + 1 / L ∧
      p.inc L x w (i + 1) = p.inc L x w i + (w (i + 1) - w i) ∧
      p.Z L x w (i + 1) = p.Z L x w i := by
  have s1 := (st_inv (p := p) (x := x) (w := w) hL i hi.le).1
  refine ⟨?_, ?_, by simp only [Par.Z, Par.st, if_neg hc]⟩
  · simp only [Par.tm, Par.st, if_neg hc]
    rw [Nat.succ_sub s1, Nat.cast_succ, add_div]
  · simp only [Par.inc, Par.st, if_neg hc]; ring

/-- The triple (value, time, increment) at the fine time `i`. -/
noncomputable def alg_q (p : Par) (L : ℕ) (x : ℝ) (w : ℕ → ℝ) (i : ℕ) : ℝ × ℝ × ℝ :=
  (p.Z L x w i, p.tm L x w i, p.inc L x w i)

/-- The potential after one fine step, before a possible reset. -/
noncomputable def alg_pn (p : Par) (L : ℕ) (x : ℝ) (w : ℕ → ℝ) (i : ℕ) : ℝ :=
  alg_pot p (p.Z L x w i, p.tm L x w i + 1 / L, p.inc L x w i + (w (i + 1) - w i))

lemma alg_pot_next (hL : 0 < L) (hi : i < L) :
    alg_pot p (alg_q p L x w (i + 1)) + p.N L x w i ≤ alg_pn p L x w i + p.N L x w (i + 1) := by
  unfold alg_q alg_pn
  by_cases hc : i + 1 = p.nxt L (p.st L x w i)
  · obtain ⟨h1, h2, -⟩ := alg_reset hL hi hc
    have h3 := alg_pot_nonneg p
      (p.Z L x w i, p.tm L x w i + 1 / L, p.inc L x w i + (w (i + 1) - w i))
    rw [h1, h2, alg_pot_zero, Par.N, if_pos hc]
    push_cast
    linarith
  · obtain ⟨h1, h2, h3⟩ := alg_stay hL hi hc
    rw [h1, h2, h3, Par.N, if_neg hc, add_zero]

/-- When the value first exceeds the cap, the uncut value does. -/
lemma alg_exceed (h : p.Ok x) (hL : 0 < L) (w0 : w 0 = 0) (hi : i < L)
    (ha : p.Alive L x w i) (hK : ¬ p.Z L x w (i + 1) ≤ p.K) : p.K ≤ p.Yn L x w i := by
  have hz := (alive_state h w0 ha).2.1
  have hK0 : 0 < p.K := h.x0.trans_le h.xK
  push Not at hK
  by_cases hc : i + 1 = p.nxt L (p.st L x w i)
  · rw [(alg_reset hL hi hc).2.2, lt_max_iff] at hK
    rcases hK with hK | hK
    · exact hK.le
    · linarith
  · rw [(alg_stay hL hi hc).2.2] at hK
    linarith

end Path

end SB
end

section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace SB
universe u

/-! ### ALG, part 3b: the event dead -/

section Dead
variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : ℕ → MeasurableSpace Ω}
  {L : ℕ} {ξ : ℕ → Ω → ℝ} {p : Par} {x : ℝ}

/-- Killed by a large increment at the step from `i` to `i + 1`. -/
def alg_D (p : Par) (L : ℕ) (x : ℝ) (ξ : ℕ → Ω → ℝ) (i : ℕ) : Set Ω :=
  {ω | p.Alive L x (pth ξ ω) i ∧ ¬ p.Good (p.Z L x (pth ξ ω) i)
    (p.inc L x (pth ξ ω) i + (pth ξ ω (i + 1) - pth ξ ω i))}

/-- Killed by a large value at the step from `i` to `i + 1`. -/
def alg_K (p : Par) (L : ℕ) (x : ℝ) (ξ : ℕ → Ω → ℝ) (i : ℕ) : Set Ω :=
  {ω | p.Alive L x (pth ξ ω) i ∧ p.Good (p.Z L x (pth ξ ω) i)
    (p.inc L x (pth ξ ω) i + (pth ξ ω (i + 1) - pth ξ ω i)) ∧ ¬ p.Z L x (pth ξ ω) (i + 1) ≤ p.K}

lemma alg_alive_m (hN : Noise P 𝓖 L ξ) (i : ℕ) :
    MeasurableSet {ω | p.Alive L x (pth ξ ω) i} := hN.le i _ (alive_meas hN p x i)

lemma alg_good_m (hN : Noise P 𝓖 L ξ) (i : ℕ) :
    MeasurableSet {ω | p.Good (p.Z L x (pth ξ ω) i)
      (p.inc L x (pth ξ ω) i + (pth ξ ω (i + 1) - pth ξ ω i))} := by
  have h1 : Measurable fun ω => (p.Z L x (pth ξ ω) i,
      p.inc L x (pth ξ ω) i + (pth ξ ω (i + 1) - pth ξ ω i)) :=
    ((Z_meas hN p x i).mono (hN.le i) le_rfl).prodMk
      (((inc_meas hN p x i).mono (hN.le i) le_rfl).add
        (((pth_meas hN (i + 1)).mono (hN.le _) le_rfl).sub
          ((pth_meas hN i).mono (hN.le i) le_rfl)))
  exact h1 (good_meas p)

lemma alg_D_m (hN : Noise P 𝓖 L ξ) (i : ℕ) : MeasurableSet (alg_D p L x ξ i) :=
  (alg_alive_m hN i).inter (alg_good_m hN i).compl

lemma alg_K_m (hN : Noise P 𝓖 L ξ) (i : ℕ) : MeasurableSet (alg_K p L x ξ i) :=
  (alg_alive_m hN i).inter ((alg_good_m hN i).inter
    (((Z_meas hN p x (i + 1)).mono (hN.le _) le_rfl) measurableSet_Iic).compl)

lemma alg_dead_sub (n : ℕ) : {ω | ¬ p.Alive L x (pth ξ ω) n}
    ⊆ (⋃ i ∈ range n, alg_D p L x ξ i) ∪ ⋃ i ∈ range n, alg_K p L x ξ i := by
  induction n with
  | zero => intro ω h; exact absurd trivial h
  | succ n ih =>
    intro ω h
    by_cases ha : p.Alive L x (pth ξ ω) n
    · by_cases hg : p.Good (p.Z L x (pth ξ ω) n)
          (p.inc L x (pth ξ ω) n + (pth ξ ω (n + 1) - pth ξ ω n))
      · refine Or.inr (Set.mem_biUnion (self_mem_range_succ n) ⟨ha, hg, fun hK => h ⟨ha, hg, hK⟩⟩)
      · exact Or.inl (Set.mem_biUnion (self_mem_range_succ n) ⟨ha, hg⟩)
    · have hs : (range n : Set ℕ) ⊆ range (n + 1) := by
        exact_mod_cast range_subset_range.2 (Nat.le_succ n)
      exact Set.union_subset_union (Set.biUnion_subset_biUnion_left hs)
        (Set.biUnion_subset_biUnion_left hs) (ih ha)

/-- Freezing on an event of the past. -/
lemma alg_freeze (hN : Noise P 𝓖 L ξ) (i : ℕ) (S : Set Ω) (hS : MeasurableSet[𝓖 i] S)
    (G : (ℝ × ℝ × ℝ) × ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ ω, S.indicator (fun ω => G (alg_q p L x (pth ξ ω) i, ξ i ω)) ω ∂P
      = ∫⁻ ω, S.indicator (fun ω => ∫⁻ y, G (alg_q p L x (pth ξ ω) i, y)
          ∂(gaussianReal 0 (1 / (L : ℝ≥0)))) ω ∂P := by
  have hq : Measurable[𝓖 i] fun ω => alg_q p L x (pth ξ ω) i :=
    (Z_meas hN p x i).prodMk ((tm_meas hN p x i).prodMk (inc_meas hN p x i))
  have hU : Measurable[𝓖 i] fun ω =>
      (S.indicator (fun _ => (1 : ℝ≥0∞)) ω, alg_q p L x (pth ξ ω) i) :=
    (measurable_const.indicator hS).prodMk hq
  have hF : Measurable fun r : (ℝ≥0∞ × ℝ × ℝ × ℝ) × ℝ => r.1.1 * G (r.1.2, r.2) :=
    (measurable_fst.comp measurable_fst).mul
      (hG.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h := freeze_lintegral hN i _ hU _ hF
  have e1 : ∀ ω, S.indicator (fun ω => G (alg_q p L x (pth ξ ω) i, ξ i ω)) ω
      = S.indicator (fun _ => (1 : ℝ≥0∞)) ω * G (alg_q p L x (pth ξ ω) i, ξ i ω) := fun ω => by
    by_cases hω : ω ∈ S <;> simp [hω]
  have e2 : ∀ ω, S.indicator (fun ω => ∫⁻ y, G (alg_q p L x (pth ξ ω) i, y)
        ∂(gaussianReal 0 (1 / (L : ℝ≥0)))) ω
      = ∫⁻ y, S.indicator (fun _ => (1 : ℝ≥0∞)) ω * G (alg_q p L x (pth ξ ω) i, y)
        ∂(gaussianReal 0 (1 / (L : ℝ≥0))) := fun ω => by
    by_cases hω : ω ∈ S <;> simp [hω]
  rw [lintegral_congr e1, lintegral_congr e2]
  exact h

lemma alg_incr (i : ℕ) (ω : Ω) : pth ξ ω (i + 1) - pth ξ ω i = ξ i ω := by
  rw [pth_succ]; ring

/-! #### Large increments -/

/-- The potential on the event alive. -/
noncomputable def alg_V (p : Par) (L : ℕ) (x : ℝ) (ξ : ℕ → Ω → ℝ) (i : ℕ) : Ω → ℝ≥0∞ :=
  {ω | p.Alive L x (pth ξ ω) i}.indicator
    fun ω => ENNReal.ofReal (alg_pot p (alg_q p L x (pth ξ ω) i))

lemma alg_q_m (hN : Noise P 𝓖 L ξ) (i : ℕ) : Measurable fun ω => alg_q p L x (pth ξ ω) i :=
  ((Z_meas hN p x i).prodMk ((tm_meas hN p x i).prodMk (inc_meas hN p x i))).mono (hN.le i) le_rfl

lemma alg_V_m (hN : Noise P 𝓖 L ξ) (i : ℕ) : Measurable (alg_V p L x ξ i) :=
  (((alg_pot_meas p).comp (alg_q_m hN i)).ennreal_ofReal).indicator (alg_alive_m hN i)

lemma alg_N_m (hN : Noise P 𝓖 L ξ) (i : ℕ) : Measurable fun ω => p.N L x (pth ξ ω) i := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have h1 : Measurable fun ω => p.st L x (pth ξ ω) i := (st_meas hN p x i).mono (hN.le i) le_rfl
    have h2 : MeasurableSet {ω | i + 1 = p.nxt L (p.st L x (pth ξ ω) i)} := by
      have := ((nxt_meas p L).comp h1) (measurableSet_singleton (i + 1))
      convert this using 1; ext ω; simp [eq_comm]
    simp only [Par.N]
    exact ih.add (Measurable.ite h2 measurable_const measurable_const)

lemma alg_V_step (h : p.Ok x) (hN : Noise P 𝓖 L ξ) (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) (i : ℕ)
    (hi : i < L) :
    ∫⁻ ω, alg_V p L x ξ (i + 1) ω ∂P + P (alg_D p L x ξ i) * ENNReal.ofReal (Real.exp (p.M / 32) / 2)
        + ∫⁻ ω, (p.N L x (pth ξ ω) i : ℝ≥0∞) ∂P
      ≤ ∫⁻ ω, alg_V p L x ξ i ω ∂P + ∫⁻ ω, (p.N L x (pth ξ ω) (i + 1) : ℝ≥0∞) ∂P := by
  have hL0 : 0 < L := by omega
  set E := ENNReal.ofReal (Real.exp (p.M / 32) / 2)
  set S : Set Ω := {ω | p.Alive L x (pth ξ ω) i}
  let G : (ℝ × ℝ × ℝ) × ℝ → ℝ≥0∞ := fun r =>
    ENNReal.ofReal (alg_pot p (r.1.1, r.1.2.1 + 1 / L, r.1.2.2 + r.2))
  have hG : Measurable G := by
    refine ((alg_pot_meas p).comp ?_).ennreal_ofReal
    fun_prop
  have hfr : ∫⁻ ω, S.indicator (fun ω => G (alg_q p L x (pth ξ ω) i, ξ i ω)) ω ∂P
      = ∫⁻ ω, alg_V p L x ξ i ω ∂P := by
    rw [alg_freeze hN i S (alive_meas hN p x i) G hG]
    refine lintegral_congr fun ω => ?_
    unfold alg_V
    refine congrFun (congrArg _ (funext fun ω => ?_)) ω
    exact alg_pot_step p L _ _ _
  have hNm (j : ℕ) : Measurable fun ω => (p.N L x (pth ξ ω) j : ℝ≥0∞) :=
    (measurable_from_top (f := fun n : ℕ => (n : ℝ≥0∞))).comp (alg_N_m hN j)
  have hD : ∫⁻ ω, (alg_D p L x ξ i).indicator (fun _ => E) ω ∂P = P (alg_D p L x ξ i) * E := by
    rw [lintegral_indicator_const (alg_D_m hN i), mul_comm]
  rw [← hfr, ← hD, ← lintegral_add_left (alg_V_m hN _), ← lintegral_add_right _ (hNm i),
    ← lintegral_add_right _ (hNm (i + 1))]
  refine lintegral_mono fun ω => ?_
  have hp := alg_pot_next (p := p) (x := x) (w := pth ξ ω) hL0 hi
  have hpn := alg_pot_nonneg p (alg_q p L x (pth ξ ω) (i + 1))
  have hNN : (p.N L x (pth ξ ω) i : ℝ≥0∞) ≤ p.N L x (pth ξ ω) (i + 1) := by
    exact_mod_cast (by rw [Par.N]; exact Nat.le_add_right _ _ :
      p.N L x (pth ξ ω) i ≤ p.N L x (pth ξ ω) (i + 1))
  have eG : G (alg_q p L x (pth ξ ω) i, ξ i ω) = ENNReal.ofReal (alg_pn p L x (pth ξ ω) i) := by
    simp only [G, alg_q, alg_pn, alg_incr]
  have hpn' : 0 ≤ alg_pn p L x (pth ξ ω) i := alg_pot_nonneg _ _
  have eN : ∀ n : ℕ, (n : ℝ≥0∞) = ENNReal.ofReal n := fun n => (ENNReal.ofReal_natCast n).symm
  by_cases ha : p.Alive L x (pth ξ ω) i
  · have hS : ω ∈ S := ha
    rw [Set.indicator_of_mem hS, eG]
    by_cases hg : p.Good (p.Z L x (pth ξ ω) i)
        (p.inc L x (pth ξ ω) i + (pth ξ ω (i + 1) - pth ξ ω i))
    · have hD' : ω ∉ alg_D p L x ξ i := fun h' => h'.2 hg
      rw [Set.indicator_of_notMem hD', add_zero]
      calc alg_V p L x ξ (i + 1) ω + (p.N L x (pth ξ ω) i : ℝ≥0∞)
          ≤ ENNReal.ofReal (alg_pot p (alg_q p L x (pth ξ ω) (i + 1)))
              + (p.N L x (pth ξ ω) i : ℝ≥0∞) := by
            gcongr
            exact Set.indicator_le_self _ _ ω
        _ ≤ _ := by
            rw [eN, eN, ← ENNReal.ofReal_add hpn (Nat.cast_nonneg _),
              ← ENNReal.ofReal_add hpn' (Nat.cast_nonneg _)]
            exact ENNReal.ofReal_le_ofReal hp
    · have hD' : ω ∈ alg_D p L x ξ i := ⟨ha, hg⟩
      have hA : ω ∉ {ω | p.Alive L x (pth ξ ω) (i + 1)} := fun h' => hg h'.2.1
      rw [Set.indicator_of_mem hD', alg_V, Set.indicator_of_notMem hA, zero_add]
      refine add_le_add (ENNReal.ofReal_le_ofReal ?_) hNN
      exact alg_pot_big h hg (tm_le h hL hi).2
  · have hS : ω ∉ S := ha
    have hD' : ω ∉ alg_D p L x ξ i := fun h' => ha h'.1
    have hA : ω ∉ {ω | p.Alive L x (pth ξ ω) (i + 1)} := fun h' => ha h'.1
    rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hD', alg_V,
      Set.indicator_of_notMem hA, zero_add, zero_add]
    simpa using hNN

lemma alg_V_sum (h : p.Ok x) (hN : Noise P 𝓖 L ξ) (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) (i : ℕ)
    (hi : i ≤ L) :
    ∫⁻ ω, alg_V p L x ξ i ω ∂P
        + (∑ j ∈ range i, P (alg_D p L x ξ j)) * ENNReal.ofReal (Real.exp (p.M / 32) / 2)
      ≤ 1 + ∫⁻ ω, (p.N L x (pth ξ ω) i : ℝ≥0∞) ∂P := by
  have := hN.prob
  have hfin (j : ℕ) : ∫⁻ ω, (p.N L x (pth ξ ω) j : ℝ≥0∞) ∂P ≠ ∞ := by
    have hb : ∀ ω, p.N L x (pth ξ ω) j ≤ j := fun ω => by
      induction j with
      | zero => exact le_rfl
      | succ j ih => rw [Par.N]; split_ifs <;> omega
    refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top j) ?_
    calc ∫⁻ ω, (p.N L x (pth ξ ω) j : ℝ≥0∞) ∂P ≤ ∫⁻ _, (j : ℝ≥0∞) ∂P :=
          lintegral_mono fun ω => Nat.cast_le.2 (hb ω)
      _ = j := by simp
  induction i with
  | zero =>
    have e : ∀ ω, alg_V p L x ξ 0 ω ≤ 1 := fun ω => by
      refine (Set.indicator_le_self _ _ ω).trans ?_
      have : alg_q p L x (pth ξ ω) 0 = (x, 0, 0) := by
        simp [alg_q, Par.Z, Par.tm, Par.inc, Par.st, pth_zero]
      rw [this, alg_pot_zero, ENNReal.ofReal_one]
    have h1 : ∫⁻ ω, alg_V p L x ξ 0 ω ∂P ≤ 1 := by
      calc _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂P := lintegral_mono e
        _ = 1 := by simp
    simpa [Par.N] using h1
  | succ i ih =>
    have ih := ih (by omega)
    have hs := alg_V_step h hN hL i (by omega)
    rw [sum_range_succ, add_mul]
    refine (ENNReal.add_le_add_iff_right (hfin i)).1 ?_
    calc _ = (∫⁻ ω, alg_V p L x ξ (i + 1) ω ∂P
            + P (alg_D p L x ξ i) * ENNReal.ofReal (Real.exp (p.M / 32) / 2)
            + ∫⁻ ω, (p.N L x (pth ξ ω) i : ℝ≥0∞) ∂P)
          + (∑ j ∈ range i, P (alg_D p L x ξ j)) * ENNReal.ofReal (Real.exp (p.M / 32) / 2) := by
          ring
      _ ≤ (∫⁻ ω, alg_V p L x ξ i ω ∂P + ∫⁻ ω, (p.N L x (pth ξ ω) (i + 1) : ℝ≥0∞) ∂P)
          + (∑ j ∈ range i, P (alg_D p L x ξ j)) * ENNReal.ofReal (Real.exp (p.M / 32) / 2) := by
          gcongr
      _ = (∫⁻ ω, alg_V p L x ξ i ω ∂P
          + (∑ j ∈ range i, P (alg_D p L x ξ j)) * ENNReal.ofReal (Real.exp (p.M / 32) / 2))
          + ∫⁻ ω, (p.N L x (pth ξ ω) (i + 1) : ℝ≥0∞) ∂P := by ring
      _ ≤ (1 + ∫⁻ ω, (p.N L x (pth ξ ω) i : ℝ≥0∞) ∂P)
          + ∫⁻ ω, (p.N L x (pth ξ ω) (i + 1) : ℝ≥0∞) ∂P := by gcongr
      _ = _ := by ring

lemma alg_D_bound (h : p.Ok x) (hN : Noise P 𝓖 L ξ) (hL0 : 0 < L)
    (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) :
    ∑ j ∈ range L, P.real (alg_D p L x ξ j)
      ≤ 4 * (1 + 1 / (p.H * p.a ^ p.θ)) * Real.exp (-(p.M / 32)) := by
  have := hN.prob
  have hq : 0 < p.H * p.a ^ p.θ := mul_pos h.H0 (Real.rpow_pos_of_pos h.a0 _)
  have h1 := alg_V_sum h hN hL L le_rfl
  have h2 : ∫⁻ ω, (p.N L x (pth ξ ω) L : ℝ≥0∞) ∂P
      ≤ ENNReal.ofReal (1 + 2 / (p.H * p.a ^ p.θ)) := by
    calc ∫⁻ ω, (p.N L x (pth ξ ω) L : ℝ≥0∞) ∂P
        ≤ ∫⁻ _, ENNReal.ofReal (1 + 2 / (p.H * p.a ^ p.θ)) ∂P := by
          refine lintegral_mono fun ω => ?_
          change ((p.N L x (pth ξ ω) L : ℕ) : ℝ≥0∞) ≤ _
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (alg_count' h hL0 hL)
      _ = _ := by simp
  have h3 : (∑ j ∈ range L, P (alg_D p L x ξ j)) * ENNReal.ofReal (Real.exp (p.M / 32) / 2)
      ≤ ENNReal.ofReal (1 + (1 + 2 / (p.H * p.a ^ p.θ))) := by
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
    exact le_add_self.trans (h1.trans (by gcongr))
  have h4 : ∑ j ∈ range L, P (alg_D p L x ξ j)
      = ENNReal.ofReal (∑ j ∈ range L, P.real (alg_D p L x ξ j)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
    exact sum_congr rfl fun _ _ => (ofReal_measureReal (measure_ne_top _ _)).symm
  have hpos : 0 ≤ ∑ j ∈ range L, P.real (alg_D p L x ξ j) := sum_nonneg fun _ _ => measureReal_nonneg
  rw [h4, ← ENNReal.ofReal_mul hpos, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have hE := Real.exp_pos (p.M / 32)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hE]
  have e : 4 * (1 + 1 / (p.H * p.a ^ p.θ)) = 2 * (1 + (1 + 2 / (p.H * p.a ^ p.θ))) := by ring
  rw [e]
  linarith

/-! #### Large values -/

/-- The value plus `1` on the event alive. -/
noncomputable def alg_W (p : Par) (L : ℕ) (x : ℝ) (ξ : ℕ → Ω → ℝ) (i : ℕ) : Ω → ℝ≥0∞ :=
  {ω | p.Alive L x (pth ξ ω) i}.indicator fun ω => ENNReal.ofReal (p.Yp L x (pth ξ ω) i + 1)

lemma alg_W_m (hN : Noise P 𝓖 L ξ) (i : ℕ) : Measurable (alg_W p L x ξ i) :=
  ((((Yp_meas hN p x i).mono (hN.le i) le_rfl).add_const 1).ennreal_ofReal).indicator
    (alg_alive_m hN i)

lemma alg_W_step (h : p.Ok x) (hN : Noise P 𝓖 L ξ) (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) (i : ℕ)
    (hi : i < L) :
    ∫⁻ ω, alg_W p L x ξ (i + 1) ω ∂P + P (alg_K p L x ξ i) * ENNReal.ofReal p.K
      ≤ ∫⁻ ω, alg_W p L x ξ i ω ∂P + ENNReal.ofReal (p.δ / L) := by
  have := hN.prob
  have hL0 : 0 < L := by omega
  have hLr : (0 : ℝ) < 1 / L := by have : (0 : ℝ) < L := by exact_mod_cast hL0
                                   positivity
  set S : Set Ω := {ω | p.Alive L x (pth ξ ω) i}
  let G : (ℝ × ℝ × ℝ) × ℝ → ℝ≥0∞ := fun r =>
    ENNReal.ofReal (p.Y r.1.1 (r.1.2.1 + 1 / L) (r.1.2.2 + r.2) + 1)
  have hG : Measurable G := by
    refine (Measurable.add_const ((Y_meas p).comp
      (f := fun r : (ℝ × ℝ × ℝ) × ℝ => (r.1.1, r.1.2.1 + 1 / (L : ℝ), r.1.2.2 + r.2)) ?_)
      1).ennreal_ofReal
    fun_prop
  have hfr : ∫⁻ ω, S.indicator (fun ω => G (alg_q p L x (pth ξ ω) i, ξ i ω)) ω ∂P
      ≤ ∫⁻ ω, alg_W p L x ξ i ω ∂P + ENNReal.ofReal (p.δ / L) := by
    rw [alg_freeze hN i S (alive_meas hN p x i) G hG]
    calc _ ≤ ∫⁻ ω, (alg_W p L x ξ i ω + ENNReal.ofReal (p.δ / L)) ∂P := by
          refine lintegral_mono fun ω => ?_
          unfold alg_W
          by_cases ha : ω ∈ S
          · have hs := alive_state h (pth_zero ω) ha
            have ht := tm_le (w := pth ξ ω) h hL hi
            have h1 := alg_Y_step h L hs.1 ht.1 (ht.2.trans (h_le_one h _))
              (p.inc L x (pth ξ ω) i)
            rw [Set.indicator_of_mem ha, Set.indicator_of_mem (s := {ω | p.Alive L x (pth ξ ω) i}) ha]
            refine (h1.le.trans ?_)
            exact ENNReal.ofReal_add_le
          · rw [Set.indicator_of_notMem ha]; exact zero_le
      _ = _ := by
          rw [lintegral_add_left (alg_W_m hN i)]; simp
  refine le_trans ?_ hfr
  have hK : ∫⁻ ω, (alg_K p L x ξ i).indicator (fun _ => ENNReal.ofReal p.K) ω ∂P
      = P (alg_K p L x ξ i) * ENNReal.ofReal p.K := by
    rw [lintegral_indicator_const (alg_K_m hN i), mul_comm]
  rw [← hK, ← lintegral_add_left (alg_W_m hN _)]
  refine lintegral_mono fun ω => ?_
  have eG : G (alg_q p L x (pth ξ ω) i, ξ i ω) = ENNReal.ofReal (p.Yn L x (pth ξ ω) i + 1) := by
    simp only [G, alg_q, Par.Yn, alg_incr]
  by_cases ha : p.Alive L x (pth ξ ω) i
  · have hS : ω ∈ S := ha
    rw [Set.indicator_of_mem hS, eG]
    by_cases ha' : p.Alive L x (pth ξ ω) (i + 1)
    · have hK' : ω ∉ alg_K p L x ξ i := fun h' => h'.2.2 ha'.2.2
      have hA : ω ∈ {ω | p.Alive L x (pth ξ ω) (i + 1)} := ha'
      rw [Set.indicator_of_notMem hK', add_zero, alg_W, Set.indicator_of_mem hA,
        (alive_succ h hL (pth_zero ω) hi ha').1]
    · have hA : ω ∉ {ω | p.Alive L x (pth ξ ω) (i + 1)} := ha'
      rw [alg_W, Set.indicator_of_notMem hA, zero_add]
      by_cases hK' : ω ∈ alg_K p L x ξ i
      · rw [Set.indicator_of_mem hK']
        refine ENNReal.ofReal_le_ofReal ?_
        have := alg_exceed h hL0 (pth_zero ω) hi ha hK'.2.2
        linarith
      · rw [Set.indicator_of_notMem hK']; exact zero_le
  · have hS : ω ∉ S := ha
    have hK' : ω ∉ alg_K p L x ξ i := fun h' => ha h'.1
    have hA : ω ∉ {ω | p.Alive L x (pth ξ ω) (i + 1)} := fun h' => ha h'.1
    rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hK', alg_W,
      Set.indicator_of_notMem hA, zero_add]

lemma alg_W_sum (h : p.Ok x) (hN : Noise P 𝓖 L ξ) (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) (i : ℕ)
    (hi : i ≤ L) :
    ∫⁻ ω, alg_W p L x ξ i ω ∂P + (∑ j ∈ range i, P (alg_K p L x ξ j)) * ENNReal.ofReal p.K
      ≤ ENNReal.ofReal (x + 1 + i * (p.δ / L)) := by
  have := hN.prob
  have hd : 0 ≤ p.δ / L := div_nonneg h.δ0.le (Nat.cast_nonneg _)
  have hx := h.x0
  induction i with
  | zero =>
    have e : ∀ ω, alg_W p L x ξ 0 ω ≤ ENNReal.ofReal (x + 1) := fun ω => by
      refine (Set.indicator_le_self _ _ ω).trans ?_
      rw [Yp_zero h (pth_zero ω)]
    have h1 : ∫⁻ ω, alg_W p L x ξ 0 ω ∂P ≤ ENNReal.ofReal (x + 1) := by
      calc _ ≤ ∫⁻ _, ENNReal.ofReal (x + 1) ∂P := lintegral_mono e
        _ = _ := by simp
    simpa using h1
  | succ i ih =>
    have ih := ih (by omega)
    have hs := alg_W_step h hN hL i (by omega)
    have e : x + 1 + ((i + 1 : ℕ) : ℝ) * (p.δ / L) = (x + 1 + i * (p.δ / L)) + p.δ / L := by
      push_cast; ring
    rw [sum_range_succ, add_mul, e, ENNReal.ofReal_add (by positivity) hd]
    calc _ = (∫⁻ ω, alg_W p L x ξ (i + 1) ω ∂P + P (alg_K p L x ξ i) * ENNReal.ofReal p.K)
          + (∑ j ∈ range i, P (alg_K p L x ξ j)) * ENNReal.ofReal p.K := by ring
      _ ≤ (∫⁻ ω, alg_W p L x ξ i ω ∂P + ENNReal.ofReal (p.δ / L))
          + (∑ j ∈ range i, P (alg_K p L x ξ j)) * ENNReal.ofReal p.K := by gcongr
      _ = (∫⁻ ω, alg_W p L x ξ i ω ∂P
          + (∑ j ∈ range i, P (alg_K p L x ξ j)) * ENNReal.ofReal p.K)
          + ENNReal.ofReal (p.δ / L) := by ring
      _ ≤ _ := by gcongr

lemma alg_K_bound (h : p.Ok x) (hN : Noise P 𝓖 L ξ) (hL0 : 0 < L)
    (hL : 1 ≤ L * (p.H * p.a ^ p.θ)) :
    ∑ j ∈ range L, P.real (alg_K p L x ξ j) ≤ (x + 3) / p.K := by
  have := hN.prob
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  have hK0 : 0 < p.K := h.x0.trans_le h.xK
  have hx := h.x0
  have h1 := le_add_self.trans (alg_W_sum h hN hL L le_rfl)
  have h4 : ∑ j ∈ range L, P (alg_K p L x ξ j)
      = ENNReal.ofReal (∑ j ∈ range L, P.real (alg_K p L x ξ j)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
    exact sum_congr rfl fun _ _ => (ofReal_measureReal (measure_ne_top _ _)).symm
  have hpos : 0 ≤ ∑ j ∈ range L, P.real (alg_K p L x ξ j) := sum_nonneg fun _ _ => measureReal_nonneg
  have e : (L : ℝ) * (p.δ / L) = p.δ := by field_simp
  have hδ := h.δ0
  rw [h4, ← ENNReal.ofReal_mul hpos, e, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  rw [le_div_iff₀ hK0]
  linarith [h.δ2]

end Dead

theorem dead_bound (p : Par) (x : ℝ) (hp : p.Ok x) : ∃ L₀ : ℕ, ∀ L ≥ L₀,
      ∀ {Ω : Type u} {m : MeasurableSpace Ω} (P : Measure Ω) (𝓖 : ℕ → MeasurableSpace Ω)
        (ξ : ℕ → Ω → ℝ), Noise P 𝓖 L ξ →
        P.real {ω | ¬ p.Alive L x (pth ξ ω) L}
          ≤ 4 * (1 + 1 / (p.H * p.a ^ p.θ)) * Real.exp (-(p.M / 32)) + (x + 3) / p.K := by
  obtain ⟨L₀, hL₀⟩ := alg_grid hp
  refine ⟨L₀, fun L hL Ω _ P 𝓖 ξ hN => ?_⟩
  obtain ⟨hL0, hL1⟩ := hL₀ L hL
  have := hN.prob
  calc P.real {ω | ¬ p.Alive L x (pth ξ ω) L}
      ≤ P.real ((⋃ i ∈ range L, alg_D p L x ξ i) ∪ ⋃ i ∈ range L, alg_K p L x ξ i) :=
        measureReal_mono (alg_dead_sub L)
    _ ≤ P.real (⋃ i ∈ range L, alg_D p L x ξ i) + P.real (⋃ i ∈ range L, alg_K p L x ξ i) :=
        measureReal_union_le _ _
    _ ≤ ∑ j ∈ range L, P.real (alg_D p L x ξ j) + ∑ j ∈ range L, P.real (alg_K p L x ξ j) :=
        add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _)
    _ ≤ _ := add_le_add (alg_D_bound hp hN hL0 hL1) (alg_K_bound hp hN hL0 hL1)

end SB
end

section
open OMA.S_finance_adaptive_squared_bessel MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace SB
universe u

/-! ### Assembly 1: the error of the method for fixed parameters -/

lemma main_pw1 {X Z n : ℝ} (hn : 0 < n) (hX : 0 ≤ X) (hZ : 0 ≤ Z) :
    |X - min (max Z 0) n| ≤ |X - Z| + X ^ 2 / n := by
  rw [max_eq_left hZ]
  have h0 : 0 ≤ X ^ 2 / n := by positivity
  rcases le_total Z n with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]
    rcases le_total X n with h1 | h1
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · have : X ≤ X ^ 2 / n := by rw [le_div_iff₀ hn]; nlinarith
      rw [abs_of_nonneg (by linarith)]
      linarith [abs_nonneg (X - Z)]

lemma main_pw2 {X e n : ℝ} (hn : 0 < n) (hX : 0 ≤ X) (he : 0 ≤ e) (hen : e ≤ n) :
    |X - e| ≤ X ^ 2 / n + 2 * n := by
  have h0 : 0 ≤ X ^ 2 / n := by positivity
  have h1 : X ≤ X ^ 2 / n + n := by
    rcases le_total X n with h | h
    · linarith
    · have : X ≤ X ^ 2 / n := by rw [le_div_iff₀ hn]; nlinarith
      linarith
  rw [abs_le]
  constructor <;> linarith

/-- The error of the best adaptive method, for a given choice of parameters. -/
theorem main_fixed (p : Par) (x : ℝ) (hp : p.Ok x) (n : ℕ) (hn : 1 ≤ n) (CX C₂ c C₁ : ℝ)
    (hCX : 0 ≤ CX)
    (hocc : ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ {Ω : Type u} {m : MeasurableSpace Ω} (P : Measure Ω)
      (𝓖 : ℕ → MeasurableSpace Ω) (ξ : ℕ → Ω → ℝ), Noise P 𝓖 L ξ → ∀ T : ℝ,
      P.real {ω | p.Alive L x (pth ξ ω) L ∧ T ≤ p.A L x (pth ξ ω) L} ≤ C₁ * Real.exp (-(c * T)))
    (herr : ∀ CX ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L ≥ L₀,
      ∀ {Ω : Type u} {m : MeasurableSpace Ω} (P : Measure Ω) (𝓖 : ℕ → MeasurableSpace Ω)
        (ξ X : ℕ → Ω → ℝ), Noise P 𝓖 L ξ → Coupled P 𝓖 p.δ x L CX ξ X →
        ∫ ω in {ω | p.Alive L x (pth ξ ω) L}, |X L ω - p.Z L x (pth ξ ω) L| ∂P
          ≤ p.a + C₂ * (p.a ^ p.θ + p.H ^ 2 / p.a * max 1 (p.a ^ (3 * p.θ - 1))) + ε)
    {Ω : Type u} {m : MeasurableSpace Ω} (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
    (W X : ℝ≥0 → Ω → ℝ) (hB : IsBrownianSetup P 𝓕 W)
    (hcoup : ∀ L : ℕ, 0 < L →
      Noise P (fun i => 𝓕 (i / L)) L (fun i ω => W ((i + 1 : ℕ) / L) ω - W (i / L) ω) ∧
      Coupled P (fun i => 𝓕 (i / L)) p.δ x L CX (fun i ω => W ((i + 1 : ℕ) / L) ω - W (i / L) ω)
        (fun i => X (i / L))) :
    adaptiveError P W X n ≤ ENNReal.ofReal
      ((p.a + C₂ * (p.a ^ p.θ + p.H ^ 2 / p.a * max 1 (p.a ^ (3 * p.θ - 1))) + 1 / n) + CX / n
        + 2 * n * ((4 * (1 + 1 / (p.H * p.a ^ p.θ)) * Real.exp (-(p.M / 32)) + (x + 3) / p.K)
          + C₁ * Real.exp (-(c * (p.H * (n - 1) / 2))))) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨L₁, h₁⟩ := hocc
  obtain ⟨L₂, h₂⟩ := herr CX (1 / n) (by positivity)
  obtain ⟨L₃, h₃⟩ := dead_bound.{u} p x hp
  obtain ⟨L₄, h₄⟩ := count_bound p x hp
  set L : ℕ := max 1 (max (max L₁ L₂) (max L₃ L₄)) with hLdef
  have hL0 : 0 < L := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hL : max (max L₁ L₂) (max L₃ L₄) ≤ L := le_max_right _ _
  have hL1 : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hL2 : L₂ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hL3 : L₃ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL4 : L₄ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  obtain ⟨hN, hC⟩ := hcoup L hL0
  have hprob := hN.prob
  set ξ : ℕ → Ω → ℝ := fun i ω => W ((i + 1 : ℕ) / L) ω - W (i / L) ω with hξ
  set 𝓖 : ℕ → MeasurableSpace Ω := fun i => 𝓕 (i / L) with h𝓖
  have e1 : ∀ T, P.real {ω | p.Alive L x (pth ξ ω) L ∧ T ≤ p.A L x (pth ξ ω) L}
      ≤ C₁ * Real.exp (-(c * T)) := h₁ L hL1 P 𝓖 ξ hN
  have e2 := h₂ L hL2 P 𝓖 ξ _ hN hC
  have e3 := h₃ L hL3 P 𝓖 ξ hN
  obtain ⟨A, hA1, hA2⟩ := algo p x L hL0 n n (by positivity)
  have hX1 : ∀ ω, X ((L : ℝ≥0) / L) ω = X 1 ω := by
    intro ω; rw [div_self (by exact_mod_cast hL0.ne')]
  simp only [hX1] at e2
  -- the events
  set G : Set Ω := {ω | p.Alive L x (pth ξ ω) L} with hG
  set Bad : Set Ω := {ω | ¬ p.Alive L x (pth ξ ω) L} ∪
    {ω | p.Alive L x (pth ξ ω) L ∧ p.H * (n - 1) / 2 ≤ p.A L x (pth ξ ω) L} with hBad
  have hGm : MeasurableSet G := hN.le L _ (alive_meas hN p x L)
  have hAm : Measurable fun ω => p.A L x (pth ξ ω) L := (A_meas hN p x L).mono (hN.le L) le_rfl
  have hBm : MeasurableSet Bad :=
    hGm.compl.union (hGm.inter (measurableSet_le measurable_const hAm))
  have hXm : Measurable (X 1) := by
    have := (hC.meas L).mono (hN.le L) le_rfl
    have e : X ((L : ℝ≥0) / L) = X 1 := funext hX1
    simpa only [e] using this
  have hZm : Measurable fun ω => p.Z L x (pth ξ ω) L := (Z_meas hN p x L).mono (hN.le L) le_rfl
  have hsq : Integrable (fun ω => X 1 ω ^ 2) P := by simpa only [hX1] using hC.sq_int L le_rfl
  have hsqle : ∫ ω, X 1 ω ^ 2 ∂P ≤ CX := by simpa only [hX1] using hC.sq_le L le_rfl
  have hX0 : ∀ ω, 0 ≤ X 1 ω := fun ω => by simpa only [hX1] using hC.nonneg L ω
  have hBadP : P.real Bad ≤ (4 * (1 + 1 / (p.H * p.a ^ p.θ)) * Real.exp (-(p.M / 32))
      + (x + 3) / p.K) + C₁ * Real.exp (-(c * (p.H * (n - 1) / 2))) :=
    (measureReal_union_le _ _).trans (add_le_add e3 (e1 _))
  -- the majorant
  let F : Ω → ℝ := fun ω => G.indicator (fun ω => |X 1 ω - p.Z L x (pth ξ ω) L|) ω
    + X 1 ω ^ 2 / n + Bad.indicator (fun _ => 2 * (n : ℝ)) ω
  have hXi : Integrable (X 1) P := by
    refine (hsq.add (integrable_const 1)).mono' hXm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hX0 ω)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (X 1 ω - 1), hX0 ω]
  have hDi : IntegrableOn (fun ω => |X 1 ω - p.Z L x (pth ξ ω) L|) G P := by
    refine ((hXi.add (integrable_const p.K)).integrableOn (s := G)).mono'
      ((hXm.sub hZm).norm.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' hGm]
    refine ae_of_all _ fun ω hω => ?_
    obtain ⟨z0, z1, -⟩ := alive_state hp (pth_zero ω) hω
    rw [Real.norm_eq_abs, abs_abs]
    simp only [Pi.add_apply]
    rw [abs_le]
    constructor <;> linarith [hX0 ω]
  have i1 : Integrable (G.indicator fun ω => |X 1 ω - p.Z L x (pth ξ ω) L|) P :=
    (integrable_indicator_iff hGm).2 hDi
  have i2 : Integrable (fun ω => X 1 ω ^ 2 / n) P := hsq.div_const _
  have i3 : Integrable (Bad.indicator fun _ => 2 * (n : ℝ)) P :=
    (integrable_const _).indicator hBm
  have hFi : Integrable F P := (i1.add i2).add i3
  have hF0 : ∀ ω, 0 ≤ F ω := by
    intro ω
    refine add_nonneg (add_nonneg (Set.indicator_nonneg (fun _ _ => abs_nonneg _) _)
      (by positivity)) (Set.indicator_nonneg (fun _ _ => by positivity) _)
  have hFint : ∫ ω, F ω ∂P ≤ (p.a + C₂ * (p.a ^ p.θ + p.H ^ 2 / p.a * max 1 (p.a ^ (3 * p.θ - 1)))
      + 1 / n) + CX / n + 2 * n * ((4 * (1 + 1 / (p.H * p.a ^ p.θ)) * Real.exp (-(p.M / 32))
        + (x + 3) / p.K) + C₁ * Real.exp (-(c * (p.H * (n - 1) / 2)))) := by
    have s1 : ∫ ω, F ω ∂P = (∫ ω, G.indicator (fun ω => |X 1 ω - p.Z L x (pth ξ ω) L|) ω ∂P
        + ∫ ω, X 1 ω ^ 2 / n ∂P) + ∫ ω, Bad.indicator (fun _ => 2 * (n : ℝ)) ω ∂P :=
      (integral_add (i1.add i2) i3).trans (congrArg (· + _) (integral_add i1 i2))
    rw [s1, integral_indicator hGm, integral_div, integral_indicator hBm, setIntegral_const,
      smul_eq_mul, mul_comm (P.real Bad)]
    refine add_le_add (add_le_add e2 (div_le_div_of_nonneg_right hsqle hnr.le)) ?_
    exact mul_le_mul_of_nonneg_left hBadP (by positivity)
  refine (iInf_le _ A).trans ?_
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hFint)
  rw [ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hF0)]
  refine lintegral_mono_ae ?_
  filter_upwards [hB.brownian.eval_zero_ae_eq_zero] with ω hω
  refine ENNReal.ofReal_le_ofReal ?_
  have hpath : (fun i : ℕ => W (i / L) ω) = pth ξ ω := by
    funext i
    induction i with
    | zero => simp only [Nat.cast_zero, zero_div, pth_zero]; exact hω
    | succ i ih => rw [pth_succ, ← ih]; simp only [hξ]; ring
  have hest := hA1 (fun t => W t ω)
  by_cases hb : ω ∈ Bad
  · have h1 := main_pw2 hnr (hX0 ω) hest.1 hest.2
    have h2 : 0 ≤ G.indicator (fun ω => |X 1 ω - p.Z L x (pth ξ ω) L|) ω :=
      Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
    simp only [F, Set.indicator_of_mem hb]
    linarith
  · have hg : p.Alive L x (pth ξ ω) L := by
      by_contra h; exact hb (Or.inl h)
    have hAlt : p.A L x (pth ξ ω) L < p.H * (n - 1) / 2 := by
      by_contra h; exact hb (Or.inr ⟨hg, not_lt.1 h⟩)
    have hNn : p.N L x (pth ξ ω) L ≤ n := by
      have h5 := h₄ L hL4 (pth ξ ω)
      have h6 : 2 * p.A L x (pth ξ ω) L / p.H < n - 1 := by
        rw [div_lt_iff₀ hp.H0]; linarith
      have h7 : (p.N L x (pth ξ ω) L : ℝ) < n := by linarith
      exact_mod_cast h7.le
    have h8 := hA2 (fun t => W t ω) (by rw [hpath]; exact hNn)
    rw [hpath] at h8
    have hgG : ω ∈ G := hg
    simp only [F, Set.indicator_of_mem hgG, Set.indicator_of_notMem hb, add_zero]
    rw [h8]
    exact main_pw1 hnr (hX0 ω) (alive_state hp (pth_zero ω) hg).1

end SB
end

section
open OMA.S_finance_adaptive_squared_bessel MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology

namespace SB
universe u

/-! ### Assembly 2: the choice of the parameters -/

lemma main_exp (r b e : ℝ) (hb : 0 < b) (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → t ^ r * Real.exp (-(b * t ^ e)) ≤ C := by
  set k : ℕ := ⌈r / e⌉₊ with hk
  have hk1 : r ≤ e * k := by
    have := Nat.le_ceil (r / e)
    rw [div_le_iff₀ he] at this
    linarith
  refine ⟨k.factorial / b ^ k, by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hy : 0 < t ^ e := Real.rpow_pos_of_pos ht0 _
  have h1 : t ^ r ≤ (t ^ e) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
    exact Real.rpow_le_rpow_of_exponent_le ht hk1
  have h2 := Real.pow_div_factorial_le_exp (b * t ^ e) (by positivity) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [div_le_iff₀ hf, mul_pow] at h2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have h3 : 0 < b ^ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 h3.le]

lemma main_exps {d s : ℝ} (d0 : 0 < d) (d1 : d < 1) (s0 : 0 < s) (s1 : 8 * s ≤ d)
    (s2 : 8 * s ≤ 1 - d) :
    d * (1 + s / 2) ≤ 1 ∧ d * (1 + s / 2) ≤ (1 + s) * (d * (1 - s / 4)) ∧
      d * (1 + s / 2) ≤ 1 - 3 * s ∧
      d * (1 + s / 2) ≤ 3 * (d * (1 - s / 4)) * (1 + s) - 4 * s ∧
      0 < (1 + s) * (d * (1 - s / 4)) - 2 * s ∧ 0 < d * (1 - s / 4) ∧
      2 * (d * (1 - s / 4)) < 2 * d := by
  have h1 : s ≤ 1 / 8 := by linarith
  have h2 : d * (1 + s / 2) ≤ (1 + s) * (d * (1 - s / 4)) := by
    have : 0 ≤ d * (s / 4 * (1 - s)) := mul_nonneg d0.le (mul_nonneg (by linarith) (by linarith))
    nlinarith
  have h3 : d * s ≤ s := by nlinarith
  have h4 : 0 < d * s := mul_pos d0 s0
  refine ⟨by nlinarith, h2, by nlinarith, by nlinarith, by nlinarith, ?_, by nlinarith⟩
  exact mul_pos d0 (by linarith)

/-- The parameters for `n` samples. -/
noncomputable def mpar (δ s : ℝ) (n : ℕ) : Par where
  δ := δ
  a := (n : ℝ) ^ (-(1 + s))
  H := (n : ℝ) ^ (-(1 - s))
  θ := δ / 2 * (1 - s / 4)
  K := (n : ℝ) ^ 4

lemma main_M (δ s : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (mpar δ s n).M = (n : ℝ) ^ ((1 + s) * (δ / 2 * (1 - s / 4)) - 2 * s) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Par.M mpar
  rw [← Real.rpow_mul hn0.le, ← Real.rpow_sub hn0]
  congr 1; ring

lemma main_ok {δ s x : ℝ} (δ0 : 0 < δ) (δ2 : δ < 2) (s0 : 0 < s) (s1 : 8 * s ≤ δ / 2)
    (s2 : 8 * s ≤ 1 - δ / 2) (hx : 0 < x) : ∀ᶠ n : ℕ in atTop, (mpar δ s n).Ok x := by
  obtain ⟨-, -, -, -, e5, e6, e7⟩ := main_exps (by linarith) (by linarith) s0 s1 s2
  have hM := (tendsto_rpow_atTop e5).comp tendsto_natCast_atTop_atTop
  have hK : Tendsto (fun n : ℕ => (n : ℝ) ^ 4) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hM.eventually_ge_atTop 32,
    hM.eventually_ge_atTop (8 / (δ - 2 * (δ / 2 * (1 - s / 4)))), hK.eventually_ge_atTop x]
    with n h2 hm1 hm2 hk
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hn0 : (0 : ℝ) < n := by linarith
  refine ⟨δ0, δ2, e6, ?_, Real.rpow_pos_of_pos hn0 _, ?_, Real.rpow_pos_of_pos hn0 _, ?_, ?_, ?_, hx, hk⟩
  · change 2 * (δ / 2 * (1 - s / 4)) < δ
    linarith
  · calc (n : ℝ) ^ (-(1 + s)) ≤ (n : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 1 / n := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  · rw [main_M δ s n (by omega)]; exact hm1
  · rw [main_M δ s n (by omega)]; exact hm2

lemma main_sum {a C₂ C₁ CX B₁ B₂ B₃ y t i1 i2 v1 v2 v3 v4 v5 v6 v7 : ℝ}
    (t1 : a ≤ v7) (t8 : 0 ≤ C₂ * (3 * v7 - (v6 + v1))) (t4 : i1 ≤ v7) (t5 : i2 ≤ CX * v7)
    (h1 : t * v3 ≤ B₁ * v7) (h2 : t * (v4 * v3) ≤ B₂ * v7) (t6 : t * v5 ≤ y * v7)
    (t7 : 0 ≤ C₁ * (B₃ * v7 - t * v2)) :
    (a + C₂ * (v6 + v1) + i1) + i2 + 2 * t * ((4 * (1 + v4) * v3 + v5) + C₁ * v2)
      ≤ (1 + C₂ * 3 + 1 + CX + (8 * (B₁ + B₂) + 2 * y + 2 * C₁ * B₃)) * v7 := by
  have e : (1 + C₂ * 3 + 1 + CX + (8 * (B₁ + B₂) + 2 * y + 2 * C₁ * B₃)) * v7
      - ((a + C₂ * (v6 + v1) + i1) + i2 + 2 * t * ((4 * (1 + v4) * v3 + v5) + C₁ * v2))
      = (v7 - a) + C₂ * (3 * v7 - (v6 + v1)) + (v7 - i1) + (CX * v7 - i2)
        + 8 * (B₁ * v7 - t * v3) + 8 * (B₂ * v7 - t * (v4 * v3)) + 2 * (y * v7 - t * v5)
        + 2 * (C₁ * (B₃ * v7 - t * v2)) := by ring
  linarith only [e, t1, t8, t4, t5, h1, h2, t6, t7]

lemma main_half {H t u : ℝ} (g2 : 0 < H) (h : 2 ≤ t) (g1 : H * t = u) : u / 4 ≤ H * (t - 1) / 2 := by
  nlinarith

/-- The bound of `main_fixed` is of the order `n^(-q)`, `q = δ/2 (1 + s/2)`. -/
lemma main_rate {δ s x C₂ c C₁ CX : ℝ} (δ0 : 0 < δ) (δ2 : δ < 2) (s0 : 0 < s) (s1 : 8 * s ≤ δ / 2)
    (s2 : 8 * s ≤ 1 - δ / 2) (hx : 0 < x) (hC₂ : 0 ≤ C₂) (hc : 0 < c) (hC₁ : 0 ≤ C₁)
    (hCX : 0 ≤ CX) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ p, p = mpar δ s n →
      (p.a + C₂ * (p.a ^ p.θ + p.H ^ 2 / p.a * max 1 (p.a ^ (3 * p.θ - 1))) + 1 / n) + CX / n
        + 2 * n * ((4 * (1 + 1 / (p.H * p.a ^ p.θ)) * Real.exp (-(p.M / 32)) + (x + 3) / p.K)
          + C₁ * Real.exp (-(c * (p.H * (n - 1) / 2))))
        ≤ C * (n : ℝ) ^ (-(δ / 2 * (1 + s / 2))) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := main_exps (d := δ / 2) (by linarith) (by linarith) s0 s1 s2
  set q : ℝ := δ / 2 * (1 + s / 2) with hq
  set θ : ℝ := δ / 2 * (1 - s / 4) with hθ
  set eM : ℝ := (1 + s) * θ - 2 * s with heM
  obtain ⟨B₁, b1, hB₁⟩ := main_exp (1 + q) (1 / 32) eM (by norm_num) e5
  obtain ⟨B₂, b2, hB₂⟩ := main_exp (1 + q + ((1 - s) + (1 + s) * θ)) (1 / 32) eM (by norm_num) e5
  obtain ⟨B₃, b3, hB₃⟩ := main_exp (1 + q) (c / 4) s (by positivity) s0
  refine ⟨1 + C₂ * 3 + 1 + CX + (8 * (B₁ + B₂) + 2 * (x + 3) + 2 * C₁ * B₃), by positivity,
    fun n hn p hp => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hM := main_M δ s n (by omega)
  rw [← hp] at hM
  have pa : p.a = (n : ℝ) ^ (-(1 + s)) := by rw [hp]; rfl
  have pH : p.H = (n : ℝ) ^ (-(1 - s)) := by rw [hp]; rfl
  have pθ : p.θ = θ := by rw [hp]; rfl
  have pK : p.K = (n : ℝ) ^ 4 := by rw [hp]; rfl
  clear hp
  generalize (n : ℝ) = t at *
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have mono : ∀ u : ℝ, q ≤ u → t ^ (-u) ≤ t ^ (-q) := fun u hu =>
    Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hQ : 0 < t ^ (-q) := Real.rpow_pos_of_pos ht0 _
  have hQe : ∀ B E : ℝ, t ^ (1 + q) * E ≤ B → t * E ≤ B * t ^ (-q) := by
    intro B E h
    have e : t * E = t ^ (1 + q) * E * t ^ (-q) := by
      have : t = t ^ (1 + q) * t ^ (-q) := by rw [← Real.rpow_add ht0]; simp
      calc t * E = (t ^ (1 + q) * t ^ (-q)) * E := by rw [← this]
        _ = _ := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h hQ.le
  -- the single terms
  have t1 : p.a ≤ t ^ (-q) := by rw [pa]; exact mono _ (by linarith)
  have aθ : p.a ^ p.θ = t ^ (-((1 + s) * θ)) := by
    rw [pa, pθ, ← Real.rpow_mul ht0.le]; congr 1; ring
  have t2 : p.a ^ p.θ ≤ t ^ (-q) := by rw [aθ]; exact mono _ e2
  have hH2a : p.H ^ 2 / p.a = t ^ (-(1 - 3 * s)) := by
    rw [pa, pH, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_sub ht0]
    congr 1; push_cast; ring
  have t3 : p.H ^ 2 / p.a * max 1 (p.a ^ (3 * p.θ - 1)) ≤ 2 * t ^ (-q) := by
    have f0 : 0 < p.H ^ 2 / p.a := by rw [hH2a]; exact Real.rpow_pos_of_pos ht0 _
    have f1 : p.H ^ 2 / p.a * p.a ^ (3 * p.θ - 1) = t ^ (-(3 * θ * (1 + s) - 4 * s)) := by
      rw [hH2a, pa, pθ, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]; congr 1; ring
    have f2 : 0 ≤ p.a ^ (3 * p.θ - 1) := Real.rpow_nonneg (by rw [pa]; positivity) _
    calc p.H ^ 2 / p.a * max 1 (p.a ^ (3 * p.θ - 1))
        ≤ p.H ^ 2 / p.a * (1 + p.a ^ (3 * p.θ - 1)) :=
          mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) f0.le
      _ = t ^ (-(1 - 3 * s)) + t ^ (-(3 * θ * (1 + s) - 4 * s)) := by
          rw [mul_add, mul_one, f1, hH2a]
      _ ≤ 2 * t ^ (-q) := by linarith [mono _ e3, mono _ e4]
  have t4 : 1 / t ≤ t ^ (-q) := by
    rw [one_div, ← Real.rpow_neg_one]; exact mono 1 e1
  have t5 : CX / t ≤ CX * t ^ (-q) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left t4 hCX
  have hE1 : t * Real.exp (-(p.M / 32)) ≤ B₁ * t ^ (-q) := by
    refine hQe _ _ ?_
    have := hB₁ t ht1
    rw [hM]
    convert this using 3; ring
  have hE2 : t * (1 / (p.H * p.a ^ p.θ) * Real.exp (-(p.M / 32))) ≤ B₂ * t ^ (-q) := by
    refine hQe _ _ ?_
    have := hB₂ t ht1
    rw [hM, aθ, pH, ← Real.rpow_add ht0, one_div, ← Real.rpow_neg ht0.le, ← mul_assoc,
      ← Real.rpow_add ht0]
    convert this using 3 <;> ring
  have hE3 : t * Real.exp (-(c * (p.H * (t - 1) / 2))) ≤ B₃ * t ^ (-q) := by
    refine hQe _ _ (le_trans ?_ (hB₃ t ht1))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    have g1 : p.H * t = t ^ s := by
      rw [pH]
      nth_rewrite 2 [← Real.rpow_one t]
      rw [← Real.rpow_add ht0]; congr 1; ring
    have g2 : 0 < p.H := by rw [pH]; exact Real.rpow_pos_of_pos ht0 _
    have g3 : t ^ s / 4 ≤ p.H * (t - 1) / 2 := main_half g2 hn2 g1
    calc c / 4 * t ^ s = c * (t ^ s / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left g3 hc.le
  have t6 : t * ((x + 3) / p.K) ≤ (x + 3) * t ^ (-q) := by
    have g : t * ((x + 3) / p.K) = (x + 3) * (t ^ 3)⁻¹ := by rw [pK]; field_simp
    rw [g]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ t4) (by linarith)
    rw [one_div]
    exact inv_anti₀ ht0 (by simpa using pow_le_pow_right₀ ht1 (show 1 ≤ 3 by norm_num))
  have t7 : 0 ≤ C₁ * (B₃ * t ^ (-q) - t * Real.exp (-(c * (p.H * (t - 1) / 2)))) :=
    mul_nonneg hC₁ (by linarith)
  have t8 : 0 ≤ C₂ * (3 * t ^ (-q) - (p.a ^ p.θ + p.H ^ 2 / p.a * max 1 (p.a ^ (3 * p.θ - 1)))) :=
    mul_nonneg hC₂ (by linarith)
  exact main_sum t1 t8 t4 t5 hE1 hE2 t6 t7

/-- A method that ignores its samples has a finite error. -/
lemma main_triv {Ω : Type u} {m : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (W X : ℝ≥0 → Ω → ℝ) (CX : ℝ) (h0 : ∀ ω, 0 ≤ X 1 ω)
    (h1 : Integrable (fun ω => X 1 ω ^ 2) P) (h2 : ∫ ω, X 1 ω ^ 2 ∂P ≤ CX) (n : ℕ) :
    adaptiveError P W X n ≤ ENNReal.ofReal (CX + 1) := by
  let A : AdaptiveMethod n := ⟨fun _ _ => 0, fun _ => measurable_const, fun _ => 0, measurable_const⟩
  refine (iInf_le _ A).trans ?_
  have h3 : Integrable (fun ω => X 1 ω ^ 2 + 1) P := h1.add (integrable_const 1)
  have h4 : ∫ ω, (X 1 ω ^ 2 + 1) ∂P ≤ CX + 1 := by
    rw [integral_add h1 (integrable_const 1)]; simpa using h2
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h4)
  rw [ofReal_integral_eq_lintegral_ofReal h3 (ae_of_all _ fun ω => by positivity)]
  refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
  change |X 1 ω - 0| ≤ _
  rw [sub_zero, abs_of_nonneg (h0 ω)]
  nlinarith [sq_nonneg (X 1 ω - 1), h0 ω]

end SB

theorem OMA.solution : type_of% @OMA.S_finance_adaptive_squared_bessel.main := by
  intro δ x hδ hδ2 _ hx Ω m P 𝓕 W hB X hX
  have hprob := hB.prob
  set s : ℝ := min (δ / 2) (1 - δ / 2) / 8 with hs
  have s0 : 0 < s := div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have s1 : 8 * s ≤ δ / 2 := by rw [hs]; linarith [min_le_left (δ / 2) (1 - δ / 2)]
  have s2 : 8 * s ≤ 1 - δ / 2 := by rw [hs]; linarith [min_le_right (δ / 2) (1 - δ / 2)]
  obtain ⟨-, -, -, -, -, e6, e7⟩ := SB.main_exps (d := δ / 2) (by linarith) (by linarith) s0 s1 s2
  have hθδ : 2 * (δ / 2 * (1 - s / 4)) < δ := by linarith
  obtain ⟨CX, hCX, hcoup⟩ := SB.coupled P 𝓕 W X δ x hδ hx hB hX
  obtain ⟨c, C₁, hc, hC₁, hocc⟩ := SB.occ_exp δ (δ / 2 * (1 - s / 4)) x hδ hδ2 e6 hθδ hx
  obtain ⟨C₂, hC₂, herr⟩ := SB.err_bound δ (δ / 2 * (1 - s / 4)) x hδ hδ2 e6 hθδ hx
  obtain ⟨C, hC, hrate⟩ := SB.main_rate (x := x) (C₂ := C₂) (c := c) (C₁ := C₁) (CX := CX)
    hδ hδ2 s0 s1 s2 hx hC₂ hc hC₁ hCX
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (SB.main_ok hδ hδ2 s0 s1 s2 hx)
  set q : ℝ := δ / 2 * (1 + s / 2) with hq
  have hq0 : 0 < q := by positivity
  set N : ℕ := max n₀ 2 with hN
  have hN2 : 2 ≤ N := le_max_right _ _
  refine ⟨q, by rw [hq]; nlinarith, C + (CX + 1) * (N : ℝ) ^ q, fun n hn => ?_⟩
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hp1 : 0 < (n : ℝ) ^ (-q) := Real.rpow_pos_of_pos hn0 _
  have hp2 : 0 ≤ (N : ℝ) ^ q := by positivity
  rcases le_total N n with h | h
  · have hok := hn₀ n ((le_max_left _ _).trans h)
    refine (SB.main_fixed (SB.mpar δ s n) x hok n hn CX C₂ c C₁ hCX (hocc _ rfl rfl hok)
      (herr _ rfl rfl hok) P 𝓕 W X hB hcoup).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (hrate n (hN2.trans h) _ rfl).trans (mul_le_mul_of_nonneg_right ?_ hp1.le)
    have : 0 ≤ (CX + 1) * (N : ℝ) ^ q := by positivity
    linarith
  · obtain ⟨-, hC1⟩ := hcoup 1 one_pos
    have hX1 : X (((1 : ℕ) : ℝ≥0) / (1 : ℕ)) = X 1 := by simp
    have k0 := hC1.nonneg 1
    have k1 := hC1.sq_int 1 le_rfl
    have k2 := hC1.sq_le 1 le_rfl
    simp only [hX1] at k0 k1 k2
    refine (SB.main_triv P W X CX k0 k1 k2 n).trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : 1 ≤ (N : ℝ) ^ q * (n : ℝ) ^ (-q) := by
      rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hn0 _)]
      exact Real.rpow_le_rpow hn0.le (by exact_mod_cast h) hq0.le
    have h4 : 0 ≤ C * (n : ℝ) ^ (-q) := by positivity
    calc CX + 1 = (CX + 1) * 1 := by ring
      _ ≤ (CX + 1) * ((N : ℝ) ^ q * (n : ℝ) ^ (-q)) := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ ≤ (C + (CX + 1) * (N : ℝ) ^ q) * (n : ℝ) ^ (-q) := by rw [add_mul]; linarith
end
