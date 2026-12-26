import OMAReductions.R_isometric_immersion_hyperbolic_plane_r4_R1_H2_R1

-- Step isometric-immersion-hyperbolic-plane-r4.R1.H2.R1.H2: hypothesis H2 of reduction isometric-immersion-hyperbolic-plane-r4.R1.H2.R1
-- Credit: @Stewasev

namespace OMA.H2Proof

open OMA.S_isometric_immersion_hyperbolic_plane_r4
open scoped ContDiff Topology
open Filter

private abbrev E := ℝ × ℝ
private abbrev V := (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4)
private abbrev W (k : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin k => E) V

private lemma finiteDimensional_W : ∀ k : ℕ, FiniteDimensional ℝ (W k)
  | 0 => (continuousMultilinearCurryFin0 ℝ E V).symm.toLinearEquiv.finiteDimensional
  | k + 1 =>
    have := finiteDimensional_W k
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) V).symm.toLinearEquiv.finiteDimensional

private lemma isOpen_upperHalfPlane : IsOpen upperHalfPlane :=
  isOpen_lt continuous_const continuous_snd

private def K (m : ℕ) : Set E :=
  Set.Icc (-(m + 1 : ℝ)) (m + 1) ×ˢ Set.Icc (1 / (m + 1 : ℝ)) (m + 1)

private lemma isCompact_K (m : ℕ) : IsCompact (K m) :=
  isCompact_Icc.prod isCompact_Icc

private lemma convex_K (m : ℕ) : Convex ℝ (K m) :=
  (convex_Icc _ _).prod (convex_Icc _ _)

private lemma K_subset_U (m : ℕ) : K m ⊆ upperHalfPlane :=
  fun _ hp => lt_of_lt_of_le (by positivity) hp.2.1

private lemma K_nonempty (m : ℕ) : (K m).Nonempty :=
  ⟨(0, 1), ⟨by linarith, by linarith⟩, (div_le_one (by positivity)).2 (by linarith), by linarith⟩

private lemma exists_K_mem_nhds {p : E} (hp : p ∈ upperHalfPlane) : ∃ m : ℕ, K m ∈ 𝓝 p := by
  have h : (0 : ℝ) < p.2 := hp
  obtain ⟨m, hm⟩ := exists_nat_gt (|p.1| + p.2 + 1 / p.2)
  have := one_div_pos.2 h
  have := abs_nonneg p.1
  exact ⟨m, prod_mem_nhds (Icc_mem_nhds (by linarith [neg_abs_le p.1]) (by linarith [le_abs_self p.1]))
    (Icc_mem_nhds ((one_div_lt (by positivity) h).2 (by linarith)) (by linarith))⟩

/-- General diagonal extraction for properties stable under subsequences and index shifts. -/
private lemma diagonal_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (h_sub : ∀ j (s t : ℕ → ℕ), StrictMono t → P j s → P j (s ∘ t))
    (h_shift : ∀ j s, P j (fun n => s (n + j)) → P j s)
    (h_step : ∀ j (s : ℕ → ℕ), StrictMono s → ∃ t : ℕ → ℕ, StrictMono t ∧ P j (s ∘ t)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ j, P j s := by
  choose step hstep_mono hstep_P using h_step
  let seq : ℕ → { s : ℕ → ℕ // StrictMono s } :=
    Nat.rec (motive := fun _ => { s : ℕ → ℕ // StrictMono s }) ⟨id, strictMono_id⟩ fun j prev =>
      ⟨prev.1 ∘ step j prev.1 prev.2, prev.2.comp (hstep_mono j prev.1 prev.2)⟩
  have hseq_sub (j d) : ∃ τ : ℕ → ℕ, (seq (j + d)).1 = (seq j).1 ∘ τ := by
    induction d with
    | zero => exact ⟨id, rfl⟩
    | succ d ih =>
      obtain ⟨τ, hτ⟩ := ih
      exact ⟨τ ∘ step (j + d) _ (seq (j + d)).2, funext fun n => congrFun hτ _⟩
  let s : ℕ → ℕ := fun n => (seq (n + 1)).1 n
  have hs_mono : StrictMono s := strictMono_nat_of_lt_succ fun n =>
    show (seq (n + 1)).1 n < (seq (n + 1)).1 (step (n + 1) (seq (n + 1)).1 (seq (n + 1)).2 (n + 1)) from
      (seq (n + 1)).2 ((Nat.lt_succ_self n).trans_le ((hstep_mono _ _ _).id_le _))
  refine ⟨s, hs_mono, fun j => h_shift j _ ?_⟩
  have h_ex : ∀ n, ∃ k, s (n + j) = (seq (j + 1)).1 k := by
    intro n
    obtain ⟨τ, hτ⟩ := hseq_sub (j + 1) n
    refine ⟨τ (n + j), ?_⟩
    have hidx : j + 1 + n = n + j + 1 := by omega
    change (seq (n + j + 1)).1 (n + j) = _
    rw [← hidx, hτ]
    rfl
  choose t ht using h_ex
  rw [funext ht]
  exact h_sub j (seq (j + 1)).1 t (fun a b hab => (seq (j + 1)).2.lt_iff_lt.1
    (by rw [← ht a, ← ht b]; exact hs_mono (by omega))) (hstep_P j (seq j).1 (seq j).2)

/-- Single-step Arzelà-Ascoli: uniform bounds on values and derivatives on a compact convex set
yield a uniformly Cauchy subsequence. -/
private lemma exists_uniformCauchy_subseq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    {S : Set E} (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) (hS_ne : S.Nonempty)
    {g : ℕ → E → X} {C0 C1 : ℝ}
    (hdiff : ∀ n, ∀ p ∈ S, DifferentiableAt ℝ (g n) p)
    (hC0 : ∀ n, ∀ p ∈ S, ‖g n p‖ ≤ C0)
    (hC1 : ∀ n, ∀ p ∈ S, ‖fderiv ℝ (g n) p‖ ≤ C1) :
    ∃ t : ℕ → ℕ, StrictMono t ∧
      ∀ ε > 0, ∃ N, ∀ a ≥ N, ∀ b ≥ N, ∀ p ∈ S, ‖g (t a) p - g (t b) p‖ < ε := by
  have : Nonempty S := hS_ne.to_subtype
  obtain ⟨dSub, hd_dense⟩ := TopologicalSpace.exists_dense_seq S
  let d : ℕ → E := fun i => (dSub i).1
  have hd_mem : ∀ i, d i ∈ S := fun i => (dSub i).2
  obtain ⟨t, ht_mono, ht_conv⟩ := diagonal_subseq
    (P := fun i s => ∃ y : X, Tendsto (fun n => g (s n) (d i)) atTop (𝓝 y))
    (fun i s u hu ⟨y, hy⟩ => ⟨y, hy.comp hu.tendsto_atTop⟩)
    (fun i s ⟨y, hy⟩ => ⟨y, (tendsto_add_atTop_iff_nat i).mp hy⟩)
    (fun i s _ => by
      obtain ⟨y, _, u, hu, hy⟩ := (isCompact_closedBall (0 : X) C0).tendsto_subseq fun n =>
        mem_closedBall_zero_iff.2 (hC0 (s n) (d i) (hd_mem i))
      exact ⟨u, hu, y, hy⟩)
  refine ⟨t, ht_mono, fun ε hε => ?_⟩
  have hM : 0 < max C1 1 := by positivity
  have hδ : 0 < ε / 3 / max C1 1 := by positivity
  obtain ⟨F, hF⟩ := hS_comp.elim_finite_subcover (fun i => Metric.ball (d i) (ε / 3 / max C1 1))
    (fun _ => Metric.isOpen_ball) fun p hp =>
      let ⟨i, hi⟩ := hd_dense.exists_dist_lt (⟨p, hp⟩ : S) hδ
      Set.mem_iUnion.2 ⟨i, by simpa [Subtype.dist_eq] using hi⟩
  choose N hN using fun i =>
    Metric.cauchySeq_iff.1 (ht_conv i).choose_spec.cauchySeq (ε / 3) (by positivity)
  refine ⟨F.sup N, fun a ha b hb p hp => ?_⟩
  obtain ⟨i, hiF, hpi⟩ := Set.mem_iUnion₂.1 (hF hp)
  have hdist : ‖p - d i‖ < ε / 3 / max C1 1 := by simpa [dist_eq_norm] using hpi
  have hlip n : ‖g n p - g n (d i)‖ < ε / 3 :=
    (hS_conv.norm_image_sub_le_of_norm_fderiv_le (hdiff n)
      (fun x hx => (hC1 n x hx).trans (le_max_left _ _)) (hd_mem i) hp).trans_lt
      ((lt_div_iff₀' hM).1 hdist)
  have hmid := hN i a (le_trans (Finset.le_sup hiF) ha) b (le_trans (Finset.le_sup hiF) hb)
  rw [dist_eq_norm] at hmid
  linarith [hlip (t a), hlip (t b), norm_sub_rev (g (t b) p) (g (t b) (d i)),
    norm_sub_le_norm_sub_add_norm_sub (g (t a) p) (g (t a) (d i)) (g (t b) p),
    norm_sub_le_norm_sub_add_norm_sub (g (t a) (d i)) (g (t b) (d i)) (g (t b) p)]

private lemma tendstoLocallyUniformlyOn_of_uniformCauchy
    {X : Type*} [NormedAddCommGroup X] [CompleteSpace X] (u : ℕ → E → X)
    (hcauchy : ∀ m, ∀ ε > 0, ∃ N, ∀ a ≥ N, ∀ b ≥ N, ∀ p ∈ K m, ‖u a p - u b p‖ < ε) :
    ∃ g, (∀ p ∈ upperHalfPlane, Tendsto (u · p) atTop (𝓝 (g p))) ∧
      TendstoLocallyUniformlyOn u g atTop upperHalfPlane := by
  have h m : UniformCauchySeqOn u atTop (K m) :=
    Metric.uniformCauchySeqOn_iff.2 (by simpa [dist_eq_norm] using hcauchy m)
  have hpt p (hp : p ∈ upperHalfPlane) : Tendsto (u · p) atTop (𝓝 (limUnder atTop (u · p))) :=
    let ⟨m, hm⟩ := exists_K_mem_nhds hp
    ((h m).cauchySeq (mem_of_mem_nhds hm)).tendsto_limUnder
  refine ⟨_, hpt, fun U hU p hp => ?_⟩
  obtain ⟨m, hm⟩ := exists_K_mem_nhds hp
  exact ⟨K m, mem_nhdsWithin_of_mem_nhds hm,
    (h m).tendstoUniformlyOn_of_tendsto (fun q hq => hpt q (K_subset_U m hq)) U hU⟩

end OMA.H2Proof

open OMA.S_isometric_immersion_hyperbolic_plane_r4 OMA.H2Proof in
open scoped ContDiff in
theorem OMA.solution : OMA.R_isometric_immersion_hyperbolic_plane_r4_R1_H2_R1.H2 := by
  intro F hsmooth hbounds
  have hF_diff : ∀ n k, ∀ p ∈ upperHalfPlane, DifferentiableAt ℝ (iteratedFDeriv ℝ k (F n)) p :=
    fun n k p hp => ((hsmooth n).contDiffAt (isOpen_upperHalfPlane.mem_nhds hp)).differentiableAt_iteratedFDeriv
      (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k))
  let Q (m k : ℕ) (s : ℕ → ℕ) : Prop :=
    ∀ ε > 0, ∃ N, ∀ a ≥ N, ∀ b ≥ N, ∀ p ∈ K m,
      ‖iteratedFDeriv ℝ k (F (s a)) p - iteratedFDeriv ℝ k (F (s b)) p‖ < ε
  obtain ⟨s, hs_mono, hs_cauchy⟩ := diagonal_subseq
    (P := fun j s => Q (Nat.unpair j).1 (Nat.unpair j).2 s)
    (fun j s t ht hP ε hε => let ⟨N, hN⟩ := hP ε hε
      ⟨N, fun a ha b hb p hp =>
        hN (t a) (le_trans ha (ht.id_le a)) (t b) (le_trans hb (ht.id_le b)) p hp⟩)
    (fun j s hP ε hε => let ⟨N, hN⟩ := hP ε hε
      ⟨N + j, fun a ha b hb p hp => by
        simpa only [Nat.sub_add_cancel (by omega : j ≤ a), Nat.sub_add_cancel (by omega : j ≤ b)]
          using hN (a - j) (by omega) (b - j) (by omega) p hp⟩)
    (fun j s _ => by
      let m := (Nat.unpair j).1
      let k := (Nat.unpair j).2
      have : FiniteDimensional ℝ (W k) := finiteDimensional_W k
      obtain ⟨C0, hC0⟩ := hbounds (K m) (isCompact_K m) (K_subset_U m) k
      obtain ⟨C1, hC1⟩ := hbounds (K m) (isCompact_K m) (K_subset_U m) (k + 1)
      exact exists_uniformCauchy_subseq (isCompact_K m) (convex_K m) (K_nonempty m)
        (g := fun n => iteratedFDeriv ℝ k (F (s n))) (fun n p hp => hF_diff (s n) k p (K_subset_U m hp))
        (fun n => hC0 (s n)) fun n p hp => norm_fderiv_iteratedFDeriv.trans_le (hC1 (s n) p hp))
  choose g hg using fun k => tendstoLocallyUniformlyOn_of_uniformCauchy
    (fun n => iteratedFDeriv ℝ k (F (s n))) fun m => by have h := hs_cauchy (Nat.pair m k); rwa [Nat.unpair_pair] at h
  have H : HasFTaylorSeriesUpToOn ∞ (fun p => (g 0 p).curry0) (fun p k => g k p) upperHalfPlane := by
    refine (hasFTaylorSeriesUpToOn_top_iff' le_rfl).2 ⟨fun _ _ => rfl, fun k p hp => ?_⟩
    have h := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) V).isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (hg (k + 1)).2
    simp only [← fderiv_iteratedFDeriv] at h
    exact (hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_upperHalfPlane h
      (fun n q hq => (hF_diff (s n) k q hq).hasFDerivAt) (hg k).1 hp).hasFDerivWithinAt
  refine ⟨s, _, hs_mono, H.contDiffOn, fun p hp =>
    ⟨((continuousMultilinearCurryFin0 ℝ E V).continuous.tendsto _).comp ((hg 0).1 p hp), ?_⟩⟩
  rw [(H.hasFDerivAt (by simp) (isOpen_upperHalfPlane.mem_nhds hp)).fderiv]
  exact (((continuousMultilinearCurryFin1 ℝ E V).continuous.tendsto _).comp ((hg 1).1 p hp)).congr
    fun n => ContinuousLinearMap.ext fun x => by simp
