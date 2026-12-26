import OMAStatements.S_mo_162776

-- Credit: @KHudali17 (claude-code, claude-opus-5-5)

open OMA.S_mo_162776

namespace OMA.R_mo_162776_R1

/-- Density of trapping fields: every field with locally bounded forward trajectories is
`C^r`-Whitney-approximable by a `C^r` field admitting a proper `C^1` function with a sequence of
levels tending to infinity on which the field points strictly inward. -/
def H1 : Prop :=
  ∀ (d r : ℕ), 0 < d → 0 < r → ∀ v : Space d → Space d, ContDiff ℝ r v →
    HasLocallyBoundedTrajectories v →
    ∀ ε : Space d → ℝ, Continuous ε → (∀ x, 0 < ε x) →
      ∃ w : Space d → Space d, ContDiff ℝ r w ∧
        (∀ k ≤ r, ∀ x, ‖iteratedFDeriv ℝ k w x - iteratedFDeriv ℝ k v x‖ < ε x) ∧
        ∃ V : Space d → ℝ, ContDiff ℝ 1 V ∧
          Filter.Tendsto V (Filter.cocompact (Space d)) Filter.atTop ∧
          ∃ c : ℕ → ℝ, Filter.Tendsto c Filter.atTop Filter.atTop ∧
            ∀ n x, V x = c n → fderiv ℝ V x (w x) < 0

/-- Trapping fields have locally bounded trajectories (classical ODE fact: local existence and
uniqueness for locally Lipschitz fields, forward invariance of the compact sublevel sets
`{V ≤ c n}`, and continuation of bounded solutions to all positive times). -/
def H2 : Prop :=
  ∀ (d r : ℕ), 0 < d → 0 < r → ∀ u : Space d → Space d, ContDiff ℝ r u →
    (∃ V : Space d → ℝ, ContDiff ℝ 1 V ∧
      Filter.Tendsto V (Filter.cocompact (Space d)) Filter.atTop ∧
      ∃ c : ℕ → ℝ, Filter.Tendsto c Filter.atTop Filter.atTop ∧
        ∀ n x, V x = c n → fderiv ℝ V x (u x) < 0) →
    HasLocallyBoundedTrajectories u

theorem cont_diff_norm {d r : ℕ} (v w : Space d → Space d) (hv : ContDiff ℝ r v)
    (hw : ContDiff ℝ r w) (k : ℕ) (hk : k ≤ r) :
    Continuous (fun x => ‖iteratedFDeriv ℝ k w x - iteratedFDeriv ℝ k v x‖) := by
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) := by exact_mod_cast hk
  exact ((hw.continuous_iteratedFDeriv hk').sub (hv.continuous_iteratedFDeriv hk')).norm

theorem nbhd_basis {d r : ℕ} (W : Set (VectorFields d r))
    (hW : @IsOpen _ (whitneyTopology d r) W) (w : VectorFields d r) (hw : w ∈ W) :
    ∃ ε : Space d → ℝ, Continuous ε ∧ (∀ x, 0 < ε x) ∧
      {u : VectorFields d r | ∀ k ≤ r, ∀ x,
        ‖iteratedFDeriv ℝ k u.val x - iteratedFDeriv ℝ k w.val x‖ < ε x} ⊆ W := by
  induction hW generalizing w with
  | basic s hs =>
    obtain ⟨v, ε, hεc, hεp, rfl⟩ := hs
    have hne : (Finset.range (r+1)).Nonempty := ⟨0, by simp⟩
    let m : Space d → ℝ := fun x => (Finset.range (r+1)).sup' hne
      (fun k => ‖iteratedFDeriv ℝ k w.val x - iteratedFDeriv ℝ k v.val x‖)
    have hmc : Continuous m := by
      apply Continuous.finset_sup'_apply
      intro k hk
      exact cont_diff_norm v.val w.val v.2.1 w.2.1 k (by simp at hk; omega)
    have hle : ∀ k ≤ r, ∀ x,
        ‖iteratedFDeriv ℝ k w.val x - iteratedFDeriv ℝ k v.val x‖ ≤ m x := by
      intro k hk x
      exact Finset.le_sup' (f := fun k => ‖iteratedFDeriv ℝ k w.val x -
        iteratedFDeriv ℝ k v.val x‖) (by simp; omega)
    refine ⟨fun x => ε x - m x, hεc.sub hmc, ?_, ?_⟩
    · intro x
      obtain ⟨k, hk, hkx⟩ := Finset.exists_mem_eq_sup' hne
        (fun k => ‖iteratedFDeriv ℝ k w.val x - iteratedFDeriv ℝ k v.val x‖)
      have := hw k (by simp at hk; omega) x
      simp only [m]
      rw [hkx]; linarith
    · intro u hu k hk x
      have h1 := hu k hk x
      have h2 := hle k hk x
      calc ‖iteratedFDeriv ℝ k u.val x - iteratedFDeriv ℝ k v.val x‖
          = ‖(iteratedFDeriv ℝ k u.val x - iteratedFDeriv ℝ k w.val x) +
            (iteratedFDeriv ℝ k w.val x - iteratedFDeriv ℝ k v.val x)‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
        _ < ε x := by simp only at h1; linarith
  | univ =>
    exact ⟨fun _ => 1, continuous_const, fun _ => one_pos, Set.subset_univ _⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨ε1, h1c, h1p, h1s⟩ := ihs w hw.1
    obtain ⟨ε2, h2c, h2p, h2s⟩ := iht w hw.2
    refine ⟨fun x => min (ε1 x) (ε2 x), h1c.min h2c, fun x => lt_min (h1p x) (h2p x), ?_⟩
    intro u hu
    exact ⟨h1s fun k hk x => lt_of_lt_of_le (hu k hk x) (min_le_left _ _),
      h2s fun k hk x => lt_of_lt_of_le (hu k hk x) (min_le_right _ _)⟩
  | sUnion S _ ih =>
    obtain ⟨s, hsS, hws⟩ := hw
    obtain ⟨ε, hc, hp, hs⟩ := ih s hsS w hws
    exact ⟨ε, hc, hp, fun u hu => ⟨s, hsS, hs hu⟩⟩

theorem nbhd_open {d r : ℕ} (w : VectorFields d r) (ε : Space d → ℝ) (hc : Continuous ε)
    (hp : ∀ x, 0 < ε x) :
    @IsOpen _ (whitneyTopology d r) {u : VectorFields d r | ∀ k ≤ r, ∀ x,
        ‖iteratedFDeriv ℝ k u.val x - iteratedFDeriv ℝ k w.val x‖ < ε x} :=
  TopologicalSpace.GenerateOpen.basic _ ⟨w, ε, hc, hp, rfl⟩

theorem tail_bound {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (a : ℕ → E)
    (ha : Summable a) (n : ℕ) (c : ℝ) (h : ∀ j, ‖a (j + n)‖ ≤ c * (1/2) ^ j) :
    ‖(∑' m, a m) - ∑ m ∈ Finset.range n, a m‖ ≤ 2 * c := by
  rw [← ha.sum_add_tsum_nat_add n, add_sub_cancel_left]
  have hg : HasSum (fun j : ℕ => c * (1/2 : ℝ) ^ j) (c * 2) :=
    hasSum_geometric_two.mul_left c
  have := tsum_of_norm_bounded hg h
  linarith

theorem whitney_limit {d r : ℕ} (w : ℕ → Space d → Space d) (hw : ∀ n, ContDiff ℝ r (w n))
    (δ : ℕ → Space d → ℝ) (hδ : ∀ n x, δ (n+1) x ≤ δ n x / 2) (hδ0 : ∀ x, δ 0 x ≤ 1)
    (hstep : ∀ n, ∀ k ≤ r, ∀ x,
      ‖iteratedFDeriv ℝ k (w (n+1)) x - iteratedFDeriv ℝ k (w n) x‖ ≤ δ n x) :
    ∃ y : Space d → Space d, ContDiff ℝ r y ∧ ∀ n, ∀ k ≤ r, ∀ x,
      ‖iteratedFDeriv ℝ k y x - iteratedFDeriv ℝ k (w n) x‖ ≤ 2 * δ n x := by
  have hδj : ∀ n j x, δ (j + n) x ≤ δ n x * (1/2) ^ j := by
    intro n j x
    induction j with
    | zero => simp
    | succ j ih =>
      have := hδ (j + n) x
      rw [show j + 1 + n = (j + n) + 1 by omega, pow_succ]
      nlinarith
  have hδn : ∀ n x, δ n x ≤ (1/2) ^ n := by
    intro n x
    have := hδj 0 n x
    simp only [add_zero] at this
    have h0 := hδ0 x
    have : (0:ℝ) ≤ (1/2)^n := by positivity
    nlinarith
  let f : ℕ → Space d → Space d := fun m x => w (m+1) x - w m x
  have hf : ∀ m, ContDiff ℝ (r : ℕ∞) (f m) := fun m => (hw (m+1)).sub (hw m)
  have hfd : ∀ m (k : ℕ), k ≤ r → ∀ x, iteratedFDeriv ℝ k (f m) x =
      iteratedFDeriv ℝ k (w (m+1)) x - iteratedFDeriv ℝ k (w m) x := by
    intro m k hk x
    have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) := by exact_mod_cast hk
    exact iteratedFDeriv_sub_apply ((hw (m+1)).contDiffAt.of_le hk')
      ((hw m).contDiffAt.of_le hk')
  let v : ℕ → ℕ → ℝ := fun _ m => (1/2) ^ m
  have hv : ∀ k : ℕ, (k : ℕ∞) ≤ (r : ℕ∞) → Summable (v k) := fun k _ => summable_geometric_two
  have h'f : ∀ (k : ℕ) (i : ℕ) (x : Space d), (k : ℕ∞) ≤ (r : ℕ∞) →
      ‖iteratedFDeriv ℝ k (f i) x‖ ≤ v k i := by
    intro k i x hk
    have hk' : k ≤ r := by exact_mod_cast hk
    rw [hfd i k hk' x]
    exact (hstep i k hk' x).trans (hδn i x)
  have hS : ContDiff ℝ (r : ℕ∞) (fun x => ∑' m, f m x) := contDiff_tsum hf hv h'f
  refine ⟨fun x => w 0 x + ∑' m, f m x, (hw 0).add hS, ?_⟩
  intro n k hk x
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) := by exact_mod_cast hk
  have hkN : ((k : ℕ) : ℕ∞) ≤ (r : ℕ∞) := by exact_mod_cast hk
  have e1 : iteratedFDeriv ℝ k (fun x => w 0 x + ∑' m, f m x) x =
      iteratedFDeriv ℝ k (w 0) x + ∑' m, iteratedFDeriv ℝ k (f m) x := by
    show iteratedFDeriv ℝ k (w 0 + fun x => ∑' m, f m x) x = _
    rw [iteratedFDeriv_add_apply ((hw 0).contDiffAt.of_le hk') (hS.contDiffAt.of_le hk')]
    rw [iteratedFDeriv_tsum_apply hf hv h'f hkN x]
  have e2 : iteratedFDeriv ℝ k (w n) x = iteratedFDeriv ℝ k (w 0) x +
      ∑ m ∈ Finset.range n, iteratedFDeriv ℝ k (f m) x := by
    rw [Finset.sum_congr rfl (fun m _ => hfd m k hk x)]
    rw [Finset.sum_range_sub (fun m => iteratedFDeriv ℝ k (w m) x)]
    abel
  have hsum : Summable (fun m => iteratedFDeriv ℝ k (f m) x) :=
    Summable.of_norm_bounded (hv k hkN) (fun i => h'f k i x hkN)
  rw [e1, e2]
  have := tail_bound (fun m => iteratedFDeriv ℝ k (f m) x) hsum n (δ n x) (by
    intro j
    rw [hfd _ k hk x]
    exact (hstep (j+n) k hk x).trans (hδj n j x))
  calc _ = ‖(∑' m, iteratedFDeriv ℝ k (f m) x) -
        ∑ m ∈ Finset.range n, iteratedFDeriv ℝ k (f m) x‖ := by congr 1; abel
    _ ≤ _ := this

theorem trap_robust {d : ℕ} (w : Space d → Space d) (hw : Continuous w) (V : Space d → ℝ)
    (hV : ContDiff ℝ 1 V) (c : ℕ → ℝ) (hc : Filter.Tendsto c Filter.atTop Filter.atTop)
    (hT : ∀ n x, V x = c n → fderiv ℝ V x (w x) < 0) :
    ∃ δ : Space d → ℝ, Continuous δ ∧ (∀ x, 0 < δ x) ∧
      ∀ u : Space d → Space d, (∀ x, ‖u x - w x‖ < δ x) →
        ∀ n x, V x = c n → fderiv ℝ V x (u x) < 0 := by
  have hDV : Continuous (fderiv ℝ V) := hV.continuous_fderiv (by norm_num)
  let g : Space d → ℝ := fun x => -(fderiv ℝ V x (w x)) / (‖fderiv ℝ V x‖ + 1)
  have hgc : Continuous g := by
    apply Continuous.div ((hDV.clm_apply hw).neg) (hDV.norm.add continuous_const)
    intro x; have := norm_nonneg (fderiv ℝ V x); simp only [Pi.add_apply]; exact ne_of_gt (by linarith)
  have key : ∀ (u : Space d → Space d) n x, V x = c n → ‖u x - w x‖ < g x →
      fderiv ℝ V x (u x) < 0 := by
    intro u n x hx hu
    have hpos : 0 < ‖fderiv ℝ V x‖ + 1 := by positivity
    have hg : g x * (‖fderiv ℝ V x‖ + 1) = -(fderiv ℝ V x (w x)) := by
      simp only [g]; field_simp
    have e : fderiv ℝ V x (u x) = fderiv ℝ V x (w x) + fderiv ℝ V x (u x - w x) := by
      rw [map_sub]; abel
    have h1 : fderiv ℝ V x (u x - w x) ≤ ‖fderiv ℝ V x‖ * ‖u x - w x‖ :=
      (le_abs_self _).trans ((fderiv ℝ V x).le_opNorm _)
    have h2 : ‖fderiv ℝ V x‖ * ‖u x - w x‖ ≤ ‖fderiv ℝ V x‖ * g x :=
      mul_le_mul_of_nonneg_left hu.le (norm_nonneg _)
    have hgx : 0 < g x := lt_of_le_of_lt (norm_nonneg _) hu
    nlinarith
  have hgpos : ∀ n x, V x = c n → 0 < g x := by
    intro n x hx
    exact div_pos (by linarith [hT n x hx]) (by positivity)
  let L : Set (Space d) := ⋃ n, {x | V x = c n}
  have hLc : IsClosed L := by
    apply LocallyFinite.isClosed_iUnion
    · intro x
      refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, ?_⟩
      obtain ⟨M, hM⟩ := (isCompact_closedBall x 1).bddAbove_image hV.continuous.continuousOn
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hc.eventually_gt_atTop M)
      apply (Set.finite_lt_nat N).subset
      intro n ⟨z, hz1, hz2⟩
      simp only [Set.mem_ofPred_eq] at hz1 ⊢
      by_contra hn
      have := hN n (by omega)
      have := hM ⟨z, hz2, rfl⟩
      linarith
    · intro n; exact isClosed_eq hV.continuous continuous_const
  by_cases hL : L.Nonempty
  · refine ⟨fun x => max (g x) (Metric.infDist x L), hgc.max (Metric.continuous_infDist_pt L),
      ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ L
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
        exact lt_max_of_lt_left (hgpos n x hn)
      · refine lt_max_of_lt_right ((Metric.infDist_pos_iff_notMem_closure (x := x) hL).1 ?_)
        rwa [hLc.closure_eq]
    · intro u hu n x hx
      have hxL : x ∈ L := Set.mem_iUnion.2 ⟨n, hx⟩
      have : ‖u x - w x‖ < max (g x) (Metric.infDist x L) := hu x
      rw [Metric.infDist_zero_of_mem hxL, max_eq_left (hgpos n x hx).le] at this
      exact key u n x hx this
  · refine ⟨fun _ => 1, continuous_const, fun _ => one_pos, ?_⟩
    intro u _ n x hx
    exact absurd ⟨x, Set.mem_iUnion.2 ⟨n, hx⟩⟩ hL

theorem norm_sub_zero_iter {d r : ℕ} (y w : Space d → Space d) (hy : ContDiff ℝ r y)
    (hw : ContDiff ℝ r w) (x : Space d) :
    ‖y x - w x‖ = ‖iteratedFDeriv ℝ 0 y x - iteratedFDeriv ℝ 0 w x‖ := by
  rw [← iteratedFDeriv_sub_apply (hy.contDiffAt.of_le (by simp))
    (hw.contDiffAt.of_le (by simp)), norm_iteratedFDeriv_zero]
  rfl

theorem main : H1 → H2 → type_of% @OMA.S_mo_162776.main := by
  intro h1 h2 d r hd hr
  let _ : TopologicalSpace (VectorFields d r) := whitneyTopology d r
  refine ⟨fun D hDo hDd => ?_⟩
  rw [dense_iff_inter_open]
  intro U hU hUne
  -- the Whitney neighbourhood with tolerance ε
  let N : VectorFields d r → (Space d → ℝ) → Set (VectorFields d r) := fun w ε =>
    {u | ∀ k ≤ r, ∀ x, ‖iteratedFDeriv ℝ k u.val x - iteratedFDeriv ℝ k w.val x‖ < ε x}
  have hNo : ∀ w ε, Continuous ε → (∀ x, 0 < ε x) → IsOpen (N w ε) :=
    fun w ε hc hp => nbhd_open w ε hc hp
  have hNmem : ∀ w ε, (∀ x, 0 < ε x) → w ∈ N w ε := by
    intro w ε hp k _ x; simpa using hp x
  have hNmono : ∀ w (ε ε' : Space d → ℝ), (∀ x, ε x ≤ ε' x) → N w ε ⊆ N w ε' :=
    fun w ε ε' h u hu k hk x => lt_of_lt_of_le (hu k hk x) (h x)
  -- base point
  obtain ⟨v, hvU, hvD⟩ := (hDd 0).inter_open_nonempty U hU hUne
  obtain ⟨η, hηc, hηp, hηs⟩ := nbhd_basis (U ∩ D 0) (hU.inter (hDo 0)) v ⟨hvU, hvD⟩
  obtain ⟨w0, hw0c, hw0v, hw0T⟩ := h1 d r hd hr v.val v.2.1 v.2.2 (fun x => η x / 2)
    (hηc.div_const 2) (fun x => by linarith [hηp x])
  obtain ⟨V, hV1, hVp, c, hc, hT⟩ := hw0T
  obtain ⟨δR, hδRc, hδRp, hδR'⟩ := trap_robust w0 hw0c.continuous V hV1 c hc hT
  have hδR : ∀ u : Space d → Space d, ContDiff ℝ r u → (∀ x, ‖u x - w0 x‖ < δR x) →
      HasLocallyBoundedTrajectories u :=
    fun u hu hux => h2 d r hd hr u hu ⟨V, hV1, hVp, c, hc, hδR' u hux⟩
  have hw0B : HasLocallyBoundedTrajectories w0 :=
    hδR w0 hw0c (fun x => by simpa using hδRp x)
  let W0 : VectorFields d r := ⟨w0, hw0c, hw0B⟩
  let δ0 : Space d → ℝ := fun x => min (min (η x / 6) (δR x / 3)) 1
  have hδ0c : Continuous δ0 :=
    ((hηc.div_const 6).min (hδRc.div_const 3)).min continuous_const
  have hδ0p : ∀ x, 0 < δ0 x := fun x =>
    lt_min (lt_min (by linarith [hηp x]) (by linarith [hδRp x])) one_pos
  -- invariant
  let good : ℕ → VectorFields d r × (Space d → ℝ) → Prop := fun n p =>
    Continuous p.2 ∧ (∀ x, 0 < p.2 x) ∧ N p.1 (fun x => 3 * p.2 x) ⊆ U ∩ D n
  have good0 : good 0 (W0, δ0) := by
    refine ⟨hδ0c, hδ0p, ?_⟩
    intro u hu
    apply hηs
    intro k hk x
    have h1 := hu k hk x
    have h2 := hw0v k hk x
    have h3 : δ0 x ≤ η x / 6 := (min_le_left _ _).trans (min_le_left _ _)
    calc ‖iteratedFDeriv ℝ k u.val x - iteratedFDeriv ℝ k v.val x‖
        = ‖(iteratedFDeriv ℝ k u.val x - iteratedFDeriv ℝ k w0 x) +
          (iteratedFDeriv ℝ k w0 x - iteratedFDeriv ℝ k v.val x)‖ := by abel_nf
      _ ≤ _ := norm_add_le _ _
      _ < η x := by simp only at h1; linarith
  -- step
  have hstep : ∀ n (p : VectorFields d r × (Space d → ℝ)), ∃ q : VectorFields d r × (Space d → ℝ),
      good n p → (good (n+1) q ∧ q.1 ∈ N p.1 p.2 ∧ ∀ x, q.2 x ≤ p.2 x / 2) := by
    intro n p
    by_cases hp : good n p
    · obtain ⟨hpc, hpp, hps⟩ := hp
      obtain ⟨w1, hw1N, hw1D⟩ := (hDd (n+1)).inter_open_nonempty (N p.1 p.2)
        (hNo _ _ hpc hpp) ⟨p.1, hNmem _ _ hpp⟩
      obtain ⟨ε, hεc, hεp, hεs⟩ := nbhd_basis (N p.1 p.2 ∩ D (n+1))
        ((hNo _ _ hpc hpp).inter (hDo (n+1))) w1 ⟨hw1N, hw1D⟩
      refine ⟨(w1, fun x => min (ε x / 3) (p.2 x / 2)), fun _ => ⟨?_, ?_, ?_⟩⟩
      · refine ⟨(hεc.div_const 3).min (hpc.div_const 2), fun x =>
          lt_min (by linarith [hεp x]) (by linarith [hpp x]), ?_⟩
        intro u hu
        have hu' : u ∈ N p.1 p.2 ∩ D (n+1) := hεs (hNmono _ _ _ (fun x => by
          simp only
          have := min_le_left (ε x / 3) (p.2 x / 2)
          linarith) hu)
        refine ⟨(hps (hNmono _ _ _ (fun x => by linarith [hpp x]) hu'.1)).1, hu'.2⟩
      · exact hw1N
      · intro x; exact min_le_right _ _
    · exact ⟨p, fun h => absurd h hp⟩
  choose step hstepP using hstep
  let seq : ℕ → VectorFields d r × (Space d → ℝ) := fun n =>
    Nat.rec (W0, δ0) (fun n p => step n p) n
  have hseq_succ : ∀ n, seq (n+1) = step n (seq n) := fun n => rfl
  have hgood : ∀ n, good n (seq n) := by
    intro n
    induction n with
    | zero => exact good0
    | succ n ih => rw [hseq_succ]; exact (hstepP n (seq n) ih).1
  -- limit
  obtain ⟨y, hyc, hyb⟩ := whitney_limit (d := d) (r := r) (fun n => (seq n).1.val)
    (fun n => (seq n).1.2.1) (fun n => (seq n).2)
    (fun n x => by rw [hseq_succ]; exact (hstepP n (seq n) (hgood n)).2.2 x)
    (fun x => min_le_right _ _)
    (fun n k hk x => by
      have := (hstepP n (seq n) (hgood n)).2.1 k hk x
      rw [hseq_succ]; exact this.le)
  have hyB : HasLocallyBoundedTrajectories y := by
    apply hδR y hyc
    intro x
    have : ‖iteratedFDeriv ℝ 0 y x - iteratedFDeriv ℝ 0 w0 x‖ ≤ 2 * δ0 x :=
      hyb 0 0 (Nat.zero_le _) x
    rw [← norm_sub_zero_iter y w0 hyc hw0c x] at this
    have h3 : δ0 x ≤ δR x / 3 := (min_le_left _ _).trans (min_le_right _ _)
    linarith [hδRp x]
  let Y : VectorFields d r := ⟨y, hyc, hyB⟩
  have hYn : ∀ n, Y ∈ U ∩ D n := by
    intro n
    apply (hgood n).2.2
    intro k hk x
    have := hyb n k hk x
    have hp := (hgood n).2.1 x
    show ‖iteratedFDeriv ℝ k y x - _‖ < _
    linarith
  exact ⟨Y, (hYn 0).1, Set.mem_iInter.2 fun n => (hYn n).2⟩

end OMA.R_mo_162776_R1
