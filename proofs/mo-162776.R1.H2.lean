import OMAReductions.R_mo_162776_R1

-- Proof of mo-162776.R1.H2: Trapping vector fields have locally bounded forward trajectories.
-- Credit: @huynd2210

open Filter Set Metric Topology
open scoped NNReal

namespace Mo162776H2

open OMA.S_mo_162776

private lemma sublevel_bounded {d : ℕ} {V : Space d → ℝ}
    (hV_prop : Tendsto V (cocompact (Space d)) atTop) (M : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : Space d, V x ≤ M → ‖x‖ ≤ R := by
  have hmem : V ⁻¹' Ioi M ∈ cocompact (Space d) := hV_prop (Ioi_mem_atTop M)
  obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp hmem
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Space d)
  refine ⟨max R 0, le_max_right _ _, fun x hx => ?_⟩
  have hxK : x ∈ K := by
    by_contra hxK
    have : M < V x := hsub hxK
    linarith
  have hdist : ‖x‖ ≤ R := by
    simpa [mem_closedBall, dist_zero_right] using hR hxK
  exact hdist.trans (le_max_left _ _)

private lemma trapping_Icc {d : ℕ} {u : Space d → Space d} {V : Space d → ℝ}
    (hV : ContDiff ℝ 1 V) {C : ℝ}
    (htrap : ∀ x, V x = C → fderiv ℝ V x (u x) < 0)
    {τ : ℝ} (_hτ : 0 < τ) {φ : ℝ → Space d}
    (hφ0 : V (φ 0) ≤ C)
    (hφ : ∀ t ∈ Icc 0 τ, HasDerivWithinAt φ (u (φ t)) (Icc 0 τ) t) :
    ∀ t ∈ Icc 0 τ, V (φ t) ≤ C := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁, hgt⟩ := hnot
  have ht₁_pos : 0 < t₁ := by
    rcases eq_or_lt_of_le ht₁.1 with rfl | hpos
    · linarith
    · exact hpos
  let g : ℝ → ℝ := V ∘ φ
  have hφ_cont : ContinuousOn φ (Icc 0 τ) := HasDerivWithinAt.continuousOn hφ
  have hg_cont : ContinuousOn g (Icc 0 τ) := hV.continuous.comp_continuousOn hφ_cont
  have hsub_t₁ : Icc 0 t₁ ⊆ Icc 0 τ := Icc_subset_Icc_right ht₁.2
  have hg_cont₁ : ContinuousOn g (Icc 0 t₁) := hg_cont.mono hsub_t₁
  let S : Set ℝ := {t ∈ Icc 0 t₁ | g t ≤ C}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht₁.1⟩, hφ0⟩
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun t ht => ht.1.2⟩
  have hS_closed : IsClosed S :=
    hg_cont₁.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set t₀ : ℝ := sSup S
  have ht₀S : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_lt_t₁ : t₀ < t₁ := by
    rcases eq_or_lt_of_le ht₀S.1.2 with heq | hlt
    · have : g t₁ ≤ C := heq ▸ ht₀S.2
      dsimp [g] at this
      linarith
    · exact hlt
  have ht₀_lt_τ : t₀ < τ := lt_of_lt_of_le ht₀_lt_t₁ ht₁.2
  have hgt_after : ∀ t ∈ Ioc t₀ t₁, C < g t := by
    intro t ht
    by_contra hle
    push Not at hle
    have htS : t ∈ S := ⟨⟨ht₀S.1.1.trans ht.1.le, ht.2⟩, hle⟩
    have := le_csSup hS_bdd htS
    linarith [ht.1]
  have hg_eq : g t₀ = C := by
    apply le_antisymm ht₀S.2
    by_contra hlt
    push Not at hlt
    have hcont_at : ContinuousWithinAt g (Icc 0 t₁) t₀ := hg_cont₁ t₀ ht₀S.1
    have hlt_ev : ∀ᶠ t in 𝓝[Icc 0 t₁] t₀, g t < C :=
      hcont_at.eventually (Iio_mem_nhds hlt)
    have hmem_gt : Icc 0 t₁ ∈ 𝓝[>] t₀ :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT ht₀_lt_t₁) (fun t ht => ⟨ht₀S.1.1.trans ht.1.le, ht.2.le⟩)
    have hlt_gt : ∀ᶠ t in 𝓝[>] t₀, g t < C :=
      Filter.Eventually.filter_mono (nhdsWithin_le_iff.mpr hmem_gt) hlt_ev
    have hboth : ∀ᶠ t in 𝓝[>] t₀, g t < C ∧ t ∈ Ioo t₀ t₁ :=
      hlt_gt.and (Ioo_mem_nhdsGT ht₀_lt_t₁)
    obtain ⟨t, ht_lt, ht_oo⟩ := hboth.exists
    have := hgt_after t ⟨ht_oo.1, ht_oo.2.le⟩
    linarith
  have hderiv_Icc : HasDerivWithinAt g (fderiv ℝ V (φ t₀) (u (φ t₀))) (Icc 0 τ) t₀ := by
    have hVf : HasFDerivAt V (fderiv ℝ V (φ t₀)) (φ t₀) :=
      (hV.differentiable_one (φ t₀)).hasFDerivAt
    exact hVf.comp_hasDerivWithinAt t₀ (hφ t₀ ⟨ht₀S.1.1, ht₀_lt_τ.le⟩)
  have hIcc_mem : Icc 0 τ ∈ 𝓝[>] t₀ :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT ht₀_lt_τ) (fun t ht => ⟨ht₀S.1.1.trans ht.1.le, ht.2.le⟩)
  have hderiv_Ioi : HasDerivWithinAt g (fderiv ℝ V (φ t₀) (u (φ t₀))) (Ioi t₀) t₀ :=
    hderiv_Icc.mono_of_mem_nhdsWithin hIcc_mem
  have hneg : fderiv ℝ V (φ t₀) (u (φ t₀)) < 0 := htrap (φ t₀) hg_eq
  have hslope : Tendsto (slope g t₀) (𝓝[>] t₀) (𝓝 (fderiv ℝ V (φ t₀) (u (φ t₀)))) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope.mp hderiv_Ioi)
    simpa [Set.sdiff_singleton_eq_self (Set.self_notMem_Ioi (a := t₀))] using h
  have hneg_ev : ∀ᶠ t in 𝓝[>] t₀, slope g t₀ t < 0 :=
    hslope.eventually (Iio_mem_nhds hneg)
  obtain ⟨t, ht_slope, ht_oo⟩ := (hneg_ev.and (Ioo_mem_nhdsGT ht₀_lt_t₁)).exists
  rw [slope_def_field] at ht_slope
  have hpos_sub : 0 < t - t₀ := sub_pos.mpr ht_oo.1
  have hgt_sub : g t - g t₀ < 0 := by
    have := mul_neg_of_neg_of_pos ht_slope hpos_sub
    rwa [div_mul_cancel₀ _ hpos_sub.ne'] at this
  have := hgt_after t ⟨ht_oo.1, ht_oo.2.le⟩
  linarith

private lemma contDiff_one_bounds {d : ℕ} {u : Space d → Space d}
    (hu : ContDiff ℝ 1 u) (a : ℝ≥0) :
    ∃ L K : ℝ≥0,
      (∀ x ∈ closedBall (0 : Space d) a, ‖u x‖ ≤ L) ∧
      LipschitzOnWith K u (closedBall (0 : Space d) a) := by
  have hcomp : IsCompact (closedBall (0 : Space d) a) := isCompact_closedBall 0 a
  have hne : (closedBall (0 : Space d) a).Nonempty := ⟨0, mem_closedBall_self a.coe_nonneg⟩
  obtain ⟨x₁, _, hx₁⟩ := hcomp.exists_isMaxOn hne hu.continuous.norm.continuousOn
  obtain ⟨x₂, _, hx₂⟩ := hcomp.exists_isMaxOn hne
    (hu.continuous_fderiv one_ne_zero).norm.continuousOn
  let L : ℝ≥0 := ⟨‖u x₁‖, norm_nonneg _⟩
  let K : ℝ≥0 := ⟨‖fderiv ℝ u x₂‖, norm_nonneg _⟩
  refine ⟨L, K, fun x hx => hx₁ hx, ?_⟩
  apply (convex_closedBall (0 : Space d) (a : ℝ)).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
  · intro x _
    exact hu.differentiable_one x
  · intro x hx
    exact_mod_cast hx₂ hx

private lemma global_trajectory_in_sublevel {d : ℕ} {u : Space d → Space d} {V : Space d → ℝ}
    (hu : ContDiff ℝ 1 u) (hV : ContDiff ℝ 1 V)
    (hV_prop : Tendsto V (cocompact (Space d)) atTop)
    {C : ℝ} (htrap : ∀ x, V x = C → fderiv ℝ V x (u x) < 0)
    {x : Space d} (hx : V x ≤ C) :
    ∃ γ : ℝ → Space d, γ 0 = x ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (u (γ t)) (Ici 0) t) ∧
      (∀ t ∈ Ici (0 : ℝ), V (γ t) ≤ C) := by
  obtain ⟨R, hR0, hR⟩ := sublevel_bounded hV_prop C
  let r : ℝ≥0 := ⟨R, hR0⟩
  let a : ℝ≥0 := r + 1
  obtain ⟨L, K, hb, hl⟩ := contDiff_one_bounds hu a
  let τ : ℝ := 1 / ((L : ℝ) + 1)
  have hτ : 0 < τ := by positivity
  have hmul : (L : ℝ) * max (τ - 0) (0 - 0) ≤ (a : ℝ) - r := by
    have hmax : max (τ - 0) (0 - 0) = τ := by
      simp [max_eq_left hτ.le]
    rw [hmax]
    have har : (a : ℝ) - (r : ℝ) = 1 := by
      dsimp [a]
      push_cast
      ring
    rw [har]
    dsimp [τ]
    rw [mul_one_div, div_le_one (by positivity : (0 : ℝ) < (L : ℝ) + 1)]
    linarith
  have hpl : IsPicardLindelof (fun _ => u) (tmin := 0) (tmax := τ)
      ⟨0, ⟨le_rfl, hτ.le⟩⟩ (0 : Space d) a r L K :=
    IsPicardLindelof.of_time_independent hb hl hmul
  obtain ⟨α, hα⟩ := hpl.exists_forall_mem_closedBall_eq_forall_mem_Icc_hasDerivWithinAt
  let y : ℕ → Space d := Nat.rec x (fun _ cur => α cur τ)
  have hy_sub : ∀ k : ℕ, V (y k) ≤ C := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih =>
      have hyk_mem : y k ∈ closedBall (0 : Space d) r := by
        rw [mem_closedBall, dist_zero_right]
        exact hR (y k) ih
      have hαk := hα (y k) hyk_mem
      have hV0 : V (α (y k) 0) ≤ C := by rw [hαk.1]; exact ih
      exact trapping_Icc hV htrap hτ hV0 hαk.2 τ ⟨hτ.le, le_rfl⟩
  have hy_mem (k : ℕ) : y k ∈ closedBall (0 : Space d) r := by
    rw [mem_closedBall, dist_zero_right]
    exact hR (y k) (hy_sub k)
  let γ : ℝ → Space d := fun t => α (y ⌊t / τ⌋₊) (t - (⌊t / τ⌋₊ : ℕ) * τ)
  have hγ_piece (k : ℕ) {s : ℝ} (hs1 : (k : ℝ) * τ ≤ s) (hs2 : s < ((k + 1 : ℕ) : ℝ) * τ) :
      γ s = α (y k) (s - (k : ℝ) * τ) := by
    have hfl : ⌊s / τ⌋₊ = k := by
      rw [Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) hs1) hτ.le)]
      constructor
      · exact (le_div_iff₀ hτ).mpr hs1
      · exact (div_lt_iff₀ hτ).mpr (by simpa [Nat.cast_add, Nat.cast_one] using hs2)
    dsimp [γ]
    rw [hfl]
  have hγ_node (k : ℕ) : γ ((k : ℝ) * τ) = y k := by
    have h := hγ_piece k le_rfl (by
      push_cast
      nlinarith)
    rw [h, sub_self, (hα (y k) (hy_mem k)).1]
  have hγ_zero : γ 0 = x := by
    simpa [y] using hγ_node 0
  have hγ_trap : ∀ t ∈ Ici (0 : ℝ), V (γ t) ≤ C := by
    intro t ht
    set k := ⌊t / τ⌋₊
    have ht_div : 0 ≤ t / τ := div_nonneg ht hτ.le
    have hk_le : (k : ℝ) * τ ≤ t := (le_div_iff₀ hτ).mp (Nat.floor_le ht_div)
    have hk_lt : t < ((k : ℝ) + 1) * τ := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (t / τ))
    have hαk := hα (y k) (hy_mem k)
    have hV0 : V (α (y k) 0) ≤ C := by rw [hαk.1]; exact hy_sub k
    have hs_mem : t - (k : ℝ) * τ ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    exact trapping_Icc hV htrap hτ hV0 hαk.2 (t - (k : ℝ) * τ) hs_mem
  refine ⟨γ, hγ_zero, ?_, hγ_trap⟩
  intro t ht
  set k := ⌊t / τ⌋₊
  have ht_div : 0 ≤ t / τ := div_nonneg ht hτ.le
  have hk_le : (k : ℝ) * τ ≤ t := (le_div_iff₀ hτ).mp (Nat.floor_le ht_div)
  have hk_lt : t < ((k + 1 : ℕ) : ℝ) * τ := by
    have h := (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one (t / τ))
    simpa [Nat.cast_add, Nat.cast_one] using h
  rcases eq_or_lt_of_le hk_le with hkt | hk_lt_t
  · rcases hk_val : k with _ | k'
    · rw [hk_val] at hkt
      have ht0 : t = 0 := by simpa using hkt.symm
      subst ht0
      have hα0 := (hα x (hy_mem 0)).2 0 ⟨le_rfl, hτ.le⟩
      have hIcc_mem : Icc 0 τ ∈ 𝓝[≥] (0 : ℝ) :=
        Filter.mem_of_superset (Ico_mem_nhdsGE hτ) Ico_subset_Icc_self
      have hIci_α : HasDerivWithinAt (α x) (u (α x 0)) (Ici 0) 0 :=
        hα0.mono_of_mem_nhdsWithin hIcc_mem
      have hev : γ =ᶠ[𝓝[≥] (0 : ℝ)] α x := by
        filter_upwards [Ico_mem_nhdsGE hτ] with s hs
        have h := hγ_piece 0 (by simpa using hs.1) (by simpa using hs.2)
        simpa [y] using h
      have hγ0_eq : γ 0 = α x 0 := by rw [hγ_zero, (hα x (hy_mem 0)).1]
      rw [hγ0_eq]
      exact hIci_α.congr_of_eventuallyEq hev hγ0_eq
    · rw [hk_val] at hkt
      have ht_eq : t = ((k' + 1 : ℕ) : ℝ) * τ := hkt.symm
      have hright : HasDerivWithinAt γ (u (γ t)) (Ici t) t := by
        have hαk := (hα (y (k' + 1)) (hy_mem (k' + 1))).2 0 ⟨le_rfl, hτ.le⟩
        have hsub : HasDerivWithinAt (fun s => s - t) 1 (Ici t) t :=
          (hasDerivAt_id t).sub_const t |>.hasDerivWithinAt
        have hmaps : MapsTo (fun s => s - t) (Ico t (((k' + 2 : ℕ) : ℝ) * τ)) (Icc 0 τ) := by
          intro s hs
          refine ⟨by linarith [hs.1], ?_⟩
          have : ((k' + 2 : ℕ) : ℝ) * τ = t + τ := by
            rw [ht_eq]; push_cast; ring
          linarith [hs.2]
        have hcomp : HasDerivWithinAt (fun s => α (y (k' + 1)) (s - t))
            (u (α (y (k' + 1)) 0)) (Ico t (((k' + 2 : ℕ) : ℝ) * τ)) t := by
          have hαk_t : HasDerivWithinAt (α (y (k' + 1))) (u (α (y (k' + 1)) 0)) (Icc 0 τ) (t - t) := by
            simpa [sub_self] using hαk
          have := HasDerivWithinAt.scomp (h := fun s => s - t) t hαk_t
            (hsub.mono Ico_subset_Ici_self) hmaps
          simpa [Function.comp_def, one_smul] using this
        have ht_lt_next : t < ((k' + 2 : ℕ) : ℝ) * τ := by
          rw [ht_eq]; push_cast; nlinarith
        have hIci : HasDerivWithinAt (fun s => α (y (k' + 1)) (s - t))
            (u (α (y (k' + 1)) 0)) (Ici t) t :=
          hcomp.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE ht_lt_next)
        have hev : γ =ᶠ[𝓝[≥] t] (fun s => α (y (k' + 1)) (s - t)) := by
          filter_upwards [Ico_mem_nhdsGE ht_lt_next] with s hs
          have h := hγ_piece (k' + 1) (ht_eq ▸ hs.1) hs.2
          simpa [ht_eq] using h
        have hval : γ t = α (y (k' + 1)) (t - t) := by
          rw [sub_self, ht_eq, hγ_node (k' + 1), (hα (y (k' + 1)) (hy_mem (k' + 1))).1]
        have hu_eq : u (α (y (k' + 1)) 0) = u (γ t) := by
          rw [← sub_self t, ← hval]
        rw [← hu_eq]
        exact hIci.congr_of_eventuallyEq hev hval
      have hleft : HasDerivWithinAt γ (u (γ t)) (Iic t) t := by
        have hαk' := (hα (y k') (hy_mem k')).2 τ ⟨hτ.le, le_rfl⟩
        let t_prev : ℝ := (k' : ℝ) * τ
        have hprev_lt : t_prev < t := by
          dsimp [t_prev]; rw [ht_eq]; push_cast; nlinarith
        have hdiff_eq : t - t_prev = τ := by
          dsimp [t_prev]; rw [ht_eq]; push_cast; ring
        have hsub : HasDerivWithinAt (fun s => s - t_prev) 1 (Icc t_prev t) t :=
          (hasDerivAt_id t).sub_const t_prev |>.hasDerivWithinAt
        have hmaps : MapsTo (fun s => s - t_prev) (Icc t_prev t) (Icc 0 τ) := by
          intro s hs
          exact ⟨by linarith [hs.1], by linarith [hs.2, hdiff_eq]⟩
        have hcomp : HasDerivWithinAt (fun s => α (y k') (s - t_prev))
            (u (α (y k') τ)) (Icc t_prev t) t := by
          have hαk'_t : HasDerivWithinAt (α (y k')) (u (α (y k') τ)) (Icc 0 τ) (t - t_prev) := by
            rwa [hdiff_eq]
          have := hαk'_t.scomp t hsub hmaps
          simpa [Function.comp_def, one_smul] using this
        have hIic : HasDerivWithinAt (fun s => α (y k') (s - t_prev))
            (u (α (y k') τ)) (Iic t) t :=
          hcomp.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hprev_lt)
        have hval : γ t = α (y k') (t - t_prev) := by
          rw [hdiff_eq, ht_eq, hγ_node (k' + 1)]
        have hev : γ =ᶠ[𝓝[≤] t] (fun s => α (y k') (s - t_prev)) := by
          filter_upwards [Icc_mem_nhdsLE hprev_lt] with s hs
          rcases eq_or_lt_of_le hs.2 with rfl | hlt
          · exact hval
          · exact hγ_piece k' hs.1 (ht_eq ▸ hlt)
        have hu_eq : u (α (y k') τ) = u (γ t) := by
          rw [← hdiff_eq, ← hval]
        rw [← hu_eq]
        exact hIic.congr_of_eventuallyEq hev hval
      have hunion : HasDerivWithinAt γ (u (γ t)) (Iic t ∪ Ici t) t :=
        hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      exact hunion.hasDerivWithinAt
  · have hk_lt' : t < (k : ℝ) * τ + τ := by
      simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hk_lt
    have hαk := (hα (y k) (hy_mem k)).2 (t - (k : ℝ) * τ) ⟨by linarith, by linarith⟩
    have hαk_at : HasDerivAt (α (y k)) (u (α (y k) (t - (k : ℝ) * τ))) (t - (k : ℝ) * τ) :=
      hαk.hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))
    have hcomp : HasDerivAt (fun s => α (y k) (s - (k : ℝ) * τ))
        (u (α (y k) (t - (k : ℝ) * τ))) t := by
      have := hαk_at.scomp t ((hasDerivAt_id t).sub_const ((k : ℝ) * τ))
      simpa [Function.comp_def, one_smul] using this
    have hev : γ =ᶠ[𝓝 t] (fun s => α (y k) (s - (k : ℝ) * τ)) := by
      filter_upwards [Ioo_mem_nhds hk_lt_t hk_lt] with s hs
      exact hγ_piece k hs.1.le hs.2
    have hval : γ t = α (y k) (t - (k : ℝ) * τ) := hγ_piece k hk_lt_t.le hk_lt
    rw [hval]
    exact (hcomp.congr_of_eventuallyEq hev).hasDerivWithinAt

end Mo162776H2

theorem OMA.solution : OMA.R_mo_162776_R1.H2 := by
  intro d r _ hr u hu ⟨V, hV, hV_prop, c, hc, htrap⟩
  have hu1 : ContDiff ℝ 1 u := hu.of_le (show (1 : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) by exact_mod_cast hr)
  have hex_n : ∀ x : OMA.S_mo_162776.Space d, ∃ n : ℕ, V x ≤ c n := by
    intro x
    obtain ⟨n, hn⟩ := (hc.eventually (Ici_mem_atTop (V x))).exists
    exact ⟨n, hn⟩
  classical
  let idx : OMA.S_mo_162776.Space d → ℕ := fun x => Nat.find (hex_n x)
  have hidx (x : OMA.S_mo_162776.Space d) : V x ≤ c (idx x) := Nat.find_spec (hex_n x)
  have htraj : ∀ x : OMA.S_mo_162776.Space d,
      ∃ γ : ℝ → OMA.S_mo_162776.Space d, γ 0 = x ∧
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (u (γ t)) (Ici 0) t) ∧
        (∀ t ∈ Ici (0 : ℝ), V (γ t) ≤ c (idx x)) :=
    fun x => Mo162776H2.global_trajectory_in_sublevel hu1 hV hV_prop (htrap (idx x)) (hidx x)
  choose γ hγ0 hγd hγV using htraj
  refine ⟨γ, fun x => ⟨hγ0 x, hγd x⟩, fun K hK => ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun x hx => False.elim hx⟩
  · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hKne hV.continuous.continuousOn
    obtain ⟨N, hN⟩ := (hc.eventually (Ici_mem_atTop (V x₀))).exists
    let Cmax : ℝ := (Finset.range (N + 1)).sup' ⟨0, by simp⟩ c
    obtain ⟨R, _, hR⟩ := Mo162776H2.sublevel_bounded hV_prop Cmax
    refine ⟨R, fun x hx t ht => hR (γ x t) ?_⟩
    have hleN : idx x ≤ N := Nat.find_min' (hex_n x) ((hx₀ hx).trans hN)
    have hc_le : c (idx x) ≤ Cmax :=
      Finset.le_sup' c (Finset.mem_range.mpr (by omega))
    exact (hγV x t ht).trans hc_le
