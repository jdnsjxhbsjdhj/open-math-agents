import OMAStatements.S_mo_436666
import Mathlib

namespace Mo436666Proof

open OMA.S_mo_436666 MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval

private noncomputable abbrev T : ℝ := 2 * Real.pi

private lemma T_pos : 0 < T := by unfold T; positivity

private local instance instFactTPos : Fact (0 < T) := ⟨T_pos⟩

private abbrev S1 := AddCircle T

private noncomputable local instance instMeasS1 : MeasurableSpace S1 := borel S1
private local instance instBorelS1 : BorelSpace S1 := ⟨rfl⟩

private noncomputable def proj (x : ℝ) : S1 := QuotientAddGroup.mk x

private lemma proj_continuous : Continuous proj := continuous_quot_mk

private lemma proj_add (x y : ℝ) : proj (x + y) = proj x + proj y := rfl
private lemma proj_sub (x y : ℝ) : proj (x - y) = proj x - proj y := rfl
private lemma proj_zero : proj 0 = 0 := rfl

private lemma proj_eq_zero_iff (x : ℝ) : proj x = 0 ↔ ∃ k : ℤ, x = (k : ℝ) * T := by
  change QuotientAddGroup.mk x = (0 : S1) ↔ _
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩

private lemma proj_eq_iff (x y : ℝ) : proj x = proj y ↔ ∃ k : ℤ, x - y = (k : ℝ) * T := by
  rw [← sub_eq_zero, ← proj_sub, proj_eq_zero_iff]

private lemma norm_proj_eq_abs {x : ℝ} (hx : |x| ≤ Real.pi) : ‖proj x‖ = |x| := by
  refine (AddCircle.norm_coe_eq_abs_iff (p := T) T_pos.ne').mpr ?_
  rw [abs_of_pos T_pos]; unfold T; linarith

private lemma dist_proj_eq_abs {x y : ℝ} (h : |x - y| ≤ Real.pi) :
    dist (proj x) (proj y) = |x - y| := by
  rw [dist_eq_norm, ← proj_sub, norm_proj_eq_abs h]

private lemma exists_rep_abs_le_pi (u : S1) : ∃ x : ℝ, proj x = u ∧ |x| ≤ Real.pi := by
  rcases QuotientAddGroup.mk_surjective u with ⟨y, rfl⟩
  let k : ℤ := ⌊(y + Real.pi) / T⌋
  refine ⟨y - (k : ℝ) * T, ?_, ?_⟩
  · change proj (y - (k : ℝ) * T) = proj y
    rw [proj_eq_iff]; exact ⟨-k, by push_cast; ring⟩
  · have hT : 0 < T := T_pos
    have h1 : (k : ℝ) ≤ (y + Real.pi) / T := Int.floor_le _
    have h2 : (y + Real.pi) / T < (k : ℝ) + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ hT] at h1
    rw [div_lt_iff₀ hT] at h2
    rw [abs_le]
    unfold T at h1 h2 ⊢
    constructor <;> linarith

private lemma dist_proj_le (x y : ℝ) : dist (proj x) (proj y) ≤ |x - y| := by
  by_cases h : |x - y| ≤ Real.pi
  · rw [dist_proj_eq_abs h]
  · push Not at h
    rcases exists_rep_abs_le_pi (proj (x - y)) with ⟨z, hz, hz_le⟩
    rw [dist_eq_norm, ← proj_sub, ← hz, norm_proj_eq_abs hz_le]
    linarith

/-! ### Metric & topological properties of `S¹ = ℝ / (2πℤ)` -/

private lemma isGeodesic_S1 : IsGeodesicSpace S1 := by
  intro u v
  rcases exists_rep_abs_le_pi (v - u) with ⟨δ, hδ, hδ_le⟩
  have hdist : dist u v = |δ| := by
    rw [dist_eq_norm, norm_sub_rev, ← hδ, norm_proj_eq_abs hδ_le]
  refine ⟨fun t => u + proj (t * δ), by simp [proj_zero], by simp [hδ], ?_⟩
  intro s hs t ht
  have hst : |t - s| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have habs : |(t - s) * δ| ≤ Real.pi := by
    rw [abs_mul]
    calc |t - s| * |δ| ≤ 1 * Real.pi :=
          mul_le_mul hst hδ_le (abs_nonneg _) zero_le_one
      _ = Real.pi := one_mul _
  have hsub : (u + proj (s * δ)) - (u + proj (t * δ)) = -proj ((t - s) * δ) := by
    have : t * δ - s * δ = (t - s) * δ := by ring
    rw [← this, proj_sub]; abel
  rw [dist_eq_norm, hsub, norm_neg, norm_proj_eq_abs habs, abs_mul, hdist]

private lemma isNonBranching_S1 : IsNonBranching S1 := by
  refine ⟨isGeodesic_S1, ?_⟩
  intro z x₀ x₁ x₂ h1 h2
  rcases exists_rep_abs_le_pi (z - x₀) with ⟨a, ha, ha_le⟩
  rcases exists_rep_abs_le_pi (x₁ - z) with ⟨b₁, hb₁, hb₁_le⟩
  rcases exists_rep_abs_le_pi (x₂ - z) with ⟨b₂, hb₂, hb₂_le⟩
  have hda : dist x₀ z = |a| := by
    rw [dist_eq_norm, norm_sub_rev, ← ha, norm_proj_eq_abs ha_le]
  have hdb₁ : dist z x₁ = |b₁| := by
    rw [dist_eq_norm, norm_sub_rev, ← hb₁, norm_proj_eq_abs hb₁_le]
  have hdb₂ : dist z x₂ = |b₂| := by
    rw [dist_eq_norm, norm_sub_rev, ← hb₂, norm_proj_eq_abs hb₂_le]
  have hdx₁ : dist x₀ x₁ = 2 * |a| := by linarith [h1.1, hda]
  have hdx₂ : dist x₀ x₂ = 2 * |a| := by linarith [h2.1, hda]
  have hb₁_abs : |b₁| = |a| := by linarith [h1.1, h1.2, hda, hdb₁]
  have hb₂_abs : |b₂| = |a| := by linarith [h2.1, h2.2, hda, hdb₂]
  have hsum_eq (w : S1) (b : ℝ) (hb : proj b = w - z) (hb_eq : |b| = |a|)
      (hdw : dist x₀ w = 2 * |a|) : b = a := by
    rcases abs_eq_abs.mp hb_eq with rfl | rfl
    · rfl
    · have hw : w = x₀ := by
        have : w - x₀ = (w - z) + (z - x₀) := by abel
        rw [← sub_eq_zero, this, ← hb, ← ha, ← proj_add, neg_add_cancel, proj_zero]
      subst hw; simp only [dist_self] at hdw
      have ha0 : a = 0 := abs_eq_zero.mp (by linarith)
      simp [ha0]
  have h₁ : b₁ = a := hsum_eq x₁ b₁ hb₁ hb₁_abs hdx₁
  have h₂ : b₂ = a := hsum_eq x₂ b₂ hb₂ hb₂_abs hdx₂
  have : x₁ - z = x₂ - z := by rw [← hb₁, ← hb₂, h₁, h₂]
  exact sub_left_inj.mp this

private lemma eVariationOn_ge_edist {M : Type*} [MetricSpace M] {γ : ℝ → M} :
    edist (γ 0) (γ 1) ≤ eVariationOn γ (Icc 0 1) :=
  eVariationOn.edist_le γ (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)

private lemma eVariationOn_of_lipschitz {M : Type*} [MetricSpace M] {γ : ℝ → M} {L : ℝ}
    (hL : 0 ≤ L) (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) ≤ L * |t - s|) :
    eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal L := by
  refine iSup_le ?_
  rintro ⟨n, u, hu_mono, hu_mem⟩
  dsimp only
  have hterm : ∀ i : ℕ,
      edist (γ (u (i + 1))) (γ (u i)) ≤
        ENNReal.ofReal (L * (u (i + 1) - u i)) := by
    intro i
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : u i ≤ u (i + 1) := hu_mono (Nat.le_succ i)
    have hbd := h (u i) (hu_mem i) (u (i + 1)) (hu_mem (i + 1))
    rwa [dist_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hbd
  calc ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (L * (u (i + 1) - u i)) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, L * (u (i + 1) - u i)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro i _
        exact mul_nonneg hL (sub_nonneg.mpr (hu_mono (Nat.le_succ i)))
    _ ≤ ENNReal.ofReal L := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => u i) n]
        have h0 : (0 : ℝ) ≤ u 0 := (hu_mem 0).1
        have h1 : u n ≤ 1 := (hu_mem n).2
        nlinarith

private lemma isLengthSpace_S1 : IsLengthSpace S1 := by
  intro x y
  refine le_antisymm ?_ ?_
  · refine le_iInf fun γ => ?_
    simpa only [γ.2.2.1, γ.2.2.2] using (eVariationOn_ge_edist (γ := γ.1))
  · rcases isGeodesic_S1 x y with ⟨γ, h0, h1, hgeo⟩
    have hcont : ContinuousOn γ (Icc 0 1) := by
      intro t ht
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      by_cases hd : dist x y = 0
      · refine ⟨1, one_pos, fun s hs _ => ?_⟩
        rw [hgeo s hs t ht, hd, mul_zero]; exact hε
      · have hdp : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
        refine ⟨ε / dist x y, div_pos hε hdp, fun s hs hst => ?_⟩
        rw [hgeo s hs t ht]
        rw [Real.dist_eq, abs_sub_comm] at hst
        exact (lt_div_iff₀ hdp).mp hst
    let g : {c : ℝ → S1 // ContinuousOn c (Icc 0 1) ∧ c 0 = x ∧ c 1 = y} :=
      ⟨γ, hcont, h0, h1⟩
    refine le_trans (iInf_le _ g) ?_
    rw [edist_dist]
    exact eVariationOn_of_lipschitz dist_nonneg fun s hs t ht => by
      rw [hgeo s hs t ht, mul_comm]

/-- Local inverse of `proj` on `Metric.ball (proj x₀) 1` into `Metric.ball x₀ 1`. -/
private noncomputable def localLift (x₀ : ℝ) (u : S1) : ℝ :=
  x₀ + Classical.choose (exists_rep_abs_le_pi (u - proj x₀))

private lemma localLift_spec (x₀ : ℝ) (u : S1) :
    proj (localLift x₀ u) = u ∧ |localLift x₀ u - x₀| = dist u (proj x₀) := by
  let δ := Classical.choose (exists_rep_abs_le_pi (u - proj x₀))
  rcases Classical.choose_spec (exists_rep_abs_le_pi (u - proj x₀)) with ⟨hδ, hδ_le⟩
  have hsub : localLift x₀ u - x₀ = δ := by simp [localLift, δ]
  refine ⟨?_, ?_⟩
  · change proj (x₀ + δ) = u; rw [proj_add, hδ, add_sub_cancel]
  · rw [hsub, dist_eq_norm, ← hδ, norm_proj_eq_abs hδ_le]

private lemma localLift_of_close {x₀ y : ℝ} (hy : |y - x₀| < Real.pi) :
    localLift x₀ (proj y) = y := by
  rcases localLift_spec x₀ (proj y) with ⟨hp, hd⟩
  rcases (proj_eq_iff (localLift x₀ (proj y)) y).mp hp with ⟨k, hk⟩
  have hdle : |localLift x₀ (proj y) - x₀| ≤ |y - x₀| := by
    rw [hd]; exact dist_proj_le y x₀
  have hdiff : |(k : ℝ) * T| < T := by
    rw [← hk]
    have h1 : |localLift x₀ (proj y) - y| ≤ |localLift x₀ (proj y) - x₀| + |y - x₀| := by
      have : localLift x₀ (proj y) - y = (localLift x₀ (proj y) - x₀) - (y - x₀) := by ring
      rw [this]; exact abs_sub _ _
    unfold T; linarith
  rw [abs_mul, abs_of_pos T_pos] at hdiff
  have hklt : |(k : ℝ)| < 1 := by nlinarith [T_pos]
  have hk0 : k = 0 := by
    have habs : |k| < 1 := by exact_mod_cast hklt
    rcases abs_lt.mp habs with ⟨h1, h2⟩
    omega
  simp [hk0] at hk; linarith

private lemma continuousOn_localLift (x₀ : ℝ) :
    ContinuousOn (localLift x₀) (Metric.ball (proj x₀) 2) := by
  intro u hu
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have h2pi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hu_lt : dist u (proj x₀) < 2 := hu
  set r : ℝ := min ε (Real.pi - 2)
  have hr : 0 < r := lt_min hε (by linarith)
  refine ⟨r, hr, fun v _ hvu => ?_⟩
  let y := localLift x₀ u
  rcases localLift_spec x₀ u with ⟨hy_proj, hy_abs⟩
  rcases exists_rep_abs_le_pi (v - u) with ⟨η, hη, hη_le⟩
  have hη_abs : |η| = dist v u := by
    rw [dist_eq_norm, ← hη, norm_proj_eq_abs hη_le]
  have hη_lt : |η| < r := by rwa [hη_abs]
  have hyη_proj : proj (y + η) = v := by rw [proj_add, hy_proj, hη, add_sub_cancel]
  have hyη_close : |(y + η) - x₀| < Real.pi := by
    have : |(y + η) - x₀| ≤ |y - x₀| + |η| := by
      have : (y + η) - x₀ = (y - x₀) + η := by ring
      rw [this]; exact abs_add_le _ _
    have hr2 : r ≤ Real.pi - 2 := min_le_right _ _
    linarith
  have hlv : localLift x₀ v = y + η := by
    rw [← hyη_proj]; exact localLift_of_close hyη_close
  rw [hlv, Real.dist_eq]
  have : y + η - y = η := by ring
  rw [this]
  exact lt_of_lt_of_le hη_lt (min_le_left _ _)

private lemma isSemiLocallySimplyConnected_S1 : IsSemiLocallySimplyConnected S1 := by
  intro x
  rcases QuotientAddGroup.mk_surjective x with ⟨x₀, rfl⟩
  refine ⟨Metric.ball (proj x₀) 2, Metric.ball_mem_nhds _ (by norm_num), ?_⟩
  intro γ hγ
  have hlift_cont : Continuous (fun t : I => localLift x₀ (γ t)) :=
    (continuousOn_localLift x₀).comp_continuous γ.continuous hγ
  have hx₀ : localLift x₀ (proj x₀) = x₀ :=
    localLift_of_close (by simp [Real.pi_pos])
  let H : I × I → S1 := fun p =>
    proj ((1 - (p.1 : ℝ)) * localLift x₀ (γ p.2) + (p.1 : ℝ) * x₀)
  have hH_cont : Continuous H := by
    refine proj_continuous.comp ?_
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hlift_cont.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  refine ⟨{
    toFun := H
    continuous_toFun := hH_cont
    map_zero_left := fun t => by
      dsimp [H]; simp [(localLift_spec x₀ (γ t)).1]
    map_one_left := fun t => by dsimp [H]; simp; rfl
    prop' := fun s t ht => by
      have hsrc : γ 0 = proj x₀ := γ.source
      have htgt : γ 1 = proj x₀ := γ.target
      rcases ht with rfl | rfl
      · change H (s, 0) = γ 0
        rw [hsrc]; dsimp [H]; rw [hsrc, hx₀]; congr 1; ring
      · change H (s, 1) = γ 1
        rw [htgt]; dsimp [H]; rw [htgt, hx₀]; congr 1; ring }⟩

private lemma isCoveringMap_proj : IsCoveringMap proj := by
  intro x
  rcases QuotientAddGroup.mk_surjective x with ⟨x₀, rfl⟩
  change IsEvenlyCovered proj (proj x₀) (proj ⁻¹' {proj x₀})
  let F := ↑(proj ⁻¹' ({proj x₀} : Set S1))
  have hdisc : DiscreteTopology F := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro a
    refine ⟨Metric.ball a.1 1, Metric.isOpen_ball, ?_⟩
    ext b; constructor
    · intro hb
      rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at hb
      have hpa : proj a.1 = proj x₀ := a.2
      have hpb : proj b.1 = proj x₀ := b.2
      rcases (proj_eq_iff b.1 a.1).mp (hpb.trans hpa.symm) with ⟨k, hk⟩
      rw [hk, abs_mul, abs_of_pos T_pos] at hb
      have h2T : (2 : ℝ) < T := by unfold T; linarith [Real.pi_gt_three]
      have hk1 : |(k : ℝ)| < 1 := by nlinarith [abs_nonneg (k : ℝ)]
      have hk1z : |k| < 1 := by exact_mod_cast hk1
      rcases abs_lt.mp hk1z with ⟨hl, hr⟩
      have hk0 : k = 0 := by omega
      simp only [hk0, Int.cast_zero, zero_mul] at hk
      exact mem_singleton_iff.mpr (Subtype.ext (sub_eq_zero.mp hk))
    · intro hb
      rw [mem_singleton_iff.mp hb]
      exact Metric.mem_ball_self one_pos
  let U : Set S1 := Metric.ball (proj x₀) 1
  have hU_open : IsOpen U := Metric.isOpen_ball
  let kOf : ℝ → ℤ := fun y => ⌊(y - localLift x₀ (proj y)) / T + (1 / 2 : ℝ)⌋
  have hk_exact : ∀ (y : ℝ) (k : ℤ),
      y - localLift x₀ (proj y) = (k : ℝ) * T → kOf y = k := by
    intro y k hk
    dsimp [kOf]
    rw [hk, mul_div_cancel_right₀ _ T_pos.ne']
    exact Int.floor_eq_iff.mpr ⟨by linarith, by push_cast; linarith⟩
  let fibOf : ℤ → F := fun k =>
    ⟨x₀ + (k : ℝ) * T, by
      change proj (x₀ + (k : ℝ) * T) = proj x₀
      rw [proj_eq_iff]; exact ⟨k, by ring⟩⟩
  have hcont_liftU : Continuous (fun u : U => localLift x₀ u.1) :=
    ((continuousOn_localLift x₀).mono (Metric.ball_subset_ball (by norm_num))).comp_continuous
      continuous_subtype_val fun u => u.2
  have hcont_fib : Continuous (fun y : proj ⁻¹' U => fibOf (kOf y.1)) := by
    rw [continuous_def]
    intro S _
    rw [isOpen_iff_mem_nhds]
    intro y hyS
    have hu_cont : Continuous (fun z : proj ⁻¹' U => (⟨proj z.1, z.2⟩ : U)) :=
      Continuous.subtype_mk (proj_continuous.comp continuous_subtype_val) _
    let g : (proj ⁻¹' U) → ℝ := fun z => (z.1 - localLift x₀ (proj z.1)) / T
    have hg_cont : Continuous g :=
      (continuous_subtype_val.sub (hcont_liftU.comp hu_cont)).div_const T
    have hgy : g y = (kOf y.1 : ℝ) := by
      rcases (proj_eq_iff y.1 (localLift x₀ (proj y.1))).mp
        (localLift_spec x₀ (proj y.1)).1.symm with ⟨k, hk⟩
      rw [hk_exact y.1 k hk]
      dsimp [g]; rw [hk, mul_div_cancel_right₀ _ T_pos.ne']
    have hev : ∀ᶠ z : proj ⁻¹' U in 𝓝 y, |g z - (kOf y.1 : ℝ)| < (1 / 4 : ℝ) := by
      have hm := hg_cont.continuousAt.tendsto
        (Metric.ball_mem_nhds (g y) (by norm_num : (0 : ℝ) < 1 / 4))
      filter_upwards [hm] with z hz
      rw [hgy] at hz
      simpa [Metric.mem_ball, Real.dist_eq] using hz
    filter_upwards [hev] with z hz
    have hkz : kOf z.1 = kOf y.1 := by
      change ⌊g z + (1 / 2 : ℝ)⌋ = kOf y.1
      rw [abs_lt] at hz
      exact Int.floor_eq_iff.mpr ⟨by linarith, by push_cast; linarith⟩
    change fibOf (kOf z.1) ∈ S; rwa [hkz]
  let invVal : S1 × F → ℝ := fun p => localLift x₀ p.1 + (p.2.1 - x₀)
  have hinv_mem : ∀ u ∈ U, ∀ d : F, invVal (u, d) ∈ proj ⁻¹' U := by
    intro u hu d
    have hpd : proj d.1 = proj x₀ := d.2
    rcases (proj_eq_iff d.1 x₀).mp hpd with ⟨k, hk⟩
    change dist (proj (localLift x₀ u + (d.1 - x₀))) (proj x₀) < 1
    rw [hk, proj_add, (localLift_spec x₀ u).1,
      (proj_eq_zero_iff _).mpr ⟨k, rfl⟩, add_zero]
    exact hu
  have : DiscreteTopology F := hdisc
  exact IsEvenlyCovered.of_trivialization
    (t := { toOpenPartialHomeomorph :=
        { toFun := fun y => (proj y, fibOf (kOf y))
          invFun := invVal
          source := proj ⁻¹' U
          target := U ×ˢ univ
          map_source' := fun _ hy => ⟨hy, mem_univ _⟩
          map_target' := fun p hp => hinv_mem p.1 hp.1 p.2
          left_inv' := fun y _ => by
            rcases (proj_eq_iff y (localLift x₀ (proj y))).mp
              (localLift_spec x₀ (proj y)).1.symm with ⟨k, hk⟩
            dsimp [invVal, fibOf]; rw [hk_exact y k hk]; linarith
          right_inv' := fun p _ => by
            rcases p with ⟨u, d⟩
            have hpd : proj d.1 = proj x₀ := d.2
            rcases (proj_eq_iff d.1 x₀).mp hpd with ⟨k, hk⟩
            have hproj : proj (invVal (u, d)) = u := by
              dsimp [invVal]
              rw [hk, proj_add, (localLift_spec x₀ u).1,
                (proj_eq_zero_iff _).mpr ⟨k, rfl⟩, add_zero]
            refine Prod.ext hproj ?_
            have hkv : kOf (invVal (u, d)) = k := by
              refine hk_exact (invVal (u, d)) k ?_
              rw [hproj]; dsimp [invVal]; linarith
            apply Subtype.ext
            rw [hkv]; dsimp [fibOf]; linarith
          open_source := hU_open.preimage proj_continuous
          open_target := hU_open.prod isOpen_univ
          continuousOn_toFun := by
            rw [continuousOn_iff_continuous_domRestrict]
            exact (proj_continuous.comp continuous_subtype_val).prodMk hcont_fib
          continuousOn_invFun := by
            rw [continuousOn_iff_continuous_domRestrict]
            have h1 : Continuous (fun q : ↑(U ×ˢ (univ : Set F)) => localLift x₀ q.1.1) :=
              hcont_liftU.comp
                (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) fun q => q.2.1)
            have h2 : Continuous (fun q : ↑(U ×ˢ (univ : Set F)) => q.1.2.1 - x₀) :=
              (continuous_subtype_val.comp
                (continuous_snd.comp continuous_subtype_val)).sub continuous_const
            exact h1.add h2 }
            baseSet := U
            open_baseSet := hU_open
            source_eq := rfl
            target_eq := rfl
            proj_toFun := fun _ _ => rfl })
    (Metric.mem_ball_self one_pos)

private lemma isUniversalCovering_proj : IsUniversalCovering proj :=
  ⟨inferInstance, inferInstance, inferInstance, isCoveringMap_proj⟩

private lemma isLiftedMetric_proj : IsLiftedMetric proj := by
  intro x y
  refine le_antisymm ?_ ?_
  · refine le_iInf fun γ => ?_
    have huc : UniformContinuousOn γ.1 (Icc 0 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous γ.2.1
    rw [Metric.uniformContinuousOn_iff] at huc
    rcases huc Real.pi Real.pi_pos with ⟨δ, hδ, hclose⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hn_pos : 0 < n := by
      have : (0 : ℝ) < (n : ℝ) := lt_trans (one_div_pos.mpr hδ) hn
      exact_mod_cast this
    have hstep : (1 : ℝ) / (n : ℝ) < δ := by
      have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      rw [div_lt_iff₀ hnr]
      linarith [(div_lt_iff₀ hδ).mp hn]
    let u : ℕ → ℝ := fun i => min ((i : ℝ) / (n : ℝ)) 1
    have hu_mono : Monotone u := fun i j hij =>
      min_le_min_right 1 (div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg n))
    have hu_mem : ∀ i : ℕ, u i ∈ Icc (0 : ℝ) 1 := fun i =>
      ⟨le_min (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one, min_le_right _ _⟩
    have hu_lt : ∀ i ≤ n, u i = (i : ℝ) / (n : ℝ) := fun i hi =>
      min_eq_left ((div_le_one (by exact_mod_cast hn_pos)).mpr (by exact_mod_cast hi))
    have hvar : ∑ i ∈ Finset.range n,
        edist (proj (γ.1 (u (i + 1)))) (proj (γ.1 (u i))) ≤
        eVariationOn (proj ∘ γ.1) (Icc 0 1) :=
      le_iSup (fun p : ℕ × {v : ℕ → ℝ // Monotone v ∧ ∀ i, v i ∈ Icc 0 1} =>
        ∑ i ∈ Finset.range p.1,
          edist ((proj ∘ γ.1) (p.2.1 (i + 1))) ((proj ∘ γ.1) (p.2.1 i)))
        ⟨n, ⟨u, hu_mono, hu_mem⟩⟩
    have hseg : ∀ i ∈ Finset.range n,
        edist (proj (γ.1 (u (i + 1)))) (proj (γ.1 (u i))) =
          ENNReal.ofReal |γ.1 (u (i + 1)) - γ.1 (u i)| := by
      intro i hi
      have hin : i < n := Finset.mem_range.mp hi
      have hdu : dist (u (i + 1)) (u i) < δ := by
        rw [Real.dist_eq, hu_lt (i + 1) hin, hu_lt i hin.le]
        have : ((i + 1 : ℕ) : ℝ) / (n : ℝ) - (i : ℝ) / (n : ℝ) = (1 : ℝ) / (n : ℝ) := by
          push_cast; ring
        rw [this, abs_of_pos (by positivity)]; exact hstep
      have hγd : |γ.1 (u (i + 1)) - γ.1 (u i)| ≤ Real.pi :=
        le_of_lt (by simpa [Real.dist_eq] using hclose _ (hu_mem _) _ (hu_mem _) hdu)
      rw [edist_dist, dist_proj_eq_abs hγd]
    have htel : |y - x| ≤ ∑ i ∈ Finset.range n, |γ.1 (u (i + 1)) - γ.1 (u i)| := by
      have hu0 : γ.1 (u 0) = x := by
        rw [hu_lt 0 (Nat.zero_le n)]; simpa using γ.2.2.1
      have hul : γ.1 (u n) = y := by
        rw [hu_lt n le_rfl, div_self (by exact_mod_cast hn_pos.ne'), γ.2.2.2]
      have hsum := Finset.sum_range_sub (fun i => γ.1 (u i)) n
      rw [hu0, hul] at hsum
      rw [← hsum]
      exact Finset.abs_sum_le_sum_abs _ _
    refine le_trans ?_ hvar
    rw [Finset.sum_congr rfl hseg,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _),
      edist_dist, Real.dist_eq, abs_sub_comm]
    exact ENNReal.ofReal_le_ofReal htel
  · let γ : ℝ → ℝ := fun t => (1 - t) * x + t * y
    have hcont : ContinuousOn γ (Icc 0 1) := by dsimp [γ]; fun_prop
    let g : {c : ℝ → ℝ // ContinuousOn c (Icc 0 1) ∧ c 0 = x ∧ c 1 = y} :=
      ⟨γ, hcont, by simp [γ], by simp [γ]⟩
    refine le_trans (iInf_le _ g) ?_
    rw [edist_dist, Real.dist_eq, abs_sub_comm]
    refine eVariationOn_of_lipschitz (abs_nonneg (y - x)) fun s _ t _ => ?_
    refine le_trans (dist_proj_le (γ s) (γ t)) ?_
    have : γ s - γ t = -(t - s) * (y - x) := by dsimp [γ]; ring
    rw [this, abs_mul, abs_neg, mul_comm]

/-! ### Base measure `m = δ₀` on `S¹` and lifted measure `m̂ = ∑_{k ∈ ℤ} δ_{2πk}` on `ℝ` -/

private noncomputable def mBase : Measure S1 := Measure.dirac 0

private noncomputable def mLift : Measure ℝ :=
  Measure.sum fun k : ℤ => Measure.dirac ((k : ℝ) * T)

private lemma isLocallyFinite_mLift : IsLocallyFiniteMeasure mLift := by
  refine ⟨fun x => ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩⟩
  dsimp [mLift]
  rw [Measure.sum_apply _ Metric.isOpen_ball.measurableSet]
  have hsub : ∀ k : ℤ, (k : ℝ) * T ∈ Metric.ball x 1 → k = ⌊(x + 1) / T⌋ := by
    intro k hk
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hk
    symm; refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · rw [le_div_iff₀ T_pos]; linarith
    · rw [div_lt_iff₀ T_pos]
      have h2 : (2 : ℝ) < T := by unfold T; linarith [Real.pi_gt_three]
      linarith
  let k₀ : ℤ := ⌊(x + 1) / T⌋
  have hzero : ∀ k : ℤ, k ≠ k₀ →
      Measure.dirac ((k : ℝ) * T) (Metric.ball x 1) = 0 := by
    intro k hk
    rw [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet]
    have hnot : (k : ℝ) * T ∉ Metric.ball x 1 := fun hm => hk (hsub k hm)
    simp [hnot]
  rw [tsum_eq_single k₀ hzero, Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet]
  by_cases h : (k₀ : ℝ) * T ∈ Metric.ball x 1 <;> simp [h]

private lemma isLiftedMeasure_mLift : IsLiftedMeasure proj mBase mLift := by
  intro E hE hPE hiso
  dsimp [mLift, mBase]
  rw [Measure.sum_apply _ hE, Measure.dirac_apply' _ hPE]
  have hinj : InjOn proj E := by
    intro a ha b hb hab
    have := hiso a ha b hb
    rw [hab, dist_self] at this
    exact dist_eq_zero.mp this.symm
  by_cases hex : ∃ k : ℤ, (k : ℝ) * T ∈ E
  · rcases hex with ⟨k₀, hk₀⟩
    have h0mem : (0 : S1) ∈ proj '' E :=
      ⟨(k₀ : ℝ) * T, hk₀, (proj_eq_zero_iff _).mpr ⟨k₀, rfl⟩⟩
    have huniq : ∀ k : ℤ, k ≠ k₀ → Measure.dirac ((k : ℝ) * T) E = 0 := by
      intro k hk
      rw [Measure.dirac_apply' _ hE]
      have hnot : (k : ℝ) * T ∉ E := by
        intro hmem
        have hp : proj ((k : ℝ) * T) = proj ((k₀ : ℝ) * T) := by
          rw [(proj_eq_zero_iff _).mpr ⟨k, rfl⟩, (proj_eq_zero_iff _).mpr ⟨k₀, rfl⟩]
        have heq := hinj hmem hk₀ hp
        have : (k : ℝ) = (k₀ : ℝ) := mul_right_cancel₀ T_pos.ne' heq
        exact hk (by exact_mod_cast this)
      simp [hnot]
    rw [tsum_eq_single k₀ huniq, Measure.dirac_apply' _ hE]
    simp [hk₀, h0mem]
  · push Not at hex
    have h0not : (0 : S1) ∉ proj '' E := by
      rintro ⟨y, hy, hpy⟩
      rcases (proj_eq_zero_iff y).mp hpy with ⟨k, rfl⟩
      exact hex k hy
    have hall : ∀ k : ℤ, Measure.dirac ((k : ℝ) * T) E = 0 := fun k => by
      rw [Measure.dirac_apply' _ hE]; simp [hex k]
    simp [hall, h0not]

/-! ### Verification of `CD*_loc(1, 2)` on `(S¹, d, δ₀)` -/

private lemma eq_dirac_of_prob_ac {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {x₀ : M} {ν : Measure M} [IsProbabilityMeasure ν]
    (hac : ν.AbsolutelyContinuous (Measure.dirac x₀)) :
    ν = Measure.dirac x₀ := by
  have hcompl : ν ({x₀}ᶜ) = 0 :=
    hac (by rw [Measure.dirac_apply' _ (isClosed_singleton.measurableSet.compl)]; simp)
  have hx₀ : ν {x₀} = 1 := by
    have huniv : ν univ = 1 := measure_univ
    rw [← union_compl_self ({x₀} : Set M),
      measure_union disjoint_compl_right isClosed_singleton.measurableSet.compl,
      hcompl, add_zero] at huniv
    exact huniv
  ext A hA
  rw [Measure.dirac_apply' _ hA]
  by_cases h : x₀ ∈ A
  · have hle1 : ν A ≤ 1 := by rw [← measure_univ (μ := ν)]; exact measure_mono (subset_univ _)
    have hge1 : 1 ≤ ν A := by rw [← hx₀]; exact measure_mono (singleton_subset_iff.mpr h)
    simp [h, le_antisymm hle1 hge1]
  · have hsub : A ⊆ {x₀}ᶜ := fun y hy hyx => h (by simpa [mem_singleton_iff.mp hyx] using hy)
    have h0 : ν A = 0 := measure_mono_null hsub hcompl
    simp [h, h0]

private lemma measureSupport_dirac_subset {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] (x₀ : M) :
    measureSupport (Measure.dirac x₀) ⊆ {x₀} := by
  intro y hy
  by_contra hne
  have hpos : 0 < dist y x₀ := dist_pos.mpr hne
  have h0 : Measure.dirac x₀ (Metric.ball y (dist y x₀)) = 0 := by
    rw [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet]
    have : x₀ ∉ Metric.ball y (dist y x₀) := by simp [dist_comm]
    simp [this]
  exact hy _ (Metric.ball_mem_nhds y hpos) h0

private lemma inPInfty_dirac_self {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] (x₀ : M) :
    InPInfty (Measure.dirac x₀) (Measure.dirac x₀) :=
  ⟨Measure.dirac.isProbabilityMeasure, Measure.AbsolutelyContinuous.rfl,
    (Bornology.isBounded_singleton (x := x₀)).subset (measureSupport_dirac_subset x₀)⟩

private lemma coupling_prod {M : Type*} [MeasurableSpace M]
    (μ ν : Measure M) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsCoupling μ ν (μ.prod ν) :=
  ⟨inferInstance, by simp, by simp⟩

private lemma wassersteinDist_nonneg {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (μ ν : Measure M) : 0 ≤ wassersteinDist μ ν :=
  Real.iInf_nonneg fun _ => Real.sqrt_nonneg _

private lemma wassersteinDist_dirac_self {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] (a : M) :
    wassersteinDist (Measure.dirac a) (Measure.dirac a) = 0 := by
  refine le_antisymm ?_ (wassersteinDist_nonneg _ _)
  let q₀ : Measure (M × M) := (Measure.dirac a).prod (Measure.dirac a)
  have hq₀ : IsCoupling (Measure.dirac a) (Measure.dirac a) q₀ :=
    coupling_prod (Measure.dirac a) (Measure.dirac a)
  have hcost : (∫⁻ p : M × M, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂q₀) = 0 := by
    change (∫⁻ p : M × M, _ ∂(Measure.dirac a).prod (Measure.dirac a)) = 0
    rw [Measure.dirac_prod_dirac, lintegral_dirac]; simp
  refine le_trans (ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.sqrt_nonneg _⟩ ⟨q₀, hq₀⟩) ?_
  rw [hcost]; simp

private lemma satisfiesCDStarLoc_mBase : SatisfiesCDStarLoc mBase 1 2 := by
  intro x
  refine ⟨univ, univ_mem, ?_⟩
  intro ν₀ ν₁ hν₀ hν₁ _ _
  have : IsProbabilityMeasure ν₀ := hν₀.1
  have : IsProbabilityMeasure ν₁ := hν₁.1
  have h0 : ν₀ = Measure.dirac (0 : S1) := eq_dirac_of_prob_ac hν₀.2.1
  have h1 : ν₁ = Measure.dirac (0 : S1) := eq_dirac_of_prob_ac hν₁.2.1
  subst h0; subst h1
  let q : Measure (S1 × S1) := Measure.dirac ((0 : S1), (0 : S1))
  have hq_prod : (Measure.dirac (0 : S1)).prod (Measure.dirac (0 : S1)) = q :=
    Measure.dirac_prod_dirac
  have hq_coup : IsCoupling (Measure.dirac 0) (Measure.dirac 0) q := by
    rw [← hq_prod]; exact coupling_prod (Measure.dirac 0) (Measure.dirac 0)
  have hq_cost : (∫⁻ p : S1 × S1, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂q) = 0 := by
    dsimp [q]; rw [lintegral_dirac]; simp
  have hq_opt : IsOptimalCoupling (Measure.dirac 0) (Measure.dirac 0) q :=
    ⟨hq_coup, by rw [hq_cost]; exact ENNReal.zero_lt_top,
      by rw [hq_cost, wassersteinDist_dirac_self]; simp⟩
  refine ⟨q, fun _ => Measure.dirac 0, hq_opt,
    fun _ _ => inPInfty_dirac_self 0, rfl, rfl,
    fun s _ t _ => by simp [wassersteinDist_dirac_self], ?_⟩
  intro t ht N' hN'
  change (∫⁻ p : S1 × S1, _ ∂Measure.dirac (0, 0)) ≤ _
  rw [lintegral_dirac]
  have hprobBase : IsProbabilityMeasure mBase := by dsimp [mBase]; infer_instance
  have hrn : (mBase.rnDeriv mBase) 0 = 1 := by
    have hae : mBase.rnDeriv mBase =ᵐ[mBase] 1 := Measure.rnDeriv_self mBase
    have hnull : Measure.dirac (0 : S1) {y : S1 | mBase.rnDeriv mBase y ≠ 1} = 0 := hae
    by_contra hne
    have hmeas1 : MeasurableSet {y : S1 | mBase.rnDeriv mBase y ≠ 1} :=
      (Measure.measurable_rnDeriv mBase mBase) (measurableSet_singleton 1).compl
    rw [Measure.dirac_apply' _ hmeas1] at hnull
    have : (0 : S1) ∈ {y : S1 | mBase.rnDeriv mBase y ≠ 1} := hne
    simp [this] at hnull
  have hsig (s : ℝ) : sigmaCoeff 1 N' s 0 = ENNReal.ofReal s := by
    have hlt : ¬ (N' * Real.pi ^ 2 ≤ 1 * (0 : ℝ) ^ 2) := by
      have : 0 < N' * Real.pi ^ 2 := mul_pos (by linarith) (sq_pos_of_pos Real.pi_pos)
      linarith
    rw [sigmaCoeff, if_neg hlt]; simp [frakS]
  have hlhs :
      sigmaCoeff 1 N' (1 - t) (dist (0 : S1) 0) * (mBase.rnDeriv mBase 0) ^ (-1 / N') +
        sigmaCoeff 1 N' t (dist (0 : S1) 0) * (mBase.rnDeriv mBase 0) ^ (-1 / N') = 1 := by
    rw [dist_self, hsig (1 - t), hsig t, hrn,
      ENNReal.one_rpow, mul_one, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]
  have hrhs :
      (∫⁻ y in {y : S1 | mBase.rnDeriv mBase y ≠ 0},
        (mBase.rnDeriv mBase y) ^ (1 - 1 / N') ∂mBase) = 1 := by
    have hmeas : MeasurableSet {y : S1 | mBase.rnDeriv mBase y ≠ 0} :=
      (Measure.measurable_rnDeriv mBase mBase) (measurableSet_singleton 0).compl
    have hmem : (0 : S1) ∈ {y : S1 | mBase.rnDeriv mBase y ≠ 0} := by
      change mBase.rnDeriv mBase 0 ≠ 0; rw [hrn]; exact one_ne_zero
    rw [← lintegral_indicator hmeas]
    change (∫⁻ y, _ ∂Measure.dirac 0) = 1
    rw [lintegral_dirac]
    simp [hmem, hrn]
  change sigmaCoeff 1 N' (1 - t) (dist (0 : S1) 0) * (mBase.rnDeriv mBase 0) ^ (-1 / N') +
      sigmaCoeff 1 N' t (dist (0 : S1) 0) * (mBase.rnDeriv mBase 0) ^ (-1 / N') ≤
    ∫⁻ y in {y : S1 | mBase.rnDeriv mBase y ≠ 0},
      (mBase.rnDeriv mBase y) ^ (1 - 1 / N') ∂mBase
  rw [hlhs, hrhs]

/-! ### Refutation of `IsPInftyGeodesicSpace mLift` on the universal cover `ℝ` -/

private lemma inPInfty_mLift_lattice (k : ℤ) :
    InPInfty mLift (Measure.dirac ((k : ℝ) * T)) := by
  refine ⟨Measure.dirac.isProbabilityMeasure, ?_,
    (Bornology.isBounded_singleton (x := (k : ℝ) * T)).subset (measureSupport_dirac_subset _)⟩
  intro A h0
  rcases exists_measurable_superset_of_null h0 with ⟨B, hAB, hBm, hB0⟩
  dsimp [mLift] at hB0
  rw [Measure.sum_apply _ hBm] at hB0
  have hkB : Measure.dirac ((k : ℝ) * T) B = 0 :=
    le_antisymm ((ENNReal.le_tsum k).trans hB0.le) bot_le
  exact measure_mono_null hAB hkB

private lemma lintegral_coupling_dirac_left (a : ℝ) (η : Measure ℝ)
    (q : Measure (ℝ × ℝ)) (hq : IsCoupling (Measure.dirac a) η q) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂q) =
      ∫⁻ y : ℝ, ENNReal.ofReal ((a - y) ^ 2) ∂η := by
  have hfst_ae : ∀ᵐ p : ℝ × ℝ ∂q, p.1 = a := by
    have hcompl : q (Prod.fst ⁻¹' ({a} : Set ℝ)ᶜ) = 0 := by
      rw [← Measure.map_apply measurable_fst isClosed_singleton.measurableSet.compl, hq.2.1,
        Measure.dirac_apply' _ isClosed_singleton.measurableSet.compl]
      simp
    exact hcompl
  have hcongr :
      (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂q) =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((a - p.2) ^ 2) ∂q := by
    refine lintegral_congr_ae ?_
    filter_upwards [hfst_ae] with p hp
    rw [hp, Real.dist_eq, sq_abs]
  rw [hcongr]
  have hmeas : Measurable (fun y : ℝ => ENNReal.ofReal ((a - y) ^ 2)) := by fun_prop
  rw [← hq.2.2, lintegral_map hmeas measurable_snd]

private lemma lintegral_coupling_dirac_right (b : ℝ) (η : Measure ℝ)
    (q : Measure (ℝ × ℝ)) (hq : IsCoupling η (Measure.dirac b) q) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂q) =
      ∫⁻ x : ℝ, ENNReal.ofReal ((x - b) ^ 2) ∂η := by
  have hsnd_ae : ∀ᵐ p : ℝ × ℝ ∂q, p.2 = b := by
    have hcompl : q (Prod.snd ⁻¹' ({b} : Set ℝ)ᶜ) = 0 := by
      rw [← Measure.map_apply measurable_snd isClosed_singleton.measurableSet.compl, hq.2.2,
        Measure.dirac_apply' _ isClosed_singleton.measurableSet.compl]
      simp
    exact hcompl
  have hcongr :
      (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂q) =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((p.1 - b) ^ 2) ∂q := by
    refine lintegral_congr_ae ?_
    filter_upwards [hsnd_ae] with p hp
    rw [hp, Real.dist_eq, sq_abs]
  rw [hcongr]
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal ((x - b) ^ 2)) := by fun_prop
  rw [← hq.2.1, lintegral_map hmeas measurable_fst]

private lemma wassersteinDist_dirac_left (a : ℝ) (η : Measure ℝ) [IsProbabilityMeasure η] :
    wassersteinDist (Measure.dirac a) η =
      Real.sqrt (∫⁻ y : ℝ, ENNReal.ofReal ((a - y) ^ 2) ∂η).toReal := by
  have : Nonempty {q : Measure (ℝ × ℝ) // IsCoupling (Measure.dirac a) η q} :=
    ⟨⟨(Measure.dirac a).prod η, coupling_prod (Measure.dirac a) η⟩⟩
  unfold wassersteinDist
  have hconst : ∀ q : {q : Measure (ℝ × ℝ) // IsCoupling (Measure.dirac a) η q},
      Real.sqrt (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂q.1).toReal =
        Real.sqrt (∫⁻ y : ℝ, ENNReal.ofReal ((a - y) ^ 2) ∂η).toReal := fun q => by
    rw [lintegral_coupling_dirac_left a η q.1 q.2]
  simp_rw [hconst, ciInf_const]

private lemma wassersteinDist_dirac_right (b : ℝ) (η : Measure ℝ) [IsProbabilityMeasure η] :
    wassersteinDist η (Measure.dirac b) =
      Real.sqrt (∫⁻ x : ℝ, ENNReal.ofReal ((x - b) ^ 2) ∂η).toReal := by
  have : Nonempty {q : Measure (ℝ × ℝ) // IsCoupling η (Measure.dirac b) q} :=
    ⟨⟨η.prod (Measure.dirac b), coupling_prod η (Measure.dirac b)⟩⟩
  unfold wassersteinDist
  have hconst : ∀ q : {q : Measure (ℝ × ℝ) // IsCoupling η (Measure.dirac b) q},
      Real.sqrt (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂q.1).toReal =
        Real.sqrt (∫⁻ x : ℝ, ENNReal.ofReal ((x - b) ^ 2) ∂η).toReal := fun q => by
    rw [lintegral_coupling_dirac_right b η q.1 q.2]
  simp_rw [hconst, ciInf_const]

private lemma lintegral_sq_lt_top_of_inPInfty (c : ℝ) {η : Measure ℝ}
    (hη : InPInfty mLift η) :
    (∫⁻ x : ℝ, ENNReal.ofReal ((x - c) ^ 2) ∂η) < ⊤ := by
  have : IsProbabilityMeasure η := hη.1
  rcases hη.2.2.exists_norm_le with ⟨R, hR⟩
  let B : Set ℝ := Metric.closedBall 0 (max R 0)
  have hsupp_sub : measureSupport η ⊆ B := fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR x hx).trans (le_max_left R 0)
  have hcompl_zero : η Bᶜ = 0 := by
    let S : Set (ℚ × ℚ) := {qr | η (Metric.ball (qr.1 : ℝ) (qr.2 : ℝ)) = 0}
    have hsub : Bᶜ ⊆ ⋃ qr ∈ S, Metric.ball (qr.1 : ℝ) (qr.2 : ℝ) := by
      intro x hx
      have hns : x ∉ measureSupport η := fun hs => hx (hsupp_sub hs)
      dsimp [measureSupport] at hns
      push Not at hns
      rcases hns with ⟨V, hV, hV0⟩
      rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hεV⟩
      rcases exists_rat_btwn (half_pos hε) with ⟨r, hr0, hrε⟩
      have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
      rcases exists_rat_btwn (show x - (r : ℝ) < x + (r : ℝ) by linarith) with ⟨q, hq1, hq2⟩
      have hx_mem : x ∈ Metric.ball (q : ℝ) (r : ℝ) := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      have hball_sub : Metric.ball (q : ℝ) (r : ℝ) ⊆ V := fun y hy => by
        refine hεV ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy ⊢
        constructor <;> linarith
      exact mem_biUnion (show (q, r) ∈ S from measure_mono_null hball_sub hV0) hx_mem
    refine measure_mono_null hsub ?_
    exact (measure_biUnion_null_iff (Set.to_countable S)).mpr fun qr hqr => hqr
  set M : ℝ := (max R 0 + |c|) ^ 2
  have hae : ∀ᵐ x : ℝ ∂η, ENNReal.ofReal ((x - c) ^ 2) ≤ ENNReal.ofReal M := by
    have hBae : ∀ᵐ x : ℝ ∂η, x ∈ B := hcompl_zero
    filter_upwards [hBae] with x hx
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
    have h1 : |x - c| ≤ max R 0 + |c| :=
      (abs_sub x c).trans (add_le_add hx le_rfl)
    have h2 : |x - c| ^ 2 ≤ (max R 0 + |c|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs] at h2
  calc (∫⁻ x : ℝ, ENNReal.ofReal ((x - c) ^ 2) ∂η)
      ≤ ∫⁻ _ : ℝ, ENNReal.ofReal M ∂η := lintegral_mono_ae hae
    _ = ENNReal.ofReal M := by simp
    _ < ⊤ := ENNReal.ofReal_lt_top

private lemma not_isPInftyGeodesicSpace_mLift : ¬ IsPInftyGeodesicSpace mLift := by
  intro hgeo
  have h0 : InPInfty mLift (Measure.dirac 0) := by
    simpa using inPInfty_mLift_lattice 0
  have h1 : InPInfty mLift (Measure.dirac T) := by
    simpa using inPInfty_mLift_lattice 1
  rcases hgeo (Measure.dirac 0) (Measure.dirac T) h0 h1 with
    ⟨Γ, hΓ_mem, hΓ0, hΓ1, hΓ_geo⟩
  have hhalf_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let η : Measure ℝ := Γ (1 / 2)
  have hη : InPInfty mLift η := hΓ_mem (1 / 2) hhalf_mem
  have : IsProbabilityMeasure η := hη.1
  have hd01 : wassersteinDist (Measure.dirac 0) (Measure.dirac T) = T := by
    rw [wassersteinDist_dirac_left, lintegral_dirac]
    have hsq : ((0 : ℝ) - T) ^ 2 = T ^ 2 := by ring
    rw [hsq, ENNReal.toReal_ofReal (sq_nonneg T), Real.sqrt_sq T_pos.le]
  have hd0η : wassersteinDist (Measure.dirac 0) η = Real.pi := by
    have := hΓ_geo 0 (left_mem_Icc.mpr zero_le_one) (1 / 2) hhalf_mem
    rw [hΓ0, hΓ1, hd01] at this
    change wassersteinDist (Measure.dirac 0) η = _ at this
    rw [this, show |(1 / 2 : ℝ) - 0| = 1 / 2 by norm_num]; unfold T; ring
  have hdη1 : wassersteinDist η (Measure.dirac T) = Real.pi := by
    have := hΓ_geo (1 / 2) hhalf_mem 1 (right_mem_Icc.mpr zero_le_one)
    rw [hΓ0, hΓ1, hd01] at this
    change wassersteinDist η (Measure.dirac T) = _ at this
    rw [this, show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num]; unfold T; ring
  have hfin0 : (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂η) < ⊤ := by
    simpa using lintegral_sq_lt_top_of_inPInfty 0 hη
  have hfin1 : (∫⁻ x : ℝ, ENNReal.ofReal ((x - T) ^ 2) ∂η) < ⊤ :=
    lintegral_sq_lt_top_of_inPInfty T hη
  have hint0 : (∫⁻ x : ℝ, ENNReal.ofReal (x ^ 2) ∂η) = ENNReal.ofReal (Real.pi ^ 2) := by
    rw [wassersteinDist_dirac_left] at hd0η
    have hsub : (fun y : ℝ => ENNReal.ofReal (((0 : ℝ) - y) ^ 2)) =
        fun y : ℝ => ENNReal.ofReal (y ^ 2) := by ext y; ring_nf
    rw [hsub] at hd0η
    have hsq := congrArg (· ^ 2) hd0η
    rw [Real.sq_sqrt ENNReal.toReal_nonneg] at hsq
    rw [← hsq, ENNReal.ofReal_toReal hfin0.ne]
  have hint1 : (∫⁻ x : ℝ, ENNReal.ofReal ((x - T) ^ 2) ∂η) = ENNReal.ofReal (Real.pi ^ 2) := by
    rw [wassersteinDist_dirac_right] at hdη1
    have hsq := congrArg (· ^ 2) hdη1
    rw [Real.sq_sqrt ENNReal.toReal_nonneg] at hsq
    rw [← hsq, ENNReal.ofReal_toReal hfin1.ne]
  have hpara : ∀ x : ℝ,
      ENNReal.ofReal (x ^ 2) + ENNReal.ofReal ((x - T) ^ 2) =
        ENNReal.ofReal (2 * (x - Real.pi) ^ 2) + ENNReal.ofReal (2 * Real.pi ^ 2) := by
    intro x
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; unfold T; ring
  have hsum :
      (∫⁻ x : ℝ, ENNReal.ofReal (2 * (x - Real.pi) ^ 2) ∂η) +
        ENNReal.ofReal (2 * Real.pi ^ 2) =
      ENNReal.ofReal (2 * Real.pi ^ 2) := by
    have h1 : (∫⁻ x : ℝ, (ENNReal.ofReal (x ^ 2) + ENNReal.ofReal ((x - T) ^ 2)) ∂η) =
        ENNReal.ofReal (2 * Real.pi ^ 2) := by
      rw [lintegral_add_left (by fun_prop), hint0, hint1,
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      congr 1; ring
    simp_rw [hpara] at h1
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at h1
    exact h1
  have hmid0 : (∫⁻ x : ℝ, ENNReal.ofReal (2 * (x - Real.pi) ^ 2) ∂η) = 0 := by
    have h2 : (∫⁻ x : ℝ, ENNReal.ofReal (2 * (x - Real.pi) ^ 2) ∂η) +
        ENNReal.ofReal (2 * Real.pi ^ 2) =
        0 + ENNReal.ofReal (2 * Real.pi ^ 2) := by rwa [zero_add]
    exact (ENNReal.add_left_inj ENNReal.ofReal_lt_top.ne).mp h2
  have hae_pi : ∀ᵐ x : ℝ ∂η, x = Real.pi := by
    have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (2 * (x - Real.pi) ^ 2)) := by fun_prop
    have hae0 := (lintegral_eq_zero_iff hmeas).mp hmid0
    filter_upwards [hae0] with x hx
    have hle : 2 * (x - Real.pi) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
    have hsq0 : (x - Real.pi) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    linarith [sq_eq_zero_iff.mp hsq0]
  have hcompl0 : η ({Real.pi}ᶜ) = 0 := hae_pi
  have hpi_lift : mLift {Real.pi} = 0 := by
    dsimp [mLift]
    rw [Measure.sum_apply _ isClosed_singleton.measurableSet]
    have hall : ∀ k : ℤ, Measure.dirac ((k : ℝ) * T) {Real.pi} = 0 := by
      intro k
      rw [Measure.dirac_apply' _ isClosed_singleton.measurableSet]
      have hne : (k : ℝ) * T ≠ Real.pi := by
        intro heq
        unfold T at heq
        have h2k : (2 * k : ℝ) = 1 :=
          mul_right_cancel₀ Real.pi_pos.ne' (by linarith)
        have : 2 * k = 1 := by exact_mod_cast h2k
        omega
      simp [hne]
    simp [hall]
  have hpi0 : η {Real.pi} = 0 := hη.2.1 hpi_lift
  have huniv0 : η univ = 0 := by
    rw [← union_compl_self ({Real.pi} : Set ℝ),
      measure_union disjoint_compl_right isClosed_singleton.measurableSet.compl,
      hpi0, hcompl0, add_zero]
  have huniv1 : η univ = 1 := measure_univ
  exact one_ne_zero (huniv1.symm.trans huniv0)

theorem refutation :
    ¬ (∀ (M : Type) [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M]
        [MeasurableSpace M] [BorelSpace M]
        (m : Measure M) [IsLocallyFiniteMeasure m]
        (K N : ℝ), 0 < K → 1 ≤ N →
        IsNonBranching M → IsLengthSpace M → IsSemiLocallySimplyConnected M →
        SatisfiesCDStarLoc m K N →
        ∀ (MHat : Type) [MetricSpace MHat] [CompleteSpace MHat]
          [TopologicalSpace.SeparableSpace MHat] [MeasurableSpace MHat] [BorelSpace MHat]
          (p : MHat → M) (mHat : Measure MHat) [IsLocallyFiniteMeasure mHat],
          IsUniversalCovering p → IsLiftedMetric p → IsLiftedMeasure p m mHat →
          IsPInftyGeodesicSpace mHat) := by
  intro hmain
  have hsep_S1 : TopologicalSpace.SeparableSpace S1 := by
    rcases TopologicalSpace.exists_countable_dense ℝ with ⟨D, hDc, hDd⟩
    refine ⟨⟨proj '' D, hDc.image proj, fun u => ?_⟩⟩
    rcases QuotientAddGroup.mk_surjective u with ⟨x, rfl⟩
    exact image_closure_subset_closure_image proj_continuous ⟨x, hDd x, rfl⟩
  have hfin_mBase : IsLocallyFiniteMeasure mBase := by
    dsimp [mBase]; infer_instance
  have hfin_mLift : IsLocallyFiniteMeasure mLift := isLocallyFinite_mLift
  exact not_isPInftyGeodesicSpace_mLift
    (@hmain S1 _ inferInstance hsep_S1 instMeasS1 instBorelS1 mBase hfin_mBase
      1 2 one_pos (by norm_num) isNonBranching_S1 isLengthSpace_S1
      isSemiLocallySimplyConnected_S1 satisfiesCDStarLoc_mBase
      ℝ _ inferInstance inferInstance _ _ proj mLift hfin_mLift
      isUniversalCovering_proj isLiftedMetric_proj isLiftedMeasure_mLift)

end Mo436666Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436666.main) :=
  Mo436666Proof.refutation
