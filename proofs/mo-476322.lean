import OMAStatements.S_mo_476322

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace MO476322Proof

universe u

open OMA.S_mo_476322

/-! ### Section 1. Filtrations, hitting times, and measurability -/

abbrev futureSigma {Ω : Type u} (X : Ω → ℝ≥0 → ℝ) (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ s ≥ t, MeasurableSpace.comap (fun ω => X ω s) inferInstance

lemma comap_le_pastSigma {Ω : Type u} (X : Ω → ℝ≥0 → ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    MeasurableSpace.comap (fun ω => X ω s) inferInstance ≤ pastSigma X t :=
  le_iSup₂_of_le s hst le_rfl

lemma comap_le_futureSigma {Ω : Type u} (X : Ω → ℝ≥0 → ℝ) {s t : ℝ≥0} (hts : t ≤ s) :
    MeasurableSpace.comap (fun ω => X ω s) inferInstance ≤ futureSigma X t :=
  le_iSup₂_of_le s hts le_rfl

lemma pastSigma_mono {Ω : Type u} (X : Ω → ℝ≥0 → ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    pastSigma X s ≤ pastSigma X t :=
  iSup₂_le fun _ hrs => comap_le_pastSigma X (hrs.trans hst)

lemma pastSigma_le {Ω : Type u} [mΩ : MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ}
    (hX : IsContinuousNonnegProcess X) (t : ℝ≥0) : pastSigma X t ≤ mΩ :=
  iSup₂_le fun s _ => (hX.2.2 s).comap_le

lemma futureSigma_le {Ω : Type u} [mΩ : MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ}
    (hX : IsContinuousNonnegProcess X) (t : ℝ≥0) : futureSigma X t ≤ mΩ :=
  iSup₂_le fun s _ => (hX.2.2 s).comap_le

lemma comap_le_ambient {Ω : Type u} [mΩ : MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ}
    (hX : IsContinuousNonnegProcess X) (t : ℝ≥0) :
    MeasurableSpace.comap (fun ω => X ω t) inferInstance ≤ mΩ :=
  (hX.2.2 t).comap_le

lemma hitZeroTime_ge {Ω : Type u} (X : Ω → ℝ≥0 → ℝ) (T : ℝ≥0) (ω : Ω) :
    (T : ℝ≥0∞) ≤ hitZeroTime X T ω := by
  refine le_sInf ?_
  rintro _ ⟨u, hu, _, rfl⟩
  exact ENNReal.coe_le_coe.mpr hu

lemma lt_hitZeroTime_iff {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ} (hX : IsContinuousNonnegProcess X)
    (T : ℝ≥0) (ω : Ω) (t : ℝ≥0) :
    ((T + t : ℝ≥0) : ℝ≥0∞) < hitZeroTime X T ω ↔ ∀ u ∈ Icc T (T + t), 0 < X ω u := by
  constructor
  · intro hlt u hu
    rcases lt_or_eq_of_le (hX.2.1 ω u) with hpos | hzero
    · exact hpos
    · exfalso
      have hle : hitZeroTime X T ω ≤ (u : ℝ≥0∞) := sInf_le ⟨u, hu.1, hzero.symm, rfl⟩
      exact not_le_of_gt hlt (hle.trans (ENNReal.coe_le_coe.mpr hu.2))
  · intro hpos
    by_cases hex : ∃ v : ℝ≥0, T ≤ v ∧ X ω v = 0
    · rcases hex with ⟨v₀, hv₀T, hv₀0⟩
      let Z : Set ℝ≥0 := Icc T v₀ ∩ {v : ℝ≥0 | X ω v = 0}
      have hmin : sInf Z ∈ Z :=
        (isCompact_Icc.inter_right (isClosed_singleton.preimage (hX.1 ω))).sInf_mem
          ⟨v₀, ⟨hv₀T, le_rfl⟩, hv₀0⟩
      have hle_all : ((sInf Z : ℝ≥0) : ℝ≥0∞) ≤ hitZeroTime X T ω := by
        refine le_sInf ?_
        rintro r ⟨v, hvT, hv0, rfl⟩
        rw [ENNReal.coe_le_coe]
        by_cases hvv : v ≤ v₀
        · exact csInf_le ⟨T, fun w hw => hw.1.1⟩ ⟨⟨hvT, hvv⟩, hv0⟩
        · exact hmin.1.2.trans (le_of_not_ge hvv)
      have hgt : T + t < sInf Z := by
        by_contra hle
        exact (hpos (sInf Z) ⟨hmin.1.1, le_of_not_gt hle⟩).ne' hmin.2
      exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hgt) hle_all
    · have hempty :
          {r : ℝ≥0∞ | ∃ v : ℝ≥0, T ≤ v ∧ X ω v = 0 ∧ (v : ℝ≥0∞) = r} = ∅ := by
        ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨v, hvT, hv0, _⟩; exact hex ⟨v, hvT, hv0⟩
      have htop : hitZeroTime X T ω = ⊤ := by simp [hitZeroTime, hempty]
      rw [htop]; exact ENNReal.coe_lt_top

lemma hitZeroTime_le_iff {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ} (hX : IsContinuousNonnegProcess X)
    (T : ℝ≥0) (ω : Ω) (t : ℝ≥0) :
    hitZeroTime X T ω ≤ ((T + t : ℝ≥0) : ℝ≥0∞) ↔ ∃ u ∈ Icc T (T + t), X ω u = 0 := by
  rw [← not_lt, lt_hitZeroTime_iff hX]
  constructor
  · intro h; push Not at h; rcases h with ⟨u, hu, hle⟩
    exact ⟨u, hu, le_antisymm hle (hX.2.1 ω u)⟩
  · rintro ⟨u, hu, h0⟩ hall; exact (hall u hu).ne' h0

lemma hitZeroTime_eq_coe_of_lt_top {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ}
    (hX : IsContinuousNonnegProcess X) (T : ℝ≥0) (ω : Ω)
    (hlt : hitZeroTime X T ω < ⊤) :
    ∃ τ : ℝ≥0, T ≤ τ ∧ X ω τ = 0 ∧ (τ : ℝ≥0∞) = hitZeroTime X T ω ∧
      ∀ u : ℝ≥0, T ≤ u → u < τ → 0 < X ω u := by
  have hne : ({r : ℝ≥0∞ | ∃ u : ℝ≥0, T ≤ u ∧ X ω u = 0 ∧ (u : ℝ≥0∞) = r}).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [hitZeroTime, h] at hlt
  rcases hne with ⟨_, v₀, hv₀T, hv₀0, rfl⟩
  let Z : Set ℝ≥0 := Icc T v₀ ∩ {v : ℝ≥0 | X ω v = 0}
  have hmin : sInf Z ∈ Z :=
    (isCompact_Icc.inter_right (isClosed_singleton.preimage (hX.1 ω))).sInf_mem
      ⟨v₀, ⟨hv₀T, le_rfl⟩, hv₀0⟩
  have heq : ((sInf Z : ℝ≥0) : ℝ≥0∞) = hitZeroTime X T ω := by
    refine le_antisymm ?_ (sInf_le ⟨sInf Z, hmin.1.1, hmin.2, rfl⟩)
    refine le_sInf ?_
    rintro r ⟨v, hvT, hv0, rfl⟩
    rw [ENNReal.coe_le_coe]
    by_cases hvv : v ≤ v₀
    · exact csInf_le ⟨T, fun w hw => hw.1.1⟩ ⟨⟨hvT, hvv⟩, hv0⟩
    · exact hmin.1.2.trans (le_of_not_ge hvv)
  refine ⟨sInf Z, hmin.1.1, hmin.2, heq, fun u huT hult => ?_⟩
  rcases lt_or_eq_of_le (hX.2.1 ω u) with hp | hz
  · exact hp
  · exact absurd (csInf_le (s := Z) ⟨T, fun w hw => hw.1.1⟩ ⟨⟨huT, hult.le.trans hmin.1.2⟩, hz.symm⟩)
      (not_le_of_gt hult)

def ratPosIcc (a b : ℝ≥0) (f : ℝ≥0 → ℝ) : Prop :=
  ∃ n : ℕ, (1 : ℝ) / (n + 1) ≤ f a ∧ (1 : ℝ) / (n + 1) ≤ f b ∧
    ∀ q : ℚ, (a : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ (b : ℝ) →
      (1 : ℝ) / (n + 1) ≤ f (Real.toNNReal (q : ℝ))

lemma pos_on_Icc_iff_ratPosIcc {f : ℝ≥0 → ℝ} (hf : Continuous f) {a b : ℝ≥0} (hab : a ≤ b) :
    (∀ u ∈ Icc a b, 0 < f u) ↔ ratPosIcc a b f := by
  constructor
  · intro hpos
    obtain ⟨u₀, hu₀, hmin⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hf.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hpos u₀ hu₀)
    refine ⟨n, hn.le.trans (hmin ⟨le_rfl, hab⟩), hn.le.trans (hmin ⟨hab, le_rfl⟩),
      fun q hqa hqb => hn.le.trans (hmin ?_)⟩
    have hq0 : 0 ≤ (q : ℝ) := (NNReal.coe_nonneg a).trans hqa
    refine ⟨?_, ?_⟩
    · change (a : ℝ) ≤ (Real.toNNReal (q : ℝ) : ℝ); rwa [Real.coe_toNNReal _ hq0]
    · change (Real.toNNReal (q : ℝ) : ℝ) ≤ (b : ℝ); rwa [Real.coe_toNNReal _ hq0]
  · rintro ⟨n, ha, hb, hq⟩ u hu
    have hc : (0 : ℝ) < 1 / (n + 1) := by positivity
    suffices (1 : ℝ) / (n + 1) ≤ f u from lt_of_lt_of_le hc this
    rcases eq_or_lt_of_le hu.1 with rfl | hau
    · exact ha
    rcases eq_or_lt_of_le hu.2 with rfl | hub
    · exact hb
    by_contra hlt
    push Not at hlt
    rcases Metric.continuousAt_iff.mp hf.continuousAt ((1 : ℝ) / (n + 1) - f u) (sub_pos.mpr hlt)
      with ⟨η, hη, hball⟩
    have hlo_lt_hi : max (a : ℝ) ((u : ℝ) - η) < min (b : ℝ) ((u : ℝ) + η) := by
      have hau' : (a : ℝ) < (u : ℝ) := hau
      have hub' : (u : ℝ) < (b : ℝ) := hub
      exact max_lt (lt_min (hau'.trans hub') (by linarith)) (lt_min (by linarith) (by linarith))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo_lt_hi
    have hqa : (a : ℝ) ≤ (q : ℝ) := (le_max_left _ _).trans hq1.le
    have hqb : (q : ℝ) ≤ (b : ℝ) := hq2.le.trans (min_le_left _ _)
    have hq0 : 0 ≤ (q : ℝ) := (NNReal.coe_nonneg a).trans hqa
    have hdist : dist (Real.toNNReal (q : ℝ)) u < η := by
      change |(Real.toNNReal (q : ℝ) : ℝ) - (u : ℝ)| < η
      rw [Real.coe_toNNReal _ hq0, abs_lt]
      exact ⟨by linarith [(le_max_right (a : ℝ) ((u : ℝ) - η)).trans_lt hq1],
             by linarith [hq2.trans_le (min_le_right (b : ℝ) ((u : ℝ) + η))]⟩
    have hfval := hball hdist
    rw [Real.dist_eq, abs_lt] at hfval
    linarith [hq q hqa hqb, hfval.2]

lemma measurableSet_pos_Icc_past {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ}
    (hX : IsContinuousNonnegProcess X) {a b r : ℝ≥0} (hab : a ≤ b) (hbr : b ≤ r) :
    MeasurableSet[pastSigma X r] {ω | ∀ u ∈ Icc a b, 0 < X ω u} := by
  have heq : {ω | ∀ u ∈ Icc a b, 0 < X ω u} = {ω | ratPosIcc a b (X ω)} := by
    ext ω; exact pos_on_Icc_iff_ratPosIcc (hX.1 ω) hab
  rw [heq]; unfold ratPosIcc; simp only [ofPred_exists, ofPred_and, ofPred_forall]
  refine @MeasurableSet.iUnion Ω ℕ (pastSigma X r) _ _ fun n => ?_
  have hev : ∀ u ≤ r, MeasurableSet[pastSigma X r] {ω | (1 : ℝ) / (n + 1) ≤ X ω u} :=
    fun u hur => comap_le_pastSigma X hur _ ⟨Ici _, measurableSet_Ici, rfl⟩
  refine (hev a (hab.trans hbr)).inter ((hev b hbr).inter
    (@MeasurableSet.iInter Ω ℚ (pastSigma X r) _ _ fun q => ?_))
  by_cases hqab : (a : ℝ) ≤ q ∧ (q : ℝ) ≤ b
  · have hq0 : 0 ≤ (q : ℝ) := (NNReal.coe_nonneg a).trans hqab.1
    have hqr : Real.toNNReal (q : ℝ) ≤ r := by
      change (Real.toNNReal (q : ℝ) : ℝ) ≤ (r : ℝ)
      rw [Real.coe_toNNReal _ hq0]; exact hqab.2.trans hbr
    convert hev _ hqr using 1; ext ω; simp [hqab.1, hqab.2]
  · convert MeasurableSet.univ using 1; ext ω; simp; tauto

lemma measurableSet_pos_Icc_future {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ}
    (hX : IsContinuousNonnegProcess X) {T a b : ℝ≥0} (hTa : T ≤ a) (hab : a ≤ b) :
    MeasurableSet[futureSigma X T] {ω | ∀ u ∈ Icc a b, 0 < X ω u} := by
  have heq : {ω | ∀ u ∈ Icc a b, 0 < X ω u} = {ω | ratPosIcc a b (X ω)} := by
    ext ω; exact pos_on_Icc_iff_ratPosIcc (hX.1 ω) hab
  rw [heq]; unfold ratPosIcc; simp only [ofPred_exists, ofPred_and, ofPred_forall]
  refine @MeasurableSet.iUnion Ω ℕ (futureSigma X T) _ _ fun n => ?_
  have hev : ∀ u, T ≤ u → MeasurableSet[futureSigma X T] {ω | (1 : ℝ) / (n + 1) ≤ X ω u} :=
    fun u hu => comap_le_futureSigma X hu _ ⟨Ici _, measurableSet_Ici, rfl⟩
  refine (hev a hTa).inter ((hev b (hTa.trans hab)).inter
    (@MeasurableSet.iInter Ω ℚ (futureSigma X T) _ _ fun q => ?_))
  by_cases hqab : (a : ℝ) ≤ q ∧ (q : ℝ) ≤ b
  · have hq0 : 0 ≤ (q : ℝ) := (NNReal.coe_nonneg a).trans hqab.1
    have hTq : T ≤ Real.toNNReal (q : ℝ) := by
      change (T : ℝ) ≤ (Real.toNNReal (q : ℝ) : ℝ)
      rw [Real.coe_toNNReal _ hq0]; exact (show (T : ℝ) ≤ a from hTa).trans hqab.1
    convert hev _ hTq using 1; ext ω; simp [hqab.1, hqab.2]
  · convert MeasurableSet.univ using 1; ext ω; simp; tauto

lemma measurableSet_ratPosIcc_pi {a b : ℝ≥0} (hab : a ≤ b) :
    MeasurableSet {f : ℝ≥0 → ℝ | ratPosIcc a b f} := by
  unfold ratPosIcc; simp only [ofPred_exists, ofPred_and, ofPred_forall]
  refine MeasurableSet.iUnion fun n : ℕ => ?_
  have hev : ∀ u : ℝ≥0, MeasurableSet {f : ℝ≥0 → ℝ | (1 : ℝ) / (n + 1) ≤ f u} :=
    fun u => measurableSet_Ici.preimage (measurable_pi_apply u)
  let _ := hab
  refine (hev a).inter ((hev b).inter (MeasurableSet.iInter fun q : ℚ => ?_))
  by_cases hqab : (a : ℝ) ≤ q ∧ (q : ℝ) ≤ b
  · convert hev (Real.toNNReal (q : ℝ)) using 1; ext f; simp [hqab.1, hqab.2]
  · convert MeasurableSet.univ using 1; ext f; simp; tauto

lemma measurable_stoppedFrom_future {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ}
    (hX : IsContinuousNonnegProcess X) (T : ℝ≥0) :
    @Measurable Ω (ℝ≥0 → ℝ) (futureSigma X T) inferInstance (stoppedFrom X T) := by
  refine @measurable_pi_lambda Ω _ _ (futureSigma X T) _ _ fun t => ?_
  have hs : MeasurableSet[futureSigma X T]
      {ω | ((T + t : ℝ≥0) : ℝ≥0∞) < hitZeroTime X T ω} := by
    have heq : {ω | ((T + t : ℝ≥0) : ℝ≥0∞) < hitZeroTime X T ω} =
        {ω | ∀ u ∈ Icc T (T + t), 0 < X ω u} := by
      ext ω; exact lt_hitZeroTime_iff hX T ω t
    rw [heq]; exact measurableSet_pos_Icc_future hX le_rfl le_self_add
  have hx : @Measurable Ω ℝ (futureSigma X T) inferInstance (fun ω => X ω (T + t)) :=
    fun A hA => comap_le_futureSigma X (le_self_add : T ≤ T + t) _ ⟨A, hA, rfl⟩
  exact Measurable.ite hs hx measurable_const

lemma measurable_stoppedFrom {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ}
    (hX : IsContinuousNonnegProcess X) (T : ℝ≥0) :
    Measurable (stoppedFrom X T) :=
  (measurable_stoppedFrom_future hX T).mono (futureSigma_le hX T) le_rfl

lemma stoppedFrom_zero {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ} (hX : IsContinuousNonnegProcess X)
    (T : ℝ≥0) (ω : Ω) : stoppedFrom X T ω 0 = X ω T := by
  classical
  simp only [stoppedFrom, add_zero]
  split_ifs with h
  · rfl
  · have hle : hitZeroTime X T ω ≤ (T : ℝ≥0∞) := le_of_not_gt h
    have := (hitZeroTime_le_iff hX T ω 0).mp (by simpa using hle)
    rcases this with ⟨u, hu, hu0⟩
    have : u = T := le_antisymm (by simpa using hu.2) hu.1
    rw [← this, hu0]

lemma stoppedFrom_eq_min {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ} (_hX : IsContinuousNonnegProcess X)
    (T : ℝ≥0) (ω : Ω) {τ : ℝ≥0} (hτ : (τ : ℝ≥0∞) = hitZeroTime X T ω) (hτ0 : X ω τ = 0)
    (t : ℝ≥0) : stoppedFrom X T ω t = X ω (min (T + t) τ) := by
  classical
  simp only [stoppedFrom, ← hτ, ENNReal.coe_lt_coe]
  split_ifs with h
  · rw [min_eq_left h.le]
  · rw [min_eq_right (le_of_not_gt h), hτ0]

lemma stoppedFrom_continuous {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ} (hX : IsContinuousNonnegProcess X)
    (T : ℝ≥0) (ω : Ω) : Continuous (stoppedFrom X T ω) := by
  by_cases htop : hitZeroTime X T ω = ⊤
  · have heq : stoppedFrom X T ω = fun t => X ω (T + t) := by
      ext t; simp [stoppedFrom, htop]
    rw [heq]; exact (hX.1 ω).comp (continuous_const.add continuous_id)
  · obtain ⟨τ, _, hτ0, hτeq, _⟩ :=
      hitZeroTime_eq_coe_of_lt_top hX T ω (lt_top_iff_ne_top.mpr htop)
    have heq : stoppedFrom X T ω = fun t => X ω (min (T + t) τ) := by
      ext t; exact stoppedFrom_eq_min hX T ω hτeq hτ0 t
    rw [heq]; exact (hX.1 ω).comp ((continuous_const.add continuous_id).min continuous_const)

lemma stoppedFrom_nonneg {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ} (hX : IsContinuousNonnegProcess X)
    (T : ℝ≥0) (ω : Ω) (t : ℝ≥0) : 0 ≤ stoppedFrom X T ω t := by
  classical
  simp only [stoppedFrom]; split_ifs; exacts [hX.2.1 ω _, le_rfl]

lemma stoppedFrom_hitZero_iff {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ} (hX : IsContinuousNonnegProcess X)
    (T : ℝ≥0) (ω : Ω) (t : ℝ≥0) :
    ((T + t : ℝ≥0) : ℝ≥0∞) < hitZeroTime X T ω ↔ ratPosIcc 0 t (stoppedFrom X T ω) := by
  rw [← pos_on_Icc_iff_ratPosIcc (stoppedFrom_continuous hX T ω) zero_le,
      lt_hitZeroTime_iff hX]
  constructor
  · intro h u hu
    have hlt : ((T + u : ℝ≥0) : ℝ≥0∞) < hitZeroTime X T ω :=
      (lt_hitZeroTime_iff hX T ω u).mpr fun v hv =>
        h v ⟨hv.1, hv.2.trans (add_le_add_right hu.2 T)⟩
    simp only [stoppedFrom, hlt, ↓reduceIte]
    exact h (T + u) ⟨le_self_add, add_le_add_right hu.2 T⟩
  · intro h v hv
    have hu : v - T ∈ Icc (0 : ℝ≥0) t := ⟨zero_le, tsub_le_iff_left.mpr hv.2⟩
    have hpos := h (v - T) hu
    have hadd : T + (v - T) = v := add_tsub_cancel_of_le hv.1
    simp only [stoppedFrom, hadd] at hpos
    split_ifs at hpos
    · exact hpos
    · exact absurd hpos (lt_irrefl 0)

/-- Stopped duration `min h (tau_T - T)` as a genuine Borel-measurable functional of the
stopped path `f = stoppedFrom X T ω`. -/
noncomputable def dyadGrid (h : ℝ≥0) (n j : ℕ) : ℝ≥0 :=
  h * ((j : ℝ≥0) / ((2 : ℝ≥0) ^ n))

open scoped Classical in
noncomputable def dyadHitIdx (h : ℝ≥0) (n : ℕ) (f : ℝ≥0 → ℝ) : ℕ :=
  if hex : ∃ j : Fin (2 ^ n + 1), ¬ ratPosIcc 0 (dyadGrid h n j.1) f
  then (Nat.find (show ∃ j : ℕ, j ≤ 2 ^ n ∧ ¬ ratPosIcc 0 (dyadGrid h n j) f from
    let ⟨j, hj⟩ := hex; ⟨j.1, Nat.lt_succ_iff.mp j.2, hj⟩))
  else 2 ^ n

lemma dyadGrid_zero (h : ℝ≥0) (n : ℕ) : dyadGrid h n 0 = 0 := by simp [dyadGrid]

lemma dyadGrid_last (h : ℝ≥0) (n : ℕ) : dyadGrid h n (2 ^ n) = h := by
  simp [dyadGrid]

lemma dyadGrid_mono (h : ℝ≥0) (n : ℕ) {i j : ℕ} (hij : i ≤ j) :
    dyadGrid h n i ≤ dyadGrid h n j := by
  unfold dyadGrid
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) zero_le)
    zero_le

lemma dyadGrid_le (h : ℝ≥0) (n : ℕ) {j : ℕ} (hj : j ≤ 2 ^ n) : dyadGrid h n j ≤ h :=
  (dyadGrid_mono h n hj).trans_eq (dyadGrid_last h n)

lemma dyadHitIdx_le (h : ℝ≥0) (n : ℕ) (f : ℝ≥0 → ℝ) : dyadHitIdx h n f ≤ 2 ^ n := by
  classical
  unfold dyadHitIdx
  split_ifs with hex
  · exact (Nat.find_spec (show ∃ j : ℕ, j ≤ 2 ^ n ∧ ¬ ratPosIcc 0 (dyadGrid h n j) f from
      let ⟨j, hj⟩ := hex; ⟨j.1, Nat.lt_succ_iff.mp j.2, hj⟩)).1
  · exact le_rfl

lemma dyadHitIdx_eq_iff (h : ℝ≥0) (n : ℕ) (f : ℝ≥0 → ℝ) {k : ℕ} (hk : k < 2 ^ n) :
    dyadHitIdx h n f = k ↔
      ¬ ratPosIcc 0 (dyadGrid h n k) f ∧ ∀ i < k, ratPosIcc 0 (dyadGrid h n i) f := by
  classical
  constructor
  · intro heq
    unfold dyadHitIdx at heq
    split_ifs at heq with hex
    · subst heq
      have hspec := Nat.find_spec
        (show ∃ j : ℕ, j ≤ 2 ^ n ∧ ¬ ratPosIcc 0 (dyadGrid h n j) f from
          let ⟨j, hj⟩ := hex; ⟨j.1, Nat.lt_succ_iff.mp j.2, hj⟩)
      refine ⟨hspec.2, fun i hi => ?_⟩
      have hmin := Nat.find_min
        (show ∃ j : ℕ, j ≤ 2 ^ n ∧ ¬ ratPosIcc 0 (dyadGrid h n j) f from
          let ⟨j, hj⟩ := hex; ⟨j.1, Nat.lt_succ_iff.mp j.2, hj⟩) hi
      by_contra hni; exact hmin ⟨(hi.trans hk).le, hni⟩
    · omega
  · rintro ⟨hnk, hlt⟩
    have hex : ∃ j : Fin (2 ^ n + 1), ¬ ratPosIcc 0 (dyadGrid h n j.1) f :=
      ⟨⟨k, Nat.lt_succ_of_le hk.le⟩, hnk⟩
    unfold dyadHitIdx
    rw [dif_pos hex]
    refine le_antisymm (Nat.find_min' _ ⟨hk.le, hnk⟩) ?_
    by_contra hlt'
    push Not at hlt'
    have hspec := Nat.find_spec
      (show ∃ j : ℕ, j ≤ 2 ^ n ∧ ¬ ratPosIcc 0 (dyadGrid h n j) f from
        ⟨k, hk.le, hnk⟩)
    exact hspec.2 (hlt _ hlt')

lemma measurable_dyadHitIdx_pi (h : ℝ≥0) (n : ℕ) : Measurable (dyadHitIdx h n) := by
  refine measurable_to_countable' fun k => ?_
  by_cases hk : k < 2 ^ n
  · have heq : dyadHitIdx h n ⁻¹' {k} =
        ({f | ratPosIcc 0 (dyadGrid h n k) f})ᶜ ∩
          ⋂ (i : Fin k), {f | ratPosIcc 0 (dyadGrid h n i.1) f} := by
      ext f; simp only [mem_preimage, mem_singleton_iff, dyadHitIdx_eq_iff h n f hk,
        mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_iInter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun i => h2 i.1 i.2⟩,
             fun ⟨h1, h2⟩ => ⟨h1, fun i hi => h2 ⟨i, hi⟩⟩⟩
    rw [heq]
    exact (measurableSet_ratPosIcc_pi zero_le).compl.inter
      (MeasurableSet.iInter fun _ => measurableSet_ratPosIcc_pi zero_le)
  · by_cases hkeq : k = 2 ^ n
    · subst hkeq
      have heq : dyadHitIdx h n ⁻¹' {2 ^ n} =
          (⋃ (i : Fin (2 ^ n)), dyadHitIdx h n ⁻¹' {i.1})ᶜ := by
        ext f; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion]
        have hle := dyadHitIdx_le h n f
        constructor
        · rintro h1 ⟨i, hi⟩; exact i.2.ne (hi.symm.trans h1)
        · intro h1; by_contra hne
          exact h1 ⟨⟨dyadHitIdx h n f, lt_of_le_of_ne hle hne⟩, rfl⟩
      rw [heq]
      refine (MeasurableSet.iUnion fun i => ?_).compl
      have heqi : dyadHitIdx h n ⁻¹' {i.1} =
          ({f | ratPosIcc 0 (dyadGrid h n i.1) f})ᶜ ∩
            ⋂ (j : Fin i.1), {f | ratPosIcc 0 (dyadGrid h n j.1) f} := by
        ext f; simp only [mem_preimage, mem_singleton_iff, dyadHitIdx_eq_iff h n f i.2,
          mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_iInter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j => h2 j.1 j.2⟩,
               fun ⟨h1, h2⟩ => ⟨h1, fun j hj => h2 ⟨j, hj⟩⟩⟩
      rw [heqi]
      exact (measurableSet_ratPosIcc_pi zero_le).compl.inter
        (MeasurableSet.iInter fun _ => measurableSet_ratPosIcc_pi zero_le)
    · have heq : dyadHitIdx h n ⁻¹' {k} = ∅ := by
        ext f; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        intro hf; have := dyadHitIdx_le h n f; omega
      rw [heq]; exact MeasurableSet.empty

lemma measurableSet_dyadHitIdx_past {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ}
    (hX : IsContinuousNonnegProcess X) (h : ℝ≥0) (n : ℕ) {k : ℕ} (hk : k < 2 ^ n) :
    MeasurableSet[pastSigma X (dyadGrid h n k)] {ω | k < dyadHitIdx h n (X ω)} := by
  have heq : {ω | k < dyadHitIdx h n (X ω)} =
      ⋂ (i : Fin (k + 1)), {ω | ∀ u ∈ Icc 0 (dyadGrid h n i.1), 0 < X ω u} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro hlt i
      rw [pos_on_Icc_iff_ratPosIcc (hX.1 ω) zero_le]
      have hle := dyadHitIdx_le h n (X ω)
      rcases lt_or_eq_of_le hle with hlt2 | heq2
      · exact ((dyadHitIdx_eq_iff h n (X ω) hlt2).mp rfl).2 i.1
          (lt_of_le_of_lt (Nat.lt_succ_iff.mp i.2) hlt)
      · by_contra hni
        have hex : ∃ j : Fin (2 ^ n + 1), ¬ ratPosIcc 0 (dyadGrid h n j.1) (X ω) :=
          ⟨⟨i.1, Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp i.2).trans hk.le)⟩, hni⟩
        unfold dyadHitIdx at heq2
        rw [dif_pos hex] at heq2
        classical have hle_i : Nat.find (show ∃ j : ℕ, j ≤ 2 ^ n ∧ ¬ ratPosIcc 0 (dyadGrid h n j) (X ω) from
            ⟨i.1, (Nat.lt_succ_iff.mp i.2).trans hk.le, hni⟩) ≤ i.1 :=
          Nat.find_min' _ ⟨(Nat.lt_succ_iff.mp i.2).trans hk.le, hni⟩
        have : i.1 < 2 ^ n := lt_of_le_of_lt (Nat.lt_succ_iff.mp i.2) hk
        omega
    · intro hall
      by_contra hle
      push Not at hle
      have hlt2 : dyadHitIdx h n (X ω) < 2 ^ n := lt_of_le_of_lt hle hk
      have hnk := ((dyadHitIdx_eq_iff h n (X ω) hlt2).mp rfl).1
      exact hnk ((pos_on_Icc_iff_ratPosIcc (hX.1 ω) zero_le).mp
        (hall ⟨dyadHitIdx h n (X ω), Nat.lt_succ_of_le hle⟩))
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_pos_Icc_past hX zero_le (dyadGrid_mono h n (Nat.lt_succ_iff.mp i.2))

/-- Exact stopped duration `min h (tau_T - T)` as `ℝ≥0`. -/
noncomputable def stopDur {Ω : Type u} (X : Ω → ℝ≥0 → ℝ) (T h : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min ((T + h : ℝ≥0) : ℝ≥0∞) (hitZeroTime X T ω) - (T : ℝ≥0∞)).toNNReal

lemma stopDur_le {Ω : Type u} (X : Ω → ℝ≥0 → ℝ) (T h : ℝ≥0) (ω : Ω) :
    stopDur X T h ω ≤ h := by
  unfold stopDur
  have h1 : min ((T + h : ℝ≥0) : ℝ≥0∞) (hitZeroTime X T ω) - (T : ℝ≥0∞) ≤ (h : ℝ≥0∞) :=
    tsub_le_iff_left.mpr ((min_le_left _ _).trans_eq (by rw [ENNReal.coe_add, add_comm]))
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top h1).trans_eq (ENNReal.toNNReal_coe h)

lemma coe_add_stopDur {Ω : Type u} (X : Ω → ℝ≥0 → ℝ) (T h : ℝ≥0) (ω : Ω) :
    ((T + stopDur X T h ω : ℝ≥0) : ℝ≥0∞) =
      min ((T + h : ℝ≥0) : ℝ≥0∞) (hitZeroTime X T ω) := by
  have hge : (T : ℝ≥0∞) ≤ min ((T + h : ℝ≥0) : ℝ≥0∞) (hitZeroTime X T ω) :=
    le_min (ENNReal.coe_le_coe.mpr le_self_add) (hitZeroTime_ge X T ω)
  have hne : min ((T + h : ℝ≥0) : ℝ≥0∞) (hitZeroTime X T ω) - (T : ℝ≥0∞) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top
      (tsub_le_iff_left.mpr ((min_le_left _ _).trans_eq (ENNReal.coe_add T h)))
  rw [ENNReal.coe_add, stopDur, ENNReal.coe_toNNReal hne, add_tsub_cancel_of_le hge]

lemma stopDur_eq_h_of_lt {Ω : Type u} (X : Ω → ℝ≥0 → ℝ) (T h : ℝ≥0) (ω : Ω)
    (hlt : ((T + h : ℝ≥0) : ℝ≥0∞) < hitZeroTime X T ω) :
    stopDur X T h ω = h := by
  have := coe_add_stopDur X T h ω
  rw [min_eq_left hlt.le, ENNReal.coe_inj] at this
  exact add_left_cancel this

lemma stopDur_zero_val {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ} (hX : IsContinuousNonnegProcess X)
    (T h : ℝ≥0) (ω : Ω) (hle : hitZeroTime X T ω ≤ ((T + h : ℝ≥0) : ℝ≥0∞)) :
    X ω (T + stopDur X T h ω) = 0 ∧
      ((T + stopDur X T h ω : ℝ≥0) : ℝ≥0∞) = hitZeroTime X T ω := by
  have heq := coe_add_stopDur X T h ω
  rw [min_eq_right hle] at heq
  obtain ⟨τ, _, hτ0, hτeq, _⟩ :=
    hitZeroTime_eq_coe_of_lt_top hX T ω (lt_of_le_of_lt hle ENNReal.coe_lt_top)
  have hτ : T + stopDur X T h ω = τ := ENNReal.coe_inj.mp (heq.trans hτeq.symm)
  exact ⟨hτ ▸ hτ0, heq⟩

lemma dyadGrid_dyadHitIdx_tendsto {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ}
    (hX : IsContinuousNonnegProcess X) (T h : ℝ≥0) (ω : Ω) :
    Tendsto (fun n => (dyadGrid h n (dyadHitIdx h n (stoppedFrom X T ω)) : ℝ))
      atTop (𝓝 (stopDur X T h ω : ℝ)) := by
  set f := stoppedFrom X T ω
  set d := stopDur X T h ω
  have hbound : ∀ n : ℕ, (d : ℝ) ≤ (dyadGrid h n (dyadHitIdx h n f) : ℝ) ∧
      (dyadGrid h n (dyadHitIdx h n f) : ℝ) ≤ (d : ℝ) + (h : ℝ) / (2 : ℝ) ^ n := by
    intro n
    set k := dyadHitIdx h n f
    have hkle : k ≤ 2 ^ n := dyadHitIdx_le h n f
    have hd_le : d ≤ dyadGrid h n k := by
      rcases eq_or_lt_of_le hkle with hkeq | hklt
      · rw [hkeq, dyadGrid_last]; exact stopDur_le X T h ω
      · have hnk := ((dyadHitIdx_eq_iff h n f hklt).mp rfl).1
        rw [← stoppedFrom_hitZero_iff hX, not_lt] at hnk
        have hc := coe_add_stopDur X T h ω
        have hle2 : ((T + d : ℝ≥0) : ℝ≥0∞) ≤ ((T + dyadGrid h n k : ℝ≥0) : ℝ≥0∞) :=
          hc.trans_le ((min_le_right _ _).trans hnk)
        exact le_of_add_le_add_left (ENNReal.coe_le_coe.mp hle2)
    refine ⟨hd_le, ?_⟩
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have hg0 : dyadGrid h n k = 0 := by rw [hk0, dyadGrid_zero]
      rw [hg0]; push_cast; positivity
    · have hkm1 : k - 1 < k := Nat.sub_lt hkpos Nat.one_pos
      have hpos_m1 : ratPosIcc 0 (dyadGrid h n (k - 1)) f := by
        rcases eq_or_lt_of_le hkle with hkeq | hklt
        · by_contra hni
          have hex : ∃ j : Fin (2 ^ n + 1), ¬ ratPosIcc 0 (dyadGrid h n j.1) f :=
            ⟨⟨k - 1, Nat.lt_succ_of_le (hkm1.le.trans hkle)⟩, hni⟩
          have hkdef : k = dyadHitIdx h n f := rfl
          unfold dyadHitIdx at hkdef
          rw [dif_pos hex] at hkdef
          classical
          have hle' := Nat.find_min'
            (show ∃ j : ℕ, j ≤ 2 ^ n ∧ ¬ ratPosIcc 0 (dyadGrid h n j) f from
              ⟨k - 1, hkm1.le.trans hkle, hni⟩) ⟨hkm1.le.trans hkle, hni⟩
          omega
        · exact ((dyadHitIdx_eq_iff h n f hklt).mp rfl).2 (k - 1) hkm1
      rw [← stoppedFrom_hitZero_iff hX] at hpos_m1
      have hgm1_le : dyadGrid h n (k - 1) ≤ d := by
        have hc := coe_add_stopDur X T h ω
        have hle1 : ((T + dyadGrid h n (k - 1) : ℝ≥0) : ℝ≥0∞) ≤ ((T + d : ℝ≥0) : ℝ≥0∞) :=
          hc.symm ▸ le_min
            (ENNReal.coe_le_coe.mpr (add_le_add_right (dyadGrid_le h n (hkm1.le.trans hkle)) T))
            hpos_m1.le
        exact le_of_add_le_add_left (ENNReal.coe_le_coe.mp hle1)
      have hstep : (dyadGrid h n k : ℝ) - (dyadGrid h n (k - 1) : ℝ) = (h : ℝ) / (2 : ℝ) ^ n := by
        simp only [dyadGrid, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
          NNReal.coe_ofNat]
        have hk1 : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (Nat.sub_add_cancel hkpos).symm
        rw [hk1]; ring
      have : (dyadGrid h n (k - 1) : ℝ) ≤ (d : ℝ) := hgm1_le
      linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n => (hbound n).1) (fun n => (hbound n).2)
  simpa using tendsto_const_nhds.add
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))

lemma dyadGrid_dyadHitIdx_tendsto_raw {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ}
    (hX : IsContinuousNonnegProcess X) (h : ℝ≥0) (ω : Ω) :
    Tendsto (fun n => (dyadGrid h n (dyadHitIdx h n (X ω)) : ℝ))
      atTop (𝓝 (stopDur X 0 h ω : ℝ)) := by
  have heq : ∀ n, dyadHitIdx h n (X ω) = dyadHitIdx h n (stoppedFrom X 0 ω) := by
    intro n
    have hr : ∀ t : ℝ≥0, ratPosIcc 0 t (X ω) ↔ ratPosIcc 0 t (stoppedFrom X 0 ω) := by
      intro t
      rw [← stoppedFrom_hitZero_iff hX, ← pos_on_Icc_iff_ratPosIcc (hX.1 ω) zero_le,
          lt_hitZeroTime_iff hX, zero_add]
    classical
    simp only [dyadHitIdx, hr]
  simp_rw [heq]
  exact dyadGrid_dyadHitIdx_tendsto hX 0 h ω

lemma stoppedFrom_at_stopDur {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ} (hX : IsContinuousNonnegProcess X)
    (T h : ℝ≥0) (ω : Ω) :
    stoppedFrom X T ω (stopDur X T h ω) = X ω (T + stopDur X T h ω) := by
  classical
  simp only [stoppedFrom]
  split_ifs with hlt
  · rfl
  · have hle : hitZeroTime X T ω ≤ ((T + h : ℝ≥0) : ℝ≥0∞) := by
      by_contra hgt
      push Not at hgt
      rw [stopDur_eq_h_of_lt X T h ω hgt] at hlt
      exact hlt hgt
    exact (stopDur_zero_val hX T h ω hle).1.symm

lemma stoppedFrom_before_stopDur {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ}
    (hX : IsContinuousNonnegProcess X) (T h : ℝ≥0) (ω : Ω) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (stopDur X T h ω : ℝ)) :
    stoppedFrom X T ω (Real.toNNReal r) = X ω (T + Real.toNNReal r) := by
  classical
  have hrle : Real.toNNReal r ≤ stopDur X T h ω := by
    change (Real.toNNReal r : ℝ) ≤ _; rwa [Real.coe_toNNReal r hr0]
  rcases lt_or_eq_of_le hrle with hrlt | hreq
  · have hlt : ((T + Real.toNNReal r : ℝ≥0) : ℝ≥0∞) < hitZeroTime X T ω :=
      lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (add_lt_add_right hrlt T))
        ((coe_add_stopDur X T h ω).trans_le (min_le_right _ _))
    exact if_pos hlt
  · rw [hreq]; exact stoppedFrom_at_stopDur hX T h ω

/-- Discrete optional stopping (equality and supermartingale inequality) on `0, ..., N`. -/
lemma discrete_opt_stop_eq {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℕ) (τ : Ω → ℕ) (M : ℕ → Ω → ℝ) (B : Set Ω)
    (hInt : ∀ j ≤ N, IntegrableOn (M j) B P)
    (hstep : ∀ j < N, ∫ ω in B ∩ {ω | j < τ ω}, M (j + 1) ω ∂P =
      ∫ ω in B ∩ {ω | j < τ ω}, M j ω ∂P)
    (hmeas : ∀ j < N, MeasurableSet (B ∩ {ω | j < τ ω}))
    (hB : MeasurableSet B) (hτ : ∀ ω, τ ω ≤ N) :
    ∫ ω in B, M (τ ω) ω ∂P = ∫ ω in B, M 0 ω ∂P := by
  have hind : ∀ m ≤ N, (∫ ω in B, M (min (τ ω) m) ω ∂P = ∫ ω in B, M 0 ω ∂P) ∧
      IntegrableOn (fun ω => M (min (τ ω) m) ω) B P := by
    intro m hm
    induction m with
    | zero => simpa using hInt 0 (Nat.zero_le N)
    | succ m ih =>
      have hmlt : m < N := Nat.lt_of_succ_le hm
      obtain ⟨heq, hintm⟩ := ih hmlt.le
      let S : Set Ω := {ω | m < τ ω}
      have hBS : MeasurableSet (B ∩ S) := hmeas m hmlt
      have hBSc : MeasurableSet (B ∩ Sᶜ) := hB.diff hBS |> fun h => by
        convert h using 1; ext ω; simp
      have hsplit : ∀ f : Ω → ℝ, IntegrableOn f B P →
          ∫ ω in B, f ω ∂P = (∫ ω in B ∩ S, f ω ∂P) + ∫ ω in B ∩ Sᶜ, f ω ∂P := by
        intro f hf
        have hunion : B = (B ∩ S) ∪ (B ∩ Sᶜ) := (inter_union_compl B S).symm
        have hdisj : Disjoint (B ∩ S) (B ∩ Sᶜ) :=
          disjoint_iff_inter_eq_empty.mpr (by ext ω; simp; tauto)
        conv_lhs => rw [hunion]
        exact setIntegral_union hdisj hBSc (hf.mono_set inter_subset_left)
          (hf.mono_set inter_subset_left)
      have honS1 : ∀ ω ∈ B ∩ S, M (min (τ ω) (m + 1)) ω = M (m + 1) ω :=
        fun ω hω => congrArg (M · ω) (min_eq_right (Nat.succ_le_of_lt hω.2))
      have honS0 : ∀ ω ∈ B ∩ S, M (min (τ ω) m) ω = M m ω :=
        fun ω hω => congrArg (M · ω) (min_eq_right hω.2.le)
      have honSc : ∀ ω ∈ B ∩ Sᶜ, M (min (τ ω) (m + 1)) ω = M (min (τ ω) m) ω := by
        intro ω hω
        have hle : τ ω ≤ m := le_of_not_gt hω.2
        rw [min_eq_left (hle.trans (Nat.le_succ m)), min_eq_left hle]
      have hint_next : IntegrableOn (fun ω => M (min (τ ω) (m + 1)) ω) B P := by
        have hunion : B = (B ∩ S) ∪ (B ∩ Sᶜ) := (inter_union_compl B S).symm
        rw [hunion]
        refine IntegrableOn.union ?_ ?_
        · exact ((hInt (m + 1) hm).mono_set inter_subset_left).congr_fun
            (fun ω hω => (honS1 ω hω).symm) hBS
        · exact (hintm.mono_set inter_subset_left).congr_fun
            (fun ω hω => (honSc ω hω).symm) hBSc
      refine ⟨?_, hint_next⟩
      rw [hsplit _ hint_next, setIntegral_congr_fun hBS honS1, hstep m hmlt,
          ← setIntegral_congr_fun hBS honS0, setIntegral_congr_fun hBSc honSc,
          ← hsplit _ hintm, heq]
  have hN := (hind N le_rfl).1
  simpa only [fun ω => min_eq_left (hτ ω)] using hN

lemma discrete_opt_stop_le {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℕ) (τ : Ω → ℕ) (M : ℕ → Ω → ℝ) (B : Set Ω)
    (hInt : ∀ j ≤ N, IntegrableOn (M j) B P)
    (hstep : ∀ j < N, ∫ ω in B ∩ {ω | j < τ ω}, M (j + 1) ω ∂P ≤
      ∫ ω in B ∩ {ω | j < τ ω}, M j ω ∂P)
    (hmeas : ∀ j < N, MeasurableSet (B ∩ {ω | j < τ ω}))
    (hB : MeasurableSet B) (hτ : ∀ ω, τ ω ≤ N) :
    ∫ ω in B, M (τ ω) ω ∂P ≤ ∫ ω in B, M 0 ω ∂P := by
  have hind : ∀ m ≤ N, (∫ ω in B, M (min (τ ω) m) ω ∂P ≤ ∫ ω in B, M 0 ω ∂P) ∧
      IntegrableOn (fun ω => M (min (τ ω) m) ω) B P := by
    intro m hm
    induction m with
    | zero => simpa using hInt 0 (Nat.zero_le N)
    | succ m ih =>
      have hmlt : m < N := Nat.lt_of_succ_le hm
      obtain ⟨hle, hintm⟩ := ih hmlt.le
      let S : Set Ω := {ω | m < τ ω}
      have hBS : MeasurableSet (B ∩ S) := hmeas m hmlt
      have hBSc : MeasurableSet (B ∩ Sᶜ) := by
        convert hB.diff hBS using 1; ext ω; simp
      have hsplit : ∀ f : Ω → ℝ, IntegrableOn f B P →
          ∫ ω in B, f ω ∂P = (∫ ω in B ∩ S, f ω ∂P) + ∫ ω in B ∩ Sᶜ, f ω ∂P := by
        intro f hf
        have hunion : B = (B ∩ S) ∪ (B ∩ Sᶜ) := (inter_union_compl B S).symm
        have hdisj : Disjoint (B ∩ S) (B ∩ Sᶜ) :=
          disjoint_iff_inter_eq_empty.mpr (by ext ω; simp; tauto)
        conv_lhs => rw [hunion]
        exact setIntegral_union hdisj hBSc (hf.mono_set inter_subset_left)
          (hf.mono_set inter_subset_left)
      have honS1 : ∀ ω ∈ B ∩ S, M (min (τ ω) (m + 1)) ω = M (m + 1) ω :=
        fun ω hω => congrArg (M · ω) (min_eq_right (Nat.succ_le_of_lt hω.2))
      have honS0 : ∀ ω ∈ B ∩ S, M (min (τ ω) m) ω = M m ω :=
        fun ω hω => congrArg (M · ω) (min_eq_right hω.2.le)
      have honSc : ∀ ω ∈ B ∩ Sᶜ, M (min (τ ω) (m + 1)) ω = M (min (τ ω) m) ω := by
        intro ω hω
        have hle' : τ ω ≤ m := le_of_not_gt hω.2
        rw [min_eq_left (hle'.trans (Nat.le_succ m)), min_eq_left hle']
      have hint_next : IntegrableOn (fun ω => M (min (τ ω) (m + 1)) ω) B P := by
        rw [(inter_union_compl B S).symm]
        exact IntegrableOn.union
          (((hInt (m + 1) hm).mono_set inter_subset_left).congr_fun
            (fun ω hω => (honS1 ω hω).symm) hBS)
          ((hintm.mono_set inter_subset_left).congr_fun
            (fun ω hω => (honSc ω hω).symm) hBSc)
      refine ⟨?_, hint_next⟩
      rw [hsplit _ hint_next, setIntegral_congr_fun hBS honS1, setIntegral_congr_fun hBSc honSc]
      linarith [hstep m hmlt, setIntegral_congr_fun (μ := P) hBS honS0, hsplit _ hintm, hle]
  simpa only [fun ω => min_eq_left (hτ ω)] using (hind N le_rfl).1

lemma measurable_joint_process {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ}
    (hX : IsContinuousNonnegProcess X) :
    Measurable (fun p : ℝ × Ω => X p.2 (Real.toNNReal p.1)) := by
  let approx : ℕ → ℝ × Ω → ℝ := fun n p =>
    if p.1 ≤ 0 then X p.2 0
    else X p.2 (Real.toNNReal ((⌊p.1 * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n))
  have hmeas : ∀ n, Measurable (approx n) := by
    intro n
    refine Measurable.ite (measurableSet_Iic.preimage measurable_fst)
      ((hX.2.2 0).comp measurable_snd) ?_
    have hfl : Measurable (fun p : ℝ × Ω => ⌊p.1 * (2 : ℝ) ^ n⌋) :=
      Int.measurable_floor.comp (measurable_fst.mul_const _)
    have hpart : ∀ k : ℤ, Measurable (fun p : ℝ × Ω =>
        X p.2 (Real.toNNReal ((k : ℝ) / (2 : ℝ) ^ n))) :=
      fun k => (hX.2.2 _).comp measurable_snd
    refine fun A hA => ?_
    have heq : (fun p : ℝ × Ω =>
        X p.2 (Real.toNNReal ((⌊p.1 * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n))) ⁻¹' A =
        ⋃ k : ℤ, (fun p : ℝ × Ω => ⌊p.1 * (2 : ℝ) ^ n⌋) ⁻¹' {k} ∩
          (fun p : ℝ × Ω => X p.2 (Real.toNNReal ((k : ℝ) / (2 : ℝ) ^ n))) ⁻¹' A := by
      ext p; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, hk, h⟩ => hk.symm ▸ h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun k => (hfl (measurableSet_singleton k)).inter (hpart k hA)
  have htend : ∀ p : ℝ × Ω, Tendsto (fun n => approx n p) atTop (𝓝 (X p.2 (Real.toNNReal p.1))) := by
    intro ⟨s, ω⟩
    by_cases hs : s ≤ 0
    · simp [approx, hs, Real.toNNReal_of_nonpos hs]
    · push Not at hs
      simp only [approx, not_le_of_gt hs, ↓reduceIte]
      refine ((hX.1 ω).continuousAt.tendsto).comp (continuous_real_toNNReal.continuousAt.tendsto.comp ?_)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun n : ℕ => s - 1 / (2 : ℝ) ^ n) ?_ tendsto_const_nhds
        (fun n => ?_) (fun n => ?_)
      · simpa using (tendsto_const_nhds (x := s)).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
      · have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        dsimp only; rw [sub_div' (ne_of_gt hpos), div_le_div_iff_of_pos_right hpos]
        linarith [Int.sub_one_lt_floor (s * (2 : ℝ) ^ n)]
      · have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        rw [div_le_iff₀ hpos]; exact Int.floor_le (s * (2 : ℝ) ^ n)
  exact measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.mpr htend)

lemma integral_prob_zero_eq_zero {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0 → ℝ} (hX : IsContinuousNonnegProcess X)
    (hnull : HasNullZeroSet P X) (t₀ : ℝ≥0) :
    ∫⁻ s in Icc (0 : ℝ) (t₀ : ℝ), P {ω | X ω (Real.toNNReal s) = 0} ∂volume = 0 := by
  let μs : Measure ℝ := volume.restrict (Icc (0 : ℝ) (t₀ : ℝ))
  have hjm : MeasurableSet {p : ℝ × Ω | X p.2 (Real.toNNReal p.1) = 0} :=
    isClosed_singleton.measurableSet.preimage (measurable_joint_process hX)
  have h1 : ∫⁻ s, P {ω | X ω (Real.toNNReal s) = 0} ∂μs =
      ∫⁻ s, ∫⁻ ω, ({p : ℝ × Ω | X p.2 (Real.toNNReal p.1) = 0}).indicator 1 (s, ω) ∂P ∂μs := by
    refine lintegral_congr fun s => ?_
    have hs : MeasurableSet {ω | X ω (Real.toNNReal s) = 0} :=
      isClosed_singleton.measurableSet.preimage (hX.2.2 _)
    rw [← lintegral_indicator_one hs]; rfl
  have hfm : Measurable (fun p : ℝ × Ω =>
      ({p : ℝ × Ω | X p.2 (Real.toNNReal p.1) = 0}).indicator (1 : ℝ × Ω → ℝ≥0∞) p) :=
    measurable_const.indicator hjm
  rw [h1, lintegral_lintegral_swap hfm.aemeasurable]
  refine (lintegral_eq_zero_iff hfm.lintegral_prod_left).mpr ?_
  filter_upwards [hnull] with ω hω
  have hsub : {s : ℝ | s ∈ Icc (0 : ℝ) (t₀ : ℝ) ∧ X ω (Real.toNNReal s) = 0} ⊆
      {t : ℝ | ∃ ht : 0 ≤ t, X ω ⟨t, ht⟩ = 0} := by
    rintro s ⟨hs, h0⟩; refine ⟨hs.1, ?_⟩
    have : (⟨s, hs.1⟩ : ℝ≥0) = Real.toNNReal s := by ext; simp [hs.1]
    rwa [this]
  have hs_meas : MeasurableSet {s : ℝ | X ω (Real.toNNReal s) = 0} :=
    isClosed_singleton.measurableSet.preimage ((hX.1 ω).comp continuous_real_toNNReal).measurable
  have hind : (fun s => ({p : ℝ × Ω | X p.2 (Real.toNNReal p.1) = 0}).indicator (1 : ℝ × Ω → ℝ≥0∞) (s, ω)) =
      ({s : ℝ | X ω (Real.toNNReal s) = 0}).indicator 1 := rfl
  rw [hind, lintegral_indicator_one hs_meas, Measure.restrict_apply hs_meas, inter_comm]
  exact measure_mono_null hsub hω

lemma ae_prob_zero_eq_zero {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0 → ℝ} (hX : IsContinuousNonnegProcess X)
    (hnull : HasNullZeroSet P X) (t₀ : ℝ≥0) :
    ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (t₀ : ℝ))), P {ω | X ω (Real.toNNReal s) = 0} = 0 := by
  have hm : Measurable (fun s : ℝ => P {ω | X ω (Real.toNNReal s) = 0}) := by
    have hjm : MeasurableSet {p : ℝ × Ω | X p.2 (Real.toNNReal p.1) = 0} :=
      isClosed_singleton.measurableSet.preimage (measurable_joint_process hX)
    have hfm : Measurable (fun p : ℝ × Ω =>
        ({p : ℝ × Ω | X p.2 (Real.toNNReal p.1) = 0}).indicator (1 : ℝ × Ω → ℝ≥0∞) p) :=
      measurable_const.indicator hjm
    have heq : (fun s : ℝ => P {ω | X ω (Real.toNNReal s) = 0}) =
        fun s : ℝ => ∫⁻ ω, ({p : ℝ × Ω | X p.2 (Real.toNNReal p.1) = 0}).indicator
          (1 : ℝ × Ω → ℝ≥0∞) (s, ω) ∂P := funext fun s => by
      have hs : MeasurableSet {ω | X ω (Real.toNNReal s) = 0} :=
        isClosed_singleton.measurableSet.preimage (hX.2.2 _)
      rw [← lintegral_indicator_one hs]; rfl
    rw [heq]; exact hfm.lintegral_prod_right'
  exact (lintegral_eq_zero_iff hm).mp (integral_prob_zero_eq_zero hX hnull t₀)

/-! ### Section 2. Exact BESQ moments and uniform hitting-time survival bound -/

/-- Alternating Taylor remainder theorem for `g 0, ..., g 5` satisfying `g_k' = -g_{k+1}`
and `0 ≤ g_k α ≤ g_k 0` on `[0, ∞)`. -/
lemma ae_eq_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    {f g : ι → α → ℝ} (h : ∀ i ∈ s, f i =ᵐ[μ] g i) :
    (fun x => ∑ i ∈ s, f i x) =ᵐ[μ] (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [Finset.sum_insert ha, hx1, hx2]

lemma lintegral_mul_eq_of_sub_sigma {α : Type*} {m m0 : MeasurableSpace α}
    (hm : m ≤ m0) (μ : @Measure α m0) {v : α → ℝ≥0∞} (hv : Measurable[m] v)
    {g₁ g₂ : α → ℝ≥0∞} (hg₁ : @Measurable α ℝ≥0∞ m0 _ g₁) (hg₂ : @Measurable α ℝ≥0∞ m0 _ g₂)
    (heq : ∀ S, MeasurableSet[m] S → @lintegral α m0 (μ.restrict S) g₁ =
      @lintegral α m0 (μ.restrict S) g₂) :
    @lintegral α m0 μ (fun x => v x * g₁ x) = @lintegral α m0 μ (fun x => v x * g₂ x) := by
  let _ : MeasurableSpace α := m0
  let ψ : ℕ → SimpleFunc ℝ≥0∞ ℝ≥0∞ := SimpleFunc.eapprox id
  have hvm : Measurable v := hv.mono hm le_rfl
  have hsup : ∀ g : α → ℝ≥0∞, Measurable g →
      ∫⁻ x, v x * g x ∂μ = ⨆ n, ∫⁻ x, ψ n (v x) * g x ∂μ := fun g hgm => by
    have hmn : ∀ n, Measurable (fun x => ψ n (v x) * g x) :=
      fun n => ((ψ n).measurable.comp hvm).mul hgm
    rw [← lintegral_iSup hmn
      (fun n k hnk x => mul_le_mul_of_nonneg_right (SimpleFunc.monotone_eapprox id hnk (v x)) zero_le)]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.iSup_mul]
    exact congrArg (· * g x) (SimpleFunc.iSup_eapprox_apply measurable_id (v x)).symm
  have hfin : ∀ (n : ℕ) (g : α → ℝ≥0∞), Measurable g →
      ∫⁻ x, ψ n (v x) * g x ∂μ =
        ∑ c ∈ (ψ n).range, c * ∫⁻ x in v ⁻¹' (ψ n ⁻¹' {c}), g x ∂μ := fun n g hgm => by
    have hpt : ∀ x, ψ n (v x) * g x =
        ∑ c ∈ (ψ n).range, (v ⁻¹' (ψ n ⁻¹' {c})).indicator (fun y => c * g y) x := fun x => by
      symm; rw [Finset.sum_eq_single (ψ n (v x))]
      · simp
      · intro b _ hb; exact indicator_of_notMem (fun h => hb h.symm) _
      · intro hc; exact absurd ((ψ n).mem_range_self (v x)) hc
    simp_rw [hpt]
    rw [lintegral_finsetSum _ fun c _ =>
      (hgm.const_mul c).indicator (hm _ (hv ((ψ n).measurableSet_fiber c)))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [lintegral_indicator (hm _ (hv ((ψ n).measurableSet_fiber c))), lintegral_const_mul c hgm]
  rw [hsup g₁ hg₁, hsup g₂ hg₂]
  refine iSup_congr fun n => ?_
  rw [hfin n g₁ hg₁, hfin n g₂ hg₂]
  exact Finset.sum_congr rfl fun c _ => congrArg (c * ·) (heq _ (hv ((ψ n).measurableSet_fiber c)))

lemma lintegral_mul_eq_lintegral_of_sub_sigma {α : Type*} {m m0 : MeasurableSpace α}
    (hm : m ≤ m0) (μ ν : @Measure α m0) {u : α → ℝ≥0∞} (hu : @Measurable α ℝ≥0∞ m0 _ u)
    {v : α → ℝ≥0∞} (hv : Measurable[m] v)
    (heq : ∀ S, MeasurableSet[m] S → @lintegral α m0 (μ.restrict S) u = ν S) :
    @lintegral α m0 μ (fun x => u x * v x) = @lintegral α m0 ν v := by
  let _ : MeasurableSpace α := m0
  let ψ : ℕ → SimpleFunc ℝ≥0∞ ℝ≥0∞ := SimpleFunc.eapprox id
  have hvm : Measurable v := hv.mono hm le_rfl
  have hL : ∫⁻ x, u x * v x ∂μ = ⨆ n, ∫⁻ x, u x * ψ n (v x) ∂μ := by
    have hmn : ∀ n, Measurable (fun x => u x * ψ n (v x)) :=
      fun n => hu.mul ((ψ n).measurable.comp hvm)
    rw [← lintegral_iSup hmn
      (fun n k hnk x => mul_le_mul_of_nonneg_left (SimpleFunc.monotone_eapprox id hnk (v x)) zero_le)]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.mul_iSup]
    exact congrArg (u x * ·) (SimpleFunc.iSup_eapprox_apply measurable_id (v x)).symm
  have hR : ∫⁻ x, v x ∂ν = ⨆ n, ∫⁻ x, ψ n (v x) ∂ν := by
    have hcomp : ∀ n, Measurable (fun x => ψ n (v x)) := fun n => (ψ n).measurable.comp hvm
    rw [← lintegral_iSup hcomp
      (fun n k hnk x => SimpleFunc.monotone_eapprox id hnk (v x))]
    refine lintegral_congr fun x => ?_
    rw [SimpleFunc.iSup_eapprox_apply measurable_id]; rfl
  rw [hL, hR]
  refine iSup_congr fun n => ?_
  have h1 : ∀ x, u x * ψ n (v x) =
      ∑ c ∈ (ψ n).range, (v ⁻¹' (ψ n ⁻¹' {c})).indicator (fun y => c * u y) x := fun x => by
    symm; rw [Finset.sum_eq_single (ψ n (v x))]
    · simp [mul_comm]
    · intro b _ hb; exact indicator_of_notMem (fun h => hb h.symm) _
    · intro hc; exact absurd ((ψ n).mem_range_self (v x)) hc
  have h2 : ∀ x, ψ n (v x) =
      ∑ c ∈ (ψ n).range, (v ⁻¹' (ψ n ⁻¹' {c})).indicator (fun _ => c) x := fun x => by
    symm; rw [Finset.sum_eq_single (ψ n (v x))]
    · simp
    · intro b _ hb; exact indicator_of_notMem (fun h => hb h.symm) _
    · intro hc; exact absurd ((ψ n).mem_range_self (v x)) hc
  simp_rw [h1, h2]
  rw [lintegral_finsetSum _ fun c _ =>
        (hu.const_mul c).indicator (hm _ (hv ((ψ n).measurableSet_fiber c))),
      lintegral_finsetSum _ fun c _ =>
        measurable_const.indicator (hm _ (hv ((ψ n).measurableSet_fiber c)))]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hSc := hm _ (hv ((ψ n).measurableSet_fiber c))
  rw [lintegral_indicator hSc, lintegral_const_mul c hu, lintegral_indicator_const hSc,
      heq _ (hv ((ψ n).measurableSet_fiber c))]

lemma alt_taylor_bounds {g : Fin 6 → ℝ → ℝ}
    (hd : ∀ k : Fin 5, ∀ α ≥ (0 : ℝ), HasDerivAt (g k.castSucc) (-g k.succ α) α)
    (hb : ∀ k : Fin 6, ∀ α ≥ (0 : ℝ), 0 ≤ g k α ∧ g k α ≤ g k 0) :
    ∀ α > (0 : ℝ),
      (0 ≤ (g 0 0 - g 0 α) / α ∧ (g 0 0 - g 0 α) / α ≤ g 1 0 ∧
        g 1 0 - (g 0 0 - g 0 α) / α ≤ α * g 2 0) ∧
      (0 ≤ 2 * (g 0 α - g 0 0 + α * g 1 0) / α ^ 2 ∧
        2 * (g 0 α - g 0 0 + α * g 1 0) / α ^ 2 ≤ g 2 0 ∧
        g 2 0 - 2 * (g 0 α - g 0 0 + α * g 1 0) / α ^ 2 ≤ α * g 3 0) ∧
      (0 ≤ 6 * (g 0 0 - α * g 1 0 + α ^ 2 / 2 * g 2 0 - g 0 α) / α ^ 3 ∧
        6 * (g 0 0 - α * g 1 0 + α ^ 2 / 2 * g 2 0 - g 0 α) / α ^ 3 ≤ g 3 0 ∧
        g 3 0 - 6 * (g 0 0 - α * g 1 0 + α ^ 2 / 2 * g 2 0 - g 0 α) / α ^ 3 ≤ α * g 4 0) ∧
      (0 ≤ 24 * (g 0 α - g 0 0 + α * g 1 0 - α ^ 2 / 2 * g 2 0 + α ^ 3 / 6 * g 3 0) / α ^ 4 ∧
        24 * (g 0 α - g 0 0 + α * g 1 0 - α ^ 2 / 2 * g 2 0 + α ^ 3 / 6 * g 3 0) / α ^ 4 ≤
          g 4 0 ∧
        g 4 0 - 24 * (g 0 α - g 0 0 + α * g 1 0 - α ^ 2 / 2 * g 2 0 + α ^ 3 / 6 * g 3 0) /
          α ^ 4 ≤ α * g 5 0) := by
  have nonneg_of_deriv : ∀ F F' : ℝ → ℝ, F 0 = 0 →
      (∀ t ≥ (0 : ℝ), HasDerivAt F (F' t) t) → (∀ t ≥ (0 : ℝ), 0 ≤ F' t) →
      ∀ t ≥ (0 : ℝ), 0 ≤ F t := by
    intro F F' hF0 hFd hF' t ht
    have hmono : MonotoneOn F (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x hx => (hFd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hFd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hFd x (interior_subset hx)).deriv]; exact hF' x (interior_subset hx))
    simpa [hF0] using hmono (mem_Ici.mpr le_rfl) ht ht
  -- Build step-by-step nonnegativity of R_k and (α^k / k!) g_k 0 - R_k for all k = 1..5
  have h1_lo : ∀ t ≥ (0 : ℝ), 0 ≤ g 0 0 - g 0 t := fun t ht =>
    nonneg_of_deriv (fun s => g 0 0 - g 0 s) (fun s => g 1 s) (sub_self _)
      (fun s hs => by simpa using (hd 0 s hs).const_sub (g 0 0))
      (fun s hs => (hb 1 s hs).1) t ht
  have h1_hi : ∀ t ≥ (0 : ℝ), 0 ≤ g 0 t - g 0 0 + t * g 1 0 := fun t ht =>
    nonneg_of_deriv (fun s => g 0 s - g 0 0 + s * g 1 0) (fun s => g 1 0 - g 1 s) (by ring)
      (fun s hs => by
        exact (((hd 0 s hs).sub_const (g 0 0)).add
          ((hasDerivAt_id' s).mul_const (g 1 0))).congr_deriv (by push_cast; ring))
      (fun s hs => sub_nonneg.mpr (hb 1 s hs).2) t ht
  -- Similarly for index shifts k = 1, 2, 3, 4: g k 0 - g k t ≤ t * g (k+1) 0
  have hstep_hi : ∀ k : Fin 5, ∀ t ≥ (0 : ℝ), g k.castSucc 0 - g k.castSucc t ≤ t * g k.succ 0 := by
    intro k t ht
    have := nonneg_of_deriv (fun s => g k.castSucc s - g k.castSucc 0 + s * g k.succ 0)
      (fun s => g k.succ 0 - g k.succ s) (by ring)
      (fun s hs => by
        exact (((hd k s hs).sub_const (g k.castSucc 0)).add
          ((hasDerivAt_id' s).mul_const (g k.succ 0))).congr_deriv (by ring))
      (fun s hs => sub_nonneg.mpr (hb k.succ s hs).2) t ht
    linarith
  have h2_hi : ∀ t ≥ (0 : ℝ), 0 ≤ g 0 0 - t * g 1 0 + t ^ 2 / 2 * g 2 0 - g 0 t := fun t ht =>
    nonneg_of_deriv (fun s => g 0 0 - s * g 1 0 + s ^ 2 / 2 * g 2 0 - g 0 s)
      (fun s => s * g 2 0 - (g 1 0 - g 1 s)) (by ring)
      (fun s hs => by
        have hp : HasDerivAt (fun r : ℝ => r ^ 2 / 2 * g 2 0) (s * g 2 0) s := by
          exact ((((hasDerivAt_pow 2 s).div_const 2).mul_const (g 2 0))).congr_deriv (by push_cast; ring)
        exact ((((hasDerivAt_const s (g 0 0)).sub ((hasDerivAt_id' s).mul_const (g 1 0))).add hp).sub
          (hd 0 s hs)).congr_deriv (by push_cast; ring))
      (fun s hs => sub_nonneg.mpr (hstep_hi 1 s hs)) t ht
  have h2_rem : ∀ k : Fin 4, ∀ t ≥ (0 : ℝ),
      g k.castSucc.castSucc t - g k.castSucc.castSucc 0 + t * g k.succ.castSucc 0 ≤
        t ^ 2 / 2 * g k.succ.succ 0 := by
    intro k t ht
    have := nonneg_of_deriv
      (fun s => g k.castSucc.castSucc 0 - s * g k.succ.castSucc 0 +
        s ^ 2 / 2 * g k.succ.succ 0 - g k.castSucc.castSucc s)
      (fun s => s * g k.succ.succ 0 - (g k.succ.castSucc 0 - g k.succ.castSucc s)) (by ring)
      (fun s hs => by
        have hp : HasDerivAt (fun r : ℝ => r ^ 2 / 2 * g k.succ.succ 0)
            (s * g k.succ.succ 0) s := by
          exact ((((hasDerivAt_pow 2 s).div_const 2).mul_const (g k.succ.succ 0))).congr_deriv (by push_cast; ring)
        exact ((((hasDerivAt_const s _).sub ((hasDerivAt_id' s).mul_const _)).add hp).sub
          (hd k.castSucc s hs)).congr_deriv (by simp only [Fin.succ_castSucc]; push_cast; ring))
      (fun s hs => sub_nonneg.mpr (hstep_hi k.succ s hs)) t ht
    linarith
  have h3_rem : ∀ k : Fin 3, ∀ t ≥ (0 : ℝ),
      0 ≤ g k.castSucc.castSucc.castSucc t - g k.castSucc.castSucc.castSucc 0 +
        t * g k.succ.castSucc.castSucc 0 - t ^ 2 / 2 * g k.succ.succ.castSucc 0 +
        t ^ 3 / 6 * g k.succ.succ.succ 0 := by
    intro k t ht
    refine nonneg_of_deriv
      (fun s => g k.castSucc.castSucc.castSucc s - g k.castSucc.castSucc.castSucc 0 +
        s * g k.succ.castSucc.castSucc 0 - s ^ 2 / 2 * g k.succ.succ.castSucc 0 +
        s ^ 3 / 6 * g k.succ.succ.succ 0)
      (fun s => s ^ 2 / 2 * g k.succ.succ.succ 0 -
        (g k.succ.castSucc.castSucc s - g k.succ.castSucc.castSucc 0 +
          s * g k.succ.succ.castSucc 0)) (by ring) (fun s hs => ?_)
      (fun s hs => sub_nonneg.mpr (h2_rem k.succ s hs)) t ht
    have hp2 : HasDerivAt (fun r : ℝ => r ^ 2 / 2 * g k.succ.succ.castSucc 0)
        (s * g k.succ.succ.castSucc 0) s := by
      exact ((((hasDerivAt_pow 2 s).div_const 2).mul_const _)).congr_deriv (by push_cast; ring)
    have hp3 : HasDerivAt (fun r : ℝ => r ^ 3 / 6 * g k.succ.succ.succ 0)
        (s ^ 2 / 2 * g k.succ.succ.succ 0) s := by
      exact ((((hasDerivAt_pow 3 s).div_const 6).mul_const _)).congr_deriv (by push_cast; ring)
    exact (((((hd k.castSucc.castSucc s hs).sub_const _).add
      ((hasDerivAt_id' s).mul_const _)).sub hp2).add hp3).congr_deriv
      (by simp only [Fin.succ_castSucc]; push_cast; ring)
  have h4_rem : ∀ k : Fin 2, ∀ t ≥ (0 : ℝ),
      0 ≤ g k.castSucc.castSucc.castSucc.castSucc 0 -
        t * g k.succ.castSucc.castSucc.castSucc 0 +
        t ^ 2 / 2 * g k.succ.succ.castSucc.castSucc 0 -
        t ^ 3 / 6 * g k.succ.succ.succ.castSucc 0 +
        t ^ 4 / 24 * g k.succ.succ.succ.succ 0 -
        g k.castSucc.castSucc.castSucc.castSucc t := by
    intro k t ht
    refine nonneg_of_deriv
      (fun s => g k.castSucc.castSucc.castSucc.castSucc 0 -
        s * g k.succ.castSucc.castSucc.castSucc 0 +
        s ^ 2 / 2 * g k.succ.succ.castSucc.castSucc 0 -
        s ^ 3 / 6 * g k.succ.succ.succ.castSucc 0 +
        s ^ 4 / 24 * g k.succ.succ.succ.succ 0 -
        g k.castSucc.castSucc.castSucc.castSucc s)
      (fun s => g k.succ.castSucc.castSucc.castSucc s -
        g k.succ.castSucc.castSucc.castSucc 0 +
        s * g k.succ.succ.castSucc.castSucc 0 -
        s ^ 2 / 2 * g k.succ.succ.succ.castSucc 0 +
        s ^ 3 / 6 * g k.succ.succ.succ.succ 0) (by ring) (fun s hs => ?_)
      (fun s hs => h3_rem k.succ s hs) t ht
    have hp2 : HasDerivAt (fun r : ℝ => r ^ 2 / 2 * g k.succ.succ.castSucc.castSucc 0)
        (s * g k.succ.succ.castSucc.castSucc 0) s := by
      exact ((((hasDerivAt_pow 2 s).div_const 2).mul_const _)).congr_deriv (by push_cast; ring)
    have hp3 : HasDerivAt (fun r : ℝ => r ^ 3 / 6 * g k.succ.succ.succ.castSucc 0)
        (s ^ 2 / 2 * g k.succ.succ.succ.castSucc 0) s := by
      exact ((((hasDerivAt_pow 3 s).div_const 6).mul_const _)).congr_deriv (by push_cast; ring)
    have hp4 : HasDerivAt (fun r : ℝ => r ^ 4 / 24 * g k.succ.succ.succ.succ 0)
        (s ^ 3 / 6 * g k.succ.succ.succ.succ 0) s := by
      exact ((((hasDerivAt_pow 4 s).div_const 24).mul_const _)).congr_deriv (by push_cast; ring)
    exact ((((((hasDerivAt_const s _).sub ((hasDerivAt_id' s).mul_const _)).add hp2).sub hp3).add
      hp4).sub (hd k.castSucc.castSucc.castSucc s hs)).congr_deriv
      (by simp only [Fin.succ_castSucc]; push_cast; ring)
  have h5_rem : ∀ t ≥ (0 : ℝ),
      0 ≤ g 0 t - g 0 0 + t * g 1 0 - t ^ 2 / 2 * g 2 0 + t ^ 3 / 6 * g 3 0 -
        t ^ 4 / 24 * g 4 0 + t ^ 5 / 120 * g 5 0 := fun t ht => by
    refine nonneg_of_deriv
      (fun s => g 0 s - g 0 0 + s * g 1 0 - s ^ 2 / 2 * g 2 0 + s ^ 3 / 6 * g 3 0 -
        s ^ 4 / 24 * g 4 0 + s ^ 5 / 120 * g 5 0)
      (fun s => g 1 0 - s * g 2 0 + s ^ 2 / 2 * g 3 0 - s ^ 3 / 6 * g 4 0 +
        s ^ 4 / 24 * g 5 0 - g 1 s) (by ring) (fun s hs => ?_)
      (fun s hs => h4_rem 1 s hs) t ht
    have hp2 : HasDerivAt (fun r : ℝ => r ^ 2 / 2 * g 2 0) (s * g 2 0) s := by
      exact ((((hasDerivAt_pow 2 s).div_const 2).mul_const _)).congr_deriv (by push_cast; ring)
    have hp3 : HasDerivAt (fun r : ℝ => r ^ 3 / 6 * g 3 0) (s ^ 2 / 2 * g 3 0) s := by
      exact ((((hasDerivAt_pow 3 s).div_const 6).mul_const _)).congr_deriv (by push_cast; ring)
    have hp4 : HasDerivAt (fun r : ℝ => r ^ 4 / 24 * g 4 0) (s ^ 3 / 6 * g 4 0) s := by
      exact ((((hasDerivAt_pow 4 s).div_const 24).mul_const _)).congr_deriv (by push_cast; ring)
    have hp5 : HasDerivAt (fun r : ℝ => r ^ 5 / 120 * g 5 0) (s ^ 4 / 24 * g 5 0) s := by
      exact ((((hasDerivAt_pow 5 s).div_const 120).mul_const _)).congr_deriv (by push_cast; ring)
    exact (((((((hd 0 s hs).sub_const _).add ((hasDerivAt_id' s).mul_const _)).sub hp2).add
      hp3).sub hp4).add hp5).congr_deriv (by push_cast; ring)
  intro α hα
  have hα0 : 0 ≤ α := hα.le
  have p1 := h1_lo α hα0
  have p2 := h1_hi α hα0
  have p3 := h2_hi α hα0
  have p4 := h3_rem 0 α hα0
  have p5 := h4_rem 0 α hα0
  have p6 := h5_rem α hα0
  have q2 := (hb 2 0 le_rfl).1
  have q3 := (hb 3 0 le_rfl).1
  have q4 := (hb 4 0 le_rfl).1
  have q5 := (hb 5 0 le_rfl).1
  change 0 ≤ g 0 α - g 0 0 + α * g 1 0 - α ^ 2 / 2 * g 2 0 + α ^ 3 / 6 * g 3 0 at p4
  change 0 ≤ g 0 0 - α * g 1 0 + α ^ 2 / 2 * g 2 0 - α ^ 3 / 6 * g 3 0 +
    α ^ 4 / 24 * g 4 0 - g 0 α at p5
  have hα2 : 0 < α ^ 2 := by positivity
  have hα3 : 0 < α ^ 3 := by positivity
  have hα4 : 0 < α ^ 4 := by positivity
  refine ⟨⟨div_nonneg p1 hα0, (div_le_iff₀ hα).mpr (by linarith), ?_⟩,
          ⟨div_nonneg (by linarith) hα2.le, (div_le_iff₀ hα2).mpr (by linarith), ?_⟩,
          ⟨div_nonneg (by linarith) hα3.le, (div_le_iff₀ hα3).mpr (by linarith), ?_⟩,
          ⟨div_nonneg (by linarith) hα4.le, (div_le_iff₀ hα4).mpr (by linarith), ?_⟩⟩
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hα]; nlinarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hα2]; nlinarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hα3]; nlinarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hα4]; nlinarith

lemma exp_alt_taylor {y : ℝ} (hy : 0 ≤ y) {α : ℝ} (hα : 0 < α) :
    (0 ≤ (1 - Real.exp (-α * y)) / α ∧ (1 - Real.exp (-α * y)) / α ≤ y ∧
      y - (1 - Real.exp (-α * y)) / α ≤ α * y ^ 2) ∧
    (0 ≤ 2 * (Real.exp (-α * y) - 1 + α * y) / α ^ 2 ∧
      2 * (Real.exp (-α * y) - 1 + α * y) / α ^ 2 ≤ y ^ 2 ∧
      y ^ 2 - 2 * (Real.exp (-α * y) - 1 + α * y) / α ^ 2 ≤ α * y ^ 3) ∧
    (0 ≤ 6 * (1 - α * y + α ^ 2 / 2 * y ^ 2 - Real.exp (-α * y)) / α ^ 3 ∧
      6 * (1 - α * y + α ^ 2 / 2 * y ^ 2 - Real.exp (-α * y)) / α ^ 3 ≤ y ^ 3 ∧
      y ^ 3 - 6 * (1 - α * y + α ^ 2 / 2 * y ^ 2 - Real.exp (-α * y)) / α ^ 3 ≤ α * y ^ 4) ∧
    (0 ≤ 24 * (Real.exp (-α * y) - 1 + α * y - α ^ 2 / 2 * y ^ 2 + α ^ 3 / 6 * y ^ 3) / α ^ 4 ∧
      24 * (Real.exp (-α * y) - 1 + α * y - α ^ 2 / 2 * y ^ 2 + α ^ 3 / 6 * y ^ 3) / α ^ 4 ≤
        y ^ 4 ∧
      y ^ 4 - 24 * (Real.exp (-α * y) - 1 + α * y - α ^ 2 / 2 * y ^ 2 + α ^ 3 / 6 * y ^ 3) /
        α ^ 4 ≤ α * y ^ 5) := by
  let g : Fin 6 → ℝ → ℝ := fun k t => y ^ k.1 * Real.exp (-t * y)
  have h := alt_taylor_bounds (g := g)
    (fun k t _ => by
      have he : HasDerivAt (fun r : ℝ => Real.exp (-r * y)) (-y * Real.exp (-t * y)) t := by
        have hlin : HasDerivAt (fun r : ℝ => -r * y) (-y) t :=
          ((hasDerivAt_id' t).neg.mul_const y).congr_deriv (by ring)
        exact ((Real.hasDerivAt_exp (-t * y)).comp t hlin).congr_deriv
          (show Real.exp (-t * y) * -y = -y * Real.exp (-t * y) by ring)
      simpa only [g, Fin.val_succ, pow_succ, Fin.val_castSucc, mul_assoc, mul_left_comm,
        mul_neg, neg_mul] using he.const_mul (y ^ k.1))
    (fun k t ht => ⟨mul_nonneg (pow_nonneg hy _) (Real.exp_nonneg _), by
      simpa only [g, neg_zero, zero_mul, Real.exp_zero, mul_one] using
        mul_le_of_le_one_right (pow_nonneg hy k.1)
          (Real.exp_le_one_iff.mpr (by nlinarith))⟩) α hα
  simpa [g] using h

noncomputable def lapKer (δ h z : ℝ) (k : ℕ) (α : ℝ) : ℝ :=
  (1 + 2 * α * h) ^ (-δ / 2 - (k : ℝ)) * Real.exp (-α * z / (1 + 2 * α * h))

lemma lapKer_zero_eq (δ h x α : ℝ) :
    lapKer δ h (x ^ 2) 0 α = besselSqLaplace δ h x α := by
  simp [lapKer, besselSqLaplace]

lemma lapKer_at_zero (δ h z : ℝ) (k : ℕ) : lapKer δ h z k 0 = 1 := by simp [lapKer]

lemma lapKer_bounds {δ h z : ℝ} (hδ : 0 < δ) (hh : 0 ≤ h) (hz : 0 ≤ z) (k : ℕ)
    {α : ℝ} (hα : 0 ≤ α) : 0 ≤ lapKer δ h z k α ∧ lapKer δ h z k α ≤ 1 := by
  have hden : 1 ≤ 1 + 2 * α * h := by nlinarith
  have hpow0 : 0 ≤ (1 + 2 * α * h) ^ (-δ / 2 - (k : ℝ)) :=
    Real.rpow_nonneg (by linarith) _
  have hpow1 : (1 + 2 * α * h) ^ (-δ / 2 - (k : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hden (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have hexp1 : Real.exp (-α * z / (1 + 2 * α * h)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))
  exact ⟨mul_nonneg hpow0 (Real.exp_nonneg _),
    mul_le_one₀ hpow1 (Real.exp_nonneg _) hexp1⟩

lemma hasDerivAt_lapKer {δ h z : ℝ} (hh : 0 ≤ h) (k : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    HasDerivAt (lapKer δ h z k)
      (-((δ + 2 * (k : ℝ)) * h * lapKer δ h z (k + 1) α + z * lapKer δ h z (k + 2) α)) α := by
  have hden_pos : 0 < 1 + 2 * α * h := by nlinarith
  have hd_den : HasDerivAt (fun r : ℝ => 1 + 2 * r * h) (2 * h) α := by
    exact (((hasDerivAt_id' α).const_mul 2 |>.mul_const h).const_add 1).congr_deriv (by ring)
  have hd_pow : HasDerivAt (fun r : ℝ => (1 + 2 * r * h) ^ (-δ / 2 - (k : ℝ)))
      ((-δ / 2 - (k : ℝ)) * (1 + 2 * α * h) ^ (-δ / 2 - (k : ℝ) - 1) * (2 * h)) α :=
    (hd_den.rpow_const (Or.inl hden_pos.ne')).congr_deriv (by ring)
  have hd_arg : HasDerivAt (fun r : ℝ => -r * z / (1 + 2 * r * h))
      (-z / (1 + 2 * α * h) ^ 2) α := by
    exact (((hasDerivAt_id' α).neg.mul_const z).div hd_den hden_pos.ne').congr_deriv
      (by simp only [Pi.neg_apply]; field_simp [hden_pos.ne']; ring)
  have hd_exp : HasDerivAt (fun r : ℝ => Real.exp (-r * z / (1 + 2 * r * h)))
      (Real.exp (-α * z / (1 + 2 * α * h)) * (-z / (1 + 2 * α * h) ^ 2)) α :=
    (Real.hasDerivAt_exp _).comp α hd_arg
  refine (hd_pow.mul hd_exp).congr_deriv ?_
  unfold lapKer
  have hp1 : (1 + 2 * α * h) ^ (-δ / 2 - ↑(k + 1)) =
      (1 + 2 * α * h) ^ (-δ / 2 - (k : ℝ) - 1) := by push_cast; ring_nf
  have hp2 : (1 + 2 * α * h) ^ (-δ / 2 - ↑(k + 2)) =
      (1 + 2 * α * h) ^ (-δ / 2 - (k : ℝ)) / (1 + 2 * α * h) ^ 2 := by
    rw [show -δ / 2 - (↑(k + 2) : ℝ) = (-δ / 2 - (k : ℝ)) - (2 : ℕ) by push_cast; ring,
        Real.rpow_sub hden_pos, Real.rpow_natCast]
  rw [hp1, hp2]; ring

noncomputable def besqMom (δ h z : ℝ) : Fin 5 → ℝ
  | 0 => 1
  | 1 => z + δ * h
  | 2 => z ^ 2 + (2 * δ + 4) * h * z + δ * (δ + 2) * h ^ 2
  | 3 => z ^ 3 + 3 * (δ + 4) * h * z ^ 2 + 3 * (δ + 2) * (δ + 4) * h ^ 2 * z +
      δ * (δ + 2) * (δ + 4) * h ^ 3
  | 4 => z ^ 4 + 4 * (δ + 6) * h * z ^ 3 + 6 * (δ + 4) * (δ + 6) * h ^ 2 * z ^ 2 +
      4 * (δ + 2) * (δ + 4) * (δ + 6) * h ^ 3 * z +
      δ * (δ + 2) * (δ + 4) * (δ + 6) * h ^ 4

noncomputable def besqDer (δ h z : ℝ) : Fin 6 → ℝ → ℝ
  | 0 => lapKer δ h z 0
  | 1 => fun α => δ * h * lapKer δ h z 1 α + z * lapKer δ h z 2 α
  | 2 => fun α => δ * (δ + 2) * h ^ 2 * lapKer δ h z 2 α +
      (2 * δ + 4) * h * z * lapKer δ h z 3 α + z ^ 2 * lapKer δ h z 4 α
  | 3 => fun α => δ * (δ + 2) * (δ + 4) * h ^ 3 * lapKer δ h z 3 α +
      3 * (δ + 2) * (δ + 4) * h ^ 2 * z * lapKer δ h z 4 α +
      3 * (δ + 4) * h * z ^ 2 * lapKer δ h z 5 α + z ^ 3 * lapKer δ h z 6 α
  | 4 => fun α => δ * (δ + 2) * (δ + 4) * (δ + 6) * h ^ 4 * lapKer δ h z 4 α +
      4 * (δ + 2) * (δ + 4) * (δ + 6) * h ^ 3 * z * lapKer δ h z 5 α +
      6 * (δ + 4) * (δ + 6) * h ^ 2 * z ^ 2 * lapKer δ h z 6 α +
      4 * (δ + 6) * h * z ^ 3 * lapKer δ h z 7 α + z ^ 4 * lapKer δ h z 8 α
  | 5 => fun α => δ * (δ + 2) * (δ + 4) * (δ + 6) * (δ + 8) * h ^ 5 * lapKer δ h z 5 α +
      5 * (δ + 2) * (δ + 4) * (δ + 6) * (δ + 8) * h ^ 4 * z * lapKer δ h z 6 α +
      10 * (δ + 4) * (δ + 6) * (δ + 8) * h ^ 3 * z ^ 2 * lapKer δ h z 7 α +
      10 * (δ + 6) * (δ + 8) * h ^ 2 * z ^ 3 * lapKer δ h z 8 α +
      5 * (δ + 8) * h * z ^ 4 * lapKer δ h z 9 α + z ^ 5 * lapKer δ h z 10 α

lemma besqDer_hasDeriv {δ h z : ℝ} (hh : 0 ≤ h) (k : Fin 5) {α : ℝ} (hα : 0 ≤ α) :
    HasDerivAt (besqDer δ h z k.castSucc) (-besqDer δ h z k.succ α) α := by
  have d := fun m => hasDerivAt_lapKer (δ := δ) (z := z) hh m hα
  fin_cases k
  · simpa [besqDer] using d 0
  · exact (((d 1).const_mul (δ * h)).add ((d 2).const_mul z)).congr_deriv
      (by simp only [Fin.succ_mk, besqDer]; push_cast; ring)
  · exact ((((d 2).const_mul (δ * (δ + 2) * h ^ 2)).add
      ((d 3).const_mul ((2 * δ + 4) * h * z))).add ((d 4).const_mul (z ^ 2))).congr_deriv
      (by simp only [Fin.succ_mk, besqDer]; push_cast; ring)
  · exact (((((d 3).const_mul (δ * (δ + 2) * (δ + 4) * h ^ 3)).add
      ((d 4).const_mul (3 * (δ + 2) * (δ + 4) * h ^ 2 * z))).add
      ((d 5).const_mul (3 * (δ + 4) * h * z ^ 2))).add ((d 6).const_mul (z ^ 3))).congr_deriv
      (by simp only [Fin.succ_mk, besqDer]; push_cast; ring)
  · exact ((((((d 4).const_mul (δ * (δ + 2) * (δ + 4) * (δ + 6) * h ^ 4)).add
      ((d 5).const_mul (4 * (δ + 2) * (δ + 4) * (δ + 6) * h ^ 3 * z))).add
      ((d 6).const_mul (6 * (δ + 4) * (δ + 6) * h ^ 2 * z ^ 2))).add
      ((d 7).const_mul (4 * (δ + 6) * h * z ^ 3))).add ((d 8).const_mul (z ^ 4))).congr_deriv
      (by simp only [Fin.succ_mk, besqDer]; push_cast; ring)

lemma besqDer_bounds {δ h z : ℝ} (hδ : 0 < δ) (hh : 0 ≤ h) (hz : 0 ≤ z) (k : Fin 6)
    {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ besqDer δ h z k α ∧ besqDer δ h z k α ≤ besqDer δ h z k 0 := by
  have b := fun m => lapKer_bounds hδ hh hz m hα
  have z0 := fun m => lapKer_at_zero δ h z m
  have ml : ∀ c : ℝ, 0 ≤ c → ∀ m, 0 ≤ c * lapKer δ h z m α ∧ c * lapKer δ h z m α ≤ c :=
    fun c hc m => ⟨mul_nonneg hc (b m).1, mul_le_of_le_one_right hc (b m).2⟩
  fin_cases k <;> simp only [besqDer, z0, mul_one]
  · exact b 0
  · have h1 := ml (δ * h) (by positivity) 1; have h2 := ml z hz 2
    exact ⟨by linarith, by linarith⟩
  · have h1 := ml (δ * (δ + 2) * h ^ 2) (by positivity) 2
    have h2 := ml ((2 * δ + 4) * h * z) (by positivity) 3
    have h3 := ml (z ^ 2) (by positivity) 4
    exact ⟨by linarith, by linarith⟩
  · have h1 := ml (δ * (δ + 2) * (δ + 4) * h ^ 3) (by positivity) 3
    have h2 := ml (3 * (δ + 2) * (δ + 4) * h ^ 2 * z) (by positivity) 4
    have h3 := ml (3 * (δ + 4) * h * z ^ 2) (by positivity) 5
    have h4 := ml (z ^ 3) (by positivity) 6
    exact ⟨by linarith, by linarith⟩
  · have h1 := ml (δ * (δ + 2) * (δ + 4) * (δ + 6) * h ^ 4) (by positivity) 4
    have h2 := ml (4 * (δ + 2) * (δ + 4) * (δ + 6) * h ^ 3 * z) (by positivity) 5
    have h3 := ml (6 * (δ + 4) * (δ + 6) * h ^ 2 * z ^ 2) (by positivity) 6
    have h4 := ml (4 * (δ + 6) * h * z ^ 3) (by positivity) 7
    have h5 := ml (z ^ 4) (by positivity) 8
    exact ⟨by linarith, by linarith⟩
  · have h1 := ml (δ * (δ + 2) * (δ + 4) * (δ + 6) * (δ + 8) * h ^ 5) (by positivity) 5
    have h2 := ml (5 * (δ + 2) * (δ + 4) * (δ + 6) * (δ + 8) * h ^ 4 * z) (by positivity) 6
    have h3 := ml (10 * (δ + 4) * (δ + 6) * (δ + 8) * h ^ 3 * z ^ 2) (by positivity) 7
    have h4 := ml (10 * (δ + 6) * (δ + 8) * h ^ 2 * z ^ 3) (by positivity) 8
    have h5 := ml (5 * (δ + 8) * h * z ^ 4) (by positivity) 9
    have h6 := ml (z ^ 5) (by positivity) 10
    exact ⟨by linarith, by linarith⟩

lemma besqDer_zero_eq_mom (δ h z : ℝ) (k : Fin 5) :
    besqDer δ h z k.castSucc 0 = besqMom δ h z k := by
  fin_cases k <;> simp [besqDer, besqMom, lapKer_at_zero] <;> ring

lemma laplace_setIntegral_bessel {Ω : Type u} [MeasurableSpace Ω] {δ : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {R : Ω → ℝ≥0 → ℝ} (hR : IsBesselProcess δ P R)
    {s t : ℝ≥0} (hst : s ≤ t) {E : Set Ω} (hE : MeasurableSet[pastSigma R s] E)
    {α : ℝ} (hα : 0 < α) :
    ∫ ω in E, Real.exp (-α * (R ω t) ^ 2) ∂P =
      ∫ ω in E, lapKer δ ((t : ℝ) - (s : ℝ)) ((R ω s) ^ 2) 0 α ∂P := by
  have hm : pastSigma R s ≤ _ := pastSigma_le hR.1.1 s
  have hint : Integrable (fun ω => Real.exp (-α * (R ω t) ^ 2)) P :=
    Integrable.of_bound (((hR.1.1.2.2 t).pow_const 2 |>.const_mul (-α)).exp.aestronglyMeasurable)
      1 (ae_of_all P fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (R ω t)]))
  rw [← setIntegral_condExp hm hint hE]
  exact setIntegral_congr_ae (hm E hE) ((hR.2 s t hst α hα).mono fun ω hω _ =>
    hω.trans (lapKer_zero_eq δ _ _ α).symm)

/-- All four conditional moments `k = 1, 2, 3, 4` of `Z_t = R_t^2` on bounded-start events. -/
lemma besq_setIntegral_moments {Ω : Type u} [MeasurableSpace Ω] {δ : ℝ} (hδ : 0 < δ)
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → ℝ≥0 → ℝ} (hR : IsBesselProcess δ P R)
    {s t : ℝ≥0} (hst : s ≤ t) {E : Set Ω} (hE : MeasurableSet[pastSigma R s] E)
    (hInt : ∀ k : ℕ, k ≤ 4 → IntegrableOn (fun ω => ((R ω s) ^ 2) ^ k) E P) :
    (∀ k : ℕ, k ≤ 4 → IntegrableOn (fun ω => ((R ω t) ^ 2) ^ k) E P) ∧
      (∀ k : Fin 5, ∫ ω in E, ((R ω t) ^ 2) ^ k.1 ∂P =
        ∫ ω in E, besqMom δ ((t : ℝ) - (s : ℝ)) ((R ω s) ^ 2) k ∂P) := by
  set h : ℝ := (t : ℝ) - (s : ℝ)
  have hh : 0 ≤ h := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  set Zs : Ω → ℝ := fun ω => (R ω s) ^ 2
  set Zt : Ω → ℝ := fun ω => (R ω t) ^ 2
  have hEamb : MeasurableSet E := pastSigma_le hR.1.1 s E hE
  have hZs_m : Measurable Zs := (hR.1.1.2.2 s).pow_const 2
  have hZt_m : Measurable Zt := (hR.1.1.2.2 t).pow_const 2
  have hint_mom : ∀ k : Fin 5, IntegrableOn (fun ω => besqMom δ h (Zs ω) k) E P := by
    have i0 : ∀ c : ℝ, Integrable (fun _ : Ω => c) (P.restrict E) :=
      fun c => (integrable_const c).integrableOn
    have i1 : Integrable Zs (P.restrict E) :=
      (hInt 1 (by omega)).congr_fun (fun _ _ => pow_one _) hEamb
    have i2 : Integrable (fun ω => Zs ω ^ 2) (P.restrict E) := hInt 2 (by omega)
    have i3 : Integrable (fun ω => Zs ω ^ 3) (P.restrict E) := hInt 3 (by omega)
    have i4 : Integrable (fun ω => Zs ω ^ 4) (P.restrict E) := hInt 4 (by omega)
    intro k; fin_cases k <;> simp only [besqMom]
    · exact i0 1
    · exact i1.add (i0 _)
    · exact (i2.add (i1.const_mul _)).add (i0 _)
    · exact ((i3.add (i2.const_mul _)).add (i1.const_mul _)).add (i0 _)
    · exact (((i4.add (i3.const_mul _)).add (i2.const_mul _)).add (i1.const_mul _)).add (i0 _)
  have hint_exp : ∀ α > (0 : ℝ), IntegrableOn (fun ω => Real.exp (-α * Zt ω)) E P := fun α hα =>
    (Integrable.of_bound (hZt_m.const_mul (-α)).exp.aestronglyMeasurable 1
      (ae_of_all P fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (R ω t)]))).integrableOn
  have hint_ker : ∀ α > (0 : ℝ), IntegrableOn (fun ω => lapKer δ h (Zs ω) 0 α) E P := fun α hα =>
    (Integrable.of_bound
      (((hZs_m.const_mul (-α)).div_const (1 + 2 * α * h)).exp.const_mul
        ((1 + 2 * α * h) ^ (-δ / 2 - (0 : ℕ)))).aestronglyMeasurable 1
      (ae_of_all P fun ω => by
        have hb := lapKer_bounds hδ hh (sq_nonneg (R ω s)) 0 hα.le
        change ‖lapKer δ h (Zs ω) 0 α‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)).integrableOn
  let αs : ℕ → ℝ := fun n => (1 : ℝ) / (n + 1)
  have hαs : ∀ n, 0 < αs n := fun n => by positivity
  have hαt : Tendsto αs atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pass_lim : ∀ (qL qR : ℝ → ℝ → ℝ) (k : Fin 5),
      (∀ α > (0 : ℝ), Measurable (fun ω => qL α (Zt ω))) →
      (∀ α > (0 : ℝ), IntegrableOn (fun ω => qL α (Zt ω)) E P) →
      (∀ α > (0 : ℝ), ∀ ω, 0 ≤ qL α (Zt ω) ∧ qL α (Zt ω) ≤ (Zt ω) ^ k.1 ∧
        (Zt ω) ^ k.1 - qL α (Zt ω) ≤ α * (Zt ω) ^ (k.1 + 1)) →
      (∀ α > (0 : ℝ), ∀ ω, 0 ≤ qR α (Zs ω) ∧ qR α (Zs ω) ≤ besqMom δ h (Zs ω) k ∧
        besqMom δ h (Zs ω) k - qR α (Zs ω) ≤ α * besqDer δ h (Zs ω) k.succ 0) →
      (∀ α > (0 : ℝ), Measurable (fun ω => qR α (Zs ω))) →
      (∀ α > (0 : ℝ), ∫ ω in E, qL α (Zt ω) ∂P = ∫ ω in E, qR α (Zs ω) ∂P) →
      IntegrableOn (fun ω => (Zt ω) ^ k.1) E P ∧
        ∫ ω in E, (Zt ω) ^ k.1 ∂P = ∫ ω in E, besqMom δ h (Zs ω) k ∂P := by
    intro qL qR k hqLm hqLi hqLb hqRb hqRm heq_int
    have htL : ∀ ω, Tendsto (fun n => qL (αs n) (Zt ω)) atTop (𝓝 ((Zt ω) ^ k.1)) := by
      intro ω
      have hlo : Tendsto (fun n => (Zt ω) ^ k.1 - αs n * (Zt ω) ^ (k.1 + 1))
          atTop (𝓝 ((Zt ω) ^ k.1)) := by
        simpa using (tendsto_const_nhds (x := (Zt ω) ^ k.1)).sub (hαt.mul_const ((Zt ω) ^ (k.1 + 1)))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
        (fun n => by dsimp only; linarith [(hqLb (αs n) (hαs n) ω).2.2])
        (fun n => (hqLb (αs n) (hαs n) ω).2.1)
    have htR : ∀ ω, Tendsto (fun n => qR (αs n) (Zs ω)) atTop (𝓝 (besqMom δ h (Zs ω) k)) := by
      intro ω
      have hlo : Tendsto (fun n => besqMom δ h (Zs ω) k - αs n * besqDer δ h (Zs ω) k.succ 0)
          atTop (𝓝 (besqMom δ h (Zs ω) k)) := by
        simpa using (tendsto_const_nhds (x := besqMom δ h (Zs ω) k)).sub
          (hαt.mul_const (besqDer δ h (Zs ω) k.succ 0))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
        (fun n => by dsimp only; linarith [(hqRb (αs n) (hαs n) ω).2.2])
        (fun n => (hqRb (αs n) (hαs n) ω).2.1)
    have hqRi : ∀ n, IntegrableOn (fun ω => qR (αs n) (Zs ω)) E P := fun n =>
      (hint_mom k).mono' (hqRm _ (hαs n)).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hqRb _ (hαs n) ω).1]
          exact (hqRb _ (hαs n) ω).2.1)
    have hB : ∀ n, ∫ ω in E, qL (αs n) (Zt ω) ∂P ≤ ∫ ω in E, besqMom δ h (Zs ω) k ∂P := by
      intro n
      rw [heq_int _ (hαs n)]
      exact integral_mono (hqRi n) (hint_mom k) fun ω => (hqRb _ (hαs n) ω).2.1
    have hint_k : IntegrableOn (fun ω => (Zt ω) ^ k.1) E P := by
      refine ⟨(hZt_m.pow_const k.1).aestronglyMeasurable, ?_⟩
      have hfl := lintegral_liminf_le (u := atTop) (μ := P.restrict E)
        (f := fun n ω => ENNReal.ofReal (qL (αs n) (Zt ω)))
        (fun n => (hqLm _ (hαs n)).ennreal_ofReal)
      have hlim : ∀ ω, ENNReal.ofReal ((Zt ω) ^ k.1) =
          liminf (fun n => ENNReal.ofReal (qL (αs n) (Zt ω))) atTop :=
        fun ω => ((ENNReal.continuous_ofReal.tendsto _).comp (htL ω)).liminf_eq.symm
      refine lt_of_le_of_lt (b := ENNReal.ofReal (∫ ω in E, besqMom δ h (Zs ω) k ∂P)) ?_
        ENNReal.ofReal_lt_top
      calc ∫⁻ ω in E, ‖(Zt ω) ^ k.1‖ₑ ∂P
          = ∫⁻ ω in E, ENNReal.ofReal ((Zt ω) ^ k.1) ∂P :=
            lintegral_congr fun ω => Real.enorm_eq_ofReal (pow_nonneg (sq_nonneg _) _)
        _ ≤ liminf (fun n => ∫⁻ ω in E, ENNReal.ofReal (qL (αs n) (Zt ω)) ∂P) atTop := by
            simpa only [← hlim] using hfl
        _ ≤ ENNReal.ofReal (∫ ω in E, besqMom δ h (Zs ω) k ∂P) := by
            refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
            rcases hb.exists with ⟨n, hn⟩
            refine hn.trans ?_
            rw [← ofReal_integral_eq_lintegral_ofReal (hqLi _ (hαs n))
              (ae_of_all _ fun ω => (hqLb _ (hαs n) ω).1)]
            exact ENNReal.ofReal_le_ofReal (hB n)
    have hconvL : Tendsto (fun n => ∫ ω in E, qL (αs n) (Zt ω) ∂P) atTop
        (𝓝 (∫ ω in E, (Zt ω) ^ k.1 ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun ω => (Zt ω) ^ k.1)
        (fun n => (hqLm _ (hαs n)).aestronglyMeasurable) hint_k
        (fun n => ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hqLb _ (hαs n) ω).1]
          exact (hqLb _ (hαs n) ω).2.1)
        (ae_of_all _ htL)
    have hconvR : Tendsto (fun n => ∫ ω in E, qR (αs n) (Zs ω) ∂P) atTop
        (𝓝 (∫ ω in E, besqMom δ h (Zs ω) k ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun ω => besqMom δ h (Zs ω) k)
        (fun n => (hqRm _ (hαs n)).aestronglyMeasurable) (hint_mom k)
        (fun n => ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hqRb _ (hαs n) ω).1]
          exact (hqRb _ (hαs n) ω).2.1)
        (ae_of_all _ htR)
    have heq_seq : (fun n => ∫ ω in E, qL (αs n) (Zt ω) ∂P) =
        fun n => ∫ ω in E, qR (αs n) (Zs ω) ∂P := funext fun n => heq_int _ (hαs n)
    exact ⟨hint_k, tendsto_nhds_unique (heq_seq ▸ hconvL) hconvR⟩
  have hker_alt : ∀ z ≥ (0 : ℝ), ∀ α > (0 : ℝ), _ := fun z hz α hα =>
    alt_taylor_bounds (g := besqDer δ h z) (fun k r hr => besqDer_hasDeriv hh k hr)
      (fun k r hr => besqDer_bounds hδ hh hz k hr) α hα
  have hlap : ∀ α > (0 : ℝ), ∫ ω in E, Real.exp (-α * Zt ω) ∂P =
      ∫ ω in E, lapKer δ h (Zs ω) 0 α ∂P := fun α hα =>
    laplace_setIntegral_bessel hR hst hE hα
  have hm0 : ∀ z, besqDer δ h z 0 0 = 1 := fun z => lapKer_at_zero δ h z 0
  have hm1 : ∀ z, besqDer δ h z 1 0 = besqMom δ h z 1 := fun z => besqDer_zero_eq_mom δ h z 1
  have hm2 : ∀ z, besqDer δ h z 2 0 = besqMom δ h z 2 := fun z => besqDer_zero_eq_mom δ h z 2
  have hm3 : ∀ z, besqDer δ h z 3 0 = besqMom δ h z 3 := fun z => besqDer_zero_eq_mom δ h z 3
  have hm4 : ∀ z, besqDer δ h z 4 0 = besqMom δ h z 4 := fun z => besqDer_zero_eq_mom δ h z 4
  have hker_m : ∀ α > (0 : ℝ), Measurable (fun ω => lapKer δ h (Zs ω) 0 α) := fun α _ =>
    ((hZs_m.const_mul (-α)).div_const (1 + 2 * α * h)).exp.const_mul _
  have hm_m : ∀ k : Fin 5, Measurable (fun ω => besqMom δ h (Zs ω) k) := by
    intro k; fin_cases k <;> simp only [besqMom] <;> fun_prop
  have isub : ∀ {f g : Ω → ℝ}, IntegrableOn f E P → IntegrableOn g E P →
      IntegrableOn (fun ω => f ω - g ω) E P := fun hf hg => hf.sub hg
  have iadd : ∀ {f g : Ω → ℝ}, IntegrableOn f E P → IntegrableOn g E P →
      IntegrableOn (fun ω => f ω + g ω) E P := fun hf hg => hf.add hg
  -- k = 1
  obtain ⟨hi1, he1⟩ := pass_lim
    (fun α y => (1 - Real.exp (-α * y)) / α)
    (fun α z => (1 - lapKer δ h z 0 α) / α) 1
    (fun α _ => (measurable_const.sub (hZt_m.const_mul (-α)).exp).div_const α)
    (fun α hα => ((integrable_const _).integrableOn.sub (hint_exp α hα)).div_const α)
    (fun α hα ω => by simpa using (exp_alt_taylor (sq_nonneg (R ω t)) hα).1)
    (fun α hα ω => by
      have := (hker_alt (Zs ω) (sq_nonneg _) α hα).1
      rw [hm0, hm1] at this; exact this)
    (fun α hα => (measurable_const.sub (hker_m α hα)).div_const α)
    (fun α hα => by
      rw [integral_div, integral_div, integral_sub (integrable_const _).integrableOn (hint_exp α hα),
          integral_sub (integrable_const _).integrableOn (hint_ker α hα), hlap α hα])
  have hi1' : IntegrableOn Zt E P := by simpa using hi1
  have he1' : ∫ ω in E, Zt ω ∂P = ∫ ω in E, besqMom δ h (Zs ω) 1 ∂P := by simpa using he1
  -- k = 2
  obtain ⟨hi2, he2⟩ := pass_lim
    (fun α y => 2 * (Real.exp (-α * y) - 1 + α * y) / α ^ 2)
    (fun α z => 2 * (lapKer δ h z 0 α - 1 + α * besqMom δ h z 1) / α ^ 2) 2
    (fun α _ => (((((hZt_m.const_mul (-α)).exp.sub measurable_const).add
      (hZt_m.const_mul α)).const_mul 2).div_const (α ^ 2)))
    (fun α hα => ((((hint_exp α hα).sub (integrable_const _).integrableOn).add
      (hi1'.const_mul α)).const_mul 2).div_const (α ^ 2))
    (fun α hα ω => (exp_alt_taylor (sq_nonneg (R ω t)) hα).2.1)
    (fun α hα ω => by
      have := (hker_alt (Zs ω) (sq_nonneg _) α hα).2.1
      rw [hm0, hm1, hm2] at this; exact this)
    (fun α hα => ((((hker_m α hα).sub measurable_const).add
      ((hm_m 1).const_mul α)).const_mul 2).div_const (α ^ 2))
    (fun α hα => by
      have c1i : Integrable (fun _ : Ω => (1 : ℝ)) (P.restrict E) := integrable_const 1
      have eL : ∫ ω in E, (Real.exp (-α * Zt ω) - 1 + α * Zt ω) ∂P =
          (∫ ω in E, Real.exp (-α * Zt ω) ∂P) - (∫ _ in E, (1 : ℝ) ∂P) + α * ∫ ω in E, Zt ω ∂P := by
        rw [integral_add (isub (hint_exp α hα) c1i) (hi1'.const_mul α),
            integral_sub (hint_exp α hα) c1i, integral_const_mul]
      have eR : ∫ ω in E, (lapKer δ h (Zs ω) 0 α - 1 + α * besqMom δ h (Zs ω) 1) ∂P =
          (∫ ω in E, lapKer δ h (Zs ω) 0 α ∂P) - (∫ _ in E, (1 : ℝ) ∂P) +
            α * ∫ ω in E, besqMom δ h (Zs ω) 1 ∂P := by
        rw [integral_add (isub (hint_ker α hα) c1i) ((hint_mom 1).const_mul α),
            integral_sub (hint_ker α hα) c1i, integral_const_mul]
      rw [integral_div, integral_div, integral_const_mul, integral_const_mul, eL, eR,
          hlap α hα, he1'])
  -- k = 3
  obtain ⟨hi3, he3⟩ := pass_lim
    (fun α y => 6 * (1 - α * y + α ^ 2 / 2 * y ^ 2 - Real.exp (-α * y)) / α ^ 3)
    (fun α z => 6 * (1 - α * besqMom δ h z 1 + α ^ 2 / 2 * besqMom δ h z 2 -
      lapKer δ h z 0 α) / α ^ 3) 3
    (fun α _ => ((((measurable_const.sub (hZt_m.const_mul α)).add
      ((hZt_m.pow_const 2).const_mul _)).sub (hZt_m.const_mul (-α)).exp).const_mul 6).div_const _)
    (fun α hα => ((isub (iadd (isub (integrable_const (1 : ℝ)).integrableOn (hi1'.const_mul α))
      ((show IntegrableOn (fun ω => Zt ω ^ 2) E P from hi2).const_mul (α ^ 2 / 2)))
      (hint_exp α hα)).const_mul 6).div_const (α ^ 3))
    (fun α hα ω => (exp_alt_taylor (sq_nonneg (R ω t)) hα).2.2.1)
    (fun α hα ω => by
      have := (hker_alt (Zs ω) (sq_nonneg _) α hα).2.2.1
      rw [hm0, hm1, hm2, hm3] at this; exact this)
    (fun α hα => ((((measurable_const.sub ((hm_m 1).const_mul α)).add
      ((hm_m 2).const_mul _)).sub (hker_m α hα)).const_mul 6).div_const _)
    (fun α hα => by
      have hi2' : Integrable (fun ω => Zt ω ^ 2) (P.restrict E) := hi2
      have c1i : Integrable (fun _ : Ω => (1 : ℝ)) (P.restrict E) := integrable_const 1
      rw [integral_div, integral_div, integral_const_mul, integral_const_mul,
          integral_sub (iadd (isub c1i (hi1'.const_mul α)) (hi2'.const_mul (α ^ 2 / 2))) (hint_exp α hα),
          integral_sub (iadd (isub c1i ((hint_mom 1).const_mul α))
            ((hint_mom 2).const_mul (α ^ 2 / 2))) (hint_ker α hα),
          integral_add (isub c1i (hi1'.const_mul α)) (hi2'.const_mul (α ^ 2 / 2)),
          integral_add (isub c1i ((hint_mom 1).const_mul α)) ((hint_mom 2).const_mul (α ^ 2 / 2)),
          integral_sub c1i (hi1'.const_mul α), integral_sub c1i ((hint_mom 1).const_mul α),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
          hlap α hα, he1', show ∫ ω in E, Zt ω ^ 2 ∂P = _ from he2])
  -- k = 4
  obtain ⟨hi4, he4⟩ := pass_lim
    (fun α y => 24 * (Real.exp (-α * y) - 1 + α * y - α ^ 2 / 2 * y ^ 2 +
      α ^ 3 / 6 * y ^ 3) / α ^ 4)
    (fun α z => 24 * (lapKer δ h z 0 α - 1 + α * besqMom δ h z 1 -
      α ^ 2 / 2 * besqMom δ h z 2 + α ^ 3 / 6 * besqMom δ h z 3) / α ^ 4) 4
    (fun α _ => ((((((hZt_m.const_mul (-α)).exp.sub measurable_const).add
      (hZt_m.const_mul α)).sub ((hZt_m.pow_const 2).const_mul _)).add
      ((hZt_m.pow_const 3).const_mul _)).const_mul 24).div_const _)
    (fun α hα => ((iadd (isub (iadd (isub (hint_exp α hα) (integrable_const (1 : ℝ)).integrableOn)
      (hi1'.const_mul α)) ((show IntegrableOn (fun ω => Zt ω ^ 2) E P from hi2).const_mul (α ^ 2 / 2)))
      ((show IntegrableOn (fun ω => Zt ω ^ 3) E P from hi3).const_mul (α ^ 3 / 6))).const_mul 24).div_const (α ^ 4))
    (fun α hα ω => (exp_alt_taylor (sq_nonneg (R ω t)) hα).2.2.2)
    (fun α hα ω => by
      have := (hker_alt (Zs ω) (sq_nonneg _) α hα).2.2.2
      rw [hm0, hm1, hm2, hm3, hm4] at this; exact this)
    (fun α hα => ((((((hker_m α hα).sub measurable_const).add ((hm_m 1).const_mul α)).sub
      ((hm_m 2).const_mul _)).add ((hm_m 3).const_mul _)).const_mul 24).div_const _)
    (fun α hα => by
      have hi2' : Integrable (fun ω => Zt ω ^ 2) (P.restrict E) := hi2
      have hi3' : Integrable (fun ω => Zt ω ^ 3) (P.restrict E) := hi3
      have c1i : Integrable (fun _ : Ω => (1 : ℝ)) (P.restrict E) := integrable_const 1
      have a1 : IntegrableOn (fun ω => Real.exp (-α * Zt ω) - 1 + α * Zt ω) E P :=
        iadd (isub (hint_exp α hα) c1i) (hi1'.const_mul α)
      have b1 : IntegrableOn (fun ω => lapKer δ h (Zs ω) 0 α - 1 + α * besqMom δ h (Zs ω) 1) E P :=
        iadd (isub (hint_ker α hα) c1i) ((hint_mom 1).const_mul α)
      rw [integral_div, integral_div, integral_const_mul, integral_const_mul,
          integral_add (isub a1 (hi2'.const_mul (α ^ 2 / 2))) (hi3'.const_mul (α ^ 3 / 6)),
          integral_add (isub b1 ((hint_mom 2).const_mul (α ^ 2 / 2)))
            ((hint_mom 3).const_mul (α ^ 3 / 6)),
          integral_sub a1 (hi2'.const_mul (α ^ 2 / 2)),
          integral_sub b1 ((hint_mom 2).const_mul (α ^ 2 / 2)),
          integral_add (isub (hint_exp α hα) c1i) (hi1'.const_mul α),
          integral_add (isub (hint_ker α hα) c1i) ((hint_mom 1).const_mul α),
          integral_sub (hint_exp α hα) c1i, integral_sub (hint_ker α hα) c1i,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_const_mul, hlap α hα, he1',
          show ∫ ω in E, Zt ω ^ 2 ∂P = _ from he2,
          show ∫ ω in E, Zt ω ^ 3 ∂P = _ from he3])
  refine ⟨fun k hk => ?_, fun k => ?_⟩
  · interval_cases k
    · exact (integrable_const _).integrableOn
    · exact hi1
    · exact hi2
    · exact hi3
    · exact hi4
  · fin_cases k
    · simp [besqMom]
    · exact he1
    · exact he2
    · exact he3
    · exact he4

lemma besq_central_moments {Ω : Type u} [MeasurableSpace Ω] {δ : ℝ} (hδ : 0 < δ)
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → ℝ≥0 → ℝ} (hR : IsBesselProcess δ P R)
    {s t : ℝ≥0} (hst : s ≤ t) {E : Set Ω} (hE : MeasurableSet[pastSigma R s] E)
    (hInt : ∀ k : ℕ, k ≤ 4 → IntegrableOn (fun ω => ((R ω s) ^ 2) ^ k) E P) :
    let η : ℝ := (t : ℝ) - (s : ℝ)
    let Zs : Ω → ℝ := fun ω => (R ω s) ^ 2
    let Zt : Ω → ℝ := fun ω => (R ω t) ^ 2
    (∫ ω in E, (Zt ω - Zs ω) ∂P = ∫ _ in E, δ * η ∂P) ∧
    (∫ ω in E, (Zt ω - Zs ω) ^ 2 ∂P = ∫ ω in E, (4 * η * Zs ω + δ * (δ + 2) * η ^ 2) ∂P) ∧
    (∫ ω in E, (Zt ω - Zs ω) ^ 4 ∂P = ∫ ω in E,
      (48 * η ^ 2 * (Zs ω) ^ 2 + 24 * (δ + 2) * (δ + 4) * η ^ 3 * Zs ω +
        δ * (δ + 2) * (δ + 4) * (δ + 6) * η ^ 4) ∂P) := by
  intro η Zs Zt
  have hEamb : MeasurableSet E := pastSigma_le hR.1.1 s E hE
  obtain ⟨hiT, heT⟩ := besq_setIntegral_moments hδ hR hst hE hInt
  have hZs1 : IntegrableOn Zs E P := by simpa using hInt 1 (by omega)
  have hZt1 : IntegrableOn Zt E P := by simpa using hiT 1 (by omega)
  have c1 : ∫ ω in E, (Zt ω - Zs ω) ∂P = ∫ ω in E, δ * η ∂P := by
    have h1 : ∫ ω in E, Zt ω ∂P = ∫ ω in E, (Zs ω + δ * η) ∂P := by simpa [besqMom] using heT 1
    rw [integral_sub hZt1 hZs1, h1, integral_add hZs1 (integrable_const _).integrableOn,
        add_sub_cancel_left]
  -- Conditional expectation identity for Zs^j * Zt^k via finite-set / measurable pull-out:
  have pull : ∀ (j : ℕ) (k : Fin 5), j + k.1 ≤ 4 →
      IntegrableOn (fun ω => (Zs ω) ^ j * (Zt ω) ^ k.1) E P ∧
      IntegrableOn (fun ω => (Zs ω) ^ j * besqMom δ η (Zs ω) k) E P ∧
      ∫ ω in E, (Zs ω) ^ j * (Zt ω) ^ k.1 ∂P =
        ∫ ω in E, (Zs ω) ^ j * besqMom δ η (Zs ω) k ∂P := by
    intro j k hjk
    have hj_m : Measurable[pastSigma R s] (fun ω => (Zs ω) ^ j) :=
      ((measurable_id.pow_const 2).pow_const j).comp
        (comap_le_pastSigma R le_rfl |> fun hle => fun A hA => hle _ ⟨A, hA, rfl⟩)
    -- Decompose E into {m / 2^n ≤ Zs^j < (m+1) / 2^n} and pass to limit via monotone convergence
    have hstep_sub : ∀ G : Set Ω, MeasurableSet[pastSigma R s] G → G ⊆ E →
        ∫ ω in G, (Zt ω) ^ k.1 ∂P = ∫ ω in G, besqMom δ η (Zs ω) k ∂P := fun G hG hGE =>
      (besq_setIntegral_moments hδ hR hst hG fun m hm => (hInt m hm).mono_set hGE).2 k
    have hlin : ∫⁻ ω in E, ENNReal.ofReal ((Zs ω) ^ j * (Zt ω) ^ k.1) ∂P =
        ∫⁻ ω in E, ENNReal.ofReal ((Zs ω) ^ j * besqMom δ η (Zs ω) k) ∂P := by
      have hf_m : Measurable[pastSigma R s] (fun ω => ENNReal.ofReal ((Zs ω) ^ j)) :=
        hj_m.ennreal_ofReal
      have hmono_s : ∀ G : Set Ω, MeasurableSet[pastSigma R s] G → G ⊆ E →
          ∫⁻ ω in G, ENNReal.ofReal ((Zt ω) ^ k.1) ∂P =
            ∫⁻ ω in G, ENNReal.ofReal (besqMom δ η (Zs ω) k) ∂P := fun G hG hGE => by
        have hmomG := besq_setIntegral_moments hδ hR hst hG fun m hm => (hInt m hm).mono_set hGE
        have hh0 : 0 ≤ η := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
        have hposR : ∀ ω, 0 ≤ besqMom δ η (Zs ω) k := fun ω => by
          rw [← besqDer_zero_eq_mom]; exact (besqDer_bounds hδ hh0 (sq_nonneg _) _ le_rfl).1
        have hintR : IntegrableOn (fun ω => besqMom δ η (Zs ω) k) G P := by
          fin_cases k <;> simp only [besqMom]
          · exact (integrable_const _).integrableOn
          · exact (hZs1.mono_set hGE).add (integrable_const _).integrableOn
          · exact (((hInt 2 (by omega)).mono_set hGE).add
              ((hZs1.mono_set hGE).const_mul _)).add (integrable_const _).integrableOn
          · exact ((((hInt 3 (by omega)).mono_set hGE).add
              (((hInt 2 (by omega)).mono_set hGE).const_mul _)).add
              ((hZs1.mono_set hGE).const_mul _)).add (integrable_const _).integrableOn
          · exact (((((hInt 4 (by omega)).mono_set hGE).add
              (((hInt 3 (by omega)).mono_set hGE).const_mul _)).add
              (((hInt 2 (by omega)).mono_set hGE).const_mul _)).add
              ((hZs1.mono_set hGE).const_mul _)).add (integrable_const _).integrableOn
        rw [← ofReal_integral_eq_lintegral_ofReal (hmomG.1 k.1 (by omega))
              (ae_of_all _ fun ω => pow_nonneg (sq_nonneg _) _),
            ← ofReal_integral_eq_lintegral_ofReal hintR (ae_of_all _ hposR), hstep_sub G hG hGE]
      have hmL : Measurable (fun ω => ENNReal.ofReal ((Zt ω) ^ k.1)) :=
        (((hR.1.1.2.2 t).pow_const 2).pow_const k.1).ennreal_ofReal
      have hmR : Measurable (fun ω => ENNReal.ofReal (besqMom δ η (Zs ω) k)) := by
        have hm0 : Measurable (fun ω => besqMom δ η (Zs ω) k) := by
          fin_cases k <;> simp only [besqMom] <;> (have := hR.1.1.2.2 s; fun_prop)
        exact hm0.ennreal_ofReal
      have hofm : ∀ (ω : Ω) (r : ℝ), ENNReal.ofReal ((Zs ω) ^ j * r) =
          ENNReal.ofReal ((Zs ω) ^ j) * ENNReal.ofReal r :=
        fun ω _ => ENNReal.ofReal_mul (pow_nonneg (sq_nonneg (R ω s)) j)
      simp_rw [hofm]
      refine lintegral_mul_eq_of_sub_sigma (pastSigma_le hR.1.1 s) (P.restrict E) hf_m hmL hmR
        fun S hS => ?_
      rw [Measure.restrict_restrict (pastSigma_le hR.1.1 s S hS)]
      exact hmono_s (S ∩ E) (hS.inter hE) inter_subset_right
    have hintR : IntegrableOn (fun ω => (Zs ω) ^ j * besqMom δ η (Zs ω) k) E P := by
      have hterm : ∀ (c : ℝ) (m : ℕ), j + m ≤ 4 →
          IntegrableOn (fun ω => (Zs ω) ^ j * (c * (Zs ω) ^ m)) E P := fun c m hm =>
        IntegrableOn.congr_fun ((hInt (j + m) hm).const_mul c) (fun ω _ => by ring) hEamb
      have hterm1 : ∀ m : ℕ, j + m ≤ 4 →
          IntegrableOn (fun ω => (Zs ω) ^ j * (Zs ω) ^ m) E P := fun m hm =>
        (hInt (j + m) hm).congr_fun (fun ω _ => by ring) hEamb
      have hterm0 : ∀ c : ℝ, j ≤ 4 →
          IntegrableOn (fun ω => (Zs ω) ^ j * c) E P := fun c hm =>
        (hInt j hm).mul_const c
      have htermL : ∀ c : ℝ, j + 1 ≤ 4 →
          IntegrableOn (fun ω => (Zs ω) ^ j * (c * Zs ω)) E P := fun c hm =>
        IntegrableOn.congr_fun ((hInt (j + 1) hm).const_mul c) (fun ω _ => by ring) hEamb
      have hjk' : j + k.1 ≤ 4 := hjk
      fin_cases k <;> dsimp only at hjk' <;> simp only [besqMom, mul_add, mul_one]
      · exact hInt j hjk'
      · exact ((htermL 1 hjk').congr_fun (fun _ _ => by ring) hEamb).add (hterm0 _ (by omega))
      · exact ((hterm1 2 hjk').add (htermL _ (by omega))).add (hterm0 _ (by omega))
      · exact (((hterm1 3 hjk').add (hterm _ 2 (by omega))).add (htermL _ (by omega))).add
          (hterm0 _ (by omega))
      · exact ((((hterm1 4 hjk').add (hterm _ 3 (by omega))).add (hterm _ 2 (by omega))).add
          (htermL _ (by omega))).add (hterm0 _ (by omega))
    have hh0 : 0 ≤ η := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
    have hposR : ∀ ω, 0 ≤ (Zs ω) ^ j * besqMom δ η (Zs ω) k := fun ω =>
      mul_nonneg (pow_nonneg (sq_nonneg _) _) (by
        rw [← besqDer_zero_eq_mom]; exact (besqDer_bounds hδ hh0 (sq_nonneg _) _ le_rfl).1)
    have hposL : ∀ ω, 0 ≤ (Zs ω) ^ j * (Zt ω) ^ k.1 := fun ω =>
      mul_nonneg (pow_nonneg (sq_nonneg _) _) (pow_nonneg (sq_nonneg _) _)
    have hintL : IntegrableOn (fun ω => (Zs ω) ^ j * (Zt ω) ^ k.1) E P := by
      refine ⟨(((hR.1.1.2.2 s).pow_const 2 |>.pow_const j).mul
        ((hR.1.1.2.2 t).pow_const 2 |>.pow_const k.1)).aestronglyMeasurable, ?_⟩
      calc ∫⁻ ω in E, ‖(Zs ω) ^ j * (Zt ω) ^ k.1‖ₑ ∂P
          = ∫⁻ ω in E, ENNReal.ofReal ((Zs ω) ^ j * (Zt ω) ^ k.1) ∂P :=
            lintegral_congr fun ω => Real.enorm_eq_ofReal (hposL ω)
        _ = ∫⁻ ω in E, ENNReal.ofReal ((Zs ω) ^ j * besqMom δ η (Zs ω) k) ∂P := hlin
        _ < ⊤ := by
            rw [← ofReal_integral_eq_lintegral_ofReal hintR (ae_of_all _ hposR)]
            exact ENNReal.ofReal_lt_top
    refine ⟨hintL, hintR, ?_⟩
    have h1 := ofReal_integral_eq_lintegral_ofReal hintL (ae_of_all _ hposL)
    have h2 := ofReal_integral_eq_lintegral_ofReal hintR (ae_of_all _ hposR)
    have hintL0 : 0 ≤ ∫ ω in E, (Zs ω) ^ j * (Zt ω) ^ k.1 ∂P :=
      integral_nonneg hposL
    have hintR0 : 0 ≤ ∫ ω in E, (Zs ω) ^ j * besqMom δ η (Zs ω) k ∂P :=
      integral_nonneg hposR
    rw [← ENNReal.toReal_ofReal hintL0, h1, hlin, ← h2, ENNReal.toReal_ofReal hintR0]
  refine ⟨c1, ?_, ?_⟩
  · obtain ⟨i02, r02, e02⟩ := pull 0 2 (by simp)
    obtain ⟨i11, r11, e11⟩ := pull 1 1 (by simp)
    obtain ⟨i20, r20, e20⟩ := pull 2 0 (by simp)
    have hexpL : ∀ ω, (Zt ω - Zs ω) ^ 2 =
        1 * (Zt ω) ^ 2 - 2 * ((Zs ω) ^ 1 * (Zt ω) ^ 1) + (Zs ω) ^ 2 * 1 := fun ω => by ring
    have hexpR : ∀ ω, 1 * besqMom δ η (Zs ω) 2 - 2 * ((Zs ω) ^ 1 * besqMom δ η (Zs ω) 1) +
        (Zs ω) ^ 2 * besqMom δ η (Zs ω) 0 = 4 * η * Zs ω + δ * (δ + 2) * η ^ 2 :=
      fun ω => by simp [besqMom]; ring
    simp_rw [hexpL, ← hexpR]
    have isub : ∀ {f g : Ω → ℝ}, IntegrableOn f E P → IntegrableOn g E P →
        IntegrableOn (fun ω => f ω - g ω) E P := fun hf hg => hf.sub hg
    change ∫ ω in E, ((Zs ω) ^ 0 * (Zt ω) ^ (2 : Fin 5).1 -
        2 * ((Zs ω) ^ 1 * (Zt ω) ^ (1 : Fin 5).1) + (Zs ω) ^ 2 * (Zt ω) ^ (0 : Fin 5).1) ∂P =
      ∫ ω in E, ((Zs ω) ^ 0 * besqMom δ η (Zs ω) 2 -
        2 * ((Zs ω) ^ 1 * besqMom δ η (Zs ω) 1) + (Zs ω) ^ 2 * besqMom δ η (Zs ω) 0) ∂P
    rw [integral_add (isub i02 (i11.const_mul 2)) i20,
        integral_sub i02 (i11.const_mul 2), integral_const_mul,
        e02, e11, e20,
        integral_add (isub r02 (r11.const_mul 2)) r20,
        integral_sub r02 (r11.const_mul 2), integral_const_mul]
  · obtain ⟨i04, r04, e04⟩ := pull 0 4 (by simp)
    obtain ⟨i13, r13, e13⟩ := pull 1 3 (by simp)
    obtain ⟨i22, r22, e22⟩ := pull 2 2 (by simp)
    obtain ⟨i31, r31, e31⟩ := pull 3 1 (by simp)
    obtain ⟨i40, r40, e40⟩ := pull 4 0 (by simp)
    have hexpL : ∀ ω, (Zt ω - Zs ω) ^ 4 =
        (Zs ω) ^ 0 * (Zt ω) ^ 4 - 4 * ((Zs ω) ^ 1 * (Zt ω) ^ 3) +
          6 * ((Zs ω) ^ 2 * (Zt ω) ^ 2) - 4 * ((Zs ω) ^ 3 * (Zt ω) ^ 1) +
          (Zs ω) ^ 4 * (Zt ω) ^ 0 := fun ω => by ring
    have hexpR : ∀ ω,
        (Zs ω) ^ 0 * besqMom δ η (Zs ω) 4 - 4 * ((Zs ω) ^ 1 * besqMom δ η (Zs ω) 3) +
          6 * ((Zs ω) ^ 2 * besqMom δ η (Zs ω) 2) - 4 * ((Zs ω) ^ 3 * besqMom δ η (Zs ω) 1) +
          (Zs ω) ^ 4 * besqMom δ η (Zs ω) 0 =
        48 * η ^ 2 * (Zs ω) ^ 2 + 24 * (δ + 2) * (δ + 4) * η ^ 3 * Zs ω +
          δ * (δ + 2) * (δ + 4) * (δ + 6) * η ^ 4 := fun ω => by simp [besqMom]; ring
    simp_rw [hexpL, ← hexpR]
    have isub : ∀ {f g : Ω → ℝ}, IntegrableOn f E P → IntegrableOn g E P →
        IntegrableOn (fun ω => f ω - g ω) E P := fun hf hg => hf.sub hg
    have iadd : ∀ {f g : Ω → ℝ}, IntegrableOn f E P → IntegrableOn g E P →
        IntegrableOn (fun ω => f ω + g ω) E P := fun hf hg => hf.add hg
    change ∫ ω in E, ((Zs ω) ^ 0 * (Zt ω) ^ (4 : Fin 5).1 -
      4 * ((Zs ω) ^ 1 * (Zt ω) ^ (3 : Fin 5).1) +
      6 * ((Zs ω) ^ 2 * (Zt ω) ^ (2 : Fin 5).1) -
      4 * ((Zs ω) ^ 3 * (Zt ω) ^ (1 : Fin 5).1) +
      (Zs ω) ^ 4 * (Zt ω) ^ (0 : Fin 5).1) ∂P = _
    rw [integral_add (isub (iadd (isub i04 (i13.const_mul 4)) (i22.const_mul 6)) (i31.const_mul 4)) i40,
        integral_sub (iadd (isub i04 (i13.const_mul 4)) (i22.const_mul 6)) (i31.const_mul 4),
        integral_add (isub i04 (i13.const_mul 4)) (i22.const_mul 6),
        integral_sub i04 (i13.const_mul 4),
        integral_const_mul, integral_const_mul, integral_const_mul,
        e04, e13, e22, e31, e40,
        integral_add (isub (iadd (isub r04 (r13.const_mul 4)) (r22.const_mul 6)) (r31.const_mul 4)) r40,
        integral_sub (iadd (isub r04 (r13.const_mul 4)) (r22.const_mul 6)) (r31.const_mul 4),
        integral_add (isub r04 (r13.const_mul 4)) (r22.const_mul 6),
        integral_sub r04 (r13.const_mul 4),
        integral_const_mul, integral_const_mul, integral_const_mul]

lemma besq_cube_bound {Ω : Type u} [MeasurableSpace Ω] {δ : ℝ} (hδ : 0 < δ)
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → ℝ≥0 → ℝ} (hR : IsBesselProcess δ P R)
    {s t : ℝ≥0} (hst : s ≤ t) {E : Set Ω} (hE : MeasurableSet[pastSigma R s] E)
    (hInt : ∀ k : ℕ, k ≤ 4 → IntegrableOn (fun ω => ((R ω s) ^ 2) ^ k) E P)
    {η : ℝ} (hη : η = (t : ℝ) - (s : ℝ)) (hη_pos : 0 < η) :
    ∫ ω in E, |(R ω t) ^ 2 - (R ω s) ^ 2| ^ 3 ∂P ≤
      η ^ ((3 : ℝ) / 2) * (
        (∫ ω in E, (2 * (R ω s) ^ 2 + δ * (δ + 2) * η) ∂P) +
        (∫ ω in E, (24 * ((R ω s) ^ 2) ^ 2 + 12 * (δ + 2) * (δ + 4) * η * (R ω s) ^ 2 +
          δ * (δ + 2) * (δ + 4) * (δ + 6) * η ^ 2) ∂P)) := by
  set Zs : Ω → ℝ := fun ω => (R ω s) ^ 2
  set Zt : Ω → ℝ := fun ω => (R ω t) ^ 2
  obtain ⟨_, hc2, hc4⟩ := besq_central_moments hδ hR hst hE hInt
  rw [← hη] at hc2 hc4
  have hsq : Real.sqrt η > 0 := Real.sqrt_pos.mpr hη_pos
  have hsq2 : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη_pos.le
  -- AM-GM: |d|^3 ≤ (1/2) (√η d^2 + η^{-1/2} d^4)
  have ham : ∀ d : ℝ, |d| ^ 3 ≤ Real.sqrt η / 2 * d ^ 2 + (1 / (2 * Real.sqrt η)) * d ^ 4 := by
    intro d
    have h0 : 0 ≤ (Real.sqrt η * |d| - |d| ^ 2 / Real.sqrt η) ^ 2 := sq_nonneg _
    have h0q : 0 ≤ Real.sqrt η * (|d| - |d| ^ 2 / Real.sqrt η) ^ 2 :=
      mul_nonneg hsq.le (sq_nonneg _)
    have hexp : Real.sqrt η * (|d| - |d| ^ 2 / Real.sqrt η) ^ 2 =
        Real.sqrt η * d ^ 2 + (1 / (2 * Real.sqrt η)) * (2 * d ^ 4) - 2 * |d| ^ 3 := by
      have hne : Real.sqrt η ≠ 0 := hsq.ne'
      have hd2 : |d| ^ 2 = d ^ 2 := sq_abs d
      have hd4 : |d| ^ 4 = d ^ 4 := by
        calc |d| ^ 4 = (|d| ^ 2) ^ 2 := by ring
          _ = d ^ 4 := by rw [hd2]; ring
      calc Real.sqrt η * (|d| - |d| ^ 2 / Real.sqrt η) ^ 2
          = Real.sqrt η * |d| ^ 2 + |d| ^ 4 / Real.sqrt η - 2 * |d| ^ 3 := by
              field_simp [hne]; ring
        _ = Real.sqrt η * d ^ 2 + (1 / (2 * Real.sqrt η)) * (2 * d ^ 4) - 2 * |d| ^ 3 := by
              rw [hd2, hd4]; field_simp [hne]
    linarith
  obtain ⟨hiT, _⟩ := besq_setIntegral_moments hδ hR hst hE hInt
  have hZs1 : IntegrableOn Zs E P := by simpa using hInt 1 (by omega)
  have hZt1 : IntegrableOn Zt E P := by simpa using hiT 1 (by omega)
  have hd2_int : IntegrableOn (fun ω => (Zt ω - Zs ω) ^ 2) E P := by
    have : ∀ ω, (Zt ω - Zs ω) ^ 2 ≤ 2 * (Zt ω) ^ 2 + 2 * (Zs ω) ^ 2 :=
      fun ω => by nlinarith [sq_nonneg (Zt ω + Zs ω)]
    exact (((hiT 2 (by omega)).const_mul 2).add ((hInt 2 (by omega)).const_mul 2)).mono'
      (((hR.1.1.2.2 t).pow_const 2).sub ((hR.1.1.2.2 s).pow_const 2) |>.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact this ω)
  have hd4_int : IntegrableOn (fun ω => (Zt ω - Zs ω) ^ 4) E P := by
    have : ∀ ω, (Zt ω - Zs ω) ^ 4 ≤ 8 * (Zt ω) ^ 4 + 8 * (Zs ω) ^ 4 := fun ω => by
      have h1 : (Zt ω - Zs ω) ^ 2 ≤ 2 * ((Zt ω) ^ 2 + (Zs ω) ^ 2) := by
        nlinarith [sq_nonneg (Zt ω + Zs ω)]
      have h2 : ((Zt ω) ^ 2 + (Zs ω) ^ 2) ^ 2 ≤ 2 * ((Zt ω) ^ 4 + (Zs ω) ^ 4) := by
        nlinarith [sq_nonneg ((Zt ω) ^ 2 - (Zs ω) ^ 2)]
      nlinarith [sq_nonneg (Zt ω - Zs ω)]
    exact (((hiT 4 (by omega)).const_mul 8).add ((hInt 4 (by omega)).const_mul 8)).mono'
      (((hR.1.1.2.2 t).pow_const 2).sub ((hR.1.1.2.2 s).pow_const 2) |>.pow_const 4).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact this ω)
  have hrhs_int := (hd2_int.const_mul (Real.sqrt η / 2)).add
    (hd4_int.const_mul (1 / (2 * Real.sqrt η)))
  have hd3_int : IntegrableOn (fun ω => |Zt ω - Zs ω| ^ 3) E P :=
    hrhs_int.mono'
      ((((hR.1.1.2.2 t).pow_const 2).sub ((hR.1.1.2.2 s).pow_const 2)).abs.pow_const 3).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact ham _)
  have h32 : η ^ ((3 : ℝ) / 2) = η * Real.sqrt η := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by ring,
        Real.rpow_add hη_pos, Real.rpow_one]
  calc ∫ ω in E, |Zt ω - Zs ω| ^ 3 ∂P
      ≤ ∫ ω in E, (Real.sqrt η / 2 * (Zt ω - Zs ω) ^ 2 +
          1 / (2 * Real.sqrt η) * (Zt ω - Zs ω) ^ 4) ∂P :=
        integral_mono hd3_int hrhs_int fun ω => ham _
    _ = Real.sqrt η / 2 * (∫ ω in E, (Zt ω - Zs ω) ^ 2 ∂P) +
          1 / (2 * Real.sqrt η) * (∫ ω in E, (Zt ω - Zs ω) ^ 4 ∂P) := by
        rw [integral_add (hd2_int.const_mul _) (hd4_int.const_mul _),
            integral_const_mul, integral_const_mul]
    _ ≤ η ^ ((3 : ℝ) / 2) * (
          (∫ ω in E, (2 * Zs ω + δ * (δ + 2) * η) ∂P) +
          (∫ ω in E, (24 * (Zs ω) ^ 2 + 12 * (δ + 2) * (δ + 4) * η * Zs ω +
            δ * (δ + 2) * (δ + 4) * (δ + 6) * η ^ 2) ∂P)) := by
        rw [hc2, hc4, h32, mul_add (η * Real.sqrt η)]
        have hp1 : Real.sqrt η / 2 * (∫ ω in E, (4 * η * Zs ω + δ * (δ + 2) * η ^ 2) ∂P) ≤
            (η * Real.sqrt η) * (∫ ω in E, (2 * Zs ω + δ * (δ + 2) * η) ∂P) := by
          rw [← integral_const_mul, ← integral_const_mul]
          refine integral_mono (((hZs1.const_mul _).add (integrable_const _).integrableOn).const_mul _)
            (((hZs1.const_mul _).add (integrable_const _).integrableOn).const_mul _) fun ω => ?_
          have : 0 ≤ δ * (δ + 2) * η ^ 2 * Real.sqrt η := by positivity
          linarith
        have hp2 : (1 : ℝ) / (2 * Real.sqrt η) *
              (∫ ω in E, (48 * η ^ 2 * (Zs ω) ^ 2 + 24 * (δ + 2) * (δ + 4) * η ^ 3 * Zs ω +
                δ * (δ + 2) * (δ + 4) * (δ + 6) * η ^ 4) ∂P) ≤
            (η * Real.sqrt η) *
              (∫ ω in E, (24 * (Zs ω) ^ 2 + 12 * (δ + 2) * (δ + 4) * η * Zs ω +
                δ * (δ + 2) * (δ + 4) * (δ + 6) * η ^ 2) ∂P) := by
          rw [← integral_const_mul, ← integral_const_mul]
          refine integral_mono
            ((((hInt 2 (by omega)).const_mul _).add (hZs1.const_mul _)).add (integrable_const _).integrableOn
              |>.const_mul _)
            ((((hInt 2 (by omega)).const_mul _).add (hZs1.const_mul _)).add (integrable_const _).integrableOn
              |>.const_mul _) fun ω => ?_
          have hne : Real.sqrt η ≠ 0 := hsq.ne'
          have hid : (1 : ℝ) / (2 * Real.sqrt η) * η ^ 2 = η * Real.sqrt η / 2 := by
            field_simp; nlinarith [hsq2]
          have h1 : (1 : ℝ) / (2 * Real.sqrt η) *
              (48 * η ^ 2 * (Zs ω) ^ 2 + 24 * (δ + 2) * (δ + 4) * η ^ 3 * Zs ω +
                δ * (δ + 2) * (δ + 4) * (δ + 6) * η ^ 4) =
              η * Real.sqrt η * (24 * (Zs ω) ^ 2 + 12 * (δ + 2) * (δ + 4) * η * Zs ω +
                (1 / 2) * δ * (δ + 2) * (δ + 4) * (δ + 6) * η ^ 2) := by
            linear_combination (48 * (Zs ω) ^ 2 + 24 * (δ + 2) * (δ + 4) * η * Zs ω +
              δ * (δ + 2) * (δ + 4) * (δ + 6) * η ^ 2) * hid
          rw [h1]
          have hterm : 0 ≤ η * Real.sqrt η * (δ * (δ + 2) * (δ + 4) * (δ + 6) * η ^ 2) := by
            positivity
          linarith
        exact add_le_add hp1 hp2

/-- Supermartingale `W(r, z) = ∫_{c(r)}^∞ ρ^(-κ-1) exp(-ρ z) dρ` giving uniform positive survival. -/
noncomputable def survCut (A t₀ r : ℝ) : ℝ := 1 / (A + 2 * (t₀ - r))

noncomputable def survFun (κ A t₀ r z : ℝ) : ℝ :=
  ∫ ρ in Ici (survCut A t₀ r), ρ ^ (-κ - 1) * Real.exp (-ρ * z)

lemma integrableOn_rpow_neg_Ici {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) :
    IntegrableOn (fun ρ : ℝ => ρ ^ (-κ - 1)) (Ici c) volume ∧
      ∫ ρ in Ici c, ρ ^ (-κ - 1) = c ^ (-κ) / κ := by
  have hlt : -κ - 1 < -1 := by linarith
  have hi : IntegrableOn (fun ρ : ℝ => ρ ^ (-κ - 1)) (Ioi c) volume :=
    integrableOn_Ioi_rpow_of_lt hlt hc
  have heq_int : ∫ ρ in Ioi c, ρ ^ (-κ - 1) = c ^ (-κ) / κ := by
    rw [integral_Ioi_rpow_of_lt hlt hc]
    have : -κ - 1 + 1 = -κ := by ring
    rw [this]; ring
  exact ⟨hi.congr_set_ae Ioi_ae_eq_Ici.symm,
    (setIntegral_congr_set Ioi_ae_eq_Ici.symm).trans heq_int⟩

lemma survFun_integrable {κ c z : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hz : 0 ≤ z) :
    IntegrableOn (fun ρ : ℝ => ρ ^ (-κ - 1) * Real.exp (-ρ * z)) (Ici c) volume := by
  refine (integrableOn_rpow_neg_Ici hκ hc).1.mono' ?_ ?_
  · exact ((measurable_id.pow_const (-κ - 1)).mul
      (measurable_id.neg.mul_const z).exp).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with ρ hρ
    have hρ0 : 0 < ρ := lt_of_lt_of_le hc hρ
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hρ0 _) (Real.exp_pos _))]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hρ0.le _)
      (Real.exp_le_one_iff.mpr (by nlinarith))

lemma survFun_bounds {κ A t₀ r z : ℝ} (hκ : 0 < κ) (hA : 0 < A) (hr : r ≤ t₀) (hz : 0 ≤ z) :
    0 ≤ survFun κ A t₀ r z ∧ survFun κ A t₀ r z ≤ (A + 2 * (t₀ - r)) ^ κ / κ := by
  have hden : 0 < A + 2 * (t₀ - r) := by linarith
  have hc : 0 < survCut A t₀ r := one_div_pos.mpr hden
  refine ⟨setIntegral_nonneg measurableSet_Ici fun ρ hρ =>
    mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hc hρ).le _) (Real.exp_nonneg _), ?_⟩
  calc survFun κ A t₀ r z
      ≤ ∫ ρ in Ici (survCut A t₀ r), ρ ^ (-κ - 1) := by
        refine setIntegral_mono_on (survFun_integrable hκ hc hz)
          (integrableOn_rpow_neg_Ici hκ hc).1 measurableSet_Ici fun ρ hρ => ?_
        exact mul_le_of_le_one_right (Real.rpow_nonneg (lt_of_lt_of_le hc hρ).le _)
          (Real.exp_le_one_iff.mpr (by nlinarith [lt_of_lt_of_le hc hρ]))
    _ = (survCut A t₀ r) ^ (-κ) / κ := (integrableOn_rpow_neg_Ici hκ hc).2
    _ = (A + 2 * (t₀ - r)) ^ κ / κ := by
        congr 1; rw [survCut, one_div, Real.inv_rpow hden.le, ← Real.rpow_neg hden.le, neg_neg]

lemma survFun_supermart_kernel {δ A t₀ s t z : ℝ} (_hδ0 : 0 < δ) (hδ2 : δ < 2) (hA : 0 < A)
    (hst : s ≤ t) (ht : t ≤ t₀) (hz : 0 ≤ z) :
    let κ : ℝ := 1 - δ / 2
    ∫ ρ in Ici (survCut A t₀ t),
        ρ ^ (-κ - 1) * besselSqLaplace δ (t - s) (Real.sqrt z) ρ ≤
      survFun κ A t₀ s z := by
  intro κ
  have hκ : 0 < κ := by dsimp [κ]; linarith
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp [survFun, besselSqLaplace, Real.sq_sqrt hz]
  set Δ : ℝ := t - s
  have hΔ : 0 < Δ := sub_pos.mpr hlt
  set ct : ℝ := survCut A t₀ t
  set cs : ℝ := survCut A t₀ s
  have hdt : 0 < A + 2 * (t₀ - t) := by linarith
  have hds : 0 < A + 2 * (t₀ - s) := by linarith
  have hct : 0 < ct := one_div_pos.mpr hdt
  have hcs : 0 < cs := one_div_pos.mpr hds
  let φ : ℝ → ℝ := fun ρ => ρ / (1 + 2 * ρ * Δ)
  have hφ_ct : φ ct = cs := by
    simp only [φ, ct, cs, survCut, Δ]; field_simp; ring
  have hφ_lt : ∀ ρ ≥ ct, φ ρ < 1 / (2 * Δ) := fun ρ hρ => by
    have hρ0 : 0 < ρ := lt_of_lt_of_le hct hρ
    have hden : 0 < 1 + 2 * ρ * Δ := by positivity
    rw [div_lt_div_iff₀ hden (by positivity)]; linarith
  have hφ_ge : ∀ ρ ≥ ct, cs ≤ φ ρ := fun ρ hρ => by
    rw [← hφ_ct]
    have hρ0 : 0 < ρ := lt_of_lt_of_le hct hρ
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hφ_inj : InjOn φ (Ioi ct) := by
    intro a ha b hb hab
    have ha0 : 0 < a := hct.trans ha; have hb0 : 0 < b := hct.trans hb
    rw [div_eq_div_iff (by positivity) (by positivity)] at hab; linarith
  have hφ_der : ∀ ρ ∈ Ioi ct, HasDerivWithinAt φ ((1 + 2 * ρ * Δ) ^ (-2 : ℤ)) (Ioi ct) ρ := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hct.trans hρ
    have hden : 0 < 1 + 2 * ρ * Δ := by positivity
    have hd : HasDerivAt φ (1 / (1 + 2 * ρ * Δ) ^ 2) ρ := by
      exact ((hasDerivAt_id' ρ).div
        (((hasDerivAt_id' ρ).const_mul 2 |>.mul_const Δ).const_add 1) hden.ne').congr_deriv (by ring)
    exact hd.hasDerivWithinAt.congr_deriv (by rw [zpow_neg, one_div]; norm_cast)
  let g : ℝ → ℝ := fun u => u ^ (-κ - 1) * Real.exp (-u * z)
  have himg_sub : φ '' Ioi ct ⊆ Ici cs := by
    rintro _ ⟨ρ, hρ, rfl⟩; exact hφ_ge ρ hρ.le
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_der hφ_inj g
  have hpoint : ∀ ρ ∈ Ioi ct,
      |(1 + 2 * ρ * Δ) ^ (-2 : ℤ)| • g (φ ρ) =
        ρ ^ (-κ - 1) * besselSqLaplace δ Δ (Real.sqrt z) ρ := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hct.trans hρ
    have hden : 0 < 1 + 2 * ρ * Δ := by positivity
    simp only [g, φ, besselSqLaplace, Real.sq_sqrt hz, smul_eq_mul,
      abs_of_pos (zpow_pos hden (-2))]
    rw [Real.div_rpow hρ0.le hden.le, show -ρ * z / (1 + 2 * ρ * Δ) = -(ρ / (1 + 2 * ρ * Δ)) * z
      by ring]
    have hz2 : (1 + 2 * ρ * Δ) ^ (-2 : ℤ) = (1 + 2 * ρ * Δ) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    have hdiv : ρ ^ (-κ - 1) / (1 + 2 * ρ * Δ) ^ (-κ - 1) =
        ρ ^ (-κ - 1) * (1 + 2 * ρ * Δ) ^ (κ + 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hden.le, show -(-κ - 1) = κ + 1 by ring]
    have hcomb : (1 + 2 * ρ * Δ) ^ (-2 : ℝ) * (1 + 2 * ρ * Δ) ^ (κ + 1) =
        (1 + 2 * ρ * Δ) ^ (-δ / 2) := by
      rw [← Real.rpow_add hden]; congr 1; dsimp [κ]; ring
    rw [hz2, hdiv]
    calc (1 + 2 * ρ * Δ) ^ (-2 : ℝ) * (ρ ^ (-κ - 1) * (1 + 2 * ρ * Δ) ^ (κ + 1) *
            Real.exp (-(ρ / (1 + 2 * ρ * Δ)) * z))
        = ρ ^ (-κ - 1) * (((1 + 2 * ρ * Δ) ^ (-2 : ℝ) * (1 + 2 * ρ * Δ) ^ (κ + 1)) *
            Real.exp (-(ρ / (1 + 2 * ρ * Δ)) * z)) := by ring
      _ = _ := by rw [hcomb]
  calc ∫ ρ in Ici ct, ρ ^ (-κ - 1) * besselSqLaplace δ Δ (Real.sqrt z) ρ
      = ∫ ρ in Ioi ct, ρ ^ (-κ - 1) * besselSqLaplace δ Δ (Real.sqrt z) ρ :=
        setIntegral_congr_set Ioi_ae_eq_Ici.symm
    _ = ∫ ρ in Ioi ct, |(1 + 2 * ρ * Δ) ^ (-2 : ℤ)| • g (φ ρ) :=
        setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => (hpoint ρ hρ).symm
    _ = ∫ u in φ '' Ioi ct, g u := hchg.symm
    _ ≤ ∫ u in Ici cs, g u :=
        setIntegral_mono_set (survFun_integrable hκ hcs hz)
          ((ae_restrict_mem measurableSet_Ici).mono fun u hu => by
            have hu0 : 0 < u := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) hu
            exact mul_nonneg (Real.rpow_nonneg hu0.le _) (Real.exp_nonneg _))
          (LE.le.eventuallyLE himg_sub)

lemma survFun_continuousOn {κ A t₀ : ℝ} (hκ : 0 < κ) (hA : 0 < A) :
    ContinuousOn (fun p : ℝ × ℝ => survFun κ A t₀ p.1 p.2) (Iic t₀ ×ˢ Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_seqContinuous.mpr fun seq p hseq => ?_
  have hpr : (p : ℝ × ℝ).1 ≤ t₀ := p.2.1
  have hpz : 0 ≤ (p : ℝ × ℝ).2 := p.2.2
  have hsn : ∀ n, (seq n : ℝ × ℝ).1 ≤ t₀ ∧ 0 ≤ (seq n : ℝ × ℝ).2 := fun n => (seq n).2
  have hc_min : 0 < 1 / (A + 2 * (t₀ - ((p : ℝ × ℝ).1 - 1))) :=
    one_div_pos.mpr (by linarith)
  set c₀ : ℝ := 1 / (A + 2 * (t₀ - ((p : ℝ × ℝ).1 - 1)))
  have hr_conv : Tendsto (fun n => (seq n : ℝ × ℝ).1) atTop (𝓝 (p : ℝ × ℝ).1) :=
    (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp hseq
  have hz_conv : Tendsto (fun n => (seq n : ℝ × ℝ).2) atTop (𝓝 (p : ℝ × ℝ).2) :=
    (continuous_snd.comp continuous_subtype_val).continuousAt.tendsto.comp hseq
  have hc_conv : Tendsto (fun n => survCut A t₀ (seq n : ℝ × ℝ).1) atTop
      (𝓝 (survCut A t₀ (p : ℝ × ℝ).1)) := by
    refine tendsto_const_nhds.div (tendsto_const_nhds.add
      ((tendsto_const_nhds.sub hr_conv).const_mul 2)) (by linarith : A + 2 * (t₀ - (p : ℝ × ℝ).1) ≠ 0)
  let bound : ℝ → ℝ := (Ici c₀).indicator fun ρ => ρ ^ (-κ - 1)
  have hbound_int : Integrable bound volume :=
    (integrableOn_rpow_neg_Ici hκ hc_min).1.integrable_indicator measurableSet_Ici
  let fn : ℕ → ℝ → ℝ := fun n ρ =>
    (Ici (survCut A t₀ (seq n : ℝ × ℝ).1)).indicator
      (fun ρ => ρ ^ (-κ - 1) * Real.exp (-ρ * (seq n : ℝ × ℝ).2)) ρ
  let f0 : ℝ → ℝ := fun ρ =>
    (Ici (survCut A t₀ (p : ℝ × ℝ).1)).indicator
      (fun ρ => ρ ^ (-κ - 1) * Real.exp (-ρ * (p : ℝ × ℝ).2)) ρ
  have hev_dom : ∀ᶠ n in atTop, ∀ᵐ ρ ∂volume, ‖fn n ρ‖ ≤ bound ρ := by
    filter_upwards [hr_conv.eventually (lt_mem_nhds (by linarith : (p : ℝ × ℝ).1 - 1 < (p : ℝ × ℝ).1))]
      with n hn
    refine ae_of_all _ fun ρ => ?_
    have hc_le : c₀ ≤ survCut A t₀ (seq n : ℝ × ℝ).1 :=
      one_div_le_one_div_of_le (by linarith [(hsn n).1]) (by linarith)
    by_cases hρ : survCut A t₀ (seq n : ℝ × ℝ).1 ≤ ρ
    · have hρ0 : 0 < ρ := lt_of_lt_of_le hc_min (hc_le.trans hρ)
      have h1 : fn n ρ = ρ ^ (-κ - 1) * Real.exp (-ρ * (seq n : ℝ × ℝ).2) := if_pos hρ
      have h2 : bound ρ = ρ ^ (-κ - 1) := if_pos (hc_le.trans hρ)
      rw [h1, h2, Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos hρ0 _) (Real.exp_pos _))]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hρ0.le _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ0.le) (hsn n).2))
    · have h1 : fn n ρ = 0 := if_neg hρ
      rw [h1, norm_zero]
      exact indicator_nonneg (fun r (hr : r ∈ Ici c₀) =>
        Real.rpow_nonneg (lt_of_lt_of_le hc_min hr).le _) ρ
  have hae_pt : ∀ᵐ ρ ∂volume, Tendsto (fun n => fn n ρ) atTop (𝓝 (f0 ρ)) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (survCut A t₀ (p : ℝ × ℝ).1))] with ρ hρ
    rcases lt_or_gt_of_ne hρ with hlt | hgt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hc_conv.eventually (lt_mem_nhds hlt)] with n hn
      simp [fn, f0, not_le_of_gt hlt, not_le_of_gt hn]
    · have hρ0 : 0 < ρ := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) hgt.le
      have hval : Tendsto (fun n => ρ ^ (-κ - 1) * Real.exp (-ρ * (seq n : ℝ × ℝ).2)) atTop
          (𝓝 (ρ ^ (-κ - 1) * Real.exp (-ρ * (p : ℝ × ℝ).2))) :=
        ((Real.continuous_exp.tendsto _).comp (hz_conv.const_mul (-ρ))).const_mul _
      have hf0eq : f0 ρ = ρ ^ (-κ - 1) * Real.exp (-ρ * (p : ℝ × ℝ).2) := if_pos hgt.le
      rw [hf0eq]
      refine hval.congr' ?_
      filter_upwards [hc_conv.eventually (gt_mem_nhds hgt)] with n hn
      exact (if_pos hn.le).symm
  have hconv := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun n =>
      (((measurable_id.pow_const (-κ - 1)).mul
        (measurable_id.neg.mul_const _).exp).indicator measurableSet_Ici).aestronglyMeasurable)
    hev_dom hbound_int hae_pt
  have hfn_eq : ∀ n, ∫ ρ, fn n ρ = survFun κ A t₀ (seq n : ℝ × ℝ).1 (seq n : ℝ × ℝ).2 := fun n => by
    simp only [fn, survFun, integral_indicator measurableSet_Ici]
  have hf0_eq : ∫ ρ, f0 ρ = survFun κ A t₀ (p : ℝ × ℝ).1 (p : ℝ × ℝ).2 := by
    simp only [f0, survFun, integral_indicator measurableSet_Ici]
  rw [hf0_eq] at hconv
  exact hconv.congr hfn_eq

lemma bessel_survival_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) (t₀ : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (R : Ω → ℝ≥0 → ℝ), IsBesselProcess δ P R →
        ∀ B : Set Ω, MeasurableSet[pastSigma R 0] B → (∀ ω ∈ B, ε / 2 ≤ R ω 0) →
          (P (B ∩ {ω | hitZeroTime R 0 ω ≤ (t₀ : ℝ≥0∞)})).toReal ≤
            (1 - q) * (P B).toReal := by
  set κ : ℝ := 1 - δ / 2
  have hκ0 : 0 < κ := by change 0 < 1 - δ / 2; linarith
  have hκ1 : κ < 1 := by change 1 - δ / 2 < 1; linarith
  have h1mκ : 0 < 1 - κ := by linarith
  let z₀ : ℝ := (ε / 2) ^ 2
  have hz₀ : 0 < z₀ := by positivity
  let A : ℝ := max z₀ ((8 * ((t₀ : ℝ) + 1) * (1 / z₀) ^ κ + 1) ^ (1 / (1 - κ)))
  have hA_ge_z : z₀ ≤ A := le_max_left _ _
  have hA_pos : 0 < A := lt_of_lt_of_le hz₀ hA_ge_z
  have hA_big : 8 * (t₀ : ℝ) * (1 / z₀) ^ κ ≤ A ^ (1 - κ) := by
    have hbase : 0 < 8 * ((t₀ : ℝ) + 1) * (1 / z₀) ^ κ + 1 := by positivity
    have hle : (8 * ((t₀ : ℝ) + 1) * (1 / z₀) ^ κ + 1) ^ (1 / (1 - κ)) ≤ A := le_max_right _ _
    have hp := Real.rpow_le_rpow (by positivity) hle h1mκ.le
    rw [← Real.rpow_mul hbase.le, one_div_mul_cancel h1mκ.ne', Real.rpow_one] at hp
    have : 8 * (t₀ : ℝ) * (1 / z₀) ^ κ ≤ 8 * ((t₀ : ℝ) + 1) * (1 / z₀) ^ κ + 1 := by
      have : 0 ≤ (1 / z₀) ^ κ := by positivity
      nlinarith
    exact this.trans hp
  set q : ℝ := (1 / 4) * (z₀ / A) ^ κ
  have hq_pos : 0 < q := by positivity
  have hq_le1 : q ≤ 1 := by
    have hle1 : (z₀ / A) ^ κ ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one hA_pos).mpr hA_ge_z) hκ0.le
    change (1 / 4) * (z₀ / A) ^ κ ≤ 1; linarith
  have hratio : κ / A ^ κ * survFun κ A (t₀ : ℝ) 0 z₀ ≤ 1 - q := by
    set c₀ : ℝ := survCut A (t₀ : ℝ) 0
    set c₁ : ℝ := 1 / A
    set c₂ : ℝ := 1 / z₀
    have hc₀ : 0 < c₀ := one_div_pos.mpr (by linarith [NNReal.coe_nonneg t₀])
    have hc₁ : 0 < c₁ := one_div_pos.mpr hA_pos
    have hc₀₁ : c₀ ≤ c₁ := one_div_le_one_div_of_le hA_pos (by linarith [NNReal.coe_nonneg t₀])
    have hc₁₂ : c₁ ≤ c₂ := one_div_le_one_div_of_le hz₀ hA_ge_z
    have hexp_half : ∀ ρ ≥ c₂, Real.exp (-ρ * z₀) ≤ 1 / 2 := fun ρ hρ => by
      have h1 : 1 ≤ ρ * z₀ := by have := mul_le_mul_of_nonneg_right hρ hz₀.le; rwa [one_div_mul_cancel hz₀.ne'] at this
      have he1 : Real.exp (-ρ * z₀) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have he2 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      exact he1.trans he2
    have hsplit : survFun κ A (t₀ : ℝ) 0 z₀ ≤
        (∫ ρ in Ici c₀, ρ ^ (-κ - 1)) - (1 / 2) * ∫ ρ in Ici c₂, ρ ^ (-κ - 1) := by
      have hi1 := (integrableOn_rpow_neg_Ici hκ0 hc₀).1
      have hi2 := survFun_integrable hκ0 hc₀ hz₀.le
      have hdiff : (1 / 2 : ℝ) * ∫ ρ in Ici c₂, ρ ^ (-κ - 1) ≤
          ∫ ρ in Ici c₀, (ρ ^ (-κ - 1) - ρ ^ (-κ - 1) * Real.exp (-ρ * z₀)) := by
        rw [← integral_const_mul]
        calc ∫ ρ in Ici c₂, (1 / 2 : ℝ) * ρ ^ (-κ - 1)
            ≤ ∫ ρ in Ici c₂, (ρ ^ (-κ - 1) - ρ ^ (-κ - 1) * Real.exp (-ρ * z₀)) := by
              refine setIntegral_mono_on ((integrableOn_rpow_neg_Ici hκ0 (lt_of_lt_of_le hc₁ hc₁₂)).1.const_mul _)
                ((hi1.sub hi2).mono_set (Ici_subset_Ici.mpr (hc₀₁.trans hc₁₂))) measurableSet_Ici
                fun ρ hρ => ?_
              have hp : 0 ≤ ρ ^ (-κ - 1) :=
                Real.rpow_nonneg (lt_of_lt_of_le hc₀ (hc₀₁.trans (hc₁₂.trans hρ))).le _
              nlinarith [hexp_half ρ hρ]
          _ ≤ ∫ ρ in Ici c₀, (ρ ^ (-κ - 1) - ρ ^ (-κ - 1) * Real.exp (-ρ * z₀)) := by
              refine setIntegral_mono_set (hi1.sub hi2) ?_
                (Ici_subset_Ici.mpr (hc₀₁.trans hc₁₂)).eventuallyLE
              filter_upwards [ae_restrict_mem measurableSet_Ici] with ρ hρ
              have hρ0 : 0 < ρ := lt_of_lt_of_le hc₀ hρ
              exact sub_nonneg.mpr (mul_le_of_le_one_right (Real.rpow_nonneg hρ0.le _)
                (Real.exp_le_one_iff.mpr (by nlinarith)))
      rw [integral_sub hi1 hi2] at hdiff
      unfold survFun; linarith
    rw [(integrableOn_rpow_neg_Ici hκ0 hc₀).2,
        (integrableOn_rpow_neg_Ici hκ0 (one_div_pos.mpr hz₀)).2] at hsplit
    have hc₀_val : c₀ ^ (-κ) = (A + 2 * (t₀ : ℝ)) ^ κ := by
      simp only [c₀, survCut, sub_zero, one_div]
      rw [Real.inv_rpow (by linarith [NNReal.coe_nonneg t₀]),
          ← Real.rpow_neg (by linarith [NNReal.coe_nonneg t₀]), neg_neg]
    have hc₂_val : c₂ ^ (-κ) = z₀ ^ κ := by
      simp only [c₂, one_div]; rw [Real.inv_rpow hz₀.le, ← Real.rpow_neg hz₀.le, neg_neg]
    rw [hc₀_val, hc₂_val] at hsplit
    have hAκ : 0 < A ^ κ := Real.rpow_pos_of_pos hA_pos κ
    have hmul := mul_le_mul_of_nonneg_left hsplit (div_nonneg hκ0.le hAκ.le)
    have hsimp : κ / A ^ κ * ((A + 2 * (t₀ : ℝ)) ^ κ / κ - 1 / 2 * (z₀ ^ κ / κ)) =
        (1 + 2 * (t₀ : ℝ) / A) ^ κ - 2 * q := by
      have h1 : (A + 2 * (t₀ : ℝ)) ^ κ / A ^ κ = (1 + 2 * (t₀ : ℝ) / A) ^ κ := by
        rw [← Real.div_rpow (by linarith [NNReal.coe_nonneg t₀]) hA_pos.le]
        congr 1; field_simp
      have h2 : z₀ ^ κ / A ^ κ = (z₀ / A) ^ κ := (Real.div_rpow hz₀.le hA_pos.le κ).symm
      have hκne : κ ≠ 0 := hκ0.ne'; have hAne : A ^ κ ≠ 0 := hAκ.ne'
      simp only [q]
      calc κ / A ^ κ * ((A + 2 * (t₀ : ℝ)) ^ κ / κ - 1 / 2 * (z₀ ^ κ / κ))
          = (A + 2 * (t₀ : ℝ)) ^ κ / A ^ κ - 2 * (1 / 4 * (z₀ ^ κ / A ^ κ)) := by
            field_simp; ring
        _ = (1 + 2 * (t₀ : ℝ) / A) ^ κ - 2 * (1 / 4 * (z₀ / A) ^ κ) := by rw [h1, h2]
    rw [hsimp] at hmul
    -- Bernoulli bound: (1 + y)^κ ≤ 1 + y for y ≥ 0, κ ∈ (0, 1)
    have hbern : (1 + 2 * (t₀ : ℝ) / A) ^ κ ≤ 1 + 2 * (t₀ : ℝ) / A :=
      (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + 2 * (t₀ : ℝ) / A by
        have : 0 ≤ 2 * (t₀ : ℝ) / A := div_nonneg (mul_nonneg zero_le_two (NNReal.coe_nonneg t₀)) hA_pos.le
        linarith) hκ1.le).trans_eq (Real.rpow_one _)
    have h2t : 2 * (t₀ : ℝ) / A ≤ q := by
      simp only [q]
      rw [div_le_iff₀ hA_pos, Real.div_rpow hz₀.le hA_pos.le]
      have hA1 : A = A ^ (1 - κ) * A ^ κ := by
        rw [← Real.rpow_add hA_pos]; ring_nf; exact (Real.rpow_one A).symm
      have hzinv : (1 / z₀) ^ κ * z₀ ^ κ = 1 := by
        rw [← Real.mul_rpow (by positivity) hz₀.le, one_div_mul_cancel hz₀.ne', Real.one_rpow]
      have hmul2 := mul_le_mul_of_nonneg_right hA_big (Real.rpow_nonneg hz₀.le κ)
      rw [mul_assoc, hzinv, mul_one] at hmul2
      calc 2 * (t₀ : ℝ) = (1 / 4) * (8 * (t₀ : ℝ)) := by ring
        _ ≤ (1 / 4) * (A ^ (1 - κ) * z₀ ^ κ) := by linarith
        _ = 1 / 4 * (z₀ ^ κ / A ^ κ) * A := by
            have hne : A ^ κ ≠ 0 := (Real.rpow_pos_of_pos hA_pos κ).ne'
            have hdiv : A / A ^ κ = A ^ (1 - κ) := (div_eq_iff hne).mpr hA1
            rw [show 1 / 4 * (z₀ ^ κ / A ^ κ) * A = 1 / 4 * (z₀ ^ κ * (A / A ^ κ)) by ring, hdiv]
            ring
    linarith
  refine ⟨q, hq_pos, hq_le1, fun Ω _ P _ R hR B hB hBge => ?_⟩
  have hBamb : MeasurableSet B := pastSigma_le hR.1.1 0 B hB
  -- One-step supermartingale property for W(r, R_r^2)
  have hsuper : ∀ (s t : ℝ≥0), s ≤ t → t ≤ t₀ → ∀ G : Set Ω,
      MeasurableSet[pastSigma R s] G →
      ∫ ω in G, survFun κ A (t₀ : ℝ) (t : ℝ) ((R ω t) ^ 2) ∂P ≤
        ∫ ω in G, survFun κ A (t₀ : ℝ) (s : ℝ) ((R ω s) ^ 2) ∂P := by
    intro s t hst htt₀ G hG
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    have hGamb : MeasurableSet G := pastSigma_le hR.1.1 s G hG
    set ct : ℝ := survCut A (t₀ : ℝ) (t : ℝ)
    have hct : 0 < ct := one_div_pos.mpr (by linarith [show (t : ℝ) ≤ t₀ from htt₀])
    let μρ : Measure ℝ := volume.restrict (Ici ct)
    -- Swap set-integral over G and integral over ρ ≥ ct via Tonelli (nonnegative integrand)
    have htonL : ∫ ω in G, survFun κ A (t₀ : ℝ) (t : ℝ) ((R ω t) ^ 2) ∂P =
        ∫ ρ, (ρ ^ (-κ - 1) * ∫ ω in G, Real.exp (-ρ * (R ω t) ^ 2) ∂P) ∂μρ := by
      have hf_prod : Integrable (fun p : Ω × ℝ =>
          p.2 ^ (-κ - 1) * Real.exp (-p.2 * (R p.1 t) ^ 2)) ((P.restrict G).prod μρ) := by
        refine ⟨(((measurable_snd.pow_const _).mul
          ((measurable_snd.neg.mul ((hR.1.1.2.2 t).comp measurable_fst |>.pow_const 2)).exp))).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_enorm]
        have hmp : AEMeasurable (fun p : Ω × ℝ =>
            ‖p.2 ^ (-κ - 1) * Real.exp (-p.2 * (R p.1 t) ^ 2)‖ₑ) ((P.restrict G).prod μρ) :=
          (((measurable_snd.pow_const (-κ - 1)).mul
            ((measurable_snd.neg.mul (((hR.1.1.2.2 t).comp measurable_fst).pow_const 2)).exp)).enorm).aemeasurable
        rw [lintegral_prod_symm _ hmp]
        refine lt_of_le_of_lt (b := ∫⁻ ρ, ENNReal.ofReal (ρ ^ (-κ - 1)) ∂μρ) ?_ ?_
        · refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ici] with ρ hρ
          have hρ0 : 0 < ρ := lt_of_lt_of_le hct hρ
          calc ∫⁻ ω in G, ‖ρ ^ (-κ - 1) * Real.exp (-ρ * (R ω t) ^ 2)‖ₑ ∂P
              ≤ ∫⁻ _ in G, ENNReal.ofReal (ρ ^ (-κ - 1)) ∂P := lintegral_mono fun ω => by
                rw [Real.enorm_eq_ofReal (by positivity)]
                exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (Real.rpow_nonneg hρ0.le _)
                  (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (R ω t)])))
            _ = ENNReal.ofReal (ρ ^ (-κ - 1)) * P G := by simp
            _ ≤ ENNReal.ofReal (ρ ^ (-κ - 1)) * 1 := mul_le_mul_of_nonneg_left prob_le_one zero_le
            _ = ENNReal.ofReal (ρ ^ (-κ - 1)) := mul_one _
        · rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_neg_Ici hκ0 hct).1
            (by filter_upwards [ae_restrict_mem measurableSet_Ici] with ρ hρ
                exact Real.rpow_nonneg (lt_of_lt_of_le hct hρ).le _)]
          exact ENNReal.ofReal_lt_top
      change ∫ x in G, ∫ y, y ^ (-κ - 1) * Real.exp (-y * (R x t) ^ 2) ∂μρ ∂P = _
      rw [← integral_prod _ hf_prod, integral_prod_symm _ hf_prod]; simp only [integral_const_mul]
    have htonR : ∫ ρ, (ρ ^ (-κ - 1) *
        ∫ ω in G, besselSqLaplace δ ((t : ℝ) - (s : ℝ)) (R ω s) ρ ∂P) ∂μρ =
        ∫ ω in G, (∫ ρ, ρ ^ (-κ - 1) * besselSqLaplace δ ((t : ℝ) - (s : ℝ)) (R ω s) ρ ∂μρ) ∂P := by
      have hf_prod : Integrable (fun p : Ω × ℝ =>
          p.2 ^ (-κ - 1) * besselSqLaplace δ ((t : ℝ) - (s : ℝ)) (R p.1 s) p.2)
          ((P.restrict G).prod μρ) := by
        have hm : Measurable (fun p : Ω × ℝ =>
            p.2 ^ (-κ - 1) * besselSqLaplace δ ((t : ℝ) - (s : ℝ)) (R p.1 s) p.2) := by
          unfold besselSqLaplace
          have hms : Measurable (fun p : Ω × ℝ => R p.1 s) := (hR.1.1.2.2 s).comp measurable_fst
          exact (measurable_snd.pow_const _).mul
            (((measurable_const.add ((measurable_snd.const_mul 2).mul_const _)).pow_const _).mul
              (((measurable_snd.neg.mul (hms.pow_const 2)).div
                (measurable_const.add ((measurable_snd.const_mul 2).mul_const _))).exp))
        refine ⟨hm.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hm.enorm.aemeasurable]
        refine lt_of_le_of_lt (b := ∫⁻ ρ, ENNReal.ofReal (ρ ^ (-κ - 1)) ∂μρ) ?_ ?_
        · refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ici] with ρ hρ
          have hρ0 : 0 < ρ := lt_of_lt_of_le hct hρ
          have hh0 : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
          calc ∫⁻ ω in G, ‖ρ ^ (-κ - 1) * besselSqLaplace δ ((t : ℝ) - (s : ℝ)) (R ω s) ρ‖ₑ ∂P
              ≤ ∫⁻ _ in G, ENNReal.ofReal (ρ ^ (-κ - 1)) ∂P := lintegral_mono fun ω => by
                have hb := lapKer_bounds hδ0 hh0 (sq_nonneg (R ω s)) 0 hρ0.le
                rw [lapKer_zero_eq] at hb
                rw [Real.enorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg hρ0.le _) hb.1)]
                exact ENNReal.ofReal_le_ofReal
                  (mul_le_of_le_one_right (Real.rpow_nonneg hρ0.le _) hb.2)
            _ ≤ ENNReal.ofReal (ρ ^ (-κ - 1)) := by
                simp only [lintegral_const, Measure.restrict_apply_univ]
                exact mul_le_of_le_one_right' prob_le_one
        · rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_neg_Ici hκ0 hct).1
            (by filter_upwards [ae_restrict_mem measurableSet_Ici] with ρ hρ
                exact Real.rpow_nonneg (lt_of_lt_of_le hct hρ).le _)]
          exact ENNReal.ofReal_lt_top
      rw [← integral_prod _ hf_prod, integral_prod_symm _ hf_prod]; simp only [integral_const_mul]
    have hcongr : ∫ ρ, (ρ ^ (-κ - 1) * ∫ ω in G, Real.exp (-ρ * (R ω t) ^ 2) ∂P) ∂μρ =
        ∫ ρ, (ρ ^ (-κ - 1) *
          ∫ ω in G, besselSqLaplace δ ((t : ℝ) - (s : ℝ)) (R ω s) ρ ∂P) ∂μρ := by
      refine setIntegral_congr_fun measurableSet_Ici fun ρ hρ => congrArg _ ?_
      have hρ0 : 0 < ρ := lt_of_lt_of_le hct hρ
      simpa only [lapKer_zero_eq] using laplace_setIntegral_bessel hR hst hG hρ0
    have hW_meas : ∀ (u : ℝ≥0), u ≤ t₀ →
        AEStronglyMeasurable (fun ω => survFun κ A (t₀ : ℝ) (u : ℝ) ((R ω u) ^ 2))
          (P.restrict G) := fun u hu => by
      have hc : Continuous (fun z : ℝ => survFun κ A (t₀ : ℝ) (u : ℝ) (max 0 z)) :=
        (survFun_continuousOn hκ0 hA_pos).comp_continuous
          (continuous_const.prodMk (continuous_const.max continuous_id))
          fun z => ⟨hu, le_max_left 0 z⟩
      have heq : (fun ω => survFun κ A (t₀ : ℝ) (u : ℝ) ((R ω u) ^ 2)) =
          fun ω => survFun κ A (t₀ : ℝ) (u : ℝ) (max 0 ((R ω u) ^ 2)) := by
        ext ω; rw [max_eq_right (sq_nonneg _)]
      rw [heq]; exact (hc.measurable.comp ((hR.1.1.2.2 u).pow_const 2)).aestronglyMeasurable
    have hW_int : IntegrableOn (fun ω => survFun κ A (t₀ : ℝ) (s : ℝ) ((R ω s) ^ 2)) G P :=
      Integrable.of_bound (hW_meas s (hst.trans htt₀))
        ((A + 2 * ((t₀ : ℝ) - (s : ℝ))) ^ κ / κ)
        (ae_of_all _ fun ω => by
          have hb := survFun_bounds (κ := κ) (A := A) hκ0 hA_pos (NNReal.coe_le_coe.mpr (hst.trans htt₀)) (sq_nonneg (R ω s))
          rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
    rw [htonL, hcongr, htonR]
    have hL_int : IntegrableOn (fun ω =>
        ∫ ρ, ρ ^ (-κ - 1) * besselSqLaplace δ ((t : ℝ) - (s : ℝ)) (R ω s) ρ ∂μρ) G P := by
      refine hW_int.mono' ?_ (ae_of_all _ fun ω => ?_)
      · have hm : Measurable (fun p : Ω × ℝ =>
            p.2 ^ (-κ - 1) * besselSqLaplace δ ((t : ℝ) - (s : ℝ)) (R p.1 s) p.2) := by
          unfold besselSqLaplace
          have hms : Measurable (fun p : Ω × ℝ => R p.1 s) := (hR.1.1.2.2 s).comp measurable_fst
          exact (measurable_snd.pow_const _).mul
            (((measurable_const.add ((measurable_snd.const_mul 2).mul_const _)).pow_const _).mul
              (((measurable_snd.neg.mul (hms.pow_const 2)).div
                (measurable_const.add ((measurable_snd.const_mul 2).mul_const _))).exp))
        exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      · have hnn : 0 ≤ ∫ ρ, ρ ^ (-κ - 1) *
            besselSqLaplace δ ((t : ℝ) - (s : ℝ)) (R ω s) ρ ∂μρ :=
          setIntegral_nonneg measurableSet_Ici fun ρ hρ =>
            mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hct hρ).le _)
              (by rw [← lapKer_zero_eq]
                  exact (lapKer_bounds hδ0 (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))
                    (sq_nonneg _) 0 (lt_of_lt_of_le hct hρ).le).1)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have := survFun_supermart_kernel hδ0 hδ2 hA_pos (show (s : ℝ) ≤ t from hst)
          (show (t : ℝ) ≤ t₀ from htt₀) (sq_nonneg (R ω s))
        rwa [Real.sqrt_sq (hR.1.1.2.1 ω s)] at this
    refine integral_mono hL_int hW_int fun ω => ?_
    have := survFun_supermart_kernel hδ0 hδ2 hA_pos (show (s : ℝ) ≤ t from hst)
      (show (t : ℝ) ≤ t₀ from htt₀) (sq_nonneg (R ω s))
    rwa [Real.sqrt_sq (hR.1.1.2.1 ω s)] at this
  -- Apply discrete optional stopping along dyadic hitting time, then pass to n → ∞
  let Mbound : ℝ := (A + 2 * (t₀ : ℝ)) ^ κ / κ
  have hW_step : ∀ n : ℕ,
      ∫ ω in B, survFun κ A (t₀ : ℝ)
        (dyadGrid t₀ n (dyadHitIdx t₀ n (R ω)) : ℝ)
        ((R ω (dyadGrid t₀ n (dyadHitIdx t₀ n (R ω)))) ^ 2) ∂P ≤
      ∫ ω in B, survFun κ A (t₀ : ℝ) 0 ((R ω 0) ^ 2) ∂P := by
    intro n
    let M : ℕ → Ω → ℝ := fun j ω =>
      survFun κ A (t₀ : ℝ) (dyadGrid t₀ n j : ℝ) ((R ω (dyadGrid t₀ n j)) ^ 2)
    have hMint : ∀ j ≤ 2 ^ n, IntegrableOn (M j) B P := fun j hj => by
      have hjt : dyadGrid t₀ n j ≤ t₀ := dyadGrid_le t₀ n hj
      have hc : Continuous (fun z : ℝ => survFun κ A (t₀ : ℝ) (dyadGrid t₀ n j : ℝ) (max 0 z)) :=
        (survFun_continuousOn hκ0 hA_pos).comp_continuous
          (continuous_const.prodMk (continuous_const.max continuous_id))
          fun z => ⟨hjt, le_max_left 0 z⟩
      have hm : Measurable (M j) := by
        have heq : M j = (fun z : ℝ => survFun κ A (t₀ : ℝ) (dyadGrid t₀ n j : ℝ) (max 0 z)) ∘
            (fun ω => (R ω (dyadGrid t₀ n j)) ^ 2) :=
          funext fun ω => by simp [M, max_eq_right (sq_nonneg _)]
        rw [heq]; exact hc.measurable.comp ((hR.1.1.2.2 (dyadGrid t₀ n j)).pow_const 2)
      exact (Integrable.of_bound hm.aestronglyMeasurable Mbound (ae_of_all _ fun ω => by
        have hjt' : (dyadGrid t₀ n j : ℝ) ≤ t₀ := hjt
        have hj0 : (0 : ℝ) ≤ dyadGrid t₀ n j := NNReal.coe_nonneg _
        have hb := survFun_bounds hκ0 hA_pos hjt' (sq_nonneg (R ω (dyadGrid t₀ n j)))
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
        exact hb.2.trans (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (by linarith) (by linarith) hκ0.le) hκ0.le))).integrableOn
    have hG_past : ∀ j < 2 ^ n,
        MeasurableSet[pastSigma R (dyadGrid t₀ n j)] (B ∩ {ω | j < dyadHitIdx t₀ n (R ω)}) :=
      fun j hj => (pastSigma_mono R zero_le B hB).inter
        (measurableSet_dyadHitIdx_past hR.1.1 t₀ n hj)
    have hopt := discrete_opt_stop_le P (2 ^ n) (fun ω => dyadHitIdx t₀ n (R ω)) M B hMint
      (fun j hj => hsuper _ _ (dyadGrid_mono t₀ n (Nat.le_succ j)) (dyadGrid_le t₀ n hj) _
        (hG_past j hj))
      (fun j hj => pastSigma_le hR.1.1 _ _ (hG_past j hj))
      hBamb (fun ω => dyadHitIdx_le t₀ n (R ω))
    simpa [M, dyadGrid_zero] using hopt
  -- Pass n → ∞ by Dominated Convergence
  let fn : ℕ → Ω → ℝ := fun n ω =>
    survFun κ A (t₀ : ℝ) (dyadGrid t₀ n (dyadHitIdx t₀ n (R ω)) : ℝ)
      ((R ω (dyadGrid t₀ n (dyadHitIdx t₀ n (R ω)))) ^ 2)
  let f0 : Ω → ℝ := fun ω =>
    survFun κ A (t₀ : ℝ) (stopDur R 0 t₀ ω : ℝ) ((R ω (stopDur R 0 t₀ ω)) ^ 2)
  have hfn_m : ∀ n, AEStronglyMeasurable (fn n) (P.restrict B) := fun n => by
    have hm_idx : Measurable (fun ω => dyadHitIdx t₀ n (R ω)) :=
      (measurable_dyadHitIdx_pi t₀ n).comp (measurable_pi_iff.mpr hR.1.1.2.2)
    have hm_r : Measurable (fun ω => (dyadGrid t₀ n (dyadHitIdx t₀ n (R ω)) : ℝ)) :=
      (measurable_from_nat (f := fun j => (dyadGrid t₀ n j : ℝ))).comp hm_idx
    have hm_z : Measurable (fun ω => (R ω (dyadGrid t₀ n (dyadHitIdx t₀ n (R ω)))) ^ 2) := by
      simpa only [Function.comp_def, Real.toNNReal_coe, id_eq] using
        (((measurable_joint_process hR.1.1).comp (hm_r.prodMk measurable_id)).pow_const 2)
    have hcont := survFun_continuousOn (κ := κ) (A := A) (t₀ := (t₀ : ℝ)) hκ0 hA_pos
    let clamp : ℝ × ℝ → ℝ × ℝ := fun p => (min (t₀ : ℝ) p.1, max 0 p.2)
    have hc : Continuous (fun p : ℝ × ℝ => survFun κ A (t₀ : ℝ) (clamp p).1 (clamp p).2) :=
      hcont.comp_continuous ((continuous_const.min continuous_fst).prodMk
        (continuous_const.max continuous_snd)) fun p => ⟨min_le_left (t₀ : ℝ) p.1, le_max_left (0 : ℝ) p.2⟩
    have heq : fn n = (fun p => survFun κ A (t₀ : ℝ) (clamp p).1 (clamp p).2) ∘
        fun ω => ((dyadGrid t₀ n (dyadHitIdx t₀ n (R ω)) : ℝ),
          (R ω (dyadGrid t₀ n (dyadHitIdx t₀ n (R ω)))) ^ 2) := by
      ext ω
      have hle : (dyadGrid t₀ n (dyadHitIdx t₀ n (R ω)) : ℝ) ≤ t₀ :=
        dyadGrid_le t₀ n (dyadHitIdx_le t₀ n (R ω))
      simp [fn, clamp, min_eq_right hle, max_eq_right (sq_nonneg _)]
    rw [heq]; exact (hc.measurable.comp (hm_r.prodMk hm_z)).aestronglyMeasurable
  have hfn_t : ∀ ω, Tendsto (fun n => fn n ω) atTop (𝓝 (f0 ω)) := by
    intro ω
    have hrt := dyadGrid_dyadHitIdx_tendsto_raw hR.1.1 t₀ ω
    have hrt_nn : Tendsto (fun n => dyadGrid t₀ n (dyadHitIdx t₀ n (R ω))) atTop
        (𝓝 (stopDur R 0 t₀ ω)) := by
      rw [← @Real.toNNReal_coe (stopDur R 0 t₀ ω)]
      exact (continuous_real_toNNReal.continuousAt.tendsto.comp hrt).congr
        fun _ => Real.toNNReal_coe
    have hzt : Tendsto (fun n => (R ω (dyadGrid t₀ n (dyadHitIdx t₀ n (R ω)))) ^ 2) atTop
        (𝓝 ((R ω (stopDur R 0 t₀ ω)) ^ 2)) :=
      (((hR.1.1.1 ω).continuousAt.tendsto.comp hrt_nn).pow 2)
    have htd : ∀ (F : ℝ × ℝ → ℝ), ContinuousOn F (Iic (t₀ : ℝ) ×ˢ Ici 0) →
        ∀ {s₀ z₀ : ℝ}, s₀ ≤ (t₀ : ℝ) → 0 ≤ z₀ →
        ∀ {fs fz : ℕ → ℝ}, Tendsto fs atTop (𝓝 s₀) → Tendsto fz atTop (𝓝 z₀) →
        (∀ n, fs n ≤ (t₀ : ℝ) ∧ 0 ≤ fz n) →
        Tendsto (fun n => F (fs n, fz n)) atTop (𝓝 (F (s₀, z₀))) :=
      fun _ hF {_ _} hs₀ hz₀ {_ _} hfs hfz hmem =>
        (hF.continuousWithinAt (show (_, _) ∈ Iic (t₀ : ℝ) ×ˢ Ici 0 from ⟨hs₀, hz₀⟩)).tendsto.comp
          (tendsto_inf.mpr ⟨hfs.prodMk_nhds hfz,
            tendsto_principal.mpr (Eventually.of_forall fun n => hmem n)⟩)
    exact htd (fun p => survFun κ A (t₀ : ℝ) p.1 p.2) (survFun_continuousOn hκ0 hA_pos)
      (stopDur_le R 0 t₀ ω) (sq_nonneg (R ω (stopDur R 0 t₀ ω))) hrt hzt
      fun n => ⟨dyadGrid_le t₀ n (dyadHitIdx_le t₀ n (R ω)), sq_nonneg _⟩
  have hconv := tendsto_integral_of_dominated_convergence (fun _ => Mbound) hfn_m
    (integrable_const _).integrableOn
    (fun n => ae_of_all _ fun ω => by
      have hle : (dyadGrid t₀ n (dyadHitIdx t₀ n (R ω)) : ℝ) ≤ t₀ :=
        dyadGrid_le t₀ n (dyadHitIdx_le t₀ n (R ω))
      have hb := survFun_bounds hκ0 hA_pos hle
        (sq_nonneg (R ω (dyadGrid t₀ n (dyadHitIdx t₀ n (R ω)))))
      have h0g : (0 : ℝ) ≤ dyadGrid t₀ n (dyadHitIdx t₀ n (R ω)) := NNReal.coe_nonneg _
      change ‖survFun κ A (t₀ : ℝ) _ _‖ ≤ Mbound
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact hb.2.trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (by linarith) (by linarith) hκ0.le) hκ0.le))
    (ae_of_all _ hfn_t)
  have hf0_le : ∫ ω in B, f0 ω ∂P ≤ ∫ ω in B, survFun κ A (t₀ : ℝ) 0 ((R ω 0) ^ 2) ∂P :=
    le_of_tendsto hconv (Eventually.of_forall hW_step)
  -- Lower bound LHS on B ∩ {hitZeroTime R 0 ω ≤ t₀}, upper bound RHS using R ω 0 ≥ ε / 2
  have hhit_meas : MeasurableSet {ω | hitZeroTime R 0 ω ≤ (t₀ : ℝ≥0∞)} := by
    have : {ω | hitZeroTime R 0 ω ≤ (t₀ : ℝ≥0∞)} =
        ({ω | ((0 + t₀ : ℝ≥0) : ℝ≥0∞) < hitZeroTime R 0 ω})ᶜ := by
      ext ω; simp [zero_add]
    rw [this]
    have heq : {ω | ((0 + t₀ : ℝ≥0) : ℝ≥0∞) < hitZeroTime R 0 ω} =
        {ω | ∀ u ∈ Icc 0 t₀, 0 < R ω u} := by
      ext ω; simpa [zero_add] using lt_hitZeroTime_iff hR.1.1 0 ω t₀
    rw [heq]
    exact (pastSigma_le hR.1.1 t₀ _ (measurableSet_pos_Icc_past hR.1.1 zero_le le_rfl)).compl
  have hf0_int : IntegrableOn f0 B P :=
    Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop hfn_m (ae_of_all _ hfn_t))
      Mbound (ae_of_all _ fun ω => by
        have hle : (stopDur R 0 t₀ ω : ℝ) ≤ t₀ := stopDur_le R 0 t₀ ω
        have hb := survFun_bounds hκ0 hA_pos hle (sq_nonneg (R ω (stopDur R 0 t₀ ω)))
        change ‖survFun κ A (t₀ : ℝ) (stopDur R 0 t₀ ω : ℝ) ((R ω (stopDur R 0 t₀ ω)) ^ 2)‖ ≤ Mbound
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
        exact hb.2.trans (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow (by linarith) (by linarith [NNReal.coe_nonneg (stopDur R 0 t₀ ω)])
            hκ0.le) hκ0.le))
  have hAκ : 0 < A ^ κ := Real.rpow_pos_of_pos hA_pos κ
  have hlhs : A ^ κ / κ * (P (B ∩ {ω | hitZeroTime R 0 ω ≤ (t₀ : ℝ≥0∞)})).toReal ≤
      ∫ ω in B, f0 ω ∂P := by
    calc A ^ κ / κ * (P (B ∩ {ω | hitZeroTime R 0 ω ≤ (t₀ : ℝ≥0∞)})).toReal
        = ∫ _ in B ∩ {ω | hitZeroTime R 0 ω ≤ (t₀ : ℝ≥0∞)}, (A ^ κ / κ) ∂P := by
          rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in B ∩ {ω | hitZeroTime R 0 ω ≤ (t₀ : ℝ≥0∞)}, f0 ω ∂P := by
          refine setIntegral_mono_on (integrable_const _).integrableOn (hf0_int.mono_set inter_subset_left)
            (hBamb.inter hhit_meas) fun ω hω => ?_
          have hz0 := (stopDur_zero_val hR.1.1 0 t₀ ω (by simpa using hω.2)).1
          rw [zero_add] at hz0
          have hle : (stopDur R 0 t₀ ω : ℝ) ≤ t₀ := stopDur_le R 0 t₀ ω
          simp only [f0, hz0, sq, mul_zero, survFun, neg_mul]
          have hc : 0 < survCut A (t₀ : ℝ) (stopDur R 0 t₀ ω : ℝ) :=
            one_div_pos.mpr (by linarith)
          simp only [neg_zero, Real.exp_zero, mul_one]; rw [(integrableOn_rpow_neg_Ici hκ0 hc).2]
          refine div_le_div_of_nonneg_right ?_ hκ0.le
          simp only [survCut, one_div]
          rw [Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith), neg_neg]
          exact Real.rpow_le_rpow hA_pos.le (by linarith) hκ0.le
      _ ≤ ∫ ω in B, f0 ω ∂P :=
          setIntegral_mono_set hf0_int
            (ae_of_all _ fun ω =>
              (survFun_bounds hκ0 hA_pos (show (stopDur R 0 t₀ ω : ℝ) ≤ t₀ from stopDur_le R 0 t₀ ω)
                (sq_nonneg (R ω (stopDur R 0 t₀ ω)))).1)
            (inter_subset_left.eventuallyLE)
  have hrhs : ∫ ω in B, survFun κ A (t₀ : ℝ) 0 ((R ω 0) ^ 2) ∂P ≤
      survFun κ A (t₀ : ℝ) 0 z₀ * (P B).toReal := by
    have h0_int : IntegrableOn (fun ω => survFun κ A (t₀ : ℝ) 0 ((R ω 0) ^ 2)) B P := by
      have hc : Continuous (fun z : ℝ => survFun κ A (t₀ : ℝ) 0 (max 0 z)) :=
        (survFun_continuousOn hκ0 hA_pos).comp_continuous
          (continuous_const.prodMk (continuous_const.max continuous_id))
          fun z => ⟨NNReal.coe_nonneg t₀, le_max_left 0 z⟩
      have hm : Measurable (fun ω => survFun κ A (t₀ : ℝ) 0 ((R ω 0) ^ 2)) := by
        convert hc.measurable.comp ((hR.1.1.2.2 0).pow_const 2) using 1
        ext ω; simp [max_eq_right (sq_nonneg _)]
      exact (Integrable.of_bound hm.aestronglyMeasurable Mbound (ae_of_all _ fun ω => by
        have hb := survFun_bounds hκ0 hA_pos (show (0 : ℝ) ≤ t₀ from NNReal.coe_nonneg t₀) (sq_nonneg (R ω 0))
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; simpa [Mbound] using hb.2)).integrableOn
    calc ∫ ω in B, survFun κ A (t₀ : ℝ) 0 ((R ω 0) ^ 2) ∂P
        ≤ ∫ _ in B, survFun κ A (t₀ : ℝ) 0 z₀ ∂P := by
          refine setIntegral_mono_on h0_int (integrable_const _).integrableOn hBamb fun ω hω => ?_
          have hge : z₀ ≤ (R ω 0) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (hBge ω hω) 2
          have hc0 : 0 < survCut A (t₀ : ℝ) 0 :=
            one_div_pos.mpr (by linarith [NNReal.coe_nonneg t₀])
          exact setIntegral_mono_on (survFun_integrable hκ0 hc0 (sq_nonneg _))
            (survFun_integrable hκ0 hc0 hz₀.le) measurableSet_Ici fun ρ hρ =>
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith [lt_of_lt_of_le hc0 hρ]))
              (Real.rpow_nonneg (lt_of_lt_of_le hc0 hρ).le _)
      _ = survFun κ A (t₀ : ℝ) 0 z₀ * (P B).toReal := by
          rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
  have hcomb := (hlhs.trans hf0_le).trans hrhs
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg hκ0.le hAκ.le)
  have hcancel : κ / A ^ κ * (A ^ κ / κ * (P (B ∩ {ω | hitZeroTime R 0 ω ≤ (t₀ : ℝ≥0∞)})).toReal) =
      (P (B ∩ {ω | hitZeroTime R 0 ω ≤ (t₀ : ℝ≥0∞)})).toReal := by
    have h1 : κ ≠ 0 := hκ0.ne'; have h2 : A ^ κ ≠ 0 := hAκ.ne'; field_simp
  rw [hcancel, ← mul_assoc] at hmul
  exact hmul.trans (mul_le_mul_of_nonneg_right hratio ENNReal.toReal_nonneg)

lemma stopped_survival_transfer {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0 → ℝ} (hX : IsContinuousNonnegProcess X)
    {δ : ℝ} {T t₀ : ℝ≥0} (hstop : HasStoppedBesselLaw δ P X T)
    {ε q : ℝ}
    (hq : ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (R : Ω' → ℝ≥0 → ℝ), IsBesselProcess δ P' R →
      ∀ B : Set Ω', MeasurableSet[pastSigma R 0] B → (∀ ω' ∈ B, ε / 2 ≤ R ω' 0) →
        (P' (B ∩ {ω' | hitZeroTime R 0 ω' ≤ (t₀ : ℝ≥0∞)})).toReal ≤
          (1 - q) * (P' B).toReal)
    {A : Set ℝ} (hA : MeasurableSet A) (hAge : ∀ x ∈ A, ε / 2 ≤ x) :
    (P ({ω | X ω T ∈ A} ∩ {ω | hitZeroTime X T ω ≤ ((T + t₀ : ℝ≥0) : ℝ≥0∞)})).toReal ≤
      (1 - q) * (P {ω | X ω T ∈ A}).toReal := by
  rcases hstop with ⟨Ω', mΩ', P', R, hP', hR, hmap0, hmapS⟩
  let _ : MeasurableSpace Ω' := mΩ'
  let Spath : Set (ℝ≥0 → ℝ) := {f | f 0 ∈ A} ∩ ({f | ratPosIcc 0 t₀ f})ᶜ
  have hSpath : MeasurableSet Spath :=
    (hA.preimage (measurable_pi_apply 0)).inter (measurableSet_ratPosIcc_pi zero_le).compl
  have hpreX : stoppedFrom X T ⁻¹' Spath =
      {ω | X ω T ∈ A} ∩ {ω | hitZeroTime X T ω ≤ ((T + t₀ : ℝ≥0) : ℝ≥0∞)} := by
    ext ω
    change stoppedFrom X T ω 0 ∈ A ∧ ¬ ratPosIcc 0 t₀ (stoppedFrom X T ω) ↔
      X ω T ∈ A ∧ hitZeroTime X T ω ≤ ((T + t₀ : ℝ≥0) : ℝ≥0∞)
    rw [stoppedFrom_zero hX, ← stoppedFrom_hitZero_iff hX, not_lt]
  have hpreR : stoppedFrom R 0 ⁻¹' Spath =
      {ω' | R ω' 0 ∈ A} ∩ {ω' | hitZeroTime R 0 ω' ≤ (t₀ : ℝ≥0∞)} := by
    ext ω'
    change stoppedFrom R 0 ω' 0 ∈ A ∧ ¬ ratPosIcc 0 t₀ (stoppedFrom R 0 ω') ↔
      R ω' 0 ∈ A ∧ hitZeroTime R 0 ω' ≤ (t₀ : ℝ≥0∞)
    rw [stoppedFrom_zero hR.1.1, ← stoppedFrom_hitZero_iff hR.1.1, zero_add, not_lt]
  have heq1 : P ({ω | X ω T ∈ A} ∩ {ω | hitZeroTime X T ω ≤ ((T + t₀ : ℝ≥0) : ℝ≥0∞)}) =
      P' ({ω' | R ω' 0 ∈ A} ∩ {ω' | hitZeroTime R 0 ω' ≤ (t₀ : ℝ≥0∞)}) := by
    rw [← hpreX, ← Measure.map_apply (measurable_stoppedFrom hX T) hSpath, ← hmapS,
        Measure.map_apply (measurable_stoppedFrom hR.1.1 0) hSpath, hpreR]
  have heq2 : P {ω | X ω T ∈ A} = P' {ω' | R ω' 0 ∈ A} := by
    change P ((fun ω => X ω T) ⁻¹' A) = P' ((fun ω' => R ω' 0) ⁻¹' A)
    rw [← Measure.map_apply (hX.2.2 T) hA, ← hmap0, Measure.map_apply (hR.1.1.2.2 0) hA]
  rw [heq1, heq2]
  exact hq Ω' P' R hR {ω' | R ω' 0 ∈ A}
    (comap_le_pastSigma R le_rfl _ ⟨A, hA, rfl⟩) (fun ω' hω' => hAge _ hω')

/-! ### Section 3. Smooth space-time harmonic cutoff and stopped Dynkin formula -/

def poly7 (t : ℝ) : ℝ := t ^ 4 * (35 - 84 * t + 70 * t ^ 2 - 20 * t ^ 3)

noncomputable def cut7 (r : ℝ) : ℝ :=
  if r ≤ 1 then 0 else if r < 2 then poly7 (r - 1) else 1

noncomputable def dcut7 (r : ℝ) : ℝ :=
  if r ≤ 1 then 0 else if r < 2 then 140 * (r - 1) ^ 3 * (2 - r) ^ 3 else 0

noncomputable def d2cut7 (r : ℝ) : ℝ :=
  if r ≤ 1 then 0
  else if r < 2 then 420 * (r - 1) ^ 2 * (2 - r) ^ 2 * (3 - 2 * r) else 0

noncomputable def d3cut7 (r : ℝ) : ℝ :=
  if r ≤ 1 then 0
  else if r < 2 then 840 * (r - 1) * (2 - r) * (5 * r ^ 2 - 15 * r + 11) else 0

lemma hasDerivAt_cut7 (r : ℝ) : HasDerivAt cut7 (dcut7 r) r := by
  have hp : ∀ x : ℝ, HasDerivAt (fun s => poly7 (s - 1))
      (140 * (x - 1) ^ 3 * (2 - x) ^ 3) x := by
    intro x
    unfold poly7
    have h1 := hasDerivAt_id' x |>.sub_const 1
    exact ((h1.pow 4).mul ((((hasDerivAt_const x (35 : ℝ)).sub (h1.const_mul 84)).add
      ((h1.pow 2).const_mul 70)).sub ((h1.pow 3).const_mul 20))).congr_deriv
      (by simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply]; push_cast; ring)
  rcases lt_trichotomy r 1 with hlt | rfl | hgt
  · have : dcut7 r = 0 := by simp [dcut7, hlt.le]
    rw [this]
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with s hs; simp [cut7, hs.le]
  · have : dcut7 1 = 0 := by simp [dcut7]
    rw [this, hasDerivAt_iff_tendsto_slope_zero]
    refine Metric.tendsto_nhds.mpr fun η hη => ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ)
      (lt_min zero_lt_one (div_pos hη (by norm_num : (0 : ℝ) < 200))))] with t ht
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have ht1 : |t| < 1 := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : |t| < η / 200 := lt_of_lt_of_le ht (min_le_right _ _)
    simp only [cut7, le_rfl, ↓reduceIte, sub_zero, smul_eq_mul, Real.dist_eq]
    by_cases hle : 1 + t ≤ 1
    · simp [hle, hη]
    · push Not at hle
      have hlt2 : 1 + t < 2 := by linarith [(abs_lt.mp ht1).2]
      have ht0 : 0 < t := by linarith
      simp only [not_le_of_gt hle, hlt2, ↓reduceIte, add_sub_cancel_left, poly7]
      have hsub : t⁻¹ * (t ^ 4 * (35 - 84 * t + 70 * t ^ 2 - 20 * t ^ 3)) =
          t ^ 3 * (35 - 84 * t + 70 * t ^ 2 - 20 * t ^ 3) := by field_simp
      rw [hsub, abs_mul, abs_pow, abs_of_pos ht0]
      have h1 : t < 1 := by linarith
      have hbd : |35 - 84 * t + 70 * t ^ 2 - 20 * t ^ 3| ≤ 200 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
      have ht3 : t ^ 3 ≤ t := by nlinarith [sq_nonneg t]
      have ht3_nn : 0 ≤ t ^ 3 := by positivity
      have hprod : t ^ 3 * |35 - 84 * t + 70 * t ^ 2 - 20 * t ^ 3| ≤ t * 200 :=
        mul_le_mul ht3 hbd (abs_nonneg _) (by linarith)
      have hlt_t : t < η / 200 := (le_abs_self t).trans_lt ht2
      linarith
  · rcases lt_trichotomy r 2 with hlt2 | rfl | hgt2
    · have : dcut7 r = 140 * (r - 1) ^ 3 * (2 - r) ^ 3 := by
        simp [dcut7, not_le_of_gt hgt, hlt2]
      rw [this]
      refine (hp r).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hgt, gt_mem_nhds hlt2] with s hs1 hs2
      simp [cut7, not_le_of_gt hs1, hs2]
    · have : dcut7 2 = 0 := by simp [dcut7]
      rw [this, hasDerivAt_iff_tendsto_slope_zero]
      have hp2 : poly7 1 = 1 := by unfold poly7; norm_num
      have hpd2 : HasDerivAt (fun s => poly7 (s - 1)) 0 2 := by simpa using hp 2
      rw [hasDerivAt_iff_tendsto_slope_zero] at hpd2
      refine Metric.tendsto_nhds.mpr fun η hη => ?_
      filter_upwards [Metric.tendsto_nhds.mp hpd2 η hη, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)]
        with t hpt ht1
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht1
      by_cases hlt : 2 + t < 2
      · have hgt1 : ¬ (2 + t ≤ 1) := by linarith [(abs_lt.mp ht1).1]
        have hp2' : poly7 (2 - 1) = 1 := by norm_num [poly7]
        have hc2 : cut7 2 = 1 := by norm_num [cut7]
        rw [hc2]; simpa only [cut7, hgt1, hlt, ↓reduceIte, hp2'] using hpt
      · have hgt1 : ¬ (2 + t ≤ 1) := by linarith
        simp [cut7, hgt1, hlt, hη]
    · have : dcut7 r = 0 := by simp [dcut7, not_le_of_gt (by linarith : 1 < r), not_lt_of_ge hgt2.le]
      rw [this]
      refine (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hgt2] with s hs
      simp [cut7, not_le_of_gt (by linarith : 1 < s), not_lt_of_ge hs.le]

lemma hasDerivAt_dcut7 (r : ℝ) : HasDerivAt dcut7 (d2cut7 r) r := by
  let q1 : ℝ → ℝ := fun s => 140 * (s - 1) ^ 3 * (2 - s) ^ 3
  let q2 : ℝ → ℝ := fun s => 420 * (s - 1) ^ 2 * (2 - s) ^ 2 * (3 - 2 * s)
  have hp : ∀ x : ℝ, HasDerivAt q1 (q2 x) x := fun x => by
    have a := (hasDerivAt_id' x).sub_const 1
    have b := (hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id' x)
    exact (((a.pow 3).const_mul 140).mul (b.pow 3)).congr_deriv (by simp only [q2, Pi.sub_apply, Pi.pow_apply]; push_cast; ring)
  rcases lt_trichotomy r 1 with hlt | rfl | hgt
  · simp only [d2cut7, hlt.le, ↓reduceIte]
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with s hs; simp [dcut7, hs.le]
  · simp only [d2cut7, le_rfl, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h1 : HasDerivAt q1 0 1 := by simpa [q2] using hp 1
    rw [hasDerivAt_iff_tendsto_slope_zero] at h1
    refine Metric.tendsto_nhds.mpr fun η hη => ?_
    filter_upwards [Metric.tendsto_nhds.mp h1 η hη, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with t ht ht1
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht1
    by_cases hle : 1 + t ≤ 1
    · simp [dcut7, hle, hη]
    · have hlt2 : 1 + t < 2 := by linarith [(abs_lt.mp ht1).2]
      simpa [dcut7, hle, hlt2, q1] using ht
  · rcases lt_trichotomy r 2 with hlt2 | rfl | hgt2
    · simp only [d2cut7, not_le_of_gt hgt, hlt2, ↓reduceIte]
      refine (hp r).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hgt, gt_mem_nhds hlt2] with s hs1 hs2
      simp [dcut7, not_le_of_gt hs1, hs2, q1]
    · simp only [d2cut7, show ¬((2 : ℝ) ≤ 1) by norm_num, lt_irrefl, ↓reduceIte]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h2 : HasDerivAt q1 0 2 := by simpa [q2] using hp 2
      rw [hasDerivAt_iff_tendsto_slope_zero] at h2
      refine Metric.tendsto_nhds.mpr fun η hη => ?_
      filter_upwards [Metric.tendsto_nhds.mp h2 η hη, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with t ht ht1
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht1
      by_cases hlt : 2 + t < 2
      · have hgt1 : ¬(2 + t ≤ 1) := by linarith [(abs_lt.mp ht1).1]
        simpa [dcut7, hgt1, hlt, q1] using ht
      · have hgt1 : ¬(2 + t ≤ 1) := by linarith
        simp [dcut7, hgt1, hlt, hη]
    · simp only [d2cut7, not_le_of_gt (by linarith : 1 < r), not_lt_of_ge hgt2.le, ↓reduceIte]
      refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hgt2] with s hs
      simp [dcut7, not_le_of_gt (by linarith : 1 < s), not_lt_of_ge hs.le]

lemma hasDerivAt_d2cut7 (r : ℝ) : HasDerivAt d2cut7 (d3cut7 r) r := by
  let q2 : ℝ → ℝ := fun s => 420 * (s - 1) ^ 2 * (2 - s) ^ 2 * (3 - 2 * s)
  let q3 : ℝ → ℝ := fun s => 840 * (s - 1) * (2 - s) * (5 * s ^ 2 - 15 * s + 11)
  have hp : ∀ x : ℝ, HasDerivAt q2 (q3 x) x := fun x => by
    have a := (hasDerivAt_id' x).sub_const 1
    have b := (hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id' x)
    have c := (hasDerivAt_const x (3 : ℝ)).sub ((hasDerivAt_id' x).const_mul 2)
    exact ((((a.pow 2).const_mul 420).mul (b.pow 2)).mul c).congr_deriv
      (by simp only [q3, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]; push_cast; ring)
  rcases lt_trichotomy r 1 with hlt | rfl | hgt
  · simp only [d3cut7, hlt.le, ↓reduceIte]
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with s hs; simp [d2cut7, hs.le]
  · simp only [d3cut7, le_rfl, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h1 : HasDerivAt q2 0 1 := by simpa [q3] using hp 1
    rw [hasDerivAt_iff_tendsto_slope_zero] at h1
    refine Metric.tendsto_nhds.mpr fun η hη => ?_
    filter_upwards [Metric.tendsto_nhds.mp h1 η hη, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with t ht ht1
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht1
    by_cases hle : 1 + t ≤ 1
    · simp [d2cut7, hle, hη]
    · have hlt2 : 1 + t < 2 := by linarith [(abs_lt.mp ht1).2]
      simpa [d2cut7, hle, hlt2, q2] using ht
  · rcases lt_trichotomy r 2 with hlt2 | rfl | hgt2
    · simp only [d3cut7, not_le_of_gt hgt, hlt2, ↓reduceIte]
      refine (hp r).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hgt, gt_mem_nhds hlt2] with s hs1 hs2
      simp [d2cut7, not_le_of_gt hs1, hs2, q2]
    · simp only [d3cut7, show ¬((2 : ℝ) ≤ 1) by norm_num, lt_irrefl, ↓reduceIte]
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have h2 : HasDerivAt q2 0 2 := by simpa [q3] using hp 2
      rw [hasDerivAt_iff_tendsto_slope_zero] at h2
      refine Metric.tendsto_nhds.mpr fun η hη => ?_
      filter_upwards [Metric.tendsto_nhds.mp h2 η hη, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with t ht ht1
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht1
      by_cases hlt : 2 + t < 2
      · have hgt1 : ¬(2 + t ≤ 1) := by linarith [(abs_lt.mp ht1).1]
        simpa [d2cut7, hgt1, hlt, q2] using ht
      · have hgt1 : ¬(2 + t ≤ 1) := by linarith
        simp [d2cut7, hgt1, hlt, hη]
    · simp only [d3cut7, not_le_of_gt (by linarith : 1 < r), not_lt_of_ge hgt2.le, ↓reduceIte]
      refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hgt2] with s hs
      simp [d2cut7, not_le_of_gt (by linarith : 1 < s), not_lt_of_ge hs.le]

lemma cut7_bounds (r : ℝ) :
    (0 ≤ cut7 r ∧ cut7 r ≤ 1) ∧ |dcut7 r| ≤ 140 ∧ |d2cut7 r| ≤ 420 ∧ |d3cut7 r| ≤ 10000 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmono : Monotone cut7 := monotone_of_deriv_nonneg
      (fun x => (hasDerivAt_cut7 x).differentiableAt) fun x => by
        rw [(hasDerivAt_cut7 x).deriv]; unfold dcut7
        split_ifs with h1 h2
        · exact le_rfl
        · have : 0 < x - 1 := by linarith
          have : 0 < 2 - x := by linarith
          positivity
        · exact le_rfl
    by_cases h1 : r ≤ 1
    · simp [cut7, h1]
    · by_cases h2 : 2 ≤ r
      · simp [cut7, show ¬(r ≤ 1) by linarith, not_lt_of_ge h2]
      · exact ⟨(show (0 : ℝ) = cut7 1 by simp [cut7]) ▸ hmono (by linarith),
               (hmono (show r ≤ 2 by linarith)).trans_eq (by norm_num [cut7])⟩
  · unfold dcut7; split_ifs with h1 h2
    · simp
    · have ha : 0 < r - 1 := by linarith
      have hb : 0 < 2 - r := by linarith
      have hab : (r - 1) * (2 - r) ≤ 1 := by nlinarith
      rw [abs_of_pos (by positivity)]
      calc 140 * (r - 1) ^ 3 * (2 - r) ^ 3 = 140 * ((r - 1) * (2 - r)) ^ 3 := by ring
        _ ≤ 140 * 1 ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hab 3)
            (by norm_num)
        _ = 140 := by norm_num
    · simp
  · unfold d2cut7; split_ifs with h1 h2
    · simp
    · have ha : 0 < r - 1 := by linarith
      have hb : 0 < 2 - r := by linarith
      have hab : ((r - 1) * (2 - r)) ^ 2 ≤ 1 := by
        have : (r - 1) * (2 - r) ≤ 1 := by nlinarith
        nlinarith [mul_pos ha hb]
      have hc : |3 - 2 * r| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |420 * (r - 1) ^ 2 * (2 - r) ^ 2 * (3 - 2 * r)|
          = 420 * ((r - 1) * (2 - r)) ^ 2 * |3 - 2 * r| := by
            rw [abs_mul, abs_of_pos (by positivity)]; ring
        _ ≤ 420 * 1 * 1 := by nlinarith [abs_nonneg (3 - 2 * r)]
        _ = 420 := by norm_num
    · simp
  · unfold d3cut7; split_ifs with h1 h2
    · simp
    · have ha : 0 < r - 1 := by linarith
      have hb : 0 < 2 - r := by linarith
      have hab : (r - 1) * (2 - r) ≤ 1 := by nlinarith
      have hc : |5 * r ^ 2 - 15 * r + 11| ≤ 10 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      calc |840 * (r - 1) * (2 - r) * (5 * r ^ 2 - 15 * r + 11)|
          = 840 * ((r - 1) * (2 - r)) * |5 * r ^ 2 - 15 * r + 11| := by
            rw [abs_mul, abs_of_pos (by positivity)]; ring
        _ ≤ 840 * 1 * 10 := by nlinarith [abs_nonneg (5 * r ^ 2 - 15 * r + 11)]
        _ ≤ 10000 := by norm_num
    · simp

noncomputable def wCut (ε z : ℝ) : ℝ := cut7 (z / ε ^ 2) * z
noncomputable def dwCut (ε z : ℝ) : ℝ := dcut7 (z / ε ^ 2) * (z / ε ^ 2) + cut7 (z / ε ^ 2)
noncomputable def d2wCut (ε z : ℝ) : ℝ :=
  (d2cut7 (z / ε ^ 2) * (z / ε ^ 2) + 2 * dcut7 (z / ε ^ 2)) / ε ^ 2
noncomputable def d3wCut (ε z : ℝ) : ℝ :=
  (d3cut7 (z / ε ^ 2) * (z / ε ^ 2) + 3 * d2cut7 (z / ε ^ 2)) / ε ^ 4

lemma wCut_derivs {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    HasDerivAt (wCut ε) (dwCut ε z) z ∧
    HasDerivAt (dwCut ε) (d2wCut ε z) z ∧
    HasDerivAt (d2wCut ε) (d3wCut ε z) z := by
  have hε2 : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
  have hlin : HasDerivAt (fun x : ℝ => x / ε ^ 2) (1 / ε ^ 2) z := by
    simpa using (hasDerivAt_id' z).div_const (ε ^ 2)
  refine ⟨?_, ?_, ?_⟩
  · exact (((hasDerivAt_cut7 _).comp z hlin).mul (hasDerivAt_id' z)).congr_deriv
      (by simp only [Function.comp_def]; unfold dwCut; field_simp [hε2])
  · exact ((((hasDerivAt_dcut7 _).comp z hlin).mul hlin).add
      ((hasDerivAt_cut7 _).comp z hlin)).congr_deriv
      (by simp only [Function.comp_def]; unfold d2wCut; field_simp [hε2]; ring)
  · exact (((((hasDerivAt_d2cut7 _).comp z hlin).mul hlin).add
      (((hasDerivAt_dcut7 _).comp z hlin).const_mul 2)).div_const (ε ^ 2)).congr_deriv
      (by simp only [Function.comp_def]; unfold d3wCut; field_simp [hε2]; ring)

noncomputable def harmA (lam t₀ s : ℝ) : ℝ := 1 + 2 * lam * (t₀ - s)
noncomputable def harmB (lam t₀ s : ℝ) : ℝ := lam / harmA lam t₀ s

noncomputable def uEps (δ lam t₀ ε s z : ℝ) : ℝ :=
  (harmA lam t₀ s) ^ (-δ / 2) * Real.exp (-harmB lam t₀ s * wCut ε z)

noncomputable def duEps_s (δ lam t₀ ε s z : ℝ) : ℝ :=
  (δ * harmB lam t₀ s - 2 * (harmB lam t₀ s) ^ 2 * wCut ε z) * uEps δ lam t₀ ε s z

noncomputable def duEps_z (δ lam t₀ ε s z : ℝ) : ℝ :=
  (-harmB lam t₀ s * dwCut ε z) * uEps δ lam t₀ ε s z

noncomputable def d2uEps_z (δ lam t₀ ε s z : ℝ) : ℝ :=
  (-harmB lam t₀ s * d2wCut ε z + (harmB lam t₀ s * dwCut ε z) ^ 2) * uEps δ lam t₀ ε s z

noncomputable def d3uEps_z (δ lam t₀ ε s z : ℝ) : ℝ :=
  (-harmB lam t₀ s * d3wCut ε z +
    3 * (harmB lam t₀ s) ^ 2 * dwCut ε z * d2wCut ε z -
    (harmB lam t₀ s * dwCut ε z) ^ 3) * uEps δ lam t₀ ε s z

noncomputable def genUEps (δ lam t₀ ε s z : ℝ) : ℝ :=
  duEps_s δ lam t₀ ε s z + δ * duEps_z δ lam t₀ ε s z + 2 * z * d2uEps_z δ lam t₀ ε s z

lemma harmA_ge_one {lam t₀ s : ℝ} (hlam : 0 < lam) (hs : s ≤ t₀) : 1 ≤ harmA lam t₀ s := by
  unfold harmA; nlinarith

lemma harmB_bounds {lam t₀ s : ℝ} (hlam : 0 < lam) (hs : s ≤ t₀) :
    0 < harmB lam t₀ s ∧ harmB lam t₀ s ≤ lam := by
  have hA := harmA_ge_one hlam hs
  exact ⟨div_pos hlam (by linarith), div_le_self hlam.le hA⟩

lemma uEps_bounds {δ lam t₀ ε s z : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (hs : s ≤ t₀)
    (hz : 0 ≤ z) : 0 ≤ uEps δ lam t₀ ε s z ∧ uEps δ lam t₀ ε s z ≤ 1 := by
  have hA := harmA_ge_one hlam hs
  have hB := harmB_bounds hlam hs
  have hw : 0 ≤ wCut ε z := mul_nonneg (cut7_bounds _).1.1 hz
  exact ⟨mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_nonneg _),
    mul_le_one₀ (Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith)) (Real.exp_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith))⟩

lemma uEps_deriv_s {δ lam t₀ ε s z : ℝ} (hA : 0 < harmA lam t₀ s) :
    HasDerivAt (fun r => uEps δ lam t₀ ε r z) (duEps_s δ lam t₀ ε s z) s := by
  have hdA : HasDerivAt (harmA lam t₀) (-2 * lam) s :=
    (((hasDerivAt_const s t₀).sub (hasDerivAt_id' s) |>.const_mul (2 * lam)).const_add 1).congr_deriv
      (by ring)
  have hdB : HasDerivAt (harmB lam t₀) (2 * (harmB lam t₀ s) ^ 2) s :=
    ((hasDerivAt_const s lam).div hdA hA.ne').congr_deriv (by unfold harmB; field_simp [hA.ne']; ring)
  have hdp : HasDerivAt (fun r => (harmA lam t₀ r) ^ (-δ / 2))
      (δ * harmB lam t₀ s * (harmA lam t₀ s) ^ (-δ / 2)) s :=
    (hdA.rpow_const (Or.inl hA.ne')).congr_deriv (by
      unfold harmB; rw [Real.rpow_sub_one hA.ne']; field_simp [hA.ne'])
  have hde : HasDerivAt (fun r => Real.exp (-harmB lam t₀ r * wCut ε z))
      (Real.exp (-harmB lam t₀ s * wCut ε z) * (-2 * (harmB lam t₀ s) ^ 2 * wCut ε z)) s :=
    by
      have hlin : HasDerivAt (fun r => -harmB lam t₀ r * wCut ε z)
          (-(2 * (harmB lam t₀ s) ^ 2) * wCut ε z) s := (hdB.neg).mul_const (wCut ε z)
      exact ((Real.hasDerivAt_exp (-harmB lam t₀ s * wCut ε z)).comp s hlin).congr_deriv
        (show Real.exp (-harmB lam t₀ s * wCut ε z) * (-(2 * harmB lam t₀ s ^ 2) * wCut ε z) =
          Real.exp (-harmB lam t₀ s * wCut ε z) * (-2 * harmB lam t₀ s ^ 2 * wCut ε z) by ring)
  exact (hdp.mul hde).congr_deriv (by unfold duEps_s uEps; ring)

lemma uEps_derivs_z {δ lam t₀ ε s z : ℝ} (hε : 0 < ε) :
    HasDerivAt (uEps δ lam t₀ ε s) (duEps_z δ lam t₀ ε s z) z ∧
    HasDerivAt (duEps_z δ lam t₀ ε s) (d2uEps_z δ lam t₀ ε s z) z ∧
    HasDerivAt (d2uEps_z δ lam t₀ ε s) (d3uEps_z δ lam t₀ ε s z) z := by
  obtain ⟨hw1, hw2, hw3⟩ := wCut_derivs hε z
  have hu : HasDerivAt (uEps δ lam t₀ ε s) (duEps_z δ lam t₀ ε s z) z :=
    (((Real.hasDerivAt_exp _).comp z (hw1.const_mul (-harmB lam t₀ s))).const_mul
      ((harmA lam t₀ s) ^ (-δ / 2))).congr_deriv (by unfold duEps_z uEps; ring)
  have hu2 : HasDerivAt (duEps_z δ lam t₀ ε s) (d2uEps_z δ lam t₀ ε s z) z :=
    ((hw2.const_mul (-harmB lam t₀ s)).mul hu).congr_deriv (by unfold d2uEps_z duEps_z; ring)
  have hu3 : HasDerivAt (d2uEps_z δ lam t₀ ε s) (d3uEps_z δ lam t₀ ε s z) z := by
    have hsq : HasDerivAt (fun x => (harmB lam t₀ s * dwCut ε x) ^ 2)
        (2 * (harmB lam t₀ s) ^ 2 * dwCut ε z * d2wCut ε z) z :=
      ((hw2.const_mul (harmB lam t₀ s)).pow 2).congr_deriv (by push_cast; ring)
    exact (((hw3.const_mul (-harmB lam t₀ s)).add hsq).mul hu).congr_deriv
      (by simp only [Pi.add_apply, d3uEps_z, duEps_z]; ring)
  exact ⟨hu, hu2, hu3⟩

lemma uEps_eq_zero_on {δ lam t₀ ε s z : ℝ} (hε : 0 < ε) (hz : z ≤ ε ^ 2) :
    uEps δ lam t₀ ε s z = uEps δ lam t₀ ε s 0 := by
  have hr : z / ε ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hε)).mpr hz
  simp [uEps, wCut, cut7, hr]

lemma uEps_at_zero_lip {δ lam t₀ ε s₁ s₂ : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    (hs₁ : s₁ ≤ s₂) (hs₂ : s₂ ≤ t₀) :
    |uEps δ lam t₀ ε s₂ 0 - uEps δ lam t₀ ε s₁ 0| ≤ δ * lam * (s₂ - s₁) := by
  have hbd : ∀ r ∈ Icc s₁ s₂, ‖duEps_s δ lam t₀ ε r 0‖ ≤ δ * lam := fun r hr => by
    have hrt : r ≤ t₀ := hr.2.trans hs₂
    have hB := harmB_bounds hlam hrt
    have hu := uEps_bounds (ε := ε) hδ hlam hrt le_rfl
    simp only [duEps_s, wCut, mul_zero, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg hδ.le hB.1.le) hu.1)]
    exact (mul_le_of_le_one_right (mul_nonneg hδ.le hB.1.le) hu.2).trans
      (mul_le_mul_of_nonneg_left hB.2 hδ.le)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => uEps δ lam t₀ ε r 0)
    (fun r hr => (uEps_deriv_s (by linarith [harmA_ge_one hlam (hr.2.trans hs₂)])).hasDerivWithinAt)
    hbd (convex_Icc s₁ s₂) (left_mem_Icc.mpr hs₁) (right_mem_Icc.mpr hs₁)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs₁)] using hmvt

lemma genUEps_eq_zero_of_ge {δ lam t₀ ε s z : ℝ} (hε : 0 < ε) (hz : 2 * ε ^ 2 ≤ z) :
    genUEps δ lam t₀ ε s z = 0 := by
  have hr : 2 ≤ z / ε ^ 2 := (le_div_iff₀ (sq_pos_of_pos hε)).mpr (by linarith)
  have hnr1 : ¬(z / ε ^ 2 ≤ 1) := by linarith
  have hnr2 : ¬(z / ε ^ 2 < 2) := not_lt_of_ge hr
  have hc : cut7 (z / ε ^ 2) = 1 := by simp [cut7, hnr1, hnr2]
  have hd1 : dcut7 (z / ε ^ 2) = 0 := by simp [dcut7, hnr1, hnr2]
  have hd2 : d2cut7 (z / ε ^ 2) = 0 := by simp [d2cut7, hnr1, hnr2]
  simp only [genUEps, duEps_s, duEps_z, d2uEps_z, wCut, dwCut, d2wCut, hc, hd1, hd2]
  ring

/-- Uniform bound on `|genUEps|` independent of `ε ∈ (0, 1]`. -/
def genBoundConst (δ lam : ℝ) : ℝ :=
  (δ + 6000) * lam + 400000 * lam ^ 2

lemma genUEps_uniform_bound {δ lam t₀ ε s z : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hlam : 0 < lam) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hs : s ≤ t₀) (hz : 0 ≤ z) :
    |genUEps δ lam t₀ ε s z| ≤ genBoundConst δ lam := by
  by_cases hge : 2 * ε ^ 2 ≤ z
  · rw [genUEps_eq_zero_of_ge hε0 hge, abs_zero]
    unfold genBoundConst; positivity
  push Not at hge
  have hε2_le : ε ^ 2 ≤ 1 := by nlinarith
  have hz_le2 : z ≤ 2 := by nlinarith
  have hr_le2 : z / ε ^ 2 ≤ 2 := (div_le_iff₀ (sq_pos_of_pos hε0)).mpr hge.le
  have hr0 : 0 ≤ z / ε ^ 2 := div_nonneg hz (sq_pos_of_pos hε0).le
  obtain ⟨hc0, hc1, hc2, _⟩ := cut7_bounds (z / ε ^ 2)
  have hB := harmB_bounds hlam hs
  have hB1 : 0 < harmB lam t₀ s := hB.1
  have hu := uEps_bounds (ε := ε) hδ0 hlam hs hz
  have hu1 : 0 ≤ uEps δ lam t₀ ε s z := hu.1
  have hw : |wCut ε z| ≤ 2 := by
    rw [wCut, abs_of_nonneg (mul_nonneg hc0.1 hz)]
    exact (mul_le_of_le_one_left hz hc0.2).trans hz_le2
  have hdw : |dwCut ε z| ≤ 281 := by
    unfold dwCut
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hr0, abs_of_nonneg hc0.1]
    nlinarith
  have hzd2w : |z * d2wCut ε z| ≤ 2240 := by
    have : z * d2wCut ε z = (z / ε ^ 2) * (d2cut7 (z / ε ^ 2) * (z / ε ^ 2) + 2 * dcut7 (z / ε ^ 2)) := by
      unfold d2wCut; ring
    rw [this, abs_mul, abs_of_nonneg hr0]
    have hsum : |d2cut7 (z / ε ^ 2) * (z / ε ^ 2) + 2 * dcut7 (z / ε ^ 2)| ≤ 1120 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hr0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    nlinarith [abs_nonneg (d2cut7 (z / ε ^ 2) * (z / ε ^ 2) + 2 * dcut7 (z / ε ^ 2))]
  have h1 : |duEps_s δ lam t₀ ε s z| ≤ δ * lam + 4 * lam ^ 2 := by
    unfold duEps_s; rw [abs_mul, abs_of_nonneg hu.1]
    refine (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans ?_
    refine (abs_sub _ _).trans ?_
    have hw0 : 0 ≤ wCut ε z := mul_nonneg (cut7_bounds _).1.1 hz
    rw [abs_of_pos (mul_pos hδ0 hB1), abs_of_nonneg (by positivity)]
    have hB2 : (harmB lam t₀ s) ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hB.1.le hB.2 2
    have hwl : wCut ε z ≤ 2 := by rw [← abs_of_nonneg hw0]; exact hw
    nlinarith [hB.2, sq_nonneg (harmB lam t₀ s)]
  have h2 : |δ * duEps_z δ lam t₀ ε s z| ≤ 562 * lam := by
    unfold duEps_z
    have : δ * (-harmB lam t₀ s * dwCut ε z * uEps δ lam t₀ ε s z) =
        -(δ * harmB lam t₀ s * uEps δ lam t₀ ε s z * dwCut ε z) := by ring
    rw [this, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    have : δ * harmB lam t₀ s * uEps δ lam t₀ ε s z ≤ 2 * lam := by
      have : harmB lam t₀ s * uEps δ lam t₀ ε s z ≤ lam :=
        (mul_le_of_le_one_right hB.1.le hu.2).trans hB.2
      nlinarith
    nlinarith [abs_nonneg (dwCut ε z)]
  have h3 : |2 * z * d2uEps_z δ lam t₀ ε s z| ≤ 4480 * lam + 320000 * lam ^ 2 := by
    unfold d2uEps_z
    have : 2 * z * ((-harmB lam t₀ s * d2wCut ε z + (harmB lam t₀ s * dwCut ε z) ^ 2) *
        uEps δ lam t₀ ε s z) =
        uEps δ lam t₀ ε s z * (-2 * harmB lam t₀ s * (z * d2wCut ε z) +
          2 * z * (harmB lam t₀ s) ^ 2 * (dwCut ε z) ^ 2) := by ring
    rw [this, abs_mul, abs_of_nonneg hu.1]
    rw [mul_comm (uEps δ lam t₀ ε s z)]
    refine (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans ((abs_add_le _ _).trans ?_)
    have ha : |-2 * harmB lam t₀ s * (z * d2wCut ε z)| ≤ 4480 * lam := by
      rw [show -2 * harmB lam t₀ s * (z * d2wCut ε z) = -(2 * harmB lam t₀ s * (z * d2wCut ε z)) by ring,
          abs_neg, abs_mul, abs_of_pos (by positivity)]
      nlinarith [abs_nonneg (z * d2wCut ε z)]
    have hb : |2 * z * (harmB lam t₀ s) ^ 2 * (dwCut ε z) ^ 2| ≤ 320000 * lam ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have hB2 : (harmB lam t₀ s) ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hB.1.le hB.2 2
      have hdw2 : (dwCut ε z) ^ 2 ≤ 281 ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdw 2
      have hzB : 2 * z * (harmB lam t₀ s) ^ 2 ≤ 4 * lam ^ 2 := by nlinarith
      calc 2 * z * (harmB lam t₀ s) ^ 2 * (dwCut ε z) ^ 2
          ≤ (4 * lam ^ 2) * (281 ^ 2) := mul_le_mul hzB hdw2 (sq_nonneg _) (by positivity)
        _ ≤ 320000 * lam ^ 2 := by nlinarith [sq_nonneg lam]
    linarith
  unfold genUEps genBoundConst
  have htri : |duEps_s δ lam t₀ ε s z + δ * duEps_z δ lam t₀ ε s z +
      2 * z * d2uEps_z δ lam t₀ ε s z| ≤
      |duEps_s δ lam t₀ ε s z| + |δ * duEps_z δ lam t₀ ε s z| +
        |2 * z * d2uEps_z δ lam t₀ ε s z| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  nlinarith [htri, h1, h2, h3, hδ0, hδ2, hlam, sq_nonneg lam]

/-- Global bounds (for fixed `ε > 0`) on `|duEps_s|`, `|duEps_z|`, `|d2uEps_z|`, `|d3uEps_z|`,
and Lipschitz bound in `s` on `duEps_s`, `duEps_z`, `d2uEps_z`. -/
lemma uEps_fixed_eps_bounds {δ lam t₀ ε : ℝ} (hδ0 : 0 < δ) (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ≤ t₀, ∀ z ≥ (0 : ℝ),
      |duEps_s δ lam t₀ ε s z| ≤ C ∧
      |duEps_z δ lam t₀ ε s z| ≤ C ∧
      |d2uEps_z δ lam t₀ ε s z| ≤ C ∧
      |d3uEps_z δ lam t₀ ε s z| ≤ C := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hε4 : 0 < ε ^ 4 := by positivity
  -- Note: for all x ≥ 0, x * exp(-x) ≤ 1
  have hxe : ∀ x ≥ (0 : ℝ), x * Real.exp (-x) ≤ 1 := fun x hx => by
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos x)]
    linarith [Real.add_one_le_exp x]
  have hw_glob : ∀ z ≥ (0 : ℝ),
      |dwCut ε z| ≤ 281 ∧ |d2wCut ε z| ≤ 1120 / ε ^ 2 ∧ |d3wCut ε z| ≤ 21260 / ε ^ 4 := by
    intro z hz
    obtain ⟨hc0, hc1, hc2, hc3⟩ := cut7_bounds (z / ε ^ 2)
    have hr0 : 0 ≤ z / ε ^ 2 := div_nonneg hz hε2.le
    by_cases hr2 : 2 ≤ z / ε ^ 2
    · have hn1 : ¬(z / ε ^ 2 ≤ 1) := by linarith
      have hn2 : ¬(z / ε ^ 2 < 2) := not_lt_of_ge hr2
      simp only [dwCut, d2wCut, d3wCut, cut7, dcut7, d2cut7, d3cut7, hn1, hn2, ↓reduceIte,
        zero_mul, mul_zero, add_zero, zero_add, zero_div, abs_zero, abs_one]
      exact ⟨by norm_num, by positivity, by positivity⟩
    · push Not at hr2
      refine ⟨?_, ?_, ?_⟩
      · unfold dwCut; refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hr0, abs_of_nonneg hc0.1]; nlinarith
      · unfold d2wCut; rw [abs_div, abs_of_pos hε2]
        refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hε2.le
        rw [abs_mul, abs_of_nonneg hr0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith
      · unfold d3wCut; rw [abs_div, abs_of_pos hε4]
        refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hε4.le
        rw [abs_mul, abs_of_nonneg hr0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; nlinarith
  let C : ℝ := 1 + (δ + 2) * lam + 281 * lam +
    (1120 / ε ^ 2 * lam + (281 * lam) ^ 2) +
    (21260 / ε ^ 4 * lam + 3 * lam ^ 2 * 281 * (1120 / ε ^ 2) + (281 * lam) ^ 3)
  refine ⟨C, by positivity, fun s hs z hz => ?_⟩
  have hB := harmB_bounds hlam hs
  have hB1 : 0 < harmB lam t₀ s := hB.1
  have hA := harmA_ge_one hlam hs
  have hu := uEps_bounds (ε := ε) hδ0 hlam hs hz
  have hu1 : 0 ≤ uEps δ lam t₀ ε s z := hu.1
  obtain ⟨hd1, hd2, hd3⟩ := hw_glob z hz
  have hwu : harmB lam t₀ s * wCut ε z * uEps δ lam t₀ ε s z ≤ 1 := by
    unfold uEps
    have hw0 : 0 ≤ wCut ε z := mul_nonneg (cut7_bounds _).1.1 hz
    have hp1 : (harmA lam t₀ s) ^ (-δ / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith)
    calc harmB lam t₀ s * wCut ε z * ((harmA lam t₀ s) ^ (-δ / 2) *
          Real.exp (-harmB lam t₀ s * wCut ε z))
        = (harmA lam t₀ s) ^ (-δ / 2) *
          ((harmB lam t₀ s * wCut ε z) * Real.exp (-(harmB lam t₀ s * wCut ε z))) := by ring
      _ ≤ 1 * 1 := mul_le_mul hp1 (hxe _ (mul_nonneg hB.1.le hw0))
          (by positivity) zero_le_one
      _ = 1 := one_mul 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : duEps_s δ lam t₀ ε s z =
        δ * harmB lam t₀ s * uEps δ lam t₀ ε s z -
          2 * harmB lam t₀ s * (harmB lam t₀ s * wCut ε z * uEps δ lam t₀ ε s z) := by
      unfold duEps_s; ring
    rw [this]; refine (abs_sub _ _).trans ?_
    have hw0 : 0 ≤ wCut ε z := mul_nonneg (cut7_bounds _).1.1 hz
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have t1 : δ * harmB lam t₀ s * uEps δ lam t₀ ε s z ≤ δ * lam := by
      nlinarith [mul_le_of_le_one_right hB.1.le hu.2, hB.2]
    have t2 : 2 * harmB lam t₀ s * (harmB lam t₀ s * wCut ε z * uEps δ lam t₀ ε s z) ≤ 2 * lam := by
      nlinarith [hB.2]
    have : (δ + 2) * lam ≤ C := by
      have h1 : (0 : ℝ) ≤ 281 * lam := by positivity
      have h2 : (0 : ℝ) ≤ 1120 / ε ^ 2 * lam + (281 * lam) ^ 2 := by positivity
      have h3 : (0 : ℝ) ≤ 21260 / ε ^ 4 * lam + 3 * lam ^ 2 * 281 * (1120 / ε ^ 2) +
          (281 * lam) ^ 3 := by positivity
      simp only [C]; linarith
    linarith
  · unfold duEps_z
    rw [show -harmB lam t₀ s * dwCut ε z * uEps δ lam t₀ ε s z =
        -(harmB lam t₀ s * uEps δ lam t₀ ε s z * dwCut ε z) by ring,
        abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    have t1 : harmB lam t₀ s * uEps δ lam t₀ ε s z ≤ lam :=
      (mul_le_of_le_one_right hB.1.le hu.2).trans hB.2
    have t2 : harmB lam t₀ s * uEps δ lam t₀ ε s z * |dwCut ε z| ≤ 281 * lam :=
      (mul_le_mul t1 hd1 (abs_nonneg _) hlam.le).trans_eq (by ring)
    refine t2.trans ?_; simp only [C]; linarith [show (0 : ℝ) ≤ (δ + 2) * lam by positivity,
      show (0 : ℝ) ≤ 1120 / ε ^ 2 * lam + (281 * lam) ^ 2 by positivity,
      show (0 : ℝ) ≤ 21260 / ε ^ 4 * lam + 3 * lam ^ 2 * 281 * (1120 / ε ^ 2) +
        (281 * lam) ^ 3 by positivity]
  · unfold d2uEps_z; rw [abs_mul, abs_of_nonneg hu.1]
    refine (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans ((abs_add_le _ _).trans ?_)
    have t1 : |-harmB lam t₀ s * d2wCut ε z| ≤ 1120 / ε ^ 2 * lam := by
      rw [neg_mul, abs_neg, abs_mul, abs_of_pos hB.1]
      exact (mul_le_mul hB.2 hd2 (abs_nonneg _) hlam.le).trans_eq (mul_comm _ _)
    have t2 : |(harmB lam t₀ s * dwCut ε z) ^ 2| ≤ (281 * lam) ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, abs_mul, abs_of_pos hB.1]
      exact pow_le_pow_left₀ (by positivity)
        ((mul_le_mul hB.2 hd1 (abs_nonneg _) hlam.le).trans_eq (mul_comm _ _)) 2
    simp only [C]; linarith [show (0 : ℝ) ≤ (δ + 2) * lam + 281 * lam by positivity,
      show (0 : ℝ) ≤ 21260 / ε ^ 4 * lam + 3 * lam ^ 2 * 281 * (1120 / ε ^ 2) +
        (281 * lam) ^ 3 by positivity]
  · unfold d3uEps_z; rw [abs_mul, abs_of_nonneg hu.1]
    refine (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans
      ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans ?_)
    have t1 : |-harmB lam t₀ s * d3wCut ε z| ≤ 21260 / ε ^ 4 * lam := by
      rw [neg_mul, abs_neg, abs_mul, abs_of_pos hB.1]
      exact (mul_le_mul hB.2 hd3 (abs_nonneg _) hlam.le).trans_eq (mul_comm _ _)
    have t2 : |3 * (harmB lam t₀ s) ^ 2 * dwCut ε z * d2wCut ε z| ≤
        3 * lam ^ 2 * 281 * (1120 / ε ^ 2) := by
      rw [mul_assoc (3 * (harmB lam t₀ s) ^ 2), abs_mul, abs_mul, abs_of_pos (by positivity)]
      have hB2 : 3 * (harmB lam t₀ s) ^ 2 ≤ 3 * lam ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB.1.le hB.2 2) (by norm_num)
      have hd12 : |dwCut ε z| * |d2wCut ε z| ≤ 281 * (1120 / ε ^ 2) :=
        mul_le_mul hd1 hd2 (abs_nonneg _) (by norm_num)
      rw [abs_of_pos (sq_pos_of_pos hB.1), abs_mul, mul_assoc (3 * lam ^ 2)]
      exact mul_le_mul hB2 hd12 (by positivity) (by positivity)
    have t3 : |(harmB lam t₀ s * dwCut ε z) ^ 3| ≤ (281 * lam) ^ 3 := by
      rw [abs_pow, abs_mul, abs_of_pos hB.1]
      exact pow_le_pow_left₀ (by positivity)
        ((mul_le_mul hB.2 hd1 (abs_nonneg _) hlam.le).trans_eq (mul_comm _ _)) 3
    simp only [C]; linarith [show (0 : ℝ) ≤ (δ + 2) * lam + 281 * lam by positivity,
      show (0 : ℝ) ≤ 1120 / ε ^ 2 * lam + (281 * lam) ^ 2 by positivity]

lemma cont_Iic_prod_comp {α : Type*} [TopologicalSpace α] {t₀ : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Iic t₀ ×ˢ univ))
    {fs fz : α → ℝ} (hfs : Continuous fs) (hfz : Continuous fz) (hle : ∀ x, fs x ≤ t₀) :
    Continuous (fun x => F (fs x, fz x)) :=
  hF.comp_continuous (hfs.prodMk hfz) fun x => ⟨hle x, trivial⟩

lemma cont_genUEps_comp {α : Type*} [TopologicalSpace α] {δ lam t₀ ε : ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ => genUEps δ lam t₀ ε p.1 p.2) (Iic t₀ ×ˢ univ))
    {fs fz : α → ℝ} (hfs : Continuous fs) (hfz : Continuous fz) (hle : ∀ x, fs x ≤ t₀) :
    Continuous (fun x => genUEps δ lam t₀ ε (fs x) (fz x)) :=
  cont_Iic_prod_comp (F := fun p => genUEps δ lam t₀ ε p.1 p.2) hF hfs hfz hle

lemma cont_comp_prod {α : Type*} [TopologicalSpace α] {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    {fs fz : α → ℝ} (hfs : Continuous fs) (hfz : Continuous fz) :
    Continuous (fun x => F (fs x, fz x)) :=
  hF.comp (hfs.prodMk hfz)

lemma meas_comp_prod {α : Type*} [MeasurableSpace α] {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    {fs fz : α → ℝ} (hfs : Measurable fs) (hfz : Measurable fz) :
    Measurable (fun x => F (fs x, fz x)) :=
  hF.measurable.comp (hfs.prodMk hfz)

lemma tendsto_Iic_prod {α : Type*} {l : Filter α} {t₀ : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Iic t₀ ×ˢ univ)) {s₀ z₀ : ℝ} (hs₀ : s₀ ≤ t₀)
    {fs fz : α → ℝ} (hfs : Tendsto fs l (𝓝 s₀)) (hfz : Tendsto fz l (𝓝 z₀))
    (hle : ∀ x, fs x ≤ t₀) :
    Tendsto (fun x => F (fs x, fz x)) l (𝓝 (F (s₀, z₀))) :=
  (hF.continuousWithinAt (show (s₀, z₀) ∈ Iic t₀ ×ˢ univ from ⟨hs₀, trivial⟩)).tendsto.comp
    (tendsto_inf.mpr ⟨hfs.prodMk_nhds hfz,
      tendsto_principal.mpr (Eventually.of_forall fun x => ⟨hle x, trivial⟩)⟩)

lemma continuousOn_intervalIntegral_right {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b)) :
    ContinuousOn (fun x => ∫ u in a..x, φ u) (Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  have hMp : 0 < max M 0 + 1 := by positivity
  have hi : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, IntervalIntegrable φ volume x y :=
    fun x hx y hy => (hφ.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  refine Metric.continuousOn_iff.mpr fun x hx ρ hρ =>
    ⟨ρ / (max M 0 + 1), div_pos hρ hMp, fun y hy hxy => ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hi a (left_mem_Icc.mpr hab) x hx) (hi x hx y hy)
  rw [show (∫ u in a..y, φ u) - (∫ u in a..x, φ u) = ∫ u in x..y, φ u by linarith,
      ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := max M 0) fun u hu =>
    (hM u ((uIcc_subset_Icc hx hy) (uIoc_subset_uIcc hu))).trans (le_max_left M 0)).trans_lt ?_
  calc max M 0 * |y - x|
      ≤ (max M 0 + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (max M 0 + 1) * (ρ / (max M 0 + 1)) := mul_lt_mul_of_pos_left hxy hMp
    _ = ρ := mul_div_cancel₀ ρ hMp.ne'

lemma eq_of_continuousOn_hasDerivWithinAt_Ici_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ v ∈ Ico a b, HasDerivWithinAt f 0 (Ici v) v) : f b = f a := by
  suffices hle : ∀ ρ > (0 : ℝ), |f b - f a| ≤ ρ * (b - a) by
    refine sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_lt_add fun η hη => ?_))
    rw [zero_add]
    have hden : 0 < b - a + 1 := by linarith
    calc |f b - f a| ≤ (η / (b - a + 1)) * (b - a) := hle _ (div_pos hη hden)
      _ < (η / (b - a + 1)) * (b - a + 1) := mul_lt_mul_of_pos_left (by linarith) (div_pos hη hden)
      _ = η := div_mul_cancel₀ η hden.ne'
  intro ρ hρ
  let S : Set ℝ := {x | x ∈ Icc a b ∧ |f x - f a| ≤ ρ * (x - a)}
  have haS : a ∈ S := ⟨left_mem_Icc.mpr hab, by simp⟩
  have hbdd : BddAbove S := ⟨b, fun _ hx => hx.1.2⟩
  set c : ℝ := sSup S
  have hac : a ≤ c := le_csSup hbdd haS
  have hcb : c ≤ b := csSup_le ⟨a, haS⟩ fun _ hx => hx.1.2
  have hcS : c ∈ S := by
    have hex : ∀ n : ℕ, ∃ y ∈ S, c - 1 / ((n : ℝ) + 1) < y := fun n =>
      exists_lt_of_lt_csSup ⟨a, haS⟩
        (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            change c - 1 / ((n : ℝ) + 1) < c; linarith)
    choose seq hmem hgt using hex
    have hseq : Tendsto seq atTop (𝓝 c) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa only [sub_zero] using
          (tendsto_const_nhds (x := c)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
        tendsto_const_nhds (fun n => (hgt n).le) (fun n => le_csSup hbdd (hmem n))
    have hft : Tendsto (fun n => f (seq n)) atTop (𝓝 (f c)) :=
      (hc.continuousWithinAt (show c ∈ Icc a b from ⟨hac, hcb⟩)).tendsto.comp
        (tendsto_inf.mpr ⟨hseq, tendsto_principal.mpr (Eventually.of_forall fun n => (hmem n).1)⟩)
    exact ⟨⟨hac, hcb⟩, le_of_tendsto_of_tendsto'
      ((hft.sub tendsto_const_nhds).abs) ((hseq.sub tendsto_const_nhds).const_mul ρ)
      fun n => (hmem n).2⟩
  rcases eq_or_lt_of_le hcb with hceb | hclt
  · exact (hceb ▸ hcS).2
  · exfalso
    have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp (hd c ⟨hac, hclt⟩)).mono_left
      (nhdsWithin_mono c fun x (hx : c < x) => ⟨hx.le, hx.ne'⟩)
    rcases Metric.tendsto_nhdsWithin_nhds.mp hsl ρ hρ with ⟨γ, hγ, hball⟩
    set x : ℝ := c + min (γ / 2) ((b - c) / 2)
    have hcx : 0 < x - c := by
      simp only [x, add_sub_cancel_left]; exact lt_min (half_pos hγ) (half_pos (sub_pos.mpr hclt))
    have hxb : x ≤ b := by
      have : min (γ / 2) ((b - c) / 2) ≤ (b - c) / 2 := min_le_right _ _
      simp only [x]; linarith
    have hdx : dist x c < γ := by
      rw [Real.dist_eq, abs_of_pos hcx]
      have : min (γ / 2) ((b - c) / 2) ≤ γ / 2 := min_le_left _ _
      simp only [x, add_sub_cancel_left]; linarith
    have hlt := hball (show c < x by linarith) hdx
    rw [slope_def_field, Real.dist_eq, sub_zero, abs_div, abs_of_pos hcx,
        div_lt_iff₀ hcx] at hlt
    have hxS : x ∈ S := ⟨⟨by linarith, hxb⟩, by
      calc |f x - f a| = |(f x - f c) + (f c - f a)| := by ring_nf
        _ ≤ |f x - f c| + |f c - f a| := abs_add_le _ _
        _ ≤ ρ * (x - c) + ρ * (c - a) := add_le_add hlt.le hcS.2
        _ = ρ * (x - a) := by ring⟩
    linarith [le_csSup hbdd hxS]

lemma continuous_uEps_and_gen {δ lam t₀ ε : ℝ} (hlam : 0 < lam) (_hε : 0 < ε) :
    ContinuousOn (fun p : ℝ × ℝ => uEps δ lam t₀ ε p.1 p.2) (Iic t₀ ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ => duEps_s δ lam t₀ ε p.1 p.2) (Iic t₀ ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ => genUEps δ lam t₀ ε p.1 p.2) (Iic t₀ ×ˢ univ) := by
  have hc0 : Continuous cut7 := continuous_iff_continuousAt.mpr fun r => (hasDerivAt_cut7 r).continuousAt
  have hc1 : Continuous dcut7 := continuous_iff_continuousAt.mpr fun r => (hasDerivAt_dcut7 r).continuousAt
  have hc2 : Continuous d2cut7 := continuous_iff_continuousAt.mpr fun r => (hasDerivAt_d2cut7 r).continuousAt
  have hw : Continuous (wCut ε) := (hc0.comp (continuous_id.div_const _)).mul continuous_id
  have hdw : Continuous (dwCut ε) :=
    ((hc1.comp (continuous_id.div_const _)).mul (continuous_id.div_const _)).add
      (hc0.comp (continuous_id.div_const _))
  have hd2w : Continuous (d2wCut ε) :=
    (((hc2.comp (continuous_id.div_const _)).mul (continuous_id.div_const _)).add
      ((hc1.comp (continuous_id.div_const _)).const_mul 2)).div_const _
  have hA : Continuous (fun p : ℝ × ℝ => harmA lam t₀ p.1) :=
    continuous_const.add (continuous_const.mul (continuous_const.sub continuous_fst))
  have hAne : ∀ p ∈ Iic t₀ ×ˢ (univ : Set ℝ), harmA lam t₀ p.1 ≠ 0 := fun p hp =>
    by linarith [harmA_ge_one hlam hp.1]
  have hB : ContinuousOn (fun p : ℝ × ℝ => harmB lam t₀ p.1) (Iic t₀ ×ˢ univ) :=
    continuousOn_const.div hA.continuousOn hAne
  have hAp : ContinuousOn (fun p : ℝ × ℝ => (harmA lam t₀ p.1) ^ (-δ / 2)) (Iic t₀ ×ˢ univ) :=
    hA.continuousOn.rpow_const fun p hp => Or.inl (hAne p hp)
  have hu : ContinuousOn (fun p : ℝ × ℝ => uEps δ lam t₀ ε p.1 p.2) (Iic t₀ ×ˢ univ) :=
    hAp.mul (Real.continuous_exp.comp_continuousOn
      (hB.neg.mul (hw.comp continuous_snd).continuousOn))
  have hds : ContinuousOn (fun p : ℝ × ℝ => duEps_s δ lam t₀ ε p.1 p.2) (Iic t₀ ×ˢ univ) :=
    ((hB.const_mul δ).sub (((hB.pow 2).const_mul 2).mul (hw.comp continuous_snd).continuousOn)).mul hu
  have hdz : ContinuousOn (fun p : ℝ × ℝ => duEps_z δ lam t₀ ε p.1 p.2) (Iic t₀ ×ˢ univ) :=
    (hB.neg.mul (hdw.comp continuous_snd).continuousOn).mul hu
  have hd2z : ContinuousOn (fun p : ℝ × ℝ => d2uEps_z δ lam t₀ ε p.1 p.2) (Iic t₀ ×ˢ univ) :=
    ((hB.neg.mul (hd2w.comp continuous_snd).continuousOn).add
      ((hB.mul (hdw.comp continuous_snd).continuousOn).pow 2)).mul hu
  exact ⟨hu, hds, (hds.add (hdz.const_mul δ)).add
    ((continuous_snd.const_mul 2).continuousOn.mul hd2z)⟩

lemma second_order_taylor {f f' f'' f''' : ℝ → ℝ}
    (hd1 : ∀ x, HasDerivAt f (f' x) x) (hd2 : ∀ x, HasDerivAt f' (f'' x) x)
    (hd3 : ∀ x, HasDerivAt f'' (f''' x) x) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x ≥ (0 : ℝ), |f''' x| ≤ M) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |f b - f a - f' a * (b - a) - (1 / 2) * f'' a * (b - a) ^ 2| ≤ M * |b - a| ^ 3 := by
  have hmvt2 : ∀ u ≥ (0 : ℝ), ∀ v ≥ (0 : ℝ), |f'' v - f'' u| ≤ M * |v - u| := fun u hu v hv => by
    rcases le_total u v with huv | hvu
    · simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun x _ => (hd3 x).hasDerivWithinAt)
          (fun x hx => by rw [Real.norm_eq_abs]; exact hbd x (hu.trans hx.1))
          (convex_Icc u v) (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)
    · rw [abs_sub_comm (f'' v), abs_sub_comm v]
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hvu)] using
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun x _ => (hd3 x).hasDerivWithinAt)
          (fun x hx => by rw [Real.norm_eq_abs]; exact hbd x (hv.trans hx.1))
          (convex_Icc v u) (left_mem_Icc.mpr hvu) (right_mem_Icc.mpr hvu)
  let g1 : ℝ → ℝ := fun x => f' x - f' a - f'' a * (x - a)
  have hg1 : ∀ x ∈ uIcc a b, |g1 x| ≤ M * |b - a| ^ 2 := fun x hx => by
    have hx0 : 0 ≤ x := by
      rcases mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hxa : |x - a| ≤ |b - a| := by
      rcases mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    have hd_g1 : ∀ y, HasDerivAt g1 (f'' y - f'' a) y := fun y => by
      exact (((hd2 y).sub_const (f' a)).sub
        (((hasDerivAt_id' y).sub_const a).const_mul (f'' a))).congr_deriv (by ring)
    have hbd1 : ∀ y ∈ uIcc a x, ‖f'' y - f'' a‖ ≤ M * |b - a| := fun y hy => by
      have hy0 : 0 ≤ y := by rcases mem_uIcc.mp hy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have hya : |y - a| ≤ |x - a| := by
        rcases mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      rw [Real.norm_eq_abs]
      exact (hmvt2 a ha y hy0).trans (mul_le_mul_of_nonneg_left (hya.trans hxa) hM)
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hd_g1 y).hasDerivWithinAt) hbd1 (convex_uIcc a x)
      left_mem_uIcc right_mem_uIcc
    have hg1a : g1 a = 0 := by simp [g1]
    rw [hg1a, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hm
    exact hm.trans (by
      calc M * |b - a| * |x - a| ≤ M * |b - a| * |b - a| :=
            mul_le_mul_of_nonneg_left hxa (mul_nonneg hM (abs_nonneg _))
        _ = M * |b - a| ^ 2 := by ring)
  let g0 : ℝ → ℝ := fun x => f x - f a - f' a * (x - a) - (1 / 2) * f'' a * (x - a) ^ 2
  have hd_g0 : ∀ x, HasDerivAt g0 (g1 x) x := fun x => by
    have hsq : HasDerivAt (fun y => (1 / 2) * f'' a * (y - a) ^ 2) (f'' a * (x - a)) x := by
      exact ((((hasDerivAt_id' x).sub_const a).pow 2).const_mul ((1 / 2) * f'' a)).congr_deriv (by push_cast; ring)
    exact ((((hd1 x).sub_const (f a)).sub
      (((hasDerivAt_id' x).sub_const a).const_mul (f' a))).sub hsq).congr_deriv (by simp only [g1]; ring)
  have hm0 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd_g0 x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hg1 x hx)
    (convex_uIcc a b) left_mem_uIcc right_mem_uIcc
  have hg0a : g0 a = 0 := by simp [g0]
  rw [hg0a, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hm0
  exact hm0.trans_eq (by ring)

lemma setIntegral_mul_eq_of_forall_sub {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {E : Set Ω} (hEm : MeasurableSet[m] E)
    {g : Ω → ℝ} (hgm : Measurable[m] g) {Cfix : ℝ} (hgbd : ∀ ω, |g ω| ≤ Cfix)
    {D H : Ω → ℝ} (hDi : IntegrableOn D E P) (hHi : IntegrableOn H E P)
    (hDH : ∀ G : Set Ω, MeasurableSet[m] G → G ⊆ E →
      ∫ ω in G, D ω ∂P = ∫ ω in G, H ω ∂P) :
    IntegrableOn (fun ω => g ω * D ω) E P ∧
      ∫ ω in E, g ω * D ω ∂P = ∫ ω in E, g ω * H ω ∂P := by
  have hgamb : @Measurable Ω ℝ mΩ _ g := hgm.mono hm le_rfl
  have hgDi : IntegrableOn (fun ω => g ω * D ω) E P :=
    (hDi.norm.const_mul Cfix).mono' (hgamb.aestronglyMeasurable.mul hDi.aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hgbd ω) (abs_nonneg (D ω)))
  refine ⟨hgDi, ?_⟩
  let Mnat : ℕ := Nat.ceil Cfix + 1
  let gn : ℕ → Ω → ℝ := fun n ω => (⌊g ω * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n
  have hgn_eq : ∀ n : ℕ, ∫ ω in E, gn n ω * D ω ∂P = ∫ ω in E, gn n ω * H ω ∂P := by
    intro n
    let rng : Finset ℤ := Finset.Icc (-(Mnat * 2 ^ n : ℤ)) (Mnat * 2 ^ n : ℤ)
    have hmem : ∀ ω, ⌊g ω * (2 : ℝ) ^ n⌋ ∈ rng := fun ω => by
      simp only [rng, Finset.mem_Icc]
      have h1 := abs_le.mp (hgbd ω)
      have hM : Cfix < (Mnat : ℝ) := by
        simp only [Mnat]; push_cast; linarith [Nat.le_ceil Cfix]
      have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      exact ⟨Int.le_floor.mpr (by push_cast; nlinarith),
             Int.floor_le_iff.mpr (by push_cast; nlinarith)⟩
    have hfin : ∀ F : Ω → ℝ, IntegrableOn F E P →
        ∫ ω in E, gn n ω * F ω ∂P =
          ∑ k ∈ rng, ((k : ℝ) / (2 : ℝ) ^ n) *
            ∫ ω in E ∩ {ω | ⌊g ω * (2 : ℝ) ^ n⌋ = k}, F ω ∂P := by
      intro F hFi
      have hfk : ∀ k : ℤ, @MeasurableSet Ω mΩ {ω | ⌊g ω * (2 : ℝ) ^ n⌋ = k} := fun k =>
        (Int.measurable_floor.comp (hgamb.mul_const _)) (measurableSet_singleton k)
      have hsum : ∀ ω, gn n ω * F ω =
          ∑ k ∈ rng, ({ω | ⌊g ω * (2 : ℝ) ^ n⌋ = k}).indicator
            (fun ω => ((k : ℝ) / (2 : ℝ) ^ n) * F ω) ω := by
        intro ω; symm; rw [Finset.sum_eq_single ⌊g ω * (2 : ℝ) ^ n⌋]
        · rw [indicator_of_mem
            (show ω ∈ {ω₁ : Ω | ⌊g ω₁ * (2 : ℝ) ^ n⌋ = ⌊g ω * (2 : ℝ) ^ n⌋} from rfl)]
        · intro b _ hb
          exact indicator_of_notMem
            (show ω ∉ {ω₁ : Ω | ⌊g ω₁ * (2 : ℝ) ^ n⌋ = b} from fun h => hb h.symm) _
        · intro h; exact absurd (hmem ω) h
      simp_rw [hsum]
      rw [integral_finsetSum rng fun k _ => (hFi.const_mul _).indicator (hfk k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [setIntegral_indicator (hfk k), integral_const_mul]
    rw [hfin D hDi, hfin H hHi]
    refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
    have hfk_p : MeasurableSet[m] {ω | ⌊g ω * (2 : ℝ) ^ n⌋ = k} :=
      (Int.measurable_floor.comp (hgm.mul_const _)) (measurableSet_singleton k)
    exact hDH _ (hEm.inter hfk_p) inter_subset_left
  have hgn_bd : ∀ n ω, |gn n ω| ≤ Cfix + 1 := fun n ω => by
    simp only [gn]; have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
    have h1 := abs_le.mp (hgbd ω)
    have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    exact ⟨by nlinarith [Int.sub_one_lt_floor (g ω * (2 : ℝ) ^ n)],
           by nlinarith [Int.floor_le (g ω * (2 : ℝ) ^ n)]⟩
  have hgn_t : ∀ ω, Tendsto (fun n => gn n ω) atTop (𝓝 (g ω)) := fun ω => by
    have hlow : Tendsto (fun n : ℕ => g ω - (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 (g ω)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := g ω)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n => by
        simp only [gn]; have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        rw [sub_div' hp.ne', div_le_div_iff_of_pos_right hp]
        linarith [Int.sub_one_lt_floor (g ω * (2 : ℝ) ^ n)])
      (fun n => by
        simp only [gn]; have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        rw [div_le_iff₀ hp]; exact Int.floor_le _)
  have hgn_m : ∀ n, @Measurable Ω ℝ mΩ _ (gn n) := fun n =>
    ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (Int.measurable_floor.comp (hgamb.mul_const _))).div_const _
  have hcL := tendsto_integral_of_dominated_convergence (fun ω => (Cfix + 1) * |D ω|)
    (fun n => (hgn_m n).aestronglyMeasurable.mul hDi.aestronglyMeasurable)
    (hDi.norm.const_mul _)
    (fun n => ae_of_all _ fun ω => by
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hgn_bd n ω) (abs_nonneg (D ω)))
    (ae_of_all _ fun ω => (hgn_t ω).mul_const (D ω))
  have hcR := tendsto_integral_of_dominated_convergence (fun ω => (Cfix + 1) * |H ω|)
    (fun n => (hgn_m n).aestronglyMeasurable.mul hHi.aestronglyMeasurable)
    (hHi.norm.const_mul _)
    (fun n => ae_of_all _ fun ω => by
      simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hgn_bd n ω) (abs_nonneg (H ω)))
    (ae_of_all _ fun ω => (hgn_t ω).mul_const (H ω))
  exact tendsto_nhds_unique ((funext hgn_eq) ▸ hcL) hcR

/-- Spatial second-order conditional-moment estimate for `bessel_dynkin_martingale`. -/
lemma bessel_dynkin_z_step {Ω : Type u} [MeasurableSpace Ω] {δ : ℝ} (hδ0 : 0 < δ)
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → ℝ≥0 → ℝ}
    (hR : IsBesselProcess δ P R) {lam t₀ ε sv η Cfix K : ℝ}
    (hε0 : 0 < ε) (hsv : sv ≤ t₀) (hη : 0 < η) (hCfix : 0 < Cfix)
    (hfix : ∀ s' ≤ t₀, ∀ z ≥ 0,
      |duEps_s δ lam t₀ ε s' z| ≤ Cfix ∧ |duEps_z δ lam t₀ ε s' z| ≤ Cfix ∧
        |d2uEps_z δ lam t₀ ε s' z| ≤ Cfix ∧ |d3uEps_z δ lam t₀ ε s' z| ≤ Cfix)
    {h rv rw' : ℝ≥0} (hrv_h : rv ≤ h) (hrvw : rv ≤ rw') (hη_eq : η = (rw' : ℝ) - (rv : ℝ))
    {E : Set Ω} (hEamb : MeasurableSet E) (hErv : MeasurableSet[pastSigma R rv] E)
    (hE_int : ∀ r : ℝ≥0, ∀ k ≤ 4, IntegrableOn (fun ω => ((R ω r) ^ 2) ^ k) E P)
    (hZ_unif : ∀ r : ℝ≥0, r ≤ h →
      (∫ ω in E, (R ω r) ^ 2 ∂P ≤ K ^ 2 + δ * (h : ℝ)) ∧
      (∫ ω in E, ((R ω r) ^ 2) ^ 2 ∂P ≤
        K ^ 4 + (2 * δ + 4) * (h : ℝ) * K ^ 2 + δ * (δ + 2) * (h : ℝ) ^ 2))
    (htermZ_int : IntegrableOn
      (fun ω => uEps δ lam t₀ ε sv ((R ω rw') ^ 2) - uEps δ lam t₀ ε sv ((R ω rv) ^ 2)) E P)
    (hdz_m : Measurable (fun ω => duEps_z δ lam t₀ ε sv ((R ω rv) ^ 2)))
    (hd2z_m : Measurable (fun ω => d2uEps_z δ lam t₀ ε sv ((R ω rv) ^ 2))) :
    |η⁻¹ * (∫ ω in E, (uEps δ lam t₀ ε sv ((R ω rw') ^ 2) -
        uEps δ lam t₀ ε sv ((R ω rv) ^ 2)) ∂P) -
      ∫ ω in E, (δ * duEps_z δ lam t₀ ε sv ((R ω rv) ^ 2) +
        2 * (R ω rv) ^ 2 * d2uEps_z δ lam t₀ ε sv ((R ω rv) ^ 2)) ∂P| ≤
      Cfix * (1 / 2 * (δ * (δ + 2)) * η) +
      Cfix * Real.sqrt η * (
        (2 * (K ^ 2 + δ * (h : ℝ)) + δ * (δ + 2) * η) +
        (24 * (K ^ 4 + (2 * δ + 4) * (h : ℝ) * K ^ 2 + δ * (δ + 2) * (h : ℝ) ^ 2) +
          12 * (δ + 2) * (δ + 4) * η * (K ^ 2 + δ * (h : ℝ)) +
          δ * (δ + 2) * (δ + 4) * (δ + 6) * η ^ 2)) := by
  set Zv : Ω → ℝ := fun ω => (R ω rv) ^ 2
  set Zw : Ω → ℝ := fun ω => (R ω rw') ^ 2
  -- Conditional moments for bounded pastSigma R rv-measurable weight g:
  have cond_lin : ∀ (g : Ω → ℝ), Measurable[pastSigma R rv] g → (∀ ω, |g ω| ≤ Cfix) →
      (IntegrableOn (fun ω => g ω * (Zw ω - Zv ω)) E P ∧
        ∫ ω in E, g ω * (Zw ω - Zv ω) ∂P = ∫ ω in E, g ω * (δ * η) ∂P) ∧
      (IntegrableOn (fun ω => g ω * (Zw ω - Zv ω) ^ 2) E P ∧
        ∫ ω in E, g ω * (Zw ω - Zv ω) ^ 2 ∂P =
          ∫ ω in E, g ω * (4 * η * Zv ω + δ * (δ + 2) * η ^ 2) ∂P) := by
    intro g hgm hgbd
    have hsub1 : ∀ G : Set Ω, MeasurableSet[pastSigma R rv] G → G ⊆ E →
        ∫ ω in G, (Zw ω - Zv ω) ∂P = ∫ ω in G, δ * η ∂P := fun G hG hGE => by
      have := (besq_central_moments hδ0 hR hrvw hG fun k hk => (hE_int rv k hk).mono_set hGE).1
      rwa [← hη_eq] at this
    have hsub2 : ∀ G : Set Ω, MeasurableSet[pastSigma R rv] G → G ⊆ E →
        ∫ ω in G, (Zw ω - Zv ω) ^ 2 ∂P =
          ∫ ω in G, (4 * η * Zv ω + δ * (δ + 2) * η ^ 2) ∂P := fun G hG hGE => by
      have := (besq_central_moments hδ0 hR hrvw hG fun k hk => (hE_int rv k hk).mono_set hGE).2.1
      rwa [← hη_eq] at this
    -- Both follow from uniqueness of condExp on E (restrict via indicator 1_E * g)!
    have hZv1 : IntegrableOn Zv E P := by simpa using hE_int rv 1 (by omega)
    have hZw1 : IntegrableOn Zw E P := by simpa using hE_int rw' 1 (by omega)
    have hd1_int : IntegrableOn (fun ω => Zw ω - Zv ω) E P := hZw1.sub hZv1
    have hd2_int : IntegrableOn (fun ω => (Zw ω - Zv ω) ^ 2) E P := by
      refine (((hE_int rw' 2 (by omega)).const_mul 2).add
        ((hE_int rv 2 (by omega)).const_mul 2)).mono'
        (((hR.1.1.2.2 rw').pow_const 2).sub ((hR.1.1.2.2 rv).pow_const 2) |>.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          change ‖(Zw ω - Zv ω) ^ 2‖ ≤ 2 * (Zw ω) ^ 2 + 2 * (Zv ω) ^ 2
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (Zw ω + Zv ω)])
    exact ⟨setIntegral_mul_eq_of_forall_sub (pastSigma_le hR.1.1 rv) hErv hgm hgbd
             hd1_int (integrableOn_const (measure_ne_top P E)) hsub1,
           setIntegral_mul_eq_of_forall_sub (pastSigma_le hR.1.1 rv) hErv hgm hgbd
             hd2_int ((hZv1.const_mul _).add (integrableOn_const (measure_ne_top P E))) hsub2⟩
  have hZv_pm : Measurable[pastSigma R rv] Zv :=
    (measurable_id.pow_const 2).comp fun A hA => comap_le_pastSigma R le_rfl _ ⟨A, hA, rfl⟩
  obtain ⟨⟨hi_d1, he_d1⟩, _⟩ := cond_lin (fun ω => duEps_z δ lam t₀ ε sv (Zv ω))
    ((continuous_iff_continuousAt.mpr fun z =>
      (uEps_derivs_z (z := z) hε0).2.1.continuousAt).measurable.comp hZv_pm)
    (fun ω => (hfix sv hsv _ (sq_nonneg _)).2.1)
  obtain ⟨_, ⟨hi_d2, he_d2⟩⟩ := cond_lin (fun ω => d2uEps_z δ lam t₀ ε sv (Zv ω))
    ((continuous_iff_continuousAt.mpr fun z =>
      (uEps_derivs_z (z := z) hε0).2.2.continuousAt).measurable.comp hZv_pm)
    (fun ω => (hfix sv hsv _ (sq_nonneg _)).2.2.1)
  let rem : Ω → ℝ := fun ω =>
    uEps δ lam t₀ ε sv (Zw ω) - uEps δ lam t₀ ε sv (Zv ω) -
      duEps_z δ lam t₀ ε sv (Zv ω) * (Zw ω - Zv ω) -
      (1 / 2) * (d2uEps_z δ lam t₀ ε sv (Zv ω) * (Zw ω - Zv ω) ^ 2)
  have hrem_int : IntegrableOn rem E P :=
    ((htermZ_int.sub hi_d1).sub (hi_d2.const_mul (1 / 2)))
  have hrem_bd : ∀ ω, |rem ω| ≤ Cfix * |Zw ω - Zv ω| ^ 3 := fun ω => by
    have := second_order_taylor
      (fun z => (uEps_derivs_z (δ := δ) (lam := lam) (t₀ := t₀) (s := sv) hε0).1)
      (fun z => (uEps_derivs_z (δ := δ) (lam := lam) (t₀ := t₀) (s := sv) hε0).2.1)
      (fun z => (uEps_derivs_z (δ := δ) (lam := lam) (t₀ := t₀) (s := sv) hε0).2.2)
      hCfix.le (fun z hz => (hfix sv hsv z hz).2.2.2) (sq_nonneg (R ω rv)) (sq_nonneg (R ω rw'))
    simpa only [rem, mul_assoc] using this
  have hlin_split : ∫ ω in E, (uEps δ lam t₀ ε sv (Zw ω) -
      uEps δ lam t₀ ε sv (Zv ω)) ∂P =
      (∫ ω in E, rem ω ∂P) +
      η * (∫ ω in E, (δ * duEps_z δ lam t₀ ε sv (Zv ω) +
        2 * Zv ω * d2uEps_z δ lam t₀ ε sv (Zv ω)) ∂P) +
      (1 / 2) * δ * (δ + 2) * η ^ 2 *
        ∫ ω in E, d2uEps_z δ lam t₀ ε sv (Zv ω) ∂P := by
    have heq_u : ∫ ω in E, (uEps δ lam t₀ ε sv (Zw ω) -
        uEps δ lam t₀ ε sv (Zv ω)) ∂P =
        (∫ ω in E, rem ω ∂P) +
        (∫ ω in E, duEps_z δ lam t₀ ε sv (Zv ω) * (Zw ω - Zv ω) ∂P) +
        (1 / 2) * ∫ ω in E, d2uEps_z δ lam t₀ ε sv (Zv ω) * (Zw ω - Zv ω) ^ 2 ∂P := by
      have : ∫ ω in E, rem ω ∂P =
          (∫ ω in E, (uEps δ lam t₀ ε sv (Zw ω) - uEps δ lam t₀ ε sv (Zv ω)) ∂P) -
          (∫ ω in E, duEps_z δ lam t₀ ε sv (Zv ω) * (Zw ω - Zv ω) ∂P) -
          (1 / 2) * ∫ ω in E, d2uEps_z δ lam t₀ ε sv (Zv ω) * (Zw ω - Zv ω) ^ 2 ∂P := by
        have h1 : ∫ ω in E, rem ω ∂P =
            (∫ ω in E, (uEps δ lam t₀ ε sv (Zw ω) -
              uEps δ lam t₀ ε sv (Zv ω) -
              duEps_z δ lam t₀ ε sv (Zv ω) * (Zw ω - Zv ω)) ∂P) -
            ∫ ω in E, (1 / 2 : ℝ) *
              (d2uEps_z δ lam t₀ ε sv (Zv ω) * (Zw ω - Zv ω) ^ 2) ∂P :=
          integral_sub (htermZ_int.sub hi_d1) (hi_d2.const_mul (1 / 2))
        have h2 : ∫ ω in E, (uEps δ lam t₀ ε sv (Zw ω) -
            uEps δ lam t₀ ε sv (Zv ω) -
            duEps_z δ lam t₀ ε sv (Zv ω) * (Zw ω - Zv ω)) ∂P =
            (∫ ω in E, (uEps δ lam t₀ ε sv (Zw ω) -
              uEps δ lam t₀ ε sv (Zv ω)) ∂P) -
            ∫ ω in E, duEps_z δ lam t₀ ε sv (Zv ω) * (Zw ω - Zv ω) ∂P :=
          integral_sub htermZ_int hi_d1
        have h3 : ∫ ω in E, (1 / 2 : ℝ) *
            (d2uEps_z δ lam t₀ ε sv (Zv ω) * (Zw ω - Zv ω) ^ 2) ∂P =
            (1 / 2) * ∫ ω in E,
              d2uEps_z δ lam t₀ ε sv (Zv ω) * (Zw ω - Zv ω) ^ 2 ∂P :=
          integral_const_mul _ _
        rw [h1, h2, h3]
      linarith
    rw [heq_u, he_d1, he_d2]
    have hi1 : IntegrableOn (fun ω => duEps_z δ lam t₀ ε sv (Zv ω)) E P :=
      Integrable.of_bound hdz_m.aestronglyMeasurable Cfix
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact (hfix sv hsv _ (sq_nonneg _)).2.1)
    have hi2 : IntegrableOn (fun ω => d2uEps_z δ lam t₀ ε sv (Zv ω)) E P :=
      Integrable.of_bound hd2z_m.aestronglyMeasurable Cfix
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact (hfix sv hsv _ (sq_nonneg _)).2.2.1)
    have hZv1 : IntegrableOn Zv E P := by simpa using hE_int rv 1 (by omega)
    have hi2z : IntegrableOn (fun ω => Zv ω * d2uEps_z δ lam t₀ ε sv (Zv ω)) E P :=
      (hZv1.const_mul Cfix).mono'
        (((hR.1.1.2.2 rv).pow_const 2).aestronglyMeasurable.mul hd2z_m.aestronglyMeasurable)
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm Cfix]
          exact mul_le_mul_of_nonneg_left (hfix sv hsv _ (sq_nonneg _)).2.2.1 (sq_nonneg _))
    have hrew1 : ∫ ω in E, duEps_z δ lam t₀ ε sv (Zv ω) * (δ * η) ∂P =
        η * ∫ ω in E, δ * duEps_z δ lam t₀ ε sv (Zv ω) ∂P := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun hEamb fun ω _ => by ring
    have hrew2 : (1 / 2) * ∫ ω in E, d2uEps_z δ lam t₀ ε sv (Zv ω) *
        (4 * η * Zv ω + δ * (δ + 2) * η ^ 2) ∂P =
        η * (∫ ω in E, 2 * Zv ω * d2uEps_z δ lam t₀ ε sv (Zv ω) ∂P) +
        (1 / 2) * δ * (δ + 2) * η ^ 2 *
          ∫ ω in E, d2uEps_z δ lam t₀ ε sv (Zv ω) ∂P := by
      have hsp : (fun ω => d2uEps_z δ lam t₀ ε sv (Zv ω) *
          (4 * η * Zv ω + δ * (δ + 2) * η ^ 2)) =
          fun ω => (2 * η) * (2 * Zv ω * d2uEps_z δ lam t₀ ε sv (Zv ω)) +
            (δ * (δ + 2) * η ^ 2) * d2uEps_z δ lam t₀ ε sv (Zv ω) := by ext ω; ring
      have hi2z' : IntegrableOn (fun ω => 2 * Zv ω * d2uEps_z δ lam t₀ ε sv (Zv ω)) E P :=
        IntegrableOn.congr_fun (hi2z.const_mul 2) (fun ω _ => (mul_assoc 2 _ _).symm) hEamb
      rw [hsp, integral_add (hi2z'.const_mul _) (hi2.const_mul _),
          integral_const_mul, integral_const_mul]; ring
    have hadd_g : ∫ ω in E, (δ * duEps_z δ lam t₀ ε sv (Zv ω) +
        2 * Zv ω * d2uEps_z δ lam t₀ ε sv (Zv ω)) ∂P =
        (∫ ω in E, δ * duEps_z δ lam t₀ ε sv (Zv ω) ∂P) +
        ∫ ω in E, 2 * Zv ω * d2uEps_z δ lam t₀ ε sv (Zv ω) ∂P :=
      integral_add (hi1.const_mul δ)
        (IntegrableOn.congr_fun (hi2z.const_mul 2) (fun ω _ => (mul_assoc 2 _ _).symm) hEamb)
    rw [hrew1, hrew2, hadd_g]; ring
  rw [hlin_split]
  have hsimp : η⁻¹ * ((∫ ω in E, rem ω ∂P) +
      η * (∫ ω in E, (δ * duEps_z δ lam t₀ ε sv (Zv ω) +
        2 * Zv ω * d2uEps_z δ lam t₀ ε sv (Zv ω)) ∂P) +
      1 / 2 * δ * (δ + 2) * η ^ 2 * ∫ ω in E, d2uEps_z δ lam t₀ ε sv (Zv ω) ∂P) -
      (∫ ω in E, (δ * duEps_z δ lam t₀ ε sv (Zv ω) +
        2 * Zv ω * d2uEps_z δ lam t₀ ε sv (Zv ω)) ∂P) =
      (1 / 2 * (δ * (δ + 2)) * η) * (∫ ω in E, d2uEps_z δ lam t₀ ε sv (Zv ω) ∂P) +
      η⁻¹ * ∫ ω in E, rem ω ∂P := by
    have hne : η ≠ 0 := hη.ne'; field_simp; ring
  rw [hsimp]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (by positivity)]
    have hd2_le : |∫ ω in E, d2uEps_z δ lam t₀ ε sv (Zv ω) ∂P| ≤ Cfix := by
      rw [← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ ω in E, ‖d2uEps_z δ lam t₀ ε sv (Zv ω)‖ ∂P
          ≤ ∫ _ in E, Cfix ∂P := integral_mono
            (Integrable.of_bound hd2z_m.aestronglyMeasurable Cfix
              (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact (hfix sv hsv _ (sq_nonneg _)).2.2.1)).norm
            (integrable_const _).integrableOn fun ω => by
              rw [Real.norm_eq_abs]; exact (hfix sv hsv _ (sq_nonneg _)).2.2.1
        _ ≤ Cfix := by
            rw [setIntegral_const, Measure.real, smul_eq_mul]
            exact mul_le_of_le_one_left hCfix.le
              (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P) (s := E)))
    exact (mul_le_mul_of_nonneg_left hd2_le (by positivity)).trans_eq (mul_comm _ _)
  · rw [abs_mul, abs_of_pos (inv_pos.mpr hη)]
    have hcube := besq_cube_bound hδ0 hR hrvw hErv (hE_int rv) hη_eq hη
    have hd3_i : IntegrableOn (fun ω => |Zw ω - Zv ω| ^ 3) E P := by
      obtain ⟨hiW, _⟩ := besq_setIntegral_moments hδ0 hR hrvw hErv (hE_int rv)
      refine (((hiW 3 (by omega)).const_mul 4).add ((hE_int rv 3 (by omega)).const_mul 4)).mono'
        ((((hR.1.1.2.2 rw').pow_const 2).sub ((hR.1.1.2.2 rv).pow_const 2)).abs.pow_const 3).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have ha : 0 ≤ Zw ω := sq_nonneg _; have hb : 0 ≤ Zv ω := sq_nonneg _
          have : |Zw ω - Zv ω| ≤ Zw ω + Zv ω :=
            (abs_sub _ _).trans_eq (by rw [abs_of_nonneg ha, abs_of_nonneg hb])
          calc |Zw ω - Zv ω| ^ 3 ≤ (Zw ω + Zv ω) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) this 3
            _ ≤ 4 * (Zw ω) ^ 3 + 4 * (Zv ω) ^ 3 := by
                nlinarith [sq_nonneg (Zw ω - Zv ω), mul_nonneg ha hb])
    have hr_le : |∫ ω in E, rem ω ∂P| ≤ Cfix * ∫ ω in E, |Zw ω - Zv ω| ^ 3 ∂P := by
      calc |∫ ω in E, rem ω ∂P| ≤ ∫ ω in E, |rem ω| ∂P :=
            (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
        _ ≤ ∫ ω in E, Cfix * |Zw ω - Zv ω| ^ 3 ∂P :=
            integral_mono hrem_int.norm (hd3_i.const_mul Cfix) hrem_bd
        _ = Cfix * ∫ ω in E, |Zw ω - Zv ω| ^ 3 ∂P := integral_const_mul _ _
    have h32 : η⁻¹ * (Cfix * (η ^ ((3 : ℝ) / 2) *
        ((∫ ω in E, (2 * Zv ω + δ * (δ + 2) * η) ∂P) +
         (∫ ω in E, (24 * (Zv ω) ^ 2 + 12 * (δ + 2) * (δ + 4) * η * Zv ω +
           δ * (δ + 2) * (δ + 4) * (δ + 6) * η ^ 2) ∂P)))) =
        Cfix * Real.sqrt η *
        ((∫ ω in E, (2 * Zv ω + δ * (δ + 2) * η) ∂P) +
         (∫ ω in E, (24 * (Zv ω) ^ 2 + 12 * (δ + 2) * (δ + 4) * η * Zv ω +
           δ * (δ + 2) * (δ + 4) * (δ + 6) * η ^ 2) ∂P)) := by
      have : η ^ ((3 : ℝ) / 2) = η * Real.sqrt η := by
        rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by ring,
            Real.rpow_add hη, Real.rpow_one]
      rw [this]; field_simp
    obtain ⟨hu1, hu2⟩ := hZ_unif rv hrv_h
    have hZv1 : IntegrableOn Zv E P := by simpa using hE_int rv 1 (by omega)
    have hZv2 : IntegrableOn (fun ω => (Zv ω) ^ 2) E P := hE_int rv 2 (by omega)
    have hpe : (P E).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P) (s := E))
    have hb1 : ∫ ω in E, (2 * Zv ω + δ * (δ + 2) * η) ∂P ≤
        2 * (K ^ 2 + δ * (h : ℝ)) + δ * (δ + 2) * η := by
      rw [integral_add (hZv1.const_mul 2) (integrable_const _).integrableOn, integral_const_mul,
          setIntegral_const, Measure.real, smul_eq_mul]
      nlinarith [mul_le_of_le_one_left (show 0 ≤ δ * (δ + 2) * η by positivity) hpe]
    have hb2 : ∫ ω in E, (24 * (Zv ω) ^ 2 + 12 * (δ + 2) * (δ + 4) * η * Zv ω +
        δ * (δ + 2) * (δ + 4) * (δ + 6) * η ^ 2) ∂P ≤
        24 * (K ^ 4 + (2 * δ + 4) * (h : ℝ) * K ^ 2 + δ * (δ + 2) * (h : ℝ) ^ 2) +
          12 * (δ + 2) * (δ + 4) * η * (K ^ 2 + δ * (h : ℝ)) +
          δ * (δ + 2) * (δ + 4) * (δ + 6) * η ^ 2 := by
      have hi_a : IntegrableOn (fun ω => 24 * (Zv ω) ^ 2) E P := hZv2.const_mul 24
      have hi_b : IntegrableOn (fun ω => 12 * (δ + 2) * (δ + 4) * η * Zv ω) E P :=
        hZv1.const_mul _
      have hi_c : IntegrableOn (fun _ : Ω => δ * (δ + 2) * (δ + 4) * (δ + 6) * η ^ 2) E P :=
        (integrable_const _).integrableOn
      have hi_ab : IntegrableOn
          (fun ω => 24 * (Zv ω) ^ 2 + 12 * (δ + 2) * (δ + 4) * η * Zv ω) E P := hi_a.add hi_b
      have hsp_i : ∫ ω in E, (24 * (Zv ω) ^ 2 + 12 * (δ + 2) * (δ + 4) * η * Zv ω +
          δ * (δ + 2) * (δ + 4) * (δ + 6) * η ^ 2) ∂P =
          24 * (∫ ω in E, (Zv ω) ^ 2 ∂P) +
            12 * (δ + 2) * (δ + 4) * η * (∫ ω in E, Zv ω ∂P) +
            (P E).toReal * (δ * (δ + 2) * (δ + 4) * (δ + 6) * η ^ 2) := by
        rw [integral_add hi_ab hi_c, integral_add hi_a hi_b,
            integral_const_mul, integral_const_mul, setIntegral_const, Measure.real, smul_eq_mul]
      rw [hsp_i]
      have hc_le : (P E).toReal * (δ * (δ + 2) * (δ + 4) * (δ + 6) * η ^ 2) ≤
          δ * (δ + 2) * (δ + 4) * (δ + 6) * η ^ 2 :=
        mul_le_of_le_one_left (by positivity) hpe
      have hm_le : 12 * (δ + 2) * (δ + 4) * η * ∫ ω in E, Zv ω ∂P ≤
          12 * (δ + 2) * (δ + 4) * η * (K ^ 2 + δ * (h : ℝ)) :=
        mul_le_mul_of_nonneg_left hu1 (by positivity)
      linarith
    calc η⁻¹ * |∫ ω in E, rem ω ∂P|
        ≤ η⁻¹ * (Cfix * (η ^ ((3 : ℝ) / 2) * _)) :=
          mul_le_mul_of_nonneg_left
            (hr_le.trans (mul_le_mul_of_nonneg_left hcube hCfix.le)) (inv_nonneg.mpr hη.le)
      _ = Cfix * Real.sqrt η * _ := h32
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (by positivity)

/-- Time-difference quotient convergence for `bessel_dynkin_martingale`. -/
lemma bessel_dynkin_s_tendsto {Ω : Type u} [MeasurableSpace Ω] {δ : ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → ℝ≥0 → ℝ}
    (hR : IsBesselProcess δ P R) {lam ε Cfix v : ℝ} (hlam : 0 < lam)
    {t₀ s h r₁ r₂ : ℝ≥0} (hsh : s + h ≤ t₀) (hr2h : r₂ ≤ h)
    (hv : v ∈ Ico (r₁ : ℝ) (r₂ : ℝ)) (hsv : (s : ℝ) + v ≤ t₀)
    {E : Set Ω}
    (hu_c : ContinuousOn (fun p : ℝ × ℝ => uEps δ lam (t₀ : ℝ) ε p.1 p.2) (Iic (t₀ : ℝ) ×ˢ univ))
    (hds_c : ContinuousOn (fun p : ℝ × ℝ => duEps_s δ lam (t₀ : ℝ) ε p.1 p.2)
      (Iic (t₀ : ℝ) ×ˢ univ))
    (hfix : ∀ s' ≤ (t₀ : ℝ), ∀ z ≥ 0,
      |duEps_s δ lam (t₀ : ℝ) ε s' z| ≤ Cfix ∧ |duEps_z δ lam (t₀ : ℝ) ε s' z| ≤ Cfix ∧
        |d2uEps_z δ lam (t₀ : ℝ) ε s' z| ≤ Cfix ∧ |d3uEps_z δ lam (t₀ : ℝ) ε s' z| ≤ Cfix) :
    Tendsto (fun w : ℝ => ∫ ω in E,
      |(w - v)⁻¹ * (uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + w) ((R ω (Real.toNNReal w)) ^ 2) -
          uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω (Real.toNNReal w)) ^ 2)) -
        duEps_s δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω (Real.toNNReal v)) ^ 2)| ∂P)
      (𝓝[Ioi v] v) (𝓝 0) := by
  set rv : ℝ≥0 := Real.toNNReal v
  -- Pass along any sequence w_n → v⁺ via MVT + DCT (dominated by 2 * Cfix)
  refine tendsto_iff_seq_tendsto.mpr fun wn hwn => ?_
  have hwn_gt : ∀ᶠ n in atTop, v < wn n ∧ wn n < r₂ :=
    (hwn.eventually self_mem_nhdsWithin).and
      (hwn.eventually (nhdsWithin_le_nhds (gt_mem_nhds hv.2)))
  have hwn_v : Tendsto wn atTop (𝓝 v) := hwn.mono_right nhdsWithin_le_nhds
  rw [show (0 : ℝ) = ∫ _ : Ω in E, (0 : ℝ) ∂P by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * Cfix)
    (by filter_upwards [hwn_gt] with n ⟨h1, h2⟩
        have hsw : (s : ℝ) + wn n ≤ t₀ := by
          have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
          linarith [show (r₂ : ℝ) ≤ h from hr2h]
        have hc1 : Continuous (fun z => uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + wn n) z) :=
          hu_c.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hsw, trivial⟩
        have hc2 : Continuous (fun z => uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) z) :=
          hu_c.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hsv, trivial⟩
        have hc3 : Continuous (fun z => duEps_s δ lam (t₀ : ℝ) ε ((s : ℝ) + v) z) :=
          hds_c.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hsv, trivial⟩
        exact ((((hc1.measurable.comp ((hR.1.1.2.2 _).pow_const 2)).sub
          (hc2.measurable.comp ((hR.1.1.2.2 _).pow_const 2))).const_mul _).sub
          (hc3.measurable.comp ((hR.1.1.2.2 rv).pow_const 2))).abs.aestronglyMeasurable)
    (by filter_upwards [hwn_gt] with n ⟨h1, h2⟩
        refine ae_of_all _ fun ω => ?_
        have hsw : (s : ℝ) + wn n ≤ t₀ := by
          have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
          linarith [show (r₂ : ℝ) ≤ h from hr2h]
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun q => uEps δ lam (t₀ : ℝ) ε q ((R ω (Real.toNNReal (wn n))) ^ 2))
          (fun q hq => (uEps_deriv_s (by linarith [harmA_ge_one hlam (hq.2.trans hsw)])).hasDerivWithinAt)
          (fun q hq => by
            rw [Real.norm_eq_abs]; exact (hfix q (hq.2.trans hsw) _ (sq_nonneg _)).1)
          (convex_Icc ((s : ℝ) + v) ((s : ℝ) + wn n))
          (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
        simp only [Real.norm_eq_abs, abs_of_pos (show 0 < (s : ℝ) + wn n - ((s : ℝ) + v) by linarith)]
          at hmvt
        have hq_le : |(wn n - v)⁻¹ *
            (uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + wn n) ((R ω (Real.toNNReal (wn n))) ^ 2) -
              uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω (Real.toNNReal (wn n))) ^ 2))| ≤ Cfix := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr (sub_pos.mpr h1)), inv_mul_le_iff₀ (sub_pos.mpr h1)]
          linarith
        rw [Real.norm_eq_abs, abs_abs, two_mul]
        exact (abs_sub _ _).trans
          (add_le_add hq_le (hfix ((s : ℝ) + v) hsv ((R ω rv) ^ 2) (sq_nonneg _)).1))
    (integrable_const _).integrableOn
    (ae_of_all _ fun ω => by
      -- By MVT, for each n there is ξ_n ∈ [s+v, s+wn n] with diff quotient = duEps_s ξ_n (R_{wn n}^2) → duEps_s (s+v) (R_v^2)
      refine Metric.tendsto_nhds.mpr fun ρ hρ => ?_
      have hcont_at := (hds_c.continuousWithinAt (x := ((s : ℝ) + v, (R ω rv) ^ 2))
        ⟨hsv, trivial⟩)
      rcases Metric.continuousWithinAt_iff.mp hcont_at ρ hρ with ⟨γ, hγ, hball⟩
      have hnn_t : Tendsto (fun n => Real.toNNReal (wn n)) atTop (𝓝 rv) :=
        (continuous_real_toNNReal.tendsto v).comp hwn_v
      have hz_t : Tendsto (fun n => (R ω (Real.toNNReal (wn n))) ^ 2) atTop (𝓝 ((R ω rv) ^ 2)) :=
        (((hR.1.1.1 ω).tendsto rv).comp hnn_t).pow 2
      filter_upwards [hwn_gt, Metric.tendsto_nhds.mp hwn_v γ hγ,
        Metric.tendsto_nhds.mp hz_t γ hγ] with n ⟨h1, h2⟩ hd1 hd2
      have hsw : (s : ℝ) + wn n ≤ t₀ := by
        have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
        linarith [show (r₂ : ℝ) ≤ h from hr2h]
      obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope
        (fun q => uEps δ lam (t₀ : ℝ) ε q ((R ω (Real.toNNReal (wn n))) ^ 2))
        (fun q => duEps_s δ lam (t₀ : ℝ) ε q ((R ω (Real.toNNReal (wn n))) ^ 2))
        (by linarith : (s : ℝ) + v < (s : ℝ) + wn n)
        (fun q hq => (uEps_deriv_s (by linarith [harmA_ge_one hlam (hq.2.trans hsw)])).continuousAt.continuousWithinAt)
        (fun q hq => uEps_deriv_s (by linarith [harmA_ge_one hlam (hq.2.le.trans hsw)]))
      have hslope : (wn n - v)⁻¹ *
          (uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + wn n) ((R ω (Real.toNNReal (wn n))) ^ 2) -
            uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω (Real.toNNReal (wn n))) ^ 2)) =
          duEps_s δ lam (t₀ : ℝ) ε ξ ((R ω (Real.toNNReal (wn n))) ^ 2) := by
        rw [hmv, div_eq_inv_mul]; congr 1; ring
      rw [hslope, Real.dist_eq, sub_zero, abs_abs]
      have hdist : dist (ξ, (R ω (Real.toNNReal (wn n))) ^ 2) ((s : ℝ) + v, (R ω rv) ^ 2) < γ := by
        rw [Prod.dist_eq]; refine max_lt ?_ hd2; dsimp only
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h1)] at hd1
        have hlt1 : ξ - ((s : ℝ) + v) < (s : ℝ) + wn n - ((s : ℝ) + v) :=
          sub_lt_sub_right hξ.2 ((s : ℝ) + v)
        have heq1 : (s : ℝ) + wn n - ((s : ℝ) + v) = wn n - v := by ring
        exact (heq1 ▸ hlt1).trans hd1
      have hb := hball (show (ξ, (R ω (Real.toNNReal (wn n))) ^ 2) ∈ Iic (t₀ : ℝ) ×ˢ univ from
        ⟨hξ.2.le.trans hsw, trivial⟩) hdist
      rwa [Real.dist_eq] at hb)

/-- Kolmogorov/Dynkin martingale identity for `uEps` on any `IsBesselProcess δ P R`. -/
lemma bessel_dynkin_martingale {Ω : Type u} [MeasurableSpace Ω] {δ : ℝ} (hδ0 : 0 < δ)
    (hδ2 : δ < 2) {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → ℝ≥0 → ℝ}
    (hR : IsBesselProcess δ P R) {lam ε : ℝ} (hlam : 0 < lam) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {t₀ s h r₁ r₂ : ℝ≥0} (hsh : s + h ≤ t₀) (hr12 : r₁ ≤ r₂) (hr2h : r₂ ≤ h)
    {E : Set Ω} (hE : MeasurableSet[pastSigma R r₁] E) {K : ℝ} (hK : 0 < K)
    (hEK : ∀ ω ∈ E, R ω 0 ≤ K) :
    ∫ ω in E, (uEps δ lam (t₀ : ℝ) ε ((s + r₂ : ℝ≥0) : ℝ) ((R ω r₂) ^ 2) -
      ∫ v in (r₁ : ℝ)..(r₂ : ℝ),
        genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω (Real.toNNReal v)) ^ 2)) ∂P =
    ∫ ω in E, uEps δ lam (t₀ : ℝ) ε ((s + r₁ : ℝ≥0) : ℝ) ((R ω r₁) ^ 2) ∂P := by
  have hEamb : MeasurableSet E := pastSigma_le hR.1.1 r₁ E hE
  obtain ⟨hu_c, hds_c, hgen_c⟩ :=
    continuous_uEps_and_gen (δ := δ) (lam := lam) (t₀ := (t₀ : ℝ)) (ε := ε) hlam hε0
  obtain ⟨Cfix, hCfix, hfix⟩ :=
    uEps_fixed_eps_bounds (δ := δ) (lam := lam) (t₀ := (t₀ : ℝ)) (ε := ε) hδ0 hlam hε0
  -- Bounded start implies all moments k ≤ 4 are integrable at every r ≥ 0
  let BK : Set Ω := {ω | R ω 0 ≤ K}
  have hBK : MeasurableSet[pastSigma R 0] BK := comap_le_pastSigma R le_rfl _ ⟨Iic K, measurableSet_Iic, rfl⟩
  have hBK_int0 : ∀ k ≤ 4, IntegrableOn (fun ω => ((R ω 0) ^ 2) ^ k) BK P := fun k _ =>
    Integrable.of_bound (((hR.1.1.2.2 0).pow_const 2 |>.pow_const k).aestronglyMeasurable)
      ((K ^ 2) ^ k) (by
        filter_upwards [ae_restrict_mem (pastSigma_le hR.1.1 0 BK hBK)] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg _) _)]
        exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (hR.1.1.2.1 ω 0) hω 2) k)
  have hE_int : ∀ r : ℝ≥0, ∀ k ≤ 4, IntegrableOn (fun ω => ((R ω r) ^ 2) ^ k) E P := fun r k hk =>
    ((besq_setIntegral_moments hδ0 hR zero_le hBK hBK_int0).1 k hk).mono_set hEK
  -- Also uniform bound on E[Z_r] and E[Z_r^2] on E for r ∈ [r₁, r₂]
  have hZ_unif : ∀ r : ℝ≥0, r ≤ h →
      (∫ ω in E, (R ω r) ^ 2 ∂P ≤ K ^ 2 + δ * (h : ℝ)) ∧
      (∫ ω in E, ((R ω r) ^ 2) ^ 2 ∂P ≤
        K ^ 4 + (2 * δ + 4) * (h : ℝ) * K ^ 2 + δ * (δ + 2) * (h : ℝ) ^ 2) := by
    intro r hrh
    have hmom := (besq_setIntegral_moments hδ0 hR (zero_le (a := r)) hBK hBK_int0).2
    have hrle : (r : ℝ) ≤ h := hrh
    refine ⟨?_, ?_⟩
    · calc ∫ ω in E, (R ω r) ^ 2 ∂P
          ≤ ∫ ω in BK, (R ω r) ^ 2 ∂P :=
            setIntegral_mono_set
              (by simpa using (besq_setIntegral_moments hδ0 hR zero_le hBK hBK_int0).1 1 (by omega))
              (ae_of_all _ fun ω => sq_nonneg _) (LE.le.eventuallyLE hEK)
        _ = ∫ ω in BK, besqMom δ ((r : ℝ) - (0 : ℝ≥0)) ((R ω 0) ^ 2) 1 ∂P := by simpa using hmom 1
        _ ≤ ∫ _ in BK, (K ^ 2 + δ * (h : ℝ)) ∂P := by
            refine setIntegral_mono_on
              ((by simpa using hBK_int0 1 (by omega) : IntegrableOn (fun ω => (R ω 0) ^ 2) BK P).add
                (integrable_const _).integrableOn) (integrable_const _).integrableOn (pastSigma_le hR.1.1 0 BK hBK) fun ω hω => ?_
            simp only [besqMom, NNReal.coe_zero, sub_zero]
            have : (R ω 0) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (hR.1.1.2.1 ω 0) hω 2
            nlinarith
        _ ≤ K ^ 2 + δ * (h : ℝ) := by
            rw [setIntegral_const, Measure.real, smul_eq_mul]
            exact mul_le_of_le_one_left (by positivity)
              (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one |> fun h1 => by simpa using h1)
    · calc ∫ ω in E, ((R ω r) ^ 2) ^ 2 ∂P
          ≤ ∫ ω in BK, ((R ω r) ^ 2) ^ 2 ∂P :=
            setIntegral_mono_set
              ((besq_setIntegral_moments hδ0 hR zero_le hBK hBK_int0).1 2 (by omega))
              (ae_of_all _ fun ω => by positivity) (LE.le.eventuallyLE hEK)
        _ = ∫ ω in BK, besqMom δ ((r : ℝ) - (0 : ℝ≥0)) ((R ω 0) ^ 2) 2 ∂P := hmom 2
        _ ≤ ∫ _ in BK, (K ^ 4 + (2 * δ + 4) * (h : ℝ) * K ^ 2 + δ * (δ + 2) * (h : ℝ) ^ 2) ∂P := by
            refine setIntegral_mono_on
              (((hBK_int0 2 (by omega)).add ((by simpa using hBK_int0 1 (by omega) :
                IntegrableOn (fun ω => (R ω 0) ^ 2) BK P).const_mul _)).add (integrable_const _).integrableOn)
              (integrable_const _).integrableOn (pastSigma_le hR.1.1 0 BK hBK) fun ω hω => ?_
            simp only [besqMom, NNReal.coe_zero, sub_zero]
            have hz1 : (R ω 0) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (hR.1.1.2.1 ω 0) hω 2
            have hz2 : ((R ω 0) ^ 2) ^ 2 ≤ K ^ 4 := by
              calc ((R ω 0) ^ 2) ^ 2 ≤ (K ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hz1 2
                _ = K ^ 4 := by ring
            have hr0 : 0 ≤ (r : ℝ) := NNReal.coe_nonneg r
            have hmid : (2 * δ + 4) * (r : ℝ) * (R ω 0) ^ 2 ≤ (2 * δ + 4) * (h : ℝ) * K ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrle (by positivity)) hz1 (sq_nonneg _)
                (by positivity)
            have hhi : δ * (δ + 2) * (r : ℝ) ^ 2 ≤ δ * (δ + 2) * (h : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrle 2) (by positivity)
            linarith
        _ ≤ K ^ 4 + (2 * δ + 4) * (h : ℝ) * K ^ 2 + δ * (δ + 2) * (h : ℝ) ^ 2 := by
            rw [setIntegral_const, Measure.real, smul_eq_mul]
            exact mul_le_of_le_one_left (by positivity)
              (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P) (s := BK)))
  let φ : ℝ → ℝ := fun v =>
    ∫ ω in E, uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω (Real.toNNReal v)) ^ 2) ∂P
  let ψ : ℝ → ℝ := fun v =>
    ∫ ω in E, genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω (Real.toNNReal v)) ^ 2) ∂P
  have hu_int : ∀ v ∈ Icc (r₁ : ℝ) (r₂ : ℝ),
      IntegrableOn (fun ω => uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω (Real.toNNReal v)) ^ 2)) E P := by
    intro v hv
    have hsv : (s : ℝ) + v ≤ t₀ := by
      have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
      have : (r₂ : ℝ) ≤ h := hr2h
      linarith [hv.2]
    have hc : Continuous (fun z : ℝ => uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) z) :=
      hu_c.comp_continuous (continuous_const.prodMk continuous_id) fun z => ⟨hsv, trivial⟩
    exact Integrable.of_bound
      (hc.measurable.comp ((hR.1.1.2.2 _).pow_const 2)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        have hb := uEps_bounds (ε := ε) hδ0 hlam hsv (sq_nonneg (R ω (Real.toNNReal v)))
        exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg hb.1).trans_le hb.2))
  have hgen_int : ∀ v ∈ Icc (r₁ : ℝ) (r₂ : ℝ),
      IntegrableOn (fun ω => genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω (Real.toNNReal v)) ^ 2))
        E P := by
    intro v hv
    have hsv : (s : ℝ) + v ≤ t₀ := by
      have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
      have : (r₂ : ℝ) ≤ h := hr2h
      linarith [hv.2]
    have hc : Continuous (fun z : ℝ => genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) z) :=
      cont_genUEps_comp hgen_c continuous_const continuous_id fun _ => hsv
    exact Integrable.of_bound
      (hc.measurable.comp ((hR.1.1.2.2 _).pow_const 2)).aestronglyMeasurable (genBoundConst δ lam)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        exact genUEps_uniform_bound hδ0 hδ2 hlam hε0 hε1 hsv (sq_nonneg _))
  -- Continuity of φ and ψ on [r₁, r₂] via DCT
  have hφ_cont : ContinuousOn φ (Icc (r₁ : ℝ) (r₂ : ℝ)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_seqContinuous.mpr fun seq p hseq => ?_
    have hv_t : Tendsto (fun n => (seq n : ℝ)) atTop (𝓝 (p : ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hseq
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hu_int _ (seq n).2).aestronglyMeasurable) (integrable_const _).integrableOn
      (fun n => ae_of_all _ fun ω => by
        have hsv : (s : ℝ) + (seq n : ℝ) ≤ t₀ := by
          have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
          linarith [(seq n).2.2, show (r₂ : ℝ) ≤ h from hr2h]
        have hb := uEps_bounds (ε := ε) hδ0 hlam hsv (sq_nonneg (R ω (Real.toNNReal (seq n : ℝ))))
        exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg hb.1).trans_le hb.2))
      (ae_of_all _ fun ω => ?_)
    have hsv0 : (s : ℝ) + (p : ℝ) ≤ t₀ := by
      have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
      linarith [p.2.2, show (r₂ : ℝ) ≤ h from hr2h]
    exact tendsto_Iic_prod (F := fun q : ℝ × ℝ => uEps δ lam (t₀ : ℝ) ε q.1 q.2)
      hu_c hsv0 (hv_t.const_add (s : ℝ))
      (((hR.1.1.1 ω).continuousAt.tendsto.comp
        (continuous_real_toNNReal.continuousAt.tendsto.comp hv_t)).pow 2)
      fun n => by
        have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
        linarith [(seq n).2.2, show (r₂ : ℝ) ≤ h from hr2h]
  have hψ_cont : ContinuousOn ψ (Icc (r₁ : ℝ) (r₂ : ℝ)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_seqContinuous.mpr fun seq p hseq => ?_
    have hv_t : Tendsto (fun n => (seq n : ℝ)) atTop (𝓝 (p : ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hseq
    refine tendsto_integral_of_dominated_convergence (fun _ => genBoundConst δ lam)
      (fun n => (hgen_int _ (seq n).2).aestronglyMeasurable) (integrable_const _).integrableOn
      (fun n => ae_of_all _ fun ω => by
        have hsv : (s : ℝ) + (seq n : ℝ) ≤ t₀ := by
          have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
          linarith [(seq n).2.2, show (r₂ : ℝ) ≤ h from hr2h]
        rw [Real.norm_eq_abs]
        exact genUEps_uniform_bound hδ0 hδ2 hlam hε0 hε1 hsv (sq_nonneg _))
      (ae_of_all _ fun ω => ?_)
    have hsv0 : (s : ℝ) + (p : ℝ) ≤ t₀ := by
      have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
      linarith [p.2.2, show (r₂ : ℝ) ≤ h from hr2h]
    exact tendsto_Iic_prod (F := fun q : ℝ × ℝ => genUEps δ lam (t₀ : ℝ) ε q.1 q.2)
      hgen_c hsv0 (hv_t.const_add (s : ℝ))
      (((hR.1.1.1 ω).continuousAt.tendsto.comp
        (continuous_real_toNNReal.continuousAt.tendsto.comp hv_t)).pow 2)
      fun n => by
        have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
        linarith [(seq n).2.2, show (r₂ : ℝ) ≤ h from hr2h]
  -- Right derivative of φ equals ψ on [r₁, r₂)
  have hφ_rderiv : ∀ v ∈ Ico (r₁ : ℝ) (r₂ : ℝ), HasDerivWithinAt φ (ψ v) (Ici v) v := by
    intro v hv
    have hv0 : 0 ≤ v := (NNReal.coe_nonneg r₁).trans hv.1
    set rv : ℝ≥0 := Real.toNNReal v
    have hrv_coe : (rv : ℝ) = v := Real.coe_toNNReal v hv0
    have hr₁_rv : r₁ ≤ rv := by change (r₁ : ℝ) ≤ (rv : ℝ); rw [hrv_coe]; exact hv.1
    have hrv_h : rv ≤ h := by
      change (rv : ℝ) ≤ (h : ℝ); rw [hrv_coe]; exact hv.2.le.trans hr2h
    have hErv : MeasurableSet[pastSigma R rv] E := pastSigma_mono R hr₁_rv E hE
    have hsv : (s : ℝ) + v ≤ t₀ := by
      have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
      linarith [hv.2, show (r₂ : ℝ) ≤ h from hr2h]
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hsl : Tendsto (fun w : ℝ => (w - v)⁻¹ * (φ w - φ v))
        (𝓝[Ioi v] v) (𝓝 (ψ v)) := by
      have hsplit : ∀ᶠ w in 𝓝[Ioi v] v,
          |(w - v)⁻¹ * (φ w - φ v) - ψ v| ≤
            (∫ ω in E,
              |(w - v)⁻¹ * (uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + w) ((R ω (Real.toNNReal w)) ^ 2) -
                  uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω (Real.toNNReal w)) ^ 2)) -
                duEps_s δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω rv) ^ 2)| ∂P) +
            Cfix * (1 / 2 * (δ * (δ + 2)) * (w - v)) +
            Cfix * Real.sqrt (w - v) * (
              (2 * (K ^ 2 + δ * (h : ℝ)) + δ * (δ + 2) * (w - v)) +
              (24 * (K ^ 4 + (2 * δ + 4) * (h : ℝ) * K ^ 2 + δ * (δ + 2) * (h : ℝ) ^ 2) +
                12 * (δ + 2) * (δ + 4) * (w - v) * (K ^ 2 + δ * (h : ℝ)) +
                δ * (δ + 2) * (δ + 4) * (δ + 6) * (w - v) ^ 2)) := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hv.2)] with w hw1 hw2
        simp only [mem_Ioi] at hw1
        set η : ℝ := w - v
        have hη : 0 < η := sub_pos.mpr hw1
        have hw0 : 0 ≤ w := hv0.trans hw1.le
        set rw' : ℝ≥0 := Real.toNNReal w
        have hrw_coe : (rw' : ℝ) = w := Real.coe_toNNReal w hw0
        have hrvw : rv ≤ rw' := by change (rv : ℝ) ≤ (rw' : ℝ); rw [hrv_coe, hrw_coe]; exact hw1.le
        have hη_eq : η = (rw' : ℝ) - (rv : ℝ) := by rw [hrw_coe, hrv_coe]
        have hsw : (s : ℝ) + w ≤ t₀ := by
          have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
          linarith [show (r₂ : ℝ) ≤ h from hr2h]
        have hw_mem : w ∈ Icc (r₁ : ℝ) (r₂ : ℝ) := ⟨hv.1.trans hw1.le, hw2.le⟩
        have hv_mem : v ∈ Icc (r₁ : ℝ) (r₂ : ℝ) := ⟨hv.1, hv.2.le⟩
        set Zv : Ω → ℝ := fun ω => (R ω rv) ^ 2
        set Zw : Ω → ℝ := fun ω => (R ω rw') ^ 2
        set sv : ℝ := (s : ℝ) + v
        set sw : ℝ := (s : ℝ) + w
        -- Split φ w - φ v = termS + termZ
        have htermS_int : IntegrableOn
            (fun ω => uEps δ lam (t₀ : ℝ) ε sw (Zw ω) - uEps δ lam (t₀ : ℝ) ε sv (Zw ω)) E P := by
          have hc : Continuous (fun z : ℝ => uEps δ lam (t₀ : ℝ) ε sv z) :=
            hu_c.comp_continuous (continuous_const.prodMk continuous_id) fun z => ⟨hsv, trivial⟩
          exact (hu_int w hw_mem).sub (Integrable.of_bound
            (hc.measurable.comp ((hR.1.1.2.2 rw').pow_const 2)).aestronglyMeasurable 1
            (ae_of_all _ fun ω => by
              have hb := uEps_bounds (ε := ε) hδ0 hlam hsv (sq_nonneg (R ω rw'))
              exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg hb.1).trans_le hb.2)))
        have htermZ_int : IntegrableOn
            (fun ω => uEps δ lam (t₀ : ℝ) ε sv (Zw ω) - uEps δ lam (t₀ : ℝ) ε sv (Zv ω)) E P := by
          have hc : Continuous (fun z : ℝ => uEps δ lam (t₀ : ℝ) ε sv z) :=
            hu_c.comp_continuous (continuous_const.prodMk continuous_id) fun z => ⟨hsv, trivial⟩
          exact (Integrable.of_bound
            (hc.measurable.comp ((hR.1.1.2.2 rw').pow_const 2)).aestronglyMeasurable 1
            (ae_of_all _ fun ω => by
              have hb := uEps_bounds (ε := ε) hδ0 hlam hsv (sq_nonneg (R ω rw'))
              exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg hb.1).trans_le hb.2))).sub (hu_int v hv_mem)
        have hds_int : IntegrableOn (fun ω => duEps_s δ lam (t₀ : ℝ) ε sv (Zv ω)) E P := by
          have hc : Continuous (fun z : ℝ => duEps_s δ lam (t₀ : ℝ) ε sv z) :=
            hds_c.comp_continuous (continuous_const.prodMk continuous_id) fun z => ⟨hsv, trivial⟩
          exact Integrable.of_bound
            (hc.measurable.comp ((hR.1.1.2.2 rv).pow_const 2)).aestronglyMeasurable Cfix
            (ae_of_all _ fun ω => by
              rw [Real.norm_eq_abs]; exact (hfix sv hsv _ (sq_nonneg _)).1)
        have hdz_m : Measurable (fun ω => duEps_z δ lam (t₀ : ℝ) ε sv (Zv ω)) := by
          have hc : Continuous (duEps_z δ lam (t₀ : ℝ) ε sv) :=
            continuous_iff_continuousAt.mpr fun z => (uEps_derivs_z (z := z) hε0).2.1.continuousAt
          exact hc.measurable.comp ((hR.1.1.2.2 rv).pow_const 2)
        have hd2z_m : Measurable (fun ω => d2uEps_z δ lam (t₀ : ℝ) ε sv (Zv ω)) := by
          have hc : Continuous (d2uEps_z δ lam (t₀ : ℝ) ε sv) :=
            continuous_iff_continuousAt.mpr fun z => (uEps_derivs_z (z := z) hε0).2.2.continuousAt
          exact hc.measurable.comp ((hR.1.1.2.2 rv).pow_const 2)
        have hgenZ_int : IntegrableOn
            (fun ω => δ * duEps_z δ lam (t₀ : ℝ) ε sv (Zv ω) +
              2 * Zv ω * d2uEps_z δ lam (t₀ : ℝ) ε sv (Zv ω)) E P :=
          ((hgen_int v hv_mem).sub hds_int).congr_fun
            (fun ω _ => by simp only [Pi.sub_apply, genUEps, sv, Zv, rv]; ring) hEamb
        have hdecomp : η⁻¹ * (φ w - φ v) - ψ v =
            (∫ ω in E, (η⁻¹ * (uEps δ lam (t₀ : ℝ) ε sw (Zw ω) -
              uEps δ lam (t₀ : ℝ) ε sv (Zw ω)) - duEps_s δ lam (t₀ : ℝ) ε sv (Zv ω)) ∂P) +
            (η⁻¹ * (∫ ω in E, (uEps δ lam (t₀ : ℝ) ε sv (Zw ω) -
              uEps δ lam (t₀ : ℝ) ε sv (Zv ω)) ∂P) -
              ∫ ω in E, (δ * duEps_z δ lam (t₀ : ℝ) ε sv (Zv ω) +
                2 * Zv ω * d2uEps_z δ lam (t₀ : ℝ) ε sv (Zv ω)) ∂P) := by
          have h1 : φ w - φ v =
              (∫ ω in E, (uEps δ lam (t₀ : ℝ) ε sw (Zw ω) - uEps δ lam (t₀ : ℝ) ε sv (Zw ω)) ∂P) +
              (∫ ω in E, (uEps δ lam (t₀ : ℝ) ε sv (Zw ω) - uEps δ lam (t₀ : ℝ) ε sv (Zv ω)) ∂P) := by
            rw [← integral_add htermS_int htermZ_int, ← integral_sub (hu_int w hw_mem) (hu_int v hv_mem)]
            exact setIntegral_congr_fun hEamb fun ω _ => by ring
          have h2 : ψ v = (∫ ω in E, duEps_s δ lam (t₀ : ℝ) ε sv (Zv ω) ∂P) +
              ∫ ω in E, (δ * duEps_z δ lam (t₀ : ℝ) ε sv (Zv ω) +
                2 * Zv ω * d2uEps_z δ lam (t₀ : ℝ) ε sv (Zv ω)) ∂P := by
            rw [← integral_add hds_int hgenZ_int]
            exact setIntegral_congr_fun hEamb fun ω _ => by
              simp only [genUEps, sv, Zv, rv]; ring
          rw [h1, h2, integral_sub (htermS_int.const_mul η⁻¹) hds_int, integral_const_mul]; ring
        rw [hdecomp]
        have hfirst_le : |∫ ω in E, (η⁻¹ * (uEps δ lam (t₀ : ℝ) ε sw (Zw ω) -
              uEps δ lam (t₀ : ℝ) ε sv (Zw ω)) - duEps_s δ lam (t₀ : ℝ) ε sv (Zv ω)) ∂P| ≤
            ∫ ω in E, |η⁻¹ * (uEps δ lam (t₀ : ℝ) ε sw (Zw ω) -
              uEps δ lam (t₀ : ℝ) ε sv (Zw ω)) - duEps_s δ lam (t₀ : ℝ) ε sv (Zv ω)| ∂P := by
          have hni := norm_integral_le_integral_norm (μ := P.restrict E)
            (fun ω => η⁻¹ * (uEps δ lam (t₀ : ℝ) ε sw (Zw ω) -
              uEps δ lam (t₀ : ℝ) ε sv (Zw ω)) - duEps_s δ lam (t₀ : ℝ) ε sv (Zv ω))
          simpa only [Real.norm_eq_abs] using hni
        rw [add_assoc]
        refine (abs_add_le _ _).trans (add_le_add hfirst_le ?_)
        exact bessel_dynkin_z_step hδ0 hR hε0 hsv hη hCfix hfix hrv_h hrvw hη_eq
          hEamb hErv hE_int hZ_unif htermZ_int hdz_m hd2z_m
      -- Show the upper bound tends to 0 as w → v⁺!
      have ht_first : Tendsto (fun w : ℝ => ∫ ω in E,
          |(w - v)⁻¹ * (uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + w) ((R ω (Real.toNNReal w)) ^ 2) -
              uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω (Real.toNNReal w)) ^ 2)) -
            duEps_s δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω rv) ^ 2)| ∂P)
          (𝓝[Ioi v] v) (𝓝 0) :=
        bessel_dynkin_s_tendsto hR hlam hsh hr2h hv hsv hu_c hds_c hfix
      have hdiff_t : Tendsto (fun w : ℝ => w - v) (𝓝[Ioi v] v) (𝓝 0) := by
        have hid_t : Tendsto (fun w : ℝ => w) (𝓝 v) (𝓝 v) := tendsto_id
        simpa only [sub_self] using
          (hid_t.sub (tendsto_const_nhds (x := v))).mono_left nhdsWithin_le_nhds
      have hsqrt_t : Tendsto (fun w : ℝ => Real.sqrt (w - v)) (𝓝[Ioi v] v) (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp hdiff_t
      have htot_t : Tendsto (fun w : ℝ =>
          (∫ ω in E,
            |(w - v)⁻¹ * (uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + w) ((R ω (Real.toNNReal w)) ^ 2) -
                uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω (Real.toNNReal w)) ^ 2)) -
              duEps_s δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω rv) ^ 2)| ∂P) +
          Cfix * (1 / 2 * (δ * (δ + 2)) * (w - v)) +
          Cfix * Real.sqrt (w - v) * (
            (2 * (K ^ 2 + δ * (h : ℝ)) + δ * (δ + 2) * (w - v)) +
            (24 * (K ^ 4 + (2 * δ + 4) * (h : ℝ) * K ^ 2 + δ * (δ + 2) * (h : ℝ) ^ 2) +
              12 * (δ + 2) * (δ + 4) * (w - v) * (K ^ 2 + δ * (h : ℝ)) +
              δ * (δ + 2) * (δ + 4) * (δ + 6) * (w - v) ^ 2)))
          (𝓝[Ioi v] v) (𝓝 0) := by
        have h2t : Tendsto (fun w : ℝ => Cfix * (1 / 2 * (δ * (δ + 2)) * (w - v)))
            (𝓝[Ioi v] v) (𝓝 0) := by
          simpa using (hdiff_t.const_mul (1 / 2 * (δ * (δ + 2)))).const_mul Cfix
        have hpoly : Tendsto (fun w : ℝ =>
            (2 * (K ^ 2 + δ * (h : ℝ)) + δ * (δ + 2) * (w - v)) +
            (24 * (K ^ 4 + (2 * δ + 4) * (h : ℝ) * K ^ 2 + δ * (δ + 2) * (h : ℝ) ^ 2) +
              12 * (δ + 2) * (δ + 4) * (w - v) * (K ^ 2 + δ * (h : ℝ)) +
              δ * (δ + 2) * (δ + 4) * (δ + 6) * (w - v) ^ 2)) (𝓝[Ioi v] v)
            (𝓝 ((2 * (K ^ 2 + δ * (h : ℝ)) + δ * (δ + 2) * 0) +
              (24 * (K ^ 4 + (2 * δ + 4) * (h : ℝ) * K ^ 2 + δ * (δ + 2) * (h : ℝ) ^ 2) +
                12 * (δ + 2) * (δ + 4) * 0 * (K ^ 2 + δ * (h : ℝ)) +
                δ * (δ + 2) * (δ + 4) * (δ + 6) * 0 ^ 2))) :=
          ((tendsto_const_nhds.add (hdiff_t.const_mul _)).add
            ((tendsto_const_nhds.add ((hdiff_t.const_mul _).mul_const _)).add
              ((hdiff_t.pow 2).const_mul _)))
        have h3t := (hsqrt_t.const_mul Cfix).mul hpoly
        simpa using (ht_first.add h2t).add h3t
      refine Metric.tendsto_nhds.mpr fun ρ hρ => ?_
      filter_upwards [hsplit, Metric.tendsto_nhds.mp htot_t ρ hρ] with w hsp hlt
      rw [Real.dist_eq] at hlt ⊢
      exact lt_of_le_of_lt hsp ((le_abs_self _).trans_lt (by simpa using hlt))
    have hdiff_set : Ici v \ {v} = Ioi v := by
      ext x; simp [lt_iff_le_and_ne]
    rw [hdiff_set]
    exact hsl.congr fun w => by simp [slope_def_field, div_eq_inv_mul]
  -- FTC via zero right derivative of g(v) = φ(v) - ∫_{r₁}^v ψ(u) du
  let gftc : ℝ → ℝ := fun v => φ v - ∫ u in (r₁ : ℝ)..v, ψ u
  have hg_cont : ContinuousOn gftc (Icc (r₁ : ℝ) (r₂ : ℝ)) :=
    hφ_cont.sub (continuousOn_intervalIntegral_right (NNReal.coe_le_coe.mpr hr12) hψ_cont)
  have hg_rder : ∀ v ∈ Ico (r₁ : ℝ) (r₂ : ℝ), HasDerivWithinAt gftc 0 (Ici v) v := by
    intro v hv
    have hint_d : HasDerivWithinAt (fun w => ∫ u in (r₁ : ℝ)..w, ψ u) (ψ v) (Ici v) v := by
      rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ρ hρ
      obtain ⟨γ, hγ, hball⟩ := Metric.continuousWithinAt_iff.mp
        (hψ_cont.continuousWithinAt ⟨hv.1, hv.2.le⟩) (ρ / 2) (half_pos hρ)
      refine ⟨min γ ((r₂ : ℝ) - v), lt_min hγ (sub_pos.mpr hv.2), fun w hw hdw => ?_⟩
      have hvw : v < w := lt_of_le_of_ne hw.1 (Ne.symm hw.2)
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hvw)] at hdw
      have hwr2 : w ≤ (r₂ : ℝ) := by linarith [(lt_min_iff.mp hdw).2]
      have hi_vr1 : IntervalIntegrable ψ volume (r₁ : ℝ) v :=
        (hψ_cont.mono (Icc_subset_Icc_right hv.2.le)).intervalIntegrable_of_Icc hv.1
      have hi_wv : IntervalIntegrable ψ volume v w :=
        (hψ_cont.mono (Icc_subset_Icc hv.1 hwr2)).intervalIntegrable_of_Icc hvw.le
      have hsub_i : (∫ u in (r₁ : ℝ)..w, ψ u) - (∫ u in (r₁ : ℝ)..v, ψ u) =
          ∫ u in v..w, ψ u := by
        linarith [intervalIntegral.integral_add_adjacent_intervals hi_vr1 hi_wv]
      have hdiff_i : slope (fun z => ∫ u in (r₁ : ℝ)..z, ψ u) v w - ψ v =
          (w - v)⁻¹ * ∫ u in v..w, (ψ u - ψ v) := by
        rw [slope_def_field, hsub_i,
            intervalIntegral.integral_sub hi_wv
              intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul]
        have : w - v ≠ 0 := (sub_pos.mpr hvw).ne'
        field_simp
      rw [Real.dist_eq, hdiff_i, abs_mul, abs_of_pos (inv_pos.mpr (sub_pos.mpr hvw)),
          ← Real.norm_eq_abs]
      have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (a := v) (b := w)
        (f := fun u => ψ u - ψ v) (C := ρ / 2) fun u hu => by
          rw [uIoc_of_le hvw.le] at hu
          have hdu : dist u v < γ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]; linarith [(lt_min_iff.mp hdw).1, hu.2]
          exact (hball ⟨hv.1.trans hu.1.le, hu.2.trans hwr2⟩ hdu).le
      rw [abs_of_pos (sub_pos.mpr hvw)] at hnb
      have hle : (w - v)⁻¹ * ‖∫ u in v..w, (ψ u - ψ v)‖ ≤ ρ / 2 :=
        (mul_le_mul_of_nonneg_left hnb (inv_nonneg.mpr (sub_pos.mpr hvw).le)).trans_eq
          (by have : w - v ≠ 0 := (sub_pos.mpr hvw).ne'; field_simp)
      linarith
    have hsub : HasDerivWithinAt gftc (ψ v - ψ v) (Ici v) v := (hφ_rderiv v hv).sub hint_d
    rwa [sub_self] at hsub
  have hg_eq : gftc (r₂ : ℝ) = gftc (r₁ : ℝ) :=
    eq_of_continuousOn_hasDerivWithinAt_Ici_zero (NNReal.coe_le_coe.mpr hr12) hg_cont hg_rder
  have hφ_eq : φ (r₂ : ℝ) - ∫ u in (r₁ : ℝ)..(r₂ : ℝ), ψ u = φ (r₁ : ℝ) := by
    simpa [gftc] using hg_eq
  -- Swap ∫_{r₁}^{r₂} and ∫_E via Fubini
  have hfub : ∫ u in (r₁ : ℝ)..(r₂ : ℝ), ψ u =
      ∫ ω in E, (∫ u in (r₁ : ℝ)..(r₂ : ℝ),
        genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + u) ((R ω (Real.toNNReal u)) ^ 2)) ∂P := by
    have hr12' : (r₁ : ℝ) ≤ (r₂ : ℝ) := NNReal.coe_le_coe.mpr hr12
    rw [intervalIntegral.integral_of_le hr12']
    simp only [intervalIntegral.integral_of_le hr12']
    let μu : Measure ℝ := volume.restrict (Ioc (r₁ : ℝ) (r₂ : ℝ))
    have _ : IsFiniteMeasure μu := ⟨by simp [μu]⟩
    have hm_prod : AEStronglyMeasurable
        (fun p : ℝ × Ω => genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + p.1)
          ((R p.2 (Real.toNNReal p.1)) ^ 2)) (μu.prod (P.restrict E)) := by
      let cl : ℝ → ℝ := fun u => min (r₂ : ℝ) (max (r₁ : ℝ) u)
      have hc : Continuous (fun p : ℝ × ℝ => genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl p.1) p.2) :=
        cont_genUEps_comp hgen_c
          (continuous_const.add (continuous_const.min (continuous_const.max continuous_fst)))
          continuous_snd fun p => by
            have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
            have : cl p.1 ≤ (r₂ : ℝ) := min_le_left _ _
            linarith [show (r₂ : ℝ) ≤ h from hr2h]
      have hm : Measurable (fun p : ℝ × Ω =>
          genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl p.1) ((R p.2 (Real.toNNReal p.1)) ^ 2)) :=
        meas_comp_prod (F := fun q : ℝ × ℝ => genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl q.1) q.2)
          hc measurable_fst ((measurable_joint_process hR.1.1).pow_const 2)
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μu)
        (ν := P.restrict E)).tendsto_ae.eventually (ae_restrict_mem measurableSet_Ioc)]
        with ⟨u, ω⟩ hu
      simp [cl, max_eq_right hu.1.le, min_eq_right hu.2]
    have hint_prod : Integrable
        (fun p : ℝ × Ω => genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + p.1)
          ((R p.2 (Real.toNNReal p.1)) ^ 2)) (μu.prod (P.restrict E)) :=
      Integrable.of_bound hm_prod (genBoundConst δ lam) (by
        filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μu)
          (ν := P.restrict E)).tendsto_ae.eventually (ae_restrict_mem measurableSet_Ioc)]
          with ⟨u, ω⟩ hu
        have hsu : (s : ℝ) + u ≤ t₀ := by
          have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
          linarith [hu.2, show (r₂ : ℝ) ≤ h from hr2h]
        rw [Real.norm_eq_abs]
        exact genUEps_uniform_bound hδ0 hδ2 hlam hε0 hε1 hsu (sq_nonneg _))
    exact integral_integral_swap hint_prod
  have hint_inner : IntegrableOn (fun ω => ∫ u in (r₁ : ℝ)..(r₂ : ℝ),
      genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + u) ((R ω (Real.toNNReal u)) ^ 2)) E P := by
    have hm_in : AEStronglyMeasurable (fun ω => ∫ u in Ioc (r₁ : ℝ) (r₂ : ℝ),
        genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + u) ((R ω (Real.toNNReal u)) ^ 2)) (P.restrict E) := by
      let cl : ℝ → ℝ := fun u => min (r₂ : ℝ) (max (r₁ : ℝ) u)
      have hc : Continuous (fun p : ℝ × ℝ => genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl p.1) p.2) :=
        cont_genUEps_comp hgen_c
          (continuous_const.add (continuous_const.min (continuous_const.max continuous_fst)))
          continuous_snd fun p => by
            have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
            have : cl p.1 ≤ (r₂ : ℝ) := min_le_left _ _
            linarith [show (r₂ : ℝ) ≤ h from hr2h]
      have hm : Measurable (fun p : ℝ × Ω =>
          genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl p.1) ((R p.2 (Real.toNNReal p.1)) ^ 2)) :=
        meas_comp_prod (F := fun q : ℝ × ℝ => genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl q.1) q.2)
          hc measurable_fst ((measurable_joint_process hR.1.1).pow_const 2)
      refine (hm.stronglyMeasurable.integral_prod_left'
        (μ := volume.restrict (Ioc (r₁ : ℝ) (r₂ : ℝ)))).aestronglyMeasurable.congr
        (ae_of_all _ fun ω => ?_)
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      simp [cl, max_eq_right hu.1.le, min_eq_right hu.2]
    have hcongr : (fun ω => ∫ u in (r₁ : ℝ)..(r₂ : ℝ),
        genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + u) ((R ω (Real.toNNReal u)) ^ 2)) =
        fun ω => ∫ u in Ioc (r₁ : ℝ) (r₂ : ℝ),
          genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + u) ((R ω (Real.toNNReal u)) ^ 2) :=
      funext fun _ => intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hr12)
    rw [hcongr]
    exact Integrable.of_bound hm_in (genBoundConst δ lam * ((r₂ : ℝ) - (r₁ : ℝ)))
      (ae_of_all _ fun ω => by
        refine (norm_integral_le_integral_norm _).trans ?_
        calc ∫ u in Ioc (r₁ : ℝ) (r₂ : ℝ),
              ‖genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + u) ((R ω (Real.toNNReal u)) ^ 2)‖
            ≤ ∫ _ in Ioc (r₁ : ℝ) (r₂ : ℝ), genBoundConst δ lam := by
              refine setIntegral_mono_on ?_ (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun u hu => ?_
              · have hco : ContinuousOn (fun u =>
                    ‖genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + u) ((R ω (Real.toNNReal u)) ^ 2)‖)
                    (Icc (r₁ : ℝ) (r₂ : ℝ)) :=
                  (hgen_c.comp ((continuous_const.add continuous_id).prodMk
                    (((hR.1.1.1 ω).comp continuous_real_toNNReal).pow 2)).continuousOn
                    fun u hu => ⟨show (s : ℝ) + u ≤ (t₀ : ℝ) by
                      have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
                      linarith [hu.2, show (r₂ : ℝ) ≤ h from hr2h], trivial⟩).norm
                exact hco.integrableOn_Icc.mono_set Ioc_subset_Icc_self
              · have hsu : (s : ℝ) + u ≤ t₀ := by
                  have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
                  linarith [hu.2, show (r₂ : ℝ) ≤ h from hr2h]
                rw [Real.norm_eq_abs]
                exact genUEps_uniform_bound hδ0 hδ2 hlam hε0 hε1 hsu (sq_nonneg _)
          _ = genBoundConst δ lam * ((r₂ : ℝ) - (r₁ : ℝ)) := by
              rw [setIntegral_const, Real.volume_real_Ioc_of_le (by exact_mod_cast hr12),
                  smul_eq_mul, mul_comm])
  have hu2_i : IntegrableOn
      (fun ω => uEps δ lam (t₀ : ℝ) ε ((s + r₂ : ℝ≥0) : ℝ) ((R ω r₂) ^ 2)) E P := by
    simpa [NNReal.coe_add, Real.toNNReal_coe] using
      hu_int (r₂ : ℝ) ⟨by exact_mod_cast hr12, le_rfl⟩
  rw [integral_sub hu2_i hint_inner, ← hfub]
  simpa [φ, NNReal.coe_add, Real.toNNReal_coe] using hφ_eq

lemma bessel_stopped_dynkin {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {R : Ω' → ℝ≥0 → ℝ} {δ lam ε : ℝ}
    (hδ0 : 0 < δ) (hδ2 : δ < 2) (hlam : 0 < lam) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {t₀ s h : ℝ≥0} (hsh : s + h ≤ t₀) (hR : IsBesselProcess δ P' R) :
    ∫ ω', (uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + (stopDur R 0 h ω' : ℝ))
        ((R ω' (stopDur R 0 h ω')) ^ 2) -
      uEps δ lam (t₀ : ℝ) ε (s : ℝ) ((R ω' 0) ^ 2)) ∂P' =
    ∫ ω', (∫ r in (0 : ℝ)..(stopDur R 0 h ω' : ℝ),
      genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + r) ((R ω' (Real.toNNReal r)) ^ 2)) ∂P' := by
  obtain ⟨hu_c, _, hgen_c⟩ :=
    continuous_uEps_and_gen (δ := δ) (lam := lam) (t₀ := (t₀ : ℝ)) (ε := ε) hlam hε0
  let cl : ℝ → ℝ := fun r => min (h : ℝ) (max 0 r)
  have hcl_s : ∀ r, (s : ℝ) + cl r ≤ t₀ := fun r => by
    have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
    have : cl r ≤ (h : ℝ) := min_le_left _ _
    linarith
  have hu_cl : Continuous (fun p : ℝ × ℝ => uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl p.1) p.2) :=
    cont_Iic_prod_comp (F := fun q => uEps δ lam (t₀ : ℝ) ε q.1 q.2) hu_c
      (continuous_const.add (continuous_const.min (continuous_const.max continuous_fst)))
      continuous_snd fun p => hcl_s p.1
  have hgen_cl : Continuous (fun p : ℝ × ℝ => genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl p.1) p.2) :=
    cont_genUEps_comp hgen_c
      (continuous_const.add (continuous_const.min (continuous_const.max continuous_fst)))
      continuous_snd fun p => hcl_s p.1
  let Mval : ℝ≥0 → Ω' → ℝ := fun r ω' =>
    uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + (r : ℝ)) ((R ω' r) ^ 2) -
      uEps δ lam (t₀ : ℝ) ε (s : ℝ) ((R ω' 0) ^ 2) -
      ∫ v in (0 : ℝ)..(r : ℝ),
        genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω' (Real.toNNReal v)) ^ 2)
  let Mbd : ℝ := 2 + genBoundConst δ lam * (h : ℝ)
  have hMval_bd : ∀ (r : ℝ≥0), r ≤ h → ∀ ω', |Mval r ω'| ≤ Mbd := fun r hrh ω' => by
    have hsr : (s : ℝ) + (r : ℝ) ≤ t₀ := by
      have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
      linarith [show (r : ℝ) ≤ h from hrh]
    have hs0 : (s : ℝ) ≤ t₀ := by linarith [NNReal.coe_nonneg r]
    have hb1 := uEps_bounds (ε := ε) hδ0 hlam hsr (sq_nonneg (R ω' r))
    have hb0 := uEps_bounds (ε := ε) hδ0 hlam hs0 (sq_nonneg (R ω' 0))
    have hbi : |∫ v in (0 : ℝ)..(r : ℝ),
        genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω' (Real.toNNReal v)) ^ 2)| ≤
        genBoundConst δ lam * (h : ℝ) := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := genBoundConst δ lam) fun v hv => ?_).trans ?_
      · rw [uIoc_of_le (NNReal.coe_nonneg r)] at hv
        rw [Real.norm_eq_abs]
        exact genUEps_uniform_bound hδ0 hδ2 hlam hε0 hε1 (by linarith [hv.2]) (sq_nonneg _)
      · rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg r)]
        exact mul_le_mul_of_nonneg_left hrh (by unfold genBoundConst; positivity)
    unfold Mval Mbd
    refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) hbi) |>.trans ?_
    rw [abs_of_nonneg hb1.1, abs_of_nonneg hb0.1]; linarith
  have hM_meas_stop : ∀ (ρ : Ω' → ℝ≥0), (∀ ω', ρ ω' ≤ h) →
      Measurable (fun ω' => (ρ ω' : ℝ)) → Measurable (fun ω' => Mval (ρ ω') ω') := by
    intro ρ hρle hρm
    have hm1 : Measurable (fun ω' => uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + (ρ ω' : ℝ)) ((R ω' (ρ ω')) ^ 2)) := by
      convert hu_cl.measurable.comp (hρm.prodMk
        (((measurable_joint_process hR.1.1).comp (hρm.prodMk measurable_id)).pow_const 2)) using 1
      ext ω'
      simp [cl, Real.toNNReal_coe,
        min_eq_right (show (ρ ω' : ℝ) ≤ h from hρle ω')]
    have hm0 : Measurable (fun ω' => uEps δ lam (t₀ : ℝ) ε (s : ℝ) ((R ω' 0) ^ 2)) := by
      convert hu_cl.measurable.comp ((measurable_const (a := (0 : ℝ))).prodMk
        ((hR.1.1.2.2 0).pow_const 2)) using 1
      ext ω'; simp [cl]
    have hm2 : StronglyMeasurable (fun ω' => ∫ v in (0 : ℝ)..(ρ ω' : ℝ),
        genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω' (Real.toNNReal v)) ^ 2)) := by
      have hsub : ∀ ω', ∫ v in (0 : ℝ)..(ρ ω' : ℝ),
          genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω' (Real.toNNReal v)) ^ 2) =
          ∫ v in Ioc (0 : ℝ) (h : ℝ),
            (if v ≤ (ρ ω' : ℝ) then
              genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl v) ((R ω' (Real.toNNReal v)) ^ 2) else 0) := by
        intro ω'
        rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _)]
        have hsub_set : Ioc (0 : ℝ) (ρ ω' : ℝ) ⊆ Ioc (0 : ℝ) (h : ℝ) :=
          Ioc_subset_Ioc_right (hρle ω')
        have hind : ∫ v in Ioc (0 : ℝ) (h : ℝ),
            (Iic (ρ ω' : ℝ)).indicator
              (fun v => genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl v)
                ((R ω' (Real.toNNReal v)) ^ 2)) v =
            ∫ v in Ioc (0 : ℝ) (ρ ω' : ℝ),
              genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω' (Real.toNNReal v)) ^ 2) := by
          rw [setIntegral_indicator measurableSet_Iic,
              show Ioc (0 : ℝ) (h : ℝ) ∩ Iic (ρ ω' : ℝ) = Ioc (0 : ℝ) (ρ ω' : ℝ) by
                have hle : (ρ ω' : ℝ) ≤ h := hρle ω'
                ext v; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
                exact ⟨fun hv => ⟨hv.1.1, hv.2⟩, fun hv => ⟨⟨hv.1, hv.2.trans hle⟩, hv.2⟩⟩]
          exact setIntegral_congr_fun measurableSet_Ioc fun v hv => by
            have hvle : v ≤ (h : ℝ) := hv.2.trans (show (ρ ω' : ℝ) ≤ h from hρle ω')
            simp [cl, max_eq_right hv.1.le, min_eq_right hvle]
        rw [← hind]; refine setIntegral_congr_fun measurableSet_Ioc fun v _ => ?_
        by_cases hvr : v ≤ (ρ ω' : ℝ) <;> simp [hvr]
      simp_rw [hsub]
      have hm_ite : Measurable (fun p : ℝ × Ω' =>
          if p.1 ≤ (ρ p.2 : ℝ) then
            genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl p.1) ((R p.2 (Real.toNNReal p.1)) ^ 2)
          else 0) :=
        Measurable.ite (measurableSet_le measurable_fst (hρm.comp measurable_snd))
          (meas_comp_prod (F := fun q : ℝ × ℝ => genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl q.1) q.2)
            hgen_cl measurable_fst ((measurable_joint_process hR.1.1).pow_const 2))
          measurable_const
      exact hm_ite.stronglyMeasurable.integral_prod_left'
    exact ((hm1.sub hm0).stronglyMeasurable.sub hm2).measurable
  -- For each K = m + 1, discrete optional stopping gives ∫_{B_K} Mval (stopDur R 0 h ω') = 0
  have hBK_zero : ∀ m : ℕ,
      ∫ ω' in {ω' | R ω' 0 ≤ ((m : ℝ) + 1)}, Mval (stopDur R 0 h ω') ω' ∂P' = 0 := by
    intro m
    set K : ℝ := (m : ℝ) + 1
    have hK : 0 < K := by positivity
    set BK : Set Ω' := {ω' | R ω' 0 ≤ K}
    have hBK_p : MeasurableSet[pastSigma R 0] BK :=
      comap_le_pastSigma R le_rfl _ ⟨Iic K, measurableSet_Iic, rfl⟩
    have hBK_a : MeasurableSet BK := pastSigma_le hR.1.1 0 BK hBK_p
    have hstep_n : ∀ n : ℕ,
        ∫ ω' in BK, Mval (dyadGrid h n (dyadHitIdx h n (R ω'))) ω' ∂P' = 0 := by
      intro n
      have hopt := discrete_opt_stop_eq P' (2 ^ n) (fun ω' => dyadHitIdx h n (R ω'))
        (fun j ω' => Mval (dyadGrid h n j) ω') BK
        (fun j hj => (Integrable.of_bound
          (hM_meas_stop (fun _ => dyadGrid h n j) (fun _ => dyadGrid_le h n hj)
            measurable_const).aestronglyMeasurable Mbd
          (ae_of_all _ fun ω' => by
            rw [Real.norm_eq_abs]; exact hMval_bd _ (dyadGrid_le h n hj) ω')).integrableOn)
        (fun j hj => by
          set G := BK ∩ {ω' | j < dyadHitIdx h n (R ω')}
          have hGp : MeasurableSet[pastSigma R (dyadGrid h n j)] G :=
            (pastSigma_mono R zero_le BK hBK_p).inter
              (measurableSet_dyadHitIdx_past hR.1.1 h n hj)
          set r₁ := dyadGrid h n j
          set r₂ := dyadGrid h n (j + 1)
          have hr12 : r₁ ≤ r₂ := dyadGrid_mono h n (Nat.le_succ j)
          have hr2h : r₂ ≤ h := dyadGrid_le h n (Nat.succ_le_of_lt hj)
          have hdyn := bessel_dynkin_martingale hδ0 hδ2 hR hlam hε0 hε1 hsh hr12 hr2h hGp hK
            (fun ω' hω' => hω'.1)
          have hsplit_int : ∀ ω',
              Mval r₂ ω' =
                (uEps δ lam (t₀ : ℝ) ε ((s + r₂ : ℝ≥0) : ℝ) ((R ω' r₂) ^ 2) -
                  ∫ v in (r₁ : ℝ)..(r₂ : ℝ),
                    genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω' (Real.toNNReal v)) ^ 2)) -
                uEps δ lam (t₀ : ℝ) ε (s : ℝ) ((R ω' 0) ^ 2) -
                ∫ v in (0 : ℝ)..(r₁ : ℝ),
                  genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω' (Real.toNNReal v)) ^ 2) := by
            intro ω'
            have hci : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ h →
                IntervalIntegrable (fun v =>
                  genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω' (Real.toNNReal v)) ^ 2))
                  volume a b := fun a b ha hab hbh =>
              ((cont_genUEps_comp hgen_c
                (show Continuous (fun v : ℝ => (s : ℝ) + min b v) from
                  continuous_const.add (continuous_const.min continuous_id))
                (((hR.1.1.1 ω').comp continuous_real_toNNReal).pow 2) fun v => by
                  have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
                  have : min b v ≤ b := min_le_left b v
                  have _ := ha; linarith).continuousOn.congr
                (s := Icc a b) fun v hv =>
                  congrArg (fun x => genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + x) _)
                    (min_eq_right hv.2).symm).intervalIntegrable_of_Icc hab
            have hadj := intervalIntegral.integral_add_adjacent_intervals
              (hci 0 r₁ le_rfl (NNReal.coe_nonneg r₁) (hr12.trans hr2h))
              (hci r₁ r₂ (NNReal.coe_nonneg r₁) hr12 hr2h)
            simp only [Mval, NNReal.coe_add, ← hadj]; ring
          have hGa : MeasurableSet G := pastSigma_le hR.1.1 r₁ G hGp
          have hi_a : IntegrableOn (fun ω' =>
              uEps δ lam (t₀ : ℝ) ε ((s + r₂ : ℝ≥0) : ℝ) ((R ω' r₂) ^ 2) -
                ∫ v in (r₁ : ℝ)..(r₂ : ℝ),
                  genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω' (Real.toNNReal v)) ^ 2)) G P' := by
            have h1 : IntegrableOn (fun ω' => Mval r₂ ω') G P' :=
              (Integrable.of_bound (hM_meas_stop (fun _ => r₂) (fun _ => hr2h)
                measurable_const).aestronglyMeasurable Mbd
                (ae_of_all _ fun ω' => by rw [Real.norm_eq_abs]; exact hMval_bd r₂ hr2h ω')).integrableOn
            have h2 : IntegrableOn (fun ω' => Mval r₁ ω') G P' :=
              (Integrable.of_bound (hM_meas_stop (fun _ => r₁) (fun _ => hr12.trans hr2h)
                measurable_const).aestronglyMeasurable Mbd
                (ae_of_all _ fun ω' => by
                  rw [Real.norm_eq_abs]; exact hMval_bd r₁ (hr12.trans hr2h) ω')).integrableOn
            have h3 : IntegrableOn (fun ω' =>
                uEps δ lam (t₀ : ℝ) ε ((s + r₁ : ℝ≥0) : ℝ) ((R ω' r₁) ^ 2)) G P' :=
              Integrable.of_bound ((hu_cl.measurable.comp ((measurable_const (a := (r₁ : ℝ))).prodMk
                ((hR.1.1.2.2 r₁).pow_const 2))).aestronglyMeasurable.congr (ae_of_all _ fun ω' => by
                  simp [cl, NNReal.coe_add,
                    min_eq_right (show (r₁ : ℝ) ≤ h from hr12.trans hr2h)])) 1
                (ae_of_all _ fun ω' => by
                  have hsr : ((s + r₁ : ℝ≥0) : ℝ) ≤ t₀ := by
                    exact_mod_cast (add_le_add_right (hr12.trans hr2h) s).trans hsh
                  have hb := uEps_bounds (ε := ε) hδ0 hlam hsr (sq_nonneg (R ω' r₁))
                  exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg hb.1).trans_le hb.2))
            exact ((h1.sub h2).add h3).congr_fun (fun ω' _ => by
              have hsp := hsplit_int ω'
              simp only [Pi.add_apply, Pi.sub_apply, Mval, NNReal.coe_add] at hsp ⊢
              linarith) hGa
          have hi_u1 : IntegrableOn (fun ω' =>
              uEps δ lam (t₀ : ℝ) ε ((s + r₁ : ℝ≥0) : ℝ) ((R ω' r₁) ^ 2)) G P' :=
            Integrable.of_bound ((hu_cl.measurable.comp ((measurable_const (a := (r₁ : ℝ))).prodMk
              ((hR.1.1.2.2 r₁).pow_const 2))).aestronglyMeasurable.congr (ae_of_all _ fun ω' => by
                simp [cl, NNReal.coe_add,
                  min_eq_right (show (r₁ : ℝ) ≤ h from hr12.trans hr2h)])) 1
              (ae_of_all _ fun ω' => by
                have hsr : ((s + r₁ : ℝ≥0) : ℝ) ≤ t₀ := by
                  exact_mod_cast (add_le_add_right (hr12.trans hr2h) s).trans hsh
                have hb := uEps_bounds (ε := ε) hδ0 hlam hsr (sq_nonneg (R ω' r₁))
                exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg hb.1).trans_le hb.2))
          have hi_rest : IntegrableOn (fun ω' =>
              uEps δ lam (t₀ : ℝ) ε (s : ℝ) ((R ω' 0) ^ 2) +
                ∫ v in (0 : ℝ)..(r₁ : ℝ),
                  genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω' (Real.toNNReal v)) ^ 2)) G P' := by
            have h2 : IntegrableOn (fun ω' => Mval r₁ ω') G P' :=
              (Integrable.of_bound (hM_meas_stop (fun _ => r₁) (fun _ => hr12.trans hr2h)
                measurable_const).aestronglyMeasurable Mbd
                (ae_of_all _ fun ω' => by
                  rw [Real.norm_eq_abs]; exact hMval_bd r₁ (hr12.trans hr2h) ω')).integrableOn
            exact (hi_u1.sub h2).congr_fun (fun ω' _ => by
              simp only [Pi.sub_apply, Mval, NNReal.coe_add]; ring) hGa
          have hrw2 : ∫ ω' in G, Mval r₂ ω' ∂P' =
              (∫ ω' in G, (uEps δ lam (t₀ : ℝ) ε ((s + r₂ : ℝ≥0) : ℝ) ((R ω' r₂) ^ 2) -
                ∫ v in (r₁ : ℝ)..(r₂ : ℝ),
                  genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω' (Real.toNNReal v)) ^ 2)) ∂P') -
              ∫ ω' in G, (uEps δ lam (t₀ : ℝ) ε (s : ℝ) ((R ω' 0) ^ 2) +
                ∫ v in (0 : ℝ)..(r₁ : ℝ),
                  genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω' (Real.toNNReal v)) ^ 2)) ∂P' := by
            rw [← integral_sub hi_a hi_rest]
            exact setIntegral_congr_fun hGa fun ω' _ => by rw [hsplit_int ω']; ring
          have hrw1 : ∫ ω' in G, Mval r₁ ω' ∂P' =
              (∫ ω' in G, uEps δ lam (t₀ : ℝ) ε ((s + r₁ : ℝ≥0) : ℝ) ((R ω' r₁) ^ 2) ∂P') -
              ∫ ω' in G, (uEps δ lam (t₀ : ℝ) ε (s : ℝ) ((R ω' 0) ^ 2) +
                ∫ v in (0 : ℝ)..(r₁ : ℝ),
                  genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω' (Real.toNNReal v)) ^ 2)) ∂P' := by
            rw [← integral_sub hi_u1 hi_rest]
            exact setIntegral_congr_fun hGa fun ω' _ => by simp [Mval, NNReal.coe_add]; ring
          rw [hrw2, hrw1, hdyn])
        (fun j hj => pastSigma_le hR.1.1 _ _
          ((pastSigma_mono R zero_le BK hBK_p).inter
            (measurableSet_dyadHitIdx_past hR.1.1 h n hj)))
        hBK_a (fun ω' => dyadHitIdx_le h n (R ω'))
      have hM0 : ∀ ω', Mval (dyadGrid h n 0) ω' = 0 := fun ω' => by simp [Mval, dyadGrid_zero]
      simpa [hM0] using hopt
    -- Pass n → ∞ by DCT
    have hρn_m : ∀ n, Measurable (fun ω' => (dyadGrid h n (dyadHitIdx h n (R ω')) : ℝ)) := fun n =>
      (measurable_from_nat (f := fun j => (dyadGrid h n j : ℝ))).comp
        ((measurable_dyadHitIdx_pi h n).comp (measurable_pi_iff.mpr hR.1.1.2.2))
    have hconv := tendsto_integral_of_dominated_convergence (fun _ => Mbd)
      (fun n => (hM_meas_stop _ (fun ω' => dyadGrid_le h n (dyadHitIdx_le h n (R ω')))
        (hρn_m n)).aestronglyMeasurable)
      (integrableOn_const (μ := P') (measure_ne_top P' BK))
      (fun n => ae_of_all _ fun ω' => by
        rw [Real.norm_eq_abs]; exact hMval_bd _ (dyadGrid_le h n (dyadHitIdx_le h n (R ω'))) ω')
      (ae_of_all _ fun ω' => by
        have hrt := dyadGrid_dyadHitIdx_tendsto_raw hR.1.1 h ω'
        have hrt_nn : Tendsto (fun n => dyadGrid h n (dyadHitIdx h n (R ω'))) atTop
            (𝓝 (stopDur R 0 h ω')) := by
          rw [← @Real.toNNReal_coe (stopDur R 0 h ω')]
          exact (continuous_real_toNNReal.continuousAt.tendsto.comp hrt).congr
            fun _ => Real.toNNReal_coe
        set d := stopDur R 0 h ω'
        have hu_t : Tendsto (fun n =>
            uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + (dyadGrid h n (dyadHitIdx h n (R ω')) : ℝ))
              ((R ω' (dyadGrid h n (dyadHitIdx h n (R ω')))) ^ 2)) atTop
            (𝓝 (uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + (d : ℝ)) ((R ω' d) ^ 2))) := by
          have := (hu_cl.tendsto ((d : ℝ), (R ω' d) ^ 2)).comp
            (hrt.prodMk_nhds (((hR.1.1.1 ω').continuousAt.tendsto.comp hrt_nn).pow 2))
          simpa only [Function.comp_def, cl, max_eq_right (NNReal.coe_nonneg _),
            min_eq_right (show (d : ℝ) ≤ h from stopDur_le R 0 h ω'),
            fun n => min_eq_right (show (dyadGrid h n (dyadHitIdx h n (R ω')) : ℝ) ≤ h from
              dyadGrid_le h n (dyadHitIdx_le h n (R ω')))] using this
        have hi_t : Tendsto (fun n => ∫ v in (0 : ℝ)..(dyadGrid h n (dyadHitIdx h n (R ω')) : ℝ),
            genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω' (Real.toNNReal v)) ^ 2)) atTop
            (𝓝 (∫ v in (0 : ℝ)..(d : ℝ),
              genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω' (Real.toNNReal v)) ^ 2))) := by
          have hprim_td : ∀ (φ : ℝ → ℝ), Continuous φ →
              Tendsto (fun n => ∫ v in (0 : ℝ)..(dyadGrid h n (dyadHitIdx h n (R ω')) : ℝ), φ v)
                atTop (𝓝 (∫ v in (0 : ℝ)..(d : ℝ), φ v)) := fun φ hφ =>
            ((continuousOn_intervalIntegral_right (NNReal.coe_nonneg h)
              hφ.continuousOn).continuousWithinAt (show (d : ℝ) ∈ Icc 0 (h : ℝ) from
              ⟨NNReal.coe_nonneg d, stopDur_le R 0 h ω'⟩)).tendsto.comp
              (tendsto_inf.mpr ⟨hrt, tendsto_principal.mpr (Eventually.of_forall fun n =>
                ⟨NNReal.coe_nonneg _, dyadGrid_le h n (dyadHitIdx_le h n (R ω'))⟩)⟩)
          have hci : Continuous (fun v : ℝ =>
              genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl v) ((R ω' (Real.toNNReal v)) ^ 2)) :=
            cont_comp_prod (F := fun p => genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl p.1) p.2)
              hgen_cl continuous_id (((hR.1.1.1 ω').comp continuous_real_toNNReal).pow 2)
          have hcl_eq : ∀ x ∈ Icc (0 : ℝ) (h : ℝ),
              (∫ v in (0 : ℝ)..x,
                genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl v) ((R ω' (Real.toNNReal v)) ^ 2)) =
              ∫ v in (0 : ℝ)..x,
                genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + v) ((R ω' (Real.toNNReal v)) ^ 2) := by
            intro x hx
            refine intervalIntegral.integral_congr fun v hv => ?_
            rw [uIcc_of_le hx.1] at hv
            exact congrArg (fun a => genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + a) _)
              ((min_eq_right ((max_eq_right hv.1).symm ▸ (hv.2.trans hx.2))).trans
                (max_eq_right hv.1))
          have hcomp := hprim_td _ hci
          rw [hcl_eq (d : ℝ) ⟨NNReal.coe_nonneg d, stopDur_le R 0 h ω'⟩] at hcomp
          exact hcomp.congr fun n => hcl_eq _
            ⟨NNReal.coe_nonneg _, dyadGrid_le h n (dyadHitIdx_le h n (R ω'))⟩
        exact (hu_t.sub tendsto_const_nhds).sub hi_t)
    exact tendsto_nhds_unique hconv (by simpa only [hstep_n] using tendsto_const_nhds)
  -- Pass m → ∞ by DCT on indicator of {R_0 ≤ m + 1}
  have hstop_m : Measurable (fun ω' => (stopDur R 0 h ω' : ℝ)) :=
    measurable_of_tendsto_metrizable
      (fun n => (measurable_from_nat (f := fun j => (dyadGrid h n j : ℝ))).comp
        ((measurable_dyadHitIdx_pi h n).comp (measurable_pi_iff.mpr hR.1.1.2.2)))
      (tendsto_pi_nhds.mpr (dyadGrid_dyadHitIdx_tendsto_raw hR.1.1 h))
  have hMf_m : Measurable (fun ω' => Mval (stopDur R 0 h ω') ω') :=
    hM_meas_stop _ (stopDur_le R 0 h) hstop_m
  have hconvK := tendsto_integral_of_dominated_convergence (μ := P')
    (F := fun m ω' => ({ω' : Ω' | R ω' 0 ≤ (m : ℝ) + 1}).indicator
      (fun ω' => Mval (stopDur R 0 h ω') ω') ω') (fun _ => Mbd)
    (fun m => (hMf_m.indicator (measurableSet_Iic.preimage (hR.1.1.2.2 0))).aestronglyMeasurable)
    (integrable_const Mbd)
    (fun m => ae_of_all _ fun ω' => by
      by_cases hm : R ω' 0 ≤ (m : ℝ) + 1
      · rw [indicator_of_mem (show ω' ∈ {ω' : Ω' | R ω' 0 ≤ (m : ℝ) + 1} from hm),
            Real.norm_eq_abs]
        exact hMval_bd _ (stopDur_le R 0 h ω') ω'
      · rw [indicator_of_notMem (show ω' ∉ {ω' : Ω' | R ω' 0 ≤ (m : ℝ) + 1} from hm), norm_zero]
        exact (abs_nonneg _).trans (hMval_bd _ (stopDur_le R 0 h ω') ω'))
    (ae_of_all _ fun ω' => by
      obtain ⟨N, hN⟩ := exists_nat_gt (R ω' 0)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.Ici_mem_atTop N] with m hm
      have hle : ω' ∈ {ω' : Ω' | R ω' 0 ≤ (m : ℝ) + 1} := by
        change R ω' 0 ≤ (m : ℝ) + 1
        have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
      exact (indicator_of_mem hle (fun ω' => Mval (stopDur R 0 h ω') ω')).symm)
  have hM_zero : ∫ ω', Mval (stopDur R 0 h ω') ω' ∂P' = 0 := by
    refine tendsto_nhds_unique hconvK ?_
    have : (fun m : ℕ => ∫ ω', ({ω' | R ω' 0 ≤ (m : ℝ) + 1}).indicator
        (fun ω' => Mval (stopDur R 0 h ω') ω') ω' ∂P') = fun _ => 0 := by
      ext m
      have hms : MeasurableSet {ω' : Ω' | R ω' 0 ≤ (m : ℝ) + 1} :=
        measurableSet_Iic.preimage (hR.1.1.2.2 0)
      rw [integral_indicator hms, hBK_zero m]
    rw [this]; exact tendsto_const_nhds
  -- Split ∫ Mval = 0 into LHS = RHS
  have hu_diff_i : Integrable (fun ω' =>
      uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + (stopDur R 0 h ω' : ℝ)) ((R ω' (stopDur R 0 h ω')) ^ 2) -
        uEps δ lam (t₀ : ℝ) ε (s : ℝ) ((R ω' 0) ^ 2)) P' := by
    have hm1 : Measurable (fun ω' =>
        uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + (stopDur R 0 h ω' : ℝ)) ((R ω' (stopDur R 0 h ω')) ^ 2)) := by
      convert hu_cl.measurable.comp (hstop_m.prodMk
        (((measurable_joint_process hR.1.1).comp (hstop_m.prodMk measurable_id)).pow_const 2)) using 1
      ext ω'; simp [cl, Real.toNNReal_coe,
        min_eq_right (show (stopDur R 0 h ω' : ℝ) ≤ h from stopDur_le R 0 h ω')]
    have hm0 : Measurable (fun ω' => uEps δ lam (t₀ : ℝ) ε (s : ℝ) ((R ω' 0) ^ 2)) := by
      convert hu_cl.measurable.comp ((measurable_const (a := (0 : ℝ))).prodMk
        ((hR.1.1.2.2 0).pow_const 2)) using 1
      ext ω'; simp [cl]
    exact Integrable.of_bound (hm1.sub hm0).aestronglyMeasurable 2 (ae_of_all _ fun ω' => by
      have hsd : (s : ℝ) + (stopDur R 0 h ω' : ℝ) ≤ t₀ := by
        have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
        linarith [show (stopDur R 0 h ω' : ℝ) ≤ h from stopDur_le R 0 h ω']
      have hs0 : (s : ℝ) ≤ t₀ := by linarith [NNReal.coe_nonneg (stopDur R 0 h ω')]
      have hb1 := uEps_bounds (ε := ε) hδ0 hlam hsd (sq_nonneg (R ω' (stopDur R 0 h ω')))
      have hb0 := uEps_bounds (ε := ε) hδ0 hlam hs0 (sq_nonneg (R ω' 0))
      rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg hb1.1, abs_of_nonneg hb0.1]; linarith))
  have hM_i : Integrable (fun ω' => Mval (stopDur R 0 h ω') ω') P' :=
    Integrable.of_bound hMf_m.aestronglyMeasurable Mbd (ae_of_all _ fun ω' => by
      rw [Real.norm_eq_abs]; exact hMval_bd _ (stopDur_le R 0 h ω') ω')
  have hgen_i : Integrable (fun ω' => ∫ r in (0 : ℝ)..(stopDur R 0 h ω' : ℝ),
      genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + r) ((R ω' (Real.toNNReal r)) ^ 2)) P' :=
    (hu_diff_i.sub hM_i).congr (ae_of_all _ fun ω' => by simp [Mval])
  rw [integral_sub hu_diff_i hgen_i] at hM_zero
  exact sub_eq_zero.mp hM_zero

lemma stopped_riemann_pt {Ω₁ : Type u} [MeasurableSpace Ω₁] {Y : Ω₁ → ℝ≥0 → ℝ}
    (hY : IsContinuousNonnegProcess Y)
    (T h : ℝ≥0) (ω : Ω₁) {g : ℝ → ℝ} (hg_cont : Continuous g)
    {Cg : ℝ} (hg_bd : ∀ r, |g r| ≤ Cg) (hCg : 0 < Cg) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (2 ^ n),
      if j < dyadHitIdx h n (stoppedFrom Y T ω) then
        ((h : ℝ) / (2 : ℝ) ^ n) * g (dyadGrid h n j : ℝ)
      else 0) atTop (𝓝 (∫ r in (0 : ℝ)..(stopDur Y T h ω : ℝ), g r)) := by
  let f := stoppedFrom Y T ω
  let d := stopDur Y T h ω
  let τn : ℕ → (ℝ≥0 → ℝ) → ℝ≥0 := fun n fn => dyadGrid h n (dyadHitIdx h n fn)
  let Gn : ℕ → (ℝ≥0 → ℝ) → ℝ := fun n fn =>
    ∑ j ∈ Finset.range (2 ^ n),
      if j < dyadHitIdx h n fn then ((h : ℝ) / (2 : ℝ) ^ n) * g (dyadGrid h n j : ℝ) else 0
  change Tendsto (fun n => Gn n f) atTop (𝓝 (∫ r in (0 : ℝ)..(d : ℝ), g r))
  -- Express Gn n f as ∫_{0}^{τn n f} g(step_n r) dr and compare with ∫_0^d g(r) dr
  have hGn_int : ∀ n, Gn n f =
      ∫ r in (0 : ℝ)..(τn n f : ℝ),
        g ((h : ℝ) * ((⌊r * (2 : ℝ) ^ n / (h : ℝ)⌋ : ℝ) / (2 : ℝ) ^ n)) := by
    intro n
    rcases eq_or_lt_of_le (zero_le (a := h)) with hh0 | hhpos
    · cases hh0.symm; simp [Gn, τn, dyadGrid]
    have hhp : 0 < (h : ℝ) := hhpos
    set k := dyadHitIdx h n f
    have hkle : k ≤ 2 ^ n := dyadHitIdx_le h n f
    have hsum_k : Gn n f = ∑ j ∈ Finset.range k,
        ((h : ℝ) / (2 : ℝ) ^ n) * g (dyadGrid h n j : ℝ) := by
      dsimp only [Gn]
      rw [← Finset.sum_subset (Finset.range_mono hkle)]
      · exact Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.mp hj)
      · intro j _ hj; exact if_neg fun hlt => hj (Finset.mem_range.mpr hlt)
    rw [hsum_k]
    have hpart : ∫ r in (0 : ℝ)..(dyadGrid h n k : ℝ),
        g ((h : ℝ) * ((⌊r * (2 : ℝ) ^ n / (h : ℝ)⌋ : ℝ) / (2 : ℝ) ^ n)) =
        ∑ j ∈ Finset.range k, ∫ r in (dyadGrid h n j : ℝ)..(dyadGrid h n (j + 1) : ℝ),
          g ((h : ℝ) * ((⌊r * (2 : ℝ) ^ n / (h : ℝ)⌋ : ℝ) / (2 : ℝ) ^ n)) := by
      have hint_step : ∀ a b : ℝ,
          IntervalIntegrable
            (fun r => g ((h : ℝ) * ((⌊r * (2 : ℝ) ^ n / (h : ℝ)⌋ : ℝ) / (2 : ℝ) ^ n)))
            volume a b := fun a b =>
        IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := Cg))
          ((hg_cont.measurable.comp
            ((((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (Int.measurable_floor.comp
              ((measurable_id.mul_const _).div_const _))).div_const _).const_mul _)).aestronglyMeasurable)
          (ae_of_all _ fun r => by
            dsimp only; rw [Real.norm_eq_abs]; exact hg_bd _)
      simpa [dyadGrid_zero] using (intervalIntegral.sum_integral_adjacent_intervals
        (a := fun j => (dyadGrid h n j : ℝ)) (fun j _ => hint_step _ _)).symm
    rw [hpart]; refine Finset.sum_congr rfl fun j _ => ?_
    have hjle : (dyadGrid h n j : ℝ) ≤ (dyadGrid h n (j + 1) : ℝ) :=
      dyadGrid_mono h n (Nat.le_succ j)
    have hcongr : ∫ r in (dyadGrid h n j : ℝ)..(dyadGrid h n (j + 1) : ℝ),
        g ((h : ℝ) * ((⌊r * (2 : ℝ) ^ n / (h : ℝ)⌋ : ℝ) / (2 : ℝ) ^ n)) =
        ∫ r in (dyadGrid h n j : ℝ)..(dyadGrid h n (j + 1) : ℝ), g (dyadGrid h n j : ℝ) := by
      rw [intervalIntegral.integral_of_le hjle, intervalIntegral.integral_of_le hjle,
          ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hfl : ⌊r * (2 : ℝ) ^ n / (h : ℝ)⌋ = (j : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast
        have hp2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        simp only [dyadGrid, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
          NNReal.coe_pow, NNReal.coe_ofNat, mem_Ioo] at hr
        constructor
        · rw [le_div_iff₀ hhp]
          have := mul_lt_mul_of_pos_right hr.1 hp2
          field_simp at this; linarith
        · rw [div_lt_iff₀ hhp]
          have := mul_lt_mul_of_pos_right hr.2 hp2
          field_simp at this; push_cast at this; linarith
      rw [hfl]; simp [dyadGrid]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    congr 1
    simp only [dyadGrid, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_pow, NNReal.coe_ofNat]; push_cast; ring

  rcases eq_or_lt_of_le (zero_le (a := h)) with hh0 | hhpos
  · cases hh0.symm
    have hd0 : d = 0 := le_antisymm (stopDur_le Y T 0 ω) zero_le
    simp [Gn, hd0]
  have hhp : 0 < (h : ℝ) := hhpos
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (0 : ℝ) (h : ℝ)) hg_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  have hrt := dyadGrid_dyadHitIdx_tendsto hY T h ω
  refine Metric.tendsto_nhds.mpr fun ρ hρ => ?_
  rcases huc (ρ / (2 * ((h : ℝ) + 1))) (by positivity) with ⟨γ, hγ, hγb⟩
  have hpow_t : Tendsto (fun n : ℕ => (h : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  filter_upwards [Metric.tendsto_nhds.mp hpow_t γ hγ,
    Metric.tendsto_nhds.mp hrt (ρ / (2 * (Cg + 1)))
      (by have : 0 < Cg := hCg
          positivity)] with n hn1 hn2
  rw [hGn_int n, Real.dist_eq]
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hn1
  rw [Real.dist_eq] at hn2
  let gn : ℝ → ℝ := fun r => g ((h : ℝ) * ((⌊r * (2 : ℝ) ^ n / (h : ℝ)⌋ : ℝ) / (2 : ℝ) ^ n))
  have hgn_i : ∀ a b : ℝ, IntervalIntegrable gn volume a b := fun a b =>
    IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := Cg))
      ((hg_cont.measurable.comp
        ((((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (Int.measurable_floor.comp
          ((measurable_id.mul_const _).div_const _))).div_const _).const_mul _)).aestronglyMeasurable)
      (ae_of_all _ fun r => by
        dsimp only; rw [Real.norm_eq_abs]; exact hg_bd _)
  have hsp : (∫ r in (0 : ℝ)..(τn n f : ℝ), gn r) - (∫ r in (0 : ℝ)..(d : ℝ), g r) =
      (∫ r in (0 : ℝ)..(d : ℝ), (gn r - g r)) +
        ∫ r in (d : ℝ)..(τn n f : ℝ), gn r := by
    rw [intervalIntegral.integral_sub (hgn_i 0 d) (hg_cont.intervalIntegrable 0 d)]
    have := intervalIntegral.integral_add_adjacent_intervals (hgn_i 0 d) (hgn_i d (τn n f))
    linarith
  rw [hsp]
  refine (abs_add_le _ _).trans_lt ?_
  have he1 : |∫ r in (0 : ℝ)..(d : ℝ), (gn r - g r)| ≤ (h : ℝ) * (ρ / (2 * ((h : ℝ) + 1))) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ρ / (2 * ((h : ℝ) + 1))) fun r hr => ?_).trans ?_
    · rw [uIoc_of_le (NNReal.coe_nonneg d)] at hr
      have hrh : r ≤ (h : ℝ) := hr.2.trans (stopDur_le Y T h ω)
      set q := (h : ℝ) * ((⌊r * (2 : ℝ) ^ n / (h : ℝ)⌋ : ℝ) / (2 : ℝ) ^ n)
      have hp2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hq0 : 0 ≤ q := by
        have hfl0 : (0 : ℤ) ≤ ⌊r * (2 : ℝ) ^ n / (h : ℝ)⌋ :=
          Int.floor_nonneg.mpr (div_nonneg (mul_nonneg hr.1.le hp2.le) hhp.le)
        exact mul_nonneg hhp.le (div_nonneg (by exact_mod_cast hfl0) hp2.le)
      have hqr : q ≤ r := by
        have h1 := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Int.floor_le (r * (2 : ℝ) ^ n / (h : ℝ))) hp2.le) hhp.le
        have hsimp : (h : ℝ) * (r * (2 : ℝ) ^ n / (h : ℝ) / (2 : ℝ) ^ n) = r := by field_simp
        rwa [hsimp] at h1
      have hrq : r - q < (h : ℝ) / (2 : ℝ) ^ n := by
        have := Int.sub_one_lt_floor (r * (2 : ℝ) ^ n / (h : ℝ))
        have h1 := mul_lt_mul_of_pos_left (div_lt_div_of_pos_right this hp2) hhp
        have hsimp : (h : ℝ) * ((r * (2 : ℝ) ^ n / (h : ℝ) - 1) / (2 : ℝ) ^ n) =
            r - (h : ℝ) / (2 : ℝ) ^ n := by field_simp
        rw [hsimp] at h1; linarith
      have hd_lt : dist q r < γ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hqr)]; linarith
      exact (hγb q ⟨hq0, hqr.trans hrh⟩ r ⟨hr.1.le, hrh⟩ hd_lt).le
    · rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg d), mul_comm]
      exact mul_le_mul_of_nonneg_right (stopDur_le Y T h ω) (by positivity)
  have he2 : |∫ r in (d : ℝ)..(τn n f : ℝ), gn r| < ρ / 2 := by
    have hgb : 0 < Cg := hCg
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (d : ℝ))
      (b := (τn n f : ℝ)) (f := gn) (C := Cg) fun r _ => by
        rw [Real.norm_eq_abs]
        exact hg_bd _
    simp only [Real.norm_eq_abs] at h1
    have h2 : Cg * |(τn n f : ℝ) - (d : ℝ)| <
        (Cg + 1) * (ρ / (2 * (Cg + 1))) :=
      mul_lt_mul' (by linarith) hn2 (abs_nonneg _) (by positivity)
    have h3 : (Cg + 1) * (ρ / (2 * (Cg + 1))) = ρ / 2 := by
      field_simp
    linarith
  have he1' : (h : ℝ) * (ρ / (2 * ((h : ℝ) + 1))) < ρ / 2 := by
    have : (h : ℝ) / (2 * ((h : ℝ) + 1)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc (h : ℝ) * (ρ / (2 * ((h : ℝ) + 1))) = ρ * ((h : ℝ) / (2 * ((h : ℝ) + 1))) := by ring
      _ < ρ * (1 / 2) := mul_lt_mul_of_pos_left this hρ
      _ = ρ / 2 := by ring
  linarith

/-- Stopped Dynkin identity transferred from `HasStoppedBesselLaw δ P X s` at deterministic `s`. -/
lemma stopped_dynkin_transfer {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0 → ℝ} (hX : IsContinuousNonnegProcess X)
    {δ lam ε : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) (hlam : 0 < lam) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {t₀ s h : ℝ≥0} (hsh : s + h ≤ t₀) (hstop : HasStoppedBesselLaw δ P X s) :
    ∫ ω, (uEps δ lam (t₀ : ℝ) ε ((s + stopDur X s h ω : ℝ≥0) : ℝ)
        ((X ω (s + stopDur X s h ω)) ^ 2) -
      uEps δ lam (t₀ : ℝ) ε (s : ℝ) ((X ω s) ^ 2)) ∂P =
    ∫ ω, (∫ r in (0 : ℝ)..(stopDur X s h ω : ℝ),
      genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + r) ((X ω (s + Real.toNNReal r)) ^ 2)) ∂P := by
  obtain ⟨hu_c, _, hgen_c⟩ :=
    continuous_uEps_and_gen (δ := δ) (lam := lam) (t₀ := (t₀ : ℝ)) (ε := ε) hlam hε0
  have hbessel : ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (R : Ω' → ℝ≥0 → ℝ), IsBesselProcess δ P' R →
      ∫ ω', (uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + (stopDur R 0 h ω' : ℝ))
          ((R ω' (stopDur R 0 h ω')) ^ 2) -
        uEps δ lam (t₀ : ℝ) ε (s : ℝ) ((R ω' 0) ^ 2)) ∂P' =
      ∫ ω', (∫ r in (0 : ℝ)..(stopDur R 0 h ω' : ℝ),
        genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + r) ((R ω' (Real.toNNReal r)) ^ 2)) ∂P' :=
    fun _ _ _ _ _ hR => bessel_stopped_dynkin hδ0 hδ2 hlam hε0 hε1 hsh hR
  -- Now transfer from (Ω', P', R) to (Ω, P, X) via measurable path functionals on `ℝ≥0 → ℝ`!
  rcases hstop with ⟨Ω', mΩ', P', R, hP', hR, _, hmapS⟩
  let _ : MeasurableSpace Ω' := mΩ'
  let cl : ℝ → ℝ := fun r => min (h : ℝ) (max 0 r)
  have hcl_s : ∀ r, (s : ℝ) + cl r ≤ t₀ := fun r => by
    have : (s : ℝ) + (h : ℝ) ≤ t₀ := by exact_mod_cast hsh
    have : cl r ≤ (h : ℝ) := min_le_left _ _
    linarith
  have hu_cl : Continuous (fun p : ℝ × ℝ => uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl p.1) p.2) :=
    cont_Iic_prod_comp (F := fun q => uEps δ lam (t₀ : ℝ) ε q.1 q.2) hu_c
      (continuous_const.add (continuous_const.min (continuous_const.max continuous_fst)))
      continuous_snd fun p => hcl_s p.1
  have hgen_cl : Continuous (fun p : ℝ × ℝ => genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl p.1) p.2) :=
    cont_genUEps_comp hgen_c
      (continuous_const.add (continuous_const.min (continuous_const.max continuous_fst)))
      continuous_snd fun p => hcl_s p.1
  let τn : ℕ → (ℝ≥0 → ℝ) → ℝ≥0 := fun n f => dyadGrid h n (dyadHitIdx h n f)
  let Fn : ℕ → (ℝ≥0 → ℝ) → ℝ := fun n f =>
    uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl (τn n f : ℝ)) ((f (τn n f)) ^ 2) -
      uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl 0) ((f 0) ^ 2)
  let Gn : ℕ → (ℝ≥0 → ℝ) → ℝ := fun n f =>
    ∑ j ∈ Finset.range (2 ^ n),
      if j < dyadHitIdx h n f then
        ((h : ℝ) / (2 : ℝ) ^ n) *
          genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl (dyadGrid h n j : ℝ))
            ((f (dyadGrid h n j)) ^ 2)
      else 0
  have hFn_m : ∀ n, Measurable (Fn n) := fun n => by
    have hidx := measurable_dyadHitIdx_pi h n
    have hτ : Measurable (fun f => (τn n f : ℝ)) :=
      (measurable_from_nat (f := fun j => (dyadGrid h n j : ℝ))).comp hidx
    have hev : Measurable (fun f : ℝ≥0 → ℝ => f (τn n f)) := by
      intro A hA
      have : (fun f : ℝ≥0 → ℝ => f (τn n f)) ⁻¹' A =
          ⋃ k : ℕ, (dyadHitIdx h n ⁻¹' {k}) ∩ ((fun f : ℝ≥0 → ℝ => f (dyadGrid h n k)) ⁻¹' A) := by
        ext f; simp only [τn, mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
        exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨_, hk, h⟩ => hk.symm ▸ h⟩
      rw [this]
      exact MeasurableSet.iUnion fun k =>
        (hidx (measurableSet_singleton k)).inter (hA.preimage (measurable_pi_apply _))
    exact (meas_comp_prod (F := fun q : ℝ × ℝ => uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl q.1) q.2)
        hu_cl hτ (hev.pow_const 2)).sub
      (meas_comp_prod (F := fun q : ℝ × ℝ => uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl q.1) q.2)
        hu_cl (measurable_const (a := (0 : ℝ))) ((measurable_pi_apply 0).pow_const 2))
  have hGn_m : ∀ n, Measurable (Gn n) := fun n => by
    refine Finset.measurable_sum _ fun j _ => ?_
    have hsj : MeasurableSet {f : ℝ≥0 → ℝ | j < dyadHitIdx h n f} :=
      (measurableSet_Ioi (a := j)).preimage (measurable_dyadHitIdx_pi h n)
    exact Measurable.ite hsj
      ((meas_comp_prod (F := fun q : ℝ × ℝ => genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl q.1) q.2)
        hgen_cl (measurable_const (a := (dyadGrid h n j : ℝ)))
        ((measurable_pi_apply (dyadGrid h n j)).pow_const 2)).const_mul _) measurable_const
  have hFn_bd : ∀ n (f : ℝ≥0 → ℝ), (∀ t, 0 ≤ f t) → |Fn n f| ≤ 2 := fun n f _hf => by
    have b1 := uEps_bounds (ε := ε) hδ0 hlam (hcl_s (τn n f : ℝ)) (sq_nonneg (f (τn n f)))
    have b0 := uEps_bounds (ε := ε) hδ0 hlam (hcl_s 0) (sq_nonneg (f 0))
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg b1.1, abs_of_nonneg b0.1]; linarith)
  have hGn_bd : ∀ n (f : ℝ≥0 → ℝ), |Gn n f| ≤ genBoundConst δ lam * (h : ℝ) := fun n f => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j ∈ Finset.range (2 ^ n),
        |if j < dyadHitIdx h n f then
          ((h : ℝ) / (2 : ℝ) ^ n) *
            genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl (dyadGrid h n j : ℝ))
              ((f (dyadGrid h n j)) ^ 2) else 0| ≤
        ((h : ℝ) / (2 : ℝ) ^ n) * genBoundConst δ lam := fun j _ => by
      split_ifs
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (genUEps_uniform_bound hδ0 hδ2 hlam hε0 hε1 (hcl_s _) (sq_nonneg _)) (by positivity)
      · rw [abs_zero]; exact mul_nonneg (by positivity) (by unfold genBoundConst; positivity)
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  have hFn_eq : ∀ n, ∫ ω, Fn n (stoppedFrom X s ω) ∂P = ∫ ω', Fn n (stoppedFrom R 0 ω') ∂P' := by
    intro n
    have hiX : AEStronglyMeasurable (Fn n) (Measure.map (stoppedFrom X s) P) :=
      (hFn_m n).aestronglyMeasurable
    rw [← integral_map (measurable_stoppedFrom hX s).aemeasurable hiX, ← hmapS,
        integral_map (measurable_stoppedFrom hR.1.1 0).aemeasurable (hFn_m n).aestronglyMeasurable]
  have hGn_eq : ∀ n, ∫ ω, Gn n (stoppedFrom X s ω) ∂P = ∫ ω', Gn n (stoppedFrom R 0 ω') ∂P' := by
    intro n
    rw [← integral_map (measurable_stoppedFrom hX s).aemeasurable (hGn_m n).aestronglyMeasurable,
        ← hmapS,
        integral_map (measurable_stoppedFrom hR.1.1 0).aemeasurable (hGn_m n).aestronglyMeasurable]
  -- Pointwise convergence of Fn n (stoppedFrom Y T ω) and Gn n (stoppedFrom Y T ω) for any continuous Y
  have hFn_lim : ∀ {Ω₁ : Type u} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Y : Ω₁ → ℝ≥0 → ℝ) (hY : IsContinuousNonnegProcess Y) (T : ℝ≥0),
      Tendsto (fun n => ∫ ω, Fn n (stoppedFrom Y T ω) ∂P₁) atTop
        (𝓝 (∫ ω, (uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + (stopDur Y T h ω : ℝ))
            ((Y ω (T + stopDur Y T h ω)) ^ 2) -
          uEps δ lam (t₀ : ℝ) ε (s : ℝ) ((Y ω T) ^ 2)) ∂P₁)) := by
    intro Ω₁ _ P₁ _ Y hY T
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
      (fun n => ((hFn_m n).comp (measurable_stoppedFrom hY T)).aestronglyMeasurable)
      (integrable_const 2)
      (fun n => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact hFn_bd n _ (stoppedFrom_nonneg hY T ω))
      (ae_of_all _ fun ω => ?_)
    have hrt := dyadGrid_dyadHitIdx_tendsto hY T h ω
    have hrt_nn : Tendsto (fun n => τn n (stoppedFrom Y T ω)) atTop (𝓝 (stopDur Y T h ω)) := by
      rw [← @Real.toNNReal_coe (stopDur Y T h ω)]
      exact (continuous_real_toNNReal.continuousAt.tendsto.comp hrt).congr
        fun _ => Real.toNNReal_coe
    have hf_t := ((stoppedFrom_continuous hY T ω).continuousAt.tendsto.comp hrt_nn).pow 2
    rw [stoppedFrom_at_stopDur hY T h ω] at hf_t
    have h1 := (hu_cl.tendsto ((stopDur Y T h ω : ℝ), (Y ω (T + stopDur Y T h ω)) ^ 2)).comp
      (hrt.prodMk_nhds hf_t)
    have hcl_d : cl (stopDur Y T h ω : ℝ) = (stopDur Y T h ω : ℝ) := by
      simp [cl, min_eq_right (show (stopDur Y T h ω : ℝ) ≤ h from stopDur_le Y T h ω)]
    have hcl_0 : cl 0 = 0 := by simp [cl]
    simpa only [Fn, Function.comp_def, hcl_d, hcl_0, add_zero, stoppedFrom_zero hY] using
      h1.sub tendsto_const_nhds
  have hGn_lim : ∀ {Ω₁ : Type u} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Y : Ω₁ → ℝ≥0 → ℝ) (hY : IsContinuousNonnegProcess Y) (T : ℝ≥0),
      Tendsto (fun n => ∫ ω, Gn n (stoppedFrom Y T ω) ∂P₁) atTop
        (𝓝 (∫ ω, (∫ r in (0 : ℝ)..(stopDur Y T h ω : ℝ),
          genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + r) ((Y ω (T + Real.toNNReal r)) ^ 2)) ∂P₁)) := by
    intro Ω₁ _ P₁ _ Y hY T
    refine tendsto_integral_of_dominated_convergence (fun _ => genBoundConst δ lam * (h : ℝ))
      (fun n => ((hGn_m n).comp (measurable_stoppedFrom hY T)).aestronglyMeasurable)
      (integrable_const _)
      (fun n => ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hGn_bd n _)
      (ae_of_all _ fun ω => ?_)
    set f := stoppedFrom Y T ω
    set d := stopDur Y T h ω
    let g : ℝ → ℝ := fun r => genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl r) ((f (Real.toNNReal r)) ^ 2)
    have hg_cont : Continuous g :=
      cont_comp_prod (F := fun q : ℝ × ℝ => genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + cl q.1) q.2)
        hgen_cl continuous_id
        (((stoppedFrom_continuous hY T ω).comp continuous_real_toNNReal).pow 2)
    have htarget : ∫ r in (0 : ℝ)..(d : ℝ),
        genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + r) ((Y ω (T + Real.toNNReal r)) ^ 2) =
        ∫ r in (0 : ℝ)..(d : ℝ), g r := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le (NNReal.coe_nonneg d)] at hr
      have hclr : cl r = r :=
        (min_eq_right ((max_eq_right hr.1).symm ▸
          (hr.2.trans (show (d : ℝ) ≤ h from stopDur_le Y T h ω)))).trans (max_eq_right hr.1)
      simp only [g, f, hclr, stoppedFrom_before_stopDur hY T h ω hr.1 hr.2]
    rw [htarget]
    simpa only [Gn, g, Real.toNNReal_coe] using
      stopped_riemann_pt (g := g) (Cg := genBoundConst δ lam) hY T h ω hg_cont
      (fun r => genUEps_uniform_bound hδ0 hδ2 hlam hε0 hε1 (hcl_s r)
        (sq_nonneg (f (Real.toNNReal r))))
      (by unfold genBoundConst; positivity)
  have hLHS : ∫ ω, (uEps δ lam (t₀ : ℝ) ε ((s + stopDur X s h ω : ℝ≥0) : ℝ)
        ((X ω (s + stopDur X s h ω)) ^ 2) -
      uEps δ lam (t₀ : ℝ) ε (s : ℝ) ((X ω s) ^ 2)) ∂P =
      ∫ ω', (uEps δ lam (t₀ : ℝ) ε ((s : ℝ) + (stopDur R 0 h ω' : ℝ))
          ((R ω' (stopDur R 0 h ω')) ^ 2) -
        uEps δ lam (t₀ : ℝ) ε (s : ℝ) ((R ω' 0) ^ 2)) ∂P' := by
    have hXlim := hFn_lim P X hX s
    have hRlim := hFn_lim P' R hR.1.1 0
    simp only [zero_add] at hRlim
    simpa only [NNReal.coe_add] using tendsto_nhds_unique ((funext hFn_eq) ▸ hXlim) hRlim
  have hRHS : ∫ ω, (∫ r in (0 : ℝ)..(stopDur X s h ω : ℝ),
        genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + r) ((X ω (s + Real.toNNReal r)) ^ 2)) ∂P =
      ∫ ω', (∫ r in (0 : ℝ)..(stopDur R 0 h ω' : ℝ),
        genUEps δ lam (t₀ : ℝ) ε ((s : ℝ) + r) ((R ω' (Real.toNNReal r)) ^ 2)) ∂P' := by
    have hXlim := hGn_lim P X hX s
    have hRlim := hGn_lim P' R hR.1.1 0
    simp only [zero_add] at hRlim
    exact tendsto_nhds_unique ((funext hGn_eq) ▸ hXlim) hRlim
  rw [hLHS, hRHS]
  exact hbessel Ω' P' R hR

/-! ### Section 4. Upcrossing L¹ bound and unconditional Laplace transform -/

open scoped Classical in
noncomputable def nextZero (f : ℝ≥0 → ℝ) (t₀ a : ℝ≥0) : ℝ≥0 :=
  if (Icc a t₀ ∩ {u | f u = 0}).Nonempty then sInf (Icc a t₀ ∩ {u | f u = 0}) else t₀

open scoped Classical in
noncomputable def nextHit (f : ℝ≥0 → ℝ) (t₀ : ℝ≥0) (ε : ℝ) (a : ℝ≥0) : ℝ≥0 :=
  if (Icc a t₀ ∩ {u | ε ≤ f u}).Nonempty then sInf (Icc a t₀ ∩ {u | ε ≤ f u}) else t₀

noncomputable def upPair (f : ℝ≥0 → ℝ) (t₀ : ℝ≥0) (ε : ℝ) : ℕ → ℝ≥0 × ℝ≥0
  | 0 => let a := nextZero f t₀ 0; (a, nextHit f t₀ ε a)
  | k + 1 => let a := nextZero f t₀ (upPair f t₀ ε k).2; (a, nextHit f t₀ ε a)

lemma nextZero_spec {f : ℝ≥0 → ℝ} (hf : Continuous f) {t₀ a : ℝ≥0} (ha : a ≤ t₀) :
    a ≤ nextZero f t₀ a ∧ nextZero f t₀ a ≤ t₀ ∧
      (∀ u ∈ Icc a t₀, f u = 0 → nextZero f t₀ a ≤ u) ∧
      (nextZero f t₀ a < t₀ → f (nextZero f t₀ a) = 0) := by
  classical
  unfold nextZero
  split_ifs with hne
  · have hmem : sInf (Icc a t₀ ∩ {u | f u = 0}) ∈ Icc a t₀ ∩ {u | f u = 0} :=
      (isCompact_Icc.inter_right (isClosed_singleton.preimage hf)).sInf_mem hne
    exact ⟨hmem.1.1, hmem.1.2,
      fun u hu h0 => csInf_le ⟨a, fun v hv => hv.1.1⟩ ⟨hu, h0⟩, fun _ => hmem.2⟩
  · refine ⟨ha, le_rfl, fun u hu h0 => absurd ⟨u, hu, h0⟩ hne, fun h => absurd h (lt_irrefl _)⟩

lemma nextHit_spec {f : ℝ≥0 → ℝ} (hf : Continuous f) {t₀ a : ℝ≥0} (ε : ℝ) (ha : a ≤ t₀) :
    a ≤ nextHit f t₀ ε a ∧ nextHit f t₀ ε a ≤ t₀ ∧
      (∀ u ∈ Icc a t₀, ε ≤ f u → nextHit f t₀ ε a ≤ u) ∧
      (nextHit f t₀ ε a < t₀ → ε ≤ f (nextHit f t₀ ε a)) := by
  classical
  unfold nextHit
  split_ifs with hne
  · have hmem : sInf (Icc a t₀ ∩ {u | ε ≤ f u}) ∈ Icc a t₀ ∩ {u | ε ≤ f u} :=
      (isCompact_Icc.inter_right (isClosed_Ici.preimage hf)).sInf_mem hne
    exact ⟨hmem.1.1, hmem.1.2,
      fun u hu hε => csInf_le ⟨a, fun v hv => hv.1.1⟩ ⟨hu, hε⟩, fun _ => hmem.2⟩
  · refine ⟨ha, le_rfl, fun u hu hε => absurd ⟨u, hu, hε⟩ hne, fun h => absurd h (lt_irrefl _)⟩

lemma upPair_mono {f : ℝ≥0 → ℝ} (hf : Continuous f) (t₀ : ℝ≥0) (ε : ℝ) (k : ℕ) :
    (upPair f t₀ ε k).1 ≤ (upPair f t₀ ε k).2 ∧ (upPair f t₀ ε k).2 ≤ t₀ ∧
      (upPair f t₀ ε k).2 ≤ (upPair f t₀ ε (k + 1)).1 := by
  have h12 : ∀ m, (upPair f t₀ ε m).1 ≤ (upPair f t₀ ε m).2 ∧ (upPair f t₀ ε m).2 ≤ t₀ := by
    intro m; induction m with
    | zero =>
      have ha := nextZero_spec hf (zero_le (a := t₀))
      have hb := nextHit_spec hf ε ha.2.1
      exact ⟨hb.1, hb.2.1⟩
    | succ m ih =>
      have ha := nextZero_spec hf ih.2
      have hb := nextHit_spec hf ε ha.2.1
      exact ⟨hb.1, hb.2.1⟩
  exact ⟨(h12 k).1, (h12 k).2, (nextZero_spec hf (h12 k).2).1⟩

lemma upPair_eventually_top {f : ℝ≥0 → ℝ} (hf : Continuous f) (t₀ : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, (upPair f t₀ ε K).2 = t₀ := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 t₀) hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rcases huc ε hε with ⟨η, hη, hball⟩
  have hgap : ∀ k, (upPair f t₀ ε k).2 < t₀ →
      η ≤ ((upPair f t₀ ε k).2 : ℝ) - ((upPair f t₀ ε k).1 : ℝ) := by
    intro k hk
    obtain ⟨hab, hbt, _⟩ := upPair_mono hf t₀ ε k
    have hat : (upPair f t₀ ε k).1 < t₀ := lt_of_le_of_lt hab hk
    have hfa : f (upPair f t₀ ε k).1 = 0 := by
      cases k with
      | zero => exact (nextZero_spec hf zero_le).2.2.2 hat
      | succ m => exact (nextZero_spec hf (upPair_mono hf t₀ ε m).2.1).2.2.2 hat
    have hfb : ε ≤ f (upPair f t₀ ε k).2 := by
      cases k with
      | zero => exact (nextHit_spec hf ε (nextZero_spec hf zero_le).2.1).2.2.2 hk
      | succ m =>
        exact (nextHit_spec hf ε (nextZero_spec hf (upPair_mono hf t₀ ε m).2.1).2.1).2.2.2 hk
    by_contra hlt; push Not at hlt
    have hd : dist (upPair f t₀ ε k).1 (upPair f t₀ ε k).2 < η := by
      change |((upPair f t₀ ε k).1 : ℝ) - ((upPair f t₀ ε k).2 : ℝ)| < η
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]; exact hlt
    have := hball _ ⟨zero_le, hat.le⟩ _ ⟨zero_le, hbt⟩ hd
    rw [Real.dist_eq, hfa, zero_sub, abs_neg, abs_of_pos (lt_of_lt_of_le hε hfb)] at this
    linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((t₀ : ℝ) / η)
  refine ⟨K, le_antisymm (upPair_mono hf t₀ ε K).2.1 ?_⟩
  by_contra hlt; push Not at hlt
  have hlt_all : ∀ k ≤ K, (upPair f t₀ ε k).2 < t₀ := by
    intro k hk
    have hmono_b : ∀ i j, i ≤ j → (upPair f t₀ ε i).2 ≤ (upPair f t₀ ε j).2 := by
      intro i j hij; induction hij with
      | refl => exact le_rfl
      | @step m _ ih =>
        exact ih.trans ((upPair_mono hf t₀ ε m).2.2.trans (upPair_mono hf t₀ ε (m + 1)).1)
    exact lt_of_le_of_lt (hmono_b k K hk) hlt
  have hsum : ((K + 1 : ℕ) : ℝ) * η ≤ ((upPair f t₀ ε K).2 : ℝ) := by
    have hind : ∀ m ≤ K, ((m + 1 : ℕ) : ℝ) * η ≤ ((upPair f t₀ ε m).2 : ℝ) := by
      intro m hm; induction m with
      | zero =>
        have hg := hgap 0 (hlt_all 0 (Nat.zero_le K))
        have ha0 : 0 ≤ ((upPair f t₀ ε 0).1 : ℝ) := NNReal.coe_nonneg _
        push_cast; linarith
      | succ m ih =>
        have hg := hgap (m + 1) (hlt_all (m + 1) hm)
        have hprev := ih (Nat.le_of_succ_le hm)
        have hba : ((upPair f t₀ ε m).2 : ℝ) ≤ ((upPair f t₀ ε (m + 1)).1 : ℝ) :=
          (upPair_mono hf t₀ ε m).2.2
        push_cast at hprev ⊢; linarith
    exact hind K le_rfl
  have hbt : ((upPair f t₀ ε K).2 : ℝ) < (t₀ : ℝ) := hlt
  have : (t₀ : ℝ) < (K : ℝ) * η := (div_lt_iff₀ hη).mp hK
  push_cast at hsum; linarith

open scoped Classical in
noncomputable def upcrossCount (f : ℝ≥0 → ℝ) (t₀ : ℝ≥0) (ε : ℝ) : ℕ :=
  if h : ∃ K : ℕ, (upPair f t₀ ε K).2 = t₀ then Nat.find h else 0

lemma upcross_volume_bound {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ} (hX : IsContinuousNonnegProcess X)
    (t₀ : ℝ≥0) {ε h : ℝ} (hε : 0 < ε) (hh0 : 0 < h) (hht : h ≤ (t₀ : ℝ)) (ω : Ω) :
    (volume {s : ℝ | s ∈ Icc 0 ((t₀ : ℝ) - h) ∧
      hitZeroTime X (Real.toNNReal s) ω < ((Real.toNNReal (s + h) : ℝ≥0) : ℝ≥0∞) ∧
      ε < X ω (Real.toNNReal (s + h))}).toReal ≤
      h * (upcrossCount (X ω) t₀ ε : ℝ) := by
  classical
  set f := X ω
  have hf : Continuous f := hX.1 ω
  have hex := upPair_eventually_top hf t₀ hε
  set N := upcrossCount f t₀ ε
  have hN_def : N = Nat.find hex := by simp [N, upcrossCount, hex]
  have hN_eq : (upPair f t₀ ε N).2 = t₀ := hN_def ▸ Nat.find_spec hex
  have hsub : {s : ℝ | s ∈ Icc 0 ((t₀ : ℝ) - h) ∧
      hitZeroTime X (Real.toNNReal s) ω < ((Real.toNNReal (s + h) : ℝ≥0) : ℝ≥0∞) ∧
      ε < X ω (Real.toNNReal (s + h))} ⊆
      ⋃ k ∈ Finset.range N,
        Ioo (((upPair f t₀ ε k).2 : ℝ) - h) ((upPair f t₀ ε k).2 : ℝ) := by
    rintro s ⟨hs, hhit, hgt⟩
    have hsh0 : 0 ≤ s + h := by linarith [hs.1]
    have hsh_le : Real.toNNReal (s + h) ≤ t₀ := by
      change (Real.toNNReal (s + h) : ℝ) ≤ (t₀ : ℝ)
      rw [Real.coe_toNNReal _ hsh0]; linarith [hs.2]
    obtain ⟨τ, hsτ, hτ0, hτeq, _⟩ :=
      hitZeroTime_eq_coe_of_lt_top hX (Real.toNNReal s) ω (lt_trans hhit ENNReal.coe_lt_top)
    have hτ_lt : τ < Real.toNNReal (s + h) := ENNReal.coe_lt_coe.mp (hτeq.trans_lt hhit)
    have hτ_t₀ : τ ≤ t₀ := hτ_lt.le.trans hsh_le
    have ha0_le : (upPair f t₀ ε 0).1 ≤ τ :=
      (nextZero_spec hf zero_le).2.2.1 τ ⟨zero_le, hτ_t₀⟩ hτ0
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
      have hb0 : (upPair f t₀ ε 0).2 ≤ Real.toNNReal (s + h) :=
        (nextHit_spec hf ε (upPair_mono hf t₀ ε 0).2.1 |> fun _ =>
          (nextHit_spec hf ε (nextZero_spec hf zero_le).2.1).2.2.1
            (Real.toNNReal (s + h)) ⟨ha0_le.trans hτ_lt.le, hsh_le⟩ hgt.le)
      have hfb0 : (upPair f t₀ ε 0).2 = t₀ := hN0 ▸ hN_eq
      rw [hfb0] at hb0
      have heq_t : Real.toNNReal (s + h) = t₀ := le_antisymm hsh_le hb0
      have hne_hit : (Icc (upPair f t₀ ε 0).1 t₀ ∩ {u | ε ≤ f u}).Nonempty :=
        ⟨t₀, ⟨ha0_le.trans hτ_t₀, le_rfl⟩, heq_t ▸ hgt.le⟩
      -- By continuity, since f(τ) = 0 < ε < f(t₀), there is u ∈ (τ, t₀) with f u = ε!
      have hivt : ε ∈ f '' Icc τ t₀ := intermediate_value_Icc hτ_t₀ hf.continuousOn
        ⟨by linarith [hτ0, hε], by rw [← heq_t]; exact hgt.le⟩
      rcases hivt with ⟨u, hu, hfu⟩
      have hut : u < t₀ := lt_of_le_of_ne hu.2 fun h => by subst h; linarith [heq_t ▸ hgt]
      have hbu : (upPair f t₀ ε 0).2 ≤ u :=
        (nextHit_spec hf ε (nextZero_spec hf zero_le).2.1).2.2.1 u
          ⟨ha0_le.trans hu.1, hu.2⟩ hfu.ge
      exact hut.not_ge (hfb0 ▸ hbu)
    -- Find largest k < N with (upPair k).1 ≤ τ
    let P_idx : ℕ → Prop := fun k => k < N ∧ (upPair f t₀ ε k).1 ≤ τ
    have hP0 : P_idx 0 := ⟨hN_pos, ha0_le⟩
    let S_idx := (Finset.range N).filter fun k => (upPair f t₀ ε k).1 ≤ τ
    have hSne : S_idx.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN_pos, ha0_le⟩⟩
    let k := S_idx.max' hSne
    have hk_mem := Finset.mem_filter.mp (Finset.max'_mem S_idx hSne)
    have hk_lt : k < N := Finset.mem_range.mp hk_mem.1
    have hak_le : (upPair f t₀ ε k).1 ≤ τ := hk_mem.2
    -- Show τ < (upPair k).2
    have hτ_lt_bk : τ < (upPair f t₀ ε k).2 := by
      by_contra hge; push Not at hge
      have hak1_le : (upPair f t₀ ε (k + 1)).1 ≤ τ :=
        (nextZero_spec hf (upPair_mono hf t₀ ε k).2.1).2.2.1 τ ⟨hge, hτ_t₀⟩ hτ0
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk_lt) with hk1_lt | hk1_eq
      · have hmem1 : k + 1 ∈ S_idx :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk1_lt, hak1_le⟩
        exact absurd (Finset.le_max' S_idx (k + 1) hmem1) (by omega)
      · -- k + 1 = N, so (upPair (k+1)).2 = t₀, contradict ε < f(s+h) by IVT
        obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc (hτ_lt.le : τ ≤ Real.toNNReal (s + h))
          hf.continuousOn ⟨by linarith [hτ0, hε], hgt.le⟩
        have hut : u < t₀ := lt_of_lt_of_le
          (lt_of_le_of_ne hu.2 fun he => by rw [he] at hfu; linarith) hsh_le
        have hbu : (upPair f t₀ ε (k + 1)).2 ≤ u :=
          (nextHit_spec hf ε (nextZero_spec hf (upPair_mono hf t₀ ε k).2.1).2.1).2.2.1 u
            ⟨hak1_le.trans hu.1, hut.le⟩ hfu.ge
        have hkN : k + 1 = N := hk1_eq
        rw [hkN, hN_eq] at hbu
        exact hut.not_ge hbu
    -- Show (upPair k).2 < Real.toNNReal (s + h)
    have hbk_lt_sh : (upPair f t₀ ε k).2 < Real.toNNReal (s + h) := by
      obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc hτ_lt.le hf.continuousOn
        ⟨by linarith [hτ0, hε], hgt.le⟩
      have hu_lt : u < Real.toNNReal (s + h) :=
        lt_of_le_of_ne hu.2 fun he => by rw [he] at hfu; linarith
      have hbu : (upPair f t₀ ε k).2 ≤ u := by
        have haku : (upPair f t₀ ε k).1 ≤ u :=
          NNReal.coe_le_coe.mp ((show ((upPair f t₀ ε k).1 : ℝ) ≤ τ from hak_le).trans hu.1)
        revert haku
        cases k with
        | zero =>
          intro haku
          exact (nextHit_spec hf ε (nextZero_spec hf zero_le).2.1).2.2.1 u
            ⟨haku, hu.2.trans hsh_le⟩ hfu.ge
        | succ m =>
          intro haku
          exact (nextHit_spec hf ε (nextZero_spec hf (upPair_mono hf t₀ ε m).2.1).2.1).2.2.1 u
            ⟨haku, hu.2.trans hsh_le⟩ hfu.ge
      exact lt_of_le_of_lt hbu hu_lt
    simp only [mem_iUnion, Finset.mem_range]
    refine ⟨k, hk_lt, ?_, ?_⟩
    · have : ((upPair f t₀ ε k).2 : ℝ) < s + h := by
        have h1 : ((upPair f t₀ ε k).2 : ℝ) < (Real.toNNReal (s + h) : ℝ) := hbk_lt_sh
        rwa [Real.coe_toNNReal _ hsh0] at h1
      linarith
    · have h1 : s ≤ (τ : ℝ) := by
        have : (Real.toNNReal s : ℝ) ≤ (τ : ℝ) := hsτ
        rwa [Real.coe_toNNReal s hs.1] at this
      exact lt_of_le_of_lt h1 hτ_lt_bk
  have hvol_le : volume {s : ℝ | s ∈ Icc 0 ((t₀ : ℝ) - h) ∧
      hitZeroTime X (Real.toNNReal s) ω < ((Real.toNNReal (s + h) : ℝ≥0) : ℝ≥0∞) ∧
      ε < X ω (Real.toNNReal (s + h))} ≤
      ∑ k ∈ Finset.range N,
        volume (Ioo (((upPair f t₀ ε k).2 : ℝ) - h) ((upPair f t₀ ε k).2 : ℝ)) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
  have hsum_val : (∑ k ∈ Finset.range N,
      volume (Ioo (((upPair f t₀ ε k).2 : ℝ) - h) ((upPair f t₀ ε k).2 : ℝ))) =
      ENNReal.ofReal (h * (N : ℝ)) := by
    simp only [Real.volume_Ioo, sub_sub_cancel, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul hh0.le, ENNReal.ofReal_natCast, mul_comm]
  rw [hsum_val] at hvol_le
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

open scoped Classical in
/-- Discrete dyadic upcrossing times on `dyadGrid t₀ n j` (`j = 0, ..., 2^n`). -/
noncomputable def dyadNextZero (f : ℝ≥0 → ℝ) (t₀ : ℝ≥0) (n a : ℕ) : ℕ :=
  if h : ∃ j : Fin (2 ^ n + 1), a ≤ j.1 ∧ ¬ ratPosIcc (dyadGrid t₀ n a) (dyadGrid t₀ n j.1) f
  then Nat.find (show ∃ j : ℕ, j ≤ 2 ^ n ∧ a ≤ j ∧
      ¬ ratPosIcc (dyadGrid t₀ n a) (dyadGrid t₀ n j) f from
    let ⟨j, h1, h2⟩ := h; ⟨j.1, Nat.lt_succ_iff.mp j.2, h1, h2⟩)
  else max a (2 ^ n + 1)

open scoped Classical in
noncomputable def dyadNextHit (f : ℝ≥0 → ℝ) (t₀ : ℝ≥0) (ε : ℝ) (n a : ℕ) : ℕ :=
  if h : ∃ j : Fin (2 ^ n), a ≤ j.1 ∧ ε / 2 ≤ f (dyadGrid t₀ n j.1)
  then Nat.find (show ∃ j : ℕ, j < 2 ^ n ∧ a ≤ j ∧ ε / 2 ≤ f (dyadGrid t₀ n j) from
    let ⟨j, h1, h2⟩ := h; ⟨j.1, j.2, h1, h2⟩)
  else 2 ^ n

noncomputable def dyadUpPair (f : ℝ≥0 → ℝ) (t₀ : ℝ≥0) (ε : ℝ) (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => let a := dyadNextZero f t₀ n 0; (a, dyadNextHit f t₀ ε n a)
  | k + 1 => let a := dyadNextZero f t₀ n (dyadUpPair f t₀ ε n k).2
             (a, dyadNextHit f t₀ ε n a)

lemma dyadNextZero_props (f : ℝ≥0 → ℝ) (t₀ : ℝ≥0) (n a : ℕ) :
    a ≤ dyadNextZero f t₀ n a ∧
      (∀ j ≤ 2 ^ n, a ≤ j → ¬ ratPosIcc (dyadGrid t₀ n a) (dyadGrid t₀ n j) f →
        dyadNextZero f t₀ n a ≤ j) ∧
      (dyadNextZero f t₀ n a ≤ 2 ^ n →
        ¬ ratPosIcc (dyadGrid t₀ n a) (dyadGrid t₀ n (dyadNextZero f t₀ n a)) f) := by
  classical
  unfold dyadNextZero
  split_ifs with hex
  · have hsp := Nat.find_spec (show ∃ j : ℕ, j ≤ 2 ^ n ∧ a ≤ j ∧
        ¬ ratPosIcc (dyadGrid t₀ n a) (dyadGrid t₀ n j) f from
      let ⟨j, h1, h2⟩ := hex; ⟨j.1, Nat.lt_succ_iff.mp j.2, h1, h2⟩)
    exact ⟨hsp.2.1, fun j hj1 hj2 hj3 => Nat.find_min' _ ⟨hj1, hj2, hj3⟩, fun _ => hsp.2.2⟩
  · exact ⟨le_max_left _ _,
      fun j hj1 hj2 hj3 => absurd ⟨⟨j, Nat.lt_succ_of_le hj1⟩, hj2, hj3⟩ hex,
      fun h => by have := le_max_right a (2 ^ n + 1); omega⟩

lemma dyadNextHit_props (f : ℝ≥0 → ℝ) (t₀ : ℝ≥0) (ε : ℝ) (n a : ℕ) :
    dyadNextHit f t₀ ε n a ≤ 2 ^ n ∧
      (dyadNextHit f t₀ ε n a < 2 ^ n →
        a ≤ dyadNextHit f t₀ ε n a ∧ ε / 2 ≤ f (dyadGrid t₀ n (dyadNextHit f t₀ ε n a))) ∧
      (∀ j < 2 ^ n, a ≤ j → ε / 2 ≤ f (dyadGrid t₀ n j) → dyadNextHit f t₀ ε n a ≤ j) := by
  classical
  unfold dyadNextHit
  split_ifs with hex
  · have hsp := Nat.find_spec (show ∃ j : ℕ, j < 2 ^ n ∧ a ≤ j ∧ ε / 2 ≤ f (dyadGrid t₀ n j) from
      let ⟨j, h1, h2⟩ := hex; ⟨j.1, j.2, h1, h2⟩)
    exact ⟨hsp.1.le, fun _ => ⟨hsp.2.1, hsp.2.2⟩,
      fun j hj1 hj2 hj3 => Nat.find_min' _ ⟨hj1, hj2, hj3⟩⟩
  · exact ⟨le_rfl, fun h => absurd h (lt_irrefl _),
      fun j hj1 hj2 hj3 => absurd ⟨⟨j, hj1⟩, hj2, hj3⟩ hex⟩

lemma dyadUpPair_measurableSet_past {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ℝ≥0 → ℝ}
    (hX : IsContinuousNonnegProcess X) (t₀ : ℝ≥0) (ε : ℝ) (n : ℕ) :
    ∀ (k j : ℕ),
      (j ≤ 2 ^ n → MeasurableSet[pastSigma X (dyadGrid t₀ n j)]
        {ω | (dyadUpPair (X ω) t₀ ε n k).1 = j}) ∧
      (j < 2 ^ n → MeasurableSet[pastSigma X (dyadGrid t₀ n j)]
        {ω | (dyadUpPair (X ω) t₀ ε n k).2 = j}) := by
  have hnz : ∀ (a j : ℕ), a ≤ j → j ≤ 2 ^ n →
      MeasurableSet[pastSigma X (dyadGrid t₀ n j)] {ω | dyadNextZero (X ω) t₀ n a = j} := by
    intro a j haj hj
    have heq : {ω | dyadNextZero (X ω) t₀ n a = j} =
        ({ω | ∀ u ∈ Icc (dyadGrid t₀ n a) (dyadGrid t₀ n j), 0 < X ω u})ᶜ ∩
          ⋂ (i : Fin j), if a ≤ i.1 then
            {ω | ∀ u ∈ Icc (dyadGrid t₀ n a) (dyadGrid t₀ n i.1), 0 < X ω u} else univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iInter]
      have hp := dyadNextZero_props (X ω) t₀ n a
      constructor
      · intro h
        refine ⟨?_, fun i => ?_⟩
        · rw [pos_on_Icc_iff_ratPosIcc (hX.1 ω) (dyadGrid_mono t₀ n haj)]
          have := hp.2.2 (h ▸ hj); rwa [h] at this
        · split_ifs with hai
          · rw [mem_ofPred_eq, pos_on_Icc_iff_ratPosIcc (hX.1 ω) (dyadGrid_mono t₀ n hai)]
            by_contra hni
            have := hp.2.1 i.1 (i.2.le.trans hj) hai hni
            omega
          · trivial
      · rintro ⟨hnj, hprev⟩
        rw [pos_on_Icc_iff_ratPosIcc (hX.1 ω) (dyadGrid_mono t₀ n haj)] at hnj
        refine le_antisymm (hp.2.1 j hj haj hnj) ?_
        by_contra hlt; push Not at hlt
        have hai : a ≤ dyadNextZero (X ω) t₀ n a := by
          have := hp.2.2 (hlt.le.trans hj)
          by_contra hna
          classical
          have hdef : dyadNextZero (X ω) t₀ n a = dyadNextZero (X ω) t₀ n a := rfl
          conv_rhs at hdef => unfold dyadNextZero
          split_ifs at hdef with hex
          · have hsp := (Nat.find_spec (show ∃ m : ℕ, m ≤ 2 ^ n ∧ a ≤ m ∧
                ¬ ratPosIcc (dyadGrid t₀ n a) (dyadGrid t₀ n m) (X ω) from
              let ⟨m, h1, h2⟩ := hex; ⟨m.1, Nat.lt_succ_iff.mp m.2, h1, h2⟩)).2.1
            rw [hdef] at hna; exact hna hsp
          · omega
        have hi := hprev ⟨dyadNextZero (X ω) t₀ n a, hlt⟩
        simp only [hai, ↓reduceIte, mem_ofPred_eq] at hi
        rw [pos_on_Icc_iff_ratPosIcc (hX.1 ω) (dyadGrid_mono t₀ n hai)] at hi
        exact hp.2.2 (hlt.le.trans hj) hi
    rw [heq]
    refine (measurableSet_pos_Icc_past hX (dyadGrid_mono t₀ n haj) le_rfl).compl.inter
      (MeasurableSet.iInter fun i => ?_)
    split_ifs with hai
    · exact measurableSet_pos_Icc_past hX (dyadGrid_mono t₀ n hai) (dyadGrid_mono t₀ n i.2.le)
    · exact MeasurableSet.univ
  have hnh : ∀ (a j : ℕ), a ≤ j → j < 2 ^ n →
      MeasurableSet[pastSigma X (dyadGrid t₀ n j)] {ω | dyadNextHit (X ω) t₀ ε n a = j} := by
    intro a j haj hj
    have heq : {ω | dyadNextHit (X ω) t₀ ε n a = j} =
        {ω | ε / 2 ≤ X ω (dyadGrid t₀ n j)} ∩
          ⋂ (i : Fin j), if a ≤ i.1 then ({ω | ε / 2 ≤ X ω (dyadGrid t₀ n i.1)})ᶜ else univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
      have hp := dyadNextHit_props (X ω) t₀ ε n a
      constructor
      · intro h
        refine ⟨by have := (hp.2.1 (h ▸ hj)).2; rwa [h] at this, fun i => ?_⟩
        split_ifs with hai
        · simp only [mem_compl_iff, mem_ofPred_eq]; intro hge
          have := hp.2.2 i.1 (i.2.trans hj) hai hge; omega
        · trivial
      · rintro ⟨hge, hprev⟩
        refine le_antisymm (hp.2.2 j hj haj hge) ?_
        by_contra hlt; push Not at hlt
        obtain ⟨hai, hgei⟩ := hp.2.1 (hlt.trans hj)
        have hi := hprev ⟨_, hlt⟩
        simp only [hai, ↓reduceIte, mem_compl_iff, mem_ofPred_eq] at hi
        exact hi hgei
    rw [heq]
    refine (comap_le_pastSigma X le_rfl _ ⟨Ici _, measurableSet_Ici, rfl⟩).inter
      (MeasurableSet.iInter fun i => ?_)
    split_ifs
    · exact (comap_le_pastSigma X (dyadGrid_mono t₀ n i.2.le) _ ⟨Ici _, measurableSet_Ici, rfl⟩).compl
    · exact MeasurableSet.univ
  intro k
  induction k with
  | zero =>
    intro j
    refine ⟨fun hj => hnz 0 j (Nat.zero_le j) hj, fun hj => ?_⟩
    have heq : {ω | (dyadUpPair (X ω) t₀ ε n 0).2 = j} =
        ⋃ (a : Fin (j + 1)), {ω | (dyadUpPair (X ω) t₀ ε n 0).1 = a.1} ∩
          {ω | dyadNextHit (X ω) t₀ ε n a.1 = j} := by
      ext ω; simp only [dyadUpPair, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      constructor
      · intro h
        have ha := (dyadNextHit_props (X ω) t₀ ε n (dyadNextZero (X ω) t₀ n 0)).2.1 (h ▸ hj)
        exact ⟨⟨_, Nat.lt_succ_of_le (h ▸ ha.1)⟩, rfl, h⟩
      · rintro ⟨a, ha, hb⟩; rw [ha]; exact hb
    rw [heq]
    exact MeasurableSet.iUnion fun a =>
      (pastSigma_mono X (dyadGrid_mono t₀ n (Nat.lt_succ_iff.mp a.2)) _
        (hnz 0 a.1 (Nat.zero_le _) ((Nat.lt_succ_iff.mp a.2).trans hj.le))).inter
      (hnh a.1 j (Nat.lt_succ_iff.mp a.2) hj)
  | succ k ih =>
    intro j
    have ha_m : ∀ m ≤ 2 ^ n, MeasurableSet[pastSigma X (dyadGrid t₀ n m)]
        {ω | (dyadUpPair (X ω) t₀ ε n (k + 1)).1 = m} := fun m hm => by
      have heq : {ω | (dyadUpPair (X ω) t₀ ε n (k + 1)).1 = m} =
          ⋃ (b : Fin (m + 1)),
            if hb : b.1 < 2 ^ n then
              {ω | (dyadUpPair (X ω) t₀ ε n k).2 = b.1} ∩
                {ω | dyadNextZero (X ω) t₀ n b.1 = m}
            else if b.1 = 2 ^ n ∧ m = 2 ^ n then
              {ω | (dyadUpPair (X ω) t₀ ε n k).2 = 2 ^ n} ∩
                {ω | dyadNextZero (X ω) t₀ n (2 ^ n) = 2 ^ n}
            else ∅ := by
        ext ω; simp only [dyadUpPair, mem_ofPred_eq, mem_iUnion]
        constructor
        · intro h
          set b₀ := (dyadUpPair (X ω) t₀ ε n k).2
          have hb_le : b₀ ≤ m := by
            unfold dyadNextZero at h
            split_ifs at h with hex
            · classical
              subst h
              exact (Nat.find_spec (show ∃ r : ℕ, r ≤ 2 ^ n ∧ b₀ ≤ r ∧
                  ¬ ratPosIcc (dyadGrid t₀ n b₀) (dyadGrid t₀ n r) (X ω) from
                let ⟨r, h1, h2⟩ := hex; ⟨r.1, Nat.lt_succ_iff.mp r.2, h1, h2⟩)).2.1
            · omega
          refine ⟨⟨b₀, Nat.lt_succ_of_le hb_le⟩, ?_⟩
          rcases lt_or_eq_of_le (hb_le.trans hm) with hblt | hbeq
          · simp [hblt, b₀, h]
          · have hm_eq : m = 2 ^ n := le_antisymm hm (hbeq ▸ hb_le)
            have hnlt : ¬ (b₀ < 2 ^ n) := by omega
            have hh' : dyadNextZero (X ω) t₀ n (2 ^ n) = 2 ^ n := by
              simpa only [b₀, hbeq, hm_eq] using h
            have h2n : ¬ (2 ^ n < 2 ^ n) := lt_irrefl _
            simp only [b₀, hbeq, hm_eq, h2n, ↓reduceDIte, ↓reduceIte, and_self]
            exact ⟨hbeq, hh'⟩
        · rintro ⟨b, hb⟩
          split_ifs at hb with h1 h2
          · rw [hb.1]; exact hb.2
          · rw [hb.1, h2.2]; exact hb.2
          · exact absurd hb id
      rw [heq]
      refine MeasurableSet.iUnion fun b => ?_
      have hbm : b.1 ≤ m := Nat.lt_succ_iff.mp b.2
      split_ifs with h1 h2
      · exact (pastSigma_mono X (dyadGrid_mono t₀ n hbm) _ ((ih b.1).2 h1)).inter (hnz b.1 m hbm hm)
      · have hb2 : MeasurableSet[pastSigma X (dyadGrid t₀ n m)]
            {ω | (dyadUpPair (X ω) t₀ ε n k).2 = 2 ^ n} := by
          have : {ω | (dyadUpPair (X ω) t₀ ε n k).2 = 2 ^ n} =
              (⋃ (i : Fin (2 ^ n)), {ω | (dyadUpPair (X ω) t₀ ε n k).2 = i.1})ᶜ := by
            ext ω; simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion]
            have hle : (dyadUpPair (X ω) t₀ ε n k).2 ≤ 2 ^ n := by
              cases k <;> exact (dyadNextHit_props (X ω) t₀ ε n _).1
            exact ⟨fun h ⟨i, hi⟩ => i.2.ne (hi.symm.trans h),
                   fun h => le_antisymm hle (by
                     by_contra hlt; push Not at hlt; exact h ⟨⟨_, hlt⟩, rfl⟩)⟩
          rw [this]
          have hm2 : m = 2 ^ n := h2.2
          have hun : MeasurableSet[pastSigma X (dyadGrid t₀ n m)]
              (⋃ (i : Fin (2 ^ n)), {ω | (dyadUpPair (X ω) t₀ ε n k).2 = i.1}) :=
            @MeasurableSet.iUnion Ω (Fin (2 ^ n)) (pastSigma X (dyadGrid t₀ n m)) _ _ fun i =>
              pastSigma_mono X (dyadGrid_mono t₀ n (i.2.le.trans hm2.symm.le)) _ ((ih i.1).2 i.2)
          exact hun.compl
        have hnz2 : MeasurableSet[pastSigma X (dyadGrid t₀ n m)]
            {ω | dyadNextZero (X ω) t₀ n (2 ^ n) = 2 ^ n} := by
          rw [h2.2]; exact hnz (2 ^ n) (2 ^ n) le_rfl le_rfl
        exact hb2.inter hnz2
      · exact @MeasurableSet.empty Ω (pastSigma X (dyadGrid t₀ n m))
    refine ⟨ha_m j, fun hj => ?_⟩
    have heq : {ω | (dyadUpPair (X ω) t₀ ε n (k + 1)).2 = j} =
        ⋃ (a : Fin (j + 1)), {ω | (dyadUpPair (X ω) t₀ ε n (k + 1)).1 = a.1} ∩
          {ω | dyadNextHit (X ω) t₀ ε n a.1 = j} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      constructor
      · intro h
        change dyadNextHit (X ω) t₀ ε n (dyadUpPair (X ω) t₀ ε n (k + 1)).1 = j at h
        have ha := (dyadNextHit_props (X ω) t₀ ε n (dyadUpPair (X ω) t₀ ε n (k + 1)).1).2.1
          (h ▸ hj)
        exact ⟨⟨_, Nat.lt_succ_of_le (h ▸ ha.1)⟩, rfl, h⟩
      · rintro ⟨a, ha, hb⟩
        change dyadNextHit (X ω) t₀ ε n (dyadUpPair (X ω) t₀ ε n (k + 1)).1 = j
        rw [ha]; exact hb
    rw [heq]
    exact MeasurableSet.iUnion fun a =>
      (pastSigma_mono X (dyadGrid_mono t₀ n (Nat.lt_succ_iff.mp a.2)) _
        (ha_m a.1 ((Nat.lt_succ_iff.mp a.2).trans hj.le))).inter
      (hnh a.1 j (Nat.lt_succ_iff.mp a.2) hj)

/-- Simple Markov property extended to the future hitting event `{hitZeroTime X T ω ≤ T + t₀}`:
from `IsMarkovProcess P X` + `HasStoppedBesselLaw`, for any `E ∈ pastSigma X T` with
`∀ ω ∈ E, ε / 2 ≤ X ω T`, `P(E ∩ {hitZeroTime X T ≤ T + t₀}) ≤ (1 - q) P(E)`. -/
lemma markov_future_setIntegral {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0 → ℝ} (hM : IsMarkovProcess P X)
    (s : ℝ≥0) {F : Set Ω} (hF : MeasurableSet[futureSigma X s] F) :
    P[F.indicator (fun _ : Ω => (1 : ℝ)) | pastSigma X s] =ᵐ[P]
      P[F.indicator (fun _ : Ω => (1 : ℝ)) |
        MeasurableSpace.comap (fun ω => X ω s) inferInstance] := by
  have hX := hM.1
  -- Step 1: single-time bounded measurable `g (X ω t)` for `s ≤ t`
  have hsingle : ∀ (s t : ℝ≥0), s ≤ t → ∀ (g : ℝ → ℝ), Measurable g →
      (∀ x, |g x| ≤ 1) →
      P[fun ω => g (X ω t) | pastSigma X s] =ᵐ[P]
        P[fun ω => g (X ω t) | MeasurableSpace.comap (fun ω => X ω s) inferInstance] := by
    intro s t hst g hgm hgbd
    have hps := pastSigma_le hX s
    -- Quantize g_n x = ⌊g x * 2^n⌋ / 2^n (values in [-2^(n+1), 2^(n+1)] / 2^n)
    let gn : ℕ → ℝ → ℝ := fun n x => (⌊g x * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n
    have hgn_ae : ∀ n, P[fun ω => gn n (X ω t) | pastSigma X s] =ᵐ[P]
        P[fun ω => gn n (X ω t) | MeasurableSpace.comap (fun ω => X ω s) inferInstance] := by
      intro n
      let rng : Finset ℤ := Finset.Icc (-(2 * 2 ^ n : ℤ)) (2 * 2 ^ n : ℤ)
      have hmem : ∀ x, ⌊g x * (2 : ℝ) ^ n⌋ ∈ rng := fun x => by
        simp only [rng, Finset.mem_Icc]
        have h1 := abs_le.mp (hgbd x)
        have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        exact ⟨Int.le_floor.mpr (by push_cast; nlinarith),
               Int.floor_le_iff.mpr (by push_cast; nlinarith)⟩
      let Ak : ℤ → Set ℝ := fun k => {x | ⌊g x * (2 : ℝ) ^ n⌋ = k}
      have hAk : ∀ k, MeasurableSet (Ak k) := fun k =>
        (Int.measurable_floor.comp (hgm.mul_const _)) (measurableSet_singleton k)
      have hsum : (fun ω => gn n (X ω t)) =
          ∑ k ∈ rng, fun ω => ((k : ℝ) / (2 : ℝ) ^ n) *
            (Ak k).indicator (fun _ : ℝ => (1 : ℝ)) (X ω t) := by
        ext ω; rw [Finset.sum_apply]; symm
        rw [Finset.sum_eq_single ⌊g (X ω t) * (2 : ℝ) ^ n⌋]
        · simp [gn, Ak]
        · intro b _ hb; simp [Ak, hb.symm]
        · intro h; exact absurd (hmem (X ω t)) h
      have hik : ∀ k : ℤ, Integrable (fun ω => ((k : ℝ) / (2 : ℝ) ^ n) *
          (Ak k).indicator (fun _ : ℝ => (1 : ℝ)) (X ω t)) P := fun k =>
        ((integrable_const (1 : ℝ)).indicator ((hAk k).preimage (hX.2.2 t))).const_mul _
      have hik1 : ∀ k : ℤ, Integrable (fun ω =>
          (Ak k).indicator (fun _ : ℝ => (1 : ℝ)) (X ω t)) P := fun k =>
        (integrable_const (1 : ℝ)).indicator ((hAk k).preimage (hX.2.2 t))
      rw [hsum]
      have hterm_ae : ∀ k ∈ rng,
          P[fun ω => ((k : ℝ) / (2 : ℝ) ^ n) * (Ak k).indicator (fun _ => (1 : ℝ)) (X ω t) |
            pastSigma X s] =ᵐ[P]
          P[fun ω => ((k : ℝ) / (2 : ℝ) ^ n) * (Ak k).indicator (fun _ => (1 : ℝ)) (X ω t) |
            MeasurableSpace.comap (fun ω => X ω s) inferInstance] := fun k _ =>
        (condExp_smul ((k : ℝ) / (2 : ℝ) ^ n) _ _).trans
          (Filter.EventuallyEq.trans
            ((hM.2 s t hst (Ak k) (hAk k)).mono fun _ hω =>
              congrArg (((k : ℝ) / (2 : ℝ) ^ n) * ·) hω)
            (condExp_smul ((k : ℝ) / (2 : ℝ) ^ n) _ _).symm)
      have hs1 := condExp_finsetSum (μ := P) (s := rng) (fun k _ => hik k) (pastSigma X s)
      have hs2 := condExp_finsetSum (μ := P) (s := rng) (fun k _ => hik k)
        (MeasurableSpace.comap (fun ω => X ω s) inferInstance)
      filter_upwards [hs1, ae_eq_finset_sum rng hterm_ae, hs2] with ω h1 h2 h3
      rw [Finset.sum_apply] at h1 h3
      exact h1.trans (h2.trans h3.symm)
    -- Pass n → ∞ via set-integral equality for all G ∈ pastSigma X s
    have hps := pastSigma_le hX s
    have hcs := comap_le_ambient hX s
    have hgi : Integrable (fun ω => g (X ω t)) P :=
      Integrable.of_bound (hgm.comp (hX.2.2 t)).aestronglyMeasurable 1
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hgbd _)
    refine (ae_eq_condExp_of_forall_setIntegral_eq hps hgi
      (fun _ _ _ => integrable_condExp.integrableOn) (fun G hG _ => ?_)
      (stronglyMeasurable_condExp.mono (comap_le_pastSigma X le_rfl)).aestronglyMeasurable).symm
    have hgn_i : ∀ n, Integrable (fun ω => gn n (X ω t)) P := fun n =>
      Integrable.of_bound
        ((((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (Int.measurable_floor.comp (hgm.mul_const _))).div_const _).comp
          (hX.2.2 t)).aestronglyMeasurable 2
        (ae_of_all _ fun ω => by
          simp only [gn, Real.norm_eq_abs]; have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
          have h1 := abs_le.mp (hgbd (X ω t))
          have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          exact ⟨by nlinarith [Int.sub_one_lt_floor (g (X ω t) * (2 : ℝ) ^ n), h1.1, hp, hp1],
                 by nlinarith [Int.floor_le (g (X ω t) * (2 : ℝ) ^ n), h1.2, hp, hp1]⟩)
    have hgn_G : ∀ n, ∫ ω in G, P[fun ω => gn n (X ω t) |
        MeasurableSpace.comap (fun ω => X ω s) inferInstance] ω ∂P =
        ∫ ω in G, gn n (X ω t) ∂P := fun n => by
      rw [setIntegral_congr_ae (hps G hG) ((hgn_ae n).symm.mono fun ω h _ => h),
          setIntegral_condExp hps (hgn_i n) hG]
    have hgn_pt : ∀ ω, Tendsto (fun n => gn n (X ω t)) atTop (𝓝 (g (X ω t))) := fun ω => by
      have hlow : Tendsto (fun n : ℕ => g (X ω t) - 1 / (2 : ℝ) ^ n) atTop (𝓝 (g (X ω t))) := by
        simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
        (fun n => by
          simp only [gn]; have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          rw [sub_div' hp.ne', div_le_div_iff_of_pos_right hp]
          linarith [Int.sub_one_lt_floor (g (X ω t) * (2 : ℝ) ^ n)])
        (fun n => by
          simp only [gn]; have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          rw [div_le_iff₀ hp]; exact Int.floor_le _)
    have hR_lim : Tendsto (fun n => ∫ ω in G, gn n (X ω t) ∂P) atTop
        (𝓝 (∫ ω in G, g (X ω t) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
        (fun n => (hgn_i n).aestronglyMeasurable.restrict) (integrable_const _).integrableOn
        (fun n => ae_of_all _ fun ω => by
          simp only [gn, Real.norm_eq_abs]; have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
          have h1 := abs_le.mp (hgbd (X ω t))
          have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          exact ⟨by nlinarith [Int.sub_one_lt_floor (g (X ω t) * (2 : ℝ) ^ n), h1.1, hp, hp1],
                 by nlinarith [Int.floor_le (g (X ω t) * (2 : ℝ) ^ n), h1.2, hp, hp1]⟩)
        (ae_of_all _ hgn_pt)
    -- Also ‖P[gn - g | comap]‖₁ ≤ ‖gn - g‖₁ → 0
    have hL_lim : Tendsto (fun n => ∫ ω in G, P[fun ω => gn n (X ω t) |
        MeasurableSpace.comap (fun ω => X ω s) inferInstance] ω ∂P) atTop
        (𝓝 (∫ ω in G, P[fun ω => g (X ω t) |
          MeasurableSpace.comap (fun ω => X ω s) inferInstance] ω ∂P)) := by
      have hl1 : Tendsto (fun n => ∫ ω, ‖gn n (X ω t) - g (X ω t)‖ ∂P) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n => ∫ ω, ‖gn n (X ω t) - g (X ω t)‖ ∂P) atTop
            (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) :=
          tendsto_integral_of_dominated_convergence (fun _ => (3 : ℝ))
          (fun n => ((hgn_i n).sub hgi).norm.aestronglyMeasurable) (integrable_const 3)
          (fun n => ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_norm]
            refine (norm_sub_le _ _).trans ?_
            simp only [gn, Real.norm_eq_abs]
            have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
            have h1 := abs_le.mp (hgbd (X ω t))
            have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
            have h2 : |((⌊g (X ω t) * (2 : ℝ) ^ n⌋ : ℝ)) / (2 : ℝ) ^ n| ≤ 2 := by
              rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
              have h1 := abs_le.mp (hgbd (X ω t))
              have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
              exact ⟨by nlinarith [Int.sub_one_lt_floor (g (X ω t) * (2 : ℝ) ^ n), h1.1, hp, hp1],
                     by nlinarith [Int.floor_le (g (X ω t) * (2 : ℝ) ^ n), h1.2, hp, hp1]⟩
            linarith [hgbd (X ω t)])
          (ae_of_all _ fun ω => by
            simpa only [sub_self, norm_zero] using
              ((hgn_pt ω).sub (tendsto_const_nhds (x := g (X ω t)))).norm)
        simpa only [integral_zero] using h0
      refine Metric.tendsto_nhds.mpr fun ρ hρ => ?_
      filter_upwards [Metric.tendsto_nhds.mp hl1 ρ hρ] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hn
      rw [Real.dist_eq, ← integral_sub integrable_condExp.integrableOn integrable_condExp.integrableOn]
      have hsub_ce := condExp_sub (hgn_i n) hgi (MeasurableSpace.comap (fun ω => X ω s) inferInstance)
      calc |∫ ω in G, (P[fun ω => gn n (X ω t) | MeasurableSpace.comap (fun ω => X ω s) inferInstance] ω -
              P[fun ω => g (X ω t) | MeasurableSpace.comap (fun ω => X ω s) inferInstance] ω) ∂P|
          = |∫ ω in G, P[fun ω => gn n (X ω t) - g (X ω t) |
              MeasurableSpace.comap (fun ω => X ω s) inferInstance] ω ∂P| := by
            exact congrArg abs (setIntegral_congr_ae (hps G hG) (hsub_ce.symm.mono fun ω h _ => h))
        _ ≤ ∫ ω in G, ‖P[fun ω => gn n (X ω t) - g (X ω t) |
              MeasurableSpace.comap (fun ω => X ω s) inferInstance] ω‖ ∂P :=
            (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
        _ ≤ ∫ ω, ‖P[fun ω => gn n (X ω t) - g (X ω t) |
              MeasurableSpace.comap (fun ω => X ω s) inferInstance] ω‖ ∂P :=
            setIntegral_le_integral integrable_condExp.norm (ae_of_all _ fun _ => norm_nonneg _)
        _ ≤ ∫ ω, ‖gn n (X ω t) - g (X ω t)‖ ∂P := integral_norm_condExp_le _
        _ < ρ := hn
    exact tendsto_nhds_unique hL_lim ((funext hgn_G) ▸ hR_lim)
  -- Step 1b: helper extracting a Borel function `w : ℝ → ℝ` with `|w| ≤ 1` for `P[h | comap X_t]`
  have factor_comap : ∀ (t : ℝ≥0) (h : Ω → ℝ), Integrable h P → (∀ ω, 0 ≤ h ω ∧ h ω ≤ 1) →
      ∃ w : ℝ → ℝ, Measurable w ∧ (∀ x, |w x| ≤ 1) ∧
        P[h | MeasurableSpace.comap (fun ω => X ω t) inferInstance] =ᵐ[P] fun ω => w (X ω t) := by
    intro t h hhi hhbd
    let μ : Measure ℝ := Measure.map (fun ω => X ω t) P
    have _ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (hX.2.2 t).aemeasurable
    let ν : Measure ℝ := Measure.map (fun ω => X ω t) (P.withDensity fun ω => ENNReal.ofReal (h ω))
    have hν_le : ν ≤ μ := Measure.le_iff.mpr fun B hB => by
      rw [Measure.map_apply (hX.2.2 t) hB, Measure.map_apply (hX.2.2 t) hB,
          withDensity_apply _ (hB.preimage (hX.2.2 t))]
      calc ∫⁻ ω in (fun ω => X ω t) ⁻¹' B, ENNReal.ofReal (h ω) ∂P
          ≤ ∫⁻ _ in (fun ω => X ω t) ⁻¹' B, (1 : ℝ≥0∞) ∂P :=
            lintegral_mono fun ω => by simpa using ENNReal.ofReal_le_ofReal (hhbd ω).2
        _ = P ((fun ω => X ω t) ⁻¹' B) := by simp
    have _ : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hν_le
    have hν_ac : ν ≪ μ := Measure.absolutelyContinuous_of_le hν_le
    let w : ℝ → ℝ := fun x => min 1 ((ν.rnDeriv μ x).toReal)
    have hwm : Measurable w := measurable_const.min (ν.measurable_rnDeriv μ).ennreal_toReal
    have hwbd : ∀ x, |w x| ≤ 1 := fun x => by
      rw [abs_of_nonneg (le_min zero_le_one ENNReal.toReal_nonneg)]; exact min_le_left _ _
    have hwrn_le1 : ∀ᵐ x ∂μ, ν.rnDeriv μ x ≤ 1 := by
      have hwd : μ.withDensity (ν.rnDeriv μ) = ν := Measure.withDensity_rnDeriv_eq ν μ hν_ac
      have hrm := ν.measurable_rnDeriv μ
      have hBn : ∀ n : ℕ, μ {x | 1 + (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) ≤ ν.rnDeriv μ x} = 0 := fun n => by
        set c : ℝ≥0∞ := 1 + (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)
        set B : Set ℝ := {x | c ≤ ν.rnDeriv μ x}
        have hBm : MeasurableSet B := measurableSet_Ici.preimage hrm
        have hle : c * μ B ≤ 1 * μ B := by
          rw [one_mul]
          calc c * μ B = ∫⁻ _ in B, c ∂μ := by rw [setLIntegral_const]
            _ ≤ ∫⁻ x in B, ν.rnDeriv μ x ∂μ := setLIntegral_mono' hBm fun _ hx => hx
            _ = ν B := by rw [← withDensity_apply _ hBm, hwd]
            _ ≤ μ B := hν_le B
        by_contra hne
        have hlt : 1 * μ B < c * μ B := by
          dsimp only [c]; rw [add_mul]
          exact ENNReal.lt_add_right (by simpa only [one_mul] using measure_ne_top μ B)
            (mul_ne_zero (ENNReal.div_ne_zero.mpr ⟨one_ne_zero, by simp⟩) hne)
        exact (hlt.trans_le hle).false
      have hsub : {x | ¬ ν.rnDeriv μ x ≤ 1} ⊆
          ⋃ n : ℕ, {x | 1 + (1 : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) ≤ ν.rnDeriv μ x} := by
        intro x hx; rw [mem_ofPred_eq, not_le] at hx; rw [mem_iUnion]
        by_cases htop : ν.rnDeriv μ x = ⊤
        · exact ⟨0, by simp [htop]⟩
        · have hpos : (0 : ℝ) < (ν.rnDeriv μ x).toReal - 1 := by
            have : (1 : ℝ) < (ν.rnDeriv μ x).toReal := by
              simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr hx
            linarith
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
          refine ⟨n, ?_⟩
          rw [mem_ofPred_eq, ← ENNReal.ofReal_toReal htop]
          have heq : (1 : ℝ≥0∞) + 1 / ((n : ℝ≥0∞) + 1) = ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)) := by
            rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
                ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
                ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
                ENNReal.ofReal_one]
          rw [heq]; exact ENNReal.ofReal_le_ofReal (by linarith)
      exact measure_mono_null hsub (measure_iUnion_null hBn)
    have hwae : (fun ω => w (X ω t)) =ᵐ[P] fun ω => (ν.rnDeriv μ (X ω t)).toReal := by
      have h1 : ∀ᵐ ω ∂P, ν.rnDeriv μ (X ω t) ≤ 1 :=
        ae_of_ae_map (hX.2.2 t).aemeasurable hwrn_le1
      filter_upwards [h1] with ω hω
      simp only [w]
      exact min_eq_right (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hω)
    refine ⟨w, hwm, hwbd, ?_⟩
    have hct := comap_le_ambient hX t
    refine (ae_eq_condExp_of_forall_setIntegral_eq hct hhi
      (fun _ _ _ => (Integrable.of_bound (hwm.comp (hX.2.2 t)).aestronglyMeasurable 1
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hwbd _)).integrableOn)
      (fun G hG _ => ?_)
      (by
        have hm_c : Measurable[MeasurableSpace.comap (fun ω => X ω t) inferInstance]
            (fun ω => w (X ω t)) := hwm.comp (comap_measurable (fun ω => X ω t))
        exact hm_c.stronglyMeasurable.aestronglyMeasurable)).symm
    rcases hG with ⟨B, hB, rfl⟩
    have hwd : μ.withDensity (ν.rnDeriv μ) = ν := Measure.withDensity_rnDeriv_eq ν μ hν_ac
    have hlin : ∫⁻ ω in (fun ω => X ω t) ⁻¹' B, ENNReal.ofReal (w (X ω t)) ∂P =
        ∫⁻ ω in (fun ω => X ω t) ⁻¹' B, ENNReal.ofReal (h ω) ∂P := by
      have hae_of : (fun ω => ENNReal.ofReal (w (X ω t))) =ᵐ[P] fun ω => ν.rnDeriv μ (X ω t) := by
        filter_upwards [hwae, ae_of_ae_map (hX.2.2 t).aemeasurable hwrn_le1] with ω h1 h2
        rw [h1, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top h2)]
      calc ∫⁻ ω in (fun ω => X ω t) ⁻¹' B, ENNReal.ofReal (w (X ω t)) ∂P
          = ∫⁻ ω in (fun ω => X ω t) ⁻¹' B, ν.rnDeriv μ (X ω t) ∂P :=
            setLIntegral_congr_fun_ae (hB.preimage (hX.2.2 t)) (hae_of.mono fun ω h _ => h)
        _ = ∫⁻ x in B, ν.rnDeriv μ x ∂μ := by
            rw [← lintegral_indicator (hB.preimage (hX.2.2 t)), ← lintegral_indicator hB,
                lintegral_map ((ν.measurable_rnDeriv μ).indicator hB) (hX.2.2 t)]
            rfl
        _ = ν B := by rw [← withDensity_apply _ hB, hwd]
        _ = ∫⁻ ω in (fun ω => X ω t) ⁻¹' B, ENNReal.ofReal (h ω) ∂P := by
            rw [Measure.map_apply (hX.2.2 t) hB, withDensity_apply _ (hB.preimage (hX.2.2 t))]
    have hw_i : IntegrableOn (fun ω => w (X ω t)) ((fun ω => X ω t) ⁻¹' B) P :=
      (Integrable.of_bound (hwm.comp (hX.2.2 t)).aestronglyMeasurable 1
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hwbd _)).integrableOn
    have hw_nn : ∀ ω, 0 ≤ w (X ω t) := fun ω => le_min zero_le_one ENNReal.toReal_nonneg
    change ∫ ω in (fun ω => X ω t) ⁻¹' B, w (X ω t) ∂P =
      ∫ ω in (fun ω => X ω t) ⁻¹' B, h ω ∂P
    rw [← ENNReal.toReal_ofReal (integral_nonneg hw_nn),
        ofReal_integral_eq_lintegral_ofReal hw_i (ae_of_all _ hw_nn), hlin,
        ← ofReal_integral_eq_lintegral_ofReal hhi.integrableOn (ae_of_all _ fun ω => (hhbd ω).1),
        ENNReal.toReal_ofReal (integral_nonneg fun ω => (hhbd ω).1)]
  -- Step 2: finite cylinders ⋂_{i < k} {X_{t_i} ∈ A_i} with s ≤ t_0 ≤ ... ≤ t_{k-1}
  let cyls : Set (Set Ω) := {F | ∃ (k : ℕ) (ts : Fin k → ℝ≥0) (As : Fin k → Set ℝ),
    (∀ i, s ≤ ts i) ∧ Monotone ts ∧ (∀ i, MeasurableSet (As i)) ∧
    F = ⋂ i : Fin k, {ω | X ω (ts i) ∈ As i}}
  have hcyl_pi : IsPiSystem cyls := by
    rintro F₁ ⟨k₁, t₁, A₁, hs₁, _, hA₁, rfl⟩ F₂ ⟨k₂, t₂, A₂, hs₂, _, hA₂, rfl⟩ _
    -- Merge and sort (k₁ + k₂) times via Tuple.sort
    let rawT : Fin (k₁ + k₂) → ℝ≥0 := Fin.append t₁ t₂
    let rawA : Fin (k₁ + k₂) → Set ℝ := Fin.append A₁ A₂
    let σ := Tuple.sort rawT
    refine ⟨k₁ + k₂, rawT ∘ σ, rawA ∘ σ, fun i => ?_, Tuple.monotone_sort rawT, fun i => ?_, ?_⟩
    · simp only [Function.comp_def, rawT]
      exact Fin.addCases (motive := fun j => s ≤ Fin.append t₁ t₂ j) (fun j => by simpa using hs₁ j)
        (fun j => by simpa using hs₂ j) (σ i)
    · simp only [Function.comp_def, rawA]
      exact Fin.addCases (motive := fun j => MeasurableSet (Fin.append A₁ A₂ j))
        (fun j => by simpa using hA₁ j) (fun j => by simpa using hA₂ j) (σ i)
    · ext ω; simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, Function.comp_def]
      constructor
      · rintro ⟨h1, h2⟩ i
        refine Fin.addCases (m := k₁) (n := k₂)
          (motive := fun j => X ω (rawT j) ∈ rawA j)
          (fun a => by simpa [rawT, rawA] using h1 a)
          (fun b => by simpa [rawT, rawA] using h2 b) (σ i)
      · intro hall
        refine ⟨fun a => ?_, fun b => ?_⟩
        · have := hall (σ.symm (Fin.castAdd k₂ a))
          simpa [rawT, rawA] using this
        · have := hall (σ.symm (Fin.natAdd k₁ b))
          simpa [rawT, rawA] using this
  have hcyl_gen : futureSigma X s = MeasurableSpace.generateFrom cyls := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun t hst => ?_
      rintro F ⟨A, hA, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨1, fun _ => t, fun _ => A,
        fun _ => hst, monotone_const, fun _ => hA, ?_⟩
      ext ω; simp
    · refine MeasurableSpace.generateFrom_le ?_
      rintro F ⟨k, ts, As, hts, _, hAs, rfl⟩
      exact MeasurableSet.iInter fun i => comap_le_futureSigma X (hts i) _ ⟨As i, hAs i, rfl⟩
  -- Prove the Markov identity for sorted cylinders by induction on k (for ALL s simultaneously!)
  have hcyl_markov : ∀ (k : ℕ), ∀ (s₀ : ℝ≥0) (ts : Fin k → ℝ≥0) (As : Fin k → Set ℝ),
      (∀ i, s₀ ≤ ts i) → Monotone ts → (∀ i, MeasurableSet (As i)) →
      let F : Set Ω := ⋂ i : Fin k, {ω | X ω (ts i) ∈ As i}
      P[F.indicator (fun _ : Ω => (1 : ℝ)) | pastSigma X s₀] =ᵐ[P]
        P[F.indicator (fun _ : Ω => (1 : ℝ)) |
          MeasurableSpace.comap (fun ω => X ω s₀) inferInstance] := by
    intro k; induction k with
    | zero =>
      intro s₀ _ _ _ _ _ F
      have hFeq : F.indicator (fun _ : Ω => (1 : ℝ)) = fun _ => (1 : ℝ) := by
        ext ω; simp [F]
      rw [hFeq]
      exact Filter.EventuallyEq.of_eq ((condExp_const (pastSigma_le hX s₀) (1 : ℝ)).trans
        (condExp_const (comap_le_ambient hX s₀) (1 : ℝ)).symm)
    | succ k ih =>
      intro s₀ ts As hts hmono hAs F
      let t₀' := ts 0
      have hst0 : s₀ ≤ t₀' := hts 0
      let Ftail : Set Ω := ⋂ i : Fin k, {ω | X ω (ts i.succ) ∈ As i.succ}
      have hF_eq : F = {ω | X ω t₀' ∈ As 0} ∩ Ftail := by
        ext ω
        simp only [F, Ftail, t₀', mem_inter_iff, mem_iInter, mem_ofPred_eq]
        exact Fin.forall_fin_succ
      have hFtail_m : MeasurableSet Ftail :=
        MeasurableSet.iInter fun i => (hAs i.succ).preimage (hX.2.2 _)
      have hF0_m : MeasurableSet {ω | X ω t₀' ∈ As 0} := (hAs 0).preimage (hX.2.2 t₀')
      have hih := ih t₀' (fun i => ts i.succ) (fun i => As i.succ)
        (fun i => hmono (Fin.zero_le _)) (fun i j hij => hmono (Fin.succ_le_succ_iff.mpr hij))
        (fun i => hAs i.succ)
      obtain ⟨w, hwm, hwbd, hwae⟩ := factor_comap t₀' (Ftail.indicator fun _ => (1 : ℝ))
        ((integrable_const 1).indicator hFtail_m)
        (fun ω => by by_cases h : ω ∈ Ftail <;> simp [h])
      let g : ℝ → ℝ := fun x => (As 0).indicator (fun _ => (1 : ℝ)) x * w x
      have hgm : Measurable g := (measurable_const.indicator (hAs 0)).mul hwm
      have hgbd : ∀ x, |g x| ≤ 1 := fun x => by
        by_cases hx : x ∈ As 0
        · simp [g, hx, hwbd x]
        · simp [g, hx]
      have hcond_t0 : P[F.indicator (fun _ : Ω => (1 : ℝ)) | pastSigma X t₀'] =ᵐ[P]
          fun ω => g (X ω t₀') := by
        have hprod : F.indicator (fun _ : Ω => (1 : ℝ)) =
            fun ω => ({ω | X ω t₀' ∈ As 0}).indicator (fun _ => (1 : ℝ)) ω *
              Ftail.indicator (fun _ => (1 : ℝ)) ω := by
          ext ω; rw [hF_eq]; by_cases h1 : X ω t₀' ∈ As 0 <;> by_cases h2 : ω ∈ Ftail <;>
            simp [h1, h2]
        rw [hprod]
        have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := pastSigma X t₀')
          ((stronglyMeasurable_const.indicator (comap_le_pastSigma X le_rfl _ ⟨As 0, hAs 0, rfl⟩)))
          (((integrable_const (1 : ℝ)).indicator (hF_eq ▸ hF0_m.inter hFtail_m)).congr
            (ae_of_all _ (congrFun hprod)))
          ((integrable_const (1 : ℝ)).indicator hFtail_m)
        refine hpull.trans ?_
        filter_upwards [hih, hwae] with ω h1 h2
        have h12 : P[Ftail.indicator (fun _ : Ω => (1 : ℝ)) | pastSigma X t₀'] ω = w (X ω t₀') :=
          h1.trans h2
        by_cases hx : X ω t₀' ∈ As 0 <;> simp [g, hx, h12]
      have htower_p : P[F.indicator (fun _ : Ω => (1 : ℝ)) | pastSigma X s₀] =ᵐ[P]
          P[fun ω => g (X ω t₀') | pastSigma X s₀] :=
        (condExp_condExp_of_le (pastSigma_mono X hst0) (pastSigma_le hX t₀')).symm.trans
          (condExp_congr_ae hcond_t0)
      have htower_c : P[F.indicator (fun _ : Ω => (1 : ℝ)) |
          MeasurableSpace.comap (fun ω => X ω s₀) inferInstance] =ᵐ[P]
          P[fun ω => g (X ω t₀') |
            MeasurableSpace.comap (fun ω => X ω s₀) inferInstance] :=
        (condExp_condExp_of_le (comap_le_pastSigma X hst0) (pastSigma_le hX t₀')).symm.trans
          (condExp_congr_ae hcond_t0)
      exact htower_p.trans ((hsingle s₀ t₀' hst0 g hgm hgbd).trans htower_c.symm)
  -- Step 3: Dynkin π-λ theorem (`MeasurableSpace.induction_on_inter`) from `cyls` to `futureSigma X s`
  refine MeasurableSpace.induction_on_inter (m := futureSigma X s)
    (C := fun S _ => P[S.indicator (fun _ : Ω => (1 : ℝ)) | pastSigma X s] =ᵐ[P]
      P[S.indicator (fun _ : Ω => (1 : ℝ)) |
        MeasurableSpace.comap (fun ω => X ω s) inferInstance])
    hcyl_gen hcyl_pi ?_ ?_ ?_ ?_ F hF
  · simp
  · rintro S ⟨k, ts, As, hts, hmono, hAs, rfl⟩
    exact hcyl_markov k s ts As hts hmono hAs
  · intro S hSm hS
    have hSa : MeasurableSet S := futureSigma_le hX s S hSm
    have hc : Sᶜ.indicator (fun _ : Ω => (1 : ℝ)) =
        fun ω => (1 : ℝ) - S.indicator (fun _ => (1 : ℝ)) ω := by
      ext ω; by_cases h : ω ∈ S <;> simp [h]
    rw [hc]
    exact (condExp_sub (integrable_const 1) ((integrable_const 1).indicator hSa) _).trans
      ((Filter.EventuallyEq.of_eq ((condExp_const (pastSigma_le hX s) (1 : ℝ)).trans
        (condExp_const (comap_le_ambient hX s) (1 : ℝ)).symm)).sub hS |>.trans
        (condExp_sub (integrable_const 1) ((integrable_const 1).indicator hSa) _).symm)
  · intro f hdisj hfm hf
    have hfa : ∀ n, MeasurableSet (f n) := fun n => futureSigma_le hX s (f n) (hfm n)
    have hps := pastSigma_le hX s
    let U := ⋃ n, f n
    have hUa : MeasurableSet U := MeasurableSet.iUnion hfa
    let Sn : ℕ → Set Ω := fun N => ⋃ n ∈ Finset.range N, f n
    have hSn_ae : ∀ N, P[(Sn N).indicator (fun _ : Ω => (1 : ℝ)) | pastSigma X s] =ᵐ[P]
        P[(Sn N).indicator (fun _ : Ω => (1 : ℝ)) |
          MeasurableSpace.comap (fun ω => X ω s) inferInstance] := by
      intro N
      have hsum : (Sn N).indicator (fun _ : Ω => (1 : ℝ)) =
          ∑ n ∈ Finset.range N, (f n).indicator (fun _ : Ω => (1 : ℝ)) := by
        ext ω; rw [Finset.sum_apply]
        by_cases hω : ∃ n ∈ Finset.range N, ω ∈ f n
        · rcases hω with ⟨n₀, hn₀, hmem₀⟩
          have hu : ω ∈ Sn N := mem_iUnion₂.mpr ⟨n₀, hn₀, hmem₀⟩
          rw [indicator_of_mem hu, Finset.sum_eq_single n₀]
          · simp [hmem₀]
          · intro b _ hb
            have : ω ∉ f b := fun hmb => Set.disjoint_left.mp (hdisj hb.symm) hmem₀ hmb
            simp [this]
          · intro h; exact absurd hn₀ h
        · push Not at hω
          have hnu : ω ∉ Sn N := by simp only [Sn, mem_iUnion, not_exists]; exact hω
          rw [indicator_of_notMem hnu, Finset.sum_eq_zero fun n hn => indicator_of_notMem (hω n hn) _]
      have hin : ∀ n : ℕ, Integrable ((f n).indicator fun _ : Ω => (1 : ℝ)) P :=
        fun n => (integrable_const 1).indicator (hfa n)
      rw [hsum]
      have hs1 := condExp_finsetSum (μ := P) (s := Finset.range N)
        (fun n _ => hin n) (pastSigma X s)
      have hs2 := condExp_finsetSum (μ := P) (s := Finset.range N) (fun n _ => hin n)
        (MeasurableSpace.comap (fun ω => X ω s) inferInstance)
      filter_upwards [hs1, ae_eq_finset_sum (Finset.range N) fun n _ => hf n, hs2] with ω h1 h2 h3
      rw [Finset.sum_apply] at h1 h3
      exact h1.trans (h2.trans h3.symm)
    refine (ae_eq_condExp_of_forall_setIntegral_eq hps ((integrable_const 1).indicator hUa)
      (fun _ _ _ => integrable_condExp.integrableOn) (fun G hG _ => ?_)
      (stronglyMeasurable_condExp.mono (comap_le_pastSigma X le_rfl)).aestronglyMeasurable).symm
    have hSna : ∀ N, MeasurableSet (Sn N) := fun N =>
      Finset.measurableSet_biUnion _ fun n _ => hfa n
    have hSn_pt : ∀ ω, Tendsto (fun N => (Sn N).indicator (fun _ : Ω => (1 : ℝ)) ω) atTop
        (𝓝 (U.indicator (fun _ : Ω => (1 : ℝ)) ω)) := fun ω => by
      by_cases hω : ω ∈ U
      · rcases mem_iUnion.mp hω with ⟨n₀, hn₀⟩
        rw [indicator_of_mem hω]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.Ici_mem_atTop (n₀ + 1)] with N hN
        have hltN : n₀ < N := Nat.lt_of_succ_le hN
        have hmem : ω ∈ Sn N := mem_iUnion₂.mpr ⟨n₀, Finset.mem_range.mpr hltN, hn₀⟩
        exact (indicator_of_mem hmem (fun _ : Ω => (1 : ℝ))).symm
      · rw [indicator_of_notMem hω]
        refine tendsto_const_nhds.congr fun N => ?_
        have : ω ∉ Sn N := fun hm => by
          rcases mem_iUnion₂.mp hm with ⟨n, _, hn⟩; exact hω (mem_iUnion.mpr ⟨n, hn⟩)
        exact (indicator_of_notMem this (fun _ : Ω => (1 : ℝ))).symm
    have hSn_G : ∀ N, ∫ ω in G, P[(Sn N).indicator (fun _ : Ω => (1 : ℝ)) |
        MeasurableSpace.comap (fun ω => X ω s) inferInstance] ω ∂P =
        ∫ ω in G, (Sn N).indicator (fun _ : Ω => (1 : ℝ)) ω ∂P := fun N => by
      rw [setIntegral_congr_ae (hps G hG) ((hSn_ae N).symm.mono fun ω h _ => h),
          setIntegral_condExp hps ((integrable_const 1).indicator (hSna N)) hG]
    have hR_t := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun N => ((integrable_const (1 : ℝ)).indicator (hSna N)).aestronglyMeasurable.restrict)
      (integrableOn_const (μ := P) (measure_ne_top P G))
      (fun N => ae_of_all _ fun ω => by by_cases h : ω ∈ Sn N <;> simp [h])
      (ae_of_all _ hSn_pt)
    have hl1 : Tendsto (fun N => ∫ ω, ‖(Sn N).indicator (fun _ : Ω => (1 : ℝ)) ω -
        U.indicator (fun _ : Ω => (1 : ℝ)) ω‖ ∂P) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N => ∫ ω, ‖(Sn N).indicator (fun _ : Ω => (1 : ℝ)) ω -
          U.indicator (fun _ : Ω => (1 : ℝ)) ω‖ ∂P) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) :=
        tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
          (fun N => (((integrable_const (1 : ℝ)).indicator (hSna N)).sub
            ((integrable_const (1 : ℝ)).indicator hUa)).norm.aestronglyMeasurable)
          (integrable_const 2)
          (fun N => ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_norm]
            by_cases h1 : ω ∈ Sn N <;> by_cases h2 : ω ∈ U <;> simp [h1, h2])
          (ae_of_all _ fun ω => by
            simpa only [sub_self, norm_zero] using
              ((hSn_pt ω).sub (tendsto_const_nhds (x := U.indicator (fun _ : Ω => (1 : ℝ)) ω))).norm)
      simpa only [integral_zero] using h0
    have hL_t : Tendsto (fun N => ∫ ω in G, P[(Sn N).indicator (fun _ : Ω => (1 : ℝ)) |
        MeasurableSpace.comap (fun ω => X ω s) inferInstance] ω ∂P) atTop
        (𝓝 (∫ ω in G, P[U.indicator (fun _ : Ω => (1 : ℝ)) |
          MeasurableSpace.comap (fun ω => X ω s) inferInstance] ω ∂P)) := by
      refine Metric.tendsto_nhds.mpr fun ρ hρ => ?_
      filter_upwards [Metric.tendsto_nhds.mp hl1 ρ hρ] with N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hN
      have hsub_ae := condExp_sub (μ := P)
        (m := MeasurableSpace.comap (fun ω => X ω s) inferInstance)
        ((integrable_const (1 : ℝ)).indicator (hSna N)) ((integrable_const (1 : ℝ)).indicator hUa)
      have hsub_eq : ∫ ω in G,
          (P[(Sn N).indicator (fun _ : Ω => (1 : ℝ)) |
              MeasurableSpace.comap (fun ω => X ω s) inferInstance] ω -
            P[U.indicator (fun _ : Ω => (1 : ℝ)) |
              MeasurableSpace.comap (fun ω => X ω s) inferInstance] ω) ∂P =
          ∫ ω in G, P[(Sn N).indicator (fun _ : Ω => (1 : ℝ)) -
              U.indicator (fun _ : Ω => (1 : ℝ)) |
            MeasurableSpace.comap (fun ω => X ω s) inferInstance] ω ∂P :=
        setIntegral_congr_ae (hps G hG) (hsub_ae.symm.mono fun _ h _ => h)
      rw [Real.dist_eq,
          ← integral_sub integrable_condExp.integrableOn integrable_condExp.integrableOn,
          hsub_eq]
      exact (((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
        ((setIntegral_le_integral integrable_condExp.norm (ae_of_all _ fun _ => norm_nonneg _)).trans
          (integral_norm_condExp_le _))).trans_lt hN
    exact tendsto_nhds_unique hL_t ((funext hSn_G) ▸ hR_t)

lemma markov_hit_geometric_step {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0 → ℝ} (hM : IsMarkovProcess P X)
    {δ : ℝ} {T t₀ : ℝ≥0} (hstop : HasStoppedBesselLaw δ P X T)
    {ε q : ℝ} (_hq0 : 0 < q) (_hq1 : q ≤ 1)
    (hq : ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (R : Ω' → ℝ≥0 → ℝ), IsBesselProcess δ P' R →
      ∀ B : Set Ω', MeasurableSet[pastSigma R 0] B → (∀ ω' ∈ B, ε / 2 ≤ R ω' 0) →
        (P' (B ∩ {ω' | hitZeroTime R 0 ω' ≤ (t₀ : ℝ≥0∞)})).toReal ≤
          (1 - q) * (P' B).toReal)
    {E : Set Ω} (hE : MeasurableSet[pastSigma X T] E) (hEge : ∀ ω ∈ E, ε / 2 ≤ X ω T) :
    (P (E ∩ {ω | hitZeroTime X T ω ≤ ((T + t₀ : ℝ≥0) : ℝ≥0∞)})).toReal ≤
      (1 - q) * (P E).toReal := by
  have hX := hM.1
  set F : Set Ω := {ω | hitZeroTime X T ω ≤ ((T + t₀ : ℝ≥0) : ℝ≥0∞)}
  have hFm : MeasurableSet[futureSigma X T] F := by
    have : F = ({ω | ∀ u ∈ Icc T (T + t₀), 0 < X ω u})ᶜ := by
      ext ω; simp only [F, mem_ofPred_eq, mem_compl_iff, ← not_lt, lt_hitZeroTime_iff hX]
    rw [this]; exact (measurableSet_pos_Icc_future hX le_rfl le_self_add).compl
  have hFa : MeasurableSet F := futureSigma_le hX T F hFm
  have hEa : MeasurableSet E := pastSigma_le hX T E hE
  -- Show `P[1_F | comap X_T] ≤ 1 - q` a.s. on `{X_T ≥ ε / 2}`!
  set Gge : Set Ω := {ω | ε / 2 ≤ X ω T}
  have hGge_c : MeasurableSet[MeasurableSpace.comap (fun ω => X ω T) inferInstance] Gge :=
    ⟨Ici (ε / 2), measurableSet_Ici, rfl⟩
  have hce_le : ∀ᵐ ω ∂P, ω ∈ Gge →
      P[F.indicator (fun _ : Ω => (1 : ℝ)) |
        MeasurableSpace.comap (fun ω => X ω T) inferInstance] ω ≤ 1 - q := by
    set g := P[F.indicator (fun _ : Ω => (1 : ℝ)) |
      MeasurableSpace.comap (fun ω => X ω T) inferInstance]
    have hbad_c : MeasurableSet[MeasurableSpace.comap (fun ω => X ω T) inferInstance]
        (Gge ∩ {ω | 1 - q < g ω}) :=
      hGge_c.inter (measurableSet_lt stronglyMeasurable_const.measurable
        stronglyMeasurable_condExp.measurable)
    rcases hbad_c with ⟨A, hA, hAeq⟩
    let A' : Set ℝ := A ∩ Ici (ε / 2)
    have hA' : MeasurableSet A' := hA.inter measurableSet_Ici
    have hpre : {ω | X ω T ∈ A'} = Gge ∩ {ω | 1 - q < g ω} := by
      ext ω; simp only [A', mem_ofPred_eq, mem_inter_iff, mem_Ici]
      have : ω ∈ (fun ω => X ω T) ⁻¹' A ↔ ω ∈ Gge ∩ {ω | 1 - q < g ω} := by rw [hAeq]
      simp only [mem_preimage, mem_inter_iff, Gge, mem_ofPred_eq] at this
      tauto
    set S := Gge ∩ {ω | 1 - q < g ω}
    have hSc : MeasurableSet[MeasurableSpace.comap (fun ω => X ω T) inferInstance] S :=
      hpre ▸ ⟨A', hA', rfl⟩
    have hSa : MeasurableSet S := comap_le_ambient hX T S hSc
    have hnull : P S = 0 := by
      have _ := hSa; have _ := hA'
      have hSn : ∀ n : ℕ, P (Gge ∩ {ω | 1 - q + 1 / ((n : ℝ) + 1) ≤ g ω}) = 0 := fun n => by
        set Sn : Set Ω := Gge ∩ {ω | 1 - q + 1 / ((n : ℝ) + 1) ≤ g ω}
        have hGge_c : MeasurableSet[MeasurableSpace.comap (fun ω => X ω T) inferInstance] Gge :=
          ⟨Ici (ε / 2), measurableSet_Ici, rfl⟩
        have hgm_c : Measurable[MeasurableSpace.comap (fun ω => X ω T) inferInstance] g :=
          stronglyMeasurable_condExp.measurable
        have hSn_c : MeasurableSet[MeasurableSpace.comap (fun ω => X ω T) inferInstance] Sn :=
          hGge_c.inter (measurableSet_Ici.preimage hgm_c)
        have hSn_a : MeasurableSet Sn := comap_le_ambient hX T Sn hSn_c
        rcases hSn_c with ⟨Bn, hBn, hBn_eq⟩
        let Bn' : Set ℝ := Bn ∩ Ici (ε / 2)
        have hBn'_pre : {ω | X ω T ∈ Bn'} = Sn := by
          ext ω; simp only [Bn', mem_ofPred_eq, mem_inter_iff, mem_Ici]
          have hiff : X ω T ∈ Bn ↔ ω ∈ Sn :=
            show ω ∈ (fun ω => X ω T) ⁻¹' Bn ↔ ω ∈ Sn by rw [hBn_eq]
          exact ⟨fun h => hiff.mp h.1, fun h => ⟨hiff.mpr h, h.1⟩⟩
        have hup : ∫ ω in Sn, g ω ∂P ≤ (1 - q) * (P Sn).toReal := by
          rw [setIntegral_condExp (comap_le_ambient hX T) ((integrable_const 1).indicator hFa)
                ⟨Bn, hBn, hBn_eq⟩, setIntegral_indicator hFa, setIntegral_const, Measure.real,
              smul_eq_mul, mul_one, ← hBn'_pre]
          exact stopped_survival_transfer hX hstop hq (hBn.inter measurableSet_Ici) fun _ hx => hx.2
        have hlo : (1 - q + 1 / ((n : ℝ) + 1)) * (P Sn).toReal ≤ ∫ ω in Sn, g ω ∂P := by
          have := setIntegral_mono_on (integrable_const _).integrableOn
            (integrable_condExp : Integrable g P).integrableOn hSn_a fun _ hω => hω.2
          rwa [setIntegral_const, Measure.real, smul_eq_mul, mul_comm] at this
        have hd : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have htr : (P Sn).toReal = 0 := le_antisymm (by nlinarith) ENNReal.toReal_nonneg
        exact (ENNReal.toReal_eq_zero_iff _).mp htr |>.resolve_right (measure_ne_top P Sn)
      have hsubS : S ⊆ ⋃ n : ℕ, Gge ∩ {ω | 1 - q + 1 / ((n : ℝ) + 1) ≤ g ω} := fun ω hω => by
        have hpos : (0 : ℝ) < g ω - (1 - q) := sub_pos.mpr hω.2
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        refine mem_iUnion.mpr ⟨n, hω.1, ?_⟩
        change 1 - q + 1 / ((n : ℝ) + 1) ≤ g ω; linarith
      exact measure_mono_null hsubS (measure_iUnion_null hSn)
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω hmem
    by_contra hlt; push Not at hlt; exact hω ⟨hmem, hlt⟩
  have hmf := markov_future_setIntegral hM T hFm
  calc (P (E ∩ F)).toReal
      = ∫ ω in E, F.indicator (fun _ : Ω => (1 : ℝ)) ω ∂P := by
        rw [setIntegral_indicator hFa, setIntegral_const, Measure.real, smul_eq_mul, mul_one]
    _ = ∫ ω in E, P[F.indicator (fun _ : Ω => (1 : ℝ)) | pastSigma X T] ω ∂P :=
        (setIntegral_condExp (pastSigma_le hX T) ((integrable_const 1).indicator hFa) hE).symm
    _ = ∫ ω in E, P[F.indicator (fun _ : Ω => (1 : ℝ)) |
          MeasurableSpace.comap (fun ω => X ω T) inferInstance] ω ∂P :=
        setIntegral_congr_ae hEa (hmf.mono fun ω h _ => h)
    _ ≤ ∫ _ in E, (1 - q) ∂P := by
        refine setIntegral_mono_ae_restrict integrable_condExp.integrableOn (integrable_const _).integrableOn ?_
        filter_upwards [ae_restrict_of_ae hce_le, ae_restrict_mem hEa] with ω h1 h2
        exact h1 (hEge ω h2)
    _ = (1 - q) * (P E).toReal := by
        rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]

lemma upcrossCount_integrable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0 → ℝ} (hM : IsMarkovProcess P X)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hstop : ∀ T : ℝ≥0, HasStoppedBesselLaw δ P X T) (t₀ : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : Ω → ℝ), Integrable B P ∧ ∀ ω, (upcrossCount (X ω) t₀ ε : ℝ) ≤ B ω := by
  have hX := hM.1
  obtain ⟨q, hq0, hq1, hq⟩ := bessel_survival_bound hδ0 hδ2 t₀ hε
  -- Geometric decay of P((dyadUpPair (X ω) t₀ ε n k).2 < 2^n) ≤ (1 - q)^k for all n, k
  have hgeom : ∀ n k : ℕ,
      (P {ω | (dyadUpPair (X ω) t₀ ε n k).2 < 2 ^ n}).toReal ≤ (1 - q) ^ k := by
    intro n k; induction k with
    | zero =>
      simp only [pow_zero]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P))
    | succ k ih =>
      have hsub : {ω | (dyadUpPair (X ω) t₀ ε n (k + 1)).2 < 2 ^ n} ⊆
          ⋃ j : Fin (2 ^ n), {ω | (dyadUpPair (X ω) t₀ ε n k).2 = j.1} ∩
            {ω | hitZeroTime X (dyadGrid t₀ n j.1) ω ≤
              ((dyadGrid t₀ n j.1 + t₀ : ℝ≥0) : ℝ≥0∞)} := by
        intro ω hω
        change dyadNextHit (X ω) t₀ ε n (dyadUpPair (X ω) t₀ ε n (k + 1)).1 < 2 ^ n at hω
        have ha_lt : (dyadUpPair (X ω) t₀ ε n (k + 1)).1 < 2 ^ n :=
          lt_of_le_of_lt ((dyadNextHit_props _ t₀ ε n _).2.1 hω).1 hω
        set b := (dyadUpPair (X ω) t₀ ε n k).2
        have hba : b ≤ (dyadUpPair (X ω) t₀ ε n (k + 1)).1 :=
          (dyadNextZero_props (X ω) t₀ n b).1
        have hblt : b < 2 ^ n := lt_of_le_of_lt hba ha_lt
        have hnz := (dyadNextZero_props (X ω) t₀ n b).2.2 ha_lt.le
        change ¬ ratPosIcc (dyadGrid t₀ n b)
          (dyadGrid t₀ n (dyadUpPair (X ω) t₀ ε n (k + 1)).1) (X ω) at hnz
        rw [← pos_on_Icc_iff_ratPosIcc (hX.1 ω) (dyadGrid_mono t₀ n hba)] at hnz
        push Not at hnz
        rcases hnz with ⟨u, hu, hule⟩
        have hu0 : X ω u = 0 := le_antisymm hule (hX.2.1 ω u)
        have hhit : hitZeroTime X (dyadGrid t₀ n b) ω ≤ (u : ℝ≥0∞) := sInf_le ⟨u, hu.1, hu0, rfl⟩
        have hut : u ≤ dyadGrid t₀ n b + t₀ :=
          (hu.2.trans (dyadGrid_le t₀ n ha_lt.le)).trans le_add_self
        exact mem_iUnion.mpr ⟨⟨b, hblt⟩, rfl, hhit.trans (ENNReal.coe_le_coe.mpr hut)⟩
      let Ej : Fin (2 ^ n) → Set Ω := fun j => {ω | (dyadUpPair (X ω) t₀ ε n k).2 = j.1}
      let Fj : Fin (2 ^ n) → Set Ω := fun j =>
        {ω | hitZeroTime X (dyadGrid t₀ n j.1) ω ≤ ((dyadGrid t₀ n j.1 + t₀ : ℝ≥0) : ℝ≥0∞)}
      have hEj_p : ∀ j, MeasurableSet[pastSigma X (dyadGrid t₀ n j.1)] (Ej j) :=
        fun j => (dyadUpPair_measurableSet_past hX t₀ ε n k j.1).2 j.2
      have hEj_a : ∀ j, MeasurableSet (Ej j) :=
        fun j => pastSigma_le hX _ _ (hEj_p j)
      have hFj_a : ∀ j, MeasurableSet (Fj j) := fun j => by
        have : Fj j = ({ω | ∀ u ∈ Icc (dyadGrid t₀ n j.1) (dyadGrid t₀ n j.1 + t₀), 0 < X ω u})ᶜ := by
          ext ω; simp only [Fj, mem_ofPred_eq, mem_compl_iff, ← not_lt, lt_hitZeroTime_iff hX]
        rw [this]
        exact (futureSigma_le hX _ _ (measurableSet_pos_Icc_future hX le_rfl le_self_add)).compl
      have hdisj_E : Pairwise fun i j : Fin (2 ^ n) => Disjoint (Ej i) (Ej j) :=
        fun i j hij => disjoint_left.mpr fun ω h1 h2 => hij (Fin.ext (h1.symm.trans h2))
      have hle_sum : (P {ω | (dyadUpPair (X ω) t₀ ε n (k + 1)).2 < 2 ^ n}).toReal ≤
          ∑ j : Fin (2 ^ n), (P (Ej j ∩ Fj j)).toReal := by
        have hm1 : P {ω | (dyadUpPair (X ω) t₀ ε n (k + 1)).2 < 2 ^ n} ≤
            ∑ j : Fin (2 ^ n), P (Ej j ∩ Fj j) :=
          (measure_mono hsub).trans (measure_iUnion_fintype_le P _)
        have hfin : (∑ j : Fin (2 ^ n), P (Ej j ∩ Fj j)) ≠ ⊤ :=
          ENNReal.sum_ne_top.mpr fun j _ => measure_ne_top P _
        exact (ENNReal.toReal_mono hfin hm1).trans_eq
          (ENNReal.toReal_sum fun j _ => measure_ne_top P _)
      have hstep_j : ∀ j : Fin (2 ^ n),
          (P (Ej j ∩ Fj j)).toReal ≤ (1 - q) * (P (Ej j)).toReal := fun j =>
        markov_hit_geometric_step hM (hstop _) hq0 hq1 hq (hEj_p j) fun ω hω => by
          have hω' : dyadNextHit (X ω) t₀ ε n (dyadUpPair (X ω) t₀ ε n k).1 = j.1 := by
            cases k <;> exact hω
          clear hω; rename' hω' => hω
          have := (dyadNextHit_props (X ω) t₀ ε n (dyadUpPair (X ω) t₀ ε n k).1).2.1 (hω ▸ j.2)
          simpa only [hω] using this.2
      have hsum_E : (∑ j : Fin (2 ^ n), (P (Ej j)).toReal) =
          (P {ω | (dyadUpPair (X ω) t₀ ε n k).2 < 2 ^ n}).toReal := by
        have hunion : {ω | (dyadUpPair (X ω) t₀ ε n k).2 < 2 ^ n} = ⋃ j : Fin (2 ^ n), Ej j := by
          ext ω; simp only [Ej, mem_ofPred_eq, mem_iUnion]
          exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
        rw [hunion, measure_iUnion hdisj_E hEj_a, tsum_fintype,
            ENNReal.toReal_sum fun j _ => measure_ne_top P _]
      calc (P {ω | (dyadUpPair (X ω) t₀ ε n (k + 1)).2 < 2 ^ n}).toReal
          ≤ ∑ j : Fin (2 ^ n), (P (Ej j ∩ Fj j)).toReal := hle_sum
        _ ≤ ∑ j : Fin (2 ^ n), (1 - q) * (P (Ej j)).toReal := Finset.sum_le_sum fun j _ => hstep_j j
        _ = (1 - q) * (P {ω | (dyadUpPair (X ω) t₀ ε n k).2 < 2 ^ n}).toReal := by
            rw [← Finset.mul_sum, hsum_E]
        _ ≤ (1 - q) * (1 - q) ^ k := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - q) ^ (k + 1) := by ring
  -- Define measurable dominator `D ω := (liminf_n ∑_{k} 1_{b_{n,k} < 2^n}).toReal`
  let Mn : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ∑' k : ℕ, ({ω | (dyadUpPair (X ω) t₀ ε n k).2 < 2 ^ n}).indicator (fun _ => (1 : ℝ≥0∞)) ω
  have hbk_m : ∀ n k, MeasurableSet {ω | (dyadUpPair (X ω) t₀ ε n k).2 < 2 ^ n} := fun n k => by
    have : {ω | (dyadUpPair (X ω) t₀ ε n k).2 < 2 ^ n} =
        ⋃ j : Fin (2 ^ n), {ω | (dyadUpPair (X ω) t₀ ε n k).2 = j.1} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
    rw [this]; exact MeasurableSet.iUnion fun j =>
      pastSigma_le hX _ _ ((dyadUpPair_measurableSet_past hX t₀ ε n k j.1).2 j.2)
  have hMn_m : ∀ n, Measurable (Mn n) := fun n =>
    by
      have heq : Mn n = fun ω => ⨆ N : ℕ, ∑ k ∈ Finset.range N,
          ({ω | (dyadUpPair (X ω) t₀ ε n k).2 < 2 ^ n}).indicator (fun _ => (1 : ℝ≥0∞)) ω :=
        funext fun _ => ENNReal.tsum_eq_iSup_nat
      rw [heq]
      exact Measurable.iSup fun N => Finset.measurable_sum (Finset.range N) fun k _ =>
        measurable_const.indicator (hbk_m n k)
  have hMn_int : ∀ n, ∫⁻ ω, Mn n ω ∂P ≤ ENNReal.ofReal (1 / q) := fun n => by
    rw [lintegral_tsum fun k => (measurable_const.indicator (hbk_m n k)).aemeasurable]
    have hind1 : ∀ k, ∫⁻ ω, ({ω | (dyadUpPair (X ω) t₀ ε n k).2 < 2 ^ n}).indicator
        (fun _ => (1 : ℝ≥0∞)) ω ∂P = P {ω | (dyadUpPair (X ω) t₀ ε n k).2 < 2 ^ n} :=
      fun k => lintegral_indicator_one (hbk_m n k)
    simp_rw [hind1]
    have hle : ∀ k, P {ω | (dyadUpPair (X ω) t₀ ε n k).2 < 2 ^ n} ≤
        ENNReal.ofReal ((1 - q) ^ k) := fun k => by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal (hgeom n k)
    calc ∑' k, P {ω | (dyadUpPair (X ω) t₀ ε n k).2 < 2 ^ n}
        ≤ ∑' k, ENNReal.ofReal ((1 - q) ^ k) := ENNReal.tsum_le_tsum hle
      _ = ENNReal.ofReal (∑' k : ℕ, (1 - q) ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg (by linarith) k)
            (summable_geometric_of_lt_one (by linarith) (by linarith))).symm
      _ = ENNReal.ofReal (1 / q) := by
          rw [tsum_geometric_of_lt_one (by linarith) (by linarith), sub_sub_cancel, one_div]
  let D : Ω → ℝ≥0∞ := fun ω => liminf (fun n => Mn n ω) atTop
  have hDm : Measurable D := Measurable.liminf hMn_m
  have hD_int : ∫⁻ ω, D ω ∂P ≤ ENNReal.ofReal (1 / q) :=
    (lintegral_liminf_le hMn_m).trans (liminf_le_of_le (by isBoundedDefault) fun b hb => by
      rcases hb.exists with ⟨n, hn⟩; exact hn.trans (hMn_int n))
  have hD_fin : ∀ᵐ ω ∂P, D ω < ⊤ :=
    ae_lt_top hDm (lt_of_le_of_lt hD_int ENNReal.ofReal_lt_top).ne
  -- Pointwise: (upcrossCount (X ω) t₀ ε : ℝ≥0∞) ≤ D ω for EVERY ω!
  have hup_le_D : ∀ ω, (upcrossCount (X ω) t₀ ε : ℝ≥0∞) ≤ D ω := by
    intro ω
    set N := upcrossCount (X ω) t₀ ε
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · simp [hN0]
    rcases eq_or_lt_of_le (zero_le (a := t₀)) with ht0 | htpos
    · have ht0' : t₀ = 0 := ht0.symm; subst ht0'
      have hex : ∃ K : ℕ, (upPair (X ω) 0 ε K).2 = 0 :=
        ⟨0, le_antisymm (upPair_mono (hX.1 ω) 0 ε 0).2.1 zero_le⟩
      have h0 : N = 0 := by
        simp only [N, upcrossCount, dif_pos hex, Nat.find_eq_zero]
        exact le_antisymm (upPair_mono (hX.1 ω) 0 ε 0).2.1 zero_le
      omega
    have htp : 0 < (t₀ : ℝ) := htpos
    -- All k < N have a_k < b_k < t₀, f(a_k) = 0, f(b_k) ≥ ε, and for k+1 < N, b_k < a_{k+1}!
    have hlt_N : ∀ k < N, (upPair (X ω) t₀ ε k).2 < t₀ := by
      intro k hk
      classical
      have hex := upPair_eventually_top (hX.1 ω) t₀ hε
      have hNd : N = Nat.find hex := by simp [N, upcrossCount, hex]
      rw [hNd] at hk
      exact lt_of_le_of_ne (upPair_mono (hX.1 ω) t₀ ε k).2.1 (Nat.find_min hex hk)
    have hfa_k : ∀ k < N, X ω (upPair (X ω) t₀ ε k).1 = 0 := fun k hk => by
      have hat := lt_of_le_of_lt (upPair_mono (hX.1 ω) t₀ ε k).1 (hlt_N k hk)
      cases k with
      | zero => exact (nextZero_spec (hX.1 ω) zero_le).2.2.2 hat
      | succ m => exact (nextZero_spec (hX.1 ω) (upPair_mono (hX.1 ω) t₀ ε m).2.1).2.2.2 hat
    have hfb_k : ∀ k < N, ε ≤ X ω (upPair (X ω) t₀ ε k).2 := fun k hk => by
      have hbt := hlt_N k hk
      cases k with
      | zero => exact (nextHit_spec (hX.1 ω) ε (nextZero_spec (hX.1 ω) zero_le).2.1).2.2.2 hbt
      | succ m =>
        exact (nextHit_spec (hX.1 ω) ε
          (nextZero_spec (hX.1 ω) (upPair_mono (hX.1 ω) t₀ ε m).2.1).2.1).2.2.2 hbt
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 t₀) (hX.1 ω).continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    rcases huc (ε / 2) (by positivity) with ⟨η, hη, hball⟩
    -- Notice: if |u - v| < η (u, v ∈ [0, t₀]), f u = 0, f v ≥ ε is impossible, so b_k - a_k ≥ η and a_{k+1} - b_k ≥ η!
    have hsep1 : ∀ k < N, η ≤ ((upPair (X ω) t₀ ε k).2 : ℝ) - ((upPair (X ω) t₀ ε k).1 : ℝ) := by
      intro k hk; by_contra hlt; push Not at hlt
      have hab := (upPair_mono (hX.1 ω) t₀ ε k).1
      have hbt := (hlt_N k hk).le
      have hd : dist (upPair (X ω) t₀ ε k).1 (upPair (X ω) t₀ ε k).2 < η := by
        change |((upPair (X ω) t₀ ε k).1 : ℝ) - ((upPair (X ω) t₀ ε k).2 : ℝ)| < η
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]; exact hlt
      have := hball _ ⟨zero_le, hab.trans hbt⟩ _ ⟨zero_le, hbt⟩ hd
      rw [Real.dist_eq, hfa_k k hk, zero_sub, abs_neg,
          abs_of_pos (lt_of_lt_of_le hε (hfb_k k hk))] at this
      linarith [hfb_k k hk]
    have hsep2 : ∀ k, k + 1 < N →
        η ≤ ((upPair (X ω) t₀ ε (k + 1)).1 : ℝ) - ((upPair (X ω) t₀ ε k).2 : ℝ) := by
      intro k hk; by_contra hlt; push Not at hlt
      have hba := (upPair_mono (hX.1 ω) t₀ ε k).2.2
      have hat := (upPair_mono (hX.1 ω) t₀ ε (k + 1)).1.trans (hlt_N (k + 1) hk).le
      have hd : dist (upPair (X ω) t₀ ε k).2 (upPair (X ω) t₀ ε (k + 1)).1 < η := by
        change |((upPair (X ω) t₀ ε k).2 : ℝ) - ((upPair (X ω) t₀ ε (k + 1)).1 : ℝ)| < η
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hba))]; exact hlt
      have := hball _ ⟨zero_le, hba.trans hat⟩ _ ⟨zero_le, hat⟩ hd
      rw [Real.dist_eq, hfa_k (k + 1) hk, sub_zero,
          abs_of_pos (lt_of_lt_of_le hε (hfb_k k (by omega)))] at this
      linarith [hfb_k k (by omega)]
    let gap : ℝ := min (η / 2) (((t₀ : ℝ) - ((upPair (X ω) t₀ ε (N - 1)).2 : ℝ)) / 2)
    have hgap : 0 < gap := lt_min (by positivity) (by
      have : ((upPair (X ω) t₀ ε (N - 1)).2 : ℝ) < (t₀ : ℝ) := hlt_N (N - 1) (by omega)
      linarith)
    have hpow_t : Tendsto (fun n : ℕ => (t₀ : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    have hev : ∀ᶠ n in atTop, (N : ℝ≥0∞) ≤ Mn n ω := by
      filter_upwards [hpow_t.eventually (gt_mem_nhds hgap)] with n hn
      have hstep_pos : (0 : ℝ) < (t₀ : ℝ) / (2 : ℝ) ^ n := by positivity
      have hgrid_next : ∀ x : ℝ≥0, (x : ℝ) + (t₀ : ℝ) / (2 : ℝ) ^ n < (t₀ : ℝ) →
          ∃ j < 2 ^ n, x ≤ dyadGrid t₀ n j ∧
            (dyadGrid t₀ n j : ℝ) ≤ (x : ℝ) + (t₀ : ℝ) / (2 : ℝ) ^ n := by
        intro x hx
        let j : ℕ := Nat.ceil ((x : ℝ) * (2 : ℝ) ^ n / (t₀ : ℝ))
        have hp2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hj_ge : (x : ℝ) ≤ (t₀ : ℝ) * ((j : ℝ) / (2 : ℝ) ^ n) := by
          have := Nat.le_ceil ((x : ℝ) * (2 : ℝ) ^ n / (t₀ : ℝ))
          have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this hp2.le) htp.le
          have htp_ne : (t₀ : ℝ) ≠ 0 := htp.ne'
          have hp2_ne : (2 : ℝ) ^ n ≠ 0 := hp2.ne'
          have hlhs : (t₀ : ℝ) * (((x : ℝ) * (2 : ℝ) ^ n / (t₀ : ℝ)) / (2 : ℝ) ^ n) = (x : ℝ) := by
            field_simp [htp_ne, hp2_ne]
          linarith
        have hj_le : (t₀ : ℝ) * ((j : ℝ) / (2 : ℝ) ^ n) ≤ (x : ℝ) + (t₀ : ℝ) / (2 : ℝ) ^ n := by
          have : (j : ℝ) < (x : ℝ) * (2 : ℝ) ^ n / (t₀ : ℝ) + 1 := by
            rcases eq_or_lt_of_le (div_nonneg (mul_nonneg (NNReal.coe_nonneg x) hp2.le) htp.le)
              with h0 | hp
            · have hj0 : j = 0 := by simp [j, ← h0]
              simp [hj0, ← h0]
            · exact Nat.ceil_lt_add_one hp.le
          have h1 := mul_lt_mul_of_pos_left (div_lt_div_of_pos_right this hp2) htp
          have hs : (t₀ : ℝ) * (((x : ℝ) * (2 : ℝ) ^ n / (t₀ : ℝ) + 1) / (2 : ℝ) ^ n) =
              (x : ℝ) + (t₀ : ℝ) / (2 : ℝ) ^ n := by field_simp
          rw [hs] at h1; exact h1.le
        have hj_lt : j < 2 ^ n := by
          have : (t₀ : ℝ) * ((j : ℝ) / (2 : ℝ) ^ n) < (t₀ : ℝ) := hj_le.trans_lt hx
          have h1 : (j : ℝ) / (2 : ℝ) ^ n < 1 := by
            have := (div_lt_div_iff_of_pos_right htp).mpr this
            field_simp at this ⊢; linarith
          rw [div_lt_one hp2] at h1; exact_mod_cast h1
        refine ⟨j, hj_lt, ?_, ?_⟩
        · change (x : ℝ) ≤ (dyadGrid t₀ n j : ℝ)
          simpa [dyadGrid] using hj_ge
        · simpa [dyadGrid] using hj_le
      -- By induction on k < N, (dyadUpPair k).2 < 2^n and dyadGrid (dyadUpPair k).2 ≤ b_k + step
      have hind : ∀ k < N, (dyadUpPair (X ω) t₀ ε n k).2 < 2 ^ n ∧
          (dyadGrid t₀ n (dyadUpPair (X ω) t₀ ε n k).2 : ℝ) ≤
            ((upPair (X ω) t₀ ε k).2 : ℝ) + (t₀ : ℝ) / (2 : ℝ) ^ n := by
        intro k hk; induction k with
        | zero =>
          have ha_top : ((upPair (X ω) t₀ ε 0).1 : ℝ) + (t₀ : ℝ) / (2 : ℝ) ^ n < (t₀ : ℝ) := by
            have hs1 := hsep1 0 hk
            have hbt : ((upPair (X ω) t₀ ε 0).2 : ℝ) < (t₀ : ℝ) := hlt_N 0 hk
            have : (t₀ : ℝ) / (2 : ℝ) ^ n < η / 2 := hn.trans_le (min_le_left _ _)
            linarith
          obtain ⟨ja, hja_lt, hja_ge, hja_le⟩ := hgrid_next (upPair (X ω) t₀ ε 0).1 ha_top
          have hda : (dyadUpPair (X ω) t₀ ε n 0).1 ≤ ja := by
            refine (dyadNextZero_props (X ω) t₀ n 0).2.1 ja hja_lt.le (Nat.zero_le _) ?_
            rw [dyadGrid_zero, ← pos_on_Icc_iff_ratPosIcc (hX.1 ω) zero_le]; push Not
            exact ⟨(upPair (X ω) t₀ ε 0).1, ⟨by simp, hja_ge⟩, (hfa_k 0 hk).le⟩
          have hb_top : ((upPair (X ω) t₀ ε 0).2 : ℝ) + (t₀ : ℝ) / (2 : ℝ) ^ n < (t₀ : ℝ) := by
            have hmono_b : (upPair (X ω) t₀ ε 0).2 ≤ (upPair (X ω) t₀ ε (N - 1)).2 := by
              have hm : ∀ m, (upPair (X ω) t₀ ε 0).2 ≤ (upPair (X ω) t₀ ε m).2 := fun m => by
                induction m with
                | zero => exact le_rfl
                | succ m ihm => exact ihm.trans ((upPair_mono (hX.1 ω) t₀ ε m).2.2.trans
                    (upPair_mono (hX.1 ω) t₀ ε (m + 1)).1)
              exact hm (N - 1)
            have : (t₀ : ℝ) / (2 : ℝ) ^ n <
                ((t₀ : ℝ) - ((upPair (X ω) t₀ ε (N - 1)).2 : ℝ)) / 2 :=
              hn.trans_le (min_le_right _ _)
            have hmb : ((upPair (X ω) t₀ ε 0).2 : ℝ) ≤ ((upPair (X ω) t₀ ε (N - 1)).2 : ℝ) := hmono_b
            have hbt : ((upPair (X ω) t₀ ε (N - 1)).2 : ℝ) < (t₀ : ℝ) := hlt_N (N - 1) (by omega)
            linarith
          obtain ⟨jb, hjb_lt, hjb_ge, hjb_le⟩ := hgrid_next (upPair (X ω) t₀ ε 0).2 hb_top
          have hjab : ja ≤ jb := by
            by_contra hgt; push Not at hgt
            have : (dyadGrid t₀ n jb : ℝ) < (dyadGrid t₀ n ja : ℝ) := by
              simp only [dyadGrid, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
                NNReal.coe_pow, NNReal.coe_ofNat]
              exact mul_lt_mul_of_pos_left
                (div_lt_div_of_pos_right (Nat.cast_lt.mpr hgt) (by positivity)) htp
            have hs1 := hsep1 0 hk
            have hst : (t₀ : ℝ) / (2 : ℝ) ^ n < η / 2 := hn.trans_le (min_le_left _ _)
            have hjb' : ((upPair (X ω) t₀ ε 0).2 : ℝ) ≤ (dyadGrid t₀ n jb : ℝ) := hjb_ge
            linarith
          have hfjb : ε / 2 ≤ X ω (dyadGrid t₀ n jb) := by
            have hd : dist (upPair (X ω) t₀ ε 0).2 (dyadGrid t₀ n jb) < η := by
              change |((upPair (X ω) t₀ ε 0).2 : ℝ) - (dyadGrid t₀ n jb : ℝ)| < η
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
                (show ((upPair (X ω) t₀ ε 0).2 : ℝ) ≤ (dyadGrid t₀ n jb : ℝ) from hjb_ge))]
              linarith [hn.trans_le (min_le_left _ _)]
            have := hball _ ⟨zero_le, (hlt_N 0 hk).le⟩ _
              ⟨zero_le, dyadGrid_le t₀ n hjb_lt.le⟩ hd
            rw [Real.dist_eq, abs_lt] at this
            linarith [hfb_k 0 hk, this.1]
          have hdb : (dyadUpPair (X ω) t₀ ε n 0).2 ≤ jb :=
            (dyadNextHit_props (X ω) t₀ ε n _).2.2 jb hjb_lt (hda.trans hjab) hfjb
          exact ⟨lt_of_le_of_lt hdb hjb_lt,
            (show (dyadGrid t₀ n _ : ℝ) ≤ (dyadGrid t₀ n jb : ℝ) from
              dyadGrid_mono t₀ n hdb).trans hjb_le⟩
        | succ k ihk =>
          obtain ⟨hbk_lt, hbk_le⟩ := ihk (by omega)
          have hst : (t₀ : ℝ) / (2 : ℝ) ^ n < η / 2 := hn.trans_le (min_le_left _ _)
          have hs2 := hsep2 k hk
          have hbk_lt_ak1 : dyadGrid t₀ n (dyadUpPair (X ω) t₀ ε n k).2 ≤
              (upPair (X ω) t₀ ε (k + 1)).1 := by
            exact_mod_cast (show (dyadGrid t₀ n (dyadUpPair (X ω) t₀ ε n k).2 : ℝ) ≤
              ((upPair (X ω) t₀ ε (k + 1)).1 : ℝ) by linarith)
          have ha_top : ((upPair (X ω) t₀ ε (k + 1)).1 : ℝ) + (t₀ : ℝ) / (2 : ℝ) ^ n < (t₀ : ℝ) := by
            have hs1 := hsep1 (k + 1) hk
            have hbt : ((upPair (X ω) t₀ ε (k + 1)).2 : ℝ) < (t₀ : ℝ) := hlt_N (k + 1) hk
            linarith
          obtain ⟨ja, hja_lt, hja_ge, hja_le⟩ := hgrid_next (upPair (X ω) t₀ ε (k + 1)).1 ha_top
          have hbk_ja : (dyadUpPair (X ω) t₀ ε n k).2 ≤ ja := by
            by_contra hgt; push Not at hgt
            have : (dyadGrid t₀ n ja : ℝ) <
                (dyadGrid t₀ n (dyadUpPair (X ω) t₀ ε n k).2 : ℝ) := by
              simp only [dyadGrid, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
                NNReal.coe_pow, NNReal.coe_ofNat]
              exact mul_lt_mul_of_pos_left
                (div_lt_div_of_pos_right (Nat.cast_lt.mpr hgt) (by positivity)) htp
            have : (dyadGrid t₀ n (dyadUpPair (X ω) t₀ ε n k).2 : ℝ) ≤ (dyadGrid t₀ n ja : ℝ) :=
              hbk_lt_ak1.trans hja_ge
            linarith
          have hda : (dyadUpPair (X ω) t₀ ε n (k + 1)).1 ≤ ja := by
            refine (dyadNextZero_props (X ω) t₀ n _).2.1 ja hja_lt.le hbk_ja ?_
            rw [← pos_on_Icc_iff_ratPosIcc (hX.1 ω) (dyadGrid_mono t₀ n hbk_ja)]; push Not
            exact ⟨(upPair (X ω) t₀ ε (k + 1)).1, ⟨hbk_lt_ak1, hja_ge⟩, (hfa_k (k + 1) hk).le⟩
          have hb_top : ((upPair (X ω) t₀ ε (k + 1)).2 : ℝ) + (t₀ : ℝ) / (2 : ℝ) ^ n < (t₀ : ℝ) := by
            have hmono_b : (upPair (X ω) t₀ ε (k + 1)).2 ≤ (upPair (X ω) t₀ ε (N - 1)).2 := by
              have hm : ∀ i j, i ≤ j → (upPair (X ω) t₀ ε i).2 ≤ (upPair (X ω) t₀ ε j).2 := by
                intro i j hij; induction hij with
                | refl => exact le_rfl
                | @step m _ ihm => exact ihm.trans ((upPair_mono (hX.1 ω) t₀ ε m).2.2.trans
                    (upPair_mono (hX.1 ω) t₀ ε (m + 1)).1)
              exact hm (k + 1) (N - 1) (by omega)
            have : (t₀ : ℝ) / (2 : ℝ) ^ n <
                ((t₀ : ℝ) - ((upPair (X ω) t₀ ε (N - 1)).2 : ℝ)) / 2 :=
              hn.trans_le (min_le_right _ _)
            have hmb : ((upPair (X ω) t₀ ε (k + 1)).2 : ℝ) ≤
                ((upPair (X ω) t₀ ε (N - 1)).2 : ℝ) := hmono_b
            have hbt : ((upPair (X ω) t₀ ε (N - 1)).2 : ℝ) < (t₀ : ℝ) := hlt_N (N - 1) (by omega)
            linarith
          obtain ⟨jb, hjb_lt, hjb_ge, hjb_le⟩ := hgrid_next (upPair (X ω) t₀ ε (k + 1)).2 hb_top
          have hjab : ja ≤ jb := by
            by_contra hgt; push Not at hgt
            have : (dyadGrid t₀ n jb : ℝ) < (dyadGrid t₀ n ja : ℝ) := by
              simp only [dyadGrid, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
                NNReal.coe_pow, NNReal.coe_ofNat]
              exact mul_lt_mul_of_pos_left
                (div_lt_div_of_pos_right (Nat.cast_lt.mpr hgt) (by positivity)) htp
            have hs1 := hsep1 (k + 1) hk
            have hjb' : ((upPair (X ω) t₀ ε (k + 1)).2 : ℝ) ≤ (dyadGrid t₀ n jb : ℝ) := hjb_ge
            linarith
          have hfjb : ε / 2 ≤ X ω (dyadGrid t₀ n jb) := by
            have hd : dist (upPair (X ω) t₀ ε (k + 1)).2 (dyadGrid t₀ n jb) < η := by
              change |((upPair (X ω) t₀ ε (k + 1)).2 : ℝ) - (dyadGrid t₀ n jb : ℝ)| < η
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
                (show ((upPair (X ω) t₀ ε (k + 1)).2 : ℝ) ≤ (dyadGrid t₀ n jb : ℝ) from hjb_ge))]
              linarith
            have := hball _ ⟨zero_le, (hlt_N (k + 1) hk).le⟩ _
              ⟨zero_le, dyadGrid_le t₀ n hjb_lt.le⟩ hd
            rw [Real.dist_eq, abs_lt] at this
            linarith [hfb_k (k + 1) hk, this.1]
          have hdb : (dyadUpPair (X ω) t₀ ε n (k + 1)).2 ≤ jb :=
            (dyadNextHit_props (X ω) t₀ ε n _).2.2 jb hjb_lt (hda.trans hjab) hfjb
          exact ⟨lt_of_le_of_lt hdb hjb_lt,
            (show (dyadGrid t₀ n _ : ℝ) ≤ (dyadGrid t₀ n jb : ℝ) from
              dyadGrid_mono t₀ n hdb).trans hjb_le⟩
      calc (N : ℝ≥0∞) = ∑ k ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
        _ = ∑ k ∈ Finset.range N,
              ({ω | (dyadUpPair (X ω) t₀ ε n k).2 < 2 ^ n}).indicator (fun _ => (1 : ℝ≥0∞)) ω :=
            Finset.sum_congr rfl fun k hk => by
              have hmk : ω ∈ {ω | (dyadUpPair (X ω) t₀ ε n k).2 < 2 ^ n} :=
                (hind k (Finset.mem_range.mp hk)).1
              exact (indicator_of_mem hmk (fun _ : Ω => (1 : ℝ≥0∞))).symm
        _ ≤ Mn n ω := ENNReal.sum_le_tsum (Finset.range N)
    exact le_liminf_of_le (by isBoundedDefault) hev
  classical
  let B : Ω → ℝ := fun ω => if D ω = ⊤ then (upcrossCount (X ω) t₀ ε : ℝ) else (D ω).toReal
  have hB_ae : B =ᵐ[P] fun ω => (D ω).toReal := by
    filter_upwards [hD_fin] with ω hω; simp [B, hω.ne]
  have hB_int : Integrable B P := by
    refine (Integrable.congr ?_ hB_ae.symm)
    refine ⟨hDm.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_le_of_lt (b := ∫⁻ ω, D ω ∂P) ?_ (lt_of_le_of_lt hD_int ENNReal.ofReal_lt_top)
    refine lintegral_mono_ae ?_
    filter_upwards [hD_fin] with ω hω
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω.ne]
  refine ⟨B, hB_int, fun ω => ?_⟩
  simp only [B]; split_ifs with htop
  · exact le_rfl
  · have := ENNReal.toReal_mono htop (hup_le_D ω)
    simpa using this

lemma rem_integral_tendsto_zero {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0 → ℝ} (hX : IsContinuousNonnegProcess X)
    {δ lam ε : ℝ} (hδ0 : 0 < δ) (hlam : 0 < lam) (hε0 : 0 < ε)
    (hnull : HasNullZeroSet P X) {t₀ : ℝ≥0} {Bup : Ω → ℝ}
    (hBup_int : Integrable Bup P) (hBup_ge : ∀ ω, (upcrossCount (X ω) t₀ ε : ℝ) ≤ Bup ω)
    {hn : ℕ → ℝ} (hhn_pos : ∀ n, 0 < hn n) (hhn_lt : ∀ n, hn n < (t₀ : ℝ))
    (hhn_t : Tendsto hn atTop (𝓝 0)) {remTerm : ℝ → ℝ → ℝ}
    (hrem_pt_bd : ∀ n, ∀ s ∈ Icc (0 : ℝ) ((t₀ : ℝ) - hn n),
      |remTerm (hn n) s| ≤
        (hn n)⁻¹ * (P {ω | hitZeroTime X (Real.toNNReal s) ω <
            ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ∧
            ε < X ω (Real.toNNReal (s + hn n))}).toReal +
        δ * lam * (P {ω | hitZeroTime X (Real.toNNReal s) ω ≤
            ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)}).toReal)
    (hrem_int_all : ∀ n, IntegrableOn (remTerm (hn n)) (Icc 0 ((t₀ : ℝ) - hn n)) volume) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..((t₀ : ℝ) - hn n), remTerm (hn n) s) atTop (𝓝 0) := by
  have hae0 := ae_prob_zero_eq_zero hX hnull t₀
  have _ := hδ0; have _ := hlam
  -- Bound |∫ remTerm| ≤ I₁(n) + I₂(n)
  let I1 : ℕ → ℝ := fun n =>
    ∫ ω, (hn n)⁻¹ * (volume {s : ℝ | s ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
      hitZeroTime X (Real.toNNReal s) ω < ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ∧
      ε < X ω (Real.toNNReal (s + hn n))}).toReal ∂P
  let I2 : ℕ → ℝ := fun n =>
    δ * lam * ∫ s in Icc (0 : ℝ) (t₀ : ℝ),
      (Icc 0 ((t₀ : ℝ) - hn n)).indicator (fun s =>
        (P {ω | hitZeroTime X (Real.toNNReal s) ω ≤
          ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)}).toReal) s
  -- Joint measurability of {hitZeroTime X s ω ≤ s + h} and {hitZeroTime X s ω < s + h ∧ ε < X(s+h)}
  have hpos_sh_m : ∀ (c : ℝ), MeasurableSet {p : ℝ × Ω |
      ratPosIcc (Real.toNNReal p.1) (Real.toNNReal (p.1 + c)) (X p.2)} := fun c => by
    have hjx := measurable_joint_process hX
    unfold ratPosIcc; rw [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun m => ?_
    have h1 : MeasurableSet {p : ℝ × Ω | (1 : ℝ) / (m + 1) ≤ X p.2 (Real.toNNReal p.1)} :=
      measurableSet_Ici.preimage hjx
    have h2 : MeasurableSet {p : ℝ × Ω | (1 : ℝ) / (m + 1) ≤ X p.2 (Real.toNNReal (p.1 + c))} :=
      measurableSet_Ici.preimage (hjx.comp ((measurable_fst.add_const c).prodMk measurable_snd))
    convert (h1.inter h2).inter (MeasurableSet.iInter fun r : ℚ => ?_) using 1
    · ext p; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]; tauto
    have ha : MeasurableSet {p : ℝ × Ω | (Real.toNNReal p.1 : ℝ) ≤ (r : ℝ)} := by
      simp only [Real.coe_toNNReal']
      exact measurableSet_Iic.preimage (measurable_fst.max measurable_const)
    have hb : MeasurableSet {p : ℝ × Ω | (r : ℝ) ≤ (Real.toNNReal (p.1 + c) : ℝ)} := by
      simp only [Real.coe_toNNReal']
      exact measurableSet_Ici.preimage ((measurable_fst.add_const c).max measurable_const)
    have hc' : MeasurableSet {p : ℝ × Ω | (1 : ℝ) / (m + 1) ≤ X p.2 (Real.toNNReal (r : ℝ))} :=
      measurableSet_Ici.preimage ((hX.2.2 _).comp measurable_snd)
    have heqr : {p : ℝ × Ω | (Real.toNNReal p.1 : ℝ) ≤ (r : ℝ) →
        (r : ℝ) ≤ (Real.toNNReal (p.1 + c) : ℝ) →
        (1 : ℝ) / (m + 1) ≤ X p.2 (Real.toNNReal (r : ℝ))} =
        ({p : ℝ × Ω | (Real.toNNReal p.1 : ℝ) ≤ (r : ℝ)} ∩
          {p : ℝ × Ω | (r : ℝ) ≤ (Real.toNNReal (p.1 + c) : ℝ)})ᶜ ∪
          {p : ℝ × Ω | (1 : ℝ) / (m + 1) ≤ X p.2 (Real.toNNReal (r : ℝ))} := by
      ext p; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff]; tauto
    change MeasurableSet {p : ℝ × Ω | (Real.toNNReal p.1 : ℝ) ≤ (r : ℝ) →
      (r : ℝ) ≤ (Real.toNNReal (p.1 + c) : ℝ) →
      (1 : ℝ) / (m + 1) ≤ X p.2 (Real.toNNReal (r : ℝ))}
    rw [heqr]; exact (ha.inter hb).compl.union hc'
  have hS2_jm : ∀ n, MeasurableSet {p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
      hitZeroTime X (Real.toNNReal p.1) p.2 ≤
        ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞)} := fun n => by
    convert (measurableSet_Icc.preimage measurable_fst).inter (hpos_sh_m (hn n)).compl using 1
    ext ⟨s, ω⟩; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff]
    refine and_congr_right fun hs => ?_
    rw [← pos_on_Icc_iff_ratPosIcc (hX.1 ω) (Real.toNNReal_mono (by linarith [hhn_pos n])),
        Real.toNNReal_add hs.1 (hhn_pos n).le, ← lt_hitZeroTime_iff hX, not_lt]
  have hS1_jm : ∀ n, MeasurableSet {p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
      hitZeroTime X (Real.toNNReal p.1) p.2 <
        ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞) ∧
      ε < X p.2 (Real.toNNReal (p.1 + hn n))} := fun n => by
    have hgt_m : MeasurableSet {p : ℝ × Ω | ε < X p.2 (Real.toNNReal (p.1 + hn n))} :=
      measurableSet_Ioi.preimage
        ((measurable_joint_process hX).comp ((measurable_fst.add_const (hn n)).prodMk measurable_snd))
    convert (hS2_jm n).inter hgt_m using 1
    ext ⟨s, ω⟩; simp only [mem_ofPred_eq, mem_inter_iff]
    refine ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2.le⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, ?_, h3⟩⟩
    refine lt_of_le_of_ne h2 fun heq => ?_
    obtain ⟨τ, _, hτ0, hτeq, _⟩ :=
      hitZeroTime_eq_coe_of_lt_top hX _ ω (heq ▸ ENNReal.coe_lt_top)
    have : τ = Real.toNNReal (s + hn n) := ENNReal.coe_inj.mp (hτeq.trans heq)
    rw [this] at hτ0; linarith
  have hI1_t : Tendsto I1 atTop (𝓝 0) := by
    have h0 : Tendsto I1 atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) :=
      tendsto_integral_of_dominated_convergence Bup
      (fun n => (((((measurable_const : Measurable (1 : ℝ × Ω → ℝ≥0∞)).indicator
        (hS1_jm n)).lintegral_prod_left' (μ := volume)).ennreal_toReal).const_mul
        (hn n)⁻¹).aestronglyMeasurable.congr
        (ae_of_all _ fun ω => by
          dsimp only; congr 1; congr 1
          have hs : MeasurableSet {s : ℝ | s ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
              hitZeroTime X (Real.toNNReal s) ω < ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ∧
              ε < X ω (Real.toNNReal (s + hn n))} :=
            (hS1_jm n).preimage (measurable_id.prodMk measurable_const)
          rw [← lintegral_indicator_one hs]; rfl))
      hBup_int
      (fun n => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (hhn_pos n).le)
          ENNReal.toReal_nonneg), inv_mul_le_iff₀ (hhn_pos n)]
        exact (upcross_volume_bound hX t₀ hε0 (hhn_pos n) (hhn_lt n).le ω).trans
          (mul_le_mul_of_nonneg_left (hBup_ge ω) (hhn_pos n).le))
      (ae_of_all _ fun ω => by
        have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 t₀)
          (hX.1 ω).continuousOn
        rw [Metric.uniformContinuousOn_iff] at huc
        rcases huc ε hε0 with ⟨η, hη, hball⟩
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hhn_t.eventually (gt_mem_nhds hη)] with n hnη
        have hempty : {s : ℝ | s ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
            hitZeroTime X (Real.toNNReal s) ω < ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ∧
            ε < X ω (Real.toNNReal (s + hn n))} = ∅ := by
          ext s; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨hs, hhit, hgt⟩
          obtain ⟨τ, hsτ, hτ0, hτeq, _⟩ :=
            hitZeroTime_eq_coe_of_lt_top hX _ ω (lt_trans hhit ENNReal.coe_lt_top)
          have hτ_lt : τ < Real.toNNReal (s + hn n) :=
            ENNReal.coe_lt_coe.mp (hτeq.trans_lt hhit)
          have hsh_le : Real.toNNReal (s + hn n) ≤ t₀ := by
            change (Real.toNNReal (s + hn n) : ℝ) ≤ (t₀ : ℝ)
            rw [Real.coe_toNNReal _ (by linarith [hs.1, hhn_pos n])]; linarith [hs.2]
          have hd : dist τ (Real.toNNReal (s + hn n)) < η := by
            change |(τ : ℝ) - (Real.toNNReal (s + hn n) : ℝ)| < η
            have h1 : s ≤ (τ : ℝ) := by
              have : (Real.toNNReal s : ℝ) ≤ (τ : ℝ) := hsτ
              rwa [Real.coe_toNNReal s hs.1] at this
            have h2 : (τ : ℝ) < s + hn n := by
              have : (τ : ℝ) < (Real.toNNReal (s + hn n) : ℝ) := hτ_lt
              rwa [Real.coe_toNNReal _ (by linarith [hs.1, hhn_pos n])] at this
            rw [Real.coe_toNNReal _ (by linarith [hs.1, hhn_pos n]), abs_sub_comm,
                abs_of_pos (by linarith)]
            linarith
          have := hball τ ⟨zero_le, hτ_lt.le.trans hsh_le⟩ _ ⟨zero_le, hsh_le⟩ hd
          rw [Real.dist_eq, hτ0, zero_sub, abs_neg, abs_of_pos (hε0.trans hgt)] at this
          linarith
        rw [hempty]; simp)
    simpa only [integral_zero] using h0
  have hI2_t : Tendsto I2 atTop (𝓝 0) := by
    suffices Tendsto (fun n => ∫ s in Icc (0 : ℝ) (t₀ : ℝ),
        (Icc 0 ((t₀ : ℝ) - hn n)).indicator (fun s =>
          (P {ω | hitZeroTime X (Real.toNNReal s) ω ≤
            ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)}).toReal) s) atTop (𝓝 0) by
      simpa [I2] using this.const_mul (δ * lam)
    have h0 : Tendsto (fun n => ∫ s in Icc (0 : ℝ) (t₀ : ℝ),
        (Icc 0 ((t₀ : ℝ) - hn n)).indicator (fun s =>
          (P {ω | hitZeroTime X (Real.toNNReal s) ω ≤
            ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)}).toReal) s) atTop
        (𝓝 (∫ _ in Icc (0 : ℝ) (t₀ : ℝ), (0 : ℝ))) :=
      tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ((((measurable_const : Measurable (1 : ℝ × Ω → ℝ≥0∞)).indicator
        (hS2_jm n)).lintegral_prod_right' (ν := P)).ennreal_toReal).aestronglyMeasurable.congr
        (ae_of_all _ fun s => by
          dsimp only
          by_cases hs : s ∈ Icc (0 : ℝ) ((t₀ : ℝ) - hn n)
          · rw [indicator_of_mem hs]; congr 1
            have hm : MeasurableSet {ω | hitZeroTime X (Real.toNNReal s) ω ≤
                ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)} := by
              have hpre := (hS2_jm n).preimage ((measurable_const (a := s)).prodMk measurable_id)
              convert hpre using 1
              ext ω; simp only [mem_ofPred_eq, mem_preimage, id_eq, hs, true_and]
            rw [← lintegral_indicator_one hm]; congr 1; ext ω
            exact if h : hitZeroTime X (Real.toNNReal s) ω ≤
                ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)
              then (indicator_of_mem (s := {p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
                  hitZeroTime X (Real.toNNReal p.1) p.2 ≤
                    ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞)}) ⟨hs, h⟩ _).trans
                (indicator_of_mem (s := {ω' : Ω | hitZeroTime X (Real.toNNReal s) ω' ≤
                  ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)}) h (1 : Ω → ℝ≥0∞)).symm
              else (indicator_of_notMem (s := {p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
                  hitZeroTime X (Real.toNNReal p.1) p.2 ≤
                    ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞)}) (fun hp => h hp.2) _).trans
                (indicator_of_notMem (s := {ω' : Ω | hitZeroTime X (Real.toNNReal s) ω' ≤
                  ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)}) h (1 : Ω → ℝ≥0∞)).symm
          · rw [indicator_of_notMem hs]
            have h0 : ∀ y : Ω, ({p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
                hitZeroTime X (Real.toNNReal p.1) p.2 ≤
                  ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞)}).indicator (1 : ℝ × Ω → ℝ≥0∞)
                (s, y) = 0 := fun y => indicator_of_notMem (fun hp => hs hp.1) _
            exact (congrArg ENNReal.toReal
              ((lintegral_congr h0).trans lintegral_zero)).trans ENNReal.toReal_zero))
      (integrableOn_const measure_Icc_lt_top.ne)
      (fun n => ae_of_all _ fun s => by
        by_cases hs : s ∈ Icc (0 : ℝ) ((t₀ : ℝ) - hn n)
        · rw [indicator_of_mem hs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          simpa only [ENNReal.toReal_one] using
            ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P))
        · rw [indicator_of_notMem hs, norm_zero]; exact zero_le_one)
      (by filter_upwards [hae0] with s hs0
          have : Tendsto (fun n => (P {ω | hitZeroTime X (Real.toNNReal s) ω ≤
              ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)}).toReal) atTop (𝓝 0) := by
            have hpt : ∀ᵐ ω ∂P, Tendsto (fun n =>
                ({ω | hitZeroTime X (Real.toNNReal s) ω ≤
                  ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)}).indicator (fun _ => (1 : ℝ)) ω)
                atTop (𝓝 0) := by
              filter_upwards [compl_mem_ae_iff.mpr hs0] with ω hω
              have hpos : 0 < X ω (Real.toNNReal s) := lt_of_le_of_ne (hX.2.1 ω _) (Ne.symm hω)
              rcases Metric.continuousAt_iff.mp (hX.1 ω).continuousAt (X ω (Real.toNNReal s) / 2)
                (half_pos hpos) with ⟨η, hη, hb⟩
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [hhn_t.eventually (gt_mem_nhds hη)] with n hnη
              have hnot : ¬(hitZeroTime X (Real.toNNReal s) ω ≤
                  ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)) := by
                rw [not_le]
                by_cases hs_nn : 0 ≤ s
                · rw [Real.toNNReal_add hs_nn (hhn_pos n).le, lt_hitZeroTime_iff hX]
                  intro u hu
                  have hd : dist u (Real.toNNReal s) < η := by
                    change |(u : ℝ) - (Real.toNNReal s : ℝ)| < η
                    have h1 : (Real.toNNReal s : ℝ) ≤ u := hu.1
                    have h2 : (u : ℝ) ≤ (Real.toNNReal s : ℝ) + (Real.toNNReal (hn n) : ℝ) := hu.2
                    rw [Real.coe_toNNReal _ (hhn_pos n).le] at h2
                    rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
                  have := hb hd; rw [Real.dist_eq, abs_lt] at this; linarith
                · push Not at hs_nn
                  rw [Real.toNNReal_of_nonpos hs_nn.le]
                  by_cases hsh0 : s + hn n ≤ 0
                  · rw [Real.toNNReal_of_nonpos hsh0]
                    simpa only [zero_add] using
                      (lt_hitZeroTime_iff hX (T := 0) (t := 0) (ω := ω)).mpr fun u hu => by
                        have : u = 0 := le_antisymm (by simpa using hu.2) zero_le
                        subst this; simpa [Real.toNNReal_of_nonpos hs_nn.le] using hpos
                  · push Not at hsh0
                    rw [← zero_add (Real.toNNReal (s + hn n)), lt_hitZeroTime_iff hX]
                    intro u hu
                    have hd : dist u (Real.toNNReal s) < η := by
                      rw [Real.toNNReal_of_nonpos hs_nn.le]
                      change |(u : ℝ) - 0| < η
                      have h2 : (u : ℝ) ≤ (Real.toNNReal (s + hn n) : ℝ) :=
                        NNReal.coe_le_coe.mpr (by simpa only [zero_add] using hu.2)
                      rw [Real.coe_toNNReal _ hsh0.le] at h2
                      rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg u)]; linarith
                    have := hb hd; rw [Real.dist_eq, abs_lt] at this; linarith
              exact (indicator_of_notMem
                (show ω ∉ {ω | hitZeroTime X (Real.toNNReal s) ω ≤
                  ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)} from hnot)
                (fun _ : Ω => (1 : ℝ))).symm
            have hFm : ∀ n, MeasurableSet {ω | hitZeroTime X (Real.toNNReal s) ω ≤
                ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)} := fun n => by
              have hle : Real.toNNReal s ≤ Real.toNNReal (s + hn n) :=
                Real.toNNReal_mono (by linarith [hhn_pos n])
              have hadd : Real.toNNReal (s + hn n) =
                  Real.toNNReal s + (Real.toNNReal (s + hn n) - Real.toNNReal s) :=
                (add_tsub_cancel_of_le hle).symm
              have heqF : {ω | hitZeroTime X (Real.toNNReal s) ω ≤
                  ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)} =
                  ({ω | ∀ u ∈ Icc (Real.toNNReal s) (Real.toNNReal (s + hn n)),
                    0 < X ω u})ᶜ := by
                ext ω
                change hitZeroTime X (Real.toNNReal s) ω ≤
                  ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ↔
                  ¬ ∀ u ∈ Icc (Real.toNNReal s) (Real.toNNReal (s + hn n)), 0 < X ω u
                conv_lhs => rw [hadd]
                rw [← not_lt, lt_hitZeroTime_iff hX, ← hadd]
              rw [heqF]
              exact (pastSigma_le hX _ _ (measurableSet_pos_Icc_past hX hle le_rfl)).compl
            have hconv : Tendsto (fun n => ∫ ω, ({ω | hitZeroTime X (Real.toNNReal s) ω ≤
                ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)}).indicator (fun _ : Ω => (1 : ℝ)) ω ∂P)
                atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) :=
              tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
                (fun n => (measurable_const.indicator (hFm n)).aestronglyMeasurable)
                (integrable_const 1)
                (fun n => ae_of_all _ fun ω => by
                  by_cases h : ω ∈ {ω | hitZeroTime X (Real.toNNReal s) ω ≤
                    ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)}
                  · rw [indicator_of_mem h, Real.norm_eq_abs]; norm_num
                  · rw [indicator_of_notMem h, norm_zero]; exact zero_le_one)
                hpt
            have heqi : ∀ n, (∫ ω, ({ω | hitZeroTime X (Real.toNNReal s) ω ≤
                ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)}).indicator
                (fun _ : Ω => (1 : ℝ)) ω ∂P) =
                (P {ω | hitZeroTime X (Real.toNNReal s) ω ≤
                  ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)}).toReal := fun n => by
              rw [integral_indicator (hFm n), setIntegral_const, smul_eq_mul, mul_one,
                  Measure.real]
            simpa only [heqi, integral_zero] using hconv
          refine Metric.tendsto_nhds.mpr fun ρ hρ => ?_
          filter_upwards [Metric.tendsto_nhds.mp this ρ hρ] with n hnρ
          by_cases hs : s ∈ Icc (0 : ℝ) ((t₀ : ℝ) - hn n)
          · rw [indicator_of_mem hs]; exact hnρ
          · rw [indicator_of_notMem hs, Real.dist_eq, sub_zero, abs_zero]; exact hρ)
    simpa only [integral_zero] using h0
  have hrem_bd : ∀ n, |∫ s in (0 : ℝ)..((t₀ : ℝ) - hn n), remTerm (hn n) s| ≤ I1 n + I2 n := by
    intro n
    have hlen : 0 ≤ (t₀ : ℝ) - hn n := (sub_pos.mpr (hhn_lt n)).le
    rw [intervalIntegral.integral_of_le hlen]
    have hton1 : ∫ s in Icc (0 : ℝ) ((t₀ : ℝ) - hn n),
        (hn n)⁻¹ * (P {ω | hitZeroTime X (Real.toNNReal s) ω <
          ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ∧
          ε < X ω (Real.toNNReal (s + hn n))}).toReal = I1 n := by
      simp only [I1, integral_const_mul]
      congr 1
      have hfm1 : Measurable (fun p : ℝ × Ω =>
          ({p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
            hitZeroTime X (Real.toNNReal p.1) p.2 <
              ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞) ∧
            ε < X p.2 (Real.toNNReal (p.1 + hn n))}).indicator (1 : ℝ × Ω → ℝ≥0∞) p) :=
        measurable_const.indicator (hS1_jm n)
      have hlin : (∫⁻ s, ∫⁻ ω, ({p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
            hitZeroTime X (Real.toNNReal p.1) p.2 <
              ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞) ∧
            ε < X p.2 (Real.toNNReal (p.1 + hn n))}).indicator (1 : ℝ × Ω → ℝ≥0∞) (s, ω)
            ∂P ∂volume) =
          ∫⁻ ω, ∫⁻ s, ({p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
            hitZeroTime X (Real.toNNReal p.1) p.2 <
              ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞) ∧
            ε < X p.2 (Real.toNNReal (p.1 + hn n))}).indicator (1 : ℝ × Ω → ℝ≥0∞) (s, ω)
            ∂volume ∂P :=
        lintegral_lintegral_swap hfm1.aemeasurable
      have hL : (∫⁻ s, ∫⁻ ω, ({p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
          hitZeroTime X (Real.toNNReal p.1) p.2 < ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞) ∧
          ε < X p.2 (Real.toNNReal (p.1 + hn n))}).indicator 1 (s, ω) ∂P ∂volume).toReal =
          ∫ s in Icc (0 : ℝ) ((t₀ : ℝ) - hn n),
            (P {ω | hitZeroTime X (Real.toNNReal s) ω <
              ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ∧
              ε < X ω (Real.toNNReal (s + hn n))}).toReal := by
        have hfn_m : Measurable (fun s : ℝ => ∫⁻ ω, ({p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
            hitZeroTime X (Real.toNNReal p.1) p.2 <
              ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞) ∧
            ε < X p.2 (Real.toNNReal (p.1 + hn n))}).indicator
            (1 : ℝ × Ω → ℝ≥0∞) (s, ω) ∂P) :=
          ((measurable_const : Measurable (1 : ℝ × Ω → ℝ≥0∞)).indicator
            (hS1_jm n)).lintegral_prod_right'
        have hfin : ∀ s, (∫⁻ ω, ({p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
            hitZeroTime X (Real.toNNReal p.1) p.2 <
              ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞) ∧
            ε < X p.2 (Real.toNNReal (p.1 + hn n))}).indicator
            (1 : ℝ × Ω → ℝ≥0∞) (s, ω) ∂P) ≠ ⊤ := fun s =>
          ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun ω =>
            indicator_le_self' (fun _ _ => zero_le) (s, ω)).trans
            (by change (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P) ≤ 1
                rw [lintegral_const, measure_univ, mul_one]))
        rw [← integral_toReal hfn_m.aemeasurable (ae_of_all _ fun s => (hfin s).lt_top),
            ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        by_cases hs : s ∈ Icc (0 : ℝ) ((t₀ : ℝ) - hn n)
        · rw [indicator_of_mem hs]
          have hm : MeasurableSet {ω | hitZeroTime X (Real.toNNReal s) ω <
              ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ∧
              ε < X ω (Real.toNNReal (s + hn n))} := by
            have hpre := (hS1_jm n).preimage ((measurable_const (a := s)).prodMk measurable_id)
            convert hpre using 1
            ext ω; simp only [mem_ofPred_eq, mem_preimage, id_eq, hs, true_and]
          refine congrArg ENNReal.toReal ((lintegral_congr fun ω => ?_).trans
            (lintegral_indicator_one hm))
          exact if h : hitZeroTime X (Real.toNNReal s) ω <
              ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ∧
              ε < X ω (Real.toNNReal (s + hn n))
            then (indicator_of_mem (s := {p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
                hitZeroTime X (Real.toNNReal p.1) p.2 <
                  ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞) ∧
                ε < X p.2 (Real.toNNReal (p.1 + hn n))}) ⟨hs, h⟩ (1 : ℝ × Ω → ℝ≥0∞)).trans
              (indicator_of_mem (s := {ω' : Ω | hitZeroTime X (Real.toNNReal s) ω' <
                ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ∧
                ε < X ω' (Real.toNNReal (s + hn n))}) h (1 : Ω → ℝ≥0∞)).symm
            else (indicator_of_notMem (s := {p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
                hitZeroTime X (Real.toNNReal p.1) p.2 <
                  ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞) ∧
                ε < X p.2 (Real.toNNReal (p.1 + hn n))}) (fun hp => h hp.2)
                (1 : ℝ × Ω → ℝ≥0∞)).trans
              (indicator_of_notMem (s := {ω' : Ω | hitZeroTime X (Real.toNNReal s) ω' <
                ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ∧
                ε < X ω' (Real.toNNReal (s + hn n))}) h (1 : Ω → ℝ≥0∞)).symm
        · rw [indicator_of_notMem hs]
          have hzero : ∀ ω, ({p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
              hitZeroTime X (Real.toNNReal p.1) p.2 <
                ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞) ∧
              ε < X p.2 (Real.toNNReal (p.1 + hn n))}).indicator (1 : ℝ × Ω → ℝ≥0∞)
              (s, ω) = 0 := fun ω => indicator_of_notMem (fun hp => hs hp.1) _
          exact (congrArg ENNReal.toReal
            ((lintegral_congr hzero).trans lintegral_zero)).trans ENNReal.toReal_zero
      have hR : (∫⁻ ω, ∫⁻ s, ({p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
          hitZeroTime X (Real.toNNReal p.1) p.2 < ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞) ∧
          ε < X p.2 (Real.toNNReal (p.1 + hn n))}).indicator 1 (s, ω) ∂volume ∂P).toReal =
          ∫ ω, (volume {s : ℝ | s ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
            hitZeroTime X (Real.toNNReal s) ω < ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ∧
            ε < X ω (Real.toNNReal (s + hn n))}).toReal ∂P := by
        have hfn_m : Measurable (fun ω : Ω => ∫⁻ s : ℝ,
            ({p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
              hitZeroTime X (Real.toNNReal p.1) p.2 <
                ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞) ∧
              ε < X p.2 (Real.toNNReal (p.1 + hn n))}).indicator
            (1 : ℝ × Ω → ℝ≥0∞) (s, ω) ∂volume) :=
          ((measurable_const : Measurable (1 : ℝ × Ω → ℝ≥0∞)).indicator
            (hS1_jm n)).lintegral_prod_left'
        have hfin : ∀ ω : Ω, (∫⁻ s : ℝ,
            ({p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
              hitZeroTime X (Real.toNNReal p.1) p.2 <
                ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞) ∧
              ε < X p.2 (Real.toNNReal (p.1 + hn n))}).indicator
            (1 : ℝ × Ω → ℝ≥0∞) (s, ω) ∂volume) < ⊤ := fun ω =>
          lt_of_le_of_lt ((lintegral_mono fun s =>
            (if h : s ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
                hitZeroTime X (Real.toNNReal s) ω < ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ∧
                ε < X ω (Real.toNNReal (s + hn n))
              then (indicator_of_mem (s := {p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
                  hitZeroTime X (Real.toNNReal p.1) p.2 <
                    ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞) ∧
                  ε < X p.2 (Real.toNNReal (p.1 + hn n))}) h (1 : ℝ × Ω → ℝ≥0∞)).trans_le
                ((indicator_of_mem (s := Icc (0 : ℝ) (t₀ : ℝ))
                  ⟨h.1.1, h.1.2.trans (by linarith [hhn_pos n])⟩ (1 : ℝ → ℝ≥0∞)).symm.le)
              else (indicator_of_notMem (s := {p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
                  hitZeroTime X (Real.toNNReal p.1) p.2 <
                    ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞) ∧
                  ε < X p.2 (Real.toNNReal (p.1 + hn n))}) h (1 : ℝ × Ω → ℝ≥0∞)).trans_le
                zero_le)).trans_eq
            (lintegral_indicator_one measurableSet_Icc)) measure_Icc_lt_top
        rw [← integral_toReal hfn_m.aemeasurable (ae_of_all _ hfin)]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        have hm : MeasurableSet {s : ℝ | s ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
            hitZeroTime X (Real.toNNReal s) ω < ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ∧
            ε < X ω (Real.toNNReal (s + hn n))} :=
          (hS1_jm n).preimage (measurable_id.prodMk measurable_const)
        exact congrArg ENNReal.toReal (lintegral_indicator_one hm)
      rw [← hL, hlin, hR]
    have hi_p1 : IntegrableOn (fun s => (hn n)⁻¹ * (P {ω | hitZeroTime X (Real.toNNReal s) ω <
        ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ∧
        ε < X ω (Real.toNNReal (s + hn n))}).toReal) (Icc 0 ((t₀ : ℝ) - hn n)) volume :=
      Integrable.of_bound (((((measurable_const : Measurable (1 : ℝ × Ω → ℝ≥0∞)).indicator
        (hS1_jm n)).lintegral_prod_right'.ennreal_toReal).const_mul (hn n)⁻¹).aestronglyMeasurable.congr
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            congr 1; congr 1
            have hm : MeasurableSet {ω | hitZeroTime X (Real.toNNReal s) ω <
                ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ∧
                ε < X ω (Real.toNNReal (s + hn n))} := by
              have hpre := (hS1_jm n).preimage ((measurable_const (a := s)).prodMk measurable_id)
              convert hpre using 1
              ext ω; simp only [mem_ofPred_eq, mem_preimage, id_eq, hs, true_and]
            rw [← lintegral_indicator_one hm]; congr 1; ext ω
            exact if h : hitZeroTime X (Real.toNNReal s) ω <
                ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ∧
                ε < X ω (Real.toNNReal (s + hn n))
              then (indicator_of_mem (s := {p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
                  hitZeroTime X (Real.toNNReal p.1) p.2 <
                    ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞) ∧
                  ε < X p.2 (Real.toNNReal (p.1 + hn n))}) ⟨hs, h⟩ _).trans
                (indicator_of_mem (s := {ω' : Ω | hitZeroTime X (Real.toNNReal s) ω' <
                  ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ∧
                  ε < X ω' (Real.toNNReal (s + hn n))}) h (1 : Ω → ℝ≥0∞)).symm
              else (indicator_of_notMem (s := {p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
                  hitZeroTime X (Real.toNNReal p.1) p.2 <
                    ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞) ∧
                  ε < X p.2 (Real.toNNReal (p.1 + hn n))}) (fun hp => h hp.2) _).trans
                (indicator_of_notMem (s := {ω' : Ω | hitZeroTime X (Real.toNNReal s) ω' <
                  ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ∧
                  ε < X ω' (Real.toNNReal (s + hn n))}) h (1 : Ω → ℝ≥0∞)).symm))
        ((hn n)⁻¹) (ae_of_all _ fun s => by
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (inv_nonneg.mpr (hhn_pos n).le) ENNReal.toReal_nonneg)]
          exact mul_le_of_le_one_right (inv_nonneg.mpr (hhn_pos n).le)
            (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P))))
    have hi_p2 : IntegrableOn (fun s => δ * lam * (P {ω | hitZeroTime X (Real.toNNReal s) ω ≤
        ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)}).toReal) (Icc 0 ((t₀ : ℝ) - hn n)) volume :=
      Integrable.of_bound (((((measurable_const : Measurable (1 : ℝ × Ω → ℝ≥0∞)).indicator
        (hS2_jm n)).lintegral_prod_right'.ennreal_toReal).const_mul (δ * lam)).aestronglyMeasurable.congr
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            congr 1; congr 1
            have hm : MeasurableSet {ω | hitZeroTime X (Real.toNNReal s) ω ≤
                ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)} := by
              have hpre := (hS2_jm n).preimage ((measurable_const (a := s)).prodMk measurable_id)
              convert hpre using 1
              ext ω; simp only [mem_ofPred_eq, mem_preimage, id_eq, hs, true_and]
            rw [← lintegral_indicator_one hm]; congr 1; ext ω
            exact if h : hitZeroTime X (Real.toNNReal s) ω ≤
                ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)
              then (indicator_of_mem (s := {p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
                  hitZeroTime X (Real.toNNReal p.1) p.2 ≤
                    ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞)}) ⟨hs, h⟩ _).trans
                (indicator_of_mem (s := {ω' : Ω | hitZeroTime X (Real.toNNReal s) ω' ≤
                  ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)}) h (1 : Ω → ℝ≥0∞)).symm
              else (indicator_of_notMem (s := {p : ℝ × Ω | p.1 ∈ Icc 0 ((t₀ : ℝ) - hn n) ∧
                  hitZeroTime X (Real.toNNReal p.1) p.2 ≤
                    ((Real.toNNReal (p.1 + hn n) : ℝ≥0) : ℝ≥0∞)}) (fun hp => h hp.2) _).trans
                (indicator_of_notMem (s := {ω' : Ω | hitZeroTime X (Real.toNNReal s) ω' ≤
                  ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)}) h (1 : Ω → ℝ≥0∞)).symm))
        (δ * lam) (ae_of_all _ fun s => by
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (mul_nonneg hδ0.le hlam.le) ENNReal.toReal_nonneg)]
          exact mul_le_of_le_one_right (by positivity)
            (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P))))
    have hrem_i : IntegrableOn (remTerm (hn n)) (Icc 0 ((t₀ : ℝ) - hn n)) volume :=
      hrem_int_all n
    rw [← integral_Icc_eq_integral_Ioc]
    calc |∫ s in Icc 0 ((t₀ : ℝ) - hn n), remTerm (hn n) s|
        ≤ ∫ s in Icc 0 ((t₀ : ℝ) - hn n), |remTerm (hn n) s| :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ s in Icc 0 ((t₀ : ℝ) - hn n),
            ((hn n)⁻¹ * (P {ω | hitZeroTime X (Real.toNNReal s) ω <
                ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ∧
                ε < X ω (Real.toNNReal (s + hn n))}).toReal +
              δ * lam * (P {ω | hitZeroTime X (Real.toNNReal s) ω ≤
                ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)}).toReal) :=
          setIntegral_mono_on hrem_i.norm (hi_p1.add hi_p2) measurableSet_Icc (hrem_pt_bd n)
      _ = I1 n + I2 n := by
          rw [integral_add hi_p1 hi_p2, hton1]; congr 1
          simp only [I2]
          rw [integral_const_mul, setIntegral_indicator measurableSet_Icc,
              inter_eq_self_of_subset_right (Icc_subset_Icc_right (by linarith [hhn_pos n]))]
  refine Metric.tendsto_nhds.mpr fun ρ hρ => ?_
  filter_upwards [Metric.tendsto_nhds.mp (by simpa using hI1_t.add hI2_t) ρ hρ] with n hn'
  rw [Real.dist_eq, sub_zero] at hn' ⊢
  exact (hrem_bd n).trans_lt ((le_abs_self _).trans_lt hn')

lemma unconditional_laplace_eps {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0 → ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hM : IsMarkovProcess P X) (hstop : ∀ T : ℝ≥0, HasStoppedBesselLaw δ P X T)
    (hnull : HasNullZeroSet P X) {t₀ : ℝ≥0} (htpos : 0 < t₀) {lam : ℝ} (hlam : 0 < lam)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (∫ ω, uEps δ lam (t₀ : ℝ) ε (t₀ : ℝ) ((X ω t₀) ^ 2) ∂P) -
      (∫ ω, uEps δ lam (t₀ : ℝ) ε 0 ((X ω 0) ^ 2) ∂P) =
    ∫ s in Icc (0 : ℝ) (t₀ : ℝ),
      (∫ ω, genUEps δ lam (t₀ : ℝ) ε s ((X ω (Real.toNNReal s)) ^ 2) ∂P) := by
  have hX := hM.1
  have htp : 0 < (t₀ : ℝ) := htpos
  obtain ⟨hu_c, _, hgen_c⟩ :=
    continuous_uEps_and_gen (δ := δ) (lam := lam) (t₀ := (t₀ : ℝ)) (ε := ε) hlam hε0
  obtain ⟨Bup, hBup_int, hBup_ge⟩ := upcrossCount_integrable hM hδ0 hδ2 hstop t₀ hε0
  let g : ℝ → ℝ := fun s => ∫ ω, uEps δ lam (t₀ : ℝ) ε s ((X ω (Real.toNNReal s)) ^ 2) ∂P
  let ψ : ℝ → ℝ := fun s => ∫ ω, genUEps δ lam (t₀ : ℝ) ε s ((X ω (Real.toNNReal s)) ^ 2) ∂P
  have hg_cont : ContinuousOn g (Icc 0 (t₀ : ℝ)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_seqContinuous.mpr fun seq p hseq => ?_
    have hst : Tendsto (fun n => (seq n : ℝ)) atTop (𝓝 (p : ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hseq
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ((hu_c.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ => ⟨(seq n).2.2, trivial⟩).measurable.comp
        ((hX.2.2 _).pow_const 2)).aestronglyMeasurable)
      (integrable_const 1)
      (fun n => ae_of_all _ fun ω => by
        have hb := uEps_bounds (ε := ε) hδ0 hlam (seq n).2.2
          (sq_nonneg (X ω (Real.toNNReal (seq n : ℝ))))
        exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg hb.1).trans_le hb.2))
      (ae_of_all _ fun ω =>
        tendsto_Iic_prod (F := fun q : ℝ × ℝ => uEps δ lam (t₀ : ℝ) ε q.1 q.2)
          hu_c p.2.2 hst (((hX.1 ω).continuousAt.tendsto.comp
            (continuous_real_toNNReal.continuousAt.tendsto.comp hst)).pow 2)
          fun n => (seq n).2.2)
  have hψ_cont : ContinuousOn ψ (Icc 0 (t₀ : ℝ)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_seqContinuous.mpr fun seq p hseq => ?_
    have hst : Tendsto (fun n => (seq n : ℝ)) atTop (𝓝 (p : ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hseq
    refine tendsto_integral_of_dominated_convergence (fun _ => genBoundConst δ lam)
      (fun n => ((cont_genUEps_comp hgen_c continuous_const continuous_id
        fun _ => (seq n).2.2).measurable.comp
        ((hX.2.2 _).pow_const 2)).aestronglyMeasurable)
      (integrable_const _)
      (fun n => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        exact genUEps_uniform_bound hδ0 hδ2 hlam hε0 hε1 (seq n).2.2 (sq_nonneg _))
      (ae_of_all _ fun ω =>
        tendsto_Iic_prod (F := fun q : ℝ × ℝ => genUEps δ lam (t₀ : ℝ) ε q.1 q.2)
          hgen_c p.2.2 hst (((hX.1 ω).continuousAt.tendsto.comp
            (continuous_real_toNNReal.continuousAt.tendsto.comp hst)).pow 2)
          fun n => (seq n).2.2)
  -- Take h_n = t₀ / (n + 2) → 0⁺ and average (g(s + h_n) - g(s)) / h_n over s ∈ [0, t₀ - h_n]
  let hn : ℕ → ℝ := fun n => (t₀ : ℝ) / ((n : ℝ) + 2)
  have hhn_pos : ∀ n, 0 < hn n := fun n => by positivity
  have hhn_lt : ∀ n, hn n < (t₀ : ℝ) := fun n =>
    div_lt_self htp (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hhn_t : Tendsto hn atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have avg_end : ∀ (L : ℝ) (a b : ℕ → ℝ),
      (∀ n, 0 ≤ a n ∧ a n < b n ∧ b n ≤ (t₀ : ℝ) ∧ b n - a n = hn n) →
      (∀ γ > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (a n) (b n), |g s - L| ≤ γ) →
      Tendsto (fun n => (hn n)⁻¹ * ∫ s in (a n)..(b n), g s) atTop (𝓝 L) := by
    intro L a b hab hclose
    refine Metric.tendsto_nhds.mpr fun ρ hρ => ?_
    filter_upwards [hclose (ρ / 2) (half_pos hρ)] with n hnρ
    obtain ⟨ha0, habn, hbt, hlen⟩ := hab n
    have hgi : IntervalIntegrable g volume (a n) (b n) :=
      (hg_cont.mono fun s hs => ⟨ha0.trans hs.1, hs.2.trans hbt⟩).intervalIntegrable_of_Icc habn.le
    have havg : (hn n)⁻¹ * (∫ s in (a n)..(b n), g s) - L =
        (hn n)⁻¹ * ∫ s in (a n)..(b n), (g s - L) := by
      rw [intervalIntegral.integral_sub hgi intervalIntegrable_const,
          intervalIntegral.integral_const, hlen, smul_eq_mul]
      have hne : hn n ≠ 0 := (hhn_pos n).ne'; field_simp
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a n) (b := b n)
      (f := fun s => g s - L) (C := ρ / 2) fun s hs => by
        rw [uIoc_of_le habn.le] at hs; rw [Real.norm_eq_abs]; exact hnρ s ⟨hs.1.le, hs.2⟩
    simp only [Real.norm_eq_abs, hlen, abs_of_pos (hhn_pos n)] at hbd
    rw [Real.dist_eq, havg, abs_mul, abs_of_pos (inv_pos.mpr (hhn_pos n))]
    have : (hn n)⁻¹ * |∫ s in (a n)..(b n), (g s - L)| ≤ ρ / 2 := by
      rw [inv_mul_le_iff₀ (hhn_pos n)]; linarith
    linarith
  have hL_lim : Tendsto (fun n =>
      (hn n)⁻¹ * ∫ s in (0 : ℝ)..((t₀ : ℝ) - hn n), (g (s + hn n) - g s)) atTop
      (𝓝 (g (t₀ : ℝ) - g 0)) := by
    have hid : ∀ n, (hn n)⁻¹ * ∫ s in (0 : ℝ)..((t₀ : ℝ) - hn n), (g (s + hn n) - g s) =
        ((hn n)⁻¹ * ∫ s in ((t₀ : ℝ) - hn n)..(t₀ : ℝ), g s) -
          ((hn n)⁻¹ * ∫ s in (0 : ℝ)..(hn n), g s) := by
      intro n
      have hh := hhn_lt n
      have h1 : IntervalIntegrable (fun s => g (s + hn n)) volume 0 ((t₀ : ℝ) - hn n) :=
        (hg_cont.comp (continuous_id.add continuous_const).continuousOn fun s hs =>
          (⟨by have h1 : 0 ≤ s := hs.1; linarith [hhn_pos n],
            by have h2 : s ≤ (t₀ : ℝ) - hn n := hs.2; linarith⟩ :
            s + hn n ∈ Icc (0 : ℝ) (t₀ : ℝ))).intervalIntegrable_of_Icc (by linarith)
      have h2 : IntervalIntegrable g volume 0 ((t₀ : ℝ) - hn n) :=
        (hg_cont.mono (Icc_subset_Icc_right (by linarith [hhn_pos n]))).intervalIntegrable_of_Icc
          (by linarith)
      rw [intervalIntegral.integral_sub h1 h2,
          intervalIntegral.integral_comp_add_right g (hn n), zero_add, sub_add_cancel]
      have ha1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hg_cont.mono (Icc_subset_Icc_right hh.le)).intervalIntegrable_of_Icc (hhn_pos n).le)
        ((hg_cont.mono (Icc_subset_Icc_left (hhn_pos n).le)).intervalIntegrable_of_Icc (by linarith))
      have ha2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) h2
        ((hg_cont.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc
          (by linarith [hhn_pos n]))
      rw [← ha1] at ha2
      rw [show (∫ s in (hn n)..(t₀ : ℝ), g s) - (∫ s in (0 : ℝ)..((t₀ : ℝ) - hn n), g s) =
        (∫ s in ((t₀ : ℝ) - hn n)..(t₀ : ℝ), g s) - (∫ s in (0 : ℝ)..(hn n), g s) by linarith,
        mul_sub]
    simp_rw [hid]
    refine (avg_end (g (t₀ : ℝ)) (fun n => (t₀ : ℝ) - hn n) (fun _ => (t₀ : ℝ))
      (fun n => ⟨by linarith [hhn_lt n], by linarith [hhn_pos n], le_rfl, by ring⟩)
      (fun γ hγ => by
        rcases Metric.continuousWithinAt_iff.mp (hg_cont.continuousWithinAt
          (right_mem_Icc.mpr htp.le)) γ hγ with ⟨η, hη, hb⟩
        filter_upwards [hhn_t.eventually (gt_mem_nhds hη)] with n hnη s hs
        exact (hb ⟨by linarith [hs.1, hhn_lt n], hs.2⟩ (by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1])).le)).sub
      (avg_end (g 0) (fun _ => 0) hn
        (fun n => ⟨le_rfl, hhn_pos n, (hhn_lt n).le, by ring⟩)
        (fun γ hγ => by
          rcases Metric.continuousWithinAt_iff.mp (hg_cont.continuousWithinAt
            (left_mem_Icc.mpr htp.le)) γ hγ with ⟨η, hη, hb⟩
          filter_upwards [hhn_t.eventually (gt_mem_nhds hη)] with n hnη s hs
          exact (hb ⟨hs.1, hs.2.trans (hhn_lt n).le⟩ (by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2])).le))
  -- Decompose g(s + h) - g(s) for s ∈ [0, t₀ - h] via stopped_dynkin_transfer + I₁ + I₂!
  let dynTerm : ℝ → ℝ → ℝ := fun h s =>
    (h)⁻¹ * ∫ ω, (∫ r in (0 : ℝ)..(stopDur X (Real.toNNReal s) (Real.toNNReal h) ω : ℝ),
      genUEps δ lam (t₀ : ℝ) ε (s + r)
        ((X ω (Real.toNNReal s + Real.toNNReal r)) ^ 2)) ∂P
  let remTerm : ℝ → ℝ → ℝ := fun h s =>
    (h)⁻¹ * ∫ ω,
      (uEps δ lam (t₀ : ℝ) ε (s + h) ((X ω (Real.toNNReal (s + h))) ^ 2) -
        uEps δ lam (t₀ : ℝ) ε
          (s + (stopDur X (Real.toNNReal s) (Real.toNNReal h) ω : ℝ))
          ((X ω (Real.toNNReal s + stopDur X (Real.toNNReal s) (Real.toNNReal h) ω)) ^ 2)) ∂P
  have hpt_split : ∀ n, ∀ s ∈ Icc (0 : ℝ) ((t₀ : ℝ) - hn n),
      (hn n)⁻¹ * (g (s + hn n) - g s) = dynTerm (hn n) s + remTerm (hn n) s := by
    intro n s hs
    have hh0 := (hhn_pos n).le
    have hsh_nn : Real.toNNReal s + Real.toNNReal (hn n) ≤ t₀ := by
      change (Real.toNNReal s : ℝ) + (Real.toNNReal (hn n) : ℝ) ≤ (t₀ : ℝ)
      rw [Real.coe_toNNReal s hs.1, Real.coe_toNNReal _ hh0]; linarith [hs.2]
    have hdyn := stopped_dynkin_transfer hX hδ0 hδ2 hlam hε0 hε1 hsh_nn
      (hstop (Real.toNNReal s))
    simp only [NNReal.coe_add, Real.coe_toNNReal s hs.1] at hdyn
    have hsh_eq : Real.toNNReal (s + hn n) = Real.toNNReal s + Real.toNNReal (hn n) :=
      Real.toNNReal_add hs.1 hh0
    have hsh_le : s + hn n ≤ (t₀ : ℝ) := by linarith [hs.2]
    have hs_le : s ≤ (t₀ : ℝ) := by linarith [hs.2, hh0]
    have hi_sh : Integrable (fun ω =>
        uEps δ lam (t₀ : ℝ) ε (s + hn n) ((X ω (Real.toNNReal (s + hn n))) ^ 2)) P :=
      Integrable.of_bound ((hu_c.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ => ⟨hsh_le, trivial⟩).measurable.comp
        ((hX.2.2 _).pow_const 2)).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
          have hb := uEps_bounds (ε := ε) hδ0 hlam hsh_le
            (sq_nonneg (X ω (Real.toNNReal (s + hn n))))
          exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg hb.1).trans_le hb.2))
    have hi_s : Integrable (fun ω =>
        uEps δ lam (t₀ : ℝ) ε s ((X ω (Real.toNNReal s)) ^ 2)) P :=
      Integrable.of_bound ((hu_c.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ => ⟨hs_le, trivial⟩).measurable.comp
        ((hX.2.2 _).pow_const 2)).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
          have hb := uEps_bounds (ε := ε) hδ0 hlam hs_le (sq_nonneg (X ω (Real.toNNReal s)))
          exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg hb.1).trans_le hb.2))
    have hstop_m : Measurable (fun ω =>
        (stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ)) :=
      measurable_of_tendsto_metrizable
        (fun m => (measurable_from_nat (f := fun j => (dyadGrid _ m j : ℝ))).comp
          ((measurable_dyadHitIdx_pi _ m).comp (measurable_stoppedFrom hX _)))
        (tendsto_pi_nhds.mpr (dyadGrid_dyadHitIdx_tendsto hX _ _))
    have hi_st : Integrable (fun ω =>
        uEps δ lam (t₀ : ℝ) ε
          (s + (stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ))
          ((X ω (Real.toNNReal s + stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω)) ^ 2)) P := by
      let cl : ℝ → ℝ := fun r => min (hn n) (max 0 r)
      have huc2 : Continuous (fun p : ℝ × ℝ => uEps δ lam (t₀ : ℝ) ε (s + cl p.1) p.2) :=
        hu_c.comp_continuous ((continuous_const.add
          (continuous_const.min (continuous_const.max continuous_fst))).prodMk continuous_snd)
          fun p => ⟨show s + cl p.1 ≤ (t₀ : ℝ) by
            have : cl p.1 ≤ hn n := min_le_left _ _; linarith [hsh_le], trivial⟩
      have hm := huc2.measurable.comp (hstop_m.prodMk
        (((measurable_joint_process hX).comp
          ((hstop_m.const_add s).prodMk measurable_id)).pow_const 2))
      refine Integrable.of_bound (hm.aestronglyMeasurable.congr (ae_of_all _ fun ω => ?_)) 1
        (ae_of_all _ fun ω => by
          have hdle : (stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ) ≤ hn n := by
            have := stopDur_le X (Real.toNNReal s) (Real.toNNReal (hn n)) ω
            change _ ≤ (Real.toNNReal (hn n) : ℝ) at this; rwa [Real.coe_toNNReal _ hh0] at this
          have hsd_le : s + (stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ) ≤
              (t₀ : ℝ) := by linarith [hsh_le]
          have hb := uEps_bounds (ε := ε) hδ0 hlam hsd_le
            (sq_nonneg (X ω (Real.toNNReal s + stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω)))
          exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg hb.1).trans_le hb.2))
      have hdle : (stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ) ≤ hn n := by
        have := stopDur_le X (Real.toNNReal s) (Real.toNNReal (hn n)) ω
        change _ ≤ (Real.toNNReal (hn n) : ℝ) at this; rwa [Real.coe_toNNReal _ hh0] at this
      simp [cl, min_eq_right hdle,
        Real.toNNReal_add hs.1 (NNReal.coe_nonneg _), Real.toNNReal_coe]
    simp only [dynTerm, remTerm, ← hdyn, g]
    rw [integral_sub hi_st hi_s, integral_sub hi_sh hi_st]; ring
  -- Bound |remTerm (hn n) s| pointwise and integrate over s ∈ [0, t₀ - hn n] → 0!
  have hrem_pt_bd : ∀ n, ∀ s ∈ Icc (0 : ℝ) ((t₀ : ℝ) - hn n),
      |remTerm (hn n) s| ≤
        (hn n)⁻¹ * (P {ω | hitZeroTime X (Real.toNNReal s) ω <
            ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ∧
            ε < X ω (Real.toNNReal (s + hn n))}).toReal +
        δ * lam * (P {ω | hitZeroTime X (Real.toNNReal s) ω ≤
            ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)}).toReal := by
    intro n s hs
    have hh0 := (hhn_pos n).le
    have hsh_add : Real.toNNReal (s + hn n) = Real.toNNReal s + Real.toNNReal (hn n) :=
      Real.toNNReal_add hs.1 hh0
    let E1 : Set Ω := {ω | hitZeroTime X (Real.toNNReal s) ω <
        ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ∧ ε < X ω (Real.toNNReal (s + hn n))}
    let E2 : Set Ω := {ω | hitZeroTime X (Real.toNNReal s) ω ≤
        ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)}
    have hE2m : MeasurableSet E2 := by
      have : E2 = ({ω | ∀ u ∈ Icc (Real.toNNReal s) (Real.toNNReal (s + hn n)), 0 < X ω u})ᶜ := by
        ext ω
        change hitZeroTime X (Real.toNNReal s) ω ≤ ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) ↔
          ¬ ∀ u ∈ Icc (Real.toNNReal s) (Real.toNNReal (s + hn n)), 0 < X ω u
        rw [hsh_add, ← lt_hitZeroTime_iff hX, not_lt]
      rw [this]
      exact (pastSigma_le hX _ _ (measurableSet_pos_Icc_past hX
        (by rw [hsh_add]; exact le_self_add) le_rfl)).compl
    have hE1m : MeasurableSet E1 := by
      have hlt_m : MeasurableSet {ω | hitZeroTime X (Real.toNNReal s) ω <
          ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)} := by
        -- hitZeroTime < s + h ↔ ∃ k, hitZeroTime ≤ s + h * (1 - 1/(k+2))
        have heq : {ω | hitZeroTime X (Real.toNNReal s) ω <
            ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞)} =
            E2 ∩ (({ω | X ω (Real.toNNReal (s + hn n)) = 0})ᶜ ∪
              ⋃ k : ℕ, ({ω | ∀ u ∈ Icc (Real.toNNReal s)
                (Real.toNNReal (s + hn n * (1 - 1 / ((k : ℝ) + 2)))), 0 < X ω u})ᶜ) := by
          ext ω
          simp only [E2, mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, mem_iUnion]
          constructor
          · intro hlt
            refine ⟨hlt.le, ?_⟩
            by_cases hz : X ω (Real.toNNReal (s + hn n)) = 0
            · right
              obtain ⟨τ, hsτ, hτ0, hτeq, _⟩ :=
                hitZeroTime_eq_coe_of_lt_top hX _ ω (lt_trans hlt ENNReal.coe_lt_top)
              have hτ_lt : (τ : ℝ) < s + hn n := by
                have : (τ : ℝ) < (Real.toNNReal (s + hn n) : ℝ) :=
                  ENNReal.coe_lt_coe.mp (hτeq.trans_lt hlt)
                rwa [Real.coe_toNNReal _ (by linarith [hs.1])] at this
              obtain ⟨k, hk⟩ := exists_nat_gt (hn n / (s + hn n - (τ : ℝ)))
              refine ⟨k, fun hall => (hall τ ⟨hsτ, ?_⟩).ne' hτ0⟩
              have h1 : hn n / ((k : ℝ) + 2) < s + hn n - (τ : ℝ) := by
                have hkp : (0 : ℝ) < (k : ℝ) + 2 := by positivity
                rw [div_lt_iff₀ hkp]
                have := (div_lt_iff₀ (by linarith : 0 < s + hn n - (τ : ℝ))).mp hk
                nlinarith [show 0 < s + hn n - (τ : ℝ) by linarith]
              have hpos_r : 0 ≤ s + hn n * (1 - 1 / ((k : ℝ) + 2)) := by
                have : (0 : ℝ) ≤ 1 - 1 / ((k : ℝ) + 2) :=
                  sub_nonneg.mpr (div_le_one_of_le₀
                    (by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith) (by positivity))
                nlinarith [hs.1, hhn_pos n]
              change (τ : ℝ) ≤ (Real.toNNReal _ : ℝ)
              rw [Real.coe_toNNReal _ hpos_r]
              rw [div_eq_mul_one_div] at h1; linarith
            · exact Or.inl hz
          · rintro ⟨hle, hnz | ⟨k, hnk⟩⟩
            · refine lt_of_le_of_ne hle fun heq' => hnz ?_
              obtain ⟨τ, _, hτ0, hτeq, _⟩ :=
                hitZeroTime_eq_coe_of_lt_top hX _ ω (heq' ▸ ENNReal.coe_lt_top)
              have : τ = Real.toNNReal (s + hn n) := ENNReal.coe_inj.mp (hτeq.trans heq')
              exact this ▸ hτ0
            · push Not at hnk; rcases hnk with ⟨u, hu, hule⟩
              have hu0 : X ω u = 0 := le_antisymm hule (hX.2.1 ω u)
              have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
              have h2 : 1 - 1 / ((k : ℝ) + 2) ≥ 0 :=
                sub_nonneg.mpr (div_le_one_of_le₀
                  (by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith) (by positivity))
              have hlt_u : u < Real.toNNReal (s + hn n) := by
                change (u : ℝ) < (Real.toNNReal (s + hn n) : ℝ)
                have hu2 : (u : ℝ) ≤ (Real.toNNReal (s + hn n * (1 - 1 / ((k : ℝ) + 2))) : ℝ) := hu.2
                rw [Real.coe_toNNReal _ (by nlinarith [hs.1, hhn_pos n])] at hu2
                rw [Real.coe_toNNReal _ (by linarith [hs.1])]
                nlinarith [hhn_pos n]
              exact lt_of_le_of_lt (sInf_le ⟨u, hu.1, hu0, rfl⟩) (ENNReal.coe_lt_coe.mpr hlt_u)
        rw [heq]
        refine hE2m.inter (((isClosed_singleton.measurableSet.preimage (hX.2.2 _)).compl).union
          (MeasurableSet.iUnion fun k => (pastSigma_le hX _ _ (measurableSet_pos_Icc_past hX
            (Real.toNNReal_mono (by
              have : (0 : ℝ) ≤ 1 - 1 / ((k : ℝ) + 2) :=
                sub_nonneg.mpr (div_le_one_of_le₀
                  (by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith) (by positivity))
              nlinarith [hhn_pos n])) le_rfl)).compl))
      exact hlt_m.inter (measurableSet_Ioi.preimage (hX.2.2 _))
    have hpw : ∀ ω,
        |uEps δ lam (t₀ : ℝ) ε (s + hn n) ((X ω (Real.toNNReal (s + hn n))) ^ 2) -
          uEps δ lam (t₀ : ℝ) ε
            (s + (stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ))
            ((X ω (Real.toNNReal s + stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω)) ^ 2)| ≤
        E1.indicator (fun _ => (1 : ℝ)) ω +
          (δ * lam * hn n) * E2.indicator (fun _ => (1 : ℝ)) ω := by
      intro ω
      by_cases hlt : ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) <
          hitZeroTime X (Real.toNNReal s) ω
      · have hd : stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω =
            Real.toNNReal (hn n) := stopDur_eq_h_of_lt _ _ _ ω (hsh_add ▸ hlt)
        rw [hd, Real.coe_toNNReal _ hh0, ← hsh_add, sub_self, abs_zero]
        exact add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) ω)
          (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) ω))
      · have hle : hitZeroTime X (Real.toNNReal s) ω ≤
            ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) := le_of_not_gt hlt
        obtain ⟨hz0, hzeq⟩ := stopDur_zero_val hX (Real.toNNReal s) (Real.toNNReal (hn n)) ω
          (hsh_add ▸ hle)
        rw [hz0, zero_pow two_ne_zero]
        set d := (stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ)
        have hd_le : d ≤ hn n := by
          have := stopDur_le X (Real.toNNReal s) (Real.toNNReal (hn n)) ω
          change d ≤ (Real.toNNReal (hn n) : ℝ) at this; rwa [Real.coe_toNNReal _ hh0] at this
        have htri : |uEps δ lam (t₀ : ℝ) ε (s + hn n) ((X ω (Real.toNNReal (s + hn n))) ^ 2) -
            uEps δ lam (t₀ : ℝ) ε (s + d) 0| ≤
            |uEps δ lam (t₀ : ℝ) ε (s + hn n) ((X ω (Real.toNNReal (s + hn n))) ^ 2) -
              uEps δ lam (t₀ : ℝ) ε (s + hn n) 0| +
            |uEps δ lam (t₀ : ℝ) ε (s + hn n) 0 - uEps δ lam (t₀ : ℝ) ε (s + d) 0| := by
          simpa using abs_add_le
            (uEps δ lam (t₀ : ℝ) ε (s + hn n) ((X ω (Real.toNNReal (s + hn n))) ^ 2) -
              uEps δ lam (t₀ : ℝ) ε (s + hn n) 0)
            (uEps δ lam (t₀ : ℝ) ε (s + hn n) 0 - uEps δ lam (t₀ : ℝ) ε (s + d) 0)
        have hp2 : |uEps δ lam (t₀ : ℝ) ε (s + hn n) 0 - uEps δ lam (t₀ : ℝ) ε (s + d) 0| ≤
            (δ * lam * hn n) * E2.indicator (fun _ => (1 : ℝ)) ω := by
          rw [indicator_of_mem (show ω ∈ E2 from hle), mul_one]
          exact (uEps_at_zero_lip hδ0 hlam (by linarith) (by linarith [hs.2])).trans
            (mul_le_mul_of_nonneg_left (by
              have hnn := NNReal.coe_nonneg (stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω)
              linarith) (by positivity))
        have hp1 : |uEps δ lam (t₀ : ℝ) ε (s + hn n) ((X ω (Real.toNNReal (s + hn n))) ^ 2) -
            uEps δ lam (t₀ : ℝ) ε (s + hn n) 0| ≤ E1.indicator (fun _ => (1 : ℝ)) ω := by
          by_cases hxε : ε < X ω (Real.toNNReal (s + hn n))
          · have hne : hitZeroTime X (Real.toNNReal s) ω ≠
                ((Real.toNNReal (s + hn n) : ℝ≥0) : ℝ≥0∞) := by
              intro heq'
              have : Real.toNNReal s + stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω =
                  Real.toNNReal (s + hn n) := ENNReal.coe_inj.mp (hzeq.trans heq')
              rw [this] at hz0; linarith
            rw [indicator_of_mem (show ω ∈ E1 from ⟨lt_of_le_of_ne hle hne, hxε⟩)]
            have hsh_le : s + hn n ≤ (t₀ : ℝ) := by linarith [hs.2]
            have b1 := uEps_bounds (ε := ε) hδ0 hlam hsh_le
              (sq_nonneg (X ω (Real.toNNReal (s + hn n))))
            have b0 := uEps_bounds (ε := ε) hδ0 hlam hsh_le le_rfl
            rw [abs_le]; exact ⟨by linarith, by linarith⟩
          · push Not at hxε
            rw [uEps_eq_zero_on hε0 (pow_le_pow_left₀ (hX.2.1 ω _) hxε 2), sub_self, abs_zero]
            exact indicator_nonneg (fun _ _ => zero_le_one) ω
        exact htri.trans (add_le_add hp1 hp2)
    simp only [remTerm]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hhn_pos n))]
    have hdom_i : Integrable (fun ω => E1.indicator (fun _ => (1 : ℝ)) ω +
        (δ * lam * hn n) * E2.indicator (fun _ => (1 : ℝ)) ω) P :=
      ((integrable_const 1).indicator hE1m).add
        (((integrable_const 1).indicator hE2m).const_mul _)
    have hdiff_i : Integrable (fun ω =>
        |uEps δ lam (t₀ : ℝ) ε (s + hn n) ((X ω (Real.toNNReal (s + hn n))) ^ 2) -
          uEps δ lam (t₀ : ℝ) ε
            (s + (stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ))
            ((X ω (Real.toNNReal s + stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω)) ^ 2)|) P := by
      have hstop_m : Measurable (fun ω =>
          (stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ)) :=
        measurable_of_tendsto_metrizable
          (fun m => (measurable_from_nat (f := fun j => (dyadGrid _ m j : ℝ))).comp
            ((measurable_dyadHitIdx_pi _ m).comp (measurable_stoppedFrom hX _)))
          (tendsto_pi_nhds.mpr (dyadGrid_dyadHitIdx_tendsto hX _ _))
      let cl : ℝ → ℝ := fun r => min (hn n) (max 0 r)
      have hsh_le : s + hn n ≤ (t₀ : ℝ) := by linarith [hs.2]
      have huc2 : Continuous (fun p : ℝ × ℝ => uEps δ lam (t₀ : ℝ) ε (s + cl p.1) p.2) :=
        hu_c.comp_continuous ((continuous_const.add
          (continuous_const.min (continuous_const.max continuous_fst))).prodMk continuous_snd)
          fun p => ⟨show s + cl p.1 ≤ (t₀ : ℝ) by
            have : cl p.1 ≤ hn n := min_le_left _ _; linarith [hsh_le], trivial⟩
      have hm1 : Measurable (fun ω =>
          uEps δ lam (t₀ : ℝ) ε (s + hn n) ((X ω (Real.toNNReal (s + hn n))) ^ 2)) :=
        (hu_c.comp_continuous (continuous_const.prodMk continuous_id)
          fun _ => ⟨hsh_le, trivial⟩).measurable.comp ((hX.2.2 _).pow_const 2)
      have hm2 := huc2.measurable.comp (hstop_m.prodMk
        (((measurable_joint_process hX).comp
          ((hstop_m.const_add s).prodMk measurable_id)).pow_const 2))
      refine hdom_i.mono' ((hm1.sub hm2).abs.aestronglyMeasurable.congr (ae_of_all _ fun ω => ?_))
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_abs]; exact hpw ω)
      have hdle : (stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ) ≤ hn n := by
        have := stopDur_le X (Real.toNNReal s) (Real.toNNReal (hn n)) ω
        change _ ≤ (Real.toNNReal (hn n) : ℝ) at this; rwa [Real.coe_toNNReal _ hh0] at this
      simp [cl, min_eq_right hdle,
        Real.toNNReal_add hs.1 (NNReal.coe_nonneg _), Real.toNNReal_coe]
    calc (hn n)⁻¹ * |∫ ω, _ ∂P|
        ≤ (hn n)⁻¹ * ∫ ω, E1.indicator (fun _ => (1 : ℝ)) ω +
            (δ * lam * hn n) * E2.indicator (fun _ => (1 : ℝ)) ω ∂P :=
          mul_le_mul_of_nonneg_left
            (((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
              (integral_mono hdiff_i hdom_i hpw))
            (inv_nonneg.mpr hh0)
      _ = (hn n)⁻¹ * (P E1).toReal + δ * lam * (P E2).toReal := by
          rw [integral_add ((integrable_const 1).indicator hE1m)
                (((integrable_const 1).indicator hE2m).const_mul _),
              integral_const_mul, integral_indicator hE1m, integral_indicator hE2m,
              setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
              mul_one, mul_one, Measure.real, Measure.real]
          have hne : hn n ≠ 0 := (hhn_pos n).ne'; field_simp
  -- Prove ∫ s in 0..(t₀ - hn n), dynTerm (hn n) s → ∫ s in Icc 0 t₀, ψ s
  -- and ∫ s in 0..(t₀ - hn n), |remTerm (hn n) s| → 0!
  have hae0 := ae_prob_zero_eq_zero hX hnull t₀
  have hdm : ∀ n, AEStronglyMeasurable
      ((Icc 0 ((t₀ : ℝ) - hn n)).indicator (dynTerm (hn n)))
      (volume.restrict (Icc 0 (t₀ : ℝ))) := fun n => by
    -- dynTerm (hn n) = (hn n)⁻¹ * (g(s + hn n) - g(s)) - remTerm, or directly measurable via joint
    let cl : ℝ → ℝ := fun u => min (t₀ : ℝ) (max 0 u)
    have hgc : Continuous (fun p : ℝ × ℝ => genUEps δ lam (t₀ : ℝ) ε (cl p.1) p.2) :=
      cont_genUEps_comp hgen_c (continuous_const.min (continuous_const.max continuous_fst))
        continuous_snd fun p => min_le_left (t₀ : ℝ) (max 0 p.1)
    -- Express inner integral on (0, hn n] using indicator {∀ u ∈ [s, s + r], X ω u > 0}
    have hpos_jm : MeasurableSet {q : (ℝ × ℝ) × Ω |
        ratPosIcc (Real.toNNReal q.1.1) (Real.toNNReal (q.1.1 + q.1.2)) (X q.2)} := by
      have hjx := measurable_joint_process hX
      unfold ratPosIcc; rw [Set.ofPred_exists]
      refine MeasurableSet.iUnion fun m => ?_
      have h1 : MeasurableSet {q : (ℝ × ℝ) × Ω |
          (1 : ℝ) / (m + 1) ≤ X q.2 (Real.toNNReal q.1.1)} :=
        measurableSet_Ici.preimage (hjx.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      have h2 : MeasurableSet {q : (ℝ × ℝ) × Ω |
          (1 : ℝ) / (m + 1) ≤ X q.2 (Real.toNNReal (q.1.1 + q.1.2))} :=
        measurableSet_Ici.preimage (hjx.comp
          (((measurable_fst.comp measurable_fst).add
            (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
      convert (h1.inter h2).inter (MeasurableSet.iInter fun r : ℚ => ?_) using 1
      · ext q; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]; tauto
      have ha : MeasurableSet {q : (ℝ × ℝ) × Ω | (Real.toNNReal q.1.1 : ℝ) ≤ (r : ℝ)} := by
        simp only [Real.coe_toNNReal']
        exact measurableSet_Iic.preimage ((measurable_fst.comp measurable_fst).max measurable_const)
      have hb : MeasurableSet {q : (ℝ × ℝ) × Ω |
          (r : ℝ) ≤ (Real.toNNReal (q.1.1 + q.1.2) : ℝ)} := by
        simp only [Real.coe_toNNReal']
        exact measurableSet_Ici.preimage
          (((measurable_fst.comp measurable_fst).add
            (measurable_snd.comp measurable_fst)).max measurable_const)
      have hc : MeasurableSet {q : (ℝ × ℝ) × Ω |
          (1 : ℝ) / (m + 1) ≤ X q.2 (Real.toNNReal (r : ℝ))} :=
        measurableSet_Ici.preimage ((hX.2.2 _).comp measurable_snd)
      have heqr : {q : (ℝ × ℝ) × Ω |
          (Real.toNNReal q.1.1 : ℝ) ≤ (r : ℝ) →
          (r : ℝ) ≤ (Real.toNNReal (q.1.1 + q.1.2) : ℝ) →
          (1 : ℝ) / (m + 1) ≤ X q.2 (Real.toNNReal (r : ℝ))} =
          ({q : (ℝ × ℝ) × Ω | (Real.toNNReal q.1.1 : ℝ) ≤ (r : ℝ)} ∩
            {q : (ℝ × ℝ) × Ω | (r : ℝ) ≤ (Real.toNNReal (q.1.1 + q.1.2) : ℝ)})ᶜ ∪
            {q : (ℝ × ℝ) × Ω | (1 : ℝ) / (m + 1) ≤ X q.2 (Real.toNNReal (r : ℝ))} := by
        ext q; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff]; tauto
      change MeasurableSet {q : (ℝ × ℝ) × Ω |
        (Real.toNNReal q.1.1 : ℝ) ≤ (r : ℝ) →
        (r : ℝ) ≤ (Real.toNNReal (q.1.1 + q.1.2) : ℝ) →
        (1 : ℝ) / (m + 1) ≤ X q.2 (Real.toNNReal (r : ℝ))}
      rw [heqr]; exact (ha.inter hb).compl.union hc
    classical
    let ker : ℝ → ℝ × Ω → ℝ := fun r p =>
      if ratPosIcc (Real.toNNReal p.1) (Real.toNNReal (p.1 + r)) (X p.2) then
        genUEps δ lam (t₀ : ℝ) ε (cl (p.1 + r)) ((X p.2 (Real.toNNReal (p.1 + r))) ^ 2)
      else 0
    have hcond_m : MeasurableSet {q : ℝ × (ℝ × Ω) |
        ratPosIcc (Real.toNNReal q.2.1) (Real.toNNReal (q.2.1 + q.1)) (X q.2.2)} :=
      hpos_jm.preimage (((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))
    have hval_m : Measurable (fun q : ℝ × (ℝ × Ω) =>
        genUEps δ lam (t₀ : ℝ) ε (cl (q.2.1 + q.1))
          ((X q.2.2 (Real.toNNReal (q.2.1 + q.1))) ^ 2)) :=
      meas_comp_prod (F := fun p : ℝ × ℝ => genUEps δ lam (t₀ : ℝ) ε (cl p.1) p.2) hgc
        ((measurable_fst.comp measurable_snd).add measurable_fst)
        (((measurable_joint_process hX).comp
          (((measurable_fst.comp measurable_snd).add measurable_fst).prodMk
            (measurable_snd.comp measurable_snd))).pow_const 2)
    have hker_m : Measurable (fun q : ℝ × (ℝ × Ω) => ker q.1 q.2) :=
      Measurable.ite hcond_m hval_m measurable_const
    have hsm : StronglyMeasurable (fun s : ℝ =>
        (hn n)⁻¹ * ∫ ω, (∫ r in Ioc 0 (hn n), ker r (s, ω)) ∂P) :=
      (hker_m.stronglyMeasurable.integral_prod_left'.integral_prod_right').const_mul (hn n)⁻¹
    have hIcc_m : MeasurableSet (Icc (0 : ℝ) ((t₀ : ℝ) - hn n)) := measurableSet_Icc
    refine (hsm.indicator hIcc_m).aestronglyMeasurable.congr (ae_of_all _ fun s => ?_)
    by_cases hs : s ∈ Icc (0 : ℝ) ((t₀ : ℝ) - hn n)
    · simp only [indicator_of_mem hs, dynTerm]
      congr 1; refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _),
          ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      set d := (stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ)
      have hd_le : d ≤ hn n := by
        have := stopDur_le X (Real.toNNReal s) (Real.toNNReal (hn n)) ω
        change d ≤ (Real.toNNReal (hn n) : ℝ) at this
        rwa [Real.coe_toNNReal _ (hhn_pos n).le] at this
      have hiff : ∀ r ∈ Ioo 0 (hn n),
          ratPosIcc (Real.toNNReal s) (Real.toNNReal (s + r)) (X ω) ↔ r < d := by
        intro r hr
        rw [← pos_on_Icc_iff_ratPosIcc (hX.1 ω) (Real.toNNReal_mono (by linarith [hr.1])),
            Real.toNNReal_add hs.1 hr.1.le, ← lt_hitZeroTime_iff hX]
        have hc := coe_add_stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω
        constructor
        · intro hlt
          have h1 : ((Real.toNNReal s + Real.toNNReal r : ℝ≥0) : ℝ≥0∞) <
              ((Real.toNNReal s + stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ≥0) : ℝ≥0∞) := by
            rw [hc]; refine lt_min (ENNReal.coe_lt_coe.mpr (add_lt_add_of_le_of_lt le_rfl ?_)) hlt
            change (Real.toNNReal r : ℝ) < (Real.toNNReal (hn n) : ℝ)
            rw [Real.coe_toNNReal r hr.1.le, Real.coe_toNNReal _ (hhn_pos n).le]; exact hr.2
          have h2 : Real.toNNReal r < stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω :=
            lt_of_add_lt_add_left (ENNReal.coe_lt_coe.mp h1)
          change (Real.toNNReal r : ℝ) < d at h2; rwa [Real.coe_toNNReal r hr.1.le] at h2
        · intro hlt
          have h2 : Real.toNNReal r < stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω := by
            change (Real.toNNReal r : ℝ) < d; rwa [Real.coe_toNNReal r hr.1.le]
          exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (add_lt_add_of_le_of_lt le_rfl h2))
            (hc.trans_le (min_le_right _ _))
      have hind : ∫ r in Ioo 0 (hn n), ker r (s, ω) =
          ∫ r in Ioo 0 (hn n), (Iio d).indicator
            (fun r => genUEps δ lam (t₀ : ℝ) ε (s + r)
              ((X ω (Real.toNNReal s + Real.toNNReal r)) ^ 2)) r := by
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        simp only [ker, hiff r hr]
        by_cases hrd : r < d
        · have hsr0 : 0 ≤ s + r := by have h1 : 0 ≤ s := hs.1; have : 0 < r := hr.1; linarith
          have hsr1 : s + r ≤ (t₀ : ℝ) := by
            have h2 : s ≤ (t₀ : ℝ) - hn n := hs.2; have : r < hn n := hr.2; linarith
          have hcl_sr : cl (s + r) = s + r :=
            (min_eq_right ((max_eq_right hsr0).symm ▸ hsr1)).trans (max_eq_right hsr0)
          rw [if_pos hrd, indicator_of_mem (show r ∈ Iio d from hrd), hcl_sr,
              Real.toNNReal_add hs.1 hr.1.le]
        · rw [if_neg hrd, indicator_of_notMem (show r ∉ Iio d from hrd)]
      rw [hind, setIntegral_indicator measurableSet_Iio,
          show Ioo 0 (hn n) ∩ Iio d = Ioo 0 d from
            Ioo_inter_Iio.trans (by rw [min_eq_right hd_le])]
    · rw [indicator_of_notMem hs, indicator_of_notMem hs]
  have hdyn_bd : ∀ n s, s ∈ Icc (0 : ℝ) ((t₀ : ℝ) - hn n) →
      ‖dynTerm (hn n) s‖ ≤ genBoundConst δ lam := fun n s hs => by
    simp only [dynTerm, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (hhn_pos n))]
    rw [inv_mul_le_iff₀ (hhn_pos n), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ ω, ‖∫ r in (0 : ℝ)..(stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ),
          genUEps δ lam (t₀ : ℝ) ε (s + r)
            ((X ω (Real.toNNReal s + Real.toNNReal r)) ^ 2)‖ ∂P
        ≤ ∫ _, hn n * genBoundConst δ lam ∂P := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_const _) (ae_of_all _ fun ω => ?_)
          have hdle : (stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ) ≤ hn n := by
            have := stopDur_le X (Real.toNNReal s) (Real.toNNReal (hn n)) ω
            change _ ≤ (Real.toNNReal (hn n) : ℝ) at this
            rwa [Real.coe_toNNReal _ (hhn_pos n).le] at this
          dsimp only
          refine (intervalIntegral.norm_integral_le_of_norm_le_const
            (C := genBoundConst δ lam) fun r hr => ?_).trans ?_
          · rw [uIoc_of_le (NNReal.coe_nonneg _)] at hr; rw [Real.norm_eq_abs]
            have hsr : s + r ≤ (t₀ : ℝ) := by
              have h2 : s ≤ (t₀ : ℝ) - hn n := hs.2; linarith [hr.2, hdle]
            exact genUEps_uniform_bound hδ0 hδ2 hlam hε0 hε1 hsr (sq_nonneg _)
          · rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
            have hgb0 : 0 ≤ genBoundConst δ lam := by unfold genBoundConst; positivity
            exact (mul_le_mul_of_nonneg_left hdle hgb0).trans_eq
              (mul_comm (genBoundConst δ lam) (hn n))
      _ = hn n * genBoundConst δ lam := by simp
  have hdyn_int : ∀ n, IntegrableOn (dynTerm (hn n)) (Icc 0 ((t₀ : ℝ) - hn n)) volume :=
    fun n => Integrable.of_bound
      (((hdm n).mono_set (Icc_subset_Icc_right (by linarith [hhn_pos n]))).congr
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; simp [hs]))
      (genBoundConst δ lam)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact hdyn_bd n s hs)
  have hdyn_lim : Tendsto (fun n =>
      ∫ s in Icc (0 : ℝ) (t₀ : ℝ),
        (Icc 0 ((t₀ : ℝ) - hn n)).indicator (dynTerm (hn n)) s) atTop
      (𝓝 (∫ s in Icc (0 : ℝ) (t₀ : ℝ), ψ s)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => genBoundConst δ lam) hdm
      (integrableOn_const measure_Icc_lt_top.ne)
      (fun n => ae_of_all _ fun s => by
        by_cases hs : s ∈ Icc (0 : ℝ) ((t₀ : ℝ) - hn n)
        · simpa only [indicator_of_mem hs] using hdyn_bd n s hs
        · simp only [indicator_of_notMem hs, norm_zero]; unfold genBoundConst; positivity)
      ?_
    filter_upwards [hae0, ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (t₀ : ℝ)))] with s hs0 hs hst0
    have hslt : s < (t₀ : ℝ) := lt_of_le_of_ne hs.2 hst0
    have hev_mem : ∀ᶠ n in atTop, s ∈ Icc (0 : ℝ) ((t₀ : ℝ) - hn n) := by
      filter_upwards [hhn_t.eventually (gt_mem_nhds (sub_pos.mpr hslt))] with n hn'
      exact ⟨hs.1, by linarith⟩
    -- Convert to DCT over ω (using P {X_s = 0} = 0 so X_s > 0 a.s.!)
    have hae_pos : ∀ᵐ ω ∂P, 0 < X ω (Real.toNNReal s) := by
      filter_upwards [compl_mem_ae_iff.mpr hs0] with ω hω
      exact lt_of_le_of_ne (hX.2.1 ω _) (Ne.symm hω)
    have hω_lim : Tendsto (fun n => if s ∈ Icc (0 : ℝ) ((t₀ : ℝ) - hn n) then dynTerm (hn n) s else 0)
        atTop (𝓝 (ψ s)) := by
      have hconv : Tendsto (fun n => ∫ ω, (hn n)⁻¹ *
          (∫ r in (0 : ℝ)..(stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ),
            genUEps δ lam (t₀ : ℝ) ε (s + r)
              ((X ω (Real.toNNReal s + Real.toNNReal r)) ^ 2)) ∂P) atTop (𝓝 (ψ s)) :=
        tendsto_integral_filter_of_dominated_convergence
        (fun _ : Ω => genBoundConst δ lam)
        (by filter_upwards [hev_mem] with n hsn
            -- Measurability of ω ↦ (hn n)⁻¹ * ∫_0^{stopDur} genUEps
            let cl : ℝ → ℝ := fun r => min (hn n) (max 0 r)
            have hgc : Continuous (fun p : ℝ × ℝ => genUEps δ lam (t₀ : ℝ) ε (s + cl p.1) p.2) :=
              cont_genUEps_comp hgen_c
                (continuous_const.add (continuous_const.min (continuous_const.max continuous_fst)))
                continuous_snd fun p => by
                  have : cl p.1 ≤ hn n := min_le_left (hn n) (max 0 p.1); linarith [hsn.2]
            have hstop_m : Measurable (fun ω =>
                (stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ)) :=
              measurable_of_tendsto_metrizable
                (fun m => (measurable_from_nat (f := fun j => (dyadGrid _ m j : ℝ))).comp
                  ((measurable_dyadHitIdx_pi _ m).comp (measurable_stoppedFrom hX _)))
                (tendsto_pi_nhds.mpr (dyadGrid_dyadHitIdx_tendsto hX _ _))
            have hsm : StronglyMeasurable (fun ω => (hn n)⁻¹ * ∫ r in Ioc 0 (hn n),
                if r ≤ (stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ) then
                  genUEps δ lam (t₀ : ℝ) ε (s + cl r)
                    ((X ω (Real.toNNReal (s + r))) ^ 2)
                else 0) :=
              ((Measurable.ite (measurableSet_le measurable_fst (hstop_m.comp measurable_snd))
                (meas_comp_prod
                  (F := fun p : ℝ × ℝ => genUEps δ lam (t₀ : ℝ) ε (s + cl p.1) p.2)
                  hgc measurable_fst
                  (((measurable_joint_process hX).comp
                    ((measurable_fst.const_add s).prodMk measurable_snd)).pow_const 2))
                measurable_const).stronglyMeasurable.integral_prod_left').const_mul _
            refine hsm.aestronglyMeasurable.congr (ae_of_all _ fun ω => ?_)
            dsimp only; congr 1
            rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _)]
            have hdle : (stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ) ≤ hn n := by
              have := stopDur_le X (Real.toNNReal s) (Real.toNNReal (hn n)) ω
              change _ ≤ (Real.toNNReal (hn n) : ℝ) at this
              rwa [Real.coe_toNNReal _ (hhn_pos n).le] at this
            have : ∫ r in Ioc 0 (hn n),
                (Iic (stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ)).indicator
                  (fun r => genUEps δ lam (t₀ : ℝ) ε (s + cl r)
                    ((X ω (Real.toNNReal s + Real.toNNReal r)) ^ 2)) r =
                ∫ r in Ioc 0 (stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ),
                  genUEps δ lam (t₀ : ℝ) ε (s + r)
                    ((X ω (Real.toNNReal s + Real.toNNReal r)) ^ 2) := by
              rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hdle]
              exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by
                simp [cl, max_eq_right hr.1.le, min_eq_right (hr.2.trans hdle)]
            rw [← this]; refine setIntegral_congr_fun measurableSet_Ioc fun r hr0 => ?_
            rw [Real.toNNReal_add hsn.1 hr0.1.le]
            by_cases hr : r ≤ (stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ) <;>
              simp [hr])
        (by filter_upwards [hev_mem] with n hsn
            refine ae_of_all _ fun ω => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (hhn_pos n)),
                inv_mul_le_iff₀ (hhn_pos n)]
            have hdle : (stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ) ≤ hn n := by
              have := stopDur_le X (Real.toNNReal s) (Real.toNNReal (hn n)) ω
              change _ ≤ (Real.toNNReal (hn n) : ℝ) at this
              rwa [Real.coe_toNNReal _ (hhn_pos n).le] at this
            rw [← Real.norm_eq_abs]
            refine (intervalIntegral.norm_integral_le_of_norm_le_const
              (C := genBoundConst δ lam) fun r hr => ?_).trans ?_
            · rw [uIoc_of_le (NNReal.coe_nonneg _)] at hr; rw [Real.norm_eq_abs]
              have hsr : s + r ≤ (t₀ : ℝ) := by
                have h2 : s ≤ (t₀ : ℝ) - hn n := hsn.2; linarith [hr.2, hdle]
              exact genUEps_uniform_bound hδ0 hδ2 hlam hε0 hε1 hsr (sq_nonneg _)
            · rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
              have hgb0 : 0 ≤ genBoundConst δ lam := by unfold genBoundConst; positivity
              exact (mul_le_mul_of_nonneg_left hdle hgb0).trans_eq
                (mul_comm (genBoundConst δ lam) (hn n)))
        (integrable_const _)
        (by filter_upwards [hae_pos] with ω hpos
            -- Since X ω s > 0, X ω > 0 on [s, s + δ_ω], so stopDur = hn n for large n!
            rcases Metric.continuousAt_iff.mp (hX.1 ω).continuousAt (X ω (Real.toNNReal s) / 2)
              (half_pos hpos) with ⟨δ₁, hδ₁, hb₁⟩
            have hcont_r : ContinuousOn (fun r : ℝ =>
                genUEps δ lam (t₀ : ℝ) ε (s + r)
                  ((X ω (Real.toNNReal s + Real.toNNReal r)) ^ 2)) (Icc 0 ((t₀ : ℝ) - s)) :=
              (cont_genUEps_comp hgen_c
                (show Continuous (fun r : ℝ => s + min ((t₀ : ℝ) - s) r) from
                  continuous_const.add (continuous_const.min continuous_id))
                (((hX.1 ω).comp (continuous_const.add continuous_real_toNNReal)).pow 2)
                fun r => by
                  have : min ((t₀ : ℝ) - s) r ≤ (t₀ : ℝ) - s := min_le_left _ _
                  linarith).continuousOn.congr fun r hr =>
                congrArg (fun x => genUEps δ lam (t₀ : ℝ) ε (s + x) _) (min_eq_right hr.2).symm
            refine Metric.tendsto_nhds.mpr fun ρ hρ => ?_
            rcases Metric.continuousWithinAt_iff.mp (hcont_r.continuousWithinAt
              (left_mem_Icc.mpr (sub_pos.mpr hslt).le)) (ρ / 2) (half_pos hρ) with ⟨δ₂, hδ₂, hb₂⟩
            filter_upwards [hev_mem, hhn_t.eventually (gt_mem_nhds hδ₁),
              hhn_t.eventually (gt_mem_nhds hδ₂)] with n hsn hd1 hd2
            have hlt_hit : ((Real.toNNReal s + Real.toNNReal (hn n) : ℝ≥0) : ℝ≥0∞) <
                hitZeroTime X (Real.toNNReal s) ω := by
              rw [lt_hitZeroTime_iff hX]; intro u hu
              have hd : dist u (Real.toNNReal s) < δ₁ := by
                change |(u : ℝ) - (Real.toNNReal s : ℝ)| < δ₁
                have h1 : (Real.toNNReal s : ℝ) ≤ (u : ℝ) := hu.1
                have h2 : (u : ℝ) ≤ (Real.toNNReal s : ℝ) + (Real.toNNReal (hn n) : ℝ) := hu.2
                rw [Real.coe_toNNReal _ (hhn_pos n).le] at h2
                rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
              have := hb₁ hd; rw [Real.dist_eq, abs_lt] at this; linarith
            rw [stopDur_eq_h_of_lt _ _ _ ω hlt_hit, Real.coe_toNNReal _ (hhn_pos n).le]
            set f0 := genUEps δ lam (t₀ : ℝ) ε s ((X ω (Real.toNNReal s)) ^ 2)
            have havg : (hn n)⁻¹ * (∫ r in (0 : ℝ)..(hn n),
                genUEps δ lam (t₀ : ℝ) ε (s + r)
                  ((X ω (Real.toNNReal s + Real.toNNReal r)) ^ 2)) - f0 =
                (hn n)⁻¹ * ∫ r in (0 : ℝ)..(hn n),
                  (genUEps δ lam (t₀ : ℝ) ε (s + r)
                    ((X ω (Real.toNNReal s + Real.toNNReal r)) ^ 2) - f0) := by
              rw [intervalIntegral.integral_sub
                ((hcont_r.mono (Icc_subset_Icc_right (by linarith [hsn.2]))).intervalIntegrable_of_Icc
                  (hhn_pos n).le) intervalIntegrable_const,
                intervalIntegral.integral_const, sub_zero, smul_eq_mul]
              have hne : hn n ≠ 0 := (hhn_pos n).ne'; field_simp
            have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := hn n)
              (f := fun r => genUEps δ lam (t₀ : ℝ) ε (s + r)
                ((X ω (Real.toNNReal s + Real.toNNReal r)) ^ 2) - f0) (C := ρ / 2) fun r hr => by
                rw [uIoc_of_le (hhn_pos n).le] at hr
                have := hb₂ ⟨hr.1.le, by linarith [hr.2, hsn.2]⟩ (by
                  rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2.trans_lt hd2)
                simpa [f0, Real.dist_eq] using this.le
            simp only [Real.norm_eq_abs, sub_zero, abs_of_pos (hhn_pos n)] at hbd
            rw [Real.dist_eq, havg, abs_mul, abs_of_pos (inv_pos.mpr (hhn_pos n))]
            refine lt_of_le_of_lt ((inv_mul_le_iff₀ (hhn_pos n)).mpr ?_) (half_lt_self hρ)
            linarith [hbd])
      have hconv' : Tendsto (fun n => (hn n)⁻¹ * ∫ ω,
          (∫ r in (0 : ℝ)..(stopDur X (Real.toNNReal s) (Real.toNNReal (hn n)) ω : ℝ),
            genUEps δ lam (t₀ : ℝ) ε (s + r)
              ((X ω (Real.toNNReal s + Real.toNNReal r)) ^ 2)) ∂P) atTop (𝓝 (ψ s)) := by
        convert hconv using 1; ext n; rw [integral_const_mul]
      exact hconv'.congr' (by filter_upwards [hev_mem] with n hsn; simp [hsn, dynTerm])
    refine hω_lim.congr fun n => ?_
    by_cases hsn : s ∈ Icc (0 : ℝ) ((t₀ : ℝ) - hn n) <;> simp [hsn]
  -- Show ∫ s in 0..(t₀ - hn n), remTerm (hn n) s → 0 via Tonelli + upcross_volume_bound + hBup_int!
  have hrem_int_all : ∀ n, IntegrableOn (remTerm (hn n)) (Icc 0 ((t₀ : ℝ) - hn n)) volume := by
    intro n
    have h1 : IntegrableOn (fun s => (hn n)⁻¹ * (g (s + hn n) - g s))
        (Icc 0 ((t₀ : ℝ) - hn n)) volume :=
      (((hg_cont.comp (continuous_id.add continuous_const).continuousOn fun s hs =>
        (⟨by have h1 : 0 ≤ s := hs.1; linarith [hhn_pos n],
          by have h2 : s ≤ (t₀ : ℝ) - hn n := hs.2; linarith⟩ :
          s + hn n ∈ Icc (0 : ℝ) (t₀ : ℝ))).sub
        (hg_cont.mono (Icc_subset_Icc_right (by linarith [hhn_pos n])))).const_mul
        (hn n)⁻¹).integrableOn_Icc
    exact (h1.sub (hdyn_int n)).congr_fun
      (fun s hs => by simp only [Pi.sub_apply]; linarith [hpt_split n s hs])
      measurableSet_Icc
  have hrem_lim : Tendsto (fun n =>
      ∫ s in (0 : ℝ)..((t₀ : ℝ) - hn n), remTerm (hn n) s) atTop (𝓝 0) :=
    rem_integral_tendsto_zero hX hδ0 hlam hε0 hnull hBup_int hBup_ge hhn_pos hhn_lt hhn_t
      hrem_pt_bd hrem_int_all
  -- Combine: LHS(n) = dyn(n) + rem(n), LHS(n) → g(t₀) - g(0), dyn(n) + rem(n) → ∫ ψ + 0!
  have hRHS_lim : Tendsto (fun n =>
      (hn n)⁻¹ * ∫ s in (0 : ℝ)..((t₀ : ℝ) - hn n), (g (s + hn n) - g s)) atTop
      (𝓝 (∫ s in Icc (0 : ℝ) (t₀ : ℝ), ψ s)) := by
    simpa using (hdyn_lim.add hrem_lim).congr fun n => by
      have hlen : 0 ≤ (t₀ : ℝ) - hn n := (sub_pos.mpr (hhn_lt n)).le
      rw [setIntegral_indicator measurableSet_Icc,
          inter_eq_self_of_subset_right (Icc_subset_Icc_right (by linarith [hhn_pos n])),
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlen,
          ← intervalIntegral.integral_const_mul]
      have h1 : IntervalIntegrable (fun s => (hn n)⁻¹ * (g (s + hn n) - g s))
          volume 0 ((t₀ : ℝ) - hn n) :=
        (((hg_cont.comp (continuous_id.add continuous_const).continuousOn fun s hs =>
          (⟨by have h1 : 0 ≤ s := hs.1; linarith [hhn_pos n],
            by have h2 : s ≤ (t₀ : ℝ) - hn n := hs.2; linarith⟩ :
            s + hn n ∈ Icc (0 : ℝ) (t₀ : ℝ))).sub
          (hg_cont.mono (Icc_subset_Icc_right (by linarith [hhn_pos n])))).const_mul
          (hn n)⁻¹).intervalIntegrable_of_Icc hlen
      have h2 : IntervalIntegrable (dynTerm (hn n)) volume 0 ((t₀ : ℝ) - hn n) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hlen).mpr (hdyn_int n)
      have h3 : IntervalIntegrable (remTerm (hn n)) volume 0 ((t₀ : ℝ) - hn n) :=
        (h1.sub h2).congr fun s hs => by
          rw [uIoc_of_le hlen] at hs; linarith [hpt_split n s ⟨hs.1.le, hs.2⟩]
      rw [← intervalIntegral.integral_add h2 h3]
      exact (intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le hlen] at hs; exact hpt_split n s hs).symm
  simpa [g, ψ, Real.toNNReal_coe] using tendsto_nhds_unique hL_lim hRHS_lim

/-- Unconditional Laplace transform identity for any process satisfying all three hypotheses. -/
lemma unconditional_laplace {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0 → ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hM : IsMarkovProcess P X) (hstop : ∀ T : ℝ≥0, HasStoppedBesselLaw δ P X T)
    (hnull : HasNullZeroSet P X) (t₀ : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) :
    ∫ ω, Real.exp (-lam * (X ω t₀) ^ 2) ∂P =
      ∫ ω, besselSqLaplace δ (t₀ : ℝ) (X ω 0) lam ∂P := by
  have hX := hM.1
  rcases eq_or_lt_of_le (zero_le (a := t₀)) with ht0 | htpos
  · subst ht0; simp [besselSqLaplace]
  have htp : 0 < (t₀ : ℝ) := htpos
  have hfixed_eps := unconditional_laplace_eps hδ0 hδ2 hM hstop hnull htpos hlam
  -- Step B: Send ε_m = 1 / (m + 1) → 0⁺ via Bounded Convergence + HasNullZeroSet!
  let εm : ℕ → ℝ := fun m => (1 : ℝ) / ((m : ℝ) + 1)
  have hεm0 : ∀ m, 0 < εm m := fun m => by positivity
  have hεm1 : ∀ m, εm m ≤ 1 := fun m =>
    div_le_one_of_le₀ (by have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith) (by positivity)
  have hεmt : Tendsto εm atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_t0 : Tendsto (fun m =>
      ∫ ω, uEps δ lam (t₀ : ℝ) (εm m) (t₀ : ℝ) ((X ω t₀) ^ 2) ∂P) atTop
      (𝓝 (∫ ω, Real.exp (-lam * (X ω t₀) ^ 2) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun m => (((continuous_uEps_and_gen hlam (hεm0 m)).1.comp_continuous
        (continuous_const.prodMk continuous_id)
        fun _ => ⟨(le_rfl : (t₀ : ℝ) ≤ t₀), trivial⟩).measurable.comp
        ((hX.2.2 t₀).pow_const 2)).aestronglyMeasurable)
      (integrable_const 1)
      (fun m => ae_of_all _ fun ω => by
        have hb := uEps_bounds (ε := εm m) hδ0 hlam (le_rfl : (t₀ : ℝ) ≤ t₀) (sq_nonneg (X ω t₀))
        exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg hb.1).trans_le hb.2))
      (ae_of_all _ fun ω => ?_)
    rcases eq_or_lt_of_le (hX.2.1 ω t₀) with hz | hpos
    · simp [uEps, harmA, harmB, wCut, ← hz]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(hεmt.pow 2).eventually (gt_mem_nhds
        (by simpa only [zero_pow two_ne_zero] using half_pos (sq_pos_of_pos hpos)))]
        with m hm
      have hr : 2 ≤ (X ω t₀) ^ 2 / (εm m) ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos (hεm0 m))).mpr (by linarith)
      simp [uEps, harmA, harmB, wCut, cut7, show ¬(_ ≤ (1 : ℝ)) by linarith, not_lt_of_ge hr]
  have hlim_0 : Tendsto (fun m =>
      ∫ ω, uEps δ lam (t₀ : ℝ) (εm m) 0 ((X ω 0) ^ 2) ∂P) atTop
      (𝓝 (∫ ω, besselSqLaplace δ (t₀ : ℝ) (X ω 0) lam ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun m => (((continuous_uEps_and_gen hlam (hεm0 m)).1.comp_continuous
        (continuous_const.prodMk continuous_id) fun _ => ⟨htp.le, trivial⟩).measurable.comp
        ((hX.2.2 0).pow_const 2)).aestronglyMeasurable)
      (integrable_const 1)
      (fun m => ae_of_all _ fun ω => by
        have hb := uEps_bounds (ε := εm m) hδ0 hlam htp.le (sq_nonneg (X ω 0))
        exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg hb.1).trans_le hb.2))
      (ae_of_all _ fun ω => ?_)
    rcases eq_or_lt_of_le (hX.2.1 ω 0) with hz | hpos
    · simp [uEps, harmA, harmB, wCut, besselSqLaplace, ← hz]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(hεmt.pow 2).eventually (gt_mem_nhds
        (by simpa only [zero_pow two_ne_zero] using half_pos (sq_pos_of_pos hpos)))]
        with m hm
      have hr : 2 ≤ (X ω 0) ^ 2 / (εm m) ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos (hεm0 m))).mpr (by linarith)
      simp only [uEps, harmA, harmB, wCut, cut7, show ¬(_ ≤ (1 : ℝ)) by linarith,
        not_lt_of_ge hr, ↓reduceIte, one_mul, sub_zero, besselSqLaplace]
      congr 2; ring
  have hlim_rhs : Tendsto (fun m =>
      ∫ s in Icc (0 : ℝ) (t₀ : ℝ),
        (∫ ω, genUEps δ lam (t₀ : ℝ) (εm m) s ((X ω (Real.toNNReal s)) ^ 2) ∂P)) atTop (𝓝 0) := by
    have hae0 := ae_prob_zero_eq_zero hX hnull t₀
    have h0 : Tendsto (fun m => ∫ s in Icc (0 : ℝ) (t₀ : ℝ),
        (∫ ω, genUEps δ lam (t₀ : ℝ) (εm m) s ((X ω (Real.toNNReal s)) ^ 2) ∂P)) atTop
        (𝓝 (∫ _ in Icc (0 : ℝ) (t₀ : ℝ), (0 : ℝ))) :=
      tendsto_integral_of_dominated_convergence (fun _ => genBoundConst δ lam)
      (fun m => by
        have hgc := (continuous_uEps_and_gen (δ := δ) (lam := lam) (t₀ := (t₀ : ℝ))
          (ε := εm m) hlam (hεm0 m)).2.2
        have hcont : ContinuousOn (fun s : ℝ =>
            ∫ ω, genUEps δ lam (t₀ : ℝ) (εm m) s ((X ω (Real.toNNReal s)) ^ 2) ∂P)
            (Icc 0 (t₀ : ℝ)) := by
          rw [continuousOn_iff_continuous_domRestrict]
          refine continuous_iff_seqContinuous.mpr fun seq p hseq => ?_
          have hst : Tendsto (fun n => (seq n : ℝ)) atTop (𝓝 (p : ℝ)) :=
            continuous_subtype_val.continuousAt.tendsto.comp hseq
          exact tendsto_integral_of_dominated_convergence (fun _ => genBoundConst δ lam)
            (fun n => ((cont_genUEps_comp hgc continuous_const continuous_id
              fun _ => (seq n).2.2).measurable.comp
              ((hX.2.2 _).pow_const 2)).aestronglyMeasurable)
            (integrable_const _)
            (fun n => ae_of_all _ fun ω => by
              rw [Real.norm_eq_abs]
              exact genUEps_uniform_bound hδ0 hδ2 hlam (hεm0 m) (hεm1 m) (seq n).2.2 (sq_nonneg _))
            (ae_of_all _ fun ω =>
              tendsto_Iic_prod (F := fun q : ℝ × ℝ => genUEps δ lam (t₀ : ℝ) (εm m) q.1 q.2)
                hgc p.2.2 hst (((hX.1 ω).continuousAt.tendsto.comp
                  (continuous_real_toNNReal.continuousAt.tendsto.comp hst)).pow 2)
                fun n => (seq n).2.2)
        exact hcont.aestronglyMeasurable measurableSet_Icc)
      (integrableOn_const measure_Icc_lt_top.ne)
      (fun m => by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        refine (norm_integral_le_integral_norm _).trans ?_
        calc ∫ ω, ‖genUEps δ lam (t₀ : ℝ) (εm m) s ((X ω (Real.toNNReal s)) ^ 2)‖ ∂P
            ≤ ∫ _, genBoundConst δ lam ∂P := integral_mono_of_nonneg
              (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun ω => by
                dsimp only; rw [Real.norm_eq_abs]
                exact genUEps_uniform_bound hδ0 hδ2 hlam (hεm0 m) (hεm1 m) hs.2 (sq_nonneg _))
          _ = genBoundConst δ lam := by simp)
      (by filter_upwards [hae0, ae_restrict_mem measurableSet_Icc] with s hs0 hs
          have h1 : Tendsto (fun m =>
              ∫ ω, genUEps δ lam (t₀ : ℝ) (εm m) s ((X ω (Real.toNNReal s)) ^ 2) ∂P) atTop
              (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) :=
            tendsto_integral_of_dominated_convergence (fun _ => genBoundConst δ lam)
            (fun m => ((cont_genUEps_comp (continuous_uEps_and_gen hlam (hεm0 m)).2.2
              continuous_const continuous_id fun _ => hs.2).measurable.comp
              ((hX.2.2 _).pow_const 2)).aestronglyMeasurable)
            (integrable_const _)
            (fun m => ae_of_all _ fun ω => by
              rw [Real.norm_eq_abs]
              exact genUEps_uniform_bound hδ0 hδ2 hlam (hεm0 m) (hεm1 m) hs.2 (sq_nonneg _))
            (by filter_upwards [compl_mem_ae_iff.mpr hs0] with ω hω
                have hpos : 0 < X ω (Real.toNNReal s) := lt_of_le_of_ne (hX.2.1 ω _) (Ne.symm hω)
                refine tendsto_const_nhds.congr' ?_
                filter_upwards [(hεmt.pow 2).eventually (gt_mem_nhds
                  (by simpa only [zero_pow two_ne_zero] using half_pos (sq_pos_of_pos hpos)))]
                  with m hm
                have hm' : (εm m) ^ 2 < (X ω (Real.toNNReal s)) ^ 2 / 2 := hm
                exact (genUEps_eq_zero_of_ge (hεm0 m) (by linarith)).symm)
          simpa only [integral_zero] using h1)
    simpa only [integral_zero] using h0
  have hdiff_eq : (∫ ω, Real.exp (-lam * (X ω t₀) ^ 2) ∂P) -
      ∫ ω, besselSqLaplace δ (t₀ : ℝ) (X ω 0) lam ∂P = 0 :=
    tendsto_nhds_unique (hlim_t0.sub hlim_0)
      ((funext fun m => hfixed_eps (εm m) (hεm0 m) (hεm1 m)) ▸ hlim_rhs)
  exact sub_eq_zero.mp hdiff_eq

/-! ### Section 5. Conditioning on `pastSigma X s` and proof of main theorem -/

lemma bessel_under_initial_density {Ω' : Type u} [mΩ' : MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {δ : ℝ} (hδ0 : 0 < δ) {R : Ω' → ℝ≥0 → ℝ}
    (hR : IsBesselProcess δ P' R) {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    (hmass : ∫⁻ ω', w (R ω' 0) ∂P' = 1) :
    let Q : Measure Ω' := P'.withDensity (fun ω' => w (R ω' 0))
    IsProbabilityMeasure Q ∧ IsBesselProcess δ Q R := by
  intro Q
  have hQprob : IsProbabilityMeasure Q :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hmass⟩
  let _ : IsProbabilityMeasure Q := hQprob
  have hwm0 : Measurable[pastSigma R 0] (fun ω' => w (R ω' 0)) :=
    hw.comp fun A hA => comap_le_pastSigma R le_rfl _ ⟨A, hA, rfl⟩
  have hwm_amb : Measurable (fun ω' => w (R ω' 0)) := hw.comp (hR.1.1.2.2 0)
  -- Key lemma: if f, g : Ω' → [0, 1] are measurable and P'[f | pastSigma R u₁] =ᵐ[P'] g,
  -- then for every G ∈ pastSigma R u₁, ∫_G f ∂Q = ∫_G g ∂Q!
  have hpull_wd : ∀ (u₁ : ℝ≥0) (f g : Ω' → ℝ),
      Measurable f → Measurable g →
      (∀ ω', 0 ≤ f ω' ∧ f ω' ≤ 1) → (∀ ω', 0 ≤ g ω' ∧ g ω' ≤ 1) →
      P'[f | pastSigma R u₁] =ᵐ[P'] g →
      ∀ G : Set Ω', MeasurableSet[pastSigma R u₁] G →
        ∫ ω' in G, f ω' ∂Q = ∫ ω' in G, g ω' ∂Q := by
    intro u₁ f g hfm hgm hfbd hgbd hce G hG
    have hpu := pastSigma_le hR.1.1 u₁
    have hwm_u : Measurable[pastSigma R u₁] (fun ω' => w (R ω' 0)) :=
      hwm0.mono (pastSigma_mono R zero_le) le_rfl
    have hGa := hpu G hG
    have hlin_eq : ∫⁻ ω' in G, ENNReal.ofReal (f ω') ∂Q =
        ∫⁻ ω' in G, ENNReal.ofReal (g ω') ∂Q := by
      have hwd_mul : ∀ r : Ω' → ℝ≥0∞, Measurable r →
          ∫⁻ ω' in G, r ω' ∂Q = ∫⁻ ω' in G, w (R ω' 0) * r ω' ∂P' := fun r hrm => by
        rw [← lintegral_indicator hGa,
            lintegral_withDensity_eq_lintegral_mul _ hwm_amb (hrm.indicator hGa),
            ← lintegral_indicator hGa]
        refine lintegral_congr fun ω' => ?_
        by_cases h : ω' ∈ G <;> simp [h]
      rw [hwd_mul _ hfm.ennreal_ofReal, hwd_mul _ hgm.ennreal_ofReal]
      refine lintegral_mul_eq_of_sub_sigma hpu (P'.restrict G) hwm_u
        hfm.ennreal_ofReal hgm.ennreal_ofReal fun S hS => ?_
      rw [Measure.restrict_restrict (hpu S hS)]
      have hHm : MeasurableSet[pastSigma R u₁] (S ∩ G) := hS.inter hG
      have hfi : Integrable f P' := Integrable.of_bound hfm.aestronglyMeasurable 1
        (ae_of_all _ fun ω' => by rw [Real.norm_eq_abs, abs_of_nonneg (hfbd ω').1]; exact (hfbd ω').2)
      have hgi : Integrable g P' := Integrable.of_bound hgm.aestronglyMeasurable 1
        (ae_of_all _ fun ω' => by rw [Real.norm_eq_abs, abs_of_nonneg (hgbd ω').1]; exact (hgbd ω').2)
      rw [← ofReal_integral_eq_lintegral_ofReal hfi.integrableOn (ae_of_all _ fun ω' => (hfbd ω').1),
          ← ofReal_integral_eq_lintegral_ofReal hgi.integrableOn (ae_of_all _ fun ω' => (hgbd ω').1),
          ← setIntegral_condExp hpu hfi hHm,
          setIntegral_congr_ae (hpu _ hHm) (hce.mono fun ω' h _ => h)]
    have hfiQ : IntegrableOn f G Q := (Integrable.of_bound hfm.aestronglyMeasurable 1
      (ae_of_all _ fun ω' => by rw [Real.norm_eq_abs, abs_of_nonneg (hfbd ω').1]; exact (hfbd ω').2)).integrableOn
    have hgiQ : IntegrableOn g G Q := (Integrable.of_bound hgm.aestronglyMeasurable 1
      (ae_of_all _ fun ω' => by rw [Real.norm_eq_abs, abs_of_nonneg (hgbd ω').1]; exact (hgbd ω').2)).integrableOn
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun ω' => (hfbd ω').1),
        ofReal_integral_eq_lintegral_ofReal hfiQ (ae_of_all _ fun ω' => (hfbd ω').1),
        hlin_eq,
        ← ofReal_integral_eq_lintegral_ofReal hgiQ (ae_of_all _ fun ω' => (hgbd ω').1),
        ENNReal.toReal_ofReal (integral_nonneg fun ω' => (hgbd ω').1)]
  refine ⟨hQprob, ⟨hR.1.1, fun u₁ u₂ hu A hA => ?_⟩, fun u₁ u₂ hu lam hlam => ?_⟩
  · let f : Ω' → ℝ := fun ω' => A.indicator (fun _ : ℝ => (1 : ℝ)) (R ω' u₂)
    have hfm : Measurable f := (measurable_const.indicator hA).comp (hR.1.1.2.2 u₂)
    have hfbd : ∀ ω', 0 ≤ f ω' ∧ f ω' ≤ 1 := fun ω' => by
      by_cases h : R ω' u₂ ∈ A <;> simp [f, h]
    let g0 := P'[f | MeasurableSpace.comap (fun ω' => R ω' u₁) inferInstance]
    let g : Ω' → ℝ := fun ω' => min 1 (max 0 (g0 ω'))
    have hgm_c : Measurable[MeasurableSpace.comap (fun ω' => R ω' u₁) inferInstance] g :=
      measurable_const.min (measurable_const.max stronglyMeasurable_condExp.measurable)
    have hgm : Measurable g := hgm_c.mono (comap_le_ambient hR.1.1 u₁) le_rfl
    have hgbd : ∀ ω', 0 ≤ g ω' ∧ g ω' ≤ 1 := fun ω' =>
      ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    have hg_ae : g0 =ᵐ[P'] g := by
      have h0 : ∀ᵐ ω' ∂P', 0 ≤ g0 ω' := condExp_nonneg (ae_of_all _ fun ω' => (hfbd ω').1)
      have h1 : ∀ᵐ ω' ∂P', g0 ω' ≤ 1 := by
        have := condExp_mono (m := MeasurableSpace.comap (fun ω' => R ω' u₁) inferInstance)
          (Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun ω' => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hfbd ω').1]; exact (hfbd ω').2))
          (integrable_const (1 : ℝ) : Integrable _ P') (ae_of_all _ fun ω' => (hfbd ω').2)
        have hc1 := condExp_const (μ := P') (comap_le_ambient hR.1.1 u₁) (1 : ℝ)
        filter_upwards [this] with ω' ha
        exact ha.trans_eq (congrFun hc1 ω')
      filter_upwards [h0, h1] with ω' ha hb
      simp [g, max_eq_right ha, min_eq_right hb]
    have hce : P'[f | pastSigma R u₁] =ᵐ[P'] g := (hR.1.2 u₁ u₂ hu A hA).trans hg_ae
    have hfiQ : Integrable f Q := Integrable.of_bound hfm.aestronglyMeasurable 1
      (ae_of_all _ fun ω' => by rw [Real.norm_eq_abs, abs_of_nonneg (hfbd ω').1]; exact (hfbd ω').2)
    have hgiQ : Integrable g Q := Integrable.of_bound hgm.aestronglyMeasurable 1
      (ae_of_all _ fun ω' => by rw [Real.norm_eq_abs, abs_of_nonneg (hgbd ω').1]; exact (hgbd ω').2)
    have hQp : Q[f | pastSigma R u₁] =ᵐ[Q] g :=
      (ae_eq_condExp_of_forall_setIntegral_eq (pastSigma_le hR.1.1 u₁) hfiQ
        (fun _ _ _ => hgiQ.integrableOn)
        (fun G hG _ => (hpull_wd u₁ f g hfm hgm hfbd hgbd hce G hG).symm)
        (hgm_c.mono (comap_le_pastSigma R le_rfl) le_rfl).stronglyMeasurable.aestronglyMeasurable).symm
    have hQc : Q[f | MeasurableSpace.comap (fun ω' => R ω' u₁) inferInstance] =ᵐ[Q] g :=
      (ae_eq_condExp_of_forall_setIntegral_eq (comap_le_ambient hR.1.1 u₁) hfiQ
        (fun _ _ _ => hgiQ.integrableOn)
        (fun G hG _ => (hpull_wd u₁ f g hfm hgm hfbd hgbd hce G
          (comap_le_pastSigma R le_rfl G hG)).symm)
        hgm_c.stronglyMeasurable.aestronglyMeasurable).symm
    exact hQp.trans hQc.symm
  · let f : Ω' → ℝ := fun ω' => Real.exp (-lam * (R ω' u₂) ^ 2)
    let g : Ω' → ℝ := fun ω' => besselSqLaplace δ ((u₂ : ℝ) - (u₁ : ℝ)) (R ω' u₁) lam
    have hfm : Measurable f := (((hR.1.1.2.2 u₂).pow_const 2).const_mul (-lam)).exp
    have hgm_p : Measurable[pastSigma R u₁] g := by
      unfold g besselSqLaplace
      have hr : Measurable[pastSigma R u₁] (fun ω' => R ω' u₁) :=
        fun A hA => comap_le_pastSigma R le_rfl _ ⟨A, hA, rfl⟩
      exact (((hr.pow_const 2).const_mul (-lam)).div_const _).exp.const_mul _
    have hgm : Measurable g := hgm_p.mono (pastSigma_le hR.1.1 u₁) le_rfl
    have hfbd : ∀ ω', 0 ≤ f ω' ∧ f ω' ≤ 1 := fun ω' =>
      ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (R ω' u₂)])⟩
    have hgbd : ∀ ω', 0 ≤ g ω' ∧ g ω' ≤ 1 := fun ω' => by
      have hh0 : 0 ≤ (u₂ : ℝ) - (u₁ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu)
      simpa only [g, ← lapKer_zero_eq] using lapKer_bounds hδ0 hh0 (sq_nonneg _) 0 hlam.le
    exact (ae_eq_condExp_of_forall_setIntegral_eq (pastSigma_le hR.1.1 u₁)
      (Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun ω' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfbd ω').1]; exact (hfbd ω').2))
      (fun _ _ _ => (Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ fun ω' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hgbd ω').1]; exact (hgbd ω').2)).integrableOn)
      (fun G hG _ => (hpull_wd u₁ f g hfm hgm hfbd hgbd (hR.2 u₁ u₂ hu lam hlam) G hG).symm)
      hgm_p.stronglyMeasurable.aestronglyMeasurable).symm

theorem bessel_characterisation (δ : ℝ) (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ≥0 → ℝ) (hM : IsMarkovProcess P X)
    (hstop : ∀ T : ℝ≥0, HasStoppedBesselLaw δ P X T)
    (hnull : HasNullZeroSet P X) :
    IsBesselProcess δ P X := by
  have hX := hM.1
  refine ⟨hM, fun s t hst lam hlam => ?_⟩
  let f : Ω → ℝ := fun ω => Real.exp (-lam * (X ω t) ^ 2)
  let g : Ω → ℝ := fun ω => besselSqLaplace δ ((t : ℝ) - (s : ℝ)) (X ω s) lam
  have hfi : Integrable f P :=
    Integrable.of_bound ((((hX.2.2 t).pow_const 2).const_mul (-lam)).exp).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (X ω t)]))
  have hgm_p : Measurable[pastSigma X s] g := by
    unfold g besselSqLaplace
    have hx : Measurable[pastSigma X s] (fun ω => X ω s) :=
      fun A hA => comap_le_pastSigma X le_rfl _ ⟨A, hA, rfl⟩
    exact (((hx.pow_const 2).const_mul (-lam)).div_const _).exp.const_mul _
  have hgi : Integrable g P :=
    Integrable.of_bound (hgm_p.mono (pastSigma_le hX s) le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by
        have hb := lapKer_bounds hδ0 (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))
          (sq_nonneg (X ω s)) 0 hlam.le
        rw [lapKer_zero_eq] at hb
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (pastSigma_le hX s) hfi
    (fun _ _ _ => hgi.integrableOn) (fun E hE _ => ?_)
    hgm_p.stronglyMeasurable.aestronglyMeasurable).symm
  have hEa : MeasurableSet E := pastSigma_le hX s E hE
  by_cases hPE : P E = 0
  · simp [Measure.restrict_eq_zero.mpr hPE]
  have hPE_top : P E ≠ ⊤ := measure_ne_top P E
  -- Form conditioned measure PE = (P E)⁻¹ • P.restrict E and shifted process Y ω u = X ω (s + u)
  let PE : Measure Ω := (P E)⁻¹ • P.restrict E
  have _ : IsProbabilityMeasure PE :=
    ⟨by simp [PE, ENNReal.inv_mul_cancel hPE hPE_top]⟩
  let Y : Ω → ℝ≥0 → ℝ := fun ω u => X ω (s + u)
  have hY : IsContinuousNonnegProcess Y :=
    ⟨fun ω => (hX.1 ω).comp (continuous_const.add continuous_id),
     fun ω u => hX.2.1 ω (s + u),
     fun u => hX.2.2 (s + u)⟩
  have hpast_Y : ∀ u : ℝ≥0, pastSigma Y u ≤ pastSigma X (s + u) := fun u =>
    iSup₂_le fun r hru => comap_le_pastSigma X (add_le_add_right hru s)
  -- (1) IsMarkovProcess PE Y
  have hMY : IsMarkovProcess PE Y := by
    refine ⟨hY, fun u₁ u₂ hu A hA => ?_⟩
    let ind : Ω → ℝ := fun ω => A.indicator (fun _ : ℝ => (1 : ℝ)) (Y ω u₂)
    let h0 : Ω → ℝ := P[ind | MeasurableSpace.comap (fun ω => X ω (s + u₁)) inferInstance]
    have hh0_c : StronglyMeasurable[MeasurableSpace.comap (fun ω => Y ω u₁) inferInstance] h0 :=
      stronglyMeasurable_condExp
    have hindi_P : Integrable ind P := (integrable_const 1).indicator (hA.preimage (hY.2.2 u₂))
    have hindi_PE : Integrable ind PE := (integrable_const 1).indicator (hA.preimage (hY.2.2 u₂))
    have hh0_i_PE : Integrable h0 PE := by
      have : IntegrableOn h0 E P := integrable_condExp.integrableOn
      exact this.smul_measure (ENNReal.inv_ne_top.mpr hPE)
    have hset_eq : ∀ G : Set Ω, MeasurableSet[pastSigma Y u₁] G →
        ∫ ω in G, h0 ω ∂PE = ∫ ω in G, ind ω ∂PE := by
      intro G hG
      have hGa : MeasurableSet G := pastSigma_le hY u₁ G hG
      have hGE : MeasurableSet[pastSigma X (s + u₁)] (G ∩ E) :=
        (hpast_Y u₁ G hG).inter (pastSigma_mono X le_self_add E hE)
      have hsmul : ∀ q : Ω → ℝ, ∫ ω in G, q ω ∂PE =
          (P E)⁻¹.toReal * ∫ ω in G ∩ E, q ω ∂P := fun q => by
        simp only [PE, Measure.restrict_smul, integral_smul_measure,
          Measure.restrict_restrict hGa, smul_eq_mul]
      rw [hsmul, hsmul]
      congr 1
      rw [← setIntegral_congr_ae (hGa.inter hEa)
            ((hM.2 (s + u₁) (s + u₂) (add_le_add_right hu s) A hA).mono fun ω h _ => h),
          setIntegral_condExp (pastSigma_le hX _) hindi_P hGE]
    have h1 : PE[ind | pastSigma Y u₁] =ᵐ[PE] h0 :=
      (ae_eq_condExp_of_forall_setIntegral_eq (pastSigma_le hY u₁) hindi_PE
        (fun _ _ _ => hh0_i_PE.integrableOn) (fun G hG _ => hset_eq G hG)
        (hh0_c.mono (comap_le_pastSigma Y le_rfl)).aestronglyMeasurable).symm
    have h2 : PE[ind | MeasurableSpace.comap (fun ω => Y ω u₁) inferInstance] =ᵐ[PE] h0 :=
      (ae_eq_condExp_of_forall_setIntegral_eq (comap_le_ambient hY u₁) hindi_PE
        (fun _ _ _ => hh0_i_PE.integrableOn)
        (fun G hG _ => hset_eq G (comap_le_pastSigma Y le_rfl G hG))
        hh0_c.aestronglyMeasurable).symm
    exact h1.trans h2.symm
  -- (2) HasNullZeroSet PE Y
  have hnullY : HasNullZeroSet PE Y := by
    have hae_PE : ∀ᵐ ω ∂PE, volume {r : ℝ | ∃ hr : 0 ≤ r, X ω ⟨r, hr⟩ = 0} = 0 :=
      Measure.AbsolutelyContinuous.ae_le
        ((Measure.smul_absolutelyContinuous).trans Measure.restrict_le_self.absolutelyContinuous)
        hnull
    filter_upwards [hae_PE] with ω hω
    have hsub : (fun r : ℝ => r + (s : ℝ)) '' {r : ℝ | ∃ hr : 0 ≤ r, Y ω ⟨r, hr⟩ = 0} ⊆
        {r : ℝ | ∃ hr : 0 ≤ r, X ω ⟨r, hr⟩ = 0} := by
      rintro _ ⟨r, ⟨hr, h0⟩, rfl⟩
      refine ⟨by linarith [NNReal.coe_nonneg s], ?_⟩
      have hr_nn : (⟨r + (s : ℝ), by linarith [NNReal.coe_nonneg s]⟩ : ℝ≥0) = s + Real.toNNReal r := by
        ext; simp [Real.coe_toNNReal r hr, add_comm]
      have hr_eq : Real.toNNReal r = (⟨r, hr⟩ : ℝ≥0) := by ext; exact Real.coe_toNNReal r hr
      rw [hr_nn, hr_eq]; exact h0
    have hvol := measure_mono_null hsub hω
    rw [image_add_right, measure_preimage_add_right] at hvol
    exact hvol
  -- (3) ∀ U, HasStoppedBesselLaw δ PE Y U (via Radon-Nikodym weighting of R_0!)
  have hstopY : ∀ U : ℝ≥0, HasStoppedBesselLaw δ PE Y U := by
    intro U
    set T : ℝ≥0 := s + U
    rcases hstop T with ⟨Ω', mΩ', P', R, hP', hR, hmap0, hmapS⟩
    let _ : MeasurableSpace Ω' := mΩ'
    let μ : Measure ℝ := Measure.map (fun ω => X ω T) P
    let ν : Measure ℝ := Measure.map (fun ω => X ω T) PE
    have _ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (hX.2.2 T).aemeasurable
    have _ : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hX.2.2 T).aemeasurable
    have hν_ac : ν ≪ μ := Measure.AbsolutelyContinuous.mk fun B hB hμB => by
      rw [Measure.map_apply (hX.2.2 T) hB] at hμB ⊢
      simp only [PE, Measure.smul_apply, Measure.restrict_apply (hB.preimage (hX.2.2 T)),
        smul_eq_mul]
      rw [measure_mono_null inter_subset_left hμB, mul_zero]
    let w : ℝ → ℝ≥0∞ := ν.rnDeriv μ
    have hwm : Measurable w := ν.measurable_rnDeriv μ
    have hwd : μ.withDensity w = ν := Measure.withDensity_rnDeriv_eq ν μ hν_ac
    have hmass : ∫⁻ ω', w (R ω' 0) ∂P' = 1 := by
      rw [← lintegral_map hwm (hR.1.1.2.2 0), hmap0, ← setLIntegral_univ,
          ← withDensity_apply _ MeasurableSet.univ, hwd, measure_univ]
    let Q' : Measure Ω' := P'.withDensity (fun ω' => w (R ω' 0))
    have hQb := bessel_under_initial_density (hδ0 := hδ0) hR hwm hmass
    refine ⟨Ω', mΩ', Q', R, hQb.1, hQb.2, ?_, ?_⟩
    · refine Measure.ext fun B hB => ?_
      rw [Measure.map_apply (hR.1.1.2.2 0) hB, withDensity_apply _ (hB.preimage (hR.1.1.2.2 0)),
          ← lintegral_indicator (hB.preimage (hR.1.1.2.2 0)),
          show ∫⁻ ω', ((fun ω' => R ω' 0) ⁻¹' B).indicator (fun ω' => w (R ω' 0)) ω' ∂P' =
            ∫⁻ ω', (B.indicator w) (R ω' 0) ∂P' from rfl,
          ← lintegral_map (hwm.indicator hB) (hR.1.1.2.2 0), hmap0, lintegral_indicator hB,
          ← withDensity_apply _ hB, hwd]
    · have hstop_eq : stoppedFrom Y U = stoppedFrom X T := by
        ext ω r
        have hhit : hitZeroTime Y U ω = hitZeroTime X T ω - (s : ℝ≥0∞) := by
          refine le_antisymm ?_ ?_
          · refine ENNReal.le_sub_of_add_le_left ENNReal.coe_ne_top ?_
            unfold hitZeroTime
            refine le_sInf fun _ hmem => ?_; rcases hmem with ⟨v, hvT, hv0, rfl⟩
            have hsu : s ≤ v := le_self_add.trans hvT
            have hUv : U ≤ v - s := by
              change (U : ℝ) ≤ ((v - s : ℝ≥0) : ℝ)
              rw [NNReal.coe_sub hsu]
              have : (s : ℝ) + (U : ℝ) ≤ (v : ℝ) := by exact_mod_cast hvT
              linarith
            have hY0 : Y ω (v - s) = 0 := by simp [Y, add_tsub_cancel_of_le hsu, hv0]
            have hle1 : hitZeroTime Y U ω ≤ ((v - s : ℝ≥0) : ℝ≥0∞) :=
              sInf_le ⟨v - s, hUv, hY0, rfl⟩
            calc (s : ℝ≥0∞) + hitZeroTime Y U ω
                ≤ (s : ℝ≥0∞) + ((v - s : ℝ≥0) : ℝ≥0∞) := add_le_add_right hle1 _
              _ = (v : ℝ≥0∞) := by rw [← ENNReal.coe_add, add_tsub_cancel_of_le hsu]
          · refine tsub_le_iff_left.mpr ?_
            change hitZeroTime X T ω ≤ (s : ℝ≥0∞) + sInf _
            rw [ENNReal.add_sInf]
            refine le_iInf₂ fun _ hmem => ?_
            rcases hmem with ⟨u, huU, hu0, rfl⟩
            rw [← ENNReal.coe_add]
            exact sInf_le ⟨s + u, add_le_add_right huU s, hu0, rfl⟩
        have hlt_iff : ((U + r : ℝ≥0) : ℝ≥0∞) < hitZeroTime Y U ω ↔
            ((T + r : ℝ≥0) : ℝ≥0∞) < hitZeroTime X T ω := by
          rw [hhit]
          have hge : (s : ℝ≥0∞) ≤ hitZeroTime X T ω :=
            (ENNReal.coe_le_coe.mpr le_self_add).trans (hitZeroTime_ge X T ω)
          have hadd : ((T + r : ℝ≥0) : ℝ≥0∞) = (s : ℝ≥0∞) + ((U + r : ℝ≥0) : ℝ≥0∞) := by
            simp only [T, ← ENNReal.coe_add, add_assoc]
          rw [hadd]
          constructor
          · intro h
            have := ENNReal.add_lt_add_left (@ENNReal.coe_ne_top s) h
            rwa [add_tsub_cancel_of_le hge] at this
          · intro h
            have : (s : ℝ≥0∞) + ((U + r : ℝ≥0) : ℝ≥0∞) <
                (s : ℝ≥0∞) + (hitZeroTime X T ω - (s : ℝ≥0∞)) := by
              rwa [add_tsub_cancel_of_le hge]
            exact (ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).mp this
        classical
        simp only [stoppedFrom, hlt_iff, Y, T, add_assoc]
      refine Measure.ext fun H hH => ?_
      rw [hstop_eq, Measure.map_apply (measurable_stoppedFrom hR.1.1 0) hH,
          Measure.map_apply (measurable_stoppedFrom hX T) hH,
          withDensity_apply _ (hH.preimage (measurable_stoppedFrom hR.1.1 0))]
      -- Rewrite as path integral of `f ↦ w(f 0) * 1_H(f)` using `map (stoppedFrom R 0) P' = map (stoppedFrom X T) P`!
      let Φ : (ℝ≥0 → ℝ) → ℝ≥0∞ := fun p => H.indicator (fun p => w (p 0)) p
      have hΦm : Measurable Φ := (hwm.comp (measurable_pi_apply 0)).indicator hH
      have h1 : ∫⁻ ω' in stoppedFrom R 0 ⁻¹' H, w (R ω' 0) ∂P' =
          ∫⁻ ω, Φ (stoppedFrom X T ω) ∂P := by
        rw [← lintegral_indicator (hH.preimage (measurable_stoppedFrom hR.1.1 0))]
        have heqR : ∫⁻ ω', (stoppedFrom R 0 ⁻¹' H).indicator (fun ω' => w (R ω' 0)) ω' ∂P' =
            ∫⁻ ω', Φ (stoppedFrom R 0 ω') ∂P' := by
          refine lintegral_congr fun ω' => ?_
          by_cases h : stoppedFrom R 0 ω' ∈ H
          · simp only [Φ, mem_preimage, h, indicator_of_mem, stoppedFrom_zero hR.1.1]
          · simp only [Φ, mem_preimage, h, not_false_eq_true, indicator_of_notMem]
        rw [heqR, ← lintegral_map hΦm (measurable_stoppedFrom hR.1.1 0), hmapS,
            lintegral_map hΦm (measurable_stoppedFrom hX T)]
      rw [h1]
      -- Now show `∫⁻ w(X_T) * 1_F ∂P = PE F` where `F = stoppedFrom X T ⁻¹' H ∈ futureSigma X T`!
      set F : Set Ω := stoppedFrom X T ⁻¹' H
      have hFm : MeasurableSet[futureSigma X T] F := hH.preimage (measurable_stoppedFrom_future hX T)
      have hFa : MeasurableSet F := futureSigma_le hX T F hFm
      have hET : MeasurableSet[pastSigma X T] E := pastSigma_mono X le_self_add E hE
      have hmf := markov_future_setIntegral hM T hFm
      -- For every Borel B ⊆ ℝ, ∫_{X_T⁻¹ B} 1_F ∂(P.withDensity (w ∘ X_T)) = PE(X_T⁻¹ B ∩ F),
      -- and specifically ∫ w(X_T) * P[1_F | comap X_T] ∂P = ∫_E P[1_F | comap X_T] ∂P / P(E) = PE(F)!
      let cf0 := P[F.indicator (fun _ : Ω => (1 : ℝ)) |
        MeasurableSpace.comap (fun ω => X ω T) inferInstance]
      let cf : Ω → ℝ := fun ω => max 0 cf0 ω
      have hcf_ae : cf0 =ᵐ[P] cf := by
        filter_upwards [condExp_nonneg (m := MeasurableSpace.comap (fun ω => X ω T) inferInstance)
          (ae_of_all P fun ω => indicator_nonneg (fun _ _ => (zero_le_one' ℝ)) ω)] with ω hω
        exact (max_eq_right hω).symm
      have hcf_c : Measurable[MeasurableSpace.comap (fun ω => X ω T) inferInstance] cf :=
        measurable_const.max stronglyMeasurable_condExp.measurable
      -- Approximate `w ∘ X_T` on `comap X_T`: for every `B : Set ℝ` measurable,
      -- ∫⁻_{X_T⁻¹ B} 1_F ∂P = ∫⁻_{X_T⁻¹ B} ENNReal.ofReal (cf ω) ∂P, AND
      -- ∫⁻_{X_T⁻¹ B} w(X_T) ∂P = PE(X_T⁻¹ B)!
      let sfw := SimpleFunc.eapprox w
      have hstep_w : ∀ n : ℕ,
          ∫⁻ ω, sfw n (X ω T) * F.indicator 1 ω ∂P =
            ∫⁻ ω, sfw n (X ω T) * ENNReal.ofReal (cf ω) ∂P := by
        intro n
        have hsf : ∀ q : Ω → ℝ≥0∞, Measurable q →
            ∫⁻ ω, sfw n (X ω T) * q ω ∂P =
              ∑ c ∈ (sfw n).range, c * ∫⁻ ω in (fun ω => X ω T) ⁻¹' (sfw n ⁻¹' {c}), q ω ∂P := by
          intro q hqm
          have hsum : ∀ ω, sfw n (X ω T) * q ω =
              ∑ c ∈ (sfw n).range,
                ((fun ω => X ω T) ⁻¹' (sfw n ⁻¹' {c})).indicator (fun ω => c * q ω) ω := by
            intro ω; symm; rw [Finset.sum_eq_single (sfw n (X ω T))]
            · simp
            · intro b _ hb; simp [hb.symm]
            · intro hc; exact absurd (SimpleFunc.mem_range_self (sfw n) (X ω T)) hc
          simp_rw [hsum]
          rw [lintegral_finsetSum _ fun c _ =>
            (hqm.const_mul c).indicator (((sfw n).measurableSet_fiber c).preimage (hX.2.2 T))]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [lintegral_indicator (((sfw n).measurableSet_fiber c).preimage (hX.2.2 T)),
              lintegral_const_mul c hqm]
        change ∫⁻ ω, sfw n (X ω T) * F.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P =
          ∫⁻ ω, sfw n (X ω T) * ENNReal.ofReal (cf ω) ∂P
        rw [hsf (F.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hFa),
            hsf _ (hcf_c.mono (comap_le_ambient hX T) le_rfl).ennreal_ofReal]
        refine Finset.sum_congr rfl fun c _ => congrArg (c * ·) ?_
        set Bc := (fun ω => X ω T) ⁻¹' (sfw n ⁻¹' {c})
        have hBc_c : MeasurableSet[MeasurableSpace.comap (fun ω => X ω T) inferInstance] Bc :=
          ⟨_, (sfw n).measurableSet_fiber c, rfl⟩
        have hBc_a : MeasurableSet Bc := comap_le_ambient hX T Bc hBc_c
        have hcfi : Integrable cf P := integrable_condExp.congr hcf_ae
        rw [← ofReal_integral_eq_lintegral_ofReal hcfi.integrableOn
              (ae_of_all _ fun ω => le_max_left 0 _),
            ← setIntegral_congr_ae hBc_a (hcf_ae.mono fun ω h _ => h),
            setIntegral_condExp (comap_le_ambient hX T) ((integrable_const 1).indicator hFa) hBc_c,
            ofReal_integral_eq_lintegral_ofReal
              ((integrable_const 1).indicator hFa).integrableOn
              (ae_of_all _ fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω)]
        refine lintegral_congr fun ω => ?_
        by_cases h : ω ∈ F <;> simp [h]
      have hΦ_eq : ∫⁻ ω, Φ (stoppedFrom X T ω) ∂P =
          ∫⁻ ω, w (X ω T) * F.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
        refine lintegral_congr fun ω => ?_
        by_cases h : ω ∈ F
        · have hH' : stoppedFrom X T ω ∈ H := h
          simp only [Φ, h, hH', indicator_of_mem, stoppedFrom_zero hX, mul_one]
        · have hH' : stoppedFrom X T ω ∉ H := h
          simp only [Φ, h, hH', not_false_eq_true, indicator_of_notMem, mul_zero]
      rw [hΦ_eq]
      calc ∫⁻ ω, w (X ω T) * F.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P
          = ⨆ n, ∫⁻ ω, sfw n (X ω T) * F.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
            have hmn : ∀ n, Measurable (fun ω => sfw n (X ω T) *
                F.indicator (fun _ => (1 : ℝ≥0∞)) ω) :=
              fun n => ((sfw n).measurable.comp (hX.2.2 T)).mul (measurable_const.indicator hFa)
            rw [← lintegral_iSup hmn
              (fun n m hnm ω => mul_le_mul_of_nonneg_right (SimpleFunc.monotone_eapprox w hnm _) zero_le)]
            exact lintegral_congr fun ω => by
              rw [← ENNReal.iSup_mul, SimpleFunc.iSup_eapprox_apply hwm]
        _ = ⨆ n, ∫⁻ ω, sfw n (X ω T) * ENNReal.ofReal (cf ω) ∂P := iSup_congr hstep_w
        _ = ∫⁻ ω, w (X ω T) * ENNReal.ofReal (cf ω) ∂P := by
            have hmn : ∀ n, Measurable (fun ω => sfw n (X ω T) * ENNReal.ofReal (cf ω)) :=
              fun n => ((sfw n).measurable.comp (hX.2.2 T)).mul
                (hcf_c.mono (comap_le_ambient hX T) le_rfl).ennreal_ofReal
            rw [← lintegral_iSup hmn
              (fun n m hnm ω => mul_le_mul_of_nonneg_right (SimpleFunc.monotone_eapprox w hnm _) zero_le)]
            exact lintegral_congr fun ω => by
              rw [← ENNReal.iSup_mul, SimpleFunc.iSup_eapprox_apply hwm]
        _ = ∫⁻ ω, ENNReal.ofReal (cf ω) ∂PE :=
            lintegral_mul_eq_lintegral_of_sub_sigma (comap_le_ambient hX T) P PE
              (hwm.comp (hX.2.2 T)) hcf_c.ennreal_ofReal (by
                rintro _ ⟨B, hB, rfl⟩
                rw [← lintegral_indicator (hB.preimage (hX.2.2 T)),
                    show ∫⁻ ω, ((fun ω => X ω T) ⁻¹' B).indicator (w ∘ fun ω => X ω T) ω ∂P =
                      ∫⁻ ω, (B.indicator w) (X ω T) ∂P from rfl,
                    ← lintegral_map (hwm.indicator hB) (hX.2.2 T), lintegral_indicator hB,
                    ← withDensity_apply _ hB, hwd, Measure.map_apply (hX.2.2 T) hB])
        _ = PE F := by
            simp only [PE, lintegral_smul_measure, Measure.smul_apply, smul_eq_mul]
            congr 1
            have hcfi : Integrable cf P := integrable_condExp.congr hcf_ae
            rw [← ofReal_integral_eq_lintegral_ofReal hcfi.integrableOn
                  (ae_of_all _ fun ω => le_max_left 0 _),
                ← setIntegral_congr_ae hEa (hcf_ae.mono fun ω h _ => h),
                ← setIntegral_congr_ae hEa (hmf.mono fun ω h _ => h),
                setIntegral_condExp (pastSigma_le hX T) ((integrable_const 1).indicator hFa) hET,
                setIntegral_indicator hFa, setIntegral_const, Measure.real, smul_eq_mul, mul_one,
                Measure.restrict_apply hFa, inter_comm,
                ENNReal.ofReal_toReal (measure_ne_top P _)]
  -- Apply `unconditional_laplace` to `(PE, Y)` at time `t - s`!
  have huncond := unconditional_laplace hδ0 hδ2 hMY hstopY hnullY (t - s) hlam
  have hts_add : s + (t - s) = t := add_tsub_cancel_of_le hst
  have hts_coe : ((t - s : ℝ≥0) : ℝ) = (t : ℝ) - (s : ℝ) := NNReal.coe_sub hst
  simp only [Y, hts_add, add_zero, hts_coe, PE, integral_smul_measure, smul_eq_mul] at huncond
  have hinv_ne : (P E)⁻¹.toReal ≠ 0 :=
    (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hPE_top) (ENNReal.inv_ne_top.mpr hPE)).ne'
  exact (mul_left_cancel₀ hinv_ne huncond).symm

end MO476322Proof

theorem OMA.solution : type_of% @OMA.S_mo_476322.main :=
  MO476322Proof.bessel_characterisation
