import OMAReductions.R_mo_294500_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_294500_R1_H4_R1_H2_R1_H3

open MeasureTheory Set Filter
open scoped ENNReal Topology

-- 1. Finite 1D Vitali 3x covering lemma for open intervals

private lemma vitali_three_finite {ι : Type*} [DecidableEq ι] (s : Finset ι) (c r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 < r i) :
    ∃ t : Finset ι, t ⊆ s ∧
      Set.Pairwise (t : Set ι)
        (fun i j => Disjoint (Ioo (c i - r i) (c i + r i)) (Ioo (c j - r j) (c j + r j))) ∧
      (⋃ i ∈ s, Ioo (c i - r i) (c i + r i)) ⊆
        ⋃ j ∈ t, Ioo (c j - 3 * r j) (c j + 3 * r j) := by
  classical
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | h k ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    · obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image s r hs
      let s' : Finset ι :=
        s.filter (fun i =>
          Disjoint (Ioo (c i - r i) (c i + r i)) (Ioo (c m - r m) (c m + r m)))
      have hs'_sub : s' ⊆ s := Finset.filter_subset _ s
      have hm_not_mem : m ∉ s' := by
        intro hm'
        have hdisj : Disjoint (Ioo (c m - r m) (c m + r m)) (Ioo (c m - r m) (c m + r m)) :=
          (Finset.mem_filter.mp hm').2
        have hcm : c m ∈ Ioo (c m - r m) (c m + r m) := by
          have hrm := hr m hm_mem
          exact ⟨by linarith, by linarith⟩
        exact Set.disjoint_left.mp hdisj hcm hcm
      have hs'_lt : s'.card < k := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hs'_sub, fun h => hm_not_mem (h ▸ hm_mem)⟩)
      obtain ⟨t', ht'_sub, ht'_disj, ht'_cov⟩ :=
        ih s'.card hs'_lt s' (fun i hi => hr i (hs'_sub hi)) rfl
      refine ⟨insert m t', Finset.insert_subset hm_mem (ht'_sub.trans hs'_sub), ?_, ?_⟩
      · rw [Finset.coe_insert]
        refine ht'_disj.insert fun j hj _ => ?_
        have hdisj := (Finset.mem_filter.mp (ht'_sub hj)).2
        exact ⟨hdisj.symm, hdisj⟩
      · intro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨i, hi_mem, hx_i⟩
        by_cases hi' : i ∈ s'
        · have hx' : x ∈ ⋃ j ∈ t', Ioo (c j - 3 * r j) (c j + 3 * r j) :=
            ht'_cov (Set.mem_iUnion₂.mpr ⟨i, hi', hx_i⟩)
          rcases Set.mem_iUnion₂.mp hx' with ⟨j, hj, hxj⟩
          exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hj, hxj⟩
        · have hnotdisj :
              ¬ Disjoint (Ioo (c i - r i) (c i + r i)) (Ioo (c m - r m) (c m + r m)) := by
            intro hdisj
            exact hi' (Finset.mem_filter.mpr ⟨hi_mem, hdisj⟩)
          rw [Set.not_disjoint_iff] at hnotdisj
          rcases hnotdisj with ⟨y, hy_i, hy_m⟩
          have hri_le : r i ≤ r m := hm_max i hi_mem
          refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_insert_self m t', ?_⟩
          exact ⟨by linarith [hx_i.1, hy_i.2, hy_m.1], by linarith [hx_i.2, hy_i.1, hy_m.2]⟩

-- 2. 1D Hardy-Littlewood maximal function and weak-type (1, 1)

private noncomputable def hlMax (g : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ y in Ioo (x - r) (x + r), g y

private lemma lintegral_Ioo_le_hlMax (g : ℝ → ℝ≥0∞) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in Ioo (x - r) (x + r), g y ≤ ENNReal.ofReal (2 * r) * hlMax g x := by
  have h2r_pos : (0 : ℝ) < 2 * r := by positivity
  have hle : (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ y in Ioo (x - r) (x + r), g y ≤ hlMax g x :=
    le_iSup₂_of_le r hr le_rfl
  calc ∫⁻ y in Ioo (x - r) (x + r), g y
      = ENNReal.ofReal (2 * r) * ((ENNReal.ofReal (2 * r))⁻¹ *
          ∫⁻ y in Ioo (x - r) (x + r), g y) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h2r_pos).ne'
          ENNReal.ofReal_ne_top, one_mul]
    _ ≤ ENNReal.ofReal (2 * r) * hlMax g x := by gcongr

private lemma isOpen_hlMax_gt (g : ℝ → ℝ≥0∞) (a : ℝ≥0∞) :
    IsOpen {x : ℝ | a < hlMax g x} := by
  rw [Metric.isOpen_iff]
  intro x hx
  change a < hlMax g x at hx
  rcases lt_iSup_iff.mp hx with ⟨r, hxr⟩
  rcases lt_iSup_iff.mp hxr with ⟨hr, hlt⟩
  let I : ℝ≥0∞ := ∫⁻ y in Ioo (x - r) (x + r), g y
  change a < (ENNReal.ofReal (2 * r))⁻¹ * I at hlt
  have ha_ne_top : a ≠ ⊤ := ne_top_of_lt hlt
  have hstep : ∃ δ : ℝ, 0 < δ ∧ a < (ENNReal.ofReal (2 * (r + δ)))⁻¹ * I := by
    by_cases hI : I = ⊤
    · refine ⟨1, zero_lt_one, ?_⟩
      have hpos : (ENNReal.ofReal (2 * (r + 1)))⁻¹ ≠ 0 := by
        exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
      rw [hI, ENNReal.mul_top hpos]
      exact lt_top_iff_ne_top.mpr ha_ne_top
    · by_cases ha0 : a = 0
      · refine ⟨1, zero_lt_one, ?_⟩
        rw [ha0]
        have hI0 : I ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hlt
          exact not_lt_zero hlt
        exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) hI0
      · have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 ha_ne_top
        have h2r_pos : 0 < 2 * r := by positivity
        have hprod_lt : a * ENNReal.ofReal (2 * r) < I := by
          calc a * ENNReal.ofReal (2 * r)
              < ((ENNReal.ofReal (2 * r))⁻¹ * I) * ENNReal.ofReal (2 * r) :=
                ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr h2r_pos).ne'
                  ENNReal.ofReal_ne_top hlt
            _ = I := by
                rw [mul_comm, ← mul_assoc,
                  ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h2r_pos).ne'
                    ENNReal.ofReal_ne_top, one_mul]
        have hreal_lt : a.toReal * (2 * r) < I.toReal := by
          have h := ENNReal.toReal_strict_mono hI hprod_lt
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal h2r_pos.le] at h
        let δ : ℝ := (I.toReal / (2 * a.toReal) - r) / 2
        have hδ_pos : 0 < δ := by
          dsimp [δ]
          have h1 : r < I.toReal / (2 * a.toReal) := by
            rw [lt_div_iff₀ (by positivity)]
            linarith
          linarith
        refine ⟨δ, hδ_pos, ?_⟩
        have h2rd_pos : 0 < 2 * (r + δ) := by linarith
        have hreal_lt2 : a.toReal * (2 * (r + δ)) < I.toReal := by
          dsimp [δ]
          have h1 : a.toReal * (2 * (r + (I.toReal / (2 * a.toReal) - r) / 2)) =
              (a.toReal * (2 * r) + I.toReal) / 2 := by
            field_simp [ha_pos.ne']
            ring
          linarith
        have hprod_lt2 : a * ENNReal.ofReal (2 * (r + δ)) < I := by
          have hI_pos : 0 < I.toReal := lt_trans (mul_pos ha_pos h2rd_pos) hreal_lt2
          rw [← ENNReal.ofReal_toReal ha_ne_top, ← ENNReal.ofReal_toReal hI,
            ← ENNReal.ofReal_mul ha_pos.le]
          exact (ENNReal.ofReal_lt_ofReal_iff hI_pos).mpr hreal_lt2
        calc a = (ENNReal.ofReal (2 * (r + δ)))⁻¹ * (a * ENNReal.ofReal (2 * (r + δ))) := by
              rw [mul_comm a, ← mul_assoc,
                ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h2rd_pos).ne'
                  ENNReal.ofReal_ne_top, one_mul]
          _ < (ENNReal.ofReal (2 * (r + δ)))⁻¹ * I :=
              ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
                (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr h2rd_pos).ne') hprod_lt2
  rcases hstep with ⟨δ, hδ_pos, hδ_lt⟩
  refine ⟨δ, hδ_pos, fun y hy => ?_⟩
  have hyx : |y - x| < δ := by simpa [Real.dist_eq] using hy
  have hsub : Ioo (x - r) (x + r) ⊆ Ioo (y - (r + δ)) (y + (r + δ)) := by
    intro z hz
    have h1 := abs_lt.mp hyx
    exact ⟨by linarith [hz.1, h1.2], by linarith [hz.2, h1.1]⟩
  calc a < (ENNReal.ofReal (2 * (r + δ)))⁻¹ * I := hδ_lt
    _ ≤ (ENNReal.ofReal (2 * (r + δ)))⁻¹ * ∫⁻ z in Ioo (y - (r + δ)) (y + (r + δ)), g z := by
        gcongr
        exact lintegral_mono_set hsub
    _ ≤ hlMax g y := le_iSup₂_of_le (r + δ) (by linarith) le_rfl

private lemma measurable_hlMax (g : ℝ → ℝ≥0∞) : Measurable (hlMax g) :=
  measurable_of_Ioi fun a => (isOpen_hlMax_gt g a).measurableSet

private lemma hlMax_add_le {g₁ g₂ : ℝ → ℝ≥0∞} (hg₁ : Measurable g₁) (x : ℝ) :
    hlMax (fun y => g₁ y + g₂ y) x ≤ hlMax g₁ x + hlMax g₂ x := by
  refine iSup₂_le fun r hr => ?_
  rw [lintegral_add_left hg₁, mul_add]
  exact add_le_add (le_iSup₂_of_le r hr le_rfl) (le_iSup₂_of_le r hr le_rfl)

private lemma hlMax_le_const {g : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (hg : ∀ y, g y ≤ c) (x : ℝ) :
    hlMax g x ≤ c := by
  refine iSup₂_le fun r hr => ?_
  have h2r : 0 < 2 * r := by positivity
  calc (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ y in Ioo (x - r) (x + r), g y
      ≤ (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ _y in Ioo (x - r) (x + r), c := by
        gcongr
        exact hg _
    _ = (ENNReal.ofReal (2 * r))⁻¹ * (c * volume (Ioo (x - r) (x + r))) := by
        rw [setLIntegral_const]
    _ = (ENNReal.ofReal (2 * r))⁻¹ * (c * ENNReal.ofReal (2 * r)) := by
        rw [Real.volume_Ioo]
        ring_nf
    _ = c := by
        rw [mul_comm c, ← mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h2r).ne' ENNReal.ofReal_ne_top, one_mul]

private lemma hlMax_weak_type_one (g : ℝ → ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    volume {x : ℝ | ENNReal.ofReal t < hlMax g x} ≤
      ENNReal.ofReal (3 / t) * ∫⁻ y : ℝ, g y := by
  let U : Set ℝ := {x : ℝ | ENNReal.ofReal t < hlMax g x}
  have hU_open : IsOpen U := isOpen_hlMax_gt g (ENNReal.ofReal t)
  rw [hU_open.measure_eq_iSup_isCompact volume]
  refine iSup₂_le fun K hKU => iSup_le fun hK => ?_
  have hex : ∀ x : K, ∃ r : ℝ, 0 < r ∧
      ENNReal.ofReal t < (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ y in Ioo (x.1 - r) (x.1 + r), g y := by
    intro x
    have hx : ENNReal.ofReal t < hlMax g x.1 := hKU x.2
    rcases lt_iSup_iff.mp hx with ⟨r, hxr⟩
    rcases lt_iSup_iff.mp hxr with ⟨hr, hlt⟩
    exact ⟨r, hr, hlt⟩
  choose r hr_pos hr_lt using hex
  have hcov : K ⊆ ⋃ x : K, Ioo (x.1 - r x) (x.1 + r x) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by linarith [hr_pos ⟨x, hx⟩], by linarith [hr_pos ⟨x, hx⟩]⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => Ioo (x.1 - r x) (x.1 + r x))
    (fun _ => isOpen_Ioo) hcov
  obtain ⟨t', ht'_sub, ht'_disj, ht'_cov⟩ :=
    vitali_three_finite s (fun x : K => x.1) r (fun x _ => hr_pos x)
  have hK_sub : K ⊆ ⋃ j ∈ t', Ioo (j.1 - 3 * r j) (j.1 + 3 * r j) :=
    hs.trans ht'_cov
  have hmeas_I : ∀ j ∈ t',
      volume (Ioo (j.1 - 3 * r j) (j.1 + 3 * r j)) ≤
        ENNReal.ofReal (3 / t) * ∫⁻ y in Ioo (j.1 - r j) (j.1 + r j), g y := by
    intro j _
    have hrj : 0 < r j := hr_pos j
    have h2rj : 0 < 2 * r j := by positivity
    have hbound : ENNReal.ofReal t * ENNReal.ofReal (2 * r j) ≤
        ∫⁻ y in Ioo (j.1 - r j) (j.1 + r j), g y := by
      calc ENNReal.ofReal t * ENNReal.ofReal (2 * r j)
          ≤ ((ENNReal.ofReal (2 * r j))⁻¹ *
              ∫⁻ y in Ioo (j.1 - r j) (j.1 + r j), g y) * ENNReal.ofReal (2 * r j) := by
            gcongr
            exact (hr_lt j).le
        _ = ∫⁻ y in Ioo (j.1 - r j) (j.1 + r j), g y := by
            rw [mul_comm, ← mul_assoc,
              ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h2rj).ne' ENNReal.ofReal_ne_top,
              one_mul]
    calc volume (Ioo (j.1 - 3 * r j) (j.1 + 3 * r j))
        = ENNReal.ofReal (6 * r j) := by
          rw [Real.volume_Ioo]
          ring_nf
      _ = ENNReal.ofReal (3 / t) * (ENNReal.ofReal t * ENNReal.ofReal (2 * r j)) := by
          rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp [ht.ne']
          ring
      _ ≤ ENNReal.ofReal (3 / t) * ∫⁻ y in Ioo (j.1 - r j) (j.1 + r j), g y := by
          gcongr
  calc volume K
      ≤ volume (⋃ j ∈ t', Ioo (j.1 - 3 * r j) (j.1 + 3 * r j)) := measure_mono hK_sub
    _ ≤ ∑ j ∈ t', volume (Ioo (j.1 - 3 * r j) (j.1 + 3 * r j)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ t', ENNReal.ofReal (3 / t) * ∫⁻ y in Ioo (j.1 - r j) (j.1 + r j), g y :=
        Finset.sum_le_sum hmeas_I
    _ = ENNReal.ofReal (3 / t) * ∑ j ∈ t', ∫⁻ y in Ioo (j.1 - r j) (j.1 + r j), g y :=
        (Finset.mul_sum _ _ _).symm
    _ = ENNReal.ofReal (3 / t) *
          ∫⁻ y in ⋃ j ∈ t', Ioo (j.1 - r j) (j.1 + r j), g y := by
        rw [lintegral_biUnion_finset ht'_disj (fun _ _ => measurableSet_Ioo)]
    _ ≤ ENNReal.ofReal (3 / t) * ∫⁻ y : ℝ, g y := by
        gcongr
        exact Measure.restrict_le_self

-- 3. ENNReal layercake formula and strong-type (p, p) for hlMax

private lemma lintegral_Ioo_rpow_of_pos {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) :
    ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (p - 1)) = ENNReal.ofReal (r ^ p / p) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Real.zero_rpow hp.ne']
  · have hIoc : Ioc (0 : ℝ) r = Ioo (0 : ℝ) r ∪ {r} := by
      ext t
      simp only [mem_Ioc, mem_union, mem_Ioo, mem_singleton_iff]
      constructor
      · rintro ⟨ht0, htr⟩
        rcases htr.eq_or_lt with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨ht0, hlt⟩
      · rintro (⟨ht0, hlt⟩ | rfl)
        · exact ⟨ht0, hlt.le⟩
        · exact ⟨hr_pos, le_rfl⟩
    have hdisj : Disjoint (Ioo (0 : ℝ) r) {r} := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      rw [mem_singleton_iff] at ht2
      linarith [ht1.2]
    have heq : ∫⁻ t in Ioc (0 : ℝ) r, ENNReal.ofReal (t ^ (p - 1)) =
        ∫⁻ t in Ioo (0 : ℝ) r, ENNReal.ofReal (t ^ (p - 1)) := by
      rw [hIoc, lintegral_union (measurableSet_singleton r) hdisj,
        Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure, add_zero]
    rw [← heq]
    have h1 : -1 < p - 1 := by linarith
    have hint : IntervalIntegrable (fun t : ℝ => t ^ (p - 1)) volume 0 r :=
      intervalIntegral.intervalIntegrable_rpow' h1
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 r)] fun t : ℝ => t ^ (p - 1) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
      exact Real.rpow_nonneg ht.1.le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn, ← intervalIntegral.integral_of_le hr,
      integral_rpow (Or.inl h1)]
    simp [Real.zero_rpow hp.ne']

private lemma ennreal_rpow_eq_lintegral (a : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    a ^ p = ENNReal.ofReal p *
      ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | ENNReal.ofReal t < a}.indicator (fun t => ENNReal.ofReal (t ^ (p - 1))) t := by
  by_cases ha : a = ⊤
  · subst ha
    rw [ENNReal.top_rpow_of_pos hp]
    have hinf : ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | ENNReal.ofReal t < (⊤ : ℝ≥0∞)}.indicator
          (fun t => ENNReal.ofReal (t ^ (p - 1))) t = ⊤ := by
      have hind : ∀ t : ℝ, {t : ℝ | ENNReal.ofReal t < (⊤ : ℝ≥0∞)}.indicator
          (fun t => ENNReal.ofReal (t ^ (p - 1))) t = ENNReal.ofReal (t ^ (p - 1)) := by
        intro t
        simp [ENNReal.ofReal_lt_top]
      simp_rw [hind]
      rw [eq_top_iff]
      refine le_of_forall_lt fun b hb => ?_
      have hb_ne_top : b ≠ ⊤ := ne_top_of_lt hb
      let R : ℝ := (max (b.toReal * p + 1) 1) ^ (1 / p)
      have hR_pos : 0 < R := by positivity
      have hsub : Ioo (0 : ℝ) R ⊆ Ioi (0 : ℝ) := fun t ht => ht.1
      have hle : ENNReal.ofReal (R ^ p / p) ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 1)) := by
        rw [← lintegral_Ioo_rpow_of_pos hp hR_pos.le]
        exact lintegral_mono_set hsub
      have hRp : R ^ p / p = max (b.toReal * p + 1) 1 / p := by
        dsimp [R]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
      have hblt : b < ENNReal.ofReal (R ^ p / p) := by
        have hb_eq : b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb_ne_top).symm
        rw [hRp]
        conv_lhs => rw [hb_eq]
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        have hmax : b.toReal * p + 1 ≤ max (b.toReal * p + 1) 1 := le_max_left _ _
        rw [lt_div_iff₀ hp]
        linarith
      exact hblt.trans_le hle
    rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne']
  · let r : ℝ := a.toReal
    have hr : 0 ≤ r := ENNReal.toReal_nonneg
    have ha_eq : a = ENNReal.ofReal r := (ENNReal.ofReal_toReal ha).symm
    have hset : Ioi (0 : ℝ) ∩ {t : ℝ | ENNReal.ofReal t < a} = Ioo 0 r := by
      ext t
      simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Ioo, ha_eq]
      constructor
      · rintro ⟨ht0, htlt⟩
        exact ⟨ht0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0.le).mp htlt⟩
      · rintro ⟨ht0, htr⟩
        exact ⟨ht0, (ENNReal.ofReal_lt_ofReal_iff (ht0.trans htr)).mpr htr⟩
    have hmeas_lt : MeasurableSet {t : ℝ | ENNReal.ofReal t < a} :=
      measurableSet_lt ENNReal.measurable_ofReal measurable_const
    rw [lintegral_indicator hmeas_lt, Measure.restrict_restrict hmeas_lt, Set.inter_comm, hset,
      lintegral_Ioo_rpow_of_pos hp hr, ← ENNReal.ofReal_mul hp.le,
      mul_div_cancel₀ _ hp.ne', ha_eq, ENNReal.ofReal_rpow_of_nonneg hr hp.le]

private lemma lintegral_rpow_eq_layercake {f : ℝ → ℝ≥0∞} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x : ℝ, f x ^ p =
      ENNReal.ofReal p *
        ∫⁻ t in Ioi (0 : ℝ), volume {x : ℝ | ENNReal.ofReal t < f x} * ENNReal.ofReal (t ^ (p - 1)) := by
  simp_rw [ennreal_rpow_eq_lintegral _ hp]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  have hmeas_prod : Measurable (Function.uncurry fun x t : ℝ =>
      {t : ℝ | ENNReal.ofReal t < f x}.indicator (fun t => ENNReal.ofReal (t ^ (p - 1))) t) := by
    have hset : MeasurableSet {q : ℝ × ℝ | ENNReal.ofReal q.2 < f q.1} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hf.comp measurable_fst)
    have hfun : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (q.2 ^ (p - 1))) :=
      ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)
    convert hfun.indicator hset using 1
    ext ⟨x, t⟩
    by_cases h : ENNReal.ofReal t < f x <;> simp [Function.uncurry, h]
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hsetx : MeasurableSet {x : ℝ | ENNReal.ofReal t < f x} :=
    measurableSet_lt measurable_const hf
  have hrew : (fun x : ℝ =>
      {t' : ℝ | ENNReal.ofReal t' < f x}.indicator (fun u => ENNReal.ofReal (u ^ (p - 1))) t) =
      {x : ℝ | ENNReal.ofReal t < f x}.indicator (fun _ => ENNReal.ofReal (t ^ (p - 1))) := by
    ext x
    by_cases h : ENNReal.ofReal t < f x <;> simp [h]
  rw [hrew, lintegral_indicator hsetx, setLIntegral_const, mul_comm]

private lemma hlMax_strong_type {p : ℝ} (hp : 1 < p) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : ℝ, hlMax g x ^ p ≤
      ENNReal.ofReal (6 * p * (2 : ℝ) ^ (p - 1) / (p - 1)) * ∫⁻ x : ℝ, g x ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rw [lintegral_rpow_eq_layercake (measurable_hlMax g) hp0]
  have htail : ∀ t : ℝ, 0 < t →
      volume {x : ℝ | ENNReal.ofReal t < hlMax g x} * ENNReal.ofReal (t ^ (p - 1)) ≤
        ENNReal.ofReal 6 *
          ∫⁻ y : ℝ, {y : ℝ | ENNReal.ofReal (t / 2) < g y}.indicator
            (fun y => g y * ENNReal.ofReal (t ^ (p - 2))) y := by
    intro t ht
    let S : Set ℝ := {y : ℝ | ENNReal.ofReal (t / 2) < g y}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hg
    let g₁ : ℝ → ℝ≥0∞ := S.indicator g
    let g₂ : ℝ → ℝ≥0∞ := Sᶜ.indicator g
    have hg₁_meas : Measurable g₁ := hg.indicator hS
    have hg_eq : g = fun y => g₁ y + g₂ y := by
      ext y
      by_cases hy : y ∈ S <;> simp [g₁, g₂, hy]
    have hg₂_le : ∀ y, g₂ y ≤ ENNReal.ofReal (t / 2) := by
      intro y
      by_cases hy : y ∈ S
      · simp [g₂, hy]
      · simp only [g₂, Set.indicator_of_mem (Set.mem_compl hy)]
        exact le_of_not_gt hy
    have hsub : {x : ℝ | ENNReal.ofReal t < hlMax g x} ⊆
        {x : ℝ | ENNReal.ofReal (t / 2) < hlMax g₁ x} := by
      intro x hx
      change ENNReal.ofReal t < hlMax g x at hx
      change ENNReal.ofReal (t / 2) < hlMax g₁ x
      have hle : hlMax g x ≤ hlMax g₁ x + ENNReal.ofReal (t / 2) := by
        rw [hg_eq]
        exact (hlMax_add_le hg₁_meas x).trans (add_le_add le_rfl (hlMax_le_const hg₂_le x))
      have hhalf : ENNReal.ofReal t = ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      by_contra hnot
      push Not at hnot
      have hle2 : hlMax g x ≤ ENNReal.ofReal t := by
        rw [hhalf]
        exact hle.trans (add_le_add hnot le_rfl)
      exact (not_le_of_gt hx) hle2
    have hweak := hlMax_weak_type_one g₁ (by linarith : 0 < t / 2)
    have h6 : ENNReal.ofReal (3 / (t / 2)) * ENNReal.ofReal (t ^ (p - 1)) =
        ENNReal.ofReal 6 * ENNReal.ofReal (t ^ (p - 2)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      have hpow : t ^ (p - 1) / t = t ^ (p - 2) := by
        conv_rhs => rw [show p - 2 = (p - 1) - 1 by ring, Real.rpow_sub ht, Real.rpow_one]
      calc 3 / (t / 2) * t ^ (p - 1) = 6 * (t ^ (p - 1) / t) := by field_simp [ht.ne']; ring
        _ = 6 * t ^ (p - 2) := by rw [hpow]
    calc volume {x : ℝ | ENNReal.ofReal t < hlMax g x} * ENNReal.ofReal (t ^ (p - 1))
        ≤ volume {x : ℝ | ENNReal.ofReal (t / 2) < hlMax g₁ x} * ENNReal.ofReal (t ^ (p - 1)) := by
          gcongr
      _ ≤ (ENNReal.ofReal (3 / (t / 2)) * ∫⁻ y : ℝ, g₁ y) * ENNReal.ofReal (t ^ (p - 1)) := by
          gcongr
      _ = (ENNReal.ofReal (3 / (t / 2)) * ENNReal.ofReal (t ^ (p - 1))) * ∫⁻ y : ℝ, g₁ y := by
          ring
      _ = ENNReal.ofReal 6 * ((∫⁻ y : ℝ, g₁ y) * ENNReal.ofReal (t ^ (p - 2))) := by
          rw [h6]; ring
      _ = ENNReal.ofReal 6 *
            ∫⁻ y : ℝ, S.indicator (fun y => g y * ENNReal.ofReal (t ^ (p - 2))) y := by
          congr 1
          rw [← lintegral_mul_const _ hg₁_meas]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ S <;> simp [g₁, hy]
  have hmeas_swap : Measurable (Function.uncurry fun t y : ℝ =>
      {y' : ℝ | ENNReal.ofReal (t / 2) < g y'}.indicator
        (fun y' => g y' * ENNReal.ofReal (t ^ (p - 2))) y) := by
    have hset : MeasurableSet {q : ℝ × ℝ | ENNReal.ofReal (q.1 / 2) < g q.2} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_fst.div_const 2))
        (hg.comp measurable_snd)
    have hfun : Measurable (fun q : ℝ × ℝ => g q.2 * ENNReal.ofReal (q.1 ^ (p - 2))) :=
      (hg.comp measurable_snd).mul
        (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _))
    convert hfun.indicator hset using 1
    ext ⟨t, y⟩
    by_cases h : ENNReal.ofReal (t / 2) < g y <;> simp [Function.uncurry, h]
  have hinner : ∀ y : ℝ,
      ∫⁻ t in Ioi (0 : ℝ),
        {y' : ℝ | ENNReal.ofReal (t / 2) < g y'}.indicator
          (fun y' => g y' * ENNReal.ofReal (t ^ (p - 2))) y =
      ENNReal.ofReal ((2 : ℝ) ^ (p - 1) / (p - 1)) * g y ^ p := by
    intro y
    have hrew : ∀ t ∈ Ioi (0 : ℝ),
        {y' : ℝ | ENNReal.ofReal (t / 2) < g y'}.indicator
          (fun y' => g y' * ENNReal.ofReal (t ^ (p - 2))) y =
        g y * {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal 2 * g y}.indicator
          (fun t => ENNReal.ofReal (t ^ ((p - 1) - 1))) t := by
      intro t ht
      have hiff : ENNReal.ofReal (t / 2) < g y ↔ ENNReal.ofReal t < ENNReal.ofReal 2 * g y := by
        have h2pos : (0 : ℝ≥0∞) < ENNReal.ofReal 2 := ENNReal.ofReal_pos.mpr (by norm_num)
        have ht2 : ENNReal.ofReal t = ENNReal.ofReal 2 * ENNReal.ofReal (t / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
        rw [ht2]
        constructor
        · intro h
          exact ENNReal.mul_lt_mul_right h2pos.ne' ENNReal.ofReal_ne_top h
        · intro h
          by_contra hnot
          push Not at hnot
          exact (not_le_of_gt h) (by gcongr)
      have hexp : p - 2 = (p - 1) - 1 := by ring
      by_cases h : ENNReal.ofReal (t / 2) < g y
      · have h' : t ∈ {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal 2 * g y} := hiff.mp h
        have hy_mem : y ∈ {y' : ℝ | ENNReal.ofReal (t / 2) < g y'} := h
        rw [Set.indicator_of_mem hy_mem, Set.indicator_of_mem h', hexp]
      · have h' : t ∉ {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal 2 * g y} := fun h2 => h (hiff.mpr h2)
        have hy_nmem : y ∉ {y' : ℝ | ENNReal.ofReal (t / 2) < g y'} := h
        rw [Set.indicator_of_notMem hy_nmem, Set.indicator_of_notMem h', mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hrew]
    have hmeas_ind : Measurable (fun t : ℝ =>
        {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal 2 * g y}.indicator
          (fun t => ENNReal.ofReal (t ^ ((p - 1) - 1))) t) :=
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator
        (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
    rw [lintegral_const_mul _ hmeas_ind]
    have hpow := ennreal_rpow_eq_lintegral (ENNReal.ofReal 2 * g y) hp1
    have hint_eq : ∫⁻ t in Ioi (0 : ℝ),
        {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal 2 * g y}.indicator
          (fun t => ENNReal.ofReal (t ^ ((p - 1) - 1))) t =
        (ENNReal.ofReal (p - 1))⁻¹ * (ENNReal.ofReal 2 * g y) ^ (p - 1) := by
      rw [hpow, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp1).ne' ENNReal.ofReal_ne_top, one_mul]
    rw [hint_eq, ENNReal.mul_rpow_of_nonneg _ _ hp1.le,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp1.le]
    have hconst : (ENNReal.ofReal (p - 1))⁻¹ * ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) =
        ENNReal.ofReal ((2 : ℝ) ^ (p - 1) / (p - 1)) := by
      rw [← ENNReal.ofReal_inv_of_pos hp1, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hgpow : g y * g y ^ (p - 1) = g y ^ p := by
      conv_lhs => lhs; rw [← ENNReal.rpow_one (g y)]
      rw [← ENNReal.rpow_add_of_nonneg 1 (p - 1) zero_le_one hp1.le]
      congr 1; ring
    calc g y * ((ENNReal.ofReal (p - 1))⁻¹ * (ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * g y ^ (p - 1)))
        = ((ENNReal.ofReal (p - 1))⁻¹ * ENNReal.ofReal ((2 : ℝ) ^ (p - 1))) * (g y * g y ^ (p - 1)) := by
          ring
      _ = ENNReal.ofReal ((2 : ℝ) ^ (p - 1) / (p - 1)) * g y ^ p := by rw [hconst, hgpow]
  calc ENNReal.ofReal p *
          ∫⁻ t in Ioi (0 : ℝ),
            volume {x : ℝ | ENNReal.ofReal t < hlMax g x} * ENNReal.ofReal (t ^ (p - 1))
      ≤ ENNReal.ofReal p *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal 6 *
            ∫⁻ y : ℝ, {y' : ℝ | ENNReal.ofReal (t / 2) < g y'}.indicator
              (fun y' => g y' * ENNReal.ofReal (t ^ (p - 2))) y := by
        exact mul_le_mul_of_nonneg_left
          (setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall htail)) zero_le
    _ = ENNReal.ofReal p * (ENNReal.ofReal 6 *
          ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ,
            {y' : ℝ | ENNReal.ofReal (t / 2) < g y'}.indicator
              (fun y' => g y' * ENNReal.ofReal (t ^ (p - 2))) y) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal p * (ENNReal.ofReal 6 *
          ∫⁻ y : ℝ, ∫⁻ t in Ioi (0 : ℝ),
            {y' : ℝ | ENNReal.ofReal (t / 2) < g y'}.indicator
              (fun y' => g y' * ENNReal.ofReal (t ^ (p - 2))) y) := by
        rw [lintegral_lintegral_swap hmeas_swap.aemeasurable]
    _ = ENNReal.ofReal p * (ENNReal.ofReal 6 *
          ∫⁻ y : ℝ, ENNReal.ofReal ((2 : ℝ) ^ (p - 1) / (p - 1)) * g y ^ p) := by
        simp_rw [hinner]
    _ = ENNReal.ofReal p * (ENNReal.ofReal 6 *
          (ENNReal.ofReal ((2 : ℝ) ^ (p - 1) / (p - 1)) * ∫⁻ y : ℝ, g y ^ p)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (6 * p * (2 : ℝ) ^ (p - 1) / (p - 1)) * ∫⁻ y : ℝ, g y ^ p := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hp0.le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

-- 4. Near and far bounds for Hedberg's inequality

private lemma lintegral_abs_sub_ge_rpow_neg_two (s : ℝ) {R : ℝ} (hR : 0 < R) :
    ∫⁻ t in {t : ℝ | R ≤ |s - t|}, ENNReal.ofReal (|s - t| ^ (-2 : ℝ)) =
      ENNReal.ofReal (2 / R) := by
  have hIoi : ∫⁻ u in Ioi R, ENNReal.ofReal (u ^ (-2 : ℝ)) = ENNReal.ofReal (1 / R) := by
    have hint := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hR
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi R)] fun u : ℝ => u ^ (-2 : ℝ) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      exact Real.rpow_nonneg (hR.trans hu).le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hR]
    congr 1
    have : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [this, Real.rpow_neg_one]
    field_simp [hR.ne']
  have hIci : ∫⁻ u in Ici R, ENNReal.ofReal (u ^ (-2 : ℝ)) = ENNReal.ofReal (1 / R) := by
    have hunion : Ici R = {R} ∪ Ioi R := by
      ext u
      simp only [mem_Ici, mem_union, mem_singleton_iff, mem_Ioi, le_iff_eq_or_lt, eq_comm]
    have hdisjR : Disjoint ({R} : Set ℝ) (Ioi R) := by
      rw [Set.disjoint_left]
      intro u hu1 hu2
      rw [mem_singleton_iff] at hu1
      rw [mem_Ioi] at hu2
      linarith
    rw [hunion, lintegral_union measurableSet_Ioi hdisjR,
      Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure, zero_add, hIoi]
  have hsplit : {t : ℝ | R ≤ |s - t|} = Iic (s - R) ∪ Ici (s + R) := by
    ext t
    simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
    constructor
    · rintro (h | h) <;> [left; right] <;> linarith
    · rintro (h | h) <;> [left; right] <;> linarith
  have hdisj : Disjoint (Iic (s - R)) (Ici (s + R)) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    rw [mem_Iic] at ht1
    rw [mem_Ici] at ht2
    linarith
  rw [hsplit, lintegral_union measurableSet_Ici hdisj]
  have hright : ∫⁻ t in Ici (s + R), ENNReal.ofReal (|s - t| ^ (-2 : ℝ)) =
      ENNReal.ofReal (1 / R) := by
    have hcongr : ∫⁻ t in Ici (s + R), ENNReal.ofReal (|s - t| ^ (-2 : ℝ)) =
        ∫⁻ t in Ici (s + R), ENNReal.ofReal ((t - s) ^ (-2 : ℝ)) := by
      refine setLIntegral_congr_fun measurableSet_Ici fun t ht => ?_
      have hpos : 0 ≤ t - s := by linarith [mem_Ici.mp ht]
      rw [abs_sub_comm, abs_of_nonneg hpos]
    rw [hcongr, ← lintegral_indicator measurableSet_Ici]
    have hshift : ∫⁻ t : ℝ, (Ici (s + R)).indicator (fun t => ENNReal.ofReal ((t - s) ^ (-2 : ℝ))) t =
        ∫⁻ u : ℝ, (Ici R).indicator (fun u => ENNReal.ofReal (u ^ (-2 : ℝ))) u := by
      have h1 := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun u : ℝ => (Ici R).indicator (fun u => ENNReal.ofReal (u ^ (-2 : ℝ))) u) (-s)
      rw [← h1]
      refine lintegral_congr fun t => ?_
      have hiff : t + (-s) ∈ Ici R ↔ t ∈ Ici (s + R) := by
        simp only [mem_Ici]
        constructor <;> intro h <;> linarith
      by_cases ht : t ∈ Ici (s + R)
      · have ht' := hiff.mpr ht
        simp [ht, ht', sub_eq_add_neg]
      · have ht' : t + (-s) ∉ Ici R := fun h => ht (hiff.mp h)
        simp [ht, ht']
    rw [hshift, lintegral_indicator measurableSet_Ici, hIci]
  have hleft : ∫⁻ t in Iic (s - R), ENNReal.ofReal (|s - t| ^ (-2 : ℝ)) =
      ENNReal.ofReal (1 / R) := by
    have hcongr : ∫⁻ t in Iic (s - R), ENNReal.ofReal (|s - t| ^ (-2 : ℝ)) =
        ∫⁻ t in Iic (s - R), ENNReal.ofReal ((s - t) ^ (-2 : ℝ)) := by
      refine setLIntegral_congr_fun measurableSet_Iic fun t ht => ?_
      have hpos : 0 ≤ s - t := by linarith [mem_Iic.mp ht]
      rw [abs_of_nonneg hpos]
    rw [hcongr, ← lintegral_indicator measurableSet_Iic]
    have hshift : ∫⁻ t : ℝ, (Iic (s - R)).indicator (fun t => ENNReal.ofReal ((s - t) ^ (-2 : ℝ))) t =
        ∫⁻ u : ℝ, (Ici R).indicator (fun u => ENNReal.ofReal (u ^ (-2 : ℝ))) u := by
      have hneg := lintegral_sub_left_eq_self (μ := (volume : Measure ℝ))
        (fun u : ℝ => (Ici R).indicator (fun u => ENNReal.ofReal (u ^ (-2 : ℝ))) u) s
      rw [← hneg]
      refine lintegral_congr fun t => ?_
      have hiff : s - t ∈ Ici R ↔ t ∈ Iic (s - R) := by
        simp only [mem_Ici, mem_Iic]
        constructor <;> intro h <;> linarith
      by_cases ht : t ∈ Iic (s - R)
      · have ht' := hiff.mpr ht
        simp [ht, ht']
      · have ht' : s - t ∉ Ici R := fun h => ht (hiff.mp h)
        simp [ht, ht']
    rw [hshift, lintegral_indicator measurableSet_Ici, hIci]
  rw [hleft, hright, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private lemma riesz_near_bound {α R : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (g : ℝ → ℝ≥0∞) (s : ℝ) :
    ∫⁻ t in {t : ℝ | |s - t| < R}, ENNReal.ofReal (|s - t| ^ (-α)) * g t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 + α) / (1 - (2 : ℝ) ^ (-(1 - α)))) *
        ENNReal.ofReal (R ^ (1 - α)) * hlMax g s := by
  let A : ℕ → Set ℝ := fun k => {t : ℝ | R / (2 : ℝ) ^ (k + 1) ≤ |s - t| ∧ |s - t| < R / (2 : ℝ) ^ k}
  have hcov : {t : ℝ | |s - t| < R} ⊆ {s} ∪ ⋃ k : ℕ, A k := by
    intro t ht
    by_cases hts : t = s
    · exact Or.inl hts
    · right
      have hpos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hts))
      have hex : ∃ m : ℕ, R / (2 : ℝ) ^ (m + 1) ≤ |s - t| := by
        obtain ⟨m, hm⟩ := exists_nat_gt (R / |s - t|)
        refine ⟨m, ?_⟩
        have h2m : (m : ℝ) < (2 : ℝ) ^ (m + 1) := by
          have : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
          have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
            rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
          linarith
        rw [div_le_iff₀ (by positivity)]
        have h1 : R < (m : ℝ) * |s - t| := (div_lt_iff₀ hpos).mp hm
        nlinarith
      classical
      let k := Nat.find hex
      have hk_lo : R / (2 : ℝ) ^ (k + 1) ≤ |s - t| := Nat.find_spec hex
      have hk_hi : |s - t| < R / (2 : ℝ) ^ k := by
        cases hk : k with
        | zero => simpa using ht
        | succ m =>
          have hlt : m < k := by omega
          have hnot := Nat.find_min hex hlt
          push Not at hnot
          exact hnot
      exact Set.mem_iUnion.mpr ⟨k, hk_lo, hk_hi⟩
  have hshell : ∀ k : ℕ,
      ∫⁻ t in A k, ENNReal.ofReal (|s - t| ^ (-α)) * g t ≤
        ENNReal.ofReal ((2 : ℝ) ^ (1 + α) * R ^ (1 - α)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-(1 - α)))) ^ k * hlMax g s := by
    intro k
    let r : ℝ := R / (2 : ℝ) ^ k
    have hr : 0 < r := by positivity
    have hA_sub : A k ⊆ Ioo (s - r) (s + r) := by
      intro t ht
      have habs : |s - t| < r := ht.2
      have h1 := abs_lt.mp habs
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    have hker : ∀ t ∈ A k,
        ENNReal.ofReal (|s - t| ^ (-α)) * g t ≤
          ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-α)) * g t := by
      intro t ht
      have hle : |s - t| ^ (-α) ≤ (R / (2 : ℝ) ^ (k + 1)) ^ (-α) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) α)
          (Real.rpow_le_rpow (by positivity) ht.1 hα0.le)
      gcongr
    have hprod_eq : (R / (2 : ℝ) ^ (k + 1)) ^ (-α) * (2 * r) =
        (2 : ℝ) ^ (1 + α) * R ^ (1 - α) * ((2 : ℝ) ^ (-(1 - α))) ^ k := by
      dsimp [r]
      have h2pos : (0 : ℝ) < 2 := by norm_num
      have hpow1 : (R / (2 : ℝ) ^ (k + 1)) ^ (-α) =
          R ^ (-α) * (2 : ℝ) ^ (((k : ℝ) + 1) * α) := by
        rw [Real.div_rpow hR.le (by positivity), div_eq_mul_inv,
          ← Real.rpow_neg (by positivity), neg_neg, ← Real.rpow_natCast (2 : ℝ) (k + 1),
          ← Real.rpow_mul h2pos.le]
        push_cast; rfl
      have hpow2 : (2 : ℝ) * (R / (2 : ℝ) ^ k) = R * (2 : ℝ) ^ ((1 : ℝ) - (k : ℝ)) := by
        rw [mul_div_assoc', mul_comm (2 : ℝ) R, mul_div_assoc,
          ← Real.rpow_natCast (2 : ℝ) k, Real.rpow_sub h2pos, Real.rpow_one]
      have hpow3 : ((2 : ℝ) ^ (-(1 - α))) ^ k = (2 : ℝ) ^ ((k : ℝ) * (α - 1)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 - α))) k, ← Real.rpow_mul h2pos.le]
        congr 1; ring
      rw [hpow1, hpow2, hpow3]
      have hR_comb : R ^ (-α) * R = R ^ (1 - α) := by
        conv_lhs => rhs; rw [← Real.rpow_one R]
        rw [← Real.rpow_add hR]
        congr 1; ring
      have h2_comb : (2 : ℝ) ^ (((k : ℝ) + 1) * α) * (2 : ℝ) ^ ((1 : ℝ) - (k : ℝ)) =
          (2 : ℝ) ^ (1 + α) * (2 : ℝ) ^ ((k : ℝ) * (α - 1)) := by
        rw [← Real.rpow_add h2pos, ← Real.rpow_add h2pos]
        congr 1; ring
      calc R ^ (-α) * (2 : ℝ) ^ (((k : ℝ) + 1) * α) * (R * (2 : ℝ) ^ ((1 : ℝ) - (k : ℝ)))
          = (R ^ (-α) * R) * ((2 : ℝ) ^ (((k : ℝ) + 1) * α) * (2 : ℝ) ^ ((1 : ℝ) - (k : ℝ))) := by
            ring
        _ = R ^ (1 - α) * ((2 : ℝ) ^ (1 + α) * (2 : ℝ) ^ ((k : ℝ) * (α - 1))) := by
            rw [hR_comb, h2_comb]
        _ = (2 : ℝ) ^ (1 + α) * R ^ (1 - α) * (2 : ℝ) ^ ((k : ℝ) * (α - 1)) := by ring
    calc ∫⁻ t in A k, ENNReal.ofReal (|s - t| ^ (-α)) * g t
        ≤ ∫⁻ t in A k, ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-α)) * g t :=
          setLIntegral_mono' (measurableSet_le measurable_const
            (measurable_const.sub measurable_id).abs |>.inter
            (measurableSet_lt (measurable_const.sub measurable_id).abs measurable_const)) hker
      _ = ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-α)) * ∫⁻ t in A k, g t :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-α)) * ∫⁻ t in Ioo (s - r) (s + r), g t := by
          gcongr
      _ ≤ ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-α)) * (ENNReal.ofReal (2 * r) * hlMax g s) := by
          gcongr
          exact lintegral_Ioo_le_hlMax g s hr
      _ = ENNReal.ofReal ((R / (2 : ℝ) ^ (k + 1)) ^ (-α) * (2 * r)) * hlMax g s := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((2 : ℝ) ^ (1 + α) * R ^ (1 - α)) *
            (ENNReal.ofReal ((2 : ℝ) ^ (-(1 - α)))) ^ k * hlMax g s := by
          rw [hprod_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
  have hgeom : ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-(1 - α)))) ^ k =
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(1 - α)))⁻¹) := by
    rw [ENNReal.tsum_geometric]
    have hlt1 : (2 : ℝ) ^ (-(1 - α)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity),
      ← ENNReal.ofReal_inv_of_pos (by linarith)]
  calc ∫⁻ t in {t : ℝ | |s - t| < R}, ENNReal.ofReal (|s - t| ^ (-α)) * g t
      ≤ ∫⁻ t in ({s} ∪ ⋃ k : ℕ, A k), ENNReal.ofReal (|s - t| ^ (-α)) * g t :=
        lintegral_mono_set hcov
    _ ≤ (∫⁻ t in {s}, ENNReal.ofReal (|s - t| ^ (-α)) * g t) +
          ∫⁻ t in ⋃ k : ℕ, A k, ENNReal.ofReal (|s - t| ^ (-α)) * g t :=
        lintegral_union_le _ _ _
    _ = ∫⁻ t in ⋃ k : ℕ, A k, ENNReal.ofReal (|s - t| ^ (-α)) * g t := by
        simp
    _ ≤ ∑' k : ℕ, ∫⁻ t in A k, ENNReal.ofReal (|s - t| ^ (-α)) * g t :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (1 + α) * R ^ (1 - α)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-(1 - α)))) ^ k * hlMax g s) :=
        ENNReal.tsum_le_tsum hshell
    _ = (ENNReal.ofReal ((2 : ℝ) ^ (1 + α) * R ^ (1 - α)) *
          ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-(1 - α)))) ^ k) * hlMax g s := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 + α) / (1 - (2 : ℝ) ^ (-(1 - α)))) *
          ENNReal.ofReal (R ^ (1 - α)) * hlMax g s := by
        rw [hgeom, ENNReal.ofReal_mul (by positivity)]
        have h1 : ENNReal.ofReal ((2 : ℝ) ^ (1 + α)) * ENNReal.ofReal (R ^ (1 - α)) *
            ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(1 - α)))⁻¹) =
            ENNReal.ofReal ((2 : ℝ) ^ (1 + α) / (1 - (2 : ℝ) ^ (-(1 - α)))) *
              ENNReal.ofReal (R ^ (1 - α)) := by
          rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
        rw [h1]

private lemma riesz_far_bound {p q α R : ℝ} (hpq : q.HolderConjugate p)
    (hαq : α * q = 2) (hR : 0 < R) {g : ℝ → ℝ≥0∞} (hg : Measurable g) (s : ℝ) :
    ∫⁻ t in {t : ℝ | R ≤ |s - t|}, ENNReal.ofReal (|s - t| ^ (-α)) * g t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 / q)) * ENNReal.ofReal (R ^ (-(1 / q))) *
        (∫⁻ t : ℝ, g t ^ p) ^ (1 / p) := by
  let S : Set ℝ := {t : ℝ | R ≤ |s - t|}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (measurable_const.sub measurable_id).abs
  have hker_meas : Measurable (fun t : ℝ => ENNReal.ofReal (|s - t| ^ (-α))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).abs.pow_const _)
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) hpq
    hker_meas.aemeasurable hg.aemeasurable
  have hker_eq : ∫⁻ t in S, ENNReal.ofReal (|s - t| ^ (-α)) ^ q = ENNReal.ofReal (2 / R) := by
    have hcongr : ∫⁻ t in S, ENNReal.ofReal (|s - t| ^ (-α)) ^ q =
        ∫⁻ t in S, ENNReal.ofReal (|s - t| ^ (-2 : ℝ)) := by
      refine setLIntegral_congr_fun hS fun t ht => ?_
      have hpos : 0 < |s - t| := hR.trans_le ht
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hpq.nonneg,
        ← Real.rpow_mul hpos.le, neg_mul, hαq]
    rw [hcongr, lintegral_abs_sub_ge_rpow_neg_two s hR]
  have hq_pos : 0 < q := hpq.pos
  have hpow2R : (ENNReal.ofReal (2 / R)) ^ (1 / q) =
      ENNReal.ofReal ((2 : ℝ) ^ (1 / q)) * ENNReal.ofReal (R ^ (-(1 / q))) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.div_rpow (by norm_num) hR.le, div_eq_mul_inv,
      ← Real.rpow_neg hR.le, ENNReal.ofReal_mul (by positivity)]
  calc ∫⁻ t in S, ENNReal.ofReal (|s - t| ^ (-α)) * g t
      ≤ (∫⁻ t in S, ENNReal.ofReal (|s - t| ^ (-α)) ^ q) ^ (1 / q) *
          (∫⁻ t in S, g t ^ p) ^ (1 / p) := hholder
    _ = ENNReal.ofReal ((2 : ℝ) ^ (1 / q)) * ENNReal.ofReal (R ^ (-(1 / q))) *
          (∫⁻ t in S, g t ^ p) ^ (1 / p) := by rw [hker_eq, hpow2R]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / q)) * ENNReal.ofReal (R ^ (-(1 / q))) *
          (∫⁻ t : ℝ, g t ^ p) ^ (1 / p) := by
        have hp_pos : 0 < p := hpq.symm.pos
        gcongr
        exact Measure.restrict_le_self

private lemma hedberg_pointwise {p q α : ℝ} (hpq : q.HolderConjugate p)
    (hα0 : 0 < α) (hα1 : α < 1) (hαq : α * q = 2) (hrel : p * (1 - α) = 1 - p / q)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (hN0 : (∫⁻ t : ℝ, g t ^ p) ^ (1 / p) ≠ 0) (hNt : (∫⁻ t : ℝ, g t ^ p) ^ (1 / p) ≠ ⊤)
    (s : ℝ) :
    ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 + α) / (1 - (2 : ℝ) ^ (-(1 - α))) + (2 : ℝ) ^ (1 / q)) *
        ((∫⁻ t : ℝ, g t ^ p) ^ (1 / p)) ^ (1 - p / q) * (hlMax g s) ^ (p / q) := by
  let N : ℝ≥0∞ := (∫⁻ t : ℝ, g t ^ p) ^ (1 / p)
  let C₁ : ℝ := (2 : ℝ) ^ (1 + α) / (1 - (2 : ℝ) ^ (-(1 - α)))
  let C₂ : ℝ := (2 : ℝ) ^ (1 / q)
  have hC1_pos : 0 < C₁ := by
    have hlt1 : (2 : ℝ) ^ (-(1 - α)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact div_pos (by positivity) (by linarith)
  have hC2_pos : 0 < C₂ := by positivity
  have hp_pos : 0 < p := hpq.symm.pos
  have hq_pos : 0 < q := hpq.pos
  have hpq_pos : 0 < p / q := div_pos hp_pos hq_pos
  have h1mpq : 0 ≤ 1 - p / q := by rw [← hrel]; exact mul_nonneg hp_pos.le (by linarith)
  by_cases hM_top : hlMax g s = ⊤
  · rw [hM_top, ENNReal.top_rpow_of_pos hpq_pos]
    have hne : ENNReal.ofReal (C₁ + C₂) * N ^ (1 - p / q) ≠ 0 := by
      refine (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne' ?_).ne'
      exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hN0) h1mpq).ne'
    rw [ENNReal.mul_top hne]
    exact le_top
  · by_cases hM_zero : hlMax g s = 0
    · have hint_zero : ∫⁻ t : ℝ, g t = 0 := by
        have huniv : (Set.univ : Set ℝ) ⊆ ⋃ k : ℕ, Ioo (s - (k + 1 : ℝ)) (s + (k + 1 : ℝ)) := by
          intro t _
          obtain ⟨k, hk⟩ := exists_nat_gt |t - s|
          refine Set.mem_iUnion.mpr ⟨k, ?_⟩
          have h1 := abs_lt.mp (hk.trans (by linarith : (k : ℝ) < k + 1))
          exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
        have hle : ∫⁻ t : ℝ, g t ≤ 0 := calc
          ∫⁻ t : ℝ, g t = ∫⁻ t in Set.univ, g t := by rw [Measure.restrict_univ]
          _ ≤ ∫⁻ t in ⋃ k : ℕ, Ioo (s - (k + 1 : ℝ)) (s + (k + 1 : ℝ)), g t :=
              lintegral_mono_set huniv
          _ ≤ ∑' k : ℕ, ∫⁻ t in Ioo (s - (k + 1 : ℝ)) (s + (k + 1 : ℝ)), g t :=
              lintegral_iUnion_le _ _
          _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * ((k : ℝ) + 1)) * hlMax g s :=
              ENNReal.tsum_le_tsum fun k => lintegral_Ioo_le_hlMax g s (by positivity)
          _ = 0 := by simp [hM_zero]
        exact le_antisymm hle zero_le
      have hae0 : g =ᵐ[volume] 0 := (lintegral_eq_zero_iff hg).mp hint_zero
      have hlhs0 : ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t = 0 := by
        rw [← lintegral_zero_fun (α := ℝ) (μ := volume)]
        refine lintegral_congr_ae ?_
        filter_upwards [hae0] with t ht
        simp [ht]
      rw [hlhs0]
      exact zero_le
    · have hN_pos : 0 < N.toReal := ENNReal.toReal_pos hN0 hNt
      have hM_pos : 0 < (hlMax g s).toReal := ENNReal.toReal_pos hM_zero hM_top
      have hNt' : N ≠ ⊤ := hNt
      let R : ℝ := (N.toReal / (hlMax g s).toReal) ^ p
      have hR : 0 < R := by positivity
      have hsplit : ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t =
          (∫⁻ t in {t : ℝ | |s - t| < R}, ENNReal.ofReal (|s - t| ^ (-α)) * g t) +
          (∫⁻ t in {t : ℝ | R ≤ |s - t|}, ENNReal.ofReal (|s - t| ^ (-α)) * g t) := by
        have hmeas_lt : MeasurableSet {t : ℝ | |s - t| < R} :=
          measurableSet_lt (measurable_const.sub measurable_id).abs measurable_const
        have hcompl : {t : ℝ | |s - t| < R}ᶜ = {t : ℝ | R ≤ |s - t|} := by
          ext t; simp
        rw [← hcompl, lintegral_add_compl _ hmeas_lt]
      have hterm1 : ENNReal.ofReal (R ^ (1 - α)) * hlMax g s =
          N ^ (1 - p / q) * (hlMax g s) ^ (p / q) := by
        rw [← ENNReal.ofReal_toReal hNt', ← ENNReal.ofReal_toReal hM_top,
          ENNReal.ofReal_rpow_of_nonneg hN_pos.le h1mpq,
          ENNReal.ofReal_rpow_of_nonneg hM_pos.le hpq_pos.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [R]
        rw [← Real.rpow_mul (by positivity), Real.div_rpow hN_pos.le hM_pos.le,
          div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hM_pos.le]
        have hMpow : (hlMax g s).toReal ^ (-(p * (1 - α))) * (hlMax g s).toReal =
            (hlMax g s).toReal ^ (p / q) := by
          conv_lhs => rhs; rw [← Real.rpow_one (hlMax g s).toReal]
          rw [← Real.rpow_add hM_pos]
          congr 1; linarith
        rw [hMpow, hrel]
      have hterm2 : ENNReal.ofReal (R ^ (-(1 / q))) * N =
          N ^ (1 - p / q) * (hlMax g s) ^ (p / q) := by
        rw [← ENNReal.ofReal_toReal hNt', ← ENNReal.ofReal_toReal hM_top,
          ENNReal.ofReal_rpow_of_nonneg hN_pos.le h1mpq,
          ENNReal.ofReal_rpow_of_nonneg hM_pos.le hpq_pos.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [R]
        rw [← Real.rpow_mul (by positivity), Real.div_rpow hN_pos.le hM_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg hM_pos.le]
        have hexp1 : p * -(1 / q) = -(p / q) := by ring
        have hexp2 : -(p * -(1 / q)) = p / q := by ring
        rw [hexp2, hexp1, mul_right_comm]
        have hNpow : N.toReal ^ (-(p / q)) * N.toReal = N.toReal ^ (1 - p / q) := by
          conv_lhs => rhs; rw [← Real.rpow_one N.toReal]
          rw [← Real.rpow_add hN_pos]
          congr 1; ring
        rw [hNpow]
      calc ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t
          = (∫⁻ t in {t : ℝ | |s - t| < R}, ENNReal.ofReal (|s - t| ^ (-α)) * g t) +
            (∫⁻ t in {t : ℝ | R ≤ |s - t|}, ENNReal.ofReal (|s - t| ^ (-α)) * g t) := hsplit
        _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal (R ^ (1 - α)) * hlMax g s +
            ENNReal.ofReal C₂ * ENNReal.ofReal (R ^ (-(1 / q))) * N :=
            add_le_add (riesz_near_bound hα0 hα1 hR g s) (riesz_far_bound hpq hαq hR hg s)
        _ = ENNReal.ofReal C₁ * (N ^ (1 - p / q) * (hlMax g s) ^ (p / q)) +
            ENNReal.ofReal C₂ * (N ^ (1 - p / q) * (hlMax g s) ^ (p / q)) := by
            rw [mul_assoc, hterm1, mul_assoc, hterm2]
        _ = (ENNReal.ofReal C₁ + ENNReal.ofReal C₂) * (N ^ (1 - p / q) * (hlMax g s) ^ (p / q)) :=
            (add_mul _ _ _).symm
        _ = ENNReal.ofReal (C₁ + C₂) * N ^ (1 - p / q) * (hlMax g s) ^ (p / q) := by
            rw [← ENNReal.ofReal_add hC1_pos.le hC2_pos.le, mul_assoc]

end OMA.P_mo_294500_R1_H4_R1_H2_R1_H3

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1_H2_R1.H3 := by
  intro n hn
  dsimp only
  let p : ℝ := (2 * ((n : ℝ) + 1)) / ((n : ℝ) + 3)
  let α : ℝ := ((n : ℝ) - 1) / ((n : ℝ) + 1)
  let q : ℝ := (2 * ((n : ℝ) + 1)) / ((n : ℝ) - 1)
  have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp_gt1 : 1 < p := by
    dsimp [p]; rw [one_lt_div (by linarith)]; linarith
  have hp_pos : 0 < p := by linarith
  have hq_gt1 : 1 < q := by
    dsimp [q]; rw [one_lt_div (by linarith)]; linarith
  have hq_pos : 0 < q := by linarith
  have hα0 : 0 < α := by dsimp [α]; exact div_pos (by linarith) (by linarith)
  have hα1 : α < 1 := by dsimp [α]; rw [div_lt_one (by linarith)]; linarith
  have hpq : q.HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq_gt1, ?_⟩
    dsimp [p, q]
    field_simp
    ring
  have hαq : α * q = 2 := by
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hn1' : (n : ℝ) + 1 ≠ 0 := by linarith
    dsimp [α, q]
    field_simp [hn1, hn1']
  have hrel : p * (1 - α) = 1 - p / q := by
    dsimp [p, q, α]; field_simp; ring
  let C₁ : ℝ := (2 : ℝ) ^ (1 + α) / (1 - (2 : ℝ) ^ (-(1 - α)))
  let C₂ : ℝ := (2 : ℝ) ^ (1 / q)
  let C_hl : ℝ := 6 * p * (2 : ℝ) ^ (p - 1) / (p - 1)
  let C : ℝ := (C₁ + C₂) * C_hl ^ (1 / q)
  have hC1_pos : 0 < C₁ := by
    have hlt1 : (2 : ℝ) ^ (-(1 - α)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact div_pos (by positivity) (by linarith)
  have hC2_pos : 0 < C₂ := by positivity
  have hChl_pos : 0 < C_hl := by
    dsimp [C_hl]
    exact div_pos (by positivity) (by linarith)
  have hC_pos : 0 < C := mul_pos (by linarith) (by positivity)
  refine ⟨C, hC_pos, fun g hg => ?_⟩
  let N : ℝ≥0∞ := (∫⁻ t : ℝ, g t ^ p) ^ (1 / p)
  have h2p : N ^ (2 : ℝ) = (∫⁻ t : ℝ, g t ^ p) ^ (2 / p) := by
    dsimp [N]
    rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
  by_cases hN0 : N = 0
  · have hgp0 : ∫⁻ t : ℝ, g t ^ p = 0 := by
      by_contra hne
      have hpos : 0 < ∫⁻ t : ℝ, g t ^ p := pos_iff_ne_zero.mpr hne
      exact (ENNReal.rpow_pos_of_nonneg hpos (by positivity)).ne' hN0
    have hae0 : g =ᵐ[volume] 0 := ENNReal.ae_eq_zero_of_lintegral_rpow_eq_zero hp_pos.le hg.aemeasurable hgp0
    have hlhs0 : ∫⁻ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t * g s = 0 := by
      have hinner0 : ∀ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t * g s = 0 := by
        intro s
        rw [← lintegral_zero_fun (α := ℝ) (μ := volume)]
        refine lintegral_congr_ae ?_
        filter_upwards [hae0] with t ht
        simp [ht]
      simp [hinner0]
    rw [hlhs0]
    exact zero_le
  by_cases hNt : N = ⊤
  · have htop : (∫⁻ t : ℝ, g t ^ p) ^ (2 / p) = ⊤ := by
      rw [← h2p, hNt, ENNReal.top_rpow_of_pos (by norm_num)]
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top
  let I : ℝ → ℝ≥0∞ := fun s => ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t
  have hI_meas : Measurable I := by
    have hprod : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (|z.1 - z.2| ^ (-α)) * g z.2) :=
      (ENNReal.measurable_ofReal.comp ((measurable_fst.sub measurable_snd).abs.pow_const _)).mul
        (hg.comp measurable_snd)
    exact hprod.lintegral_prod_right'
  have hlhs_eq : ∫⁻ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t * g s =
      ∫⁻ s : ℝ, I s * g s := by
    refine lintegral_congr fun s => ?_
    have hmeas_t : Measurable (fun t : ℝ => ENNReal.ofReal (|s - t| ^ (-α)) * g t) :=
      (ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).abs.pow_const _)).mul hg
    exact lintegral_mul_const (g s) hmeas_t
  have hI_q : ∫⁻ s : ℝ, I s ^ q ≤
      ENNReal.ofReal ((C₁ + C₂) ^ q * C_hl) * N ^ q := by
    have hpt : ∀ s : ℝ, I s ^ q ≤
        ENNReal.ofReal ((C₁ + C₂) ^ q) * N ^ (q - p) *
          (OMA.P_mo_294500_R1_H4_R1_H2_R1_H3.hlMax g s) ^ p := by
      intro s
      have hhed := OMA.P_mo_294500_R1_H4_R1_H2_R1_H3.hedberg_pointwise hpq hα0 hα1 hαq hrel hg hN0 hNt s
      calc I s ^ q
          ≤ (ENNReal.ofReal (C₁ + C₂) * N ^ (1 - p / q) *
              (OMA.P_mo_294500_R1_H4_R1_H2_R1_H3.hlMax g s) ^ (p / q)) ^ q :=
            ENNReal.rpow_le_rpow hhed hq_pos.le
        _ = (ENNReal.ofReal (C₁ + C₂)) ^ q * (N ^ (1 - p / q)) ^ q *
              ((OMA.P_mo_294500_R1_H4_R1_H2_R1_H3.hlMax g s) ^ (p / q)) ^ q := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
        _ = ENNReal.ofReal ((C₁ + C₂) ^ q) * N ^ (q - p) *
              (OMA.P_mo_294500_R1_H4_R1_H2_R1_H3.hlMax g s) ^ p := by
            have h1 : (N ^ (1 - p / q)) ^ q = N ^ (q - p) := by
              rw [← ENNReal.rpow_mul, show (1 - p / q) * q = q - p by field_simp [hq_pos.ne']]
            have h2 : ((OMA.P_mo_294500_R1_H4_R1_H2_R1_H3.hlMax g s) ^ (p / q)) ^ q =
                (OMA.P_mo_294500_R1_H4_R1_H2_R1_H3.hlMax g s) ^ p := by
              rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hq_pos.ne']
            rw [ENNReal.ofReal_rpow_of_nonneg (by linarith) hq_pos.le, h1, h2]
    have hq_ge_p : p ≤ q := by
      dsimp [p, q]
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    have hNp : ∫⁻ t : ℝ, g t ^ p = N ^ p := by
      dsimp [N]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    have hNpow : N ^ (q - p) * N ^ p = N ^ q := by
      rw [← ENNReal.rpow_add_of_nonneg (q - p) p (by linarith) hp_pos.le, sub_add_cancel]
    calc ∫⁻ s : ℝ, I s ^ q
        ≤ ∫⁻ s : ℝ, ENNReal.ofReal ((C₁ + C₂) ^ q) * N ^ (q - p) *
            (OMA.P_mo_294500_R1_H4_R1_H2_R1_H3.hlMax g s) ^ p := lintegral_mono hpt
      _ = ENNReal.ofReal ((C₁ + C₂) ^ q) * N ^ (q - p) *
            ∫⁻ s : ℝ, (OMA.P_mo_294500_R1_H4_R1_H2_R1_H3.hlMax g s) ^ p := by
          have hne : ENNReal.ofReal ((C₁ + C₂) ^ q) * N ^ (q - p) ≠ ⊤ :=
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (ENNReal.rpow_ne_top_of_nonneg (by linarith) hNt)
          exact lintegral_const_mul' _ _ hne
      _ ≤ ENNReal.ofReal ((C₁ + C₂) ^ q) * N ^ (q - p) *
            (ENNReal.ofReal C_hl * ∫⁻ t : ℝ, g t ^ p) := by
          gcongr
          exact OMA.P_mo_294500_R1_H4_R1_H2_R1_H3.hlMax_strong_type hp_gt1 hg
      _ = (ENNReal.ofReal ((C₁ + C₂) ^ q) * ENNReal.ofReal C_hl) * (N ^ (q - p) * N ^ p) := by
          rw [hNp]; ring
      _ = ENNReal.ofReal ((C₁ + C₂) ^ q * C_hl) * N ^ q := by
          rw [← ENNReal.ofReal_mul (by positivity), hNpow]
  have hI_Lq : (∫⁻ s : ℝ, I s ^ q) ^ (1 / q) ≤ ENNReal.ofReal C * N := by
    calc (∫⁻ s : ℝ, I s ^ q) ^ (1 / q)
        ≤ (ENNReal.ofReal ((C₁ + C₂) ^ q * C_hl) * N ^ q) ^ (1 / q) :=
          ENNReal.rpow_le_rpow hI_q (by positivity)
      _ = (ENNReal.ofReal ((C₁ + C₂) ^ q * C_hl)) ^ (1 / q) * (N ^ q) ^ (1 / q) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal C * N := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            Real.mul_rpow (by positivity) hChl_pos.le,
            ← Real.rpow_mul (by linarith), mul_one_div_cancel hq_pos.ne', Real.rpow_one,
            ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
  calc ∫⁻ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t * g s
      = ∫⁻ s : ℝ, (I * g) s := hlhs_eq
    _ ≤ (∫⁻ s : ℝ, I s ^ q) ^ (1 / q) * (∫⁻ s : ℝ, g s ^ p) ^ (1 / p) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hI_meas.aemeasurable hg.aemeasurable
    _ ≤ (ENNReal.ofReal C * N) * N := by gcongr
    _ = ENNReal.ofReal C * N ^ (2 : ℝ) := by
        rw [mul_assoc, ENNReal.rpow_two, sq]
    _ = ENNReal.ofReal C * (∫⁻ t : ℝ, g t ^ p) ^ (2 / p) := by rw [h2p]
