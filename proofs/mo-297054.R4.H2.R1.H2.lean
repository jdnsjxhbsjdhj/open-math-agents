import OMAReductions.R_mo_297054_R4_H2_R1

/-!
Adapted under the MIT License from Mira-Cult/math, "Lean proof of the Krzyż coefficient conjecture"
(https://github.com/Mira-Cult/math/tree/85b63806bb4c38a7615f8bb7b33cc95835236d92/notes/analysis/krzyz/lean).
Original MIT License notice:
  Copyright (c) 2026 Mira and the respective contributors
  Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
  associated documentation files (the "Software"), to deal in the Software without restriction, including
  without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
  following conditions: The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.
Statement mo-297054 credited to @Dugongue.
This closed 5-file atomic reduction tree partitions the 150-module formal proof of Krzyż's conjecture
into 2 reductions and 3 leaf proofs (each <= 420 KB).
-/

-- === MOD 117: Krzyz.AverageCorrection ===
noncomputable section
open Set MeasureTheory Real Filter
open Krzyz.Profile (R R_pos)
namespace Krzyz.Average.Test
variable {F ψ L : ℝ → ℝ} {l r x : ℝ}
private theorem periodic_bound {f : ℝ → ℝ} (hp : Function.Periodic f (2 * π))
    (hc : Continuous f) : ∃ M : ℝ, ∀ t, |f t| ≤ M := by
  obtain ⟨v, _, hv⟩ := (hp.compact_of_continuous two_pi_pos.ne' hc).exists_isMaxOn
    (range_nonempty f) continuous_abs.continuousOn
  exact ⟨|v|, fun t => hv (mem_range_self t)⟩
variable (h : Test F ψ L)
include h
theorem cont_F : Continuous F := by
  rw [show F = fun x => ψ x - cos x from funext h.eq]
  exact h.cont.sub continuous_cos
theorem period_F : Function.Periodic F (2 * π) := by
  intro t
  rw [h.eq, h.eq, h.period t, cos_add_two_pi]
theorem even_F : Function.Even F := by
  intro t
  rw [h.eq, h.eq, h.even t, cos_neg]
theorem central_pos (hx : x ∈ Ioo (-R) R) : 0 < ψ x :=
  (h.active x).mpr ⟨0, by simpa using hx⟩
theorem psi_sub_central_nonneg (x : ℝ) : 0 ≤ ψ x - central ψ x := by
  by_cases hx : x ∈ Ioo (-R) R
  · simp [central, hx]
  · simpa [central, hx] using h.nonneg x
private theorem integrable_central (hx : x ∈ Ioo l r) :
    IntegrableOn (fun t => density l r x t * central ψ t) (outside l r) := by
  obtain ⟨M, hM⟩ := periodic_bound h.period h.cont
  have hi := Regularity.integrable_mul (primitive_mass hx).2 h.cont hM
  have heq : (fun t => density l r x t * central ψ t) =
      (Ioo (-R) R).indicator (fun t => density l r x t * ψ t) := by
    funext t
    exact (indicator_mul_right _ (density l r x) ψ).symm
  rw [heq]
  exact hi.indicator measurableSet_Ioo
theorem correction_eq (hx : x ∈ Ioo l r) :
    correction F ψ l r x = ψ x - central ψ x + H l r (central ψ) x +
      W l r x / π * ∫ t in Ioo l r, diff L l r x t := by
  obtain ⟨M, hM⟩ := periodic_bound h.period_F h.cont_F
  have hi := Regularity.integrable_mul (primitive_mass hx).2 h.cont_F hM
  have hs : H l r (fun t => F t + central ψ t) x = H l r F x + H l r (central ψ) x := by
    simp only [H, if_pos hx, mul_add]
    exact integral_add hi (h.integrable_central hx)
  rw [← (h.formula hx).2, hs, correction]
  ring
private theorem ae_central_nonneg (hx : x ∈ Ioo l r) :
    0 ≤ᵐ[volume.restrict (outside l r)] (fun t => density l r x t * central ψ t) := by
  filter_upwards [Regularity.ae_exterior] with t ht
  apply mul_nonneg (Regularity.positive hx ht).le
  by_cases ht' : t ∈ Ioo (-R) R
  · simpa [central, ht'] using h.nonneg t
  · simp [central, ht']
theorem H_central_nonneg (hx : x ∈ Ioo l r) : 0 ≤ H l r (central ψ) x := by
  rw [H, if_pos hx]
  exact integral_nonneg_of_ae (h.ae_central_nonneg hx)
theorem H_central_pos (hx : x ∈ Ioo l r) (ho : l > -R ∨ r < R) :
    0 < H l r (central ψ) x := by
  have hne : (Ioo (-R) R ∩ outside l r).Nonempty := by
    have hR : -R < R := neg_lt_self R_pos
    rcases ho with hl | hr
    · obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hR hl)
      exact ⟨t, ⟨ht, (lt_min_iff.mp ht').1⟩, Or.inl (lt_min_iff.mp ht').2⟩
    · obtain ⟨t, ht, ht'⟩ := exists_between (max_lt hR hr)
      exact ⟨t, ⟨(max_lt_iff.mp ht).1, ht'⟩, Or.inr (max_lt_iff.mp ht).2⟩
  have hop : IsOpen (Ioo (-R) R ∩ outside l r) :=
    isOpen_Ioo.inter (isOpen_Iio.union isOpen_Ioi)
  rw [H, if_pos hx, setIntegral_pos_iff_support_of_nonneg_ae
    (h.ae_central_nonneg hx) (h.integrable_central hx)]
  refine (hop.measure_pos volume hne).trans_le (measure_mono ?_)
  rintro t ⟨ht, ht'⟩
  refine ⟨Function.mem_support.mpr ?_, ht'⟩
  exact (mul_pos (Regularity.positive hx ht')
    (show 0 < central ψ t by simpa [central, ht] using h.central_pos ht)).ne'
theorem correction_model (hx : x ∈ Ioo (-R) R) : correction F ψ (-R) R x = 0 := by
  have hz : H (-R) R (central ψ) x = 0 := by
    rw [H, if_pos hx]
    have he : (fun t => density (-R) R x t * central ψ t) =ᵐ[volume.restrict (outside (-R) R)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [Regularity.ae_exterior] with t ht
      have ht' : t ∉ Ioo (-R) R := by
        intro hi
        rcases ht with hl | hr
        · exact hi.1.not_ge (le_of_lt hl)
        · exact hi.2.not_ge (le_of_lt hr)
      simp [central, ht']
    rw [integral_congr_ae he, integral_zero]
  have hD : (∫ t in Ioo (-R) R, diff L (-R) R x t) = 0 := by
    have he : EqOn (diff L (-R) R x) (fun _ => (0 : ℝ)) (Ioo (-R) R) := by
      intro t ht
      simp [diff, h.flat t (Ioo_subset_Icc_self ht), h.flat x (Ioo_subset_Icc_self hx)]
    rw [setIntegral_congr_fun measurableSet_Ioo he, integral_zero]
  rw [h.correction_eq hx, hz, hD]
  simp [central, hx]
theorem F_le_one (x : ℝ) : F x ≤ 1 := by
  obtain ⟨v, ⟨y, rfl⟩, hmax⟩ :=
    (h.period_F.compact_of_continuous two_pi_pos.ne' h.cont_F).exists_isMaxOn
      (range_nonempty F) continuous_id.continuousOn
  have hle (t : ℝ) : F t ≤ F y := hmax (mem_range_self t)
  refine (hle x).trans ?_
  by_contra! hy
  have hpos : 0 < ψ y := by linarith [h.eq y, neg_one_le_cos y]
  obtain ⟨k, hk⟩ := (h.active y).mp hpos
  have he := h.correction_model hk
  rw [correction, (h.period_F.int_mul k).sub_eq, (h.period.int_mul k).sub_eq] at he
  obtain ⟨M, hM⟩ := periodic_bound h.period_F h.cont_F
  have hH := H_le (-R) R h.cont_F hM hle (y - (k : ℝ) * (2 * π))
  linarith
end Krzyz.Average.Test
end

-- === MOD 118: Krzyz.PatchSign ===
noncomputable section
open MeasureTheory Set
open Krzyz.Profile (R)
namespace Krzyz.Average.Test
variable {F ψ L : ℝ → ℝ} (h : Test F ψ L) {l r x : ℝ}
include h
theorem left (hxr : x < r) (h4 : x ≤ 4) (hR : -R < x) (hl : l < -R) :
    0 < ∫ t in Ioo l (-R), L t / ((t - x) * W l r t) := by
  have hp := h.tail (l := -r) (r := -l) (x := -x) (neg_lt_neg hxr)
    (neg_le_neg h4) (neg_lt.mp hR) (lt_neg.mp hl)
  rw [← integral_indicator measurableSet_Ioo] at hp ⊢
  rw [← integral_neg_eq_self]
  refine hp.trans_eq ?_
  congr 1
  funext t
  have hm : -t ∈ Ioo l (-R) ↔ t ∈ Ioo R (-l) := by
    rw [mem_Ioo, mem_Ioo, neg_lt_neg_iff, lt_neg, and_comm]
  have hw : W l r (-t) = W (-r) (-l) t := by
    unfold W
    congr 1
    ring
  simp only [indicator, hm, hw, h.odd t, show -t - x = -(t - -x) by ring, neg_mul,
    neg_div_neg_eq]
private theorem patch_split (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo (-R) R) :
    (∫ t in Ioo l r, diff L l r x t) =
      (∫ t in Ioo l (-R), L t / ((t - x) * W l r t)) +
      ∫ t in Ioo R r, L t / ((t - x) * W l r t) := by
  have hL : Ioo l (-R) ⊆ Ioo l r :=
    fun _ ht => ⟨ht.1, ht.2.trans (hx'.1.trans hx.2)⟩
  have hR : Ioo R r ⊆ Ioo l r :=
    fun _ ht => ⟨(hx.1.trans hx'.2).trans ht.1, ht.2⟩
  have hd : Disjoint (Ioo l (-R)) (Ioo R r) := by
    refine disjoint_left.mpr fun t ht hm => ?_
    exact (ht.2.trans (hx'.1.trans hx'.2)).not_ge hm.1.le
  have hzero : L x = 0 := h.flat x (Ioo_subset_Icc_self hx')
  have hz : ∀ t ∈ Ioo l r \ (Ioo l (-R) ∪ Ioo R r), diff L l r x t = 0 := by
    intro t ht
    have hm : t ∈ Icc (-R) R :=
      ⟨le_of_not_gt fun hlt => ht.2 (Or.inl ⟨ht.1.1, hlt⟩),
       le_of_not_gt fun hrt => ht.2 (Or.inr ⟨hrt, ht.1.2⟩)⟩
    simp [diff, hzero, h.flat t hm]
  have hi := (h.formula hx).1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      (union_subset hL hR) hz,
    setIntegral_union hd measurableSet_Ioo (hi.mono_set hL) (hi.mono_set hR)]
  simp only [diff, hzero, sub_zero]
private theorem patch_sign (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo (-R) R) :
    0 ≤ (∫ t in Ioo l r, diff L l r x t) ∧
    (l < -R ∨ R < r → 0 < ∫ t in Ioo l r, diff L l r x t) := by
  have h4 := Profile.R_lt_pi.trans Real.pi_lt_four
  have hleft := h.left (l := l) hx.2 (hx'.2.trans h4).le hx'.1
  have hright := h.tail (r := r) hx.1 ((neg_lt_neg h4).trans hx'.1).le hx'.2
  rw [h.patch_split hx hx']
  by_cases hl : l < -R
  · by_cases hr : R < r
    · have hp := add_pos (hleft hl) (hright hr)
      exact ⟨hp.le, fun _ => hp⟩
    · rw [Ioo_eq_empty hr, setIntegral_empty, add_zero]
      exact ⟨(hleft hl).le, fun _ => hleft hl⟩
  · rw [Ioo_eq_empty hl, setIntegral_empty, zero_add]
    by_cases hr : R < r
    · exact ⟨(hright hr).le, fun _ => hright hr⟩
    · rw [Ioo_eq_empty hr, setIntegral_empty]
      exact ⟨le_rfl, fun he => False.elim (he.elim hl hr)⟩
theorem patch_nonneg (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo (-R) R) :
    0 ≤ ∫ t in Ioo l r, diff L l r x t :=
  (h.patch_sign hx hx').1
theorem patch_pos (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo (-R) R) (he : l < -R ∨ R < r) :
    0 < ∫ t in Ioo l r, diff L l r x t :=
  (h.patch_sign hx hx').2 he
end Krzyz.Average.Test
end

-- === MOD 119: Krzyz.GapSign ===
noncomputable section
open MeasureTheory Real Set
open Krzyz.Profile (R)
namespace Krzyz.Average.Test
variable {F ψ L : ℝ → ℝ} {l r x t : ℝ}
private lemma diff_nonneg_of_mono {A : Set ℝ} (hm : MonotoneOn L A)
    (hx : x ∈ A) (ht : t ∈ A) (hi : t ∈ Ioo l r) :
    0 ≤ diff L l r x t := by
  have hw := (Regularity.weight_pos hi).le
  rcases le_total x t with h | h
  · exact div_nonneg (sub_nonneg.mpr (hm hx ht h)) (mul_nonneg (sub_nonneg.mpr h) hw)
  · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm ht hx h))
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hw)
variable (h : Test F ψ L)
include h
theorem gap_nonneg
    (hleft : ∀ ⦃l r x : ℝ⦄, x < r → x ≤ 4 → -R < x → l < -R →
      0 < ∫ t in Ioo l (-R), L t / ((t - x) * W l r t))
    (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo R (2 * π - R)) (hs : r < x + 3 / 10) :
    0 ≤ ∫ t in Ioo l r, diff L l r x t := by
  have hxn : -R < x := by linarith [hx'.1, Profile.R_pos]
  have hxr : x ≤ 2 * π - R + 3 / 10 := by linarith [hx'.2]
  have hm := Gap.monotoneOn_of_flat h.flat h.increasing
  have hrest (t : ℝ) (ht : t ∈ Ioo l r) (hn : -R ≤ t) : 0 ≤ diff L l r x t :=
    diff_nonneg_of_mono hm ⟨hxn.le, hxr⟩ ⟨hn, by linarith [ht.2, hx'.2]⟩ ht
  by_cases hl : l < -R
  · have hx4 : x ≤ 4 := by
      have hh := hx'.2
      unfold R at hh
      linarith [pi_lt_d2]
    have hp : 0 < L x := Gap.positive_in_gap
      (h.flat R ⟨by linarith [Profile.R_pos], le_rfl⟩) h.increasing ⟨hx'.1, hx'.2.le⟩
    let g (t : ℝ) := L t / ((t - x) * W l r t)
    have htail : 0 < ∫ t in Ioo l (-R), g t := hleft hx.2 hx4 hxn hl
    have hg : IntegrableOn g (Ioo l (-R)) := by
      by_contra hbad
      rw [integral_undef hbad] at htail
      exact (lt_irrefl _) htail
    have hi : IntegrableOn ((Ioo l (-R)).indicator g) (Ioo l r) :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr hg).integrableOn
    have hsub : Ioo l (-R) ⊆ Ioo l r := Ioo_subset_Ioo_right (hxn.trans hx.2).le
    have hc : ∀ t ∈ Ioo l r, (Ioo l (-R)).indicator g t ≤ diff L l r x t := by
      intro t ht
      by_cases hlt : t < -R
      · rw [indicator_of_mem (show t ∈ Ioo l (-R) from ⟨ht.1, hlt⟩)]
        exact div_le_div_of_nonpos_of_le
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hlt.trans hxn).le)
            (Regularity.weight_pos ht).le) (sub_le_self _ hp.le)
      · rw [indicator_of_notMem (show t ∉ Ioo l (-R) from fun h => hlt h.2)]
        exact hrest t ht (le_of_not_gt hlt)
    have hle := setIntegral_mono_on hi (h.formula hx).1 measurableSet_Ioo hc
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub] at hle
    exact htail.le.trans hle
  · exact setIntegral_nonneg measurableSet_Ioo
      fun t ht => hrest t ht ((le_of_not_gt hl).trans ht.1.le)
theorem gap_pos (hx : x ∈ Ioo l r) (hsub : Ioo l r ⊆ Icc R (2 * π - R)) :
    0 < ∫ t in Ioo l r, diff L l r x t := by
  have hi : StrictMonoOn L (Ioo l r) :=
    h.increasing.mono (hsub.trans (Icc_subset_Icc_right (by linarith)))
  have ha : 0 ≤ᵐ[volume.restrict (Ioo l r)] diff L l r x :=
    ae_restrict_of_forall_mem measurableSet_Ioo
      fun _ ht => diff_nonneg_of_mono hi.monotoneOn hx ht ht
  apply (setIntegral_pos_iff_support_of_nonneg_ae ha (h.formula hx).1).mpr
  refine lt_of_lt_of_le (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hx.2)) (measure_mono ?_)
  intro t ht
  have ht' : t ∈ Ioo l r := ⟨hx.1.trans ht.1, ht.2⟩
  have hp : 0 < diff L l r x t := div_pos (sub_pos.mpr (hi hx ht' ht.1))
    (mul_pos (sub_pos.mpr ht.1) (Regularity.weight_pos ht'))
  exact ⟨Function.mem_support.mpr hp.ne', ht'⟩
end Krzyz.Average.Test
end

-- === MOD 120: Krzyz.ReduceGap ===
noncomputable section
open Set Filter Topology MeasureTheory Real
namespace Krzyz.Average
variable {F ψ : ℝ → ℝ} {l r x c : ℝ}
theorem H_add_period (hp : Function.Periodic F c) (l r x : ℝ) :
    H (l + c) (r + c) F (x + c) = H l r F x := by
  have hi : x + c ∈ Ioo (l + c) (r + c) ↔ x ∈ Ioo l r := by simp
  have ho : (fun t => t + c) ⁻¹' outside (l + c) (r + c) = outside l r := by
    ext t
    simp [outside]
  simp only [H, hi, hp x]
  split
  · rw [← (measurePreserving_add_right volume c).setIntegral_preimage_emb
        (MeasurableEquiv.addRight c).measurableEmbedding, ho]
    simp only [density, W, S, add_sub_add_right_eq_sub, hp _]
  · rfl
private theorem density_neg (l r x t : ℝ) :
    density (-r) (-l) (-x) (-t) = density l r x t := by
  unfold density W S
  rw [show (-x - -r) * (-l - -x) = (x - l) * (r - x) by ring,
    show (-t - -r) * (-t - -l) = (t - l) * (t - r) by ring,
    show -x - -t = -(x - t) by ring, abs_neg]
theorem H_neg (he : Function.Even F) (l r x : ℝ) :
    H (-r) (-l) F (-x) = H l r F x := by
  have hi : -x ∈ Ioo (-r) (-l) ↔ x ∈ Ioo l r := by simp [and_comm]
  have ho : Neg.neg ⁻¹' outside (-r) (-l) = outside l r := by
    ext t
    simp [outside, or_comm]
  simp only [H, hi, he x]
  split
  · rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding, ho]
    simp only [density_neg, he _]
  · rfl
theorem comparison_add_period (hpF : Function.Periodic F c) (hp : Function.Periodic ψ c)
    (l r x : ℝ) :
    F (x + c) + ψ (x + c) - H (l + c) (r + c) F (x + c) =
      F x + ψ x - H l r F x := by
  rw [H_add_period hpF, hpF x, hp x]
theorem comparison_neg (heF : Function.Even F) (he : Function.Even ψ) (l r x : ℝ) :
    F (-x) + ψ (-x) - H (-r) (-l) F (-x) = F x + ψ x - H l r F x := by
  rw [H_neg heF, heF x, he x]
private def NegativeMinimum (F ψ : ℝ → ℝ) (l r x : ℝ) : Prop :=
  x ∈ Ioo l r ∧ F x + ψ x - H l r F x < 0 ∧
    IsLocalMin (fun y => F y + ψ y - H l r F y) x
private theorem NegativeMinimum.translate (hm : NegativeMinimum F ψ l r x)
    (hpF : Function.Periodic F c) (hp : Function.Periodic ψ c) :
    NegativeMinimum F ψ (l + c) (r + c) (x + c) := by
  obtain ⟨hx, hn, hm⟩ := hm
  refine ⟨by simpa using hx, by rwa [comparison_add_period hpF hp], ?_⟩
  have hc : ContinuousAt (fun y => y - c) (x + c) := by fun_prop
  have ha : IsLocalMin (fun y => F y + ψ y - H l r F y) (x + c - c) := by
    simpa using hm
  apply (ha.comp_continuous (g := fun y => y - c) (b := x + c) hc).congr
  apply Eventually.of_forall
  intro y
  simpa only [Function.comp_apply, sub_add_cancel] using
    (comparison_add_period hpF hp l r (y - c)).symm
private theorem NegativeMinimum.reflect (hm : NegativeMinimum F ψ l r x)
    (heF : Function.Even F) (he : Function.Even ψ) :
    NegativeMinimum F ψ (-r) (-l) (-x) := by
  obtain ⟨hx, hn, hm⟩ := hm
  refine ⟨⟨neg_lt_neg hx.2, neg_lt_neg hx.1⟩, by rwa [comparison_neg heF he], ?_⟩
  have hc : ContinuousAt (fun y => -y) (-x) := by fun_prop
  have ha : IsLocalMin (fun y => F y + ψ y - H l r F y) (- -x) := by
    simpa using hm
  apply (ha.comp_continuous hc).congr
  apply Eventually.of_forall
  intro y
  simpa only [Function.comp_apply, neg_neg] using (comparison_neg heF he l r (-y)).symm
private theorem NegativeMinimum.reduce (hm : NegativeMinimum F ψ l r x)
    (hpF : Function.Periodic F (2 * π)) (hp : Function.Periodic ψ (2 * π))
    (heF : Function.Even F) (he : Function.Even ψ) :
    ∃ a b z, z ∈ Icc 0 π ∧ NegativeMinimum F ψ a b z := by
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ioc two_pi_pos x (-π)
  let c := -(k • (2 * π))
  have hz : x + c ∈ Ioc (-π) π := by
    rw [show -π + 2 * π = π by ring, sub_eq_add_neg] at hk
    exact hk
  have hn := hm.translate (hpF.zsmul k).neg (hp.zsmul k).neg
  rcases le_total 0 (x + c) with h | h
  · exact ⟨l + c, r + c, x + c, ⟨h, hz.2⟩, hn⟩
  · exact ⟨-(r + c), -(l + c), -(x + c), ⟨neg_nonneg.mpr h, by linarith [hz.1]⟩,
      hn.reflect heF he⟩
private theorem zero_in_gap (hψ : ∀ y, 0 ≤ ψ y)
    (hs : ∀ y, 0 < ψ y ↔ ∃ k : ℤ,
      y - (k : ℝ) * (2 * π) ∈ Ioo (-(1 + π / 2)) (1 + π / 2))
    (hx : x ∈ Ioo (1 + π / 2) (2 * π - (1 + π / 2))) : ψ x = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (hψ x)
  intro hpos
  obtain ⟨k, hk⟩ := (hs x).mp hpos
  rcases le_or_gt k 0 with h | h
  · have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast h
    linarith [mul_nonpos_of_nonpos_of_nonneg hk0 two_pi_pos.le, hx.1, hk.2]
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    linarith [mul_le_mul_of_nonneg_right hk1 two_pi_pos.le, hx.2, hk.1]
private theorem gap_start_lt
    (hK : Continuous (fun y => F y + ψ y - H l r F y))
    (hs : ∀ y, 0 < ψ y ↔ ∃ k : ℤ,
      y - (k : ℝ) * (2 * π) ∈ Ioo (-(1 + π / 2)) (1 + π / 2))
    (hint : ∀ y, y ∈ Ioo l r → 0 < ψ y → 0 ≤ F y + ψ y - H l r F y)
    (hx : x ∈ Ioo l r) (hx0 : 0 ≤ x) (hn : F x + ψ x - H l r F x < 0) :
    1 + π / 2 < x := by
  by_contra! hle
  have hneg : ∀ᶠ y in 𝓝 x, F y + ψ y - H l r F y < 0 :=
    hK.continuousAt.eventually_lt continuousAt_const hn
  have hlo : -(1 + π / 2) < x := by linarith [pi_pos]
  have he : ∀ᶠ y in 𝓝[<] x, y ∈ Ioo l r ∧ y ∈ Ioo (-(1 + π / 2)) (1 + π / 2) ∧
      F y + ψ y - H l r F y < 0 := by
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx.1 hx.2),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlo), hneg.filter_mono nhdsWithin_le_nhds]
      with y hy hi hj hn'
    exact ⟨hi, ⟨hj, lt_of_lt_of_le hy hle⟩, hn'⟩
  obtain ⟨y, hy, hpatch, hny⟩ := he.exists
  have hp : 0 < ψ y := (hs y).mpr ⟨0, by simpa using hpatch⟩
  exact hny.not_ge (hint y hy hp)
theorem comparison_of_short_right
    (hm : ∀ l r : ℝ, ∀ z ∈ Ioo l r, ∫ t in outside l r, density l r z t = 1)
    (hF : ∀ x, F x = ψ x - cos x) (hc : Continuous ψ) (hψ : ∀ x, 0 ≤ ψ x)
    (he : Function.Even ψ) (hp : Function.Periodic ψ (2 * π))
    (hs : ∀ x, 0 < ψ x ↔ ∃ k : ℤ,
      x - (k : ℝ) * (2 * π) ∈ Ioo (-(1 + π / 2)) (1 + π / 2))
    (h1 : ∀ x, F x ≤ 1)
    (hint : ∀ l r x, x ∈ Ioo l r → 0 < ψ x → 0 ≤ F x + ψ x - H l r F x)
    (hshort : ∀ l r x, x ∈ Ioo l r →
      x ∈ Ioo (1 + π / 2) (2 * π - (1 + π / 2)) →
      r < x + 3 / 10 → 0 ≤ F x + ψ x - H l r F x) :
    ∀ l r x, x ∈ Ioo l r → 0 ≤ F x + ψ x - H l r F x := by
  have hFc : Continuous F := by
    rw [show F = fun t => ψ t - cos t from funext hF]
    exact hc.sub continuous_cos
  have hB (t : ℝ) : |F t| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [hF t, hψ t, cos_le_one t], h1 t⟩
  have heF : Function.Even F := by
    intro t
    rw [hF, hF, he t, cos_neg]
  have hpF : Function.Periodic F (2 * π) := by
    intro t
    rw [hF, hF, hp t, cos_add_two_pi]
  intro a b y _
  by_contra! hneg
  obtain ⟨z, hz, hzn, hzm⟩ := exists_negative_min (hm a b) hFc hB hc hψ hneg
  have hmin : NegativeMinimum F ψ a b z := ⟨hz, hzn, hzm⟩
  obtain ⟨l, r, x, hxπ, hx, hn, hmin'⟩ := hmin.reduce hpF hp heF he
  have hK : Continuous (fun t => F t + ψ t - H l r F t) :=
    (hFc.add hc).sub (H_continuous_of_mass (hm l r) hFc hB)
  have hR := gap_start_lt hK hs (hint l r) hx hxπ.1 hn
  have hg : x ∈ Ioo (1 + π / 2) (2 * π - (1 + π / 2)) :=
    ⟨hR, by linarith [hxπ.2]⟩
  have hzero : ∀ᶠ t in 𝓝 x, ψ t = 0 := by
    filter_upwards [Ioo_mem_nhds hg.1 hg.2] with t ht
    exact zero_in_gap hψ hs ht
  have hcos : ∀ᶠ t in 𝓝 x, F t = -cos t := by
    filter_upwards [hzero] with t ht
    rw [hF, ht, zero_sub]
  have hd := short_side_of_gap_min (hm l r) hFc hB h1 hx ⟨hR, hxπ.2⟩ hzero hcos hn hmin'
  rcases min_lt_iff.mp hd with hleft | hright
  ·
    have hi : -x + 2 * π ∈ Ioo (-r + 2 * π) (-l + 2 * π) :=
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hj : -x + 2 * π ∈ Ioo (1 + π / 2) (2 * π - (1 + π / 2)) :=
      ⟨by linarith [hg.2], by linarith [hg.1]⟩
    have h := hshort _ _ _ hi hj (by linarith)
    rw [comparison_add_period hpF hp, comparison_neg heF he] at h
    exact hn.not_ge h
  · exact hn.not_ge (hshort _ _ _ hx hg (by linarith))
end Krzyz.Average
end

-- === MOD 121: Krzyz.StrictGap ===
noncomputable section
open Set Real
namespace Krzyz.Average
variable {F ψ : ℝ → ℝ} {l r c R T : ℝ}
theorem tight_add_period_iff (hpF : Function.Periodic F c) (hp : Function.Periodic ψ c)
    (l r : ℝ) :
    (∀ x ∈ Ioo (l + c) (r + c), F x + ψ x - H (l + c) (r + c) F x = 0) ↔
      ∀ x ∈ Ioo l r, F x + ψ x - H l r F x = 0 := by
  constructor
  · intro h x hx
    have heq := h (x + c) (by simpa using hx)
    rwa [comparison_add_period hpF hp] at heq
  · intro h x hx
    have hy : x - c ∈ Ioo l r := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simpa only [sub_add_cancel] using
      (comparison_add_period hpF hp l r (x - c)).trans (h (x - c) hy)
theorem exists_sub_period_patch_or_gap (hT : 0 < T) (hR : 0 < R) (hlr : l < r) :
    ∃ k : ℤ,
      (Ioo (l - (k : ℝ) * T) (r - (k : ℝ) * T) ∩ Ioo (-R) R).Nonempty ∨
        Ioo (l - (k : ℝ) * T) (r - (k : ℝ) * T) ⊆ Icc R (T - R) := by
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico hT l (-R)
  rw [zsmul_eq_mul] at hk
  rcases lt_or_ge (l - (k : ℝ) * T) R with hleft | hleft
  · refine ⟨k, Or.inl ?_⟩
    rw [Ioo_inter_Ioo, nonempty_Ioo, max_eq_left hk.1]
    exact lt_min (sub_lt_sub_right hlr _) hleft
  rcases le_or_gt (r - (k : ℝ) * T) (T - R) with hright | hright
  · exact ⟨k, Or.inr fun _ hx => ⟨hleft.trans hx.1.le, hx.2.le.trans hright⟩⟩
  refine ⟨k + 1, Or.inl ?_⟩
  rw [Ioo_inter_Ioo, nonempty_Ioo, Int.cast_add, Int.cast_one, add_mul, one_mul]
  rw [max_eq_right (by linarith [hk.2])]
  exact lt_min (by linarith) (by linarith)
theorem match_of_tight
    (hpF : Function.Periodic F (2 * π)) (hp : Function.Periodic ψ (2 * π))
    (hint : ∀ a b : ℝ, a < b → (Ioo a b ∩ Ioo (-(1 + π / 2)) (1 + π / 2)).Nonempty →
      (a ≠ -(1 + π / 2) ∨ b ≠ 1 + π / 2) →
      ∃ x ∈ Ioo a b, 0 < F x + ψ x - H a b F x)
    (hgap : ∀ a b : ℝ, a < b → Ioo a b ⊆ Icc (1 + π / 2) (2 * π - (1 + π / 2)) →
      ∃ x ∈ Ioo a b, 0 < F x + ψ x - H a b F x)
    (hlr : l < r) (heq : ∀ x ∈ Ioo l r, F x + ψ x - H l r F x = 0) :
    ∃ k : ℤ, l = -(1 + π / 2) + (k : ℝ) * (2 * π) ∧
      r = 1 + π / 2 + (k : ℝ) * (2 * π) := by
  obtain ⟨k, hk⟩ := exists_sub_period_patch_or_gap two_pi_pos
    (show 0 < 1 + π / 2 by positivity) hlr
  let a := l - (k : ℝ) * (2 * π)
  let b := r - (k : ℝ) * (2 * π)
  have hab : a < b := sub_lt_sub_right hlr _
  have ht : ∀ x ∈ Ioo a b, F x + ψ x - H a b F x = 0 :=
    (tight_add_period_iff (hpF.int_mul k) (hp.int_mul k) a b).mp (by simpa [a, b] using heq)
  have hno : ¬ ∃ x ∈ Ioo a b, 0 < F x + ψ x - H a b F x := by
    rintro ⟨x, hx, hpos⟩
    exact hpos.ne (ht x hx).symm
  rcases hk with hi | hg
  · have he : a = -(1 + π / 2) ∧ b = 1 + π / 2 := by
      by_contra! hne
      apply hno
      apply hint a b hab hi
      tauto
    exact ⟨k, sub_eq_iff_eq_add.mp he.1, sub_eq_iff_eq_add.mp he.2⟩
  · exact (hno (hgap a b hab hg)).elim
end Krzyz.Average
end

-- === MOD 122: Krzyz.Comparison ===
noncomputable section
open MeasureTheory Real Set
open Krzyz.Profile (R)
namespace Krzyz.Average.Test
variable {F ψ L : ℝ → ℝ} (h : Test F ψ L) {l r x : ℝ}
include h
private theorem of_diff_nonneg (hx : x ∈ Ioo l r)
    (hd : 0 ≤ ∫ t in Ioo l r, diff L l r x t) :
    0 ≤ correction F ψ l r x := by
  rw [h.correction_eq hx]
  exact add_nonneg (add_nonneg (h.psi_sub_central_nonneg x) (h.H_central_nonneg hx))
    (mul_nonneg (div_pos (Regularity.weight_pos hx) pi_pos).le hd)
private theorem of_diff_pos (hx : x ∈ Ioo l r)
    (hd : 0 < ∫ t in Ioo l r, diff L l r x t) :
    0 < correction F ψ l r x := by
  rw [h.correction_eq hx]
  exact add_pos_of_nonneg_of_pos (add_nonneg (h.psi_sub_central_nonneg x) (h.H_central_nonneg hx))
    (mul_pos (div_pos (Regularity.weight_pos hx) pi_pos) hd)
private theorem lower_on_patch (hx : x ∈ Ioo l r) (ha : 0 < ψ x) :
    0 ≤ correction F ψ l r x := by
  obtain ⟨k, hk⟩ := (h.active x).mp ha
  let c := (k : ℝ) * (2 * π)
  have ht : x - c ∈ Ioo (l - c) (r - c) := by simpa using hx
  have ht' := h.of_diff_nonneg ht (h.patch_nonneg ht hk)
  rw [correction, ← comparison_add_period (h.period_F.int_mul k).neg (h.period.int_mul k).neg]
  exact ht'
theorem lower (l r x : ℝ) (hx : x ∈ Ioo l r) : 0 ≤ correction F ψ l r x := by
  refine comparison_of_short_right (fun _ _ _ ht => (primitive_mass ht).2)
    h.eq h.cont h.nonneg h.even h.period h.active h.F_le_one
    (fun _ _ _ ht ha => h.lower_on_patch ht ha) ?_ l r x hx
  intro a b y hy hy' hs
  exact h.of_diff_nonneg hy (h.gap_nonneg (@Test.left _ _ _ h) hy hy' hs)
private theorem strict_on_patch (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo (-R) R)
    (hne : l ≠ -R ∨ r ≠ R) : 0 < correction F ψ l r x := by
  by_cases ho : l > -R ∨ r < R
  · rw [h.correction_eq hx]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (h.psi_sub_central_nonneg x) (h.H_central_pos hx ho))
      (mul_nonneg (div_pos (Regularity.weight_pos hx) pi_pos).le (h.patch_nonneg hx hx'))
  · have ht : l < -R ∨ R < r := by
      rcases hne with hl | hr
      · exact Or.inl (lt_of_le_of_ne (le_of_not_gt (not_or.mp ho).1) hl)
      · exact Or.inr (lt_of_le_of_ne (le_of_not_gt (not_or.mp ho).2) hr.symm)
    exact h.of_diff_pos hx (h.patch_pos hx hx' ht)
theorem tight (hlr : l < r) (he : ∀ x ∈ Ioo l r, correction F ψ l r x = 0) :
    ∃ k : ℤ, l = -R + (k : ℝ) * (2 * π) ∧ r = R + (k : ℝ) * (2 * π) := by
  refine match_of_tight h.period_F h.period ?_ ?_ hlr he
  · rintro a b _ ⟨y, hy, hy'⟩ hne
    exact ⟨y, hy, h.strict_on_patch hy hy' hne⟩
  · intro a b hab hg
    obtain ⟨y, hy⟩ := nonempty_Ioo.mpr hab
    exact ⟨y, hy, h.of_diff_pos hy (h.gap_pos hy hg)⟩
theorem tight_iff (hlr : l < r) :
    (∀ x ∈ Ioo l r, correction F ψ l r x = 0) ↔
      ∃ k : ℤ, l = -R + (k : ℝ) * (2 * π) ∧ r = R + (k : ℝ) * (2 * π) := by
  refine ⟨h.tight hlr, ?_⟩
  rintro ⟨k, rfl, rfl⟩
  exact (tight_add_period_iff (h.period_F.int_mul k) (h.period.int_mul k) (-R) R).mpr
    (fun _ hx => h.correction_model hx)
theorem strict_somewhere (hlr : l < r)
    (hne : ¬ ∃ k : ℤ, l = -R + (k : ℝ) * (2 * π) ∧ r = R + (k : ℝ) * (2 * π)) :
    ∃ x ∈ Ioo l r, 0 < correction F ψ l r x := by
  by_contra! hn
  exact hne (h.tight hlr fun x hx => le_antisymm (hn x hx) (h.lower l r x hx))
end Krzyz.Average.Test
end

-- === MOD 123: Krzyz.Critical ===
noncomputable section
open Set Filter Topology Complex Asymptotics MeasureTheory
open Krzyz.Slit (upper upper_open)
namespace Krzyz.Phase.Graph
variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} (g : Graph a n)
    {t : ℝ}
theorem critical_real (hzero : deriv (Q a n) (g.X₀ t) = 0) :
    g.X₀ t = (g.χ.symm t : ℂ) :=
  g.X₀_real (of_not_not fun h => nonreal_deriv_ne_zero a g.hn g.circle h hzero)
theorem critical_order (hzero : deriv (Q a n) (g.X₀ t) = 0) :
    iteratedDeriv 3 (Q a n) (g.X₀ t) ≠ 0 := by
  have h := g.X₀_regular t
  rw [g.critical_real hzero] at h ⊢
  exact iteratedDeriv_three_Q_ne_zero a g.hn g.hN h
theorem isolated (t : ℝ) :
    ∀ᶠ s in 𝓝 t, deriv (Q a n) (g.X₀ s) = 0 → s = t := by
  have ha := (analytic_Q a (g.X₀_regular t)).deriv
  have h := ha.eventually_eq_zero_or_eventually_ne_zero
  rcases h with h | h
  · have hne := g.critical_order h.self_of_nhds
    have he : deriv (Q a n) =ᶠ[𝓝 (g.X₀ t)] fun _ => (0 : ℂ) := h
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq] at hne
    simp at hne
  have he : ∀ᶠ z in 𝓝 (g.X₀ t), z ≠ g.X₀ t → deriv (Q a n) z ≠ 0 :=
    eventually_nhdsWithin_iff.mp h
  filter_upwards [(g.X₀_continuous.tendsto t).eventually he] with s hs
  intro hz
  exact g.X₀_inj (of_not_not fun hn => hs hn hz)
theorem finite_critical (c d : ℝ) :
    {t ∈ uIcc c d | deriv (Q a n) (g.X₀ t) = 0}.Finite := by
  let U (x : ℝ) := {t | deriv (Q a n) (g.X₀ t) = 0 → t = x}
  obtain ⟨s, -, hs⟩ := isCompact_uIcc.elim_nhds_subcover (s := uIcc c d)
    U (fun x _ => g.isolated x)
  refine s.finite_toSet.subset ?_
  intro t ht
  obtain ⟨x, hx, htx⟩ := mem_iUnion₂.mp (hs ht.1)
  exact (show t = x from htx ht.2).symm ▸ hx
theorem countable_critical : {t | deriv (Q a n) (g.X₀ t) = 0}.Countable := by
  refine (countable_iUnion fun m : ℕ => (g.finite_critical (-m) m).countable).mono ?_
  intro t ht
  obtain ⟨m, hm⟩ := exists_nat_gt |t|
  exact mem_iUnion.mpr ⟨m, Icc_subset_uIcc (abs_le.mp hm.le), ht⟩
theorem critical_bound {X : ℂ → ℂ} (hX : IsPrimary a n X)
    (hzero : deriv (Q a n) (g.X₀ t) = 0) :
    deriv X =O[𝓝[Krzyz.Slit.upper] (t : ℂ)] (fun z => ‖z - t‖ ^ (-2/3 : ℝ)) := by
  have hb : Endpoint.Branch (Q a n) X (g.X₀ t) (𝓝[Krzyz.Slit.upper] (t : ℂ)) := by
    refine ⟨g.X₀_approach hX t, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    refine ⟨(hX.1 z hz).differentiableAt, ?_⟩
    filter_upwards [upper_open.mem_nhds hz] with w hw using (hX.2 w hw).2.1
  have ht : Tendsto id (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝[≠] (Q a n (g.X₀ t))) := by
    rw [g.X₀_value]
    apply tendsto_id.mono_right (nhdsWithin_mono _ ?_)
    intro z hz he
    change z = (t : ℂ) at he
    subst z
    simp [Krzyz.Slit.upper] at hz
  have hd := (Endpoint.estimates hb ht (analytic_Q a (g.X₀_regular t)) hzero
    (Or.inr (g.critical_order hzero))).2
  rw [g.X₀_value] at hd
  exact hd
theorem integrable_D (c d : ℝ) : IntervalIntegrable g.D volume c d := by
  obtain ⟨X, hX⟩ := primary a g.hn
  have hc : ContinuousOn (deriv X) Krzyz.Slit.upper :=
    fun _ hz => (hX.1 _ hz).deriv.continuousAt.continuousWithinAt
  classical
  let S := (g.finite_critical c d).toFinset
  refine (Slit.line_limit_interval (f := g.D) hc S c d ?_ ?_).1
  · intro t ht hn
    exact g.derivative_limit hX fun he =>
      hn ((g.finite_critical c d).mem_toFinset.mpr ⟨ht, he⟩)
  intro t _ h
  exact ⟨-2/3, by norm_num, g.critical_bound hX
    (((g.finite_critical c d).mem_toFinset.mp h).2)⟩
theorem integrable_ρ (c d : ℝ) : IntegrableOn g.ρ (Ioo c d) := by
  have hi := intervalIntegrable_iff.mp (g.integrable_D c d)
  exact IntegrableOn.mono_set hi.re (Ioo_subset_Ioc_self.trans Ioc_subset_uIoc)
end Krzyz.Phase.Graph
end

-- === MOD 124: Krzyz.Fold ===
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace Krzyz.Period
section Translates
variable {T c : ℝ} {s : Set ℝ}
theorem tsum_lintegral_translates (hT : 0 < T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (f : ℝ → ℝ≥0∞) :
    (∑' k : ℤ, ∫⁻ x in s, f (x - k • T)) = ∫⁻ x, f x := by
  let e : ℤ ≃ AddSubgroup.zmultiples T :=
    Equiv.ofInjective (fun k : ℤ => k • T) (zsmul_left_strictMono hT).injective
  rw [Measure.restrict_congr_set hs, (isAddFundamentalDomain_Ioc hT c volume).lintegral_eq_tsum' f,
    ← e.tsum_eq]
  apply tsum_congr
  intro k
  change (∫⁻ x in Ioc c (c + T), f (x - k • T)) =
    ∫⁻ x in Ioc c (c + T), f (-(k • T) + x)
  simp_rw [sub_eq_add_neg, add_comm _ (-(k • T))]
variable {E : Type*} [NormedAddCommGroup E] {h : ℝ → E}
theorem tsum_integral_translates [NormedSpace ℝ E] (hT : 0 < T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (hh : Integrable h) :
    (∑' k : ℤ, ∫ x in s, h (x - k • T)) = ∫ x, h x := by
  let e : ℤ ≃ AddSubgroup.zmultiples T :=
    Equiv.ofInjective (fun k : ℤ => k • T) (zsmul_left_strictMono hT).injective
  rw [Measure.restrict_congr_set hs, (isAddFundamentalDomain_Ioc hT c volume).integral_eq_tsum' h hh,
    ← e.tsum_eq]
  apply tsum_congr
  intro k
  change (∫ x in Ioc c (c + T), h (x - k • T)) =
    ∫ x in Ioc c (c + T), h (-(k • T) + x)
  simp_rw [sub_eq_add_neg, add_comm _ (-(k • T))]
private lemma measurable_translate (hh : Integrable h) (k : ℤ) :
    AEStronglyMeasurable (fun x => h (x - k • T)) (volume.restrict s) :=
  ((measurePreserving_sub_right volume (k • T)).integrable_comp_of_integrable hh
    |>.integrableOn (s := s)).aestronglyMeasurable
theorem lintegral_tsum_enorm_translates (hT : 0 < T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (hh : Integrable h) :
    (∫⁻ x in s, ∑' k : ℤ, ‖h (x - k • T)‖ₑ) = ∫⁻ x, ‖h x‖ₑ := by
  rw [lintegral_tsum (fun k : ℤ => (measurable_translate (s := s) (T := T) hh k).enorm)]
  exact tsum_lintegral_translates hT hs (fun x => ‖h x‖ₑ)
theorem ae_summable_norm_translates (hT : 0 < T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (hh : Integrable h) :
    ∀ᵐ x ∂volume.restrict s, Summable (fun k : ℤ => ‖h (x - k • T)‖) := by
  have hi : (∫⁻ x in s, ∑' k : ℤ, ‖h (x - k • T)‖ₑ) < ∞ := by
    rw [lintegral_tsum_enorm_translates hT hs hh]
    exact hh.2
  have hm : AEMeasurable (fun x => ∑' k : ℤ, ‖h (x - k • T)‖ₑ) (volume.restrict s) :=
    AEMeasurable.tsum (fun k : ℤ =>
      (measurable_translate (s := s) (T := T) hh k).enorm)
  exact (ae_lt_top' hm hi.ne).mono fun _ hx => tsum_enorm_ne_top_iff_summable_norm.mp hx.ne
theorem integrableOn_tsum_translates [CompleteSpace E] (hT : 0 < T)
    (hs : s =ᵐ[volume] Ioc c (c + T)) (hh : Integrable h) :
    IntegrableOn (fun x => ∑' k : ℤ, h (x - k • T)) s := by
  refine ⟨AEStronglyMeasurable.tsum (fun k : ℤ =>
    measurable_translate (s := s) (T := T) hh k), ?_⟩
  calc
    (∫⁻ x in s, ‖∑' k : ℤ, h (x - k • T)‖ₑ) ≤
        (∫⁻ x in s, ∑' k : ℤ, ‖h (x - k • T)‖ₑ) :=
      lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
    _ = ∫⁻ x, ‖h x‖ₑ := lintegral_tsum_enorm_translates hT hs hh
    _ < ∞ := hh.2
theorem integral_tsum_translates [NormedSpace ℝ E] [CompleteSpace E] (hT : 0 < T)
    (hs : s =ᵐ[volume] Ioc c (c + T)) (hh : Integrable h) :
    (∫ x in s, ∑' k : ℤ, h (x - k • T)) = ∫ x, h x := by
  rw [integral_tsum (fun k : ℤ => measurable_translate (s := s) (T := T) hh k)]
  · exact tsum_integral_translates hT hs hh
  · rw [tsum_lintegral_translates hT hs (fun x => ‖h x‖ₑ)]
    exact (show (∫⁻ x, ‖h x‖ₑ) < ∞ from hh.2).ne
theorem ae_summable_norm_translates_line (hT : 0 < T) (hh : Integrable h) :
    ∀ᵐ x, Summable (fun k : ℤ => ‖h (x - k • T)‖) := by
  have hall : ∀ᵐ x, ∀ m : ℤ, x ∈ Ioc (m • T) (m • T + T) →
      Summable (fun k : ℤ => ‖h (x - k • T)‖) := by
    refine ae_all_iff.mpr fun m => (ae_restrict_iff' measurableSet_Ioc).mp ?_
    exact ae_summable_norm_translates hT (Filter.EventuallyEq.refl _ _) hh
  refine hall.mono fun x hx => ?_
  obtain ⟨m, hm, _⟩ := existsUnique_sub_zsmul_mem_Ioc hT x 0
  rw [mem_Ioc, zero_add, sub_pos, sub_le_iff_le_add, add_comm T] at hm
  exact hx m hm
theorem ae_tsum_all_translates [CompleteSpace E] {ι : Type*} [Fintype ι]
    {g : ι → ℝ → E} (hT : 0 < T) (hi : ∀ i, Integrable (g i)) :
    ∀ᵐ x, (∑' b : ι × ℤ, g b.1 (x - b.2 • T)) = ∑ i, ∑' k : ℤ, g i (x - k • T) := by
  have hall : ∀ᵐ x, ∀ i, Summable (fun k : ℤ => ‖g i (x - k • T)‖) :=
    ae_all_iff.mpr fun i => ae_summable_norm_translates_line hT (hi i)
  refine hall.mono fun x hx => ?_
  have hsum : Summable (fun b : ι × ℤ => g b.1 (x - b.2 • T)) := by
    apply Summable.of_norm
    exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨hx, (hasSum_fintype _).summable⟩
  rw [hsum.tsum_prod, tsum_fintype]
theorem ae_density_of_ungrouped {ι : Type*} [Fintype ι] {ρ : ℝ → ℝ}
    {g : ι → ℝ → ℝ} {bad : Set ℝ} (hT : 0 < T) (hi : ∀ i, Integrable (g i))
    (hb : bad.Countable)
    (hd : ∀ x ∉ bad, ρ x + ∑' b : ι × ℤ, g b.1 (x - b.2 • T) = 1) :
    ∀ᵐ x, ρ x + ∑ i, ∑' k : ℤ, g i (x - k • T) = 1 := by
  refine ((ae_tsum_all_translates hT hi).and (hb.ae_notMem volume)).mono fun x hx => ?_
  rw [← hx.1]
  exact hd x hx.2
end Translates
section PeriodicTest
variable {T c : ℝ} {s : Set ℝ} {f h : ℝ → ℝ}
theorem integrable_periodic_mul {μ : Measure ℝ} (hT : 0 < T) (hc : Continuous f)
    (hp : Function.Periodic f T) (hh : Integrable h μ) :
    Integrable (fun x => f x * h x) μ := by
  obtain ⟨C, hC⟩ := (hp.isBounded_of_continuous hT.ne' hc).exists_norm_le
  exact hh.bdd_mul hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC _ (mem_range_self x))
theorem integral_mul_tsum_translates (hT : 0 < T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (hc : Continuous f) (hp : Function.Periodic f T) (hh : Integrable h) :
    (∫ x in s, f x * ∑' k : ℤ, h (x - k • T)) = ∫ x, f x * h x := by
  rw [← integral_tsum_translates hT hs (integrable_periodic_mul hT hc hp hh)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [← tsum_mul_left]
  exact tsum_congr fun k => by rw [(hp.zsmul k).sub_eq x]
end PeriodicTest
section Density
variable {N : ℕ} (p : Period N) {T c : ℝ} {h : Fin N → ℝ → ℝ}
public def DensityIdentity (T : ℝ) (h : Fin N → ℝ → ℝ) : Prop :=
  ∀ᵐ x ∂volume.restrict p.domain, p.ρ x + ∑ i, ∑' k : ℤ, h i (x - k • T) = 1
theorem densityIdentity_of_countable {bad : Set ℝ} (hb : bad.Countable)
    (hd : ∀ x ∈ p.domain, x ∉ bad → p.ρ x + ∑ i, ∑' k : ℤ, h i (x - k • T) = 1) :
    p.DensityIdentity T h :=
  (ae_restrict_iff' p.measurable).2
    ((hb.ae_notMem volume).mono fun x hx hdom => hd x hdom hx)
theorem integrableOn_density_of_translates (hT : 0 < T)
    (hs : p.domain =ᵐ[volume] Ioc c (c + T)) (hi : ∀ i, Integrable (h i))
    (hd : p.DensityIdentity T h) : IntegrableOn p.ρ p.domain := by
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) p.domain := by
    rw [IntegrableOn, Measure.restrict_congr_set hs]
    exact integrable_const _
  have hsum := integrable_finsetSum Finset.univ
    (fun i _ => integrableOn_tsum_translates hT hs (hi i))
  exact (hone.sub hsum).congr (hd.mono fun _ hx => (eq_sub_iff_add_eq.mpr hx).symm)
theorem integrableOn_density_mul_F (hT : 0 < T) (hc : Continuous p.F)
    (hp : Function.Periodic p.F T) (hr : IntegrableOn p.ρ p.domain) :
    IntegrableOn (fun x => p.ρ x * p.F x) p.domain := by
  simp_rw [mul_comm (p.ρ _)]
  exact integrable_periodic_mul hT hc hp hr
theorem integral_eq_sum_of_translates (hT : 0 < T)
    (hs : p.domain =ᵐ[volume] Ioc c (c + T)) (hc : Continuous p.F)
    (hp : Function.Periodic p.F T) (hi : ∀ i, Integrable (h i))
    (hd : p.DensityIdentity T h) :
    (∫ x in p.domain, p.F x) = (∫ x in p.domain, p.ρ x * p.F x) +
      ∑ i, ∫ x, p.F x * h i x := by
  let g : Fin N → ℝ → ℝ := fun i x => p.F x * ∑' k : ℤ, h i (x - k • T)
  have hg (i : Fin N) : IntegrableOn (g i) p.domain :=
    integrable_periodic_mul hT hc hp (integrableOn_tsum_translates hT hs (hi i))
  have hr := p.integrableOn_density_mul_F hT hc hp
    (p.integrableOn_density_of_translates hT hs hi hd)
  calc
    _ = ∫ x in p.domain, p.ρ x * p.F x + ∑ i, g i x := by
      apply integral_congr_ae
      refine hd.mono fun x hx => ?_
      dsimp only [g]
      rw [← Finset.mul_sum, mul_comm (p.ρ x), ← mul_add, hx, mul_one]
    _ = _ := by
      rw [integral_add hr (integrable_finsetSum Finset.univ fun i _ => hg i),
        integral_finsetSum Finset.univ fun i _ => hg i]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
        integral_mul_tsum_translates hT hs hc hp (hi i))
public def TracePairing (h : Fin N → ℝ → ℝ) : Prop :=
  ∀ i, (∫ x, p.F x * h i x) = ∫ x in p.pieces i, p.ρ x * (p.F x - p.H i x)
theorem balance_of_translates (hT : 0 < T) (hs : p.domain =ᵐ[volume] Ioc c (c + T))
    (hc : Continuous p.F) (hp : Function.Periodic p.F T) (hi : ∀ i, Integrable (h i))
    (hd : p.DensityIdentity T h) (hj : p.TracePairing h) :
    (∫ x in p.domain, p.F x) = (∫ x in p.domain, p.ρ x * p.F x) +
      ∑ i, ∫ x in p.pieces i, p.ρ x * (p.F x - p.H i x) := by
  rw [p.integral_eq_sum_of_translates hT hs hc hp hi hd]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => hj i)
theorem densityIdentity_of_translated_exceptions {bad : Set ℝ} (hb : bad.Countable)
    (hd : ∀ x ∈ p.domain, (∀ k : ℤ, x - k • T ∉ bad) →
      p.ρ x + ∑ i, ∑' k : ℤ, h i (x - k • T) = 1) : p.DensityIdentity T h := by
  apply p.densityIdentity_of_countable (bad := ⋃ k : ℤ, (fun x => x + k • T) '' bad)
    (countable_iUnion fun _ => hb.image _)
  intro x hx hx'
  apply hd x hx
  intro k hbad
  exact hx' (mem_iUnion.mpr ⟨k, x - k • T, hbad, sub_add_cancel _ _⟩)
theorem integrableOn_correction (hr : IntegrableOn p.ρ p.domain)
    (hf : IntegrableOn (fun x => p.ρ x * p.F x) p.domain) (i : Fin N)
    (hc : ContinuousOn (p.H i) (p.pieces i))
    (hb : ∃ C, ∀ x ∈ p.pieces i, ‖p.H i x‖ ≤ C) :
    IntegrableOn (fun x => p.ρ x * (p.F x - p.H i x)) (p.pieces i) := by
  obtain ⟨C, hC⟩ := hb
  have hm := (p.isOpen i).measurableSet
  have hH : IntegrableOn (fun x => p.ρ x * p.H i x) (p.pieces i) :=
    (hr.mono_set (p.inside i)).mul_bdd (hc.aestronglyMeasurable hm)
      ((ae_restrict_mem hm).mono hC)
  simp_rw [mul_sub]
  exact (hf.mono_set (p.inside i)).sub hH
theorem moments_of_translates {n : ℕ} {M : ℝ} (hT : 0 < T)
    (hs : p.domain =ᵐ[volume] Ioc c (c + T)) (hc : Continuous p.F)
    (hp : Function.Periodic p.F T) (hi : ∀ i, Integrable (h i))
    (hd : p.DensityIdentity T h) (hj : p.TracePairing h)
    (hcor : ∀ i, IntegrableOn (fun x => p.ρ x * (p.F x - p.H i x)) (p.pieces i))
    (hmean : (∫ x in p.domain, p.F x) = 2 * Real.pi * (n : ℝ) / Real.exp 1)
    (hcoeff : (∫ x in p.domain, p.ρ x * Real.cos x) = -(Real.pi * (n : ℝ) * M)) :
    p.Moments n M := by
  have hr := p.integrableOn_density_of_translates hT hs hi hd
  have hf := p.integrableOn_density_mul_F hT hc hp hr
  have hcos : IntegrableOn (fun x => p.ρ x * Real.cos x) p.domain :=
    hr.mul_bdd Real.continuous_cos.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa using Real.abs_cos_le_one x)
  refine ⟨?_, hcos, hcor, hmean, hcoeff, p.balance_of_translates hT hs hc hp hi hd hj⟩
  have e : (fun x => p.ρ x * p.ψ x) = fun x => p.ρ x * p.F x + p.ρ x * Real.cos x := by
    funext x
    rw [← mul_add, F, sub_add_cancel]
  rw [e]
  exact hf.add hcos
end Density
section Shift
variable {T c : ℝ} {s : Set ℝ}
theorem periodic_tsum_translates {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (T : ℝ) (h : ℝ → E) : Function.Periodic (fun x => ∑' k : ℤ, h (x - k • T)) T := by
  intro x
  refine Eq.trans ?_ ((Equiv.subRight (1 : ℤ)).tsum_eq (fun k : ℤ => h (x - k • T)))
  apply tsum_congr
  intro k
  change h (x + T - k • T) = h (x - (k - 1) • T)
  rw [sub_smul, one_smul, sub_sub_eq_add_sub]
theorem setIntegral_eq_of_periodic_ae {f g : ℝ → ℝ} (hT : 0 ≤ T)
    (hs : s =ᵐ[volume] Ioc c (c + T)) (hfg : f =ᵐ[volume] g)
    (hg : Function.Periodic g T) :
    (∫ x in s, f x) = ∫ x in (0 : ℝ)..T, f x := by
  rw [Measure.restrict_congr_set hs, ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hT),
    intervalIntegral.integral_congr_ae_restrict (hfg.restrict), hg.intervalIntegral_add_eq c 0,
    zero_add]
  exact intervalIntegral.integral_congr_ae_restrict hfg.symm.restrict
theorem integral_density_mul_of_periodic {N : ℕ} {h : Fin N → ℝ → ℝ} {ρ g : ℝ → ℝ}
    (hT : 0 ≤ T) (hs : s =ᵐ[volume] Ioc c (c + T))
    (hd : ∀ᵐ x, ρ x + ∑ i, ∑' k : ℤ, h i (x - k • T) = 1)
    (hg : Function.Periodic g T) :
    (∫ x in s, ρ x * g x) = ∫ x in (0 : ℝ)..T, ρ x * g x := by
  let r := fun x => 1 - ∑ i, ∑' k : ℤ, h i (x - k • T)
  have hr : Function.Periodic r T := by
    intro x
    exact congrArg (1 - ·) (Finset.sum_congr rfl fun i _ => periodic_tsum_translates T (h i) x)
  apply setIntegral_eq_of_periodic_ae hT hs _ (hr.mul hg)
  exact hd.mono fun x hx => congrArg (· * g x) (eq_sub_iff_add_eq.mpr hx)
theorem mean_of_short_period {n : ℕ} {f : ℝ → ℝ}
    (hs : s =ᵐ[volume] Ioc c (c + 2 * Real.pi * n)) (hc : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi))
    (hm : (∫ x in (0 : ℝ)..2 * Real.pi, f x) = 2 * Real.pi / Real.exp 1) :
    (∫ x in s, f x) = 2 * Real.pi * (n : ℝ) / Real.exp 1 := by
  have e : (n : ℤ) • (2 * Real.pi) = 2 * Real.pi * n := by
    rw [zsmul_eq_mul, Int.cast_natCast, mul_comm]
  have hp' := hp.zsmul n
  rw [e] at hp'
  rw [setIntegral_eq_of_periodic_ae (by positivity) hs (Filter.EventuallyEq.refl _ _) hp']
  have h := hp.intervalIntegral_add_zsmul_eq n 0 (fun a b => hc.intervalIntegrable a b)
  rw [e, zero_add, zero_add, hm, zsmul_eq_mul, Int.cast_natCast] at h
  rw [h]
  ring
end Shift
theorem moments_of_short_period {N n : ℕ} (p : Period N) {c M : ℝ}
    {h : Fin N → ℝ → ℝ} (hn : 1 ≤ n)
    (hs : p.domain =ᵐ[volume] Ioc c (c + 2 * Real.pi * n))
    (hc : Continuous p.F) (hp : Function.Periodic p.F (2 * Real.pi))
    (hi : ∀ i, Integrable (h i))
    (hd : ∀ᵐ x, p.ρ x + ∑ i, ∑' k : ℤ, h i (x - k • (2 * Real.pi * n)) = 1)
    (hj : p.TracePairing h)
    (hH : ∀ i, ContinuousOn (p.H i) (p.pieces i))
    (hb : ∀ i, ∃ C, ∀ x ∈ p.pieces i, ‖p.H i x‖ ≤ C)
    (hmean : (∫ x in (0 : ℝ)..2 * Real.pi, p.F x) = 2 * Real.pi / Real.exp 1)
    (hcoeff : (∫ x in (0 : ℝ)..2 * Real.pi * n, p.ρ x * Real.cos x) =
      -(Real.pi * (n : ℝ) * M)) : p.Moments n M := by
  have hT : 0 < 2 * Real.pi * n := by positivity
  have hper : Function.Periodic p.F (2 * Real.pi * n) := by
    simpa only [nsmul_eq_mul, mul_comm (n : ℝ)] using hp.nsmul n
  have hcos : Function.Periodic Real.cos (2 * Real.pi * n) := by
    simpa only [nsmul_eq_mul, mul_comm (n : ℝ)] using Real.cos_periodic.nsmul n
  have hd' : p.DensityIdentity (2 * Real.pi * n) h := ae_restrict_of_ae hd
  have hr := p.integrableOn_density_of_translates hT hs hi hd'
  have hf := p.integrableOn_density_mul_F hT hc hper hr
  exact p.moments_of_translates hT hs hc hper hi hd' hj
    (fun i => p.integrableOn_correction hr hf i (hH i) (hb i))
    (mean_of_short_period hs hc hp hmean)
    ((integral_density_mul_of_periodic hT.le hs hd hcos).trans hcoeff)
end Krzyz.Period
end

-- === MOD 125: Krzyz.Data ===
noncomputable section
open Set MeasureTheory
namespace Krzyz.Phase.Graph.Reps
variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {g : Graph a n} (s : g.Reps)
public def data (ψ : ℝ → ℝ) : Period N where
  domain := Ioc s.c (s.c + period n)
  measurable := measurableSet_Ioc
  pieces := s.pieces
  inside := s.inside
  isOpen := fun _ => isOpen_Ioo
  pairwise := s.pairwise
  ρ := g.ρ
  ψ := ψ
  H := fun i => Average.H (s.L i) (s.R i) (fun x => ψ x - Real.cos x)
theorem comparison {ψ : ℝ → ℝ} (hp : ∀ t, 0 ≤ ψ t)
    (hlower : ∀ l r x : ℝ, x ∈ Ioo l r →
      0 ≤ Average.correction (fun t => ψ t - Real.cos t) ψ l r x) :
    (s.data ψ).Comparison where
  density _ _ hx := g.ρ_pos (g.regular_above (s.positive hx))
  outside x _ := mul_nonneg (g.ρ_nonneg x) (hp x)
  lower i x hx := hlower (s.L i) (s.R i) x hx
end Krzyz.Phase.Graph.Reps
end

-- === MOD 126: Krzyz.HarmonicSeries ===
noncomputable section
open Complex Filter Topology Set Metric
namespace Krzyz.HarmonicSeries
open Krzyz.Slit (upper upper_open)
theorem derivative_identity_core (X S : ℂ → ℂ)
    (hX : DiffContOnCl ℂ X Krzyz.Slit.upper) (hS : DiffContOnCl ℂ S Krzyz.Slit.upper)
    (hbound : ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(X z - z + S z).im| ≤ C)
    (htrace : ∀ t : ℝ, (X t - t + S t).im = 0)
    (z : ℂ) (hz : z ∈ Krzyz.Slit.upper) : deriv X z + deriv S z = 1 := by
  let D : ℂ → ℂ := fun z => X z - z + S z
  have hD : DiffContOnCl ℂ D Krzyz.Slit.upper := by
    exact (hX.sub differentiable_id.diffContOnCl).add hS
  obtain ⟨c, hc⟩ := Krzyz.HalfPlane.real_constant hD hbound htrace
  have hEq : D =ᶠ[𝓝 z] fun _ => (c : ℂ) := by
    filter_upwards [upper_open.mem_nhds hz] with w hw
    exact hc w hw
  have hzero : deriv D z = 0 := by rw [hEq.deriv_eq]; simp
  have hx := hX.differentiableAt upper_open hz
  have hs := hS.differentiableAt upper_open hz
  have hder : deriv D z = deriv X z - 1 + deriv S z := by
    change deriv ((X - id) + S) z = deriv X z - 1 + deriv S z
    rw [deriv_add (hx.sub differentiableAt_id) hs,
      deriv_sub hx differentiableAt_id, deriv_id]
  rw [hder] at hzero
  linear_combination hzero
public def shifted (T : ℝ) (k : ℤ) (z : ℂ) : ℂ := z - ((k : ℝ) * T : ℂ)
public def term (Z : ℂ → ℂ) (T : ℝ) (k : ℤ) (z : ℂ) : ℂ :=
  Z (shifted T k z) - ((Z (shifted T k 0)).re : ℂ)
public def series (Z : ℂ → ℂ) (T : ℝ) (z : ℂ) : ℂ := ∑' k : ℤ, term Z T k z
public def totalSeries {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ) (z : ℂ) : ℂ :=
  ∑ i, series (Z i) T z
private lemma shifted_im (T : ℝ) (k : ℤ) (z : ℂ) : (shifted T k z).im = z.im := by
  simp [shifted]
private lemma term_diffContOnCl (Z : ℂ → ℂ) (T : ℝ) (k : ℤ)
    (hZ : DiffContOnCl ℂ Z Krzyz.Slit.upper) : DiffContOnCl ℂ (term Z T k) Krzyz.Slit.upper := by
  have hshift : DiffContOnCl ℂ (shifted T k) Krzyz.Slit.upper := by
    exact (differentiable_id.sub_const _).diffContOnCl
  have hmap : MapsTo (shifted T k) Krzyz.Slit.upper Krzyz.Slit.upper := by
    intro z hz
    simpa [Krzyz.Slit.upper, shifted_im] using hz
  exact (hZ.comp hshift hmap).sub_const _
public def LocalMajorant (Z : ℂ → ℂ) (T : ℝ) : Prop :=
  ∀ z : ℂ, 0 ≤ z.im → ∃ r > (0 : ℝ), ∃ u : ℤ → ℝ,
    Summable u ∧ ∀ k : ℤ, ∀ w ∈ ball z r, 0 ≤ w.im → ‖term Z T k w‖ ≤ u k
private lemma series_diffContOnCl (Z : ℂ → ℂ) (T : ℝ)
    (hZ : DiffContOnCl ℂ Z Krzyz.Slit.upper) (hM : LocalMajorant Z T) :
    DiffContOnCl ℂ (series Z T) Krzyz.Slit.upper := by
  have hdiff : DifferentiableOn ℂ (series Z T) Krzyz.Slit.upper := by
    apply differentiableOn_of_locally_differentiableOn
    intro z hz
    obtain ⟨r, hr, u, hu, hm⟩ := hM z hz.le
    refine ⟨ball z r, isOpen_ball, mem_ball_self hr, ?_⟩
    apply differentiableOn_tsum_of_summable_norm hu
    · intro k
      exact (term_diffContOnCl Z T k hZ).differentiableOn.mono inter_subset_left
    · exact upper_open.inter isOpen_ball
    · intro k w hw
      exact hm k w hw.2 (by exact hw.1.le)
  have hcont : ContinuousOn (series Z T) (closure Krzyz.Slit.upper) := by
    apply continuousOn_of_locally_continuousOn
    intro z hz
    have hi : 0 ≤ z.im := by simpa [Krzyz.Slit.upper, closure_setOfPred_lt_im] using hz
    obtain ⟨r, hr, u, hu, hm⟩ := hM z hi
    refine ⟨ball z r, isOpen_ball, mem_ball_self hr, ?_⟩
    apply continuousOn_tsum
    · intro k
      exact (term_diffContOnCl Z T k hZ).continuousOn.mono inter_subset_left
    · exact hu
    · intro k w hw
      have hwi : 0 ≤ w.im := by simpa [Krzyz.Slit.upper, closure_setOfPred_lt_im] using hw.1
      exact hm k w hw.2 hwi
  exact ⟨hdiff, hcont⟩
private lemma totalSeries_diffContOnCl {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) Krzyz.Slit.upper)
    (hM : ∀ i, LocalMajorant (Z i) T) :
    DiffContOnCl ℂ (totalSeries Z T) Krzyz.Slit.upper := by
  constructor
  · exact DifferentiableOn.fun_sum (fun i _ =>
      (series_diffContOnCl (Z i) T (hZ i) (hM i)).differentiableOn)
  · exact continuousOn_finsetSum _ (fun i _ =>
      (series_diffContOnCl (Z i) T (hZ i) (hM i)).continuousOn)
private lemma deriv_term (Z : ℂ → ℂ) (T : ℝ) (k : ℤ)
    (hZ : DiffContOnCl ℂ Z Krzyz.Slit.upper) (z : ℂ) (hz : z ∈ Krzyz.Slit.upper) :
    deriv (term Z T k) z = deriv Z (shifted T k z) := by
  have hsh : shifted T k z ∈ Krzyz.Slit.upper := by simpa [Krzyz.Slit.upper, shifted_im] using hz
  have hZ' := (hZ.differentiableAt upper_open hsh).hasDerivAt
  have hshift : HasDerivAt (shifted T k) 1 z := by
    change HasDerivAt (fun x : ℂ => x - ((k : ℝ) * T : ℂ)) 1 z
    exact (hasDerivAt_id z).sub_const _
  have hterm : HasDerivAt (term Z T k) (deriv Z (shifted T k z)) z := by
    change HasDerivAt
      (fun x : ℂ => Z (shifted T k x) - ((Z (shifted T k 0)).re : ℂ))
      (deriv Z (shifted T k z)) z
    simpa only [Function.comp_def, mul_one] using
      (hZ'.comp z hshift).sub_const ((Z (shifted T k 0)).re : ℂ)
  exact hterm.deriv
private lemma hasSum_deriv_series (Z : ℂ → ℂ) (T : ℝ)
    (hZ : DiffContOnCl ℂ Z Krzyz.Slit.upper) (hM : LocalMajorant Z T)
    (z : ℂ) (hz : z ∈ Krzyz.Slit.upper) :
    HasSum (fun k : ℤ => deriv Z (shifted T k z)) (deriv (series Z T) z) := by
  obtain ⟨r, hr, u, hu, hm⟩ := hM z hz.le
  have hsum := Complex.hasSum_deriv_of_summable_norm (U := Krzyz.Slit.upper ∩ ball z r)
    (F := fun k : ℤ => term Z T k) hu
    (fun k => (term_diffContOnCl Z T k hZ).differentiableOn.mono inter_subset_left)
    (upper_open.inter isOpen_ball)
    (fun k w hw => hm k w hw.2 hw.1.le)
    ⟨hz, mem_ball_self hr⟩
  have heq : (fun k : ℤ => deriv (term Z T k) z) =
      (fun k : ℤ => deriv Z (shifted T k z)) := by
    funext k
    exact deriv_term Z T k hZ z hz
  rw [heq] at hsum
  exact hsum
private lemma deriv_totalSeries {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) Krzyz.Slit.upper)
    (hM : ∀ i, LocalMajorant (Z i) T)
    (z : ℂ) (hz : z ∈ Krzyz.Slit.upper) :
    deriv (totalSeries Z T) z =
      ∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z) := by
  change deriv (fun z => ∑ i, series (Z i) T z) z = _
  rw [deriv_fun_sum (fun i _ =>
    (series_diffContOnCl (Z i) T (hZ i) (hM i)).differentiableAt upper_open hz)]
  apply Finset.sum_congr rfl
  intro i _
  exact (hasSum_deriv_series (Z i) T (hZ i) (hM i) z hz).tsum_eq.symm
private lemma series_summable_at (Z : ℂ → ℂ) (T : ℝ)
    (hM : LocalMajorant Z T) (t : ℝ) :
    Summable (fun k : ℤ => term Z T k t) := by
  obtain ⟨r, hr, u, hu, hm⟩ := hM t (by simp)
  exact Summable.of_norm_bounded hu (fun k => hm k t (mem_ball_self hr) (by simp))
private lemma totalSeries_boundary_im {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hM : ∀ i, LocalMajorant (Z i) T) (t : ℝ) :
    (totalSeries Z T t).im =
      ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im := by
  simp only [totalSeries, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [series, Complex.im_tsum (series_summable_at (Z i) T (hM i) t)]
  congr 1
  funext k
  simp [term]
theorem periodic_derivative_identity {N : ℕ} (X : ℂ → ℂ)
    (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hX : DiffContOnCl ℂ X Krzyz.Slit.upper)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) Krzyz.Slit.upper)
    (hM : ∀ i, LocalMajorant (Z i) T)
    (hBX : ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(X z - z).im| ≤ C)
    (hBS : ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(totalSeries Z T z).im| ≤ C)
    (htrace : ∀ t : ℝ,
      (X t - t).im + ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im = 0)
    (z : ℂ) (hz : z ∈ Krzyz.Slit.upper) :
    deriv X z + ∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z) = 1 := by
  have hS := totalSeries_diffContOnCl Z T hZ hM
  have hbound : ∃ C : ℝ, ∀ w ∈ Krzyz.Slit.upper,
      |(X w - w + totalSeries Z T w).im| ≤ C := by
    obtain ⟨C, hC⟩ := hBX
    obtain ⟨B, hB⟩ := hBS
    refine ⟨C + B, ?_⟩
    intro w hw
    rw [Complex.add_im]
    exact (abs_add_le _ _).trans (add_le_add (hC w hw) (hB w hw))
  have hboundary : ∀ t : ℝ, (X t - t + totalSeries Z T t).im = 0 := by
    intro t
    rw [Complex.add_im, totalSeries_boundary_im Z T hM t]
    exact htrace t
  have hcore := derivative_identity_core X (totalSeries Z T) hX hS hbound hboundary z hz
  rwa [deriv_totalSeries Z T hZ hM z hz] at hcore
theorem periodic_derivative_tendsto {N : ℕ} (X : ℂ → ℂ)
    (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hX : DiffContOnCl ℂ X Krzyz.Slit.upper)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) Krzyz.Slit.upper)
    (hM : ∀ i, LocalMajorant (Z i) T)
    (hBX : ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(X z - z).im| ≤ C)
    (hBS : ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(totalSeries Z T z).im| ≤ C)
    (htrace : ∀ t : ℝ,
      (X t - t).im + ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im = 0)
    (t : ℝ) :
    Tendsto (fun z : ℂ => deriv X z +
      ∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z))
      (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (1 : ℂ)) := by
  apply tendsto_def.mpr
  intro S hS
  filter_upwards [self_mem_nhdsWithin] with z hz
  change deriv X z + (∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z)) ∈ S
  rw [periodic_derivative_identity X Z T hX hZ hM hBX hBS htrace z hz]
  exact mem_of_mem_nhds hS
public def LocalDerivativeMajorantAt {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ) (t : ℝ) : Prop :=
  ∀ i, ∃ r > (0 : ℝ), ∃ u : ℤ → ℝ, Summable u ∧
    ∀ k : ℤ, ∀ z ∈ ball (t : ℂ) r, z ∈ Krzyz.Slit.upper →
      ‖deriv (Z i) (shifted T k z)‖ ≤ u k
private lemma tendsto_deriv_series_at {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (t : ℝ) (d : Fin N → ℤ → ℂ)
    (hDM : LocalDerivativeMajorantAt Z T t)
    (hDlim : ∀ i k, Tendsto (fun z : ℂ => deriv (Z i) (shifted T k z))
      (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (d i k))) :
    Tendsto (fun z : ℂ => ∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z))
      (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (∑ i, ∑' k : ℤ, d i k)) := by
  apply tendsto_finsetSum
  intro i _
  obtain ⟨r, hr, u, hu, hm⟩ := hDM i
  apply tendsto_tsum_of_dominated_convergence hu (hDlim i)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (t : ℂ) hr),
    self_mem_nhdsWithin] with z hzball hzupper
  exact fun k => hm k z hzball hzupper
theorem periodic_derivative_boundary_real {N : ℕ} (X : ℂ → ℂ)
    (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hX : DiffContOnCl ℂ X Krzyz.Slit.upper)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) Krzyz.Slit.upper)
    (hM : ∀ i, LocalMajorant (Z i) T)
    (hBX : ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(X z - z).im| ≤ C)
    (hBS : ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(totalSeries Z T z).im| ≤ C)
    (htrace : ∀ t : ℝ,
      (X t - t).im + ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im = 0)
    (t : ℝ) (dX : ℂ) (d : Fin N → ℤ → ℂ)
    (hXlim : Tendsto (fun z : ℂ => deriv X z) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 dX))
    (hDM : LocalDerivativeMajorantAt Z T t)
    (hDlim : ∀ i k, Tendsto (fun z : ℂ => deriv (Z i) (shifted T k z))
      (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (d i k))) :
    dX.re + ∑ i, ∑' k : ℤ, (d i k).re = 1 := by
  let : NeBot (𝓝[Krzyz.Slit.upper] (t : ℂ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (Krzyz.HalfPlane.real_mem t)
  have hlimit := hXlim.add (tendsto_deriv_series_at Z T t d hDM hDlim)
  have hconst := periodic_derivative_tendsto X Z T hX hZ hM hBX hBS htrace t
  have heq : dX + ∑ i, ∑' k : ℤ, d i k = 1 := tendsto_nhds_unique hlimit hconst
  have hre := congrArg Complex.re heq
  simp only [Complex.add_re, Complex.re_sum, Complex.one_re] at hre
  have hsum (i : Fin N) : Summable (fun k : ℤ => d i k) := by
    obtain ⟨r, hr, u, hu, hm⟩ := hDM i
    have hbound (k : ℤ) : ‖d i k‖ ≤ u k := by
      apply le_of_tendsto (tendsto_norm.comp (hDlim i k))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (t : ℂ) hr),
        self_mem_nhdsWithin] with z hzball hzupper
      exact hm k z hzball hzupper
    exact hu.of_norm_bounded hbound
  simpa only [Complex.re_tsum (hsum _)] using hre
public def partialSum {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (S : Finset ℤ) (z : ℂ) : ℂ :=
  ∑ i, ∑ k ∈ S, term (Z i) T k z
private lemma partial_diffContOnCl {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) Krzyz.Slit.upper) (S : Finset ℤ) :
    DiffContOnCl ℂ (partialSum Z T S) Krzyz.Slit.upper := by
  constructor
  · exact DifferentiableOn.fun_sum (fun i _ =>
      DifferentiableOn.fun_sum (fun k _ =>
        (term_diffContOnCl (Z i) T k (hZ i)).differentiableOn))
  · exact continuousOn_finsetSum _ (fun i _ =>
      continuousOn_finsetSum _ (fun k _ =>
        (term_diffContOnCl (Z i) T k (hZ i)).continuousOn))
private lemma partial_im {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (S : Finset ℤ) (z : ℂ) :
    (partialSum Z T S z).im = ∑ i, ∑ k ∈ S, (Z i (shifted T k z)).im := by
  simp [partialSum, term, Complex.im_sum]
private lemma series_summable_on_closed (Z : ℂ → ℂ) (T : ℝ)
    (hM : LocalMajorant Z T) (z : ℂ) (hz : 0 ≤ z.im) :
    Summable (fun k : ℤ => term Z T k z) := by
  obtain ⟨r, hr, u, hu, hm⟩ := hM z hz
  exact hu.of_norm_bounded (fun k => hm k z (mem_ball_self hr) hz)
private lemma partial_tendsto_total {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hM : ∀ i, LocalMajorant (Z i) T) (z : ℂ) (hz : 0 ≤ z.im) :
    Tendsto (fun S : Finset ℤ => partialSum Z T S z) atTop (𝓝 (totalSeries Z T z)) := by
  apply tendsto_finsetSum
  intro i _
  exact (series_summable_on_closed (Z i) T (hM i) z hz).hasSum
theorem totalSeries_im_bounded_of_partial {N : ℕ} (Z : Fin N → ℂ → ℂ) (T : ℝ)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) Krzyz.Slit.upper)
    (hM : ∀ i, LocalMajorant (Z i) T)
    (hZbound : ∀ i, ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(Z i z).im| ≤ C)
    (B : ℝ) (hpartial : ∀ S : Finset ℤ, ∀ t : ℝ,
      |(partialSum Z T S t).im| ≤ B) :
    ∀ z ∈ Krzyz.Slit.upper, |(totalSeries Z T z).im| ≤ B := by
  classical
  choose C hC using hZbound
  have hpart (S : Finset ℤ) (z : ℂ) (hz : z ∈ Krzyz.Slit.upper) :
      |(partialSum Z T S z).im| ≤ B := by
    have hD := partial_diffContOnCl Z T hZ S
    have hinside : ∃ A : ℝ, ∀ w ∈ Krzyz.Slit.upper, (partialSum Z T S w).im ≤ A := by
      refine ⟨∑ i, ∑ k ∈ S, C i, ?_⟩
      intro w hw
      rw [partial_im]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      have hs : shifted T k w ∈ Krzyz.Slit.upper := by simpa [Krzyz.Slit.upper, shifted_im] using hw
      exact (le_abs_self _).trans (hC i _ hs)
    have hline : ∀ t : ℝ, (partialSum Z T S t).im ≤ B :=
      fun t => (le_abs_self _).trans (hpartial S t)
    have hplus := Krzyz.HalfPlane.weak hD hinside hline (show 0 ≤ z.im from hz.le)
    have hminus : ∃ A : ℝ, ∀ w ∈ Krzyz.Slit.upper, ((-partialSum Z T S) w).im ≤ A := by
      refine ⟨∑ i, ∑ k ∈ S, C i, ?_⟩
      intro w hw
      rw [Pi.neg_apply, Complex.neg_im, partial_im]
      simp only [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      have hs : shifted T k w ∈ Krzyz.Slit.upper := by simpa [Krzyz.Slit.upper, shifted_im] using hw
      exact (neg_le_abs _).trans (hC i _ hs)
    have hlineNeg : ∀ t : ℝ, ((-partialSum Z T S) t).im ≤ B := by
      intro t
      simpa using (neg_le_abs (partialSum Z T S t).im).trans (hpartial S t)
    have hneg := Krzyz.HalfPlane.weak hD.neg hminus hlineNeg (show 0 ≤ z.im from hz.le)
    apply abs_le.mpr
    constructor
    · simp only [Pi.neg_apply, Complex.neg_im] at hneg
      linarith
    · exact hplus
  intro z hz
  have hlim := partial_tendsto_total Z T hM z hz.le
  have hlimabs : Tendsto (fun S : Finset ℤ => |(partialSum Z T S z).im|)
      atTop (𝓝 |(totalSeries Z T z).im|) :=
    (continuous_abs.comp continuous_im).continuousAt.tendsto.comp hlim
  exact le_of_tendsto hlimabs (Eventually.of_forall fun S => hpart S z hz)
public structure FarBounds (Z : ℂ → ℂ) where
  C : ℝ
  R : ℝ
  Cpos : 0 < C
  Rpos : 0 < R
  differentiable : ∀ q : ℂ, R ≤ ‖q‖ → DifferentiableAt ℂ Z q
  deriv_le : ∀ q : ℂ, R ≤ ‖q‖ → ‖deriv Z q‖ ≤ C / ‖q‖ ^ 2
  im_le : ∀ q : ℂ, R ≤ ‖q‖ → |(Z q).im| ≤ C * (|q.im| + 1) / ‖q‖ ^ 2
private lemma norm_shifted_zero (T : ℝ) (hT : 0 ≤ T) (k : ℤ) :
    ‖shifted T k 0‖ = |(k : ℝ)| * T := by
  simp [shifted, Complex.norm_real, abs_of_nonneg hT]
private lemma far_norm_in_ball (T M : ℝ) (hT : 0 ≤ T) (_hM : 0 ≤ M)
    (k : ℤ) (hfar : 2 * M ≤ |(k : ℝ)| * T)
    {q : ℂ} (hq : q ∈ closedBall (shifted T k 0) M) :
    |(k : ℝ)| * T / 2 ≤ ‖q‖ := by
  have hd : ‖q - shifted T k 0‖ ≤ M := by
    simpa [mem_closedBall, dist_eq_norm] using hq
  have hn : ‖shifted T k 0‖ ≤ ‖q - shifted T k 0‖ + ‖q‖ := by
    calc
      ‖shifted T k 0‖ = ‖-(q - shifted T k 0) + q‖ := by congr 1; abel
      _ ≤ ‖-(q - shifted T k 0)‖ + ‖q‖ := norm_add_le _ _
      _ = ‖q - shifted T k 0‖ + ‖q‖ := by rw [norm_neg]
  rw [norm_shifted_zero T hT k] at hn
  linarith
private lemma term_far_bound (Z : ℂ → ℂ) (b : FarBounds Z)
    (T M : ℝ) (hT : 0 < T) (hM : 0 ≤ M)
    (k : ℤ) (hlarge : 2 * (M + b.R) ≤ |(k : ℝ)| * T)
    (w : ℂ) (hw : ‖w‖ ≤ M) :
    ‖term Z T k w‖ ≤
      (b.C / (|(k : ℝ)| * T / 2) ^ 2) * M +
        b.C / (|(k : ℝ)| * T) ^ 2 := by
  let p := shifted T k 0
  let q := shifted T k w
  let r := |(k : ℝ)| * T
  have hrpos : 0 < r := by dsimp [r] at *; linarith [b.Rpos]
  have hhalf : 0 < r / 2 := by linarith
  have hrM : 2 * M ≤ r := by dsimp [r] at *; linarith [b.Rpos]
  have hrR : b.R ≤ r / 2 := by dsimp [r] at *; linarith [hM]
  have hp : p ∈ closedBall p M := by simp [hM]
  have hq : q ∈ closedBall p M := by
    simp only [mem_closedBall, dist_eq_norm]
    have heq : q - p = w := by dsimp [q, p, shifted]; ring
    simpa [heq] using hw
  have hfar (x : ℂ) (hx : x ∈ closedBall p M) : r / 2 ≤ ‖x‖ :=
    far_norm_in_ball T M hT.le hM k hrM hx
  have hZdiff (x : ℂ) (hx : x ∈ closedBall p M) : DifferentiableAt ℂ Z x :=
    b.differentiable x (hrR.trans (hfar x hx))
  have hZderiv (x : ℂ) (hx : x ∈ closedBall p M) :
      ‖deriv Z x‖ ≤ b.C / (r / 2) ^ 2 := by
    have h0 := b.deriv_le x (hrR.trans (hfar x hx))
    have hsq : (r / 2) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [hfar x hx]
    exact h0.trans (div_le_div_of_nonneg_left b.Cpos.le (sq_pos_of_pos hhalf) hsq)
  have hmean : ‖Z q - Z p‖ ≤ (b.C / (r / 2) ^ 2) * ‖q - p‖ :=
    (convex_closedBall p M).norm_image_sub_le_of_norm_deriv_le hZdiff hZderiv hp hq
  have hdist : ‖q - p‖ ≤ M := by simpa [mem_closedBall, dist_eq_norm] using hq
  have hmean' : ‖Z q - Z p‖ ≤ (b.C / (r / 2) ^ 2) * M :=
    hmean.trans (mul_le_mul_of_nonneg_left hdist (div_nonneg b.Cpos.le (sq_nonneg _)))
  have him : |(Z p).im| ≤ b.C / r ^ 2 := by
    have h0 := b.im_le p (hrR.trans (hfar p hp))
    have hpim : p.im = 0 := by simp [p, shifted]
    have hpnorm : ‖p‖ = r := norm_shifted_zero T hT.le k
    simpa [hpim, hpnorm] using h0
  have hiden : Z p - ((Z p).re : ℂ) = ((Z p).im : ℂ) * I := by
    apply Complex.ext <;> simp
  have hnorm : ‖Z p - ((Z p).re : ℂ)‖ = |(Z p).im| := by
    rw [hiden, norm_mul]
    simp
  calc
    ‖term Z T k w‖ = ‖(Z q - Z p) + (Z p - ((Z p).re : ℂ))‖ := by
      unfold term
      change ‖Z q - ((Z p).re : ℂ)‖ = _
      congr 1
      abel
    _ ≤ ‖Z q - Z p‖ + ‖Z p - ((Z p).re : ℂ)‖ := norm_add_le _ _
    _ = ‖Z q - Z p‖ + |(Z p).im| := by rw [hnorm]
    _ ≤ (b.C / (r / 2) ^ 2) * M + b.C / r ^ 2 := add_le_add hmean' him
    _ = (b.C / (|(k : ℝ)| * T / 2) ^ 2) * M +
          b.C / (|(k : ℝ)| * T) ^ 2 := rfl
private lemma term_far_pseries (Z : ℂ → ℂ) (b : FarBounds Z)
    (T M : ℝ) (hT : 0 < T) (hM : 0 ≤ M)
    (k : ℤ) (hlarge : 2 * (M + b.R) ≤ |(k : ℝ)| * T)
    (w : ℂ) (hw : ‖w‖ ≤ M) :
    ‖term Z T k w‖ ≤ ((4 * b.C * M + b.C) / T ^ 2) / (k : ℝ) ^ 2 := by
  have h := term_far_bound Z b T M hT hM k hlarge w hw
  have hk : (k : ℝ) ≠ 0 := by
    intro he
    rw [he, abs_zero, zero_mul] at hlarge
    linarith [b.Rpos]
  have hT0 : T ≠ 0 := hT.ne'
  calc
    ‖term Z T k w‖ ≤ (b.C / (|(k : ℝ)| * T / 2) ^ 2) * M +
        b.C / (|(k : ℝ)| * T) ^ 2 := h
    _ = ((4 * b.C * M + b.C) / T ^ 2) / (k : ℝ) ^ 2 := by
      rw [mul_pow, sq_abs]
      field_simp
      simp only [sq_abs]
      ring
theorem localMajorant_of_farBounds (Z : ℂ → ℂ) (T : ℝ) (hT : 0 < T)
    (hZ : DiffContOnCl ℂ Z Krzyz.Slit.upper) (b : FarBounds Z) : LocalMajorant Z T := by
  intro z hz
  let M : ℝ := ‖z‖ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcast : Tendsto (fun k : ℤ => (k : ℝ)) cofinite (Bornology.cobounded ℝ) := by
    rw [Int.cofinite_eq]
    exact tendsto_intCast_atBot_sup_atTop_cobounded
  have hnorm : Tendsto (fun k : ℤ => |(k : ℝ)|) cofinite atTop := by
    simpa [Real.norm_eq_abs] using tendsto_norm_atTop_iff_cobounded.mpr hcast
  have hev : ∀ᶠ k : ℤ in cofinite, 2 * (M + b.R) ≤ |(k : ℝ)| * T := by
    have he := (tendsto_atTop.1 hnorm) (2 * (M + b.R) / T)
    filter_upwards [he] with k hk
    exact (div_le_iff₀ hT).mp hk
  have hbad : {k : ℤ | ¬ 2 * (M + b.R) ≤ |(k : ℝ)| * T}.Finite :=
    Filter.eventually_cofinite.mp hev
  let F : Finset ℤ := hbad.toFinset
  let K : Set ℂ := closedBall z 1 ∩ closure Krzyz.Slit.upper
  have hK : IsCompact K :=
    (isCompact_closedBall z 1).inter_right isClosed_closure
  have hBk (k : ℤ) : ∃ B : ℝ, ∀ w ∈ K, ‖term Z T k w‖ ≤ B := by
    have ht : ContinuousOn (term Z T k) K :=
      (term_diffContOnCl Z T k hZ).continuousOn.mono (by
        intro w hw
        exact hw.2)
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
      (hK.image_of_continuousOn ht).isBounded
    refine ⟨B, ?_⟩
    intro w hw
    exact hB _ ⟨w, hw, rfl⟩
  choose B hB using hBk
  let D : ℝ := (4 * b.C * M + b.C) / T ^ 2
  let u : ℤ → ℝ := fun k => if k ∈ F then B k else D / (k : ℝ) ^ 2
  have hp : Summable (fun k : ℤ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hpD : Summable (fun k : ℤ => D / (k : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using hp.mul_left D
  have hu : Summable u := by
    apply hpD.congr_cofinite
    filter_upwards [F.eventually_cofinite_notMem] with k hk
    simp [u, hk]
  refine ⟨1, by norm_num, u, hu, ?_⟩
  intro k w hw hwi
  have hwclosed : w ∈ K := by
    have hwball : w ∈ closedBall z 1 := ball_subset_closedBall hw
    have hwupper : w ∈ closure Krzyz.Slit.upper := by
      simpa [Krzyz.Slit.upper, closure_setOfPred_lt_im] using hwi
    exact ⟨hwball, hwupper⟩
  by_cases hk : k ∈ F
  · simpa [u, hk] using hB k w hwclosed
  · have hlarge : 2 * (M + b.R) ≤ |(k : ℝ)| * T := by
      by_contra hnot
      exact hk (hbad.mem_toFinset.mpr hnot)
    have hwM : ‖w‖ ≤ M := by
      have hd : ‖w - z‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw
      calc
        ‖w‖ = ‖(w - z) + z‖ := by simp
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ M := by dsimp [M]; linarith
    simpa [u, hk, D] using term_far_pseries Z b T M hT hM k hlarge w hwM
private lemma deriv_far_pseries (Z : ℂ → ℂ) (b : FarBounds Z)
    (T M : ℝ) (hT : 0 < T) (hM : 0 ≤ M)
    (k : ℤ) (hlarge : 2 * (M + b.R) ≤ |(k : ℝ)| * T)
    (z : ℂ) (hz : ‖z‖ ≤ M) :
    ‖deriv Z (shifted T k z)‖ ≤ (4 * b.C / T ^ 2) / (k : ℝ) ^ 2 := by
  let q := shifted T k z
  let p := shifted T k 0
  let r := |(k : ℝ)| * T
  have hM2 : 2 * M ≤ r := by dsimp [r] at *; linarith [b.Rpos]
  have hR2 : b.R ≤ r / 2 := by dsimp [r] at *; linarith [hM]
  have hq : q ∈ closedBall p M := by
    have heq : q - p = z := by dsimp [q, p, shifted]; ring
    simpa [mem_closedBall, dist_eq_norm, heq] using hz
  have hnorm : r / 2 ≤ ‖q‖ := far_norm_in_ball T M hT.le hM k hM2 hq
  have hrpos : 0 < r / 2 := lt_of_lt_of_le b.Rpos hR2
  have h0 := b.deriv_le q (hR2.trans hnorm)
  have hsq : (r / 2) ^ 2 ≤ ‖q‖ ^ 2 := by nlinarith
  have h1 : ‖deriv Z q‖ ≤ b.C / (r / 2) ^ 2 :=
    h0.trans (div_le_div_of_nonneg_left b.Cpos.le (sq_pos_of_pos hrpos) hsq)
  have hk : (k : ℝ) ≠ 0 := by
    intro he
    rw [he, abs_zero, zero_mul] at hlarge
    linarith [b.Rpos]
  have hT0 : T ≠ 0 := hT.ne'
  calc
    ‖deriv Z (shifted T k z)‖ ≤ b.C / (r / 2) ^ 2 := h1
    _ = (4 * b.C / T ^ 2) / (k : ℝ) ^ 2 := by
      dsimp [r]
      rw [div_pow, mul_pow]
      field_simp
      simp only [sq_abs]
      ring
theorem localDerivativeMajorantAt_of_farBounds {N : ℕ}
    (Z : Fin N → ℂ → ℂ) (T : ℝ) (hT : 0 < T)
    (b : ∀ i, FarBounds (Z i)) (t : ℝ) (d : Fin N → ℤ → ℂ)
    (hDlim : ∀ i k, Tendsto (fun z : ℂ => deriv (Z i) (shifted T k z))
      (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (d i k))) :
    LocalDerivativeMajorantAt Z T t := by
  intro i
  let M : ℝ := ‖(t : ℂ)‖ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hcast : Tendsto (fun k : ℤ => (k : ℝ)) cofinite (Bornology.cobounded ℝ) := by
    rw [Int.cofinite_eq]
    exact tendsto_intCast_atBot_sup_atTop_cobounded
  have hnorm : Tendsto (fun k : ℤ => |(k : ℝ)|) cofinite atTop := by
    simpa [Real.norm_eq_abs] using tendsto_norm_atTop_iff_cobounded.mpr hcast
  have hev : ∀ᶠ k : ℤ in cofinite, 2 * (M + (b i).R) ≤ |(k : ℝ)| * T := by
    have he := (tendsto_atTop.1 hnorm) (2 * (M + (b i).R) / T)
    filter_upwards [he] with k hk
    exact (div_le_iff₀ hT).mp hk
  have hbad : {k : ℤ | ¬ 2 * (M + (b i).R) ≤ |(k : ℝ)| * T}.Finite :=
    Filter.eventually_cofinite.mp hev
  let F : Finset ℤ := hbad.toFinset
  have hnear (k : ℤ) : ∀ᶠ z : ℂ in 𝓝[Krzyz.Slit.upper] (t : ℂ),
      ‖deriv (Z i) (shifted T k z)‖ ≤ ‖d i k‖ + 1 := by
    have he := (tendsto_norm.comp (hDlim i k)).eventually
      (eventually_lt_nhds (by linarith : ‖d i k‖ < ‖d i k‖ + 1))
    exact he.mono (fun _ hz => hz.le)
  have hfinite : ∀ᶠ z : ℂ in 𝓝[Krzyz.Slit.upper] (t : ℂ), ∀ k ∈ F,
      ‖deriv (Z i) (shifted T k z)‖ ≤ ‖d i k‖ + 1 :=
    (Filter.eventually_all_finset F).mpr (fun k _ => hnear k)
  obtain ⟨r, hr, hrbound⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp hfinite)
  let r' : ℝ := min r 1
  have hr' : 0 < r' := lt_min hr (by norm_num)
  let D : ℝ := 4 * (b i).C / T ^ 2
  let u : ℤ → ℝ := fun k => if k ∈ F then ‖d i k‖ + 1 else D / (k : ℝ) ^ 2
  have hp : Summable (fun k : ℤ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_int_pow.mpr (by norm_num)
  have hpD : Summable (fun k : ℤ => D / (k : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using hp.mul_left D
  have hu : Summable u := by
    apply hpD.congr_cofinite
    filter_upwards [F.eventually_cofinite_notMem] with k hk
    simp [u, hk]
  refine ⟨r', hr', u, hu, ?_⟩
  intro k z hz hzupper
  have hzball : z ∈ ball (t : ℂ) r := ball_subset_ball (min_le_left _ _) hz
  by_cases hk : k ∈ F
  · simpa [u, hk] using hrbound z hzball hzupper k hk
  · have hlarge : 2 * (M + (b i).R) ≤ |(k : ℝ)| * T := by
      by_contra hnot
      exact hk (hbad.mem_toFinset.mpr hnot)
    have hzM : ‖z‖ ≤ M := by
      have hd : ‖z - (t : ℂ)‖ < 1 := by
        have hz1 : z ∈ ball (t : ℂ) 1 := ball_subset_ball (min_le_right _ _) hz
        simpa [mem_ball, dist_eq_norm] using hz1
      calc
        ‖z‖ = ‖(z - (t : ℂ)) + (t : ℂ)‖ := by simp
        _ ≤ ‖z - (t : ℂ)‖ + ‖(t : ℂ)‖ := norm_add_le _ _
        _ ≤ M := by dsimp [M]; linarith
    simpa [u, hk, D] using deriv_far_pseries (Z i) (b i) T M hT hM k hlarge z hzM
theorem periodic_derivative_identity_of_farBounds {N : ℕ} (X : ℂ → ℂ)
    (Z : Fin N → ℂ → ℂ) (T : ℝ) (hT : 0 < T)
    (hX : DiffContOnCl ℂ X Krzyz.Slit.upper)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) Krzyz.Slit.upper)
    (b : ∀ i, FarBounds (Z i))
    (hBX : ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(X z - z).im| ≤ C)
    (hZbound : ∀ i, ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(Z i z).im| ≤ C)
    (B : ℝ) (hpartial : ∀ S : Finset ℤ, ∀ t : ℝ,
      |(partialSum Z T S t).im| ≤ B)
    (htrace : ∀ t : ℝ,
      (X t - t).im + ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im = 0)
    (z : ℂ) (hz : z ∈ Krzyz.Slit.upper) :
    deriv X z + ∑ i, ∑' k : ℤ, deriv (Z i) (shifted T k z) = 1 := by
  have hM : ∀ i, LocalMajorant (Z i) T :=
    fun i => localMajorant_of_farBounds (Z i) T hT (hZ i) (b i)
  have hBS : ∃ C : ℝ, ∀ w ∈ Krzyz.Slit.upper, |(totalSeries Z T w).im| ≤ C :=
    ⟨B, totalSeries_im_bounded_of_partial Z T hZ hM hZbound B hpartial⟩
  exact periodic_derivative_identity X Z T hX hZ hM hBX hBS htrace z hz
theorem periodic_derivative_boundary_real_of_farBounds {N : ℕ} (X : ℂ → ℂ)
    (Z : Fin N → ℂ → ℂ) (T : ℝ) (hT : 0 < T)
    (hX : DiffContOnCl ℂ X Krzyz.Slit.upper)
    (hZ : ∀ i, DiffContOnCl ℂ (Z i) Krzyz.Slit.upper)
    (b : ∀ i, FarBounds (Z i))
    (hBX : ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(X z - z).im| ≤ C)
    (hZbound : ∀ i, ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(Z i z).im| ≤ C)
    (B : ℝ) (hpartial : ∀ S : Finset ℤ, ∀ t : ℝ,
      |(partialSum Z T S t).im| ≤ B)
    (htrace : ∀ t : ℝ,
      (X t - t).im + ∑ i, ∑' k : ℤ, (Z i (shifted T k t)).im = 0)
    (t : ℝ) (dX : ℂ) (d : Fin N → ℤ → ℂ)
    (hXlim : Tendsto (fun z : ℂ => deriv X z) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 dX))
    (hDlim : ∀ i k, Tendsto (fun z : ℂ => deriv (Z i) (shifted T k z))
      (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (d i k))) :
    dX.re + ∑ i, ∑' k : ℤ, (d i k).re = 1 := by
  have hM : ∀ i, LocalMajorant (Z i) T :=
    fun i => localMajorant_of_farBounds (Z i) T hT (hZ i) (b i)
  have hBS : ∃ C : ℝ, ∀ w ∈ Krzyz.Slit.upper, |(totalSeries Z T w).im| ≤ C :=
    ⟨B, totalSeries_im_bounded_of_partial Z T hZ hM hZbound B hpartial⟩
  have hDM := localDerivativeMajorantAt_of_farBounds Z T hT b t d hDlim
  exact periodic_derivative_boundary_real X Z T hX hZ hM hBX hBS htrace
    t dX d hXlim hDM hDlim
end Krzyz.HarmonicSeries
end

-- === MOD 127: Krzyz.DensityIdentity ===
noncomputable section
open Set Filter Topology Complex MeasureTheory
open Krzyz.Slit (upper upper_open)
open Krzyz.HarmonicSeries
open scoped Classical
namespace Krzyz.Phase.Graph.Reps
variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {g : Graph a n} (s : g.Reps)
public def slit (i : Fin N) : SlitData g (s.l i) (s.u i) (s.r i) i :=
  g.slitData (s.arc i) (s.node i)
public def realTrace (i : Fin N) (x : ℝ) : ℝ := ((s.slit i).h₀ x).re
theorem integrable_realTrace (i : Fin N) : Integrable (s.realTrace i) :=
  (s.slit i).integrable.re
theorem realTrace_of_mem (i : Fin N) {x : ℝ} (hx : x ∈ s.pieces i) :
    s.realTrace i x = g.ρ x :=
  (s.slit i).h₀_re x hx
private lemma shifted_real (T : ℝ) (k : ℤ) (t : ℝ) :
    shifted T k t = ((t - k • T : ℝ) : ℂ) := by
  simp [shifted, zsmul_eq_mul]
private lemma shifted_trace_im (i : Fin N) (k : ℤ) (t : ℝ) :
    ((s.slit i).Z (shifted (period n) k t)).im =
      if t - k • period n ∈ s.pieces i then -(g.X₀ t).im else 0 := by
  have he : (g.X₀ (t - k • period n)).im = (g.X₀ t).im :=
    (g.X₀_im_periodic.zsmul k).sub_eq t
  rw [shifted_real, (s.slit i).im_trace, he]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
private lemma trace_support (t : ℝ) :
    ∃ (i : Fin N) (k : ℤ), ∀ j m,
      ((s.slit j).Z (shifted (period n) m t)).im =
        if m = k then (if j = i then -(g.X₀ t).im else 0) else 0 := by
  by_cases ht : 0 < (g.X₀ t).im
  · obtain ⟨⟨i, k⟩, h, hu⟩ := (s.positive_iff_existsUnique t).mp ht
    refine ⟨i, k, fun j m => ?_⟩
    rw [s.shifted_trace_im]
    by_cases hj : t - m • period n ∈ s.pieces j
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu (j, m) hj)
      simp only [if_pos hj, ↓reduceIte]
    · rw [if_neg hj]
      split
      · split
        · subst_vars
          exact (hj h).elim
        · rfl
      · rfl
  · have he : (g.X₀ t).im = 0 :=
      le_antisymm (not_lt.mp ht) (by rw [g.X₀_im]; exact g.nonneg _)
    refine ⟨⟨0, g.hN⟩, 0, fun j m => ?_⟩
    simp [s.shifted_trace_im, he]
theorem trace_cancellation (t : ℝ) :
    (g.X₀ t).im + ∑ i, ∑' k : ℤ, ((s.slit i).Z (shifted (period n) k t)).im = 0 := by
  obtain ⟨i, k, h⟩ := s.trace_support t
  simp [h]
private lemma partial_bound :
    ∃ B : ℝ, ∀ S : Finset ℤ, ∀ t : ℝ,
      |(partialSum (fun i => (s.slit i).Z) (period n) S t).im| ≤ B := by
  obtain ⟨B, hB⟩ := (g.per.isBounded_of_continuous (period_pos g.hn).ne' g.cont).exists_norm_le
  refine ⟨B, fun S t => ?_⟩
  have ht : |(g.X₀ t).im| ≤ B := by
    rw [g.X₀_im, ← Real.norm_eq_abs]
    exact hB _ (mem_range_self _)
  obtain ⟨i, k, h⟩ := s.trace_support t
  by_cases hk : k ∈ S
  · simpa [partialSum, HarmonicSeries.term, Complex.im_sum, h, hk] using ht
  · simpa [partialSum, HarmonicSeries.term, Complex.im_sum, h, hk] using
      (abs_nonneg _).trans ht
private lemma farBounds (i : Fin N) : Nonempty (FarBounds (s.slit i).Z) := by
  obtain ⟨C, R, hC, hR, hb⟩ := (s.slit i).bounds_with_deriv
  exact ⟨⟨C, R, hC, hR, fun q hq => (hb q hq).1, fun q hq => (hb q hq).2.2.1,
    fun q hq => (hb q hq).2.2.2⟩⟩
private lemma im_bound_m127 (i : Fin N) :
    ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |((s.slit i).Z z).im| ≤ C := by
  obtain ⟨C, _, hc⟩ := (s.slit i).bounded
  exact ⟨C, fun z hz => (abs_im_le_norm _).trans (hc z (le_of_lt hz))⟩
private lemma shifted_deriv_limit {t : ℝ} (ht : t ∉ s.endpoints) (i : Fin N) (k : ℤ) :
    Tendsto (fun z => deriv (s.slit i).Z (shifted (period n) k z)) (𝓝[Krzyz.Slit.upper] (t : ℂ))
      (𝓝 ((s.slit i).h₀ (t - k • period n))) := by
  have hl : t - k • period n ≠ s.L i :=
    fun he => ht (Or.inl ⟨(i, k), (sub_eq_iff_eq_add.mp he).symm⟩)
  have hr : t - k • period n ≠ s.R i :=
    fun he => ht (Or.inr ⟨(i, k), (sub_eq_iff_eq_add.mp he).symm⟩)
  have hshift : Tendsto (shifted (period n) k) (𝓝[Krzyz.Slit.upper] (t : ℂ))
      (𝓝[Krzyz.Slit.upper] ((t - k • period n : ℝ) : ℂ)) := by
    rw [← shifted_real, tendsto_nhdsWithin_iff]
    refine ⟨((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa [Krzyz.Slit.upper, shifted] using hz
  exact ((s.slit i).deriv_limit _ hl hr).comp hshift
private lemma extended_deriv_limit {X : ℂ → ℂ} (hX : IsPrimary a n X) {t : ℝ}
    (ht : deriv (Q a n) (g.X₀ t) ≠ 0) :
    Tendsto (deriv (Slit.extend X g.X₀)) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (g.D t)) := by
  apply (g.derivative_limit hX ht).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have he : Slit.extend X g.X₀ =ᶠ[𝓝 z] X := by
    filter_upwards [upper_open.mem_nhds hz] with w hw using Slit.extend_of_mem _ _ hw
  exact he.deriv_eq.symm
private lemma extended_im_bound {X : ℂ → ℂ} (hX : IsPrimary a n X) :
    ∃ C : ℝ, ∀ z ∈ Krzyz.Slit.upper, |(Slit.extend X g.X₀ z - z).im| ≤ C := by
  obtain ⟨C, hC⟩ := g.displacement hX
  refine ⟨C, fun z hz => ?_⟩
  rw [Slit.extend_of_mem _ _ hz]
  exact (abs_im_le_norm _).trans (hC z hz)
theorem density_at {t : ℝ} (hreg : deriv (Q a n) (g.X₀ t) ≠ 0) (ht : t ∉ s.endpoints) :
    g.ρ t + ∑ i, ∑' k : ℤ, s.realTrace i (t - k • period n) = 1 := by
  obtain ⟨X, hX⟩ := primary a g.hn
  obtain ⟨B, hB⟩ := s.partial_bound
  refine periodic_derivative_boundary_real_of_farBounds (Slit.extend X g.X₀)
    (fun i => (s.slit i).Z) (period n) (period_pos g.hn)
    (Slit.diffContOnCl_extend hX.1 (g.X₀_approach hX)) (fun i => (s.slit i).diffContOnCl)
    (fun i => Classical.choice (s.farBounds i)) (extended_im_bound (g := g) hX) s.im_bound_m127
    B hB ?_ t (g.D t) (fun i k => (s.slit i).h₀ (t - k • period n))
    (extended_deriv_limit hX hreg) (s.shifted_deriv_limit ht)
  intro x
  simpa only [Slit.extend_ofReal, sub_im, ofReal_im, sub_zero] using s.trace_cancellation x
theorem density :
    ∀ᵐ x : ℝ, g.ρ x + ∑ i, ∑' k : ℤ, s.realTrace i (x - k • period n) = 1 := by
  filter_upwards [g.countable_critical.ae_notMem volume, s.countable_endpoints.ae_notMem volume]
    with t hc ht
  exact s.density_at hc ht
theorem mem_endpoints_iff_critical (t : ℝ) :
    t ∈ s.endpoints ↔ deriv (Q a n) (g.X₀ t) = 0 := by
  constructor
  · intro ht
    have he := g.X₀_real (s.zero_of_mem_endpoints ht)
    have hr := g.X₀_regular t
    rw [he] at hr ⊢
    have hs : realSlope a n (g.χ.symm t) = 0 := by
      obtain ⟨l, u, r, ha, h⟩ := (s.mem_endpoints_iff t).mp ht
      rcases h with hl | hr
      · rw [hl, g.χ.symm_apply_apply]
        exact g.endpoint_slope ha (by simp)
      · rw [hr, g.χ.symm_apply_apply]
        exact g.endpoint_slope ha (by simp)
    rw [deriv_Q_eq_realSlope a g.hn hr, hs]
    simp
  · intro hc
    let x := g.χ.symm t
    have hz : g.w x = 0 := by
      rw [show x = g.χ.symm t from rfl, ← g.X₀_im, g.critical_real hc, ofReal_im]
    have hx : RegularAt a n x := ((g.inactive x).mp hz).1
    have hs : realSlope a n x = 0 := by
      have hn : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt g.hn
      rw [g.critical_real hc, deriv_Q_eq_realSlope a g.hn hx] at hc
      simpa [hn] using hc
    obtain ⟨u, v, hgap, hux, hxv⟩ := exists_gap a g.hn g.hN hx
    obtain ⟨p, r, ha⟩ := g.arc_at hgap.2.1
    obtain ⟨l, q, hb⟩ := g.arc_at hgap.2.2.1
    have hr : r ≤ x := le_of_not_gt fun h => (ha.positive x ⟨ha.left.trans hux, h⟩).ne' hz
    have hl : x ≤ l := le_of_not_gt fun h => (hb.positive x ⟨h, hxv.trans hb.right⟩).ne' hz
    have hf := strictConvexOn_realSlope a g.hn g.hN (convex_Ioo u v) hgap.2.2.2
    have he : x = r ∨ x = l := by
      rcases strictConvex_zeros hf ⟨hux, hxv⟩ ⟨ha.right, hr.trans_lt hxv⟩
        ⟨hux.trans_le hl, hb.left⟩ hs (g.endpoint_slope ha (by simp))
        (g.endpoint_slope hb (by simp)) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl (le_antisymm (hl.trans h.ge) hr)
    have ht : t = g.χ x := (g.χ.apply_symm_apply t).symm
    apply (s.mem_endpoints_iff t).mpr
    rcases he with h | h
    · exact ⟨p, u, r, ha, Or.inr (ht.trans (congrArg g.χ h))⟩
    · exact ⟨l, v, q, hb, Or.inl (ht.trans (congrArg g.χ h))⟩
theorem density_of_notMem_endpoints {t : ℝ} (ht : t ∉ s.endpoints) :
    g.ρ t + ∑ i, ∑' k : ℤ, s.realTrace i (t - k • period n) = 1 :=
  s.density_at (fun h => ht ((s.mem_endpoints_iff_critical t).mpr h)) ht
end Krzyz.Phase.Graph.Reps
end

-- === MOD 128: Krzyz.Fubini ===
noncomputable section
open Set Filter MeasureTheory
namespace Krzyz.Average
variable {l r M : ℝ} {ρ F h : ℝ → ℝ}
private theorem measurable_density_pair (l r : ℝ) :
    Measurable (fun p : ℝ × ℝ => density l r p.1 p.2) := by
  have hW : Continuous (fun p : ℝ × ℝ => W l r p.1) :=
    ((continuous_fst.sub continuous_const).mul (continuous_const.sub continuous_fst)).sqrt
  have hS : Continuous (fun p : ℝ × ℝ => S l r p.2) :=
    ((continuous_snd.sub continuous_const).mul (continuous_snd.sub continuous_const)).sqrt
  have hd : Continuous (fun p : ℝ × ℝ => Real.pi * |p.1 - p.2| * S l r p.2) :=
    (continuous_const.mul (continuous_fst.sub continuous_snd).abs).mul hS
  exact hW.measurable.div hd.measurable
theorem integrable_density_prod (hρ : IntegrableOn ρ (Ioo l r))
    (hm : ∀ x ∈ Ioo l r, IntegrableOn (density l r x) (outside l r) ∧
      (∫ t in outside l r, density l r x t) = 1) :
    Integrable (fun p : ℝ × ℝ => ρ p.1 * density l r p.1 p.2)
      ((volume.restrict (Ioo l r)).prod (volume.restrict (outside l r))) := by
  change Integrable ρ (volume.restrict (Ioo l r)) at hρ
  have hi : ∀ᵐ x ∂volume.restrict (Ioo l r), x ∈ Ioo l r :=
    ae_restrict_mem measurableSet_Ioo
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => ρ p.1 * density l r p.1 p.2)
      ((volume.restrict (Ioo l r)).prod (volume.restrict (outside l r))) :=
    hρ.aestronglyMeasurable.comp_fst.mul (measurable_density_pair l r).aestronglyMeasurable
  apply (integrable_prod_iff hmeas).mpr
  constructor
  · filter_upwards [hi] with x hx
    have hi' : Integrable (density l r x) (volume.restrict (outside l r)) := (hm x hx).1
    exact hi'.const_mul (ρ x)
  · apply hρ.norm.congr
    filter_upwards [hi] with x hx
    change ‖ρ x‖ = ∫ t in outside l r, ‖ρ x * density l r x t‖
    calc
      _ = ∫ t in outside l r, ‖ρ x‖ * density l r x t := by
        rw [integral_const_mul, (hm x hx).2, mul_one]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [Regularity.ae_exterior (l := l) (r := r)] with t ht
        rw [norm_mul, Real.norm_eq_abs (density l r x t), abs_of_pos (Regularity.positive hx ht)]
theorem fubini (_hlr : l < r) (hρ : IntegrableOn ρ (Ioo l r))
    (hF : Continuous F) (hB : ∀ t, |F t| ≤ M)
    (hm : ∀ x ∈ Ioo l r, IntegrableOn (density l r x) (outside l r) ∧
      (∫ t in outside l r, density l r x t) = 1)
    (hin : ∀ x ∈ Ioo l r, h x = ρ x)
    (hout : ∀ t ∈ outside l r,
      IntegrableOn (fun x => ρ x * density l r x t) (Ioo l r) ∧
      h t = -(∫ x in Ioo l r, ρ x * density l r x t)) :
    Integrable (fun t => F t * h t) ∧
    IntegrableOn (fun x => ρ x * (F x - H l r F x)) (Ioo l r) ∧
    (∫ t, F t * h t) = ∫ x in Ioo l r, ρ x * (F x - H l r F x) := by
  let μ : Measure ℝ := volume.restrict (Ioo l r)
  let ν : Measure ℝ := volume.restrict (outside l r)
  change Integrable ρ μ at hρ
  have hi : ∀ᵐ x ∂μ, x ∈ Ioo l r := ae_restrict_mem measurableSet_Ioo
  have hext : ∀ᵐ t ∂ν, t ∈ outside l r := Regularity.ae_exterior
  have hf (x : ℝ) : ‖F x‖ ≤ M := by rw [Real.norm_eq_abs]; exact hB _
  let K (p : ℝ × ℝ) := ρ p.1 * density l r p.1 p.2 * F p.2
  have hK : Integrable K (μ.prod ν) :=
    (integrable_density_prod hρ hm).mul_bdd (g := fun p : ℝ × ℝ => F p.2) (c := M)
      (hF.comp continuous_snd).aestronglyMeasurable (Eventually.of_forall (fun p => hf p.2))
  have e1 : (fun x => ∫ t, K (x, t) ∂ν) =ᵐ[μ] fun x => ρ x * H l r F x := by
    filter_upwards [hi] with x hx
    simp only [K, H, if_pos hx, mul_assoc, integral_const_mul, ν]
  have e2 : (fun t => F t * h t) =ᵐ[ν] fun t => -(∫ x, K (x, t) ∂μ) := by
    filter_upwards [hext] with t ht
    simp only [K, μ, (hout t ht).2, mul_neg, integral_mul_const]
    rw [mul_comm]
  have hExt : IntegrableOn (fun t => F t * h t) (outside l r) :=
    hK.integral_prod_right.neg.congr e2.symm
  have e0 : (fun x => F x * h x) =ᵐ[μ] fun x => ρ x * F x := by
    filter_upwards [hi] with x hx
    rw [hin x hx, mul_comm]
  have h0 := hρ.mul_bdd (c := M) hF.aestronglyMeasurable (Eventually.of_forall hf)
  have hInt : IntegrableOn (fun x => F x * h x) (Ioo l r) := h0.congr e0.symm
  have c : (Icc l r)ᶜ = outside l r := by
    ext x
    simp only [mem_compl_iff, mem_Icc, outside, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have heq : Ioo l r =ᵐ[volume] Icc l r := Ioo_ae_eq_Icc
  have htotal : Integrable (fun x => F x * h x) := by
    rw [← integrableOn_univ, ← union_compl_self (Icc l r), integrableOn_union, c]
    exact ⟨hInt.congr_set_ae heq.symm, hExt⟩
  have h1 := hK.integral_prod_left.congr e1
  have hR : IntegrableOn (fun x => ρ x * (F x - H l r F x)) (Ioo l r) := by
    simp only [mul_sub]
    exact h0.sub h1
  refine ⟨htotal, hR, ?_⟩
  rw [← integral_add_compl (s := Icc l r) measurableSet_Icc htotal, c,
    setIntegral_congr_set heq.symm, integral_congr_ae e0, integral_congr_ae e2,
    integral_neg, ← integral_prod_symm K hK, integral_prod K hK, integral_congr_ae e1]
  simp only [mul_sub]
  rw [integral_sub h0 h1, sub_eq_add_neg]
end Krzyz.Average
end

-- === MOD 129: Krzyz.Horizontal ===
noncomputable section
open Complex Metric Set Filter Topology
namespace Krzyz.Phase
variable {n N : ℕ} {f : ℂ → ℂ}
private def line_m129 (y t : ℝ) : ℂ := (t : ℂ) + (y : ℂ) * I
private lemma line_im (y t : ℝ) : (line_m129 y t).im = y := by simp [line_m129]
private lemma line_add_period (y t : ℝ) (n : ℕ) :
    line_m129 y (t + period n) = line_m129 y t + period n := by
  simp [line_m129]
  ring
private lemma lift_line_circle (hn : 1 ≤ n) (y θ : ℝ) :
    lift n (line_m129 y ((n : ℝ) * θ)) =
      circleMap 0 (Real.exp (-y / n)) θ := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold lift line_m129 circleMap
  push_cast
  have he : I * ((n : ℂ) * (θ : ℂ) + (y : ℂ) * I) / n =
      ((-y / n : ℝ) : ℂ) + (θ : ℂ) * I := by
    push_cast
    field_simp
    rw [mul_add, ← mul_assoc I I (y : ℂ), I_mul_I]
    ring
  rw [he, Complex.exp_add]
  push_cast
  ring
private lemma lift_pow (hn : 1 ≤ n) (z : ℂ) :
    (lift n z) ^ n = exp (I * z) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold lift
  rw [← Complex.exp_nat_mul]
  congr 1
  field_simp
private lemma line_exp_periodic (n : ℕ) (y t : ℝ) :
    exp (I * line_m129 y (t + period n)) = exp (I * line_m129 y t) := by
  rw [line_add_period, mul_add, Complex.exp_add]
  have h : exp (I * (period n : ℂ)) = 1 := by
    unfold period
    push_cast
    simpa [mul_assoc, mul_comm, mul_left_comm] using Complex.exp_nat_mul_two_pi_mul_I n
  simp [h]
private lemma circle_minus_integrand (hn : 1 ≤ n) (y θ : ℝ) (f : ℂ → ℂ) :
    deriv (circleMap 0 (Real.exp (-y / n))) θ *
      ((1 / circleMap 0 (Real.exp (-y / n)) θ ^ (n + 1)) *
        f (circleMap 0 (Real.exp (-y / n)) θ)) =
      I * (exp (-(I * line_m129 y ((n : ℝ) * θ))) *
        f (lift n (line_m129 y ((n : ℝ) * θ)))) := by
  let z := line_m129 y ((n : ℝ) * θ)
  have he : circleMap 0 (Real.exp (-y / n)) θ = lift n z :=
    (lift_line_circle hn y θ).symm
  have hz : lift n z ≠ 0 := by unfold lift; exact exp_ne_zero _
  rw [deriv_circleMap, he]
  have hpow : (lift n z) ^ n = exp (I * z) := lift_pow hn z
  have he' : exp (-(I * z)) = (lift n z ^ n)⁻¹ := by rw [hpow, exp_neg]
  change lift n z * I * ((1 / lift n z ^ (n + 1)) * f (lift n z)) =
    I * (exp (-(I * z)) * f (lift n z))
  rw [he']
  field_simp [hz]
  rw [pow_succ]
  ring
private lemma circle_plus_integrand (hn : 1 ≤ n) (y θ : ℝ) (f : ℂ → ℂ) :
    deriv (circleMap 0 (Real.exp (-y / n))) θ *
      ((circleMap 0 (Real.exp (-y / n)) θ ^ (n - 1) /
        f (circleMap 0 (Real.exp (-y / n)) θ))) =
      I * (exp (I * line_m129 y ((n : ℝ) * θ)) /
        f (lift n (line_m129 y ((n : ℝ) * θ)))) := by
  let z := line_m129 y ((n : ℝ) * θ)
  have he : circleMap 0 (Real.exp (-y / n)) θ = lift n z :=
    (lift_line_circle hn y θ).symm
  have hz : lift n z ≠ 0 := by unfold lift; exact exp_ne_zero _
  rw [deriv_circleMap, he, ← lift_pow hn z]
  have hn' : n - 1 + 1 = n := by omega
  change lift n z * I * (lift n z ^ (n - 1) / f (lift n z)) =
    I * (lift n z ^ n / f (lift n z))
  rw [show lift n z ^ n = lift n z ^ (n - 1) * lift n z by rw [← pow_succ, hn']]
  ring
private lemma atoms_analyticOn (a : Atoms N f) :
    AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) := by
  have h := Krzyz.Trace.atomFn_analyticOn a.node a.mass a.unit (ξ := (1 : ℂ))
  apply h.congr Metric.isOpen_ball
  intro z hz
  simpa [Krzyz.Trace.atomFn, Krzyz.herglotz] using (a.repr z hz).symm
private lemma base_minus_theta (a : Atoms N f) (hn : 1 ≤ n) (y : ℝ) (hy : 0 < y) :
    (∫ θ : ℝ in 0..2 * Real.pi,
      exp (-(I * line_m129 y ((n : ℝ) * θ))) * f (lift n (line_m129 y ((n : ℝ) * θ)))) =
      (2 * Real.pi : ℂ) * coeff n f := by
  let r := Real.exp (-y / n)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    unfold r
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hy) (by positivity)
  have hd : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) r) :=
    (atoms_analyticOn a).differentiableOn.diffContOnCl_ball
      (Metric.closedBall_subset_ball hr1)
  have hc := hd.circleIntegral_one_div_sub_center_pow_smul hr n
  have he : (∮ z in C((0 : ℂ), r), (1 / (z - 0) ^ (n + 1)) • f z) =
      I * ∫ θ : ℝ in 0..2 * Real.pi,
        exp (-(I * line_m129 y ((n : ℝ) * θ))) * f (lift n (line_m129 y ((n : ℝ) * θ))) := by
    rw [circleIntegral]
    simp only [sub_zero, smul_eq_mul]
    simp_rw [show r = Real.exp (-y / n) from rfl,
      circle_minus_integrand hn]
    rw [← intervalIntegral.integral_const_mul]
  rw [he] at hc
  have hcoeff : I * (∫ θ : ℝ in 0..2 * Real.pi,
      exp (-(I * line_m129 y ((n : ℝ) * θ))) * f (lift n (line_m129 y ((n : ℝ) * θ)))) =
      (2 * Real.pi * I) * coeff n f := by
    calc
      _ = (2 * Real.pi * I / n.factorial) * iteratedDeriv n f 0 := by
        simpa [smul_eq_mul] using hc
      _ = (2 * Real.pi * I) * coeff n f := by unfold coeff; ring
  apply (mul_left_cancel₀ I_ne_zero)
  simpa [mul_assoc, mul_comm, mul_left_comm] using hcoeff
private def minusFn (n : ℕ) (y : ℝ) (f : ℂ → ℂ) (t : ℝ) : ℂ :=
  exp (-(I * line_m129 y t)) * f (lift n (line_m129 y t))
private lemma minusFn_periodic (hn : 1 ≤ n) (y : ℝ) (f : ℂ → ℂ) :
    Function.Periodic (minusFn n y f) (period n) := by
  intro t
  simp only [minusFn, line_add_period, lift_periodic hn]
  have he := line_exp_periodic n y t
  rw [line_add_period] at he
  rw [exp_neg, exp_neg, he]
private lemma base_minus (a : Atoms N f) (hn : 1 ≤ n) (y : ℝ) (hy : 0 < y)
    (c : ℝ) :
    (∫ t : ℝ in c..c + period n, minusFn n y f t) =
      (period n : ℂ) * coeff n f := by
  have hsub := intervalIntegral.smul_integral_comp_mul_left (minusFn n y f) (n : ℝ)
    (a := (0 : ℝ)) (b := 2 * Real.pi)
  have hsub' : (n : ℂ) * (∫ θ : ℝ in 0..2 * Real.pi,
        minusFn n y f ((n : ℝ) * θ)) =
      ∫ t : ℝ in 0..period n, minusFn n y f t := by
    rw [Complex.real_smul] at hsub
    simpa [mul_zero, period, mul_comm, mul_left_comm, mul_assoc] using hsub
  have hper := (minusFn_periodic hn y f).intervalIntegral_add_eq c 0
  calc
    (∫ t : ℝ in c..c + period n, minusFn n y f t) =
        ∫ t : ℝ in 0..period n, minusFn n y f t := by simpa using hper
    _ = (n : ℂ) * (∫ θ : ℝ in 0..2 * Real.pi,
        minusFn n y f ((n : ℝ) * θ)) := hsub'.symm
    _ = (period n : ℂ) * coeff n f := by
      rw [show (∫ θ : ℝ in 0..2 * Real.pi,
        minusFn n y f ((n : ℝ) * θ)) = (2 * Real.pi : ℂ) * coeff n f from
        base_minus_theta a hn y hy]
      simp [period]
      ring
private lemma atoms_ne_zero (a : Atoms N f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : f z ≠ 0 := by
  rw [a.repr z hz]
  exact exp_ne_zero _
private lemma base_plus_theta (a : Atoms N f) (hn : 1 ≤ n) (y : ℝ) (hy : 0 < y) :
    (∫ θ : ℝ in 0..2 * Real.pi,
      exp (I * line_m129 y ((n : ℝ) * θ)) /
        f (lift n (line_m129 y ((n : ℝ) * θ)))) = 0 := by
  let r := Real.exp (-y / n)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    unfold r
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hy) (by positivity)
  have hd0 : DifferentiableOn ℂ (fun z : ℂ => z ^ (n - 1) / f z)
      (Metric.ball (0 : ℂ) 1) := by
    apply DifferentiableOn.div (by fun_prop) (atoms_analyticOn a).differentiableOn
    exact fun z hz => atoms_ne_zero a hz
  have hd : DiffContOnCl ℂ (fun z : ℂ => z ^ (n - 1) / f z)
      (Metric.ball (0 : ℂ) r) :=
    hd0.diffContOnCl_ball (Metric.closedBall_subset_ball hr1)
  have hc := hd.circleIntegral_eq_zero hr.le
  have he : (∮ z in C((0 : ℂ), r), z ^ (n - 1) / f z) =
      I * ∫ θ : ℝ in 0..2 * Real.pi,
        exp (I * line_m129 y ((n : ℝ) * θ)) /
          f (lift n (line_m129 y ((n : ℝ) * θ))) := by
    rw [circleIntegral]
    simp only [smul_eq_mul]
    simp_rw [show r = Real.exp (-y / n) from rfl, circle_plus_integrand hn]
    rw [← intervalIntegral.integral_const_mul]
  rw [he] at hc
  exact (mul_eq_zero.mp hc).resolve_left I_ne_zero
private def plusFn (n : ℕ) (y : ℝ) (f : ℂ → ℂ) (t : ℝ) : ℂ :=
  exp (I * line_m129 y t) / f (lift n (line_m129 y t))
private lemma plusFn_periodic (hn : 1 ≤ n) (y : ℝ) (f : ℂ → ℂ) :
    Function.Periodic (plusFn n y f) (period n) := by
  intro t
  simp only [plusFn, line_add_period, lift_periodic hn]
  rw [← line_add_period]
  exact congrArg (fun z => z / f (lift n (line_m129 y t))) (line_exp_periodic n y t)
private lemma base_plus (a : Atoms N f) (hn : 1 ≤ n) (y : ℝ) (hy : 0 < y)
    (c : ℝ) :
    (∫ t : ℝ in c..c + period n, plusFn n y f t) = 0 := by
  have hsub := intervalIntegral.smul_integral_comp_mul_left (plusFn n y f) (n : ℝ)
    (a := (0 : ℝ)) (b := 2 * Real.pi)
  have hsub' : (n : ℂ) * (∫ θ : ℝ in 0..2 * Real.pi,
        plusFn n y f ((n : ℝ) * θ)) =
      ∫ t : ℝ in 0..period n, plusFn n y f t := by
    rw [Complex.real_smul] at hsub
    simpa [mul_zero, period, mul_comm, mul_left_comm, mul_assoc] using hsub
  have hper := (plusFn_periodic hn y f).intervalIntegral_add_eq c 0
  calc
    (∫ t : ℝ in c..c + period n, plusFn n y f t) =
        ∫ t : ℝ in 0..period n, plusFn n y f t := by simpa using hper
    _ = (n : ℂ) * (∫ θ : ℝ in 0..2 * Real.pi,
        plusFn n y f ((n : ℝ) * θ)) := hsub'.symm
    _ = 0 := by rw [show (∫ θ : ℝ in 0..2 * Real.pi,
        plusFn n y f ((n : ℝ) * θ)) = 0 from base_plus_theta a hn y hy]; ring
private lemma upper_ball_of_bounds (K : Set ℂ) (δ M : ℝ) (hδ : 0 < δ)
    (hb : ∀ z ∈ K, δ ≤ z.im ∧ ‖z‖ ≤ M) :
    ∃ H R : ℝ, 0 < R ∧ K ⊆ Metric.ball ((H : ℂ) * I) R ∧
      Metric.ball ((H : ℂ) * I) R ⊆ Krzyz.Slit.upper := by
  let H := M ^ 2 / δ + δ + 1
  let R := H - δ / 2
  have hHδ : M ^ 2 < H * δ := by
    dsimp [H]
    have he : δ ≠ 0 := ne_of_gt hδ
    field_simp
    nlinarith [sq_nonneg δ]
  have hR : 0 < R := by
    dsimp [R, H]
    have hM : 0 ≤ M ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
    linarith
  refine ⟨H, R, hR, ?_, ?_⟩
  · intro z hz
    obtain ⟨hzim, hznorm⟩ := hb z hz
    have hsq : ‖z - (H : ℂ) * I‖ ^ 2 = ‖z‖ ^ 2 + H ^ 2 - 2 * H * z.im := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      ring
    have hnormsq : ‖z‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg z]
    have hlt : ‖z - (H : ℂ) * I‖ ^ 2 < R ^ 2 := by
      rw [hsq]
      dsimp [R]
      nlinarith [sq_nonneg δ]
    have hnorm : ‖z - (H : ℂ) * I‖ < R := by nlinarith [norm_nonneg (z - (H : ℂ) * I)]
    simpa [Metric.mem_ball, dist_eq_norm] using hnorm
  · intro z hz
    have hn : ‖z - (H : ℂ) * I‖ < R := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hi := abs_im_le_norm (z - (H : ℂ) * I)
    have hi' : |z.im - H| < R := by
      simpa [Complex.sub_im, Complex.mul_im] using lt_of_le_of_lt hi hn
    have hh : δ / 2 < z.im := by
      have := (abs_lt.mp hi').1
      dsimp [R] at this
      linarith
    exact lt_of_lt_of_le (by linarith : 0 < δ / 2) (le_of_lt hh)
private lemma primary_im_ge (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) {q : ℂ}
    (hq : q ∈ Krzyz.Slit.upper) : q.im ≤ (X q).im := by
  obtain ⟨hXu, hQ, _, _⟩ := hX.2 q hq
  have hY : 0 ≤ (Y a n (X q)).im := by
    simpa only [Y, diskY, term] using
      im_diskY a (lift_disk hn hXu)
  have hqi := congrArg Complex.im hQ
  change (X q).im - (Y a n (X q)).im = q.im at hqi
  linarith
private lemma primary_path_ball (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) (y : ℝ) (hy : 0 < y) (c : ℝ) :
    ∃ H R : ℝ, 0 < R ∧
      (∀ t ∈ Icc c (c + period n), X (line_m129 y t) ∈ Metric.ball ((H : ℂ) * I) R) ∧
      (∀ t ∈ Icc (X (line_m129 y c)).re ((X (line_m129 y c)).re + period n),
        line_m129 (X (line_m129 y c)).im t ∈ Metric.ball ((H : ℂ) * I) R) ∧
      Metric.ball ((H : ℂ) * I) R ⊆ Krzyz.Slit.upper := by
  let z₀ := X (line_m129 y c)
  let S : Set ℂ := (fun t : ℝ => X (line_m129 y t)) '' Icc c (c + period n)
  let T : Set ℂ := (line_m129 z₀.im) '' Icc z₀.re (z₀.re + period n)
  let K := S ∪ T
  have hline (h : ℝ) : Continuous (line_m129 h) := by unfold line_m129; fun_prop
  have hXline : Continuous (fun t : ℝ => X (line_m129 y t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hX.1 _ (by simpa [Krzyz.Slit.upper, line_im] using hy)).continuousAt.comp
      (hline y).continuousAt
  have hK : IsCompact K :=
    (isCompact_Icc.image hXline).union
      (isCompact_Icc.image (hline z₀.im))
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hK.isBounded
  have hbounds : ∀ z ∈ K, y ≤ z.im ∧ ‖z‖ ≤ M := by
    intro z hz
    have hznorm : ‖z‖ ≤ M := by
      have hball := hM hz
      simpa [Metric.mem_closedBall, dist_zero_right] using hball
    constructor
    · rcases hz with hS | hT
      · obtain ⟨t, ht, rfl⟩ := hS
        simpa [line_im] using primary_im_ge a hn hX
          (by simpa [Krzyz.Slit.upper, line_im] using hy : line_m129 y t ∈ Krzyz.Slit.upper)
      · obtain ⟨t, ht, rfl⟩ := hT
        have hq : line_m129 y c ∈ Krzyz.Slit.upper := by
          simpa [Krzyz.Slit.upper, line_im] using hy
        simpa [line_im, z₀] using primary_im_ge a hn hX hq
    · exact hznorm
  obtain ⟨H, R, hR, hKB, hBU⟩ := upper_ball_of_bounds K y M hy hbounds
  refine ⟨H, R, hR, ?_, ?_, hBU⟩
  · intro t ht
    exact hKB (Or.inl ⟨t, ht, rfl⟩)
  · intro t ht
    exact hKB (Or.inr ⟨t, ht, rfl⟩)
private lemma hasDerivAt_comp_line {A : ℂ → ℂ} {A' : ℂ} (y t : ℝ)
    (hA : HasDerivAt A A' (line_m129 y t)) :
    HasDerivAt (fun s : ℝ => A (line_m129 y s)) A' t := by
  have h := hA.comp (t : ℂ) ((hasDerivAt_id' (t : ℂ)).add_const ((y : ℂ) * I))
  convert h.comp_ofReal using 1 <;> simp [line_m129]
private def minusG (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  exp (-(I * z)) * f (lift n z)
private def plusG (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  exp (I * z) / f (lift n z)
private lemma minusG_analyticOn (a : Atoms N f) (hn : 1 ≤ n) :
    AnalyticOnNhd ℂ (minusG n f) Krzyz.Slit.upper := by
  intro z hz
  have hf : AnalyticAt ℂ (fun z => f (lift n z)) z :=
    ((atoms_analyticOn a) _ (lift_disk hn hz)).comp (analytic_lift n z)
  exact ((analyticAt_const.mul analyticAt_id).neg.cexp').mul hf
private lemma plusG_analyticOn (a : Atoms N f) (hn : 1 ≤ n) :
    AnalyticOnNhd ℂ (plusG n f) Krzyz.Slit.upper := by
  intro z hz
  have hf : AnalyticAt ℂ (fun z => f (lift n z)) z :=
    ((atoms_analyticOn a) _ (lift_disk hn hz)).comp (analytic_lift n z)
  exact ((analyticAt_const.mul analyticAt_id).cexp').div hf
    (atoms_ne_zero a (lift_disk hn hz))
private lemma minusG_primary (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) {q : ℂ}
    (hq : q ∈ Krzyz.Slit.upper) :
    minusG n f (X q) = exp (-(I * q)) := by
  obtain ⟨hz, heq, _, _⟩ := hX.2 q hq
  have he : -(I * q) = -(I * X q) + I * Y a n (X q) := by
    conv_lhs => rw [← heq]
    unfold Q
    ring
  rw [he, Complex.exp_add, phase_eq a hn hz]
  rfl
private lemma plusG_primary (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) {q : ℂ}
    (hq : q ∈ Krzyz.Slit.upper) :
    plusG n f (X q) = exp (I * q) := by
  obtain ⟨hz, heq, _, _⟩ := hX.2 q hq
  have he : I * q = I * X q - I * Y a n (X q) := by
    conv_lhs => rw [← heq]
    unfold Q
    ring
  rw [he, Complex.exp_sub, phase_eq a hn hz]
  rfl
private lemma primary_integral_eq_base (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) (G : ℂ → ℂ)
    (hG : AnalyticOnNhd ℂ G Krzyz.Slit.upper)
    (y : ℝ) (hy : 0 < y) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      G (X (line_m129 y t)) * deriv X (line_m129 y t)) =
    ∫ t : ℝ in (X (line_m129 y c)).re..(X (line_m129 y c)).re + period n,
      G (line_m129 (X (line_m129 y c)).im t) := by
  obtain ⟨H, R, hR, hpath, hstraight, hBU⟩ := primary_path_ball a hn hX y hy c
  let B := Metric.ball ((H : ℂ) * I) R
  obtain ⟨F, hF⟩ := (hG.differentiableOn.mono hBU).isExactOn_ball
  have hline (h : ℝ) : Continuous (line_m129 h) := by unfold line_m129; fun_prop
  have hqu (t : ℝ) : line_m129 y t ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper, line_im] using hy
  have hXline : Continuous (fun t : ℝ => X (line_m129 y t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hX.1 _ (hqu t)).continuousAt.comp (hline y).continuousAt
  have hGpath : Continuous (fun t : ℝ => G (X (line_m129 y t))) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((hG _ (hX.2 _ (hqu t)).1).continuousAt.comp
      (hX.1 _ (hqu t)).continuousAt).comp (hline y).continuousAt
  have hdXpath : Continuous (fun t : ℝ => deriv X (line_m129 y t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((hX.1 _ (hqu t)).deriv.continuousAt).comp (hline y).continuousAt
  have hintpath : IntervalIntegrable
      (fun t : ℝ => G (X (line_m129 y t)) * deriv X (line_m129 y t)) MeasureTheory.volume c (c + period n) :=
    (hGpath.mul hdXpath).intervalIntegrable _ _
  have hderivpath (t : ℝ) (ht : t ∈ uIcc c (c + period n)) :
      HasDerivAt (fun s : ℝ => F (X (line_m129 y s)))
        (G (X (line_m129 y t)) * deriv X (line_m129 y t)) t := by
    have ht' : t ∈ Icc c (c + period n) := by
      have hle : c ≤ c + period n :=
        le_add_of_nonneg_right (by unfold period; positivity)
      simpa only [uIcc_of_le hle] using ht
    have hFX : HasDerivAt (fun q : ℂ => F (X q))
        (G (X (line_m129 y t)) * deriv X (line_m129 y t)) (line_m129 y t) :=
      (hF _ (hpath t ht')).comp (line_m129 y t) ((hX.1 _ (hqu t)).differentiableAt.hasDerivAt)
    exact hasDerivAt_comp_line y t hFX
  have hpathint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivpath hintpath
  let z₀ := X (line_m129 y c)
  have hz₀u : z₀ ∈ Krzyz.Slit.upper := (hX.2 _ (hqu c)).1
  have hz₀pos : 0 < z₀.im := hz₀u
  have hGstraight : Continuous (fun t : ℝ => G (line_m129 z₀.im t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hG _ (by simpa [Krzyz.Slit.upper, line_im] using hz₀pos)).continuousAt.comp
      (hline z₀.im).continuousAt
  have hintstraight : IntervalIntegrable (fun t : ℝ => G (line_m129 z₀.im t)) MeasureTheory.volume
      z₀.re (z₀.re + period n) := hGstraight.intervalIntegrable _ _
  have hderivstraight (t : ℝ) (ht : t ∈ uIcc z₀.re (z₀.re + period n)) :
      HasDerivAt (fun s : ℝ => F (line_m129 z₀.im s)) (G (line_m129 z₀.im t)) t := by
    have ht' : t ∈ Icc z₀.re (z₀.re + period n) := by
      have hle : z₀.re ≤ z₀.re + period n :=
        le_add_of_nonneg_right (by unfold period; positivity)
      simpa only [uIcc_of_le hle] using ht
    exact hasDerivAt_comp_line z₀.im t (hF _ (hstraight t ht'))
  have hstraightint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    hderivstraight hintstraight
  have hstart : line_m129 z₀.im z₀.re = z₀ := by simp [line_m129]
  have hend : line_m129 z₀.im (z₀.re + period n) = z₀ + period n := by
    rw [line_add_period, hstart]
  have hXend : X (line_m129 y (c + period n)) = z₀ + period n := by
    rw [line_add_period]
    exact (hX.2 _ (hqu c)).2.2.2
  rw [hXend] at hpathint
  rw [hstart, hend] at hstraightint
  exact hpathint.trans hstraightint.symm
theorem horizontal_minus (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X)
    (y : ℝ) (hy : 0 < y) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (-(I * ((t : ℂ) + (y : ℂ) * I)))) =
      (period n : ℂ) * coeff n f := by
  let z₀ := X (line_m129 y c)
  have hq (t : ℝ) : line_m129 y t ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper, line_im] using hy
  have hz₀ : 0 < z₀.im := (hX.2 _ (hq c)).1
  calc
    (∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (-(I * ((t : ℂ) + (y : ℂ) * I)))) =
      ∫ t : ℝ in c..c + period n,
        minusG n f (X (line_m129 y t)) * deriv X (line_m129 y t) := by
        congr 1
        funext t
        change deriv X (line_m129 y t) * exp (-(I * line_m129 y t)) =
          minusG n f (X (line_m129 y t)) * deriv X (line_m129 y t)
        rw [minusG_primary a hn hX (hq t)]
        ring
    _ = ∫ t : ℝ in z₀.re..z₀.re + period n, minusG n f (line_m129 z₀.im t) :=
      primary_integral_eq_base a hn hX (minusG n f) (minusG_analyticOn a hn) y hy c
    _ = (period n : ℂ) * coeff n f := by
      simpa only [minusG, minusFn] using base_minus a hn z₀.im hz₀ z₀.re
theorem horizontal_plus (a : Atoms N f) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X)
    (y : ℝ) (hy : 0 < y) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (I * ((t : ℂ) + (y : ℂ) * I))) = 0 := by
  let z₀ := X (line_m129 y c)
  have hq (t : ℝ) : line_m129 y t ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper, line_im] using hy
  have hz₀ : 0 < z₀.im := (hX.2 _ (hq c)).1
  calc
    (∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (I * ((t : ℂ) + (y : ℂ) * I))) =
      ∫ t : ℝ in c..c + period n,
        plusG n f (X (line_m129 y t)) * deriv X (line_m129 y t) := by
        congr 1
        funext t
        change deriv X (line_m129 y t) * exp (I * line_m129 y t) =
          plusG n f (X (line_m129 y t)) * deriv X (line_m129 y t)
        rw [plusG_primary a hn hX (hq t)]
        ring
    _ = ∫ t : ℝ in z₀.re..z₀.re + period n, plusG n f (line_m129 z₀.im t) :=
      primary_integral_eq_base a hn hX (plusG n f) (plusG_analyticOn a hn) y hy c
    _ = 0 := by simpa only [plusG, plusFn] using base_plus a hn z₀.im hz₀ z₀.re
end Krzyz.Phase
end

-- === MOD 130: Krzyz.CoeffMoment ===
noncomputable section
open Set Filter Topology Complex Asymptotics MeasureTheory
open scoped Interval
open Krzyz.Slit (upper)
namespace Krzyz.Phase
variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f}
private theorem weighted_limit (g : Graph a n) {X : ℂ → ℂ}
    (hX : IsPrimary a n X) (σ : ℂ) (c : ℝ) :
    IntervalIntegrable (fun t : ℝ => g.D t * exp (σ * (t : ℂ))) volume
        c (c + period n) ∧
    Tendsto (fun y : ℝ => ∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (σ * ((t : ℂ) + (y : ℂ) * I))) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ in c..c + period n,
        g.D t * exp (σ * (t : ℂ)))) := by
  have hc : ContinuousOn (fun z : ℂ => deriv X z * exp (σ * z)) Krzyz.Slit.upper := by
    apply ContinuousOn.mul
    · exact fun _ hz => (hX.1 _ hz).deriv.continuousAt.continuousWithinAt
    · exact (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  classical
  let S := (g.finite_critical c (c + period n)).toFinset
  apply Krzyz.Slit.line_limit_interval hc S c (c + period n)
  · intro t ht hn
    have hd : Tendsto (deriv X) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (g.D t)) :=
      g.derivative_limit hX fun he =>
        hn ((g.finite_critical c (c + period n)).mem_toFinset.mpr ⟨ht, he⟩)
    have he : Tendsto (fun z : ℂ => exp (σ * z))
        (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (exp (σ * (t : ℂ)))) := by
      have hcont : Continuous (fun z : ℂ => exp (σ * z)) := by fun_prop
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact hd.mul he
  · intro t _ ht
    have hb := g.critical_bound hX
      (((g.finite_critical c (c + period n)).mem_toFinset.mp ht).2)
    have he : Tendsto (fun z : ℂ => exp (σ * z))
        (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (exp (σ * (t : ℂ)))) := by
      have hcont : Continuous (fun z : ℂ => exp (σ * z)) := by fun_prop
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ⟨-2/3, by norm_num, ?_⟩
    simpa only [mul_one] using hb.mul (he.isBigO_one ℝ)
private theorem boundary_minus (g : Graph a n) {X : ℂ → ℂ}
    (hX : IsPrimary a n X) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      g.D t * exp (-(I * (t : ℂ)))) =
      (period n : ℂ) * coeff n f := by
  have ht := (weighted_limit g hX (-I) c).2
  have ht' : Tendsto (fun y : ℝ => ∫ t : ℝ in c..c + period n,
      deriv X ((t : ℂ) + (y : ℂ) * I) *
        exp (-I * ((t : ℂ) + (y : ℂ) * I))) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ in c..c + period n,
        g.D t * exp (-(I * (t : ℂ))))) := by
    simpa only [neg_mul] using ht
  refine tendsto_nhds_unique_of_eventuallyEq ht' tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  simpa only [neg_mul] using horizontal_minus a g.hn hX y hy c
private theorem boundary_plus (g : Graph a n) {X : ℂ → ℂ}
    (hX : IsPrimary a n X) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      g.D t * exp (I * (t : ℂ))) = 0 := by
  have ht := (weighted_limit g hX I c).2
  refine tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact horizontal_plus a g.hn hX y hy c
private theorem exp_sum_cos (t : ℝ) :
    exp (-(I * (t : ℂ))) + exp (I * (t : ℂ)) =
      2 * (Real.cos t : ℂ) := by
  calc
    _ = 2 * Complex.cos (t : ℂ) := by rw [Complex.cos]; ring_nf
    _ = 2 * (Real.cos t : ℂ) := by rw [Complex.ofReal_cos]
private theorem boundary_cos_complex (g : Graph a n) {X : ℂ → ℂ}
    (hX : IsPrimary a n X) (c : ℝ) :
    (∫ t : ℝ in c..c + period n,
      g.D t * (Real.cos t : ℂ)) =
      ((period n : ℂ) * coeff n f) / 2 := by
  have hiMinus := (weighted_limit g hX (-I) c).1
  have hiPlus := (weighted_limit g hX I c).1
  have hiMinus' : IntervalIntegrable
      (fun t : ℝ => g.D t * exp (-(I * (t : ℂ)))) volume
      c (c + period n) := by simpa only [neg_mul] using hiMinus
  have he :
      (∫ t : ℝ in c..c + period n,
        g.D t * exp (-(I * (t : ℂ)))) +
      (∫ t : ℝ in c..c + period n,
        g.D t * exp (I * (t : ℂ))) =
      (2 : ℂ) * (∫ t : ℝ in c..c + period n,
        g.D t * (Real.cos t : ℂ)) := by
    rw [← intervalIntegral.integral_add hiMinus' hiPlus]
    conv_lhs =>
      congr
      intro t
      rw [← mul_add, exp_sum_cos]
      ring_nf
    rw [intervalIntegral.integral_mul_const]
    ring
  rw [boundary_minus g hX c, boundary_plus g hX c, add_zero] at he
  apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
  simpa only [mul_comm (2 : ℂ) (∫ t : ℝ in c..c + period n,
    g.D t * (Real.cos t : ℂ))] using he.symm
theorem Graph.cosine_moment (g : Graph a n) {X : ℂ → ℂ}
    (hX : IsPrimary a n X) (h₀ : Normalized n f) (c : ℝ) :
    (∫ t : ℝ in c..c + period n, g.ρ t * Real.cos t) =
      -(Real.pi * n * ‖coeff n f‖) := by
  have hc : Continuous (fun t : ℝ => (Real.cos t : ℂ)) := by fun_prop
  have hi : IntervalIntegrable (fun t : ℝ => g.D t * (Real.cos t : ℂ))
      volume c (c + period n) :=
    (g.integrable_D c (c + period n)).mul_continuousOn hc.continuousOn
  have he := congrArg Complex.re (boundary_cos_complex g hX c)
  have he' : (∫ t : ℝ in c..c + period n,
      (g.D t * (Real.cos t : ℂ)).re) =
      (((period n : ℂ) * coeff n f) / 2).re := by
    have hre := intervalIntegral.intervalIntegral_re hi
    simp only [RCLike.re_eq_complex_re] at hre
    rw [hre]
    exact he
  have hp (t : ℝ) : (g.D t * (Real.cos t : ℂ)).re =
      g.ρ t * Real.cos t := by
    simp only [Graph.ρ, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  simp_rw [hp] at he'
  rw [h₀.2] at he'
  have hs : (∫ t : ℝ in c..c + period n, g.ρ t * Real.cos t) =
      -(2 * Real.pi * n * ‖coeff n f‖) / 2 := by simpa [period] using he'
  calc
    _ = -(2 * Real.pi * n * ‖coeff n f‖) / 2 := hs
    _ = -(Real.pi * n * ‖coeff n f‖) := by ring
end Krzyz.Phase
end

-- === MOD 131: Krzyz.Moments ===
noncomputable section
open Set MeasureTheory Real
namespace Krzyz.Phase.Graph.Reps
variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {g : Graph a n} (s : g.Reps)
    {ψ L : ℝ → ℝ}
theorem abs_test_le_one (h : Average.Test (fun x => ψ x - cos x) ψ L) (x : ℝ) :
    |ψ x - cos x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [h.nonneg x, Real.cos_le_one x], h.F_le_one x⟩
theorem continuous_average (h : Average.Test (fun x => ψ x - cos x) ψ L) (i : Fin N) :
    Continuous ((s.data ψ).H i) :=
  Average.H_continuous _ _ h.cont_F (abs_test_le_one h)
theorem continuous_K (h : Average.Test (fun x => ψ x - cos x) ψ L) (i : Fin N) :
    ContinuousOn ((s.data ψ).K i) (s.pieces i) :=
  ((h.cont_F.add h.cont).sub (s.continuous_average h i)).continuousOn
theorem pairing (h : Average.Test (fun x => ψ x - cos x) ψ L) :
    (s.data ψ).TracePairing s.realTrace := by
  intro i
  exact (Average.fubini (h := s.realTrace i) (s.L_lt_R i)
    (g.integrable_ρ (s.L i) (s.R i)) h.cont_F (abs_test_le_one h)
    (fun _ hx => Average.primitive_mass hx) (fun _ hx => s.realTrace_of_mem i hx)
    (fun _ ht => (s.slit i).hilbert ht)).2.2
theorem moments (hnorm : Normalized n f) (h : Average.Test (fun x => ψ x - cos x) ψ L)
    (hmean : (∫ x in (0 : ℝ)..2 * π, ψ x - cos x) = 2 * π / exp 1) :
    (s.data ψ).Moments n ‖coeff n f‖ := by
  obtain ⟨X, hX⟩ := primary a g.hn
  have hcoeff := g.cosine_moment hX hnorm 0
  rw [zero_add] at hcoeff
  refine Period.moments_of_short_period (s.data ψ) (c := s.c) g.hn
    Filter.EventuallyEq.rfl h.cont_F h.period_F s.integrable_realTrace s.density
    (s.pairing h) (fun i => (s.continuous_average h i).continuousOn) ?_ hmean hcoeff
  intro i
  obtain ⟨C, hc⟩ := (isCompact_Icc (a := s.L i) (b := s.R i)).exists_bound_of_continuousOn
    (s.continuous_average h i).continuousOn
  exact ⟨C, fun x hx => hc x (Ioo_subset_Icc_self hx)⟩
end Krzyz.Phase.Graph.Reps
end

-- === MOD 132: Krzyz.Patches ===
noncomputable section
open Set MeasureTheory Real
namespace Krzyz.Phase.Graph.Reps
variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {g : Graph a n}
variable (s : g.Reps)
theorem patches {ψ : ℝ → ℝ}
    (hψ : ∀ t, 0 < ψ t ↔ ∃ k : ℤ, t - (k : ℝ) * (2 * π) ∈ Ioo (-Profile.R) Profile.R)
    (hc : ∀ i, ContinuousOn ((s.data ψ).K i) (s.pieces i))
    (hm : ∀ i, (∀ t ∈ s.pieces i, (s.data ψ).K i t = 0) →
      ∃ k : ℤ, s.L i = -Profile.R + (k : ℝ) * (2 * π) ∧
        s.R i = Profile.R + (k : ℝ) * (2 * π))
    (hl : (s.data ψ).Comparison) : Nonempty ((s.data ψ).ModelPatches n) := by
  classical
  let T : ℝ := 2 * Real.pi
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico
    (show 0 < T by positivity) s.c 0
  rw [zsmul_eq_mul] at hk
  have hfloorLo : (k : ℝ) * T ≤ s.c := by
    dsimp [T] at hk ⊢
    simp only [mem_Ico] at hk
    linarith [hk.1]
  have hfloorHi : s.c < (k : ℝ) * T + T := by
    dsimp [T] at hk ⊢
    simp only [mem_Ico] at hk
    linarith [hk.2]
  have hT : 0 < T := by dsimp [T]; positivity
  have hRpos : 0 < Profile.R := Profile.R_pos
  have hRltT : Profile.R < T := by dsimp [T]; linarith [Profile.R_lt_pi]
  have hRltTR : Profile.R < T - Profile.R := by
    dsimp [T]
    linarith [Profile.R_lt_pi]
  let start : ℤ := if s.c = (k : ℝ) * T then k else k + 1
  let κ : Fin n → ℤ := fun j => start + (j.1 : ℤ)
  let center : Fin n → ℝ := fun j => (κ j : ℝ) * T
  let width : Fin n → ℝ := fun j => min (Profile.R / 2)
    ((s.c + period n - center j) / 2)
  let critical : Set ℝ := {x | deriv (Q a n) (g.X₀ x) = 0}
  let patch : Fin n → Set ℝ := fun j => Ioo (center j) (center j + width j) \ critical
  have hstartLower : s.c ≤ (start : ℝ) * T := by
    dsimp [start]
    split_ifs with heq
    · rw [heq]
    · push_cast
      linarith [hfloorHi]
  have hstartUpper : (start : ℝ) * T < s.c + T := by
    dsimp [start]
    split_ifs with heq
    · rw [heq]
      linarith [hT]
    · push_cast
      have hlt : (k : ℝ) * T < s.c := lt_of_le_of_ne hfloorLo (Ne.symm heq)
      nlinarith [hT]
  have hcritical : critical.Countable := g.countable_critical
  have hcriticalZero : volume critical = 0 := hcritical.measure_zero volume
  have hcenterEq' (j : Fin n) : center j = (start : ℝ) * T + (j.1 : ℝ) * T := by
    dsimp [center, κ]
    push_cast
    ring
  have hcenterLower (j : Fin n) : s.c ≤ center j := by
    rw [hcenterEq']
    have hj : 0 ≤ (j.1 : ℝ) := Nat.cast_nonneg _
    nlinarith [hstartLower, hT]
  have hcenterUpper (j : Fin n) : center j < s.c + period n := by
    rw [hcenterEq']
    have hj : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
    have hmul := mul_le_mul_of_nonneg_right hj hT.le
    change (start : ℝ) * T + (j.1 : ℝ) * T < s.c + 2 * Real.pi * (n : ℝ)
    dsimp [T] at hstartUpper hmul ⊢
    nlinarith
  have hwidthPos (j : Fin n) : 0 < width j := by
    dsimp [width]
    apply lt_min
    · positivity
    · exact div_pos (sub_pos.mpr (hcenterUpper j)) (by norm_num)
  have hwidthR (j : Fin n) : width j < Profile.R := by
    dsimp [width]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hRpos])
  have hwidthRoom (j : Fin n) : width j < s.c + period n - center j := by
    dsimp [width]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hcenterUpper j])
  have hwidthTR (j : Fin n) : width j < T - Profile.R :=
    (hwidthR j).trans hRltTR
  have hκ_injective : Function.Injective κ := by
    intro j₁ j₂ he
    apply Fin.ext
    dsimp [κ] at he
    omega
  have hmodelCenter (i : Fin N) (m : ℤ)
      (hL : s.L i = -Profile.R + (m : ℝ) * T)
      (hR : s.R i = Profile.R + (m : ℝ) * T)
      (j : Fin n) {x : ℝ} (hxPiece : x ∈ s.pieces i) (hxPatch : x ∈ patch j) :
      κ j = m := by
    have hp := (show x ∈ Ioo (center j) (center j + width j) ∧ x ∉ critical by
      simpa [patch] using hxPatch).1
    have hxPiece' : x ∈ Ioo (-Profile.R + (m : ℝ) * T)
        (Profile.R + (m : ℝ) * T) := by
      change x ∈ Ioo (s.L i) (s.R i) at hxPiece
      simpa [hL, hR, add_comm, add_left_comm, add_assoc] using hxPiece
    have hwidthTR' := hwidthTR j
    have hRltT' := hRltT
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hInt : κ j + 1 ≤ m := by omega
      have hReal : (κ j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hInt
      have hdist : center j + T ≤ (m : ℝ) * T := by
        calc
          center j + T = ((κ j : ℝ) + 1) * T := by dsimp [center]; ring
          _ ≤ (m : ℝ) * T := mul_le_mul_of_nonneg_right hReal hT.le
      have hupper : center j + width j < (m : ℝ) * T - Profile.R := by
        calc
          center j + width j < center j + (T - Profile.R) := by linarith
          _ = center j + T - Profile.R := by ring
          _ ≤ (m : ℝ) * T - Profile.R := by linarith
      linarith [hp.2, hxPiece'.1]
    · have hInt : m + 1 ≤ κ j := by omega
      have hReal : (m : ℝ) + 1 ≤ (κ j : ℝ) := by exact_mod_cast hInt
      have hlower : (m : ℝ) * T + Profile.R < center j := by
        calc
          (m : ℝ) * T + Profile.R < ((m : ℝ) + 1) * T := by nlinarith [hRltT]
          _ ≤ (κ j : ℝ) * T := mul_le_mul_of_nonneg_right hReal hT.le
          _ = center j := by dsimp [center]
      linarith [hp.1, hxPiece'.2]
  refine ⟨{
    patch := patch
    positive := ?_
    inside := ?_
    weight := ?_
    continuous := hc
    strict := ?_
  }⟩
  · intro j
    change 0 < volume (Ioo (center j) (center j + width j) \ critical)
    rw [measure_sdiff_null hcriticalZero]
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith [hwidthPos j])
  · intro j x hx
    change x ∈ Ioc s.c (s.c + period n)
    have hxi : x ∈ Ioo (center j) (center j + width j) :=
      (show x ∈ Ioo (center j) (center j + width j) ∧ x ∉ critical by
        simpa [patch] using hx).1
    exact ⟨(hcenterLower j).trans_lt hxi.1,
      le_of_lt (lt_trans hxi.2 (by linarith [hwidthRoom j]))⟩
  · intro j x hx
    change 0 < g.ρ x * ψ x
    have hx' : x ∈ Ioo (center j) (center j + width j) ∧ x ∉ critical := by
      simpa [patch] using hx
    have hψx : 0 < ψ x := (hψ x).2 ⟨κ j, by
      change x - center j ∈ Ioo (-Profile.R) Profile.R
      constructor
      · have hleft : 0 < x - center j := sub_pos.mpr hx'.1.1
        linarith [hRpos]
      · have hright : x - center j < width j := by linarith [hx'.1.2]
        exact hright.trans (hwidthR j)
      ⟩
    have hderiv : deriv (Q a n) (g.X₀ x) ≠ 0 := by
      intro hzero
      exact hx'.2 hzero
    exact mul_pos (g.ρ_pos hderiv) hψx
  · intro i j k hjk hij hik
    by_contra hno
    have hzero : ∀ t ∈ s.pieces i, (s.data ψ).K i t = 0 := by
      intro t ht
      have hnonneg := hl.lower i t ht
      by_contra hne
      exact hno ⟨t, ht, (hnonneg.lt_of_ne (Ne.symm hne))⟩
    obtain ⟨m, hL, hR⟩ := hm i hzero
    rcases hij with ⟨x, hxPiece, hxPatch⟩
    rcases hik with ⟨y, hyPiece, hyPatch⟩
    have hjm := hmodelCenter i m (by simpa [T] using hL) (by simpa [T] using hR)
      j hxPiece hxPatch
    have hkm := hmodelCenter i m (by simpa [T] using hL) (by simpa [T] using hR)
      k hyPiece hyPatch
    exact hjk (hκ_injective (hjm.trans hkm.symm))
end Krzyz.Phase.Graph.Reps
end

-- === MOD 133: Krzyz.Height ===
noncomputable section
namespace Krzyz.Height
public def kernel (b a : ℝ) : ℝ := Real.sinh b / (b * (Real.cosh b - a))
lemma denominator_pos {b a : ℝ} (hb : 0 < b) (ha : a ≤ 1) :
    0 < b * (Real.cosh b - a) := by
  apply mul_pos hb
  have hcosh : 1 < Real.cosh b := (Real.one_lt_cosh).2 hb.ne'
  linarith
lemma kernel_hasDerivAt (a b : ℝ) (hb : 0 < b) (ha : a ≤ 1) :
    HasDerivAt (fun x : ℝ => kernel x a)
      (((Real.cosh b) * (b * (Real.cosh b - a)) -
        (Real.sinh b) * (Real.cosh b - a + b * Real.sinh b)) /
        (b * (Real.cosh b - a)) ^ 2) b := by
  have hnum := Real.hasDerivAt_sinh b
  have hden : HasDerivAt (fun x : ℝ => x * (Real.cosh x - a))
      (Real.cosh b - a + b * Real.sinh b) b :=
    ((hasDerivAt_id' b).fun_mul ((Real.hasDerivAt_cosh b).sub_const a)).congr_deriv (by ring)
  have hden0 : b * (Real.cosh b - a) ≠ 0 := (denominator_pos hb ha).ne'
  exact (hnum.fun_div hden hden0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
lemma kernel_deriv_formula (a b : ℝ) (hb : 0 < b) (ha : a ≤ 1) :
    deriv (fun x : ℝ => kernel x a) b =
      (b * (1 - a * Real.cosh b) - Real.sinh b * (Real.cosh b - a)) /
        (b * (Real.cosh b - a)) ^ 2 := by
  rw [(kernel_hasDerivAt a b hb ha).deriv]
  congr 1
  nlinarith [Real.cosh_sq_sub_sinh_sq b]
lemma kernel_deriv_neg {a b : ℝ} (hb : 0 < b) (ha₀ : -1 ≤ a) (ha₁ : a ≤ 1) :
    deriv (fun x : ℝ => kernel x a) b < 0 := by
  rw [kernel_deriv_formula a b hb ha₁]
  have hcosh : 1 < Real.cosh b := (Real.one_lt_cosh).2 hb.ne'
  have hsinh : b < Real.sinh b := (Real.self_lt_sinh_iff).2 hb
  have hden : 0 < b * (Real.cosh b - a) := denominator_pos hb ha₁
  have hca : 0 < Real.cosh b - a := by linarith
  have hbase : 1 - a * Real.cosh b ≤ Real.cosh b - a := by
    have h1 : 0 ≤ 1 + a := by linarith
    have h2 : 0 ≤ Real.cosh b - 1 := by linarith
    have hmul := mul_nonneg h1 h2
    nlinarith
  have hnum : b * (1 - a * Real.cosh b) - Real.sinh b * (Real.cosh b - a) < 0 := by
    have hfirst : b * (1 - a * Real.cosh b) ≤ b * (Real.cosh b - a) :=
      mul_le_mul_of_nonneg_left hbase (le_of_lt hb)
    have hsecond : b * (Real.cosh b - a) < Real.sinh b * (Real.cosh b - a) :=
      mul_lt_mul_of_pos_right hsinh hca
    linarith
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hden)
lemma kernel_strictAntiOn (a : ℝ) (ha₀ : -1 ≤ a) (ha₁ : a ≤ 1) :
    StrictAntiOn (fun b : ℝ => kernel b a) (Set.Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
  · intro b hb
    exact (kernel_hasDerivAt a b hb (by linarith)).continuousAt.continuousWithinAt
  · intro b hb
    have hb' : 0 < b := by simpa [Set.mem_Ioi] using hb
    exact kernel_deriv_neg hb' ha₀ ha₁
public def scaledKernel (n y a : ℝ) : ℝ := kernel (y / n) a / n
lemma scaledKernel_eq {n y a : ℝ} (hn : 0 < n) :
    scaledKernel n y a = Real.sinh (y / n) / (y * (Real.cosh (y / n) - a)) := by
  unfold scaledKernel kernel
  rw [div_div, div_mul_eq_mul_div, div_mul_cancel₀ _ hn.ne']
public def weightedRatio {ι : Type*} (s : Finset ι) (weight c : ι → ℝ)
    (n y : ℝ) : ℝ := ∑ i ∈ s, weight i * scaledKernel n y (c i)
variable {ι : Type*} {s : Finset ι} {weight c : ι → ℝ} {n y : ℝ}
lemma weightedRatio_hasDerivAt (hn : 0 < n) (hy : 0 < y) (ha : ∀ i ∈ s, c i ≤ 1) :
    HasDerivAt (fun z : ℝ => weightedRatio s weight c n z)
      (∑ i ∈ s, weight i *
        ((deriv (fun b => kernel b (c i)) (y / n) * (1 / n)) / n)) y := by
  unfold weightedRatio
  apply HasDerivAt.fun_sum
  intro i hi
  have hd := (kernel_hasDerivAt (c i) (y / n) (div_pos hy hn) (ha i hi)).differentiableAt
  have hlin : HasDerivAt (fun z : ℝ => z / n) (1 / n) y :=
    (hasDerivAt_id' y).div_const n
  exact ((hd.hasDerivAt.comp y hlin).div_const n).const_mul (weight i)
lemma weightedRatio_deriv_neg (hs : s.Nonempty) (hn : 0 < n) (hy : 0 < y)
    (hw : ∀ i ∈ s, 0 < weight i)
    (ha₀ : ∀ i ∈ s, -1 ≤ c i) (ha₁ : ∀ i ∈ s, c i ≤ 1) :
    deriv (fun z => weightedRatio s weight c n z) y < 0 := by
  rw [(weightedRatio_hasDerivAt hn hy ha₁).deriv]
  apply Finset.sum_neg _ hs
  intro i hi
  have hk := kernel_deriv_neg (div_pos hy hn) (ha₀ i hi) (ha₁ i hi)
  exact mul_neg_of_pos_of_neg (hw i hi) (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos hk (one_div_pos.mpr hn)) hn)
theorem crossing_transverse_slope_pos (hs : s.Nonempty) (hn : 0 < n) (hy : 0 < y)
    (hw : ∀ i ∈ s, 0 < weight i)
    (ha₀ : ∀ i ∈ s, -1 ≤ c i) (ha₁ : ∀ i ∈ s, c i ≤ 1)
    (hc : weightedRatio s weight c n y = 1) :
    0 < deriv (fun z => z - z * weightedRatio s weight c n z) y := by
  have hr := (weightedRatio_hasDerivAt (weight := weight) hn hy ha₁).differentiableAt
  have hd := (hasDerivAt_id' y).fun_sub ((hasDerivAt_id' y).fun_mul hr.hasDerivAt)
  rw [hd.deriv, hc]
  linarith [mul_neg_of_pos_of_neg hy (weightedRatio_deriv_neg hs hn hy hw ha₀ ha₁)]
end Krzyz.Height
end

-- === MOD 134: Krzyz.Vertical ===
noncomputable section
open Filter Topology Complex
open scoped ComplexConjugate
namespace Krzyz.Phase
private lemma cayley_re_vertical (w : ℂ) :
    ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, div_re]
  simp only [one_re, one_im, sub_re, add_re, sub_im, add_im, normSq_apply]
  ring
lemma lift_vertical (n : ℕ) (x y : ℝ) :
    lift n ((x : ℂ) + (y : ℂ) * I) =
      lift n (x : ℂ) * (Real.exp (-y / n) : ℂ) := by
  have harg : I * ((x : ℂ) + (y : ℂ) * I) / (n : ℂ) =
      I * (x : ℂ) / (n : ℂ) + ((-y / n : ℝ) : ℂ) := by
    push_cast
    rw [mul_add, add_div]
    have hiy : I * ((y : ℂ) * I) = -(y : ℂ) := by
      calc
        I * ((y : ℂ) * I) = I * (I * (y : ℂ)) := by rw [mul_comm (y : ℂ) I]
        _ = (I * I) * (y : ℂ) := by rw [← mul_assoc]
        _ = -(y : ℂ) := by rw [I_mul_I]; simp
    rw [hiy]
  simp only [lift, harg, Complex.exp_add, Complex.ofReal_exp]
private lemma normSq_one_sub_eq {r : ℂ} (hr : Complex.normSq r = 1) (b : ℝ) :
    Complex.normSq (1 - (Real.exp (-b) : ℂ) * r) =
      2 * Real.exp (-b) * (Real.cosh b - r.re) := by
  rw [Complex.normSq_sub]
  rw [Complex.normSq_one, Complex.normSq_mul, Complex.normSq_ofReal, hr]
  simp only [one_mul]
  have hc : (conj ((Real.exp (-b) : ℂ) * r)).re = Real.exp (-b) * r.re := by
    rw [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp
  rw [hc]
  rw [Real.cosh_eq, Real.exp_neg]
  field_simp
private lemma sinh_factor_vertical (b : ℝ) :
    Real.sinh b * (2 * Real.exp (-b)) = 1 - Real.exp (-b) ^ 2 := by
  rw [Real.sinh_eq, Real.exp_neg]
  field_simp
lemma term_vertical_ratio {v r : ℂ} {n : ℕ} {x y : ℝ}
    (hr : ‖r‖ = 1)
    (hrx : r = v * lift n (x : ℂ)) (hy : 0 < y) (hn : 1 ≤ n) :
    (term n v ((x : ℂ) + (y : ℂ) * I)).re / y =
      Krzyz.Height.scaledKernel n y r.re := by
  let b : ℝ := y / n
  have hnpos : 0 < n := by omega
  have hb : 0 < b := div_pos hy (by positivity)
  have hw : v * lift n ((x : ℂ) + (y : ℂ) * I) =
      (Real.exp (-b) : ℂ) * r := by
    rw [lift_vertical]
    calc
      v * (lift n (x : ℂ) * (Real.exp (-y / n) : ℂ)) =
          (v * lift n (x : ℂ)) * (Real.exp (-y / n) : ℂ) := by rw [mul_assoc]
      _ = r * (Real.exp (-y / n) : ℂ) := by rw [hrx]
      _ = (Real.exp (-b) : ℂ) * r := by
        have harg : -y / (n : ℝ) = -(y / n) := by ring
        rw [harg]
        exact mul_comm _ _
  have hnormw : ‖v * lift n ((x : ℂ) + (y : ℂ) * I)‖ = Real.exp (-b) := by
    rw [hw, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hr]
    ring
  have hnormwSq : ‖v * lift n ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 = Real.exp (-b) ^ 2 := by
    rw [hnormw]
  have hden : ‖1 - v * lift n ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 =
      2 * Real.exp (-b) * (Real.cosh b - r.re) := by
    have hrs : Complex.normSq r = 1 := by rw [Complex.normSq_eq_norm_sq, hr]; norm_num
    rw [← Complex.normSq_eq_norm_sq, hw, normSq_one_sub_eq hrs b]
  have hnum : 1 - ‖v * lift n ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 =
      2 * Real.exp (-b) * Real.sinh b := by
    rw [hnormwSq]
    calc
      1 - Real.exp (-b) ^ 2 = Real.sinh b * (2 * Real.exp (-b)) := (sinh_factor_vertical b).symm
      _ = 2 * Real.exp (-b) * Real.sinh b := by ring
  have hposden : 0 < Real.cosh b - r.re := by
    have hrre : r.re ≤ 1 := by
      have := Complex.re_le_norm r
      simpa [hr] using this
    have hc : 1 < Real.cosh b := (Real.one_lt_cosh).2 hb.ne'
    linarith
  rw [term, Krzyz.herglotz, cayley_re_vertical, hnum, hden]
  have he : Real.exp (-b) ≠ 0 := (Real.exp_pos _).ne'
  have hy0 : y ≠ 0 := hy.ne'
  rw [Krzyz.Height.scaledKernel_eq (by positivity)]
  simp only [b]
  field_simp [he, hy0, hposden.ne']
theorem vertical_ratio_eq_weighted {n N : ℕ} {f : ℂ → ℂ} (hn : 1 ≤ n)
    (a : Atoms N f) (x y : ℝ) (hy : 0 < y) :
    (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y =
      Krzyz.Height.weightedRatio Finset.univ a.mass
        (fun j => (a.node j * lift n (x : ℂ)).re) (n : ℝ) y := by
  rw [Y, I_mul_im, re_sum, Finset.sum_div]
  unfold Krzyz.Height.weightedRatio
  apply Finset.sum_congr rfl
  intro j hj
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  let r : ℂ := a.node j * lift n (x : ℂ)
  have hr : ‖r‖ = 1 := by
    dsimp [r]
    rw [norm_mul, a.unit, lift_norm]
    simp
  have h := term_vertical_ratio hr rfl hy hn
  calc
    a.mass j * (term n (a.node j) ((x : ℂ) + (y : ℂ) * I)).re / y =
        a.mass j * ((term n (a.node j) ((x : ℂ) + (y : ℂ) * I)).re / y) := by rw [mul_div_assoc]
    _ = a.mass j * Krzyz.Height.scaledKernel (n : ℝ) y r.re := by rw [h]
    _ = a.mass j * Krzyz.Height.scaledKernel (n : ℝ) y
          (a.node j * lift n (x : ℂ)).re := by rfl
theorem vertical_ratio_strictAntiOn {n N : ℕ} {f : ℂ → ℂ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) :
    StrictAntiOn (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) (Set.Ioi 0) := by
  let c : Fin N → ℝ := fun j => (a.node j * lift n (x : ℂ)).re
  have hnonempty : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hs : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  have hmass : ∀ j ∈ (Finset.univ : Finset (Fin N)), 0 < a.mass j := fun j _ => a.positive j
  have hc : ∀ j ∈ (Finset.univ : Finset (Fin N)), -1 ≤ c j ∧ c j ≤ 1 := by
    intro j hj
    have hr : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
      rw [norm_mul, a.unit, lift_norm]
      simp
    have habs := Complex.abs_re_le_norm (a.node j * lift n (x : ℂ))
    rw [hr] at habs
    exact abs_le.mp habs
  have hStrict : StrictAntiOn
      (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass c (n : ℝ) y)
      (Set.Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
    · intro y hy
      have hder := Krzyz.Height.weightedRatio_hasDerivAt
        (s := Finset.univ) (weight := a.mass) (c := c) (n := (n : ℝ))
        (y := y) (by positivity) hy (fun j hj => (hc j hj).2)
      exact hder.continuousAt.continuousWithinAt
    · intro y hy
      have hy' : 0 < y := by simpa [Set.mem_Ioi] using hy
      exact Krzyz.Height.weightedRatio_deriv_neg
        (s := Finset.univ) (weight := a.mass) (c := c) (n := (n : ℝ))
        (y := y) hs (by positivity) hy' hmass (fun j hj => (hc j hj).1) (fun j hj => (hc j hj).2)
  intro y hy z hz hyz
  change (Y a n ((x : ℂ) + (z : ℂ) * I)).im / z <
    (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y
  rw [vertical_ratio_eq_weighted hn a x z (by simpa [Set.mem_Ioi] using hz),
    vertical_ratio_eq_weighted hn a x y (by simpa [Set.mem_Ioi] using hy)]
  exact hStrict hy hz hyz
private lemma cosh_div_tendsto_atTop {n : ℝ} (hn : 0 < n) :
    Tendsto (fun y : ℝ => Real.cosh (y / n)) atTop atTop := by
  apply tendsto_atTop_mono' atTop
    (Filter.Eventually.of_forall fun y => ?_)
    ((Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const hn)).atTop_div_const (by norm_num : (0 : ℝ) < 2))
  change Real.exp (y / n) / 2 ≤ Real.cosh (y / n)
  rw [Real.cosh_eq]
  have he : 0 < Real.exp (-(y / n)) := Real.exp_pos _
  linarith
private lemma scaledKernel_tendsto_zero {n c : ℝ} (hn : 0 < n) (hc : c ≤ 1) :
    Tendsto (fun y : ℝ => Krzyz.Height.scaledKernel n y c) atTop (𝓝 0) := by
  have hcosh := cosh_div_tendsto_atTop hn
  have hbound : ∀ᶠ y : ℝ in atTop,
      0 ≤ Krzyz.Height.scaledKernel n y c ∧
        Krzyz.Height.scaledKernel n y c ≤ 2 / y := by
    filter_upwards [hcosh.eventually_ge_atTop 2, Filter.eventually_gt_atTop 0] with y hy2 hy0
    have hb : 0 < y / n := div_pos hy0 hn
    have hcosh2 : 2 ≤ Real.cosh (y / n) := hy2
    have hsinh0 : 0 ≤ Real.sinh (y / n) := Real.sinh_nonneg_iff.mpr hb.le
    have hsinh : Real.sinh (y / n) ≤ Real.cosh (y / n) := by
      rw [Real.sinh_eq, Real.cosh_eq]
      nlinarith [Real.exp_pos (y / n), Real.exp_pos (-(y / n))]
    have hden : 0 < y * (Real.cosh (y / n) - c) :=
      mul_pos hy0 (by linarith [Real.one_lt_cosh.mpr hb.ne'])
    rw [Krzyz.Height.scaledKernel_eq hn]
    constructor
    · exact div_nonneg hsinh0 hden.le
    · apply (div_le_div_iff₀ hden hy0).2
      have hfactor : Real.cosh (y / n) ≤ 2 * (Real.cosh (y / n) - c) := by linarith
      calc
        Real.sinh (y / n) * y ≤ Real.cosh (y / n) * y := by nlinarith
        _ ≤ 2 * (Real.cosh (y / n) - c) * y := by gcongr
        _ = 2 * (y * (Real.cosh (y / n) - c)) := by ring
  have hinv : Tendsto (fun y : ℝ => 2 / y) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul (2 : ℝ))
  apply squeeze_zero'
  · exact hbound.mono fun _ h => h.1
  · exact hbound.mono fun _ h => h.2
  · exact hinv
private lemma sinh_div_scaled_tendsto_one {n : ℝ} (hn : 0 < n) :
    Tendsto (fun y : ℝ => Real.sinh (y / n) / (y / n))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hleft : (𝓝[>] (0 : ℝ)) ≤ 𝓝 (0 : ℝ) := nhdsWithin_le_nhds
  have ht : Tendsto (fun y : ℝ => y / n) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [id_eq] using (tendsto_id.div_const n).mono_left hleft
  have heq := Real.isEquivalent_sinh.comp_tendsto ht
  have hne : ∀ᶠ y in 𝓝[>] (0 : ℝ), y / n ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (div_pos (Set.mem_Ioi.mp hy) hn).ne'
  have hratio := (Asymptotics.isEquivalent_iff_tendsto_one
    (u := Real.sinh ∘ fun y : ℝ => y / n) (v := id ∘ fun y => y / n) hne).mp heq
  convert hratio using 1
  funext y
  rfl
theorem scaledKernel_tendsto_nhdsGT_zero {n c : ℝ} (hn : 0 < n) (hc : c < 1) :
    Tendsto (fun y : ℝ => Krzyz.Height.scaledKernel n y c)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (n * (1 - c)))) := by
  have ht : Tendsto (fun y : ℝ => y / n) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [id_eq] using (tendsto_id.div_const n).mono_left
      (nhdsWithin_le_nhds : (𝓝[>] (0 : ℝ)) ≤ 𝓝 (0 : ℝ))
  have hcosh : Tendsto (fun y : ℝ => Real.cosh (y / n)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [Function.comp_def, Real.cosh_zero] using
      (Real.continuous_cosh.continuousAt.tendsto.comp ht)
  have hden : Tendsto (fun y : ℝ => n * (Real.cosh (y / n) - c))
      (𝓝[>] (0 : ℝ)) (𝓝 (n * (1 - c))) := by
    simpa using tendsto_const_nhds.mul (hcosh.sub tendsto_const_nhds)
  have hquot := (sinh_div_scaled_tendsto_one hn).div hden
      (mul_ne_zero hn.ne' (sub_ne_zero.mpr (Ne.symm hc.ne)))
  have hEq : (fun y : ℝ => Krzyz.Height.scaledKernel n y c) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun y => (Real.sinh (y / n) / (y / n)) / (n * (Real.cosh (y / n) - c))) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hypos : 0 < y := Set.mem_Ioi.mp hy
    have hcd : Real.cosh (y / n) - c ≠ 0 := by
      have : 1 < Real.cosh (y / n) := (Real.one_lt_cosh).2 (div_pos hypos hn).ne'
      linarith
    rw [Krzyz.Height.scaledKernel_eq hn]
    field_simp [ne_of_gt hypos, hn.ne', hcd]
  exact hquot.congr' hEq.symm
theorem scaledKernel_tendsto_atTop_nhdsGT_zero {n : ℝ} (hn : 0 < n) :
    Tendsto (fun y : ℝ => Krzyz.Height.scaledKernel n y 1)
      (𝓝[>] (0 : ℝ)) atTop := by
  apply tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) ?_ tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hypos : 0 < y := Set.mem_Ioi.mp hy
  have hb : 0 < y / n := div_pos hypos hn
  have hexp : Real.exp (-(y / n)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb.le)
  have hfactor : Real.cosh (y / n) - 1 ≤ Real.sinh (y / n) := by
    rw [Real.cosh_eq, Real.sinh_eq]
    linarith
  have hden : 0 < y * (Real.cosh (y / n) - 1) :=
    mul_pos hypos (by linarith [Real.one_lt_cosh.mpr hb.ne'])
  rw [Krzyz.Height.scaledKernel_eq hn]
  rw [← one_div]
  apply (div_le_div_iff₀ hypos hden).2
  nlinarith
theorem vertical_ratio_tendsto_zero_atTop {n N : ℕ} {f : ℂ → ℂ} (hn : 1 ≤ n)
    (a : Atoms N f) (x : ℝ) :
    Tendsto (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y)
      atTop (𝓝 0) := by
  have hwt : Tendsto (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass
      (fun j => (a.node j * lift n (x : ℂ)).re) (n : ℝ) y) atTop (𝓝 0) := by
    unfold Krzyz.Height.weightedRatio
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun j hj => by
      have hc : (a.node j * lift n (x : ℂ)).re ≤ 1 := by
        have hnorm : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
          rw [norm_mul, a.unit, lift_norm]
          simp
        exact (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hnorm)).2
      simpa using (scaledKernel_tendsto_zero (n := (n : ℝ))
        (c := (a.node j * lift n (x : ℂ)).re) (by positivity) hc).const_mul (a.mass j)
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Finset.sum_const_zero] using hsum
  have heq : (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass
      (fun j => (a.node j * lift n (x : ℂ)).re) (n : ℝ) y) =ᶠ[atTop]
      (fun y => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with y hy
    exact (vertical_ratio_eq_weighted hn a x y hy).symm
  exact hwt.congr' heq
theorem vertical_ratio_tendsto_boundary {n N : ℕ} {f : ℂ → ℂ} (hn : 1 ≤ n)
    (a : Atoms N f) (x : ℝ)
    (hreg : ∀ j : Fin N, (a.node j * lift n (x : ℂ)).re < 1) :
    Tendsto (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ j : Fin N, a.mass j *
        (1 / ((n : ℝ) * (1 - (a.node j * lift n (x : ℂ)).re))))) := by
  let c : Fin N → ℝ := fun j => (a.node j * lift n (x : ℂ)).re
  have hwt : Tendsto (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass c
      (n : ℝ) y) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ j : Fin N, a.mass j * (1 / ((n : ℝ) * (1 - c j))))) := by
    unfold Krzyz.Height.weightedRatio
    simpa using (tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun j hj => by
      simpa [c] using (scaledKernel_tendsto_nhdsGT_zero (n := (n : ℝ))
        (c := c j) (by positivity) (hreg j)).const_mul (a.mass j))
  have heq : (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass c
      (n : ℝ) y) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun y => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (vertical_ratio_eq_weighted hn a x y (Set.mem_Ioi.mp hy)).symm
  have h := hwt.congr' heq
  convert h using 1
end Krzyz.Phase
end

-- === MOD 135: Krzyz.GraphHeight ===
noncomputable section
open Filter Topology Set Complex
open scoped ComplexConjugate
namespace Krzyz.Height
theorem existsUnique_positive_level_one {R : ℝ → ℝ}
    (hcont : ∀ y, 0 < y → ContinuousAt R y)
    (hanti : StrictAntiOn R (Ioi 0))
    (hnear : ∀ᶠ y in 𝓝[>] (0 : ℝ), 1 < R y)
    (hinf : Tendsto R atTop (𝓝 0)) :
    ∃! y : ℝ, 0 < y ∧ R y = 1 := by
  obtain ⟨y₀, hy₀, hy₀pos⟩ := (hnear.and self_mem_nhdsWithin).exists
  have hfar : ∀ᶠ y in atTop, R y < 1 := hinf.eventually_lt_const (by norm_num)
  obtain ⟨y₁, hy₁, hy₁pos⟩ := (hfar.and (eventually_gt_atTop y₀)).exists
  have hy₀pos' : 0 < y₀ := mem_Ioi.mp hy₀pos
  have hy₀₁ : y₀ < y₁ := hy₁pos
  have hcontOn : ContinuousOn R (Icc y₀ y₁) := by
    intro y hy
    exact (hcont y (lt_of_lt_of_le hy₀pos' hy.1)).continuousWithinAt
  have hval : 1 ∈ Icc (R y₁) (R y₀) := ⟨le_of_lt hy₁, le_of_lt hy₀⟩
  obtain ⟨y, hyIcc, hyval⟩ := (intermediate_value_Icc' hy₀₁.le hcontOn) hval
  have hypos : 0 < y := lt_of_lt_of_le hy₀pos' hyIcc.1
  refine ⟨y, ⟨hypos, hyval⟩, ?_⟩
  intro z hz
  rcases hz with ⟨hzpos, hzval⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstrict := hanti (mem_Ioi.mpr hzpos) (mem_Ioi.mpr hypos) hlt
    rw [hyval, hzval] at hstrict
    linarith
  · have hstrict := hanti (mem_Ioi.mpr hypos) (mem_Ioi.mpr hzpos) hgt
    rw [hzval, hyval] at hstrict
    linarith
theorem existsUnique_positive_level_one_of_limit {R : ℝ → ℝ} {L : ℝ}
    (hcont : ∀ y, 0 < y → ContinuousAt R y)
    (hanti : StrictAntiOn R (Ioi 0))
    (hzero : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 L)) (hL : 1 < L)
    (hinf : Tendsto R atTop (𝓝 0)) :
    ∃! y : ℝ, 0 < y ∧ R y = 1 :=
  existsUnique_positive_level_one hcont hanti (hzero.eventually_const_lt hL) hinf
theorem strictAnti_lt_of_nhdsGT_limit {R : ℝ → ℝ} {L y : ℝ}
    (hanti : StrictAntiOn R (Ioi 0))
    (hzero : Tendsto R (𝓝[>] (0 : ℝ)) (𝓝 L)) (hy : 0 < y) : R y < L := by
  let z := y / 2
  have hz : 0 < z := by dsimp [z]; positivity
  have hzy : z < y := by dsimp [z]; linarith
  have hzle : R z ≤ L := by
    by_contra hnle
    have hLz : L < R z := lt_of_not_ge hnle
    let m := (L + R z) / 2
    have hLm : L < m := by dsimp [m]; linarith
    have hmz : m < R z := by dsimp [m]; linarith
    have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), R t < m := hzero.eventually_lt_const hLm
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < z :=
      (eventually_lt_nhds hz).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ⟨hRt, htz⟩, htpos⟩ := (hnear.and hsmall).and self_mem_nhdsWithin |>.exists
    have hdec := hanti (mem_Ioi.mpr htpos) (mem_Ioi.mpr hz) htz
    linarith
  have hdec := hanti (mem_Ioi.mpr hz) (mem_Ioi.mpr hy) hzy
  exact lt_of_lt_of_le hdec hzle
theorem strictAnti_level_one_signs {R : ℝ → ℝ} {w : ℝ}
    (hanti : StrictAntiOn R (Ioi 0)) (hw : 0 < w) (hroot : R w = 1) :
    ∀ y, 0 < y → (R y < 1 ↔ w < y) ∧ (1 < R y ↔ y < w) := by
  intro y hy
  constructor
  · constructor
    · intro hRy
      by_contra hnot
      have hyw : y ≤ w := le_of_not_gt hnot
      rcases lt_or_eq_of_le hyw with hlt | heq
      · have hdec := hanti (mem_Ioi.mpr hy) (mem_Ioi.mpr hw) hlt
        rw [hroot] at hdec
        linarith
      · rw [heq, hroot] at hRy
        linarith
    · intro hwy
      have hdec := hanti (mem_Ioi.mpr hw) (mem_Ioi.mpr hy) hwy
      rw [hroot] at hdec
      exact hdec
  · constructor
    · intro hRy
      by_contra hnot
      have hwy : w ≤ y := le_of_not_gt hnot
      rcases lt_or_eq_of_le hwy with hlt | heq
      · have hdec := hanti (mem_Ioi.mpr hw) (mem_Ioi.mpr hy) hlt
        rw [hroot] at hdec
        linarith
      · rw [← heq, hroot] at hRy
        linarith
    · intro hyw
      have hdec := hanti (mem_Ioi.mpr hy) (mem_Ioi.mpr hw) hyw
      rw [hroot] at hdec
      exact hdec
end Krzyz.Height
namespace Krzyz.Phase
variable {n N : ℕ} {f : ℂ → ℂ}
public def verticalRatio (a : Atoms N f) (n : ℕ) (x y : ℝ) : ℝ :=
  (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y
private lemma cayley_re_graph (w : ℂ) :
    ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, div_re]
  simp only [one_re, one_im, sub_re, add_re, sub_im, add_im, normSq_apply]
  ring
private lemma term_re_real_axis {n : ℕ} {v : ℂ} (hv : ‖v‖ = 1) (x : ℝ) :
    (term n v (x : ℂ)).re = 0 := by
  rw [term, herglotz, cayley_re_graph]
  have hw : ‖v * lift n (x : ℂ)‖ = 1 := by
    rw [norm_mul, hv, lift_norm]
    simp
  rw [hw]
  norm_num
theorem Y_im_real_axis_eq_zero {n N : ℕ} {f : ℂ → ℂ}
    (a : Atoms N f) (x : ℝ) : (Y a n (x : ℂ)).im = 0 := by
  rw [Y, I_mul_im, re_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Complex.mul_re]
  simp only [ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [term_re_real_axis (a.unit j) x]
  simp
private lemma q_im_eq_height_mul_ratio {n N : ℕ} {f : ℂ → ℂ}
    (a : Atoms N f) (x y : ℝ) (hy : 0 < y) :
    (Q a n ((x : ℂ) + (y : ℂ) * I)).im =
      y * (1 - verticalRatio a n x y) := by
  have hY : (Y a n ((x : ℂ) + (y : ℂ) * I)).im =
      y * ((Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) := by
    field_simp [ne_of_gt hy]
  rw [Q]
  simp only [sub_im, ofReal_im, add_im, mul_im, ofReal_re, I_re, I_im,
    zero_mul, mul_one]
  rw [hY]
  simp [verticalRatio]
  ring
private lemma slope_term_re_of_unit {r : ℂ} (hr : ‖r‖ = 1) (hreg : r ≠ 1) :
    (-2 * r / (1 - r) ^ 2).re = 1 / (1 - r.re) := by
  have hnorm : r.re ^ 2 + r.im ^ 2 = 1 := by
    have hs := Complex.normSq_eq_norm_sq r
    rw [hr] at hs
    have hs' : r.re * r.re + r.im * r.im = 1 := by simpa [Complex.normSq_apply] using hs
    nlinarith [hs']
  have hidentity : (1 - r) ^ 2 = -2 * r * (1 - r.re) := by
    apply Complex.ext
    · simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, one_re, one_im, ofReal_re, ofReal_im]
      nlinarith [hnorm]
    · simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, one_re, one_im, ofReal_re, ofReal_im]
      nlinarith [hnorm]
  have hc : 1 - r.re ≠ 0 := by
    intro hh
    have him : r.im = 0 := by nlinarith [hnorm]
    have hre : r.re = 1 := by linarith
    apply hreg
    apply Complex.ext <;> simp [hre, him]
  have hd : (1 - r) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hreg))
  have hval : -2 * r / (1 - r) ^ 2 = (1 / (1 - r.re) : ℂ) := by
    rw [hidentity]
    have hr0 : r ≠ 0 := by intro h; simp [h] at hr
    have hcC : (1 - (r.re : ℂ)) ≠ 0 := by exact_mod_cast hc
    field_simp [hr0, hcC]
  have hrhs : (1 / (1 - (r.re : ℂ)) : ℂ) = ((1 / (1 - r.re) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hRe := congrArg Complex.re hval
  rw [hrhs, Complex.ofReal_re] at hRe
  exact hRe
private lemma re_lt_one_of_unit_ne_one {r : ℂ} (hr : ‖r‖ = 1) (h : r ≠ 1) : r.re < 1 := by
  have habs := Complex.abs_re_le_norm r
  rw [hr] at habs
  have hre : r.re ≤ 1 := (abs_le.mp habs).2
  by_contra hnlt
  have hre' : r.re = 1 := le_antisymm hre (le_of_not_gt hnlt)
  have hnorm : r.re ^ 2 + r.im ^ 2 = 1 := by
    have hs := Complex.normSq_eq_norm_sq r
    rw [hr] at hs
    have hs' : r.re * r.re + r.im * r.im = 1 := by simpa [Complex.normSq_apply] using hs
    nlinarith [hs']
  have him : r.im = 0 := by rw [hre'] at hnorm; nlinarith [hnorm]
  apply h
  apply Complex.ext <;> simp [hre', him]
theorem vertical_boundary_ratio_eq_slope {n N : ℕ} {f : ℂ → ℂ} (hn : 1 ≤ n)
    (a : Atoms N f) (x : ℝ) (hreg : RegularAt a n (x : ℂ)) :
    (∑ j : Fin N, a.mass j *
      (1 / ((n : ℝ) * (1 - (a.node j * lift n (x : ℂ)).re)))) =
      1 + (slope a n (lift n (x : ℂ))).re / n := by
  have hunit (j : Fin N) : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
    rw [norm_mul, a.unit, lift_norm]
    simp
  have hc (j : Fin N) : (a.node j * lift n (x : ℂ)).re < 1 :=
    re_lt_one_of_unit_ne_one (hunit j) (hreg j)
  have hslope : (slope a n (lift n (x : ℂ))).re =
      (∑ j : Fin N, a.mass j *
        (1 / (1 - (a.node j * lift n (x : ℂ)).re))) - n := by
    unfold slope
    rw [sub_re, re_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rw [slope_term_re_of_unit (hunit j) (hreg j)]
  have hcomm (j : Fin N) :
      (a.node j * lift n (x : ℂ)).re = (lift n (x : ℂ) * a.node j).re := by
    rw [Complex.mul_re, Complex.mul_re]
    ring
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  calc
    _ = (∑ j : Fin N, a.mass j *
        (1 / (1 - (a.node j * lift n (x : ℂ)).re))) / n := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      have hden : 1 - (a.node j * lift n (x : ℂ)).re ≠ 0 :=
        ne_of_gt (by linarith [hc j])
      field_simp [hn0, hden]
    _ = 1 + (slope a n (lift n (x : ℂ))).re / n := by
      rw [hslope]
      simp_rw [hcomm]
      field_simp [hn0]
      ring
theorem vertical_ratio_tendsto_boundary_of_regular {n N : ℕ} {f : ℂ → ℂ}
    (hn : 1 ≤ n) (a : Atoms N f) (x : ℝ) (hreg : RegularAt a n (x : ℂ)) :
    Tendsto (verticalRatio a n x) (𝓝[>] (0 : ℝ))
      (𝓝 (1 + (slope a n (lift n (x : ℂ))).re / n)) := by
  have hc (j : Fin N) : (a.node j * lift n (x : ℂ)).re < 1 := by
    have hunit : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
      rw [norm_mul, a.unit, lift_norm]
      simp
    exact re_lt_one_of_unit_ne_one hunit (hreg j)
  have h := vertical_ratio_tendsto_boundary hn a x hc
  rw [vertical_boundary_ratio_eq_slope hn a x hreg] at h
  change Tendsto (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y)
    (𝓝[>] (0 : ℝ)) _
  exact h
theorem vertical_ratio_tendsto_atTop_of_pole {n N : ℕ} {f : ℂ → ℂ}
    (hn : 1 ≤ n) (a : Atoms N f) (x : ℝ)
    (hpole : ¬ RegularAt a n (x : ℂ)) :
    Tendsto (verticalRatio a n x) (𝓝[>] (0 : ℝ)) atTop := by
  obtain ⟨j, hj⟩ : ∃ j : Fin N, a.node j * lift n (x : ℂ) = 1 := by
    by_contra h
    apply hpole
    intro k
    exact fun hk => h ⟨k, hk⟩
  have hnorm (k : Fin N) : ‖a.node k * lift n (x : ℂ)‖ = 1 := by
    rw [norm_mul, a.unit, lift_norm]
    simp
  have hc_le (k : Fin N) : -1 ≤ (a.node k * lift n (x : ℂ)).re ∧
      (a.node k * lift n (x : ℂ)).re ≤ 1 := by
    have habs := Complex.abs_re_le_norm (a.node k * lift n (x : ℂ))
    rw [hnorm k] at habs
    exact abs_le.mp habs
  have hnReal : (0 : ℝ) < n := by positivity
  have hjmass : 0 < a.mass j := a.positive j
  have hterm : Tendsto (fun y : ℝ => a.mass j * Krzyz.Height.scaledKernel (n : ℝ) y 1)
      (𝓝[>] (0 : ℝ)) atTop :=
    Tendsto.const_mul_atTop hjmass (scaledKernel_tendsto_atTop_nhdsGT_zero hnReal)
  have hlower : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ),
      a.mass j * Krzyz.Height.scaledKernel (n : ℝ) y 1 ≤
        Krzyz.Height.weightedRatio Finset.univ a.mass
          (fun k => (a.node k * lift n (x : ℂ)).re) (n : ℝ) y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hypos : 0 < y := Set.mem_Ioi.mp hy
    have hcj : (a.node j * lift n (x : ℂ)).re = 1 := by rw [hj]; simp
    have hnonneg (k : Fin N) : 0 ≤ a.mass k *
        Krzyz.Height.scaledKernel (n : ℝ) y ((a.node k * lift n (x : ℂ)).re) := by
      rw [Krzyz.Height.scaledKernel_eq hnReal]
      have hb : 0 < y / n := div_pos hypos hnReal
      have hden : 0 < y * (Real.cosh (y / n) - (a.node k * lift n (x : ℂ)).re) :=
        mul_pos hypos (by linarith [(Real.one_lt_cosh).2 hb.ne', (hc_le k).2])
      exact mul_nonneg (a.positive k).le (div_nonneg (Real.sinh_nonneg_iff.mpr hb.le) hden.le)
    unfold Krzyz.Height.weightedRatio
    rw [← hcj]
    exact Finset.single_le_sum (fun k hk => hnonneg k) (Finset.mem_univ j)
  have hwt : Tendsto (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass
      (fun k => (a.node k * lift n (x : ℂ)).re) (n : ℝ) y) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) hlower hterm
  have heq : (fun y : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass
      (fun k => (a.node k * lift n (x : ℂ)).re) (n : ℝ) y) =ᶠ[𝓝[>] (0 : ℝ)]
      (verticalRatio a n x) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (vertical_ratio_eq_weighted hn a x y (Set.mem_Ioi.mp hy)).symm
  exact hwt.congr' heq
theorem existsUnique_vertical_crossing (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x L : ℝ)
    (hzero : Tendsto (verticalRatio a n x) (𝓝[>] (0 : ℝ)) (𝓝 L)) (hL : 1 < L) :
    ∃! y : ℝ, 0 < y ∧ (Q a n ((x : ℂ) + (y : ℂ) * I)).im = 0 := by
  let c : Fin N → ℝ := fun j => (a.node j * lift n (x : ℂ)).re
  have hc : ∀ j : Fin N, c j ≤ 1 := by
    intro j
    have hnorm : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
      rw [norm_mul, a.unit, lift_norm]
      simp
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hnorm)).2
  have hcont : ∀ y, 0 < y → ContinuousAt (verticalRatio a n x) y := by
    intro y hy
    have hW := (Krzyz.Height.weightedRatio_hasDerivAt (s := Finset.univ)
      (weight := a.mass) (c := c) (n := (n : ℝ)) (y := y) (by positivity) hy
      (fun j hj => hc j)).continuousAt
    have heq : (fun t : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass c (n : ℝ) t) =ᶠ[𝓝 y]
        (verticalRatio a n x) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
      simpa [verticalRatio, c] using (vertical_ratio_eq_weighted hn a x t ht).symm
    exact hW.congr heq
  have hanti : StrictAntiOn (verticalRatio a n x) (Ioi 0) := by
    change StrictAntiOn (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) (Ioi 0)
    exact vertical_ratio_strictAntiOn hn hN a x
  have hinf : Tendsto (verticalRatio a n x) atTop (𝓝 0) := by
    change Tendsto (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) atTop (𝓝 0)
    exact vertical_ratio_tendsto_zero_atTop hn a x
  obtain ⟨y, ⟨hy, hratio⟩, hunique⟩ :=
    Krzyz.Height.existsUnique_positive_level_one_of_limit hcont hanti hzero hL hinf
  have hcross : (Q a n ((x : ℂ) + (y : ℂ) * I)).im = 0 := by
    have hratio' : (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y = 1 := by
      simpa [verticalRatio] using hratio
    have hY : (Y a n ((x : ℂ) + (y : ℂ) * I)).im = y := by
      simpa using (div_eq_iff (ne_of_gt hy)).mp hratio'
    simp [Q, hY]
  refine ⟨y, ⟨hy, hcross⟩, ?_⟩
  intro z hz
  have hz' : verticalRatio a n x z = 1 := by
    dsimp [verticalRatio]
    have hY : (Y a n ((x : ℂ) + (z : ℂ) * I)).im = z := by
      have hqim := hz.2
      change ((x : ℂ) + (z : ℂ) * I).im -
        (Y a n ((x : ℂ) + (z : ℂ) * I)).im = 0 at hqim
      simp at hqim
      linarith
    rw [hY]
    exact div_self (ne_of_gt hz.1)
  exact hunique z ⟨hz.1, hz'⟩
theorem existsUnique_vertical_crossing_of_regular_slope_pos (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) (hreg : RegularAt a n (x : ℂ))
    (hslope : 0 < (slope a n (lift n (x : ℂ))).re) :
    ∃! y : ℝ, 0 < y ∧ (Q a n ((x : ℂ) + (y : ℂ) * I)).im = 0 := by
  have hzero := vertical_ratio_tendsto_boundary_of_regular hn a x hreg
  have hnReal : 0 < (n : ℝ) := by positivity
  have hL : 1 < 1 + (slope a n (lift n (x : ℂ))).re / n := by
    have := div_pos hslope hnReal
    linarith
  exact existsUnique_vertical_crossing hn hN a x _ hzero hL
theorem existsUnique_vertical_crossing_of_pole (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) (hpole : ¬ RegularAt a n (x : ℂ)) :
    ∃! y : ℝ, 0 < y ∧ (Q a n ((x : ℂ) + (y : ℂ) * I)).im = 0 := by
  have htop := vertical_ratio_tendsto_atTop_of_pole hn a x hpole
  have hnear : ∀ᶠ y in 𝓝[>] (0 : ℝ), 1 < verticalRatio a n x y := by
    filter_upwards [htop.eventually_ge_atTop 2] with y hy
    linarith
  let c : Fin N → ℝ := fun j => (a.node j * lift n (x : ℂ)).re
  have hc : ∀ j : Fin N, c j ≤ 1 := by
    intro j
    have hnorm : ‖a.node j * lift n (x : ℂ)‖ = 1 := by
      rw [norm_mul, a.unit, lift_norm]
      simp
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hnorm)).2
  have hcont : ∀ y, 0 < y → ContinuousAt (verticalRatio a n x) y := by
    intro y hy
    have hW := (Krzyz.Height.weightedRatio_hasDerivAt (s := Finset.univ)
      (weight := a.mass) (c := c) (n := (n : ℝ)) (y := y) (by positivity) hy
      (fun j hj => hc j)).continuousAt
    have heq : (fun t : ℝ => Krzyz.Height.weightedRatio Finset.univ a.mass c (n : ℝ) t) =ᶠ[𝓝 y]
        (verticalRatio a n x) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
      simpa [verticalRatio, c] using (vertical_ratio_eq_weighted hn a x t ht).symm
    exact hW.congr heq
  have hanti : StrictAntiOn (verticalRatio a n x) (Ioi 0) := by
    change StrictAntiOn (fun y : ℝ => (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y) (Ioi 0)
    exact vertical_ratio_strictAntiOn hn hN a x
  obtain ⟨y, ⟨hy, hratio⟩, hunique⟩ :=
    Krzyz.Height.existsUnique_positive_level_one hcont hanti hnear
      (vertical_ratio_tendsto_zero_atTop hn a x)
  have hcross : (Q a n ((x : ℂ) + (y : ℂ) * I)).im = 0 := by
    have hratio' : (Y a n ((x : ℂ) + (y : ℂ) * I)).im / y = 1 := by
      simpa [verticalRatio] using hratio
    have hY : (Y a n ((x : ℂ) + (y : ℂ) * I)).im = y := by
      simpa using (div_eq_iff (ne_of_gt hy)).mp hratio'
    simp [Q, hY]
  refine ⟨y, ⟨hy, hcross⟩, ?_⟩
  intro z hz
  have hz' : verticalRatio a n x z = 1 := by
    dsimp [verticalRatio]
    have hY : (Y a n ((x : ℂ) + (z : ℂ) * I)).im = z := by
      have hqim := hz.2
      change ((x : ℂ) + (z : ℂ) * I).im -
        (Y a n ((x : ℂ) + (z : ℂ) * I)).im = 0 at hqim
      simp at hqim
      linarith
    rw [hY]
    exact div_self (ne_of_gt hz.1)
  exact hunique z ⟨hz.1, hz'⟩
public noncomputable def verticalHeight (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) : ℝ := by
  classical
  exact if hpole : ¬ RegularAt a n (x : ℂ) then
    Classical.choose (existsUnique_vertical_crossing_of_pole hn hN a x hpole).exists
  else if hslope : 0 < (slope a n (lift n (x : ℂ))).re then
    Classical.choose
      (existsUnique_vertical_crossing_of_regular_slope_pos hn hN a x (Classical.not_not.mp hpole) hslope).exists
  else 0
theorem verticalHeight_pos_iff (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) :
    0 < verticalHeight hn hN a x ↔
      ¬ RegularAt a n (x : ℂ) ∨ 0 < (slope a n (lift n (x : ℂ))).re := by
  classical
  by_cases hpole : ¬ RegularAt a n (x : ℂ)
  · have hpos := (Classical.choose_spec
      (existsUnique_vertical_crossing_of_pole hn hN a x hpole).exists).1
    simp [verticalHeight, hpole, hpos]
  · by_cases hslope : 0 < (slope a n (lift n (x : ℂ))).re
    · have hreg : RegularAt a n (x : ℂ) := Classical.not_not.mp hpole
      have hpos := (Classical.choose_spec
        (existsUnique_vertical_crossing_of_regular_slope_pos hn hN a x hreg hslope).exists).1
      simp [verticalHeight, hpole, hslope, hpos]
    · simp [verticalHeight, hpole, hslope]
theorem verticalHeight_nonneg (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) : 0 ≤ verticalHeight hn hN a x := by
  classical
  by_cases hpole : ¬ RegularAt a n (x : ℂ)
  · exact le_of_lt ((verticalHeight_pos_iff hn hN a x).2 (Or.inl hpole))
  · by_cases hslope : 0 < (slope a n (lift n (x : ℂ))).re
    · exact le_of_lt ((verticalHeight_pos_iff hn hN a x).2 (Or.inr hslope))
    · simp [verticalHeight, hpole, hslope]
theorem verticalHeight_crosses (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) :
    (Q a n ((x : ℂ) + (verticalHeight hn hN a x : ℂ) * I)).im = 0 := by
  classical
  by_cases hpole : ¬ RegularAt a n (x : ℂ)
  · simpa [verticalHeight, hpole] using
      (Classical.choose_spec (existsUnique_vertical_crossing_of_pole hn hN a x hpole).exists).2
  · have hreg : RegularAt a n (x : ℂ) := Classical.not_not.mp hpole
    by_cases hslope : 0 < (slope a n (lift n (x : ℂ))).re
    · simpa [verticalHeight, hpole, hslope] using
        (Classical.choose_spec
          (existsUnique_vertical_crossing_of_regular_slope_pos hn hN a x hreg hslope).exists).2
    · have hw : verticalHeight hn hN a x = 0 := by simp [verticalHeight, hpole, hslope]
      rw [hw]
      simpa [Q] using Y_im_real_axis_eq_zero a x
theorem verticalHeight_signs (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) {z : ℂ} (hz : 0 < z.im) :
    (0 < (Q a n z).im ↔ verticalHeight hn hN a z.re < z.im) ∧
    ((Q a n z).im < 0 ↔ z.im < verticalHeight hn hN a z.re) := by
  rw [← Complex.re_add_im z]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
    mul_zero, mul_one, add_zero, zero_add, sub_zero]
  by_cases hpos : 0 < verticalHeight hn hN a z.re
  · have hw := hpos
    have hcross := verticalHeight_crosses hn hN a z.re
    have hroot : verticalRatio a n z.re (verticalHeight hn hN a z.re) = 1 := by
      have hq := q_im_eq_height_mul_ratio (n := n) a z.re
        (verticalHeight hn hN a z.re) hw
      rw [hcross] at hq
      have hfac := (mul_eq_zero.mp hq.symm).resolve_left (ne_of_gt hw)
      linarith
    have hanti : StrictAntiOn (verticalRatio a n z.re) (Ioi 0) := by
      change StrictAntiOn (fun y : ℝ => (Y a n ((z.re : ℂ) + (y : ℂ) * I)).im / y) (Ioi 0)
      exact vertical_ratio_strictAntiOn hn hN a z.re
    have hside := Krzyz.Height.strictAnti_level_one_signs hanti hw hroot z.im hz
    rw [q_im_eq_height_mul_ratio (n := n) a z.re z.im hz]
    have hpositive : 0 < z.im * (1 - verticalRatio a n z.re z.im) ↔
        verticalRatio a n z.re z.im < 1 := by
      rw [mul_pos_iff_of_pos_left hz, sub_pos]
    have hnegative : z.im * (1 - verticalRatio a n z.re z.im) < 0 ↔
        1 < verticalRatio a n z.re z.im := by
      constructor
      · intro hneg
        have hfactor : 1 - verticalRatio a n z.re z.im < 0 := by
          by_contra hnot
          exact (not_lt_of_ge (mul_nonneg hz.le (le_of_not_gt hnot))) hneg
        linarith
      · intro hratio
        exact mul_neg_of_pos_of_neg hz (by linarith)
    exact ⟨hpositive.trans hside.1, hnegative.trans hside.2⟩
  · have hw : verticalHeight hn hN a z.re = 0 := by
      apply le_antisymm (le_of_not_gt hpos)
      exact verticalHeight_nonneg hn hN a z.re
    have hreg : RegularAt a n (z.re : ℂ) := by
      by_contra hpole
      have := (verticalHeight_pos_iff hn hN a z.re).2 (Or.inl hpole)
      exact hpos this
    have hslope : ¬ 0 < (slope a n (lift n (z.re : ℂ))).re := by
      intro hs
      have := (verticalHeight_pos_iff hn hN a z.re).2 (Or.inr hs)
      exact hpos this
    have hlim := vertical_ratio_tendsto_boundary_of_regular hn a z.re hreg
    have hlimle : 1 + (slope a n (lift n (z.re : ℂ))).re / n ≤ 1 := by
      have hnR : 0 < (n : ℝ) := by positivity
      have hs : (slope a n (lift n (z.re : ℂ))).re ≤ 0 := le_of_not_gt hslope
      have hd : (slope a n (lift n (z.re : ℂ))).re / n ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hs hnR.le
      linarith
    have hanti : StrictAntiOn (verticalRatio a n z.re) (Ioi 0) := by
      change StrictAntiOn (fun y : ℝ => (Y a n ((z.re : ℂ) + (y : ℂ) * I)).im / y) (Ioi 0)
      exact vertical_ratio_strictAntiOn hn hN a z.re
    have hratio : verticalRatio a n z.re z.im < 1 :=
      (Krzyz.Height.strictAnti_lt_of_nhdsGT_limit hanti hlim hz).trans_le hlimle
    rw [q_im_eq_height_mul_ratio a z.re z.im hz]
    have hqpos : 0 < z.im * (1 - verticalRatio a n z.re z.im) :=
      mul_pos hz (sub_pos.mpr hratio)
    constructor
    · constructor
      · intro _
        simpa [hw] using hz
      · intro _
        exact hqpos
    · constructor
      · intro hneg
        exact False.elim ((not_lt_of_ge hqpos.le) hneg)
      · intro hlt
        have hlt' : z.im < 0 := by simpa [hw] using hlt
        exact False.elim ((not_lt_of_ge hz.le) hlt')
theorem verticalHeight_continuousAt (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) : ContinuousAt (verticalHeight hn hN a) x := by
  apply Metric.continuousAt_iff'.2
  intro ε hε
  have hQcont (y : ℝ) (hy : 0 < y) :
      ContinuousAt (fun t : ℝ => (Q a n ((t : ℂ) + (y : ℂ) * I)).im) x := by
    let z : ℂ := (x : ℂ) + (y : ℂ) * I
    have hz : 0 < z.im := by dsimp [z]; simp [hy]
    have hreg := regular_nonreal a hn (ne_of_gt hz)
    have hcurve : ContinuousAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) x := by
      exact continuous_ofReal.continuousAt.add continuousAt_const
    have hq : ContinuousAt (Q a n) ((x : ℂ) + (y : ℂ) * I) :=
      (analytic_Q a hreg).continuousAt
    have hImQ : ContinuousAt (fun w : ℂ => (Q a n w).im)
        ((x : ℂ) + (y : ℂ) * I) :=
      Complex.continuous_im.continuousAt.comp hq
    have hfinal : ContinuousAt
        (fun t : ℝ => (fun w : ℂ => (Q a n w).im) ((t : ℂ) + (y : ℂ) * I)) x := by
      exact ContinuousAt.comp' (f := fun t : ℝ => (t : ℂ) + (y : ℂ) * I)
        (x := x) hImQ hcurve
    simpa only [Function.comp_def] using hfinal
  by_cases hw : 0 < verticalHeight hn hN a x
  · let δ := min (ε / 2) (verticalHeight hn hN a x / 2)
    let lo := verticalHeight hn hN a x - δ
    let hi := verticalHeight hn hN a x + ε / 2
    have hδpos : 0 < δ := by
      dsimp [δ]
      exact lt_min (by positivity) (by positivity)
    have hδeps : δ < ε := by
      have hδle : δ ≤ ε / 2 := min_le_left _ _
      dsimp [δ]
      linarith
    have hδheight : δ < verticalHeight hn hN a x := by
      have hδle : δ ≤ verticalHeight hn hN a x / 2 := min_le_right _ _
      dsimp [δ]
      linarith
    have hlo : 0 < lo := by dsimp [lo]; linarith
    have hlo_lt : lo < verticalHeight hn hN a x := by dsimp [lo]; linarith
    have hlo_eps : verticalHeight hn hN a x - ε < lo := by
      dsimp [lo]
      linarith
    have hhi : verticalHeight hn hN a x < hi := by dsimp [hi]; linarith
    have hhi_eps : hi < verticalHeight hn hN a x + ε := by dsimp [hi]; linarith
    have hhiPos : 0 < hi := by dsimp [hi]; linarith
    have hloIm : 0 < ((x : ℂ) + (lo : ℂ) * I).im := by simp [hlo]
    have hhiIm : 0 < ((x : ℂ) + (hi : ℂ) * I).im := by
      simpa using hhiPos
    have hnegBase : (Q a n ((x : ℂ) + (lo : ℂ) * I)).im < 0 := by
      have hparts : ((x : ℂ) + (lo : ℂ) * I).re = x ∧
          ((x : ℂ) + (lo : ℂ) * I).im = lo := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (x : ℂ) + (lo : ℂ) * I) hloIm).2
      have hlt : ((x : ℂ) + (lo : ℂ) * I).im <
          verticalHeight hn hN a ((x : ℂ) + (lo : ℂ) * I).re := by
        rw [hparts.2, hparts.1]
        exact hlo_lt
      exact hsign.mpr hlt
    have hposBase : 0 < (Q a n ((x : ℂ) + (hi : ℂ) * I)).im := by
      have hparts : ((x : ℂ) + (hi : ℂ) * I).re = x ∧
          ((x : ℂ) + (hi : ℂ) * I).im = hi := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (x : ℂ) + (hi : ℂ) * I) hhiIm).1
      have hlt : verticalHeight hn hN a ((x : ℂ) + (hi : ℂ) * I).re <
          ((x : ℂ) + (hi : ℂ) * I).im := by
        rw [hparts.1, hparts.2]
        exact hhi
      exact hsign.mpr hlt
    have hnegNear := (hQcont lo hlo).eventually (Iio_mem_nhds hnegBase)
    have hposNear := (hQcont hi (lt_trans hw hhi)).eventually (Ioi_mem_nhds hposBase)
    filter_upwards [hnegNear, hposNear] with t htlo hthi
    have hloT : 0 < ((t : ℂ) + (lo : ℂ) * I).im := by simp [hlo]
    have hhiT : 0 < ((t : ℂ) + (hi : ℂ) * I).im := hhiIm
    have hlow : lo < verticalHeight hn hN a t := by
      have hparts : ((t : ℂ) + (lo : ℂ) * I).re = t ∧
          ((t : ℂ) + (lo : ℂ) * I).im = lo := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (t : ℂ) + (lo : ℂ) * I) hloT).2.mp htlo
      rw [hparts.1, hparts.2] at hsign
      exact hsign
    have hhigh : verticalHeight hn hN a t < hi := by
      have hparts : ((t : ℂ) + (hi : ℂ) * I).re = t ∧
          ((t : ℂ) + (hi : ℂ) * I).im = hi := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (t : ℂ) + (hi : ℂ) * I)
        hhiT).1.mp hthi
      rw [hparts.1, hparts.2] at hsign
      exact hsign
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have hw0 : verticalHeight hn hN a x = 0 := by
      apply le_antisymm (le_of_not_gt hw)
      exact verticalHeight_nonneg hn hN a x
    let y := ε / 2
    have hy : 0 < y := by dsimp [y]; positivity
    have hposBase : 0 < (Q a n ((x : ℂ) + (y : ℂ) * I)).im := by
      have hxim : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy]
      have hparts : ((x : ℂ) + (y : ℂ) * I).re = x ∧
          ((x : ℂ) + (y : ℂ) * I).im = y := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (x : ℂ) + (y : ℂ) * I) hxim).1
      have hlt : verticalHeight hn hN a ((x : ℂ) + (y : ℂ) * I).re <
          ((x : ℂ) + (y : ℂ) * I).im := by
        rw [hparts.1, hparts.2, hw0]
        exact hy
      exact hsign.mpr hlt
    have hposNear := (hQcont y hy).eventually (Ioi_mem_nhds hposBase)
    filter_upwards [hposNear] with t ht
    have hyt : 0 < ((t : ℂ) + (y : ℂ) * I).im := by simp [hy]
    have hbound : verticalHeight hn hN a t < y := by
      have hparts : ((t : ℂ) + (y : ℂ) * I).re = t ∧
          ((t : ℂ) + (y : ℂ) * I).im = y := by simp
      have hsign := (verticalHeight_signs hn hN a (z := (t : ℂ) + (y : ℂ) * I) hyt).1.mp ht
      rw [hparts.1, hparts.2] at hsign
      exact hsign
    rw [Real.dist_eq, abs_lt]
    constructor
    · rw [hw0]
      have hwt := verticalHeight_nonneg hn hN a t
      linarith
    · rw [hw0]
      dsimp [y] at hbound
      linarith
theorem verticalHeight_eq_of_q_im_profile (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x₁ x₂ : ℝ)
    (hprofile : ∀ y : ℝ,
      (Q a n ((x₁ : ℂ) + (y : ℂ) * I)).im =
        (Q a n ((x₂ : ℂ) + (y : ℂ) * I)).im) :
    verticalHeight hn hN a x₁ = verticalHeight hn hN a x₂ := by
  let w₁ := verticalHeight hn hN a x₁
  let w₂ := verticalHeight hn hN a x₂
  have hnonneg₁ : 0 ≤ w₁ := verticalHeight_nonneg hn hN a x₁
  have hnonneg₂ : 0 ≤ w₂ := verticalHeight_nonneg hn hN a x₂
  have hcross₁ : (Q a n ((x₁ : ℂ) + (w₁ : ℂ) * I)).im = 0 := by
    exact verticalHeight_crosses hn hN a x₁
  have hcross₂ : (Q a n ((x₂ : ℂ) + (w₂ : ℂ) * I)).im = 0 := by
    exact verticalHeight_crosses hn hN a x₂
  by_cases h₁ : 0 < w₁
  · by_cases h₂ : 0 < w₂
    · rcases lt_trichotomy w₁ w₂ with hlt | heq | hgt
      · have hsign := verticalHeight_signs hn hN a
          (z := (x₁ : ℂ) + (w₂ : ℂ) * I) (by simpa using h₂)
        have hpos := hsign.1.mpr (by simpa [w₁] using hlt)
        have hprof := hprofile w₂
        rw [hcross₂] at hprof
        linarith
      · simpa [w₁, w₂] using heq
      · have hsign := verticalHeight_signs hn hN a
          (z := (x₁ : ℂ) + (w₂ : ℂ) * I) (by simpa using h₂)
        have hneg := hsign.2.mpr (by simpa [w₁] using hgt)
        have hprof := hprofile w₂
        rw [hcross₂] at hprof
        linarith
    · have hz₂ : w₂ = 0 := le_antisymm (le_of_not_gt h₂) hnonneg₂
      have hprofile₁ := hprofile w₁
      rw [hcross₁] at hprofile₁
      have hsign := verticalHeight_signs hn hN a
        (z := (x₂ : ℂ) + (w₁ : ℂ) * I) (by simpa using h₁)
      have hpos := hsign.1.mpr (by simpa [w₂, hz₂] using h₁)
      linarith
  · have hz₁ : w₁ = 0 := le_antisymm (le_of_not_gt h₁) hnonneg₁
    by_cases h₂ : 0 < w₂
    · have hprofile₂ := hprofile w₂
      rw [hcross₂] at hprofile₂
      have hsign := verticalHeight_signs hn hN a
        (z := (x₁ : ℂ) + (w₂ : ℂ) * I) (by simpa using h₂)
      have hpos := hsign.1.mpr (by simpa [w₁, hz₁] using h₂)
      linarith
    · have hz₂ : w₂ = 0 := le_antisymm (le_of_not_gt h₂) hnonneg₂
      simp [w₁, w₂, hz₁, hz₂]
theorem verticalHeight_continuous (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) : Continuous (verticalHeight hn hN a) := by
  rw [continuous_iff_continuousAt]
  exact fun x => verticalHeight_continuousAt hn hN a x
theorem verticalHeight_regular (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) :
    RegularAt a n ((x : ℂ) + (verticalHeight hn hN a x : ℂ) * I) := by
  have hw := verticalHeight_nonneg hn hN a x
  by_cases hpos : 0 < verticalHeight hn hN a x
  · apply regular_nonreal a hn
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, zero_mul,
      mul_one, add_zero]
    simpa using ne_of_gt hpos
  · have hw0 : verticalHeight hn hN a x = 0 := le_antisymm (le_of_not_gt hpos) hw
    have hreg : RegularAt a n (x : ℂ) := by
      by_contra hpole
      exact (not_lt_of_ge (le_of_not_gt hpos))
        ((verticalHeight_pos_iff hn hN a x).2 (Or.inl hpole))
    simpa [hw0] using hreg
theorem verticalHeight_periodic (hn : 1 ≤ n) (hN : 1 ≤ N)
    (a : Atoms N f) (x : ℝ) :
    verticalHeight hn hN a (x + period n) = verticalHeight hn hN a x := by
  apply verticalHeight_eq_of_q_im_profile hn hN a (x + period n) x
  intro y
  have harg : ((x + period n : ℝ) : ℂ) + (y : ℂ) * I =
      ((x : ℂ) + (y : ℂ) * I) + (period n : ℂ) := by
    push_cast
    ring
  rw [harg, periodic a hn ((x : ℂ) + (y : ℂ) * I)]
  simp
end Krzyz.Phase
end

-- === MOD 136: Krzyz.Blaschke ===
noncomputable section
open Complex Filter Topology
open scoped ComplexConjugate
namespace Krzyz.Trace
public def blaschke (s z : ℂ) : ℂ := (z - s) / (1 - star s * z)
public def blaschkeInv (s z : ℂ) : ℂ := (1 - star s * z) / (z - s)
public def blaschkeSlope (s p : ℂ) : ℂ := p * (1 - star s * s) / (1 - star s * p) ^ 2
public def blaschkeInvSlope (s p : ℂ) : ℂ := -p * (1 - star s * s) / (p - s) ^ 2
public def reParts {N : ℕ} (C : ℂ) (b u : Fin N → ℂ) : Direction N where
  c := C.re
  b := fun j => (b j).re
  u := fun j => (u j).re
public def imParts {N : ℕ} (C : ℂ) (b u : Fin N → ℂ) : Direction N where
  c := C.im
  b := fun j => (b j).im
  u := fun j => (u j).im
lemma reParts_complex (w : ℂ) : (w.re : ℂ) + I * (w.im : ℂ) = w := by
  calc
    (w.re : ℂ) + I * (w.im : ℂ) = (w.re : ℂ) + (w.im : ℂ) * I := by ring
    _ = w := Complex.re_add_im w
lemma imParts_complex (w : ℂ) : (w.re : ℂ) - I * (w.im : ℂ) = star w := by
  calc
    (w.re : ℂ) - I * (w.im : ℂ) = star ((w.re : ℂ) + I * (w.im : ℂ)) := by
      simp [Complex.conj_I]
      ring
    _ = star w := congrArg star (reParts_complex w)
lemma field_re_im_parts {N : ℕ} (v : Fin N → ℂ) (m : Fin N → ℝ)
    (C : ℂ) (b u : Fin N → ℂ) (z : ℂ) :
    field v m (reParts C b u) z + I * field v m (imParts C b u) z =
      C + ∑ j, ((m j : ℂ) * b j * U (v j) z + I * u j * herglotz (v j) z) := by
  have hsum :
      (∑ j, ((m j : ℂ) * (b j).re * U (v j) z + I * (u j).re * herglotz (v j) z)) +
        I * ∑ j, ((m j : ℂ) * (b j).im * U (v j) z + I * (u j).im * herglotz (v j) z) =
      ∑ j, (((m j : ℂ) * (b j).re * U (v j) z + I * (u j).re * herglotz (v j) z) +
        I * ((m j : ℂ) * (b j).im * U (v j) z + I * (u j).im * herglotz (v j) z)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ((C.re : ℂ) + I * (C.im : ℂ)) +
        ((∑ j, ((m j : ℂ) * (b j).re * U (v j) z + I * (u j).re * herglotz (v j) z)) +
          I * ∑ j, ((m j : ℂ) * (b j).im * U (v j) z + I * (u j).im * herglotz (v j) z)) := by
      simp only [field, reParts, imParts, mul_add, Finset.mul_sum]
      abel
    _ = C + ∑ j, ((m j : ℂ) * b j * U (v j) z + I * u j * herglotz (v j) z) := by
      rw [reParts_complex, hsum]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      calc
        _ = (m j : ℂ) * ((b j).re + I * (b j).im) * U (v j) z +
            I * ((u j).re + I * (u j).im) * herglotz (v j) z := by
          ring_nf
        _ = _ := by rw [reParts_complex (b j), reParts_complex (u j)]
lemma field_re_im_parts_minus {N : ℕ} (v : Fin N → ℂ) (m : Fin N → ℝ)
    (C : ℂ) (b u : Fin N → ℂ) (z : ℂ) :
    field v m (reParts C b u) z - I * field v m (imParts C b u) z =
      star C + ∑ j, ((m j : ℂ) * star (b j) * U (v j) z +
        I * star (u j) * herglotz (v j) z) := by
  have h := field_re_im_parts v m (star C) (fun j => star (b j))
    (fun j => star (u j)) z
  have hparts :
      field v m (reParts C b u) z - I * field v m (imParts C b u) z =
        field v m (reParts (star C) (fun j => star (b j)) (fun j => star (u j))) z +
          I * field v m (imParts (star C) (fun j => star (b j)) (fun j => star (u j))) z := by
    simp [field, reParts, imParts, Complex.conj_re, Complex.conj_im,
      Finset.sum_add_distrib]
    ring
  exact hparts.trans h
lemma blaschkeSlope_conj_U {s v : ℂ} (hs : s ≠ 0) (hv : ‖v‖ = 1)
    (hden : 1 - star s * v⁻¹ ≠ 0) :
    blaschkeSlope s v⁻¹ =
      -((1 - star s * s) / (2 * star s)) * star (U v s) := by
  have hvconj : star v = v⁻¹ := (Complex.inv_eq_conj hv).symm
  have hden' : 1 - v⁻¹ * star s ≠ 0 := by simpa [mul_comm] using hden
  unfold blaschkeSlope U
  simp [hvconj]
  field_simp [hs, hden, hden']
lemma inv_of_unit_product {p v : ℂ} (hpv : p * v = 1) : p⁻¹ = v := by
  have hp0 : p ≠ 0 := by
    intro hp
    rw [hp] at hpv
    simp at hpv
  calc
    p⁻¹ = p⁻¹ * (p * v) := by rw [hpv]; simp
    _ = (p⁻¹ * p) * v := by ring
    _ = v := by simp [hp0]
lemma herglotz_inv_form {p v z : ℂ} (hpv : p * v = 1)
    (hvz : 1 - v * z ≠ 0) (hpz : p - z ≠ 0) :
    herglotz v z = (p + z) / (p - z) := by
  have hp0 : p ≠ 0 := by
    intro hp
    have : p * v = 0 := by simp [hp]
    exact absurd (hpv.symm.trans this) (by norm_num)
  have hpInv := inv_of_unit_product hpv
  have hzInv : 1 - p⁻¹ * z ≠ 0 := by simpa [hpInv] using hvz
  unfold herglotz
  rw [← hpInv]
  field_simp [hp0, hvz, hzInv, hpz]
lemma U_inv_form {p v z : ℂ} (hpv : p * v = 1)
    (_hvz : 1 - v * z ≠ 0) (hpz : p - z ≠ 0) :
    U v z = -2 * p * z / (p - z) ^ 2 := by
  have hp0 : p ≠ 0 := by
    intro hp
    have : p * v = 0 := by simp [hp]
    exact absurd (hpv.symm.trans this) (by norm_num)
  have hpInv := inv_of_unit_product hpv
  have hden : 1 - v * z = (p - z) / p := by
    field_simp [hp0]
    linear_combination -z * hpv
  have hdenInv : 1 - p⁻¹ * z = (p - z) / p := by simpa [hpInv] using hden
  unfold U
  rw [← hpInv, hdenInv]
  field_simp [hp0, hpz, _hvz]
lemma blaschke_atom_identity {s p v z : ℂ} (hp : p = v⁻¹) (hv0 : v ≠ 0)
    (hz1 : 1 - star s * z ≠ 0) (hp1 : 1 - star s * p ≠ 0)
    (hvz : 1 - v * z ≠ 0) :
    (blaschke s z - blaschke s p) * U v z - blaschkeSlope s p * herglotz v z =
      -blaschkeSlope s p * herglotz (star s) z := by
  have hz1' : 1 - z * star s ≠ 0 := by simpa [mul_comm] using hz1
  have hp1' : 1 - p * star s ≠ 0 := by simpa [mul_comm] using hp1
  have hvz' : 1 - z * v ≠ 0 := by simpa [mul_comm] using hvz
  have hpv : p * v = 1 := by rw [hp]; simp [hv0]
  have hpz : p - z ≠ 0 := by
    intro h
    apply hvz
    have hpz' : p = z := sub_eq_zero.mp h
    have this : v * p = v * z := congrArg (fun w : ℂ => v * w) hpz'
    have hvp : v * p = 1 := by simpa [mul_comm] using hpv
    rw [hvp] at this
    exact sub_eq_zero.mpr this
  rw [U_inv_form hpv hvz hpz, herglotz_inv_form hpv hvz hpz]
  unfold blaschke blaschkeSlope herglotz
  field_simp [hz1, hp1, hvz, hz1', hp1', hvz', hpz]; ring
lemma blaschkeInv_atom_identity {s p v z : ℂ} (hp : p = v⁻¹) (hv0 : v ≠ 0)
    (hs : s ≠ 0) (hzs : z - s ≠ 0) (hps : p - s ≠ 0) (hvz : 1 - v * z ≠ 0)
    (hz1 : 1 - star s * z ≠ 0) :
    (blaschkeInv s z - blaschkeInv s p) * U v z -
      blaschkeInvSlope s p * herglotz v z =
      -blaschkeInvSlope s p * herglotz s⁻¹ z := by
  have hz1' : 1 - z * star s ≠ 0 := by simpa [mul_comm] using hz1
  have hvz' : 1 - z * v ≠ 0 := by simpa [mul_comm] using hvz
  have hsz : s - z ≠ 0 := by simpa using neg_ne_zero.mpr hzs
  have hpv : p * v = 1 := by rw [hp]; simp [hv0]
  have hpz : p - z ≠ 0 := by
    intro h
    apply hvz
    have hpz' : p = z := sub_eq_zero.mp h
    have this : v * p = v * z := congrArg (fun w : ℂ => v * w) hpz'
    have hvp : v * p = 1 := by simpa [mul_comm] using hpv
    rw [hvp] at this
    exact sub_eq_zero.mpr this
  have hsInv : 1 - s⁻¹ * z ≠ 0 := by
    intro h
    apply hzs
    have hzEq : s⁻¹ * z = 1 := (sub_eq_zero.mp h).symm
    have hzEq' : z = s := by
      calc
        z = (s * s⁻¹) * z := by simp [hs]
        _ = s * (s⁻¹ * z) := by ring
        _ = s := by rw [hzEq]; simp
    exact sub_eq_zero.mpr hzEq'
  rw [U_inv_form hpv hvz hpz, herglotz_inv_form hpv hvz hpz]
  have hHs : herglotz s⁻¹ z = (s + z) / (s - z) := by
    unfold herglotz
    field_simp [hs, hsInv, hsz]
  rw [hHs]
  unfold blaschkeInv blaschkeInvSlope
  field_simp [hs, hzs, hsz, hps, hvz, hz1, hz1', hvz', hpz]; ring
lemma one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have he : w = 1 := (sub_eq_zero.mp h).symm
  have hn : ‖w‖ = 1 := by rw [he]; simp
  linarith
theorem pair_of_A_zero {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (v : Fin N → ℂ) (m : Fin N → ℝ) (s : ℂ)
    (hv : ∀ j, ‖v j‖ = 1) (hm : ∀ j, 0 < m j)
    (hs : ‖s‖ < 1) (hA : A n v m s = 0) :
    ∃ d e, Pair n v m d e := by
  have hnpos : 0 < n := by omega
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnpos)
  have hs0 : s ≠ 0 := by
    intro hs0
    have hzero : (0 : ℂ) - (n : ℂ) = 0 := by simpa [A, U, hs0] using hA
    have hEq : (0 : ℂ) = (n : ℂ) := sub_eq_zero.mp hzero
    exact hnC hEq.symm
  have hSumU : ∑ j, (m j : ℂ) * U (v j) s = (n : ℂ) := by
    have h' : (∑ j, (m j : ℂ) * U (v j) s) - (n : ℂ) = 0 := by
      simpa [A] using hA
    exact sub_eq_zero.mp h'
  have hSumUstar : ∑ j, (m j : ℂ) * star (U (v j) s) = (n : ℂ) := by
    have h := congrArg star hSumU
    simpa using h
  let r : ℝ := ‖s‖ / 2
  have hsNormPos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hrlt : r < 1 := by dsimp [r]; linarith
  have hrltS : r < ‖s‖ := by dsimp [r]; linarith
  let c : ℂ := star s
  let D : ℂ := 1 - c * s
  let C : ℂ := (n : ℂ) * (1 + c * s) / (2 * c)
  let b : Fin N → ℂ := fun j => blaschke s ((v j)⁻¹)
  let ell : Fin N → ℂ := fun j => blaschkeSlope s ((v j)⁻¹)
  let w : Fin N → ℂ := fun j => -I * (m j : ℂ) * ell j
  let Splus : ℂ := ∑ j, (m j : ℂ) * ell j
  let bm : Fin N → ℂ := fun j => blaschkeInv s ((v j)⁻¹)
  let ellm : Fin N → ℂ := fun j => blaschkeInvSlope s ((v j)⁻¹)
  let Sminus : ℂ := ∑ j, (m j : ℂ) * ellm j
  let d : Direction N := reParts C b w
  let e : Direction N := imParts C b w
  have hc0 : c ≠ 0 := by simpa [c] using star_ne_zero.mpr hs0
  have hcNorm : ‖c‖ < 1 := by simpa [c] using hs
  have hv0 (j : Fin N) : v j ≠ 0 := norm_pos_iff.mp (by rw [hv j]; exact zero_lt_one)
  have hpUnit (j : Fin N) : ‖(v j)⁻¹‖ = 1 := by simp [hv j]
  have hdenAtom (j : Fin N) : 1 - c * (v j)⁻¹ ≠ 0 := by
    apply one_sub_ne_zero_of_norm_lt_one
    rw [norm_mul, hpUnit]
    simpa using hcNorm
  have hEll (j : Fin N) : ell j = -(D / (2 * c)) * star (U (v j) s) := by
    dsimp [ell, D, c]
    exact blaschkeSlope_conj_U hs0 (hv j) (by simpa [c] using hdenAtom j)
  have hvS (j : Fin N) : 1 - v j * s ≠ 0 := by
    apply one_sub_ne_zero_of_norm_lt_one
    rw [norm_mul, hv j, one_mul]
    exact hs
  have hPoleS (j : Fin N) : (v j)⁻¹ - s ≠ 0 := by
    intro h
    have hEq := congrArg norm (sub_eq_zero.mp h)
    rw [hpUnit j] at hEq
    linarith
  have hEllm (j : Fin N) : ellm j = (D / (2 * s)) * U (v j) s := by
    have hpv : (v j)⁻¹ * v j = 1 := by simp [hv0 j]
    have hform := U_inv_form hpv (hvS j) (by
      simpa using hPoleS j)
    dsimp [ellm, blaschkeInvSlope, D, c]
    rw [hform]
    field_simp [hs0, hPoleS j]
  have hSumPlus : Splus = -(n : ℂ) * D / (2 * c) := by
    dsimp [Splus]
    calc
      ∑ j, (m j : ℂ) * ell j =
          ∑ j, (-(D / (2 * c))) * ((m j : ℂ) * star (U (v j) s)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hEll j]
        ring
      _ = (-(D / (2 * c))) * ∑ j, (m j : ℂ) * star (U (v j) s) := by
        rw [Finset.mul_sum]
      _ = -(n : ℂ) * D / (2 * c) := by rw [hSumUstar]; ring
  have hSumMinus : Sminus = (n : ℂ) * D / (2 * s) := by
    dsimp [Sminus]
    calc
      ∑ j, (m j : ℂ) * ellm j =
          ∑ j, (D / (2 * s)) * ((m j : ℂ) * U (v j) s) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hEllm j]
        ring
      _ = (D / (2 * s)) * ∑ j, (m j : ℂ) * U (v j) s := by
        rw [Finset.mul_sum]
      _ = (n : ℂ) * D / (2 * s) := by rw [hSumU]; ring
  have hBconj (j : Fin N) : bm j = star (b j) := by
    let p : ℂ := (v j)⁻¹
    have hp0 : p ≠ 0 := inv_ne_zero (hv0 j)
    have hpv : p * v j = 1 := by dsimp [p]; simp [hv0 j]
    have hpInv := inv_of_unit_product hpv
    have hpStar : star p = v j := by
      dsimp [p]
      simp [Complex.inv_eq_conj (hv j)]
    have hnum : 1 - c * p = p * (v j - c) := by
      calc
        1 - c * p = p * v j - p * c := by rw [hpv]; ring
        _ = p * (v j - c) := by ring
    have hpsv : p * (s * v j) = s := by
      calc
        p * (s * v j) = s * (p * v j) := by ring
        _ = s := by rw [hpv]; ring
    have hden : p - s = p * (1 - s * v j) := by
      calc
        p - s = p - p * (s * v j) := by rw [hpsv]
        _ = p * (1 - s * v j) := by ring
    have hden1 : 1 - s * v j ≠ 0 := by
      apply one_sub_ne_zero_of_norm_lt_one
      rw [norm_mul, hv j]
      simpa using hs
    change (1 - c * p) / (p - s) = star ((p - s) / (1 - c * p))
    simp [c, hpStar]
    have hnum' : 1 - star s * p = p * (v j - star s) := by simpa [c] using hnum
    have hcross : (1 - star s * p) * (1 - s * v j) =
        (v j - star s) * (p - s) := by
      calc
        (1 - star s * p) * (1 - s * v j) =
            p * (v j - star s) * (1 - s * v j) := by rw [hnum']
        _ = (v j - star s) * (p * (1 - s * v j)) := by ring
        _ = (v j - star s) * (p - s) := by rw [hden]
    have hps : p - s ≠ 0 := by simpa [p] using hPoleS j
    field_simp [hden1, hps]
    simpa [mul_comm] using hcross
  have hEllm_conj (j : Fin N) : ellm j = -star (ell j) := by
    let p : ℂ := (v j)⁻¹
    have hp0 : p ≠ 0 := inv_ne_zero (hv0 j)
    have hpv : p * v j = 1 := by dsimp [p]; simp [hv0 j]
    have hpInv := inv_of_unit_product hpv
    have hpStar : star p = v j := by
      dsimp [p]
      simp [Complex.inv_eq_conj (hv j)]
    have hpsv : p * (s * v j) = s := by
      calc
        p * (s * v j) = s * (p * v j) := by ring
        _ = s := by rw [hpv]; ring
    have hden : p - s = p * (1 - s * v j) := by
      calc
        p - s = p - p * (s * v j) := by rw [hpsv]
        _ = p * (1 - s * v j) := by ring
    have hden1 : 1 - s * v j ≠ 0 := by
      apply one_sub_ne_zero_of_norm_lt_one
      rw [norm_mul, hv j]
      simpa using hs
    change -p * (1 - c * s) / (p - s) ^ 2 =
      -star (p * (1 - c * s) / (1 - c * p) ^ 2)
    simp [c, hpStar]
    rw [hden]
    field_simp [hp0, hden1, hs0]
    have hpdv : p * (1 - star s * s) * v j = 1 - star s * s := by
      calc
        p * (1 - star s * s) * v j = (1 - star s * s) * (p * v j) := by ring
        _ = 1 - star s * s := by rw [hpv]; ring
    simpa using (congrArg (fun x : ℂ => -x) hpdv).symm
  have hzden (z : ℂ) (hzr : ‖z‖ < r) : 1 - c * z ≠ 0 := by
    apply one_sub_ne_zero_of_norm_lt_one
    have hz1 : ‖z‖ < 1 := lt_trans hzr hrlt
    rw [norm_mul]
    nlinarith [norm_nonneg c, norm_nonneg z]
  have hvz (j : Fin N) (z : ℂ) (hzr : ‖z‖ < r) : 1 - v j * z ≠ 0 := by
    apply one_sub_ne_zero_of_norm_lt_one
    have hz1 : ‖z‖ < 1 := lt_trans hzr hrlt
    simpa [norm_mul, hv j] using hz1
  have hpz (j : Fin N) (z : ℂ) (hzr : ‖z‖ < r) : (v j)⁻¹ - z ≠ 0 := by
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    rw [hpUnit j] at he
    have hz1 : ‖z‖ < 1 := lt_trans hzr hrlt
    linarith
  have hzs (z : ℂ) (hzr : ‖z‖ < r) : z - s ≠ 0 := by
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    have hlt : ‖z‖ < ‖s‖ := lt_trans hzr hrltS
    linarith
  have hinvNorm (z : ℂ) (hzr : ‖z‖ < r) : ‖s⁻¹ * z‖ < 1 := by
    have hratio : ‖s⁻¹ * z‖ = ‖z‖ / ‖s‖ := by
      rw [norm_mul, norm_inv]
      simp [div_eq_mul_inv, mul_comm]
    rw [hratio]
    apply (div_lt_one hsNormPos).2
    exact lt_trans hzr hrltS
  have hsInvDen (z : ℂ) (hzr : ‖z‖ < r) : 1 - s⁻¹ * z ≠ 0 :=
    one_sub_ne_zero_of_norm_lt_one (hinvNorm z hzr)
  have hstarC : star C = (n : ℂ) * (1 + s * c) / (2 * s) := by
    dsimp [C, c]
    simp [map_div₀, map_mul, map_add, map_one, map_ofNat]
  have hremPlus (z : ℂ) (hzr : ‖z‖ < r) :
      C = -Splus * herglotz c z - (n : ℂ) * blaschke s z := by
    rw [hSumPlus]
    dsimp [C, D]
    unfold blaschke herglotz
    have hden : 1 - z * star s ≠ 0 := by
      simpa [c, mul_comm] using hzden z hzr
    have hden' : star s - star s * star s * z ≠ 0 := by
      have := mul_ne_zero (star_ne_zero.mpr hs0) hden
      convert this using 1
      ring
    have hdenComm : 1 - z * c ≠ 0 := by simpa [mul_comm] using hzden z hzr
    have hdenC : c - c * c * z ≠ 0 := by
      have := mul_ne_zero hc0 (hzden z hzr)
      convert this using 1
      ring
    field_simp [hc0, hden, hden', hdenComm, hzden z hzr, hdenC]
    ring
  have hremMinus (z : ℂ) (hzr : ‖z‖ < r) :
      star C = -Sminus * herglotz s⁻¹ z - (n : ℂ) * blaschkeInv s z := by
    rw [hSumMinus, hstarC]
    have hH : herglotz s⁻¹ z = (s + z) / (s - z) := by
      have h := herglotz_inv_form (p := s) (v := s⁻¹) (z := z)
        (by simp [hs0]) (by simpa [mul_comm] using hsInvDen z hzr)
        (by have h := hzs z hzr; simpa using neg_ne_zero.mpr h)
      exact h
    rw [hH]
    dsimp [D, c]
    unfold blaschkeInv
    have hden : 1 - star s * z ≠ 0 := by
      simpa [c, mul_comm] using hzden z hzr
    have hsz : s - z ≠ 0 := by
      have h := hzs z hzr
      simpa using neg_ne_zero.mpr h
    field_simp [hs0, hzs z hzr, hsz, hden]
    simp only [starRingEnd_apply]
    ring
  have hAtomPlus (j : Fin N) (z : ℂ) (hzr : ‖z‖ < r) :
      b j * U (v j) z + ell j * herglotz (v j) z =
        blaschke s z * U (v j) z + ell j * herglotz c z := by
    have hp := blaschke_atom_identity (s := s) (p := (v j)⁻¹) (v := v j) (z := z)
      rfl (hv0 j) (hzden z hzr) (hdenAtom j) (hvz j z hzr)
    dsimp [b, ell, c] at hp ⊢
    linear_combination -hp
  have hAtomMinus (j : Fin N) (z : ℂ) (hzr : ‖z‖ < r) :
      blaschkeInv s z * U (v j) z + ellm j * herglotz s⁻¹ z =
        bm j * U (v j) z + ellm j * herglotz (v j) z := by
    have hp := blaschkeInv_atom_identity (s := s) (p := (v j)⁻¹) (v := v j) (z := z)
      rfl (hv0 j) hs0 (hzs z hzr) (hPoleS j) (hvz j z hzr) (hzden z hzr)
    dsimp [bm, ellm]
    linear_combination hp
  have hsumPlusField (z : ℂ) (hzr : ‖z‖ < r) :
      ∑ j, ((m j : ℂ) * b j * U (v j) z + I * w j * herglotz (v j) z) =
        blaschke s z * (∑ j, (m j : ℂ) * U (v j) z) + Splus * herglotz c z := by
    calc
      ∑ j, ((m j : ℂ) * b j * U (v j) z + I * w j * herglotz (v j) z) =
          ∑ j, ((m j : ℂ) * (b j * U (v j) z + ell j * herglotz (v j) z)) := by
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [w]
        ring_nf
        simp [Complex.I_sq]
      _ = ∑ j, ((m j : ℂ) * (blaschke s z * U (v j) z + ell j * herglotz c z)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hAtomPlus j z hzr]
      _ = (∑ j, (m j : ℂ) * (blaschke s z * U (v j) z)) +
          ∑ j, (m j : ℂ) * (ell j * herglotz c z) := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
      _ = blaschke s z * (∑ j, (m j : ℂ) * U (v j) z) + Splus * herglotz c z := by
        congr 1
        · calc
            (∑ j, (m j : ℂ) * (blaschke s z * U (v j) z)) =
                ∑ j, blaschke s z * ((m j : ℂ) * U (v j) z) := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  ring
            _ = blaschke s z * ∑ j, (m j : ℂ) * U (v j) z := by rw [← Finset.mul_sum]
        · calc
            (∑ j, (m j : ℂ) * (ell j * herglotz c z)) =
                (∑ j, (m j : ℂ) * ell j) * herglotz c z := by
                  calc
                    _ = ∑ j, ((m j : ℂ) * ell j) * herglotz c z := by
                      apply Finset.sum_congr rfl
                      intro j hj
                      ring
                    _ = _ := by rw [← Finset.sum_mul]
            _ = Splus * herglotz c z := by rfl
  have hsumMinusField (z : ℂ) (hzr : ‖z‖ < r) :
      ∑ j, ((m j : ℂ) * star (b j) * U (v j) z + I * star (w j) * herglotz (v j) z) =
        blaschkeInv s z * (∑ j, (m j : ℂ) * U (v j) z) +
          Sminus * herglotz s⁻¹ z := by
    calc
      ∑ j, ((m j : ℂ) * star (b j) * U (v j) z + I * star (w j) * herglotz (v j) z) =
          ∑ j, ((m j : ℂ) * (bm j * U (v j) z + ellm j * herglotz (v j) z)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hBconj j, hEllm_conj j]
        have hstarw : star (w j) = I * (m j : ℂ) * star (ell j) := by
          dsimp [w]
          simp [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
        have hIprod : I * (I * (m j : ℂ) * star (ell j)) =
            -((m j : ℂ) * star (ell j)) := by
          calc
            I * (I * (m j : ℂ) * star (ell j)) =
                (I * I) * ((m j : ℂ) * star (ell j)) := by ring
            _ = (-1) * ((m j : ℂ) * star (ell j)) := by
              rw [← pow_two, Complex.I_sq]
            _ = _ := by ring
        rw [hstarw, hIprod]
        ring
      _ = ∑ j, ((m j : ℂ) * (blaschkeInv s z * U (v j) z + ellm j * herglotz s⁻¹ z)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [← hAtomMinus j z hzr]
      _ = (∑ j, (m j : ℂ) * (blaschkeInv s z * U (v j) z)) +
          ∑ j, (m j : ℂ) * (ellm j * herglotz s⁻¹ z) := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
      _ = blaschkeInv s z * (∑ j, (m j : ℂ) * U (v j) z) +
          Sminus * herglotz s⁻¹ z := by
        congr 1
        · calc
            (∑ j, (m j : ℂ) * (blaschkeInv s z * U (v j) z)) =
                ∑ j, blaschkeInv s z * ((m j : ℂ) * U (v j) z) := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  ring
            _ = blaschkeInv s z * ∑ j, (m j : ℂ) * U (v j) z := by rw [← Finset.mul_sum]
        · calc
            (∑ j, (m j : ℂ) * (ellm j * herglotz s⁻¹ z)) =
                (∑ j, (m j : ℂ) * ellm j) * herglotz s⁻¹ z := by
                  calc
                    _ = ∑ j, ((m j : ℂ) * ellm j) * herglotz s⁻¹ z := by
                      apply Finset.sum_congr rfl
                      intro j hj
                      ring
                    _ = _ := by rw [← Finset.sum_mul]
            _ = Sminus * herglotz s⁻¹ z := by rfl
  have hfieldPlus (z : ℂ) (hzr : ‖z‖ < r) :
      field v m d z + I * field v m e z = A n v m z * blaschke s z := by
    change field v m (reParts C b w) z + I * field v m (imParts C b w) z = _
    rw [field_re_im_parts, hsumPlusField z hzr, hremPlus z hzr]
    unfold A
    ring
  have hfieldMinus (z : ℂ) (hzr : ‖z‖ < r) :
      field v m d z - I * field v m e z = A n v m z * blaschkeInv s z := by
    change field v m (reParts C b w) z - I * field v m (imParts C b w) z = _
    rw [field_re_im_parts_minus, hsumMinusField z hzr, hremMinus z hzr]
    unfold A
    ring
  let q : Fin N → ℝ := fun j =>
    (1 - ‖s‖ ^ 2) / Complex.normSq ((v j)⁻¹ - s)
  have hDreal : D = ((1 - ‖s‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [D, c]
    change 1 - star s * s = _
    have hss : star s * s = (Complex.normSq s : ℂ) := by
      have h := Complex.mul_conj (star s)
      simpa using h
    rw [hss, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hqpos (j : Fin N) : 0 < q j := by
    dsimp [q]
    apply div_pos
    · nlinarith [norm_nonneg s, hs]
    · exact Complex.normSq_pos.mpr (hPoleS j)
  have hBnorm (j : Fin N) : ‖b j‖ = 1 := by
    let p : ℂ := (v j)⁻¹
    have hp0 : p ≠ 0 := inv_ne_zero (hv0 j)
    have hpv : p * v j = 1 := by dsimp [p]; simp [hv0 j]
    have hpStar : star p = v j := by
      dsimp [p]
      simp [Complex.inv_eq_conj (hv j)]
    have hnum : 1 - c * p = p * star (p - s) := by
      calc
        1 - c * p = p * v j - p * c := by rw [hpv]; ring
        _ = p * (v j - c) := by ring
        _ = p * star (p - s) := by simp [hpStar, c]
    have hdenNorm : ‖1 - c * p‖ = ‖p - s‖ := by
      calc
        ‖1 - c * p‖ = ‖p‖ * ‖star (p - s)‖ := by rw [hnum, norm_mul]
        _ = ‖p - s‖ := by rw [norm_star, hpUnit j]; norm_num
    have hnorm : ‖blaschke s p‖ = 1 := by
      unfold blaschke
      rw [norm_div, hdenNorm]
      exact div_self (ne_of_gt (norm_pos_iff.mpr (hPoleS j)))
    simpa [b, p] using hnorm
  have hEllQ (j : Fin N) : ell j = (q j : ℂ) * b j := by
    let p : ℂ := (v j)⁻¹
    have hp0 : p ≠ 0 := inv_ne_zero (hv0 j)
    have hpv : p * v j = 1 := by dsimp [p]; simp [hv0 j]
    have hpStar : star p = v j := by
      dsimp [p]
      simp [Complex.inv_eq_conj (hv j)]
    have hden : 1 - c * p = p * star (p - s) := by
      calc
        1 - c * p = p * v j - p * c := by rw [hpv]; ring
        _ = p * (v j - c) := by ring
        _ = p * star (p - s) := by simp [hpStar, c]
    have hsq : (p - s) * star (p - s) = (Complex.normSq (p - s) : ℂ) :=
      Complex.mul_conj (p - s)
    have hqnorm : (q j : ℂ) * (Complex.normSq (p - s) : ℂ) = D := by
      dsimp [q, p]
      rw [hDreal]
      push_cast
      have hnzR : Complex.normSq ((v j)⁻¹ - s) ≠ 0 :=
        (Complex.normSq_pos.mpr (hPoleS j)).ne'
      have hnzC : (Complex.normSq ((v j)⁻¹ - s) : ℂ) ≠ 0 := by
        exact_mod_cast hnzR
      field_simp [hnzR, hnzC]
    have hden0 : 1 - c * p ≠ 0 := by simpa [p] using hdenAtom j
    have hdenfac : p * star (p - s) ≠ 0 := by rw [← hden]; exact hden0
    have hDidentity : 1 - star s * s = D := rfl
    have hstarD : star (p - s) ≠ 0 := star_ne_zero.mpr (hPoleS j)
    change blaschkeSlope s p = (q j : ℂ) * blaschke s p
    unfold blaschkeSlope blaschke
    rw [hDidentity]
    rw [hden]
    field_simp [hp0, hdenfac, hstarD]
    calc
      D = (q j : ℂ) * (Complex.normSq (p - s) : ℂ) := hqnorm.symm
      _ = (q j : ℂ) * ((p - s) * star (p - s)) := by rw [← hsq]
      _ = (p - s) * star (p - s) * (q j : ℂ) := by ring
  have hW (j : Fin N) : w j = -I * ((m j * q j : ℝ) : ℂ) * b j := by
    dsimp [w]
    rw [hEllQ j]
    push_cast
    ring
  have hunit (j : Fin N) : d.b j ^ 2 + e.b j ^ 2 = 1 := by
    change (b j).re ^ 2 + (b j).im ^ 2 = 1
    have hsq : Complex.normSq (b j) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hBnorm j]
      norm_num
    rw [Complex.normSq_apply] at hsq
    nlinarith [hsq]
  have htangent (j : Fin N) : d.b j * d.u j + e.b j * e.u j = 0 := by
    change (b j).re * (w j).re + (b j).im * (w j).im = 0
    rw [hW j]
    simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hWnorm (j : Fin N) : ‖w j‖ = m j * q j := by
    have hpos : 0 < m j * q j := mul_pos (hm j) (hqpos j)
    calc
      ‖w j‖ = ‖-I‖ * ‖((m j * q j : ℝ) : ℂ)‖ * ‖b j‖ := by
        rw [hW j, norm_mul, norm_mul]
      _ = m j * q j := by
        rw [norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hpos, hBnorm j]
        norm_num
  have hcoords (j : Fin N) : (w j).re ^ 2 + (w j).im ^ 2 = ‖w j‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hpositiveAt (j : Fin N) : 0 < d.u j ^ 2 + e.u j ^ 2 := by
    change 0 < (w j).re ^ 2 + (w j).im ^ 2
    rw [hcoords j, hWnorm j]
    nlinarith [mul_pos (hm j) (hqpos j)]
  let j₀ : Fin N := ⟨0, by omega⟩
  have hpositive : 0 < ∑ j, (d.u j ^ 2 + e.u j ^ 2) := by
    have hle : d.u j₀ ^ 2 + e.u j₀ ^ 2 ≤ ∑ j, (d.u j ^ 2 + e.u j ^ 2) :=
      Finset.single_le_sum (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.mem_univ j₀)
    linarith [hpositiveAt j₀]
  have hBprod (z : ℂ) (hzr : ‖z‖ < r) :
      blaschke s z * blaschkeInv s z = 1 := by
    have hden : 1 - z * star s ≠ 0 := by
      simpa [c, mul_comm] using hzden z hzr
    unfold blaschke blaschkeInv
    field_simp [hzs z hzr, hden]
  have hsquare (z : ℂ) (hzr : ‖z‖ < r) :
      field v m d z ^ 2 + field v m e z ^ 2 = A n v m z ^ 2 := by
    calc
      field v m d z ^ 2 + field v m e z ^ 2 =
          (field v m d z + I * field v m e z) *
            (field v m d z - I * field v m e z) := by
        rw [← sq_sub_sq, mul_pow, Complex.I_sq]
        ring
      _ = (A n v m z * blaschke s z) *
          (A n v m z * blaschkeInv s z) := by
        rw [hfieldPlus z hzr, hfieldMinus z hzr]
      _ = A n v m z ^ 2 := by
        calc
          _ = A n v m z ^ 2 * (blaschke s z * blaschkeInv s z) := by ring
          _ = _ := by rw [hBprod z hzr]; ring
  refine ⟨d, e, ?_⟩
  refine { unit := hunit, tangent := htangent, positive := hpositive, square := ?_ }
  apply Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) hrpos)
  intro z hz
  have hzr : ‖z‖ < r := by
    have hdist : dist z 0 < r := Metric.mem_ball.mp hz
    simpa [dist_zero_right] using hdist
  exact hsquare z hzr
end Krzyz.Trace
end

-- === MOD 137: Krzyz.Second ===
noncomputable section
namespace Krzyz.Trace
open Filter
open scoped Topology
public def realTrace (F : ℂ → ℂ) : ℝ → ℝ := fun t => (F (t : ℂ)).re
lemma trace_deriv_eventually (F : ℂ → ℂ) (hF : AnalyticAt ℂ F 0) :
    deriv (realTrace F) =ᶠ[𝓝 (0 : ℝ)] realTrace (deriv F) := by
  have hcast : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 (0 : ℂ)) :=
    by
      have hc : Continuous (fun t : ℝ => (t : ℂ)) := by fun_prop
      exact hc.continuousAt.tendsto
  have hdiff := hcast.eventually hF.hasFPowerSeriesAt.eventually_differentiableAt
  filter_upwards [hdiff] with t ht
  have hd := ht.hasDerivAt.real_of_complex
  change deriv (fun x : ℝ => (F (x : ℂ)).re) t = (deriv F (t : ℂ)).re
  exact hd.deriv
lemma iteratedDeriv_two_realTrace (F : ℂ → ℂ) (hF : AnalyticAt ℂ F 0) :
    iteratedDeriv 2 (realTrace F) 0 = (iteratedDeriv 2 F 0).re := by
  have hiter : iteratedDeriv 2 F 0 = deriv (deriv F) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  have hlhs : iteratedDeriv 2 (realTrace F) 0 =
      deriv (deriv (realTrace F)) 0 := by
    simp [iteratedDeriv_succ]
  calc
    iteratedDeriv 2 (realTrace F) 0 = deriv (deriv (realTrace F)) 0 := hlhs
    _ = deriv (realTrace (deriv F)) 0 :=
      (trace_deriv_eventually F hF).deriv_eq
    _ = (deriv (deriv F) 0).re := by
      have h := (trace_deriv_eventually (deriv F) hF.deriv).self_of_nhds
      simpa [realTrace] using h
    _ = (iteratedDeriv 2 F 0).re := (congrArg Complex.re hiter).symm
lemma iteratedDeriv_two_affine_sq (a b : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => (a + b * t) ^ 2) 0 = 2 * b ^ 2 := by
  let q : ℝ → ℝ := fun y => y ^ 2
  let p : ℝ → ℝ := fun t => a + b * t
  have hp1 : deriv p = fun _ => b := by
    funext t
    simp [p]
  have hp2 : iteratedDeriv 2 p 0 = 0 := by
    simp [iteratedDeriv_succ, hp1]
  have hq2 : iteratedDeriv 2 q (p 0) = 2 := by
    simp [q, iteratedDeriv_pow]
  have hq1 : deriv q (p 0) = 2 * p 0 := by
    simp [q]
  have hcomp := iteratedDeriv_scomp_two
    (hg := (by fun_prop : ContDiffAt ℝ 2 q (p 0)))
    (hf := (by fun_prop : ContDiffAt ℝ 2 p 0))
  simpa [q, p, Function.comp_def, hp1, hp2, hq1, hq2,
    mul_comm, mul_left_comm, mul_assoc] using hcomp
lemma iteratedDeriv_two_penalty {N : ℕ} (n : ℕ) (δ : ℝ)
    (m u : Fin N → ℝ) :
    iteratedDeriv 2 (fun t : ℝ => δ * ∑ j : Fin N,
      (m j + t * u j - 1 / (n : ℝ)) ^ 2) 0 =
      2 * δ * ∑ j : Fin N, (u j) ^ 2 := by
  let c : ℝ := 1 / (n : ℝ)
  have hsum : iteratedDeriv 2 (fun t : ℝ => ∑ j : Fin N,
      (m j + t * u j - c) ^ 2) 0 =
      ∑ j : Fin N, 2 * (u j) ^ 2 := by
    rw [iteratedDeriv_fun_sum]
    · apply Finset.sum_congr rfl
      intro j hj
      have hrewrite : (fun t : ℝ => (m j + t * u j - c) ^ 2) =
          (fun t : ℝ => ((m j - c) + u j * t) ^ 2) := by
        funext t
        congr 1
        ring
      rw [hrewrite]
      simpa using iteratedDeriv_two_affine_sq (m j - c) (u j)
    · intro j hj
      fun_prop
  have hsumC2 : ContDiffAt ℝ 2
      (fun t : ℝ => ∑ j : Fin N, (m j + t * u j - c) ^ 2) 0 := by
    fun_prop
  rw [show (fun t : ℝ => δ * ∑ j : Fin N,
      (m j + t * u j - 1 / (n : ℝ)) ^ 2) =
        (fun t : ℝ => δ * ∑ j : Fin N, (m j + t * u j - c) ^ 2) by
          funext t; simp [c]]
  rw [iteratedDeriv_const_mul δ hsumC2, hsum, ← Finset.mul_sum]
  ring
public def objective {N : ℕ} (F : ℂ → ℂ) (n : ℕ) (δ : ℝ)
    (m u : Fin N → ℝ) : ℝ → ℝ :=
  fun t => -(realTrace F t) + δ * ∑ j : Fin N,
    (m j + t * u j - 1 / (n : ℝ)) ^ 2
lemma objective_contDiffAt {N : ℕ} (F : ℂ → ℂ) (n : ℕ) (δ : ℝ)
    (m u : Fin N → ℝ) (hF : AnalyticAt ℂ F 0) :
    ContDiffAt ℝ 2 (objective F n δ m u) 0 := by
  have htrace : ContDiffAt ℝ 2 (realTrace F) 0 :=
    hF.contDiffAt.real_of_complex
  change ContDiffAt ℝ 2 (fun t : ℝ => -(realTrace F t) +
    δ * ∑ j : Fin N, (m j + t * u j - 1 / (n : ℝ)) ^ 2) 0
  have hpen : ContDiffAt ℝ 2 (fun t : ℝ => δ * ∑ j : Fin N,
      (m j + t * u j - 1 / (n : ℝ)) ^ 2) 0 := by fun_prop
  exact htrace.neg.add hpen
lemma objective_iteratedDeriv_two {N : ℕ} (F : ℂ → ℂ) (n : ℕ) (δ : ℝ)
    (m u : Fin N → ℝ) (hF : AnalyticAt ℂ F 0) :
    iteratedDeriv 2 (objective F n δ m u) 0 =
      -(iteratedDeriv 2 F 0).re + 2 * δ * ∑ j : Fin N, (u j) ^ 2 := by
  have htrace : ContDiffAt ℝ 2 (realTrace F) 0 :=
    hF.contDiffAt.real_of_complex
  have hpen : ContDiffAt ℝ 2 (fun t : ℝ => δ * ∑ j : Fin N,
      (m j + t * u j - 1 / (n : ℝ)) ^ 2) 0 := by fun_prop
  have h := iteratedDeriv_add htrace.neg hpen
  calc
    iteratedDeriv 2 (objective F n δ m u) 0 =
        iteratedDeriv 2 ((fun t : ℝ => -(realTrace F t)) +
          (fun t : ℝ => δ * ∑ j : Fin N,
            (m j + t * u j - 1 / (n : ℝ)) ^ 2)) 0 := by
          rfl
    _ = iteratedDeriv 2 (fun t : ℝ => -(realTrace F t)) 0 +
          iteratedDeriv 2 (fun t : ℝ => δ * ∑ j : Fin N,
            (m j + t * u j - 1 / (n : ℝ)) ^ 2) 0 := h
    _ = -(iteratedDeriv 2 F 0).re + 2 * δ * ∑ j : Fin N, (u j) ^ 2 := by
          rw [iteratedDeriv_fun_neg, iteratedDeriv_two_realTrace F hF,
            iteratedDeriv_two_penalty]
lemma localMax_iteratedDeriv_two_nonpos {f : ℝ → ℝ}
    (hcont : ContDiffAt ℝ 2 f 0) (hmax : IsLocalMax f 0) :
    iteratedDeriv 2 f 0 ≤ 0 := by
  by_contra hnot
  have hpos : 0 < deriv (deriv f) 0 := by
    have hnot' : ¬ deriv (deriv f) 0 ≤ 0 := by
      simpa [iteratedDeriv_succ] using hnot
    exact lt_of_not_ge hnot'
  have hmin : IsLocalMin f 0 :=
    isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hcont.continuousAt
  have heq : f =ᶠ[𝓝 (0 : ℝ)] fun _ : ℝ => f 0 := by
    filter_upwards [hmax, hmin] with t htmax htmin
    exact le_antisymm htmax htmin
  have hzero : iteratedDeriv 2 f 0 = 0 := by
    simpa [iteratedDeriv_const] using heq.iteratedDeriv_eq 2
  have hiter : iteratedDeriv 2 f 0 = deriv (deriv f) 0 := by
    simp [iteratedDeriv_succ]
  rw [hiter] at hzero
  linarith
theorem no_simultaneous_local_maxima {N : ℕ} {F G : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (hFG : iteratedDeriv 2 F 0 + iteratedDeriv 2 G 0 = 0)
    (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (m u v : Fin N → ℝ)
    (hmass : 0 < ∑ j : Fin N, ((u j) ^ 2 + (v j) ^ 2))
    (hmaxF : IsLocalMax (objective F n δ m u) 0)
    (hmaxG : IsLocalMax (objective G n δ m v) 0) : False := by
  have hcontF := objective_contDiffAt F n δ m u hF
  have hcontG := objective_contDiffAt G n δ m v hG
  have hsecondF := localMax_iteratedDeriv_two_nonpos hcontF hmaxF
  have hsecondG := localMax_iteratedDeriv_two_nonpos hcontG hmaxG
  have hFGre : (iteratedDeriv 2 F 0).re + (iteratedDeriv 2 G 0).re = 0 := by
    have h := congrArg Complex.re hFG
    simpa using h
  have hcancel : -(iteratedDeriv 2 F 0).re - (iteratedDeriv 2 G 0).re = 0 := by
    linarith
  have hmass' : 0 < (∑ j : Fin N, (u j) ^ 2) +
      ∑ j : Fin N, (v j) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact hmass
  have hsum : iteratedDeriv 2 (objective F n δ m u) 0 +
      iteratedDeriv 2 (objective G n δ m v) 0 =
      2 * δ * ((∑ j : Fin N, (u j) ^ 2) +
        ∑ j : Fin N, (v j) ^ 2) := by
    rw [objective_iteratedDeriv_two F n δ m u hF,
      objective_iteratedDeriv_two G n δ m v hG]
    linarith
  have hpositive : 0 < iteratedDeriv 2 (objective F n δ m u) 0 +
      iteratedDeriv 2 (objective G n δ m v) 0 := by
    rw [hsum]
    positivity
  have hnonpos : iteratedDeriv 2 (objective F n δ m u) 0 +
      iteratedDeriv 2 (objective G n δ m v) 0 ≤ 0 :=
    add_nonpos hsecondF hsecondG
  exact (not_lt_of_ge hnonpos) hpositive
end Krzyz.Trace
end

-- === MOD 138: Krzyz.Mixed ===
noncomputable section
open Set Function
open Filter
open scoped ContDiff Topology
namespace Krzyz.Trace
public abbrev E := ℂ × ℂ
public def dir₁ : E := (1, 0)
public def dir₂ : E := (0, 1)
public def coordDeriv (v : E) (n : ℕ) (g : E → ℂ) : E → ℂ :=
  fun p => iteratedFDeriv ℂ n g p (fun _ : Fin n => v)
public def line₂ (t z : ℂ) : E := (t, z)
public def line₁ (z t : ℂ) : E := (z, t)
private def evalDir (v : E) (n : ℕ) :
    (E [×n]→L[ℂ] ℂ) →L[ℂ] ℂ :=
  ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) ℂ (fun _ => v)
public def consDir (v w : E) (n : ℕ) : Fin (n + 1) → E :=
  Fin.cons w (fun _ => v)
lemma consDir_same (v : E) (n : ℕ) :
    consDir v v n = (fun _ : Fin (n + 1) => v) := by
  funext i
  cases i using Fin.cases <;> rfl
lemma partial_analyticAt {v : E} {n : ℕ} {g : E → ℂ} {p : E}
    (hg : AnalyticAt ℂ g p) : AnalyticAt ℂ (coordDeriv v n g) p := by
  obtain ⟨s, hs, hgs⟩ := hg.exists_mem_nhds_analyticOnNhd
  have hp : p ∈ s := mem_of_mem_nhds hs
  have hder : AnalyticOnNhd ℂ (iteratedFDeriv ℂ n g) s := hgs.iteratedFDeriv n
  have heval : AnalyticOnNhd ℂ (fun q => evalDir v n (iteratedFDeriv ℂ n g q)) s :=
    (evalDir v n).comp_analyticOnNhd hder
  change AnalyticAt ℂ (fun q => iteratedFDeriv ℂ n g q (fun _ => v)) p
  simpa [evalDir] using heval p hp
lemma fderiv_coordDeriv_apply {v w : E} {n : ℕ} {g : E → ℂ} {p : E}
    (hg : AnalyticAt ℂ g p) :
    fderiv ℂ (coordDeriv v n g) p w =
      iteratedFDeriv ℂ (n + 1) g p (consDir v w n) := by
  have hIter : AnalyticAt ℂ (iteratedFDeriv ℂ n g) p := by
    obtain ⟨s, hs, hgs⟩ := hg.exists_mem_nhds_analyticOnNhd
    have hp : p ∈ s := mem_of_mem_nhds hs
    exact hgs.iteratedFDeriv n p hp
  have hcomp := fderiv_comp p (evalDir v n).differentiableAt hIter.differentiableAt
  have hfd := fderiv_iteratedFDeriv (𝕜 := ℂ) (f := g) (n := n)
  change fderiv ℂ ((evalDir v n) ∘ iteratedFDeriv ℂ n g) p w = _
  rw [hcomp, hfd]
  simp [evalDir, consDir]
lemma coordDeriv_one_eq_fderiv {v : E} {g : E → ℂ} {p : E} :
    coordDeriv v 1 g p = fderiv ℂ g p v := by
  change iteratedFDeriv ℂ 1 g p (fun _ : Fin 1 => v) = _
  rw [iteratedFDeriv_one_apply]
lemma fderiv_coordDeriv_same {v : E} {n : ℕ} {g : E → ℂ} {p : E}
    (hg : AnalyticAt ℂ g p) :
    fderiv ℂ (coordDeriv v n g) p v = coordDeriv v (n + 1) g p := by
  rw [fderiv_coordDeriv_apply (v := v) (w := v) (n := n) hg]
  rw [consDir_same]
  rfl
lemma coordDeriv_succ_eq_on {s : Set E} (_hs : IsOpen s) {v : E} {n : ℕ}
    {g : E → ℂ} (hg : AnalyticOnNhd ℂ g s) :
    Set.EqOn (coordDeriv v (n + 1) g) (coordDeriv v 1 (coordDeriv v n g)) s := by
  intro p hp
  rw [coordDeriv_one_eq_fderiv]
  exact (fderiv_coordDeriv_same (v := v) (n := n) (hg p hp)).symm
lemma coordDeriv_one_commute {g : E → ℂ} {p : E}
    (hg : AnalyticAt ℂ g p) :
    coordDeriv dir₁ 1 (coordDeriv dir₂ 1 g) p =
      coordDeriv dir₂ 1 (coordDeriv dir₁ 1 g) p := by
  have hs : IsSymmSndFDerivAt ℂ g p :=
    hg.contDiffAt.isSymmSndFDerivAt_of_omega
  have hswap := hs.iteratedFDeriv_cons (v := dir₁) (w := dir₂)
  have hleft : consDir dir₂ dir₁ 1 = ![dir₁, dir₂] := by
    funext i
    fin_cases i <;> rfl
  have hright : consDir dir₁ dir₂ 1 = ![dir₂, dir₁] := by
    funext i
    fin_cases i <;> rfl
  rw [coordDeriv_one_eq_fderiv,
    fderiv_coordDeriv_apply (v := dir₂) (w := dir₁) (n := 1) hg,
    hleft]
  rw [coordDeriv_one_eq_fderiv,
    fderiv_coordDeriv_apply (v := dir₁) (w := dir₂) (n := 1) hg,
    hright]
  exact hswap
lemma coordDeriv_one_commute_n {s : Set E} (hs : IsOpen s) {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g s) (n : ℕ) :
    Set.EqOn (coordDeriv dir₁ 1 (coordDeriv dir₂ n g))
      (coordDeriv dir₂ n (coordDeriv dir₁ 1 g)) s := by
  induction n with
  | zero =>
      intro p hp
      have h0 : coordDeriv dir₂ 0 g = g := by
        funext q
        simp [coordDeriv]
      rw [h0]
      simp [coordDeriv]
  | succ n ih =>
      intro p hp
      have hGn : AnalyticAt ℂ (coordDeriv dir₂ n g) p :=
        partial_analyticAt (v := dir₂) (n := n) (hg p hp)
      have hEqStep : Set.EqOn (coordDeriv dir₂ (n + 1) g)
          (coordDeriv dir₂ 1 (coordDeriv dir₂ n g)) s := by
        intro q hq
        rw [coordDeriv_one_eq_fderiv]
        exact (fderiv_coordDeriv_same (v := dir₂) (n := n) (hg q hq)).symm
      have hEqStepAt : coordDeriv dir₂ (n + 1) g =ᶠ[𝓝 p]
          coordDeriv dir₂ 1 (coordDeriv dir₂ n g) := by
        filter_upwards [IsOpen.mem_nhds hs hp] with q hq
        exact hEqStep hq
      have hEqIHAt : coordDeriv dir₁ 1 (coordDeriv dir₂ n g) =ᶠ[𝓝 p]
          coordDeriv dir₂ n (coordDeriv dir₁ 1 g) := by
        filter_upwards [IsOpen.mem_nhds hs hp] with q hq
        exact ih hq
      have hD1 : AnalyticAt ℂ (coordDeriv dir₁ 1 g) p :=
        partial_analyticAt (v := dir₁) (n := 1) (hg p hp)
      rw [coordDeriv_one_eq_fderiv]
      rw [hEqStepAt.fderiv_eq]
      rw [← coordDeriv_one_eq_fderiv]
      rw [coordDeriv_one_commute hGn]
      rw [coordDeriv_one_eq_fderiv]
      rw [hEqIHAt.fderiv_eq]
      rw [fderiv_coordDeriv_same (v := dir₂) (n := n) hD1]
lemma coordDeriv_congr_eventuallyEq {g h : E → ℂ} {p : E}
    (heq : g =ᶠ[𝓝 p] h) (v : E) (n : ℕ) :
    coordDeriv v n g p = coordDeriv v n h p := by
  have hIter := heq.iteratedFDeriv ℂ n
  have hp := hIter.eq_of_nhds
  exact congrArg (fun T => T (fun _ : Fin n => v)) hp
lemma coordDeriv_two_commute_n {s : Set E} (hs : IsOpen s) {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g s) (n : ℕ) :
    Set.EqOn (coordDeriv dir₁ 2 (coordDeriv dir₂ n g))
      (coordDeriv dir₂ n (coordDeriv dir₁ 2 g)) s := by
  have hg₂ : AnalyticOnNhd ℂ (coordDeriv dir₂ n g) s := fun p hp =>
    partial_analyticAt (v := dir₂) (n := n) (hg p hp)
  have hg₁ : AnalyticOnNhd ℂ (coordDeriv dir₁ 1 g) s := fun p hp =>
    partial_analyticAt (v := dir₁) (n := 1) (hg p hp)
  have hcomm := coordDeriv_one_commute_n hs hg n
  have hcomm₁ := coordDeriv_one_commute_n hs hg₁ n
  intro p hp
  have hcommAt : coordDeriv dir₁ 1 (coordDeriv dir₂ n g) =ᶠ[𝓝 p]
      coordDeriv dir₂ n (coordDeriv dir₁ 1 g) := by
    filter_upwards [IsOpen.mem_nhds hs hp] with q hq
    exact hcomm hq
  have hsuccL := coordDeriv_succ_eq_on hs hg₂ (n := 1) (v := dir₁)
  have hsuccLat : coordDeriv dir₁ 2 (coordDeriv dir₂ n g) p =
      coordDeriv dir₁ 1 (coordDeriv dir₁ 1 (coordDeriv dir₂ n g)) p := by
    exact hsuccL hp
  have hder : coordDeriv dir₁ 1 (coordDeriv dir₁ 1 (coordDeriv dir₂ n g)) p =
      coordDeriv dir₁ 1 (coordDeriv dir₂ n (coordDeriv dir₁ 1 g)) p := by
    rw [coordDeriv_one_eq_fderiv]
    rw [coordDeriv_one_eq_fderiv]
    have hd := congrArg (fun T : E →L[ℂ] ℂ => T dir₁) hcommAt.fderiv_eq
    exact hd
  have hsuccR := coordDeriv_succ_eq_on hs hg (n := 1) (v := dir₁)
  have hsuccRat : coordDeriv dir₁ 2 g p = coordDeriv dir₁ 1 (coordDeriv dir₁ 1 g) p :=
    hsuccR hp
  have heqInner : coordDeriv dir₁ 2 g =ᶠ[𝓝 p]
      (coordDeriv dir₁ 1 (coordDeriv dir₁ 1 g)) := by
    filter_upwards [IsOpen.mem_nhds hs hp] with q hq
    exact hsuccR hq
  have hinner := coordDeriv_congr_eventuallyEq heqInner dir₂ n
  calc
    coordDeriv dir₁ 2 (coordDeriv dir₂ n g) p =
        coordDeriv dir₁ 1 (coordDeriv dir₁ 1 (coordDeriv dir₂ n g)) p := hsuccLat
    _ = coordDeriv dir₁ 1 (coordDeriv dir₂ n (coordDeriv dir₁ 1 g)) p := hder
    _ = coordDeriv dir₂ n (coordDeriv dir₁ 1 (coordDeriv dir₁ 1 g)) p := hcomm₁ hp
    _ = coordDeriv dir₂ n (coordDeriv dir₁ 2 g) p := hinner.symm
lemma hasFDerivAt_line₂ (t z : ℂ) :
    HasFDerivAt (line₂ t) (ContinuousLinearMap.inr ℂ ℂ ℂ) z := by
  have hlin : ContinuousLinearMap.prod (0 : ℂ →L[ℂ] ℂ)
      (ContinuousLinearMap.id ℂ ℂ) = ContinuousLinearMap.inr ℂ ℂ ℂ := by
    ext <;> simp
  rw [← hlin]
  exact (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
lemma hasFDerivAt_line₁ (t z : ℂ) :
    HasFDerivAt (fun w => line₁ w t) (ContinuousLinearMap.inl ℂ ℂ ℂ) z := by
  have hlin : (ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ) =
      ContinuousLinearMap.inl ℂ ℂ ℂ := by
    ext <;> simp
  rw [← hlin]
  exact (hasFDerivAt_id z).prodMk (hasFDerivAt_const t z)
lemma deriv_coordDeriv_line₂ {n : ℕ} {g : E → ℂ} {t z : ℂ}
    (hg : AnalyticAt ℂ g (line₂ t z)) :
    deriv (fun y => coordDeriv dir₂ n g (line₂ t y)) z =
      coordDeriv dir₂ (n + 1) g (line₂ t z) := by
  have hpart := (partial_analyticAt (v := dir₂) (n := n) hg).differentiableAt.hasFDerivAt
  have hcomp := hpart.comp z (hasFDerivAt_line₂ t z)
  change deriv (coordDeriv dir₂ n g ∘ line₂ t) z = _
  rw [hcomp.hasDerivAt.deriv]
  change fderiv ℂ (coordDeriv dir₂ n g) (line₂ t z) dir₂ = _
  rw [fderiv_coordDeriv_apply (v := dir₂) (w := dir₂) hg]
  rw [consDir_same]
  rfl
lemma deriv_coordDeriv_line₁ {n : ℕ} {g : E → ℂ} {t z : ℂ}
    (hg : AnalyticAt ℂ g (line₁ z t)) :
    deriv (fun y => coordDeriv dir₁ n g (line₁ y t)) z =
      coordDeriv dir₁ (n + 1) g (line₁ z t) := by
  have hpart := (partial_analyticAt (v := dir₁) (n := n) hg).differentiableAt.hasFDerivAt
  have hcomp := hpart.comp z (hasFDerivAt_line₁ t z)
  change deriv (coordDeriv dir₁ n g ∘ fun y => line₁ y t) z = _
  rw [hcomp.hasDerivAt.deriv]
  change fderiv ℂ (coordDeriv dir₁ n g) (line₁ z t) dir₁ = _
  rw [fderiv_coordDeriv_apply (v := dir₁) (w := dir₁) hg]
  rw [consDir_same]
  rfl
lemma iteratedDeriv_line₂_eq {s : Set E} (hs : IsOpen s) {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g s) (t z : ℂ) (hz : line₂ t z ∈ s) (n : ℕ) :
    iteratedDeriv n (fun y => g (line₂ t y)) z =
      coordDeriv dir₂ n g (line₂ t z) := by
  let V : Set ℂ := (line₂ t) ⁻¹' s
  have hcont : Continuous (line₂ t) := by
    change Continuous (fun y : ℂ => (t, y))
    exact continuous_const.prodMk continuous_id
  have hV : IsOpen V := hcont.isOpen_preimage s hs
  have ih : ∀ n, ∀ y ∈ V,
      iteratedDeriv n (fun y => g (line₂ t y)) y = coordDeriv dir₂ n g (line₂ t y) := by
    intro m
    induction m with
    | zero =>
        intro y hy
        simp [coordDeriv]
    | succ m ihm =>
        intro y hy
        have hEq : Set.EqOn (iteratedDeriv m (fun y => g (line₂ t y)))
            (fun y => coordDeriv dir₂ m g (line₂ t y)) V :=
          fun x hx => ihm x hx
        have hEq' := hEq.iteratedDeriv_of_isOpen hV 1
        rw [iteratedDeriv_succ, ← iteratedDeriv_one, hEq' hy,
          iteratedDeriv_one]
        exact deriv_coordDeriv_line₂ (hg (line₂ t y) hy)
  exact ih n z hz
lemma iteratedDeriv_line₁_eq {s : Set E} (hs : IsOpen s) {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g s) (z t : ℂ) (hz : line₁ z t ∈ s) (n : ℕ) :
    iteratedDeriv n (fun y => g (line₁ y t)) z =
      coordDeriv dir₁ n g (line₁ z t) := by
  let V : Set ℂ := (fun y => line₁ y t) ⁻¹' s
  have hcont : Continuous (fun y : ℂ => line₁ y t) := by
    change Continuous (fun y : ℂ => (y, t))
    exact continuous_id.prodMk continuous_const
  have hV : IsOpen V := hcont.isOpen_preimage s hs
  have ih : ∀ n, ∀ y ∈ V,
      iteratedDeriv n (fun y => g (line₁ y t)) y = coordDeriv dir₁ n g (line₁ y t) := by
    intro m
    induction m with
    | zero =>
        intro y hy
        simp [coordDeriv]
    | succ m ihm =>
        intro y hy
        have hEq : Set.EqOn (iteratedDeriv m (fun y => g (line₁ y t)))
            (fun y => coordDeriv dir₁ m g (line₁ y t)) V :=
          fun x hx => ihm x hx
        have hEq' := hEq.iteratedDeriv_of_isOpen hV 1
        rw [iteratedDeriv_succ, ← iteratedDeriv_one, hEq' hy,
          iteratedDeriv_one]
        exact deriv_coordDeriv_line₁ (hg (line₁ y t) hy)
  exact ih n z hz
theorem coeff_analyticAt_uncurry {n : ℕ} {F : ℂ → ℂ → ℂ}
    (h : AnalyticAt ℂ (Function.uncurry F) ((0, 0) : E)) :
    AnalyticAt ℂ (fun t => coeff n (F t)) 0 := by
  let U : E → ℂ := Function.uncurry F
  obtain ⟨r, hr, hU⟩ := h.exists_ball_analyticOnNhd
  let s : Set E := Metric.ball (0 : E) r
  have hs : IsOpen s := Metric.isOpen_ball
  have hzero : (0 : E) ∈ s := Metric.mem_ball_self hr
  have hcoord : AnalyticAt ℂ (coordDeriv dir₂ n U) 0 :=
    partial_analyticAt (v := dir₂) (n := n) (g := U) (hU 0 hzero)
  have hline : AnalyticAt ℂ (fun t : ℂ => (t, (0 : ℂ))) 0 :=
    analyticAt_id.prod analyticAt_const
  have hcomp : AnalyticAt ℂ
      (fun t => coordDeriv dir₂ n U (t, (0 : ℂ))) 0 := by
    convert (AnalyticAt.comp (g := coordDeriv dir₂ n U)
      (f := fun t : ℂ => (t, (0 : ℂ))) (x := 0) hcoord hline) using 1
    rfl
  have hfac : (n.factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmodel : AnalyticAt ℂ
      (fun t => coordDeriv dir₂ n U (t, (0 : ℂ)) /
        (n.factorial : ℂ)) 0 := by
    exact hcomp.div analyticAt_const hfac
  have hEq : (fun t => coeff n (F t)) =ᶠ[𝓝 (0 : ℂ)]
      (fun t => coordDeriv dir₂ n U (t, (0 : ℂ)) /
        (n.factorial : ℂ)) := by
    have hT : {t : ℂ | (t, (0 : ℂ)) ∈ s} ∈ 𝓝 (0 : ℂ) := by
      have hcont : Continuous (fun t : ℂ => (t, (0 : ℂ))) := by
        exact continuous_id.prodMk continuous_const
      exact hcont.continuousAt.preimage_mem_nhds (hs.mem_nhds hzero)
    filter_upwards [hT] with t ht
    have hslice := iteratedDeriv_line₂_eq hs hU t 0 (by simpa [line₂] using ht) n
    change iteratedDeriv n (fun z => F t z) 0 / (n.factorial : ℂ) = _
    simpa [coeff, U, Function.uncurry, line₂] using
      congrArg (fun c : ℂ => c / (n.factorial : ℂ)) hslice
  exact (analyticAt_congr hEq).2 hmodel
lemma coeff_eventually_eq_partial {n : ℕ} {F : ℂ → ℂ → ℂ}
    (h : AnalyticAt ℂ (Function.uncurry F) ((0, 0) : E)) :
    (fun t => coeff n (F t)) =ᶠ[𝓝 (0 : ℂ)]
      (fun t => coordDeriv dir₂ n (Function.uncurry F) (t, (0 : ℂ)) /
        (n.factorial : ℂ)) := by
  obtain ⟨r, hr, hU⟩ := h.exists_ball_analyticOnNhd
  let s : Set E := Metric.ball (0 : E) r
  have hs : IsOpen s := Metric.isOpen_ball
  have hzero : (0 : E) ∈ s := Metric.mem_ball_self hr
  have hT : {t : ℂ | (t, (0 : ℂ)) ∈ s} ∈ 𝓝 (0 : ℂ) := by
    have hcont : Continuous (fun t : ℂ => (t, (0 : ℂ))) :=
      continuous_id.prodMk continuous_const
    exact hcont.continuousAt.preimage_mem_nhds (hs.mem_nhds hzero)
  filter_upwards [hT] with t ht
  have hslice := iteratedDeriv_line₂_eq hs hU t 0 (by simpa [line₂] using ht) n
  change iteratedDeriv n (fun z => F t z) 0 / (n.factorial : ℂ) = _
  simpa [coeff, Function.uncurry, line₂] using
    congrArg (fun c : ℂ => c / (n.factorial : ℂ)) hslice
theorem iteratedDeriv_two_coeff_eq_coeff_iteratedDeriv_two
    {n : ℕ} {F : ℂ → ℂ → ℂ}
    (h : AnalyticAt ℂ (Function.uncurry F) ((0, 0) : E)) :
    iteratedDeriv 2 (fun t => coeff n (F t)) 0 =
      coeff n (fun z => iteratedDeriv 2 (fun t => F t z) 0) := by
  obtain ⟨r, hr, hU⟩ := h.exists_ball_analyticOnNhd
  let s : Set E := Metric.ball (0 : E) r
  have hs : IsOpen s := Metric.isOpen_ball
  have hzero : (0 : E) ∈ s := Metric.mem_ball_self hr
  have hleftEvent := coeff_eventually_eq_partial (n := n) h
  have hleft := hleftEvent.iteratedDeriv_eq 2
  have hG₂ : AnalyticOnNhd ℂ (coordDeriv dir₂ n (Function.uncurry F)) s := by
    intro p hp
    exact partial_analyticAt (v := dir₂) (n := n) (hU p hp)
  have hleftSlice := iteratedDeriv_line₁_eq hs hG₂ 0 0 hzero 2
  have hleftCalc : iteratedDeriv 2 (fun t => coeff n (F t)) 0 =
      coordDeriv dir₁ 2 (coordDeriv dir₂ n (Function.uncurry F)) (0, 0) /
        (n.factorial : ℂ) := by
    rw [hleft, iteratedDeriv_div_const]
    have hs := congrArg (fun c : ℂ => c / (n.factorial : ℂ)) hleftSlice
    simpa [line₁] using hs
  have hrightEvent :
      (fun z => iteratedDeriv 2 (fun t => F t z) 0) =ᶠ[𝓝 (0 : ℂ)]
        (fun z => coordDeriv dir₁ 2 (Function.uncurry F) ((0 : ℂ), z)) := by
    have hT : {z : ℂ | ((0 : ℂ), z) ∈ s} ∈ 𝓝 (0 : ℂ) := by
      have hcont : Continuous (fun z : ℂ => ((0 : ℂ), z)) :=
        continuous_const.prodMk continuous_id
      exact hcont.continuousAt.preimage_mem_nhds (hs.mem_nhds hzero)
    filter_upwards [hT] with z hz
    have hslice := iteratedDeriv_line₁_eq hs hU 0 z (by simpa [line₁] using hz) 2
    simpa [Function.uncurry, line₁] using hslice
  have hright := hrightEvent.iteratedDeriv_eq n
  have hG₁ : AnalyticOnNhd ℂ (coordDeriv dir₁ 2 (Function.uncurry F)) s := by
    intro p hp
    exact partial_analyticAt (v := dir₁) (n := 2) (hU p hp)
  have hrightSlice := iteratedDeriv_line₂_eq hs hG₁ 0 0 hzero n
  have hrightCalc : coeff n (fun z => iteratedDeriv 2 (fun t => F t z) 0) =
      coordDeriv dir₂ n (coordDeriv dir₁ 2 (Function.uncurry F)) (0, 0) /
        (n.factorial : ℂ) := by
    change iteratedDeriv n (fun z => iteratedDeriv 2 (fun t => F t z) 0) 0 /
      (n.factorial : ℂ) = _
    rw [hright]
    have hs := congrArg (fun c : ℂ => c / (n.factorial : ℂ)) hrightSlice
    simpa [line₂] using hs
  have hcomm := coordDeriv_two_commute_n hs hU n hzero
  have hp : (0 : E) = ((0 : ℂ), (0 : ℂ)) := by ext <;> simp
  rw [hp] at hcomm
  have hcomm' : coordDeriv dir₁ 2 (coordDeriv dir₂ n (Function.uncurry F)) (0, 0) =
      coordDeriv dir₂ n (coordDeriv dir₁ 2 (Function.uncurry F)) (0, 0) := hcomm
  rw [hleftCalc, hrightCalc, hcomm']
end Krzyz.Trace
end

-- === MOD 139: Krzyz.SumVariations ===
noncomputable section
open Complex Filter Topology
namespace Krzyz.Trace
variable {n N : ℕ} {v : Fin N → ℂ} {m : Fin N → ℝ} {d e : Direction N}
lemma field_spin (n : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ) (z : ℂ) :
    field v m (spin n N) z = A n v m z := by
  simp [field, spin, A, sub_eq_add_neg, add_comm]
lemma Pair.accelerations (p : Pair n v m d e) (z : ℂ) :
    acceleration v m d z + acceleration v m e z = acceleration v m (spin n N) z := by
  unfold acceleration
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hunit : (d.b j : ℂ) ^ 2 + (e.b j : ℂ) ^ 2 = 1 := by exact_mod_cast p.unit j
  have htangent : (d.b j : ℂ) * d.u j + (e.b j : ℂ) * e.u j = 0 := by exact_mod_cast p.tangent j
  simp only [spin, ofReal_zero, ofReal_one]
  calc
    _ = 2 * (d.b j * (d.u j : ℂ) + e.b j * (e.u j : ℂ)) * U (v j) z +
        I * m j * ((d.b j : ℂ) ^ 2 + (e.b j : ℂ) ^ 2) * U (v j) z * herglotz (v j) z := by ring
    _ = _ := by rw [hunit, htangent]; ring
public def secondFn (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) (z : ℂ) : ℂ :=
  iteratedDeriv 2 (fun t => family ξ v m d t z) 0
lemma regular_near (v : Fin N → ℂ) : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j, v j * z ≠ 1 := by
  apply eventually_all.mpr
  intro j
  exact (continuousAt_const.mul (continuousAt_id' _) : ContinuousAt
    (fun z : ℂ => v j * z) 0).eventually_ne (by simp)
theorem Pair.sum_second (p : Pair n v m d e) (ξ : ℂ) :
    (fun z => secondFn ξ v m d z + secondFn ξ v m e z) =ᶠ[𝓝 (0 : ℂ)]
      secondFn ξ v m (spin n N) := by
  filter_upwards [regular_near v, p.square] with z hz hsq
  simp only [secondFn, second_at_zero _ _ _ hz, field_spin]
  rw [← add_mul, sub_add_sub_comm, ← mul_add, p.accelerations, hsq]
end Krzyz.Trace
end

-- === MOD 140: Krzyz.CoeffTrace ===
noncomputable section
open Set Filter Topology Complex
namespace Krzyz.Trace
variable {n N : ℕ} {v : Fin N → ℂ} {m : Fin N → ℝ} {d e : Direction N}
lemma analytic_secondFn (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) :
    AnalyticAt ℂ (secondFn ξ v m d) 0 := by
  have hswap : AnalyticAt ℂ (fun q : ℂ × ℂ => (q.2, q.1)) (0, 0) :=
    analyticAt_snd.prod analyticAt_fst
  have h : AnalyticAt ℂ (Function.uncurry (fun z t => family ξ v m d t z))
      ((0, 0) : ℂ × ℂ) :=
    AnalyticAt.comp (g := Function.uncurry (family ξ v m d)) (f := fun q : ℂ × ℂ => (q.2, q.1)) (x := (0,0)) (analytic_family ξ v m d) hswap
  have hc := coeff_analyticAt_uncurry (n := 2) h
  have he : secondFn ξ v m d = fun z => (2 : ℂ) *
      coeff 2 (fun t => family ξ v m d t z) := by
    funext z
    unfold secondFn coeff
    norm_num
    ring
  rw [he]
  exact analyticAt_const.mul hc
theorem Pair.coeff_trace (h : Pair n v m d e) (ξ : ℂ) :
    iteratedDeriv 2 (fun t => coeff n (family ξ v m d t)) 0 +
    iteratedDeriv 2 (fun t => coeff n (family ξ v m e t)) 0 = 0 := by
  have hspin : (fun t => coeff n (family ξ v m (spin n N) t)) =
      fun _ => coeff n (atomFn ξ v m) := funext (spin_coeff ξ v m n)
  have hsum : coeff n (fun z => secondFn ξ v m d z + secondFn ξ v m e z) =
      coeff n (secondFn ξ v m (spin n N)) :=
    congrArg (fun a : ℂ => a / (n.factorial : ℂ)) ((h.sum_second ξ).iteratedDeriv_eq n)
  rw [iteratedDeriv_two_coeff_eq_coeff_iteratedDeriv_two (analytic_family ξ v m d),
    iteratedDeriv_two_coeff_eq_coeff_iteratedDeriv_two (analytic_family ξ v m e)]
  change coeff n (secondFn ξ v m d) + coeff n (secondFn ξ v m e) = 0
  rw [← coeff_add (analytic_secondFn ξ v m d) (analytic_secondFn ξ v m e), hsum]
  unfold secondFn
  rw [← iteratedDeriv_two_coeff_eq_coeff_iteratedDeriv_two (analytic_family ξ v m (spin n N)),
    hspin]
  simp [iteratedDeriv_const]
theorem no_pair_at_max {L δ : ℝ} {p : Params N} (hδ : 0 < δ)
    (hp : IsMaxOn (perturbed n δ) (domain N L) p) (hv : ∀ j, ‖p.1 j‖ = 1)
    (hm : ∀ j, 0 < p.2 j) (hL : ∑ j, p.2 j < L)
    (h : Pair n p.1 p.2 d e) : False := by
  obtain ⟨ξ, -, hmax⟩ := path_max hp hv hm hL
  exact no_simultaneous_local_maxima
    (coeff_analyticAt_uncurry (n := n) (analytic_family ξ p.1 p.2 d))
    (coeff_analyticAt_uncurry (n := n) (analytic_family ξ p.1 p.2 e))
    (h.coeff_trace ξ) n δ hδ p.2 d.u e.u h.positive (hmax d) (hmax e)
end Krzyz.Trace
end

-- === MOD 141: Krzyz.Sequence ===
noncomputable section
open Set Filter Topology
namespace Krzyz.Perturb
theorem on_compact_set {K : Type*} [TopologicalSpace K]
    [FirstCountableTopology K] {S : Set K} (hc : IsCompact S) (hne : S.Nonempty)
    {J H : K → ℝ} (hJ : Continuous J) (hH : Continuous H) :
    ∃ (x : K) (u : ℕ → K) (t : ℕ → ℝ), x ∈ S ∧ IsMaxOn J S x ∧
      (∀ y ∈ S, IsMaxOn J S y → H y ≤ H x) ∧
      Tendsto u atTop (𝓝 x) ∧
      (∀ i, u i ∈ S) ∧ (∀ i, 0 < t i) ∧
      ∀ i, IsMaxOn (fun z => J z + t i * H z) S (u i) := by
  let : CompactSpace ↥S := isCompact_iff_compactSpace.mp hc
  let : Nonempty ↥S := hne.to_subtype
  let δ (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hδ : ∀ i, 0 < δ i := fun i => by unfold δ; positivity
  obtain ⟨p, a, φ, hp, -, hlim, hy, hymax⟩ :=
    exists_lexicographic_perturbation_limit
      (fun q : S => J q.val) (fun q : S => H q.val)
      (hJ.comp continuous_subtype_val) (hH.comp continuous_subtype_val)
      δ hδ tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨a.val, fun i => (p (φ i)).val, δ ∘ φ, a.property, ?_, ?_,
    (continuous_subtype_val.tendsto a).comp hlim, fun i => (p (φ i)).property,
    fun i => hδ (φ i), ?_⟩
  · exact isMaxOn_iff.mpr fun q hq => hy (mem_univ (⟨q, hq⟩ : S))
  · intro q hq hm
    exact hymax ⟨q, hq⟩ (isMaxOn_iff.mpr (fun r _ => hm r.property))
  · exact fun i => isMaxOn_iff.mpr fun q hq => hp (φ i) (mem_univ (⟨q, hq⟩ : S))
end Krzyz.Perturb
end

-- === MOD 142: Krzyz.Select ===
noncomputable section
open Set Filter Topology Complex
namespace Krzyz.Trace
variable {N n : ℕ} {L : ℝ}
public def InteriorExclusion (n N : ℕ) : Prop :=
  ∀ {L δ : ℝ} {p : Params N}, 0 < δ → IsMaxOn (perturbed n δ) (domain N L) p →
    (∀ j, ‖p.1 j‖ = 1) → (∀ j, 0 < p.2 j) → (∑ j, p.2 j) < L →
    ∀ z : ℂ, ‖z‖ < 1 → A n p.1 p.2 z ≠ 0
theorem limit_selection (cut : Cutoff n L) (hn : 1 ≤ n) (hN : N ≤ n)
    (hd : HasDegree n N) (hmin : ∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k)
    (hexcl : InteriorExclusion n N) :
    ∃ p ∈ domain N L, IsMaxOn (gain n) (domain N L) p ∧
      (∀ q ∈ domain N L, IsMaxOn (gain n) (domain N L) q → deviation n q ≤ deviation n p) ∧
      ∀ z : ℂ, ‖z‖ < 1 → A n p.1 p.2 z ≠ 0 := by
  have hne : (domain N L).Nonempty := by
    obtain ⟨f, hf, -, ⟨a⟩⟩ := hd
    exact ⟨(a.node, a.mass), cut.mem hn hf a⟩
  obtain ⟨y, p, t, hy, hgain, hdev, hlim, hp, ht, hpmax⟩ :=
    Perturb.on_compact_set (compact_domain N L) hne (continuous_gain n N)
      (continuous_deviation n N)
  refine ⟨y, hy, hgain, hdev, ?_⟩
  obtain ⟨hi, hs⟩ := interior_of_gain_max cut hn hN hd hmin hy hgain
  have hv (j : Fin N) : Tendsto (fun k => (p k).1 j) atTop (𝓝 (y.1 j)) :=
    ((continuous_apply j).comp continuous_fst).tendsto y |>.comp hlim
  have hm (j : Fin N) : Tendsto (fun k => (p k).2 j) atTop (𝓝 (y.2 j)) :=
    ((continuous_apply j).comp continuous_snd).tendsto y |>.comp hlim
  have hmpos : ∀ᶠ k in atTop, ∀ j, 0 < (p k).2 j :=
    eventually_all.mpr fun j => (hm j).eventually (lt_mem_nhds (hi j))
  have hsum : Tendsto (fun k => ∑ j, (p k).2 j) atTop (𝓝 (∑ j, y.2 j)) :=
    tendsto_finsetSum _ fun j _ => hm j
  apply A_no_interior_zero_limit n hn (fun k => (p k).1)
    (fun k => (p k).2) y.1 y.2 (fun k => (hp k).1) hv hm
  filter_upwards [hmpos, hsum.eventually (gt_mem_nhds hs)] with k hk hlt
  exact hexcl (ht k) (hpmax k) (hp k).1 hk hlt
end Krzyz.Trace
end

-- === MOD 143: Krzyz.Optimal ===
noncomputable section
open Complex
namespace Krzyz
public structure Optimal (n N : ℕ) where
  f : ℂ → ℂ
  extremal : IsExtremal n f
  normalized : Normalized n f
  a : Atoms N f
  maximal : ∀ g, IsExtremal n g → Normalized n g →
    ∀ b : Atoms N g, b.objective n ≤ a.objective n
  circle : ∀ z, Phase.slope a n z = 0 → ‖z‖ = 1
variable {n N : ℕ}
theorem Optimal.gap (o : Optimal n N) (hn : 1 ≤ n) (hN : 1 ≤ N) {u v : ℝ}
    (hg : Phase.Gap o.a n u v) : ∃ x ∈ Set.Ioo u v, Phase.realSlope o.a n x = 0 :=
  hg.exists_slope_zero hn hN o.circle
namespace Trace
theorem exists_optimal_of_exclusion (hn : 1 ≤ n) (hN : N ≤ n)
    (hd : HasDegree n N) (hmin : ∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k)
    (hexcl : InteriorExclusion n N) : Nonempty (Optimal n N) := by
  obtain ⟨L, cut⟩ := exists_cutoff n
  obtain ⟨p, hp, hmax, hdev, hno⟩ := limit_selection cut hn hN hd hmin hexcl
  obtain ⟨he, -⟩ := extremal_of_gain_max cut hn hd hp hmax
  obtain ⟨c, hc, hf, h0⟩ := normalize_nodes hn he
  let v (j : Fin N) := p.1 j * c
  have hu (j) : ‖v j‖ = 1 := by simp only [v, norm_mul, hp.1, hc, one_mul]
  obtain ⟨hpos, hinj⟩ := support_full hN hu hp.2.1 hf h0 hmin
  let a : Atoms N (atomFn 1 v p.2) := ⟨v, hinj, hu, p.2, hpos, fun z _ => by
    simp only [atomFn, one_mul]; rfl⟩
  refine ⟨⟨_, hf, h0, a, ?_, ?_⟩⟩
  · intro g hg _ b
    exact hdev (b.node, b.mass) (cut.mem hn hg b) (max_of_representation hn hg b L)
  intro z hz
  have hz' : A n p.1 p.2 (c * z) = 0 := by
    change A n v p.2 z = 0 at hz
    simpa only [A, v, U, mul_assoc] using hz
  have h := A_zero_norm_one n p.1 p.2 hp.1 hno (c * z) hz'
  simpa [norm_mul, hc] using h
end Trace
end Krzyz
end

-- === MOD 144: Krzyz.Exclusion ===
section
namespace Krzyz
variable {n N : ℕ}
theorem Trace.interior_exclusion (hn : 1 ≤ n) (hN : 1 ≤ N) : InteriorExclusion n N := by
  intro L δ p hδ hmax hv hm hL z hz he
  obtain ⟨d, e, pair⟩ := pair_of_A_zero hn hN p.1 p.2 z hv hm hz he
  exact no_pair_at_max hδ hmax hv hm hL pair
theorem exists_optimal (hn : 1 ≤ n) (hN : 1 ≤ N) (hle : N ≤ n)
    (hd : HasDegree n N) (hmin : ∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k) :
    Nonempty (Optimal n N) :=
  Trace.exists_optimal_of_exclusion hn hle hd hmin (Trace.interior_exclusion hn hN)
end Krzyz
end

-- === MOD 145: Krzyz.SelectedGraph ===
noncomputable section
open Set Complex
namespace Krzyz
variable {N n : ℕ} {f : ℂ → ℂ}
namespace Phase
public def Graph.of_circle (a : Atoms N f) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hc : ∀ z, slope a n z = 0 → ‖z‖ = 1) : Graph a n where
  hn := hn
  hN := hN
  circle := hc
  w := verticalHeight hn hN a
  cont := verticalHeight_continuous hn hN a
  per := verticalHeight_periodic hn hN a
  nonneg := verticalHeight_nonneg hn hN a
  regular := verticalHeight_regular hn hN a
  real := verticalHeight_crosses hn hN a
  sign := fun _ => verticalHeight_signs hn hN a
  active := verticalHeight_pos_iff hn hN a
end Phase
public structure PeriodData (o : Optimal n N) where
  p : Period N
  moments : p.Moments n ‖coeff n o.f‖
  comparison : p.Comparison
  patches : p.ModelPatches n
  matchArcs : ∀ hn : 1 ≤ n, N = n → p.outside = 0 →
    (∀ i, ∀ x ∈ p.pieces i, p.K i x = 0) →
    ∃ X W, Phase.IsPrimary o.a n X ∧ Phase.IsPrimary (Phase.modelAtoms hn) n W ∧
      HalfPlane.Matched (X - W) (Phase.period n)
public def PeriodData.selected {o : Optimal n N} (d : PeriodData o) : Selected n N :=
  ⟨o.f, o.extremal, o.normalized, o.a, o.maximal, d.p, d.moments,
   d.comparison, d.patches, d.matchArcs⟩
public def PeriodConstruction (n : ℕ) : Prop :=
  ∀ {N : ℕ}, N ≤ n → ∀ (o : Optimal n N) (g : Phase.Graph o.a n),
    g.Reps → Nonempty (PeriodData o)
theorem phase_of_period (hn : 1 ≤ n) (hp : PeriodConstruction n) : PhaseConstruction n := by
  intro N hN hle hd hmin
  obtain ⟨o⟩ := exists_optimal hn hN hle hd hmin
  let g := Phase.Graph.of_circle o.a hn hN o.circle
  obtain ⟨s⟩ := g.nonempty_reps
  obtain ⟨d⟩ := hp hle o g s
  exact ⟨d.selected⟩
theorem conjecture_of_period
    (attainment : ∀ n : ℕ, 2 ≤ n → Published.Attainment n)
    (representation : ∀ n : ℕ, 2 ≤ n → Published.Representation n)
    (periods : ∀ n : ℕ, 2 ≤ n → PeriodConstruction n) : Conjecture :=
  conjecture_of_phase attainment representation fun n hn =>
    phase_of_period (by omega) (periods n hn)
end Krzyz
end

-- === MOD 146: Krzyz.TightPeriod ===
noncomputable section
open Set Real
namespace Krzyz.Phase.Graph.Reps
variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {g : Graph a n} (s : g.Reps)
private theorem mem_model (i : Fin N) (k m : ℤ) (t : ℝ)
    (hl : s.L i = -Profile.R + (k : ℝ) * (2 * π))
    (hr : s.R i = Profile.R + (k : ℝ) * (2 * π)) :
    t - m • period n ∈ s.pieces i ↔
      t - ((k + n * m : ℤ) : ℝ) * (2 * π) ∈ Ioo (-Profile.R) Profile.R := by
  rw [pieces, mem_Ioo, mem_Ioo, hl, hr, zsmul_eq_mul, period]
  push_cast
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
private theorem shift_of_cast {k j : ℤ} (hc : (k : ZMod n) = (j : ZMod n)) :
    ∃ m : ℤ, k + n * m = j := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub k j n).mp hc
  exact ⟨m, by rw [← hm, add_sub_cancel]⟩
theorem residue_bijective (he : N = n) (k : Fin N → ℤ)
    (hl : ∀ i, s.L i = -Profile.R + (k i : ℝ) * (2 * π))
    (hr : ∀ i, s.R i = Profile.R + (k i : ℝ) * (2 * π)) :
    Function.Bijective (fun i => (k i : ZMod n)) := by
  let : NeZero n := ⟨Nat.ne_of_gt g.hn⟩
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [Fintype.card_fin, ZMod.card, he]⟩
  intro i j hij
  obtain ⟨m, hm⟩ := shift_of_cast (k := k i) (j := k j) (n := n) hij
  let t := (k j : ℝ) * (2 * π)
  have ht : t - (k j : ℝ) * (2 * π) ∈ Ioo (-Profile.R) Profile.R := by
    rw [show t = (k j : ℝ) * (2 * π) from rfl, sub_self]
    exact ⟨neg_lt_zero.mpr Profile.R_pos, Profile.R_pos⟩
  have hi : t - m • period n ∈ s.pieces i := by
    rw [s.mem_model i (k i) m t (hl i) (hr i), hm]
    exact ht
  have hj : t - (0 : ℤ) • period n ∈ s.pieces j := by
    rw [s.mem_model j (k j) 0 t (hl j) (hr j), mul_zero, add_zero]
    exact ht
  exact (s.translate_unique hi hj).1
theorem same_of_matched (h : Graph Profile.atoms 1)
    (hheight : ∀ t, 0 < (h.X₀ t).im ↔
      ∃ k : ℤ, t - (k : ℝ) * (2 * π) ∈ Ioo (-Profile.R) Profile.R)
    (he : N = n)
    (hmatch : ∀ i, ∃ k : ℤ, s.L i = -Profile.R + (k : ℝ) * (2 * π) ∧
      s.R i = Profile.R + (k : ℝ) * (2 * π)) :
    ∀ t, 0 < (g.X₀ t).im ↔ 0 < (h.X₀ t).im := by
  choose k hl hr using hmatch
  have hsurj := (s.residue_bijective he k hl hr).2
  intro t
  rw [s.positive_iff t, hheight t]
  constructor
  · rintro ⟨i, m, hi⟩
    exact ⟨k i + n * m, (s.mem_model i (k i) m t (hl i) (hr i)).mp hi⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi⟩ := hsurj (j : ZMod n)
    obtain ⟨m, hm⟩ := shift_of_cast (k := k i) (j := j) (n := n) hi
    refine ⟨i, m, (s.mem_model i (k i) m t (hl i) (hr i)).mpr ?_⟩
    rw [hm]
    exact hj
end Krzyz.Phase.Graph.Reps
end

-- === MOD 147: Krzyz.Realization ===
noncomputable section
open Set Real
namespace Krzyz
theorem period_of_test (model : Phase.Graph Profile.atoms 1) {L : ℝ → ℝ}
    (h : Average.Test (fun t => Profile.ψ model t - cos t) (Profile.ψ model) L)
    (hmean : (∫ t in (0 : ℝ)..2 * π, Profile.ψ model t - cos t) = 2 * π / exp 1)
    (n : ℕ) : PeriodConstruction n := by
  intro N _ o g s
  have hc := s.comparison h.nonneg h.lower
  have hm : ∀ i, (∀ t ∈ s.pieces i, (s.data (Profile.ψ model)).K i t = 0) →
      ∃ k : ℤ, s.L i = -Profile.R + (k : ℝ) * (2 * π) ∧
        s.R i = Profile.R + (k : ℝ) * (2 * π) :=
    fun i hi => h.tight (s.L_lt_R i) hi
  obtain ⟨patches⟩ := s.patches h.active (s.continuous_K h) hm hc
  refine ⟨⟨s.data (Profile.ψ model), s.moments o.normalized h hmean, hc, patches, ?_⟩⟩
  intro hn he _ ht
  exact g.matchArcs model (s.same_of_matched model (Profile.X₀_im_pos_iff model) he
    (fun i => hm i (ht i)))
end Krzyz
end

-- === MOD 148: Krzyz.ModelTest ===
noncomputable section
open Set MeasureTheory Real
namespace Krzyz
namespace Profile
open Phase
variable {g : Graph atoms 1} (s : g.SlitData (-(π/2)) 0 (π/2) 0) {X : ℂ → ℂ}
theorem right_tail (hX : Abel.ModelInverse X) (htX : ∀ t : ℝ, X t = g.X₀ t) :
    Average.RightTail (L s) := by
  intro l r x hlx hx4 hxR hRr
  let p (t : ℝ) := L s t / (t + 4)
  have h4 : ∀ t ∈ Icc R r, t + 4 ≠ 0 := by
    intro t ht
    exact ne_of_gt (by linarith [ht.1, R_pos])
  have hp : ContinuousOn p (Icc R r) :=
    (L_continuous s).continuousOn.div (by fun_prop) h4
  have hB : ∀ u ∈ Ioc R r, 0 < AbelPrefix.transform p R u :=
    fun _ hu => abel_positive s hX htX (fun _ ht => X₀_gap g ht) hu.1
  have hpos := Weighted.tailWeight_integral_pos hlx hx4 hxR hRr
    (AbelPrefix.intervalIntegrable_div_sqrt_sub hRr.le hp)
    (fun _ ht => AbelPrefix.weighted_prefix_nonneg hRr hp hB ht) (hB r ⟨hRr, le_rfl⟩)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hRr.le]
  refine lt_of_lt_of_eq hpos (intervalIntegral.integral_congr ?_)
  rw [uIcc_of_le hRr.le]
  intro t ht
  have ht4 := h4 t ht
  have htl : 0 ≤ t - l := sub_nonneg.mpr ((hlx.trans hxR).le.trans ht.1)
  simp only [p, Weighted.tailWeight, Average.W, Real.sqrt_mul htl]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp
theorem test (hX : Abel.ModelInverse X) (htail : Average.RightTail (L s)) :
    Average.Test (fun t => ψ g t - Real.cos t) (ψ g) (L s) :=
  ⟨fun _ => rfl, ψ_continuous g, ψ_even g, ψ_periodic g, ψ_nonneg g,
    ψ_pos_iff_translated_interval g, L_odd s, fun _ ht => L_zero s ht, L_increasing s,
    fun ⦃_ _ _⦄ hx => primitive s hX.primary hX.bounds hx, htail⟩
theorem mean (hX : Abel.ModelInverse X) (htX : ∀ t : ℝ, X t = g.X₀ t) :
    (∫ t in (0 : ℝ)..2 * π, ψ g t - Real.cos t) = 2 * π / exp 1 := by
  have he := hX.sine_mean hX.bounds
  simp_rw [htX] at he
  exact he
end Profile
theorem period_construction (n : ℕ) : PeriodConstruction n := by
  let g := Phase.Graph.of_circle Profile.atoms (n := 1) le_rfl le_rfl Profile.slope_roots
  let s := g.slitData (Profile.central_arc g) (j := 0) (by simp [Profile.node_eq, Phase.lift])
  obtain ⟨X, hX, htX⟩ := Profile.exists_model_inverse g
  intro N hN
  exact period_of_test g (Profile.test s hX (Profile.right_tail s hX htX)) (Profile.mean hX htX) n hN
end Krzyz
end

-- === MOD 149: Krzyz.Conclusion ===
noncomputable section
namespace Krzyz
theorem classical_attainment {n : ℕ} (hn : 1 ≤ n) : Published.Attainment n :=
  Jet.attainment hn Jet.atomic_jets
theorem classical_representation {n : ℕ} (hn : 1 ≤ n) : Published.Representation n :=
  Jet.representation hn Jet.atomic_jets
theorem krzyz : Conjecture := by
  intro n hn f hf
  exact conclusion_of_phase hn (Jet.exists_extremal hn Jet.atomic_jets)
    (Jet.represents_maxima hn Jet.atomic_jets) (phase_of_period hn (period_construction n)) hf
theorem coefficient_maximum {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest {x : ℝ | ∃ f : ℂ → ℂ, Admissible f ∧ ‖coeff n f‖ = x} (2 / Real.exp 1) := by
  refine ⟨⟨model n 1 1, model_admissible hn norm_one norm_one, ?_⟩, ?_⟩
  · exact norm_coeff_of_rotation hn ⟨1, 1, norm_one, norm_one, fun _ _ => rfl⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (krzyz n hn f hf).1
theorem closed_bound {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ}
    (hf : Published.Class f) :
    ‖coeff n f‖ ≤ 2 / Real.exp 1 ∧
      (‖coeff n f‖ = 2 / Real.exp 1 ↔ IsRotation n f) := by
  rcases Published.strict_or_zero hn hf with ha|hz
  · exact krzyz n hn f ha
  have hl : ‖coeff n f‖ < 2 / Real.exp 1 := by rw [hz, norm_zero]; positivity
  exact ⟨hl.le, fun he => (hl.ne he).elim, norm_coeff_of_rotation hn⟩
end Krzyz
end

theorem OMA.solution : OMA.R_mo_297054_R4_H2_R1.H2 := fun _ => Krzyz.krzyz
