import OMAStatements.S_arxiv_2306_02959

/-!
# The uniform product lower bound fails

The quantifiers and the factor log(1/ε) here matter. This concerns the explicit
Lean statement, without drawing a conclusion about rates up to logarithmic factors.

Use hyperboloid descent for log(1/ε) ≤ r, and centroid cuts in the Klein model
for log(1/ε) ≥ r. For any proposed lower constant, first fix a large radius
and then choose the dimension much larger than exp(2r).

The approaches are related to Zhang and Sra (2016) on subgradient descent,
Criscitiello and Boumal (arXiv:2306.02959, P1), and the centroid variant of
the Klein cutting planes of Zhang, Yang, Zhu and Zhang (arXiv:2605.17540).
The Brunn–Minkowski proof below is from merged PRs #227146 and #182170.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace OMA.P_arxiv_2306_02959
open OMA.S_arxiv_2306_02959

variable {d : ℕ}
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2cf6cd3f6791c6705a28bc80c11136b3120e8459/proofs/mo-114369.lean#L24-L636 (via LTS Wiki)
-- Credit: lastguru-net (#227146) and bdolan02 (#182170, proofs/mo-507252.lean), Apache-2.0.


open MeasureTheory MeasureTheory.Measure Set Filter Topology Metric TopologicalSpace
open scoped ENNReal Pointwise NNReal Real

/-! ### Part 1: Helper for AntitoneOn measurability, 1D Brunn-Minkowski, Prekopa-Leindler -/

private lemma aestronglyMeasurable_of_antitoneOn_Ioo {f : ℝ → ℝ} {M : ℝ}
    (hf_nn : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ f y)
    (hf_le : ∀ y ∈ Ioo (0 : ℝ) 1, f y ≤ M)
    (hf_anti : AntitoneOn f (Ioo 0 1)) :
    AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let g : ℝ → ℝ := fun y => if y ≤ 0 then max M 0 else if y < 1 then f y else 0
  have hg_anti : Antitone g := by
    intro x y hxy
    simp only [g]
    by_cases hx0 : x ≤ 0
    · rw [if_pos hx0]
      by_cases hy0 : y ≤ 0
      · rw [if_pos hy0]
      · rw [if_neg hy0]
        by_cases hy1 : y < 1
        · rw [if_pos hy1]
          exact (hf_le y ⟨lt_of_not_ge hy0, hy1⟩).trans (le_max_left _ _)
        · rw [if_neg hy1]; exact le_max_right _ _
    · rw [if_neg hx0]
      have hy0 : ¬y ≤ 0 := fun h => hx0 (hxy.trans h)
      rw [if_neg hy0]
      by_cases hx1 : x < 1
      · rw [if_pos hx1]
        by_cases hy1 : y < 1
        · rw [if_pos hy1]
          exact hf_anti ⟨lt_of_not_ge hx0, hx1⟩ ⟨lt_of_not_ge hy0, hy1⟩ hxy
        · rw [if_neg hy1]; exact hf_nn x ⟨lt_of_not_ge hx0, hx1⟩
      · rw [if_neg hx1]
        have hy1 : ¬y < 1 := fun h => hx1 (lt_of_le_of_lt hxy h)
        rw [if_neg hy1]
  have heq : EqOn g f (Ioo 0 1) := by
    intro y hy
    simp only [g, if_neg (not_le.mpr hy.1), if_pos hy.2]
  exact hg_anti.measurable.aestronglyMeasurable.congr
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun y hy => heq hy))

private lemma volume_image_add_right (U : Set ℝ) (c : ℝ) :
    volume ((fun x => x + c) '' U) = volume U := by
  have h : (fun x => x + c) '' U = (fun x => x + (-c)) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩; simpa using hu
    · intro hx; exact ⟨x + (-c), hx, by ring⟩
  rw [h, measure_preimage_add_right]

private lemma volume_image_add_left (c : ℝ) (V : Set ℝ) :
    volume ((fun y => c + y) '' V) = volume V := by
  have h : (fun y => c + y) '' V = (fun y => (-c) + y) ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩; simpa using hv
    · intro hx; exact ⟨(-c) + x, hx, by ring⟩
  rw [h, measure_preimage_add]

private lemma brunn_minkowski_1d {U V W : Set ℝ}
    (hV_meas : MeasurableSet V)
    (hU_ne : U.Nonempty) (hV_ne : V.Nonempty)
    (hU_bdd : Bornology.IsBounded U) (hV_bdd : Bornology.IsBounded V)
    (hsub : ∀ u ∈ U, ∀ v ∈ V, u + v ∈ W) :
    volume U + volume V ≤ volume W := by
  have hU_bddAbove : BddAbove U := hU_bdd.bddAbove
  have hV_bddBelow : BddBelow V := hV_bdd.bddBelow
  have hU_fin : volume U ≠ ⊤ := hU_bdd.measure_lt_top.ne
  have hV_fin : volume V ≠ ⊤ := hV_bdd.measure_lt_top.ne
  by_cases hW_top : volume W = ⊤
  · rw [hW_top]; exact le_top
  rw [← ENNReal.ofReal_toReal hU_fin, ← ENNReal.ofReal_toReal hV_fin,
    ← ENNReal.ofReal_toReal hW_top, ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨u₀, hu₀, hlu⟩ := exists_lt_of_lt_csSup hU_ne (by linarith : sSup U - ε / 2 < sSup U)
  obtain ⟨v₀, hv₀, hrv⟩ := exists_lt_of_csInf_lt hV_ne (by linarith : sInf V < sInf V + ε / 2)
  set U' := (fun u => u + v₀) '' U
  set V' := (fun v => u₀ + v) '' V
  have hV'_meas : MeasurableSet V' := by
    have h : V' = (fun x => (-u₀) + x) ⁻¹' V := by
      ext x; constructor
      · rintro ⟨v, hv, rfl⟩; simpa using hv
      · intro hx; exact ⟨(-u₀) + x, hx, by ring⟩
    rw [h]
    exact hV_meas.preimage (measurable_const_add (-u₀))
  have hU'_sub : U' ⊆ W := by
    rintro _ ⟨u, hu, rfl⟩; exact hsub u hu v₀ hv₀
  have hV'_sub : V' ⊆ W := by
    rintro _ ⟨v, hv, rfl⟩; exact hsub u₀ hu₀ v hv
  have hinter_sub : U' ∩ V' ⊆ Icc (u₀ + sInf V) (sSup U + v₀) := by
    rintro x ⟨⟨u, hu, rfl⟩, ⟨v, hv, hxv⟩⟩
    have h1 : sInf V ≤ v := csInf_le hV_bddBelow hv
    have h2 : u ≤ sSup U := le_csSup hU_bddAbove hu
    constructor <;> linarith
  have hvol_U' : volume U' = volume U := volume_image_add_right U v₀
  have hvol_V' : volume V' = volume V := volume_image_add_left u₀ V
  have hvol_inter : volume (U' ∩ V') ≤ ENNReal.ofReal ε := by
    calc volume (U' ∩ V')
        ≤ volume (Icc (u₀ + sInf V) (sSup U + v₀)) := measure_mono hinter_sub
      _ = ENNReal.ofReal ((sSup U + v₀) - (u₀ + sInf V)) := Real.volume_Icc
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)
  have hsum : volume U' + volume V' = volume (U' ∪ V') + volume (U' ∩ V') :=
    (measure_union_add_inter U' hV'_meas).symm
  have hle : volume U + volume V ≤ volume W + ENNReal.ofReal ε := by
    rw [← hvol_U', ← hvol_V', hsum]
    exact add_le_add (measure_mono (union_subset hU'_sub hV'_sub)) hvol_inter
  have hle' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hW_top, ENNReal.ofReal_ne_top⟩) hle
  rw [ENNReal.toReal_add hU_fin hV_fin, ENNReal.toReal_add hW_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hε.le] at hle'
  exact hle'

private lemma prekopa_leindler_1d {lam B : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hB : 0 < B)
    {f g h : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ y, 0 ≤ g y) (hh_nn : ∀ z, 0 ≤ h z)
    (hf_bdd : ∃ M, ∀ x, f x ≤ M) (hg_bdd : ∃ M, ∀ y, g y ≤ M)
    (hf_supp : ∀ x, x ∉ Icc (-B) B → f x = 0) (hg_supp : ∀ y, y ∉ Icc (-B) B → g y = 0)
    (hh_int : Integrable h volume)
    (hcond : ∀ x y, f x ^ lam * g y ^ (1 - lam) ≤ h (lam * x + (1 - lam) * y)) :
    (∫ x, f x) ^ lam * (∫ y, g y) ^ (1 - lam) ≤ ∫ z, h z := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hIcc_int : ∀ c : ℝ, Integrable ((Icc (-B) B).indicator (fun _ => c)) volume := fun c =>
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hf_int : Integrable f volume := by
    obtain ⟨Mf, hMf⟩ := hf_bdd
    refine Integrable.mono' (hIcc_int (max Mf 0)) hf_meas.aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (hf_nn x)]
    by_cases hx : x ∈ Icc (-B) B
    · rw [indicator_of_mem hx]; exact (hMf x).trans (le_max_left _ _)
    · rw [indicator_of_notMem hx, hf_supp x hx]
  have hg_int : Integrable g volume := by
    obtain ⟨Mg, hMg⟩ := hg_bdd
    refine Integrable.mono' (hIcc_int (max Mg 0)) hg_meas.aestronglyMeasurable ?_
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (hg_nn y)]
    by_cases hy : y ∈ Icc (-B) B
    · rw [indicator_of_mem hy]; exact (hMg y).trans (le_max_left _ _)
    · rw [indicator_of_notMem hy, hg_supp y hy]
  have hIf_nn : 0 ≤ ∫ x, f x := integral_nonneg hf_nn
  have hIg_nn : 0 ≤ ∫ y, g y := integral_nonneg hg_nn
  have hIh_nn : 0 ≤ ∫ z, h z := integral_nonneg hh_nn
  by_cases hIf0 : ∫ x, f x = 0
  · rw [hIf0, Real.zero_rpow hlam0.ne', zero_mul]; exact hIh_nn
  by_cases hIg0 : ∫ y, g y = 0
  · rw [hIg0, Real.zero_rpow h1lam.ne', mul_zero]; exact hIh_nn
  have hIf_pos : 0 < ∫ x, f x := lt_of_le_of_ne hIf_nn (Ne.symm hIf0)
  have hIg_pos : 0 < ∫ y, g y := lt_of_le_of_ne hIg_nn (Ne.symm hIg0)
  set Mf := sSup (range f)
  set Mg := sSup (range g)
  have hf_bddR : BddAbove (range f) := by
    obtain ⟨M, hM⟩ := hf_bdd; exact ⟨M, by rintro _ ⟨x, rfl⟩; exact hM x⟩
  have hg_bddR : BddAbove (range g) := by
    obtain ⟨M, hM⟩ := hg_bdd; exact ⟨M, by rintro _ ⟨y, rfl⟩; exact hM y⟩
  have hMf_ge : ∀ x, f x ≤ Mf := fun x => le_csSup hf_bddR ⟨x, rfl⟩
  have hMg_ge : ∀ y, g y ≤ Mg := fun y => le_csSup hg_bddR ⟨y, rfl⟩
  have hMf_pos : 0 < Mf := by
    by_contra hle; push Not at hle
    have h0 : ∀ x, f x = 0 := fun x => le_antisymm ((hMf_ge x).trans hle) (hf_nn x)
    simp [h0] at hIf_pos
  have hMg_pos : 0 < Mg := by
    by_contra hle; push Not at hle
    have h0 : ∀ y, g y = 0 := fun y => le_antisymm ((hMg_ge y).trans hle) (hg_nn y)
    simp [h0] at hIg_pos
  set Mh := Mf ^ lam * Mg ^ (1 - lam)
  have hMh_pos : 0 < Mh := mul_pos (Real.rpow_pos_of_pos hMf_pos _) (Real.rpow_pos_of_pos hMg_pos _)
  set f' := fun x => f x / Mf
  set g' := fun y => g y / Mg
  set h' := fun z => h z / Mh
  have hf'_int : Integrable f' volume := hf_int.div_const Mf
  have hg'_int : Integrable g' volume := hg_int.div_const Mg
  have hh'_int : Integrable h' volume := hh_int.div_const Mh
  have h_ptwise : ∀ t ∈ Ioo (0 : ℝ) 1,
      lam * volume.real {x | t < f' x} + (1 - lam) * volume.real {y | t < g' y} ≤
        volume.real {z | t < h' z} := by
    intro t ⟨ht0, ht1⟩
    set A := {x | t < f' x}
    set Bset := {y | t < g' y}
    set Cset := {z | t < h' z}
    have hA_ne : A.Nonempty := by
      have hlt : t * Mf < Mf := by nlinarith
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (range_nonempty f) hlt
      exact ⟨x, (lt_div_iff₀ hMf_pos).mpr hx⟩
    have hB_ne : Bset.Nonempty := by
      have hlt : t * Mg < Mg := by nlinarith
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (range_nonempty g) hlt
      exact ⟨y, (lt_div_iff₀ hMg_pos).mpr hy⟩
    have hA_sub : A ⊆ Icc (-B) B := by
      intro x hx
      by_contra hnx
      have hfx : f x = 0 := hf_supp x hnx
      simp only [A, f', mem_ofPred_eq, hfx, zero_div] at hx
      linarith
    have hB_sub : Bset ⊆ Icc (-B) B := by
      intro y hy
      by_contra hny
      have hgy : g y = 0 := hg_supp y hny
      simp only [Bset, g', mem_ofPred_eq, hgy, zero_div] at hy
      linarith
    have hA_bdd : Bornology.IsBounded A := (Metric.isBounded_Icc (-B) B).subset hA_sub
    have hB_bdd : Bornology.IsBounded Bset := (Metric.isBounded_Icc (-B) B).subset hB_sub
    have hB_meas : MeasurableSet Bset := measurableSet_lt measurable_const (hg_meas.div_const Mg)
    have hU_ne : (lam • A).Nonempty := hA_ne.smul_set
    have hV_ne : ((1 - lam) • Bset).Nonempty := hB_ne.smul_set
    have hU_bdd : Bornology.IsBounded (lam • A) := by
      refine (Metric.isBounded_Icc (-(lam * B)) (lam * B)).subset ?_
      rintro _ ⟨x, hx, rfl⟩
      have hxb := hA_sub hx
      simp only [smul_eq_mul, mem_Icc]
      constructor <;> nlinarith [hxb.1, hxb.2]
    have hV_bdd : Bornology.IsBounded ((1 - lam) • Bset) := by
      refine (Metric.isBounded_Icc (-((1 - lam) * B)) ((1 - lam) * B)).subset ?_
      rintro _ ⟨y, hy, rfl⟩
      have hyb := hB_sub hy
      simp only [smul_eq_mul, mem_Icc]
      constructor <;> nlinarith [hyb.1, hyb.2]
    have hV_meas : MeasurableSet ((1 - lam) • Bset) := by
      have h : (1 - lam) • Bset = (fun z => (1 - lam)⁻¹ * z) ⁻¹' Bset := by
        ext z; constructor
        · rintro ⟨y, hy, rfl⟩; simp [smul_eq_mul, h1lam.ne', hy]
        · intro hz; exact ⟨(1 - lam)⁻¹ * z, hz, by simp [smul_eq_mul, h1lam.ne']⟩
      rw [h]
      exact hB_meas.preimage (measurable_const_mul _)
    have hsub : ∀ u ∈ lam • A, ∀ v ∈ (1 - lam) • Bset, u + v ∈ Cset := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      simp only [Cset, h', mem_ofPred_eq, smul_eq_mul]
      rw [lt_div_iff₀ hMh_pos]
      have hx' : t * Mf < f x := (lt_div_iff₀ hMf_pos).mp hx
      have hy' : t * Mg < g y := (lt_div_iff₀ hMg_pos).mp hy
      have h1 : (t * Mf) ^ lam < f x ^ lam :=
        Real.rpow_lt_rpow (mul_nonneg ht0.le hMf_pos.le) hx' hlam0
      have h2 : (t * Mg) ^ (1 - lam) < g y ^ (1 - lam) :=
        Real.rpow_lt_rpow (mul_nonneg ht0.le hMg_pos.le) hy' h1lam
      have hprod : (t * Mf) ^ lam * (t * Mg) ^ (1 - lam) < f x ^ lam * g y ^ (1 - lam) :=
        mul_lt_mul'' h1 h2 (Real.rpow_nonneg (mul_nonneg ht0.le hMf_pos.le) _)
          (Real.rpow_nonneg (mul_nonneg ht0.le hMg_pos.le) _)
      have hpow : (t * Mf) ^ lam * (t * Mg) ^ (1 - lam) = t * Mh := by
        rw [Real.mul_rpow ht0.le hMf_pos.le, Real.mul_rpow ht0.le hMg_pos.le]
        have htl : t ^ lam * t ^ (1 - lam) = t := by
          rw [← Real.rpow_add ht0, add_sub_cancel, Real.rpow_one]
        calc t ^ lam * Mf ^ lam * (t ^ (1 - lam) * Mg ^ (1 - lam))
            = (t ^ lam * t ^ (1 - lam)) * (Mf ^ lam * Mg ^ (1 - lam)) := by ring
          _ = t * Mh := by rw [htl]
      rw [hpow] at hprod
      exact hprod.trans_le (hcond x y)
    have hbm := brunn_minkowski_1d hV_meas hU_ne hV_ne hU_bdd hV_bdd hsub
    have hvol_U : volume (lam • A) = ENNReal.ofReal lam * volume A := by
      rw [Measure.addHaar_smul, Module.finrank_self, pow_one, abs_of_pos hlam0]
    have hvol_V : volume ((1 - lam) • Bset) = ENNReal.ofReal (1 - lam) * volume Bset := by
      rw [Measure.addHaar_smul, Module.finrank_self, pow_one, abs_of_pos h1lam]
    have hC_fin : volume Cset ≠ ⊤ := (hh'_int.measure_gt_lt_top ht0).ne
    have hA_fin : volume A ≠ ⊤ := hA_bdd.measure_lt_top.ne
    have hB_fin : volume Bset ≠ ⊤ := hB_bdd.measure_lt_top.ne
    rw [hvol_U, hvol_V] at hbm
    have hbm' := ENNReal.toReal_mono hC_fin hbm
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA_fin)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_fin),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hlam0.le, ENNReal.toReal_ofReal h1lam.le] at hbm'
    exact hbm'
  have hlayer_f' : ∫ x, f' x = ∫ t in Ioo (0 : ℝ) 1, volume.real {x | t < f' x} := by
    rw [hf'_int.integral_eq_integral_meas_lt (Eventually.of_forall fun x => div_nonneg (hf_nn x) hMf_pos.le)]
    exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Ioo_subset_Ioi_self (Eventually.of_forall fun t ht => by
        have ht1 : 1 ≤ t := by by_contra hlt; push Not at hlt; exact ht.2 ⟨ht.1, hlt⟩
        have hemp : {x | t < f' x} = ∅ := by
          ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          exact ((div_le_one hMf_pos).mpr (hMf_ge x)).trans ht1
        simp [hemp])
  have hlayer_g' : ∫ y, g' y = ∫ t in Ioo (0 : ℝ) 1, volume.real {y | t < g' y} := by
    rw [hg'_int.integral_eq_integral_meas_lt (Eventually.of_forall fun y => div_nonneg (hg_nn y) hMg_pos.le)]
    exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Ioo_subset_Ioi_self (Eventually.of_forall fun t ht => by
        have ht1 : 1 ≤ t := by by_contra hlt; push Not at hlt; exact ht.2 ⟨ht.1, hlt⟩
        have hemp : {y | t < g' y} = ∅ := by
          ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          exact ((div_le_one hMg_pos).mpr (hMg_ge y)).trans ht1
        simp [hemp])
  have hA_le2B : ∀ t ∈ Ioo (0 : ℝ) 1, volume.real {x | t < f' x} ≤ 2 * B := by
    intro t ht
    have hsub : {x | t < f' x} ⊆ Icc (-B) B := by
      intro x hx; by_contra hnx
      simp only [mem_ofPred_eq, f', hf_supp x hnx, zero_div] at hx; linarith [ht.1]
    have hm : volume {x | t < f' x} ≤ ENNReal.ofReal (2 * B) := by
      calc volume {x | t < f' x} ≤ volume (Icc (-B) B) := measure_mono hsub
        _ = ENNReal.ofReal (B - (-B)) := Real.volume_Icc
        _ = ENNReal.ofReal (2 * B) := by ring_nf
    have hm' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 2 * B)] at hm'
    exact hm'
  have hB_le2B : ∀ t ∈ Ioo (0 : ℝ) 1, volume.real {y | t < g' y} ≤ 2 * B := by
    intro t ht
    have hsub : {y | t < g' y} ⊆ Icc (-B) B := by
      intro y hy; by_contra hny
      simp only [mem_ofPred_eq, g', hg_supp y hny, zero_div] at hy; linarith [ht.1]
    have hm : volume {y | t < g' y} ≤ ENNReal.ofReal (2 * B) := by
      calc volume {y | t < g' y} ≤ volume (Icc (-B) B) := measure_mono hsub
        _ = ENNReal.ofReal (B - (-B)) := Real.volume_Icc
        _ = ENNReal.ofReal (2 * B) := by ring_nf
    have hm' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 2 * B)] at hm'
    exact hm'
  have hint_A : IntegrableOn (fun t => volume.real {x | t < f' x}) (Ioo (0 : ℝ) 1) volume := by
    have hantiOn : AntitoneOn (fun t : ℝ => volume.real {x | t < f' x}) (Ioo 0 1) := by
      intro t₁ ht₁ t₂ _ hle
      exact ENNReal.toReal_mono (hf'_int.measure_gt_lt_top ht₁.1).ne
        (measure_mono fun x hx => lt_of_le_of_lt hle hx)
    refine Integrable.mono' (g := fun _ => 2 * B) (integrableOn_const (by simp))
      (aestronglyMeasurable_of_antitoneOn_Ioo (fun _ _ => measureReal_nonneg) hA_le2B hantiOn) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact hA_le2B t ht
  have hint_B : IntegrableOn (fun t => volume.real {y | t < g' y}) (Ioo (0 : ℝ) 1) volume := by
    have hantiOn : AntitoneOn (fun t : ℝ => volume.real {y | t < g' y}) (Ioo 0 1) := by
      intro t₁ ht₁ t₂ _ hle
      exact ENNReal.toReal_mono (hg'_int.measure_gt_lt_top ht₁.1).ne
        (measure_mono fun y hy => lt_of_le_of_lt hle hy)
    refine Integrable.mono' (g := fun _ => 2 * B) (integrableOn_const (by simp))
      (aestronglyMeasurable_of_antitoneOn_Ioo (fun _ _ => measureReal_nonneg) hB_le2B hantiOn) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact hB_le2B t ht
  have hint_C_Ioi : IntegrableOn (fun t => volume.real {z | t < h' z}) (Ioi (0 : ℝ)) volume := by
    have hC_meas : AEStronglyMeasurable (fun t : ℝ => volume.real {z | t < h' z})
        (volume.restrict (Ioi (0 : ℝ))) := by
      have hm_enn : Measurable (fun t : ℝ => volume {z | t < h' z}) :=
        (show Antitone (fun t : ℝ => volume {z | t < h' z}) from
          fun t₁ t₂ hle => measure_mono fun z hz => lt_of_le_of_lt hle hz).measurable
      exact hm_enn.ennreal_toReal.aestronglyMeasurable
    refine ⟨hC_meas, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hkey := lintegral_eq_lintegral_meas_lt volume
      (Eventually.of_forall fun z => div_nonneg (hh_nn z) hMh_pos.le) hh'_int.aemeasurable
    have hlt : ∫⁻ t in Ioi (0 : ℝ), volume {z | t < h' z} < ⊤ := by
      rw [← hkey]; exact hh'_int.lintegral_lt_top
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlt
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg measureReal_nonneg, Measure.real,
      ENNReal.ofReal_toReal (hh'_int.measure_gt_lt_top ht).ne]
  have hint_C : IntegrableOn (fun t => volume.real {z | t < h' z}) (Ioo (0 : ℝ) 1) volume :=
    hint_C_Ioi.mono_set Ioo_subset_Ioi_self
  have hcomb : lam * (∫ x, f' x) + (1 - lam) * (∫ y, g' y) ≤ ∫ z, h' z := by
    rw [hlayer_f', hlayer_g',
      hh'_int.integral_eq_integral_meas_lt
        (Eventually.of_forall fun z => div_nonneg (hh_nn z) hMh_pos.le)]
    calc lam * (∫ t in Ioo (0 : ℝ) 1, volume.real {x | t < f' x}) +
          (1 - lam) * (∫ t in Ioo (0 : ℝ) 1, volume.real {y | t < g' y})
        = ∫ t in Ioo (0 : ℝ) 1,
            (lam * volume.real {x | t < f' x} + (1 - lam) * volume.real {y | t < g' y}) := by
          rw [integral_add (hint_A.const_mul lam) (hint_B.const_mul (1 - lam)),
            integral_const_mul, integral_const_mul]
      _ ≤ ∫ t in Ioo (0 : ℝ) 1, volume.real {z | t < h' z} := by
          refine setIntegral_mono_on ((hint_A.const_mul lam).add (hint_B.const_mul (1 - lam)))
            hint_C measurableSet_Ioo h_ptwise
      _ ≤ ∫ t in Ioi (0 : ℝ), volume.real {z | t < h' z} := by
          refine setIntegral_mono_set hint_C_Ioi (Eventually.of_forall fun _ => measureReal_nonneg)
            Ioo_subset_Ioi_self.eventuallyLE
  have hamgm : (∫ x, f' x) ^ lam * (∫ y, g' y) ^ (1 - lam) ≤
      lam * (∫ x, f' x) + (1 - lam) * (∫ y, g' y) :=
    Real.geom_mean_le_arith_mean2_weighted hlam0.le h1lam.le
      (integral_nonneg fun x => div_nonneg (hf_nn x) hMf_pos.le)
      (integral_nonneg fun y => div_nonneg (hg_nn y) hMg_pos.le)
      (add_sub_cancel lam 1)
  have hnorm : (∫ x, f' x) ^ lam * (∫ y, g' y) ^ (1 - lam) ≤ ∫ z, h' z :=
    hamgm.trans hcomb
  have hf'_eq : ∫ x, f' x = (∫ x, f x) / Mf := integral_div Mf f
  have hg'_eq : ∫ y, g' y = (∫ y, g y) / Mg := integral_div Mg g
  have hh'_eq : ∫ z, h' z = (∫ z, h z) / Mh := integral_div Mh h
  rw [hf'_eq, hg'_eq, hh'_eq, Real.div_rpow hIf_nn hMf_pos.le,
    Real.div_rpow hIg_nn hMg_pos.le, div_mul_div_comm] at hnorm
  exact (div_le_div_iff_of_pos_right hMh_pos).mp hnorm

private lemma prekopa_leindler_fin :
    ∀ (n : ℕ) {lam B M : ℝ}, 0 < lam → lam < 1 → 0 < B → 0 ≤ M →
      ∀ {f g h : (Fin n → ℝ) → ℝ},
        Measurable f → Measurable g → Measurable h →
        (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) → (∀ z, 0 ≤ h z) →
        (∀ x, f x ≤ M) → (∀ y, g y ≤ M) → (∀ z, h z ≤ M) →
        (∀ x, x ∉ Set.pi univ (fun _ => Icc (-B) B) → f x = 0) →
        (∀ y, y ∉ Set.pi univ (fun _ => Icc (-B) B) → g y = 0) →
        (∀ z, z ∉ Set.pi univ (fun _ => Icc (-B) B) → h z = 0) →
        (∀ x y, f x ^ lam * g y ^ (1 - lam) ≤ h (lam • x + (1 - lam) • y)) →
        (∫ x, f x) ^ lam * (∫ y, g y) ^ (1 - lam) ≤ ∫ z, h z := by
  intro n
  induction n with
  | zero =>
    intro lam B M _ _ _ _ f g h _ _ _ _ _ _ _ _ _ _ _ _ hcond
    have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac default :=
      Measure.volume_pi_eq_dirac default
    rw [hvol, integral_dirac, integral_dirac, integral_dirac]
    have h0 : lam • (default : Fin 0 → ℝ) + (1 - lam) • default = default := Subsingleton.elim _ _
    have hc := hcond default default
    rwa [h0] at hc
  | succ n ih =>
    intro lam B M hlam0 hlam1 hB hM f g h hf_m hg_m hh_m hf_nn hg_nn hh_nn
      hf_le hg_le hh_le hf_s hg_s hh_s hcond
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he_mp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he_symm_mp : MeasurePreserving e.symm (volume.prod volume) volume := he_mp.symm
    have hcons : ∀ t (x' : Fin n → ℝ), e.symm (t, x') = Fin.cons t x' := by
      intro t x'; ext k; refine Fin.cases ?_ ?_ k <;> simp [e]
    have hlin : ∀ t s (x' y' : Fin n → ℝ),
        lam • Fin.cons t x' + (1 - lam) • Fin.cons s y' =
          Fin.cons (lam * t + (1 - lam) * s) (lam • x' + (1 - lam) • y') := by
      intro t s x' y'
      ext k
      refine Fin.cases ?_ ?_ k
      · simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      · intro j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hbox_meas : MeasurableSet (Set.pi univ (fun _ : Fin n => Icc (-B) B)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hbox_fin : volume (Set.pi univ (fun _ : Fin n => Icc (-B) B)) < ⊤ := by
      rw [volume_pi_pi]
      exact ENNReal.prod_lt_top fun _ _ => measure_Icc_lt_top
    have hbox_int : ∀ (φ : (Fin (n + 1) → ℝ) → ℝ), Measurable φ → (∀ x, 0 ≤ φ x) →
        (∀ x, φ x ≤ M) → (∀ x, x ∉ Set.pi univ (fun _ => Icc (-B) B) → φ x = 0) →
        Integrable (fun p : ℝ × (Fin n → ℝ) => φ (Fin.cons p.1 p.2)) (volume.prod volume) := by
      intro φ hφm hφnn hφle hφs
      have hprod_fin : (volume.prod volume) (Icc (-B) B ×ˢ Set.pi univ (fun _ : Fin n => Icc (-B) B)) ≠ ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_ne_top measure_Icc_lt_top.ne hbox_fin.ne
      have hdom : Integrable
          ((Icc (-B) B ×ˢ Set.pi univ (fun _ : Fin n => Icc (-B) B)).indicator (fun _ => M))
          (volume.prod volume) :=
        (integrable_indicator_iff (measurableSet_Icc.prod hbox_meas)).mpr
          (integrableOn_const (hs := hprod_fin))
      have hmeas_c : Measurable (fun p : ℝ × (Fin n → ℝ) => φ (Fin.cons p.1 p.2)) := by
        have : (fun p : ℝ × (Fin n → ℝ) => φ (Fin.cons p.1 p.2)) = φ ∘ e.symm := by
          funext p; exact congrArg φ (hcons p.1 p.2).symm
        rw [this]; exact hφm.comp e.symm.measurable
      refine Integrable.mono' hdom hmeas_c.aestronglyMeasurable ?_
      refine Eventually.of_forall fun p => ?_
      rw [Real.norm_of_nonneg (hφnn _)]
      by_cases hp : p ∈ Icc (-B) B ×ˢ Set.pi univ (fun _ => Icc (-B) B)
      · rw [indicator_of_mem hp]; exact hφle _
      · rw [indicator_of_notMem hp]
        have hnc : Fin.cons p.1 p.2 ∉ Set.pi univ (fun _ => Icc (-B) B) := by
          intro hc; apply hp
          exact ⟨by simpa using hc 0 (mem_univ 0), fun j _ => by simpa using hc j.succ (mem_univ _)⟩
        rw [hφs _ hnc]
    have hf_prod_int := hbox_int f hf_m hf_nn hf_le hf_s
    have hg_prod_int := hbox_int g hg_m hg_nn hg_le hg_s
    have hh_prod_int := hbox_int h hh_m hh_nn hh_le hh_s
    set F := fun t : ℝ => ∫ x' : Fin n → ℝ, f (Fin.cons t x')
    set G := fun s : ℝ => ∫ y' : Fin n → ℝ, g (Fin.cons s y')
    set H := fun u : ℝ => ∫ z' : Fin n → ℝ, h (Fin.cons u z')
    have hM_bound : ∀ (φ : (Fin (n + 1) → ℝ) → ℝ), Measurable φ → (∀ x, 0 ≤ φ x) →
        (∀ x, φ x ≤ M) → (∀ x, x ∉ Set.pi univ (fun _ => Icc (-B) B) → φ x = 0) →
        ∀ t, ∫ x' : Fin n → ℝ, φ (Fin.cons t x') ≤ M * (2 * B) ^ n := by
      intro φ hφm hφnn hφle hφs t
      have hsub_le : ∀ x', φ (Fin.cons t x') ≤
          (Set.pi univ (fun _ : Fin n => Icc (-B) B)).indicator (fun _ => M) x' := by
        intro x'
        by_cases hx' : x' ∈ Set.pi univ (fun _ => Icc (-B) B)
        · rw [indicator_of_mem hx']; exact hφle _
        · rw [indicator_of_notMem hx']
          have hnc : Fin.cons t x' ∉ Set.pi univ (fun _ => Icc (-B) B) := by
            intro hc; apply hx'; intro j _; simpa using hc j.succ (mem_univ _)
          rw [hφs _ hnc]
      have hint_ind : Integrable
          ((Set.pi univ (fun _ : Fin n => Icc (-B) B)).indicator (fun _ => M)) volume :=
        (integrable_indicator_iff hbox_meas).mpr (integrableOn_const (hs := hbox_fin.ne))
      have hmeas_sl : Measurable (fun x' : Fin n → ℝ => φ (Fin.cons t x')) := by
        have : (fun x' : Fin n → ℝ => φ (Fin.cons t x')) =
            (φ ∘ e.symm) ∘ (fun x' => (t, x')) := by
          funext x'; exact congrArg φ (hcons t x').symm
        rw [this]; exact (hφm.comp e.symm.measurable).comp measurable_prodMk_left
      have hint_slice : Integrable (fun x' => φ (Fin.cons t x')) volume :=
        hint_ind.mono' hmeas_sl.aestronglyMeasurable
          (Eventually.of_forall fun x' => by rw [Real.norm_of_nonneg (hφnn _)]; exact hsub_le x')
      calc ∫ x', φ (Fin.cons t x')
          ≤ ∫ x', (Set.pi univ (fun _ : Fin n => Icc (-B) B)).indicator (fun _ => M) x' :=
            integral_mono hint_slice hint_ind hsub_le
        _ = (volume (Set.pi univ (fun _ : Fin n => Icc (-B) B))).toReal * M := by
            rw [integral_indicator hbox_meas, setIntegral_const, smul_eq_mul, Measure.real]
        _ = M * (2 * B) ^ n := by
            rw [volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul,
              ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 2 * B)]
            ring
    have hsupp_slice : ∀ (φ : (Fin (n + 1) → ℝ) → ℝ),
        (∀ x, x ∉ Set.pi univ (fun _ => Icc (-B) B) → φ x = 0) →
        ∀ t, t ∉ Icc (-B) B → ∫ x' : Fin n → ℝ, φ (Fin.cons t x') = 0 := by
      intro φ hφs t ht
      have h0 : ∀ x' : Fin n → ℝ, φ (Fin.cons t x') = 0 := fun x' =>
        hφs _ fun hc => ht (by simpa using hc 0 (mem_univ 0))
      simp [h0]
    have hF_m : Measurable F := by
      have : F = fun t => ∫ x', (f ∘ e.symm) (t, x') := by
        funext t
        exact integral_congr_ae (Eventually.of_forall fun x' => congrArg f (hcons t x').symm)
      rw [this]
      exact (hf_m.comp e.symm.measurable).stronglyMeasurable.integral_prod_right'.measurable
    have hG_m : Measurable G := by
      have : G = fun s => ∫ y', (g ∘ e.symm) (s, y') := by
        funext s
        exact integral_congr_ae (Eventually.of_forall fun y' => congrArg g (hcons s y').symm)
      rw [this]
      exact (hg_m.comp e.symm.measurable).stronglyMeasurable.integral_prod_right'.measurable
    have hcond1 : ∀ t s, F t ^ lam * G s ^ (1 - lam) ≤ H (lam * t + (1 - lam) * s) := by
      intro t s
      have hm_sl : ∀ (φ : (Fin (n + 1) → ℝ) → ℝ), Measurable φ →
          ∀ r, Measurable (fun x' : Fin n → ℝ => φ (Fin.cons r x')) := by
        intro φ hφm r
        have : (fun x' : Fin n → ℝ => φ (Fin.cons r x')) =
            (φ ∘ e.symm) ∘ (fun x' => (r, x')) := by
          funext x'; exact congrArg φ (hcons r x').symm
        rw [this]; exact (hφm.comp e.symm.measurable).comp measurable_prodMk_left
      refine ih hlam0 hlam1 hB hM (hm_sl f hf_m t) (hm_sl g hg_m s)
        (hm_sl h hh_m (lam * t + (1 - lam) * s))
        (fun x' => hf_nn _) (fun y' => hg_nn _) (fun z' => hh_nn _)
        (fun x' => hf_le _) (fun y' => hg_le _) (fun z' => hh_le _)
        (fun x' hx' => hf_s _ fun hc => hx' fun j _ => by simpa using hc j.succ (mem_univ _))
        (fun y' hy' => hg_s _ fun hc => hy' fun j _ => by simpa using hc j.succ (mem_univ _))
        (fun z' hz' => hh_s _ fun hc => hz' fun j _ => by simpa using hc j.succ (mem_univ _))
        (fun x' y' => ?_)
      rw [← hlin]
      exact hcond (Fin.cons t x') (Fin.cons s y')
    have h1d := prekopa_leindler_1d hlam0 hlam1 hB hF_m hG_m
      (fun t => integral_nonneg fun x' => hf_nn _)
      (fun s => integral_nonneg fun y' => hg_nn _)
      (fun u => integral_nonneg fun z' => hh_nn _)
      ⟨M * (2 * B) ^ n, hM_bound f hf_m hf_nn hf_le hf_s⟩
      ⟨M * (2 * B) ^ n, hM_bound g hg_m hg_nn hg_le hg_s⟩
      (hsupp_slice f hf_s) (hsupp_slice g hg_s)
      hh_prod_int.integral_prod_left hcond1
    have hIf : ∫ x, f x = ∫ t, F t := by
      rw [← he_symm_mp.integral_comp' (g := f)]
      have hcon : (fun p : ℝ × (Fin n → ℝ) => f (e.symm p)) =
          fun p => f (Fin.cons p.1 p.2) := by
        funext p; exact congrArg f (hcons p.1 p.2)
      rw [hcon, integral_prod _ hf_prod_int]
    have hIg : ∫ y, g y = ∫ s, G s := by
      rw [← he_symm_mp.integral_comp' (g := g)]
      have hcon : (fun p : ℝ × (Fin n → ℝ) => g (e.symm p)) =
          fun p => g (Fin.cons p.1 p.2) := by
        funext p; exact congrArg g (hcons p.1 p.2)
      rw [hcon, integral_prod _ hg_prod_int]
    have hIh : ∫ z, h z = ∫ u, H u := by
      rw [← he_symm_mp.integral_comp' (g := h)]
      have hcon : (fun p : ℝ × (Fin n → ℝ) => h (e.symm p)) =
          fun p => h (Fin.cons p.1 p.2) := by
        funext p; exact congrArg h (hcons p.1 p.2)
      rw [hcon, integral_prod _ hh_prod_int]
    rw [hIf, hIg, hIh]
    exact h1d

private lemma brunn_minkowski_pi {ι : Type*} [Fintype ι] {lam B : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hB : 0 < B)
    {A Bset D : Set (ι → ℝ)}
    (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet Bset) (hD_meas : MeasurableSet D)
    (hA_sub : A ⊆ Set.pi univ (fun _ => Icc (-B) B))
    (hB_sub : Bset ⊆ Set.pi univ (fun _ => Icc (-B) B))
    (hD_sub : D ⊆ Set.pi univ (fun _ => Icc (-B) B))
    (hcond : ∀ x ∈ A, ∀ y ∈ Bset, lam • x + (1 - lam) • y ∈ D) :
    volume.real A ^ lam * volume.real Bset ^ (1 - lam) ≤ volume.real D := by
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let e : (Fin (Fintype.card ι) → ℝ) ≃ᵐ (ι → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) σ
  have he_mp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) σ
  set A' := e ⁻¹' A
  set B' := e ⁻¹' Bset
  set D' := e ⁻¹' D
  have hA'_meas : MeasurableSet A' := hA_meas.preimage e.measurable
  have hB'_meas : MeasurableSet B' := hB_meas.preimage e.measurable
  have hD'_meas : MeasurableSet D' := hD_meas.preimage e.measurable
  have he_lin : ∀ x y : Fin (Fintype.card ι) → ℝ,
      e (lam • x + (1 - lam) • y) = lam • e x + (1 - lam) • e y := by
    intro x y; ext i
    simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, Pi.add_apply, Pi.smul_apply]
  have hsub' : ∀ (S : Set (ι → ℝ)), S ⊆ Set.pi univ (fun _ => Icc (-B) B) →
      e ⁻¹' S ⊆ Set.pi univ (fun _ => Icc (-B) B) := by
    intro S hS x hx k _
    have := hS hx (σ k) (mem_univ _)
    simpa [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply] using this
  have hPL := prekopa_leindler_fin (Fintype.card ι) hlam0 hlam1 hB zero_le_one
    (measurable_const.indicator hA'_meas)
    (measurable_const.indicator hB'_meas)
    (measurable_const.indicator hD'_meas)
    (fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
    (fun y => indicator_nonneg (fun _ _ => zero_le_one) y)
    (fun z => indicator_nonneg (fun _ _ => zero_le_one) z)
    (fun x => indicator_le_self' (fun _ _ => zero_le_one) x)
    (fun y => indicator_le_self' (fun _ _ => zero_le_one) y)
    (fun z => indicator_le_self' (fun _ _ => zero_le_one) z)
    (fun x hx => indicator_of_notMem (fun h => hx (hsub' A hA_sub h)) _)
    (fun y hy => indicator_of_notMem (fun h => hy (hsub' Bset hB_sub h)) _)
    (fun z hz => indicator_of_notMem (fun h => hz (hsub' D hD_sub h)) _)
    (fun x y => by
      by_cases hx : x ∈ A'
      · by_cases hy : y ∈ B'
        · have hmem : lam • x + (1 - lam) • y ∈ D' := by
            show e (lam • x + (1 - lam) • y) ∈ D
            rw [he_lin]; exact hcond (e x) hx (e y) hy
          simp [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hmem]
        · rw [indicator_of_notMem hy, Real.zero_rpow (sub_pos.mpr hlam1).ne', mul_zero]
          exact indicator_nonneg (fun _ _ => zero_le_one) _
      · rw [indicator_of_notMem hx, Real.zero_rpow hlam0.ne', zero_mul]
        exact indicator_nonneg (fun _ _ => zero_le_one) _)
  have hint_eq : ∀ (S : Set (ι → ℝ)), MeasurableSet S →
      ∫ x, (e ⁻¹' S).indicator (fun _ => (1 : ℝ)) x = volume.real S := by
    intro S hSm
    rw [integral_indicator (hSm.preimage e.measurable), setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.real, he_mp.measure_preimage hSm.nullMeasurableSet]
  rw [hint_eq A hA_meas, hint_eq Bset hB_meas, hint_eq D hD_meas] at hPL
  exact hPL

open Real

lemma dt_comm (x y : Point d) : dot x y = dot y x := by simp [dot, mul_comm]
lemma dt_add (x y z : Point d) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]
lemma dt_sub (x y z : Point d) : dot (x - y) z = dot x z - dot y z := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]
lemma dt_mul (a : ℝ) (x y : Point d) : dot (a • x) y = a * dot x y := by
  simp [dot, mul_assoc, Finset.mul_sum]
lemma dt_addr (x y z : Point d) : dot x (y + z) = dot x y + dot x z := by
  rw [dt_comm, dt_add, dt_comm y, dt_comm z]
lemma dt_subr (x y z : Point d) : dot x (y - z) = dot x y - dot x z := by
  rw [dt_comm, dt_sub, dt_comm y, dt_comm z]
lemma dt_mulr (a : ℝ) (x y : Point d) : dot x (a • y) = a * dot x y := by
  rw [dt_comm, dt_mul, dt_comm]
lemma dt_nn (x : Point d) : 0 ≤ dot x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _
lemma dt_CS (x y : Point d) : dot x y ^ 2 ≤ dot x x * dot y y := by
  simpa only [dot, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
lemma tm_sq (x : Point d) : timeCoord x ^ 2 = 1 + dot x x :=
  Real.sq_sqrt (by linarith [dt_nn x])
lemma tm_pos (x : Point d) : 0 < timeCoord x :=
  Real.sqrt_pos.2 (by linarith [dt_nn x])
lemma tm_one (x : Point d) : 1 ≤ timeCoord x := by nlinarith [tm_sq x, dt_nn x, tm_pos x]
lemma sep (x y : Point d) : 1 ≤ timeCoord x * timeCoord y - dot x y := by
  have h := dt_nn (x - y)
  rw [dt_sub, dt_subr, dt_subr, dt_comm y] at h
  have hs : (1 + dot x y) ^ 2 ≤ (timeCoord x * timeCoord y) ^ 2 := by
    rw [mul_pow, tm_sq, tm_sq]
    nlinarith [dt_CS x y]
  nlinarith only [hs, mul_pos (tm_pos x) (tm_pos y), sq_nonneg (1 + dot x y - timeCoord x * timeCoord y)]

lemma dist_nn (x y : Point d) : 0 ≤ hyperDist x y := arcosh_nonneg (sep x y)
lemma dist_cosh (x y : Point d) : cosh (hyperDist x y) = timeCoord x * timeCoord y - dot x y :=
  cosh_arcosh (sep x y)
lemma dist_cosh0 (y : Point d) : cosh (hyperDist 0 y) = timeCoord y := by
  rw [dist_cosh]
  simp [timeCoord, dot]
lemma le_cosh_dist {x y : Point d} {r : ℝ} (hr : 0 ≤ r) :
    hyperDist x y ≤ r ↔ cosh (hyperDist x y) ≤ cosh r := by
  rw [Real.cosh_le_cosh, abs_of_nonneg hr, abs_of_nonneg (dist_nn _ _)]
lemma zeta_ge {r : ℝ} (hr : 0 < r) : r ≤ curvatureFactor r := by
  have hs := Real.sinh_pos_iff.mpr hr
  have hc := Real.cosh_pos r
  unfold curvatureFactor
  rw [Real.tanh_eq_sinh_div_cosh, div_div_eq_mul_div, le_div_iff₀ hs]
  exact mul_le_mul_of_nonneg_left (by nlinarith [Real.cosh_sq_sub_sinh_sq r]) hr.le

def gt (x g : Point d) : ℝ := dot x g / timeCoord x
def gn (x g : Point d) : ℝ := dot g g - gt x g ^ 2
def pairing (x g y : Point d) : ℝ := dot g y - gt x g * timeCoord y
lemma gt_eq (x g : Point d) : gt x g * timeCoord x = dot x g :=
  div_mul_cancel₀ _ (tm_pos x).ne'

def den (x g : Point d) (s : ℝ) := Real.sqrt (1 - s^2 * gn x g)
def step (x g : Point d) (s : ℝ) : Point d := (den x g s)⁻¹ • (x + s • g)
lemma den_sq {x g : Point d} {s : ℝ} (h : 0 < 1 - s^2 * gn x g) :
    den x g s ^ 2 = 1 - s^2 * gn x g := Real.sq_sqrt h.le
lemma step_tm {x g : Point d} {s : ℝ} (h : 0 < 1 - s^2 * gn x g)
    (ht : 0 < timeCoord x + s * gt x g) :
    timeCoord (step x g s) = (den x g s)⁻¹ * (timeCoord x + s * gt x g) := by
  have hp : 0 < den x g s := Real.sqrt_pos.2 h
  have hs : (timeCoord x + s * gt x g)^2 =
      den x g s ^ 2 + dot (x + s • g) (x + s • g) := by
    rw [den_sq h, dt_add, dt_mul, dt_addr, dt_addr, dt_mulr, dt_mulr, dt_comm g x, ← gt_eq x g]
    unfold gn
    nlinarith only [tm_sq x]
  have he : timeCoord (step x g s) ^ 2 = ((den x g s)⁻¹ * (timeCoord x + s * gt x g)) ^ 2 := by
    rw [tm_sq, mul_pow, hs, inv_pow]
    unfold step
    rw [dt_mul, dt_mulr, ← mul_assoc, ← sq, inv_pow, mul_add, inv_mul_cancel₀ (by positivity)]
  exact (sq_eq_sq₀ (tm_pos _).le (by positivity)).mp he

lemma step_dist {x g y : Point d} {s : ℝ} (h : 0 < 1 - s^2 * gn x g)
    (ht : 0 < timeCoord x + s * gt x g) :
    cosh (hyperDist (step x g s) y) = (cosh (hyperDist x y) - s * pairing x g y) / den x g s := by
  rw [dist_cosh, dist_cosh, step_tm h ht]
  unfold step pairing
  rw [dt_mul, dt_add, dt_mul, div_eq_mul_inv]
  ring

lemma step_future {x g : Point d} {s : ℝ} (h : 0 < 1 - s^2 * gn x g) :
    0 < timeCoord x + s * gt x g := by
  have ha : gt x g ^ 2 ≤ dot x x * gn x g := by
    have cs := dt_CS x g
    rw [← gt_eq x g, mul_pow, tm_sq] at cs
    unfold gn
    linarith
  have hb : (s * gt x g)^2 < timeCoord x ^ 2 := by
    rw [mul_pow, tm_sq]
    nlinarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg s), mul_nonneg (dt_nn x) h.le]
  nlinarith only [tm_pos x, hb]
lemma grad_bound {x g : Point d} {f : Point d → ℝ}
    (hl : ∀ y, |f x - f y| ≤ hyperDist x y) (hg : IsSubgradient f x g) :
    gn x g ≤ 1 := by
  by_contra! hn
  let b := √(gn x g)
  have hb : b ^ 2 = gn x g := Real.sq_sqrt (by linarith)
  have hb1 : 1 < b := by nlinarith [show 0 ≤ b from Real.sqrt_nonneg _]
  let s := (2 * b)⁻¹
  have hs : s * b = 1 / 2 := by unfold s; field_simp
  have hs2 : s^2 * gn x g = 1 / 4 := by rw [← hb, ← mul_pow, hs]; norm_num
  have h : 0 < 1 - s^2 * gn x g := by linarith
  have ht := step_future h
  let y := step x g s
  have hd : 0 < den x g s := Real.sqrt_pos.2 h
  have hd2 : den x g s ^ 2 = 3 / 4 := by rw [den_sq h, hs2]; norm_num
  have hc : cosh (hyperDist x y) = (den x g s)⁻¹ := by
    rw [dist_cosh, dt_comm, mul_comm (timeCoord x), ← dist_cosh, step_dist h ht, dist_cosh]
    rw [← sq, tm_sq]
    unfold pairing
    rw [gt_eq, dt_comm g x]
    ring
  have hsin : sinh (hyperDist x y) = (1 / 2) / den x g s := by
    have he : sinh (hyperDist x y) ^ 2 = ((1 / 2) / den x g s) ^ 2 := by
      rw [Real.sinh_sq, hc, div_pow, inv_pow, hd2]
      norm_num
    exact (sq_eq_sq₀ (Real.sinh_nonneg_iff.mpr (dist_nn x y)) (by positivity)).mp he
  have hD : 0 < hyperDist x y := Real.sinh_pos_iff.mp (hsin.symm ▸ by positivity)
  have hp : pairing x g y = b * sinh (hyperDist x y) := by
    unfold pairing y
    rw [step_tm h ht, step, dt_mulr, dt_addr, dt_mulr, dt_comm g x, ← gt_eq x g]
    change _ = b * sinh (hyperDist x y)
    rw [hsin]
    have hgg : dot g g = b^2 + gt x g ^ 2 := by unfold gn at hb; linarith
    rw [hgg]
    field_simp
    linear_combination 2 * b * hs
  have he : logPairing x g y = hyperDist x y * b := by
    change hyperDist x y / sinh (hyperDist x y) * pairing x g y = _
    rw [hp]
    have hsp := Real.sinh_pos_iff.mpr hD
    field_simp
  have hh := hg y
  rw [he] at hh
  nlinarith [neg_le_abs (f x - f y), hl y]

lemma progress {x g y : Point d} {r ε : ℝ} (hr : 1 ≤ r) (he : 0 < ε) (he' : ε ≤ 1/2)
    {f : Point d → ℝ} (hl : ∀ z, |f x - f z| ≤ hyperDist x z) (hg : IsSubgradient f x g)
    (hxy : hyperDist x y ≤ r) (hbad : ε * r < f x - f y) :
    cosh (hyperDist (step x g (-(ε/4))) y) ≤ Real.exp (-(ε^2 / 16)) * cosh (hyperDist x y) := by
  have hr0 : 0 < r := by linarith
  have hD : 0 < hyperDist x y := lt_of_lt_of_le ((mul_pos he hr0).trans hbad)
    ((le_abs_self _).trans (hl y))
  have hS := Real.sinh_pos_iff.mpr hD
  have hC := Real.cosh_pos (hyperDist x y)
  have hcs : cosh (hyperDist x y) ≤ 1 + sinh (hyperDist x y) := by
    nlinarith [cosh_sq_sub_sinh_sq (hyperDist x y)]
  have haux : hyperDist x y * cosh (hyperDist x y) ≤ 2 * r * sinh (hyperDist x y) := by
    nlinarith only [mul_le_mul_of_nonneg_left hcs hD.le, Real.self_le_sinh_iff.mpr hD.le,
      mul_le_mul_of_nonneg_right hxy hS.le, mul_le_mul_of_nonneg_right hr hS.le]
  have hpair : pairing x g y ≤ -(ε/2) * cosh (hyperDist x y) := by
    have hg' : hyperDist x y / sinh (hyperDist x y) * pairing x g y < -(ε*r) := by
      have hh := hg y
      change f x + hyperDist x y / sinh (hyperDist x y) * pairing x g y ≤ f y at hh
      linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ hS] at hg'
    apply le_of_mul_le_mul_left _ hD
    nlinarith only [hg', mul_le_mul_of_nonneg_left haux he.le]
  have hs : 0 < 1 - ε^2 / 16 := by nlinarith
  have hh : 1 - ε^2 / 16 ≤ 1 - (-(ε/4))^2 * gn x g := by
    nlinarith only [mul_le_mul_of_nonneg_left (grad_bound hl hg) (sq_nonneg ε)]
  have hd : 0 < den x g (-(ε/4)) := Real.sqrt_pos.mpr (hs.trans_le hh)
  have hd' : 1 - ε^2/16 ≤ den x g (-(ε/4)) := by
    nlinarith only [den_sq (hs.trans_le hh), hh, hd, hs, mul_nonneg hs.le (sq_nonneg ε)]
  rw [step_dist (hs.trans_le hh) (step_future (hs.trans_le hh)), div_le_iff₀ hd]
  calc
    _ ≤ (1 - ε^2/16) * cosh (hyperDist x y) * (1 - ε^2/16) := by
      nlinarith only [mul_le_mul_of_nonneg_left hpair he.le, mul_nonneg (sq_nonneg (ε^2)) hC.le]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(ε^2 / 16))]) hC.le)
      hd' hs.le (by positivity)

def descent (ε : ℝ) (l : List (Reply d)) : Point d :=
  l.foldl (fun _ p => step p.1 p.2.2 (-(ε/4))) 0

theorem descent_queries (d : ℕ) (r ε : ℝ) (hr : 1 ≤ r) (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ N : ℕ, (N : ℝ) ≤ 20 * r / ε ^ 2 ∧ SolvesWithin d r ε N := by
  let N := ⌊16 * r / ε ^ 2⌋₊ + 1
  have hr0 : 0 < r := by linarith
  have he2 : 0 < ε ^ 2 := by positivity
  have hN : (N : ℝ) ≤ 20 * r / ε ^ 2 := by
    unfold N
    push_cast
    refine (add_le_add_left (Nat.floor_le (show 0 ≤ 16*r / ε^2 by positivity)) _).trans ?_
    field_simp
    nlinarith
  refine ⟨N, hN, descent ε, ?_⟩
  intro f y o hf ho
  by_contra! bad
  let X := fun k => descent ε (history (d := d) (descent ε) f o k)
  have hp : ∀ k ≤ N, cosh (hyperDist (X k) y) ≤ exp (r - (k : ℝ) * (ε^2/16)) ∧ hyperDist (X k) y ≤ r := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : hyperDist (X 0) y ≤ r := hf.1
      refine ⟨?_, h0⟩
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      refine ((le_cosh_dist hr0.le).mp h0).trans ?_
      linarith [cosh_add_sinh r, Real.sinh_nonneg_iff.mpr hr0.le]
    | succ k ih =>
      intro hk
      obtain ⟨ha,hb⟩ := ih (by omega)
      have hstep : X (k+1) = step (X k) (o (X k)) (-(ε/4)) := by
        simp [X, history, descent, List.foldl_append]
      have hpr := progress hr he he' (hf.2.2.1 (X k)) (ho (X k)) hb (bad k (by omega))
      rw [hstep]
      constructor
      · refine hpr.trans ((mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans ?_)
        rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_succ]
        linarith
      · apply (le_cosh_dist hr0.le).mpr
        refine hpr.trans ((mul_le_of_le_one_left (cosh_pos _).le ?_).trans
          ((le_cosh_dist hr0.le).mp hb))
        rw [Real.exp_le_one_iff]
        nlinarith [sq_nonneg ε]
  have hlarge : 16 * r / ε^2 < (N : ℝ) := by
    unfold N
    push_cast
    exact Nat.lt_floor_add_one _
  rw [div_lt_iff₀ he2] at hlarge
  have hh := (hp N le_rfl).1
  have : exp (r - (N : ℝ) * (ε ^ 2 / 16)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith [Real.one_le_cosh (hyperDist (X N) y)]

open Real

private lemma tail_bound {a t v w p : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hv : 0 < v) (hw : v / 2 ≤ w) (hp : 0 ≤ p)
    (hm : w ^ (t/(t+a)) * p ^ (1 - t/(t+a)) ≤ v / 8) :
    p ≤ v / 8 * exp (-(a⁻¹) * t) := by
  by_cases h : p = 0
  · rw [h]; positivity
  have hp' := lt_of_le_of_ne hp (Ne.symm h)
  have hw' : 0 < w := by linarith
  have hb : 0 < v / 8 := by positivity
  have hwlog : log (v/8) + 1 ≤ log w := by
    rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log hb, Real.exp_log hw']
    nlinarith [Real.exp_one_lt_d9]
  have hm' := Real.log_le_log (by positivity) hm
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hw', Real.log_rpow hp'] at hm'
  have hlin : t * log w + a * log p ≤ (t + a) * log (v/8) := by
    field_simp at hm'
    linarith
  rw [← Real.log_le_log_iff hp' (by positivity), Real.log_mul hb.ne' (by positivity), Real.log_exp]
  field_simp
  nlinarith only [hlin, mul_le_mul_of_nonneg_left hwlog ht.le]

private lemma ample_side {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hint : Integrable f μ) (hzero : ∫ x, f x ∂μ = 0)
    (hlog : ∀ a t : ℝ, 0 < a → 0 < t →
      (μ.real {x | -a ≤ f x}) ^ (t/(t+a)) * (μ.real {x | t ≤ f x}) ^ (1-t/(t+a)) ≤
        μ.real {x | 0 ≤ f x}) :
    μ.real Set.univ / 8 ≤ μ.real {x | 0 ≤ f x} := by
  let v := μ.real Set.univ
  let m := ∫ x, max (-f x) 0 ∂μ
  have hn : (0 : α → ℝ) ≤ᵐ[μ] (fun x => max (-f x) 0) :=
    Eventually.of_forall fun x => le_max_right _ _
  have hi : Integrable (fun x => max (-f x) 0) μ := hint.neg.pos_part
  have hpos : (∫ x, max (f x) 0 ∂μ) = m := by
    have he : (fun x => max (f x) 0 - max (-f x) 0) = f := by
      funext x
      rcases le_total 0 (f x) with h|h <;> simp [h]
    have h := integral_sub hint.pos_part hi
    rw [he, hzero] at h
    exact sub_eq_zero.mp h.symm
  by_contra! bad
  have hv : 0 < v := by
    have hb : 0 ≤ μ.real {x | 0 ≤ f x} := measureReal_nonneg
    unfold v
    linarith
  have hm : 0 < m := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
    intro hz
    have he := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz.symm
    have hh : μ.real {x | 0 ≤ f x} = v := by
      apply measureReal_congr
      filter_upwards [he] with x hx
      change max (-f x) 0 = 0 at hx
      change (0 ≤ f x) = True
      apply eq_true
      linarith [le_max_left (-f x) 0]
    change μ.real _ < v / 8 at bad
    linarith
  let a := 2*m/v
  have ha : 0 < a := by unfold a; positivity
  have hav : a * v = 2*m := div_mul_cancel₀ _ hv.ne'
  have hw : v / 2 ≤ μ.real {x | -a ≤ f x} := by
    have hc : (Set.univ : Set α) ⊆ {x | -a ≤ f x} ∪ {x | a ≤ max (-f x) 0} := by
      intro x _
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      exact or_iff_not_imp_left.mpr fun h => le_trans (by linarith) (le_max_left _ _)
    have hu := (measureReal_mono (μ := μ) hc).trans (measureReal_union_le _ _)
    have hmk := mul_meas_ge_le_integral_of_nonneg hn hi a
    change a * _ ≤ m at hmk
    change v ≤ _ at hu
    apply le_of_mul_le_mul_left _ ha
    nlinarith only [hmk, hav, mul_le_mul_of_nonneg_left hu ha.le]
  have hai : -(a⁻¹) < 0 := by simp [ha]
  have hb : m ≤ ∫ t in Ioi (0 : ℝ), v / 8 * exp (-(a⁻¹) * t) := by
    rw [← hpos, hint.pos_part.integral_eq_integral_meas_le
      (Eventually.of_forall fun x => le_max_right _ _)]
    apply integral_mono_of_nonneg (Eventually.of_forall fun t => measureReal_nonneg)
      ((integrableOn_exp_mul_Ioi hai 0).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    change μ.real {x | t ≤ max (f x) 0} ≤ _
    simp only [le_max_iff, not_le.mpr ht, or_false]
    exact tail_bound ha ht hv hw measureReal_nonneg ((hlog a t ha ht).trans bad.le)
  rw [integral_const_mul, integral_exp_mul_Ioi hai, mul_zero, Real.exp_zero, neg_div_neg_eq,
    div_inv_eq_mul] at hb
  nlinarith only [hm, hb, hav]

def KB (d : ℕ) := {z : Point d | dot z z < 1}
lemma kb_coord {z : Point d} (hz : z ∈ KB d) (i : Fin d) : |z i| ≤ 1 := by
  have hi : z i * z i ≤ dot z z := Finset.single_le_sum (f := fun i => z i * z i)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  change dot z z < 1 at hz
  rw [abs_le]
  constructor <;> nlinarith
lemma kb_box : KB d ⊆ Icc (fun _ => -1) (fun _ => 1) :=
  fun _ hz => ⟨fun i => (abs_le.mp (kb_coord hz i)).1, fun i => (abs_le.mp (kb_coord hz i)).2⟩
lemma kb_finite {K : Set (Point d)} (h : K ⊆ KB d) : volume K ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono (h.trans kb_box)) isCompact_Icc.measure_lt_top).ne

def ctr (K : Set (Point d)) : Point d :=
  fun i => (volume.real K)⁻¹ * ∫ z in K, z i

lemma dt_cont (g : Point d) : Continuous (fun z => dot g z) := by unfold dot; fun_prop

lemma deep {K : Set (Point d)} (hm : MeasurableSet K) (hb : K ⊆ KB d)
    (hc : Convex ℝ K) (g : Point d) :
    volume.real K / 8 ≤ volume.real ({z | dot g (ctr K) ≤ dot g z} ∩ K) := by
  let μ := (volume : Measure (Point d)).restrict K
  have : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (kb_finite hb)⟩
  have hu : μ.real Set.univ = volume.real K := measureReal_restrict_apply_univ _
  by_cases hv : volume.real K = 0
  · rw [hv, zero_div]; exact measureReal_nonneg
  have hint : ∀ f : Point d → ℝ, Continuous f → Integrable f μ :=
    fun _ hf => hf.integrableOn_Icc.mono_set (hb.trans kb_box)
  let f := fun z => dot g z - dot g (ctr K)
  have hf : Continuous f := (dt_cont g).sub continuous_const
  have hz : ∫ z, f z ∂μ = 0 := by
    unfold f
    rw [integral_sub (hint _ (dt_cont g)) (integrable_const _), integral_const, hu, smul_eq_mul]
    unfold dot ctr
    rw [integral_finsetSum _ (fun i _ => hint _ (by fun_prop)), Finset.mul_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    change g i * (∫ z in K, z i) = _
    field_simp
  have hlog : ∀ a t : ℝ, 0 < a → 0 < t →
      (μ.real {z | -a ≤ f z}) ^ (t/(t+a)) * (μ.real {z | t ≤ f z}) ^ (1-t/(t+a)) ≤
        μ.real {z | 0 ≤ f z} := by
    intro a t ha ht
    let U := fun r => {z | r ≤ f z} ∩ K
    have hMeas : ∀ r, MeasurableSet {z | r ≤ f z} :=
      fun _ => measurableSet_le measurable_const hf.measurable
    have hsub : ∀ r, U r ⊆ Set.pi Set.univ (fun _ => Icc (-1 : ℝ) 1) :=
      fun _ z hz i _ => abs_le.mp (kb_coord (hb hz.2) i)
    have hlt : t/(t+a) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    unfold μ
    rw [measureReal_restrict_apply (hMeas _), measureReal_restrict_apply (hMeas _),
      measureReal_restrict_apply (hMeas _)]
    apply brunn_minkowski_pi (by positivity) hlt zero_lt_one
      ((hMeas _).inter hm) ((hMeas _).inter hm) ((hMeas _).inter hm)
      (hsub _) (hsub _) (hsub _)
    intro x hx y hy
    refine ⟨?_, hc hx.2 hy.2 (by positivity) (sub_nonneg.mpr hlt.le) (by ring)⟩
    have hx' : -a ≤ dot g x - dot g (ctr K) := hx.1
    have hy' : t ≤ dot g y - dot g (ctr K) := hy.1
    change 0 ≤ dot g _ - _
    rw [dt_addr, dt_mulr, dt_mulr]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hx' ht.le, mul_le_mul_of_nonneg_left hy' ha.le]
  have HH := ample_side μ (hint _ hf) hz hlog
  rw [hu, show {z | 0 ≤ f z} = {z | dot g (ctr K) ≤ dot g z} by ext; simp [f],
      show μ = volume.restrict K from rfl,
      measureReal_restrict_apply (measurableSet_le measurable_const (dt_cont g).measurable)] at HH
  exact HH

lemma ctr_ok {K : Set (Point d)} (hm : MeasurableSet K) (hb : K ⊆ KB d)
    (hc : Convex ℝ K) (hv : 0 < volume.real K) : ctr K ∈ KB d := by
  have hd := deep hm hb hc (ctr K)
  obtain ⟨z,hz,hk⟩ : ({z | dot (ctr K) (ctr K) ≤ dot (ctr K) z} ∩ K).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h] at hd
    simp at hd
    linarith
  have hx := dt_nn (ctr K - z)
  rw [dt_sub, dt_subr, dt_subr, dt_comm z] at hx
  change dot (ctr K) (ctr K) ≤ dot (ctr K) z at hz
  have hzz : dot z z < 1 := hb hk
  change dot (ctr K) (ctr K) < 1
  linarith

def liftK (z : Point d) : Point d := (√(1 - dot z z))⁻¹ • z

lemma lift_tm {z : Point d} (hz : z ∈ KB d) :
    timeCoord (liftK z) = (√(1 - dot z z))⁻¹ := by
  have h : 0 < 1 - dot z z := sub_pos.mpr hz
  apply (sq_eq_sq₀ (tm_pos _).le (by positivity)).mp
  rw [tm_sq, liftK, dt_mul, dt_mulr, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt h.le]
  field_simp
  ring
lemma lift_eq {z : Point d} (hz : z ∈ KB d) : liftK z = timeCoord (liftK z) • z := by
  rw [lift_tm hz]; rfl
lemma strict_cut {x z : Point d} (hx : x ∈ KB d) (hz : z ∈ KB d)
    {g : Point d} {f : Point d → ℝ} (hg : IsSubgradient f (liftK x) g)
    (hlt : f (liftK z) < f (liftK x)) :
    dot g z < dot g x := by
  have hl := hg (liftK z)
  have hneg : logPairing (liftK x) g (liftK z) < 0 := by linarith
  unfold logPairing at hneg
  have hp : 0 ≤ hyperDist (liftK x) (liftK z) / sinh (hyperDist (liftK x) (liftK z)) :=
    div_nonneg (dist_nn _ _) (Real.sinh_nonneg_iff.mpr (dist_nn _ _))
  have hs := neg_of_mul_neg_right hneg hp
  have hj : dot (liftK x) g / timeCoord (liftK x) = dot g x := by
    rw [div_eq_iff (tm_pos _).ne', dt_comm g x, mul_comm]
    exact congrArg (fun v => dot v g) (lift_eq hx) |>.trans (dt_mul _ _ _)
  have hk : dot g (liftK z) = timeCoord (liftK z) * dot g z :=
    (congrArg (dot g) (lift_eq hz)).trans (dt_mulr _ _ _)
  rw [hj, hk] at hs
  apply lt_of_mul_lt_mul_left _ (tm_pos (liftK z)).le
  linarith

lemma dt_avg {x y : Point d} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1) :
    dot (a • x + b • y) (a • x + b • y) ≤ a * dot x x + b * dot y y := by
  have h := dt_nn (x-y)
  rw [dt_sub, dt_subr, dt_subr, dt_comm y x] at h
  rw [dt_add, dt_mul, dt_mul, dt_addr, dt_addr, dt_mulr, dt_mulr, dt_mulr, dt_mulr, dt_comm y x]
  calc
    _ ≤ (a+b) * (a * dot x x + b * dot y y) := by
        nlinarith only [mul_nonneg (mul_nonneg ha hb) h]
    _ = _ := by rw [hs, one_mul]

lemma kb_cvx (d : ℕ) : Convex ℝ (KB d) := by
  intro x hx y hy a b ha hb hs
  have ha' : dot x x < 1 := hx
  have hb' : dot y y < 1 := hy
  change dot _ _ < 1
  refine (dt_avg ha hb hs).trans_lt ?_
  rcases ha.eq_or_lt with e|e
  · rw [← e, show b = 1 by linarith]
    simpa
  · nlinarith only [mul_lt_mul_of_pos_left ha' e, mul_le_mul_of_nonneg_left hb'.le hb, hs]

def kpt (y : Point d) := (timeCoord y)⁻¹ • y
lemma kpt_sq (y : Point d) : 1 - dot (kpt y) (kpt y) = (timeCoord y ^ 2)⁻¹ := by
  unfold kpt
  rw [dt_mul, dt_mulr, ← mul_assoc, ← sq, inv_pow]
  have ht := tm_pos y
  field_simp
  linarith [tm_sq y]
lemma kpt_mem (y : Point d) : kpt y ∈ KB d := by
  change dot _ _ < 1
  apply sub_pos.mp
  rw [kpt_sq]
  have := tm_pos y
  positivity

lemma scaled_tm {y b : Point d} (hb : b ∈ KB d) {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/2) :
    let z := (1 - h) • kpt y + h • b
    z ∈ KB d ∧ timeCoord (liftK z) * (1-h) ≤ timeCoord y := by
  intro z
  have h1 : 0 < 1-h := by linarith
  have hz : z ∈ KB d := kb_cvx d (kpt_mem y) hb h1.le hp.le (by ring)
  refine ⟨hz, ?_⟩
  have hh : 0 < 1 - dot z z := sub_pos.mpr hz
  have hu : (1-h) * (timeCoord y ^ 2)⁻¹ ≤ 1 - dot z z := by
    rw [← kpt_sq]
    have hbb : dot b b < 1 := hb
    have hav : dot z z ≤ (1-h) * dot (kpt y) (kpt y) + h * dot b b :=
      dt_avg h1.le hp.le (by ring)
    nlinarith
  rw [lift_tm hz]
  have ht := tm_pos y
  have hh2 : (1-h)^2 ≤ timeCoord y ^ 2 * (1 - dot z z) := by
    field_simp at hu
    nlinarith only [hu, mul_nonneg h1.le hp.le]
  apply le_of_sq_le_sq _ ht.le
  rw [mul_pow, inv_pow, Real.sq_sqrt hh.le]
  field_simp
  linarith

def ratio (r ε : ℝ) := ε^2 / (8 * (exp r)^2)
lemma ratio_pos {r ε : ℝ} (he : 0 < ε) : 0 < ratio r ε := by unfold ratio; positivity
lemma ratio_le {r ε : ℝ} (hr : 1 ≤ r) (he : 0 < ε) (he' : ε ≤ 1/2) :
    ratio r ε ≤ 1/2 := by
  unfold ratio
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.add_one_le_exp r]

lemma small_dist {y b : Point d} {r ε : ℝ} (hr : 1 ≤ r) (he : 0 < ε)
    (he' : ε ≤ 1/2) (hy : hyperDist 0 y ≤ r) (hb : b ∈ KB d) :
    let h := ratio r ε
    let z := (1-h) • kpt y + h • b
    z ∈ KB d ∧ hyperDist (liftK z) y ≤ ε := by
  intro h z
  have hp : 0 < h := ratio_pos he
  have hs : h ≤ 1/2 := ratio_le hr he he'
  obtain ⟨hz, ht⟩ := scaled_tm (y := y) hb hp hs
  change timeCoord (liftK z) * (1-h) ≤ timeCoord y at ht
  have hty := tm_pos y
  have htz := tm_pos (liftK z)
  have hty' : timeCoord y ≤ exp r := by
    rw [← dist_cosh0]
    refine ((le_cosh_dist (by linarith)).mp hy).trans ?_
    linarith [cosh_add_sinh r, Real.sinh_nonneg_iff.mpr (show 0 ≤ r by linarith)]
  have htz' : timeCoord (liftK z) ≤ 2 * timeCoord y := by nlinarith
  have hk : timeCoord y - dot (kpt y) y = (timeCoord y)⁻¹ := by
    rw [kpt, dt_mul]
    field_simp
    linarith [tm_sq y]
  have hb' : timeCoord y - dot b y ≤ 2 * timeCoord y := by
    have hbb : dot b b < 1 := hb
    have hby : dot b y ^ 2 ≤ timeCoord y ^ 2 := by
      nlinarith only [dt_CS b y, tm_sq y, mul_le_mul_of_nonneg_right hbb.le (dt_nn y)]
    nlinarith
  have hiz : cosh (hyperDist (liftK z) y) =
      timeCoord (liftK z) * (1-h) / timeCoord y + h * (timeCoord (liftK z) * (timeCoord y - dot b y)) := by
    rw [dist_cosh, show dot (liftK z) y = timeCoord (liftK z) * dot z y from
      (congrArg (fun v => dot v y) (lift_eq hz)).trans (dt_mul _ _ _)]
    rw [show dot z y = (1-h) * dot (kpt y) y + h * dot b y by
      unfold z; rw [dt_add, dt_mul, dt_mul]]
    rw [show dot (kpt y) y = timeCoord y - (timeCoord y)⁻¹ by linarith]
    ring
  have hz' : timeCoord (liftK z) * (timeCoord y - dot b y) ≤ 4 * (exp r)^2 := by
    refine (mul_le_mul_of_nonneg_left hb' htz.le).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right htz' hty.le, pow_le_pow_left₀ hty.le hty' 2]
  have hprod : h * (4 * (exp r)^2) = ε^2/2 := by
    unfold h ratio
    field_simp
    ring
  have hc : 1 + ε^2/2 ≤ cosh ε := by
    have h0 := Real.self_le_sinh_iff.mpr (show 0 ≤ ε/2 by linarith)
    have hv := Real.cosh_two_mul (ε/2)
    rw [show 2 * (ε/2) = ε by ring, Real.cosh_sq] at hv
    nlinarith
  refine ⟨hz, (le_cosh_dist he.le).mpr ?_⟩
  rw [hiz]
  apply le_trans _ hc
  exact add_le_add ((div_le_one hty).mpr ht) ((mul_le_mul_of_nonneg_left hz' hp.le).trans hprod.le)

open scoped Pointwise

def sliceK (y : Point d) (h : ℝ) : Set (Point d) :=
  ((1-h) • kpt y) +ᵥ (h • KB d)

lemma slice_vol (y : Point d) {h : ℝ} (hp : 0 < h) :
    volume.real (sliceK y h) = h^d * volume.real (KB d) := by
  rw [measureReal_def, sliceK, measure_vadd, Measure.addHaar_smul_of_nonneg _ hp.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp [Point, measureReal_def]

def clipK (K : Set (Point d)) (g : Point d) :=
  {z | dot g z < dot g (ctr K)} ∩ K

def region (l : List (Reply d)) := l.foldl (fun K p => clipK K p.2.2) (KB d)
def query (l : List (Reply d)) := liftK (ctr (region l))

lemma kb_open : IsOpen (KB d) := by
  apply isOpen_lt _ continuous_const
  unfold dot
  fun_prop

lemma kb_vol : 0 < volume.real (KB d) := by
  have hn : (KB d).Nonempty := ⟨0, by simp [KB, dot]⟩
  exact ENNReal.toReal_pos (kb_open.measure_pos volume hn).ne' (kb_finite Set.Subset.rfl)

lemma clip_cvx {K : Set (Point d)} (hc : Convex ℝ K) (g : Point d) : Convex ℝ (clipK K g) := by
  intro x hx y hy a b ha hb hs
  refine ⟨?_, hc hx.2 hy.2 ha hb hs⟩
  have hx' : dot g x < dot g (ctr K) := hx.1
  have hy' : dot g y < dot g (ctr K) := hy.1
  change dot g _ < _
  rw [dt_addr, dt_mulr, dt_mulr]
  calc
    _ < (a+b) * dot g (ctr K) := by
      rw [add_mul]
      rcases ha.eq_or_lt with he|he
      · subst a
        simp only [zero_add] at hs
        simpa [hs] using hy'
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx' he)
          (mul_le_mul_of_nonneg_left hy'.le hb)
    _ = _ := by rw [hs, one_mul]

lemma clip_vol {K : Set (Point d)} (hm : MeasurableSet K) (hb : K ⊆ KB d)
    (hc : Convex ℝ K) (g : Point d) :
    volume.real (clipK K g) ≤ exp (-1/8) * volume.real K := by
  let μ := (volume : Measure (Point d)).restrict K
  have : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (kb_finite hb)⟩
  have hh := deep hm hb hc g
  have hm' : MeasurableSet {z | dot g (ctr K) ≤ dot g z} :=
    measurableSet_le measurable_const (dt_cont _).measurable
  have he := measureReal_compl (μ := μ) hm'
  unfold μ at he
  rw [measureReal_restrict_apply hm'.compl, measureReal_restrict_apply_univ,
    measureReal_restrict_apply hm',
    show {z | dot g (ctr K) ≤ dot g z}ᶜ = {z | dot g z < dot g (ctr K)} by ext; simp] at he
  unfold clipK
  rw [he]
  nlinarith only [hh, mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-1/8))
    (show 0 ≤ volume.real K from measureReal_nonneg)]

lemma volume_budget (d : ℕ) {r ε : ℝ} (hr : 1 ≤ r) (he : 0 < ε) (he' : ε ≤ 1/2)
    {N : ℕ} (hN : exp (-(N : ℝ) / 8) < (ratio r ε)^d) : SolvesWithin d r ε N := by
  refine ⟨query, ?_⟩
  intro f y o hf ho
  by_contra! bad
  let K := fun k => region (history query f o k)
  let R := ratio r ε
  have hp : 0 < R := ratio_pos he
  have hvol : 0 < volume.real (sliceK y R) := by
    rw [slice_vol _ hp]
    exact mul_pos (pow_pos hp d) kb_vol
  have hkeep : ∀ z ∈ sliceK y R, z ∈ KB d ∧ f (liftK z) - f y ≤ ε * r := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Set.mem_vadd_set.mp hz
    obtain ⟨b,hb,rfl⟩ := Set.mem_smul_set.mp hw
    obtain ⟨hin,hd⟩ := small_dist hr he he' hf.1 hb
    refine ⟨hin, ?_⟩
    exact (le_abs_self _).trans (((hf.2.2.1 _ y).trans hd).trans (by nlinarith))
  have inv : ∀ k ≤ N, MeasurableSet (K k) ∧ K k ⊆ KB d ∧ Convex ℝ (K k) ∧
      sliceK y R ⊆ K k ∧ volume.real (K k) ≤ exp (-(k : ℝ) / 8) * volume.real (KB d) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨kb_open.measurableSet, Set.Subset.rfl, kb_cvx _, fun z hz => (hkeep z hz).1, ?_⟩
      simp [K, history, region]
    | succ k ih =>
      intro hk
      obtain ⟨hm,hb,hc,hsub,hu⟩ := ih (by omega)
      have hpos : 0 < volume.real (K k) := hvol.trans_le (measureReal_mono hsub (kb_finite hb))
      have hctr := ctr_ok hm hb hc hpos
      let x := liftK (ctr (K k))
      have hx : ε * r < f x - f y := bad k (by omega)
      have hnext : K (k+1) = clipK (K k) (o x) := by
        simp [K, x, region, history, query, List.foldl_append]
      rw [hnext]
      refine ⟨(measurableSet_lt (dt_cont _).measurable measurable_const).inter hm,
        fun _ hz => hb hz.2, clip_cvx hc _, ?_, ?_⟩
      · intro z hz
        obtain ⟨hin,hl⟩ := hkeep z hz
        have hlt : f (liftK z) < f x := by linarith
        exact ⟨strict_cut hctr hin (ho x) hlt, hsub hz⟩
      · refine (clip_vol hm hb hc _).trans ((mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans ?_)
        rw [← mul_assoc, ← exp_add, Nat.cast_succ]
        apply le_of_eq
        congr 2
        ring
  obtain ⟨_,hb,_,hsub,hu⟩ := inv N le_rfl
  have hh := (measureReal_mono hsub (kb_finite hb)).trans hu
  rw [slice_vol _ hp] at hh
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hN kb_vol)) hh

/-- At high accuracy use the centroid algorithm. Here log(1/ε) dominates r. -/
lemma high_precision {d : ℕ} {r ε : ℝ} (hr : 1 ≤ r) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hl : r ≤ log (1/ε)) :
    ∃ N : ℕ, (N : ℝ) ≤ 100 * (d : ℝ) * log (1/ε) + 1 ∧ SolvesWithin d r ε N := by
  let L := log (1/ε)
  have hL : 1 ≤ L := hr.trans hl
  have hLp : 0 < L := by linarith
  let N := ⌊100 * (d : ℝ) * L⌋₊ + 1
  have hn : 100 * (d : ℝ) * L < (N : ℝ) := by
    unfold N
    push_cast
    exact Nat.lt_floor_add_one _
  have hlog : -11 * L ≤ log (ratio r ε) := by
    rw [ratio, Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_exp]
    have heL : L = -log ε := by rw [show L = log (1/ε) from rfl, one_div, Real.log_inv]
    have hrL : r ≤ L := hl
    push_cast
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)]
  refine ⟨N, ?_, volume_budget d hr he he' ?_⟩
  · unfold N
    push_cast
    exact add_le_add_left (Nat.floor_le (show 0 ≤ 100 * (d : ℝ) * L by positivity)) _
  · rw [← Real.log_lt_log_iff (Real.exp_pos _) (pow_pos (ratio_pos he) d), Real.log_pow, Real.log_exp]
    have hdp : 0 ≤ (d : ℝ) := by positivity
    nlinarith only [hn, mul_le_mul_of_nonneg_left hlog hdp, mul_nonneg hdp hLp.le]

lemma beat_product (c : ℝ) (hc : 0 < c) :
    ∃ (d : ℕ) (r : ℝ), 2 ≤ d ∧ 0 < r ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ N : ℕ, (N : ℝ) < c * (curvatureFactor r * d) * log (1/ε) ∧ SolvesWithin d r ε N := by
  let r := 1 + 200 / c
  have hr : 1 ≤ r := by unfold r; exact le_add_of_nonneg_right (by positivity)
  have hrp : 0 < r := by linarith
  have hcr : 200 < c * r := by unfold r; field_simp; linarith
  obtain ⟨d, hd⟩ := exists_nat_gt (2 + 40 * (exp r)^2 / c)
  have hd2 : 2 ≤ (d : ℝ) := le_trans (le_add_of_nonneg_right (by positivity)) hd.le
  have hdp : 0 < (d : ℝ) := by linarith
  have hdc : 40 * (exp r)^2 < (d : ℝ) * c := (div_lt_iff₀ hc).mp (by linarith)
  refine ⟨d, r, by exact_mod_cast hd2, hrp, ?_⟩
  intro ε he he'
  let L := log (1/ε)
  have hL : 1/2 < L := lt_of_lt_of_le (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 < log 2)
    (Real.log_le_log (by norm_num) ((le_div_iff₀ he).mpr (by linarith)))
  have hLp : 0 < L := by linarith
  have hfac : c * (r * d) * L ≤ c * (curvatureFactor r * d) * L :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (zeta_ge hrp) hdp.le) hc.le) hLp.le
  rcases le_total r L with hl|hl
  · obtain ⟨N,hN,hs⟩ := high_precision (d := d) hr he he' hl
    refine ⟨N, lt_of_lt_of_le ?_ hfac, hs⟩
    change (N : ℝ) ≤ 100 * (d : ℝ) * L + 1 at hN
    have hdl : 1 ≤ (d : ℝ) * L := by nlinarith
    nlinarith only [hN, hdl, mul_lt_mul_of_pos_right hcr (mul_pos hdp hLp)]
  · obtain ⟨N,hN,hs⟩ := descent_queries d r ε hr he he'
    refine ⟨N, lt_of_lt_of_le (lt_of_le_of_lt hN ?_) hfac, hs⟩
    have heL : 1/ε ≤ exp r := (Real.log_le_iff_le_exp (by positivity)).mp hl
    calc
      20 * r / ε^2 = 20 * r * (1/ε)^2 := by ring
      _ ≤ 20 * r * (exp r)^2 := by gcongr
      _ < c * (r * d) * L := by
        nlinarith only [mul_lt_mul_of_pos_right hdc hrp,
          mul_lt_mul_of_pos_left hL (show 0 < c * (r * d) by positivity)]

end OMA.P_arxiv_2306_02959
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2306_02959.main) := by
  rintro ⟨c, C, hc, _, h⟩
  obtain ⟨d, r, hd, hr, hsolve⟩ := OMA.P_arxiv_2306_02959.beat_product c hc
  obtain ⟨ε, he, he', hbad⟩ := (h d r hd hr).2
  obtain ⟨N, hn, hs⟩ := hsolve ε he he'
  exact hbad N hn hs
