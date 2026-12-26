import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H2_R1_H2

open OMA.S_mo_463063
open Set MeasureTheory
open scoped ENNReal BigOperators

private abbrev Point := Fin 2 → ℝ

private def separated (ε : ℝ) (p q : Point) : Prop :=
  ε ≤ max (|p 0 - q 0|) (|p 1 - q 1|)

private lemma separated_symm {ε : ℝ} {p q : Point} (h : separated ε p q) :
    separated ε q p := by
  unfold separated at *
  rwa [abs_sub_comm (q 0), abs_sub_comm (q 1)]

private def leftCell (r : ℝ) : Set Point :=
  pi univ (fun d => if d = 0 then Icc (-3 / 4 : ℝ) (-1 / 4) else Icc (-r / 2) (r / 2))

private lemma leftCell_meas (r : ℝ) : MeasurableSet (leftCell r) := by
  apply MeasurableSet.pi Set.countable_univ
  intro d _
  split <;> exact measurableSet_Icc

private lemma leftCell_volume {r : ℝ} (_hr : 0 ≤ r) :
    volume (leftCell r) = ENNReal.ofReal (r / 2) := by
  rw [leftCell, volume_pi_pi, Fin.prod_univ_two]
  simp [Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private def closeBox (ε : ℝ) (p : Point) : Set Point :=
  pi univ (fun d => Ioo (p d - ε) (p d + ε))

private lemma closeBox_m (ε : ℝ) (p : Point) : MeasurableSet (closeBox ε p) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioo)

private lemma closeBox_v {ε : ℝ} (he : 0 ≤ ε) (p : Point) :
    volume (closeBox ε p) = ENNReal.ofReal (4 * ε ^ 2) := by
  rw [closeBox, volume_pi_pi, Fin.prod_univ_two]
  simp only [Real.volume_Ioo]
  rw [← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

private lemma separated_of_not_close {ε : ℝ} {p q : Point} (h : p ∉ closeBox ε q) :
    separated ε p q := by
  by_contra! hh
  apply h
  rw [closeBox, Set.mem_pi]
  intro d _
  unfold separated at hh
  obtain ⟨h0, h1⟩ := max_lt_iff.mp (lt_of_not_ge hh)
  fin_cases d
  · change q 0 - ε < p 0 ∧ p 0 < q 0 + ε
    constructor <;> linarith [(abs_lt.mp h0).1, (abs_lt.mp h0).2]
  · change q 1 - ε < p 1 ∧ p 1 < q 1 + ε
    constructor <;> linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2]

private def pack (k : ℕ) (r ε : ℝ) : Set (Fin k → Point) :=
  {x | (∀ i, x i ∈ leftCell r) ∧ ∀ i j, i ≠ j → separated ε (x i) (x j)}

private lemma pack_m (k : ℕ) (r ε : ℝ) : MeasurableSet (pack k r ε) := by
  have h : pack k r ε = (pi univ (fun _ => leftCell r)) ∩
      ⋂ p : {p : Fin k × Fin k // p.1 ≠ p.2}, {x | separated ε (x p.1.1) (x p.1.2)} := by
    ext x
    simp [pack, Set.mem_pi, Subtype.forall, Prod.forall]
  rw [h]
  refine (MeasurableSet.pi Set.countable_univ fun _ _ => leftCell_meas r).inter
    (MeasurableSet.iInter fun i => measurableSet_le measurable_const ?_)
  change Measurable (fun x : Fin k → Point =>
    max (|x i.1.1 0 - x i.1.2 0|) (|x i.1.1 1 - x i.1.2 1|))
  have hx (j : Fin k) (d : Fin 2) : Measurable (fun x : Fin k → Point => x j d) :=
    (measurable_pi_apply d).comp (measurable_pi_apply j)
  exact (((hx _ _).sub (hx _ _)).abs).max (((hx _ _).sub (hx _ _)).abs)

private lemma available_volume {k : ℕ} {r ε : ℝ} (hr : 0 ≤ r) (he : 0 ≤ ε)
    (hk : (k : ℝ) * (4 * ε ^ 2) ≤ r / 4) (x : Fin k → Point) :
    ENNReal.ofReal (r / 4) ≤ volume (leftCell r \ ⋃ i, closeBox ε (x i)) := by
  let v := ENNReal.ofReal (r / 4)
  have hv : v ≠ ⊤ := ENNReal.ofReal_ne_top
  have hu : volume (⋃ i, closeBox ε (x i)) ≤ v := calc
    _ ≤ ∑ i, volume (closeBox ε (x i)) := measure_iUnion_fintype_le volume _
    _ = ENNReal.ofReal ((k : ℝ) * (4 * ε ^ 2)) := by
      simp only [closeBox_v he, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ k by positivity), ENNReal.ofReal_natCast]
    _ ≤ v := ENNReal.ofReal_le_ofReal hk
  have hcover : leftCell r ⊆ (leftCell r \ ⋃ i, closeBox ε (x i)) ∪ ⋃ i, closeBox ε (x i) := by
    intro p hp
    by_cases h : p ∈ ⋃ i, closeBox ε (x i)
    · exact Or.inr h
    · exact Or.inl ⟨hp, h⟩
  have htotal : v + v = volume (leftCell r) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), leftCell_volume hr]
    congr 1
    ring
  apply (ENNReal.add_le_add_iff_right hv).mp
  calc
    v + v = volume (leftCell r) := htotal
    _ ≤ volume ((leftCell r \ ⋃ i, closeBox ε (x i)) ∪ ⋃ i, closeBox ε (x i)) :=
      measure_mono hcover
    _ ≤ volume (leftCell r \ ⋃ i, closeBox ε (x i)) + v :=
      (measure_union_le _ _).trans (add_le_add_right hu _)

private lemma pack_volume {r ε : ℝ} (hr : 0 ≤ r) (he : 0 ≤ ε) (k : ℕ)
    (hk : (k : ℝ) * (4 * ε ^ 2) ≤ r / 4) :
    ENNReal.ofReal (r / 4) ^ k ≤ volume (pack k r ε) := by
  induction k with
  | zero =>
    have huniv : pack 0 r ε = univ := by
      ext x
      simp [pack]
    rw [huniv, pow_zero, Measure.volume_pi_eq_dirac]
    simp
  | succ k ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Point) 0).trans
      MeasurableEquiv.prodComm
    have hmp : MeasurePreserving e volume volume :=
      Measure.measurePreserving_swap.comp (volume_preserving_piFinSuccAbove _ _)
    let G := e.symm ⁻¹' pack (k + 1) r ε
    have hg : MeasurableSet G := (pack_m _ _ _).preimage e.symm.measurable
    have hv : volume (pack (k + 1) r ε) = volume G := by
      rw [← (hmp.symm e).map_eq, MeasurableEquiv.map_apply]
    have hk' : (k : ℝ) * (4 * ε ^ 2) ≤ r / 4 := by
      refine le_trans ?_ hk
      gcongr
      exact_mod_cast Nat.le_succ k
    have hsection (x : Fin k → Point) (hx : x ∈ pack k r ε) :
        leftCell r \ ⋃ i, closeBox ε (x i) ⊆ Prod.mk x ⁻¹' G := by
      intro p hp
      have hp' (i : Fin k) : separated ε p (x i) := by
        apply separated_of_not_close
        intro hm
        exact hp.2 (mem_iUnion.mpr ⟨i, hm⟩)
      have hfront : e.symm (x, p) 0 = p := by simp [e, MeasurableEquiv.prodComm]
      have htail (i : Fin k) : e.symm (x, p) i.succ = x i := by
        simp [e, MeasurableEquiv.prodComm]
      change (∀ i, e.symm (x, p) i ∈ leftCell r) ∧
        ∀ i j, i ≠ j → separated ε (e.symm (x, p) i) (e.symm (x, p) j)
      refine ⟨?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [hfront]; exact hp.1
        · rw [htail]; exact hx.1 j
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun h => (h rfl).elim) (fun j' _ => ?_) j
          rw [hfront, htail]
          exact hp' j'
        · refine Fin.cases (fun _ => ?_) (fun j' hij => ?_) j
          · rw [hfront, htail]
            exact separated_symm (hp' i')
          · rw [htail, htail]
            exact hx.2 i' j' (fun h => hij (congrArg Fin.succ h))
    have hl (x : Fin k → Point) :
        (pack k r ε).indicator (fun _ => ENNReal.ofReal (r / 4)) x ≤ volume (Prod.mk x ⁻¹' G) := by
      by_cases hx : x ∈ pack k r ε
      · rw [Set.indicator_of_mem hx]
        exact (available_volume hr he hk' x).trans (measure_mono (hsection x hx))
      · rw [Set.indicator_of_notMem hx]
        exact bot_le
    rw [hv, Measure.volume_eq_prod, Measure.prod_apply hg]
    calc
      _ = ENNReal.ofReal (r / 4) ^ k * ENNReal.ofReal (r / 4) := pow_succ _ _
      _ ≤ volume (pack k r ε) * ENNReal.ofReal (r / 4) :=
        mul_le_mul' (ih hk') le_rfl
      _ = ∫⁻ x, (pack k r ε).indicator (fun _ => ENNReal.ofReal (r / 4)) x := by
        rw [lintegral_indicator_const (pack_m _ _ _), mul_comm]
      _ ≤ _ := lintegral_mono hl

private lemma curry_volume (m : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin m) (Fin 2) ℝ).symm volume volume := by
  let e := MeasurableEquiv.curry (Fin m) (Fin 2) ℝ
  refine ⟨e.symm.measurable, ?_⟩
  change Measure.map e.symm volume = Measure.pi (fun _ : Fin m × Fin 2 => volume)
  symm
  apply Measure.pi_eq
  intro S _
  rw [MeasurableEquiv.map_apply]
  have hpre : e.symm ⁻¹' pi univ S =
      pi univ (fun i => pi univ (fun d => S (i, d))) := by
    ext p
    simp [e, Set.mem_pi, Prod.forall]
  rw [hpre, volume_pi_pi, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => volume_pi_pi _

private lemma pack_config_bound {r ε : ℝ} (hr : 0 < r) (he : 0 < ε)
    {m : ℕ} (he1 : ε ≤ 1 / 4) (he2 : ε ≤ r / 2)
    (hm : (m : ℝ) * (4 * ε ^ 2) ≤ r / 4) :
    ENNReal.ofReal (r / 4) ^ m ≤ volume {x : Config m |
      Admissible (fun d => if d = 0 then 1 else r) ε x ∧ ∀ i, x (i, 0) ≤ -ε} := by
  let e := (MeasurableEquiv.toLp 2 ((Fin m × Fin 2) → ℝ)).symm.trans
    (MeasurableEquiv.curry (Fin m) (Fin 2) ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (curry_volume m).symm.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _)
  have happly (x : Config m) (i : Fin m) (d : Fin 2) : e x i d = x (i, d) := rfl
  have hsub : e ⁻¹' pack m r ε ⊆ {x : Config m |
      Admissible (fun d => if d = 0 then 1 else r) ε x ∧ ∀ i, x (i, 0) ≤ -ε} := by
    intro x hx
    change e x ∈ pack m r ε at hx
    have hcell (i : Fin m) (d : Fin 2) :
        x (i, d) ∈ (if d = 0 then Icc (-3 / 4 : ℝ) (-1 / 4) else Icc (-r / 2) (r / 2)) := by
      have hi := hx.1 i
      rw [leftCell, Set.mem_pi] at hi
      exact hi d (mem_univ d)
    have h0 (i : Fin m) : x (i, 0) ∈ Icc (-3 / 4 : ℝ) (-1 / 4) := by
      simpa using hcell i 0
    have h1 (i : Fin m) : x (i, 1) ∈ Icc (-r / 2) (r / 2) := by
      simpa using hcell i 1
    refine ⟨⟨?_, ?_⟩, fun i => ?_⟩
    · intro i d
      fin_cases d
      · change |x (i, 0)| ≤ 1 - ε
        rcases h0 i with ⟨hl, hu⟩
        rw [abs_of_nonpos (by linarith)]
        linarith
      · change |x (i, 1)| ≤ r - ε
        rcases h1 i with ⟨hl, hu⟩
        apply abs_le.mpr
        constructor <;> linarith
    · intro i j hij
      have hp := hx.2 i j hij
      unfold separated at hp
      simp only [happly] at hp
      rw [separationSq, Fin.sum_univ_two]
      rcases le_max_iff.mp hp with h | h
      · have hs := pow_le_pow_left₀ he.le h 2
        rw [sq_abs] at hs
        linarith [sq_nonneg (x (i, 1) - x (j, 1))]
      · have hs := pow_le_pow_left₀ he.le h 2
        rw [sq_abs] at hs
        linarith [sq_nonneg (x (i, 0) - x (j, 0))]
    · have h := (h0 i).2
      linarith
  refine (pack_volume hr.le he.le m hm).trans ?_
  rw [← hmp.map_eq, MeasurableEquiv.map_apply]
  exact measure_mono hsub

end OMA.P_mo_463063_R1_H3_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_463063_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro r cMax hr hc
  let b : ℝ := min (1 / 4) (min (r / 2) (r / (16 * cMax)))
  have hb : 0 < b := by
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨N, hN⟩ := exists_nat_gt (cMax / b)
  refine ⟨N, ?_⟩
  intro n ε hn he hm
  have hNb : cMax < (N : ℝ) * b := (div_lt_iff₀ hb).mp hN
  have hcast : (N : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ n + 2)
  have hmb := hNb.trans_le (mul_le_mul_of_nonneg_right hcast hb.le)
  have heB : ε ≤ b := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < ((n + 2 : ℕ) : ℝ) by positivity)
    exact hm.trans hmb.le
  have he1 : ε ≤ 1 / 4 := heB.trans (min_le_left _ _)
  have he2 : ε ≤ r / 2 := heB.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he3 : ε ≤ r / (16 * cMax) :=
    heB.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmass : ((n + 2 : ℕ) : ℝ) * (4 * ε ^ 2) ≤ r / 4 := calc
    _ = (((n + 2 : ℕ) : ℝ) * ε) * (4 * ε) := by ring
    _ ≤ cMax * (4 * ε) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ r / 4 := by
      have h := (le_div_iff₀ (by positivity : 0 < 16 * cMax)).mp he3
      linarith
  exact OMA.P_mo_463063_R1_H3_R1_H1_R1_H2_R1_H2.pack_config_bound hr he he1 he2 hmass
