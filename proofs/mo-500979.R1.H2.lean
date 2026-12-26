import OMAReductions.R_mo_500979_R1
import Mathlib

-- Credit: @longvvy

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace BrownianGrid

private abbrev Path := ℝ≥0 → ℝ

private def band (r : ℝ) (t : ℝ≥0) : Set Path := {f | |f t| ≤ r}

private lemma band_meas (r : ℝ) (t : ℝ≥0) : MeasurableSet (band r t) :=
  measurableSet_le (measurable_pi_apply t).abs measurable_const

-- Over the remaining fraction of a unit interval, the increment has variance at most one.
private lemma small_increment {v : ℝ≥0} (hv : v ≤ 1) :
    1 / 2 ≤ (gaussianReal 0 v).real {x | |x| ≤ 2} := by
  have h := meas_ge_le_variance_div_sq
    (memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by norm_num)) (c := 2) (by norm_num)
  simp only [id_eq, integral_id_gaussianReal, sub_zero, variance_id_gaussianReal] at h
  have hb : (gaussianReal 0 v).real {x | 2 ≤ |x|} ≤ (v : ℝ) / 2 ^ 2 := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ (v : ℝ) / 2 ^ 2)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hv' : (v : ℝ) ≤ 1 := by exact_mod_cast hv
  have hm : MeasurableSet {x : ℝ | 2 ≤ |x|} := measurableSet_le measurable_const measurable_id.abs
  apply le_trans _ (measureReal_mono (μ := gaussianReal 0 v)
    (show {x : ℝ | 2 ≤ |x|}ᶜ ⊆ {x | |x| ≤ 2} from fun x hx ↦
      (lt_of_not_ge (show ¬ 2 ≤ |x| from hx)).le))
  rw [probReal_compl_eq_one_sub hm]
  linarith

private lemma density_bound {v : ℝ≥0} (hv : 0 < v) (x : ℝ) :
    gaussianPDFReal 0 v x ≤ (Real.sqrt v)⁻¹ := by
  have hv' : 0 < (v : ℝ) := hv
  have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hm : (v : ℝ) ≤ 2 * Real.pi * v := le_mul_of_one_le_left hv'.le hπ
  unfold gaussianPDFReal
  apply le_trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))))
  simpa only [one_div] using one_div_le_one_div_of_le
    (Real.sqrt_pos.mpr hv') (Real.sqrt_le_sqrt hm)

private lemma terminal_bound {v : ℝ≥0} (hv : 0 < v) {R : ℝ} (hR : 0 ≤ R) :
    (gaussianReal 0 v).real {x | |x| ≤ R} ≤ 2 * R / Real.sqrt v := by
  have he : {x : ℝ | |x| ≤ R} = Icc (-R) R := by ext x; exact abs_le (a := x) (b := R)
  rw [he, measureReal_def, gaussianReal_apply_eq_integral _ hv.ne',
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      (fun x _ ↦ gaussianPDFReal_nonneg _ _ x))]
  have hfin : volume (Icc (-R) R) ≠ ∞ := by simp
  apply le_trans (setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
    (integrableOn_const hfin) measurableSet_Icc (fun x _ ↦ density_bound hv x))
  rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul]
  exact le_of_eq (by ring)

variable {ν : Measure Path}

private lemma terminal_after_hit [IsProbabilityMeasure ν]
    (hB : IsPreBrownianReal (fun t (f : Path) ↦ f t) ν)
    {a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ a + 1) {r : ℝ} {D : Set Path}
    (hm : MeasurableSet D) (hD : D ⊆ band r a)
    (hpast : ∀ f : Path, (fun t ↦ f (min t a)) ∈ D ↔ f ∈ D) :
    ν.real D ≤ 2 * ν.real (D ∩ band (r + 2) b) := by
  let A : Set (Iic a → ℝ) :=
    (fun g t ↦ g ⟨min t a, min_le_right t a⟩) ⁻¹' D
  have hA : MeasurableSet A :=
    hm.preimage (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _)
  let C := band 2 (b - a)
  let inc : Path → Path := fun f t ↦ f (a + t) - f a
  let past : Path → Iic a → ℝ := fun f t ↦ f t
  have he : past ⁻¹' A = D := Set.ext hpast
  have hi : ν (inc ⁻¹' C ∩ past ⁻¹' A) = ν (inc ⁻¹' C) * ν (past ⁻¹' A) :=
    (hB.indepFun_shift a).measure_inter_preimage_eq_mul C A (band_meas _ _) hA
  rw [he] at hi
  have hinc : 1 / 2 ≤ ν.real (inc ⁻¹' C) := by
    have hl := ((hB.shift a).hasLaw_eval (b - a)).measureReal_eq
      (p := fun x ↦ |x| ≤ 2) (measurableSet_le measurable_id.abs measurable_const)
    exact (small_increment (v := b - a) (tsub_le_iff_right.mpr (by rwa [add_comm]))).trans_eq hl.symm
  have hs : inc ⁻¹' C ∩ D ⊆ D ∩ band (r + 2) b := by
    intro f hf
    have h₁ : |f a| ≤ r := hD hf.2
    have h₂ : |f (a + (b - a)) - f a| ≤ 2 := hf.1
    rw [add_tsub_cancel_of_le hab] at h₂
    refine ⟨hf.2, show |f b| ≤ r + 2 from ?_⟩
    exact (abs_le.mpr (by constructor <;> linarith [abs_le.mp h₁, abs_le.mp h₂]))
  have hprod := measureReal_mono (μ := ν) hs
  rw [measureReal_def, hi, ENNReal.toReal_mul] at hprod
  have hlower : 1 / 2 * ν.real D ≤ ν.real (D ∩ band (r + 2) b) :=
    (mul_le_mul_of_nonneg_right hinc measureReal_nonneg).trans hprod
  linarith

private def hits (r : ℝ) (u : ℚ → ℝ≥0) (s : Finset ℚ) : Set Path :=
  ⋃ q ∈ s, band r (u q)

private lemma hits_meas (r : ℝ) (u : ℚ → ℝ≥0) (s : Finset ℚ) :
    MeasurableSet (hits r u s) :=
  MeasurableSet.biUnion s.countable_toSet fun _ _ ↦ band_meas _ _

-- Insert the latest observation. The new paths hit for the first time at this observation.
private lemma finite_hits [IsProbabilityMeasure ν]
    (hB : IsPreBrownianReal (fun t (f : Path) ↦ f t) ν)
    (r : ℝ) (u : ℚ → ℝ≥0) (b : ℝ≥0)
    (hu : ∀ q, u q ≤ b) (hv : ∀ q, b ≤ u q + 1) (s : Finset ℚ) :
    ν.real (hits r u s) ≤ 2 * ν.real (hits r u s ∩ band (r + 2) b) := by
  induction s using Finset.induction_on_max_value u with
  | empty => simp [hits]
  | insert a s _ hmax ih =>
    let D := band r (u a) \ hits r u s
    have hm : MeasurableSet D := (band_meas _ _).diff (hits_meas _ _ _)
    have hpast (f : Path) : (fun t ↦ f (min t (u a))) ∈ D ↔ f ∈ D := by
      have ht : (fun t ↦ f (min t (u a))) ∈ hits r u s ↔ f ∈ hits r u s := by
        simp only [hits, mem_iUnion, band, Set.mem_ofPred_eq]
        exact exists_congr fun q ↦ exists_congr fun hq ↦ by rw [min_eq_left (hmax q hq)]
      simp only [D, Set.mem_sdiff, ht, band, Set.mem_ofPred_eq, min_self]
    have hnew := terminal_after_hit hB (hu a) (hv a) hm (r := r)
      (fun _ h ↦ h.1) hpast
    have he : hits r u (insert a s) = hits r u s ∪ D := by
      have h' : hits r u (insert a s) = band r (u a) ∪ hits r u s := by
        simp [hits]
      rw [h']
      unfold D
      exact Set.ext fun f ↦ by simp only [mem_union, Set.mem_sdiff]; tauto
    have hd : Disjoint (hits r u s) D := Set.disjoint_left.mpr fun _ hx hy ↦ hy.2 hx
    rw [he, measureReal_union hd hm, union_inter_distrib_right,
      measureReal_union (hd.mono inter_subset_left inter_subset_left) (hm.inter (band_meas _ _))]
    linarith

private noncomputable def grid (n : ℕ) (q : ℚ) : ℝ≥0 :=
  n + min (Real.toNNReal (q : ℝ)) 1

private def visit (r : ℝ) (n : ℕ) : Set Path :=
  ⋃ s : Finset ℚ, hits r (grid n) s

private lemma visit_bound [IsProbabilityMeasure ν]
    (hB : IsPreBrownianReal (fun t (f : Path) ↦ f t) ν)
    {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    ν (visit r n) ≤ ENNReal.ofReal (4 * (r + 2) / Real.sqrt ((n : ℝ) + 1)) := by
  have hm : Monotone (hits r (grid n)) := by
    intro s t hst
    exact iUnion₂_mono' fun q hq ↦ ⟨q, hst hq, Subset.rfl⟩
  unfold visit
  rw [hm.measure_iUnion]
  refine iSup_le fun s ↦ ?_
  have hu (q : ℚ) : grid n q ≤ (n : ℝ≥0) + 1 :=
    add_le_add le_rfl (min_le_right _ _)
  have hv (q : ℚ) : (n : ℝ≥0) + 1 ≤ grid n q + 1 :=
    add_le_add (le_add_right le_rfl) le_rfl
  have ht : ν.real (band (r + 2) (n + 1)) ≤
      2 * (r + 2) / Real.sqrt ((n : ℝ) + 1) := by
    have hl := (hB.hasLaw_eval (n + 1)).measureReal_eq
      (p := fun x ↦ |x| ≤ r + 2) (measurableSet_le measurable_id.abs measurable_const)
    apply hl.trans_le
    simpa only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
      terminal_bound (v := (n : ℝ≥0) + 1) (by positivity) (R := r + 2) (by positivity)
  rw [← ofReal_measureReal (μ := ν) (s := hits r (grid n) s)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ _ := finite_hits hB r (grid n) (n + 1) hu hv s
    _ ≤ 2 * (2 * (r + 2) / Real.sqrt ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left ((measureReal_mono inter_subset_right).trans ht) (by norm_num)
    _ = _ := by ring

private def box (r : ℝ) (n : ℕ) : Set (Fin 3 → Path) :=
  univ.pi fun _ ↦ visit r n

private lemma box_bound [IsProbabilityMeasure ν]
    (hB : IsPreBrownianReal (fun t (f : Path) ↦ f t) ν)
    {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    Measure.pi (fun _ : Fin 3 ↦ ν) (box r n) ≤
      ENNReal.ofReal ((4 * (r + 2)) ^ 3 * (1 / |(n : ℝ) + 1| ^ (3 / 2 : ℝ))) := by
  unfold box
  rw [Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  apply (pow_le_pow_left₀ zero_le (visit_bound hB hr n) 3).trans
  rw [← ENNReal.ofReal_pow (by positivity), div_pow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast (by positivity), abs_of_pos (by positivity : (0 : ℝ) < n + 1),
    show (1 / 2 : ℝ) * (↑(3 : ℕ) : ℝ) = 3 / 2 by norm_num, ← div_eq_mul_one_div]

private lemma escape [IsProbabilityMeasure ν]
    (hB : IsPreBrownianReal (fun t (f : Path) ↦ f t) ν) (r : ℕ) :
    ∀ᵐ f ∂Measure.pi (fun _ : Fin 3 ↦ ν), ∀ᶠ n : ℕ in atTop, ∀ q : ℚ,
      ¬ ∀ i : Fin 3, |f i (grid n q)| ≤ (r : ℝ) := by
  have hsum := ((Real.summable_one_div_nat_add_rpow 1 (3 / 2)).mpr
    (by norm_num)).mul_left ((4 * ((r : ℝ) + 2)) ^ 3)
  have hfin : (∑' n, Measure.pi (fun _ : Fin 3 ↦ ν) (box r n)) ≠ ∞ :=
    ((ENNReal.tsum_le_tsum (fun n ↦ box_bound hB (Nat.cast_nonneg r) n)).trans_lt
      hsum.tsum_ofReal_lt_top).ne
  filter_upwards [ae_eventually_notMem hfin] with f hf
  filter_upwards [hf] with n hn
  intro q hq
  apply hn
  intro i _
  exact mem_iUnion.mpr ⟨{q}, mem_iUnion₂.mpr ⟨q, Finset.mem_singleton_self q, hq i⟩⟩

end BrownianGrid

theorem OMA.solution : OMA.R_mo_500979_R1.H2 := by
  intro ν hν
  let : IsProbabilityMeasure ν := IsProjectiveLimit.isProbabilityMeasure hν
  have hB : IsPreBrownianReal (fun t (f : ℝ≥0 → ℝ) ↦ f t) ν := by
    refine ⟨fun I ↦ ⟨?_, hν I⟩⟩
    exact (measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _).aemeasurable
  exact ae_all_iff.mpr (BrownianGrid.escape hB)
