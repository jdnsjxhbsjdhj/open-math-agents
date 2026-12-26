import OMAStatements.S_mo_254843

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace

namespace OMA.Mo254843

open OMA.S_mo_254843 (E Rows combine region)

private theorem norm_coord_le {n : ℕ} (u : E n) (i : Fin n) : ‖u i‖ ≤ ‖u‖ :=
  PiLp.norm_apply_le u i

private theorem norm_le_sum_coords {n : ℕ} (u : E n) : ‖u‖ ≤ ∑ i, ‖u i‖ := by
  classical
  have hu : (∑ i : Fin n, PiLp.single 2 i (u i) : E n) = u := by
    ext j
    simp [WithLp.ofLp_sum, Finset.sum_apply]
  conv_lhs => rw [← hu]
  exact (norm_sum_le _ _).trans_eq (by simp)

private theorem combine_split {k m : ℕ} (A : Rows (k + 1) m) (u : E (k + 1))
    (i : Fin (k + 1)) :
    combine A u = u i • A i + ∑ j : Fin k, u (i.succAbove j) • A (i.succAbove j) := by
  exact i.sum_univ_succAbove (fun j => u j • A j)

private theorem combine_smul {n m : ℕ} (A : Rows n m) (c : ℝ) (u : E n) :
    combine A (c • u) = c • combine A u := by
  simp [combine, Finset.smul_sum, smul_smul]

private theorem combine_single {n m : ℕ} (A : Rows n m) (i : Fin n) :
    combine A (PiLp.single 2 i 1) = A i := by
  classical
  simp [combine, PiLp.single_apply, Finset.sum_ite_eq', ite_smul]

private theorem combine_le_of_rows_le {n m : ℕ} {a : ℝ} (A : Rows n m)
    (hA : ∀ i, ‖A i‖ ≤ a) (u : E n) : ‖combine A u‖ ≤ (n : ℝ) * a * ‖u‖ := by
  calc
    ‖combine A u‖ ≤ ∑ i, ‖u i • A i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖u‖ * a := by
      exact Finset.sum_le_sum fun i _ =>
        (norm_smul _ _).le.trans
          (mul_le_mul (norm_coord_le u i) (hA i) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp [mul_comm, mul_assoc, mul_left_comm]

/-- The selected row lies in a bounded tube about the span of the other rows. -/
private def nearSpan (k m : ℕ) (a b : ℝ) : Set (E m × Rows k m) :=
  {p | ‖p.1‖ < a ∧ ‖p.2‖ < a ∧ ∃ c : Fin k → ℝ, ‖p.1 - ∑ j, c j • p.2 j‖ < b}

private theorem isOpen_nearSpan (k m : ℕ) (a b : ℝ) : IsOpen (nearSpan k m a b) := by
  have h (c : Fin k → ℝ) :
      Continuous (fun p : E m × Rows k m => ‖p.1 - ∑ j, c j • p.2 j‖) := by
    fun_prop
  have heq : nearSpan k m a b =
      {p : E m × Rows k m | ‖p.1‖ < a} ∩ {p | ‖p.2‖ < a} ∩
        ⋃ c : Fin k → ℝ, {p | ‖p.1 - ∑ j, c j • p.2 j‖ < b} := by
    ext p
    simp [nearSpan, and_assoc]
  rw [heq]
  exact ((isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)).inter
      (isOpen_iUnion fun c => isOpen_lt (h c) continuous_const)

private def splitRow {k m : ℕ} (i : Fin (k + 1)) : Rows (k + 1) m ≃ᵐ E m × Rows k m :=
  MeasurableEquiv.piFinSuccAbove (fun _ => E m) i

private theorem splitRow_volume {k m : ℕ} (i : Fin (k + 1)) :
    MeasurePreserving (splitRow (m := m) i) :=
  volume_preserving_piFinSuccAbove (fun _ => E m) i

private theorem splitRow_apply {k m : ℕ} (i : Fin (k + 1)) (A : Rows (k + 1) m) :
    splitRow i A = (A i, fun j => A (i.succAbove j)) := rfl

private theorem region_subset_nearSpan_union {k m : ℕ} {r : ℝ} (hr : 0 < r) :
    region (k + 1) m r ⊆
      ⋃ i : Fin (k + 1), splitRow i ⁻¹' nearSpan k m 2 ((↑(k + 1) : ℝ) * r) := by
  classical
  rintro A ⟨hcontr, u, hu⟩
  have hrows (j : Fin (k + 1)) : ‖A j‖ ≤ 1 := by
    simpa [combine_single, PiLp.norm_single] using hcontr (PiLp.single 2 j (1 : ℝ))
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image (fun j : Fin (k + 1) => ‖u j‖)
    Finset.univ_nonempty
  have hu_bound : ‖u‖ ≤ (↑(k + 1) : ℝ) * ‖u i‖ := by
    refine (norm_le_sum_coords u).trans ?_
    simpa using (Finset.sum_le_sum fun j hj => hi j hj :
      ∑ j : Fin (k + 1), ‖u j‖ ≤ ∑ _j : Fin (k + 1), ‖u i‖)
  have hui : u i ≠ 0 := by
    intro hz
    simp [hz] at hu_bound
    simp [hu_bound, combine] at hu
  let v : E (k + 1) := (u i)⁻¹ • u
  have hvi : v i = 1 := by simp [v, PiLp.smul_apply, hui]
  have hnorm : ‖v‖ ≤ (↑(k + 1) : ℝ) := by
    change ‖(u i)⁻¹ • u‖ ≤ _
    rw [norm_smul, norm_inv, ← div_eq_inv_mul]
    exact (div_le_iff₀ (norm_pos_iff.mpr hui)).mpr hu_bound
  have hv : ‖combine A v‖ < r * ‖v‖ := by
    simp only [v, combine_smul, norm_smul]
    rw [mul_left_comm r]
    exact mul_lt_mul_of_pos_left hu (norm_pos_iff.mpr (inv_ne_zero hui))
  refine mem_iUnion.mpr ⟨i, ?_⟩
  rw [mem_preimage, splitRow_apply]
  refine ⟨(hrows i).trans_lt (by norm_num), ?_, fun j => -v (i.succAbove j), ?_⟩
  · have hb : ‖fun j : Fin k => A (i.succAbove j)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => hrows (i.succAbove j)
    exact hb.trans_lt (by norm_num)
  · simpa only [combine_split A v i, hvi, one_smul, neg_smul, Finset.sum_neg_distrib,
      sub_neg_eq_add, mul_comm r] using hv.trans_le (mul_le_mul_of_nonneg_left hnorm hr.le)

private theorem nearSpan_subset_region {k m : ℕ} {r a : ℝ} (hr : 0 ≤ r)
    (ha : (↑(k + 1) : ℝ) * a = 1) (i : Fin (k + 1)) :
    splitRow i ⁻¹' nearSpan k m a r ⊆ region (k + 1) m r := by
  intro A hA
  rw [mem_preimage, splitRow_apply] at hA
  obtain ⟨hrow, hrest, c, hc⟩ := hA
  refine ⟨fun u => ?_, ?_⟩
  · have hrows : ∀ j, ‖A j‖ ≤ a := by
      refine i.forall_iff_succAbove.mpr ⟨hrow.le, fun j => ?_⟩
      exact (norm_le_pi_norm (fun j : Fin k => A (i.succAbove j)) j).trans hrest.le
    simpa only [ha, one_mul] using combine_le_of_rows_le A hrows u
  · let u : E (k + 1) := WithLp.toLp 2 (i.insertNth (1 : ℝ) (fun j => -c j))
    have hu : u i = 1 := by
      simpa only [u, WithLp.ofLp_toLp] using
        (Fin.insertNth_apply_same (α := fun _ => ℝ) i 1 (fun j => -c j))
    have hu' (j : Fin k) : u (i.succAbove j) = -c j := by
      simpa only [u, WithLp.ofLp_toLp] using
        (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i 1 (fun j => -c j) j)
    have hnorm : 1 ≤ ‖u‖ := by simpa [hu] using norm_coord_le u i
    refine ⟨u, ?_⟩
    rw [combine_split A u i, hu, one_smul]
    simp only [hu', neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    exact hc.trans_le (by simpa using mul_le_mul_of_nonneg_left hnorm hr)

/-- Orthogonal projections give volume-preserving coordinates along and across a subspace. -/
private noncomputable def orthogonalCoordinates {m : ℕ} (W : Submodule ℝ (E m)) :
    E m ≃ᵐ W × Wᗮ :=
  W.orthogonalDecomposition.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 _).symm

private theorem orthogonalCoordinates_volume {m : ℕ} (W : Submodule ℝ (E m)) :
    MeasurePreserving (orthogonalCoordinates W) :=
  W.orthogonalDecomposition.measurePreserving.trans (WithLp.volume_preserving_ofLp _ _)

private def cylinder {m : ℕ} (W : Submodule ℝ (E m)) (a b : ℝ) : Set (E m) :=
  (orthogonalCoordinates W) ⁻¹' (ball 0 a ×ˢ ball 0 b)

private theorem mem_cylinder {m : ℕ} {W : Submodule ℝ (E m)} {a b : ℝ} {v : E m} :
    v ∈ cylinder W a b ↔ ‖W.starProjection v‖ < a ∧ ‖v - W.starProjection v‖ < b := by
  change WithLp.ofLp (W.orthogonalDecomposition v) ∈ ball 0 a ×ˢ ball 0 b ↔ _
  rw [Submodule.orthogonalDecomposition_apply, WithLp.ofLp_toLp]
  simp only [mem_prod, mem_ball_zero_iff]
  change (‖W.starProjection v‖ < a ∧ ‖Wᗮ.starProjection v‖ < b) ↔ _
  rw [Submodule.starProjection_orthogonal_val]

private theorem volume_cylinder {m : ℕ} (W : Submodule ℝ (E m)) (a b : ℝ) :
    volume (cylinder W a b) = volume (ball (0 : W) a) * volume (ball (0 : Wᗮ) b) := by
  rw [cylinder, (orthogonalCoordinates_volume W).measure_preimage
    (measurableSet_ball.prod measurableSet_ball).nullMeasurableSet]
  exact Measure.prod_prod _ _

private theorem volume_cylinder_scale {m : ℕ} (W : Submodule ℝ (E m)) (a : ℝ)
    {b : ℝ} (hb : 0 < b) :
    volume (cylinder W a b) =
      ENNReal.ofReal b ^ Module.finrank ℝ Wᗮ * volume (cylinder W a 1) := by
  rw [volume_cylinder, volume_cylinder, Measure.addHaar_ball_of_pos volume (0 : Wᗮ) hb,
    ENNReal.ofReal_pow hb.le, mul_left_comm]

private theorem cylinder_subset_ball {m : ℕ} (W : Submodule ℝ (E m)) (a b : ℝ) :
    cylinder W a b ⊆ ball 0 (a + b) := by
  intro v hv
  obtain ⟨hproj, hperp⟩ := mem_cylinder.mp hv
  rw [mem_ball_zero_iff]
  calc
    ‖v‖ = ‖(v - W.starProjection v) + W.starProjection v‖ := by rw [sub_add_cancel]
    _ ≤ ‖v - W.starProjection v‖ + ‖W.starProjection v‖ := norm_add_le _ _
    _ < a + b := by linarith

private theorem ball_subset_cylinder {m : ℕ} (W : Submodule ℝ (E m)) {a b t : ℝ}
    (ha : t ≤ a) (hb : t ≤ b) : ball 0 t ⊆ cylinder W a b := by
  intro v hv
  rw [mem_ball_zero_iff] at hv
  rw [mem_cylinder, ← Submodule.starProjection_orthogonal_val]
  exact ⟨((W.norm_starProjection_apply_le v).trans_lt hv).trans_le ha,
    ((Wᗮ.norm_starProjection_apply_le v).trans_lt hv).trans_le hb⟩

private theorem nearSpan_slice_subset_cylinder {k m : ℕ} (B : Rows k m) (a b : ℝ) :
    {v | (v, B) ∈ nearSpan k m a b} ⊆ cylinder (Submodule.span ℝ (range B)) a b := by
  rintro v ⟨hv, -, c, hc⟩
  let W := Submodule.span ℝ (range B)
  let w := ∑ j : Fin k, c j • B j
  have hw : w ∈ W := (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c, rfl⟩
  rw [mem_cylinder, ← Submodule.starProjection_orthogonal_val]
  refine ⟨(W.norm_starProjection_apply_le v).trans_lt hv, ?_⟩
  have heq : Wᗮ.starProjection (v - w) = Wᗮ.starProjection v := by
    rw [map_sub, Submodule.starProjection_orthogonal_apply_eq_zero hw, sub_zero]
  rw [← heq]
  exact (Wᗮ.norm_starProjection_apply_le (v - w)).trans_lt hc

private theorem cylinder_subset_nearSpan_slice {k m : ℕ} (B : Rows k m) {a b t : ℝ}
    (hB : ‖B‖ < a) (ht : t + b ≤ a) :
    cylinder (Submodule.span ℝ (range B)) t b ⊆ {v | (v, B) ∈ nearSpan k m a b} := by
  intro v hv
  let W := Submodule.span ℝ (range B)
  have hnorm := mem_ball_zero_iff.mp (cylinder_subset_ball W t b hv)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (W.starProjection_apply_mem v)
  exact ⟨hnorm.trans_le ht, hB, c, hc ▸ (mem_cylinder.mp hv).2⟩

private theorem volume_nearSpan {k m : ℕ} (a b : ℝ) :
    volume (nearSpan k m a b) = ∫⁻ B : Rows k m, volume {v | (v, B) ∈ nearSpan k m a b} :=
  Measure.prod_apply_symm (isOpen_nearSpan k m a b).measurableSet

/-- Every slice has codimension at least the ambient dimension minus the number of fixed rows. -/
private theorem volume_nearSpan_le {k m : ℕ} (a : ℝ) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    volume (nearSpan k m a b) ≤ volume (ball (0 : Rows k m) a) *
      (volume (ball (0 : E m) (a + 1)) * ENNReal.ofReal b ^ (m - k)) := by
  classical
  rw [volume_nearSpan]
  let base := ball (0 : Rows k m) a
  let c := volume (ball (0 : E m) (a + 1)) * ENNReal.ofReal b ^ (m - k)
  calc
    _ ≤ ∫⁻ B, base.indicator (fun _ => c) B := by
      apply lintegral_mono
      intro B
      by_cases hB : B ∈ base
      · rw [indicator_of_mem hB]
        let W := Submodule.span ℝ (range B)
        have hW : Module.finrank ℝ W ≤ k := by
          simpa only [Fintype.card_fin, Set.finrank, W] using (finrank_range_le_card (R := ℝ) B)
        have hdim := W.finrank_add_finrank_orthogonal.trans finrank_euclideanSpace_fin
        have hcodim : m - k ≤ Module.finrank ℝ Wᗮ := by omega
        calc
          _ ≤ volume (cylinder W a b) := measure_mono (nearSpan_slice_subset_cylinder B a b)
          _ = ENNReal.ofReal b ^ Module.finrank ℝ Wᗮ * volume (cylinder W a 1) :=
            volume_cylinder_scale W a hb
          _ ≤ c := by
            dsimp only [c]
            rw [mul_comm (volume (ball (0 : E m) (a + 1)))]
            exact mul_le_mul' (pow_le_pow_right_of_le_one' (ENNReal.ofReal_le_one.mpr hb') hcodim)
              (measure_mono (cylinder_subset_ball W a 1))
      · rw [indicator_of_notMem hB]
        have hslice : {v | (v, B) ∈ nearSpan k m a b} = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun _ hv => hB (mem_ball_zero_iff.mpr hv.2.1)
        simp [hslice]
    _ = _ := by
      rw [lintegral_indicator_const (measurableSet_ball : MeasurableSet base), mul_comm]

private def independentBase (k m : ℕ) (a : ℝ) : Set (Rows k m) :=
  ball 0 a ∩ {B | LinearIndependent ℝ B}

private theorem isOpen_independentBase (k m : ℕ) (a : ℝ) :
    IsOpen (independentBase k m a) :=
  isOpen_ball.inter isOpen_setOfPred_linearIndependent

private theorem independentBase_nonempty {k m : ℕ} (hkm : k ≤ m) {a : ℝ} (ha : 0 < a) :
    (independentBase k m a).Nonempty := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let B : Rows k m := fun i => b (Fin.castLE hkm i)
  have hB : LinearIndependent ℝ B := b.toBasis.linearIndependent.comp _ (Fin.castLE_injective hkm)
  have ht : 0 < a / 2 := by positivity
  let t : ℝˣ := Units.mk0 (a / 2) ht.ne'
  refine ⟨fun i => (a / 2) • B i, ?_, ?_⟩
  · rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg ht.le).mpr fun i => ?_) (by linarith)
    simp [B, norm_smul, b.norm_eq_one, Real.norm_eq_abs, abs_of_pos ha]
  · exact hB.units_smul (fun _ => t)

/-- Independent fixed rows give slices of exactly the required codimension. -/
private theorem volume_nearSpan_ge {k m : ℕ} {a r : ℝ} (hr : 0 < r) (hr' : r < a / 2) :
    volume (independentBase k m a) * volume (ball (0 : E m) (min (a / 2) 1)) *
        ENNReal.ofReal r ^ (m - k) ≤ volume (nearSpan k m a r) := by
  classical
  rw [volume_nearSpan]
  let base := independentBase k m a
  let t := a / 2
  let c := ENNReal.ofReal r ^ (m - k) * volume (ball (0 : E m) (min t 1))
  calc
    _ = ∫⁻ B, base.indicator (fun _ => c) B := by
      rw [lintegral_indicator_const (isOpen_independentBase k m a).measurableSet]
      dsimp only [base, c, t]
      ac_rfl
    _ ≤ _ := by
      apply lintegral_mono
      intro B
      by_cases hB : B ∈ base
      · rw [indicator_of_mem hB]
        let W := Submodule.span ℝ (range B)
        have hW : Module.finrank ℝ W = k := by
          simpa only [Fintype.card_fin] using finrank_span_eq_card hB.2
        have hdim := W.finrank_add_finrank_orthogonal.trans finrank_euclideanSpace_fin
        have hcodim : Module.finrank ℝ Wᗮ = m - k := by omega
        calc
          c ≤ ENNReal.ofReal r ^ (m - k) * volume (cylinder W t 1) :=
            mul_le_mul' le_rfl
              (measure_mono (ball_subset_cylinder W (min_le_left _ _) (min_le_right _ _)))
          _ = volume (cylinder W t r) := by rw [volume_cylinder_scale W t hr, hcodim]
          _ ≤ _ := measure_mono (cylinder_subset_nearSpan_slice B
            (mem_ball_zero_iff.mp hB.1) (by dsimp only [t]; linarith))
      · rw [indicator_of_notMem hB]
        exact zero_le

private theorem volume_splitRow_preimage {k m : ℕ} (i : Fin (k + 1)) (a b : ℝ) :
    volume (splitRow i ⁻¹' nearSpan k m a b) = volume (nearSpan k m a b) :=
  (splitRow_volume i).measure_preimage (isOpen_nearSpan k m a b).measurableSet.nullMeasurableSet

private theorem volume_region_upper (k m : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ r : ℝ, 0 < r → r < ε →
        volume (region (k + 1) m r) ≤ C * ENNReal.ofReal r ^ (m - k) := by
  let N : ℝ := ((k + 1 : ℕ) : ℝ)
  let C := (↑(k + 1) : ℝ≥0∞) * volume (ball (0 : Rows k m) 2) *
    volume (ball (0 : E m) 3) * ENNReal.ofReal N ^ (m - k)
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨C, ?_, N⁻¹, inv_pos.mpr hN, ?_⟩
  · exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne)
        measure_ball_lt_top.ne) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  · intro r hr hr'
    have hNr : N * r < 1 := (mul_lt_mul_of_pos_left hr' hN).trans_eq (mul_inv_cancel₀ hN.ne')
    calc
      volume (region (k + 1) m r) ≤
          ∑' i : Fin (k + 1), volume (splitRow i ⁻¹' nearSpan k m 2 (N * r)) :=
        (measure_mono (region_subset_nearSpan_union hr)).trans (measure_iUnion_le _)
      _ = (↑(k + 1) : ℝ≥0∞) * volume (nearSpan k m 2 (N * r)) := by
        simp only [volume_splitRow_preimage, tsum_fintype, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (↑(k + 1) : ℝ≥0∞) * (volume (ball (0 : Rows k m) 2) *
          (volume (ball (0 : E m) (2 + 1)) * ENNReal.ofReal (N * r) ^ (m - k))) :=
        mul_le_mul' le_rfl (volume_nearSpan_le 2 (mul_pos hN hr) hNr.le)
      _ = C * ENNReal.ofReal r ^ (m - k) := by
        rw [show (2 : ℝ) + 1 = 3 by norm_num, ENNReal.ofReal_mul hN.le, mul_pow]
        dsimp only [C]
        ac_rfl

private theorem volume_region_lower {k m : ℕ} (hkm : k ≤ m) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ r : ℝ, 0 < r → r < ε →
        c * ENNReal.ofReal r ^ (m - k) ≤ volume (region (k + 1) m r) := by
  let N : ℝ := ((k + 1 : ℕ) : ℝ)
  let a := N⁻¹
  let base := independentBase k m a
  let smallBall := ball (0 : E m) (min (a / 2) 1)
  have hN : 0 < N := by dsimp [N]; positivity
  have ha : 0 < a := inv_pos.mpr hN
  have hbase := (isOpen_independentBase k m a).measure_pos volume (independentBase_nonempty hkm ha)
  have hsmall := Metric.measure_ball_pos (volume : Measure (E m)) 0
    (lt_min (half_pos ha) zero_lt_one)
  have hbase_fin : volume base < ∞ :=
    (measure_mono inter_subset_left).trans_lt measure_ball_lt_top
  refine ⟨volume base * volume smallBall, ENNReal.mul_pos hbase.ne' hsmall.ne',
    ENNReal.mul_ne_top hbase_fin.ne measure_ball_lt_top.ne, a / 2, half_pos ha, ?_⟩
  intro r hr hr'
  calc
    _ ≤ volume (nearSpan k m a r) := volume_nearSpan_ge hr hr'
    _ = volume (splitRow (0 : Fin (k + 1)) ⁻¹' nearSpan k m a r) :=
      (volume_splitRow_preimage _ _ _).symm
    _ ≤ _ := measure_mono (nearSpan_subset_region hr.le (mul_inv_cancel₀ hN.ne') 0)

end OMA.Mo254843

open OMA.S_mo_254843 (Rows region)
open OMA.Mo254843

theorem OMA.solution : type_of% @OMA.S_mo_254843.main := by
  intro n m hn hnm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hkm : k ≤ m := by omega
  have hexponent : (m : ℝ) - ((k + 1 : ℕ) : ℝ) + 1 = ((m - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hkm, Nat.cast_add, Nat.cast_one]
    ring
  rw [hexponent]
  constructor
  · obtain ⟨U, hU, ε, hε, hbound⟩ := volume_region_upper k m
    have hU' : U ≤ ENNReal.ofReal (U.toReal + 1) := by
      calc
        U = ENNReal.ofReal U.toReal := (ENNReal.ofReal_toReal hU).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
    refine ⟨U.toReal + 1, ε, by positivity, hε, fun r hr hr' => (hbound r hr hr').trans ?_⟩
    rw [Real.rpow_natCast, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr.le]
    exact mul_le_mul' hU' le_rfl
  · intro d hd
    by_contra! hgt
    obtain ⟨C, ε, hC, hε, hbound⟩ := hd
    obtain ⟨c, hc, hc_fin, δ, hδ, hlower⟩ := volume_region_lower hkm
    let D : ℝ := ((m - k : ℕ) : ℝ)
    have hgt' : 0 < d - D := sub_pos.mpr hgt
    have hc' : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hc_fin
    let t : ℝ := (c.toReal / C) ^ (d - D)⁻¹
    have ht : 0 < t := by dsimp [t]; positivity
    obtain ⟨r, hr, hrt⟩ := exists_between (lt_min (lt_min hε hδ) ht)
    obtain ⟨hr_both, hr_t⟩ := lt_min_iff.mp hrt
    obtain ⟨hrε, hrδ⟩ := lt_min_iff.mp hr_both
    have hsmall : r ^ (d - D) < c.toReal / C :=
      (Real.rpow_lt_rpow hr.le hr_t hgt').trans_eq
        (Real.rpow_inv_rpow (by positivity) hgt'.ne')
    have hcompare : ENNReal.ofReal (c.toReal * r ^ D) ≤ ENNReal.ofReal (C * r ^ d) := by
      have hrD : r ^ D = r ^ (m - k : ℕ) := Real.rpow_natCast _ _
      rw [hrD, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc_fin,
        ENNReal.ofReal_pow hr.le]
      exact (hlower r hr hrδ).trans (hbound r hr hrε)
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcompare
    have hfactor : r ^ (d - D) * r ^ D = r ^ d := by
      rw [← Real.rpow_add hr, sub_add_cancel]
    have hdivide : c.toReal ≤ C * r ^ (d - D) := by
      apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hr D)
      rwa [mul_assoc, hfactor]
    exact ((lt_div_iff₀ hC).mp hsmall).not_ge (by simpa only [mul_comm C] using hdivide)
