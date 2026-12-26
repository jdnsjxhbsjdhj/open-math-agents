import OMAStatements.S_mo_79378

open MeasureTheory Set
open scoped Pointwise ENNReal

private lemma scaled_displacement_mem_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x y : E} {t r : ℝ} (ht : 0 < t) (h : dist y x < t * r) :
    t⁻¹ • (y - x) ∈ Metric.ball (0 : E) r := by
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr ht), ← dist_eq_norm, ← div_eq_inv_mul]
  exact (div_lt_iff₀ ht).2 (by simpa only [mul_comm] using h)

private lemma inner_ball_subset_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {r t : ℝ} (hK : Convex ℝ K)
    (hball : Metric.ball 0 r ⊆ K) (ht : 0 < t) (ht₁ : t < 1)
    {x : E} (hx : x ∈ (1 - t) • K) :
    Metric.ball x (t * r) ⊆ interior K := by
  obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hx
  apply Metric.isOpen_ball.subset_interior_iff.mpr
  intro y hy
  have hw := hball (scaled_displacement_mem_ball ht (Metric.mem_ball.mp hy))
  have hm := hK hz hw (sub_nonneg.mpr ht₁.le) ht.le (sub_add_cancel 1 t)
  rwa [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel] at hm

private lemma outer_mem_of_dist_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {r t : ℝ} (hK : Convex ℝ K)
    (hball : Metric.ball 0 r ⊆ K) (ht : 0 < t)
    {x y : E} (hx : x ∈ K) (h : dist y x < t * r) :
    y ∈ (1 + t) • K := by
  obtain ⟨z, hz, heq⟩ :=
    hK.exists_mem_add_smul_eq hx (hball (scaled_displacement_mem_ball ht h)) zero_le_one ht.le
  rw [one_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel] at heq
  exact Set.mem_smul_set.mpr ⟨z, hz, heq⟩

theorem OMA.solution : type_of% @OMA.S_mo_79378.main := by
  intro E ι _ _ _ _ _ μ _ K C P I r δ v hK hConv hr hball hv hmeas hvol hdisj
    hcover hdiam hP hI
  classical
  dsimp only
  let n := Module.finrank ℝ E
  let cells (F : Finset ι) := ⋃ i ∈ F, C i
  have cells_volume (F : Finset ι) : μ.real (cells F) = (F.card : ℝ) * v := by
    dsimp only [cells]
    rw [measureReal_biUnion_finset₀ (fun _ _ _ _ hij => hdisj hij)
      (fun i _ => (hmeas i).nullMeasurableSet) (fun i _ => (hvol i).1)]
    simp [fun i => (hvol i).2, nsmul_eq_mul]
  have zero_mem : (0 : E) ∈ K := hball (Metric.mem_ball_self hr)
  have K_volume_pos : 0 < μ.real K :=
    ENNReal.toReal_pos
      ((Metric.measure_ball_pos μ 0 hr).trans_le (measure_mono hball)).ne'
      hK.measure_ne_top
  have dilate_volume {s : ℝ} (hs : 0 ≤ s) : μ.real (s • K) = s ^ n * μ.real K := by
    rw [measureReal_def, Measure.addHaar_smul_of_nonneg μ hs K, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hs _), measureReal_def]
  have bound (t : ℝ) (ht : 0 < t) (ht₁ : t < 1) (hδ : δ < t * r) :
      0 < I.card ∧ (P.card : ℝ) * (1 - t) ^ n ≤
        (I.card : ℝ) * ((1 + t) ^ n - (1 - t) ^ n) := by
    let inner := (1 - t) • K
    let outer := (1 + t) • K
    have inner_ball {x : E} (hx : x ∈ inner) : Metric.ball x (t * r) ⊆ interior K :=
      inner_ball_subset_interior hConv hball ht ht₁ hx
    have inner_subset : inner ⊆ K := fun _ hx =>
      interior_subset (inner_ball hx (Metric.mem_ball_self (mul_pos ht hr)))
    have inner_outer : inner ⊆ outer := fun _ hx =>
      hConv.mem_smul_of_zero_mem zero_mem (inner_subset hx) (by linarith)
    -- Every cell meeting the inner dilation lies in the interior.
    have inner_cell {i : ι} {x : E} (hx : x ∈ inner) (hxi : x ∈ C i) :
        C i ⊆ interior K := fun y hy =>
      inner_ball hx (Metric.mem_ball.mpr ((hdiam i y hy x hxi).trans_lt hδ))
    have cover_inner : inner ⊆ cells I := by
      intro x hx
      obtain ⟨i, hi⟩ := hcover x (inner_subset hx)
      exact mem_iUnion₂.mpr ⟨i, (hI i).2 ((inner_cell hx hi).trans interior_subset), hi⟩
    -- Boundary cells lie in the outer dilation and avoid the inner dilation.
    have cover_boundary : cells P ⊆ outer \ inner := by
      intro y hy
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy
      obtain ⟨x, hxi, hxf⟩ := (hP i).1 hi
      have hxK : x ∈ K := hK.isClosed.closure_eq ▸ frontier_subset_closure hxf
      refine ⟨outer_mem_of_dist_lt hConv hball ht hxK ((hdiam i y hyi x hxi).trans_lt hδ), ?_⟩
      intro hyInner
      exact hxf.2 (inner_cell hyInner hyi hxi)
    have inner_volume : (1 - t) ^ n * μ.real K ≤ (I.card : ℝ) * v := by
      have hIK : cells I ⊆ K := by
        intro x hx
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
        exact (hI i).1 hi hxi
      simpa only [inner, dilate_volume (sub_nonneg.mpr ht₁.le), cells_volume] using
        measureReal_mono (μ := μ) cover_inner (measure_ne_top_of_subset hIK hK.measure_ne_top)
    have boundary_volume :
        (P.card : ℝ) * v ≤ ((1 + t) ^ n - (1 - t) ^ n) * μ.real K := by
      have ho : IsCompact outer := hK.smul (1 + t)
      have hi : MeasurableSet inner := (hK.smul (1 - t)).isClosed.measurableSet
      have h := measureReal_mono (μ := μ) cover_boundary
        (measure_ne_top_of_subset sdiff_subset ho.measure_ne_top)
      rw [cells_volume, measureReal_sdiff inner_outer hi ho.measure_ne_top] at h
      simpa only [outer, inner, dilate_volume (by linarith : 0 ≤ 1 + t),
        dilate_volume (sub_nonneg.mpr ht₁.le), sub_mul] using h
    have ha : 0 < (1 - t) ^ n := pow_pos (sub_pos.mpr ht₁) _
    have hd : 0 ≤ (1 + t) ^ n - (1 - t) ^ n :=
      sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr ht₁.le) (by linarith) _)
    constructor
    · by_contra! h
      rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at inner_volume
      exact (mul_pos ha K_volume_pos).not_ge inner_volume
    · apply le_of_mul_le_mul_right _ hv
      calc
        (P.card : ℝ) * (1 - t) ^ n * v = ((P.card : ℝ) * v) * (1 - t) ^ n := by ring
        _ ≤ (((1 + t) ^ n - (1 - t) ^ n) * μ.real K) * (1 - t) ^ n :=
          mul_le_mul_of_nonneg_right boundary_volume ha.le
        _ = ((1 - t) ^ n * μ.real K) * ((1 + t) ^ n - (1 - t) ^ n) := by ring
        _ ≤ ((I.card : ℝ) * v) * ((1 + t) ^ n - (1 - t) ^ n) :=
          mul_le_mul_of_nonneg_right inner_volume hd
        _ = (I.card : ℝ) * ((1 + t) ^ n - (1 - t) ^ n) * v := by ring
  refine ⟨bound, ?_⟩
  intro hn hδ
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let t : ℝ := 1 / (4 * (n : ℝ))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : t < 1 := by
    dsimp [t]
    exact (div_lt_iff₀ (by positivity)).2 (by linarith)
  have hnt : (n : ℝ) * t = 1 / 4 := by
    dsimp [t]
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hδt : δ < t * r := by
    have hden : 0 < 8 * (n : ℝ) := by positivity
    apply hδ.trans_lt
    apply (div_lt_iff₀ hden).2
    calc
      r < 2 * r := by linarith
      _ = t * r * (8 * (n : ℝ)) := by linear_combination -8 * r * hnt
  have hlow : (3 / 4 : ℝ) ≤ (1 - t) ^ n := by
    have h := one_add_mul_sub_le_pow (a := 1 - t) (by linarith : -1 ≤ 1 - t) n
    linarith only [h, hnt]
  have hproduct : (1 - t) ^ n * (1 + t) ^ n ≤ 1 := by
    have hbase : 0 ≤ (1 - t) * (1 + t) :=
      mul_nonneg (sub_nonneg.mpr ht₁.le) (by linarith)
    have hbase' : (1 - t) * (1 + t) ≤ 1 := by nlinarith [sq_nonneg t]
    rw [← mul_pow]
    simpa only [one_pow] using pow_le_pow_left₀ hbase hbase' n
  have hhigh : (1 + t) ^ n ≤ 2 * (1 - t) ^ n := by
    have h := mul_le_mul_of_nonneg_right hlow (pow_nonneg (by linarith : 0 ≤ 1 + t) n)
    linarith only [h, hproduct, hlow]
  have h := (bound t ht ht₁ hδt).2
  have h' := mul_le_mul_of_nonneg_left (show (1 + t) ^ n - (1 - t) ^ n ≤
    (1 - t) ^ n by linarith) (Nat.cast_nonneg I.card : 0 ≤ (I.card : ℝ))
  exact_mod_cast le_of_mul_le_mul_right (h.trans h') (pow_pos (sub_pos.mpr ht₁) n)
