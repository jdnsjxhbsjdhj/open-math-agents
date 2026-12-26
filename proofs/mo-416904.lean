import OMAStatements.S_mo_416904

open OMA.S_mo_416904 MeasureTheory Filter Topology Metric

variable {d : ℕ}

def cube (k : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (WithLp.ofLp) ⁻¹' (Set.univ.pi fun i => Set.Ico ((k i : ℝ) - 1/2) ((k i : ℝ) + 1/2))

lemma cube_vol (k : Fin d → ℤ) : volume (cube k) = 1 := by
  unfold cube
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Real.volume_Ico]
  norm_num

lemma cube_meas (k : Fin d → ℤ) : MeasurableSet (cube k) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage (WithLp.measurable_ofLp 2 _)

lemma cube_disj : Pairwise (Function.onFun Disjoint (cube (d := d))) := by
  intro k l hkl
  rw [Function.onFun, Set.disjoint_left]
  intro x hk hl
  apply hkl
  funext i
  have h1 := hk i (Set.mem_univ i)
  have h2 := hl i (Set.mem_univ i)
  have a : (k i : ℝ) < l i + 1 := by linarith [h1.1, h2.2]
  have b : (l i : ℝ) < k i + 1 := by linarith [h2.1, h1.2]
  have a' : k i < l i + 1 := by exact_mod_cast a
  have b' : l i < k i + 1 := by exact_mod_cast b
  omega

lemma cube_dist (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ cube k) :
    ‖x - vec k‖ ≤ Real.sqrt d / 2 := by
  have : ‖x - vec k‖ ^ 2 ≤ d / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    have : ∀ i, ‖(x - vec k) i‖ ^ 2 ≤ 1/4 := by
      intro i
      have h := hx i (Set.mem_univ i)
      have e : (x - vec k) i = x.ofLp i - k i := rfl
      rw [e, Real.norm_eq_abs, sq_abs]
      nlinarith [h.1, h.2]
    calc ∑ i, ‖(x - vec k) i‖ ^ 2 ≤ ∑ _i : Fin d, (1/4 : ℝ) := Finset.sum_le_sum fun i _ => this i
      _ = d / 4 := by simp; ring
  have h2 : (Real.sqrt d / 2) ^ 2 = d / 4 := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; norm_num
  have h3 : 0 ≤ Real.sqrt d / 2 := by positivity
  exact (sq_le_sq₀ (norm_nonneg _) h3).mp (h2 ▸ this)

lemma finite_ball (R : ℝ) : Set.Finite {k : Fin d → ℤ | ‖vec k‖ ≤ R} := by
  refine Set.Finite.subset (Set.Finite.pi' (t := fun _ => Set.Icc (-⌈R⌉) ⌈R⌉)
    fun _ => Set.finite_Icc _ _) fun k hk i => ?_
  have h1 : ‖(vec k) i‖ ≤ ‖vec k‖ := PiLp.norm_apply_le _ i
  have h2 : |(k i : ℝ)| ≤ R := le_trans h1 hk
  have h3 := abs_le.mp h2
  have h4 := Int.le_ceil R
  constructor
  · have : (-⌈R⌉ : ℝ) ≤ k i := by linarith [h3.1]
    exact_mod_cast this
  · have : (k i : ℝ) ≤ ⌈R⌉ := by linarith [h3.2]
    exact_mod_cast this

lemma vol_ball (r : ℝ) (hr : 0 ≤ r) :
    volume.real (closedBall (0 : EuclideanSpace ℝ (Fin d)) r) = omega d * r ^ d := by
  unfold omega Measure.real
  rw [Measure.addHaar_closedBall' volume _ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, mul_comm]

lemma count (R : ℝ) (hR : 0 ≤ R) :
    let n := Nat.card {k : Fin d → ℤ // ‖vec k‖ ≤ R}
    (Real.sqrt d / 2 ≤ R → omega d * (R - Real.sqrt d / 2) ^ d ≤ n) ∧
      (n : ℝ) ≤ omega d * (R + Real.sqrt d / 2) ^ d := by
  intro n
  have hf := finite_ball (d := d) R
  set s := hf.toFinset with hs
  have hn : n = s.card := by
    rw [hs, ← Set.ncard_eq_toFinset_card _ hf, ← Nat.card_coe_set_eq]
    rfl
  have hU : volume (⋃ k ∈ s, cube k) = (n : ENNReal) := by
    rw [measure_biUnion_finset (cube_disj.set_pairwise _) (fun k _ => cube_meas k)]
    simp [cube_vol, hn]
  have hUr : volume.real (⋃ k ∈ s, cube k) = n := by
    simp [Measure.real, hU]
  constructor
  · intro hc
    rw [← vol_ball _ (by linarith), ← hUr]
    refine measureReal_mono ?_ (by rw [hU]; exact ENNReal.natCast_ne_top _)
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    let k : Fin d → ℤ := fun i => ⌊x.ofLp i + 1/2⌋
    have hk : x ∈ cube k := by
      intro i _
      have h1 := Int.floor_le (x.ofLp i + 1/2)
      have h2 := Int.lt_floor_add_one (x.ofLp i + 1/2)
      constructor
      · simp only [k]; linarith
      · simp only [k]; linarith
    have hks : k ∈ s := by
      rw [hs, hf.mem_toFinset]
      have h1 := cube_dist k x hk
      have h2 : ‖vec k‖ ≤ ‖x‖ + ‖x - vec k‖ := norm_le_norm_add_norm_sub x (vec k)
      show ‖vec k‖ ≤ R
      linarith
    exact Set.mem_biUnion hks hk
  · rw [← vol_ball _ (by positivity), ← hUr]
    refine measureReal_mono ?_ measure_closedBall_lt_top.ne
    refine Set.iUnion₂_subset fun k hk x hx => ?_
    rw [hs, hf.mem_toFinset] at hk
    rw [mem_closedBall_zero_iff]
    have h1 := cube_dist k x hx
    have h2 : ‖x‖ ≤ ‖vec k‖ + ‖x - vec k‖ := norm_le_norm_add_norm_sub' x (vec k)
    have hk' : ‖vec k‖ ≤ R := hk
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_416904.main := by
  intro d _
  have bound : ∀ L T : ℝ, 0 < L → 0 ≤ T →
      let R := L * Real.sqrt T / (2 * Real.pi)
      let c := Real.sqrt d / 2
      (c ≤ R → omega d * (R - c) ^ d ≤ N d L T) ∧ (N d L T : ℝ) ≤ omega d * (R + c) ^ d := by
    intro L T hL hT R c
    have hR : 0 ≤ R := by positivity
    have e : N d L T = Nat.card {k : Fin d → ℤ // ‖vec k‖ ≤ R} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun k => ?_)
      have a : (2 * Real.pi / L) ^ 2 * ‖vec k‖ ^ 2 = (2 * Real.pi / L * ‖vec k‖) ^ 2 := by ring
      have b : 2 * Real.pi / L * ‖vec k‖ ≤ Real.sqrt T ↔ ‖vec k‖ ≤ R := by
        have hp := Real.pi_pos
        simp only [R]
        rw [div_mul_eq_mul_div, div_le_iff₀ hL, le_div_iff₀ (by positivity)]
        constructor <;> intro h <;> linarith
      rw [a, ← b]
      exact (Real.le_sqrt (by positivity) hT).symm
    rw [e]
    exact count R hR
  refine ⟨bound, ?_⟩
  intro ι F L T hL hT hlim
  set R : ι → ℝ := fun i => L i * Real.sqrt (T i) / (2 * Real.pi) with hRdef
  have hR : Tendsto R F atTop := hlim.atTop_div_const (by positivity)
  set c := Real.sqrt d / 2 with hc
  have h0 : Tendsto (fun i => c / R i) F (𝓝 0) := tendsto_const_nhds.div_atTop hR
  have lo : Tendsto (fun i => omega d * (1 - c / R i) ^ d) F (𝓝 (omega d)) := by
    have := ((tendsto_const_nhds (x := (1:ℝ))).sub h0).pow d |>.const_mul (omega d)
    simpa using this
  have hi : Tendsto (fun i => omega d * (1 + c / R i) ^ d) F (𝓝 (omega d)) := by
    have := ((tendsto_const_nhds (x := (1:ℝ))).add h0).pow d |>.const_mul (omega d)
    simpa using this
  have ev : ∀ᶠ i in F, max c 1 ≤ R i := hR.eventually_ge_atTop _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [ev] with i hi'
    have hp : 0 < R i := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hi')
    have := (bound (L i) (T i) (hL i) (hT i)).1 (le_trans (le_max_left _ _) hi')
    change omega d * (1 - c / R i) ^ d ≤ (N d (L i) (T i) : ℝ) / (R i) ^ d
    rw [le_div_iff₀ (pow_pos hp _), mul_assoc, ← mul_pow]
    have e : (1 - c / R i) * R i = R i - c := by field_simp
    rw [e]; exact this
  · filter_upwards [ev] with i hi'
    have hp : 0 < R i := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hi')
    have := (bound (L i) (T i) (hL i) (hT i)).2
    change (N d (L i) (T i) : ℝ) / (R i) ^ d ≤ omega d * (1 + c / R i) ^ d
    rw [div_le_iff₀ (pow_pos hp _), mul_assoc, ← mul_pow]
    have e : (1 + c / R i) * R i = R i + c := by field_simp
    rw [e]; exact this
