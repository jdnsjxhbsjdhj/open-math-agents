import OMAReductions.R_mo_508456_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_508456_R1_H2_R1_H1_R1_H1_R1_H1

open MeasureTheory Set Filter

/-- Multipliers whose dilate by `x` lands in the first `δ` of the circle. -/
def B (x δ : ℝ) : Set ℝ := {t | Int.fract (t * x) < δ}

theorem B_cover (x δ a b : ℝ) (hx : 0 < x) :
    Ico a b ∩ B x δ ⊆ ⋃ m ∈ Finset.Icc ⌊a * x⌋ ⌊b * x⌋, Ico ((m : ℝ) / x) (((m : ℝ) + δ) / x) := by
  rintro t ⟨⟨h1, h2⟩, h3 : Int.fract (t * x) < δ⟩
  exact mem_iUnion₂.2 ⟨⌊t * x⌋, Finset.mem_Icc.2 ⟨Int.floor_le_floor (by nlinarith),
    Int.floor_le_floor (by nlinarith)⟩, (div_le_iff₀ hx).2 (Int.floor_le _),
    (lt_div_iff₀ hx).2 (by linarith [Int.self_sub_floor (t * x)])⟩

theorem card_bound (x a b : ℝ) (hx : 0 < x) (hab : a ≤ b) :
    ((Finset.Icc ⌊a * x⌋ ⌊b * x⌋).card : ℝ) ≤ (b - a) * x + 2 := by
  have := Int.floor_le_floor (by nlinarith : a * x ≤ b * x)
  rw [← Int.cast_natCast, Int.card_Icc_of_le _ _ (by omega)]
  push_cast
  linarith [Int.floor_le (b * x), Int.lt_floor_add_one (a * x)]

theorem interval_bound (x δ a b : ℝ) (hx : 0 < x) (hδ : 0 < δ) (hab : a ≤ b) :
    volume.real (Ico a b ∩ B x δ) ≤ δ * (b - a + 2 * (1 / x)) := by
  have h := measureReal_biUnion_finset_le (μ := volume) (Finset.Icc ⌊a * x⌋ ⌊b * x⌋)
    fun m : ℤ ↦ Ico ((m : ℝ) / x) (((m : ℝ) + δ) / x)
  have e (m : ℤ) : volume.real (Ico ((m : ℝ) / x) (((m : ℝ) + δ) / x)) = δ / x := by
    rw [Real.volume_real_Ico_of_le (by gcongr; linarith)]; ring
  simp only [e, Finset.sum_const, nsmul_eq_mul] at h
  have := mul_le_mul_of_nonneg_right (card_bound x a b hx hab) (div_pos hδ hx).le
  have : ((b - a) * x + 2) * (δ / x) = δ * (b - a + 2 * (1 / x)) := by field_simp
  linarith [measureReal_mono (μ := volume) (B_cover x δ a b hx)
    (measure_biUnion_ne_top (Finset.finite_toSet _) fun _ _ ↦ measure_Ico_lt_top.ne)]

/-- Disjoint unions of `N` half-open intervals. -/
inductive Pieces : ℕ → Set ℝ → Prop
  | empty {N} : Pieces N ∅
  | add {N U a b} : Pieces N U → a ≤ b → Disjoint U (Ico a b) → Pieces (N + 1) (U ∪ Ico a b)

theorem Pieces.fin {N : ℕ} {U : Set ℝ} (h : Pieces N U) : volume U ≠ ⊤ := by
  induction h with
  | empty => simp
  | add _ _ _ ih => exact measure_union_ne_top ih measure_Ico_lt_top.ne

theorem Pieces.bound {N : ℕ} {U : Set ℝ} (h : Pieces N U) (x δ : ℝ) (hx : 0 < x) (hδ : 0 < δ) :
    volume.real (U ∩ B x δ) ≤ δ * (volume.real U + 2 * N * (1 / x)) := by
  induction h with
  | empty => simp; positivity
  | @add N U a b hU hab hd ih =>
    rw [union_inter_distrib_right, measureReal_union hd measurableSet_Ico hU.fin
      measure_Ico_lt_top.ne, Real.volume_real_Ico_of_le hab]
    push_cast
    linarith [measureReal_union_le (μ := volume) (U ∩ B x δ) (Ico a b ∩ B x δ),
      interval_bound x δ a b hx hδ hab]

theorem Pieces.remove {N : ℕ} {U : Set ℝ} (h : Pieces N U) (p q : ℝ) (hpq : p < q) :
    Pieces (N + 1) (U \ Ico p q) := by
  induction h with
  | empty => simp [Pieces.empty]
  | @add N U a b hU hab hd ih =>
    by_cases hin : a < p ∧ q < b
    · convert (hU.add hin.1.le ?_).add hin.2.le ?_ using 1 <;> grind
    · rcases le_or_gt p a with h | h
      · convert ih.add (max_le hab (min_le_right q b)) ?_ using 1 <;> grind
      · convert ih.add (le_min hab h.le) ?_ using 1 <;> grind

theorem Pieces.removeB {N : ℕ} {U : Set ℝ} (h : Pieces N U) (x δ a b : ℝ) (hx : 0 < x)
    (hδ : 0 < δ) (hU : U ⊆ Ico a b) :
    Pieces (N + (Finset.Icc ⌊a * x⌋ ⌊b * x⌋).card) (U \ B x δ) := by
  classical
  have (F : Finset ℤ) : Pieces (N + F.card) (U \ ⋃ m ∈ F, Ico ((m : ℝ) / x) ((m + δ) / x)) := by
    induction F using Finset.induction_on with
    | empty => simpa using h
    | insert m F hm ih =>
      rw [Finset.card_insert_of_notMem hm, Finset.set_biUnion_insert, union_comm, ← Set.sdiff_sdiff]
      exact ih.remove _ _ (by gcongr; linarith)
  convert this (Finset.Icc ⌊a * x⌋ ⌊b * x⌋) using 1
  refine subset_antisymm (Set.sdiff_subset_sdiff_right (iUnion₂_subset fun m _ t ⟨h1, h2⟩ ↦ ?_))
    fun t ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 (B_cover x δ a b hx ⟨hU h1, h3⟩)⟩
  have := (lt_div_iff₀ hx).1 h2
  have : (m : ℝ) ≤ ⌊t * x⌋ := Int.cast_le.2 (Int.le_floor.2 ((div_le_iff₀ hx).1 h1))
  show Int.fract (t * x) < δ
  linarith [Int.self_sub_floor (t * x)]

/-- Survivors after the first `s` dilates. -/
def V (x : ℕ → ℕ) (δ a b : ℝ) (s : ℕ) : Set ℝ :=
  {t | t ∈ Ico a b ∧ ∀ i < s, δ ≤ Int.fract (t * (x i : ℝ))}

theorem V_succ (x : ℕ → ℕ) (δ a b : ℝ) (s : ℕ) :
    V x δ a b (s + 1) = V x δ a b s \ B (x s) δ := by
  ext t
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun i hi ↦ h2 i (by omega)⟩, (h2 s (by omega)).not_gt⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    exacts [h2 i h, not_lt.1 h3]

theorem V_zero (x : ℕ → ℕ) (δ a b : ℝ) : V x δ a b 0 = Ico a b := by
  ext t; simp [V]

theorem V_meas (x : ℕ → ℕ) (δ a b : ℝ) (s : ℕ) : MeasurableSet (V x δ a b s) := by
  induction s with
  | zero => rw [V_zero]; exact measurableSet_Ico
  | succ s ih => rw [V_succ]; exact ih.diff (measurableSet_lt (by fun_prop) measurable_const)

theorem V_pieces (x : ℕ → ℕ) (hp : ∀ i, 0 < x i) (δ a b : ℝ) (hδ : 0 < δ)
    (hab : a ≤ b) (hab1 : b - a ≤ 1) (s : ℕ) :
    ∃ N : ℕ, (N : ℝ) ≤ 1 + 3 * ∑ i ∈ Finset.range s, (x i : ℝ) ∧ Pieces N (V x δ a b s) := by
  induction s with
  | zero => exact ⟨1, by simp, by simpa [V_zero] using Pieces.empty.add hab disjoint_bot_left⟩
  | succ s ih =>
    obtain ⟨N, hN, hP⟩ := ih
    have hx : (1 : ℝ) ≤ x s := by exact_mod_cast hp s
    have := hP.removeB (x s) δ a b (by linarith) hδ fun t ht ↦ ht.1
    rw [← V_succ] at this
    refine ⟨_, ?_, this⟩
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [card_bound (x s) a b (by linarith) hab]

theorem sum_head (x : ℕ → ℕ) (q : ℝ) (hl : ∀ i, q * (x i : ℝ) ≤ (x (i + 1) : ℝ)) (s : ℕ) :
    (q - 1) * ∑ i ∈ Finset.range s, (x i : ℝ) ≤ x s := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ]; linarith [hl s]

theorem sum_tail (x : ℕ → ℕ) (hp : ∀ i, 0 < x i) (q : ℝ)
    (hl : ∀ i, q * (x i : ℝ) ≤ (x (i + 1) : ℝ)) (s l : ℕ) :
    (q - 1) * ∑ i ∈ Finset.range l, 1 / (x (s + i) : ℝ) ≤
      q * (1 / (x s : ℝ) - 1 / (x (s + l) : ℝ)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    have h1 : (0 : ℝ) < x (s + l) := by exact_mod_cast hp _
    have h2 : (0 : ℝ) < x (s + l + 1) := by exact_mod_cast hp _
    have : q * (1 / (x (s + l + 1) : ℝ)) ≤ 1 / (x (s + l) : ℝ) := by
      rw [mul_one_div, div_le_div_iff₀ h2 h1]; linarith [hl (s + l)]
    linarith

theorem block (x : ℕ → ℕ) (hp : ∀ i, 0 < x i) (q : ℝ) (hq : 1 < q)
    (hl : ∀ i, q * (x i : ℝ) ≤ (x (i + 1) : ℝ)) : ∃ D > 0, ∀ δ a b : ℝ, 0 < δ → a ≤ b →
      b - a ≤ 1 → ∀ s l : ℕ, volume.real (V x δ a b s) ≤ volume.real (V x δ a b (s + l)) +
        δ * (l * volume.real (V x δ a b s)) + δ * D := by
  have hq0 : 0 < q - 1 := by linarith
  refine ⟨2 * ((1 + 3 * (q - 1)⁻¹) * ((q - 1)⁻¹ * q)), by positivity,
    fun δ a b hδ hab hab1 s l ↦ ?_⟩
  obtain ⟨N, hN, hP⟩ := V_pieces x hp δ a b hδ hab hab1 s
  have hxs : (1 : ℝ) ≤ x s := by exact_mod_cast hp s
  have key : volume.real (V x δ a b s) ≤ volume.real (V x δ a b (s + l)) +
      δ * (l * volume.real (V x δ a b s)) +
      2 * δ * N * ∑ i ∈ Finset.range l, 1 / (x (s + i) : ℝ) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [← add_assoc, V_succ, Finset.sum_range_succ]
      have := measureReal_union_le (μ := volume) (V x δ a b (s + l) \ B (x (s + l)) δ)
        (V x δ a b (s + l) ∩ B (x (s + l)) δ)
      rw [Set.sdiff_union_inter] at this
      have : volume.real (V x δ a b (s + l) ∩ B (x (s + l)) δ) ≤
          volume.real (V x δ a b s ∩ B (x (s + l)) δ) :=
        measureReal_mono (fun t h ↦ ⟨⟨h.1.1, fun i hi ↦ h.1.2 i (by omega)⟩, h.2⟩)
          (measure_ne_top_of_subset inter_subset_left hP.fin)
      push_cast
      linarith [hP.bound (x (s + l)) δ (by exact_mod_cast hp _) hδ]
  have hNb : (N : ℝ) ≤ (1 + 3 * (q - 1)⁻¹) * x s := by
    linarith [(le_inv_mul_iff₀ hq0).2 (sum_head x q hl s)]
  have hT : ∑ i ∈ Finset.range l, 1 / (x (s + i) : ℝ) ≤ (q - 1)⁻¹ * q * (1 / x s) := by
    linarith [(le_inv_mul_iff₀ hq0).2 (sum_tail x hp q hl s l),
      (by positivity : 0 ≤ (q - 1)⁻¹ * q * (1 / (x (s + l) : ℝ)))]
  have := mul_le_mul hNb hT (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  rw [show (1 + 3 * (q - 1)⁻¹) * x s * ((q - 1)⁻¹ * q * (1 / x s)) =
    (1 + 3 * (q - 1)⁻¹) * ((q - 1)⁻¹ * q) by field_simp] at this
  linarith [mul_le_mul_of_nonneg_left this hδ.le]

/-- Lebesgue density: a uniform proportion in each interval forces full measure. -/
theorem density (G : Set ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ a b : ℝ, 0 < a → a < b → b < 1 → ∃ W : Set ℝ, MeasurableSet W ∧ W ⊆ G ∩ Ico a b ∧
      c * (b - a) ≤ volume.real W) : ENNReal.ofReal 1 ≤ volume G := by
  have : volume (Ioo (0 : ℝ) 1 \ G) = 0 := by
    by_contra hne
    obtain ⟨t, ⟨⟨ht0, ht1⟩, -⟩, hd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne
      (Besicovitch.ae_tendsto_measure_inter_div volume _)
    refine absurd (le_of_tendsto hd (eventually_of_mem (Ioo_mem_nhdsGT
      (lt_min ht0 (sub_pos.2 ht1))) fun r ⟨hr0, hr⟩ ↦ ?_))
      (ENNReal.ofReal_lt_one.2 (by linarith : 1 - c < 1)).not_ge
    have := lt_min_iff.1 hr
    obtain ⟨W, hWm, hWs, hWv⟩ := h (t - r) (t + r) (by linarith) (by linarith) (by linarith)
    rw [Real.volume_closedBall, Real.closedBall_eq_Icc]
    refine ENNReal.div_le_of_le_mul ((measure_mono (t := Icc (t - r) (t + r) \ W)
      fun u hu ↦ ⟨hu.2, fun hw ↦ hu.1.2 (hWs hw).1⟩).trans ?_)
    rw [← ofReal_measureReal ((measure_mono Set.sdiff_subset).trans_lt measure_Icc_lt_top).ne,
      measureReal_sdiff (fun u hu ↦ Ico_subset_Icc_self (hWs hu).2) hWm measure_Icc_lt_top.ne,
      Real.volume_real_Icc_of_le (by linarith), ← ENNReal.ofReal_mul' (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  simpa using measure_mono_ae (ae_le_set.2 this)

end OMA.P_mo_508456_R1_H2_R1_H1_R1_H1_R1_H1

open MeasureTheory Set Filter OMA.P_mo_508456_R1_H2_R1_H1_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_mo_508456_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro x _ hp q hq hl
  obtain ⟨D, hD0, hD⟩ := block x hp q hq hl
  refine ⟨1, one_pos, fun k ↦ density _ ((1 / 2 : ℝ) ^ (4 * k + 4) / 2) (by positivity)
    fun a b ha hab hb ↦ ?_⟩
  obtain ⟨l, hlD, hl0⟩ := (((tendsto_const_div_atTop_nhds_zero_nat D).eventually (gt_mem_nhds
    (mul_pos (by positivity) (sub_pos.2 hab) : 0 < (1 / 2 : ℝ) ^ (4 * k + 4) / 2 * (b - a)))).and
    (eventually_gt_atTop 0)).exists
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl0
  have hsv (j : ℕ) : (1 / 2 : ℝ) ^ j * (b - a) - D / l ≤
      volume.real (V x (1 / (2 * l)) a b (j * l)) := by
    induction j with
    | zero =>
      rw [zero_mul, V_zero, Real.volume_real_Ico_of_le hab.le]
      linarith [div_pos hD0 (by positivity : (0 : ℝ) < l)]
    | succ j ih =>
      have := hD (1 / (2 * l)) a b (by positivity) hab.le (by linarith) (j * l) l
      have e : 1 / (2 * (l : ℝ)) * (l * volume.real (V x (1 / (2 * l)) a b (j * l))) =
        volume.real (V x (1 / (2 * l)) a b (j * l)) / 2 := by field_simp
      have e2 : 1 / (2 * (l : ℝ)) * D = D / l / 2 := by field_simp
      rw [Nat.succ_mul, pow_succ]
      linarith
  refine ⟨V x (1 / (2 * l)) a b ((4 * k + 4) * l), V_meas _ _ _ _ _, fun t ht ↦
    ⟨⟨⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩, (4 * k + 4) * l, by nlinarith, 0,
      1 / (2 * l), le_rfl, by positivity, by rw [div_le_one (by positivity)]; linarith,
      fun i hi hmem ↦ (ht.2 i hi).not_gt hmem.2, ?_⟩, ht.1⟩, by linarith [hsv (4 * k + 4)]⟩
  have : (((4 * k + 4) * l : ℕ) : ℝ) * (1 / (2 * l) - 0) = 2 * k + 2 := by
    push_cast; field_simp; ring
  linarith
