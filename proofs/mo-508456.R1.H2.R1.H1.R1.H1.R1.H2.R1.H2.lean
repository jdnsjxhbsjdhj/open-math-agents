import OMAReductions.R_mo_508456_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_508456_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2

open MeasureTheory Set Filter Topology

/-- Lebesgue density: a uniform proportion in each interval forces full measure. -/
theorem density (G : Set ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ a b : ℝ, 0 < a → a < b → b < 1 → ∃ W : Set ℝ, MeasurableSet W ∧ W ⊆ G ∩ Ico a b ∧
      c * (b - a) ≤ volume.real W) : volume (Ioo (0 : ℝ) 1 \ G) = 0 := by
  by_contra hne
  obtain ⟨t, ⟨⟨ht0, ht1⟩, -⟩, ht⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne
    (Besicovitch.ae_tendsto_measure_inter_div volume _)
  obtain ⟨r, hr1, hr0, hr2⟩ := ((ht.eventually (lt_mem_nhds (ENNReal.ofReal_lt_one.2
    (sub_lt_self 1 hc)))).and (Ioo_mem_nhdsGT (lt_min ht0 (sub_pos.2 ht1)))).exists
  have hr3 := lt_min_iff.1 hr2
  obtain ⟨W, hWm, hWs, hWv⟩ := h (t - r) (t + r) (by linarith) (by linarith) (by linarith)
  rw [Real.closedBall_eq_Icc, Real.volume_Icc] at hr1
  have hWI : W ⊆ Icc (t - r) (t + r) := fun u hu ↦ Ico_subset_Icc_self (hWs hu).2
  have hsub : (Ioo 0 1 \ G) ∩ Icc (t - r) (t + r) ⊆ Icc (t - r) (t + r) \ W :=
    fun u hu ↦ ⟨hu.2, fun hw ↦ hu.1.2 (hWs hw).1⟩
  refine hr1.not_ge (ENNReal.div_le_of_le_mul ((measure_mono hsub).trans ?_))
  rw [← ENNReal.ofReal_mul' (by linarith),
    ← ofReal_measureReal (((measure_mono diff_subset).trans_lt measure_Icc_lt_top).ne),
    measureReal_diff hWI hWm (h₁ := measure_Icc_lt_top.ne), Real.volume_real_Icc_of_le (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)


/-- Points near a fraction with denominator `q` form a small part of each interval. -/
theorem near_bound (A B ε q : ℝ) (hq : 0 < q) (hAB : A ≤ B) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    volume.real (Icc A B ∩ {t : ℝ | ∃ m : ℤ, |q * t - m| ≤ ε}) ≤ 2 * ε * ((B - A) + 3 / q) := by
  set F := Finset.Icc ⌈A * q - ε⌉ ⌊B * q + ε⌋ with hF
  have cover : Icc A B ∩ {t : ℝ | ∃ m : ℤ, |q * t - m| ≤ ε} ⊆
      ⋃ m ∈ F, Icc (((m : ℝ) - ε) / q) (((m : ℝ) + ε) / q) := by
    rintro t ⟨⟨h1, h2⟩, m, hm⟩
    have h3 := abs_le.1 hm
    have h4 := mul_le_mul_of_nonneg_right h1 hq.le
    have h5 := mul_le_mul_of_nonneg_right h2 hq.le
    exact mem_iUnion₂.2 ⟨m, Finset.mem_Icc.2 ⟨Int.ceil_le.2 (by linarith),
      Int.le_floor.2 (by linarith)⟩, (div_le_iff₀ hq).2 (by linarith), (le_div_iff₀ hq).2 (by linarith)⟩
  have hfin : volume (⋃ m ∈ F, Icc (((m : ℝ) - ε) / q) (((m : ℝ) + ε) / q)) ≠ ⊤ :=
    (measure_biUnion_lt_top (Finset.finite_toSet _) (fun _ _ ↦ measure_Icc_lt_top)).ne
  have h2 := measureReal_biUnion_finset_le (μ := (volume : Measure ℝ)) F
    (fun m : ℤ ↦ Icc (((m : ℝ) - ε) / q) (((m : ℝ) + ε) / q))
  have h3 (m : ℤ) : volume.real (Icc (((m : ℝ) - ε) / q) (((m : ℝ) + ε) / q)) = 2 * ε / q := by
    rw [Real.volume_real_Icc_of_le (by gcongr; linarith)]
    ring
  simp only [h3, Finset.sum_const, nsmul_eq_mul] at h2
  have hcard : (F.card : ℝ) ≤ (B - A) * q + 3 := by
    have h4 := Int.floor_le (B * q + ε)
    have h5 := Int.le_ceil (A * q - ε)
    have h6 := mul_le_mul_of_nonneg_right hAB hq.le
    rw [hF, Int.card_Icc, ← Int.cast_natCast, Int.toNat_eq_max]
    push_cast
    exact max_le (by linarith) (by linarith)
  calc _ ≤ _ := (measureReal_mono cover hfin).trans h2
    _ ≤ ((B - A) * q + 3) * (2 * ε / q) := by gcongr
    _ = _ := by field_simp

/-- Distinct fractions repel. -/
theorem repel (r s : ℚ) (h : r ≠ s) : 1 / ((r.den : ℝ) * s.den) ≤ |(r : ℝ) - s| := by
  have e : (r : ℝ) - s = ((r.num * s.den - s.num * r.den : ℤ) : ℝ) / (r.den * s.den) := by
    rw [Rat.cast_def r, Rat.cast_def s]; push_cast; field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < r.den * s.den)]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast Int.one_le_abs (sub_ne_zero_of_ne (mt Rat.eq_iff_mul_eq_mul.2 h)))
    (by positivity)

theorem finite_fractions (A B : ℝ) (Q : ℕ) :
    {r : ℚ | r.den ≤ Q ∧ (r : ℝ) ∈ Icc A B}.Finite := by
  refine (((Finset.range (Q + 1)).biUnion fun d ↦ (Finset.Icc ⌈A * d⌉ ⌊B * d⌋).image
    fun m : ℤ ↦ (m : ℚ) / d).finite_toSet).subset ?_
  rintro r ⟨h1, h2, h3⟩
  have hd : (0 : ℝ) < r.den := by positivity
  have e : (r.num : ℝ) = r * r.den := by exact_mod_cast r.mul_den_eq_num.symm
  exact Finset.mem_biUnion.2 ⟨r.den, Finset.mem_range.2 (by omega), Finset.mem_image.2
    ⟨r.num, Finset.mem_Icc.2 ⟨Int.ceil_le.2 (by nlinarith), Int.le_floor.2 (by nlinarith)⟩,
      Rat.num_div_den r⟩⟩

/-- Fractions with denominators in `(Q / 8, Q]` have Dirichlet neighbourhoods of large total length. -/
theorem farey (lam : ℝ) (hlam : 0 < lam) : ∃ Q1 : ℕ, ∀ Q : ℕ, Q1 ≤ Q → ∀ A B : ℝ, lam ≤ B - A →
    ∃ F : Finset ℚ, (∀ r ∈ F, Q / 8 < r.den ∧ r.den ≤ Q ∧ A + 1 / Q ≤ (r : ℝ) ∧
      (r : ℝ) ≤ B - 1 / Q) ∧ (B - A) / 4 ≤ ∑ r ∈ F, 2 / ((Q : ℝ) * r.den) := by
  obtain ⟨Q2, hQ2⟩ := eventually_atTop.1
    (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).cesaro.eventually
      (gt_mem_nhds (show (0 : ℝ) < lam / 48 by positivity))).and
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (show (0 : ℝ) < lam / 32 by positivity))))
  refine ⟨Q2 + 1, fun Q hQ A B hAB ↦ ?_⟩
  obtain ⟨hharm, hQinv⟩ := hQ2 Q (by omega)
  have hQ0 : (1 : ℝ) ≤ Q := by exact_mod_cast (by omega : 1 ≤ Q)
  have hQp : (0 : ℝ) < Q := by linarith
  have hinv0 : 0 < 1 / (Q : ℝ) := by positivity
  set A2 := A + 2 * (1 / (Q : ℝ)) with hA2
  set B2 := B - 2 * (1 / (Q : ℝ)) with hB2
  have hAB2 : A2 ≤ B2 := by linarith
  have hfinS : {r : ℚ | Q / 8 < r.den ∧ r.den ≤ Q ∧
      (r : ℝ) ∈ Icc (A + 1 / (Q : ℝ)) (B - 1 / Q)}.Finite :=
    (finite_fractions (A + 1 / Q) (B - 1 / Q) Q).subset (fun r hr ↦ hr.2)
  refine ⟨hfinS.toFinset, fun r ↦ hfinS.mem_toFinset.1, ?_⟩
  set F := hfinS.toFinset
  let near (i : ℕ) : Set ℝ := Icc A2 B2 ∩ {t : ℝ | ∃ m : ℤ, |((i : ℝ) + 1) * t - m| ≤ 1 / Q}
  let ball (r : ℚ) : Set ℝ := Metric.closedBall (r : ℝ) (1 / (Q * r.den))
  have cover : Icc A2 B2 ⊆ (⋃ i ∈ Finset.range (Q / 8), near i) ∪ ⋃ r ∈ F, ball r := by
    intro t ht
    obtain ⟨r, hr1, hr2⟩ := Real.exists_rat_abs_sub_le_and_den_le t (n := Q) (by omega)
    have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
    have hr3 : |t - r| ≤ 1 / (Q * r.den) :=
      hr1.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    by_cases hs : r.den ≤ Q / 8
    · left
      have := r.den_pos
      refine mem_iUnion₂.2 ⟨r.den - 1, Finset.mem_range.2 (by omega), ht, r.num, ?_⟩
      have e3 : (r.den : ℝ) * t - r.num = r.den * (t - r) := by
        rw [Rat.cast_def r]; field_simp
      rw [Nat.cast_pred this, sub_add_cancel, e3, abs_mul, Nat.abs_cast, le_div_iff₀ hQp]
      rw [le_div_iff₀ (by positivity)] at hr3
      linarith
    · right
      have hr4 : 1 / ((Q : ℝ) * r.den) ≤ 1 / Q :=
        one_div_le_one_div_of_le hQp (le_mul_of_one_le_right hQp.le hd)
      have hr5 := abs_le.1 hr3
      exact mem_iUnion₂.2 ⟨r, hfinS.mem_toFinset.2 ⟨by omega, hr2, by linarith [ht.1],
        by linarith [ht.2]⟩, (Real.dist_eq t r).trans_le hr3⟩
  have fin1 : volume (⋃ i ∈ Finset.range (Q / 8), near i) ≠ ⊤ :=
    (measure_biUnion_lt_top (Finset.finite_toSet _)
      (fun _ _ ↦ (measure_mono inter_subset_left).trans_lt measure_Icc_lt_top)).ne
  have fin2 : volume (⋃ r ∈ F, ball r) ≠ ⊤ :=
    (measure_biUnion_lt_top (Finset.finite_toSet _) (fun _ _ ↦ measure_closedBall_lt_top)).ne
  have h1 := (measureReal_mono cover (measure_union_ne_top fin1 fin2)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_biUnion_finset_le _ _)
      (measureReal_biUnion_finset_le _ _)))
  have h5 : ∑ r ∈ F, volume.real (ball r) = ∑ r ∈ F, 2 / ((Q : ℝ) * r.den) :=
    Finset.sum_congr rfl fun r _ ↦ by rw [Real.volume_real_closedBall (by positivity)]; ring
  have h6 : ∑ i ∈ Finset.range (Q / 8), volume.real (near i) ≤
      ∑ i ∈ Finset.range (Q / 8), (2 * (1 / Q) * (B - A) + 6 * ((Q : ℝ)⁻¹ * (1 / ((i : ℝ) + 1)))) := by
    refine Finset.sum_le_sum fun i _ ↦ (near_bound A2 B2 (1 / Q) (i + 1) (by positivity) hAB2
      hinv0.le ((div_le_one hQp).2 hQ0)).trans ?_
    have h9 : 2 * (1 / (Q : ℝ)) * (B2 - A2) ≤ 2 * (1 / Q) * (B - A) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h10 : 2 * (1 / (Q : ℝ)) * (3 / ((i : ℝ) + 1)) = 6 * ((Q : ℝ)⁻¹ * (1 / ((i : ℝ) + 1))) := by
      ring
    rw [mul_add, h10]; linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.mul_sum] at h6
  have h8 : (Q : ℝ)⁻¹ * ∑ i ∈ Finset.range (Q / 8), 1 / ((i : ℝ) + 1) ≤ lam / 48 :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.div_le_self _ _)) fun _ _ _ ↦ by positivity) (by positivity)).trans
        hharm.le
  have h9 : ((Q / 8 : ℕ) : ℝ) * (2 * (1 / Q) * (B - A)) ≤ (B - A) / 4 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.cast_div_le (α := ℝ) :
      ((Q / 8 : ℕ) : ℝ) ≤ Q / 8) (mul_nonneg (by positivity) (by linarith))).trans_eq
        (by field_simp; ring)
  rw [Real.volume_real_Icc_of_le hAB2, h5] at h1
  linarith

/-- Near a fraction with denominator `q`, fewer than `q - 1` exceptional points leave a hole. -/
theorem hole (x : ℕ → ℕ) (n a d L : ℕ) (E : Finset ℕ) (α : ℝ) (r : ℚ)
    (hE : E.card < r.den - 1)
    (hx : ∀ i < n, i ∉ E → ∃ j : ℕ, j < L ∧ x i = a + d * j)
    (hα : |(d : ℝ) * α - r| * (L * r.den) ≤ 1 / 4) :
    ∃ l u : ℝ, 0 ≤ l ∧ l ≤ u ∧ u ≤ 1 ∧ (∀ i < n, Int.fract (α * (x i : ℝ)) ∉ Ioo l u) ∧
      u - l = 1 / (2 * (r.den : ℝ)) := by
  classical
  set q := r.den
  have hqR : (0 : ℝ) < q := by exact_mod_cast r.den_pos
  set f := Int.fract ((q : ℝ) * (α * a)) with hf
  have hf0 : 0 ≤ f := Int.fract_nonneg _
  have hf1 : f < 1 := Int.fract_lt_one _
  let T : Finset ℕ := E.image (fun i ↦ ⌊(q : ℝ) * Int.fract (α * (x i : ℝ)) - f⌋.toNat)
  have hT : T.card < (Finset.range (q - 1)).card := by
    rw [Finset.card_range]; exact Finset.card_image_le.trans_lt hE
  obtain ⟨s, hs, hsT⟩ := Finset.exists_mem_notMem_of_card_lt_card hT
  have hsR : (s : ℝ) + 2 ≤ q := by
    have := Finset.mem_range.1 hs
    exact_mod_cast (by omega : s + 2 ≤ q)
  refine ⟨(f + s + 1 / 4) / q, (f + s + 3 / 4) / q, by positivity, ?_, ?_, ?_, ?_⟩
  · apply div_le_div_of_nonneg_right _ hqR.le; linarith
  · rw [div_le_one hqR]; linarith
  · intro i hi hmem
    have h1 := (div_lt_iff₀ hqR).1 hmem.1
    have h2 := (lt_div_iff₀ hqR).1 hmem.2
    by_cases hiE : i ∈ E
    · apply hsT
      refine Finset.mem_image.2 ⟨i, hiE, ?_⟩
      rw [show ⌊(q : ℝ) * Int.fract (α * (x i : ℝ)) - f⌋ = s by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith]
      simp
    · obtain ⟨j, hj, hxj⟩ := hx i hi hiE
      let z : ℤ := ⌊(q : ℝ) * (α * a)⌋ + j * r.num - q * ⌊α * (x i : ℝ)⌋
      have e : (q : ℝ) * Int.fract (α * (x i : ℝ)) - f - z = ((d : ℝ) * α - r) * (j * q) := by
        have e3 : (x i : ℝ) = a + d * j := by exact_mod_cast hxj
        have e4 : (r : ℝ) * q = r.num := by exact_mod_cast r.mul_den_eq_num
        simp only [z, hf, Int.fract]
        push_cast
        rw [e3, ← e4]
        ring
      have hjL : (j : ℝ) ≤ L := by exact_mod_cast hj.le
      have h3 : |(q : ℝ) * Int.fract (α * (x i : ℝ)) - f - z| ≤ 1 / 4 := by
        rw [e, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ j * q by positivity)]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hjL hqR.le)
          (abs_nonneg _)).trans hα
      have h4 := abs_le.1 h3
      have h7 : (s : ℤ) < z := by exact_mod_cast (by linarith : (s : ℝ) < z)
      have h8 : z < (s : ℤ) + 1 := by exact_mod_cast (by linarith : (z : ℝ) < s + 1)
      omega
  · field_simp; ring

end OMA.P_mo_508456_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2

open MeasureTheory Set OMA.P_mo_508456_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_mo_508456_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro x _ _ _ hclus
  refine ⟨1, one_pos, fun k ↦ ?_⟩
  set P : ℕ := 8 * k + 8 with hPd
  have hPR : (8 : ℝ) ≤ P := by exact_mod_cast (by omega : 8 ≤ P)
  obtain ⟨C, hC, hcl⟩ := hclus (16 * P) (by omega)
  have hCR : (1 : ℝ) ≤ C := by exact_mod_cast hC
  set η : ℝ := 1 / (8 * P * C) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 64 := by
    rw [hη]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  refine le_of_eq_of_le (by simp) (measure_mono_ae (ae_le_set.2
    (density _ (η / 4) (by positivity) fun a b ha hab hb ↦ ?_)))
  obtain ⟨Q1, hQ1⟩ := farey (b - a) (by linarith)
  obtain ⟨n, hn, a0, d, hd, E, hE, hx⟩ := hcl (P * (Q1 + 16) + k)
  set Q := n / P
  have hP0 : 0 < P := by omega
  have hQ1Q : Q1 + 16 ≤ Q := (Nat.le_div_iff_mul_le hP0).2 (by linarith)
  have hQn : Q * P ≤ n := Nat.div_mul_le_self n P
  have hnQ : n < P * (Q + 1) := Nat.lt_mul_div_succ n hP0
  have hE16 : 16 * E.card < Q + 1 := Nat.lt_of_mul_lt_mul_right (a := P) (by linarith)
  have hQp : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨F, hF, hsum⟩ := hQ1 Q (by omega) (d * a) (d * b) (by nlinarith)
  let ρ (r : ℚ) : ℝ := η / (Q * r.den)
  have hden (r : ℚ) : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have hρ0 (r : ℚ) : 0 < ρ r := div_pos hη0 (mul_pos hQp (by positivity))
  let I (r : ℚ) : Set ℝ := Ico (((r : ℝ) - ρ r) / d) ((r + ρ r) / d)
  have hI (r : ℚ) (t : ℝ) (ht : t ∈ I r) : |(d : ℝ) * t - r| ≤ ρ r :=
    abs_le.2 ⟨by linarith [(div_le_iff₀ hd0).1 ht.1], by linarith [(lt_div_iff₀ hd0).1 ht.2]⟩
  have hdisj : (F : Set ℚ).PairwiseDisjoint I := by
    intro r hr s hs hrs
    refine disjoint_left.2 fun t h1 h2 ↦ ?_
    have h3 := hI r t h1
    have h4 := hI s t h2
    have h5 := repel r s hrs
    have hrQ : (r.den : ℝ) ≤ Q := by exact_mod_cast (hF r hr).2.1
    have hsQ : (s.den : ℝ) ≤ Q := by exact_mod_cast (hF s hs).2.1
    have hrd := hden r
    have hsd := hden s
    have h6 : |(r : ℝ) - s| ≤ ρ r + ρ s := by
      have := abs_sub_le (r : ℝ) (d * t) s
      rw [abs_sub_comm (r : ℝ) (d * t)] at this
      linarith
    have h7 : ρ r ≤ η * (1 / (r.den * s.den)) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_left hη0.le (by positivity)
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hsQ (by linarith))
    have h8 : ρ s ≤ η * (1 / (r.den * s.den)) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_left hη0.le (by positivity)
        (mul_le_mul_of_nonneg_right hrQ (by linarith))
    have h9 : 0 < 1 / ((r.den : ℝ) * s.den) := by positivity
    nlinarith
  refine ⟨⋃ r ∈ F, I r, Finset.measurableSet_biUnion _ (fun _ _ ↦ measurableSet_Ico), ?_, ?_⟩
  · intro t ht
    obtain ⟨r, hr, htr⟩ := mem_iUnion₂.1 ht
    obtain ⟨hr1, hr2, hr3, hr4⟩ := hF r hr
    have hrd := hden r
    have hrQ : (r.den : ℝ) ≤ Q := by exact_mod_cast hr2
    have h1 := hI r t htr
    have h2 : ρ r < 1 / Q := (div_le_div_of_nonneg_left hη0.le hQp
      (le_mul_of_one_le_right hQp.le hrd)).trans_lt (div_lt_div_of_pos_right (by linarith) hQp)
    have h3 := abs_le.1 h1
    have h4 : a ≤ t := le_of_mul_le_mul_left (by linarith : (d : ℝ) * a ≤ d * t) hd0
    have h5 : t < b := lt_of_mul_lt_mul_left (by linarith : (d : ℝ) * t < d * b) hd0.le
    have hnQR : (n : ℝ) ≤ 2 * Q * P := by
      exact_mod_cast hnQ.le.trans (by nlinarith : P * (Q + 1) ≤ 2 * Q * P)
    have hclose : |(d : ℝ) * t - r| * (((C * n : ℕ) : ℝ) * r.den) ≤ 1 / 4 := by
      calc _ ≤ ρ r * (((C * n : ℕ) : ℝ) * r.den) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = η * (C * n) / Q := by simp only [ρ]; push_cast; field_simp
        _ ≤ η * (C * (2 * Q * P)) / Q := by gcongr
        _ = 1 / 4 := by rw [hη]; field_simp; norm_num
    obtain ⟨l, u, hl, hlu, hu, hemp, hw⟩ :=
      hole x n a0 d (C * n) E t r (by omega) hx hclose
    refine ⟨⟨⟨by linarith, by linarith⟩, n, by omega, l, u, hl, hlu, hu, hemp, ?_⟩, h4, h5⟩
    rw [hw, mul_one_div, lt_div_iff₀ (by positivity)]
    have h6 : (r.den : ℝ) * P ≤ n :=
      (mul_le_mul_of_nonneg_right hrQ (by positivity)).trans (by exact_mod_cast hQn)
    have : (4 * k + 2 : ℝ) < P := by exact_mod_cast (by omega : 4 * k + 2 < P)
    nlinarith
  · rw [measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ico)
      (fun _ _ ↦ measure_Ico_lt_top.ne)]
    have h1 : ∑ r ∈ F, volume.real (I r) = η / d * ∑ r ∈ F, 2 / ((Q : ℝ) * r.den) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h2 := hρ0 r
      have h3 := hden r
      rw [Real.volume_real_Ico_of_le (div_le_div_of_nonneg_right (by linarith) hd0.le)]
      simp only [ρ]
      field_simp
      ring
    rw [h1]
    calc η / 4 * (b - a) = η / d * ((d * b - d * a) / 4) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
