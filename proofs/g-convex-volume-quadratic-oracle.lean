import OMAStatements.S_g_convex_volume_quadratic_oracle

namespace OMA.P_g_convex_volume_quadratic_oracle

open OMA.S_g_convex_volume_quadratic_oracle

private lemma elekes_cover {n : ℕ} {R : ℝ} (hR : 0 < R)
    (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ x ∈ S, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    convexHull ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∪ (S : Set _)) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∪
        ⋃ x ∈ (S : Set (EuclideanSpace ℝ (Fin n))), Metric.closedBall ((1 / 2 : ℝ) • x) (R / 2) := by
  intro y hy
  by_cases hy1 : ‖y‖ ≤ 1
  · left
    simpa [Metric.mem_closedBall, dist_zero_right] using hy1
  · right
    push_neg at hy1
    let H : Set (EuclideanSpace ℝ (Fin n)) := {p | inner ℝ y p < ‖y‖ ^ 2}
    have hHconv : Convex ℝ H := by
      intro p hp q hq a b ha hb hab
      change inner ℝ y (a • p + b • q) < ‖y‖ ^ 2
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have h1 : a * inner ℝ y p + b * inner ℝ y q < a * ‖y‖ ^ 2 + b * ‖y‖ ^ 2 := by
        by_cases ha0 : a = 0
        · subst ha0
          have hb1 : b = 1 := by linarith
          subst hb1
          simpa [H] using hq
        · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hlt1 : a * inner ℝ y p < a * ‖y‖ ^ 2 := mul_lt_mul_of_pos_left hp hapos
          have hle2 : b * inner ℝ y q ≤ b * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left hq.le hb
          linarith
      have h2 : a * ‖y‖ ^ 2 + b * ‖y‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [← add_mul, hab, one_mul]
      linarith
    have hB_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ H := by
      intro p hp
      rw [Metric.mem_closedBall, dist_zero_right] at hp
      change inner ℝ y p < ‖y‖ ^ 2
      have hcs : inner ℝ y p ≤ ‖y‖ * ‖p‖ := real_inner_le_norm y p
      have hmul : ‖y‖ * ‖p‖ ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg y)
      nlinarith
    have hex : ∃ x ∈ S, ‖y‖ ^ 2 ≤ inner ℝ y x := by
      by_contra hall
      push_neg at hall
      have hU_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∪ (S : Set _) ⊆ H :=
        Set.union_subset hB_sub (fun x hx => hall x hx)
      have hyH : y ∈ H := convexHull_min hU_sub hHconv hy
      change inner ℝ y y < ‖y‖ ^ 2 at hyH
      rw [real_inner_self_eq_norm_sq] at hyH
      linarith
    obtain ⟨x, hxS, hxy⟩ := hex
    refine Set.mem_iUnion₂.mpr ⟨x, hxS, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hxR : ‖x‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hS x hxS
    have hsq : ‖y - (1 / 2 : ℝ) • x‖ ^ 2 ≤ (R / 2) ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      nlinarith [norm_nonneg x]
    have hnn : 0 ≤ R / 2 := by linarith
    nlinarith [norm_nonneg (y - (1 / 2 : ℝ) • x)]

private lemma volume_closedBall_scale {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    (MeasureTheory.volume (Metric.closedBall c r)).toReal =
      (r / R) ^ n * (MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := by
  have h1 := MeasureTheory.Measure.addHaar_real_closedBall (μ := MeasureTheory.volume) c hr.le
  have h2 := MeasureTheory.Measure.addHaar_real_closedBall (μ := MeasureTheory.volume)
    (0 : EuclideanSpace ℝ (Fin n)) hR.le
  rw [MeasureTheory.measureReal_def, finrank_euclideanSpace_fin] at h1 h2
  rw [h1, h2, div_pow]
  field_simp [hR.ne']

private lemma part1 (n : ℕ) (R : ℝ) (hR : 0 < R) (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ x ∈ S, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    (MeasureTheory.volume
      (convexHull ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∪ (S : Set _)))).toReal ≤
      ((1 / R) ^ n + (S.card : ℝ) * (1 / 2 : ℝ) ^ n) *
        (MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := by
  have hcov := elekes_cover hR S hS
  have hmeas : MeasureTheory.volume
      (convexHull ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∪ (S : Set _))) ≤
      MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) +
        ∑ x ∈ S, MeasureTheory.volume (Metric.closedBall ((1 / 2 : ℝ) • x) (R / 2)) := by
    calc MeasureTheory.volume
          (convexHull ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∪ (S : Set _)))
        ≤ MeasureTheory.volume
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∪
              ⋃ x ∈ (S : Set (EuclideanSpace ℝ (Fin n))), Metric.closedBall ((1 / 2 : ℝ) • x) (R / 2)) :=
          MeasureTheory.measure_mono hcov
      _ ≤ MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) +
            MeasureTheory.volume
              (⋃ x ∈ (S : Set (EuclideanSpace ℝ (Fin n))), Metric.closedBall ((1 / 2 : ℝ) • x) (R / 2)) :=
          MeasureTheory.measure_union_le _ _
      _ ≤ MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) +
            ∑ x ∈ S, MeasureTheory.volume (Metric.closedBall ((1 / 2 : ℝ) • x) (R / 2)) := by
          gcongr
          exact MeasureTheory.measure_biUnion_finset_le S _
  have hfin1 : MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ :=
    MeasureTheory.measure_closedBall_lt_top.ne
  have hfin2 : ∀ x ∈ S, MeasureTheory.volume (Metric.closedBall ((1 / 2 : ℝ) • x) (R / 2)) ≠ ⊤ :=
    fun _ _ => MeasureTheory.measure_closedBall_lt_top.ne
  have hfin_sum : (∑ x ∈ S, MeasureTheory.volume (Metric.closedBall ((1 / 2 : ℝ) • x) (R / 2))) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr hfin2
  have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin_sum⟩) hmeas
  rw [ENNReal.toReal_add hfin1 hfin_sum, ENNReal.toReal_sum hfin2] at htoReal
  have hB1 : (MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal =
      (1 / R) ^ n * (MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).toReal :=
    volume_closedBall_scale 0 zero_lt_one hR
  have hBx : ∀ x ∈ S,
      (MeasureTheory.volume (Metric.closedBall ((1 / 2 : ℝ) • x) (R / 2))).toReal =
        (1 / 2 : ℝ) ^ n * (MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := by
    intro x _
    have h := volume_closedBall_scale ((1 / 2 : ℝ) • x) (half_pos hR) hR
    have hrat : (R / 2) / R = 1 / 2 := by field_simp [hR.ne']
    rwa [hrat] at h
  rw [hB1, Finset.sum_congr rfl hBx, Finset.sum_const, nsmul_eq_mul] at htoReal
  linarith

private noncomputable def traceYes {n : ℕ} :
    {q : ℕ} → DetOracleAlg n q → Set (EuclideanSpace ℝ (Fin n)) → Finset (EuclideanSpace ℝ (Fin n))
  | _, .output _, _ => ∅
  | _, .query x yb nb, K =>
      open Classical in
      if x ∈ K then insert x (traceYes yb K) else traceYes nb K

private lemma traceYes_card_le {n : ℕ} :
    ∀ {q : ℕ} (alg : DetOracleAlg n q) (K : Set (EuclideanSpace ℝ (Fin n))),
      (traceYes alg K).card ≤ q
  | _, .output _, _ => Nat.zero_le _
  | q + 1, .query x yb nb, K => by
      classical
      simp only [traceYes]
      split_ifs
      · exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (traceYes_card_le yb K))
      · exact le_trans (traceYes_card_le nb K) (Nat.le_succ q)

private lemma traceYes_subset {n : ℕ} :
    ∀ {q : ℕ} (alg : DetOracleAlg n q) (K : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)),
      x ∈ traceYes alg K → x ∈ K
  | _, .output _, _, _, hx => absurd hx (Finset.notMem_empty _)
  | _, .query y yb nb, K, x, hx => by
      classical
      simp only [traceYes] at hx
      split_ifs at hx with hy
      · rcases Finset.mem_insert.mp hx with rfl | hrest
        · exact hy
        · exact traceYes_subset yb K x hrest
      · exact traceYes_subset nb K x hx

private lemma evalAlg_eq_of_traceYes {n : ℕ} :
    ∀ {q : ℕ} (alg : DetOracleAlg n q) (K₁ K₂ : Set (EuclideanSpace ℝ (Fin n))),
      K₂ ⊆ K₁ → (∀ x ∈ traceYes alg K₁, x ∈ K₂) → evalAlg alg K₂ = evalAlg alg K₁
  | _, .output _, _, _, _, _ => rfl
  | _, .query y yb nb, K₁, K₂, hsub, htr => by
      classical
      simp only [evalAlg]
      by_cases hy1 : y ∈ K₁
      · have hy_tr : y ∈ traceYes (.query y yb nb) K₁ := by
          simp only [traceYes, if_pos hy1, Finset.mem_insert_self]
        have hy2 : y ∈ K₂ := htr y hy_tr
        rw [if_pos hy2, if_pos hy1]
        refine evalAlg_eq_of_traceYes yb K₁ K₂ hsub fun x hx => ?_
        apply htr x
        simp only [traceYes, if_pos hy1]
        exact Finset.mem_insert_of_mem hx
      · have hy2 : y ∉ K₂ := fun h => hy1 (hsub h)
        rw [if_neg hy2, if_neg hy1]
        refine evalAlg_eq_of_traceYes nb K₁ K₂ hsub fun x hx => ?_
        apply htr x
        simp only [traceYes, if_neg hy1]
        exact hx

private lemma part2 (n q : ℕ) (a : ℝ) (hn : 2 ≤ n) (ha : 1 ≤ a) (alg : DetOracleAlg n q)
    (hacc : ∀ K : Set (EuclideanSpace ℝ (Fin n)),
      IsCompact K → Convex ℝ K →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ K →
      K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((n : ℝ) ^ a) →
      |evalAlg alg K - (MeasureTheory.volume K).toReal| ≤
        (MeasureTheory.volume K).toReal / 10) :
    9 * 2 ^ n ≤ 11 * (q + 1) := by
  set R : ℝ := (n : ℝ) ^ a
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hR2 : (2 : ℝ) ≤ R := by
    have h1 : (n : ℝ) ^ (1 : ℝ) ≤ (n : ℝ) ^ a :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) ha
    rw [Real.rpow_one] at h1
    linarith
  have hRpos : 0 < R := by linarith
  let K₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
  let S : Finset (EuclideanSpace ℝ (Fin n)) := traceYes alg K₁
  let K₂ : Set (EuclideanSpace ℝ (Fin n)) :=
    convexHull ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∪ (S : Set _))
  have hK₁_comp : IsCompact K₁ := isCompact_closedBall 0 R
  have hK₁_conv : Convex ℝ K₁ := convex_closedBall 0 R
  have hB1_K₁ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ K₁ :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hS_K₁ : ∀ x ∈ S, x ∈ K₁ := fun x hx => traceYes_subset alg K₁ x hx
  have hK₂_comp : IsCompact K₂ := by
    by_cases hSe : S = ∅
    · have hEq : K₂ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        simp [K₂, hSe, (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).convexHull_eq]
      rw [hEq]
      exact isCompact_closedBall 0 1
    · obtain ⟨s0, hs0⟩ := Finset.nonempty_iff_ne_empty.mpr hSe
      let A : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1
      let B : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ (S : Set _)
      let f : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) →
          EuclideanSpace ℝ (Fin n) := fun p => (1 - p.1.1) • p.1.2 + p.1.1 • p.2
      let D : Set ((ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) :=
        (Set.Icc (0 : ℝ) 1 ×ˢ A) ×ˢ B
      have hAconv : Convex ℝ A := convex_closedBall 0 1
      have hBconv : Convex ℝ B := convex_convexHull ℝ _
      have hImgConv : Convex ℝ (f '' D) := by
        rintro _ ⟨⟨⟨t1, a1⟩, b1⟩, ⟨⟨ht1, ha1⟩, hb1⟩, rfl⟩
          _ ⟨⟨⟨t2, a2⟩, b2⟩, ⟨⟨ht2, ha2⟩, hb2⟩, rfl⟩ u v hu hv huv
        let t := u * t1 + v * t2
        have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith [ht1.1, ht2.1], by nlinarith [ht1.2, ht2.2]⟩
        have h1mt : 1 - t = u * (1 - t1) + v * (1 - t2) := by ring_nf; linarith
        by_cases ht0 : t = 0
        · have hu1 : u * t1 = 0 := by nlinarith [ht1.1, ht2.1]
          have hv1 : v * t2 = 0 := by nlinarith [ht1.1, ht2.1]
          refine ⟨⟨⟨0, u • a1 + v • a2⟩, b1⟩, ⟨⟨⟨le_rfl, zero_le_one⟩, hAconv ha1 ha2 hu hv huv⟩, hb1⟩, ?_⟩
          simp only [f, sub_zero, one_smul, zero_smul, add_zero, smul_add, smul_smul]
          have h1 : u * (1 - t1) = u := by linarith
          have h2 : v * (1 - t2) = v := by linarith
          rw [h1, h2, hu1, hv1, zero_smul, zero_smul, add_zero, add_zero, one_mul, one_mul]
        · by_cases ht1' : t = 1
          · have hu1 : u * (1 - t1) = 0 := by nlinarith [ht1.2, ht2.2]
            have hv1 : v * (1 - t2) = 0 := by nlinarith [ht1.2, ht2.2]
            refine ⟨⟨⟨1, a1⟩, u • b1 + v • b2⟩, ⟨⟨⟨zero_le_one, le_rfl⟩, ha1⟩, hBconv hb1 hb2 hu hv huv⟩, ?_⟩
            simp only [f, sub_self, zero_smul, zero_add, one_smul, smul_add, smul_smul]
            have h1 : u * t1 = u := by linarith
            have h2 : v * t2 = v := by linarith
            rw [hu1, hv1, h1, h2, zero_smul, zero_smul, zero_add, zero_add, one_mul, one_mul]
          · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
            have h1mtpos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1')
            let a' := (u * (1 - t1) / (1 - t)) • a1 + (v * (1 - t2) / (1 - t)) • a2
            let b' := (u * t1 / t) • b1 + (v * t2 / t) • b2
            have ha' : a' ∈ A := hAconv ha1 ha2
              (div_nonneg (mul_nonneg hu (sub_nonneg.mpr ht1.2)) h1mtpos.le)
              (div_nonneg (mul_nonneg hv (sub_nonneg.mpr ht2.2)) h1mtpos.le)
              (by rw [← add_div, ← h1mt, div_self h1mtpos.ne'])
            have hb' : b' ∈ B := hBconv hb1 hb2
              (div_nonneg (mul_nonneg hu ht1.1) htpos.le)
              (div_nonneg (mul_nonneg hv ht2.1) htpos.le)
              (by rw [← add_div, div_self htpos.ne'])
            refine ⟨⟨⟨t, a'⟩, b'⟩, ⟨⟨ht, ha'⟩, hb'⟩, ?_⟩
            simp only [f, a', b', smul_add, smul_smul]
            have c1 : (1 - t) * (u * (1 - t1) / (1 - t)) = u * (1 - t1) := mul_div_cancel₀ _ h1mtpos.ne'
            have c2 : (1 - t) * (v * (1 - t2) / (1 - t)) = v * (1 - t2) := mul_div_cancel₀ _ h1mtpos.ne'
            have c3 : t * (u * t1 / t) = u * t1 := mul_div_cancel₀ _ htpos.ne'
            have c4 : t * (v * t2 / t) = v * t2 := mul_div_cancel₀ _ htpos.ne'
            rw [c1, c2, c3, c4]
            abel
      have hK₂_eq : K₂ = f '' D := by
        apply Set.Subset.antisymm
        · refine convexHull_min (Set.union_subset ?_ ?_) hImgConv
          · intro a ha
            refine ⟨⟨⟨0, a⟩, s0⟩, ⟨⟨⟨le_rfl, zero_le_one⟩, ha⟩, subset_convexHull ℝ _ hs0⟩, ?_⟩
            simp [f]
          · intro s hs
            refine ⟨⟨⟨1, 0⟩, s⟩, ⟨⟨⟨zero_le_one, le_rfl⟩, by simp [A]⟩, subset_convexHull ℝ _ hs⟩, ?_⟩
            simp [f]
        · rintro _ ⟨⟨⟨t, a⟩, b⟩, ⟨⟨ht, ha⟩, hb⟩, rfl⟩
          have haK : a ∈ K₂ := subset_convexHull ℝ _ (Set.mem_union_left _ ha)
          have hbK : b ∈ K₂ := convexHull_mono Set.subset_union_right hb
          exact (convex_convexHull ℝ _) haK hbK (sub_nonneg.mpr ht.2) ht.1 (by ring)
      rw [hK₂_eq]
      have hDcomp : IsCompact D :=
        (isCompact_Icc.prod (isCompact_closedBall 0 1)).prod (S.finite_toSet.isCompact_convexHull ℝ)
      have hfcont : Continuous f := by
        refine Continuous.add ?_ ?_
        · exact (continuous_const.sub (continuous_fst.comp continuous_fst)).smul
            (continuous_snd.comp continuous_fst)
        · exact (continuous_fst.comp continuous_fst).smul continuous_snd
      exact hDcomp.image hfcont
  have hK₂_conv : Convex ℝ K₂ := convex_convexHull ℝ _
  have hB1_K₂ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ K₂ :=
    Set.Subset.trans Set.subset_union_left (subset_convexHull ℝ _)
  have hK₂_K₁ : K₂ ⊆ K₁ :=
    convexHull_min (Set.union_subset hB1_K₁ (fun x hx => hS_K₁ x hx)) hK₁_conv
  have hS_K₂ : ∀ x ∈ S, x ∈ K₂ := fun x hx =>
    subset_convexHull ℝ _ (Set.mem_union_right _ hx)
  have heval : evalAlg alg K₂ = evalAlg alg K₁ :=
    evalAlg_eq_of_traceYes alg K₁ K₂ hK₂_K₁ hS_K₂
  have hacc1 := hacc K₁ hK₁_comp hK₁_conv hB1_K₁ Set.Subset.rfl
  have hacc2 := hacc K₂ hK₂_comp hK₂_conv hB1_K₂ hK₂_K₁
  rw [heval] at hacc2
  set V₁ : ℝ := (MeasureTheory.volume K₁).toReal
  set V₂ : ℝ := (MeasureTheory.volume K₂).toReal
  have hV₁_pos : 0 < V₁ := by
    exact ENNReal.toReal_pos (Metric.measure_closedBall_pos MeasureTheory.volume 0 hRpos).ne'
      MeasureTheory.measure_closedBall_lt_top.ne
  have h9_11 : 9 * V₁ ≤ 11 * V₂ := by
    have h1 := (abs_le.mp hacc1).1
    have h2 := (abs_le.mp hacc2).2
    linarith
  have helekes := part1 n R hRpos S hS_K₁
  have hinvR : 1 / R ≤ 1 / 2 := by
    rw [one_div_le_one_div hRpos (by norm_num : (0 : ℝ) < 2)]
    exact hR2
  have hpowR : (1 / R) ^ n ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_left₀ (by positivity) hinvR n
  have hScard : (S.card : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast traceYes_card_le alg K₁
  have hcoef : (1 / R) ^ n + (S.card : ℝ) * (1 / 2 : ℝ) ^ n ≤ ((q : ℝ) + 1) * (1 / 2 : ℝ) ^ n := by
    have hhalf_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    nlinarith
  have hV₂_le : V₂ ≤ ((q : ℝ) + 1) * (1 / 2 : ℝ) ^ n * V₁ :=
    le_trans helekes (mul_le_mul_of_nonneg_right hcoef hV₁_pos.le)
  have hreal : (9 : ℝ) * (2 : ℝ) ^ n ≤ 11 * ((q : ℝ) + 1) := by
    have h1 : 9 * V₁ ≤ 11 * (((q : ℝ) + 1) * (1 / 2 : ℝ) ^ n * V₁) := by linarith
    have h2 : (9 : ℝ) ≤ 11 * ((q : ℝ) + 1) * (1 / 2 : ℝ) ^ n := by
      nlinarith
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hmul := mul_le_mul_of_nonneg_right h2 h2n_pos.le
    have hcancel : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    have hrhs : 11 * ((q : ℝ) + 1) * (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 11 * ((q : ℝ) + 1) := by
      rw [mul_assoc (11 * ((q : ℝ) + 1)), hcancel, mul_one]
    linarith
  exact_mod_cast hreal

end OMA.P_g_convex_volume_quadratic_oracle

theorem OMA.solution :
    type_of% @OMA.S_g_convex_volume_quadratic_oracle.main :=
  ⟨OMA.P_g_convex_volume_quadratic_oracle.part1,
   OMA.P_g_convex_volume_quadratic_oracle.part2⟩
