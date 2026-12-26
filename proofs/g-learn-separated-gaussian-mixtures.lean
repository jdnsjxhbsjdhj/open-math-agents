import OMAStatements.S_g_learn_separated_gaussian_mixtures

open OMA.S_g_learn_separated_gaussian_mixtures

theorem OMA.solution : type_of% @OMA.S_g_learn_separated_gaussian_mixtures.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd μ₁ μ₂ hne σsq
    set δ : EuclideanSpace ℝ (Fin d) := μ₁ - μ₂
    have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
    have hδn : ‖δ‖ ≠ 0 := norm_ne_zero_iff.mpr hδ
    have hmix_unit : ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
        mixCov2 μ₁ μ₂ σsq u u = σsq + (1 / 4 : ℝ) * (inner ℝ δ u) ^ 2 := by
      intro u hu
      unfold mixCov2
      rw [real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu
      rw [hmix_unit u hu]
      have hcs : |inner ℝ δ u| ≤ ‖δ‖ * ‖u‖ := abs_real_inner_le_norm δ u
      rw [hu, mul_one] at hcs
      have hle := abs_le.mp hcs
      constructor
      · nlinarith [sq_nonneg (inner ℝ δ u)]
      · nlinarith
    · let b := EuclideanSpace.basisFun (Fin d) ℝ
      let i0 : Fin d := ⟨0, by omega⟩
      let i1 : Fin d := ⟨1, by omega⟩
      have h01 : i0 ≠ i1 := by
        intro h
        have hval := congrArg Fin.val h
        norm_num [i0, i1] at hval
      let e0 := b i0
      let e1 := b i1
      have he0 : ‖e0‖ = 1 := b.orthonormal.1 i0
      have he1 : ‖e1‖ = 1 := b.orthonormal.1 i1
      have he01 : inner ℝ e0 e1 = 0 := b.orthonormal.2 h01
      set c0 : ℝ := inner ℝ δ e0
      set c1 : ℝ := inner ℝ δ e1
      by_cases hc0 : c0 = 0
      · refine ⟨e0, he0, ?_⟩
        have hc0' : inner ℝ δ e0 = 0 := hc0
        rw [hmix_unit e0 he0, hc0']
        ring
      · let v : EuclideanSpace ℝ (Fin d) := c1 • e0 - c0 • e1
        have hδv : inner ℝ δ v = 0 := by
          simp only [v, inner_sub_right, inner_smul_right]
          ring
        have hv0 : v ≠ 0 := by
          intro hv
          have hve1 : inner ℝ v e1 = 0 := by rw [hv, inner_zero_left]
          have hcalc : inner ℝ v e1 = -c0 := by
            simp only [v, inner_sub_left, real_inner_smul_left, he01, real_inner_self_eq_norm_sq,
              he1]
            ring
          exact hc0 (by linarith)
        have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
        refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
            inv_mul_cancel₀ hvn]
        · have hu0 : ‖‖v‖⁻¹ • v‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
              inv_mul_cancel₀ hvn]
          rw [hmix_unit _ hu0, inner_smul_right, hδv]
          ring
    · have hu1 : ‖‖δ‖⁻¹ • δ‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg δ)),
          inv_mul_cancel₀ hδn]
      refine ⟨‖δ‖⁻¹ • δ, hu1, ?_⟩
      rw [hmix_unit _ hu1, inner_smul_right, real_inner_self_eq_norm_sq]
      have h1 : ‖δ‖⁻¹ * ‖δ‖ ^ 2 = ‖δ‖ := by
        rw [sq, ← mul_assoc, inv_mul_cancel₀ hδn, one_mul]
      rw [h1]
    · intro u hu hmax
      dsimp only
      have hsq : (inner ℝ δ u) ^ 2 = ‖δ‖ ^ 2 := by
        rw [hmix_unit u hu] at hmax
        linarith
      have hr : Real.sqrt (mixCov2 μ₁ μ₂ σsq u u - σsq) = (1 / 2 : ℝ) * ‖δ‖ := by
        rw [hmax]
        have hsub : σsq + (1 / 4 : ℝ) * ‖δ‖ ^ 2 - σsq = ((1 / 2 : ℝ) * ‖δ‖) ^ 2 := by ring
        rw [hsub, Real.sqrt_sq (by positivity)]
      have hdiff : ‖δ - (inner ℝ δ u) • u‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
        nlinarith
      have hδeq : δ = (inner ℝ δ u) • u :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
      rw [hr]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hc | hc
      · have hru : ((1 / 2 : ℝ) * ‖δ‖) • u = (1 / 2 : ℝ) • (μ₁ - μ₂) := by
          rw [mul_smul, ← hc, ← hδeq]
        rw [hru]
        have h1 : (1 / 2 : ℝ) • (μ₁ + μ₂) + (1 / 2 : ℝ) • (μ₁ - μ₂) = μ₁ := by module
        have h2 : (1 / 2 : ℝ) • (μ₁ + μ₂) - (1 / 2 : ℝ) • (μ₁ - μ₂) = μ₂ := by module
        rw [h1, h2]
      · have hru : ((1 / 2 : ℝ) * ‖δ‖) • u = (1 / 2 : ℝ) • (μ₂ - μ₁) := by
          have hneg : ‖δ‖ = -(inner ℝ δ u) := by linarith
          rw [hneg, mul_neg, neg_smul, mul_smul, ← hδeq]
          module
        rw [hru]
        have h1 : (1 / 2 : ℝ) • (μ₁ + μ₂) + (1 / 2 : ℝ) • (μ₂ - μ₁) = μ₂ := by module
        have h2 : (1 / 2 : ℝ) • (μ₁ + μ₂) - (1 / 2 : ℝ) • (μ₂ - μ₁) = μ₁ := by module
        rw [h1, h2, Set.pair_comm]
  · intro d k N Δ R μ label z hsep hnoise hΔR
    dsimp only
    let x : Fin N → EuclideanSpace ℝ (Fin d) := fun m => μ (label m) + z m
    have hiff : ∀ a b : Fin N, ‖x a - x b‖ < 2 * R ↔ label a = label b := by
      intro a b
      constructor
      · intro hlt
        by_contra hne
        have h1 : Δ ≤ ‖μ (label a) - μ (label b)‖ := hsep _ _ hne
        have heq : μ (label a) - μ (label b) = (x a - x b) - (z a - z b) := by
          simp only [x]
          abel
        have h2 : ‖μ (label a) - μ (label b)‖ ≤ ‖x a - x b‖ + ‖z a - z b‖ := by
          rw [heq]
          exact norm_sub_le _ _
        have h3 : ‖z a - z b‖ ≤ ‖z a‖ + ‖z b‖ := norm_sub_le (z a) (z b)
        linarith [hnoise a, hnoise b]
      · intro hab
        have hsub : x a - x b = z a - z b := by
          simp only [x, hab, add_sub_add_left_eq_sub]
        rw [hsub]
        have htri : ‖z a - z b‖ ≤ ‖z a‖ + ‖z b‖ := norm_sub_le (z a) (z b)
        linarith [hnoise a, hnoise b]
    refine ⟨hiff, ?_⟩
    intro a
    have hclust : thresholdCluster x R a = Finset.univ.filter (fun b => label b = label a) := by
      ext b
      simp only [thresholdCluster, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hiff a b, eq_comm]
    refine ⟨hclust, ?_⟩
    set C := thresholdCluster x R a
    have haC : a ∈ C := by
      rw [hclust]
      simp
    have hCne : C.Nonempty := ⟨a, haC⟩
    have hCpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hCne.card_pos
    have hsum : ∑ b ∈ C, x b = (C.card : ℝ) • μ (label a) + ∑ b ∈ C, z b := by
      have hcongr : ∑ b ∈ C, x b = ∑ b ∈ C, (μ (label a) + z b) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [hclust] at hb
        have hba : label b = label a := (Finset.mem_filter.mp hb).2
        simp only [x, hba]
      have hnsmul : ∀ (n : ℕ) (w : EuclideanSpace ℝ (Fin d)), n • w = (n : ℝ) • w := by
        intro n w
        induction n with
        | zero => simp
        | succ m ih => simp [add_smul, ih]
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, hnsmul]
    have herr : ((C.card : ℝ)⁻¹ • ∑ b ∈ C, x b) - μ (label a) =
        (C.card : ℝ)⁻¹ • ∑ b ∈ C, z b := by
      rw [hsum, smul_add, smul_smul, inv_mul_cancel₀ hCpos.ne', one_smul, add_sub_cancel_left]
    rw [herr, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hCpos)]
    calc
      (C.card : ℝ)⁻¹ * ‖∑ b ∈ C, z b‖
        ≤ (C.card : ℝ)⁻¹ * ∑ b ∈ C, ‖z b‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le C z) (inv_nonneg.mpr hCpos.le)
      _ < (C.card : ℝ)⁻¹ * ∑ _b ∈ C, R :=
          mul_lt_mul_of_pos_left
            (Finset.sum_lt_sum_of_nonempty hCne fun b _ => hnoise b)
            (inv_pos.mpr hCpos)
      _ = R := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hCpos.ne', one_mul]
  · intro d k σ Δ μ i z hσ hΔ hsep hproj j hj
    unfold gaussDensity
    have hc : 0 < (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by positivity) _
    apply mul_lt_mul_of_pos_left _ hc
    apply Real.exp_lt_exp.mpr
    have hden : 0 < 2 * σ ^ 2 := by positivity
    apply div_lt_div_of_pos_right _ hden
    apply neg_lt_neg
    set v : EuclideanSpace ℝ (Fin d) := μ j - μ i
    have h1 : (μ i + z) - μ i = z := add_sub_cancel_left (μ i) z
    have h2 : (μ i + z) - μ j = z - v := by
      simp only [v]
      abel
    rw [h1, h2, norm_sub_sq_real]
    have hvΔ : Δ ≤ ‖v‖ := hsep j hj
    have hvpos : 0 < ‖v‖ := lt_of_lt_of_le hΔ hvΔ
    have hp : ‖v‖⁻¹ * inner ℝ z v < Δ / 2 := by
      have h0 := hproj j hj
      rwa [inner_smul_right] at h0
    have hmul : inner ℝ z v < ‖v‖ * (Δ / 2) := by
      have h0 := mul_lt_mul_of_pos_left hp hvpos
      rwa [← mul_assoc, mul_inv_cancel₀ hvpos.ne', one_mul] at h0
    nlinarith
