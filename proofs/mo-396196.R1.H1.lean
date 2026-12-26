import OMAReductions.R_mo_396196_R1

-- Credit: @bigdegenenergy
open MeasureTheory OMA.S_mo_396196 Set Filter
open scoped BigOperators Topology

private abbrev E := Fin 2 → ℝ

private lemma form_of_homogeneous {m : ℕ} {X : Fin m → E → E} {α : Fin 2 → ℕ}
    (h0 : α 0 = 1) (h1 : α 1 = 2) (hX : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j))
    (hh : Homogeneous X α) : ∃ a b : Fin m → ℝ, ∀ j x, X j x = ![a j, b j * x 0] := by
  let P (i : Fin 2) : E →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let D (t : ℝ) : E →L[ℝ] E := ContinuousLinearMap.pi (fun i => t ^ α i • P i)
  have ds (t : ℝ) : (D t : E → E) = dilation α t := rfl
  have sc (t : ℝ) (ht : 0 < t) (j : Fin m) (x : E) (i : Fin 2) :
      t ^ α i * X j x i = t * X j (dilation α t x) i := by
    have h := hh.2.2 t (P i) ht (P i).contDiff j x
    rw [← ds t, ← ContinuousLinearMap.coe_comp, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.fderiv] at h
    exact h
  let a : Fin m → ℝ := fun j => X j 0 0
  let b : Fin m → ℝ := fun j => fderiv ℝ (fun z : E => X j z 1) 0 (![1, 0] : E)
  refine ⟨a, b, fun j x => ?_⟩
  let d : ℝ → E := fun t => ![t * x 0, t ^ 2 * x 1]
  have hd (t : ℝ) : d t = dilation α t x := by
    ext i
    fin_cases i <;> simp [d, dilation, h0, h1]
  have dz : d 0 = 0 := by ext i; fin_cases i <;> simp [d]
  have cd : Continuous d := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [d, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
  have s0 (t : ℝ) (ht : 0 < t) : X j (d t) 0 = X j x 0 := by
    have h := sc t ht j x 0
    rw [h0, pow_one, ← hd] at h
    exact (mul_left_cancel₀ ht.ne' h).symm
  have s1 (t : ℝ) (ht : 0 < t) : X j (d t) 1 = t * X j x 1 := by
    have h := sc t ht j x 1
    rw [h1, pow_two, mul_assoc, ← hd] at h
    exact (mul_left_cancel₀ ht.ne' h).symm
  ext i
  fin_cases i
  · change X j x 0 = a j
    have cf : Continuous (fun t => X j (d t) 0) := (P 0).continuous.comp ((hX j).continuous.comp cd)
    have hc : Tendsto (fun t => X j (d t) 0) (𝓝[>] (0 : ℝ)) (𝓝 (X j (d 0) 0)) :=
      cf.continuousAt.continuousWithinAt
    have he : (fun t => X j (d t) 0) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => X j x 0) :=
      mem_of_superset self_mem_nhdsWithin (fun t ht => s0 t ht)
    have h := tendsto_nhds_unique_of_eventuallyEq hc tendsto_const_nhds he
    simpa [dz, a] using h.symm
  · change X j x 1 = b j * x 0
    have hz : X j 0 1 = 0 := by
      have h := sc 2 (by norm_num) j 0 1
      have hδ : dilation α 2 (0 : E) = 0 := by ext i; simp [dilation]
      rw [h1, hδ] at h
      linarith
    have dd : HasDerivAt d (![x 0, 0] : E) 0 := by
      apply hasDerivAt_pi.mpr
      intro i
      fin_cases i
      · simpa [d] using (hasDerivAt_id (0 : ℝ)).mul_const (x 0)
      · simpa [d] using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (x 1))
    have hf : DifferentiableAt ℝ (fun z : E => X j z 1) 0 :=
      (P 1).differentiableAt.comp 0 ((hX j).differentiable (by simp) 0)
    have hg : HasDerivAt (fun t => X j (d t) 1)
        (fderiv ℝ (fun z : E => X j z 1) 0 (![x 0, 0] : E)) 0 := by
      have hf' : HasFDerivAt (fun z : E => X j z 1)
          (fderiv ℝ (fun z : E => X j z 1) 0) (d 0) := dz ▸ hf.hasFDerivAt
      exact hf'.comp_hasDerivAt 0 dd
    have hg' : HasDerivWithinAt (fun t => t * X j x 1)
        (fderiv ℝ (fun z : E => X j z 1) 0 (![x 0, 0] : E)) (Ioi 0) 0 :=
      hg.hasDerivWithinAt.congr (fun t ht => (s1 t ht).symm) (by simp [dz, hz])
    have he := (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ hg'
      ((hasDerivAt_id (0 : ℝ)).mul_const (X j x 1)).hasDerivWithinAt
    have hv : (![x 0, 0] : E) = x 0 • (![1, 0] : E) := by
      ext i; fin_cases i <;> simp
    rw [hv, map_smul] at he
    change x 0 * b j = 1 * X j x 1 at he
    rw [one_mul, mul_comm] at he
    exact he.symm

private lemma no_single_field {m : ℕ} {X : Fin m → E → E} (hr : RankConditionAtZero X)
    (W : E → E) (hW : Differentiable ℝ W) (hz : W 0 1 = 0)
    (h : ∀ j, ∃ c : ℝ, X j = c • W) : False := by
  let L : Submodule ℝ (E → E) := ℝ ∙ W
  have hle : lieAlgebra X ≤ L := by
    apply sInf_le
    refine ⟨fun j => ?_, ?_⟩
    · obtain ⟨c, hc⟩ := h j
      rw [hc]
      exact L.smul_mem c (Submodule.mem_span_singleton_self W)
    · intro Y hy Z hz'
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hz'
      have he : bracket (c • W) (d • W) = 0 := by
        ext x i
        have hf (k : ℝ) : fderiv ℝ (k • W) x = k • fderiv ℝ W x :=
          ((hW x).hasFDerivAt.const_smul k).fderiv
        simp only [bracket, hf, ContinuousLinearMap.smul_apply, Pi.smul_apply, map_smul,
          Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
        ring
      rw [he]
      exact L.zero_mem
  let P : E →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have ht : (⊤ : Submodule ℝ E) ≤ P.toLinearMap.ker := by
    rw [← hr]
    apply Submodule.span_le.mpr
    rintro _ ⟨Y, hy, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hle hy)
    change c * W 0 1 = 0
    rw [hz, mul_zero]
  have hones : (fun _ : Fin 2 => (1 : ℝ)) ∈ P.toLinearMap.ker := ht (Submodule.mem_top)
  change (1 : ℝ) = 0 at hones
  norm_num at hones

private lemma nonzero_det {m : ℕ} {X : Fin m → E → E} (a b : Fin m → ℝ)
    (hX : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j)) (hr : RankConditionAtZero X)
    (hf : ∀ j x, X j x = ![a j, b j * x 0]) :
    ∃ i j, a i * b j - a j * b i ≠ 0 := by
  by_contra! h
  by_cases ha : ∃ i, a i ≠ 0
  · obtain ⟨i, hi⟩ := ha
    refine no_single_field hr (X i) ((hX i).differentiable (by simp)) (by simp [hf]) ?_
    intro j
    refine ⟨a j / a i, ?_⟩
    ext x k
    rw [hf j, Pi.smul_apply, hf i]
    fin_cases k <;> simp <;> field_simp <;> linear_combination x 0 * h i j
  · push Not at ha
    let W : E →L[ℝ] E := ContinuousLinearMap.pi (fun i =>
      if i = 0 then 0 else ContinuousLinearMap.proj (0 : Fin 2))
    refine no_single_field hr W W.differentiable (by simp) ?_
    intro j
    refine ⟨b j, ?_⟩
    ext x k
    rw [hf]
    fin_cases k <;> simp [W, ha]

private def coeff {m : ℕ} (u a : Fin m → ℝ) : ℝ := ∑ j, u j * a j

private lemma controls {m : ℕ} (a b : Fin m → ℝ) {i j : Fin m}
    (h : a i * b j - a j * b i ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A B : ℝ, |A| < δ → |B| < δ →
      ∃ u : Fin m → ℝ, (∑ k, u k ^ 2) ≤ 1 ∧ coeff u a = A ∧ coeff u b = B := by
  classical
  let D := a i * b j - a j * b i
  let p (v : E) := (v 0 * b j - a j * v 1) / D
  let q (v : E) := (a i * v 1 - v 0 * b i) / D
  let U (v : E) : Fin m → ℝ := Pi.single i (p v) + Pi.single j (q v)
  have cp : Continuous p := by dsimp [p]; fun_prop
  have cq : Continuous q := by dsimp [q]; fun_prop
  have cU (k : Fin m) : Continuous (fun v => U v k) := by
    simp only [U, Pi.add_apply, Pi.single_apply]
    split_ifs <;> fun_prop
  have cF : Continuous (fun v => ∑ k, U v k ^ 2) :=
    continuous_finset_sum _ (fun k _ => (cU k).pow 2)
  have ho : IsOpen ((fun v => ∑ k, U v k ^ 2) ⁻¹' Iio (1 : ℝ)) := isOpen_Iio.preimage cF
  have hm : (0 : E) ∈ (fun v => ∑ k, U v k ^ 2) ⁻¹' Iio (1 : ℝ) := by
    simp [U, p, q]
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp ho 0 hm
  refine ⟨δ, hδ, fun A B hA hB => ?_⟩
  let v : E := ![A, B]
  have hv : v ∈ Metric.ball (0 : E) δ := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ]
    intro k
    fin_cases k
    · simpa [v, Real.norm_eq_abs] using hA
    · simpa [v, Real.norm_eq_abs] using hB
  have hc : (∑ k, U v k ^ 2) < 1 := hsub hv
  have he (f : Fin m → ℝ) : coeff (U v) f = p v * f i + q v * f j := by
    simp [coeff, U, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul]
  refine ⟨U v, hc.le, ?_, ?_⟩
  · rw [he]
    simp only [p, q, v, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [D, h]
    ring
  · rw [he]
    simp only [p, q, v, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [D, h]
    ring

private lemma reached_polynomial {m : ℕ} {X : Fin m → E → E} {a b : Fin m → ℝ}
    (hf : ∀ j x, X j x = ![a j, b j * x 0])
    {u : Fin m → ℝ} (hu : (∑ j, u j ^ 2) ≤ 1)
    {A B T : ℝ} (ha : coeff u a = A) (hb : coeff u b = B) (hT : 0 ≤ T) :
    Reaches X (Pi.single 0 1) (![1 + A * T, B * (T + A * T ^ 2 / 2)] : E) T := by
  let γ : ℝ → E := fun t => ![1 + A * t, B * (t + A * t ^ 2 / 2)]
  let F : ℝ → E := fun t => ![A, B * (1 + A * t)]
  have hd (t : ℝ) : HasDerivAt γ (F t) t := by
    apply hasDerivAt_pi.mpr
    intro k
    fin_cases k
    · simpa [γ, F] using (((hasDerivAt_id t).const_mul A).const_add 1)
    · have h := ((hasDerivAt_id t).add (((hasDerivAt_pow 2 t).const_mul A).div_const 2)).const_mul B
      convert h using 1 <;> try rfl
      change B * (1 + A * t) = B * (1 + A * (2 * t ^ 1) / 2)
      ring
  have cF : Continuous F := by
    apply continuous_pi
    intro k
    fin_cases k <;> simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
  have hF (s : ℝ) : (∑ j, u j • X j (γ s)) = F s := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hf]
    fin_cases k
    · exact ha
    · change (∑ j, u j * (b j * (1 + A * s))) = B * (1 + A * s)
      simp only [← mul_assoc, ← Finset.sum_mul]
      rw [← coeff, hb]
  have hγ0 : γ 0 = Pi.single 0 1 := by
    ext k; fin_cases k <;> simp [γ, Pi.single_apply]
  refine ⟨hT, γ, fun _ => u, continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt),
    measurable_const, fun _ => hu, rfl, fun t _ => ?_⟩
  simp only [hF]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (cF.intervalIntegrable 0 t),
    ← hγ0, add_sub_cancel]

theorem OMA.solution : OMA.R_mo_396196_R1.H1 := by
  intro m X α h0 h1 hX hh hr
  obtain ⟨a, b, hf⟩ := form_of_homogeneous h0 h1 hX hh
  obtain ⟨i, j, hdet⟩ := nonzero_det a b hX hr hf
  obtain ⟨δ, hδ, hu⟩ := controls a b hdet
  let k := δ / 4
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨k ^ 2, 1, by positivity, by norm_num, fun r hr _ => ?_⟩
  let lo : E := ![1, 0]
  let hi : E := ![1 + k * r, k * r]
  have hvol : volume (Icc lo hi) = ENNReal.ofReal (k ^ 2 * r ^ 2) := by
    rw [Real.volume_Icc_pi, Fin.prod_univ_two]
    simp only [lo, hi, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, add_sub_cancel_left]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [← hvol]
  apply measure_mono
  intro y hy
  have hy0 : 1 ≤ y 0 ∧ y 0 ≤ 1 + k * r := ⟨hy.1 0, hy.2 0⟩
  have hy1 : 0 ≤ y 1 ∧ y 1 ≤ k * r := ⟨hy.1 1, hy.2 1⟩
  let T := r / 2
  have hT : 0 < T := by dsimp [T]; positivity
  let A := (y 0 - 1) / T
  have hA : 0 ≤ A := div_nonneg (sub_nonneg.mpr hy0.1) hT.le
  let S := T + A * T ^ 2 / 2
  have hST : T ≤ S := by
    have hp : 0 ≤ A * T ^ 2 / 2 := by positivity
    dsimp [S]; linarith
  have hS : 0 < S := hT.trans_le hST
  let B := y 1 / S
  have hB : 0 ≤ B := div_nonneg hy1.1 hS.le
  have hsmall : k * r < δ * T := by
    dsimp [k, T]; nlinarith [mul_pos hδ hr]
  obtain ⟨u, huc, hua, hub⟩ := hu A B
    (by rw [abs_of_nonneg hA]; apply (div_lt_iff₀ hT).mpr; linarith [hy0.2])
    (by rw [abs_of_nonneg hB]; apply (div_lt_iff₀ hS).mpr
        exact hy1.2.trans_lt (hsmall.trans_le (mul_le_mul_of_nonneg_left hST hδ.le)))
  have he : (![1 + A * T, B * (T + A * T ^ 2 / 2)] : E) = y := by
    ext l
    fin_cases l
    · change 1 + (y 0 - 1) / T * T = y 0
      rw [div_mul_cancel₀ _ hT.ne']
      ring
    · change y 1 / S * S = y 1
      exact div_mul_cancel₀ _ hS.ne'
  exact ⟨T, by dsimp [T]; linarith, he ▸ reached_polynomial hf huc hua hub hT.le⟩
