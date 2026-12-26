import OMAStatements.S_mo_102857

open MeasureTheory Set Filter Topology Real
open scoped Matrix ENNReal NNReal

namespace OMA.P_mo_102857

private lemma one_dim_sqrt_one_integral :
    ∫ t in Ioi (0 : ℝ), (1 - exp (-(t ^ 2 / 2))) / t ^ 2 = sqrt (π / 2) := by
  let F : ℝ → ℝ := fun x => if x = 0 then 0 else -(1 - exp (-(x ^ 2 / 2))) / x
  let f' : ℝ → ℝ := fun t => (1 - exp (-(t ^ 2 / 2))) / t ^ 2 - exp (-(t ^ 2 / 2))
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (f' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-t) t :=
      (((hasDerivAt_pow 2 t).div_const 2).neg).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => -(1 - exp (-(x ^ 2 / 2))))
        (-t * exp (-(t ^ 2 / 2))) t :=
      ((h1.exp.const_sub 1).neg).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x : ℝ => -(1 - exp (-(x ^ 2 / 2))) / x) (f' t) t :=
      (h2.div (hasDerivAt_id t) ht0).congr_deriv (by
        dsimp only [f', id_eq]; field_simp [ht0]; ring)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx
    have hx0 : x ≠ 0 := ne_of_gt (mem_Ioi.mp hx)
    simp [F, hx0]
  have hcont_g : ContinuousOn (fun t : ℝ => (1 - exp (-(t ^ 2 / 2))) / t ^ 2) (Ioi 0) := by
    intro t ht
    have hnum : ContinuousAt (fun x : ℝ => 1 - exp (-(x ^ 2 / 2))) t :=
      continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
        (((continuous_pow 2).div_const 2).neg.continuousAt))
    have hden : ContinuousAt (fun x : ℝ => x ^ 2) t := (continuous_pow 2).continuousAt
    exact (hnum.div hden (pow_ne_zero 2 (ne_of_gt ht))).continuousWithinAt
  have hnonneg : ∀ t : ℝ, 0 ≤ (1 - exp (-(t ^ 2 / 2))) / t ^ 2 := by
    intro t
    apply div_nonneg _ (sq_nonneg t)
    have : -(t ^ 2 / 2) ≤ 0 := neg_nonpos.mpr (by positivity)
    linarith [exp_le_one_iff.mpr this]
  have hbound : ∀ t ∈ Ioi (0 : ℝ), (1 - exp (-(t ^ 2 / 2))) / t ^ 2 ≤ min (1 / 2) (1 / t ^ 2) := by
    intro t ht
    have ht0 : 0 < t ^ 2 := sq_pos_of_pos ht
    refine le_min ?_ ?_
    · rw [div_le_iff₀ ht0]
      have := add_one_le_exp (-(t ^ 2 / 2))
      linarith
    · apply div_le_div_of_nonneg_right _ ht0.le
      linarith [exp_pos (-(t ^ 2 / 2))]
  have hdom_int : IntegrableOn (fun t : ℝ => if t ≤ 1 then (1 / 2 : ℝ) else 1 / t ^ 2) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
    refine ⟨?_, ?_⟩
    · refine (integrableOn_const (C := (1 / 2 : ℝ)) (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun t ht => ?_) measurableSet_Ioc
      simp [ht.2]
    · have := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) zero_lt_one
      refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
      have hgt : ¬ t ≤ 1 := not_le.mpr ht
      simp [hgt, rpow_neg (le_of_lt (zero_lt_one.trans ht))]
  have hg_int : IntegrableOn (fun t : ℝ => (1 - exp (-(t ^ 2 / 2))) / t ^ 2) (Ioi 0) := by
    refine hdom_int.mono' (hcont_g.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (hnonneg t)]
    split_ifs with hle
    · exact (hbound t ht).trans (min_le_left _ _)
    · exact (hbound t ht).trans (min_le_right _ _)
  have he_int : IntegrableOn (fun t : ℝ => exp (-(t ^ 2 / 2))) (Ioi 0) := by
    have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn (s := Ioi 0)
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
    ring_nf
  have hF_cont0 : ContinuousWithinAt F (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, show F 0 = 0 by simp [F]]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (show Tendsto (fun a : ℝ => a / 2) (𝓝[>] 0) (𝓝 0) by
        have h := ((continuous_id (X := ℝ)).div_const 2).continuousAt (x := (0 : ℝ))
        simpa using h.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha_pos : 0 < a := ha
    have hnum_nn : 0 ≤ 1 - exp (-(a ^ 2 / 2)) := by
      linarith [exp_le_one_iff.mpr (show -(a ^ 2 / 2) ≤ 0 by nlinarith)]
    simp only [F, ha_pos.ne', ↓reduceIte, Real.norm_eq_abs, neg_div, abs_neg]
    rw [abs_of_nonneg (div_nonneg hnum_nn ha_pos.le), div_le_div_iff₀ ha_pos two_pos]
    have := add_one_le_exp (-(a ^ 2 / 2))
    nlinarith
  have hF_top : Tendsto F atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    have hnum_nn : 0 ≤ 1 - exp (-(b ^ 2 / 2)) := by
      linarith [exp_le_one_iff.mpr (show -(b ^ 2 / 2) ≤ 0 by nlinarith)]
    simp only [F, hb.ne', ↓reduceIte, Real.norm_eq_abs, neg_div, abs_neg]
    rw [abs_of_nonneg (div_nonneg hnum_nn hb.le), div_le_iff₀ hb, inv_mul_cancel₀ hb.ne']
    linarith [exp_pos (-(b ^ 2 / 2))]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont0 hderiv (hg_int.sub he_int) hF_top
  simp only [F, ↓reduceIte, sub_zero] at hftc
  rw [integral_sub hg_int he_int] at hftc
  have h_int_exp : ∫ t in Ioi (0 : ℝ), exp (-(t ^ 2 / 2)) = sqrt (π / 2) := by
    have h := integral_gaussian_Ioi (1 / 2 : ℝ)
    have heq : ∫ t in Ioi (0 : ℝ), exp (-(t ^ 2 / 2)) =
        ∫ t in Ioi (0 : ℝ), exp (-(1 / 2 : ℝ) * t ^ 2) := by
      congr 1; ext t; congr 1; ring
    rw [heq, h]
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← sqrt_div (by positivity)]
    congr 1; ring
  linarith

private lemma one_dim_sqrt_integral {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in Ioi (0 : ℝ), (1 - exp (-(a * t ^ 2 / 2))) / t ^ 2 = sqrt (π / 2) * sqrt a := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp
  · have hsa : 0 < sqrt a := sqrt_pos.mpr hpos
    have hcomp := integral_comp_mul_left_Ioi
      (fun s : ℝ => (1 - exp (-(s ^ 2 / 2))) / s ^ 2) 0 hsa
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hrew : ∀ t : ℝ, (1 - exp (-((sqrt a * t) ^ 2 / 2))) / (sqrt a * t) ^ 2 =
        a⁻¹ * ((1 - exp (-(a * t ^ 2 / 2))) / t ^ 2) := by
      intro t
      have hsq : (sqrt a * t) ^ 2 = a * t ^ 2 := by rw [mul_pow, sq_sqrt ha]
      rw [hsq]; field_simp [hpos.ne']
    simp_rw [hrew] at hcomp
    rw [integral_const_mul, one_dim_sqrt_one_integral] at hcomp
    have h1 : ∫ t in Ioi (0 : ℝ), (1 - exp (-(a * t ^ 2 / 2))) / t ^ 2 =
        a * (sqrt a)⁻¹ * sqrt (π / 2) := by
      calc ∫ t in Ioi (0 : ℝ), (1 - exp (-(a * t ^ 2 / 2))) / t ^ 2
          = a * (a⁻¹ * ∫ t in Ioi (0 : ℝ), (1 - exp (-(a * t ^ 2 / 2))) / t ^ 2) := by
            field_simp [hpos.ne']
        _ = a * ((sqrt a)⁻¹ * sqrt (π / 2)) := by rw [hcomp]
        _ = a * (sqrt a)⁻¹ * sqrt (π / 2) := by ring
    rw [h1]
    have h2 : a * (sqrt a)⁻¹ = sqrt a := by
      field_simp [hsa.ne']; exact (sq_sqrt ha).symm
    rw [h2, mul_comm]

private lemma radial_gamma_integral {n : ℕ} (hn : n ≠ 0) :
    ∫ r in Ioi (0 : ℝ), r ^ n * exp (-(r ^ 2 / 2)) =
      2 ^ (((n : ℝ) - 1) / 2) * Gamma (((n : ℝ) + 1) / 2) := by
  have hs_pos : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  rw [Real.Gamma_eq_integral hs_pos]
  have h1 := integral_comp_rpow_Ioi_of_pos
    (g := fun v : ℝ => exp (-(v / 2)) * v ^ (((n : ℝ) - 1) / 2)) two_pos
  have hrew1 : ∀ r ∈ Ioi (0 : ℝ),
      ((2 : ℝ) * r ^ ((2 : ℝ) - 1)) • (exp (-(r ^ (2 : ℝ) / 2)) * (r ^ (2 : ℝ)) ^ (((n : ℝ) - 1) / 2)) =
      2 * (r ^ n * exp (-(r ^ 2 / 2))) := by
    intro r hr
    simp only [smul_eq_mul, rpow_two]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one]
    have hpow : r * (r ^ 2) ^ (((n : ℝ) - 1) / 2) = r ^ n := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [← rpow_two r, ← rpow_mul hr.le, show (2 : ℝ) * (((n : ℝ) - 1) / 2) = (n : ℝ) - 1 by ring]
      rw [← rpow_one_add' hr.le (by linarith), show (1 : ℝ) + ((n : ℝ) - 1) = (n : ℝ) by ring, rpow_natCast]
    calc (2 * r) * (exp (-(r ^ 2 / 2)) * (r ^ 2) ^ (((n : ℝ) - 1) / 2))
        = 2 * (r * (r ^ 2) ^ (((n : ℝ) - 1) / 2) * exp (-(r ^ 2 / 2))) := by ring
      _ = 2 * (r ^ n * exp (-(r ^ 2 / 2))) := by rw [hpow]
  have h1' : 2 * ∫ r in Ioi (0 : ℝ), r ^ n * exp (-(r ^ 2 / 2)) =
      ∫ v in Ioi (0 : ℝ), exp (-(v / 2)) * v ^ (((n : ℝ) - 1) / 2) := by
    rw [← integral_const_mul, ← setIntegral_congr_fun measurableSet_Ioi hrew1]
    exact h1
  have h2 := integral_comp_mul_left_Ioi
    (fun u : ℝ => exp (-u) * u ^ (((n : ℝ) + 1) / 2 - 1)) 0 (by norm_num : (0 : ℝ) < 1 / 2)
  simp only [mul_zero, smul_eq_mul] at h2
  have hrew2 : ∀ v ∈ Ioi (0 : ℝ),
      exp (-(1 / 2 * v)) * (1 / 2 * v) ^ (((n : ℝ) + 1) / 2 - 1) =
      (2 : ℝ) ^ (-(((n : ℝ) - 1) / 2)) * (exp (-(v / 2)) * v ^ (((n : ℝ) - 1) / 2)) := by
    intro v hv
    have hexp : ((n : ℝ) + 1) / 2 - 1 = ((n : ℝ) - 1) / 2 := by ring
    rw [hexp, Real.mul_rpow (by norm_num) hv.le, show (1 / 2 : ℝ) = 2⁻¹ by norm_num,
      Real.inv_rpow (by norm_num), rpow_neg (by norm_num), show (2⁻¹ : ℝ) * v = v / 2 by ring]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrew2, integral_const_mul] at h2
  have h2' : ∫ v in Ioi (0 : ℝ), exp (-(v / 2)) * v ^ (((n : ℝ) - 1) / 2) =
      2 ^ (((n : ℝ) + 1) / 2) * ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ (((n : ℝ) + 1) / 2 - 1) := by
    have hinv : (2 : ℝ) ^ (((n : ℝ) - 1) / 2) * (2 : ℝ) ^ (-(((n : ℝ) - 1) / 2)) = 1 := by
      rw [← rpow_add two_pos]; simp
    have hmul : (2 : ℝ) ^ (((n : ℝ) - 1) / 2) * (1 / 2 : ℝ)⁻¹ = (2 : ℝ) ^ (((n : ℝ) + 1) / 2) := by
      rw [show (1 / 2 : ℝ)⁻¹ = (2 : ℝ) ^ (1 : ℝ) by norm_num, ← rpow_add two_pos]
      congr 1; ring
    calc ∫ v in Ioi (0 : ℝ), exp (-(v / 2)) * v ^ (((n : ℝ) - 1) / 2)
        = 2 ^ (((n : ℝ) - 1) / 2) * (2 ^ (-(((n : ℝ) - 1) / 2)) *
            ∫ v in Ioi (0 : ℝ), exp (-(v / 2)) * v ^ (((n : ℝ) - 1) / 2)) := by
          rw [← mul_assoc, hinv, one_mul]
      _ = 2 ^ (((n : ℝ) - 1) / 2) * ((1 / 2 : ℝ)⁻¹ *
            ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ (((n : ℝ) + 1) / 2 - 1)) := by rw [h2]
      _ = 2 ^ (((n : ℝ) + 1) / 2) *
            ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ (((n : ℝ) + 1) / 2 - 1) := by
          rw [← mul_assoc, hmul]
  have hdiv : (2 : ℝ) ^ (((n : ℝ) + 1) / 2) / 2 = (2 : ℝ) ^ (((n : ℝ) - 1) / 2) := by
    calc (2 : ℝ) ^ (((n : ℝ) + 1) / 2) / 2
        = (2 : ℝ) ^ (((n : ℝ) + 1) / 2) / (2 : ℝ) ^ (1 : ℝ) := by rw [rpow_one]
      _ = (2 : ℝ) ^ (((n : ℝ) + 1) / 2 - 1) := by rw [← rpow_sub two_pos]
      _ = (2 : ℝ) ^ (((n : ℝ) - 1) / 2) := by congr 1; ring
  have hfin : ∫ r in Ioi (0 : ℝ), r ^ n * exp (-(r ^ 2 / 2)) =
      (2 ^ (((n : ℝ) + 1) / 2) / 2) *
        ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ (((n : ℝ) + 1) / 2 - 1) := by
    linarith [h1', h2']
  rw [hfin, hdiv]

private lemma quad_form_eigen {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef)
    (y : EuclideanSpace ℝ (Fin n)) :
    star (hM.isHermitian.eigenvectorBasis.repr.symm y).ofLp ⬝ᵥ
      M.mulVec (hM.isHermitian.eigenvectorBasis.repr.symm y).ofLp =
    ∑ i : Fin n, hM.isHermitian.eigenvalues i * (y i) ^ 2 := by
  let b := hM.isHermitian.eigenvectorBasis
  let x := b.repr.symm y
  have hmul : Matrix.toEuclideanLin M x =
      b.repr.symm (WithLp.toLp 2 (fun i => hM.isHermitian.eigenvalues i * y i)) := by
    have hx : x = ∑ i : Fin n, y i • b i := by
      have := (b.sum_repr x).symm
      simpa [x] using this
    rw [hx, map_sum]
    have hrhs : (WithLp.toLp 2 fun i => hM.isHermitian.eigenvalues i * y i) =
        ∑ i : Fin n, (hM.isHermitian.eigenvalues i * y i) • EuclideanSpace.single i 1 := by
      ext j; simp [Pi.single_apply]
    rw [hrhs, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hei : Matrix.toEuclideanLin M (b i) = hM.isHermitian.eigenvalues i • b i := by
      ext j
      simpa [Matrix.toLpLin_apply] using
        congrFun (hM.isHermitian.mulVec_eigenvectorBasis i) j
    rw [map_smul, hei, map_smul, b.repr_symm_single, smul_smul, mul_comm]
  have hdot : star x.ofLp ⬝ᵥ M.mulVec x.ofLp = @inner ℝ _ _ x (Matrix.toEuclideanLin M x) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]
  rw [hdot, hmul, b.repr.symm.inner_map_map]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_assoc, sq]

private lemma quad_form_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ star x.ofLp ⬝ᵥ M.mulVec x.ofLp := by
  exact hM.dotProduct_mulVec_nonneg x.ofLp

private lemma det_one_add_smul_eigen {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef)
    (t : ℝ) :
    Matrix.det (1 + (t ^ 2) • M) =
    ∏ i : Fin n, (1 + t ^ 2 * hM.isHermitian.eigenvalues i) := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hspec : M = U * Matrix.diagonal (hM.isHermitian.eigenvalues) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hM.isHermitian.spectral_theorem
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  have hmat : 1 + (t ^ 2) • M =
      U * Matrix.diagonal (fun i => 1 + t ^ 2 * hM.isHermitian.eigenvalues i) * star U := by
    have hd : Matrix.diagonal (fun i => 1 + t ^ 2 * hM.isHermitian.eigenvalues i) =
        1 + (t ^ 2) • Matrix.diagonal (hM.isHermitian.eigenvalues) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 2
  rw [hmat, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU_mul,
    Matrix.det_one, one_mul, Matrix.det_diagonal]

private lemma gaussian_quadratic_integral {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosSemidef) (t : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin n),
        exp (-(‖x‖ ^ 2 / 2)) * exp (-(t ^ 2 / 2 * (star x.ofLp ⬝ᵥ M.mulVec x.ofLp))) =
    (2 * π) ^ ((n : ℝ) / 2) * (Matrix.det (1 + (t ^ 2) • M)) ^ (-(1 : ℝ) / 2) := by
  let b := hM.isHermitian.eigenvectorBasis
  have hmp_iso : MeasurePreserving b.repr.symm.toHomeomorph.toMeasurableEquiv volume volume :=
    b.repr.symm.measurePreserving
  rw [← hmp_iso.integral_comp' (g := fun x : EuclideanSpace ℝ (Fin n) =>
    exp (-(‖x‖ ^ 2 / 2)) * exp (-(t ^ 2 / 2 * (star x.ofLp ⬝ᵥ M.mulVec x.ofLp))))]
  have hrew : ∀ y : EuclideanSpace ℝ (Fin n),
      exp (-(‖b.repr.symm y‖ ^ 2 / 2)) *
        exp (-(t ^ 2 / 2 * (star (b.repr.symm y).ofLp ⬝ᵥ M.mulVec (b.repr.symm y).ofLp))) =
      ∏ i : Fin n, exp (-((1 + t ^ 2 * hM.isHermitian.eigenvalues i) / 2) * (y i) ^ 2) := by
    intro y
    rw [b.repr.symm.norm_map, EuclideanSpace.norm_sq_eq, quad_form_eigen M hM y,
      ← Real.exp_add, ← Real.exp_sum]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs, Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change ∫ y : EuclideanSpace ℝ (Fin n),
      exp (-(‖b.repr.symm y‖ ^ 2 / 2)) *
        exp (-(t ^ 2 / 2 * (star (b.repr.symm y).ofLp ⬝ᵥ M.mulVec (b.repr.symm y).ofLp))) = _
  simp_rw [hrew]
  have hmp_euc := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  rw [← hmp_euc.integral_comp' (g := fun y : EuclideanSpace ℝ (Fin n) =>
    ∏ i : Fin n, exp (-((1 + t ^ 2 * hM.isHermitian.eigenvalues i) / 2) * (y i) ^ 2))]
  change ∫ y : Fin n → ℝ,
      ∏ i : Fin n, exp (-((1 + t ^ 2 * hM.isHermitian.eigenvalues i) / 2) * (y i) ^ 2) = _
  rw [show (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) from rfl]
  rw [integral_fintype_prod_eq_prod (f := fun i (x : ℝ) =>
    exp (-((1 + t ^ 2 * hM.isHermitian.eigenvalues i) / 2) * x ^ 2))]
  have hfactor : ∀ i : Fin n,
      ∫ x : ℝ, exp (-((1 + t ^ 2 * hM.isHermitian.eigenvalues i) / 2) * x ^ 2) =
      (2 * π) ^ ((1 : ℝ) / 2) * (1 + t ^ 2 * hM.isHermitian.eigenvalues i) ^ (-(1 : ℝ) / 2) := by
    intro i
    have hlam : 0 ≤ hM.isHermitian.eigenvalues i := hM.eigenvalues_nonneg i
    have hpos : 0 < 1 + t ^ 2 * hM.isHermitian.eigenvalues i := by positivity
    rw [integral_gaussian ((1 + t ^ 2 * hM.isHermitian.eigenvalues i) / 2),
      Real.sqrt_eq_rpow,
      show π / ((1 + t ^ 2 * hM.isHermitian.eigenvalues i) / 2) =
        (2 * π) / (1 + t ^ 2 * hM.isHermitian.eigenvalues i) by field_simp [hpos.ne'],
      Real.div_rpow (by positivity) hpos.le, div_eq_mul_inv,
      ← Real.rpow_neg hpos.le, neg_div]
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    ← Real.rpow_natCast ((2 * π) ^ ((1 : ℝ) / 2)) n,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * π),
    show (1 : ℝ) / 2 * (n : ℝ) = (n : ℝ) / 2 by ring,
    det_one_add_smul_eigen M hM t,
    Real.finsetProd_rpow Finset.univ (fun i => 1 + t ^ 2 * hM.isHermitian.eigenvalues i)
      (fun i _ => by have := hM.eigenvalues_nonneg i; positivity)]

private lemma gaussian_quadratic_integrable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.PosSemidef) (t : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      exp (-(‖x‖ ^ 2 / 2)) * exp (-(t ^ 2 / 2 * (star x.ofLp ⬝ᵥ M.mulVec x.ofLp)))) := by
  let b := hM.isHermitian.eigenvectorBasis
  have hmp_iso : MeasurePreserving b.repr.symm volume volume := b.repr.symm.measurePreserving
  rw [← hmp_iso.integrable_comp_emb b.repr.symm.toHomeomorph.measurableEmbedding]
  have hmp_euc := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  rw [← hmp_euc.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  have hrew : (fun y : Fin n → ℝ =>
      exp (-(‖b.repr.symm (WithLp.toLp 2 y)‖ ^ 2 / 2)) *
        exp (-(t ^ 2 / 2 * (star (b.repr.symm (WithLp.toLp 2 y)).ofLp ⬝ᵥ
          M.mulVec (b.repr.symm (WithLp.toLp 2 y)).ofLp)))) =
      (fun y : Fin n → ℝ => ∏ i : Fin n,
        exp (-((1 + t ^ 2 * hM.isHermitian.eigenvalues i) / 2) * (y i) ^ 2)) := by
    ext y
    rw [b.repr.symm.norm_map, EuclideanSpace.norm_sq_eq, quad_form_eigen M hM _,
      ← Real.exp_add, ← Real.exp_sum]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs, Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change Integrable _ _
  simp only [Function.comp_def]
  change Integrable (fun y : Fin n → ℝ =>
      exp (-(‖b.repr.symm (WithLp.toLp 2 y)‖ ^ 2 / 2)) *
        exp (-(t ^ 2 / 2 * (star (b.repr.symm (WithLp.toLp 2 y)).ofLp ⬝ᵥ
          M.mulVec (b.repr.symm (WithLp.toLp 2 y)).ofLp)))) _
  rw [hrew]
  rw [show (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) from rfl]
  exact Integrable.fintype_prod (fun i =>
    integrable_exp_neg_mul_sq (by have := hM.eigenvalues_nonneg i; positivity))

private lemma main_proof {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.sqrt (star u.1.ofLp ⬝ᵥ M.mulVec u.1.ofLp)
      ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))).toSphere =
    (2 * Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2)) *
      ∫ t in Set.Ioi (0 : ℝ),
        (1 - (Matrix.det (1 + (t ^ 2) • M)) ^ (-(1 : ℝ) / 2)) / t ^ 2 := by
  by_cases hn : n = 0
  · subst hn
    have hdet : ∀ t : ℝ, Matrix.det (1 + (t ^ 2) • M) = 1 := fun _ => by simp
    simp [hdet]
  have : NeZero n := ⟨hn⟩
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun x => star x.ofLp ⬝ᵥ M.mulVec x.ofLp
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  have hq_cont : Continuous q := by
    change Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
      ∑ i : Fin n, x.ofLp i * ∑ j : Fin n, M i j * x.ofLp j)
    fun_prop
  have hq_nn : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ q x := fun x => quad_form_nonneg M hM x
  let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ≥0∞ := fun x t =>
    ENNReal.ofReal (exp (-(‖x‖ ^ 2 / 2)) * ((1 - exp (-(q x * t ^ 2 / 2))) / t ^ 2))
  have hF_meas : Measurable (Function.uncurry F) := by
    refine ENNReal.measurable_ofReal.comp ?_
    refine (Real.continuous_exp.comp (((continuous_norm.comp continuous_fst).pow 2).div_const 2).neg).measurable.mul ?_
    refine (measurable_const.sub (Real.measurable_exp.comp
      ((((hq_cont.comp continuous_fst).mul ((continuous_snd.pow 2))).div_const 2).neg).measurable)).div
      (continuous_snd.pow 2).measurable
  -- Tonelli swap in ℝ≥0∞
  have hswap : ∫⁻ x : EuclideanSpace ℝ (Fin n), ∫⁻ t in Ioi (0 : ℝ), F x t ∂volume ∂μ =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : EuclideanSpace ℝ (Fin n), F x t ∂μ ∂volume :=
    lintegral_lintegral_swap hF_meas.aemeasurable
  -- Evaluate inner integral on LHS: ∫⁻ t in Ioi 0, F x t
  have hL_inner : ∀ x : EuclideanSpace ℝ (Fin n), ∫⁻ t in Ioi (0 : ℝ), F x t =
      ENNReal.ofReal (sqrt (π / 2) * (exp (-(‖x‖ ^ 2 / 2)) * sqrt (q x))) := by
    intro x
    have hnn_t : ∀ t : ℝ, 0 ≤ exp (-(‖x‖ ^ 2 / 2)) * ((1 - exp (-(q x * t ^ 2 / 2))) / t ^ 2) := by
      intro t
      refine mul_nonneg (exp_pos _).le (div_nonneg ?_ (sq_nonneg t))
      have : -(q x * t ^ 2 / 2) ≤ 0 := neg_nonpos.mpr (div_nonneg (mul_nonneg (hq_nn x) (sq_nonneg t)) two_pos.le)
      linarith [exp_le_one_iff.mpr this]
    have hint_t : IntegrableOn (fun t : ℝ => (1 - exp (-(q x * t ^ 2 / 2))) / t ^ 2) (Ioi 0) := by
      rcases eq_or_lt_of_le (hq_nn x) with hq0 | hqpos
      · simp [← hq0]
      · have hcont_g : ContinuousOn (fun t : ℝ => (1 - exp (-(q x * t ^ 2 / 2))) / t ^ 2) (Ioi 0) := by
          intro t ht
          have hnum : ContinuousAt (fun s : ℝ => 1 - exp (-(q x * s ^ 2 / 2))) t :=
            continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
              (((continuous_const.mul (continuous_pow 2)).div_const 2).neg.continuousAt))
          exact (hnum.div (continuous_pow 2).continuousAt (pow_ne_zero 2 (ne_of_gt ht))).continuousWithinAt
        have hdom : IntegrableOn (fun t : ℝ => if t ≤ 1 then q x / 2 else 1 / t ^ 2) (Ioi 0) := by
          rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
          refine ⟨(integrableOn_const (C := q x / 2) (hs := measure_Ioc_lt_top.ne)).congr_fun
            (fun t ht => by simp [ht.2]) measurableSet_Ioc, ?_⟩
          exact (integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) zero_lt_one).congr_fun
            (fun t ht => by simp [not_le.mpr (mem_Ioi.mp ht), rpow_neg (le_of_lt (zero_lt_one.trans (mem_Ioi.mp ht)))])
            measurableSet_Ioi
        refine hdom.mono' (hcont_g.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t ^ 2 := sq_pos_of_pos ht
        rw [Real.norm_of_nonneg (div_nonneg (by
          linarith [exp_le_one_iff.mpr (show -(q x * t ^ 2 / 2) ≤ 0 by
            exact neg_nonpos.mpr (div_nonneg (mul_nonneg hqpos.le ht0.le) two_pos.le))]) ht0.le)]
        split_ifs with hle
        · rw [div_le_iff₀ ht0]
          have := add_one_le_exp (-(q x * t ^ 2 / 2))
          linarith
        · apply div_le_div_of_nonneg_right _ ht0.le
          linarith [exp_pos (-(q x * t ^ 2 / 2))]
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_t.const_mul _)
      (Eventually.of_forall hnn_t), integral_const_mul, one_dim_sqrt_integral (hq_nn x)]
    congr 1; ring
  simp_rw [hL_inner] at hswap
  -- Polar coordinates on LHS in ℝ≥0∞
  have hL_polar : ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (sqrt (π / 2) * (exp (-(‖x‖ ^ 2 / 2)) * sqrt (q x))) ∂μ =
      ENNReal.ofReal (sqrt (π / 2)) *
        ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r ^ n * exp (-(r ^ 2 / 2))) *
        ENNReal.ofReal (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, sqrt (q u.1) ∂μ.toSphere) := by
    have h0 : μ ({0} : Set (EuclideanSpace ℝ (Fin n))) = 0 := measure_singleton 0
    rw [← lintegral_add_compl _ (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin n))),
      setLIntegral_measure_zero _ _ h0, zero_add]
    have hmp := μ.measurePreserving_homeomorphUnitSphereProd
    have hcomap : ∫⁻ x in ({0} : Set (EuclideanSpace ℝ (Fin n)))ᶜ,
        ENNReal.ofReal (sqrt (π / 2) * (exp (-(‖x‖ ^ 2 / 2)) * sqrt (q x))) ∂μ =
        ∫⁻ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
          ENNReal.ofReal (sqrt (π / 2) * (exp (-(‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 / 2)) * sqrt (q x)))
          ∂(μ.comap Subtype.val) :=
      (lintegral_subtype_comap (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin n))).compl _).symm
    rw [hcomap]
    have hhomeo : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ),
        let x : EuclideanSpace ℝ (Fin n) := ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))).symm p).1
        ENNReal.ofReal (sqrt (π / 2) * (exp (-(‖x‖ ^ 2 / 2)) * sqrt (q x))) =
        ENNReal.ofReal (sqrt (π / 2)) *
          (ENNReal.ofReal (sqrt (q p.1.1)) * ENNReal.ofReal (p.2.1 * exp (-(p.2.1 ^ 2 / 2)))) := by
      intro p
      have hr : 0 ≤ p.2.1 := p.2.2.le
      have hx : ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))).symm p).1 = p.2.1 • p.1.1 := rfl
      have hnorm : ‖((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))).symm p).1‖ = p.2.1 := by
        rw [hx, norm_smul, Real.norm_of_nonneg hr, mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
      have hq_smul : q (p.2.1 • p.1.1) = p.2.1 ^ 2 * q p.1.1 := by
        dsimp only [q]
        simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, sq]; ring
      dsimp only
      rw [hnorm, hx, hq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr,
        ← ENNReal.ofReal_mul (sqrt_nonneg _), ← ENNReal.ofReal_mul (sqrt_nonneg _)]
      congr 1; ring
    have hmp_symm := hmp.symm (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))).toMeasurableEquiv
    rw [← hmp_symm.lintegral_comp_emb (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))).symm.measurableEmbedding]
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1 = n - 1 := by simp
    have hvol : ∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ),
        ENNReal.ofReal (sqrt (π / 2)) *
          (ENNReal.ofReal (sqrt (q p.1.1)) * ENNReal.ofReal (p.2.1 * exp (-(p.2.1 ^ 2 / 2))))
        ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1))) =
      ENNReal.ofReal (sqrt (π / 2)) *
        (∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ENNReal.ofReal (sqrt (q u.1)) ∂μ.toSphere) *
        (∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (r.1 * exp (-(r.1 ^ 2 / 2)))
          ∂(Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1))) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [lintegral_prod _ (by fun_prop)]
      have hinner : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (sqrt (q u.1)) * ENNReal.ofReal (r.1 * exp (-(r.1 ^ 2 / 2)))
            ∂(Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1)) =
          ENNReal.ofReal (sqrt (q u.1)) *
            ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (r.1 * exp (-(r.1 ^ 2 / 2)))
              ∂(Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1)) :=
        fun _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      simp_rw [hinner]
      rw [lintegral_mul_const _ (by fun_prop)]
      ring
    trans ∫⁻ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ),
        ENNReal.ofReal (sqrt (π / 2)) *
          (ENNReal.ofReal (sqrt (q p.1.1)) * ENNReal.ofReal (p.2.1 * exp (-(p.2.1 ^ 2 / 2))))
        ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1)))
    · exact lintegral_congr hhomeo
    rw [hvol]
    -- Convert volumeIoiPow integral to Lebesgue integral on Ioi 0
    have hrad_l : ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (r.1 * exp (-(r.1 ^ 2 / 2)))
        ∂(Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1)) =
      ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r ^ n * exp (-(r ^ 2 / 2))) := by
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
        (by fun_prop) (by fun_prop)]
      simp only [Pi.mul_apply]
      rw [lintegral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1)) *
          ENNReal.ofReal (r * exp (-(r ^ 2 / 2))))]
      have hcongr : ∀ r ∈ Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1)) * ENNReal.ofReal (r * exp (-(r ^ 2 / 2))) =
          ENNReal.ofReal (r ^ n * exp (-(r ^ 2 / 2))) := by
        intro r hr
        rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _), hdim]
        congr 1
        have : r ^ (n - 1) * r = r ^ n := by
          cases n with
          | zero => exact (hn rfl).elim
          | succ k => simp [pow_succ]
        calc r ^ (n - 1) * (r * exp (-(r ^ 2 / 2))) = (r ^ (n - 1) * r) * exp (-(r ^ 2 / 2)) := by ring
          _ = r ^ n * exp (-(r ^ 2 / 2)) := by rw [this]
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
      have hrad_int : IntegrableOn (fun r : ℝ => r ^ n * exp (-(r ^ 2 / 2))) (Ioi 0) := by
        have h := integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
          (s := (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        refine h.congr_fun (fun r hr => ?_) measurableSet_Ioi
        dsimp only; rw [rpow_natCast]; congr 1; congr 1; ring
      exact (ofReal_integral_eq_lintegral_ofReal hrad_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr =>
          mul_nonneg (pow_nonneg hr.le _) (exp_pos _).le)).symm
    have hsph_l : ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ENNReal.ofReal (sqrt (q u.1)) ∂μ.toSphere =
        ENNReal.ofReal (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, sqrt (q u.1) ∂μ.toSphere) := by
      have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
      have hcont_s : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => sqrt (q u.1)) :=
        Real.continuous_sqrt.comp (hq_cont.comp continuous_subtype_val)
      exact (ofReal_integral_eq_lintegral_ofReal
        (hcont_s.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun _ => sqrt_nonneg _)).symm
    rw [hrad_l, hsph_l]
    ring
  -- Evaluate inner integral on RHS: ∫⁻ x : EuclideanSpace ℝ (Fin n), F x t
  have hR_inner : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ x : EuclideanSpace ℝ (Fin n), F x t ∂μ =
      ENNReal.ofReal ((2 * π) ^ ((n : ℝ) / 2)) *
        ENNReal.ofReal ((1 - (Matrix.det (1 + (t ^ 2) • M)) ^ (-(1 : ℝ) / 2)) / t ^ 2) := by
    intro t ht
    have ht0 : 0 < t ^ 2 := sq_pos_of_pos ht
    have h_int1 := gaussian_quadratic_integrable M hM 0
    have h_int2 := gaussian_quadratic_integrable M hM t
    have h_eq1 : (fun x : EuclideanSpace ℝ (Fin n) => exp (-(‖x‖ ^ 2 / 2))) =
        (fun x : EuclideanSpace ℝ (Fin n) => exp (-(‖x‖ ^ 2 / 2)) * exp (-(0 ^ 2 / 2 * q x))) := by
      ext x; simp
    have h_int_sub : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
        exp (-(‖x‖ ^ 2 / 2)) - exp (-(‖x‖ ^ 2 / 2)) * exp (-(t ^ 2 / 2 * q x))) μ :=
      (h_eq1 ▸ h_int1).sub h_int2
    have hnn_x : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ exp (-(‖x‖ ^ 2 / 2)) * ((1 - exp (-(q x * t ^ 2 / 2))) / t ^ 2) := by
      intro x
      refine mul_nonneg (exp_pos _).le (div_nonneg ?_ ht0.le)
      have : -(q x * t ^ 2 / 2) ≤ 0 := neg_nonpos.mpr (div_nonneg (mul_nonneg (hq_nn x) ht0.le) two_pos.le)
      linarith [exp_le_one_iff.mpr this]
    have hrew_x : (fun x : EuclideanSpace ℝ (Fin n) => exp (-(‖x‖ ^ 2 / 2)) * ((1 - exp (-(q x * t ^ 2 / 2))) / t ^ 2)) =
        (fun x : EuclideanSpace ℝ (Fin n) => (t ^ 2)⁻¹ * (exp (-(‖x‖ ^ 2 / 2)) -
          exp (-(‖x‖ ^ 2 / 2)) * exp (-(t ^ 2 / 2 * q x)))) := by
      ext x
      rw [show q x * t ^ 2 / 2 = t ^ 2 / 2 * q x by ring]
      ring
    rw [show (∫⁻ x : EuclideanSpace ℝ (Fin n), F x t ∂μ) =
        ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin n), exp (-(‖x‖ ^ 2 / 2)) * ((1 - exp (-(q x * t ^ 2 / 2))) / t ^ 2) ∂μ) by
      exact (ofReal_integral_eq_lintegral_ofReal (hrew_x ▸ h_int_sub.const_mul _)
        (Eventually.of_forall hnn_x)).symm]
    rw [hrew_x, integral_const_mul, integral_sub (h_eq1 ▸ h_int1) h_int2]
    have hg1 := gaussian_quadratic_integral M hM 0
    have hg2 := gaussian_quadratic_integral M hM t
    simp only [sq, zero_mul, zero_div, neg_zero, exp_zero, mul_one, zero_smul, add_zero,
      Matrix.det_one, Real.one_rpow] at hg1
    have hg1' : ∫ x : EuclideanSpace ℝ (Fin n), exp (-(‖x‖ ^ 2 / 2)) ∂μ = (2 * π) ^ ((n : ℝ) / 2) := by
      simpa only [sq] using hg1
    rw [hg1', hg2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  rw [hL_polar, setLIntegral_congr_fun measurableSet_Ioi hR_inner,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hswap
  -- Simplify constants and cancel
  rw [radial_gamma_integral hn] at hswap
  have hdet_nn : ∀ t ∈ Ioi (0 : ℝ),
      0 ≤ (1 - (Matrix.det (1 + (t ^ 2) • M)) ^ (-(1 : ℝ) / 2)) / t ^ 2 := by
    intro t ht
    refine div_nonneg ?_ (sq_nonneg t)
    rw [det_one_add_smul_eigen M hM t]
    have hprod_ge1 : (1 : ℝ) ≤ ∏ i : Fin n, (1 + t ^ 2 * hM.isHermitian.eigenvalues i) := by
      refine Finset.one_le_prod fun i _ => ?_
      have := hM.eigenvalues_nonneg i
      linarith [mul_nonneg (sq_nonneg t) this]
    have hle1 : (∏ i : Fin n, (1 + t ^ 2 * hM.isHermitian.eigenvalues i)) ^ (-(1 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hprod_ge1 (by norm_num)
    linarith
  have hR_int : IntegrableOn
      (fun t : ℝ => (1 - (Matrix.det (1 + (t ^ 2) • M)) ^ (-(1 : ℝ) / 2)) / t ^ 2) (Ioi 0) := by
    have hmeas : Measurable (fun t : ℝ =>
        (1 - (Matrix.det (1 + (t ^ 2) • M)) ^ (-(1 : ℝ) / 2)) / t ^ 2) := by
      simp_rw [det_one_add_smul_eigen M hM]
      fun_prop
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr_norm : ∫⁻ t in Ioi (0 : ℝ),
        ‖(1 - (Matrix.det (1 + (t ^ 2) • M)) ^ (-(1 : ℝ) / 2)) / t ^ 2‖ₑ =
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal ((1 - (Matrix.det (1 + (t ^ 2) • M)) ^ (-(1 : ℝ) / 2)) / t ^ 2) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [Real.enorm_eq_ofReal (hdet_nn t ht)]
    rw [hcongr_norm]
    have hpos_2pi : ENNReal.ofReal ((2 * π) ^ ((n : ℝ) / 2)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hne_top : ENNReal.ofReal (sqrt (π / 2)) *
        ENNReal.ofReal (2 ^ (((n : ℝ) - 1) / 2) * Gamma (((n : ℝ) + 1) / 2)) *
        ENNReal.ofReal (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, sqrt (q u.1) ∂μ.toSphere) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top
    refine lt_top_iff_ne_top.mpr fun htop => ?_
    rw [htop, ENNReal.mul_top hpos_2pi] at hswap
    exact hne_top hswap
  rw [← ofReal_integral_eq_lintegral_ofReal hR_int
    (ae_restrict_of_forall_mem measurableSet_Ioi hdet_nn)] at hswap
  have hreal_eq := congrArg ENNReal.toReal hswap
  have hG_pos : 0 < Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2_nn : (0 : ℝ) ≤ 2 ^ (((n : ℝ) - 1) / 2) := Real.rpow_nonneg two_pos.le _
  have hS_nn : 0 ≤ ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, sqrt (q u.1) ∂μ.toSphere :=
    integral_nonneg fun _ => sqrt_nonneg _
  have hR_nn : 0 ≤ ∫ t in Ioi (0 : ℝ),
      (1 - (Matrix.det (1 + (t ^ 2) • M)) ^ (-(1 : ℝ) / 2)) / t ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi hdet_nn
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sqrt_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg h2_nn hG_pos.le),
    ENNReal.toReal_ofReal hS_nn,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (2 * π) ^ ((n : ℝ) / 2)),
    ENNReal.toReal_ofReal hR_nn] at hreal_eq
  -- Final constant simplification:
  -- (2π)^(n/2) / (sqrt(π/2) * 2^((n-1)/2) * Gamma((n+1)/2)) = 2 * π^((n-1)/2) / Gamma((n+1)/2)
  have hcoeff_pos : 0 < sqrt (π / 2) * (2 ^ (((n : ℝ) - 1) / 2) * Gamma (((n : ℝ) + 1) / 2)) := by
    positivity
  have hconst : (2 * π) ^ ((n : ℝ) / 2) /
      (sqrt (π / 2) * (2 ^ (((n : ℝ) - 1) / 2) * Gamma (((n : ℝ) + 1) / 2))) =
      2 * π ^ (((n : ℝ) - 1) / 2) / Gamma (((n : ℝ) + 1) / 2) := by
    rw [Real.mul_rpow two_pos.le Real.pi_pos.le, Real.sqrt_eq_rpow,
      Real.div_rpow Real.pi_pos.le two_pos.le]
    have h2 : (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2) / (2 : ℝ) ^ (((n : ℝ) - 1) / 2) = 2 := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_sub two_pos]
      rw [show (n : ℝ) / 2 + 1 / 2 - ((n : ℝ) - 1) / 2 = (1 : ℝ) by ring, Real.rpow_one]
    have hpi : π ^ ((n : ℝ) / 2) / π ^ ((1 : ℝ) / 2) = π ^ (((n : ℝ) - 1) / 2) := by
      rw [← Real.rpow_sub Real.pi_pos]
      congr 1; ring
    have h2p : (2 : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
    have hpip : π ^ ((1 : ℝ) / 2) ≠ 0 := by positivity
    have h2m : (2 : ℝ) ^ (((n : ℝ) - 1) / 2) ≠ 0 := by positivity
    calc (2 : ℝ) ^ ((n : ℝ) / 2) * π ^ ((n : ℝ) / 2) /
          (π ^ ((1 : ℝ) / 2) / (2 : ℝ) ^ ((1 : ℝ) / 2) *
            ((2 : ℝ) ^ (((n : ℝ) - 1) / 2) * Gamma (((n : ℝ) + 1) / 2)))
        = ((2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2) / (2 : ℝ) ^ (((n : ℝ) - 1) / 2)) *
            (π ^ ((n : ℝ) / 2) / π ^ ((1 : ℝ) / 2)) / Gamma (((n : ℝ) + 1) / 2) := by
          field_simp [h2p, hpip, h2m, hG_pos.ne']
      _ = 2 * π ^ (((n : ℝ) - 1) / 2) / Gamma (((n : ℝ) + 1) / 2) := by rw [h2, hpi]
  calc ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, sqrt (q u.1) ∂μ.toSphere
      = (sqrt (π / 2) * (2 ^ (((n : ℝ) - 1) / 2) * Gamma (((n : ℝ) + 1) / 2)) *
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, sqrt (q u.1) ∂μ.toSphere) /
          (sqrt (π / 2) * (2 ^ (((n : ℝ) - 1) / 2) * Gamma (((n : ℝ) + 1) / 2))) := by
        field_simp [hcoeff_pos.ne']
    _ = ((2 * π) ^ ((n : ℝ) / 2) *
          ∫ t in Ioi (0 : ℝ), (1 - (Matrix.det (1 + (t ^ 2) • M)) ^ (-(1 : ℝ) / 2)) / t ^ 2) /
          (sqrt (π / 2) * (2 ^ (((n : ℝ) - 1) / 2) * Gamma (((n : ℝ) + 1) / 2))) := by
        rw [hreal_eq]
    _ = ((2 * π) ^ ((n : ℝ) / 2) /
          (sqrt (π / 2) * (2 ^ (((n : ℝ) - 1) / 2) * Gamma (((n : ℝ) + 1) / 2)))) *
          ∫ t in Ioi (0 : ℝ), (1 - (Matrix.det (1 + (t ^ 2) • M)) ^ (-(1 : ℝ) / 2)) / t ^ 2 := by
        ring
    _ = (2 * π ^ (((n : ℝ) - 1) / 2) / Gamma (((n : ℝ) + 1) / 2)) *
          ∫ t in Ioi (0 : ℝ), (1 - (Matrix.det (1 + (t ^ 2) • M)) ^ (-(1 : ℝ) / 2)) / t ^ 2 := by
        rw [hconst]

end OMA.P_mo_102857

theorem OMA.solution : type_of% @OMA.S_mo_102857.main := by
  intro n M hM
  exact OMA.P_mo_102857.main_proof M hM
