import OMAStatements.S_mo_183072
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Trace.Basic

open scoped MatrixGroups ModularForm Real Topology Manifold
open Complex UpperHalfPlane Matrix Filter Function

namespace DisproofMO183072

open OMA.S_mo_183072

private noncomputable abbrev Δ := ModularForm.discriminant
private noncomputable abbrev 𝕢 := Periodic.qParam

private lemma mat2_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private lemma coe_SL_apply (γ : SL(2, ℤ)) (i j : Fin 2) :
    ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = (γ.1 i j : ℝ) := rfl

private lemma coe_SL_det (γ : SL(2, ℤ)) : ((γ : GL (Fin 2) ℝ)).det.val = 1 := by
  change (γ.1.map (Int.cast : ℤ → ℝ)).det = 1
  simp only [det_fin_two, Matrix.map_apply]
  have h := γ.2
  rw [det_fin_two] at h
  exact_mod_cast h

private lemma coe_T_GL :
    ((ModularGroup.T : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1; 0, 1] := by
  apply mat2_ext <;> rw [coe_SL_apply] <;> simp [ModularGroup.T]

/-! ### Section 1: Exact second Fourier coefficient `(qExpansion 1 Δ).coeff 2 = -24` -/

private lemma norm_finset_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖(∏ i ∈ s, (1 + a i)) - 1‖ ≤ (∏ i ∈ s, (1 + ‖a i‖)) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hsplit : (1 + a j) * (∏ i ∈ t, (1 + a i)) - 1 =
        a j * ((∏ i ∈ t, (1 + a i)) - 1) + a j + ((∏ i ∈ t, (1 + a i)) - 1) := by ring
    rw [hsplit]
    have h1 := norm_add_le (a j * ((∏ i ∈ t, (1 + a i)) - 1) + a j) ((∏ i ∈ t, (1 + a i)) - 1)
    have h2 := norm_add_le (a j * ((∏ i ∈ t, (1 + a i)) - 1)) (a j)
    rw [norm_mul] at h2
    have h3 : ‖a j‖ * ‖(∏ i ∈ t, (1 + a i)) - 1‖ ≤ ‖a j‖ * ((∏ i ∈ t, (1 + ‖a i‖)) - 1) :=
      mul_le_mul_of_nonneg_left ih (norm_nonneg _)
    linarith

private lemma multipliable_one_sub_pow_add_two {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ ↦ 1 - q ^ (n + 2) := by
  apply multipliable_one_add_of_summable (f := fun n ↦ -q ^ (n + 2))
  simpa using (summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)

private lemma tprod_one_sub_pow_eq_mul {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' i : ℕ, (1 - q ^ (i + 1))) = (1 - q) * (∏' i : ℕ, (1 - q ^ (i + 2))) := by
  have h1 := (ModularForm.multipliable_one_sub_pow hq).hasProd.tendsto_prod_nat
  have h2 := (multipliable_one_sub_pow_add_two hq).hasProd.tendsto_prod_nat.const_mul (1 - q)
  have h1' : Tendsto (fun N : ℕ ↦ (1 - q) * ∏ i ∈ Finset.range N, (1 - q ^ (i + 2)))
      atTop (𝓝 (∏' i : ℕ, (1 - q ^ (i + 1)))) := by
    refine (h1.comp (Filter.tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
    simp only [Function.comp_apply, Finset.prod_range_succ', zero_add, pow_one]
    rw [mul_comm]
  exact tendsto_nhds_unique h1' h2

private lemma norm_tprod_tail_sub_one_le {q : ℂ} (hq : ‖q‖ < 1 / 2) :
    ‖(∏' i : ℕ, (1 - q ^ (i + 2))) - 1‖ ≤ Real.exp (2 * ‖q‖ ^ 2) - 1 := by
  have hq1 : ‖q‖ < 1 := lt_trans hq (by norm_num)
  have hm := multipliable_one_sub_pow_add_two hq1
  have hlim : Tendsto (fun N : ℕ ↦ ‖(∏ i ∈ Finset.range N, (1 - q ^ (i + 2))) - 1‖)
      atTop (𝓝 ‖(∏' i : ℕ, (1 - q ^ (i + 2))) - 1‖) :=
    (hm.hasProd.tendsto_prod_nat.sub tendsto_const_nhds).norm
  refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
  have hbound1 : ‖(∏ i ∈ Finset.range N, (1 - q ^ (i + 2))) - 1‖ ≤
      (∏ i ∈ Finset.range N, (1 + ‖q‖ ^ (i + 2))) - 1 := by
    simpa [sub_eq_add_neg, norm_neg, norm_pow] using
      norm_finset_prod_one_add_sub_one_le (Finset.range N) (fun i ↦ -q ^ (i + 2))
  have hbound2 : (∏ i ∈ Finset.range N, (1 + ‖q‖ ^ (i + 2))) ≤
      Real.exp (∑ i ∈ Finset.range N, ‖q‖ ^ (i + 2)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun i _ ↦ by positivity) fun i _ ↦ ?_
    linarith [Real.add_one_le_exp (‖q‖ ^ (i + 2))]
  have hsum : ∑ i ∈ Finset.range N, ‖q‖ ^ (i + 2) ≤ 2 * ‖q‖ ^ 2 := by
    have hfactor : ∑ i ∈ Finset.range N, ‖q‖ ^ (i + 2) =
        ‖q‖ ^ 2 * ∑ i ∈ Finset.range N, ‖q‖ ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_add, mul_comm]
    rw [hfactor]
    have hgeom : ∑ i ∈ Finset.range N, ‖q‖ ^ i ≤ 2 := by
      have h1 : ∑ i ∈ Finset.range N, ‖q‖ ^ i ≤ ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) hq.le i
      have h2 : ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i < 2 := by
        rw [geom_sum_eq (by norm_num)]
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
        have hcalc : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
        linarith
      linarith
    nlinarith [sq_nonneg ‖q‖]
  have hexp : Real.exp (∑ i ∈ Finset.range N, ‖q‖ ^ (i + 2)) ≤ Real.exp (2 * ‖q‖ ^ 2) :=
    Real.exp_le_exp.mpr hsum
  linarith

private lemma tprod_tail_zero : (∏' i : ℕ, (1 - (0 : ℂ) ^ (i + 2))) = 1 := by
  simp

private lemma hasDerivAt_tprod_tail_zero :
    HasDerivAt (fun q : ℂ ↦ ∏' i : ℕ, (1 - q ^ (i + 2))) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, tprod_tail_zero]
  have hreal : Tendsto (fun r : ℝ ↦ (Real.exp (2 * r ^ 2) - 1) / r) (𝓝[>] 0) (𝓝 0) := by
    have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * r ^ 2)) 0 0 := by
      have h1 : HasDerivAt (fun r : ℝ ↦ 2 * r ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (2 : ℝ)
      simpa using h1.exp
    have ht := hasDerivAt_iff_tendsto_slope_zero.mp hd
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun x hx ↦ ne_of_gt hx
    have ht' := ht.mono_left (nhdsWithin_mono 0 hsub)
    simpa [div_eq_inv_mul, smul_eq_mul] using ht'
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rw [Metric.tendsto_nhdsWithin_nhds] at hreal
  obtain ⟨δ, hδ, hδ_spec⟩ := hreal ε hε
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun t ht hdist ↦ ?_⟩
  have ht0 : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have ht_lt_half : ‖t‖ < 1 / 2 :=
    lt_of_lt_of_le (by simpa [dist_zero_right] using hdist) (min_le_right _ _)
  have ht_lt_δ : ‖t‖ < δ :=
    lt_of_lt_of_le (by simpa [dist_zero_right] using hdist) (min_le_left _ _)
  have hbound := norm_tprod_tail_sub_one_le ht_lt_half
  have hreal_bound := hδ_spec ht0 (by simpa [Real.dist_eq, abs_of_pos ht0] using ht_lt_δ)
  rw [Real.dist_eq, sub_zero] at hreal_bound
  have hnonneg : 0 ≤ (Real.exp (2 * ‖t‖ ^ 2) - 1) / ‖t‖ := by
    have : 1 ≤ Real.exp (2 * ‖t‖ ^ 2) := Real.one_le_exp (by positivity)
    exact div_nonneg (by linarith) ht0.le
  rw [abs_of_nonneg hnonneg] at hreal_bound
  rw [dist_zero_right, smul_eq_mul, norm_mul, norm_inv]
  have hle : ‖t‖⁻¹ * ‖(∏' i : ℕ, (1 - t ^ (i + 2))) - 1‖ ≤
      (Real.exp (2 * ‖t‖ ^ 2) - 1) / ‖t‖ := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr ht0.le)
  exact lt_of_le_of_lt hle hreal_bound

private lemma hasDerivAt_tprod_one_sub_pow_zero :
    HasDerivAt (fun q : ℂ ↦ ∏' i : ℕ, (1 - q ^ (i + 1))) (-1) 0 := by
  have hmul : HasDerivAt (fun q : ℂ ↦ (1 - q) * (∏' i : ℕ, (1 - q ^ (i + 2)))) (-1) 0 := by
    have h1 : HasDerivAt (fun q : ℂ ↦ (1 : ℂ) - q) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub (hasDerivAt_id (0 : ℂ))
    have h2 := h1.fun_mul hasDerivAt_tprod_tail_zero
    simpa [tprod_tail_zero] using h2
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
  exact tprod_one_sub_pow_eq_mul (by simpa [Metric.mem_ball, dist_zero_right] using hq)

private lemma tprod_one_sub_pow_zero : (∏' i : ℕ, (1 - (0 : ℂ) ^ (i + 1))) = 1 := by
  simp

private lemma discriminant_qExpansion_coeff_two :
    (qExpansion 1 Δ).coeff 2 = -24 := by
  let R : ℂ → ℂ := fun q ↦ ∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24
  have hR_eq : ∀ q ∈ Metric.ball (0 : ℂ) 1,
      R q = (∏' i : ℕ, (1 - q ^ (i + 1))) ^ 24 := fun q hq ↦
    (ModularForm.multipliable_one_sub_pow
      (by simpa [Metric.mem_ball, dist_zero_right] using hq)).tprod_pow 24
  have hR_deriv : HasDerivAt R (-24) 0 := by
    have hp : HasDerivAt (fun q : ℂ ↦ (∏' i : ℕ, (1 - q ^ (i + 1))) ^ 24) (-24) 0 := by
      have h := hasDerivAt_tprod_one_sub_pow_zero.fun_pow 24
      simpa [tprod_one_sub_pow_zero] using h
    refine hp.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
    exact hR_eq q hq
  have hR_diff : DifferentiableOn ℂ R (Metric.ball 0 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow_pow 24
  have hderiv_eq : deriv (cuspFunction 1 Δ) =ᶠ[𝓝 (0 : ℂ)] fun q ↦ R q + q * deriv R q := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
    have hev : cuspFunction 1 Δ =ᶠ[𝓝 q] fun w ↦ w * R w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hq] with w hw
      exact ModularForm.discriminant_cuspFunction_eqOn hw
    rw [hev.deriv_eq]
    have hRq : DifferentiableAt ℂ R q := hR_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hq)
    simpa using ((hasDerivAt_id q).fun_mul hRq.hasDerivAt).deriv
  have hR_diff_deriv : DifferentiableAt ℂ (deriv R) 0 := by
    have hcd : ContDiffOn ℂ (⊤ : ℕ∞) R (Metric.ball 0 1) := hR_diff.contDiffOn Metric.isOpen_ball
    have hd1 : ContDiffOn ℂ (⊤ : ℕ∞) (deriv R) (Metric.ball 0 1) := by
      simpa using hcd.deriv_of_isOpen Metric.isOpen_ball (by simp)
    exact (hd1.differentiableOn (by simp)).differentiableAt
      (Metric.ball_mem_nhds (0 : ℂ) one_pos)
  have hiter2 : iteratedDeriv 2 (cuspFunction 1 Δ) 0 = -48 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq.deriv_eq]
    have hmul : HasDerivAt (fun q : ℂ ↦ q * deriv R q) (deriv R 0) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).fun_mul hR_diff_deriv.hasDerivAt
    have hadd := hR_deriv.fun_add hmul
    rw [hadd.deriv, hR_deriv.deriv]
    norm_num
  rw [qExpansion_coeff, hiter2]
  norm_num

/-! ### Section 2: Hecke operators on `S₁₂(SL(2, ℤ))` and multiplicativity of `τ(n)` -/

private lemma fixedDet_reduce_exists_SL2 {m : ℤ} (A : FixedDetMatrix (Fin 2) ℤ m) :
    ∃ u : SL(2, ℤ), FixedDetMatrices.reduce A = u • A := by
  induction A using FixedDetMatrices.reduce_rec with
  | base A h =>
    by_cases h1 : 0 < A.1 0 0
    · refine ⟨ModularGroup.T ^ (-(A.1 0 1 / A.1 1 1)), ?_⟩
      exact FixedDetMatrices.reduce_of_pos h h1
    · refine ⟨ModularGroup.T ^ (-(-A.1 0 1 / -A.1 1 1)) * ModularGroup.S * ModularGroup.S, ?_⟩
      rw [FixedDetMatrices.reduce_of_not_pos h h1, mul_smul, mul_smul]
  | step A hc ih =>
    obtain ⟨u, hu⟩ := ih
    rw [← FixedDetMatrices.reduce_reduceStep hc, hu, FixedDetMatrices.reduceStep]
    refine ⟨u * ModularGroup.S * ModularGroup.T ^ (-(A.1 0 0 / A.1 1 0)), ?_⟩
    simp [mul_smul]

private lemma fixedDet_reps_unique {m : ℤ} (hm : 0 < m)
    {A B : FixedDetMatrix (Fin 2) ℤ m} (hA : A ∈ FixedDetMatrices.reps m)
    (hB : B ∈ FixedDetMatrices.reps m) {u : SL(2, ℤ)} (hu : u • A = B) : A = B := by
  rcases hA with ⟨hA10, hA00, hA01, hA11⟩
  rcases hB with ⟨hB10, hB00, hB01, hB11⟩
  have hAdet : A.1 0 0 * A.1 1 1 = m := by
    have := A.2; rw [det_fin_two, hA10] at this; linarith
  have hA11pos : 0 < A.1 1 1 := by nlinarith
  have hBdet : B.1 0 0 * B.1 1 1 = m := by
    have := B.2; rw [det_fin_two, hB10] at this; linarith
  have hB11pos : 0 < B.1 1 1 := by nlinarith
  have h10 : (u.1 * A.1) 1 0 = B.1 1 0 := congrFun₂ (congrArg Subtype.val hu) 1 0
  have h00 : (u.1 * A.1) 0 0 = B.1 0 0 := congrFun₂ (congrArg Subtype.val hu) 0 0
  have h01 : (u.1 * A.1) 0 1 = B.1 0 1 := congrFun₂ (congrArg Subtype.val hu) 0 1
  have h11 : (u.1 * A.1) 1 1 = B.1 1 1 := congrFun₂ (congrArg Subtype.val hu) 1 1
  simp only [mul_apply, Fin.sum_univ_two, hA10, mul_zero, add_zero] at h10 h00 h01 h11
  have hu10 : u.1 1 0 = 0 := by nlinarith
  have hudet : u.1 0 0 * u.1 1 1 = 1 := by
    have := u.2; rw [det_fin_two, hu10] at this; linarith
  have hu00 : u.1 0 0 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hudet with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · nlinarith
  have hu11 : u.1 1 1 = 1 := by nlinarith
  have hAB11 : A.1 1 1 = B.1 1 1 := by nlinarith
  have hA01_lt : A.1 0 1 < A.1 1 1 := by
    rwa [abs_of_nonneg hA01, abs_of_pos hA11pos] at hA11
  have hB01_lt : B.1 0 1 < A.1 1 1 := by
    rw [hAB11]; rwa [abs_of_nonneg hB01, abs_of_pos hB11pos] at hB11
  have hu01 : u.1 0 1 = 0 := by nlinarith
  have hu_one : u = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hu00, hu01, hu10, hu11]
  rw [hu_one, one_smul] at hu
  exact hu

private noncomputable def fixedDetToGL {m : ℤ} (hm : m ≠ 0)
    (A : FixedDetMatrix (Fin 2) ℤ m) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (A.1.map (Int.cast : ℤ → ℝ)) (by
    have hdet : (A.1.map (Int.cast : ℤ → ℝ)).det = (m : ℝ) := by
      simp only [det_fin_two, Matrix.map_apply]
      have := A.2; rw [det_fin_two] at this
      exact_mod_cast this
    rw [hdet]
    exact_mod_cast hm)

private lemma fixedDetToGL_coe {m : ℤ} (hm : m ≠ 0) (A : FixedDetMatrix (Fin 2) ℤ m) :
    ((fixedDetToGL hm A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      A.1.map (Int.cast : ℤ → ℝ) := rfl

private lemma fixedDetToGL_det {m : ℤ} (hm : m ≠ 0) (A : FixedDetMatrix (Fin 2) ℤ m) :
    (fixedDetToGL hm A).det.val = (m : ℝ) := by
  change (A.1.map (Int.cast : ℤ → ℝ)).det = (m : ℝ)
  simp only [det_fin_two, Matrix.map_apply]
  have := A.2; rw [det_fin_two] at this
  exact_mod_cast this

private lemma fixedDetToGL_smul {m : ℤ} (hm : m ≠ 0) (u : SL(2, ℤ))
    (A : FixedDetMatrix (Fin 2) ℤ m) :
    fixedDetToGL hm (u • A) = (u : GL (Fin 2) ℝ) * fixedDetToGL hm A := by
  ext i j
  change (((u.1 * A.1).map (Int.cast : ℤ → ℝ)) i j) =
    ((u.1.map (Int.cast : ℤ → ℝ)) * (A.1.map (Int.cast : ℤ → ℝ))) i j
  simp only [Matrix.map_apply, mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]

private def fixedDetMulSL {m : ℤ} (A : FixedDetMatrix (Fin 2) ℤ m)
    (γ : SL(2, ℤ)) : FixedDetMatrix (Fin 2) ℤ m :=
  ⟨A.1 * γ.1, by simp [det_mul, A.2]⟩

private lemma fixedDetToGL_mulSL {m : ℤ} (hm : m ≠ 0) (A : FixedDetMatrix (Fin 2) ℤ m)
    (γ : SL(2, ℤ)) :
    fixedDetToGL hm (fixedDetMulSL A γ) =
      fixedDetToGL hm A * (γ : GL (Fin 2) ℝ) := by
  ext i j
  change (((A.1 * γ.1).map (Int.cast : ℤ → ℝ)) i j) =
    ((A.1.map (Int.cast : ℤ → ℝ)) * (γ.1.map (Int.cast : ℤ → ℝ))) i j
  simp only [Matrix.map_apply, mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]

private noncomputable def repsRightPerm {m : ℤ} (hm : 0 < m) (γ : SL(2, ℤ)) :
    Equiv.Perm (FixedDetMatrices.reps m) where
  toFun A := ⟨FixedDetMatrices.reduce (fixedDetMulSL A.1 γ),
    FixedDetMatrices.reduce_mem_reps (ne_of_gt hm) _⟩
  invFun A := ⟨FixedDetMatrices.reduce (fixedDetMulSL A.1 γ⁻¹),
    FixedDetMatrices.reduce_mem_reps (ne_of_gt hm) _⟩
  left_inv A := by
    apply Subtype.ext
    obtain ⟨u1, hu1⟩ := fixedDet_reduce_exists_SL2 (fixedDetMulSL A.1 γ)
    obtain ⟨u2, hu2⟩ := fixedDet_reduce_exists_SL2
      (fixedDetMulSL (FixedDetMatrices.reduce (fixedDetMulSL A.1 γ)) γ⁻¹)
    have hcomb : (u2 * u1) • A.1 =
        FixedDetMatrices.reduce
          (fixedDetMulSL (FixedDetMatrices.reduce (fixedDetMulSL A.1 γ)) γ⁻¹) := by
      rw [hu2]
      apply FixedDetMatrices.ext'
      change (u2.1 * u1.1) * A.1.1 =
        u2.1 * ((FixedDetMatrices.reduce (fixedDetMulSL A.1 γ)).1 * (γ⁻¹).1)
      rw [hu1]
      change (u2.1 * u1.1) * A.1.1 = u2.1 * ((u1.1 * (A.1.1 * γ.1)) * (γ⁻¹).1)
      simp only [Matrix.mul_assoc]
      have hgg : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
      rw [hgg, Matrix.mul_one]
    exact (fixedDet_reps_unique hm A.2
      (FixedDetMatrices.reduce_mem_reps (ne_of_gt hm) _) hcomb).symm
  right_inv A := by
    apply Subtype.ext
    obtain ⟨u1, hu1⟩ := fixedDet_reduce_exists_SL2 (fixedDetMulSL A.1 γ⁻¹)
    obtain ⟨u2, hu2⟩ := fixedDet_reduce_exists_SL2
      (fixedDetMulSL (FixedDetMatrices.reduce (fixedDetMulSL A.1 γ⁻¹)) γ)
    have hcomb : (u2 * u1) • A.1 =
        FixedDetMatrices.reduce
          (fixedDetMulSL (FixedDetMatrices.reduce (fixedDetMulSL A.1 γ⁻¹)) γ) := by
      rw [hu2]
      apply FixedDetMatrices.ext'
      change (u2.1 * u1.1) * A.1.1 =
        u2.1 * ((FixedDetMatrices.reduce (fixedDetMulSL A.1 γ⁻¹)).1 * γ.1)
      rw [hu1]
      change (u2.1 * u1.1) * A.1.1 = u2.1 * ((u1.1 * (A.1.1 * (γ⁻¹).1)) * γ.1)
      simp only [Matrix.mul_assoc]
      have hgg : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
      rw [hgg, Matrix.mul_one]
    exact (fixedDet_reps_unique hm A.2
      (FixedDetMatrices.reduce_mem_reps (ne_of_gt hm) _) hcomb).symm

private lemma delta_slash_SL (γ : SL(2, ℤ)) : Δ ∣[(12 : ℤ)] γ = Δ :=
  SlashInvariantForm.slash_action_generators_SL2Z
    ModularForm.discriminant_S_invariant ModularForm.discriminant_T_invariant γ

private lemma delta_slash_coeGL (γ : SL(2, ℤ)) : Δ ∣[(12 : ℤ)] (γ : GL (Fin 2) ℝ) = Δ :=
  delta_slash_SL γ

private lemma delta_slash_upperTri_isZeroAtImInfty {m : ℤ} (hm : 0 < m)
    {A : FixedDetMatrix (Fin 2) ℤ m} (hA : A ∈ FixedDetMatrices.reps m) :
    IsZeroAtImInfty (Δ ∣[(12 : ℤ)] fixedDetToGL (ne_of_gt hm) A) := by
  rcases hA with ⟨h10, h00, _, _⟩
  have hdet : A.1 0 0 * A.1 1 1 = m := by
    have := A.2; rw [det_fin_two, h10] at this; linarith
  have h11 : 0 < A.1 1 1 := by nlinarith
  have hpos : 0 < (A.1 0 0 : ℝ) / (A.1 1 1 : ℝ) := by positivity
  have htend : Tendsto (fun τ : ℍ ↦ (fixedDetToGL (ne_of_gt hm) A) • τ) atImInfty atImInfty := by
    rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
    have him : ∀ τ : ℍ, ((fixedDetToGL (ne_of_gt hm) A) • τ).im =
        ((A.1 0 0 : ℝ) / (A.1 1 1 : ℝ)) * τ.im := by
      intro τ
      rw [UpperHalfPlane.im_smul_eq_div_normSq, fixedDetToGL_det,
        UpperHalfPlane.denom, fixedDetToGL_coe]
      simp only [Matrix.map_apply, h10, Int.cast_zero, Complex.ofReal_zero, zero_mul, zero_add,
        Complex.ofReal_intCast, Complex.normSq_intCast]
      have hdetR : (m : ℝ) = (A.1 0 0 : ℝ) * (A.1 1 1 : ℝ) := by exact_mod_cast hdet.symm
      rw [abs_of_pos (by exact_mod_cast hm : (0 : ℝ) < m), hdetR]
      have h11R : (A.1 1 1 : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt h11)
      field_simp [h11R]
    simp only [Function.comp_def, him]
    exact (Filter.tendsto_id.const_mul_atTop hpos).comp Filter.tendsto_comap
  have hform : (Δ ∣[(12 : ℤ)] fixedDetToGL (ne_of_gt hm) A) =
      fun τ : ℍ ↦ Δ ((fixedDetToGL (ne_of_gt hm) A) • τ) *
        ((m : ℂ) ^ (11 : ℤ) * ((A.1 1 1 : ℂ)) ^ (-12 : ℤ)) := by
    ext τ
    rw [ModularForm.slash_apply, UpperHalfPlane.σ, fixedDetToGL_det]
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    rw [if_pos hmR, abs_of_pos hmR, UpperHalfPlane.denom, fixedDetToGL_coe]
    simp only [Matrix.map_apply, h10, Int.cast_zero, Complex.ofReal_zero, zero_mul, zero_add,
      Complex.ofReal_intCast, ContinuousAlgEquiv.refl_apply, mul_assoc]
    norm_num
  rw [hform, IsZeroAtImInfty, Filter.ZeroAtFilter]
  have h0 : Tendsto (fun τ : ℍ ↦ Δ ((fixedDetToGL (ne_of_gt hm) A) • τ)) atImInfty (𝓝 0) :=
    ModularForm.discriminant_isZeroAtImInfty.comp htend
  simpa using h0.mul_const ((m : ℂ) ^ (11 : ℤ) * ((A.1 1 1 : ℂ)) ^ (-12 : ℤ))

private lemma heckeDelta_slash_SL (m : ℕ) (hm : 0 < m) (γ : SL(2, ℤ)) :
    (∑ A : FixedDetMatrices.reps (m : ℤ),
      Δ ∣[(12 : ℤ)] fixedDetToGL (Int.natCast_ne_zero.mpr hm.ne') A.1) ∣[(12 : ℤ)]
        (γ : GL (Fin 2) ℝ) =
    ∑ A : FixedDetMatrices.reps (m : ℤ),
      Δ ∣[(12 : ℤ)] fixedDetToGL (Int.natCast_ne_zero.mpr hm.ne') A.1 := by
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  rw [SlashAction.sum_slash]
  have hterm : ∀ A : FixedDetMatrices.reps (m : ℤ),
      (Δ ∣[(12 : ℤ)] fixedDetToGL (Int.natCast_ne_zero.mpr hm.ne') A.1) ∣[(12 : ℤ)]
        (γ : GL (Fin 2) ℝ) =
      Δ ∣[(12 : ℤ)] fixedDetToGL (Int.natCast_ne_zero.mpr hm.ne')
        (repsRightPerm hmZ γ A).1 := by
    intro A
    rw [← SlashAction.slash_mul, ← fixedDetToGL_mulSL]
    obtain ⟨u, hu⟩ := fixedDet_reduce_exists_SL2 (fixedDetMulSL A.1 γ)
    have hrep : (repsRightPerm hmZ γ A).1 = u • fixedDetMulSL A.1 γ := hu
    rw [hrep, fixedDetToGL_smul, SlashAction.slash_mul, delta_slash_coeGL u]
  simp_rw [hterm]
  exact Equiv.sum_comp (repsRightPerm hmZ γ) (fun A : FixedDetMatrices.reps (m : ℤ) ↦
    Δ ∣[(12 : ℤ)] fixedDetToGL (Int.natCast_ne_zero.mpr hm.ne') A.1)

private noncomputable def heckeDelta (m : ℕ) (hm : 0 < m) : CuspForm 𝒮ℒ 12 where
  toFun := ∑ A : FixedDetMatrices.reps (m : ℤ),
    Δ ∣[(12 : ℤ)] fixedDetToGL (Int.natCast_ne_zero.mpr hm.ne') A.1
  slash_action_eq' g hg := by
    rcases hg with ⟨γ, rfl⟩
    exact heckeDelta_slash_SL m hm γ
  holo' := by
    refine MDifferentiable.sum fun A _ ↦ ?_
    exact CuspForm.discriminant.holo'.slash 12 _
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [ModularForm.SL_slash, heckeDelta_slash_SL m hm γ, IsZeroAtImInfty, Filter.ZeroAtFilter]
    rw [show (0 : ℂ) = ∑ _A : FixedDetMatrices.reps (m : ℤ), (0 : ℂ) by simp]
    rw [Finset.sum_fn]
    exact tendsto_finsetSum _ fun A _ ↦
      delta_slash_upperTri_isZeroAtImInfty (Int.natCast_pos.mpr hm) A.2

private lemma geom_sum_exp_div {d : ℕ} (hd : 0 < d) (r : ℕ) :
    (∑ b ∈ Finset.range d, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (b : ℂ) / (d : ℂ))) =
      if d ∣ r then (d : ℂ) else 0 := by
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (d : ℂ))
  have hsum : (∑ b ∈ Finset.range d,
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (b : ℂ) / (d : ℂ))) =
      ∑ b ∈ Finset.range d, w ^ b := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  rw [hsum]
  by_cases hdr : d ∣ r
  · rw [if_pos hdr]
    rcases hdr with ⟨k, rfl⟩
    have hw : w = 1 := by
      dsimp only [w]
      have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      have : 2 * ↑Real.pi * Complex.I * ↑(d * k) / ↑d = ↑k * (2 * ↑Real.pi * Complex.I) := by
        push_cast; field_simp [hd0]
      rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    simp [hw]
  · rw [if_neg hdr]
    have hw_ne : w ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      have hmul : (r : ℂ) = (n : ℂ) * (d : ℂ) := by
        have h' : 2 * ↑Real.pi * Complex.I * (r : ℂ) =
            2 * ↑Real.pi * Complex.I * ((n : ℂ) * (d : ℂ)) := by
          have := congrArg (· * (d : ℂ)) hn
          rw [div_mul_cancel₀ _ hd0] at this
          linear_combination this
        exact mul_left_cancel₀ h2pi h'
      have hZ : (r : ℤ) = n * (d : ℤ) := by exact_mod_cast hmul
      have hdvd : (d : ℤ) ∣ (r : ℤ) := ⟨n, by linarith⟩
      exact hdr (Int.ofNat_dvd.mp hdvd)
    rw [geom_sum_eq hw_ne]
    have hwd : w ^ d = 1 := by
      change (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (d : ℂ))) ^ d = 1
      rw [← Complex.exp_nat_mul]
      have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      have : (d : ℂ) * (2 * ↑Real.pi * Complex.I * (r : ℂ) / (d : ℂ)) =
          (r : ℂ) * (2 * ↑Real.pi * Complex.I) := by field_simp [hd0]
      rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    simp [hwd]

private def repsEquivSigma (m : ℕ) (hm : 0 < m) :
    (FixedDetMatrices.reps (m : ℤ)) ≃
      Σ (a : {a : ℕ // a ∈ m.divisors}), Fin (m / a.1) where
  toFun A :=
    let ha00 : 0 < A.1.1 0 0 := A.2.2.1
    let ha10 : A.1.1 1 0 = 0 := A.2.1
    let ha01 : 0 ≤ A.1.1 0 1 := A.2.2.2.1
    let ha11 : |A.1.1 0 1| < |A.1.1 1 1| := A.2.2.2.2
    let hdet : A.1.1 0 0 * A.1.1 1 1 = (m : ℤ) := by
      have := A.1.2; rw [det_fin_two, ha10] at this; linarith
    let aNat : ℕ := Int.toNat (A.1.1 0 0)
    let dNat : ℕ := Int.toNat (A.1.1 1 1)
    have ha_eq : (aNat : ℤ) = A.1.1 0 0 := Int.toNat_of_nonneg ha00.le
    have hd_pos : 0 < A.1.1 1 1 := by nlinarith
    have hd_eq : (dNat : ℤ) = A.1.1 1 1 := Int.toNat_of_nonneg hd_pos.le
    have hmul : aNat * dNat = m := by
      have hZ : ((aNat * dNat : ℕ) : ℤ) = (m : ℤ) := by
        rw [Nat.cast_mul, ha_eq, hd_eq, hdet]
      exact_mod_cast hZ
    have ha_mem : aNat ∈ m.divisors := Nat.mem_divisors.mpr ⟨⟨dNat, hmul.symm⟩, hm.ne'⟩
    have hd_div : dNat = m / aNat := by
      have ha_pos : 0 < aNat := by omega
      rw [← hmul, Nat.mul_div_cancel_left dNat ha_pos]
    let bNat : ℕ := Int.toNat (A.1.1 0 1)
    have hb_lt : bNat < m / aNat := by
      rw [← hd_div]
      have : A.1.1 0 1 < A.1.1 1 1 := by
        rwa [abs_of_nonneg ha01, abs_of_pos hd_pos] at ha11
      omega
    ⟨⟨aNat, ha_mem⟩, ⟨bNat, hb_lt⟩⟩
  invFun p :=
    let a := p.1.1
    let d := m / a
    let b := p.2.1
    have had : a * d = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors p.1.2)
    have ha_pos : 0 < a := Nat.pos_of_mem_divisors p.1.2
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at had; omega
    ⟨⟨!![(a : ℤ), (b : ℤ); 0, (d : ℤ)], by
      simp only [det_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one, mul_zero, sub_zero]
      exact_mod_cast had⟩,
     ⟨by simp,
      by simp only [of_apply, cons_val', cons_val_zero]; exact Int.natCast_pos.mpr ha_pos,
      by simp only [of_apply, cons_val', cons_val_zero, cons_val_one]; exact Int.natCast_nonneg b,
      by simp only [of_apply, cons_val', cons_val_zero, cons_val_one]
         rw [abs_of_nonneg (Int.natCast_nonneg b), abs_of_pos (Int.natCast_pos.mpr hd_pos)]
         exact Int.ofNat_lt.mpr p.2.2⟩⟩
  left_inv A := by
    apply Subtype.ext
    apply FixedDetMatrices.ext
    intro i j
    have ha10 : A.1.1 1 0 = 0 := A.2.1
    have ha00 : 0 < A.1.1 0 0 := A.2.2.1
    have ha01 : 0 ≤ A.1.1 0 1 := A.2.2.2.1
    have hdet : A.1.1 0 0 * A.1.1 1 1 = (m : ℤ) := by
      have := A.1.2; rw [det_fin_two, ha10] at this; linarith
    have hd_pos : 0 < A.1.1 1 1 := by nlinarith
    fin_cases i <;> fin_cases j
    · simp [Int.toNat_of_nonneg ha00.le]
    · simp [Int.toNat_of_nonneg ha01]
    · simp [ha10]
    · dsimp only
      have ha_eq : ((Int.toNat (A.1.1 0 0) : ℕ) : ℤ) = A.1.1 0 0 := Int.toNat_of_nonneg ha00.le
      have hd_eq : ((Int.toNat (A.1.1 1 1) : ℕ) : ℤ) = A.1.1 1 1 := Int.toNat_of_nonneg hd_pos.le
      have hmul : Int.toNat (A.1.1 0 0) * Int.toNat (A.1.1 1 1) = m := by
        have : ((Int.toNat (A.1.1 0 0) * Int.toNat (A.1.1 1 1) : ℕ) : ℤ) = (m : ℤ) := by
          rw [Nat.cast_mul, ha_eq, hd_eq, hdet]
        exact_mod_cast this
      have ha_pos : 0 < Int.toNat (A.1.1 0 0) := by omega
      have hdiv : m / Int.toNat (A.1.1 0 0) = Int.toNat (A.1.1 1 1) := by
        calc m / Int.toNat (A.1.1 0 0)
            = (Int.toNat (A.1.1 0 0) * Int.toNat (A.1.1 1 1)) / Int.toNat (A.1.1 0 0) := by
              rw [hmul]
          _ = Int.toNat (A.1.1 1 1) := Nat.mul_div_cancel_left _ ha_pos
      simp [hdiv, hd_eq]
  right_inv p := by
    rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    apply Sigma.ext
    · apply Subtype.ext; simp
    · have hfin : ∀ {n₁ n₂ : ℕ} (_ : n₁ = n₂) (x : Fin n₁) (y : Fin n₂), x.1 = y.1 → HEq x y := by
        rintro n _ rfl x y h; exact heq_of_eq (Fin.ext h)
      exact hfin (by simp) _ _ (by simp)

private noncomputable def affineUHP (a b d : ℕ) (ha : 0 < a) (hd : 0 < d) (τ : ℍ) : ℍ :=
  ⟨((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (d : ℂ), by
    have him : (((a : ℂ) * (τ : ℂ) + (b : ℂ)) / (d : ℂ)).im = (a : ℝ) * τ.im / (d : ℝ) := by
      have hdR : (d : ℂ) = ((d : ℝ) : ℂ) := by norm_cast
      rw [hdR, Complex.div_ofReal_im]
      simp [mul_im]
    rw [him]
    positivity⟩

private lemma heckeDelta_qExpansion_coeff (m : ℕ) (hm : 0 < m) (n : ℕ) :
    (qExpansion 1 (heckeDelta m hm : ℍ → ℂ)).coeff n =
      ∑ a ∈ (Nat.gcd m n).divisors,
        (a : ℂ) ^ 11 * (qExpansion 1 Δ).coeff (m * n / a ^ 2) := by
  have hd_pos_of_mem : ∀ {a : ℕ}, a ∈ m.divisors → 0 < m / a := fun {a} ha ↦ by
    have had := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
    exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at had; omega
  have hsum : ∀ τ : ℍ,
      HasSum (fun k : ℕ ↦
        (∑ a ∈ (Nat.gcd m k).divisors,
          (a : ℂ) ^ 11 * (qExpansion 1 Δ).coeff (m * k / a ^ 2)) • 𝕢 1 τ ^ k)
        (heckeDelta m hm τ) := by
    intro τ
    have hrewrite : (heckeDelta m hm : ℍ → ℂ) τ =
        ∑ a ∈ m.divisors.attach,
          ∑ b ∈ Finset.range (m / a.1),
            (m : ℂ) ^ (11 : ℤ) * ((m / a.1 : ℕ) : ℂ) ^ (-12 : ℤ) *
              Δ (affineUHP a.1 b (m / a.1) (Nat.pos_of_mem_divisors a.2)
                (hd_pos_of_mem a.2) τ) := by
      have heval : (heckeDelta m hm : ℍ → ℂ) τ =
          ∑ A : FixedDetMatrices.reps (m : ℤ),
            (Δ ∣[(12 : ℤ)] fixedDetToGL (Int.natCast_ne_zero.mpr hm.ne') A.1) τ := by
        change (∑ A : FixedDetMatrices.reps (m : ℤ),
          Δ ∣[(12 : ℤ)] fixedDetToGL (Int.natCast_ne_zero.mpr hm.ne') A.1) τ = _
        exact Finset.sum_apply τ _ _
      rw [heval, ← Equiv.sum_comp (repsEquivSigma m hm).symm, Fintype.sum_sigma,
        Finset.sum_coe_sort_eq_attach]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hsub : ∀ y : Fin (m / a.1),
          (Δ ∣[(12 : ℤ)] fixedDetToGL (Int.natCast_ne_zero.mpr hm.ne')
            ((repsEquivSigma m hm).symm ⟨a, y⟩).1) τ =
          (m : ℂ) ^ (11 : ℤ) * ((m / a.1 : ℕ) : ℂ) ^ (-12 : ℤ) *
            Δ (affineUHP a.1 y.1 (m / a.1) (Nat.pos_of_mem_divisors a.2)
              (hd_pos_of_mem a.2) τ) := by
        intro y
        have hsmul : ((fixedDetToGL (Int.natCast_ne_zero.mpr hm.ne')
            ((repsEquivSigma m hm).symm ⟨a, y⟩).1 • τ : ℍ) : ℂ) =
            ((a.1 : ℂ) * (τ : ℂ) + (y.1 : ℂ)) / ((m / a.1 : ℕ) : ℂ) := by
          rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [fixedDetToGL_det]; exact_mod_cast hm),
            UpperHalfPlane.num, UpperHalfPlane.denom, fixedDetToGL_coe]
          simp only [repsEquivSigma, Equiv.coe_fn_symm_mk, Matrix.map_apply, of_apply,
            cons_val', cons_val_zero, cons_val_one, Int.cast_zero, Complex.ofReal_zero, zero_mul,
            zero_add, Int.cast_natCast, Complex.ofReal_natCast]
        have hτeq : (fixedDetToGL (Int.natCast_ne_zero.mpr hm.ne')
            ((repsEquivSigma m hm).symm ⟨a, y⟩).1 • τ) =
            affineUHP a.1 y.1 (m / a.1) (Nat.pos_of_mem_divisors a.2) (hd_pos_of_mem a.2) τ :=
          UpperHalfPlane.ext hsmul
        rw [ModularForm.slash_apply, UpperHalfPlane.σ, fixedDetToGL_det]
        have hmZ : ((m : ℤ) : ℝ) = (m : ℝ) := Int.cast_natCast m
        have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        rw [hmZ, if_pos hmR, abs_of_pos hmR, hτeq, UpperHalfPlane.denom, fixedDetToGL_coe]
        simp only [repsEquivSigma, Equiv.coe_fn_symm_mk, Matrix.map_apply, of_apply,
          cons_val', cons_val_zero, cons_val_one, Int.cast_zero, Complex.ofReal_zero, zero_mul,
          zero_add, Int.cast_natCast, Complex.ofReal_natCast, ContinuousAlgEquiv.refl_apply]
        norm_num
        ring
      simp_rw [hsub]
      exact Fin.sum_univ_eq_sum_range (fun b ↦ (m : ℂ) ^ (11 : ℤ) *
        ((m / a.1 : ℕ) : ℂ) ^ (-12 : ℤ) *
        Δ (affineUHP a.1 b (m / a.1) (Nat.pos_of_mem_divisors a.2)
          (hd_pos_of_mem a.2) τ)) (m / a.1)
    have hinner : ∀ a ∈ m.divisors.attach,
        HasSum (fun k : ℕ ↦
          (if a.1 ∣ k then (a.1 : ℂ) ^ 11 * (qExpansion 1 Δ).coeff (m * k / a.1 ^ 2) else 0) •
            𝕢 1 τ ^ k)
          (∑ b ∈ Finset.range (m / a.1),
            (m : ℂ) ^ (11 : ℤ) * ((m / a.1 : ℕ) : ℂ) ^ (-12 : ℤ) *
              Δ (affineUHP a.1 b (m / a.1) (Nat.pos_of_mem_divisors a.2)
                (hd_pos_of_mem a.2) τ)) := by
      intro a _
      set d := m / a.1
      have had : a.1 * d = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors a.2)
      have ha_pos : 0 < a.1 := Nat.pos_of_mem_divisors a.2
      have hd_pos : 0 < d := hd_pos_of_mem a.2
      have hb_sum : ∀ b ∈ Finset.range d,
          HasSum (fun r : ℕ ↦
            (m : ℂ) ^ (11 : ℤ) * (d : ℂ) ^ (-12 : ℤ) * (qExpansion 1 Δ).coeff r *
              Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (b : ℂ) / (d : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (a.1 : ℂ) * (τ : ℂ) / (d : ℂ)))
            ((m : ℂ) ^ (11 : ℤ) * (d : ℂ) ^ (-12 : ℤ) *
              Δ (affineUHP a.1 b d ha_pos hd_pos τ)) := by
        intro b _
        let τb : ℍ := affineUHP a.1 b d ha_pos hd_pos τ
        have hq := (ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos
          one_mem_strictPeriods_SL τb).mul_left ((m : ℂ) ^ (11 : ℤ) * (d : ℂ) ^ (-12 : ℤ))
        rw [CuspForm.coe_discriminant] at hq
        refine hq.congr_fun fun r ↦ ?_
        have hexp : 𝕢 1 τb ^ r =
            Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (b : ℂ) / (d : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (a.1 : ℂ) * (τ : ℂ) / (d : ℂ)) := by
          dsimp only [𝕢]
          rw [← Complex.exp_add, Periodic.qParam, ← Complex.exp_nat_mul]
          congr 1
          change (r : ℂ) * (2 * ↑Real.pi * Complex.I *
            (((a.1 : ℂ) * (τ : ℂ) + (b : ℂ)) / (d : ℂ)) / (1 : ℝ)) = _
          simp only [Complex.ofReal_one, div_one]
          ring
        rw [hexp]; ring
      have htot := hasSum_sum hb_sum
      have htot' : HasSum (fun r : ℕ ↦
          if d ∣ r then
            (a.1 : ℂ) ^ 11 * (qExpansion 1 Δ).coeff r * 𝕢 1 τ ^ (a.1 * (r / d))
          else 0)
          (∑ b ∈ Finset.range d,
            (m : ℂ) ^ (11 : ℤ) * (d : ℂ) ^ (-12 : ℤ) *
              Δ (affineUHP a.1 b d ha_pos hd_pos τ)) := by
        refine htot.congr_fun fun r ↦ ?_
        have hfact : (∑ b ∈ Finset.range d,
            (m : ℂ) ^ (11 : ℤ) * (d : ℂ) ^ (-12 : ℤ) * (qExpansion 1 Δ).coeff r *
              Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (b : ℂ) / (d : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (a.1 : ℂ) * (τ : ℂ) / (d : ℂ))) =
            (m : ℂ) ^ (11 : ℤ) * (d : ℂ) ^ (-12 : ℤ) * (qExpansion 1 Δ).coeff r *
              Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (a.1 : ℂ) * (τ : ℂ) / (d : ℂ)) *
              (∑ b ∈ Finset.range d,
                Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (b : ℂ) / (d : ℂ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hfact, geom_sum_exp_div hd_pos r]
        split_ifs with hdr
        · rcases hdr with ⟨j, rfl⟩
          have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
          have hpow : (m : ℂ) ^ (11 : ℤ) * (d : ℂ) ^ (-12 : ℤ) * (d : ℂ) = (a.1 : ℂ) ^ 11 := by
            have hm_eq : (m : ℂ) = (a.1 : ℂ) * (d : ℂ) := by exact_mod_cast had.symm
            rw [hm_eq, _root_.zpow_neg, show (11 : ℤ) = ((11 : ℕ) : ℤ) from rfl,
              show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast]
            field_simp [hd0]
          have hqpow : Complex.exp (2 * Real.pi * Complex.I * ((d * j : ℕ) : ℂ) *
              (a.1 : ℂ) * (τ : ℂ) / (d : ℂ)) = 𝕢 1 τ ^ (a.1 * (d * j / d)) := by
            dsimp only [𝕢]
            rw [Nat.mul_div_cancel_left j hd_pos, Periodic.qParam, ← Complex.exp_nat_mul]
            congr 1
            simp only [Complex.ofReal_one, div_one, Nat.cast_mul]
            field_simp [hd0]
          rw [hqpow, ← hpow]
          ring
        · simp
      have hreind1 : HasSum (fun j : ℕ ↦
          (a.1 : ℂ) ^ 11 * (qExpansion 1 Δ).coeff (d * j) * 𝕢 1 τ ^ (a.1 * j))
          (∑ b ∈ Finset.range d,
            (m : ℂ) ^ (11 : ℤ) * (d : ℂ) ^ (-12 : ℤ) *
              Δ (affineUHP a.1 b d ha_pos hd_pos τ)) := by
        have hinj : Function.Injective (fun j : ℕ ↦ d * j) := mul_right_injective₀ hd_pos.ne'
        have hcomp := (hinj.hasSum_iff (f := fun r : ℕ ↦
          if d ∣ r then (a.1 : ℂ) ^ 11 * (qExpansion 1 Δ).coeff r * 𝕢 1 τ ^ (a.1 * (r / d)) else 0)
          (fun r hr ↦ by
            have hnd : ¬ d ∣ r := by rintro ⟨j, rfl⟩; exact hr ⟨j, rfl⟩
            simp [hnd])).mpr htot'
        refine hcomp.congr_fun fun j ↦ ?_
        simp [Nat.mul_div_cancel_left j hd_pos]
      have hinj2 : Function.Injective (fun j : ℕ ↦ a.1 * j) := mul_right_injective₀ ha_pos.ne'
      rw [← hinj2.hasSum_iff]
      · refine hreind1.congr_fun fun j ↦ ?_
        have hdiv : m * (a.1 * j) / a.1 ^ 2 = d * j := by
          calc m * (a.1 * j) / a.1 ^ 2
              = (a.1 * d) * (a.1 * j) / a.1 ^ 2 := by rw [had]
            _ = (a.1 ^ 2 * (d * j)) / a.1 ^ 2 := by ring_nf
            _ = d * j := Nat.mul_div_cancel_left _ (by positivity)
        simp [smul_eq_mul, hdiv]
      · intro k hk
        have hndvd : ¬ a.1 ∣ k := by rintro ⟨j, rfl⟩; exact hk ⟨j, rfl⟩
        simp [hndvd]
    rw [hrewrite]
    refine (hasSum_sum hinner).congr_fun fun k ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [Finset.sum_attach (s := m.divisors) (f := fun a ↦
      if a ∣ k then (a : ℂ) ^ 11 * (qExpansion 1 Δ).coeff (m * k / a ^ 2) else 0)]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext a
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨ham, hak⟩, _⟩
      exact ⟨⟨ham, hm.ne'⟩, hak⟩
    · rintro ⟨⟨ham, _⟩, hak⟩
      refine ⟨⟨ham, hak⟩, ?_⟩
      intro hg; have := (Nat.gcd_eq_zero_iff.mp hg).1; omega
  have huniq := ModularFormClass.qExpansion_coeff_unique (f := heckeDelta m hm)
    one_pos one_mem_strictPeriods_SL hsum n
  exact huniq.symm

private lemma delta_hecke_mult (m n : ℕ) (hm : 0 < m) (_hn : 0 < n) :
    (qExpansion 1 Δ).coeff m * (qExpansion 1 Δ).coeff n =
      ∑ d ∈ (Nat.gcd m n).divisors,
        (d : ℂ) ^ 11 * (qExpansion 1 Δ).coeff (m * n / d ^ 2) := by
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve (heckeDelta m hm)
  have hcoeff : ∀ k : ℕ, (qExpansion 1 (heckeDelta m hm : ℍ → ℂ)).coeff k =
      c * (qExpansion 1 Δ).coeff k := by
    intro k
    have h1 : (heckeDelta m hm : ℍ → ℂ) = c • (CuspForm.discriminant : ℍ → ℂ) := by
      rw [← hc]; rfl
    rw [h1, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c CuspForm.discriminant]
    simp [smul_eq_mul]
  have hc_eq : c = (qExpansion 1 Δ).coeff m := by
    have h1 := hcoeff 1
    rw [ModularForm.discriminant_qExpansion_coeff_one, mul_one,
      heckeDelta_qExpansion_coeff m hm 1] at h1
    simp [Nat.gcd_one_right, mul_one] at h1
    exact h1.symm
  have hn_eq := hcoeff n
  rw [hc_eq, heckeDelta_qExpansion_coeff m hm n] at hn_eq
  exact hn_eq.symm

/-! ### Section 3: Primitive 7th root of unity, Legendre symbol `χ₇`, and Gauss sum `G₇` -/

private noncomputable def ζ₇ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)

private lemma ζ₇_pow_seven : ζ₇ ^ 7 = 1 := by
  dsimp only [ζ₇]
  rw [← Complex.exp_nat_mul]
  have : ((7 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 7) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

private lemma ζ₇_ne_one : ζ₇ ≠ 1 := by
  intro h
  rw [ζ₇, Complex.exp_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have : (1 : ℂ) / 7 = (k : ℂ) := by
    apply mul_left_cancel₀ h2pi
    linear_combination hk
  have hZ : (1 : ℤ) = 7 * k := by
    have : (1 : ℂ) = 7 * (k : ℂ) := by linear_combination 7 * this
    exact_mod_cast this
  omega

private lemma ζ₇_sum_zero :
    1 + ζ₇ + ζ₇ ^ 2 + ζ₇ ^ 3 + ζ₇ ^ 4 + ζ₇ ^ 5 + ζ₇ ^ 6 = 0 := by
  have h : (1 + ζ₇ + ζ₇ ^ 2 + ζ₇ ^ 3 + ζ₇ ^ 4 + ζ₇ ^ 5 + ζ₇ ^ 6) * (ζ₇ - 1) = 0 := by
    have h7 := ζ₇_pow_seven
    linear_combination h7
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ζ₇_ne_one)

private lemma ζ₇_isPrimitiveRoot : IsPrimitiveRoot ζ₇ 7 := by
  refine IsPrimitiveRoot.mk_of_lt ζ₇ (by norm_num : (0 : ℕ) < 7) ζ₇_pow_seven ?_
  intro l hl0 hl7 hl1
  rw [ζ₇, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hl1
  rcases hl1 with ⟨n, hn⟩
  have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : (l : ℂ) = 7 * (n : ℂ) := by
    apply mul_left_cancel₀ h2pi
    have h7 := congrArg (· * 7) hn
    linear_combination h7
  have hZ : (l : ℤ) = 7 * n := by exact_mod_cast hmul
  omega

private def chi7Int (n : ℤ) : ℤ :=
  match n % 7 with
  | 1 => 1
  | 2 => 1
  | 4 => 1
  | 3 => -1
  | 5 => -1
  | 6 => -1
  | _ => 0

private def chi7 (n : ℤ) : ℂ := (chi7Int n : ℂ)

private lemma chi7Int_emod (n : ℤ) : chi7Int (n % 7) = chi7Int n := by
  simp [chi7Int]

private lemma chi7Int_mul_aux (x y : ℤ)
    (hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6)
    (hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6) :
    chi7Int (x * y % 7) = chi7Int x * chi7Int y := by
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma chi7Int_mul (a b : ℤ) : chi7Int (a * b) = chi7Int a * chi7Int b := by
  rw [← chi7Int_emod (a * b), Int.mul_emod, ← chi7Int_emod a, ← chi7Int_emod b]
  have ha0 : 0 ≤ a % 7 := Int.emod_nonneg a (by norm_num)
  have ha7 : a % 7 < 7 := Int.emod_lt_of_pos a (by norm_num)
  have hb0 : 0 ≤ b % 7 := Int.emod_nonneg b (by norm_num)
  have hb7 : b % 7 < 7 := Int.emod_lt_of_pos b (by norm_num)
  exact chi7Int_mul_aux (a % 7) (b % 7) (by omega) (by omega)

private lemma chi7_mul (a b : ℤ) : chi7 (a * b) = chi7 a * chi7 b := by
  simp only [chi7, chi7Int_mul, Int.cast_mul]

private lemma chi7_emod (n : ℤ) : chi7 (n % 7) = chi7 n := by
  simp only [chi7, chi7Int_emod]

private lemma chi7_sq_aux (x : ℤ)
    (hx : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6) :
    chi7 x * chi7 x = 1 := by
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [chi7, chi7Int]

private lemma chi7_sq_of_not_dvd {a : ℤ} (ha : ¬ (7 : ℤ) ∣ a) : chi7 a * chi7 a = 1 := by
  rw [← chi7_emod a]
  have h0 : 0 ≤ a % 7 := Int.emod_nonneg a (by norm_num)
  have h7 : a % 7 < 7 := Int.emod_lt_of_pos a (by norm_num)
  have hne : a % 7 ≠ 0 := by intro h; exact ha (Int.dvd_of_emod_eq_zero h)
  exact chi7_sq_aux (a % 7) (by omega)

private lemma chi7_eq_zero_of_dvd {a : ℤ} (ha : (7 : ℤ) ∣ a) : chi7 a = 0 := by
  rw [← chi7_emod a, Int.emod_eq_zero_of_dvd ha]; simp [chi7, chi7Int]

private noncomputable def G7 : ℂ :=
  ∑ b ∈ Finset.Ico (1 : ℕ) 7, chi7 (b : ℤ) * ζ₇ ^ b

private lemma sum_Ico_1_7 {α : Type*} [AddCommMonoid α] (F : ℕ → α) :
    (∑ b ∈ Finset.Ico (1 : ℕ) 7, F b) = F 1 + F 2 + F 3 + F 4 + F 5 + F 6 := by
  rw [show Finset.Ico (1 : ℕ) 7 = {1, 2, 3, 4, 5, 6} by decide]
  simp [add_assoc]

private lemma G7_eq_expanded :
    G7 = ζ₇ + ζ₇ ^ 2 - ζ₇ ^ 3 + ζ₇ ^ 4 - ζ₇ ^ 5 - ζ₇ ^ 6 := by
  dsimp only [G7]
  rw [sum_Ico_1_7]
  simp only [chi7, chi7Int]
  norm_num; ring

private lemma G7_sq : G7 ^ 2 = -7 := by
  rw [G7_eq_expanded]
  have hs := ζ₇_sum_zero
  linear_combination (ζ₇ ^ 6 + ζ₇ ^ 5 - 3 * ζ₇ ^ 4 + ζ₇ ^ 3 + ζ₇ ^ 2 - 7 * ζ₇ + 7) * hs

private lemma G7_ne_zero : G7 ≠ 0 := by
  intro h; have := G7_sq; rw [h] at this; norm_num at this

private lemma ζ₇_pow_mod (k : ℕ) : ζ₇ ^ k = ζ₇ ^ (k % 7) := by
  conv_lhs => rw [← Nat.div_add_mod k 7, pow_add, pow_mul, ζ₇_pow_seven, one_pow, one_mul]

private lemma gauss_sum_eval (n : ℕ) :
    (∑ b ∈ Finset.Ico (1 : ℕ) 7, chi7 (b : ℤ) * ζ₇ ^ (n * b)) = chi7 (n : ℤ) * G7 := by
  rw [sum_Ico_1_7, G7_eq_expanded]
  rw [← chi7_emod (n : ℤ), show (n : ℤ) % 7 = ((n % 7 : ℕ) : ℤ) by omega]
  have hmod : ∀ b : ℕ, ζ₇ ^ (n * b) = ζ₇ ^ ((n % 7) * b % 7) := fun b ↦ by
    have h1 : n * b % 7 = (n % 7) * b % 7 := by
      change n * b ≡ (n % 7) * b [MOD 7]
      exact (Nat.mod_modEq n 7).symm.mul_right b
    rw [ζ₇_pow_mod, h1]
  simp_rw [hmod]
  have hn : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨
      n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
  rcases hn with h | h | h | h | h | h | h <;>
    simp only [h, chi7, chi7Int] <;> norm_num <;> ring

/-! ### Section 4: The twisted cusp form `f₇ = Δ ⊗ χ₇ ∈ S₁₂(Γ₀(49))` -/

private noncomputable def shiftGL (x : ℝ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, x; 0, 1] (by simp [det_fin_two])

private lemma shiftGL_coe (x : ℝ) :
    ((shiftGL x : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, x; 0, 1] := rfl

private lemma shiftGL_det (x : ℝ) : (shiftGL x).det.val = 1 := by
  change (!![(1 : ℝ), x; 0, 1]).det = 1; simp [det_fin_two]

private lemma shiftGL_slash_apply (f : ℍ → ℂ) (k : ℤ) (x : ℝ) (τ : ℍ) :
    (f ∣[k] shiftGL x) τ = f ⟨(τ : ℂ) + (x : ℂ), by simp [τ.im_pos]⟩ := by
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, shiftGL_det, if_pos one_pos, abs_one,
    UpperHalfPlane.denom, shiftGL_coe]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, Complex.ofReal_zero, zero_mul,
    Complex.ofReal_one, zero_add, _root_.one_zpow, mul_one, ContinuousAlgEquiv.refl_apply]
  congr 1
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [shiftGL_det]; exact one_pos),
    UpperHalfPlane.num, UpperHalfPlane.denom, shiftGL_coe]
  simp

private noncomputable def twistFn : ℍ → ℂ :=
  G7⁻¹ • ∑ b ∈ Finset.Ico (1 : ℕ) 7, chi7 (b : ℤ) • (Δ ∣[(12 : ℤ)] shiftGL ((b : ℝ) / 7))

private lemma twistFn_apply (τ : ℍ) :
    twistFn τ = G7⁻¹ * ∑ b ∈ Finset.Ico (1 : ℕ) 7,
      chi7 (b : ℤ) * (Δ ∣[(12 : ℤ)] shiftGL ((b : ℝ) / 7)) τ := by
  simp [twistFn, Finset.sum_apply, smul_eq_mul]

private lemma twistFn_slash_gamma0 (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 49) :
    twistFn ∣[(12 : ℤ)] γ = twistFn := by
  have hc49 : (49 : ℤ) ∣ γ 1 0 := by
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ
    exact hγ
  rcases hc49 with ⟨c, hc⟩
  set a := γ 0 0
  set b' := γ 0 1
  set d := γ 1 1
  have hdet : a * d - 49 * c * b' = 1 := by
    have := γ.2; rw [det_fin_two, hc] at this; linarith
  have hd_ndvd : ¬ (7 : ℤ) ∣ d := by
    rintro ⟨k, hk⟩
    have h1 : 7 * (a * k - 7 * c * b') = 1 := by rw [hk] at hdet; linarith
    omega
  have ha_ndvd : ¬ (7 : ℤ) ∣ a := by
    rintro ⟨k, hk⟩
    have h1 : 7 * (k * d - 7 * c * b') = 1 := by rw [hk] at hdet; linarith
    omega
  let φ : ℕ → ℕ := fun r ↦ Int.toNat (((r : ℤ) * d * d) % 7)
  let ψ : ℕ → ℕ := fun r ↦ Int.toNat (((r : ℤ) * a * a) % 7)
  have h7p : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hφ_mem : ∀ r ∈ Finset.Ico (1 : ℕ) 7, φ r ∈ Finset.Ico (1 : ℕ) 7 := by
    intro r hr
    rw [Finset.mem_Ico] at hr ⊢
    have h0 : 0 ≤ ((r : ℤ) * d * d) % 7 := Int.emod_nonneg _ (by norm_num)
    have h7 : ((r : ℤ) * d * d) % 7 < 7 := Int.emod_lt_of_pos _ (by norm_num)
    have hne : ((r : ℤ) * d * d) % 7 ≠ 0 := by
      intro hz
      have hdvd : (7 : ℤ) ∣ (r : ℤ) * d * d := Int.dvd_of_emod_eq_zero hz
      rcases h7p.dvd_or_dvd hdvd with h1 | h2
      · rcases h7p.dvd_or_dvd h1 with hr7 | hd7
        · rcases hr7 with ⟨k, hk⟩; omega
        · exact hd_ndvd hd7
      · exact hd_ndvd h2
    dsimp only [φ]; omega
  have hψ_mem : ∀ r ∈ Finset.Ico (1 : ℕ) 7, ψ r ∈ Finset.Ico (1 : ℕ) 7 := by
    intro r hr
    rw [Finset.mem_Ico] at hr ⊢
    have h0 : 0 ≤ ((r : ℤ) * a * a) % 7 := Int.emod_nonneg _ (by norm_num)
    have h7 : ((r : ℤ) * a * a) % 7 < 7 := Int.emod_lt_of_pos _ (by norm_num)
    have hne : ((r : ℤ) * a * a) % 7 ≠ 0 := by
      intro hz
      have hdvd : (7 : ℤ) ∣ (r : ℤ) * a * a := Int.dvd_of_emod_eq_zero hz
      rcases h7p.dvd_or_dvd hdvd with h1 | h2
      · rcases h7p.dvd_or_dvd h1 with hr7 | ha7
        · rcases hr7 with ⟨k, hk⟩; omega
        · exact ha_ndvd ha7
      · exact ha_ndvd h2
    dsimp only [ψ]; omega
  have had_mod : a * d ≡ 1 [ZMOD 7] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-7 * c * b', by linarith⟩
  have hψφ : ∀ r ∈ Finset.Ico (1 : ℕ) 7, ψ (φ r) = r := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have h0 : 0 ≤ ((r : ℤ) * d * d) % 7 := Int.emod_nonneg _ (by norm_num)
    dsimp only [ψ, φ]
    rw [Int.toNat_of_nonneg h0]
    have hcong : (((r : ℤ) * d * d) % 7 * a * a) % 7 = (r : ℤ) % 7 := by
      change (((r : ℤ) * d * d) % 7 * a * a) ≡ (r : ℤ) [ZMOD 7]
      calc (((r : ℤ) * d * d) % 7 * a * a)
          ≡ ((r : ℤ) * d * d) * a * a [ZMOD 7] :=
            ((Int.mod_modEq _ 7).mul_right a).mul_right a
        _ = (r : ℤ) * (a * d) * (a * d) := by ring
        _ ≡ (r : ℤ) * 1 * 1 [ZMOD 7] := ((had_mod.mul_left _).mul had_mod)
        _ = (r : ℤ) := by ring
    rw [hcong, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  have hφψ : ∀ r ∈ Finset.Ico (1 : ℕ) 7, φ (ψ r) = r := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have h0 : 0 ≤ ((r : ℤ) * a * a) % 7 := Int.emod_nonneg _ (by norm_num)
    dsimp only [ψ, φ]
    rw [Int.toNat_of_nonneg h0]
    have hcong : (((r : ℤ) * a * a) % 7 * d * d) % 7 = (r : ℤ) % 7 := by
      change (((r : ℤ) * a * a) % 7 * d * d) ≡ (r : ℤ) [ZMOD 7]
      calc (((r : ℤ) * a * a) % 7 * d * d)
          ≡ ((r : ℤ) * a * a) * d * d [ZMOD 7] :=
            ((Int.mod_modEq _ 7).mul_right d).mul_right d
        _ = (r : ℤ) * (a * d) * (a * d) := by ring
        _ ≡ (r : ℤ) * 1 * 1 [ZMOD 7] := ((had_mod.mul_left _).mul had_mod)
        _ = (r : ℤ) := by ring
    rw [hcong, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  have hterm : ∀ r ∈ Finset.Ico (1 : ℕ) 7,
      chi7 (r : ℤ) • ((Δ ∣[(12 : ℤ)] shiftGL ((r : ℝ) / 7)) ∣[(12 : ℤ)] γ) =
      chi7 ((φ r : ℕ) : ℤ) • (Δ ∣[(12 : ℤ)] shiftGL ((φ r : ℝ) / 7)) := by
    intro r _
    have h0 : 0 ≤ ((r : ℤ) * d * d) % 7 := Int.emod_nonneg _ (by norm_num)
    have hφ_eq : ((φ r : ℕ) : ℤ) = ((r : ℤ) * d * d) % 7 := Int.toNat_of_nonneg h0
    have hchi : chi7 ((φ r : ℕ) : ℤ) = chi7 (r : ℤ) := by
      rw [hφ_eq, chi7_emod, chi7_mul, chi7_mul, mul_assoc, chi7_sq_of_not_dvd hd_ndvd, mul_one]
    rw [hchi]
    congr 1
    have hdiv7 : (7 : ℤ) ∣ (r : ℤ) * d - a * ((φ r : ℕ) : ℤ) := by
      rw [hφ_eq]
      have hmod : a * (((r : ℤ) * d * d) % 7) ≡ (r : ℤ) * d [ZMOD 7] :=
        calc a * (((r : ℤ) * d * d) % 7)
            ≡ a * ((r : ℤ) * d * d) [ZMOD 7] := (Int.mod_modEq _ 7).mul_left a
          _ = (r : ℤ) * d * (a * d) := by ring
          _ ≡ (r : ℤ) * d * 1 [ZMOD 7] := had_mod.mul_left _
          _ = (r : ℤ) * d := by ring
      exact Int.modEq_iff_dvd.mp hmod
    rcases hdiv7 with ⟨q, hq⟩
    let u : SL(2, ℤ) := ⟨!![a + 7 * (r : ℤ) * c, b' + q - (r : ℤ) * ((φ r : ℕ) : ℤ) * c;
      49 * c, d - 7 * ((φ r : ℕ) : ℤ) * c], by
      simp only [det_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one]
      have hq7 : (r : ℤ) * d - a * ((φ r : ℕ) : ℤ) - 7 * q = 0 := by linarith
      linear_combination hdet + 7 * c * hq7⟩
    have hmat : shiftGL ((r : ℝ) / 7) * (γ : GL (Fin 2) ℝ) =
        (u : GL (Fin 2) ℝ) * shiftGL ((φ r : ℝ) / 7) := by
      have hqR : (q : ℝ) = ((r : ℝ) * (d : ℝ) - (a : ℝ) * (φ r : ℝ)) / 7 := by
        have : (7 : ℝ) * (q : ℝ) = (r : ℝ) * (d : ℝ) - (a : ℝ) * (φ r : ℝ) := by
          have hq' : (7 : ℤ) * q = (r : ℤ) * d - a * ((φ r : ℕ) : ℤ) := by linarith
          exact_mod_cast hq'
        linarith
      apply Units.ext
      apply mat2_ext <;>
        simp only [Units.val_mul, mul_apply, Fin.sum_univ_two, shiftGL_coe, coe_SL_apply] <;>
        simp only [u, of_apply, cons_val_zero, cons_val_one]
      · dsimp only [a]; rw [hc]; push_cast; ring
      · dsimp only [a, b', d]; push_cast; rw [hqR]; ring
      · rw [hc]; push_cast; ring
      · dsimp only [d]; push_cast; ring
    rw [ModularForm.SL_slash, ← SlashAction.slash_mul, hmat, SlashAction.slash_mul,
      delta_slash_coeGL u]
  dsimp only [twistFn]
  rw [ModularForm.SL_smul_slash, SlashAction.sum_slash]
  congr 1
  have hstep : (∑ b ∈ Finset.Ico (1 : ℕ) 7,
      (chi7 (b : ℤ) • (Δ ∣[(12 : ℤ)] shiftGL ((b : ℝ) / 7))) ∣[(12 : ℤ)] γ) =
      ∑ b ∈ Finset.Ico (1 : ℕ) 7,
        chi7 ((φ b : ℕ) : ℤ) • (Δ ∣[(12 : ℤ)] shiftGL ((φ b : ℝ) / 7)) := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [ModularForm.SL_smul_slash]
    exact hterm b hb
  rw [hstep]
  exact Finset.sum_nbij φ hφ_mem (fun x hx y hy hxy ↦ by
    have := congrArg ψ hxy; rwa [hψφ x hx, hψφ y hy] at this)
    (fun y hy ↦ ⟨ψ y, hψ_mem y hy, hφψ y hy⟩) (fun _ _ ↦ rfl)

private lemma twistFn_term_isZeroAtImInfty (b : ℕ) (γ : SL(2, ℤ)) :
    IsZeroAtImInfty ((Δ ∣[(12 : ℤ)] shiftGL ((b : ℝ) / 7)) ∣[(12 : ℤ)] γ) := by
  let M : FixedDetMatrix (Fin 2) ℤ 49 :=
    ⟨!![7 * γ 0 0 + (b : ℤ) * γ 1 0, 7 * γ 0 1 + (b : ℤ) * γ 1 1;
       7 * γ 1 0, 7 * γ 1 1], by
      simp only [det_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one]
      have hd := γ.2; rw [det_fin_two] at hd; linear_combination 49 * hd⟩
  obtain ⟨u, hu⟩ := fixedDet_reduce_exists_SL2 M
  set R := FixedDetMatrices.reduce M
  have hR : R ∈ FixedDetMatrices.reps 49 := FixedDetMatrices.reduce_mem_reps (by norm_num) M
  have hscale : ∀ τ : ℍ,
      ((Δ ∣[(12 : ℤ)] shiftGL ((b : ℝ) / 7)) ∣[(12 : ℤ)] γ) τ =
        ((7 : ℂ) ^ (10 : ℤ))⁻¹ *
          ((Δ ∣[(12 : ℤ)] fixedDetToGL (by norm_num : (49 : ℤ) ≠ 0) R) τ) := by
    intro τ
    have hRu : Δ ∣[(12 : ℤ)] fixedDetToGL (by norm_num : (49 : ℤ) ≠ 0) R =
        Δ ∣[(12 : ℤ)] fixedDetToGL (by norm_num : (49 : ℤ) ≠ 0) M := by
      have : fixedDetToGL (by norm_num : (49 : ℤ) ≠ 0) R =
          (u : GL (Fin 2) ℝ) * fixedDetToGL (by norm_num : (49 : ℤ) ≠ 0) M := by
        rw [← fixedDetToGL_smul]; congr 1
      rw [this, SlashAction.slash_mul, delta_slash_coeGL u]
    rw [hRu, ModularForm.SL_slash, ← SlashAction.slash_mul]
    set g : GL (Fin 2) ℝ := shiftGL ((b : ℝ) / 7) * (γ : GL (Fin 2) ℝ)
    have hg_det : g.det.val = 1 := by
      change (shiftGL ((b : ℝ) / 7) * (γ : GL (Fin 2) ℝ)).det.val = 1
      rw [map_mul, Units.val_mul, shiftGL_det, coe_SL_det, one_mul]
    have hM_eq : ((fixedDetToGL (by norm_num : (49 : ℤ) ≠ 0) M : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = (7 : ℝ) • (g : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [fixedDetToGL_coe]
      apply mat2_ext <;>
        simp only [Matrix.smul_apply, smul_eq_mul, g, Units.val_mul, mul_apply, Fin.sum_univ_two,
          shiftGL_coe, coe_SL_apply, Matrix.map_apply, M, of_apply, cons_val_zero, cons_val_one] <;>
        push_cast <;> ring
    have hsmul_eq : (fixedDetToGL (by norm_num : (49 : ℤ) ≠ 0) M) • τ = g • τ := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [fixedDetToGL_det]; norm_num),
        UpperHalfPlane.coe_smul_of_det_pos (by rw [hg_det]; exact one_pos),
        UpperHalfPlane.num, UpperHalfPlane.num,
        UpperHalfPlane.denom, UpperHalfPlane.denom, hM_eq]
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have h7 : (7 : ℂ) ≠ 0 := by norm_num
      have hfac1 : 7 * ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) * (τ : ℂ) +
          7 * ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ) =
          7 * (((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) * (τ : ℂ) +
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ)) := by ring
      have hfac2 : 7 * ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (τ : ℂ) +
          7 * ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) =
          7 * (((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℂ) * (τ : ℂ) +
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ)) := by ring
      rw [hfac1, hfac2, mul_div_mul_left _ _ h7]
    have hdenom_eq : UpperHalfPlane.denom (fixedDetToGL (by norm_num : (49 : ℤ) ≠ 0) M) τ =
        7 * UpperHalfPlane.denom g τ := by
      rw [UpperHalfPlane.denom, UpperHalfPlane.denom, hM_eq]
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    rw [ModularForm.slash_apply, ModularForm.slash_apply, UpperHalfPlane.σ, UpperHalfPlane.σ,
      hg_det, fixedDetToGL_det, hsmul_eq, hdenom_eq]
    have h49 : ((49 : ℤ) : ℝ) = 49 := by norm_num
    rw [h49, if_pos one_pos, if_pos (by norm_num : (0 : ℝ) < 49), abs_one,
      abs_of_pos (by norm_num : (0 : ℝ) < 49)]
    simp only [ContinuousAlgEquiv.refl_apply, Complex.ofReal_one, _root_.one_zpow, mul_one,
      mul_zpow]
    have h7 : (7 : ℂ) ≠ 0 := by norm_num
    rw [_root_.zpow_neg]
    norm_num
    field_simp [h7]
    ring
  have hfun : (Δ ∣[(12 : ℤ)] shiftGL ((b : ℝ) / 7)) ∣[(12 : ℤ)] γ =
      fun τ ↦ ((7 : ℂ) ^ (10 : ℤ))⁻¹ *
        ((Δ ∣[(12 : ℤ)] fixedDetToGL (by norm_num : (49 : ℤ) ≠ 0) R) τ) :=
    funext hscale
  rw [hfun, IsZeroAtImInfty, Filter.ZeroAtFilter]
  simpa using (delta_slash_upperTri_isZeroAtImInfty (by norm_num : (0 : ℤ) < 49) hR).const_mul _

private noncomputable def f₇ : CuspForm (Gamma0GL 49) 12 where
  toFun := twistFn
  slash_action_eq' g hg := by
    rcases hg with ⟨γ, hγ, rfl⟩
    exact twistFn_slash_gamma0 γ hγ
  holo' := by
    dsimp only [twistFn]
    refine MDifferentiable.const_smul G7⁻¹ ?_
    refine MDifferentiable.sum fun b _ ↦ ?_
    exact MDifferentiable.const_smul _ (CuspForm.discriminant.holo'.slash 12 _)
  zero_at_cusps' hc := by
    have : NeZero (49 : ℕ) := ⟨by norm_num⟩
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    dsimp only [twistFn]
    rw [ModularForm.SL_smul_slash, SlashAction.sum_slash]
    rw [IsZeroAtImInfty, Filter.ZeroAtFilter]
    have h0 : Tendsto (fun τ : ℍ ↦ ∑ b ∈ Finset.Ico (1 : ℕ) 7,
        (chi7 (b : ℤ) • (Δ ∣[(12 : ℤ)] shiftGL ((b : ℝ) / 7)) ∣[(12 : ℤ)] γ) τ)
        atImInfty (𝓝 0) := by
      rw [show (0 : ℂ) = ∑ _b ∈ Finset.Ico (1 : ℕ) 7, (0 : ℂ) by simp]
      refine tendsto_finsetSum _ fun b _ ↦ ?_
      change Tendsto (fun τ ↦
        chi7 (b : ℤ) * ((Δ ∣[(12 : ℤ)] shiftGL ((b : ℝ) / 7)) ∣[(12 : ℤ)] γ) τ)
        atImInfty (𝓝 0)
      simpa using (twistFn_term_isZeroAtImInfty b γ).const_mul (chi7 (b : ℤ))
    have h1 := h0.const_mul G7⁻¹
    have hfun : (G7⁻¹ • ∑ b ∈ Finset.Ico (1 : ℕ) 7,
        (chi7 (b : ℤ) • (Δ ∣[(12 : ℤ)] shiftGL ((b : ℝ) / 7))) ∣[(12 : ℤ)] γ) =
        fun τ : ℍ ↦ G7⁻¹ * ∑ b ∈ Finset.Ico (1 : ℕ) 7,
          (chi7 (b : ℤ) • (Δ ∣[(12 : ℤ)] shiftGL ((b : ℝ) / 7)) ∣[(12 : ℤ)] γ) τ := by
      ext τ
      simp [Pi.smul_apply, Finset.sum_apply, ModularForm.SL_smul_slash, smul_eq_mul]
    rw [hfun]
    simpa using h1

private lemma one_mem_strictPeriods_Gamma0_49 : (1 : ℝ) ∈ (Gamma0GL 49).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem
    (by rw [CongruenceSubgroup.Gamma0_mem]; simp [ModularGroup.T])]
  exact AddSubgroup.mem_zmultiples 1

private lemma f₇_qExpansion_coeff (n : ℕ) :
    (qExpansion 1 (f₇ : ℍ → ℂ)).coeff n = chi7 (n : ℤ) * (qExpansion 1 Δ).coeff n := by
  have : NeZero (49 : ℕ) := ⟨by norm_num⟩
  have hsum : ∀ τ : ℍ,
      HasSum (fun m : ℕ ↦ (chi7 (m : ℤ) * (qExpansion 1 Δ).coeff m) • 𝕢 1 τ ^ m)
        ((f₇ : ℍ → ℂ) τ) := by
    intro τ
    have hterm : ∀ b ∈ Finset.Ico (1 : ℕ) 7,
        HasSum (fun m : ℕ ↦
          chi7 (b : ℤ) * (qExpansion 1 Δ).coeff m * ζ₇ ^ (m * b) * 𝕢 1 τ ^ m)
          (chi7 (b : ℤ) * (Δ ∣[(12 : ℤ)] shiftGL ((b : ℝ) / 7)) τ) := by
      intro b _
      rw [shiftGL_slash_apply]
      let τb : ℍ := ⟨(τ : ℂ) + ((b : ℝ) / 7 : ℝ), by simp [τ.im_pos]⟩
      have hq := (ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos
        one_mem_strictPeriods_SL τb).mul_left (chi7 (b : ℤ))
      rw [CuspForm.coe_discriminant] at hq
      refine hq.congr_fun fun m ↦ ?_
      have hexp : 𝕢 1 τb ^ m = ζ₇ ^ (m * b) * 𝕢 1 τ ^ m := by
        dsimp only [𝕢]
        rw [Periodic.qParam, Periodic.qParam, ζ₇, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
          ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        change (m : ℂ) * (2 * ↑Real.pi * Complex.I *
          ((τ : ℂ) + (((b : ℝ) / 7 : ℝ) : ℂ)) / (1 : ℝ)) = _
        simp only [Complex.ofReal_one, div_one, Complex.ofReal_div, Complex.ofReal_natCast,
          Complex.ofReal_ofNat, Nat.cast_mul]
        ring
      rw [hexp]; ring
    have htot := (hasSum_sum hterm).mul_left G7⁻¹
    rw [← twistFn_apply τ] at htot
    refine htot.congr_fun fun m ↦ ?_
    have hpull : (∑ b ∈ Finset.Ico (1 : ℕ) 7,
        chi7 (b : ℤ) * (qExpansion 1 Δ).coeff m * ζ₇ ^ (m * b) * 𝕢 1 τ ^ m) =
        (qExpansion 1 Δ).coeff m * 𝕢 1 τ ^ m *
          (∑ b ∈ Finset.Ico (1 : ℕ) 7, chi7 (b : ℤ) * ζ₇ ^ (m * b)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hpull, gauss_sum_eval m]
    have hG := G7_ne_zero
    simp only [smul_eq_mul]
    field_simp [hG]
  exact (ModularFormClass.qExpansion_coeff_unique (f := f₇) one_pos
    one_mem_strictPeriods_Gamma0_49 hsum n).symm

private lemma f₇_isNormalizedHeckeEigenform : IsNormalizedHeckeEigenform 49 12 f₇ := by
  refine ⟨?_, ?_⟩
  · rw [f₇_qExpansion_coeff 1, ModularForm.discriminant_qExpansion_coeff_one]
    simp [chi7, chi7Int]
  · intro m n hm hn
    rw [f₇_qExpansion_coeff m, f₇_qExpansion_coeff n]
    have hLHS : chi7 (m : ℤ) * (qExpansion 1 Δ).coeff m *
        (chi7 (n : ℤ) * (qExpansion 1 Δ).coeff n) =
        chi7 ((m * n : ℕ) : ℤ) *
          ((qExpansion 1 Δ).coeff m * (qExpansion 1 Δ).coeff n) := by
      rw [Nat.cast_mul, chi7_mul]; ring
    rw [hLHS, delta_hecke_mult m n hm hn, Finset.mul_sum]
    have hzero : ∀ d ∈ (Nat.gcd m n).divisors, ¬ Nat.Coprime d 49 →
        chi7 ((m * n : ℕ) : ℤ) * ((d : ℂ) ^ 11 * (qExpansion 1 Δ).coeff (m * n / d ^ 2)) = 0 := by
      intro d hd hnc
      have h7d : 7 ∣ d := by
        have h49 : Nat.Coprime d 49 ↔ Nat.Coprime 7 d := by
          rw [show (49 : ℕ) = 7 ^ 2 by norm_num, Nat.coprime_pow_right_iff (by omega),
            Nat.coprime_comm]
        rw [h49, Nat.Prime.coprime_iff_not_dvd (by decide)] at hnc
        exact Classical.not_not.mp hnc
      have hdvd_m : d ∣ m := dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.gcd_dvd_left m n)
      have h7mn : (7 : ℤ) ∣ ((m * n : ℕ) : ℤ) := by
        exact_mod_cast dvd_mul_of_dvd_left (dvd_trans h7d hdvd_m) n
      rw [chi7_eq_zero_of_dvd h7mn, zero_mul]
    rw [← Finset.sum_filter_of_ne (p := fun d ↦ Nat.Coprime d 49) (fun d hd hne ↦ by
      by_contra hnc; exact hne (hzero d hd hnc))]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_filter] at hd
    rw [f₇_qExpansion_coeff (m * n / d ^ 2)]
    have h7nd : ¬ (7 : ℤ) ∣ (d : ℤ) := by
      intro h7
      have h7' : 7 ∣ d := Int.ofNat_dvd.mp h7
      have := hd.2.gcd_eq_one
      have h7g : 7 ∣ Nat.gcd d 49 := Nat.dvd_gcd h7' (by norm_num)
      rw [this] at h7g; omega
    have hd2_dvd : d ^ 2 ∣ m * n := by
      have hdm : d ∣ m := dvd_trans (Nat.dvd_of_mem_divisors hd.1) (Nat.gcd_dvd_left m n)
      have hdn : d ∣ n := dvd_trans (Nat.dvd_of_mem_divisors hd.1) (Nat.gcd_dvd_right m n)
      simpa [sq] using mul_dvd_mul hdm hdn
    have hchi_eq : chi7 ((m * n : ℕ) : ℤ) = chi7 ((m * n / d ^ 2 : ℕ) : ℤ) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hd2_dvd]
      rw [Nat.cast_mul, Nat.cast_pow, sq, chi7_mul, chi7_mul, chi7_sq_of_not_dvd h7nd, one_mul]
    rw [hchi_eq]; ring

/-! ### Section 5: Width-1 cusp expansions `f₇ ∣[12] γ₁` and `f₇ ∣[12] γ₂` -/

private def γ₁ : SL(2, ℤ) := ⟨!![1, 0; 7, 1], by simp [det_fin_two]⟩
private def γ₂ : SL(2, ℤ) := ⟨!![1, 0; 14, 1], by simp [det_fin_two]⟩

private lemma γ₁_isWidthOneCusp : IsWidthOneCusp 49 γ₁ := by
  rw [IsWidthOneCusp, CongruenceSubgroup.Gamma0_mem]
  have hinv : γ₁⁻¹ = ⟨!![1, 0; -7, 1], by simp [det_fin_two]⟩ := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    change γ₁.1 * !![(1 : ℤ), 0; -7, 1] = 1
    apply mat2_ext <;> simp [γ₁, mul_apply, Fin.sum_univ_two]
  rw [hinv]
  change (((γ₁.1 * ModularGroup.T.1 * !![(1 : ℤ), 0; -7, 1]) 1 0 : ℤ) : ZMod 49) = 0
  have hval : (γ₁.1 * ModularGroup.T.1 * !![(1 : ℤ), 0; -7, 1]) 1 0 = -49 := by
    simp [γ₁, ModularGroup.T, mul_apply, Fin.sum_univ_two]
  rw [hval]; decide

private lemma γ₂_isWidthOneCusp : IsWidthOneCusp 49 γ₂ := by
  rw [IsWidthOneCusp, CongruenceSubgroup.Gamma0_mem]
  have hinv : γ₂⁻¹ = ⟨!![1, 0; -14, 1], by simp [det_fin_two]⟩ := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    change γ₂.1 * !![(1 : ℤ), 0; -14, 1] = 1
    apply mat2_ext <;> simp [γ₂, mul_apply, Fin.sum_univ_two]
  rw [hinv]
  change (((γ₂.1 * ModularGroup.T.1 * !![(1 : ℤ), 0; -14, 1]) 1 0 : ℤ) : ZMod 49) = 0
  have hval : (γ₂.1 * ModularGroup.T.1 * !![(1 : ℤ), 0; -14, 1]) 1 0 = -196 := by
    simp [γ₂, ModularGroup.T, mul_apply, Fin.sum_univ_two]
  rw [hval]; decide

private lemma delta_slash_shift_mul_eq (b c : ℝ) (γ u : SL(2, ℤ))
    (hmat : shiftGL (b / 7) * (γ : GL (Fin 2) ℝ) =
      (u : GL (Fin 2) ℝ) * shiftGL (c / 7)) :
    (Δ ∣[(12 : ℤ)] shiftGL (b / 7)) ∣[(12 : ℤ)] γ =
      Δ ∣[(12 : ℤ)] shiftGL (c / 7) := by
  rw [ModularForm.SL_slash, ← SlashAction.slash_mul, hmat, SlashAction.slash_mul,
    delta_slash_coeGL u]

private noncomputable def scale49GL (x : ℝ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![7, x; 0, 1 / 7] (by norm_num [det_fin_two])

private lemma scale49GL_coe (x : ℝ) :
    ((scale49GL x : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![7, x; 0, 1 / 7] := rfl

private lemma scale49GL_det (x : ℝ) : (scale49GL x).det.val = 1 := by
  change (!![(7 : ℝ), x; 0, 1 / 7]).det = 1; norm_num [det_fin_two]

private noncomputable def mul49UHP (τ : ℍ) : ℍ :=
  ⟨49 * (τ : ℂ), by
    have : (49 * (τ : ℂ)).im = 49 * τ.im := by
      have : (49 : ℂ) = ((49 : ℝ) : ℂ) := by norm_cast
      rw [this, Complex.mul_im]; simp
    rw [this]; positivity⟩

private lemma delta_slash_scale49 (k : ℤ) (τ : ℍ) :
    (Δ ∣[(12 : ℤ)] scale49GL ((k : ℝ) / 7)) τ =
      (7 : ℂ) ^ 12 * Δ (mul49UHP τ) := by
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, scale49GL_det, if_pos one_pos, abs_one,
    UpperHalfPlane.denom, scale49GL_coe]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, Complex.ofReal_zero, zero_mul,
    zero_add, Complex.ofReal_one, _root_.one_zpow, mul_one, ContinuousAlgEquiv.refl_apply]
  have hsmul : ((scale49GL ((k : ℝ) / 7) • τ : ℍ) : ℂ) = 49 * (τ : ℂ) + (k : ℂ) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [scale49GL_det]; exact one_pos),
      UpperHalfPlane.num, UpperHalfPlane.denom, scale49GL_coe]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, Complex.ofReal_zero, zero_mul,
      zero_add, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_intCast,
      Complex.ofReal_one]
    ring
  have hper : Δ (scale49GL ((k : ℝ) / 7) • τ) = Δ (mul49UHP τ) := by
    have hT : Δ ∣[(12 : ℤ)] (ModularGroup.T ^ k) = Δ := delta_slash_SL (ModularGroup.T ^ k)
    have hTk := congrFun hT (mul49UHP τ)
    rw [ModularForm.SL_slash_apply, UpperHalfPlane.denom] at hTk
    have hden : (((ModularGroup.T ^ k : SL(2, ℤ)) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![1, (k : ℝ); 0, 1] := by
      apply mat2_ext <;> rw [coe_SL_apply, ModularGroup.coe_T_zpow] <;> simp
    rw [hden] at hTk
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, Complex.ofReal_zero, zero_mul,
      Complex.ofReal_one, zero_add, _root_.one_zpow, mul_one] at hTk
    have hEq : scale49GL ((k : ℝ) / 7) • τ = (ModularGroup.T ^ k) • (mul49UHP τ) := by
      apply UpperHalfPlane.ext
      rw [hsmul, UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd]
      simp [mul49UHP, add_comm]
    rw [hEq, hTk]
  rw [hper]
  have h17 : ((((1 / 7 : ℝ) : ℂ)) ^ (-12 : ℤ)) = (7 : ℂ) ^ 12 := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, one_div, _root_.inv_zpow,
      _root_.zpow_neg, inv_inv]
    norm_cast
  rw [h17, mul_comm]

private lemma delta_slash_shift_mul_49 (b : ℝ) (k : ℤ) (γ u : SL(2, ℤ))
    (hmat : shiftGL (b / 7) * (γ : GL (Fin 2) ℝ) =
      (u : GL (Fin 2) ℝ) * scale49GL ((k : ℝ) / 7)) :
    ∀ τ : ℍ, ((Δ ∣[(12 : ℤ)] shiftGL (b / 7)) ∣[(12 : ℤ)] γ) τ =
      (7 : ℂ) ^ 12 * Δ (mul49UHP τ) := by
  intro τ
  rw [ModularForm.SL_slash, ← SlashAction.slash_mul, hmat, SlashAction.slash_mul,
    delta_slash_coeGL u, delta_slash_scale49]

private lemma shift_mul_eq_check (b c : ℝ) (γ u : SL(2, ℤ))
    (h00 : (1 : ℝ) * (γ 0 0 : ℝ) + (b / 7) * (γ 1 0 : ℝ) = (u 0 0 : ℝ))
    (h01 : (1 : ℝ) * (γ 0 1 : ℝ) + (b / 7) * (γ 1 1 : ℝ) =
      (u 0 0 : ℝ) * (c / 7) + (u 0 1 : ℝ))
    (h10 : (γ 1 0 : ℝ) = (u 1 0 : ℝ))
    (h11 : (γ 1 1 : ℝ) = (u 1 0 : ℝ) * (c / 7) + (u 1 1 : ℝ)) :
    shiftGL (b / 7) * (γ : GL (Fin 2) ℝ) =
      (u : GL (Fin 2) ℝ) * shiftGL (c / 7) := by
  apply Units.ext
  apply mat2_ext <;>
    simp only [Units.val_mul, mul_apply, Fin.sum_univ_two, shiftGL_coe, coe_SL_apply,
      of_apply, cons_val_zero, cons_val_one]
  · linarith
  · linarith
  · linarith
  · linarith

private lemma shift_mul_scale49_check (b : ℝ) (k : ℤ) (γ u : SL(2, ℤ))
    (h00 : (γ 0 0 : ℝ) + (b / 7) * (γ 1 0 : ℝ) = (u 0 0 : ℝ) * 7)
    (h01 : (γ 0 1 : ℝ) + (b / 7) * (γ 1 1 : ℝ) =
      (u 0 0 : ℝ) * ((k : ℝ) / 7) + (u 0 1 : ℝ) * (1 / 7))
    (h10 : (γ 1 0 : ℝ) = (u 1 0 : ℝ) * 7)
    (h11 : (γ 1 1 : ℝ) = (u 1 0 : ℝ) * ((k : ℝ) / 7) + (u 1 1 : ℝ) * (1 / 7)) :
    shiftGL (b / 7) * (γ : GL (Fin 2) ℝ) =
      (u : GL (Fin 2) ℝ) * scale49GL ((k : ℝ) / 7) := by
  apply Units.ext
  apply mat2_ext <;>
    simp only [Units.val_mul, mul_apply, Fin.sum_univ_two, shiftGL_coe, scale49GL_coe,
      coe_SL_apply, of_apply, cons_val_zero, cons_val_one]
  · linarith
  · linarith
  · linarith
  · linarith

private lemma f₇_slash_γ₁_formula (τ : ℍ) :
    ((f₇ : ℍ → ℂ) ∣[(12 : ℤ)] γ₁) τ =
      G7⁻¹ * (-(7 : ℂ) ^ 12 * Δ (mul49UHP τ) +
        (Δ ∣[(12 : ℤ)] shiftGL (4 / 7)) τ +
        (Δ ∣[(12 : ℤ)] shiftGL (3 / 7)) τ -
        (Δ ∣[(12 : ℤ)] shiftGL (6 / 7)) τ +
        (Δ ∣[(12 : ℤ)] shiftGL (5 / 7)) τ -
        (Δ ∣[(12 : ℤ)] shiftGL (2 / 7)) τ) := by
  have h1 : (Δ ∣[(12 : ℤ)] shiftGL (1 / 7)) ∣[(12 : ℤ)] γ₁ =
      Δ ∣[(12 : ℤ)] shiftGL (4 / 7) :=
    delta_slash_shift_mul_eq 1 4 γ₁ ⟨!![2, -1; 7, -3], by norm_num [det_fin_two]⟩
      (shift_mul_eq_check 1 4 _ _ (by norm_num [γ₁]) (by norm_num [γ₁])
        (by norm_num [γ₁]) (by norm_num [γ₁]))
  have h2 : (Δ ∣[(12 : ℤ)] shiftGL (2 / 7)) ∣[(12 : ℤ)] γ₁ =
      Δ ∣[(12 : ℤ)] shiftGL (3 / 7) :=
    delta_slash_shift_mul_eq 2 3 γ₁ ⟨!![3, -1; 7, -2], by norm_num [det_fin_two]⟩
      (shift_mul_eq_check 2 3 _ _ (by norm_num [γ₁]) (by norm_num [γ₁])
        (by norm_num [γ₁]) (by norm_num [γ₁]))
  have h3 : (Δ ∣[(12 : ℤ)] shiftGL (3 / 7)) ∣[(12 : ℤ)] γ₁ =
      Δ ∣[(12 : ℤ)] shiftGL (6 / 7) :=
    delta_slash_shift_mul_eq 3 6 γ₁ ⟨!![4, -3; 7, -5], by norm_num [det_fin_two]⟩
      (shift_mul_eq_check 3 6 _ _ (by norm_num [γ₁]) (by norm_num [γ₁])
        (by norm_num [γ₁]) (by norm_num [γ₁]))
  have h4 : (Δ ∣[(12 : ℤ)] shiftGL (4 / 7)) ∣[(12 : ℤ)] γ₁ =
      Δ ∣[(12 : ℤ)] shiftGL (5 / 7) :=
    delta_slash_shift_mul_eq 4 5 γ₁ ⟨!![5, -3; 7, -4], by norm_num [det_fin_two]⟩
      (shift_mul_eq_check 4 5 _ _ (by norm_num [γ₁]) (by norm_num [γ₁])
        (by norm_num [γ₁]) (by norm_num [γ₁]))
  have h5 : (Δ ∣[(12 : ℤ)] shiftGL (5 / 7)) ∣[(12 : ℤ)] γ₁ =
      Δ ∣[(12 : ℤ)] shiftGL (2 / 7) :=
    delta_slash_shift_mul_eq 5 2 γ₁ ⟨!![6, -1; 7, -1], by norm_num [det_fin_two]⟩
      (shift_mul_eq_check 5 2 _ _ (by norm_num [γ₁]) (by norm_num [γ₁])
        (by norm_num [γ₁]) (by norm_num [γ₁]))
  have h6 : ((Δ ∣[(12 : ℤ)] shiftGL (6 / 7)) ∣[(12 : ℤ)] γ₁) τ =
      (7 : ℂ) ^ 12 * Δ (mul49UHP τ) :=
    delta_slash_shift_mul_49 6 6 γ₁ ⟨!![1, 0; 1, 1], by norm_num [det_fin_two]⟩
      (shift_mul_scale49_check 6 6 _ _ (by norm_num [γ₁]) (by norm_num [γ₁])
        (by norm_num [γ₁]) (by norm_num [γ₁])) τ
  change (twistFn ∣[(12 : ℤ)] γ₁) τ = _
  dsimp only [twistFn]
  rw [ModularForm.SL_smul_slash, SlashAction.sum_slash, sum_Ico_1_7]
  simp only [Pi.smul_apply, Pi.add_apply, ModularForm.SL_smul_slash, smul_eq_mul,
    Nat.cast_ofNat, Nat.cast_one]
  rw [h1, h2, h3, h4, h5, h6]
  have hc1 : chi7 1 = 1 := by simp [chi7, chi7Int]
  have hc2 : chi7 2 = 1 := by simp [chi7, chi7Int]
  have hc3 : chi7 3 = -1 := by simp [chi7, chi7Int]
  have hc4 : chi7 4 = 1 := by simp [chi7, chi7Int]
  have hc5 : chi7 5 = -1 := by simp [chi7, chi7Int]
  have hc6 : chi7 6 = -1 := by simp [chi7, chi7Int]
  rw [hc1, hc2, hc3, hc4, hc5, hc6]
  ring

private lemma f₇_slash_γ₂_formula (τ : ℍ) :
    ((f₇ : ℍ → ℂ) ∣[(12 : ℤ)] γ₂) τ =
      G7⁻¹ * (-(7 : ℂ) ^ 12 * Δ (mul49UHP τ) +
        (Δ ∣[(12 : ℤ)] shiftGL (5 / 7)) τ +
        (Δ ∣[(12 : ℤ)] shiftGL (6 / 7)) τ +
        (Δ ∣[(12 : ℤ)] shiftGL (2 / 7)) τ -
        (Δ ∣[(12 : ℤ)] shiftGL (3 / 7)) τ -
        (Δ ∣[(12 : ℤ)] shiftGL (1 / 7)) τ) := by
  have h1 : (Δ ∣[(12 : ℤ)] shiftGL (1 / 7)) ∣[(12 : ℤ)] γ₂ =
      Δ ∣[(12 : ℤ)] shiftGL (5 / 7) :=
    delta_slash_shift_mul_eq 1 5 γ₂ ⟨!![3, -2; 14, -9], by norm_num [det_fin_two]⟩
      (shift_mul_eq_check 1 5 _ _ (by norm_num [γ₂]) (by norm_num [γ₂])
        (by norm_num [γ₂]) (by norm_num [γ₂]))
  have h2 : (Δ ∣[(12 : ℤ)] shiftGL (2 / 7)) ∣[(12 : ℤ)] γ₂ =
      Δ ∣[(12 : ℤ)] shiftGL (6 / 7) :=
    delta_slash_shift_mul_eq 2 6 γ₂ ⟨!![5, -4; 14, -11], by norm_num [det_fin_two]⟩
      (shift_mul_eq_check 2 6 _ _ (by norm_num [γ₂]) (by norm_num [γ₂])
        (by norm_num [γ₂]) (by norm_num [γ₂]))
  have h3 : ((Δ ∣[(12 : ℤ)] shiftGL (3 / 7)) ∣[(12 : ℤ)] γ₂) τ =
      (7 : ℂ) ^ 12 * Δ (mul49UHP τ) :=
    delta_slash_shift_mul_49 3 3 γ₂ ⟨!![1, 0; 2, 1], by norm_num [det_fin_two]⟩
      (shift_mul_scale49_check 3 3 _ _ (by norm_num [γ₂]) (by norm_num [γ₂])
        (by norm_num [γ₂]) (by norm_num [γ₂])) τ
  have h4 : (Δ ∣[(12 : ℤ)] shiftGL (4 / 7)) ∣[(12 : ℤ)] γ₂ =
      Δ ∣[(12 : ℤ)] shiftGL (2 / 7) :=
    delta_slash_shift_mul_eq 4 2 γ₂ ⟨!![9, -2; 14, -3], by norm_num [det_fin_two]⟩
      (shift_mul_eq_check 4 2 _ _ (by norm_num [γ₂]) (by norm_num [γ₂])
        (by norm_num [γ₂]) (by norm_num [γ₂]))
  have h5 : (Δ ∣[(12 : ℤ)] shiftGL (5 / 7)) ∣[(12 : ℤ)] γ₂ =
      Δ ∣[(12 : ℤ)] shiftGL (3 / 7) :=
    delta_slash_shift_mul_eq 5 3 γ₂ ⟨!![11, -4; 14, -5], by norm_num [det_fin_two]⟩
      (shift_mul_eq_check 5 3 _ _ (by norm_num [γ₂]) (by norm_num [γ₂])
        (by norm_num [γ₂]) (by norm_num [γ₂]))
  have h6 : (Δ ∣[(12 : ℤ)] shiftGL (6 / 7)) ∣[(12 : ℤ)] γ₂ =
      Δ ∣[(12 : ℤ)] shiftGL (1 / 7) :=
    delta_slash_shift_mul_eq 6 1 γ₂ ⟨!![13, -1; 14, -1], by norm_num [det_fin_two]⟩
      (shift_mul_eq_check 6 1 _ _ (by norm_num [γ₂]) (by norm_num [γ₂])
        (by norm_num [γ₂]) (by norm_num [γ₂]))
  change (twistFn ∣[(12 : ℤ)] γ₂) τ = _
  dsimp only [twistFn]
  rw [ModularForm.SL_smul_slash, SlashAction.sum_slash, sum_Ico_1_7]
  simp only [Pi.smul_apply, Pi.add_apply, ModularForm.SL_smul_slash, smul_eq_mul,
    Nat.cast_ofNat, Nat.cast_one]
  rw [h1, h2, h3, h4, h5, h6]
  have hc1 : chi7 1 = 1 := by simp [chi7, chi7Int]
  have hc2 : chi7 2 = 1 := by simp [chi7, chi7Int]
  have hc3 : chi7 3 = -1 := by simp [chi7, chi7Int]
  have hc4 : chi7 4 = 1 := by simp [chi7, chi7Int]
  have hc5 : chi7 5 = -1 := by simp [chi7, chi7Int]
  have hc6 : chi7 6 = -1 := by simp [chi7, chi7Int]
  rw [hc1, hc2, hc3, hc4, hc5, hc6]
  ring

private lemma periodic_one_of_slash_T {g : ℍ → ℂ} {k : ℤ} (hT : g ∣[k] ModularGroup.T = g) :
    Periodic (g ∘ UpperHalfPlane.ofComplex) (1 : ℝ) := by
  intro w
  by_cases hw : 0 < w.im
  · have hw1 : 0 < (w + (1 : ℝ)).im := by simp [hw]
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
      UpperHalfPlane.ofComplex_apply_of_im_pos hw1]
    have h := congrFun hT ⟨w, hw⟩
    rw [ModularForm.SL_slash_apply, UpperHalfPlane.denom, coe_T_GL] at h
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, Complex.ofReal_zero, zero_mul,
      Complex.ofReal_one, zero_add, _root_.one_zpow, mul_one] at h
    have hEq : (⟨w + (1 : ℝ), hw1⟩ : ℍ) = ModularGroup.T • ⟨w, hw⟩ := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
      simp [add_comm]
    rw [hEq, h]
  · have hw1 : ¬ 0 < (w + (1 : ℝ)).im := by simpa using hw
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw1)]

private lemma analyticAt_cuspFunction_of_widthOne {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm (Gamma0GL N) k) {α : SL(2, ℤ)} (hα : IsWidthOneCusp N α) :
    AnalyticAt ℂ (cuspFunction 1 ((f : ℍ → ℂ) ∣[k] α)) 0 := by
  have hT : ((f : ℍ → ℂ) ∣[k] α) ∣[k] ModularGroup.T = (f : ℍ → ℂ) ∣[k] α := by
    rw [← SlashAction.slash_mul]
    have hconj : α * ModularGroup.T = (α * ModularGroup.T * α⁻¹) * α := by group
    rw [hconj, SlashAction.slash_mul]
    have hmem : ((α * ModularGroup.T * α⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) ∈ Gamma0GL N :=
      ⟨α * ModularGroup.T * α⁻¹, hα, rfl⟩
    have hf : (f : ℍ → ℂ) ∣[k] ((α * ModularGroup.T * α⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) =
        (f : ℍ → ℂ) := f.slash_action_eq' _ hmem
    change ((f : ℍ → ℂ) ∣[k] ((α * ModularGroup.T * α⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ)) ∣[k] α = _
    rw [hf]
  have hper := periodic_one_of_slash_T hT
  have hhol : MDiff ((f : ℍ → ℂ) ∣[k] α) := f.holo'.slash k _
  have hzero : IsZeroAtImInfty ((f : ℍ → ℂ) ∣[k] α) := by
    have hcusp : IsCusp ((α : GL (Fin 2) ℝ) • OnePoint.infty) (Gamma0GL N) := by
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff']
      exact ⟨α, rfl⟩
    exact f.zero_at_cusps' hcusp _ rfl
  exact UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper hhol hzero.isBoundedAtImInfty

private lemma qExpansion_coeff_unique_fn {f : ℍ → ℂ} {c : ℕ → ℂ}
    (hfanalytic : AnalyticAt ℂ (cuspFunction 1 f) 0)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m • 𝕢 1 τ ^ m) (f τ)) (m : ℕ) :
    c m = (qExpansion 1 f).coeff m := by
  have h1 :=
    (UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction one_pos hfanalytic hf).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction 1 f)
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (qExpansion 1 f).coeff n)) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using hfanalytic.hasFPowerSeriesAt
  simpa [FormalMultilinearSeries.coeff_ofScalars] using
    congr_arg (FormalMultilinearSeries.coeff · m) (h1.eq_formalMultilinearSeries h2)

private lemma hasSum_delta_shift (c : ℕ) (x : ℝ) (hx : x = (c : ℝ) / 7) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ ((qExpansion 1 Δ).coeff m * ζ₇ ^ (m * c)) • 𝕢 1 τ ^ m)
      ((Δ ∣[(12 : ℤ)] shiftGL x) τ) := by
  subst hx
  rw [shiftGL_slash_apply]
  let τc : ℍ := ⟨(τ : ℂ) + ((c : ℝ) / 7 : ℝ), by simp [τ.im_pos]⟩
  have hq := ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL τc
  rw [CuspForm.coe_discriminant] at hq
  refine hq.congr_fun fun m ↦ ?_
  have hexp : 𝕢 1 τc ^ m = ζ₇ ^ (m * c) * 𝕢 1 τ ^ m := by
    dsimp only [𝕢]
    rw [Periodic.qParam, Periodic.qParam, ζ₇, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    change (m : ℂ) * (2 * ↑Real.pi * Complex.I * ((τ : ℂ) + (((c : ℝ) / 7 : ℝ) : ℂ)) / (1 : ℝ)) = _
    simp only [Complex.ofReal_one, div_one, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_ofNat, Nat.cast_mul]
    ring
  simp only [smul_eq_mul, hexp]; ring

private lemma hasSum_delta_49 (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (if 49 ∣ m then (qExpansion 1 Δ).coeff (m / 49) else 0) • 𝕢 1 τ ^ m)
      (Δ (mul49UHP τ)) := by
  have hq := ModularForm.hasSum_qExpansion CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL (mul49UHP τ)
  rw [CuspForm.coe_discriminant] at hq
  have hinj : Function.Injective (fun j : ℕ ↦ 49 * j) := mul_right_injective₀ (by norm_num)
  rw [← hinj.hasSum_iff]
  · refine hq.congr_fun fun j ↦ ?_
    have hexp : 𝕢 1 (mul49UHP τ) ^ j = 𝕢 1 τ ^ (49 * j) := by
      dsimp only [𝕢]
      rw [Periodic.qParam, Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 1
      change (j : ℂ) * (2 * ↑Real.pi * Complex.I * (49 * (τ : ℂ)) / (1 : ℝ)) = _
      simp only [Complex.ofReal_one, div_one, Nat.cast_mul, Nat.cast_ofNat]
      ring
    simp [Nat.mul_div_cancel_left j (by norm_num : 0 < 49), smul_eq_mul, hexp]
  · intro m hm
    have hnd : ¬ 49 ∣ m := by rintro ⟨j, rfl⟩; exact hm ⟨j, rfl⟩
    simp [hnd]

private noncomputable def S1_1 : ℂ := ζ₇ ^ 4 + ζ₇ ^ 3 - ζ₇ ^ 6 + ζ₇ ^ 5 - ζ₇ ^ 2
private noncomputable def S1_2 : ℂ := ζ₇ ^ 1 + ζ₇ ^ 6 - ζ₇ ^ 5 + ζ₇ ^ 3 - ζ₇ ^ 4
private noncomputable def S2_1 : ℂ := ζ₇ ^ 5 + ζ₇ ^ 6 + ζ₇ ^ 2 - ζ₇ ^ 3 - ζ₇

private lemma f₇_slash_γ₁_coeff (n : ℕ) (hn : n < 49) :
    (qExpansion 1 ((f₇ : ℍ → ℂ) ∣[(12 : ℤ)] γ₁)).coeff n =
      G7⁻¹ * (qExpansion 1 Δ).coeff n *
        (ζ₇ ^ (n * 4) + ζ₇ ^ (n * 3) - ζ₇ ^ (n * 6) + ζ₇ ^ (n * 5) - ζ₇ ^ (n * 2)) := by
  have : NeZero (49 : ℕ) := ⟨by norm_num⟩
  have hana := analyticAt_cuspFunction_of_widthOne f₇ γ₁_isWidthOneCusp
  let c : ℕ → ℂ := fun m ↦
    G7⁻¹ * (-(7 : ℂ) ^ 12 * (if 49 ∣ m then (qExpansion 1 Δ).coeff (m / 49) else 0) +
      (qExpansion 1 Δ).coeff m *
        (ζ₇ ^ (m * 4) + ζ₇ ^ (m * 3) - ζ₇ ^ (m * 6) + ζ₇ ^ (m * 5) - ζ₇ ^ (m * 2)))
  have hsum : ∀ τ : ℍ,
      HasSum (fun m ↦ c m • 𝕢 1 τ ^ m) (((f₇ : ℍ → ℂ) ∣[(12 : ℤ)] γ₁) τ) := by
    intro τ
    rw [f₇_slash_γ₁_formula τ]
    have h0 := (hasSum_delta_49 τ).mul_left (-(7 : ℂ) ^ 12)
    have h4 := hasSum_delta_shift 4 (4 / 7) (by norm_num) τ
    have h3 := hasSum_delta_shift 3 (3 / 7) (by norm_num) τ
    have h6 := hasSum_delta_shift 6 (6 / 7) (by norm_num) τ
    have h5 := hasSum_delta_shift 5 (5 / 7) (by norm_num) τ
    have h2 := hasSum_delta_shift 2 (2 / 7) (by norm_num) τ
    have hcomb := (((((h0.add h4).add h3).sub h6).add h5).sub h2).mul_left G7⁻¹
    refine hcomb.congr_fun fun m ↦ ?_
    simp only [c, smul_eq_mul]; ring
  have hu := qExpansion_coeff_unique_fn hana hsum n
  rw [← hu]
  dsimp only [c]
  by_cases hn0 : n = 0
  · subst hn0
    have hΔ0 : (qExpansion 1 Δ).coeff 0 = 0 :=
      CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
    simp [hΔ0]
  · have hnd : ¬ 49 ∣ n := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn0) hn
    simp [hnd]; ring

private lemma f₇_slash_γ₁_coeff_one :
    (qExpansion 1 ((f₇ : ℍ → ℂ) ∣[(12 : ℤ)] γ₁)).coeff 1 = G7⁻¹ * S1_1 := by
  rw [f₇_slash_γ₁_coeff 1 (by norm_num), ModularForm.discriminant_qExpansion_coeff_one]
  simp [S1_1]

private lemma f₇_slash_γ₁_coeff_two :
    (qExpansion 1 ((f₇ : ℍ → ℂ) ∣[(12 : ℤ)] γ₁)).coeff 2 = G7⁻¹ * (-24) * S1_2 := by
  rw [f₇_slash_γ₁_coeff 2 (by norm_num), discriminant_qExpansion_coeff_two]
  have h1 : ζ₇ ^ (2 * 4) = ζ₇ ^ 1 := by simpa using ζ₇_pow_mod 8
  have h2 : ζ₇ ^ (2 * 3) = ζ₇ ^ 6 := rfl
  have h3 : ζ₇ ^ (2 * 6) = ζ₇ ^ 5 := by simpa using ζ₇_pow_mod 12
  have h4 : ζ₇ ^ (2 * 5) = ζ₇ ^ 3 := by simpa using ζ₇_pow_mod 10
  have h5 : ζ₇ ^ (2 * 2) = ζ₇ ^ 4 := rfl
  rw [h1, h2, h3, h4, h5]
  rfl

private lemma f₇_slash_γ₂_coeff_one :
    (qExpansion 1 ((f₇ : ℍ → ℂ) ∣[(12 : ℤ)] γ₂)).coeff 1 = G7⁻¹ * S2_1 := by
  have : NeZero (49 : ℕ) := ⟨by norm_num⟩
  have hana := analyticAt_cuspFunction_of_widthOne f₇ γ₂_isWidthOneCusp
  let c : ℕ → ℂ := fun m ↦
    G7⁻¹ * (-(7 : ℂ) ^ 12 * (if 49 ∣ m then (qExpansion 1 Δ).coeff (m / 49) else 0) +
      (qExpansion 1 Δ).coeff m *
        (ζ₇ ^ (m * 5) + ζ₇ ^ (m * 6) + ζ₇ ^ (m * 2) - ζ₇ ^ (m * 3) - ζ₇ ^ (m * 1)))
  have hsum : ∀ τ : ℍ,
      HasSum (fun m ↦ c m • 𝕢 1 τ ^ m) (((f₇ : ℍ → ℂ) ∣[(12 : ℤ)] γ₂) τ) := by
    intro τ
    rw [f₇_slash_γ₂_formula τ]
    have h0 := (hasSum_delta_49 τ).mul_left (-(7 : ℂ) ^ 12)
    have h5 := hasSum_delta_shift 5 (5 / 7) (by norm_num) τ
    have h6 := hasSum_delta_shift 6 (6 / 7) (by norm_num) τ
    have h2 := hasSum_delta_shift 2 (2 / 7) (by norm_num) τ
    have h3 := hasSum_delta_shift 3 (3 / 7) (by norm_num) τ
    have h1 := hasSum_delta_shift 1 (1 / 7) (by norm_num) τ
    have hcomb := (((((h0.add h5).add h6).add h2).sub h3).sub h1).mul_left G7⁻¹
    refine hcomb.congr_fun fun m ↦ ?_
    simp only [c, smul_eq_mul]; ring
  have hu := qExpansion_coeff_unique_fn hana hsum 1
  rw [← hu]
  dsimp only [c, S2_1]
  rw [ModularForm.discriminant_qExpansion_coeff_one]
  have hnd : ¬ 49 ∣ (1 : ℕ) := by norm_num
  simp [hnd]

/-! ### Section 6: Proof that `f₇` is not an oldform (`¬ IsOldform 49 12 f₇`) -/

private lemma qExpansion_coeff_one_shift {g : ℍ → ℂ} (x : ℝ)
    (hper : Periodic (g ∘ UpperHalfPlane.ofComplex) (1 : ℝ))
    (hhol : MDiff g) (hbdd : IsBoundedAtImInfty g) :
    (qExpansion 1 (g ∣[(12 : ℤ)] shiftGL x)).coeff 1 =
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) * (qExpansion 1 g).coeff 1 := by
  have hper' : Periodic ((g ∣[(12 : ℤ)] shiftGL x) ∘ UpperHalfPlane.ofComplex) (1 : ℝ) := by
    intro w
    by_cases hw : 0 < w.im
    · have hw1 : 0 < (w + (1 : ℝ)).im := by simp [hw]
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
        UpperHalfPlane.ofComplex_apply_of_im_pos hw1, shiftGL_slash_apply]
      have h := hper (w + (x : ℂ))
      have hwx : 0 < (w + (x : ℂ)).im := by simp [hw]
      have hwx1 : 0 < (w + (x : ℂ) + (1 : ℝ)).im := by simp [hw]
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hwx,
        UpperHalfPlane.ofComplex_apply_of_im_pos hwx1] at h
      have heq : w + (1 : ℝ) + (x : ℂ) = w + (x : ℂ) + (1 : ℝ) := by ring
      rw [← h]
      congr 1
      apply UpperHalfPlane.ext
      exact heq
    · have hw1 : ¬ 0 < (w + (1 : ℝ)).im := by simpa using hw
      simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw),
        UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hw1)]
  have hhol' : MDiff (g ∣[(12 : ℤ)] shiftGL x) := hhol.slash 12 _
  have hbdd' : IsBoundedAtImInfty (g ∣[(12 : ℤ)] shiftGL x) := by
    have hshift : (g ∣[(12 : ℤ)] shiftGL x) = fun τ ↦ g ((shiftGL x) • τ) := by
      ext τ; rw [shiftGL_slash_apply]; congr 1; apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [shiftGL_det]; exact one_pos),
        UpperHalfPlane.num, UpperHalfPlane.denom, shiftGL_coe]; simp
    rw [hshift]
    have htend : Tendsto (fun τ : ℍ ↦ (shiftGL x) • τ) atImInfty atImInfty := by
      rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
      have : ∀ τ : ℍ, ((shiftGL x) • τ).im = τ.im := fun τ ↦ by
        rw [UpperHalfPlane.im_smul_eq_div_normSq, shiftGL_det, UpperHalfPlane.denom, shiftGL_coe]
        simp
      simp only [Function.comp_def, this]
      exact Filter.tendsto_comap
    exact hbdd.comp_tendsto htend
  have hana' := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper' hhol' hbdd'
  have hsum : ∀ τ : ℍ,
      HasSum (fun m : ℕ ↦
        ((qExpansion 1 g).coeff m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) •
          𝕢 1 τ ^ m)
        ((g ∣[(12 : ℤ)] shiftGL x) τ) := by
    intro τ
    rw [shiftGL_slash_apply]
    let τx : ℍ := ⟨(τ : ℂ) + (x : ℂ), by simp [τ.im_pos]⟩
    have hq := UpperHalfPlane.hasSum_qExpansion one_pos hper hhol hbdd τx
    refine hq.congr_fun fun m ↦ ?_
    have hexp : 𝕢 1 τx ^ m =
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) * 𝕢 1 τ ^ m := by
      dsimp only [𝕢]
      rw [Periodic.qParam, Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        ← Complex.exp_add]
      congr 1
      change (m : ℂ) * (2 * ↑Real.pi * Complex.I * ((τ : ℂ) + (x : ℂ)) / (1 : ℝ)) = _
      simp only [Complex.ofReal_one, div_one]
      ring
    simp only [smul_eq_mul, hexp]; ring
  have hu := qExpansion_coeff_unique_fn hana' hsum 1
  rw [← hu]
  simp [mul_comm]

private lemma oldform_functional_zero_on_gen (g : ℍ → ℂ)
    (hg : ∃ (M d : ℕ), 0 < M ∧ M < 49 ∧ 0 < d ∧ M * d ∣ 49 ∧
      ∃ h : CuspForm (Gamma0GL M) 12,
        ∀ τ τ' : ℍ, (τ' : ℂ) = (d : ℂ) * (τ : ℂ) → g τ = h τ') :
    AnalyticAt ℂ (cuspFunction 1 g) 0 ∧
    AnalyticAt ℂ (cuspFunction 1 (g ∣[(12 : ℤ)] γ₁)) 0 ∧
    AnalyticAt ℂ (cuspFunction 1 (g ∣[(12 : ℤ)] γ₂)) 0 ∧
    (qExpansion 1 (g ∣[(12 : ℤ)] γ₂)).coeff 1 - (qExpansion 1 g).coeff 1 =
      ζ₇ ^ 3 * ((qExpansion 1 (g ∣[(12 : ℤ)] γ₁)).coeff 1 - (qExpansion 1 g).coeff 1) := by
  rcases hg with ⟨M, d, hM0, hM49, hd0, hMd, h, hgh⟩
  let Bd : GL (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![(d : ℝ), 0; 0, 1] (by
      simp only [det_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one, mul_one, mul_zero,
        sub_zero]
      exact_mod_cast hd0.ne')
  have hBd_coe : ((Bd : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![(d : ℝ), 0; 0, 1] := rfl
  have hBd_det : Bd.det.val = (d : ℝ) := by
    change (!![(d : ℝ), 0; 0, 1]).det = (d : ℝ); simp [det_fin_two]
  have hg_slash : g = ((d : ℂ) ^ 11)⁻¹ • ((h : ℍ → ℂ) ∣[(12 : ℤ)] Bd) := by
    ext τ
    rw [Pi.smul_apply, smul_eq_mul, ModularForm.slash_apply, UpperHalfPlane.σ, hBd_det,
      if_pos (by exact_mod_cast hd0 : (0 : ℝ) < d),
      abs_of_pos (by exact_mod_cast hd0 : (0 : ℝ) < d),
      UpperHalfPlane.denom, hBd_coe]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, Complex.ofReal_zero, zero_mul,
      Complex.ofReal_one, zero_add, _root_.one_zpow, mul_one, ContinuousAlgEquiv.refl_apply,
      Complex.ofReal_natCast]
    have hsmul : ((Bd • τ : ℍ) : ℂ) = (d : ℂ) * (τ : ℂ) := by
      rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [hBd_det]; exact_mod_cast hd0),
        UpperHalfPlane.num, UpperHalfPlane.denom, hBd_coe]; simp
    rw [hgh τ (Bd • τ) hsmul]
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    norm_num
    field_simp [hdC]
  have hg_inv49 : ∀ γ ∈ CongruenceSubgroup.Gamma0 49, g ∣[(12 : ℤ)] γ = g := by
    intro γ hγ
    have h49c : (49 : ℤ) ∣ γ 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hγ)
    have hMdc : ((M * d : ℕ) : ℤ) ∣ γ 1 0 := dvd_trans (Int.ofNat_dvd.mpr hMd) h49c
    rcases hMdc with ⟨t, ht⟩
    let γ' : SL(2, ℤ) := ⟨!![γ 0 0, (d : ℤ) * γ 0 1; (M : ℤ) * t, γ 1 1], by
      simp only [det_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one]
      have hd := γ.2; rw [det_fin_two, ht] at hd
      push_cast at hd; linarith⟩
    have hγ'_mem : γ' ∈ CongruenceSubgroup.Gamma0 M := by
      rw [CongruenceSubgroup.Gamma0_mem]
      change (((M : ℤ) * t : ℤ) : ZMod M) = 0
      simp
    have hconj : Bd * (γ : GL (Fin 2) ℝ) = (γ' : GL (Fin 2) ℝ) * Bd := by
      apply Units.ext
      apply mat2_ext <;>
        simp only [Units.val_mul, mul_apply, Fin.sum_univ_two, hBd_coe, coe_SL_apply] <;>
        simp only [γ', of_apply, cons_val_zero, cons_val_one]
      · ring
      · push_cast; ring
      · rw [ht]; push_cast; ring
      · ring
    rw [hg_slash, ModularForm.SL_smul_slash, ModularForm.SL_slash, ← SlashAction.slash_mul,
      hconj, SlashAction.slash_mul]
    have hh : (h : ℍ → ℂ) ∣[(12 : ℤ)] (γ' : GL (Fin 2) ℝ) = (h : ℍ → ℂ) :=
      h.slash_action_eq' _ ⟨γ', hγ'_mem, rfl⟩
    rw [hh]
  have : NeZero (49 : ℕ) := ⟨by norm_num⟩
  have : NeZero M := ⟨hM0.ne'⟩
  let gCF : CuspForm (Gamma0GL 49) 12 :=
    { toFun := g
      slash_action_eq' := fun x hx ↦ by rcases hx with ⟨γ, hγ, rfl⟩; exact hg_inv49 γ hγ
      holo' := by
        change MDiff g
        rw [hg_slash]
        exact MDifferentiable.const_smul _ (h.holo'.slash 12 Bd)
      zero_at_cusps' := fun hc ↦ by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hg_slash, ModularForm.SL_smul_slash, ModularForm.SL_slash, ← SlashAction.slash_mul]
        let A : FixedDetMatrix (Fin 2) ℤ (d : ℤ) :=
          ⟨!![(d : ℤ) * γ 0 0, (d : ℤ) * γ 0 1; γ 1 0, γ 1 1], by
            simp only [det_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one]
            have hdet := γ.2; rw [det_fin_two] at hdet; linear_combination (d : ℤ) * hdet⟩
        obtain ⟨u, hu⟩ := fixedDet_reduce_exists_SL2 A
        set R := FixedDetMatrices.reduce A
        have hR : R ∈ FixedDetMatrices.reps (d : ℤ) :=
          FixedDetMatrices.reduce_mem_reps (Int.natCast_ne_zero.mpr hd0.ne') A
        have hBdγ : Bd * (γ : GL (Fin 2) ℝ) =
            ((u⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) *
              fixedDetToGL (Int.natCast_ne_zero.mpr hd0.ne') R := by
          have hAeq : fixedDetToGL (Int.natCast_ne_zero.mpr hd0.ne') A =
              Bd * (γ : GL (Fin 2) ℝ) := by
            apply Units.ext
            rw [fixedDetToGL_coe]
            apply mat2_ext <;>
              simp only [Units.val_mul, mul_apply, Fin.sum_univ_two, hBd_coe,
                coe_SL_apply, Matrix.map_apply, A, of_apply, cons_val_zero, cons_val_one] <;>
              push_cast <;> ring
          rw [← hAeq, hu, fixedDetToGL_smul, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel,
            map_one, map_one, one_mul]
        rw [hBdγ, SlashAction.slash_mul]
        have hcusp : IsCusp (((u⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) • OnePoint.infty)
            (Gamma0GL M) := by
          rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff']
          exact ⟨u⁻¹, rfl⟩
        have hz_u : IsZeroAtImInfty ((h : ℍ → ℂ) ∣[(12 : ℤ)] ((u⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ)) :=
          h.zero_at_cusps' hcusp _ rfl
        rcases hR with ⟨hR10, hR00, _, _⟩
        have hRdet : R.1 0 0 * R.1 1 1 = (d : ℤ) := by
          have := R.2; rw [det_fin_two, hR10] at this; linarith
        have hR11 : 0 < R.1 1 1 := by nlinarith
        have hpos : 0 < (R.1 0 0 : ℝ) / (R.1 1 1 : ℝ) := by positivity
        have hdZ : ((d : ℤ) : ℝ) = (d : ℝ) := Int.cast_natCast d
        have htend : Tendsto (fun τ : ℍ ↦ fixedDetToGL (Int.natCast_ne_zero.mpr hd0.ne') R • τ)
            atImInfty atImInfty := by
          rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
          have him : ∀ τ : ℍ, (fixedDetToGL (Int.natCast_ne_zero.mpr hd0.ne') R • τ).im =
              ((R.1 0 0 : ℝ) / (R.1 1 1 : ℝ)) * τ.im := fun τ ↦ by
            rw [UpperHalfPlane.im_smul_eq_div_normSq, fixedDetToGL_det, hdZ, UpperHalfPlane.denom,
              fixedDetToGL_coe]
            simp only [Matrix.map_apply, hR10, Int.cast_zero, Complex.ofReal_zero, zero_mul,
              zero_add, Complex.ofReal_intCast, Complex.normSq_intCast]
            have hdetR : (d : ℝ) = (R.1 0 0 : ℝ) * (R.1 1 1 : ℝ) := by exact_mod_cast hRdet.symm
            rw [abs_of_pos (by exact_mod_cast hd0 : (0 : ℝ) < d), hdetR]
            have h11R : (R.1 1 1 : ℝ) ≠ 0 := by exact_mod_cast hR11.ne'
            field_simp [h11R]
          simp only [Function.comp_def, him]
          exact (Filter.tendsto_id.const_mul_atTop hpos).comp Filter.tendsto_comap
        have hform : ∀ τ : ℍ,
            (((d : ℂ) ^ 11)⁻¹ •
              (((h : ℍ → ℂ) ∣[(12 : ℤ)] ((u⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ)) ∣[(12 : ℤ)]
                fixedDetToGL (Int.natCast_ne_zero.mpr hd0.ne') R)) τ =
            (((d : ℂ) ^ 11)⁻¹ * ((d : ℂ) ^ (11 : ℤ) * ((R.1 1 1 : ℂ)) ^ (-12 : ℤ))) *
              ((h : ℍ → ℂ) ∣[(12 : ℤ)] ((u⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ))
                (fixedDetToGL (Int.natCast_ne_zero.mpr hd0.ne') R • τ) := fun τ ↦ by
          rw [Pi.smul_apply, smul_eq_mul, ModularForm.slash_apply, UpperHalfPlane.σ,
            fixedDetToGL_det, hdZ, if_pos (by exact_mod_cast hd0 : (0 : ℝ) < d),
            abs_of_pos (by exact_mod_cast hd0 : (0 : ℝ) < d), UpperHalfPlane.denom,
            fixedDetToGL_coe]
          simp only [Matrix.map_apply, hR10, Int.cast_zero, Complex.ofReal_zero, zero_mul,
            zero_add, Complex.ofReal_intCast, Complex.ofReal_natCast,
            ContinuousAlgEquiv.refl_apply]
          norm_num; ring
        rw [IsZeroAtImInfty, Filter.ZeroAtFilter]
        have hcomp := (hz_u.comp htend).const_mul
          (((d : ℂ) ^ 11)⁻¹ * ((d : ℂ) ^ (11 : ℤ) * ((R.1 1 1 : ℂ)) ^ (-12 : ℤ)))
        rw [funext hform]
        simpa using hcomp }
  have hana0 : AnalyticAt ℂ (cuspFunction 1 g) 0 := by
    have h1 : IsWidthOneCusp 49 (1 : SL(2, ℤ)) := by
      rw [IsWidthOneCusp, CongruenceSubgroup.Gamma0_mem, one_mul, inv_one, mul_one]
      simp [ModularGroup.T]
    have ha := analyticAt_cuspFunction_of_widthOne gCF h1
    rw [SlashAction.slash_one] at ha
    exact ha
  have hana1 : AnalyticAt ℂ (cuspFunction 1 (g ∣[(12 : ℤ)] γ₁)) 0 :=
    analyticAt_cuspFunction_of_widthOne gCF γ₁_isWidthOneCusp
  have hana2 : AnalyticAt ℂ (cuspFunction 1 (g ∣[(12 : ℤ)] γ₂)) 0 :=
    analyticAt_cuspFunction_of_widthOne gCF γ₂_isWidthOneCusp
  refine ⟨hana0, hana1, hana2, ?_⟩
  have hMd_cases : d = 1 ∨ d = 7 ∨ (M = 1 ∧ d = 49) := by
    have hM_dvd : M ∣ 49 := dvd_trans (dvd_mul_right M d) hMd
    have hd_dvd : d ∣ 49 := dvd_trans (dvd_mul_left d M) hMd
    have hM_eq : M = 1 ∨ M = 7 := by
      have : M ∈ Nat.divisors 49 := Nat.mem_divisors.mpr ⟨hM_dvd, by norm_num⟩
      have h49 : Nat.divisors 49 = {1, 7, 49} := by decide
      rw [h49] at this; simp at this; omega
    have hd_eq : d = 1 ∨ d = 7 ∨ d = 49 := by
      have : d ∈ Nat.divisors 49 := Nat.mem_divisors.mpr ⟨hd_dvd, by norm_num⟩
      have h49 : Nat.divisors 49 = {1, 7, 49} := by decide
      rw [h49] at this; simp at this; exact this
    rcases hd_eq with rfl | rfl | rfl
    · left; rfl
    · right; left; rfl
    · right; right
      rcases hM_eq with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exfalso; have := Nat.le_of_dvd (by norm_num) hMd; omega
  rcases hMd_cases with rfl | hd7_or_49
  · have hM_dvd7 : M ∣ 7 := by
      have hM_dvd : M ∣ 49 := by simpa using hMd
      have : M ∈ Nat.divisors 49 := Nat.mem_divisors.mpr ⟨hM_dvd, by norm_num⟩
      have h49 : Nat.divisors 49 = {1, 7, 49} := by decide
      rw [h49] at this; simp at this
      rcases this with rfl | rfl | rfl <;> omega
    have hgh_eq : g = (h : ℍ → ℂ) := by
      ext τ; exact hgh τ τ (by simp)
    have hγ₁M : γ₁ ∈ CongruenceSubgroup.Gamma0 M := by
      rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.ofNat_dvd.mpr (by simpa [γ₁] using hM_dvd7)
    have hγ₂M : γ₂ ∈ CongruenceSubgroup.Gamma0 M := by
      rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.ofNat_dvd.mpr (by simpa [γ₂] using dvd_trans hM_dvd7 (by norm_num : 7 ∣ 14))
    have hg1 : g ∣[(12 : ℤ)] γ₁ = g := by
      rw [hgh_eq]; exact h.slash_action_eq' _ ⟨γ₁, hγ₁M, rfl⟩
    have hg2 : g ∣[(12 : ℤ)] γ₂ = g := by
      rw [hgh_eq]; exact h.slash_action_eq' _ ⟨γ₂, hγ₂M, rfl⟩
    rw [hg1, hg2, sub_self, mul_zero]
  · have h7d : 7 ∣ d := by rcases hd7_or_49 with rfl | ⟨_, rfl⟩ <;> norm_num
    have hg_shift7 : g ∣[(12 : ℤ)] shiftGL (1 / 7) = g := by
      rcases h7d with ⟨q, hq⟩
      ext τ
      rw [shiftGL_slash_apply]
      let τ1 : ℍ := ⟨(τ : ℂ) + ((1 / 7 : ℝ) : ℂ), by simp [τ.im_pos]⟩
      let τ2 : ℍ := ⟨(d : ℂ) * (τ : ℂ), by
        have : ((d : ℂ) * (τ : ℂ)).im = (d : ℝ) * τ.im := by
          rw [← Complex.ofReal_natCast, Complex.mul_im]; simp
        rw [this]; positivity⟩
      let τ3 : ℍ := ⟨(d : ℂ) * (τ1 : ℂ), by
        have : ((d : ℂ) * (τ1 : ℂ)).im = (d : ℝ) * τ1.im := by
          rw [← Complex.ofReal_natCast, Complex.mul_im]; simp
        rw [this]; positivity⟩
      rw [hgh τ1 τ3 rfl, hgh τ τ2 rfl]
      have hTq_mem : ModularGroup.T ^ (q : ℤ) ∈ CongruenceSubgroup.Gamma0 M := by
        rw [CongruenceSubgroup.Gamma0_mem, ModularGroup.coe_T_zpow]; simp
      have hTq_fun : (h : ℍ → ℂ) ∣[(12 : ℤ)] (ModularGroup.T ^ (q : ℤ)) = (h : ℍ → ℂ) :=
        h.slash_action_eq' _ ⟨ModularGroup.T ^ (q : ℤ), hTq_mem, rfl⟩
      have hTq := congrFun hTq_fun τ2
      rw [ModularForm.SL_slash_apply, UpperHalfPlane.denom] at hTq
      have hTcoe : (((ModularGroup.T ^ (q : ℤ) : SL(2, ℤ)) : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) = !![1, (q : ℝ); 0, 1] := by
        apply mat2_ext <;> rw [coe_SL_apply, ModularGroup.coe_T_zpow] <;> simp
      rw [hTcoe] at hTq
      simp only [of_apply, cons_val', cons_val_zero, cons_val_one, Complex.ofReal_zero, zero_mul,
        Complex.ofReal_one, zero_add, _root_.one_zpow, mul_one] at hTq
      have hτ3_eq : τ3 = (ModularGroup.T ^ (q : ℤ)) • τ2 := by
        apply UpperHalfPlane.ext
        rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd]
        simp only [τ3, τ2, τ1, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
          Complex.ofReal_natCast, Int.cast_natCast, hq, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [hτ3_eq, hTq]
    have hg_coeff1 : (qExpansion 1 g).coeff 1 = 0 := by
      have hper :=
        SlashInvariantFormClass.periodic_comp_ofComplex gCF one_mem_strictPeriods_Gamma0_49
      have hcusp0 : IsCusp OnePoint.infty (Gamma0GL 49) := by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff']
        exact ⟨1, by simp⟩
      have hbdd : IsBoundedAtImInfty g := by
        have hz := gCF.zero_at_cusps' hcusp0 1 (by simp)
        simpa [gCF] using hz.isBoundedAtImInfty
      have hsh := qExpansion_coeff_one_shift (1 / 7 : ℝ) hper gCF.holo' hbdd
      change (qExpansion 1 (g ∣[(12 : ℤ)] shiftGL (1 / 7))).coeff 1 =
        Complex.exp (2 * Real.pi * Complex.I * ((1 / 7 : ℝ) : ℂ)) * (qExpansion 1 g).coeff 1 at hsh
      rw [hg_shift7] at hsh
      have hexp : Complex.exp (2 * Real.pi * Complex.I * ((1 / 7 : ℝ) : ℂ)) = ζ₇ := by
        dsimp only [ζ₇]; congr 1; push_cast; ring
      rw [hexp] at hsh
      have hsub : (ζ₇ - 1) * (qExpansion 1 g).coeff 1 = 0 := by linear_combination -hsh
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ζ₇_ne_one)
    have hg_rel : g ∣[(12 : ℤ)] γ₂ = (g ∣[(12 : ℤ)] γ₁) ∣[(12 : ℤ)] shiftGL (-(4 : ℝ) / 7) := by
      have hL : g ∣[(12 : ℤ)] γ₂ =
          ((d : ℂ) ^ 11)⁻¹ • ((h : ℍ → ℂ) ∣[(12 : ℤ)] (Bd * (γ₂ : GL (Fin 2) ℝ))) := by
        rw [hg_slash, ModularForm.SL_smul_slash, ModularForm.SL_slash, ← SlashAction.slash_mul]
      have hR : (g ∣[(12 : ℤ)] γ₁) ∣[(12 : ℤ)] shiftGL (-(4 : ℝ) / 7) =
          ((d : ℂ) ^ 11)⁻¹ •
            ((h : ℍ → ℂ) ∣[(12 : ℤ)] (Bd * (γ₁ : GL (Fin 2) ℝ) * shiftGL (-(4 : ℝ) / 7))) := by
        rw [hg_slash, ModularForm.SL_smul_slash, ModularForm.SL_slash, ← SlashAction.slash_mul,
          ModularForm.smul_slash, UpperHalfPlane.σ, shiftGL_det, if_pos one_pos,
          ContinuousAlgEquiv.refl_apply, ← SlashAction.slash_mul]
      rw [hL, hR]
      congr 1
      rcases hd7_or_49 with rfl | ⟨rfl, rfl⟩
      · let u : SL(2, ℤ) := ⟨!![-3, 4; -7, 9], by norm_num [det_fin_two]⟩
        have hM_dvd7 : M ∣ 7 := by
          have : M * 7 ∣ 7 * 7 := hMd
          exact (Nat.mul_dvd_mul_iff_right (by norm_num : 0 < 7)).mp this
        have hu_mem : u ∈ CongruenceSubgroup.Gamma0 M := by
          rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
          have : (M : ℤ) ∣ 7 := Int.ofNat_dvd.mpr hM_dvd7
          simpa [u] using dvd_neg.mpr this
        have hmat : Bd * (γ₂ : GL (Fin 2) ℝ) =
            (u : GL (Fin 2) ℝ) * (Bd * (γ₁ : GL (Fin 2) ℝ) * shiftGL (-(4 : ℝ) / 7)) := by
          apply Units.ext
          apply mat2_ext <;>
            simp only [Units.val_mul, mul_apply, Fin.sum_univ_two, hBd_coe, shiftGL_coe,
              coe_SL_apply] <;>
            simp only [γ₁, γ₂, u, of_apply, cons_val_zero, cons_val_one] <;> norm_num
        rw [hmat, SlashAction.slash_mul]
        have hh : (h : ℍ → ℂ) ∣[(12 : ℤ)] (u : GL (Fin 2) ℝ) = (h : ℍ → ℂ) :=
          h.slash_action_eq' _ ⟨u, hu_mem, rfl⟩
        rw [hh]
      · let u : SL(2, ℤ) := ⟨!![-3, 28; -1, 9], by norm_num [det_fin_two]⟩
        have hu_mem : u ∈ CongruenceSubgroup.Gamma0 1 := by
          rw [CongruenceSubgroup.Gamma0_mem]
          exact Subsingleton.elim _ _
        have hmat : Bd * (γ₂ : GL (Fin 2) ℝ) =
            (u : GL (Fin 2) ℝ) * (Bd * (γ₁ : GL (Fin 2) ℝ) * shiftGL (-(4 : ℝ) / 7)) := by
          apply Units.ext
          apply mat2_ext <;>
            simp only [Units.val_mul, mul_apply, Fin.sum_univ_two, hBd_coe, shiftGL_coe,
              coe_SL_apply] <;>
            simp only [γ₁, γ₂, u, of_apply, cons_val_zero, cons_val_one] <;> norm_num
        rw [hmat, SlashAction.slash_mul]
        have hh : (h : ℍ → ℂ) ∣[(12 : ℤ)] (u : GL (Fin 2) ℝ) = (h : ℍ → ℂ) :=
          h.slash_action_eq' _ ⟨u, hu_mem, rfl⟩
        rw [hh]
    rw [hg_coeff1, sub_zero, sub_zero, hg_rel]
    have hT1 : (g ∣[(12 : ℤ)] γ₁) ∣[(12 : ℤ)] ModularGroup.T = g ∣[(12 : ℤ)] γ₁ := by
      have hconj : γ₁ * ModularGroup.T = (γ₁ * ModularGroup.T * γ₁⁻¹) * γ₁ := by
        simp only [mul_assoc, inv_mul_cancel, mul_one]
      rw [← SlashAction.slash_mul, hconj, SlashAction.slash_mul, hg_inv49 _ γ₁_isWidthOneCusp]
    have hper1 := periodic_one_of_slash_T hT1
    have hhol1 : MDiff (g ∣[(12 : ℤ)] γ₁) := gCF.holo'.slash 12 _
    have hbdd1 : IsBoundedAtImInfty (g ∣[(12 : ℤ)] γ₁) := by
      have hcusp : IsCusp ((γ₁ : GL (Fin 2) ℝ) • OnePoint.infty) (Gamma0GL 49) := by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff']
        exact ⟨γ₁, rfl⟩
      exact (gCF.zero_at_cusps' hcusp _ rfl).isBoundedAtImInfty
    rw [qExpansion_coeff_one_shift (-(4 : ℝ) / 7) hper1 hhol1 hbdd1]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((-(4 : ℝ) / 7 : ℝ) : ℂ)) = ζ₇ ^ 3 := by
      have h1 : Complex.exp (2 * Real.pi * Complex.I * ((-(4 : ℝ) / 7 : ℝ) : ℂ)) * ζ₇ ^ 4 = 1 := by
        dsimp only [ζ₇]
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        have : 2 * ↑Real.pi * Complex.I * (((-(4 : ℝ) / 7 : ℝ) : ℂ)) +
            ((4 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 7) = 0 := by push_cast; ring
        rw [this, Complex.exp_zero]
      have h2 : ζ₇ ^ 3 * ζ₇ ^ 4 = 1 := by rw [← pow_add]; exact ζ₇_pow_seven
      have hne : ζ₇ ^ 4 ≠ 0 := pow_ne_zero 4 (Complex.exp_ne_zero _)
      exact mul_right_cancel₀ hne (h1.trans h2.symm)
    rw [hexp]

private lemma f₇_not_oldform : ¬ IsOldform 49 12 f₇ := by
  intro hold
  let P : Submodule ℂ (ℍ → ℂ) :=
    { carrier := { g : ℍ → ℂ |
        AnalyticAt ℂ (cuspFunction 1 g) 0 ∧
        AnalyticAt ℂ (cuspFunction 1 (g ∣[(12 : ℤ)] γ₁)) 0 ∧
        AnalyticAt ℂ (cuspFunction 1 (g ∣[(12 : ℤ)] γ₂)) 0 ∧
        (qExpansion 1 (g ∣[(12 : ℤ)] γ₂)).coeff 1 - (qExpansion 1 g).coeff 1 =
          ζ₇ ^ 3 * ((qExpansion 1 (g ∣[(12 : ℤ)] γ₁)).coeff 1 - (qExpansion 1 g).coeff 1) }
      zero_mem' := by
        have h0 : cuspFunction 1 (0 : ℍ → ℂ) = 0 := by
          ext q
          by_cases hq : q = 0
          · subst hq
            have hlim : limUnder (𝓝[≠] (0 : ℂ)) (fun _ : ℂ ↦ (0 : ℂ)) = 0 :=
              (tendsto_const_nhds.mono_left nhdsWithin_le_nhds).limUnder_eq
            rw [cuspFunction, Periodic.cuspFunction, Function.update_self]
            exact hlim
          · simp [cuspFunction, Periodic.cuspFunction_eq_of_nonzero 1 _ hq]
        have ha0 : AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 := by
          rw [h0]; exact analyticAt_const
        simp [ha0, qExpansion_zero]
      add_mem' := by
        rintro a b ⟨ha0, ha1, ha2, haeq⟩ ⟨hb0, hb1, hb2, hbeq⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [UpperHalfPlane.cuspFunction_add ha0.continuousAt hb0.continuousAt]; exact ha0.add hb0
        · rw [SlashAction.add_slash,
            UpperHalfPlane.cuspFunction_add ha1.continuousAt hb1.continuousAt]
          exact ha1.add hb1
        · rw [SlashAction.add_slash,
            UpperHalfPlane.cuspFunction_add ha2.continuousAt hb2.continuousAt]
          exact ha2.add hb2
        · rw [SlashAction.add_slash, SlashAction.add_slash,
            UpperHalfPlane.qExpansion_add ha0 hb0,
            UpperHalfPlane.qExpansion_add ha1 hb1,
            UpperHalfPlane.qExpansion_add ha2 hb2]
          simp only [map_add]
          linear_combination haeq + hbeq
      smul_mem' := by
        rintro c a ⟨ha0, ha1, ha2, haeq⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [UpperHalfPlane.cuspFunction_smul ha0.continuousAt]; exact analyticAt_const.mul ha0
        · rw [ModularForm.SL_smul_slash, UpperHalfPlane.cuspFunction_smul ha1.continuousAt]
          exact analyticAt_const.mul ha1
        · rw [ModularForm.SL_smul_slash, UpperHalfPlane.cuspFunction_smul ha2.continuousAt]
          exact analyticAt_const.mul ha2
        · rw [ModularForm.SL_smul_slash, ModularForm.SL_smul_slash,
            UpperHalfPlane.qExpansion_smul ha0,
            UpperHalfPlane.qExpansion_smul ha1,
            UpperHalfPlane.qExpansion_smul ha2]
          simp only [PowerSeries.coeff_smul, smul_eq_mul]
          linear_combination c * haeq }
  have hmem : (f₇ : ℍ → ℂ) ∈ P :=
    Submodule.span_le.mpr (fun g hg ↦ oldform_functional_zero_on_gen g hg) hold
  have heq := hmem.2.2.2
  rw [f₇_slash_γ₁_coeff_one, f₇_slash_γ₂_coeff_one, f₇_qExpansion_coeff 1,
    ModularForm.discriminant_qExpansion_coeff_one] at heq
  have hchi1 : chi7 ((1 : ℕ) : ℤ) = 1 := by simp [chi7, chi7Int]
  rw [hchi1, mul_one] at heq
  have hmul : ζ₇ ^ 4 * (S2_1 - G7) = S1_1 - G7 := by
    have hG := G7_ne_zero
    have h7 := ζ₇_pow_seven
    have h := congrArg (fun x ↦ G7 * ζ₇ ^ 4 * x) heq
    have hL : G7 * ζ₇ ^ 4 * (G7⁻¹ * S2_1 - 1) = ζ₇ ^ 4 * (S2_1 - G7) := by field_simp [hG]
    have hR : G7 * ζ₇ ^ 4 * (ζ₇ ^ 3 * (G7⁻¹ * S1_1 - 1)) = S1_1 - G7 := by
      have : ζ₇ ^ 4 * ζ₇ ^ 3 = 1 := by rw [← pow_add]; exact h7
      calc G7 * ζ₇ ^ 4 * (ζ₇ ^ 3 * (G7⁻¹ * S1_1 - 1))
          = (ζ₇ ^ 4 * ζ₇ ^ 3) * (G7 * (G7⁻¹ * S1_1 - 1)) := by ring
        _ = 1 * (S1_1 - G7) := by rw [this]; field_simp [hG]
        _ = S1_1 - G7 := one_mul _
    rw [hL, hR] at h
    exact h
  have hdiff : 4 * (ζ₇ ^ 2 - ζ₇ ^ 5) = 0 := by
    have hs := ζ₇_sum_zero
    dsimp only [S1_1, S2_1] at hmul
    rw [G7_eq_expanded] at hmul
    linear_combination hmul - (2 * ζ₇ ^ 4 - 3 * ζ₇ ^ 2 + ζ₇) * hs
  have h25 : ζ₇ ^ 2 = ζ₇ ^ 5 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (by norm_num))
  have h3 : ζ₇ ^ 3 = 1 := by
    have hne : ζ₇ ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.exp_ne_zero _)
    apply mul_left_cancel₀ hne
    rw [← pow_add, mul_one, h25.symm]
  exact absurd (ζ₇_isPrimitiveRoot.dvd_of_pow_eq_one 3 h3) (by norm_num)

private lemma f₇_isNewform : IsNewform 49 12 f₇ :=
  ⟨f₇_isNormalizedHeckeEigenform, f₇_not_oldform⟩

/-! ### Section 7: Algebraic non-integrality of `a₂(g) / a₁(g)` via `Tr_{ℚ(ζ₇)/ℚ}` -/

private noncomputable abbrev Φ₇ : Polynomial ℚ := Polynomial.cyclotomic 7 ℚ

private lemma Φ₇_eq :
    Φ₇ = 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 +
      Polynomial.X ^ 4 + Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  change Polynomial.cyclotomic 7 ℚ = _
  rw [Polynomial.cyclotomic_prime ℚ 7]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one]

private instance : Fact (Irreducible Φ₇) :=
  ⟨Polynomial.cyclotomic.irreducible_rat (by norm_num)⟩

private abbrev K₇ := AdjoinRoot Φ₇
private noncomputable abbrev r₇ : K₇ := AdjoinRoot.root Φ₇

private lemma r₇_sum_zero :
    1 + r₇ + r₇ ^ 2 + r₇ ^ 3 + r₇ ^ 4 + r₇ ^ 5 + r₇ ^ 6 = 0 := by
  have h0 : Φ₇.eval₂ (AdjoinRoot.of Φ₇) r₇ = 0 := AdjoinRoot.eval₂_root Φ₇
  rw [congrArg (Polynomial.eval₂ (AdjoinRoot.of Φ₇) r₇) Φ₇_eq] at h0
  simpa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one] using h0

private lemma r₇_pow_seven : r₇ ^ 7 = 1 := by
  have hs := r₇_sum_zero
  linear_combination (r₇ - 1) * hs

private noncomputable def embedK₇ : K₇ →ₐ[ℚ] ℂ :=
  AdjoinRoot.liftAlgHom Φ₇ (Algebra.ofId ℚ ℂ) ζ₇ (by
    rw [congrArg (Polynomial.eval₂ (Algebra.ofId ℚ ℂ) ζ₇) Φ₇_eq]
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one] using ζ₇_sum_zero)

private lemma embedK₇_root : embedK₇ r₇ = ζ₇ :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private lemma r₇_aut_exists (k : ℕ) (hk : 1 ≤ k) (hk6 : k ≤ 6) :
    ∃ σ : K₇ ≃ₐ[ℚ] K₇, σ r₇ = r₇ ^ k := by
  have hpow : (r₇ ^ k) ^ 7 = 1 := by rw [← pow_mul, mul_comm, pow_mul, r₇_pow_seven, one_pow]
  have hne : r₇ ^ k ≠ 1 := by
    intro h1
    have hC := congrArg embedK₇ h1
    rw [map_pow, map_one, embedK₇_root] at hC
    have hdvd := ζ₇_isPrimitiveRoot.dvd_of_pow_eq_one k hC
    omega
  have hsum : 1 + r₇ ^ k + (r₇ ^ k) ^ 2 + (r₇ ^ k) ^ 3 + (r₇ ^ k) ^ 4 +
      (r₇ ^ k) ^ 5 + (r₇ ^ k) ^ 6 = 0 := by
    have hmul : (1 + r₇ ^ k + (r₇ ^ k) ^ 2 + (r₇ ^ k) ^ 3 + (r₇ ^ k) ^ 4 +
        (r₇ ^ k) ^ 5 + (r₇ ^ k) ^ 6) * (r₇ ^ k - 1) = 0 := by
      linear_combination hpow
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)
  let f : K₇ →ₐ[ℚ] K₇ :=
    AdjoinRoot.liftAlgHom Φ₇ (Algebra.ofId ℚ K₇) (r₇ ^ k) (by
      rw [congrArg (Polynomial.eval₂ (Algebra.ofId ℚ K₇) (r₇ ^ k)) Φ₇_eq]
      simpa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one] using hsum)
  have hf_root : f r₇ = r₇ ^ k := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hfin : FiniteDimensional ℚ K₇ :=
    (AdjoinRoot.powerBasis (Polynomial.cyclotomic_ne_zero 7 ℚ)).finite
  have hbij : Function.Bijective f.toLinearMap :=
    ⟨f.injective, LinearMap.injective_iff_surjective.mp f.injective⟩
  exact ⟨AlgEquiv.ofBijective f hbij, hf_root⟩

private lemma trace_r₇_one : Algebra.trace ℚ K₇ 1 = 6 := by
  let hpb := AdjoinRoot.powerBasis (Polynomial.cyclotomic_ne_zero 7 ℚ)
  have hdeg : Φ₇.natDegree = 6 := by
    change (Polynomial.cyclotomic 7 ℚ).natDegree = 6
    rw [Polynomial.natDegree_cyclotomic 7 ℚ]
    decide
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace ℚ hpb.basis]
  simp only [map_one, LinearMap.toMatrix_one, Matrix.trace_one, Fintype.card_fin]
  have hdim : hpb.dim = 6 := hdeg
  rw [hdim]; norm_num

private lemma trace_r₇_pow (k : ℕ) (hk : 1 ≤ k) (hk6 : k ≤ 6) :
    Algebra.trace ℚ K₇ (r₇ ^ k) = -1 := by
  have hsame : ∀ j : ℕ, 1 ≤ j → j ≤ 6 → Algebra.trace ℚ K₇ (r₇ ^ j) = Algebra.trace ℚ K₇ r₇ := by
    intro j hj1 hj6
    obtain ⟨σ, hσ⟩ := r₇_aut_exists j hj1 hj6
    rw [← hσ, Algebra.trace_eq_of_algEquiv]
  have hsum : Algebra.trace ℚ K₇ (1 + r₇ + r₇ ^ 2 + r₇ ^ 3 + r₇ ^ 4 + r₇ ^ 5 + r₇ ^ 6) = 0 := by
    rw [r₇_sum_zero, map_zero]
  simp only [map_add] at hsum
  rw [trace_r₇_one, hsame 2 (by omega) (by omega), hsame 3 (by omega) (by omega),
    hsame 4 (by omega) (by omega), hsame 5 (by omega) (by omega),
    hsame 6 (by omega) (by omega)] at hsum
  rw [hsame k hk hk6]
  linarith

private noncomputable def s1K : K₇ := 1 + r₇ + 2 * r₇ ^ 3 + 2 * r₇ ^ 4 + 2 * r₇ ^ 5
private noncomputable def invS1K : K₇ :=
  (-3 / 13 : ℚ) • r₇ + (2 / 13 : ℚ) • r₇ ^ 2 + (1 / 13 : ℚ) • r₇ ^ 3 +
    (2 / 13 : ℚ) • r₇ ^ 4 + (-3 / 13 : ℚ) • r₇ ^ 5
private noncomputable def s2K : K₇ := -1 - r₇ ^ 2 - 2 * r₇ ^ 4 - 2 * r₇ ^ 5
private noncomputable def alphaK : K₇ :=
  (72 / 13 : ℚ) • (1 : K₇) + (72 / 13 : ℚ) • r₇ + (-192 / 13 : ℚ) • r₇ ^ 3 +
    (96 / 13 : ℚ) • r₇ ^ 4 + (-192 / 13 : ℚ) • r₇ ^ 5

private lemma s1K_mul_invS1K : s1K * invS1K = 1 := by
  dsimp only [s1K, invS1K]
  simp only [Algebra.smul_def, map_div₀, map_neg, map_ofNat, map_one]
  have hs := r₇_sum_zero
  linear_combination
    ((-6 / 13 : K₇) * r₇ ^ 4 + (4 / 13 : K₇) * r₇ ^ 3 +
      (2 / 13 : K₇) * r₇ ^ 2 + (10 / 13 : K₇) * r₇ - 1) * hs

private lemma alphaK_mul_s1K : alphaK * s1K = (-24 : K₇) * s2K := by
  dsimp only [alphaK, s1K, s2K]
  simp only [Algebra.smul_def, map_div₀, map_neg, map_ofNat]
  have hs := r₇_sum_zero
  linear_combination
    ((-384 / 13 : K₇) * r₇ ^ 4 + (192 / 13 : K₇) * r₇ ^ 3 -
      (384 / 13 : K₇) * r₇ ^ 2 + (384 / 13 : K₇) * r₇ - (240 / 13 : K₇)) * hs

private lemma embedK₇_s1K : embedK₇ s1K = S1_1 := by
  dsimp only [s1K, S1_1]
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, embedK₇_root]
  linear_combination ζ₇_sum_zero

private lemma embedK₇_s2K : embedK₇ s2K = S1_2 := by
  dsimp only [s2K, S1_2]
  simp only [map_sub, map_neg, map_mul, map_pow, map_one, map_ofNat, embedK₇_root]
  linear_combination -ζ₇_sum_zero

private lemma S1_1_ne_zero : S1_1 ≠ 0 := by
  intro h
  have h1 := congrArg embedK₇ s1K_mul_invS1K
  rw [map_mul, map_one, embedK₇_s1K, h, zero_mul] at h1
  exact zero_ne_one h1

private lemma trace_alphaK : Algebra.trace ℚ K₇ alphaK = 648 / 13 := by
  dsimp only [alphaK]
  simp only [map_add, map_smul, smul_eq_mul]
  have hr1 : Algebra.trace ℚ K₇ r₇ = -1 := by simpa using trace_r₇_pow 1 (by omega) (by omega)
  rw [trace_r₇_one, hr1,
    trace_r₇_pow 3 (by omega) (by omega), trace_r₇_pow 4 (by omega) (by omega),
    trace_r₇_pow 5 (by omega) (by omega)]
  norm_num

private lemma not_isIntegral_alphaK_embed : ¬ IsIntegral ℤ (embedK₇ alphaK) := by
  intro hint
  have hK : IsIntegral ℤ alphaK := by
    let φZ : K₇ →ₐ[ℤ] ℂ := embedK₇.restrictScalars ℤ
    have hinj : Function.Injective φZ := embedK₇.injective
    exact (isIntegral_algHom_iff φZ hinj).mp hint
  have hfin : FiniteDimensional ℚ K₇ :=
    (AdjoinRoot.powerBasis (Polynomial.cyclotomic_ne_zero 7 ℚ)).finite
  have htr : IsIntegral ℤ (Algebra.trace ℚ K₇ alphaK) := Algebra.isIntegral_trace hK
  rw [trace_alphaK] at htr
  rw [IsIntegrallyClosed.isIntegral_iff] at htr
  rcases htr with ⟨z, hz⟩
  have hZ : 13 * z = 648 := by
    have : (13 * z : ℚ) = 648 := by
      have hz' : (z : ℚ) = 648 / 13 := hz
      linarith
    exact_mod_cast this
  omega

private theorem disproof_main :
    ¬ (∀ (N k : ℕ), 0 < N → 2 ≤ k → Even k →
      ∀ (f : CuspForm (Gamma0GL N) (k : ℤ)), IsNewform N k f →
      ∀ (α : SL(2, ℤ)), IsWidthOneCusp N α →
      let g : UpperHalfPlane → ℂ := (f : UpperHalfPlane → ℂ) ∣[(k : ℤ)] α
      (UpperHalfPlane.qExpansion 1 g).coeff 1 ≠ 0 →
      ∀ n : ℕ, IsIntegral ℤ ((UpperHalfPlane.qExpansion 1 g).coeff n /
        (UpperHalfPlane.qExpansion 1 g).coeff 1)) := by
  intro hmain
  have hspec := hmain 49 12 (by norm_num) (by norm_num) ⟨6, rfl⟩
    f₇ f₇_isNewform γ₁ γ₁_isWidthOneCusp
  have ha1 : (qExpansion 1 ((f₇ : ℍ → ℂ) ∣[(12 : ℤ)] γ₁)).coeff 1 ≠ 0 := by
    rw [f₇_slash_γ₁_coeff_one]
    exact mul_ne_zero (inv_ne_zero G7_ne_zero) S1_1_ne_zero
  have hint2 := hspec ha1 2
  simp only [Nat.cast_ofNat] at hint2
  have hratio : (qExpansion 1 ((f₇ : ℍ → ℂ) ∣[(12 : ℤ)] γ₁)).coeff 2 /
      (qExpansion 1 ((f₇ : ℍ → ℂ) ∣[(12 : ℤ)] γ₁)).coeff 1 = embedK₇ alphaK := by
    rw [f₇_slash_γ₁_coeff_two, f₇_slash_γ₁_coeff_one]
    have hmul := congrArg embedK₇ alphaK_mul_s1K
    simp only [map_mul, map_neg, map_ofNat, embedK₇_s1K, embedK₇_s2K] at hmul
    have hG := G7_ne_zero
    have hS := S1_1_ne_zero
    rw [div_eq_iff (mul_ne_zero (inv_ne_zero hG) hS)]
    linear_combination -G7⁻¹ * hmul
  rw [hratio] at hint2
  exact not_isIntegral_alphaK_embed hint2

end DisproofMO183072

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_183072.main) :=
  DisproofMO183072.disproof_main
