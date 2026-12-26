-- Credit: @longvvy
import OMAReductions.R_wp_hodge_conjecture_R3_H2_R2

namespace OMA.Proof_wp_hodge_conjecture_R3_H2_R2_H1

open OMA.S_wp_hodge_conjecture
open Filter MeasureTheory Set Topology
open scoped BigOperators RealInnerProductSpace

/-- Smoothness order `C^∞` in `WithTop ℕ∞`. -/
abbrev CInf : WithTop ℕ∞ := (⊤ : ℕ∞)

/-! ### Section 1A: The `k = 0` edge case -/

lemma not_offDiagonalTest_zero {n d : ℕ} {X : Set (HSpace n)}
    {ω : AmbientForm (HSpace n) (2 * 0)} : ¬ OffDiagonalTest X d 0 ω := by
  rintro ⟨_, a, b, hab, hne, _⟩
  omega

/-! ### Section 1B: Real Euclidean models for `HSpace n` and `HChartSpace d` -/

abbrev EuclIdx (n : ℕ) := Fin (n + 1) × Fin (n + 1) × Bool

abbrev EuclSpace (n : ℕ) := EuclideanSpace ℝ (EuclIdx n)

noncomputable def toEuclLinearEquiv (n : ℕ) : HSpace n ≃ₗ[ℝ] EuclSpace n where
  toFun x := (WithLp.equiv 2 (EuclIdx n → ℝ)).symm fun idx =>
    match idx with
    | (i, j, false) => (x (i, j)).re
    | (i, j, true) => (x (i, j)).im
  invFun y ij := ⟨y.ofLp (ij.1, ij.2, false), y.ofLp (ij.1, ij.2, true)⟩
  map_add' x₁ x₂ := by
    ext ⟨i, j, b⟩
    cases b <;> simp
  map_smul' c x := by
    ext ⟨i, j, b⟩
    cases b <;> simp
  left_inv x := by
    ext ij
    simp
  right_inv y := by
    ext ⟨i, j, b⟩
    cases b <;> simp

noncomputable def toEucl (n : ℕ) : HSpace n ≃L[ℝ] EuclSpace n :=
  (toEuclLinearEquiv n).toContinuousLinearEquiv

abbrev ChartEucl (d : ℕ) := EuclideanSpace ℝ (Fin d × Bool)

noncomputable def toChartEuclLinearEquiv (d : ℕ) : HChartSpace d ≃ₗ[ℝ] ChartEucl d where
  toFun z := (WithLp.equiv 2 (Fin d × Bool → ℝ)).symm fun idx =>
    match idx with
    | (i, false) => (z i).re
    | (i, true) => (z i).im
  invFun y i := ⟨y.ofLp (i, false), y.ofLp (i, true)⟩
  map_add' z₁ z₂ := by
    ext ⟨i, b⟩
    cases b <;> simp
  map_smul' c z := by
    ext ⟨i, b⟩
    cases b <;> simp
  left_inv z := by
    ext i
    simp
  right_inv y := by
    ext ⟨i, b⟩
    cases b <;> simp

noncomputable def toChartEucl (d : ℕ) : HChartSpace d ≃L[ℝ] ChartEucl d :=
  (toChartEuclLinearEquiv d).toContinuousLinearEquiv

/-! ### Section 1C: Properties of `projPt` and compactness of `ProjAlg` -/

lemma projPt_denom_pos {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := by
  have hex : ∃ j, z j ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  obtain ⟨j₀, hj₀⟩ := hex
  exact Finset.sum_pos' (fun j _ => sq_nonneg ‖z j‖)
    ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (norm_pos_iff.mpr hj₀)⟩

lemma projPt_denom_eq_ofReal {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), z j * star (z j)) = ((∑ j : Fin (n + 1), ‖z j‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

lemma projPt_denom_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  rw [projPt_denom_eq_ofReal]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (projPt_denom_pos hz))

lemma projPt_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (n + 1) → ℂ) :
    projPt (c • z) = projPt z := by
  ext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hcs : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  have hnum : c * z ij.1 * (star c * star (z ij.2)) = (c * star c) * (z ij.1 * star (z ij.2)) := by
    ring
  have hden : (∑ j : Fin (n + 1), c * z j * (star c * star (z j))) =
      (c * star c) * (∑ j : Fin (n + 1), z j * star (z j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hnum, hden, mul_div_mul_left _ _ hcs]

lemma contDiffOn_projPt (n : ℕ) :
    ContDiffOn ℝ CInf (projPt (n := n)) {z : Fin (n + 1) → ℂ | z ≠ 0} := by
  rw [contDiffOn_pi]
  intro ij
  have hproj : ∀ j : Fin (n + 1), ContDiff ℝ CInf (fun z : Fin (n + 1) → ℂ => z j) := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℂ) j).contDiff
  have hnum : ContDiff ℝ CInf (fun z : Fin (n + 1) → ℂ => z ij.1 * star (z ij.2)) :=
    (hproj ij.1).mul (Complex.conjCLE.contDiff.comp (hproj ij.2))
  have hden : ContDiff ℝ CInf (fun z : Fin (n + 1) → ℂ => ∑ j : Fin (n + 1), z j * star (z j)) :=
    ContDiff.sum fun j _ => (hproj j).mul (Complex.conjCLE.contDiff.comp (hproj j))
  have hdiv : (fun z : Fin (n + 1) → ℂ => projPt z ij) =
      fun z => (z ij.1 * star (z ij.2)) * (∑ j : Fin (n + 1), z j * star (z j))⁻¹ := by
    ext z; simp [projPt, div_eq_mul_inv]
  rw [hdiv]
  exact hnum.contDiffOn.mul (hden.contDiffOn.inv fun z hz => projPt_denom_ne_zero hz)

lemma mvPolynomial_eval_smul_of_isHomogeneous {n e : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℂ} (hf : f.IsHomogeneous e) (c : ℂ) (z : Fin (n + 1) → ℂ) :
    MvPolynomial.eval (c • z) f = c ^ e * MvPolynomial.eval z f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin (n + 1), d i = e := by
    have hcoeff : MvPolynomial.coeff d f ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hw := hf hcoeff
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
  have hprod : (∏ i : Fin (n + 1), (c * z i) ^ d i) = c ^ e * ∏ i : Fin (n + 1), (z i) ^ d i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  simp only [Pi.smul_apply, smul_eq_mul, hprod]
  ring

lemma isCompact_of_projAlg {n : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨eqs, hhom, hmem⟩ := hX
  let S : Set (Fin (n + 1) → ℂ) := Metric.sphere 0 1
  let Z0 : Set (Fin (n + 1) → ℂ) := S ∩ ⋂ f ∈ eqs, {w | MvPolynomial.eval w f = 0}
  have hZ0_closed : IsClosed Z0 :=
    Metric.isClosed_sphere.inter (isClosed_biInter fun f _ =>
      isClosed_eq (MvPolynomial.continuous_eval f) continuous_const)
  have hZ0_compact : IsCompact Z0 := (isCompact_sphere (0 : Fin (n + 1) → ℂ) 1).of_isClosed_subset
    hZ0_closed Set.inter_subset_left
  have hZ0_ne : ∀ w ∈ Z0, w ≠ 0 := by
    intro w hw h0
    have h1 : ‖w‖ = 1 := by simpa [S, Z0] using hw.1
    rw [h0, norm_zero] at h1
    norm_num at h1
  have himg : projPt '' Z0 = X := by
    ext x
    rw [hmem x]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, hZ0_ne w hw, rfl, fun f hf => ?_⟩
      have hwf := hw.2
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hwf
      exact hwf f hf
    · rintro ⟨z, hz, rfl, heval⟩
      let c : ℂ := ((‖z‖ : ℝ) : ℂ)⁻¹
      have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
      refine ⟨c • z, ⟨?_, ?_⟩, projPt_smul hc z⟩
      · simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul, c, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro f hf
        obtain ⟨e, he⟩ := hhom f hf
        rw [mvPolynomial_eval_smul_of_isHomogeneous he c z, heval f hf, mul_zero]
  rw [← himg]
  exact hZ0_compact.image_of_continuousOn
    ((contDiffOn_projPt n).continuousOn.mono fun w hw => hZ0_ne w hw)

/-! ### Section 1D: Multivariable holomorphic smoothness (`DifferentiableOn ℂ → ContDiffOn ℝ CInf`) -/

lemma circleIntegral_dslope_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : ℂ → F} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) :
    deriv f 0 =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          (Complex.exp (-(θ * Complex.I)) * Complex.I) •
            (f (Complex.exp (θ * Complex.I)) - f 0) := by
  have hcb : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hR
  have h0_mem_R : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simp [show (0 : ℝ) < R by linarith]
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  have hc_dslope : ContinuousOn (dslope f 0) (Metric.closedBall 0 1) := by
    rw [continuousOn_dslope (Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one)]
    exact ⟨hf.continuousOn.mono hcb, hf.differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem_R)⟩
  have hd_dslope : ∀ x ∈ Metric.ball (0 : ℂ) 1 \ {0}, DifferentiableAt ℂ (dslope f 0) x := by
    intro x hx
    exact (differentiableAt_dslope_of_ne hx.2).mpr
      (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hcb (Metric.ball_subset_closedBall hx.1))))
  have hcif := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (Set.countable_singleton (0 : ℂ)) h0_mem hc_dslope hd_dslope
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hderiv : deriv f 0 = dslope f 0 0 := (dslope_same f 0).symm
  rw [hderiv]
  calc
    dslope f 0 0
      = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ((2 * Real.pi * Complex.I : ℂ) • dslope f 0 0) := by
          rw [inv_smul_smul₀ hpi]
    _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ z in C((0 : ℂ), 1), (z - 0)⁻¹ • dslope f 0 z := by
          rw [hcif]
    _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (f (Complex.exp (θ * Complex.I)) - f 0) := by
          congr 1
          simp only [circleIntegral, circleMap, zero_add, Complex.ofReal_one, one_mul, sub_zero,
            deriv_circleMap]
          refine intervalIntegral.integral_congr fun θ _ => ?_
          have hexp : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
          rw [dslope_of_ne _ hexp, slope_def_module, sub_zero, smul_smul, smul_smul]
          congr 1
          rw [Complex.exp_neg]
          field_simp [hexp]

lemma differentiableOn_complex_fderiv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {g : (Fin d → ℂ) → F}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) :
    DifferentiableOn ℂ (fderiv ℂ g) U := by
  intro x₀ hx₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let r : ℝ := ρ / 4
  have hr : 0 < r := by positivity
  have h3r : Metric.closedBall x₀ (3 * r) ⊆ U := by
    intro z hz
    apply hball
    rw [Metric.mem_ball]
    have : dist z x₀ ≤ 3 * r := hz
    linarith [show 3 * r < ρ by dsimp [r]; linarith]
  have hcomp : IsCompact (Metric.closedBall x₀ (3 * r)) := isCompact_closedBall x₀ (3 * r)
  have hg_cont : ContinuousOn g (Metric.closedBall x₀ (3 * r)) := hg.continuousOn.mono h3r
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg_cont
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  let B : ℝ := max M 0
  have hB : ∀ z ∈ Metric.closedBall x₀ (3 * r), ‖g z‖ ≤ B := fun z hz =>
    (hM z hz).trans (le_max_left M 0)
  have hformula : ∀ y ∈ Metric.closedBall x₀ (2 * r), ∀ v : Fin d → ℂ, ‖v‖ ≤ r / 2 →
      fderiv ℂ g y v =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (g (y + Complex.exp (θ * Complex.I) • v) - g y) := by
    intro y hy v hv
    let φ : ℂ → Fin d → ℂ := fun w => y + w • v
    have hφ_maps : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 2), φ w ∈ U := by
      intro w hw
      apply h3r
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hw' : ‖w‖ < 3 / 2 := by simpa using hw
      have hy' : ‖y - x₀‖ ≤ 2 * r := by simpa [dist_eq_norm] using hy
      calc ‖y + w • v - x₀‖ = ‖(y - x₀) + w • v‖ := by congr 1; abel
        _ ≤ ‖y - x₀‖ + ‖w • v‖ := norm_add_le _ _
        _ = ‖y - x₀‖ + ‖w‖ * ‖v‖ := by rw [norm_smul]
        _ ≤ 2 * r + (3 / 2) * (r / 2) := by gcongr
        _ ≤ 3 * r := by linarith
    have hφ_diff : Differentiable ℂ φ :=
      (differentiable_const y).add (differentiable_id.smul_const v)
    have hcomp_diff : DifferentiableOn ℂ (g ∘ φ) (Metric.ball 0 (3 / 2)) :=
      hg.comp hφ_diff.differentiableOn hφ_maps
    have h0U : y ∈ U := h3r (Metric.closedBall_subset_closedBall (by linarith) hy)
    have hderiv_eq : deriv (g ∘ φ) 0 = fderiv ℂ g y v := by
      have hg_at : HasFDerivAt g (fderiv ℂ g y) (φ 0) := by
        simpa [φ] using (hg.differentiableAt (hU.mem_nhds h0U)).hasFDerivAt
      have hφ_at : HasDerivAt φ v 0 := by
        simpa [φ] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
      exact (hg_at.comp_hasDerivAt 0 hφ_at).deriv
    rw [← hderiv_eq]
    simpa [φ] using circleIntegral_dslope_deriv (show (1 : ℝ) < 3 / 2 by norm_num) hcomp_diff
  have hfderiv_bound : ∀ y ∈ Metric.closedBall x₀ (2 * r),
      ‖fderiv ℂ g y‖ ≤ (4 * B) / r := by
    intro y hy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv0 : v = 0
    · simp [hv0]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let c : ℝ := (r / 2) / ‖v‖
    have hc : 0 < c := by positivity
    let w : Fin d → ℂ := (c : ℂ) • v
    have hwn : ‖w‖ ≤ r / 2 := by
      simp only [w, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, c]
      rw [div_mul_cancel₀ _ hvn.ne']
    have hfw := hformula y hy w hwn
    have hnorm_fw : ‖fderiv ℂ g y w‖ ≤ 2 * B := by
      rw [hfw, norm_smul, norm_inv]
      have hpi_norm : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      rw [hpi_norm]
      have hint_le : ‖∫ θ in (0 : ℝ)..2 * Real.pi,
          (Complex.exp (-(θ * Complex.I)) * Complex.I) •
            (g (y + Complex.exp (θ * Complex.I) • w) - g y)‖ ≤
          (2 * B) * |2 * Real.pi - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
        rw [norm_smul, norm_mul, Complex.norm_I, mul_one]
        have he1 : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
          rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [he1, one_mul]
        have hy3 : y ∈ Metric.closedBall x₀ (3 * r) :=
          Metric.closedBall_subset_closedBall (by linarith) hy
        have hyw3 : y + Complex.exp (θ * Complex.I) • w ∈ Metric.closedBall x₀ (3 * r) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hy' : ‖y - x₀‖ ≤ 2 * r := by simpa [dist_eq_norm] using hy
          have he2 : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
          calc ‖y + Complex.exp (θ * Complex.I) • w - x₀‖
              = ‖(y - x₀) + Complex.exp (θ * Complex.I) • w‖ := by congr 1; abel
            _ ≤ ‖y - x₀‖ + ‖Complex.exp (θ * Complex.I) • w‖ := norm_add_le _ _
            _ = ‖y - x₀‖ + ‖Complex.exp (θ * Complex.I)‖ * ‖w‖ := by rw [norm_smul]
            _ ≤ 2 * r + 1 * (r / 2) := by rw [he2]; gcongr
            _ ≤ 3 * r := by linarith
        calc ‖g (y + Complex.exp (θ * Complex.I) • w) - g y‖
            ≤ ‖g (y + Complex.exp (θ * Complex.I) • w)‖ + ‖g y‖ := norm_sub_le _ _
          _ ≤ B + B := add_le_add (hB _ hyw3) (hB _ hy3)
          _ = 2 * B := by ring
      have habs : |2 * Real.pi - 0| = 2 * Real.pi := by
        rw [sub_zero, abs_of_pos (by positivity)]
      rw [habs] at hint_le
      calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (g (y + Complex.exp (θ * Complex.I) • w) - g y)‖
          ≤ (2 * Real.pi)⁻¹ * (2 * B * (2 * Real.pi)) := by gcongr
        _ = 2 * B := by field_simp [Real.pi_ne_zero]
    have hscale : ‖fderiv ℂ g y w‖ = c * ‖fderiv ℂ g y v‖ := by
      rw [show fderiv ℂ g y w = (c : ℂ) • fderiv ℂ g y v from map_smul _ _ _,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    rw [hscale] at hnorm_fw
    have : ‖fderiv ℂ g y v‖ ≤ (2 * B) / c := (le_div_iff₀' hc).mpr hnorm_fw
    calc ‖fderiv ℂ g y v‖ ≤ (2 * B) / c := this
      _ = 4 * B / r * ‖v‖ := by dsimp [c]; field_simp [hr.ne', hvn.ne']; ring
  have hdiff_v : ∀ v : Fin d → ℂ, ‖v‖ ≤ r / 2 →
      DifferentiableAt ℂ (fun x => fderiv ℂ g x v) x₀ := by
    intro v hv
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
    let K : (Fin d → ℂ) → ℝ → F := fun x θ =>
      (Complex.exp (-(θ * Complex.I)) * Complex.I) •
        (g (x + Complex.exp (θ * Complex.I) • v) - g x)
    let K' : (Fin d → ℂ) → ℝ → ((Fin d → ℂ) →L[ℂ] F) := fun x θ =>
      (Complex.exp (-(θ * Complex.I)) * Complex.I) •
        (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v) - fderiv ℂ g x)
    have hmem_cb : ∀ x ∈ Metric.ball x₀ r, ∀ θ : ℝ,
        x + Complex.exp (θ * Complex.I) • v ∈ Metric.closedBall x₀ (2 * r) := by
      intro x hx θ
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hx' : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have he : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      calc ‖x + Complex.exp (θ * Complex.I) • v - x₀‖
          = ‖(x - x₀) + Complex.exp (θ * Complex.I) • v‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖Complex.exp (θ * Complex.I) • v‖ := norm_add_le _ _
        _ = ‖x - x₀‖ + ‖Complex.exp (θ * Complex.I)‖ * ‖v‖ := by rw [norm_smul]
        _ ≤ r + 1 * (r / 2) := by rw [he]; linarith
        _ ≤ 2 * r := by linarith
    have hK_diff : ∀ θ : ℝ, ∀ x ∈ Metric.ball x₀ r, HasFDerivAt (K · θ) (K' x θ) x := by
      intro θ x hx
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      have hx_U : x ∈ U := h3r (Metric.closedBall_subset_closedBall (by linarith) hx_cb)
      have hxv_U : x + Complex.exp (θ * Complex.I) • v ∈ U :=
        h3r (Metric.closedBall_subset_closedBall (by linarith) (hmem_cb x hx θ))
      have hd1 : HasFDerivAt (fun y => g (y + Complex.exp (θ * Complex.I) • v))
          (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v)) x := by
        have h1 : HasFDerivAt g (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v))
            (x + Complex.exp (θ * Complex.I) • v) :=
          (hg.differentiableAt (hU.mem_nhds hxv_U)).hasFDerivAt
        have h2 : HasFDerivAt (fun y : Fin d → ℂ => y + Complex.exp (θ * Complex.I) • v)
            (ContinuousLinearMap.id ℂ (Fin d → ℂ)) x :=
          (hasFDerivAt_id (𝕜 := ℂ) x).add_const (Complex.exp (θ * Complex.I) • v)
        simpa [Function.comp_def] using h1.comp x h2
      have hd2 : HasFDerivAt g (fderiv ℂ g x) x :=
        (hg.differentiableAt (hU.mem_nhds hx_U)).hasFDerivAt
      exact (hd1.sub hd2).const_smul (Complex.exp (-(θ * Complex.I)) * Complex.I)
    have hK_cont : ∀ x ∈ Metric.ball x₀ r, Continuous (K x) := by
      intro x hx
      have hc1 : Continuous (fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I) := by
        fun_prop
      have hc2 : Continuous (fun θ : ℝ => g (x + Complex.exp (θ * Complex.I) • v)) := by
        refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
        exact h3r (Metric.closedBall_subset_closedBall (by linarith) (hmem_cb x hx θ))
      exact hc1.smul (hc2.sub continuous_const)
    have hK'_meas : AEStronglyMeasurable (K' x₀) μ := by
      have hpoint : ∀ w : Fin d → ℂ, StronglyMeasurable
          (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) w) := by
        intro w
        obtain ⟨N, hN⟩ := exists_nat_gt (‖w‖ / r)
        let seq' : ℕ → ℝ → F := fun m θ =>
          (((m + N + 1 : ℕ) : ℂ)) •
            (g (x₀ + Complex.exp (θ * Complex.I) • v + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w) -
             g (x₀ + Complex.exp (θ * Complex.I) • v))
        refine stronglyMeasurable_of_tendsto atTop (f := seq') (fun m => ?_)
          (tendsto_pi_nhds.mpr fun θ => ?_)
        · have hcont_m : Continuous (seq' m) := by
            dsimp [seq']
            refine Continuous.const_smul ?_ _
            refine Continuous.sub ?_ ?_
            · refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
              apply h3r
              rw [Metric.mem_closedBall, dist_eq_norm]
              have h1 : ‖x₀ + Complex.exp (θ * Complex.I) • v - x₀‖ ≤ 2 * r := by
                simpa [dist_eq_norm] using hmem_cb x₀ (Metric.mem_ball_self hr) θ
              have hstep : ‖((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ ≤ r := by
                rw [norm_smul, norm_inv, Complex.norm_natCast]
                have hmN : (0 : ℝ) < ((m + N + 1 : ℕ) : ℝ) := by positivity
                rw [inv_mul_le_iff₀ hmN]
                have hwr : ‖w‖ < (N : ℝ) * r := (div_lt_iff₀ hr).mp hN
                have hNle : (N : ℝ) ≤ ((m + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ m + N + 1)
                nlinarith
              calc ‖x₀ + Complex.exp (θ * Complex.I) • v + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w - x₀‖
                  = ‖(x₀ + Complex.exp (θ * Complex.I) • v - x₀) + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ := by
                      congr 1; abel
                _ ≤ ‖x₀ + Complex.exp (θ * Complex.I) • v - x₀‖ + ‖((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ :=
                      norm_add_le _ _
                _ ≤ 2 * r + r := add_le_add h1 hstep
                _ = 3 * r := by ring
            · refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
              exact h3r (Metric.closedBall_subset_closedBall (by linarith)
                (hmem_cb x₀ (Metric.mem_ball_self hr) θ))
          exact hcont_m.stronglyMeasurable
        · have hyU : x₀ + Complex.exp (θ * Complex.I) • v ∈ U :=
            h3r (Metric.closedBall_subset_closedBall (by linarith)
              (hmem_cb x₀ (Metric.mem_ball_self hr) θ))
          have hd := (hg.differentiableAt (hU.mem_nhds hyU)).hasFDerivAt
          have hline : HasDerivAt (fun t : ℂ => g (x₀ + Complex.exp (θ * Complex.I) • v + t • w))
              (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) w) 0 := by
            have h2 : HasDerivAt (fun t : ℂ => x₀ + Complex.exp (θ * Complex.I) • v + t • w) w 0 := by
              simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add
                (x₀ + Complex.exp (θ * Complex.I) • v)
            have hd' : HasFDerivAt g (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v))
                ((fun t : ℂ => x₀ + Complex.exp (θ * Complex.I) • v + t • w) 0) := by
              simpa using hd
            exact hd'.comp_hasDerivAt 0 h2
          have ht0 : Tendsto (fun m : ℕ => ((((m + N + 1 : ℕ) : ℂ))⁻¹)) atTop (𝓝[≠] (0 : ℂ)) := by
            rw [tendsto_nhdsWithin_iff]
            constructor
            · have hnat : Tendsto (fun m : ℕ => m + N + 1) atTop atTop := by
                simpa [add_assoc] using tendsto_add_atTop_nat (N + 1)
              have hreal : Tendsto (fun m : ℕ => (((m + N + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hnat)
              have hcomp : Tendsto (fun m : ℕ => Complex.ofReal (((m + N + 1 : ℕ) : ℝ)⁻¹))
                  atTop (𝓝 (Complex.ofReal 0)) :=
                (Complex.continuous_ofReal.tendsto 0).comp hreal
              simpa [Complex.ofReal_inv] using hcomp
            · exact Eventually.of_forall fun m => by
                simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero, Nat.cast_eq_zero]
                omega
          have hlim := (hasDerivAt_iff_tendsto_slope.mp hline).comp ht0
          refine hlim.congr fun m => ?_
          simp only [Function.comp_apply, slope_def_module, sub_zero, inv_inv,
            zero_smul, add_zero, seq']
      have hclm_eq : (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v)) =
          fun θ : ℝ => ∑ j : Fin d, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight
            (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) (Pi.single j (1 : ℂ))) := by
        ext θ w
        simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.proj_apply]
        have hw_sum : w = ∑ j : Fin d, w j • Pi.single j (1 : ℂ) := by
          ext i; simp [Pi.single_apply]
        conv_lhs => rw [hw_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
      have hsm1 : StronglyMeasurable (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v)) := by
        rw [hclm_eq]
        refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
        have hcont_sm : Continuous (fun y : F =>
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight y) :=
          (ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) F
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j)).continuous
        exact hcont_sm.comp_stronglyMeasurable (hpoint (Pi.single j 1))
      have hsm_coeff : StronglyMeasurable (fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I) :=
        (by fun_prop : Continuous fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I).stronglyMeasurable
      exact (hsm_coeff.smul (hsm1.sub stronglyMeasurable_const)).aestronglyMeasurable
    have hK'_bound : ∀ᵐ θ ∂μ, ∀ x ∈ Metric.ball x₀ r, ‖K' x θ‖ ≤ 2 * ((4 * B) / r) := by
      refine Eventually.of_forall fun θ x hx => ?_
      dsimp [K']
      rw [norm_smul, norm_mul, Complex.norm_I, mul_one]
      have he1 : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
        rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [he1, one_mul]
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      calc ‖fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v) - fderiv ℂ g x‖
          ≤ ‖fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v)‖ + ‖fderiv ℂ g x‖ := norm_sub_le _ _
        _ ≤ (4 * B) / r + (4 * B) / r :=
            add_le_add (hfderiv_bound _ (hmem_cb x hx θ)) (hfderiv_bound _ hx_cb)
        _ = 2 * ((4 * B) / r) := by ring
    have hIoc_fin : μ Set.univ < ⊤ := by
      simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure μ := ⟨hIoc_fin⟩
    have hderiv_int : HasFDerivAt (fun x => ∫ θ, K x θ ∂μ) (∫ θ, K' x₀ θ ∂μ) x₀ := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ hr)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hr) fun x hx =>
          (hK_cont x hx).aestronglyMeasurable)
        ((hK_cont x₀ (Metric.mem_ball_self hr)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        hK'_meas hK'_bound (integrable_const _) (Eventually.of_forall hK_diff)
    have heq_nhds : (fun x => fderiv ℂ g x v) =ᶠ[𝓝 x₀]
        fun x => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ θ, K x θ ∂μ := by
      filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      rw [hformula x hx_cb v hv, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact (hderiv_int.const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹).differentiableAt.congr_of_eventuallyEq
      heq_nhds
  have hdiff_all_v : ∀ v : Fin d → ℂ, DifferentiableAt ℂ (fun x => fderiv ℂ g x v) x₀ := by
    intro v
    by_cases hv0 : v = 0
    · simp [hv0]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let c : ℝ := (r / 2) / ‖v‖
    have hc : 0 < c := by positivity
    have hwn : ‖(c : ℂ) • v‖ ≤ r / 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      dsimp [c]; rw [div_mul_cancel₀ _ hvn.ne']
    have hdv := hdiff_v ((c : ℂ) • v) hwn
    have hfeq : (fun x => fderiv ℂ g x v) = fun x => ((c : ℂ)⁻¹) • fderiv ℂ g x ((c : ℂ) • v) := by
      ext x
      rw [map_smul, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hc.ne')]
    rw [hfeq]
    exact hdv.const_smul _
  have hclm_eq : fderiv ℂ g = fun x =>
      ∑ j : Fin d, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight
        (fderiv ℂ g x (Pi.single j (1 : ℂ))) := by
    ext x w
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
    have hw_sum : w = ∑ j : Fin d, w j • Pi.single j (1 : ℂ) := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hw_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have hdiff_at : DifferentiableAt ℂ (fderiv ℂ g) x₀ := by
    rw [hclm_eq]
    refine DifferentiableAt.fun_sum fun j _ => ?_
    exact (ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) F
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j)).differentiableAt.comp x₀
      (hdiff_all_v (Pi.single j 1))
  exact hdiff_at.differentiableWithinAt

lemma differentiableOn_complex_contDiffOn_nat {d : ℕ} (r : ℕ) :
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {U : Set (Fin d → ℂ)} {g : (Fin d → ℂ) → F},
      IsOpen U → DifferentiableOn ℂ g U → ContDiffOn ℂ r g U := by
  induction r with
  | zero =>
    intro F _ _ _ U g _ hg
    exact contDiffOn_zero.mpr hg.continuousOn
  | succ r ih =>
    intro F _ _ _ U g hU hg
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    refine ⟨hg, ?_, ?_⟩
    · simp
    · have hf : ContDiffOn ℂ r (fderiv ℂ g) U :=
        ih hU (differentiableOn_complex_fderiv hU hg)
      refine hf.congr fun x hx => ?_
      exact fderivWithin_of_isOpen hU hx

lemma differentiableOn_complex_contDiffOn_real {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {g : (Fin d → ℂ) → F}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) :
    ContDiffOn ℝ CInf g U := by
  have hC : ContDiffOn ℂ CInf g U :=
    contDiffOn_infty.mpr fun r => differentiableOn_complex_contDiffOn_nat r hU hg
  exact hC.restrict_scalars ℝ

lemma contDiffOn_of_holLiftInto {n d : ℕ} {X : Set (HSpace n)}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n + 1) → ℂ)}
    (hg : HolLiftInto X U g) :
    ContDiffOn ℝ CInf (fun u => projPt (g u)) U := by
  have hg_smooth : ContDiffOn ℝ CInf g U :=
    differentiableOn_complex_contDiffOn_real hg.1 hg.2.1
  exact (contDiffOn_projPt n).comp hg_smooth fun u hu => (hg.2.2 u hu).1

/-! ### Section 2: Smooth Tubular Neighborhood Retraction -/

section TubularNeighborhood

variable {T E : Type*}
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Gram operator `L† ∘ L` for a linear map between finite-dimensional Euclidean spaces. -/
noncomputable def gramOp (L : T →L[ℝ] E) : T →L[ℝ] T :=
  (ContinuousLinearMap.adjoint L).comp L

/-- Smooth orthogonal projection onto the image of an injective linear map `L`. -/
noncomputable def orthoProj (L : T →L[ℝ] E) : E →L[ℝ] E :=
  L.comp ((ContinuousLinearMap.inverse (gramOp L)).comp (ContinuousLinearMap.adjoint L))

lemma gramOp_injective {L : T →L[ℝ] E} (hL : Function.Injective L) :
    Function.Injective (gramOp L) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h0 : ⟪gramOp L v, v⟫ = 0 := by rw [hv, inner_zero_left]
  rw [gramOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq] at h0
  have hLv : L v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  exact hL (by simpa using hLv)

lemma gramOp_exists_equiv {L : T →L[ℝ] E} (hL : Function.Injective L) :
    ∃ e : T ≃L[ℝ] T, (e : T →L[ℝ] T) = gramOp L := by
  have hinj : Function.Injective (gramOp L).toLinearMap := gramOp_injective hL
  have hbij : Function.Bijective (gramOp L).toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : T ≃L[ℝ] T := (LinearEquiv.ofBijective (gramOp L).toLinearMap hbij).toContinuousLinearEquiv
  exact ⟨e, rfl⟩

lemma orthoProj_apply_range {L : T →L[ℝ] E} (hL : Function.Injective L) (v : T) :
    orthoProj L (L v) = L v := by
  obtain ⟨e, he⟩ := gramOp_exists_equiv hL
  have hinv : ContinuousLinearMap.inverse (gramOp L) = (e.symm : T →L[ℝ] T) := by
    rw [← he]; exact ContinuousLinearMap.inverse_equiv e
  simp only [orthoProj, ContinuousLinearMap.comp_apply, hinv]
  have h1 : (ContinuousLinearMap.adjoint L) (L v) = e v := by
    change gramOp L v = e v
    rw [← he]; rfl
  rw [h1, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]

lemma orthoProj_sub_inner_eq_zero {L : T →L[ℝ] E} (hL : Function.Injective L) (w : E) (v : T) :
    ⟪w - orthoProj L w, L v⟫ = 0 := by
  obtain ⟨e, he⟩ := gramOp_exists_equiv hL
  have hinv : ContinuousLinearMap.inverse (gramOp L) = (e.symm : T →L[ℝ] T) := by
    rw [← he]; exact ContinuousLinearMap.inverse_equiv e
  rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.adjoint_inner_left]
  simp only [orthoProj, ContinuousLinearMap.comp_apply, hinv]
  have h2 : (ContinuousLinearMap.adjoint L) (L (e.symm ((ContinuousLinearMap.adjoint L) w))) =
      (ContinuousLinearMap.adjoint L) w := by
    change gramOp L (e.symm ((ContinuousLinearMap.adjoint L) w)) = _
    rw [← he]
    exact e.apply_symm_apply _
  rw [ContinuousLinearEquiv.coe_coe, h2, sub_self]

lemma orthoProj_eq_zero_of_ortho {L : T →L[ℝ] E} {w : E}
    (hw : ∀ v : T, ⟪w, L v⟫ = 0) : orthoProj L w = 0 := by
  have hadj : (ContinuousLinearMap.adjoint L) w = 0 := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, hw v]
  simp [orthoProj, hadj]

lemma contDiffAt_orthoProj {L : T →L[ℝ] E} (hL : Function.Injective L) :
    ContDiffAt ℝ CInf (orthoProj (T := T) (E := E)) L := by
  obtain ⟨e, he⟩ := gramOp_exists_equiv hL
  have hadj : ContDiff ℝ CInf (fun A : T →L[ℝ] E => ContinuousLinearMap.adjoint A) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := T) (F := E)).toContinuousLinearEquiv.contDiff
  have hgram : ContDiff ℝ CInf (gramOp (T := T) (E := E)) := hadj.clm_comp contDiff_id
  have hinv : ContDiffAt ℝ CInf (fun A : T →L[ℝ] E => ContinuousLinearMap.inverse (gramOp A)) L := by
    have h0 : ContDiffAt ℝ CInf ContinuousLinearMap.inverse (gramOp L) := by
      rw [← he]; exact contDiffAt_map_inverse e
    exact h0.comp L hgram.contDiffAt
  exact contDiffAt_id.clm_comp (hinv.clm_comp hadj.contDiffAt)

omit [FiniteDimensional ℝ T] [FiniteDimensional ℝ E] in
/-- First-order optimality: if `p = f u` minimizes `‖y - q‖` over `X'` and `f '' U ⊆ X'`,
then `y - p` is orthogonal to the tangent space `range (fderiv ℝ f u)`. -/
lemma inner_sub_nearest_eq_zero {X' : Set E} {U : Set T} {f : T → E} {y : E} {u : T}
    (hU : IsOpen U) (hu : u ∈ U) (hf : DifferentiableAt ℝ f u)
    (hmaps : ∀ t ∈ U, f t ∈ X')
    (hmin : ∀ q ∈ X', ‖y - f u‖ ≤ ‖y - q‖) (v : T) :
    ⟪y - f u, fderiv ℝ f u v⟫ = 0 := by
  let φ : ℝ → ℝ := fun s => ‖y - f (u + s • v)‖ ^ 2
  have hloc : IsLocalMin φ 0 := by
    have hcont : Continuous (fun s : ℝ => u + s • v) := by fun_prop
    have hmem : (fun s : ℝ => u + s • v) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hu)
    filter_upwards [hmem] with s hs
    have hle : ‖y - f u‖ ≤ ‖y - f (u + s • v)‖ := hmin _ (hmaps _ hs)
    dsimp [φ]
    simpa [zero_smul, add_zero] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hline : HasDerivAt (fun s : ℝ => y - f (u + s • v)) (-(fderiv ℝ f u v)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => u + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
    have h2 : HasFDerivAt f (fderiv ℝ f u) ((fun s : ℝ => u + s • v) 0) := by
      simpa using hf.hasFDerivAt
    exact (h2.comp_hasDerivAt 0 h1).const_sub y
  have hφ_deriv : HasDerivAt φ (2 * ⟪y - f u, -(fderiv ℝ f u v)⟫) 0 := by
    have hsq := hline.norm_sq
    simpa [φ, zero_smul, add_zero, real_inner_comm] using hsq
  have h0 : 2 * ⟪y - f u, -(fderiv ℝ f u v)⟫ = 0 := by
    rw [← hφ_deriv.deriv]
    exact hloc.deriv_eq_zero
  rw [inner_neg_right] at h0
  linarith

/-- Local tubular chart: around any point `f u₀` of an embedded smooth submanifold `X'`,
there is an open ball `B(f u₀, η)` and a smooth map `ψ : E → T` into `U` such that EVERY
global nearest point `p ∈ X'` to `y ∈ B(f u₀, η)` equals `f (ψ y)`. -/
lemma local_tubular_chart {X' : Set E} {U : Set T} {V : Set E} {f : T → E} {h : E → T} {u₀ : T}
    (hU : IsOpen U) (hV : IsOpen V) (hu₀ : u₀ ∈ U)
    (hf_smooth : ContDiffOn ℝ CInf f U)
    (himg : f '' U = X' ∩ V)
    (hh_cont : ContinuousOn h (X' ∩ V))
    (hh_inv : ∀ u ∈ U, h (f u) = u)
    (hinj : ∀ u ∈ U, Function.Injective (fderiv ℝ f u)) :
    ∃ (η : ℝ) (ψ : E → T), 0 < η ∧
      ContDiffOn ℝ CInf ψ (Metric.ball (f u₀) η) ∧
      (∀ y ∈ Metric.ball (f u₀) η, ψ y ∈ U) ∧
      (∀ y ∈ Metric.ball (f u₀) η, ∀ p ∈ X', (∀ q ∈ X', ‖y - p‖ ≤ ‖y - q‖) → p = f (ψ y)) := by
  let L₀ : T →L[ℝ] E := fderiv ℝ f u₀
  let N : Submodule ℝ E := (LinearMap.range L₀.toLinearMap)ᗮ
  let P : T → E →L[ℝ] E := fun u => orthoProj (fderiv ℝ f u)
  have hf_fderiv_smooth : ContDiffOn ℝ CInf (fderiv ℝ f) U := by
    refine contDiffOn_infty.mpr fun r => ?_
    have hle : (((r : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) ≤ CInf := WithTop.coe_le_coe.mpr le_top
    have hr : ContDiffOn ℝ ((r : ℕ∞) + 1) f U := by
      simpa using hf_smooth.of_le hle
    exact (hr.fderivWithin hU.uniqueDiffOn (by simp)).congr fun u hu =>
      (fderivWithin_of_isOpen hU hu).symm
  have hP_smooth : ContDiffOn ℝ CInf P U := fun u hu =>
    ((contDiffAt_orthoProj (hinj u hu)).comp u
      (hf_fderiv_smooth.contDiffAt (hU.mem_nhds hu))).contDiffWithinAt
  -- Define normal bundle map Φ : T × N → E
  let Φ : T × N → E := fun z => f z.1 + (z.2.val - P z.1 z.2.val)
  have hΦ_smooth : ContDiffOn ℝ CInf Φ (U ×ˢ Set.univ) := by
    have h1 : ContDiffOn ℝ CInf (fun z : T × N => f z.1) (U ×ˢ Set.univ) :=
      hf_smooth.comp contDiffOn_fst fun z hz => hz.1
    have h2 : ContDiffOn ℝ CInf (fun z : T × N => (z.2 : E)) (U ×ˢ Set.univ) :=
      (N.subtypeL.comp (ContinuousLinearMap.snd ℝ T N)).contDiff.contDiffOn
    have h3 : ContDiffOn ℝ CInf (fun z : T × N => P z.1 (z.2 : E)) (U ×ˢ Set.univ) :=
      (hP_smooth.comp contDiffOn_fst fun z hz => hz.1).clm_apply h2
    exact h1.add (h2.sub h3)
  have hUuniv_open : IsOpen (U ×ˢ (Set.univ : Set N)) := hU.prod isOpen_univ
  have hmem0 : (u₀, (0 : N)) ∈ U ×ˢ (Set.univ : Set N) := ⟨hu₀, Set.mem_univ _⟩
  -- Differential of Φ at (u₀, 0)
  let D₀ : T × N →L[ℝ] E :=
    L₀.comp (ContinuousLinearMap.fst ℝ T N) + N.subtypeL.comp (ContinuousLinearMap.snd ℝ T N)
  have hD₀_bij : Function.Bijective D₀.toLinearMap := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨t, w⟩ htw
      have htw' : L₀ t + (w : E) = 0 := by simpa [D₀] using htw
      have heq : L₀ t = -(w : E) := eq_neg_of_add_eq_zero_left htw'
      have hinner : ⟪L₀ t, (w : E)⟫ = 0 := w.property (L₀ t) ⟨t, rfl⟩
      have hnorm0 : ⟪L₀ t, L₀ t⟫ = 0 := by
        rw [heq, inner_neg_right, ← heq, hinner, neg_zero]
      have hLt0 : L₀ t = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by rwa [← real_inner_self_eq_norm_sq]))
      have ht0 : t = 0 := hinj u₀ hu₀ (by simpa [L₀] using hLt0)
      have hw0 : (w : E) = 0 := by simpa [hLt0] using htw'
      exact Prod.ext ht0 (Subtype.ext hw0)
    · intro y
      let v : T := (ContinuousLinearMap.inverse (gramOp L₀)) ((ContinuousLinearMap.adjoint L₀) y)
      have hv_eq : L₀ v = P u₀ y := rfl
      have hmemN : y - P u₀ y ∈ N := by
        intro x hx
        rcases hx with ⟨t, rfl⟩
        rw [real_inner_comm]
        exact orthoProj_sub_inner_eq_zero (hinj u₀ hu₀) y t
      refine ⟨(v, ⟨y - P u₀ y, hmemN⟩), ?_⟩
      simp [D₀, hv_eq]
  let D₀e : (T × N) ≃L[ℝ] E := (LinearEquiv.ofBijective D₀.toLinearMap hD₀_bij).toContinuousLinearEquiv
  have hΦ_deriv : HasFDerivAt Φ (D₀e : (T × N) →L[ℝ] E) (u₀, (0 : N)) := by
    have h1 : HasFDerivAt (fun z : T × N => f z.1) (L₀.comp (ContinuousLinearMap.fst ℝ T N)) (u₀, 0) :=
      ((hf_smooth.contDiffAt (hU.mem_nhds hu₀)).differentiableAt (by simp [CInf])).hasFDerivAt.comp
        (u₀, 0) (ContinuousLinearMap.fst ℝ T N).hasFDerivAt
    have h2 : HasFDerivAt (fun z : T × N => (z.2 : E))
        (N.subtypeL.comp (ContinuousLinearMap.snd ℝ T N)) (u₀, 0) :=
      (N.subtypeL.comp (ContinuousLinearMap.snd ℝ T N)).hasFDerivAt
    have h3 : HasFDerivAt (fun z : T × N => P z.1 (z.2 : E)) (0 : (T × N) →L[ℝ] E) (u₀, (0 : N)) := by
      have hP_at : DifferentiableAt ℝ (fun z : T × N => P z.1) (u₀, (0 : N)) := by
        have hP0 : DifferentiableAt ℝ P u₀ :=
          (hP_smooth.contDiffAt (hU.mem_nhds hu₀)).differentiableAt (by simp [CInf])
        exact hP0.comp (u₀, (0 : N)) (ContinuousLinearMap.fst ℝ T N).differentiableAt
      have h3' := hP_at.hasFDerivAt.clm_apply h2
      have h0eq : P (u₀, (0 : N)).1 ∘SL N.subtypeL ∘SL ContinuousLinearMap.snd ℝ T N +
          (fderiv ℝ (fun z : T × N => P z.1) (u₀, (0 : N))).flip ((u₀, (0 : N)).2 : E) = 0 := by
        apply ContinuousLinearMap.ext
        rintro ⟨dt, dw⟩
        simp only [zero_apply, ContinuousLinearMap.comp_apply,
          Submodule.coe_subtypeL, Submodule.coe_subtype,
          ZeroMemClass.coe_zero, map_zero, add_zero]
        exact orthoProj_eq_zero_of_ortho fun t => by
          rw [real_inner_comm]
          exact dw.property (L₀ t) ⟨t, rfl⟩
      rw [h0eq] at h3'
      exact h3'
    have h123 := h1.add (h2.sub h3)
    rw [sub_zero] at h123
    exact h123
  -- Inverse Function Theorem for Φ at (u₀, 0)
  have hΦ_at : ContDiffAt ℝ CInf Φ (u₀, 0) := hΦ_smooth.contDiffAt (hUuniv_open.mem_nhds hmem0)
  let φ := hΦ_at.toOpenPartialHomeomorph Φ hΦ_deriv (by simp [CInf])
  have hmem_src : (u₀, (0 : N)) ∈ φ.source :=
    hΦ_at.mem_toOpenPartialHomeomorph_source hΦ_deriv (by simp [CInf])
  have hmem_tgt : f u₀ ∈ φ.target := by
    have h := hΦ_at.image_mem_toOpenPartialHomeomorph_target hΦ_deriv (by simp [CInf])
    simpa [Φ] using h
  -- Open neighborhood W₀ ⊆ φ.source ∩ (U × univ) where fderiv Φ is invertible, so φ.symm is C^∞ on φ '' W₀
  let W₀ : Set (T × N) :=
    φ.source ∩ (U ×ˢ Set.univ) ∩
      (fderiv ℝ Φ) ⁻¹' {A : (T × N) →L[ℝ] E | ∃ e : (T × N) ≃L[ℝ] E, (e : (T × N) →L[ℝ] E) = A}
  have hW₀_nhds : W₀ ∈ 𝓝 (u₀, (0 : N)) := by
    refine Filter.inter_mem (Filter.inter_mem (φ.open_source.mem_nhds hmem_src)
      (hUuniv_open.mem_nhds hmem0)) ?_
    have hfderiv_cont : ContinuousAt (fderiv ℝ Φ) (u₀, 0) :=
      ((hΦ_smooth.of_le (WithTop.coe_le_coe.mpr le_top : (2 : WithTop ℕ∞) ≤ CInf)).continuousOn_fderiv_of_isOpen
        hUuniv_open (by norm_num)).continuousAt (hUuniv_open.mem_nhds hmem0)
    have hD₀_nhds := D₀e.nhds
    rw [← hΦ_deriv.fderiv] at hD₀_nhds
    exact hfderiv_cont.preimage_mem_nhds hD₀_nhds
  obtain ⟨W₁, hW₁_sub, hW₁_open, hW₁_mem⟩ := mem_nhds_iff.mp hW₀_nhds
  have hφ_symm_smooth : ContDiffOn ℝ CInf φ.symm (φ '' W₁) := by
    intro y hy
    rcases hy with ⟨z, hzW₁, rfl⟩
    have hz_src : z ∈ φ.source := (hW₁_sub hzW₁).1.1
    have hz_U : z ∈ U ×ˢ (Set.univ : Set N) := (hW₁_sub hzW₁).1.2
    obtain ⟨ez, hez⟩ := (hW₁_sub hzW₁).2
    have hφz_tgt : φ z ∈ φ.target := φ.map_source hz_src
    have hsymm_eq : φ.symm (φ z) = z := φ.left_inv hz_src
    have hΦ_z : ContDiffAt ℝ CInf Φ (φ.symm (φ z)) := by
      rw [hsymm_eq]; exact hΦ_smooth.contDiffAt (hUuniv_open.mem_nhds hz_U)
    have hΦ_dz : HasFDerivAt Φ (ez : (T × N) →L[ℝ] E) (φ.symm (φ z)) := by
      rw [hsymm_eq, hez]
      exact (hΦ_smooth.contDiffAt (hUuniv_open.mem_nhds hz_U)).differentiableAt
        (by simp [CInf]) |>.hasFDerivAt
    exact (φ.contDiffAt_symm hφz_tgt hΦ_dz hΦ_z).contDiffWithinAt
  -- Fiber linear map A u (t, w) = fderiv ℝ f u t + (w - P u w) is invertible near u₀ with bounded inverse
  let A : T → (T × N) →L[ℝ] E := fun u =>
    (fderiv ℝ f u).comp (ContinuousLinearMap.fst ℝ T N) +
      (ContinuousLinearMap.id ℝ E - P u).comp (N.subtypeL.comp (ContinuousLinearMap.snd ℝ T N))
  have hA_cont : ContinuousAt A u₀ := by
    have h1 : ContinuousAt (fderiv ℝ f) u₀ :=
      (hf_fderiv_smooth.continuousOn).continuousAt (hU.mem_nhds hu₀)
    have h2 : ContinuousAt P u₀ :=
      (hP_smooth.continuousOn).continuousAt (hU.mem_nhds hu₀)
    have h1' : ContinuousAt (fun u => (fderiv ℝ f u).comp (ContinuousLinearMap.fst ℝ T N)) u₀ :=
      ((ContinuousLinearMap.compL ℝ (T × N) T E).flip (ContinuousLinearMap.fst ℝ T N)).continuous.continuousAt.comp h1
    have h2' : ContinuousAt (fun u => (ContinuousLinearMap.id ℝ E - P u).comp
        (N.subtypeL.comp (ContinuousLinearMap.snd ℝ T N))) u₀ :=
      ((ContinuousLinearMap.compL ℝ (T × N) E E).flip
        (N.subtypeL.comp (ContinuousLinearMap.snd ℝ T N))).continuous.continuousAt.comp
        (continuousAt_const.sub h2)
    exact h1'.add h2'
  have hAu₀ : A u₀ = (D₀e : (T × N) →L[ℝ] E) := by
    apply ContinuousLinearMap.ext
    rintro ⟨dt, dw⟩
    have hP0 : P u₀ (dw : E) = 0 := orthoProj_eq_zero_of_ortho fun t => by
      rw [real_inner_comm]
      exact dw.property (L₀ t) ⟨t, rfl⟩
    change fderiv ℝ f u₀ dt + ((dw : E) - P u₀ (dw : E)) = L₀ dt + (dw : E)
    simp [L₀, hP0]
  have hA_inv_cont : ContinuousAt (fun u => ContinuousLinearMap.inverse (A u)) u₀ := by
    have h0 : ContinuousAt ContinuousLinearMap.inverse (A u₀) := by
      rw [hAu₀]; exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := CInf) D₀e).continuousAt
    exact h0.comp hA_cont
  -- Shrink U₁ ⊆ U around u₀ and δ > 0 so that U₁ × ball 0 δ ⊆ W₁, A u is invertible and ‖(A u)⁻¹‖ ≤ C
  let C : ℝ := ‖ContinuousLinearMap.inverse (A u₀)‖ + 1
  have hC_pos : 0 < C := by positivity
  have hU₁_nhds : {u ∈ U | (∃ e : (T × N) ≃L[ℝ] E, (e : (T × N) →L[ℝ] E) = A u) ∧
      ‖ContinuousLinearMap.inverse (A u)‖ ≤ C} ∈ 𝓝 u₀ := by
    refine Filter.inter_mem (hU.mem_nhds hu₀) (Filter.inter_mem ?_ ?_)
    · have hD₀_nhds := D₀e.nhds
      rw [← hAu₀] at hD₀_nhds
      exact hA_cont.preimage_mem_nhds hD₀_nhds
    · have hlt : ‖ContinuousLinearMap.inverse (A u₀)‖ < C := by dsimp [C]; linarith
      have hnorm : ContinuousAt (fun u : T => ‖ContinuousLinearMap.inverse (A u)‖) u₀ :=
        (continuous_norm (E := E →L[ℝ] T × N)).continuousAt.comp hA_inv_cont
      have hev : ∀ᶠ u : T in 𝓝 u₀, ‖ContinuousLinearMap.inverse (A u)‖ < C :=
        hnorm.eventually (Iio_mem_nhds hlt)
      exact hev.mono fun _ hu => hu.le
  have hprod_nhds : W₁ ∈ 𝓝 (u₀, (0 : N)) := hW₁_open.mem_nhds hW₁_mem
  rw [nhds_prod_eq] at hprod_nhds
  obtain ⟨S₁, hS₁, S₂, hS₂, hS₁₂⟩ := Filter.mem_prod_iff.mp hprod_nhds
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU₁_nhds hS₁)
  obtain ⟨δ, hδ, hball₂⟩ := Metric.mem_nhds_iff.mp hS₂
  -- Choose η > 0 so that:
  -- (1) ball (f u₀) η ⊆ φ '' W₁
  -- (2) ball (f u₀) (2 * η) ⊆ V
  -- (3) ∀ q ∈ X' ∩ ball (f u₀) (2 * η), h q ∈ ball u₀ r₁
  -- (4) C * η < δ
  have hφW₁_open : IsOpen (φ '' W₁) :=
    φ.isOpen_image_of_subset_source hW₁_open (fun z hz => (hW₁_sub hz).1.1)
  have hfu₀_in_φW₁ : f u₀ ∈ φ '' W₁ := ⟨(u₀, 0), hW₁_mem, by simp [φ, Φ]⟩
  obtain ⟨η₁, hη₁, hball_φ⟩ := Metric.isOpen_iff.mp hφW₁_open (f u₀) hfu₀_in_φW₁
  have hfu₀_in_V : f u₀ ∈ X' ∩ V := by
    rw [← himg]; exact ⟨u₀, hu₀, rfl⟩
  obtain ⟨η₂, hη₂, hball_V⟩ := Metric.isOpen_iff.mp hV (f u₀) hfu₀_in_V.2
  have hh_pre : h ⁻¹' Metric.ball u₀ r₁ ∈ 𝓝[X' ∩ V] (f u₀) := by
    have h0 : Tendsto h (𝓝[X' ∩ V] (f u₀)) (𝓝 (h (f u₀))) := hh_cont (f u₀) hfu₀_in_V
    rw [hh_inv u₀ hu₀] at h0
    exact h0 (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁))
  rw [Metric.mem_nhdsWithin_iff] at hh_pre
  obtain ⟨η₃, hη₃, hball_h⟩ := hh_pre
  let η : ℝ := min (min η₁ (η₂ / 2)) (min (η₃ / 2) (δ / (2 * C)))
  have hη_pos : 0 < η := by positivity
  let ψ : E → T := fun y => (φ.symm y).1
  refine ⟨η, ψ, hη_pos, ?_, ?_, ?_⟩
  · have hsub : Metric.ball (f u₀) η ⊆ φ '' W₁ :=
      (Metric.ball_subset_ball (by
        have h1 : η ≤ min η₁ (η₂ / 2) := min_le_left _ _
        exact h1.trans (min_le_left _ _))).trans hball_φ
    exact contDiffOn_fst.comp (hφ_symm_smooth.mono hsub) fun y hy => Set.mem_univ _
  · intro y hy
    have hy_φ : y ∈ φ '' W₁ := hball_φ (Metric.ball_subset_ball
      ((min_le_left _ _).trans (min_le_left _ _)) hy)
    rcases hy_φ with ⟨z, hzW₁, rfl⟩
    have hleft : φ.symm (φ z) = z := φ.left_inv (hW₁_sub hzW₁).1.1
    simpa [ψ, hleft] using (hW₁_sub hzW₁).1.2.1
  · intro y hy p hp hmin
    have hdist_yp : ‖y - p‖ < η := by
      have hle : ‖y - p‖ ≤ ‖y - f u₀‖ := hmin (f u₀) hfu₀_in_V.1
      have hlt : ‖y - f u₀‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      exact hle.trans_lt hlt
    have hp_ball2 : p ∈ Metric.ball (f u₀) (2 * η) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hlt : ‖y - f u₀‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      calc ‖p - f u₀‖ = ‖(p - y) + (y - f u₀)‖ := by congr 1; abel
        _ ≤ ‖p - y‖ + ‖y - f u₀‖ := norm_add_le _ _
        _ = ‖y - p‖ + ‖y - f u₀‖ := by rw [norm_sub_rev]
        _ < η + η := add_lt_add hdist_yp hlt
        _ = 2 * η := by ring
    have hp_V : p ∈ V := hball_V (Metric.ball_subset_ball (by
      have h1 : η ≤ η₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith) hp_ball2)
    have hp_XV : p ∈ X' ∩ V := ⟨hp, hp_V⟩
    have hp_ball3 : p ∈ Metric.ball (f u₀) η₃ := Metric.ball_subset_ball (by
      have h1 : η ≤ η₃ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith) hp_ball2
    let u : T := h p
    have hu_ball : u ∈ Metric.ball u₀ r₁ := hball_h ⟨hp_ball3, hp_XV⟩
    have hu_prop := hball₁ hu_ball
    have hu_U : u ∈ U := hu_prop.1.1
    obtain ⟨eu, heu⟩ := hu_prop.1.2.1
    have hnorm_inv : ‖ContinuousLinearMap.inverse (A u)‖ ≤ C := hu_prop.1.2.2
    have hfu_eq : f u = p := by
      have hp_img : p ∈ f '' U := by rwa [himg]
      rcases hp_img with ⟨u', hu', rfl⟩
      rw [show u = u' from hh_inv u' hu']
    -- First-order optimality: y - p ⊥ range (fderiv ℝ f u)
    have hortho : ∀ v : T, ⟪y - p, fderiv ℝ f u v⟫ = 0 := by
      rw [← hfu_eq]
      exact inner_sub_nearest_eq_zero hU hu_U
        ((hf_smooth.contDiffAt (hU.mem_nhds hu_U)).differentiableAt (by simp [CInf]))
        (fun t ht => (himg.subset ⟨t, ht, rfl⟩).1) (by simpa [hfu_eq] using hmin)
    have hPyp : P u (y - p) = 0 := orthoProj_eq_zero_of_ortho hortho
    -- Solve A u (t, w) = y - p
    let z : T × N := eu.symm (y - p)
    have hAz : A u z = y - p := by
      rw [← heu]
      exact eu.apply_symm_apply _
    have hAz_expand : fderiv ℝ f u z.1 + ((z.2 : E) - P u (z.2 : E)) = y - p := by
      simpa [A] using hAz
    -- Apply P u to both sides to show z.1 = 0
    have hPz1 : P u (fderiv ℝ f u z.1) = 0 := by
      have h1 : P u (fderiv ℝ f u z.1 + ((z.2 : E) - P u (z.2 : E))) = P u (y - p) :=
        congrArg (P u) hAz_expand
      rw [map_add, hPyp] at h1
      have h2 : P u ((z.2 : E) - P u (z.2 : E)) = 0 :=
        orthoProj_eq_zero_of_ortho fun v => orthoProj_sub_inner_eq_zero (hinj u hu_U) (z.2 : E) v
      rw [h2, add_zero] at h1
      exact h1
    have hfz1 : fderiv ℝ f u z.1 = 0 := by
      rwa [orthoProj_apply_range (hinj u hu_U)] at hPz1
    have hz1 : z.1 = 0 := hinj u hu_U (by simpa using hfz1)
    have hnormal : (z.2 : E) - P u (z.2 : E) = y - p := by
      simpa [hfz1] using hAz_expand
    -- Bound ‖z.2‖ < δ
    have hz2_lt : z.2 ∈ Metric.ball (0 : N) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      have hinv_eq : ContinuousLinearMap.inverse (A u) = (eu.symm : E →L[ℝ] (T × N)) := by
        rw [← heu]; exact ContinuousLinearMap.inverse_equiv eu
      have hnorm_z : ‖z‖ ≤ C * ‖y - p‖ := by
        have h1 : ‖z‖ = ‖ContinuousLinearMap.inverse (A u) (y - p)‖ := by
          rw [hinv_eq]; rfl
        rw [h1]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hnorm_inv (norm_nonneg _))
      have hnorm_z2 : ‖z.2‖ ≤ ‖z‖ := le_max_right _ _
      have hCη : C * η < δ := by
        have h1 : η ≤ δ / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
        have h2 : C * η ≤ δ / 2 := by
          calc C * η ≤ C * (δ / (2 * C)) := mul_le_mul_of_nonneg_left h1 hC_pos.le
            _ = δ / 2 := by field_simp [hC_pos.ne']
        linarith
      calc ‖z.2‖ ≤ ‖z‖ := hnorm_z2
        _ ≤ C * ‖y - p‖ := hnorm_z
        _ < C * η := mul_lt_mul_of_pos_left hdist_yp hC_pos
        _ < δ := hCη
    -- Therefore (u, z.2) ∈ W₁ ⊆ φ.source and Φ (u, z.2) = y
    have huz_W₁ : (u, z.2) ∈ W₁ := hS₁₂ ⟨hu_prop.2, hball₂ hz2_lt⟩
    have huz_src : (u, z.2) ∈ φ.source := (hW₁_sub huz_W₁).1.1
    have hΦ_eq : φ (u, z.2) = y := by
      change Φ (u, z.2) = y
      simp only [Φ, hfu_eq, hnormal, add_sub_cancel]
    have hsymm : φ.symm y = (u, z.2) := by
      rw [← hΦ_eq, φ.left_inv huz_src]
    have hψy : ψ y = u := by simp [ψ, hsymm]
    rw [hψy, hfu_eq]

end TubularNeighborhood

/-- Global smooth tubular neighborhood retraction onto a smooth projective variety `X`,
defined on a finite union of open convex sets `U₀ = ⋃ i : Fin m, Q i`. -/
lemma exists_smooth_retraction {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    ∃ (m : ℕ) (Q : Fin m → Set (HSpace n)) (r : HSpace n → HSpace n),
      (∀ i, IsOpen (Q i)) ∧
      (∀ i, Convex ℝ (Q i)) ∧
      X ⊆ ⋃ i, Q i ∧
      ContDiffOn ℝ CInf r (⋃ i, Q i) ∧
      (∀ x ∈ X, r x = x) ∧
      (∀ y ∈ ⋃ i, Q i, r y ∈ X) ∧
      (∀ y ∈ ⋃ i, Q i, ∃ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ))
        (ψ : HSpace n → HChartSpace d),
        HolLiftInto X U g ∧ ψ y ∈ U ∧ ContDiffAt ℝ CInf ψ y ∧
        r =ᶠ[𝓝 y] fun z => projPt (g (ψ z))) := by
  classical
  let eE := toEucl n
  let eT := toChartEucl d
  let X' : Set (EuclSpace n) := eE '' X
  have hX_compact : IsCompact X := isCompact_of_projAlg hX.1
  have hX'_compact : IsCompact X' := hX_compact.image eE.continuous
  have hX'_nonempty : X'.Nonempty := hX.2.1.nonempty.image eE
  -- For every x' ∈ X', construct a local tubular chart on EuclSpace n
  have hloc : ∀ x' ∈ X',
      ∃ (η : ℝ) (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ))
        (ψ' : EuclSpace n → ChartEucl d),
        0 < η ∧ HolLiftInto X U g ∧
        ContDiffOn ℝ CInf ψ' (Metric.ball x' η) ∧
        (∀ y ∈ Metric.ball x' η, eT.symm (ψ' y) ∈ U) ∧
        (∀ y ∈ Metric.ball x' η, ∀ p ∈ X', (∀ q ∈ X', ‖y - p‖ ≤ ‖y - q‖) →
          p = eE (projPt (g (eT.symm (ψ' y))))) := by
    intro x' hx'
    rcases hx' with ⟨x, hxX, rfl⟩
    obtain ⟨U, V, g, h, hlift, hV, hxV, himg, hh_cont, hh_inv, hinj⟩ := hX.2.2 x hxX
    have hx_in_img : x ∈ (fun u => projPt (g u)) '' U := by
      rw [himg]; exact ⟨hxX, hxV⟩
    rcases hx_in_img with ⟨u₀, hu₀, hgu₀⟩
    let U' : Set (ChartEucl d) := eT.symm ⁻¹' U
    let V' : Set (EuclSpace n) := eE.symm ⁻¹' V
    let f' : ChartEucl d → EuclSpace n := fun u' => eE (projPt (g (eT.symm u')))
    let h' : EuclSpace n → ChartEucl d := fun y' => eT (h (eE.symm y'))
    have hU' : IsOpen U' := hlift.1.preimage eT.symm.continuous
    have hV' : IsOpen V' := hV.preimage eE.symm.continuous
    have hu₀' : eT u₀ ∈ U' := by simpa [U'] using hu₀
    have hf'_smooth : ContDiffOn ℝ CInf f' U' :=
      eE.contDiff.comp_contDiffOn ((contDiffOn_of_holLiftInto hlift).comp
        eT.symm.contDiff.contDiffOn (fun _ hu => hu))
    have himg' : f' '' U' = X' ∩ V' := by
      ext y'
      constructor
      · rintro ⟨u', hu', rfl⟩
        have hpg : projPt (g (eT.symm u')) ∈ X ∩ V := by
          rw [← himg]; exact ⟨eT.symm u', hu', rfl⟩
        exact ⟨⟨_, hpg.1, rfl⟩, by simpa [V', f'] using hpg.2⟩
      · rintro ⟨⟨z, hzX, rfl⟩, hzV'⟩
        have hzV : z ∈ V := by simpa [V'] using hzV'
        have hz_img : z ∈ (fun u => projPt (g u)) '' U := by
          rw [himg]; exact ⟨hzX, hzV⟩
        rcases hz_img with ⟨u, hu, rfl⟩
        exact ⟨eT u, by simpa [U'] using hu, by simp [f']⟩
    have hh'_cont : ContinuousOn h' (X' ∩ V') := by
      refine eT.continuous.comp_continuousOn (hh_cont.comp eE.symm.continuous.continuousOn ?_)
      rintro y' ⟨⟨z, hzX, rfl⟩, hzV'⟩
      exact ⟨by simpa using hzX, by simpa [V'] using hzV'⟩
    have hh'_inv : ∀ u' ∈ U', h' (f' u') = u' := by
      intro u' hu'
      simp only [h', f', ContinuousLinearEquiv.symm_apply_apply]
      rw [hh_inv (eT.symm u') hu', ContinuousLinearEquiv.apply_symm_apply]
    have hinj' : ∀ u' ∈ U', Function.Injective (fderiv ℝ f' u') := by
      intro u' hu'
      have hf_at : DifferentiableAt ℝ (fun t => projPt (g t)) (eT.symm u') :=
        ((contDiffOn_of_holLiftInto hlift).contDiffAt (hlift.1.mem_nhds hu')).differentiableAt
          (by simp [CInf])
      have hfd : fderiv ℝ f' u' =
          (eE : HSpace n →L[ℝ] EuclSpace n).comp
            ((fderiv ℝ (fun t => projPt (g t)) (eT.symm u')).comp
              (eT.symm : ChartEucl d →L[ℝ] HChartSpace d)) := by
        have h1 := eE.hasFDerivAt.comp (eT.symm u') hf_at.hasFDerivAt
        have h2 := h1.comp u' eT.symm.hasFDerivAt
        exact h2.fderiv
      rw [hfd]
      exact eE.injective.comp ((hinj (eT.symm u') hu').comp eT.symm.injective)
    obtain ⟨η, ψ', hη, hψ'_smooth, hψ'_U', hψ'_min⟩ :=
      local_tubular_chart hU' hV' hu₀' hf'_smooth himg' hh'_cont hh'_inv hinj'
    have hfu₀' : f' (eT u₀) = eE x := by simp [f', hgu₀]
    rw [hfu₀'] at hψ'_smooth hψ'_U' hψ'_min
    exact ⟨η, U, g, ψ', hη, hlift, hψ'_smooth, hψ'_U', hψ'_min⟩
  choose η U g ψ' hη hlift hψ'_smooth hψ'_U' hψ'_min using hloc
  -- Compactness finite subcover of X'
  have hcov : X' ⊆ ⋃ x' : X', Metric.ball x'.val (η x'.val x'.property) := by
    intro x' hx'
    exact Set.mem_iUnion.mpr ⟨⟨x', hx'⟩, Metric.mem_ball_self (hη x' hx')⟩
  obtain ⟨t, ht⟩ := hX'_compact.elim_finite_subcover
    (fun x' : X' => Metric.ball x'.val (η x'.val x'.property))
    (fun _ => Metric.isOpen_ball) hcov
  let eFin : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let c : Fin t.card → EuclSpace n := fun i => (eFin i).val.val
  let hc : ∀ i, c i ∈ X' := fun i => (eFin i).val.property
  let Q : Fin t.card → Set (HSpace n) := fun i => eE ⁻¹' Metric.ball (c i) (η (c i) (hc i))
  -- Global nearest point retraction on EuclSpace n
  have hex_near : ∀ y : EuclSpace n, ∃ p ∈ X', ∀ q ∈ X', ‖y - p‖ ≤ ‖y - q‖ := by
    intro y
    have hcont : ContinuousOn (fun q : EuclSpace n => ‖y - q‖) X' := by fun_prop
    obtain ⟨p, hpX', hpmin⟩ := hX'_compact.exists_isMinOn hX'_nonempty hcont
    exact ⟨p, hpX', fun q hq => hpmin hq⟩
  let r' : EuclSpace n → EuclSpace n := fun y => Classical.choose (hex_near y)
  have hr'_mem : ∀ y, r' y ∈ X' := fun y => (Classical.choose_spec (hex_near y)).1
  have hr'_min : ∀ y, ∀ q ∈ X', ‖y - r' y‖ ≤ ‖y - q‖ := fun y =>
    (Classical.choose_spec (hex_near y)).2
  have hr'_eq_local : ∀ i : Fin t.card, ∀ y ∈ Metric.ball (c i) (η (c i) (hc i)),
      r' y = eE (projPt (g (c i) (hc i) (eT.symm (ψ' (c i) (hc i) y)))) := fun i y hy =>
    hψ'_min (c i) (hc i) y hy (r' y) (hr'_mem y) (hr'_min y)
  let r : HSpace n → HSpace n := fun z => eE.symm (r' (eE z))
  have hr_local : ∀ i : Fin t.card, ∀ z ∈ Q i,
      r z = projPt (g (c i) (hc i) (eT.symm (ψ' (c i) (hc i) (eE z)))) := by
    intro i z hz
    simp only [r]
    rw [hr'_eq_local i (eE z) hz, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨t.card, Q, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Metric.isOpen_ball.preimage eE.continuous
  · intro i
    exact (convex_ball (c i) (η (c i) (hc i))).linear_preimage eE.toLinearMap
  · intro x hx
    have hx' : eE x ∈ ⋃ a ∈ t, Metric.ball a.val (η a.val a.property) := ht ⟨x, hx, rfl⟩
    simp only [Set.mem_iUnion] at hx' ⊢
    rcases hx' with ⟨a, ha, hball⟩
    refine ⟨eFin.symm ⟨a, ha⟩, ?_⟩
    simpa [Q, c] using hball
  · intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨i, hi⟩
    have hQi : IsOpen (Q i) := Metric.isOpen_ball.preimage eE.continuous
    let ψ_i : HSpace n → HChartSpace d := fun w => eT.symm (ψ' (c i) (hc i) (eE w))
    have hψi_smooth : ContDiffAt ℝ CInf ψ_i z :=
      eT.symm.contDiff.contDiffAt.comp z
        (((hψ'_smooth (c i) (hc i)).contDiffAt (Metric.isOpen_ball.mem_nhds hi)).comp z
          eE.contDiff.contDiffAt)
    have hpg_smooth : ContDiffAt ℝ CInf (fun w => projPt (g (c i) (hc i) (ψ_i w))) z := by
      have h1 : ContDiffAt ℝ CInf (fun u => projPt (g (c i) (hc i) u)) (ψ_i z) :=
        (contDiffOn_of_holLiftInto (hlift (c i) (hc i))).contDiffAt
          ((hlift (c i) (hc i)).1.mem_nhds (hψ'_U' (c i) (hc i) (eE z) hi))
      exact h1.comp z hψi_smooth
    have heq : r =ᶠ[𝓝 z] fun w => projPt (g (c i) (hc i) (ψ_i w)) := by
      filter_upwards [hQi.mem_nhds hi] with w hw
      exact hr_local i w hw
    exact (hpg_smooth.congr_of_eventuallyEq heq).contDiffWithinAt
  · intro x hx
    have h0 : ‖eE x - r' (eE x)‖ ≤ 0 := by
      simpa using hr'_min (eE x) (eE x) ⟨x, hx, rfl⟩
    have hsub0 : eE x - r' (eE x) = 0 := norm_le_zero_iff.mp h0
    have heq : r' (eE x) = eE x := (sub_eq_zero.mp hsub0).symm
    simp [r, heq]
  · intro y _
    rcases hr'_mem (eE y) with ⟨x, hxX, hxe⟩
    have : r y = x := by simp [r, ← hxe]
    rwa [this]
  · intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
    have hQi : IsOpen (Q i) := Metric.isOpen_ball.preimage eE.continuous
    let ψ_i : HSpace n → HChartSpace d := fun w => eT.symm (ψ' (c i) (hc i) (eE w))
    refine ⟨U (c i) (hc i), g (c i) (hc i), ψ_i, hlift (c i) (hc i),
      hψ'_U' (c i) (hc i) (eE y) hi, ?_, ?_⟩
    · exact eT.symm.contDiff.contDiffAt.comp y
        (((hψ'_smooth (c i) (hc i)).contDiffAt (Metric.isOpen_ball.mem_nhds hi)).comp y
          eE.contDiff.contDiffAt)
    · filter_upwards [hQi.mem_nhds hi] with w hw
      exact hr_local i w hw

/-! ### Section 3: Pullback of Forms, Closedness, and Period Preservation -/

section PullbackAndPeriods

/-- Pullback of an ambient `m`-form `ω` along a map `r`. -/
noncomputable def pullbackForm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} (r : E → F) (ω : AmbientForm F m) : AmbientForm E m :=
  fun x => (ω (r x)).compContinuousLinearMap (fderiv ℝ r x)

lemma contDiff_compContinuousLinearMap_pair {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (m : ℕ) :
    ContDiff ℝ CInf
      (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) => p.1.compContinuousLinearMap p.2) := by
  let bE := Module.finBasis ℝ E
  let bF := Module.finBasis ℝ F
  let IdxE := Fin m → Fin (Module.finrank ℝ E)
  let evE : (E [⋀^Fin m]→L[ℝ] ℂ) →ₗ[ℝ] (IdxE → ℂ) :=
    { toFun := fun A idx => A (fun i => bE (idx i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hevE_inj : Function.Injective evE := by
    intro A₁ A₂ h
    apply ContinuousAlternatingMap.ext
    intro v
    have h1 : A₁.toMultilinearMap = A₂.toMultilinearMap :=
      Module.Basis.ext_multilinear (fun _ => bE) fun idx => congrFun h idx
    exact congrArg (fun M => M v) h1
  obtain ⟨L_lin, hL_lin⟩ := evE.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hevE_inj)
  let L : (IdxE → ℂ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℂ) := L_lin.toContinuousLinearMap
  have hL_left : ∀ A : E [⋀^Fin m]→L[ℝ] ℂ, L (evE A) = A := fun A =>
    LinearMap.congr_fun hL_lin A
  have hev_eq : ∀ (p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F)) (idx : IdxE),
      evE (p.1.compContinuousLinearMap p.2) idx =
        ∑ k : Fin m → Fin (Module.finrank ℝ F),
          (∏ i : Fin m, bF.repr (p.2 (bE (idx i))) (k i)) • p.1 (fun i => bF (k i)) := by
    intro p idx
    change p.1 (fun i => p.2 (bE (idx i))) = _
    have hexp : (fun i : Fin m => p.2 (bE (idx i))) =
        fun i => ∑ j : Fin (Module.finrank ℝ F), bF.repr (p.2 (bE (idx i))) j • bF j := by
      ext i
      exact (bF.sum_repr (p.2 (bE (idx i)))).symm
    rw [hexp]
    have hml := p.1.toMultilinearMap.map_sum_finset
      (fun i j => bF.repr (p.2 (bE (idx i))) j • bF j)
      (fun _ => (Finset.univ : Finset (Fin (Module.finrank ℝ F))))
    change p.1.toMultilinearMap (fun i => ∑ j ∈ Finset.univ, bF.repr (p.2 (bE (idx i))) j • bF j) = _
    rw [hml]
    have hpi_univ : (Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset (Fin (Module.finrank ℝ F)))) = Finset.univ := by
      ext k; simp
    rw [hpi_univ]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact p.1.toMultilinearMap.map_smul_univ (fun i => bF.repr (p.2 (bE (idx i))) (k i)) (fun i => bF (k i))
  have hcomp_smooth : ContDiff ℝ CInf
      (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) => evE (p.1.compContinuousLinearMap p.2)) := by
    rw [contDiff_pi]
    intro idx
    have heq_idx : (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) =>
        evE (p.1.compContinuousLinearMap p.2) idx) =
        fun p => ∑ k : Fin m → Fin (Module.finrank ℝ F),
          (∏ i : Fin m, bF.repr (p.2 (bE (idx i))) (k i)) • p.1 (fun i => bF (k i)) :=
      funext fun p => hev_eq p idx
    rw [heq_idx]
    refine ContDiff.sum fun k _ => ?_
    have hprod : ContDiff ℝ CInf (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) =>
        ∏ i ∈ (Finset.univ : Finset (Fin m)), bF.repr (p.2 (bE (idx i))) (k i)) := by
      classical
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simpa using (contDiff_const (c := (1 : ℝ)))
      | insert a s ha ih =>
        have hstep : (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) =>
            ∏ i ∈ insert a s, bF.repr (p.2 (bE (idx i))) (k i)) =
            fun p => bF.repr (p.2 (bE (idx a))) (k a) *
              ∏ i ∈ s, bF.repr (p.2 (bE (idx i))) (k i) := by
          ext p; exact Finset.prod_insert ha
        rw [hstep]
        let coord : F →L[ℝ] ℝ := (bF.coord (k a)).toContinuousLinearMap
        let ev_g : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (bE (idx a))
        exact ((coord.comp ev_g).contDiff.comp contDiff_snd).mul ih
    have hval : ContDiff ℝ CInf (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) =>
        p.1 (fun i => bF (k i))) :=
      (ContinuousAlternatingMap.apply ℝ F ℂ (fun i => bF (k i))).contDiff.comp contDiff_fst
    exact hprod.smul hval
  have heq : (fun p : (F [⋀^Fin m]→L[ℝ] ℂ) × (E →L[ℝ] F) => p.1.compContinuousLinearMap p.2) =
      fun p => L (evE (p.1.compContinuousLinearMap p.2)) := by
    ext p v; rw [hL_left]
  rw [heq]
  exact L.contDiff.comp hcomp_smooth

lemma contDiffOn_fderiv_of_contDiffOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} (hU : IsOpen U) (hf : ContDiffOn ℝ CInf f U) :
    ContDiffOn ℝ CInf (fderiv ℝ f) U := by
  refine contDiffOn_infty.mpr fun r => ?_
  have hle : (((r : ℕ∞) + 1 : ℕ∞) : WithTop ℕ∞) ≤ CInf := WithTop.coe_le_coe.mpr le_top
  have hr : ContDiffOn ℝ ((r : ℕ∞) + 1) f U := by
    simpa using hf.of_le hle
  exact (hr.fderivWithin hU.uniqueDiffOn (by simp)).congr fun u hu =>
    (fderivWithin_of_isOpen hU hu).symm

lemma contDiffOn_pullbackForm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {m : ℕ} {U : Set E} {V : Set F} {r : E → F} {ω : AmbientForm F m}
    (hU : IsOpen U) (hr : ContDiffOn ℝ CInf r U)
    (hmaps : Set.MapsTo r U V) (hω : ContDiffOn ℝ CInf ω V) :
    ContDiffOn ℝ CInf (pullbackForm r ω) U := by
  have h1 : ContDiffOn ℝ CInf (fun x => ω (r x)) U := hω.comp hr hmaps
  have h2 : ContDiffOn ℝ CInf (fderiv ℝ r) U := contDiffOn_fderiv_of_contDiffOn hU hr
  exact (contDiff_compContinuousLinearMap_pair (E := E) (F := F) m).comp_contDiffOn (h1.prodMk h2)

lemma minSmoothness_two_le_CInf : minSmoothness ℝ 2 ≤ CInf := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr le_top

lemma extDeriv_pullbackForm_eq_zero {n d k : ℕ} {X : Set (HSpace n)} {U₀ : Set (HSpace n)}
    {r : HSpace n → HSpace n} {ω : AmbientForm (HSpace n) (2 * k)}
    (hU₀ : IsOpen U₀) (hr_smooth : ContDiffOn ℝ CInf r U₀)
    (hr_local : ∀ y ∈ U₀, ∃ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ))
      (ψ : HSpace n → HChartSpace d),
      HolLiftInto X U g ∧ ψ y ∈ U ∧ ContDiffAt ℝ CInf ψ y ∧
      r =ᶠ[𝓝 y] fun z => projPt (g (ψ z)))
    (hω : OffDiagonalTest X d k ω) :
    ∀ y ∈ U₀, extDeriv (pullbackForm r ω) y = 0 := by
  intro y hy
  have hω_smooth : ContDiff ℝ CInf ω := contDiff_infty.mpr fun m => hω.1 m
  have hω_diff : DifferentiableAt ℝ ω (r y) :=
    hω_smooth.contDiffAt.differentiableAt (by simp [CInf])
  have hr_at : ContDiffAt ℝ CInf r y := hr_smooth.contDiffAt (hU₀.mem_nhds hy)
  have hpb := extDeriv_pullback (r := CInf) hω_diff hr_at minSmoothness_two_le_CInf
  obtain ⟨U, g, ψ, hlift, hψy, hψ_smooth, hreq⟩ := hr_local y hy
  have hpg_diff : DifferentiableAt ℝ (fun t => projPt (g t)) (ψ y) :=
    ((contDiffOn_of_holLiftInto hlift).contDiffAt (hlift.1.mem_nhds hψy)).differentiableAt
      (by simp [CInf])
  have hψ_diff : DifferentiableAt ℝ ψ y := hψ_smooth.differentiableAt (by simp [CInf])
  have hry : r y = projPt (g (ψ y)) := hreq.self_of_nhds
  have hfderiv_r : fderiv ℝ r y =
      (fderiv ℝ (fun t => projPt (g t)) (ψ y)).comp (fderiv ℝ ψ y) := by
    rw [hreq.fderiv_eq]
    exact (hpg_diff.hasFDerivAt.comp y hψ_diff.hasFDerivAt).fderiv
  obtain ⟨_, a, b, hab, hne, htest⟩ := hω
  ext v
  change (extDeriv (fun x => (ω (r x)).compContinuousLinearMap (fderiv ℝ r x)) y) v = 0
  rw [hpb]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, hry, hfderiv_r]
  exact (htest U g hlift (ψ y) hψy).1 (fun j => fderiv ℝ ψ y (v j))

/-- The open standard `m`-simplex in `Param m = Fin m → ℝ`. -/
def openSimplex (m : ℕ) : Set (Param m) :=
  {u | (∀ i, 0 < u i) ∧ ∑ i, u i < 1}

lemma openSimplex_isOpen (m : ℕ) : IsOpen (openSimplex m) := by
  have h1 : IsOpen {u : Param m | ∀ i, 0 < u i} := by
    have : {u : Param m | ∀ i, 0 < u i} = ⋂ i : Fin m, {u : Param m | 0 < u i} := by
      ext u; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have h2 : IsOpen {u : Param m | ∑ i, u i < 1} :=
    isOpen_lt (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
  exact h1.inter h2

lemma openSimplex_subset_stdSimplex (m : ℕ) : openSimplex m ⊆ stdSimplex m := fun _ hu =>
  ⟨fun i => (hu.1 i).le, hu.2.le⟩

lemma volume_hyperplane_coord_eq_zero (m : ℕ) (i : Fin m) :
    volume {u : Param m | u i = 0} = 0 := by
  let S : Submodule ℝ (Param m) := LinearMap.ker (LinearMap.proj i)
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have hmem : Pi.single i (1 : ℝ) ∈ S := by rw [htop]; trivial
    simp [S] at hmem
  exact Measure.addHaar_submodule volume S hS_ne

lemma volume_hyperplane_sum_eq_one {m : ℕ} (hm : 1 ≤ m) :
    volume {u : Param m | ∑ i, u i = 1} = 0 := by
  let S : Submodule ℝ (Param m) :=
    LinearMap.ker (∑ i : Fin m, LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i)
  have hS_ne : S ≠ ⊤ := by
    intro htop
    let e0 : Param m := Pi.single ⟨0, hm⟩ (1 : ℝ)
    have hmem : e0 ∈ S := by rw [htop]; trivial
    have hsum : ∑ i : Fin m, e0 i = 0 := by
      simpa [S, LinearMap.sum_apply] using hmem
    have h1 : ∑ i : Fin m, e0 i = 1 := by simp [e0]
    linarith
  let e0 : Param m := Pi.single ⟨0, hm⟩ (1 : ℝ)
  have heq : {u : Param m | ∑ i, u i = 1} = (fun u => u + (-e0)) ⁻¹' (S : Set (Param m)) := by
    ext u
    simp only [Set.mem_preimage, SetLike.mem_coe, S, LinearMap.mem_ker, LinearMap.sum_apply,
      LinearMap.proj_apply, Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Set.mem_ofPred_eq]
    have h1 : ∑ i : Fin m, e0 i = 1 := by simp [e0]
    rw [h1]
    constructor <;> intro h <;> linarith
  rw [heq, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume S hS_ne

lemma stdSimplex_ae_eq_openSimplex {m : ℕ} (hm : 1 ≤ m) :
    (stdSimplex m : Set (Param m)) =ᵐ[volume] openSimplex m := by
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · have hsub : stdSimplex m \ openSimplex m ⊆
        (⋃ i : Fin m, {u : Param m | u i = 0}) ∪ {u : Param m | ∑ i, u i = 1} := by
      intro u ⟨hu_std, hu_not⟩
      by_cases hsum : ∑ i, u i = 1
      · exact Or.inr hsum
      · left
        have hlt : ∑ i, u i < 1 := lt_of_le_of_ne hu_std.2 hsum
        have hnotall : ¬ ∀ i, 0 < u i := fun hall => hu_not ⟨hall, hlt⟩
        push Not at hnotall
        obtain ⟨i, hi⟩ := hnotall
        exact Set.mem_iUnion.mpr ⟨i, le_antisymm hi (hu_std.1 i)⟩
    refine measure_mono_null hsub (measure_union_null ?_ (volume_hyperplane_sum_eq_one hm))
    exact measure_iUnion_null fun i => volume_hyperplane_coord_eq_zero m i
  · rw [Set.sdiff_eq_empty.mpr (openSimplex_subset_stdSimplex m), measure_empty]

/-- Map an affine point `u ∈ stdSimplex m` to the barycentric simplex `BarySimplex m`. -/
def affineToBary {m : ℕ} (u : Param m) (hu : u ∈ stdSimplex m) : BarySimplex m :=
  ⟨Fin.cons (1 - ∑ i, u i) u, by
    refine ⟨?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using sub_nonneg.mpr hu.2
      · simpa using hu.1 i
    · rw [Fin.sum_univ_succ]
      simp⟩

lemma simplexExtension_mem_of_chainIn {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {s : Simplex m E} (hsX : ∀ t, s t ∈ X) (hsm : IsSmoothSimplex s)
    {u : Param m} (hu : u ∈ stdSimplex m) :
    simplexExtension s u ∈ X := by
  have hspec := Classical.choose_spec hsm
  have hEq : simplexExtension s = Classical.choose hsm := by
    simp [simplexExtension, hsm]
  rw [hEq]
  have hb := hspec.2 (affineToBary u hu)
  have harg : (fun i : Fin m => (affineToBary u hu).val i.succ) = u := by
    ext i; simp [affineToBary]
  rw [harg] at hb
  rw [hb]
  exact hsX (affineToBary u hu)

lemma simplexExtension_contDiff {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Simplex m E} (hsm : IsSmoothSimplex s) :
    ContDiff ℝ CInf (simplexExtension s) := by
  have hspec := Classical.choose_spec hsm
  have hEq : simplexExtension s = Classical.choose hsm := by
    simp [simplexExtension, hsm]
  rw [hEq]
  exact contDiff_infty.mpr fun r => hspec.1 r

lemma simplexPeriod_pullbackForm_eq {n m : ℕ} (hm : 1 ≤ m) {X U₀ : Set (HSpace n)}
    {r : HSpace n → HSpace n} (hU₀ : IsOpen U₀) (hXU₀ : X ⊆ U₀)
    (hr_smooth : ContDiffOn ℝ CInf r U₀) (hr_id : ∀ x ∈ X, r x = x)
    (ω : AmbientForm (HSpace n) m) {s : Simplex m (HSpace n)}
    (hsX : ∀ t, s t ∈ X) (hsm : IsSmoothSimplex s) :
    simplexPeriod (pullbackForm r ω) s = simplexPeriod ω s := by
  dsimp only [simplexPeriod]
  let g := simplexExtension s
  change (∫ t in stdSimplex m, (pullbackForm r ω) (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ)))) =
    ∫ t in stdSimplex m, ω (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ)))
  rw [setIntegral_congr_set (stdSimplex_ae_eq_openSimplex hm),
    setIntegral_congr_set (stdSimplex_ae_eq_openSimplex hm)]
  refine setIntegral_congr_fun (openSimplex_isOpen m).measurableSet fun u hu => ?_
  have hgu_X : g u ∈ X := simplexExtension_mem_of_chainIn hsX hsm (openSimplex_subset_stdSimplex m hu)
  have hrg_eq : (fun v => r (g v)) =ᶠ[𝓝 u] g := by
    filter_upwards [(openSimplex_isOpen m).mem_nhds hu] with v hv
    exact hr_id _ (simplexExtension_mem_of_chainIn hsX hsm (openSimplex_subset_stdSimplex m hv))
  have hr_diff : DifferentiableAt ℝ r (g u) :=
    (hr_smooth.contDiffAt (hU₀.mem_nhds (hXU₀ hgu_X))).differentiableAt (by simp [CInf])
  have hg_diff : DifferentiableAt ℝ g u :=
    (simplexExtension_contDiff hsm).contDiffAt.differentiableAt (by simp [CInf])
  have hcomp_fd : (fderiv ℝ r (g u)).comp (fderiv ℝ g u) = fderiv ℝ g u := by
    rw [← (hr_diff.hasFDerivAt.comp u hg_diff.hasFDerivAt).fderiv]
    exact hrg_eq.fderiv_eq
  simp only [pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply, hr_id _ hgu_X]
  congr 1
  funext i
  change ((fderiv ℝ r (g u)).comp (fderiv ℝ g u)) (Pi.single i (1 : ℝ)) = _
  rw [hcomp_fd]

lemma period_pullbackForm_eq {n m : ℕ} (hm : 1 ≤ m) {X U₀ : Set (HSpace n)}
    {r : HSpace n → HSpace n} (hU₀ : IsOpen U₀) (hXU₀ : X ⊆ U₀)
    (hr_smooth : ContDiffOn ℝ CInf r U₀) (hr_id : ∀ x ∈ X, r x = x)
    (ω : AmbientForm (HSpace n) m) {c : Chain m (HSpace n)}
    (hcX : ChainIn X c) (hcsm : IsSmoothChain c) :
    period (pullbackForm r ω) c = period ω c := by
  simp only [period, Finsupp.sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hcs : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  rw [simplexPeriod_pullbackForm_eq hm hU₀ hXU₀ hr_smooth hr_id ω (hcX s hcs) (hcsm s hcs)]

end PullbackAndPeriods

/-! ### Section 4: de Rham Cohomology, Poincaré Lemma, Partition of Unity & Mayer–Vietoris -/

section DeRhamCohomology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma extDeriv_zero_apply {q : ℕ} (x : E) : extDeriv (0 : AmbientForm E q) x = 0 := by
  ext v
  change (extDeriv (fun _ : E => (0 : E [⋀^Fin q]→L[ℝ] ℂ)) x) v = 0
  rw [extDeriv_apply (differentiableAt_const (0 : E [⋀^Fin q]→L[ℝ] ℂ))]
  simp

omit [FiniteDimensional ℝ E] in
lemma contDiffOn_const_csmul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] {V : Set E} {f : E → F}
    (c : ℂ) (hf : ContDiffOn ℝ CInf f V) :
    ContDiffOn ℝ CInf (fun y => c • f y) V :=
  ((c • ContinuousLinearMap.id ℂ F).restrictScalars ℝ).contDiff.comp_contDiffOn hf

omit [FiniteDimensional ℝ E] in
lemma extDeriv_csmul {q : ℕ} (c : ℂ) {ω : AmbientForm E q} {x : E}
    (hω : DifferentiableAt ℝ ω x) :
    extDeriv (fun y => c • ω y) x = c • extDeriv ω x := by
  ext v
  have hsm : DifferentiableAt ℝ (fun y => c • ω y) x :=
    ((c • ContinuousLinearMap.id ℂ (E [⋀^Fin q]→L[ℝ] ℂ)).restrictScalars ℝ).differentiableAt.comp x hω
  rw [extDeriv_apply hsm]
  rw [ContinuousAlternatingMap.smul_apply, extDeriv_apply hω, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : DifferentiableAt ℝ (fun y => ω y (i.removeNth v)) x :=
    (ContinuousAlternatingMap.apply ℝ E ℂ (i.removeNth v)).differentiableAt.comp x hω
  have h2 : fderiv ℝ (fun y => c • ω y (i.removeNth v)) x =
      c • fderiv ℝ (fun y => ω y (i.removeNth v)) x := by
    have hmul : HasFDerivAt (fun z : ℂ => c • z)
        ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) (ω x (i.removeNth v)) :=
      ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).hasFDerivAt
    have hcomp := hmul.comp x h1.hasFDerivAt
    change fderiv ℝ ((fun z : ℂ => c • z) ∘ fun y => ω y (i.removeNth v)) x = _
    rw [hcomp.fderiv]
    ext w
    simp
  change ((-1 : ℤ) ^ i.val) • fderiv ℝ (fun y => c • ω y (i.removeNth v)) x (v i) =
    c • (((-1 : ℤ) ^ i.val) • fderiv ℝ (fun y => ω y (i.removeNth v)) x (v i))
  rw [h2, smul_apply, smul_comm]

/-- A smooth closed `q`-form on an open set `V ⊆ E`, bundled as a structure to avoid
typeclass diamonds on `ContinuousAlternatingMap`. -/
structure ClosedForm (V : TopologicalSpace.Opens E) (q : ℕ) where
  val : AmbientForm E q
  smooth : ContDiffOn ℝ CInf val V
  closed : ∀ x ∈ V, extDeriv val x = 0

omit [FiniteDimensional ℝ E] in
lemma ClosedForm.ext {V : TopologicalSpace.Opens E} {q : ℕ}
    {a b : ClosedForm V q} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

noncomputable instance instAddCommGroupClosedForm (V : TopologicalSpace.Opens E) (q : ℕ) :
    AddCommGroup (ClosedForm V q) where
  zero := ⟨0, contDiffOn_const, fun x _ => extDeriv_zero_apply x⟩
  add a b := ⟨a.val + b.val, a.smooth.add b.smooth, fun x hx => by
    have hd1 : DifferentiableAt ℝ a.val x := (a.smooth.contDiffAt (V.isOpen.mem_nhds hx)).differentiableAt (by simp [CInf])
    have hd2 : DifferentiableAt ℝ b.val x := (b.smooth.contDiffAt (V.isOpen.mem_nhds hx)).differentiableAt (by simp [CInf])
    rw [extDeriv_add hd1 hd2, a.closed x hx, b.closed x hx, add_zero]⟩
  neg a := ⟨-a.val, a.smooth.neg, fun x hx => by
    have hd : DifferentiableAt ℝ a.val x := (a.smooth.contDiffAt (V.isOpen.mem_nhds hx)).differentiableAt (by simp [CInf])
    have hneg : (-a.val) = fun y => (-1 : ℂ) • a.val y := by ext y v; simp
    rw [hneg, extDeriv_csmul (-1 : ℂ) hd, a.closed x hx, smul_zero]⟩
  sub a b := ⟨a.val - b.val, a.smooth.sub b.smooth, fun x hx => by
    have hd1 : DifferentiableAt ℝ a.val x := (a.smooth.contDiffAt (V.isOpen.mem_nhds hx)).differentiableAt (by simp [CInf])
    have hd2 : DifferentiableAt ℝ b.val x := (b.smooth.contDiffAt (V.isOpen.mem_nhds hx)).differentiableAt (by simp [CInf])
    have hd2' : DifferentiableAt ℝ (fun y => (-1 : ℂ) • b.val y) x :=
      (((-1 : ℂ) • ContinuousLinearMap.id ℂ (E [⋀^Fin q]→L[ℝ] ℂ)).restrictScalars ℝ).differentiableAt.comp x hd2
    have hsub : (a.val - b.val) = fun y => a.val y + (-1 : ℂ) • b.val y := by ext y v; simp [sub_eq_add_neg]
    rw [hsub, extDeriv_fun_add hd1 hd2', extDeriv_csmul (-1 : ℂ) hd2,
      a.closed x hx, b.closed x hx, smul_zero, add_zero]⟩
  nsmul n a := ⟨fun y => (n : ℂ) • a.val y, contDiffOn_const_csmul (n : ℂ) a.smooth, fun x hx => by
    have hd : DifferentiableAt ℝ a.val x := (a.smooth.contDiffAt (V.isOpen.mem_nhds hx)).differentiableAt (by simp [CInf])
    rw [extDeriv_csmul (n : ℂ) hd, a.closed x hx, smul_zero]⟩
  zsmul z a := ⟨fun y => (z : ℂ) • a.val y, contDiffOn_const_csmul (z : ℂ) a.smooth, fun x hx => by
    have hd : DifferentiableAt ℝ a.val x := (a.smooth.contDiffAt (V.isOpen.mem_nhds hx)).differentiableAt (by simp [CInf])
    rw [extDeriv_csmul (z : ℂ) hd, a.closed x hx, smul_zero]⟩
  add_assoc a b c := ClosedForm.ext (add_assoc a.val b.val c.val)
  zero_add a := ClosedForm.ext (zero_add a.val)
  add_zero a := ClosedForm.ext (add_zero a.val)
  add_comm a b := ClosedForm.ext (add_comm a.val b.val)
  neg_add_cancel a := ClosedForm.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := ClosedForm.ext (sub_eq_add_neg a.val b.val)
  nsmul_zero a := ClosedForm.ext (by ext y v; change ((0 : ℕ) : ℂ) * a.val y v = 0; simp)
  nsmul_succ n a := ClosedForm.ext (by
    ext y v
    change (((n + 1 : ℕ) : ℂ) * a.val y v) = ((n : ℂ) * a.val y v + a.val y v)
    push_cast; ring)
  zsmul_zero' a := ClosedForm.ext (by ext y v; change ((0 : ℤ) : ℂ) * a.val y v = 0; simp)
  zsmul_succ' n a := ClosedForm.ext (by
    ext y v
    change (((Int.ofNat n.succ : ℤ) : ℂ) * a.val y v) = (((Int.ofNat n : ℤ) : ℂ) * a.val y v + a.val y v)
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_succ]
    push_cast
    ring)
  zsmul_neg' n a := ClosedForm.ext (by
    ext y v
    change (((Int.negSucc n : ℤ) : ℂ) * a.val y v) = -(((Int.ofNat (n + 1) : ℤ) : ℂ) * a.val y v)
    simp only [Int.cast_negSucc, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]
    push_cast
    ring)

noncomputable instance instModuleClosedForm (V : TopologicalSpace.Opens E) (q : ℕ) :
    Module ℂ (ClosedForm V q) where
  smul c a := ⟨fun y => c • a.val y, contDiffOn_const_csmul c a.smooth, fun x hx => by
    have hd : DifferentiableAt ℝ a.val x := (a.smooth.contDiffAt (V.isOpen.mem_nhds hx)).differentiableAt (by simp [CInf])
    rw [extDeriv_csmul c hd, a.closed x hx, smul_zero]⟩
  one_smul a := ClosedForm.ext (by ext y v; change (1 : ℂ) * a.val y v = a.val y v; ring)
  mul_smul c₁ c₂ a := ClosedForm.ext (by ext y v; change (c₁ * c₂) * a.val y v = c₁ * (c₂ * a.val y v); ring)
  smul_zero c := ClosedForm.ext (by ext y v; change c * 0 = 0; ring)
  smul_add c a b := ClosedForm.ext (by ext y v; change c * (a.val y v + b.val y v) = c * a.val y v + c * b.val y v; ring)
  add_smul c₁ c₂ a := ClosedForm.ext (by ext y v; change (c₁ + c₂) * a.val y v = c₁ * a.val y v + c₂ * a.val y v; ring)
  zero_smul a := ClosedForm.ext (by ext y v; change (0 : ℂ) * a.val y v = 0; ring)

/-- Predicate asserting a `q`-form is exact on an open set `V`. -/
def IsExactOn (V : TopologicalSpace.Opens E) : (q : ℕ) → AmbientForm E q → Prop
  | 0, ω => Set.EqOn ω 0 V
  | p + 1, ω => ∃ α : AmbientForm E p, ContDiffOn ℝ CInf α V ∧ Set.EqOn ω (extDeriv α) V

/-- Submodule of exact `q`-forms inside `ClosedForm V q`. -/
def ExactSubmodule (V : TopologicalSpace.Opens E) (q : ℕ) : Submodule ℂ (ClosedForm V q) where
  carrier := {ω | IsExactOn V q ω.val}
  zero_mem' := by
    cases q with
    | zero => exact fun _ _ => rfl
    | succ p => exact ⟨0, contDiffOn_const, fun x _ => (extDeriv_zero_apply x).symm⟩
  add_mem' := by
    intro a b ha hb
    cases q with
    | zero => exact fun x hx => by change a.val x + b.val x = 0; simp [ha hx, hb hx]
    | succ p =>
      rcases ha with ⟨α₁, hα₁, e₁⟩
      rcases hb with ⟨α₂, hα₂, e₂⟩
      refine ⟨α₁ + α₂, hα₁.add hα₂, fun x hx => ?_⟩
      have hd1 : DifferentiableAt ℝ α₁ x :=
        (hα₁.contDiffAt (V.isOpen.mem_nhds hx)).differentiableAt (by simp [CInf])
      have hd2 : DifferentiableAt ℝ α₂ x :=
        (hα₂.contDiffAt (V.isOpen.mem_nhds hx)).differentiableAt (by simp [CInf])
      change a.val x + b.val x = extDeriv (α₁ + α₂) x
      rw [extDeriv_add hd1 hd2, e₁ hx, e₂ hx]
  smul_mem' := by
    intro c a ha
    cases q with
    | zero =>
      exact fun x hx => by
        ext v
        change c * a.val x v = 0
        have h0 : a.val x v = 0 := congrArg (fun A => A v) (ha hx)
        rw [h0, mul_zero]
    | succ p =>
      rcases ha with ⟨α, hα, e⟩
      refine ⟨fun y => c • α y, contDiffOn_const_csmul c hα, fun x hx => ?_⟩
      have hd : DifferentiableAt ℝ α x :=
        (hα.contDiffAt (V.isOpen.mem_nhds hx)).differentiableAt (by simp [CInf])
      change c • a.val x = extDeriv (fun y => c • α y) x
      rw [extDeriv_csmul c hd, e hx]

omit [FiniteDimensional ℝ E] in
lemma contDiffOn_extDeriv {V : TopologicalSpace.Opens E} {p : ℕ} {α : AmbientForm E p}
    (hα : ContDiffOn ℝ CInf α V) :
    ContDiffOn ℝ CInf (extDeriv α) V := by
  have hf : ContDiffOn ℝ CInf (fderiv ℝ α) V := contDiffOn_fderiv_of_contDiffOn V.isOpen hα
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ (n := p)).contDiff.comp_contDiffOn hf

omit [FiniteDimensional ℝ E] in
lemma eqOn_zero_isExactOn {V : TopologicalSpace.Opens E} {q : ℕ} {ω : AmbientForm E q}
    (hω : Set.EqOn ω 0 V) : IsExactOn V q ω := by
  cases q with
  | zero => exact hω
  | succ p => exact ⟨0, contDiffOn_const, fun x hx => by rw [hω hx]; exact (extDeriv_zero_apply x).symm⟩

/-- de Rham cohomology `H^q_{dR}(V; ℂ)` of an open subset `V ⊆ E`. -/
abbrev dRCohomology (V : TopologicalSpace.Opens E) (q : ℕ) :=
  ClosedForm V q ⧸ ExactSubmodule V q

/-- Restriction map on de Rham cohomology along an inclusion `V ≤ U` of open sets. -/
noncomputable def dRRestrict {U V : TopologicalSpace.Opens E} (hVU : V ≤ U) (q : ℕ) :
    dRCohomology U q →ₗ[ℂ] dRCohomology V q :=
  Submodule.mapQ
    (ExactSubmodule U q)
    (ExactSubmodule V q)
    { toFun := fun ω => ⟨ω.val, ω.smooth.mono hVU, fun x hx => ω.closed x (hVU hx)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by
      intro ω hω
      cases q with
      | zero => exact fun x hx => hω (hVU hx)
      | succ p =>
        rcases hω with ⟨α, hα, hEq⟩
        exact ⟨α, hα.mono hVU, fun x hx => hEq (hVU hx)⟩)

omit [FiniteDimensional ℝ E] in
lemma dRRestrict_mk {U V : TopologicalSpace.Opens E} (hVU : V ≤ U) (q : ℕ)
    (ω : ClosedForm U q) :
    dRRestrict hVU q (Submodule.Quotient.mk ω) =
      Submodule.Quotient.mk ⟨ω.val, ω.smooth.mono hVU, fun x hx => ω.closed x (hVU hx)⟩ :=
  rfl

/-! #### Section 4A: Parametric integral smoothness & Poincaré Lemma -/

lemma continuousOn_intervalIntegral_Icc {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set E} {G : ℝ × E → F} (hU : IsOpen U)
    (hG : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ U, ContinuousAt G (t, x)) :
    ContinuousOn (fun x => ∫ t in (0 : ℝ)..1, G (t, x)) U := by
  intro x₀ hx₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let δ : ℝ := ρ / 2
  have hδ : 0 < δ := by positivity
  have hcb_sub : Metric.closedBall x₀ δ ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp [δ]; linarith)).trans hball
  have hG_cont_prod : ContinuousOn G (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall x₀ δ) :=
    fun p hp => (hG p.1 hp.1 p.2 (hcb_sub hp.2)).continuousWithinAt
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall x₀ δ) :=
    isCompact_Icc.prod (isCompact_closedBall x₀ δ)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hG_cont_prod
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hIoc_fin : μ Set.univ < ⊤ := by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure μ := ⟨hIoc_fin⟩
  have hcont_at : ContinuousAt (fun x => ∫ t, G (t, x) ∂μ) x₀ := by
    refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => max M 0) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Metric.closedBall_mem_nhds x₀ hδ] with x hx
      have hc : ContinuousOn (fun t : ℝ => G (t, x)) (Set.Icc 0 1) :=
        hG_cont_prod.comp (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, hx⟩
      exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [Metric.closedBall_mem_nhds x₀ hδ] with x hx
      refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
      exact (hM (t, x) ⟨Set.Ioc_subset_Icc_self ht, hx⟩).trans (le_max_left M 0)
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
      exact (hG t (Set.Ioc_subset_Icc_self ht) x₀ hx₀).comp (continuousAt_const.prodMk continuousAt_id)
  have heq : (fun x => ∫ t in (0 : ℝ)..1, G (t, x)) = fun x => ∫ t, G (t, x) ∂μ := by
    ext x
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [heq]
  exact hcont_at.continuousWithinAt

lemma hasFDerivAt_intervalIntegral_Icc {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set E} {G : ℝ × E → F} {x₀ : E} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hG : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ U, ContDiffAt ℝ 1 G (t, x)) :
    HasFDerivAt (fun x => ∫ t in (0 : ℝ)..1, G (t, x))
      (∫ t in (0 : ℝ)..1, (fderiv ℝ G (t, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x₀ := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let δ : ℝ := ρ / 2
  have hδ : 0 < δ := by positivity
  have hcb_sub : Metric.closedBall x₀ δ ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp [δ]; linarith)).trans hball
  let G' : E → ℝ → (E →L[ℝ] F) := fun x t =>
    (fderiv ℝ G (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hG_cont_prod : ContinuousOn G (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall x₀ δ) :=
    fun p hp => (hG p.1 hp.1 p.2 (hcb_sub hp.2)).continuousAt.continuousWithinAt
  have hG'_cont_prod : ContinuousOn (fun p : ℝ × E => (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ E))
      (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall x₀ δ) := by
    intro p hp
    have hfd_cont : ContinuousAt (fderiv ℝ G) p :=
      (hG p.1 hp.1 p.2 (hcb_sub hp.2)).continuousAt_fderiv one_ne_zero
    exact (((ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip
      (ContinuousLinearMap.inr ℝ ℝ E)).continuous.continuousAt.comp hfd_cont).continuousWithinAt
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall x₀ δ) :=
    isCompact_Icc.prod (isCompact_closedBall x₀ δ)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hG'_cont_prod
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hIoc_fin : μ Set.univ < ⊤ := by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure μ := ⟨hIoc_fin⟩
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x t => G (t, x))
    (F' := G') (bound := fun _ => max M 0) (μ := μ)
    (Metric.closedBall_mem_nhds x₀ hδ)
    (Filter.eventually_of_mem (Metric.closedBall_mem_nhds x₀ hδ) fun x hx =>
      ((hG_cont_prod.comp (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, hx⟩).mono
        Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((hG_cont_prod.comp (continuousOn_id.prodMk continuousOn_const) fun t ht =>
      ⟨ht, Metric.mem_closedBall_self hδ.le⟩).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (((hG'_cont_prod.comp (continuousOn_id.prodMk continuousOn_const) fun t ht =>
      ⟨ht, Metric.mem_closedBall_self hδ.le⟩).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht x hx =>
      (hM (t, x) ⟨Set.Ioc_subset_Icc_self ht, hx⟩).trans (le_max_left M 0))
    (integrable_const _)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht x hx => by
      have hdG : HasFDerivAt G (fderiv ℝ G (t, x)) (t, x) :=
        ((hG t (Set.Ioc_subset_Icc_self ht) x (hcb_sub hx)).differentiableAt one_ne_zero).hasFDerivAt
      have hpair : HasFDerivAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
        (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
      exact hdG.comp x hpair)
  have heq1 : (fun x => ∫ t in (0 : ℝ)..1, G (t, x)) = fun x => ∫ t, G (t, x) ∂μ := by
    ext x; exact intervalIntegral.integral_of_le (by norm_num)
  have heq2 : (∫ t in (0 : ℝ)..1, G' x₀ t) = ∫ t, G' x₀ t ∂μ :=
    intervalIntegral.integral_of_le (by norm_num)
  rw [heq1, heq2]
  exact hderiv

lemma contDiffOn_intervalIntegral_nat (r : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {U : Set E} {G : ℝ × E → F},
      IsOpen U → (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ U, ContDiffAt ℝ r G (t, x)) →
      ContDiffOn ℝ r (fun x => ∫ t in (0 : ℝ)..1, G (t, x)) U := by
  induction r with
  | zero =>
    intro F _ _ _ U G hU hG
    exact contDiffOn_zero.mpr (continuousOn_intervalIntegral_Icc hU fun t ht x hx =>
      (hG t ht x hx).continuousAt)
  | succ r ih =>
    intro F _ _ _ U G hU hG
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    have hG1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ U, ContDiffAt ℝ 1 G (t, x) := fun t ht x hx =>
      (hG t ht x hx).of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r))
    have hfd : ∀ x ∈ U, HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, G (t, y))
        (∫ t in (0 : ℝ)..1, (fderiv ℝ G (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
      fun x hx => hasFDerivAt_intervalIntegral_Icc hU hx hG1
    refine ⟨fun x hx => (hfd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    let G' : ℝ × E → (E →L[ℝ] F) := fun p =>
      (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ E)
    have hG'_smooth : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ U, ContDiffAt ℝ r G' (t, x) := by
      intro t ht x hx
      have hfd_r : ContDiffAt ℝ r (fderiv ℝ G) (t, x) :=
        (hG t ht x hx).fderiv_right (by norm_cast)
      exact (((ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip
        (ContinuousLinearMap.inr ℝ ℝ E)).contDiff.contDiffAt).comp (t, x) hfd_r
    have hih : ContDiffOn ℝ r (fun x => ∫ t in (0 : ℝ)..1, G' (t, x)) U :=
      ih hU hG'_smooth
    refine hih.congr fun x hx => ?_
    rw [fderivWithin_of_isOpen hU hx, (hfd x hx).fderiv]

lemma contDiffOn_intervalIntegral_CInf {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set E} {G : ℝ × E → F} (hU : IsOpen U)
    (hG : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ U, ContDiffAt ℝ CInf G (t, x)) :
    ContDiffOn ℝ CInf (fun x => ∫ t in (0 : ℝ)..1, G (t, x)) U :=
  contDiffOn_infty.mpr fun r =>
    contDiffOn_intervalIntegral_nat r hU fun t ht x hx =>
      (hG t ht x hx).of_le (WithTop.coe_le_coe.mpr le_top)

omit [FiniteDimensional ℝ E] in
/-- Poincaré Lemma in degree `0`: `H^0(V)` on an open convex set `V` has dimension at most `1`. -/
lemma finiteDimensional_dRCohomology_zero_of_convex {V : TopologicalSpace.Opens E}
    (hconv : Convex ℝ (V : Set E)) :
    FiniteDimensional ℂ (dRCohomology V 0) := by
  by_cases hne : (V : Set E).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let ev : ClosedForm V 0 →ₗ[ℂ] ℂ :=
      { toFun := fun ω => ω.val x₀ Fin.elim0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker : ExactSubmodule V 0 ≤ LinearMap.ker ev := by
      intro ω hω
      simp only [LinearMap.mem_ker, ev, LinearMap.coe_mk, AddHom.coe_mk]
      have h0 : ω.val x₀ = 0 := hω hx₀
      simp [h0]
    let Φ : dRCohomology V 0 →ₗ[ℂ] ℂ :=
      Submodule.liftQ (ExactSubmodule V 0) ev hker
    have hΦ_inj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      rcases Submodule.Quotient.mk_surjective _ q with ⟨ω, rfl⟩
      have h0 : ω.val x₀ Fin.elim0 = 0 := hq
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      let f : E → ℂ := fun x => ω.val x Fin.elim0
      have hf_diff : DifferentiableOn ℝ f V := fun x hx =>
        ((ContinuousAlternatingMap.apply ℝ E ℂ Fin.elim0).differentiableAt.comp x
          ((ω.smooth.contDiffAt (V.isOpen.mem_nhds hx)).differentiableAt (by simp [CInf]))).differentiableWithinAt
      have hf_deriv0 : ∀ x ∈ (V : Set E), fderivWithin ℝ f V x = 0 := by
        intro x hx
        rw [fderivWithin_of_isOpen V.isOpen hx]
        ext v
        have hω_at : DifferentiableAt ℝ ω.val x :=
          (ω.smooth.contDiffAt (V.isOpen.mem_nhds hx)).differentiableAt (by simp [CInf])
        have hd0 : (extDeriv ω.val x) (fun _ : Fin 1 => v) = 0 :=
          congrArg (fun A => A (fun _ : Fin 1 => v)) (ω.closed x hx)
        rw [extDeriv_apply hω_at, Fin.sum_univ_one] at hd0
        simp only [Fin.val_zero, pow_zero, one_smul] at hd0
        have hrem : (0 : Fin 1).removeNth (fun _ : Fin 1 => v) = Fin.elim0 :=
          Subsingleton.elim _ _
        rw [hrem] at hd0
        exact hd0
      intro x hx
      ext v
      have hv : v = Fin.elim0 := Subsingleton.elim v Fin.elim0
      subst hv
      change f x = 0
      rw [hconv.is_const_of_fderivWithin_eq_zero hf_diff hf_deriv0 hx hx₀]
      exact h0
    exact FiniteDimensional.of_injective Φ hΦ_inj
  · have : Subsingleton (dRCohomology V 0) := by
      refine ⟨fun a b => ?_⟩
      rcases Submodule.Quotient.mk_surjective _ a with ⟨ω₁, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ b with ⟨ω₂, rfl⟩
      rw [Submodule.Quotient.eq]
      intro x hx
      exact (hne ⟨x, hx⟩).elim
    exact FiniteDimensional.of_injective (0 : dRCohomology V 0 →ₗ[ℂ] ℂ) fun a b _ =>
      Subsingleton.elim a b

omit [FiniteDimensional ℝ E] in
lemma alternating_cons_removeNth {p : ℕ} (A : E [⋀^Fin (p + 1)]→L[ℝ] ℂ)
    (v : Fin (p + 1) → E) (i : Fin (p + 1)) :
    ((-1 : ℤ) ^ i.val) • A (Fin.cons (v i) (i.removeNth v)) = A v := by
  have h1 := A.toAlternatingMap.map_insertNth i (v i) (i.removeNth v)
  have h2 : i.insertNth (v i) (i.removeNth v) = v := Fin.insertNth_self_removeNth i v
  rw [h2] at h1
  have hcons : Matrix.vecCons (v i) (i.removeNth v) = Fin.cons (v i) (i.removeNth v) := rfl
  change ((-1 : ℤ) ^ i.val) • A (Fin.cons (v i) (i.removeNth v)) = A v
  have h1' : A v = ((-1 : ℤ) ^ i.val) • A (Fin.cons (v i) (i.removeNth v)) := by
    simpa [hcons] using h1
  exact h1'.symm

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma removeNth_succ_cons {p : ℕ} (a : E) (v : Fin (p + 1) → E) (i : Fin (p + 1)) :
    i.succ.removeNth (Fin.cons (α := fun _ => E) a v) =
      Fin.cons (α := fun _ => E) a (i.removeNth v) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Fin.removeNth]
  · simp [Fin.removeNth, Fin.succ_succAbove_succ]

omit [FiniteDimensional ℝ E] in
lemma alternating_cons_sum_basis {p : ℕ} (A : E [⋀^Fin (p + 1)]→L[ℝ] ℂ)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (v : E) (u : Fin p → E) :
    A (Fin.cons v u) = ∑ k : Fin (Module.finrank ℝ E), (b.repr v k) • A (Fin.cons (b k) u) := by
  have h1 : A.curryLeft v = ∑ k : Fin (Module.finrank ℝ E), (b.repr v k) • A.curryLeft (b k) := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  have h2 := congrArg (ContinuousAlternatingMap.apply ℝ E ℂ u) h1
  simp only [map_sum, map_smul, ContinuousAlternatingMap.apply_apply] at h2
  exact h2

/-- Smoothness of the radial Poincaré homotopy integrand `G (t, x) = t^p • (ω(x₀ + t(x-x₀))).curryLeft (x-x₀)`. -/
lemma contDiffAt_poincareIntegrand {V : TopologicalSpace.Opens E} {p : ℕ} {x₀ : E}
    {ω : AmbientForm E (p + 1)} (hconv : Convex ℝ (V : Set E)) (hx₀ : x₀ ∈ (V : Set E))
    (hω_smooth : ContDiffOn ℝ CInf ω V) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ (V : Set E),
      ContDiffAt ℝ CInf
        (fun q : ℝ × E => (q.1 ^ p : ℝ) • ((ω (x₀ + q.1 • (q.2 - x₀))).curryLeft (q.2 - x₀)))
        (t, x) := by
  let b := Module.finBasis ℝ E
  let Idx := Fin p → Fin (Module.finrank ℝ E)
  let ev : (E [⋀^Fin p]→L[ℝ] ℂ) →ₗ[ℝ] (Idx → ℂ) :=
    { toFun := fun A idx => A (fun i => b (idx i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev_inj : Function.Injective ev := by
    intro A₁ A₂ h
    apply ContinuousAlternatingMap.ext
    intro v
    have h1 : A₁.toMultilinearMap = A₂.toMultilinearMap :=
      Module.Basis.ext_multilinear (fun _ => b) fun idx => congrFun h idx
    exact congrArg (fun M => M v) h1
  obtain ⟨L_lin, hL_lin⟩ := ev.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hev_inj)
  let L : (Idx → ℂ) →L[ℝ] (E [⋀^Fin p]→L[ℝ] ℂ) := L_lin.toContinuousLinearMap
  have hL_left : ∀ A : E [⋀^Fin p]→L[ℝ] ℂ, L (ev A) = A := fun A =>
    LinearMap.congr_fun hL_lin A
  intro t ht x hx
  have hmem_seg : x₀ + t • (x - x₀) ∈ (V : Set E) := by
    have heq : x₀ + t • (x - x₀) = (1 - t) • x₀ + t • x := by module
    rw [heq]
    exact hconv hx₀ hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hseg : ContDiff ℝ CInf (fun q : ℝ × E => x₀ + q.1 • (q.2 - x₀)) :=
    contDiff_const.add (contDiff_fst.smul (contDiff_snd.sub contDiff_const))
  have hω_seg : ContDiffAt ℝ CInf (fun q : ℝ × E => ω (x₀ + q.1 • (q.2 - x₀))) (t, x) :=
    (hω_smooth.contDiffAt (V.isOpen.mem_nhds hmem_seg)).comp (t, x) hseg.contDiffAt
  have hev_smooth : ContDiffAt ℝ CInf
      (fun q : ℝ × E => ev ((ω (x₀ + q.1 • (q.2 - x₀))).curryLeft (q.2 - x₀))) (t, x) := by
    rw [contDiffAt_pi]
    intro idx
    have hexp : (fun q : ℝ × E => ev ((ω (x₀ + q.1 • (q.2 - x₀))).curryLeft (q.2 - x₀)) idx) =
        fun q => ∑ k : Fin (Module.finrank ℝ E),
          (b.repr (q.2 - x₀) k) • ω (x₀ + q.1 • (q.2 - x₀)) (Fin.cons (b k) (fun i => b (idx i))) := by
      ext q
      exact alternating_cons_sum_basis (ω (x₀ + q.1 • (q.2 - x₀))) b (q.2 - x₀) (fun i => b (idx i))
    rw [hexp]
    refine ContDiffAt.sum fun k _ => ?_
    have hcoord : ContDiffAt ℝ CInf (fun q : ℝ × E => b.repr (q.2 - x₀) k) (t, x) :=
      ((b.coord k).toContinuousLinearMap.contDiff.comp (contDiff_snd.sub contDiff_const)).contDiffAt
    have hval : ContDiffAt ℝ CInf
        (fun q : ℝ × E => ω (x₀ + q.1 • (q.2 - x₀)) (Fin.cons (b k) (fun i => b (idx i)))) (t, x) :=
      (ContinuousAlternatingMap.apply ℝ E ℂ (Fin.cons (b k) (fun i => b (idx i)))).contDiff.contDiffAt.comp
        (t, x) hω_seg
    exact hcoord.smul hval
  have hcurry_smooth : ContDiffAt ℝ CInf
      (fun q : ℝ × E => (ω (x₀ + q.1 • (q.2 - x₀))).curryLeft (q.2 - x₀)) (t, x) := by
    have heq : (fun q : ℝ × E => (ω (x₀ + q.1 • (q.2 - x₀))).curryLeft (q.2 - x₀)) =
        fun q => L (ev ((ω (x₀ + q.1 • (q.2 - x₀))).curryLeft (q.2 - x₀))) := by
      ext q v; rw [hL_left]
    rw [heq]
    exact L.contDiff.contDiffAt.comp (t, x) hev_smooth
  exact (contDiff_fst.pow p).contDiffAt.smul hcurry_smooth

/-- Derivative formula for the scalar evaluation of the radial Poincaré integrand. -/
lemma hasFDerivAt_poincareIntegrand_eval {V : TopologicalSpace.Opens E} {p : ℕ} {x₀ x : E}
    {ω : AmbientForm E (p + 1)} (hconv : Convex ℝ (V : Set E)) (hx₀ : x₀ ∈ (V : Set E))
    (hx : x ∈ (V : Set E)) (hω_smooth : ContDiffOn ℝ CInf ω V)
    (u : Fin p → E) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : E) :
    fderiv ℝ (fun y : E => (t ^ p : ℝ) • ω (x₀ + t • (y - x₀)) (Fin.cons (y - x₀) u)) x w =
      (t ^ (p + 1) : ℝ) • fderiv ℝ ω (x₀ + t • (x - x₀)) w (Fin.cons (x - x₀) u) +
      (t ^ p : ℝ) • ω (x₀ + t • (x - x₀)) (Fin.cons w u) := by
  let b := Module.finBasis ℝ E
  have hxt : x₀ + t • (x - x₀) ∈ (V : Set E) := by
    have heq : x₀ + t • (x - x₀) = (1 - t) • x₀ + t • x := by module
    rw [heq]
    exact hconv hx₀ hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hω_at : HasFDerivAt ω (fderiv ℝ ω (x₀ + t • (x - x₀))) (x₀ + t • (x - x₀)) :=
    ((hω_smooth.contDiffAt (V.isOpen.mem_nhds hxt)).differentiableAt (by simp [CInf])).hasFDerivAt
  have hseg_at : HasFDerivAt (fun y : E => x₀ + t • (y - x₀))
      (t • ContinuousLinearMap.id ℝ E) x :=
    (((hasFDerivAt_id x).sub_const x₀).const_smul t).const_add x₀
  have hω_comp : HasFDerivAt (fun y : E => ω (x₀ + t • (y - x₀)))
      ((fderiv ℝ ω (x₀ + t • (x - x₀))).comp (t • ContinuousLinearMap.id ℝ E)) x :=
    hω_at.comp x hseg_at
  have hexp : (fun y : E => ω (x₀ + t • (y - x₀)) (Fin.cons (y - x₀) u)) =
      fun y => ∑ k : Fin (Module.finrank ℝ E),
        (b.repr (y - x₀) k) • ω (x₀ + t • (y - x₀)) (Fin.cons (b k) u) := by
    ext y
    exact alternating_cons_sum_basis (ω (x₀ + t • (y - x₀))) b (y - x₀) u
  have hterm_deriv : ∀ k : Fin (Module.finrank ℝ E),
      HasFDerivAt (fun y : E => (b.repr (y - x₀) k) • ω (x₀ + t • (y - x₀)) (Fin.cons (b k) u))
        ((b.repr (x - x₀) k) •
            ((ContinuousAlternatingMap.apply ℝ E ℂ (Fin.cons (b k) u)).comp
              ((fderiv ℝ ω (x₀ + t • (x - x₀))).comp (t • ContinuousLinearMap.id ℝ E))) +
          ((b.coord k).toContinuousLinearMap).smulRight (ω (x₀ + t • (x - x₀)) (Fin.cons (b k) u))) x := by
    intro k
    have hc : HasFDerivAt (fun y : E => b.repr (y - x₀) k) (b.coord k).toContinuousLinearMap x := by
      have hsub : HasFDerivAt (fun y : E => y - x₀) (ContinuousLinearMap.id ℝ E) x :=
        (ContinuousLinearMap.id ℝ E).hasFDerivAt.sub_const x₀
      have h1 := (b.coord k).toContinuousLinearMap.hasFDerivAt.comp x hsub
      rw [ContinuousLinearMap.comp_id] at h1
      exact h1
    have hv : HasFDerivAt (fun y : E => ω (x₀ + t • (y - x₀)) (Fin.cons (b k) u))
        ((ContinuousAlternatingMap.apply ℝ E ℂ (Fin.cons (b k) u)).comp
          ((fderiv ℝ ω (x₀ + t • (x - x₀))).comp (t • ContinuousLinearMap.id ℝ E))) x :=
      (ContinuousAlternatingMap.apply ℝ E ℂ (Fin.cons (b k) u)).hasFDerivAt.comp x hω_comp
    exact hc.smul hv
  have hsum_deriv := (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm_deriv k).const_smul (t ^ p : ℝ)
  have hfun_eq : (fun y : E => (t ^ p : ℝ) • ω (x₀ + t • (y - x₀)) (Fin.cons (y - x₀) u)) =
      (t ^ p : ℝ) • fun y => ∑ k : Fin (Module.finrank ℝ E),
        (b.repr (y - x₀) k) • ω (x₀ + t • (y - x₀)) (Fin.cons (b k) u) := by
    ext y; exact congrArg ((t ^ p : ℝ) • ·) (congrFun hexp y)
  rw [hfun_eq, hsum_deriv.fderiv]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.apply_apply, map_smul, Finset.sum_add_distrib, smul_add]
  have hre1 : (∑ k : Fin (Module.finrank ℝ E),
      (b.repr (x - x₀) k) • (t • fderiv ℝ ω (x₀ + t • (x - x₀)) w (Fin.cons (b k) u))) =
      t • fderiv ℝ ω (x₀ + t • (x - x₀)) w (Fin.cons (x - x₀) u) := by
    rw [alternating_cons_sum_basis (fderiv ℝ ω (x₀ + t • (x - x₀)) w) b (x - x₀) u, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  have hre2 : (∑ k : Fin (Module.finrank ℝ E),
      ((LinearMap.toContinuousLinearMap (b.coord k)) w) • ω (x₀ + t • (x - x₀)) (Fin.cons (b k) u)) =
      ω (x₀ + t • (x - x₀)) (Fin.cons w u) := by
    exact (alternating_cons_sum_basis (ω (x₀ + t • (x - x₀))) b w u).symm
  rw [hre1, hre2, smul_smul, pow_succ, mul_comm]

/-- Poincaré Lemma in positive degree `p + 1`: every smooth closed `(p + 1)`-form on an open
convex set `V` is exact (`H^{p+1}(V) = 0`). -/
lemma subsingleton_dRCohomology_succ_of_convex {V : TopologicalSpace.Opens E}
    (hconv : Convex ℝ (V : Set E)) (p : ℕ) :
    Subsingleton (dRCohomology V (p + 1)) := by
  refine ⟨fun a b => ?_⟩
  rcases Submodule.Quotient.mk_surjective _ a with ⟨ω₁, rfl⟩
  rcases Submodule.Quotient.mk_surjective _ b with ⟨ω₂, rfl⟩
  rw [Submodule.Quotient.eq]
  suffices hzero : ∀ ω : ClosedForm V (p + 1), IsExactOn V (p + 1) ω.val by
    exact hzero (ω₁ - ω₂)
  intro ω_cf
  let ω := ω_cf.val
  have hω_smooth : ContDiffOn ℝ CInf ω V := ω_cf.smooth
  have hω_closed : ∀ x ∈ V, extDeriv ω x = 0 := ω_cf.closed
  by_cases hne : (V : Set E).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let G : ℝ × E → (E [⋀^Fin p]→L[ℝ] ℂ) := fun q =>
      (q.1 ^ p : ℝ) • ((ω (x₀ + q.1 • (q.2 - x₀))).curryLeft (q.2 - x₀))
    have hmem_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ (V : Set E), x₀ + t • (x - x₀) ∈ (V : Set E) := by
      intro t ht x hx
      have heq : x₀ + t • (x - x₀) = (1 - t) • x₀ + t • x := by module
      rw [heq]
      exact hconv hx₀ hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hG_smooth : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ (V : Set E), ContDiffAt ℝ CInf G (t, x) :=
      contDiffAt_poincareIntegrand hconv hx₀ hω_smooth
    let α : AmbientForm E p := fun x => ∫ t in (0 : ℝ)..1, G (t, x)
    have hα_smooth : ContDiffOn ℝ CInf α V :=
      contDiffOn_intervalIntegral_CInf V.isOpen hG_smooth
    refine ⟨α, hα_smooth, fun x hx => ?_⟩
    have hG1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ (V : Set E), ContDiffAt ℝ 1 G (t, y) :=
      fun t ht y hy => (hG_smooth t ht y hy).of_le (WithTop.coe_le_coe.mpr le_top)
    have hG_int_y : ∀ y ∈ (V : Set E), IntervalIntegrable (fun t : ℝ => G (t, y)) volume 0 1 := by
      intro y hy
      have hc : ContinuousOn (fun t : ℝ => G (t, y)) (Set.Icc 0 1) := fun t ht => by
        have hpair : ContinuousAt (fun s : ℝ => (s, y)) t := continuousAt_id.prodMk continuousAt_const
        have hcomp : ContinuousAt (G ∘ fun s : ℝ => (s, y)) t :=
          (hG1 t ht y hy).continuousAt.comp_of_eq hpair rfl
        exact hcomp.continuousWithinAt
      exact hc.intervalIntegrable_of_Icc (by norm_num)
    symm
    ext v
    have hα_diff : DifferentiableAt ℝ α x :=
      (hα_smooth.contDiffAt (V.isOpen.mem_nhds hx)).differentiableAt (by simp [CInf])
    rw [extDeriv_apply hα_diff]
    let dterm : Fin (p + 1) → ℝ → ℂ := fun i t =>
      (t ^ (p + 1) : ℝ) • fderiv ℝ ω (x₀ + t • (x - x₀)) (v i) (Fin.cons (x - x₀) (i.removeNth v)) +
      (t ^ p : ℝ) • ω (x₀ + t • (x - x₀)) (Fin.cons (v i) (i.removeNth v))
    have hterm : ∀ i : Fin (p + 1),
        fderiv ℝ (fun y => α y (i.removeNth v)) x (v i) = ∫ t in (0 : ℝ)..1, dterm i t := by
      intro i
      let ev_i : (E [⋀^Fin p]→L[ℝ] ℂ) →L[ℝ] ℂ :=
        ContinuousAlternatingMap.apply ℝ E ℂ (i.removeNth v)
      let G_i : ℝ × E → ℂ := fun q => ev_i (G q)
      have hGi1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ (V : Set E), ContDiffAt ℝ 1 G_i (t, y) :=
        fun t ht y hy => ev_i.contDiff.contDiffAt.comp (t, y) (hG1 t ht y hy)
      have hGi_fderiv := hasFDerivAt_intervalIntegral_Icc V.isOpen hx hGi1
      have hα_eq_i : (fun y => α y (i.removeNth v)) =ᶠ[𝓝 x]
          fun y => ∫ t in (0 : ℝ)..1, G_i (t, y) := by
        filter_upwards [V.isOpen.mem_nhds hx] with y hy
        change ev_i (∫ t in (0 : ℝ)..1, G (t, y)) = ∫ t in (0 : ℝ)..1, ev_i (G (t, y))
        exact (ev_i.intervalIntegral_comp_comm (hG_int_y y hy)).symm
      have hfd_eq : fderiv ℝ (fun y => α y (i.removeNth v)) x =
          ∫ t in (0 : ℝ)..1, (fderiv ℝ G_i (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
        rw [hα_eq_i.fderiv_eq, hGi_fderiv.fderiv]
      rw [hfd_eq]
      have hGi'_cont : ContinuousOn (fun t : ℝ => (fderiv ℝ G_i (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E))
          (Set.Icc 0 1) := by
        intro t ht
        have hfd_c : ContinuousAt (fderiv ℝ G_i) (t, x) :=
          (hGi1 t ht x hx).continuousAt_fderiv one_ne_zero
        have h1 : ContinuousAt (fun q : ℝ × E => (fderiv ℝ G_i q).comp (ContinuousLinearMap.inr ℝ ℝ E)) (t, x) :=
          ((ContinuousLinearMap.compL ℝ E (ℝ × E) ℂ).flip
            (ContinuousLinearMap.inr ℝ ℝ E)).continuous.continuousAt.comp hfd_c
        have hpair : ContinuousAt (fun s : ℝ => (s, x)) t := continuousAt_id.prodMk continuousAt_const
        have hcomp : ContinuousAt ((fun q : ℝ × E => (fderiv ℝ G_i q).comp (ContinuousLinearMap.inr ℝ ℝ E)) ∘
            fun s : ℝ => (s, x)) t :=
          h1.comp_of_eq hpair rfl
        exact hcomp.continuousWithinAt
      have hGi'_int : IntervalIntegrable
          (fun t : ℝ => (fderiv ℝ G_i (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) volume 0 1 :=
        hGi'_cont.intervalIntegrable_of_Icc (by norm_num)
      let eval_vi : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (v i)
      change eval_vi (∫ t in (0 : ℝ)..1, (fderiv ℝ G_i (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) = _
      rw [← eval_vi.intervalIntegral_comp_comm hGi'_int]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hfdG : HasFDerivAt G_i (fderiv ℝ G_i (t, x)) (t, x) :=
        ((hGi1 t ht x hx).differentiableAt one_ne_zero).hasFDerivAt
      have hcomp_y : HasFDerivAt (fun y : E => G_i (t, y))
          ((fderiv ℝ G_i (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
        hfdG.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
      have heq_f : fderiv ℝ (fun y : E => G_i (t, y)) x (v i) =
          eval_vi ((fderiv ℝ G_i (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
        rw [hcomp_y.fderiv]; rfl
      rw [← heq_f]
      exact hasFDerivAt_poincareIntegrand_eval hconv hx₀ hx hω_smooth (i.removeNth v) ht (v i)
    have hsum_int : ∀ i : Fin (p + 1), IntervalIntegrable
        (fun t : ℝ => ((-1 : ℤ) ^ i.val) • dterm i t) volume 0 1 := by
      intro i
      have hseg_c : ContinuousOn (fun t : ℝ => x₀ + t • (x - x₀)) (Set.Icc 0 1) := by fun_prop
      have hfd_c : ContinuousOn (fderiv ℝ ω) V :=
        (contDiffOn_fderiv_of_contDiffOn V.isOpen hω_smooth).continuousOn
      have h1 : ContinuousOn (fun t : ℝ =>
          fderiv ℝ ω (x₀ + t • (x - x₀)) (v i) (Fin.cons (x - x₀) (i.removeNth v))) (Set.Icc 0 1) := by
        let ev : (E →L[ℝ] (E [⋀^Fin (p + 1)]→L[ℝ] ℂ)) →L[ℝ] ℂ :=
          (ContinuousAlternatingMap.apply ℝ E ℂ (Fin.cons (x - x₀) (i.removeNth v))).comp
            (ContinuousLinearMap.apply ℝ (E [⋀^Fin (p + 1)]→L[ℝ] ℂ) (v i))
        exact ev.continuous.comp_continuousOn (hfd_c.comp hseg_c fun t ht => hmem_seg t ht x hx)
      have h2 : ContinuousOn (fun t : ℝ =>
          ω (x₀ + t • (x - x₀)) (Fin.cons (v i) (i.removeNth v))) (Set.Icc 0 1) :=
        (ContinuousAlternatingMap.apply ℝ E ℂ (Fin.cons (v i) (i.removeNth v))).continuous.comp_continuousOn
          (hω_smooth.continuousOn.comp hseg_c fun t ht => hmem_seg t ht x hx)
      have hc : ContinuousOn (fun t : ℝ => ((-1 : ℤ) ^ i.val) • dterm i t) (Set.Icc 0 1) :=
        (((continuousOn_id.pow (p + 1)).smul h1).add ((continuousOn_id.pow p).smul h2)).const_smul _
      exact hc.intervalIntegrable_of_Icc (by norm_num)
    calc
      ∑ i : Fin (p + 1), ((-1 : ℤ) ^ i.val) • fderiv ℝ (fun y => α y (i.removeNth v)) x (v i)
        = ∑ i : Fin (p + 1), ∫ t in (0 : ℝ)..1, ((-1 : ℤ) ^ i.val) • dterm i t := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hterm i]
            simp only [zsmul_eq_mul]
            exact (intervalIntegral.integral_const_mul _ _).symm
      _ = ∫ t in (0 : ℝ)..1, ∑ i : Fin (p + 1), ((-1 : ℤ) ^ i.val) • dterm i t := by
            rw [intervalIntegral.integral_finsetSum fun i _ => hsum_int i]
      _ = ∫ t in (0 : ℝ)..1,
            ((t ^ (p + 1) : ℝ) • fderiv ℝ ω (x₀ + t • (x - x₀)) (x - x₀) v +
             (((p + 1 : ℕ) : ℝ) * t ^ p) • ω (x₀ + t • (x - x₀)) v) := by
            refine intervalIntegral.integral_congr fun t ht => ?_
            rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
            have hexp : ∑ i : Fin (p + 1), ((-1 : ℤ) ^ i.val) • dterm i t =
                (t ^ (p + 1) : ℝ) •
                  (∑ i : Fin (p + 1), ((-1 : ℤ) ^ i.val) •
                    fderiv ℝ ω (x₀ + t • (x - x₀)) (v i) (Fin.cons (x - x₀) (i.removeNth v))) +
                (t ^ p : ℝ) •
                  (∑ i : Fin (p + 1), ((-1 : ℤ) ^ i.val) •
                    ω (x₀ + t • (x - x₀)) (Fin.cons (v i) (i.removeNth v))) := by
              simp only [dterm, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun i _ => smul_comm _ _ _
            rw [hexp]
            have hsum2 : (∑ i : Fin (p + 1), ((-1 : ℤ) ^ i.val) •
                ω (x₀ + t • (x - x₀)) (Fin.cons (v i) (i.removeNth v))) =
                ((p + 1 : ℕ) : ℝ) • ω (x₀ + t • (x - x₀)) v := by
              have hcongr : ∀ i : Fin (p + 1),
                  ((-1 : ℤ) ^ i.val) • ω (x₀ + t • (x - x₀)) (Fin.cons (v i) (i.removeNth v)) =
                    ω (x₀ + t • (x - x₀)) v := fun i =>
                alternating_cons_removeNth (ω (x₀ + t • (x - x₀))) v i
              simp_rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              rw [← Nat.cast_smul_eq_nsmul ℝ]
            have hsum1 : (∑ i : Fin (p + 1), ((-1 : ℤ) ^ i.val) •
                fderiv ℝ ω (x₀ + t • (x - x₀)) (v i) (Fin.cons (x - x₀) (i.removeNth v))) =
                fderiv ℝ ω (x₀ + t • (x - x₀)) (x - x₀) v := by
              have hxt : x₀ + t • (x - x₀) ∈ (V : Set E) := hmem_seg t ht x hx
              have hω_at : DifferentiableAt ℝ ω (x₀ + t • (x - x₀)) :=
                (hω_smooth.contDiffAt (V.isOpen.mem_nhds hxt)).differentiableAt (by simp [CInf])
              have hd0 : (extDeriv ω (x₀ + t • (x - x₀))) (Fin.cons (α := fun _ => E) (x - x₀) v) = 0 :=
                congrArg (fun A => A (Fin.cons (α := fun _ => E) (x - x₀) v)) (hω_closed _ hxt)
              rw [extDeriv_apply hω_at, Fin.sum_univ_succ] at hd0
              simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.removeNth_zero,
                Fin.tail_cons, Fin.val_succ, Fin.cons_succ] at hd0
              have hterms : ∀ i : Fin (p + 1),
                  ((-1 : ℤ) ^ (i.val + 1)) •
                    fderiv ℝ (fun y => ω y (i.succ.removeNth (Fin.cons (α := fun _ => E) (x - x₀) v)))
                      (x₀ + t • (x - x₀)) (v i) =
                  - (((-1 : ℤ) ^ i.val) •
                    fderiv ℝ ω (x₀ + t • (x - x₀)) (v i) (Fin.cons (x - x₀) (i.removeNth v))) := by
                intro i
                rw [removeNth_succ_cons, pow_succ, mul_neg_one, neg_smul]
                congr 2
                exact fderiv_continuousAlternatingMap_apply_const_apply hω_at _ _
              have hd0' : fderiv ℝ (fun y => ω y v) (x₀ + t • (x - x₀)) (x - x₀) +
                  ∑ i : Fin (p + 1), - (((-1 : ℤ) ^ i.val) •
                    fderiv ℝ ω (x₀ + t • (x - x₀)) (v i) (Fin.cons (x - x₀) (i.removeNth v))) = 0 := by
                simpa [hterms] using hd0
              rw [fderiv_continuousAlternatingMap_apply_const_apply hω_at, Finset.sum_neg_distrib,
                add_neg_eq_zero] at hd0'
              exact hd0'.symm
            rw [hsum1, hsum2, smul_smul, mul_comm]
      _ = (1 ^ (p + 1) : ℝ) • ω (x₀ + (1 : ℝ) • (x - x₀)) v -
          (0 ^ (p + 1) : ℝ) • ω (x₀ + (0 : ℝ) • (x - x₀)) v := by
            let ψ : ℝ → ℂ := fun t => (t ^ (p + 1) : ℝ) • ω (x₀ + t • (x - x₀)) v
            have hψ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
                HasDerivAt ψ
                  ((t ^ (p + 1) : ℝ) • fderiv ℝ ω (x₀ + t • (x - x₀)) (x - x₀) v +
                   (((p + 1 : ℕ) : ℝ) * t ^ p) • ω (x₀ + t • (x - x₀)) v) t := by
              intro t ht
              rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
              have hxt : x₀ + t • (x - x₀) ∈ (V : Set E) := hmem_seg t ht x hx
              have hω_at : HasFDerivAt ω (fderiv ℝ ω (x₀ + t • (x - x₀))) (x₀ + t • (x - x₀)) :=
                ((hω_smooth.contDiffAt (V.isOpen.mem_nhds hxt)).differentiableAt
                  (by simp [CInf])).hasFDerivAt
              have hline : HasDerivAt (fun s : ℝ => x₀ + s • (x - x₀)) (x - x₀) t := by
                simpa using ((hasDerivAt_id t).smul_const (x - x₀)).const_add x₀
              have hω_line : HasDerivAt (fun s : ℝ => ω (x₀ + s • (x - x₀)) v)
                  (fderiv ℝ ω (x₀ + t • (x - x₀)) (x - x₀) v) t := by
                have h1 : HasFDerivAt (fun y : E => ω y v)
                    ((ContinuousAlternatingMap.apply ℝ E ℂ v).comp (fderiv ℝ ω (x₀ + t • (x - x₀))))
                    (x₀ + t • (x - x₀)) :=
                  (ContinuousAlternatingMap.apply ℝ E ℂ v).hasFDerivAt.comp (x₀ + t • (x - x₀)) hω_at
                exact h1.comp_hasDerivAt t hline
              have hpow : HasDerivAt (fun s : ℝ => s ^ (p + 1)) (((p + 1 : ℕ) : ℝ) * t ^ p) t := by
                simpa using hasDerivAt_pow (p + 1) t
              exact hpow.smul hω_line
            have hcont_d : ContinuousOn (fun t : ℝ =>
                (t ^ (p + 1) : ℝ) • fderiv ℝ ω (x₀ + t • (x - x₀)) (x - x₀) v +
                (((p + 1 : ℕ) : ℝ) * t ^ p) • ω (x₀ + t • (x - x₀)) v) (Set.Icc 0 1) := by
              have hseg_c : ContinuousOn (fun t : ℝ => x₀ + t • (x - x₀)) (Set.Icc 0 1) := by
                fun_prop
              have hfd_c : ContinuousOn (fderiv ℝ ω) V :=
                (contDiffOn_fderiv_of_contDiffOn V.isOpen hω_smooth).continuousOn
              have h1 : ContinuousOn (fun t : ℝ => fderiv ℝ ω (x₀ + t • (x - x₀)) (x - x₀) v)
                  (Set.Icc 0 1) := by
                let ev : (E →L[ℝ] (E [⋀^Fin (p + 1)]→L[ℝ] ℂ)) →L[ℝ] ℂ :=
                  (ContinuousAlternatingMap.apply ℝ E ℂ v).comp
                    (ContinuousLinearMap.apply ℝ (E [⋀^Fin (p + 1)]→L[ℝ] ℂ) (x - x₀))
                exact ev.continuous.comp_continuousOn (hfd_c.comp hseg_c fun t ht => hmem_seg t ht x hx)
              have h2 : ContinuousOn (fun t : ℝ => ω (x₀ + t • (x - x₀)) v) (Set.Icc 0 1) :=
                (ContinuousAlternatingMap.apply ℝ E ℂ v).continuous.comp_continuousOn
                  (hω_smooth.continuousOn.comp hseg_c fun t ht => hmem_seg t ht x hx)
              exact ((continuousOn_id.pow (p + 1)).smul h1).add
                ((continuousOn_const.mul (continuousOn_id.pow p)).smul h2)
            exact intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv
              (hcont_d.intervalIntegrable_of_Icc (by norm_num))
      _ = ω x v := by simp
  · exact eqOn_zero_isExactOn fun x hx => (hne ⟨x, hx⟩).elim

lemma finiteDimensional_dRCohomology_of_convex {V : TopologicalSpace.Opens E}
    (hconv : Convex ℝ (V : Set E)) (q : ℕ) :
    FiniteDimensional ℂ (dRCohomology V q) := by
  cases q with
  | zero => exact finiteDimensional_dRCohomology_zero_of_convex hconv
  | succ p =>
    have : Subsingleton (dRCohomology V (p + 1)) :=
      subsingleton_dRCohomology_succ_of_convex hconv p
    exact FiniteDimensional.of_injective (0 : dRCohomology V (p + 1) →ₗ[ℂ] ℂ) fun a b _ =>
      Subsingleton.elim a b

/-! #### Section 4B: Smooth Partition of Unity for Two Open Sets & Mayer–Vietoris -/

lemma exists_smooth_partition_two {V₁ V₂ : Set E} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) :
    ∃ ρ₁ ρ₂ : E → ℝ,
      ContDiffOn ℝ CInf ρ₁ (V₁ ∪ V₂) ∧
      ContDiffOn ℝ CInf ρ₂ (V₁ ∪ V₂) ∧
      (∀ x ∈ V₁ ∪ V₂, ρ₁ x + ρ₂ x = 1) ∧
      (∀ x ∈ (V₁ ∪ V₂) \ V₁, ρ₁ =ᶠ[𝓝 x] 0) ∧
      (∀ x ∈ (V₁ ∪ V₂) \ V₂, ρ₂ =ᶠ[𝓝 x] 0) := by
  by_cases h1u : V₁ = Set.univ
  · refine ⟨fun _ => 1, fun _ => 0, contDiffOn_const, contDiffOn_const, fun _ _ => by ring, ?_, ?_⟩
    · intro x hx; exact (hx.2 (by rw [h1u]; trivial)).elim
    · intro x _; exact Filter.EventuallyEq.refl _ _
  by_cases h2u : V₂ = Set.univ
  · refine ⟨fun _ => 0, fun _ => 1, contDiffOn_const, contDiffOn_const, fun _ _ => by ring, ?_, ?_⟩
    · intro x _; exact Filter.EventuallyEq.refl _ _
    · intro x hx; exact (hx.2 (by rw [h2u]; trivial)).elim
  have h1c_ne : (V₁ᶜ : Set E).Nonempty := Set.nonempty_compl.mpr h1u
  have h2c_ne : (V₂ᶜ : Set E).Nonempty := Set.nonempty_compl.mpr h2u
  let d₁ : E → ℝ := fun x => Metric.infDist x V₁ᶜ
  let d₂ : E → ℝ := fun x => Metric.infDist x V₂ᶜ
  have hd₁_pos : ∀ x, 0 < d₁ x ↔ x ∈ V₁ := fun x => by
    have hnn : 0 ≤ d₁ x := Metric.infDist_nonneg
    have h0 : d₁ x = 0 ↔ x ∈ V₁ᶜ := by
      rw [hV₁.isClosed_compl.mem_iff_infDist_zero h1c_ne]
    constructor
    · intro hpos
      by_contra hx
      exact hpos.ne' (h0.mpr hx)
    · intro hx
      exact lt_of_le_of_ne hnn (Ne.symm (mt h0.mp (by simpa using hx)))
  have hd₂_pos : ∀ x, 0 < d₂ x ↔ x ∈ V₂ := fun x => by
    have hnn : 0 ≤ d₂ x := Metric.infDist_nonneg
    have h0 : d₂ x = 0 ↔ x ∈ V₂ᶜ := by
      rw [hV₂.isClosed_compl.mem_iff_infDist_zero h2c_ne]
    constructor
    · intro hpos
      by_contra hx
      exact hpos.ne' (h0.mpr hx)
    · intro hx
      exact lt_of_le_of_ne hnn (Ne.symm (mt h0.mp (by simpa using hx)))
  let W₁ : Set E := {x | d₂ x < 2 * d₁ x}
  let W₂ : Set E := {x | d₁ x < 2 * d₂ x}
  have hW₁_open : IsOpen W₁ :=
    isOpen_lt (Metric.continuous_infDist_pt V₂ᶜ) (continuous_const.mul (Metric.continuous_infDist_pt V₁ᶜ))
  have hW₂_open : IsOpen W₂ :=
    isOpen_lt (Metric.continuous_infDist_pt V₁ᶜ) (continuous_const.mul (Metric.continuous_infDist_pt V₂ᶜ))
  have hW₁_cl : closure W₁ ∩ (V₁ ∪ V₂) ⊆ V₁ := by
    rintro x ⟨hx_cl, hx_u⟩
    have hle : d₂ x ≤ 2 * d₁ x := by
      have hclosed : IsClosed {y : E | d₂ y ≤ 2 * d₁ y} :=
        isClosed_le (Metric.continuous_infDist_pt V₂ᶜ) (continuous_const.mul (Metric.continuous_infDist_pt V₁ᶜ))
      exact closure_minimal (fun y (hy : d₂ y < 2 * d₁ y) => hy.le) hclosed hx_cl
    by_contra hx1
    have hd1_0 : d₁ x = 0 := (hV₁.isClosed_compl.mem_iff_infDist_zero h1c_ne).mp hx1
    have hx2 : x ∈ V₂ := hx_u.resolve_left hx1
    have hd2_p : 0 < d₂ x := (hd₂_pos x).mpr hx2
    linarith
  have hW₂_cl : closure W₂ ∩ (V₁ ∪ V₂) ⊆ V₂ := by
    rintro x ⟨hx_cl, hx_u⟩
    have hle : d₁ x ≤ 2 * d₂ x := by
      have hclosed : IsClosed {y : E | d₁ y ≤ 2 * d₂ y} :=
        isClosed_le (Metric.continuous_infDist_pt V₁ᶜ) (continuous_const.mul (Metric.continuous_infDist_pt V₂ᶜ))
      exact closure_minimal (fun y (hy : d₁ y < 2 * d₂ y) => hy.le) hclosed hx_cl
    by_contra hx2
    have hd2_0 : d₂ x = 0 := (hV₂.isClosed_compl.mem_iff_infDist_zero h2c_ne).mp hx2
    have hx1 : x ∈ V₁ := hx_u.resolve_right hx2
    have hd1_p : 0 < d₁ x := (hd₁_pos x).mpr hx1
    linarith
  have hU_sub_W : V₁ ∪ V₂ ⊆ W₁ ∪ W₂ := by
    intro x hx
    have hpos : 0 < d₁ x + d₂ x := by
      rcases hx with hx1 | hx2
      · linarith [(hd₁_pos x).mpr hx1, Metric.infDist_nonneg (x := x) (s := V₂ᶜ)]
      · linarith [(hd₂_pos x).mpr hx2, Metric.infDist_nonneg (x := x) (s := V₁ᶜ)]
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have h1 : 2 * d₁ x ≤ d₂ x := not_lt.mp hnot.1
    have h2 : 2 * d₂ x ≤ d₁ x := not_lt.mp hnot.2
    linarith
  obtain ⟨f₁, hf₁_supp, hf₁_smooth, hf₁_range⟩ := hW₁_open.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  obtain ⟨f₂, hf₂_supp, hf₂_smooth, hf₂_range⟩ := hW₂_open.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have hf₁_nn : ∀ x, 0 ≤ f₁ x := fun x => (hf₁_range (Set.mem_range_self x)).1
  have hf₂_nn : ∀ x, 0 ≤ f₂ x := fun x => (hf₂_range (Set.mem_range_self x)).1
  have hsum_pos : ∀ x ∈ V₁ ∪ V₂, 0 < f₁ x + f₂ x := by
    intro x hx
    rcases hU_sub_W hx with hx1 | hx2
    · have hne : f₁ x ≠ 0 := by rwa [← Function.mem_support, hf₁_supp]
      have hpos : 0 < f₁ x := lt_of_le_of_ne (hf₁_nn x) hne.symm
      linarith [hf₂_nn x]
    · have hne : f₂ x ≠ 0 := by rwa [← Function.mem_support, hf₂_supp]
      have hpos : 0 < f₂ x := lt_of_le_of_ne (hf₂_nn x) hne.symm
      linarith [hf₁_nn x]
  let ρ₁ : E → ℝ := fun x => f₁ x / (f₁ x + f₂ x)
  let ρ₂ : E → ℝ := fun x => f₂ x / (f₁ x + f₂ x)
  refine ⟨ρ₁, ρ₂, ?_, ?_, ?_, ?_, ?_⟩
  · exact hf₁_smooth.contDiffOn.div (hf₁_smooth.add hf₂_smooth).contDiffOn
      fun x hx => (hsum_pos x hx).ne'
  · exact hf₂_smooth.contDiffOn.div (hf₁_smooth.add hf₂_smooth).contDiffOn
      fun x hx => (hsum_pos x hx).ne'
  · intro x hx
    dsimp [ρ₁, ρ₂]
    rw [← add_div, div_self (hsum_pos x hx).ne']
  · intro x ⟨hx_u, hx1⟩
    have hx_not_cl : x ∉ closure W₁ := fun hcl => hx1 (hW₁_cl ⟨hcl, hx_u⟩)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx_not_cl] with y hy
    have hy_not_W₁ : y ∉ W₁ := fun h => hy (subset_closure h)
    have hf1_0 : f₁ y = 0 := by
      by_contra hne
      exact hy_not_W₁ (hf₁_supp ▸ hne)
    simp [ρ₁, hf1_0]
  · intro x ⟨hx_u, hx2⟩
    have hx_not_cl : x ∉ closure W₂ := fun hcl => hx2 (hW₂_cl ⟨hcl, hx_u⟩)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx_not_cl] with y hy
    have hy_not_W₂ : y ∉ W₂ := fun h => hy (subset_closure h)
    have hf2_0 : f₂ y = 0 := by
      by_contra hne
      exact hy_not_W₂ (hf₂_supp ▸ hne)
    simp [ρ₂, hf2_0]

open scoped Classical in
omit [FiniteDimensional ℝ E] in
/-- Extension by zero of `(ρ y : ℝ) • α y` across a set where `ρ` vanishes near the boundary. -/
lemma contDiffOn_cutoff_smul {q : ℕ} {U V : Set E} {ρ : E → ℝ} {α : AmbientForm E q}
    (hU : IsOpen U) (hV : IsOpen V)
    (hρ_sm : ContDiffOn ℝ CInf ρ U)
    (hρ_zero : ∀ x ∈ U \ V, ρ =ᶠ[𝓝 x] 0)
    (hα_sm : ContDiffOn ℝ CInf α (U ∩ V)) :
    ContDiffOn ℝ CInf (fun y => if y ∈ V then (ρ y : ℝ) • α y else 0) U := by
  intro x hxU
  by_cases hxV : x ∈ V
  · have hUV : IsOpen (U ∩ V) := hU.inter hV
    have hρ_at : ContDiffAt ℝ CInf ρ x := hρ_sm.contDiffAt (hU.mem_nhds hxU)
    have hα_at : ContDiffAt ℝ CInf α x := hα_sm.contDiffAt (hUV.mem_nhds ⟨hxU, hxV⟩)
    have hsm_at : ContDiffAt ℝ CInf (fun y => (ρ y : ℝ) • α y) x := hρ_at.smul hα_at
    have hev : (fun y => if y ∈ V then (ρ y : ℝ) • α y else 0) =ᶠ[𝓝 x]
        fun y => (ρ y : ℝ) • α y := by
      filter_upwards [hV.mem_nhds hxV] with y hy
      rw [if_pos hy]
    exact (hsm_at.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hev : (fun y => if y ∈ V then (ρ y : ℝ) • α y else 0) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hρ_zero x ⟨hxU, hxV⟩] with y hy
      change (if y ∈ V then (ρ y : ℝ) • α y else 0) = 0
      by_cases hyV : y ∈ V
      · rw [if_pos hyV]; ext v; simp [show ρ y = 0 from hy]
      · rw [if_neg hyV]
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Mayer–Vietoris finite-dimensionality step for a union of two open sets `V₁ ∪ V₂`. -/
lemma finiteDimensional_dRCohomology_union (V₁ V₂ : TopologicalSpace.Opens E) (q : ℕ)
    (h1 : FiniteDimensional ℂ (dRCohomology V₁ q))
    (h2 : FiniteDimensional ℂ (dRCohomology V₂ q))
    (h12 : ∀ p, q = p + 1 → FiniteDimensional ℂ (dRCohomology (V₁ ⊓ V₂) p)) :
    FiniteDimensional ℂ (dRCohomology (V₁ ⊔ V₂) q) := by
  classical
  let R : dRCohomology (V₁ ⊔ V₂) q →ₗ[ℂ] dRCohomology V₁ q × dRCohomology V₂ q :=
    (dRRestrict le_sup_left q).prod (dRRestrict le_sup_right q)
  cases q with
  | zero =>
    have hR_inj : Function.Injective R := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      rcases Submodule.Quotient.mk_surjective _ c with ⟨ω, rfl⟩
      have hker1 : dRRestrict le_sup_left 0 (Submodule.Quotient.mk ω) = 0 :=
        congrArg Prod.fst hc
      have hker2 : dRRestrict le_sup_right 0 (Submodule.Quotient.mk ω) = 0 :=
        congrArg Prod.snd hc
      rw [dRRestrict_mk, Submodule.Quotient.mk_eq_zero] at hker1 hker2
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      intro x hx
      rcases hx with hx1 | hx2
      · exact hker1 hx1
      · exact hker2 hx2
    exact FiniteDimensional.of_injective R hR_inj
  | succ p =>
    have : FiniteDimensional ℂ (dRCohomology (V₁ ⊓ V₂) p) := h12 p rfl
    obtain ⟨ρ₁, ρ₂, hρ₁_sm, hρ₂_sm, hρ_sum, hρ₁_zero, hρ₂_zero⟩ :=
      exists_smooth_partition_two V₁.isOpen V₂.isOpen
    -- Construct the connecting homomorphism δ : H^p(V₁ ∩ V₂) → H^{p+1}(V₁ ∪ V₂)
    let cut2 : AmbientForm E p → AmbientForm E p :=
      fun β y => if y ∈ (V₂ : Set E) then (ρ₂ y : ℝ) • β y else 0
    let cut1 : AmbientForm E p → AmbientForm E p :=
      fun β y => if y ∈ (V₁ : Set E) then (ρ₁ y : ℝ) • β y else 0
    have hcut2_sm : ∀ β : AmbientForm E p, ContDiffOn ℝ CInf β (V₁ ⊓ V₂ : TopologicalSpace.Opens E) →
        ContDiffOn ℝ CInf (cut2 β) V₁ := fun β hβ =>
      contDiffOn_cutoff_smul V₁.isOpen V₂.isOpen (hρ₂_sm.mono Set.subset_union_left)
        (fun x hx => hρ₂_zero x ⟨Or.inl hx.1, hx.2⟩) hβ
    have hcut1_sm : ∀ β : AmbientForm E p, ContDiffOn ℝ CInf β (V₁ ⊓ V₂ : TopologicalSpace.Opens E) →
        ContDiffOn ℝ CInf (cut1 β) V₂ := fun β hβ =>
      contDiffOn_cutoff_smul V₂.isOpen V₁.isOpen (hρ₁_sm.mono Set.subset_union_right)
        (fun x hx => hρ₁_zero x ⟨Or.inr hx.1, hx.2⟩)
        (by simpa [Set.inter_comm] using hβ)
    let δRaw : AmbientForm E p → AmbientForm E (p + 1) :=
      fun β x => if x ∈ (V₁ : Set E) then extDeriv (cut2 β) x else - extDeriv (cut1 β) x
    have hδ_agree : ∀ β : ClosedForm (V₁ ⊓ V₂) p, ∀ x ∈ (V₁ ⊓ V₂ : TopologicalSpace.Opens E),
        extDeriv (cut2 β.val) x = - extDeriv (cut1 β.val) x := by
      intro β x hx
      have h12_open : IsOpen ((V₁ ⊓ V₂ : TopologicalSpace.Opens E) : Set E) := (V₁ ⊓ V₂).isOpen
      have hev : (cut1 β.val + cut2 β.val) =ᶠ[𝓝 x] β.val := by
        filter_upwards [h12_open.mem_nhds hx] with y hy
        ext v
        simp only [Pi.add_apply, cut1, cut2, if_pos hy.1, if_pos hy.2,
          ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply]
        rw [← add_smul, hρ_sum y (Or.inl hy.1), one_smul]
      have hd1 : DifferentiableAt ℝ (cut1 β.val) x :=
        ((hcut1_sm β.val β.smooth).contDiffAt (V₂.isOpen.mem_nhds hx.2)).differentiableAt (by simp [CInf])
      have hd2 : DifferentiableAt ℝ (cut2 β.val) x :=
        ((hcut2_sm β.val β.smooth).contDiffAt (V₁.isOpen.mem_nhds hx.1)).differentiableAt (by simp [CInf])
      have hadd := extDeriv_add hd1 hd2
      rw [hev.extDeriv_eq, β.closed x hx] at hadd
      exact eq_neg_of_add_eq_zero_right hadd.symm
    have hδ_eq_V₁ : ∀ β : AmbientForm E p, Set.EqOn (δRaw β) (extDeriv (cut2 β)) V₁ :=
      fun β x hx => by dsimp only [δRaw]; exact if_pos hx
    have hδ_eq_V₂ : ∀ β : ClosedForm (V₁ ⊓ V₂) p,
        Set.EqOn (δRaw β.val) (fun x => - extDeriv (cut1 β.val) x) V₂ := by
      intro β x hx
      dsimp only [δRaw]
      by_cases hx1 : x ∈ (V₁ : Set E)
      · rw [if_pos hx1]
        exact hδ_agree β x ⟨hx1, hx⟩
      · rw [if_neg hx1]
    have hδ_closed : ∀ β : ClosedForm (V₁ ⊓ V₂) p,
        ContDiffOn ℝ CInf (δRaw β.val) (V₁ ⊔ V₂ : TopologicalSpace.Opens E) ∧
        ∀ x ∈ (V₁ ⊔ V₂ : TopologicalSpace.Opens E), extDeriv (δRaw β.val) x = 0 := by
      intro β
      have hsm1 : ContDiffOn ℝ CInf (extDeriv (cut2 β.val)) V₁ :=
        contDiffOn_extDeriv (hcut2_sm β.val β.smooth)
      have hsm2 : ContDiffOn ℝ CInf (fun x => - extDeriv (cut1 β.val) x) V₂ :=
        (contDiffOn_extDeriv (hcut1_sm β.val β.smooth)).neg
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases hx with hx1 | hx2
        · have hev : δRaw β.val =ᶠ[𝓝 x] extDeriv (cut2 β.val) :=
            Filter.eventually_of_mem (V₁.isOpen.mem_nhds hx1) fun y hy => hδ_eq_V₁ β.val hy
          exact ((hsm1.contDiffAt (V₁.isOpen.mem_nhds hx1)).congr_of_eventuallyEq hev).contDiffWithinAt
        · have hev : δRaw β.val =ᶠ[𝓝 x] fun y => - extDeriv (cut1 β.val) y :=
            Filter.eventually_of_mem (V₂.isOpen.mem_nhds hx2) fun y hy => hδ_eq_V₂ β hy
          exact ((hsm2.contDiffAt (V₂.isOpen.mem_nhds hx2)).congr_of_eventuallyEq hev).contDiffWithinAt
      · intro x hx
        rcases hx with hx1 | hx2
        · have hev : δRaw β.val =ᶠ[𝓝 x] extDeriv (cut2 β.val) :=
            Filter.eventually_of_mem (V₁.isOpen.mem_nhds hx1) fun y hy => hδ_eq_V₁ β.val hy
          rw [hev.extDeriv_eq]
          exact extDeriv_extDeriv_apply ((hcut2_sm β.val β.smooth).contDiffAt (V₁.isOpen.mem_nhds hx1))
            minSmoothness_two_le_CInf
        · have hev : δRaw β.val =ᶠ[𝓝 x] fun y => - extDeriv (cut1 β.val) y :=
            Filter.eventually_of_mem (V₂.isOpen.mem_nhds hx2) fun y hy => hδ_eq_V₂ β hy
          rw [hev.extDeriv_eq]
          have hneg : (fun y => - extDeriv (cut1 β.val) y) = fun y => ((-1 : ℂ) • extDeriv (cut1 β.val) y) := by
            ext y v; simp
          rw [hneg, extDeriv_csmul (-1 : ℂ)
            (((contDiffOn_extDeriv (hcut1_sm β.val β.smooth)).contDiffAt (V₂.isOpen.mem_nhds hx2)).differentiableAt
              (by simp [CInf]))]
          rw [extDeriv_extDeriv_apply ((hcut1_sm β.val β.smooth).contDiffAt (V₂.isOpen.mem_nhds hx2))
            minSmoothness_two_le_CInf, smul_zero]
    let δCF : ClosedForm (V₁ ⊓ V₂) p → ClosedForm (V₁ ⊔ V₂) (p + 1) :=
      fun β => ⟨δRaw β.val, (hδ_closed β).1, (hδ_closed β).2⟩
    let δLin : ClosedForm (V₁ ⊓ V₂) p →ₗ[ℂ] dRCohomology (V₁ ⊔ V₂) (p + 1) :=
      { toFun := fun β => Submodule.Quotient.mk (δCF β)
        map_add' := fun β₁ β₂ => by
          rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
          change IsExactOn (V₁ ⊔ V₂) (p + 1) (δCF (β₁ + β₂) - (δCF β₁ + δCF β₂)).val
          apply eqOn_zero_isExactOn
          intro x hx
          change δRaw (β₁.val + β₂.val) x - (δRaw β₁.val x + δRaw β₂.val x) = 0
          have hc2 : cut2 (β₁.val + β₂.val) = cut2 β₁.val + cut2 β₂.val := by
            ext y v
            by_cases hy : y ∈ (V₂ : Set E)
            · simp only [cut2, if_pos hy, Pi.add_apply, ContinuousAlternatingMap.add_apply,
                ContinuousAlternatingMap.smul_apply, smul_add]
            · simp only [cut2, if_neg hy, Pi.add_apply, add_zero]
          have hc1 : cut1 (β₁.val + β₂.val) = cut1 β₁.val + cut1 β₂.val := by
            ext y v
            by_cases hy : y ∈ (V₁ : Set E)
            · simp only [cut1, if_pos hy, Pi.add_apply, ContinuousAlternatingMap.add_apply,
                ContinuousAlternatingMap.smul_apply, smul_add]
            · simp only [cut1, if_neg hy, Pi.add_apply, add_zero]
          rcases hx with hx1 | hx2
          · rw [hδ_eq_V₁ _ hx1, hδ_eq_V₁ _ hx1, hδ_eq_V₁ _ hx1, hc2,
              extDeriv_add
                (((hcut2_sm _ β₁.smooth).contDiffAt (V₁.isOpen.mem_nhds hx1)).differentiableAt (by simp [CInf]))
                (((hcut2_sm _ β₂.smooth).contDiffAt (V₁.isOpen.mem_nhds hx1)).differentiableAt (by simp [CInf])),
              sub_self]
          · have h12 := hδ_eq_V₂ (β₁ + β₂) hx2
            have h1 := hδ_eq_V₂ β₁ hx2
            have h2 := hδ_eq_V₂ β₂ hx2
            change δRaw (β₁ + β₂).val x - (δRaw β₁.val x + δRaw β₂.val x) = 0
            rw [h12, h1, h2]
            change -extDeriv (cut1 (β₁.val + β₂.val)) x - (-extDeriv (cut1 β₁.val) x + -extDeriv (cut1 β₂.val) x) = 0
            rw [hc1, extDeriv_add
                (((hcut1_sm _ β₁.smooth).contDiffAt (V₂.isOpen.mem_nhds hx2)).differentiableAt (by simp [CInf]))
                (((hcut1_sm _ β₂.smooth).contDiffAt (V₂.isOpen.mem_nhds hx2)).differentiableAt (by simp [CInf]))]
            abel
        map_smul' := fun c β => by
          simp only [RingHom.id_apply]
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
          change IsExactOn (V₁ ⊔ V₂) (p + 1) (δCF (c • β) - c • δCF β).val
          apply eqOn_zero_isExactOn
          intro x hx
          change δRaw (fun y => c • β.val y) x - c • δRaw β.val x = 0
          have hc2 : cut2 (fun y => c • β.val y) = fun y => c • cut2 β.val y := by
            ext y v
            by_cases hy : y ∈ (V₂ : Set E)
            · simp only [cut2, if_pos hy, ContinuousAlternatingMap.smul_apply]
              rw [smul_comm]
            · simp only [cut2, if_neg hy, ContinuousAlternatingMap.smul_apply]
              change (0 : ℂ) = c * 0
              ring
          have hc1 : cut1 (fun y => c • β.val y) = fun y => c • cut1 β.val y := by
            ext y v
            by_cases hy : y ∈ (V₁ : Set E)
            · simp only [cut1, if_pos hy, ContinuousAlternatingMap.smul_apply]
              rw [smul_comm]
            · simp only [cut1, if_neg hy, ContinuousAlternatingMap.smul_apply]
              change (0 : ℂ) = c * 0
              ring
          rcases hx with hx1 | hx2
          · rw [hδ_eq_V₁ _ hx1, hδ_eq_V₁ _ hx1, hc2,
              extDeriv_csmul c (((hcut2_sm _ β.smooth).contDiffAt (V₁.isOpen.mem_nhds hx1)).differentiableAt
                (by simp [CInf])), sub_self]
          · have hcβ := hδ_eq_V₂ (c • β) hx2
            have hβ' := hδ_eq_V₂ β hx2
            change δRaw (c • β).val x - c • δRaw β.val x = 0
            rw [hcβ, hβ']
            change -extDeriv (cut1 (fun y => c • β.val y)) x - c • (-extDeriv (cut1 β.val) x) = 0
            rw [hc1, extDeriv_csmul c (((hcut1_sm _ β.smooth).contDiffAt (V₂.isOpen.mem_nhds hx2)).differentiableAt
                (by simp [CInf]))]
            ext v; simp }
    have hδ_ker : ExactSubmodule (V₁ ⊓ V₂) p ≤ LinearMap.ker δLin := by
      intro β hβ_ex
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk (δCF β) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      cases p with
      | zero =>
        change IsExactOn (V₁ ⊔ V₂) 1 (δCF β).val
        apply eqOn_zero_isExactOn
        intro x hx
        change δRaw β.val x = 0
        rcases hx with hx1 | hx2
        · rw [hδ_eq_V₁ _ hx1]
          have hev : cut2 β.val =ᶠ[𝓝 x] 0 := by
            by_cases hx2 : x ∈ (V₂ : Set E)
            · filter_upwards [(V₁ ⊓ V₂).isOpen.mem_nhds ⟨hx1, hx2⟩] with y hy
              ext v
              have h0 : β.val y v = 0 := congrArg (fun A => A v) (hβ_ex hy)
              change (if y ∈ (V₂ : Set E) then ρ₂ y • β.val y else 0) v = 0
              rw [if_pos hy.2, ContinuousAlternatingMap.smul_apply, h0, smul_zero]
            · filter_upwards [hρ₂_zero x ⟨Or.inl hx1, hx2⟩] with y hy
              ext v
              change (if y ∈ (V₂ : Set E) then ρ₂ y • β.val y else 0) v = 0
              by_cases hy2 : y ∈ (V₂ : Set E)
              · rw [if_pos hy2, ContinuousAlternatingMap.smul_apply, show ρ₂ y = 0 from hy, zero_smul]
              · rw [if_neg hy2]; rfl
          rw [hev.extDeriv_eq]; exact extDeriv_zero_apply x
        · rw [hδ_eq_V₂ β hx2]
          dsimp only
          have hev : cut1 β.val =ᶠ[𝓝 x] 0 := by
            by_cases hx1 : x ∈ (V₁ : Set E)
            · filter_upwards [(V₁ ⊓ V₂).isOpen.mem_nhds ⟨hx1, hx2⟩] with y hy
              ext v
              have h0 : β.val y v = 0 := congrArg (fun A => A v) (hβ_ex hy)
              change (if y ∈ (V₁ : Set E) then ρ₁ y • β.val y else 0) v = 0
              rw [if_pos hy.1, ContinuousAlternatingMap.smul_apply, h0, smul_zero]
            · filter_upwards [hρ₁_zero x ⟨Or.inr hx2, hx1⟩] with y hy
              ext v
              change (if y ∈ (V₁ : Set E) then ρ₁ y • β.val y else 0) v = 0
              by_cases hy1 : y ∈ (V₁ : Set E)
              · rw [if_pos hy1, ContinuousAlternatingMap.smul_apply, show ρ₁ y = 0 from hy, zero_smul]
              · rw [if_neg hy1]; rfl
          rw [hev.extDeriv_eq, extDeriv_zero_apply x, neg_zero]
      | succ r =>
        rcases hβ_ex with ⟨γ, hγ_sm, hγ_eq⟩
        let γ₂ : AmbientForm E r := fun y => if y ∈ (V₂ : Set E) then (ρ₂ y : ℝ) • γ y else 0
        let γ₁ : AmbientForm E r := fun y => if y ∈ (V₁ : Set E) then (ρ₁ y : ℝ) • γ y else 0
        have hγ₂_sm : ContDiffOn ℝ CInf γ₂ V₁ :=
          contDiffOn_cutoff_smul V₁.isOpen V₂.isOpen (hρ₂_sm.mono Set.subset_union_left)
            (fun x hx => hρ₂_zero x ⟨Or.inl hx.1, hx.2⟩) hγ_sm
        have hγ₁_sm : ContDiffOn ℝ CInf γ₁ V₂ :=
          contDiffOn_cutoff_smul V₂.isOpen V₁.isOpen (hρ₁_sm.mono Set.subset_union_right)
            (fun x hx => hρ₁_zero x ⟨Or.inr hx.1, hx.2⟩)
            (by simpa [Set.inter_comm] using hγ_sm)
        let τ : AmbientForm E (r + 1) := fun y =>
          if y ∈ (V₁ : Set E) then cut2 β.val y - extDeriv γ₂ y
          else - cut1 β.val y + extDeriv γ₁ y
        have hτ_agree : ∀ x ∈ (V₁ ⊓ V₂ : TopologicalSpace.Opens E),
            cut2 β.val x - extDeriv γ₂ x = - cut1 β.val x + extDeriv γ₁ x := by
          intro x hx
          have hevγ : (γ₁ + γ₂) =ᶠ[𝓝 x] γ := by
            filter_upwards [(V₁ ⊓ V₂).isOpen.mem_nhds hx] with y hy
            ext v
            simp only [Pi.add_apply, γ₁, γ₂, if_pos hy.1, if_pos hy.2,
              ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply]
            rw [← add_smul, hρ_sum y (Or.inl hy.1), one_smul]
          have hdγ1 : DifferentiableAt ℝ γ₁ x :=
            (hγ₁_sm.contDiffAt (V₂.isOpen.mem_nhds hx.2)).differentiableAt (by simp [CInf])
          have hdγ2 : DifferentiableAt ℝ γ₂ x :=
            (hγ₂_sm.contDiffAt (V₁.isOpen.mem_nhds hx.1)).differentiableAt (by simp [CInf])
          have hsum_dγ : extDeriv γ₁ x + extDeriv γ₂ x = β.val x := by
            rw [← extDeriv_add hdγ1 hdγ2, hevγ.extDeriv_eq, ← hγ_eq hx]
          have hsum_cut : cut1 β.val x + cut2 β.val x = β.val x := by
            ext v
            simp only [cut1, cut2, if_pos hx.1, if_pos hx.2,
              ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply]
            rw [← add_smul, hρ_sum x (Or.inl hx.1), one_smul]
          have h1 : cut2 β.val x = β.val x - cut1 β.val x := eq_sub_of_add_eq' hsum_cut
          have h2 : extDeriv γ₂ x = β.val x - extDeriv γ₁ x := eq_sub_of_add_eq' hsum_dγ
          rw [h1, h2]
          abel
        have hτ_V₁ : Set.EqOn τ (fun y => cut2 β.val y - extDeriv γ₂ y) V₁ :=
          fun x hx => by dsimp only [τ]; exact if_pos hx
        have hτ_V₂ : Set.EqOn τ (fun y => - cut1 β.val y + extDeriv γ₁ y) V₂ := by
          intro x hx
          dsimp only [τ]
          by_cases hx1 : x ∈ (V₁ : Set E)
          · rw [if_pos hx1]; exact hτ_agree x ⟨hx1, hx⟩
          · rw [if_neg hx1]
        have hτ_sm : ContDiffOn ℝ CInf τ (V₁ ⊔ V₂ : TopologicalSpace.Opens E) := by
          intro x hx
          rcases hx with hx1 | hx2
          · have hev : τ =ᶠ[𝓝 x] fun y => cut2 β.val y - extDeriv γ₂ y :=
              Filter.eventually_of_mem (V₁.isOpen.mem_nhds hx1) fun y hy => hτ_V₁ hy
            have h1 := (hcut2_sm β.val β.smooth).sub (contDiffOn_extDeriv hγ₂_sm)
            exact ((h1.contDiffAt (V₁.isOpen.mem_nhds hx1)).congr_of_eventuallyEq hev).contDiffWithinAt
          · have hev : τ =ᶠ[𝓝 x] fun y => - cut1 β.val y + extDeriv γ₁ y :=
              Filter.eventually_of_mem (V₂.isOpen.mem_nhds hx2) fun y hy => hτ_V₂ hy
            have h2 := (hcut1_sm β.val β.smooth).neg.add (contDiffOn_extDeriv hγ₁_sm)
            exact ((h2.contDiffAt (V₂.isOpen.mem_nhds hx2)).congr_of_eventuallyEq hev).contDiffWithinAt
        refine ⟨τ, hτ_sm, fun x hx => ?_⟩
        change δRaw β.val x = extDeriv τ x
        rcases hx with hx1 | hx2
        · have hev : τ =ᶠ[𝓝 x] fun y => cut2 β.val y + (-1 : ℂ) • extDeriv γ₂ y :=
            Filter.eventually_of_mem (V₁.isOpen.mem_nhds hx1) fun y hy => by
              rw [hτ_V₁ hy]; ext v; simp [sub_eq_add_neg]
          rw [hδ_eq_V₁ _ hx1, hev.extDeriv_eq]
          have hd1 : DifferentiableAt ℝ (cut2 β.val) x :=
            ((hcut2_sm β.val β.smooth).contDiffAt (V₁.isOpen.mem_nhds hx1)).differentiableAt (by simp [CInf])
          have hd2 : DifferentiableAt ℝ (extDeriv γ₂) x :=
            ((contDiffOn_extDeriv hγ₂_sm).contDiffAt (V₁.isOpen.mem_nhds hx1)).differentiableAt (by simp [CInf])
          have hd2' : DifferentiableAt ℝ (fun y => (-1 : ℂ) • extDeriv γ₂ y) x :=
            (((-1 : ℂ) • ContinuousLinearMap.id ℂ (E [⋀^Fin (r + 1)]→L[ℝ] ℂ)).restrictScalars ℝ).differentiableAt.comp x hd2
          rw [extDeriv_fun_add hd1 hd2', extDeriv_csmul (-1 : ℂ) hd2,
            extDeriv_extDeriv_apply (hγ₂_sm.contDiffAt (V₁.isOpen.mem_nhds hx1))
              minSmoothness_two_le_CInf, smul_zero, add_zero]
        · have hev : τ =ᶠ[𝓝 x] fun y => (-1 : ℂ) • cut1 β.val y + extDeriv γ₁ y :=
            Filter.eventually_of_mem (V₂.isOpen.mem_nhds hx2) fun y hy => by
              rw [hτ_V₂ hy]; ext v; simp
          rw [hδ_eq_V₂ β hx2, hev.extDeriv_eq]
          have hd1 : DifferentiableAt ℝ (cut1 β.val) x :=
            ((hcut1_sm β.val β.smooth).contDiffAt (V₂.isOpen.mem_nhds hx2)).differentiableAt (by simp [CInf])
          have hd1' : DifferentiableAt ℝ (fun y => (-1 : ℂ) • cut1 β.val y) x :=
            (((-1 : ℂ) • ContinuousLinearMap.id ℂ (E [⋀^Fin (r + 1)]→L[ℝ] ℂ)).restrictScalars ℝ).differentiableAt.comp x hd1
          have hd2 : DifferentiableAt ℝ (extDeriv γ₁) x :=
            ((contDiffOn_extDeriv hγ₁_sm).contDiffAt (V₂.isOpen.mem_nhds hx2)).differentiableAt (by simp [CInf])
          rw [extDeriv_fun_add hd1' hd2, extDeriv_csmul (-1 : ℂ) hd1,
            extDeriv_extDeriv_apply (hγ₁_sm.contDiffAt (V₂.isOpen.mem_nhds hx2))
              minSmoothness_two_le_CInf, add_zero]
          ext v; simp
    let δ : dRCohomology (V₁ ⊓ V₂) p →ₗ[ℂ] dRCohomology (V₁ ⊔ V₂) (p + 1) :=
      Submodule.liftQ (ExactSubmodule (V₁ ⊓ V₂) p) δLin hδ_ker
    -- Exactness: ker R ≤ range δ
    have hker_le : LinearMap.ker R ≤ LinearMap.range δ := by
      intro c hc
      rcases Submodule.Quotient.mk_surjective _ c with ⟨ω, rfl⟩
      have hker1 : dRRestrict le_sup_left (p + 1) (Submodule.Quotient.mk ω) = 0 :=
        congrArg Prod.fst hc
      have hker2 : dRRestrict le_sup_right (p + 1) (Submodule.Quotient.mk ω) = 0 :=
        congrArg Prod.snd hc
      rw [dRRestrict_mk, Submodule.Quotient.mk_eq_zero] at hker1 hker2
      rcases hker1 with ⟨α₁, hα₁_sm, hα₁_eq⟩
      rcases hker2 with ⟨α₂, hα₂_sm, hα₂_eq⟩
      let β : ClosedForm (V₁ ⊓ V₂) p :=
        ⟨α₁ - α₂, (hα₁_sm.mono Set.inter_subset_left).sub (hα₂_sm.mono Set.inter_subset_right),
          fun x hx => by
            have hd1 : DifferentiableAt ℝ α₁ x :=
              (hα₁_sm.contDiffAt (V₁.isOpen.mem_nhds hx.1)).differentiableAt (by simp [CInf])
            have hd2 : DifferentiableAt ℝ α₂ x :=
              (hα₂_sm.contDiffAt (V₂.isOpen.mem_nhds hx.2)).differentiableAt (by simp [CInf])
            have hd2' : DifferentiableAt ℝ (fun y => (-1 : ℂ) • α₂ y) x :=
              (((-1 : ℂ) • ContinuousLinearMap.id ℂ (E [⋀^Fin p]→L[ℝ] ℂ)).restrictScalars ℝ).differentiableAt.comp x hd2
            have hsub : (α₁ - α₂) = fun y => α₁ y + (-1 : ℂ) • α₂ y := by ext y v; simp [sub_eq_add_neg]
            rw [hsub, extDeriv_fun_add hd1 hd2', extDeriv_csmul (-1 : ℂ) hd2,
              ← hα₁_eq hx.1, ← hα₂_eq hx.2]
            ext v; simp⟩
      refine ⟨Submodule.Quotient.mk β, ?_⟩
      change Submodule.Quotient.mk (δCF β) = Submodule.Quotient.mk ω
      rw [Submodule.Quotient.eq]
      let σ₁ : AmbientForm E p := fun y => if y ∈ (V₁ : Set E) then (ρ₁ y : ℝ) • α₁ y else 0
      let σ₂ : AmbientForm E p := fun y => if y ∈ (V₂ : Set E) then (ρ₂ y : ℝ) • α₂ y else 0
      let σ : AmbientForm E p := fun y => -(σ₁ y + σ₂ y)
      have hσ₁_sm : ContDiffOn ℝ CInf σ₁ (V₁ ⊔ V₂ : TopologicalSpace.Opens E) :=
        contDiffOn_cutoff_smul (V₁ ⊔ V₂).isOpen V₁.isOpen hρ₁_sm hρ₁_zero
          (hα₁_sm.mono Set.inter_subset_right)
      have hσ₂_sm : ContDiffOn ℝ CInf σ₂ (V₁ ⊔ V₂ : TopologicalSpace.Opens E) :=
        contDiffOn_cutoff_smul (V₁ ⊔ V₂).isOpen V₂.isOpen hρ₂_sm hρ₂_zero
          (hα₂_sm.mono Set.inter_subset_right)
      have hσ_sm : ContDiffOn ℝ CInf σ (V₁ ⊔ V₂ : TopologicalSpace.Opens E) :=
        (hσ₁_sm.add hσ₂_sm).neg
      refine ⟨σ, hσ_sm, fun x hx => ?_⟩
      change δRaw β.val x - ω.val x = extDeriv σ x
      rcases hx with hx1 | hx2
      · have hev : σ =ᶠ[𝓝 x] fun y => cut2 β.val y + (-1 : ℂ) • α₁ y := by
          filter_upwards [V₁.isOpen.mem_nhds hx1] with y hy1
          by_cases hy2 : y ∈ (V₂ : Set E)
          · have hρ1 : ρ₁ y = 1 - ρ₂ y := eq_sub_of_add_eq (hρ_sum y (Or.inl hy1))
            ext v
            simp only [σ, σ₁, σ₂, cut2, β, if_pos hy1, if_pos hy2, hρ1, Pi.sub_apply,
              ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.add_apply,
              ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
              Complex.real_smul]
            push_cast; ring
          · have hρ2 : ρ₂ y = 0 := (hρ₂_zero y ⟨Or.inl hy1, hy2⟩).self_of_nhds
            have hρ1 : ρ₁ y = 1 := by linarith [hρ_sum y (Or.inl hy1)]
            ext v
            simp only [σ, σ₁, σ₂, cut2, if_pos hy1, if_neg hy2, hρ1, add_zero, one_smul,
              ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.add_apply,
              ContinuousAlternatingMap.smul_apply]
            change -(α₁ y v) = 0 + (-1 : ℂ) * α₁ y v
            ring
        rw [hδ_eq_V₁ β.val hx1, hev.extDeriv_eq]
        have hd1 : DifferentiableAt ℝ (cut2 β.val) x :=
          ((hcut2_sm β.val β.smooth).contDiffAt (V₁.isOpen.mem_nhds hx1)).differentiableAt (by simp [CInf])
        have hd2 : DifferentiableAt ℝ α₁ x :=
          (hα₁_sm.contDiffAt (V₁.isOpen.mem_nhds hx1)).differentiableAt (by simp [CInf])
        have hd2' : DifferentiableAt ℝ (fun y => (-1 : ℂ) • α₁ y) x :=
          (((-1 : ℂ) • ContinuousLinearMap.id ℂ (E [⋀^Fin p]→L[ℝ] ℂ)).restrictScalars ℝ).differentiableAt.comp x hd2
        rw [extDeriv_fun_add hd1 hd2', extDeriv_csmul (-1 : ℂ) hd2, ← hα₁_eq hx1]
        ext v; simp [sub_eq_add_neg]
      · have hev : σ =ᶠ[𝓝 x] fun y => (-1 : ℂ) • cut1 β.val y + (-1 : ℂ) • α₂ y := by
          filter_upwards [V₂.isOpen.mem_nhds hx2] with y hy2
          by_cases hy1 : y ∈ (V₁ : Set E)
          · have hρ2 : ρ₂ y = 1 - ρ₁ y := eq_sub_of_add_eq' (hρ_sum y (Or.inr hy2))
            ext v
            simp only [σ, σ₁, σ₂, cut1, β, if_pos hy1, if_pos hy2, hρ2, Pi.sub_apply,
              ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.add_apply,
              ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
              Complex.real_smul]
            push_cast; ring
          · have hρ1 : ρ₁ y = 0 := (hρ₁_zero y ⟨Or.inr hy2, hy1⟩).self_of_nhds
            have hρ2 : ρ₂ y = 1 := by linarith [hρ_sum y (Or.inr hy2)]
            ext v
            simp only [σ, σ₁, σ₂, cut1, if_pos hy2, if_neg hy1, hρ2, zero_add, one_smul,
              ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.add_apply,
              ContinuousAlternatingMap.smul_apply]
            change -(α₂ y v) = (-1 : ℂ) * 0 + (-1 : ℂ) * α₂ y v
            ring
        rw [hδ_eq_V₂ β hx2, hev.extDeriv_eq]
        have hd1 : DifferentiableAt ℝ (cut1 β.val) x :=
          ((hcut1_sm β.val β.smooth).contDiffAt (V₂.isOpen.mem_nhds hx2)).differentiableAt (by simp [CInf])
        have hd1' : DifferentiableAt ℝ (fun y => (-1 : ℂ) • cut1 β.val y) x :=
          (((-1 : ℂ) • ContinuousLinearMap.id ℂ (E [⋀^Fin p]→L[ℝ] ℂ)).restrictScalars ℝ).differentiableAt.comp x hd1
        have hd2 : DifferentiableAt ℝ α₂ x :=
          (hα₂_sm.contDiffAt (V₂.isOpen.mem_nhds hx2)).differentiableAt (by simp [CInf])
        have hd2' : DifferentiableAt ℝ (fun y => (-1 : ℂ) • α₂ y) x :=
          (((-1 : ℂ) • ContinuousLinearMap.id ℂ (E [⋀^Fin p]→L[ℝ] ℂ)).restrictScalars ℝ).differentiableAt.comp x hd2
        rw [extDeriv_fun_add hd1' hd2', extDeriv_csmul (-1 : ℂ) hd1, extDeriv_csmul (-1 : ℂ) hd2,
          ← hα₂_eq hx2]
        ext v; simp [sub_eq_add_neg]
    -- Finite-dimensionality from ker R ≤ range δ and FiniteDimensional (range R)
    have : FiniteDimensional ℂ (LinearMap.range δ) := Module.Finite.range δ
    have : FiniteDimensional ℂ (LinearMap.ker R) :=
      FiniteDimensional.of_injective (Submodule.inclusion hker_le) (Submodule.inclusion_injective hker_le)
    have : FiniteDimensional ℂ (LinearMap.range R) :=
      Submodule.finiteDimensional_of_le (le_top : LinearMap.range R ≤ ⊤)
    have : FiniteDimensional ℂ (dRCohomology (V₁ ⊔ V₂) (p + 1) ⧸ LinearMap.ker R) :=
      R.quotKerEquivRange.symm.finiteDimensional
    exact Module.Finite.of_submodule_quotient (LinearMap.ker R)

/-- Any finite union of open convex sets in `E` has finite-dimensional de Rham cohomology in every degree. -/
lemma finiteDimensional_dRCohomology_iUnion_convex :
    ∀ (m : ℕ) (Q : Fin m → TopologicalSpace.Opens E),
      (∀ i, Convex ℝ (Q i : Set E)) →
      ∀ q : ℕ, FiniteDimensional ℂ (dRCohomology (⨆ i, Q i) q) := by
  intro m
  induction m with
  | zero =>
    intro Q _ q
    have hbot : (⨆ i : Fin 0, Q i) = ⊥ := by simp
    rw [hbot]
    exact finiteDimensional_dRCohomology_of_convex (V := ⊥) convex_empty q
  | succ m ih =>
    intro Q hconv q
    let V₁ : TopologicalSpace.Opens E := ⨆ i : Fin m, Q i.castSucc
    let V₂ : TopologicalSpace.Opens E := Q (Fin.last m)
    have hsup : (⨆ i : Fin (m + 1), Q i) = V₁ ⊔ V₂ := by
      ext x
      simp only [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_sup,
        Set.mem_iUnion, Set.mem_union, V₁, V₂]
      constructor
      · rintro ⟨i, hi⟩
        refine Fin.lastCases ?_ (fun j => ?_) i hi
        · intro h; exact Or.inr h
        · intro h; exact Or.inl ⟨j, h⟩
      · rintro (⟨j, hj⟩ | h)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last m, h⟩
    rw [hsup]
    refine finiteDimensional_dRCohomology_union V₁ V₂ q
      (ih (fun i => Q i.castSucc) (fun i => hconv i.castSucc) q)
      (finiteDimensional_dRCohomology_of_convex (hconv (Fin.last m)) q)
      fun p _ => ?_
    have hinf : V₁ ⊓ V₂ = ⨆ i : Fin m, (Q i.castSucc ⊓ V₂) := by
      ext x
      simp [V₁, Set.mem_iUnion, Set.mem_inter_iff]
    rw [hinf]
    exact ih (fun i => Q i.castSucc ⊓ V₂)
      (fun i => (hconv i.castSucc).inter (hconv (Fin.last m))) p

end DeRhamCohomology

/-! ### Section 5: Stokes' Theorem on the Standard Affine Simplex -/

section StokesSimplex

/-- Compactness of `stdSimplex m ⊆ Param m`. -/
lemma isCompact_stdSimplex (m : ℕ) : IsCompact (stdSimplex m) := by
  have hclosed : IsClosed (stdSimplex m) := by
    have h1 : IsClosed {u : Param m | ∀ i, 0 ≤ u i} := by
      have : {u : Param m | ∀ i, 0 ≤ u i} = ⋂ i : Fin m, {u : Param m | 0 ≤ u i} := by
        ext u; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {u : Param m | ∑ i, u i ≤ 1} :=
      isClosed_le (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hsub : stdSimplex m ⊆ Metric.closedBall (0 : Param m) 1 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_of_nonneg (hu.1 i)]
    exact (Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)).trans hu.2
  exact (isCompact_closedBall (0 : Param m) 1).of_isClosed_subset hclosed hsub

lemma measurableSet_stdSimplex (m : ℕ) : MeasurableSet (stdSimplex m) :=
  (isCompact_stdSimplex m).measurableSet

/-- Affine face map `faceMap a : Param q → Param (q + 1)` corresponding to `stdSimplex.map a.succAbove`. -/
def faceMap {q : ℕ} (a : Fin (q + 2)) (u : Param q) : Param (q + 1) :=
  Fin.cases (Fin.cons (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u)
    (fun r => r.insertNth (α := fun _ => ℝ) 0 u) a

lemma faceMap_zero {q : ℕ} (u : Param q) :
    faceMap (0 : Fin (q + 2)) u = Fin.cons (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u := rfl

lemma faceMap_succ {q : ℕ} (r : Fin (q + 1)) (u : Param q) :
    faceMap r.succ u = r.insertNth (α := fun _ => ℝ) 0 u := rfl

lemma faceMap_bary {q : ℕ} (a : Fin (q + 2)) (t : BarySimplex q) :
    faceMap a (fun j => t.val j.succ) = fun i => (_root_.stdSimplex.map a.succAbove t).val i.succ := by
  have hsum : 1 - ∑ j : Fin q, t.val j.succ = t.val 0 := by
    have ht1 : ∑ k : Fin (q + 1), t.val k = 1 := t.property.2
    rw [Fin.sum_univ_succ] at ht1
    linarith
  have hmap_apply : ∀ (b : Fin (q + 2)) (k : Fin (q + 2)),
      (_root_.stdSimplex.map b.succAbove t).val k =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (q + 1) => b.succAbove j = k), t.val j := fun b k => by
    change FunOnFinite.linearMap ℝ ℝ b.succAbove t.val k = _
    rw [FunOnFinite.linearMap_apply_apply]
  refine Fin.cases ?_ (fun r => ?_) a
  · ext i
    rw [faceMap_zero, hmap_apply 0]
    have hfilt : Finset.univ.filter (fun j : Fin (q + 1) => (0 : Fin (q + 2)).succAbove j = i.succ) = {i} := by
      ext j
      simp
    rw [hfilt, Finset.sum_singleton]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hsum]
    · simp
  · ext i
    rw [faceMap_succ, hmap_apply r.succ]
    refine Fin.succAboveCases r ?_ (fun j => ?_) i
    · have hfilt : Finset.univ.filter (fun k : Fin (q + 1) => r.succ.succAbove k = r.succ) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact r.succ.succAbove_ne k
      rw [hfilt, Finset.sum_empty, Fin.insertNth_apply_same]
    · have hfilt : Finset.univ.filter (fun k : Fin (q + 1) => r.succ.succAbove k = (r.succAbove j).succ) = {j.succ} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [← Fin.succ_succAbove_succ r j]
        exact (Fin.succAbove_right_injective (p := r.succ)).eq_iff
      rw [hfilt, Finset.sum_singleton, Fin.insertNth_apply_succAbove]

lemma faceMap_mapsTo {q : ℕ} (a : Fin (q + 2)) {u : Param q} (hu : u ∈ S_wp_hodge_conjecture.stdSimplex q) :
    faceMap a u ∈ S_wp_hodge_conjecture.stdSimplex (q + 1) := by
  refine Fin.cases ?_ (fun r => ?_) a
  · rw [faceMap_zero]
    refine ⟨fun i => Fin.cases (by simpa using sub_nonneg.mpr hu.2) (fun j => by simpa using hu.1 j) i, ?_⟩
    rw [Fin.sum_univ_succ]
    simp
  · rw [faceMap_succ]
    refine ⟨fun i => Fin.succAboveCases r (by simp) (fun j => by simpa using hu.1 j) i, ?_⟩
    rw [Fin.sum_univ_succAbove _ r]
    simpa using hu.2

lemma faceMap_contDiff {q : ℕ} (a : Fin (q + 2)) : ContDiff ℝ CInf (faceMap a) := by
  refine Fin.cases ?_ (fun r => ?_) a
  · rw [contDiff_pi]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have heq : (fun u : Param q => faceMap (0 : Fin (q + 2)) u 0) = fun u => 1 - ∑ j : Fin q, u j := by
        ext u; simp [faceMap_zero]
      rw [heq]
      exact contDiff_const.sub (ContDiff.sum fun j _ =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) j).contDiff)
    · have heq : (fun u : Param q => faceMap (0 : Fin (q + 2)) u j.succ) = fun u => u j := by
        ext u; simp [faceMap_zero]
      rw [heq]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) j).contDiff
  · rw [contDiff_pi]
    intro i
    refine Fin.succAboveCases r ?_ (fun j => ?_) i
    · have heq : (fun u : Param q => faceMap r.succ u r) = fun _ => 0 := by
        ext u; simp [faceMap_succ]
      rw [heq]; exact contDiff_const
    · have heq : (fun u : Param q => faceMap r.succ u (r.succAbove j)) = fun u => u j := by
        ext u; simp [faceMap_succ]
      rw [heq]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) j).contDiff

lemma faceMap_succ_fderiv {q : ℕ} (r : Fin (q + 1)) (u : Param q) (j : Fin q) :
    fderiv ℝ (faceMap r.succ) u (Pi.single j (1 : ℝ)) = Pi.single (r.succAbove j) (1 : ℝ) := by
  let L : Param q →L[ℝ] Param (q + 1) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => r.insertNth (α := fun _ => ℝ) 0 v
        map_add' := fun v₁ v₂ => by
          ext i; refine Fin.succAboveCases r (by simp) (fun k => by simp) i
        map_smul' := fun c v => by
          ext i; refine Fin.succAboveCases r (by simp) (fun k => by simp) i }
  have hEq : faceMap r.succ = L := by ext v i; rfl
  rw [hEq, L.hasFDerivAt.fderiv]
  ext i
  refine Fin.succAboveCases r ?_ (fun k => ?_) i
  · simp [L, (r.succAbove_ne j).symm]
  · simp [L, Pi.single_apply, (Fin.succAbove_right_injective (p := r)).eq_iff]

lemma faceMap_zero_fderiv {q : ℕ} (u : Param q) (j : Fin q) :
    fderiv ℝ (faceMap (0 : Fin (q + 2))) u (Pi.single j (1 : ℝ)) =
      Pi.single j.succ (1 : ℝ) - Pi.single (0 : Fin (q + 1)) (1 : ℝ) := by
  let L : Param q →L[ℝ] Param (q + 1) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => Fin.cons (α := fun _ => ℝ) (- ∑ k : Fin q, v k) v
        map_add' := fun v₁ v₂ => by
          ext i; refine Fin.cases (by simp [Finset.sum_add_distrib]; ring) (fun k => by simp) i
        map_smul' := fun c v => by
          ext i; refine Fin.cases (by simp [← Finset.mul_sum, smul_eq_mul]) (fun k => by simp) i }
  let c0 : Param (q + 1) := Pi.single (0 : Fin (q + 1)) (1 : ℝ)
  have hEq : faceMap (0 : Fin (q + 2)) = fun v => c0 + L v := by
    ext v i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [faceMap_zero, c0, L, sub_eq_add_neg]
    · simp [faceMap_zero, c0, L]
  have hfd : HasFDerivAt (faceMap (0 : Fin (q + 2))) L u := by
    rw [hEq]
    exact L.hasFDerivAt.const_add c0
  rw [hfd.fderiv]
  ext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [L, Pi.single_apply]
  · simp [L, Pi.single_apply]

/-- Smoothness and period evaluation on a face of a smooth simplex. -/
lemma isSmoothSimplex_simplexFace {q : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Simplex (q + 1) E} (hsm : IsSmoothSimplex s) (a : Fin (q + 2)) :
    IsSmoothSimplex (simplexFace s a) := by
  let g := simplexExtension s
  have hg_sm : ContDiff ℝ CInf g := simplexExtension_contDiff hsm
  refine ⟨g ∘ faceMap a, fun r => (hg_sm.comp (faceMap_contDiff a)).of_le (WithTop.coe_le_coe.mpr le_top),
    fun t => ?_⟩
  change g (faceMap a (fun j => t.val j.succ)) = s (_root_.stdSimplex.map a.succAbove t)
  rw [faceMap_bary a t]
  have hspec := Classical.choose_spec hsm
  have hEq : g = Classical.choose hsm := by simp [g, simplexExtension, hsm]
  rw [hEq]
  exact hspec.2 (_root_.stdSimplex.map a.succAbove t)

lemma simplexPeriod_simplexFace {n q : ℕ} (hq : 1 ≤ q)
    (α : AmbientForm (HSpace n) q) {s : Simplex (q + 1) (HSpace n)}
    (hsm : IsSmoothSimplex s) (a : Fin (q + 2)) :
    simplexPeriod α (simplexFace s a) =
      ∫ u in S_wp_hodge_conjecture.stdSimplex q,
        (pullbackForm (simplexExtension s) α) (faceMap a u)
          (fun j => fderiv ℝ (faceMap a) u (Pi.single j (1 : ℝ))) := by
  let g := simplexExtension s
  have hg_sm : ContDiff ℝ CInf g := simplexExtension_contDiff hsm
  have hface_sm : IsSmoothSimplex (simplexFace s a) := isSmoothSimplex_simplexFace hsm a
  let g_a := simplexExtension (simplexFace s a)
  have hga_sm : ContDiff ℝ CInf g_a := simplexExtension_contDiff hface_sm
  have hga_eq : ∀ u ∈ S_wp_hodge_conjecture.stdSimplex q, g_a u = g (faceMap a u) := by
    intro u hu
    have hspec_a := Classical.choose_spec hface_sm
    have hEq_a : g_a = Classical.choose hface_sm := by simp [g_a, simplexExtension, hface_sm]
    have hspec_s := Classical.choose_spec hsm
    have hEq_s : g = Classical.choose hsm := by simp [g, simplexExtension, hsm]
    have hb := hspec_a.2 (affineToBary u hu)
    have harg : (fun j : Fin q => (affineToBary u hu).val j.succ) = u := by
      ext j; simp [affineToBary]
    rw [harg] at hb
    rw [hEq_a, hb]
    change s (_root_.stdSimplex.map a.succAbove (affineToBary u hu)) = g (faceMap a u)
    rw [hEq_s, ← hspec_s.2 (_root_.stdSimplex.map a.succAbove (affineToBary u hu)), ← faceMap_bary a, harg]
  dsimp only [simplexPeriod]
  change (∫ u in S_wp_hodge_conjecture.stdSimplex q, α (g_a u) (fun j => fderiv ℝ g_a u (Pi.single j (1 : ℝ)))) = _
  rw [setIntegral_congr_set (stdSimplex_ae_eq_openSimplex hq),
    setIntegral_congr_set (stdSimplex_ae_eq_openSimplex hq)]
  refine setIntegral_congr_fun (openSimplex_isOpen q).measurableSet fun u hu => ?_
  have hev : g_a =ᶠ[𝓝 u] g ∘ faceMap a := by
    filter_upwards [(openSimplex_isOpen q).mem_nhds hu] with v hv
    exact hga_eq v (openSimplex_subset_stdSimplex q hv)
  have hg_diff : DifferentiableAt ℝ g (faceMap a u) :=
    hg_sm.contDiffAt.differentiableAt (by simp [CInf])
  have hf_diff : DifferentiableAt ℝ (faceMap a) u :=
    (faceMap_contDiff a).contDiffAt.differentiableAt (by simp [CInf])
  have hfd : fderiv ℝ g_a u = (fderiv ℝ g (faceMap a u)).comp (fderiv ℝ (faceMap a) u) := by
    rw [hev.fderiv_eq]
    exact (hg_diff.hasFDerivAt.comp u hf_diff.hasFDerivAt).fderiv
  rw [hga_eq u (openSimplex_subset_stdSimplex q hu), hfd]
  rfl

/-- Fubini + 1D FTC on `stdSimplex (q + 1)` for a smooth function `F : Param (q + 1) → ℂ`. -/
lemma integral_stdSimplex_partial_deriv {q : ℕ} {W : Set (Param (q + 1))} {F : Param (q + 1) → ℂ}
    (hW : IsOpen W) (hSW : S_wp_hodge_conjecture.stdSimplex (q + 1) ⊆ W) (hF : ContDiffOn ℝ CInf F W)
    (r : Fin (q + 1)) :
    (∫ t in S_wp_hodge_conjecture.stdSimplex (q + 1), fderiv ℝ F t (Pi.single r (1 : ℝ))) =
      ∫ u in S_wp_hodge_conjecture.stdSimplex q,
        (F (r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u) -
         F (r.insertNth (α := fun _ => ℝ) 0 u)) := by
  let e : Param (q + 1) ≃ᵐ ℝ × Param q :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) r
  have he : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (q + 1) => ℝ) r
  have he_symm : MeasurePreserving e.symm volume volume := he.symm
  let f : Param (q + 1) → ℂ := fun t => fderiv ℝ F t (Pi.single r (1 : ℝ))
  have hf_cont : ContinuousOn f (S_wp_hodge_conjecture.stdSimplex (q + 1)) := by
    have hfd : ContinuousOn (fderiv ℝ F) W := (contDiffOn_fderiv_of_contDiffOn hW hF).continuousOn
    exact (ContinuousLinearMap.apply ℝ ℂ (Pi.single r (1 : ℝ))).continuous.comp_continuousOn (hfd.mono hSW)
  have hf_intOn : IntegrableOn f (S_wp_hodge_conjecture.stdSimplex (q + 1)) volume :=
    hf_cont.integrableOn_compact (isCompact_stdSimplex (q + 1))
  have hpre_eq : ∀ (s : ℝ) (u : Param q),
      e.symm (s, u) ∈ S_wp_hodge_conjecture.stdSimplex (q + 1) ↔
        u ∈ S_wp_hodge_conjecture.stdSimplex q ∧ s ∈ Set.Icc (0 : ℝ) (1 - ∑ j : Fin q, u j) := by
    intro s u
    have hsymm : e.symm (s, u) = r.insertNth (α := fun _ => ℝ) s u := rfl
    rw [hsymm]
    simp only [S_wp_hodge_conjecture.stdSimplex, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hnn, hsum⟩
      rw [Fin.sum_univ_succAbove _ r, Fin.insertNth_apply_same] at hsum
      have hsum' : s + ∑ j : Fin q, u j ≤ 1 := by simpa using hsum
      have hs0 : 0 ≤ s := by simpa using hnn r
      have hu0 : ∀ j : Fin q, 0 ≤ u j := fun j => by simpa using hnn (r.succAbove j)
      exact ⟨⟨hu0, by linarith⟩, hs0, by linarith⟩
    · rintro ⟨⟨hu0, husum⟩, hs0, hsle⟩
      refine ⟨fun i => Fin.succAboveCases r (by simpa using hs0) (fun j => by simpa using hu0 j) i, ?_⟩
      rw [Fin.sum_univ_succAbove _ r, Fin.insertNth_apply_same]
      have : (∑ j : Fin q, r.insertNth (α := fun _ => ℝ) s u (r.succAbove j)) = ∑ j : Fin q, u j := by
        refine Finset.sum_congr rfl fun j _ => by simp
      rw [this]
      linarith
  have h_emb := he_symm.setIntegral_preimage_emb e.symm.measurableEmbedding f (S_wp_hodge_conjecture.stdSimplex (q + 1))
  rw [← h_emb, ← integral_indicator (e.symm.measurable (measurableSet_stdSimplex (q + 1)))]
  have hint_prod : Integrable ((e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (q + 1)).indicator (f ∘ e.symm)) volume := by
    rw [integrable_indicator_iff (e.symm.measurable (measurableSet_stdSimplex (q + 1)))]
    exact (he_symm.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hf_intOn
  rw [Measure.volume_eq_prod]
  rw [MeasureTheory.integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
  have hinner : ∀ u : Param q,
      (∫ s : ℝ, (e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (q + 1)).indicator (f ∘ e.symm) (s, u)) =
        (S_wp_hodge_conjecture.stdSimplex q).indicator
          (fun u => F (r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u) -
                    F (r.insertNth (α := fun _ => ℝ) 0 u)) u := by
    intro u
    by_cases hu : u ∈ S_wp_hodge_conjecture.stdSimplex q
    · rw [Set.indicator_of_mem hu]
      let b : ℝ := 1 - ∑ j : Fin q, u j
      have hb : 0 ≤ b := sub_nonneg.mpr hu.2
      have hind_eq : (fun s : ℝ => (e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (q + 1)).indicator (f ∘ e.symm) (s, u)) =
          (Set.Icc (0 : ℝ) b).indicator (fun s => f (r.insertNth (α := fun _ => ℝ) s u)) := by
        ext s
        by_cases hs : s ∈ Set.Icc (0 : ℝ) b
        · have hm : (s, u) ∈ e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (q + 1) := (hpre_eq s u).mpr ⟨hu, hs⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem hs]; rfl
        · have hnm : (s, u) ∉ e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (q + 1) := fun h => hs ((hpre_eq s u).mp h).2
          rw [Set.indicator_of_notMem hnm, Set.indicator_of_notMem hs]
      rw [hind_eq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hb]
      -- Apply 1D FTC to s ↦ F (r.insertNth s u) on [0, b]
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) b,
          HasDerivAt (fun τ : ℝ => F (r.insertNth (α := fun _ => ℝ) τ u))
            (f (r.insertNth (α := fun _ => ℝ) s u)) s := by
        intro s hs
        rw [Set.uIcc_of_le hb] at hs
        have hmem_S : r.insertNth (α := fun _ => ℝ) s u ∈ S_wp_hodge_conjecture.stdSimplex (q + 1) :=
          (hpre_eq s u).mpr ⟨hu, hs⟩
        have hF_at : HasFDerivAt F (fderiv ℝ F (r.insertNth (α := fun _ => ℝ) s u))
            (r.insertNth (α := fun _ => ℝ) s u) :=
          ((hF.contDiffAt (hW.mem_nhds (hSW hmem_S))).differentiableAt (by simp [CInf])).hasFDerivAt
        have hline : HasDerivAt (fun τ : ℝ => r.insertNth (α := fun _ => ℝ) τ u)
            (Pi.single r (1 : ℝ)) s := by
          have hlin_eq : (fun τ : ℝ => r.insertNth (α := fun _ => ℝ) τ u) =
              fun τ => r.insertNth (α := fun _ => ℝ) 0 u + τ • Pi.single r (1 : ℝ) := by
            ext τ i
            refine Fin.succAboveCases r ?_ (fun j => ?_) i
            · simp
            · simp
          rw [hlin_eq]
          simpa using ((hasDerivAt_id s).smul_const (Pi.single r (1 : ℝ))).const_add
            (r.insertNth (α := fun _ => ℝ) 0 u)
        exact hF_at.comp_hasDerivAt s hline
      have hcont_seg : ContinuousOn (fun s : ℝ => f (r.insertNth (α := fun _ => ℝ) s u)) (Set.Icc 0 b) := by
        have hline_c : Continuous (fun s : ℝ => r.insertNth (α := fun _ => ℝ) s u) := by
          rw [continuous_pi_iff]
          intro i
          refine Fin.succAboveCases r ?_ (fun j => ?_) i
          · simp only [Fin.insertNth_apply_same]; exact continuous_id
          · simpa using continuous_const
        exact hf_cont.comp hline_c.continuousOn fun s hs => (hpre_eq s u).mpr ⟨hu, hs⟩
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_seg.intervalIntegrable_of_Icc hb)
    · rw [Set.indicator_of_notMem hu]
      have hzero : (fun s : ℝ => (e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (q + 1)).indicator (f ∘ e.symm) (s, u)) =
          fun _ => 0 := by
        ext s
        have hnm : (s, u) ∉ e.symm ⁻¹' S_wp_hodge_conjecture.stdSimplex (q + 1) := fun h => hu ((hpre_eq s u).mp h).1
        rw [Set.indicator_of_notMem hnm]
      rw [hzero, integral_zero]
  trans (∫ u : Param q, (S_wp_hodge_conjecture.stdSimplex q).indicator
    (fun u => F (r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u) -
              F (r.insertNth (α := fun _ => ℝ) 0 u)) u)
  · exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hinner)
  · rw [integral_indicator (measurableSet_stdSimplex q)]

/-- Coordinate rotation equivalence `rotPerm l : Fin q ≃ Fin q` sending `l ↦ 0`,
`j < l ↦ j + 1`, and `j > l ↦ j`. -/
def rotPerm {q : ℕ} (hq : 1 ≤ q) (l : Fin q) : Fin q ≃ Fin q where
  toFun j :=
    if hlt : j.val < l.val then ⟨j.val + 1, by omega⟩
    else if heq : j.val = l.val then ⟨0, hq⟩
    else j
  invFun k :=
    if h0 : k.val = 0 then l
    else if hle : k.val ≤ l.val then ⟨k.val - 1, by omega⟩
    else k
  left_inv j := by
    ext
    dsimp only
    by_cases hlt : j.val < l.val
    · have h1 : ¬ (j.val + 1 = 0) := by omega
      have h2 : j.val + 1 ≤ l.val := by omega
      simp only [dif_pos hlt, dif_neg h1, dif_pos h2]
      omega
    · by_cases heq : j.val = l.val
      · simp only [dif_neg hlt, dif_pos heq, dite_true]
        omega
      · have h1 : ¬ (j.val = 0) := by omega
        have h2 : ¬ (j.val ≤ l.val) := by omega
        simp only [dif_neg hlt, dif_neg heq, dif_neg h1, dif_neg h2]
  right_inv k := by
    ext
    dsimp only
    by_cases h0 : k.val = 0
    · have h1 : ¬ (l.val < l.val) := by omega
      simp only [dif_pos h0, dif_neg h1, dite_true]
      omega
    · by_cases hle : k.val ≤ l.val
      · have h1 : k.val - 1 < l.val := by omega
        simp only [dif_neg h0, dif_pos hle, dif_pos h1]
        omega
      · have h1 : ¬ (k.val < l.val) := by omega
        have h2 : ¬ (k.val = l.val) := by omega
        simp only [dif_neg h0, dif_neg hle, dif_neg h1, dif_neg h2]

/-- Measure-preserving affine bijection `stdSimplex q → stdSimplex q` relating the slanted face
`r.insertNth (1 - ∑ u) u` to `faceMap 0 v`. -/
lemma integral_stdSimplex_slanted_face {q : ℕ} (hq : 1 ≤ q)
    (F : Param (q + 1) → ℂ) (r : Fin (q + 1)) :
    (∫ u in S_wp_hodge_conjecture.stdSimplex q, F (r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u)) =
      ∫ v in S_wp_hodge_conjecture.stdSimplex q, F (faceMap (0 : Fin (q + 2)) v) := by
  refine Fin.cases ?_ (fun l => ?_) r
  · refine setIntegral_congr_fun (measurableSet_stdSimplex q) fun u _ => ?_
    congr 1
    ext i
    refine Fin.cases (by simp [faceMap_zero]) (fun j => by simp [faceMap_zero]) i
  · let z0 : Fin q := ⟨0, hq⟩
    let L0 : Param q →ₗ[ℝ] Param q :=
      { toFun := fun u => Function.update u z0 (- ∑ i : Fin q, u i)
        map_add' := fun u v => by
          ext j
          by_cases hj : j = z0
          · subst hj; simp [Finset.sum_add_distrib]; ring
          · simp [hj]
        map_smul' := fun c u => by
          ext j
          by_cases hj : j = z0
          · subst hj; simp [← Finset.mul_sum, smul_eq_mul]
          · simp [hj] }
    have hL0_inv : L0.comp L0 = LinearMap.id := by
      apply LinearMap.ext
      intro u
      ext j
      by_cases hj : j = z0
      · subst hj
        simp only [LinearMap.comp_apply, LinearMap.id_apply, L0, LinearMap.coe_mk, AddHom.coe_mk,
          Function.update_self]
        have hsum : (∑ i : Fin q, Function.update u z0 (-∑ k : Fin q, u k) i) = - u z0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), Function.update_self]
          have herase : (∑ i ∈ Finset.univ.erase z0, Function.update u z0 (-∑ k : Fin q, u k) i) =
              ∑ i ∈ Finset.univ.erase z0, u i :=
            Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
          rw [herase]
          have htot := Finset.add_sum_erase Finset.univ u (Finset.mem_univ z0)
          linarith
        rw [hsum, neg_neg]
      · simp [L0, hj]
    have hdet_sq : (LinearMap.det L0) ^ 2 = 1 := by
      rw [sq, ← LinearMap.det_comp, hL0_inv, LinearMap.det_id]
    have hdet_abs : |LinearMap.det L0| = 1 := by
      rcases sq_eq_one_iff.mp hdet_sq with h1 | hm1
      · simp [h1]
      · simp [hm1]
    let eL0 : Param q ≃L[ℝ] Param q :=
      (LinearEquiv.ofLinearMap L0 L0 hL0_inv hL0_inv).toContinuousLinearEquiv
    have heL0_mp : MeasurePreserving eL0 volume volume := by
      have h1 : Measure.map eL0 volume = volume := by
        ext s hs
        rw [Measure.map_apply eL0.continuous.measurable hs]
        have hpre := MeasureTheory.Measure.addHaar_preimage_linearMap volume
          (f := L0) (by rw [← abs_pos, hdet_abs]; norm_num) s
        simpa [eL0, hdet_abs] using hpre
      exact ⟨eL0.continuous.measurable, h1⟩
    let c0 : Param q := Pi.single z0 (1 : ℝ)
    let invZero : Param q ≃ᵐ Param q :=
      eL0.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addRight c0)
    have hinvZero_mp : MeasurePreserving invZero volume volume :=
      (MeasureTheory.measurePreserving_add_right volume c0).comp heL0_mp
    let σ := rotPerm hq l
    let permEq : Param q ≃ᵐ Param q :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin q => ℝ) σ.symm
    have hperm_mp : MeasurePreserving permEq volume volume :=
      MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin q => ℝ) σ.symm
    let τ : Param q ≃ᵐ Param q := invZero.trans permEq
    have hτ_mp : MeasurePreserving τ volume volume := hperm_mp.comp hinvZero_mp
    have hinvZero_apply : ∀ (u : Param q) (k : Fin q),
        invZero u k = if k = z0 then 1 - ∑ i : Fin q, u i else u k := by
      intro u k
      change (L0 u + c0) k = _
      by_cases hk : k = z0
      · subst hk; simp [L0, c0, sub_eq_add_neg, add_comm]
      · simp [L0, c0, hk]
    have hτ_apply : ∀ (u : Param q) (j : Fin q), τ u j = invZero u (σ j) := by
      intro u j
      change (Equiv.piCongrLeft (fun _ : Fin q => ℝ) σ.symm (invZero u)) j = _
      simp [Equiv.piCongrLeft_apply, σ]
    have hinvZero_sum : ∀ u : Param q, ∑ k : Fin q, invZero u k = 1 - u z0 := by
      intro u
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), hinvZero_apply, if_pos rfl]
      have herase : (∑ k ∈ Finset.univ.erase z0, invZero u k) = ∑ k ∈ Finset.univ.erase z0, u k :=
        Finset.sum_congr rfl fun k hk => by rw [hinvZero_apply, if_neg (Finset.ne_of_mem_erase hk)]
      rw [herase]
      have htot := Finset.add_sum_erase Finset.univ u (Finset.mem_univ z0)
      linarith
    have hτ_sum : ∀ u : Param q, ∑ j : Fin q, τ u j = 1 - u z0 := by
      intro u
      simp_rw [hτ_apply]
      rw [Equiv.sum_comp σ (invZero u), hinvZero_sum]
    have hτ_pre : τ ⁻¹' S_wp_hodge_conjecture.stdSimplex q = S_wp_hodge_conjecture.stdSimplex q := by
      ext u
      simp only [Set.mem_preimage, S_wp_hodge_conjecture.stdSimplex, Set.mem_ofPred_eq, hτ_sum]
      constructor
      · rintro ⟨hnn, hsum⟩
        have huz0 : 0 ≤ u z0 := by linarith
        refine ⟨fun k => ?_, ?_⟩
        · by_cases hk : k = z0
          · subst hk; exact huz0
          · have h1 := hnn (σ.symm k)
            rw [hτ_apply, Equiv.apply_symm_apply, hinvZero_apply, if_neg hk] at h1
            exact h1
        · have h1 := hnn (σ.symm z0)
          rw [hτ_apply, Equiv.apply_symm_apply, hinvZero_apply, if_pos rfl] at h1
          linarith
      · rintro ⟨hnn, hsum⟩
        refine ⟨fun j => ?_, by linarith [hnn z0]⟩
        rw [hτ_apply, hinvZero_apply]
        split_ifs
        · linarith
        · exact hnn _
    have hτ_face : ∀ u : Param q,
        faceMap (0 : Fin (q + 2)) (τ u) = l.succ.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u := by
      intro u
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [faceMap_zero, Fin.cons_zero, hτ_sum]
        have h0eq : (0 : Fin (q + 1)) = l.succ.succAbove z0 := by
          ext; simp [z0, Fin.succAbove]
        rw [h0eq, Fin.insertNth_apply_succAbove]
        ring
      · rw [faceMap_zero, Fin.cons_succ, hτ_apply, hinvZero_apply]
        by_cases hlt : j.val < l.val
        · have hσ : σ j = ⟨j.val + 1, by omega⟩ := by
            dsimp only [σ, rotPerm, Equiv.coe_fn_mk]; rw [dif_pos hlt]
          have hne : σ j ≠ z0 := by rw [hσ]; intro h; have := congrArg Fin.val h; simp [z0] at this
          rw [if_neg hne, hσ]
          have hjs : j.succ = l.succ.succAbove ⟨j.val + 1, by omega⟩ := by
            rw [Fin.succAbove_of_castSucc_lt]
            · ext; rfl
            · exact Fin.lt_def.mpr (by dsimp; omega)
          rw [hjs, Fin.insertNth_apply_succAbove]
        · by_cases heq : j.val = l.val
          · have hjl : j = l := Fin.ext heq
            subst hjl
            have hσ : σ j = z0 := by
              dsimp only [σ, rotPerm, Equiv.coe_fn_mk]; rw [dif_neg hlt, dif_pos rfl]
            rw [if_pos hσ, Fin.insertNth_apply_same]
          · have hσ : σ j = j := by
              dsimp only [σ, rotPerm, Equiv.coe_fn_mk]; rw [dif_neg hlt, dif_neg heq]
            have hne : σ j ≠ z0 := by
              rw [hσ]; intro h; have := congrArg Fin.val h; simp [z0] at this; omega
            rw [if_neg hne, hσ]
            have hjs : j.succ = l.succ.succAbove j := by
              rw [Fin.succAbove_of_le_castSucc]
              exact Fin.le_def.mpr (by dsimp; omega)
            rw [hjs, Fin.insertNth_apply_succAbove]
    have hcomp := hτ_mp.setIntegral_preimage_emb τ.measurableEmbedding
      (fun v => F (faceMap (0 : Fin (q + 2)) v)) (S_wp_hodge_conjecture.stdSimplex q)
    rw [hτ_pre] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun (measurableSet_stdSimplex q) fun u _ => ?_
    rw [hτ_face u]

/-- Moving an inserted argument from position `l` to position `0` multiplies an alternating map by `(-1)^l`. -/
lemma alternating_insertNth_eq_cons {q' : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E [⋀^Fin (q' + 1)]→L[ℝ] ℂ) (l : Fin (q' + 1)) (x : E) (w : Fin q' → E) :
    A (l.insertNth (α := fun _ => E) x w) = ((-1 : ℤ) ^ l.val) • A (Fin.cons (α := fun _ => E) x w) := by
  classical
  induction hl : l.val generalizing l with
  | zero =>
    have hl0 : l = 0 := Fin.ext hl
    subst hl0
    simp only [pow_zero, one_smul]
    congr 1; funext i; refine Fin.cases (by simp) (fun j => by simp) i
  | succ k ih =>
    let l' : Fin (q' + 1) := ⟨k, by omega⟩
    let j0 : Fin q' := ⟨k, by omega⟩
    have hl_ne : l' ≠ l := by intro h; have := congrArg Fin.val h; dsimp [l'] at this; omega
    have hcomp : (l.insertNth (α := fun _ => E) x w) ∘ Equiv.swap l' l =
        l'.insertNth (α := fun _ => E) x w := by
      funext i
      simp only [Function.comp_apply]
      by_cases hi1 : i = l'
      · rw [hi1, Equiv.swap_apply_left, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
      · by_cases hi2 : i = l
        · rw [hi2, Equiv.swap_apply_right]
          have h1 : l' = l.succAbove j0 := by
            rw [Fin.succAbove_of_castSucc_lt]
            · ext; rfl
            · exact Fin.lt_def.mpr (by dsimp [l', j0]; omega)
          have h2 : l = l'.succAbove j0 := by
            rw [Fin.succAbove_of_le_castSucc]
            · ext; dsimp [j0]; omega
            · exact Fin.le_def.mpr (by dsimp [l', j0]; omega)
          conv_lhs => rw [h1, Fin.insertNth_apply_succAbove]
          conv_rhs => rw [h2, Fin.insertNth_apply_succAbove]
        · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
          by_cases hlt : i.val < k
          · let m : Fin q' := ⟨i.val, by omega⟩
            have h1 : i = l.succAbove m := by
              rw [Fin.succAbove_of_castSucc_lt]
              · ext; rfl
              · exact Fin.lt_def.mpr (by dsimp [m]; omega)
            have h2 : i = l'.succAbove m := by
              rw [Fin.succAbove_of_castSucc_lt]
              · ext; rfl
              · exact Fin.lt_def.mpr (by dsimp [l', m]; omega)
            conv_lhs => rw [h1, Fin.insertNth_apply_succAbove]
            conv_rhs => rw [h2, Fin.insertNth_apply_succAbove]
          · have hgt : k + 1 < i.val := by
              have hne1 : i.val ≠ k := fun h => hi1 (Fin.ext h)
              have hne2 : i.val ≠ k + 1 := fun h => hi2 (Fin.ext (by omega))
              omega
            let m : Fin q' := ⟨i.val - 1, by omega⟩
            have h1 : i = l.succAbove m := by
              rw [Fin.succAbove_of_le_castSucc]
              · ext; dsimp [m]; omega
              · exact Fin.le_def.mpr (by dsimp [m]; omega)
            have h2 : i = l'.succAbove m := by
              rw [Fin.succAbove_of_le_castSucc]
              · ext; dsimp [m]; omega
              · exact Fin.le_def.mpr (by dsimp [l', m]; omega)
            conv_lhs => rw [h1, Fin.insertNth_apply_succAbove]
            conv_rhs => rw [h2, Fin.insertNth_apply_succAbove]
    have hsw := A.toAlternatingMap.map_swap (l.insertNth (α := fun _ => E) x w) hl_ne
    rw [hcomp] at hsw
    have hneg : A (l.insertNth (α := fun _ => E) x w) = - A (l'.insertNth (α := fun _ => E) x w) := by
      have := congrArg Neg.neg hsw
      simpa using this.symm
    rw [hneg, ih l' rfl, pow_succ, mul_neg_one, neg_smul]

/-- Alternating expansion for the slanted face `0`:
`A (e_1 - e_0, ..., e_q - e_0) = ∑ r : Fin (q + 1), (-1)^r • A (r.removeNth e)`. -/
lemma alternating_face0_expand {q : ℕ} (A : Param (q + 1) [⋀^Fin q]→L[ℝ] ℂ) :
    A (fun j : Fin q => Pi.single j.succ (1 : ℝ) - Pi.single (0 : Fin (q + 1)) (1 : ℝ)) =
      ∑ r : Fin (q + 1), ((-1 : ℤ) ^ r.val) •
        A (r.removeNth (fun i : Fin (q + 1) => (Pi.single i (1 : ℝ) : Param (q + 1)))) := by
  classical
  cases q with
  | zero =>
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    congr 1; funext j; exact Fin.elim0 j
  | succ q' =>
    let e : Fin (q' + 2) → Param (q' + 2) := fun i => Pi.single i (1 : ℝ)
    have hsub : (fun j : Fin (q' + 1) => e j.succ - e 0) =
        (fun _ : Fin (q' + 1) => - e 0) + (fun j : Fin (q' + 1) => e j.succ) := by
      ext j k; simp [sub_eq_add_neg, add_comm]
    change A.toMultilinearMap (fun j : Fin (q' + 1) => e j.succ - e 0) = _
    rw [hsub]
    have hexp := A.toMultilinearMap.map_add_univ (fun _ : Fin (q' + 1) => - e 0) (fun j : Fin (q' + 1) => e j.succ)
    rw [hexp]
    have hzero_ge2 : ∀ S : Finset (Fin (q' + 1)), 2 ≤ S.card →
        A (fun j : Fin (q' + 1) => if j ∈ S then - e 0 else e j.succ) = 0 := by
      intro S hS
      obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      exact A.map_eq_zero_of_eq _ (by simp [hj₁, hj₂]) hne
    let T : Finset (Finset (Fin (q' + 1))) :=
      insert ∅ (Finset.univ.image fun l : Fin (q' + 1) => ({l} : Finset (Fin (q' + 1))))
    have hsum_T : (∑ S : Finset (Fin (q' + 1)), A (fun j : Fin (q' + 1) => if j ∈ S then - e 0 else e j.succ)) =
        ∑ S ∈ T, A (fun j : Fin (q' + 1) => if j ∈ S then - e 0 else e j.succ) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ T) fun S _ hSnot => ?_
      apply hzero_ge2 S
      by_contra hlt
      have hle1 : S.card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · rw [Finset.card_eq_zero.mp h0] at hSnot
        exact hSnot (Finset.mem_insert_self ∅ _)
      · obtain ⟨l, rfl⟩ := Finset.card_eq_one.mp h1
        exact hSnot (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩))
    change (∑ S : Finset (Fin (q' + 1)), A (fun j : Fin (q' + 1) => if j ∈ S then - e 0 else e j.succ)) = _
    rw [hsum_T]
    have hnot_mem : (∅ : Finset (Fin (q' + 1))) ∉
        Finset.univ.image (fun l : Fin (q' + 1) => ({l} : Finset (Fin (q' + 1)))) := by
      simp
    rw [Finset.sum_insert hnot_mem, Finset.sum_image (by
      intro l₁ _ l₂ _ h; exact Finset.singleton_injective h)]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · simp; rfl
    · refine Finset.sum_congr rfl fun l _ => ?_
      have hupd : (fun j : Fin (q' + 1) => if j ∈ ({l} : Finset (Fin (q' + 1))) then - e 0 else e j.succ) =
          Function.update (fun j : Fin (q' + 1) => e j.succ) l (- e 0) := by
        ext j k; by_cases hj : j = l <;> simp [hj]
      rw [hupd]
      change A.toAlternatingMap (Function.update (fun j : Fin (q' + 1) => e j.succ) l (- e 0)) = _
      rw [A.toAlternatingMap.map_update_neg]
      have hins : Function.update (fun j : Fin (q' + 1) => e j.succ) l (e 0) =
          l.insertNth (α := fun _ => Param (q' + 2)) (e 0) (l.removeNth (fun j : Fin (q' + 1) => e j.succ)) := by
        ext j k
        refine Fin.succAboveCases l ?_ (fun m => ?_) j
        · simp
        · simp [Fin.removeNth]
      rw [hins]
      have hmap := alternating_insertNth_eq_cons A l (e 0) (l.removeNth (fun j : Fin (q' + 1) => e j.succ))
      have hrem : Fin.cons (α := fun _ => Param (q' + 2)) (e 0)
          (l.removeNth (fun j : Fin (q' + 1) => e j.succ)) = l.succ.removeNth e := by
        funext j
        refine Fin.cases ?_ (fun m => ?_) j
        · change e 0 = e (l.succ.succAbove 0)
          rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.castSucc_zero]; exact Fin.succ_pos l)]; rfl
        · simp [Fin.removeNth, Fin.succ_succAbove_succ]
      change -(A (l.insertNth (α := fun _ => Param (q' + 2)) (e 0) (l.removeNth fun j => e j.succ))) = _
      rw [hmap, hrem, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

/-- Stokes' Theorem on a smooth `(q + 1)`-simplex (`q ≥ 1`) inside an open set `U₀`. -/
lemma stokes_simplex {n q : ℕ} (hq : 1 ≤ q) {U₀ : TopologicalSpace.Opens (HSpace n)}
    {α : AmbientForm (HSpace n) q} (hα : ContDiffOn ℝ CInf α U₀)
    {s : Simplex (q + 1) (HSpace n)} (hsU : ∀ t, s t ∈ (U₀ : Set (HSpace n)))
    (hsm : IsSmoothSimplex s) :
    simplexPeriod (extDeriv α) s =
      ∑ a : Fin (q + 2), ((-1 : ℂ) ^ a.val) * simplexPeriod α (simplexFace s a) := by
  let g := simplexExtension s
  have hg_sm : ContDiff ℝ CInf g := simplexExtension_contDiff hsm
  let W : Set (Param (q + 1)) := g ⁻¹' U₀
  have hW_open : IsOpen W := U₀.isOpen.preimage hg_sm.continuous
  have hSW : S_wp_hodge_conjecture.stdSimplex (q + 1) ⊆ W := fun u hu =>
    simplexExtension_mem_of_chainIn hsU hsm hu
  let β : AmbientForm (Param (q + 1)) q := pullbackForm g α
  have hβ_sm : ContDiffOn ℝ CInf β W :=
    contDiffOn_pullbackForm hW_open hg_sm.contDiffOn (fun _ hu => hu) hα
  let e : Fin (q + 1) → Param (q + 1) := fun i => Pi.single i (1 : ℝ)
  -- On W, (extDeriv α) (g t) (Dg t ∘ e) = extDeriv β t e
  have hpb_ext : ∀ t ∈ W,
      (extDeriv α) (g t) (fun i => fderiv ℝ g t (e i)) = extDeriv β t e := by
    intro t ht
    have hα_diff : DifferentiableAt ℝ α (g t) :=
      (hα.contDiffAt (U₀.isOpen.mem_nhds ht)).differentiableAt (by simp [CInf])
    have hpb := extDeriv_pullback (r := CInf) hα_diff hg_sm.contDiffAt minSmoothness_two_le_CInf
    change ((extDeriv α (g t)).compContinuousLinearMap (fderiv ℝ g t)) e =
      (extDeriv (fun x => (α (g x)).compContinuousLinearMap (fderiv ℝ g x)) t) e
    rw [hpb]
  let F : Fin (q + 1) → Param (q + 1) → ℂ := fun r t => β t (r.removeNth e)
  have hF_sm : ∀ r : Fin (q + 1), ContDiffOn ℝ CInf (F r) W := fun r =>
    (ContinuousAlternatingMap.apply ℝ (Param (q + 1)) ℂ (r.removeNth e)).contDiff.comp_contDiffOn hβ_sm
  have hF_int : ∀ r : Fin (q + 1),
      IntegrableOn (fun t => ((-1 : ℤ) ^ r.val) • fderiv ℝ (F r) t (e r)) (S_wp_hodge_conjecture.stdSimplex (q + 1)) volume := by
    intro r
    have hfd_c : ContinuousOn (fderiv ℝ (F r)) W := (contDiffOn_fderiv_of_contDiffOn hW_open (hF_sm r)).continuousOn
    have hc : ContinuousOn (fun t => ((-1 : ℤ) ^ r.val) • fderiv ℝ (F r) t (e r)) (S_wp_hodge_conjecture.stdSimplex (q + 1)) :=
      ((ContinuousLinearMap.apply ℝ ℂ (e r)).continuous.comp_continuousOn (hfd_c.mono hSW)).const_smul _
    exact hc.integrableOn_compact (isCompact_stdSimplex (q + 1))
  have hFace_int : ∀ r : Fin (q + 1),
      IntegrableOn (fun u => F r (faceMap (0 : Fin (q + 2)) u)) (S_wp_hodge_conjecture.stdSimplex q) volume := by
    intro r
    have hc : ContinuousOn (fun u => F r (faceMap (0 : Fin (q + 2)) u)) (S_wp_hodge_conjecture.stdSimplex q) :=
      (hF_sm r).continuousOn.comp (faceMap_contDiff 0).continuous.continuousOn
        fun u hu => hSW (faceMap_mapsTo 0 hu)
    exact hc.integrableOn_compact (isCompact_stdSimplex q)
  have hFace_int' : ∀ r : Fin (q + 1),
      IntegrableOn (fun u => F r (r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u))
        (S_wp_hodge_conjecture.stdSimplex q) volume := by
    intro r
    have hmap_c : Continuous (fun u : Param q => r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u) := by
      rw [continuous_pi_iff]
      intro i
      refine Fin.succAboveCases r ?_ (fun j => ?_) i
      · simp only [Fin.insertNth_apply_same]
        exact continuous_const.sub (continuous_finsetSum Finset.univ fun j _ => continuous_apply j)
      · simpa using continuous_apply j
    have hc : ContinuousOn (fun u => F r (r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u))
        (S_wp_hodge_conjecture.stdSimplex q) :=
      (hF_sm r).continuousOn.comp hmap_c.continuousOn fun u hu => by
        apply hSW
        refine ⟨fun i => Fin.succAboveCases r (by simpa using sub_nonneg.mpr hu.2)
          (fun j => by simpa using hu.1 j) i, ?_⟩
        rw [Fin.sum_univ_succAbove _ r, Fin.insertNth_apply_same]
        have : (∑ j : Fin q, r.insertNth (α := fun _ => ℝ) (1 - ∑ j, u j) u (r.succAbove j)) =
            ∑ j : Fin q, u j := Finset.sum_congr rfl fun j _ => by simp
        rw [this]; linarith
    exact hc.integrableOn_compact (isCompact_stdSimplex q)
  have hFace0_int : ∀ r : Fin (q + 1),
      IntegrableOn (fun u => F r (r.insertNth (α := fun _ => ℝ) 0 u)) (S_wp_hodge_conjecture.stdSimplex q) volume := by
    intro r
    have hc : ContinuousOn (fun u => F r (faceMap r.succ u)) (S_wp_hodge_conjecture.stdSimplex q) :=
      (hF_sm r).continuousOn.comp (faceMap_contDiff r.succ).continuous.continuousOn
        fun u hu => hSW (faceMap_mapsTo r.succ hu)
    exact hc.integrableOn_compact (isCompact_stdSimplex q)
  -- Main calculation
  calc
    simplexPeriod (extDeriv α) s
      = ∫ t in S_wp_hodge_conjecture.stdSimplex (q + 1), extDeriv β t e := by
          dsimp only [simplexPeriod]
          refine setIntegral_congr_fun (measurableSet_stdSimplex (q + 1)) fun t ht => ?_
          exact hpb_ext t (hSW ht)
    _ = ∫ t in S_wp_hodge_conjecture.stdSimplex (q + 1), ∑ r : Fin (q + 1), ((-1 : ℤ) ^ r.val) • fderiv ℝ (F r) t (e r) := by
          refine setIntegral_congr_fun (measurableSet_stdSimplex (q + 1)) fun t ht => ?_
          have hβ_diff : DifferentiableAt ℝ β t :=
            (hβ_sm.contDiffAt (hW_open.mem_nhds (hSW ht))).differentiableAt (by simp [CInf])
          exact extDeriv_apply hβ_diff e
    _ = ∑ r : Fin (q + 1), ∫ t in S_wp_hodge_conjecture.stdSimplex (q + 1), ((-1 : ℤ) ^ r.val) • fderiv ℝ (F r) t (e r) := by
          exact integral_finsetSum Finset.univ fun r _ => hF_int r
    _ = ∑ r : Fin (q + 1), ((-1 : ℂ) ^ r.val) *
          ∫ u in S_wp_hodge_conjecture.stdSimplex q,
            (F r (r.insertNth (α := fun _ => ℝ) (1 - ∑ j : Fin q, u j) u) -
             F r (r.insertNth (α := fun _ => ℝ) 0 u)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have hsm : (∫ t in S_wp_hodge_conjecture.stdSimplex (q + 1), ((-1 : ℤ) ^ r.val) • fderiv ℝ (F r) t (e r)) =
              ((-1 : ℂ) ^ r.val) * ∫ t in S_wp_hodge_conjecture.stdSimplex (q + 1), fderiv ℝ (F r) t (e r) := by
            simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
            exact integral_const_mul _ _
          rw [hsm, integral_stdSimplex_partial_deriv hW_open hSW (hF_sm r) r]
    _ = (∑ r : Fin (q + 1), ((-1 : ℂ) ^ r.val) *
          ∫ u in S_wp_hodge_conjecture.stdSimplex q, F r (faceMap (0 : Fin (q + 2)) u)) +
        (∑ r : Fin (q + 1), ((-1 : ℂ) ^ (r.val + 1)) *
          ∫ u in S_wp_hodge_conjecture.stdSimplex q, F r (faceMap r.succ u)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [integral_sub (hFace_int' r) (hFace0_int r), integral_stdSimplex_slanted_face hq (F r) r]
          simp_rw [← faceMap_succ]
          rw [pow_succ]
          ring
    _ = (∫ u in S_wp_hodge_conjecture.stdSimplex q, ∑ r : Fin (q + 1), ((-1 : ℤ) ^ r.val) • F r (faceMap (0 : Fin (q + 2)) u)) +
        (∑ r : Fin (q + 1), ((-1 : ℂ) ^ r.succ.val) * simplexPeriod α (simplexFace s r.succ)) := by
          congr 1
          · rw [integral_finsetSum Finset.univ fun r _ => by
              have h1 := (hFace_int r).const_mul ((-1 : ℂ) ^ r.val)
              simpa [zsmul_eq_mul] using h1]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
            exact (integral_const_mul _ _).symm
          · refine Finset.sum_congr rfl fun r _ => ?_
            congr 1
            rw [simplexPeriod_simplexFace hq α hsm r.succ]
            refine setIntegral_congr_fun (measurableSet_stdSimplex q) fun u _ => ?_
            dsimp only [F, β]
            congr 1
            funext j
            rw [faceMap_succ_fderiv r u j]
            rfl
    _ = ((-1 : ℂ) ^ (0 : Fin (q + 2)).val) * simplexPeriod α (simplexFace s 0) +
        (∑ r : Fin (q + 1), ((-1 : ℂ) ^ r.succ.val) * simplexPeriod α (simplexFace s r.succ)) := by
          congr 1
          rw [Fin.val_zero, pow_zero, one_mul, simplexPeriod_simplexFace hq α hsm 0]
          refine setIntegral_congr_fun (measurableSet_stdSimplex q) fun u _ => ?_
          have harg : (fun j : Fin q => fderiv ℝ (faceMap (0 : Fin (q + 2))) u (Pi.single j (1 : ℝ))) =
              fun j : Fin q => Pi.single j.succ (1 : ℝ) - Pi.single (0 : Fin (q + 1)) (1 : ℝ) := by
            funext j; exact faceMap_zero_fderiv u j
          rw [harg]
          exact (alternating_face0_expand (β (faceMap 0 u))).symm
    _ = ∑ a : Fin (q + 2), ((-1 : ℂ) ^ a.val) * simplexPeriod α (simplexFace s a) := by
          exact (Fin.sum_univ_succ (fun a : Fin (q + 2) => ((-1 : ℂ) ^ a.val) * simplexPeriod α (simplexFace s a))).symm

/-- The period of an exact form `extDeriv α` on any smooth cycle inside `U₀` vanishes. -/
lemma period_extDeriv_eq_zero {n q : ℕ} (hq : 1 ≤ q) {U₀ : TopologicalSpace.Opens (HSpace n)}
    {α : AmbientForm (HSpace n) q} (hα : ContDiffOn ℝ CInf α U₀)
    {c : Chain (q + 1) (HSpace n)}
    (hcU : ChainIn (U₀ : Set (HSpace n)) c) (hcsm : IsSmoothChain c) (hcyc : IsCycle c) :
    period (extDeriv α) c = 0 := by
  have hbd : boundary q c = 0 := hcyc
  let evalPeriod : Chain q (HSpace n) →ₗ[ℚ] ℂ :=
    Finsupp.linearCombination ℚ (simplexPeriod α)
  have hcomp_zero : evalPeriod (boundary q c) = 0 := by rw [hbd, map_zero]
  have hstep : period (extDeriv α) c = evalPeriod (boundary q c) := by
    simp only [period, Finsupp.sum]
    have hbd_sum : evalPeriod (boundary q c) =
        ∑ s ∈ c.support, (c s : ℂ) *
          ∑ a : Fin (q + 2), ((-1 : ℂ) ^ a.val) * simplexPeriod α (simplexFace s a) := by
      have h1 : boundary q c = ∑ s ∈ c.support,
          c s • ∑ a : Fin (q + 2), Finsupp.single (simplexFace s a) ((-1 : ℚ) ^ a.val) := by
        simp [boundary, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, map_sum, Rat.smul_def]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [evalPeriod, Finsupp.linearCombination_single, Rat.smul_def]
    rw [hbd_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hcs : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
    rw [stokes_simplex hq hα (hcU s hcs) (hcsm s hcs)]
  rw [hstep, hcomp_zero]

end StokesSimplex

end OMA.Proof_wp_hodge_conjecture_R3_H2_R2_H1

/-! ### Section 6: Final Assembly (`OMA.solution`) -/

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R2.H1 := by
  open OMA.S_wp_hodge_conjecture OMA.Proof_wp_hodge_conjecture_R3_H2_R2_H1 MeasureTheory Topology in
  intro n d X hX k hk
  dsimp only
  set Z := {c : Chain (2 * k) (HSpace n) // ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
  set Ω := {ω : AmbientForm (HSpace n) (2 * k) // OffDiagonalTest X d k ω}
  cases k with
  | zero =>
    have hrange : Set.range (fun ω : Ω => fun c : Z => period ω.val c.val) = ∅ := by
      ext f
      simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro ω
      exact (not_offDiagonalTest_zero ω.property).elim
    rw [hrange, Submodule.span_empty]
    infer_instance
  | succ k' =>
    -- Here 2 * (k' + 1) = (2 * k' + 1) + 1 with q := 2 * k' + 1 ≥ 1
    let q : ℕ := 2 * k' + 1
    have hq1 : 1 ≤ q := by omega
    obtain ⟨m, Q, r, hQ_open, hQ_conv, hXU, hr_smooth, hr_id, hr_mem, hr_local⟩ :=
      exists_smooth_retraction hX
    let Qop : Fin m → TopologicalSpace.Opens (HSpace n) := fun i => ⟨Q i, hQ_open i⟩
    let U₀ : TopologicalSpace.Opens (HSpace n) := ⨆ i, Qop i
    have hU₀_coe : (U₀ : Set (HSpace n)) = ⋃ i, Q i := by
      ext x; simp [U₀, Qop]
    have hXU₀ : X ⊆ (U₀ : Set (HSpace n)) := by rwa [hU₀_coe]
    have hr_smooth' : ContDiffOn ℝ CInf r U₀ := by rwa [hU₀_coe]
    have hr_local' : ∀ y ∈ (U₀ : Set (HSpace n)),
        ∃ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ))
          (ψ : HSpace n → HChartSpace d),
          HolLiftInto X U g ∧ ψ y ∈ U ∧ ContDiffAt ℝ CInf ψ y ∧
          r =ᶠ[𝓝 y] fun z => projPt (g (ψ z)) := by
      intro y hy; exact hr_local y (hU₀_coe ▸ hy)
    -- Step 1: Finite-dimensionality of H^{2k}_{dR}(U₀; ℂ)
    have : FiniteDimensional ℂ (dRCohomology U₀ (2 * (k' + 1))) :=
      finiteDimensional_dRCohomology_iUnion_convex m Qop hQ_conv (2 * (k' + 1))
    -- Step 2: Period functional Φ_raw : ClosedForm U₀ (2k) →ₗ[ℂ] (Z → ℂ)
    let Φ_raw : ClosedForm U₀ (2 * (k' + 1)) →ₗ[ℂ] (Z → ℂ) :=
      { toFun := fun η c => period η.val c.val
        map_add' := fun η₁ η₂ => by
          ext c
          simp only [Pi.add_apply, period, Finsupp.sum, ← Finset.sum_add_distrib, ← mul_add]
          refine Finset.sum_congr rfl fun s hs => ?_
          congr 1
          have hcs : c.val s ≠ 0 := Finsupp.mem_support_iff.mp hs
          have hsm : IsSmoothSimplex s := c.property.2.1 s hcs
          have hcont : ∀ η : ClosedForm U₀ (2 * (k' + 1)),
              IntegrableOn (fun t => η.val (simplexExtension s t)
                (fun i => fderiv ℝ (simplexExtension s) t (Pi.single i (1 : ℝ))))
                (S_wp_hodge_conjecture.stdSimplex (2 * (k' + 1))) volume := by
            intro η
            let g := simplexExtension s
            have hg_sm : ContDiff ℝ CInf g := simplexExtension_contDiff hsm
            have hg_maps : ∀ t ∈ S_wp_hodge_conjecture.stdSimplex (2 * (k' + 1)), g t ∈ (U₀ : Set (HSpace n)) :=
              fun t ht => hXU₀ (simplexExtension_mem_of_chainIn (c.property.1 s hcs) hsm ht)
            have hpb_sm : ContDiffOn ℝ CInf (pullbackForm g η.val) (g ⁻¹' U₀) :=
              contDiffOn_pullbackForm (U₀.isOpen.preimage hg_sm.continuous) hg_sm.contDiffOn
                (fun _ hu => hu) η.smooth
            have hc : ContinuousOn (fun t => (pullbackForm g η.val) t (fun i => Pi.single i (1 : ℝ)))
                (S_wp_hodge_conjecture.stdSimplex (2 * (k' + 1))) :=
              (ContinuousAlternatingMap.apply ℝ (Param (2 * (k' + 1))) ℂ
                (fun i => Pi.single i (1 : ℝ))).continuous.comp_continuousOn
                (hpb_sm.continuousOn.mono hg_maps)
            exact hc.integrableOn_compact (isCompact_stdSimplex (2 * (k' + 1)))
          dsimp only [simplexPeriod]
          exact integral_add (hcont η₁) (hcont η₂)
        map_smul' := fun z η => by
          ext c
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, period, Finsupp.sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          dsimp only [simplexPeriod]
          have h1 : (∫ t in S_wp_hodge_conjecture.stdSimplex (2 * (k' + 1)),
              (z • η).val (simplexExtension s t)
                (fun i => fderiv ℝ (simplexExtension s) t (Pi.single i (1 : ℝ)))) =
              z * ∫ t in S_wp_hodge_conjecture.stdSimplex (2 * (k' + 1)),
                η.val (simplexExtension s t)
                  (fun i => fderiv ℝ (simplexExtension s) t (Pi.single i (1 : ℝ))) := by
            change (∫ t in S_wp_hodge_conjecture.stdSimplex (2 * (k' + 1)),
                z * η.val (simplexExtension s t)
                  (fun i => fderiv ℝ (simplexExtension s) t (Pi.single i (1 : ℝ)))) = _
            exact integral_const_mul z _
          rw [h1]
          ring }
    -- Step 3: Exact forms on U₀ have zero periods on smooth cycles in X ⊆ U₀
    have hker : ExactSubmodule U₀ (2 * (k' + 1)) ≤ LinearMap.ker Φ_raw := by
      intro η hη
      rw [LinearMap.mem_ker]
      ext c
      change period η.val c.val = 0
      -- Rewrite degree 2*(k'+1) = q + 1 using IsExactOn
      rcases hη with ⟨α, hα_sm, hα_eq⟩
      have heq_per : period η.val c.val = period (extDeriv α) c.val := by
        simp only [period, Finsupp.sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        congr 1
        have hcs : c.val s ≠ 0 := Finsupp.mem_support_iff.mp hs
        have hsm : IsSmoothSimplex s := c.property.2.1 s hcs
        dsimp only [simplexPeriod]
        refine setIntegral_congr_fun (measurableSet_stdSimplex (2 * (k' + 1))) fun t ht => ?_
        have hgt : simplexExtension s t ∈ (U₀ : Set (HSpace n)) :=
          hXU₀ (simplexExtension_mem_of_chainIn (c.property.1 s hcs) hsm ht)
        rw [hα_eq hgt]
        rfl
      rw [heq_per]
      have hcU : ChainIn (U₀ : Set (HSpace n)) c.val :=
        fun s hs t => hXU₀ (c.property.1 s hs t)
      exact period_extDeriv_eq_zero (q := 2 * k' + 1) hq1 hα_sm hcU c.property.2.1 c.property.2.2
    -- Step 4: Descend Φ_raw to Φ : H^{2k}_{dR}(U₀; ℂ) →ₗ[ℂ] (Z → ℂ)
    let Φ : dRCohomology U₀ (2 * (k' + 1)) →ₗ[ℂ] (Z → ℂ) :=
      Submodule.liftQ (ExactSubmodule U₀ (2 * (k' + 1))) Φ_raw hker
    -- Step 5: Every off-diagonal period function lies in LinearMap.range Φ
    have hsub : Submodule.span ℂ (Set.range (fun ω : Ω => fun c : Z => period ω.val c.val)) ≤
        LinearMap.range Φ := by
      rw [Submodule.span_le]
      rintro _ ⟨ω, rfl⟩
      have hω_smooth : ContDiff ℝ CInf ω.val := contDiff_infty.mpr fun j => ω.property.1 j
      let η : ClosedForm U₀ (2 * (k' + 1)) :=
        ⟨pullbackForm r ω.val,
         contDiffOn_pullbackForm U₀.isOpen hr_smooth' (fun _ _ => Set.mem_univ _) hω_smooth.contDiffOn,
         extDeriv_pullbackForm_eq_zero U₀.isOpen hr_smooth' hr_local' ω.property⟩
      refine ⟨Submodule.Quotient.mk η, ?_⟩
      ext c
      change period (pullbackForm r ω.val) c.val = period ω.val c.val
      exact period_pullbackForm_eq (by omega) U₀.isOpen hXU₀ hr_smooth' hr_id ω.val
        c.property.1 c.property.2.1
    have : FiniteDimensional ℂ (LinearMap.range Φ) := Module.Finite.range Φ
    exact Submodule.finiteDimensional_of_le hsub

