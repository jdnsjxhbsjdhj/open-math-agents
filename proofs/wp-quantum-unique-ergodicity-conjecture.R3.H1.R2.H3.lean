import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R2

-- Credit: @longvvy

namespace OMA.P_wp_quantum_unique_ergodicity_conjecture_R3_H1_R2_H3

open scoped BigOperators ContDiff Manifold Topology Matrix
open Filter Manifold Metric Set
open OMA.S_wp_quantum_unique_ergodicity_conjecture
open OMA.R_wp_quantum_unique_ergodicity_conjecture_R3

noncomputable section

private def l2Sq {d : ℕ} (z y : Coordinates d) : ℝ :=
  ∑ k : Fin d, (z k - y k) ^ 2

private lemma l2Sq_nonneg {d : ℕ} (z y : Coordinates d) : 0 ≤ l2Sq z y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma l2Sq_eq_zero_iff {d : ℕ} {z y : Coordinates d} : l2Sq z y = 0 ↔ z = y := by
  unfold l2Sq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h
    ext k
    have hk := sq_eq_zero_iff.mp (h k (Finset.mem_univ k))
    linarith
  · rintro rfl k _
    simp

private lemma l2Sq_pos_of_ne {d : ℕ} {z y : Coordinates d} (h : z ≠ y) : 0 < l2Sq z y :=
  lt_of_le_of_ne (l2Sq_nonneg z y) (Ne.symm (mt l2Sq_eq_zero_iff.mp h))

private lemma l2Sq_contDiff {d : ℕ} (y : Coordinates d) : ContDiff ℝ ∞ (fun z : Coordinates d => l2Sq z y) := by
  unfold l2Sq
  refine ContDiff.sum fun k _ => ?_
  exact ((contDiff_apply ℝ ℝ k).sub contDiff_const).pow 2

private lemma dist_le_sqrt_l2Sq {d : ℕ} (z y : Coordinates d) : dist z y ≤ Real.sqrt (l2Sq z y) := by
  rw [dist_pi_le_iff (Real.sqrt_nonneg _)]
  intro k
  rw [Real.dist_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (fun j _ => sq_nonneg (z j - y j)) (Finset.mem_univ k)

private lemma coord_decomp {d : ℕ} (v : Coordinates d) :
    v = ∑ j : Fin d, v j • coordinateVector j := by
  ext i
  simp [coordinateVector, Finset.sum_apply, Pi.single_apply]

private lemma fderiv_apply_eq_sum {d : ℕ} (L : Coordinates d →L[ℝ] ℝ) (v : Coordinates d) :
    L v = ∑ j : Fin d, v j * L (coordinateVector j) := by
  conv_lhs => rw [coord_decomp v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]

private lemma hasDerivAt_second_of_localMax {φ : ℝ → ℝ}
    (h1 : DifferentiableAt ℝ φ 0)
    (h2 : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ φ t)
    (h3 : DifferentiableAt ℝ (deriv φ) 0)
    (hmax : IsLocalMax φ 0) :
    deriv (deriv φ) 0 ≤ 0 := by
  have hd0 : deriv φ 0 = 0 := hmax.deriv_eq_zero
  by_contra hpos
  push Not at hpos
  have hhas : HasDerivAt (deriv φ) (deriv (deriv φ) 0) 0 := h3.hasDerivAt
  have hev_deriv : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < deriv φ t := by
    have htend := hhas.tendsto_slope_zero_right
    have hev := htend.eventually (Ioi_mem_nhds hpos)
    filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
    simp only [Set.mem_Ioi] at htpos ht
    rw [zero_add, hd0, sub_zero, smul_eq_mul] at ht
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr htpos)).mp ht
  have hev_all : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < deriv φ t ∧ DifferentiableAt ℝ φ t ∧ φ t ≤ φ 0 := by
    filter_upwards [hev_deriv, nhdsWithin_le_nhds h2, nhdsWithin_le_nhds hmax] with t h1t h2t h3t
    exact ⟨h1t, h2t, h3t⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_all
  obtain ⟨δ, hδ, hball⟩ := hev_all
  have hhalf_pos : 0 < δ / 2 := half_pos hδ
  have hcont : ContinuousOn φ (Icc 0 (δ / 2)) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; exact h1.continuousAt.continuousWithinAt
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have htdist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos htpos]; linarith [ht.2]
      exact (hball htdist htpos).2.1.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (Ioo 0 (δ / 2)) := by
    intro t ht
    have htdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2]
    exact (hball htdist ht.1).2.1.differentiableWithinAt
  obtain ⟨c, hc, hcmvt⟩ := exists_deriv_eq_slope φ hhalf_pos hcont hdiff
  have hcdist : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith [hc.2]
  have hcpos : 0 < deriv φ c := (hball hcdist hc.1).1
  have hhalf_dist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hhalf_pos]; linarith
  have hle0 : φ (δ / 2) ≤ φ 0 := (hball hhalf_dist hhalf_pos).2.2
  have hslope_le : (φ (δ / 2) - φ 0) / (δ / 2 - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle0) (by linarith)
  linarith

private lemma posDef_inv {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    G⁻¹.PosDef := by
  have hdet : G.det ≠ 0 := ne_of_gt hG.det_pos
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet
  have hH : G⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hG.isHermitian.eq]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v hv => ?_⟩
  let w : Fin d → ℝ := G⁻¹.mulVec v
  have hGw : G.mulVec w = v := by
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hunit, Matrix.one_mulVec]
  have hw : w ≠ 0 := by
    intro hw0
    apply hv
    rw [← hGw, hw0, Matrix.mulVec_zero]
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hG).2 hw
  simp only [star_trivial] at hpos ⊢
  calc
    0 < w ⬝ᵥ G.mulVec w := hpos
    _ = G.mulVec w ⬝ᵥ w := dotProduct_comm _ _
    _ = v ⬝ᵥ G⁻¹.mulVec v := by rw [hGw]

private lemma inv_metric_spectral_decomp {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    ∃ (lam : Fin d → ℝ) (v : Fin d → Coordinates d),
      (∀ k, 0 < lam k) ∧
      ∀ i j, A i j = ∑ k : Fin d, lam k * v k i * v k j := by
  let hH := hA.isHermitian
  let b := hH.eigenvectorBasis
  let ev := hH.eigenvalues
  refine ⟨ev, fun k i => (b k).ofLp i, ?_, ?_⟩
  · intro k
    have hnorm : ‖b k‖ = 1 := b.orthonormal.1 k
    have hne : (b k).ofLp ≠ 0 := by
      intro h0
      have : b k = 0 := by
        ext i; exact congrFun h0 i
      rw [this, norm_zero] at hnorm
      norm_num at hnorm
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hne
    have hmv : A.mulVec (b k).ofLp = ev k • (b k).ofLp := hH.mulVec_eigenvectorBasis k
    simp only [star_trivial, hmv, dotProduct_smul, smul_eq_mul] at hpos
    have hdot : (b k).ofLp ⬝ᵥ (b k).ofLp = 1 := by
      have h1 : ‖b k‖ ^ 2 = 1 := by rw [hnorm]; norm_num
      have h2 : inner ℝ (b k) (b k) = 1 := by
        rw [real_inner_self_eq_norm_sq, h1]
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h2
    rw [hdot, mul_one] at hpos
    exact hpos
  · intro i j
    let ej : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (coordinateVector j)
    have hrepr : ej = ∑ k : Fin d, (b.repr ej).ofLp k • b k := (b.sum_repr ej).symm
    have hej_ofLp : coordinateVector j = ∑ k : Fin d, (b k).ofLp j • (b k).ofLp := by
      ext m
      have hm := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x.ofLp m) hrepr
      have hinner : ∀ k, (b.repr ej).ofLp k = (b k).ofLp j := fun k => by
        rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
        simp [ej, coordinateVector, dotProduct, Pi.single_apply]
      simpa [ej, hinner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hm
    have hcol : A.mulVec (coordinateVector j) = ∑ k : Fin d, ((b k).ofLp j * ev k) • (b k).ofLp := by
      rw [hej_ofLp, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis k, smul_smul]
    have hAij : A i j = (A.mulVec (coordinateVector j)) i := by
      simp [Matrix.mulVec, dotProduct, coordinateVector, Pi.single_apply]
    rw [hAij, hcol, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

private lemma laplaceBeltrami_expand {d e : ℕ} {F : Coordinates d → Ambient e}
    {g : Coordinates d → ℝ} {z : Coordinates d}
    (hF : ContDiffAt ℝ ∞ F z) (hinj : Function.Injective (fderiv ℝ F z))
    (hg : ContDiffAt ℝ ∞ g z) :
    laplaceBeltrami F g z =
      (∑ i : Fin d, ∑ j : Fin d,
        ((metricMatrix F z)⁻¹) i j *
          fderiv ℝ (fun w => fderiv ℝ g w (coordinateVector j)) z (coordinateVector i)) +
      (∑ j : Fin d,
        ((volumeDensity F z)⁻¹ *
          ∑ i : Fin d,
            fderiv ℝ (fun w => volumeDensity F w * ((metricMatrix F w)⁻¹) i j) z (coordinateVector i)) *
          fderiv ℝ g z (coordinateVector j)) := by
  have hvol_cd : ContDiffAt ℝ ∞ (volumeDensity F) z := volumeDensity_contDiffAt hF hinj
  have hvol_pos : 0 < volumeDensity F z := volumeDensity_pos hinj
  have hvol_ne : volumeDensity F z ≠ 0 := ne_of_gt hvol_pos
  have hinv_cd : ∀ i j, ContDiffAt ℝ ∞ (fun w => ((metricMatrix F w)⁻¹) i j) z :=
    fun i j => metricMatrix_inv_entry_contDiffAt hF hinj i j
  have hdg_cd : ∀ j, ContDiffAt ℝ ∞ (fun w => fderiv ℝ g w (coordinateVector j)) z := fun j =>
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  unfold laplaceBeltrami
  have hterm : ∀ i : Fin d,
      fderiv ℝ
        (fun w => volumeDensity F w * ∑ j : Fin d,
          ((metricMatrix F w)⁻¹) i j * fderiv ℝ g w (coordinateVector j))
        z (coordinateVector i) =
      ∑ j : Fin d,
        (volumeDensity F z * ((metricMatrix F z)⁻¹) i j *
          fderiv ℝ (fun w => fderiv ℝ g w (coordinateVector j)) z (coordinateVector i) +
        fderiv ℝ (fun w => volumeDensity F w * ((metricMatrix F w)⁻¹) i j) z (coordinateVector i) *
          fderiv ℝ g z (coordinateVector j)) := by
    intro i
    have hfun_eq :
        (fun w => volumeDensity F w * ∑ j : Fin d,
          ((metricMatrix F w)⁻¹) i j * fderiv ℝ g w (coordinateVector j)) =
        (fun w => ∑ j : Fin d,
          (volumeDensity F w * ((metricMatrix F w)⁻¹) i j) * fderiv ℝ g w (coordinateVector j)) := by
      ext w
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfun_eq]
    have hhas : HasFDerivAt
        (fun w => ∑ j : Fin d,
          (volumeDensity F w * ((metricMatrix F w)⁻¹) i j) * fderiv ℝ g w (coordinateVector j))
        (∑ j : Fin d,
          ((volumeDensity F z * ((metricMatrix F z)⁻¹) i j) •
              fderiv ℝ (fun w => fderiv ℝ g w (coordinateVector j)) z +
           (fderiv ℝ g z (coordinateVector j)) •
              fderiv ℝ (fun w => volumeDensity F w * ((metricMatrix F w)⁻¹) i j) z)) z := by
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have h1 : HasFDerivAt (fun w => volumeDensity F w * ((metricMatrix F w)⁻¹) i j)
          (fderiv ℝ (fun w => volumeDensity F w * ((metricMatrix F w)⁻¹) i j) z) z :=
        ((hvol_cd.mul (hinv_cd i j)).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt (fun w => fderiv ℝ g w (coordinateVector j))
          (fderiv ℝ (fun w => fderiv ℝ g w (coordinateVector j)) z) z :=
        ((hdg_cd j).differentiableAt (by simp)).hasFDerivAt
      have hm := h1.fun_mul h2
      simpa only [add_comm] using hm
    rw [hhas.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((volumeDensity F z * ((metricMatrix F z)⁻¹) i j) •
        fderiv ℝ (fun w => fderiv ℝ g w (coordinateVector j)) z) (coordinateVector i) +
      ((fderiv ℝ g z (coordinateVector j)) •
        fderiv ℝ (fun w => volumeDensity F w * ((metricMatrix F w)⁻¹) i j) z) (coordinateVector i) = _
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, mul_add]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hvol_ne]
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, mul_assoc]

private lemma laplaceBeltrami_add_smul {d e : ℕ} {F : Coordinates d → Ambient e}
    {u h : Coordinates d → ℝ} {z : Coordinates d} (ε : ℝ)
    (hF : ContDiffAt ℝ ∞ F z) (hinj : Function.Injective (fderiv ℝ F z))
    (hu : ContDiffAt ℝ ∞ u z) (hh : ContDiffAt ℝ ∞ h z) :
    laplaceBeltrami F (fun w => u w + ε * h w) z =
      laplaceBeltrami F u z + ε * laplaceBeltrami F h z := by
  have huv_cd : ContDiffAt ℝ ∞ (fun w => u w + ε * h w) z := hu.add (contDiffAt_const.mul hh)
  have hfd_add : ∀ᶠ w in 𝓝 z,
      fderiv ℝ (fun x => u x + ε * h x) w = fderiv ℝ u w + ε • fderiv ℝ h w := by
    have hu_ev := (hu.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
    have hh_ev := (hh.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
    filter_upwards [hu_ev, hh_ev] with w huw hhw
    have hdu := huw.differentiableAt (by simp)
    have hdh := hhw.differentiableAt (by simp)
    exact ((hdu.hasFDerivAt).add ((hdh.hasFDerivAt).const_mul ε)).fderiv
  unfold laplaceBeltrami
  rw [mul_left_comm ε, ← mul_add]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hvol_cd : ContDiffAt ℝ ∞ (volumeDensity F) z := volumeDensity_contDiffAt hF hinj
  have hinv_cd : ∀ j, ContDiffAt ℝ ∞ (fun w => ((metricMatrix F w)⁻¹) i j) z :=
    fun j => metricMatrix_inv_entry_contDiffAt hF hinj i j
  let A (g : Coordinates d → ℝ) (w : Coordinates d) : ℝ :=
    volumeDensity F w * ∑ j : Fin d, ((metricMatrix F w)⁻¹) i j * fderiv ℝ g w (coordinateVector j)
  have hA_cd : ∀ g : Coordinates d → ℝ, ContDiffAt ℝ ∞ g z → ContDiffAt ℝ ∞ (A g) z := fun g hg =>
    hvol_cd.mul (ContDiffAt.sum fun j _ => (hinv_cd j).mul ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const))
  have hA_ev : A (fun x => u x + ε * h x) =ᶠ[𝓝 z] fun w => A u w + ε * A h w := by
    filter_upwards [hfd_add] with w hw
    dsimp [A]
    rw [hw]
    have hpt : ∀ j : Fin d, (fderiv ℝ u w + ε • fderiv ℝ h w) (coordinateVector j) =
        fderiv ℝ u w (coordinateVector j) + ε * fderiv ℝ h w (coordinateVector j) := fun j => by
      simp [smul_eq_mul]
    simp_rw [hpt, mul_add, Finset.sum_add_distrib]
    have hpull : ∑ j : Fin d, ((metricMatrix F w)⁻¹) i j * (ε * fderiv ℝ h w (coordinateVector j)) =
        ε * ∑ j : Fin d, ((metricMatrix F w)⁻¹) i j * fderiv ℝ h w (coordinateVector j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull]
    ring
  rw [hA_ev.fderiv_eq]
  have hdu := (hA_cd u hu).differentiableAt (by simp)
  have hdh := (hA_cd h hh).differentiableAt (by simp)
  have hcomb := ((hdu.hasFDerivAt).fun_add ((hdh.hasFDerivAt).const_mul ε)).fderiv
  rw [hcomb]
  change fderiv ℝ (A u) z (coordinateVector i) + (ε • fderiv ℝ (A h) z) (coordinateVector i) = _
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rfl

private lemma laplaceBeltrami_le_zero_of_isLocalMax {d e : ℕ} {F : Coordinates d → Ambient e}
    {g : Coordinates d → ℝ} {z : Coordinates d}
    (hF : ContDiffAt ℝ ∞ F z) (hinj : Function.Injective (fderiv ℝ F z))
    (hg : ContDiffAt ℝ ∞ g z) (hmax : IsLocalMax g z) :
    laplaceBeltrami F g z ≤ 0 := by
  rw [laplaceBeltrami_expand hF hinj hg]
  have hfd0 : fderiv ℝ g z = 0 := hmax.fderiv_eq_zero
  have hfirst0 : ∀ j, fderiv ℝ g z (coordinateVector j) = 0 := fun j => by simp [hfd0]
  simp only [hfirst0, mul_zero, Finset.sum_const_zero, add_zero]
  have hApos : (metricMatrix F z)⁻¹.PosDef := posDef_inv (metricMatrix_posDef hinj)
  obtain ⟨lam, v, hlam, hAeq⟩ := inv_metric_spectral_decomp hApos
  have hdir_le : ∀ w : Coordinates d,
      ∑ i : Fin d, ∑ j : Fin d,
        w i * w j * fderiv ℝ (fun x => fderiv ℝ g x (coordinateVector j)) z (coordinateVector i) ≤ 0 := by
    intro w
    let γ : ℝ → Coordinates d := fun t => z + t • w
    let φ : ℝ → ℝ := fun t => g (γ t)
    have hγ_cd : ContDiff ℝ ∞ γ := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hγ0 : γ 0 = z := by simp [γ]
    have hγ_hasDeriv : ∀ t : ℝ, HasDerivAt γ w t := fun t => by
      simpa [γ] using (hasDerivAt_id t).smul_const w |>.const_add z
    have hg_ev : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ 1 g x :=
      (hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
    have hφ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 g (γ t) :=
      (hγ_cd.continuous.continuousAt.tendsto.mono_right (by rw [hγ0])).eventually hg_ev
    have hφ_deriv_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
        deriv φ t = ∑ j : Fin d, w j * fderiv ℝ g (γ t) (coordinateVector j) := by
      filter_upwards [hφ_ev] with t ht
      have hhas : HasDerivAt φ (fderiv ℝ g (γ t) w) t :=
        (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hγ_hasDeriv t)
      rw [hhas.deriv, fderiv_apply_eq_sum]
    have hφ_diff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ t := by
      filter_upwards [hφ_ev] with t ht
      exact ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hγ_hasDeriv t)).differentiableAt
    have hφ_diff0 : DifferentiableAt ℝ φ 0 := by
      have hg0 : HasFDerivAt g (fderiv ℝ g (γ 0)) (γ 0) := by
        rw [hγ0]; exact (hg.differentiableAt (by simp)).hasFDerivAt
      exact (hg0.comp_hasDerivAt 0 (hγ_hasDeriv 0)).differentiableAt
    have hsum_hasDeriv : HasDerivAt
        (fun t => ∑ j : Fin d, w j * fderiv ℝ g (γ t) (coordinateVector j))
        (∑ j : Fin d, w j *
          fderiv ℝ (fun x => fderiv ℝ g x (coordinateVector j)) z w) 0 := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hdj : ContDiffAt ℝ ∞ (fun x => fderiv ℝ g x (coordinateVector j)) z :=
        (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      have hdj' : HasFDerivAt (fun x => fderiv ℝ g x (coordinateVector j))
          (fderiv ℝ (fun x => fderiv ℝ g x (coordinateVector j)) z) (γ 0) := by
        rw [hγ0]; exact (hdj.differentiableAt (by simp)).hasFDerivAt
      have hcomp := hdj'.comp_hasDerivAt (0 : ℝ) (hγ_hasDeriv 0)
      simpa using hcomp.const_mul (w j)
    have hφ2_hasDeriv : HasDerivAt (deriv φ)
        (∑ j : Fin d, w j * fderiv ℝ (fun x => fderiv ℝ g x (coordinateVector j)) z w) 0 :=
      hsum_hasDeriv.congr_of_eventuallyEq hφ_deriv_ev
    have hφ_max : IsLocalMax φ 0 := by
      have hcont : ContinuousAt γ 0 := hγ_cd.continuous.continuousAt
      have hev := (hcont.tendsto.mono_right (by rw [hγ0])).eventually hmax
      filter_upwards [hev] with t ht
      simpa [φ, hγ0] using ht
    have hle := hasDerivAt_second_of_localMax hφ_diff0 hφ_diff_ev hφ2_hasDeriv.differentiableAt hφ_max
    rw [hφ2_hasDeriv.deriv] at hle
    have hrewrite :
        ∑ i : Fin d, ∑ j : Fin d,
          w i * w j * fderiv ℝ (fun x => fderiv ℝ g x (coordinateVector j)) z (coordinateVector i) =
        ∑ j : Fin d, w j * fderiv ℝ (fun x => fderiv ℝ g x (coordinateVector j)) z w := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fderiv_apply_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rwa [hrewrite]
  have hsum_eq :
      ∑ i : Fin d, ∑ j : Fin d,
        ((metricMatrix F z)⁻¹) i j *
          fderiv ℝ (fun x => fderiv ℝ g x (coordinateVector j)) z (coordinateVector i) =
      ∑ k : Fin d, lam k *
        (∑ i : Fin d, ∑ j : Fin d,
          v k i * v k j * fderiv ℝ (fun x => fderiv ℝ g x (coordinateVector j)) z (coordinateVector i)) := by
    calc
      ∑ i : Fin d, ∑ j : Fin d,
          ((metricMatrix F z)⁻¹) i j *
            fderiv ℝ (fun x => fderiv ℝ g x (coordinateVector j)) z (coordinateVector i)
        = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            lam k * v k i * v k j *
              fderiv ℝ (fun x => fderiv ℝ g x (coordinateVector j)) z (coordinateVector i) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hAeq i j, Finset.sum_mul]
      _ = ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d,
            lam k * v k i * v k j *
              fderiv ℝ (fun x => fderiv ℝ g x (coordinateVector j)) z (coordinateVector i) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
            lam k * v k i * v k j *
              fderiv ℝ (fun x => fderiv ℝ g x (coordinateVector j)) z (coordinateVector i) :=
          Finset.sum_comm
      _ = ∑ k : Fin d, lam k *
            (∑ i : Fin d, ∑ j : Fin d,
              v k i * v k j * fderiv ℝ (fun x => fderiv ℝ g x (coordinateVector j)) z (coordinateVector i)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_eq]
  refine Finset.sum_nonpos fun k _ => ?_
  exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hlam k)) (hdir_le (v k))

private def hopfBarrier {d : ℕ} (y : Coordinates d) (α R : ℝ) (z : Coordinates d) : ℝ :=
  Real.exp (-α * l2Sq z y) - Real.exp (-α * R)

private lemma hopfBarrier_contDiff {d : ℕ} (y : Coordinates d) (α R : ℝ) :
    ContDiff ℝ ∞ (hopfBarrier y α R) :=
  ((contDiff_const.mul (l2Sq_contDiff y)).exp).sub contDiff_const

private lemma hasFDerivAt_l2Sq {d : ℕ} (y z : Coordinates d) :
    HasFDerivAt (fun w : Coordinates d => l2Sq w y)
      (∑ k : Fin d, (2 * (z k - y k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k) z := by
  unfold l2Sq
  refine HasFDerivAt.fun_sum fun k _ => ?_
  have h1 : HasFDerivAt (fun w : Coordinates d => w k - y k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k).hasFDerivAt.sub_const (y k)
  simpa [pow_two, two_mul, mul_assoc] using h1.pow 2

private lemma fderiv_hopfBarrier_coord {d : ℕ} (y : Coordinates d) (α R : ℝ) (z : Coordinates d) (j : Fin d) :
    fderiv ℝ (hopfBarrier y α R) z (coordinateVector j) =
      -2 * α * (z j - y j) * Real.exp (-α * l2Sq z y) := by
  have h1 : HasFDerivAt (fun w => -α * l2Sq w y)
      ((-α) • ∑ k : Fin d, (2 * (z k - y k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k) z :=
    (hasFDerivAt_l2Sq y z).const_mul (-α)
  have h2 : HasFDerivAt (hopfBarrier y α R)
      (Real.exp (-α * l2Sq z y) •
        ((-α) • ∑ k : Fin d, (2 * (z k - y k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k)) z :=
    (h1.exp).sub_const _
  rw [h2.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, coordinateVector, Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp; ring
  · intro k _ hkj; simp [hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma fderiv_second_hopfBarrier_coord {d : ℕ} (y : Coordinates d) (α R : ℝ)
    (z : Coordinates d) (i j : Fin d) :
    fderiv ℝ (fun w => fderiv ℝ (hopfBarrier y α R) w (coordinateVector j)) z (coordinateVector i) =
      (4 * α ^ 2 * (z i - y i) * (z j - y j) - 2 * α * (if i = j then (1 : ℝ) else 0)) *
        Real.exp (-α * l2Sq z y) := by
  have hfun : (fun w => fderiv ℝ (hopfBarrier y α R) w (coordinateVector j)) =
      (fun w => (-2 * α * (w j - y j)) * Real.exp (-α * l2Sq w y)) :=
    funext fun w => fderiv_hopfBarrier_coord y α R w j
  rw [hfun]
  have ha : HasFDerivAt (fun w : Coordinates d => -2 * α * (w j - y j))
      ((-2 * α) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).hasFDerivAt.sub_const (y j)).const_mul (-2 * α)
  have hb : HasFDerivAt (fun w : Coordinates d => Real.exp (-α * l2Sq w y))
      (Real.exp (-α * l2Sq z y) •
        ((-α) • ∑ k : Fin d, (2 * (z k - y k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k)) z :=
    ((hasFDerivAt_l2Sq y z).const_mul (-α)).exp
  rw [(ha.fun_mul hb).fderiv]
  change ((-2 * α * (z j - y j)) •
        (Real.exp (-α * l2Sq z y) •
          ((-α) • ∑ k : Fin d, (2 * (z k - y k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k))) (coordinateVector i) +
      (Real.exp (-α * l2Sq z y) •
        ((-2 * α) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j)) (coordinateVector i) = _
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, coordinateVector, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij; simp; ring
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]; ring
  · intro k _ hki; simp [hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma laplaceBeltrami_hopfBarrier {d e : ℕ} {F : Coordinates d → Ambient e}
    (y : Coordinates d) (α R : ℝ) {z : Coordinates d}
    (hF : ContDiffAt ℝ ∞ F z) (hinj : Function.Injective (fderiv ℝ F z)) :
    laplaceBeltrami F (hopfBarrier y α R) z =
      Real.exp (-α * l2Sq z y) *
        (4 * α ^ 2 * (∑ i : Fin d, ∑ j : Fin d, ((metricMatrix F z)⁻¹) i j * (z i - y i) * (z j - y j)) -
         2 * α * ((∑ i : Fin d, ((metricMatrix F z)⁻¹) i i) +
           ∑ j : Fin d,
             ((volumeDensity F z)⁻¹ *
               ∑ i : Fin d,
                 fderiv ℝ (fun w => volumeDensity F w * ((metricMatrix F w)⁻¹) i j) z (coordinateVector i)) *
               (z j - y j))) := by
  rw [laplaceBeltrami_expand hF hinj (hopfBarrier_contDiff y α R).contDiffAt]
  simp_rw [fderiv_second_hopfBarrier_coord, fderiv_hopfBarrier_coord]
  have h1 :
      ∑ i : Fin d, ∑ j : Fin d,
        ((metricMatrix F z)⁻¹) i j *
          ((4 * α ^ 2 * (z i - y i) * (z j - y j) - 2 * α * (if i = j then (1 : ℝ) else 0)) *
            Real.exp (-α * l2Sq z y)) =
      Real.exp (-α * l2Sq z y) *
        (4 * α ^ 2 * (∑ i : Fin d, ∑ j : Fin d, ((metricMatrix F z)⁻¹) i j * (z i - y i) * (z j - y j)) -
         2 * α * ∑ i : Fin d, ((metricMatrix F z)⁻¹) i i) := by
    have hsplit : ∀ i : Fin d,
        ∑ j : Fin d,
          ((metricMatrix F z)⁻¹) i j *
            ((4 * α ^ 2 * (z i - y i) * (z j - y j) - 2 * α * (if i = j then (1 : ℝ) else 0)) *
              Real.exp (-α * l2Sq z y)) =
        (∑ j : Fin d, Real.exp (-α * l2Sq z y) * (4 * α ^ 2 * (((metricMatrix F z)⁻¹) i j * (z i - y i) * (z j - y j)))) -
        Real.exp (-α * l2Sq z y) * (2 * α * ((metricMatrix F z)⁻¹) i i) := by
      intro i
      have heq : ∀ j : Fin d,
          ((metricMatrix F z)⁻¹) i j *
            ((4 * α ^ 2 * (z i - y i) * (z j - y j) - 2 * α * (if i = j then (1 : ℝ) else 0)) *
              Real.exp (-α * l2Sq z y)) =
          Real.exp (-α * l2Sq z y) * (4 * α ^ 2 * (((metricMatrix F z)⁻¹) i j * (z i - y i) * (z j - y j))) -
          (if j = i then Real.exp (-α * l2Sq z y) * (2 * α * ((metricMatrix F z)⁻¹) i i) else 0) := by
        intro j
        by_cases hji : j = i
        · subst hji; simp; ring
        · have hij : i ≠ j := Ne.symm hji
          simp [hji, hij]; ring
      simp_rw [heq, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [h1]
  have h2 :
      ∑ j : Fin d,
        ((volumeDensity F z)⁻¹ *
          ∑ i : Fin d,
            fderiv ℝ (fun w => volumeDensity F w * ((metricMatrix F w)⁻¹) i j) z (coordinateVector i)) *
          (-2 * α * (z j - y j) * Real.exp (-α * l2Sq z y)) =
      -(Real.exp (-α * l2Sq z y) *
        (2 * α * ∑ j : Fin d,
          ((volumeDensity F z)⁻¹ *
            ∑ i : Fin d,
              fderiv ℝ (fun w => volumeDensity F w * ((metricMatrix F w)⁻¹) i j) z (coordinateVector i)) *
            (z j - y j))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h2]
  ring

theorem solution_aux : OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R2.H3 := by
  intro d e M _ _ _ _ _ _ _ embed hemb f energy henergy ⟨hf_cd, hf_eig⟩
  rcases isEmpty_or_nonempty M with hEmpty | hNonempty
  · exact ⟨0, fun x => isEmptyElim x⟩
  have hf_cont : Continuous f := hf_cd.continuous
  obtain ⟨xmax, -, hxmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf_cont.continuousOn
  obtain ⟨xmin, -, hxmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  -- Case 1: strictly negative energy => f ≡ 0 via global max and global min!
  by_cases hneg : energy < 0
  · have hmax_le : f xmax ≤ 0 := by
      let φ := chartAt (Coordinates d) xmax
      have hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M :=
        IsManifold.chart_mem_maximalAtlas xmax
      have hz0 : φ xmax ∈ φ.target := φ.map_source (mem_chart_source _ xmax)
      have hloc : IsLocalMax (f ∘ φ.symm) (φ xmax) := by
        filter_upwards [φ.open_target.mem_nhds hz0] with z _
        simpa [Function.comp_apply, φ.left_inv (mem_chart_source _ xmax)] using
          hxmax (Set.mem_univ (φ.symm z))
      have hle0 := laplaceBeltrami_le_zero_of_isLocalMax
        (contDiffAt_comp_chart_symm hφ hemb.contMDiff hz0)
        (fderiv_embed_chart_injective hemb hφ hz0)
        (contDiffAt_comp_chart_symm hφ hf_cd hz0) hloc
      have heq := hf_eig xmax
      dsimp only [φ] at hle0
      rw [heq] at hle0
      nlinarith
    have hmin_ge : 0 ≤ f xmin := by
      let φ := chartAt (Coordinates d) xmin
      have hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M :=
        IsManifold.chart_mem_maximalAtlas xmin
      have hz0 : φ xmin ∈ φ.target := φ.map_source (mem_chart_source _ xmin)
      have hloc : IsLocalMax ((-f) ∘ φ.symm) (φ xmin) := by
        filter_upwards [φ.open_target.mem_nhds hz0] with z _
        have hle : f xmin ≤ f (φ.symm z) := hxmin (Set.mem_univ (φ.symm z))
        simpa [Function.comp_apply, φ.left_inv (mem_chart_source _ xmin)] using neg_le_neg hle
      have hle0 := laplaceBeltrami_le_zero_of_isLocalMax
        (contDiffAt_comp_chart_symm hφ hemb.contMDiff hz0)
        (fderiv_embed_chart_injective hemb hφ hz0)
        (contDiffAt_comp_chart_symm hφ hf_cd.neg hz0) hloc
      have hneg_lap :
          laplaceBeltrami (embed ∘ φ.symm) ((-f) ∘ φ.symm) (φ xmin) =
            -laplaceBeltrami (embed ∘ φ.symm) (f ∘ φ.symm) (φ xmin) := by
        have hfun : ((-f) ∘ φ.symm) = fun w => (0 : ℝ) + (-1 : ℝ) * (f ∘ φ.symm) w := by
          ext w; simp
        rw [hfun, laplaceBeltrami_add_smul (-1)
          (contDiffAt_comp_chart_symm hφ hemb.contMDiff hz0)
          (fderiv_embed_chart_injective hemb hφ hz0)
          contDiffAt_const (contDiffAt_comp_chart_symm hφ hf_cd hz0)]
        have hzero_lap : laplaceBeltrami (embed ∘ φ.symm) (fun _ => (0 : ℝ)) (φ xmin) = 0 := by
          unfold laplaceBeltrami
          have hfd0 : ∀ w, fderiv ℝ (fun _ : Coordinates d => (0 : ℝ)) w = 0 :=
            fun w => fderiv_const_apply 0
          simp [hfd0]
        rw [hzero_lap]; ring
      change laplaceBeltrami (embed ∘ φ.symm) ((-f) ∘ φ.symm) (φ xmin) ≤ 0 at hle0
      rw [hneg_lap] at hle0
      have heq := hf_eig xmin
      dsimp only [φ] at hle0
      rw [heq] at hle0
      nlinarith
    refine ⟨0, fun x => ?_⟩
    have h1 : f xmin ≤ f x := hxmin (Set.mem_univ x)
    have h2 : f x ≤ f xmax := hxmax (Set.mem_univ x)
    linarith
  -- Case 2: energy = 0 => harmonic function on compact connected manifold is constant via Hopf!
  have henergy0 : energy = 0 := le_antisymm henergy (le_of_not_gt hneg)
  let Mmax : ℝ := f xmax
  let S : Set M := {x : M | f x = Mmax}
  have hS_ne : S.Nonempty := ⟨xmax, rfl⟩
  have hS_closed : IsClosed S := isClosed_eq hf_cont continuous_const
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x₀ hx₀
    by_contra hnot_nhds
    let φ := chartAt (Coordinates d) x₀
    have hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas x₀
    let z₀ : Coordinates d := φ x₀
    have hz₀_mem : z₀ ∈ φ.target := φ.map_source (mem_chart_source _ x₀)
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp φ.open_target z₀ hz₀_mem
    have hcb_sub : closedBall z₀ (δ / 2) ⊆ φ.target :=
      (closedBall_subset_ball (by linarith)).trans hball_sub
    let F : Coordinates d → Ambient e := embed ∘ φ.symm
    let u : Coordinates d → ℝ := f ∘ φ.symm
    have hF_cd : ∀ z ∈ φ.target, ContDiffAt ℝ ∞ F z := fun z hz =>
      contDiffAt_comp_chart_symm hφ hemb.contMDiff hz
    have hF_inj : ∀ z ∈ φ.target, Function.Injective (fderiv ℝ F z) := fun z hz =>
      fderiv_embed_chart_injective hemb hφ hz
    have hu_cd : ∀ z ∈ φ.target, ContDiffAt ℝ ∞ u z := fun z hz =>
      contDiffAt_comp_chart_symm hφ hf_cd hz
    have hu_le : ∀ z ∈ φ.target, u z ≤ Mmax := fun z _ => hxmax (Set.mem_univ (φ.symm z))
    have hu_lap : ∀ z ∈ φ.target, laplaceBeltrami F u z = 0 := by
      intro z hz
      have hx_src : φ.symm z ∈ φ.source := φ.map_target hz
      have hinv := laplaceBeltrami_chart_invariant hemb hφ
        (IsManifold.chart_mem_maximalAtlas (φ.symm z)) hf_cd hx_src (mem_chart_source _ (φ.symm z))
      rw [φ.right_inv hz] at hinv
      rw [hinv, hf_eig (φ.symm z), henergy0, zero_mul, neg_zero]
    -- Find y ∈ ball z₀ r0 with u y < Mmax, where r0 = δ / (4 * (d + 1))
    let r0 : ℝ := δ / (4 * ((d : ℝ) + 1))
    have hr0_pos : 0 < r0 := by positivity
    have hex_y : ∃ y ∈ ball z₀ r0, u y < Mmax := by
      by_contra hall
      push Not at hall
      apply hnot_nhds
      have hpre_open : IsOpen (φ.source ∩ φ ⁻¹' ball z₀ r0) :=
        φ.continuousOn.isOpen_inter_preimage φ.open_source isOpen_ball
      have hx₀_in : x₀ ∈ φ.source ∩ φ ⁻¹' ball z₀ r0 :=
        ⟨mem_chart_source _ x₀, Metric.mem_ball_self hr0_pos⟩
      refine Filter.mem_of_superset (hpre_open.mem_nhds hx₀_in) ?_
      intro x ⟨hx_src, hx_ball⟩
      have hge := hall (φ x) hx_ball
      have hux : u (φ x) = f x := by simp [u, φ.left_inv hx_src]
      rw [hux] at hge
      exact le_antisymm (hxmax (Set.mem_univ x)) hge
    obtain ⟨y, hy_ball, huy_lt⟩ := hex_y
    -- On compact K = closedBall z₀ (δ / 2) ∩ {z | u z = Mmax}, minimize l2Sq · y
    let K : Set (Coordinates d) := closedBall z₀ (δ / 2) ∩ {z | u z = Mmax}
    have hu_contOn : ContinuousOn u (closedBall z₀ (δ / 2)) :=
      fun z hz => (hu_cd z (hcb_sub hz)).continuousAt.continuousWithinAt
    have hK_compact : IsCompact K := by
      have hcl_K : IsClosed K := by
        have hsub : IsClosed {z : closedBall z₀ (δ / 2) | u z.1 = Mmax} :=
          isClosed_eq (hu_contOn.comp_continuous continuous_subtype_val fun z => z.2) continuous_const
        have himg : K = Subtype.val '' {z : closedBall z₀ (δ / 2) | u z.1 = Mmax} := by
          ext z
          simp only [K, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Subtype.exists]
          constructor
          · rintro ⟨hz1, hz2⟩; exact ⟨z, hz1, hz2, rfl⟩
          · rintro ⟨w, hw1, hw2, rfl⟩; exact ⟨hw1, hw2⟩
        rw [himg]
        exact (isClosed_closedBall.isClosedEmbedding_subtypeVal).isClosed_iff_image_isClosed.mp hsub
      exact (isCompact_closedBall z₀ (δ / 2)).of_isClosed_subset hcl_K (fun z hz => hz.1)
    have hz₀_K : z₀ ∈ K := ⟨Metric.mem_closedBall_self (by positivity), by
      change f (φ.symm (φ x₀)) = Mmax
      rw [φ.left_inv (mem_chart_source _ x₀)]
      exact hx₀⟩
    obtain ⟨p, hpK, hpmin⟩ := hK_compact.exists_isMinOn ⟨z₀, hz₀_K⟩ (l2Sq_contDiff y).continuous.continuousOn
    let R : ℝ := l2Sq p y
    have hpy_ne : p ≠ y := by
      intro hEq
      have hup : u p = Mmax := hpK.2
      rw [hEq] at hup
      linarith
    have hR_pos : 0 < R := l2Sq_pos_of_ne hpy_ne
    have hR_le_z0 : R ≤ l2Sq z₀ y := hpmin hz₀_K
    have hyz0_lt : dist y z₀ < r0 := Metric.mem_ball.mp hy_ball
    have hl2_z0_le : l2Sq z₀ y ≤ (δ / 4) ^ 2 := by
      unfold l2Sq
      have hterm : ∀ k : Fin d, (z₀ k - y k) ^ 2 ≤ r0 ^ 2 := fun k => by
        have h1 : |z₀ k - y k| ≤ dist z₀ y := by
          rw [← Real.dist_eq]
          exact dist_le_pi_dist z₀ y k
        have h2 : dist z₀ y ≤ r0 := by rw [dist_comm]; exact hyz0_lt.le
        have h3 : |z₀ k - y k| ≤ r0 := h1.trans h2
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      calc
        ∑ k : Fin d, (z₀ k - y k) ^ 2 ≤ ∑ _k : Fin d, r0 ^ 2 := Finset.sum_le_sum fun k _ => hterm k
        _ = (d : ℝ) * r0 ^ 2 := by simp
        _ ≤ ((d : ℝ) + 1) ^ 2 * r0 ^ 2 := by
          have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          have h1 : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg r0)
        _ = (((d : ℝ) + 1) * r0) ^ 2 := by ring
        _ = (δ / 4) ^ 2 := by
          have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
          dsimp [r0]
          field_simp [hd1]
    have hball_l2_sub : ∀ z : Coordinates d, l2Sq z y ≤ R → z ∈ closedBall z₀ (δ / 2) := by
      intro z hz
      have hsqrt : Real.sqrt (l2Sq z y) ≤ δ / 4 := by
        calc
          Real.sqrt (l2Sq z y) ≤ Real.sqrt ((δ / 4) ^ 2) := Real.sqrt_le_sqrt (hz.trans (hR_le_z0.trans hl2_z0_le))
          _ = δ / 4 := Real.sqrt_sq (by positivity)
      have hdy : dist y z₀ ≤ δ / 4 := by
        have hr0_le : r0 ≤ δ / 4 := by
          dsimp [r0]
          have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
          exact div_le_div_of_nonneg_left hδ_pos.le (by positivity) (by nlinarith)
        exact hyz0_lt.le.trans hr0_le
      have hdist : dist z z₀ ≤ δ / 2 :=
        (dist_triangle z y z₀).trans (by linarith [dist_le_sqrt_l2Sq z y, hsqrt, hdy])
      exact Metric.mem_closedBall.mpr hdist
    have hu_lt_of_l2_lt : ∀ z : Coordinates d, l2Sq z y < R → u z < Mmax := by
      intro z hz
      have hz_cb : z ∈ closedBall z₀ (δ / 2) := hball_l2_sub z hz.le
      have hz_le : u z ≤ Mmax := hu_le z (hcb_sub hz_cb)
      by_contra hnot
      have hEq : u z = Mmax := le_antisymm hz_le (le_of_not_gt hnot)
      have hmin : l2Sq p y ≤ l2Sq z y := hpmin ⟨hz_cb, hEq⟩
      linarith
    -- Closed annulus Acl = {z | R / 4 ≤ l2Sq z y ≤ R}
    let Acl : Set (Coordinates d) := {z : Coordinates d | R / 4 ≤ l2Sq z y ∧ l2Sq z y ≤ R}
    have hAcl_sub_cb : Acl ⊆ closedBall z₀ (δ / 2) := fun z hz => hball_l2_sub z hz.2
    have hAcl_sub : Acl ⊆ φ.target := hAcl_sub_cb.trans hcb_sub
    have hAcl_closed : IsClosed Acl :=
      (isClosed_le continuous_const (l2Sq_contDiff y).continuous).inter
        (isClosed_le (l2Sq_contDiff y).continuous continuous_const)
    have hAcl_compact : IsCompact Acl :=
      (isCompact_closedBall z₀ (δ / 2)).of_isClosed_subset hAcl_closed hAcl_sub_cb
    have hp_Acl : p ∈ Acl := ⟨by linarith, le_rfl⟩
    -- Inner sphere Sin = {z | l2Sq z y = R / 4}
    let Sin : Set (Coordinates d) := {z : Coordinates d | l2Sq z y = R / 4}
    have hSin_sub_Acl : Sin ⊆ Acl := fun z hz => by
      have hzr : l2Sq z y = R / 4 := hz
      exact ⟨le_of_eq hzr.symm, by linarith⟩
    have hSin_closed : IsClosed Sin := isClosed_eq (l2Sq_contDiff y).continuous continuous_const
    have hSin_compact : IsCompact Sin :=
      hAcl_compact.of_isClosed_subset hSin_closed hSin_sub_Acl
    have hSin_ne : Sin.Nonempty := by
      refine ⟨y + (1 / 2 : ℝ) • (p - y), ?_⟩
      change l2Sq (y + (1 / 2 : ℝ) • (p - y)) y = R / 4
      dsimp only [R]
      unfold l2Sq
      have hterm : ∀ k : Fin d, ((y + (1 / 2 : ℝ) • (p - y)) k - y k) ^ 2 = (1 / 4 : ℝ) * (p k - y k) ^ 2 := by
        intro k
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    have hu_contOn_Sin : ContinuousOn u Sin := hu_contOn.mono (hSin_sub_Acl.trans hAcl_sub_cb)
    obtain ⟨zin, hzin_Sin, hzin_max⟩ := hSin_compact.exists_isMaxOn hSin_ne hu_contOn_Sin
    have hzin_lt : u zin < Mmax := hu_lt_of_l2_lt zin (by linarith [show l2Sq zin y = R / 4 from hzin_Sin])
    let η : ℝ := Mmax - u zin
    have hη_pos : 0 < η := sub_pos.mpr hzin_lt
    -- Choose α > 0 so laplaceBeltrami F (hopfBarrier y α R) z > 0 on all of Acl
    let Q : Coordinates d → ℝ := fun z =>
      ∑ i : Fin d, ∑ j : Fin d, ((metricMatrix F z)⁻¹) i j * (z i - y i) * (z j - y j)
    let P : Coordinates d → ℝ := fun z =>
      (∑ i : Fin d, ((metricMatrix F z)⁻¹) i i) +
        ∑ j : Fin d,
          ((volumeDensity F z)⁻¹ *
            ∑ i : Fin d,
              fderiv ℝ (fun w => volumeDensity F w * ((metricMatrix F w)⁻¹) i j) z (coordinateVector i)) *
            (z j - y j)
    have hQ_cont : ContinuousOn Q Acl := by
      intro z hz
      have hcd : ContDiffAt ℝ ∞ Q z := by
        refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
        exact ((metricMatrix_inv_entry_contDiffAt (hF_cd z (hAcl_sub hz)) (hF_inj z (hAcl_sub hz)) i j).mul
          ((contDiff_apply ℝ ℝ i).contDiffAt.sub contDiffAt_const)).mul
          ((contDiff_apply ℝ ℝ j).contDiffAt.sub contDiffAt_const)
      exact hcd.continuousAt.continuousWithinAt
    have hP_cont : ContinuousOn P Acl := by
      intro z hz
      have hFz := hF_cd z (hAcl_sub hz)
      have hinjz := hF_inj z (hAcl_sub hz)
      have hcd : ContDiffAt ℝ ∞ P z := by
        refine (ContDiffAt.sum fun i _ => metricMatrix_inv_entry_contDiffAt hFz hinjz i i).add ?_
        refine ContDiffAt.sum fun j _ => ?_
        have hvol_inv : ContDiffAt ℝ ∞ (fun w => (volumeDensity F w)⁻¹) z :=
          (volumeDensity_contDiffAt hFz hinjz).inv (ne_of_gt (volumeDensity_pos hinjz))
        have hsum_i : ContDiffAt ℝ ∞ (fun w => ∑ i : Fin d,
            fderiv ℝ (fun x => volumeDensity F x * ((metricMatrix F x)⁻¹) i j) w (coordinateVector i)) z := by
          refine ContDiffAt.sum fun i _ => ?_
          have hprod : ContDiffAt ℝ ∞ (fun x => volumeDensity F x * ((metricMatrix F x)⁻¹) i j) z :=
            (volumeDensity_contDiffAt hFz hinjz).mul (metricMatrix_inv_entry_contDiffAt hFz hinjz i j)
          exact (hprod.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
        exact (hvol_inv.mul hsum_i).mul ((contDiff_apply ℝ ℝ j).contDiffAt.sub contDiffAt_const)
      exact hcd.continuousAt.continuousWithinAt
    obtain ⟨zQ, hzQ_Acl, hzQ_min⟩ := hAcl_compact.exists_isMinOn ⟨p, hp_Acl⟩ hQ_cont
    obtain ⟨zP, hzP_Acl, hzP_max⟩ := hAcl_compact.exists_isMaxOn ⟨p, hp_Acl⟩ hP_cont
    have hc0_pos : 0 < Q zQ := by
      have hne : zQ - y ≠ 0 := by
        intro h0
        have heq : zQ = y := sub_eq_zero.mp h0
        have hl0 : l2Sq zQ y = 0 := l2Sq_eq_zero_iff.mpr heq
        linarith [hzQ_Acl.1]
      have hApos := posDef_inv (metricMatrix_posDef (hF_inj zQ (hAcl_sub hzQ_Acl)))
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hApos).2 hne
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at hpos
      have hEq : Q zQ = ∑ i : Fin d, ∑ j : Fin d, (zQ - y) i * (((metricMatrix F zQ)⁻¹) i j * (zQ - y) j) := by
        dsimp [Q]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hEq]
      exact hpos
    let α : ℝ := max 1 (|P zP| / Q zQ + 1)
    have hα_pos : 0 < α := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hα_big : P zP < 2 * α * Q zQ := by
      have h1 : |P zP| / Q zQ + 1 ≤ α := le_max_right _ _
      have h2 : |P zP| + Q zQ ≤ α * Q zQ := by
        have := mul_le_mul_of_nonneg_right h1 hc0_pos.le
        rwa [add_mul, div_mul_cancel₀ _ (ne_of_gt hc0_pos), one_mul] at this
      have h3 : P zP ≤ |P zP| := le_abs_self _
      nlinarith
    have hlap_h_pos : ∀ z ∈ Acl, 0 < laplaceBeltrami F (hopfBarrier y α R) z := by
      intro z hz
      rw [laplaceBeltrami_hopfBarrier y α R (hF_cd z (hAcl_sub hz)) (hF_inj z (hAcl_sub hz))]
      apply mul_pos (Real.exp_pos _)
      have hQz : Q zQ ≤ Q z := hzQ_min hz
      have hPz : P z ≤ P zP := hzP_max hz
      have hquad : 0 < 2 * α * Q z - P z := by
        have : 2 * α * Q zQ ≤ 2 * α * Q z := by nlinarith
        linarith
      have hfac : 4 * α ^ 2 * Q z - 2 * α * P z = 2 * α * (2 * α * Q z - P z) := by ring
      change 0 < 4 * α ^ 2 * Q z - 2 * α * P z
      rw [hfac]
      exact mul_pos (by positivity) hquad
    -- Build w(z) = u(z) + ε * hopfBarrier y α R z
    let ε : ℝ := η / (2 * (Real.exp (-α * (R / 4)) + 1))
    have hε_pos : 0 < ε := by positivity
    let w : Coordinates d → ℝ := fun z => u z + ε * hopfBarrier y α R z
    have hw_cont : ContinuousOn w Acl :=
      (hu_contOn.mono hAcl_sub_cb).add (continuousOn_const.mul (hopfBarrier_contDiff y α R).continuous.continuousOn)
    obtain ⟨zmax, hzmax_Acl, hzmax_max⟩ := hAcl_compact.exists_isMaxOn ⟨p, hp_Acl⟩ hw_cont
    have hzmax_not_open : ¬ (R / 4 < l2Sq zmax y ∧ l2Sq zmax y < R) := by
      rintro ⟨hgt, hlt⟩
      let Aopen : Set (Coordinates d) := {z : Coordinates d | R / 4 < l2Sq z y ∧ l2Sq z y < R}
      have hAopen_open : IsOpen Aopen :=
        (isOpen_lt continuous_const (l2Sq_contDiff y).continuous).inter
          (isOpen_lt (l2Sq_contDiff y).continuous continuous_const)
      have hAopen_sub : Aopen ⊆ Acl := fun z hz => ⟨hz.1.le, hz.2.le⟩
      have hw_locMax : IsLocalMax w zmax := by
        filter_upwards [hAopen_open.mem_nhds ⟨hgt, hlt⟩] with z hz
        exact hzmax_max (hAopen_sub hz)
      have hw_cd : ContDiffAt ℝ ∞ w zmax :=
        (hu_cd zmax (hAcl_sub hzmax_Acl)).add (contDiffAt_const.mul (hopfBarrier_contDiff y α R).contDiffAt)
      have hle0 := laplaceBeltrami_le_zero_of_isLocalMax
        (hF_cd zmax (hAcl_sub hzmax_Acl)) (hF_inj zmax (hAcl_sub hzmax_Acl)) hw_cd hw_locMax
      have hlin := laplaceBeltrami_add_smul ε
        (hF_cd zmax (hAcl_sub hzmax_Acl)) (hF_inj zmax (hAcl_sub hzmax_Acl))
        (hu_cd zmax (hAcl_sub hzmax_Acl)) (hopfBarrier_contDiff y α R).contDiffAt
      change laplaceBeltrami F w zmax ≤ 0 at hle0
      change laplaceBeltrami F w zmax = laplaceBeltrami F u zmax + ε * laplaceBeltrami F (hopfBarrier y α R) zmax at hlin
      rw [hlin, hu_lap zmax (hAcl_sub hzmax_Acl), zero_add] at hle0
      have hpos := mul_pos hε_pos (hlap_h_pos zmax hzmax_Acl)
      linarith
    have hw_zmax_le : w zmax ≤ Mmax := by
      have hcases : l2Sq zmax y = R / 4 ∨ l2Sq zmax y = R := by
        rcases eq_or_lt_of_le hzmax_Acl.1 with h1 | h1
        · exact Or.inl h1.symm
        · rcases eq_or_lt_of_le hzmax_Acl.2 with h2 | h2
          · exact Or.inr h2
          · exact (hzmax_not_open ⟨h1, h2⟩).elim
      rcases hcases with hIn | hOut
      · have hu_le_in : u zmax ≤ u zin := hzin_max hIn
        have hh_le : hopfBarrier y α R zmax ≤ Real.exp (-α * (R / 4)) := by
          unfold hopfBarrier
          rw [hIn]
          linarith [Real.exp_pos (-α * R)]
        have hmul_lt : ε * hopfBarrier y α R zmax ≤ η / 2 := by
          have h1 : ε * hopfBarrier y α R zmax ≤ ε * (Real.exp (-α * (R / 4)) + 1) := by
            apply mul_le_mul_of_nonneg_left _ hε_pos.le
            linarith
          have hden : Real.exp (-α * (R / 4)) + 1 ≠ 0 := by positivity
          have h2 : ε * (Real.exp (-α * (R / 4)) + 1) = η / 2 := by
            dsimp [ε]
            field_simp [hden]
          linarith
        dsimp [w]
        linarith
      · have hh0 : hopfBarrier y α R zmax = 0 := by
          unfold hopfBarrier; rw [hOut, sub_self]
        dsimp [w]
        rw [hh0, mul_zero, add_zero]
        exact hu_le zmax (hAcl_sub hzmax_Acl)
    have hwp : w p = Mmax := by
      dsimp [w, hopfBarrier]
      rw [show l2Sq p y = R from rfl, sub_self, mul_zero, add_zero, hpK.2]
    have hw_le_p : ∀ z ∈ Acl, w z ≤ w p := fun z hz =>
      (hzmax_max hz).trans (hw_zmax_le.trans hwp.symm.le)
    -- Inward radial ray γ(t) = p + t • (y - p), t ∈ [0, 1/2]
    let γ : ℝ → Coordinates d := fun t => p + t • (y - p)
    have hγ_Acl : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → γ t ∈ Acl := by
      intro t ht0 ht1
      have hl2 : l2Sq (γ t) y = (1 - t) ^ 2 * R := by
        dsimp only [R]
        unfold l2Sq
        have hterm : ∀ k : Fin d, (γ t k - y k) ^ 2 = (1 - t) ^ 2 * (p k - y k) ^ 2 := by
          intro k
          simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          ring
        simp_rw [hterm, ← Finset.mul_sum]
      constructor
      · rw [hl2]
        have hsq : (1 / 4 : ℝ) ≤ (1 - t) ^ 2 := by nlinarith
        nlinarith
      · rw [hl2]
        have hsq : (1 - t) ^ 2 ≤ 1 := by nlinarith
        nlinarith
    have hu_locMax_p : IsLocalMax u p := by
      filter_upwards [φ.open_target.mem_nhds (hcb_sub hpK.1)] with z hz
      have hup : u p = Mmax := hpK.2
      rw [hup]
      exact hu_le z hz
    have hdu_p : fderiv ℝ u p = 0 := hu_locMax_p.fderiv_eq_zero
    have hγ_deriv : HasDerivAt γ (y - p) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - p)).const_add p
    have hw_cd_p : ContDiffAt ℝ ∞ w p :=
      (hu_cd p (hcb_sub hpK.1)).add (contDiffAt_const.mul (hopfBarrier_contDiff y α R).contDiffAt)
    have hw_hasDeriv : HasDerivAt (w ∘ γ) (fderiv ℝ w p (y - p)) 0 := by
      have h0 : γ 0 = p := by simp [γ]
      have hd : HasFDerivAt w (fderiv ℝ w p) (γ 0) := by
        rw [h0]; exact (hw_cd_p.differentiableAt (by simp)).hasFDerivAt
      exact hd.comp_hasDerivAt 0 hγ_deriv
    have hfw_val : fderiv ℝ w p (y - p) = ε * (2 * α * R * Real.exp (-α * R)) := by
      have hdu := ((hu_cd p (hcb_sub hpK.1)).differentiableAt (by simp)).hasFDerivAt
      have hdh := (((hopfBarrier_contDiff y α R).contDiffAt (x := p)).differentiableAt (by simp)).hasFDerivAt
      have hcomb : fderiv ℝ w p = fderiv ℝ u p + ε • fderiv ℝ (hopfBarrier y α R) p :=
        (hdu.fun_add (hdh.const_mul ε)).fderiv
      rw [hcomb, hdu_p, zero_add, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        fderiv_apply_eq_sum]
      congr 1
      simp_rw [fderiv_hopfBarrier_coord, show l2Sq p y = R from rfl]
      dsimp only [R]
      unfold l2Sq
      have hterm : ∀ j : Fin d,
          (y - p) j * (-2 * α * (p j - y j) * Real.exp (-α * ∑ k : Fin d, (p k - y k) ^ 2)) =
          (2 * α * Real.exp (-α * ∑ k : Fin d, (p k - y k) ^ 2)) * (p j - y j) ^ 2 := by
        intro j
        simp only [Pi.sub_apply]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    have hfw_pos : 0 < fderiv ℝ w p (y - p) := by
      rw [hfw_val]
      have hexp := Real.exp_pos (-α * R)
      positivity
    have htend := hw_hasDeriv.tendsto_slope_zero_right
    have hev := htend.eventually (Ioi_mem_nhds hfw_pos)
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 / 2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨t, ht_slope, ht_lt, ht_pos⟩ := (hev.and (hsmall.and self_mem_nhdsWithin)).exists
    have ht_pos' : 0 < t := ht_pos
    have ht_slope' : 0 < t⁻¹ * (w (γ t) - w (γ 0)) := by
      simpa [Function.comp_apply, zero_add, smul_eq_mul] using ht_slope
    have hgt : w (γ 0) < w (γ t) := by
      have hnum : 0 < w (γ t) - w (γ 0) :=
        (mul_pos_iff_of_pos_left (inv_pos.mpr ht_pos')).mp ht_slope'
      linarith
    have hle : w (γ t) ≤ w (γ 0) := by
      have h0 : γ 0 = p := by simp [γ]
      rw [h0]
      exact hw_le_p (γ t) (hγ_Acl t ht_pos'.le ht_lt.le)
    linarith
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  exact ⟨Mmax, fun x => by
    have : x ∈ S := by rw [hS_univ]; trivial
    exact this⟩

end

end OMA.P_wp_quantum_unique_ergodicity_conjecture_R3_H1_R2_H3

theorem OMA.solution : OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R2.H3 :=
  OMA.P_wp_quantum_unique_ergodicity_conjecture_R3_H1_R2_H3.solution_aux
