import OMAReductions.R_mo_473127_R1

-- Credit: @bigdegenenergy

open MeasureTheory OMA.S_mo_473127
open scoped BigOperators ENNReal ContDiff

private theorem continuous_partial {d : ℕ} {f : E d → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin d) : Continuous (partialDerivative f i) := by
  exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem partial_zero_off {d : ℕ} {f : E d → ℝ} (i : Fin d)
    {s : Set (E d)} (hs : tsupport f ⊆ s) {x : E d} (hx : x ∉ s) :
    partialDerivative f i x = 0 := by
  have hz : fderiv ℝ f x = 0 := by
    by_contra hn
    exact hx (hs (support_fderiv_subset (𝕜 := ℝ) hn))
  simp [partialDerivative, hz]

private theorem weak_gradient_agrees {d : ℕ} {U : Set (E d)} (hU : IsOpen U)
    {u : E d → ℝ} (hu : ContDiff ℝ ∞ u) {g : E d → Fin d → ℝ}
    (hg : IsWeakGradient U u g) (i : Fin d) :
    (fun x => g x i) =ᵐ[volume.restrict U] partialDerivative u i := by
  have hloc : LocallyIntegrableOn (fun x => g x i - partialDerivative u i x) U :=
    (hg.2.1 i).sub ((continuous_partial hu i).locallyIntegrable.locallyIntegrableOn U)
  have hz := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
    intro phi hp hpc hps
    have hcomp := hpc.fderiv_apply (𝕜 := ℝ) (coordinateVector i)
    have h1 : Integrable (fun x => partialDerivative u i x * phi x) :=
      ((continuous_partial hu i).mul hp.continuous).integrable_of_hasCompactSupport
        hpc.mul_left
    have h2 : Integrable (fun x => u x * partialDerivative phi i x) :=
      (hu.continuous.mul (continuous_partial hp i)).integrable_of_hasCompactSupport
        hcomp.mul_left
    have h3 : Integrable (fun x => u x * phi x) :=
      (hu.continuous.mul hp.continuous).integrable_of_hasCompactSupport hpc.mul_left
    have hip := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
      (fun x _ => hu.differentiable (by simp) x)
      (fun x _ => hp.differentiable (by simp) x)
    have ht := hg.2.2 i phi ⟨hp, hpc, hps⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => show u x * partialDerivative phi i x = 0 by
            rw [partial_zero_off i hps hx, mul_zero]),
        setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun x hx => show g x i * phi x = 0 by
            have h : phi x = 0 := by
              by_contra hn
              exact hx (hps (subset_tsupport phi hn))
            rw [h, mul_zero])] at ht
    have heq : (∫ x, g x i * phi x) = ∫ x, partialDerivative u i x * phi x :=
      neg_injective (ht.symm.trans hip)
    have hgi : Integrable (fun x => g x i * phi x) := by
      apply (integrableOn_iff_integrable_of_support_subset (s := tsupport phi) ?_).mp
      · exact ((hg.2.1 i).integrableOn_compact_subset hps hpc).mul_continuousOn
          hp.continuous.continuousOn hpc
      · intro x hx
        by_contra hn
        have h : phi x = 0 := by
          by_contra hh
          exact hn (subset_tsupport phi hh)
        exact hx (by simp [h])
    simp only [smul_eq_mul, mul_sub]
    simp_rw [mul_comm (phi _) (g _ i), mul_comm (phi _) (partialDerivative u i _)]
    rw [integral_sub hgi h1, heq, sub_self])
  filter_upwards [(ae_restrict_iff' hU.measurableSet).2 hz] with x hx
  exact sub_eq_zero.mp hx

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_473127_R1.H1 := by
  classical
  intro d _ U hU hconn A hpos hA u hsol hut hV
  rcases hut with ⟨hu, huc, hus⟩
  rcases hsol with ⟨_, g, hg, _, heqn⟩
  rcases hpos with ⟨c, hc, hco⟩
  let D := partialDerivative u
  let F : E d → ℝ := fun x => ∑ i, ∑ j, A x i j * D j x * D i x
  have hgrad : ∀ᵐ x ∂volume.restrict U, ∀ i, g x i = D i x :=
    ae_all_iff.2 (fun i => weak_gradient_agrees hU hu hg i)
  have henergy : (∫ x in U, F x) = 0 := by
    rw [← heqn u ⟨hu, huc, hus⟩]
    apply integral_congr_ae
    filter_upwards [hgrad] with x hx
    simp [F, D, hx]
  have hint : Integrable F (volume.restrict U) := by
    apply integrable_finsetSum Finset.univ
    intro i _
    apply integrable_finsetSum Finset.univ
    intro j _
    have ha : LocallyIntegrableOn (fun x => A x i j) U := by
      obtain ⟨_, gA, hAweak, _⟩ := hA i j
      exact hAweak.1
    have hK : IntegrableOn (fun x => A x i j * D j x * D i x) (tsupport u) :=
      ((ha.integrableOn_compact_subset hus huc).mul_continuousOn
        (continuous_partial hu j).continuousOn huc).mul_continuousOn
          (continuous_partial hu i).continuousOn huc
    have hsupp : Function.support (fun x => A x i j * D j x * D i x) ⊆ tsupport u := by
      intro x hx
      by_contra hn
      exact hx (by simp [D, partial_zero_off i (Set.Subset.rfl : tsupport u ⊆ tsupport u) hn])
    exact ((integrableOn_iff_integrable_of_support_subset hsupp).mp hK).integrableOn
  have hbound : ∀ᵐ x ∂volume.restrict U, c * (∑ i, (D i x)^2) ≤ F x := by
    filter_upwards [hco] with x hx
    simpa only [F, mul_right_comm] using hx (fun i => D i x)
  have hn : 0 ≤ᵐ[volume.restrict U] F := by
    filter_upwards [hbound] with x hx
    exact (mul_nonneg hc.le (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans hx
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hn hint).1 henergy
  have hDz : ∀ i, (D i) =ᵐ[volume.restrict U] 0 := by
    intro i
    filter_upwards [hzero, hbound] with x hx hb
    have hi : (D i x)^2 ≤ ∑ j, (D j x)^2 :=
      Finset.single_le_sum (f := fun j => (D j x)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hh := (mul_le_mul_of_nonneg_left hi hc.le).trans hb
    change F x = 0 at hx
    rw [hx] at hh
    change D i x = 0
    by_contra hne
    exact (not_lt_of_ge hh) (mul_pos hc (sq_pos_of_ne_zero hne))
  have hDf : ∀ x, fderiv ℝ u x = 0 := by
    intro x
    by_cases hx : x ∈ U
    · ext v
      have hz : ∀ i, fderiv ℝ u x (EuclideanSpace.basisFun (Fin d) ℝ i) = 0 := by
        intro i
        have hh := Measure.eqOn_open_of_ae_eq (g := fun _ => (0 : ℝ)) (hDz i) hU
          (continuous_partial hu i).continuousOn continuous_const.continuousOn hx
        rw [EuclideanSpace.basisFun_apply]
        exact hh
      have he := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
      conv_lhs => rw [← he]
      simp only [map_sum, map_smul, hz, smul_zero, Finset.sum_const_zero,
        ContinuousLinearMap.zero_apply]
    · by_contra hn
      exact hx (hus (support_fderiv_subset (𝕜 := ℝ) hn))
  obtain ⟨V, hVo, ⟨x₀, hx₀⟩, _, hVu⟩ := hV
  have hxz : u x₀ = 0 :=
    Measure.eqOn_open_of_ae_eq (g := fun _ => 0) hVu hVo hu.continuous.continuousOn
      continuous_const.continuousOn hx₀
  exact Filter.Eventually.of_forall (fun x =>
    (is_const_of_fderiv_eq_zero (hu.differentiable (by simp)) hDf x x₀).trans hxz)
