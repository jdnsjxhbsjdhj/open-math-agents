import OMAReductions.R_mo_294500_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_294500_R1_H4_R1.H2` (Stein-Tomas `L^2` Fourier restriction endpoint).

We decompose the Stein-Tomas theorem for compact curved hypersurfaces in `ℝ^n` (`n ≥ 2`) into
four independent components via the `T T^*` slicing method:
- `H1`: local smooth curved graph cover with strictly monotone gradient and Hausdorff domination.
- `H2`: nondegenerate stationary phase decay `(1 + |τ|)^{-d/2}` in `ℝ^d` (`d ≥ 1`).
- `H3`: 1D Hardy-Littlewood-Sobolev bilinear inequality at the Stein-Tomas exponents.
- `H4`: single-patch `T T^*` Stein-Tomas estimate from stationary phase decay and 1D HLS.
-/

namespace OMA.R_mo_294500_R1_H4_R1_H2_R1

open OMA.S_mo_294500 MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace FourierTransform Topology

private lemma lintegral_biUnion_finset_le {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) (t : Finset β) (s : β → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ x in ⋃ i ∈ t, s i, f x ∂μ ≤ ∑ i ∈ t, ∫⁻ x in s i, f x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hunion : (⋃ i ∈ insert a t, s i) = s a ∪ ⋃ i ∈ t, s i := by
      ext x; simp
    rw [hunion]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

/-- Every point of a compact curved hypersurface has an open neighborhood where the surface
is contained in a smooth graph over its tangent hyperplane, with strictly monotone gradient
and `(n - 1)`-Hausdorff measure dominated by Lebesgue measure on the parameter ball. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ S : Set (Space n), CurvedHypersurface S → ∀ x ∈ S,
    ∃ (V : Set (Space n)) (ι : Space (n - 1) →ₗᵢ[ℝ] Space n) (ν : Space n)
      (φ : Space (n - 1) → ℝ) (r c M : ℝ),
      IsOpen V ∧ x ∈ V ∧ 0 < r ∧ 0 < c ∧ 0 < M ∧
      ‖ν‖ = 1 ∧ (∀ u : Space (n - 1), ⟪ι u, ν⟫ = 0) ∧
      ContDiffOn ℝ ∞ φ (Metric.ball 0 (2 * r)) ∧
      (∀ u ∈ Metric.ball 0 (2 * r), ∀ v ∈ Metric.ball 0 (2 * r),
        c * ‖u - v‖ ≤ ‖fderiv ℝ φ u - fderiv ℝ φ v‖) ∧
      S ∩ V ⊆ (fun u => x + ι u + φ u • ν) '' Metric.ball 0 (r / 2) ∧
      (∀ A : Set (Space n), MeasurableSet A →
        Measure.hausdorffMeasure ((n : ℝ) - 1) (S ∩ V ∩ A) ≤
          ENNReal.ofReal M * volume {u ∈ Metric.ball 0 (r / 2) | x + ι u + φ u • ν ∈ A})

/-- Nondegenerate stationary phase decay in `ℝ^d` (`d ≥ 1`): if `φ` is smooth on `B(0, 2r)`
with `c ‖u - v‖ ≤ ‖Dφ(u) - Dφ(v)‖` and `χ` is smooth with compact support in `B(0, r)`, then
the oscillatory integral decays like `(1 + |τ|)^{-d/2}` uniformly in `y ∈ ℝ^d`. -/
def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (r c : ℝ), 0 < r → 0 < c →
    ∀ (φ χ : Space d → ℝ),
      ContDiffOn ℝ ∞ φ (Metric.ball 0 (2 * r)) →
      (∀ u ∈ Metric.ball 0 (2 * r), ∀ v ∈ Metric.ball 0 (2 * r),
        c * ‖u - v‖ ≤ ‖fderiv ℝ φ u - fderiv ℝ φ v‖) →
      ContDiff ℝ ∞ χ → tsupport χ ⊆ Metric.ball 0 r →
      ∃ C : ℝ, 0 < C ∧ ∀ (y : Space d) (τ : ℝ),
        ‖∫ ξ : Space d,
          Complex.exp (↑(2 * Real.pi * (⟪y, ξ⟫ + τ * φ ξ)) * Complex.I) * (χ ξ : ℂ)‖ ≤
          C * (1 + |τ|) ^ (-(d : ℝ) / 2)

/-- 1D Hardy-Littlewood-Sobolev bilinear inequality at the Stein-Tomas exponents. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let p : ℝ := (2 * ((n : ℝ) + 1)) / ((n : ℝ) + 3)
    let α : ℝ := ((n : ℝ) - 1) / ((n : ℝ) + 1)
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ s : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (|s - t| ^ (-α)) * g t * g s ≤
        ENNReal.ofReal C * (∫⁻ t : ℝ, g t ^ p) ^ (2 / p)

/-- Single-patch Stein-Tomas `L^2` restriction estimate from stationary phase decay and 1D HLS. -/
def H4 : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    ∀ (x₀ : Space (d + 1)) (ι : Space d →ₗᵢ[ℝ] Space (d + 1)) (ν : Space (d + 1))
      (φ : Space d → ℝ) (r : ℝ), 0 < r → ‖ν‖ = 1 → (∀ u : Space d, ⟪ι u, ν⟫ = 0) →
      ContDiffOn ℝ ∞ φ (Metric.ball 0 (2 * r)) →
      ∀ (χ : Space d → ℝ), ContDiff ℝ ∞ χ → (∀ u, 0 ≤ χ u) → (∀ u, χ u ≤ 1) →
        (∀ u ∈ Metric.ball (0 : Space d) (r / 2), χ u = 1) →
        tsupport χ ⊆ Metric.ball 0 r →
        (∃ Csp : ℝ, 0 < Csp ∧ ∀ (y : Space d) (τ : ℝ),
          ‖∫ ξ : Space d,
            Complex.exp (↑(2 * Real.pi * (⟪y, ξ⟫ + τ * φ ξ)) * Complex.I) * (χ ξ : ℂ)‖ ≤
            Csp * (1 + |τ|) ^ (-(d : ℝ) / 2)) →
        (∃ Chls : ℝ, 0 < Chls ∧ ∀ g : ℝ → ℝ≥0∞, Measurable g →
          ∫⁻ s : ℝ, ∫⁻ t : ℝ,
            ENNReal.ofReal (|s - t| ^ (-((d : ℝ) / ((d : ℝ) + 2)))) * g t * g s ≤
            ENNReal.ofReal Chls *
              (∫⁻ t : ℝ, g t ^ ((2 * ((d : ℝ) + 2)) / ((d : ℝ) + 4))) ^
                (2 / ((2 * ((d : ℝ) + 2)) / ((d : ℝ) + 4)))) →
        ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
          ∫⁻ u in Metric.ball (0 : Space d) (r / 2),
            ‖𝓕 (f : Space (d + 1) → ℂ) (x₀ + ι u + φ u • ν)‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal C *
              (eLpNorm (f : Space (d + 1) → ℂ)
                ((2 * (((d + 1 : ℕ) : ℝ≥0∞) + 1)) / (((d + 1 : ℕ) : ℝ≥0∞) + 3)) volume) ^ (2 : ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_294500_R1_H4_R1.H2 := by
  intro hH1 hH2 hH3 hH4 n hn S hS
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd : 1 ≤ d := by omega
  classical
  let p_st : ℝ≥0∞ := (2 * (((d + 1 : ℕ) : ℝ≥0∞) + 1)) / (((d + 1 : ℕ) : ℝ≥0∞) + 3)
  have hChls_d : ∃ Chls : ℝ, 0 < Chls ∧ ∀ g : ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ s : ℝ, ∫⁻ t : ℝ,
        ENNReal.ofReal (|s - t| ^ (-((d : ℝ) / ((d : ℝ) + 2)))) * g t * g s ≤
        ENNReal.ofReal Chls *
          (∫⁻ t : ℝ, g t ^ ((2 * ((d : ℝ) + 2)) / ((d : ℝ) + 4))) ^
            (2 / ((2 * ((d : ℝ) + 2)) / ((d : ℝ) + 4))) := by
    obtain ⟨Chls, hChls_pos, hChls⟩ := hH3 (d + 1) hn
    refine ⟨Chls, hChls_pos, fun g hg => ?_⟩
    have hα : (((d + 1 : ℕ) : ℝ) - 1) / (((d + 1 : ℕ) : ℝ) + 1) = (d : ℝ) / ((d : ℝ) + 2) := by
      push_cast; ring
    have hp : (2 * (((d + 1 : ℕ) : ℝ) + 1)) / (((d + 1 : ℕ) : ℝ) + 3) =
        (2 * ((d : ℝ) + 2)) / ((d : ℝ) + 4) := by
      push_cast; ring
    have hres := hChls g hg
    simpa only [hα, hp] using hres
  have hloc : ∀ x ∈ S, ∃ (V : Set (Space (d + 1))) (C : ℝ),
      IsOpen V ∧ x ∈ V ∧ 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
        ∫⁻ ξ in S ∩ V, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ (2 : ℝ)
          ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)) ≤
          ENNReal.ofReal C * (eLpNorm (f : Space (d + 1) → ℂ) p_st volume) ^ (2 : ℝ) := by
    intro x hx
    obtain ⟨V, ι, ν, φ, r, c, M, hV_open, hxV, hr, hc, hM, hν, horth, hφ_cd, hφ_mono, _hsub, hmeas⟩ :=
      hH1 (d + 1) hn S hS x hx
    let bump : ContDiffBump (0 : Space d) := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
    have htsupp : tsupport (bump : Space d → ℝ) ⊆ Metric.ball 0 r := by
      rw [bump.tsupport_eq]
      exact Metric.closedBall_subset_ball (by dsimp [bump]; linarith)
    have hsp := hH2 d hd r c hr hc φ bump hφ_cd hφ_mono bump.contDiff htsupp
    obtain ⟨Cloc, hCloc_pos, hCloc⟩ := hH4 d hd x ι ν φ r hr hν horth hφ_cd
      bump bump.contDiff (fun _ => bump.nonneg) (fun _ => bump.le_one)
      (fun u hu => bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hu))
      htsupp hsp hChls_d
    refine ⟨V, M * Cloc, hV_open, hxV, mul_pos hM hCloc_pos, fun f => ?_⟩
    let Φ : Space d → Space (d + 1) := fun u => x + ι u + φ u • ν
    let Φ' : Space d → Space (d + 1) := fun u => if u ∈ Metric.ball (0 : Space d) (r / 2) then Φ u else x
    have hΦ_contOn : ContinuousOn Φ (Metric.ball (0 : Space d) (r / 2)) :=
      (continuousOn_const.add ι.continuous.continuousOn).add
        ((hφ_cd.continuousOn.mono (Metric.ball_subset_ball (by linarith))).smul continuousOn_const)
    have hΦ'_meas : Measurable Φ' := by
      refine measurable_of_isOpen fun W hW => ?_
      have hpre : Φ' ⁻¹' W = (Metric.ball (0 : Space d) (r / 2) ∩ Φ ⁻¹' W) ∪
          ((Metric.ball (0 : Space d) (r / 2))ᶜ ∩ {u | x ∈ W}) := by
        ext u
        by_cases hu : u ∈ Metric.ball (0 : Space d) (r / 2)
        · simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
            Set.mem_setOf_eq, Φ', hu, ite_true, true_and, not_true_eq_false, false_and, or_false]
        · simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
            Set.mem_setOf_eq, Φ', hu, ite_false, false_and, not_false_eq_true, true_and, false_or]
      rw [hpre]
      have h1 : IsOpen (Metric.ball (0 : Space d) (r / 2) ∩ Φ ⁻¹' W) :=
        hΦ_contOn.isOpen_inter_preimage Metric.isOpen_ball hW
      have h2 : MeasurableSet ((Metric.ball (0 : Space d) (r / 2))ᶜ ∩ {u : Space d | x ∈ W}) := by
        by_cases hxW : x ∈ W
        · simp [hxW, Metric.isOpen_ball.measurableSet.compl]
        · simp [hxW]
      exact h1.measurableSet.union h2
    let μ₁ : Measure (Space (d + 1)) :=
      (Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)).restrict (S ∩ V)
    let μ₂ : Measure (Space (d + 1)) :=
      ENNReal.ofReal M • Measure.map Φ' (volume.restrict (Metric.ball (0 : Space d) (r / 2)))
    have hμ_le : μ₁ ≤ μ₂ := by
      refine Measure.le_iff.mpr fun A hA => ?_
      simp only [μ₁, μ₂, Measure.restrict_apply hA, Measure.smul_apply, smul_eq_mul,
        Measure.map_apply hΦ'_meas hA, Measure.restrict_apply (hΦ'_meas hA)]
      have hset_eq : Φ' ⁻¹' A ∩ Metric.ball (0 : Space d) (r / 2) =
          {u ∈ Metric.ball (0 : Space d) (r / 2) | Φ u ∈ A} := by
        ext u
        by_cases hu : u ∈ Metric.ball (0 : Space d) (r / 2)
        · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, Φ', hu, ite_true,
            and_true, true_and]
        · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, Φ', hu, ite_false,
            and_false, false_and]
      rw [hset_eq, Set.inter_comm A (S ∩ V)]
      exact hmeas A hA
    have hcont_Ff : Continuous (𝓕 (f : Space (d + 1) → ℂ)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (continuous_inner (𝕜 := ℝ)) f.integrable
    have hmeas_Ff : Measurable (fun ξ : Space (d + 1) => ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ (2 : ℝ)) :=
      (continuous_enorm.comp hcont_Ff).measurable.pow_const (2 : ℝ)
    calc ∫⁻ ξ in S ∩ V, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ (2 : ℝ)
            ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1))
        ≤ ∫⁻ ξ, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ (2 : ℝ) ∂μ₂ := lintegral_mono' hμ_le le_rfl
      _ = ENNReal.ofReal M * ∫⁻ u in Metric.ball (0 : Space d) (r / 2),
            ‖𝓕 (f : Space (d + 1) → ℂ) (Φ' u)‖ₑ ^ (2 : ℝ) := by
          dsimp [μ₂]
          rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hmeas_Ff hΦ'_meas]
      _ = ENNReal.ofReal M * ∫⁻ u in Metric.ball (0 : Space d) (r / 2),
            ‖𝓕 (f : Space (d + 1) → ℂ) (Φ u)‖ₑ ^ (2 : ℝ) := by
          congr 1
          refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u hu => ?_
          dsimp [Φ']
          rw [if_pos hu]
      _ ≤ ENNReal.ofReal M * (ENNReal.ofReal Cloc * (eLpNorm (f : Space (d + 1) → ℂ) p_st volume) ^ (2 : ℝ)) := by
          gcongr
          exact hCloc f
      _ = ENNReal.ofReal (M * Cloc) * (eLpNorm (f : Space (d + 1) → ℂ) p_st volume) ^ (2 : ℝ) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hM.le]
  choose V C hV_open hV_mem hC_pos hC_bound using hloc
  have hcov : S ⊆ ⋃ x : S, V x.1 x.2 := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hV_mem x hx⟩
  obtain ⟨t, ht⟩ := hS.2.1.elim_finite_subcover (fun x : S => V x.1 x.2)
    (fun x => hV_open x.1 x.2) hcov
  have hsub : S ⊆ ⋃ x ∈ t, (S ∩ V x.1 x.2) := by
    intro y hy
    obtain ⟨x, hxt, hyV⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact Set.mem_iUnion₂.mpr ⟨x, hxt, hy, hyV⟩
  let Csum : ℝ := (∑ x ∈ t, C x.1 x.2) + 1
  have hCsum_pos : 0 < Csum := by
    have hnn : 0 ≤ ∑ x ∈ t, C x.1 x.2 := Finset.sum_nonneg fun x _ => (hC_pos x.1 x.2).le
    linarith
  refine ⟨Real.sqrt Csum, Real.sqrt_pos.mpr hCsum_pos, fun f => ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have hsum_le : ∫⁻ ξ in S, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ (2 : ℝ)
        ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)) ≤
      ENNReal.ofReal Csum * (eLpNorm (f : Space (d + 1) → ℂ) p_st volume) ^ (2 : ℝ) := by
    calc ∫⁻ ξ in S, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ (2 : ℝ)
            ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1))
        ≤ ∫⁻ ξ in ⋃ x ∈ t, (S ∩ V x.1 x.2), ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ (2 : ℝ)
            ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)) :=
          lintegral_mono_set hsub
      _ ≤ ∑ x ∈ t, ∫⁻ ξ in S ∩ V x.1 x.2, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ (2 : ℝ)
            ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1)) :=
          lintegral_biUnion_finset_le _ t _ _
      _ ≤ ∑ x ∈ t, ENNReal.ofReal (C x.1 x.2) * (eLpNorm (f : Space (d + 1) → ℂ) p_st volume) ^ (2 : ℝ) :=
          Finset.sum_le_sum fun x _ => hC_bound x.1 x.2 f
      _ = (∑ x ∈ t, ENNReal.ofReal (C x.1 x.2)) * (eLpNorm (f : Space (d + 1) → ℂ) p_st volume) ^ (2 : ℝ) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ENNReal.ofReal Csum * (eLpNorm (f : Space (d + 1) → ℂ) p_st volume) ^ (2 : ℝ) := by
          gcongr
          rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => (hC_pos x.1 x.2).le)]
          exact ENNReal.ofReal_le_ofReal (by dsimp [Csum]; linarith)
  calc (∫⁻ ξ in S, ‖𝓕 (f : Space (d + 1) → ℂ) ξ‖ₑ ^ (2 : ℝ)
          ∂(Measure.hausdorffMeasure (((d + 1 : ℕ) : ℝ) - 1))) ^ ((1 : ℝ) / 2)
      ≤ (ENNReal.ofReal Csum * (eLpNorm (f : Space (d + 1) → ℂ) p_st volume) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
        ENNReal.rpow_le_rpow hsum_le (by norm_num)
    _ = (ENNReal.ofReal Csum) ^ ((1 : ℝ) / 2) *
          ((eLpNorm (f : Space (d + 1) → ℂ) p_st volume) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt Csum) * eLpNorm (f : Space (d + 1) → ℂ) p_st volume := by
        rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hCsum_pos.le (by norm_num),
            ← ENNReal.rpow_mul, show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, ENNReal.rpow_one]

end OMA.R_mo_294500_R1_H4_R1_H2_R1
