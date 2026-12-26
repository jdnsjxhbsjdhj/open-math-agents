import OMAReductions.R_atomic_ionization_energies_convexity_R1

/-!
Exact proof of `atomic-ionization-energies-convexity.R1.H1`:
`∀ Z : ℕ, 1 ≤ Z → 2 * atomEnergy 1 Z ≤ atomEnergy 2 Z`.

Strategy:
1. Regularized Kato/Hardy inequality on `E3 = EuclideanSpace ℝ (Fin 3)`:
   For any `C¹` compactly supported `f : E3 → ℂ`, any `ε > 0`, and any `t > 0`, integrate
   the divergence of `x ↦ (x / √(‖x‖² + ε²)) * ‖f x‖²` (which vanishes by 1D FTC + Fubini).
   Using `div (x / r_ε) = (2 ‖x‖² + 3 ε²) / r_ε³ ≥ 2 / r_ε` and completing the square in each
   coordinate gives
   `∫ (t / r_ε(x)) * ‖f x‖² ≤ (1/2) * ∫ ∑_a ‖∂_a f x‖² + (t²/2) * ∫ ‖f x‖²`.
   Sending `ε_n = 1/(n+1) → 0` via monotone convergence (`lintegral_iSup`) yields both
   integrability of `(t / ‖x‖) * ‖f x‖²` and the sharp bound
   `∫ (t / ‖x‖) * ‖f x‖² ≤ (1/2) * ∫ ∑_a ‖∂_a f x‖² + (t²/2) * ∫ ‖f x‖²`.
2. This yields `BddBelow` (by `-Z²/2`) for the `N = 1` variational set and the single-particle
   bound `atomEnergy 1 Z * ∫ ‖f‖² ≤ (1/2) ∫ ∑_a ‖∂_a f‖² - ∫ (Z/‖x‖) ‖f‖²` for every `C¹`
   compactly supported `f : E3 → ℂ` (even when `∫ ‖f‖² = 0`, where `f ≡ 0`).
3. For any `N = 2` admissible trial function `ψ`, applying (2) to slices in `x 0` and `x 1`
   (and the `t = 1` Kato bound to shifted slices `y ↦ ψ s ![y + x₁, x₁]` for integrability of
   `1 / dist (x 0) (x 1) * ‖ψ s x‖²`), dropping the nonnegative repulsion `1 / dist (x 0) (x 1) ≥ 0`,
   summing over spins, and applying Fubini yields `2 * atomEnergy 1 Z * normSq ψ ≤ kinetic ψ + potential ψ`.
   An explicit antisymmetrized pair of disjoint `ContDiffBump` functions witnesses `S₂.Nonempty`,
   and `le_csInf` closes the theorem.
-/

namespace OMA.Proof_atomic_ionization_energies_convexity_R1_H1

open OMA.S_atomic_ionization_energies_convexity
open OMA.R_atomic_ionization_energies_convexity_R1
open scoped BigOperators ENNReal
open MeasureTheory Set Filter

private noncomputable abbrev e3Basis (a : Fin 3) : E3 := EuclideanSpace.single a (1 : ℝ)

private lemma hcs_norm_sq {X : Type*} [TopologicalSpace X] [T2Space X] {f : X → ℂ} (hs : HasCompactSupport f) :
    HasCompactSupport (fun x => ‖f x‖ ^ 2) :=
  HasCompactSupport.of_support_subset_isCompact hs.isCompact fun x hx => by
    have : f x ≠ 0 := by intro h; exact hx (by simp [h])
    exact subset_tsupport f this

private lemma hcs_comp_zero {X Y Z : Type*} [TopologicalSpace X] [T2Space X] [Zero Y] [Zero Z]
    {f : X → Y} {g : Y → Z} (hs : HasCompactSupport f) (hg : g 0 = 0) :
    HasCompactSupport (fun x => g (f x)) :=
  HasCompactSupport.of_support_subset_isCompact hs.isCompact fun x hx => by
    have : f x ≠ 0 := by intro h; exact hx (by simp [h, hg])
    exact subset_tsupport f this

private noncomputable def rEps (ε : ℝ) (x : E3) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + ε ^ 2)

private lemma rEps_pos {ε : ℝ} (hε : 0 < ε) (x : E3) : 0 < rEps ε x := by
  unfold rEps
  exact Real.sqrt_pos.mpr (by positivity)

private lemma rEps_sq {ε : ℝ} (hε : 0 < ε) (x : E3) : rEps ε x ^ 2 = ‖x‖ ^ 2 + ε ^ 2 := by
  unfold rEps
  exact Real.sq_sqrt (by positivity)

private lemma norm_sq_e3 (x : E3) : ‖x‖ ^ 2 = ∑ a : Fin 3, (x a) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

private lemma integral_deriv_eq_zero_of_compact {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) :
    ∫ t : ℝ, deriv g t = 0 := by
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 0 + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have hzero : ∀ t : ℝ, M ≤ |t| → g t = 0 := by
    intro t ht
    by_contra hne
    have hmem : t ∈ tsupport g := subset_tsupport g hne
    have hball := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hball
    have : R ≤ max R 0 := le_max_left R 0
    linarith
  have hdzero : ∀ t : ℝ, M < |t| → deriv g t = 0 := by
    intro t ht
    have hev : g =ᶠ[nhds t] 0 := by
      have hopen : IsOpen {s : ℝ | M < |s|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds ht] with s hs'
      exact hzero s hs'.le
    rw [hev.deriv_eq, show (0 : ℝ → ℝ) = fun _ => 0 from rfl, deriv_const]
  have hsub : tsupport (deriv g) ⊆ Icc (-M) M := by
    intro t ht
    have : |t| ≤ M := by
      by_contra hgt
      push Not at hgt
      have hopen : IsOpen {s : ℝ | M < |s|} := isOpen_lt continuous_const continuous_abs
      have hev : deriv g =ᶠ[nhds t] 0 := by
        filter_upwards [hopen.mem_nhds hgt] with s hs'
        exact hdzero s hs'
      have hnot : t ∉ tsupport (deriv g) := notMem_tsupport_iff_eventuallyEq.mpr hev
      exact hnot ht
    exact abs_le.mp this
  have hEq : ∫ t : ℝ, deriv g t = ∫ t in Ioc (-M) M, deriv g t := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-M) M)]
    · exact setIntegral_congr_set Ioc_ae_eq_Icc.symm
    · intro t ht
      by_contra hne
      have hmem := hsub (subset_tsupport _ hne)
      exact ht hmem
  rw [hEq, ← intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun t _ => hg.differentiable one_ne_zero t)
    ((hg.continuous_deriv le_rfl).intervalIntegrable _ _)]
  rw [hzero M (by simp [abs_of_pos hM]), hzero (-M) (by simp [abs_of_pos hM]), sub_self]

private noncomputable def e3SplitMeas (a : Fin 3) : E3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) a)

private lemma volume_preserving_e3Split (a : Fin 3) :
    MeasurePreserving (e3SplitMeas a) (volume : Measure E3) (volume.prod volume) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
      (volume : Measure E3) (volume : Measure (Fin 3 → ℝ)) :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) a)
      (volume : Measure (Fin 3 → ℝ)) (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) a
  exact h2.comp h1

private lemma e3Split_symm_eq (a : Fin 3) (y : Fin 2 → ℝ) (t : ℝ) :
    (e3SplitMeas a).symm (t, y) =
      (e3SplitMeas a).symm (0, y) + t • e3Basis a := by
  ext j
  change (a.insertNth (α := fun _ : Fin 3 => ℝ) t y) j =
    (a.insertNth (α := fun _ : Fin 3 => ℝ) 0 y) j + t * (e3Basis a) j
  by_cases hja : j = a
  · subst hja
    simp [Fin.insertNth_apply_same, e3Basis]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hja
    simp [Fin.insertNth_apply_succAbove, e3Basis, Fin.succAbove_ne]

private lemma integral_fderiv_e3_eq_zero {g : E3 → ℝ}
    (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (a : Fin 3) :
    ∫ x : E3, fderiv ℝ g x (e3Basis a) = 0 := by
  let e := e3SplitMeas a
  have hmp := volume_preserving_e3Split a
  have hcont_df : Continuous (fun x : E3 => fderiv ℝ g x (e3Basis a)) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsupp_df : HasCompactSupport (fun x : E3 => fderiv ℝ g x (e3Basis a)) :=
    hcs_comp_zero (g := fun L : E3 →L[ℝ] ℝ => L (e3Basis a)) (hs.fderiv ℝ) rfl
  have hint_df : Integrable (fun x : E3 => fderiv ℝ g x (e3Basis a)) :=
    hcont_df.integrable_of_hasCompactSupport hsupp_df
  have htransfer : ∫ x : E3, fderiv ℝ g x (e3Basis a) =
      ∫ p : ℝ × (Fin 2 → ℝ), fderiv ℝ g (e.symm p) (e3Basis a) ∂(volume.prod volume) := by
    simpa [Function.comp_def] using (hmp.symm.integral_comp e.symm.measurableEmbedding
      (fun x : E3 => fderiv ℝ g x (e3Basis a))).symm
  rw [htransfer, integral_prod_symm]
  · refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    let φ : ℝ → E3 := fun t => e.symm (t, y)
    have hφ_eq : ∀ t : ℝ, φ t = e.symm (0, y) + t • e3Basis a := e3Split_symm_eq a y
    have hφ_diff : ContDiff ℝ 1 φ := by
      have : φ = fun t => e.symm (0, y) + t • e3Basis a := funext hφ_eq
      rw [this]
      exact contDiff_const.add (contDiff_id.smul contDiff_const)
    have hcomp_diff : ContDiff ℝ 1 (g ∘ φ) := hg.comp hφ_diff
    have hcomp_supp : HasCompactSupport (g ∘ φ) := by
      obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall (0 : E3)
      refine HasCompactSupport.intro (isCompact_Icc (a := -(max R 0 + ‖e.symm (0, y)‖))
        (b := max R 0 + ‖e.symm (0, y)‖)) fun t ht => ?_
      change g (φ t) = 0
      by_contra hne
      have hmem := hR (subset_tsupport g hne)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have hnorm : |t| ≤ ‖φ t‖ + ‖e.symm (0, y)‖ := by
        have h1 : t • e3Basis a = φ t - e.symm (0, y) := by rw [hφ_eq t]; abel
        have h2 : ‖t • e3Basis a‖ = |t| := by
          rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
        calc |t| = ‖φ t - e.symm (0, y)‖ := by rw [← h2, h1]
          _ ≤ ‖φ t‖ + ‖e.symm (0, y)‖ := norm_sub_le _ _
      have hRle : R ≤ max R 0 := le_max_left R 0
      have habs : |t| ≤ max R 0 + ‖e.symm (0, y)‖ := by linarith
      exact ht (abs_le.mp habs)
    have hderiv : ∀ t : ℝ, deriv (g ∘ φ) t = fderiv ℝ g (φ t) (e3Basis a) := by
      intro t
      have h1 : HasDerivAt φ (e3Basis a) t := by
        have : φ = fun s => e.symm (0, y) + s • e3Basis a := funext hφ_eq
        rw [this]
        have hd := ((hasDerivAt_id t).smul_const (e3Basis a)).const_add (e.symm (0, y))
        simpa using hd
      have h2 : HasFDerivAt g (fderiv ℝ g (φ t)) (φ t) :=
        (hg.differentiable one_ne_zero (φ t)).hasFDerivAt
      exact (h2.comp_hasDerivAt t h1).deriv
    have hderiv_eq : (fun t => fderiv ℝ g (φ t) (e3Basis a)) = deriv (g ∘ φ) :=
      funext fun t => (hderiv t).symm
    dsimp only
    rw [show (fun x : ℝ => fderiv ℝ g (e.symm (x, y)) (e3Basis a)) = deriv (g ∘ φ) from hderiv_eq]
    exact integral_deriv_eq_zero_of_compact hcomp_diff hcomp_supp
  · exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_df

private lemma hasFDerivAt_coord_e3 (a : Fin 3) (x : E3) :
    HasFDerivAt (fun y : E3 => y a) (EuclideanSpace.proj (𝕜 := ℝ) a) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt

private lemma hasFDerivAt_norm_sq_e3 (x : E3) :
    HasFDerivAt (fun y : E3 => ‖y‖ ^ 2)
      (2 • (innerSL ℝ x)) x := by
  have hfun : (fun y : E3 => ‖y‖ ^ 2) = fun y => ∑ a : Fin 3, (y a) ^ 2 :=
    funext norm_sq_e3
  rw [hfun]
  have hterm : ∀ a : Fin 3, HasFDerivAt (fun y : E3 => (y a) ^ 2)
      ((2 * x a) • EuclideanSpace.proj (𝕜 := ℝ) a) x := fun a => by
    have h := (hasFDerivAt_coord_e3 a x).pow 2
    refine h.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, pow_one,
      Nat.reduceSub]
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun a _ => hterm a
  refine hsum.congr_fderiv ?_
  ext v
  have hsum_v : (∑ i : Fin 3, (2 * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) v =
      ∑ i : Fin 3, ((2 * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) v := by
    have hall : ∀ s : Finset (Fin 3),
        (∑ i ∈ s, (2 * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) v =
        ∑ i ∈ s, ((2 * x i) • EuclideanSpace.proj (𝕜 := ℝ) i) v := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp
    exact hall Finset.univ
  rw [hsum_v]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change 2 * x a * v a = 2 * (v a * x a)
  ring

private lemma hasFDerivAt_rEps {ε : ℝ} (hε : 0 < ε) (x : E3) :
    HasFDerivAt (rEps ε) ((rEps ε x)⁻¹ • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  have h1 : HasFDerivAt (fun y : E3 => ‖y‖ ^ 2 + ε ^ 2) (2 • innerSL ℝ x) x :=
    (hasFDerivAt_norm_sq_e3 x).add_const (ε ^ 2)
  have h2 := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x h1
  refine h2.congr_fderiv ?_
  ext v
  have hsq : Real.sqrt (‖x‖ ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, rEps]
  field_simp

private lemma hasFDerivAt_norm_sq_complex {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (x : E3) :
    HasFDerivAt (fun y : E3 => ‖f y‖ ^ 2)
      (2 • (Complex.reCLM.comp ((starRingEnd ℂ (f x)) • fderiv ℝ f x))) x := by
  have hd : HasFDerivAt f (fderiv ℝ f x) x := (hf.differentiable one_ne_zero x).hasFDerivAt
  have hre : HasFDerivAt (fun y => (f y).re) (Complex.reCLM.comp (fderiv ℝ f x)) x :=
    Complex.reCLM.hasFDerivAt.comp x hd
  have him : HasFDerivAt (fun y => (f y).im) (Complex.imCLM.comp (fderiv ℝ f x)) x :=
    Complex.imCLM.hasFDerivAt.comp x hd
  have hfun : (fun y : E3 => ‖f y‖ ^ 2) = fun y => (f y).re * (f y).re + (f y).im * (f y).im := by
    funext y
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hfun]
  have h := (hre.mul hre).add (him.mul him)
  refine h.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private lemma kato_regularized {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    ∫ x : E3, (t / rEps ε x) * ‖f x‖ ^ 2 ≤
      (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, ‖fderiv ℝ f x (e3Basis a)‖ ^ 2) +
      (t ^ 2 / 2) * ∫ x : E3, ‖f x‖ ^ 2 := by
  let u : Fin 3 → E3 → ℝ := fun a x => x a / rEps ε x
  let G : Fin 3 → E3 → ℝ := fun a x => u a x * ‖f x‖ ^ 2
  have hnsq_smooth : ContDiff ℝ 1 (fun x : E3 => ‖x‖ ^ 2 + ε ^ 2) := by
    have : (fun x : E3 => ‖x‖ ^ 2 + ε ^ 2) = fun x => (∑ a : Fin 3, (x a) ^ 2) + ε ^ 2 :=
      funext fun x => by rw [norm_sq_e3]
    rw [this]
    refine (ContDiff.sum fun a _ => ?_).add contDiff_const
    exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.pow 2
  have hr_smooth : ContDiff ℝ 1 (rEps ε) :=
    hnsq_smooth.sqrt fun x => by positivity
  have hu_smooth : ∀ a : Fin 3, ContDiff ℝ 1 (u a) := fun a =>
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.div hr_smooth fun x => (rEps_pos hε x).ne'
  have hfn_smooth : ContDiff ℝ 1 (fun x : E3 => ‖f x‖ ^ 2) := by
    have : (fun x : E3 => ‖f x‖ ^ 2) = fun x => (f x).re ^ 2 + (f x).im ^ 2 :=
      funext fun x => by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    rw [this]
    exact (Complex.reCLM.contDiff.comp hf).pow 2 |>.add ((Complex.imCLM.contDiff.comp hf).pow 2)
  have hG_smooth : ∀ a : Fin 3, ContDiff ℝ 1 (G a) := fun a =>
    (hu_smooth a).mul hfn_smooth
  have hG_supp : ∀ a : Fin 3, HasCompactSupport (G a) := fun a =>
    (hcs_norm_sq hs).mul_left
  have hdiv_zero : ∫ x : E3, ∑ a : Fin 3, fderiv ℝ (G a) x (e3Basis a) = 0 := by
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun a _ => integral_fderiv_e3_eq_zero (hG_smooth a) (hG_supp a) a
    · intro a _
      exact ((hG_smooth a).continuous_fderiv one_ne_zero |>.clm_apply continuous_const).integrable_of_hasCompactSupport
        (hcs_comp_zero (g := fun L : E3 →L[ℝ] ℝ => L (e3Basis a)) ((hG_supp a).fderiv ℝ) rfl)
  have hpt : ∀ x : E3,
      (t / rEps ε x) * ‖f x‖ ^ 2 ≤
        (1 / 2 : ℝ) * ∑ a : Fin 3, ‖fderiv ℝ f x (e3Basis a)‖ ^ 2 +
        (t ^ 2 / 2) * ‖f x‖ ^ 2 +
        (t / 2) * ∑ a : Fin 3, fderiv ℝ (G a) x (e3Basis a) := by
    intro x
    have hrp : 0 < rEps ε x := rEps_pos hε x
    have hrsq : rEps ε x ^ 2 = ‖x‖ ^ 2 + ε ^ 2 := rEps_sq hε x
    have hfd_a : ∀ a : Fin 3, fderiv ℝ (G a) x (e3Basis a) =
        (1 / rEps ε x - (x a) ^ 2 / rEps ε x ^ 3) * ‖f x‖ ^ 2 +
        2 * u a x * ((f x).re * (fderiv ℝ f x (e3Basis a)).re +
          (f x).im * (fderiv ℝ f x (e3Basis a)).im) := by
      intro a
      have h1 : HasFDerivAt (fun y : E3 => y a) (EuclideanSpace.proj (𝕜 := ℝ) a) x :=
        hasFDerivAt_coord_e3 a x
      have h2 : HasFDerivAt (rEps ε) ((rEps ε x)⁻¹ • innerSL ℝ x) x :=
        hasFDerivAt_rEps hε x
      have h2inv : HasFDerivAt (fun y : E3 => (rEps ε y)⁻¹) _ x :=
        (hasDerivAt_inv hrp.ne').comp_hasFDerivAt x h2
      have h3 : HasFDerivAt (u a)
          (x a • ((-(rEps ε x ^ 2)⁻¹) • ((rEps ε x)⁻¹ • innerSL ℝ x)) +
            (rEps ε x)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) a) x := by
        have : u a = fun y => y a * (rEps ε y)⁻¹ := funext fun y => div_eq_mul_inv _ _
        rw [this]
        exact h1.mul h2inv
      have h4 := hasFDerivAt_norm_sq_complex hf x
      have h5 := h3.mul h4
      change (fderiv ℝ (u a * fun y => ‖f y‖ ^ 2) x) (e3Basis a) = _
      rw [h5.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        e3Basis, innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial,
        Complex.reCLM_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        u, one_mul]
      have he3 : (EuclideanSpace.proj (𝕜 := ℝ) a) (EuclideanSpace.single a (1 : ℝ)) = 1 := by simp
      rw [he3]
      have hne : rEps ε x ≠ 0 := hrp.ne'
      field_simp
      ring
    have hdiv_ge : 2 / rEps ε x ≤ ∑ a : Fin 3, (1 / rEps ε x - (x a) ^ 2 / rEps ε x ^ 3) := by
      have hsum : ∑ a : Fin 3, (1 / rEps ε x - (x a) ^ 2 / rEps ε x ^ 3) =
          3 / rEps ε x - (∑ a : Fin 3, (x a) ^ 2) / rEps ε x ^ 3 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.sum_div]
        push_cast; ring
      rw [hsum, ← norm_sq_e3 x]
      have hpos3 : 0 < rEps ε x ^ 3 := pow_pos hrp 3
      rw [div_le_iff₀ hrp]
      have : (3 / rEps ε x - ‖x‖ ^ 2 / rEps ε x ^ 3) * rEps ε x =
          3 - ‖x‖ ^ 2 / rEps ε x ^ 2 := by
        have hne : rEps ε x ≠ 0 := hrp.ne'
        field_simp
      rw [this]
      have hle1 : ‖x‖ ^ 2 / rEps ε x ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hrp), hrsq]
        linarith [sq_nonneg ε]
      linarith
    have hcs_a : ∀ a : Fin 3,
        -t * (u a x) ^ 2 * ‖f x‖ ^ 2 - t⁻¹ * ‖fderiv ℝ f x (e3Basis a)‖ ^ 2 ≤
          2 * u a x * ((f x).re * (fderiv ℝ f x (e3Basis a)).re +
            (f x).im * (fderiv ℝ f x (e3Basis a)).im) := by
      intro a
      set df := fderiv ℝ f x (e3Basis a)
      have hre : 0 ≤ (t * u a x * (f x).re + df.re) ^ 2 := sq_nonneg _
      have him : 0 ≤ (t * u a x * (f x).im + df.im) ^ 2 := sq_nonneg _
      have hsum_sq : ‖f x‖ ^ 2 = (f x).re ^ 2 + (f x).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      have hsum_df : ‖df‖ ^ 2 = df.re ^ 2 + df.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      rw [hsum_sq, hsum_df]
      have ht_ne : t ≠ 0 := ht.ne'
      have hmul : 0 ≤ t⁻¹ * ((t * u a x * (f x).re + df.re) ^ 2 +
          (t * u a x * (f x).im + df.im) ^ 2) := by positivity
      have hexp : t⁻¹ * ((t * u a x * (f x).re + df.re) ^ 2 +
          (t * u a x * (f x).im + df.im) ^ 2) =
          t * (u a x) ^ 2 * ((f x).re ^ 2 + (f x).im ^ 2) +
          t⁻¹ * (df.re ^ 2 + df.im ^ 2) +
          2 * u a x * ((f x).re * df.re + (f x).im * df.im) := by
        field_simp; ring
      linarith
    have hu_sq_sum : ∑ a : Fin 3, (u a x) ^ 2 ≤ 1 := by
      have hsum : ∑ a : Fin 3, (u a x) ^ 2 = (∑ a : Fin 3, (x a) ^ 2) / rEps ε x ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [u]; rw [div_pow]
      rw [hsum, ← norm_sq_e3 x, div_le_one (sq_pos_of_pos hrp), hrsq]
      linarith [sq_nonneg ε]
    have hsum_ge :
        (2 / rEps ε x - t) * ‖f x‖ ^ 2 - t⁻¹ * ∑ a : Fin 3, ‖fderiv ℝ f x (e3Basis a)‖ ^ 2 ≤
        ∑ a : Fin 3, fderiv ℝ (G a) x (e3Basis a) := by
      simp_rw [hfd_a, Finset.sum_add_distrib, ← Finset.sum_mul]
      have h1 : (2 / rEps ε x) * ‖f x‖ ^ 2 ≤
          (∑ a : Fin 3, (1 / rEps ε x - (x a) ^ 2 / rEps ε x ^ 3)) * ‖f x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hdiv_ge (sq_nonneg _)
      have h2 : ∑ a : Fin 3, (-t * (u a x) ^ 2 * ‖f x‖ ^ 2 - t⁻¹ * ‖fderiv ℝ f x (e3Basis a)‖ ^ 2) ≤
          ∑ a : Fin 3, 2 * u a x * ((f x).re * (fderiv ℝ f x (e3Basis a)).re +
            (f x).im * (fderiv ℝ f x (e3Basis a)).im) :=
        Finset.sum_le_sum fun a _ => hcs_a a
      have h2_eq : ∑ a : Fin 3, (-t * (u a x) ^ 2 * ‖f x‖ ^ 2 - t⁻¹ * ‖fderiv ℝ f x (e3Basis a)‖ ^ 2) =
          -t * (∑ a : Fin 3, (u a x) ^ 2) * ‖f x‖ ^ 2 -
          t⁻¹ * ∑ a : Fin 3, ‖fderiv ℝ f x (e3Basis a)‖ ^ 2 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [h2_eq] at h2
      have h3 : -t * ‖f x‖ ^ 2 ≤ -t * (∑ a : Fin 3, (u a x) ^ 2) * ‖f x‖ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hu_sq_sum ht.le, sq_nonneg ‖f x‖]
      linarith
    have hm := mul_le_mul_of_nonneg_left hsum_ge (by linarith : 0 ≤ t / 2)
    have ht_ne : t ≠ 0 := ht.ne'
    have hsimp : (t / 2) * ((2 / rEps ε x - t) * ‖f x‖ ^ 2 -
        t⁻¹ * ∑ a : Fin 3, ‖fderiv ℝ f x (e3Basis a)‖ ^ 2) =
        (t / rEps ε x) * ‖f x‖ ^ 2 - (t ^ 2 / 2) * ‖f x‖ ^ 2 -
        (1 / 2 : ℝ) * ∑ a : Fin 3, ‖fderiv ℝ f x (e3Basis a)‖ ^ 2 := by
      field_simp
    linarith
  have hint_lhs : Integrable (fun x : E3 => (t / rEps ε x) * ‖f x‖ ^ 2) :=
    ((continuous_const.div (hr_smooth.continuous) fun x => (rEps_pos hε x).ne').mul
      hfn_smooth.continuous).integrable_of_hasCompactSupport
      ((hcs_norm_sq hs).mul_left)
  have hint_df : Integrable (fun x : E3 => ∑ a : Fin 3, ‖fderiv ℝ f x (e3Basis a)‖ ^ 2) :=
    integrable_finsetSum _ fun a _ =>
      (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2).integrable_of_hasCompactSupport
        (hcs_norm_sq (hcs_comp_zero (g := fun L : E3 →L[ℝ] ℂ => L (e3Basis a)) (hs.fderiv ℝ) rfl))
  have hint_f : Integrable (fun x : E3 => ‖f x‖ ^ 2) :=
    hfn_smooth.continuous.integrable_of_hasCompactSupport (hcs_norm_sq hs)
  have hint_div : Integrable (fun x : E3 => ∑ a : Fin 3, fderiv ℝ (G a) x (e3Basis a)) :=
    integrable_finsetSum _ fun a _ =>
      ((hG_smooth a).continuous_fderiv one_ne_zero |>.clm_apply continuous_const).integrable_of_hasCompactSupport
        (hcs_comp_zero (g := fun L : E3 →L[ℝ] ℝ => L (e3Basis a)) ((hG_supp a).fderiv ℝ) rfl)
  have h1 := hint_df.const_mul (1 / 2 : ℝ)
  have h2 := hint_f.const_mul (t ^ 2 / 2)
  have h3 := hint_div.const_mul (t / 2)
  have hint_rhs : Integrable (fun x : E3 =>
      (1 / 2 : ℝ) * ∑ a : Fin 3, ‖fderiv ℝ f x (e3Basis a)‖ ^ 2 +
      (t ^ 2 / 2) * ‖f x‖ ^ 2 +
      (t / 2) * ∑ a : Fin 3, fderiv ℝ (G a) x (e3Basis a)) :=
    (h1.add h2).add h3
  have hle := integral_mono hint_lhs hint_rhs hpt
  rw [integral_add (f := fun x : E3 => (1 / 2 : ℝ) * ∑ a : Fin 3, ‖fderiv ℝ f x (e3Basis a)‖ ^ 2 + (t ^ 2 / 2) * ‖f x‖ ^ 2)
        (g := fun x : E3 => (t / 2) * ∑ a : Fin 3, fderiv ℝ (G a) x (e3Basis a))
        (h1.add h2) h3,
      integral_add (f := fun x : E3 => (1 / 2 : ℝ) * ∑ a : Fin 3, ‖fderiv ℝ f x (e3Basis a)‖ ^ 2)
        (g := fun x : E3 => (t ^ 2 / 2) * ‖f x‖ ^ 2)
        h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul, hdiv_zero, mul_zero, add_zero] at hle
  exact hle

private lemma kato_hardy_e3 {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E3 => (t / ‖x‖) * ‖f x‖ ^ 2) ∧
    ∫ x : E3, (t / ‖x‖) * ‖f x‖ ^ 2 ≤
      (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, ‖fderiv ℝ f x (e3Basis a)‖ ^ 2) +
      (t ^ 2 / 2) * ∫ x : E3, ‖f x‖ ^ 2 := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by dsimp only [ε]; positivity
  let g : ℕ → E3 → ℝ≥0∞ := fun n x => ENNReal.ofReal ((t / rEps (ε n) x) * ‖f x‖ ^ 2)
  let G : E3 → ℝ≥0∞ := fun x => ENNReal.ofReal ((t / ‖x‖) * ‖f x‖ ^ 2)
  have hmono : Monotone g := by
    intro m n hmn x
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply div_le_div_of_nonneg_left ht.le (rEps_pos (hε_pos n) x)
    apply Real.sqrt_le_sqrt
    have hεle : ε n ≤ ε m := by
      dsimp only [ε]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    nlinarith [hε_pos n, hεle]
  have hmeas : ∀ n : ℕ, Measurable (g n) := by
    intro n
    have hnsq : Continuous (fun x : E3 => ‖x‖ ^ 2 + (ε n) ^ 2) := (continuous_norm.pow 2).add continuous_const
    have hr : Continuous (rEps (ε n)) := hnsq.sqrt
    exact ENNReal.continuous_ofReal.measurable.comp
      ((continuous_const.div hr fun x => (rEps_pos (hε_pos n) x).ne').mul (hf.continuous.norm.pow 2)).measurable
  have hsup_ae : (fun x : E3 => ⨆ n : ℕ, g n x) =ᵐ[volume] G := by
    have hne0 : ∀ᵐ x : E3 ∂volume, x ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hne0] with x hx
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hlim_ε : Tendsto ε atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim_r : Tendsto (fun n => rEps (ε n) x) atTop (nhds ‖x‖) := by
      have h1 : Tendsto (fun n => ‖x‖ ^ 2 + (ε n) ^ 2) atTop (nhds (‖x‖ ^ 2 + 0 ^ 2)) :=
        tendsto_const_nhds.add (hlim_ε.pow 2)
      have h2 := (Real.continuous_sqrt.tendsto (‖x‖ ^ 2 + 0 ^ 2)).comp h1
      simpa only [Function.comp_def, rEps, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq hnorm_pos.le] using h2
    have hlim_g : Tendsto (fun n => g n x) atTop (nhds (G x)) := by
      have h1 : Tendsto (fun n => (t / rEps (ε n) x) * ‖f x‖ ^ 2) atTop
          (nhds ((t / ‖x‖) * ‖f x‖ ^ 2)) :=
        ((tendsto_const_nhds.div hlim_r hnorm_pos.ne').mul tendsto_const_nhds)
      exact (ENNReal.continuous_ofReal.tendsto _).comp h1
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn => hmono hmn x) hlim_g
  let B : ℝ := (1 / 2 : ℝ) * (∫ x : E3, ∑ a : Fin 3, ‖fderiv ℝ f x (e3Basis a)‖ ^ 2) +
      (t ^ 2 / 2) * ∫ x : E3, ‖f x‖ ^ 2
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    have h1 : 0 ≤ ∫ x : E3, ∑ a : Fin 3, ‖fderiv ℝ f x (e3Basis a)‖ ^ 2 :=
      integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∫ x : E3, ‖f x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
    positivity
  have hlint_le : ∫⁻ x : E3, G x ≤ ENNReal.ofReal B := by
    rw [← lintegral_congr_ae hsup_ae, lintegral_iSup hmeas hmono]
    refine iSup_le fun n => ?_
    have hnn : ∀ x : E3, 0 ≤ (t / rEps (ε n) x) * ‖f x‖ ^ 2 := fun x =>
      mul_nonneg (div_nonneg ht.le (rEps_pos (hε_pos n) x).le) (sq_nonneg _)
    have hint_n : Integrable (fun x : E3 => (t / rEps (ε n) x) * ‖f x‖ ^ 2) := by
      have hnsq : Continuous (fun x : E3 => ‖x‖ ^ 2 + (ε n) ^ 2) := (continuous_norm.pow 2).add continuous_const
      exact ((continuous_const.div hnsq.sqrt fun x => (rEps_pos (hε_pos n) x).ne').mul
        (hf.continuous.norm.pow 2)).integrable_of_hasCompactSupport
        ((hcs_norm_sq hs).mul_left)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall hnn)]
    exact ENNReal.ofReal_le_ofReal (kato_regularized hf hs (hε_pos n) ht)
  have hG_nn : ∀ x : E3, 0 ≤ (t / ‖x‖) * ‖f x‖ ^ 2 := fun x =>
    mul_nonneg (div_nonneg ht.le (norm_nonneg x)) (sq_nonneg _)
  have hG_meas : AEStronglyMeasurable (fun x : E3 => (t / ‖x‖) * ‖f x‖ ^ 2) volume :=
    ((continuous_const.measurable.div continuous_norm.measurable).mul
      (hf.continuous.norm.pow 2).measurable).aestronglyMeasurable
  have hint_G : Integrable (fun x : E3 => (t / ‖x‖) * ‖f x‖ ^ 2) := by
    refine ⟨hG_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hG_nn)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_G, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint_G (Eventually.of_forall hG_nn)
  exact (ENNReal.ofReal_le_ofReal_iff hB_nn).mp (hof.symm ▸ hlint_le)

private lemma atomEnergy_one_bddBelow {Z : ℕ} (hZ : 1 ≤ Z) :
    BddBelow {e : ℝ | ∃ φ : (Fin 1 → Fin 2) → (Fin 1 → E3) → ℂ, Admissible φ ∧ normSq φ ≠ 0 ∧
      e = (kinetic φ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) φ) / normSq φ} := by
  refine ⟨-((Z : ℝ) ^ 2 / 2), ?_⟩
  rintro e ⟨φ, ⟨hreg, _⟩, hnz, rfl⟩
  have hnsq_nn : 0 ≤ normSq φ := Finset.sum_nonneg fun s _ => integral_nonneg fun x => sq_nonneg _
  have hnsq_pos : 0 < normSq φ := lt_of_le_of_ne hnsq_nn hnz.symm
  rw [le_div_iff₀ hnsq_pos]
  let mp : (Fin 1 → E3) ≃ᵐ E3 := MeasurableEquiv.funUnique (Fin 1) E3
  have hmp : MeasurePreserving mp volume volume := volume_preserving_funUnique (Fin 1) E3
  have hZpos : 0 < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have hterm : ∀ s : Fin 1 → Fin 2,
      -((Z : ℝ) ^ 2 / 2) * ∫ x : Fin 1 → E3, ‖φ s x‖ ^ 2 ≤
      (∫ x : Fin 1 → E3, (1 / 2 : ℝ) * ∑ i : Fin 1, ∑ a : Fin 3,
        ‖fderiv ℝ (φ s) x (Pi.single i (e3Basis a))‖ ^ 2) +
      (∫ x : Fin 1 → E3, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖φ s x‖ ^ 2) := by
    intro s
    let f : E3 → ℂ := fun y => φ s (mp.symm y)
    have hf_diff : ContDiff ℝ 1 f := by
      have hsym : ContDiff ℝ 1 (mp.symm : E3 → (Fin 1 → E3)) := by
        exact contDiff_pi.mpr fun _ => contDiff_id
      exact (hreg s).1.comp hsym
    have hf_supp : HasCompactSupport f := by
      exact (hreg s).2.comp_homeomorph (Homeomorph.funUnique (Fin 1) E3).symm
    have hns : ∫ x : Fin 1 → E3, ‖φ s x‖ ^ 2 = ∫ y : E3, ‖f y‖ ^ 2 := by
      simpa [f] using (hmp.symm.integral_comp mp.symm.measurableEmbedding
        (fun x : Fin 1 → E3 => ‖φ s x‖ ^ 2)).symm
    have hpot_eq : ∀ x : Fin 1 → E3,
        coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖φ s x‖ ^ 2 =
        -((Z : ℝ) / ‖x 0‖) * ‖φ s x‖ ^ 2 := by
      intro x
      unfold coulomb
      simp [dist_zero_right]
    have hpot : ∫ x : Fin 1 → E3, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖φ s x‖ ^ 2 =
        -∫ y : E3, ((Z : ℝ) / ‖y‖) * ‖f y‖ ^ 2 := by
      simp_rw [hpot_eq, neg_mul, integral_neg]
      congr 1
      simpa [f, mp] using (hmp.symm.integral_comp mp.symm.measurableEmbedding
        (fun x : Fin 1 → E3 => ((Z : ℝ) / ‖x 0‖) * ‖φ s x‖ ^ 2)).symm
    have hkin : ∫ x : Fin 1 → E3, (1 / 2 : ℝ) * ∑ i : Fin 1, ∑ a : Fin 3,
          ‖fderiv ℝ (φ s) x (Pi.single i (e3Basis a))‖ ^ 2 =
        (1 / 2 : ℝ) * ∫ y : E3, ∑ a : Fin 3, ‖fderiv ℝ f y (e3Basis a)‖ ^ 2 := by
      rw [integral_const_mul]
      congr 1
      have hfd : ∀ (y : E3) (a : Fin 3),
          fderiv ℝ f y (e3Basis a) = fderiv ℝ (φ s) (mp.symm y) (Pi.single 0 (e3Basis a)) := by
        intro y a
        let L : E3 →L[ℝ] (Fin 1 → E3) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E3
        have h1 : f = (φ s) ∘ L := rfl
        have h2 : HasFDerivAt f ((fderiv ℝ (φ s) (L y)).comp L) y :=
          (((hreg s).1.differentiable one_ne_zero (L y)).hasFDerivAt).comp y L.hasFDerivAt
        rw [h2.fderiv]
        change fderiv ℝ (φ s) (mp.symm y) (fun _ => e3Basis a) = _
        congr 1; ext i; fin_cases i; simp
      have hsub : ∀ x : Fin 1 → E3,
          ∑ i : Fin 1, ∑ a : Fin 3, ‖fderiv ℝ (φ s) x (Pi.single i (e3Basis a))‖ ^ 2 =
          ∑ a : Fin 3, ‖fderiv ℝ (φ s) x (Pi.single 0 (e3Basis a))‖ ^ 2 := by
        intro x; simp
      simp_rw [hsub]
      simpa [hfd] using (hmp.symm.integral_comp mp.symm.measurableEmbedding
        (fun x : Fin 1 → E3 => ∑ a : Fin 3, ‖fderiv ℝ (φ s) x (Pi.single 0 (e3Basis a))‖ ^ 2)).symm
    rw [hns, hpot, hkin]
    linarith [(kato_hardy_e3 hf_diff hf_supp hZpos).2]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hterm s
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  exact hsum

private lemma atomEnergy_one_le_single {Z : ℕ} (hZ : 1 ≤ Z)
    {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    atomEnergy 1 Z * ∫ y : E3, ‖f y‖ ^ 2 ≤
      (1 / 2 : ℝ) * (∫ y : E3, ∑ a : Fin 3, ‖fderiv ℝ f y (e3Basis a)‖ ^ 2) -
      ∫ y : E3, ((Z : ℝ) / ‖y‖) * ‖f y‖ ^ 2 := by
  by_cases hnz : (∫ y : E3, ‖f y‖ ^ 2) = 0
  · have hae : (fun y : E3 => ‖f y‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
        ((hf.continuous.norm.pow 2).integrable_of_hasCompactSupport (hcs_norm_sq hs))).mp hnz
    have hfz : f = 0 := by
      have hc : Continuous (fun y : E3 => ‖f y‖ ^ 2) := hf.continuous.norm.pow 2
      have hall : ∀ y : E3, ‖f y‖ ^ 2 = 0 :=
        congrFun (Measure.eq_of_ae_eq hae hc continuous_const)
      funext y
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hall y))
    subst hfz
    simp
  · let φ : (Fin 1 → Fin 2) → (Fin 1 → E3) → ℂ := fun s x => if s 0 = 0 then f (x 0) else 0
    have hAdm : Admissible φ := by
      refine ⟨fun s => ?_, fun σ s x => ?_⟩
      · dsimp only [φ]
        by_cases h : s 0 = 0
        · simp only [h, if_true]
          refine ⟨hf.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => E3) 0).contDiff, ?_⟩
          exact hs.comp_homeomorph (Homeomorph.funUnique (Fin 1) E3)
        · simp only [h, if_false]
          exact ⟨contDiff_const, HasCompactSupport.zero⟩
      · have hσ : σ = 1 := Subsingleton.elim _ _
        subst hσ; simp
    let mp : (Fin 1 → E3) ≃ᵐ E3 := MeasurableEquiv.funUnique (Fin 1) E3
    have hmp : MeasurePreserving mp volume volume := volume_preserving_funUnique (Fin 1) E3
    have hspin_sum : ∀ g : (Fin 1 → Fin 2) → ℝ,
        (∀ s, s 0 ≠ 0 → g s = 0) →
        ∑ s : Fin 1 → Fin 2, g s = g (fun _ => 0) := by
      intro g hg
      rw [Finset.sum_eq_single (fun _ => 0)]
      · intro s _ hs'
        apply hg s
        intro h0; apply hs'; funext i; fin_cases i; exact h0
      · simp
    have hnsq : normSq φ = ∫ y : E3, ‖f y‖ ^ 2 := by
      unfold normSq
      rw [hspin_sum]
      · simpa [φ, mp] using (hmp.symm.integral_comp mp.symm.measurableEmbedding
          (fun x : Fin 1 → E3 => ‖f (x 0)‖ ^ 2)).symm
      · intro s hs'; simp [φ, hs']
    have hkin : kinetic φ = (1 / 2 : ℝ) * ∫ y : E3, ∑ a : Fin 3, ‖fderiv ℝ f y (e3Basis a)‖ ^ 2 := by
      unfold kinetic
      rw [hspin_sum]
      · simp only [φ, if_true]
        rw [integral_const_mul]
        congr 1
        have hfd : ∀ (x : Fin 1 → E3) (a : Fin 3),
            fderiv ℝ (fun z : Fin 1 → E3 => f (z 0)) x (Pi.single 0 (e3Basis a)) =
            fderiv ℝ f (x 0) (e3Basis a) := by
          intro x a
          let p0 : (Fin 1 → E3) →L[ℝ] E3 := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)
          have h1 : HasFDerivAt (f ∘ p0) ((fderiv ℝ f (p0 x)).comp p0) x :=
            (hf.differentiable one_ne_zero (p0 x)).hasFDerivAt.comp x p0.hasFDerivAt
          change fderiv ℝ (f ∘ p0) x (Pi.single 0 (e3Basis a)) = _
          rw [h1.fderiv]
          simp [p0]
        have hsum_i : ∀ x : Fin 1 → E3,
            ∑ i : Fin 1, ∑ a : Fin 3, ‖fderiv ℝ (fun z : Fin 1 → E3 => f (z 0)) x (Pi.single i (e3Basis a))‖ ^ 2 =
            ∑ a : Fin 3, ‖fderiv ℝ f (x 0) (e3Basis a)‖ ^ 2 := by
          intro x; simp [hfd]
        simp_rw [hsum_i]
        simpa [mp] using (hmp.symm.integral_comp mp.symm.measurableEmbedding
          (fun x : Fin 1 → E3 => ∑ a : Fin 3, ‖fderiv ℝ f (x 0) (e3Basis a)‖ ^ 2)).symm
      · intro s hs'
        have hz : φ s = 0 := funext fun x => by simp [φ, hs']
        simp [hz]
    have hpot : potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) φ =
        -∫ y : E3, ((Z : ℝ) / ‖y‖) * ‖f y‖ ^ 2 := by
      unfold potential
      rw [hspin_sum]
      · have heq : ∀ x : Fin 1 → E3,
            coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖φ (fun _ => 0) x‖ ^ 2 =
            -(((Z : ℝ) / ‖x 0‖) * ‖f (x 0)‖ ^ 2) := by
          intro x; unfold coulomb; simp [φ, dist_zero_right]
        simp_rw [heq, integral_neg]
        congr 1
        simpa [mp] using (hmp.symm.integral_comp mp.symm.measurableEmbedding
          (fun x : Fin 1 → E3 => ((Z : ℝ) / ‖x 0‖) * ‖f (x 0)‖ ^ 2)).symm
      · intro s hs'; simp [φ, hs']
    have hmem : (kinetic φ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) φ) / normSq φ ∈
        {e : ℝ | ∃ φ : (Fin 1 → Fin 2) → (Fin 1 → E3) → ℂ, Admissible φ ∧ normSq φ ≠ 0 ∧
          e = (kinetic φ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) φ) / normSq φ} :=
      ⟨φ, hAdm, hnsq.symm ▸ hnz, rfl⟩
    have hle := csInf_le (atomEnergy_one_bddBelow hZ) hmem
    have hnsq_pos : 0 < ∫ y : E3, ‖f y‖ ^ 2 :=
      lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) (Ne.symm hnz)
    have hle' : atomEnergy 1 Z ≤
        ((1 / 2 : ℝ) * (∫ y : E3, ∑ a : Fin 3, ‖fderiv ℝ f y (e3Basis a)‖ ^ 2) -
        ∫ y : E3, ((Z : ℝ) / ‖y‖) * ‖f y‖ ^ 2) / ∫ y : E3, ‖f y‖ ^ 2 := by
      have h1 : atomEnergy 1 Z ≤
          (kinetic φ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) φ) / normSq φ := hle
      rw [hkin, hpot, hnsq] at h1
      exact h1.trans_eq (by ring)
    exact (le_div_iff₀ hnsq_pos).mp hle'

private lemma two_electron_nonempty :
    {e : ℝ | ∃ ψ : (Fin 2 → Fin 2) → (Fin 2 → E3) → ℂ, Admissible ψ ∧ normSq ψ ≠ 0 ∧
      e = (kinetic ψ + potential (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 0) ψ) / normSq ψ}.Nonempty := by
  let b0 : ContDiffBump (0 : E3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let c1 : E3 := (4 : ℝ) • e3Basis 0
  let b1 : ContDiffBump c1 := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let g : (Fin 2 → E3) → ℂ := fun x =>
    ((b0 (x 0) * b1 (x 1) - b0 (x 1) * b1 (x 0) : ℝ) : ℂ)
  let ψ : (Fin 2 → Fin 2) → (Fin 2 → E3) → ℂ := fun s x =>
    if s 0 = 0 ∧ s 1 = 0 then g x else 0
  have hg_smooth : ContDiff ℝ 1 g := by
    refine Complex.ofRealCLM.contDiff.comp ?_
    have hp0 : ContDiff ℝ 1 (fun x : Fin 2 → E3 => x 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => E3) 0).contDiff
    have hp1 : ContDiff ℝ 1 (fun x : Fin 2 → E3 => x 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => E3) 1).contDiff
    exact (((b0.contDiff (n := 1)).comp hp0).mul ((b1.contDiff (n := 1)).comp hp1)).sub
      (((b0.contDiff (n := 1)).comp hp1).mul ((b1.contDiff (n := 1)).comp hp0))
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.intro
      (isCompact_univ_pi fun _ : Fin 2 => isCompact_closedBall (0 : E3) 5) fun x hx => ?_
    have hnot : ∃ i : Fin 2, 5 < ‖x i‖ := by
      by_contra h
      push Not at h
      exact hx fun i _ => by rw [Metric.mem_closedBall, dist_zero_right]; exact h i
    have hb0_zero : ∀ y : E3, 1 ≤ ‖y‖ → b0 y = 0 := fun y hy =>
      b0.zero_of_le_dist (by simpa [b0, dist_zero_right] using hy)
    have hb1_zero : ∀ y : E3, 5 ≤ ‖y‖ → b1 y = 0 := by
      intro y hy
      apply b1.zero_of_le_dist
      have hc1 : ‖c1‖ = 4 := by
        dsimp only [c1]
        rw [norm_smul, Real.norm_ofNat, PiLp.norm_single, norm_one, mul_one]
      have : ‖y‖ - ‖c1‖ ≤ dist y c1 := by
        rw [dist_eq_norm]; exact norm_sub_norm_le y c1
      linarith
    rcases hnot with ⟨i, hi⟩
    fin_cases i
    · have h0 : 5 < ‖x 0‖ := hi
      simp [g, hb0_zero (x 0) (by linarith), hb1_zero (x 0) h0.le]
    · have h1 : 5 < ‖x 1‖ := hi
      simp [g, hb0_zero (x 1) (by linarith), hb1_zero (x 1) h1.le]
  have hAdm : Admissible ψ := by
    refine ⟨fun s => ?_, fun σ s x => ?_⟩
    · dsimp only [ψ]
      split_ifs
      · exact ⟨hg_smooth, hg_supp⟩
      · exact ⟨contDiff_const, HasCompactSupport.zero⟩
    · have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by
        have hcard : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1 := by decide
        exact hcard σ
      rcases hσ with rfl | rfl
      · simp
      · have hsign : (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) = -1 := by decide
        rw [hsign]
        dsimp only [ψ]
        have hcond : ((s ∘ Equiv.swap 0 1) 0 = 0 ∧ (s ∘ Equiv.swap 0 1) 1 = 0) ↔
            (s 0 = 0 ∧ s 1 = 0) := by
          simp [Equiv.swap_apply_left, Equiv.swap_apply_right, and_comm]
        simp only [hcond]
        split_ifs
        · dsimp only [g]
          simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
          push_cast; ring
        · simp
  have hnz : normSq ψ ≠ 0 := by
    have hpos_val : 0 < ‖g (fun i => if i = 0 then 0 else c1)‖ ^ 2 := by
      have hc1 : ‖c1‖ = 4 := by
        dsimp only [c1]
        rw [norm_smul, Real.norm_ofNat, PiLp.norm_single, norm_one, mul_one]
      have hb0_0 : b0 0 = 1 := b0.one_of_mem_closedBall (by simp [b0])
      have hb1_1 : b1 c1 = 1 := b1.one_of_mem_closedBall (by simp [b1])
      have hb0_1 : b0 c1 = 0 := b0.zero_of_le_dist (by change (1 : ℝ) ≤ dist c1 0; rw [dist_zero_right, hc1]; norm_num)
      have hb1_0 : b1 0 = 0 := b1.zero_of_le_dist (by change (1 : ℝ) ≤ dist (0 : E3) c1; rw [dist_zero_left, hc1]; norm_num)
      simp [g, hb0_0, hb1_1, hb0_1, hb1_0]
    have hcont : Continuous (fun x : Fin 2 → E3 => ‖g x‖ ^ 2) := hg_smooth.continuous.norm.pow 2
    have hpos_int : 0 < ∫ x : Fin 2 → E3, ‖g x‖ ^ 2 := by
      rw [integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _)
        (hcont.integrable_of_hasCompactSupport (hcs_norm_sq hg_supp))]
      refine IsOpen.measure_pos volume ?_ ⟨fun i => if i = 0 then 0 else c1, ne_of_gt hpos_val⟩
      exact isOpen_ne.preimage hcont
    have hge : ∫ x : Fin 2 → E3, ‖g x‖ ^ 2 ≤ normSq ψ := by
      unfold normSq
      refine (Finset.single_le_sum (f := fun s : Fin 2 → Fin 2 => ∫ x : Fin 2 → E3, ‖ψ s x‖ ^ 2)
        (fun s _ => integral_nonneg fun _ => sq_nonneg _)
        (Finset.mem_univ (fun _ => 0))).trans_eq' ?_
      simp [ψ]
    linarith
  exact ⟨_, ψ, hAdm, hnz, rfl⟩

private lemma two_electron_energy_ge {Z : ℕ} (hZ : 1 ≤ Z)
    {ψ : (Fin 2 → Fin 2) → (Fin 2 → E3) → ℂ} (hAdm : Admissible ψ) :
    2 * atomEnergy 1 Z * normSq ψ ≤
      kinetic ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ := by
  have hZpos : 0 < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
  let e : (Fin 2 → E3) ≃ᵐ E3 × E3 := MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e (volume : Measure (Fin 2 → E3)) (volume.prod volume) :=
    volume_preserving_finTwoArrow E3
  have hspin : ∀ s : Fin 2 → Fin 2,
      2 * atomEnergy 1 Z * (∫ x : Fin 2 → E3, ‖ψ s x‖ ^ 2) ≤
      (∫ x : Fin 2 → E3, (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ a : Fin 3,
        ‖fderiv ℝ (ψ s) x (Pi.single i (e3Basis a))‖ ^ 2) +
      (∫ x : Fin 2 → E3, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2) := by
    intro s
    have hreg := (hAdm.1 s).1
    have hsupp := (hAdm.1 s).2
    let F : E3 × E3 → ℂ := fun p => ψ s (e.symm p)
    have hsym_eq : ∀ p : E3 × E3, e.symm p = ![p.1, p.2] := fun p => by
      funext i; fin_cases i <;> rfl
    have hF_smooth : ContDiff ℝ 1 F := by
      have hs_diff : ContDiff ℝ 1 (e.symm : E3 × E3 → (Fin 2 → E3)) := by
        refine contDiff_pi.mpr fun i => ?_
        fin_cases i
        · exact contDiff_fst
        · exact contDiff_snd
      exact hreg.comp hs_diff
    have hF_supp : HasCompactSupport F :=
      hsupp.comp_homeomorph (Homeomorph.finTwoArrow (X := E3)).symm
    have hF_fd0 : ∀ (x₀ x₁ : E3) (a : Fin 3),
        fderiv ℝ (fun y : E3 => F (y, x₁)) x₀ (e3Basis a) =
        fderiv ℝ (ψ s) (e.symm (x₀, x₁)) (Pi.single 0 (e3Basis a)) := by
      intro x₀ x₁ a
      let ι : E3 →L[ℝ] (Fin 2 → E3) :=
        ContinuousLinearMap.pi fun i => if i = 0 then ContinuousLinearMap.id ℝ E3 else 0
      let c : Fin 2 → E3 := ![0, x₁]
      have hfn : (fun y : E3 => F (y, x₁)) = fun y => ψ s (c + ι y) := by
        funext y; dsimp only [F]; congr 1; funext i; fin_cases i <;> simp [c, ι, hsym_eq]
      rw [hfn]
      have h1 : HasFDerivAt (fun y : E3 => ψ s (c + ι y))
          ((fderiv ℝ (ψ s) (c + ι x₀)).comp ι) x₀ :=
        (hreg.differentiable one_ne_zero (c + ι x₀)).hasFDerivAt.comp x₀ (ι.hasFDerivAt.const_add c)
      rw [h1.fderiv]
      have hpt : c + ι x₀ = e.symm (x₀, x₁) := by funext i; fin_cases i <;> simp [c, ι, hsym_eq]
      rw [hpt]
      exact congrArg (fderiv ℝ (ψ s) (e.symm (x₀, x₁))) (by funext i; fin_cases i <;> simp [ι])
    have hF_fd1 : ∀ (x₀ x₁ : E3) (a : Fin 3),
        fderiv ℝ (fun y : E3 => F (x₀, y)) x₁ (e3Basis a) =
        fderiv ℝ (ψ s) (e.symm (x₀, x₁)) (Pi.single 1 (e3Basis a)) := by
      intro x₀ x₁ a
      let ι : E3 →L[ℝ] (Fin 2 → E3) :=
        ContinuousLinearMap.pi fun i => if i = 1 then ContinuousLinearMap.id ℝ E3 else 0
      let c : Fin 2 → E3 := ![x₀, 0]
      have hfn : (fun y : E3 => F (x₀, y)) = fun y => ψ s (c + ι y) := by
        funext y; dsimp only [F]; congr 1; funext i; fin_cases i <;> simp [c, ι, hsym_eq]
      rw [hfn]
      have h1 : HasFDerivAt (fun y : E3 => ψ s (c + ι y))
          ((fderiv ℝ (ψ s) (c + ι x₁)).comp ι) x₁ :=
        (hreg.differentiable one_ne_zero (c + ι x₁)).hasFDerivAt.comp x₁ (ι.hasFDerivAt.const_add c)
      rw [h1.fderiv]
      have hpt : c + ι x₁ = e.symm (x₀, x₁) := by funext i; fin_cases i <;> simp [c, ι, hsym_eq]
      rw [hpt]
      exact congrArg (fderiv ℝ (ψ s) (e.symm (x₀, x₁))) (by funext i; fin_cases i <;> simp [ι])
    have hslice0_smooth : ∀ x₁ : E3, ContDiff ℝ 1 (fun y : E3 => F (y, x₁)) := fun x₁ =>
      hF_smooth.comp (contDiff_id.prodMk contDiff_const)
    have hslice1_smooth : ∀ x₀ : E3, ContDiff ℝ 1 (fun y : E3 => F (x₀, y)) := fun x₀ =>
      hF_smooth.comp (contDiff_const.prodMk contDiff_id)
    have hslice0_supp : ∀ x₁ : E3, HasCompactSupport (fun y : E3 => F (y, x₁)) := fun x₁ => by
      obtain ⟨R, hR⟩ := hF_supp.isBounded.subset_closedBall (0 : E3 × E3)
      refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) (max R 0)) fun y hy => ?_
      by_contra hne
      have hmem := hR (subset_tsupport F hne)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have : ‖y‖ ≤ ‖(y, x₁)‖ := le_max_left _ _
      exact hy (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [le_max_left R 0])
    have hslice1_supp : ∀ x₀ : E3, HasCompactSupport (fun y : E3 => F (x₀, y)) := fun x₀ => by
      obtain ⟨R, hR⟩ := hF_supp.isBounded.subset_closedBall (0 : E3 × E3)
      refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) (max R 0)) fun y hy => ?_
      by_contra hne
      have hmem := hR (subset_tsupport F hne)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have : ‖y‖ ≤ ‖(x₀, y)‖ := le_max_right _ _
      exact hy (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [le_max_left R 0])
    have hint_Fsq : Integrable (fun p : E3 × E3 => ‖F p‖ ^ 2) (volume.prod volume) :=
      (hF_smooth.continuous.norm.pow 2).integrable_of_hasCompactSupport (hcs_norm_sq hF_supp)
    have hint_kd0 : Integrable (fun p : E3 × E3 =>
        (1 / 2 : ℝ) * ∑ a : Fin 3, ‖fderiv ℝ (ψ s) (e.symm p) (Pi.single 0 (e3Basis a))‖ ^ 2)
        (volume.prod volume) := by
      have hc : Continuous (fun p : E3 × E3 =>
          (1 / 2 : ℝ) * ∑ a : Fin 3, ‖fderiv ℝ (ψ s) (e.symm p) (Pi.single 0 (e3Basis a))‖ ^ 2) :=
        continuous_const.mul (continuous_finsetSum _ fun a _ =>
          (((hreg.continuous_fderiv one_ne_zero).comp (Homeomorph.finTwoArrow (X := E3)).symm.continuous).clm_apply
            continuous_const).norm.pow 2)
      have hs' : HasCompactSupport (fun p : E3 × E3 =>
          (1 / 2 : ℝ) * ∑ a : Fin 3, ‖fderiv ℝ (ψ s) (e.symm p) (Pi.single 0 (e3Basis a))‖ ^ 2) :=
        hcs_comp_zero
          (g := fun L : (Fin 2 → E3) →L[ℝ] ℂ => (1 / 2 : ℝ) * ∑ a : Fin 3, ‖L (Pi.single 0 (e3Basis a))‖ ^ 2)
          ((hsupp.fderiv ℝ).comp_homeomorph (Homeomorph.finTwoArrow (X := E3)).symm)
          (by simp)
      exact hc.integrable_of_hasCompactSupport hs'
    have hint_kd1 : Integrable (fun p : E3 × E3 =>
        (1 / 2 : ℝ) * ∑ a : Fin 3, ‖fderiv ℝ (ψ s) (e.symm p) (Pi.single 1 (e3Basis a))‖ ^ 2)
        (volume.prod volume) := by
      have hc : Continuous (fun p : E3 × E3 =>
          (1 / 2 : ℝ) * ∑ a : Fin 3, ‖fderiv ℝ (ψ s) (e.symm p) (Pi.single 1 (e3Basis a))‖ ^ 2) :=
        continuous_const.mul (continuous_finsetSum _ fun a _ =>
          (((hreg.continuous_fderiv one_ne_zero).comp (Homeomorph.finTwoArrow (X := E3)).symm.continuous).clm_apply
            continuous_const).norm.pow 2)
      have hs' : HasCompactSupport (fun p : E3 × E3 =>
          (1 / 2 : ℝ) * ∑ a : Fin 3, ‖fderiv ℝ (ψ s) (e.symm p) (Pi.single 1 (e3Basis a))‖ ^ 2) :=
        hcs_comp_zero
          (g := fun L : (Fin 2 → E3) →L[ℝ] ℂ => (1 / 2 : ℝ) * ∑ a : Fin 3, ‖L (Pi.single 1 (e3Basis a))‖ ^ 2)
          ((hsupp.fderiv ℝ).comp_homeomorph (Homeomorph.finTwoArrow (X := E3)).symm)
          (by simp)
      exact hc.integrable_of_hasCompactSupport hs'
    have hint_pot0 : Integrable (fun p : E3 × E3 => ((Z : ℝ) / ‖p.1‖) * ‖F p‖ ^ 2)
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : E3 × E3 => ((Z : ℝ) / ‖p.1‖) * ‖F p‖ ^ 2)
          (volume.prod volume) :=
        ((continuous_const.measurable.div (continuous_norm.comp continuous_fst).measurable).mul
          (hF_smooth.continuous.norm.pow 2).measurable).aestronglyMeasurable
      refine ⟨hmeas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (f := fun p : E3 × E3 => ((Z : ℝ) / ‖p.1‖) * ‖F p‖ ^ 2)
        (Eventually.of_forall fun p => mul_nonneg (div_nonneg hZpos.le (norm_nonneg p.1)) (sq_nonneg _))]
      rw [lintegral_prod_symm (fun p : E3 × E3 => ENNReal.ofReal (((Z : ℝ) / ‖p.1‖) * ‖F p‖ ^ 2))
        (ENNReal.measurable_ofReal.comp_aemeasurable
          ((continuous_const.measurable.div (continuous_norm.comp continuous_fst).measurable).mul
            (hF_smooth.continuous.norm.pow 2).measurable).aemeasurable)]
      have hbound : ∀ x₁ : E3,
          ∫⁻ x₀ : E3, ENNReal.ofReal (((Z : ℝ) / ‖x₀‖) * ‖F (x₀, x₁)‖ ^ 2) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) * (∫ x₀ : E3, ∑ a : Fin 3, ‖fderiv ℝ (fun y => F (y, x₁)) x₀ (e3Basis a)‖ ^ 2) +
            ((Z : ℝ) ^ 2 / 2) * ∫ x₀ : E3, ‖F (x₀, x₁)‖ ^ 2) := by
        intro x₁
        obtain ⟨hi, hle⟩ := kato_hardy_e3 (hslice0_smooth x₁) (hslice0_supp x₁) hZpos
        rw [← ofReal_integral_eq_lintegral_ofReal hi
          (Eventually.of_forall fun x₀ => mul_nonneg (div_nonneg hZpos.le (norm_nonneg x₀)) (sq_nonneg _))]
        exact ENNReal.ofReal_le_ofReal hle
      refine (lintegral_mono hbound).trans_lt ?_
      have hrhs_int : Integrable (fun x₁ : E3 =>
          (1 / 2 : ℝ) * (∫ x₀ : E3, ∑ a : Fin 3, ‖fderiv ℝ (fun y => F (y, x₁)) x₀ (e3Basis a)‖ ^ 2) +
          ((Z : ℝ) ^ 2 / 2) * ∫ x₀ : E3, ‖F (x₀, x₁)‖ ^ 2) := by
        have h1 := hint_kd0.integral_prod_right
        have h2 := (hint_Fsq.const_mul ((Z : ℝ) ^ 2 / 2)).integral_prod_right
        refine (h1.add h2).congr (Eventually.of_forall fun x₁ => ?_)
        dsimp only [Pi.add_apply]
        simp_rw [hF_fd0 _ x₁]
        rw [integral_const_mul, integral_const_mul]
      have hnn_rhs : ∀ x₁ : E3, 0 ≤
          (1 / 2 : ℝ) * (∫ x₀ : E3, ∑ a : Fin 3, ‖fderiv ℝ (fun y => F (y, x₁)) x₀ (e3Basis a)‖ ^ 2) +
          ((Z : ℝ) ^ 2 / 2) * ∫ x₀ : E3, ‖F (x₀, x₁)‖ ^ 2 := fun x₁ => by
        have h1 : 0 ≤ ∫ x₀ : E3, ∑ a : Fin 3, ‖fderiv ℝ (fun y => F (y, x₁)) x₀ (e3Basis a)‖ ^ 2 :=
          integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h2 : 0 ≤ ∫ x₀ : E3, ‖F (x₀, x₁)‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
        positivity
      rw [← ofReal_integral_eq_lintegral_ofReal hrhs_int (Eventually.of_forall hnn_rhs)]
      exact ENNReal.ofReal_lt_top
    have hint_pot1 : Integrable (fun p : E3 × E3 => ((Z : ℝ) / ‖p.2‖) * ‖F p‖ ^ 2)
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : E3 × E3 => ((Z : ℝ) / ‖p.2‖) * ‖F p‖ ^ 2)
          (volume.prod volume) :=
        ((continuous_const.measurable.div (continuous_norm.comp continuous_snd).measurable).mul
          (hF_smooth.continuous.norm.pow 2).measurable).aestronglyMeasurable
      refine ⟨hmeas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (f := fun p : E3 × E3 => ((Z : ℝ) / ‖p.2‖) * ‖F p‖ ^ 2)
        (Eventually.of_forall fun p => mul_nonneg (div_nonneg hZpos.le (norm_nonneg p.2)) (sq_nonneg _))]
      rw [lintegral_prod (fun p : E3 × E3 => ENNReal.ofReal (((Z : ℝ) / ‖p.2‖) * ‖F p‖ ^ 2))
        (ENNReal.measurable_ofReal.comp_aemeasurable
          ((continuous_const.measurable.div (continuous_norm.comp continuous_snd).measurable).mul
            (hF_smooth.continuous.norm.pow 2).measurable).aemeasurable)]
      have hbound : ∀ x₀ : E3,
          ∫⁻ x₁ : E3, ENNReal.ofReal (((Z : ℝ) / ‖x₁‖) * ‖F (x₀, x₁)‖ ^ 2) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) * (∫ x₁ : E3, ∑ a : Fin 3, ‖fderiv ℝ (fun y => F (x₀, y)) x₁ (e3Basis a)‖ ^ 2) +
            ((Z : ℝ) ^ 2 / 2) * ∫ x₁ : E3, ‖F (x₀, x₁)‖ ^ 2) := by
        intro x₀
        obtain ⟨hi, hle⟩ := kato_hardy_e3 (hslice1_smooth x₀) (hslice1_supp x₀) hZpos
        rw [← ofReal_integral_eq_lintegral_ofReal hi
          (Eventually.of_forall fun x₁ => mul_nonneg (div_nonneg hZpos.le (norm_nonneg x₁)) (sq_nonneg _))]
        exact ENNReal.ofReal_le_ofReal hle
      refine (lintegral_mono hbound).trans_lt ?_
      have hrhs_int : Integrable (fun x₀ : E3 =>
          (1 / 2 : ℝ) * (∫ x₁ : E3, ∑ a : Fin 3, ‖fderiv ℝ (fun y => F (x₀, y)) x₁ (e3Basis a)‖ ^ 2) +
          ((Z : ℝ) ^ 2 / 2) * ∫ x₁ : E3, ‖F (x₀, x₁)‖ ^ 2) := by
        have h1 := hint_kd1.integral_prod_left
        have h2 := (hint_Fsq.const_mul ((Z : ℝ) ^ 2 / 2)).integral_prod_left
        refine (h1.add h2).congr (Eventually.of_forall fun x₀ => ?_)
        dsimp only [Pi.add_apply]
        simp_rw [hF_fd1 x₀]
        rw [integral_const_mul, integral_const_mul]
      have hnn_rhs : ∀ x₀ : E3, 0 ≤
          (1 / 2 : ℝ) * (∫ x₁ : E3, ∑ a : Fin 3, ‖fderiv ℝ (fun y => F (x₀, y)) x₁ (e3Basis a)‖ ^ 2) +
          ((Z : ℝ) ^ 2 / 2) * ∫ x₁ : E3, ‖F (x₀, x₁)‖ ^ 2 := fun x₀ => by
        have h1 : 0 ≤ ∫ x₁ : E3, ∑ a : Fin 3, ‖fderiv ℝ (fun y => F (x₀, y)) x₁ (e3Basis a)‖ ^ 2 :=
          integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h2 : 0 ≤ ∫ x₁ : E3, ‖F (x₀, x₁)‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
        positivity
      rw [← ofReal_integral_eq_lintegral_ofReal hrhs_int (Eventually.of_forall hnn_rhs)]
      exact ENNReal.ofReal_lt_top
    have hint_rep : Integrable (fun p : E3 × E3 => (1 / dist p.1 p.2) * ‖F p‖ ^ 2)
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : E3 × E3 => (1 / dist p.1 p.2) * ‖F p‖ ^ 2)
          (volume.prod volume) :=
        ((continuous_const.measurable.div (continuous_fst.dist continuous_snd).measurable).mul
          (hF_smooth.continuous.norm.pow 2).measurable).aestronglyMeasurable
      refine ⟨hmeas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (f := fun p : E3 × E3 => (1 / dist p.1 p.2) * ‖F p‖ ^ 2)
        (Eventually.of_forall fun p => mul_nonneg (div_nonneg (by norm_num) dist_nonneg) (sq_nonneg _))]
      rw [lintegral_prod_symm (fun p : E3 × E3 => ENNReal.ofReal ((1 / dist p.1 p.2) * ‖F p‖ ^ 2))
        (ENNReal.measurable_ofReal.comp_aemeasurable
          ((continuous_const.measurable.div (continuous_fst.dist continuous_snd).measurable).mul
            (hF_smooth.continuous.norm.pow 2).measurable).aemeasurable)]
      have hbound : ∀ x₁ : E3,
          ∫⁻ x₀ : E3, ENNReal.ofReal ((1 / dist x₀ x₁) * ‖F (x₀, x₁)‖ ^ 2) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) * (∫ x₀ : E3, ∑ a : Fin 3, ‖fderiv ℝ (fun y => F (y, x₁)) x₀ (e3Basis a)‖ ^ 2) +
            (1 / 2 : ℝ) * ∫ x₀ : E3, ‖F (x₀, x₁)‖ ^ 2) := by
        intro x₁
        let g : E3 → ℂ := fun y => F (y + x₁, x₁)
        have hg_diff : ContDiff ℝ 1 g := (hslice0_smooth x₁).comp (contDiff_id.add contDiff_const)
        have hg_supp : HasCompactSupport g :=
          (hslice0_supp x₁).comp_homeomorph (Homeomorph.addRight x₁)
        obtain ⟨hi, hle⟩ := kato_hardy_e3 hg_diff hg_supp (by norm_num : (0 : ℝ) < 1)
        have hshift := (measurePreserving_add_right (volume : Measure E3) x₁).lintegral_comp
          (f := fun x₀ => ENNReal.ofReal ((1 / dist x₀ x₁) * ‖F (x₀, x₁)‖ ^ 2))
          (ENNReal.measurable_ofReal.comp
            ((continuous_const.measurable.div (continuous_id.dist continuous_const).measurable).mul
              ((hslice0_smooth x₁).continuous.norm.pow 2).measurable))
        rw [← hshift]
        have heq_f : ∀ y : E3, ENNReal.ofReal ((1 / dist (y + x₁) x₁) * ‖F (y + x₁, x₁)‖ ^ 2) =
            ENNReal.ofReal ((1 / ‖y‖) * ‖g y‖ ^ 2) := by
          intro y; simp [g, dist_eq_norm]
        simp_rw [heq_f]
        rw [← ofReal_integral_eq_lintegral_ofReal hi
          (Eventually.of_forall fun y => mul_nonneg (div_nonneg (by norm_num) (norm_nonneg y)) (sq_nonneg _))]
        apply ENNReal.ofReal_le_ofReal
        have hfd_g : ∀ y : E3, ∀ a : Fin 3,
            fderiv ℝ g y (e3Basis a) = fderiv ℝ (fun z => F (z, x₁)) (y + x₁) (e3Basis a) := by
          intro y a
          have h1 : HasFDerivAt g ((fderiv ℝ (fun z => F (z, x₁)) (y + x₁)).comp (ContinuousLinearMap.id ℝ E3)) y := by
            have := ((hslice0_smooth x₁).differentiable one_ne_zero (y + x₁)).hasFDerivAt.comp y
              ((hasFDerivAt_id y).add_const x₁)
            exact this
          rw [h1.fderiv]; rfl
        have hk_eq : ∫ y : E3, ∑ a : Fin 3, ‖fderiv ℝ g y (e3Basis a)‖ ^ 2 =
            ∫ x₀ : E3, ∑ a : Fin 3, ‖fderiv ℝ (fun z => F (z, x₁)) x₀ (e3Basis a)‖ ^ 2 := by
          simp_rw [hfd_g]
          exact integral_add_right_eq_self
            (fun x₀ : E3 => ∑ a : Fin 3, ‖fderiv ℝ (fun z => F (z, x₁)) x₀ (e3Basis a)‖ ^ 2) x₁
        have hn_eq : ∫ y : E3, ‖g y‖ ^ 2 = ∫ x₀ : E3, ‖F (x₀, x₁)‖ ^ 2 :=
          integral_add_right_eq_self (fun x₀ => ‖F (x₀, x₁)‖ ^ 2) x₁
        have h1sq : ((1 : ℝ) ^ 2 / 2) = 1 / 2 := by norm_num
        rw [h1sq, hn_eq] at hle
        rw [show (∫ x : E3, ∑ a : Fin 3, ‖fderiv ℝ g x (e3Basis a)‖ ^ 2) =
            ∫ x₀ : E3, ∑ a : Fin 3, ‖fderiv ℝ (fun z => F (z, x₁)) x₀ (e3Basis a)‖ ^ 2 from hk_eq] at hle
        exact hle
      refine (lintegral_mono hbound).trans_lt ?_
      have hrhs_int : Integrable (fun x₁ : E3 =>
          (1 / 2 : ℝ) * (∫ x₀ : E3, ∑ a : Fin 3, ‖fderiv ℝ (fun y => F (y, x₁)) x₀ (e3Basis a)‖ ^ 2) +
          (1 / 2 : ℝ) * ∫ x₀ : E3, ‖F (x₀, x₁)‖ ^ 2) := by
        have h1 := hint_kd0.integral_prod_right
        have h2 := (hint_Fsq.const_mul (1 / 2 : ℝ)).integral_prod_right
        refine (h1.add h2).congr (Eventually.of_forall fun x₁ => ?_)
        dsimp only [Pi.add_apply]
        simp_rw [hF_fd0 _ x₁]
        rw [integral_const_mul, integral_const_mul]
      have hnn_rhs : ∀ x₁ : E3, 0 ≤
          (1 / 2 : ℝ) * (∫ x₀ : E3, ∑ a : Fin 3, ‖fderiv ℝ (fun y => F (y, x₁)) x₀ (e3Basis a)‖ ^ 2) +
          (1 / 2 : ℝ) * ∫ x₀ : E3, ‖F (x₀, x₁)‖ ^ 2 := fun x₁ => by
        have h1 : 0 ≤ ∫ x₀ : E3, ∑ a : Fin 3, ‖fderiv ℝ (fun y => F (y, x₁)) x₀ (e3Basis a)‖ ^ 2 :=
          integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h2 : 0 ≤ ∫ x₀ : E3, ‖F (x₀, x₁)‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
        positivity
      rw [← ofReal_integral_eq_lintegral_ofReal hrhs_int (Eventually.of_forall hnn_rhs)]
      exact ENNReal.ofReal_lt_top
    have hcoul : ∀ p : E3 × E3,
        coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (e.symm p) * ‖F p‖ ^ 2 =
        -((Z : ℝ) / ‖p.1‖) * ‖F p‖ ^ 2 + -((Z : ℝ) / ‖p.2‖) * ‖F p‖ ^ 2 +
        (1 / dist p.1 p.2) * ‖F p‖ ^ 2 := by
      intro p
      unfold coulomb
      simp [Fin.sum_univ_two, hsym_eq, dist_zero_right]
      ring
    have hns_tr : ∫ x : Fin 2 → E3, ‖ψ s x‖ ^ 2 = ∫ p : E3 × E3, ‖F p‖ ^ 2 ∂(volume.prod volume) :=
      (hmp.symm.integral_comp e.symm.measurableEmbedding (fun x => ‖ψ s x‖ ^ 2)).symm
    have hkin_tr : ∫ x : Fin 2 → E3, (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ a : Fin 3,
          ‖fderiv ℝ (ψ s) x (Pi.single i (e3Basis a))‖ ^ 2 =
        (∫ p : E3 × E3, (1 / 2 : ℝ) * ∑ a : Fin 3, ‖fderiv ℝ (ψ s) (e.symm p) (Pi.single 0 (e3Basis a))‖ ^ 2
          ∂(volume.prod volume)) +
        (∫ p : E3 × E3, (1 / 2 : ℝ) * ∑ a : Fin 3, ‖fderiv ℝ (ψ s) (e.symm p) (Pi.single 1 (e3Basis a))‖ ^ 2
          ∂(volume.prod volume)) := by
      have h1 := (hmp.symm.integral_comp e.symm.measurableEmbedding
        (fun x : Fin 2 → E3 => (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ a : Fin 3,
          ‖fderiv ℝ (ψ s) x (Pi.single i (e3Basis a))‖ ^ 2)).symm
      rw [h1]
      have hsp : ∀ p : E3 × E3,
          (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ a : Fin 3, ‖fderiv ℝ (ψ s) (e.symm p) (Pi.single i (e3Basis a))‖ ^ 2 =
          ((1 / 2 : ℝ) * ∑ a : Fin 3, ‖fderiv ℝ (ψ s) (e.symm p) (Pi.single 0 (e3Basis a))‖ ^ 2) +
          ((1 / 2 : ℝ) * ∑ a : Fin 3, ‖fderiv ℝ (ψ s) (e.symm p) (Pi.single 1 (e3Basis a))‖ ^ 2) := by
        intro p; rw [Fin.sum_univ_two, mul_add]
      simp_rw [hsp]
      exact integral_add hint_kd0 hint_kd1
    have hpot_tr : ∫ x : Fin 2 → E3, coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2 =
        -(∫ p : E3 × E3, ((Z : ℝ) / ‖p.1‖) * ‖F p‖ ^ 2 ∂(volume.prod volume)) -
        (∫ p : E3 × E3, ((Z : ℝ) / ‖p.2‖) * ‖F p‖ ^ 2 ∂(volume.prod volume)) +
        (∫ p : E3 × E3, (1 / dist p.1 p.2) * ‖F p‖ ^ 2 ∂(volume.prod volume)) := by
      have h1 := (hmp.symm.integral_comp e.symm.measurableEmbedding
        (fun x : Fin 2 → E3 => coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) x * ‖ψ s x‖ ^ 2)).symm
      rw [h1]
      rw [show (fun p : E3 × E3 =>
            coulomb (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) (e.symm p) * ‖ψ s (e.symm p)‖ ^ 2) =
          fun p => -(((Z : ℝ) / ‖p.1‖) * ‖F p‖ ^ 2) + -(((Z : ℝ) / ‖p.2‖) * ‖F p‖ ^ 2) +
            (1 / dist p.1 p.2) * ‖F p‖ ^ 2 from funext fun p => by simpa [neg_mul] using hcoul p]
      rw [integral_add (f := fun p : E3 × E3 => -(((Z : ℝ) / ‖p.1‖) * ‖F p‖ ^ 2) + -(((Z : ℝ) / ‖p.2‖) * ‖F p‖ ^ 2))
            (g := fun p : E3 × E3 => (1 / dist p.1 p.2) * ‖F p‖ ^ 2)
            (hint_pot0.neg.add hint_pot1.neg) hint_rep,
        integral_add (f := fun p : E3 × E3 => -(((Z : ℝ) / ‖p.1‖) * ‖F p‖ ^ 2))
            (g := fun p : E3 × E3 => -(((Z : ℝ) / ‖p.2‖) * ‖F p‖ ^ 2))
            hint_pot0.neg hint_pot1.neg]
      simp only [integral_neg, sub_eq_add_neg]
    have hrep_nn : 0 ≤ ∫ p : E3 × E3, (1 / dist p.1 p.2) * ‖F p‖ ^ 2 ∂(volume.prod volume) :=
      integral_nonneg fun p => mul_nonneg (div_nonneg (by norm_num) dist_nonneg) (sq_nonneg _)
    have hbd0 : atomEnergy 1 Z * ∫ p : E3 × E3, ‖F p‖ ^ 2 ∂(volume.prod volume) ≤
        (∫ p : E3 × E3, (1 / 2 : ℝ) * ∑ a : Fin 3, ‖fderiv ℝ (ψ s) (e.symm p) (Pi.single 0 (e3Basis a))‖ ^ 2
          ∂(volume.prod volume)) -
        (∫ p : E3 × E3, ((Z : ℝ) / ‖p.1‖) * ‖F p‖ ^ 2 ∂(volume.prod volume)) := by
      rw [integral_prod_symm _ hint_Fsq, integral_prod_symm _ hint_kd0, integral_prod_symm _ hint_pot0,
        ← integral_const_mul, ← integral_sub hint_kd0.integral_prod_right hint_pot0.integral_prod_right]
      refine integral_mono (hint_Fsq.integral_prod_right.const_mul _)
        (hint_kd0.integral_prod_right.sub hint_pot0.integral_prod_right) fun x₁ => ?_
      have hs0 := atomEnergy_one_le_single hZ (hslice0_smooth x₁) (hslice0_supp x₁)
      simp_rw [hF_fd0 _ x₁] at hs0
      change _ ≤ (∫ x₀ : E3, (1 / 2 : ℝ) * ∑ a : Fin 3, ‖fderiv ℝ (ψ s) (e.symm (x₀, x₁)) (Pi.single 0 (e3Basis a))‖ ^ 2) - _
      rw [integral_const_mul]
      linarith
    have hbd1 : atomEnergy 1 Z * ∫ p : E3 × E3, ‖F p‖ ^ 2 ∂(volume.prod volume) ≤
        (∫ p : E3 × E3, (1 / 2 : ℝ) * ∑ a : Fin 3, ‖fderiv ℝ (ψ s) (e.symm p) (Pi.single 1 (e3Basis a))‖ ^ 2
          ∂(volume.prod volume)) -
        (∫ p : E3 × E3, ((Z : ℝ) / ‖p.2‖) * ‖F p‖ ^ 2 ∂(volume.prod volume)) := by
      rw [integral_prod _ hint_Fsq, integral_prod _ hint_kd1, integral_prod _ hint_pot1,
        ← integral_const_mul, ← integral_sub hint_kd1.integral_prod_left hint_pot1.integral_prod_left]
      refine integral_mono (hint_Fsq.integral_prod_left.const_mul _)
        (hint_kd1.integral_prod_left.sub hint_pot1.integral_prod_left) fun x₀ => ?_
      have hs1 := atomEnergy_one_le_single hZ (hslice1_smooth x₀) (hslice1_supp x₀)
      simp_rw [hF_fd1 x₀] at hs1
      change _ ≤ (∫ x₁ : E3, (1 / 2 : ℝ) * ∑ a : Fin 3, ‖fderiv ℝ (ψ s) (e.symm (x₀, x₁)) (Pi.single 1 (e3Basis a))‖ ^ 2) - _
      rw [integral_const_mul]
      linarith
    rw [hns_tr, hkin_tr, hpot_tr]
    linarith
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hspin s
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  exact hsum

theorem main_H1 : OMA.R_atomic_ionization_energies_convexity_R1.H1 := by
  intro Z hZ
  have hne : {e : ℝ | ∃ ψ : (Fin 2 → Fin 2) → (Fin 2 → E3) → ℂ, Admissible ψ ∧ normSq ψ ≠ 0 ∧
      e = (kinetic ψ + potential (fun _ : Fin 1 => (Z : ℝ)) (fun _ => 0) ψ) / normSq ψ}.Nonempty := by
    obtain ⟨_, ψ, hAdm, hnz, _⟩ := two_electron_nonempty
    exact ⟨_, ψ, hAdm, hnz, rfl⟩
  refine le_csInf hne ?_
  rintro e ⟨ψ, hAdm, hnz, rfl⟩
  have hnsq_pos : 0 < normSq ψ :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hnz.symm
  rw [le_div_iff₀ hnsq_pos]
  exact two_electron_energy_ge hZ hAdm

end OMA.Proof_atomic_ionization_energies_convexity_R1_H1

theorem OMA.solution : OMA.R_atomic_ionization_energies_convexity_R1.H1 :=
  OMA.Proof_atomic_ionization_energies_convexity_R1_H1.main_H1
