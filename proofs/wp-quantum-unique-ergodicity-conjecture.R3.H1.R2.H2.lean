-- Credit: @longvvy
import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R2

/-!
# Smoothness of `C²` Laplace–Beltrami Eigenfunctions (`wp-quantum-unique-ergodicity-conjecture.R3.H1.R2.H2`)

We prove local elliptic regularity (`C² → C^∞`) for Laplace–Beltrami eigenfunctions on a smoothly
embedded closed Riemannian manifold `M`:
1. **Weak-Form `C²` Coordinate Invariance & Local Divergence-Form Reduction**: Using symmetry of
   mixed partial derivatives and compactly supported test-function integration by parts, we transfer
   the chartwise eigenfunction identity into a single coordinate ball around any `x₀ : M`, rescale,
   and globalize to a smooth uniformly elliptic divergence-form PDE `divOp A u = q * u`.
2. **Bernstein–Ladyzhenskaya `C_c²` `H²` Energy Inequality**: Double integration by parts swaps
   `∫ A_{ij} A_{kl} (∂_i ∂_j ψ)(∂_k ∂_l ψ)` into `∫ A_{ij} A_{kl} (∂_i ∂_k ψ)(∂_j ∂_l ψ)`, bounded
   below via orthogonal spectral diagonalization by `lam₀² ∑_{i,k} ∫ (∂_i ∂_k ψ)²`, and extends
   from `C_c^∞` to `C_c²` by `ContDiffBump.normed` mollification.
3. **Iterated Classical Finite-Difference `H²` Bootstrap**: Every `r`-fold finite difference of a
   `C²` solution remains `C²`, avoiding weak derivatives. Inductive concentric-ball cutoffs yield
   uniform `L²` bounds on `r`-th finite differences as `h → 0⁺` for every `r : ℕ`.
4. **Plancherel + Fourier Multiplier Decay + Fourier Inversion**: Passing to `ℝ^d` Fourier
   transforms via Schwartz Plancherel and Fatou's lemma bounds all polynomial moments of `𝓕 v`,
   whence Fourier inversion (`Continuous.fourierInv_fourier_eq`) and `Real.contDiff_fourier` prove
   `ContDiff ℝ ∞ v`, hence `ContDiffAt ℝ ∞ u 0` and `ContMDiff _ _ ∞ f`.
-/

namespace QUEEllipticRegH2

open scoped BigOperators ContDiff Manifold Topology Matrix Convolution FourierTransform SchwartzMap
open Filter Manifold Metric Set MeasureTheory ContinuousLinearMap
open OMA.S_wp_quantum_unique_ergodicity_conjecture
open OMA.R_wp_quantum_unique_ergodicity_conjecture_R3
open OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R2

noncomputable section

/- ## Module 1: Part1_ChartInvarianceC2.lean -/

/-- Coordinate partial derivative `∂_i g(y) = fderiv ℝ g y e_i` on `Coordinates d`. -/
def pderiv {d : ℕ} (i : Fin d) (g : Coordinates d → ℝ) (y : Coordinates d) : ℝ :=
  fderiv ℝ g y (coordinateVector i)

/-- Divergence-form second-order operator `∑_i ∂_i (∑_j A_{ij} ∂_j g)`. -/
def divOp {d : ℕ} (A : Fin d → Fin d → Coordinates d → ℝ)
    (g : Coordinates d → ℝ) (y : Coordinates d) : ℝ :=
  ∑ i : Fin d, pderiv i (fun w => ∑ j : Fin d, A i j w * pderiv j g w) y

lemma one_le_smooth_top : (1 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤)

lemma two_le_smooth_top : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)

lemma one_le_two_smooth : (1 : WithTop ℕ∞) ≤ 2 := by decide

/- ### Basic `pderiv` Calculus Helpers -/

lemma pderiv_eq_zero_of_eventuallyEq_zero {d : ℕ} {g : Coordinates d → ℝ} {y : Coordinates d}
    (h0 : g =ᶠ[𝓝 y] 0) (i : Fin d) : pderiv i g y = 0 := by
  unfold pderiv
  rw [fderiv_eq_zero_of_eventuallyEq_zero h0]
  simp

lemma pderiv_congr_nhds {d : ℕ} {g₁ g₂ : Coordinates d → ℝ} {y : Coordinates d}
    (h : g₁ =ᶠ[𝓝 y] g₂) (i : Fin d) : pderiv i g₁ y = pderiv i g₂ y := by
  unfold pderiv
  rw [h.fderiv_eq]

lemma pderiv_add {d : ℕ} {g₁ g₂ : Coordinates d → ℝ} {y : Coordinates d}
    (h1 : DifferentiableAt ℝ g₁ y) (h2 : DifferentiableAt ℝ g₂ y) (i : Fin d) :
    pderiv i (fun w => g₁ w + g₂ w) y = pderiv i g₁ y + pderiv i g₂ y := by
  unfold pderiv
  change fderiv ℝ (g₁ + g₂) y (coordinateVector i) = _
  rw [fderiv_add h1 h2]
  simp

lemma pderiv_sub {d : ℕ} {g₁ g₂ : Coordinates d → ℝ} {y : Coordinates d}
    (h1 : DifferentiableAt ℝ g₁ y) (h2 : DifferentiableAt ℝ g₂ y) (i : Fin d) :
    pderiv i (fun w => g₁ w - g₂ w) y = pderiv i g₁ y - pderiv i g₂ y := by
  unfold pderiv
  change fderiv ℝ (g₁ - g₂) y (coordinateVector i) = _
  rw [fderiv_sub h1 h2]
  simp

lemma pderiv_mul {d : ℕ} {g₁ g₂ : Coordinates d → ℝ} {y : Coordinates d}
    (h1 : DifferentiableAt ℝ g₁ y) (h2 : DifferentiableAt ℝ g₂ y) (i : Fin d) :
    pderiv i (fun w => g₁ w * g₂ w) y =
      g₁ y * pderiv i g₂ y + pderiv i g₁ y * g₂ y := by
  unfold pderiv
  change fderiv ℝ (g₁ * g₂) y (coordinateVector i) = _
  rw [fderiv_mul h1 h2]
  simp [smul_eq_mul, mul_comm]

lemma pderiv_const_mul {d : ℕ} (c : ℝ) {g : Coordinates d → ℝ} {y : Coordinates d}
    (hg : DifferentiableAt ℝ g y) (i : Fin d) :
    pderiv i (fun w => c * g w) y = c * pderiv i g y := by
  unfold pderiv
  rw [(hg.hasFDerivAt.const_mul c).fderiv]
  simp

lemma pderiv_sum {d : ℕ} {ι : Type*} (s : Finset ι) {g : ι → Coordinates d → ℝ}
    {y : Coordinates d} (hg : ∀ k ∈ s, DifferentiableAt ℝ (g k) y) (i : Fin d) :
    pderiv i (fun w => ∑ k ∈ s, g k w) y = ∑ k ∈ s, pderiv i (g k) y := by
  unfold pderiv
  have hhas : HasFDerivAt (fun w => ∑ k ∈ s, g k w) (∑ k ∈ s, fderiv ℝ (g k) y) y :=
    HasFDerivAt.fun_sum fun k hk => (hg k hk).hasFDerivAt
  rw [hhas.fderiv]
  simp

lemma pderiv_contDiffAt_of_succ {d : ℕ} {m : ℕ∞} {g : Coordinates d → ℝ} {y : Coordinates d}
    (hg : ContDiffAt ℝ (m + 1) g y) (i : Fin d) :
    ContDiffAt ℝ m (pderiv i g) y := by
  unfold pderiv
  exact (hg.fderiv_right (m := m) le_rfl).clm_apply contDiffAt_const

lemma pderiv_contDiff_of_succ {d : ℕ} {m : ℕ∞} {g : Coordinates d → ℝ}
    (hg : ContDiff ℝ (m + 1) g) (i : Fin d) :
    ContDiff ℝ m (pderiv i g) := by
  unfold pderiv
  exact (hg.fderiv_right (m := m) le_rfl).clm_apply contDiff_const

lemma pderiv_contDiff_top {d : ℕ} {g : Coordinates d → ℝ}
    (hg : ContDiff ℝ ∞ g) (i : Fin d) :
    ContDiff ℝ ∞ (pderiv i g) := by
  unfold pderiv
  exact (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma pderiv_comm {d : ℕ} {g : Coordinates d → ℝ} {y : Coordinates d}
    (hg : ContDiffAt ℝ 2 g y) (i j : Fin d) :
    pderiv i (pderiv j g) y = pderiv j (pderiv i g) y := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ g) y := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ g) y :=
      hg.fderiv_right (m := 1) (by norm_num)
    exact h1.differentiableAt one_ne_zero
  have happly : ∀ k : Fin d,
      pderiv k (pderiv j g) y =
        (fderiv ℝ (fderiv ℝ g) y (coordinateVector k)) (coordinateVector j) := by
    intro k
    let L : (Coordinates d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (coordinateVector j)
    have hcomp : pderiv j g = L ∘ fderiv ℝ g := rfl
    unfold pderiv
    change fderiv ℝ (L ∘ fderiv ℝ g) y (coordinateVector k) = _
    rw [fderiv_comp y L.differentiableAt hdf, L.fderiv]
    rfl
  have happly' :
      pderiv j (pderiv i g) y =
        (fderiv ℝ (fderiv ℝ g) y (coordinateVector j)) (coordinateVector i) := by
    let L : (Coordinates d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)
    unfold pderiv
    change fderiv ℝ (L ∘ fderiv ℝ g) y (coordinateVector j) = _
    rw [fderiv_comp y L.differentiableAt hdf, L.fderiv]
    rfl
  rw [happly i, happly']
  exact (hg.isSymmSndFDerivAt (by simp)) (coordinateVector i) (coordinateVector j)

/- ### `C²` Coordinate Invariance of `laplaceBeltrami` -/

lemma contDiffAt_two_comp_chart_symm {d : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {φ : OpenPartialHomeomorph M (Coordinates d)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) 2 f)
    {z : Coordinates d} (hz : z ∈ φ.target) :
    ContDiffAt ℝ 2 (f ∘ φ.symm) z := by
  have h1 : ContMDiffOn (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Coordinates d)) 2 φ.symm φ.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas hφ).of_le two_le_smooth_top
  have h2 : ContMDiffOn (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) 2 (f ∘ φ.symm) φ.target :=
    hf.comp_contMDiffOn h1
  have h3 : ContMDiffAt (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) 2 (f ∘ φ.symm) z :=
    h2.contMDiffAt (φ.open_target.mem_nhds hz)
  exact contMDiffAt_iff_contDiffAt.mp h3

lemma laplaceBeltrami_continuousAt_C2 {d e : ℕ} {F : Coordinates d → Ambient e}
    {f : Coordinates d → ℝ} {z : Coordinates d}
    (hF : ContDiffAt ℝ ∞ F z) (hinj : Function.Injective (fderiv ℝ F z))
    (hf : ContDiffAt ℝ 2 f z) :
    ContinuousAt (laplaceBeltrami F f) z := by
  unfold laplaceBeltrami
  refine (((volumeDensity_contDiffAt hF hinj).inv (ne_of_gt (volumeDensity_pos hinj))).continuousAt).mul ?_
  refine (ContDiffAt.sum (𝕜 := ℝ) (n := 0) fun i _ => ?_).continuousAt
  have hflux : ContDiffAt ℝ 1 (fun w => volumeDensity F w * ∑ j : Fin d,
      ((metricMatrix F w)⁻¹) i j * fderiv ℝ f w (coordinateVector j)) z := by
    refine ((volumeDensity_contDiffAt hF hinj).of_le (by simp)).mul (ContDiffAt.sum fun j _ => ?_)
    have hinv1 : ContDiffAt ℝ 1 (fun w => ((metricMatrix F w)⁻¹) i j) z :=
      (metricMatrix_inv_entry_contDiffAt hF hinj i j).of_le (by simp)
    have hdf1 : ContDiffAt ℝ 1 (fun w => fderiv ℝ f w (coordinateVector j)) z :=
      (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact hinv1.mul hdf1
  exact (hflux.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const

lemma local_ibp_laplaceBeltrami_C2 {d e : ℕ} {U : Set (Coordinates d)}
    {F : Coordinates d → Ambient e} {f η : Coordinates d → ℝ}
    (hF : ∀ z ∈ U, ContDiffAt ℝ ∞ F z)
    (hinj : ∀ z ∈ U, Function.Injective (fderiv ℝ F z))
    (hf : ∀ z ∈ U, ContDiffAt ℝ 2 f z)
    (hη : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η) (hη_sub : tsupport η ⊆ U) :
    ∫ z : Coordinates d, η z * laplaceBeltrami F f z * volumeDensity F z =
    - ∫ z : Coordinates d,
        (∑ i : Fin d, ∑ j : Fin d,
          ((metricMatrix F z)⁻¹) i j * fderiv ℝ η z (coordinateVector i) * fderiv ℝ f z (coordinateVector j)) *
        volumeDensity F z := by
  let flux : Fin d → Coordinates d → ℝ := fun i w =>
    volumeDensity F w * ∑ j : Fin d, ((metricMatrix F w)⁻¹) i j * fderiv ℝ f w (coordinateVector j)
  let V : Fin d → Coordinates d → ℝ := fun i w => η w * flux i w
  have hflux_cd : ∀ i, ∀ z ∈ U, ContDiffAt ℝ 1 (flux i) z := fun i z hz =>
    ((volumeDensity_contDiffAt (hF z hz) (hinj z hz)).of_le (by simp)).mul
      (ContDiffAt.sum fun j _ =>
        ((metricMatrix_inv_entry_contDiffAt (hF z hz) (hinj z hz) i j).of_le (by simp)).mul
        (((hf z hz).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const))
  have hη_zero_off : ∀ z ∉ U, η =ᶠ[𝓝 z] 0 := by
    intro z hz
    have hnot : z ∉ tsupport η := fun hm => hz (hη_sub hm)
    filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with w hw
    by_contra hne
    exact hw (subset_tsupport η hne)
  have hV_cd : ∀ i, ContDiff ℝ 1 (V i) := by
    intro i
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact (hη.contDiffAt.of_le (by simp)).mul (hflux_cd i z hz)
    · have h0 : V i =ᶠ[𝓝 z] 0 := by
        filter_upwards [hη_zero_off z hz] with w hw
        simp [V, hw]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hV_supp : ∀ i, HasCompactSupport (V i) := fun i =>
    HasCompactSupport.of_support_subset_isCompact hη_supp fun z hz =>
      subset_tsupport η fun h0 => hz (by simp [V, h0])
  have hV_int_zero : ∀ i, ∫ z : Coordinates d, fderiv ℝ (V i) z (coordinateVector i) = 0 :=
    fun i => integral_partial_deriv_eq_zero (V i) (hV_cd i) (hV_supp i) i
  have hV_deriv_int : ∀ i, Integrable (fun z : Coordinates d => fderiv ℝ (V i) z (coordinateVector i)) := by
    intro i
    have hcont : Continuous (fun z => fderiv ℝ (V i) z (coordinateVector i)) :=
      ((hV_cd i).continuous_fderiv (by simp)).clm_apply continuous_const
    have hsupp : HasCompactSupport (fun z => fderiv ℝ (V i) z (coordinateVector i)) := by
      refine HasCompactSupport.of_support_subset_isCompact hη_supp fun z hz => ?_
      by_contra hnot
      have h0 : V i =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with w hw
        have hη0 : η w = 0 := by
          by_contra hne; exact hw (subset_tsupport η hne)
        simp [V, hη0]
      have hfd := fderiv_eq_zero_of_eventuallyEq_zero h0
      exact hz (by simp [hfd])
    exact hcont.integrable_of_hasCompactSupport hsupp
  let lhsFn : Coordinates d → ℝ := fun z => η z * laplaceBeltrami F f z * volumeDensity F z
  let rhsFn : Coordinates d → ℝ := fun z =>
    (∑ i : Fin d, ∑ j : Fin d,
      ((metricMatrix F z)⁻¹) i j * fderiv ℝ η z (coordinateVector i) * fderiv ℝ f z (coordinateVector j)) *
    volumeDensity F z
  have hpointwise : ∀ z : Coordinates d,
      lhsFn z + rhsFn z = ∑ i : Fin d, fderiv ℝ (V i) z (coordinateVector i) := by
    intro z
    by_cases hz : z ∈ U
    · have hv_ne : volumeDensity F z ≠ 0 := ne_of_gt (volumeDensity_pos (hinj z hz))
      have hlhs : lhsFn z = ∑ i : Fin d, η z * fderiv ℝ (flux i) z (coordinateVector i) := by
        let S := ∑ i : Fin d, fderiv ℝ (flux i) z (coordinateVector i)
        have hlap : laplaceBeltrami F f z = (volumeDensity F z)⁻¹ * S := rfl
        calc lhsFn z = η z * ((volumeDensity F z)⁻¹ * S) * volumeDensity F z := by rw [← hlap]
          _ = η z * S * ((volumeDensity F z)⁻¹ * volumeDensity F z) := by ring
          _ = η z * S := by rw [inv_mul_cancel₀ hv_ne, mul_one]
          _ = ∑ i : Fin d, η z * fderiv ℝ (flux i) z (coordinateVector i) := Finset.mul_sum _ _ _
      have hprod : ∀ i : Fin d, fderiv ℝ (V i) z (coordinateVector i) =
          η z * fderiv ℝ (flux i) z (coordinateVector i) +
          fderiv ℝ η z (coordinateVector i) * flux i z := by
        intro i
        have hd1 : DifferentiableAt ℝ η z := hη.differentiable (by simp) z
        have hd2 : DifferentiableAt ℝ (flux i) z := (hflux_cd i z hz).differentiableAt one_ne_zero
        have hfm := fderiv_mul hd1 hd2
        have hveq : V i = η * flux i := rfl
        rw [hveq, hfm]
        simp [smul_eq_mul, mul_comm]
      have hrhs : rhsFn z = ∑ i : Fin d, fderiv ℝ η z (coordinateVector i) * flux i z := by
        simp only [rhsFn, flux, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hlhs, hrhs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => (hprod i).symm
    · have h0 := hη_zero_off z hz
      have hηz : η z = 0 := h0.eq_of_nhds
      have hfdη : fderiv ℝ η z = 0 := fderiv_eq_zero_of_eventuallyEq_zero h0
      have hV0 : ∀ i, fderiv ℝ (V i) z = 0 := by
        intro i
        have hVi : V i =ᶠ[𝓝 z] 0 := by
          filter_upwards [h0] with w hw; simp [V, hw]
        exact fderiv_eq_zero_of_eventuallyEq_zero hVi
      simp [lhsFn, rhsFn, hηz, hfdη, hV0]
  have hlhs_int : Integrable lhsFn := by
    have hcont : Continuous lhsFn := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ U
      · exact (hη.continuous.continuousAt.mul
          (laplaceBeltrami_continuousAt_C2 (hF z hz) (hinj z hz) (hf z hz))).mul
          ((volumeDensity_contDiffAt (hF z hz) (hinj z hz)).continuousAt)
      · have h0 : lhsFn =ᶠ[𝓝 z] 0 := by
          filter_upwards [hη_zero_off z hz] with w hw; simp [lhsFn, hw]
        exact continuousAt_const.congr h0.symm
    have hsupp : HasCompactSupport lhsFn :=
      HasCompactSupport.of_support_subset_isCompact hη_supp fun z hz =>
        subset_tsupport η fun h0 => hz (by simp [lhsFn, h0])
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hrhs_int : Integrable rhsFn := by
    have hcont : Continuous rhsFn := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ U
      · have hcd_rhs : ContDiffAt ℝ 1 rhsFn z := by
          refine (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_).mul
            ((volumeDensity_contDiffAt (hF z hz) (hinj z hz)).of_le (by simp))
          exact (((metricMatrix_inv_entry_contDiffAt (hF z hz) (hinj z hz) i j).of_le (by simp)).mul
            (((hη.contDiffAt.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).of_le (by simp))).mul
            (((hf z hz).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
        exact hcd_rhs.continuousAt
      · have hnot : z ∉ tsupport η := fun hm => hz (hη_sub hm)
        have h0 : rhsFn =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with w hw
          have hηw : η =ᶠ[𝓝 w] 0 := by
            filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hw] with u hu
            by_contra hne; exact hu (subset_tsupport η hne)
          have hfdw := fderiv_eq_zero_of_eventuallyEq_zero hηw
          simp [rhsFn, hfdw]
        exact continuousAt_const.congr h0.symm
    have hsupp : HasCompactSupport rhsFn := by
      refine HasCompactSupport.of_support_subset_isCompact hη_supp fun z hz => ?_
      by_contra hnot
      have hηz : η =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with u hu
        by_contra hne; exact hu (subset_tsupport η hne)
      have hfdz := fderiv_eq_zero_of_eventuallyEq_zero hηz
      exact hz (by simp [rhsFn, hfdz])
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hsum_zero : (∫ z, lhsFn z) + (∫ z, rhsFn z) = 0 := by
    rw [← MeasureTheory.integral_add hlhs_int hrhs_int]
    have heq : (fun z => lhsFn z + rhsFn z) = fun z => ∑ i : Fin d, fderiv ℝ (V i) z (coordinateVector i) :=
      funext hpointwise
    rw [heq, MeasureTheory.integral_finsetSum _ fun i _ => hV_deriv_int i]
    simp [hV_int_zero]
  linarith

lemma laplaceBeltrami_chart_invariant_C2 {d e : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
    {embed : M → Ambient e}
    (hemb : IsSmoothEmbedding (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Ambient e)) ∞ embed)
    {φ₁ φ₂ : OpenPartialHomeomorph M (Coordinates d)}
    (hφ₁ : φ₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    (hφ₂ : φ₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M)
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) 2 f)
    {x : M} (hx₁ : x ∈ φ₁.source) (hx₂ : x ∈ φ₂.source) :
    laplaceBeltrami (embed ∘ φ₁.symm) (f ∘ φ₁.symm) (φ₁ x) =
    laplaceBeltrami (embed ∘ φ₂.symm) (f ∘ φ₂.symm) (φ₂ x) := by
  classical
  let F₁ := embed ∘ φ₁.symm
  let F₂ := embed ∘ φ₂.symm
  let f₁ := f ∘ φ₁.symm
  let f₂ := f ∘ φ₂.symm
  let τ : OpenPartialHomeomorph (Coordinates d) (Coordinates d) := φ₁.symm.trans φ₂
  let z₀ := φ₁ x
  have hz₀ : z₀ ∈ τ.source := ⟨φ₁.map_source hx₁, by simpa [z₀, φ₁.left_inv hx₁] using hx₂⟩
  have hτz₀ : τ z₀ = φ₂ x := by simp [τ, z₀, φ₁.left_inv hx₁]
  have hF₁_cd : ∀ z ∈ τ.source, ContDiffAt ℝ ∞ F₁ z := fun z hz =>
    contDiffAt_comp_chart_symm hφ₁ hemb.contMDiff hz.1
  have hF₁_inj : ∀ z ∈ τ.source, Function.Injective (fderiv ℝ F₁ z) := fun z hz =>
    fderiv_embed_chart_injective hemb hφ₁ hz.1
  have hf₁_cd : ∀ z ∈ τ.source, ContDiffAt ℝ 2 f₁ z := fun z hz =>
    contDiffAt_two_comp_chart_symm hφ₁ hf hz.1
  have hF₂_cd : ∀ w ∈ τ.target, ContDiffAt ℝ ∞ F₂ w := fun w hw =>
    contDiffAt_comp_chart_symm hφ₂ hemb.contMDiff hw.1
  have hF₂_inj : ∀ w ∈ τ.target, Function.Injective (fderiv ℝ F₂ w) := fun w hw =>
    fderiv_embed_chart_injective hemb hφ₂ hw.1
  have hf₂_cd : ∀ w ∈ τ.target, ContDiffAt ℝ 2 f₂ w := fun w hw =>
    contDiffAt_two_comp_chart_symm hφ₂ hf hw.1
  have hτ_cd : ∀ z ∈ τ.source, ContDiffAt ℝ ∞ τ z := fun z hz =>
    chart_transition_contDiffAt hφ₁ hφ₂ hz
  have hτ_inj : ∀ z ∈ τ.source, Function.Injective (fderiv ℝ τ z) := fun z hz =>
    chart_transition_fderiv_injective hφ₁ hφ₂ hz
  have hτs_cd : ∀ w ∈ τ.target, ContDiffAt ℝ ∞ τ.symm w := fun w hw =>
    chart_transition_symm_contDiffAt hφ₁ hφ₂ hw
  let h : Coordinates d → ℝ := fun z =>
    (laplaceBeltrami F₁ f₁ z - laplaceBeltrami F₂ f₂ (τ z)) * volumeDensity F₁ z
  by_contra hne
  have hhz₀_ne : h z₀ ≠ 0 := by
    have hv_ne : volumeDensity F₁ z₀ ≠ 0 := ne_of_gt (volumeDensity_pos (hF₁_inj z₀ hz₀))
    intro h0
    rcases mul_eq_zero.mp h0 with hsub | hv0
    · exact hne (by rw [← hτz₀]; exact sub_eq_zero.mp hsub)
    · exact hv_ne hv0
  have hh_cont : ContinuousAt h z₀ := by
    have h1 := laplaceBeltrami_continuousAt_C2 (hF₁_cd z₀ hz₀) (hF₁_inj z₀ hz₀) (hf₁_cd z₀ hz₀)
    have h2 : ContinuousAt (fun z => laplaceBeltrami F₂ f₂ (τ z)) z₀ :=
      (laplaceBeltrami_continuousAt_C2 (hF₂_cd (τ z₀) (τ.map_source hz₀))
        (hF₂_inj (τ z₀) (τ.map_source hz₀)) (hf₂_cd (τ z₀) (τ.map_source hz₀))).comp
        ((hτ_cd z₀ hz₀).continuousAt)
    have h3 := (volumeDensity_contDiffAt (hF₁_cd z₀ hz₀) (hF₁_inj z₀ hz₀)).continuousAt
    exact (h1.sub h2).mul h3
  have hpos_z₀ : 0 < h z₀ * h z₀ := mul_self_pos.mpr hhz₀_ne
  have hnhds : ∀ᶠ z in 𝓝 z₀, z ∈ τ.source ∧ 0 < h z₀ * h z :=
    Filter.Eventually.and (τ.open_source.mem_nhds hz₀)
      ((continuousAt_const.mul hh_cont).eventually (Ioi_mem_nhds hpos_z₀))
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.eventually_nhds_iff_ball.mp hnhds
  let b : ContDiffBump z₀ := ⟨R / 4, R / 2, by linarith, by linarith⟩
  let η₁ : Coordinates d → ℝ := b
  have hη₁_cd : ContDiff ℝ ∞ η₁ := b.contDiff
  have hη₁_supp : HasCompactSupport η₁ := b.hasCompactSupport
  have hball_sub : Metric.closedBall z₀ (R / 2) ⊆ Metric.ball z₀ R :=
    Metric.closedBall_subset_ball (by linarith)
  have hη₁_tsupp : tsupport η₁ ⊆ τ.source := by
    intro z hz
    rw [b.tsupport_eq] at hz
    exact (hR_sub z (hball_sub hz)).1
  let η₂ : Coordinates d → ℝ := fun w => if w ∈ τ.target then η₁ (τ.symm w) else 0
  have hK_comp : IsCompact (τ '' Metric.closedBall z₀ (R / 2)) :=
    (isCompact_closedBall z₀ (R / 2)).image_of_continuousOn
      (τ.continuousOn.mono (fun z hz => (hR_sub z (hball_sub hz)).1))
  have hK_sub : τ '' Metric.closedBall z₀ (R / 2) ⊆ τ.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact τ.map_source (hR_sub z (hball_sub hz)).1
  have hη₂_supp_sub : Function.support η₂ ⊆ τ '' Metric.closedBall z₀ (R / 2) := by
    intro w hw
    by_cases hwt : w ∈ τ.target
    · have hne1 : η₁ (τ.symm w) ≠ 0 := by simpa [η₂, hwt] using hw
      have hmem : τ.symm w ∈ Metric.closedBall z₀ (R / 2) := by
        rw [← b.tsupport_eq]
        exact subset_tsupport η₁ hne1
      exact ⟨τ.symm w, hmem, τ.right_inv hwt⟩
    · simp [η₂, hwt] at hw
  have hη₂_tsupp_sub_K : tsupport η₂ ⊆ τ '' Metric.closedBall z₀ (R / 2) :=
    closure_minimal hη₂_supp_sub hK_comp.isClosed
  have hη₂_tsupp : tsupport η₂ ⊆ τ.target := hη₂_tsupp_sub_K.trans hK_sub
  have hη₂_supp : HasCompactSupport η₂ :=
    HasCompactSupport.of_support_subset_isCompact hK_comp hη₂_supp_sub
  have hη₂_cd : ContDiff ℝ ∞ η₂ := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hwt : w ∈ τ.target
    · have hev : η₂ =ᶠ[𝓝 w] η₁ ∘ τ.symm := by
        filter_upwards [τ.open_target.mem_nhds hwt] with u hu
        simp [η₂, hu]
      exact (hη₁_cd.contDiffAt.comp w (hτs_cd w hwt)).congr_of_eventuallyEq hev
    · have hnotK : w ∉ τ '' Metric.closedBall z₀ (R / 2) := fun hm => hwt (hK_sub hm)
      have hev : η₂ =ᶠ[𝓝 w] 0 := by
        filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hnotK] with u hu
        by_contra hne2
        exact hu (hη₂_supp_sub hne2)
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hFeq : ∀ z ∈ τ.source, F₁ =ᶠ[𝓝 z] F₂ ∘ τ := by
    intro z hz
    filter_upwards [τ.open_source.mem_nhds hz] with w hw
    have hw2 : φ₁.symm w ∈ φ₂.source := hw.2
    simp only [F₁, F₂, τ, Function.comp_apply, OpenPartialHomeomorph.trans_apply,
      φ₂.left_inv hw2]
  have hfeq : ∀ z ∈ τ.source, f₁ =ᶠ[𝓝 z] f₂ ∘ τ := by
    intro z hz
    filter_upwards [τ.open_source.mem_nhds hz] with w hw
    have hw2 : φ₁.symm w ∈ φ₂.source := hw.2
    simp only [f₁, f₂, τ, Function.comp_apply, OpenPartialHomeomorph.trans_apply,
      φ₂.left_inv hw2]
  have hηeq : ∀ z ∈ τ.source, η₁ =ᶠ[𝓝 z] η₂ ∘ τ := by
    intro z hz
    filter_upwards [τ.open_source.mem_nhds hz] with w hw
    simp [η₂, τ.map_source hw, τ.left_inv hw]
  have hibp1 := local_ibp_laplaceBeltrami_C2 hF₁_cd hF₁_inj hf₁_cd hη₁_cd hη₁_supp hη₁_tsupp
  have hibp2 := local_ibp_laplaceBeltrami_C2 hF₂_cd hF₂_inj hf₂_cd hη₂_cd hη₂_supp hη₂_tsupp
  let Gfn₁ : Coordinates d → ℝ := fun z =>
    (∑ i : Fin d, ∑ j : Fin d,
      ((metricMatrix F₁ z)⁻¹) i j * fderiv ℝ η₁ z (coordinateVector i) * fderiv ℝ f₁ z (coordinateVector j)) *
    volumeDensity F₁ z
  let Gfn₂ : Coordinates d → ℝ := fun w =>
    (∑ i : Fin d, ∑ j : Fin d,
      ((metricMatrix F₂ w)⁻¹) i j * fderiv ℝ η₂ w (coordinateVector i) * fderiv ℝ f₂ w (coordinateVector j)) *
    volumeDensity F₂ w
  have hG_eq : ∫ z, Gfn₁ z = ∫ w, Gfn₂ w := by
    have h1 : ∫ z, Gfn₁ z = ∫ z in τ.source, Gfn₁ z := by
      symm
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      have hnot : z ∉ tsupport η₁ := fun hm => hz (hη₁_tsupp hm)
      have hη0 : η₁ =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport η₁).isOpen_compl.mem_nhds hnot] with u hu
        by_contra hne0; exact hu (subset_tsupport η₁ hne0)
      have hfd0 := fderiv_eq_zero_of_eventuallyEq_zero hη0
      simp [Gfn₁, hfd0]
    have h2 : ∫ w, Gfn₂ w = ∫ w in τ.target, Gfn₂ w := by
      symm
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
      have hnot : w ∉ tsupport η₂ := fun hm => hw (hη₂_tsupp hm)
      have hη0 : η₂ =ᶠ[𝓝 w] 0 := by
        filter_upwards [(isClosed_tsupport η₂).isOpen_compl.mem_nhds hnot] with u hu
        by_contra hne0; exact hu (subset_tsupport η₂ hne0)
      have hfd0 := fderiv_eq_zero_of_eventuallyEq_zero hη0
      simp [Gfn₂, hfd0]
    have hcov := MeasureTheory.integral_target_eq_integral_abs_det_fderiv_smul
      volume (f := τ) (f' := fderiv ℝ τ)
      (fun z hz => ((hτ_cd z hz).differentiableAt (by simp)).hasFDerivAt) Gfn₂
    rw [h1, h2, hcov]
    refine MeasureTheory.setIntegral_congr_fun τ.open_source.measurableSet fun z hz => ?_
    have hgrad := grad_inner_change_of_vars
      ((hF₂_cd (τ z) (τ.map_source hz)).differentiableAt (by simp))
      ((hη₂_cd.contDiffAt).differentiableAt (by simp))
      ((hf₂_cd (τ z) (τ.map_source hz)).differentiableAt two_ne_zero)
      ((hτ_cd z hz).differentiableAt (by simp))
      (hF₂_inj (τ z) (τ.map_source hz))
      (hτ_inj z hz)
      (hFeq z hz) (hηeq z hz) (hfeq z hz)
    have hvol := volumeDensity_change_of_vars
      ((hF₂_cd (τ z) (τ.map_source hz)).differentiableAt (by simp))
      ((hτ_cd z hz).differentiableAt (by simp))
      (hFeq z hz)
    simp only [Gfn₁, Gfn₂, smul_eq_mul]
    rw [hgrad, hvol]
    ring
  have hL2_eq : ∫ w, η₂ w * laplaceBeltrami F₂ f₂ w * volumeDensity F₂ w =
      ∫ z, η₁ z * laplaceBeltrami F₂ f₂ (τ z) * volumeDensity F₁ z := by
    have h2 : ∫ w, η₂ w * laplaceBeltrami F₂ f₂ w * volumeDensity F₂ w =
        ∫ w in τ.target, η₂ w * laplaceBeltrami F₂ f₂ w * volumeDensity F₂ w := by
      symm
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
      have hnot : w ∉ tsupport η₂ := fun hm => hw (hη₂_tsupp hm)
      have hη0 : η₂ w = 0 := by by_contra hne0; exact hnot (subset_tsupport η₂ hne0)
      simp [hη0]
    have h1 : ∫ z, η₁ z * laplaceBeltrami F₂ f₂ (τ z) * volumeDensity F₁ z =
        ∫ z in τ.source, η₁ z * laplaceBeltrami F₂ f₂ (τ z) * volumeDensity F₁ z := by
      symm
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      have hnot : z ∉ tsupport η₁ := fun hm => hz (hη₁_tsupp hm)
      have hη0 : η₁ z = 0 := by by_contra hne0; exact hnot (subset_tsupport η₁ hne0)
      simp [hη0]
    have hcov := MeasureTheory.integral_target_eq_integral_abs_det_fderiv_smul
      volume (f := τ) (f' := fderiv ℝ τ)
      (fun z hz => ((hτ_cd z hz).differentiableAt (by simp)).hasFDerivAt)
      (fun w => η₂ w * laplaceBeltrami F₂ f₂ w * volumeDensity F₂ w)
    rw [h1, h2, hcov]
    refine MeasureTheory.setIntegral_congr_fun τ.open_source.measurableSet fun z hz => ?_
    have hvol := volumeDensity_change_of_vars
      ((hF₂_cd (τ z) (τ.map_source hz)).differentiableAt (by simp))
      ((hτ_cd z hz).differentiableAt (by simp))
      (hFeq z hz)
    have hηz : η₂ (τ z) = η₁ z := by simp [η₂, τ.map_source hz, τ.left_inv hz]
    simp only [smul_eq_mul, hηz, hvol]
    ring
  have hint_diff_zero : ∫ z, η₁ z * h z = 0 := by
    have hsub_eq : ∫ z, η₁ z * h z =
        (∫ z, η₁ z * laplaceBeltrami F₁ f₁ z * volumeDensity F₁ z) -
        (∫ z, η₁ z * laplaceBeltrami F₂ f₂ (τ z) * volumeDensity F₁ z) := by
      have hi1 : Integrable (fun z => η₁ z * laplaceBeltrami F₁ f₁ z * volumeDensity F₁ z) := by
        have hcont : Continuous (fun z => η₁ z * laplaceBeltrami F₁ f₁ z * volumeDensity F₁ z) := by
          rw [continuous_iff_continuousAt]
          intro z
          by_cases hz : z ∈ τ.source
          · exact (hη₁_cd.continuous.continuousAt.mul
              (laplaceBeltrami_continuousAt_C2 (hF₁_cd z hz) (hF₁_inj z hz) (hf₁_cd z hz))).mul
              ((volumeDensity_contDiffAt (hF₁_cd z hz) (hF₁_inj z hz)).continuousAt)
          · have hnot : z ∉ tsupport η₁ := fun hm => hz (hη₁_tsupp hm)
            have h0 : (fun w => η₁ w * laplaceBeltrami F₁ f₁ w * volumeDensity F₁ w) =ᶠ[𝓝 z] 0 := by
              filter_upwards [(isClosed_tsupport η₁).isOpen_compl.mem_nhds hnot] with w hw
              have hηw : η₁ w = 0 := by by_contra hne0; exact hw (subset_tsupport η₁ hne0)
              simp [hηw]
            exact continuousAt_const.congr h0.symm
        exact hcont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hη₁_supp fun z hz =>
            subset_tsupport η₁ fun h0 => hz (by simp [h0]))
      have hi2 : Integrable (fun z => η₁ z * laplaceBeltrami F₂ f₂ (τ z) * volumeDensity F₁ z) := by
        have hcont : Continuous (fun z => η₁ z * laplaceBeltrami F₂ f₂ (τ z) * volumeDensity F₁ z) := by
          rw [continuous_iff_continuousAt]
          intro z
          by_cases hz : z ∈ τ.source
          · have hc2 : ContinuousAt (fun w => laplaceBeltrami F₂ f₂ (τ w)) z :=
              (laplaceBeltrami_continuousAt_C2 (hF₂_cd (τ z) (τ.map_source hz))
                (hF₂_inj (τ z) (τ.map_source hz)) (hf₂_cd (τ z) (τ.map_source hz))).comp
                ((hτ_cd z hz).continuousAt)
            exact (hη₁_cd.continuous.continuousAt.mul hc2).mul
              ((volumeDensity_contDiffAt (hF₁_cd z hz) (hF₁_inj z hz)).continuousAt)
          · have hnot : z ∉ tsupport η₁ := fun hm => hz (hη₁_tsupp hm)
            have h0 : (fun w => η₁ w * laplaceBeltrami F₂ f₂ (τ w) * volumeDensity F₁ w) =ᶠ[𝓝 z] 0 := by
              filter_upwards [(isClosed_tsupport η₁).isOpen_compl.mem_nhds hnot] with w hw
              have hηw : η₁ w = 0 := by by_contra hne0; exact hw (subset_tsupport η₁ hne0)
              simp [hηw]
            exact continuousAt_const.congr h0.symm
        exact hcont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hη₁_supp fun z hz =>
            subset_tsupport η₁ fun h0 => hz (by simp [h0]))
      rw [← MeasureTheory.integral_sub hi1 hi2]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp [h]
      ring
    rw [hsub_eq, ← hL2_eq, hibp1, hibp2, hG_eq, sub_self]
  have hint_pos : 0 < ∫ z, η₁ z * (h z₀ * h z) := by
    have hcont_int : Continuous (fun z => η₁ z * (h z₀ * h z)) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hz : z ∈ τ.source
      · have hh_cz : ContinuousAt h z := by
          have c1 := laplaceBeltrami_continuousAt_C2 (hF₁_cd z hz) (hF₁_inj z hz) (hf₁_cd z hz)
          have c2 : ContinuousAt (fun w => laplaceBeltrami F₂ f₂ (τ w)) z :=
            (laplaceBeltrami_continuousAt_C2 (hF₂_cd (τ z) (τ.map_source hz))
              (hF₂_inj (τ z) (τ.map_source hz)) (hf₂_cd (τ z) (τ.map_source hz))).comp
              ((hτ_cd z hz).continuousAt)
          have c3 := (volumeDensity_contDiffAt (hF₁_cd z hz) (hF₁_inj z hz)).continuousAt
          exact (c1.sub c2).mul c3
        exact hη₁_cd.continuous.continuousAt.mul (continuousAt_const.mul hh_cz)
      · have hnot : z ∉ tsupport η₁ := fun hm => hz (hη₁_tsupp hm)
        have h0 : (fun w => η₁ w * (h z₀ * h w)) =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport η₁).isOpen_compl.mem_nhds hnot] with w hw
          have hηw : η₁ w = 0 := by by_contra hne0; exact hw (subset_tsupport η₁ hne0)
          simp [hηw]
        exact continuousAt_const.congr h0.symm
    have hint_fn : Integrable (fun z => η₁ z * (h z₀ * h z)) :=
      hcont_int.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hη₁_supp fun z hz =>
          subset_tsupport η₁ fun h0 => hz (by simp [h0]))
    have hnonneg : ∀ z, 0 ≤ η₁ z * (h z₀ * h z) := by
      intro z
      by_cases hz : z ∈ Metric.ball z₀ (R / 2)
      · exact mul_nonneg b.nonneg (hR_sub z (Metric.ball_subset_ball (by linarith) hz)).2.le
      · have hη0 : η₁ z = 0 := by
          by_contra hne0
          exact hz (by rwa [← b.support_eq])
        simp [hη0]
    have hpos_at_z₀ : 0 < η₁ z₀ * (h z₀ * h z₀) := by
      have hη1 : η₁ z₀ = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
      rw [hη1, one_mul]
      exact hpos_z₀
    exact (MeasureTheory.integral_pos_iff_support_of_nonneg hnonneg hint_fn).mpr
      (hcont_int.isOpen_support.measure_pos volume ⟨z₀, ne_of_gt hpos_at_z₀⟩)
  have hzero2 : ∫ z, η₁ z * (h z₀ * h z) = h z₀ * ∫ z, η₁ z * h z := by
    have heq : (fun z => η₁ z * (h z₀ * h z)) = fun z => h z₀ * (η₁ z * h z) := by
      ext z; ring
    rw [heq, MeasureTheory.integral_const_mul]
  rw [hint_diff_zero, mul_zero] at hzero2
  linarith

/- ### Reduction from Manifold `H2` to Globalized Euclidean Divergence-Form Elliptic Regularity -/

private lemma posDef_inv_local {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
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
  have hw : w ≠ 0 := fun hw0 => hv (by rw [← hGw, hw0, Matrix.mulVec_zero])
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hG).2 hw
  simp only [star_trivial] at hpos ⊢
  calc
    0 < w ⬝ᵥ G.mulVec w := hpos
    _ = G.mulVec w ⬝ᵥ w := dotProduct_comm _ _
    _ = v ⬝ᵥ G⁻¹.mulVec v := by rw [hGw]

lemma pderiv_comp_affine {d : ℕ} (z₀ : Coordinates d) (r : ℝ)
    {g : Coordinates d → ℝ} {y : Coordinates d}
    (hg : DifferentiableAt ℝ g (z₀ + r • y)) (i : Fin d) :
    pderiv i (fun w => g (z₀ + r • w)) y = r * pderiv i g (z₀ + r • y) := by
  unfold pderiv
  let L : Coordinates d →L[ℝ] Coordinates d := r • ContinuousLinearMap.id ℝ (Coordinates d)
  have haff : HasFDerivAt (fun w : Coordinates d => z₀ + r • w) L y := by
    simpa [L] using ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r).const_add z₀
  have hcomp : HasFDerivAt (fun w : Coordinates d => g (z₀ + r • w))
      ((fderiv ℝ g (z₀ + r • y)).comp L) y :=
    hg.hasFDerivAt.comp y haff
  rw [hcomp.fderiv]
  simp [L, smul_eq_mul]

/-- Reduces `H2` to local `C² → C^∞` regularity at `0 ∈ Coordinates d` (`d ≥ 1`) for a globally
smooth uniformly elliptic symmetric divergence-form PDE `divOp A u = q * u` on `ball 0 (3/4)`. -/
theorem reduce_H2_to_local_divergence_elliptic
    (hlocal :
      ∀ (d : ℕ), 1 ≤ d →
        ∀ (A : Fin d → Fin d → Coordinates d → ℝ) (q u : Coordinates d → ℝ) (lam₀ : ℝ),
          0 < lam₀ →
          (∀ i j, ContDiff ℝ ∞ (A i j)) →
          (∀ i j y, A i j y = A j i y) →
          (∀ y : Coordinates d, 1 ≤ ‖y‖ → ∀ i j, A i j y = if i = j then lam₀ else 0) →
          (∀ y ξ : Coordinates d, lam₀ * (∑ i : Fin d, (ξ i) ^ 2) ≤
            ∑ i : Fin d, ∑ j : Fin d, A i j y * ξ i * ξ j) →
          ContDiff ℝ ∞ q →
          HasCompactSupport q →
          (∀ y ∈ Metric.ball (0 : Coordinates d) 1, ContDiffAt ℝ 2 u y) →
          (∀ y ∈ Metric.ball (0 : Coordinates d) (3 / 4), divOp A u y = q y * u y) →
          ContDiffAt ℝ ∞ u 0) :
    OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R2.H2 := by
  intro d e M _ _ _ _ _ _ _ embed hemb f energy hf_C2 heig
  -- Handle `d = 0` trivially (`Coordinates 0` is a subsingleton)
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · intro x₀
    let φ := chartAt (Coordinates 0) x₀
    have hφ_mem : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates 0)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas x₀
    have hx₀ : x₀ ∈ φ.source := mem_chart_source (Coordinates 0) x₀
    have hconst : (f ∘ φ.symm) = fun _ => f (φ.symm 0) := by
      ext w
      change f (φ.symm w) = f (φ.symm 0)
      congr 2
      exact Subsingleton.elim w 0
    have hf_cd : ContDiffAt ℝ ∞ (f ∘ φ.symm) (φ x₀) := by
      rw [hconst]
      exact contDiffAt_const
    have hcmd : ContMDiffAt (𝓘(ℝ, Coordinates 0)) (𝓘(ℝ, ℝ)) ∞ (f ∘ φ.symm) (φ x₀) :=
      contMDiffAt_iff_contDiffAt.mpr hf_cd
    have hφ_cmd : ContMDiffAt (𝓘(ℝ, Coordinates 0)) (𝓘(ℝ, Coordinates 0)) ∞ φ x₀ :=
      contMDiffAt_of_mem_maximalAtlas hφ_mem hx₀
    have hev : f =ᶠ[𝓝 x₀] (f ∘ φ.symm) ∘ φ := by
      filter_upwards [φ.open_source.mem_nhds hx₀] with y hy
      simp [φ.left_inv hy]
    exact (ContMDiffAt.comp x₀ hcmd hφ_cmd).congr_of_eventuallyEq hev
  have hd1 : 1 ≤ d := hd_pos
  -- For `d ≥ 1`, prove `ContMDiffAt ... ∞ f x₀` at every `x₀ : M`
  intro x₀
  let φ := chartAt (Coordinates d) x₀
  have hφ_mem : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas x₀
  have hx₀ : x₀ ∈ φ.source := mem_chart_source (Coordinates d) x₀
  let z₀ : Coordinates d := φ x₀
  have hz₀ : z₀ ∈ φ.target := φ.map_source hx₀
  obtain ⟨R₀, hR₀_pos, hR₀_ball⟩ := Metric.isOpen_iff.mp φ.open_target z₀ hz₀
  let r : ℝ := R₀ / 3
  have hr_pos : 0 < r := by dsimp [r]; linarith
  let ψ : Coordinates d → Coordinates d := fun y => z₀ + r • y
  have hψ_mem : ∀ y, ‖y‖ < 3 → ψ y ∈ φ.target := by
    intro y hy
    apply hR₀_ball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : ψ y - z₀ = r • y := by simp [ψ]
    rw [hsub, norm_smul, Real.norm_of_nonneg hr_pos.le]
    dsimp [r]
    nlinarith
  let F : Coordinates d → Ambient e := embed ∘ φ.symm
  let f_chart : Coordinates d → ℝ := f ∘ φ.symm
  have hF_cd : ∀ z ∈ φ.target, ContDiffAt ℝ ∞ F z := fun z hz =>
    contDiffAt_comp_chart_symm hφ_mem hemb.contMDiff hz
  have hF_inj : ∀ z ∈ φ.target, Function.Injective (fderiv ℝ F z) := fun z hz =>
    fderiv_embed_chart_injective hemb hφ_mem hz
  have hf_chart_cd : ∀ z ∈ φ.target, ContDiffAt ℝ 2 f_chart z := fun z hz =>
    contDiffAt_two_comp_chart_symm hφ_mem hf_C2 hz
  -- Single-chart PDE on `φ.target` via `laplaceBeltrami_chart_invariant_C2`
  have hpde_chart : ∀ z ∈ φ.target, laplaceBeltrami F f_chart z = -(energy * f_chart z) := by
    intro z hz
    let x := φ.symm z
    have hx_φ : x ∈ φ.source := φ.map_target hz
    have hφx : φ x = z := φ.right_inv hz
    let φ_x := chartAt (Coordinates d) x
    have hφx_mem : φ_x ∈ IsManifold.maximalAtlas (𝓘(ℝ, Coordinates d)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas x
    have hx_φx : x ∈ φ_x.source := mem_chart_source (Coordinates d) x
    have hinv := laplaceBeltrami_chart_invariant_C2 hemb hφ_mem hφx_mem hf_C2 hx_φ hx_φx
    rw [hφx] at hinv
    rw [hinv, heig x]
    simp [f_chart, x]
  -- Rescaled functions `u`, `P`, `q_raw` on `ball 0 3`
  let u : Coordinates d → ℝ := fun y => f_chart (ψ y)
  let P : Fin d → Fin d → Coordinates d → ℝ := fun i j y =>
    volumeDensity F (ψ y) * ((metricMatrix F (ψ y))⁻¹) i j
  let q_raw : Coordinates d → ℝ := fun y =>
    -(r ^ 2 * energy) * volumeDensity F (ψ y)
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    contDiff_const.add (contDiff_id.const_smul r)
  have hP_cd : ∀ i j, ∀ y, ‖y‖ < 3 → ContDiffAt ℝ ∞ (P i j) y := by
    intro i j y hy
    have hzy := hψ_mem y hy
    exact ((volumeDensity_contDiffAt (hF_cd (ψ y) hzy) (hF_inj (ψ y) hzy)).mul
      (metricMatrix_inv_entry_contDiffAt (hF_cd (ψ y) hzy) (hF_inj (ψ y) hzy) i j)).comp
      y hψ_cd.contDiffAt
  have hq_raw_cd : ∀ y, ‖y‖ < 3 → ContDiffAt ℝ ∞ q_raw y := by
    intro y hy
    have hzy := hψ_mem y hy
    exact contDiffAt_const.mul
      ((volumeDensity_contDiffAt (hF_cd (ψ y) hzy) (hF_inj (ψ y) hzy)).comp y hψ_cd.contDiffAt)
  have hu_cd : ∀ y ∈ Metric.ball (0 : Coordinates d) 1, ContDiffAt ℝ 2 u y := by
    intro y hy
    rw [mem_ball_zero_iff] at hy
    have hzy := hψ_mem y (by linarith)
    exact (hf_chart_cd (ψ y) hzy).comp y (hψ_cd.contDiffAt.of_le two_le_smooth_top)
  have hP_symm : ∀ i j y, P i j y = P j i y := by
    intro i j y
    dsimp [P]
    congr 1
    have hsymm : (metricMatrix F (ψ y))ᵀ = metricMatrix F (ψ y) := by
      ext a b
      simp [Matrix.transpose_apply, metricMatrix, real_inner_comm]
    have hinv_symm : ((metricMatrix F (ψ y))⁻¹)ᵀ = (metricMatrix F (ψ y))⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hsymm]
    exact congrFun (congrFun hinv_symm.symm i) j
  -- Uniform ellipticity of `P` on `closedBall 0 1` by compactness of `closedBall 0 1 ×ˢ sphere 0 1`
  let S_unit : Set (Ambient d) := Metric.sphere (0 : Ambient d) 1
  let K_prod : Set (Coordinates d × Ambient d) :=
    Metric.closedBall (0 : Coordinates d) 1 ×ˢ S_unit
  have hK_comp : IsCompact K_prod :=
    (isCompact_closedBall (0 : Coordinates d) 1).prod (isCompact_sphere (0 : Ambient d) 1)
  have hS_nonempty : S_unit.Nonempty := by
    let i₀ : Fin d := ⟨0, hd_pos⟩
    let v₀ : Ambient d := WithLp.toLp 2 (coordinateVector i₀)
    refine ⟨v₀, ?_⟩
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin d, ‖v₀ i‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [v₀, coordinateVector]
      · intro j _ hji
        simp [v₀, coordinateVector, Pi.single_eq_of_ne hji]
      · intro hi₀; exact (hi₀ (Finset.mem_univ i₀)).elim
    rw [hsum, Real.sqrt_one]
  have hK_nonempty : K_prod.Nonempty :=
    (Metric.nonempty_closedBall.mpr zero_le_one).prod hS_nonempty
  let quadFn : Coordinates d × Ambient d → ℝ := fun p =>
    ∑ i : Fin d, ∑ j : Fin d, P i j p.1 * p.2.ofLp i * p.2.ofLp j
  have hquad_cont : ContinuousOn quadFn K_prod := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    have hP_cont : ContinuousOn (fun p : Coordinates d × Ambient d => P i j p.1) K_prod := by
      intro p hp
      have hp_norm : ‖p.1‖ < 3 := by
        have h1 : ‖p.1‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hp.1
        linarith
      exact ((hP_cd i j p.1 hp_norm).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
    have hvi : ContinuousOn (fun p : Coordinates d × Ambient d => p.2.ofLp i) K_prod :=
      ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn
    have hvj : ContinuousOn (fun p : Coordinates d × Ambient d => p.2.ofLp j) K_prod :=
      ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn
    exact (hP_cont.mul hvi).mul hvj
  obtain ⟨p_min, hp_min_mem, hp_min_le⟩ := hK_comp.exists_isMinOn hK_nonempty hquad_cont
  let lam₀ : ℝ := quadFn p_min
  have hlam₀_pos : 0 < lam₀ := by
    have hp1_norm : ‖p_min.1‖ < 3 := by
      have h1 : ‖p_min.1‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hp_min_mem.1
      linarith
    have hzy := hψ_mem p_min.1 hp1_norm
    have hvol_pos : 0 < volumeDensity F (ψ p_min.1) := volumeDensity_pos (hF_inj (ψ p_min.1) hzy)
    have hinv_pd : ((metricMatrix F (ψ p_min.1))⁻¹).PosDef :=
      posDef_inv_local (metricMatrix_posDef (hF_inj (ψ p_min.1) hzy))
    have hv_ne : p_min.2.ofLp ≠ 0 := by
      intro h0
      have hnorm1 : ‖p_min.2‖ = 1 := by simpa [S_unit, mem_sphere_zero_iff_norm] using hp_min_mem.2
      have hp0 : p_min.2 = 0 := by ext i; exact congrFun h0 i
      rw [hp0, norm_zero] at hnorm1
      norm_num at hnorm1
    have hdot_pos := (Matrix.posDef_iff_dotProduct_mulVec.mp hinv_pd).2 hv_ne
    simp only [star_trivial] at hdot_pos
    have hquad_eq : lam₀ = volumeDensity F (ψ p_min.1) *
        (p_min.2.ofLp ⬝ᵥ ((metricMatrix F (ψ p_min.1))⁻¹).mulVec p_min.2.ofLp) := by
      dsimp [lam₀, quadFn, P]
      rw [← bilinear_sum_eq_dotProduct_mulVec ((metricMatrix F (ψ p_min.1))⁻¹), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hquad_eq]
    exact mul_pos hvol_pos hdot_pos
  have hP_ell : ∀ y ∈ Metric.closedBall (0 : Coordinates d) 1, ∀ ξ : Coordinates d,
      lam₀ * (∑ i : Fin d, (ξ i) ^ 2) ≤ ∑ i : Fin d, ∑ j : Fin d, P i j y * ξ i * ξ j := by
    intro y hy ξ
    by_cases hξ : ∑ i : Fin d, (ξ i) ^ 2 = 0
    · have hξ0 : ∀ i, ξ i = 0 := fun i =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (ξ k)).mp hξ i (Finset.mem_univ i))
      simp [hξ0]
    · have hsum_pos : 0 < ∑ i : Fin d, (ξ i) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (ξ i)) (Ne.symm hξ)
      let s := Real.sqrt (∑ i : Fin d, (ξ i) ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hsum_pos
      have hs_sq : s ^ 2 = ∑ i : Fin d, (ξ i) ^ 2 := Real.sq_sqrt hsum_pos.le
      let v : Ambient d := WithLp.toLp 2 (fun i => ξ i / s)
      have hv_S : v ∈ S_unit := by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
        have hv_sum : ∑ i : Fin d, ‖v i‖ ^ 2 = 1 := by
          have h1 : ∑ i : Fin d, ‖v i‖ ^ 2 = (∑ i : Fin d, (ξ i) ^ 2) / s ^ 2 := by
            simp only [v, Real.norm_eq_abs, sq_abs, div_pow, ← Finset.sum_div]
          rw [h1, hs_sq, div_self hsum_pos.ne']
        rw [hv_sum, Real.sqrt_one]
      have hmin : lam₀ ≤ quadFn (y, v) := hp_min_le ⟨hy, hv_S⟩
      have hscale : ∑ i : Fin d, ∑ j : Fin d, P i j y * ξ i * ξ j = s ^ 2 * quadFn (y, v) := by
        dsimp [quadFn, v]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hξi : ξ i = s * (ξ i / s) := (mul_div_cancel₀ (ξ i) hs_pos.ne').symm
        have hξj : ξ j = s * (ξ j / s) := (mul_div_cancel₀ (ξ j) hs_pos.ne').symm
        conv_lhs => rw [hξi, hξj]
        ring
      rw [hscale, ← hs_sq]
      nlinarith
  -- Globalize `P` and `q_raw` via smooth bump `χ_ ∈ C_c^∞(ball 0 1)` with `χ_ ≡ 1` on `closedBall 0 (3/4)`
  let b_cut : ContDiffBump (0 : Coordinates d) := ⟨3 / 4, 1, by norm_num, by norm_num⟩
  let χ_ : Coordinates d → ℝ := b_cut
  have hχ_cd : ContDiff ℝ ∞ χ_ := b_cut.contDiff
  let A : Fin d → Fin d → Coordinates d → ℝ := fun i j y =>
    if ‖y‖ < 2 then χ_ y * P i j y + (1 - χ_ y) * (if i = j then lam₀ else 0)
    else (if i = j then lam₀ else 0)
  let q : Coordinates d → ℝ := fun y =>
    if ‖y‖ < 2 then χ_ y * q_raw y else 0
  have hχ_zero_ge1 : ∀ y, 1 ≤ ‖y‖ → χ_ y = 0 := by
    intro y hy
    rcases eq_or_lt_of_le hy with heq | hgt
    · by_contra hne
      have hmem : y ∈ Function.support χ_ := hne
      rw [b_cut.support_eq, mem_ball_zero_iff] at hmem
      change ‖y‖ < 1 at hmem
      linarith
    · by_contra hne
      have hmem : y ∈ Function.support χ_ := hne
      rw [b_cut.support_eq, mem_ball_zero_iff] at hmem
      change ‖y‖ < 1 at hmem
      linarith
  have hA_eq_all : ∀ i j y, A i j y = χ_ y * P i j y + (1 - χ_ y) * (if i = j then lam₀ else 0) := by
    intro i j y
    by_cases hlt : ‖y‖ < 2
    · simp only [A, hlt, ↓reduceIte]
    · have h0 : χ_ y = 0 := hχ_zero_ge1 y (by linarith)
      simp only [A, hlt, ↓reduceIte, h0, zero_mul, sub_zero, one_mul, zero_add]
  have hq_eq_all : ∀ y, q y = χ_ y * q_raw y := by
    intro y
    by_cases hlt : ‖y‖ < 2
    · simp only [q, hlt, ↓reduceIte]
    · have h0 : χ_ y = 0 := hχ_zero_ge1 y (by linarith)
      simp only [q, hlt, ↓reduceIte, h0, zero_mul]
  have hA_cd : ∀ i j, ContDiff ℝ ∞ (A i j) := by
    intro i j
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : ‖y‖ < 2
    · have hev : A i j =ᶠ[𝓝 y] fun w => χ_ w * P i j w + (1 - χ_ w) * (if i = j then lam₀ else 0) :=
        Eventually.of_forall (hA_eq_all i j)
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact (hχ_cd.contDiffAt.mul (hP_cd i j y (by linarith))).add
        ((contDiffAt_const.sub hχ_cd.contDiffAt).mul contDiffAt_const)
    · have hgt : 1 < ‖y‖ := by linarith
      have hopen : IsOpen {w : Coordinates d | 1 < ‖w‖} :=
        isOpen_lt continuous_const continuous_norm
      have hev : A i j =ᶠ[𝓝 y] fun _ => (if i = j then lam₀ else 0) := by
        filter_upwards [hopen.mem_nhds hgt] with w hw
        rw [hA_eq_all, hχ_zero_ge1 w (le_of_lt hw)]
        simp
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hq_cd : ContDiff ℝ ∞ q := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : ‖y‖ < 2
    · have hev : q =ᶠ[𝓝 y] fun w => χ_ w * q_raw w := Eventually.of_forall hq_eq_all
      exact (hχ_cd.contDiffAt.mul (hq_raw_cd y (by linarith))).congr_of_eventuallyEq hev
    · have hgt : 1 < ‖y‖ := by linarith
      have hopen : IsOpen {w : Coordinates d | 1 < ‖w‖} :=
        isOpen_lt continuous_const continuous_norm
      have hev : q =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hgt] with w hw
        rw [hq_eq_all, hχ_zero_ge1 w (le_of_lt hw), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hq_supp : HasCompactSupport q := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Coordinates d) 1) ?_
    intro y hy
    rw [mem_closedBall_zero_iff]
    by_contra hgt
    have h0 : χ_ y = 0 := hχ_zero_ge1 y (by linarith)
    exact hy (by rw [hq_eq_all, h0, zero_mul])
  have hA_symm : ∀ i j y, A i j y = A j i y := by
    intro i j y
    rw [hA_eq_all, hA_eq_all, hP_symm i j y]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := fun h => hij h.symm
      simp [hij, hji]
  have hA_outside : ∀ y, 1 ≤ ‖y‖ → ∀ i j, A i j y = if i = j then lam₀ else 0 := by
    intro y hy i j
    rw [hA_eq_all, hχ_zero_ge1 y hy]
    simp
  have hA_ell : ∀ y ξ : Coordinates d, lam₀ * (∑ i : Fin d, (ξ i) ^ 2) ≤
      ∑ i : Fin d, ∑ j : Fin d, A i j y * ξ i * ξ j := by
    intro y ξ
    have hχ_nonneg : 0 ≤ χ_ y := b_cut.nonneg
    have hχ_le1 : χ_ y ≤ 1 := b_cut.le_one
    have hdiag : ∑ i : Fin d, ∑ j : Fin d, (if i = j then lam₀ else 0) * ξ i * ξ j =
        lam₀ * ∑ i : Fin d, (ξ i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [sq]; ring
      · intro j _ hji
        have hij : i ≠ j := fun h => hji h.symm
        simp [hij]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hdecomp : ∑ i : Fin d, ∑ j : Fin d, A i j y * ξ i * ξ j =
        χ_ y * (∑ i : Fin d, ∑ j : Fin d, P i j y * ξ i * ξ j) +
        (1 - χ_ y) * (lam₀ * ∑ i : Fin d, (ξ i) ^ 2) := by
      rw [← hdiag, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hA_eq_all]
      ring
    rw [hdecomp]
    by_cases hy : y ∈ Metric.closedBall (0 : Coordinates d) 1
    · have hP := hP_ell y hy ξ
      nlinarith
    · have hnorm : 1 ≤ ‖y‖ := by
        rw [mem_closedBall_zero_iff] at hy
        linarith
      rw [hχ_zero_ge1 y hnorm]
      simp
  -- Verify `divOp A u y = q y * u y` for all `y ∈ ball 0 (3/4)`
  have hpde_u : ∀ y ∈ Metric.ball (0 : Coordinates d) (3 / 4), divOp A u y = q y * u y := by
    intro y hy
    have hy_lt : ‖y‖ < 3 / 4 := by simpa [mem_ball_zero_iff] using hy
    have hopen : IsOpen (Metric.ball (0 : Coordinates d) (3 / 4)) := Metric.isOpen_ball
    have hχ_one_nhds : ∀ᶠ w in 𝓝 y, χ_ w = 1 := by
      filter_upwards [hopen.mem_nhds hy] with w hw
      exact b_cut.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)
    have hqy : q y = q_raw y := by
      rw [hq_eq_all, hχ_one_nhds.self_of_nhds, one_mul]
    rw [hqy]
    unfold divOp
    have hsum_eq : ∑ i : Fin d, pderiv i (fun w => ∑ j : Fin d, A i j w * pderiv j u w) y =
        ∑ i : Fin d, pderiv i (fun w => ∑ j : Fin d, P i j w * pderiv j u w) y := by
      refine Finset.sum_congr rfl fun i _ => pderiv_congr_nhds ?_ i
      filter_upwards [hχ_one_nhds] with w hw
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hA_eq_all, hw]
      ring
    rw [hsum_eq]
    -- Chain rule on `u w = f_chart (z₀ + r • w)` near `y`
    have hball2 : Metric.ball (0 : Coordinates d) 2 ∈ 𝓝 y :=
      Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith)
    have hflux_chain : ∀ i : Fin d,
        (fun w => ∑ j : Fin d, P i j w * pderiv j u w) =ᶠ[𝓝 y]
        fun w => r * (volumeDensity F (ψ w) * ∑ j : Fin d,
          ((metricMatrix F (ψ w))⁻¹) i j * fderiv ℝ f_chart (ψ w) (coordinateVector j)) := by
      intro i
      filter_upwards [hball2] with w hw
      have hzw : ψ w ∈ φ.target := hψ_mem w (by rw [mem_ball_zero_iff] at hw; linarith)
      have hdf_w : DifferentiableAt ℝ f_chart (ψ w) :=
        (hf_chart_cd (ψ w) hzw).differentiableAt two_ne_zero
      have hdu : ∀ j : Fin d, pderiv j u w = r * fderiv ℝ f_chart (ψ w) (coordinateVector j) :=
        fun j => pderiv_comp_affine z₀ r hdf_w j
      dsimp [P]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hdu j]
      ring
    have hzy : ψ y ∈ φ.target := hψ_mem y (by linarith)
    have hvol_pos : 0 < volumeDensity F (ψ y) := volumeDensity_pos (hF_inj (ψ y) hzy)
    have hterm_chain : ∀ i : Fin d,
        pderiv i (fun w => ∑ j : Fin d, P i j w * pderiv j u w) y =
        r ^ 2 * fderiv ℝ (fun z => volumeDensity F z * ∑ j : Fin d,
          ((metricMatrix F z)⁻¹) i j * fderiv ℝ f_chart z (coordinateVector j))
          (ψ y) (coordinateVector i) := by
      intro i
      let G_i : Coordinates d → ℝ := fun z => volumeDensity F z * ∑ j : Fin d,
        ((metricMatrix F z)⁻¹) i j * fderiv ℝ f_chart z (coordinateVector j)
      have hGi_cd : ContDiffAt ℝ 1 G_i (ψ y) := by
        refine ((volumeDensity_contDiffAt (hF_cd (ψ y) hzy) (hF_inj (ψ y) hzy)).of_le (by simp)).mul
          (ContDiffAt.sum fun j _ => ?_)
        exact ((metricMatrix_inv_entry_contDiffAt (hF_cd (ψ y) hzy) (hF_inj (ψ y) hzy) i j).of_le (by simp)).mul
          (((hf_chart_cd (ψ y) hzy).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
      have hGi_ψ_diff : DifferentiableAt ℝ (fun w => G_i (ψ w)) y :=
        (hGi_cd.comp y (hψ_cd.contDiffAt.of_le one_le_smooth_top)).differentiableAt one_ne_zero
      rw [pderiv_congr_nhds (hflux_chain i) i, pderiv_const_mul r hGi_ψ_diff i]
      have hcomp_i := pderiv_comp_affine z₀ r (hGi_cd.differentiableAt one_ne_zero) i
      change r * pderiv i (fun w => G_i (z₀ + r • w)) y = _
      rw [hcomp_i]
      unfold pderiv
      dsimp [ψ, G_i]
      ring
    simp_rw [hterm_chain, ← Finset.mul_sum]
    have hlap := hpde_chart (ψ y) hzy
    unfold laplaceBeltrami at hlap
    have hsum_lap : ∑ i : Fin d, fderiv ℝ (fun z => volumeDensity F z * ∑ j : Fin d,
        ((metricMatrix F z)⁻¹) i j * fderiv ℝ f_chart z (coordinateVector j))
        (ψ y) (coordinateVector i) =
        -(energy * f_chart (ψ y)) * volumeDensity F (ψ y) := by
      have hv_ne : volumeDensity F (ψ y) ≠ 0 := ne_of_gt hvol_pos
      calc
        _ = volumeDensity F (ψ y) * ((volumeDensity F (ψ y))⁻¹ *
              ∑ i : Fin d, fderiv ℝ (fun z => volumeDensity F z * ∑ j : Fin d,
                ((metricMatrix F z)⁻¹) i j * fderiv ℝ f_chart z (coordinateVector j))
                (ψ y) (coordinateVector i)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hv_ne, one_mul]
        _ = volumeDensity F (ψ y) * (-(energy * f_chart (ψ y))) := by rw [hlap]
        _ = -(energy * f_chart (ψ y)) * volumeDensity F (ψ y) := by ring
    rw [hsum_lap]
    dsimp [q_raw, u]
    ring
  -- Apply local Euclidean elliptic regularity to obtain `ContDiffAt ℝ ∞ u 0`
  have hu_smooth_0 : ContDiffAt ℝ ∞ u 0 :=
    hlocal d hd1 A q u lam₀ hlam₀_pos hA_cd hA_symm hA_outside hA_ell hq_cd hq_supp hu_cd hpde_u
  -- Unscale `u (r⁻¹ • (z - z₀)) = f_chart z` to obtain `ContDiffAt ℝ ∞ f_chart z₀`
  let ψ_inv : Coordinates d → Coordinates d := fun z => r⁻¹ • (z - z₀)
  have hψ_inv_cd : ContDiff ℝ ∞ ψ_inv :=
    (contDiff_id.sub contDiff_const).const_smul r⁻¹
  have hψ_inv_0 : ψ_inv z₀ = 0 := by simp [ψ_inv]
  have hf_chart_eq : f_chart = fun z => u (ψ_inv z) := by
    ext z
    dsimp [u, ψ, ψ_inv]
    rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]
  have hf_chart_smooth : ContDiffAt ℝ ∞ f_chart z₀ := by
    rw [hf_chart_eq]
    have h0 : ContDiffAt ℝ ∞ u (ψ_inv z₀) := by rwa [hψ_inv_0]
    exact h0.comp z₀ hψ_inv_cd.contDiffAt
  -- Lift `ContDiffAt ℝ ∞ (f ∘ φ.symm) (φ x₀)` to `ContMDiffAt ... ∞ f x₀`
  have hcmd_f_chart : ContMDiffAt (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ f_chart (φ x₀) :=
    contMDiffAt_iff_contDiffAt.mpr hf_chart_smooth
  have hφ_cmd : ContMDiffAt (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, Coordinates d)) ∞ φ x₀ :=
    contMDiffAt_of_mem_maximalAtlas hφ_mem hx₀
  have hcomp_cmd : ContMDiffAt (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ (f_chart ∘ φ) x₀ :=
    ContMDiffAt.comp x₀ hcmd_f_chart hφ_cmd
  have hev_f : f =ᶠ[𝓝 x₀] f_chart ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hx₀] with y hy
    simp [f_chart, φ.left_inv hy]
  exact hcomp_cmd.congr_of_eventuallyEq hev_f

/- ## Module 2: Part2_BernsteinH2Estimate.lean -/

/- ### Pointwise Spectral Trace Lower Bound `lam₀² ∑_{i,k} M_{ik}² ≤ tr(A M A Mᵀ)` -/

lemma pointwise_trace_AMAMT_ge {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} {lam₀ : ℝ}
    (hlam₀ : 0 < lam₀) (hGs : ∀ i j, G i j = G j i)
    (hG_ell : ∀ ξ : Coordinates d, lam₀ * (∑ i : Fin d, (ξ i) ^ 2) ≤
      ∑ i : Fin d, ∑ j : Fin d, G i j * ξ i * ξ j)
    (M : Fin d → Fin d → ℝ) :
    lam₀ ^ 2 * (∑ i : Fin d, ∑ k : Fin d, (M i k) ^ 2) ≤
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        G i j * G k l * M i k * M j l := by
  have hGH : G.IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose, hGs j i]
  let b := hGH.eigenvectorBasis
  let ev := hGH.eigenvalues
  have hb_repr : ∀ (i : Fin d) (a : Fin d),
      (b.repr (WithLp.toLp 2 (coordinateVector i))).ofLp a = (b a).ofLp i := by
    intro i a
    rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [coordinateVector, dotProduct, Pi.single_apply]
  let B_mat : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a i => (b a).ofLp i
  let D_mat : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal ev
  let M_mat : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i k => M i k
  have hBTB : B_matᵀ * B_mat = 1 := by
    ext i i'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, B_mat, Matrix.of_apply]
    let ei : Ambient d := WithLp.toLp 2 (coordinateVector i)
    let ei' : Ambient d := WithLp.toLp 2 (coordinateVector i')
    have hiso : inner ℝ (b.repr ei) (b.repr ei') = inner ℝ ei ei' :=
      b.repr.inner_map_map ei ei'
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hiso
    simp only [star_trivial, dotProduct] at hiso
    have hlhs : (∑ a : Fin d, (b.repr ei').ofLp a * (b.repr ei).ofLp a) =
        ∑ a : Fin d, (b a).ofLp i * (b a).ofLp i' := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hb_repr i a, hb_repr i' a, mul_comm]
    have hrhs : (∑ k : Fin d, ei'.ofLp k * ei.ofLp k) = if i = i' then 1 else 0 := by
      by_cases h : i = i'
      · subst h
        rw [if_pos rfl, Finset.sum_eq_single i]
        · simp [ei, ei', coordinateVector]
        · intro k _ hki; simp [ei, ei', coordinateVector, Pi.single_eq_of_ne hki]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · rw [if_neg h]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hki : k = i
        · subst hki
          have hne : k ≠ i' := h
          simp [ei, ei', coordinateVector, Pi.single_eq_of_ne hne]
        · simp [ei, ei', coordinateVector, Pi.single_eq_of_ne hki]
    rw [← hlhs, hiso, hrhs]
  have hev_ge : ∀ a : Fin d, lam₀ ≤ ev a := by
    intro a
    have hnorm : ‖b a‖ = 1 := b.orthonormal.1 a
    have hdot1 : (b a).ofLp ⬝ᵥ (b a).ofLp = 1 := by
      have h1 : ‖b a‖ ^ 2 = 1 := by rw [hnorm]; norm_num
      have h2 : inner ℝ (b a) (b a) = 1 := by rw [real_inner_self_eq_norm_sq, h1]
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h2
    have hsum1 : ∑ i : Fin d, ((b a).ofLp i) ^ 2 = 1 := by
      simpa [dotProduct, sq] using hdot1
    have hmv : G.mulVec (b a).ofLp = ev a • (b a).ofLp := hGH.mulVec_eigenvectorBasis a
    have hquad_ev : ∑ i : Fin d, ∑ j : Fin d, G i j * (b a).ofLp i * (b a).ofLp j = ev a := by
      rw [bilinear_sum_eq_dotProduct_mulVec G, hmv, dotProduct_smul, smul_eq_mul, hdot1, mul_one]
    have hell := hG_ell (b a).ofLp
    rw [hsum1, mul_one, hquad_ev] at hell
    exact hell
  have hG_eq : G = B_matᵀ * D_mat * B_mat := by
    ext i j
    let ej : Ambient d := WithLp.toLp 2 (coordinateVector j)
    have hrepr : ej = ∑ a : Fin d, (b.repr ej).ofLp a • b a := (b.sum_repr ej).symm
    have hej_ofLp : coordinateVector j = ∑ a : Fin d, (b a).ofLp j • (b a).ofLp := by
      ext m
      have hm := congrArg (fun x : Ambient d => x.ofLp m) hrepr
      simpa [ej, hb_repr j, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hm
    have hcol : G.mulVec (coordinateVector j) = ∑ a : Fin d, ((b a).ofLp j * ev a) • (b a).ofLp := by
      rw [hej_ofLp, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mulVec_smul, hGH.mulVec_eigenvectorBasis a, smul_smul]
    have hGij : G i j = (G.mulVec (coordinateVector j)) i := by
      simp [Matrix.mulVec, dotProduct, coordinateVector, Pi.single_apply]
    rw [hGij, hcol, Finset.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [D_mat, Matrix.mul_diagonal, Matrix.transpose_apply, B_mat, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  let N_mat : Matrix (Fin d) (Fin d) ℝ := B_mat * M_mat * B_matᵀ
  have hsum_to_trace :
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        G i j * G k l * M i k * M j l =
      Matrix.trace (G * M_mat * G * M_matᵀ) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    simp only [M_mat, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    trans (∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, G i j * G k l * M i k * M j l)
    · rw [Finset.sum_comm]
    trans (∑ k : Fin d, ∑ l : Fin d, ∑ i : Fin d, G i j * G k l * M i k * M j l)
    · refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun i _ => ?_
    rw [hGs i j]
    ring
  have htrace_N :
      Matrix.trace (G * M_mat * G * M_matᵀ) =
      Matrix.trace (D_mat * N_mat * D_mat * N_matᵀ) := by
    have hNT : N_matᵀ = B_mat * M_matᵀ * B_matᵀ := by
      dsimp [N_mat]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    calc
      Matrix.trace (G * M_mat * G * M_matᵀ)
          = Matrix.trace ((B_matᵀ * (D_mat * B_mat * M_mat * B_matᵀ * D_mat * B_mat * M_matᵀ))) := by
              rw [hG_eq]
              simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((D_mat * B_mat * M_mat * B_matᵀ * D_mat * B_mat * M_matᵀ) * B_matᵀ) :=
              Matrix.trace_mul_comm _ _
      _ = Matrix.trace (D_mat * N_mat * D_mat * N_matᵀ) := by
              rw [hNT]
              dsimp [N_mat]
              simp only [Matrix.mul_assoc]
  have hdiag_N :
      Matrix.trace (D_mat * N_mat * D_mat * N_matᵀ) =
      ∑ a : Fin d, ∑ c : Fin d, ev a * ev c * (N_mat a c) ^ 2 := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [D_mat, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
    ring
  have hnorm_N :
      ∑ a : Fin d, ∑ c : Fin d, (N_mat a c) ^ 2 =
      ∑ i : Fin d, ∑ k : Fin d, (M i k) ^ 2 := by
    have ht1 : ∑ a : Fin d, ∑ c : Fin d, (N_mat a c) ^ 2 = Matrix.trace (N_mat * N_matᵀ) := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    have ht2 : ∑ i : Fin d, ∑ k : Fin d, (M i k) ^ 2 = Matrix.trace (M_mat * M_matᵀ) := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
      rfl
    rw [ht1, ht2]
    have hNT : N_matᵀ = B_mat * M_matᵀ * B_matᵀ := by
      dsimp [N_mat]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    calc
      Matrix.trace (N_mat * N_matᵀ)
          = Matrix.trace (B_mat * (M_mat * (B_matᵀ * B_mat) * M_matᵀ * B_matᵀ)) := by
              rw [hNT]; dsimp [N_mat]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((M_mat * 1 * M_matᵀ * B_matᵀ) * B_mat) := by
              rw [hBTB]; exact Matrix.trace_mul_comm B_mat _
      _ = Matrix.trace (M_mat * M_matᵀ * (B_matᵀ * B_mat)) := by
              rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Matrix.trace (M_mat * M_matᵀ) := by
              rw [hBTB, Matrix.mul_one]
  rw [hsum_to_trace, htrace_N, hdiag_N, ← hnorm_N, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have h1 : lam₀ ≤ ev a := hev_ge a
  have h2 : lam₀ ≤ ev c := hev_ge c
  have hprod : lam₀ ^ 2 ≤ ev a * ev c := by nlinarith
  exact mul_le_mul_of_nonneg_right hprod (sq_nonneg _)

/- ### Expansion, Support, and Elementary Finite-Sum Cauchy–Schwarz Helpers -/

lemma divOp_expand_C2 {d : ℕ} (A : Fin d → Fin d → Coordinates d → ℝ)
    (hA_cd : ∀ i j, ContDiff ℝ ∞ (A i j))
    {w : Coordinates d → ℝ} {y : Coordinates d} (hw : ContDiffAt ℝ 2 w y) :
    divOp A w y =
      (∑ i : Fin d, ∑ j : Fin d, A i j y * pderiv i (pderiv j w) y) +
      (∑ i : Fin d, ∑ j : Fin d, pderiv i (A i j) y * pderiv j w y) := by
  unfold divOp
  have hterm : ∀ i : Fin d,
      pderiv i (fun z => ∑ j : Fin d, A i j z * pderiv j w z) y =
        ∑ j : Fin d, (A i j y * pderiv i (pderiv j w) y + pderiv i (A i j) y * pderiv j w y) := by
    intro i
    rw [pderiv_sum Finset.univ]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hdA : DifferentiableAt ℝ (A i j) y := (hA_cd i j).differentiable (by simp) y
      have hdw : DifferentiableAt ℝ (pderiv j w) y := by
        have h1 : ContDiffAt ℝ 1 (pderiv j w) y :=
          (hw.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
        exact h1.differentiableAt one_ne_zero
      exact pderiv_mul hdA hdw i
    · intro j _
      have hdA : DifferentiableAt ℝ (A i j) y := (hA_cd i j).differentiable (by simp) y
      have hdw : DifferentiableAt ℝ (pderiv j w) y :=
        ((hw.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
      exact hdA.mul hdw
  simp_rw [hterm, Finset.sum_add_distrib]

lemma hasCompactSupport_of_tsupport_subset_ball {d : ℕ} {g : Coordinates d → ℝ} {R : ℝ}
    (h : tsupport g ⊆ Metric.ball (0 : Coordinates d) R) :
    HasCompactSupport g :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Coordinates d) R)
    ((subset_tsupport g).trans (h.trans Metric.ball_subset_closedBall))

lemma zero_outside_tsupport {d : ℕ} {g : Coordinates d → ℝ} {y : Coordinates d}
    (hy : y ∉ tsupport g) : g =ᶠ[𝓝 y] 0 := by
  filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hy] with w hw
  by_contra hne
  exact hw (subset_tsupport g hne)

lemma apply_eq_zero_of_notMem_tsupport {d : ℕ} {g : Coordinates d → ℝ} {y : Coordinates d}
    (hy : y ∉ tsupport g) : g y = 0 :=
  (zero_outside_tsupport hy).self_of_nhds

lemma tsupport_pderiv_subset {d : ℕ} (g : Coordinates d → ℝ) (i : Fin d) :
    tsupport (pderiv i g) ⊆ tsupport g := by
  refine closure_minimal ?_ (isClosed_tsupport g)
  intro y hy
  by_contra hnot
  exact hy (pderiv_eq_zero_of_eventuallyEq_zero (zero_outside_tsupport hnot) i)

lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ s, x i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (x i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) x
  simpa using h

/- ### `H²` Energy Inequality for `ψ ∈ C_c^∞(ball 0 1)` -/

lemma H2_energy_estimate_smooth
    {d : ℕ} (hd1 : 1 ≤ d)
    (A : Fin d → Fin d → Coordinates d → ℝ) (lam₀ : ℝ) (hlam₀ : 0 < lam₀)
    (hA_cd : ∀ i j, ContDiff ℝ ∞ (A i j))
    (hA_symm : ∀ i j y, A i j y = A j i y)
    (hA_ell : ∀ y ξ : Coordinates d, lam₀ * (∑ i : Fin d, (ξ i) ^ 2) ≤
      ∑ i : Fin d, ∑ j : Fin d, A i j y * ξ i * ξ j)
    {B_A : ℝ} (hBA_pos : 1 ≤ B_A)
    (hA_bound : ∀ y ∈ Metric.closedBall (0 : Coordinates d) 1, ∀ i j, |A i j y| ≤ B_A)
    (hdA_bound : ∀ y ∈ Metric.closedBall (0 : Coordinates d) 1, ∀ m i j, |pderiv m (A i j) y| ≤ B_A) :
    let C₁ : ℝ := (2 * lam₀)⁻¹
    let C₂ : ℝ := 4 / lam₀ ^ 2
    let C₃ : ℝ := (4 * (d : ℝ) ^ 3 * B_A ^ 2 + 128 * (d : ℝ) ^ 5 * B_A ^ 4 / lam₀ ^ 2) / lam₀ ^ 2
    let C_ell : ℝ := 1 + C₁ + C₂ + C₃ * C₁
    ∀ ψ : Coordinates d → ℝ,
      ContDiff ℝ ∞ ψ →
      tsupport ψ ⊆ Metric.ball (0 : Coordinates d) 1 →
      (∫ y, (ψ y) ^ 2) +
        (∑ i : Fin d, ∫ y, (pderiv i ψ y) ^ 2) +
        (∑ i : Fin d, ∑ k : Fin d, ∫ y, (pderiv i (pderiv k ψ) y) ^ 2) ≤
        C_ell * ((∫ y, (divOp A ψ y) ^ 2) + (∫ y, (ψ y) ^ 2)) := by
  intro C₁ C₂ C₃ C_ell ψ hψ_cd hψ_tsupp
  have hψ_supp : HasCompactSupport ψ := hasCompactSupport_of_tsupport_subset_ball hψ_tsupp
  have hψ_K1 : tsupport ψ ⊆ Metric.closedBall (0 : Coordinates d) 1 :=
    hψ_tsupp.trans Metric.ball_subset_closedBall
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1)
  have hdψ_cd : ∀ i, ContDiff ℝ ∞ (pderiv i ψ) := fun i => pderiv_contDiff_top hψ_cd i
  have hddψ_cd : ∀ i k, ContDiff ℝ ∞ (pderiv i (pderiv k ψ)) :=
    fun i k => pderiv_contDiff_top (hdψ_cd k) i
  have hdψ_tsupp : ∀ i, tsupport (pderiv i ψ) ⊆ tsupport ψ := fun i => tsupport_pderiv_subset ψ i
  have hddψ_tsupp : ∀ i k, tsupport (pderiv i (pderiv k ψ)) ⊆ tsupport ψ :=
    fun i k => (tsupport_pderiv_subset (pderiv k ψ) i).trans (hdψ_tsupp k)
  have hdψ_supp : ∀ i, HasCompactSupport (pderiv i ψ) := fun i =>
    HasCompactSupport.of_support_subset_isCompact hψ_supp
      ((subset_tsupport _).trans (hdψ_tsupp i))
  have hddψ_supp : ∀ i k, HasCompactSupport (pderiv i (pderiv k ψ)) := fun i k =>
    HasCompactSupport.of_support_subset_isCompact hψ_supp
      ((subset_tsupport _).trans (hddψ_tsupp i k))
  have hdiv_cd : ContDiff ℝ ∞ (divOp A ψ) := by
    unfold divOp
    refine ContDiff.sum fun i _ => pderiv_contDiff_top ?_ i
    exact ContDiff.sum fun j _ => (hA_cd i j).mul (hdψ_cd j)
  have hdiv_tsupp : tsupport (divOp A ψ) ⊆ tsupport ψ := by
    refine closure_minimal ?_ (isClosed_tsupport ψ)
    intro y hy
    by_contra hnot
    have hzero : divOp A ψ y = 0 := by
      rw [divOp_expand_C2 A hA_cd (hψ_cd.contDiffAt.of_le two_le_smooth_top)]
      have hd0 : ∀ j, pderiv j ψ y = 0 :=
        fun j => apply_eq_zero_of_notMem_tsupport fun hm => hnot (hdψ_tsupp j hm)
      have hdd0 : ∀ i j, pderiv i (pderiv j ψ) y = 0 :=
        fun i j => apply_eq_zero_of_notMem_tsupport fun hm => hnot (hddψ_tsupp i j hm)
      simp [hd0, hdd0]
    exact hy hzero
  have hdiv_supp : HasCompactSupport (divOp A ψ) :=
    HasCompactSupport.of_support_subset_isCompact hψ_supp ((subset_tsupport _).trans hdiv_tsupp)
  have hint_of_supp : ∀ {g : Coordinates d → ℝ}, Continuous g →
      (∀ y, y ∉ tsupport ψ → g y = 0) → Integrable g := fun hg h0 =>
    hg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hψ_supp fun y hy => by
        by_contra hnot; exact hy (h0 y hnot))
  have hint_ψ2 : Integrable (fun y => (ψ y) ^ 2) :=
    hint_of_supp (hψ_cd.continuous.pow 2) fun y hy => by simp [apply_eq_zero_of_notMem_tsupport hy]
  have hint_div2 : Integrable (fun y => (divOp A ψ y) ^ 2) :=
    hint_of_supp (hdiv_cd.continuous.pow 2) fun y hy =>
      by simp [apply_eq_zero_of_notMem_tsupport (fun hm => hy (hdiv_tsupp hm))]
  have hint_dψ2 : ∀ i, Integrable (fun y => (pderiv i ψ y) ^ 2) := fun i =>
    hint_of_supp ((hdψ_cd i).continuous.pow 2) fun y hy =>
      by simp [apply_eq_zero_of_notMem_tsupport (fun hm => hy (hdψ_tsupp i hm))]
  have hint_ddψ2 : ∀ i k, Integrable (fun y => (pderiv i (pderiv k ψ) y) ^ 2) := fun i k =>
    hint_of_supp ((hddψ_cd i k).continuous.pow 2) fun y hy =>
      by simp [apply_eq_zero_of_notMem_tsupport (fun hm => hy (hddψ_tsupp i k hm))]
  -- Step 1: First-derivative (`H¹`) energy estimate
  have hH1 : ∑ i : Fin d, ∫ y, (pderiv i ψ y) ^ 2 ≤
      C₁ * ((∫ y, (divOp A ψ y) ^ 2) + (∫ y, (ψ y) ^ 2)) := by
    let flux : Fin d → Coordinates d → ℝ := fun i w => ∑ j : Fin d, A i j w * pderiv j ψ w
    have hflux_cd : ∀ i, ContDiff ℝ ∞ (flux i) := fun i =>
      ContDiff.sum fun j _ => (hA_cd i j).mul (hdψ_cd j)
    have hflux_zero : ∀ i y, y ∉ tsupport ψ → flux i y = 0 := by
      intro i y hy
      dsimp [flux]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [apply_eq_zero_of_notMem_tsupport (fun hm => hy (hdψ_tsupp j hm)), mul_zero]
    have hdflux_zero : ∀ i y, y ∉ tsupport ψ → pderiv i (flux i) y = 0 := by
      intro i y hy
      have hev : flux i =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with w hw
        exact hflux_zero i w hw
      exact pderiv_eq_zero_of_eventuallyEq_zero hev i
    have hibp_i : ∀ i : Fin d,
        ∫ y, (ψ y * pderiv i (flux i) y + pderiv i ψ y * flux i y) = 0 := by
      intro i
      let Vi : Coordinates d → ℝ := fun w => ψ w * flux i w
      have hVi_cd : ContDiff ℝ 1 Vi := (hψ_cd.mul (hflux_cd i)).of_le one_le_smooth_top
      have hVi_supp : HasCompactSupport Vi :=
        HasCompactSupport.of_support_subset_isCompact hψ_supp fun y hy =>
          subset_tsupport ψ fun h0 => hy (by simp [Vi, h0])
      have hzero := integral_partial_deriv_eq_zero Vi hVi_cd hVi_supp i
      have hcongr : (fun y => fderiv ℝ Vi y (coordinateVector i)) =
          fun y => ψ y * pderiv i (flux i) y + pderiv i ψ y * flux i y := by
        ext y
        exact pderiv_mul (hψ_cd.differentiable (by simp) y)
          ((hflux_cd i).differentiable (by simp) y) i
      rwa [← hcongr]
    have hint1 : ∀ i, Integrable (fun y => ψ y * pderiv i (flux i) y) := fun i =>
      hint_of_supp (hψ_cd.continuous.mul (pderiv_contDiff_top (hflux_cd i) i).continuous)
        fun y hy => by simp [apply_eq_zero_of_notMem_tsupport hy]
    have hint2 : ∀ i, Integrable (fun y => pderiv i ψ y * flux i y) := fun i =>
      hint_of_supp ((hdψ_cd i).continuous.mul (hflux_cd i).continuous)
        fun y hy => by simp [hflux_zero i y hy]
    have hsum_zero :
        (∫ y, ψ y * divOp A ψ y) +
        (∫ y, ∑ i : Fin d, ∑ j : Fin d, A i j y * pderiv i ψ y * pderiv j ψ y) = 0 := by
      have h0 : ∫ y, ∑ i : Fin d, (ψ y * pderiv i (flux i) y + pderiv i ψ y * flux i y) = 0 := by
        have hint12 : ∀ i : Fin d,
            Integrable (fun y => ψ y * pderiv i (flux i) y + pderiv i ψ y * flux i y) :=
          fun i => (hint1 i).add (hint2 i)
        rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hint12 i)]
        simp [hibp_i]
      have hpt : (fun y => ∑ i : Fin d, (ψ y * pderiv i (flux i) y + pderiv i ψ y * flux i y)) =
          fun y => ψ y * divOp A ψ y +
            ∑ i : Fin d, ∑ j : Fin d, A i j y * pderiv i ψ y * pderiv j ψ y := by
        ext y
        rw [Finset.sum_add_distrib]
        congr 1
        · unfold divOp
          rw [Finset.mul_sum]
        · refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [flux]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      rw [hpt, MeasureTheory.integral_add] at h0
      · exact h0
      · exact hint_of_supp (hψ_cd.continuous.mul hdiv_cd.continuous)
          fun y hy => by simp [apply_eq_zero_of_notMem_tsupport hy]
      · refine MeasureTheory.integrable_finsetSum _ fun i _ => ?_
        have heq : (fun y => ∑ j : Fin d, A i j y * pderiv i ψ y * pderiv j ψ y) =
            fun y => pderiv i ψ y * flux i y := by
          ext y; dsimp [flux]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [heq]
        exact hint2 i
    have hquad_int :
        lam₀ * (∑ i : Fin d, ∫ y, (pderiv i ψ y) ^ 2) ≤
        ∫ y, ∑ i : Fin d, ∑ j : Fin d, A i j y * pderiv i ψ y * pderiv j ψ y := by
      rw [← MeasureTheory.integral_finsetSum _ fun i _ => hint_dψ2 i,
          ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono
        ((MeasureTheory.integrable_finsetSum _ fun i _ => hint_dψ2 i).const_mul lam₀) ?_ ?_
      · refine MeasureTheory.integrable_finsetSum _ fun i _ => ?_
        refine MeasureTheory.integrable_finsetSum _ fun j _ => ?_
        exact hint_of_supp (((hA_cd i j).continuous.mul (hdψ_cd i).continuous).mul (hdψ_cd j).continuous)
          fun y hy => by simp [apply_eq_zero_of_notMem_tsupport (fun hm => hy (hdψ_tsupp j hm))]
      · intro y
        exact hA_ell y (fun i => pderiv i ψ y)
    have hprod_bound :
        -∫ y, ψ y * divOp A ψ y ≤
        (1 / 2 : ℝ) * ((∫ y, (divOp A ψ y) ^ 2) + (∫ y, (ψ y) ^ 2)) := by
      rw [← MeasureTheory.integral_neg, ← MeasureTheory.integral_add hint_div2 hint_ψ2,
          ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono ?_ ((hint_div2.add hint_ψ2).const_mul (1 / 2)) ?_
      · exact (hint_of_supp (hψ_cd.continuous.mul hdiv_cd.continuous)
          fun y hy => by simp [apply_eq_zero_of_notMem_tsupport hy]).neg
      · intro y
        have hsq : 0 ≤ (divOp A ψ y + ψ y) ^ 2 := sq_nonneg _
        nlinarith
    have hle_lam : lam₀ * (∑ i : Fin d, ∫ y, (pderiv i ψ y) ^ 2) ≤
        (1 / 2 : ℝ) * ((∫ y, (divOp A ψ y) ^ 2) + (∫ y, (ψ y) ^ 2)) := by
      linarith
    have hC1 : C₁ = (2 * lam₀)⁻¹ := rfl
    rw [hC1]
    have h2lam : 0 < 2 * lam₀ := by linarith
    rw [inv_mul_eq_div, le_div_iff₀' h2lam]
    linarith
  -- Step 2: Double integration by parts on `L₀ ψ = ∑_{i,j} A_{ij} ∂_i ∂_j ψ`
  let L₀ : Coordinates d → ℝ := fun y => ∑ i : Fin d, ∑ j : Fin d, A i j y * pderiv i (pderiv j ψ) y
  have hL₀_cd : ContDiff ℝ ∞ L₀ :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hA_cd i j).mul (hddψ_cd i j)
  have hL₀_zero : ∀ y, y ∉ tsupport ψ → L₀ y = 0 := by
    intro y hy
    dsimp [L₀]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [apply_eq_zero_of_notMem_tsupport (fun hm => hy (hddψ_tsupp i j hm)), mul_zero]
  have hint_L₀2 : Integrable (fun y => (L₀ y) ^ 2) :=
    hint_of_supp (hL₀_cd.continuous.pow 2) fun y hy => by simp [hL₀_zero y hy]
  have hL₀_le_div :
      ∫ y, (L₀ y) ^ 2 ≤
      2 * (∫ y, (divOp A ψ y) ^ 2) +
      (2 * (d : ℝ) ^ 3 * B_A ^ 2) * (∑ j : Fin d, ∫ y, (pderiv j ψ y) ^ 2) := by
    have hrhs_int : Integrable (fun y =>
        2 * (divOp A ψ y) ^ 2 +
        (2 * (d : ℝ) ^ 3 * B_A ^ 2) * (∑ j : Fin d, (pderiv j ψ y) ^ 2)) :=
      (hint_div2.const_mul 2).add
        ((MeasureTheory.integrable_finsetSum _ fun j _ => hint_dψ2 j).const_mul _)
    have hpt : ∀ y, (L₀ y) ^ 2 ≤
        2 * (divOp A ψ y) ^ 2 +
        (2 * (d : ℝ) ^ 3 * B_A ^ 2) * (∑ j : Fin d, (pderiv j ψ y) ^ 2) := by
      intro y
      by_cases hy : y ∈ tsupport ψ
      · have hyK : y ∈ Metric.closedBall (0 : Coordinates d) 1 := hψ_K1 hy
        have hexp := divOp_expand_C2 A hA_cd (hψ_cd.contDiffAt.of_le two_le_smooth_top) (y := y)
        let R1 : ℝ := ∑ i : Fin d, ∑ j : Fin d, pderiv i (A i j) y * pderiv j ψ y
        have hL_sub : L₀ y = divOp A ψ y - R1 := by
          dsimp [L₀, R1] at hexp ⊢
          linarith
        have h2sq : (L₀ y) ^ 2 ≤ 2 * (divOp A ψ y) ^ 2 + 2 * R1 ^ 2 := by
          rw [hL_sub]
          have : 0 ≤ (divOp A ψ y + R1) ^ 2 := sq_nonneg _
          nlinarith
        have hR1_sq : R1 ^ 2 ≤ (d : ℝ) ^ 3 * B_A ^ 2 * ∑ j : Fin d, (pderiv j ψ y) ^ 2 := by
          have hc1 : R1 ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, (∑ j : Fin d, pderiv i (A i j) y * pderiv j ψ y) ^ 2 := by
            simpa [R1] using sq_sum_le_card_mul_sum_sq Finset.univ
              (fun i : Fin d => ∑ j : Fin d, pderiv i (A i j) y * pderiv j ψ y)
          have hc2 : ∀ i : Fin d,
              (∑ j : Fin d, pderiv i (A i j) y * pderiv j ψ y) ^ 2 ≤
              (d : ℝ) * B_A ^ 2 * ∑ j : Fin d, (pderiv j ψ y) ^ 2 := by
            intro i
            have hs1 : (∑ j : Fin d, pderiv i (A i j) y * pderiv j ψ y) ^ 2 ≤
                (d : ℝ) * ∑ j : Fin d, (pderiv i (A i j) y * pderiv j ψ y) ^ 2 := by
              simpa using sq_sum_le_card_mul_sum_sq Finset.univ
                (fun j : Fin d => pderiv i (A i j) y * pderiv j ψ y)
            have hs2 : ∑ j : Fin d, (pderiv i (A i j) y * pderiv j ψ y) ^ 2 ≤
                B_A ^ 2 * ∑ j : Fin d, (pderiv j ψ y) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j _ => ?_
              rw [mul_pow]
              have hb := hdA_bound y hyK i i j
              have hbsq : (pderiv i (A i j) y) ^ 2 ≤ B_A ^ 2 := by
                rw [← sq_abs (pderiv i (A i j) y), ← sq_abs B_A]
                have hBA0 : 0 ≤ B_A := by linarith
                rw [abs_of_nonneg hBA0]
                exact pow_le_pow_left₀ (abs_nonneg _) hb 2
              exact mul_le_mul_of_nonneg_right hbsq (sq_nonneg _)
            calc
              (∑ j : Fin d, pderiv i (A i j) y * pderiv j ψ y) ^ 2
                  ≤ (d : ℝ) * ∑ j : Fin d, (pderiv i (A i j) y * pderiv j ψ y) ^ 2 := hs1
              _ ≤ (d : ℝ) * (B_A ^ 2 * ∑ j : Fin d, (pderiv j ψ y) ^ 2) :=
                  mul_le_mul_of_nonneg_left hs2 hd_pos.le
              _ = (d : ℝ) * B_A ^ 2 * ∑ j : Fin d, (pderiv j ψ y) ^ 2 := by ring
          calc
            R1 ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, ((d : ℝ) * B_A ^ 2 * ∑ j : Fin d, (pderiv j ψ y) ^ 2) :=
              hc1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hc2 i) hd_pos.le)
            _ = (d : ℝ) ^ 3 * B_A ^ 2 * ∑ j : Fin d, (pderiv j ψ y) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
              ring
        linarith
      · rw [hL₀_zero y hy]
        have h1 : 0 ≤ 2 * (divOp A ψ y) ^ 2 := by positivity
        have h2 : 0 ≤ (2 * (d : ℝ) ^ 3 * B_A ^ 2) * (∑ j : Fin d, (pderiv j ψ y) ^ 2) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => sq_nonneg _)
        linarith
    calc
      ∫ y, (L₀ y) ^ 2 ≤ ∫ y, (2 * (divOp A ψ y) ^ 2 +
          (2 * (d : ℝ) ^ 3 * B_A ^ 2) * (∑ j : Fin d, (pderiv j ψ y) ^ 2)) :=
        MeasureTheory.integral_mono hint_L₀2 hrhs_int hpt
      _ = 2 * (∫ y, (divOp A ψ y) ^ 2) +
          (2 * (d : ℝ) ^ 3 * B_A ^ 2) * (∑ j : Fin d, ∫ y, (pderiv j ψ y) ^ 2) := by
        rw [MeasureTheory.integral_add (hint_div2.const_mul 2)
              ((MeasureTheory.integrable_finsetSum _ fun j _ => hint_dψ2 j).const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_finsetSum _ fun j _ => hint_dψ2 j]
  -- Core four-index IBP swapping `(∂_i ∂_j ψ)(∂_k ∂_l ψ)` into `(∂_i ∂_k ψ)(∂_j ∂_l ψ)`
  have hibp_swap : ∀ i j k l : Fin d,
      ∫ y, A i j y * A k l y * pderiv i (pderiv k ψ) y * pderiv j (pderiv l ψ) y =
      (∫ y, A i j y * A k l y * pderiv i (pderiv j ψ) y * pderiv k (pderiv l ψ) y) +
      (∫ y, pderiv j (fun w => A i j w * A k l w) y * pderiv i ψ y * pderiv k (pderiv l ψ) y) -
      (∫ y, pderiv k (fun w => A i j w * A k l w) y * pderiv i ψ y * pderiv j (pderiv l ψ) y) := by
    intro i j k l
    let Φ : Coordinates d → ℝ := fun w => A i j w * A k l w
    have hΦ_cd : ContDiff ℝ ∞ Φ := (hA_cd i j).mul (hA_cd k l)
    let W₁ : Coordinates d → ℝ := fun w => (Φ w * pderiv i ψ w) * pderiv k (pderiv l ψ) w
    let W₂ : Coordinates d → ℝ := fun w => (Φ w * pderiv i ψ w) * pderiv j (pderiv l ψ) w
    have hW₁_cd : ContDiff ℝ 1 W₁ := ((hΦ_cd.mul (hdψ_cd i)).mul (hddψ_cd k l)).of_le one_le_smooth_top
    have hW₂_cd : ContDiff ℝ 1 W₂ := ((hΦ_cd.mul (hdψ_cd i)).mul (hddψ_cd j l)).of_le one_le_smooth_top
    have hW₁_supp : HasCompactSupport W₁ :=
      HasCompactSupport.of_support_subset_isCompact (hdψ_supp i) fun y hy =>
        subset_tsupport (pderiv i ψ) fun h0 => hy (by simp [W₁, h0])
    have hW₂_supp : HasCompactSupport W₂ :=
      HasCompactSupport.of_support_subset_isCompact (hdψ_supp i) fun y hy =>
        subset_tsupport (pderiv i ψ) fun h0 => hy (by simp [W₂, h0])
    have hz₁ := integral_partial_deriv_eq_zero W₁ hW₁_cd hW₁_supp j
    have hz₂ := integral_partial_deriv_eq_zero W₂ hW₂_cd hW₂_supp k
    let T_ikjl : Coordinates d → ℝ := fun y => Φ y * pderiv i (pderiv k ψ) y * pderiv j (pderiv l ψ) y
    let T_ijkl : Coordinates d → ℝ := fun y => Φ y * pderiv i (pderiv j ψ) y * pderiv k (pderiv l ψ) y
    let E₁ : Coordinates d → ℝ := fun y => pderiv j Φ y * pderiv i ψ y * pderiv k (pderiv l ψ) y
    let E₂ : Coordinates d → ℝ := fun y => pderiv k Φ y * pderiv i ψ y * pderiv j (pderiv l ψ) y
    have hpt_cancel : ∀ y : Coordinates d,
        fderiv ℝ W₂ y (coordinateVector k) - fderiv ℝ W₁ y (coordinateVector j) =
        T_ikjl y - T_ijkl y - E₁ y + E₂ y := by
      intro y
      have hdΦ : DifferentiableAt ℝ Φ y := hΦ_cd.differentiable (by simp) y
      have hdi : DifferentiableAt ℝ (pderiv i ψ) y := (hdψ_cd i).differentiable (by simp) y
      have hdΦi : DifferentiableAt ℝ (fun w => Φ w * pderiv i ψ w) y := hdΦ.mul hdi
      have hdkl : DifferentiableAt ℝ (pderiv k (pderiv l ψ)) y := (hddψ_cd k l).differentiable (by simp) y
      have hdjl : DifferentiableAt ℝ (pderiv j (pderiv l ψ)) y := (hddψ_cd j l).differentiable (by simp) y
      have hpW₁ : fderiv ℝ W₁ y (coordinateVector j) =
          (Φ y * pderiv i ψ y) * pderiv j (pderiv k (pderiv l ψ)) y +
          (Φ y * pderiv j (pderiv i ψ) y + pderiv j Φ y * pderiv i ψ y) * pderiv k (pderiv l ψ) y := by
        change pderiv j W₁ y = _
        dsimp [W₁]
        rw [pderiv_mul hdΦi hdkl j, pderiv_mul hdΦ hdi j]
      have hpW₂ : fderiv ℝ W₂ y (coordinateVector k) =
          (Φ y * pderiv i ψ y) * pderiv k (pderiv j (pderiv l ψ)) y +
          (Φ y * pderiv k (pderiv i ψ) y + pderiv k Φ y * pderiv i ψ y) * pderiv j (pderiv l ψ) y := by
        change pderiv k W₂ y = _
        dsimp [W₂]
        rw [pderiv_mul hdΦi hdjl k, pderiv_mul hdΦ hdi k]
      have hc_ji : pderiv j (pderiv i ψ) y = pderiv i (pderiv j ψ) y :=
        pderiv_comm (hψ_cd.contDiffAt.of_le two_le_smooth_top) j i
      have hc_ki : pderiv k (pderiv i ψ) y = pderiv i (pderiv k ψ) y :=
        pderiv_comm (hψ_cd.contDiffAt.of_le two_le_smooth_top) k i
      have hc_jkl : pderiv j (pderiv k (pderiv l ψ)) y = pderiv k (pderiv j (pderiv l ψ)) y :=
        pderiv_comm ((hdψ_cd l).contDiffAt.of_le two_le_smooth_top) j k
      rw [hpW₂, hpW₁, hc_ji, hc_ki, hc_jkl]
      dsimp [T_ikjl, T_ijkl, E₁, E₂]
      ring
    have hint_W₁ : Integrable (fun y => fderiv ℝ W₁ y (coordinateVector j)) :=
      (((hW₁_cd).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hW₁_supp fun y hy => by
          by_contra hnot
          have h0 : W₁ =ᶠ[𝓝 y] 0 := zero_outside_tsupport hnot
          exact hy (pderiv_eq_zero_of_eventuallyEq_zero h0 j))
    have hint_W₂ : Integrable (fun y => fderiv ℝ W₂ y (coordinateVector k)) :=
      (((hW₂_cd).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hW₂_supp fun y hy => by
          by_contra hnot
          have h0 : W₂ =ᶠ[𝓝 y] 0 := zero_outside_tsupport hnot
          exact hy (pderiv_eq_zero_of_eventuallyEq_zero h0 k))
    have hint_Tikjl : Integrable T_ikjl :=
      hint_of_supp ((hΦ_cd.continuous.mul (hddψ_cd i k).continuous).mul (hddψ_cd j l).continuous)
        fun y hy => by simp [T_ikjl, apply_eq_zero_of_notMem_tsupport (fun hm => hy (hddψ_tsupp i k hm))]
    have hint_Tijkl : Integrable T_ijkl :=
      hint_of_supp ((hΦ_cd.continuous.mul (hddψ_cd i j).continuous).mul (hddψ_cd k l).continuous)
        fun y hy => by simp [T_ijkl, apply_eq_zero_of_notMem_tsupport (fun hm => hy (hddψ_tsupp i j hm))]
    have hint_E₁ : Integrable E₁ :=
      hint_of_supp (((pderiv_contDiff_top hΦ_cd j).continuous.mul (hdψ_cd i).continuous).mul (hddψ_cd k l).continuous)
        fun y hy => by simp [E₁, apply_eq_zero_of_notMem_tsupport (fun hm => hy (hdψ_tsupp i hm))]
    have hint_E₂ : Integrable E₂ :=
      hint_of_supp (((pderiv_contDiff_top hΦ_cd k).continuous.mul (hdψ_cd i).continuous).mul (hddψ_cd j l).continuous)
        fun y hy => by simp [E₂, apply_eq_zero_of_notMem_tsupport (fun hm => hy (hdψ_tsupp i hm))]
    have hint_zero : ∫ y, (T_ikjl y - T_ijkl y - E₁ y + E₂ y) = 0 := by
      have heq := funext hpt_cancel
      rw [← heq, MeasureTheory.integral_sub hint_W₂ hint_W₁, hz₂, hz₁, sub_self]
    have hint_diff1 : Integrable (fun y => T_ikjl y - T_ijkl y) := hint_Tikjl.sub hint_Tijkl
    have hint_diff2 : Integrable (fun y => (T_ikjl y - T_ijkl y) - E₁ y) := hint_diff1.sub hint_E₁
    rw [MeasureTheory.integral_add hint_diff2 hint_E₂,
        MeasureTheory.integral_sub hint_diff1 hint_E₁,
        MeasureTheory.integral_sub hint_Tikjl hint_Tijkl] at hint_zero
    dsimp [T_ikjl, T_ijkl, E₁, E₂, Φ] at hint_zero ⊢
    linarith
  -- Bound each error integral `|∫ ∂_m(A_{ij} A_{kl}) (∂_i ψ) (∂_p ∂_q ψ)|` via Young's inequality
  let ε : ℝ := lam₀ ^ 2 / (8 * (d : ℝ) ^ 2 * B_A ^ 2)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    positivity
  have herr_bound : ∀ (m i j k l p q : Fin d),
      |∫ y, pderiv m (fun w => A i j w * A k l w) y * pderiv i ψ y * pderiv p (pderiv q ψ) y| ≤
      B_A ^ 2 * ε * (∫ y, (pderiv p (pderiv q ψ) y) ^ 2) +
      (B_A ^ 2 / ε) * (∫ y, (pderiv i ψ y) ^ 2) := by
    intro m i j k l p q
    let Φ : Coordinates d → ℝ := fun w => A i j w * A k l w
    have hΦ_cd : ContDiff ℝ ∞ Φ := (hA_cd i j).mul (hA_cd k l)
    let fn : Coordinates d → ℝ := fun y => pderiv m Φ y * pderiv i ψ y * pderiv p (pderiv q ψ) y
    have hfn_int : Integrable fn :=
      hint_of_supp (((pderiv_contDiff_top hΦ_cd m).continuous.mul (hdψ_cd i).continuous).mul (hddψ_cd p q).continuous)
        fun y hy => by simp [fn, apply_eq_zero_of_notMem_tsupport (fun hm => hy (hdψ_tsupp i hm))]
    have hmaj_int : Integrable (fun y =>
        B_A ^ 2 * ε * (pderiv p (pderiv q ψ) y) ^ 2 + (B_A ^ 2 / ε) * (pderiv i ψ y) ^ 2) :=
      ((hint_ddψ2 p q).const_mul _).add ((hint_dψ2 i).const_mul _)
    have hpt_le : ∀ y, |fn y| ≤
        B_A ^ 2 * ε * (pderiv p (pderiv q ψ) y) ^ 2 + (B_A ^ 2 / ε) * (pderiv i ψ y) ^ 2 := by
      intro y
      by_cases hy : y ∈ tsupport ψ
      · have hyK : y ∈ Metric.closedBall (0 : Coordinates d) 1 := hψ_K1 hy
        have hdΦ_eq : pderiv m Φ y = A i j y * pderiv m (A k l) y + pderiv m (A i j) y * A k l y :=
          pderiv_mul ((hA_cd i j).differentiable (by simp) y)
            ((hA_cd k l).differentiable (by simp) y) m
        have hdΦ_le : |pderiv m Φ y| ≤ 2 * B_A ^ 2 := by
          rw [hdΦ_eq]
          have h1 : |A i j y * pderiv m (A k l) y| ≤ B_A * B_A := by
            rw [abs_mul]
            exact mul_le_mul (hA_bound y hyK i j) (hdA_bound y hyK m k l) (abs_nonneg _) (by linarith)
          have h2 : |pderiv m (A i j) y * A k l y| ≤ B_A * B_A := by
            rw [abs_mul]
            exact mul_le_mul (hdA_bound y hyK m i j) (hA_bound y hyK k l) (abs_nonneg _) (by linarith)
          have htri := abs_add_le (A i j y * pderiv m (A k l) y) (pderiv m (A i j) y * A k l y)
          nlinarith
        have hyoung : 2 * |pderiv i ψ y| * |pderiv p (pderiv q ψ) y| ≤
            ε * (pderiv p (pderiv q ψ) y) ^ 2 + (1 / ε) * (pderiv i ψ y) ^ 2 := by
          have hsq : 0 ≤ (ε * |pderiv p (pderiv q ψ) y| - |pderiv i ψ y|) ^ 2 := sq_nonneg _
          have hdiv : (ε * (pderiv p (pderiv q ψ) y) ^ 2 + (1 / ε) * (pderiv i ψ y) ^ 2 -
              2 * |pderiv i ψ y| * |pderiv p (pderiv q ψ) y|) * ε =
              (ε * |pderiv p (pderiv q ψ) y| - |pderiv i ψ y|) ^ 2 := by
            have habs1 : |pderiv p (pderiv q ψ) y| ^ 2 = (pderiv p (pderiv q ψ) y) ^ 2 := sq_abs _
            have habs2 : |pderiv i ψ y| ^ 2 = (pderiv i ψ y) ^ 2 := sq_abs _
            field_simp [hε_pos.ne']
            nlinarith
          have hnonneg : 0 ≤ ε * (pderiv p (pderiv q ψ) y) ^ 2 + (1 / ε) * (pderiv i ψ y) ^ 2 -
              2 * |pderiv i ψ y| * |pderiv p (pderiv q ψ) y| := by
            nlinarith
          linarith
        calc
          |fn y| = |pderiv m Φ y| * (|pderiv i ψ y| * |pderiv p (pderiv q ψ) y|) := by
              dsimp [fn]; rw [abs_mul, abs_mul, mul_assoc]
          _ ≤ (2 * B_A ^ 2) * (|pderiv i ψ y| * |pderiv p (pderiv q ψ) y|) :=
              mul_le_mul_of_nonneg_right hdΦ_le (by positivity)
          _ = B_A ^ 2 * (2 * |pderiv i ψ y| * |pderiv p (pderiv q ψ) y|) := by ring
          _ ≤ B_A ^ 2 * (ε * (pderiv p (pderiv q ψ) y) ^ 2 + (1 / ε) * (pderiv i ψ y) ^ 2) :=
              mul_le_mul_of_nonneg_left hyoung (by positivity)
          _ = B_A ^ 2 * ε * (pderiv p (pderiv q ψ) y) ^ 2 + (B_A ^ 2 / ε) * (pderiv i ψ y) ^ 2 := by
              ring
      · have h0 : pderiv i ψ y = 0 :=
          apply_eq_zero_of_notMem_tsupport (fun hm => hy (hdψ_tsupp i hm))
        have hfn0 : fn y = 0 := by simp [fn, h0]
        rw [hfn0, abs_zero]
        positivity
    calc
      |∫ y, fn y| ≤ ∫ y, |fn y| := MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ y, (B_A ^ 2 * ε * (pderiv p (pderiv q ψ) y) ^ 2 + (B_A ^ 2 / ε) * (pderiv i ψ y) ^ 2) :=
          MeasureTheory.integral_mono hfn_int.abs hmaj_int hpt_le
      _ = B_A ^ 2 * ε * (∫ y, (pderiv p (pderiv q ψ) y) ^ 2) +
          (B_A ^ 2 / ε) * (∫ y, (pderiv i ψ y) ^ 2) := by
          rw [MeasureTheory.integral_add ((hint_ddψ2 p q).const_mul _) ((hint_dψ2 i).const_mul _),
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  -- Assemble the `H²` bound over all `(i, j, k, l)`
  let S₂ : ℝ := ∑ i : Fin d, ∑ k : Fin d, ∫ y, (pderiv i (pderiv k ψ) y) ^ 2
  let S₁ : ℝ := ∑ i : Fin d, ∫ y, (pderiv i ψ y) ^ 2
  have hS₂_nonneg : 0 ≤ S₂ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      MeasureTheory.integral_nonneg fun y => sq_nonneg _
  have hS₁_nonneg : 0 ≤ S₁ :=
    Finset.sum_nonneg fun i _ => MeasureTheory.integral_nonneg fun y => sq_nonneg _
  have hdiv2_nonneg : 0 ≤ ∫ y, (divOp A ψ y) ^ 2 :=
    MeasureTheory.integral_nonneg fun y => sq_nonneg _
  have hψ2_nonneg : 0 ≤ ∫ y, (ψ y) ^ 2 :=
    MeasureTheory.integral_nonneg fun y => sq_nonneg _
  have hint_4 : ∀ i j k l : Fin d,
      Integrable (fun y => A i j y * A k l y * pderiv i (pderiv k ψ) y * pderiv j (pderiv l ψ) y) :=
    fun i j k l =>
      hint_of_supp ((((hA_cd i j).continuous.mul (hA_cd k l).continuous).mul
        (hddψ_cd i k).continuous).mul (hddψ_cd j l).continuous)
        fun y hy => by simp [apply_eq_zero_of_notMem_tsupport (fun hm => hy (hddψ_tsupp i k hm))]
  have htrace_int :
      lam₀ ^ 2 * S₂ ≤
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        ∫ y, A i j y * A k l y * pderiv i (pderiv k ψ) y * pderiv j (pderiv l ψ) y := by
    have hlhs : lam₀ ^ 2 * S₂ =
        ∫ y, lam₀ ^ 2 * (∑ i : Fin d, ∑ k : Fin d, (pderiv i (pderiv k ψ) y) ^ 2) := by
      symm
      dsimp [S₂]
      rw [MeasureTheory.integral_const_mul]
      congr 1
      rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ =>
            MeasureTheory.integrable_finsetSum Finset.univ fun k _ => hint_ddψ2 i k]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ => hint_ddψ2 i k]
    have hrhs :
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          ∫ y, A i j y * A k l y * pderiv i (pderiv k ψ) y * pderiv j (pderiv l ψ) y) =
        ∫ y, ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          A i j y * A k l y * pderiv i (pderiv k ψ) y * pderiv j (pderiv l ψ) y := by
      symm
      rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ =>
            MeasureTheory.integrable_finsetSum Finset.univ fun j _ =>
            MeasureTheory.integrable_finsetSum Finset.univ fun k _ =>
            MeasureTheory.integrable_finsetSum Finset.univ fun l _ => hint_4 i j k l]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ =>
            MeasureTheory.integrable_finsetSum Finset.univ fun k _ =>
            MeasureTheory.integrable_finsetSum Finset.univ fun l _ => hint_4 i j k l]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ =>
            MeasureTheory.integrable_finsetSum Finset.univ fun l _ => hint_4 i j k l]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ fun l _ => hint_4 i j k l]
    rw [hlhs, hrhs]
    refine MeasureTheory.integral_mono
      ((MeasureTheory.integrable_finsetSum _ fun i _ =>
        MeasureTheory.integrable_finsetSum _ fun k _ => hint_ddψ2 i k).const_mul (lam₀ ^ 2))
      (MeasureTheory.integrable_finsetSum _ fun i _ =>
        MeasureTheory.integrable_finsetSum _ fun j _ =>
        MeasureTheory.integrable_finsetSum _ fun k _ =>
        MeasureTheory.integrable_finsetSum _ fun l _ => hint_4 i j k l)
      fun y => pointwise_trace_AMAMT_ge hlam₀ (fun i j => hA_symm i j y) (hA_ell y)
        (fun i k => pderiv i (pderiv k ψ) y)
  have hL₀_expand :
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        ∫ y, A i j y * A k l y * pderiv i (pderiv j ψ) y * pderiv k (pderiv l ψ) y) =
      ∫ y, (L₀ y) ^ 2 := by
    have hint_ijkl : ∀ i j k l : Fin d,
        Integrable (fun y => A i j y * A k l y * pderiv i (pderiv j ψ) y * pderiv k (pderiv l ψ) y) :=
      fun i j k l =>
        hint_of_supp ((((hA_cd i j).continuous.mul (hA_cd k l).continuous).mul
          (hddψ_cd i j).continuous).mul (hddψ_cd k l).continuous)
          fun y hy => by simp [apply_eq_zero_of_notMem_tsupport (fun hm => hy (hddψ_tsupp i j hm))]
    have hrhs :
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          ∫ y, A i j y * A k l y * pderiv i (pderiv j ψ) y * pderiv k (pderiv l ψ) y) =
        ∫ y, ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          A i j y * A k l y * pderiv i (pderiv j ψ) y * pderiv k (pderiv l ψ) y := by
      symm
      rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ =>
            MeasureTheory.integrable_finsetSum Finset.univ fun j _ =>
            MeasureTheory.integrable_finsetSum Finset.univ fun k _ =>
            MeasureTheory.integrable_finsetSum Finset.univ fun l _ => hint_ijkl i j k l]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ =>
            MeasureTheory.integrable_finsetSum Finset.univ fun k _ =>
            MeasureTheory.integrable_finsetSum Finset.univ fun l _ => hint_ijkl i j k l]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ =>
            MeasureTheory.integrable_finsetSum Finset.univ fun l _ => hint_ijkl i j k l]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ fun l _ => hint_ijkl i j k l]
    rw [hrhs]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp [L₀]
    rw [sq]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have herr_sum1 :
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        ∫ y, pderiv j (fun w => A i j w * A k l w) y * pderiv i ψ y * pderiv k (pderiv l ψ) y) ≤
      (d : ℝ) ^ 2 * B_A ^ 2 * ε * S₂ + (d : ℝ) ^ 3 * (B_A ^ 2 / ε) * S₁ := by
    calc
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            (B_A ^ 2 * ε * (∫ y, (pderiv k (pderiv l ψ) y) ^ 2) +
             (B_A ^ 2 / ε) * (∫ y, (pderiv i ψ y) ^ 2)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
              (le_abs_self _).trans (herr_bound j i j k l k l)
      _ = (d : ℝ) ^ 2 * B_A ^ 2 * ε * S₂ + (d : ℝ) ^ 3 * (B_A ^ 2 / ε) * S₁ := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          dsimp [S₂, S₁]
          ring
  have herr_sum2 :
      -(∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        ∫ y, pderiv k (fun w => A i j w * A k l w) y * pderiv i ψ y * pderiv j (pderiv l ψ) y) ≤
      (d : ℝ) ^ 2 * B_A ^ 2 * ε * S₂ + (d : ℝ) ^ 3 * (B_A ^ 2 / ε) * S₁ := by
    rw [← Finset.sum_neg_distrib]
    calc
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            (B_A ^ 2 * ε * (∫ y, (pderiv j (pderiv l ψ) y) ^ 2) +
             (B_A ^ 2 / ε) * (∫ y, (pderiv i ψ y) ^ 2)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun l _ => ?_
          exact (neg_le_abs _).trans (herr_bound k i j k l j l)
      _ = (d : ℝ) ^ 2 * B_A ^ 2 * ε * S₂ + (d : ℝ) ^ 3 * (B_A ^ 2 / ε) * S₁ := by
          simp only [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hswap : (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
                B_A ^ 2 * ε * ∫ y, (pderiv j (pderiv l ψ) y) ^ 2) =
                (d : ℝ) * B_A ^ 2 * ε * S₂ := by
              trans (∑ j : Fin d, (d : ℝ) * (B_A ^ 2 * ε * ∑ l : Fin d, ∫ y, (pderiv j (pderiv l ψ) y) ^ 2))
              · refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
              · simp only [← Finset.mul_sum]
                dsimp [S₂]
                ring
            rw [hswap]
            ring
          · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
            dsimp [S₁]
            ring
  have hsum_ibp :
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        ∫ y, A i j y * A k l y * pderiv i (pderiv k ψ) y * pderiv j (pderiv l ψ) y) =
      (∫ y, (L₀ y) ^ 2) +
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        ∫ y, pderiv j (fun w => A i j w * A k l w) y * pderiv i ψ y * pderiv k (pderiv l ψ) y) -
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        ∫ y, pderiv k (fun w => A i j w * A k l w) y * pderiv i ψ y * pderiv j (pderiv l ψ) y) := by
    simp_rw [hibp_swap, Finset.sum_sub_distrib, Finset.sum_add_distrib, hL₀_expand]
  have hε_S₂ : 2 * ((d : ℝ) ^ 2 * B_A ^ 2 * ε) = lam₀ ^ 2 / 4 := by
    dsimp [ε]
    have hne : (d : ℝ) ^ 2 * B_A ^ 2 ≠ 0 := by positivity
    field_simp [hne]
    ring
  have hε_S₁ : 2 * ((d : ℝ) ^ 3 * (B_A ^ 2 / ε)) = 16 * (d : ℝ) ^ 5 * B_A ^ 4 / lam₀ ^ 2 := by
    dsimp [ε]
    have hne1 : lam₀ ^ 2 ≠ 0 := by positivity
    have hne2 : (d : ℝ) ^ 2 * B_A ^ 2 ≠ 0 := by positivity
    field_simp [hne1, hne2]
    ring
  have hS₂_absorb :
      (lam₀ ^ 2 / 2) * S₂ ≤
      2 * (∫ y, (divOp A ψ y) ^ 2) +
      (2 * (d : ℝ) ^ 3 * B_A ^ 2 + 16 * (d : ℝ) ^ 5 * B_A ^ 4 / lam₀ ^ 2) * S₁ := by
    have h1 : lam₀ ^ 2 * S₂ ≤
        (∫ y, (L₀ y) ^ 2) +
        2 * ((d : ℝ) ^ 2 * B_A ^ 2 * ε) * S₂ +
        2 * ((d : ℝ) ^ 3 * (B_A ^ 2 / ε)) * S₁ := by
      linarith [htrace_int, hsum_ibp, herr_sum1, herr_sum2]
    rw [hε_S₂, hε_S₁] at h1
    have hquarter : (lam₀ ^ 2 / 4) * S₂ ≤ (lam₀ ^ 2 / 2) * S₂ := by
      have : 0 ≤ lam₀ ^ 2 * S₂ := mul_nonneg (sq_nonneg _) hS₂_nonneg
      linarith
    linarith [h1, hquarter, hL₀_le_div]
  have hS₂_le :
      S₂ ≤ C₂ * ((∫ y, (divOp A ψ y) ^ 2) + (∫ y, (ψ y) ^ 2)) + C₃ * S₁ := by
    have hlam2_pos : 0 < lam₀ ^ 2 := sq_pos_of_pos hlam₀
    have hmult := mul_le_mul_of_nonneg_left hS₂_absorb (show 0 ≤ 2 / lam₀ ^ 2 by positivity)
    have hlhs_simp : (2 / lam₀ ^ 2) * ((lam₀ ^ 2 / 2) * S₂) = S₂ := by
      field_simp [hlam2_pos.ne']
    rw [hlhs_simp] at hmult
    have hrhs_le :
        (2 / lam₀ ^ 2) * (2 * (∫ y, (divOp A ψ y) ^ 2) +
          (2 * (d : ℝ) ^ 3 * B_A ^ 2 + 16 * (d : ℝ) ^ 5 * B_A ^ 4 / lam₀ ^ 2) * S₁) ≤
        C₂ * ((∫ y, (divOp A ψ y) ^ 2) + (∫ y, (ψ y) ^ 2)) + C₃ * S₁ := by
      have hC₂ : C₂ = 4 / lam₀ ^ 2 := rfl
      have hC₃ : C₃ = (4 * (d : ℝ) ^ 3 * B_A ^ 2 + 128 * (d : ℝ) ^ 5 * B_A ^ 4 / lam₀ ^ 2) / lam₀ ^ 2 := rfl
      rw [hC₂, hC₃]
      have hextra1 : 0 ≤ (4 / lam₀ ^ 2) * (∫ y, (ψ y) ^ 2) := by positivity
      have hextra2 : 32 * (d : ℝ) ^ 5 * B_A ^ 4 / lam₀ ^ 2 ≤
          128 * (d : ℝ) ^ 5 * B_A ^ 4 / lam₀ ^ 2 := by
        have hnum : 0 ≤ (d : ℝ) ^ 5 * B_A ^ 4 := by positivity
        exact div_le_div_of_nonneg_right (by linarith) hlam2_pos.le
      have hsub :
          (2 / lam₀ ^ 2) * (2 * (∫ y, (divOp A ψ y) ^ 2) +
            (2 * (d : ℝ) ^ 3 * B_A ^ 2 + 16 * (d : ℝ) ^ 5 * B_A ^ 4 / lam₀ ^ 2) * S₁) =
          (4 / lam₀ ^ 2) * (∫ y, (divOp A ψ y) ^ 2) +
          ((4 * (d : ℝ) ^ 3 * B_A ^ 2 + 32 * (d : ℝ) ^ 5 * B_A ^ 4 / lam₀ ^ 2) / lam₀ ^ 2) * S₁ := by
        field_simp [hlam2_pos.ne']
        ring
      rw [hsub]
      have hS₁_coef :
          ((4 * (d : ℝ) ^ 3 * B_A ^ 2 + 32 * (d : ℝ) ^ 5 * B_A ^ 4 / lam₀ ^ 2) / lam₀ ^ 2) * S₁ ≤
          ((4 * (d : ℝ) ^ 3 * B_A ^ 2 + 128 * (d : ℝ) ^ 5 * B_A ^ 4 / lam₀ ^ 2) / lam₀ ^ 2) * S₁ := by
        refine mul_le_mul_of_nonneg_right ?_ hS₁_nonneg
        exact div_le_div_of_nonneg_right (by linarith) hlam2_pos.le
      linarith
    exact hmult.trans hrhs_le
  have hC₃_nonneg : 0 ≤ C₃ := by
    dsimp [C₃]
    positivity
  have hC₃_S₁ : C₃ * S₁ ≤ (C₃ * C₁) * ((∫ y, (divOp A ψ y) ^ 2) + (∫ y, (ψ y) ^ 2)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hH1 hC₃_nonneg
  have hCell_def : C_ell = 1 + C₁ + C₂ + C₃ * C₁ := rfl
  rw [hCell_def]
  change (∫ y, (ψ y) ^ 2) + S₁ + S₂ ≤
    (1 + C₁ + C₂ + C₃ * C₁) * ((∫ y, (divOp A ψ y) ^ 2) + (∫ y, (ψ y) ^ 2))
  linarith [hdiv2_nonneg, hH1, hS₂_le, hC₃_S₁]

/- ### Mollification from `C_c^∞(ball 0 1)` to `C_c²(ball 0 (3/4))` -/

def bMoll {d : ℕ} (n : ℕ) : ContDiffBump (0 : Coordinates d) :=
  ⟨1 / (16 * ((n : ℝ) + 1)), 1 / (8 * ((n : ℝ) + 1)),
   by positivity,
   by
     have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
     rw [div_lt_div_iff₀ (by positivity) (by positivity)]
     linarith⟩

def mollify {d : ℕ} (n : ℕ) (g : Coordinates d → ℝ) : Coordinates d → ℝ :=
  (bMoll (d := d) n).normed volume ⋆[lsmul ℝ ℝ, volume] g

lemma tendsto_bMoll_rOut {d : ℕ} :
    Tendsto (fun n : ℕ => (bMoll (d := d) n).rOut) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ => 8 * ((n : ℝ) + 1)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 8) h1
  have h3 : Tendsto (fun n : ℕ => (8 * ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h2
  simpa [bMoll, one_div] using h3

lemma mollify_contDiff_top {d : ℕ} (n : ℕ) {g : Coordinates d → ℝ} (hg : Continuous g) :
    ContDiff ℝ ∞ (mollify n g) :=
  HasCompactSupport.contDiff_convolution_left (lsmul ℝ ℝ)
    ((bMoll (d := d) n).hasCompactSupport_normed (μ := volume))
    ((bMoll (d := d) n).contDiff_normed (μ := volume)) hg.locallyIntegrable

lemma mollify_tsupport_subset {d : ℕ} (n : ℕ) {g : Coordinates d → ℝ}
    (hg : tsupport g ⊆ Metric.ball (0 : Coordinates d) (3 / 4)) :
    tsupport (mollify n g) ⊆ Metric.closedBall (0 : Coordinates d) (7 / 8) := by
  refine closure_minimal ?_ (isCompact_closedBall (0 : Coordinates d) (7 / 8)).isClosed
  intro y hy
  have hsub := support_convolution_subset (L := lsmul ℝ ℝ) (μ := volume)
    (f := (bMoll (d := d) n).normed volume) (g := g) hy
  rcases Set.mem_add.mp hsub with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  rw [(bMoll (d := d) n).support_normed_eq, mem_ball_zero_iff] at hy₁
  have hrOut_le : (bMoll (d := d) n).rOut ≤ 1 / 8 := by
    change 1 / (8 * ((n : ℝ) + 1)) ≤ 1 / 8
    have hge : (8 : ℝ) ≤ 8 * ((n : ℝ) + 1) := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    exact one_div_le_one_div_of_le (by norm_num) hge
  have hy₂_lt : ‖y₂‖ < 3 / 4 := by
    simpa [mem_ball_zero_iff] using hg (subset_tsupport g hy₂)
  rw [mem_closedBall_zero_iff]
  calc
    ‖y₁ + y₂‖ ≤ ‖y₁‖ + ‖y₂‖ := norm_add_le y₁ y₂
    _ ≤ 7 / 8 := by linarith

lemma pderiv_mollify {d : ℕ} (n : ℕ) {g : Coordinates d → ℝ}
    (hg : ContDiff ℝ 1 g) (hg_supp : HasCompactSupport g) (i : Fin d) :
    pderiv i (mollify n g) = mollify n (pderiv i g) := by
  ext y
  unfold pderiv mollify
  have hfderiv := (hg_supp.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    ((bMoll (d := d) n).integrable_normed (μ := volume)).locallyIntegrable hg y).fderiv
  rw [hfderiv]
  have hfg_cont : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hfg_supp : HasCompactSupport (fderiv ℝ g) := hg_supp.fderiv ℝ
  exact convolution_precompR_apply (lsmul ℝ ℝ)
    ((bMoll (d := d) n).integrable_normed (μ := volume)).locallyIntegrable
    hfg_supp hfg_cont y (coordinateVector i)

lemma tendsto_mollify_apply {d : ℕ} {g : Coordinates d → ℝ} (hg : Continuous g) (y : Coordinates d) :
    Tendsto (fun n : ℕ => mollify n g y) atTop (𝓝 (g y)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous tendsto_bMoll_rOut hg y

lemma abs_mollify_le {d : ℕ} {g : Coordinates d → ℝ} (hg : Continuous g)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) (n : ℕ) (y : Coordinates d) :
    |mollify n g y| ≤ 3 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
  have hdist : dist (mollify n g y) (g y) ≤ 2 * M := by
    refine ContDiffBump.dist_normed_convolution_le hg.aestronglyMeasurable fun x _ => ?_
    rw [Real.dist_eq]
    calc
      |g x - g y| ≤ |g x| + |g y| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM x) (hM y)
      _ = 2 * M := by ring
  rw [Real.dist_eq] at hdist
  have htri : |mollify n g y| ≤ |mollify n g y - g y| + |g y| := by
    simpa using abs_add_le (mollify n g y - g y) (g y)
  linarith [htri, hdist, hM y]

lemma tendsto_integral_sq_of_bounded_K1 {d : ℕ}
    {F : ℕ → Coordinates d → ℝ} {f : Coordinates d → ℝ} {M : ℝ}
    (hF_cont : ∀ n, Continuous (F n))
    (hF_supp : ∀ n y, y ∉ Metric.closedBall (0 : Coordinates d) 1 → F n y = 0)
    (hF_bound : ∀ n y, |F n y| ≤ M)
    (hlim : ∀ y, Tendsto (fun n => F n y) atTop (𝓝 (f y))) :
    Tendsto (fun n => ∫ y, (F n y) ^ 2) atTop (𝓝 (∫ y, (f y) ^ 2)) := by
  let K₁ : Set (Coordinates d) := Metric.closedBall (0 : Coordinates d) 1
  let bound : Coordinates d → ℝ := K₁.indicator (fun _ => M ^ 2)
  have hbound_int : Integrable bound := by
    rw [integrable_indicator_iff isClosed_closedBall.measurableSet]
    exact integrableOn_const (hs := measure_closedBall_lt_top.ne)
  refine MeasureTheory.tendsto_integral_of_dominated_convergence bound
    (fun n => ((hF_cont n).pow 2).aestronglyMeasurable) hbound_int ?_ ?_
  · intro n
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hy : y ∈ K₁
    · simp only [bound, Set.indicator_of_mem hy]
      have hM0 : 0 ≤ M := (abs_nonneg (F 0 0)).trans (hF_bound 0 0)
      rw [← sq_abs (F n y), ← sq_abs M, abs_of_nonneg hM0]
      exact pow_le_pow_left₀ (abs_nonneg _) (hF_bound n y) 2
    · simp only [bound, Set.indicator_of_notMem hy, hF_supp n y hy, sq, mul_zero, le_rfl]
  · exact Eventually.of_forall fun y => (hlim y).pow 2

/-- Full `C_c²` `H²` elliptic energy inequality on `ball 0 (3/4)`. -/
theorem exists_H2_energy_estimate
    {d : ℕ} (hd1 : 1 ≤ d)
    (A : Fin d → Fin d → Coordinates d → ℝ) (lam₀ : ℝ) (hlam₀ : 0 < lam₀)
    (hA_cd : ∀ i j, ContDiff ℝ ∞ (A i j))
    (hA_symm : ∀ i j y, A i j y = A j i y)
    (hA_ell : ∀ y ξ : Coordinates d, lam₀ * (∑ i : Fin d, (ξ i) ^ 2) ≤
      ∑ i : Fin d, ∑ j : Fin d, A i j y * ξ i * ξ j) :
    ∃ C_ell : ℝ, 0 < C_ell ∧
      ∀ w : Coordinates d → ℝ,
        ContDiff ℝ 2 w →
        tsupport w ⊆ Metric.ball (0 : Coordinates d) (3 / 4) →
        (∫ y, (w y) ^ 2) +
          (∑ i : Fin d, ∫ y, (pderiv i w y) ^ 2) +
          (∑ i : Fin d, ∑ k : Fin d, ∫ y, (pderiv i (pderiv k w) y) ^ 2) ≤
          C_ell * ((∫ y, (divOp A w y) ^ 2) + (∫ y, (w y) ^ 2)) := by
  -- Extract uniform bound `B_A ≥ 1` on `|A_{ij}|` and `|∂_m A_{ij}|` over `closedBall 0 1`
  let K₁ : Set (Coordinates d) := Metric.closedBall (0 : Coordinates d) 1
  have hK₁_comp : IsCompact K₁ := isCompact_closedBall (0 : Coordinates d) 1
  have hK₁_ne : K₁.Nonempty := Metric.nonempty_closedBall.mpr zero_le_one
  let maxFn : Coordinates d → ℝ := fun y =>
    1 + (∑ i : Fin d, ∑ j : Fin d, |A i j y|) +
        (∑ m : Fin d, ∑ i : Fin d, ∑ j : Fin d, |pderiv m (A i j) y|)
  have hmax_cont : Continuous maxFn := by
    refine (continuous_const.add ?_).add ?_
    · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (hA_cd i j).continuous.abs
    · exact continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => (pderiv_contDiff_top (hA_cd i j) m).continuous.abs
  obtain ⟨y_max, hy_max_mem, hy_max_ge⟩ := hK₁_comp.exists_isMaxOn hK₁_ne hmax_cont.continuousOn
  let B_A : ℝ := maxFn y_max
  have hBA_pos : 1 ≤ B_A := by
    have h1 : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, |A i j y_max| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    have h2 : 0 ≤ ∑ m : Fin d, ∑ i : Fin d, ∑ j : Fin d, |pderiv m (A i j) y_max| :=
      Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    dsimp [B_A, maxFn]
    linarith
  have hA_bound : ∀ y ∈ K₁, ∀ i j, |A i j y| ≤ B_A := by
    intro y hy i j
    have hle : maxFn y ≤ B_A := hy_max_ge hy
    have h1 : |A i j y| ≤ ∑ a : Fin d, ∑ b : Fin d, |A a b y| := by
      calc
        |A i j y| ≤ ∑ b : Fin d, |A i b y| :=
          Finset.single_le_sum (f := fun b : Fin d => |A i b y|)
            (fun b _ => abs_nonneg _) (Finset.mem_univ j)
        _ ≤ ∑ a : Fin d, ∑ b : Fin d, |A a b y| :=
          Finset.single_le_sum (f := fun a : Fin d => ∑ b : Fin d, |A a b y|)
            (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ m : Fin d, ∑ a : Fin d, ∑ b : Fin d, |pderiv m (A a b) y| :=
      Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
    dsimp [maxFn] at hle
    linarith
  have hdA_bound : ∀ y ∈ K₁, ∀ m i j, |pderiv m (A i j) y| ≤ B_A := by
    intro y hy m i j
    have hle : maxFn y ≤ B_A := hy_max_ge hy
    have h0 : 0 ≤ ∑ a : Fin d, ∑ b : Fin d, |A a b y| :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
    have h1 : |pderiv m (A i j) y| ≤ ∑ n : Fin d, ∑ a : Fin d, ∑ b : Fin d, |pderiv n (A a b) y| := by
      calc
        |pderiv m (A i j) y| ≤ ∑ b : Fin d, |pderiv m (A i b) y| :=
          Finset.single_le_sum (f := fun b : Fin d => |pderiv m (A i b) y|)
            (fun b _ => abs_nonneg _) (Finset.mem_univ j)
        _ ≤ ∑ a : Fin d, ∑ b : Fin d, |pderiv m (A a b) y| :=
          Finset.single_le_sum (f := fun a : Fin d => ∑ b : Fin d, |pderiv m (A a b) y|)
            (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ i)
        _ ≤ ∑ n : Fin d, ∑ a : Fin d, ∑ b : Fin d, |pderiv n (A a b) y| :=
          Finset.single_le_sum (f := fun n : Fin d => ∑ a : Fin d, ∑ b : Fin d, |pderiv n (A a b) y|)
            (fun n _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _)
            (Finset.mem_univ m)
    dsimp [maxFn] at hle
    linarith
  let C₁ : ℝ := (2 * lam₀)⁻¹
  let C₂ : ℝ := 4 / lam₀ ^ 2
  let C₃ : ℝ := (4 * (d : ℝ) ^ 3 * B_A ^ 2 + 128 * (d : ℝ) ^ 5 * B_A ^ 4 / lam₀ ^ 2) / lam₀ ^ 2
  let C_ell : ℝ := 1 + C₁ + C₂ + C₃ * C₁
  have hCell_pos : 0 < C_ell := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1)
    dsimp [C_ell, C₁, C₂, C₃]
    positivity
  have hsmooth := H2_energy_estimate_smooth hd1 A lam₀ hlam₀ hA_cd hA_symm hA_ell hBA_pos hA_bound hdA_bound
  refine ⟨C_ell, hCell_pos, fun w hw_cd hw_tsupp => ?_⟩
  -- Approximate `w ∈ C_c²(ball 0 (3/4))` by `ψ_n = mollify n w ∈ C_c^∞(ball 0 1)`
  let ψ_n : ℕ → Coordinates d → ℝ := fun n => mollify n w
  have hw_supp : HasCompactSupport w := hasCompactSupport_of_tsupport_subset_ball hw_tsupp
  have hw_C1 : ContDiff ℝ 1 w := hw_cd.of_le one_le_two_smooth
  have hdw_C1 : ∀ j, ContDiff ℝ 1 (pderiv j w) :=
    fun j => (hw_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hddw_C0 : ∀ i k, Continuous (pderiv i (pderiv k w)) := fun i k =>
    (((hdw_C1 k).fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
  have hdw_tsupp : ∀ j, tsupport (pderiv j w) ⊆ Metric.ball (0 : Coordinates d) (3 / 4) :=
    fun j => (tsupport_pderiv_subset w j).trans hw_tsupp
  have hddw_tsupp : ∀ i k, tsupport (pderiv i (pderiv k w)) ⊆ Metric.ball (0 : Coordinates d) (3 / 4) :=
    fun i k => (tsupport_pderiv_subset (pderiv k w) i).trans (hdw_tsupp k)
  have hdw_supp : ∀ j, HasCompactSupport (pderiv j w) :=
    fun j => hasCompactSupport_of_tsupport_subset_ball (hdw_tsupp j)
  have hddw_supp : ∀ i k, HasCompactSupport (pderiv i (pderiv k w)) :=
    fun i k => hasCompactSupport_of_tsupport_subset_ball (hddw_tsupp i k)
  have hψn_cd : ∀ n, ContDiff ℝ ∞ (ψ_n n) := fun n => mollify_contDiff_top n hw_cd.continuous
  have hψn_tsupp78 : ∀ n, tsupport (ψ_n n) ⊆ Metric.closedBall (0 : Coordinates d) (7 / 8) :=
    fun n => mollify_tsupport_subset n hw_tsupp
  have hψn_tsupp1 : ∀ n, tsupport (ψ_n n) ⊆ Metric.ball (0 : Coordinates d) 1 :=
    fun n => (hψn_tsupp78 n).trans (Metric.closedBall_subset_ball (by norm_num))
  have hd_ψn : ∀ n j, pderiv j (ψ_n n) = mollify n (pderiv j w) :=
    fun n j => pderiv_mollify n hw_C1 hw_supp j
  have hdd_ψn : ∀ n i k, pderiv i (pderiv k (ψ_n n)) = mollify n (pderiv i (pderiv k w)) := by
    intro n i k
    rw [hd_ψn n k]
    exact pderiv_mollify n (hdw_C1 k) (hdw_supp k) i
  -- Uniform bounds for continuous compactly supported functions
  have exists_abs_le : ∀ {g : Coordinates d → ℝ}, Continuous g → HasCompactSupport g →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |g x| ≤ M := by
    intro g hg_c hg_s
    obtain ⟨C, hC⟩ := hg_s.exists_bound_of_continuous hg_c
    refine ⟨max C 0, le_max_right C 0, fun x => ?_⟩
    exact (Real.norm_eq_abs (g x) ▸ hC x).trans (le_max_left C 0)
  obtain ⟨Mw, hMw0, hMw⟩ := exists_abs_le hw_cd.continuous hw_supp
  have hM_dw_ex : ∀ j, ∃ M, 0 ≤ M ∧ ∀ x, |pderiv j w x| ≤ M :=
    fun j => exists_abs_le (hdw_C1 j).continuous (hdw_supp j)
  choose Mdw hMdw0 hMdw using hM_dw_ex
  have hM_ddw_ex : ∀ i k, ∃ M, 0 ≤ M ∧ ∀ x, |pderiv i (pderiv k w) x| ≤ M :=
    fun i k => exists_abs_le (hddw_C0 i k) (hddw_supp i k)
  choose Mddw hMddw0 hMddw using hM_ddw_ex
  have hK78_sub_K1 : Metric.closedBall (0 : Coordinates d) (7 / 8) ⊆ K₁ :=
    Metric.closedBall_subset_closedBall (by norm_num)
  -- `L²` convergence of `ψ_n`, `∂_i ψ_n`, `∂_i ∂_k ψ_n`, and `divOp A ψ_n`
  have hlim_w : Tendsto (fun n => ∫ y, (ψ_n n y) ^ 2) atTop (𝓝 (∫ y, (w y) ^ 2)) :=
    tendsto_integral_sq_of_bounded_K1
      (fun n => (hψn_cd n).continuous)
      (fun n y hy => apply_eq_zero_of_notMem_tsupport fun hm => hy (hK78_sub_K1 (hψn_tsupp78 n hm)))
      (fun n y => abs_mollify_le hw_cd.continuous hMw n y)
      (fun y => tendsto_mollify_apply hw_cd.continuous y)
  have hlim_dw : ∀ i, Tendsto (fun n => ∫ y, (pderiv i (ψ_n n) y) ^ 2)
      atTop (𝓝 (∫ y, (pderiv i w y) ^ 2)) := by
    intro i
    refine tendsto_integral_sq_of_bounded_K1 (M := 3 * Mdw i)
      (fun n => (pderiv_contDiff_top (hψn_cd n) i).continuous)
      (fun n y hy => by
        rw [hd_ψn n i]
        exact apply_eq_zero_of_notMem_tsupport fun hm =>
          hy (hK78_sub_K1 (mollify_tsupport_subset n (hdw_tsupp i) hm)))
      (fun n y => by rw [hd_ψn n i]; exact abs_mollify_le (hdw_C1 i).continuous (hMdw i) n y)
      (fun y => by rw [funext fun n => congrFun (hd_ψn n i) y]; exact tendsto_mollify_apply (hdw_C1 i).continuous y)
  have hlim_ddw : ∀ i k, Tendsto (fun n => ∫ y, (pderiv i (pderiv k (ψ_n n)) y) ^ 2)
      atTop (𝓝 (∫ y, (pderiv i (pderiv k w) y) ^ 2)) := by
    intro i k
    refine tendsto_integral_sq_of_bounded_K1 (M := 3 * Mddw i k)
      (fun n => (pderiv_contDiff_top (pderiv_contDiff_top (hψn_cd n) k) i).continuous)
      (fun n y hy => by
        rw [hdd_ψn n i k]
        exact apply_eq_zero_of_notMem_tsupport fun hm =>
          hy (hK78_sub_K1 (mollify_tsupport_subset n (hddw_tsupp i k) hm)))
      (fun n y => by rw [hdd_ψn n i k]; exact abs_mollify_le (hddw_C0 i k) (hMddw i k) n y)
      (fun y => by
        rw [funext fun n => congrFun (hdd_ψn n i k) y]
        exact tendsto_mollify_apply (hddw_C0 i k) y)
  have hlim_div : Tendsto (fun n => ∫ y, (divOp A (ψ_n n) y) ^ 2)
      atTop (𝓝 (∫ y, (divOp A w y) ^ 2)) := by
    let M_div : ℝ := B_A * (∑ i : Fin d, ∑ j : Fin d, (3 * Mddw i j + 3 * Mdw j))
    refine tendsto_integral_sq_of_bounded_K1 (M := M_div)
      (fun n => by
        unfold divOp
        exact continuous_finsetSum _ fun i _ =>
          (pderiv_contDiff_top (ContDiff.sum fun j _ =>
            (hA_cd i j).mul (pderiv_contDiff_top (hψn_cd n) j)) i).continuous)
      (fun n y hy => by
        rw [divOp_expand_C2 A hA_cd ((hψn_cd n).contDiffAt.of_le two_le_smooth_top)]
        have h1 : ∀ j, pderiv j (ψ_n n) y = 0 := fun j => by
          rw [hd_ψn n j]
          exact apply_eq_zero_of_notMem_tsupport fun hm =>
            hy (hK78_sub_K1 (mollify_tsupport_subset n (hdw_tsupp j) hm))
        have h2 : ∀ i j, pderiv i (pderiv j (ψ_n n)) y = 0 := fun i j => by
          rw [hdd_ψn n i j]
          exact apply_eq_zero_of_notMem_tsupport fun hm =>
            hy (hK78_sub_K1 (mollify_tsupport_subset n (hddw_tsupp i j) hm))
        simp [h1, h2])
      (fun n y => by
        by_cases hy : y ∈ K₁
        · rw [divOp_expand_C2 A hA_cd ((hψn_cd n).contDiffAt.of_le two_le_smooth_top)]
          have hsum_eq :
              (∑ i : Fin d, ∑ j : Fin d, A i j y * pderiv i (pderiv j (ψ_n n)) y) +
              (∑ i : Fin d, ∑ j : Fin d, pderiv i (A i j) y * pderiv j (ψ_n n) y) =
              ∑ i : Fin d, ∑ j : Fin d,
                (A i j y * pderiv i (pderiv j (ψ_n n)) y + pderiv i (A i j) y * pderiv j (ψ_n n) y) := by
            simp_rw [Finset.sum_add_distrib]
          rw [hsum_eq]
          calc
            |∑ i : Fin d, ∑ j : Fin d,
                (A i j y * pderiv i (pderiv j (ψ_n n)) y + pderiv i (A i j) y * pderiv j (ψ_n n) y)|
                ≤ ∑ i : Fin d, ∑ j : Fin d,
                    |A i j y * pderiv i (pderiv j (ψ_n n)) y + pderiv i (A i j) y * pderiv j (ψ_n n) y| :=
                  (Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
            _ ≤ ∑ i : Fin d, ∑ j : Fin d, B_A * (3 * Mddw i j + 3 * Mdw j) := by
                  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
                  rw [hdd_ψn n i j, hd_ψn n j]
                  have htri := abs_add_le (A i j y * mollify n (pderiv i (pderiv j w)) y)
                    (pderiv i (A i j) y * mollify n (pderiv j w) y)
                  rw [abs_mul, abs_mul] at htri
                  have hb1 : |A i j y| * |mollify n (pderiv i (pderiv j w)) y| ≤
                      B_A * (3 * Mddw i j) :=
                    mul_le_mul (hA_bound y hy i j)
                      (abs_mollify_le (hddw_C0 i j) (hMddw i j) n y)
                      (abs_nonneg _) (by linarith)
                  have hb2 : |pderiv i (A i j) y| * |mollify n (pderiv j w) y| ≤
                      B_A * (3 * Mdw j) :=
                    mul_le_mul (hdA_bound y hy i i j)
                      (abs_mollify_le (hdw_C1 j).continuous (hMdw j) n y)
                      (abs_nonneg _) (by linarith)
                  linarith
            _ = M_div := by
                  dsimp [M_div]
                  simp_rw [← Finset.mul_sum]
        · have h0 : divOp A (ψ_n n) y = 0 := by
            rw [divOp_expand_C2 A hA_cd ((hψn_cd n).contDiffAt.of_le two_le_smooth_top)]
            have h1 : ∀ j, pderiv j (ψ_n n) y = 0 := fun j => by
              rw [hd_ψn n j]
              exact apply_eq_zero_of_notMem_tsupport fun hm =>
                hy (hK78_sub_K1 (mollify_tsupport_subset n (hdw_tsupp j) hm))
            have h2 : ∀ i j, pderiv i (pderiv j (ψ_n n)) y = 0 := fun i j => by
              rw [hdd_ψn n i j]
              exact apply_eq_zero_of_notMem_tsupport fun hm =>
                hy (hK78_sub_K1 (mollify_tsupport_subset n (hddw_tsupp i j) hm))
            simp [h1, h2]
          rw [h0, abs_zero]
          have hnonneg : 0 ≤ M_div := by
            dsimp [M_div]
            refine mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
            have h1 := hMddw0 i j
            have h2 := hMdw0 j
            linarith
          exact hnonneg)
      (fun y => by
        have hexp_n : ∀ n, divOp A (ψ_n n) y =
            (∑ i : Fin d, ∑ j : Fin d, A i j y * mollify n (pderiv i (pderiv j w)) y) +
            (∑ i : Fin d, ∑ j : Fin d, pderiv i (A i j) y * mollify n (pderiv j w) y) := by
          intro n
          rw [divOp_expand_C2 A hA_cd ((hψn_cd n).contDiffAt.of_le two_le_smooth_top)]
          simp_rw [hdd_ψn n, hd_ψn n]
        rw [funext hexp_n, divOp_expand_C2 A hA_cd hw_cd.contDiffAt]
        refine Filter.Tendsto.add ?_ ?_
        · exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
            (tendsto_mollify_apply (hddw_C0 i j) y).const_mul (A i j y)
        · exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
            (tendsto_mollify_apply (hdw_C1 j).continuous y).const_mul (pderiv i (A i j) y))
  -- Pass the smooth `H²` inequality to the limit `n → ∞`
  have hLHS_lim :
      Tendsto (fun n =>
        (∫ y, (ψ_n n y) ^ 2) +
        (∑ i : Fin d, ∫ y, (pderiv i (ψ_n n) y) ^ 2) +
        (∑ i : Fin d, ∑ k : Fin d, ∫ y, (pderiv i (pderiv k (ψ_n n)) y) ^ 2))
      atTop
      (𝓝 ((∫ y, (w y) ^ 2) +
          (∑ i : Fin d, ∫ y, (pderiv i w y) ^ 2) +
          (∑ i : Fin d, ∑ k : Fin d, ∫ y, (pderiv i (pderiv k w) y) ^ 2))) :=
    (hlim_w.add (tendsto_finsetSum _ fun i _ => hlim_dw i)).add
      (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ => hlim_ddw i k)
  have hRHS_lim :
      Tendsto (fun n => C_ell * ((∫ y, (divOp A (ψ_n n) y) ^ 2) + (∫ y, (ψ_n n y) ^ 2)))
      atTop
      (𝓝 (C_ell * ((∫ y, (divOp A w y) ^ 2) + (∫ y, (w y) ^ 2)))) :=
    (hlim_div.add hlim_w).const_mul C_ell
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim
    (Eventually.of_forall fun n => hsmooth (ψ_n n) (hψn_cd n) (hψn_tsupp1 n))

/- ## Module 3: Part3_DifferenceQuotientBootstrap.lean -/

/- ### Iterated Finite Differences Along `List (Fin d × ℝ)` and Discrete Leibniz Rule -/

def diffStep {d : ℕ} (p : Fin d × ℝ) (g : Coordinates d → ℝ) (y : Coordinates d) : ℝ :=
  (g (y + p.2 • coordinateVector p.1) - g y) / p.2

def diffList {d : ℕ} : List (Fin d × ℝ) → (Coordinates d → ℝ) → Coordinates d → ℝ
  | [], g => g
  | p :: L, g => diffStep p (diffList L g)

def stepSum {d : ℕ} : List (Fin d × ℝ) → ℝ
  | [] => 0
  | p :: L => |p.2| + stepSum L

def iterDiffSame {d : ℕ} (m : Fin d) (h : ℝ) (r : ℕ) (g : Coordinates d → ℝ) : Coordinates d → ℝ :=
  diffList (List.replicate r (m, h)) g

lemma stepSum_nonneg {d : ℕ} : ∀ L : List (Fin d × ℝ), 0 ≤ stepSum L
  | [] => le_rfl
  | p :: L => add_nonneg (abs_nonneg p.2) (stepSum_nonneg L)

lemma norm_coordinateVector_le_one {d : ℕ} (m : Fin d) :
    ‖(coordinateVector m : Coordinates d)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  by_cases h : i = m
  · subst h; simp [coordinateVector]
  · simp [coordinateVector, Pi.single_eq_of_ne h]

lemma norm_smul_coordinateVector_le {d : ℕ} (m : Fin d) (t : ℝ) :
    ‖t • (coordinateVector m : Coordinates d)‖ ≤ |t| := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg t) (norm_coordinateVector_le_one m)

lemma diffList_add {d : ℕ} : ∀ (L : List (Fin d × ℝ)) (g₁ g₂ : Coordinates d → ℝ) (y : Coordinates d),
    diffList L (fun w => g₁ w + g₂ w) y = diffList L g₁ y + diffList L g₂ y
  | [], _, _, _ => rfl
  | p :: L, g₁, g₂, y => by
      simp only [diffList, diffStep, diffList_add L g₁ g₂]
      ring

lemma diffList_sub {d : ℕ} : ∀ (L : List (Fin d × ℝ)) (g₁ g₂ : Coordinates d → ℝ) (y : Coordinates d),
    diffList L (fun w => g₁ w - g₂ w) y = diffList L g₁ y - diffList L g₂ y
  | [], _, _, _ => rfl
  | p :: L, g₁, g₂, y => by
      simp only [diffList, diffStep, diffList_sub L g₁ g₂]
      ring

lemma diffList_const_mul {d : ℕ} (c : ℝ) :
    ∀ (L : List (Fin d × ℝ)) (g : Coordinates d → ℝ) (y : Coordinates d),
      diffList L (fun w => c * g w) y = c * diffList L g y
  | [], _, _ => rfl
  | p :: L, g, y => by
      simp only [diffList, diffStep, diffList_const_mul c L g]
      ring

lemma diffList_sum {d : ℕ} {ι : Type*} (s : Finset ι) :
    ∀ (L : List (Fin d × ℝ)) (g : ι → Coordinates d → ℝ) (y : Coordinates d),
      diffList L (fun w => ∑ k ∈ s, g k w) y = ∑ k ∈ s, diffList L (g k) y
  | [], _, _ => rfl
  | p :: L, g, y => by
      simp only [diffList, diffStep, diffList_sum s L g, ← Finset.sum_sub_distrib, Finset.sum_div]

lemma diffList_congr_ball {d : ℕ} :
    ∀ (L : List (Fin d × ℝ)) {R : ℝ} {g₁ g₂ : Coordinates d → ℝ},
      (∀ z ∈ Metric.ball (0 : Coordinates d) R, g₁ z = g₂ z) →
      ∀ y, ‖y‖ + stepSum L < R → diffList L g₁ y = diffList L g₂ y
  | [], R, g₁, g₂, hEq, y, hy => by
      apply hEq
      rw [mem_ball_zero_iff]
      simpa [stepSum] using hy
  | p :: L, R, g₁, g₂, hEq, y, hy => by
      simp only [diffList, diffStep]
      have hy0 : ‖y‖ + stepSum L < R := by
        simp only [stepSum] at hy
        have := abs_nonneg p.2
        linarith
      have hy1 : ‖y + p.2 • coordinateVector p.1‖ + stepSum L < R := by
        simp only [stepSum] at hy
        linarith [norm_add_le y (p.2 • coordinateVector p.1),
          norm_smul_coordinateVector_le p.1 p.2]
      rw [diffList_congr_ball L hEq _ hy1, diffList_congr_ball L hEq _ hy0]

/-- Proper discrete-Leibniz splits `(L₁, L₂, shift)` with `L₁ ≠ []` and `L₂.length < L.length`. -/
def properSplits {d : ℕ} :
    List (Fin d × ℝ) → List (List (Fin d × ℝ) × List (Fin d × ℝ) × Coordinates d)
  | [] => []
  | p :: L =>
      ([p], L, p.2 • coordinateVector p.1) ::
        (properSplits L).flatMap (fun t =>
          [(t.1, p :: t.2.1, t.2.2),
           (p :: t.1, t.2.1, t.2.2 + p.2 • coordinateVector p.1)])

lemma properSplits_spec {d : ℕ} :
    ∀ (L : List (Fin d × ℝ)) (t : List (Fin d × ℝ) × List (Fin d × ℝ) × Coordinates d),
      t ∈ properSplits L →
      t.1.length ≤ L.length ∧
      t.2.1.length < L.length ∧
      (∀ q ∈ t.1, q ∈ L) ∧
      (∀ q ∈ t.2.1, q ∈ L) ∧
      stepSum t.1 ≤ stepSum L ∧
      stepSum t.2.1 ≤ stepSum L ∧
      ‖t.2.2‖ + stepSum t.2.1 ≤ stepSum L
  | [], t, ht => by simp [properSplits] at ht
  | p :: L, t, ht => by
      simp only [properSplits, List.mem_cons, List.mem_flatMap] at ht
      rcases ht with rfl | ⟨s, hs, hmem⟩
      · refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
        · intro q hq; simp at hq; simp [hq]
        · intro q hq; exact List.mem_cons_of_mem p hq
        · simp [stepSum, stepSum_nonneg L]
        · simp [stepSum]
        · simp only [stepSum]
          linarith [norm_smul_coordinateVector_le p.1 p.2]
      · obtain ⟨hl1, hl2, hm1, hm2, hs1, hs2, hnorm⟩ := properSplits_spec L s hs
        simp only [List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · refine ⟨hl1.trans (Nat.le_succ _), Nat.succ_lt_succ hl2, ?_, ?_, ?_, ?_, ?_⟩
          · intro q hq; exact List.mem_cons_of_mem p (hm1 q hq)
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem p (hm2 q hq')
          · simp only [stepSum]; linarith [abs_nonneg p.2]
          · simp only [stepSum]; linarith
          · simp only [stepSum]; linarith
        · refine ⟨Nat.succ_le_succ hl1, Nat.lt_succ_of_lt hl2, ?_, ?_, ?_, ?_, ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem p (hm1 q hq')
          · intro q hq; exact List.mem_cons_of_mem p (hm2 q hq)
          · simp only [stepSum]; linarith
          · simp only [stepSum]; linarith [abs_nonneg p.2]
          · simp only [stepSum]
            linarith [norm_add_le s.2.2 (p.2 • coordinateVector p.1),
              norm_smul_coordinateVector_le p.1 p.2]

lemma diffStep_mul {d : ℕ} (p : Fin d × ℝ) (F G : Coordinates d → ℝ) (y : Coordinates d) :
    diffStep p (fun w => F w * G w) y =
      F y * diffStep p G y + diffStep p F y * G (y + p.2 • coordinateVector p.1) := by
  simp only [diffStep, div_eq_mul_inv]
  ring

lemma diffStep_listSum {d : ℕ} {α : Type*} (p : Fin d × ℝ) :
    ∀ (ts : List α) (H : α → Coordinates d → ℝ) (y : Coordinates d),
      diffStep p (fun w => (ts.map fun t => H t w).sum) y =
      (ts.map fun t => diffStep p (H t) y).sum
  | [], _, _ => by simp [diffStep]
  | t :: ts, H, y => by
      simp only [List.map_cons, List.sum_cons]
      have h1 : diffStep p (fun w => H t w + (ts.map fun s => H s w).sum) y =
          diffStep p (H t) y + diffStep p (fun w => (ts.map fun s => H s w).sum) y := by
        simp only [diffStep]; ring
      rw [h1, diffStep_listSum p ts H y]

/-- Exact discrete Leibniz formula separating the top-order term `F y * diffList L G y` from
strictly lower-order terms `(L₁, L₂, v) ∈ properSplits L` (`L₂.length < L.length`). -/
lemma diffList_mul {d : ℕ} :
    ∀ (L : List (Fin d × ℝ)) (F G : Coordinates d → ℝ) (y : Coordinates d),
      diffList L (fun w => F w * G w) y =
        F y * diffList L G y +
        ((properSplits L).map fun t => diffList t.1 F y * diffList t.2.1 G (y + t.2.2)).sum
  | [], F, G, y => by simp [diffList, properSplits]
  | p :: L, F, G, y => by
      have ih : diffList L (fun z => F z * G z) =
          fun w => F w * diffList L G w +
            ((properSplits L).map fun t => diffList t.1 F w * diffList t.2.1 G (w + t.2.2)).sum :=
        funext (diffList_mul L F G)
      change diffStep p (diffList L (fun z => F z * G z)) y = _
      rw [ih]
      have hadd : diffStep p (fun w => F w * diffList L G w +
            ((properSplits L).map fun t => diffList t.1 F w * diffList t.2.1 G (w + t.2.2)).sum) y =
          diffStep p (fun w => F w * diffList L G w) y +
          diffStep p (fun w => ((properSplits L).map fun t =>
            diffList t.1 F w * diffList t.2.1 G (w + t.2.2)).sum) y := by
        simp only [diffStep]; ring
      rw [hadd, diffStep_mul, diffStep_listSum]
      have hhead : diffStep p F y = diffList [p] F y := rfl
      have htop : diffStep p (diffList L G) y = diffList (p :: L) G y := rfl
      rw [hhead, htop]
      have hflat : ∀ ts : List (List (Fin d × ℝ) × List (Fin d × ℝ) × Coordinates d),
          (ts.map fun t => diffStep p (fun w => diffList t.1 F w * diffList t.2.1 G (w + t.2.2)) y).sum =
          ((ts.flatMap fun t =>
            [(t.1, p :: t.2.1, t.2.2),
             (p :: t.1, t.2.1, t.2.2 + p.2 • coordinateVector p.1)]).map fun s =>
              diffList s.1 F y * diffList s.2.1 G (y + s.2.2)).sum := by
        intro ts
        induction ts with
        | nil => simp
        | cons t ts ihts =>
            simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
              List.sum_append, ihts]
            rw [diffStep_mul]
            have hshift : diffStep p (fun w => diffList t.2.1 G (w + t.2.2)) y =
                diffList (p :: t.2.1) G (y + t.2.2) := by
              simp only [diffList, diffStep]
              have hv : y + p.2 • coordinateVector p.1 + t.2.2 =
                  y + t.2.2 + p.2 • coordinateVector p.1 := by abel
              rw [hv]
            have hshift2 : y + p.2 • coordinateVector p.1 + t.2.2 =
                y + (t.2.2 + p.2 • coordinateVector p.1) := by abel
            rw [hshift, hshift2]
            simp only [List.map_nil, List.sum_nil, add_zero, diffList]
      rw [hflat]
      simp only [properSplits, List.map_cons, List.sum_cons]
      ring

/- ### Commutation of `diffList` with `pderiv` and Smoothness Preservation -/

lemma contDiffAt_shift {d : ℕ} (v : Coordinates d) {n : WithTop ℕ∞}
    {g : Coordinates d → ℝ} {y : Coordinates d} (hg : ContDiffAt ℝ n g (y + v)) :
    ContDiffAt ℝ n (fun w => g (w + v)) y :=
  hg.comp y (contDiff_id.add contDiff_const).contDiffAt

lemma pderiv_shift {d : ℕ} (v : Coordinates d) {g : Coordinates d → ℝ} {y : Coordinates d}
    (hg : DifferentiableAt ℝ g (y + v)) (i : Fin d) :
    pderiv i (fun w => g (w + v)) y = pderiv i g (y + v) := by
  unfold pderiv
  have h1 : HasFDerivAt (fun w : Coordinates d => w + v)
      (ContinuousLinearMap.id ℝ (Coordinates d)) y := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) y).add_const v
  change (fderiv ℝ (g ∘ fun w : Coordinates d => w + v) y) (coordinateVector i) = _
  rw [(hg.hasFDerivAt.comp y h1).fderiv]
  rfl

lemma contDiffAt_diffList {d : ℕ} {n : WithTop ℕ∞} :
    ∀ (L : List (Fin d × ℝ)) {R : ℝ} {g : Coordinates d → ℝ},
      (∀ z ∈ Metric.ball (0 : Coordinates d) R, ContDiffAt ℝ n g z) →
      ∀ y, ‖y‖ + stepSum L < R → ContDiffAt ℝ n (diffList L g) y
  | [], R, g, hg, y, hy => by
      apply hg
      rw [mem_ball_zero_iff]
      simpa [stepSum] using hy
  | p :: L, R, g, hg, y, hy => by
      simp only [stepSum] at hy
      have hy0 : ‖y‖ + stepSum L < R := by linarith [abs_nonneg p.2]
      have hy1 : ‖y + p.2 • coordinateVector p.1‖ + stepSum L < R := by
        linarith [norm_add_le y (p.2 • coordinateVector p.1),
          norm_smul_coordinateVector_le p.1 p.2]
      have h0 : ContDiffAt ℝ n (diffList L g) y := contDiffAt_diffList L hg y hy0
      have h1 : ContDiffAt ℝ n (fun w => diffList L g (w + p.2 • coordinateVector p.1)) y :=
        contDiffAt_shift _ (contDiffAt_diffList L hg _ hy1)
      have heq : diffList (p :: L) g =
          fun w => (p.2)⁻¹ * (diffList L g (w + p.2 • coordinateVector p.1) - diffList L g w) := by
        ext w; simp only [diffList, diffStep]; ring
      rw [heq]
      exact contDiffAt_const.mul (h1.sub h0)

lemma contDiff_diffList_global {d : ℕ} {n : WithTop ℕ∞} :
    ∀ (L : List (Fin d × ℝ)) {g : Coordinates d → ℝ},
      ContDiff ℝ n g → ContDiff ℝ n (diffList L g)
  | [], _, hg => hg
  | p :: L, g, hg => by
      have ih := contDiff_diffList_global L hg
      have hshift : ContDiff ℝ n (fun w => diffList L g (w + p.2 • coordinateVector p.1)) :=
        ih.comp (contDiff_id.add contDiff_const)
      have heq : diffList (p :: L) g =
          fun w => (p.2)⁻¹ * (diffList L g (w + p.2 • coordinateVector p.1) - diffList L g w) := by
        ext w; simp only [diffList, diffStep]; ring
      rw [heq]
      exact contDiff_const.mul (hshift.sub ih)

lemma pderiv_diffList {d : ℕ} (i : Fin d) :
    ∀ (L : List (Fin d × ℝ)) {R : ℝ} {g : Coordinates d → ℝ},
      (∀ z ∈ Metric.ball (0 : Coordinates d) R, ContDiffAt ℝ 1 g z) →
      ∀ y, ‖y‖ + stepSum L < R → pderiv i (diffList L g) y = diffList L (pderiv i g) y
  | [], _, _, _, _, _ => rfl
  | p :: L, R, g, hg, y, hy => by
      simp only [stepSum] at hy
      have hy0 : ‖y‖ + stepSum L < R := by linarith [abs_nonneg p.2]
      have hy1 : ‖y + p.2 • coordinateVector p.1‖ + stepSum L < R := by
        linarith [norm_add_le y (p.2 • coordinateVector p.1),
          norm_smul_coordinateVector_le p.1 p.2]
      have hd0 : DifferentiableAt ℝ (diffList L g) y :=
        (contDiffAt_diffList L hg y hy0).differentiableAt one_ne_zero
      have hd1_pt : DifferentiableAt ℝ (diffList L g) (y + p.2 • coordinateVector p.1) :=
        (contDiffAt_diffList L hg _ hy1).differentiableAt one_ne_zero
      have hd1 : DifferentiableAt ℝ (fun w => diffList L g (w + p.2 • coordinateVector p.1)) y :=
        hd1_pt.comp y ((differentiableAt_id).add (differentiableAt_const _))
      have hd_sub : DifferentiableAt ℝ
          (fun w => diffList L g (w + p.2 • coordinateVector p.1) - diffList L g w) y :=
        hd1.sub hd0
      have heq : diffList (p :: L) g =
          fun w => (p.2)⁻¹ * (diffList L g (w + p.2 • coordinateVector p.1) - diffList L g w) := by
        ext w; simp only [diffList, diffStep]; ring
      rw [heq, pderiv_const_mul (p.2)⁻¹ hd_sub i, pderiv_sub hd1 hd0 i,
          pderiv_shift _ hd1_pt i, pderiv_diffList i L hg _ hy1, pderiv_diffList i L hg y hy0]
      simp only [diffList, diffStep]
      ring

lemma pderiv2_diffList {d : ℕ} (i k : Fin d) (L : List (Fin d × ℝ))
    {R : ℝ} {g : Coordinates d → ℝ}
    (hg : ∀ z ∈ Metric.ball (0 : Coordinates d) R, ContDiffAt ℝ 2 g z)
    {y : Coordinates d} (hy : ‖y‖ + stepSum L < R) :
    pderiv i (pderiv k (diffList L g)) y = diffList L (pderiv i (pderiv k g)) y := by
  have hg1 : ∀ z ∈ Metric.ball (0 : Coordinates d) R, ContDiffAt ℝ 1 g z :=
    fun z hz => (hg z hz).of_le one_le_two_smooth
  have hdk1 : ∀ z ∈ Metric.ball (0 : Coordinates d) R, ContDiffAt ℝ 1 (pderiv k g) z :=
    fun z hz => ((hg z hz).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ w ∈ Metric.ball y ε, ‖w‖ + stepSum L < R := by
    refine ⟨(R - (‖y‖ + stepSum L)) / 2, by linarith, fun w hw => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have htri : ‖w‖ ≤ ‖y‖ + ‖w - y‖ := by
      have : w = y + (w - y) := by abel
      conv_lhs => rw [this]
      exact norm_add_le y (w - y)
    linarith
  have hev : pderiv k (diffList L g) =ᶠ[𝓝 y] diffList L (pderiv k g) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with w hw
    exact pderiv_diffList k L hg1 w (hball w hw)
  rw [pderiv_congr_nhds hev i, pderiv_diffList i L hdk1 y hy]

/- ### Uniform `L^∞` Bound on `diffList L Φ` for Globally Smooth `Φ` -/

lemma exists_sup_diffList_smooth {d : ℕ} :
    ∀ (k : ℕ) {Φ : Coordinates d → ℝ}, ContDiff ℝ ∞ Φ →
      ∃ M : ℝ, 1 ≤ M ∧
        ∀ L : List (Fin d × ℝ),
          L.length ≤ k →
          (∀ p ∈ L, p.2 ≠ 0) →
          ∀ y : Coordinates d, ‖y‖ + stepSum L ≤ 1 → |diffList L Φ y| ≤ M
  | 0, Φ, hΦ => by
      let K₁ : Set (Coordinates d) := Metric.closedBall (0 : Coordinates d) 1
      obtain ⟨ym, _, hym⟩ := (isCompact_closedBall (0 : Coordinates d) 1).exists_isMaxOn
        (Metric.nonempty_closedBall.mpr zero_le_one) (hΦ.continuous.abs.continuousOn)
      refine ⟨max 1 |Φ ym|, le_max_left 1 _, fun L hlen _ y hy => ?_⟩
      cases L with
      | nil =>
          simp only [stepSum, add_zero] at hy
          have hyK : y ∈ K₁ := by rwa [mem_closedBall_zero_iff]
          exact (hym hyK).trans (le_max_right 1 _)
      | cons p L' => simp at hlen
  | k + 1, Φ, hΦ => by
      obtain ⟨M₀, hM₀_ge, hM₀⟩ := exists_sup_diffList_smooth 0 hΦ
      have hex_m : ∀ m : Fin d, ∃ M : ℝ, 1 ≤ M ∧
          ∀ L' : List (Fin d × ℝ), L'.length ≤ k → (∀ p ∈ L', p.2 ≠ 0) →
            ∀ z : Coordinates d, ‖z‖ + stepSum L' ≤ 1 → |diffList L' (pderiv m Φ) z| ≤ M :=
        fun m => exists_sup_diffList_smooth k (pderiv_contDiff_top hΦ m)
      choose Mm hMm_ge hMm using hex_m
      refine ⟨M₀ + ∑ m : Fin d, Mm m, ?_, fun L hlen hne y hy => ?_⟩
      · have hsum_nonneg : 0 ≤ ∑ m : Fin d, Mm m :=
          Finset.sum_nonneg fun m _ => le_trans zero_le_one (hMm_ge m)
        linarith
      · cases L with
        | nil =>
            have h0 := hM₀ [] (by simp) (by simp) y hy
            have hsum_nonneg : 0 ≤ ∑ m : Fin d, Mm m :=
              Finset.sum_nonneg fun m _ => le_trans zero_le_one (hMm_ge m)
            linarith
        | cons p L' =>
            have hlen' : L'.length ≤ k := Nat.le_of_succ_le_succ hlen
            have hp_ne : p.2 ≠ 0 := hne p List.mem_cons_self
            have hne' : ∀ q ∈ L', q.2 ≠ 0 := fun q hq => hne q (List.mem_cons_of_mem p hq)
            let g : Coordinates d → ℝ := diffList L' Φ
            have hg_cd : ContDiff ℝ ∞ g := contDiff_diffList_global L' hΦ
            let γ : ℝ → ℝ := fun t => g (y + (t * p.2) • coordinateVector p.1)
            have hγ_deriv : ∀ t : ℝ, HasDerivAt γ
                (p.2 * pderiv p.1 g (y + (t * p.2) • coordinateVector p.1)) t := by
              intro t
              have hlin : HasDerivAt (fun s : ℝ => y + (s * p.2) • coordinateVector p.1)
                  (p.2 • coordinateVector p.1) t := by
                have h1 : HasDerivAt (fun s : ℝ => s * p.2) p.2 t := by
                  simpa using (hasDerivAt_id t).mul_const p.2
                simpa using (h1.smul_const (coordinateVector p.1)).const_add y
              have hcomp := (hg_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hlin
              have hval : fderiv ℝ g (y + (t * p.2) • coordinateVector p.1) (p.2 • coordinateVector p.1) =
                  p.2 * pderiv p.1 g (y + (t * p.2) • coordinateVector p.1) := by
                rw [map_smul, smul_eq_mul]; rfl
              rwa [hval] at hcomp
            have hγ_cont : ContinuousOn γ (Set.Icc 0 1) :=
              fun t _ => (hγ_deriv t).continuousAt.continuousWithinAt
            have hγ_diff : DifferentiableOn ℝ γ (Set.Ioo 0 1) :=
              fun t _ => (hγ_deriv t).differentiableAt.differentiableWithinAt
            obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope γ zero_lt_one hγ_cont hγ_diff
            rw [(hγ_deriv c).deriv] at hslope
            have hstep_eq : diffList (p :: L') Φ y =
                pderiv p.1 g (y + (c * p.2) • coordinateVector p.1) := by
              change (g (y + p.2 • coordinateVector p.1) - g y) / p.2 = _
              have hγ1 : γ 1 = g (y + p.2 • coordinateVector p.1) := by simp [γ]
              have hγ0 : γ 0 = g y := by simp [γ]
              rw [hγ1, hγ0, sub_zero, div_one] at hslope
              rw [← hslope, mul_div_cancel_left₀ _ hp_ne]
            let zc : Coordinates d := y + (c * p.2) • coordinateVector p.1
            have hzc_norm : ‖zc‖ + stepSum L' ≤ 1 := by
              simp only [stepSum] at hy
              have habs_c : |c * p.2| ≤ |p.2| := by
                rw [abs_mul, abs_of_pos hc.1]
                exact mul_le_of_le_one_left (abs_nonneg p.2) hc.2.le
              linarith [norm_add_le y ((c * p.2) • coordinateVector p.1),
                norm_smul_coordinateVector_le p.1 (c * p.2)]
            have hpderiv_eq : pderiv p.1 g zc = diffList L' (pderiv p.1 Φ) zc :=
              pderiv_diffList (R := 2) p.1 L'
                (fun z _ => (hΦ.contDiffAt.of_le one_le_smooth_top)) zc (by linarith)
            rw [hstep_eq, hpderiv_eq]
            have hle_m : |diffList L' (pderiv p.1 Φ) zc| ≤ Mm p.1 :=
              hMm p.1 L' hlen' hne' zc hzc_norm
            have hle_sum : Mm p.1 ≤ ∑ m : Fin d, Mm m :=
              Finset.single_le_sum (fun m _ => le_trans zero_le_one (hMm_ge m)) (Finset.mem_univ p.1)
            have hM₀_pos : 0 ≤ M₀ := le_trans zero_le_one hM₀_ge
            linarith

/- ### `L²` Difference-Quotient Bound `∫_{B_{R'}} (Δ_p g)² ≤ ∫_{B_{R'+|h|}} (∂_m g)²` -/

lemma integral_sq_translate_ball_le {d : ℕ} {H : Coordinates d → ℝ}
    {R' R : ℝ} (v : Coordinates d) (hv : R' + ‖v‖ ≤ R)
    (hH_int : IntegrableOn (fun z => (H z) ^ 2) (Metric.closedBall (0 : Coordinates d) R)) :
    ∫ y in Metric.closedBall (0 : Coordinates d) R', (H (y + v)) ^ 2 ≤
      ∫ z in Metric.closedBall (0 : Coordinates d) R, (H z) ^ 2 := by
  let K' : Set (Coordinates d) := Metric.closedBall (0 : Coordinates d) R'
  let K : Set (Coordinates d) := Metric.closedBall (0 : Coordinates d) R
  let τ : Coordinates d ≃ᵐ Coordinates d := MeasurableEquiv.addRight v
  have hmp : MeasurePreserving τ volume volume := measurePreserving_add_right volume v
  have himg_sub : τ '' K' ⊆ K := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff] at hy ⊢
    dsimp [τ]
    have htri := norm_add_le y v
    linarith
  have hpre : K' = τ ⁻¹' (τ '' K') := (τ.injective.preimage_image K').symm
  have heq : ∫ y in K', (H (y + v)) ^ 2 = ∫ z in τ '' K', (H z) ^ 2 := by
    have h1 := hmp.setIntegral_preimage_emb τ.measurableEmbedding (fun z => (H z) ^ 2) (τ '' K')
    rw [← hpre] at h1
    exact h1
  rw [heq]
  exact MeasureTheory.setIntegral_mono_set hH_int
    (Eventually.of_forall fun z => sq_nonneg (H z)) himg_sub.eventuallyLE

lemma integral_sq_diffStep_le {d : ℕ} {g : Coordinates d → ℝ} {R R' : ℝ}
    (hg : ∀ z ∈ Metric.ball (0 : Coordinates d) R, ContDiffAt ℝ 1 g z)
    (_hR'_pos : 0 ≤ R') (p : Fin d × ℝ) (hp : p.2 ≠ 0) (hR : R' + |p.2| < R) :
    ∫ y in Metric.closedBall (0 : Coordinates d) R', (diffStep p g y) ^ 2 ≤
      ∫ z in Metric.closedBall (0 : Coordinates d) (R' + |p.2|), (pderiv p.1 g z) ^ 2 := by
  let K' : Set (Coordinates d) := Metric.closedBall (0 : Coordinates d) R'
  let K : Set (Coordinates d) := Metric.closedBall (0 : Coordinates d) (R' + |p.2|)
  have hK_sub : K ⊆ Metric.ball (0 : Coordinates d) R :=
    Metric.closedBall_subset_ball hR
  have hdg_contOn : ContinuousOn (pderiv p.1 g) (Metric.ball (0 : Coordinates d) R) := by
    intro z hz
    exact ((((hg z hz).fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt).continuousWithinAt
  have hdg_sq_intK : IntegrableOn (fun z => (pderiv p.1 g z) ^ 2) K :=
    ((hdg_contOn.mono hK_sub).pow 2).integrableOn_compact (isCompact_closedBall _ _)
  -- 1D FTC + Jensen on `[0, 1]` for every `y ∈ K'`
  let I₁ : Set ℝ := Set.Ioc (0 : ℝ) 1
  have hpt_jensen : ∀ y ∈ K',
      (diffStep p g y) ^ 2 ≤
      ∫ t in I₁, (pderiv p.1 g (y + (t * p.2) • coordinateVector p.1)) ^ 2 := by
    intro y hy
    let φ : ℝ → ℝ := fun t => pderiv p.1 g (y + (t * p.2) • coordinateVector p.1)
    let γ : ℝ → ℝ := fun t => g (y + (t * p.2) • coordinateVector p.1)
    have hmem_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        y + (t * p.2) • coordinateVector p.1 ∈ Metric.ball (0 : Coordinates d) R := by
      intro t ht
      rw [mem_ball_zero_iff]
      have hy_le : ‖y‖ ≤ R' := by simpa [K', mem_closedBall_zero_iff] using hy
      have habs_t : |t * p.2| ≤ |p.2| := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (abs_nonneg p.2) ht.2
      linarith [norm_add_le y ((t * p.2) • coordinateVector p.1),
        norm_smul_coordinateVector_le p.1 (t * p.2)]
    have hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (p.2 * φ t) t := by
      intro t ht
      have hlin : HasDerivAt (fun s : ℝ => y + (s * p.2) • coordinateVector p.1)
          (p.2 • coordinateVector p.1) t := by
        have h1 : HasDerivAt (fun s : ℝ => s * p.2) p.2 t := by
          simpa using (hasDerivAt_id t).mul_const p.2
        simpa using (h1.smul_const (coordinateVector p.1)).const_add y
      have hgd : DifferentiableAt ℝ g (y + (t * p.2) • coordinateVector p.1) :=
        (hg _ (hmem_ball t ht)).differentiableAt one_ne_zero
      have hcomp := hgd.hasFDerivAt.comp_hasDerivAt t hlin
      have hval : fderiv ℝ g (y + (t * p.2) • coordinateVector p.1) (p.2 • coordinateVector p.1) =
          p.2 * φ t := by
        rw [map_smul, smul_eq_mul]; rfl
      rwa [hval] at hcomp
    have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := by
      intro t ht
      have hlin_c : Continuous (fun s : ℝ => y + (s * p.2) • coordinateVector p.1) :=
        continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
      have hc_at : ContinuousAt (pderiv p.1 g) (y + (t * p.2) • coordinateVector p.1) :=
        ((((hg _ (hmem_ball t ht)).fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt)
      exact (ContinuousAt.comp (g := pderiv p.1 g)
        (f := fun s : ℝ => y + (s * p.2) • coordinateVector p.1)
        hc_at hlin_c.continuousAt).continuousWithinAt
    have hftc : ∫ t in (0 : ℝ)..1, p.2 * φ t = γ 1 - γ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hγ_deriv t (by simpa [Set.uIcc_of_le zero_le_one] using ht))
        ((hφ_cont.const_mul p.2).intervalIntegrable_of_Icc zero_le_one)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one] at hftc
    have havg : diffStep p g y = ∫ t in I₁, φ t := by
      change (g (y + p.2 • coordinateVector p.1) - g y) / p.2 = _
      have hγ10 : γ 1 - γ 0 = g (y + p.2 • coordinateVector p.1) - g y := by simp [γ]
      rw [← hγ10, ← hftc, mul_div_cancel_left₀ _ hp]
    rw [havg]
    let c : ℝ := ∫ t in I₁, φ t
    have hφ_int : IntegrableOn φ I₁ :=
      (hφ_cont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hφ2_int : IntegrableOn (fun t => (φ t) ^ 2) I₁ :=
      ((hφ_cont.pow 2).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hconst_int : IntegrableOn (fun _ : ℝ => c ^ 2) I₁ :=
      integrableOn_const (hs := by simp [I₁])
    have hvar_nonneg : 0 ≤ ∫ t in I₁, (φ t - c) ^ 2 :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun t _ => sq_nonneg _
    have hexpand : ∫ t in I₁, (φ t - c) ^ 2 =
        (∫ t in I₁, (φ t) ^ 2) - 2 * c * (∫ t in I₁, φ t) + ∫ t in I₁, c ^ 2 := by
      have hfn : (fun t => (φ t - c) ^ 2) = fun t => ((φ t) ^ 2 - (2 * c) * φ t) + c ^ 2 := by
        ext t; ring
      have hφ_sub : IntegrableOn (fun t => (φ t) ^ 2 - (2 * c) * φ t) I₁ :=
        hφ2_int.sub (hφ_int.const_mul (2 * c))
      rw [hfn, MeasureTheory.integral_add hφ_sub hconst_int,
          MeasureTheory.integral_sub hφ2_int (hφ_int.const_mul (2 * c)),
          MeasureTheory.integral_const_mul]
    have hvol1 : ∫ _t in I₁, c ^ 2 = c ^ 2 := by
      rw [MeasureTheory.setIntegral_const]
      simp [Measure.real, I₁, Real.volume_Ioc]
    have hc_def : ∫ t in I₁, φ t = c := rfl
    rw [hvol1, hc_def] at hexpand
    nlinarith
  -- Integrate `hpt_jensen` over `y ∈ K'` and swap `(y, t)` via Fubini on `K' ×ˢ I₁`
  have hdiff_contK' : ContinuousOn (diffStep p g) K' := by
    intro y hy
    have hy0 : y ∈ Metric.ball (0 : Coordinates d) R := by
      rw [mem_ball_zero_iff]
      have : ‖y‖ ≤ R' := by simpa [K', mem_closedBall_zero_iff] using hy
      linarith [abs_nonneg p.2]
    have hy1 : y + p.2 • coordinateVector p.1 ∈ Metric.ball (0 : Coordinates d) R := by
      rw [mem_ball_zero_iff]
      have : ‖y‖ ≤ R' := by simpa [K', mem_closedBall_zero_iff] using hy
      linarith [norm_add_le y (p.2 • coordinateVector p.1),
        norm_smul_coordinateVector_le p.1 p.2]
    have hc0 : ContinuousAt g y := (hg y hy0).continuousAt
    have hc1 : ContinuousAt (fun w => g (w + p.2 • coordinateVector p.1)) y :=
      (contDiffAt_shift (p.2 • coordinateVector p.1) (hg _ hy1)).continuousAt
    exact (((hc1.sub hc0).div_const p.2).continuousWithinAt)
  have hlhs_int : IntegrableOn (fun y => (diffStep p g y) ^ 2) K' :=
    (hdiff_contK'.pow 2).integrableOn_compact (isCompact_closedBall _ _)
  let F_prod : Coordinates d × ℝ → ℝ := fun yt =>
    (pderiv p.1 g (yt.1 + (yt.2 * p.2) • coordinateVector p.1)) ^ 2
  have hF_cont_prod : ContinuousOn F_prod (K' ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hmap_cont : Continuous (fun yt : Coordinates d × ℝ =>
        yt.1 + (yt.2 * p.2) • coordinateVector p.1) :=
      continuous_fst.add ((continuous_snd.mul continuous_const).smul continuous_const)
    have hmap_mem : MapsTo (fun yt : Coordinates d × ℝ =>
        yt.1 + (yt.2 * p.2) • coordinateVector p.1) (K' ×ˢ Set.Icc (0 : ℝ) 1)
        (Metric.ball (0 : Coordinates d) R) := by
      rintro ⟨y, t⟩ ⟨hy, ht⟩
      rw [mem_ball_zero_iff]
      have hy_le : ‖y‖ ≤ R' := by simpa [K', mem_closedBall_zero_iff] using hy
      have habs_t : |t * p.2| ≤ |p.2| := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (abs_nonneg p.2) ht.2
      linarith [norm_add_le y ((t * p.2) • coordinateVector p.1),
        norm_smul_coordinateVector_le p.1 (t * p.2)]
    exact ((hdg_contOn.comp hmap_cont.continuousOn hmap_mem).pow 2)
  have hF_int_prod : Integrable F_prod ((volume.restrict K').prod (volume.restrict I₁)) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact (hF_cont_prod.integrableOn_compact
      ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set
      (Set.prod_mono_right Set.Ioc_subset_Icc_self)
  have hrhs_int : IntegrableOn (fun y => ∫ t in I₁, F_prod (y, t)) K' :=
    hF_int_prod.integral_prod_left
  calc
    ∫ y in K', (diffStep p g y) ^ 2
        ≤ ∫ y in K', ∫ t in I₁, F_prod (y, t) :=
          MeasureTheory.setIntegral_mono_on hlhs_int hrhs_int isClosed_closedBall.measurableSet hpt_jensen
    _ = ∫ t in I₁, ∫ y in K', F_prod (y, t) :=
          MeasureTheory.integral_integral_swap hF_int_prod
    _ ≤ ∫ _t in I₁, ∫ z in K, (pderiv p.1 g z) ^ 2 := by
          refine MeasureTheory.setIntegral_mono_on hF_int_prod.integral_prod_right
            (integrableOn_const (hs := by simp [I₁])) measurableSet_Ioc fun t ht => ?_
          have hv : R' + ‖(t * p.2) • coordinateVector p.1‖ ≤ R' + |p.2| := by
            have h1 := norm_smul_coordinateVector_le p.1 (t * p.2)
            have h2 : |t * p.2| ≤ |p.2| := by
              rw [abs_mul, abs_of_pos ht.1]
              exact mul_le_of_le_one_left (abs_nonneg p.2) ht.2
            linarith
          exact integral_sq_translate_ball_le ((t * p.2) • coordinateVector p.1) hv hdg_sq_intK
    _ = ∫ z in K, (pderiv p.1 g z) ^ 2 := by
          rw [MeasureTheory.setIntegral_const]
          simp [Measure.real, I₁, Real.volume_Ioc]

/- ### Finite-List Sum Cauchy–Schwarz & Integral Helpers -/

lemma sq_list_sum_le {α : Type*} :
    ∀ (ts : List α) (f : α → ℝ),
      ((ts.map f).sum) ^ 2 ≤ (2 ^ ts.length : ℝ) * ((ts.map fun t => (f t) ^ 2).sum)
  | [], _ => by simp
  | t :: ts, f => by
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h2 : (f t + (ts.map f).sum) ^ 2 ≤ 2 * (f t) ^ 2 + 2 * ((ts.map f).sum) ^ 2 := by
        have : 0 ≤ (f t - (ts.map f).sum) ^ 2 := sq_nonneg _
        nlinarith
      have ih := sq_list_sum_le ts f
      have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ts.length := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hpow_succ : ((2 : ℝ) ^ (ts.length + 1)) = 2 * (2 : ℝ) ^ ts.length := by ring
      rw [hpow_succ]
      nlinarith [sq_nonneg (f t)]

lemma setIntegral_list_sum {d : ℕ} {α : Type*} {K : Set (Coordinates d)} :
    ∀ (ts : List α) (H : α → Coordinates d → ℝ),
      (∀ t ∈ ts, IntegrableOn (H t) K) →
      IntegrableOn (fun y => (ts.map fun t => H t y).sum) K ∧
        (∫ y in K, (ts.map fun t => H t y).sum) = (ts.map fun t => ∫ y in K, H t y).sum
  | [], _, _ => by simp
  | t :: ts, H, hInt => by
      have ht : IntegrableOn (H t) K := hInt t List.mem_cons_self
      have hts := setIntegral_list_sum ts H (fun s hs => hInt s (List.mem_cons_of_mem t hs))
      simp only [List.map_cons, List.sum_cons]
      refine ⟨ht.add hts.1, ?_⟩
      rw [MeasureTheory.integral_add ht hts.1, hts.2]

lemma list_sum_le_length_mul {α : Type*} {B : ℝ} (hB : 0 ≤ B) :
    ∀ (ts : List α) (f : α → ℝ), (∀ t ∈ ts, f t ≤ B) → (ts.map f).sum ≤ (ts.length : ℝ) * B
  | [], _, _ => by simp
  | t :: ts, f, hf => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := hf t List.mem_cons_self
      have h2 := list_sum_le_length_mul hB ts f (fun s hs => hf s (List.mem_cons_of_mem t hs))
      linarith

def splitsBound : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + 2 * splitsBound k

lemma properSplits_length_le {d : ℕ} :
    ∀ (L : List (Fin d × ℝ)), (properSplits L).length ≤ splitsBound L.length
  | [] => by simp [properSplits, splitsBound]
  | p :: L => by
      have hflat_len : ∀ ts : List (List (Fin d × ℝ) × List (Fin d × ℝ) × Coordinates d),
          (ts.flatMap fun t =>
            [(t.1, p :: t.2.1, t.2.2),
             (p :: t.1, t.2.1, t.2.2 + p.2 • coordinateVector p.1)]).length = 2 * ts.length := by
        intro ts
        induction ts with
        | nil => simp
        | cons t ts ih => simp [List.flatMap_cons, ih]; omega
      simp only [properSplits, List.length_cons, hflat_len, splitsBound]
      have ih := properSplits_length_le L
      omega

/- ### Concentric Radii and Inductive `H²` Elliptic Bootstrap -/

def radBall (r : ℕ) : ℝ := 1 / 4 + 1 / (4 * ((r : ℝ) + 1))

lemma radBall_gt_quarter (r : ℕ) : 1 / 4 < radBall r := by
  unfold radBall
  have : 0 < 1 / (4 * ((r : ℝ) + 1)) := by positivity
  linarith

lemma radBall_le_half (r : ℕ) : radBall r ≤ 1 / 2 := by
  unfold radBall
  have hge : (4 : ℝ) ≤ 4 * ((r : ℝ) + 1) := by
    have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  have hdiv : 1 / (4 * ((r : ℝ) + 1)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hge
  linarith

lemma radBall_succ_lt (r : ℕ) : radBall (r + 1) < radBall r := by
  unfold radBall
  have hpos1 : (0 : ℝ) < 4 * ((r : ℝ) + 1) := by positivity
  have hpos2 : (0 : ℝ) < 4 * (((r + 1 : ℕ) : ℝ) + 1) := by positivity
  have hlt : 4 * ((r : ℝ) + 1) < 4 * (((r + 1 : ℕ) : ℝ) + 1) := by
    push_cast; linarith
  have hdiv : 1 / (4 * (((r + 1 : ℕ) : ℝ) + 1)) < 1 / (4 * ((r : ℝ) + 1)) :=
    one_div_lt_one_div_of_lt hpos1 hlt
  linarith

lemma pderiv_list_sum {d : ℕ} {α : Type*} (i : Fin d) :
    ∀ (ts : List α) (H : α → Coordinates d → ℝ) (y : Coordinates d),
      (∀ t ∈ ts, DifferentiableAt ℝ (H t) y) →
      pderiv i (fun w => (ts.map fun t => H t w).sum) y = (ts.map fun t => pderiv i (H t) y).sum
  | [], _, _, _ => by
      simp only [List.map_nil, List.sum_nil]
      exact pderiv_eq_zero_of_eventuallyEq_zero EventuallyEq.rfl i
  | t :: ts, H, y, hD => by
      have ht : DifferentiableAt ℝ (H t) y := hD t List.mem_cons_self
      have hlist_d : ∀ us : List α, (∀ s ∈ us, DifferentiableAt ℝ (H s) y) →
          DifferentiableAt ℝ (fun w => (us.map fun s => H s w).sum) y := by
        intro us hus
        induction us with
        | nil => simp
        | cons s us' ih =>
            simp only [List.map_cons, List.sum_cons]
            exact (hus s List.mem_cons_self).add
              (ih fun q hq => hus q (List.mem_cons_of_mem s hq))
      have hts_diff : DifferentiableAt ℝ (fun w => (ts.map fun s => H s w).sum) y :=
        hlist_d ts (fun s hs => hD s (List.mem_cons_of_mem t hs))
      simp only [List.map_cons, List.sum_cons]
      rw [pderiv_add ht hts_diff i,
          pderiv_list_sum i ts H y (fun s hs => hD s (List.mem_cons_of_mem t hs))]

lemma integrableOn_diffList_C2 {d : ℕ} {u : Coordinates d → ℝ}
    (hu_cd : ∀ y ∈ Metric.ball (0 : Coordinates d) 1, ContDiffAt ℝ 2 u y)
    (M : List (Fin d × ℝ)) (R : ℝ) (hRM : R + stepSum M < 1) :
    IntegrableOn (fun y => (diffList M u y) ^ 2) (Metric.closedBall (0 : Coordinates d) R) ∧
    (∀ i : Fin d, IntegrableOn (fun y => (pderiv i (diffList M u) y) ^ 2)
      (Metric.closedBall (0 : Coordinates d) R)) ∧
    (∀ i k : Fin d, IntegrableOn (fun y => (pderiv i (pderiv k (diffList M u)) y) ^ 2)
      (Metric.closedBall (0 : Coordinates d) R)) := by
  have huM_cd : ∀ y ∈ Metric.closedBall (0 : Coordinates d) R,
      ContDiffAt ℝ 2 (diffList M u) y := by
    intro y hy
    have hyl : ‖y‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hy
    exact contDiffAt_diffList M hu_cd y (by linarith)
  refine ⟨?_, fun i => ?_, fun i k => ?_⟩
  · exact ((ContinuousOn.pow (fun y hy => (huM_cd y hy).continuousAt.continuousWithinAt) 2)).integrableOn_compact
      (isCompact_closedBall _ _)
  · have hc : ContinuousOn (pderiv i (diffList M u)) (Metric.closedBall (0 : Coordinates d) R) :=
      fun y hy => ((((huM_cd y hy).fderiv_right (m := 0) (by norm_num)).clm_apply
        contDiffAt_const).continuousAt).continuousWithinAt
    exact (hc.pow 2).integrableOn_compact (isCompact_closedBall _ _)
  · have hc : ContinuousOn (pderiv i (pderiv k (diffList M u)))
        (Metric.closedBall (0 : Coordinates d) R) := by
      intro y hy
      have h1 : ContDiffAt ℝ 1 (pderiv k (diffList M u)) y :=
        ((huM_cd y hy).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
      exact (((h1.fderiv_right (m := 0) (by norm_num)).clm_apply
        contDiffAt_const).continuousAt).continuousWithinAt
    exact (hc.pow 2).integrableOn_compact (isCompact_closedBall _ _)

def ErrATerm {d : ℕ} (A : Fin d → Fin d → Coordinates d → ℝ) (u : Coordinates d → ℝ)
    (i j : Fin d) (t : List (Fin d × ℝ) × List (Fin d × ℝ) × Coordinates d) (y : Coordinates d) : ℝ :=
  diffList t.1 (pderiv i (A i j)) y * pderiv j (diffList t.2.1 u) (y + t.2.2) +
  diffList t.1 (A i j) y * pderiv i (pderiv j (diffList t.2.1 u)) (y + t.2.2)

lemma divOp_diffList_pointwise_identity {d : ℕ}
    (A : Fin d → Fin d → Coordinates d → ℝ) (q u : Coordinates d → ℝ)
    (hA_cd : ∀ i j, ContDiff ℝ ∞ (A i j))
    (hu_cd : ∀ y ∈ Metric.ball (0 : Coordinates d) 1, ContDiffAt ℝ 2 u y)
    (hpde : ∀ y ∈ Metric.ball (0 : Coordinates d) (3 / 4), divOp A u y = q y * u y)
    (L : List (Fin d × ℝ)) {R₂ R₃ : ℝ}
    (hR23 : R₂ < R₃) (hR3_1 : R₃ + stepSum L < 1) (hR2_34 : R₂ + stepSum L < 3 / 4) :
    ∀ y ∈ Metric.closedBall (0 : Coordinates d) R₂,
      divOp A (diffList L u) y =
      q y * diffList L u y +
      ((properSplits L).map fun t => diffList t.1 q y * diffList t.2.1 u (y + t.2.2)).sum -
      ∑ i : Fin d, ∑ j : Fin d, ((properSplits L).map fun t => ErrATerm A u i j t y).sum := by
  have hu_cd1 : ∀ z ∈ Metric.ball (0 : Coordinates d) 1, ContDiffAt ℝ 1 u z :=
    fun z hz => (hu_cd z hz).of_le one_le_two_smooth
  have huL_C2_ball : ∀ z ∈ Metric.ball (0 : Coordinates d) R₃, ContDiffAt ℝ 2 (diffList L u) z := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    exact contDiffAt_diffList L hu_cd z (by linarith)
  intro y hy
  have hy_norm : ‖y‖ ≤ R₂ := by simpa [mem_closedBall_zero_iff] using hy
  have hpde_diff : diffList L (divOp A u) y = diffList L (fun w => q w * u w) y :=
    diffList_congr_ball L (fun z hz => hpde z hz) y (by linarith)
  have hrhs_leib := diffList_mul L q u y
  have hlhs_leib : diffList L (divOp A u) y =
      divOp A (diffList L u) y +
      ∑ i : Fin d, ∑ j : Fin d, ((properSplits L).map fun t => ErrATerm A u i j t y).sum := by
    unfold divOp
    rw [diffList_sum Finset.univ L _ y]
    have hflux_C1 : ∀ i : Fin d, ∀ z ∈ Metric.ball (0 : Coordinates d) 1,
        ContDiffAt ℝ 1 (fun w => ∑ j : Fin d, A i j w * pderiv j u w) z := by
      intro i z hz
      refine ContDiffAt.sum fun j _ => ((hA_cd i j).contDiffAt.of_le one_le_smooth_top).mul ?_
      exact ((hu_cd z hz).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have hi_comm : ∀ i : Fin d,
        diffList L (pderiv i (fun w => ∑ j : Fin d, A i j w * pderiv j u w)) y =
        pderiv i (fun w => ∑ j : Fin d, A i j w * pderiv j (diffList L u) w) y +
        ∑ j : Fin d, ((properSplits L).map fun t => ErrATerm A u i j t y).sum := by
      intro i
      rw [← pderiv_diffList i L (hflux_C1 i) y (by linarith)]
      have hball_y : Metric.ball (0 : Coordinates d) (3 / 4 - stepSum L) ∈ 𝓝 y := by
        refine Metric.isOpen_ball.mem_nhds ?_
        rw [mem_ball_zero_iff]; linarith
      have hev_L : diffList L (fun w => ∑ j : Fin d, A i j w * pderiv j u w) =ᶠ[𝓝 y]
          fun w => (∑ j : Fin d, A i j w * pderiv j (diffList L u) w) +
            ∑ j : Fin d, ((properSplits L).map fun t =>
              diffList t.1 (A i j) w * pderiv j (diffList t.2.1 u) (w + t.2.2)).sum := by
        filter_upwards [hball_y] with w hw
        rw [mem_ball_zero_iff] at hw
        rw [diffList_sum Finset.univ L _ w, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [diffList_mul L (A i j) (pderiv j u) w]
        congr 1
        · rw [← pderiv_diffList j L hu_cd1 w (by linarith)]
        · refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
          obtain ⟨_, _, _, _, _, _, hnorm_t⟩ := properSplits_spec L t ht
          rw [← pderiv_diffList j t.2.1 hu_cd1 (w + t.2.2)]
          linarith [norm_add_le w t.2.2]
      rw [pderiv_congr_nhds hev_L i]
      have hd_main : DifferentiableAt ℝ (fun w => ∑ j : Fin d, A i j w * pderiv j (diffList L u) w) y := by
        refine DifferentiableAt.fun_sum (u := Finset.univ) fun j _ =>
          ((hA_cd i j).differentiable (by simp) y).mul ?_
        have h1 : ContDiffAt ℝ 1 (pderiv j (diffList L u)) y :=
          ((huL_C2_ball y (by rw [mem_ball_zero_iff]; linarith)).fderiv_right
            (m := 1) (by norm_num)).clm_apply contDiffAt_const
        exact h1.differentiableAt one_ne_zero
      have hd_split_term : ∀ (j : Fin d) (t : List (Fin d × ℝ) × List (Fin d × ℝ) × Coordinates d),
          t ∈ properSplits L →
          DifferentiableAt ℝ (fun w =>
            diffList t.1 (A i j) w * pderiv j (diffList t.2.1 u) (w + t.2.2)) y := by
        intro j t ht
        obtain ⟨_, _, _, _, _, _, hnorm_t⟩ := properSplits_spec L t ht
        have hdA_t : DifferentiableAt ℝ (diffList t.1 (A i j)) y :=
          (contDiff_diffList_global t.1 (hA_cd i j)).differentiable (by simp) y
        have hyt_ball : ‖y + t.2.2‖ + stepSum t.2.1 < 1 := by
          linarith [norm_add_le y t.2.2]
        have hu_t_C2 : ContDiffAt ℝ 2 (diffList t.2.1 u) (y + t.2.2) :=
          contDiffAt_diffList t.2.1 hu_cd (y + t.2.2) hyt_ball
        have hdu_t_C1 : ContDiffAt ℝ 1 (pderiv j (diffList t.2.1 u)) (y + t.2.2) :=
          (hu_t_C2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
        have hd_sh : DifferentiableAt ℝ (fun w => pderiv j (diffList t.2.1 u) (w + t.2.2)) y :=
          (contDiffAt_shift t.2.2 hdu_t_C1).differentiableAt one_ne_zero
        exact hdA_t.mul hd_sh
      have hd_j_list : ∀ j : Fin d, DifferentiableAt ℝ (fun w => ((properSplits L).map fun t =>
          diffList t.1 (A i j) w * pderiv j (diffList t.2.1 u) (w + t.2.2)).sum) y := by
        intro j
        have hlist_diff : ∀ ts : List (List (Fin d × ℝ) × List (Fin d × ℝ) × Coordinates d),
            (∀ t ∈ ts, t ∈ properSplits L) →
            DifferentiableAt ℝ (fun w => (ts.map fun t =>
              diffList t.1 (A i j) w * pderiv j (diffList t.2.1 u) (w + t.2.2)).sum) y := by
          intro ts hsub
          induction ts with
          | nil => simp
          | cons t ts' ihts =>
              simp only [List.map_cons, List.sum_cons]
              exact (hd_split_term j t (hsub t List.mem_cons_self)).add
                (ihts fun s hs => hsub s (List.mem_cons_of_mem t hs))
        exact hlist_diff (properSplits L) (fun _ h => h)
      have hd_sum : DifferentiableAt ℝ (fun w => ∑ j : Fin d, ((properSplits L).map fun t =>
          diffList t.1 (A i j) w * pderiv j (diffList t.2.1 u) (w + t.2.2)).sum) y :=
        DifferentiableAt.fun_sum (u := Finset.univ) fun j _ => hd_j_list j
      rw [pderiv_add hd_main hd_sum i]
      congr 1
      rw [pderiv_sum Finset.univ (fun j _ => hd_j_list j) i]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pderiv_list_sum i (properSplits L) _ y (fun t ht => hd_split_term j t ht)]
      refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
      obtain ⟨_, _, _, _, _, _, hnorm_t⟩ := properSplits_spec L t ht
      have hdA_t : DifferentiableAt ℝ (diffList t.1 (A i j)) y :=
        (contDiff_diffList_global t.1 (hA_cd i j)).differentiable (by simp) y
      have hyt_ball : ‖y + t.2.2‖ + stepSum t.2.1 < 1 := by
        linarith [norm_add_le y t.2.2]
      have hu_t_C2 : ContDiffAt ℝ 2 (diffList t.2.1 u) (y + t.2.2) :=
        contDiffAt_diffList t.2.1 hu_cd (y + t.2.2) hyt_ball
      have hdu_t_C1 : ContDiffAt ℝ 1 (pderiv j (diffList t.2.1 u)) (y + t.2.2) :=
        (hu_t_C2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
      have hdu_pt : DifferentiableAt ℝ (pderiv j (diffList t.2.1 u)) (y + t.2.2) :=
        hdu_t_C1.differentiableAt one_ne_zero
      have hd_sh : DifferentiableAt ℝ (fun w => pderiv j (diffList t.2.1 u) (w + t.2.2)) y :=
        (contDiffAt_shift t.2.2 hdu_t_C1).differentiableAt one_ne_zero
      rw [pderiv_mul hdA_t hd_sh i, pderiv_shift t.2.2 hdu_pt i,
          pderiv_diffList i t.1 (fun z _ => (hA_cd i j).contDiffAt.of_le one_le_smooth_top)
            y (show ‖y‖ + stepSum t.1 < 2 by
              have := (properSplits_spec L t ht).2.2.2.2.1; linarith)]
      dsimp [ErrATerm]
      ring
    simp_rw [hi_comm, Finset.sum_add_distrib]
  linarith [hpde_diff, hrhs_leib, hlhs_leib]

lemma divOp_diffList_L2_bound {d : ℕ}
    (A : Fin d → Fin d → Coordinates d → ℝ) (q u : Coordinates d → ℝ)
    (hA_cd : ∀ i j, ContDiff ℝ ∞ (A i j))
    (hq_cd : ContDiff ℝ ∞ q)
    (hu_cd : ∀ y ∈ Metric.ball (0 : Coordinates d) 1, ContDiffAt ℝ 2 u y)
    (hpde : ∀ y ∈ Metric.ball (0 : Coordinates d) (3 / 4), divOp A u y = q y * u y)
    (r : ℕ) {C_r δ_r R₂ R₃ R_hi M_coef : ℝ}
    (hCr_pos : 0 < C_r) (hM_coef_ge1 : 1 ≤ M_coef)
    (hR23 : R₂ < R₃) (_hR_hi_1 : R_hi ≤ 1 / 2)
    (hMq_le : ∀ L' : List (Fin d × ℝ), L'.length ≤ r + 1 → (∀ p ∈ L', p.2 ≠ 0) →
      ∀ y : Coordinates d, ‖y‖ + stepSum L' ≤ 1 → |diffList L' q y| ≤ M_coef)
    (hMA_le : ∀ (i j : Fin d) (L' : List (Fin d × ℝ)), L'.length ≤ r + 1 → (∀ p ∈ L', p.2 ≠ 0) →
      ∀ y : Coordinates d, ‖y‖ + stepSum L' ≤ 1 → |diffList L' (A i j) y| ≤ M_coef)
    (hMdA_le : ∀ (m i j : Fin d) (L' : List (Fin d × ℝ)), L'.length ≤ r + 1 → (∀ p ∈ L', p.2 ≠ 0) →
      ∀ y : Coordinates d, ‖y‖ + stepSum L' ≤ 1 → |diffList L' (pderiv m (A i j)) y| ≤ M_coef)
    (hIH : ∀ L' : List (Fin d × ℝ), L'.length ≤ r → (∀ p ∈ L', p.2 ≠ 0) → stepSum L' < δ_r →
      (∫ y in Metric.closedBall (0 : Coordinates d) R_hi, (diffList L' u y) ^ 2) +
      (∑ i : Fin d, ∫ y in Metric.closedBall (0 : Coordinates d) R_hi, (pderiv i (diffList L' u) y) ^ 2) +
      (∑ i : Fin d, ∑ k : Fin d, ∫ y in Metric.closedBall (0 : Coordinates d) R_hi,
        (pderiv i (pderiv k (diffList L' u)) y) ^ 2) ≤ C_r)
    (L : List (Fin d × ℝ))
    (hlen : L.length ≤ r + 1) (hne : ∀ p ∈ L, p.2 ≠ 0) (hstep_δr : stepSum L < δ_r)
    (hR2_hi : R₂ + stepSum L ≤ R_hi) (hR3_1 : R₃ + stepSum L < 1)
    (hR2_34 : R₂ + stepSum L < 3 / 4) (hRhi_1 : R_hi + stepSum L < 1)
    (huL_L2_K2 : ∫ y in Metric.closedBall (0 : Coordinates d) R₂, (diffList L u y) ^ 2 ≤ C_r) :
    ∫ y in Metric.closedBall (0 : Coordinates d) R₂, (divOp A (diffList L u) y) ^ 2 ≤
      4 * M_coef ^ 2 * C_r +
      4 * ((2 : ℝ) ^ splitsBound (r + 1)) * (splitsBound (r + 1) : ℝ) * M_coef ^ 2 * C_r +
      4 * ((d : ℝ) ^ 4) * ((2 : ℝ) ^ splitsBound (r + 1)) * (splitsBound (r + 1) : ℝ) * (4 * M_coef ^ 2) * C_r := by
  let K₂ : Set (Coordinates d) := Metric.closedBall (0 : Coordinates d) R₂
  let K_hi : Set (Coordinates d) := Metric.closedBall (0 : Coordinates d) R_hi
  let N_sp : ℕ := splitsBound (r + 1)
  have hdiv_uL_eq := divOp_diffList_pointwise_identity A q u hA_cd hu_cd hpde L hR23 hR3_1 hR2_34
  have huL_C2_ball : ∀ z ∈ Metric.ball (0 : Coordinates d) R₃, ContDiffAt ℝ 2 (diffList L u) z := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    exact contDiffAt_diffList L hu_cd z (by linarith only [hz, hR3_1])
  have huL_int_K2 : IntegrableOn (fun y => (diffList L u y) ^ 2) K₂ :=
    (integrableOn_diffList_C2 hu_cd L R₂ (by linarith only [hR2_34])).1
  have hdiv_cont_K2 : ContinuousOn (divOp A (diffList L u)) K₂ := by
    intro y hy
    have hy_ball : y ∈ Metric.ball (0 : Coordinates d) R₃ := by
      rw [mem_ball_zero_iff]
      have hyl : ‖y‖ ≤ R₂ := by simpa [K₂, mem_closedBall_zero_iff] using hy
      linarith only [hyl, hR23]
    have hexp : divOp A (diffList L u) =ᶠ[𝓝 y] fun z =>
        (∑ i : Fin d, ∑ j : Fin d, A i j z * pderiv i (pderiv j (diffList L u)) z) +
        (∑ i : Fin d, ∑ j : Fin d, pderiv i (A i j) z * pderiv j (diffList L u) z) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy_ball] with z hz
      exact divOp_expand_C2 A hA_cd (huL_C2_ball z hz)
    have hc2 : ContDiffAt ℝ 0 (fun z =>
        (∑ i : Fin d, ∑ j : Fin d, A i j z * pderiv i (pderiv j (diffList L u)) z) +
        (∑ i : Fin d, ∑ j : Fin d, pderiv i (A i j) z * pderiv j (diffList L u) z)) y := by
      refine (ContDiffAt.sum (𝕜 := ℝ) (n := 0) fun i _ =>
        ContDiffAt.sum (𝕜 := ℝ) (n := 0) fun j _ => ?_).add
        (ContDiffAt.sum (𝕜 := ℝ) (n := 0) fun i _ =>
        ContDiffAt.sum (𝕜 := ℝ) (n := 0) fun j _ => ?_)
      · have h1 : ContDiffAt ℝ 1 (pderiv j (diffList L u)) y :=
          ((huL_C2_ball y hy_ball).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
        exact ((hA_cd i j).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).mul
          ((h1.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const)
      · exact ((pderiv_contDiff_top (hA_cd i j) i).contDiffAt.of_le
          (WithTop.coe_le_coe.mpr le_top)).mul
          (((huL_C2_ball y hy_ball).fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const)
    exact (hc2.continuousAt.congr hexp.symm).continuousWithinAt
  have hdiv_int_K2 : IntegrableOn (fun y => (divOp A (diffList L u) y) ^ 2) K₂ :=
    (hdiv_cont_K2.pow 2).integrableOn_compact (isCompact_closedBall _ _)
  have hsplit_q_int : ∀ t ∈ properSplits L,
      IntegrableOn (fun y => (diffList t.1 q y * diffList t.2.1 u (y + t.2.2)) ^ 2) K₂ ∧
      ∫ y in K₂, (diffList t.1 q y * diffList t.2.1 u (y + t.2.2)) ^ 2 ≤ M_coef ^ 2 * C_r := by
    intro t ht
    obtain ⟨ht1_len, ht2_lt, ht1_mem, ht2_mem, ht1_step, ht2_step, ht_norm⟩ :=
      properSplits_spec L t ht
    have ht2_len : t.2.1.length ≤ r := Nat.le_of_lt_succ (lt_of_lt_of_le ht2_lt hlen)
    have ht1_ne : ∀ p ∈ t.1, p.2 ≠ 0 := fun p hp => hne p (ht1_mem p hp)
    have ht2_ne : ∀ p ∈ t.2.1, p.2 ≠ 0 := fun p hp => hne p (ht2_mem p hp)
    have ht2_δ : stepSum t.2.1 < δ_r := lt_of_le_of_lt ht2_step hstep_δr
    have hst2_0 : 0 ≤ stepSum t.2.1 := stepSum_nonneg t.2.1
    have hR_trans : R₂ + ‖t.2.2‖ ≤ R_hi := by
      linarith only [hR2_hi, ht_norm, hst2_0]
    have hRhi_step : R_hi + stepSum t.2.1 < 1 := by
      linarith only [hRhi_1, ht2_step]
    have hint_t2_Khi := integrableOn_diffList_C2 hu_cd t.2.1 R_hi hRhi_step
    have hc_sh : ContinuousOn (fun y => diffList t.2.1 u (y + t.2.2)) K₂ := by
      intro y hy
      have hy_le : ‖y‖ ≤ R₂ := by simpa [K₂, mem_closedBall_zero_iff] using hy
      have hyt : ‖y + t.2.2‖ + stepSum t.2.1 < 1 := by
        have htri := norm_add_le y t.2.2
        linarith only [hy_le, htri, ht_norm, hR2_34]
      exact ((contDiffAt_shift t.2.2 (contDiffAt_diffList t.2.1 hu_cd (y + t.2.2) hyt)).continuousAt).continuousWithinAt
    have hc_prod : ContinuousOn (fun y => diffList t.1 q y * diffList t.2.1 u (y + t.2.2)) K₂ :=
      ((contDiff_diffList_global t.1 hq_cd).continuous.continuousOn).mul hc_sh
    have hint_prod : IntegrableOn (fun y => (diffList t.1 q y * diffList t.2.1 u (y + t.2.2)) ^ 2) K₂ :=
      (hc_prod.pow 2).integrableOn_compact (isCompact_closedBall _ _)
    have hsh_int : IntegrableOn (fun y => (diffList t.2.1 u (y + t.2.2)) ^ 2) K₂ :=
      (hc_sh.pow 2).integrableOn_compact (isCompact_closedBall _ _)
    refine ⟨hint_prod, ?_⟩
    calc
      ∫ y in K₂, (diffList t.1 q y * diffList t.2.1 u (y + t.2.2)) ^ 2
          ≤ ∫ y in K₂, M_coef ^ 2 * (diffList t.2.1 u (y + t.2.2)) ^ 2 := by
            refine MeasureTheory.setIntegral_mono_on hint_prod (hsh_int.const_mul _)
              isClosed_closedBall.measurableSet fun y hy => ?_
            rw [mul_pow]
            have hy_le : ‖y‖ ≤ R₂ := by simpa [K₂, mem_closedBall_zero_iff] using hy
            have hq_le : |diffList t.1 q y| ≤ M_coef :=
              hMq_le t.1 (ht1_len.trans hlen) ht1_ne y (by linarith only [hy_le, ht1_step, hR2_34])
            have hq_sq : (diffList t.1 q y) ^ 2 ≤ M_coef ^ 2 := by
              rw [← sq_abs (diffList t.1 q y), ← sq_abs M_coef,
                  abs_of_nonneg (le_trans zero_le_one hM_coef_ge1)]
              exact pow_le_pow_left₀ (abs_nonneg _) hq_le 2
            exact mul_le_mul_of_nonneg_right hq_sq (sq_nonneg _)
      _ = M_coef ^ 2 * ∫ y in K₂, (diffList t.2.1 u (y + t.2.2)) ^ 2 :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ M_coef ^ 2 * ∫ z in K_hi, (diffList t.2.1 u z) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (integral_sq_translate_ball_le t.2.2 hR_trans hint_t2_Khi.1) (sq_nonneg _)
      _ ≤ M_coef ^ 2 * C_r := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hIH_t := hIH t.2.1 ht2_len ht2_ne ht2_δ
          have h1 : 0 ≤ ∑ i : Fin d, ∫ z in K_hi, (pderiv i (diffList t.2.1 u) z) ^ 2 :=
            Finset.sum_nonneg fun i _ =>
              MeasureTheory.setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ => sq_nonneg _
          have h2 : 0 ≤ ∑ i : Fin d, ∑ k : Fin d, ∫ z in K_hi,
              (pderiv i (pderiv k (diffList t.2.1 u)) z) ^ 2 :=
            Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
              MeasureTheory.setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ => sq_nonneg _
          linarith only [hIH_t, h1, h2]
  have hsplit_ErrA_int : ∀ (i j : Fin d), ∀ t ∈ properSplits L,
      IntegrableOn (fun y => (ErrATerm A u i j t y) ^ 2) K₂ ∧
      ∫ y in K₂, (ErrATerm A u i j t y) ^ 2 ≤ (4 * M_coef ^ 2) * C_r := by
    intro i j t ht
    obtain ⟨ht1_len, ht2_lt, ht1_mem, ht2_mem, ht1_step, ht2_step, ht_norm⟩ :=
      properSplits_spec L t ht
    have ht2_len : t.2.1.length ≤ r := Nat.le_of_lt_succ (lt_of_lt_of_le ht2_lt hlen)
    have ht1_ne : ∀ p ∈ t.1, p.2 ≠ 0 := fun p hp => hne p (ht1_mem p hp)
    have ht2_ne : ∀ p ∈ t.2.1, p.2 ≠ 0 := fun p hp => hne p (ht2_mem p hp)
    have ht2_δ : stepSum t.2.1 < δ_r := lt_of_le_of_lt ht2_step hstep_δr
    have hst2_0 : 0 ≤ stepSum t.2.1 := stepSum_nonneg t.2.1
    have hR_trans : R₂ + ‖t.2.2‖ ≤ R_hi := by
      linarith only [hR2_hi, ht_norm, hst2_0]
    have hRhi_step : R_hi + stepSum t.2.1 < 1 := by
      linarith only [hRhi_1, ht2_step]
    have hint_t2_Khi := integrableOn_diffList_C2 hu_cd t.2.1 R_hi hRhi_step
    have hyt_C2 : ∀ y ∈ K₂, ContDiffAt ℝ 2 (diffList t.2.1 u) (y + t.2.2) := by
      intro y hy
      have hy_le : ‖y‖ ≤ R₂ := by simpa [K₂, mem_closedBall_zero_iff] using hy
      have htri := norm_add_le y t.2.2
      exact contDiffAt_diffList t.2.1 hu_cd (y + t.2.2) (by linarith only [hy_le, htri, ht_norm, hR2_34])
    have hc_du : ContinuousOn (fun y => pderiv j (diffList t.2.1 u) (y + t.2.2)) K₂ := by
      intro y hy
      have h1 : ContDiffAt ℝ 0 (pderiv j (diffList t.2.1 u)) (y + t.2.2) :=
        ((hyt_C2 y hy).fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const
      exact ((contDiffAt_shift t.2.2 h1).continuousAt).continuousWithinAt
    have hc_ddu : ContinuousOn (fun y => pderiv i (pderiv j (diffList t.2.1 u)) (y + t.2.2)) K₂ := by
      intro y hy
      have h1 : ContDiffAt ℝ 1 (pderiv j (diffList t.2.1 u)) (y + t.2.2) :=
        ((hyt_C2 y hy).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
      have h2 : ContDiffAt ℝ 0 (pderiv i (pderiv j (diffList t.2.1 u))) (y + t.2.2) :=
        (h1.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const
      exact ((contDiffAt_shift t.2.2 h2).continuousAt).continuousWithinAt
    have hc_err : ContinuousOn (ErrATerm A u i j t) K₂ :=
      (((contDiff_diffList_global t.1 (pderiv_contDiff_top (hA_cd i j) i)).continuous.continuousOn.mul hc_du).add
       ((contDiff_diffList_global t.1 (hA_cd i j)).continuous.continuousOn.mul hc_ddu))
    have hint_err : IntegrableOn (fun y => (ErrATerm A u i j t y) ^ 2) K₂ :=
      (hc_err.pow 2).integrableOn_compact (isCompact_closedBall _ _)
    have hint_sh1 : IntegrableOn (fun y => (pderiv j (diffList t.2.1 u) (y + t.2.2)) ^ 2) K₂ :=
      (hc_du.pow 2).integrableOn_compact (isCompact_closedBall _ _)
    have hint_sh2 : IntegrableOn (fun y => (pderiv i (pderiv j (diffList t.2.1 u)) (y + t.2.2)) ^ 2) K₂ :=
      (hc_ddu.pow 2).integrableOn_compact (isCompact_closedBall _ _)
    refine ⟨hint_err, ?_⟩
    have hpt_err : ∀ y ∈ K₂, (ErrATerm A u i j t y) ^ 2 ≤
        2 * M_coef ^ 2 * (pderiv j (diffList t.2.1 u) (y + t.2.2)) ^ 2 +
        2 * M_coef ^ 2 * (pderiv i (pderiv j (diffList t.2.1 u)) (y + t.2.2)) ^ 2 := by
      intro y hy
      have hy_le : ‖y‖ ≤ R₂ := by simpa [K₂, mem_closedBall_zero_iff] using hy
      have hdA_le : |diffList t.1 (pderiv i (A i j)) y| ≤ M_coef :=
        hMdA_le i i j t.1 (ht1_len.trans hlen) ht1_ne y (by linarith only [hy_le, ht1_step, hR2_34])
      have hA_le : |diffList t.1 (A i j) y| ≤ M_coef :=
        hMA_le i j t.1 (ht1_len.trans hlen) ht1_ne y (by linarith only [hy_le, ht1_step, hR2_34])
      have hdA_sq : (diffList t.1 (pderiv i (A i j)) y) ^ 2 ≤ M_coef ^ 2 := by
        rw [← sq_abs (diffList t.1 (pderiv i (A i j)) y), ← sq_abs M_coef,
            abs_of_nonneg (le_trans zero_le_one hM_coef_ge1)]
        exact pow_le_pow_left₀ (abs_nonneg _) hdA_le 2
      have hA_sq : (diffList t.1 (A i j) y) ^ 2 ≤ M_coef ^ 2 := by
        rw [← sq_abs (diffList t.1 (A i j) y), ← sq_abs M_coef,
            abs_of_nonneg (le_trans zero_le_one hM_coef_ge1)]
        exact pow_le_pow_left₀ (abs_nonneg _) hA_le 2
      dsimp [ErrATerm]
      let X1 := diffList t.1 (pderiv i (A i j)) y * pderiv j (diffList t.2.1 u) (y + t.2.2)
      let X2 := diffList t.1 (A i j) y * pderiv i (pderiv j (diffList t.2.1 u)) (y + t.2.2)
      have h2sq : (X1 + X2) ^ 2 ≤ 2 * X1 ^ 2 + 2 * X2 ^ 2 := by
        have hsq := sq_nonneg (X1 - X2)
        have hid : 2 * X1 ^ 2 + 2 * X2 ^ 2 - (X1 + X2) ^ 2 = (X1 - X2) ^ 2 := by ring
        linarith only [hsq, hid]
      have hX1 : X1 ^ 2 ≤ M_coef ^ 2 * (pderiv j (diffList t.2.1 u) (y + t.2.2)) ^ 2 := by
        dsimp [X1]; rw [mul_pow]; exact mul_le_mul_of_nonneg_right hdA_sq (sq_nonneg _)
      have hX2 : X2 ^ 2 ≤ M_coef ^ 2 * (pderiv i (pderiv j (diffList t.2.1 u)) (y + t.2.2)) ^ 2 := by
        dsimp [X2]; rw [mul_pow]; exact mul_le_mul_of_nonneg_right hA_sq (sq_nonneg _)
      linarith only [h2sq, hX1, hX2]
    have hmaj_err_int : IntegrableOn (fun y =>
        2 * M_coef ^ 2 * (pderiv j (diffList t.2.1 u) (y + t.2.2)) ^ 2 +
        2 * M_coef ^ 2 * (pderiv i (pderiv j (diffList t.2.1 u)) (y + t.2.2)) ^ 2) K₂ :=
      (hint_sh1.const_mul _).add (hint_sh2.const_mul _)
    calc
      ∫ y in K₂, (ErrATerm A u i j t y) ^ 2
          ≤ ∫ y in K₂, (2 * M_coef ^ 2 * (pderiv j (diffList t.2.1 u) (y + t.2.2)) ^ 2 +
              2 * M_coef ^ 2 * (pderiv i (pderiv j (diffList t.2.1 u)) (y + t.2.2)) ^ 2) :=
            MeasureTheory.setIntegral_mono_on hint_err hmaj_err_int
              isClosed_closedBall.measurableSet hpt_err
      _ = 2 * M_coef ^ 2 * (∫ y in K₂, (pderiv j (diffList t.2.1 u) (y + t.2.2)) ^ 2) +
          2 * M_coef ^ 2 * (∫ y in K₂, (pderiv i (pderiv j (diffList t.2.1 u)) (y + t.2.2)) ^ 2) := by
            rw [MeasureTheory.integral_add (hint_sh1.const_mul _) (hint_sh2.const_mul _),
                MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      _ ≤ 2 * M_coef ^ 2 * (∫ z in K_hi, (pderiv j (diffList t.2.1 u) z) ^ 2) +
          2 * M_coef ^ 2 * (∫ z in K_hi, (pderiv i (pderiv j (diffList t.2.1 u)) z) ^ 2) :=
            add_le_add
              (mul_le_mul_of_nonneg_left
                (integral_sq_translate_ball_le t.2.2 hR_trans (hint_t2_Khi.2.1 j)) (by positivity))
              (mul_le_mul_of_nonneg_left
                (integral_sq_translate_ball_le t.2.2 hR_trans (hint_t2_Khi.2.2 i j)) (by positivity))
      _ ≤ (4 * M_coef ^ 2) * C_r := by
            have hIH_t := hIH t.2.1 ht2_len ht2_ne ht2_δ
            have h0 : 0 ≤ ∫ z in K_hi, (diffList t.2.1 u z) ^ 2 :=
              MeasureTheory.setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ => sq_nonneg _
            have hj_le : ∫ z in K_hi, (pderiv j (diffList t.2.1 u) z) ^ 2 ≤ C_r := by
              have hs1 : ∫ z in K_hi, (pderiv j (diffList t.2.1 u) z) ^ 2 ≤
                  ∑ a : Fin d, ∫ z in K_hi, (pderiv a (diffList t.2.1 u) z) ^ 2 :=
                Finset.single_le_sum
                  (f := fun a : Fin d => ∫ z in K_hi, (pderiv a (diffList t.2.1 u) z) ^ 2)
                  (fun a _ => MeasureTheory.setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ => sq_nonneg _)
                  (Finset.mem_univ j)
              have hs2 : 0 ≤ ∑ a : Fin d, ∑ b : Fin d,
                  ∫ z in K_hi, (pderiv a (pderiv b (diffList t.2.1 u)) z) ^ 2 :=
                Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
                  MeasureTheory.setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ => sq_nonneg _
              linarith only [hIH_t, h0, hs1, hs2]
            have hij_le : ∫ z in K_hi, (pderiv i (pderiv j (diffList t.2.1 u)) z) ^ 2 ≤ C_r := by
              have hs1 : 0 ≤ ∑ a : Fin d, ∫ z in K_hi, (pderiv a (diffList t.2.1 u) z) ^ 2 :=
                Finset.sum_nonneg fun a _ =>
                  MeasureTheory.setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ => sq_nonneg _
              have hs2 : ∫ z in K_hi, (pderiv i (pderiv j (diffList t.2.1 u)) z) ^ 2 ≤
                  ∑ a : Fin d, ∑ b : Fin d,
                    ∫ z in K_hi, (pderiv a (pderiv b (diffList t.2.1 u)) z) ^ 2 := by
                calc
                  _ ≤ ∑ b : Fin d, ∫ z in K_hi, (pderiv i (pderiv b (diffList t.2.1 u)) z) ^ 2 :=
                      Finset.single_le_sum
                        (f := fun b : Fin d => ∫ z in K_hi, (pderiv i (pderiv b (diffList t.2.1 u)) z) ^ 2)
                        (fun b _ => MeasureTheory.setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ => sq_nonneg _)
                        (Finset.mem_univ j)
                  _ ≤ ∑ a : Fin d, ∑ b : Fin d,
                        ∫ z in K_hi, (pderiv a (pderiv b (diffList t.2.1 u)) z) ^ 2 :=
                      Finset.single_le_sum
                        (f := fun a : Fin d => ∑ b : Fin d,
                          ∫ z in K_hi, (pderiv a (pderiv b (diffList t.2.1 u)) z) ^ 2)
                        (fun a _ => Finset.sum_nonneg fun b _ =>
                          MeasureTheory.setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ => sq_nonneg _)
                        (Finset.mem_univ i)
              linarith only [hIH_t, h0, hs1, hs2]
            have hb1 := mul_le_mul_of_nonneg_left hj_le (show 0 ≤ 2 * M_coef ^ 2 by positivity)
            have hb2 := mul_le_mul_of_nonneg_left hij_le (show 0 ≤ 2 * M_coef ^ 2 by positivity)
            have hsum : 2 * M_coef ^ 2 * C_r + 2 * M_coef ^ 2 * C_r = (4 * M_coef ^ 2) * C_r := by ring
            linarith only [hb1, hb2, hsum]
  have hsp_len : (properSplits L).length ≤ N_sp :=
    (properSplits_length_le L).trans (by
      have hmono : ∀ a b : ℕ, a ≤ b → splitsBound a ≤ splitsBound b := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | step _ ihs => simp [splitsBound]; omega
      exact hmono L.length (r + 1) hlen)
  have hlist_q := setIntegral_list_sum (K := K₂) (properSplits L)
    (fun t y => (diffList t.1 q y * diffList t.2.1 u (y + t.2.2)) ^ 2)
    (fun t ht => (hsplit_q_int t ht).1)
  have hlist_err : ∀ i j : Fin d,
      IntegrableOn (fun y => ((properSplits L).map fun t => (ErrATerm A u i j t y) ^ 2).sum) K₂ ∧
      (∫ y in K₂, ((properSplits L).map fun t => (ErrATerm A u i j t y) ^ 2).sum) =
        ((properSplits L).map fun t => ∫ y in K₂, (ErrATerm A u i j t y) ^ 2).sum :=
    fun i j => setIntegral_list_sum (K := K₂) (properSplits L)
      (fun t y => (ErrATerm A u i j t y) ^ 2) (fun t ht => (hsplit_ErrA_int i j t ht).1)
  have hmaj_K2_int : IntegrableOn (fun y =>
      4 * M_coef ^ 2 * (diffList L u y) ^ 2 +
      4 * ((2 : ℝ) ^ N_sp) * ((properSplits L).map fun t =>
        (diffList t.1 q y * diffList t.2.1 u (y + t.2.2)) ^ 2).sum +
      4 * ((d : ℝ) ^ 2) * ((2 : ℝ) ^ N_sp) * ∑ i : Fin d, ∑ j : Fin d,
        ((properSplits L).map fun t => (ErrATerm A u i j t y) ^ 2).sum) K₂ := by
    refine ((huL_int_K2.const_mul _).add (hlist_q.1.const_mul _)).add ?_
    exact (MeasureTheory.integrable_finsetSum _ fun i _ =>
      MeasureTheory.integrable_finsetSum _ fun j _ => (hlist_err i j).1).const_mul _
  have hpt_div_K2 : ∀ y ∈ K₂, (divOp A (diffList L u) y) ^ 2 ≤
      4 * M_coef ^ 2 * (diffList L u y) ^ 2 +
      4 * ((2 : ℝ) ^ N_sp) * ((properSplits L).map fun t =>
        (diffList t.1 q y * diffList t.2.1 u (y + t.2.2)) ^ 2).sum +
      4 * ((d : ℝ) ^ 2) * ((2 : ℝ) ^ N_sp) * ∑ i : Fin d, ∑ j : Fin d,
        ((properSplits L).map fun t => (ErrATerm A u i j t y) ^ 2).sum := by
    intro y hy
    rw [hdiv_uL_eq y hy]
    let A1 := q y * diffList L u y
    let A2 := ((properSplits L).map fun t => diffList t.1 q y * diffList t.2.1 u (y + t.2.2)).sum
    let A3 := ∑ i : Fin d, ∑ j : Fin d, ((properSplits L).map fun t => ErrATerm A u i j t y).sum
    have h4sq : (A1 + A2 - A3) ^ 2 ≤ 4 * A1 ^ 2 + 4 * A2 ^ 2 + 4 * A3 ^ 2 := by
      have hid : 4 * A1 ^ 2 + 4 * A2 ^ 2 + 4 * A3 ^ 2 - (A1 + A2 - A3) ^ 2 =
          (A1 - A2) ^ 2 + (A1 + A3) ^ 2 + (A2 + A3) ^ 2 + A1 ^ 2 + A2 ^ 2 + A3 ^ 2 := by ring
      have hnn : 0 ≤ (A1 - A2) ^ 2 + (A1 + A3) ^ 2 + (A2 + A3) ^ 2 + A1 ^ 2 + A2 ^ 2 + A3 ^ 2 := by positivity
      linarith only [hid, hnn]
    have hy_le : ‖y‖ ≤ R₂ := by simpa [K₂, mem_closedBall_zero_iff] using hy
    have hq_le : |q y| ≤ M_coef :=
      hMq_le [] (Nat.zero_le _) (by simp) y
        (by simp only [stepSum, add_zero]; linarith only [hy_le, hR2_34, stepSum_nonneg L])
    have hA1 : A1 ^ 2 ≤ M_coef ^ 2 * (diffList L u y) ^ 2 := by
      dsimp [A1]; rw [mul_pow]
      have hq_sq : (q y) ^ 2 ≤ M_coef ^ 2 := by
        rw [← sq_abs (q y), ← sq_abs M_coef, abs_of_nonneg (le_trans zero_le_one hM_coef_ge1)]
        exact pow_le_pow_left₀ (abs_nonneg _) hq_le 2
      exact mul_le_mul_of_nonneg_right hq_sq (sq_nonneg _)
    have hpow_mono : ((2 : ℝ) ^ (properSplits L).length) ≤ (2 : ℝ) ^ N_sp :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hsp_len
    have hA2 : A2 ^ 2 ≤ ((2 : ℝ) ^ N_sp) *
        ((properSplits L).map fun t => (diffList t.1 q y * diffList t.2.1 u (y + t.2.2)) ^ 2).sum := by
      refine (sq_list_sum_le (properSplits L) _).trans ?_
      refine mul_le_mul_of_nonneg_right hpow_mono ?_
      clear h4sq
      induction (properSplits L) with
      | nil => simp
      | cons s ss ihs => simp; linarith only [ihs, sq_nonneg (diffList s.1 q y * diffList s.2.1 u (y + s.2.2))]
    have hA3 : A3 ^ 2 ≤ ((d : ℝ) ^ 2) * ((2 : ℝ) ^ N_sp) *
        ∑ i : Fin d, ∑ j : Fin d, ((properSplits L).map fun t => (ErrATerm A u i j t y) ^ 2).sum := by
      have hc1 : A3 ^ 2 ≤ (d : ℝ) * ∑ i : Fin d,
          (∑ j : Fin d, ((properSplits L).map fun t => ErrATerm A u i j t y).sum) ^ 2 := by
        simpa [A3] using sq_sum_le_card_mul_sum_sq Finset.univ
          (fun i : Fin d => ∑ j : Fin d, ((properSplits L).map fun t => ErrATerm A u i j t y).sum)
      have hc2 : ∀ i : Fin d,
          (∑ j : Fin d, ((properSplits L).map fun t => ErrATerm A u i j t y).sum) ^ 2 ≤
          (d : ℝ) * ((2 : ℝ) ^ N_sp) *
            ∑ j : Fin d, ((properSplits L).map fun t => (ErrATerm A u i j t y) ^ 2).sum := by
        intro i
        have hs1 : (∑ j : Fin d, ((properSplits L).map fun t => ErrATerm A u i j t y).sum) ^ 2 ≤
            (d : ℝ) * ∑ j : Fin d, (((properSplits L).map fun t => ErrATerm A u i j t y).sum) ^ 2 := by
          simpa using sq_sum_le_card_mul_sum_sq Finset.univ
            (fun j : Fin d => ((properSplits L).map fun t => ErrATerm A u i j t y).sum)
        have hs2 : ∑ j : Fin d, (((properSplits L).map fun t => ErrATerm A u i j t y).sum) ^ 2 ≤
            ((2 : ℝ) ^ N_sp) * ∑ j : Fin d, ((properSplits L).map fun t => (ErrATerm A u i j t y) ^ 2).sum := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => (sq_list_sum_le (properSplits L) _).trans ?_
          refine mul_le_mul_of_nonneg_right hpow_mono ?_
          induction (properSplits L) with
          | nil => simp
          | cons s ss ihs => simp; linarith only [ihs, sq_nonneg (ErrATerm A u i j s y)]
        have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        calc
          _ ≤ (d : ℝ) * ∑ j : Fin d, (((properSplits L).map fun t => ErrATerm A u i j t y).sum) ^ 2 := hs1
          _ ≤ (d : ℝ) * (((2 : ℝ) ^ N_sp) * ∑ j : Fin d,
                ((properSplits L).map fun t => (ErrATerm A u i j t y) ^ 2).sum) :=
              mul_le_mul_of_nonneg_left hs2 hd0
          _ = (d : ℝ) * ((2 : ℝ) ^ N_sp) *
                ∑ j : Fin d, ((properSplits L).map fun t => (ErrATerm A u i j t y) ^ 2).sum := by ring
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      calc
        A3 ^ 2 ≤ (d : ℝ) * ∑ i : Fin d,
            ((d : ℝ) * ((2 : ℝ) ^ N_sp) *
              ∑ j : Fin d, ((properSplits L).map fun t => (ErrATerm A u i j t y) ^ 2).sum) :=
            hc1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hc2 i) hd0)
        _ = ((d : ℝ) ^ 2) * ((2 : ℝ) ^ N_sp) *
            ∑ i : Fin d, ∑ j : Fin d, ((properSplits L).map fun t => (ErrATerm A u i j t y) ^ 2).sum := by
            simp_rw [← Finset.mul_sum]
            ring
    linarith only [h4sq, hA1, hA2, hA3]
  calc
    ∫ y in K₂, (divOp A (diffList L u) y) ^ 2
        ≤ ∫ y in K₂, (4 * M_coef ^ 2 * (diffList L u y) ^ 2 +
            4 * ((2 : ℝ) ^ N_sp) * ((properSplits L).map fun t =>
              (diffList t.1 q y * diffList t.2.1 u (y + t.2.2)) ^ 2).sum +
            4 * ((d : ℝ) ^ 2) * ((2 : ℝ) ^ N_sp) * ∑ i : Fin d, ∑ j : Fin d,
              ((properSplits L).map fun t => (ErrATerm A u i j t y) ^ 2).sum) :=
          MeasureTheory.setIntegral_mono_on hdiv_int_K2 hmaj_K2_int
            isClosed_closedBall.measurableSet hpt_div_K2
    _ ≤ 4 * M_coef ^ 2 * C_r +
        4 * ((2 : ℝ) ^ N_sp) * (N_sp : ℝ) * M_coef ^ 2 * C_r +
        4 * ((d : ℝ) ^ 4) * ((2 : ℝ) ^ N_sp) * (N_sp : ℝ) * (4 * M_coef ^ 2) * C_r := by
          have h12_int : IntegrableOn (fun y =>
              4 * M_coef ^ 2 * (diffList L u y) ^ 2 +
              4 * ((2 : ℝ) ^ N_sp) * ((properSplits L).map fun t =>
                (diffList t.1 q y * diffList t.2.1 u (y + t.2.2)) ^ 2).sum) K₂ :=
            (huL_int_K2.const_mul _).add (hlist_q.1.const_mul _)
          have h3_int : IntegrableOn (fun y =>
              4 * ((d : ℝ) ^ 2) * ((2 : ℝ) ^ N_sp) * ∑ i : Fin d, ∑ j : Fin d,
                ((properSplits L).map fun t => (ErrATerm A u i j t y) ^ 2).sum) K₂ :=
            (MeasureTheory.integrable_finsetSum _ fun i _ =>
              MeasureTheory.integrable_finsetSum _ fun j _ => (hlist_err i j).1).const_mul _
          rw [MeasureTheory.integral_add h12_int h3_int,
              MeasureTheory.integral_add (huL_int_K2.const_mul _) (hlist_q.1.const_mul _),
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
              MeasureTheory.integral_const_mul, hlist_q.2]
          rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ =>
                MeasureTheory.integrable_finsetSum Finset.univ fun j _ => (hlist_err i j).1]
          have h1 : 4 * M_coef ^ 2 * (∫ y in K₂, (diffList L u y) ^ 2) ≤ 4 * M_coef ^ 2 * C_r :=
            mul_le_mul_of_nonneg_left huL_L2_K2 (by positivity)
          have hlen_le_Nsp : ((properSplits L).length : ℝ) ≤ (N_sp : ℝ) := by exact_mod_cast hsp_len
          have h2_list : ((properSplits L).map fun t =>
              ∫ y in K₂, (diffList t.1 q y * diffList t.2.1 u (y + t.2.2)) ^ 2).sum ≤
              (N_sp : ℝ) * (M_coef ^ 2 * C_r) := by
            refine (list_sum_le_length_mul (by positivity) (properSplits L) _
              (fun t ht => (hsplit_q_int t ht).2)).trans ?_
            exact mul_le_mul_of_nonneg_right hlen_le_Nsp (by positivity)
          have h2 : 4 * ((2 : ℝ) ^ N_sp) * ((properSplits L).map fun t =>
              ∫ y in K₂, (diffList t.1 q y * diffList t.2.1 u (y + t.2.2)) ^ 2).sum ≤
              4 * ((2 : ℝ) ^ N_sp) * (N_sp : ℝ) * M_coef ^ 2 * C_r := by
            have hm := mul_le_mul_of_nonneg_left h2_list (show 0 ≤ 4 * ((2 : ℝ) ^ N_sp) by positivity)
            have hr : 4 * ((2 : ℝ) ^ N_sp) * ((N_sp : ℝ) * (M_coef ^ 2 * C_r)) =
                4 * ((2 : ℝ) ^ N_sp) * (N_sp : ℝ) * M_coef ^ 2 * C_r := by ring
            linarith only [hm, hr]
          have h3_ij : ∀ i j : Fin d,
              ∫ y in K₂, ((properSplits L).map fun t => (ErrATerm A u i j t y) ^ 2).sum ≤
              (N_sp : ℝ) * ((4 * M_coef ^ 2) * C_r) := by
            intro i j
            rw [(hlist_err i j).2]
            refine (list_sum_le_length_mul (by positivity) (properSplits L) _
              (fun t ht => (hsplit_ErrA_int i j t ht).2)).trans ?_
            exact mul_le_mul_of_nonneg_right hlen_le_Nsp (by positivity)
          have h3_sum : (∑ i : Fin d, ∫ y in K₂, ∑ j : Fin d,
              ((properSplits L).map fun t => (ErrATerm A u i j t y) ^ 2).sum) ≤
              ((d : ℝ) ^ 2) * ((N_sp : ℝ) * ((4 * M_coef ^ 2) * C_r)) := by
            calc
              _ = ∑ i : Fin d, ∑ j : Fin d,
                    ∫ y in K₂, ((properSplits L).map fun t => (ErrATerm A u i j t y) ^ 2).sum := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  exact MeasureTheory.integral_finsetSum Finset.univ fun j _ => (hlist_err i j).1
              _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (N_sp : ℝ) * ((4 * M_coef ^ 2) * C_r) :=
                  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h3_ij i j
              _ = ((d : ℝ) ^ 2) * ((N_sp : ℝ) * ((4 * M_coef ^ 2) * C_r)) := by
                  simp [Finset.sum_const, nsmul_eq_mul]; ring
          have h3 : 4 * ((d : ℝ) ^ 2) * ((2 : ℝ) ^ N_sp) *
              (∑ i : Fin d, ∫ y in K₂, ∑ j : Fin d,
                ((properSplits L).map fun t => (ErrATerm A u i j t y) ^ 2).sum) ≤
              4 * ((d : ℝ) ^ 4) * ((2 : ℝ) ^ N_sp) * (N_sp : ℝ) * (4 * M_coef ^ 2) * C_r := by
            have hm := mul_le_mul_of_nonneg_left h3_sum
              (show 0 ≤ 4 * ((d : ℝ) ^ 2) * ((2 : ℝ) ^ N_sp) by positivity)
            calc
              4 * ((d : ℝ) ^ 2) * ((2 : ℝ) ^ N_sp) *
                  (∑ i : Fin d, ∫ y in K₂, ∑ j : Fin d,
                    ((properSplits L).map fun t => (ErrATerm A u i j t y) ^ 2).sum)
                  ≤ 4 * ((d : ℝ) ^ 2) * ((2 : ℝ) ^ N_sp) *
                      (((d : ℝ) ^ 2) * ((N_sp : ℝ) * ((4 * M_coef ^ 2) * C_r))) := hm
              _ = 4 * ((d : ℝ) ^ 4) * ((2 : ℝ) ^ N_sp) * (N_sp : ℝ) * (4 * M_coef ^ 2) * C_r := by
                  ring
          linarith only [h1, h2, h3]

lemma cutoff_H2_step_estimate {d : ℕ}
    (A : Fin d → Fin d → Coordinates d → ℝ)
    (hA_cd : ∀ i j, ContDiff ℝ ∞ (A i j))
    (hA_symm : ∀ i j y, A i j y = A j i y)
    {C_ell : ℝ} (hCell_pos : 0 < C_ell)
    (hH2_est : ∀ w : Coordinates d → ℝ, ContDiff ℝ 2 w →
      tsupport w ⊆ Metric.ball (0 : Coordinates d) (3 / 4) →
      (∫ y, (w y) ^ 2) + (∑ i : Fin d, ∫ y, (pderiv i w y) ^ 2) +
        (∑ i : Fin d, ∑ k : Fin d, ∫ y, (pderiv i (pderiv k w) y) ^ 2) ≤
      C_ell * ((∫ y, (divOp A w y) ^ 2) + (∫ y, (w y) ^ 2)))
    {R_lo R₁ R₂ R₃ M_coef M_η C_r C_div_K2 : ℝ}
    (hCr_pos : 0 < C_r)
    (hR_lo1 : R_lo < R₁) (hR12 : R₁ < R₂) (hR23 : R₂ < R₃) (hR1_34 : R₁ < 3 / 4)
    (_hM_coef_ge1 : 1 ≤ M_coef) (hMη_ge1 : 1 ≤ M_η)
    (hA_le_K2 : ∀ (i j : Fin d), ∀ y ∈ Metric.closedBall (0 : Coordinates d) R₂, |A i j y| ≤ M_coef)
    (η : Coordinates d → ℝ) (hη_cd : ContDiff ℝ ∞ η)
    (hη_one : ∀ z ∈ Metric.ball (0 : Coordinates d) ((R_lo + R₁) / 2), η z = 1)
    (hη_zero_geR1 : ∀ y : Coordinates d, R₁ ≤ ‖y‖ → η y = 0)
    (hη_bounds : ∀ y ∈ Metric.closedBall (0 : Coordinates d) R₂,
      |η y| ≤ M_η ∧ |divOp A η y| ≤ M_η ∧ ∀ i : Fin d, |pderiv i η y| ≤ M_η)
    (u_L : Coordinates d → ℝ)
    (huL_C2_ball : ∀ z ∈ Metric.ball (0 : Coordinates d) R₃, ContDiffAt ℝ 2 u_L z)
    (huL_int_K2 : IntegrableOn (fun y => (u_L y) ^ 2) (Metric.closedBall (0 : Coordinates d) R₂))
    (hduL_int_K2 : ∀ j : Fin d, IntegrableOn (fun y => (pderiv j u_L y) ^ 2)
      (Metric.closedBall (0 : Coordinates d) R₂))
    (huL_L2_K2 : ∫ y in Metric.closedBall (0 : Coordinates d) R₂, (u_L y) ^ 2 ≤ C_r)
    (hduL_L2_K2 : ∀ j : Fin d, ∫ y in Metric.closedBall (0 : Coordinates d) R₂, (pderiv j u_L y) ^ 2 ≤ C_r)
    (hdiv_uL_L2_K2 : ∫ y in Metric.closedBall (0 : Coordinates d) R₂, (divOp A u_L y) ^ 2 ≤ C_div_K2) :
    (∫ y in Metric.closedBall (0 : Coordinates d) R_lo, (u_L y) ^ 2) +
    (∑ i : Fin d, ∫ y in Metric.closedBall (0 : Coordinates d) R_lo, (pderiv i u_L y) ^ 2) +
    (∑ i : Fin d, ∑ k : Fin d, ∫ y in Metric.closedBall (0 : Coordinates d) R_lo,
      (pderiv i (pderiv k u_L) y) ^ 2) ≤
    C_r + C_ell * ((3 * M_η ^ 2 * C_div_K2 +
      3 * (4 * (d : ℝ) ^ 4 * M_coef ^ 2 * M_η ^ 2) * C_r +
      3 * M_η ^ 2 * C_r) + M_η ^ 2 * C_r) := by
  let K₂ : Set (Coordinates d) := Metric.closedBall (0 : Coordinates d) R₂
  let K_lo : Set (Coordinates d) := Metric.closedBall (0 : Coordinates d) R_lo
  let divη : Coordinates d → ℝ := divOp A η
  let C_div_w : ℝ :=
    3 * M_η ^ 2 * C_div_K2 +
    3 * (4 * (d : ℝ) ^ 4 * M_coef ^ 2 * M_η ^ 2) * C_r +
    3 * M_η ^ 2 * C_r
  let w : Coordinates d → ℝ := fun y => if ‖y‖ < R₂ then η y * u_L y else 0
  have hw_eq_all : ∀ y, w y = η y * u_L y := by
    intro y
    by_cases hlt : ‖y‖ < R₂
    · simp only [w, hlt, ↓reduceIte]
    · have hR1 : R₁ ≤ ‖y‖ := by linarith only [hlt, hR12]
      simp only [w, hlt, ↓reduceIte, hη_zero_geR1 y hR1, zero_mul]
  have hw_cd : ContDiff ℝ 2 w := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : ‖y‖ < R₂
    · have hev : w =ᶠ[𝓝 y] fun z => η z * u_L z := Eventually.of_forall hw_eq_all
      have hy3 : y ∈ Metric.ball (0 : Coordinates d) R₃ := by
        rw [mem_ball_zero_iff]; linarith only [hy, hR23]
      exact ((hη_cd.contDiffAt.of_le two_le_smooth_top).mul
        (huL_C2_ball y hy3)).congr_of_eventuallyEq hev
    · have hgt : R₁ < ‖y‖ := by linarith only [hy, hR12]
      have hopen : IsOpen {z : Coordinates d | R₁ < ‖z‖} :=
        isOpen_lt continuous_const continuous_norm
      have hev : w =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hgt] with z hz
        rw [hw_eq_all, hη_zero_geR1 z (le_of_lt hz), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hw_tsupp_R1 : tsupport w ⊆ Metric.closedBall (0 : Coordinates d) R₁ := by
    refine closure_minimal ?_ (isCompact_closedBall _ _).isClosed
    intro y hy
    rw [mem_closedBall_zero_iff]
    by_contra hgt
    exact hy (by rw [hw_eq_all, hη_zero_geR1 y (by linarith only [hgt]), zero_mul])
  have hw_tsupp_34 : tsupport w ⊆ Metric.ball (0 : Coordinates d) (3 / 4) :=
    hw_tsupp_R1.trans (Metric.closedBall_subset_ball hR1_34)
  have hw_zero_off_K2 : ∀ y, y ∉ K₂ → w y = 0 ∧ divOp A w y = 0 := by
    intro y hy
    have hnot_tsupp : y ∉ tsupport w := by
      intro hm
      have h1 : y ∈ Metric.closedBall (0 : Coordinates d) R₁ := hw_tsupp_R1 hm
      exact hy (Metric.closedBall_subset_closedBall hR12.le h1)
    refine ⟨apply_eq_zero_of_notMem_tsupport hnot_tsupp, ?_⟩
    rw [divOp_expand_C2 A hA_cd hw_cd.contDiffAt]
    have hd0 : ∀ j, pderiv j w y = 0 := fun j =>
      apply_eq_zero_of_notMem_tsupport (fun hm => hnot_tsupp (tsupport_pderiv_subset w j hm))
    have hdd0 : ∀ i j, pderiv i (pderiv j w) y = 0 := fun i j =>
      apply_eq_zero_of_notMem_tsupport
        (fun hm => hnot_tsupp (tsupport_pderiv_subset w j (tsupport_pderiv_subset (pderiv j w) i hm)))
    simp [hd0, hdd0]
  have hw_L2 : ∫ y, (w y) ^ 2 ≤ M_η ^ 2 * C_r := by
    have heq : ∫ y, (w y) ^ 2 = ∫ y in K₂, (w y) ^ 2 := by
      symm
      exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        fun y hy => by simp [(hw_zero_off_K2 y hy).1]
    rw [heq]
    have hw_int_K2 : IntegrableOn (fun y => (w y) ^ 2) K₂ :=
      (hw_cd.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    calc
      ∫ y in K₂, (w y) ^ 2 ≤ ∫ y in K₂, M_η ^ 2 * (u_L y) ^ 2 := by
          refine MeasureTheory.setIntegral_mono_on hw_int_K2 (huL_int_K2.const_mul _)
            isClosed_closedBall.measurableSet fun y hy => ?_
          rw [hw_eq_all y, mul_pow]
          have hη_sq : (η y) ^ 2 ≤ M_η ^ 2 := by
            rw [← sq_abs (η y), ← sq_abs M_η, abs_of_nonneg (le_trans zero_le_one hMη_ge1)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hη_bounds y hy).1 2
          exact mul_le_mul_of_nonneg_right hη_sq (sq_nonneg _)
      _ = M_η ^ 2 * ∫ y in K₂, (u_L y) ^ 2 := MeasureTheory.integral_const_mul _ _
      _ ≤ M_η ^ 2 * C_r := mul_le_mul_of_nonneg_left huL_L2_K2 (sq_nonneg _)
  have hdiv_w_eq_K2 : ∀ y ∈ K₂,
      divOp A w y =
      η y * divOp A u_L y +
      (∑ i : Fin d, ∑ j : Fin d, 2 * A i j y * pderiv i η y * pderiv j u_L y) +
      divη y * u_L y := by
    intro y hy
    have hy3 : y ∈ Metric.ball (0 : Coordinates d) R₃ := by
      rw [mem_ball_zero_iff]
      have hyl : ‖y‖ ≤ R₂ := by simpa [K₂, mem_closedBall_zero_iff] using hy
      linarith only [hyl, hR23]
    have hball3 : Metric.ball (0 : Coordinates d) R₃ ∈ 𝓝 y :=
      Metric.isOpen_ball.mem_nhds hy3
    have hdw_ev : ∀ j : Fin d, pderiv j w =ᶠ[𝓝 y]
        fun z => η z * pderiv j u_L z + pderiv j η z * u_L z := by
      intro j
      filter_upwards [hball3] with z hz
      have hev_z : w =ᶠ[𝓝 z] fun x => η x * u_L x := Eventually.of_forall hw_eq_all
      rw [pderiv_congr_nhds hev_z j]
      exact pderiv_mul (hη_cd.differentiable (by simp) z)
        ((huL_C2_ball z hz).differentiableAt two_ne_zero) j
    have hddw_y : ∀ i j : Fin d, pderiv i (pderiv j w) y =
        η y * pderiv i (pderiv j u_L) y +
        pderiv i η y * pderiv j u_L y +
        pderiv j η y * pderiv i u_L y +
        pderiv i (pderiv j η) y * u_L y := by
      intro i j
      rw [pderiv_congr_nhds (hdw_ev j) i]
      have hd_η : DifferentiableAt ℝ η y := hη_cd.differentiable (by simp) y
      have hd_djη : DifferentiableAt ℝ (pderiv j η) y :=
        (pderiv_contDiff_top hη_cd j).differentiable (by simp) y
      have hd_uL : DifferentiableAt ℝ u_L y := (huL_C2_ball y hy3).differentiableAt two_ne_zero
      have hd_djuL : DifferentiableAt ℝ (pderiv j u_L) y :=
        (((huL_C2_ball y hy3).fderiv_right (m := 1) (by norm_num)).clm_apply
          contDiffAt_const).differentiableAt one_ne_zero
      have hm1 : DifferentiableAt ℝ (fun z => η z * pderiv j u_L z) y := hd_η.mul hd_djuL
      have hm2 : DifferentiableAt ℝ (fun z => pderiv j η z * u_L z) y := hd_djη.mul hd_uL
      rw [pderiv_add hm1 hm2 i, pderiv_mul hd_η hd_djuL i, pderiv_mul hd_djη hd_uL i]
      ring
    have hdw_y : ∀ j : Fin d, pderiv j w y = η y * pderiv j u_L y + pderiv j η y * u_L y :=
      fun j => (hdw_ev j).self_of_nhds
    rw [divOp_expand_C2 A hA_cd hw_cd.contDiffAt,
        divOp_expand_C2 A hA_cd (huL_C2_ball y hy3)]
    have hdivη_exp : divη y =
        (∑ i : Fin d, ∑ j : Fin d, A i j y * pderiv i (pderiv j η) y) +
        (∑ i : Fin d, ∑ j : Fin d, pderiv i (A i j) y * pderiv j η y) :=
      divOp_expand_C2 A hA_cd (hη_cd.contDiffAt.of_le two_le_smooth_top)
    rw [hdivη_exp]
    simp_rw [hddw_y, hdw_y]
    have hsymm_cross :
        (∑ i : Fin d, ∑ j : Fin d, A i j y * (pderiv j η y * pderiv i u_L y)) =
        (∑ i : Fin d, ∑ j : Fin d, A i j y * (pderiv i η y * pderiv j u_L y)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hA_symm i j y]
    simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    have hs1 : (∑ i : Fin d, ∑ j : Fin d, A i j y * (η y * pderiv i (pderiv j u_L) y)) =
        ∑ i : Fin d, ∑ j : Fin d, η y * (A i j y * pderiv i (pderiv j u_L) y) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hs2 : (∑ i : Fin d, ∑ j : Fin d, pderiv i (A i j) y * (η y * pderiv j u_L y)) =
        ∑ i : Fin d, ∑ j : Fin d, η y * (pderiv i (A i j) y * pderiv j u_L y) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hs3 : (∑ i : Fin d, ∑ j : Fin d, A i j y * (pderiv i η y * pderiv j u_L y)) +
        (∑ i : Fin d, ∑ j : Fin d, A i j y * (pderiv i η y * pderiv j u_L y)) =
        ∑ i : Fin d, ∑ j : Fin d, 2 * A i j y * pderiv i η y * pderiv j u_L y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hs4 : (∑ i : Fin d, ∑ j : Fin d, A i j y * (pderiv i (pderiv j η) y * u_L y)) =
        ∑ i : Fin d, ∑ j : Fin d, A i j y * pderiv i (pderiv j η) y * u_L y :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hs5 : (∑ i : Fin d, ∑ j : Fin d, pderiv i (A i j) y * (pderiv j η y * u_L y)) =
        ∑ i : Fin d, ∑ j : Fin d, pderiv i (A i j) y * pderiv j η y * u_L y :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    linarith only [hsymm_cross, hs1, hs2, hs3, hs4, hs5]
  have hdiv_w_L2 : ∫ y, (divOp A w y) ^ 2 ≤ C_div_w := by
    have heq : ∫ y, (divOp A w y) ^ 2 = ∫ y in K₂, (divOp A w y) ^ 2 := by
      symm
      exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        fun y hy => by simp [(hw_zero_off_K2 y hy).2]
    rw [heq]
    have hdivw_cont : Continuous (divOp A w) := by
      have hexp_all : divOp A w = fun y =>
          (∑ i : Fin d, ∑ j : Fin d, A i j y * pderiv i (pderiv j w) y) +
          (∑ i : Fin d, ∑ j : Fin d, pderiv i (A i j) y * pderiv j w y) :=
        funext fun y => divOp_expand_C2 A hA_cd hw_cd.contDiffAt
      rw [hexp_all]
      have hdw1 : ∀ j, ContDiff ℝ 1 (pderiv j w) :=
        fun j => (hw_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
      have hddw0 : ∀ i j, Continuous (pderiv i (pderiv j w)) :=
        fun i j => (((hdw1 j).fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
      exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        (hA_cd i j).continuous.mul (hddw0 i j)).add
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          (pderiv_contDiff_top (hA_cd i j) i).continuous.mul (hdw1 j).continuous)
    have hdivw_int_K2 : IntegrableOn (fun y => (divOp A w y) ^ 2) K₂ :=
      (hdivw_cont.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hdiv_uL_int_K2 : IntegrableOn (fun y => (divOp A u_L y) ^ 2) K₂ := by
      have hc : ContinuousOn (divOp A u_L) K₂ := by
        intro y hy
        have hy_ball : y ∈ Metric.ball (0 : Coordinates d) R₃ := by
          rw [mem_ball_zero_iff]
          have hyl : ‖y‖ ≤ R₂ := by simpa [K₂, mem_closedBall_zero_iff] using hy
          linarith only [hyl, hR23]
        have hexp : divOp A u_L =ᶠ[𝓝 y] fun z =>
            (∑ i : Fin d, ∑ j : Fin d, A i j z * pderiv i (pderiv j u_L) z) +
            (∑ i : Fin d, ∑ j : Fin d, pderiv i (A i j) z * pderiv j u_L z) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hy_ball] with z hz
          exact divOp_expand_C2 A hA_cd (huL_C2_ball z hz)
        have hc2 : ContDiffAt ℝ 0 (fun z =>
            (∑ i : Fin d, ∑ j : Fin d, A i j z * pderiv i (pderiv j u_L) z) +
            (∑ i : Fin d, ∑ j : Fin d, pderiv i (A i j) z * pderiv j u_L z)) y := by
          refine (ContDiffAt.sum (𝕜 := ℝ) (n := 0) fun i _ =>
            ContDiffAt.sum (𝕜 := ℝ) (n := 0) fun j _ => ?_).add
            (ContDiffAt.sum (𝕜 := ℝ) (n := 0) fun i _ =>
            ContDiffAt.sum (𝕜 := ℝ) (n := 0) fun j _ => ?_)
          · have h1 : ContDiffAt ℝ 1 (pderiv j u_L) y :=
              ((huL_C2_ball y hy_ball).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
            exact ((hA_cd i j).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).mul
              ((h1.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const)
          · exact ((pderiv_contDiff_top (hA_cd i j) i).contDiffAt.of_le
              (WithTop.coe_le_coe.mpr le_top)).mul
              (((huL_C2_ball y hy_ball).fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const)
        exact (hc2.continuousAt.congr hexp.symm).continuousWithinAt
      exact (hc.pow 2).integrableOn_compact (isCompact_closedBall _ _)
    have hmaj_w_int : IntegrableOn (fun y =>
        3 * M_η ^ 2 * (divOp A u_L y) ^ 2 +
        3 * (4 * (d : ℝ) ^ 3 * M_coef ^ 2 * M_η ^ 2) * (∑ j : Fin d, (pderiv j u_L y) ^ 2) +
        3 * M_η ^ 2 * (u_L y) ^ 2) K₂ :=
      ((hdiv_uL_int_K2.const_mul _).add
        ((MeasureTheory.integrable_finsetSum _ fun j _ => hduL_int_K2 j).const_mul _)).add
        (huL_int_K2.const_mul _)
    have hpt_w : ∀ y ∈ K₂, (divOp A w y) ^ 2 ≤
        3 * M_η ^ 2 * (divOp A u_L y) ^ 2 +
        3 * (4 * (d : ℝ) ^ 3 * M_coef ^ 2 * M_η ^ 2) * (∑ j : Fin d, (pderiv j u_L y) ^ 2) +
        3 * M_η ^ 2 * (u_L y) ^ 2 := by
      intro y hy
      rw [hdiv_w_eq_K2 y hy]
      let B1 := η y * divOp A u_L y
      let B2 := ∑ i : Fin d, ∑ j : Fin d, 2 * A i j y * pderiv i η y * pderiv j u_L y
      let B3 := divη y * u_L y
      have h3sq : (B1 + B2 + B3) ^ 2 ≤ 3 * B1 ^ 2 + 3 * B2 ^ 2 + 3 * B3 ^ 2 := by
        have hid : 3 * B1 ^ 2 + 3 * B2 ^ 2 + 3 * B3 ^ 2 - (B1 + B2 + B3) ^ 2 =
            (B1 - B2) ^ 2 + (B1 - B3) ^ 2 + (B2 - B3) ^ 2 := by ring
        have hnn : 0 ≤ (B1 - B2) ^ 2 + (B1 - B3) ^ 2 + (B2 - B3) ^ 2 := by positivity
        linarith only [hid, hnn]
      have hηb := hη_bounds y hy
      have hB1 : B1 ^ 2 ≤ M_η ^ 2 * (divOp A u_L y) ^ 2 := by
        dsimp [B1]; rw [mul_pow]
        have : (η y) ^ 2 ≤ M_η ^ 2 := by
          rw [← sq_abs (η y), ← sq_abs M_η, abs_of_nonneg (le_trans zero_le_one hMη_ge1)]
          exact pow_le_pow_left₀ (abs_nonneg _) hηb.1 2
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      have hB3 : B3 ^ 2 ≤ M_η ^ 2 * (u_L y) ^ 2 := by
        dsimp [B3]; rw [mul_pow]
        have : (divη y) ^ 2 ≤ M_η ^ 2 := by
          rw [← sq_abs (divη y), ← sq_abs M_η, abs_of_nonneg (le_trans zero_le_one hMη_ge1)]
          exact pow_le_pow_left₀ (abs_nonneg _) hηb.2.1 2
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      have hB2 : B2 ^ 2 ≤ (4 * (d : ℝ) ^ 3 * M_coef ^ 2 * M_η ^ 2) *
          ∑ j : Fin d, (pderiv j u_L y) ^ 2 := by
        have hc1 : B2 ^ 2 ≤ (d : ℝ) * ∑ i : Fin d,
            (∑ j : Fin d, 2 * A i j y * pderiv i η y * pderiv j u_L y) ^ 2 := by
          simpa [B2] using sq_sum_le_card_mul_sum_sq Finset.univ
            (fun i : Fin d => ∑ j : Fin d, 2 * A i j y * pderiv i η y * pderiv j u_L y)
        have hc2 : ∀ i : Fin d,
            (∑ j : Fin d, 2 * A i j y * pderiv i η y * pderiv j u_L y) ^ 2 ≤
            (4 * (d : ℝ) * M_coef ^ 2 * M_η ^ 2) * ∑ j : Fin d, (pderiv j u_L y) ^ 2 := by
          intro i
          have hs1 : (∑ j : Fin d, 2 * A i j y * pderiv i η y * pderiv j u_L y) ^ 2 ≤
              (d : ℝ) * ∑ j : Fin d, (2 * A i j y * pderiv i η y * pderiv j u_L y) ^ 2 := by
            simpa using sq_sum_le_card_mul_sum_sq Finset.univ
              (fun j : Fin d => 2 * A i j y * pderiv i η y * pderiv j u_L y)
          have hs2 : ∑ j : Fin d, (2 * A i j y * pderiv i η y * pderiv j u_L y) ^ 2 ≤
              (4 * M_coef ^ 2 * M_η ^ 2) * ∑ j : Fin d, (pderiv j u_L y) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ => ?_
            have hA_le : |A i j y| ≤ M_coef := hA_le_K2 i j y hy
            have hprod_le : |2 * A i j y * pderiv i η y| ≤ 2 * M_coef * M_η := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
              have hm1 : 2 * |A i j y| ≤ 2 * M_coef := by linarith only [hA_le]
              exact mul_le_mul hm1 (hηb.2.2 i) (abs_nonneg _) (by positivity)
            have hprod_sq : (2 * A i j y * pderiv i η y) ^ 2 ≤ 4 * M_coef ^ 2 * M_η ^ 2 := by
              have h1 : |2 * A i j y * pderiv i η y| ^ 2 ≤ (2 * M_coef * M_η) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hprod_le 2
              rw [sq_abs] at h1
              have hr : (2 * M_coef * M_η) ^ 2 = 4 * M_coef ^ 2 * M_η ^ 2 := by ring
              linarith only [h1, hr]
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right hprod_sq (sq_nonneg _)
          have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          calc
            _ ≤ (d : ℝ) * ∑ j : Fin d, (2 * A i j y * pderiv i η y * pderiv j u_L y) ^ 2 := hs1
            _ ≤ (d : ℝ) * ((4 * M_coef ^ 2 * M_η ^ 2) * ∑ j : Fin d, (pderiv j u_L y) ^ 2) :=
                mul_le_mul_of_nonneg_left hs2 hd0
            _ = (4 * (d : ℝ) * M_coef ^ 2 * M_η ^ 2) * ∑ j : Fin d, (pderiv j u_L y) ^ 2 := by ring
        have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        calc
          B2 ^ 2 ≤ (d : ℝ) * ∑ i : Fin d,
              ((4 * (d : ℝ) * M_coef ^ 2 * M_η ^ 2) * ∑ j : Fin d, (pderiv j u_L y) ^ 2) :=
              hc1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hc2 i) hd0)
          _ = (4 * (d : ℝ) ^ 3 * M_coef ^ 2 * M_η ^ 2) * ∑ j : Fin d, (pderiv j u_L y) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      linarith only [h3sq, hB1, hB2, hB3]
    calc
      ∫ y in K₂, (divOp A w y) ^ 2
          ≤ ∫ y in K₂, (3 * M_η ^ 2 * (divOp A u_L y) ^ 2 +
              3 * (4 * (d : ℝ) ^ 3 * M_coef ^ 2 * M_η ^ 2) * (∑ j : Fin d, (pderiv j u_L y) ^ 2) +
              3 * M_η ^ 2 * (u_L y) ^ 2) :=
            MeasureTheory.setIntegral_mono_on hdivw_int_K2 hmaj_w_int
              isClosed_closedBall.measurableSet hpt_w
      _ ≤ C_div_w := by
            have hw12_int : IntegrableOn (fun y =>
                3 * M_η ^ 2 * (divOp A u_L y) ^ 2 +
                3 * (4 * (d : ℝ) ^ 3 * M_coef ^ 2 * M_η ^ 2) * (∑ j : Fin d, (pderiv j u_L y) ^ 2)) K₂ :=
              (hdiv_uL_int_K2.const_mul _).add
                ((MeasureTheory.integrable_finsetSum _ fun j _ => hduL_int_K2 j).const_mul _)
            have hw3_int : IntegrableOn (fun y => 3 * M_η ^ 2 * (u_L y) ^ 2) K₂ :=
              huL_int_K2.const_mul _
            rw [MeasureTheory.integral_add hw12_int hw3_int,
                MeasureTheory.integral_add (hdiv_uL_int_K2.const_mul _)
                  ((MeasureTheory.integrable_finsetSum _ fun j _ => hduL_int_K2 j).const_mul _),
                MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
                MeasureTheory.integral_const_mul,
                MeasureTheory.integral_finsetSum Finset.univ fun j _ => hduL_int_K2 j]
            have h1 : 3 * M_η ^ 2 * ∫ y in K₂, (divOp A u_L y) ^ 2 ≤ 3 * M_η ^ 2 * C_div_K2 :=
              mul_le_mul_of_nonneg_left hdiv_uL_L2_K2 (by positivity)
            have h2_sum : ∑ j : Fin d, ∫ y in K₂, (pderiv j u_L y) ^ 2 ≤ (d : ℝ) * C_r := by
              calc
                _ ≤ ∑ _j : Fin d, C_r := Finset.sum_le_sum fun j _ => hduL_L2_K2 j
                _ = (d : ℝ) * C_r := by simp [Finset.sum_const, nsmul_eq_mul]
            have h2 : 3 * (4 * (d : ℝ) ^ 3 * M_coef ^ 2 * M_η ^ 2) *
                (∑ j : Fin d, ∫ y in K₂, (pderiv j u_L y) ^ 2) ≤
                3 * (4 * (d : ℝ) ^ 4 * M_coef ^ 2 * M_η ^ 2) * C_r := by
              have hm := mul_le_mul_of_nonneg_left h2_sum
                (show 0 ≤ 3 * (4 * (d : ℝ) ^ 3 * M_coef ^ 2 * M_η ^ 2) by positivity)
              have hr : 3 * (4 * (d : ℝ) ^ 3 * M_coef ^ 2 * M_η ^ 2) * ((d : ℝ) * C_r) =
                  3 * (4 * (d : ℝ) ^ 4 * M_coef ^ 2 * M_η ^ 2) * C_r := by ring
              linarith only [hm, hr]
            have h3 : 3 * M_η ^ 2 * ∫ y in K₂, (u_L y) ^ 2 ≤ 3 * M_η ^ 2 * C_r :=
              mul_le_mul_of_nonneg_left huL_L2_K2 (by positivity)
            dsimp [C_div_w]
            linarith only [h1, h2, h3]
  have hH2_w := hH2_est w hw_cd hw_tsupp_34
  have hw_eq_on_Klo : ∀ y ∈ K_lo,
      w y = u_L y ∧
      (∀ i : Fin d, pderiv i w y = pderiv i u_L y) ∧
      (∀ i k : Fin d, pderiv i (pderiv k w) y = pderiv i (pderiv k u_L) y) := by
    intro y hy
    have hy_rIn : y ∈ Metric.ball (0 : Coordinates d) ((R_lo + R₁) / 2) := by
      rw [mem_ball_zero_iff]
      have hyl : ‖y‖ ≤ R_lo := by simpa [K_lo, mem_closedBall_zero_iff] using hy
      linarith only [hyl, hR_lo1]
    have hev_w : w =ᶠ[𝓝 y] u_L := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy_rIn] with z hz
      rw [hw_eq_all z, hη_one z hz, one_mul]
    refine ⟨hev_w.self_of_nhds, fun i => pderiv_congr_nhds hev_w i, fun i k => ?_⟩
    have hev_dk : pderiv k w =ᶠ[𝓝 y] pderiv k u_L := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy_rIn] with z hz
      have hev_z : w =ᶠ[𝓝 z] u_L := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with x hx
        rw [hw_eq_all x, hη_one x hx, one_mul]
      exact pderiv_congr_nhds hev_z k
    exact pderiv_congr_nhds hev_dk i
  have hw_supp_all : HasCompactSupport w := hasCompactSupport_of_tsupport_subset_ball hw_tsupp_34
  have hdw1_all : ∀ i, ContDiff ℝ 1 (pderiv i w) :=
    fun i => (hw_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hddw0_all : ∀ i k, Continuous (pderiv i (pderiv k w)) :=
    fun i k => (((hdw1_all k).fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
  have hint_w_univ : Integrable (fun y => (w y) ^ 2) :=
    (hw_cd.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hw_supp_all fun y hy =>
        subset_tsupport w fun h0 => hy (by simp [h0]))
  have hint_dw_univ : ∀ i, Integrable (fun y => (pderiv i w y) ^ 2) := fun i =>
    ((hdw1_all i).continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hw_supp_all fun y hy => by
        by_contra hnot
        exact hy (by simp [apply_eq_zero_of_notMem_tsupport
          (fun hm => hnot (tsupport_pderiv_subset w i hm))]))
  have hint_ddw_univ : ∀ i k, Integrable (fun y => (pderiv i (pderiv k w) y) ^ 2) := fun i k =>
    ((hddw0_all i k).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hw_supp_all fun y hy => by
        by_contra hnot
        exact hy (by simp [apply_eq_zero_of_notMem_tsupport
          (fun hm => hnot (tsupport_pderiv_subset w k (tsupport_pderiv_subset (pderiv k w) i hm)))]))
  have hle_0 : ∫ y in K_lo, (u_L y) ^ 2 ≤ ∫ y, (w y) ^ 2 := by
    calc
      ∫ y in K_lo, (u_L y) ^ 2 = ∫ y in K_lo, (w y) ^ 2 :=
        MeasureTheory.setIntegral_congr_fun isClosed_closedBall.measurableSet
          (fun y hy => by rw [(hw_eq_on_Klo y hy).1])
      _ ≤ ∫ y in Set.univ, (w y) ^ 2 :=
        MeasureTheory.setIntegral_mono_set hint_w_univ.integrableOn
          (Eventually.of_forall fun _ => sq_nonneg _) (Set.subset_univ K_lo).eventuallyLE
      _ = ∫ y, (w y) ^ 2 := MeasureTheory.setIntegral_univ
  have hle_1 : ∑ i : Fin d, ∫ y in K_lo, (pderiv i u_L y) ^ 2 ≤
      ∑ i : Fin d, ∫ y, (pderiv i w y) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      ∫ y in K_lo, (pderiv i u_L y) ^ 2 = ∫ y in K_lo, (pderiv i w y) ^ 2 :=
        MeasureTheory.setIntegral_congr_fun isClosed_closedBall.measurableSet
          (fun y hy => by rw [(hw_eq_on_Klo y hy).2.1 i])
      _ ≤ ∫ y in Set.univ, (pderiv i w y) ^ 2 :=
        MeasureTheory.setIntegral_mono_set (hint_dw_univ i).integrableOn
          (Eventually.of_forall fun _ => sq_nonneg _) (Set.subset_univ K_lo).eventuallyLE
      _ = ∫ y, (pderiv i w y) ^ 2 := MeasureTheory.setIntegral_univ
  have hle_2 : ∑ i : Fin d, ∑ k : Fin d, ∫ y in K_lo, (pderiv i (pderiv k u_L) y) ^ 2 ≤
      ∑ i : Fin d, ∑ k : Fin d, ∫ y, (pderiv i (pderiv k w) y) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
    calc
      ∫ y in K_lo, (pderiv i (pderiv k u_L) y) ^ 2 = ∫ y in K_lo, (pderiv i (pderiv k w) y) ^ 2 :=
        MeasureTheory.setIntegral_congr_fun isClosed_closedBall.measurableSet
          (fun y hy => by rw [(hw_eq_on_Klo y hy).2.2 i k])
      _ ≤ ∫ y in Set.univ, (pderiv i (pderiv k w) y) ^ 2 :=
        MeasureTheory.setIntegral_mono_set (hint_ddw_univ i k).integrableOn
          (Eventually.of_forall fun _ => sq_nonneg _) (Set.subset_univ K_lo).eventuallyLE
      _ = ∫ y, (pderiv i (pderiv k w) y) ^ 2 := MeasureTheory.setIntegral_univ
  have hrhs_bound : C_ell * ((∫ y, (divOp A w y) ^ 2) + (∫ y, (w y) ^ 2)) ≤
      C_ell * (C_div_w + M_η ^ 2 * C_r) :=
    mul_le_mul_of_nonneg_left (add_le_add hdiv_w_L2 hw_L2) hCell_pos.le
  dsimp [C_div_w] at hrhs_bound
  linarith only [hH2_w, hle_0, hle_1, hle_2, hrhs_bound, hCr_pos]

/-- Inductive `H²` difference-quotient bootstrap on concentric balls `closedBall 0 (radBall r)`. -/
theorem bootstrap_diffList_H2
    {d : ℕ} (hd1 : 1 ≤ d)
    (A : Fin d → Fin d → Coordinates d → ℝ) (q u : Coordinates d → ℝ) (lam₀ : ℝ)
    (hlam₀ : 0 < lam₀)
    (hA_cd : ∀ i j, ContDiff ℝ ∞ (A i j))
    (hA_symm : ∀ i j y, A i j y = A j i y)
    (hA_ell : ∀ y ξ : Coordinates d, lam₀ * (∑ i : Fin d, (ξ i) ^ 2) ≤
      ∑ i : Fin d, ∑ j : Fin d, A i j y * ξ i * ξ j)
    (hq_cd : ContDiff ℝ ∞ q)
    (hu_cd : ∀ y ∈ Metric.ball (0 : Coordinates d) 1, ContDiffAt ℝ 2 u y)
    (hpde : ∀ y ∈ Metric.ball (0 : Coordinates d) (3 / 4), divOp A u y = q y * u y) :
    ∀ r : ℕ, ∃ C_r δ_r : ℝ, 0 < C_r ∧ 0 < δ_r ∧
      ∀ L : List (Fin d × ℝ),
        L.length ≤ r →
        (∀ p ∈ L, p.2 ≠ 0) →
        stepSum L < δ_r →
        (∫ y in Metric.closedBall (0 : Coordinates d) (radBall r), (diffList L u y) ^ 2) +
        (∑ i : Fin d, ∫ y in Metric.closedBall (0 : Coordinates d) (radBall r),
          (pderiv i (diffList L u) y) ^ 2) +
        (∑ i : Fin d, ∑ k : Fin d, ∫ y in Metric.closedBall (0 : Coordinates d) (radBall r),
          (pderiv i (pderiv k (diffList L u)) y) ^ 2) ≤ C_r := by
  obtain ⟨C_ell, hCell_pos, hH2_est⟩ :=
    exists_H2_energy_estimate hd1 A lam₀ hlam₀ hA_cd hA_symm hA_ell
  have hu_cd1 : ∀ z ∈ Metric.ball (0 : Coordinates d) 1, ContDiffAt ℝ 1 u z :=
    fun z hz => (hu_cd z hz).of_le one_le_two_smooth
  intro r
  induction r with
  | zero =>
      let K₀ : Set (Coordinates d) := Metric.closedBall (0 : Coordinates d) (radBall 0)
      let val₀ : ℝ :=
        1 + (∫ y in K₀, (u y) ^ 2) +
        (∑ i : Fin d, ∫ y in K₀, (pderiv i u y) ^ 2) +
        (∑ i : Fin d, ∑ k : Fin d, ∫ y in K₀, (pderiv i (pderiv k u) y) ^ 2)
      have hval₀_pos : 0 < val₀ := by
        have h1 : 0 ≤ ∫ y in K₀, (u y) ^ 2 :=
          MeasureTheory.setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ => sq_nonneg _
        have h2 : 0 ≤ ∑ i : Fin d, ∫ y in K₀, (pderiv i u y) ^ 2 :=
          Finset.sum_nonneg fun i _ =>
            MeasureTheory.setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ => sq_nonneg _
        have h3 : 0 ≤ ∑ i : Fin d, ∑ k : Fin d, ∫ y in K₀, (pderiv i (pderiv k u) y) ^ 2 :=
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
            MeasureTheory.setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ => sq_nonneg _
        dsimp [val₀]
        linarith
      refine ⟨val₀, 1 / 16, hval₀_pos, by norm_num, fun L hlen _ _ => ?_⟩
      cases L with
      | nil =>
          dsimp [diffList, val₀, K₀]
          linarith
      | cons p L' => simp at hlen
  | succ r ih =>
      obtain ⟨C_r, δ_r, hCr_pos, hδr_pos, hIH⟩ := ih
      let R_hi : ℝ := radBall r
      let R_lo : ℝ := radBall (r + 1)
      have hR_lt : R_lo < R_hi := radBall_succ_lt r
      have hR_hi_le : R_hi ≤ 1 / 2 := radBall_le_half r
      have hR_lo_gt : 1 / 4 < R_lo := radBall_gt_quarter (r + 1)
      let gap : ℝ := (R_hi - R_lo) / 4
      have hgap_pos : 0 < gap := by dsimp [gap]; linarith
      let R₁ : ℝ := R_lo + gap
      let R₂ : ℝ := R_lo + 2 * gap
      let R₃ : ℝ := R_lo + 3 * gap
      let δ_next : ℝ := min (δ_r / 2) (gap / 2)
      have hδ_next_pos : 0 < δ_next := lt_min (half_pos hδr_pos) (half_pos hgap_pos)
      -- Opaque uniform `L^∞` bound `M_coef ≥ 1` on `diffList` of `q`, `A i j`, `pderiv m (A i j)` up to order `r + 1`
      obtain ⟨M_coef, hM_coef_ge1, hMq_le, hMA_le, hMdA_le⟩ :
          ∃ M_coef : ℝ, 1 ≤ M_coef ∧
            (∀ L' : List (Fin d × ℝ), L'.length ≤ r + 1 → (∀ p ∈ L', p.2 ≠ 0) →
              ∀ y : Coordinates d, ‖y‖ + stepSum L' ≤ 1 → |diffList L' q y| ≤ M_coef) ∧
            (∀ (i j : Fin d) (L' : List (Fin d × ℝ)), L'.length ≤ r + 1 → (∀ p ∈ L', p.2 ≠ 0) →
              ∀ y : Coordinates d, ‖y‖ + stepSum L' ≤ 1 → |diffList L' (A i j) y| ≤ M_coef) ∧
            (∀ (m i j : Fin d) (L' : List (Fin d × ℝ)), L'.length ≤ r + 1 → (∀ p ∈ L', p.2 ≠ 0) →
              ∀ y : Coordinates d, ‖y‖ + stepSum L' ≤ 1 → |diffList L' (pderiv m (A i j)) y| ≤ M_coef) := by
        obtain ⟨Mq, hMq1, hMq⟩ := exists_sup_diffList_smooth (r + 1) hq_cd
        have hex_MA : ∀ i j : Fin d, ∃ M : ℝ, 1 ≤ M ∧
            ∀ L' : List (Fin d × ℝ), L'.length ≤ r + 1 → (∀ p ∈ L', p.2 ≠ 0) →
              ∀ y : Coordinates d, ‖y‖ + stepSum L' ≤ 1 → |diffList L' (A i j) y| ≤ M :=
          fun i j => exists_sup_diffList_smooth (r + 1) (hA_cd i j)
        choose MA_ij hMA_ij1 hMA_ij using hex_MA
        have hex_MdA : ∀ m i j : Fin d, ∃ M : ℝ, 1 ≤ M ∧
            ∀ L' : List (Fin d × ℝ), L'.length ≤ r + 1 → (∀ p ∈ L', p.2 ≠ 0) →
              ∀ y : Coordinates d, ‖y‖ + stepSum L' ≤ 1 → |diffList L' (pderiv m (A i j)) y| ≤ M :=
          fun m i j => exists_sup_diffList_smooth (r + 1) (pderiv_contDiff_top (hA_cd i j) m)
        choose MdA_ij hMdA_ij1 hMdA_ij using hex_MdA
        let Mc : ℝ := Mq + (∑ a : Fin d, ∑ b : Fin d, MA_ij a b) +
          (∑ m : Fin d, ∑ a : Fin d, ∑ b : Fin d, MdA_ij m a b)
        have hs1 : 0 ≤ ∑ a : Fin d, ∑ b : Fin d, MA_ij a b :=
          Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => le_trans zero_le_one (hMA_ij1 a b)
        have hs2 : 0 ≤ ∑ m : Fin d, ∑ a : Fin d, ∑ b : Fin d, MdA_ij m a b :=
          Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
            le_trans zero_le_one (hMdA_ij1 m a b)
        have hq0 : 0 ≤ Mq := le_trans zero_le_one hMq1
        refine ⟨Mc, by dsimp [Mc]; linarith,
          fun L' h1 h2 y h3 => by have h := hMq L' h1 h2 y h3; dsimp [Mc]; linarith,
          fun i j L' h1 h2 y h3 => ?_,
          fun m i j L' h1 h2 y h3 => ?_⟩
        · have h := hMA_ij i j L' h1 h2 y h3
          have hle : MA_ij i j ≤ ∑ a : Fin d, ∑ b : Fin d, MA_ij a b :=
            (Finset.single_le_sum (f := fun b : Fin d => MA_ij i b)
              (fun b _ => le_trans zero_le_one (hMA_ij1 i b)) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (f := fun a : Fin d => ∑ b : Fin d, MA_ij a b)
              (fun a _ => Finset.sum_nonneg fun b _ => le_trans zero_le_one (hMA_ij1 a b)) (Finset.mem_univ i))
          dsimp [Mc]; linarith
        · have h := hMdA_ij m i j L' h1 h2 y h3
          have hle : MdA_ij m i j ≤ ∑ n : Fin d, ∑ a : Fin d, ∑ b : Fin d, MdA_ij n a b :=
            ((Finset.single_le_sum (f := fun b : Fin d => MdA_ij m i b)
              (fun b _ => le_trans zero_le_one (hMdA_ij1 m i b)) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (f := fun a : Fin d => ∑ b : Fin d, MdA_ij m a b)
              (fun a _ => Finset.sum_nonneg fun b _ => le_trans zero_le_one (hMdA_ij1 m a b)) (Finset.mem_univ i))).trans
            (Finset.single_le_sum (f := fun n : Fin d => ∑ a : Fin d, ∑ b : Fin d, MdA_ij n a b)
              (fun n _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => le_trans zero_le_one (hMdA_ij1 n a b))
              (Finset.mem_univ m))
          dsimp [Mc]; linarith
      -- Opaque smooth cutoff `η` and bound `M_η ≥ 1`
      obtain ⟨η, M_η, hη_cd, hMη_ge1, hη_one, hη_zero_geR1, hη_bounds⟩ :
          ∃ (η : Coordinates d → ℝ) (M_η : ℝ),
            ContDiff ℝ ∞ η ∧ 1 ≤ M_η ∧
            (∀ z ∈ Metric.ball (0 : Coordinates d) ((R_lo + R₁) / 2), η z = 1) ∧
            (∀ y : Coordinates d, R₁ ≤ ‖y‖ → η y = 0) ∧
            (∀ y ∈ Metric.closedBall (0 : Coordinates d) R₂,
              |η y| ≤ M_η ∧ |divOp A η y| ≤ M_η ∧ ∀ i : Fin d, |pderiv i η y| ≤ M_η) := by
        let b_eta : ContDiffBump (0 : Coordinates d) :=
          ⟨(R_lo + R₁) / 2, R₁, by dsimp [R₁]; linarith, by dsimp [R₁]; linarith⟩
        let ηf : Coordinates d → ℝ := b_eta
        have hηf_cd : ContDiff ℝ ∞ ηf := b_eta.contDiff
        have hdiv_cd : ContDiff ℝ ∞ (divOp A ηf) :=
          ContDiff.sum fun i _ => pderiv_contDiff_top
            (ContDiff.sum fun j _ => (hA_cd i j).mul (pderiv_contDiff_top hηf_cd j)) i
        let etaMaxFn : Coordinates d → ℝ := fun y =>
          1 + |ηf y| + |divOp A ηf y| + ∑ i : Fin d, |pderiv i ηf y|
        have hetaMax_cont : Continuous etaMaxFn :=
          ((continuous_const.add hηf_cd.continuous.abs).add hdiv_cd.continuous.abs).add
            (continuous_finsetSum _ fun i _ => (pderiv_contDiff_top hηf_cd i).continuous.abs)
        obtain ⟨ye_m, _, hye_m⟩ := (isCompact_closedBall (0 : Coordinates d) 1).exists_isMaxOn
          (Metric.nonempty_closedBall.mpr zero_le_one) hetaMax_cont.continuousOn
        refine ⟨ηf, etaMaxFn ye_m, hηf_cd, ?_, ?_, ?_, ?_⟩
        · have hsum0 : 0 ≤ ∑ i : Fin d, |pderiv i ηf ye_m| :=
            Finset.sum_nonneg fun i _ => abs_nonneg _
          dsimp [etaMaxFn]
          linarith [abs_nonneg (ηf ye_m), abs_nonneg (divOp A ηf ye_m)]
        · intro z hz
          exact b_eta.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
        · intro y hy
          by_contra hne
          have hmem : y ∈ Function.support ηf := hne
          rw [b_eta.support_eq, mem_ball_zero_iff] at hmem
          change ‖y‖ < R₁ at hmem
          linarith
        · intro y hy
          have hyK1 : y ∈ Metric.closedBall (0 : Coordinates d) 1 := by
            refine Metric.closedBall_subset_closedBall ?_ hy
            dsimp [R₂, gap]; linarith
          have hle : etaMaxFn y ≤ etaMaxFn ye_m := hye_m hyK1
          have hsum0 : 0 ≤ ∑ k : Fin d, |pderiv k ηf y| :=
            Finset.sum_nonneg fun k _ => abs_nonneg _
          dsimp [etaMaxFn] at hle ⊢
          refine ⟨by linarith [abs_nonneg (divOp A ηf y)], by linarith [abs_nonneg (ηf y)], fun i => ?_⟩
          have hi_le : |pderiv i ηf y| ≤ ∑ k : Fin d, |pderiv k ηf y| :=
            Finset.single_le_sum (f := fun k : Fin d => |pderiv k ηf y|)
              (fun k _ => abs_nonneg _) (Finset.mem_univ i)
          linarith [abs_nonneg (ηf y), abs_nonneg (divOp A ηf y)]
      let N_sp : ℕ := splitsBound (r + 1)
      let C_div_K2 : ℝ :=
        4 * M_coef ^ 2 * C_r +
        4 * ((2 : ℝ) ^ N_sp) * (N_sp : ℝ) * M_coef ^ 2 * C_r +
        4 * ((d : ℝ) ^ 4) * ((2 : ℝ) ^ N_sp) * (N_sp : ℝ) * (4 * M_coef ^ 2) * C_r
      let C_div_w : ℝ :=
        3 * M_η ^ 2 * C_div_K2 +
        3 * (4 * (d : ℝ) ^ 4 * M_coef ^ 2 * M_η ^ 2) * C_r +
        3 * M_η ^ 2 * C_r
      let C_next : ℝ := C_r + C_ell * (C_div_w + M_η ^ 2 * C_r)
      have hC_next_pos : 0 < C_next := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1)
        have hCdivK2_nonneg : 0 ≤ C_div_K2 := by dsimp [C_div_K2]; positivity
        have hCdivw_nonneg : 0 ≤ C_div_w := by dsimp [C_div_w]; positivity
        dsimp [C_next]
        positivity
      refine ⟨C_next, δ_next, hC_next_pos, hδ_next_pos, fun L hlen hne hstep => ?_⟩
      have hstep_δr : stepSum L < δ_r := by
        have : δ_next ≤ δ_r / 2 := min_le_left _ _
        linarith
      have hstep_gap : stepSum L < gap / 2 := by
        have : δ_next ≤ gap / 2 := min_le_right _ _
        linarith
      -- Case 1: `L = []` (already bounded by `C_r ≤ C_next`)
      cases L with
      | nil =>
          have hIH0 := hIH [] (Nat.zero_le r) (by simp) (by simp [stepSum]; exact hδr_pos)
          have hsub : Metric.closedBall (0 : Coordinates d) R_lo ⊆
              Metric.closedBall (0 : Coordinates d) R_hi :=
            Metric.closedBall_subset_closedBall hR_lt.le
          have hint_hi := integrableOn_diffList_C2 hu_cd [] R_hi (by simp [stepSum]; linarith)
          have hm0 : ∫ y in Metric.closedBall (0 : Coordinates d) R_lo, (diffList [] u y) ^ 2 ≤
              ∫ y in Metric.closedBall (0 : Coordinates d) R_hi, (diffList [] u y) ^ 2 :=
            MeasureTheory.setIntegral_mono_set hint_hi.1
              (Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE
          have hm1 : ∑ i : Fin d, ∫ y in Metric.closedBall (0 : Coordinates d) R_lo,
              (pderiv i (diffList [] u) y) ^ 2 ≤
              ∑ i : Fin d, ∫ y in Metric.closedBall (0 : Coordinates d) R_hi,
              (pderiv i (diffList [] u) y) ^ 2 :=
            Finset.sum_le_sum fun i _ =>
              MeasureTheory.setIntegral_mono_set (hint_hi.2.1 i)
                (Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE
          have hm2 : ∑ i : Fin d, ∑ k : Fin d, ∫ y in Metric.closedBall (0 : Coordinates d) R_lo,
              (pderiv i (pderiv k (diffList [] u)) y) ^ 2 ≤
              ∑ i : Fin d, ∑ k : Fin d, ∫ y in Metric.closedBall (0 : Coordinates d) R_hi,
              (pderiv i (pderiv k (diffList [] u)) y) ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
              MeasureTheory.setIntegral_mono_set (hint_hi.2.2 i k)
                (Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1)
          have hCdivK2_nonneg : 0 ≤ C_div_K2 := by dsimp [C_div_K2]; positivity
          have hCdivw_nonneg : 0 ≤ C_div_w := by dsimp [C_div_w]; positivity
          have hextra : 0 ≤ C_ell * (C_div_w + M_η ^ 2 * C_r) := by positivity
          change (∫ y in Metric.closedBall 0 R_lo, _) + _ + _ ≤ C_r + C_ell * (C_div_w + M_η ^ 2 * C_r)
          linarith only [hIH0, hm0, hm1, hm2, hextra]
      | cons p₀ L' =>
          -- Case 2: `L = p₀ :: L'` with `L'.length ≤ r`
          let L : List (Fin d × ℝ) := p₀ :: L'
          have hlen' : L'.length ≤ r := Nat.le_of_succ_le_succ hlen
          have hp₀_ne : p₀.2 ≠ 0 := hne p₀ List.mem_cons_self
          have hne' : ∀ q ∈ L', q.2 ≠ 0 := fun q hq => hne q (List.mem_cons_of_mem p₀ hq)
          have hstep_sum_L : stepSum (p₀ :: L') = |p₀.2| + stepSum L' := rfl
          have hstep' : stepSum L' < δ_r := by
            linarith [abs_nonneg p₀.2, hstep_sum_L, hstep_δr]
          have hp₀_abs : |p₀.2| < gap / 2 := by
            linarith [stepSum_nonneg L', hstep_sum_L, hstep_gap]
          let u_L : Coordinates d → ℝ := diffList L u
          let K₂ : Set (Coordinates d) := Metric.closedBall (0 : Coordinates d) R₂
          let K_hi : Set (Coordinates d) := Metric.closedBall (0 : Coordinates d) R_hi
          have hR₂_pos : 0 ≤ R₂ := by dsimp [R₂]; linarith
          have hR₂_hi : R₂ + stepSum L ≤ R_hi := by
            change R₂ + stepSum (p₀ :: L') ≤ R_hi
            dsimp [R₂, gap] at hstep_gap ⊢
            linarith
          have hR₃_step : R₃ + stepSum L < 1 := by
            change R₃ + stepSum (p₀ :: L') < 1
            dsimp [R₃, gap] at hstep_gap ⊢
            linarith
          have hR₂_step : R₂ + stepSum L < 3 / 4 := by
            change R₂ + stepSum (p₀ :: L') < 3 / 4
            dsimp [R₂, gap] at hstep_gap ⊢
            linarith
          have hR_hi_step' : R_hi + stepSum L' < 1 := by
            have h1 : stepSum L' < gap / 2 := by linarith [abs_nonneg p₀.2, hstep_sum_L, hstep_gap]
            dsimp [gap] at h1
            linarith
          have hint_L'_Khi := integrableOn_diffList_C2 hu_cd L' R_hi hR_hi_step'
          have hIH_L' := hIH L' hlen' hne' hstep'
          have hIH_nonneg0 : 0 ≤ ∫ y in K_hi, (diffList L' u y) ^ 2 :=
            MeasureTheory.setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ => sq_nonneg _
          have hIH_nonneg1 : ∀ i, 0 ≤ ∫ y in K_hi, (pderiv i (diffList L' u) y) ^ 2 :=
            fun i => MeasureTheory.setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ => sq_nonneg _
          have hIH_nonneg2 : ∀ i k, 0 ≤ ∫ y in K_hi, (pderiv i (pderiv k (diffList L' u)) y) ^ 2 :=
            fun i k => MeasureTheory.setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ => sq_nonneg _
          have huL_C2_ball : ∀ z ∈ Metric.ball (0 : Coordinates d) R₃, ContDiffAt ℝ 2 u_L z := by
            intro z hz
            rw [mem_ball_zero_iff] at hz
            exact contDiffAt_diffList L hu_cd z (by linarith only [hz, hR₃_step])
          have huL'_C2_ball : ∀ z ∈ Metric.ball (0 : Coordinates d) (R₃ + |p₀.2|),
              ContDiffAt ℝ 2 (diffList L' u) z := by
            intro z hz
            rw [mem_ball_zero_iff] at hz
            refine contDiffAt_diffList L' hu_cd z ?_
            have : |p₀.2| + stepSum L' = stepSum L := rfl
            linarith only [hz, this, hR₃_step]
          have hK₂_sub_Khi : Metric.closedBall (0 : Coordinates d) (R₂ + |p₀.2|) ⊆ K_hi :=
            Metric.closedBall_subset_closedBall (by dsimp [R₂, gap] at hp₀_abs ⊢; linarith)
          have huL_L2_K2 : ∫ y in K₂, (u_L y) ^ 2 ≤ C_r := by
            have h1 := integral_sq_diffStep_le (R := R₃ + |p₀.2|) (R' := R₂)
              (fun z hz => (huL'_C2_ball z hz).of_le one_le_two_smooth)
              hR₂_pos p₀ hp₀_ne (by dsimp [R₂, R₃]; linarith)
            have h2 : ∫ z in Metric.closedBall (0 : Coordinates d) (R₂ + |p₀.2|),
                (pderiv p₀.1 (diffList L' u) z) ^ 2 ≤
                ∫ z in K_hi, (pderiv p₀.1 (diffList L' u) z) ^ 2 :=
              MeasureTheory.setIntegral_mono_set (hint_L'_Khi.2.1 p₀.1)
                (Eventually.of_forall fun _ => sq_nonneg _) hK₂_sub_Khi.eventuallyLE
            have h3 : ∫ z in K_hi, (pderiv p₀.1 (diffList L' u) z) ^ 2 ≤
                ∑ i : Fin d, ∫ z in K_hi, (pderiv i (diffList L' u) z) ^ 2 :=
              Finset.single_le_sum (fun i _ => hIH_nonneg1 i) (Finset.mem_univ p₀.1)
            have h4 : ∑ i : Fin d, ∑ k : Fin d, ∫ z in K_hi, (pderiv i (pderiv k (diffList L' u)) z) ^ 2 ≥ 0 :=
              Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hIH_nonneg2 i k
            change ∫ y in K₂, (diffStep p₀ (diffList L' u) y) ^ 2 ≤ C_r
            linarith only [h1, h2, h3, h4, hIH_nonneg0, hIH_L']
          have hduL_L2_K2 : ∀ j : Fin d, ∫ y in K₂, (pderiv j u_L y) ^ 2 ≤ C_r := by
            intro j
            have hduL_eq : ∀ y ∈ K₂, pderiv j u_L y = diffStep p₀ (pderiv j (diffList L' u)) y := by
              intro y hy
              have hy_norm : ‖y‖ ≤ R₂ := by simpa [K₂, mem_closedBall_zero_iff] using hy
              have hcommL := pderiv_diffList j L hu_cd1 y (by linarith only [hy_norm, hR₂_step])
              have hcomm1 : diffList L (pderiv j u) y = diffStep p₀ (diffList L' (pderiv j u)) y := rfl
              rw [hcommL, hcomm1]
              simp only [diffStep]
              have hsum_eq : |p₀.2| + stepSum L' = stepSum L := rfl
              have hy0 : ‖y‖ + stepSum L' < 1 := by
                linarith only [hy_norm, hR₂_step, hsum_eq, abs_nonneg p₀.2]
              have hy1 : ‖y + p₀.2 • coordinateVector p₀.1‖ + stepSum L' < 1 := by
                linarith [hy_norm, hR₂_step, hsum_eq,
                  norm_add_le y (p₀.2 • coordinateVector p₀.1),
                  norm_smul_coordinateVector_le p₀.1 p₀.2]
              rw [← pderiv_diffList j L' hu_cd1 _ hy1, ← pderiv_diffList j L' hu_cd1 y hy0]
            have hcongr : ∫ y in K₂, (pderiv j u_L y) ^ 2 =
                ∫ y in K₂, (diffStep p₀ (pderiv j (diffList L' u)) y) ^ 2 :=
              MeasureTheory.setIntegral_congr_fun isClosed_closedBall.measurableSet
                fun y hy => by rw [hduL_eq y hy]
            rw [hcongr]
            have h1 := integral_sq_diffStep_le (R := R₃ + |p₀.2|) (R' := R₂)
              (g := pderiv j (diffList L' u))
              (fun z hz => ((huL'_C2_ball z hz).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const)
              hR₂_pos p₀ hp₀_ne (by dsimp [R₂, R₃]; linarith)
            have h2 : ∫ z in Metric.closedBall (0 : Coordinates d) (R₂ + |p₀.2|),
                (pderiv p₀.1 (pderiv j (diffList L' u)) z) ^ 2 ≤
                ∫ z in K_hi, (pderiv p₀.1 (pderiv j (diffList L' u)) z) ^ 2 :=
              MeasureTheory.setIntegral_mono_set (hint_L'_Khi.2.2 p₀.1 j)
                (Eventually.of_forall fun _ => sq_nonneg _) hK₂_sub_Khi.eventuallyLE
            have h3 : ∫ z in K_hi, (pderiv p₀.1 (pderiv j (diffList L' u)) z) ^ 2 ≤
                ∑ i : Fin d, ∑ k : Fin d, ∫ z in K_hi, (pderiv i (pderiv k (diffList L' u)) z) ^ 2 := by
              calc
                _ ≤ ∑ k : Fin d, ∫ z in K_hi, (pderiv p₀.1 (pderiv k (diffList L' u)) z) ^ 2 :=
                    Finset.single_le_sum (fun k _ => hIH_nonneg2 p₀.1 k) (Finset.mem_univ j)
                _ ≤ ∑ i : Fin d, ∑ k : Fin d, ∫ z in K_hi, (pderiv i (pderiv k (diffList L' u)) z) ^ 2 :=
                    Finset.single_le_sum
                      (f := fun i : Fin d => ∑ k : Fin d, ∫ z in K_hi, (pderiv i (pderiv k (diffList L' u)) z) ^ 2)
                      (fun i _ => Finset.sum_nonneg fun k _ => hIH_nonneg2 i k)
                      (Finset.mem_univ p₀.1)
            have h4 : 0 ≤ ∑ i : Fin d, ∫ z in K_hi, (pderiv i (diffList L' u) z) ^ 2 :=
              Finset.sum_nonneg fun i _ => hIH_nonneg1 i
            linarith only [h1, h2, h3, h4, hIH_nonneg0, hIH_L']
          have hdiv_uL_L2_K2 : ∫ y in K₂, (divOp A u_L y) ^ 2 ≤ C_div_K2 :=
            divOp_diffList_L2_bound A q u hA_cd hq_cd hu_cd hpde r hCr_pos hM_coef_ge1
              (by dsimp [R₂, R₃]; linarith) hR_hi_le hMq_le hMA_le hMdA_le hIH L
              hlen hne hstep_δr hR₂_hi hR₃_step hR₂_step
              (by change R_hi + stepSum (p₀ :: L') < 1; dsimp [gap] at hstep_gap; linarith)
              huL_L2_K2
          have hint_L_K2 := integrableOn_diffList_C2 hu_cd L R₂ (by linarith only [hR₂_step])
          have hA_le_K2 : ∀ (i j : Fin d), ∀ y ∈ K₂, |A i j y| ≤ M_coef := by
            intro i j y hy
            have hy_le : ‖y‖ ≤ R₂ := by simpa [K₂, mem_closedBall_zero_iff] using hy
            exact hMA_le i j [] (Nat.zero_le _) (by simp) y
              (by simp only [stepSum, add_zero]; linarith only [hy_le, hR₂_hi, hR_hi_le, stepSum_nonneg L])
          exact cutoff_H2_step_estimate A hA_cd hA_symm hCell_pos hH2_est
            (R_lo := R_lo) (R₁ := R₁) (R₂ := R₂) (R₃ := R₃)
            (M_coef := M_coef) (M_η := M_η) (C_r := C_r) (C_div_K2 := C_div_K2)
            hCr_pos
            (by dsimp [R₁]; linarith) (by dsimp [R₁, R₂]; linarith) (by dsimp [R₂, R₃]; linarith)
            (by dsimp [R₁, gap]; linarith)
            hM_coef_ge1 hMη_ge1 hA_le_K2 η hη_cd hη_one hη_zero_geR1 hη_bounds
            u_L huL_C2_ball hint_L_K2.1 hint_L_K2.2.1 huL_L2_K2 hduL_L2_K2 hdiv_uL_L2_K2

/- ### Global Compactly Supported Cutoff `v = η₀ * u` with Uniform `r`-th Difference `L²` Bounds -/

lemma diffList_zero_outside_ball {d : ℕ} :
    ∀ (L : List (Fin d × ℝ)) {R₀ : ℝ} {g : Coordinates d → ℝ},
      (∀ z, R₀ ≤ ‖z‖ → g z = 0) →
      ∀ y, R₀ + stepSum L ≤ ‖y‖ → diffList L g y = 0
  | [], R₀, g, hg0, y, hy => hg0 y (by simpa [stepSum] using hy)
  | p :: L, R₀, g, hg0, y, hy => by
      simp only [stepSum] at hy
      have hy0 : R₀ + stepSum L ≤ ‖y‖ := by linarith [abs_nonneg p.2]
      have hy1 : R₀ + stepSum L ≤ ‖y + p.2 • coordinateVector p.1‖ := by
        have htri : ‖y‖ ≤ ‖y + p.2 • coordinateVector p.1‖ + ‖p.2 • coordinateVector p.1‖ := by
          have : y = (y + p.2 • coordinateVector p.1) - p.2 • coordinateVector p.1 := by abel
          conv_lhs => rw [this]
          exact norm_sub_le _ _
        have hsm := norm_smul_coordinateVector_le p.1 p.2
        linarith
      simp only [diffList, diffStep, diffList_zero_outside_ball L hg0 _ hy1,
        diffList_zero_outside_ball L hg0 y hy0, sub_zero, zero_div]

lemma stepSum_replicate {d : ℕ} (m : Fin d) (h : ℝ) :
    ∀ r : ℕ, stepSum (List.replicate r (m, h)) = (r : ℝ) * |h|
  | 0 => by simp [stepSum]
  | r + 1 => by
      simp only [List.replicate_succ, stepSum, stepSum_replicate m h r, Nat.cast_add, Nat.cast_one]
      ring

/-- Produces `v ∈ C_c²(Coordinates d)` agreeing with `u` on `ball 0 (1/8)` whose `r`-fold finite
differences `iterDiffSame m h r v` are uniformly bounded in `L²(Coordinates d)` as `h → 0⁺`. -/
theorem exists_cutoff_uniform_diff_L2_bounds
    {d : ℕ} (hd1 : 1 ≤ d)
    (A : Fin d → Fin d → Coordinates d → ℝ) (q u : Coordinates d → ℝ) (lam₀ : ℝ)
    (hlam₀ : 0 < lam₀)
    (hA_cd : ∀ i j, ContDiff ℝ ∞ (A i j))
    (hA_symm : ∀ i j y, A i j y = A j i y)
    (hA_ell : ∀ y ξ : Coordinates d, lam₀ * (∑ i : Fin d, (ξ i) ^ 2) ≤
      ∑ i : Fin d, ∑ j : Fin d, A i j y * ξ i * ξ j)
    (hq_cd : ContDiff ℝ ∞ q)
    (hu_cd : ∀ y ∈ Metric.ball (0 : Coordinates d) 1, ContDiffAt ℝ 2 u y)
    (hpde : ∀ y ∈ Metric.ball (0 : Coordinates d) (3 / 4), divOp A u y = q y * u y) :
    ∃ v : Coordinates d → ℝ,
      ContDiff ℝ 2 v ∧
      HasCompactSupport v ∧
      (∀ y ∈ Metric.ball (0 : Coordinates d) (1 / 8), v y = u y) ∧
      ∀ (r : ℕ) (m : Fin d), ∃ M_r δ : ℝ, 0 < M_r ∧ 0 < δ ∧
        ∀ h : ℝ, 0 < h → h < δ →
          ∫ y : Coordinates d, (iterDiffSame m h r v y) ^ 2 ≤ M_r := by
  have hboot := bootstrap_diffList_H2 hd1 A q u lam₀ hlam₀ hA_cd hA_symm hA_ell hq_cd hu_cd hpde
  let b₀ : ContDiffBump (0 : Coordinates d) := ⟨1 / 8, 3 / 16, by norm_num, by norm_num⟩
  let η₀ : Coordinates d → ℝ := b₀
  have hη₀_cd : ContDiff ℝ ∞ η₀ := b₀.contDiff
  let v : Coordinates d → ℝ := fun y => if ‖y‖ < 1 / 4 then η₀ y * u y else 0
  have hη₀_zero : ∀ y, 3 / 16 ≤ ‖y‖ → η₀ y = 0 := by
    intro y hy
    by_contra hne
    have hmem : y ∈ Function.support η₀ := hne
    rw [b₀.support_eq, mem_ball_zero_iff] at hmem
    change ‖y‖ < 3 / 16 at hmem
    linarith
  have hv_eq_all : ∀ y, v y = η₀ y * u y := by
    intro y
    by_cases hlt : ‖y‖ < 1 / 4
    · simp only [v, hlt, ↓reduceIte]
    · simp only [v, hlt, ↓reduceIte, hη₀_zero y (by linarith), zero_mul]
  have hv_cd : ContDiff ℝ 2 v := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : ‖y‖ < 1 / 4
    · have hev : v =ᶠ[𝓝 y] fun z => η₀ z * u z := Eventually.of_forall hv_eq_all
      exact ((hη₀_cd.contDiffAt.of_le two_le_smooth_top).mul
        (hu_cd y (by rw [mem_ball_zero_iff]; linarith))).congr_of_eventuallyEq hev
    · have hgt : 3 / 16 < ‖y‖ := by linarith
      have hopen : IsOpen {z : Coordinates d | 3 / 16 < ‖z‖} :=
        isOpen_lt continuous_const continuous_norm
      have hev : v =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hgt] with z hz
        rw [hv_eq_all, hη₀_zero z (le_of_lt hz), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hv_supp : HasCompactSupport v := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Coordinates d) (3 / 16)) ?_
    intro y hy
    rw [mem_closedBall_zero_iff]
    by_contra hgt
    exact hy (by rw [hv_eq_all, hη₀_zero y (by linarith), zero_mul])
  have hv_on_ball : ∀ y ∈ Metric.ball (0 : Coordinates d) (1 / 8), v y = u y := by
    intro y hy
    rw [hv_eq_all]
    dsimp [η₀]
    rw [b₀.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
  refine ⟨v, hv_cd, hv_supp, hv_on_ball, fun r m => ?_⟩
  obtain ⟨C_r, δ_r, hCr_pos, hδr_pos, hIH_r⟩ := hboot r
  obtain ⟨M₀, hM₀_ge1, hM₀⟩ := exists_sup_diffList_smooth r hη₀_cd
  let N_sp : ℕ := splitsBound r
  let M_r : ℝ := 2 * M₀ ^ 2 * C_r + 2 * ((2 : ℝ) ^ N_sp) * ((N_sp : ℝ) + 1) * M₀ ^ 2 * C_r
  have hMr_pos : 0 < M_r := by dsimp [M_r]; positivity
  let δ : ℝ := min (δ_r / ((r : ℝ) + 1)) (1 / (16 * ((r : ℝ) + 1) ^ 2))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by positivity) (by positivity)
  refine ⟨M_r, δ, hMr_pos, hδ_pos, fun h hh_pos hh_lt => ?_⟩
  let L : List (Fin d × ℝ) := List.replicate r (m, h)
  have hL_len : L.length = r := List.length_replicate
  have hL_ne : ∀ p ∈ L, p.2 ≠ 0 := by
    intro p hp
    rw [List.eq_of_mem_replicate hp]
    exact hh_pos.ne'
  have hL_step_eq : stepSum L = (r : ℝ) * h := by
    rw [stepSum_replicate, abs_of_pos hh_pos]
  have hr_lt_r1 : (r : ℝ) < (r : ℝ) + 1 := lt_add_one _
  have hL_step_δr : stepSum L < δ_r := by
    have h1 : h < δ_r / ((r : ℝ) + 1) := lt_of_lt_of_le hh_lt (min_le_left _ _)
    have h2 : (r : ℝ) * h ≤ ((r : ℝ) + 1) * h :=
      mul_le_mul_of_nonneg_right hr_lt_r1.le hh_pos.le
    have h3 : ((r : ℝ) + 1) * h < δ_r := ( lt_div_iff₀' (by positivity : (0 : ℝ) < (r : ℝ) + 1) ).mp h1
    linarith
  have hL_step_small : stepSum L < 1 / (16 * ((r : ℝ) + 1)) := by
    have h1 : h < 1 / (16 * ((r : ℝ) + 1) ^ 2) := lt_of_lt_of_le hh_lt (min_le_right _ _)
    have h2 : (r : ℝ) * h ≤ ((r : ℝ) + 1) * h :=
      mul_le_mul_of_nonneg_right hr_lt_r1.le hh_pos.le
    have hpos_r1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have h3 : ((r : ℝ) + 1) * h < ((r : ℝ) + 1) * (1 / (16 * ((r : ℝ) + 1) ^ 2)) :=
      mul_lt_mul_of_pos_left h1 hpos_r1
    have h4 : ((r : ℝ) + 1) * (1 / (16 * ((r : ℝ) + 1) ^ 2)) = 1 / (16 * ((r : ℝ) + 1)) := by
      field_simp [hpos_r1.ne']
    linarith
  have hL_step_16 : stepSum L ≤ 1 / 16 := by
    have hge : (16 : ℝ) ≤ 16 * ((r : ℝ) + 1) := by
      have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; linarith
    exact le_trans hL_step_small.le (one_div_le_one_div_of_le (by norm_num) hge)
  have hquarter_add_le_rad : (1 / 4 : ℝ) + stepSum L ≤ radBall r := by
    unfold radBall
    have hpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have hle : 1 / (16 * ((r : ℝ) + 1)) ≤ 1 / (4 * ((r : ℝ) + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  -- `diffList L v` vanishes outside `K_{1/4} := closedBall 0 (1/4)`
  let K_q : Set (Coordinates d) := Metric.closedBall (0 : Coordinates d) (1 / 4)
  let K_r : Set (Coordinates d) := Metric.closedBall (0 : Coordinates d) (radBall r)
  have hzero_off_Kq : ∀ y, y ∉ K_q → diffList L v y = 0 := by
    intro y hy
    rw [mem_closedBall_zero_iff] at hy
    refine diffList_zero_outside_ball L (R₀ := 3 / 16)
      (fun z hz => by rw [hv_eq_all, hη₀_zero z hz, zero_mul]) y (by linarith)
  have heq_Kq : ∫ y, (iterDiffSame m h r v y) ^ 2 = ∫ y in K_q, (diffList L v y) ^ 2 := by
    symm
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      fun y hy => by simp [hzero_off_Kq y hy]
  rw [heq_Kq]
  have hdv_cd : ContDiff ℝ 2 (diffList L v) := contDiff_diffList_global L hv_cd
  have hdv_int_Kq : IntegrableOn (fun y => (diffList L v y) ^ 2) K_q :=
    (hdv_cd.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have huL_int_Kq : IntegrableOn (fun y => (diffList L u y) ^ 2) K_q := by
    have hc : ContinuousOn (diffList L u) K_q := by
      intro y hy
      have hy_le : ‖y‖ ≤ 1 / 4 := by simpa [K_q, mem_closedBall_zero_iff] using hy
      exact (contDiffAt_diffList L hu_cd y (by linarith)).continuousAt.continuousWithinAt
    exact (hc.pow 2).integrableOn_compact (isCompact_closedBall _ _)
  have hu_t_bound : ∀ (M_list : List (Fin d × ℝ)) (v_sh : Coordinates d),
      M_list.length ≤ r → (∀ p ∈ M_list, p.2 ≠ 0) →
      stepSum M_list < δ_r → stepSum M_list ≤ 1 / 16 →
      (1 / 4 : ℝ) + ‖v_sh‖ ≤ radBall r →
      IntegrableOn (fun y => (diffList M_list u (y + v_sh)) ^ 2) K_q ∧
      ∫ y in K_q, (diffList M_list u (y + v_sh)) ^ 2 ≤ C_r := by
    intro M_list v_sh hM_len hM_ne hM_δ hM_16 hv_rad
    have hrad_le : radBall r ≤ 1 / 2 := radBall_le_half r
    have hKr_int : IntegrableOn (fun z => (diffList M_list u z) ^ 2) K_r := by
      have hc : ContinuousOn (diffList M_list u) K_r := by
        intro z hz
        have hz_le : ‖z‖ ≤ radBall r := by simpa [K_r, mem_closedBall_zero_iff] using hz
        exact (contDiffAt_diffList M_list hu_cd z (by linarith)).continuousAt.continuousWithinAt
      exact (hc.pow 2).integrableOn_compact (isCompact_closedBall _ _)
    have hKq_int : IntegrableOn (fun y => (diffList M_list u (y + v_sh)) ^ 2) K_q := by
      have hc : ContinuousOn (fun y => diffList M_list u (y + v_sh)) K_q := by
        intro y hy
        have hy_le : ‖y‖ ≤ 1 / 4 := by simpa [K_q, mem_closedBall_zero_iff] using hy
        have htri := norm_add_le y v_sh
        exact ((contDiffAt_shift v_sh
          (contDiffAt_diffList M_list hu_cd (y + v_sh) (by linarith))).continuousAt).continuousWithinAt
      exact (hc.pow 2).integrableOn_compact (isCompact_closedBall _ _)
    refine ⟨hKq_int, ?_⟩
    have htrans := integral_sq_translate_ball_le v_sh hv_rad hKr_int
    have hIH_M := hIH_r M_list hM_len hM_ne hM_δ
    have h1 : 0 ≤ ∑ i : Fin d, ∫ z in K_r, (pderiv i (diffList M_list u) z) ^ 2 :=
      Finset.sum_nonneg fun i _ =>
        MeasureTheory.setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ i : Fin d, ∑ k : Fin d, ∫ z in K_r, (pderiv i (pderiv k (diffList M_list u)) z) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
        MeasureTheory.setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ => sq_nonneg _
    linarith
  have huL_Kq : ∫ y in K_q, (diffList L u y) ^ 2 ≤ C_r := by
    have h0 := (hu_t_bound L 0 (le_of_eq hL_len) hL_ne hL_step_δr hL_step_16
      (by simp; linarith [radBall_gt_quarter r])).2
    simpa using h0
  have hsp_Kq : ∀ t ∈ properSplits L,
      IntegrableOn (fun y => (diffList t.1 η₀ y * diffList t.2.1 u (y + t.2.2)) ^ 2) K_q ∧
      ∫ y in K_q, (diffList t.1 η₀ y * diffList t.2.1 u (y + t.2.2)) ^ 2 ≤ M₀ ^ 2 * C_r := by
    intro t ht
    obtain ⟨ht1_len, ht2_lt, ht1_mem, ht2_mem, ht1_step, ht2_step, ht_norm⟩ :=
      properSplits_spec L t ht
    have ht1_le_r : t.1.length ≤ r := ht1_len.trans (le_of_eq hL_len)
    have ht2_le_r : t.2.1.length ≤ r := (le_of_lt ht2_lt).trans (le_of_eq hL_len)
    have ht1_ne : ∀ p ∈ t.1, p.2 ≠ 0 := fun p hp => hL_ne p (ht1_mem p hp)
    have ht2_ne : ∀ p ∈ t.2.1, p.2 ≠ 0 := fun p hp => hL_ne p (ht2_mem p hp)
    have ht2_δ : stepSum t.2.1 < δ_r := lt_of_le_of_lt ht2_step hL_step_δr
    have ht2_16 : stepSum t.2.1 ≤ 1 / 16 := ht2_step.trans hL_step_16
    have hv_rad : (1 / 4 : ℝ) + ‖t.2.2‖ ≤ radBall r := by
      have : ‖t.2.2‖ ≤ stepSum L := le_trans (le_add_of_nonneg_right (stepSum_nonneg _)) ht_norm
      linarith
    have hut := hu_t_bound t.2.1 t.2.2 ht2_le_r ht2_ne ht2_δ ht2_16 hv_rad
    have hc_prod : ContinuousOn (fun y => diffList t.1 η₀ y * diffList t.2.1 u (y + t.2.2)) K_q := by
      refine ((contDiff_diffList_global t.1 hη₀_cd).continuous.continuousOn).mul ?_
      intro y hy
      have hy_le : ‖y‖ ≤ 1 / 4 := by simpa [K_q, mem_closedBall_zero_iff] using hy
      have hrad_le : radBall r ≤ 1 / 2 := radBall_le_half r
      have htri := norm_add_le y t.2.2
      exact ((contDiffAt_shift t.2.2
        (contDiffAt_diffList t.2.1 hu_cd (y + t.2.2) (by linarith))).continuousAt).continuousWithinAt
    have hint_prod : IntegrableOn (fun y => (diffList t.1 η₀ y * diffList t.2.1 u (y + t.2.2)) ^ 2) K_q :=
      (hc_prod.pow 2).integrableOn_compact (isCompact_closedBall _ _)
    refine ⟨hint_prod, ?_⟩
    calc
      ∫ y in K_q, (diffList t.1 η₀ y * diffList t.2.1 u (y + t.2.2)) ^ 2
          ≤ ∫ y in K_q, M₀ ^ 2 * (diffList t.2.1 u (y + t.2.2)) ^ 2 := by
            refine MeasureTheory.setIntegral_mono_on hint_prod (hut.1.const_mul _)
              isClosed_closedBall.measurableSet fun y hy => ?_
            rw [mul_pow]
            have hy_le : ‖y‖ ≤ 1 / 4 := by simpa [K_q, mem_closedBall_zero_iff] using hy
            have hη_le : |diffList t.1 η₀ y| ≤ M₀ :=
              hM₀ t.1 ht1_le_r ht1_ne y (by linarith [ht1_step, hL_step_16])
            have hη_sq : (diffList t.1 η₀ y) ^ 2 ≤ M₀ ^ 2 := by
              rw [← sq_abs (diffList t.1 η₀ y), ← sq_abs M₀,
                  abs_of_nonneg (le_trans zero_le_one hM₀_ge1)]
              exact pow_le_pow_left₀ (abs_nonneg _) hη_le 2
            exact mul_le_mul_of_nonneg_right hη_sq (sq_nonneg _)
      _ = M₀ ^ 2 * ∫ y in K_q, (diffList t.2.1 u (y + t.2.2)) ^ 2 :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ M₀ ^ 2 * C_r := mul_le_mul_of_nonneg_left hut.2 (sq_nonneg _)
  have hlist_sp := setIntegral_list_sum (K := K_q) (properSplits L)
    (fun t y => (diffList t.1 η₀ y * diffList t.2.1 u (y + t.2.2)) ^ 2)
    (fun t ht => (hsp_Kq t ht).1)
  have hsp_len : (properSplits L).length ≤ N_sp := by
    have h1 := properSplits_length_le L
    rwa [hL_len] at h1
  have hpt_Kq : ∀ y ∈ K_q, (diffList L v y) ^ 2 ≤
      2 * M₀ ^ 2 * (diffList L u y) ^ 2 +
      2 * ((2 : ℝ) ^ N_sp) * ((properSplits L).map fun t =>
        (diffList t.1 η₀ y * diffList t.2.1 u (y + t.2.2)) ^ 2).sum := by
    intro y hy
    have hv_fun : v = fun z => η₀ z * u z := funext hv_eq_all
    rw [hv_fun, diffList_mul L η₀ u y]
    let X1 := η₀ y * diffList L u y
    let X2 := ((properSplits L).map fun t => diffList t.1 η₀ y * diffList t.2.1 u (y + t.2.2)).sum
    have h2sq : (X1 + X2) ^ 2 ≤ 2 * X1 ^ 2 + 2 * X2 ^ 2 := by
      have : 0 ≤ (X1 - X2) ^ 2 := sq_nonneg _; nlinarith
    have hy_le : ‖y‖ ≤ 1 / 4 := by simpa [K_q, mem_closedBall_zero_iff] using hy
    have hη₀_le : |η₀ y| ≤ M₀ :=
      hM₀ [] (Nat.zero_le r) (by simp) y (by simp [stepSum]; linarith)
    have hX1 : X1 ^ 2 ≤ M₀ ^ 2 * (diffList L u y) ^ 2 := by
      dsimp [X1]; rw [mul_pow]
      have hη_sq : (η₀ y) ^ 2 ≤ M₀ ^ 2 := by
        rw [← sq_abs (η₀ y), ← sq_abs M₀, abs_of_nonneg (le_trans zero_le_one hM₀_ge1)]
        exact pow_le_pow_left₀ (abs_nonneg _) hη₀_le 2
      exact mul_le_mul_of_nonneg_right hη_sq (sq_nonneg _)
    have hpow_mono : ((2 : ℝ) ^ (properSplits L).length) ≤ (2 : ℝ) ^ N_sp :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hsp_len
    have hX2 : X2 ^ 2 ≤ ((2 : ℝ) ^ N_sp) *
        ((properSplits L).map fun t => (diffList t.1 η₀ y * diffList t.2.1 u (y + t.2.2)) ^ 2).sum := by
      refine (sq_list_sum_le (properSplits L) _).trans ?_
      refine mul_le_mul_of_nonneg_right hpow_mono ?_
      clear h2sq
      induction (properSplits L) with
      | nil => simp
      | cons s ss ihs => simp; linarith [sq_nonneg (diffList s.1 η₀ y * diffList s.2.1 u (y + s.2.2))]
    linarith
  have hmaj_Kq_int : IntegrableOn (fun y =>
      2 * M₀ ^ 2 * (diffList L u y) ^ 2 +
      2 * ((2 : ℝ) ^ N_sp) * ((properSplits L).map fun t =>
        (diffList t.1 η₀ y * diffList t.2.1 u (y + t.2.2)) ^ 2).sum) K_q :=
    (huL_int_Kq.const_mul _).add (hlist_sp.1.const_mul _)
  calc
    ∫ y in K_q, (diffList L v y) ^ 2
        ≤ ∫ y in K_q, (2 * M₀ ^ 2 * (diffList L u y) ^ 2 +
            2 * ((2 : ℝ) ^ N_sp) * ((properSplits L).map fun t =>
              (diffList t.1 η₀ y * diffList t.2.1 u (y + t.2.2)) ^ 2).sum) :=
          MeasureTheory.setIntegral_mono_on hdv_int_Kq hmaj_Kq_int
            isClosed_closedBall.measurableSet hpt_Kq
    _ = 2 * M₀ ^ 2 * (∫ y in K_q, (diffList L u y) ^ 2) +
        2 * ((2 : ℝ) ^ N_sp) * ((properSplits L).map fun t =>
          ∫ y in K_q, (diffList t.1 η₀ y * diffList t.2.1 u (y + t.2.2)) ^ 2).sum := by
          rw [MeasureTheory.integral_add (huL_int_Kq.const_mul _) (hlist_sp.1.const_mul _),
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hlist_sp.2]
    _ ≤ M_r := by
          have h1 : 2 * M₀ ^ 2 * (∫ y in K_q, (diffList L u y) ^ 2) ≤ 2 * M₀ ^ 2 * C_r :=
            mul_le_mul_of_nonneg_left huL_Kq (by positivity)
          have hlen_le : ((properSplits L).length : ℝ) ≤ (N_sp : ℝ) + 1 := by
            have : ((properSplits L).length : ℝ) ≤ (N_sp : ℝ) := by exact_mod_cast hsp_len
            linarith
          have h2_list : ((properSplits L).map fun t =>
              ∫ y in K_q, (diffList t.1 η₀ y * diffList t.2.1 u (y + t.2.2)) ^ 2).sum ≤
              ((N_sp : ℝ) + 1) * (M₀ ^ 2 * C_r) := by
            refine (list_sum_le_length_mul (by positivity) (properSplits L) _
              (fun t ht => (hsp_Kq t ht).2)).trans ?_
            exact mul_le_mul_of_nonneg_right hlen_le (by positivity)
          have h2 : 2 * ((2 : ℝ) ^ N_sp) * ((properSplits L).map fun t =>
              ∫ y in K_q, (diffList t.1 η₀ y * diffList t.2.1 u (y + t.2.2)) ^ 2).sum ≤
              2 * ((2 : ℝ) ^ N_sp) * ((N_sp : ℝ) + 1) * M₀ ^ 2 * C_r := by
            have hm := mul_le_mul_of_nonneg_left h2_list (show 0 ≤ 2 * ((2 : ℝ) ^ N_sp) by positivity)
            linarith [show 2 * ((2 : ℝ) ^ N_sp) * (((N_sp : ℝ) + 1) * (M₀ ^ 2 * C_r)) =
              2 * ((2 : ℝ) ^ N_sp) * ((N_sp : ℝ) + 1) * M₀ ^ 2 * C_r by ring]
          dsimp [M_r]
          linarith

/- ## Module 4: Part4_FourierInversionSmooth.lean -/

/- ### Elementary Power-of-Sum Inequality `(1 + ∑ a_i)^N ≤ 2^(|s|*N) * (1 + ∑ a_i^N)` -/

lemma add_pow_le_two_pow_mul {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (N : ℕ) :
    (A + B) ^ N ≤ (2 : ℝ) ^ N * (A ^ N + B ^ N) := by
  rcases le_total A B with h | h
  · calc
      (A + B) ^ N ≤ (2 * B) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      _ = (2 : ℝ) ^ N * B ^ N := mul_pow 2 B N
      _ ≤ (2 : ℝ) ^ N * (A ^ N + B ^ N) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hA N)) (by positivity)
  · calc
      (A + B) ^ N ≤ (2 * A) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      _ = (2 : ℝ) ^ N * A ^ N := mul_pow 2 A N
      _ ≤ (2 : ℝ) ^ N * (A ^ N + B ^ N) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hB N)) (by positivity)

lemma one_add_sum_pow_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (N : ℕ) :
    (1 + ∑ i ∈ s, a i) ^ N ≤ ((2 : ℝ) ^ (s.card * N)) * (1 + ∑ i ∈ s, (a i) ^ N) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      have haj : 0 ≤ a j := ha j (Finset.mem_insert_self j s)
      have has : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
      have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg has
      have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (s.card * N) :=
        one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
      have hsplit : 1 + (a j + ∑ i ∈ s, a i) = a j + (1 + ∑ i ∈ s, a i) := by ring
      rw [hsplit]
      calc
        (a j + (1 + ∑ i ∈ s, a i)) ^ N
            ≤ (2 : ℝ) ^ N * ((a j) ^ N + (1 + ∑ i ∈ s, a i) ^ N) :=
              add_pow_le_two_pow_mul haj (by linarith [hsum_nonneg]) N
        _ ≤ (2 : ℝ) ^ N * ((a j) ^ N + ((2 : ℝ) ^ (s.card * N)) * (1 + ∑ i ∈ s, (a i) ^ N)) :=
              mul_le_mul_of_nonneg_left (add_le_add le_rfl (ih has)) (by positivity)
        _ ≤ (2 : ℝ) ^ N * (((2 : ℝ) ^ (s.card * N)) * (a j) ^ N +
              ((2 : ℝ) ^ (s.card * N)) * (1 + ∑ i ∈ s, (a i) ^ N)) := by
              refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
              simpa using mul_le_mul_of_nonneg_right hpow_ge1 (pow_nonneg haj N)
        _ = ((2 : ℝ) ^ ((s.card + 1) * N)) * (1 + ((a j) ^ N + ∑ i ∈ s, (a i) ^ N)) := by
              rw [Nat.add_mul, one_mul, pow_add]
              ring

/- ### Plancherel Inequality on `C_c^0(Ambient d, ℂ)` via Mollification + Schwartz Plancherel + Fatou -/

def bMollV {d : ℕ} (n : ℕ) : ContDiffBump (0 : Ambient d) :=
  ⟨1 / (16 * ((n : ℝ) + 1)), 1 / (8 * ((n : ℝ) + 1)),
   by positivity,
   by
     rw [div_lt_div_iff₀ (by positivity) (by positivity)]
     linarith⟩

def mollifyV {d : ℕ} (n : ℕ) (g : Ambient d → ℂ) : Ambient d → ℂ :=
  (bMollV (d := d) n).normed volume ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ), volume] g

lemma tendsto_bMollV_rOut {d : ℕ} :
    Tendsto (fun n : ℕ => (bMollV (d := d) n).rOut) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ => 8 * ((n : ℝ) + 1)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 8) h1
  have h3 : Tendsto (fun n : ℕ => (8 * ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h2
  simpa [bMollV, one_div] using h3

lemma lintegral_fourier_norm_sq_le {d : ℕ} {g : Ambient d → ℂ}
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    ∫⁻ ξ : Ambient d, ENNReal.ofReal (‖𝓕 g ξ‖ ^ 2) ≤
      ENNReal.ofReal (∫ x : Ambient d, ‖g x‖ ^ 2) := by
  obtain ⟨R_g, hRg_sub⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : Ambient d)
  let R₀ : ℝ := max R_g 1 + 1
  have htsupp_g : tsupport g ⊆ Metric.closedBall (0 : Ambient d) (max R_g 1) :=
    hRg_sub.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨C_g, hCg⟩ := hg_supp.exists_bound_of_continuous hg_cont
  let M_g : ℝ := max C_g 0
  have hMg_bound : ∀ x : Ambient d, ‖g x‖ ≤ M_g :=
    fun x => (hCg x).trans (le_max_left C_g 0)
  let K₀ : Set (Ambient d) := Metric.closedBall (0 : Ambient d) R₀
  have hgn_cd : ∀ n : ℕ, ContDiff ℝ ∞ (mollifyV n g) := fun n =>
    HasCompactSupport.contDiff_convolution_left (lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
      ((bMollV (d := d) n).hasCompactSupport_normed (μ := volume))
      ((bMollV (d := d) n).contDiff_normed (μ := volume)) hg_cont.locallyIntegrable
  have hgn_tsupp : ∀ n : ℕ, tsupport (mollifyV n g) ⊆ K₀ := by
    intro n
    refine closure_minimal ?_ (isCompact_closedBall (0 : Ambient d) R₀).isClosed
    intro x hx
    have hsub := support_convolution_subset (L := (lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)) (μ := volume)
      (f := (bMollV (d := d) n).normed volume) (g := g) hx
    rcases Set.mem_add.mp hsub with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rw [(bMollV (d := d) n).support_normed_eq, mem_ball_zero_iff] at hx₁
    have hrOut_le : (bMollV (d := d) n).rOut ≤ 1 := by
      change 1 / (8 * ((n : ℝ) + 1)) ≤ 1
      have hge : (1 : ℝ) ≤ 8 * ((n : ℝ) + 1) := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
      simpa using one_div_le_one_div_of_le zero_lt_one hge
    have hx₂_le : ‖x₂‖ ≤ max R_g 1 := by
      simpa [mem_closedBall_zero_iff] using htsupp_g (subset_tsupport g hx₂)
    rw [mem_closedBall_zero_iff]
    calc
      ‖x₁ + x₂‖ ≤ ‖x₁‖ + ‖x₂‖ := norm_add_le x₁ x₂
      _ ≤ R₀ := by dsimp [R₀]; linarith
  have hgn_supp : ∀ n : ℕ, HasCompactSupport (mollifyV n g) := fun n =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Ambient d) R₀)
      ((subset_tsupport _).trans (hgn_tsupp n))
  have hgn_zero_off : ∀ n : ℕ, ∀ x, x ∉ K₀ → mollifyV n g x = 0 := fun n x hx =>
    image_eq_zero_of_notMem_tsupport fun hm => hx (hgn_tsupp n hm)
  have hgn_norm_le : ∀ n : ℕ, ∀ x : Ambient d, ‖mollifyV n g x‖ ≤ 3 * M_g := by
    intro n x
    have hdist : dist (mollifyV n g x) (g x) ≤ 2 * M_g := by
      refine ContDiffBump.dist_normed_convolution_le hg_cont.aestronglyMeasurable fun y _ => ?_
      rw [dist_eq_norm]
      calc
        ‖g y - g x‖ ≤ ‖g y‖ + ‖g x‖ := norm_sub_le _ _
        _ ≤ M_g + M_g := add_le_add (hMg_bound y) (hMg_bound x)
        _ = 2 * M_g := by ring
    rw [dist_eq_norm] at hdist
    have htri : ‖mollifyV n g x‖ ≤ ‖mollifyV n g x - g x‖ + ‖g x‖ := by
      simpa using norm_add_le (mollifyV n g x - g x) (g x)
    linarith [hMg_bound x]
  have hgn_tendsto : ∀ x : Ambient d, Tendsto (fun n => mollifyV n g x) atTop (𝓝 (g x)) :=
    fun x => ContDiffBump.convolution_tendsto_right_of_continuous tendsto_bMollV_rOut hg_cont x
  -- Pointwise convergence `𝓕 (mollifyV n g) ξ → 𝓕 g ξ` by Dominated Convergence on `K₀`
  have hFgn_tendsto : ∀ ξ : Ambient d,
      Tendsto (fun n => 𝓕 (mollifyV n g) ξ) atTop (𝓝 (𝓕 g ξ)) := by
    intro ξ
    simp only [Real.fourier_eq]
    let bound1 : Ambient d → ℝ := K₀.indicator (fun _ => 3 * M_g)
    have hb1_int : Integrable bound1 := by
      rw [integrable_indicator_iff isClosed_closedBall.measurableSet]
      exact integrableOn_const (hs := measure_closedBall_lt_top.ne)
    refine MeasureTheory.tendsto_integral_of_dominated_convergence bound1
      (fun n => ?_) hb1_int (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · have hc : Continuous (fun x : Ambient d => Real.fourierChar (-inner ℝ x ξ) • mollifyV n g x) :=
        (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul
          (hgn_cd n).continuous
      exact hc.aestronglyMeasurable
    · rw [Circle.norm_smul]
      by_cases hx : x ∈ K₀
      · simp only [bound1, Set.indicator_of_mem hx]
        exact hgn_norm_le n x
      · simp only [bound1, Set.indicator_of_notMem hx, hgn_zero_off n x hx, norm_zero, le_rfl]
    · exact (hgn_tendsto x).const_smul (Real.fourierChar (-inner ℝ x ξ))
  -- `∫ ‖mollifyV n g x‖^2 → ∫ ‖g x‖^2` by Dominated Convergence on `K₀`
  have hL2_tendsto :
      Tendsto (fun n => ∫ x : Ambient d, ‖mollifyV n g x‖ ^ 2) atTop
        (𝓝 (∫ x : Ambient d, ‖g x‖ ^ 2)) := by
    let bound2 : Ambient d → ℝ := K₀.indicator (fun _ => (3 * M_g) ^ 2)
    have hb2_int : Integrable bound2 := by
      rw [integrable_indicator_iff isClosed_closedBall.measurableSet]
      exact integrableOn_const (hs := measure_closedBall_lt_top.ne)
    refine MeasureTheory.tendsto_integral_of_dominated_convergence bound2
      (fun n => (((hgn_cd n).continuous.norm.pow 2).aestronglyMeasurable)) hb2_int
      (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ((hgn_tendsto x).norm.pow 2))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ K₀
    · simp only [bound2, Set.indicator_of_mem hx]
      exact pow_le_pow_left₀ (norm_nonneg _) (hgn_norm_le n x) 2
    · simp only [bound2, Set.indicator_of_notMem hx, hgn_zero_off n x hx, norm_zero, sq, mul_zero, le_rfl]
  -- Schwartz Plancherel identity at each `n`
  have hplanch_n : ∀ n : ℕ,
      ∫⁻ ξ : Ambient d, ENNReal.ofReal (‖𝓕 (mollifyV n g) ξ‖ ^ 2) =
        ENNReal.ofReal (∫ x : Ambient d, ‖mollifyV n g x‖ ^ 2) := by
    intro n
    let Sn : 𝓢(Ambient d, ℂ) := (hgn_supp n).toSchwartzMap (hgn_cd n)
    let FSn : 𝓢(Ambient d, ℂ) := 𝓕 Sn
    have hcoe : (Sn : Ambient d → ℂ) = mollifyV n g := rfl
    have hFSn_coe : (FSn : Ambient d → ℂ) = 𝓕 (mollifyV n g) := by
      dsimp only [FSn]
      rw [SchwartzMap.fourier_coe, hcoe]
    have hFSn_sq_int : Integrable (fun ξ : Ambient d => ‖𝓕 (mollifyV n g) ξ‖ ^ 2) := by
      rw [← hFSn_coe]
      let C_n : ℝ := ‖Sn.toLp 1‖
      refine ((FSn.integrable.norm).const_mul C_n).mono'
        ((FSn.continuous.norm.pow 2).aestronglyMeasurable)
        (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_fourier_apply_le_toLp_one Sn ξ)
        (norm_nonneg _)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hFSn_sq_int
          (Eventually.of_forall fun _ => sq_nonneg _)]
    have hpl : ∫ ξ : Ambient d, ‖FSn ξ‖ ^ 2 = ∫ x : Ambient d, ‖Sn x‖ ^ 2 :=
      SchwartzMap.integral_norm_sq_fourier Sn
    simp_rw [hFSn_coe, hcoe] at hpl
    rw [hpl]
  -- Fatou's Lemma on `ξ` as `n → ∞`
  have hFg_meas : ∀ n : ℕ, AEMeasurable (fun ξ : Ambient d => ENNReal.ofReal (‖𝓕 (mollifyV n g) ξ‖ ^ 2)) := by
    intro n
    have hgn_int : Integrable (mollifyV n g) :=
      (hgn_cd n).continuous.integrable_of_hasCompactSupport (hgn_supp n)
    have hF_cont : Continuous (𝓕 (mollifyV n g)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hgn_int
    exact (ENNReal.continuous_ofReal.comp (hF_cont.norm.pow 2)).aemeasurable
  have hliminf_pt : ∀ ξ : Ambient d,
      ENNReal.ofReal (‖𝓕 g ξ‖ ^ 2) =
        Filter.liminf (fun n => ENNReal.ofReal (‖𝓕 (mollifyV n g) ξ‖ ^ 2)) atTop := by
    intro ξ
    symm
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (((hFgn_tendsto ξ).norm).pow 2)).liminf_eq
  calc
    ∫⁻ ξ : Ambient d, ENNReal.ofReal (‖𝓕 g ξ‖ ^ 2)
        = ∫⁻ ξ : Ambient d, Filter.liminf
            (fun n => ENNReal.ofReal (‖𝓕 (mollifyV n g) ξ‖ ^ 2)) atTop := by
          simp_rw [← hliminf_pt]
    _ ≤ Filter.liminf (fun n => ∫⁻ ξ : Ambient d, ENNReal.ofReal (‖𝓕 (mollifyV n g) ξ‖ ^ 2)) atTop :=
          MeasureTheory.lintegral_liminf_le' hFg_meas
    _ = Filter.liminf (fun n => ENNReal.ofReal (∫ x : Ambient d, ‖mollifyV n g x‖ ^ 2)) atTop := by
          simp_rw [hplanch_n]
    _ = ENNReal.ofReal (∫ x : Ambient d, ‖g x‖ ^ 2) :=
          ((ENNReal.continuous_ofReal.tendsto _).comp hL2_tendsto).liminf_eq

/- ### Iterated Finite Differences on `Ambient d` and Fourier Multiplier Formula -/

def eBasisV {d : ℕ} (m : Fin d) : Ambient d :=
  WithLp.toLp 2 (coordinateVector m)

lemma inner_smul_eBasisV {d : ℕ} (m : Fin d) (h : ℝ) (ξ : Ambient d) :
    inner ℝ (h • eBasisV m) ξ = h * ξ.ofLp m := by
  rw [real_inner_smul_left, EuclideanSpace.inner_eq_star_dotProduct]
  simp [eBasisV, coordinateVector, dotProduct, Pi.single_apply]

def diffStepV {d : ℕ} (m : Fin d) (h : ℝ) (g : Ambient d → ℂ) (x : Ambient d) : ℂ :=
  (g (x + h • eBasisV m) - g x) / (h : ℂ)

def iterDiffV {d : ℕ} (m : Fin d) (h : ℝ) : ℕ → (Ambient d → ℂ) → Ambient d → ℂ
  | 0, g => g
  | r + 1, g => diffStepV m h (iterDiffV m h r g)

lemma iterDiffV_continuous_supp {d : ℕ} (m : Fin d) (h : ℝ) :
    ∀ (r : ℕ) {g : Ambient d → ℂ}, Continuous g → HasCompactSupport g →
      Continuous (iterDiffV m h r g) ∧ HasCompactSupport (iterDiffV m h r g)
  | 0, _, hg_c, hg_s => ⟨hg_c, hg_s⟩
  | r + 1, g, hg_c, hg_s => by
      obtain ⟨hc, hs⟩ := iterDiffV_continuous_supp m h r hg_c hg_s
      let f := iterDiffV m h r g
      let f_sh : Ambient d → ℂ := fun x => f (x + h • eBasisV m)
      have hc_sh : Continuous f_sh :=
        hc.comp (continuous_id.add continuous_const)
      have hs_sh : HasCompactSupport f_sh :=
        hs.comp_homeomorph (Homeomorph.addRight (h • eBasisV m))
      have hc_next : Continuous (diffStepV m h f) :=
        (hc_sh.sub hc).div_const (h : ℂ)
      obtain ⟨R_a, hRa⟩ := hs_sh.isCompact.isBounded.subset_closedBall (0 : Ambient d)
      obtain ⟨R_b, hRb⟩ := hs.isCompact.isBounded.subset_closedBall (0 : Ambient d)
      have hs_next : HasCompactSupport (diffStepV m h f) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : Ambient d) (max R_a R_b)) ?_
        intro x hx
        by_contra hnot
        have hx_a : x ∉ tsupport f_sh := fun hm =>
          hnot (Metric.closedBall_subset_closedBall (le_max_left R_a R_b) (hRa hm))
        have hx_b : x ∉ tsupport f := fun hm =>
          hnot (Metric.closedBall_subset_closedBall (le_max_right R_a R_b) (hRb hm))
        have h0a : f_sh x = 0 := image_eq_zero_of_notMem_tsupport hx_a
        have h0b : f x = 0 := image_eq_zero_of_notMem_tsupport hx_b
        exact hx (by simp [diffStepV, f_sh, h0a, h0b])
      exact ⟨hc_next, hs_next⟩

lemma fourier_diffStepV {d : ℕ} (m : Fin d) {h : ℝ} {g : Ambient d → ℂ}
    (hg_int : Integrable g) (ξ : Ambient d) :
    𝓕 (diffStepV m h g) ξ =
      ((Complex.exp (↑(2 * Real.pi * (h * ξ.ofLp m)) * Complex.I) - 1) / (h : ℂ)) * 𝓕 g ξ := by
  have hsh_eq : (fun x : Ambient d => g (x + h • eBasisV m)) = (g ∘ fun x => x + h • eBasisV m) := rfl
  have hsh_int : Integrable (fun x : Ambient d => g (x + h • eBasisV m)) :=
    hg_int.comp_add_right (h • eBasisV m)
  have hdiff_eq : diffStepV m h g =
      ((h : ℂ)⁻¹ • ((fun x : Ambient d => g (x + h • eBasisV m)) + (-1 : ℂ) • g)) := by
    ext x
    simp [diffStepV, div_eq_inv_mul, sub_eq_add_neg]
  have hL_cont : Continuous (fun p : Ambient d × Ambient d => innerₗ (Ambient d) p.1 p.2) :=
    continuous_fst.inner continuous_snd
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (Ambient d)) (diffStepV m h g) ξ = _
  rw [hdiff_eq,
      VectorFourier.fourierIntegral_const_smul,
      Pi.smul_apply,
      VectorFourier.fourierIntegral_add Real.continuous_fourierChar hL_cont
        hsh_int (hg_int.smul (-1 : ℂ)),
      Pi.add_apply,
      VectorFourier.fourierIntegral_const_smul,
      Pi.smul_apply,
      hsh_eq,
      VectorFourier.fourierIntegral_comp_add_right]
  change (h : ℂ)⁻¹ * ((Real.fourierChar (inner ℝ (h • eBasisV m) ξ) : ℂ) * 𝓕 g ξ + (-1 : ℂ) * 𝓕 g ξ) = _
  rw [Real.fourierChar_apply, inner_smul_eBasisV]
  ring

lemma fourier_iterDiffV {d : ℕ} (m : Fin d) (h : ℝ) :
    ∀ (r : ℕ) {g : Ambient d → ℂ}, Continuous g → HasCompactSupport g → ∀ ξ : Ambient d,
      𝓕 (iterDiffV m h r g) ξ =
        (((Complex.exp (↑(2 * Real.pi * (h * ξ.ofLp m)) * Complex.I) - 1) / (h : ℂ)) ^ r) * 𝓕 g ξ
  | 0, _, _, _, _ => by simp [iterDiffV]
  | r + 1, g, hg_c, hg_s, ξ => by
      obtain ⟨hc_r, hs_r⟩ := iterDiffV_continuous_supp m h r hg_c hg_s
      have hint_r : Integrable (iterDiffV m h r g) := hc_r.integrable_of_hasCompactSupport hs_r
      simp only [iterDiffV]
      rw [fourier_diffStepV m hint_r ξ, fourier_iterDiffV m h r hg_c hg_s ξ, pow_succ']
      ring

lemma iterDiffV_coe_eq {d : ℕ} (m : Fin d) (h : ℝ) (v : Coordinates d → ℝ) :
    ∀ (r : ℕ) (x : Ambient d),
      iterDiffV m h r (fun z : Ambient d => (v z.ofLp : ℂ)) x =
        ((iterDiffSame m h r v x.ofLp : ℝ) : ℂ)
  | 0, x => by simp [iterDiffV, iterDiffSame, diffList]
  | r + 1, x => by
      have ih := iterDiffV_coe_eq m h v r
      have hsh : (x + h • eBasisV m).ofLp = x.ofLp + h • coordinateVector m := rfl
      simp only [iterDiffV, diffStepV, ih, hsh, iterDiffSame, List.replicate_succ, diffList, diffStep]
      push_cast
      rfl

/- ### Smoothness from Uniform `L²` Iterated Difference Bounds via Fourier Inversion -/

theorem contDiff_top_of_uniform_iterDiffSame_L2 {d : ℕ} (hd1 : 1 ≤ d)
    (v : Coordinates d → ℝ) (hv_cd : ContDiff ℝ 2 v) (hv_supp : HasCompactSupport v)
    (hv_diff : ∀ (r : ℕ) (m : Fin d), ∃ M_r δ : ℝ, 0 < M_r ∧ 0 < δ ∧
      ∀ h : ℝ, 0 < h → h < δ →
        ∫ y : Coordinates d, (iterDiffSame m h r v y) ^ 2 ≤ M_r) :
    ContDiff ℝ ∞ v := by
  let e_cle := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let vV : Ambient d → ℂ := fun x => (v x.ofLp : ℂ)
  have hvV_cont : Continuous vV :=
    Complex.continuous_ofReal.comp (hv_cd.continuous.comp e_cle.continuous)
  have hvV_supp : HasCompactSupport vV := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hv_supp.isCompact.image e_cle.symm.continuous) ?_
    intro x hx
    refine ⟨x.ofLp, subset_tsupport v fun h0 => hx (by simp [vV, h0]), ?_⟩
    simp [e_cle]
  have hvV_int : Integrable vV := hvV_cont.integrable_of_hasCompactSupport hvV_supp
  have hFvV_cont : Continuous (𝓕 vV) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hvV_int
  -- Step 1: Every directional Fourier moment `|ξ_m|^(2r) * ‖𝓕 vV ξ‖^2` is integrable on `Ambient d`
  have hmoment_int : ∀ (r : ℕ) (m : Fin d),
      Integrable (fun ξ : Ambient d => |ξ.ofLp m| ^ (2 * r) * ‖𝓕 vV ξ‖ ^ 2) := by
    intro r m
    obtain ⟨M_r, δ, hMr_pos, hδ_pos, hbound_r⟩ := hv_diff r m
    let hn : ℕ → ℝ := fun n => δ / (2 * ((n : ℝ) + 1))
    have hhn_pos : ∀ n : ℕ, 0 < hn n := fun n => by dsimp [hn]; positivity
    have hhn_lt : ∀ n : ℕ, hn n < δ := by
      intro n
      dsimp [hn]
      have hden : (1 : ℝ) < 2 * ((n : ℝ) + 1) := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
      exact div_lt_self hδ_pos hden
    have hhn_tendsto : Tendsto hn atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within hn ?_
        (Eventually.of_forall fun n => (hhn_pos n).ne')
      dsimp [hn]
      have h1 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 1)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h0 : Tendsto (fun n : ℕ => δ * (2 * ((n : ℝ) + 1))⁻¹) atTop (𝓝 (δ * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)
      simpa [div_eq_mul_inv] using h0
    -- At each `n`, Plancherel + measure-preserving `toLp` bounds the finite-difference multiplier `L²` integral by `M_r`
    have hlint_n : ∀ n : ℕ,
        ∫⁻ ξ : Ambient d, ENNReal.ofReal
          (‖(Complex.exp (↑(2 * Real.pi * (hn n * ξ.ofLp m)) * Complex.I) - 1) / (hn n : ℂ)‖ ^ (2 * r) *
            ‖𝓕 vV ξ‖ ^ 2) ≤ ENNReal.ofReal M_r := by
      intro n
      obtain ⟨hc_n, hs_n⟩ := iterDiffV_continuous_supp m (hn n) r hvV_cont hvV_supp
      have hpl := lintegral_fourier_norm_sq_le hc_n hs_n
      have hF_eq : ∀ ξ : Ambient d,
          ‖𝓕 (iterDiffV m (hn n) r vV) ξ‖ ^ 2 =
          ‖(Complex.exp (↑(2 * Real.pi * (hn n * ξ.ofLp m)) * Complex.I) - 1) / (hn n : ℂ)‖ ^ (2 * r) *
            ‖𝓕 vV ξ‖ ^ 2 := by
        intro ξ
        rw [fourier_iterDiffV m (hn n) r hvV_cont hvV_supp ξ, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm r 2]
      simp_rw [hF_eq] at hpl
      have hint_V_eq : ∫ x : Ambient d, ‖iterDiffV m (hn n) r vV x‖ ^ 2 =
          ∫ y : Coordinates d, (iterDiffSame m (hn n) r v y) ^ 2 := by
        have hnorm_sq_eq : ∀ x : Ambient d,
            ‖iterDiffV m (hn n) r vV x‖ ^ 2 = (iterDiffSame m (hn n) r v x.ofLp) ^ 2 := by
          intro x
          change ‖iterDiffV m (hn n) r (fun z : Ambient d => (v z.ofLp : ℂ)) x‖ ^ 2 = _
          rw [iterDiffV_coe_eq]
          simp [Real.norm_eq_abs, sq_abs]
        simp_rw [hnorm_sq_eq]
        have hmp := PiLp.volume_preserving_toLp (Fin d)
        have hemb : MeasurableEmbedding (@WithLp.toLp 2 (Fin d → ℝ)) :=
          e_cle.symm.toHomeomorph.measurableEmbedding
        exact (hmp.integral_comp hemb (fun x : Ambient d => (iterDiffSame m (hn n) r v x.ofLp) ^ 2)).symm
      rw [hint_V_eq] at hpl
      exact hpl.trans (ENNReal.ofReal_le_ofReal (hbound_r (hn n) (hhn_pos n) (hhn_lt n)))
    -- Pointwise limit as `n → ∞` via derivative of `t ↦ exp(i * 2π * ξ_m * t)` at `t = 0`
    have hpt_lim : ∀ ξ : Ambient d,
        Tendsto (fun n : ℕ =>
          ENNReal.ofReal
            (‖(Complex.exp (↑(2 * Real.pi * (hn n * ξ.ofLp m)) * Complex.I) - 1) / (hn n : ℂ)‖ ^ (2 * r) *
              ‖𝓕 vV ξ‖ ^ 2))
          atTop
          (𝓝 (ENNReal.ofReal ((2 * Real.pi * |ξ.ofLp m|) ^ (2 * r) * ‖𝓕 vV ξ‖ ^ 2))) := by
      intro ξ
      let freq : ℝ := 2 * Real.pi * ξ.ofLp m
      let E : ℝ → ℂ := fun t => Complex.exp (↑(freq * t) * Complex.I)
      have hderiv : HasDerivAt E (↑freq * Complex.I) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => freq * t) freq 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul freq
        have h2 : HasDerivAt (fun t : ℝ => (↑(freq * t) : ℂ) * Complex.I) (↑freq * Complex.I) 0 :=
          (h1.ofReal_comp).mul_const Complex.I
        have h3 := h2.cexp
        simpa [E] using h3
      have hslope : Tendsto (fun t : ℝ => t⁻¹ • (E t - E 0)) (𝓝[≠] 0) (𝓝 (↑freq * Complex.I)) := by
        simpa only [zero_add] using hderiv.tendsto_slope_zero
      have hcomp := hslope.comp hhn_tendsto
      have hcomp_eq : ((fun t : ℝ => t⁻¹ • (E t - E 0)) ∘ hn) =
          fun n : ℕ => (Complex.exp (↑(2 * Real.pi * (hn n * ξ.ofLp m)) * Complex.I) - 1) / (hn n : ℂ) := by
        ext n
        have harg : freq * hn n = 2 * Real.pi * (hn n * ξ.ofLp m) := by dsimp [freq]; ring
        simp only [Function.comp_apply, E, harg, mul_zero, Complex.ofReal_zero, zero_mul,
          Complex.exp_zero, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
      rw [hcomp_eq] at hcomp
      have hnorm_freq : ‖(↑freq : ℂ) * Complex.I‖ = 2 * Real.pi * |ξ.ofLp m| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        dsimp [freq]
        rw [abs_mul, abs_of_pos Real.two_pi_pos]
      have hnorm_tendsto := ((hcomp.norm).pow (2 * r)).mul_const (‖𝓕 vV ξ‖ ^ 2)
      rw [hnorm_freq] at hnorm_tendsto
      exact (ENNReal.continuous_ofReal.tendsto _).comp hnorm_tendsto
    have hmeas_n : ∀ n : ℕ, AEMeasurable (fun ξ : Ambient d =>
        ENNReal.ofReal
          (‖(Complex.exp (↑(2 * Real.pi * (hn n * ξ.ofLp m)) * Complex.I) - 1) / (hn n : ℂ)‖ ^ (2 * r) *
            ‖𝓕 vV ξ‖ ^ 2)) := by
      intro n
      have hc : Continuous (fun ξ : Ambient d =>
          ENNReal.ofReal
            (‖(Complex.exp (↑(2 * Real.pi * (hn n * ξ.ofLp m)) * Complex.I) - 1) / (hn n : ℂ)‖ ^ (2 * r) *
              ‖𝓕 vV ξ‖ ^ 2)) := by
        refine ENNReal.continuous_ofReal.comp ((Continuous.pow (Continuous.norm ?_) (2 * r)).mul (hFvV_cont.norm.pow 2))
        have hcoord : Continuous (fun ξ : Ambient d => ξ.ofLp m) :=
          (continuous_apply m).comp e_cle.continuous
        exact ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_const.mul hcoord))).mul continuous_const)).sub
          continuous_const).div_const _
      exact hc.aemeasurable
    have hfatou : ∫⁻ ξ : Ambient d, ENNReal.ofReal ((2 * Real.pi * |ξ.ofLp m|) ^ (2 * r) * ‖𝓕 vV ξ‖ ^ 2) ≤
        ENNReal.ofReal M_r := by
      have hlim_eq : ∀ ξ : Ambient d,
          ENNReal.ofReal ((2 * Real.pi * |ξ.ofLp m|) ^ (2 * r) * ‖𝓕 vV ξ‖ ^ 2) =
          Filter.liminf (fun n : ℕ =>
            ENNReal.ofReal
              (‖(Complex.exp (↑(2 * Real.pi * (hn n * ξ.ofLp m)) * Complex.I) - 1) / (hn n : ℂ)‖ ^ (2 * r) *
                ‖𝓕 vV ξ‖ ^ 2)) atTop :=
        fun ξ => (hpt_lim ξ).liminf_eq.symm
      calc
        ∫⁻ ξ : Ambient d, ENNReal.ofReal ((2 * Real.pi * |ξ.ofLp m|) ^ (2 * r) * ‖𝓕 vV ξ‖ ^ 2)
            = ∫⁻ ξ : Ambient d, Filter.liminf (fun n : ℕ =>
                ENNReal.ofReal
                  (‖(Complex.exp (↑(2 * Real.pi * (hn n * ξ.ofLp m)) * Complex.I) - 1) / (hn n : ℂ)‖ ^ (2 * r) *
                    ‖𝓕 vV ξ‖ ^ 2)) atTop := by
              simp_rw [← hlim_eq]
        _ ≤ Filter.liminf (fun n : ℕ => ∫⁻ ξ : Ambient d,
              ENNReal.ofReal
                (‖(Complex.exp (↑(2 * Real.pi * (hn n * ξ.ofLp m)) * Complex.I) - 1) / (hn n : ℂ)‖ ^ (2 * r) *
                  ‖𝓕 vV ξ‖ ^ 2)) atTop :=
              MeasureTheory.lintegral_liminf_le' hmeas_n
        _ ≤ Filter.liminf (fun _ : ℕ => ENNReal.ofReal M_r) atTop := by
              refine Filter.liminf_le_liminf (Eventually.of_forall hlint_n) ?_
              exact ⟨0, Eventually.of_forall fun _ => zero_le⟩
        _ = ENNReal.ofReal M_r := Filter.liminf_const _
    -- Since `1 ≤ 2 * π`, `|ξ_m|^(2r) ≤ (2π |ξ_m|)^(2r)`, giving finite `L¹` norm!
    have htarget_cont : Continuous (fun ξ : Ambient d => |ξ.ofLp m| ^ (2 * r) * ‖𝓕 vV ξ‖ ^ 2) :=
      ((((continuous_apply m).comp e_cle.continuous).abs.pow (2 * r)).mul (hFvV_cont.norm.pow 2))
    refine ⟨htarget_cont.aestronglyMeasurable, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => by positivity)]
    have hle_lint :
        (∫⁻ ξ : Ambient d, ENNReal.ofReal (|ξ.ofLp m| ^ (2 * r) * ‖𝓕 vV ξ‖ ^ 2)) ≤
        ∫⁻ ξ : Ambient d, ENNReal.ofReal ((2 * Real.pi * |ξ.ofLp m|) ^ (2 * r) * ‖𝓕 vV ξ‖ ^ 2) := by
      refine MeasureTheory.lintegral_mono fun ξ => ?_
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have hmul_ge : |ξ.ofLp m| ≤ 2 * Real.pi * |ξ.ofLp m| := by
        simpa using mul_le_mul_of_nonneg_right h2pi_ge1 (abs_nonneg _)
      exact pow_le_pow_left₀ (abs_nonneg _) hmul_ge (2 * r)
    exact lt_of_le_of_lt (hle_lint.trans hfatou) ENNReal.ofReal_lt_top
  -- Step 2: Deduce `Integrable (fun ξ => (1 + ‖ξ‖)^(2r) * ‖𝓕 vV ξ‖^2)` for all `r : ℕ`
  have hm₀ : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd1⟩
  have hFvV_L2 : Integrable (fun ξ : Ambient d => ‖𝓕 vV ξ‖ ^ 2) := by
    simpa using hmoment_int 0 hm₀
  have hweight_L2 : ∀ r : ℕ,
      Integrable (fun ξ : Ambient d => (1 + ‖ξ‖) ^ (2 * r) * ‖𝓕 vV ξ‖ ^ 2) := by
    intro r
    let C_dr : ℝ := (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ (d * (2 * r))
    have hmaj_int : Integrable (fun ξ : Ambient d =>
        C_dr * (‖𝓕 vV ξ‖ ^ 2 + ∑ m : Fin d, |ξ.ofLp m| ^ (2 * (2 * r)) * ‖𝓕 vV ξ‖ ^ 2)) :=
      (hFvV_L2.add (MeasureTheory.integrable_finsetSum _ fun m _ => hmoment_int (2 * r) m)).const_mul C_dr
    have hcont : Continuous (fun ξ : Ambient d => (1 + ‖ξ‖) ^ (2 * r) * ‖𝓕 vV ξ‖ ^ 2) :=
      ((continuous_const.add continuous_norm).pow (2 * r)).mul (hFvV_cont.norm.pow 2)
    refine hmaj_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1_le : 1 + ‖ξ‖ ≤ 2 * (1 + ‖ξ‖ ^ 2) := by
      have : 0 ≤ (1 - ‖ξ‖) ^ 2 := sq_nonneg _
      nlinarith [norm_nonneg ξ]
    have hnorm_sq : ‖ξ‖ ^ 2 = ∑ m : Fin d, (ξ.ofLp m) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun m _ => sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    have hpow1 : (1 + ‖ξ‖) ^ (2 * r) ≤ (2 : ℝ) ^ (2 * r) * (1 + ∑ m : Fin d, (ξ.ofLp m) ^ 2) ^ (2 * r) := by
      calc
        (1 + ‖ξ‖) ^ (2 * r) ≤ (2 * (1 + ‖ξ‖ ^ 2)) ^ (2 * r) :=
          pow_le_pow_left₀ (by positivity) h1_le (2 * r)
        _ = (2 : ℝ) ^ (2 * r) * (1 + ∑ m : Fin d, (ξ.ofLp m) ^ 2) ^ (2 * r) := by
          rw [mul_pow, hnorm_sq]
    have hpow2 : (1 + ∑ m : Fin d, (ξ.ofLp m) ^ 2) ^ (2 * r) ≤
        ((2 : ℝ) ^ (d * (2 * r))) * (1 + ∑ m : Fin d, |ξ.ofLp m| ^ (2 * (2 * r))) := by
      have h := one_add_sum_pow_le (Finset.univ : Finset (Fin d))
        (fun m => (ξ.ofLp m) ^ 2) (fun m _ => sq_nonneg _) (2 * r)
      simp only [Finset.card_univ, Fintype.card_fin] at h
      refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_of_eq ?_)) (by positivity))
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← sq_abs (ξ.ofLp m), ← pow_mul]
    have hdist : (1 + ∑ m : Fin d, |ξ.ofLp m| ^ (2 * (2 * r))) * ‖𝓕 vV ξ‖ ^ 2 =
        ‖𝓕 vV ξ‖ ^ 2 + ∑ m : Fin d, |ξ.ofLp m| ^ (2 * (2 * r)) * ‖𝓕 vV ξ‖ ^ 2 := by
      rw [add_mul, one_mul, Finset.sum_mul]
    calc
      (1 + ‖ξ‖) ^ (2 * r) * ‖𝓕 vV ξ‖ ^ 2
          ≤ ((2 : ℝ) ^ (2 * r) * (((2 : ℝ) ^ (d * (2 * r))) *
              (1 + ∑ m : Fin d, |ξ.ofLp m| ^ (2 * (2 * r))))) * ‖𝓕 vV ξ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (hpow1.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity))) (sq_nonneg _)
      _ = C_dr * ((1 + ∑ m : Fin d, |ξ.ofLp m| ^ (2 * (2 * r))) * ‖𝓕 vV ξ‖ ^ 2) := by
            dsimp [C_dr]
            ring
      _ = C_dr * (‖𝓕 vV ξ‖ ^ 2 + ∑ m : Fin d, |ξ.ofLp m| ^ (2 * (2 * r)) * ‖𝓕 vV ξ‖ ^ 2) := by
            rw [hdist]
  -- Step 3: Deduce `∀ k : ℕ, Integrable (fun ξ => ‖ξ‖ ^ k * ‖𝓕 vV ξ‖)` via `integrablePower`
  let p_int : ℕ := (volume : Measure (Ambient d)).integrablePower
  have hw_int : Integrable (fun ξ : Ambient d => (1 + ‖ξ‖) ^ (- (p_int : ℝ))) :=
    MeasureTheory.Measure.integrable_pow_neg_integrablePower (volume : Measure (Ambient d))
  have hL1_moments : ∀ k : ℕ, Integrable (fun ξ : Ambient d => ‖ξ‖ ^ k * ‖𝓕 vV ξ‖) := by
    intro k
    let r : ℕ := k + p_int
    have hmaj_int : Integrable (fun ξ : Ambient d =>
        (1 / 2 : ℝ) * ((1 + ‖ξ‖) ^ (2 * r) * ‖𝓕 vV ξ‖ ^ 2) +
        (1 / 2 : ℝ) * (1 + ‖ξ‖) ^ (- (p_int : ℝ))) :=
      ((hweight_L2 r).const_mul (1 / 2)).add (hw_int.const_mul (1 / 2))
    have hcont : Continuous (fun ξ : Ambient d => ‖ξ‖ ^ k * ‖𝓕 vV ξ‖) :=
      (continuous_norm.pow k).mul hFvV_cont.norm
    refine hmaj_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1_pos : 0 < 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
    have h1_ge1 : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
    have hw_eq : (1 + ‖ξ‖) ^ (- (p_int : ℝ)) = ((1 + ‖ξ‖) ^ p_int)⁻¹ := by
      rw [Real.rpow_neg h1_pos.le, Real.rpow_natCast]
    have hw_pos : 0 < ((1 + ‖ξ‖) ^ p_int)⁻¹ := inv_pos.mpr (pow_pos h1_pos p_int)
    have hw_le1 : ((1 + ‖ξ‖) ^ p_int)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1_ge1)
    have hw_sq_le : (((1 + ‖ξ‖) ^ p_int)⁻¹) ^ 2 ≤ ((1 + ‖ξ‖) ^ p_int)⁻¹ := by
      rw [sq]
      exact mul_le_of_le_one_left hw_pos.le hw_le1
    have hsplit_k : (1 + ‖ξ‖) ^ k = (1 + ‖ξ‖) ^ r * ((1 + ‖ξ‖) ^ p_int)⁻¹ := by
      dsimp [r]
      rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_pos h1_pos p_int).ne', mul_one]
    let A_ξ : ℝ := (1 + ‖ξ‖) ^ r * ‖𝓕 vV ξ‖
    let B_ξ : ℝ := ((1 + ‖ξ‖) ^ p_int)⁻¹
    have hyoung : A_ξ * B_ξ ≤ (1 / 2 : ℝ) * A_ξ ^ 2 + (1 / 2 : ℝ) * B_ξ ^ 2 := by
      have : 0 ≤ (A_ξ - B_ξ) ^ 2 := sq_nonneg _
      nlinarith
    have hA_sq : A_ξ ^ 2 = (1 + ‖ξ‖) ^ (2 * r) * ‖𝓕 vV ξ‖ ^ 2 := by
      dsimp [A_ξ]
      rw [mul_pow, ← pow_mul, mul_comm r 2]
    calc
      ‖ξ‖ ^ k * ‖𝓕 vV ξ‖
          ≤ (1 + ‖ξ‖) ^ k * ‖𝓕 vV ξ‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg ξ) (by linarith) k) (norm_nonneg _)
      _ = A_ξ * B_ξ := by
            dsimp [A_ξ, B_ξ]
            rw [hsplit_k]
            ring
      _ ≤ (1 / 2 : ℝ) * A_ξ ^ 2 + (1 / 2 : ℝ) * B_ξ ^ 2 := hyoung
      _ ≤ (1 / 2 : ℝ) * ((1 + ‖ξ‖) ^ (2 * r) * ‖𝓕 vV ξ‖ ^ 2) +
          (1 / 2 : ℝ) * (1 + ‖ξ‖) ^ (- (p_int : ℝ)) := by
            rw [hA_sq, hw_eq]
            dsimp [B_ξ]
            linarith [hw_sq_le]
  -- Step 4: Fourier inversion `vV = 𝓕⁻ (𝓕 vV)` + `Real.contDiff_fourier (N := ⊤)` -> `ContDiff ℝ ∞ v`
  have hFvV_int : Integrable (𝓕 vV) := by
    rw [← integrable_norm_iff hFvV_cont.aestronglyMeasurable]
    simpa using hL1_moments 0
  have hinv_eq : 𝓕⁻ (𝓕 vV) = vV :=
    hvV_cont.fourierInv_fourier_eq hvV_int hFvV_int
  have hFF_smooth : ContDiff ℝ (⊤ : ℕ∞) (𝓕 (𝓕 vV)) :=
    Real.contDiff_fourier fun n _ => hL1_moments n
  have hvV_eq_neg : vV = fun x : Ambient d => 𝓕 (𝓕 vV) (-x) := by
    ext x
    calc
      vV x = 𝓕⁻ (𝓕 vV) x := (congr_fun hinv_eq x).symm
      _ = 𝓕 (𝓕 vV) (-x) := Real.fourierInv_eq_fourier_neg (𝓕 vV) x
  have hvV_smooth : ContDiff ℝ ∞ vV := by
    rw [hvV_eq_neg]
    exact hFF_smooth.comp contDiff_neg
  have hv_eq_re : v = fun y : Coordinates d => Complex.reCLM (vV (e_cle.symm y)) := by
    ext y
    simp [vV, e_cle]
  rw [hv_eq_re]
  exact Complex.reCLM.contDiff.comp (hvV_smooth.comp e_cle.symm.contDiff)

/- ### Final Assembly of `OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R2.H2` -/

theorem prove_H2 : OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R2.H2 := by
  refine reduce_H2_to_local_divergence_elliptic ?_
  intro d hd1 A q u lam₀ hlam₀ hA_cd hA_symm _hA_out hA_ell hq_cd _hq_supp hu_cd hpde
  obtain ⟨v, hv_cd, hv_supp, hv_on_ball, hv_diff⟩ :=
    exists_cutoff_uniform_diff_L2_bounds hd1 A q u lam₀ hlam₀ hA_cd hA_symm hA_ell hq_cd hu_cd hpde
  have hv_smooth : ContDiff ℝ ∞ v :=
    contDiff_top_of_uniform_iterDiffSame_L2 hd1 v hv_cd hv_supp hv_diff
  have hev : u =ᶠ[𝓝 (0 : Coordinates d)] v := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 8))]
      with y hy
    exact (hv_on_ball y hy).symm
  exact hv_smooth.contDiffAt.congr_of_eventuallyEq hev

end

end QUEEllipticRegH2

theorem OMA.solution : OMA.R_wp_quantum_unique_ergodicity_conjecture_R3_H1_R2.H2 :=
  QUEEllipticRegH2.prove_H2
