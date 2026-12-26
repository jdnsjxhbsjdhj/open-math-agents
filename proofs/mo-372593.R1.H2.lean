import OMAReductions.R_mo_372593_R1
import Mathlib

/-!
Proof of `OMA.R_mo_372593_R1.H2` (Stokes obstruction on closed complex manifolds):
a nonempty compact complex manifold admits no smooth `(2m+1)`-form whose exterior derivative
is strictly positive on the standard oriented real basis in every holomorphic chart.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_372593_R1_H2

open OMA.S_mo_372593 MeasureTheory
open scoped ContDiff Manifold Topology

noncomputable section

private def orientedBasis (m : ℕ) : Fin (2 * m + 2) → ComplexCoordinates (m + 1) :=
  fun i =>
    if i.val % 2 = 0 then basisVector (.inl ⟨i.val / 2, by omega⟩)
    else basisVector (.inr ⟨i.val / 2, by omega⟩)

private def pairIdx0 {m : ℕ} (k : Fin (m + 1)) : Fin (2 * m + 2) :=
  ⟨2 * k.val, by omega⟩

private def pairIdx1 {m : ℕ} (k : Fin (m + 1)) : Fin (2 * m + 2) :=
  ⟨2 * k.val + 1, by omega⟩

private def realBasis (m : ℕ) :
    Module.Basis (Fin (2 * m + 2)) ℝ (ComplexCoordinates (m + 1)) :=
  Module.Basis.ofEquivFun
    { toFun := fun v i =>
        if i.val % 2 = 0 then (v ⟨i.val / 2, by omega⟩).re
        else (v ⟨i.val / 2, by omega⟩).im
      map_add' := fun x y => by ext i; by_cases h : i.val % 2 = 0 <;> simp [h]
      map_smul' := fun c x => by ext i; by_cases h : i.val % 2 = 0 <;> simp [h]
      invFun := fun f k => ⟨f (pairIdx0 k), f (pairIdx1 k)⟩
      left_inv := fun v => by
        funext k
        apply Complex.ext
        · simp [pairIdx0]
        · simp [pairIdx1, show (2 * k.val + 1) % 2 ≠ 0 by omega, show (2 * k.val + 1) / 2 = k.val by omega]
      right_inv := fun f => by
        ext i
        by_cases h : i.val % 2 = 0
        · simp only [h, ↓reduceIte]; congr 1; ext; simp [pairIdx0]; omega
        · simp only [h, ↓reduceIte]; congr 1; ext; simp [pairIdx1]; omega }

private lemma realBasis_apply (m : ℕ) (i : Fin (2 * m + 2)) :
    realBasis m i = orientedBasis m i := by
  apply (realBasis m).repr.injective
  ext j
  rw [Module.Basis.repr_self, realBasis, Module.Basis.ofEquivFun_repr_apply]
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.single_apply,
    orientedBasis, basisVector]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.val % 2 = 0 <;> simp [hi]
  · simp only [hij, ↓reduceIte]
    by_cases hj : j.val % 2 = 0 <;> by_cases hi : i.val % 2 = 0
    · simp only [hj, hi, ↓reduceIte, Pi.single_apply]
      have hne : (⟨j.val / 2, by omega⟩ : Fin (m + 1)) ≠ ⟨i.val / 2, by omega⟩ := by
        intro h; apply hij; ext; have := congrArg Fin.val h; dsimp at this; omega
      simp [hne]
    · simp only [hj, hi, ↓reduceIte, Pi.single_apply]
      split_ifs <;> simp
    · simp only [hj, hi, ↓reduceIte, Pi.single_apply]
      split_ifs <;> simp
    · simp only [hj, hi, ↓reduceIte, Pi.single_apply]
      have hne : (⟨j.val / 2, by omega⟩ : Fin (m + 1)) ≠ ⟨i.val / 2, by omega⟩ := by
        intro h; apply hij; ext; have := congrArg Fin.val h; dsimp at this; omega
      simp [hne]

private lemma topForm_comp_clm {m : ℕ}
    (α : ComplexCoordinates (m + 1) [⋀^Fin (2 * m + 2)]→L[ℝ] ℝ)
    (L : ComplexCoordinates (m + 1) →L[ℝ] ComplexCoordinates (m + 1)) :
    (α.compContinuousLinearMap L) (orientedBasis m) = L.det * α (orientedBasis m) := by
  have hsmul := α.toAlternatingMap.eq_smul_basis_det (realBasis m)
  have hval := congrArg (fun f : AlternatingMap ℝ (ComplexCoordinates (m + 1)) ℝ (Fin (2 * m + 2)) =>
    f (fun i => L (orientedBasis m i))) hsmul
  simp only [AlternatingMap.smul_apply, smul_eq_mul] at hval
  change α.toAlternatingMap (fun i => L (orientedBasis m i)) = _
  rw [hval]
  have hdet : (realBasis m).det (fun i => L (orientedBasis m i)) = L.det := by
    have hcomp : (fun i => L (orientedBasis m i)) = L.toLinearMap ∘ (realBasis m) := by
      funext i; simp [realBasis_apply]
    rw [hcomp, Module.Basis.det_comp_basis]
    simp [ContinuousLinearMap.det]
  have hrb : α.toAlternatingMap (realBasis m) = α (orientedBasis m) := by
    change α (realBasis m) = α (orientedBasis m)
    congr 1; funext i; exact realBasis_apply m i
  rw [hdet, hrb, mul_comm]

private lemma det_fderiv_real_nonneg_of_differentiableAt_complex {m : ℕ}
    {f : ComplexCoordinates (m + 1) → ComplexCoordinates (m + 1)} {z : ComplexCoordinates (m + 1)}
    (hf : DifferentiableAt ℂ f z) :
    0 ≤ (fderiv ℝ f z).det := by
  have h : fderiv ℝ f z = (fderiv ℂ f z).restrictScalars ℝ :=
    (hf.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [h, ContinuousLinearMap.det]
  change 0 ≤ LinearMap.det ((fderiv ℂ f z).toLinearMap.restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_eq]
  simpa using Complex.normSq_nonneg _

/-! ### Stokes on `ℂᵐ⁺¹` for compactly supported smooth `(2m+1)`-forms -/

private lemma integral_deriv_eq_zero_of_compactSupport {h : ℝ → ℝ}
    (hcd : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) :
    ∫ t : ℝ, deriv h t = 0 := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  set A : ℝ := max R 1 + 1
  have hts : tsupport h ⊆ Set.Ioo (-A) A := by
    intro t ht
    have hmem := hR ht
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    have hRA : R < A := by dsimp [A]; linarith [le_max_left R 1]
    rw [Set.mem_Ioo]
    have := abs_le.mp hmem
    constructor <;> linarith
  have hzero_out : ∀ t, t ∉ Set.Ioo (-A) A → h t = 0 ∧ deriv h t = 0 := by
    intro t ht
    have hnot : t ∉ tsupport h := fun hm => ht (hts hm)
    have hev : h =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    exact ⟨hev.eq_of_nhds, by simpa using hev.deriv_eq⟩
  have hcompl : ∀ t ∉ Set.Ioc (-A) A, deriv h t = 0 := by
    intro t ht
    by_cases h1 : t = A
    · rw [h1]; exact (hzero_out A (by simp)).2
    · have hnot : t ∉ Set.Ioo (-A) A := fun h => ht ⟨h.1, h.2.le⟩
      exact (hzero_out t hnot).2
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  rw [← intervalIntegral.integral_of_le (by dsimp [A]; linarith [le_max_right R 1] : -A ≤ A)]
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun t _ => hcd.differentiable one_ne_zero t)
    ((hcd.continuous_deriv le_rfl).intervalIntegrable _ _)]
  have hA0 : h A = 0 := (hzero_out A (by simp)).1
  have hmA0 : h (-A) = 0 := (hzero_out (-A) (by simp)).1
  rw [hA0, hmA0, sub_zero]

private lemma hasCompactSupport_fderiv_apply {m : ℕ} {g : ComplexCoordinates (m + 1) → ℝ}
    (hg : HasCompactSupport g) (v : ComplexCoordinates (m + 1)) :
    HasCompactSupport (fun z => fderiv ℝ g z v) := by
  refine HasCompactSupport.of_support_subset_isCompact hg (fun z hz => ?_)
  by_contra hnot
  have hev : g =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hf : fderiv ℝ g z = 0 := by simpa using hev.fderiv_eq
  exact hz (by simp [hf])

private lemma hasCompactSupport_slice_real {m : ℕ} {g : ComplexCoordinates (m + 1) → ℝ}
    (hg : HasCompactSupport g) (k : Fin (m + 1)) (w : Fin m → ℂ) (y : ℝ) :
    HasCompactSupport (fun x : ℝ => g (Fin.insertNth (α := fun _ => ℂ) k (⟨x, y⟩ : ℂ) w)) := by
  obtain ⟨R, hR⟩ := hg.isBounded.subset_closedBall (0 : ComplexCoordinates (m + 1))
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R) (fun x hx => ?_)
  have hmem : Fin.insertNth (α := fun _ => ℂ) k (⟨x, y⟩ : ℂ) w ∈ tsupport g := subset_tsupport g hx
  have hnorm : ‖Fin.insertNth (α := fun _ => ℂ) k (⟨x, y⟩ : ℂ) w‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  have h1 : ‖(⟨x, y⟩ : ℂ)‖ ≤ ‖Fin.insertNth (α := fun _ => ℂ) k (⟨x, y⟩ : ℂ) w‖ := by
    have := norm_le_pi_norm (Fin.insertNth (α := fun _ => ℂ) k (⟨x, y⟩ : ℂ) w) k
    simpa using this
  have h2 : |x| ≤ ‖(⟨x, y⟩ : ℂ)‖ := Complex.abs_re_le_norm ⟨x, y⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact h2.trans (h1.trans hnorm)

private lemma hasCompactSupport_slice_imag {m : ℕ} {g : ComplexCoordinates (m + 1) → ℝ}
    (hg : HasCompactSupport g) (k : Fin (m + 1)) (w : Fin m → ℂ) (x : ℝ) :
    HasCompactSupport (fun y : ℝ => g (Fin.insertNth (α := fun _ => ℂ) k (⟨x, y⟩ : ℂ) w)) := by
  obtain ⟨R, hR⟩ := hg.isBounded.subset_closedBall (0 : ComplexCoordinates (m + 1))
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R) (fun y hy => ?_)
  have hmem : Fin.insertNth (α := fun _ => ℂ) k (⟨x, y⟩ : ℂ) w ∈ tsupport g := subset_tsupport g hy
  have hnorm : ‖Fin.insertNth (α := fun _ => ℂ) k (⟨x, y⟩ : ℂ) w‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  have h1 : ‖(⟨x, y⟩ : ℂ)‖ ≤ ‖Fin.insertNth (α := fun _ => ℂ) k (⟨x, y⟩ : ℂ) w‖ := by
    have := norm_le_pi_norm (Fin.insertNth (α := fun _ => ℂ) k (⟨x, y⟩ : ℂ) w) k
    simpa using this
  have h2 : |y| ≤ ‖(⟨x, y⟩ : ℂ)‖ := Complex.abs_im_le_norm ⟨x, y⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact h2.trans (h1.trans hnorm)

private lemma hasCompactSupport_slice_prod {m : ℕ} {F : ComplexCoordinates (m + 1) → ℝ}
    (hF : HasCompactSupport F) (k : Fin (m + 1)) (w : Fin m → ℂ) :
    HasCompactSupport (fun q : ℝ × ℝ => F (Fin.insertNth (α := fun _ => ℂ) k (Complex.equivRealProd.symm q) w)) := by
  obtain ⟨R, hR⟩ := hF.isBounded.subset_closedBall (0 : ComplexCoordinates (m + 1))
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ × ℝ) R) (fun q hq => ?_)
  have hmem : Fin.insertNth (α := fun _ => ℂ) k (Complex.equivRealProd.symm q) w ∈ tsupport F := subset_tsupport F hq
  have hnorm : ‖Fin.insertNth (α := fun _ => ℂ) k (Complex.equivRealProd.symm q) w‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  have h1 : ‖Complex.equivRealProd.symm q‖ ≤ ‖Fin.insertNth (α := fun _ => ℂ) k (Complex.equivRealProd.symm q) w‖ := by
    have := norm_le_pi_norm (Fin.insertNth (α := fun _ => ℂ) k (Complex.equivRealProd.symm q) w) k
    simpa using this
  have hqnorm : ‖q‖ ≤ ‖Complex.equivRealProd.symm q‖ := by
    have hqe : Complex.equivRealProd.symm q = (⟨q.1, q.2⟩ : ℂ) := by
      apply Complex.ext <;> simp
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, hqe]
    exact max_le (Complex.abs_re_le_norm ⟨q.1, q.2⟩) (Complex.abs_im_le_norm ⟨q.1, q.2⟩)
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hqnorm.trans (h1.trans hnorm)

private lemma insertNth_contDiff_real {m : ℕ} (k : Fin (m + 1)) (w : Fin m → ℂ) (y : ℝ) :
    ContDiff ℝ 1 (fun x : ℝ => Fin.insertNth (α := fun _ => ℂ) k (⟨x, y⟩ : ℂ) w) := by
  have heq : (fun x : ℝ => Fin.insertNth (α := fun _ => ℂ) k (⟨x, y⟩ : ℂ) w) =
      fun x : ℝ => Fin.insertNth (α := fun _ => ℂ) k (⟨0, y⟩ : ℂ) w + x • (Pi.single (M := fun _ => ℂ) k (1 : ℂ)) := by
    funext x j
    by_cases hjk : j = k
    · subst hjk; simp [Complex.ext_iff]
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjk
      simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
  rw [heq]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private lemma insertNth_hasDerivAt_real {m : ℕ} (k : Fin (m + 1)) (w : Fin m → ℂ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => Fin.insertNth (α := fun _ => ℂ) k (⟨t, y⟩ : ℂ) w)
      (Pi.single (M := fun _ => ℂ) k (1 : ℂ)) x := by
  have heq : (fun t : ℝ => Fin.insertNth (α := fun _ => ℂ) k (⟨t, y⟩ : ℂ) w) =
      fun t : ℝ => Fin.insertNth (α := fun _ => ℂ) k (⟨0, y⟩ : ℂ) w + t • (Pi.single (M := fun _ => ℂ) k (1 : ℂ)) := by
    funext t j
    by_cases hjk : j = k
    · subst hjk; simp [Complex.ext_iff]
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjk
      simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
  rw [heq]
  have h : HasDerivAt (fun t : ℝ => Fin.insertNth (α := fun _ => ℂ) k (⟨0, y⟩ : ℂ) w +
      t • (Pi.single (M := fun _ => ℂ) k (1 : ℂ)))
      (0 + (1 : ℝ) • Pi.single (M := fun _ => ℂ) k (1 : ℂ)) x :=
    (hasDerivAt_const x (Fin.insertNth (α := fun _ => ℂ) k (⟨0, y⟩ : ℂ) w)).add
      ((hasDerivAt_id x).smul_const (Pi.single (M := fun _ => ℂ) k (1 : ℂ)))
  rwa [zero_add, one_smul] at h

private lemma insertNth_contDiff_imag {m : ℕ} (k : Fin (m + 1)) (w : Fin m → ℂ) (x : ℝ) :
    ContDiff ℝ 1 (fun y : ℝ => Fin.insertNth (α := fun _ => ℂ) k (⟨x, y⟩ : ℂ) w) := by
  have heq : (fun y : ℝ => Fin.insertNth (α := fun _ => ℂ) k (⟨x, y⟩ : ℂ) w) =
      fun y : ℝ => Fin.insertNth (α := fun _ => ℂ) k (⟨x, 0⟩ : ℂ) w + y • (Pi.single (M := fun _ => ℂ) k Complex.I) := by
    funext y j
    by_cases hjk : j = k
    · subst hjk; simp [Complex.ext_iff]
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjk
      simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
  rw [heq]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private lemma insertNth_hasDerivAt_imag {m : ℕ} (k : Fin (m + 1)) (w : Fin m → ℂ) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => Fin.insertNth (α := fun _ => ℂ) k (⟨x, t⟩ : ℂ) w)
      (Pi.single (M := fun _ => ℂ) k Complex.I) y := by
  have heq : (fun t : ℝ => Fin.insertNth (α := fun _ => ℂ) k (⟨x, t⟩ : ℂ) w) =
      fun t : ℝ => Fin.insertNth (α := fun _ => ℂ) k (⟨x, 0⟩ : ℂ) w + t • (Pi.single (M := fun _ => ℂ) k Complex.I) := by
    funext t j
    by_cases hjk : j = k
    · subst hjk; simp [Complex.ext_iff]
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjk
      simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
  rw [heq]
  have h : HasDerivAt (fun t : ℝ => Fin.insertNth (α := fun _ => ℂ) k (⟨x, 0⟩ : ℂ) w +
      t • (Pi.single (M := fun _ => ℂ) k Complex.I))
      (0 + (1 : ℝ) • Pi.single (M := fun _ => ℂ) k Complex.I) y :=
    (hasDerivAt_const y (Fin.insertNth (α := fun _ => ℂ) k (⟨x, 0⟩ : ℂ) w)).add
      ((hasDerivAt_id y).smul_const (Pi.single (M := fun _ => ℂ) k Complex.I))
  rwa [zero_add, one_smul] at h

private lemma equivRealProd_symm_eq (x y : ℝ) :
    Complex.equivRealProd.symm (x, y) = (⟨x, y⟩ : ℂ) := by
  apply Complex.ext <;> simp

private lemma integral_fderiv_basis_eq_zero {m : ℕ} {g : ComplexCoordinates (m + 1) → ℝ}
    (hcd : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) (i : Fin (2 * m + 2)) :
    ∫ z : ComplexCoordinates (m + 1), fderiv ℝ g z (orientedBasis m i) = 0 := by
  set k : Fin (m + 1) := ⟨i.val / 2, by omega⟩
  set F : ComplexCoordinates (m + 1) → ℝ := fun z => fderiv ℝ g z (orientedBasis m i)
  have hF_cont : Continuous F := (hcd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hF_supp : HasCompactSupport F := hasCompactSupport_fderiv_apply hsupp (orientedBasis m i)
  have hF_int : Integrable F volume := hF_cont.integrable_of_hasCompactSupport hF_supp
  have hmp1 := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) k).symm
  rw [← hmp1.integral_comp']
  have hcomp_int : Integrable (fun p : ℂ × (Fin m → ℂ) =>
      F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) k).symm p))
      (volume.prod volume) := hmp1.integrable_comp_of_integrable hF_int
  change ∫ p : ℂ × (Fin m → ℂ),
    F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℂ) k).symm p) ∂(volume.prod volume) = 0
  rw [MeasureTheory.integral_prod_symm _ hcomp_int]
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  have hmp2 := Complex.volume_preserving_equiv_real_prod.symm
  rw [← hmp2.integral_comp']
  have hinner_cont : Continuous (fun q : ℝ × ℝ =>
      F (Fin.insertNth (α := fun _ => ℂ) k (Complex.equivRealProd.symm q) w)) := by
    refine hF_cont.comp ?_
    refine continuous_pi fun j => ?_
    by_cases hjk : j = k
    · subst hjk
      simp only [Fin.insertNth_apply_same]
      exact Complex.equivRealProdCLM.symm.continuous
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjk
      simpa [Fin.insertNth_apply_succAbove] using continuous_const
  have hinner_supp : HasCompactSupport (fun q : ℝ × ℝ =>
      F (Fin.insertNth (α := fun _ => ℂ) k (Complex.equivRealProd.symm q) w)) :=
    hasCompactSupport_slice_prod hF_supp k w
  have hinner_int : Integrable (fun q : ℝ × ℝ =>
      F (Fin.insertNth (α := fun _ => ℂ) k (Complex.equivRealProd.symm q) w)) (volume.prod volume) :=
    hinner_cont.integrable_of_hasCompactSupport hinner_supp
  change ∫ q : ℝ × ℝ, F (Fin.insertNth (α := fun _ => ℂ) k (Complex.equivRealProd.symm q) w)
    ∂(volume.prod volume) = 0
  by_cases hi : i.val % 2 = 0
  · rw [MeasureTheory.integral_prod_symm _ hinner_int]
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
    have hderiv : ∀ x : ℝ, F (Fin.insertNth (α := fun _ => ℂ) k (Complex.equivRealProd.symm (x, y)) w) =
        deriv (fun t : ℝ => g (Fin.insertNth (α := fun _ => ℂ) k (⟨t, y⟩ : ℂ) w)) x := by
      intro x
      have hb : orientedBasis m i = Pi.single (M := fun _ => ℂ) k (1 : ℂ) := by
        simp [orientedBasis, basisVector, hi, k]
      have h1 : HasFDerivAt g (fderiv ℝ g (Fin.insertNth (α := fun _ => ℂ) k (⟨x, y⟩ : ℂ) w))
          (Fin.insertNth (α := fun _ => ℂ) k (⟨x, y⟩ : ℂ) w) := (hcd.differentiable one_ne_zero _).hasFDerivAt
      have h2 := h1.comp_hasDerivAt x (insertNth_hasDerivAt_real k w x y)
      rw [equivRealProd_symm_eq]
      dsimp only [F]
      rw [hb]
      exact h2.deriv.symm
    dsimp only
    simp_rw [hderiv]
    exact integral_deriv_eq_zero_of_compactSupport
      (hcd.comp (insertNth_contDiff_real k w y)) (hasCompactSupport_slice_real hsupp k w y)
  · rw [MeasureTheory.integral_prod _ hinner_int]
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    have hderiv : ∀ y : ℝ, F (Fin.insertNth (α := fun _ => ℂ) k (Complex.equivRealProd.symm (x, y)) w) =
        deriv (fun t : ℝ => g (Fin.insertNth (α := fun _ => ℂ) k (⟨x, t⟩ : ℂ) w)) y := by
      intro y
      have hb : orientedBasis m i = Pi.single (M := fun _ => ℂ) k Complex.I := by
        simp [orientedBasis, basisVector, hi, k]
      have h1 : HasFDerivAt g (fderiv ℝ g (Fin.insertNth (α := fun _ => ℂ) k (⟨x, y⟩ : ℂ) w))
          (Fin.insertNth (α := fun _ => ℂ) k (⟨x, y⟩ : ℂ) w) := (hcd.differentiable one_ne_zero _).hasFDerivAt
      have h2 := h1.comp_hasDerivAt y (insertNth_hasDerivAt_imag k w x y)
      rw [equivRealProd_symm_eq]
      dsimp only [F]
      rw [hb]
      exact h2.deriv.symm
    dsimp only
    simp_rw [hderiv]
    exact integral_deriv_eq_zero_of_compactSupport
      (hcd.comp (insertNth_contDiff_imag k w x)) (hasCompactSupport_slice_imag hsupp k w x)

private lemma integral_extDeriv_eq_zero {m : ℕ}
    {β : ComplexCoordinates (m + 1) → ComplexCoordinates (m + 1) [⋀^Fin (2 * m + 1)]→L[ℝ] ℝ}
    (hcd : ContDiff ℝ 1 β) (hsupp : HasCompactSupport β) :
    ∫ z : ComplexCoordinates (m + 1), extDeriv β z (orientedBasis m) = 0 := by
  have happly : ∀ z, extDeriv β z (orientedBasis m) =
      ∑ r : Fin (2 * m + 2), (-1 : ℝ) ^ r.val *
        fderiv ℝ (fun y => β y (r.removeNth (orientedBasis m))) z (orientedBasis m r) := by
    intro z
    rw [extDeriv_apply (hcd.differentiable one_ne_zero z)]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [zsmul_eq_mul]
  simp_rw [happly]
  have hint : ∀ r : Fin (2 * m + 2),
      Integrable (fun z => (-1 : ℝ) ^ r.val *
        fderiv ℝ (fun y => β y (r.removeNth (orientedBasis m))) z (orientedBasis m r)) volume := by
    intro r
    have hcd_r : ContDiff ℝ 1 (fun y => β y (r.removeNth (orientedBasis m))) :=
      (ContinuousAlternatingMap.apply ℝ (ComplexCoordinates (m + 1)) ℝ
        (r.removeNth (orientedBasis m))).contDiff.comp hcd
    have hsupp_r : HasCompactSupport (fun y => β y (r.removeNth (orientedBasis m))) :=
      HasCompactSupport.comp_left
        (g := fun α : ComplexCoordinates (m + 1) [⋀^Fin (2 * m + 1)]→L[ℝ] ℝ =>
          α (r.removeNth (orientedBasis m)))
        hsupp (by simp)
    exact ((hcd_r.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.comp_left (g := fun t : ℝ => (-1 : ℝ) ^ r.val * t)
        (hasCompactSupport_fderiv_apply hsupp_r _) (mul_zero _))
  rw [integral_finset_sum Finset.univ (fun r _ => hint r)]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [integral_const_mul]
  have hcd_r : ContDiff ℝ 1 (fun y => β y (r.removeNth (orientedBasis m))) :=
    (ContinuousAlternatingMap.apply ℝ (ComplexCoordinates (m + 1)) ℝ
      (r.removeNth (orientedBasis m))).contDiff.comp hcd
  have hsupp_r : HasCompactSupport (fun y => β y (r.removeNth (orientedBasis m))) :=
    HasCompactSupport.comp_left
      (g := fun α : ComplexCoordinates (m + 1) [⋀^Fin (2 * m + 1)]→L[ℝ] ℝ =>
        α (r.removeNth (orientedBasis m)))
      hsupp (by simp)
  rw [integral_fderiv_basis_eq_zero hcd_r hsupp_r r, mul_zero]

/-! ### Manifold helpers -/

private lemma setIntegral_eq_of_zero_on_diff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (hts : t ⊆ s)
    {F : α → ℝ} (hzero : ∀ z ∈ s \ t, F z = 0) :
    ∫ z in s, F z ∂μ = ∫ z in t, F z ∂μ := by
  rw [← integral_indicator hs, ← integral_indicator ht]
  congr 1
  funext z
  by_cases hzt : z ∈ t
  · simp [hzt, hts hzt]
  · by_cases hzs : z ∈ s
    · simp [hzt, hzs, hzero z ⟨hzs, hzt⟩]
    · simp [hzt, hzs]

private lemma isManifold_real_of_complex {n : ℕ} (M : ClosedComplexManifold.{0} n) :
    IsManifold 𝓘(ℝ, ComplexCoordinates n) ∞ M.carrier := by
  have _ : HasGroupoid M.carrier (contDiffGroupoid ∞ 𝓘(ℝ, ComplexCoordinates n)) :=
    ⟨fun {e₁ e₂} he₁ he₂ => by
      have hc := M.analytic.compatible he₁ he₂
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hc ⊢
      simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.preimage_id_eq,
        id_eq, Set.range_id, Set.inter_univ, Function.comp_id, Function.id_comp] at hc ⊢
      exact ⟨(hc.1.restrict_scalars ℝ).of_le (by simp),
        (hc.2.restrict_scalars ℝ).of_le (by simp)⟩⟩
  exact ⟨⟩

private lemma chart_transition_contDiffOn_complex {n : ℕ} {M : ClosedComplexManifold.{0} n}
    (e e' : ComplexChart M) :
    ContDiffOn ℂ ω (fun w => e'.val (e.val.symm w)) (e.val.symm.trans e'.val).source := by
  have hc := M.analytic.compatible e.property e'.property
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hc
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.preimage_id_eq,
    id_eq, Set.range_id, Set.inter_univ, Function.comp_id, Function.id_comp] at hc
  exact hc.1

private lemma smooth_in_chart {m : ℕ} {M : ClosedComplexManifold.{0} (m + 1)}
    [IsManifold 𝓘(ℝ, ComplexCoordinates (m + 1)) ∞ M.carrier]
    (g : C^∞⟮𝓘(ℝ, ComplexCoordinates (m + 1)), M.carrier; 𝓘(ℝ), ℝ⟯)
    (e : ComplexChart M) :
    ContDiffOn ℝ ∞ (fun z => g (e.val.symm z)) e.val.target := by
  have hcmd : ContMDiffOn 𝓘(ℝ, ComplexCoordinates (m + 1)) 𝓘(ℝ) ∞ g e.val.source :=
    g.contMDiff.contMDiffOn
  have he_mem : e.val ∈ IsManifold.maximalAtlas 𝓘(ℝ, ComplexCoordinates (m + 1)) ∞ M.carrier :=
    IsManifold.subset_maximalAtlas e.property
  have hrefl_mem : OpenPartialHomeomorph.refl ℝ ∈ IsManifold.maximalAtlas 𝓘(ℝ) ∞ ℝ :=
    IsManifold.subset_maximalAtlas (chart_mem_atlas ℝ (0 : ℝ))
  have hiff := (contMDiffOn_iff_of_mem_maximalAtlas' he_mem hrefl_mem
    Set.Subset.rfl (fun _ _ => Set.mem_univ _)).mp hcmd
  simpa [OpenPartialHomeomorph.extend, e.val.image_source_eq_target, Function.comp_def] using hiff

private lemma extDerivWithin_contOn {m : ℕ} {M : ClosedComplexManifold.{0} (m + 1)}
    (e : ComplexChart M)
    (α : ComplexCoordinates (m + 1) → ComplexCoordinates (m + 1) [⋀^Fin (2 * m + 1)]→L[ℝ] ℝ)
    (hα : ContDiffOn ℝ ∞ α e.val.target) :
    ContinuousOn (fun z => extDerivWithin α e.val.target z (orientedBasis m)) e.val.target := by
  have hfderiv : ContDiffOn ℝ ∞ (fderivWithin ℝ α e.val.target) e.val.target :=
    hα.fderivWithin e.val.open_target.uniqueDiffOn (m := ∞) (by simp)
  have hclm : ContinuousOn (fun z => extDerivWithin α e.val.target z) e.val.target := by
    change ContinuousOn (fun z =>
      ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ComplexCoordinates (m + 1)) ℝ (n := 2 * m + 1)
        (fderivWithin ℝ α e.val.target z)) e.val.target
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ ℝ).continuous.comp_continuousOn
      hfderiv.continuousOn
  exact (ContinuousAlternatingMap.apply ℝ (ComplexCoordinates (m + 1)) ℝ
    (orientedBasis m)).continuous.comp_continuousOn hclm

private lemma extDerivWithin_finset_sum {m : ℕ} {ι : Type*} (T : Finset ι)
    {s : Set (ComplexCoordinates (m + 1))} (hs : IsOpen s)
    {z : ComplexCoordinates (m + 1)} (hz : z ∈ s)
    (α : ι → ComplexCoordinates (m + 1) → ComplexCoordinates (m + 1) [⋀^Fin (2 * m + 1)]→L[ℝ] ℝ)
    (hdiff : ∀ i ∈ T, DifferentiableWithinAt ℝ (α i) s z) :
    extDerivWithin (fun w => ∑ i ∈ T, α i w) s z =
      ∑ i ∈ T, extDerivWithin (α i) s z := by
  classical
  have hud : UniqueDiffWithinAt ℝ s z := hs.uniqueDiffWithinAt hz
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change extDerivWithin (fun _ => (0 : ComplexCoordinates (m + 1) [⋀^Fin (2 * m + 1)]→L[ℝ] ℝ)) s z = 0
    ext v
    simp [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  | insert a T ha ih =>
    have hdiff_T : ∀ i ∈ T, DifferentiableWithinAt ℝ (α i) s z :=
      fun i hi => hdiff i (Finset.mem_insert_of_mem hi)
    have hsum_diff : DifferentiableWithinAt ℝ (fun w => ∑ i ∈ T, α i w) s z :=
      DifferentiableWithinAt.fun_sum hdiff_T
    have hstep : (fun w => ∑ i ∈ insert a T, α i w) = fun w => α a w + ∑ i ∈ T, α i w := by
      funext w; exact Finset.sum_insert ha
    rw [hstep, extDerivWithin_fun_add hud (hdiff a (Finset.mem_insert_self a T)) hsum_diff,
      ih hdiff_T, Finset.sum_insert ha]

private lemma chart_change_term {m : ℕ} {M : ClosedComplexManifold.{0} (m + 1)}
    [IsManifold 𝓘(ℝ, ComplexCoordinates (m + 1)) ∞ M.carrier]
    {S : Type} [Fintype S]
    (ch : S → ComplexChart M)
    (ρ : SmoothPartitionOfUnity S 𝓘(ℝ, ComplexCoordinates (m + 1)) M.carrier Set.univ)
    (hρ_sub : ρ.IsSubordinate fun i => (ch i).val.source)
    (η : ComplexChart M → ComplexCoordinates (m + 1) →
      ComplexCoordinates (m + 1) [⋀^Fin (2 * m + 1)]→L[ℝ] ℝ)
    (hηs : ∀ e, ContDiffOn ℝ ∞ (η e) e.val.target)
    (hηc : ∀ (e e' : ComplexChart M) (z : ComplexCoordinates (m + 1)),
      z ∈ e.val.target → e.val.symm z ∈ e'.val.source →
      let f := fun w : ComplexCoordinates (m + 1) => e'.val (e.val.symm w)
      (η e' (f z)).compContinuousLinearMap (fderiv ℝ f z) = η e z)
    (i j : S)
    (βi : ComplexCoordinates (m + 1) → ComplexCoordinates (m + 1) [⋀^Fin (2 * m + 1)]→L[ℝ] ℝ)
    (hβi_eq : ∀ w ∈ (ch i).val.target,
      extDeriv βi w = extDerivWithin (fun z => (ρ i ((ch i).val.symm z)) • η (ch i) z) (ch i).val.target w) :
    ∫ z in (ch j).val.target,
      ρ j ((ch j).val.symm z) *
        extDerivWithin (fun w => (ρ i ((ch j).val.symm w)) • η (ch j) w) (ch j).val.target z (orientedBasis m) =
    ∫ w in (ch i).val.target,
      ρ j ((ch i).val.symm w) * extDeriv βi w (orientedBasis m) := by
  let f := (ch j).val.symm.trans (ch i).val
  let ηij : ComplexCoordinates (m + 1) → ComplexCoordinates (m + 1) [⋀^Fin (2 * m + 1)]→L[ℝ] ℝ :=
    fun w => (ρ i ((ch j).val.symm w)) • η (ch j) w
  let ηii : ComplexCoordinates (m + 1) → ComplexCoordinates (m + 1) [⋀^Fin (2 * m + 1)]→L[ℝ] ℝ :=
    fun w => (ρ i ((ch i).val.symm w)) • η (ch i) w
  have hηii_s : ContDiffOn ℝ ∞ ηii (ch i).val.target :=
    (smooth_in_chart (ρ i) (ch i)).smul (hηs (ch i))
  have hzero_out : ∀ z ∈ (ch j).val.target \ f.source,
      ρ j ((ch j).val.symm z) * extDerivWithin ηij (ch j).val.target z (orientedBasis m) = 0 := by
    intro z ⟨hzt, hznf⟩
    have hx_not_src : (ch j).val.symm z ∉ (ch i).val.source := fun hs => hznf ⟨hzt, hs⟩
    have hx_not_supp : (ch j).val.symm z ∉ tsupport (ρ i) := fun hk => hx_not_src (hρ_sub i hk)
    have hopen_u : IsOpen ((ch j).val.target ∩ (ch j).val.symm ⁻¹' (tsupport (ρ i))ᶜ) :=
      (ch j).val.isOpen_inter_preimage_symm (isClosed_tsupport (ρ i)).isOpen_compl
    have hev : ηij =ᶠ[𝓝 z] 0 :=
      Filter.eventually_of_mem (hopen_u.mem_nhds ⟨hzt, hx_not_supp⟩) fun w ⟨_, hws⟩ => by
        have h0 : ρ i ((ch j).val.symm w) = 0 := image_eq_zero_of_notMem_tsupport hws
        simp [ηij, h0]
    have hd0 : extDerivWithin ηij (ch j).val.target z = 0 := by
      rw [hev.extDerivWithin_eq_nhds]
      change extDerivWithin (fun _ => (0 : ComplexCoordinates (m + 1) [⋀^Fin (2 * m + 1)]→L[ℝ] ℝ))
        (ch j).val.target z = 0
      ext v
      simp [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    simp [hd0]
  have hstep1 : ∫ z in (ch j).val.target,
        ρ j ((ch j).val.symm z) * extDerivWithin ηij (ch j).val.target z (orientedBasis m) =
      ∫ z in f.source,
        ρ j ((ch j).val.symm z) * extDerivWithin ηij (ch j).val.target z (orientedBasis m) :=
    setIntegral_eq_of_zero_on_diff (ch j).val.open_target.measurableSet
      f.open_source.measurableSet (fun _ hz => hz.1) hzero_out
  have hpull : ∀ z ∈ f.source,
      ρ j ((ch j).val.symm z) * extDerivWithin ηij (ch j).val.target z (orientedBasis m) =
      |(fderiv ℝ f z).det| * (ρ j ((ch i).val.symm (f z)) * extDeriv βi (f z) (orientedBasis m)) := by
    intro z hz
    have hzt : z ∈ (ch j).val.target := hz.1
    have hfz_src : (ch j).val.symm z ∈ (ch i).val.source := hz.2
    have hfzt : f z ∈ (ch i).val.target := (ch i).val.map_source hfz_src
    have hf_cdC : ContDiffOn ℂ ω f f.source := chart_transition_contDiffOn_complex (ch j) (ch i)
    have hf_diffC : DifferentiableAt ℂ f z :=
      (hf_cdC.contDiffAt (f.open_source.mem_nhds hz)).differentiableAt (by simp)
    have hf_cdR : ContDiffAt ℝ ∞ f z :=
      ((hf_cdC.contDiffAt (f.open_source.mem_nhds hz)).restrict_scalars ℝ).of_le (by simp)
    have hdet_nn : 0 ≤ (fderiv ℝ f z).det := det_fderiv_real_nonneg_of_differentiableAt_complex hf_diffC
    have hpb_eq : Set.EqOn ηij
        (fun w => (ηii (f w)).compContinuousLinearMap (fderivWithin ℝ f f.source w)) f.source := by
      intro w hw
      dsimp only
      rw [fderivWithin_of_isOpen f.open_source hw]
      have hsymm : (ch i).val.symm (f w) = (ch j).val.symm w := (ch i).val.left_inv hw.2
      have hcompat' : (η (ch i) (f w)).compContinuousLinearMap (fderiv ℝ f w) = η (ch j) w :=
        hηc (ch j) (ch i) w hw.1 hw.2
      dsimp only [ηij, ηii]
      rw [hsymm]
      ext v
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.smul_apply]
      rw [← ContinuousAlternatingMap.compContinuousLinearMap_apply, hcompat']
    have hd_eq : extDerivWithin ηij (ch j).val.target z =
        (extDerivWithin ηii (ch i).val.target (f z)).compContinuousLinearMap (fderiv ℝ f z) := by
      have h1 : extDerivWithin ηij (ch j).val.target z = extDerivWithin ηij f.source z := by
        simp only [extDerivWithin, fderivWithin_of_isOpen (ch j).val.open_target hzt,
          fderivWithin_of_isOpen f.open_source hz]
      rw [h1, extDerivWithin_congr' hpb_eq hz]
      have hmin : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
        simp only [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.mpr le_top
      have hpb := extDerivWithin_pullback (r := ∞)
        ((hηii_s.contDiffWithinAt hfzt).differentiableWithinAt (by simp))
        hf_cdR.contDiffWithinAt hmin f.open_source.uniqueDiffOn
        (by rw [f.open_source.interior_eq]; exact subset_closure hz) hz
        (fun w hw => (ch i).val.map_source hw.2)
      rw [hpb, fderivWithin_of_isOpen f.open_source hz]
    rw [hd_eq, topForm_comp_clm]
    dsimp only [ηii]
    rw [← hβi_eq (f z) hfzt, abs_of_nonneg hdet_nn]
    have hsymm : (ch i).val.symm (f z) = (ch j).val.symm z := (ch i).val.left_inv hfz_src
    rw [hsymm]
    ring
  change ∫ z in (ch j).val.target,
      ρ j ((ch j).val.symm z) * extDerivWithin ηij (ch j).val.target z (orientedBasis m) = _
  rw [hstep1, setIntegral_congr_fun f.open_source.measurableSet hpull]
  have hjac := MeasureTheory.integral_target_eq_integral_abs_det_fderiv_smul (μ := volume) (f := f)
    (f' := fderiv ℝ f)
    (fun z hz => (((chart_transition_contDiffOn_complex (ch j) (ch i)).contDiffAt
      (f.open_source.mem_nhds hz)).restrict_scalars ℝ |>.differentiableAt (by simp)).hasFDerivAt)
    (fun w => ρ j ((ch i).val.symm w) * extDeriv βi w (orientedBasis m))
  simp only [smul_eq_mul] at hjac
  rw [← hjac]
  have hzero_out2 : ∀ w ∈ (ch i).val.target \ f.target,
      ρ j ((ch i).val.symm w) * extDeriv βi w (orientedBasis m) = 0 := by
    intro w ⟨hwt, hwnf⟩
    have hx_not_src : (ch i).val.symm w ∉ (ch j).val.source := fun hs => hwnf ⟨hwt, hs⟩
    have hx_not_supp : (ch i).val.symm w ∉ tsupport (ρ j) := fun hk => hx_not_src (hρ_sub j hk)
    have h0 : ρ j ((ch i).val.symm w) = 0 := image_eq_zero_of_notMem_tsupport hx_not_supp
    simp [h0]
  exact (setIntegral_eq_of_zero_on_diff (ch i).val.open_target.measurableSet
    f.open_target.measurableSet (fun _ hw => hw.1) hzero_out2).symm

theorem main_proof : OMA.R_mo_372593_R1.H2 := by
  classical
  intro m M hne η hηs hηc b hpos
  letI : IsManifold 𝓘(ℝ, ComplexCoordinates (m + 1)) ∞ M.carrier := isManifold_real_of_complex M
  have hcover : (Set.univ : Set M.carrier) ⊆
      ⋃ x : M.carrier, (chartAt (ComplexCoordinates (m + 1)) x).source :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, mem_chart_source _ x⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M.carrier => (chartAt (ComplexCoordinates (m + 1)) x).source)
    (fun x => (chartAt (ComplexCoordinates (m + 1)) x).open_source) hcover
  let ch : S → ComplexChart M := fun i =>
    ⟨chartAt (ComplexCoordinates (m + 1)) i.val, chart_mem_atlas _ i.val⟩
  have hU : (Set.univ : Set M.carrier) ⊆ ⋃ i : S, (ch i).val.source := by
    intro x hx
    have hmem := hS hx
    simp only [Set.mem_iUnion] at hmem ⊢
    rcases hmem with ⟨y, hy, hxy⟩
    exact ⟨⟨y, hy⟩, hxy⟩
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, ComplexCoordinates (m + 1))) (M := M.carrier)
    isClosed_univ (fun i : S => (ch i).val.source)
    (fun i => (ch i).val.open_source) hU
  have hρ_sum : ∀ x : M.carrier, ∑ i : S, ρ i x = 1 := fun x => by
    simpa [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ x)
  have hK_compact : ∀ i : S, IsCompact ((ch i).val '' tsupport (ρ i)) := fun i =>
    (isClosed_tsupport (ρ i)).isCompact.image_of_continuousOn
      ((ch i).val.continuousOn_toFun.mono (hρ_sub i))
  have hK_sub : ∀ i : S, (ch i).val '' tsupport (ρ i) ⊆ (ch i).val.target := fun i _ ⟨x, hx, h⟩ =>
    h ▸ (ch i).val.map_source (hρ_sub i hx)
  -- Helper: integrability of `ρ_j(e_j⁻¹ z) * f(z)` on `e_j.target` for continuous `f`
  have hρ_intOn : ∀ (j : S) (f : ComplexCoordinates (m + 1) → ℝ),
      ContinuousOn f (ch j).val.target →
      IntegrableOn (fun z => ρ j ((ch j).val.symm z) * f z) (ch j).val.target volume := by
    intro j f hf
    let g := fun z => if z ∈ (ch j).val.target then ρ j ((ch j).val.symm z) * f z else 0
    have hg_supp : Function.support g ⊆ (ch j).val '' tsupport (ρ j) := by
      intro z hz
      by_cases hzt : z ∈ (ch j).val.target
      · simp only [g, hzt, ↓reduceIte, Function.mem_support] at hz
        have hρne : ρ j ((ch j).val.symm z) ≠ 0 := fun h0 => hz (by simp [h0])
        exact ⟨(ch j).val.symm z, subset_tsupport _ hρne, (ch j).val.right_inv hzt⟩
      · simp only [g, hzt, ↓reduceIte, Function.mem_support, ne_eq, not_true_eq_false] at hz
    have hg_cont : Continuous g := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hzt : z ∈ (ch j).val.target
      · have hev : g =ᶠ[𝓝 z] fun w => ρ j ((ch j).val.symm w) * f w :=
          Filter.eventually_of_mem ((ch j).val.open_target.mem_nhds hzt) fun w hw => if_pos hw
        exact (((smooth_in_chart (ρ j) (ch j)).continuousOn.continuousAt
          ((ch j).val.open_target.mem_nhds hzt)).mul
          (hf.continuousAt ((ch j).val.open_target.mem_nhds hzt))).congr hev.symm
      · have hnotK : z ∉ (ch j).val '' tsupport (ρ j) := fun hk => hzt (hK_sub j hk)
        have hopen : IsOpen ((ch j).val '' tsupport (ρ j))ᶜ := (hK_compact j).isClosed.isOpen_compl
        have hev : g =ᶠ[𝓝 z] 0 :=
          Filter.eventually_of_mem (hopen.mem_nhds hnotK) fun w hw => by
            by_contra hne0; exact hw (hg_supp hne0)
        exact continuousAt_const.congr hev.symm
    have hg_int : Integrable g volume :=
      hg_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hK_compact j) hg_supp)
    exact hg_int.integrableOn.congr_fun (fun z hz => if_pos hz) (ch j).val.open_target.measurableSet
  -- Step 1: Total integral of `dη` is strictly positive
  let I_total : ℝ := ∑ j : S, ∫ z in (ch j).val.target,
    ρ j ((ch j).val.symm z) * extDerivWithin (η (ch j)) (ch j).val.target z (orientedBasis m)
  have hI_pos : 0 < I_total := by
    obtain ⟨x₀⟩ := hne
    obtain ⟨j₀, hj₀_pos⟩ := ρ.exists_pos_of_mem (Set.mem_univ x₀)
    have hx₀_src : x₀ ∈ (ch j₀).val.source := hρ_sub j₀ (subset_tsupport _ hj₀_pos.ne')
    have hnonneg : ∀ j : S, 0 ≤ ∫ z in (ch j).val.target,
        ρ j ((ch j).val.symm z) *
          extDerivWithin (η (ch j)) (ch j).val.target z (orientedBasis m) := fun j =>
      setIntegral_nonneg (ch j).val.open_target.measurableSet fun z hz =>
        mul_nonneg (ρ.nonneg j _) (hpos (ch j) z hz).le
    refine Finset.sum_pos' (fun j _ => hnonneg j) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    have hcont_f := extDerivWithin_contOn (ch j₀) (η (ch j₀)) (hηs (ch j₀))
    have hint_j₀ := hρ_intOn j₀ _ hcont_f
    have hae_nn : (0 : ComplexCoordinates (m + 1) → ℝ) ≤ᵐ[volume.restrict (ch j₀).val.target]
        (fun z => ρ j₀ ((ch j₀).val.symm z) *
          extDerivWithin (η (ch j₀)) (ch j₀).val.target z (orientedBasis m)) :=
      ae_restrict_of_forall_mem (ch j₀).val.open_target.measurableSet fun z hz =>
        mul_nonneg (ρ.nonneg j₀ _) (hpos (ch j₀) z hz).le
    rw [setIntegral_pos_iff_support_of_nonneg_ae hae_nn hint_j₀]
    set z₀ : ComplexCoordinates (m + 1) := (ch j₀).val x₀
    have hz₀_mem : z₀ ∈ (ch j₀).val.target := (ch j₀).val.map_source hx₀_src
    have hz₀_pos : 0 < ρ j₀ ((ch j₀).val.symm z₀) *
        extDerivWithin (η (ch j₀)) (ch j₀).val.target z₀ (orientedBasis m) := by
      rw [(ch j₀).val.left_inv hx₀_src]
      exact mul_pos hj₀_pos (hpos (ch j₀) z₀ hz₀_mem)
    have hcont_at : ContinuousAt (fun z => ρ j₀ ((ch j₀).val.symm z) *
        extDerivWithin (η (ch j₀)) (ch j₀).val.target z (orientedBasis m)) z₀ :=
      ((smooth_in_chart (ρ j₀) (ch j₀)).continuousOn.continuousAt
        ((ch j₀).val.open_target.mem_nhds hz₀_mem)).mul
        (hcont_f.continuousAt ((ch j₀).val.open_target.mem_nhds hz₀_mem))
    have hev_pos : ∀ᶠ z in 𝓝 z₀,
        z ∈ (ch j₀).val.target ∧
        0 < ρ j₀ ((ch j₀).val.symm z) *
          extDerivWithin (η (ch j₀)) (ch j₀).val.target z (orientedBasis m) :=
      Filter.Eventually.and
        (Filter.eventually_of_mem ((ch j₀).val.open_target.mem_nhds hz₀_mem) fun _ hz => hz)
        (hcont_at.eventually (lt_mem_nhds hz₀_pos))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hev_pos
    have hball_sub : Metric.ball z₀ r ⊆
        Function.support (fun z => ρ j₀ ((ch j₀).val.symm z) *
          extDerivWithin (η (ch j₀)) (ch j₀).val.target z (orientedBasis m)) ∩
        (ch j₀).val.target := fun z hz =>
      let h := hr_sub (Metric.mem_ball.mp hz)
      ⟨h.2.ne', h.1⟩
    exact (Metric.measure_ball_pos volume z₀ hr_pos).trans_le (measure_mono hball_sub)
  -- Step 2: Split `I_total` using `η = ∑ i, ρ_i • η`
  have hI_split : I_total = ∑ i : S, ∑ j : S, ∫ z in (ch j).val.target,
      ρ j ((ch j).val.symm z) *
        extDerivWithin (fun w => (ρ i ((ch j).val.symm w)) • η (ch j) w)
          (ch j).val.target z (orientedBasis m) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfun : Set.EqOn
        (fun z => ρ j ((ch j).val.symm z) *
          extDerivWithin (η (ch j)) (ch j).val.target z (orientedBasis m))
        (fun z => ∑ i : S, ρ j ((ch j).val.symm z) *
          extDerivWithin (fun w => (ρ i ((ch j).val.symm w)) • η (ch j) w)
            (ch j).val.target z (orientedBasis m))
        (ch j).val.target := by
      intro z hz
      dsimp only
      have hη_eq : Set.EqOn (η (ch j))
          (fun w => ∑ i : S, (ρ i ((ch j).val.symm w)) • η (ch j) w) (ch j).val.target :=
        fun w _ => by dsimp only; rw [← Finset.sum_smul, hρ_sum ((ch j).val.symm w), one_smul]
      rw [extDerivWithin_congr' hη_eq hz]
      have hdiff : ∀ i ∈ (Finset.univ : Finset S),
          DifferentiableWithinAt ℝ (fun w => (ρ i ((ch j).val.symm w)) • η (ch j) w)
            (ch j).val.target z := fun i _ =>
        (((smooth_in_chart (ρ i) (ch j)).smul (hηs (ch j))).contDiffWithinAt hz).differentiableWithinAt
          (by simp)
      rw [extDerivWithin_finset_sum Finset.univ (ch j).val.open_target hz _ hdiff,
        ContinuousAlternatingMap.sum_apply, Finset.mul_sum]
    rw [setIntegral_congr_fun (ch j).val.open_target.measurableSet hfun]
    exact integral_finset_sum Finset.univ fun i _ =>
      hρ_intOn j _ (extDerivWithin_contOn (ch j) (fun w => (ρ i ((ch j).val.symm w)) • η (ch j) w)
        ((smooth_in_chart (ρ i) (ch j)).smul (hηs (ch j))))
  -- Step 3: Show each `i`-summand equals `0`
  have hI_zero : ∀ i : S, ∑ j : S, ∫ z in (ch j).val.target,
      ρ j ((ch j).val.symm z) *
        extDerivWithin (fun w => (ρ i ((ch j).val.symm w)) • η (ch j) w)
          (ch j).val.target z (orientedBasis m) = 0 := by
    intro i
    let βi : ComplexCoordinates (m + 1) → ComplexCoordinates (m + 1) [⋀^Fin (2 * m + 1)]→L[ℝ] ℝ :=
      fun z => if z ∈ (ch i).val.target then (ρ i ((ch i).val.symm z)) • η (ch i) z else 0
    have hβ_supp_sub : Function.support βi ⊆ (ch i).val '' tsupport (ρ i) := by
      intro z hz
      by_cases hzt : z ∈ (ch i).val.target
      · simp only [βi, hzt, ↓reduceIte, Function.mem_support] at hz
        have hρne : ρ i ((ch i).val.symm z) ≠ 0 := fun h0 => hz (by simp [h0])
        exact ⟨(ch i).val.symm z, subset_tsupport _ hρne, (ch i).val.right_inv hzt⟩
      · simp only [βi, hzt, ↓reduceIte, Function.mem_support, ne_eq, not_true_eq_false] at hz
    have hβ_compact : HasCompactSupport βi :=
      HasCompactSupport.of_support_subset_isCompact (hK_compact i) hβ_supp_sub
    have hβ_smooth : ContDiff ℝ 1 βi := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hzt : z ∈ (ch i).val.target
      · have hev : βi =ᶠ[𝓝 z] fun w => (ρ i ((ch i).val.symm w)) • η (ch i) w :=
          Filter.eventually_of_mem ((ch i).val.open_target.mem_nhds hzt) fun w hw => if_pos hw
        have hcd_at : ContDiffAt ℝ ∞ (fun w => (ρ i ((ch i).val.symm w)) • η (ch i) w) z :=
          ((smooth_in_chart (ρ i) (ch i)).smul (hηs (ch i))).contDiffAt
            ((ch i).val.open_target.mem_nhds hzt)
        exact (hcd_at.of_le (by simp)).congr_of_eventuallyEq hev
      · have hnotK : z ∉ (ch i).val '' tsupport (ρ i) := fun hk => hzt (hK_sub i hk)
        have hopen : IsOpen ((ch i).val '' tsupport (ρ i))ᶜ := (hK_compact i).isClosed.isOpen_compl
        have hev : βi =ᶠ[𝓝 z] 0 :=
          Filter.eventually_of_mem (hopen.mem_nhds hnotK) fun w hw => by
            by_contra hne0; exact hw (hβ_supp_sub hne0)
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hβ_eq : ∀ w ∈ (ch i).val.target,
        extDeriv βi w =
          extDerivWithin (fun z => (ρ i ((ch i).val.symm z)) • η (ch i) z) (ch i).val.target w := by
      intro w hw
      have hev : βi =ᶠ[𝓝 w] fun z => (ρ i ((ch i).val.symm z)) • η (ch i) z :=
        Filter.eventually_of_mem ((ch i).val.open_target.mem_nhds hw) fun y hy => if_pos hy
      rw [hev.extDeriv_eq]
      simp only [extDeriv, extDerivWithin, fderivWithin_of_isOpen (ch i).val.open_target hw]
    have hcd_d : Continuous (fun w => extDeriv βi w (orientedBasis m)) :=
      (ContinuousAlternatingMap.apply ℝ _ ℝ (orientedBasis m)).continuous.comp <|
        (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ _ ℝ).continuous.comp
          (hβ_smooth.continuous_fderiv one_ne_zero)
    have hsupp_d_sub : Function.support (fun w => extDeriv βi w (orientedBasis m)) ⊆
        (ch i).val '' tsupport (ρ i) := by
      intro w hw
      by_contra hnotK
      have hnotβ : w ∉ tsupport βi := fun htb =>
        hnotK (closure_minimal hβ_supp_sub (hK_compact i).isClosed htb)
      have hevβ : βi =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hnotβ
      have hd0 : extDeriv βi w = 0 := by
        rw [hevβ.extDeriv_eq]
        change extDeriv (fun _ => (0 : ComplexCoordinates (m + 1) [⋀^Fin (2 * m + 1)]→L[ℝ] ℝ)) w = 0
        ext v
        simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      exact hw (by simp [hd0])
    have hint_j : ∀ j : S, IntegrableOn
        (fun w => ρ j ((ch i).val.symm w) * extDeriv βi w (orientedBasis m))
        (ch i).val.target volume := by
      intro j
      have hcont_prod : Continuous (fun w => ρ j ((ch i).val.symm w) * extDeriv βi w (orientedBasis m)) := by
        rw [continuous_iff_continuousAt]
        intro w
        by_cases hwt : w ∈ (ch i).val.target
        · exact ((smooth_in_chart (ρ j) (ch i)).continuousOn.continuousAt
            ((ch i).val.open_target.mem_nhds hwt)).mul hcd_d.continuousAt
        · have hnotK : w ∉ (ch i).val '' tsupport (ρ i) := fun hk => hwt (hK_sub i hk)
          have hopen : IsOpen ((ch i).val '' tsupport (ρ i))ᶜ := (hK_compact i).isClosed.isOpen_compl
          have hev : (fun y => ρ j ((ch i).val.symm y) * extDeriv βi y (orientedBasis m)) =ᶠ[𝓝 w] 0 :=
            Filter.eventually_of_mem (hopen.mem_nhds hnotK) fun y hy => by
              have hnot_supp : y ∉ Function.support (fun z => extDeriv βi z (orientedBasis m)) :=
                fun hs => hy (hsupp_d_sub hs)
              simp only [Function.mem_support, ne_eq, not_not] at hnot_supp
              simp [hnot_supp]
          exact continuousAt_const.congr hev.symm
      have hsupp_prod : HasCompactSupport (fun w => ρ j ((ch i).val.symm w) * extDeriv βi w (orientedBasis m)) :=
        HasCompactSupport.of_support_subset_isCompact (hK_compact i) fun w hw =>
          hsupp_d_sub (fun h0 => hw (by simp [h0]))
      exact (hcont_prod.integrable_of_hasCompactSupport hsupp_prod).integrableOn
    calc ∑ j : S, ∫ z in (ch j).val.target,
          ρ j ((ch j).val.symm z) *
            extDerivWithin (fun w => (ρ i ((ch j).val.symm w)) • η (ch j) w)
              (ch j).val.target z (orientedBasis m)
        = ∑ j : S, ∫ w in (ch i).val.target,
            ρ j ((ch i).val.symm w) * extDeriv βi w (orientedBasis m) :=
          Finset.sum_congr rfl fun j _ =>
            chart_change_term ch ρ hρ_sub η hηs hηc i j βi hβ_eq
      _ = ∫ w in (ch i).val.target,
            ∑ j : S, ρ j ((ch i).val.symm w) * extDeriv βi w (orientedBasis m) :=
          (integral_finset_sum Finset.univ fun j _ => hint_j j).symm
      _ = ∫ w in (ch i).val.target, extDeriv βi w (orientedBasis m) := by
          refine setIntegral_congr_fun (ch i).val.open_target.measurableSet fun w _ => ?_
          rw [← Finset.sum_mul, hρ_sum ((ch i).val.symm w), one_mul]
      _ = ∫ w : ComplexCoordinates (m + 1), extDeriv βi w (orientedBasis m) := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_
          by_contra hne0
          exact hw (hK_sub i (hsupp_d_sub hne0))
      _ = 0 := integral_extDeriv_eq_zero hβ_smooth hβ_compact
  have hI_eq_zero : I_total = 0 := by
    rw [hI_split]
    exact Finset.sum_eq_zero fun i _ => hI_zero i
  linarith

end

end OMA.P_mo_372593_R1_H2

theorem OMA.solution : OMA.R_mo_372593_R1.H2 :=
  OMA.P_mo_372593_R1_H2.main_proof
