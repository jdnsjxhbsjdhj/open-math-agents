import OMAStatements.S_mo_180240
import Mathlib

/-!
Complete proof of `mo-180240`: sharp branch-order classification for `C²(S²)` limits of
Alexandrov-embedded spheres (ball immersions in `ℝ³`).
-/

namespace OMA.P1_mo_180240

open OMA.S_mo_180240

noncomputable def mkE2 (x y : ℝ) : E2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

noncomputable def mkE3 (x y z : ℝ) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

@[simp] lemma mkE2_zero (x y : ℝ) : (mkE2 x y) 0 = x := rfl
@[simp] lemma mkE2_one (x y : ℝ) : (mkE2 x y) 1 = y := rfl
@[simp] lemma mkE3_zero (x y z : ℝ) : (mkE3 x y z) 0 = x := rfl
@[simp] lemma mkE3_one (x y z : ℝ) : (mkE3 x y z) 1 = y := rfl
@[simp] lemma mkE3_two (x y z : ℝ) : (mkE3 x y z) 2 = z := rfl

/-! ### Basic Euclidean, complex, and determinant helpers -/

noncomputable def e20 : E2 := mkE2 1 0
noncomputable def e21 : E2 := mkE2 0 1
noncomputable def e3Basis (j : Fin 3) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (Pi.single j 1)

lemma norm_sq_E2 (w : E2) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

lemma norm_sq_E3 (p : E3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]

lemma inner_E2 (u v : E2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]

lemma inner_E3 (u v : E3) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp [mul_comm]

lemma contDiff_coord_E2 (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun w : E2 => w i) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ)).contDiff

lemma contDiff_coord_E3 (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun p : E3 => p i) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ)).contDiff

lemma contDiff_mkE3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f0 f1 f2 : E → ℝ}
    (h0 : ContDiff ℝ n f0) (h1 : ContDiff ℝ n f1) (h2 : ContDiff ℝ n f2) :
    ContDiff ℝ n (fun x => mkE3 (f0 x) (f1 x) (f2 x)) := by
  change ContDiff ℝ n (fun x => (EuclideanSpace.equiv (Fin 3) ℝ).symm ![f0 x, f1 x, f2 x])
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp ?_
  rw [contDiff_pi]; intro i; fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

noncomputable def crossE3 (u v : E3) : E3 :=
  mkE3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

noncomputable def det3 (v0 v1 v2 : E3) : ℝ :=
  (Matrix.of fun i j : Fin 3 => match j with | 0 => v0 i | 1 => v1 i | 2 => v2 i).det

lemma det3_crossE3 (u v : E3) : det3 u v (crossE3 u v) = ‖crossE3 u v‖ ^ 2 := by
  rw [norm_sq_E3]; simp only [det3, Matrix.det_fin_three, Matrix.of_apply, crossE3,
    mkE3_zero, mkE3_one, mkE3_two]; ring

lemma det3_smul_left (c : ℝ) (v0 v1 v2 : E3) : det3 (c • v0) v1 v2 = c * det3 v0 v1 v2 := by
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul]; ring

lemma det3_smul_mid (c : ℝ) (v0 v1 v2 : E3) : det3 v0 (c • v1) v2 = c * det3 v0 v1 v2 := by
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul]; ring

lemma det3_smul_right (c : ℝ) (v0 v1 v2 : E3) : det3 v0 v1 (c • v2) = c * det3 v0 v1 v2 := by
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul]; ring

lemma clm_inj_of_det3_ne_zero (L : E3 →L[ℝ] E3)
    (hdet : det3 (L (e3Basis 0)) (L (e3Basis 1)) (L (e3Basis 2)) ≠ 0) :
    Function.Injective L := by
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 => match j with
      | 0 => (L (e3Basis 0)) i | 1 => (L (e3Basis 1)) i | 2 => (L (e3Basis 2)) i
  have hM_eq : ∀ v : E3, ∀ i : Fin 3, (L v) i = M.mulVec (fun j => v j) i := by
    intro v i
    have hv : v = v 0 • e3Basis 0 + v 1 • e3Basis 1 + v 2 • e3Basis 2 := by
      ext k; fin_cases k <;> simp [e3Basis]
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
    change (v 0 * (L (e3Basis 0)) i + v 1 * (L (e3Basis 1)) i) + v 2 * (L (e3Basis 2)) i = _
    ring
  intro u v huv
  have hdiff : L (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hmv : M.mulVec (fun j => (u - v) j) = 0 := by
    ext i; rw [← hM_eq (u - v) i, hdiff]; rfl
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hinv : (fun j => (u - v) j) = 0 := by
    calc (fun j => (u - v) j)
        = (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec (fun j => (u - v) j) := (Matrix.one_mulVec _).symm
      _ = (M⁻¹ * M).mulVec (fun j => (u - v) j) := by rw [Matrix.nonsing_inv_mul _ hunit]
      _ = M⁻¹.mulVec (M.mulVec (fun j => (u - v) j)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmv, Matrix.mulVec_zero]
  exact sub_eq_zero.mp (by ext i; exact congr_fun hinv i)

noncomputable def e2ToC : E2 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 0) +
    (Complex.I • Complex.ofRealCLM).comp (EuclideanSpace.proj (𝕜 := ℝ) 1)

noncomputable def cToE3 : ℂ →L[ℝ] E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => match i with
      | 0 => Complex.reCLM
      | 1 => Complex.imCLM
      | 2 => 0)

lemma e2ToC_apply (w : E2) : e2ToC w = ⟨w 0, w 1⟩ := by
  apply Complex.ext <;> simp [e2ToC]

lemma norm_e2ToC (w : E2) : ‖e2ToC w‖ = ‖w‖ := by
  have hsq : ‖e2ToC w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, norm_sq_E2, e2ToC_apply]; ring
  nlinarith [norm_nonneg (e2ToC w), norm_nonneg w]

lemma e2ToC_inj : Function.Injective e2ToC := fun u v h => by
  have hre := congr_arg Complex.re h
  have him := congr_arg Complex.im h
  simp only [e2ToC_apply] at hre him
  ext i; fin_cases i
  · exact hre
  · exact him

lemma complexPow3_eq (k : ℕ) (w : E2) : complexPow3 k w = cToE3 ((e2ToC w) ^ k) := by
  ext i; fin_cases i <;> simp [complexPow3, cToE3, e2ToC_apply]

lemma complexPow3_contDiff (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (complexPow3 k) := by
  have heq : complexPow3 k = fun w => cToE3 ((e2ToC w) ^ k) := funext (complexPow3_eq k)
  rw [heq]; exact cToE3.contDiff.comp ((e2ToC.contDiff).pow k)

lemma cToE3_apply (z : ℂ) : cToE3 z = mkE3 z.re z.im 0 := by
  ext i; fin_cases i <;> rfl

lemma complexPow3_norm (k : ℕ) (w : E2) : ‖complexPow3 k w‖ = ‖w‖ ^ k := by
  have hsq : ‖complexPow3 k w‖ ^ 2 = (‖w‖ ^ k) ^ 2 := by
    rw [complexPow3_eq, cToE3_apply, norm_sq_E3]
    simp only [mkE3_zero, mkE3_one, mkE3_two]
    have := Complex.sq_norm ((e2ToC w) ^ k)
    rw [Complex.normSq_apply, norm_pow, norm_e2ToC] at this
    nlinarith
  nlinarith [norm_nonneg (complexPow3 k w), pow_nonneg (norm_nonneg w) k]

lemma complexPow3_hasFDerivAt (k : ℕ) (w : E2) :
    HasFDerivAt (complexPow3 k)
      (cToE3.comp ((((k : ℂ) * (e2ToC w) ^ (k - 1)) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
        |>.comp e2ToC)) w := by
  have heq : complexPow3 k = fun u => cToE3 ((e2ToC u) ^ k) := funext (complexPow3_eq k)
  rw [heq]
  have hpow : HasDerivAt (fun z : ℂ => z ^ k) ((k : ℂ) * (e2ToC w) ^ (k - 1)) (e2ToC w) :=
    hasDerivAt_pow k (e2ToC w)
  have hfpow : HasFDerivAt (fun z : ℂ => z ^ k)
      ((((k : ℂ) * (e2ToC w) ^ (k - 1)) •
        ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) (e2ToC w) := by
    have heq_clm :
        (ContinuousLinearMap.toSpanSingleton ℂ ((k : ℂ) * (e2ToC w) ^ (k - 1))).restrictScalars ℝ =
        (((k : ℂ) * (e2ToC w) ^ (k - 1)) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ := by
      ext z; simp [mul_comm]
    rw [← heq_clm]
    exact hpow.hasFDerivAt.restrictScalars ℝ
  exact cToE3.hasFDerivAt.comp w (hfpow.comp w e2ToC.hasFDerivAt)

lemma stereoNorth_contDiff : ContDiff ℝ (⊤ : ℕ∞) stereoNorth := by
  have h0 := contDiff_coord_E2 0
  have h1 := contDiff_coord_E2 1
  have hr2 : ContDiff ℝ (⊤ : ℕ∞) (fun w : E2 => w 0 ^ 2 + w 1 ^ 2) := (h0.pow 2).add (h1.pow 2)
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun w : E2 => 1 + (w 0 ^ 2 + w 1 ^ 2)) := contDiff_const.add hr2
  have hne : ∀ w : E2, 1 + (w 0 ^ 2 + w 1 ^ 2) ≠ 0 := fun w => by positivity
  exact contDiff_mkE3 ((contDiff_const.mul h0).div hden hne)
    ((contDiff_const.mul h1).div hden hne) ((contDiff_const.sub hr2).div hden hne)

lemma stereoSouth_contDiff : ContDiff ℝ (⊤ : ℕ∞) stereoSouth := by
  have h0 := contDiff_coord_E2 0
  have h1 := contDiff_coord_E2 1
  have hr2 : ContDiff ℝ (⊤ : ℕ∞) (fun w : E2 => w 0 ^ 2 + w 1 ^ 2) := (h0.pow 2).add (h1.pow 2)
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun w : E2 => 1 + (w 0 ^ 2 + w 1 ^ 2)) := contDiff_const.add hr2
  have hne : ∀ w : E2, 1 + (w 0 ^ 2 + w 1 ^ 2) ≠ 0 := fun w => by positivity
  exact contDiff_mkE3 ((contDiff_const.mul h0).div hden hne)
    ((contDiff_const.mul h1).div hden hne) ((hr2.sub contDiff_const).div hden hne)

noncomputable def polarE2 (r θ : ℝ) : E2 := mkE2 (r * Real.cos θ) (r * Real.sin θ)

lemma complex_polar_pow (r φ : ℝ) (m : ℕ) :
    (⟨r * Real.cos φ, r * Real.sin φ⟩ : ℂ) ^ m =
      ⟨r ^ m * Real.cos ((m : ℝ) * φ), r ^ m * Real.sin ((m : ℝ) * φ)⟩ := by
  induction m with
  | zero => apply Complex.ext <;> simp
  | succ m ih =>
    rw [pow_succ, ih]
    apply Complex.ext <;>
      · simp only [Complex.mul_re, Complex.mul_im, Nat.cast_succ, add_mul, one_mul,
          Real.cos_add, Real.sin_add, pow_succ]
        ring

lemma exists_polarE2 (w : E2) : ∃ θ : ℝ, polarE2 ‖w‖ θ = w := by
  by_cases hw : w = 0
  · refine ⟨0, ?_⟩; subst hw; ext i; fin_cases i <;> simp [polarE2]
  · set z : ℂ := ⟨w 0, w 1⟩
    have hznorm : ‖z‖ = ‖w‖ := by
      have hsq : ‖z‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, norm_sq_E2]; dsimp [z]; ring
      nlinarith [norm_nonneg z, norm_nonneg w]
    refine ⟨Complex.arg z, ?_⟩
    ext i; fin_cases i
    · simp only [polarE2, ← hznorm]; exact Complex.norm_mul_cos_arg z
    · simp only [polarE2, ← hznorm]; exact Complex.norm_mul_sin_arg z

lemma hasDerivAt_mkE3 {f0 f1 f2 : ℝ → ℝ} {d0 d1 d2 t : ℝ}
    (h0 : HasDerivAt f0 d0 t) (h1 : HasDerivAt f1 d1 t) (h2 : HasDerivAt f2 d2 t) :
    HasDerivAt (fun s => mkE3 (f0 s) (f1 s) (f2 s)) (mkE3 d0 d1 d2) t := by
  have hpi : HasDerivAt (fun s => ![f0 s, f1 s, f2 s]) ![d0, d1, d2] t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    hpi

lemma hasDerivAt_polarE2_r (r θ : ℝ) :
    HasDerivAt (fun s => polarE2 s θ) (mkE2 (Real.cos θ) (Real.sin θ)) r := by
  have hpi : HasDerivAt (fun s => ![s * Real.cos θ, s * Real.sin θ]) ![Real.cos θ,
    Real.sin θ] r := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa using (hasDerivAt_id r).mul_const (Real.cos θ)
    · simpa using (hasDerivAt_id r).mul_const (Real.sin θ)
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r
    hpi

lemma hasDerivAt_polarE2_θ (r θ : ℝ) :
    HasDerivAt (fun φ => polarE2 r φ) (mkE2 (-r * Real.sin θ) (r * Real.cos θ)) θ := by
  have hpi : HasDerivAt (fun φ => ![r * Real.cos φ, r * Real.sin φ])
      ![-r * Real.sin θ, r * Real.cos θ] θ := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos θ).const_mul r
    · simpa using (Real.hasDerivAt_sin θ).const_mul r
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ
    hpi

/-! ### Step 1: Smooth radial cutoff `rho`, `rho2`, and planar immersion `Phi` -/

noncomputable def bump0 : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1, by norm_num, by norm_num⟩

noncomputable def rho (s : ℝ) : ℝ := bump0 s
noncomputable def rho2 (s : ℝ) : ℝ := rho (s / 8)

lemma rho_contDiff : ContDiff ℝ (⊤ : ℕ∞) rho := bump0.contDiff

lemma rho2_contDiff : ContDiff ℝ (⊤ : ℕ∞) rho2 :=
  rho_contDiff.comp (contDiff_id.div_const 8)

lemma rho_one_of_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 4) : rho s = 1 :=
  bump0.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hs0]; exact hs)

lemma rho_zero_of_ge {s : ℝ} (hs : 1 ≤ s) : rho s = 0 :=
  bump0.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; exact hs)

lemma rho_nonneg (s : ℝ) : 0 ≤ rho s := bump0.nonneg
lemma rho_le_one (s : ℝ) : rho s ≤ 1 := bump0.le_one

lemma rho2_one_of_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 2) : rho2 s = 1 :=
  rho_one_of_le (by linarith) (by linarith)

lemma rho2_zero_of_ge {s : ℝ} (hs : 8 ≤ s) : rho2 s = 0 :=
  rho_zero_of_ge (by linarith)

lemma rho2_nonneg (s : ℝ) : 0 ≤ rho2 s := rho_nonneg _
lemma rho2_le_one (s : ℝ) : rho2 s ≤ 1 := rho_le_one _

lemma exists_deriv_rho_bound : ∃ M1 : ℝ, 0 ≤ M1 ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, |deriv rho s| ≤ M1 := by
  have hcont : Continuous (fun s => |deriv rho s|) :=
    (rho_contDiff.continuous_deriv (by simp)).abs
  obtain ⟨s0, _, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, by norm_num, by norm_num⟩ hcont.continuousOn
  exact ⟨|deriv rho s0|, abs_nonneg _, fun s hs => hmax hs⟩

noncomputable def Phi (m : ℕ) (α : ℝ) (w : E2) : E3 :=
  let z : ℂ := ⟨w 0, w 1⟩
  let r2 : ℝ := w 0 ^ 2 + w 1 ^ 2
  mkE3 ((z ^ (2 * m + 1)).re + α * rho r2 * w 0)
       ((z ^ (2 * m + 1)).im - α * rho r2 * w 1)
       (rho r2 * (z ^ (m + 1)).im)

lemma Phi_contDiff (m : ℕ) (α : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (Phi m α) := by
  have h0 := contDiff_coord_E2 0
  have h1 := contDiff_coord_E2 1
  have hr2 : ContDiff ℝ (⊤ : ℕ∞) (fun w : E2 => w 0 ^ 2 + w 1 ^ 2) := (h0.pow 2).add (h1.pow 2)
  have hrho : ContDiff ℝ (⊤ : ℕ∞) (fun w : E2 => rho (w 0 ^ 2 + w 1 ^ 2)) := rho_contDiff.comp hr2
  have hzk : ContDiff ℝ (⊤ : ℕ∞) (fun w : E2 => (⟨w 0, w 1⟩ : ℂ) ^ (2 * m + 1)) := by
    have : (fun w : E2 => (⟨w 0, w 1⟩ : ℂ) ^ (2 * m + 1)) = fun w => (e2ToC w) ^ (2 * m + 1) := by
      funext w; rw [e2ToC_apply]
    rw [this]; exact (e2ToC.contDiff).pow (2 * m + 1)
  have hzm : ContDiff ℝ (⊤ : ℕ∞) (fun w : E2 => (⟨w 0, w 1⟩ : ℂ) ^ (m + 1)) := by
    have : (fun w : E2 => (⟨w 0, w 1⟩ : ℂ) ^ (m + 1)) = fun w => (e2ToC w) ^ (m + 1) := by
      funext w; rw [e2ToC_apply]
    rw [this]; exact (e2ToC.contDiff).pow (m + 1)
  exact contDiff_mkE3
    ((Complex.reCLM.contDiff.comp hzk).add ((contDiff_const.mul hrho).mul h0))
    ((Complex.imCLM.contDiff.comp hzk).sub ((contDiff_const.mul hrho).mul h1))
    (hrho.mul (Complex.imCLM.contDiff.comp hzm))

lemma Phi_eq_complexPow3_of_norm_ge (m : ℕ) (α : ℝ) {w : E2} (hw : 1 ≤ ‖w‖) :
    Phi m α w = complexPow3 (2 * m + 1) w := by
  have hr2 : 1 ≤ w 0 ^ 2 + w 1 ^ 2 := by rw [← norm_sq_E2]; nlinarith [norm_nonneg w]
  have hrho0 : rho (w 0 ^ 2 + w 1 ^ 2) = 0 := rho_zero_of_ge hr2
  ext i; fin_cases i <;> simp [Phi, complexPow3, hrho0]

noncomputable def proj12C : E3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 0) +
    (Complex.I • Complex.ofRealCLM).comp (EuclideanSpace.proj (𝕜 := ℝ) 1)

lemma proj12C_apply (p : E3) : proj12C p = ⟨p 0, p 1⟩ := by
  apply Complex.ext <;> simp [proj12C]

lemma proj12C_Phi (m : ℕ) (α : ℝ) (w : E2) :
    proj12C (Phi m α w) = (e2ToC w) ^ (2 * m + 1) +
      ((α * rho (w 0 ^ 2 + w 1 ^ 2) : ℝ) : ℂ) * star (e2ToC w) := by
  apply Complex.ext <;>
    simp [proj12C_apply, Phi, e2ToC_apply, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]

lemma hasFDerivAt_norm_sq_E2 (w : E2) :
    HasFDerivAt (fun u : E2 => u 0 ^ 2 + u 1 ^ 2)
      ((2 : ℝ) • (innerSL ℝ w)) w := by
  have h := (hasFDerivAt_id w).inner ℝ (hasFDerivAt_id w)
  have heq : (fun u : E2 => u 0 ^ 2 + u 1 ^ 2) = fun u => inner ℝ u u := by
    funext u; rw [real_inner_self_eq_norm_sq, norm_sq_E2]
  rw [heq]
  refine h.congr_fderiv ?_
  ext v; simp [two_mul, real_inner_comm]

lemma Phi_fderiv_inj_inner {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα_pos : 0 < α)
    {w v : E2} (hw_lt : ‖w‖ < 1 / 2) (hv : fderiv ℝ (Phi m α) w v = 0) : v = 0 := by
  set k := 2 * m + 1
  have hPhi_d : HasFDerivAt (Phi m α) (fderiv ℝ (Phi m α) w) w :=
    ((Phi_contDiff m α).differentiable (by simp) w).hasFDerivAt
  have hev : Phi m α =ᶠ[nhds w] fun u =>
      mkE3 (((e2ToC u) ^ k).re + α * u 0)
           (((e2ToC u) ^ k).im - α * u 1)
           (((e2ToC u) ^ (m + 1)).im) := by
    have hopen : IsOpen {u : E2 | ‖u‖ < 1 / 2} := isOpen_lt continuous_norm continuous_const
    refine Filter.eventually_of_mem (hopen.mem_nhds hw_lt) fun u hu => ?_
    have hu' : ‖u‖ < 1 / 2 := hu
    have hr2 : u 0 ^ 2 + u 1 ^ 2 ≤ 1 / 4 := by
      rw [← norm_sq_E2]; nlinarith [norm_nonneg u, hu']
    have hrho1 : rho (u 0 ^ 2 + u 1 ^ 2) = 1 := rho_one_of_le (by positivity) hr2
    simp only [Phi, hrho1, mul_one, one_mul, e2ToC_apply, k]
  let starCLM : E2 →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap.comp e2ToC
  have hev12 : proj12C ∘ Phi m α =ᶠ[nhds w] fun u => (e2ToC u) ^ k + α • starCLM u := by
    refine hev.mono fun u hu => ?_
    simp only [Function.comp_apply, hu, proj12C_apply, starCLM, ContinuousLinearMap.comp_apply,
      mkE3_zero, mkE3_one, Complex.real_smul]
    apply Complex.ext <;> simp [e2ToC_apply, sub_eq_add_neg]
  have hev2 : (fun u => (Phi m α u) 2) =ᶠ[nhds w] fun u => ((e2ToC u) ^ (m + 1)).im := by
    refine hev.mono fun u hu => ?_
    simp [hu]
  have hpow_d : ∀ n : ℕ, HasFDerivAt (fun u : E2 => (e2ToC u) ^ n)
      ((((n : ℂ) * (e2ToC w) ^ (n - 1)) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
        |>.comp e2ToC) w := fun n => by
    have hpow : HasDerivAt (fun z : ℂ => z ^ n) ((n : ℂ) * (e2ToC w) ^ (n - 1)) (e2ToC w) :=
      hasDerivAt_pow n (e2ToC w)
    have heq_clm :
        (ContinuousLinearMap.toSpanSingleton ℂ ((n : ℂ) * (e2ToC w) ^ (n - 1))).restrictScalars ℝ =
        (((n : ℂ) * (e2ToC w) ^ (n - 1)) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ := by
      ext z; simp [mul_comm]
    rw [← heq_clm]
    exact (hpow.hasFDerivAt.restrictScalars ℝ).comp w e2ToC.hasFDerivAt
  have hd12 : HasFDerivAt (proj12C ∘ Phi m α)
      (((((k : ℂ) * (e2ToC w) ^ (2 * m)) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
        |>.comp e2ToC) + α • starCLM) w := by
    have h1 := (hpow_d k).add (starCLM.hasFDerivAt.const_smul α)
    have hk1 : k - 1 = 2 * m := rfl
    rw [hk1] at h1
    exact h1.congr_of_eventuallyEq hev12
  have hd2 : HasFDerivAt (fun u => (Phi m α u) 2)
      (Complex.imCLM.comp
        (((((m + 1 : ℕ) : ℂ) * (e2ToC w) ^ m) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
          |>.comp e2ToC)) w := by
    have h1 := Complex.imCLM.hasFDerivAt.comp w (hpow_d (m + 1))
    simp only [Nat.add_sub_cancel] at h1
    exact h1.congr_of_eventuallyEq hev2
  have eq1 : (k : ℂ) * (e2ToC w) ^ (2 * m) * e2ToC v + (α : ℂ) * star (e2ToC v) = 0 := by
    have hc := (proj12C.hasFDerivAt.comp w hPhi_d).unique hd12
    have h0 := congr_arg (fun L : E2 →L[ℝ] ℂ => L v) hc
    simp [hv, starCLM, Complex.real_smul, mul_assoc] at h0
    rw [Complex.star_def]
    linear_combination h0.symm
  have eq2 : (((m + 1 : ℕ) : ℂ) * (e2ToC w) ^ m * e2ToC v).im = 0 := by
    have hc := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp w
      hPhi_d).unique hd2
    have h0 := congr_arg (fun L : E2 →L[ℝ] ℝ => L v) hc
    simp [hv, mul_assoc] at h0
    have h1 := h0.resolve_left (by positivity : (m : ℝ) + 1 ≠ 0)
    rw [mul_assoc, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
      Complex.mul_im, h1, mul_zero]
  have hnorm_eq : (k : ℝ) * ‖w‖ ^ (2 * m) * ‖v‖ = α * ‖v‖ := by
    have h1 := congr_arg norm (eq_neg_of_add_eq_zero_left eq1)
    simp only [norm_mul, norm_pow, Complex.norm_natCast, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hα_pos, norm_star, norm_e2ToC] at h1
    exact h1
  by_cases hcrit : (k : ℝ) * ‖w‖ ^ (2 * m) = α
  · have hw_ne : e2ToC w ≠ 0 := by
      intro h0
      have hw0 : ‖w‖ = 0 := by rw [← norm_e2ToC, h0, norm_zero]
      rw [hw0, zero_pow (by omega : 2 * m ≠ 0), mul_zero] at hcrit; linarith
    set z := e2ToC w
    set dz := e2ToC v
    have hmul_star := congr_arg (fun c : ℂ => star (z ^ m) * c) eq1
    simp only [mul_zero, mul_add] at hmul_star
    have hstar_z : star (z ^ m) * z ^ (2 * m) = ((‖w‖ ^ (2 * m) : ℝ) : ℂ) * z ^ m := by
      have h1 : z ^ (2 * m) = z ^ m * z ^ m := by rw [← pow_add]; congr 1; omega
      rw [h1, ← mul_assoc, star_pow, ← mul_pow]
      have hsz : star z * z = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', ← norm_e2ToC, Complex.ofReal_pow]
      rw [hsz, ← Complex.ofReal_pow, ← pow_mul]
    have hstep : (α : ℂ) * (z ^ m * dz + star (z ^ m * dz)) = 0 := by
      have h1 : star (z ^ m) * ((k : ℂ) * z ^ (2 * m) * dz) = (α : ℂ) * (z ^ m * dz) := by
        calc star (z ^ m) * ((k : ℂ) * z ^ (2 * m) * dz)
            = (k : ℂ) * (star (z ^ m) * z ^ (2 * m)) * dz := by ring
          _ = ((k : ℝ) * ‖w‖ ^ (2 * m) : ℝ) * (z ^ m * dz) := by
              rw [hstar_z]; push_cast; ring
          _ = (α : ℂ) * (z ^ m * dz) := by rw [hcrit]
      have h2 : star (z ^ m) * ((α : ℂ) * star dz) = (α : ℂ) * star (z ^ m * dz) := by
        rw [star_mul]; ring
      rw [h1, h2, ← mul_add] at hmul_star
      exact hmul_star
    have hsum0 : z ^ m * dz + star (z ^ m * dz) = 0 :=
      (mul_eq_zero.mp hstep).resolve_left (by exact_mod_cast hα_pos.ne')
    have hre0 : (z ^ m * dz).re = 0 := by
      have h1 := congr_arg Complex.re hsum0
      rw [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at h1
      linarith
    have him0 : (z ^ m * dz).im = 0 := by
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have h1 : (((m + 1 : ℕ) : ℂ) * (z ^ m * dz)).im = ((m + 1 : ℕ) : ℝ) * (z ^ m * dz).im := by
        rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
      rw [mul_assoc] at eq2
      rw [h1] at eq2
      exact (mul_eq_zero.mp eq2).resolve_left hm1.ne'
    have hprod0 : z ^ m * dz = 0 := Complex.ext hre0 him0
    have hdz0 : dz = 0 := (mul_eq_zero.mp hprod0).resolve_left (pow_ne_zero m hw_ne)
    exact e2ToC_inj (by rw [map_zero]; exact hdz0)
  · have hv_norm0 : ‖v‖ = 0 := by
      have : ((k : ℝ) * ‖w‖ ^ (2 * m) - α) * ‖v‖ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hcrit)
    exact norm_eq_zero.mp hv_norm0

lemma Phi_fderiv_inj {m : ℕ} (hm : 1 ≤ m) {M1 α : ℝ} (hM1 : 0 ≤ M1)
    (hder_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |deriv rho s| ≤ M1)
    (hα_pos : 0 < α)
    (hα_le : α * (1 + 2 * M1) ≤ ((2 * m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * m) / 2)
    (w : E2) : Function.Injective (fderiv ℝ (Phi m α) w) := by
  set k := 2 * m + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  -- Prove injectivity by showing kernel is {0}
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hPhi_d : HasFDerivAt (Phi m α) (fderiv ℝ (Phi m α) w) w :=
    ((Phi_contDiff m α).differentiable (by simp) w).hasFDerivAt
  -- Case 1: ‖w‖ > 1 — locally Phi = complexPow3 k
  by_cases hw_gt1 : 1 < ‖w‖
  · have hev : Phi m α =ᶠ[nhds w] complexPow3 k := by
      have hopen : IsOpen {u : E2 | 1 < ‖u‖} := isOpen_lt continuous_const continuous_norm
      exact Filter.eventually_of_mem (hopen.mem_nhds hw_gt1) fun u hu =>
        Phi_eq_complexPow3_of_norm_ge m α (le_of_lt hu)
    have hfd_eq : fderiv ℝ (Phi m α) w = fderiv ℝ (complexPow3 k) w := hev.fderiv_eq
    rw [hfd_eq, (complexPow3_hasFDerivAt k w).fderiv] at hv
    have hzero : ((k : ℂ) * (e2ToC w) ^ (k - 1)) * e2ToC v = 0 := by
      have h0 := congr_arg (fun p : E3 => p 0) hv
      have h1 := congr_arg (fun p : E3 => p 1) hv
      simp [cToE3] at h0 h1
      apply Complex.ext
      · simpa [Complex.mul_re] using h0
      · simpa [Complex.mul_im] using h1
    have hw_ne : e2ToC w ≠ 0 := by
      intro h0; have := norm_e2ToC w; rw [h0, norm_zero] at this; linarith
    have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast hk_pos.ne'
    have hcoef_ne : (k : ℂ) * (e2ToC w) ^ (k - 1) ≠ 0 := mul_ne_zero hk_ne (pow_ne_zero _ hw_ne)
    have hvC : e2ToC v = 0 := (mul_eq_zero.mp hzero).resolve_left hcoef_ne
    exact e2ToC_inj (by rw [hvC, map_zero])
  -- Case 2: 1/2 ≤ ‖w‖ ≤ 1 — perturbation bound on first 2 coords
  · by_cases hw_ge_half : 1 / 2 ≤ ‖w‖
    · push Not at hw_gt1
      have hr2_mem : w 0 ^ 2 + w 1 ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
        rw [← norm_sq_E2]; exact ⟨sq_nonneg _, by nlinarith [norm_nonneg w]⟩
      -- Differentiate proj12C ∘ Phi m α at w
      have hcomp_d : HasFDerivAt (proj12C ∘ Phi m α) (proj12C.comp (fderiv ℝ (Phi m α) w)) w :=
        proj12C.hasFDerivAt.comp w hPhi_d
      -- Explicit formula for fderiv (proj12C ∘ Phi m α) w
      have hzk_d : HasFDerivAt (fun u : E2 => (e2ToC u) ^ k)
          ((((k : ℂ) * (e2ToC w) ^ (k - 1)) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
            |>.comp e2ToC) w := by
        have hpow : HasDerivAt (fun z : ℂ => z ^ k) ((k : ℂ) * (e2ToC w) ^ (k - 1)) (e2ToC w) :=
          hasDerivAt_pow k (e2ToC w)
        have heq_clm :
            (ContinuousLinearMap.toSpanSingleton ℂ ((k : ℂ) *
              (e2ToC w) ^ (k - 1))).restrictScalars ℝ =
            (((k : ℂ) * (e2ToC w) ^ (k - 1)) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ := by
          ext z; simp [mul_comm]
        rw [← heq_clm]
        exact (hpow.hasFDerivAt.restrictScalars ℝ).comp w e2ToC.hasFDerivAt
      have hrho_d : HasFDerivAt (fun u : E2 => α * rho (u 0 ^ 2 + u 1 ^ 2))
          ((α * deriv rho (w 0 ^ 2 + w 1 ^ 2) * 2) • innerSL ℝ w) w := by
        have h1 : HasDerivAt rho (deriv rho (w 0 ^ 2 + w 1 ^ 2)) (w 0 ^ 2 + w 1 ^ 2) :=
          ((rho_contDiff.differentiable (by simp)) _).hasDerivAt
        have h2 := h1.comp_hasFDerivAt w (hasFDerivAt_norm_sq_E2 w)
        refine (h2.const_mul α).congr_fderiv ?_
        ext u; simp; ring
      let starCLM : E2 →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap.comp e2ToC
      have hstar_eq : ∀ u : E2, starCLM u = star (e2ToC u) := fun _ => rfl
      have hproj_eq : proj12C ∘ Phi m α = fun u => (e2ToC u) ^ k +
          (α * rho (u 0 ^ 2 + u 1 ^ 2)) • starCLM u := by
        funext u; simp [Function.comp_apply, proj12C_Phi, hstar_eq, Complex.real_smul, k]
      have hsum_d : HasFDerivAt (proj12C ∘ Phi m α)
          (((((k : ℂ) * (e2ToC w) ^ (k - 1)) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
            |>.comp e2ToC) +
           ((α * rho (w 0 ^ 2 + w 1 ^ 2)) • starCLM +
            ((α * deriv rho (w 0 ^ 2 + w 1 ^ 2) * 2) • innerSL ℝ w).smulRight (starCLM w))) w := by
        rw [hproj_eq]
        exact hzk_d.add (hrho_d.smul starCLM.hasFDerivAt)
      have hv0 : proj12C (fderiv ℝ (Phi m α) w v) = 0 := by rw [hv, map_zero]
      have heq_f := hcomp_d.unique hsum_d
      have hv_eq : ((k : ℂ) * (e2ToC w) ^ (k - 1)) * e2ToC v +
          ((α * rho (w 0 ^ 2 + w 1 ^ 2)) • starCLM v +
           (α * deriv rho (w 0 ^ 2 + w 1 ^ 2) * 2 * inner ℝ w v) • starCLM w) = 0 := by
        have h1 := congr_arg (fun L : E2 →L[ℝ] ℂ => L v) heq_f
        simpa [ContinuousLinearMap.comp_apply, hv0, mul_assoc] using h1.symm
      have hmain : ‖((k : ℂ) * (e2ToC w) ^ (k - 1)) * e2ToC v‖ = (k : ℝ) * ‖w‖ ^ (2 * m) * ‖v‖ := by
        have hk1 : k - 1 = 2 * m := rfl
        rw [hk1, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_e2ToC, norm_e2ToC]
      have hpert_norm :
          ‖(α * rho (w 0 ^ 2 + w 1 ^ 2)) • starCLM v +
           (α * deriv rho (w 0 ^ 2 + w 1 ^ 2) * 2 * inner ℝ w v) • starCLM w‖ ≤
            α * (1 + 2 * M1) * ‖v‖ := by
        have hs1 : ‖starCLM v‖ = ‖v‖ := by
          dsimp [starCLM]; rw [Complex.norm_conj, norm_e2ToC]
        have hs2 : ‖starCLM w‖ = ‖w‖ := by
          dsimp [starCLM]; rw [Complex.norm_conj, norm_e2ToC]
        have hA : ‖(α * rho (w 0 ^ 2 + w 1 ^ 2)) • starCLM v‖ ≤ α * ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hα_pos.le (rho_nonneg _)), hs1]
          have hαv : 0 ≤ α * ‖v‖ := by positivity
          nlinarith [rho_le_one (w 0 ^ 2 + w 1 ^ 2), hαv]
        have hB : ‖(α * deriv rho (w 0 ^ 2 + w 1 ^ 2) * 2 * inner ℝ w v) • starCLM w‖ ≤
            2 * α * M1 * ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs, hs2, abs_mul, abs_mul, abs_mul,
            abs_of_pos hα_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hd := hder_bd _ hr2_mem
          have hcs := abs_real_inner_le_norm w v
          have hw2 : ‖w‖ * ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w]
          have hstep1 : α * |deriv rho (w 0 ^ 2 + w 1 ^ 2)| * 2 * |inner ℝ w v| * ‖w‖ ≤
              α * M1 * 2 * (‖w‖ * ‖v‖) * ‖w‖ := by
            have h1 : |deriv rho (w 0 ^ 2 + w 1 ^ 2)| * |inner ℝ w v| ≤ M1 * (‖w‖ * ‖v‖) :=
              mul_le_mul hd hcs (abs_nonneg _) hM1
            have h2 : 0 ≤ 2 * α * ‖w‖ := by positivity
            nlinarith [h1, h2]
          have h3 : 0 ≤ 2 * α * M1 * ‖v‖ := by positivity
          nlinarith [hstep1, hw2, h3]
        exact (norm_add_le _ _).trans (by linarith)
      have hnorm_eq : ‖((k : ℂ) * (e2ToC w) ^ (k - 1)) * e2ToC v‖ =
          ‖(α * rho (w 0 ^ 2 + w 1 ^ 2)) • starCLM v +
           (α * deriv rho (w 0 ^ 2 + w 1 ^ 2) * 2 * inner ℝ w v) • starCLM w‖ := by
        rw [eq_neg_of_add_eq_zero_left hv_eq, norm_neg]
      rw [hmain] at hnorm_eq
      have hpow_ge : (1 / 2 : ℝ) ^ (2 * m) ≤ ‖w‖ ^ (2 * m) :=
        pow_le_pow_left₀ (by norm_num) hw_ge_half (2 * m)
      have hlb : α * (1 + 2 * M1) ≤ (k : ℝ) * ‖w‖ ^ (2 * m) / 2 := by
        have := mul_le_mul_of_nonneg_left hpow_ge hk_pos.le
        linarith [hα_le]
      have hkw_pos : 0 < (k : ℝ) * ‖w‖ ^ (2 * m) := by
        have : 0 < ‖w‖ := by linarith
        positivity
      have hv_norm0 : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
      exact norm_eq_zero.mp hv_norm0
    -- Case 3: ‖w‖ < 1/2 — locally rho = 1, use BOTH complex equation and 3rd coordinate!
    · push Not at hw_ge_half
      exact Phi_fderiv_inj_inner hm hα_pos hw_ge_half hv

/-! ### Step 2: Smooth unit normal `NPhi` and tubular thickness `c > 0` -/

noncomputable def d0Phi (m : ℕ) (α : ℝ) (w : E2) : E3 := fderiv ℝ (Phi m α) w e20
noncomputable def d1Phi (m : ℕ) (α : ℝ) (w : E2) : E3 := fderiv ℝ (Phi m α) w e21
noncomputable def crPhi (m : ℕ) (α : ℝ) (w : E2) : E3 := crossE3 (d0Phi m α w) (d1Phi m α w)

noncomputable def NPhi (m : ℕ) (α : ℝ) (w : E2) : E3 :=
  let c := crPhi m α w
  (Real.sqrt (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2))⁻¹ • c

lemma crossE3_ne_zero_of_inj {L : E2 →L[ℝ] E3} (hinj : Function.Injective L) :
    crossE3 (L e20) (L e21) ≠ 0 := by
  intro h0
  set u := L e20
  set v := L e21
  have hu_ne : u ≠ 0 := fun hu0 => by
    have : e20 = 0 := hinj (by rw [map_zero]; exact hu0)
    have h := congr_arg (fun w : E2 => w 0) this; simp [e20] at h
  have hlag : ‖crossE3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 := by
    rw [norm_sq_E3, norm_sq_E3, norm_sq_E3, inner_E3]
    simp only [crossE3, mkE3_zero, mkE3_one, mkE3_two]; ring
  rw [h0, norm_zero, zero_pow (by norm_num)] at hlag
  have hdep_sq : ‖(‖u‖ ^ 2) • v - (inner ℝ u v) • u‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm v u]
    rw [← real_inner_comm u v] at hlag
    linear_combination -‖u‖ ^ 2 * hlag
  have hdep : (‖u‖ ^ 2) • v - (inner ℝ u v) • u = 0 :=
    norm_eq_zero.mp (by nlinarith [norm_nonneg ((‖u‖ ^ 2) • v - (inner ℝ u v) • u)])
  have hlin : L ((‖u‖ ^ 2) • e21 - (inner ℝ u v) • e20) = 0 := by
    rw [map_sub, map_smul, map_smul]; exact hdep
  have heq0 : (‖u‖ ^ 2) • e21 - (inner ℝ u v) • e20 = 0 := hinj (by rw [hlin, map_zero])
  have h1 := congr_arg (fun w : E2 => w 1) heq0
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    e20, e21, mkE2_one, mul_one, mul_zero, sub_zero, WithLp.ofLp_zero, Pi.zero_apply] at h1
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  nlinarith

lemma NPhi_contDiff {m : ℕ} {α : ℝ} (hinj : ∀ w : E2, Function.Injective (fderiv ℝ (Phi m α) w)) :
    ContDiff ℝ (⊤ : ℕ∞) (NPhi m α) := by
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (Phi m α)) :=
    (Phi_contDiff m α).fderiv_right (by simp)
  have hd0 : ContDiff ℝ (⊤ : ℕ∞) (d0Phi m α) :=
    (ContinuousLinearMap.apply ℝ E3 e20).contDiff.comp hfd
  have hd1 : ContDiff ℝ (⊤ : ℕ∞) (d1Phi m α) :=
    (ContinuousLinearMap.apply ℝ E3 e21).contDiff.comp hfd
  have hcr : ContDiff ℝ (⊤ : ℕ∞) (crPhi m α) := by
    refine contDiff_mkE3 ?_ ?_ ?_
    · exact (((contDiff_coord_E3 1).comp hd0).mul ((contDiff_coord_E3 2).comp hd1)).sub
        (((contDiff_coord_E3 2).comp hd0).mul ((contDiff_coord_E3 1).comp hd1))
    · exact (((contDiff_coord_E3 2).comp hd0).mul ((contDiff_coord_E3 0).comp hd1)).sub
        (((contDiff_coord_E3 0).comp hd0).mul ((contDiff_coord_E3 2).comp hd1))
    · exact (((contDiff_coord_E3 0).comp hd0).mul ((contDiff_coord_E3 1).comp hd1)).sub
        (((contDiff_coord_E3 1).comp hd0).mul ((contDiff_coord_E3 0).comp hd1))
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun w =>
      (crPhi m α w) 0 ^ 2 + (crPhi m α w) 1 ^ 2 + (crPhi m α w) 2 ^ 2) :=
    ((((contDiff_coord_E3 0).comp hcr).pow 2).add
      (((contDiff_coord_E3 1).comp hcr).pow 2)).add (((contDiff_coord_E3 2).comp hcr).pow 2)
  have hsq_pos : ∀ w : E2, 0 < (crPhi m α w) 0 ^ 2 + (crPhi m α w) 1 ^ 2 + (crPhi m α w) 2 ^ 2 := by
    intro w; rw [← norm_sq_E3]
    exact sq_pos_of_pos (norm_pos_iff.mpr (crossE3_ne_zero_of_inj (hinj w)))
  have hsqrt : ContDiff ℝ (⊤ : ℕ∞) (fun w =>
      Real.sqrt ((crPhi m α w) 0 ^ 2 + (crPhi m α w) 1 ^ 2 + (crPhi m α w) 2 ^ 2)) :=
    hsq.sqrt fun w => (hsq_pos w).ne'
  have hinv : ContDiff ℝ (⊤ : ℕ∞) (fun w =>
      (Real.sqrt ((crPhi m α w) 0 ^ 2 + (crPhi m α w) 1 ^ 2 + (crPhi m α w) 2 ^ 2))⁻¹) :=
    hsqrt.inv fun w => (Real.sqrt_pos.mpr (hsq_pos w)).ne'
  exact hinv.smul hcr

lemma NPhi_eq_e3_of_norm_gt (m : ℕ) (α : ℝ) {w : E2} (hw : 1 < ‖w‖) :
    NPhi m α w = e3Basis 2 := by
  set k := 2 * m + 1
  have hev : Phi m α =ᶠ[nhds w] complexPow3 k := by
    have hopen : IsOpen {u : E2 | 1 < ‖u‖} := isOpen_lt continuous_const continuous_norm
    exact Filter.eventually_of_mem (hopen.mem_nhds hw) fun u hu =>
      Phi_eq_complexPow3_of_norm_ge m α (le_of_lt hu)
  have hfd_eq : fderiv ℝ (Phi m α) w = fderiv ℝ (complexPow3 k) w := hev.fderiv_eq
  have hd0 : d0Phi m α w = mkE3 ((k : ℝ) * ((e2ToC w) ^ (2 * m)).re)
      ((k : ℝ) * ((e2ToC w) ^ (2 * m)).im) 0 := by
    dsimp [d0Phi]; rw [hfd_eq, (complexPow3_hasFDerivAt k w).fderiv]
    have hk1 : k - 1 = 2 * m := rfl
    rw [hk1]; ext i; fin_cases i <;>
      simp [cToE3, e2ToC_apply, e20, mkE2, mkE3, Complex.mul_re, Complex.mul_im]
  have hd1 : d1Phi m α w = mkE3 (-((k : ℝ) * ((e2ToC w) ^ (2 * m)).im))
      ((k : ℝ) * ((e2ToC w) ^ (2 * m)).re) 0 := by
    dsimp [d1Phi]; rw [hfd_eq, (complexPow3_hasFDerivAt k w).fderiv]
    have hk1 : k - 1 = 2 * m := rfl
    rw [hk1]; ext i; fin_cases i <;>
      simp [cToE3, e2ToC_apply, e21, mkE2, mkE3, Complex.mul_re, Complex.mul_im]
  have hcr : crPhi m α w = mkE3 0 0 ((k : ℝ) ^ 2 * ‖w‖ ^ (4 * m)) := by
    dsimp [crPhi]; rw [hd0, hd1]
    have hnorm : ((e2ToC w) ^ (2 * m)).re ^ 2 + ((e2ToC w) ^ (2 * m)).im ^ 2 = ‖w‖ ^ (4 * m) := by
      have h1 := Complex.sq_norm ((e2ToC w) ^ (2 * m))
      rw [Complex.normSq_apply, norm_pow, norm_e2ToC, ← pow_mul] at h1
      have : 2 * m * 2 = 4 * m := by omega
      rw [this] at h1; linarith
    ext i; fin_cases i
    · simp [crossE3]
    · simp [crossE3]
    · simp [crossE3]; nlinarith
  have hpos : 0 < (k : ℝ) ^ 2 * ‖w‖ ^ (4 * m) := by
    have : 0 < ‖w‖ := by linarith
    positivity
  dsimp [NPhi]; rw [hcr]
  ext i; fin_cases i
  · simp [e3Basis]
  · simp [e3Basis]
  · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mkE3_zero, mkE3_one, mkE3_two,
      zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sqrt_sq hpos.le, e3Basis]
    exact inv_mul_cancel₀ hpos.ne'

lemma exists_tubular_thickness {m : ℕ} {α : ℝ}
    (hinj : ∀ w : E2, Function.Injective (fderiv ℝ (Phi m α) w)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ w ∈ Metric.closedBall (0 : E2) 1, ∀ s ∈ Set.Icc (-1 : ℝ) 0,
        0 < det3 (d0Phi m α w + (s * c) • (fderiv ℝ (NPhi m α) w e20))
                 (d1Phi m α w + (s * c) • (fderiv ℝ (NPhi m α) w e21))
                 (NPhi m α w) := by
  -- Define F (c, (w, s)) = det3 (...), continuous and strictly positive at c = 0 on compact K!
  let K : Set (E2 × ℝ) := Metric.closedBall (0 : E2) 1 ×ˢ Set.Icc (-1 : ℝ) 0
  have hK_comp : IsCompact K := (isCompact_closedBall 0 1).prod isCompact_Icc
  have hPhi_fd : Continuous (fderiv ℝ (Phi m α)) := (Phi_contDiff m α).continuous_fderiv (by simp)
  have hN_c : Continuous (NPhi m α) := (NPhi_contDiff hinj).continuous
  have hN_fd : Continuous (fderiv ℝ (NPhi m α)) := (NPhi_contDiff hinj).continuous_fderiv (by simp)
  have hd0_c : Continuous (d0Phi m α) :=
    (ContinuousLinearMap.apply ℝ E3 e20).continuous.comp hPhi_fd
  have hd1_c : Continuous (d1Phi m α) :=
    (ContinuousLinearMap.apply ℝ E3 e21).continuous.comp hPhi_fd
  have hdn0_c : Continuous (fun w => fderiv ℝ (NPhi m α) w e20) :=
    (ContinuousLinearMap.apply ℝ E3 e20).continuous.comp hN_fd
  have hdn1_c : Continuous (fun w => fderiv ℝ (NPhi m α) w e21) :=
    (ContinuousLinearMap.apply ℝ E3 e21).continuous.comp hN_fd
  have hdet_c : ∀ f0 f1 f2 : (E2 × ℝ) → E3, Continuous f0 → Continuous f1 → Continuous f2 →
      Continuous (fun p => det3 (f0 p) (f1 p) (f2 p)) := fun f0 f1 f2 hf0 hf1 hf2 => by
    have hmat : Continuous (fun p => Matrix.of fun i j : Fin 3 =>
        match j with | 0 => (f0 p) i | 1 => (f1 p) i | 2 => (f2 p) i) :=
      continuous_pi fun i => continuous_pi fun j => by
        fin_cases j
        · exact (contDiff_coord_E3 i).continuous.comp hf0
        · exact (contDiff_coord_E3 i).continuous.comp hf1
        · exact (contDiff_coord_E3 i).continuous.comp hf2
    exact continuous_id.matrix_det.comp hmat
  -- Expand det3(d0 + s c dn0, d1 + s c dn1, N) = A(w) + c * B(w, s) + c^2 * C(w, s)
  let A : E2 × ℝ → ℝ := fun p => det3 (d0Phi m α p.1) (d1Phi m α p.1) (NPhi m α p.1)
  let B : E2 × ℝ → ℝ := fun p =>
    p.2 * (det3 (d0Phi m α p.1) (fderiv ℝ (NPhi m α) p.1 e21) (NPhi m α p.1) +
           det3 (fderiv ℝ (NPhi m α) p.1 e20) (d1Phi m α p.1) (NPhi m α p.1))
  let C : E2 × ℝ → ℝ := fun p =>
    p.2 ^ 2 * det3 (fderiv ℝ (NPhi m α) p.1 e20) (fderiv ℝ (NPhi m α) p.1 e21) (NPhi m α p.1)
  have hexp : ∀ (c : ℝ) (w : E2) (s : ℝ),
      det3 (d0Phi m α w + (s * c) • fderiv ℝ (NPhi m α) w e20)
           (d1Phi m α w + (s * c) • fderiv ℝ (NPhi m α) w e21)
           (NPhi m α w) = A (w, s) + c * B (w, s) + c ^ 2 * C (w, s) := by
    intro c w s
    simp only [A, B, C, det3, Matrix.det_fin_three, Matrix.of_apply, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hA_pos : ∀ p : E2 × ℝ, 0 < A p := fun p => by
    dsimp [A, NPhi]
    have hcr_ne := crossE3_ne_zero_of_inj (hinj p.1)
    have hnorm_pos : 0 < ‖crPhi m α p.1‖ := norm_pos_iff.mpr hcr_ne
    have hsq_eq : (crPhi m α p.1) 0 ^ 2 + (crPhi m α p.1) 1 ^ 2 + (crPhi m α p.1) 2 ^ 2 =
        ‖crPhi m α p.1‖ ^ 2 := (norm_sq_E3 _).symm
    rw [det3_smul_right, hsq_eq, Real.sqrt_sq hnorm_pos.le]
    dsimp [crPhi]
    rw [det3_crossE3]
    positivity
  have hA_c : Continuous A := hdet_c _ _ _ (hd0_c.comp continuous_fst)
    (hd1_c.comp continuous_fst) (hN_c.comp continuous_fst)
  have hB_c : Continuous B := continuous_snd.mul
    ((hdet_c _ _ _ (hd0_c.comp continuous_fst) (hdn1_c.comp continuous_fst)
      (hN_c.comp continuous_fst)).add
     (hdet_c _ _ _ (hdn0_c.comp continuous_fst) (hd1_c.comp continuous_fst)
      (hN_c.comp continuous_fst)))
  have hC_c : Continuous C := (continuous_snd.pow 2).mul
    (hdet_c _ _ _ (hdn0_c.comp continuous_fst) (hdn1_c.comp continuous_fst)
      (hN_c.comp continuous_fst))
  have hKne : K.Nonempty := ⟨(0, 0), by simp [K]⟩
  obtain ⟨pA, hpA, hAmin⟩ := hK_comp.exists_isMinOn hKne hA_c.continuousOn
  obtain ⟨pB, _, hBmax⟩ := hK_comp.exists_isMaxOn hKne hB_c.abs.continuousOn
  obtain ⟨pC, _, hCmax⟩ := hK_comp.exists_isMaxOn hKne hC_c.abs.continuousOn
  set a0 := A pA
  set b0 := |B pB|
  set c0 := |C pC|
  have ha0 : 0 < a0 := hA_pos pA
  set c := min 1 (a0 / (2 * (b0 + c0 + 1)))
  have hc_pos : 0 < c := lt_min one_pos (by positivity)
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have hc_bd : c * (b0 + c0 + 1) ≤ a0 / 2 := by
    have h1 : c ≤ a0 / (2 * (b0 + c0 + 1)) := min_le_right _ _
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (b0 + c0 + 1))).mp h1
    linarith
  refine ⟨c, hc_pos, fun w hw s hs => ?_⟩
  rw [hexp c w s]
  have h1 : a0 ≤ A (w, s) := hAmin ⟨hw, hs⟩
  have h2 : |B (w, s)| ≤ b0 := hBmax ⟨hw, hs⟩
  have h3 : |C (w, s)| ≤ c0 := hCmax ⟨hw, hs⟩
  have hB_lb : -(c * b0) ≤ c * B (w, s) := by nlinarith [(abs_le.mp h2).1]
  have hC_lb : -(c * c0) ≤ c ^ 2 * C (w, s) := by
    have hc2 : c ^ 2 ≤ c := by nlinarith
    have := (abs_le.mp h3).1
    nlinarith [abs_nonneg (C pC)]
  linarith

/-! ### Step 3: Compactly supported `C²` scaling bound and chain rule for `iteratedFDeriv ℝ 2` -/

noncomputable def cylScale (ε : ℝ) : E3 →L[ℝ] E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => match i with
      | 0 => ε⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) 0
      | 1 => ε⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) 1
      | 2 => EuclideanSpace.proj (𝕜 := ℝ) 2)

lemma cylScale_apply (ε : ℝ) (p : E3) : cylScale ε p = mkE3 (ε⁻¹ * p 0) (ε⁻¹ * p 1) (p 2) := by
  ext i; fin_cases i <;> simp [cylScale, mkE3]

lemma opNorm_cylScale_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ‖cylScale ε‖ ≤ ε⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hε.le) fun p => ?_
  have hinv_ge : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.mpr hε1
  have hsq : ‖cylScale ε p‖ ^ 2 ≤ (ε⁻¹ * ‖p‖) ^ 2 := by
    rw [cylScale_apply, norm_sq_E3, mul_pow, norm_sq_E3]
    simp only [mkE3_zero, mkE3_one, mkE3_two]
    have hinv2 : 1 ≤ (ε⁻¹) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  have hnn : 0 ≤ ε⁻¹ * ‖p‖ := by positivity
  nlinarith [norm_nonneg (cylScale ε p), hnn]

lemma iteratedFDeriv_two_comp_bound {D : E3 → E3} {ω : E2 → E3}
    (hD : ContDiff ℝ (⊤ : ℕ∞) D) (hω : ContDiff ℝ (⊤ : ℕ∞) ω) (w : E2) :
    ‖iteratedFDeriv ℝ 2 (D ∘ ω) w‖ ≤
      ‖iteratedFDeriv ℝ 2 D (ω w)‖ * ‖fderiv ℝ ω w‖ ^ 2 +
      ‖fderiv ℝ D (ω w)‖ * ‖iteratedFDeriv ℝ 2 ω w‖ := by
  have hfd_eq : fderiv ℝ (D ∘ ω) = fun u => (fderiv ℝ D (ω u)).comp (fderiv ℝ ω u) := by
    funext u
    exact fderiv_comp u (hD.differentiable (by simp) (ω u)) (hω.differentiable (by simp) u)
  have hD_fd_diff : DifferentiableAt ℝ (fderiv ℝ D) (ω w) :=
    (hD.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) (ω w)
  have hω_diff : DifferentiableAt ℝ ω w := hω.differentiable (by simp) w
  have hω_fd_diff : DifferentiableAt ℝ (fderiv ℝ ω) w :=
    (hω.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) w
  have hbilin : IsBoundedBilinearMap ℝ (fun p : (E3 →L[ℝ] E3) × (E2 →L[ℝ] E3) => p.1.comp p.2) :=
    isBoundedBilinearMap_comp
  have hprod_d : HasFDerivAt (fun u => (fderiv ℝ D (ω u), fderiv ℝ ω u))
      (((fderiv ℝ (fderiv ℝ D) (ω w)).comp (fderiv ℝ ω w)).prod (fderiv ℝ (fderiv ℝ ω) w)) w :=
    (hD_fd_diff.hasFDerivAt.comp w hω_diff.hasFDerivAt).prodMk hω_fd_diff.hasFDerivAt
  have hff_d := (hbilin.hasFDerivAt (fderiv ℝ D (ω w), fderiv ℝ ω w)).comp w hprod_d
  have hff_eq : fderiv ℝ (fderiv ℝ (D ∘ ω)) w =
      (hbilin.deriv (fderiv ℝ D (ω w), fderiv ℝ ω w)).comp
        (((fderiv ℝ (fderiv ℝ D) (ω w)).comp (fderiv ℝ ω w)).prod (fderiv ℝ (fderiv ℝ ω) w)) := by
    rw [hfd_eq]; exact hff_d.fderiv
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hff_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    IsBoundedBilinearMap.deriv_apply]
  have h1 : ‖((fderiv ℝ (fderiv ℝ D) (ω w)) ((fderiv ℝ ω w) u)).comp (fderiv ℝ ω w)‖ ≤
      ‖iteratedFDeriv ℝ 2 D (ω w)‖ * ‖fderiv ℝ ω w‖ ^ 2 * ‖u‖ := by
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    calc ‖((fderiv ℝ (fderiv ℝ D) (ω w)) ((fderiv ℝ ω w) u)).comp (fderiv ℝ ω w)‖
        ≤ ‖(fderiv ℝ (fderiv ℝ D) (ω w)) ((fderiv ℝ ω w) u)‖ * ‖fderiv ℝ ω w‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ D) (ω w)‖ * ‖(fderiv ℝ ω w) u‖) * ‖fderiv ℝ ω w‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ D) (ω w)‖ * (‖fderiv ℝ ω w‖ * ‖u‖)) * ‖fderiv ℝ ω w‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (fderiv ℝ D) (ω w)‖ * ‖fderiv ℝ ω w‖ ^ 2 * ‖u‖ := by ring
  have h2 : ‖(fderiv ℝ D (ω w)).comp ((fderiv ℝ (fderiv ℝ ω) w) u)‖ ≤
      ‖fderiv ℝ D (ω w)‖ * ‖iteratedFDeriv ℝ 2 ω w‖ * ‖u‖ := by
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    calc ‖(fderiv ℝ D (ω w)).comp ((fderiv ℝ (fderiv ℝ ω) w) u)‖
        ≤ ‖fderiv ℝ D (ω w)‖ * ‖(fderiv ℝ (fderiv ℝ ω) w) u‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ D (ω w)‖ * (‖fderiv ℝ (fderiv ℝ ω) w‖ * ‖u‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ D (ω w)‖ * ‖fderiv ℝ (fderiv ℝ ω) w‖ * ‖u‖ := by ring
  exact (norm_add_le _ _).trans (by linarith)

lemma cylScale_c2_bound {G : E3 → E3} (hG : ContDiff ℝ (⊤ : ℕ∞) G) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ p : E3, R ≤ ‖mkE2 (p 0) (p 1)‖ → G p = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ p ∈ closedBall3,
      ‖G (cylScale ε p)‖ ≤ M ∧
      ‖fderiv ℝ (G ∘ cylScale ε) p‖ ≤ M * ε⁻¹ ∧
      ‖iteratedFDeriv ℝ 2 (G ∘ cylScale ε) p‖ ≤ M * (ε⁻¹) ^ 2 := by
  let K : Set E3 := Metric.closedBall (0 : E3) (R + 2)
  have hK_comp : IsCompact K := isCompact_closedBall 0 (R + 2)
  have hK_ne : K.Nonempty := ⟨0, by simp [K]; linarith⟩
  have h0_c : Continuous (fun q => ‖G q‖) := hG.continuous.norm
  have h1_c : Continuous (fun q => ‖fderiv ℝ G q‖) := (hG.continuous_fderiv (by simp)).norm
  have h2_c : Continuous (fun q => ‖iteratedFDeriv ℝ 2 G q‖) :=
    (hG.continuous_iteratedFDeriv (m := 2) (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).norm
  obtain ⟨q0, _, hM0⟩ := hK_comp.exists_isMaxOn hK_ne h0_c.continuousOn
  obtain ⟨q1, _, hM1⟩ := hK_comp.exists_isMaxOn hK_ne h1_c.continuousOn
  obtain ⟨q2, _, hM2⟩ := hK_comp.exists_isMaxOn hK_ne h2_c.continuousOn
  set M := ‖G q0‖ + ‖fderiv ℝ G q1‖ + ‖iteratedFDeriv ℝ 2 G q2‖
  have hM_nn : 0 ≤ M := by positivity
  refine ⟨M, hM_nn, fun ε hε hε1 p hp => ?_⟩
  set q := cylScale ε p
  have hq_bd : ‖G q‖ ≤ M ∧ ‖fderiv ℝ G q‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 G q‖ ≤ M := by
    by_cases hgt : R < ‖mkE2 (q 0) (q 1)‖
    · have hopen : IsOpen {u : E3 | R < ‖mkE2 (u 0) (u 1)‖} := by
        have hc : Continuous (fun u : E3 => ‖mkE2 (u 0) (u 1)‖) := by
          refine Continuous.norm ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
            (continuous_pi fun j => ?_))
          fin_cases j
          · exact (contDiff_coord_E3 0).continuous
          · exact (contDiff_coord_E3 1).continuous
        exact isOpen_lt continuous_const hc
      have hfd_on : ∀ u ∈ {u : E3 | R < ‖mkE2 (u 0) (u 1)‖}, fderiv ℝ G u = 0 := fun u hu => by
        have hev : G =ᶠ[nhds u] fun _ => (0 : E3) :=
          Filter.eventually_of_mem (hopen.mem_nhds hu) fun v hv => hsupp v hv.le
        rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : E3)
      have hG0 : G q = 0 := hsupp q hgt.le
      have hfd0 : fderiv ℝ G q = 0 := hfd_on q hgt
      have hff0 : fderiv ℝ (fderiv ℝ G) q = 0 := by
        have hev : fderiv ℝ G =ᶠ[nhds q] fun _ => (0 : E3 →L[ℝ] E3) :=
          Filter.eventually_of_mem (hopen.mem_nhds hgt) hfd_on
        rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : E3 →L[ℝ] E3)
      have hit2_norm : ‖iteratedFDeriv ℝ 2 G q‖ = 0 := by
        rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hff0, norm_zero]
      rw [hG0, hfd0, hit2_norm, norm_zero, norm_zero]
      exact ⟨hM_nn, hM_nn, hM_nn⟩
    · push Not at hgt
      have hp1 : ‖p‖ ≤ 1 := by simpa [closedBall3, Metric.mem_closedBall, dist_zero_right] using hp
      have hq2_sq : (q 2) ^ 2 ≤ 1 := by
        have h1 : q 2 = p 2 := by simp [q, cylScale_apply]
        rw [h1]
        have := norm_sq_E3 p
        nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), norm_nonneg p]
      have hq_mem : q ∈ K := by
        simp only [K, Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖q‖ ^ 2 ≤ (R + 2) ^ 2 := by
          rw [norm_sq_E3]
          have hxy : q 0 ^ 2 + q 1 ^ 2 ≤ R ^ 2 := by
            have := norm_sq_E2 (mkE2 (q 0) (q 1))
            simp only [mkE2_zero, mkE2_one] at this
            nlinarith [norm_nonneg (mkE2 (q 0) (q 1))]
          nlinarith
        nlinarith [norm_nonneg q]
      have b0 : ‖G q‖ ≤ ‖G q0‖ := hM0 hq_mem
      have b1 : ‖fderiv ℝ G q‖ ≤ ‖fderiv ℝ G q1‖ := hM1 hq_mem
      have b2 : ‖iteratedFDeriv ℝ 2 G q‖ ≤ ‖iteratedFDeriv ℝ 2 G q2‖ := hM2 hq_mem
      exact ⟨by linarith [norm_nonneg (fderiv ℝ G q1), norm_nonneg (iteratedFDeriv ℝ 2 G q2)],
        by linarith [norm_nonneg (G q0), norm_nonneg (iteratedFDeriv ℝ 2 G q2)],
        by linarith [norm_nonneg (G q0), norm_nonneg (fderiv ℝ G q1)]⟩
  have hS_le : ‖cylScale ε‖ ≤ ε⁻¹ := opNorm_cylScale_le hε hε1
  refine ⟨hq_bd.1, ?_, ?_⟩
  · rw [fderiv_comp p (hG.differentiable (by simp) q) (cylScale ε).differentiableAt,
      ContinuousLinearMap.fderiv]
    calc ‖(fderiv ℝ G q).comp (cylScale ε)‖ ≤ ‖fderiv ℝ G q‖ * ‖cylScale ε‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * ε⁻¹ := mul_le_mul hq_bd.2.1 hS_le (norm_nonneg _) hM_nn
  · rw [(cylScale ε).iteratedFDeriv_comp_right hG p (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤
      ⊤))]
    calc ‖(iteratedFDeriv ℝ 2 G q).compContinuousLinearMap fun _ => cylScale ε‖
        ≤ ‖iteratedFDeriv ℝ 2 G q‖ * ∏ _ : Fin 2, ‖cylScale ε‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ 2 G q‖ * ‖cylScale ε‖ ^ 2 := by simp [sq]
      _ ≤ M * (ε⁻¹) ^ 2 := mul_le_mul hq_bd.2.2 (by gcongr) (by positivity) hM_nn

/-! ### Step 4: Construction of `limMap` and `seqMap`, and smooth ball immersion proof -/

noncomputable def limMap (k : ℕ) (p : E3) : E3 :=
  complexPow3 k (mkE2 (p 0) (p 1)) + (((p 2 - 1) / 2) * (p 0 ^ 2 + p 1 ^ 2) ^ k) • e3Basis 2

noncomputable def hEps (k : ℕ) (c ε : ℝ) (p : E3) : ℝ :=
  c * ε ^ k + (1 - rho2 ((p 0 ^ 2 + p 1 ^ 2) / ε ^ 2)) * (p 0 ^ 2 + p 1 ^ 2) ^ k

noncomputable def seqMap (m : ℕ) (α c : ℝ) (n : ℕ) (p : E3) : E3 :=
  let ε : ℝ := 1 / ((n : ℝ) + 2)
  let w : E2 := mkE2 (ε⁻¹ * p 0) (ε⁻¹ * p 1)
  (ε ^ (2 * m + 1)) • Phi m α w +
    (((p 2 - 1) / 2) * hEps (2 * m + 1) c ε p) • NPhi m α w

lemma limMap_contDiff (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (limMap k) := by
  have h0 := contDiff_coord_E3 0
  have h1 := contDiff_coord_E3 1
  have h2 := contDiff_coord_E3 2
  have hxy : ContDiff ℝ (⊤ : ℕ∞) (fun p : E3 => mkE2 (p 0) (p 1)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp ?_
    rw [contDiff_pi]; intro i; fin_cases i
    · simpa using h0
    · simpa using h1
  exact ((complexPow3_contDiff k).comp hxy).add
    ((((h2.sub contDiff_const).div_const 2).mul (((h0.pow 2).add (h1.pow 2)).pow k)).smul
      contDiff_const)

lemma seqMap_contDiff {m : ℕ} {α c : ℝ}
    (hinj : ∀ w : E2, Function.Injective (fderiv ℝ (Phi m α) w)) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (seqMap m α c n) := by
  set ε : ℝ := 1 / ((n : ℝ) + 2)
  have h0 := contDiff_coord_E3 0
  have h1 := contDiff_coord_E3 1
  have h2 := contDiff_coord_E3 2
  have hw : ContDiff ℝ (⊤ : ℕ∞) (fun p : E3 => mkE2 (ε⁻¹ * p 0) (ε⁻¹ * p 1)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp ?_
    rw [contDiff_pi]; intro i; fin_cases i
    · simpa using contDiff_const.mul h0
    · simpa using contDiff_const.mul h1
  have hr2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : E3 => p 0 ^ 2 + p 1 ^ 2) := (h0.pow 2).add (h1.pow 2)
  have hh : ContDiff ℝ (⊤ : ℕ∞) (hEps (2 * m + 1) c ε) :=
    contDiff_const.add ((contDiff_const.sub (rho2_contDiff.comp (hr2.div_const (ε ^ 2)))).mul
      (hr2.pow (2 * m + 1)))
  exact (((Phi_contDiff m α).comp hw).const_smul (ε ^ (2 * m + 1))).add
    ((((h2.sub contDiff_const).div_const 2).mul hh).smul ((NPhi_contDiff hinj).comp hw))

lemma complexPow3_smul (k : ℕ) (c : ℝ) (w : E2) :
    complexPow3 k (c • w) = (c ^ k) • complexPow3 k w := by
  rw [complexPow3_eq, complexPow3_eq]
  have h1 : e2ToC (c • w) = (c : ℂ) * e2ToC w := by
    rw [map_smul, Complex.real_smul]
  rw [h1, mul_pow, ← Complex.ofReal_pow, ← Complex.real_smul, map_smul]

lemma seqMap_isSmoothBallImmersion {m : ℕ} {α c : ℝ}
    (hinj : ∀ w : E2, Function.Injective (fderiv ℝ (Phi m α) w))
    (hc_pos : 0 < c)
    (hc_det : ∀ w ∈ Metric.closedBall (0 : E2) 1, ∀ s ∈ Set.Icc (-1 : ℝ) 0,
      0 < det3 (d0Phi m α w + (s * c) • (fderiv ℝ (NPhi m α) w e20))
               (d1Phi m α w + (s * c) • (fderiv ℝ (NPhi m α) w e21))
               (NPhi m α w))
    (n : ℕ) : IsSmoothBallImmersion (seqMap m α c n) := by
  refine ⟨seqMap_contDiff hinj n, fun p hp => ?_⟩
  set k := 2 * m + 1
  set ε : ℝ := 1 / ((n : ℝ) + 2)
  have hε_pos : 0 < ε := by positivity
  set w : E2 := mkE2 (ε⁻¹ * p 0) (ε⁻¹ * p 1)
  have hp1 : ‖p‖ ≤ 1 := by simpa [closedBall3, Metric.mem_closedBall, dist_zero_right] using hp
  have hp2_mem : (p 2 - 1) / 2 ∈ Set.Icc (-1 : ℝ) 0 := by
    have hsq : p 2 ^ 2 ≤ 1 := by
      have := norm_sq_E3 p; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), norm_nonneg p]
    exact ⟨by nlinarith, by nlinarith⟩
  -- Apply `clm_inj_of_det3_ne_zero` in both overlapping cases ‖w‖ ≤ 1 and 1 < ‖w‖!
  apply clm_inj_of_det3_ne_zero
  let projW : E3 →L[ℝ] E2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i => match i with
        | 0 => ε⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) 0
        | 1 => ε⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) 1)
  have hprojW : ∀ q : E3, projW q = mkE2 (ε⁻¹ * q 0) (ε⁻¹ * q 1) := fun q => by
    ext i; fin_cases i <;> simp [projW, mkE2]
  have hprojW_e : projW (e3Basis 0) = ε⁻¹ • e20 ∧ projW (e3Basis 1) = ε⁻¹ • e21 ∧
      projW (e3Basis 2) = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [hprojW, e3Basis, e20]
    · ext i; fin_cases i <;> simp [hprojW, e3Basis, e21]
    · ext i; fin_cases i <;> simp [hprojW, e3Basis]
  by_cases hw_le1 : ‖w‖ ≤ 1
  · -- Case 1: ‖w‖ ≤ 1. On open cylinder {q | ‖projW q‖² < 2}, rho2 = 1 so hEps = c * ε^k!
    have hopen : IsOpen {q : E3 | (q 0 ^ 2 + q 1 ^ 2) / ε ^ 2 < 2} :=
      isOpen_lt ((((contDiff_coord_E3 0).continuous.pow 2).add
        ((contDiff_coord_E3 1).continuous.pow 2)).div_const _) continuous_const
    have hp_in : (p 0 ^ 2 + p 1 ^ 2) / ε ^ 2 < 2 := by
      have h1 : (p 0 ^ 2 + p 1 ^ 2) / ε ^ 2 = ‖w‖ ^ 2 := by
        rw [norm_sq_E2]; simp only [w, mkE2_zero, mkE2_one]; field_simp [hε_pos.ne']
      rw [h1]; nlinarith [norm_nonneg w]
    have hev : seqMap m α c n =ᶠ[nhds p] fun q =>
        (ε ^ k) • Phi m α (projW q) + (((q 2 - 1) / 2) * (c * ε ^ k)) • NPhi m α (projW q) := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hp_in) fun q hq => ?_
      have hr2_1 : rho2 ((q 0 ^ 2 + q 1 ^ 2) / ε ^ 2) = 1 :=
        rho2_one_of_le (by positivity) hq.le
      simp only [seqMap, hEps, hr2_1, sub_self, zero_mul, add_zero, hprojW, ε, k]
    have hd_phi : HasFDerivAt (fun q => (ε ^ k) • Phi m α (projW q))
        ((ε ^ k) • ((fderiv ℝ (Phi m α) w).comp projW)) p := by
      have h1 := ((Phi_contDiff m α).differentiable (by simp) (projW p)).hasFDerivAt.comp p
        projW.hasFDerivAt
      rw [show projW p = w from hprojW p] at h1
      exact h1.const_smul (ε ^ k)
    have hd_coef : HasFDerivAt (fun q : E3 => ((q 2 - 1) / 2) * (c * ε ^ k))
        (((c * ε ^ k) / 2) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : E3 →L[ℝ] ℝ)) p := by
      have h1 : HasFDerivAt (fun q : E3 => q 2 - 1)
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : E3 →L[ℝ] ℝ) p := by
        have := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.sub
          (hasFDerivAt_const (1 : ℝ) p)
        rwa [sub_zero] at this
      have hfun : (fun q : E3 => ((q 2 - 1) / 2) * (c * ε ^ k)) =
          fun q => (q 2 - 1) * ((c * ε ^ k) / 2) := by funext q; ring
      rw [hfun]
      exact (h1.mul_const ((c * ε ^ k) / 2)).congr_fderiv (by ext v; simp)
    have hd_N : HasFDerivAt (fun q => NPhi m α (projW q))
        ((fderiv ℝ (NPhi m α) w).comp projW) p := by
      have h1 := ((NPhi_contDiff hinj).differentiable (by simp) (projW p)).hasFDerivAt.comp p
        projW.hasFDerivAt
      rwa [show projW p = w from hprojW p] at h1
    have hd_tot := (hd_phi.add (hd_coef.smul hd_N)).congr_of_eventuallyEq hev
    rw [hd_tot.fderiv]
    set s := (p 2 - 1) / 2
    have hcol0 : ((ε ^ k) • ((fderiv ℝ (Phi m α) w).comp projW) +
        ((s * (c * ε ^ k)) • ((fderiv ℝ (NPhi m α) w).comp projW) +
         (((c * ε ^ k) / 2) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : E3 →L[ℝ] ℝ)).smulRight
           (NPhi m α (projW p)))) (e3Basis 0) =
        (ε ^ (k - 1)) • (d0Phi m α w + (s * c) • fderiv ℝ (NPhi m α) w e20) := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, hprojW_e.1, map_smul, d0Phi,
        show (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (e3Basis 0) = 0 by simp [e3Basis],
        smul_eq_mul, mul_zero, zero_smul, add_zero, smul_add, smul_smul]
      have hpow : ε ^ k * ε⁻¹ = ε ^ (k - 1) := by
        have hk1 : k = (k - 1) + 1 := rfl
        conv_lhs => rw [hk1, pow_succ, mul_assoc, mul_inv_cancel₀ hε_pos.ne', mul_one]
      have hpow2 : s * (c * ε ^ k) * ε⁻¹ = ε ^ (k - 1) * (s * c) := by
        calc s * (c * ε ^ k) * ε⁻¹ = (s * c) * (ε ^ k * ε⁻¹) := by ring
          _ = (s * c) * ε ^ (k - 1) := by rw [hpow]
          _ = ε ^ (k - 1) * (s * c) := by ring
      rw [hpow, hpow2]
    have hcol1 : ((ε ^ k) • ((fderiv ℝ (Phi m α) w).comp projW) +
        ((s * (c * ε ^ k)) • ((fderiv ℝ (NPhi m α) w).comp projW) +
         (((c * ε ^ k) / 2) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : E3 →L[ℝ] ℝ)).smulRight
           (NPhi m α (projW p)))) (e3Basis 1) =
        (ε ^ (k - 1)) • (d1Phi m α w + (s * c) • fderiv ℝ (NPhi m α) w e21) := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, hprojW_e.2.1, map_smul, d1Phi,
        show (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (e3Basis 1) = 0 by simp [e3Basis],
        smul_eq_mul, mul_zero, zero_smul, add_zero, smul_add, smul_smul]
      have hpow : ε ^ k * ε⁻¹ = ε ^ (k - 1) := by
        have hk1 : k = (k - 1) + 1 := rfl
        conv_lhs => rw [hk1, pow_succ, mul_assoc, mul_inv_cancel₀ hε_pos.ne', mul_one]
      have hpow2 : s * (c * ε ^ k) * ε⁻¹ = ε ^ (k - 1) * (s * c) := by
        calc s * (c * ε ^ k) * ε⁻¹ = (s * c) * (ε ^ k * ε⁻¹) := by ring
          _ = (s * c) * ε ^ (k - 1) := by rw [hpow]
          _ = ε ^ (k - 1) * (s * c) := by ring
      rw [hpow, hpow2]
    have hcol2 : ((ε ^ k) • ((fderiv ℝ (Phi m α) w).comp projW) +
        ((s * (c * ε ^ k)) • ((fderiv ℝ (NPhi m α) w).comp projW) +
         (((c * ε ^ k) / 2) • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : E3 →L[ℝ] ℝ)).smulRight
           (NPhi m α (projW p)))) (e3Basis 2) =
        ((c * ε ^ k) / 2) • NPhi m α w := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, hprojW_e.2.2, map_zero, smul_zero, zero_add,
        show (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (e3Basis 2) = 1 by simp [e3Basis],
        smul_eq_mul, mul_one, hprojW, w]
    rw [hcol0, hcol1, hcol2, det3_smul_left, det3_smul_mid, det3_smul_right]
    have hdet_pos :=
      hc_det w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw_le1) s hp2_mem
    have hpos : 0 < ε ^ (k - 1) * (ε ^ (k - 1) * (c * ε ^ k / 2 *
        det3 (d0Phi m α w + (s * c) • fderiv ℝ (NPhi m α) w e20)
             (d1Phi m α w + (s * c) • fderiv ℝ (NPhi m α) w e21)
             (NPhi m α w))) := by positivity
    exact hpos.ne'
  · -- Case 2: 1 < ‖w‖. Locally Phi = complexPow3 k and NPhi = e3Basis 2 (lower-triangular
    -- Jacobian!).
    push Not at hw_le1
    have hopen : IsOpen {q : E3 | 1 < ‖projW q‖} :=
      isOpen_lt continuous_const (continuous_norm.comp projW.continuous)
    have hp_in : 1 < ‖projW p‖ := by rwa [hprojW p]
    let projXY : E3 →L[ℝ] E2 :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i => match i with
          | 0 => EuclideanSpace.proj (𝕜 := ℝ) 0
          | 1 => EuclideanSpace.proj (𝕜 := ℝ) 1)
    have hprojXY : ∀ q : E3, projXY q = mkE2 (q 0) (q 1) := fun q => by
      ext i; fin_cases i <;> simp [projXY, mkE2]
    have hev : seqMap m α c n =ᶠ[nhds p] fun q =>
        complexPow3 k (projXY q) + (((q 2 - 1) / 2) * hEps k c ε q) • e3Basis 2 := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hp_in) fun q hq => ?_
      have hpw : projW q = ε⁻¹ • projXY q := by
        ext i; fin_cases i <;> simp [hprojW, hprojXY]
      have hPhi_eq : (ε ^ k) • Phi m α (projW q) = complexPow3 k (projXY q) := by
        rw [Phi_eq_complexPow3_of_norm_ge m α hq.le, hpw, complexPow3_smul, smul_smul,
          inv_pow, mul_inv_cancel₀ (pow_ne_zero k hε_pos.ne'), one_smul]
      have hN_eq : NPhi m α (projW q) = e3Basis 2 := NPhi_eq_e3_of_norm_gt m α hq
      simp only [seqMap, ← hprojW, hPhi_eq, hN_eq, ε, k]
    -- Compute fderiv of (complexPow3 k ∘ projXY) + g • e3Basis 2 at p!
    set z : E2 := projXY p
    have hz_pos : 0 < ‖z‖ := by
      have hpw : w = ε⁻¹ • z := by ext i; fin_cases i <;> simp [w, z, hprojXY]
      have h1 : 1 < ε⁻¹ * ‖z‖ := by
        rw [hpw, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε_pos)] at hw_le1
        exact hw_le1
      nlinarith [inv_pos.mpr hε_pos]
    have hh_c : ContDiff ℝ (⊤ : ℕ∞) (hEps k c ε) := by
      have h0 := contDiff_coord_E3 0
      have h1 := contDiff_coord_E3 1
      have hr2 := (h0.pow 2).add (h1.pow 2)
      exact contDiff_const.add
        ((contDiff_const.sub (rho2_contDiff.comp (hr2.div_const (ε ^ 2)))).mul
        (hr2.pow k))
    have hcoeff_d : DifferentiableAt ℝ (fun q : E3 => ((q 2 - 1) / 2) * hEps k c ε q) p :=
      ((((contDiff_coord_E3 2).sub contDiff_const).div_const 2).mul hh_c).differentiable
        (by simp) p
    have hcp_d : HasFDerivAt (fun q => complexPow3 k (projXY q))
        ((fderiv ℝ (complexPow3 k) z).comp projXY) p := by
      dsimp only [z]
      exact ((complexPow3_contDiff k).differentiable (by simp) (projXY p)).hasFDerivAt.comp p
        projXY.hasFDerivAt
    have hg_d : HasFDerivAt (fun q => (((q 2 - 1) / 2) * hEps k c ε q) • e3Basis 2)
        ((fderiv ℝ (fun q => ((q 2 - 1) / 2) * hEps k c ε q) p).smulRight (e3Basis 2)) p :=
      hcoeff_d.hasFDerivAt.smul_const (e3Basis 2)
    have hd_tot := (hcp_d.add hg_d).congr_of_eventuallyEq hev
    rw [hd_tot.fderiv]
    -- Compute the 3rd column along e3Basis 2: hEps depends ONLY on q 0, q 1, so ∂_2 hEps = 0!
    have hprojXY_e : projXY (e3Basis 0) = e20 ∧ projXY (e3Basis 1) = e21 ∧
        projXY (e3Basis 2) = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · ext i; fin_cases i <;> simp [hprojXY, e3Basis, e20]
      · ext i; fin_cases i <;> simp [hprojXY, e3Basis, e21]
      · ext i; fin_cases i <;> simp [hprojXY, e3Basis]
    have hd2_coeff : fderiv ℝ (fun q : E3 => ((q 2 - 1) / 2) * hEps k c ε q) p (e3Basis 2) =
        hEps k c ε p / 2 := by
      have hcur : HasDerivAt (fun t : ℝ => p + t • e3Basis 2) (e3Basis 2) 0 :=
        ((hasDerivAt_const (0 : ℝ) p).add
          ((hasDerivAt_id (0 : ℝ)).smul_const (e3Basis 2))).congr_deriv
          (by simp)
      have h0eq : p + (0 : ℝ) • e3Basis 2 = p := by simp
      have hcomp := (h0eq ▸ hcoeff_d.hasFDerivAt).comp_hasDerivAt 0 hcur
      have hfun : ((fun q : E3 => ((q 2 - 1) / 2) * hEps k c ε q) ∘ fun t : ℝ => p + t •
        e3Basis 2) =
          fun t : ℝ => ((p 2 + t - 1) / 2) * hEps k c ε p := by
        funext t
        have h0 : (p + t • e3Basis 2) 0 = p 0 := by simp [e3Basis]
        have h1 : (p + t • e3Basis 2) 1 = p 1 := by simp [e3Basis]
        have h2 : (p + t • e3Basis 2) 2 = p 2 + t := by simp [e3Basis]
        simp only [Function.comp_apply, hEps, h0, h1, h2]
      rw [hfun] at hcomp
      have hdir : HasDerivAt (fun t : ℝ => ((p 2 + t - 1) / 2) * hEps k c ε p)
          (hEps k c ε p / 2) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => p 2 + t - 1) 1 0 :=
          (((hasDerivAt_const (0 : ℝ) (p 2)).add (hasDerivAt_id 0)).sub
            (hasDerivAt_const 0 (1 : ℝ))).congr_deriv (by ring)
        exact ((h1.div_const 2).mul_const (hEps k c ε p)).congr_deriv (by ring)
      have := hcomp.unique hdir
      rwa [h0eq] at this
    set L := (fderiv ℝ (complexPow3 k) z).comp projXY +
      (fderiv ℝ (fun q => ((q 2 - 1) / 2) * hEps k c ε q) p).smulRight (e3Basis 2)
    have hL2 : L (e3Basis 2) = (hEps k c ε p / 2) • e3Basis 2 := by
      simp [L, hprojXY_e.2.2, hd2_coeff]
    have hL0_01 : (L (e3Basis 0)) 0 = (k : ℝ) * ((e2ToC z) ^ (2 * m)).re ∧
        (L (e3Basis 0)) 1 = (k : ℝ) * ((e2ToC z) ^ (2 * m)).im := by
      have hk1 : k - 1 = 2 * m := rfl
      dsimp only [L]
      rw [add_apply, ContinuousLinearMap.comp_apply, hprojXY_e.1,
        ContinuousLinearMap.smulRight_apply, (complexPow3_hasFDerivAt k z).fderiv, hk1]
      constructor <;> simp [cToE3, e2ToC_apply, e20, e3Basis, Complex.mul_re, Complex.mul_im]
    have hL1_01 : (L (e3Basis 1)) 0 = -((k : ℝ) * ((e2ToC z) ^ (2 * m)).im) ∧
        (L (e3Basis 1)) 1 = (k : ℝ) * ((e2ToC z) ^ (2 * m)).re := by
      have hk1 : k - 1 = 2 * m := rfl
      dsimp only [L]
      rw [add_apply, ContinuousLinearMap.comp_apply, hprojXY_e.2.1,
        ContinuousLinearMap.smulRight_apply, (complexPow3_hasFDerivAt k z).fderiv, hk1]
      constructor <;> simp [cToE3, e2ToC_apply, e21, e3Basis, Complex.mul_re, Complex.mul_im]
    have hdet_val : det3 (L (e3Basis 0)) (L (e3Basis 1)) (L (e3Basis 2)) =
        (hEps k c ε p / 2) * ((k : ℝ) ^ 2 * ‖z‖ ^ (4 * m)) := by
      rw [hL2, det3_smul_right]
      simp only [det3, Matrix.det_fin_three, Matrix.of_apply,
        show (e3Basis 2) 0 = 0 by simp [e3Basis], show (e3Basis 2) 1 = 0 by simp [e3Basis],
        show (e3Basis 2) 2 = 1 by simp [e3Basis], hL0_01.1, hL0_01.2, hL1_01.1, hL1_01.2]
      have hnorm : ((e2ToC z) ^ (2 * m)).re ^ 2 + ((e2ToC z) ^ (2 * m)).im ^ 2 = ‖z‖ ^ (4 * m) := by
        have h1 := Complex.sq_norm ((e2ToC z) ^ (2 * m))
        rw [Complex.normSq_apply, norm_pow, norm_e2ToC, ← pow_mul] at h1
        have : 2 * m * 2 = 4 * m := by omega
        rw [this] at h1; linarith
      linear_combination (hEps k c ε p / 2) * (k : ℝ) ^ 2 * hnorm
    have hh_pos : 0 < hEps k c ε p := by
      dsimp [hEps]
      have h1 : 0 ≤ (1 - rho2 ((p 0 ^ 2 + p 1 ^ 2) / ε ^ 2)) * (p 0 ^ 2 + p 1 ^ 2) ^ k :=
        mul_nonneg (sub_nonneg.mpr (rho2_le_one _)) (by positivity)
      have h2 : 0 < c * ε ^ k := by positivity
      linarith
    rw [hdet_val]
    have hpos : 0 < hEps k c ε p / 2 * ((k : ℝ) ^ 2 * ‖z‖ ^ (4 * m)) := by positivity
    exact hpos.ne'

/-! ### Step 5: `TendstoC2Sphere`, `HasBranchPointAtNorth`, and `HasIsolatedBranchPoints` -/

noncomputable def diffG1 (m : ℕ) (α c : ℝ) (q : E3) : E3 :=
  (Phi m α (mkE2 (q 0) (q 1)) - complexPow3 (2 * m + 1) (mkE2 (q 0) (q 1))) +
    (((q 2 - 1) / 2) * c) • (NPhi m α (mkE2 (q 0) (q 1)) - e3Basis 2)

noncomputable def diffG2 (k : ℕ) (q : E3) : E3 :=
  -(((q 2 - 1) / 2) * rho2 (q 0 ^ 2 + q 1 ^ 2) * (q 0 ^ 2 + q 1 ^ 2) ^ k) • e3Basis 2

noncomputable def diffH3 (c : ℝ) (q : E3) : E3 :=
  (((q 2 - 1) / 2) * c) • e3Basis 2

lemma seqMap_sub_limMap_eq (m : ℕ) (α c : ℝ) (n : ℕ) :
    let k := 2 * m + 1
    let ε : ℝ := 1 / ((n : ℝ) + 2)
    (fun p => seqMap m α c n p - limMap k p) =
      (ε ^ k) • (diffG1 m α c ∘ cylScale ε) +
      (ε ^ (2 * k)) • (diffG2 k ∘ cylScale ε) +
      (ε ^ k) • diffH3 c := by
  intro k ε
  have hε_pos : 0 < ε := by positivity
  funext p
  simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply]
  set w := mkE2 (ε⁻¹ * p 0) (ε⁻¹ * p 1)
  have hS : mkE2 ((cylScale ε p) 0) ((cylScale ε p) 1) = w := by
    ext i; fin_cases i <;> simp [cylScale_apply, w]
  have hS2 : (cylScale ε p) 2 = p 2 := by simp [cylScale_apply]
  have hSr2 : (cylScale ε p) 0 ^ 2 + (cylScale ε p) 1 ^ 2 = (p 0 ^ 2 + p 1 ^ 2) / ε ^ 2 := by
    simp only [cylScale_apply, mkE3_zero, mkE3_one]; field_simp [hε_pos.ne']
  have hcp : (ε ^ k) • complexPow3 k w = complexPow3 k (mkE2 (p 0) (p 1)) := by
    have hw_eq : w = ε⁻¹ • mkE2 (p 0) (p 1) := by ext i; fin_cases i <;> simp [w]
    rw [hw_eq, complexPow3_smul, smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero k hε_pos.ne'),
      one_smul]
  have hN_rho : (1 - rho2 ((p 0 ^ 2 + p 1 ^ 2) / ε ^ 2)) • NPhi m α w =
      (1 - rho2 ((p 0 ^ 2 + p 1 ^ 2) / ε ^ 2)) • e3Basis 2 := by
    by_cases hw1 : ‖w‖ ≤ 1
    · have hle2 : (p 0 ^ 2 + p 1 ^ 2) / ε ^ 2 ≤ 2 := by
        have : (p 0 ^ 2 + p 1 ^ 2) / ε ^ 2 = ‖w‖ ^ 2 := by
          rw [norm_sq_E2]; simp only [w, mkE2_zero, mkE2_one]; field_simp [hε_pos.ne']
        rw [this]; nlinarith [norm_nonneg w]
      rw [rho2_one_of_le (by positivity) hle2, sub_self, zero_smul, zero_smul]
    · push Not at hw1
      rw [NPhi_eq_e3_of_norm_gt m α hw1]
  have hpow2k_gen : ∀ t : ℝ, 0 < t → t ^ (2 * k) * ((p 0 ^ 2 + p 1 ^ 2) / t ^ 2) ^ k =
      (p 0 ^ 2 + p 1 ^ 2) ^ k := fun t ht => by
    rw [div_pow, ← pow_mul]
    have h2k : t ^ (2 * k) ≠ 0 := pow_ne_zero _ ht.ne'
    field_simp [h2k]
  have hpow2k := hpow2k_gen ε hε_pos
  dsimp only [seqMap, limMap, hEps, diffG1, diffG2, diffH3]
  rw [hS, hS2, hSr2]
  have h1 : (((p 2 - 1) / 2) * (c * ε ^ k + (1 - rho2 ((p 0 ^ 2 + p 1 ^ 2) / ε ^ 2)) *
      (p 0 ^ 2 + p 1 ^ 2) ^ k)) • NPhi m α w =
      (((p 2 - 1) / 2) * c * ε ^ k) • NPhi m α w +
      (((p 2 - 1) / 2) * (p 0 ^ 2 + p 1 ^ 2) ^ k) •
        ((1 - rho2 ((p 0 ^ 2 + p 1 ^ 2) / ε ^ 2)) • NPhi m α w) := by
    rw [smul_smul, ← add_smul]; congr 1; ring
  rw [h1, hN_rho, ← hcp]
  simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul]
  have hc1 : ε ^ k * (((p 2 - 1) / 2) * c) = ((p 2 - 1) / 2) * c * ε ^ k := by ring
  have hc2 : ε ^ (2 * k) * (((p 2 - 1) / 2) * rho2 ((p 0 ^ 2 + p 1 ^ 2) / ε ^ 2) *
      ((p 0 ^ 2 + p 1 ^ 2) / ε ^ 2) ^ k) =
      ((p 2 - 1) / 2) * (p 0 ^ 2 + p 1 ^ 2) ^ k * rho2 ((p 0 ^ 2 + p 1 ^ 2) / ε ^ 2) := by
    calc ε ^ (2 * k) * (((p 2 - 1) / 2) * rho2 ((p 0 ^ 2 + p 1 ^ 2) / ε ^ 2) *
            ((p 0 ^ 2 + p 1 ^ 2) / ε ^ 2) ^ k)
        = ((p 2 - 1) / 2) * rho2 ((p 0 ^ 2 + p 1 ^ 2) / ε ^ 2) *
            (ε ^ (2 * k) * ((p 0 ^ 2 + p 1 ^ 2) / ε ^ 2) ^ k) := by ring
      _ = ((p 2 - 1) / 2) * (p 0 ^ 2 + p 1 ^ 2) ^ k * rho2 ((p 0 ^ 2 + p 1 ^ 2) / ε ^ 2) := by
          rw [hpow2k]; ring
  have hc3 : ((p 2 - 1) / 2) * (p 0 ^ 2 + p 1 ^ 2) ^ k * (1 - rho2 ((p 0 ^ 2 + p 1 ^ 2) / ε ^ 2)) =
      ((p 2 - 1) / 2) * (p 0 ^ 2 + p 1 ^ 2) ^ k -
      ((p 2 - 1) / 2) * (p 0 ^ 2 + p 1 ^ 2) ^ k * rho2 ((p 0 ^ 2 + p 1 ^ 2) / ε ^ 2) := by ring
  rw [hc1, hc2, hc3, sub_smul]; abel

lemma seqMap_sub_limMap_c2_bound {m : ℕ} (hm : 1 ≤ m) {α c : ℝ}
    (hinj : ∀ w : E2, Function.Injective (fderiv ℝ (Phi m α) w)) :
    ∃ Ctot : ℝ, 0 < Ctot ∧ ∀ n : ℕ, ∀ p ∈ closedBall3,
      let k := 2 * m + 1
      let D := fun q => seqMap m α c n q - limMap k q
      let ε : ℝ := 1 / ((n : ℝ) + 2)
      ‖D p‖ ≤ Ctot * ε ∧ ‖fderiv ℝ D p‖ ≤ Ctot * ε ∧ ‖iteratedFDeriv ℝ 2 D p‖ ≤ Ctot * ε := by
  set k := 2 * m + 1
  have hk3 : 3 ≤ k := by dsimp [k]; omega
  have hxy : ContDiff ℝ (⊤ : ℕ∞) (fun q : E3 => mkE2 (q 0) (q 1)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp ?_
    rw [contDiff_pi]; intro i; fin_cases i
    · simpa using contDiff_coord_E3 0
    · simpa using contDiff_coord_E3 1
  have hr2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : E3 => q 0 ^ 2 + q 1 ^ 2) :=
    ((contDiff_coord_E3 0).pow 2).add ((contDiff_coord_E3 1).pow 2)
  have hG1_c : ContDiff ℝ (⊤ : ℕ∞) (diffG1 m α c) :=
    (((Phi_contDiff m α).comp hxy).sub ((complexPow3_contDiff k).comp hxy)).add
      (((((contDiff_coord_E3 2).sub contDiff_const).div_const 2).mul contDiff_const).smul
        (((NPhi_contDiff hinj).comp hxy).sub contDiff_const))
  have hG2_c : ContDiff ℝ (⊤ : ℕ∞) (diffG2 k) :=
    ((((((contDiff_coord_E3 2).sub contDiff_const).div_const 2).mul
      (rho2_contDiff.comp hr2)).mul (hr2.pow k)).neg).smul contDiff_const
  have hH3_c : ContDiff ℝ (⊤ : ℕ∞) (diffH3 c) :=
    ((((contDiff_coord_E3 2).sub contDiff_const).div_const 2).mul contDiff_const).smul
      contDiff_const
  have hG1_supp : ∀ q : E3, (2 : ℝ) ≤ ‖mkE2 (q 0) (q 1)‖ → diffG1 m α c q = 0 := fun q hq => by
    have hgt1 : 1 < ‖mkE2 (q 0) (q 1)‖ := by linarith
    simp [diffG1, Phi_eq_complexPow3_of_norm_ge m α hgt1.le, NPhi_eq_e3_of_norm_gt m α hgt1]
  have hG2_supp : ∀ q : E3, (3 : ℝ) ≤ ‖mkE2 (q 0) (q 1)‖ → diffG2 k q = 0 := fun q hq => by
    have h8 : 8 ≤ q 0 ^ 2 + q 1 ^ 2 := by
      have := norm_sq_E2 (mkE2 (q 0) (q 1))
      simp only [mkE2_zero, mkE2_one] at this; nlinarith
    simp [diffG2, rho2_zero_of_ge h8]
  obtain ⟨M1, hM1_nn, hM1⟩ := cylScale_c2_bound hG1_c (by norm_num : (0 : ℝ) < 2) hG1_supp
  obtain ⟨M2, hM2_nn, hM2⟩ := cylScale_c2_bound hG2_c (by norm_num : (0 : ℝ) < 3) hG2_supp
  have hB3_comp : IsCompact closedBall3 := isCompact_closedBall 0 1
  have hB3_ne : closedBall3.Nonempty := ⟨0, by simp [closedBall3]⟩
  obtain ⟨p0, _, hH3_0⟩ := hB3_comp.exists_isMaxOn hB3_ne hH3_c.continuous.norm.continuousOn
  obtain ⟨p1, _, hH3_1⟩ :=
    hB3_comp.exists_isMaxOn hB3_ne (hH3_c.continuous_fderiv (by simp)).norm.continuousOn
  obtain ⟨p2, _, hH3_2⟩ := hB3_comp.exists_isMaxOn hB3_ne
    (hH3_c.continuous_iteratedFDeriv (m :=
      2) (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).norm.continuousOn
  set M3 := ‖diffH3 c p0‖ + ‖fderiv ℝ (diffH3 c) p1‖ + ‖iteratedFDeriv ℝ 2 (diffH3 c) p2‖
  have hM3_nn : 0 ≤ M3 := by positivity
  set Ctot := M1 + M2 + M3 + 1
  refine ⟨Ctot, by positivity, ?_⟩
  intro n p hp k' D ε
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := by dsimp [ε]; rw [div_le_one (by positivity)]; linarith
  obtain ⟨b10, b11, b12⟩ := hM1 ε hε_pos hε_le1 p hp
  obtain ⟨b20, b21, b22⟩ := hM2 ε hε_pos hε_le1 p hp
  have b30 : ‖diffH3 c p‖ ≤ M3 := by
    have h0 : ‖diffH3 c p‖ ≤ ‖diffH3 c p0‖ := hH3_0 hp
    linarith [norm_nonneg (fderiv ℝ (diffH3 c) p1), norm_nonneg (iteratedFDeriv ℝ 2 (diffH3 c) p2)]
  have b31 : ‖fderiv ℝ (diffH3 c) p‖ ≤ M3 := by
    have h1 : ‖fderiv ℝ (diffH3 c) p‖ ≤ ‖fderiv ℝ (diffH3 c) p1‖ := hH3_1 hp
    linarith [norm_nonneg (diffH3 c p0), norm_nonneg (iteratedFDeriv ℝ 2 (diffH3 c) p2)]
  have b32 : ‖iteratedFDeriv ℝ 2 (diffH3 c) p‖ ≤ M3 := by
    have h2 : ‖iteratedFDeriv ℝ 2 (diffH3 c) p‖ ≤ ‖iteratedFDeriv ℝ 2 (diffH3 c) p2‖ := hH3_2 hp
    linarith [norm_nonneg (diffH3 c p0), norm_nonneg (fderiv ℝ (diffH3 c) p1)]
  have hεk_le : ε ^ k ≤ ε := by
    have := pow_le_pow_of_le_one hε_pos.le hε_le1 (by omega : 1 ≤ k); rwa [pow_one] at this
  have hε2k_le : ε ^ (2 * k) ≤ ε := by
    have := pow_le_pow_of_le_one hε_pos.le hε_le1 (by omega : 1 ≤ 2 * k); rwa [pow_one] at this
  have hεk1 : ε ^ k * ε⁻¹ ≤ ε := by
    have h1 : ε ^ k * ε⁻¹ = ε ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ, mul_assoc, mul_inv_cancel₀ hε_pos.ne', mul_one]
    rw [h1]
    have := pow_le_pow_of_le_one hε_pos.le hε_le1 (by omega : 1 ≤ k - 1); rwa [pow_one] at this
  have hεk2 : ε ^ k * (ε⁻¹) ^ 2 ≤ ε := by
    have h1 : ε ^ k * (ε⁻¹) ^ 2 = ε ^ (k - 2) := by
      have hk2 : k = (k - 2) + 2 := by omega
      conv_lhs => rw [hk2, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hε_pos.ne', one_pow,
        mul_one]
    rw [h1]
    have := pow_le_pow_of_le_one hε_pos.le hε_le1 (by omega : 1 ≤ k - 2); rwa [pow_one] at this
  have hε2k1 : ε ^ (2 * k) * ε⁻¹ ≤ ε := by
    have h1 : ε ^ (2 * k) * ε⁻¹ = ε ^ (2 * k - 1) := by
      have hk1 : 2 * k = (2 * k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ, mul_assoc, mul_inv_cancel₀ hε_pos.ne', mul_one]
    rw [h1]
    have := pow_le_pow_of_le_one hε_pos.le hε_le1 (by omega : 1 ≤ 2 * k - 1); rwa [pow_one] at this
  have hε2k2 : ε ^ (2 * k) * (ε⁻¹) ^ 2 ≤ ε := by
    have h1 : ε ^ (2 * k) * (ε⁻¹) ^ 2 = ε ^ (2 * k - 2) := by
      have hk2 : 2 * k = (2 * k - 2) + 2 := by omega
      conv_lhs => rw [hk2, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hε_pos.ne', one_pow,
        mul_one]
    rw [h1]
    have := pow_le_pow_of_le_one hε_pos.le hε_le1 (by omega : 1 ≤ 2 * k - 2); rwa [pow_one] at this
  have hD_eq : D = (ε ^ k) • (diffG1 m α c ∘ cylScale ε) +
      (ε ^ (2 * k)) • (diffG2 k ∘ cylScale ε) + (ε ^ k) • diffH3 c :=
    seqMap_sub_limMap_eq m α c n
  have hG1S : ContDiff ℝ (⊤ : ℕ∞) (diffG1 m α c ∘ cylScale ε) := hG1_c.comp (cylScale ε).contDiff
  have hG2S : ContDiff ℝ (⊤ : ℕ∞) (diffG2 k ∘ cylScale ε) := hG2_c.comp (cylScale ε).contDiff
  refine ⟨?_, ?_, ?_⟩
  · rw [hD_eq]
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply]
    have t1 : ‖(ε ^ k) • diffG1 m α c (cylScale ε p)‖ ≤ M1 * ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hε_pos k)]
      calc ε ^ k * ‖diffG1 m α c (cylScale ε p)‖ ≤ ε ^ k * M1 :=
        mul_le_mul_of_nonneg_left b10 (by positivity)
        _ ≤ ε * M1 := mul_le_mul_of_nonneg_right hεk_le hM1_nn
        _ = M1 * ε := mul_comm _ _
    have t2 : ‖(ε ^ (2 * k)) • diffG2 k (cylScale ε p)‖ ≤ M2 * ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hε_pos (2 * k))]
      calc ε ^ (2 * k) * ‖diffG2 k (cylScale ε p)‖ ≤ ε ^ (2 * k) * M2 :=
            mul_le_mul_of_nonneg_left b20 (by positivity)
        _ ≤ ε * M2 := mul_le_mul_of_nonneg_right hε2k_le hM2_nn
        _ = M2 * ε := mul_comm _ _
    have t3 : ‖(ε ^ k) • diffH3 c p‖ ≤ M3 * ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hε_pos k)]
      calc ε ^ k * ‖diffH3 c p‖ ≤ ε ^ k * M3 := mul_le_mul_of_nonneg_left b30 (by positivity)
        _ ≤ ε * M3 := mul_le_mul_of_nonneg_right hεk_le hM3_nn
        _ = M3 * ε := mul_comm _ _
    have htri :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)
    dsimp [Ctot]; nlinarith
  · rw [hD_eq]
    have hd1 := ((hG1S.differentiable (by simp) p).hasFDerivAt.const_smul (ε ^ k))
    have hd2 := ((hG2S.differentiable (by simp) p).hasFDerivAt.const_smul (ε ^ (2 * k)))
    have hd3 := ((hH3_c.differentiable (by simp) p).hasFDerivAt.const_smul (ε ^ k))
    rw [((hd1.add hd2).add hd3).fderiv]
    have t1 : ‖(ε ^ k) • fderiv ℝ (diffG1 m α c ∘ cylScale ε) p‖ ≤ M1 * ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hε_pos k)]
      calc ε ^ k * ‖fderiv ℝ (diffG1 m α c ∘ cylScale ε) p‖ ≤ ε ^ k * (M1 * ε⁻¹) :=
            mul_le_mul_of_nonneg_left b11 (by positivity)
        _ = M1 * (ε ^ k * ε⁻¹) := by ring
        _ ≤ M1 * ε := mul_le_mul_of_nonneg_left hεk1 hM1_nn
    have t2 : ‖(ε ^ (2 * k)) • fderiv ℝ (diffG2 k ∘ cylScale ε) p‖ ≤ M2 * ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hε_pos (2 * k))]
      calc ε ^ (2 * k) * ‖fderiv ℝ (diffG2 k ∘ cylScale ε) p‖ ≤ ε ^ (2 * k) * (M2 * ε⁻¹) :=
            mul_le_mul_of_nonneg_left b21 (by positivity)
        _ = M2 * (ε ^ (2 * k) * ε⁻¹) := by ring
        _ ≤ M2 * ε := mul_le_mul_of_nonneg_left hε2k1 hM2_nn
    have t3 : ‖(ε ^ k) • fderiv ℝ (diffH3 c) p‖ ≤ M3 * ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hε_pos k)]
      calc ε ^ k * ‖fderiv ℝ (diffH3 c) p‖ ≤ ε ^ k * M3 :=
        mul_le_mul_of_nonneg_left b31 (by positivity)
        _ ≤ ε * M3 := mul_le_mul_of_nonneg_right hεk_le hM3_nn
        _ = M3 * ε := mul_comm _ _
    have htri :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)
    dsimp [Ctot]; nlinarith
  · rw [hD_eq]
    have h1 : ContDiff ℝ 2 ((ε ^ k) • (diffG1 m α c ∘ cylScale ε)) :=
      (hG1S.const_smul (ε ^ k)).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have h2 : ContDiff ℝ 2 ((ε ^ (2 * k)) • (diffG2 k ∘ cylScale ε)) :=
      (hG2S.const_smul (ε ^ (2 * k))).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have h3 : ContDiff ℝ 2 ((ε ^ k) • diffH3 c) :=
      (hH3_c.const_smul (ε ^ k)).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have h12 : ContDiff ℝ 2 ((ε ^ k) • (diffG1 m α c ∘ cylScale ε) +
        (ε ^ (2 * k)) • (diffG2 k ∘ cylScale ε)) := h1.add h2
    rw [iteratedFDeriv_add_apply h12.contDiffAt h3.contDiffAt,
      iteratedFDeriv_add_apply h1.contDiffAt h2.contDiffAt,
      iteratedFDeriv_const_smul_apply ((hG1S.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt),
      iteratedFDeriv_const_smul_apply ((hG2S.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt),
      iteratedFDeriv_const_smul_apply ((hH3_c.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
    have t1 : ‖(ε ^ k) • iteratedFDeriv ℝ 2 (diffG1 m α c ∘ cylScale ε) p‖ ≤ M1 * ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hε_pos k)]
      calc ε ^ k * ‖iteratedFDeriv ℝ 2 (diffG1 m α c ∘ cylScale ε) p‖ ≤ ε ^ k * (M1 * (ε⁻¹) ^ 2) :=
            mul_le_mul_of_nonneg_left b12 (by positivity)
        _ = M1 * (ε ^ k * (ε⁻¹) ^ 2) := by ring
        _ ≤ M1 * ε := mul_le_mul_of_nonneg_left hεk2 hM1_nn
    have t2 : ‖(ε ^ (2 * k)) • iteratedFDeriv ℝ 2 (diffG2 k ∘ cylScale ε) p‖ ≤ M2 * ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hε_pos (2 * k))]
      calc ε ^ (2 * k) * ‖iteratedFDeriv ℝ 2 (diffG2 k ∘ cylScale ε) p‖ ≤ ε ^ (2 * k) *
        (M2 * (ε⁻¹) ^ 2) :=
            mul_le_mul_of_nonneg_left b22 (by positivity)
        _ = M2 * (ε ^ (2 * k) * (ε⁻¹) ^ 2) := by ring
        _ ≤ M2 * ε := mul_le_mul_of_nonneg_left hε2k2 hM2_nn
    have t3 : ‖(ε ^ k) • iteratedFDeriv ℝ 2 (diffH3 c) p‖ ≤ M3 * ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hε_pos k)]
      calc ε ^ k * ‖iteratedFDeriv ℝ 2 (diffH3 c) p‖ ≤ ε ^ k * M3 :=
        mul_le_mul_of_nonneg_left b32 (by positivity)
        _ ≤ ε * M3 := mul_le_mul_of_nonneg_right hεk_le hM3_nn
        _ = M3 * ε := mul_comm _ _
    have htri :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)
    dsimp [Ctot]; nlinarith

lemma seqMap_tendstoC2Sphere {m : ℕ} (hm : 1 ≤ m) {α c : ℝ}
    (hinj : ∀ w : E2, Function.Injective (fderiv ℝ (Phi m α) w)) :
    TendstoC2Sphere (seqMap m α c) (limMap (2 * m + 1)) := by
  set k := 2 * m + 1
  obtain ⟨Ctot, hCtot_pos, hD_bd⟩ := seqMap_sub_limMap_c2_bound (c := c) hm hinj
  have hchart : ∀ ω : E2 → E3, ContDiff ℝ (⊤ : ℕ∞) ω → (∀ w, ω w ∈ closedBall3) →
      TendstoC2OnChart ω (seqMap m α c) (limMap k) := by
    intro ω hω hω_ball η hη
    have hK2 : IsCompact (Metric.closedBall (0 : E2) 2) := isCompact_closedBall 0 2
    have hK2_ne : (Metric.closedBall (0 : E2) 2).Nonempty := ⟨0, by simp⟩
    obtain ⟨w1, _, hW1⟩ :=
      hK2.exists_isMaxOn hK2_ne (hω.continuous_fderiv (by simp)).norm.continuousOn
    obtain ⟨w2, _, hW2⟩ := hK2.exists_isMaxOn hK2_ne
      (hω.continuous_iteratedFDeriv (m :=
        2) (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).norm.continuousOn
    set Mω := ‖fderiv ℝ ω w1‖ + ‖iteratedFDeriv ℝ 2 ω w2‖ + 1
    have hMω_pos : 1 ≤ Mω := by
      dsimp [Mω]; linarith [norm_nonneg (fderiv ℝ ω w1), norm_nonneg (iteratedFDeriv ℝ 2 ω w2)]
    obtain ⟨N, hN⟩ := exists_nat_gt (Ctot * (Mω ^ 2 + Mω + 1) / η)
    refine ⟨N, fun n hn w hw => ?_⟩
    set ε : ℝ := 1 / ((n : ℝ) + 2)
    have hε_pos : 0 < ε := by positivity
    have hCε_pos : 0 < Ctot * ε := by positivity
    have hε_lt : Ctot * (Mω ^ 2 + Mω + 1) * ε < η := by
      have hn_gt : Ctot * (Mω ^ 2 + Mω + 1) / η < (n : ℝ) + 2 := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h1 := (div_lt_iff₀ hη).mp hn_gt
      dsimp [ε]; rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]; linarith
    let D : E3 → E3 := fun q => seqMap m α c n q - limMap k q
    have hD_c : ContDiff ℝ (⊤ : ℕ∞) D := (seqMap_contDiff hinj n).sub (limMap_contDiff k)
    obtain ⟨bd0, bd1, bd2⟩ := hD_bd n (ω w) (hω_ball w)
    have hω1 : ‖fderiv ℝ ω w‖ ≤ Mω := by
      have h1 : ‖fderiv ℝ ω w‖ ≤ ‖fderiv ℝ ω w1‖ := hW1 hw
      dsimp [Mω]; linarith [norm_nonneg (iteratedFDeriv ℝ 2 ω w2)]
    have hω2 : ‖iteratedFDeriv ℝ 2 ω w‖ ≤ Mω := by
      have h2 : ‖iteratedFDeriv ℝ 2 ω w‖ ≤ ‖iteratedFDeriv ℝ 2 ω w2‖ := hW2 hw
      dsimp [Mω]; linarith [norm_nonneg (fderiv ℝ ω w1)]
    refine ⟨?_, ?_, ?_⟩
    · calc ‖D (ω w)‖ ≤ Ctot * ε := bd0
        _ ≤ Ctot * (Mω ^ 2 + Mω + 1) * ε := by nlinarith [hCε_pos, hMω_pos]
        _ < η := hε_lt
    · have hsub_fd : fderiv ℝ (seqMap m α c n ∘ ω) w - fderiv ℝ (limMap k ∘ ω) w =
          fderiv ℝ (D ∘ ω) w := by
        have hd_s := ((seqMap_contDiff (c := c) hinj n).comp hω).differentiable (by simp) w
        have hd_l := ((limMap_contDiff k).comp hω).differentiable (by simp) w
        exact (hd_s.hasFDerivAt.sub hd_l.hasFDerivAt).fderiv.symm
      rw [hsub_fd,
        fderiv_comp w (hD_c.differentiable (by simp) (ω w)) (hω.differentiable (by simp) w)]
      calc ‖(fderiv ℝ D (ω w)).comp (fderiv ℝ ω w)‖ ≤ ‖fderiv ℝ D (ω w)‖ * ‖fderiv ℝ ω w‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (Ctot * ε) * Mω := mul_le_mul bd1 hω1 (norm_nonneg _) (by positivity)
        _ ≤ Ctot * (Mω ^ 2 + Mω + 1) * ε := by nlinarith [hCε_pos, hMω_pos]
        _ < η := hε_lt
    · have hsub_it2 : iteratedFDeriv ℝ 2 (seqMap m α c n ∘ ω) w -
        iteratedFDeriv ℝ 2 (limMap k ∘ ω) w =
          iteratedFDeriv ℝ 2 (D ∘ ω) w := by
        have hl2 : ContDiffAt ℝ 2 (limMap k ∘ ω) w :=
          (((limMap_contDiff k).comp hω).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
        have hsum : seqMap m α c n ∘ ω = (D ∘ ω) + (limMap k ∘ ω) := by
          funext u; simp [D]
        have hD2 : ContDiffAt ℝ 2 (D ∘ ω) w :=
          ((hD_c.comp hω).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
        have hadd := iteratedFDeriv_add_apply hD2 hl2
        rw [← hsum] at hadd
        exact sub_eq_of_eq_add hadd
      rw [hsub_it2]
      calc ‖iteratedFDeriv ℝ 2 (D ∘ ω) w‖
          ≤ ‖iteratedFDeriv ℝ 2 D (ω w)‖ * ‖fderiv ℝ ω w‖ ^ 2 +
              ‖fderiv ℝ D (ω w)‖ * ‖iteratedFDeriv ℝ 2 ω w‖ :=
            iteratedFDeriv_two_comp_bound hD_c hω w
        _ ≤ (Ctot * ε) * Mω ^ 2 + (Ctot * ε) * Mω := by gcongr
        _ ≤ Ctot * (Mω ^ 2 + Mω + 1) * ε := by nlinarith [hCε_pos, hMω_pos]
        _ < η := hε_lt
  have hsn_ball : ∀ w : E2, stereoNorth w ∈ closedBall3 := fun w => by
    simp only [closedBall3, Metric.mem_closedBall, dist_zero_right]
    have hpos : 0 < 1 + (w 0 ^ 2 + w 1 ^ 2) := by positivity
    have hsq : ‖stereoNorth w‖ ^ 2 = 1 := by
      rw [norm_sq_E3]
      change (2 * w 0 / (1 + (w 0 ^ 2 + w 1 ^ 2))) ^ 2 +
        (2 * w 1 / (1 + (w 0 ^ 2 + w 1 ^ 2))) ^ 2 +
        ((1 - (w 0 ^ 2 + w 1 ^ 2)) / (1 + (w 0 ^ 2 + w 1 ^ 2))) ^ 2 = 1
      field_simp [hpos.ne']; ring
    nlinarith [norm_nonneg (stereoNorth w)]
  have hss_ball : ∀ w : E2, stereoSouth w ∈ closedBall3 := fun w => by
    simp only [closedBall3, Metric.mem_closedBall, dist_zero_right]
    have hpos : 0 < 1 + (w 0 ^ 2 + w 1 ^ 2) := by positivity
    have hsq : ‖stereoSouth w‖ ^ 2 = 1 := by
      rw [norm_sq_E3]
      change (2 * w 0 / (1 + (w 0 ^ 2 + w 1 ^ 2))) ^ 2 +
        (2 * w 1 / (1 + (w 0 ^ 2 + w 1 ^ 2))) ^ 2 +
        (((w 0 ^ 2 + w 1 ^ 2) - 1) / (1 + (w 0 ^ 2 + w 1 ^ 2))) ^ 2 = 1
      field_simp [hpos.ne']; ring
    nlinarith [norm_nonneg (stereoSouth w)]
  exact ⟨hchart stereoNorth stereoNorth_contDiff hsn_ball,
    hchart stereoSouth stereoSouth_contDiff hss_ball⟩

lemma one_add_pow_sub_one_le (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t) ^ k - 1 ≤ (2 : ℝ) ^ k * t := by
  induction k with
  | zero => simp [ht0]
  | succ k ih =>
    have hpow_le : (1 + t) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    have hstep : (1 + t) ^ (k + 1) - 1 = ((1 + t) ^ k - 1) + (1 + t) ^ k * t := by
      rw [pow_succ]; ring
    rw [hstep, pow_succ]
    nlinarith

lemma limMap_branch_fderiv_bound (k : ℕ) (hk : 2 ≤ k) {w : E2} (hw1 : ‖w‖ ≤ 1)
    (hφ_bd : |((2 : ℝ) ^ k) * ((1 + (w 0 ^ 2 + w 1 ^ 2))⁻¹ ^ k - 1)| ≤ (4 : ℝ) ^ k * ‖w‖ ^ 2) :
    let φ : E2 → ℝ := fun u => ((2 : ℝ) ^ k) * ((1 + (u 0 ^ 2 + u 1 ^ 2))⁻¹ ^ k - 1)
    let ψ : E2 → ℝ := fun u => -((4 : ℝ) ^ k) * (u 0 ^ 2 + u 1 ^ 2) ^ (k + 1) /
      (1 + (u 0 ^ 2 + u 1 ^ 2)) ^ (2 * k + 1)
    ‖fderiv ℝ (φ • complexPow3 k + fun y => ψ y • e3Basis 2) w‖ ≤
      ((4 : ℝ) ^ k * (k : ℝ) + (2 : ℝ) ^ (k + 1) * (k : ℝ) +
        2 * (4 : ℝ) ^ k * (3 * (k : ℝ) + 2)) * ‖w‖ ^ (k + 1) := by
  intro φ ψ
  set r2 := w 0 ^ 2 + w 1 ^ 2
  have hr2_eq : r2 = ‖w‖ ^ 2 := (norm_sq_E2 w).symm
  have hr2_le1 : r2 ≤ 1 := by rw [hr2_eq]; nlinarith [norm_nonneg w]
  have h1r2 : 1 ≤ 1 + r2 := by linarith [show 0 ≤ r2 by positivity]
  have he3_norm : ‖e3Basis 2‖ = 1 := by
    have hsq : ‖e3Basis 2‖ ^ 2 = 1 := by rw [norm_sq_E3]; simp [e3Basis]
    nlinarith [norm_nonneg (e3Basis 2)]
  have hφ_d : HasFDerivAt φ
      ((-(2 : ℝ) ^ k * (k : ℝ) * (1 + r2)⁻¹ ^ (k + 1) * 2) • innerSL ℝ w) w := by
    have h1 : HasDerivAt (fun t : ℝ => (1 + t)⁻¹ ^ k - 1)
        (-(k : ℝ) * (1 + r2)⁻¹ ^ (k + 1)) r2 := by
      have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 r2 :=
        ((hasDerivAt_const r2 (1 : ℝ)).add (hasDerivAt_id r2)).congr_deriv (by ring)
      have hb : HasDerivAt (fun t : ℝ => (1 + t)⁻¹) (-1 / (1 + r2) ^ 2) r2 :=
        (ha.inv (by linarith)).congr_deriv (by ring)
      have hc : HasDerivAt (fun t : ℝ => (1 + t)⁻¹ ^ k)
          ((k : ℝ) * (1 + r2)⁻¹ ^ (k - 1) * (-1 / (1 + r2) ^ 2)) r2 :=
        (hasDerivAt_pow k (1 + r2)⁻¹).comp r2 hb
      refine (hc.sub (hasDerivAt_const r2 (1 : ℝ))).congr_deriv ?_
      have hpos : 0 < 1 + r2 := by linarith
      have hpow : (1 + r2) ^ (k + 1) = (1 + r2) ^ (k - 1) * (1 + r2) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [inv_pow, inv_pow, sub_zero, hpow]
      field_simp [hpos.ne']
    have h2 := (h1.const_mul ((2 : ℝ) ^ k)).comp_hasFDerivAt w (hasFDerivAt_norm_sq_E2 w)
    exact h2.congr_fderiv (by ext v; simp; ring)
  have hψ_d : HasFDerivAt ψ
      (((-(4 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) * r2 ^ k * (1 + r2) -
          ((2 * k + 1 : ℕ) : ℝ) * r2 ^ (k + 1)) / (1 + r2) ^ (2 * k + 2)) * 2) •
            innerSL ℝ w) w := by
    have hpos : 0 < 1 + r2 := by linarith
    have h1 : HasDerivAt (fun t : ℝ => -((4 : ℝ) ^ k) * t ^ (k + 1) / (1 + t) ^ (2 * k + 1))
        (-((4 : ℝ) ^ k) * (((k + 1 : ℕ) : ℝ) * r2 ^ k * (1 + r2) -
          ((2 * k + 1 : ℕ) : ℝ) * r2 ^ (k + 1)) / (1 + r2) ^ (2 * k + 2)) r2 := by
      have hnum : HasDerivAt (fun t : ℝ => -((4 : ℝ) ^ k) * t ^ (k + 1))
          (-((4 : ℝ) ^ k) * (((k + 1 : ℕ) : ℝ) * r2 ^ k)) r2 := by
        have := (hasDerivAt_pow (k + 1) r2).const_mul (-((4 : ℝ) ^ k))
        simpa using this
      have hden : HasDerivAt (fun t : ℝ => (1 + t) ^ (2 * k + 1))
          (((2 * k + 1 : ℕ) : ℝ) * (1 + r2) ^ (2 * k)) r2 := by
        have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 r2 :=
          ((hasDerivAt_const r2 (1 : ℝ)).add (hasDerivAt_id r2)).congr_deriv (by ring)
        exact ((hasDerivAt_pow (2 * k + 1) (1 + r2)).comp r2 ha).congr_deriv (by simp)
      refine (hnum.div hden (pow_ne_zero _ hpos.ne')).congr_deriv ?_
      have hpow : (1 + r2) ^ (2 * k + 1) = (1 + r2) ^ (2 * k) * (1 + r2) := pow_succ _ _
      have hpow2 : ((1 + r2) ^ (2 * k + 1)) ^ 2 = (1 + r2) ^ (2 * k) * (1 + r2) ^ (2 * k + 2) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [hpow2, hpow]
      field_simp [hpos.ne']; ring
    have h2 := h1.comp_hasFDerivAt w (hasFDerivAt_norm_sq_E2 w)
    exact h2.congr_fderiv (by ext v; simp; ring)
  have hcp_d := complexPow3_hasFDerivAt k w
  have hR_d := (hφ_d.smul hcp_d).add (hψ_d.smul_const (e3Basis 2))
  rw [hR_d.fderiv]
  have hinner_bd : ‖innerSL ℝ w‖ ≤ ‖w‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun v => ?_
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm w v
  have hφd_bd : ‖(-(2 : ℝ) ^ k * (k : ℝ) * (1 + r2)⁻¹ ^ (k + 1) * 2) • innerSL ℝ w‖ ≤
      (2 : ℝ) ^ (k + 1) * (k : ℝ) * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hinv1 : (1 + r2)⁻¹ ^ (k + 1) ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ h1r2)
    have habs : |-(2 : ℝ) ^ k * (k : ℝ) * (1 + r2)⁻¹ ^ (k + 1) * 2| ≤
        (2 : ℝ) ^ (k + 1) * (k : ℝ) := by
      rw [show -(2 : ℝ) ^ k * (k : ℝ) * (1 + r2)⁻¹ ^ (k + 1) * 2 =
          -((2 : ℝ) ^ (k + 1) * (k : ℝ) * (1 + r2)⁻¹ ^ (k + 1)) by rw [pow_succ]; ring,
        abs_neg, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hinv1
    exact mul_le_mul habs hinner_bd (norm_nonneg _) (by positivity)
  have hcp_fd_bd : ‖cToE3.comp ((((k : ℂ) * (e2ToC w) ^ (k - 1)) •
    ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
      |>.comp e2ToC)‖ ≤ (k : ℝ) * ‖w‖ ^ (k - 1) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hnorm_cToE3 : ∀ z : ℂ, ‖cToE3 z‖ = ‖z‖ := fun z => by
      have hsq : ‖cToE3 z‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [cToE3_apply, norm_sq_E3, Complex.sq_norm, Complex.normSq_apply]
        simp only [mkE3_zero, mkE3_one, mkE3_two]; ring
      nlinarith [norm_nonneg (cToE3 z), norm_nonneg z]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [hnorm_cToE3, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_e2ToC, norm_e2ToC]
  have hψd_bd : ‖((-(4 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) * r2 ^ k * (1 + r2) -
      ((2 * k + 1 : ℕ) : ℝ) * r2 ^ (k + 1)) / (1 + r2) ^ (2 * k + 2)) * 2) • innerSL ℝ w‖ ≤
      2 * (4 : ℝ) ^ k * (3 * (k : ℝ) + 2) * ‖w‖ ^ (k + 1) := by
    rw [norm_smul, Real.norm_eq_abs]
    have habs_num : |((k + 1 : ℕ) : ℝ) * r2 ^ k * (1 + r2) -
        ((2 * k + 1 : ℕ) : ℝ) * r2 ^ (k + 1)| ≤ (3 * (k : ℝ) + 2) * r2 ^ k := by
      have hexact : ((k + 1 : ℕ) : ℝ) * r2 ^ k * (1 + r2) - ((2 * k + 1 : ℕ) : ℝ) * r2 ^ (k + 1) =
          ((k : ℝ) + 1) * r2 ^ k - (k : ℝ) * r2 ^ (k + 1) := by
        rw [pow_succ]; push_cast; ring
      rw [hexact]
      have ha : |((k : ℝ) + 1) * r2 ^ k| = ((k : ℝ) + 1) * r2 ^ k := abs_of_nonneg (by positivity)
      have hb : |(k : ℝ) * r2 ^ (k + 1)| ≤ (k : ℝ) * r2 ^ k := by
        rw [abs_of_nonneg (by positivity), pow_succ, ← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) hr2_le1
      have hc := (abs_sub _ _).trans (add_le_add ha.le hb)
      have hd : ((k : ℝ) + 1) * r2 ^ k + (k : ℝ) * r2 ^ k ≤ (3 * (k : ℝ) + 2) * r2 ^ k := by
        have : 0 ≤ ((k : ℝ) + 1) * r2 ^ k := by positivity
        linarith
      exact hc.trans hd
    have hden : 1 ≤ (1 + r2) ^ (2 * k + 2) := one_le_pow₀ h1r2
    have hcoef : |(-(4 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) * r2 ^ k * (1 + r2) -
        ((2 * k + 1 : ℕ) : ℝ) * r2 ^ (k + 1)) / (1 + r2) ^ (2 * k + 2)) * 2| ≤
        2 * (4 : ℝ) ^ k * (3 * (k : ℝ) + 2) * ‖w‖ ^ k := by
      rw [abs_mul, abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ k),
        abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by positivity : (0 : ℝ) < (1 + r2) ^ (2 * k + 2))]
      have hpow : r2 ^ k ≤ ‖w‖ ^ k := by
        rw [hr2_eq, ← pow_mul]; exact pow_le_pow_of_le_one (norm_nonneg w) hw1 (by omega)
      have hdiv := div_le_self (by positivity : 0 ≤ (4 : ℝ) ^ k *
        |((k + 1 : ℕ) : ℝ) * r2 ^ k * (1 + r2) - ((2 * k + 1 : ℕ) : ℝ) * r2 ^ (k + 1)|) hden
      calc (4 : ℝ) ^ k * |((k + 1 : ℕ) : ℝ) * r2 ^ k * (1 + r2) -
              ((2 * k + 1 : ℕ) : ℝ) * r2 ^ (k + 1)| / (1 + r2) ^ (2 * k + 2) * 2
          ≤ (4 : ℝ) ^ k * |((k + 1 : ℕ) : ℝ) * r2 ^ k * (1 + r2) -
              ((2 * k + 1 : ℕ) : ℝ) * r2 ^ (k + 1)| * 2 := by linarith
        _ ≤ (4 : ℝ) ^ k * ((3 * (k : ℝ) + 2) * r2 ^ k) * 2 := by gcongr
        _ ≤ (4 : ℝ) ^ k * ((3 * (k : ℝ) + 2) * ‖w‖ ^ k) * 2 := by gcongr
        _ = 2 * (4 : ℝ) ^ k * (3 * (k : ℝ) + 2) * ‖w‖ ^ k := by ring
    calc |(-(4 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) * r2 ^ k * (1 + r2) -
            ((2 * k + 1 : ℕ) : ℝ) * r2 ^ (k + 1)) / (1 + r2) ^ (2 * k + 2)) * 2| * ‖innerSL ℝ w‖
        ≤ (2 * (4 : ℝ) ^ k * (3 * (k : ℝ) + 2) * ‖w‖ ^ k) * ‖w‖ :=
          mul_le_mul hcoef hinner_bd (norm_nonneg _) (by positivity)
      _ = 2 * (4 : ℝ) ^ k * (3 * (k : ℝ) + 2) * ‖w‖ ^ (k + 1) := by rw [pow_succ]; ring
  have t1 : ‖φ w •
    (cToE3.comp ((((k : ℂ) * (e2ToC w) ^ (k - 1)) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
      |>.comp e2ToC))‖ ≤ (4 : ℝ) ^ k * (k : ℝ) * ‖w‖ ^ (k + 1) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |φ w| * _ ≤ ((4 : ℝ) ^ k * ‖w‖ ^ 2) * ((k : ℝ) * ‖w‖ ^ (k - 1)) :=
          mul_le_mul hφ_bd hcp_fd_bd (norm_nonneg _) (by positivity)
      _ = (4 : ℝ) ^ k * (k : ℝ) * (‖w‖ ^ 2 * ‖w‖ ^ (k - 1)) := by ring
      _ = (4 : ℝ) ^ k * (k : ℝ) * ‖w‖ ^ (k + 1) := by rw [← pow_add]; congr 2; omega
  have t2 : ‖((-(2 : ℝ) ^ k * (k : ℝ) * (1 + r2)⁻¹ ^ (k + 1) * 2) • innerSL ℝ w).smulRight
      (complexPow3 k w)‖ ≤ (2 : ℝ) ^ (k + 1) * (k : ℝ) * ‖w‖ ^ (k + 1) := by
    rw [ContinuousLinearMap.norm_smulRight_apply, complexPow3_norm]
    calc _ ≤ ((2 : ℝ) ^ (k + 1) * (k : ℝ) * ‖w‖) * ‖w‖ ^ k :=
          mul_le_mul_of_nonneg_right hφd_bd (by positivity)
      _ = (2 : ℝ) ^ (k + 1) * (k : ℝ) * ‖w‖ ^ (k + 1) := by rw [mul_assoc, ← pow_succ']
  have t3 : ‖(((-(4 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) * r2 ^ k * (1 + r2) -
      ((2 * k + 1 : ℕ) : ℝ) * r2 ^ (k + 1)) / (1 + r2) ^ (2 * k + 2)) * 2) • innerSL ℝ w).smulRight
      (e3Basis 2)‖ ≤ 2 * (4 : ℝ) ^ k * (3 * (k : ℝ) + 2) * ‖w‖ ^ (k + 1) := by
    rw [ContinuousLinearMap.norm_smulRight_apply, he3_norm, mul_one]; exact hψd_bd
  have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)
  linarith

lemma limMap_hasBranchPointAtNorth (k : ℕ) (hk : 2 ≤ k) :
    HasBranchPointAtNorth (limMap k) k := by
  refine ⟨⟨1, one_pos, (((limMap_contDiff k).comp stereoNorth_contDiff).of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffOn⟩, ?_⟩
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let A : E3 ≃L[ℝ] E3 :=
    { toFun := fun v => ((2 : ℝ) ^ k) • v
      invFun := fun v => (((2 : ℝ) ^ k)⁻¹) • v
      map_add' := fun u v => smul_add _ u v
      map_smul' := fun r v => smul_comm _ r v
      left_inv := fun v => by dsimp only; rw [smul_smul, inv_mul_cancel₀ h2k_pos.ne', one_smul]
      right_inv := fun v => by dsimp only; rw [smul_smul, mul_inv_cancel₀ h2k_pos.ne', one_smul]
      continuous_toFun := (continuous_const (y := (2 : ℝ) ^ k)).smul continuous_id
      continuous_invFun := (continuous_const (y := ((2 : ℝ) ^ k)⁻¹)).smul continuous_id }
  refine ⟨A, fun ε hε => ?_⟩
  -- Explicit formula for R(w) = limMap k (stereoNorth w) - limMap k (stereoNorth 0) - A
  -- (complexPow3 k w)
  let φ : E2 → ℝ := fun w => ((2 : ℝ) ^ k) * ((1 + (w 0 ^ 2 + w 1 ^ 2))⁻¹ ^ k - 1)
  let ψ : E2 → ℝ := fun w => -((4 : ℝ) ^ k) * (w 0 ^ 2 + w 1 ^ 2) ^ (k + 1) /
    (1 + (w 0 ^ 2 + w 1 ^ 2)) ^ (2 * k + 1)
  have hlim0 : limMap k (stereoNorth 0) = 0 := by
    have hsn0 : stereoNorth 0 = e3Basis 2 := by
      ext i; fin_cases i <;> simp [stereoNorth, e3Basis]
    rw [hsn0]; dsimp [limMap]
    have h00 : mkE2 ((e3Basis 2) 0) ((e3Basis 2) 1) = 0 := by
      ext i; fin_cases i <;> simp [e3Basis]
    rw [h00, complexPow3_eq, map_zero, zero_pow (by omega : k ≠ 0), map_zero, zero_add]
    simp [e3Basis]
  have hR_eq : (fun u => limMap k (stereoNorth u) - limMap k (stereoNorth 0) -
    A (complexPow3 k u)) =
      fun u => φ u • complexPow3 k u + ψ u • e3Basis 2 := by
    funext u
    rw [hlim0, sub_zero]
    set r2 := u 0 ^ 2 + u 1 ^ 2
    have h1r2 : 0 < 1 + r2 := by positivity
    have hxy : mkE2 ((stereoNorth u) 0) ((stereoNorth u) 1) = (2 / (1 + r2)) • u := by
      ext i; fin_cases i
      · change 2 * u 0 / (1 + r2) = (2 / (1 + r2)) * u 0; ring
      · change 2 * u 1 / (1 + r2) = (2 / (1 + r2)) * u 1; ring
    have hcp : complexPow3 k (mkE2 ((stereoNorth u) 0) ((stereoNorth u) 1)) =
        ((2 : ℝ) ^ k * (1 + r2)⁻¹ ^ k) • complexPow3 k u := by
      rw [hxy, complexPow3_smul, div_eq_mul_inv, mul_pow]
    have h3 : (((stereoNorth u) 2 - 1) / 2) *
        ((stereoNorth u) 0 ^ 2 + (stereoNorth u) 1 ^ 2) ^ k = ψ u := by
      change (((1 - r2) / (1 + r2) - 1) / 2) *
        ((2 * u 0 / (1 + r2)) ^ 2 + (2 * u 1 / (1 + r2)) ^ 2) ^ k = ψ u
      have ha : ((1 - r2) / (1 + r2) - 1) / 2 = -r2 / (1 + r2) := by field_simp [h1r2.ne']; ring
      have hb : (2 * u 0 / (1 + r2)) ^ 2 + (2 * u 1 / (1 + r2)) ^ 2 = 4 * r2 / (1 + r2) ^ 2 := by
        dsimp [r2]; field_simp [h1r2.ne']; ring
      rw [ha, hb, div_pow, mul_pow, ← pow_mul]
      dsimp [ψ, r2]
      rw [pow_succ (u 0 ^ 2 + u 1 ^ 2) k, pow_succ (1 + (u 0 ^ 2 + u 1 ^ 2)) (2 * k)]
      field_simp [h1r2.ne']
    dsimp [limMap, A]
    rw [hcp, h3]
    have hφ : φ u = (2 : ℝ) ^ k * (1 + r2)⁻¹ ^ k - (2 : ℝ) ^ k := by dsimp [φ, r2]; ring
    rw [hφ, sub_smul]; abel
  -- Bound on R(w) and fderiv R w for ‖w‖ ≤ 1
  set C0 : ℝ := 2 * (4 : ℝ) ^ k + 2 * (2 : ℝ) ^ (k + 1) * (k : ℝ) +
    (4 : ℝ) ^ k * (k : ℝ) + 2 * (4 : ℝ) ^ k * (3 * (k : ℝ) + 2) + 1
  have hC0_pos : 0 < C0 := by positivity
  set δ : ℝ := min 1 (Real.sqrt (ε / C0))
  have hδ_pos : 0 < δ := lt_min one_pos (Real.sqrt_pos.mpr (by positivity))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_sq : C0 * δ ^ 2 ≤ ε := by
    have h1 : δ ≤ Real.sqrt (ε / C0) := min_le_right _ _
    have h2 : δ ^ 2 ≤ ε / C0 := by
      calc δ ^ 2 ≤ (Real.sqrt (ε / C0)) ^ 2 := pow_le_pow_left₀ hδ_pos.le h1 2
        _ = ε / C0 := Real.sq_sqrt (by positivity)
    have := (le_div_iff₀ hC0_pos).mp h2; linarith
  refine ⟨δ, hδ_pos, fun w hw => ?_⟩
  have hw1 : ‖w‖ ≤ 1 := hw.trans hδ_le1
  set r2 := w 0 ^ 2 + w 1 ^ 2
  have hr2_eq : r2 = ‖w‖ ^ 2 := (norm_sq_E2 w).symm
  have hr2_le1 : r2 ≤ 1 := by rw [hr2_eq]; nlinarith [norm_nonneg w]
  have h1r2 : 1 ≤ 1 + r2 := by linarith [show 0 ≤ r2 by positivity]
  have hφ_bd : |φ w| ≤ (4 : ℝ) ^ k * ‖w‖ ^ 2 := by
    have hrew : φ w = -((2 : ℝ) ^ k * (((1 + r2) ^ k - 1) / (1 + r2) ^ k)) := by
      dsimp [φ, r2]; rw [inv_pow]
      field_simp [(by positivity : (0 : ℝ) < 1 + (w 0 ^ 2 + w 1 ^ 2)).ne']; ring
    rw [hrew, abs_neg, abs_of_nonneg (by
      have : 1 ≤ (1 + r2) ^ k := one_le_pow₀ h1r2
      exact mul_nonneg (by positivity) (div_nonneg (by linarith) (by positivity)))]
    have hnum := one_add_pow_sub_one_le k (by positivity) hr2_le1
    have hden : 1 ≤ (1 + r2) ^ k := one_le_pow₀ h1r2
    calc (2 : ℝ) ^ k * (((1 + r2) ^ k - 1) / (1 + r2) ^ k)
        ≤ (2 : ℝ) ^ k * ((1 + r2) ^ k - 1) :=
          mul_le_mul_of_nonneg_left (div_le_self (by linarith) hden) (by positivity)
      _ ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ k * r2) := mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = (4 : ℝ) ^ k * ‖w‖ ^ 2 := by
          rw [hr2_eq, ← mul_assoc, ← mul_pow]; norm_num
  have hψ_bd : |ψ w| ≤ (4 : ℝ) ^ k * ‖w‖ ^ (k + 2) := by
    dsimp [ψ]
    rw [neg_mul, neg_div, abs_neg, abs_of_nonneg (by positivity)]
    have hden : 1 ≤ (1 + r2) ^ (2 * k + 1) := one_le_pow₀ h1r2
    have hpow : ‖w‖ ^ (2 * k + 2) ≤ ‖w‖ ^ (k + 2) :=
      pow_le_pow_of_le_one (norm_nonneg w) hw1 (by omega)
    calc (4 : ℝ) ^ k * r2 ^ (k + 1) / (1 + r2) ^ (2 * k + 1)
        ≤ (4 : ℝ) ^ k * r2 ^ (k + 1) := div_le_self (by positivity) hden
      _ = (4 : ℝ) ^ k * ‖w‖ ^ (2 * k + 2) := by
          rw [hr2_eq, ← pow_mul, mul_add, mul_one]
      _ ≤ (4 : ℝ) ^ k * ‖w‖ ^ (k + 2) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have he3_norm : ‖e3Basis 2‖ = 1 := by
    have hsq : ‖e3Basis 2‖ ^ 2 = 1 := by rw [norm_sq_E3]; simp [e3Basis]
    nlinarith [norm_nonneg (e3Basis 2)]
  have hRw : limMap k (stereoNorth w) - limMap k (stereoNorth 0) - A (complexPow3 k w) =
      φ w • complexPow3 k w + ψ w • e3Basis 2 := congr_fun hR_eq w
  constructor
  · rw [hRw]
    have t1 : ‖φ w • complexPow3 k w‖ ≤ (4 : ℝ) ^ k * ‖w‖ ^ (k + 2) := by
      rw [norm_smul, Real.norm_eq_abs, complexPow3_norm]
      calc |φ w| * ‖w‖ ^ k ≤ ((4 : ℝ) ^ k * ‖w‖ ^ 2) * ‖w‖ ^ k :=
            mul_le_mul_of_nonneg_right hφ_bd (by positivity)
        _ = (4 : ℝ) ^ k * ‖w‖ ^ (k + 2) := by rw [mul_assoc, ← pow_add, add_comm 2 k]
    have t2 : ‖ψ w • e3Basis 2‖ ≤ (4 : ℝ) ^ k * ‖w‖ ^ (k + 2) := by
      rw [norm_smul, Real.norm_eq_abs, he3_norm, mul_one]; exact hψ_bd
    have hsum : ‖φ w • complexPow3 k w + ψ w • e3Basis 2‖ ≤ 2 * (4 : ℝ) ^ k * ‖w‖ ^ (k + 2) :=
      (norm_add_le _ _).trans (by linarith)
    have hpow_d : ‖w‖ ^ (k + 2) ≤ δ ^ 2 * ‖w‖ ^ k := by
      rw [pow_add, mul_comm (‖w‖ ^ k)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw 2) (by positivity)
    have h24 : 2 * (4 : ℝ) ^ k ≤ C0 := by
      dsimp [C0]
      have : 0 ≤ 2 * (2 : ℝ) ^ (k + 1) * (k : ℝ) + (4 : ℝ) ^ k * (k : ℝ) +
          2 * (4 : ℝ) ^ k * (3 * (k : ℝ) + 2) := by positivity
      linarith
    calc ‖φ w • complexPow3 k w + ψ w • e3Basis 2‖
        ≤ 2 * (4 : ℝ) ^ k * ‖w‖ ^ (k + 2) := hsum
      _ ≤ (2 * (4 : ℝ) ^ k) * (δ ^ 2 * ‖w‖ ^ k) := mul_le_mul_of_nonneg_left hpow_d (by positivity)
      _ ≤ C0 * (δ ^ 2 * ‖w‖ ^ k) := mul_le_mul_of_nonneg_right h24 (by positivity)
      _ = (C0 * δ ^ 2) * ‖w‖ ^ k := by ring
      _ ≤ ε * ‖w‖ ^ k := mul_le_mul_of_nonneg_right hδ_sq (by positivity)
  · -- First derivative bound ‖fderiv R w‖ ≤ C0 * ‖w‖^(k+1) ≤ ε * ‖w‖^(k-1)!
    have hR_eq' : (fun u => limMap k (stereoNorth u) - limMap k (stereoNorth 0) -
      A (complexPow3 k u)) =
        φ • complexPow3 k + fun y => ψ y • e3Basis 2 := hR_eq
    rw [hR_eq']
    have hfd_bd := limMap_branch_fderiv_bound k hk hw1 hφ_bd
    have hpow_d : ‖w‖ ^ (k + 1) ≤ δ ^ 2 * ‖w‖ ^ (k - 1) := by
      have hk1 : k + 1 = 2 + (k - 1) := by omega
      rw [hk1, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw 2) (by positivity)
    calc ‖fderiv ℝ (φ • complexPow3 k + fun y => ψ y • e3Basis 2) w‖
        ≤ ((4 : ℝ) ^ k * (k : ℝ) + (2 : ℝ) ^ (k + 1) * (k : ℝ) +
            2 * (4 : ℝ) ^ k * (3 * (k : ℝ) + 2)) * ‖w‖ ^ (k + 1) := hfd_bd
      _ ≤ C0 * ‖w‖ ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (by
            dsimp [C0]
            have : 0 ≤ 2 * (4 : ℝ) ^ k + (2 : ℝ) ^ (k + 1) * (k : ℝ) := by positivity
            linarith) (by positivity)
      _ ≤ C0 * (δ ^ 2 * ‖w‖ ^ (k - 1)) := mul_le_mul_of_nonneg_left hpow_d hC0_pos.le
      _ = (C0 * δ ^ 2) * ‖w‖ ^ (k - 1) := by ring
      _ ≤ ε * ‖w‖ ^ (k - 1) := mul_le_mul_of_nonneg_right hδ_sq (by positivity)

lemma limMap_chart_immersion {k : ℕ} (hk : 2 ≤ k) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    {ω : E2 → E3} (hω_c : ContDiff ℝ (⊤ : ℕ∞) ω)
    (hω_pol : ∀ r θ : ℝ, ω (polarE2 r θ) =
      mkE3 (2 * r * Real.cos θ / (1 + r ^ 2)) (2 * r * Real.sin θ / (1 + r ^ 2))
           (sgn * (1 - r ^ 2) / (1 + r ^ 2)))
    {w : E2} (hw : w ≠ 0) :
    Function.Injective (fderiv ℝ (limMap k ∘ ω) w) := by
  obtain ⟨θ, hθ⟩ := exists_polarE2 w
  set r := ‖w‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hw
  have h1r2 : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have hρ_pos : 0 < 2 * r / (1 + r ^ 2) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  -- Compute limMap k (ω (polarE2 s φ)) explicitly
  have hpol : ∀ s φ : ℝ, limMap k (ω (polarE2 s φ)) =
      let ρ := 2 * s / (1 + s ^ 2)
      mkE3 (ρ ^ k * Real.cos ((k : ℝ) * φ)) (ρ ^ k * Real.sin ((k : ℝ) * φ))
           (((sgn * (1 - s ^ 2) / (1 + s ^ 2) - 1) / 2) * ρ ^ (2 * k)) := by
    intro s φ
    rw [hω_pol s φ]
    set ρ := 2 * s / (1 + s ^ 2)
    have hxy : (⟨2 * s * Real.cos φ / (1 + s ^ 2), 2 * s * Real.sin φ / (1 + s ^ 2)⟩ : ℂ) ^ k =
        ⟨ρ ^ k * Real.cos ((k : ℝ) * φ), ρ ^ k * Real.sin ((k : ℝ) * φ)⟩ := by
      have hrew : (⟨2 * s * Real.cos φ / (1 + s ^ 2), 2 * s * Real.sin φ / (1 + s ^ 2)⟩ : ℂ) =
          ⟨ρ * Real.cos φ, ρ * Real.sin φ⟩ := by apply Complex.ext <;> dsimp [ρ] <;> ring
      rw [hrew, complex_polar_pow]
    have hr2 : (2 * s * Real.cos φ / (1 + s ^ 2)) ^ 2 + (2 * s * Real.sin φ / (1 + s ^ 2)) ^ 2 =
        ρ ^ 2 := by
      have hsc := Real.cos_sq_add_sin_sq φ; dsimp [ρ]
      field_simp [(by positivity : (0 : ℝ) < 1 + s ^ 2).ne']; nlinarith
    ext i; fin_cases i
    · change ((⟨2 * s * Real.cos φ / (1 + s ^ 2), 2 * s * Real.sin φ / (1 + s ^ 2)⟩ : ℂ) ^ k).re +
        _ * (e3Basis 2) 0 = ρ ^ k * Real.cos ((k : ℝ) * φ)
      rw [hxy]; simp [e3Basis]
    · change ((⟨2 * s * Real.cos φ / (1 + s ^ 2), 2 * s * Real.sin φ / (1 + s ^ 2)⟩ : ℂ) ^ k).im +
        _ * (e3Basis 2) 1 = ρ ^ k * Real.sin ((k : ℝ) * φ)
      rw [hxy]; simp [e3Basis]
    · change 0 + ((sgn * (1 - s ^ 2) / (1 + s ^ 2) - 1) / 2) *
        ((2 * s * Real.cos φ / (1 + s ^ 2)) ^ 2 + (2 * s * Real.sin φ / (1 + s ^ 2)) ^ 2) ^ k *
        (e3Basis 2) 2 = _
      rw [hr2, ← pow_mul]; simp [e3Basis]
  -- Compute directional derivatives along u_r and u_θ
  set u_r := mkE2 (Real.cos θ) (Real.sin θ)
  set u_θ := mkE2 (-r * Real.sin θ) (r * Real.cos θ)
  have hcomp_d : HasFDerivAt (limMap k ∘ ω) (fderiv ℝ (limMap k ∘ ω) (polarE2 r θ)) (polarE2 r θ) :=
    (((limMap_contDiff k).comp hω_c).differentiable (by simp) (polarE2 r θ)).hasFDerivAt
  set ρr := 2 * r / (1 + r ^ 2)
  set dρr := 2 * (1 - r ^ 2) / (1 + r ^ 2) ^ 2
  have hρ_d : HasDerivAt (fun s : ℝ => 2 * s / (1 + s ^ 2)) dρr r := by
    have hnum : HasDerivAt (fun s : ℝ => 2 * s) 2 r :=
      ((hasDerivAt_id r).const_mul 2).congr_deriv (by ring)
    have hden : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * r) r :=
      ((hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_pow 2 r)).congr_deriv (by ring)
    exact (hnum.div hden h1r2.ne').congr_deriv (by dsimp [dρr]; ring)
  have hz_d : HasDerivAt (fun s : ℝ => (sgn * (1 - s ^ 2) / (1 + s ^ 2) - 1) / 2)
      (-2 * sgn * r / (1 + r ^ 2) ^ 2) r := by
    have hnum : HasDerivAt (fun s : ℝ => sgn * (1 - s ^ 2)) (-2 * sgn * r) r :=
      (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)).const_mul sgn).congr_deriv (by ring)
    have hden : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * r) r :=
      ((hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_pow 2 r)).congr_deriv (by ring)
    exact (((hnum.div hden h1r2.ne').sub (hasDerivAt_const r (1 : ℝ))).div_const 2).congr_deriv
      (by ring)
  set dz3 := (-2 * sgn * r / (1 + r ^ 2) ^ 2) * ρr ^ (2 * k) +
    ((sgn * (1 - r ^ 2) / (1 + r ^ 2) - 1) / 2) * (((2 * k : ℕ) : ℝ) * ρr ^ (2 * k - 1) * dρr)
  have hv_r : fderiv ℝ (limMap k ∘ ω) w u_r =
      mkE3 ((k : ℝ) * ρr ^ (k - 1) * dρr * Real.cos ((k : ℝ) * θ))
           ((k : ℝ) * ρr ^ (k - 1) * dρr * Real.sin ((k : ℝ) * θ)) dz3 := by
    rw [← hθ]
    have hcomp := hcomp_d.comp_hasDerivAt r (hasDerivAt_polarE2_r r θ)
    change HasDerivAt (fun s => limMap k (ω (polarE2 s θ))) _ r at hcomp
    have hfun : (fun s => limMap k (ω (polarE2 s θ))) = fun s =>
        mkE3 ((2 * s / (1 + s ^ 2)) ^ k * Real.cos ((k : ℝ) * θ))
             ((2 * s / (1 + s ^ 2)) ^ k * Real.sin ((k : ℝ) * θ))
             (((sgn * (1 - s ^ 2) / (1 + s ^ 2) - 1) / 2) * (2 * s / (1 + s ^ 2)) ^ (2 * k)) :=
      funext fun s => hpol s θ
    rw [hfun] at hcomp
    have hρk : HasDerivAt (fun s => (2 * s / (1 + s ^ 2)) ^ k) ((k : ℝ) * ρr ^ (k - 1) * dρr) r :=
      (hasDerivAt_pow k ρr).comp r hρ_d
    have hρ2k : HasDerivAt (fun s => (2 * s / (1 + s ^ 2)) ^ (2 * k))
        (((2 * k : ℕ) : ℝ) * ρr ^ (2 * k - 1) * dρr) r :=
      (hasDerivAt_pow (2 * k) ρr).comp r hρ_d
    exact hcomp.unique (hasDerivAt_mkE3 (hρk.mul_const _) (hρk.mul_const _) (hz_d.mul hρ2k))
  have hv_θ : fderiv ℝ (limMap k ∘ ω) w u_θ =
      mkE3 (-(k : ℝ) * ρr ^ k * Real.sin ((k : ℝ) * θ))
           ((k : ℝ) * ρr ^ k * Real.cos ((k : ℝ) * θ)) 0 := by
    rw [← hθ]
    have hcomp := hcomp_d.comp_hasDerivAt θ (hasDerivAt_polarE2_θ r θ)
    change HasDerivAt (fun φ => limMap k (ω (polarE2 r φ))) _ θ at hcomp
    have hfun : (fun φ => limMap k (ω (polarE2 r φ))) = fun φ =>
        mkE3 (ρr ^ k * Real.cos ((k : ℝ) * φ)) (ρr ^ k * Real.sin ((k : ℝ) * φ))
             (((sgn * (1 - r ^ 2) / (1 + r ^ 2) - 1) / 2) * ρr ^ (2 * k)) :=
      funext fun φ => hpol r φ
    rw [hfun] at hcomp
    have hkφ : HasDerivAt (fun φ : ℝ => (k : ℝ) * φ) (k : ℝ) θ :=
      ((hasDerivAt_id θ).const_mul (k : ℝ)).congr_deriv (by ring)
    have hd0 : HasDerivAt (fun φ => ρr ^ k * Real.cos ((k : ℝ) * φ))
        (-(k : ℝ) * ρr ^ k * Real.sin ((k : ℝ) * θ)) θ :=
      (((Real.hasDerivAt_cos ((k : ℝ) * θ)).comp θ hkφ).const_mul (ρr ^ k)).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun φ => ρr ^ k * Real.sin ((k : ℝ) * φ))
        ((k : ℝ) * ρr ^ k * Real.cos ((k : ℝ) * θ)) θ :=
      (((Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ hkφ).const_mul (ρr ^ k)).congr_deriv (by ring)
    exact hcomp.unique (hasDerivAt_mkE3 hd0 hd1 (hasDerivAt_const _ _))
  -- v_r and v_θ are orthogonal and BOTH nonzero!
  have horth : inner ℝ (fderiv ℝ (limMap k ∘ ω) w u_r) (fderiv ℝ (limMap k ∘ ω) w u_θ) = 0 := by
    rw [hv_r, hv_θ, inner_E3]; simp; ring
  have hvθ_ne : fderiv ℝ (limMap k ∘ ω) w u_θ ≠ 0 := by
    intro h0
    have hsq : ‖fderiv ℝ (limMap k ∘ ω) w u_θ‖ ^ 2 = ((k : ℝ) * ρr ^ k) ^ 2 := by
      rw [hv_θ, norm_sq_E3]; simp only [mkE3_zero, mkE3_one, mkE3_two]
      have := Real.sin_sq_add_cos_sq ((k : ℝ) * θ); nlinarith
    rw [h0, norm_zero, zero_pow (by norm_num)] at hsq
    have : 0 < ((k : ℝ) * ρr ^ k) ^ 2 := by positivity
    linarith
  have hvr_ne : fderiv ℝ (limMap k ∘ ω) w u_r ≠ 0 := by
    intro h0
    by_cases hr1 : r = 1
    · have h2 := congr_arg (fun p : E3 => p 2) h0
      rw [hv_r] at h2
      simp only [mkE3_two, WithLp.ofLp_zero, Pi.zero_apply, dz3, dρr, ρr, hr1] at h2
      norm_num at h2
      rcases hsgn with rfl | rfl <;> norm_num at h2
    · have hsq : (fderiv ℝ (limMap k ∘ ω) w u_r) 0 ^ 2 + (fderiv ℝ (limMap k ∘ ω) w u_r) 1 ^ 2 =
          ((k : ℝ) * ρr ^ (k - 1) * dρr) ^ 2 := by
        rw [hv_r]; simp only [mkE3_zero, mkE3_one]
        have := Real.cos_sq_add_sin_sq ((k : ℝ) * θ); nlinarith
      rw [h0] at hsq
      simp only [WithLp.ofLp_zero, Pi.zero_apply, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hsq
      have hdρ_ne : dρr ≠ 0 := by
        dsimp [dρr]; apply div_ne_zero _ (pow_ne_zero 2 h1r2.ne')
        intro h1; have : r ^ 2 = 1 := by linarith
        have : r = 1 := by nlinarith
        exact hr1 this
      have hpos : 0 < ((k : ℝ) * ρr ^ (k - 1) * dρr) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hk_pos.ne' (pow_ne_zero _ hρ_pos.ne')) hdρ_ne)
      linarith
  -- Every v ∈ E2 is a linear combination of u_r and u_θ!
  rw [injective_iff_map_eq_zero]
  intro v hv
  set a := v 0 * Real.cos θ + v 1 * Real.sin θ
  set b := (-v 0 * Real.sin θ + v 1 * Real.cos θ) / r
  have hv_decomp : v = a • u_r + b • u_θ := by
    have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq θ]
    ext i; fin_cases i
    · change v 0 = a * Real.cos θ + b * (-r * Real.sin θ)
      dsimp [a, b]; field_simp [hr_pos.ne']; ring_nf; rw [hsin2]; ring
    · change v 1 = a * Real.sin θ + b * (r * Real.cos θ)
      dsimp [a, b]; field_simp [hr_pos.ne']; ring_nf; rw [hsin2]; ring
  rw [hv_decomp, map_add, map_smul, map_smul] at hv
  have ha0 : a = 0 := by
    have h1 := congr_arg (fun x => inner ℝ x (fderiv ℝ (limMap k ∘ ω) w u_r)) hv
    rw [inner_zero_left, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, real_inner_comm (fderiv ℝ (limMap k ∘ ω) w u_r)
        (fderiv ℝ (limMap k ∘ ω) w u_θ), horth, mul_zero,
      add_zero, real_inner_self_eq_norm_sq] at h1
    exact (mul_eq_zero.mp h1).resolve_right (sq_pos_of_pos (norm_pos_iff.mpr hvr_ne)).ne'
  have hb0 : b = 0 := by
    have h1 := congr_arg (fun x => inner ℝ x (fderiv ℝ (limMap k ∘ ω) w u_θ)) hv
    rw [inner_zero_left, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, horth, mul_zero, zero_add, real_inner_self_eq_norm_sq] at h1
    exact (mul_eq_zero.mp h1).resolve_right (sq_pos_of_pos (norm_pos_iff.mpr hvθ_ne)).ne'
  rw [hv_decomp, ha0, hb0, zero_smul, zero_smul, add_zero]

lemma limMap_hasIsolatedBranchPoints (k : ℕ) (hk : 2 ≤ k) :
    HasIsolatedBranchPoints (limMap k) := by
  refine ⟨limMap_contDiff k, {stereoNorth 0, stereoSouth 0}, Set.toFinite _, fun p hp => ?_⟩
  have hp_ne_N : p ≠ stereoNorth 0 := fun h => hp.2 (Set.mem_insert_iff.mpr (Or.inl h))
  have hp_ne_S : p ≠ stereoSouth 0 := fun h =>
    hp.2 (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h)))
  have hsn_pol : ∀ r θ : ℝ, stereoNorth (polarE2 r θ) =
      mkE3 (2 * r * Real.cos θ / (1 + r ^ 2)) (2 * r * Real.sin θ / (1 + r ^ 2))
           ((1 : ℝ) * (1 - r ^ 2) / (1 + r ^ 2)) := fun r θ => by
    have hr2 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ; nlinarith
    ext i; fin_cases i
    · change 2 * (r * Real.cos θ) / (1 + ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2)) =
        2 * r * Real.cos θ / (1 + r ^ 2)
      rw [hr2]; ring
    · change 2 * (r * Real.sin θ) / (1 + ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2)) =
        2 * r * Real.sin θ / (1 + r ^ 2)
      rw [hr2]; ring
    · change (1 - ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2)) /
        (1 + ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2)) =
        (1 : ℝ) * (1 - r ^ 2) / (1 + r ^ 2)
      rw [hr2]; ring
  have hss_pol : ∀ r θ : ℝ, stereoSouth (polarE2 r θ) =
      mkE3 (2 * r * Real.cos θ / (1 + r ^ 2)) (2 * r * Real.sin θ / (1 + r ^ 2))
           ((-1 : ℝ) * (1 - r ^ 2) / (1 + r ^ 2)) := fun r θ => by
    have hr2 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ; nlinarith
    ext i; fin_cases i
    · change 2 * (r * Real.cos θ) / (1 + ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2)) =
        2 * r * Real.cos θ / (1 + r ^ 2)
      rw [hr2]; ring
    · change 2 * (r * Real.sin θ) / (1 + ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2)) =
        2 * r * Real.sin θ / (1 + r ^ 2)
      rw [hr2]; ring
    · change (((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) - 1) /
        (1 + ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2)) =
        (-1 : ℝ) * (1 - r ^ 2) / (1 + r ^ 2)
      rw [hr2]; ring
  constructor
  · intro w hw
    have hw_ne : w ≠ 0 := fun h0 => hp_ne_N (by rw [← hw, h0])
    exact limMap_chart_immersion hk 1 (Or.inl rfl) stereoNorth_contDiff hsn_pol hw_ne
  · intro w hw
    have hw_ne : w ≠ 0 := fun h0 => hp_ne_S (by rw [← hw, h0])
    exact limMap_chart_immersion hk (-1) (Or.inr rfl) stereoSouth_contDiff hss_pol hw_ne

/-- Main Theorem for Part 1: every odd branch order `k ≥ 3` is realizable as a `C²(S²)` limit of
smooth Alexandrov-embedded spheres with isolated branch points. -/
lemma part1_odd_realizable (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k) :
    ∃ (i : ℕ → E3 → E3) (lim : E3 → E3),
      (∀ n, IsSmoothBallImmersion (i n)) ∧
      TendstoC2Sphere i lim ∧
      HasBranchPointAtNorth lim k ∧
      HasIsolatedBranchPoints lim := by
  obtain ⟨m, rfl⟩ := hodd
  have hm : 1 ≤ m := by omega
  obtain ⟨M1, hM1_nn, hM1_bd⟩ := exists_deriv_rho_bound
  set α : ℝ := ((2 * m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * m) / (2 * (1 + 2 * M1))
  have hα_pos : 0 < α := by positivity
  have hα_le : α * (1 + 2 * M1) ≤ ((2 * m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * m) / 2 := by
    have hden : (0 : ℝ) < 1 + 2 * M1 := by positivity
    dsimp [α]; field_simp [hden.ne']; linarith
  have hinj : ∀ w : E2, Function.Injective (fderiv ℝ (Phi m α) w) :=
    Phi_fderiv_inj hm hM1_nn hM1_bd hα_pos hα_le
  obtain ⟨c, hc_pos, hc_det⟩ := exists_tubular_thickness hinj
  refine ⟨seqMap m α c, limMap (2 * m + 1),
    seqMap_isSmoothBallImmersion hinj hc_pos hc_det,
    seqMap_tendstoC2Sphere hm hinj,
    limMap_hasBranchPointAtNorth (2 * m + 1) (by omega),
    limMap_hasIsolatedBranchPoints (2 * m + 1) (by omega)⟩

end OMA.P1_mo_180240

namespace OMA.P2_mo_180240

open OMA.S_mo_180240

noncomputable def mkE3 (a b c : ℝ) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a, b, c]

noncomputable def mkE2 (a b : ℝ) : E2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

@[simp] lemma mkE3_zero (a b c : ℝ) : mkE3 a b c 0 = a := rfl
@[simp] lemma mkE3_one (a b c : ℝ) : mkE3 a b c 1 = b := rfl
@[simp] lemma mkE3_two (a b c : ℝ) : mkE3 a b c 2 = c := rfl
@[simp] lemma mkE2_zero (a b : ℝ) : mkE2 a b 0 = a := rfl
@[simp] lemma mkE2_one (a b : ℝ) : mkE2 a b 1 = b := rfl

lemma norm_sq_E3 (p : E3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

lemma norm_sq_E2 (w : E2) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma inner_E3 (u v : E3) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [mul_comm]

noncomputable def e20 : E2 := mkE2 1 0
noncomputable def e21 : E2 := mkE2 0 1

lemma norm_e20 : ‖e20‖ = 1 := by
  have h : ‖e20‖ ^ 2 = 1 := by rw [norm_sq_E2]; simp [e20]
  nlinarith [norm_nonneg e20]

lemma norm_e21 : ‖e21‖ = 1 := by
  have h : ‖e21‖ ^ 2 = 1 := by rw [norm_sq_E2]; simp [e21]
  nlinarith [norm_nonneg e21]

lemma stereoNorth_norm (w : E2) : ‖stereoNorth w‖ = 1 := by
  have hpos : 0 < 1 + (w 0 ^ 2 + w 1 ^ 2) := by positivity
  have hsq : ‖stereoNorth w‖ ^ 2 = 1 := by
    rw [norm_sq_E3]
    change (2 * w 0 / (1 + (w 0 ^ 2 + w 1 ^ 2))) ^ 2 +
      (2 * w 1 / (1 + (w 0 ^ 2 + w 1 ^ 2))) ^ 2 +
      ((1 - (w 0 ^ 2 + w 1 ^ 2)) / (1 + (w 0 ^ 2 + w 1 ^ 2))) ^ 2 = 1
    field_simp [hpos.ne']; ring
  nlinarith [norm_nonneg (stereoNorth w)]

lemma stereoNorth_mem_closedBall3 (w : E2) : stereoNorth w ∈ closedBall3 := by
  simp [closedBall3, Metric.mem_closedBall, dist_zero_right, stereoNorth_norm]

lemma contDiff_mkE3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f0 f1 f2 : E → ℝ}
    (h0 : ContDiff ℝ n f0) (h1 : ContDiff ℝ n f1) (h2 : ContDiff ℝ n f2) :
    ContDiff ℝ n (fun x => mkE3 (f0 x) (f1 x) (f2 x)) := by
  change ContDiff ℝ n (fun x => (EuclideanSpace.equiv (Fin 3) ℝ).symm ![f0 x, f1 x, f2 x])
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i; fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

lemma contDiff_coord_E2 (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun w : E2 => w i) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ)).contDiff

lemma contDiff_coord_E3 (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun p : E3 => p i) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ)).contDiff

lemma stereoNorth_contDiff : ContDiff ℝ (⊤ : ℕ∞) stereoNorth := by
  have h0 := contDiff_coord_E2 0
  have h1 := contDiff_coord_E2 1
  have hr2 : ContDiff ℝ (⊤ : ℕ∞) (fun w : E2 => w 0 ^ 2 + w 1 ^ 2) := (h0.pow 2).add (h1.pow 2)
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun w : E2 => 1 + (w 0 ^ 2 + w 1 ^ 2)) :=
    contDiff_const.add hr2
  have hne : ∀ w : E2, 1 + (w 0 ^ 2 + w 1 ^ 2) ≠ 0 := fun w => by positivity
  exact contDiff_mkE3 ((contDiff_const.mul h0).div hden hne)
    ((contDiff_const.mul h1).div hden hne) ((contDiff_const.sub hr2).div hden hne)

noncomputable def invStereoNorth (p : E3) : E2 :=
  mkE2 (p 0 / (1 + p 2)) (p 1 / (1 + p 2))

lemma invStereoNorth_stereoNorth (w : E2) : invStereoNorth (stereoNorth w) = w := by
  have hpos : 0 < 1 + (w 0 ^ 2 + w 1 ^ 2) := by positivity
  ext i; fin_cases i
  · change (2 * w 0 / (1 + (w 0 ^ 2 + w 1 ^ 2))) /
      (1 + (1 - (w 0 ^ 2 + w 1 ^ 2)) / (1 + (w 0 ^ 2 + w 1 ^ 2))) = w 0
    field_simp [hpos.ne']; ring
  · change (2 * w 1 / (1 + (w 0 ^ 2 + w 1 ^ 2))) /
      (1 + (1 - (w 0 ^ 2 + w 1 ^ 2)) / (1 + (w 0 ^ 2 + w 1 ^ 2))) = w 1
    field_simp [hpos.ne']; ring

lemma invStereoNorth_differentiableAt (w : E2) :
    DifferentiableAt ℝ invStereoNorth (stereoNorth w) := by
  have hpos : 0 < 1 + (w 0 ^ 2 + w 1 ^ 2) := by positivity
  have hden_ne : 1 + (stereoNorth w) 2 ≠ 0 := by
    change 1 + (1 - (w 0 ^ 2 + w 1 ^ 2)) / (1 + (w 0 ^ 2 + w 1 ^ 2)) ≠ 0
    have : 1 + (1 - (w 0 ^ 2 + w 1 ^ 2)) / (1 + (w 0 ^ 2 + w 1 ^ 2)) =
        2 / (1 + (w 0 ^ 2 + w 1 ^ 2)) := by field_simp [hpos.ne']; ring
    rw [this]; positivity
  have hc0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : E3 => p 0) (stereoNorth w) :=
    (contDiff_coord_E3 0).contDiffAt
  have hc1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : E3 => p 1) (stereoNorth w) :=
    (contDiff_coord_E3 1).contDiffAt
  have hc2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : E3 => 1 + p 2) (stereoNorth w) :=
    (contDiff_const.add (contDiff_coord_E3 2)).contDiffAt
  have hd0 : DifferentiableAt ℝ (fun p : E3 => p 0 / (1 + p 2)) (stereoNorth w) :=
    (hc0.div hc2 hden_ne).differentiableAt (by simp)
  have hd1 : DifferentiableAt ℝ (fun p : E3 => p 1 / (1 + p 2)) (stereoNorth w) :=
    (hc1.div hc2 hden_ne).differentiableAt (by simp)
  change DifferentiableAt ℝ
    (fun p : E3 => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p 0 / (1 + p 2), p 1 / (1 + p 2)])
    (stereoNorth w)
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiableAt.comp _ ?_
  rw [differentiableAt_pi]
  intro i; fin_cases i
  · simpa using hd0
  · simpa using hd1

lemma stereoNorth_fderiv_inj (w : E2) : Function.Injective (fderiv ℝ stereoNorth w) := by
  have hcomp : (fderiv ℝ invStereoNorth (stereoNorth w)).comp (fderiv ℝ stereoNorth w) =
      ContinuousLinearMap.id ℝ E2 := by
    rw [← fderiv_comp w (invStereoNorth_differentiableAt w)
      (stereoNorth_contDiff.differentiable (by simp) w)]
    have heq : invStereoNorth ∘ stereoNorth = id := funext invStereoNorth_stereoNorth
    rw [heq, fderiv_id]
  intro u v huv
  calc u = (fderiv ℝ invStereoNorth (stereoNorth w)) (fderiv ℝ stereoNorth w u) := by
        simpa using (congr_arg (fun L => L u) hcomp).symm
    _ = (fderiv ℝ invStereoNorth (stereoNorth w)) (fderiv ℝ stereoNorth w v) := by rw [huv]
    _ = v := by simpa using congr_arg (fun L => L v) hcomp

/-! ### Quaternion `SO(3)` double cover and homotopy lifting -/

def IsSO3 (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  R.transpose * R = 1 ∧ R.det = 1

def quatToSO3 (q : Quaternion ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2,
     2 * (q.imI * q.imJ - q.re * q.imK),
     2 * (q.imI * q.imK + q.re * q.imJ);
     2 * (q.imI * q.imJ + q.re * q.imK),
     q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2,
     2 * (q.imJ * q.imK - q.re * q.imI);
     2 * (q.imI * q.imK - q.re * q.imJ),
     2 * (q.imJ * q.imK + q.re * q.imI),
     q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2]

@[simp] lemma quat_one_re : (1 : Quaternion ℝ).re = 1 := rfl
@[simp] lemma quat_one_imI : (1 : Quaternion ℝ).imI = 0 := rfl
@[simp] lemma quat_one_imJ : (1 : Quaternion ℝ).imJ = 0 := rfl
@[simp] lemma quat_one_imK : (1 : Quaternion ℝ).imK = 0 := rfl

lemma quatToSO3_one : quatToSO3 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatToSO3]

lemma quatToSO3_mul (q1 q2 : Quaternion ℝ) :
    quatToSO3 (q1 * q2) = quatToSO3 q1 * quatToSO3 q2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [quatToSO3, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma quatToSO3_star (q : Quaternion ℝ) :
    quatToSO3 (star q) = (quatToSO3 q).transpose := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatToSO3] <;> ring

lemma quat_normSq_eq (q : Quaternion ℝ) :
    q.normSq = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  simp [Quaternion.normSq_def']

lemma quat_mul_star_of_normSq (q : Quaternion ℝ) (hq : q.normSq = 1) :
    q * star q = 1 := by
  have hn := quat_normSq_eq q; rw [hq] at hn
  ext <;> simp <;> linarith

lemma quat_star_mul_of_normSq (q : Quaternion ℝ) (hq : q.normSq = 1) :
    star q * q = 1 := by
  have hn := quat_normSq_eq q; rw [hq] at hn
  ext <;> simp <;> linarith

lemma quatToSO3_eq_one_iff (q : Quaternion ℝ) (hq : q.normSq = 1) :
    quatToSO3 q = 1 ↔ q = 1 ∨ q = -1 := by
  constructor
  · intro h
    have h00 : q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2 = 1 := by
      have := congr_fun (congr_fun h 0) 0; simpa [quatToSO3] using this
    have h11 : q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2 = 1 := by
      have := congr_fun (congr_fun h 1) 1; simpa [quatToSO3] using this
    have h22 : q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2 = 1 := by
      have := congr_fun (congr_fun h 2) 2; simpa [quatToSO3] using this
    have hn := quat_normSq_eq q; rw [hq] at hn
    have hi : q.imI = 0 := by nlinarith
    have hj : q.imJ = 0 := by nlinarith
    have hk : q.imK = 0 := by nlinarith
    have hw : q.re = 1 ∨ q.re = -1 := by
      have : (q.re - 1) * (q.re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h1 | h2
      · left; linarith
      · right; linarith
    rcases hw with hw | hw
    · left; ext <;> simp [hw, hi, hj, hk]
    · right; ext <;> simp [hw, hi, hj, hk]
  · rintro (rfl | rfl)
    · exact quatToSO3_one
    · ext i j; fin_cases i <;> fin_cases j <;> simp [quatToSO3]

noncomputable def so3ToQuat (R : Matrix (Fin 3) (Fin 3) ℝ) : Quaternion ℝ :=
  let w := Real.sqrt (1 + R 0 0 + R 1 1 + R 2 2) / 2
  ⟨w, (R 2 1 - R 1 2) / (4 * w), (R 0 2 - R 2 0) / (4 * w), (R 1 0 - R 0 1) / (4 * w)⟩

lemma isSO3_mul_transpose {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) :
    R * R.transpose = 1 :=
  mul_eq_one_comm.mp hR.1

lemma isSO3_adjugate_eq_transpose {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) :
    R.adjugate = R.transpose := by
  have h1 : R.adjugate * R = 1 := by rw [Matrix.adjugate_mul, hR.2, one_smul]
  calc R.adjugate = R.adjugate * (R * R.transpose) := by rw [isSO3_mul_transpose hR, mul_one]
    _ = (R.adjugate * R) * R.transpose := by rw [Matrix.mul_assoc]
    _ = R.transpose := by rw [h1, one_mul]

lemma isSO3_cofactors {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) :
    R 0 0 = R 1 1 * R 2 2 - R 1 2 * R 2 1 ∧
    R 0 1 = R 1 2 * R 2 0 - R 1 0 * R 2 2 ∧
    R 0 2 = R 1 0 * R 2 1 - R 1 1 * R 2 0 ∧
    R 1 0 = R 0 2 * R 2 1 - R 0 1 * R 2 2 ∧
    R 1 1 = R 0 0 * R 2 2 - R 0 2 * R 2 0 ∧
    R 1 2 = R 0 1 * R 2 0 - R 0 0 * R 2 1 ∧
    R 2 0 = R 0 1 * R 1 2 - R 0 2 * R 1 1 ∧
    R 2 1 = R 0 2 * R 1 0 - R 0 0 * R 1 2 ∧
    R 2 2 = R 0 0 * R 1 1 - R 0 1 * R 1 0 := by
  have hadj := isSO3_adjugate_eq_transpose hR
  have get_c : ∀ i j : Fin 3, R i j = R.adjugate j i := fun i j => by
    have := congr_fun (congr_fun hadj j) i
    simpa [Matrix.transpose_apply] using this.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [get_c]
      simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]
      try ring

lemma isSO3_rows_cols {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) :
    (R 0 0 ^ 2 + R 0 1 ^ 2 + R 0 2 ^ 2 = 1) ∧
    (R 1 0 ^ 2 + R 1 1 ^ 2 + R 1 2 ^ 2 = 1) ∧
    (R 2 0 ^ 2 + R 2 1 ^ 2 + R 2 2 ^ 2 = 1) ∧
    (R 0 0 * R 1 0 + R 0 1 * R 1 1 + R 0 2 * R 1 2 = 0) ∧
    (R 0 0 * R 2 0 + R 0 1 * R 2 1 + R 0 2 * R 2 2 = 0) ∧
    (R 1 0 * R 2 0 + R 1 1 * R 2 1 + R 1 2 * R 2 2 = 0) ∧
    (R 0 0 ^ 2 + R 1 0 ^ 2 + R 2 0 ^ 2 = 1) ∧
    (R 0 1 ^ 2 + R 1 1 ^ 2 + R 2 1 ^ 2 = 1) ∧
    (R 0 2 ^ 2 + R 1 2 ^ 2 + R 2 2 ^ 2 = 1) ∧
    (R 0 0 * R 0 1 + R 1 0 * R 1 1 + R 2 0 * R 2 1 = 0) ∧
    (R 0 0 * R 0 2 + R 1 0 * R 1 2 + R 2 0 * R 2 2 = 0) ∧
    (R 0 1 * R 0 2 + R 1 1 * R 1 2 + R 2 1 * R 2 2 = 0) := by
  have h1 := isSO3_mul_transpose hR
  have h2 := hR.1
  have hr : ∀ i j : Fin 3, (R * R.transpose) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j :=
    fun i j => congr_fun (congr_fun h1 i) j
  have hc : ∀ i j : Fin 3, (R.transpose * R) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j :=
    fun i j => congr_fun (congr_fun h2 i) j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using hr 0 0
  · simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using hr 1 1
  · simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using hr 2 2
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using hr 0 1
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using hr 0 2
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using hr 1 2
  · simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using hc 0 0
  · simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using hc 1 1
  · simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using hc 2 2
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using hc 0 1
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using hc 0 2
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using hc 1 2

lemma so3ToQuat_spec {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R)
    (htr : 0 < 1 + R 0 0 + R 1 1 + R 2 2) :
    (so3ToQuat R).normSq = 1 ∧ 0 < (so3ToQuat R).re ∧ quatToSO3 (so3ToQuat R) = R := by
  set T := 1 + R 0 0 + R 1 1 + R 2 2
  set w := Real.sqrt T / 2
  have hw_pos : 0 < w := div_pos (Real.sqrt_pos.mpr htr) (by norm_num)
  have hw_ne : w ≠ 0 := hw_pos.ne'
  have hw2 : 4 * w ^ 2 = T := by
    dsimp [w]; rw [div_pow, Real.sq_sqrt htr.le]; ring
  obtain ⟨c00, c01, c02, c10, c11, c12, c20, c21, c22⟩ := isSO3_cofactors hR
  obtain ⟨r00, r11, r22, r01, r02, r12, k00, k11, k22, k01, k02, k12⟩ := isSO3_rows_cols hR
  have hnorm : (so3ToQuat R).normSq = 1 := by
    rw [quat_normSq_eq]
    change w ^ 2 + ((R 2 1 - R 1 2) / (4 * w)) ^ 2 + ((R 0 2 - R 2 0) / (4 * w)) ^ 2 +
      ((R 1 0 - R 0 1) / (4 * w)) ^ 2 = 1
    field_simp [hw_ne]
    linear_combination (4 * w ^ 2 + T - 4) * hw2 + r00 + r11 + r22 - 2 * c00 - 2 * c11 - 2 * c22
  have hmat : quatToSO3 (so3ToQuat R) = R := by
    ext i j
    fin_cases i <;> fin_cases j
    · change w ^ 2 + ((R 2 1 - R 1 2) / (4 * w)) ^ 2 - ((R 0 2 - R 2 0) / (4 * w)) ^ 2 -
        ((R 1 0 - R 0 1) / (4 * w)) ^ 2 = R 0 0
      field_simp [hw_ne]
      linear_combination (4 * w ^ 2 + T - 4 * R 0 0) * hw2 - r00 + r11 + r22 - 2 * k00 -
        2 * c00 + 2 * c11 + 2 * c22
    · change 2 * (((R 2 1 - R 1 2) / (4 * w)) * ((R 0 2 - R 2 0) / (4 * w)) -
        w * ((R 1 0 - R 0 1) / (4 * w))) = R 0 1
      field_simp [hw_ne]
      linear_combination (-(2 * (R 1 0 - R 0 1)) - 4 * R 0 1) * hw2 - 2 * c01 - 2 * c10 -
        2 * r01 - 2 * k01
    · change 2 * (((R 2 1 - R 1 2) / (4 * w)) * ((R 1 0 - R 0 1) / (4 * w)) +
        w * ((R 0 2 - R 2 0) / (4 * w))) = R 0 2
      field_simp [hw_ne]
      linear_combination (2 * (R 0 2 - R 2 0) - 4 * R 0 2) * hw2 - 2 * c02 - 2 * c20 -
        2 * r02 - 2 * k02
    · change 2 * (((R 2 1 - R 1 2) / (4 * w)) * ((R 0 2 - R 2 0) / (4 * w)) +
        w * ((R 1 0 - R 0 1) / (4 * w))) = R 1 0
      field_simp [hw_ne]
      linear_combination (2 * (R 1 0 - R 0 1) - 4 * R 1 0) * hw2 - 2 * c01 - 2 * c10 -
        2 * r01 - 2 * k01
    · change w ^ 2 - ((R 2 1 - R 1 2) / (4 * w)) ^ 2 + ((R 0 2 - R 2 0) / (4 * w)) ^ 2 -
        ((R 1 0 - R 0 1) / (4 * w)) ^ 2 = R 1 1
      field_simp [hw_ne]
      linear_combination (4 * w ^ 2 + T - 4 * R 1 1) * hw2 + r00 - r11 + r22 - 2 * k11 +
        2 * c00 - 2 * c11 + 2 * c22
    · change 2 * (((R 0 2 - R 2 0) / (4 * w)) * ((R 1 0 - R 0 1) / (4 * w)) -
        w * ((R 2 1 - R 1 2) / (4 * w))) = R 1 2
      field_simp [hw_ne]
      linear_combination (-(2 * (R 2 1 - R 1 2)) - 4 * R 1 2) * hw2 - 2 * c12 - 2 * c21 -
        2 * r12 - 2 * k12
    · change 2 * (((R 2 1 - R 1 2) / (4 * w)) * ((R 1 0 - R 0 1) / (4 * w)) -
        w * ((R 0 2 - R 2 0) / (4 * w))) = R 2 0
      field_simp [hw_ne]
      linear_combination (-(2 * (R 0 2 - R 2 0)) - 4 * R 2 0) * hw2 - 2 * c02 - 2 * c20 -
        2 * r02 - 2 * k02
    · change 2 * (((R 0 2 - R 2 0) / (4 * w)) * ((R 1 0 - R 0 1) / (4 * w)) +
        w * ((R 2 1 - R 1 2) / (4 * w))) = R 2 1
      field_simp [hw_ne]
      linear_combination (2 * (R 2 1 - R 1 2) - 4 * R 2 1) * hw2 - 2 * c12 - 2 * c21 -
        2 * r12 - 2 * k12
    · change w ^ 2 - ((R 2 1 - R 1 2) / (4 * w)) ^ 2 - ((R 0 2 - R 2 0) / (4 * w)) ^ 2 +
        ((R 1 0 - R 0 1) / (4 * w)) ^ 2 = R 2 2
      field_simp [hw_ne]
      linear_combination (4 * w ^ 2 + T - 4 * R 2 2) * hw2 + r00 + r11 - r22 - 2 * k22 +
        2 * c00 + 2 * c11 - 2 * c22
  exact ⟨hnorm, hw_pos, hmat⟩

lemma so3ToQuat_one : so3ToQuat 1 = 1 := by
  ext <;> simp [so3ToQuat]
  norm_num

lemma isSO3_mul {R1 R2 : Matrix (Fin 3) (Fin 3) ℝ} (h1 : IsSO3 R1) (h2 : IsSO3 R2) :
    IsSO3 (R1 * R2) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R1.transpose, h1.1, one_mul,
      h2.1]
  · rw [Matrix.det_mul, h1.2, h2.2, mul_one]

lemma isSO3_transpose {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : IsSO3 R) : IsSO3 R.transpose :=
  ⟨by rw [Matrix.transpose_transpose]; exact isSO3_mul_transpose hR,
   by rw [Matrix.det_transpose]; exact hR.2⟩

lemma so3ToQuat_eq_of_re_pos {R : Matrix (Fin 3) (Fin 3) ℝ} {q : Quaternion ℝ}
    (hR : IsSO3 R) (htr : 0 < 1 + R 0 0 + R 1 1 + R 2 2)
    (hq_norm : q.normSq = 1) (hq_re : 0 < q.re) (hq_mat : quatToSO3 q = R) :
    q = so3ToQuat R := by
  obtain ⟨hs_norm, hs_re, hs_mat⟩ := so3ToQuat_spec hR htr
  have hmul : quatToSO3 (star (so3ToQuat R) * q) = 1 := by
    rw [quatToSO3_mul, quatToSO3_star, hs_mat, hq_mat, hR.1]
  have hnm : (star (so3ToQuat R) * q).normSq = 1 := by
    rw [map_mul, Quaternion.normSq_star, hs_norm, hq_norm, mul_one]
  rcases (quatToSO3_eq_one_iff _ hnm).mp hmul with h1 | h2
  · calc q = (so3ToQuat R * star (so3ToQuat R)) * q := by
          rw [quat_mul_star_of_normSq _ hs_norm, one_mul]
      _ = so3ToQuat R * (star (so3ToQuat R) * q) := by rw [mul_assoc]
      _ = so3ToQuat R := by rw [h1, mul_one]
  · exfalso
    have hq_neg : q = -so3ToQuat R := by
      calc q = so3ToQuat R * (star (so3ToQuat R) * q) := by
            rw [← mul_assoc, quat_mul_star_of_normSq _ hs_norm, one_mul]
        _ = -so3ToQuat R := by rw [h2, mul_neg_one]
    have : q.re = -(so3ToQuat R).re := by rw [hq_neg]; rfl
    linarith

lemma quat_re_ne_zero_of_tr_pos {q : Quaternion ℝ} (hq : q.normSq = 1)
    (htr : 0 < 1 + (quatToSO3 q) 0 0 + (quatToSO3 q) 1 1 + (quatToSO3 q) 2 2) :
    q.re ≠ 0 := by
  intro h0
  have hn := quat_normSq_eq q; rw [hq] at hn
  have htr' : 1 + (quatToSO3 q) 0 0 + (quatToSO3 q) 1 1 + (quatToSO3 q) 2 2 = 4 * q.re ^ 2 := by
    simp [quatToSO3]; linarith
  rw [htr', h0] at htr; norm_num at htr

/-- Coordinatewise continuity of a quaternion-valued map (avoids `TopologicalSpace` lookup). -/
def ContOnQuat {α : Type*} [TopologicalSpace α] (q : α → Quaternion ℝ) (s : Set α) : Prop :=
  ContinuousOn (fun x => (q x).re) s ∧ ContinuousOn (fun x => (q x).imI) s ∧
  ContinuousOn (fun x => (q x).imJ) s ∧ ContinuousOn (fun x => (q x).imK) s

lemma contOnQuat_const {α : Type*} [TopologicalSpace α] (c : Quaternion ℝ) (s : Set α) :
    ContOnQuat (fun _ => c) s :=
  ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const⟩

lemma contOnQuat_mul {α : Type*} [TopologicalSpace α] {s : Set α} {q1 q2 : α → Quaternion ℝ}
    (h1 : ContOnQuat q1 s) (h2 : ContOnQuat q2 s) : ContOnQuat (fun x => q1 x * q2 x) s := by
  obtain ⟨r1, i1, j1, k1⟩ := h1
  obtain ⟨r2, i2, j2, k2⟩ := h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : (fun x => (q1 x * q2 x).re) =
        (fun x => (q1 x).re) * (fun x => (q2 x).re) - (fun x => (q1 x).imI) *
          (fun x => (q2 x).imI) -
        (fun x => (q1 x).imJ) * (fun x => (q2 x).imJ) - (fun x => (q1 x).imK) *
          (fun x => (q2 x).imK) := by
      ext x; simp
    rw [h]; exact (((r1.mul r2).sub (i1.mul i2)).sub (j1.mul j2)).sub (k1.mul k2)
  · have h : (fun x => (q1 x * q2 x).imI) =
        (fun x => (q1 x).re) * (fun x => (q2 x).imI) + (fun x => (q1 x).imI) *
          (fun x => (q2 x).re) +
        (fun x => (q1 x).imJ) * (fun x => (q2 x).imK) - (fun x => (q1 x).imK) *
          (fun x => (q2 x).imJ) := by
      ext x; simp
    rw [h]; exact (((r1.mul i2).add (i1.mul r2)).add (j1.mul k2)).sub (k1.mul j2)
  · have h : (fun x => (q1 x * q2 x).imJ) =
        (fun x => (q1 x).re) * (fun x => (q2 x).imJ) - (fun x => (q1 x).imI) *
          (fun x => (q2 x).imK) +
        (fun x => (q1 x).imJ) * (fun x => (q2 x).re) + (fun x => (q1 x).imK) *
          (fun x => (q2 x).imI) := by
      ext x; simp
    rw [h]; exact (((r1.mul j2).sub (i1.mul k2)).add (j1.mul r2)).add (k1.mul i2)
  · have h : (fun x => (q1 x * q2 x).imK) =
        (fun x => (q1 x).re) * (fun x => (q2 x).imK) + (fun x => (q1 x).imI) *
          (fun x => (q2 x).imJ) -
        (fun x => (q1 x).imJ) * (fun x => (q2 x).imI) + (fun x => (q1 x).imK) *
          (fun x => (q2 x).re) := by
      ext x; simp
    rw [h]; exact (((r1.mul k2).add (i1.mul j2)).sub (j1.mul i2)).add (k1.mul r2)

lemma contOnQuat_star {α : Type*} [TopologicalSpace α] {s : Set α} {q : α → Quaternion ℝ}
    (h : ContOnQuat q s) : ContOnQuat (fun x => star (q x)) s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : (fun x => (star (q x)).re) = (fun x => (q x).re) := by ext x; simp
    rw [he]; exact h.1
  · have he : (fun x => (star (q x)).imI) = -(fun x => (q x).imI) := by ext x; simp
    rw [he]; exact h.2.1.neg
  · have he : (fun x => (star (q x)).imJ) = -(fun x => (q x).imJ) := by ext x; simp
    rw [he]; exact h.2.2.1.neg
  · have he : (fun x => (star (q x)).imK) = -(fun x => (q x).imK) := by ext x; simp
    rw [he]; exact h.2.2.2.neg

lemma contOnQuat_mono {α : Type*} [TopologicalSpace α] {s t : Set α} {q : α → Quaternion ℝ}
    (h : ContOnQuat q s) (hst : t ⊆ s) : ContOnQuat q t :=
  ⟨h.1.mono hst, h.2.1.mono hst, h.2.2.1.mono hst, h.2.2.2.mono hst⟩

lemma contOnQuat_so3ToQuat {α : Type*} [TopologicalSpace α] {s : Set α}
    {F : α → Matrix (Fin 3) (Fin 3) ℝ} (hF : ContinuousOn F s)
    (htr : ∀ x ∈ s, 0 < 1 + F x 0 0 + F x 1 1 + F x 2 2) :
    ContOnQuat (fun x => so3ToQuat (F x)) s := by
  have hent : ∀ i j : Fin 3, ContinuousOn (fun x => F x i j) s := fun i j =>
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hF)
  have hw : ContinuousOn (fun x => Real.sqrt (1 + F x 0 0 + F x 1 1 + F x 2 2) / 2) s :=
    ((Real.continuous_sqrt.comp_continuousOn
      (((continuousOn_const.add (hent 0 0)).add (hent 1 1)).add (hent 2 2))).div_const 2)
  have hw_ne : ∀ x ∈ s, 4 * (Real.sqrt (1 + F x 0 0 + F x 1 1 + F x 2 2) / 2) ≠ 0 := by
    intro x hx; have := Real.sqrt_pos.mpr (htr x hx); linarith
  exact ⟨hw,
    ((hent 2 1).sub (hent 1 2)).div (continuousOn_const.mul hw) hw_ne,
    ((hent 0 2).sub (hent 2 0)).div (continuousOn_const.mul hw) hw_ne,
    ((hent 1 0).sub (hent 0 1)).div (continuousOn_const.mul hw) hw_ne⟩

lemma so3_homotopy_step_exists (H : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hH_cont : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hH_so3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSO3 (H s t)) :
    ∃ N : ℕ, 0 < N ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t1 ∈ Set.Icc (0 : ℝ) 1, ∀ t2 ∈ Set.Icc (0 : ℝ) 1,
      |t1 - t2| ≤ 1 / (N : ℝ) →
      0 < 1 + ((H s t1).transpose * H s t2) 0 0 +
        ((H s t1).transpose * H s t2) 1 1 + ((H s t1).transpose * H s t2) 2 2 := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hK : IsCompact ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
    hcomp.prod isCompact_Icc
  let g : (ℝ × ℝ) × ℝ → ℝ := fun x =>
    let M := (H x.1.1 x.1.2).transpose * H x.1.1 x.2
    1 + M 0 0 + M 1 1 + M 2 2
  have hg_cont : ContinuousOn g
      ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun x : (ℝ × ℝ) × ℝ => H x.1.1 x.1.2)
        ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
      hH_cont.comp continuousOn_fst (fun x hx => hx.1)
    have h2 : ContinuousOn (fun x : (ℝ × ℝ) × ℝ => H x.1.1 x.2)
        ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
      hH_cont.comp ((continuous_fst.comp continuous_fst).continuousOn.prodMk continuousOn_snd)
        (fun x hx => ⟨hx.1.1, hx.2⟩)
    have he1 : ∀ i j, ContinuousOn (fun x : (ℝ × ℝ) × ℝ => H x.1.1 x.1.2 i j) _ := fun i j =>
      (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn h1)
    have he2 : ∀ i j, ContinuousOn (fun x : (ℝ × ℝ) × ℝ => H x.1.1 x.2 i j) _ := fun i j =>
      (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn h2)
    have hm : ∀ k : Fin 3, ContinuousOn (fun x : (ℝ × ℝ) × ℝ =>
        ((H x.1.1 x.1.2).transpose * H x.1.1 x.2) k k) _ := fun k => by
      have : (fun x : (ℝ × ℝ) × ℝ => ((H x.1.1 x.1.2).transpose * H x.1.1 x.2) k k) =
          fun x => H x.1.1 x.1.2 0 k * H x.1.1 x.2 0 k + H x.1.1 x.1.2 1 k * H x.1.1 x.2 1 k +
            H x.1.1 x.1.2 2 k * H x.1.1 x.2 2 k := by
        funext x; simp [Matrix.mul_apply, Fin.sum_univ_three]
      rw [this]
      exact (((he1 0 k).mul (he2 0 k)).add ((he1 1 k).mul (he2 1 k))).add ((he1 2 k).mul (he2 2 k))
    exact ((continuousOn_const.add (hm 0)).add (hm 1)).add (hm 2)
  have hg_uc := hK.uniformContinuousOn_of_continuous hg_cont
  rw [Metric.uniformContinuousOn_iff] at hg_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hg_uc 1 (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos_r : (0 : ℝ) < N := lt_trans (div_pos one_pos hδ_pos) hN
  have hN_pos : 0 < N := by exact_mod_cast hN_pos_r
  have hstep_lt : (1 : ℝ) / N < δ := by
    rw [div_lt_iff₀ hN_pos_r]; have := (div_lt_iff₀ hδ_pos).mp hN; linarith
  refine ⟨N, hN_pos, fun s hs t1 ht1 t2 ht2 hdist => ?_⟩
  have hdiag_val : g ((s, t1), t1) = 4 := by
    dsimp [g]; rw [(hH_so3 s hs t1 ht1).1]; norm_num
  have hdist_lt : dist ((s, t1), t2) ((s, t1), t1) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt hdist hstep_lt
  have hclose := hδ ((s, t1), t2) ⟨⟨hs, ht1⟩, ht2⟩ ((s, t1), t1) ⟨⟨hs, ht1⟩, ht1⟩ hdist_lt
  rw [Real.dist_eq, hdiag_val] at hclose
  have := (abs_lt.mp hclose).1; dsimp [g] at this; linarith

lemma so3_loop_homotopy_lift_eq
    (H : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hH_cont : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hH_so3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSO3 (H s t))
    (hH_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, H 0 t = H 0 0)
    (hH_per : ∀ s ∈ Set.Icc (0 : ℝ) 1, H s 1 = H s 0)
    (qLoop : ℝ → Quaternion ℝ)
    (hq_cont : ContOnQuat qLoop (Set.Icc 0 1))
    (hq_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, (qLoop t).normSq = 1)
    (hq_mat : ∀ t ∈ Set.Icc (0 : ℝ) 1, quatToSO3 (qLoop t) = H 1 t) :
    qLoop 1 = qLoop 0 := by
  obtain ⟨N, hN_pos_nat, htr_close⟩ := so3_homotopy_step_exists H hH_cont hH_so3
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos_nat
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let lift : ℝ → ℕ → Quaternion ℝ := fun s j =>
    Nat.rec (1 : Quaternion ℝ) (fun m acc =>
      acc * so3ToQuat ((H s ((m : ℝ) / N)).transpose * H s (((m + 1 : ℕ) : ℝ) / N))) j
  have hpt_mem : ∀ j : ℕ, j ≤ N → ((j : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 := fun j hj =>
    ⟨by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hj)⟩
  have hlift_spec : ∀ j : ℕ, j ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (lift s j).normSq = 1 ∧ quatToSO3 (lift s j) = (H s 0).transpose * H s ((j : ℝ) / N) := by
    intro j; induction j with
    | zero =>
      intro _ s hs
      refine ⟨by simp [lift], ?_⟩
      simp [lift, quatToSO3_one, (hH_so3 s hs 0 ⟨le_refl 0, zero_le_one⟩).1]
    | succ m ih =>
      intro hm s hs
      have hm_le : m ≤ N := Nat.le_of_succ_le hm
      obtain ⟨hnorm_m, hmat_m⟩ := ih hm_le s hs
      have h1 := hpt_mem m hm_le; have h2 := hpt_mem (m + 1) hm
      have hso3_step : IsSO3 ((H s ((m : ℝ) / N)).transpose * H s (((m + 1 : ℕ) : ℝ) / N)) :=
        isSO3_mul (isSO3_transpose (hH_so3 s hs _ h1)) (hH_so3 s hs _ h2)
      have htr_step := htr_close s hs _ h1 _ h2 (by
        push_cast; rw [show (m : ℝ) / N - ((m : ℝ) + 1) / N = -(1 / (N : ℝ)) by ring, abs_neg,
          abs_of_pos (one_div_pos.mpr hN_pos)])
      obtain ⟨hsn, _, hsm⟩ := so3ToQuat_spec hso3_step htr_step
      refine ⟨?_, ?_⟩
      · change (lift s m * so3ToQuat _).normSq = 1; rw [map_mul, hnorm_m, hsn, mul_one]
      · change quatToSO3 (lift s m * so3ToQuat _) = _
        rw [quatToSO3_mul, hmat_m, hsm, Matrix.mul_assoc,
          ← Matrix.mul_assoc (H s ((m : ℝ) / N)), isSO3_mul_transpose (hH_so3 s hs _ h1), one_mul]
  have hlift_cont : ∀ j : ℕ, j ≤ N → ContOnQuat (fun s => lift s j) (Set.Icc 0 1) := by
    intro j; induction j with
    | zero => intro _; exact contOnQuat_const 1 _
    | succ m ih =>
      intro hm
      have hm_le : m ≤ N := Nat.le_of_succ_le hm
      have h1 := hpt_mem m hm_le; have h2 := hpt_mem (m + 1) hm
      have hF1 : ContinuousOn (fun s => H s ((m : ℝ) / N)) (Set.Icc 0 1) :=
        hH_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, h1⟩)
      have hF2 : ContinuousOn (fun s => H s (((m + 1 : ℕ) : ℝ) / N)) (Set.Icc 0 1) :=
        hH_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, h2⟩)
      have hF : ContinuousOn (fun s => (H s ((m : ℝ) / N)).transpose *
          H s (((m + 1 : ℕ) : ℝ) / N)) (Set.Icc 0 1) := by
        have hF1t : ContinuousOn (fun s => (H s ((m : ℝ) / N)).transpose) (Set.Icc 0 1) :=
          continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
            (continuous_apply i).comp_continuousOn ((continuous_apply j).comp_continuousOn hF1)
        exact hF1t.mul hF2
      have hstep_cont : ContOnQuat (fun s => so3ToQuat ((H s ((m : ℝ) / N)).transpose *
          H s (((m + 1 : ℕ) : ℝ) / N))) (Set.Icc 0 1) := by
        refine contOnQuat_so3ToQuat hF fun s hs => htr_close s hs _ h1 _ h2 ?_
        push_cast; rw [show (m : ℝ) / N - ((m : ℝ) + 1) / N = -(1 / (N : ℝ)) by ring, abs_neg,
          abs_of_pos (one_div_pos.mpr hN_pos)]
      exact contOnQuat_mul (ih hm_le) hstep_cont
  have hlift_zero : ∀ j : ℕ, j ≤ N → lift 0 j = 1 := by
    intro j; induction j with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hm_le : m ≤ N := Nat.le_of_succ_le hm
      change lift 0 m * so3ToQuat ((H 0 ((m : ℝ) / N)).transpose *
        H 0 (((m + 1 : ℕ) : ℝ) / N)) = 1
      rw [ih hm_le, one_mul, hH_zero _ (hpt_mem m hm_le), hH_zero _ (hpt_mem (m + 1) hm),
        (hH_so3 0 ⟨le_refl 0, zero_le_one⟩ 0 ⟨le_refl 0, zero_le_one⟩).1, so3ToQuat_one]
  have hlift_N_pm : ∀ s ∈ Set.Icc (0 : ℝ) 1, lift s N = 1 ∨ lift s N = -1 := by
    intro s hs
    obtain ⟨hn, hm⟩ := hlift_spec N le_rfl s hs
    rw [div_self hN_ne, hH_per s hs, (hH_so3 s hs 0 ⟨le_refl 0, zero_le_one⟩).1] at hm
    exact (quatToSO3_eq_one_iff _ hn).mp hm
  have hlift_one_N : lift 1 N = 1 := by
    rcases hlift_N_pm 1 ⟨zero_le_one, le_refl 1⟩ with h | h
    · exact h
    · exfalso
      have hre_cont : ContinuousOn (fun s => (lift s N).re) (Set.Icc 0 1) := (hlift_cont N le_rfl).1
      have h0 : (lift 0 N).re = 1 := by rw [hlift_zero N le_rfl]; rfl
      have h1 : (lift 1 N).re = -1 := by rw [h]; rfl
      have hmem : (0 : ℝ) ∈ Set.Icc ((lift 1 N).re) ((lift 0 N).re) := by
        rw [h0, h1]; constructor <;> norm_num
      obtain ⟨s0, hs0, hs0_eq⟩ := intermediate_value_Icc' zero_le_one hre_cont hmem
      dsimp only at hs0_eq
      rcases hlift_N_pm s0 hs0 with hs1 | hs1
      · rw [hs1] at hs0_eq; norm_num at hs0_eq
      · rw [hs1] at hs0_eq; norm_num at hs0_eq
  let c : ℝ → Quaternion ℝ := fun t => star (qLoop 0) * qLoop t
  have hc_cont : ContOnQuat c (Set.Icc 0 1) := contOnQuat_mul (contOnQuat_const _ _) hq_cont
  have hc_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, (c t).normSq = 1 := fun t ht => by
    dsimp [c]; rw [map_mul, Quaternion.normSq_star, hq_norm 0 ⟨le_refl 0, zero_le_one⟩,
      hq_norm t ht, mul_one]
  have hc_mat : ∀ t ∈ Set.Icc (0 : ℝ) 1, quatToSO3 (c t) = (H 1 0).transpose * H 1 t :=
    fun t ht => by
      dsimp [c]; rw [quatToSO3_mul, quatToSO3_star,
        hq_mat 0 ⟨le_refl 0, zero_le_one⟩, hq_mat t ht]
  have hc_eq : ∀ j : ℕ, j ≤ N → c ((j : ℝ) / N) = lift 1 j := by
    intro j; induction j with
    | zero =>
      intro _; dsimp [c, lift]; rw [Nat.cast_zero, zero_div]
      exact quat_star_mul_of_normSq _ (hq_norm 0 ⟨le_refl 0, zero_le_one⟩)
    | succ m ih =>
      intro hm
      have hm_le : m ≤ N := Nat.le_of_succ_le hm
      have h1 := hpt_mem m hm_le; have h2 := hpt_mem (m + 1) hm
      set t1 := (m : ℝ) / N; set t2 := ((m + 1 : ℕ) : ℝ) / N
      have ht12 : t1 ≤ t2 := by dsimp [t1, t2]; gcongr; exact Nat.le_succ m
      let d : ℝ → Quaternion ℝ := fun t => star (c t1) * c t
      have hd_cont : ContOnQuat d (Set.Icc t1 t2) :=
        contOnQuat_mul (contOnQuat_const _ _)
          (contOnQuat_mono hc_cont (Set.Icc_subset_Icc h1.1 h2.2))
      have hd_re_pos : 0 < (d t2).re := by
        by_contra hle; push Not at hle
        have h0 : (d t1).re = 1 := by
          dsimp [d]; rw [quat_star_mul_of_normSq _ (hc_norm t1 h1)]; rfl
        have hmem : (0 : ℝ) ∈ Set.Icc ((d t2).re) ((d t1).re) := ⟨hle, by linarith⟩
        obtain ⟨t0, ht0, ht0_re⟩ := intermediate_value_Icc' ht12 hd_cont.1 hmem
        dsimp only at ht0_re
        have ht0_mem : t0 ∈ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc h1.1 h2.2 ht0
        have hd_norm : (d t0).normSq = 1 := by
          dsimp [d];
            rw [map_mul, Quaternion.normSq_star, hc_norm t1 h1, hc_norm t0 ht0_mem, mul_one]
        have hd_mat : quatToSO3 (d t0) = (H 1 t1).transpose * H 1 t0 := by
          dsimp [d]
          rw [quatToSO3_mul, quatToSO3_star, hc_mat t1 h1, hc_mat t0 ht0_mem,
            Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
            ← Matrix.mul_assoc (H 1 0), isSO3_mul_transpose
              (hH_so3 1 ⟨zero_le_one, le_refl 1⟩ 0 ⟨le_refl 0, zero_le_one⟩), one_mul]
        have hdist : |t1 - t0| ≤ 1 / (N : ℝ) := by
          rw [abs_le]
          have : t2 - t1 = 1 / (N : ℝ) := by dsimp [t1, t2]; push_cast; ring
          constructor <;> linarith [ht0.1, ht0.2]
        have htr0 := htr_close 1 ⟨zero_le_one, le_refl 1⟩ t1 h1 t0 ht0_mem hdist
        rw [← hd_mat] at htr0
        exact quat_re_ne_zero_of_tr_pos hd_norm htr0 ht0_re
      have hd_mat2 : quatToSO3 (d t2) = (H 1 t1).transpose * H 1 t2 := by
        dsimp [d]
        rw [quatToSO3_mul, quatToSO3_star, hc_mat t1 h1, hc_mat t2 h2,
          Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
          ← Matrix.mul_assoc (H 1 0), isSO3_mul_transpose
            (hH_so3 1 ⟨zero_le_one, le_refl 1⟩ 0 ⟨le_refl 0, zero_le_one⟩), one_mul]
      have hd_norm2 : (d t2).normSq = 1 := by
        dsimp [d]; rw [map_mul, Quaternion.normSq_star, hc_norm t1 h1, hc_norm t2 h2, mul_one]
      have hso3_step : IsSO3 ((H 1 t1).transpose * H 1 t2) :=
        isSO3_mul (isSO3_transpose (hH_so3 1 ⟨zero_le_one, le_refl 1⟩ t1 h1))
          (hH_so3 1 ⟨zero_le_one, le_refl 1⟩ t2 h2)
      have htr2 := htr_close 1 ⟨zero_le_one, le_refl 1⟩ t1 h1 t2 h2 (by
        dsimp [t1, t2]; push_cast
        rw [show (m : ℝ) / N - ((m : ℝ) + 1) / N = -(1 / (N : ℝ)) by ring, abs_neg,
          abs_of_pos (one_div_pos.mpr hN_pos)])
      have hd_eq : d t2 = so3ToQuat ((H 1 t1).transpose * H 1 t2) :=
        so3ToQuat_eq_of_re_pos hso3_step htr2 hd_norm2 hd_re_pos hd_mat2
      change c t2 = lift 1 m * so3ToQuat ((H 1 t1).transpose * H 1 t2)
      rw [← ih hm_le, ← hd_eq]
      dsimp [d]; rw [← mul_assoc, quat_mul_star_of_normSq _ (hc_norm t1 h1), one_mul]
  have hfinal := hc_eq N le_rfl
  rw [div_self hN_ne, hlift_one_N] at hfinal
  calc qLoop 1 = (qLoop 0 * star (qLoop 0)) * qLoop 1 := by
        rw [quat_mul_star_of_normSq _ (hq_norm 0 ⟨le_refl 0, zero_le_one⟩), one_mul]
    _ = qLoop 0 * c 1 := by rw [mul_assoc]
    _ = qLoop 0 := by rw [hfinal, mul_one]

/-! ### Gram–Schmidt `SO(3)` frame from two linearly independent vectors in `ℝ³` -/

noncomputable def crossE3 (u v : E3) : E3 :=
  mkE3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0)

noncomputable def frameOfCols (u1 u2 u3 : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => match j with | 0 => u1 i | 1 => u2 i | 2 => u3 i

noncomputable def gsFrame (v1 v2 : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let u1 := (‖v1‖⁻¹) • v1
  let w2 := v2 - (inner ℝ v2 u1) • u1
  let u2 := (‖w2‖⁻¹) • w2
  let u3 := crossE3 u1 u2
  frameOfCols u1 u2 u3

lemma frameOfCols_isSO3 {a1 a2 : E3} (h1 : a1 0 ^ 2 + a1 1 ^ 2 + a1 2 ^ 2 = 1)
    (h2 : a2 0 ^ 2 + a2 1 ^ 2 + a2 2 ^ 2 = 1)
    (h12 : a1 0 * a2 0 + a1 1 * a2 1 + a1 2 * a2 2 = 0) :
    IsSO3 (frameOfCols a1 a2 (crossE3 a1 a2)) := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      · simp [frameOfCols, crossE3, Matrix.mul_apply, Fin.sum_univ_three]
        try linear_combination h1
        try linear_combination h2
        try linear_combination h12
        try linear_combination (a2 0 ^ 2 + a2 1 ^ 2 + a2 2 ^ 2) * h1 + h2 -
          (a1 0 * a2 0 + a1 1 * a2 1 + a1 2 * a2 2) * h12
        try ring
  · simp [frameOfCols, crossE3, Matrix.det_fin_three]
    linear_combination (a2 0 ^ 2 + a2 1 ^ 2 + a2 2 ^ 2) * h1 + h2 -
      (a1 0 * a2 0 + a1 1 * a2 1 + a1 2 * a2 2) * h12

lemma gsFrame_isSO3 {v1 v2 : E3} (hv1 : v1 ≠ 0)
    (hw2 : v2 - (inner ℝ v2 ((‖v1‖⁻¹) • v1)) • ((‖v1‖⁻¹) • v1) ≠ 0) :
    IsSO3 (gsFrame v1 v2) := by
  set u1 := (‖v1‖⁻¹) • v1
  set w2 := v2 - (inner ℝ v2 u1) • u1
  set u2 := (‖w2‖⁻¹) • w2
  have hu1_norm : ‖u1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv1)]
  have hu2_norm : ‖u2‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw2)]
  have hu1_sq : u1 0 ^ 2 + u1 1 ^ 2 + u1 2 ^ 2 = 1 := by rw [← norm_sq_E3, hu1_norm, one_pow]
  have hu2_sq : u2 0 ^ 2 + u2 1 ^ 2 + u2 2 ^ 2 = 1 := by rw [← norm_sq_E3, hu2_norm, one_pow]
  have hu12 : u1 0 * u2 0 + u1 1 * u2 1 + u1 2 * u2 2 = 0 := by
    have h0 : inner ℝ u1 w2 = 0 := by
      dsimp [w2]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu1_norm, one_pow,
        mul_one, real_inner_comm, sub_self]
    have h1 : inner ℝ u1 u2 = 0 := by dsimp [u2]; rw [inner_smul_right, h0, mul_zero]
    rw [inner_E3] at h1; exact h1
  exact frameOfCols_isSO3 hu1_sq hu2_sq hu12

lemma continuousOn_gsFrame {α : Type*} [TopologicalSpace α] {s : Set α}
    {v1 v2 : α → E3} (hv1_c : ContinuousOn v1 s) (hv2_c : ContinuousOn v2 s)
    (hv1_ne : ∀ x ∈ s, v1 x ≠ 0)
    (hw2_ne : ∀ x ∈ s, v2 x - (inner ℝ (v2 x) ((‖v1 x‖⁻¹) • v1 x)) • ((‖v1 x‖⁻¹) • v1 x) ≠ 0) :
    ContinuousOn (fun x => gsFrame (v1 x) (v2 x)) s := by
  have hu1 : ContinuousOn (fun x => (‖v1 x‖⁻¹) • v1 x) s :=
    (hv1_c.norm.inv₀ fun x hx => norm_ne_zero_iff.mpr (hv1_ne x hx)).smul hv1_c
  have hinn : ContinuousOn (fun x => inner ℝ (v2 x) ((‖v1 x‖⁻¹) • v1 x)) s := hv2_c.inner hu1
  have hw2 : ContinuousOn (fun x => v2 x - (inner ℝ (v2 x) ((‖v1 x‖⁻¹) • v1 x)) •
      ((‖v1 x‖⁻¹) • v1 x)) s := hv2_c.sub (hinn.smul hu1)
  have hu2 : ContinuousOn (fun x =>
      let u1 := (‖v1 x‖⁻¹) • v1 x
      let w2 := v2 x - (inner ℝ (v2 x) u1) • u1
      (‖w2‖⁻¹) • w2) s :=
    (hw2.norm.inv₀ fun x hx => norm_ne_zero_iff.mpr (hw2_ne x hx)).smul hw2
  have hcoord : ∀ (f : α → E3), ContinuousOn f s → ∀ i : Fin 3, ContinuousOn (fun x => f x i) s :=
    fun f hf i => (contDiff_coord_E3 i).continuous.comp_continuousOn hf
  have hu3 : ContinuousOn (fun x => crossE3 ((‖v1 x‖⁻¹) • v1 x)
      ((‖v2 x - (inner ℝ (v2 x) ((‖v1 x‖⁻¹) • v1 x)) • ((‖v1 x‖⁻¹) • v1 x)‖⁻¹) •
       (v2 x - (inner ℝ (v2 x) ((‖v1 x‖⁻¹) • v1 x)) • ((‖v1 x‖⁻¹) • v1 x)))) s := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn ?_
    refine continuousOn_pi.mpr fun i => ?_
    fin_cases i
    · exact ((hcoord _ hu1 1).mul (hcoord _ hu2 2)).sub ((hcoord _ hu1 2).mul (hcoord _ hu2 1))
    · exact ((hcoord _ hu1 2).mul (hcoord _ hu2 0)).sub ((hcoord _ hu1 0).mul (hcoord _ hu2 2))
    · exact ((hcoord _ hu1 0).mul (hcoord _ hu2 1)).sub ((hcoord _ hu1 1).mul (hcoord _ hu2 0))
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  fin_cases j
  · exact hcoord _ hu1 i
  · exact hcoord _ hu2 i
  · exact hcoord _ hu3 i

lemma smul_norm_inv_smul_pos {v : E3} {c : ℝ} (hc : 0 < c) :
    (‖c • v‖⁻¹) • (c • v) = (‖v‖⁻¹) • v := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv, smul_smul]
  congr 1; field_simp [hc.ne']

lemma gsFrame_smul_pos {v1 v2 : E3} {c : ℝ} (hc : 0 < c) :
    gsFrame (c • v1) (c • v2) = gsFrame v1 v2 := by
  dsimp [gsFrame]
  rw [smul_norm_inv_smul_pos hc]
  have hw2 : c • v2 - inner ℝ (c • v2) (‖v1‖⁻¹ • v1) • (‖v1‖⁻¹ • v1) =
      c • (v2 - inner ℝ v2 (‖v1‖⁻¹ • v1) • (‖v1‖⁻¹ • v1)) := by
    rw [inner_smul_left, RCLike.conj_to_real, smul_sub, smul_smul, smul_smul, smul_smul, mul_assoc]
  rw [hw2, smul_norm_inv_smul_pos hc]

lemma norm_crossE3_le (u v : E3) : ‖crossE3 u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖crossE3 u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, norm_sq_E3, norm_sq_E3, norm_sq_E3]; simp [crossE3]
    nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1 + u 2 * v 2)]
  nlinarith [norm_nonneg (crossE3 u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

lemma unit_sub_eq {w u : E3} (hw : 0 < ‖w‖) :
    ‖w‖⁻¹ • w - u = ‖w‖⁻¹ • ((w - u) + (1 - ‖w‖) • u) := by
  rw [smul_add, smul_sub, smul_smul, mul_sub, mul_one, inv_mul_cancel₀ hw.ne', sub_smul, one_smul]
  abel

lemma gsFrame_tr_pos_of_close {u1 u2 v1 v2 : E3}
    (hu1 : ‖u1‖ = 1) (hu2 : ‖u2‖ = 1) (hu12 : inner ℝ u1 u2 = 0)
    (h1 : ‖v1 - u1‖ ≤ 1 / 16) (h2 : ‖v2 - u2‖ ≤ 1 / 16) :
    0 < 1 + ((gsFrame v1 v2).transpose * frameOfCols u1 u2 (crossE3 u1 u2)) 0 0 +
      ((gsFrame v1 v2).transpose * frameOfCols u1 u2 (crossE3 u1 u2)) 1 1 +
      ((gsFrame v1 v2).transpose * frameOfCols u1 u2 (crossE3 u1 u2)) 2 2 := by
  set a1 := (‖v1‖⁻¹) • v1
  set w2 := v2 - (inner ℝ v2 a1) • a1
  set a2 := (‖w2‖⁻¹) • w2
  have hv1_lb : 15 / 16 ≤ ‖v1‖ := by
    have := norm_sub_norm_le u1 v1; rw [norm_sub_rev u1 v1] at this; linarith
  have hv1_pos : 0 < ‖v1‖ := by linarith
  have ha1_norm : ‖a1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv1_pos), inv_mul_cancel₀ hv1_pos.ne']
  have ha1_close : ‖a1 - u1‖ ≤ 2 / 15 := by
    rw [show a1 - u1 = ‖v1‖⁻¹ • ((v1 - u1) + (1 - ‖v1‖) • u1) from unit_sub_eq hv1_pos]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv1_pos)]
    have hsub : |1 - ‖v1‖| ≤ 1 / 16 := by
      rw [abs_le]
      have hup : ‖v1‖ ≤ 17 / 16 := by have := norm_sub_norm_le v1 u1; linarith
      constructor <;> linarith
    have htri : ‖(v1 - u1) + (1 - ‖v1‖) • u1‖ ≤ 1 / 8 := by
      calc ‖(v1 - u1) + (1 - ‖v1‖) • u1‖ ≤ ‖v1 - u1‖ + ‖(1 - ‖v1‖) • u1‖ := norm_add_le _ _
        _ = ‖v1 - u1‖ + |1 - ‖v1‖| * ‖u1‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 / 8 := by rw [hu1, mul_one]; linarith
    have hinv : ‖v1‖⁻¹ ≤ 16 / 15 := by rw [inv_le_comm₀ hv1_pos (by norm_num)]; linarith
    calc ‖v1‖⁻¹ * ‖(v1 - u1) + (1 - ‖v1‖) • u1‖ ≤ ‖v1‖⁻¹ * (1 / 8) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hv1_pos.le)
      _ ≤ (16 / 15) * (1 / 8) := by nlinarith
      _ = 2 / 15 := by norm_num
  have hinn_le : |inner ℝ v2 a1| ≤ 1 / 4 := by
    have hu21 : inner ℝ u2 u1 = 0 := by rw [real_inner_comm, hu12]
    have heq : inner ℝ v2 a1 = inner ℝ (v2 - u2) a1 + inner ℝ u2 (a1 - u1) := by
      rw [inner_sub_left, inner_sub_right, hu21]; ring
    rw [heq]
    have hA : |inner ℝ (v2 - u2) a1| ≤ ‖v2 - u2‖ * ‖a1‖ := abs_real_inner_le_norm _ _
    have hB : |inner ℝ u2 (a1 - u1)| ≤ ‖u2‖ * ‖a1 - u1‖ := abs_real_inner_le_norm _ _
    rw [ha1_norm, mul_one] at hA; rw [hu2, one_mul] at hB
    calc |inner ℝ (v2 - u2) a1 + inner ℝ u2 (a1 - u1)|
        ≤ |inner ℝ (v2 - u2) a1| + |inner ℝ u2 (a1 - u1)| := abs_add_le _ _
      _ ≤ 1 / 16 + 2 / 15 := by linarith
      _ ≤ 1 / 4 := by norm_num
  have hw2_close : ‖w2 - u2‖ ≤ 5 / 16 := by
    have hrew : w2 - u2 = (v2 - u2) - (inner ℝ v2 a1) • a1 := by dsimp [w2]; abel
    rw [hrew]
    calc ‖(v2 - u2) - (inner ℝ v2 a1) • a1‖
        ≤ ‖v2 - u2‖ + ‖(inner ℝ v2 a1) • a1‖ := norm_sub_le _ _
      _ = ‖v2 - u2‖ + |inner ℝ v2 a1| * ‖a1‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 / 16 + 1 / 4 := by rw [ha1_norm, mul_one]; linarith
      _ = 5 / 16 := by norm_num
  have hw2_lb : 11 / 16 ≤ ‖w2‖ := by
    have hsub : ‖u2‖ - ‖w2‖ ≤ ‖w2 - u2‖ := by
      have := norm_sub_norm_le u2 w2; rw [norm_sub_rev u2 w2] at this; exact this
    linarith
  have hw2_pos : 0 < ‖w2‖ := by linarith
  have ha2_norm : ‖a2‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw2_pos), inv_mul_cancel₀ hw2_pos.ne']
  have ha2_close : ‖a2 - u2‖ ≤ 10 / 11 := by
    rw [show a2 - u2 = ‖w2‖⁻¹ • ((w2 - u2) + (1 - ‖w2‖) • u2) from unit_sub_eq hw2_pos]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw2_pos)]
    have hsub : |1 - ‖w2‖| ≤ 5 / 16 := by
      rw [abs_le]
      have hup : ‖w2‖ ≤ 21 / 16 := by have := norm_sub_norm_le w2 u2; linarith
      constructor <;> linarith
    have htri : ‖(w2 - u2) + (1 - ‖w2‖) • u2‖ ≤ 5 / 8 := by
      calc ‖(w2 - u2) + (1 - ‖w2‖) • u2‖ ≤ ‖w2 - u2‖ + ‖(1 - ‖w2‖) • u2‖ := norm_add_le _ _
        _ = ‖w2 - u2‖ + |1 - ‖w2‖| * ‖u2‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 5 / 8 := by rw [hu2, mul_one]; linarith
    have hinv : ‖w2‖⁻¹ ≤ 16 / 11 := by rw [inv_le_comm₀ hw2_pos (by norm_num)]; linarith
    calc ‖w2‖⁻¹ * ‖(w2 - u2) + (1 - ‖w2‖) • u2‖ ≤ ‖w2‖⁻¹ * (5 / 8) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hw2_pos.le)
      _ ≤ (16 / 11) * (5 / 8) := by nlinarith
      _ = 10 / 11 := by norm_num
  have htr_eq : ((gsFrame v1 v2).transpose * frameOfCols u1 u2 (crossE3 u1 u2)) 0 0 +
      ((gsFrame v1 v2).transpose * frameOfCols u1 u2 (crossE3 u1 u2)) 1 1 +
      ((gsFrame v1 v2).transpose * frameOfCols u1 u2 (crossE3 u1 u2)) 2 2 =
      inner ℝ a1 u1 + inner ℝ a2 u2 + inner ℝ (crossE3 a1 a2) (crossE3 u1 u2) := by
    simp [gsFrame, frameOfCols, Matrix.mul_apply, Fin.sum_univ_three, inner_E3, a1, a2, w2]
  have hd1 : 1 - 2 / 15 ≤ inner ℝ a1 u1 := by
    have : 1 - inner ℝ a1 u1 = inner ℝ (u1 - a1) u1 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hu1, one_pow]
    have hle := abs_real_inner_le_norm (u1 - a1) u1
    rw [hu1, mul_one, norm_sub_rev] at hle; linarith [(abs_le.mp hle).2]
  have hd2 : 1 - 10 / 11 ≤ inner ℝ a2 u2 := by
    have : 1 - inner ℝ a2 u2 = inner ℝ (u2 - a2) u2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hu2, one_pow]
    have hle := abs_real_inner_le_norm (u2 - a2) u2
    rw [hu2, mul_one, norm_sub_rev] at hle; linarith [(abs_le.mp hle).2]
  have hd3 : -1 ≤ inner ℝ (crossE3 a1 a2) (crossE3 u1 u2) := by
    have hle := abs_real_inner_le_norm (crossE3 a1 a2) (crossE3 u1 u2)
    have hca : ‖crossE3 a1 a2‖ ≤ 1 := by
      calc ‖crossE3 a1 a2‖ ≤ ‖a1‖ * ‖a2‖ := norm_crossE3_le _ _
        _ = 1 := by rw [ha1_norm, ha2_norm, mul_one]
    have hcu : ‖crossE3 u1 u2‖ ≤ 1 := by
      calc ‖crossE3 u1 u2‖ ≤ ‖u1‖ * ‖u2‖ := norm_crossE3_le _ _
        _ = 1 := by rw [hu1, hu2, mul_one]
    have hprod : ‖crossE3 a1 a2‖ * ‖crossE3 u1 u2‖ ≤ 1 := by
      nlinarith [norm_nonneg (crossE3 a1 a2), norm_nonneg (crossE3 u1 u2)]
    linarith [(abs_le.mp hle).1]
  linarith

/-! ### Derivative of `complexPow3` and Part 2 Main Theorem -/

noncomputable def e2ToC : E2 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 0) +
    (Complex.I • Complex.ofRealCLM).comp (EuclideanSpace.proj (𝕜 := ℝ) 1)

noncomputable def cToE3 : ℂ →L[ℝ] E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => match i with
      | 0 => Complex.reCLM
      | 1 => Complex.imCLM
      | 2 => 0)

lemma e2ToC_apply (w : E2) : e2ToC w = ⟨w 0, w 1⟩ := by
  apply Complex.ext <;> simp [e2ToC]

lemma complexPow3_eq (k : ℕ) (w : E2) : complexPow3 k w = cToE3 ((e2ToC w) ^ k) := by
  ext i; fin_cases i <;> simp [complexPow3, cToE3, e2ToC_apply]

lemma complexPow3_contDiff (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (complexPow3 k) := by
  have heq : complexPow3 k = fun w => cToE3 ((e2ToC w) ^ k) := funext (complexPow3_eq k)
  rw [heq]; exact cToE3.contDiff.comp ((e2ToC.contDiff).pow k)

lemma complexPow3_hasFDerivAt (k : ℕ) (w : E2) :
    HasFDerivAt (complexPow3 k)
      (cToE3.comp ((((k : ℂ) * (e2ToC w) ^ (k - 1)) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
        |>.comp e2ToC)) w := by
  have heq : complexPow3 k = fun u => cToE3 ((e2ToC u) ^ k) := funext (complexPow3_eq k)
  rw [heq]
  have hpow : HasDerivAt (fun z : ℂ => z ^ k) ((k : ℂ) * (e2ToC w) ^ (k - 1)) (e2ToC w) :=
    hasDerivAt_pow k (e2ToC w)
  have hfpow : HasFDerivAt (fun z : ℂ => z ^ k)
      ((((k : ℂ) * (e2ToC w) ^ (k - 1)) •
        ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) (e2ToC w) := by
    have heq_clm :
        (ContinuousLinearMap.toSpanSingleton ℂ ((k : ℂ) * (e2ToC w) ^ (k - 1))).restrictScalars ℝ =
        (((k : ℂ) * (e2ToC w) ^ (k - 1)) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ := by
      ext z; simp [mul_comm]
    rw [← heq_clm]
    exact hpow.hasFDerivAt.restrictScalars ℝ
  exact cToE3.hasFDerivAt.comp w (hfpow.comp w e2ToC.hasFDerivAt)

lemma complexPow3_fderiv_e20_e21 (k : ℕ) (w : E2) :
    fderiv ℝ (complexPow3 k) w e20 =
      mkE3 ((k : ℝ) * (((⟨w 0, w 1⟩ : ℂ) ^ (k - 1)).re))
           ((k : ℝ) * (((⟨w 0, w 1⟩ : ℂ) ^ (k - 1)).im)) 0 ∧
    fderiv ℝ (complexPow3 k) w e21 =
      mkE3 (-((k : ℝ) * (((⟨w 0, w 1⟩ : ℂ) ^ (k - 1)).im)))
           ((k : ℝ) * (((⟨w 0, w 1⟩ : ℂ) ^ (k - 1)).re)) 0 := by
  rw [(complexPow3_hasFDerivAt k w).fderiv]
  constructor
  · ext i; fin_cases i <;>
      simp [cToE3, e2ToC_apply, e20, mkE2, mkE3, Complex.mul_re, Complex.mul_im]
  · ext i; fin_cases i <;>
      simp [cToE3, e2ToC_apply, e21, mkE2, mkE3, Complex.mul_re, Complex.mul_im]

lemma continuousOn_quatToSO3 {α : Type*} [TopologicalSpace α] {s : Set α}
    {q : α → Quaternion ℝ} (h : ContOnQuat q s) :
    ContinuousOn (fun x => quatToSO3 (q x)) s := by
  obtain ⟨hre, hi, hj, hk_c⟩ := h
  refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
  fin_cases a <;> fin_cases b <;> dsimp only [quatToSO3]
  · exact (((hre.pow 2).add (hi.pow 2)).sub (hj.pow 2)).sub (hk_c.pow 2)
  · exact continuousOn_const.mul ((hi.mul hj).sub (hre.mul hk_c))
  · exact continuousOn_const.mul ((hi.mul hk_c).add (hre.mul hj))
  · exact continuousOn_const.mul ((hi.mul hj).add (hre.mul hk_c))
  · exact (((hre.pow 2).sub (hi.pow 2)).add (hj.pow 2)).sub (hk_c.pow 2)
  · exact continuousOn_const.mul ((hj.mul hk_c).sub (hre.mul hi))
  · exact continuousOn_const.mul ((hi.mul hk_c).sub (hre.mul hj))
  · exact continuousOn_const.mul ((hj.mul hk_c).add (hre.mul hi))
  · exact (((hre.pow 2).sub (hi.pow 2)).sub (hj.pow 2)).add (hk_c.pow 2)

lemma quatToSO3_rotZ (θ : ℝ) :
    quatToSO3 (⟨Real.cos θ, 0, 0, Real.sin θ⟩ : Quaternion ℝ) =
      frameOfCols (mkE3 (Real.cos (2 * θ)) (Real.sin (2 * θ)) 0)
                  (mkE3 (-Real.sin (2 * θ)) (Real.cos (2 * θ)) 0)
                  (crossE3 (mkE3 (Real.cos (2 * θ)) (Real.sin (2 * θ)) 0)
                           (mkE3 (-Real.sin (2 * θ)) (Real.cos (2 * θ)) 0)) := by
  have hsc := Real.cos_sq_add_sin_sq θ
  have hsc2 := Real.cos_sq_add_sin_sq (2 * θ)
  ext a b; fin_cases a <;> fin_cases b <;>
    · simp [quatToSO3, frameOfCols, crossE3, Real.cos_two_mul, Real.sin_two_mul]
      try nlinarith [hsc, hsc2]

lemma rotZVec_orthonormal (α : ℝ) :
    ‖mkE3 (Real.cos α) (Real.sin α) 0‖ = 1 ∧
    ‖mkE3 (-Real.sin α) (Real.cos α) 0‖ = 1 ∧
    inner ℝ (mkE3 (Real.cos α) (Real.sin α) 0) (mkE3 (-Real.sin α) (Real.cos α) 0) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hsq : ‖mkE3 (Real.cos α) (Real.sin α) 0‖ ^ 2 = 1 := by
      rw [norm_sq_E3]; simp [Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (mkE3 (Real.cos α) (Real.sin α) 0)]
  · have hsq : ‖mkE3 (-Real.sin α) (Real.cos α) 0‖ ^ 2 = 1 := by
      rw [norm_sq_E3]; simp [Real.sin_sq_add_cos_sq]
    nlinarith [norm_nonneg (mkE3 (-Real.sin α) (Real.cos α) 0)]
  · rw [inner_E3]; simp; ring

lemma complex_polar_pow (r φ : ℝ) (m : ℕ) :
    (⟨r * Real.cos φ, r * Real.sin φ⟩ : ℂ) ^ m =
      ⟨r ^ m * Real.cos ((m : ℝ) * φ), r ^ m * Real.sin ((m : ℝ) * φ)⟩ := by
  induction m with
  | zero => apply Complex.ext <;> simp
  | succ m ih =>
    rw [pow_succ, ih]
    apply Complex.ext <;>
      · simp only [Complex.mul_re, Complex.mul_im, Nat.cast_succ, add_mul, one_mul,
          Real.cos_add, Real.sin_add, pow_succ]
        ring

lemma part2_so3_loop_contra {k : ℕ} (hk : 2 ≤ k) (heven : Even k)
    (H : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hH_cont : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hH_so3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSO3 (H s t))
    (hH_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, H 0 t = H 0 0)
    (hH_per : ∀ s ∈ Set.Icc (0 : ℝ) 1, H s 1 = H s 0)
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < 1 + ((H 1 t).transpose *
        quatToSO3 (⟨Real.cos (((k - 1 : ℕ) : ℝ) * Real.pi * t), 0, 0,
          Real.sin (((k - 1 : ℕ) : ℝ) * Real.pi * t)⟩ : Quaternion ℝ)) 0 0 +
      ((H 1 t).transpose *
        quatToSO3 (⟨Real.cos (((k - 1 : ℕ) : ℝ) * Real.pi * t), 0, 0,
          Real.sin (((k - 1 : ℕ) : ℝ) * Real.pi * t)⟩ : Quaternion ℝ)) 1 1 +
      ((H 1 t).transpose *
        quatToSO3 (⟨Real.cos (((k - 1 : ℕ) : ℝ) * Real.pi * t), 0, 0,
          Real.sin (((k - 1 : ℕ) : ℝ) * Real.pi * t)⟩ : Quaternion ℝ)) 2 2) :
    False := by
  let qModel : ℝ → Quaternion ℝ := fun t =>
    ⟨Real.cos (((k - 1 : ℕ) : ℝ) * Real.pi * t), 0, 0,
     Real.sin (((k - 1 : ℕ) : ℝ) * Real.pi * t)⟩
  have hqModel_cont : ContOnQuat qModel (Set.Icc 0 1) :=
    ⟨(Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn,
     continuousOn_const, continuousOn_const,
     (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn⟩
  have hqModel_norm : ∀ t : ℝ, (qModel t).normSq = 1 := fun t => by
    rw [quat_normSq_eq]; dsimp [qModel]
    linarith [Real.cos_sq_add_sin_sq (((k - 1 : ℕ) : ℝ) * Real.pi * t)]
  let qDiff : ℝ → Quaternion ℝ := fun t => so3ToQuat ((H 1 t).transpose * quatToSO3 (qModel t))
  let qLoop : ℝ → Quaternion ℝ := fun t => qModel t * star (qDiff t)
  have hH1_cont : ContinuousOn (fun t => H 1 t) (Set.Icc 0 1) :=
    hH_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun t ht => ⟨⟨zero_le_one, le_refl 1⟩, ht⟩)
  have hqDiff_cont : ContOnQuat qDiff (Set.Icc 0 1) := by
    have hH1t : ContinuousOn (fun t => (H 1 t).transpose) (Set.Icc 0 1) :=
      continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b =>
        (continuous_apply a).comp_continuousOn ((continuous_apply b).comp_continuousOn hH1_cont)
    exact contOnQuat_so3ToQuat (hH1t.mul (continuousOn_quatToSO3 hqModel_cont)) hclose
  have hqLoop_cont : ContOnQuat qLoop (Set.Icc 0 1) :=
    contOnQuat_mul hqModel_cont (contOnQuat_star hqDiff_cont)
  have hqDiff_spec : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (qDiff t).normSq = 1 ∧ quatToSO3 (qDiff t) = (H 1 t).transpose * quatToSO3 (qModel t) := by
    intro t ht
    have hqm_so3 : IsSO3 (quatToSO3 (qModel t)) := by
      rw [quatToSO3_rotZ]
      obtain ⟨h1, h2, h3⟩ := rotZVec_orthonormal (2 * (((k - 1 : ℕ) : ℝ) * Real.pi * t))
      exact frameOfCols_isSO3 (by rw [← norm_sq_E3, h1, one_pow])
        (by rw [← norm_sq_E3, h2, one_pow]) (by rw [← inner_E3]; exact h3)
    obtain ⟨hn, _, hm⟩ := so3ToQuat_spec
      (isSO3_mul (isSO3_transpose (hH_so3 1 ⟨zero_le_one, le_refl 1⟩ t ht)) hqm_so3) (hclose t ht)
    exact ⟨hn, hm⟩
  have hqLoop_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, (qLoop t).normSq = 1 := fun t ht => by
    dsimp [qLoop];
      rw [map_mul, Quaternion.normSq_star, hqModel_norm t, (hqDiff_spec t ht).1, mul_one]
  have hqLoop_mat : ∀ t ∈ Set.Icc (0 : ℝ) 1, quatToSO3 (qLoop t) = H 1 t := fun t ht => by
    dsimp [qLoop]
    rw [quatToSO3_mul, quatToSO3_star, (hqDiff_spec t ht).2, Matrix.transpose_mul,
      Matrix.transpose_transpose, ← Matrix.mul_assoc]
    have hqm_orth : quatToSO3 (qModel t) * (quatToSO3 (qModel t)).transpose = 1 := by
      rw [← quatToSO3_star, ← quatToSO3_mul, quat_mul_star_of_normSq _ (hqModel_norm t),
        quatToSO3_one]
    rw [hqm_orth, one_mul]
  have hloop_eq : qLoop 1 = qLoop 0 :=
    so3_loop_homotopy_lift_eq H hH_cont hH_so3 hH_zero hH_per qLoop hqLoop_cont hqLoop_norm
      hqLoop_mat
  have hqModel_0 : qModel 0 = 1 := by ext <;> simp [qModel]
  have hqModel_1 : qModel 1 = -1 := by
    obtain ⟨m, rfl⟩ := heven
    have hodd : Odd (m + m - 1) := ⟨m - 1, by omega⟩
    have hcos : Real.cos (((m + m - 1 : ℕ) : ℝ) * Real.pi) = -1 := by
      rw [Real.cos_nat_mul_pi, Odd.neg_one_pow hodd]
    have hsin : Real.sin (((m + m - 1 : ℕ) : ℝ) * Real.pi) = 0 :=
      Real.sin_nat_mul_pi _
    ext <;> simp [qModel, hcos, hsin]
  have hqDiff_eq : qDiff 1 = qDiff 0 := by
    dsimp [qDiff]
    rw [hH_per 1 ⟨zero_le_one, le_refl 1⟩, hqModel_0, hqModel_1]
    have hm1 : quatToSO3 (-1 : Quaternion ℝ) = 1 :=
      (quatToSO3_eq_one_iff (-1) (by simp [quat_normSq_eq])).mpr (Or.inr rfl)
    rw [hm1, quatToSO3_one]
  have hcontra : qModel 1 = qModel 0 := by
    have h1 : qModel 1 * star (qDiff 0) = qModel 0 * star (qDiff 0) := by
      simpa [qLoop, hqDiff_eq] using hloop_eq
    have hd_norm := (hqDiff_spec 0 ⟨le_refl 0, zero_le_one⟩).1
    calc qModel 1 = qModel 1 * (star (qDiff 0) * qDiff 0) := by
          rw [quat_star_mul_of_normSq _ hd_norm, mul_one]
      _ = (qModel 1 * star (qDiff 0)) * qDiff 0 := by rw [mul_assoc]
      _ = (qModel 0 * star (qDiff 0)) * qDiff 0 := by rw [h1]
      _ = qModel 0 * (star (qDiff 0) * qDiff 0) := by rw [mul_assoc]
      _ = qModel 0 := by rw [quat_star_mul_of_normSq _ hd_norm, mul_one]
  rw [hqModel_0, hqModel_1] at hcontra
  have hre : (-1 : ℝ) = 1 := congr_arg QuaternionAlgebra.re hcontra
  norm_num at hre

lemma frame_tr_pos_of_fderiv_close {k : ℕ} (hk : 2 ≤ k) {r t : ℝ} (hr_pos : 0 < r)
    {gn : E2 → E3}
    (hfd_close : ‖fderiv ℝ gn (mkE2 (r * Real.cos (2 * Real.pi * t)) (r *
      Real.sin (2 * Real.pi * t))) -
      fderiv ℝ (complexPow3 k) (mkE2 (r * Real.cos (2 * Real.pi * t)) (r *
        Real.sin (2 * Real.pi * t)))‖ ≤
      ((k : ℝ) * r ^ (k - 1)) / 16) :
    0 < 1 +
      ((gsFrame (fderiv ℝ gn (mkE2 (r * Real.cos (2 * Real.pi * t)) (r *
      Real.sin (2 * Real.pi * t))) e20)
        (fderiv ℝ gn (mkE2 (r * Real.cos (2 * Real.pi * t)) (r *
          Real.sin (2 * Real.pi * t))) e21)).transpose *
        quatToSO3 (⟨Real.cos (((k - 1 : ℕ) : ℝ) * Real.pi * t), 0, 0,
          Real.sin (((k - 1 : ℕ) : ℝ) * Real.pi * t)⟩ : Quaternion ℝ)) 0 0 +
      ((gsFrame (fderiv ℝ gn (mkE2 (r * Real.cos (2 * Real.pi * t)) (r *
        Real.sin (2 * Real.pi * t))) e20)
        (fderiv ℝ gn (mkE2 (r * Real.cos (2 * Real.pi * t)) (r *
          Real.sin (2 * Real.pi * t))) e21)).transpose *
        quatToSO3 (⟨Real.cos (((k - 1 : ℕ) : ℝ) * Real.pi * t), 0, 0,
          Real.sin (((k - 1 : ℕ) : ℝ) * Real.pi * t)⟩ : Quaternion ℝ)) 1 1 +
      ((gsFrame (fderiv ℝ gn (mkE2 (r * Real.cos (2 * Real.pi * t)) (r *
        Real.sin (2 * Real.pi * t))) e20)
        (fderiv ℝ gn (mkE2 (r * Real.cos (2 * Real.pi * t)) (r *
          Real.sin (2 * Real.pi * t))) e21)).transpose *
        quatToSO3 (⟨Real.cos (((k - 1 : ℕ) : ℝ) * Real.pi * t), 0, 0,
          Real.sin (((k - 1 : ℕ) : ℝ) * Real.pi * t)⟩ : Quaternion ℝ)) 2 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set w := mkE2 (r * Real.cos (2 * Real.pi * t)) (r * Real.sin (2 * Real.pi * t))
  set scale : ℝ := (k : ℝ) * r ^ (k - 1)
  have hscale_pos : 0 < scale := by positivity
  set α : ℝ := ((k - 1 : ℕ) : ℝ) * (2 * Real.pi * t)
  set u10 : E3 := mkE3 (Real.cos α) (Real.sin α) 0
  set u20 : E3 := mkE3 (-Real.sin α) (Real.cos α) 0
  have hz_pow : (⟨w 0, w 1⟩ : ℂ) ^ (k - 1) =
      ⟨r ^ (k - 1) * Real.cos α, r ^ (k - 1) * Real.sin α⟩ := by
    simpa [w, α] using complex_polar_pow r (2 * Real.pi * t) (k - 1)
  obtain ⟨hcp0, hcp1⟩ := complexPow3_fderiv_e20_e21 k w
  have hcp0' : fderiv ℝ (complexPow3 k) w e20 = scale • u10 := by
    rw [hcp0, hz_pow]; ext j; fin_cases j <;> simp [scale, u10, mkE3, mul_assoc]
  have hcp1' : fderiv ℝ (complexPow3 k) w e21 = scale • u20 := by
    rw [hcp1, hz_pow]; ext j; fin_cases j <;> simp [scale, u20, mkE3, mul_assoc]
  have hclose_vec : ∀ (e : E2) (u : E3), ‖e‖ = 1 →
      fderiv ℝ (complexPow3 k) w e = scale • u →
      ‖scale⁻¹ • (fderiv ℝ gn w e) - u‖ ≤ 1 / 16 := by
    intro e u he hcp
    have hrew : scale⁻¹ • (fderiv ℝ gn w e) - u = scale⁻¹ • (fderiv ℝ gn w e - scale • u) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hscale_pos.ne', one_smul]
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hscale_pos)]
    have hle : ‖fderiv ℝ gn w e - scale • u‖ ≤ scale / 16 := by
      rw [← hcp]
      calc ‖(fderiv ℝ gn w - fderiv ℝ (complexPow3 k) w) e‖
          ≤ ‖fderiv ℝ gn w - fderiv ℝ (complexPow3 k) w‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ scale / 16 := by rw [he, mul_one]; exact hfd_close
    calc scale⁻¹ * ‖fderiv ℝ gn w e - scale • u‖ ≤ scale⁻¹ * (scale / 16) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hscale_pos.le)
      _ = 1 / 16 := by field_simp [hscale_pos.ne']
  have hclose1 := hclose_vec e20 u10 norm_e20 hcp0'
  have hclose2 := hclose_vec e21 u20 norm_e21 hcp1'
  obtain ⟨hu10_norm, hu20_norm, hu10_20⟩ := rotZVec_orthonormal α
  have h2 : 2 * (((k - 1 : ℕ) : ℝ) * Real.pi * t) = α := by dsimp [α]; ring
  have hqmat : quatToSO3 (⟨Real.cos (((k - 1 : ℕ) : ℝ) * Real.pi * t), 0, 0,
      Real.sin (((k - 1 : ℕ) : ℝ) * Real.pi * t)⟩ : Quaternion ℝ) =
      frameOfCols u10 u20 (crossE3 u10 u20) := by
    simpa [u10, u20, h2] using quatToSO3_rotZ (((k - 1 : ℕ) : ℝ) * Real.pi * t)
  rw [← gsFrame_smul_pos (inv_pos.mpr hscale_pos), hqmat]
  exact gsFrame_tr_pos_of_close hu10_norm hu20_norm hu10_20 hclose1 hclose2

lemma part2_even_impossible (k : ℕ) (hk : 2 ≤ k) (heven : Even k)
    (i : ℕ → E3 → E3) (lim : E3 → E3)
    (hi : ∀ n, IsBallImmersion (i n)) (ht : TendstoC2Sphere i lim) :
    ¬ HasBranchPointAtNorth lim k := by
  rintro ⟨⟨r0, hr0_pos, hlim_c2⟩, A, hbranch⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hA_inv_pos : 0 < ‖(A.symm : E3 →L[ℝ] E3)‖ + 1 := by positivity
  set eps0 : ℝ := (k : ℝ) / (32 * (‖(A.symm : E3 →L[ℝ] E3)‖ + 1))
  have heps0_pos : 0 < eps0 := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := hbranch eps0 heps0_pos
  set r : ℝ := min (min (r0 / 2) δ) 1
  have hr_pos : 0 < r := lt_min (lt_min (half_pos hr0_pos) hδ_pos) one_pos
  have hr_le1 : r ≤ 1 := min_le_right _ _
  have hr_le_δ : r ≤ δ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr_lt_r0 : r < r0 := by
    have : r ≤ r0 / 2 := le_trans (min_le_left _ _) (min_le_left _ _); linarith
  set eps1 : ℝ := (k : ℝ) * r ^ (k - 1) / (32 * (‖(A.symm : E3 →L[ℝ] E3)‖ + 1))
  have heps1_pos : 0 < eps1 := by positivity
  obtain ⟨N, hN⟩ := ht.1 eps1 heps1_pos
  specialize hN N le_rfl
  obtain ⟨U, hU_open, hB_sub, hfn_c2, hfn_inj⟩ := hi N
  set f := i N
  set gn : E2 → E3 := fun w => A.symm (f (stereoNorth w))
  have hgn_c1 : ContDiff ℝ 1 gn := by
    have hcomp_c2 : ContDiff ℝ 2 (f ∘ stereoNorth) := by
      rw [contDiff_iff_contDiffAt]
      intro w
      exact (hfn_c2.contDiffAt (hU_open.mem_nhds (hB_sub (stereoNorth_mem_closedBall3 w)))).comp w
        (stereoNorth_contDiff.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt
    exact (A.symm.toContinuousLinearMap.contDiff.of_le
      (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).comp (hcomp_c2.of_le (by norm_num))
  have hgn_fderiv_inj : ∀ w : E2, Function.Injective (fderiv ℝ gn w) := by
    intro w
    have hdf : DifferentiableAt ℝ f (stereoNorth w) :=
      (hfn_c2.contDiffAt
        (hU_open.mem_nhds (hB_sub (stereoNorth_mem_closedBall3 w)))).differentiableAt
        (by norm_num)
    have hds : DifferentiableAt ℝ stereoNorth w := stereoNorth_contDiff.differentiable (by simp) w
    have h1 : fderiv ℝ gn w =
        A.symm.toContinuousLinearMap.comp ((fderiv ℝ f (stereoNorth w)).comp
          (fderiv ℝ stereoNorth w)) := by
      have hgn_eq : gn = A.symm.toContinuousLinearMap ∘ (f ∘ stereoNorth) := rfl
      rw [hgn_eq, fderiv_comp w A.symm.toContinuousLinearMap.differentiableAt (hdf.comp w hds),
        ContinuousLinearMap.fderiv, fderiv_comp w hdf hds]
    rw [h1]
    exact A.symm.injective.comp ((hfn_inj _ (stereoNorth_mem_closedBall3 w)).comp
      (stereoNorth_fderiv_inj w))
  let pt : ℝ → ℝ → E2 := fun s t =>
    mkE2 (s * r * Real.cos (2 * Real.pi * t)) (s * r * Real.sin (2 * Real.pi * t))
  have hpt_cont : Continuous (fun p : ℝ × ℝ => pt p.1 p.2) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact (continuous_fst.mul continuous_const).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_snd))
    · exact (continuous_fst.mul continuous_const).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_snd))
  have hpt_norm : ∀ s t : ℝ, 0 ≤ s → ‖pt s t‖ = s * r := by
    intro s t hs
    have hsq : ‖pt s t‖ ^ 2 = (s * r) ^ 2 := by
      rw [norm_sq_E2]; simp only [pt, mkE2_zero, mkE2_one]
      have hsc := Real.cos_sq_add_sin_sq (2 * Real.pi * t); nlinarith
    have hsr : 0 ≤ s * r := mul_nonneg hs hr_pos.le
    nlinarith [norm_nonneg (pt s t)]
  let v1 : ℝ → ℝ → E3 := fun s t => fderiv ℝ gn (pt s t) e20
  let v2 : ℝ → ℝ → E3 := fun s t => fderiv ℝ gn (pt s t) e21
  have hv1_ne : ∀ s t : ℝ, v1 s t ≠ 0 := by
    intro s t h0
    have heq : e20 = 0 := hgn_fderiv_inj (pt s t) (by rw [map_zero]; exact h0)
    have hn : ‖e20‖ = 0 := by rw [heq, norm_zero]
    rw [norm_e20] at hn; norm_num at hn
  have hw2_ne : ∀ s t : ℝ,
      v2 s t - (inner ℝ (v2 s t) ((‖v1 s t‖⁻¹) • v1 s t)) • ((‖v1 s t‖⁻¹) • v1 s t) ≠ 0 := by
    intro s t h0
    set c := inner ℝ (v2 s t) ((‖v1 s t‖⁻¹) • v1 s t) * ‖v1 s t‖⁻¹
    have heq : fderiv ℝ gn (pt s t) (e21 - c • e20) = 0 := by
      rw [map_sub, map_smul]; change v2 s t - c • v1 s t = 0
      dsimp [c]; rw [mul_smul]; exact h0
    have hlin : e21 - c • e20 = 0 := hgn_fderiv_inj (pt s t) (by rw [heq, map_zero])
    have h1 := congr_arg (fun w : E2 => w 1) hlin
    simp [e20, e21] at h1
  let H : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s t => gsFrame (v1 s t) (v2 s t)
  have hH_cont : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    have hfd_cont : Continuous (fderiv ℝ gn) := hgn_c1.continuous_fderiv (by norm_num)
    have hv1_c : ContinuousOn (fun p : ℝ × ℝ => v1 p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      ((ContinuousLinearMap.apply ℝ E3 e20).continuous.comp (hfd_cont.comp hpt_cont)).continuousOn
    have hv2_c : ContinuousOn (fun p : ℝ × ℝ => v2 p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      ((ContinuousLinearMap.apply ℝ E3 e21).continuous.comp (hfd_cont.comp hpt_cont)).continuousOn
    exact continuousOn_gsFrame hv1_c hv2_c (fun p _ => hv1_ne p.1 p.2) (fun p _ => hw2_ne p.1 p.2)
  have hH_so3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, IsSO3 (H s t) :=
    fun s _ t _ => gsFrame_isSO3 (hv1_ne s t) (hw2_ne s t)
  have hH_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, H 0 t = H 0 0 := fun t _ => by simp [H, v1, v2, pt]
  have hH_per : ∀ s ∈ Set.Icc (0 : ℝ) 1, H s 1 = H s 0 := fun s _ => by
    have hpt1 : pt s 1 = pt s 0 := by
      ext j; fin_cases j <;> simp [pt, Real.cos_two_pi, Real.sin_two_pi]
    simp [H, v1, v2, hpt1]
  refine part2_so3_loop_contra hk heven H hH_cont hH_so3 hH_zero hH_per ?_
  intro t _
  set w := pt 1 t
  have hw_norm : ‖w‖ = r := by simpa using hpt_norm 1 t zero_le_one
  have hw_mem2 : w ∈ Metric.closedBall (0 : E2) 2 := by
    simp [Metric.mem_closedBall, dist_zero_right, hw_norm]; linarith
  have hw_ball : w ∈ Metric.ball (0 : E2) r0 := by
    simp [Metric.mem_ball, dist_zero_right, hw_norm, hr_lt_r0]
  have hlim_diff : DifferentiableAt ℝ (lim ∘ stereoNorth) w :=
    (hlim_c2.contDiffAt (Metric.isOpen_ball.mem_nhds hw_ball)).differentiableAt (by norm_num)
  have hfn_diff : DifferentiableAt ℝ (f ∘ stereoNorth) w :=
    ((hfn_c2.contDiffAt
      (hU_open.mem_nhds (hB_sub (stereoNorth_mem_closedBall3 w)))).differentiableAt
      (by norm_num)).comp w (stereoNorth_contDiff.differentiable (by simp) w)
  have hcp_diff : DifferentiableAt ℝ (complexPow3 k) w :=
    (complexPow3_contDiff k).differentiable (by simp) w
  have hfd_gn : fderiv ℝ gn w =
    A.symm.toContinuousLinearMap.comp (fderiv ℝ (f ∘ stereoNorth) w) := by
    have hgn_eq : gn = A.symm.toContinuousLinearMap ∘ (f ∘ stereoNorth) := rfl
    rw [hgn_eq, fderiv_comp w A.symm.toContinuousLinearMap.differentiableAt hfn_diff,
      ContinuousLinearMap.fderiv]
  have hfd_rem : fderiv ℝ (fun u => lim (stereoNorth u) - lim (stereoNorth 0) -
    A (complexPow3 k u)) w =
      fderiv ℝ (lim ∘ stereoNorth) w -
        A.toContinuousLinearMap.comp (fderiv ℝ (complexPow3 k) w) := by
    have hsub1 : HasFDerivAt (fun u => lim (stereoNorth u) - lim (stereoNorth 0))
        (fderiv ℝ (lim ∘ stereoNorth) w) w := by
      have htmp := hlim_diff.hasFDerivAt.sub (hasFDerivAt_const (lim (stereoNorth 0)) w)
      rw [sub_zero] at htmp
      exact htmp
    have hsub2 : HasFDerivAt (fun u => A (complexPow3 k u))
        (A.toContinuousLinearMap.comp (fderiv ℝ (complexPow3 k) w)) w :=
      A.toContinuousLinearMap.hasFDerivAt.comp w hcp_diff.hasFDerivAt
    exact (hsub1.sub hsub2).fderiv
  have hdiff_id : fderiv ℝ gn w - fderiv ℝ (complexPow3 k) w =
      A.symm.toContinuousLinearMap.comp
        ((fderiv ℝ (f ∘ stereoNorth) w - fderiv ℝ (lim ∘ stereoNorth) w) +
         fderiv ℝ (fun u => lim (stereoNorth u) - lim (stereoNorth 0) -
           A (complexPow3 k u)) w) := by
    rw [hfd_gn, hfd_rem]
    ext u
    have h1 : A.symm ((fderiv ℝ (f ∘ stereoNorth) w) u - (fderiv ℝ (lim ∘ stereoNorth) w) u +
        ((fderiv ℝ (lim ∘ stereoNorth) w) u - A ((fderiv ℝ (complexPow3 k) w) u))) =
        A.symm ((fderiv ℝ (f ∘ stereoNorth) w) u) - (fderiv ℝ (complexPow3 k) w) u := by
      rw [map_add, map_sub, map_sub, A.symm_apply_apply]; abel
    exact congr_arg (fun x : E3 => x _) h1.symm
  have hbound1 : ‖fderiv ℝ (f ∘ stereoNorth) w - fderiv ℝ (lim ∘ stereoNorth) w‖ < eps1 :=
    (hN w hw_mem2).2.1
  have hbound2 : ‖fderiv ℝ (fun u => lim (stereoNorth u) - lim (stereoNorth 0) -
      A (complexPow3 k u)) w‖ ≤ eps0 * r ^ (k - 1) := by
    have := (hδ w (by rw [hw_norm]; exact hr_le_δ)).2; rwa [hw_norm] at this
  have hfd_close : ‖fderiv ℝ gn w - fderiv ℝ (complexPow3 k) w‖ ≤ ((k : ℝ) * r ^ (k - 1)) / 16 := by
    rw [hdiff_id]
    calc ‖A.symm.toContinuousLinearMap.comp _‖
        ≤ ‖(A.symm : E3 →L[ℝ] E3)‖ *
            ‖(fderiv ℝ (f ∘ stereoNorth) w - fderiv ℝ (lim ∘ stereoNorth) w) +
             fderiv ℝ (fun u => lim (stereoNorth u) - lim (stereoNorth 0) -
               A (complexPow3 k u)) w‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖(A.symm : E3 →L[ℝ] E3)‖ * (eps1 + eps0 * r ^ (k - 1)) := by
          gcongr; exact (norm_add_le _ _).trans (add_le_add hbound1.le hbound2)
      _ ≤ (‖(A.symm : E3 →L[ℝ] E3)‖ + 1) * (eps1 + eps0 * r ^ (k - 1)) := by
          nlinarith [heps1_pos, heps0_pos, pow_nonneg hr_pos.le (k - 1)]
      _ = ((k : ℝ) * r ^ (k - 1)) / 16 := by
          dsimp [eps1, eps0]; field_simp [hA_inv_pos.ne']; ring
  have hw_eq : w = mkE2 (r * Real.cos (2 * Real.pi * t)) (r * Real.sin (2 * Real.pi * t)) := by
    simp [w, pt]
  rw [hw_eq] at hfd_close
  simpa [H, v1, v2, pt] using frame_tr_pos_of_fderiv_close hk hr_pos hfd_close

end OMA.P2_mo_180240

namespace OMA.P3_mo_180240

open OMA.S_mo_180240

noncomputable def mkE3 (a b c : ℝ) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![a, b, c]

noncomputable def mkE2 (a b : ℝ) : E2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

@[simp] lemma mkE3_zero (a b c : ℝ) : mkE3 a b c 0 = a := rfl
@[simp] lemma mkE3_one (a b c : ℝ) : mkE3 a b c 1 = b := rfl
@[simp] lemma mkE3_two (a b c : ℝ) : mkE3 a b c 2 = c := rfl
@[simp] lemma mkE2_zero (a b : ℝ) : mkE2 a b 0 = a := rfl
@[simp] lemma mkE2_one (a b : ℝ) : mkE2 a b 1 = b := rfl

lemma norm_sq_E3 (p : E3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

lemma norm_sq_E2 (w : E2) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma inner_E3 (u v : E3) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [mul_comm]

lemma abs_coord_le_norm_E3 (p : E3) (i : Fin 3) : |p i| ≤ ‖p‖ := by
  have hsq : p i ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [norm_sq_E3]
    fin_cases i
    · change p 0 ^ 2 ≤ _; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    · change p 1 ^ 2 ≤ _; nlinarith [sq_nonneg (p 0), sq_nonneg (p 2)]
    · change p 2 ^ 2 ≤ _; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  nlinarith [abs_nonneg (p i), norm_nonneg p, sq_abs (p i)]

lemma contDiff_coord_E2 (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun w : E2 => w i) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ)).contDiff

lemma contDiff_coord_E3 (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun p : E3 => p i) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ)).contDiff

lemma contDiff_mkE3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f0 f1 f2 : E → ℝ}
    (h0 : ContDiff ℝ n f0) (h1 : ContDiff ℝ n f1) (h2 : ContDiff ℝ n f2) :
    ContDiff ℝ n (fun x => mkE3 (f0 x) (f1 x) (f2 x)) := by
  change ContDiff ℝ n (fun x => (EuclideanSpace.equiv (Fin 3) ℝ).symm ![f0 x, f1 x, f2 x])
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

lemma stereoNorth_norm (w : E2) : ‖stereoNorth w‖ = 1 := by
  have hpos : 0 < 1 + (w 0 ^ 2 + w 1 ^ 2) := by positivity
  have hsq : ‖stereoNorth w‖ ^ 2 = 1 := by
    rw [norm_sq_E3]
    change (2 * w 0 / (1 + (w 0 ^ 2 + w 1 ^ 2))) ^ 2 +
      (2 * w 1 / (1 + (w 0 ^ 2 + w 1 ^ 2))) ^ 2 +
      ((1 - (w 0 ^ 2 + w 1 ^ 2)) / (1 + (w 0 ^ 2 + w 1 ^ 2))) ^ 2 = 1
    field_simp [hpos.ne']; ring
  nlinarith [norm_nonneg (stereoNorth w)]

lemma stereoSouth_norm (w : E2) : ‖stereoSouth w‖ = 1 := by
  have hpos : 0 < 1 + (w 0 ^ 2 + w 1 ^ 2) := by positivity
  have hsq : ‖stereoSouth w‖ ^ 2 = 1 := by
    rw [norm_sq_E3]
    change (2 * w 0 / (1 + (w 0 ^ 2 + w 1 ^ 2))) ^ 2 +
      (2 * w 1 / (1 + (w 0 ^ 2 + w 1 ^ 2))) ^ 2 +
      (((w 0 ^ 2 + w 1 ^ 2) - 1) / (1 + (w 0 ^ 2 + w 1 ^ 2))) ^ 2 = 1
    field_simp [hpos.ne']; ring
  nlinarith [norm_nonneg (stereoSouth w)]

lemma stereoNorth_mem_closedBall3 (w : E2) : stereoNorth w ∈ closedBall3 := by
  simp [closedBall3, Metric.mem_closedBall, dist_zero_right, stereoNorth_norm]

lemma stereoNorth_contDiff : ContDiff ℝ (⊤ : ℕ∞) stereoNorth := by
  have h0 := contDiff_coord_E2 0
  have h1 := contDiff_coord_E2 1
  have hr2 : ContDiff ℝ (⊤ : ℕ∞) (fun w : E2 => w 0 ^ 2 + w 1 ^ 2) := (h0.pow 2).add (h1.pow 2)
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun w : E2 => 1 + (w 0 ^ 2 + w 1 ^ 2)) :=
    contDiff_const.add hr2
  have hne : ∀ w : E2, 1 + (w 0 ^ 2 + w 1 ^ 2) ≠ 0 := fun w => by positivity
  exact contDiff_mkE3 ((contDiff_const.mul h0).div hden hne)
    ((contDiff_const.mul h1).div hden hne) ((contDiff_const.sub hr2).div hden hne)

/-! ### Exact polar identities for `stereoNorth` and `spherePowerMap` -/

noncomputable def polarE2 (r θ : ℝ) : E2 := mkE2 (r * Real.cos θ) (r * Real.sin θ)

lemma polarE2_norm (r θ : ℝ) (hr : 0 ≤ r) : ‖polarE2 r θ‖ = r := by
  have hsq : ‖polarE2 r θ‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_E2]; simp only [polarE2, mkE2_zero, mkE2_one]
    have := Real.cos_sq_add_sin_sq θ; nlinarith
  nlinarith [norm_nonneg (polarE2 r θ)]

lemma one_add_pow_two_mul_pos (r : ℝ) (k : ℕ) : 0 < 1 + r ^ (2 * k) := by
  rw [pow_mul]; positivity

lemma complex_polar_pow (r φ : ℝ) (m : ℕ) :
    (⟨r * Real.cos φ, r * Real.sin φ⟩ : ℂ) ^ m =
      ⟨r ^ m * Real.cos ((m : ℝ) * φ), r ^ m * Real.sin ((m : ℝ) * φ)⟩ := by
  induction m with
  | zero => apply Complex.ext <;> simp
  | succ m ih =>
    rw [pow_succ, ih]
    apply Complex.ext <;>
      · simp only [Complex.mul_re, Complex.mul_im, Nat.cast_succ, add_mul, one_mul,
          Real.cos_add, Real.sin_add, pow_succ]
        ring

lemma stereoNorth_polarE2 (r θ : ℝ) :
    stereoNorth (polarE2 r θ) =
      mkE3 (2 * r * Real.cos θ / (1 + r ^ 2)) (2 * r * Real.sin θ / (1 + r ^ 2))
           ((1 - r ^ 2) / (1 + r ^ 2)) := by
  have hr2 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    have := Real.cos_sq_add_sin_sq θ; nlinarith
  ext i
  fin_cases i
  · change 2 * (r * Real.cos θ) / (1 + ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2)) =
      2 * r * Real.cos θ / (1 + r ^ 2)
    rw [hr2]; ring
  · change 2 * (r * Real.sin θ) / (1 + ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2)) =
      2 * r * Real.sin θ / (1 + r ^ 2)
    rw [hr2]; ring
  · change (1 - ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2)) /
      (1 + ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2)) = (1 - r ^ 2) / (1 + r ^ 2)
    rw [hr2]

lemma spherePowerMap_stereoNorth_polar (k : ℕ) (r θ : ℝ) :
    spherePowerMap k (stereoNorth (polarE2 r θ)) =
      mkE3 (2 * r ^ k * Real.cos ((k : ℝ) * θ) / (1 + r ^ (2 * k)))
           (2 * r ^ k * Real.sin ((k : ℝ) * θ) / (1 + r ^ (2 * k)))
           ((1 - r ^ (2 * k)) / (1 + r ^ (2 * k))) := by
  rw [stereoNorth_polarE2]
  have h1r2 : 0 < 1 + r ^ 2 := by positivity
  have h1r2k : 0 < 1 + r ^ (2 * k) := one_add_pow_two_mul_pos r k
  have h1p : 1 + (1 - r ^ 2) / (1 + r ^ 2) = 2 / (1 + r ^ 2) := by
    field_simp [h1r2.ne']; ring
  have h1m : 1 - (1 - r ^ 2) / (1 + r ^ 2) = 2 * r ^ 2 / (1 + r ^ 2) := by
    field_simp [h1r2.ne']; ring
  have hden : (1 + (1 - r ^ 2) / (1 + r ^ 2)) ^ k + (1 - (1 - r ^ 2) / (1 + r ^ 2)) ^ k =
      2 ^ k * (1 + r ^ (2 * k)) / (1 + r ^ 2) ^ k := by
    rw [h1p, h1m, div_pow, div_pow, mul_pow, ← pow_mul]
    ring
  have hnum_z : (1 + (1 - r ^ 2) / (1 + r ^ 2)) ^ k - (1 - (1 - r ^ 2) / (1 + r ^ 2)) ^ k =
      2 ^ k * (1 - r ^ (2 * k)) / (1 + r ^ 2) ^ k := by
    rw [h1p, h1m, div_pow, div_pow, mul_pow, ← pow_mul]
    ring
  have hz_pow : (⟨2 * r * Real.cos θ / (1 + r ^ 2), 2 * r * Real.sin θ / (1 + r ^ 2)⟩ : ℂ) ^ k =
      ⟨(2 * r / (1 + r ^ 2)) ^ k * Real.cos ((k : ℝ) * θ),
       (2 * r / (1 + r ^ 2)) ^ k * Real.sin ((k : ℝ) * θ)⟩ := by
    have hrew : (⟨2 * r * Real.cos θ / (1 + r ^ 2), 2 * r * Real.sin θ / (1 + r ^ 2)⟩ : ℂ) =
        ⟨(2 * r / (1 + r ^ 2)) * Real.cos θ, (2 * r / (1 + r ^ 2)) * Real.sin θ⟩ := by
      apply Complex.ext <;> dsimp <;> ring
    rw [hrew, complex_polar_pow]
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have h1r2k_ne : (1 + r ^ 2) ^ k ≠ 0 := pow_ne_zero k h1r2.ne'
  ext i
  fin_cases i
  · change 2 * ((⟨2 * r * Real.cos θ / (1 + r ^ 2), 2 * r * Real.sin θ / (1 + r ^ 2)⟩ : ℂ) ^ k).re /
      ((1 + (1 - r ^ 2) / (1 + r ^ 2)) ^ k + (1 - (1 - r ^ 2) / (1 + r ^ 2)) ^ k) =
      2 * r ^ k * Real.cos ((k : ℝ) * θ) / (1 + r ^ (2 * k))
    rw [hz_pow, hden]; dsimp only
    rw [div_pow, mul_pow]
    field_simp [h2k, h1r2k_ne, h1r2k.ne']
  · change 2 * ((⟨2 * r * Real.cos θ / (1 + r ^ 2), 2 * r * Real.sin θ / (1 + r ^ 2)⟩ : ℂ) ^ k).im /
      ((1 + (1 - r ^ 2) / (1 + r ^ 2)) ^ k + (1 - (1 - r ^ 2) / (1 + r ^ 2)) ^ k) =
      2 * r ^ k * Real.sin ((k : ℝ) * θ) / (1 + r ^ (2 * k))
    rw [hz_pow, hden]; dsimp only
    rw [div_pow, mul_pow]
    field_simp [h2k, h1r2k_ne, h1r2k.ne']
  · change ((1 + (1 - r ^ 2) / (1 + r ^ 2)) ^ k - (1 - (1 - r ^ 2) / (1 + r ^ 2)) ^ k) /
      ((1 + (1 - r ^ 2) / (1 + r ^ 2)) ^ k + (1 - (1 - r ^ 2) / (1 + r ^ 2)) ^ k) =
      (1 - r ^ (2 * k)) / (1 + r ^ (2 * k))
    rw [hnum_z, hden]
    field_simp [h2k, h1r2k_ne, h1r2k.ne']

lemma spherePowerMap_stereoSouth_two (k : ℕ) (w : E2) :
    (spherePowerMap k (stereoSouth w)) 2 = (‖w‖ ^ (2 * k) - 1) / (1 + ‖w‖ ^ (2 * k)) := by
  set r2 := w 0 ^ 2 + w 1 ^ 2
  have hr2_eq : ‖w‖ ^ 2 = r2 := norm_sq_E2 w
  have hr2k : ‖w‖ ^ (2 * k) = r2 ^ k := by rw [pow_mul, hr2_eq]
  have h1r2 : 0 < 1 + r2 := by positivity
  have h1p : 1 + (r2 - 1) / (1 + r2) = 2 * r2 / (1 + r2) := by field_simp [h1r2.ne']; ring
  have h1m : 1 - (r2 - 1) / (1 + r2) = 2 / (1 + r2) := by field_simp [h1r2.ne']; ring
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have h1r2k_ne : (1 + r2) ^ k ≠ 0 := pow_ne_zero k h1r2.ne'
  have hden_pos : 0 < 1 + r2 ^ k := by positivity
  have hden_pos' : 0 < r2 ^ k + 1 := by positivity
  change ((1 + (r2 - 1) / (1 + r2)) ^ k - (1 - (r2 - 1) / (1 + r2)) ^ k) /
      ((1 + (r2 - 1) / (1 + r2)) ^ k + (1 - (r2 - 1) / (1 + r2)) ^ k) = _
  rw [h1p, h1m, hr2k, div_pow, div_pow, mul_pow]
  field_simp [h2k, h1r2k_ne, hden_pos.ne', hden_pos'.ne']
  ring

lemma sphere2_cover (p : E3) (hp : p ∈ sphere2) :
    (p 2 ≥ -3 / 5 ∧ ∃ w : E2, ‖w‖ ≤ 2 ∧ stereoNorth w = p) ∨
    (p 2 ≤ -3 / 5 ∧ ∃ w : E2, ‖w‖ ≤ 1 / 2 ∧ stereoSouth w = p) := by
  have hnorm : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
    rw [← norm_sq_E3]
    have : ‖p‖ = 1 := by simpa [sphere2, Metric.mem_sphere, dist_zero_right] using hp
    rw [this, one_pow]
  by_cases hge : p 2 ≥ -3 / 5
  · left; refine ⟨hge, ?_⟩
    have hden : 0 < 1 + p 2 := by linarith
    refine ⟨mkE2 (p 0 / (1 + p 2)) (p 1 / (1 + p 2)), ?_, ?_⟩
    · have hsq : ‖mkE2 (p 0 / (1 + p 2)) (p 1 / (1 + p 2))‖ ^ 2 ≤ 4 := by
        rw [norm_sq_E2]; simp only [mkE2_zero, mkE2_one]
        have h1 : (p 0 / (1 + p 2)) ^ 2 + (p 1 / (1 + p 2)) ^ 2 = (1 - p 2) / (1 + p 2) := by
          field_simp [hden.ne']; nlinarith [hnorm]
        rw [h1, div_le_iff₀ hden]; linarith
      nlinarith [norm_nonneg (mkE2 (p 0 / (1 + p 2)) (p 1 / (1 + p 2)))]
    · have hr2 : (p 0 / (1 + p 2)) ^ 2 + (p 1 / (1 + p 2)) ^ 2 = (1 - p 2) / (1 + p 2) := by
        field_simp [hden.ne']; nlinarith [hnorm]
      ext i; fin_cases i
      · change 2 * (p 0 / (1 + p 2)) / (1 + ((p 0 / (1 + p 2)) ^ 2 + (p 1 / (1 + p 2)) ^ 2)) = p 0
        rw [hr2]; field_simp [hden.ne']; ring
      · change 2 * (p 1 / (1 + p 2)) / (1 + ((p 0 / (1 + p 2)) ^ 2 + (p 1 / (1 + p 2)) ^ 2)) = p 1
        rw [hr2]; field_simp [hden.ne']; ring
      · change (1 - ((p 0 / (1 + p 2)) ^ 2 + (p 1 / (1 + p 2)) ^ 2)) /
          (1 + ((p 0 / (1 + p 2)) ^ 2 + (p 1 / (1 + p 2)) ^ 2)) = p 2
        rw [hr2]; field_simp [hden.ne']; ring
  · right; push Not at hge; refine ⟨hge.le, ?_⟩
    have hden : 0 < 1 - p 2 := by linarith
    refine ⟨mkE2 (p 0 / (1 - p 2)) (p 1 / (1 - p 2)), ?_, ?_⟩
    · have hsq : ‖mkE2 (p 0 / (1 - p 2)) (p 1 / (1 - p 2))‖ ^ 2 ≤ 1 / 4 := by
        rw [norm_sq_E2]; simp only [mkE2_zero, mkE2_one]
        have h1 : (p 0 / (1 - p 2)) ^ 2 + (p 1 / (1 - p 2)) ^ 2 = (1 + p 2) / (1 - p 2) := by
          field_simp [hden.ne']; nlinarith [hnorm]
        rw [h1, div_le_iff₀ hden]; linarith
      nlinarith [norm_nonneg (mkE2 (p 0 / (1 - p 2)) (p 1 / (1 - p 2)))]
    · have hr2 : (p 0 / (1 - p 2)) ^ 2 + (p 1 / (1 - p 2)) ^ 2 = (1 + p 2) / (1 - p 2) := by
        field_simp [hden.ne']; nlinarith [hnorm]
      ext i; fin_cases i
      · change 2 * (p 0 / (1 - p 2)) / (1 + ((p 0 / (1 - p 2)) ^ 2 + (p 1 / (1 - p 2)) ^ 2)) = p 0
        rw [hr2]; field_simp [hden.ne']; ring
      · change 2 * (p 1 / (1 - p 2)) / (1 + ((p 0 / (1 - p 2)) ^ 2 + (p 1 / (1 - p 2)) ^ 2)) = p 1
        rw [hr2]; field_simp [hden.ne']; ring
      · change (((p 0 / (1 - p 2)) ^ 2 + (p 1 / (1 - p 2)) ^ 2) - 1) /
          (1 + ((p 0 / (1 - p 2)) ^ 2 + (p 1 / (1 - p 2)) ^ 2)) = p 2
        rw [hr2]; field_simp [hden.ne']; ring

lemma exists_polarE2 (w : E2) : ∃ θ : ℝ, polarE2 ‖w‖ θ = w := by
  by_cases hw : w = 0
  · refine ⟨0, ?_⟩; subst hw; ext i; fin_cases i <;> simp [polarE2]
  · set z : ℂ := ⟨w 0, w 1⟩
    have hznorm : ‖z‖ = ‖w‖ := by
      have hsq : ‖z‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, norm_sq_E2]; dsimp [z]; ring
      nlinarith [norm_nonneg z, norm_nonneg w]
    refine ⟨Complex.arg z, ?_⟩
    ext i; fin_cases i
    · simp only [polarE2, ← hznorm]
      exact Complex.norm_mul_cos_arg z
    · simp only [polarE2, ← hznorm]
      exact Complex.norm_mul_sin_arg z

/-! ### Matrix representation of linear maps `E3 →L[ℝ] E3` and determinant helpers -/

noncomputable def e3Basis (j : Fin 3) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm (Pi.single j 1)

noncomputable def clmToMat (L : E3 →L[ℝ] E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (L (e3Basis j)) i

noncomputable def matToCLM (M : Matrix (Fin 3) (Fin 3) ℝ) : E3 →L[ℝ] E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    ((Matrix.toLin' M).toContinuousLinearMap.comp
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap)

lemma clm_apply_eq_mulVec (L : E3 →L[ℝ] E3) (v : E3) (i : Fin 3) :
    (L v) i = (clmToMat L).mulVec (fun j => v j) i := by
  have hv : v = v 0 • e3Basis 0 + v 1 • e3Basis 1 + v 2 • e3Basis 2 := by
    ext k; fin_cases k <;> simp [e3Basis]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, clmToMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply]
  change (v 0 * (L (e3Basis 0)) i + v 1 * (L (e3Basis 1)) i) + v 2 * (L (e3Basis 2)) i = _
  ring

lemma matToCLM_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v : E3) (i : Fin 3) :
    (matToCLM M v) i = M.mulVec (fun j => v j) i := by
  rfl

lemma clmToMat_comp (L1 L2 : E3 →L[ℝ] E3) :
    clmToMat (L1.comp L2) = clmToMat L1 * clmToMat L2 := by
  ext i j
  change (L1 (L2 (e3Basis j))) i = _
  rw [clm_apply_eq_mulVec L1 (L2 (e3Basis j)) i]
  simp [clmToMat, Matrix.mulVec, Matrix.mul_apply, dotProduct]

noncomputable def det3 (v0 v1 v2 : E3) : ℝ :=
  (Matrix.of fun i j : Fin 3 => match j with | 0 => v0 i | 1 => v1 i | 2 => v2 i).det

lemma det3_clm (L : E3 →L[ℝ] E3) (v0 v1 v2 : E3) :
    det3 (L v0) (L v1) (L v2) = (clmToMat L).det * det3 v0 v1 v2 := by
  let V : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 => match j with | 0 => v0 i | 1 => v1 i | 2 => v2 i
  have hmul : clmToMat L * V =
      Matrix.of fun i j : Fin 3 =>
        match j with | 0 => (L v0) i | 1 => (L v1) i | 2 => (L v2) i := by
    ext i j
    fin_cases j <;>
      · simp only [Matrix.mul_apply, V, Matrix.of_apply]
        rw [clm_apply_eq_mulVec L _ i]
        rfl
  dsimp [det3]
  rw [← hmul, Matrix.det_mul]

lemma clm_inj_iff_det_ne_zero (L : E3 →L[ℝ] E3) :
    Function.Injective L ↔ (clmToMat L).det ≠ 0 := by
  constructor
  · intro hinj hdet
    have hker : ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ (clmToMat L).mulVec x = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    obtain ⟨x, hx_ne, hLx⟩ := hker
    let v : E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm x
    have hLv : L v = 0 := by
      ext i; rw [clm_apply_eq_mulVec L v i]
      exact congr_fun hLx i
    have hv0 : v = 0 := hinj (by rw [hLv, map_zero])
    apply hx_ne; ext i; exact congr_arg (fun p : E3 => p i) hv0
  · intro hdet u v huv
    have hdiff : L (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hmv : (clmToMat L).mulVec (fun j => (u - v) j) = 0 := by
      ext i; rw [← clm_apply_eq_mulVec L (u - v) i, hdiff]; rfl
    have hunit : IsUnit (clmToMat L).det := isUnit_iff_ne_zero.mpr hdet
    have hinv : (fun j => (u - v) j) = 0 := by
      calc (fun j => (u - v) j)
          = (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec (fun j => (u - v) j) := (Matrix.one_mulVec _).symm
        _ = ((clmToMat L)⁻¹ * clmToMat L).mulVec (fun j => (u - v) j) := by
            rw [Matrix.nonsing_inv_mul _ hunit]
        _ = (clmToMat L)⁻¹.mulVec ((clmToMat L).mulVec (fun j => (u - v) j)) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmv, Matrix.mulVec_zero]
    have hsub0 : u - v = 0 := by ext i; exact congr_fun hinv i
    exact sub_eq_zero.mp hsub0

lemma det3_eq_inner_det (e0 e1 p v : E3) (h0 : inner ℝ e0 p = 0) (h1 : inner ℝ e1 p = 0)
    (hp : ‖p‖ = 1) :
    det3 e0 e1 v = inner ℝ v p * det3 e0 e1 p := by
  have hp2 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by rw [← norm_sq_E3, hp, one_pow]
  rw [inner_E3] at h0 h1 ⊢
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply]
  linear_combination
    -((e1 2 * v 1 - e1 1 * v 2) * p 0 + (e1 0 * v 2 - e1 2 * v 0) * p 1 +
      (e1 1 * v 0 - e1 0 * v 1) * p 2) * h0 -
    ((e0 1 * v 2 - e0 2 * v 1) * p 0 + (e0 2 * v 0 - e0 0 * v 2) * p 1 +
      (e0 0 * v 1 - e0 1 * v 0) * p 2) * h1 -
    ((e0 1 * e1 2 - e0 2 * e1 1) * v 0 + (e0 2 * e1 0 - e0 0 * e1 2) * v 1 +
      (e0 0 * e1 1 - e0 1 * e1 0) * v 2) * hp2

lemma abs_det3_sub_le (a b c a0 b0 c0 : E3) {B ε : ℝ}
    (ha0 : ‖a0‖ ≤ B) (hb0 : ‖b0‖ ≤ B) (hc0 : ‖c0‖ ≤ B)
    (ha : ‖a - a0‖ ≤ ε) (hb : ‖b - b0‖ ≤ ε) (hc : ‖c - c0‖ ≤ ε)
    (hB : 0 ≤ B) (_hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    |det3 a b c - det3 a0 b0 c0| ≤ 18 * (B + 1) ^ 2 * ε := by
  have hbound : ∀ u v : E3, ‖u‖ ≤ B + 1 → ‖v‖ ≤ B + 1 → ∀ w : E3, ‖w‖ ≤ ε →
      |det3 u v w| ≤ 6 * (B + 1) ^ 2 * ε := by
    intro u v hu hv w hw
    have hu_i : ∀ i, |u i| ≤ B + 1 := fun i => (abs_coord_le_norm_E3 u i).trans hu
    have hv_i : ∀ i, |v i| ≤ B + 1 := fun i => (abs_coord_le_norm_E3 v i).trans hv
    have hw_i : ∀ i, |w i| ≤ ε := fun i => (abs_coord_le_norm_E3 w i).trans hw
    have hprod : ∀ i j l : Fin 3, |u i * v j * w l| ≤ (B + 1) ^ 2 * ε := fun i j l => by
      rw [abs_mul, abs_mul]
      have h1 : |u i| * |v j| ≤ (B + 1) * (B + 1) :=
        mul_le_mul (hu_i i) (hv_i j) (abs_nonneg _) (by linarith)
      have h2 := mul_le_mul h1 (hw_i l) (abs_nonneg _) (by positivity)
      nlinarith
    have hrew : det3 u v w =
        (u 0 * v 1 * w 2 + -(u 0 * v 2 * w 1)) + (-(u 1 * v 0 * w 2) + u 1 * v 2 * w 0) +
        (u 2 * v 0 * w 1 + -(u 2 * v 1 * w 0)) := by
      simp only [det3, Matrix.det_fin_three, Matrix.of_apply]; ring
    rw [hrew]
    have t1 : |u 0 * v 1 * w 2 + -(u 0 * v 2 * w 1)| ≤ (B + 1) ^ 2 * ε + (B + 1) ^ 2 * ε :=
      (abs_add_le _ _).trans (add_le_add (hprod 0 1 2) (by rw [abs_neg]; exact hprod 0 2 1))
    have t2 : |-(u 1 * v 0 * w 2) + u 1 * v 2 * w 0| ≤ (B + 1) ^ 2 * ε + (B + 1) ^ 2 * ε :=
      (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact hprod 1 0 2) (hprod 1 2 0))
    have t3 : |u 2 * v 0 * w 1 + -(u 2 * v 1 * w 0)| ≤ (B + 1) ^ 2 * ε + (B + 1) ^ 2 * ε :=
      (abs_add_le _ _).trans (add_le_add (hprod 2 0 1) (by rw [abs_neg]; exact hprod 2 1 0))
    have := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)
    linarith
  have ha_b : ‖a‖ ≤ B + 1 := by
    have := norm_sub_norm_le a a0; linarith
  have hb_b : ‖b‖ ≤ B + 1 := by
    have := norm_sub_norm_le b b0; linarith
  have htel : det3 a b c - det3 a0 b0 c0 =
      det3 a b (c - c0) + det3 a (b - b0) c0 + det3 (a - a0) b0 c0 := by
    simp only [det3, Matrix.det_fin_three, Matrix.of_apply, WithLp.ofLp_sub, Pi.sub_apply]
    ring
  have hswap1 : |det3 a (b - b0) c0| = |det3 a c0 (b - b0)| := by
    have : det3 a (b - b0) c0 = -det3 a c0 (b - b0) := by
      simp only [det3, Matrix.det_fin_three, Matrix.of_apply]; ring
    rw [this, abs_neg]
  have hswap2 : |det3 (a - a0) b0 c0| = |det3 b0 c0 (a - a0)| := by
    have : det3 (a - a0) b0 c0 = det3 b0 c0 (a - a0) := by
      simp only [det3, Matrix.det_fin_three, Matrix.of_apply]; ring
    rw [this]
  rw [htel]
  have s1 := hbound a b ha_b hb_b (c - c0) hc
  have s2 := hbound a c0 ha_b (by linarith) (b - b0) hb
  have s3 := hbound b0 c0 (by linarith) (by linarith) (a - a0) ha
  rw [← hswap1] at s2; rw [← hswap2] at s3
  have := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add s1 s2)) s3)
  linarith

/-! ### Directional derivatives of `stereoNorth` and `spherePowerMap ∘ stereoNorth` -/

lemma hasDerivAt_mkE3 {f0 f1 f2 : ℝ → ℝ} {d0 d1 d2 t : ℝ}
    (h0 : HasDerivAt f0 d0 t) (h1 : HasDerivAt f1 d1 t) (h2 : HasDerivAt f2 d2 t) :
    HasDerivAt (fun s => mkE3 (f0 s) (f1 s) (f2 s)) (mkE3 d0 d1 d2) t := by
  have hpi : HasDerivAt (fun s => ![f0 s, f1 s, f2 s]) ![d0, d1, d2] t := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    hpi

lemma hasDerivAt_polarE2_r (r θ : ℝ) :
    HasDerivAt (fun s => polarE2 s θ) (mkE2 (Real.cos θ) (Real.sin θ)) r := by
  have hpi : HasDerivAt (fun s => ![s * Real.cos θ, s * Real.sin θ]) ![Real.cos θ,
    Real.sin θ] r := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa using (hasDerivAt_id r).mul_const (Real.cos θ)
    · simpa using (hasDerivAt_id r).mul_const (Real.sin θ)
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r
    hpi

lemma hasDerivAt_polarE2_θ (r θ : ℝ) :
    HasDerivAt (fun φ => polarE2 r φ) (mkE2 (-r * Real.sin θ) (r * Real.cos θ)) θ := by
  have hpi : HasDerivAt (fun φ => ![r * Real.cos φ, r * Real.sin φ])
      ![-r * Real.sin θ, r * Real.cos θ] θ := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos θ).const_mul r
    · simpa using (Real.hasDerivAt_sin θ).const_mul r
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ
    hpi

lemma stereoNorth_polar_derivs (r θ : ℝ) :
    fderiv ℝ stereoNorth (polarE2 r θ) (mkE2 (Real.cos θ) (Real.sin θ)) =
      mkE3 (2 * (1 - r ^ 2) * Real.cos θ / (1 + r ^ 2) ^ 2)
           (2 * (1 - r ^ 2) * Real.sin θ / (1 + r ^ 2) ^ 2)
           (-4 * r / (1 + r ^ 2) ^ 2) ∧
    fderiv ℝ stereoNorth (polarE2 r θ) (mkE2 (-r * Real.sin θ) (r * Real.cos θ)) =
      mkE3 (-2 * r * Real.sin θ / (1 + r ^ 2))
           (2 * r * Real.cos θ / (1 + r ^ 2)) 0 := by
  have hsn_d := (stereoNorth_contDiff.differentiable (by simp) (polarE2 r θ)).hasFDerivAt
  have h1r2 : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
  constructor
  · have hcomp := hsn_d.comp_hasDerivAt r (hasDerivAt_polarE2_r r θ)
    change HasDerivAt (fun s => stereoNorth (polarE2 s θ)) _ r at hcomp
    have hfun : (fun s => stereoNorth (polarE2 s θ)) =
        fun s => mkE3 (2 * s * Real.cos θ / (1 + s ^ 2))
          (2 * s * Real.sin θ / (1 + s ^ 2)) ((1 - s ^ 2) / (1 + s ^ 2)) :=
      funext fun s => stereoNorth_polarE2 s θ
    rw [hfun] at hcomp
    have hden : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * r) r :=
      ((hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_pow 2 r)).congr_deriv (by ring)
    have hd0 : HasDerivAt (fun s : ℝ => 2 * s * Real.cos θ / (1 + s ^ 2))
        (2 * (1 - r ^ 2) * Real.cos θ / (1 + r ^ 2) ^ 2) r := by
      have hn : HasDerivAt (fun s : ℝ => 2 * s * Real.cos θ) (2 * Real.cos θ) r :=
        (((hasDerivAt_id r).const_mul 2).mul_const (Real.cos θ)).congr_deriv (by ring)
      exact (hn.div hden h1r2).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun s : ℝ => 2 * s * Real.sin θ / (1 + s ^ 2))
        (2 * (1 - r ^ 2) * Real.sin θ / (1 + r ^ 2) ^ 2) r := by
      have hn : HasDerivAt (fun s : ℝ => 2 * s * Real.sin θ) (2 * Real.sin θ) r :=
        (((hasDerivAt_id r).const_mul 2).mul_const (Real.sin θ)).congr_deriv (by ring)
      exact (hn.div hden h1r2).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ => (1 - s ^ 2) / (1 + s ^ 2)) (-4 * r /
      (1 + r ^ 2) ^ 2) r := by
      have hn : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * r) r :=
        ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)).congr_deriv (by ring)
      exact (hn.div hden h1r2).congr_deriv (by ring)
    exact hcomp.unique (hasDerivAt_mkE3 hd0 hd1 hd2)
  · have hcomp := hsn_d.comp_hasDerivAt θ (hasDerivAt_polarE2_θ r θ)
    change HasDerivAt (fun φ => stereoNorth (polarE2 r φ)) _ θ at hcomp
    have hfun : (fun φ => stereoNorth (polarE2 r φ)) =
        fun φ => mkE3 (2 * r * Real.cos φ / (1 + r ^ 2))
          (2 * r * Real.sin φ / (1 + r ^ 2)) ((1 - r ^ 2) / (1 + r ^ 2)) :=
      funext fun φ => stereoNorth_polarE2 r φ
    rw [hfun] at hcomp
    have hd0 : HasDerivAt (fun φ : ℝ => 2 * r * Real.cos φ / (1 + r ^ 2))
        (-2 * r * Real.sin θ / (1 + r ^ 2)) θ :=
      (((Real.hasDerivAt_cos θ).const_mul (2 * r)).div_const (1 + r ^ 2)).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun φ : ℝ => 2 * r * Real.sin φ / (1 + r ^ 2))
        (2 * r * Real.cos θ / (1 + r ^ 2)) θ :=
      (((Real.hasDerivAt_sin θ).const_mul (2 * r)).div_const (1 + r ^ 2)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun _ : ℝ => (1 - r ^ 2) / (1 + r ^ 2)) 0 θ := hasDerivAt_const _ _
    exact hcomp.unique (hasDerivAt_mkE3 hd0 hd1 hd2)

lemma spherePowerMap_stereoNorth_contDiff (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (spherePowerMap k ∘ stereoNorth) := by
  have heq : spherePowerMap k ∘ stereoNorth = fun w =>
      let z : ℂ := ⟨w 0, w 1⟩
      let r2k : ℝ := (w 0 ^ 2 + w 1 ^ 2) ^ k
      mkE3 (2 * (z ^ k).re / (1 + r2k)) (2 * (z ^ k).im / (1 + r2k)) ((1 - r2k) / (1 + r2k)) := by
    funext w
    obtain ⟨θ, hθ⟩ := exists_polarE2 w
    rw [← hθ, Function.comp_apply, spherePowerMap_stereoNorth_polar]
    have hz : (⟨(polarE2 ‖w‖ θ) 0, (polarE2 ‖w‖ θ) 1⟩ : ℂ) ^ k =
        ⟨‖w‖ ^ k * Real.cos ((k : ℝ) * θ), ‖w‖ ^ k * Real.sin ((k : ℝ) * θ)⟩ := by
      simpa [polarE2] using complex_polar_pow ‖w‖ θ k
    have hr2 : ((polarE2 ‖w‖ θ) 0 ^ 2 + (polarE2 ‖w‖ θ) 1 ^ 2) ^ k = ‖w‖ ^ (2 * k) := by
      rw [← norm_sq_E2, hθ, pow_mul]
    dsimp only; rw [hz, hr2]; simp only [mul_assoc]
  rw [heq]
  let toC : E2 →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 0) +
      (Complex.I • Complex.ofRealCLM).comp (EuclideanSpace.proj (𝕜 := ℝ) 1)
  have htoC : ∀ w : E2, toC w = ⟨w 0, w 1⟩ := fun w => by apply Complex.ext <;> simp [toC]
  have hzk : ContDiff ℝ (⊤ : ℕ∞) (fun w : E2 => (⟨w 0, w 1⟩ : ℂ) ^ k) := by
    have : (fun w : E2 => (⟨w 0, w 1⟩ : ℂ) ^ k) = fun w => (toC w) ^ k := by
      funext w; rw [htoC]
    rw [this]; exact (toC.contDiff).pow k
  have h0 := contDiff_coord_E2 0
  have h1 := contDiff_coord_E2 1
  have hr2k : ContDiff ℝ (⊤ : ℕ∞) (fun w : E2 => (w 0 ^ 2 + w 1 ^ 2) ^ k) :=
    ((h0.pow 2).add (h1.pow 2)).pow k
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun w : E2 => 1 + (w 0 ^ 2 + w 1 ^ 2) ^ k) :=
    contDiff_const.add hr2k
  have hne : ∀ w : E2, 1 + (w 0 ^ 2 + w 1 ^ 2) ^ k ≠ 0 := fun w => by positivity
  exact contDiff_mkE3
    ((contDiff_const.mul (Complex.reCLM.contDiff.comp hzk)).div hden hne)
    ((contDiff_const.mul (Complex.imCLM.contDiff.comp hzk)).div hden hne)
    ((contDiff_const.sub hr2k).div hden hne)

lemma spherePowerMap_polar_derivs (k : ℕ) (hk : 1 ≤ k) (r θ : ℝ) :
    fderiv ℝ (spherePowerMap k ∘ stereoNorth) (polarE2 r θ) (mkE2 (Real.cos θ) (Real.sin θ)) =
      mkE3 (2 * (k : ℝ) * r ^ (k - 1) * (1 - r ^ (2 * k)) * Real.cos ((k : ℝ) * θ) /
              (1 + r ^ (2 * k)) ^ 2)
           (2 * (k : ℝ) * r ^ (k - 1) * (1 - r ^ (2 * k)) * Real.sin ((k : ℝ) * θ) /
              (1 + r ^ (2 * k)) ^ 2)
           (-4 * (k : ℝ) * r ^ (2 * k - 1) / (1 + r ^ (2 * k)) ^ 2) ∧
    fderiv ℝ (spherePowerMap k ∘ stereoNorth) (polarE2 r θ)
        (mkE2 (-r * Real.sin θ) (r * Real.cos θ)) =
      mkE3 (-2 * (k : ℝ) * r ^ k * Real.sin ((k : ℝ) * θ) / (1 + r ^ (2 * k)))
           (2 * (k : ℝ) * r ^ k * Real.cos ((k : ℝ) * θ) / (1 + r ^ (2 * k))) 0 := by
  have hd :=
    ((spherePowerMap_stereoNorth_contDiff k).differentiable (by simp) (polarE2 r θ)).hasFDerivAt
  have hden_ne : (1 + r ^ (2 * k) : ℝ) ≠ 0 := (one_add_pow_two_mul_pos r k).ne'
  constructor
  · have hcomp := hd.comp_hasDerivAt r (hasDerivAt_polarE2_r r θ)
    change HasDerivAt (fun s => (spherePowerMap k ∘ stereoNorth) (polarE2 s θ)) _ r at hcomp
    have hfun : (fun s => (spherePowerMap k ∘ stereoNorth) (polarE2 s θ)) =
        fun s => mkE3 (2 * s ^ k * Real.cos ((k : ℝ) * θ) / (1 + s ^ (2 * k)))
          (2 * s ^ k * Real.sin ((k : ℝ) * θ) / (1 + s ^ (2 * k)))
          ((1 - s ^ (2 * k)) / (1 + s ^ (2 * k))) :=
      funext fun s => spherePowerMap_stereoNorth_polar k s θ
    rw [hfun] at hcomp
    have hpow2k : HasDerivAt (fun s : ℝ => s ^ (2 * k)) ((2 * k : ℕ) * r ^ (2 * k - 1)) r :=
      hasDerivAt_pow (2 * k) r
    have hden : HasDerivAt (fun s : ℝ => 1 + s ^ (2 * k)) (2 * (k : ℝ) * r ^ (2 * k - 1)) r :=
      ((hasDerivAt_const r (1 : ℝ)).add hpow2k).congr_deriv (by push_cast; ring)
    have hrpow : r ^ k * r ^ (2 * k - 1) = r ^ (k - 1) * r ^ (2 * k) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hd0 : HasDerivAt (fun s : ℝ => 2 * s ^ k * Real.cos ((k : ℝ) * θ) / (1 + s ^ (2 * k)))
        (2 * (k : ℝ) * r ^ (k - 1) * (1 - r ^ (2 * k)) * Real.cos ((k : ℝ) * θ) /
          (1 + r ^ (2 * k)) ^ 2) r := by
      have hn : HasDerivAt (fun s : ℝ => 2 * s ^ k * Real.cos ((k : ℝ) * θ))
          (2 * (k : ℝ) * r ^ (k - 1) * Real.cos ((k : ℝ) * θ)) r :=
        (((hasDerivAt_pow k r).const_mul 2).mul_const (Real.cos ((k : ℝ) *
          θ))).congr_deriv (by ring)
      refine (hn.div hden hden_ne).congr_deriv ?_
      congr 1
      linear_combination -4 * (k : ℝ) * Real.cos ((k : ℝ) * θ) * hrpow
    have hd1 : HasDerivAt (fun s : ℝ => 2 * s ^ k * Real.sin ((k : ℝ) * θ) / (1 + s ^ (2 * k)))
        (2 * (k : ℝ) * r ^ (k - 1) * (1 - r ^ (2 * k)) * Real.sin ((k : ℝ) * θ) /
          (1 + r ^ (2 * k)) ^ 2) r := by
      have hn : HasDerivAt (fun s : ℝ => 2 * s ^ k * Real.sin ((k : ℝ) * θ))
          (2 * (k : ℝ) * r ^ (k - 1) * Real.sin ((k : ℝ) * θ)) r :=
        (((hasDerivAt_pow k r).const_mul 2).mul_const (Real.sin ((k : ℝ) *
          θ))).congr_deriv (by ring)
      refine (hn.div hden hden_ne).congr_deriv ?_
      congr 1
      linear_combination -4 * (k : ℝ) * Real.sin ((k : ℝ) * θ) * hrpow
    have hd2 : HasDerivAt (fun s : ℝ => (1 - s ^ (2 * k)) / (1 + s ^ (2 * k)))
        (-4 * (k : ℝ) * r ^ (2 * k - 1) / (1 + r ^ (2 * k)) ^ 2) r := by
      have hn : HasDerivAt (fun s : ℝ => 1 - s ^ (2 * k)) (-2 * (k : ℝ) * r ^ (2 * k - 1)) r :=
        ((hasDerivAt_const r (1 : ℝ)).sub hpow2k).congr_deriv (by push_cast; ring)
      exact (hn.div hden hden_ne).congr_deriv (by ring)
    exact hcomp.unique (hasDerivAt_mkE3 hd0 hd1 hd2)
  · have hcomp := hd.comp_hasDerivAt θ (hasDerivAt_polarE2_θ r θ)
    change HasDerivAt (fun φ => (spherePowerMap k ∘ stereoNorth) (polarE2 r φ)) _ θ at hcomp
    have hfun : (fun φ => (spherePowerMap k ∘ stereoNorth) (polarE2 r φ)) =
        fun φ => mkE3 (2 * r ^ k * Real.cos ((k : ℝ) * φ) / (1 + r ^ (2 * k)))
          (2 * r ^ k * Real.sin ((k : ℝ) * φ) / (1 + r ^ (2 * k)))
          ((1 - r ^ (2 * k)) / (1 + r ^ (2 * k))) :=
      funext fun φ => spherePowerMap_stereoNorth_polar k r φ
    rw [hfun] at hcomp
    have hkφ : HasDerivAt (fun φ : ℝ => (k : ℝ) * φ) (k : ℝ) θ :=
      ((hasDerivAt_id θ).const_mul (k : ℝ)).congr_deriv (by ring)
    have hd0 : HasDerivAt (fun φ : ℝ => 2 * r ^ k * Real.cos ((k : ℝ) * φ) / (1 + r ^ (2 * k)))
        (-2 * (k : ℝ) * r ^ k * Real.sin ((k : ℝ) * θ) / (1 + r ^ (2 * k))) θ :=
      ((((Real.hasDerivAt_cos ((k : ℝ) * θ)).comp θ hkφ).const_mul (2 * r ^ k)).div_const
        (1 + r ^ (2 * k))).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun φ : ℝ => 2 * r ^ k * Real.sin ((k : ℝ) * φ) / (1 + r ^ (2 * k)))
        (2 * (k : ℝ) * r ^ k * Real.cos ((k : ℝ) * θ) / (1 + r ^ (2 * k))) θ :=
      ((((Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ hkφ).const_mul (2 * r ^ k)).div_const
        (1 + r ^ (2 * k))).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun _ : ℝ => (1 - r ^ (2 * k)) / (1 + r ^ (2 * k))) 0 θ :=
      hasDerivAt_const _ _
    exact hcomp.unique (hasDerivAt_mkE3 hd0 hd1 hd2)

/-! ### Inverse-differential vector field and ODE existence/continuity/uniqueness -/

noncomputable def invFDerivVec (f : E3 → E3) (p w : E3) : E3 :=
  matToCLM (clmToMat (fderiv ℝ f p))⁻¹ w

lemma fderiv_invFDerivVec {f : E3 → E3} {p : E3} (hinj : Function.Injective (fderiv ℝ f p))
    (w : E3) : fderiv ℝ f p (invFDerivVec f p w) = w := by
  have hdet : (clmToMat (fderiv ℝ f p)).det ≠ 0 := (clm_inj_iff_det_ne_zero _).mp hinj
  have hunit : IsUnit (clmToMat (fderiv ℝ f p)).det := isUnit_iff_ne_zero.mpr hdet
  ext i
  rw [clm_apply_eq_mulVec]
  have hmv : (clmToMat (fderiv ℝ f p)).mulVec (fun j => (invFDerivVec f p w) j) =
      ((clmToMat (fderiv ℝ f p)) * (clmToMat (fderiv ℝ f p))⁻¹).mulVec (fun j => w j) := by
    change (clmToMat (fderiv ℝ f p)).mulVec ((clmToMat (fderiv ℝ f p))⁻¹.mulVec (fun j => w j)) = _
    rw [Matrix.mulVec_mulVec]
  rw [hmv, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

lemma exists_ext_ball_immersion {f : E3 → E3} {U : Set E3} (hU : IsOpen U)
    (hB : closedBall3 ⊆ U) (hc2 : ContDiffOn ℝ 2 f U)
    (hinj : ∀ p ∈ closedBall3, Function.Injective (fderiv ℝ f p)) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall (0 : E3) (1 + 2 * δ) ⊆ U ∧
      (∀ p ∈ Metric.closedBall (0 : E3) (1 + 2 * δ), Function.Injective (fderiv ℝ f p)) := by
  have hdet_cont : ContinuousOn (fun p => (clmToMat (fderiv ℝ f p)).det) U := by
    have hfd : ContinuousOn (fderiv ℝ f) U := hc2.continuousOn_fderiv_of_isOpen hU (by norm_num)
    have hmat : ContinuousOn (fun p => clmToMat (fderiv ℝ f p)) U :=
      continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
        (contDiff_coord_E3 i).continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ E3 (e3Basis j)).continuous.comp_continuousOn hfd)
    exact continuous_id.matrix_det.comp_continuousOn hmat
  let V : Set E3 := U ∩ {p | (clmToMat (fderiv ℝ f p)).det ≠ 0}
  have hV_open : IsOpen V := hdet_cont.isOpen_inter_preimage hU isOpen_compl_singleton
  have hB_sub_V : closedBall3 ⊆ V := fun p hp =>
    ⟨hB hp, (clm_inj_iff_det_ne_zero _).mp (hinj p hp)⟩
  have hcomp : IsCompact closedBall3 := isCompact_closedBall 0 1
  -- Compact subset of open set has positive distance margin
  by_cases hVc : Vᶜ = ∅
  · refine ⟨1, one_pos, ?_, ?_⟩
    · intro p _
      have hpV : p ∈ V := by by_contra h; have : p ∈ Vᶜ := h; rw [hVc] at this; exact this
      exact hpV.1
    · intro p _
      have hpV : p ∈ V := by by_contra h; have : p ∈ Vᶜ := h; rw [hVc] at this; exact this
      exact (clm_inj_iff_det_ne_zero _).mpr hpV.2
  · have hne : Vᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hVc
    have hdist_pos : ∀ p ∈ closedBall3, 0 < Metric.infDist p Vᶜ := fun p hp =>
      (hV_open.isClosed_compl.notMem_iff_infDist_pos hne).mp (fun h => h (hB_sub_V hp))
    obtain ⟨p0, hp0, hmin⟩ := hcomp.exists_isMinOn ⟨0, by simp [closedBall3]⟩
      (Metric.continuous_infDist_pt Vᶜ).continuousOn
    set d := Metric.infDist p0 Vᶜ
    have hd_pos : 0 < d := hdist_pos p0 hp0
    have hsub_V : Metric.closedBall (0 : E3) (1 + 2 * (d / 4)) ⊆ V := by
      intro p hp
      by_contra hnot
      have hnorm : ‖p‖ ≤ 1 + 2 * (d / 4) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hp
      by_cases hp1 : ‖p‖ ≤ 1
      · exact hnot (hB_sub_V (by
          simpa [closedBall3, Metric.mem_closedBall, dist_zero_right] using hp1))
      · push Not at hp1
        have hp_pos : 0 < ‖p‖ := by linarith
        set q : E3 := (‖p‖⁻¹) • p
        have hq_mem : q ∈ closedBall3 := by
          simp only [closedBall3, Metric.mem_closedBall, dist_zero_right, q, norm_smul,
            Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos), inv_mul_cancel₀ hp_pos.ne', le_refl]
        have hd_qp : dist q p = ‖p‖ - 1 := by
          rw [dist_eq_norm]
          have hrew : q - p = (‖p‖⁻¹ - 1) • p := by dsimp [q]; rw [sub_smul, one_smul]
          rw [hrew, norm_smul, Real.norm_eq_abs]
          have hneg : ‖p‖⁻¹ - 1 < 0 := by
            have : ‖p‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1; linarith
          rw [abs_of_neg hneg]; field_simp [hp_pos.ne']; ring
        have hinf_le : Metric.infDist q Vᶜ ≤ dist q p := Metric.infDist_le_dist_of_mem hnot
        have hinf_ge : d ≤ Metric.infDist q Vᶜ := hmin hq_mem
        linarith
    exact ⟨d / 4, by positivity, fun p hp => (hsub_V hp).1,
      fun p hp => (clm_inj_iff_det_ne_zero _).mpr (hsub_V hp).2⟩

lemma invFDerivVec_contDiffOn_and_lipschitz {f : E3 → E3} {U : Set E3} {δ : ℝ}
    (hδ : 0 < δ) (hU : IsOpen U) (hsub : Metric.closedBall (0 : E3) (1 + 2 * δ) ⊆ U)
    (hc2 : ContDiffOn ℝ 2 f U)
    (hinj : ∀ p ∈ Metric.closedBall (0 : E3) (1 + 2 * δ), Function.Injective (fderiv ℝ f p)) :
    ∃ (K L : NNReal), 0 < (K : ℝ) ∧ 0 < (L : ℝ) ∧
      (∀ p ∈ Metric.closedBall (0 : E3) (1 + δ), ∀ w : E3, ‖invFDerivVec f p w‖ ≤ K * ‖w‖) ∧
      (∀ p1 ∈ Metric.closedBall (0 : E3) (1 + δ), ∀ p2 ∈ Metric.closedBall (0 : E3) (1 + δ),
        ∀ w : E3, ‖invFDerivVec f p1 w - invFDerivVec f p2 w‖ ≤ L * ‖w‖ * ‖p1 - p2‖) := by
  -- Use C¹ regularity of p ↦ (clmToMat (fderiv ℝ f p))⁻¹ on the open ball B(0, 1 + 2δ)
  let Bopen := Metric.ball (0 : E3) (1 + 2 * δ)
  have hBopen_sub : Bopen ⊆ U := Metric.ball_subset_closedBall.trans hsub
  have hfd_c1 : ContDiffOn ℝ 1 (fderiv ℝ f) Bopen := by
    have := hc2.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact this.mono hBopen_sub
  -- Entrywise C¹ of clmToMat (fderiv ℝ f p)
  have hent_c1 : ∀ i j : Fin 3, ContDiffOn ℝ 1 (fun p => clmToMat (fderiv ℝ f p) i j) Bopen :=
    fun i j =>
      ((contDiff_coord_E3 i).of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).comp_contDiffOn
        (((ContinuousLinearMap.apply ℝ E3 (e3Basis j)).contDiff.of_le
          (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).comp_contDiffOn hfd_c1)
  have hdet_c1 : ContDiffOn ℝ 1 (fun p => (clmToMat (fderiv ℝ f p)).det) Bopen := by
    have hrew : (fun p => (clmToMat (fderiv ℝ f p)).det) = fun p =>
        let A := clmToMat (fderiv ℝ f p)
        A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
        A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0 := by
      funext p; exact Matrix.det_fin_three _
    rw [hrew]
    exact ((((((hent_c1 0 0).mul (hent_c1 1 1)).mul (hent_c1 2 2)).sub
      (((hent_c1 0 0).mul (hent_c1 1 2)).mul (hent_c1 2 1))).sub
      (((hent_c1 0 1).mul (hent_c1 1 0)).mul (hent_c1 2 2))).add
      (((hent_c1 0 1).mul (hent_c1 1 2)).mul (hent_c1 2 0))).add
      (((hent_c1 0 2).mul (hent_c1 1 0)).mul (hent_c1 2 1)) |>.sub
      (((hent_c1 0 2).mul (hent_c1 1 1)).mul (hent_c1 2 0))
  have hdet_ne : ∀ p ∈ Bopen, (clmToMat (fderiv ℝ f p)).det ≠ 0 := fun p hp =>
    (clm_inj_iff_det_ne_zero _).mp (hinj p (Metric.ball_subset_closedBall hp))
  -- Entrywise C¹ of inverse matrix = (det)⁻¹ • adjugate
  have hinv_ent_c1 : ∀ i j : Fin 3,
    ContDiffOn ℝ 1 (fun p => (clmToMat (fderiv ℝ f p))⁻¹ i j) Bopen := by
    intro i j
    have heq : (fun p => (clmToMat (fderiv ℝ f p))⁻¹ i j) =
        fun p => (clmToMat (fderiv ℝ f p)).adjugate i j / (clmToMat (fderiv ℝ f p)).det := by
      funext p; rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv', div_eq_inv_mul]
    rw [heq]
    have hadj_c1 : ContDiffOn ℝ 1 (fun p => (clmToMat (fderiv ℝ f p)).adjugate i j) Bopen := by
      fin_cases i <;> fin_cases j
      · have hrw : (fun p => (clmToMat (fderiv ℝ f p)).adjugate 0 0) =
            fun p => clmToMat (fderiv ℝ f p) 1 1 * clmToMat (fderiv ℝ f p) 2 2 -
              clmToMat (fderiv ℝ f p) 1 2 * clmToMat (fderiv ℝ f p) 2 1 := by
          funext p; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]
        change ContDiffOn ℝ 1 (fun p => (clmToMat (fderiv ℝ f p)).adjugate 0 0) Bopen
        rw [hrw]; exact ((hent_c1 1 1).mul (hent_c1 2 2)).sub ((hent_c1 1 2).mul (hent_c1 2 1))
      · have hrw : (fun p => (clmToMat (fderiv ℝ f p)).adjugate 0 1) =
            fun p => -(clmToMat (fderiv ℝ f p) 0 1 * clmToMat (fderiv ℝ f p) 2 2 -
              clmToMat (fderiv ℝ f p) 0 2 * clmToMat (fderiv ℝ f p) 2 1) := by
          funext p; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; ring
        change ContDiffOn ℝ 1 (fun p => (clmToMat (fderiv ℝ f p)).adjugate 0 1) Bopen
        rw [hrw];
          exact (((hent_c1 0 1).mul (hent_c1 2 2)).sub ((hent_c1 0 2).mul (hent_c1 2 1))).neg
      · have hrw : (fun p => (clmToMat (fderiv ℝ f p)).adjugate 0 2) =
            fun p => clmToMat (fderiv ℝ f p) 0 1 * clmToMat (fderiv ℝ f p) 1 2 -
              clmToMat (fderiv ℝ f p) 0 2 * clmToMat (fderiv ℝ f p) 1 1 := by
          funext p; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]
        change ContDiffOn ℝ 1 (fun p => (clmToMat (fderiv ℝ f p)).adjugate 0 2) Bopen
        rw [hrw]; exact ((hent_c1 0 1).mul (hent_c1 1 2)).sub ((hent_c1 0 2).mul (hent_c1 1 1))
      · have hrw : (fun p => (clmToMat (fderiv ℝ f p)).adjugate 1 0) =
            fun p => -(clmToMat (fderiv ℝ f p) 1 0 * clmToMat (fderiv ℝ f p) 2 2 -
              clmToMat (fderiv ℝ f p) 1 2 * clmToMat (fderiv ℝ f p) 2 0) := by
          funext p; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; ring
        change ContDiffOn ℝ 1 (fun p => (clmToMat (fderiv ℝ f p)).adjugate 1 0) Bopen
        rw [hrw];
          exact (((hent_c1 1 0).mul (hent_c1 2 2)).sub ((hent_c1 1 2).mul (hent_c1 2 0))).neg
      · have hrw : (fun p => (clmToMat (fderiv ℝ f p)).adjugate 1 1) =
            fun p => clmToMat (fderiv ℝ f p) 0 0 * clmToMat (fderiv ℝ f p) 2 2 -
              clmToMat (fderiv ℝ f p) 0 2 * clmToMat (fderiv ℝ f p) 2 0 := by
          funext p; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]
        change ContDiffOn ℝ 1 (fun p => (clmToMat (fderiv ℝ f p)).adjugate 1 1) Bopen
        rw [hrw]; exact ((hent_c1 0 0).mul (hent_c1 2 2)).sub ((hent_c1 0 2).mul (hent_c1 2 0))
      · have hrw : (fun p => (clmToMat (fderiv ℝ f p)).adjugate 1 2) =
            fun p => -(clmToMat (fderiv ℝ f p) 0 0 * clmToMat (fderiv ℝ f p) 1 2 -
              clmToMat (fderiv ℝ f p) 0 2 * clmToMat (fderiv ℝ f p) 1 0) := by
          funext p; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; ring
        change ContDiffOn ℝ 1 (fun p => (clmToMat (fderiv ℝ f p)).adjugate 1 2) Bopen
        rw [hrw];
          exact (((hent_c1 0 0).mul (hent_c1 1 2)).sub ((hent_c1 0 2).mul (hent_c1 1 0))).neg
      · have hrw : (fun p => (clmToMat (fderiv ℝ f p)).adjugate 2 0) =
            fun p => clmToMat (fderiv ℝ f p) 1 0 * clmToMat (fderiv ℝ f p) 2 1 -
              clmToMat (fderiv ℝ f p) 1 1 * clmToMat (fderiv ℝ f p) 2 0 := by
          funext p; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]
        change ContDiffOn ℝ 1 (fun p => (clmToMat (fderiv ℝ f p)).adjugate 2 0) Bopen
        rw [hrw]; exact ((hent_c1 1 0).mul (hent_c1 2 1)).sub ((hent_c1 1 1).mul (hent_c1 2 0))
      · have hrw : (fun p => (clmToMat (fderiv ℝ f p)).adjugate 2 1) =
            fun p => -(clmToMat (fderiv ℝ f p) 0 0 * clmToMat (fderiv ℝ f p) 2 1 -
              clmToMat (fderiv ℝ f p) 0 1 * clmToMat (fderiv ℝ f p) 2 0) := by
          funext p; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]; ring
        change ContDiffOn ℝ 1 (fun p => (clmToMat (fderiv ℝ f p)).adjugate 2 1) Bopen
        rw [hrw];
          exact (((hent_c1 0 0).mul (hent_c1 2 1)).sub ((hent_c1 0 1).mul (hent_c1 2 0))).neg
      · have hrw : (fun p => (clmToMat (fderiv ℝ f p)).adjugate 2 2) =
            fun p => clmToMat (fderiv ℝ f p) 0 0 * clmToMat (fderiv ℝ f p) 1 1 -
              clmToMat (fderiv ℝ f p) 0 1 * clmToMat (fderiv ℝ f p) 1 0 := by
          funext p; simp [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply]
        change ContDiffOn ℝ 1 (fun p => (clmToMat (fderiv ℝ f p)).adjugate 2 2) Bopen
        rw [hrw]; exact ((hent_c1 0 0).mul (hent_c1 1 1)).sub ((hent_c1 0 1).mul (hent_c1 1 0))
    exact hadj_c1.div hdet_c1 hdet_ne
  -- Bound both entries and their derivatives on the compact closedBall 0 (1 + δ) ⊂ Bopen
  let Bmid := Metric.closedBall (0 : E3) (1 + δ)
  have hBmid_sub : Bmid ⊆ Bopen := Metric.closedBall_subset_ball (by linarith)
  have hBmid_comp : IsCompact Bmid := isCompact_closedBall 0 (1 + δ)
  have hBmid_conv : Convex ℝ Bmid := convex_closedBall 0 (1 + δ)
  have hent_bd : ∀ i j : Fin 3, ∃ M : ℝ, 0 ≤ M ∧
      ∀ p ∈ Bmid, |(clmToMat (fderiv ℝ f p))⁻¹ i j| ≤ M := by
    intro i j
    have hc : ContinuousOn (fun p => |(clmToMat (fderiv ℝ f p))⁻¹ i j|) Bmid :=
      ((hinv_ent_c1 i j).continuousOn.mono hBmid_sub).abs
    obtain ⟨p0, _, hmax⟩ := hBmid_comp.exists_isMaxOn ⟨0, by simp [Bmid]; linarith⟩ hc
    exact ⟨|(clmToMat (fderiv ℝ f p0))⁻¹ i j|, abs_nonneg _, fun p hp => hmax hp⟩
  have hderiv_bd : ∀ i j : Fin 3, ∃ M : ℝ, 0 ≤ M ∧
      ∀ p ∈ Bmid, ‖fderiv ℝ (fun q => (clmToMat (fderiv ℝ f q))⁻¹ i j) p‖ ≤ M := by
    intro i j
    have hc : ContinuousOn (fun p =>
      ‖fderiv ℝ (fun q => (clmToMat (fderiv ℝ f q))⁻¹ i j) p‖) Bmid :=
      (((hinv_ent_c1 i j).continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).mono
        hBmid_sub).norm
    obtain ⟨p0, _, hmax⟩ := hBmid_comp.exists_isMaxOn ⟨0, by simp [Bmid]; linarith⟩ hc
    exact ⟨‖fderiv ℝ (fun q => (clmToMat (fderiv ℝ f q))⁻¹ i j) p0‖, norm_nonneg _,
      fun p hp => hmax hp⟩
  choose M0 hM0_nn hM0 using hent_bd
  choose M1 hM1_nn hM1 using hderiv_bd
  set C0 : ℝ := 1 + ∑ i : Fin 3, ∑ j : Fin 3, M0 i j
  set C1 : ℝ := 1 + ∑ i : Fin 3, ∑ j : Fin 3, M1 i j
  have hC0_pos : 0 < C0 := by
    have : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, M0 i j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hM0_nn i j
    linarith
  have hC1_pos : 0 < C1 := by
    have : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, M1 i j :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hM1_nn i j
    linarith
  have hsq_of_abs : ∀ x M : ℝ, |x| ≤ M → x ^ 2 ≤ M ^ 2 := fun x M h => by
    nlinarith [sq_abs x, abs_nonneg x]
  refine ⟨⟨3 * C0, by positivity⟩, ⟨3 * C1, by positivity⟩,
    show (0 : ℝ) < 3 * C0 by positivity, show (0 : ℝ) < 3 * C1 by positivity, ?_, ?_⟩
  · intro p hp w
    have hcoord : ∀ i : Fin 3, |(invFDerivVec f p w) i| ≤ C0 * ‖w‖ := by
      intro i
      rw [invFDerivVec, matToCLM_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hterm : ∀ j : Fin 3, |(clmToMat (fderiv ℝ f p))⁻¹ i j * w j| ≤ M0 i j * ‖w‖ :=
        fun j => by
        rw [abs_mul]
        exact mul_le_mul (hM0 i j p hp) (abs_coord_le_norm_E3 w j) (abs_nonneg _) (hM0_nn i j)
      have hsum_le : M0 i 0 + M0 i 1 + M0 i 2 ≤ C0 := by
        have h1 : M0 i 0 + M0 i 1 + M0 i 2 = ∑ j : Fin 3, M0 i j := by
          rw [Fin.sum_univ_three]
        rw [h1]
        have h2 : ∑ j : Fin 3, M0 i j ≤ ∑ a : Fin 3, ∑ j : Fin 3, M0 a j :=
          Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun j _ => hM0_nn a j)
            (Finset.mem_univ i)
        linarith
      have habs := (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (hterm 0) (hterm 1))) (hterm 2))
      nlinarith [norm_nonneg w]
    have hsq : ‖invFDerivVec f p w‖ ^ 2 ≤ (3 * C0 * ‖w‖) ^ 2 := by
      rw [norm_sq_E3]
      have h0 := hsq_of_abs _ _ (hcoord 0)
      have h1 := hsq_of_abs _ _ (hcoord 1)
      have h2 := hsq_of_abs _ _ (hcoord 2)
      nlinarith [sq_nonneg (C0 * ‖w‖)]
    have hnn : 0 ≤ 3 * C0 * ‖w‖ := by positivity
    change ‖invFDerivVec f p w‖ ≤ 3 * C0 * ‖w‖
    nlinarith [norm_nonneg (invFDerivVec f p w), hnn]
  · intro p1 hp1 p2 hp2 w
    have hlip_ent : ∀ i j : Fin 3,
        |(clmToMat (fderiv ℝ f p1))⁻¹ i j - (clmToMat (fderiv ℝ f p2))⁻¹ i j| ≤
          M1 i j * ‖p1 - p2‖ := by
      intro i j
      have hfd_has : ∀ p ∈ Bmid, HasFDerivWithinAt
          (fun q => (clmToMat (fderiv ℝ f q))⁻¹ i j)
          (fderiv ℝ (fun q => (clmToMat (fderiv ℝ f q))⁻¹ i j) p) Bmid p := fun p hp =>
        (((hinv_ent_c1 i j).contDiffAt
          (Metric.isOpen_ball.mem_nhds (hBmid_sub hp))).differentiableAt
          (by norm_num)).hasFDerivAt.hasFDerivWithinAt
      have hmvt := hBmid_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le hfd_has (hM1 i j) hp2 hp1
      simpa [Real.norm_eq_abs] using hmvt
    have hcoord : ∀ i : Fin 3,
        |(invFDerivVec f p1 w - invFDerivVec f p2 w) i| ≤ C1 * ‖w‖ * ‖p1 - p2‖ := by
      intro i
      change |(invFDerivVec f p1 w) i - (invFDerivVec f p2 w) i| ≤ _
      rw [invFDerivVec, invFDerivVec, matToCLM_apply, matToCLM_apply, Matrix.mulVec, Matrix.mulVec,
        dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
      have hrew : ((clmToMat (fderiv ℝ f p1))⁻¹ i 0 * w 0 +
            (clmToMat (fderiv ℝ f p1))⁻¹ i 1 * w 1 + (clmToMat (fderiv ℝ f p1))⁻¹ i 2 * w 2) -
          ((clmToMat (fderiv ℝ f p2))⁻¹ i 0 * w 0 +
            (clmToMat (fderiv ℝ f p2))⁻¹ i 1 * w 1 + (clmToMat (fderiv ℝ f p2))⁻¹ i 2 * w 2) =
          ((clmToMat (fderiv ℝ f p1))⁻¹ i 0 - (clmToMat (fderiv ℝ f p2))⁻¹ i 0) * w 0 +
          ((clmToMat (fderiv ℝ f p1))⁻¹ i 1 - (clmToMat (fderiv ℝ f p2))⁻¹ i 1) * w 1 +
          ((clmToMat (fderiv ℝ f p1))⁻¹ i 2 - (clmToMat (fderiv ℝ f p2))⁻¹ i 2) * w 2 := by ring
      rw [hrew]
      have hterm : ∀ j : Fin 3,
          |((clmToMat (fderiv ℝ f p1))⁻¹ i j - (clmToMat (fderiv ℝ f p2))⁻¹ i j) * w j| ≤
            M1 i j * ‖w‖ * ‖p1 - p2‖ := fun j => by
        rw [abs_mul]
        have := mul_le_mul (hlip_ent i j) (abs_coord_le_norm_E3 w j) (abs_nonneg _)
          (mul_nonneg (hM1_nn i j) (norm_nonneg _))
        linarith
      have hsum_le : M1 i 0 + M1 i 1 + M1 i 2 ≤ C1 := by
        have h1 : M1 i 0 + M1 i 1 + M1 i 2 = ∑ j : Fin 3, M1 i j := by rw [Fin.sum_univ_three]
        rw [h1]
        have h2 : ∑ j : Fin 3, M1 i j ≤ ∑ a : Fin 3, ∑ j : Fin 3, M1 a j :=
          Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun j _ => hM1_nn a j)
            (Finset.mem_univ i)
        linarith
      have habs := (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (hterm 0) (hterm 1))) (hterm 2))
      nlinarith [mul_nonneg (norm_nonneg w) (norm_nonneg (p1 - p2))]
    have hsq : ‖invFDerivVec f p1 w - invFDerivVec f p2 w‖ ^ 2 ≤
        (3 * C1 * ‖w‖ * ‖p1 - p2‖) ^ 2 := by
      rw [norm_sq_E3]
      have h0 := hsq_of_abs _ _ (hcoord 0)
      have h1 := hsq_of_abs _ _ (hcoord 1)
      have h2 := hsq_of_abs _ _ (hcoord 2)
      nlinarith [sq_nonneg (C1 * ‖w‖ * ‖p1 - p2‖)]
    have hnn : 0 ≤ 3 * C1 * ‖w‖ * ‖p1 - p2‖ := by positivity
    change ‖invFDerivVec f p1 w - invFDerivVec f p2 w‖ ≤ 3 * C1 * ‖w‖ * ‖p1 - p2‖
    nlinarith [norm_nonneg (invFDerivVec f p1 w - invFDerivVec f p2 w), hnn]

/-- Local ODE existence for `α'(s) = invFDerivVec f (α s) w` starting from `p0 ∈ closedBall3`. -/
lemma exists_local_ray_ode {f : E3 → E3} {δ : ℝ} {K L : NNReal}
    (hδ : 0 < δ) (hK_pos : 0 < (K : ℝ))
    (hbd : ∀ p ∈ Metric.closedBall (0 : E3) (1 + δ), ∀ w : E3, ‖invFDerivVec f p w‖ ≤ K * ‖w‖)
    (hlip : ∀ p1 ∈ Metric.closedBall (0 : E3) (1 + δ), ∀ p2 ∈ Metric.closedBall (0 : E3) (1 + δ),
      ∀ w : E3, ‖invFDerivVec f p1 w - invFDerivVec f p2 w‖ ≤ L * ‖w‖ * ‖p1 - p2‖)
    {p0 w : E3} (hp0 : p0 ∈ closedBall3) (hw : ‖w‖ = 1)
    {τ : ℝ} (hτ_pos : 0 ≤ τ) (hτ_le : τ ≤ δ / (2 * (K : ℝ))) :
    ∃ α : ℝ → E3, α 0 = p0 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) τ, α s ∈ Metric.closedBall (0 : E3) (1 + δ)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) τ, HasDerivWithinAt α (invFDerivVec f (α s) w) (Set.Icc 0 τ) s) := by
  let t0 : Set.Icc (0 : ℝ) τ := ⟨0, le_rfl, hτ_pos⟩
  let a : NNReal := ⟨δ, hδ.le⟩
  have hsub_ball : Metric.closedBall p0 (a : ℝ) ⊆ Metric.closedBall (0 : E3) (1 + δ) := by
    intro q hq
    simp only [closedBall3, Metric.mem_closedBall, dist_zero_right, a] at hq hp0 ⊢
    change dist q p0 ≤ δ at hq
    have := dist_triangle q p0 0
    rw [dist_zero_right, dist_zero_right] at this
    linarith
  have hpl : IsPicardLindelof (fun _ p => invFDerivVec f p w) t0 p0 a 0 K L :=
    { lipschitzOnWith := fun _ _ => by
        refine LipschitzOnWith.of_dist_le_mul fun p1 hp1 p2 hp2 => ?_
        rw [dist_eq_norm, dist_eq_norm]
        have := hlip p1 (hsub_ball hp1) p2 (hsub_ball hp2) w
        rw [hw, mul_one] at this; exact this
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ p hp => by
        have := hbd p (hsub_ball hp) w
        rw [hw, mul_one] at this; exact this
      mul_max_le := by
        have h1 : max (τ - 0) (0 - 0) = τ := by rw [sub_zero, sub_self, max_eq_left hτ_pos]
        change (K : ℝ) * max (τ - 0) (0 - 0) ≤ δ - 0
        rw [h1, sub_zero]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K : ℝ))).mp hτ_le
        linarith }
  obtain ⟨α, hα0, hαd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (Metric.mem_closedBall_self (by positivity : (0 : ℝ) ≤ (0 : NNReal)))
  -- Show α s ∈ closedBall 0 (1 + δ) for all s ∈ [0, τ] via MVT + continuity at first exit!
  have hα_stay : ∀ s ∈ Set.Icc (0 : ℝ) τ, α s ∈ Metric.closedBall (0 : E3) (1 + δ) := by
    have hcont : ContinuousOn α (Set.Icc 0 τ) := fun x hx => (hαd x hx).continuousWithinAt
    have hhalf : ∀ s ∈ Set.Icc (0 : ℝ) τ, ‖α s - p0‖ ≤ δ / 2 := by
      by_contra hnot
      push Not at hnot
      let S := {x ∈ Set.Icc (0 : ℝ) τ | δ / 2 < ‖α x - p0‖}
      have hS_ne : S.Nonempty := by obtain ⟨s, hs, hgt⟩ := hnot; exact ⟨s, hs, hgt⟩
      set s1 := sInf S
      have hs1_lb : 0 ≤ s1 := le_csInf hS_ne fun x hx => hx.1.1
      have hs1_ub : s1 ≤ τ := by
        obtain ⟨s, hs, hgt⟩ := hS_ne
        exact (csInf_le ⟨0, fun x hx => hx.1.1⟩ (show s ∈ S from ⟨hs, hgt⟩)).trans hs.2
      have hs1_mem : s1 ∈ Set.Icc (0 : ℝ) τ := ⟨hs1_lb, hs1_ub⟩
      have hle_lt : ∀ x ∈ Set.Icc (0 : ℝ) τ, x < s1 → ‖α x - p0‖ ≤ δ / 2 := by
        intro x hx hlt
        by_contra hgt; push Not at hgt
        exact not_lt.mpr (csInf_le ⟨0, fun y hy => hy.1.1⟩ (show x ∈ S from ⟨hx, hgt⟩)) hlt
      have hs1_le : ‖α s1 - p0‖ ≤ δ / 2 := by
        by_cases h0 : s1 = 0
        · rw [h0, hα0, sub_self, norm_zero]; positivity
        · have hs1_pos : 0 < s1 := lt_of_le_of_ne hs1_lb (Ne.symm h0)
          have hcl : s1 ∈ closure (Set.Ico (0 : ℝ) s1) := by
            rw [closure_Ico (Ne.symm h0)]; exact ⟨hs1_lb, le_rfl⟩
          have hsub_ico : Set.Ico (0 : ℝ) s1 ⊆ Set.Icc (0 : ℝ) τ :=
            fun x hx => ⟨hx.1, hx.2.le.trans hs1_ub⟩
          have hcont_n : ContinuousOn (fun x => ‖α x - p0‖) (Set.Icc 0 τ) :=
            (hcont.sub continuousOn_const).norm
          have hmaps : Set.MapsTo (fun x => ‖α x - p0‖) (Set.Ico 0 s1) (Set.Iic (δ / 2)) :=
            fun x hx => hle_lt x (hsub_ico hx) hx.2
          have hmem_cl : ‖α s1 - p0‖ ∈ closure (Set.Iic (δ / 2)) := by
            have := (hcont_n s1 hs1_mem).mono hsub_ico
            exact (this.mem_closure hcl hmaps)
          rwa [isClosed_Iic.closure_eq] at hmem_cl
      have hs1_lt_δ : ‖α s1 - p0‖ < δ := by linarith
      have hcont_n : ContinuousWithinAt (fun x => ‖α x - p0‖) (Set.Icc 0 τ) s1 :=
        ((hcont s1 hs1_mem).sub continuousWithinAt_const).norm
      have hnhds : {x | ‖α x - p0‖ < δ} ∈ nhdsWithin s1 (Set.Icc 0 τ) :=
        hcont_n (Iio_mem_nhds hs1_lt_δ)
      rw [Metric.mem_nhdsWithin_iff] at hnhds
      obtain ⟨η, hη_pos, hη⟩ := hnhds
      obtain ⟨x0, hx0_S, hx0_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right s1 hη_pos)
      have hx0_ge : s1 ≤ x0 := csInf_le ⟨0, fun y hy => hy.1.1⟩ hx0_S
      have hall_lt : ∀ y ∈ Set.Icc (0 : ℝ) x0, ‖α y - p0‖ ≤ δ := by
        intro y hy
        by_cases hyl : y < s1
        · exact (hle_lt y ⟨hy.1, hy.2.trans hx0_S.1.2⟩ hyl).trans (by linarith)
        · push Not at hyl
          have hdist : dist y s1 < η := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyl)]; linarith [hy.2]
          exact (hη ⟨hdist, ⟨hy.1, hy.2.trans hx0_S.1.2⟩⟩).le
      have hderiv_bd : ∀ y ∈ Set.Icc (0 : ℝ) x0, ‖invFDerivVec f (α y) w‖ ≤ (K : ℝ) := by
        intro y hy
        have hmem_ball : α y ∈ Metric.closedBall (0 : E3) (1 + δ) :=
          hsub_ball (by
            change dist (α y) p0 ≤ δ
            rw [dist_eq_norm]; exact hall_lt y hy)
        have := hbd (α y) hmem_ball w
        rw [hw, mul_one] at this; exact this
      have hmvt : ‖α x0 - α 0‖ ≤ (K : ℝ) * ‖x0 - 0‖ :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun y hy => (hαd y ⟨hy.1, hy.2.trans hx0_S.1.2⟩).mono
            (Set.Icc_subset_Icc_right hx0_S.1.2))
          hderiv_bd (convex_Icc 0 x0) ⟨le_rfl, hx0_S.1.1⟩ ⟨hx0_S.1.1, le_rfl⟩
      rw [hα0, sub_zero, Real.norm_eq_abs, abs_of_nonneg hx0_S.1.1] at hmvt
      have hKτ : (K : ℝ) * x0 ≤ δ / 2 := by
        have h1 : (K : ℝ) * τ ≤ δ / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K : ℝ))).mp hτ_le; linarith
        nlinarith [hx0_S.1.2]
      linarith [hx0_S.2]
    intro s hs
    exact hsub_ball (by
      change dist (α s) p0 ≤ δ
      rw [dist_eq_norm]; exact (hhalf s hs).trans (by linarith))
  exact ⟨α, hα0, hα_stay, hαd⟩

/-- Along any solution `α` of `α'(s) = invFDerivVec f (α s) w`, `f (α s) = f (α 0) + s • w`. -/
lemma f_comp_ode_eq {f : E3 → E3} {U : Set E3} {δ τ : ℝ} {α : ℝ → E3} {w : E3}
    (hU : IsOpen U) (hsub : Metric.closedBall (0 : E3) (1 + 2 * δ) ⊆ U)
    (hc2 : ContDiffOn ℝ 2 f U)
    (hinj : ∀ p ∈ Metric.closedBall (0 : E3) (1 + 2 * δ), Function.Injective (fderiv ℝ f p))
    (hδ : 0 < δ) (hτ : 0 ≤ τ)
    (hstay : ∀ s ∈ Set.Icc (0 : ℝ) τ, α s ∈ Metric.closedBall (0 : E3) (1 + δ))
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) τ, HasDerivWithinAt α (invFDerivVec f (α s) w) (Set.Icc 0 τ) s) :
    ∀ s ∈ Set.Icc (0 : ℝ) τ, f (α s) = f (α 0) + s • w := by
  let g : ℝ → E3 := fun s => f (α s) - s • w
  have hg_d : ∀ s ∈ Set.Icc (0 : ℝ) τ, HasDerivWithinAt g 0 (Set.Icc 0 τ) s := by
    intro s hs
    have hmem_ext : α s ∈ Metric.closedBall (0 : E3) (1 + 2 * δ) :=
      Metric.closedBall_subset_closedBall (by linarith) (hstay s hs)
    have hdf : DifferentiableAt ℝ f (α s) :=
      (hc2.contDiffAt (hU.mem_nhds (hsub hmem_ext))).differentiableAt (by norm_num)
    have hcomp : HasDerivWithinAt (fun t => f (α t)) w (Set.Icc 0 τ) s := by
      have := hdf.hasFDerivAt.comp_hasDerivWithinAt s (hd s hs)
      rwa [fderiv_invFDerivVec (hinj _ hmem_ext) w] at this
    have hlin : HasDerivWithinAt (fun t : ℝ => t • w) w (Set.Icc 0 τ) s := by
      simpa using ((hasDerivWithinAt_id s (Set.Icc 0 τ)).smul_const w)
    have hsub := hcomp.sub hlin
    rw [sub_self] at hsub
    exact hsub
  intro s hs
  by_cases hτ0 : τ = 0
  · subst hτ0; have hs0 : s = 0 := le_antisymm hs.2 hs.1; rw [hs0, zero_smul, add_zero]
  · have hconst : g s = g 0 :=
      (convex_Icc 0 τ).is_const_of_fderivWithin_eq_zero
        (fun t ht => (hg_d t ht).differentiableWithinAt)
        (fun t ht => by
          have huniq : UniqueDiffWithinAt ℝ (Set.Icc 0 τ) t :=
            uniqueDiffOn_Icc (lt_of_le_of_ne hτ (Ne.symm hτ0)) t ht
          rw [(hg_d t ht).hasFDerivWithinAt.fderivWithin huniq]; simp)
        hs ⟨le_rfl, hτ⟩
    dsimp [g] at hconst
    rw [zero_smul, sub_zero] at hconst
    exact eq_add_of_sub_eq hconst

/-- Elementary Grönwall bound for two ODE solutions `α1' = X_{w1}(α1)`, `α2' = X_{w2}(α2)`. -/
lemma ode_gronwall_bound {f : E3 → E3} {δ : ℝ} {K L : NNReal}
    (hL_pos : 0 < (L : ℝ))
    (hbd : ∀ p ∈ Metric.closedBall (0 : E3) (1 + δ), ∀ w : E3, ‖invFDerivVec f p w‖ ≤ K * ‖w‖)
    (hlip : ∀ p1 ∈ Metric.closedBall (0 : E3) (1 + δ), ∀ p2 ∈ Metric.closedBall (0 : E3) (1 + δ),
      ∀ w : E3, ‖invFDerivVec f p1 w - invFDerivVec f p2 w‖ ≤ L * ‖w‖ * ‖p1 - p2‖)
    {τ : ℝ} (hτ : 0 ≤ τ) {α1 α2 : ℝ → E3} {w1 w2 : E3} (hw1 : ‖w1‖ = 1)
    (hstay1 : ∀ s ∈ Set.Icc (0 : ℝ) τ, α1 s ∈ Metric.closedBall (0 : E3) (1 + δ))
    (hstay2 : ∀ s ∈ Set.Icc (0 : ℝ) τ, α2 s ∈ Metric.closedBall (0 : E3) (1 + δ))
    (hd1 : ∀ s ∈ Set.Icc (0 : ℝ) τ, HasDerivWithinAt α1 (invFDerivVec f (α1 s) w1) (Set.Icc 0 τ) s)
    (hd2 : ∀ s ∈ Set.Icc (0 : ℝ) τ,
      HasDerivWithinAt α2 (invFDerivVec f (α2 s) w2) (Set.Icc 0 τ) s) :
    ∀ s ∈ Set.Icc (0 : ℝ) τ,
      ‖α1 s - α2 s‖ ≤ (‖α1 0 - α2 0‖ + (K : ℝ) * ‖w1 - w2‖ / (L : ℝ)) * Real.exp ((L : ℝ) * s) := by
  -- Use Mathlib's Gronwall lemma `norm_le_gronwallBound_of_norm_deriv_right_le` or direct barrier!
  -- Direct barrier: for any η > 0, let B(s) = (‖α1 0 - α2 0‖ + (K*‖w1-w2‖ + η)/L) * exp(L*s) -
  -- (K*‖w1-w2‖ + η)/L
  -- Wait: simpler! Just prove E(s) = exp(-L*s) * √(‖α1 s - α2 s‖² + η²) has derivative ≤ (K * ‖w1 -
  -- w2‖) * exp(-L*s)!
  intro s hs
  suffices hforall : ∀ η : ℝ, 0 < η →
      Real.sqrt (‖α1 s - α2 s‖ ^ 2 + η ^ 2) ≤
        (Real.sqrt (‖α1 0 - α2 0‖ ^ 2 + η ^ 2) + (K : ℝ) * ‖w1 - w2‖ / (L : ℝ)) *
          Real.exp ((L : ℝ) * s) by
    by_contra hgt
    push Not at hgt
    set M := (‖α1 0 - α2 0‖ + (K : ℝ) * ‖w1 - w2‖ / (L : ℝ)) * Real.exp ((L : ℝ) * s)
    set gap := ‖α1 s - α2 s‖ - M
    have hgap : 0 < gap := by dsimp [gap, M]; linarith
    set η := gap / (2 * Real.exp ((L : ℝ) * s))
    have hη_pos : 0 < η := by positivity
    have h1 := hforall η hη_pos
    have h2 : ‖α1 s - α2 s‖ ≤ Real.sqrt (‖α1 s - α2 s‖ ^ 2 + η ^ 2) :=
      calc ‖α1 s - α2 s‖ = Real.sqrt (‖α1 s - α2 s‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖α1 s - α2 s‖ ^ 2 + η ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
    have h3 : Real.sqrt (‖α1 0 - α2 0‖ ^ 2 + η ^ 2) ≤ ‖α1 0 - α2 0‖ + η := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [norm_nonneg (α1 0 - α2 0)]
    have h4 : (Real.sqrt (‖α1 0 - α2 0‖ ^ 2 + η ^ 2) + (K : ℝ) * ‖w1 - w2‖ / (L : ℝ)) *
        Real.exp ((L : ℝ) * s) ≤ M + η * Real.exp ((L : ℝ) * s) := by
      have hexp : 0 < Real.exp ((L : ℝ) * s) := Real.exp_pos _
      dsimp [M]; nlinarith
    have h5 : η * Real.exp ((L : ℝ) * s) = gap / 2 := by
      dsimp [η]; field_simp [(Real.exp_pos _).ne']
    linarith
  intro η hη_pos
  let d : ℝ → E3 := fun t => α1 t - α2 t
  let r : ℝ → ℝ := fun t => Real.sqrt (‖d t‖ ^ 2 + η ^ 2)
  let phi : ℝ → ℝ := fun t => Real.exp (-(L : ℝ) * t) * r t +
    ((K : ℝ) * ‖w1 - w2‖ / (L : ℝ)) * Real.exp (-(L : ℝ) * t)
  have hphi_deriv : ∀ t ∈ Set.Icc (0 : ℝ) τ, ∃ dphi : ℝ, dphi ≤ 0 ∧
      HasDerivWithinAt phi dphi (Set.Icc 0 τ) t := by
    intro t ht
    have hd_t : HasDerivWithinAt d (invFDerivVec f (α1 t) w1 - invFDerivVec f (α2 t) w2)
        (Set.Icc 0 τ) t := (hd1 t ht).sub (hd2 t ht)
    have hsq_d : HasDerivWithinAt (fun u => ‖d u‖ ^ 2 + η ^ 2)
        (2 *
          inner ℝ (d t) (invFDerivVec f (α1 t) w1 - invFDerivVec f (α2 t) w2)) (Set.Icc 0 τ) t := by
      have h1 : HasDerivWithinAt (fun u => inner ℝ (d u) (d u))
          (inner ℝ (d t) (invFDerivVec f (α1 t) w1 - invFDerivVec f (α2 t) w2) +
           inner ℝ (invFDerivVec f (α1 t) w1 - invFDerivVec f (α2 t) w2) (d t)) (Set.Icc 0 τ) t :=
        hd_t.inner ℝ hd_t
      have h2 : (fun u => ‖d u‖ ^ 2 + η ^ 2) = fun u => inner ℝ (d u) (d u) + η ^ 2 := by
        funext u; rw [real_inner_self_eq_norm_sq]
      rw [h2]
      refine (h1.add (hasDerivWithinAt_const t (Set.Icc 0 τ) (η ^ 2))).congr_deriv ?_
      rw [real_inner_comm (invFDerivVec f (α1 t) w1 - invFDerivVec f (α2 t) w2) (d t)]
      ring
    have hr_pos : 0 < r t := Real.sqrt_pos.mpr (by positivity)
    have hr_d : HasDerivWithinAt r
        (inner ℝ (d t) (invFDerivVec f (α1 t) w1 - invFDerivVec f (α2 t) w2) /
          r t) (Set.Icc 0 τ) t := by
      refine (hsq_d.sqrt (by positivity : ‖d t‖ ^ 2 + η ^ 2 ≠ 0)).congr_deriv ?_
      dsimp [r]; field_simp [hr_pos.ne']
    have hexp_d : HasDerivWithinAt (fun u => Real.exp (-(L : ℝ) * u))
        (-(L : ℝ) * Real.exp (-(L : ℝ) * t)) (Set.Icc 0 τ) t := by
      have hlin : HasDerivWithinAt (fun u : ℝ => -(L : ℝ) * u) (-(L : ℝ)) (Set.Icc 0 τ) t := by
        simpa using (hasDerivWithinAt_id t (Set.Icc 0 τ)).const_mul (-(L : ℝ))
      exact ((Real.hasDerivAt_exp (-(L : ℝ) * t)).comp_hasDerivWithinAt t hlin).congr_deriv
        (by ring)
    have hphi_d : HasDerivWithinAt phi
        ((-(L : ℝ) * Real.exp (-(L : ℝ) * t)) * r t +
         Real.exp (-(L : ℝ) * t) *
           (inner ℝ (d t) (invFDerivVec f (α1 t) w1 - invFDerivVec f (α2 t) w2) / r t) +
         ((K : ℝ) * ‖w1 - w2‖ / (L : ℝ)) * (-(L : ℝ) * Real.exp (-(L : ℝ) * t))) (Set.Icc 0 τ) t :=
      (hexp_d.mul hr_d).add (hexp_d.const_mul _)
    refine ⟨_, ?_, hphi_d⟩
    -- Bound inner(d t, X1 - X2) ≤ ‖d t‖ * (L * ‖d t‖ + K * ‖w1 - w2‖)
    have hdiff_le : ‖invFDerivVec f (α1 t) w1 - invFDerivVec f (α2 t) w2‖ ≤
        (L : ℝ) * ‖d t‖ + (K : ℝ) * ‖w1 - w2‖ := by
      have hrew : invFDerivVec f (α1 t) w1 - invFDerivVec f (α2 t) w2 =
          (invFDerivVec f (α1 t) w1 - invFDerivVec f (α2 t) w1) +
          invFDerivVec f (α2 t) (w1 - w2) := by
        simp only [invFDerivVec, map_sub]; abel
      rw [hrew]
      have h1 := hlip (α1 t) (hstay1 t ht) (α2 t) (hstay2 t ht) w1
      rw [hw1, mul_one] at h1
      have h2 := hbd (α2 t) (hstay2 t ht) (w1 - w2)
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hinn_le : inner ℝ (d t) (invFDerivVec f (α1 t) w1 - invFDerivVec f (α2 t) w2) ≤
        r t * ((L : ℝ) * r t + (K : ℝ) * ‖w1 - w2‖) := by
      have hcs : inner ℝ (d t) (invFDerivVec f (α1 t) w1 - invFDerivVec f (α2 t) w2) ≤
          ‖d t‖ * ‖invFDerivVec f (α1 t) w1 - invFDerivVec f (α2 t) w2‖ :=
        real_inner_le_norm _ _
      have hdr : ‖d t‖ ≤ r t :=
        calc ‖d t‖ = Real.sqrt (‖d t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (‖d t‖ ^ 2 + η ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
      calc inner ℝ (d t) (invFDerivVec f (α1 t) w1 - invFDerivVec f (α2 t) w2)
          ≤ ‖d t‖ * ((L : ℝ) * ‖d t‖ + (K : ℝ) * ‖w1 - w2‖) :=
            hcs.trans (mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _))
        _ ≤ r t * ((L : ℝ) * r t + (K : ℝ) * ‖w1 - w2‖) :=
            mul_le_mul hdr (by gcongr) (by positivity) hr_pos.le
    have hdiv_le : inner ℝ (d t) (invFDerivVec f (α1 t) w1 - invFDerivVec f (α2 t) w2) / r t ≤
        (L : ℝ) * r t + (K : ℝ) * ‖w1 - w2‖ := by
      rw [div_le_iff₀ hr_pos]; linarith
    have hexp_pos : 0 < Real.exp (-(L : ℝ) * t) := Real.exp_pos _
    have hcancel : ((K : ℝ) * ‖w1 - w2‖ / (L : ℝ)) * (-(L : ℝ) * Real.exp (-(L : ℝ) * t)) =
        -(K : ℝ) * ‖w1 - w2‖ * Real.exp (-(L : ℝ) * t) := by
      field_simp [hL_pos.ne']
    rw [hcancel]
    nlinarith
  have hphi_anti : AntitoneOn phi (Set.Icc 0 τ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 τ)
      (fun t ht => (hphi_deriv t ht).choose_spec.2.continuousWithinAt) ?_ ?_
    · intro t ht
      exact ((hphi_deriv t (interior_subset ht)).choose_spec.2.hasDerivAt
        (isOpen_interior.mem_nhds ht |>
          Filter.mem_of_superset <| interior_subset)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hda := (hphi_deriv t (interior_subset ht)).choose_spec.2.hasDerivAt
        (Filter.mem_of_superset (isOpen_interior.mem_nhds ht) interior_subset)
      rw [hda.deriv]
      exact (hphi_deriv t (interior_subset ht)).choose_spec.1
  have hle : phi s ≤ phi 0 := hphi_anti ⟨le_rfl, hτ⟩ hs hs.1
  dsimp [phi] at hle
  rw [mul_zero, Real.exp_zero, one_mul, mul_one] at hle
  have hexp_pos : 0 < Real.exp ((L : ℝ) * s) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hle hexp_pos.le
  have hinv : Real.exp (-(L : ℝ) * s) * Real.exp ((L : ℝ) * s) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos_term : 0 ≤ (K : ℝ) * ‖w1 - w2‖ / (L : ℝ) := by positivity
  calc r s = (Real.exp (-(L : ℝ) * s) * r s) * Real.exp ((L : ℝ) * s) := by
        rw [mul_comm (Real.exp _), mul_assoc, hinv, mul_one]
    _ ≤ (Real.exp (-(L : ℝ) * s) * r s +
          (K : ℝ) * ‖w1 - w2‖ / (L : ℝ) * Real.exp (-(L : ℝ) * s)) * Real.exp ((L : ℝ) * s) := by
        nlinarith [Real.exp_pos (-(L : ℝ) * s)]
    _ ≤ (r 0 + (K : ℝ) * ‖w1 - w2‖ / (L : ℝ)) * Real.exp ((L : ℝ) * s) := hmul

/-! ### Modular steps for Part 3 (`spherePowerMap k` impossibility) -/

noncomputable def p3Dk (k : ℕ) : ℝ := 1 + (11 / 10 : ℝ) ^ (2 * k)
noncomputable def p3Rmin (k : ℕ) : ℝ := 2 * (9 / 10 : ℝ) ^ k / p3Dk k
noncomputable def p3ZderivMin (k : ℕ) : ℝ := 4 * (k : ℝ) * (9 / 10 : ℝ) ^ (2 * k - 1) / (p3Dk k) ^ 2
noncomputable def p3DetMin (k : ℕ) : ℝ :=
  16 * (k : ℝ) ^ 2 * (9 / 10 : ℝ) ^ (4 * k - 1) / (p3Dk k) ^ 4
noncomputable def p3B0 (k : ℕ) : ℝ := 8 * (k : ℝ) * (11 / 10 : ℝ) ^ (2 * k) + 4
noncomputable def p3Eps (k : ℕ) : ℝ :=
  min (min (1 / 16) (p3Rmin k / 8))
    (min (p3ZderivMin k / 4) (p3DetMin k / (64 * (p3B0 k + 1) ^ 2)))

lemma part3_step1_rho {k : ℕ} (hk : 2 ≤ k) {f : E3 → E3} {U : Set E3}
    (hU_open : IsOpen U) (hB_sub : closedBall3 ⊆ U) (hf_c2 : ContDiffOn ℝ 2 f U)
    (hnorth : ∀ w ∈ Metric.closedBall (0 : E2) 2,
      ‖f (stereoNorth w) - spherePowerMap k (stereoNorth w)‖ < p3Eps k ∧
      ‖fderiv ℝ (f ∘ stereoNorth) w - fderiv ℝ (spherePowerMap k ∘ stereoNorth) w‖ < p3Eps k ∧
      ‖iteratedFDeriv ℝ 2 (f ∘ stereoNorth) w -
        iteratedFDeriv ℝ 2 (spherePowerMap k ∘ stereoNorth) w‖ < p3Eps k)
    (hsouth : ∀ w ∈ Metric.closedBall (0 : E2) 2,
      ‖f (stereoSouth w) - spherePowerMap k (stereoSouth w)‖ < p3Eps k ∧
      ‖fderiv ℝ (f ∘ stereoSouth) w - fderiv ℝ (spherePowerMap k ∘ stereoSouth) w‖ < p3Eps k ∧
      ‖iteratedFDeriv ℝ 2 (f ∘ stereoSouth) w -
        iteratedFDeriv ℝ 2 (spherePowerMap k ∘ stereoSouth) w‖ < p3Eps k) :
    ∃ ρ : ℝ → ℝ, Continuous ρ ∧
      (∀ θ, ρ θ ∈ Set.Icc (9 / 10 : ℝ) (11 / 10)) ∧
      (∀ θ, (f (stereoNorth (polarE2 (ρ θ) θ))) 2 = 0) ∧
      (∀ p ∈ sphere2, (f p) 2 = 0 →
        ∃ r ∈ Set.Icc (9 / 10 : ℝ) (11 / 10), ∃ θ : ℝ, p = stereoNorth (polarE2 r θ)) := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set Dk : ℝ := p3Dk k
  have hDk_pos : 0 < Dk := by dsimp [Dk, p3Dk]; positivity
  set Rmin : ℝ := p3Rmin k
  have hRmin_pos : 0 < Rmin := by dsimp [Rmin, p3Rmin]; positivity
  set Zderiv_min : ℝ := p3ZderivMin k
  have hZd_pos : 0 < Zderiv_min := by dsimp [Zderiv_min, p3ZderivMin]; positivity
  set Det_min : ℝ := p3DetMin k
  have hDet_pos : 0 < Det_min := by dsimp [Det_min, p3DetMin]; positivity
  set B0 : ℝ := p3B0 k
  have hB0_pos : 0 < B0 := by dsimp [B0, p3B0]; positivity
  set eps : ℝ := p3Eps k
  have heps_pos : 0 < eps := by dsimp [eps, p3Eps]; positivity
  set g := spherePowerMap k
  have hf_diff : ∀ p ∈ U, DifferentiableAt ℝ f p := fun p hp =>
    (hf_c2.contDiffAt (hU_open.mem_nhds hp)).differentiableAt (by norm_num)
  have hf_cont : ContinuousOn f closedBall3 := (hf_c2.continuousOn).mono hB_sub
  -- Step 1: Characterize the equatorial zero-set Γ = {p ∈ sphere2 | (f p) 2 = 0}
  have hfp2_pos_le : ∀ r θ : ℝ,
    0 ≤ r → r ≤ (9 / 10 : ℝ) → 0 < (f (stereoNorth (polarE2 r θ))) 2 := by
    intro r θ hr0 hr
    have hmem2 : polarE2 r θ ∈ Metric.closedBall (0 : E2) 2 := by
      simp [Metric.mem_closedBall, dist_zero_right, polarE2_norm r θ hr0]; linarith
    have hclose := (hnorth _ hmem2).1
    have h2 : |(f (stereoNorth (polarE2 r θ))) 2 - (g (stereoNorth (polarE2 r θ))) 2| < eps :=
      (abs_coord_le_norm_E3 _ 2).trans_lt hclose
    have hg2 : (g (stereoNorth (polarE2 r θ))) 2 = (1 - r ^ (2 * k)) / (1 + r ^ (2 * k)) := by
      dsimp [g]; rw [spherePowerMap_stereoNorth_polar]; rfl
    have hr2k : r ^ (2 * k) ≤ (9 / 10 : ℝ) ^ 4 := by
      calc r ^ (2 * k) ≤ (9 / 10 : ℝ) ^ (2 * k) := pow_le_pow_left₀ hr0 hr _
        _ ≤ (9 / 10 : ℝ) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hglb : 1 / 8 ≤ (1 - r ^ (2 * k)) / (1 + r ^ (2 * k)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + r ^ (2 * k))]; norm_num at hr2k; linarith
    have heps16 : eps ≤ 1 / 16 := (min_le_left _ _).trans (min_le_left _ _)
    rw [hg2] at h2; linarith [(abs_lt.mp h2).1]
  have hfp2_neg_ge : ∀ r θ : ℝ,
    (11 / 10 : ℝ) ≤ r → r ≤ 2 → (f (stereoNorth (polarE2 r θ))) 2 < 0 := by
    intro r θ hr hr2
    have hr0 : 0 ≤ r := by linarith
    have hmem2 : polarE2 r θ ∈ Metric.closedBall (0 : E2) 2 := by
      simp [Metric.mem_closedBall, dist_zero_right, polarE2_norm r θ hr0]; linarith
    have hclose := (hnorth _ hmem2).1
    have h2 : |(f (stereoNorth (polarE2 r θ))) 2 - (g (stereoNorth (polarE2 r θ))) 2| < eps :=
      (abs_coord_le_norm_E3 _ 2).trans_lt hclose
    have hg2 : (g (stereoNorth (polarE2 r θ))) 2 = (1 - r ^ (2 * k)) / (1 + r ^ (2 * k)) := by
      dsimp [g]; rw [spherePowerMap_stereoNorth_polar]; rfl
    have hr2k : (11 / 10 : ℝ) ^ 4 ≤ r ^ (2 * k) := by
      calc (11 / 10 : ℝ) ^ 4 ≤ (11 / 10 : ℝ) ^ (2 * k) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ r ^ (2 * k) := pow_le_pow_left₀ (by norm_num) hr _
    have hgub : (1 - r ^ (2 * k)) / (1 + r ^ (2 * k)) ≤ -(1 / 8) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + r ^ (2 * k))]; norm_num at hr2k; linarith
    have heps16 : eps ≤ 1 / 16 := (min_le_left _ _).trans (min_le_left _ _)
    rw [hg2] at h2; linarith [(abs_lt.mp h2).2]
  have hfp2_neg_south : ∀ w : E2, ‖w‖ ≤ 1 / 2 → (f (stereoSouth w)) 2 < 0 := by
    intro w hw
    have hmem2 : w ∈ Metric.closedBall (0 : E2) 2 := by
      simp [Metric.mem_closedBall, dist_zero_right]; linarith
    have hclose := (hsouth w hmem2).1
    have h2 : |(f (stereoSouth w)) 2 - (g (stereoSouth w)) 2| < eps :=
      (abs_coord_le_norm_E3 _ 2).trans_lt hclose
    have hg2 := spherePowerMap_stereoSouth_two k w
    have hr2k : ‖w‖ ^ (2 * k) ≤ (1 / 2 : ℝ) ^ 4 := by
      calc ‖w‖ ^ (2 * k) ≤ (1 / 2 : ℝ) ^ (2 * k) := pow_le_pow_left₀ (norm_nonneg w) hw _
        _ ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hgub : (‖w‖ ^ (2 * k) - 1) / (1 + ‖w‖ ^ (2 * k)) ≤ -(1 / 2) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + ‖w‖ ^ (2 * k))]; norm_num at hr2k; linarith
    have heps16 : eps ≤ 1 / 16 := (min_le_left _ _).trans (min_le_left _ _)
    dsimp [g] at h2; rw [hg2] at h2; linarith [(abs_lt.mp h2).2]
  -- Strict monotonicity of r ↦ (f (stereoNorth (polarE2 r θ))) 2 on [(9 / 10 : ℝ), (11 / 10 : ℝ)]
  have hfp2_deriv_neg : ∀ r θ : ℝ, r ∈ Set.Icc (9 / 10 : ℝ) (11 / 10 : ℝ) →
      HasDerivAt (fun s => (f (stereoNorth (polarE2 s θ))) 2)
        ((fderiv ℝ (f ∘ stereoNorth) (polarE2 r θ) (mkE2 (Real.cos θ) (Real.sin θ))) 2) r ∧
      (fderiv ℝ (f ∘ stereoNorth) (polarE2 r θ) (mkE2 (Real.cos θ) (Real.sin θ))) 2 < 0 := by
    intro r θ hr
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have hmem2 : polarE2 r θ ∈ Metric.closedBall (0 : E2) 2 := by
      simp [Metric.mem_closedBall, dist_zero_right, polarE2_norm r θ hr0]; linarith [hr.2]
    have hcomp_d : HasFDerivAt (f ∘ stereoNorth) (fderiv ℝ (f ∘ stereoNorth) (polarE2 r θ))
        (polarE2 r θ) :=
      ((hf_diff _ (hB_sub (stereoNorth_mem_closedBall3 _))).comp _
        (stereoNorth_contDiff.differentiable (by simp) _)).hasFDerivAt
    have h1d := hcomp_d.comp_hasDerivAt r (hasDerivAt_polarE2_r r θ)
    have hcoord :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt r h1d
    refine ⟨hcoord, ?_⟩
    have hu_norm : ‖mkE2 (Real.cos θ) (Real.sin θ)‖ = 1 := by
      have hsq : ‖mkE2 (Real.cos θ) (Real.sin θ)‖ ^ 2 = 1 := by
        rw [norm_sq_E2]; simp [Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (mkE2 (Real.cos θ) (Real.sin θ))]
    have hfd_close := (hnorth _ hmem2).2.1
    have hvec_close : ‖fderiv ℝ (f ∘ stereoNorth) (polarE2 r θ) (mkE2 (Real.cos θ) (Real.sin θ)) -
        fderiv ℝ (g ∘ stereoNorth) (polarE2 r θ) (mkE2 (Real.cos θ) (Real.sin θ))‖ < eps := by
      have := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (f ∘ stereoNorth) (polarE2 r θ) - fderiv ℝ (g ∘ stereoNorth) (polarE2 r θ))
        (mkE2 (Real.cos θ) (Real.sin θ))
      rw [hu_norm, mul_one] at this
      exact this.trans_lt hfd_close
    have h2 : |(fderiv ℝ (f ∘ stereoNorth) (polarE2 r θ) (mkE2 (Real.cos θ) (Real.sin θ))) 2 -
        (fderiv ℝ (g ∘ stereoNorth) (polarE2 r θ) (mkE2 (Real.cos θ) (Real.sin θ))) 2| < eps :=
      (abs_coord_le_norm_E3 _ 2).trans_lt hvec_close
    have hg_d := (spherePowerMap_polar_derivs k hk1 r θ).1
    have hg_2 : (fderiv ℝ (g ∘ stereoNorth) (polarE2 r θ) (mkE2 (Real.cos θ) (Real.sin θ))) 2 =
        -4 * (k : ℝ) * r ^ (2 * k - 1) / (1 + r ^ (2 * k)) ^ 2 := by
      dsimp [g]; rw [hg_d]; rfl
    have hg_le : -4 * (k : ℝ) * r ^ (2 * k - 1) / (1 + r ^ (2 * k)) ^ 2 ≤ -Zderiv_min := by
      have hnum : (9 / 10 : ℝ) ^ (2 * k - 1) ≤ r ^ (2 * k - 1) :=
        pow_le_pow_left₀ (by positivity) hr.1 _
      have hden : 1 + r ^ (2 * k) ≤ Dk := by
        dsimp [Dk, p3Dk]; gcongr; exact hr.2
      have hden_pos : 0 < (1 + r ^ (2 * k)) ^ 2 := by positivity
      have h1 : Zderiv_min ≤ 4 * (k : ℝ) * r ^ (2 * k - 1) / (1 + r ^ (2 * k)) ^ 2 := by
        dsimp [Zderiv_min, p3ZderivMin, p3Dk]
        have hden_sq : (1 + r ^ (2 * k)) ^ 2 ≤ (1 + (11 / 10 : ℝ) ^ (2 * k)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by gcongr; exact hr.2) 2
        refine div_le_div₀ (by positivity) (by gcongr) hden_pos hden_sq
      rw [show -4 * (k : ℝ) * r ^ (2 * k - 1) / (1 + r ^ (2 * k)) ^ 2 =
        -(4 * (k : ℝ) * r ^ (2 * k - 1) / (1 + r ^ (2 * k)) ^ 2) by ring]
      linarith
    have heps_zd : eps ≤ Zderiv_min / 4 := (min_le_right _ _).trans (min_le_left _ _)
    rw [hg_2] at h2
    linarith [(abs_lt.mp h2).2]
  -- Existence and uniqueness of ρ(θ) ∈ ((9 / 10 : ℝ), (11 / 10 : ℝ)) with (f (stereoNorth (polarE2
  -- (ρ θ) θ))) 2 = 0
  have hrho_exists : ∀ θ : ℝ, ∃ r ∈ Set.Icc (9 / 10 : ℝ) (11 / 10 : ℝ),
    (f (stereoNorth (polarE2 r θ))) 2 = 0 := by
    intro θ
    have hcont_r : ContinuousOn (fun r =>
      (f (stereoNorth (polarE2 r θ))) 2) (Set.Icc (9 / 10 : ℝ) (11 / 10 : ℝ)) :=
      fun r hr => (hfp2_deriv_neg r θ hr).1.continuousAt.continuousWithinAt
    have hpos := hfp2_pos_le (9 / 10 : ℝ) θ (by norm_num) le_rfl
    have hneg := hfp2_neg_ge (11 / 10 : ℝ) θ le_rfl (by norm_num)
    exact intermediate_value_Icc' (by norm_num : (9 / 10 : ℝ) ≤ (11 / 10 : ℝ)) hcont_r ⟨hneg.le,
      hpos.le⟩
  have hrho_strictAnti : ∀ θ : ℝ, StrictAntiOn (fun r => (f (stereoNorth (polarE2 r θ))) 2)
      (Set.Icc (9 / 10 : ℝ) (11 / 10 : ℝ)) := fun θ =>
    strictAntiOn_of_deriv_neg (convex_Icc (9 / 10 : ℝ) (11 / 10 : ℝ))
      (fun r hr => (hfp2_deriv_neg r θ hr).1.continuousAt.continuousWithinAt)
      (fun r hr => by
        rw [(hfp2_deriv_neg r θ (interior_subset hr)).1.deriv]
        exact (hfp2_deriv_neg r θ (interior_subset hr)).2)
  let ρ : ℝ → ℝ := fun θ => (hrho_exists θ).choose
  have hρ_mem : ∀ θ, ρ θ ∈ Set.Icc (9 / 10 : ℝ) (11 / 10 : ℝ) :=
    fun θ => (hrho_exists θ).choose_spec.1
  have hρ_zero : ∀ θ, (f (stereoNorth (polarE2 (ρ θ) θ))) 2 = 0 :=
    fun θ => (hrho_exists θ).choose_spec.2
  have hρ_cont : Continuous ρ := by
    rw [Metric.continuous_iff]
    intro θ0 η hη
    have hρ0_pos : (9 / 10 : ℝ) < ρ θ0 := lt_of_le_of_ne (hρ_mem θ0).1 (fun heq => by
      have :=
        hfp2_pos_le (9 / 10 : ℝ) θ0 (by norm_num) le_rfl; rw [heq, hρ_zero θ0] at this; linarith)
    have hρ0_lt : ρ θ0 < (11 / 10 : ℝ) := lt_of_le_of_ne (hρ_mem θ0).2 (fun heq => by
      have :=
        hfp2_neg_ge (11 / 10 : ℝ) θ0 le_rfl (by norm_num); rw [← heq, hρ_zero θ0] at this; linarith)
    set d := min (min (ρ θ0 - (9 / 10 : ℝ)) ((11 / 10 : ℝ) - ρ θ0)) (η / 2)
    have hd_pos : 0 < d := lt_min (lt_min (sub_pos.mpr hρ0_pos) (sub_pos.mpr hρ0_lt)) (half_pos hη)
    have hlo_mem : ρ θ0 - d ∈ Set.Icc (9 / 10 : ℝ) (11 / 10 : ℝ) :=
      ⟨by
        linarith [min_le_left (ρ θ0 - (9 / 10 : ℝ)) ((11 / 10 : ℝ) - ρ θ0),
          min_le_left (min (ρ θ0 - (9 / 10 : ℝ)) ((11 / 10 : ℝ) - ρ θ0)) (η / 2)],
       by linarith⟩
    have hhi_mem : ρ θ0 + d ∈ Set.Icc (9 / 10 : ℝ) (11 / 10 : ℝ) :=
      ⟨by linarith,
       by
        linarith [min_le_right (ρ θ0 - (9 / 10 : ℝ)) ((11 / 10 : ℝ) - ρ θ0),
          min_le_left (min (ρ θ0 - (9 / 10 : ℝ)) ((11 / 10 : ℝ) - ρ θ0)) (η / 2)]⟩
    have hval_lo : 0 < (f (stereoNorth (polarE2 (ρ θ0 - d) θ0))) 2 := by
      rw [← hρ_zero θ0]; exact hrho_strictAnti θ0 hlo_mem (hρ_mem θ0) (by linarith)
    have hval_hi : (f (stereoNorth (polarE2 (ρ θ0 + d) θ0))) 2 < 0 := by
      rw [← hρ_zero θ0]; exact hrho_strictAnti θ0 (hρ_mem θ0) hhi_mem (by linarith)
    have hc_θ : ∀ r : ℝ, Continuous (fun θ => (f (stereoNorth (polarE2 r θ))) 2) := fun r => by
      have h1 : Continuous (fun θ => polarE2 r θ) := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
        fin_cases j
        · exact continuous_const.mul Real.continuous_cos
        · exact continuous_const.mul Real.continuous_sin
      have h2 : Continuous (fun θ => f (stereoNorth (polarE2 r θ))) :=
        hf_cont.comp_continuous (stereoNorth_contDiff.continuous.comp h1)
          (fun θ => stereoNorth_mem_closedBall3 _)
      exact (contDiff_coord_E3 2).continuous.comp h2
    have hlo_ev : ∀ᶠ θ in nhds θ0, 0 < (f (stereoNorth (polarE2 (ρ θ0 - d) θ))) 2 :=
      (hc_θ (ρ θ0 - d)).continuousAt.eventually (lt_mem_nhds hval_lo)
    have hhi_ev : ∀ᶠ θ in nhds θ0, (f (stereoNorth (polarE2 (ρ θ0 + d) θ))) 2 < 0 :=
      (hc_θ (ρ θ0 + d)).continuousAt.eventually (gt_mem_nhds hval_hi)
    obtain ⟨δθ, hδθ_pos, hδθ⟩ := Metric.eventually_nhds_iff.mp (hlo_ev.and hhi_ev)
    refine ⟨δθ, hδθ_pos, fun θ hθ => ?_⟩
    obtain ⟨h1, h2⟩ := hδθ hθ
    have hgt : ρ θ0 - d < ρ θ := by
      by_contra hle; push Not at hle
      have := hrho_strictAnti θ (hρ_mem θ) hlo_mem (lt_of_le_of_ne hle (fun heq => by
        rw [← heq, hρ_zero θ] at h1; linarith))
      dsimp only at this; rw [hρ_zero θ] at this; linarith
    have hlt : ρ θ < ρ θ0 + d := by
      by_contra hge; push Not at hge
      have := hrho_strictAnti θ hhi_mem (hρ_mem θ) (lt_of_le_of_ne hge (fun heq => by
        rw [heq, hρ_zero θ] at h2; linarith))
      dsimp only at this; rw [hρ_zero θ] at this; linarith
    rw [Real.dist_eq, abs_lt]
    have hd_lt : d < η := by
      have : d ≤ η / 2 := min_le_right _ _; linarith
    constructor <;> linarith
  -- Every p ∈ sphere2 with (f p) 2 = 0 is of the form stereoNorth (polarE2 r θ) with r ∈ [(9 / 10 :
  -- ℝ), (11 / 10 : ℝ)]
  have hGamma_char : ∀ p ∈ sphere2, (f p) 2 = 0 →
      ∃ r ∈ Set.Icc (9 / 10 : ℝ) (11 / 10 : ℝ), ∃ θ : ℝ, p = stereoNorth (polarE2 r θ) := by
    intro p hp hfp2
    rcases sphere2_cover p hp with ⟨_, w, hw2, rfl⟩ | ⟨_, w, hw_half, rfl⟩
    · obtain ⟨θ, hθ⟩ := exists_polarE2 w
      rw [← hθ] at hfp2 ⊢
      refine ⟨‖w‖, ⟨?_, ?_⟩, θ, rfl⟩
      · by_contra hlt; push Not at hlt
        have := hfp2_pos_le ‖w‖ θ (norm_nonneg w) hlt.le; linarith
      · by_contra hgt; push Not at hgt
        have := hfp2_neg_ge ‖w‖ θ hgt.le hw2; linarith
    · exfalso; have := hfp2_neg_south w hw_half; linarith
  exact ⟨ρ, hρ_cont, hρ_mem, hρ_zero, hGamma_char⟩

lemma part3_step2_model_bounds {k : ℕ} (hk : 2 ≤ k) {r : ℝ}
    (hr : r ∈ Set.Icc (9 / 10 : ℝ) (11 / 10)) (θ : ℝ) :
    let u_r := mkE2 (Real.cos θ) (Real.sin θ)
    let u_θ := mkE2 (-r * Real.sin θ) (r * Real.cos θ)
    let p := stereoNorth (polarE2 r θ)
    let a0 := fderiv ℝ (spherePowerMap k ∘ stereoNorth) (polarE2 r θ) u_r
    let b0 := fderiv ℝ (spherePowerMap k ∘ stereoNorth) (polarE2 r θ) u_θ
    let c0 := mkE3 (-(spherePowerMap k p) 0) (-(spherePowerMap k p) 1) 0
    ‖c0‖ = 2 * r ^ k / (1 + r ^ (2 * k)) ∧
    ‖a0‖ ≤ p3B0 k ∧ ‖b0‖ ≤ p3B0 k ∧ ‖c0‖ ≤ p3B0 k ∧
    det3 a0 b0 c0 ≤ -p3DetMin k := by
  intro u_r u_θ p a0 b0 c0
  have hk1 : 1 ≤ k := by omega
  have hr0 : 0 ≤ r := by linarith [hr.1]
  have hden_ne : (1 + r ^ (2 * k) : ℝ) ≠ 0 := by positivity
  obtain ⟨ha0_val, hb0_val⟩ := spherePowerMap_polar_derivs k hk1 r θ
  have hc0_norm : ‖c0‖ = 2 * r ^ k / (1 + r ^ (2 * k)) := by
    have hsq : ‖c0‖ ^ 2 = (2 * r ^ k / (1 + r ^ (2 * k))) ^ 2 := by
      rw [norm_sq_E3]
      simp only [c0, p, spherePowerMap_stereoNorth_polar, mkE3_zero, mkE3_one, mkE3_two]
      have hsc := Real.cos_sq_add_sin_sq ((k : ℝ) * θ)
      field_simp [hden_ne]; nlinarith
    nlinarith [norm_nonneg c0, show 0 ≤ 2 * r ^ k / (1 + r ^ (2 * k)) by positivity]
  have hc0_le : ‖c0‖ ≤ p3B0 k := by
    rw [hc0_norm]
    have h1 : 2 * r ^ k / (1 + r ^ (2 * k)) ≤ 2 * r ^ k :=
      div_le_self (by positivity) (by linarith [pow_nonneg hr0 (2 * k)])
    have h2 : r ^ k ≤ (11 / 10 : ℝ) ^ (2 * k) :=
      (pow_le_pow_left₀ hr0 hr.2 k).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    dsimp [p3B0]
    nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1,
      show (0 : ℝ) ≤ (11 / 10 : ℝ) ^ (2 * k) by positivity]
  have ha0_le : ‖a0‖ ≤ p3B0 k := by
    have hsq : ‖a0‖ ^ 2 = (2 * (k : ℝ) * r ^ (k - 1) / (1 + r ^ (2 * k))) ^ 2 := by
      rw [norm_sq_E3]; dsimp [a0, u_r]; rw [ha0_val]
      simp only [mkE3_zero, mkE3_one, mkE3_two]
      have hsin2 : Real.sin ((k : ℝ) * θ) ^ 2 = 1 - Real.cos ((k : ℝ) * θ) ^ 2 := by
        linarith [Real.cos_sq_add_sin_sq ((k : ℝ) * θ)]
      have hrp : (r ^ (2 * k - 1)) ^ 2 = (r ^ (k - 1)) ^ 2 * r ^ (2 * k) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
      have hnum : (2 * (k : ℝ) * r ^ (k - 1) * (1 - r ^ (2 * k)) * Real.cos ((k : ℝ) * θ) /
          (1 + r ^ (2 * k)) ^ 2) ^ 2 +
          (2 * (k : ℝ) * r ^ (k - 1) * (1 - r ^ (2 * k)) * Real.sin ((k : ℝ) * θ) /
          (1 + r ^ (2 * k)) ^ 2) ^ 2 +
          (-4 * (k : ℝ) * r ^ (2 * k - 1) / (1 + r ^ (2 * k)) ^ 2) ^ 2 =
          (4 * (k : ℝ) ^ 2 * (r ^ (k - 1)) ^ 2 * (1 - r ^ (2 * k)) ^ 2 *
            (Real.cos ((k : ℝ) * θ) ^ 2 + Real.sin ((k : ℝ) * θ) ^ 2) +
            16 * (k : ℝ) ^ 2 * (r ^ (2 * k - 1)) ^ 2) / (1 + r ^ (2 * k)) ^ 4 := by
        field_simp [hden_ne]; ring
      rw [hnum, hsin2, hrp]; field_simp [hden_ne]; ring
    have hnorm : ‖a0‖ = 2 * (k : ℝ) * r ^ (k - 1) / (1 + r ^ (2 * k)) := by
      nlinarith [norm_nonneg a0,
        show 0 ≤ 2 * (k : ℝ) * r ^ (k - 1) / (1 + r ^ (2 * k)) by positivity]
    rw [hnorm]
    have h1 : 2 * (k : ℝ) * r ^ (k - 1) / (1 + r ^ (2 * k)) ≤ 2 * (k : ℝ) * r ^ (k - 1) :=
      div_le_self (by positivity) (by linarith [pow_nonneg hr0 (2 * k)])
    have h2 : r ^ (k - 1) ≤ (11 / 10 : ℝ) ^ (2 * k) :=
      (pow_le_pow_left₀ hr0 hr.2 (k - 1)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    dsimp [p3B0]
    nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1,
      show (0 : ℝ) ≤ (11 / 10 : ℝ) ^ (2 * k) by positivity]
  have hb0_le : ‖b0‖ ≤ p3B0 k := by
    have hsq : ‖b0‖ ^ 2 = (2 * (k : ℝ) * r ^ k / (1 + r ^ (2 * k))) ^ 2 := by
      rw [norm_sq_E3]; dsimp [b0, u_θ]; rw [hb0_val]
      simp only [mkE3_zero, mkE3_one, mkE3_two]
      have hnum : (-2 * (k : ℝ) * r ^ k * Real.sin ((k : ℝ) * θ) / (1 + r ^ (2 * k))) ^ 2 +
          (2 * (k : ℝ) * r ^ k * Real.cos ((k : ℝ) * θ) / (1 + r ^ (2 * k))) ^ 2 + 0 ^ 2 =
          (4 * (k : ℝ) ^ 2 * (r ^ k) ^ 2 *
            (Real.sin ((k : ℝ) * θ) ^ 2 + Real.cos ((k : ℝ) * θ) ^ 2)) / (1 + r ^ (2 * k)) ^ 2 := by
        field_simp [hden_ne]; ring
      rw [hnum, Real.sin_sq_add_cos_sq]; field_simp [hden_ne]; ring
    have hnorm : ‖b0‖ = 2 * (k : ℝ) * r ^ k / (1 + r ^ (2 * k)) := by
      nlinarith [norm_nonneg b0, show 0 ≤ 2 * (k : ℝ) * r ^ k / (1 + r ^ (2 * k)) by positivity]
    rw [hnorm]
    have h1 : 2 * (k : ℝ) * r ^ k / (1 + r ^ (2 * k)) ≤ 2 * (k : ℝ) * r ^ k :=
      div_le_self (by positivity) (by linarith [pow_nonneg hr0 (2 * k)])
    have h2 : r ^ k ≤ (11 / 10 : ℝ) ^ (2 * k) :=
      (pow_le_pow_left₀ hr0 hr.2 k).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    dsimp [p3B0]
    nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1,
      show (0 : ℝ) ≤ (11 / 10 : ℝ) ^ (2 * k) by positivity]
  have hdet0 : det3 a0 b0 c0 = -16 * (k : ℝ) ^ 2 * r ^ (4 * k - 1) / (1 + r ^ (2 * k)) ^ 4 := by
    dsimp [a0, b0, c0, p, u_r, u_θ]
    rw [ha0_val, hb0_val, spherePowerMap_stereoNorth_polar]
    simp only [det3, Matrix.det_fin_three, Matrix.of_apply, mkE3_zero, mkE3_one, mkE3_two]
    have hsin2 : Real.sin ((k : ℝ) * θ) ^ 2 = 1 - Real.cos ((k : ℝ) * θ) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq ((k : ℝ) * θ)]
    have hrpow : r ^ (2 * k - 1) * r ^ k * r ^ k = r ^ (4 * k - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [← hrpow]
    field_simp [hden_ne]
    ring_nf
    rw [hsin2]
    ring
  have hdet0_ub : det3 a0 b0 c0 ≤ -p3DetMin k := by
    rw [hdet0]
    have h1 : p3DetMin k ≤ 16 * (k : ℝ) ^ 2 * r ^ (4 * k - 1) / (1 + r ^ (2 * k)) ^ 4 := by
      dsimp [p3DetMin, p3Dk]
      have hden4 : (1 + r ^ (2 * k)) ^ 4 ≤ (1 + (11 / 10 : ℝ) ^ (2 * k)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by gcongr; exact hr.2) 4
      refine div_le_div₀ (by positivity) (by gcongr; exact hr.1) (by positivity) hden4
    rw [show -16 * (k : ℝ) ^ 2 * r ^ (4 * k - 1) / (1 + r ^ (2 * k)) ^ 4 =
      -(16 * (k : ℝ) ^ 2 * r ^ (4 * k - 1) / (1 + r ^ (2 * k)) ^ 4) by ring]
    linarith
  exact ⟨hc0_norm, ha0_le, hb0_le, hc0_le, hdet0_ub⟩

lemma stereoNorth_polar_geom {r : ℝ} (hr_pos : 0 < r) (θ : ℝ) :
    let e_r := fderiv ℝ stereoNorth (polarE2 r θ) (mkE2 (Real.cos θ) (Real.sin θ))
    let e_θ := fderiv ℝ stereoNorth (polarE2 r θ) (mkE2 (-r * Real.sin θ) (r * Real.cos θ))
    let q := stereoNorth (polarE2 r θ)
    inner ℝ e_r q = 0 ∧ inner ℝ e_θ q = 0 ∧ 0 < det3 e_r e_θ q := by
  intro e_r e_θ q
  obtain ⟨her_val, heθ_val⟩ := stereoNorth_polar_derivs r θ
  have h1r2 : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
  have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq θ]
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_E3]; dsimp [e_r, q]; rw [her_val, stereoNorth_polarE2]
    simp only [mkE3_zero, mkE3_one, mkE3_two]
    field_simp [h1r2]; ring_nf; rw [hsin2]; ring
  · rw [inner_E3]; dsimp [e_θ, q]; rw [heθ_val, stereoNorth_polarE2]
    simp only [mkE3_zero, mkE3_one, mkE3_two]; ring
  · have hval : det3 e_r e_θ q = 4 * r / (1 + r ^ 2) ^ 2 := by
      dsimp [e_r, e_θ, q]; rw [her_val, heθ_val, stereoNorth_polarE2]
      simp only [det3, Matrix.det_fin_three, Matrix.of_apply, mkE3_zero, mkE3_one, mkE3_two]
      field_simp [h1r2]; ring_nf; rw [hsin2]; ring
    rw [hval]; positivity

lemma part3_step2_norm_det {k : ℕ} (hk : 2 ≤ k) {f : E3 → E3} {U : Set E3}
    (hU_open : IsOpen U) (hB_sub : closedBall3 ⊆ U) (hf_c2 : ContDiffOn ℝ 2 f U)
    (hnorth : ∀ w ∈ Metric.closedBall (0 : E2) 2,
      ‖f (stereoNorth w) - spherePowerMap k (stereoNorth w)‖ < p3Eps k ∧
      ‖fderiv ℝ (f ∘ stereoNorth) w - fderiv ℝ (spherePowerMap k ∘ stereoNorth) w‖ < p3Eps k ∧
      ‖iteratedFDeriv ℝ 2 (f ∘ stereoNorth) w -
        iteratedFDeriv ℝ 2 (spherePowerMap k ∘ stereoNorth) w‖ < p3Eps k)
    {r : ℝ} (hr : r ∈ Set.Icc (9 / 10 : ℝ) (11 / 10)) (θ : ℝ)
    (hfp2 : (f (stereoNorth (polarE2 r θ))) 2 = 0) :
    (p3Rmin k / 2 ≤ ‖f (stereoNorth (polarE2 r θ))‖) ∧
    (det3 (fderiv ℝ f (stereoNorth (polarE2 r θ))
            (fderiv ℝ stereoNorth (polarE2 r θ) (mkE2 (Real.cos θ) (Real.sin θ))))
          (fderiv ℝ f (stereoNorth (polarE2 r θ))
            (fderiv ℝ stereoNorth (polarE2 r θ) (mkE2 (-r * Real.sin θ) (r * Real.cos θ))))
          (mkE3 (-(f (stereoNorth (polarE2 r θ))) 0) (-(f (stereoNorth (polarE2 r θ))) 1) 0) <
            0) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set Dk : ℝ := p3Dk k
  set Rmin : ℝ := p3Rmin k
  set Det_min : ℝ := p3DetMin k
  set B0 : ℝ := p3B0 k
  set eps : ℝ := p3Eps k
  have hDet_pos : 0 < Det_min := by dsimp [Det_min, p3DetMin, p3Dk]; positivity
  have hB0_pos : 0 < B0 := by dsimp [B0, p3B0]; positivity
  have heps_pos : 0 < eps := by
    dsimp [eps, p3Eps, p3Rmin, p3ZderivMin, p3DetMin, p3B0, p3Dk]
    positivity
  set g := spherePowerMap k
  have hf_diff : ∀ p ∈ U, DifferentiableAt ℝ f p := fun p hp =>
    (hf_c2.contDiffAt (hU_open.mem_nhds hp)).differentiableAt (by norm_num)
  set p := stereoNorth (polarE2 r θ)
  have hr0 : 0 ≤ r := by linarith [hr.1]
  have hmem2 : polarE2 r θ ∈ Metric.closedBall (0 : E2) 2 := by
    simp [Metric.mem_closedBall, dist_zero_right, polarE2_norm r θ hr0]; linarith [hr.2]
  have hcl0 := (hnorth _ hmem2).1
  have hcl1 := (hnorth _ hmem2).2.1
  set c0 := mkE3 (-(g p) 0) (-(g p) 1) 0
  set c := mkE3 (-(f p) 0) (-(f p) 1) 0
  set u_r := mkE2 (Real.cos θ) (Real.sin θ)
  set u_θ := mkE2 (-r * Real.sin θ) (r * Real.cos θ)
  set a := fderiv ℝ (f ∘ stereoNorth) (polarE2 r θ) u_r
  set b := fderiv ℝ (f ∘ stereoNorth) (polarE2 r θ) u_θ
  set a0 := fderiv ℝ (g ∘ stereoNorth) (polarE2 r θ) u_r
  set b0 := fderiv ℝ (g ∘ stereoNorth) (polarE2 r θ) u_θ
  obtain ⟨hc0_norm, ha0_le, hb0_le, hc0_le, hdet0_ub⟩ := part3_step2_model_bounds hk hr θ
  have hRmin_le : Rmin ≤ ‖c0‖ := by
    rw [hc0_norm]; dsimp [Rmin, Dk, p3Rmin, p3Dk]
    refine div_le_div₀ (by positivity) (by gcongr; exact hr.1) (by positivity)
      (by gcongr; exact hr.2)
  have hc_close : ‖c - c0‖ ≤ eps := by
    have hsq : ‖c - c0‖ ^ 2 ≤ ‖f p - g p‖ ^ 2 := by
      rw [norm_sq_E3, norm_sq_E3]
      simp only [c, c0, WithLp.ofLp_sub, Pi.sub_apply, mkE3_zero, mkE3_one, mkE3_two]
      nlinarith [sq_nonneg ((f p) 2 - (g p) 2)]
    have hle : ‖c - c0‖ ≤ ‖f p - g p‖ := by
      nlinarith [norm_nonneg (c - c0), norm_nonneg (f p - g p)]
    exact hle.trans hcl0.le
  have hfp_norm : ‖f p‖ = ‖c‖ := by
    have hsq : ‖f p‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [norm_sq_E3, norm_sq_E3, hfp2]; simp [c]
    nlinarith [norm_nonneg (f p), norm_nonneg c]
  have hnorm_lb : Rmin / 2 ≤ ‖f p‖ := by
    rw [hfp_norm]
    have h1 := norm_sub_norm_le c0 c; rw [norm_sub_rev] at h1
    have hepsR : eps ≤ Rmin / 8 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  refine ⟨hnorm_lb, ?_⟩
  have hur_norm : ‖u_r‖ = 1 := by
    have hsq : ‖u_r‖ ^ 2 = 1 := by rw [norm_sq_E2]; simp [u_r, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg u_r]
  have huθ_norm : ‖u_θ‖ = r := by
    have hsq : ‖u_θ‖ ^ 2 = r ^ 2 := by
      rw [norm_sq_E2]; simp only [u_θ, mkE2_zero, mkE2_one]
      have := Real.sin_sq_add_cos_sq θ; nlinarith
    nlinarith [norm_nonneg u_θ]
  have ha_eq : fderiv ℝ f p (fderiv ℝ stereoNorth (polarE2 r θ) u_r) = a := by
    dsimp [a, p]
    rw [fderiv_comp _ (hf_diff _ (hB_sub (stereoNorth_mem_closedBall3 _)))
      (stereoNorth_contDiff.differentiable (by simp) _)]
    rfl
  have hb_eq : fderiv ℝ f p (fderiv ℝ stereoNorth (polarE2 r θ) u_θ) = b := by
    dsimp [b, p]
    rw [fderiv_comp _ (hf_diff _ (hB_sub (stereoNorth_mem_closedBall3 _)))
      (stereoNorth_contDiff.differentiable (by simp) _)]
    rfl
  rw [ha_eq, hb_eq]
  have ha_close : ‖a - a0‖ ≤ 2 * eps := by
    have h1 : ‖a - a0‖ ≤ ‖fderiv ℝ (f ∘ stereoNorth) (polarE2 r θ) -
        fderiv ℝ (g ∘ stereoNorth) (polarE2 r θ)‖ * ‖u_r‖ :=
      ContinuousLinearMap.le_opNorm
        (fderiv ℝ (f ∘ stereoNorth) (polarE2 r θ) - fderiv ℝ (g ∘ stereoNorth) (polarE2 r θ)) u_r
    rw [hur_norm, mul_one] at h1; linarith
  have hb_close : ‖b - b0‖ ≤ 2 * eps := by
    have h1 : ‖b - b0‖ ≤ ‖fderiv ℝ (f ∘ stereoNorth) (polarE2 r θ) -
        fderiv ℝ (g ∘ stereoNorth) (polarE2 r θ)‖ * ‖u_θ‖ :=
      ContinuousLinearMap.le_opNorm
        (fderiv ℝ (f ∘ stereoNorth) (polarE2 r θ) - fderiv ℝ (g ∘ stereoNorth) (polarE2 r θ)) u_θ
    rw [huθ_norm] at h1
    have : r ≤ 2 := by linarith [hr.2]
    nlinarith [heps_pos]
  have hc_close2 : ‖c - c0‖ ≤ 2 * eps := by linarith
  have h2eps_le1 : 2 * eps ≤ 1 := by
    have : eps ≤ 1 / 16 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have habs := abs_det3_sub_le a b c a0 b0 c0 ha0_le hb0_le hc0_le ha_close hb_close hc_close2
    hB0_pos.le (by positivity) h2eps_le1
  have heps_det : eps ≤ Det_min / (64 * (B0 + 1) ^ 2) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hmul : 18 * (B0 + 1) ^ 2 * (2 * eps) ≤ Det_min * (36 / 64) := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * (B0 + 1) ^ 2)).mp heps_det
    linarith
  linarith [(abs_le.mp habs).2]

lemma part3_step23_inward {k : ℕ} (hk : 2 ≤ k) {f : E3 → E3} {U : Set E3}
    (hU_open : IsOpen U) (hB_sub : closedBall3 ⊆ U) (hf_c2 : ContDiffOn ℝ 2 f U)
    (hf_inj : ∀ p ∈ closedBall3, Function.Injective (fderiv ℝ f p))
    (hnorth : ∀ w ∈ Metric.closedBall (0 : E2) 2,
      ‖f (stereoNorth w) - spherePowerMap k (stereoNorth w)‖ < p3Eps k ∧
      ‖fderiv ℝ (f ∘ stereoNorth) w - fderiv ℝ (spherePowerMap k ∘ stereoNorth) w‖ < p3Eps k ∧
      ‖iteratedFDeriv ℝ 2 (f ∘ stereoNorth) w -
        iteratedFDeriv ℝ 2 (spherePowerMap k ∘ stereoNorth) w‖ < p3Eps k)
    (hGamma_char : ∀ p ∈ sphere2, (f p) 2 = 0 →
      ∃ r ∈ Set.Icc (9 / 10 : ℝ) (11 / 10), ∃ θ : ℝ, p = stereoNorth (polarE2 r θ)) :
    ∀ p ∈ sphere2, (f p) 2 = 0 →
      (p3Rmin k / 2 ≤ ‖f p‖) ∧
      ((0 < (clmToMat (fderiv ℝ f p)).det → inner ℝ (invFDerivVec f p (-(f p))) p < 0) ∧
       ((clmToMat (fderiv ℝ f p)).det < 0 → inner ℝ (invFDerivVec f p (f p)) p < 0)) := by
  intro p hp hfp2
  obtain ⟨r, hr, θ, rfl⟩ := hGamma_char p hp hfp2
  obtain ⟨hnorm_lb, hdet_neg⟩ := part3_step2_norm_det hk hU_open hB_sub hf_c2 hnorth hr θ hfp2
  refine ⟨hnorm_lb, ?_⟩
  set e_r := fderiv ℝ stereoNorth (polarE2 r θ) (mkE2 (Real.cos θ) (Real.sin θ))
  set e_θ := fderiv ℝ stereoNorth (polarE2 r θ) (mkE2 (-r * Real.sin θ) (r * Real.cos θ))
  set q := stereoNorth (polarE2 r θ)
  have hneg_fp : mkE3 (-(f q) 0) (-(f q) 1) 0 = -(f q) := by
    ext j; fin_cases j <;> simp [hfp2]
  rw [hneg_fp] at hdet_neg
  have hr_pos : 0 < r := by linarith [hr.1]
  obtain ⟨her_perp, heθ_perp, hdet_base⟩ := stereoNorth_polar_geom hr_pos θ
  change 0 < det3 e_r e_θ q at hdet_base
  have hq_norm : ‖q‖ = 1 := stereoNorth_norm _
  have hdet_rel : (clmToMat (fderiv ℝ f q)).det *
      (inner ℝ (invFDerivVec f q (-(f q))) q * det3 e_r e_θ q) < 0 := by
    rw [← det3_eq_inner_det e_r e_θ q _ her_perp heθ_perp hq_norm, ← det3_clm,
      fderiv_invFDerivVec (hf_inj q (stereoNorth_mem_closedBall3 _))]
    exact hdet_neg
  constructor
  · intro hd_pos
    have hAC : 0 < (clmToMat (fderiv ℝ f q)).det * det3 e_r e_θ q := mul_pos hd_pos hdet_base
    nlinarith
  · intro hd_neg
    have hlin : invFDerivVec f q (-(f q)) = -invFDerivVec f q (f q) := by
      simp [invFDerivVec]
    rw [hlin, inner_neg_left] at hdet_rel
    have hAC : (clmToMat (fderiv ℝ f q)).det * det3 e_r e_θ q < 0 :=
      mul_neg_of_neg_of_pos hd_neg hdet_base
    nlinarith

lemma part3_det_const_sign {f : E3 → E3} {U : Set E3}
    (hU_open : IsOpen U) (hB_sub : closedBall3 ⊆ U) (hf_c2 : ContDiffOn ℝ 2 f U)
    (hf_inj : ∀ p ∈ closedBall3, Function.Injective (fderiv ℝ f p)) :
    (∀ p ∈ closedBall3, 0 < (clmToMat (fderiv ℝ f p)).det) ∨
    (∀ p ∈ closedBall3, (clmToMat (fderiv ℝ f p)).det < 0) := by
  have hdet_cont : ContinuousOn (fun p => (clmToMat (fderiv ℝ f p)).det) closedBall3 := by
    have hfd := (hf_c2.continuousOn_fderiv_of_isOpen hU_open (by norm_num)).mono hB_sub
    have hmat : ContinuousOn (fun p => clmToMat (fderiv ℝ f p)) closedBall3 :=
      continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b =>
        (contDiff_coord_E3 a).continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ E3 (e3Basis b)).continuous.comp_continuousOn hfd)
    exact continuous_id.matrix_det.comp_continuousOn hmat
  have hdet_ne : ∀ p ∈ closedBall3, (clmToMat (fderiv ℝ f p)).det ≠ 0 := fun p hp =>
    (clm_inj_iff_det_ne_zero _).mp (hf_inj p hp)
  have h0_mem : (0 : E3) ∈ closedBall3 := by simp [closedBall3]
  rcases lt_or_gt_of_ne (hdet_ne 0 h0_mem) with hneg | hpos
  · right; intro p hp
    by_contra hge; push Not at hge
    have hgt : 0 < (clmToMat (fderiv ℝ f p)).det := lt_of_le_of_ne hge (Ne.symm (hdet_ne p hp))
    have hseg : ContinuousOn (fun t : ℝ => (clmToMat (fderiv ℝ f (t • p))).det) (Set.Icc 0 1) :=
      hdet_cont.comp (continuousOn_id.smul continuousOn_const) (fun t ht => by
        simp only [closedBall3, Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg ht.1]
        have hp1 : ‖p‖ ≤ 1 := by
          simpa [closedBall3, Metric.mem_closedBall, dist_zero_right] using hp
        nlinarith [ht.2, norm_nonneg p])
    have hmem : (0 : ℝ) ∈ Set.Icc ((clmToMat (fderiv ℝ f ((0 : ℝ) • p))).det)
        ((clmToMat (fderiv ℝ f ((1 : ℝ) • p))).det) := by
      simp only [zero_smul, one_smul]; exact ⟨hneg.le, hgt.le⟩
    obtain ⟨t0, ht0, ht0_eq⟩ := intermediate_value_Icc zero_le_one hseg hmem
    have ht0_mem : t0 • p ∈ closedBall3 := by
      simp only [closedBall3, Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg ht0.1]
      have hp1 : ‖p‖ ≤ 1 := by simpa [closedBall3, Metric.mem_closedBall, dist_zero_right] using hp
      nlinarith [ht0.2, norm_nonneg p]
    exact hdet_ne (t0 • p) ht0_mem ht0_eq
  · left; intro p hp
    by_contra hle; push Not at hle
    have hlt : (clmToMat (fderiv ℝ f p)).det < 0 := lt_of_le_of_ne hle (hdet_ne p hp)
    have hseg : ContinuousOn (fun t : ℝ => (clmToMat (fderiv ℝ f (t • p))).det) (Set.Icc 0 1) :=
      hdet_cont.comp (continuousOn_id.smul continuousOn_const) (fun t ht => by
        simp only [closedBall3, Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg ht.1]
        have hp1 : ‖p‖ ≤ 1 := by
          simpa [closedBall3, Metric.mem_closedBall, dist_zero_right] using hp
        nlinarith [ht.2, norm_nonneg p])
    have hmem : (0 : ℝ) ∈ Set.Icc ((clmToMat (fderiv ℝ f ((1 : ℝ) • p))).det)
        ((clmToMat (fderiv ℝ f ((0 : ℝ) • p))).det) := by
      simp only [zero_smul, one_smul]; exact ⟨hlt.le, hpos.le⟩
    obtain ⟨t0, ht0, ht0_eq⟩ := intermediate_value_Icc' zero_le_one hseg hmem
    have ht0_mem : t0 • p ∈ closedBall3 := by
      simp only [closedBall3, Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg ht0.1]
      have hp1 : ‖p‖ ≤ 1 := by simpa [closedBall3, Metric.mem_closedBall, dist_zero_right] using hp
      nlinarith [ht0.2, norm_nonneg p]
    exact hdet_ne (t0 • p) ht0_mem ht0_eq

lemma part3_caseA_ray_family {k : ℕ} {f : E3 → E3} {U : Set E3} {δ : ℝ} {K L : NNReal}
    {ρ : ℝ → ℝ}
    (hU_open : IsOpen U) (hB_sub : closedBall3 ⊆ U) (hf_c2 : ContDiffOn ℝ 2 f U)
    (hf_inj : ∀ p ∈ closedBall3, Function.Injective (fderiv ℝ f p))
    (hδ_pos : 0 < δ) (hBext_sub : Metric.closedBall (0 : E3) (1 + 2 * δ) ⊆ U)
    (hBext_inj : ∀ p ∈ Metric.closedBall (0 : E3) (1 + 2 * δ), Function.Injective (fderiv ℝ f p))
    (hK_pos : 0 < (K : ℝ)) (hL_pos : 0 < (L : ℝ))
    (hbd : ∀ p ∈ Metric.closedBall (0 : E3) (1 + δ), ∀ w : E3, ‖invFDerivVec f p w‖ ≤ K * ‖w‖)
    (hlip : ∀ p1 ∈ Metric.closedBall (0 : E3) (1 + δ), ∀ p2 ∈ Metric.closedBall (0 : E3) (1 + δ),
      ∀ w : E3, ‖invFDerivVec f p1 w - invFDerivVec f p2 w‖ ≤ L * ‖w‖ * ‖p1 - p2‖)
    (hρ_cont : Continuous ρ) (hρ_zero : ∀ θ, (f (stereoNorth (polarE2 (ρ θ) θ))) 2 = 0)
    (hGamma_inward : ∀ p ∈ sphere2, (f p) 2 = 0 →
      (p3Rmin k / 2 ≤ ‖f p‖) ∧
      ((0 < (clmToMat (fderiv ℝ f p)).det → inner ℝ (invFDerivVec f p (-(f p))) p < 0) ∧
       ((clmToMat (fderiv ℝ f p)).det < 0 → inner ℝ (invFDerivVec f p (f p)) p < 0)))
    (hdet_pos : ∀ p ∈ closedBall3, 0 < (clmToMat (fderiv ℝ f p)).det) :
    let Γ : ℝ → E3 := fun θ => stereoNorth (polarE2 (ρ θ) θ)
    let RΓ : ℝ → ℝ := fun θ => ‖f (Γ θ)‖
    let uΓ : ℝ → E3 := fun θ => (‖f (Γ θ)‖⁻¹) • f (Γ θ)
    ∃ ray : ℝ → ℝ → E3,
      (∀ θ, ray θ 0 = Γ θ) ∧
      (∀ θ, ∀ s ∈ Set.Icc (0 : ℝ) (RΓ θ), ray θ s ∈ closedBall3) ∧
      (∀ θ, ∀ s ∈ Set.Ioc (0 : ℝ) (RΓ θ), ‖ray θ s‖ < 1) ∧
      (∀ θ, ∀ s ∈ Set.Icc (0 : ℝ) (RΓ θ),
        HasDerivWithinAt (ray θ) (invFDerivVec f (ray θ s) (-uΓ θ)) (Set.Icc 0 (RΓ θ)) s) ∧
      (∀ θ, ray θ (RΓ θ) = ray 0 (RΓ 0)) := by
  set Rmin : ℝ := p3Rmin k
  have hRmin_pos : 0 < Rmin := by dsimp [Rmin, p3Rmin, p3Dk]; positivity
  have hf_cont : ContinuousOn f closedBall3 := (hf_c2.continuousOn).mono hB_sub
  set Δt : ℝ := δ / (2 * (K : ℝ))
  have hΔt_pos : 0 < Δt := by positivity
  -- One-step invariance: starting at p0 ∈ closedBall3 with f p0 = R • u (‖u‖ = 1, u 2 = 0, R > 0),
  -- any ODE solution on [0, τ] (τ ≤ R) stays strictly inside B³ on (0, τ]!
  have hstep_inward : ∀ {p0 u : E3} {R τ : ℝ} {α : ℝ → E3},
      p0 ∈ closedBall3 → ‖u‖ = 1 → u 2 = 0 → 0 < R → 0 ≤ τ → τ ≤ R →
      f p0 = R • u → α 0 = p0 →
      (∀ s ∈ Set.Icc (0 : ℝ) τ, α s ∈ Metric.closedBall (0 : E3) (1 + δ)) →
      (∀ s ∈ Set.Icc (0 : ℝ) τ,
        HasDerivWithinAt α (invFDerivVec f (α s) (-u)) (Set.Icc 0 τ) s) →
      ∀ s ∈ Set.Ioc (0 : ℝ) τ, ‖α s‖ < 1 := by
    intro p0 u R τ α hp0 hu hu2 hR hτ0 hτR hfp0 hα0 hstay hd
    have hf_eq : ∀ s ∈ Set.Icc (0 : ℝ) τ, f (α s) = (R - s) • u := fun s hs => by
      have := f_comp_ode_eq hU_open hBext_sub hf_c2 hBext_inj hδ_pos hτ0 hstay hd s hs
      rw [this, hα0, hfp0, smul_neg, sub_smul]; abel
    have hα_cont : ContinuousOn α (Set.Icc 0 τ) := fun s hs => (hd s hs).continuousWithinAt
    have hnorm_deriv : ∀ s ∈ Set.Icc (0 : ℝ) τ,
        HasDerivWithinAt (fun t => ‖α t‖ ^ 2) (2 * inner ℝ (α s) (invFDerivVec f (α s) (-u)))
          (Set.Icc 0 τ) s := fun s hs => by
      have h1 := (hd s hs).inner ℝ (hd s hs)
      have h2 : (fun t => ‖α t‖ ^ 2) = fun t => inner ℝ (α t) (α t) := by
        funext t; rw [real_inner_self_eq_norm_sq]
      rw [h2]
      refine h1.congr_deriv ?_
      rw [real_inner_comm (invFDerivVec f (α s) (-u))]; ring
    -- At s = 0, if ‖p0‖ = 1 then derivative of ‖α‖² is strictly negative, so ‖α‖ < 1 on small (0,
    -- η)
    have hsmall_lt : ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Set.Ioc (0 : ℝ) (min η τ), ‖α s‖ < 1 := by
      by_cases hτ_eq : τ = 0
      · refine ⟨1, one_pos, fun s hs => ?_⟩
        rw [hτ_eq, min_eq_right zero_le_one] at hs; linarith [hs.1, hs.2]
      · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτ_eq)
        by_cases hp0_lt : ‖p0‖ < 1
        · have hnhds : {s | ‖α s‖ < 1} ∈ nhdsWithin 0 (Set.Icc 0 τ) :=
            (hα_cont 0 ⟨le_rfl, hτ0⟩).norm (Iio_mem_nhds (by change ‖α 0‖ < 1; rwa [hα0]))
          rw [Metric.mem_nhdsWithin_iff] at hnhds
          obtain ⟨η, hη_pos, hη⟩ := hnhds
          refine ⟨η / 2, half_pos hη_pos, fun s hs => ?_⟩
          have hdist : dist s 0 < η := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2.trans (min_le_left _ _)]
          exact hη ⟨hdist, ⟨hs.1.le, hs.2.trans (min_le_right _ _)⟩⟩
        · have hp0_eq : ‖p0‖ = 1 := le_antisymm
            (by simpa [closedBall3, Metric.mem_closedBall, dist_zero_right] using hp0)
            (not_lt.mp hp0_lt)
          have hp0_sph : p0 ∈ sphere2 := by
            simpa [sphere2, Metric.mem_sphere, dist_zero_right] using hp0_eq
          have hfp0_2 : (f p0) 2 = 0 := by rw [hfp0]; simp [hu2]
          have hinw := (hGamma_inward p0 hp0_sph hfp0_2).2.1 (hdet_pos p0 hp0)
          have hlin : invFDerivVec f p0 (-(f p0)) = R • invFDerivVec f p0 (-u) := by
            rw [hfp0, ← smul_neg]; simp [invFDerivVec]
          rw [hlin, inner_smul_left, RCLike.conj_to_real] at hinw
          have hderiv0_neg : 2 * inner ℝ (α 0) (invFDerivVec f (α 0) (-u)) < 0 := by
            rw [hα0, real_inner_comm]; nlinarith
          have hd0 := hnorm_deriv 0 ⟨le_rfl, hτ0⟩
          rw [hasDerivWithinAt_iff_tendsto_slope] at hd0
          have hev := hd0 (gt_mem_nhds hderiv0_neg)
          rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hev
          obtain ⟨η, hη_pos, hη⟩ := hev
          refine ⟨η / 2, half_pos hη_pos, fun s hs => ?_⟩
          have hs_ne : s ≠ 0 := hs.1.ne'
          have hdist : dist s 0 < η := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2.trans (min_le_left _ _)]
          have hsl : slope (fun t => ‖α t‖ ^ 2) 0 s < 0 :=
            hη ⟨hdist, ⟨⟨hs.1.le, hs.2.trans (min_le_right _ _)⟩, hs_ne⟩⟩
          rw [slope_def_field, sub_zero, hα0, hp0_eq, one_pow, div_neg_iff] at hsl
          have hsq_lt : ‖α s‖ ^ 2 < 1 := by
            rcases hsl with ⟨_, hneg⟩ | ⟨hneg, _⟩
            · linarith [hs.1]
            · linarith
          nlinarith [norm_nonneg (α s)]
    by_contra hnot
    push Not at hnot
    obtain ⟨s_bad, hs_bad, hbad_ge⟩ := hnot
    let Bad := {s ∈ Set.Ioc (0 : ℝ) τ | 1 ≤ ‖α s‖}
    have hBad_ne : Bad.Nonempty := ⟨s_bad, hs_bad, hbad_ge⟩
    obtain ⟨η, hη_pos, hη⟩ := hsmall_lt
    have hBad_lb : ∀ s ∈ Bad, min η τ ≤ s := fun s hs => by
      by_contra hlt; push Not at hlt
      linarith [hη s ⟨hs.1.1, hlt.le⟩, hs.2]
    set s1 := sInf Bad
    have hs1_pos : 0 < s1 := lt_of_lt_of_le (lt_min hη_pos (lt_of_lt_of_le hs_bad.1 hs_bad.2))
      (le_csInf hBad_ne hBad_lb)
    have hs1_le : s1 ≤ τ := (csInf_le ⟨0, fun s hs => hs.1.1.le⟩
      (show s_bad ∈ Bad from ⟨hs_bad, hbad_ge⟩)).trans hs_bad.2
    have hs1_mem : s1 ∈ Set.Icc (0 : ℝ) τ := ⟨hs1_pos.le, hs1_le⟩
    have hlt_before : ∀ s ∈ Set.Ioo (0 : ℝ) s1, ‖α s‖ < 1 := fun s hs => by
      by_contra hge; push Not at hge
      exact not_lt.mpr (csInf_le ⟨0, fun x hx => hx.1.1.le⟩
        (show s ∈ Bad from ⟨⟨hs.1, hs.2.le.trans hs1_le⟩, hge⟩)) hs.2
    have hs1_norm : ‖α s1‖ = 1 := by
      apply le_antisymm
      · have hcl : s1 ∈ closure (Set.Ioo (0 : ℝ) s1) := by
          rw [closure_Ioo (ne_of_lt hs1_pos)]; exact ⟨hs1_pos.le, le_rfl⟩
        have hsub : Set.Ioo (0 : ℝ) s1 ⊆ Set.Icc (0 : ℝ) τ :=
          fun x hx => ⟨hx.1.le, hx.2.le.trans hs1_le⟩
        have hmaps : Set.MapsTo (fun x => ‖α x‖) (Set.Ioo 0 s1) (Set.Iic 1) :=
          fun x hx => (hlt_before x hx).le
        have := ((hα_cont s1 hs1_mem).norm.mono hsub).mem_closure hcl hmaps
        rwa [isClosed_Iic.closure_eq] at this
      · by_contra hlt; push Not at hlt
        have hnhds : {s | ‖α s‖ < 1} ∈ nhdsWithin s1 (Set.Icc 0 τ) :=
          (hα_cont s1 hs1_mem).norm (Iio_mem_nhds hlt)
        rw [Metric.mem_nhdsWithin_iff] at hnhds
        obtain ⟨ζ, hζ_pos, hζ⟩ := hnhds
        obtain ⟨x0, hx0_B, hx0_lt⟩ := exists_lt_of_csInf_lt hBad_ne (lt_add_of_pos_right s1 hζ_pos)
        have hx0_ge : s1 ≤ x0 := csInf_le ⟨0, fun y hy => hy.1.1.le⟩ hx0_B
        have hdist : dist x0 s1 < ζ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx0_ge)]; linarith
        have hlt1 : ‖α x0‖ < 1 := hζ ⟨hdist, ⟨hx0_B.1.1.le, hx0_B.1.2⟩⟩
        linarith [hx0_B.2]
    -- At s1, α s1 ∈ Γ, so ‖f (α s1)‖ ≥ Rmin/2 > 0, so R - s1 > 0, so derivative of ‖α‖² at s1 is <
    -- 0!
    have hs1_sph : α s1 ∈ sphere2 := by
      simpa [sphere2, Metric.mem_sphere, dist_zero_right] using hs1_norm
    have hs1_ball : α s1 ∈ closedBall3 := by
      simpa [closedBall3, Metric.mem_closedBall, dist_zero_right] using hs1_norm.le
    have hfs1_2 : (f (α s1)) 2 = 0 := by rw [hf_eq s1 hs1_mem]; simp [hu2]
    obtain ⟨hfs1_norm, hinw1, _⟩ := hGamma_inward (α s1) hs1_sph hfs1_2
    have hRs1_pos : 0 < R - s1 := by
      have h1 : ‖f (α s1)‖ = |R - s1| := by
        rw [hf_eq s1 hs1_mem, norm_smul, Real.norm_eq_abs, hu, mul_one]
      have hle : 0 ≤ R - s1 := by linarith [hs1_le, hτR]
      rw [abs_of_nonneg hle] at h1; linarith
    have hinw_s1 := hinw1 (hdet_pos (α s1) hs1_ball)
    have hlin1 : invFDerivVec f (α s1) (-(f (α s1))) = (R - s1) • invFDerivVec f (α s1) (-u) := by
      rw [hf_eq s1 hs1_mem, ← smul_neg]; simp [invFDerivVec]
    rw [hlin1, inner_smul_left, RCLike.conj_to_real] at hinw_s1
    have hderiv1_neg : 2 * inner ℝ (α s1) (invFDerivVec f (α s1) (-u)) < 0 := by
      rw [real_inner_comm]; nlinarith
    -- Yet ‖α s‖² < 1 = ‖α s1‖² for s ∈ (0, s1) forces derivative ≥ 0!
    have hd1 := hnorm_deriv s1 hs1_mem
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd1
    have hev := hd1 (gt_mem_nhds hderiv1_neg)
    rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨ζ, hζ_pos, hζ⟩ := hev
    set s_test := s1 - min (s1 / 2) (ζ / 2)
    have hs_test_pos : 0 < s_test := by
      have : min (s1 / 2) (ζ / 2) ≤ s1 / 2 := min_le_left _ _; linarith
    have hs_test_lt : s_test < s1 := by
      have : 0 < min (s1 / 2) (ζ / 2) := lt_min (half_pos hs1_pos) (half_pos hζ_pos); linarith
    have hdist : dist s_test s1 < ζ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_test_lt)]
      have : min (s1 / 2) (ζ / 2) ≤ ζ / 2 := min_le_right _ _; linarith
    have hsl : slope (fun t => ‖α t‖ ^ 2) s1 s_test < 0 :=
      hζ ⟨hdist, ⟨⟨hs_test_pos.le, hs_test_lt.le.trans hs1_le⟩, hs_test_lt.ne⟩⟩
    have hlt_sq : ‖α s_test‖ ^ 2 < ‖α s1‖ ^ 2 := by
      rw [hs1_norm, one_pow]
      have := hlt_before s_test ⟨hs_test_pos, hs_test_lt⟩
      nlinarith [norm_nonneg (α s_test)]
    rw [slope_def_field] at hsl
    have hpos_sl : 0 < (‖α s_test‖ ^ 2 - ‖α s1‖ ^ 2) / (s_test - s1) :=
      div_pos_of_neg_of_neg (by linarith) (by linarith)
    linarith
  -- Global ray ODE existence by chaining m steps of length ≤ Δt!
  have hglobal_ray : ∀ (m : ℕ) (p0 u : E3) (R : ℝ),
      p0 ∈ closedBall3 → ‖u‖ = 1 → u 2 = 0 → 0 < R → R ≤ (m : ℝ) * Δt → f p0 = R • u →
      ∃ α : ℝ → E3, α 0 = p0 ∧
        (∀ s ∈ Set.Icc (0 : ℝ) R, α s ∈ closedBall3) ∧
        (∀ s ∈ Set.Ioc (0 : ℝ) R, ‖α s‖ < 1) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) R,
          HasDerivWithinAt α (invFDerivVec f (α s) (-u)) (Set.Icc 0 R) s) := by
    intro m
    induction m with
    | zero =>
      intro _ _ R _ _ _ hR hR0 _
      simp at hR0; linarith
    | succ m ih =>
      intro p0 u R hp0 hu hu2 hR hRm hfp0
      by_cases hR_small : R ≤ Δt
      · obtain ⟨α, hα0, hstay, hd⟩ := exists_local_ray_ode hδ_pos hK_pos hbd hlip hp0
          (by rw [norm_neg, hu]) hR.le hR_small
        have hstrict := hstep_inward hp0 hu hu2 hR hR.le le_rfl hfp0 hα0 hstay hd
        refine ⟨α, hα0, fun s hs => ?_, hstrict, hd⟩
        by_cases hs0 : s = 0
        · rwa [hs0, hα0]
        · have := hstrict s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩
          simpa [closedBall3, Metric.mem_closedBall, dist_zero_right] using this.le
      · push Not at hR_small
        obtain ⟨α1, hα10, hstay1, hd1⟩ := exists_local_ray_ode hδ_pos hK_pos hbd hlip hp0
          (by rw [norm_neg, hu]) hΔt_pos.le le_rfl
        have hstrict1 := hstep_inward hp0 hu hu2 hR hΔt_pos.le hR_small.le hfp0 hα10 hstay1 hd1
        have hmid_ball : α1 Δt ∈ closedBall3 := by
          have := hstrict1 Δt ⟨hΔt_pos, le_rfl⟩
          simpa [closedBall3, Metric.mem_closedBall, dist_zero_right] using this.le
        have hf_mid : f (α1 Δt) = (R - Δt) • u := by
          have := f_comp_ode_eq hU_open hBext_sub hf_c2 hBext_inj hδ_pos hΔt_pos.le hstay1 hd1 Δt
            ⟨hΔt_pos.le, le_rfl⟩
          rw [this, hα10, hfp0, smul_neg, sub_smul]; abel
        have hRm' : R - Δt ≤ (m : ℝ) * Δt := by push_cast at hRm; linarith
        obtain ⟨α2, hα20, hball2, hstrict2, hd2⟩ :=
          ih (α1 Δt) u (R - Δt) hmid_ball hu hu2 (by linarith) hRm' hf_mid
        let α : ℝ → E3 := fun s => if s ≤ Δt then α1 s else α2 (s - Δt)
        have hα_left : ∀ s ≤ Δt, α s = α1 s := fun s hs => if_pos hs
        have hα_right : ∀ s ≥ Δt, α s = α2 (s - Δt) := fun s hs => by
          dsimp [α]; split_ifs with h
          · have heq : s = Δt := le_antisymm h hs
            rw [heq, sub_self, hα20]
          · rfl
        refine ⟨α, by simp [α, hΔt_pos.le, hα10], ?_, ?_, ?_⟩
        · intro s hs
          by_cases hle : s ≤ Δt
          · rw [hα_left s hle]
            by_cases hs0 : s = 0
            · rwa [hs0, hα10]
            · have := hstrict1 s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hle⟩
              simpa [closedBall3, Metric.mem_closedBall, dist_zero_right] using this.le
          · push Not at hle
            rw [hα_right s hle.le]
            exact hball2 (s - Δt) ⟨by linarith, by linarith [hs.2]⟩
        · intro s hs
          by_cases hle : s ≤ Δt
          · rw [hα_left s hle]; exact hstrict1 s ⟨hs.1, hle⟩
          · push Not at hle
            rw [hα_right s hle.le]
            exact hstrict2 (s - Δt) ⟨by linarith, by linarith [hs.2]⟩
        · intro s hs
          by_cases hlt : s < Δt
          · have hmem_nhds : Set.Icc (0 : ℝ) Δt ∈ nhdsWithin s (Set.Icc 0 R) :=
              Filter.mem_of_superset
                (Filter.inter_mem self_mem_nhdsWithin
                  (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)))
                (fun t ht => ⟨ht.1.1, ht.2.le⟩)
            have h1 := (hd1 s ⟨hs.1, hlt.le⟩).congr_of_eventuallyEq
              (Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt))
                fun t ht => hα_left t ht.le)
              (hα_left s hlt.le)
            rw [hα_left s hlt.le]
            exact h1.mono_of_mem_nhdsWithin hmem_nhds
          · push Not at hlt
            by_cases hgt : Δt < s
            · have hshift : HasDerivWithinAt (fun t => α2 (t - Δt))
                  (invFDerivVec f (α2 (s - Δt)) (-u)) (Set.Icc Δt R) s := by
                have hsub_d : HasDerivWithinAt (fun t : ℝ => t - Δt) 1 (Set.Icc Δt R) s := by
                  simpa using (hasDerivWithinAt_id s (Set.Icc Δt R)).sub_const Δt
                have hmaps : Set.MapsTo (fun t : ℝ => t - Δt) (Set.Icc Δt R) (Set.Icc 0 (R - Δt)) :=
                  fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
                exact ((hd2 (s - Δt) ⟨by linarith, by linarith [hs.2]⟩).scomp s hsub_d
                  hmaps).congr_deriv (one_smul ℝ _)
              have hmem_nhds : Set.Icc Δt R ∈ nhdsWithin s (Set.Icc 0 R) :=
                Filter.mem_of_superset
                  (Filter.inter_mem self_mem_nhdsWithin
                    (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)))
                  (fun t ht => ⟨ht.2.le, ht.1.2⟩)
              have h2 := hshift.congr_of_eventuallyEq
                (Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt))
                  fun t ht => hα_right t ht.le)
                (hα_right s hgt.le)
              rw [hα_right s hgt.le]
              exact h2.mono_of_mem_nhdsWithin hmem_nhds
            · have hseq : s = Δt := le_antisymm (not_lt.mp hgt) hlt
              subst hseq
              have hL_d : HasDerivWithinAt α (invFDerivVec f (α Δt) (-u)) (Set.Icc 0 Δt) Δt := by
                rw [hα_left Δt le_rfl]
                exact (hd1 Δt ⟨hΔt_pos.le, le_rfl⟩).congr (fun t ht => hα_left t ht.2)
                  (hα_left Δt le_rfl)
              have hR_d : HasDerivWithinAt α (invFDerivVec f (α Δt) (-u)) (Set.Icc Δt R) Δt := by
                have hsub_d : HasDerivWithinAt (fun t : ℝ => t - Δt) 1 (Set.Icc Δt R) Δt := by
                  simpa using (hasDerivWithinAt_id Δt (Set.Icc Δt R)).sub_const Δt
                have hmaps : Set.MapsTo (fun t : ℝ => t - Δt) (Set.Icc Δt R) (Set.Icc 0 (R - Δt)) :=
                  fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
                have h2 : HasDerivWithinAt (fun t => α2 (t - Δt))
                    (invFDerivVec f (α2 (Δt - Δt)) (-u)) (Set.Icc Δt R) Δt :=
                  (HasDerivWithinAt.scomp (h := fun t : ℝ => t - Δt) Δt
                    (hd2 (Δt - Δt) ⟨by linarith, by linarith⟩) hsub_d hmaps).congr_deriv
                    (one_smul ℝ _)
                rw [sub_self] at h2
                rw [hα_left Δt le_rfl, ← hα20]
                exact h2.congr (fun t ht => hα_right t ht.1) (by rw [hα_right Δt le_rfl, sub_self])
              have hunion : Set.Icc (0 : ℝ) Δt ∪ Set.Icc Δt R = Set.Icc 0 R :=
                Set.Icc_union_Icc_eq_Icc hΔt_pos.le hR_small.le
              rw [← hunion]
              exact hL_d.union hR_d
  -- Wait: fix the tiny `hlt` branch in `hglobal_ray` above cleanly:
  -- For every θ, build the global ray α_θ from Γ(θ) to f⁻¹(0) ∩ B³!
  let Γ : ℝ → E3 := fun θ => stereoNorth (polarE2 (ρ θ) θ)
  have hΓ_cont : Continuous Γ := by
    have h1 : Continuous (fun θ => polarE2 (ρ θ) θ) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
      fin_cases j
      · exact hρ_cont.mul Real.continuous_cos
      · exact hρ_cont.mul Real.continuous_sin
    exact stereoNorth_contDiff.continuous.comp h1
  have hΓ_sph : ∀ θ, Γ θ ∈ sphere2 := fun θ => by
    simp [sphere2, Γ, stereoNorth_norm]
  have hΓ_ball : ∀ θ, Γ θ ∈ closedBall3 := fun θ => stereoNorth_mem_closedBall3 _
  have hΓ_f2 : ∀ θ, (f (Γ θ)) 2 = 0 := fun θ => hρ_zero θ
  have hΓ_fnorm : ∀ θ, Rmin / 2 ≤ ‖f (Γ θ)‖ := fun θ => (hGamma_inward (Γ θ) (hΓ_sph θ) (hΓ_f2 θ)).1
  let uΓ : ℝ → E3 := fun θ => (‖f (Γ θ)‖⁻¹) • f (Γ θ)
  let RΓ : ℝ → ℝ := fun θ => ‖f (Γ θ)‖
  have hRΓ_pos : ∀ θ, 0 < RΓ θ := fun θ => by linarith [hΓ_fnorm θ]
  have huΓ_norm : ∀ θ, ‖uΓ θ‖ = 1 := fun θ => by
    dsimp [uΓ]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hRΓ_pos θ)),
      inv_mul_cancel₀ (hRΓ_pos θ).ne']
  have huΓ_2 : ∀ θ, (uΓ θ) 2 = 0 := fun θ => by dsimp [uΓ]; simp [hΓ_f2 θ]
  have hfΓ_eq : ∀ θ, f (Γ θ) = RΓ θ • uΓ θ := fun θ => by
    dsimp [RΓ, uΓ]; rw [smul_smul, mul_inv_cancel₀ (hRΓ_pos θ).ne', one_smul]
  have hray_ex : ∀ θ : ℝ, ∃ α : ℝ → E3, α 0 = Γ θ ∧
      (∀ s ∈ Set.Icc (0 : ℝ) (RΓ θ), α s ∈ closedBall3) ∧
      (∀ s ∈ Set.Ioc (0 : ℝ) (RΓ θ), ‖α s‖ < 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) (RΓ θ),
        HasDerivWithinAt α (invFDerivVec f (α s) (-uΓ θ)) (Set.Icc 0 (RΓ θ)) s) := fun θ => by
    obtain ⟨m, hm⟩ := exists_nat_gt (RΓ θ / Δt)
    have hm' : RΓ θ ≤ (m : ℝ) * Δt := by
      have := (div_lt_iff₀ hΔt_pos).mp hm; linarith
    exact hglobal_ray m (Γ θ) (uΓ θ) (RΓ θ) (hΓ_ball θ) (huΓ_norm θ) (huΓ_2 θ) (hRΓ_pos θ) hm'
      (hfΓ_eq θ)
  let ray : ℝ → ℝ → E3 := fun θ => (hray_ex θ).choose
  have hray0 : ∀ θ, ray θ 0 = Γ θ := fun θ => (hray_ex θ).choose_spec.1
  have hray_ball : ∀ θ, ∀ s ∈ Set.Icc (0 : ℝ) (RΓ θ), ray θ s ∈ closedBall3 :=
    fun θ => (hray_ex θ).choose_spec.2.1
  have hray_strict : ∀ θ, ∀ s ∈ Set.Ioc (0 : ℝ) (RΓ θ), ‖ray θ s‖ < 1 :=
    fun θ => (hray_ex θ).choose_spec.2.2.1
  have hray_d : ∀ θ, ∀ s ∈ Set.Icc (0 : ℝ) (RΓ θ),
      HasDerivWithinAt (ray θ) (invFDerivVec f (ray θ s) (-uΓ θ)) (Set.Icc 0 (RΓ θ)) s :=
    fun θ => (hray_ex θ).choose_spec.2.2.2
  have hray_end_zero : ∀ θ, f (ray θ (RΓ θ)) = 0 := fun θ => by
    have hstay : ∀ s ∈ Set.Icc (0 : ℝ) (RΓ θ), ray θ s ∈ Metric.closedBall (0 : E3) (1 + δ) :=
      fun s hs => Metric.closedBall_subset_closedBall (by linarith) (hray_ball θ s hs)
    have := f_comp_ode_eq hU_open hBext_sub hf_c2 hBext_inj hδ_pos (hRΓ_pos θ).le hstay
      (hray_d θ) (RΓ θ) ⟨(hRΓ_pos θ).le, le_rfl⟩
    rw [this, hray0 θ, hfΓ_eq θ, smul_neg, add_neg_cancel]
  -- Endpoint map endPt θ = ray θ (RΓ θ) is continuous on ℝ!
  let endPt : ℝ → E3 := fun θ => ray θ (RΓ θ)
  have hRΓ_cont : Continuous RΓ := (hf_cont.comp_continuous hΓ_cont hΓ_ball).norm
  have huΓ_cont : Continuous uΓ :=
    (hRΓ_cont.inv₀ fun θ => (hRΓ_pos θ).ne').smul (hf_cont.comp_continuous hΓ_cont hΓ_ball)
  have hend_cont : Continuous endPt := by
    rw [Metric.continuous_iff]
    intro θ0 η hη
    set M_exp := Real.exp ((L : ℝ) * (RΓ θ0 + 1))
    have hM_pos : 0 < M_exp := Real.exp_pos _
    -- Continuity of Γ, uΓ, RΓ at θ0
    have h1 := Metric.continuous_iff.mp hΓ_cont θ0 (η / (6 * M_exp)) (by positivity)
    have h2 := Metric.continuous_iff.mp huΓ_cont θ0
      (η * (L : ℝ) / (6 * (K : ℝ) * M_exp)) (by positivity)
    have h3 := Metric.continuous_iff.mp hRΓ_cont θ0 (min 1 (η / (6 * (K : ℝ)))) (by positivity)
    obtain ⟨d1, hd1_p, hd1⟩ := h1
    obtain ⟨d2, hd2_p, hd2⟩ := h2
    obtain ⟨d3, hd3_p, hd3⟩ := h3
    refine ⟨min (min d1 d2) d3, lt_min (lt_min hd1_p hd2_p) hd3_p, fun θ hθ => ?_⟩
    have hθ1 : dist (Γ θ) (Γ θ0) < η / (6 * M_exp) :=
      hd1 θ (hθ.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have hθ2 : dist (uΓ θ) (uΓ θ0) < η * (L : ℝ) / (6 * (K : ℝ) * M_exp) :=
      hd2 θ (hθ.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hθ3 : dist (RΓ θ) (RΓ θ0) < min 1 (η / (6 * (K : ℝ))) :=
      hd3 θ (hθ.trans_le (min_le_right _ _))
    set τ := min (RΓ θ) (RΓ θ0)
    have hτ_nn : 0 ≤ τ := le_min (hRΓ_pos θ).le (hRΓ_pos θ0).le
    have hτ_le1 : τ ≤ RΓ θ := min_le_left _ _
    have hτ_le2 : τ ≤ RΓ θ0 := min_le_right _ _
    have hstay1 : ∀ s ∈ Set.Icc (0 : ℝ) τ, ray θ s ∈ Metric.closedBall (0 : E3) (1 + δ) :=
      fun s hs => Metric.closedBall_subset_closedBall (by linarith)
        (hray_ball θ s ⟨hs.1, hs.2.trans hτ_le1⟩)
    have hstay2 : ∀ s ∈ Set.Icc (0 : ℝ) τ, ray θ0 s ∈ Metric.closedBall (0 : E3) (1 + δ) :=
      fun s hs => Metric.closedBall_subset_closedBall (by linarith)
        (hray_ball θ0 s ⟨hs.1, hs.2.trans hτ_le2⟩)
    have hgron := ode_gronwall_bound hL_pos hbd hlip hτ_nn
      (by rw [norm_neg, huΓ_norm θ]) hstay1 hstay2
      (fun s hs => (hray_d θ s ⟨hs.1, hs.2.trans hτ_le1⟩).mono (Set.Icc_subset_Icc_right hτ_le1))
      (fun s hs => (hray_d θ0 s ⟨hs.1, hs.2.trans hτ_le2⟩).mono (Set.Icc_subset_Icc_right hτ_le2))
      τ ⟨hτ_nn, le_rfl⟩
    rw [hray0 θ, hray0 θ0] at hgron
    have hneg_diff : ‖-uΓ θ - -uΓ θ0‖ = ‖uΓ θ - uΓ θ0‖ := by
      rw [show -uΓ θ - -uΓ θ0 = -(uΓ θ - uΓ θ0) by abel, norm_neg]
    rw [hneg_diff] at hgron
    have hexp_le : Real.exp ((L : ℝ) * τ) ≤ M_exp :=
      Real.exp_le_exp.mpr (by nlinarith [hτ_le2, hL_pos])
    have hgron_lt : ‖ray θ τ - ray θ0 τ‖ < η / 3 := by
      rw [dist_eq_norm] at hθ1 hθ2
      have hA : ‖Γ θ - Γ θ0‖ * M_exp < η / 6 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * M_exp)).mp hθ1; linarith
      have hB : ((K : ℝ) * ‖uΓ θ - uΓ θ0‖ / (L : ℝ)) * M_exp < η / 6 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * (K : ℝ) * M_exp)).mp hθ2
        rw [div_mul_eq_mul_div, div_lt_iff₀ hL_pos]; linarith
      have hC : (‖Γ θ - Γ θ0‖ + (K : ℝ) * ‖uΓ θ - uΓ θ0‖ / (L : ℝ)) * Real.exp ((L : ℝ) * τ) ≤
          (‖Γ θ - Γ θ0‖ + (K : ℝ) * ‖uΓ θ - uΓ θ0‖ / (L : ℝ)) * M_exp :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      linarith
    -- Tail MVT bound on the longer ray from τ to max(RΓ θ, RΓ θ0)
    have htail : ∀ (φ : ℝ) (s1 s2 : ℝ), s1 ∈ Set.Icc (0 : ℝ) (RΓ φ) → s2 ∈ Set.Icc (0 : ℝ) (RΓ φ) →
        ‖ray φ s1 - ray φ s2‖ ≤ (K : ℝ) * |s1 - s2| := fun φ s1 s2 hs1 hs2 => by
      have hdbd : ∀ t ∈ Set.Icc (0 : ℝ) (RΓ φ), ‖invFDerivVec f (ray φ t) (-uΓ φ)‖ ≤ (K : ℝ) :=
        fun t ht => by
          have :=
            hbd (ray φ t) (Metric.closedBall_subset_closedBall (by linarith) (hray_ball φ t ht))
            (-uΓ φ)
          rwa [norm_neg, huΓ_norm φ, mul_one] at this
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (hray_d φ) hdbd
        (convex_Icc 0 (RΓ φ)) hs2 hs1
      simpa [Real.norm_eq_abs] using this
    have ht1 : ‖ray θ (RΓ θ) - ray θ τ‖ ≤ (K : ℝ) * |RΓ θ - RΓ θ0| := by
      have h1 := htail θ (RΓ θ) τ ⟨(hRΓ_pos θ).le, le_rfl⟩ ⟨hτ_nn, hτ_le1⟩
      have h2 : |RΓ θ - τ| ≤ |RΓ θ - RΓ θ0| := by
        dsimp [τ]; rcases le_total (RΓ θ) (RΓ θ0) with h | h
        · rw [min_eq_left h, sub_self, abs_zero]; exact abs_nonneg _
        · rw [min_eq_right h]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
    have ht2 : ‖ray θ0 τ - ray θ0 (RΓ θ0)‖ ≤ (K : ℝ) * |RΓ θ - RΓ θ0| := by
      have h1 := htail θ0 τ (RΓ θ0) ⟨hτ_nn, hτ_le2⟩ ⟨(hRΓ_pos θ0).le, le_rfl⟩
      have h2 : |τ - RΓ θ0| ≤ |RΓ θ - RΓ θ0| := by
        dsimp [τ]; rcases le_total (RΓ θ) (RΓ θ0) with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h, sub_self, abs_zero]; exact abs_nonneg _
      exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
    have hKdiff : (K : ℝ) * |RΓ θ - RΓ θ0| < η / 6 := by
      have hlt : |RΓ θ - RΓ θ0| < η / (6 * (K : ℝ)) :=
        (Real.dist_eq _ _ ▸ hθ3).trans_le (min_le_right _ _)
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * (K : ℝ))).mp hlt; linarith
    rw [dist_eq_norm]
    have htri : ‖endPt θ - endPt θ0‖ ≤
        ‖ray θ (RΓ θ) - ray θ τ‖ + ‖ray θ τ - ray θ0 τ‖ + ‖ray θ0 τ - ray θ0 (RΓ θ0)‖ := by
      have hrew : endPt θ - endPt θ0 =
          (ray θ (RΓ θ) - ray θ τ) + (ray θ τ - ray θ0 τ) + (ray θ0 τ - ray θ0 (RΓ θ0)) := by
        dsimp [endPt]; abel
      rw [hrew]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  -- Every zero p ∈ f⁻¹(0) ∩ closedBall3 is isolated (local injectivity of C¹ map with invertible
  -- fderiv)!
  have hzero_isolated : ∀ p ∈ closedBall3, f p = 0 →
      ∃ η > 0, ∀ q ∈ closedBall3, ‖q - p‖ < η → f q = 0 → q = p := by
    intro p hp hfp
    have hstrict : HasStrictFDerivAt f (fderiv ℝ f p) p :=
      (hf_c2.contDiffAt (hU_open.mem_nhds (hB_sub hp))).hasStrictFDerivAt (by norm_num)
    -- Use HasStrictFDerivAt directly: ‖f q - f p - Df p (q - p)‖ ≤ (1 / (2K)) * ‖q - p‖!
    have hinv_bd : ∀ v : E3, ‖v‖ ≤ (K : ℝ) * ‖fderiv ℝ f p v‖ := fun v => by
      have h1 : v = invFDerivVec f p (fderiv ℝ f p v) := by
        apply hf_inj p hp
        rw [fderiv_invFDerivVec (hf_inj p hp)]
      conv_lhs => rw [h1]
      exact hbd p (Metric.closedBall_subset_closedBall (by linarith) hp) (fderiv ℝ f p v)
    have ho := hstrict.isLittleO
    rw [Asymptotics.isLittleO_iff] at ho
    have hev := ho (show (0 : ℝ) < 1 / (2 * (K : ℝ)) by positivity)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨η, hη_pos, hη⟩ := hev
    refine ⟨η, hη_pos, fun q hq hqp hfq => ?_⟩
    have hdist : dist (q, p) (p, p) < η := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]; exact hqp
    have hle := hη hdist
    simp only [hfp, hfq, sub_zero, zero_sub, norm_neg] at hle
    have h1 := hinv_bd (q - p)
    have h2 : ‖q - p‖ ≤ (K : ℝ) * (1 / (2 * (K : ℝ)) * ‖q - p‖) := by
      have := mul_le_mul_of_nonneg_left hle K.coe_nonneg; linarith
    have h3 : (K : ℝ) * (1 / (2 * (K : ℝ)) * ‖q - p‖) = ‖q - p‖ / 2 := by
      field_simp [hK_pos.ne']
    rw [h3] at h2
    have hqp0 : ‖q - p‖ = 0 := by linarith [norm_nonneg (q - p)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hqp0)
  -- Therefore endPt is CONSTANT on connected ℝ!
  have hend_const : ∀ θ : ℝ, endPt θ = endPt 0 := by
    let S := {θ : ℝ | endPt θ = endPt 0}
    have hS_closed : IsClosed S := isClosed_eq hend_cont continuous_const
    have hS_open : IsOpen S := by
      rw [Metric.isOpen_iff]
      intro θ0 hθ0
      obtain ⟨η, hη_pos, hη⟩ := hzero_isolated (endPt θ0)
        (hray_ball θ0 (RΓ θ0) ⟨(hRΓ_pos θ0).le, le_rfl⟩) (hray_end_zero θ0)
      obtain ⟨d, hd_pos, hd⟩ := Metric.continuous_iff.mp hend_cont θ0 η hη_pos
      refine ⟨d, hd_pos, fun θ hθ => ?_⟩
      have hdist : ‖endPt θ - endPt θ0‖ < η := by rw [← dist_eq_norm]; exact hd θ hθ
      have heq := hη (endPt θ) (hray_ball θ (RΓ θ) ⟨(hRΓ_pos θ).le, le_rfl⟩) hdist
        (hray_end_zero θ)
      exact heq.trans hθ0
    have hclopen : IsClopen S := ⟨hS_closed, hS_open⟩
    have hne : S.Nonempty := ⟨0, rfl⟩
    have huniv : S = Set.univ := (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
    intro θ
    have hmemS : θ ∈ S := by rw [huniv]; trivial
    exact hmemS
  -- Find two distinct angles θ1, θ2 with Γ θ1 ≠ Γ θ2 and uΓ θ1 = uΓ θ2 = mkE3 1 0 0!
  exact ⟨ray, hray0, hray_ball, hray_strict, hray_d, hend_const⟩

lemma part3_caseA_det_pos {k : ℕ} (hk : 2 ≤ k) {f : E3 → E3} {U : Set E3} {δ : ℝ} {K L : NNReal}
    {ρ : ℝ → ℝ}
    (hU_open : IsOpen U) (hB_sub : closedBall3 ⊆ U) (hf_c2 : ContDiffOn ℝ 2 f U)
    (hf_inj : ∀ p ∈ closedBall3, Function.Injective (fderiv ℝ f p))
    (hδ_pos : 0 < δ) (hBext_sub : Metric.closedBall (0 : E3) (1 + 2 * δ) ⊆ U)
    (hBext_inj : ∀ p ∈ Metric.closedBall (0 : E3) (1 + 2 * δ), Function.Injective (fderiv ℝ f p))
    (hK_pos : 0 < (K : ℝ)) (hL_pos : 0 < (L : ℝ))
    (hbd : ∀ p ∈ Metric.closedBall (0 : E3) (1 + δ), ∀ w : E3, ‖invFDerivVec f p w‖ ≤ K * ‖w‖)
    (hlip : ∀ p1 ∈ Metric.closedBall (0 : E3) (1 + δ), ∀ p2 ∈ Metric.closedBall (0 : E3) (1 + δ),
      ∀ w : E3, ‖invFDerivVec f p1 w - invFDerivVec f p2 w‖ ≤ L * ‖w‖ * ‖p1 - p2‖)
    (hnorth : ∀ w ∈ Metric.closedBall (0 : E2) 2,
      ‖f (stereoNorth w) - spherePowerMap k (stereoNorth w)‖ < p3Eps k ∧
      ‖fderiv ℝ (f ∘ stereoNorth) w - fderiv ℝ (spherePowerMap k ∘ stereoNorth) w‖ < p3Eps k ∧
      ‖iteratedFDeriv ℝ 2 (f ∘ stereoNorth) w -
        iteratedFDeriv ℝ 2 (spherePowerMap k ∘ stereoNorth) w‖ < p3Eps k)
    (hρ_cont : Continuous ρ)
    (hρ_mem : ∀ θ, ρ θ ∈ Set.Icc (9 / 10 : ℝ) (11 / 10))
    (hρ_zero : ∀ θ, (f (stereoNorth (polarE2 (ρ θ) θ))) 2 = 0)
    (hGamma_inward : ∀ p ∈ sphere2, (f p) 2 = 0 →
      (p3Rmin k / 2 ≤ ‖f p‖) ∧
      ((0 < (clmToMat (fderiv ℝ f p)).det → inner ℝ (invFDerivVec f p (-(f p))) p < 0) ∧
       ((clmToMat (fderiv ℝ f p)).det < 0 → inner ℝ (invFDerivVec f p (f p)) p < 0)))
    (hdet_pos : ∀ p ∈ closedBall3, 0 < (clmToMat (fderiv ℝ f p)).det) : False := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set Dk : ℝ := p3Dk k
  set Rmin : ℝ := p3Rmin k
  have hRmin_pos : 0 < Rmin := by dsimp [Rmin, p3Rmin, p3Dk]; positivity
  set g := spherePowerMap k
  have hf_cont : ContinuousOn f closedBall3 := (hf_c2.continuousOn).mono hB_sub
  let Γ : ℝ → E3 := fun θ => stereoNorth (polarE2 (ρ θ) θ)
  let RΓ : ℝ → ℝ := fun θ => ‖f (Γ θ)‖
  let uΓ : ℝ → E3 := fun θ => (‖f (Γ θ)‖⁻¹) • f (Γ θ)
  have hΓ_cont : Continuous Γ := by
    have h1 : Continuous (fun θ => polarE2 (ρ θ) θ) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
      fin_cases j
      · exact hρ_cont.mul Real.continuous_cos
      · exact hρ_cont.mul Real.continuous_sin
    exact stereoNorth_contDiff.continuous.comp h1
  have hΓ_sph : ∀ θ, Γ θ ∈ sphere2 := fun θ => by
    simp [sphere2, Γ, stereoNorth_norm]
  have hΓ_ball : ∀ θ, Γ θ ∈ closedBall3 := fun θ => stereoNorth_mem_closedBall3 _
  have hΓ_f2 : ∀ θ, (f (Γ θ)) 2 = 0 := fun θ => hρ_zero θ
  have hΓ_fnorm : ∀ θ, Rmin / 2 ≤ ‖f (Γ θ)‖ := fun θ => (hGamma_inward (Γ θ) (hΓ_sph θ) (hΓ_f2 θ)).1
  have hRΓ_pos : ∀ θ, 0 < RΓ θ := fun θ => by linarith [hΓ_fnorm θ]
  obtain ⟨ray, hray0, hray_ball, hray_strict, hray_d, hend_const⟩ :=
    part3_caseA_ray_family hU_open hB_sub hf_c2 hf_inj hδ_pos hBext_sub hBext_inj hK_pos hL_pos
      hbd hlip hρ_cont hρ_zero hGamma_inward hdet_pos
  let endPt : ℝ → E3 := fun θ => ray θ (RΓ θ)
  have hfind_angle : ∀ c : ℝ, (k : ℝ) * c = 0 ∨ (k : ℝ) * c = 2 * Real.pi →
      ∃ θ ∈ Set.Icc (c - Real.pi / (4 * (k : ℝ))) (c + Real.pi / (4 * (k : ℝ))),
        uΓ θ = mkE3 1 0 0 := by
    intro c hc
    set a := c - Real.pi / (4 * (k : ℝ))
    set b := c + Real.pi / (4 * (k : ℝ))
    have hab : a ≤ b := by
      dsimp [a, b]
      have : 0 < Real.pi / (4 * (k : ℝ)) := by positivity
      linarith
    have hfg_close : ∀ θ : ℝ, ‖f (Γ θ) - g (Γ θ)‖ < Rmin / 8 := fun θ => by
      have hmem2 : polarE2 (ρ θ) θ ∈ Metric.closedBall (0 : E2) 2 := by
        simp only [Metric.mem_closedBall, dist_zero_right]
        rw [polarE2_norm _ _ (by linarith [(hρ_mem θ).1])]
        linarith [(hρ_mem θ).2]
      exact (hnorth _ hmem2).1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hg_R : ∀ θ : ℝ, Rmin ≤ 2 * (ρ θ) ^ k / (1 + (ρ θ) ^ (2 * k)) := fun θ => by
      have hρ_pos : 0 < ρ θ := by linarith [(hρ_mem θ).1]
      dsimp [Rmin, Dk, p3Rmin, p3Dk]
      refine div_le_div₀ (by positivity) (by gcongr; exact (hρ_mem θ).1) (by positivity)
        (by gcongr; exact (hρ_mem θ).2)
    have hsin_a : Real.sin ((k : ℝ) * a) = -(Real.sqrt 2 / 2) := by
      have h1 : (k : ℝ) * a = (k : ℝ) * c - Real.pi / 4 := by dsimp [a]; field_simp [hk_pos.ne']
      rw [h1]
      rcases hc with h0 | h2pi
      · rw [h0, zero_sub, Real.sin_neg, Real.sin_pi_div_four]
      · rw [h2pi, show 2 * Real.pi - Real.pi / 4 = -(Real.pi / 4) + 2 * Real.pi by ring,
          Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_four]
    have hsin_b : Real.sin ((k : ℝ) * b) = Real.sqrt 2 / 2 := by
      have h1 : (k : ℝ) * b = (k : ℝ) * c + Real.pi / 4 := by dsimp [b]; field_simp [hk_pos.ne']
      rw [h1]
      rcases hc with h0 | h2pi
      · rw [h0, zero_add, Real.sin_pi_div_four]
      · rw [h2pi, add_comm, Real.sin_add_two_pi, Real.sin_pi_div_four]
    have hsqrt2 : (1 : ℝ) / 2 < Real.sqrt 2 / 2 := by
      have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have hfa_neg : (f (Γ a)) 1 < 0 := by
      have hcl : |(f (Γ a)) 1 - (g (Γ a)) 1| < Rmin / 8 :=
        (abs_coord_le_norm_E3 (f (Γ a) - g (Γ a)) 1).trans_lt (hfg_close a)
      have hg1 : (g (Γ a)) 1 = (2 * (ρ a) ^ k / (1 + (ρ a) ^ (2 * k))) *
        Real.sin ((k : ℝ) * a) := by
        dsimp [g, Γ]; rw [spherePowerMap_stereoNorth_polar]; simp only [mkE3_one]; ring
      rw [hg1, hsin_a] at hcl
      have hR := hg_R a; nlinarith [(abs_lt.mp hcl).2]
    have hfb_pos : 0 < (f (Γ b)) 1 := by
      have hcl : |(f (Γ b)) 1 - (g (Γ b)) 1| < Rmin / 8 :=
        (abs_coord_le_norm_E3 (f (Γ b) - g (Γ b)) 1).trans_lt (hfg_close b)
      have hg1 : (g (Γ b)) 1 = (2 * (ρ b) ^ k / (1 + (ρ b) ^ (2 * k))) *
        Real.sin ((k : ℝ) * b) := by
        dsimp [g, Γ]; rw [spherePowerMap_stereoNorth_polar]; simp only [mkE3_one]; ring
      rw [hg1, hsin_b] at hcl
      have hR := hg_R b; nlinarith [(abs_lt.mp hcl).1]
    have hc1 : ContinuousOn (fun θ => (f (Γ θ)) 1) (Set.Icc a b) :=
      ((contDiff_coord_E3 1).continuous.comp (hf_cont.comp_continuous hΓ_cont hΓ_ball)).continuousOn
    obtain ⟨θ, hθ, hfθ1⟩ := intermediate_value_Icc hab hc1 ⟨hfa_neg.le, hfb_pos.le⟩
    dsimp only at hfθ1
    have hcos_lb : 1 / 2 ≤ Real.cos ((k : ℝ) * θ) := by
      have hshift : ∃ t ∈ Set.Icc (-Real.pi / 4) (Real.pi / 4),
          Real.cos ((k : ℝ) * θ) = Real.cos t := by
        refine ⟨(k : ℝ) * (θ - c), ⟨?_, ?_⟩, ?_⟩
        · have : a - c = -(Real.pi / (4 * (k : ℝ))) := by dsimp [a]; ring
          have hle : -(Real.pi / (4 * (k : ℝ))) ≤ θ - c := by linarith [hθ.1]
          have := mul_le_mul_of_nonneg_left hle hk_pos.le
          field_simp [hk_pos.ne'] at this ⊢; linarith
        · have hle : θ - c ≤ Real.pi / (4 * (k : ℝ)) := by dsimp [b] at hθ; linarith [hθ.2]
          have := mul_le_mul_of_nonneg_left hle hk_pos.le
          field_simp [hk_pos.ne'] at this ⊢; linarith
        · rcases hc with h0 | h2pi
          · congr 1; linarith
          · rw [show (k : ℝ) * θ = (k : ℝ) * (θ - c) + 2 * Real.pi by linarith,
              Real.cos_add_two_pi]
      obtain ⟨t, ht, hct⟩ := hshift
      rw [hct]
      have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos t := by
        rcases le_total 0 t with ht0 | ht0
        · exact Real.strictAntiOn_cos.antitoneOn ⟨ht0, ht.2.trans (by linarith [Real.pi_pos])⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ht.2
        · rw [← Real.cos_neg t]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨neg_nonneg.mpr ht0, by linarith [ht.1, Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [ht.1])
      rw [Real.cos_pi_div_four] at hcos_ge; linarith
    have hfθ0_pos : 0 < (f (Γ θ)) 0 := by
      have hcl : |(f (Γ θ)) 0 - (g (Γ θ)) 0| < Rmin / 8 :=
        (abs_coord_le_norm_E3 (f (Γ θ) - g (Γ θ)) 0).trans_lt (hfg_close θ)
      have hg0 : (g (Γ θ)) 0 = (2 * (ρ θ) ^ k / (1 + (ρ θ) ^ (2 * k))) *
        Real.cos ((k : ℝ) * θ) := by
        dsimp [g, Γ]; rw [spherePowerMap_stereoNorth_polar]; simp only [mkE3_zero]; ring
      rw [hg0] at hcl
      have hR := hg_R θ; nlinarith [(abs_lt.mp hcl).1]
    refine ⟨θ, hθ, ?_⟩
    have hnorm_eq : ‖f (Γ θ)‖ = (f (Γ θ)) 0 := by
      have hsq : ‖f (Γ θ)‖ ^ 2 = ((f (Γ θ)) 0) ^ 2 := by
        rw [norm_sq_E3, hfθ1, hΓ_f2 θ]; ring
      nlinarith [norm_nonneg (f (Γ θ)), hfθ0_pos]
    ext j; fin_cases j
    · change ‖f (Γ θ)‖⁻¹ * (f (Γ θ)) 0 = 1
      rw [hnorm_eq, inv_mul_cancel₀ hfθ0_pos.ne']
    · change ‖f (Γ θ)‖⁻¹ * (f (Γ θ)) 1 = 0
      rw [hfθ1, mul_zero]
    · change ‖f (Γ θ)‖⁻¹ * (f (Γ θ)) 2 = 0
      rw [hΓ_f2 θ, mul_zero]
  obtain ⟨θ1, hθ1, hu1⟩ := hfind_angle 0 (Or.inl (mul_zero _))
  obtain ⟨θ2, hθ2, hu2⟩ := hfind_angle (2 * Real.pi / (k : ℝ))
    (Or.inr (by field_simp [hk_pos.ne']))
  have hΓ_ne : Γ θ1 ≠ Γ θ2 := by
    intro heq
    -- First show stereoNorth is injective so polarE2 (ρ θ1) θ1 = polarE2 (ρ θ2) θ2
    have hpol : polarE2 (ρ θ1) θ1 = polarE2 (ρ θ2) θ2 := by
      have h1 : ∀ w : E2, mkE2 ((stereoNorth w) 0 / (1 + (stereoNorth w) 2))
          ((stereoNorth w) 1 / (1 + (stereoNorth w) 2)) = w := fun w => by
        have hp : 0 < 1 + (w 0 ^ 2 + w 1 ^ 2) := by positivity
        ext j; fin_cases j
        · change (2 * w 0 / (1 + (w 0 ^ 2 + w 1 ^ 2))) /
            (1 + (1 - (w 0 ^ 2 + w 1 ^ 2)) / (1 + (w 0 ^ 2 + w 1 ^ 2))) = w 0
          field_simp [hp.ne']; ring
        · change (2 * w 1 / (1 + (w 0 ^ 2 + w 1 ^ 2))) /
            (1 + (1 - (w 0 ^ 2 + w 1 ^ 2)) / (1 + (w 0 ^ 2 + w 1 ^ 2))) = w 1
          field_simp [hp.ne']; ring
      have := congr_arg (fun p : E3 => mkE2 (p 0 / (1 + p 2)) (p 1 / (1 + p 2))) heq
      simpa [Γ, h1] using this
    have hρ_eq : ρ θ1 = ρ θ2 := by
      have := congr_arg norm hpol
      rwa [polarE2_norm _ _ (by linarith [(hρ_mem θ1).1]),
        polarE2_norm _ _ (by linarith [(hρ_mem θ2).1])] at this
    have hρ1_pos : 0 < ρ θ1 := by linarith [(hρ_mem θ1).1]
    have hcos_eq : Real.cos θ1 = Real.cos θ2 := by
      have := congr_arg (fun w : E2 => w 0) hpol
      simp only [polarE2, mkE2_zero, hρ_eq] at this
      exact mul_left_cancel₀ (by linarith [(hρ_mem θ2).1] : ρ θ2 ≠ 0) this
    have hsin_eq : Real.sin θ1 = Real.sin θ2 := by
      have := congr_arg (fun w : E2 => w 1) hpol
      simp only [polarE2, mkE2_one, hρ_eq] at this
      exact mul_left_cancel₀ (by linarith [(hρ_mem θ2).1] : ρ θ2 ≠ 0) this
    have hdiff_pos : 0 < θ2 - θ1 := by
      have h1 : θ1 ≤ Real.pi / (4 * (k : ℝ)) := by linarith [hθ1.2]
      have h2 : 2 * Real.pi / (k : ℝ) - Real.pi / (4 * (k : ℝ)) ≤ θ2 := hθ2.1
      have h3 : 0 < 6 * Real.pi / (4 * (k : ℝ)) := by positivity
      have h4 : 2 * Real.pi / (k : ℝ) - Real.pi / (4 * (k : ℝ)) - Real.pi / (4 * (k : ℝ)) =
          6 * Real.pi / (4 * (k : ℝ)) := by field_simp [hk_pos.ne']; ring
      linarith
    have hdiff_lt : θ2 - θ1 < 2 * Real.pi := by
      have h1 : -(Real.pi / (4 * (k : ℝ))) ≤ θ1 := by linarith [hθ1.1]
      have h2 : θ2 ≤ 2 * Real.pi / (k : ℝ) + Real.pi / (4 * (k : ℝ)) := hθ2.2
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h3 : 2 * Real.pi / (k : ℝ) + 2 * (Real.pi / (4 * (k : ℝ))) = 5 * Real.pi /
        (2 * (k : ℝ)) := by
        field_simp [hk_pos.ne']; ring
      have h4 : 5 * Real.pi / (2 * (k : ℝ)) ≤ 5 * Real.pi / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
      linarith [Real.pi_pos]
    have hcos_diff : Real.cos (θ2 - θ1) = 1 := by
      rw [Real.cos_sub, hcos_eq, hsin_eq, ← sq, ← sq]; exact Real.cos_sq_add_sin_sq θ2
    rw [Real.cos_eq_one_iff] at hcos_diff
    obtain ⟨z, hz⟩ := hcos_diff
    have hz0 : (0 : ℝ) < (z : ℝ) := by nlinarith [Real.pi_pos]
    have hz1 : (z : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have : (0 : ℤ) < z ∧ z < 1 := ⟨by exact_mod_cast hz0, by exact_mod_cast hz1⟩
    omega
  -- Reverse-ODE uniqueness from the common endpoint p_* = endPt θ1 = endPt θ2!
  have hcommon : endPt θ1 = endPt θ2 := (hend_const θ1).trans (hend_const θ2).symm
  have hrev_uniq : ∀ (a b : ℝ), uΓ a = mkE3 1 0 0 → uΓ b = mkE3 1 0 0 →
      endPt a = endPt b → RΓ a ≤ RΓ b → Γ a ≠ Γ b → False := by
    intro a b hua hub hend hRab hne
    let γ1 : ℝ → E3 := fun s => ray a (RΓ a - s)
    let γ2 : ℝ → E3 := fun s => ray b (RΓ b - s)
    have hγ1_0 : γ1 0 = endPt a := by simp [γ1, endPt]
    have hγ2_0 : γ2 0 = endPt b := by simp [γ2, endPt]
    have hγ1_d : ∀ s ∈ Set.Icc (0 : ℝ) (RΓ a),
        HasDerivWithinAt γ1 (invFDerivVec f (γ1 s) (mkE3 1 0 0)) (Set.Icc 0 (RΓ a)) s := by
      intro s hs
      have hsub : HasDerivWithinAt (fun t : ℝ => RΓ a - t) (-1) (Set.Icc 0 (RΓ a)) s :=
        ((hasDerivWithinAt_const s (Set.Icc 0 (RΓ a)) (RΓ a)).sub
          (hasDerivWithinAt_id s (Set.Icc 0 (RΓ a)))).congr_deriv (by ring)
      have hmaps : Set.MapsTo (fun t : ℝ => RΓ a - t) (Set.Icc 0 (RΓ a)) (Set.Icc 0 (RΓ a)) :=
        fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hcomp :=
        (hray_d a (RΓ a - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).scomp s hsub hmaps
      change HasDerivWithinAt γ1 ((-1 : ℝ) • invFDerivVec f (γ1 s) (-uΓ a)) (Set.Icc 0 (RΓ a)) s
        at hcomp
      rw [hua] at hcomp
      exact hcomp.congr_deriv (by simp [invFDerivVec, γ1])
    have hγ2_d : ∀ s ∈ Set.Icc (0 : ℝ) (RΓ a),
        HasDerivWithinAt γ2 (invFDerivVec f (γ2 s) (mkE3 1 0 0)) (Set.Icc 0 (RΓ a)) s := by
      intro s hs
      have hsub : HasDerivWithinAt (fun t : ℝ => RΓ b - t) (-1) (Set.Icc 0 (RΓ a)) s :=
        ((hasDerivWithinAt_const s (Set.Icc 0 (RΓ a)) (RΓ b)).sub
          (hasDerivWithinAt_id s (Set.Icc 0 (RΓ a)))).congr_deriv (by ring)
      have hmaps : Set.MapsTo (fun t : ℝ => RΓ b - t) (Set.Icc 0 (RΓ a)) (Set.Icc 0 (RΓ b)) :=
        fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hcomp :=
        (hray_d b (RΓ b - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).scomp s hsub hmaps
      change HasDerivWithinAt γ2 ((-1 : ℝ) • invFDerivVec f (γ2 s) (-uΓ b)) (Set.Icc 0 (RΓ a)) s
        at hcomp
      rw [hub] at hcomp
      exact hcomp.congr_deriv (by simp [invFDerivVec, γ2])
    have hstay1 : ∀ s ∈ Set.Icc (0 : ℝ) (RΓ a), γ1 s ∈ Metric.closedBall (0 : E3) (1 + δ) :=
      fun s hs => Metric.closedBall_subset_closedBall (by linarith)
        (hray_ball a (RΓ a - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    have hstay2 : ∀ s ∈ Set.Icc (0 : ℝ) (RΓ a), γ2 s ∈ Metric.closedBall (0 : E3) (1 + δ) :=
      fun s hs => Metric.closedBall_subset_closedBall (by linarith)
        (hray_ball b (RΓ b - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    have he1_norm : ‖mkE3 1 0 0‖ = 1 := by
      have hsq : ‖mkE3 1 0 0‖ ^ 2 = 1 := by rw [norm_sq_E3]; simp
      nlinarith [norm_nonneg (mkE3 1 0 0)]
    have hgron := ode_gronwall_bound hL_pos hbd hlip (hRΓ_pos a).le he1_norm
      hstay1 hstay2 hγ1_d hγ2_d (RΓ a) ⟨(hRΓ_pos a).le, le_rfl⟩
    rw [hγ1_0, hγ2_0, hend, sub_self, sub_self, norm_zero, mul_zero, zero_div, add_zero,
      zero_mul] at hgron
    have heq_end : γ1 (RΓ a) = γ2 (RΓ a) := sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm hgron (norm_nonneg _)))
    dsimp [γ1, γ2] at heq_end
    rw [sub_self, hray0 a] at heq_end
    by_cases hReq : RΓ a = RΓ b
    · rw [hReq, sub_self, hray0 b] at heq_end; exact hne heq_end
    · have hRlt : 0 < RΓ b - RΓ a :=
        lt_of_le_of_ne (sub_nonneg.mpr hRab) (Ne.symm (sub_ne_zero.mpr (Ne.symm hReq)))
      have hstrict := hray_strict b (RΓ b - RΓ a) ⟨hRlt, by linarith [hRΓ_pos a]⟩
      rw [← heq_end] at hstrict
      have hnorm1 : ‖Γ a‖ = 1 := stereoNorth_norm _
      linarith
  rcases le_total (RΓ θ1) (RΓ θ2) with hle | hle
  · exact hrev_uniq θ1 θ2 hu1 hu2 hcommon hle hΓ_ne
  · exact hrev_uniq θ2 θ1 hu2 hu1 hcommon.symm hle hΓ_ne.symm

lemma part3_caseB_det_neg {k : ℕ} {f : E3 → E3} {U : Set E3} {δ : ℝ} {K L : NNReal}
    {ρ : ℝ → ℝ}
    (hU_open : IsOpen U) (hB_sub : closedBall3 ⊆ U) (hf_c2 : ContDiffOn ℝ 2 f U)
    (hδ_pos : 0 < δ) (hBext_sub : Metric.closedBall (0 : E3) (1 + 2 * δ) ⊆ U)
    (hBext_inj : ∀ p ∈ Metric.closedBall (0 : E3) (1 + 2 * δ), Function.Injective (fderiv ℝ f p))
    (hK_pos : 0 < (K : ℝ))
    (hbd : ∀ p ∈ Metric.closedBall (0 : E3) (1 + δ), ∀ w : E3, ‖invFDerivVec f p w‖ ≤ K * ‖w‖)
    (hlip : ∀ p1 ∈ Metric.closedBall (0 : E3) (1 + δ), ∀ p2 ∈ Metric.closedBall (0 : E3) (1 + δ),
      ∀ w : E3, ‖invFDerivVec f p1 w - invFDerivVec f p2 w‖ ≤ L * ‖w‖ * ‖p1 - p2‖)
    (hρ_zero : ∀ θ, (f (stereoNorth (polarE2 (ρ θ) θ))) 2 = 0)
    (hGamma_inward : ∀ p ∈ sphere2, (f p) 2 = 0 →
      (p3Rmin k / 2 ≤ ‖f p‖) ∧
      ((0 < (clmToMat (fderiv ℝ f p)).det → inner ℝ (invFDerivVec f p (-(f p))) p < 0) ∧
       ((clmToMat (fderiv ℝ f p)).det < 0 → inner ℝ (invFDerivVec f p (f p)) p < 0)))
    (hdet_neg : ∀ p ∈ closedBall3, (clmToMat (fderiv ℝ f p)).det < 0) : False := by
  set Rmin : ℝ := p3Rmin k
  have hRmin_pos : 0 < Rmin := by dsimp [Rmin, p3Rmin, p3Dk]; positivity
  have hf_cont : ContinuousOn f closedBall3 := (hf_c2.continuousOn).mono hB_sub
  let M : Set E3 := {p ∈ closedBall3 | (f p) 2 = 0}
  have hM_comp : IsCompact M := by
    refine (isCompact_closedBall (0 : E3) 1).of_isClosed_subset ?_ (fun _ hp => hp.1)
    have hcont2 : ContinuousOn (fun p => (f p) 2) closedBall3 :=
      (contDiff_coord_E3 2).continuous.comp_continuousOn hf_cont
    exact hcont2.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_singleton
  have hΓ0_mem : stereoNorth (polarE2 (ρ 0) 0) ∈ M :=
    ⟨stereoNorth_mem_closedBall3 _, hρ_zero 0⟩
  have hnorm_cont : ContinuousOn (fun p => ‖f p‖) M :=
    (hf_cont.mono (fun _ hp => hp.1)).norm
  obtain ⟨p0, hp0_M, hp0_max⟩ := hM_comp.exists_isMaxOn ⟨_, hΓ0_mem⟩ hnorm_cont
  have hfp0_pos : 0 < ‖f p0‖ := by
    have h1 : Rmin / 2 ≤ ‖f (stereoNorth (polarE2 (ρ 0) 0))‖ :=
      (hGamma_inward _ (by simp [sphere2, stereoNorth_norm])
        (hρ_zero 0)).1
    have h2 : ‖f (stereoNorth (polarE2 (ρ 0) 0))‖ ≤ ‖f p0‖ := hp0_max hΓ0_mem
    linarith
  set u := (‖f p0‖⁻¹) • f p0
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hfp0_pos),
      inv_mul_cancel₀ hfp0_pos.ne']
  set τ := δ / (2 * (K : ℝ))
  have hτ_pos : 0 < τ := by positivity
  obtain ⟨α, hα0, hstay, hd⟩ := exists_local_ray_ode hδ_pos hK_pos hbd hlip hp0_M.1 hu_norm
    hτ_pos.le le_rfl
  have hf_eq : ∀ s ∈ Set.Icc (0 : ℝ) τ, f (α s) = (‖f p0‖ + s) • u := fun s hs => by
    have := f_comp_ode_eq hU_open hBext_sub hf_c2 hBext_inj hδ_pos hτ_pos.le hstay hd s hs
    rw [this, hα0, add_smul]
    congr 1; dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hfp0_pos.ne', one_smul]
  -- Show ∃ s ∈ (0, τ], α s ∈ closedBall3 (hence ∈ M with ‖f (α s)‖ = ‖f p0‖ + s > ‖f p0‖!)
  have hex_in : ∃ s ∈ Set.Ioc (0 : ℝ) τ, α s ∈ closedBall3 := by
    by_cases hlt : ‖p0‖ < 1
    · have hcont : ContinuousOn α (Set.Icc 0 τ) := fun s hs => (hd s hs).continuousWithinAt
      have hnhds : {s | ‖α s‖ < 1} ∈ nhdsWithin 0 (Set.Icc 0 τ) :=
        (hcont 0 ⟨le_rfl, hτ_pos.le⟩).norm (Iio_mem_nhds (by change ‖α 0‖ < 1; rwa [hα0]))
      rw [Metric.mem_nhdsWithin_iff] at hnhds
      obtain ⟨η, hη_pos, hη⟩ := hnhds
      set s := min (η / 2) τ
      have hs_pos : 0 < s := lt_min (half_pos hη_pos) hτ_pos
      have hs_le : s ≤ τ := min_le_right _ _
      have hdist : dist s 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; linarith [min_le_left (η / 2) τ]
      have h1 := hη ⟨hdist, ⟨hs_pos.le, hs_le⟩⟩
      exact ⟨s,
        ⟨hs_pos, hs_le⟩, by simpa [closedBall3, Metric.mem_closedBall, dist_zero_right] using h1.le⟩
    · have hp0_eq : ‖p0‖ = 1 := le_antisymm
        (by simpa [closedBall3, Metric.mem_closedBall, dist_zero_right] using hp0_M.1)
        (not_lt.mp hlt)
      have hp0_sph : p0 ∈ sphere2 := by
        simpa [sphere2, Metric.mem_sphere, dist_zero_right] using hp0_eq
      have hinw := (hGamma_inward p0 hp0_sph hp0_M.2).2.2 (hdet_neg p0 hp0_M.1)
      have hlin : invFDerivVec f p0 (f p0) = ‖f p0‖ • invFDerivVec f p0 u := by
        have hfp0_eq : f p0 = ‖f p0‖ • u := by
          dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hfp0_pos.ne', one_smul]
        conv_lhs => rw [hfp0_eq]
        simp only [invFDerivVec, map_smul]
      rw [hlin, inner_smul_left, RCLike.conj_to_real] at hinw
      have hderiv0_neg : 2 * inner ℝ (α 0) (invFDerivVec f (α 0) u) < 0 := by
        rw [hα0, real_inner_comm]; nlinarith
      have hnorm_d : HasDerivWithinAt (fun t => ‖α t‖ ^ 2)
          (2 * inner ℝ (α 0) (invFDerivVec f (α 0) u)) (Set.Icc 0 τ) 0 := by
        have h1 := (hd 0 ⟨le_rfl, hτ_pos.le⟩).inner ℝ (hd 0 ⟨le_rfl, hτ_pos.le⟩)
        have h2 : (fun t => ‖α t‖ ^ 2) = fun t => inner ℝ (α t) (α t) := by
          funext t; rw [real_inner_self_eq_norm_sq]
        rw [h2]
        refine h1.congr_deriv ?_
        rw [real_inner_comm (invFDerivVec f (α 0) u)]; ring
      rw [hasDerivWithinAt_iff_tendsto_slope] at hnorm_d
      have hev := hnorm_d (gt_mem_nhds hderiv0_neg)
      rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hev
      obtain ⟨η, hη_pos, hη⟩ := hev
      set s := min (η / 2) τ
      have hs_pos : 0 < s := lt_min (half_pos hη_pos) hτ_pos
      have hs_le : s ≤ τ := min_le_right _ _
      have hdist : dist s 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; linarith [min_le_left (η / 2) τ]
      have hsl : slope (fun t => ‖α t‖ ^ 2) 0 s < 0 :=
        hη ⟨hdist, ⟨⟨hs_pos.le, hs_le⟩, hs_pos.ne'⟩⟩
      rw [slope_def_field, sub_zero, hα0, hp0_eq, one_pow, div_neg_iff] at hsl
      have hsq_lt : ‖α s‖ ^ 2 < 1 := by
        rcases hsl with ⟨_, hneg⟩ | ⟨hneg, _⟩
        · linarith
        · linarith
      have hlt1 : ‖α s‖ ≤ 1 := by nlinarith [norm_nonneg (α s)]
      exact ⟨s,
        ⟨hs_pos, hs_le⟩, by simpa [closedBall3, Metric.mem_closedBall, dist_zero_right] using hlt1⟩
  obtain ⟨s, hs, hαs_ball⟩ := hex_in
  have hαs_M : α s ∈ M := ⟨hαs_ball, by rw [hf_eq s ⟨hs.1.le, hs.2⟩]; simp [u, hp0_M.2]⟩
  have hnorm_s : ‖f (α s)‖ = ‖f p0‖ + s := by
    rw [hf_eq s ⟨hs.1.le, hs.2⟩, norm_smul, Real.norm_eq_abs, hu_norm, mul_one,
      abs_of_pos (by linarith [hs.1])]
  have hmax : ‖f (α s)‖ ≤ ‖f p0‖ := hp0_max hαs_M
  linarith [hs.1]


/-- Main Theorem for Part 3: no sequence of `C²` ball immersions can converge in `C²(S²)` to
`spherePowerMap k` for any `k ≥ 2`. -/
lemma part3_spherePowerMap_impossible (k : ℕ) (hk : 2 ≤ k)
    (i : ℕ → E3 → E3) (hi : ∀ n, IsBallImmersion (i n)) :
    ¬ TendstoC2Sphere i (spherePowerMap k) := by
  intro ht
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have heps_pos : 0 < p3Eps k := by
    dsimp [p3Eps, p3Rmin, p3ZderivMin, p3DetMin, p3B0, p3Dk]
    positivity
  obtain ⟨N1, hN1⟩ := ht.1 (p3Eps k) heps_pos
  obtain ⟨N2, hN2⟩ := ht.2 (p3Eps k) heps_pos
  set N := max N1 N2
  have hnorth := hN1 N (le_max_left _ _)
  have hsouth := hN2 N (le_max_right _ _)
  obtain ⟨U, hU_open, hB_sub, hf_c2, hf_inj⟩ := hi N
  obtain ⟨ρ, hρ_cont, hρ_mem, hρ_zero, hGamma_char⟩ :=
    part3_step1_rho hk hU_open hB_sub hf_c2 hnorth hsouth
  have hGamma_inward :=
    part3_step23_inward hk hU_open hB_sub hf_c2 hf_inj hnorth hGamma_char
  obtain ⟨δ, hδ_pos, hBext_sub, hBext_inj⟩ :=
    exists_ext_ball_immersion hU_open hB_sub hf_c2 hf_inj
  obtain ⟨K, L, hK_pos, hL_pos, hbd, hlip⟩ :=
    invFDerivVec_contDiffOn_and_lipschitz hδ_pos hU_open hBext_sub hf_c2 hBext_inj
  rcases part3_det_const_sign hU_open hB_sub hf_c2 hf_inj with hdet_pos | hdet_neg
  · exact part3_caseA_det_pos hk hU_open hB_sub hf_c2 hf_inj hδ_pos hBext_sub hBext_inj
      hK_pos hL_pos hbd hlip hnorth hρ_cont hρ_mem hρ_zero hGamma_inward hdet_pos
  · exact part3_caseB_det_neg hU_open hB_sub hf_c2 hδ_pos hBext_sub hBext_inj
      hK_pos hbd hlip hρ_zero hGamma_inward hdet_neg

end OMA.P3_mo_180240

theorem OMA.solution : type_of% @OMA.S_mo_180240.main :=
  ⟨OMA.P1_mo_180240.part1_odd_realizable,
   OMA.P2_mo_180240.part2_even_impossible,
   OMA.P3_mo_180240.part3_spherePowerMap_impossible⟩
