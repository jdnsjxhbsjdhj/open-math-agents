import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of the unconditional smoothed conditioning theorem H2 for Maxwell equilibria.

Given n >= 2 nonzero charges q and pairwise-disjoint site balls ball (a₀ j) rho
inside ball 0 R, we sample a uniformly on S = prod j, ball (a₀ j) (rho / 2).
1. By 3D change of variables on the invertible Coulomb map y -> q_j1 (a_j0 - y)/||a_j0 - y||^3,
   with high probability every site a_j0 sees a nonzero background field W_{j0}(a) of
   size > eta * B_{-j0}(a), which deterministically rules out ill-conditioned equilibria
   within radius r₀ = eta / 64 of any charge.
2. For equilibria at distance >= r₀ from every charge, each dominant charge j* is solved
   explicitly as a smooth function g(x) of the equilibrium x, with |det Dg(x)| bounded
   via the chain rule and 3x3 determinant bound. Applying addHaar_image_le_lintegral_abs_det_fderiv
   and Fubini bounds the measure of bad site arrays strictly below the measure of S.
-/

namespace OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H2

open Arxiv.«2607.27197» MeasureTheory Metric Set Filter
open scoped Topology BigOperators ENNReal RealInnerProductSpace Gradient

abbrev E := EuclideanSpace ℝ (Fin 3)

abbrev ins {m : ℕ} (k : Fin (m + 1)) (y : E) (a' : Fin m → E) : Fin (m + 1) → E :=
  k.insertNth (α := fun _ => E) y a'

/- Section 1: Coulomb kernel, derivative, explicit inverse, and 3D linear algebra -/

noncomputable def K (v : E) : E := (‖v‖ ^ 3)⁻¹ • v

noncomputable def dK (v : E) : E →L[ℝ] E :=
  (‖v‖ ^ 3)⁻¹ • (ContinuousLinearMap.id ℝ E - (3 / ‖v‖ ^ 2) • (innerSL ℝ v).smulRight v)

noncomputable def Kinv (q : ℝ) (w : E) : E :=
  (Real.sign q * Real.sqrt |q| / (‖w‖ * Real.sqrt ‖w‖)) • w

noncomputable def field {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (y : E) : E :=
  ∑ j, (q j / ‖y - a j‖ ^ 3) • (y - a j)

noncomputable def dField {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) : E →L[ℝ] E :=
  ∑ j, q j • dK (x - a j)

noncomputable def bgField {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (j₀ : Fin n) (x : E) : E :=
  ∑ j ∈ Finset.univ.erase j₀, (q j / ‖x - a j‖ ^ 3) • (x - a j)

noncomputable def dBgField {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (j₀ : Fin n) (x : E) : E →L[ℝ] E :=
  ∑ j ∈ Finset.univ.erase j₀, q j • dK (x - a j)

noncomputable def fieldMagA {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) : ℝ :=
  ∑ j, |q j| / ‖x - a j‖ ^ 2

noncomputable def fieldMagB {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) : ℝ :=
  ∑ j, |q j| / ‖x - a j‖ ^ 3

noncomputable def bgMagB {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (j₀ : Fin n) (x : E) : ℝ :=
  ∑ j ∈ Finset.univ.erase j₀, |q j| / ‖x - a j‖ ^ 3

lemma field_eq_sum_K {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (y : E) :
    field q a y = ∑ j, q j • K (y - a j) := by
  simp only [field, K, smul_smul, div_eq_mul_inv]

lemma hasFDerivAt_norm_sq' (v : E) :
    HasFDerivAt (fun y : E => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ v) v := by
  simpa [← Nat.cast_smul_eq_nsmul ℝ] using (hasFDerivAt_id v).norm_sq

lemma hasFDerivAt_norm' {v : E} (hv : v ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖) (‖v‖⁻¹ • innerSL ℝ v) v := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hs := (hasFDerivAt_norm_sq' v).sqrt (pow_ne_zero 2 hn)
  convert! hs using 1
  · funext y
    exact (Real.sqrt_sq (norm_nonneg y)).symm
  · ext w
    simp only [smul_apply, innerSL_apply_apply, Real.sqrt_sq (norm_nonneg v)]
    field_simp
    ring

lemma hasFDerivAt_K {v : E} (hv : v ≠ 0) : HasFDerivAt K (dK v) v := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have h1 := (hasFDerivAt_norm' hv).pow 3
  have h2 := (hasDerivAt_inv (pow_ne_zero 3 hn)).comp_hasFDerivAt v h1
  have h3 := h2.smul (hasFDerivAt_id v)
  convert! h3 using 1
  apply ContinuousLinearMap.ext
  intro w
  simp only [dK, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, add_apply, innerSL_apply_apply,
    Function.comp_apply, id_eq, nsmul_eq_mul, Nat.cast_ofNat]
  rw [sub_eq_add_neg, smul_add, smul_neg]
  simp only [smul_smul, ← neg_smul]
  congr 1
  congr 1
  simp only [show (3 - 1 : ℕ) = 2 from rfl, smul_eq_mul]
  field_simp [hn]

lemma hasFDerivAt_field {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) : HasFDerivAt (field q a) (dField q a x) x := by
  rw [show field q a = fun y => ∑ j, q j • K (y - a j) from funext (field_eq_sum_K q a)]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun y => q j • K (y - a j)) (q j • dK (x - a j)) x := by
    intro j _
    have hsub : HasFDerivAt (fun y : E => y - a j) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const (a j)
    have hcomp := ((hasFDerivAt_K (sub_ne_zero.mpr (hx j))).comp x hsub).const_smul (q j)
    convert! hcomp using 1
  exact HasFDerivAt.fun_sum hterm

lemma hasFDerivAt_bgField {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (j₀ : Fin n) {x : E}
    (hx : ∀ j, j ≠ j₀ → x ≠ a j) : HasFDerivAt (bgField q a j₀) (dBgField q a j₀ x) x := by
  have heq : bgField q a j₀ = fun y => ∑ j ∈ Finset.univ.erase j₀, q j • K (y - a j) := by
    funext y
    simp only [bgField, K, smul_smul, div_eq_mul_inv]
  rw [heq]
  apply HasFDerivAt.fun_sum
  intro j hj
  have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
  have hsub : HasFDerivAt (fun y : E => y - a j) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const (a j)
  have hcomp := ((hasFDerivAt_K (sub_ne_zero.mpr (hx j hne))).comp x hsub).const_smul (q j)
  convert! hcomp using 1

lemma equilibria_iff_field_zero {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ (∀ j, x ≠ a j) ∧ field q a x = 0 := by
  change (x ∉ Set.range a ∧ ∇ (potential q a) x = 0) ↔ _
  have haway : x ∉ Set.range a ↔ ∀ j, x ≠ a j := by simp [eq_comm]
  rw [haway]
  apply and_congr_right
  intro hx
  have hgrad : ∇ (potential q a) x = 0 ↔ fderiv ℝ (potential q a) x = 0 := by
    rw [← toDual_gradient]
    exact (InnerProductSpace.toDual ℝ E).map_eq_zero_iff.symm
  rw [hgrad]
  have hderiv : HasFDerivAt (potential q a) (innerSL ℝ (-field q a x)) x := by
    have hpot : potential q a = fun y => ∑ j, q j / ‖y - a j‖ := by
      funext y; simp [potential, dist_eq_norm]
    rw [hpot]
    have hsum : HasFDerivAt (fun y => ∑ j, q j / ‖y - a j‖)
        (∑ j, (-q j / ‖x - a j‖ ^ 3) • innerSL ℝ (x - a j)) x := by
      apply HasFDerivAt.fun_sum
      intro j _
      have hne : x - a j ≠ 0 := sub_ne_zero.mpr (hx j)
      have hn : ‖x - a j‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      have hsub : HasFDerivAt (fun y : E => y - a j) (ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).sub_const (a j)
      have hnorm := (hasFDerivAt_norm' hne).comp x hsub
      have hinv := ((hasDerivAt_inv hn).comp_hasFDerivAt x hnorm).const_mul (q j)
      convert! hinv using 1
      apply ContinuousLinearMap.ext
      intro w
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
      field_simp
    convert! hsum using 1
    simp only [field, map_neg, map_sum, map_smul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    apply ContinuousLinearMap.ext
    intro w
    simp [neg_div]
  rw [hderiv.fderiv]
  constructor
  · intro h
    have h0 : ⟪-field q a x, -field q a x⟫ = 0 := by
      simpa [innerSL_apply_apply] using congrArg (fun L : E →L[ℝ] ℝ => L (-field q a x)) h
    exact neg_eq_zero.mp (inner_self_eq_zero.mp h0)
  · intro h
    simp [h]

lemma norm_dK_bounds {v : E} (hv : v ≠ 0) (w : E) :
    (‖v‖ ^ 3)⁻¹ * ‖w‖ ≤ ‖dK v w‖ ∧ ‖dK v w‖ ≤ 2 * (‖v‖ ^ 3)⁻¹ * ‖w‖ := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hn.ne']
  have hrew : dK v w = (‖v‖ ^ 3)⁻¹ • (w - (3 * ⟪u, w⟫) • u) := by
    simp only [dK, u, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_smul_left, RCLike.conj_to_real, smul_smul]
    congr 2
    congr 1
    field_simp
  rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hn.le 3))]
  have hsq : ‖w - (3 * ⟪u, w⟫) • u‖ ^ 2 = ‖w‖ ^ 2 + 3 * ⟪u, w⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
      inner_smul_right, real_inner_comm]
    ring
  have hcs : ⟪u, w⟫ ^ 2 ≤ ‖w‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm u w
    rw [hu, one_mul] at h1
    nlinarith [sq_abs ⟪u, w⟫, abs_nonneg ⟪u, w⟫, norm_nonneg w]
  have hlow : ‖w‖ ≤ ‖w - (3 * ⟪u, w⟫) • u‖ := by
    nlinarith [sq_nonneg ⟪u, w⟫, norm_nonneg w, norm_nonneg (w - (3 * ⟪u, w⟫) • u)]
  have hhigh : ‖w - (3 * ⟪u, w⟫) • u‖ ≤ 2 * ‖w‖ := by
    nlinarith [norm_nonneg w, norm_nonneg (w - (3 * ⟪u, w⟫) • u)]
  constructor
  · exact mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr (pow_nonneg hn.le 3))
  · calc (‖v‖ ^ 3)⁻¹ * ‖w - (3 * ⟪u, w⟫) • u‖
        ≤ (‖v‖ ^ 3)⁻¹ * (2 * ‖w‖) := mul_le_mul_of_nonneg_left hhigh (inv_nonneg.mpr (pow_nonneg hn.le 3))
      _ = 2 * (‖v‖ ^ 3)⁻¹ * ‖w‖ := by ring

lemma opNorm_dK_le {v : E} (hv : v ≠ 0) : ‖dK v‖ ≤ 2 * (‖v‖ ^ 3)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  exact (norm_dK_bounds hv w).2

lemma opNorm_dField_le {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) : ‖dField q a x‖ ≤ 2 * fieldMagB q a x := by
  calc ‖dField q a x‖
      ≤ ∑ j, ‖q j • dK (x - a j)‖ := norm_sum_le _ _
    _ = ∑ j, |q j| * ‖dK (x - a j)‖ := by simp [norm_smul]
    _ ≤ ∑ j, |q j| * (2 * (‖x - a j‖ ^ 3)⁻¹) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (opNorm_dK_le (sub_ne_zero.mpr (hx j))) (abs_nonneg _)
    _ = 2 * fieldMagB q a x := by
        rw [fieldMagB, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [div_eq_mul_inv]; ring

lemma opNorm_dBgField_le {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (j₀ : Fin n) {x : E}
    (hx : ∀ j, j ≠ j₀ → x ≠ a j) : ‖dBgField q a j₀ x‖ ≤ 2 * bgMagB q a j₀ x := by
  calc ‖dBgField q a j₀ x‖
      ≤ ∑ j ∈ Finset.univ.erase j₀, ‖q j • dK (x - a j)‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.univ.erase j₀, |q j| * ‖dK (x - a j)‖ := by simp [norm_smul]
    _ ≤ ∑ j ∈ Finset.univ.erase j₀, |q j| * (2 * (‖x - a j‖ ^ 3)⁻¹) := by
        apply Finset.sum_le_sum
        intro j hj
        have hne := (Finset.mem_erase.mp hj).1
        exact mul_le_mul_of_nonneg_left (opNorm_dK_le (sub_ne_zero.mpr (hx j hne))) (abs_nonneg _)
    _ = 2 * bgMagB q a j₀ x := by
        rw [bgMagB, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [div_eq_mul_inv]; ring

lemma exists_orthonormalBasis_zero (u : E) (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E, b 0 = u := by
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ => u)) := by
    constructor
    · intro i; simpa using hu
    · intro i j hij
      exfalso; apply hij
      ext
      have hi : (i : Fin 3) = 0 := i.2
      have hj : (j : Fin 3) = 0 := j.2
      rw [hi, hj]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace_fin])
  exact ⟨b, hb 0 rfl⟩

lemma abs_det_dK {v : E} (hv : v ≠ 0) :
    |(dK v).det| = 2 * ((‖v‖ ^ 3)⁻¹) ^ 3 := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hn.ne']
  obtain ⟨b, hb0⟩ := exists_orthonormalBasis_zero u hu
  let A : E →ₗ[ℝ] E := LinearMap.id - (3 : ℝ) • ((innerSL ℝ u).toLinearMap.smulRight u)
  have hdK_eq : (dK v).toLinearMap = (‖v‖ ^ 3)⁻¹ • A := by
    apply LinearMap.ext
    intro w
    simp only [dK, A, u, ContinuousLinearMap.coe_coe, smul_apply, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      inner_smul_left, RCLike.conj_to_real, smul_smul]
    congr 1
    congr 1
    congr 1
    field_simp
  have hdetA : LinearMap.det A = -2 := by
    rw [← LinearMap.det_toMatrix b.toBasis]
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis A = Matrix.diagonal ![-2, 1, 1] := by
      ext i j
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
      have hAj : A (b j) = (if j = 0 then (-2 : ℝ) else 1) • b j := by
        simp only [A, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
          LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
        by_cases hj : j = 0
        · subst hj
          rw [hb0, real_inner_self_eq_norm_sq, hu]
          simp only [↓reduceIte, one_pow, one_smul]
          module
        · have horth : ⟪u, b j⟫ = 0 := by
            rw [← hb0]
            exact b.orthonormal.2 (Ne.symm hj)
          simp [hj, horth]
      rw [hAj, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j]
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
    rw [hmat, Matrix.det_diagonal]
    simp [Fin.prod_univ_three]
  change |LinearMap.det (dK v).toLinearMap| = _
  rw [hdK_eq, LinearMap.det_smul, show Module.finrank ℝ E = 3 from finrank_euclideanSpace_fin,
    hdetA, abs_mul]
  rw [abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (pow_nonneg hn.le 3)) 3)]
  norm_num
  ring

lemma abs_det_smul_dK (q : ℝ) {v : E} (hv : v ≠ 0) :
    |(q • dK v).det| = 2 * (|q| / ‖v‖ ^ 3) ^ 3 := by
  change |LinearMap.det (q • (dK v).toLinearMap)| = _
  rw [LinearMap.det_smul, show Module.finrank ℝ E = 3 from finrank_euclideanSpace_fin,
    abs_mul, abs_pow]
  have h1 : |LinearMap.det (dK v).toLinearMap| = 2 * ((‖v‖ ^ 3)⁻¹) ^ 3 := abs_det_dK hv
  rw [h1, div_eq_mul_inv, mul_pow]
  ring

lemma abs_det_le_six_mul_apply_mul_opNorm_sq (L : E →L[ℝ] E) {u : E} (hu : ‖u‖ = 1) :
    |L.det| ≤ 6 * ‖L u‖ * ‖L‖ ^ 2 := by
  obtain ⟨b, hb0⟩ := exists_orthonormalBasis_zero u hu
  let M : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap
  have hdet : L.det = M.det := (LinearMap.det_toMatrix b.toBasis L.toLinearMap).symm
  have hentry : ∀ i j : Fin 3, |M i j| ≤ ‖L (b j)‖ := by
    intro i j
    have hM : M i j = ⟪b i, L (b j)⟫ := by
      simp [M, LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply]
    rw [hM]
    calc |⟪b i, L (b j)⟫| ≤ ‖b i‖ * ‖L (b j)‖ := abs_real_inner_le_norm _ _
      _ = ‖L (b j)‖ := by rw [b.orthonormal.1 i, one_mul]
  have hc0 : ∀ i : Fin 3, |M i 0| ≤ ‖L u‖ := fun i => hb0 ▸ hentry i 0
  have hc1 : ∀ i : Fin 3, |M i 1| ≤ ‖L‖ := fun i =>
    (hentry i 1).trans (by simpa [b.orthonormal.1 1] using L.le_opNorm (b 1))
  have hc2 : ∀ i : Fin 3, |M i 2| ≤ ‖L‖ := fun i =>
    (hentry i 2).trans (by simpa [b.orthonormal.1 2] using L.le_opNorm (b 2))
  have hterm : ∀ i₀ i₁ i₂ : Fin 3, |M i₀ 0 * M i₁ 1 * M i₂ 2| ≤ ‖L u‖ * ‖L‖ ^ 2 := by
    intro i₀ i₁ i₂
    rw [abs_mul, abs_mul, sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul (hc0 i₀) (hc1 i₁) (abs_nonneg _) (norm_nonneg _))
      (hc2 i₂) (abs_nonneg _) (by positivity)
  rw [hdet, Matrix.det_fin_three]
  have h00 := hterm 0 1 2
  have h01 := hterm 1 2 0
  have h02 := hterm 2 0 1
  have h10 := hterm 0 2 1
  have h11 := hterm 1 0 2
  have h12 := hterm 2 1 0
  -- Reorder products in Matrix.det_fin_three to match M _ 0 * M _ 1 * M _ 2
  have h1 : |M 0 0 * M 1 1 * M 2 2| ≤ ‖L u‖ * ‖L‖ ^ 2 := h00
  have h2 : |M 0 1 * M 1 2 * M 2 0| ≤ ‖L u‖ * ‖L‖ ^ 2 := by
    convert h02 using 1; congr 1; ring
  have h3 : |M 0 2 * M 1 0 * M 2 1| ≤ ‖L u‖ * ‖L‖ ^ 2 := by
    convert h01 using 1; congr 1; ring
  have h4 : |M 0 0 * M 1 2 * M 2 1| ≤ ‖L u‖ * ‖L‖ ^ 2 := by
    convert h10 using 1; congr 1; ring
  have h5 : |M 0 1 * M 1 0 * M 2 2| ≤ ‖L u‖ * ‖L‖ ^ 2 := by
    convert h11 using 1; congr 1; ring
  have h6 : |M 0 2 * M 1 1 * M 2 0| ≤ ‖L u‖ * ‖L‖ ^ 2 := by
    convert h12 using 1; congr 1; ring
  have htri : ∀ a b c d e f : ℝ,
      |a - d - e + b + c - f| ≤ |a| + |d| + |e| + |b| + |c| + |f| := by
    intro a b c d e f
    calc |a - d - e + b + c - f|
        ≤ |a - d - e + b + c| + |f| := abs_sub _ _
      _ ≤ |a - d - e + b| + |c| + |f| := by gcongr; exact abs_add_le _ _
      _ ≤ |a - d - e| + |b| + |c| + |f| := by gcongr; exact abs_add_le _ _
      _ ≤ |a - d| + |e| + |b| + |c| + |f| := by gcongr; exact abs_sub _ _
      _ ≤ |a| + |d| + |e| + |b| + |c| + |f| := by gcongr; exact abs_sub _ _
  have hle := htri (M 0 0 * M 1 1 * M 2 2) (M 0 1 * M 1 2 * M 2 0) (M 0 2 * M 1 0 * M 2 1)
    (M 0 0 * M 1 2 * M 2 1) (M 0 1 * M 1 0 * M 2 2) (M 0 2 * M 1 1 * M 2 0)
  linarith

lemma Kinv_spec {q : ℝ} (hq : q ≠ 0) {w : E} (hw : w ≠ 0) :
    Kinv q w ≠ 0 ∧ ‖Kinv q w‖ = Real.sqrt |q| / Real.sqrt ‖w‖ ∧ q • K (Kinv q w) = w := by
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hqpos : 0 < |q| := abs_pos.mpr hq
  have hsqq : 0 < Real.sqrt |q| := Real.sqrt_pos.mpr hqpos
  have hsqw : 0 < Real.sqrt ‖w‖ := Real.sqrt_pos.mpr hwpos
  have hsign : |Real.sign q| = 1 := by
    rcases lt_or_gt_of_ne hq with h | h
    · simp [Real.sign_of_neg h]
    · simp [Real.sign_of_pos h]
  have hqsign : q * Real.sign q = |q| := by
    rcases lt_or_gt_of_ne hq with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  have hnorm : ‖Kinv q w‖ = Real.sqrt |q| / Real.sqrt ‖w‖ := by
    rw [Kinv, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, hsign, one_mul,
      abs_of_pos hsqq, abs_of_pos (mul_pos hwpos hsqw)]
    field_simp
  have hne : Kinv q w ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm]
    exact (div_pos hsqq hsqw).ne'
  refine ⟨hne, hnorm, ?_⟩
  rw [K, hnorm, Kinv, smul_smul, smul_smul]
  have hcoef : q * ((Real.sqrt |q| / Real.sqrt ‖w‖) ^ 3)⁻¹ *
      (Real.sign q * Real.sqrt |q| / (‖w‖ * Real.sqrt ‖w‖)) = 1 := by
    have hsq1 : Real.sqrt |q| ^ 2 = |q| := Real.sq_sqrt hqpos.le
    have hsq2 : Real.sqrt ‖w‖ ^ 2 = ‖w‖ := Real.sq_sqrt hwpos.le
    have hpow3q : Real.sqrt |q| ^ 3 = |q| * Real.sqrt |q| := by rw [pow_succ, hsq1, mul_comm]
    have hpow3w : Real.sqrt ‖w‖ ^ 3 = ‖w‖ * Real.sqrt ‖w‖ := by rw [pow_succ, hsq2, mul_comm]
    rw [div_pow, inv_div, hpow3q, hpow3w]
    have hqne : |q| ≠ 0 := hqpos.ne'
    have hsqqne : Real.sqrt |q| ≠ 0 := hsqq.ne'
    have hwne : ‖w‖ ≠ 0 := hwpos.ne'
    have hsqwne : Real.sqrt ‖w‖ ≠ 0 := hsqw.ne'
    field_simp
    nlinarith [hqsign]
  rw [hcoef, one_smul]

lemma Kinv_K {q : ℝ} (hq : q ≠ 0) {v : E} (hv : v ≠ 0) :
    Kinv q (q • K v) = v := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hqpos : 0 < |q| := abs_pos.mpr hq
  have hqsign : Real.sign q * q = |q| := by
    rcases lt_or_gt_of_ne hq with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h]; ring
    · rw [Real.sign_of_pos h, abs_of_pos h]; ring
  have hw : ‖q • K v‖ = |q| / ‖v‖ ^ 2 := by
    rw [K, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr (pow_pos hvpos 3))]
    field_simp
  rw [Kinv, hw, K, smul_smul, smul_smul]
  have hsq : Real.sqrt (|q| / ‖v‖ ^ 2) = Real.sqrt |q| / ‖v‖ := by
    rw [Real.sqrt_div hqpos.le, Real.sqrt_sq hvpos.le]
  rw [hsq]
  have hcoef : Real.sign q * Real.sqrt |q| / (|q| / ‖v‖ ^ 2 * (Real.sqrt |q| / ‖v‖)) *
      q * (‖v‖ ^ 3)⁻¹ = 1 := by
    have hsqqne : Real.sqrt |q| ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
    have hvne : ‖v‖ ≠ 0 := hvpos.ne'
    have hqne : |q| ≠ 0 := hqpos.ne'
    field_simp
    nlinarith [hqsign]
  rw [hcoef, one_smul]

lemma differentiableAt_Kinv {q : ℝ} {w : E} (hw : w ≠ 0) :
    DifferentiableAt ℝ (Kinv q) w := by
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hnorm : DifferentiableAt ℝ (fun z : E => ‖z‖) w := (hasFDerivAt_norm' hw).differentiableAt
  have hsqrt : DifferentiableAt ℝ (fun z : E => Real.sqrt ‖z‖) w :=
    ((hasFDerivAt_norm' hw).sqrt hwpos.ne').differentiableAt
  have hden : DifferentiableAt ℝ (fun z : E => ‖z‖ * Real.sqrt ‖z‖) w := hnorm.mul hsqrt
  have hden_ne : ‖w‖ * Real.sqrt ‖w‖ ≠ 0 := (mul_pos hwpos (Real.sqrt_pos.mpr hwpos)).ne'
  have hscal : DifferentiableAt ℝ (fun z : E => Real.sign q * Real.sqrt |q| / (‖z‖ * Real.sqrt ‖z‖)) w := by
    have hinv : DifferentiableAt ℝ (fun z : E => (‖z‖ * Real.sqrt ‖z‖)⁻¹) w := hden.inv hden_ne
    simpa only [div_eq_mul_inv] using hinv.const_mul (Real.sign q * Real.sqrt |q|)
  exact hscal.smul differentiableAt_id

lemma injOn_smul_K_sub {q : ℝ} (hq : q ≠ 0) (c : E) :
    Set.InjOn (fun y : E => q • K (c - y)) {y : E | y ≠ c} := by
  intro y₁ hy₁ y₂ hy₂ heq
  have h1 : c - y₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hy₁)
  have h2 : c - y₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hy₂)
  have hinv := congrArg (Kinv q) heq
  rw [Kinv_K hq h1, Kinv_K hq h2] at hinv
  exact sub_right_injective hinv

/- Section 2: Product-measure Fubini helper on Fin (m + 1) → E -/

lemma pi_measure_le_of_fiber_le {m : ℕ} (s : Fin (m + 1) → Set E)
    (hs_meas : ∀ j, MeasurableSet (s j))
    (hs_fin : ∀ j, volume (s j) ≠ ∞)
    (k : Fin (m + 1)) {A : Set (Fin (m + 1) → E)} (hA : MeasurableSet A)
    {c : ℝ≥0∞}
    (hfiber : ∀ a' : Fin m → E, (∀ i, a' i ∈ s (k.succAbove i)) →
      volume {y ∈ s k | ins k y a' ∈ A} ≤ c * volume (s k)) :
    Measure.pi (fun j => (volume : Measure E).restrict (s j)) A ≤
      c * Measure.pi (fun j => (volume : Measure E).restrict (s j)) Set.univ := by
  let μ : Fin (m + 1) → Measure E := fun j => (volume : Measure E).restrict (s j)
  haveI : ∀ j, IsFiniteMeasure (μ j) := fun j =>
    ⟨by rw [show μ j Set.univ = volume (s j) from Measure.restrict_apply_univ _]; exact lt_top_iff_ne_top.mpr (hs_fin j)⟩
  let ν : Measure (Fin m → E) := Measure.pi (fun i => μ (k.succAbove i))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => E) k
  have hmp : MeasurePreserving e (Measure.pi μ) ((μ k).prod ν) :=
    MeasureTheory.measurePreserving_piFinSuccAbove μ k
  have hAeq : Measure.pi μ A = ((μ k).prod ν) (e.symm ⁻¹' A) := by
    have hpre : e ⁻¹' (e.symm ⁻¹' A) = A := by ext x; simp
    rw [← hmp.measure_preimage (e.symm.measurable hA).nullMeasurableSet, hpre]
  have hUeq : Measure.pi μ Set.univ = (μ k Set.univ) * (ν Set.univ) := by
    have hpre : e ⁻¹' Set.univ = Set.univ := rfl
    rw [← hpre, hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet,
      ← Set.univ_prod_univ, Measure.prod_prod]
  rw [hAeq, Measure.prod_apply_symm (e.symm.measurable hA), hUeq]
  let P : Set (Fin m → E) := Set.univ.pi (fun i => s (k.succAbove i))
  have hP_meas : MeasurableSet P := MeasurableSet.univ_pi (fun i => hs_meas (k.succAbove i))
  have hPc : ν Pᶜ = 0 := by
    have hP_eq : ν P = ν Set.univ := by
      rw [Measure.pi_pi, Measure.pi_univ]
      apply Finset.prod_congr rfl
      intro i _
      simp [μ, Measure.restrict_apply (hs_meas _)]
    have hadd := measure_add_measure_compl hP_meas (μ := ν)
    rw [hP_eq] at hadd
    exact (ENNReal.add_right_inj (measure_ne_top ν Set.univ)).mp (by simpa using hadd)
  have hae : ∀ᵐ a' ∂ν, a' ∈ P := by
    rw [ae_iff]; exact hPc
  calc ∫⁻ a', μ k ((fun y => (y, a')) ⁻¹' (e.symm ⁻¹' A)) ∂ν
      ≤ ∫⁻ _a', c * μ k Set.univ ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hae] with a' ha'
        have hslice : μ k ((fun y => (y, a')) ⁻¹' (e.symm ⁻¹' A)) =
            volume {y ∈ s k | ins k y a' ∈ A} := by
          rw [Measure.restrict_apply]
          · congr 1; ext y
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, e, ins,
              MeasurableEquiv.piFinSuccAbove_symm_apply, and_comm]
            rfl
          · exact ((measurable_prodMk_right).comp measurable_id)
              (e.symm.measurable hA)
        rw [hslice, Measure.restrict_apply_univ]
        exact hfiber a' (fun i => ha' i (Set.mem_univ i))
    _ = c * (μ k Set.univ * ν Set.univ) := by rw [lintegral_const, mul_assoc]

/- Section 3: Step 1 (Good background field at every charge site) -/

def Bad1Pair {n : ℕ} (q : Fin n → ℝ) (η : ℝ) (j₀ j₁ : Fin n) : Set (Fin n → E) :=
  {a | bgMagB q a j₀ (a j₀) ≤ (n : ℝ) * (|q j₁| / ‖a j₀ - a j₁‖ ^ 3) ∧
    ‖bgField q a j₀ (a j₀)‖ ≤ η * bgMagB q a j₀ (a j₀)}

lemma measurableSet_Bad1Pair {n : ℕ} (q : Fin n → ℝ) (η : ℝ) (j₀ j₁ : Fin n) :
    MeasurableSet (Bad1Pair q η j₀ j₁) := by
  have hm_norm : ∀ j : Fin n, Measurable (fun a : Fin n → E => ‖a j₀ - a j‖) := fun j =>
    ((measurable_pi_apply j₀).sub (measurable_pi_apply j)).norm
  have hm_B : Measurable (fun a : Fin n → E => bgMagB q a j₀ (a j₀)) := by
    unfold bgMagB
    exact Finset.measurable_sum _ fun j _ => measurable_const.div ((hm_norm j).pow_const 3)
  have hm_W : Measurable (fun a : Fin n → E => ‖bgField q a j₀ (a j₀)‖) := by
    unfold bgField
    refine (Finset.measurable_sum _ fun j _ => ?_).norm
    exact (measurable_const.div ((hm_norm j).pow_const 3)).smul
      ((measurable_pi_apply j₀).sub (measurable_pi_apply j))
  have hm_rhs : Measurable (fun a : Fin n → E => (n : ℝ) * (|q j₁| / ‖a j₀ - a j₁‖ ^ 3)) :=
    measurable_const.mul (measurable_const.div ((hm_norm j₁).pow_const 3))
  exact (measurableSet_le hm_B hm_rhs).inter (measurableSet_le hm_W (measurable_const.mul hm_B))

lemma volume_bad1_fiber {m : ℕ} (q : Fin (m + 1) → ℝ) (hq : ∀ j, q j ≠ 0)
    (a₀ : Fin (m + 1) → E) {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (hsep : ∀ i j, i ≠ j → 2 * ρ ≤ dist (a₀ i) (a₀ j))
    (j₀ j₁ : Fin (m + 1)) (hne : j₀ ≠ j₁)
    (a' : Fin m → E) (ha' : ∀ i, a' i ∈ Metric.ball (a₀ (j₁.succAbove i)) (ρ / 2)) :
    volume {y ∈ Metric.ball (a₀ j₁) (ρ / 2) | ins j₁ y a' ∈ Bad1Pair q η j₀ j₁} ≤
      ENNReal.ofReal (2048 * ((m + 1 : ℕ) : ℝ) ^ 3 * (η / ρ) ^ 3) *
        volume (Metric.ball (a₀ j₁) (ρ / 2)) := by
  let S : Set E := {y ∈ Metric.ball (a₀ j₁) (ρ / 2) | ins j₁ y a' ∈ Bad1Pair q η j₀ j₁}
  have hS_meas : MeasurableSet S := by
    have hins : Measurable (fun y : E => ins j₁ y a') := by
      rw [measurable_pi_iff]
      intro i
      refine Fin.succAboveCases j₁ ?_ ?_ i
      · simp only [ins, Fin.insertNth_apply_same]; exact measurable_id
      · intro l; simp only [ins, Fin.insertNth_apply_succAbove]; exact measurable_const
    exact measurableSet_ball.inter (hins (measurableSet_Bad1Pair q η j₀ j₁))
  -- Recover the fixed position c = a_{j₀}
  obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq hne
  let c : E := a' i₀
  have hc_ball : dist c (a₀ j₀) < ρ / 2 := by
    have := ha' i₀
    rwa [hi₀, Metric.mem_ball] at this
  have hinsert_j0 : ∀ y, ins j₁ y a' j₀ = c := by
    intro y; rw [← hi₀]; simp [c]
  have hd_ge : (3 / 2 : ℝ) * ρ ≤ dist c (a₀ j₁) := by
    have h2r := hsep j₀ j₁ hne
    have htri := dist_triangle (a₀ j₀) c (a₀ j₁)
    rw [dist_comm (a₀ j₀) c] at htri
    linarith
  let d : ℝ := dist c (a₀ j₁)
  have hd_pos : 0 < d := by linarith
  have hdist_bounds : ∀ y ∈ Metric.ball (a₀ j₁) (ρ / 2),
      (2 / 3 : ℝ) * d ≤ ‖c - y‖ ∧ ‖c - y‖ ≤ (4 / 3 : ℝ) * d := by
    intro y hy
    have hyb : dist y (a₀ j₁) < ρ / 2 := Metric.mem_ball.mp hy
    have h1 : d ≤ dist c y + dist y (a₀ j₁) := dist_triangle c y (a₀ j₁)
    have h2 : dist c y ≤ d + dist (a₀ j₁) y := dist_triangle c (a₀ j₁) y
    rw [dist_comm (a₀ j₁) y] at h2
    rw [← dist_eq_norm]
    constructor <;> linarith
  -- Define psi(y) = q j₁ • K (c - y)
  let ψ : E → E := fun y => q j₁ • K (c - y)
  let M : ℝ := |q j₁| / ((4 / 3 : ℝ) * d) ^ 3
  have hM_pos : 0 < M := div_pos (abs_pos.mpr (hq j₁)) (pow_pos (by positivity) 3)
  have hM_le : ∀ y ∈ S, M ≤ |q j₁| / ‖c - y‖ ^ 3 ∧ |q j₁| / ‖c - y‖ ^ 3 ≤ 8 * M := by
    intro y hy
    obtain ⟨hlow, hhigh⟩ := hdist_bounds y hy.1
    have hcyn : 0 < ‖c - y‖ := by linarith
    constructor
    · exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hcyn 3)
        (pow_le_pow_left₀ hcyn.le hhigh 3)
    · have h8 : ((4 / 3 : ℝ) * d) ^ 3 = 8 * ((2 / 3 : ℝ) * d) ^ 3 := by ring
      calc |q j₁| / ‖c - y‖ ^ 3
          ≤ |q j₁| / ((2 / 3 : ℝ) * d) ^ 3 :=
            div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos (by positivity) 3)
              (pow_le_pow_left₀ (by positivity) hlow 3)
        _ = 8 * M := by simp only [M, h8]; field_simp
  -- Fixed background sum excluding both j₀ and j₁
  let Wrest : E := ∑ j ∈ (Finset.univ.erase j₀).erase j₁,
    (q j / ‖c - ins j₁ 0 a' j‖ ^ 3) • (c - ins j₁ 0 a' j)
  have hW_split : ∀ y, bgField q (ins j₁ y a') j₀ c = ψ y + Wrest := by
    intro y
    have hj1_mem : j₁ ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [bgField, ← Finset.add_sum_erase _ _ hj1_mem]
    congr 1
    · simp [ψ, K, smul_smul, div_eq_mul_inv]
    · apply Finset.sum_congr rfl
      intro j hj
      have hjne : j ≠ j₁ := (Finset.mem_erase.mp hj).1
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hjne
      simp
  -- Image of S under psi lands in closedBall (-Wrest) (8 * n * η * M)
  let Rimg : ℝ := 8 * ((m + 1 : ℕ) : ℝ) * η * M
  have hImg_sub : ψ '' S ⊆ Metric.closedBall (-Wrest) Rimg := by
    rintro z ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
    have hbad := hy.2
    rw [Bad1Pair, Set.mem_setOf_eq, hinsert_j0 y] at hbad
    have hW := hbad.2
    rw [hW_split y] at hW
    have hB : bgMagB q (ins j₁ y a') j₀ c ≤ ((m + 1 : ℕ) : ℝ) * (8 * M) := by
      have h1 := hbad.1
      simp only [Fin.insertNth_apply_same] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hM_le y hy).2 (Nat.cast_nonneg _))
    calc ‖ψ y + Wrest‖ ≤ η * bgMagB q (ins j₁ y a') j₀ c := hW
      _ ≤ η * (((m + 1 : ℕ) : ℝ) * (8 * M)) := mul_le_mul_of_nonneg_left hB hη.le
      _ = Rimg := by simp only [Rimg]; ring
  -- Derivative & Jacobian lower bound of psi on S
  have hpsi_deriv : ∀ y ∈ S, HasFDerivWithinAt ψ (-(q j₁ • dK (c - y))) S y := by
    intro y hy
    have hne_cy : c - y ≠ 0 := by
      have hlow := (hdist_bounds y hy.1).1
      exact norm_ne_zero_iff.mp (by linarith)
    have hsub := (hasFDerivAt_const (𝕜 := ℝ) c y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
    have hcomp := (hasFDerivAt_K hne_cy).comp y hsub
    have hsmul := hcomp.const_smul (q j₁)
    have h1 : HasFDerivAt ψ (-(q j₁ • dK (c - y))) y := by
      convert! hsmul using 1
      apply ContinuousLinearMap.ext; intro w; simp
    exact h1.hasFDerivWithinAt
  have hpsi_inj : Set.InjOn ψ S := by
    refine (injOn_smul_K_sub (hq j₁) c).mono ?_
    intro y hy
    have hlow := (hdist_bounds y hy.1).1
    intro heq
    rw [heq, sub_self, norm_zero] at hlow
    linarith
  have hdet_low : ∀ y ∈ S, ENNReal.ofReal (2 * M ^ 3) ≤
      ENNReal.ofReal |(-(q j₁ • dK (c - y))).det| := by
    intro y hy
    have hne_cy : c - y ≠ 0 := norm_ne_zero_iff.mp (by linarith [(hdist_bounds y hy.1).1])
    have hdet : |(-(q j₁ • dK (c - y))).det| = 2 * (|q j₁| / ‖c - y‖ ^ 3) ^ 3 := by
      have hneg : (-(q j₁ • dK (c - y))).det = -((q j₁ • dK (c - y)).det) := by
        have hsm : (-(q j₁ • dK (c - y))).toLinearMap =
            (-1 : ℝ) • (q j₁ • dK (c - y)).toLinearMap := by
          ext w; simp
        change LinearMap.det (-(q j₁ • dK (c - y))).toLinearMap =
          -LinearMap.det (q j₁ • dK (c - y)).toLinearMap
        rw [hsm, LinearMap.det_smul, show Module.finrank ℝ E = 3 from finrank_euclideanSpace_fin]
        ring
      rw [hneg, abs_neg]
      exact abs_det_smul_dK (q j₁) hne_cy
    rw [hdet]
    apply ENNReal.ofReal_le_ofReal
    gcongr
    exact (hM_le y hy).1
  have hjac := MeasureTheory.lintegral_abs_det_fderiv_le_addHaar_image (μ := volume)
    hS_meas hpsi_deriv hpsi_inj
  have hlow_int : ENNReal.ofReal (2 * M ^ 3) * volume S ≤ volume (ψ '' S) := by
    calc ENNReal.ofReal (2 * M ^ 3) * volume S
        = ∫⁻ _y in S, ENNReal.ofReal (2 * M ^ 3) ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ y in S, ENNReal.ofReal |(-(q j₁ • dK (c - y))).det| ∂volume := by
          apply setLIntegral_mono_ae' hS_meas
          filter_upwards with y hy
          exact hdet_low y hy
      _ ≤ volume (ψ '' S) := hjac
  have hup_vol : volume (ψ '' S) ≤ volume (Metric.closedBall (-Wrest) Rimg) :=
    measure_mono hImg_sub
  have hvol_img : volume (Metric.closedBall (-Wrest) Rimg) =
      ENNReal.ofReal (Rimg ^ 3) * ENNReal.ofReal (Real.pi * 4 / 3) := by
    rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.ofReal_pow (by positivity)]
  have hvol_ball : volume (Metric.ball (a₀ j₁) (ρ / 2)) =
      ENNReal.ofReal ((ρ / 2) ^ 3) * ENNReal.ofReal (Real.pi * 4 / 3) := by
    rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_pow (by positivity)]
  have h2M_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * M ^ 3) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have h2M_top : ENNReal.ofReal (2 * M ^ 3) ≠ ∞ := ENNReal.ofReal_ne_top
  have halg : Rimg ^ 3 = (2 * M ^ 3) * ((2048 * ((m + 1 : ℕ) : ℝ) ^ 3 * (η / ρ) ^ 3) * (ρ / 2) ^ 3) := by
    simp only [Rimg]
    have hρne : ρ ≠ 0 := hρ.ne'
    field_simp
    ring
  have hmul : ENNReal.ofReal (2 * M ^ 3) * volume S ≤
      ENNReal.ofReal (2 * M ^ 3) *
        (ENNReal.ofReal (2048 * ((m + 1 : ℕ) : ℝ) ^ 3 * (η / ρ) ^ 3) *
          volume (Metric.ball (a₀ j₁) (ρ / 2))) := by
    calc ENNReal.ofReal (2 * M ^ 3) * volume S
        ≤ volume (Metric.closedBall (-Wrest) Rimg) := hlow_int.trans hup_vol
      _ = ENNReal.ofReal (Rimg ^ 3) * ENNReal.ofReal (Real.pi * 4 / 3) := hvol_img
      _ = ENNReal.ofReal (2 * M ^ 3) *
            (ENNReal.ofReal (2048 * ((m + 1 : ℕ) : ℝ) ^ 3 * (η / ρ) ^ 3) *
              (ENNReal.ofReal ((ρ / 2) ^ 3) * ENNReal.ofReal (Real.pi * 4 / 3))) := by
          rw [← mul_assoc, ← mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          calc Rimg ^ 3 = (2 * M ^ 3) * ((2048 * ((m + 1 : ℕ) : ℝ) ^ 3 * (η / ρ) ^ 3) * (ρ / 2) ^ 3) := halg
            _ = (2 * M ^ 3) * (2048 * ((m + 1 : ℕ) : ℝ) ^ 3 * (η / ρ) ^ 3) * (ρ / 2) ^ 3 := by ring
      _ = _ := by rw [← hvol_ball]
  have hinv : (ENNReal.ofReal (2 * M ^ 3))⁻¹ * (ENNReal.ofReal (2 * M ^ 3) * volume S) ≤
      (ENNReal.ofReal (2 * M ^ 3))⁻¹ * (ENNReal.ofReal (2 * M ^ 3) *
        (ENNReal.ofReal (2048 * ((m + 1 : ℕ) : ℝ) ^ 3 * (η / ρ) ^ 3) *
          volume (Metric.ball (a₀ j₁) (ρ / 2)))) := by gcongr
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel h2M_pos.ne' h2M_top, one_mul, one_mul] at hinv

/- Section 4: Step 2 (Deterministic conditioning near any charge when a ∉ Bad1) -/

lemma conditioning_near_charge {n : ℕ} (hn : 2 ≤ n) (q : Fin n → ℝ) (hq : ∀ j, q j ≠ 0)
    (a₀ a : Fin n → E) {R ρ η : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hη : 0 < η)
    (hηρ : η ≤ ρ / 4) (hρR : ρ < R)
    (ha₀ : ∀ j, a₀ j ∈ Metric.ball 0 R)
    (hsep : ∀ i j, i ≠ j → 2 * ρ ≤ dist (a₀ i) (a₀ j))
    (ha : ∀ j, a j ∈ Metric.ball (a₀ j) (ρ / 2))
    (hgood : ∀ j₀, η * bgMagB q a j₀ (a j₀) < ‖bgField q a j₀ (a j₀)‖)
    {x : E} (hx_eq : x ∈ equilibria q a) (hxR : x ∈ Metric.ball 0 R)
    {j₀ : Fin n} (hnear : ‖x - a j₀‖ < η / 64) :
    ∀ (v : E) (j : Fin n),
      fieldMagA q a x * ‖v‖ ≤ (22 * R / η) * ‖x - a j‖ * ‖fderiv ℝ (field q a) x v‖ := by
  have hx_away : ∀ j, x ≠ a j := (equilibria_iff_field_zero q a x).mp hx_eq |>.1
  have hx_zero : field q a x = 0 := (equilibria_iff_field_zero q a x).mp hx_eq |>.2
  have hderiv : fderiv ℝ (field q a) x = dField q a x := (hasFDerivAt_field q a hx_away).fderiv
  have ha_sep : ∀ i j, i ≠ j → ρ ≤ ‖a i - a j‖ := by
    intro i j hij
    have h2r := hsep i j hij
    have hi : dist (a i) (a₀ i) < ρ / 2 := Metric.mem_ball.mp (ha i)
    have hj : dist (a j) (a₀ j) < ρ / 2 := Metric.mem_ball.mp (ha j)
    have htri : dist (a₀ i) (a₀ j) ≤ dist (a₀ i) (a i) + dist (a i) (a j) + dist (a j) (a₀ j) := by
      calc dist (a₀ i) (a₀ j) ≤ dist (a₀ i) (a j) + dist (a j) (a₀ j) := dist_triangle _ _ _
        _ ≤ dist (a₀ i) (a i) + dist (a i) (a j) + dist (a j) (a₀ j) := by
          gcongr; exact dist_triangle _ _ _
    rw [dist_comm (a₀ i) (a i)] at htri
    rw [← dist_eq_norm]
    linarith
  have hr_max : ∀ j, ‖x - a j‖ ≤ 3 * R := by
    intro j
    have hxnorm : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hxR
    have ha0norm : ‖a₀ j‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using ha₀ j
    have hadist : ‖a j - a₀ j‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using ha j
    have hanorm : ‖a j‖ ≤ ‖a₀ j‖ + ‖a j - a₀ j‖ := by
      calc ‖a j‖ = ‖a₀ j + (a j - a₀ j)‖ := by abel_nf
        _ ≤ ‖a₀ j‖ + ‖a j - a₀ j‖ := norm_add_le _ _
    calc ‖x - a j‖ ≤ ‖x‖ + ‖a j‖ := norm_sub_le _ _
      _ ≤ 3 * R := by linarith
  -- Segment bound: for z on [a j₀, x], ‖z - a j‖ ≥ (3/4) ‖a j₀ - a j‖
  have hseg : ∀ z ∈ segment ℝ (a j₀) x, ∀ j, j ≠ j₀ →
      (3 / 4 : ℝ) * ‖a j₀ - a j‖ ≤ ‖z - a j‖ := by
    intro z hz j hj
    have hzd : ‖z - a j₀‖ ≤ ‖x - a j₀‖ := by
      rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
      have heq : s • a j₀ + t • x - a j₀ = t • (x - a j₀) := by
        have hs' : s = 1 - t := by linarith
        rw [hs', sub_smul, one_smul, smul_sub]
        abel
      rw [heq, norm_smul, Real.norm_of_nonneg ht]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have hsepj : ρ ≤ ‖a j₀ - a j‖ := ha_sep j₀ j hj.symm
    have htri : ‖a j₀ - a j‖ ≤ ‖a j₀ - z‖ + ‖z - a j‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev (a j₀) z] at htri
    linarith
  have hB_seg : ∀ z ∈ segment ℝ (a j₀) x,
      bgMagB q a j₀ z ≤ (64 / 27 : ℝ) * bgMagB q a j₀ (a j₀) := by
    intro z hz
    rw [bgMagB, bgMagB, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    have hlow := hseg z hz j hjne
    have hpos : 0 < ‖a j₀ - a j‖ := by linarith [ha_sep j₀ j hjne.symm]
    have hzpos : 0 < ‖z - a j‖ := by linarith
    calc |q j| / ‖z - a j‖ ^ 3
        ≤ |q j| / ((3 / 4 : ℝ) * ‖a j₀ - a j‖) ^ 3 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos (by positivity) 3)
            (pow_le_pow_left₀ (by positivity) hlow 3)
      _ = (64 / 27 : ℝ) * (|q j| / ‖a j₀ - a j‖ ^ 3) := by field_simp; ring
  -- Mean Value Theorem for bgField on segment [a j₀, x]
  have hmvt : ‖bgField q a j₀ x - bgField q a j₀ (a j₀)‖ ≤
      (5 * bgMagB q a j₀ (a j₀)) * ‖x - a j₀‖ := by
    have hconv : Convex ℝ (segment ℝ (a j₀) x) := convex_segment _ _
    have hhf : ∀ z ∈ segment ℝ (a j₀) x,
        HasFDerivWithinAt (bgField q a j₀) (dBgField q a j₀ z) (segment ℝ (a j₀) x) z := by
      intro z hz
      have hne : ∀ j, j ≠ j₀ → z ≠ a j := fun j hj => by
        have hlow := hseg z hz j hj
        have hpos : 0 < ‖a j₀ - a j‖ := by linarith [ha_sep j₀ j hj.symm]
        exact sub_ne_zero.mp (norm_ne_zero_iff.mp (by linarith))
      exact (hasFDerivAt_bgField q a j₀ hne).hasFDerivWithinAt
    have hbound : ∀ z ∈ segment ℝ (a j₀) x,
        ‖dBgField q a j₀ z‖ ≤ 5 * bgMagB q a j₀ (a j₀) := by
      intro z hz
      have hne : ∀ j, j ≠ j₀ → z ≠ a j := fun j hj => by
        have hlow := hseg z hz j hj
        have hpos : 0 < ‖a j₀ - a j‖ := by linarith [ha_sep j₀ j hj.symm]
        exact sub_ne_zero.mp (norm_ne_zero_iff.mp (by linarith))
      have h1 := opNorm_dBgField_le q a j₀ hne
      have h2 := hB_seg z hz
      have hBnn : 0 ≤ bgMagB q a j₀ (a j₀) :=
        Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg _) 3)
      linarith
    exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hhf hbound
      (left_mem_segment ℝ (a j₀) x) (right_mem_segment ℝ (a j₀) x)
  have hB0_nonneg : 0 ≤ bgMagB q a j₀ (a j₀) :=
    Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg _) 3)
  have hW_x_ge : (9 / 10 : ℝ) * η * bgMagB q a j₀ (a j₀) ≤ ‖bgField q a j₀ x‖ := by
    have hgood0 := hgood j₀
    have hdiff : ‖bgField q a j₀ (a j₀)‖ - ‖bgField q a j₀ x‖ ≤
        ‖bgField q a j₀ x - bgField q a j₀ (a j₀)‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le _ _
    have hstep : (5 * bgMagB q a j₀ (a j₀)) * ‖x - a j₀‖ ≤
        (5 / 64 : ℝ) * η * bgMagB q a j₀ (a j₀) := by
      have := mul_le_mul_of_nonneg_left hnear.le (by positivity : 0 ≤ 5 * bgMagB q a j₀ (a j₀))
      linarith
    nlinarith
  have hBx_le : bgMagB q a j₀ x ≤ 3 * bgMagB q a j₀ (a j₀) := by
    have := hB_seg x (right_mem_segment ℝ (a j₀) x)
    linarith
  -- At equilibrium x: |q j₀| / ‖x - a j₀‖^2 = ‖bgField q a j₀ x‖
  have hbal : |q j₀| / ‖x - a j₀‖ ^ 2 = ‖bgField q a j₀ x‖ := by
    have hsplit : field q a x = (q j₀ / ‖x - a j₀‖ ^ 3) • (x - a j₀) + bgField q a j₀ x := by
      rw [field, bgField, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have heq : (q j₀ / ‖x - a j₀‖ ^ 3) • (x - a j₀) = -bgField q a j₀ x := by
      rw [hx_zero] at hsplit
      exact eq_neg_of_add_eq_zero_left hsplit.symm
    have hnorm := congrArg norm heq
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_nonneg (norm_nonneg _)] at hnorm
    have hrpos : 0 < ‖x - a j₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx_away j₀))
    have hsimp : |q j₀| / ‖x - a j₀‖ ^ 3 * ‖x - a j₀‖ = |q j₀| / ‖x - a j₀‖ ^ 2 := by
      field_simp
    rwa [hsimp] at hnorm
  have hr0_pos : 0 < ‖x - a j₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx_away j₀))
  have hB0_pos : 0 < bgMagB q a j₀ (a j₀) := by
    have hex : ∃ j : Fin n, j ≠ j₀ := by
      by_cases h0 : j₀ = ⟨0, by omega⟩
      · refine ⟨⟨1, by omega⟩, ?_⟩
        intro heq; rw [h0] at heq; exact absurd (congrArg Fin.val heq) (by norm_num)
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    obtain ⟨j₁, hj₁⟩ := hex
    have hterm_pos : 0 < |q j₁| / ‖a j₀ - a j₁‖ ^ 3 := by
      have hsep1 : 0 < ‖a j₀ - a j₁‖ := by linarith [ha_sep j₀ j₁ hj₁.symm]
      exact div_pos (abs_pos.mpr (hq j₁)) (pow_pos hsep1 3)
    have hmem : j₁ ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hj₁, Finset.mem_univ _⟩
    unfold bgMagB
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun j => |q j| / ‖a j₀ - a j‖ ^ 3)
        (fun j _ => div_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg _) 3)) hmem)
  -- Strict dominance of j₀ in the Hessian
  have hdom_hess : 4 * bgMagB q a j₀ x ≤ |q j₀| / ‖x - a j₀‖ ^ 3 := by
    have h1 : |q j₀| / ‖x - a j₀‖ ^ 3 = ‖bgField q a j₀ x‖ / ‖x - a j₀‖ := by
      rw [← hbal, div_div, ← pow_succ]
    rw [h1, le_div_iff₀ hr0_pos]
    calc 4 * bgMagB q a j₀ x * ‖x - a j₀‖
        ≤ 4 * (3 * bgMagB q a j₀ (a j₀)) * (η / 64) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hBx_le (by norm_num)) hnear.le hr0_pos.le
            (by positivity)
      _ ≤ (9 / 10 : ℝ) * η * bgMagB q a j₀ (a j₀) := by nlinarith
      _ ≤ ‖bgField q a j₀ x‖ := hW_x_ge
  -- Lower bound on ‖dField q a x v‖
  have hdF_low : ∀ v : E, (1 / 2 : ℝ) * (‖bgField q a j₀ x‖ / ‖x - a j₀‖) * ‖v‖ ≤
      ‖dField q a x v‖ := by
    intro v
    have hsplit : dField q a x v = q j₀ • dK (x - a j₀) v + dBgField q a j₀ x v := by
      rw [dField, dBgField, sum_apply, sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      rfl
    have h1 : (|q j₀| / ‖x - a j₀‖ ^ 3) * ‖v‖ ≤ ‖q j₀ • dK (x - a j₀) v‖ := by
      rw [norm_smul, Real.norm_eq_abs, div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_dK_bounds (sub_ne_zero.mpr (hx_away j₀)) v).1 (abs_nonneg _)
    have h2 : ‖dBgField q a j₀ x v‖ ≤ (2 * bgMagB q a j₀ x) * ‖v‖ := by
      have hne : ∀ j, j ≠ j₀ → x ≠ a j := fun j _ => hx_away j
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (opNorm_dBgField_le q a j₀ hne) (norm_nonneg _))
    have htri : ‖q j₀ • dK (x - a j₀) v‖ - ‖dBgField q a j₀ x v‖ ≤ ‖dField q a x v‖ := by
      rw [hsplit]
      have := norm_sub_norm_le (q j₀ • dK (x - a j₀) v) (-dBgField q a j₀ x v)
      simpa [sub_neg_eq_add, norm_neg] using this
    have h3 : |q j₀| / ‖x - a j₀‖ ^ 3 = ‖bgField q a j₀ x‖ / ‖x - a j₀‖ := by
      rw [← hbal, div_div, ← pow_succ]
    nlinarith [norm_nonneg v]
  -- Upper bound on fieldMagA q a x in terms of ‖bgField q a j₀ x‖
  have hA_up : fieldMagA q a x ≤ (11 * R / η) * ‖bgField q a j₀ x‖ := by
    have hsplitA : fieldMagA q a x = |q j₀| / ‖x - a j₀‖ ^ 2 +
        ∑ j ∈ Finset.univ.erase j₀, |q j| / ‖x - a j‖ ^ 2 := by
      rw [fieldMagA, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hbgA : ∑ j ∈ Finset.univ.erase j₀, |q j| / ‖x - a j‖ ^ 2 ≤ 3 * R * bgMagB q a j₀ x := by
      rw [bgMagB, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      have hrj : 0 < ‖x - a j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx_away j))
      have hrm := hr_max j
      have heq : |q j| / ‖x - a j‖ ^ 2 = ‖x - a j‖ * (|q j| / ‖x - a j‖ ^ 3) := by
        field_simp
      rw [heq]
      exact mul_le_mul_of_nonneg_right hrm (div_nonneg (abs_nonneg _) (pow_nonneg hrj.le 3))
    have h9 : (9 * R) * bgMagB q a j₀ (a j₀) ≤ (10 * R / η) * ‖bgField q a j₀ x‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]
      nlinarith
    have hWnn : 0 ≤ ‖bgField q a j₀ x‖ := norm_nonneg _
    have hηR : η ≤ R := by linarith
    have h1le : (1 : ℝ) ≤ R / η := (one_le_div hη).mpr hηR
    rw [hsplitA, hbal]
    have hstep : 3 * R * bgMagB q a j₀ x ≤ 9 * R * bgMagB q a j₀ (a j₀) := by nlinarith
    have h11 : 1 + 10 * R / η ≤ 11 * R / η := by
      have : 10 * R / η + R / η = 11 * R / η := by ring
      linarith
    nlinarith
  -- Compare ‖x - a j₀‖ ≤ ‖x - a j‖ for ALL j (since j₀ is the nearest charge!)
  have hr_min : ∀ j : Fin n, ‖x - a j₀‖ ≤ ‖x - a j‖ := by
    intro j
    by_cases hj : j = j₀
    · rw [hj]
    · have hsepj := ha_sep j₀ j (Ne.symm hj)
      have htri : ‖a j₀ - a j‖ ≤ ‖a j₀ - x‖ + ‖x - a j‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [norm_sub_rev (a j₀) x] at htri
      linarith
  intro v j
  rw [hderiv]
  have h1 := hdF_low v
  have h2 := hr_min j
  have hWpos : 0 ≤ ‖bgField q a j₀ x‖ := norm_nonneg _
  have hstep1 : ‖bgField q a j₀ x‖ * ‖v‖ ≤ 2 * ‖x - a j₀‖ * ‖dField q a x v‖ := by
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * ‖x - a j₀‖)
    have hsimp : 2 * ‖x - a j₀‖ * ((1 / 2 : ℝ) * (‖bgField q a j₀ x‖ / ‖x - a j₀‖) * ‖v‖) =
        ‖bgField q a j₀ x‖ * ‖v‖ := by
      field_simp
    linarith
  have hstep2 : 2 * ‖x - a j₀‖ * ‖dField q a x v‖ ≤ 2 * ‖x - a j‖ * ‖dField q a x v‖ := by
    gcongr
  calc fieldMagA q a x * ‖v‖
      ≤ ((11 * R / η) * ‖bgField q a j₀ x‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hA_up (norm_nonneg v)
    _ = (11 * R / η) * (‖bgField q a j₀ x‖ * ‖v‖) := by ring
    _ ≤ (11 * R / η) * (2 * ‖x - a j‖ * ‖dField q a x v‖) :=
        mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (by positivity)
    _ = (22 * R / η) * ‖x - a j‖ * ‖dField q a x v‖ := by ring

/- Section 5: Step 3 (Far from all charges: F_sigma measurability and 3D area bound) -/

def Bad2Compact {n : ℕ} (q : Fin n → ℝ) (a₀ : Fin n → E) (R ρ r₀ δ : ℝ)
    (jStar : Fin n) (m : ℕ) : Set ((Fin n → E) × E × E) :=
  {p | (∀ j, p.1 j ∈ Metric.closedBall (a₀ j) (ρ / 2)) ∧
    p.2.1 ∈ Metric.closedBall (0 : E) R ∧
    p.2.2 ∈ Metric.sphere (0 : E) 1 ∧
    (∀ j, r₀ ≤ ‖p.2.1 - p.1 j‖) ∧
    field q p.1 p.2.1 = 0 ∧
    (∀ j, |q j| / ‖p.2.1 - p.1 j‖ ^ 3 ≤ |q jStar| / ‖p.2.1 - p.1 jStar‖ ^ 3) ∧
    ∃ j : Fin n,
      (1 + 1 / ((m : ℝ) + 1)) * (1 / δ) * ‖p.2.1 - p.1 j‖ * ‖dField q p.1 p.2.1 p.2.2‖ ≤
        fieldMagA q p.1 p.2.1}

def Bad2Idx {n : ℕ} (q : Fin n → ℝ) (a₀ : Fin n → E) (R ρ r₀ δ : ℝ)
    (jStar : Fin n) : Set (Fin n → E) :=
  ⋃ m : ℕ, Prod.fst '' Bad2Compact q a₀ R ρ r₀ δ jStar m

lemma isClosed_inter_le {X : Type*} [TopologicalSpace X] {D : Set X} (hD : IsClosed D)
    {f g : X → ℝ} (hf : ContinuousOn f D) (hg : ContinuousOn g D) :
    IsClosed (D ∩ {x | f x ≤ g x}) := by
  have hsub : Continuous (fun p : D => g p.1 - f p.1) := (hg.restrict).sub (hf.restrict)
  have hcl : IsClosed {p : D | 0 ≤ g p.1 - f p.1} := isClosed_le continuous_const hsub
  have himg : IsClosed ((Subtype.val : D → X) '' {p : D | 0 ≤ g p.1 - f p.1}) :=
    hD.isClosedEmbedding_subtypeVal.isClosedMap _ hcl
  convert himg using 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_image, Subtype.exists, sub_nonneg]
  constructor
  · intro ⟨hx, hle⟩; exact ⟨x, hx, hle, rfl⟩
  · rintro ⟨_, hx, hle, rfl⟩; exact ⟨hx, hle⟩

lemma continuousOn_dK_norm_ge {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ContinuousOn (fun p : E × E => dK p.1 p.2) {p : E × E | r₀ ≤ ‖p.1‖} := by
  have h1 : ContinuousOn (fun p : E × E => (‖p.1‖ ^ 3)⁻¹) {p | r₀ ≤ ‖p.1‖} := by
    refine ContinuousOn.inv₀ ((continuous_fst.norm.pow 3).continuousOn) ?_
    intro p hp
    have hle : r₀ ≤ ‖p.1‖ := hp
    exact pow_ne_zero 3 (by linarith : ‖p.1‖ ≠ 0)
  have h2 : ContinuousOn (fun p : E × E => (3 / ‖p.1‖ ^ 2)) {p | r₀ ≤ ‖p.1‖} := by
    refine continuousOn_const.div ((continuous_fst.norm.pow 2).continuousOn) ?_
    intro p hp
    have hle : r₀ ≤ ‖p.1‖ := hp
    exact pow_ne_zero 2 (by linarith : ‖p.1‖ ≠ 0)
  have h3 : ContinuousOn (fun p : E × E => ⟪p.1, p.2⟫) {p | r₀ ≤ ‖p.1‖} :=
    (continuous_fst.inner continuous_snd).continuousOn
  have heq : (fun p : E × E => dK p.1 p.2) =
      fun p => (‖p.1‖ ^ 3)⁻¹ • (p.2 - (3 / ‖p.1‖ ^ 2) • (⟪p.1, p.2⟫ • p.1)) := by
    funext p
    simp [dK]
  rw [heq]
  exact h1.smul (continuous_snd.continuousOn.sub (h2.smul (h3.smul continuous_fst.continuousOn)))

lemma measurableSet_Bad2Idx {n : ℕ} (q : Fin n → ℝ) (a₀ : Fin n → E)
    {R ρ r₀ δ : ℝ} (hr₀ : 0 < r₀) (jStar : Fin n) :
    MeasurableSet (Bad2Idx q a₀ R ρ r₀ δ jStar) := by
  apply MeasurableSet.iUnion
  intro m
  let K : Set ((Fin n → E) × E × E) :=
    (Set.univ.pi (fun j => Metric.closedBall (a₀ j) (ρ / 2))) ×ˢ
      (Metric.closedBall (0 : E) R ×ˢ Metric.sphere (0 : E) 1)
  have hK_comp : IsCompact K := by
    refine (isCompact_univ_pi fun j => isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))
  let D : Set ((Fin n → E) × E × E) := {p | ∀ j, r₀ ≤ ‖p.2.1 - p.1 j‖}
  have hcont_norm : ∀ j, Continuous (fun p : (Fin n → E) × E × E => ‖p.2.1 - p.1 j‖) := fun j =>
    ((continuous_fst.comp continuous_snd).sub ((continuous_apply j).comp continuous_fst)).norm
  have hD_closed : IsClosed D := by
    have hD_eq : D = ⋂ j : Fin n, {p : (Fin n → E) × E × E | r₀ ≤ ‖p.2.1 - p.1 j‖} := by
      ext p; simp [D]
    rw [hD_eq]
    exact isClosed_iInter fun j => isClosed_le continuous_const (hcont_norm j)
  have hsub_D : ∀ p ∈ D, ∀ j, r₀ ≤ ‖p.2.1 - p.1 j‖ := fun p hp j => hp j
  have hcont_inv_pow : ∀ (j : Fin n) (k : ℕ),
      ContinuousOn (fun p : (Fin n → E) × E × E => |q j| / ‖p.2.1 - p.1 j‖ ^ k) D := fun j k =>
    continuousOn_const.div (((hcont_norm j).pow k).continuousOn)
      (fun p hp => pow_ne_zero k (by linarith [hp j]))
  have hcont_F : ContinuousOn (fun p : (Fin n → E) × E × E => field q p.1 p.2.1) D := by
    unfold field
    refine continuousOn_finset_sum _ fun j _ => ?_
    refine (continuousOn_const.div (((hcont_norm j).pow 3).continuousOn)
      (fun p hp => pow_ne_zero 3 (by linarith [hp j]))).smul ?_
    exact ((continuous_fst.comp continuous_snd).sub
      ((continuous_apply j).comp continuous_fst)).continuousOn
  have hcont_A : ContinuousOn (fun p : (Fin n → E) × E × E => fieldMagA q p.1 p.2.1) D := by
    unfold fieldMagA
    exact continuousOn_finset_sum _ fun j _ => hcont_inv_pow j 2
  have hcont_dF : ContinuousOn (fun p : (Fin n → E) × E × E => dField q p.1 p.2.1 p.2.2) D := by
    have heq : (fun p : (Fin n → E) × E × E => dField q p.1 p.2.1 p.2.2) =
        fun p => ∑ j, q j • dK (p.2.1 - p.1 j) p.2.2 := by
      funext p; simp [dField]
    rw [heq]
    refine continuousOn_finsetSum _ fun j _ => ?_
    have hmap : Continuous (fun p : (Fin n → E) × E × E => (p.2.1 - p.1 j, p.2.2)) :=
      ((continuous_fst.comp continuous_snd).sub ((continuous_apply j).comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_snd)
    exact ((continuousOn_dK_norm_ge hr₀).comp hmap.continuousOn (fun p (hp : p ∈ D) => hp j)).const_smul (q j)
  have hC_eq : Bad2Compact q a₀ R ρ r₀ δ jStar m =
      K ∩ D ∩
      (D ∩ {p | field q p.1 p.2.1 = 0}) ∩
      (⋂ j : Fin n, D ∩ {p | |q j| / ‖p.2.1 - p.1 j‖ ^ 3 ≤ |q jStar| / ‖p.2.1 - p.1 jStar‖ ^ 3}) ∩
      (⋃ j : Fin n, D ∩ {p | (1 + 1 / ((m : ℝ) + 1)) * (1 / δ) * ‖p.2.1 - p.1 j‖ *
          ‖dField q p.1 p.2.1 p.2.2‖ ≤ fieldMagA q p.1 p.2.1}) := by
    ext p
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, j, h7⟩
      have hK : p ∈ K := ⟨fun i _ => h1 i, h2, h3⟩
      have hD : p ∈ D := h4
      exact ⟨⟨⟨⟨hK, hD⟩, ⟨hD, h5⟩⟩, Set.mem_iInter.mpr fun i => ⟨hD, h6 i⟩⟩,
        Set.mem_iUnion.mpr ⟨j, hD, h7⟩⟩
    · rintro ⟨⟨⟨⟨⟨h1, h2, h3⟩, h4⟩, ⟨_, h5⟩⟩, h6⟩, h7⟩
      rcases Set.mem_iUnion.mp h7 with ⟨j, _, hj⟩
      exact ⟨fun i => h1 i (Set.mem_univ i), h2, h3, h4, h5,
        fun i => (Set.mem_iInter.mp h6 i).2, j, hj⟩
  have hC_closed : IsClosed (Bad2Compact q a₀ R ρ r₀ δ jStar m) := by
    rw [hC_eq]
    refine (((hK_comp.isClosed.inter hD_closed).inter ?_).inter ?_).inter ?_
    · exact hcont_F.preimage_isClosed_of_isClosed hD_closed isClosed_singleton
    · refine isClosed_iInter fun j => ?_
      exact isClosed_inter_le hD_closed (hcont_inv_pow j 3) (hcont_inv_pow jStar 3)
    · refine isClosed_iUnion_of_finite fun j => ?_
      have hlhs : ContinuousOn (fun p : (Fin n → E) × E × E =>
          (1 + 1 / ((m : ℝ) + 1)) * (1 / δ) * ‖p.2.1 - p.1 j‖ *
            ‖dField q p.1 p.2.1 p.2.2‖) D :=
        ((continuousOn_const.mul (hcont_norm j).continuousOn).mul hcont_dF.norm)
      exact isClosed_inter_le hD_closed hlhs hcont_A
  have hC_comp : IsCompact (Bad2Compact q a₀ R ρ r₀ δ jStar m) :=
    hK_comp.of_isClosed_subset hC_closed (fun p hp => ⟨fun j _ => hp.1 j, hp.2.1, hp.2.2.1⟩)
  exact (hC_comp.image continuous_fst).isClosed.measurableSet

noncomputable def bad2W {m : ℕ} (q : Fin (m + 1) → ℝ) (jStar : Fin (m + 1)) (a' : Fin m → E)
    (x : E) : E :=
  bgField q (ins jStar 0 a') jStar x

noncomputable def bad2g {m : ℕ} (q : Fin (m + 1) → ℝ) (jStar : Fin (m + 1)) (a' : Fin m → E)
    (x : E) : E :=
  x - Kinv (q jStar) (-bad2W q jStar a' x)

def bad2Ccomp {m : ℕ} (q : Fin (m + 1) → ℝ) (a₀ : Fin (m + 1) → E) (R ρ r₀ δ : ℝ)
    (jStar : Fin (m + 1)) (a' : Fin m → E) : Set (E × E) :=
  {p | p.1 ∈ Metric.closedBall (0 : E) R ∧
    p.2 ∈ Metric.sphere (0 : E) 1 ∧
    (∀ i : Fin m, r₀ ≤ ‖p.1 - a' i‖) ∧
    |q jStar| / (3 * R) ^ 2 ≤ ‖bad2W q jStar a' p.1‖ ∧
    r₀ ≤ ‖p.1 - bad2g q jStar a' p.1‖ ∧
    bad2g q jStar a' p.1 ∈ Metric.closedBall (a₀ jStar) (ρ / 2) ∧
    (∀ j : Fin (m + 1), |q j| / ‖p.1 - ins jStar (bad2g q jStar a' p.1) a' j‖ ^ 3 ≤
      |q jStar| / ‖p.1 - bad2g q jStar a' p.1‖ ^ 3) ∧
    ‖dField q (ins jStar (bad2g q jStar a' p.1) a') p.1 p.2‖ ≤
      δ * (3 * R / r₀) * fieldMagB q (ins jStar (bad2g q jStar a' p.1) a') p.1}

def bad2S {m : ℕ} (q : Fin (m + 1) → ℝ) (a₀ : Fin (m + 1) → E) (R ρ r₀ δ : ℝ)
    (jStar : Fin (m + 1)) (a' : Fin m → E) : Set E :=
  Prod.fst '' bad2Ccomp q a₀ R ρ r₀ δ jStar a'

lemma bad2W_eq {m : ℕ} (q : Fin (m + 1) → ℝ) (jStar : Fin (m + 1)) (a' : Fin m → E) (y x : E) :
    bgField q (ins jStar y a') jStar x = bad2W q jStar a' x := by
  unfold bad2W bgField
  apply Finset.sum_congr rfl
  intro j hj
  have hjne : j ≠ jStar := (Finset.mem_erase.mp hj).1
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hjne
  simp [ins]

lemma bad2dW_eq {m : ℕ} (q : Fin (m + 1) → ℝ) (jStar : Fin (m + 1)) (a' : Fin m → E) (y x : E) :
    dBgField q (ins jStar y a') jStar x = dBgField q (ins jStar 0 a') jStar x := by
  unfold dBgField
  apply Finset.sum_congr rfl
  intro j hj
  have hjne : j ≠ jStar := (Finset.mem_erase.mp hj).1
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hjne
  simp [ins]

lemma measurableSet_bad2S {m : ℕ} (q : Fin (m + 1) → ℝ) (hq : ∀ j, q j ≠ 0)
    (a₀ : Fin (m + 1) → E) {R ρ r₀ δ : ℝ} (hR : 0 < R) (hr₀ : 0 < r₀)
    (jStar : Fin (m + 1)) (a' : Fin m → E) :
    MeasurableSet (bad2S q a₀ R ρ r₀ δ jStar a') := by
  let K : Set (E × E) := Metric.closedBall (0 : E) R ×ˢ Metric.sphere (0 : E) 1
  have hK_comp : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  let D1 : Set (E × E) := {p | ∀ i : Fin m, r₀ ≤ ‖p.1 - a' i‖}
  have hD1_closed : IsClosed D1 := by
    have hD1_eq : D1 = ⋂ i : Fin m, {p : E × E | r₀ ≤ ‖p.1 - a' i‖} := by
      ext p; simp [D1]
    rw [hD1_eq]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_fst.sub continuous_const).norm
  have hcont_W : ContinuousOn (fun p : E × E => bad2W q jStar a' p.1) D1 := by
    unfold bad2W bgField
    refine continuousOn_finset_sum _ fun j hj => ?_
    have hjne : j ≠ jStar := (Finset.mem_erase.mp hj).1
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hjne
    simp only [ins, Fin.insertNth_apply_succAbove]
    refine (continuousOn_const.div (((continuous_fst.sub continuous_const).norm.pow 3).continuousOn)
      (fun p (hp : p ∈ D1) => pow_ne_zero 3 (by
        have hl : r₀ ≤ ‖p.1 - a' l‖ := hp l
        change ‖p.1 - a' l‖ ≠ 0
        linarith))).smul
      (continuous_fst.sub continuous_const).continuousOn
  let D2 : Set (E × E) := D1 ∩ {p | |q jStar| / (3 * R) ^ 2 ≤ ‖bad2W q jStar a' p.1‖}
  have hD2_closed : IsClosed D2 :=
    isClosed_inter_le hD1_closed continuousOn_const hcont_W.norm
  have hW_ne : ∀ p ∈ D2, bad2W q jStar a' p.1 ≠ 0 := fun p hp => by
    have hpos : 0 < |q jStar| / (3 * R) ^ 2 := div_pos (abs_pos.mpr (hq jStar)) (by positivity)
    have hle : |q jStar| / (3 * R) ^ 2 ≤ ‖bad2W q jStar a' p.1‖ := hp.2
    exact norm_ne_zero_iff.mp (by linarith)
  have hcont_g : ContinuousOn (fun p : E × E => bad2g q jStar a' p.1) D2 := by
    unfold bad2g Kinv
    refine continuous_fst.continuousOn.sub ?_
    have hnegW : ContinuousOn (fun p : E × E => -bad2W q jStar a' p.1) D2 :=
      (hcont_W.mono Set.inter_subset_left).neg
    have hden : ContinuousOn (fun p : E × E => ‖-bad2W q jStar a' p.1‖ * Real.sqrt ‖-bad2W q jStar a' p.1‖) D2 :=
      hnegW.norm.mul (Real.continuous_sqrt.comp_continuousOn hnegW.norm)
    refine (continuousOn_const.div hden ?_).smul hnegW
    intro p hp
    have hpos : 0 < ‖-bad2W q jStar a' p.1‖ := norm_pos_iff.mpr (neg_ne_zero.mpr (hW_ne p hp))
    exact (mul_pos hpos (Real.sqrt_pos.mpr hpos)).ne'
  let D3 : Set (E × E) := D2 ∩ {p | r₀ ≤ ‖p.1 - bad2g q jStar a' p.1‖}
  have hD3_closed : IsClosed D3 :=
    isClosed_inter_le hD2_closed continuousOn_const (continuous_fst.continuousOn.sub hcont_g).norm
  have hcont_site : ∀ j : Fin (m + 1),
      ContinuousOn (fun p : E × E => p.1 - ins jStar (bad2g q jStar a' p.1) a' j) D3 := fun j => by
    refine Fin.succAboveCases jStar ?_ ?_ j
    · simp only [ins, Fin.insertNth_apply_same]
      exact continuous_fst.continuousOn.sub (hcont_g.mono Set.inter_subset_left)
    · intro l
      simp only [ins, Fin.insertNth_apply_succAbove]
      exact (continuous_fst.sub continuous_const).continuousOn
  have hsite_ge : ∀ p ∈ D3, ∀ j : Fin (m + 1),
      r₀ ≤ ‖p.1 - ins jStar (bad2g q jStar a' p.1) a' j‖ := fun p hp j => by
    refine Fin.succAboveCases jStar ?_ ?_ j
    · simpa [ins] using hp.2
    · intro l; simpa [ins] using hp.1.1 l
  have hcont_term : ∀ j : Fin (m + 1),
      ContinuousOn (fun p : E × E => |q j| / ‖p.1 - ins jStar (bad2g q jStar a' p.1) a' j‖ ^ 3) D3 := fun j =>
    continuousOn_const.div ((hcont_site j).norm.pow 3)
      (fun p hp => pow_ne_zero 3 (by linarith [hsite_ge p hp j]))
  have hcont_B : ContinuousOn (fun p : E × E => fieldMagB q (ins jStar (bad2g q jStar a' p.1) a') p.1) D3 := by
    unfold fieldMagB
    exact continuousOn_finsetSum _ fun j _ => hcont_term j
  have hcont_dF : ContinuousOn (fun p : E × E =>
      dField q (ins jStar (bad2g q jStar a' p.1) a') p.1 p.2) D3 := by
    have heq : (fun p : E × E => dField q (ins jStar (bad2g q jStar a' p.1) a') p.1 p.2) =
        fun p => ∑ j, q j • dK (p.1 - ins jStar (bad2g q jStar a' p.1) a' j) p.2 := by
      funext p; simp [dField]
    rw [heq]
    refine continuousOn_finsetSum _ fun j _ => ?_
    have hpair : ContinuousOn (fun p : E × E => (p.1 - ins jStar (bad2g q jStar a' p.1) a' j, p.2)) D3 :=
      (hcont_site j).prodMk continuous_snd.continuousOn
    exact ((continuousOn_dK_norm_ge hr₀).comp hpair (fun p hp => hsite_ge p hp j)).const_smul (q j)
  have hCcomp_eq : bad2Ccomp q a₀ R ρ r₀ δ jStar a' =
      (K ∩ D3) ∩
      (D3 ∩ {p | bad2g q jStar a' p.1 ∈ Metric.closedBall (a₀ jStar) (ρ / 2)}) ∩
      (⋂ j : Fin (m + 1), D3 ∩ {p | |q j| / ‖p.1 - ins jStar (bad2g q jStar a' p.1) a' j‖ ^ 3 ≤
        |q jStar| / ‖p.1 - bad2g q jStar a' p.1‖ ^ 3}) ∩
      (D3 ∩ {p | ‖dField q (ins jStar (bad2g q jStar a' p.1) a') p.1 p.2‖ ≤
        δ * (3 * R / r₀) * fieldMagB q (ins jStar (bad2g q jStar a' p.1) a') p.1}) := by
    ext p
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      have hD3 : p ∈ D3 := ⟨⟨h3, h4⟩, h5⟩
      exact ⟨⟨⟨⟨⟨h1, h2⟩, hD3⟩, ⟨hD3, h6⟩⟩, Set.mem_iInter.mpr fun j => ⟨hD3, h7 j⟩⟩, ⟨hD3, h8⟩⟩
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, ⟨⟨h3, h4⟩, h5⟩⟩, ⟨_, h6⟩⟩, h7⟩, ⟨_, h8⟩⟩
      exact ⟨h1, h2, h3, h4, h5, h6, fun j => (Set.mem_iInter.mp h7 j).2, h8⟩
  have hCcomp_closed : IsClosed (bad2Ccomp q a₀ R ρ r₀ δ jStar a') := by
    rw [hCcomp_eq]
    refine (((hK_comp.isClosed.inter hD3_closed).inter ?_).inter ?_).inter ?_
    · exact (hcont_g.mono Set.inter_subset_left).preimage_isClosed_of_isClosed hD3_closed
        isClosed_closedBall
    · refine isClosed_iInter fun j => ?_
      have hrhs : ContinuousOn (fun p : E × E => |q jStar| / ‖p.1 - bad2g q jStar a' p.1‖ ^ 3) D3 := by
        simpa [ins] using hcont_term jStar
      exact isClosed_inter_le hD3_closed (hcont_term j) hrhs
    · exact isClosed_inter_le hD3_closed hcont_dF.norm (continuousOn_const.mul hcont_B)
  have hCcomp_comp : IsCompact (bad2Ccomp q a₀ R ρ r₀ δ jStar a') :=
    hK_comp.of_isClosed_subset hCcomp_closed (fun p hp => ⟨hp.1, hp.2.1⟩)
  exact (hCcomp_comp.image continuous_fst).isClosed.measurableSet

lemma bad2_fiber_subset {m : ℕ} (q : Fin (m + 1) → ℝ) (hq : ∀ j, q j ≠ 0)
    (a₀ : Fin (m + 1) → E) {R ρ r₀ δ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hr₀ : 0 < r₀)
    (hδ : 0 < δ) (hρR : ρ < R) (ha₀ : ∀ j, a₀ j ∈ Metric.ball 0 R)
    (jStar : Fin (m + 1)) (a' : Fin m → E) :
    {y ∈ Metric.ball (a₀ jStar) (ρ / 2) |
      ins jStar y a' ∈ Bad2Idx q a₀ R ρ r₀ δ jStar} ⊆
      bad2g q jStar a' '' bad2S q a₀ R ρ r₀ δ jStar a' := by
  intro y hy
  rcases hy with ⟨hy_ball, hy_bad⟩
  rw [Bad2Idx, Set.mem_iUnion] at hy_bad
  rcases hy_bad with ⟨k, ⟨a, x, u⟩, hcomp, hfst⟩
  dsimp only at hfst
  subst hfst
  rcases hcomp with ⟨ha_cb, hx_cb, hu_sph, hr_ge, hF_zero, hdom, j_bad, hcond_bad⟩
  have haway_bg : ∀ i : Fin m, r₀ ≤ ‖x - a' i‖ := fun i => by
    simpa [ins] using hr_ge (jStar.succAbove i)
  have haway_star : r₀ ≤ ‖x - y‖ := by
    simpa [ins] using hr_ge jStar
  have hxy_ne : x - y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hF_split : field q (ins jStar y a') x = q jStar • K (x - y) + bad2W q jStar a' x := by
    rw [field, ← bad2W_eq q jStar a' y x, bgField, ← Finset.add_sum_erase _ _ (Finset.mem_univ jStar)]
    simp [ins, K, smul_smul, div_eq_mul_inv]
  have hqK_eq : q jStar • K (x - y) = -bad2W q jStar a' x := by
    rw [hF_zero] at hF_split
    exact eq_neg_of_add_eq_zero_left hF_split.symm
  have hgx : bad2g q jStar a' x = y := by
    unfold bad2g
    rw [← hqK_eq, Kinv_K (hq jStar) hxy_ne]
    abel
  have hrmax : ∀ j : Fin (m + 1), ‖x - ins jStar y a' j‖ ≤ 3 * R := by
    intro j
    have hxnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx_cb
    have ha0norm : ‖a₀ j‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using ha₀ j
    have hadist : ‖ins jStar y a' j - a₀ j‖ ≤ ρ / 2 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using ha_cb j
    have hanorm : ‖ins jStar y a' j‖ ≤ ‖a₀ j‖ + ‖ins jStar y a' j - a₀ j‖ := by
      calc ‖ins jStar y a' j‖ = ‖a₀ j + (ins jStar y a' j - a₀ j)‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    calc ‖x - ins jStar y a' j‖ ≤ ‖x‖ + ‖ins jStar y a' j‖ := norm_sub_le _ _
      _ ≤ 3 * R := by linarith
  have hW_low : |q jStar| / (3 * R) ^ 2 ≤ ‖bad2W q jStar a' x‖ := by
    have hnorm := congrArg norm hqK_eq
    rw [norm_neg, K, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr (pow_pos (norm_pos_iff.mpr hxy_ne) 3))] at hnorm
    have hsimp : |q jStar| * (‖x - y‖ ^ 3)⁻¹ * ‖x - y‖ = |q jStar| / ‖x - y‖ ^ 2 := by
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy_ne
      field_simp
    rw [hsimp] at hnorm
    rw [← hnorm]
    have hxy3 : ‖x - y‖ ≤ 3 * R := by simpa [ins] using hrmax jStar
    exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos (norm_pos_iff.mpr hxy_ne) 2)
      (pow_le_pow_left₀ (norm_nonneg _) hxy3 2)
  have hA_le_B : fieldMagA q (ins jStar y a') x ≤ 3 * R * fieldMagB q (ins jStar y a') x := by
    rw [fieldMagA, fieldMagB, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hrj : 0 < ‖x - ins jStar y a' j‖ := by linarith [hr_ge j]
    have heq : |q j| / ‖x - ins jStar y a' j‖ ^ 2 =
        ‖x - ins jStar y a' j‖ * (|q j| / ‖x - ins jStar y a' j‖ ^ 3) := by
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_right (hrmax j) (div_nonneg (abs_nonneg _) (pow_nonneg hrj.le 3))
  have hdF_small : ‖dField q (ins jStar y a') x u‖ ≤
      δ * (3 * R / r₀) * fieldMagB q (ins jStar y a') x := by
    have h1m : (1 : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1) := le_add_of_nonneg_right (by positivity)
    have hrj : r₀ ≤ ‖x - ins jStar y a' j_bad‖ := hr_ge j_bad
    have hstep : (1 / δ) * r₀ * ‖dField q (ins jStar y a') x u‖ ≤
        fieldMagA q (ins jStar y a') x := by
      have hstep0 : (1 / δ) * r₀ * ‖dField q (ins jStar y a') x u‖ ≤
          (1 + 1 / ((k : ℝ) + 1)) * (1 / δ) * ‖x - ins jStar y a' j_bad‖ *
            ‖dField q (ins jStar y a') x u‖ := by
        calc (1 / δ) * r₀ * ‖dField q (ins jStar y a') x u‖
            = 1 * (1 / δ) * r₀ * ‖dField q (ins jStar y a') x u‖ := by ring
          _ ≤ (1 + 1 / ((k : ℝ) + 1)) * (1 / δ) * ‖x - ins jStar y a' j_bad‖ *
                ‖dField q (ins jStar y a') x u‖ := by gcongr
      exact hstep0.trans hcond_bad
    have hBstep := hstep.trans hA_le_B
    have hdiv : (1 / δ) * r₀ > 0 := by positivity
    calc ‖dField q (ins jStar y a') x u‖
        ≤ (3 * R * fieldMagB q (ins jStar y a') x) / ((1 / δ) * r₀) :=
          (le_div_iff₀' hdiv).mpr hBstep
      _ = δ * (3 * R / r₀) * fieldMagB q (ins jStar y a') x := by field_simp
  refine ⟨x, ⟨(x, u), ?_, rfl⟩, hgx⟩
  refine ⟨hx_cb, hu_sph, haway_bg, hW_low, ?_, ?_, ?_, ?_⟩
  · rwa [hgx]
  · rw [hgx]; exact Metric.ball_subset_closedBall hy_ball
  · intro j; rw [hgx]; simpa [ins] using hdom j
  · rwa [hgx]

lemma bad2_g_diff_and_det {m : ℕ} (q : Fin (m + 1) → ℝ) (hq : ∀ j, q j ≠ 0)
    (a₀ : Fin (m + 1) → E) {R ρ r₀ δ : ℝ} (hR : 0 < R) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (jStar : Fin (m + 1)) (a' : Fin m → E)
    {x : E} (hx : x ∈ bad2S q a₀ R ρ r₀ δ jStar a') :
    HasFDerivWithinAt (bad2g q jStar a') (fderiv ℝ (bad2g q jStar a') x)
      (bad2S q a₀ R ρ r₀ δ jStar a') x ∧
    |(fderiv ℝ (bad2g q jStar a') x).det| ≤ 36 * ((m + 1 : ℕ) : ℝ) ^ 3 * δ * (R / r₀) := by
  rcases hx with ⟨⟨x', u⟩, hp, rfl⟩
  dsimp only at *
  rcases hp with ⟨hx_cb, hu_sph, haway_bg, hW_low, hr_star, hg_cb, hdom, hdF_small⟩
  have hW_ne : bad2W q jStar a' x' ≠ 0 := by
    have hpos : 0 < |q jStar| / (3 * R) ^ 2 := div_pos (abs_pos.mpr (hq jStar)) (by positivity)
    exact norm_ne_zero_iff.mp (by linarith)
  have haway_a0 : ∀ j, j ≠ jStar → x' ≠ ins jStar 0 a' j := by
    intro j hj
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    have := haway_bg l
    simp only [ins, Fin.insertNth_apply_succAbove]
    exact sub_ne_zero.mp (norm_ne_zero_iff.mp (by linarith))
  have haway_full : ∀ j, x' ≠ ins jStar (bad2g q jStar a' x') a' j := by
    intro j
    refine Fin.succAboveCases jStar ?_ ?_ j
    · simp only [ins, Fin.insertNth_apply_same]
      exact sub_ne_zero.mp (norm_ne_zero_iff.mp (by linarith))
    · intro l
      simp only [ins, Fin.insertNth_apply_succAbove]
      exact sub_ne_zero.mp (norm_ne_zero_iff.mp (by linarith [haway_bg l]))
  have hW_has : HasFDerivAt (bad2W q jStar a') (dBgField q (ins jStar 0 a') jStar x') x' :=
    hasFDerivAt_bgField q (ins jStar 0 a') jStar haway_a0
  have hg_d : DifferentiableAt ℝ (bad2g q jStar a') x' := by
    have h1 : DifferentiableAt ℝ (fun z : E => Kinv (q jStar) (-bad2W q jStar a' z)) x' :=
      DifferentiableAt.comp (f := fun z : E => -bad2W q jStar a' z) (g := Kinv (q jStar)) x'
        (differentiableAt_Kinv (neg_ne_zero.mpr hW_ne)) hW_has.differentiableAt.neg
    exact differentiableAt_id.sub h1
  refine ⟨hg_d.hasFDerivAt.hasFDerivWithinAt, ?_⟩
  have hsub_has : HasFDerivAt (fun z : E => z - bad2g q jStar a' z)
      (ContinuousLinearMap.id ℝ E - fderiv ℝ (bad2g q jStar a') x') x' :=
    (hasFDerivAt_id x').sub hg_d.hasFDerivAt
  have hxg_ne : x' - bad2g q jStar a' x' ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hcomp_has : HasFDerivAt (fun z : E => q jStar • K (z - bad2g q jStar a' z) + bad2W q jStar a' z)
      ((q jStar • dK (x' - bad2g q jStar a' x')).comp
          (ContinuousLinearMap.id ℝ E - fderiv ℝ (bad2g q jStar a') x') +
        dBgField q (ins jStar 0 a') jStar x') x' := by
    have h1 := ((hasFDerivAt_K hxg_ne).comp x' hsub_has |>.const_smul (q jStar)).add hW_has
    convert! h1 using 1
  have hzero_ev : (fun z : E => q jStar • K (z - bad2g q jStar a' z) + bad2W q jStar a' z) =ᶠ[𝓝 x'] 0 := by
    have hcontW : ContinuousAt (bad2W q jStar a') x' := hW_has.continuousAt
    have hne_ev : ∀ᶠ z in 𝓝 x', bad2W q jStar a' z ≠ 0 := hcontW.eventually_ne hW_ne
    filter_upwards [hne_ev] with z hz
    have hspec := Kinv_spec (hq jStar) (neg_ne_zero.mpr hz)
    have hzsub : z - bad2g q jStar a' z = Kinv (q jStar) (-bad2W q jStar a' z) := by simp [bad2g]
    rw [hzsub, hspec.2.2, neg_add_cancel]
    rfl
  have hderiv_zero : (q jStar • dK (x' - bad2g q jStar a' x')).comp
        (ContinuousLinearMap.id ℝ E - fderiv ℝ (bad2g q jStar a') x') +
      dBgField q (ins jStar 0 a') jStar x' = 0 := by
    have h0 : HasFDerivAt (0 : E → E) (0 : E →L[ℝ] E) x' := hasFDerivAt_const 0 x'
    exact (hcomp_has.congr_of_eventuallyEq hzero_ev.symm).unique h0
  have hcomp_eq : (q jStar • dK (x' - bad2g q jStar a' x')).comp (fderiv ℝ (bad2g q jStar a') x') =
      dField q (ins jStar (bad2g q jStar a' x') a') x' := by
    have hsplit : dField q (ins jStar (bad2g q jStar a' x') a') x' =
        q jStar • dK (x' - bad2g q jStar a' x') + dBgField q (ins jStar 0 a') jStar x' := by
      rw [dField, ← bad2dW_eq q jStar a' (bad2g q jStar a' x') x', dBgField,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ jStar)]
      simp [ins]
    rw [hsplit]
    apply ContinuousLinearMap.ext
    intro v
    have h0v := congrArg (fun L : E →L[ℝ] E => L v) hderiv_zero
    simp only [add_apply, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      zero_apply, map_sub] at h0v
    have hcalc : (q jStar • dK (x' - bad2g q jStar a' x')) (fderiv ℝ (bad2g q jStar a') x' v) =
        (q jStar • dK (x' - bad2g q jStar a' x')) v + dBgField q (ins jStar 0 a') jStar x' v := by
      calc (q jStar • dK (x' - bad2g q jStar a' x')) (fderiv ℝ (bad2g q jStar a') x' v)
          = (q jStar • dK (x' - bad2g q jStar a' x')) (fderiv ℝ (bad2g q jStar a') x' v) + 0 :=
            (add_zero _).symm
        _ = (q jStar • dK (x' - bad2g q jStar a' x')) (fderiv ℝ (bad2g q jStar a') x' v) +
              ((q jStar • dK (x' - bad2g q jStar a' x')) v -
                (q jStar • dK (x' - bad2g q jStar a' x')) (fderiv ℝ (bad2g q jStar a') x' v) +
                dBgField q (ins jStar 0 a') jStar x' v) := by rw [h0v]
        _ = (q jStar • dK (x' - bad2g q jStar a' x')) v +
              dBgField q (ins jStar 0 a') jStar x' v := by abel
    simpa [ContinuousLinearMap.comp_apply, add_apply] using hcalc
  have hdet_mul : |(q jStar • dK (x' - bad2g q jStar a' x')).det| *
      |(fderiv ℝ (bad2g q jStar a') x').det| =
      |(dField q (ins jStar (bad2g q jStar a' x') a') x').det| := by
    rw [← abs_mul, ← hcomp_eq]
    change |LinearMap.det (q jStar • dK (x' - bad2g q jStar a' x')).toLinearMap *
      LinearMap.det (fderiv ℝ (bad2g q jStar a') x').toLinearMap| =
      |LinearMap.det ((q jStar • dK (x' - bad2g q jStar a' x')).toLinearMap.comp
        (fderiv ℝ (bad2g q jStar a') x').toLinearMap)|
    rw [LinearMap.det_comp]
  let B : ℝ := fieldMagB q (ins jStar (bad2g q jStar a' x') a') x'
  have hB_pos : 0 < B := by
    have hterm : 0 < |q jStar| / ‖x' - bad2g q jStar a' x'‖ ^ 3 :=
      div_pos (abs_pos.mpr (hq jStar)) (pow_pos (norm_pos_iff.mpr hxg_ne) 3)
    have hsingle := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => |q j| / ‖x' - ins jStar (bad2g q jStar a' x') a' j‖ ^ 3)
      (fun j _ => div_nonneg (abs_nonneg _) (pow_nonneg (norm_nonneg _) 3)) (Finset.mem_univ jStar)
    simp only [ins, Fin.insertNth_apply_same] at hsingle
    exact lt_of_lt_of_le hterm hsingle
  have hB_le : B ≤ ((m + 1 : ℕ) : ℝ) * (|q jStar| / ‖x' - bad2g q jStar a' x'‖ ^ 3) := by
    calc B = ∑ j : Fin (m + 1), |q j| / ‖x' - ins jStar (bad2g q jStar a' x') a' j‖ ^ 3 := rfl
      _ ≤ ∑ _j : Fin (m + 1), |q jStar| / ‖x' - bad2g q jStar a' x'‖ ^ 3 :=
          Finset.sum_le_sum fun j _ => hdom j
      _ = ((m + 1 : ℕ) : ℝ) * (|q jStar| / ‖x' - bad2g q jStar a' x'‖ ^ 3) := by
          simp
  have hden_low : 2 * (B / ((m + 1 : ℕ) : ℝ)) ^ 3 ≤
      |(q jStar • dK (x' - bad2g q jStar a' x')).det| := by
    rw [abs_det_smul_dK (q jStar) hxg_ne]
    have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hdiv : B / ((m + 1 : ℕ) : ℝ) ≤ |q jStar| / ‖x' - bad2g q jStar a' x'‖ ^ 3 :=
      (div_le_iff₀' hn_pos).mpr hB_le
    gcongr
  have hnum_up : |(dField q (ins jStar (bad2g q jStar a' x') a') x').det| ≤
      24 * δ * (3 * R / r₀) * B ^ 3 := by
    have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
    have h6 := abs_det_le_six_mul_apply_mul_opNorm_sq
      (dField q (ins jStar (bad2g q jStar a' x') a') x') hu1
    have hop := opNorm_dField_le q (ins jStar (bad2g q jStar a' x') a') haway_full
    have hsq : ‖dField q (ins jStar (bad2g q jStar a' x') a') x'‖ ^ 2 ≤ (2 * B) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hop 2
    calc |(dField q (ins jStar (bad2g q jStar a' x') a') x').det|
        ≤ 6 * ‖dField q (ins jStar (bad2g q jStar a' x') a') x' u‖ *
            ‖dField q (ins jStar (bad2g q jStar a' x') a') x'‖ ^ 2 := h6
      _ ≤ 6 * (δ * (3 * R / r₀) * B) * (2 * B) ^ 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hdF_small (by norm_num)) hsq
            (sq_nonneg _) (by positivity)
      _ = 24 * δ * (3 * R / r₀) * B ^ 3 := by ring
  have hden_pos : 0 < 2 * (B / ((m + 1 : ℕ) : ℝ)) ^ 3 := by positivity
  have hmul_le : (2 * (B / ((m + 1 : ℕ) : ℝ)) ^ 3) * |(fderiv ℝ (bad2g q jStar a') x').det| ≤
      24 * δ * (3 * R / r₀) * B ^ 3 := by
    calc (2 * (B / ((m + 1 : ℕ) : ℝ)) ^ 3) * |(fderiv ℝ (bad2g q jStar a') x').det|
        ≤ |(q jStar • dK (x' - bad2g q jStar a' x')).det| *
            |(fderiv ℝ (bad2g q jStar a') x').det| :=
          mul_le_mul_of_nonneg_right hden_low (abs_nonneg _)
      _ = |(dField q (ins jStar (bad2g q jStar a' x') a') x').det| := hdet_mul
      _ ≤ 24 * δ * (3 * R / r₀) * B ^ 3 := hnum_up
  calc |(fderiv ℝ (bad2g q jStar a') x').det|
      ≤ (24 * δ * (3 * R / r₀) * B ^ 3) / (2 * (B / ((m + 1 : ℕ) : ℝ)) ^ 3) :=
        (le_div_iff₀' hden_pos).mpr hmul_le
    _ = 36 * ((m + 1 : ℕ) : ℝ) ^ 3 * δ * (R / r₀) := by
        have hBne : B ≠ 0 := hB_pos.ne'
        have hnne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
        ring

lemma volume_bad2_fiber {m : ℕ} (q : Fin (m + 1) → ℝ) (hq : ∀ j, q j ≠ 0)
    (a₀ : Fin (m + 1) → E) {R ρ r₀ δ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hr₀ : 0 < r₀)
    (hδ : 0 < δ) (hρR : ρ < R)
    (ha₀ : ∀ j, a₀ j ∈ Metric.ball 0 R)
    (jStar : Fin (m + 1))
    (a' : Fin m → E) (_ha' : ∀ i, a' i ∈ Metric.ball (a₀ (jStar.succAbove i)) (ρ / 2)) :
    volume {y ∈ Metric.ball (a₀ jStar) (ρ / 2) |
      ins jStar y a' ∈ Bad2Idx q a₀ R ρ r₀ δ jStar} ≤
      ENNReal.ofReal (288 * ((m + 1 : ℕ) : ℝ) ^ 3 * δ * (R / r₀) * (R / ρ) ^ 3) *
        volume (Metric.ball (a₀ jStar) (ρ / 2)) := by
  have hs_meas := measurableSet_bad2S q hq a₀ hR hr₀ jStar a' (ρ := ρ) (δ := δ)
  have hfiber_sub := bad2_fiber_subset q hq a₀ hR hρ hr₀ hδ hρR ha₀ jStar a'
  have hs_sub : bad2S q a₀ R ρ r₀ δ jStar a' ⊆ Metric.closedBall (0 : E) R := by
    rintro x ⟨⟨x', u⟩, hp, rfl⟩
    exact hp.1
  have hjac := MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv (μ := volume) hs_meas
    (fun x hx => (bad2_g_diff_and_det q hq a₀ hR hr₀ hδ jStar a' hx).1)
  have hvol_s : volume (bad2g q jStar a' '' bad2S q a₀ R ρ r₀ δ jStar a') ≤
      ENNReal.ofReal (36 * ((m + 1 : ℕ) : ℝ) ^ 3 * δ * (R / r₀)) *
        volume (Metric.closedBall (0 : E) R) := by
    calc volume (bad2g q jStar a' '' bad2S q a₀ R ρ r₀ δ jStar a')
        ≤ ∫⁻ x in bad2S q a₀ R ρ r₀ δ jStar a',
            ENNReal.ofReal |(fderiv ℝ (bad2g q jStar a') x).det| ∂volume := hjac
      _ ≤ ∫⁻ _x in bad2S q a₀ R ρ r₀ δ jStar a',
            ENNReal.ofReal (36 * ((m + 1 : ℕ) : ℝ) ^ 3 * δ * (R / r₀)) ∂volume := by
          apply setLIntegral_mono_ae' hs_meas
          filter_upwards with x hx
          exact ENNReal.ofReal_le_ofReal (bad2_g_diff_and_det q hq a₀ hR hr₀ hδ jStar a' hx).2
      _ = ENNReal.ofReal (36 * ((m + 1 : ℕ) : ℝ) ^ 3 * δ * (R / r₀)) *
            volume (bad2S q a₀ R ρ r₀ δ jStar a') :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (36 * ((m + 1 : ℕ) : ℝ) ^ 3 * δ * (R / r₀)) *
            volume (Metric.closedBall (0 : E) R) := by
          gcongr
  have hvol_ratio : volume (Metric.closedBall (0 : E) R) =
      ENNReal.ofReal (8 * (R / ρ) ^ 3) * volume (Metric.ball (a₀ jStar) (ρ / 2)) := by
    rw [EuclideanSpace.volume_closedBall_fin_three, EuclideanSpace.volume_ball_fin_three,
      ← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_pow (by positivity : 0 ≤ ρ / 2), ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hρne : ρ ≠ 0 := hρ.ne'
    field_simp
    ring
  calc volume {y ∈ Metric.ball (a₀ jStar) (ρ / 2) |
          ins jStar y a' ∈ Bad2Idx q a₀ R ρ r₀ δ jStar}
      ≤ volume (bad2g q jStar a' '' bad2S q a₀ R ρ r₀ δ jStar a') := measure_mono hfiber_sub
    _ ≤ ENNReal.ofReal (36 * ((m + 1 : ℕ) : ℝ) ^ 3 * δ * (R / r₀)) *
          (ENNReal.ofReal (8 * (R / ρ) ^ 3) * volume (Metric.ball (a₀ jStar) (ρ / 2))) := by
        rw [← hvol_ratio]; exact hvol_s
    _ = ENNReal.ofReal (288 * ((m + 1 : ℕ) : ℝ) ^ 3 * δ * (R / r₀) * (R / ρ) ^ 3) *
          volume (Metric.ball (a₀ jStar) (ρ / 2)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

/- Section 6: Assemble the global measure bound and prove H2 -/

theorem smoothed_conditioning :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2.H2 := by
  refine ⟨2 ^ 24, ?_⟩
  intro n hn q a₀ R ρ hq hR hρ ha₀ hsep
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hn_real : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  have hρR : ρ < R := by
    let i0 : Fin (m + 1) := ⟨0, by omega⟩
    let i1 : Fin (m + 1) := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := by intro h; exact absurd (congrArg Fin.val h) (by norm_num)
    have h2r := hsep i0 i1 hne
    have h0 : dist (a₀ i0) 0 < R := Metric.mem_ball.mp (ha₀ i0)
    have h1 : dist (a₀ i1) 0 < R := Metric.mem_ball.mp (ha₀ i1)
    have htri := dist_triangle (a₀ i0) 0 (a₀ i1)
    rw [dist_comm 0 (a₀ i1)] at htri
    linarith
  let η : ℝ := ρ / (32 * ((m + 1 : ℕ) : ℝ) ^ 2)
  let r₀ : ℝ := η / 64
  let Cval : ℝ := ((2 ^ 24 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 6 * (R / ρ) ^ 4
  let δ : ℝ := 1 / Cval
  have hη_pos : 0 < η := by positivity
  have hr₀_pos : 0 < r₀ := by positivity
  have hCval_pos : 0 < Cval := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hηρ : η ≤ ρ / 4 := by
    dsimp [η]
    have h4 : (4 : ℝ) ≤ 32 * ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left hρ.le (by norm_num) h4
  -- Product measure on S = ∏ j, ball (a₀ j) (ρ / 2)
  let sb : Fin (m + 1) → Set E := fun j => Metric.ball (a₀ j) (ρ / 2)
  let μ : Measure (Fin (m + 1) → E) := Measure.pi (fun j => (volume : Measure E).restrict (sb j))
  have hsb_meas : ∀ j, MeasurableSet (sb j) := fun j => measurableSet_ball
  have hsb_fin : ∀ j, volume (sb j) ≠ ∞ := fun j => by
    rw [show sb j = Metric.ball (a₀ j) (ρ / 2) from rfl, EuclideanSpace.volume_ball_fin_three]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hsb_pos : ∀ j, 0 < volume (sb j) := fun j => by
    rw [show sb j = Metric.ball (a₀ j) (ρ / 2) from rfl, EuclideanSpace.volume_ball_fin_three]
    exact ENNReal.mul_pos (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by positivity)) 3).ne'
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hμ_univ_pos : 0 < μ Set.univ := by
    rw [Measure.pi_univ, pos_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    rw [Measure.restrict_apply_univ]
    exact (hsb_pos j).ne'
  have hμ_univ_top : μ Set.univ ≠ ∞ := by
    rw [Measure.pi_univ]
    refine ENNReal.prod_ne_top fun j _ => ?_
    rw [Measure.restrict_apply_univ]
    exact hsb_fin j
  -- Define total Bad set
  let Bad1 : Set (Fin (m + 1) → E) :=
    ⋃ j₀ : Fin (m + 1), ⋃ j₁ ∈ Finset.univ.erase j₀, Bad1Pair q η j₀ j₁
  let Bad2 : Set (Fin (m + 1) → E) :=
    ⋃ jStar : Fin (m + 1), Bad2Idx q a₀ R ρ r₀ δ jStar
  -- Bound μ Bad1 ≤ (1/16) * μ Set.univ
  have hBad1_le : μ Bad1 ≤ ENNReal.ofReal (1 / 16) * μ Set.univ := by
    calc μ Bad1
        ≤ ∑ j₀ : Fin (m + 1), μ (⋃ j₁ ∈ Finset.univ.erase j₀, Bad1Pair q η j₀ j₁) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ j₀ : Fin (m + 1), ∑ j₁ ∈ Finset.univ.erase j₀, μ (Bad1Pair q η j₀ j₁) := by
          apply Finset.sum_le_sum; intro j₀ _
          exact measure_biUnion_finset_le _ _
      _ ≤ ∑ j₀ : Fin (m + 1), ∑ _j₁ ∈ Finset.univ.erase j₀,
            ENNReal.ofReal (2048 * ((m + 1 : ℕ) : ℝ) ^ 3 * (η / ρ) ^ 3) * μ Set.univ := by
          apply Finset.sum_le_sum; intro j₀ _
          apply Finset.sum_le_sum; intro j₁ hj₁
          have hne : j₀ ≠ j₁ := (Finset.mem_erase.mp hj₁).1.symm
          exact pi_measure_le_of_fiber_le sb hsb_meas hsb_fin j₁
            (measurableSet_Bad1Pair q η j₀ j₁)
            (fun a' ha' => volume_bad1_fiber q hq a₀ hρ hη_pos hsep j₀ j₁ hne a' ha')
      _ ≤ ∑ _j₀ : Fin (m + 1), ∑ _j₁ : Fin (m + 1),
            ENNReal.ofReal (2048 * ((m + 1 : ℕ) : ℝ) ^ 3 * (η / ρ) ^ 3) * μ Set.univ := by
          apply Finset.sum_le_sum; intro j₀ _
          exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      _ = (((m + 1 : ℕ) : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)) *
            (ENNReal.ofReal (2048 * ((m + 1 : ℕ) : ℝ) ^ 3 * (η / ρ) ^ 3) * μ Set.univ) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 *
            (2048 * ((m + 1 : ℕ) : ℝ) ^ 3 * (η / ρ) ^ 3)) * μ Set.univ := by
          rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
      _ ≤ ENNReal.ofReal (1 / 16) * μ Set.univ := by
          gcongr
          have hsimp : ((m + 1 : ℕ) : ℝ) ^ 2 *
              (2048 * ((m + 1 : ℕ) : ℝ) ^ 3 * (η / ρ) ^ 3) = 1 / (16 * ((m + 1 : ℕ) : ℝ)) := by
            dsimp [η]
            have hρne : ρ ≠ 0 := hρ.ne'
            have hnne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
            ring
          rw [hsimp]
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  -- Bound μ Bad2 ≤ (1/16) * μ Set.univ
  have hBad2_le : μ Bad2 ≤ ENNReal.ofReal (1 / 16) * μ Set.univ := by
    calc μ Bad2
        ≤ ∑ jStar : Fin (m + 1), μ (Bad2Idx q a₀ R ρ r₀ δ jStar) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _jStar : Fin (m + 1),
            ENNReal.ofReal (288 * ((m + 1 : ℕ) : ℝ) ^ 3 * δ * (R / r₀) * (R / ρ) ^ 3) *
              μ Set.univ := by
          apply Finset.sum_le_sum; intro jStar _
          exact pi_measure_le_of_fiber_le sb hsb_meas hsb_fin jStar
            (measurableSet_Bad2Idx q a₀ hr₀_pos jStar)
            (fun a' ha' => volume_bad2_fiber q hq a₀ hR hρ hr₀_pos hδ_pos hρR ha₀ jStar a' ha')
      _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) *
            (288 * ((m + 1 : ℕ) : ℝ) ^ 3 * δ * (R / r₀) * (R / ρ) ^ 3)) * μ Set.univ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (1 / 16) * μ Set.univ := by
          gcongr
          have hsimp : ((m + 1 : ℕ) : ℝ) *
              (288 * ((m + 1 : ℕ) : ℝ) ^ 3 * δ * (R / r₀) * (R / ρ) ^ 3) =
              589824 / (2 ^ 24 : ℝ) := by
            dsimp [δ, Cval, r₀, η]
            have hρne : ρ ≠ 0 := hρ.ne'
            have hRne : R ≠ 0 := hR.ne'
            have hnne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            push_cast
            field_simp
            ring
          rw [hsimp]
          norm_num
  -- Therefore μ (Bad1 ∪ Bad2) < μ Set.univ, so some a ∈ ∏ sb j avoids Bad1 ∪ Bad2
  let Sprod : Set (Fin (m + 1) → E) := Set.univ.pi sb
  have hSprod_eq : μ Sprod = μ Set.univ := by
    rw [Measure.pi_pi, Measure.pi_univ]
    apply Finset.prod_congr rfl
    intro j _
    simp [Measure.restrict_apply (hsb_meas j)]
  have hBad_lt : μ (Bad1 ∪ Bad2) < μ Sprod := by
    rw [hSprod_eq]
    have hle : μ (Bad1 ∪ Bad2) ≤ ENNReal.ofReal (1 / 8) * μ Set.univ := by
      calc μ (Bad1 ∪ Bad2) ≤ μ Bad1 + μ Bad2 := measure_union_le _ _
        _ ≤ ENNReal.ofReal (1 / 16) * μ Set.univ + ENNReal.ofReal (1 / 16) * μ Set.univ :=
            add_le_add hBad1_le hBad2_le
        _ = (ENNReal.ofReal (1 / 16) + ENNReal.ofReal (1 / 16)) * μ Set.univ := by ring
        _ = ENNReal.ofReal (1 / 8) * μ Set.univ := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            congr 1; norm_num
    have hlt : ENNReal.ofReal (1 / 8) * μ Set.univ < 1 * μ Set.univ := by
      refine ENNReal.mul_lt_mul_left hμ_univ_pos.ne' hμ_univ_top ?_
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    simpa using lt_of_le_of_lt hle hlt
  have hex : ∃ a ∈ Sprod, a ∉ Bad1 ∪ Bad2 := by
    by_contra h
    push Not at h
    exact not_le_of_gt hBad_lt (measure_mono h)
  obtain ⟨a, ha_prod, ha_notbad⟩ := hex
  have ha_half : ∀ j, a j ∈ Metric.ball (a₀ j) (ρ / 2) := fun j => ha_prod j (Set.mem_univ j)
  have ha_ball : ∀ j, a j ∈ Metric.ball (a₀ j) ρ := fun j =>
    Metric.ball_subset_ball (by linarith) (ha_half j)
  have ha_not1 : a ∉ Bad1 := fun h => ha_notbad (Or.inl h)
  have ha_not2 : a ∉ Bad2 := fun h => ha_notbad (Or.inr h)
  -- Deduce good background field for every j₀ from a ∉ Bad1
  have hgood1 : ∀ j₀ : Fin (m + 1), η * bgMagB q a j₀ (a j₀) < ‖bgField q a j₀ (a j₀)‖ := by
    intro j₀
    have hne_erase : (Finset.univ.erase j₀).Nonempty := by
      by_cases h0 : j₀ = ⟨0, by omega⟩
      · refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
        intro heq; rw [h0] at heq; exact absurd (congrArg Fin.val heq) (by norm_num)
      · exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨Ne.symm h0, Finset.mem_univ _⟩⟩
    obtain ⟨j₁, hj₁_mem, hj₁_max⟩ := Finset.exists_max_image (Finset.univ.erase j₀)
      (fun j => |q j| / ‖a j₀ - a j‖ ^ 3) hne_erase
    have hdom1 : bgMagB q a j₀ (a j₀) ≤ ((m + 1 : ℕ) : ℝ) * (|q j₁| / ‖a j₀ - a j₁‖ ^ 3) := by
      calc bgMagB q a j₀ (a j₀)
          ≤ ∑ _j ∈ Finset.univ.erase j₀, |q j₁| / ‖a j₀ - a j₁‖ ^ 3 :=
            Finset.sum_le_sum fun j hj => hj₁_max j hj
        _ = ((Finset.univ.erase j₀).card : ℝ) * (|q j₁| / ‖a j₀ - a j₁‖ ^ 3) := by
            simp [nsmul_eq_mul]
        _ ≤ ((m + 1 : ℕ) : ℝ) * (|q j₁| / ‖a j₀ - a j₁‖ ^ 3) := by
            gcongr
            exact_mod_cast (Finset.card_erase_le.trans (by simp))
    by_contra hle
    push Not at hle
    apply ha_not1
    dsimp only [Bad1]
    rw [Set.mem_iUnion]
    refine ⟨j₀, ?_⟩
    rw [Set.mem_iUnion]
    refine ⟨j₁, ?_⟩
    rw [Set.mem_iUnion]
    exact ⟨hj₁_mem, hdom1, hle⟩
  refine ⟨a, ha_ball, ?_⟩
  intro x hx_eq hxR
  dsimp only
  intro v j
  by_cases hnear : ∃ j₀ : Fin (m + 1), ‖x - a j₀‖ < r₀
  · obtain ⟨j₀, hj₀⟩ := hnear
    have hnc := conditioning_near_charge hn q hq a₀ a hR hρ hη_pos hηρ hρR ha₀ hsep ha_half
      hgood1 hx_eq hxR hj₀ v j
    have hcoef_le : 22 * R / η ≤ Cval := by
      have h1 : 22 * R / η = 704 * ((m + 1 : ℕ) : ℝ) ^ 2 * (R / ρ) := by
        dsimp [η]; field_simp; ring
      rw [h1]
      dsimp [Cval]
      have hRρ1 : 1 ≤ R / ρ := (one_le_div hρ).mpr hρR.le
      have hn1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by linarith
      have hpow_n : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 6 :=
        pow_le_pow_right₀ hn1 (by norm_num)
      have hpow_R : R / ρ ≤ (R / ρ) ^ 4 := by
        calc R / ρ = (R / ρ) ^ 1 := (pow_one _).symm
          _ ≤ (R / ρ) ^ 4 := pow_le_pow_right₀ hRρ1 (by norm_num)
      have hC24 : (704 : ℝ) ≤ ((2 ^ 24 : ℕ) : ℝ) := by norm_num
      gcongr
      norm_num
    exact hnc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg _)) (norm_nonneg _))
  · push Not at hnear
    by_cases hv : v = 0
    · simp [hv]
    · by_contra hgt
      push Not at hgt
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : E := ‖v‖⁻¹ • v
      have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
      have hx_away : ∀ i, x ≠ a i := (equilibria_iff_field_zero q a x).mp hx_eq |>.1
      have hx_zero : field q a x = 0 := (equilibria_iff_field_zero q a x).mp hx_eq |>.2
      have hderiv : fderiv ℝ (field q a) x = dField q a x := (hasFDerivAt_field q a hx_away).fderiv
      have hgt_u : Cval * ‖x - a j‖ * ‖dField q a x u‖ < fieldMagA q a x := by
        have hgt' : Cval * ‖x - a j‖ * ‖fderiv ℝ (field q a) x v‖ < fieldMagA q a x * ‖v‖ := hgt
        rw [hderiv] at hgt'
        have hdu : ‖dField q a x u‖ = ‖v‖⁻¹ * ‖dField q a x v‖ := by
          simp [u, map_smul, norm_smul]
        rw [hdu]
        have hmul := mul_lt_mul_of_pos_right hgt' (inv_pos.mpr hv_pos)
        have hlhs : Cval * ‖x - a j‖ * ‖dField q a x v‖ * ‖v‖⁻¹ =
            Cval * ‖x - a j‖ * (‖v‖⁻¹ * ‖dField q a x v‖) := by ring
        have hrhs : fieldMagA q a x * ‖v‖ * ‖v‖⁻¹ = fieldMagA q a x := by
          field_simp [hv_pos.ne']
        linarith
      -- Find k : ℕ such that (1 + 1/(k+1)) * Cval * ‖x - a j‖ * ‖dField q a x u‖ ≤ fieldMagA q a x
      obtain ⟨k, hk⟩ : ∃ k : ℕ,
          (1 + 1 / ((k : ℝ) + 1)) * (1 / δ) * ‖x - a j‖ * ‖dField q a x u‖ ≤ fieldMagA q a x := by
        have h1δ : 1 / δ = Cval := by simp [δ]
        rw [h1δ]
        by_cases h0 : Cval * ‖x - a j‖ * ‖dField q a x u‖ = 0
        · refine ⟨0, ?_⟩
          have hAnn : 0 ≤ fieldMagA q a x :=
            Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (sq_nonneg _)
          have hzero : (1 + 1 / ((0 : ℕ) + 1 : ℝ)) * Cval * ‖x - a j‖ * ‖dField q a x u‖ = 0 := by
            calc _ = (1 + 1 / ((0 : ℕ) + 1 : ℝ)) * (Cval * ‖x - a j‖ * ‖dField q a x u‖) := by ring
              _ = 0 := by rw [h0, mul_zero]
          linarith
        · have hpos : 0 < Cval * ‖x - a j‖ * ‖dField q a x u‖ :=
            lt_of_le_of_ne (by positivity) (Ne.symm h0)
          have hgap : 0 < (fieldMagA q a x - Cval * ‖x - a j‖ * ‖dField q a x u‖) /
              (Cval * ‖x - a j‖ * ‖dField q a x u‖) :=
            div_pos (sub_pos.mpr hgt_u) hpos
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hgap
          refine ⟨k, ?_⟩
          have hmul := mul_le_mul_of_nonneg_right hk.le hpos.le
          rw [div_mul_cancel₀ _ hpos.ne'] at hmul
          have hexp : (1 + 1 / ((k : ℝ) + 1)) * Cval * ‖x - a j‖ * ‖dField q a x u‖ =
              Cval * ‖x - a j‖ * ‖dField q a x u‖ +
                1 / ((k : ℝ) + 1) * (Cval * ‖x - a j‖ * ‖dField q a x u‖) := by ring
          linarith
      -- Pick jStar maximizing |q i| / ‖x - a i‖^3
      obtain ⟨jStar, _, hjStar_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1)))
        (fun i => |q i| / ‖x - a i‖ ^ 3) Finset.univ_nonempty
      apply ha_not2
      dsimp only [Bad2]
      rw [Set.mem_iUnion]
      refine ⟨jStar, ?_⟩
      rw [Bad2Idx, Set.mem_iUnion]
      refine ⟨k, (a, x, u), ?_, rfl⟩
      refine ⟨fun i => Metric.ball_subset_closedBall (ha_half i),
        Metric.ball_subset_closedBall hxR,
        by simpa [Metric.mem_sphere, dist_zero_right] using hu_norm,
        hnear, hx_zero, fun i => hjStar_max i (Finset.mem_univ i), j, hk⟩

end OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H2

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2.H2 :=
  OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H2.smoothed_conditioning

