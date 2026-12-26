import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1

open OMA.S_mo_379489 OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

abbrev S := Space 3
abbrev D := Direction 3
abbrev P := D × S

def tb (r : ℝ) (p : P) : Set S :=
  {x : S | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : S)) ≤ r}

def prism (U : S ≃ₗᵢ[ℝ] S) (x₀ : S) (a b c : ℝ) : Set S :=
  (fun z : S => U z + x₀) '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}

lemma volume_box_Icc {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁) (_h2 : a₂ ≤ b₂) :
    volume {z : S | z 0 ∈ Icc a₀ b₀ ∧ z 1 ∈ Icc a₁ b₁ ∧ z 2 ∈ Icc a₂ b₂} =
      ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁) * (b₂ - a₂)) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)
  let box : Set (Fin 3 → ℝ) := Set.univ.pi ![Icc a₀ b₀, Icc a₁ b₁, Icc a₂ b₂]
  have hpre : {z : S | z 0 ∈ Icc a₀ b₀ ∧ z 1 ∈ Icc a₁ b₁ ∧ z 2 ∈ Icc a₂ b₂} =
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' box := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, box, Set.mem_univ_pi]
    constructor
    · rintro ⟨hz0, hz1, hz2⟩ i
      fin_cases i
      · exact hz0
      · exact hz1
      · exact hz2
    · intro h
      exact ⟨h 0, h 1, h 2⟩
  rw [hpre]
  have hmeas_box : MeasurableSet box :=
    MeasurableSet.univ_pi (fun i => by fin_cases i <;> exact measurableSet_Icc)
  rw [hmp.measure_preimage hmeas_box.nullMeasurableSet, volume_pi_pi, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr h0),
    ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1))]

lemma volume_prism (U : S ≃ₗᵢ[ℝ] S) (x₀ : S) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    volume (prism U x₀ a b c) = ENNReal.ofReal (a * b * c) := by
  unfold prism
  have himg : (fun z : S => U z + x₀) '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c} =
      (fun y : S => y + x₀) '' (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) := by
    rw [Set.image_image]
  rw [himg]
  have hadd : volume ((fun y : S => y + x₀) '' (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c})) =
      volume (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) := by
    have hpre : (fun y : S => y + x₀) '' (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) =
        (fun y : S => y + (-x₀)) ⁻¹' (U '' {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨w, hw, rfl⟩
        simpa [add_assoc] using hw
      · intro hy
        exact ⟨y + (-x₀), hy, by abel⟩
    rw [hpre, measure_preimage_add_right]
  rw [hadd]
  have hmeas : MeasurableSet {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c} := by
    have hpre : {z : S | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c} =
        ((fun z : S => z 0) ⁻¹' Icc 0 a) ∩ ((fun z : S => z 1) ⁻¹' Icc 0 b) ∩
        ((fun z : S => z 2) ⁻¹' Icc 0 c) := by ext z; simp [and_assoc]
    rw [hpre]
    exact ((measurableSet_Icc.preimage (EuclideanSpace.proj 0).continuous.measurable).inter
      (measurableSet_Icc.preimage (EuclideanSpace.proj 1).continuous.measurable)).inter
      (measurableSet_Icc.preimage (EuclideanSpace.proj 2).continuous.measurable)
  rw [U.image_eq_preimage_symm, U.symm.measurePreserving.measure_preimage hmeas.nullMeasurableSet]
  simpa using volume_box_Icc ha hb hc

lemma exists_isometry_e0 (u : D) :
    ∃ U : S ≃ₗᵢ[ℝ] S, U (EuclideanSpace.single 0 1) = (u : S) := by
  let e0 : S := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hu : ‖(u : S)‖ = 1 := by simp
  by_cases h : (u : S) = e0
  · exact ⟨LinearIsometryEquiv.refl ℝ S, h.symm⟩
  · let w : S := (u : S) - e0
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr h
    have hw_sq : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)
    let f : S →ₗ[ℝ] S :=
      LinearMap.id - ((2 / ‖w‖ ^ 2) • (innerSL ℝ w : S →ₗ[ℝ] ℝ)).smulRight w
    have hf_apply : ∀ x : S, f x = x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w := by
      intro x
      simp [f, mul_div_assoc, div_mul_eq_mul_div]
    have hf_norm : ∀ x : S, ‖f x‖ = ‖x‖ := by
      intro x
      rw [hf_apply]
      have hsq : ‖x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, real_inner_comm x w, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
        field_simp [hw_sq]
        ring
      nlinarith [norm_nonneg (x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w), norm_nonneg x]
    have hf_invol : ∀ x : S, f (f x) = x := by
      intro x
      rw [hf_apply, hf_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcoeff : 2 * (⟪w, x⟫ - 2 * ⟪w, x⟫ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * ⟪w, x⟫ / ‖w‖ ^ 2) := by
        field_simp [hw_sq]
        ring
      rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
    let e : S ≃ₗ[ℝ] S := LinearEquiv.ofLinearMap f f (LinearMap.ext hf_invol) (LinearMap.ext hf_invol)
    let U : S ≃ₗᵢ[ℝ] S := { e with norm_map' := hf_norm }
    refine ⟨U, ?_⟩
    change f e0 = (u : S)
    rw [hf_apply]
    have hnorm_w : ‖w‖ ^ 2 = 2 - 2 * ⟪(u : S), e0⟫ := by
      dsimp [w]
      rw [norm_sub_sq_real, hu, he0]
      ring
    have hinner : ⟪w, e0⟫ = ⟪(u : S), e0⟫ - 1 := by
      dsimp [w]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, he0]
      ring
    have hc : 2 * ⟪w, e0⟫ / ‖w‖ ^ 2 = -1 := by
      rw [hinner, hnorm_w]
      rw [div_eq_iff (by rw [← hnorm_w]; exact hw_sq)]
      ring
    rw [hc, neg_one_smul, sub_neg_eq_add]
    dsimp [w]
    abel

lemma tb_subset_prism {r : ℝ} (_hr : 0 < r) (p : P) :
    ∃ (U : S ≃ₗᵢ[ℝ] S) (x₀ : S), tb r p ⊆ prism U x₀ (1 + 2 * r) (2 * r) (2 * r) := by
  obtain ⟨U, hU⟩ := exists_isometry_e0 p.1
  let shift : S := WithLp.toLp 2 (fun _ => -r)
  refine ⟨U, p.2 + U shift, ?_⟩
  rintro x ⟨t, ht, hdist⟩
  let d : S := U.symm (x - p.2) - t • (EuclideanSpace.single 0 1 : S)
  have hnorm : ‖d‖ ≤ r := by
    have heq : U d = x - (p.2 + t • (p.1 : S)) := by
      dsimp [d]
      rw [map_sub, LinearIsometryEquiv.apply_symm_apply, map_smul, hU]
      abel
    rw [← U.norm_map, heq, ← dist_eq_norm]
    exact hdist
  have hcoord : ∀ i : Fin 3, |d i| ≤ r := fun i => (PiLp.norm_apply_le d i).trans hnorm
  let z : S := U.symm (x - p.2) - shift
  refine ⟨z, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have h0 := abs_le.mp (hcoord 0)
      have hd0 : d 0 = (U.symm (x - p.2)) 0 - t := by simp [d, EuclideanSpace.single]
      have hz0 : z 0 = (U.symm (x - p.2)) 0 + r := by simp [z, shift]
      rw [mem_Icc, hz0]
      constructor <;> linarith [ht.1, ht.2, h0.1, h0.2, hd0]
    · have h1 := abs_le.mp (hcoord 1)
      have hd1 : d 1 = (U.symm (x - p.2)) 1 := by simp [d, EuclideanSpace.single]
      have hz1 : z 1 = (U.symm (x - p.2)) 1 + r := by simp [z, shift]
      rw [mem_Icc, hz1]
      constructor <;> linarith [h1.1, h1.2, hd1]
    · have h2 := abs_le.mp (hcoord 2)
      have hd2 : d 2 = (U.symm (x - p.2)) 2 := by simp [d, EuclideanSpace.single]
      have hz2 : z 2 = (U.symm (x - p.2)) 2 + r := by simp [z, shift]
      rw [mem_Icc, hz2]
      constructor <;> linarith [h2.1, h2.2, hd2]
  · dsimp [z]
    rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
    abel

lemma volume_tb_le {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2) (p : P) :
    volume (tb r p) ≤ ENNReal.ofReal (8 * r ^ 2) := by
  obtain ⟨U, x₀, hsub⟩ := tb_subset_prism hr p
  calc volume (tb r p)
      ≤ volume (prism U x₀ (1 + 2 * r) (2 * r) (2 * r)) := measure_mono hsub
    _ = ENNReal.ofReal ((1 + 2 * r) * (2 * r) * (2 * r)) :=
        volume_prism U x₀ (by linarith) (by linarith) (by linarith)
    _ ≤ ENNReal.ofReal (8 * r ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith

lemma volume_tb_inter_cube_le {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (p : P) (x₀ : S) :
    volume (tb r p ∩ {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)}) ≤
      ENNReal.ofReal (8 * s * r ^ 2) := by
  obtain ⟨U, hU⟩ := exists_isometry_e0 p.1
  let xc : S := x₀ + WithLp.toLp 2 (fun _ => s / 2)
  let zc0 : ℝ := (U.symm (xc - p.2)) 0
  let shift : S := WithLp.toLp 2 ![zc0 - s, -r, -r]
  have hsub : tb r p ∩ {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)} ⊆
      prism U (p.2 + U shift) (2 * s) (2 * r) (2 * r) := by
    rintro x ⟨⟨t, _ht, hdist⟩, hcube⟩
    let d : S := U.symm (x - p.2) - t • (EuclideanSpace.single 0 1 : S)
    have hnorm : ‖d‖ ≤ r := by
      have heq : U d = x - (p.2 + t • (p.1 : S)) := by
        dsimp [d]
        rw [map_sub, LinearIsometryEquiv.apply_symm_apply, map_smul, hU]
        abel
      rw [← U.norm_map, heq, ← dist_eq_norm]
      exact hdist
    have hxc : ‖x - xc‖ ≤ s := by
      have hsq : ‖x - xc‖ ^ 2 ≤ s ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have hc : ∀ i : Fin 3, (x - xc) i ^ 2 ≤ (s / 2) ^ 2 := by
          intro i
          have hi := hcube i
          have hsub_i : (x - xc) i = x i - (x₀ i + s / 2) := by simp [xc]
          rw [hsub_i]
          nlinarith [hi.1, hi.2]
        nlinarith [hc 0, hc 1, hc 2]
      nlinarith [norm_nonneg (x - xc)]
    have h0_diff : |(U.symm (x - p.2)) 0 - zc0| ≤ s := by
      have heq : (U.symm (x - p.2)) 0 - zc0 = (U.symm (x - xc)) 0 := by
        dsimp [zc0]
        rw [← PiLp.sub_apply, ← map_sub]
        exact congrArg (fun v : S => v 0) (congrArg U.symm (by abel))
      rw [heq]
      calc |(U.symm (x - xc)) 0| ≤ ‖U.symm (x - xc)‖ := PiLp.norm_apply_le (U.symm (x - xc)) 0
        _ = ‖x - xc‖ := U.symm.norm_map _
        _ ≤ s := hxc
    let z : S := U.symm (x - p.2) - shift
    refine ⟨z, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · have h0 := abs_le.mp h0_diff
        have hz0 : z 0 = (U.symm (x - p.2)) 0 - (zc0 - s) := by simp [z, shift]
        rw [mem_Icc, hz0]; constructor <;> linarith
      · have h1 := abs_le.mp ((PiLp.norm_apply_le d 1).trans hnorm)
        have hd1 : d 1 = (U.symm (x - p.2)) 1 := by simp [d, EuclideanSpace.single]
        have hz1 : z 1 = (U.symm (x - p.2)) 1 + r := by simp [z, shift]
        rw [mem_Icc, hz1]; constructor <;> linarith
      · have h2 := abs_le.mp ((PiLp.norm_apply_le d 2).trans hnorm)
        have hd2 : d 2 = (U.symm (x - p.2)) 2 := by simp [d, EuclideanSpace.single]
        have hz2 : z 2 = (U.symm (x - p.2)) 2 + r := by simp [z, shift]
        rw [mem_Icc, hz2]; constructor <;> linarith
    · dsimp [z]
      rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
      abel
  calc volume (tb r p ∩ {x : S | ∀ i : Fin 3, x i ∈ Ico (x₀ i) (x₀ i + s)})
      ≤ volume (prism U (p.2 + U shift) (2 * s) (2 * r) (2 * r)) := measure_mono hsub
    _ = ENNReal.ofReal ((2 * s) * (2 * r) * (2 * r)) :=
        volume_prism U _ (by linarith) (by linarith) (by linarith)
    _ = ENNReal.ofReal (8 * s * r ^ 2) := by congr 1; ring

lemma det_adjoint_eq (L : S →ₗ[ℝ] S) : L.adjoint.det = L.det := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis]
  have htr : LinearMap.toMatrix b.toBasis b.toBasis L.adjoint =
      Matrix.transpose (LinearMap.toMatrix b.toBasis b.toBasis L) := by
    ext i j
    simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis, b.repr_apply_apply]
    rw [LinearMap.adjoint_inner_right, real_inner_comm]
  rw [htr, Matrix.det_transpose]

lemma abs_det_isometry (U : S ≃ₗᵢ[ℝ] S) : |U.toLinearEquiv.toLinearMap.det| = 1 := by
  have hadj : U.toLinearEquiv.toLinearMap.adjoint = U.symm.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext_iff.mpr
    intro y
    apply ext_inner_left ℝ
    intro x
    rw [LinearMap.adjoint_inner_right]
    change ⟪U x, y⟫ = ⟪x, U.symm y⟫
    rw [← U.inner_map_map x (U.symm y), LinearIsometryEquiv.apply_symm_apply]
  have hsq : U.toLinearEquiv.toLinearMap.det ^ 2 = 1 := by
    calc U.toLinearEquiv.toLinearMap.det ^ 2
        = U.toLinearEquiv.toLinearMap.det * U.toLinearEquiv.toLinearMap.adjoint.det := by
            rw [det_adjoint_eq, sq]
      _ = (U.toLinearEquiv.toLinearMap ∘ₗ U.symm.toLinearEquiv.toLinearMap).det := by
            rw [hadj, LinearMap.det_comp]
      _ = (LinearMap.id : S →ₗ[ℝ] S).det := by
            congr 1; ext x; simp
      _ = 1 := LinearMap.det_id
  rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_one]

lemma svd_prism_enclosure (L : S →ₗ[ℝ] S) (hdet : L.det ≠ 0) (y₀ : S) :
    ∃ (U : S ≃ₗᵢ[ℝ] S) (x₀ : S) (a b c : ℝ),
      0 < a ∧ 0 < b ∧ 0 < c ∧ a * b * c = 8 * |L.det| ∧
      (fun z : S => L z + y₀) '' {z : S | z 0 ∈ Icc 0 1 ∧ z 1 ∈ Icc 0 1 ∧ z 2 ∈ Icc 0 1} ⊆
        prism U x₀ a b c := by
  let T : S →ₗ[ℝ] S := L ∘ₗ L.adjoint
  have hTsym : T.IsSymmetric := by
    intro x y
    change ⟪L (L.adjoint x), y⟫ = ⟪x, L (L.adjoint y)⟫
    rw [← LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  have hfin : Module.finrank ℝ S = 3 := by simp [S]
  let b : OrthonormalBasis (Fin 3) ℝ S := hTsym.eigenvectorBasis hfin
  let lam : Fin 3 → ℝ := hTsym.eigenvalues hfin
  have hlam_eq : ∀ i : Fin 3, lam i = ‖L.adjoint (b i)‖ ^ 2 := by
    intro i
    have heig : T (b i) = (lam i) • (b i) := hTsym.apply_eigenvectorBasis hfin i
    have h1 : ⟪b i, T (b i)⟫ = lam i := by
      rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      ring
    have h2 : ⟪b i, T (b i)⟫ = ‖L.adjoint (b i)‖ ^ 2 := by
      change ⟪b i, L (L.adjoint (b i))⟫ = ‖L.adjoint (b i)‖ ^ 2
      rw [← LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    linarith
  have hlam_nonneg : ∀ i : Fin 3, 0 ≤ lam i := fun i => by rw [hlam_eq i]; positivity
  have hprod_lam : ∏ i : Fin 3, lam i = L.det ^ 2 := by
    have h1 : T.det = ∏ i : Fin 3, lam i := by simpa [lam] using hTsym.det_eq_prod_eigenvalues hfin
    have h2 : T.det = L.det ^ 2 := by
      dsimp [T]
      rw [LinearMap.det_comp, det_adjoint_eq, sq]
    linarith
  have hlam_pos : ∀ i : Fin 3, 0 < lam i := by
    intro i
    refine lt_of_le_of_ne (hlam_nonneg i) ?_
    intro h0
    have hprod0 : ∏ j : Fin 3, lam j = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
    rw [hprod_lam] at hprod0
    exact hdet (sq_eq_zero_iff.mp hprod0)
  let U : S ≃ₗᵢ[ℝ] S := (EuclideanSpace.basisFun (Fin 3) ℝ).equiv b (Equiv.refl (Fin 3))
  let s : Fin 3 → ℝ := fun i => Real.sqrt (lam i)
  have hs_pos : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (hlam_pos i)
  let c₀ : S := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
  let off : S := WithLp.toLp 2 s
  refine ⟨U, L c₀ + y₀ - U off, 2 * s 0, 2 * s 1, 2 * s 2,
    by linarith [hs_pos 0], by linarith [hs_pos 1], by linarith [hs_pos 2], ?_, ?_⟩
  · have hprod_s : s 0 * s 1 * s 2 = |L.det| := by
      have hnn : 0 ≤ s 0 * s 1 * s 2 := by positivity
      have hsq : (s 0 * s 1 * s 2) ^ 2 = L.det ^ 2 := by
        calc (s 0 * s 1 * s 2) ^ 2
            = (s 0) ^ 2 * (s 1) ^ 2 * (s 2) ^ 2 := by ring
          _ = lam 0 * lam 1 * lam 2 := by
              rw [Real.sq_sqrt (hlam_pos 0).le, Real.sq_sqrt (hlam_pos 1).le,
                Real.sq_sqrt (hlam_pos 2).le]
          _ = ∏ i : Fin 3, lam i := by simp [Fin.prod_univ_three]
          _ = L.det ^ 2 := hprod_lam
      rw [← Real.sqrt_sq hnn, hsq, Real.sqrt_sq_eq_abs]
    linarith
  · rintro _ ⟨z, ⟨hz0, hz1, hz2⟩, rfl⟩
    let w : S := z - c₀
    have hw_norm : ‖w‖ ≤ 1 := by
      have hsq : ‖w‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have s0 : w 0 ^ 2 ≤ 1 / 4 := by
          have : w 0 = z 0 - 1 / 2 := by simp [w, c₀]
          rw [this]; nlinarith [hz0.1, hz0.2]
        have s1 : w 1 ^ 2 ≤ 1 / 4 := by
          have : w 1 = z 1 - 1 / 2 := by simp [w, c₀]
          rw [this]; nlinarith [hz1.1, hz1.2]
        have s2 : w 2 ^ 2 ≤ 1 / 4 := by
          have : w 2 = z 2 - 1 / 2 := by simp [w, c₀]
          rw [this]; nlinarith [hz2.1, hz2.2]
        linarith
      nlinarith [norm_nonneg w]
    let u : S := U.symm (L w) + off
    refine ⟨u, ?_, ?_⟩
    · have hcoord : ∀ i : Fin 3, |U.symm (L w) i| ≤ s i := by
        intro i
        have hi : U.symm (L w) i = ⟪b i, L w⟫ := by
          have hrep : U.symm (L w) = b.repr (L w) := by
            apply U.injective
            rw [LinearIsometryEquiv.apply_symm_apply]
            symm
            rw [OrthonormalBasis.equiv_apply_euclideanSpace]
            simpa only [b.repr_apply_apply] using b.sum_repr' (L w)
          rw [hrep, b.repr_apply_apply]
        rw [hi, ← LinearMap.adjoint_inner_left]
        have hnorm_adj : ‖L.adjoint (b i)‖ = s i := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← hlam_eq i]
        calc |⟪L.adjoint (b i), w⟫|
            ≤ ‖L.adjoint (b i)‖ * ‖w‖ := abs_real_inner_le_norm _ _
          _ ≤ s i * 1 := by rw [hnorm_adj]; exact mul_le_mul_of_nonneg_left hw_norm (hs_pos i).le
          _ = s i := mul_one _
      refine ⟨?_, ?_, ?_⟩
      · have h0 := abs_le.mp (hcoord 0)
        have hu0 : u 0 = U.symm (L w) 0 + s 0 := by simp [u, off]
        rw [mem_Icc, hu0]; constructor <;> linarith
      · have h1 := abs_le.mp (hcoord 1)
        have hu1 : u 1 = U.symm (L w) 1 + s 1 := by simp [u, off]
        rw [mem_Icc, hu1]; constructor <;> linarith
      · have h2 := abs_le.mp (hcoord 2)
        have hu2 : u 2 = U.symm (L w) 2 + s 2 := by simp [u, off]
        rw [mem_Icc, hu2]; constructor <;> linarith
    · dsimp [u, w]
      rw [map_add, LinearIsometryEquiv.apply_symm_apply, map_sub]
      abel

lemma tb_flip (r : ℝ) (p : P) :
    tb r (⟨-(p.1 : S), by simp⟩, p.2 + (p.1 : S)) = tb r p := by
  ext x
  constructor
  · rintro ⟨t, ht, hdist⟩
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    have heq : p.2 + (1 - t) • (p.1 : S) = p.2 + (p.1 : S) + t • -(p.1 : S) := by module
    rw [heq]
    exact hdist
  · rintro ⟨t, ht, hdist⟩
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    have heq : p.2 + (p.1 : S) + (1 - t) • -(p.1 : S) = p.2 + t • (p.1 : S) := by module
    rw [heq]
    exact hdist

lemma tb_subset_tb_coords {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (p q : P)
    (hsub : tb r₁ p ⊆ tb r₂ q) :
    (‖(p.1 : S) - (q.1 : S)‖ ≤ 4 * r₂ ∧ ‖p.2 - q.2‖ ≤ 3 * r₂) ∨
    (‖(p.1 : S) + (q.1 : S)‖ ≤ 4 * r₂ ∧ ‖p.2 - (q.2 + (q.1 : S))‖ ≤ 3 * r₂) := by
  have hp0 : p.2 ∈ tb r₁ p := ⟨0, ⟨le_refl 0, zero_le_one⟩, by simp [hr₁]⟩
  have hp1 : p.2 + (p.1 : S) ∈ tb r₁ p := ⟨1, ⟨zero_le_one, le_refl 1⟩, by simp [hr₁]⟩
  obtain ⟨t₀, ht₀, hd₀⟩ := hsub hp0
  obtain ⟨t₁, ht₁, hd₁⟩ := hsub hp1
  rw [dist_eq_norm] at hd₀ hd₁
  have hp_norm : ‖(p.1 : S)‖ = 1 := by simp
  have hq_norm : ‖(q.1 : S)‖ = 1 := by simp
  have hdiff : ‖(p.1 : S) - (t₁ - t₀) • (q.1 : S)‖ ≤ 2 * r₂ := by
    have heq : (p.1 : S) - (t₁ - t₀) • (q.1 : S) =
        (p.2 + (p.1 : S) - (q.2 + t₁ • (q.1 : S))) - (p.2 - (q.2 + t₀ • (q.1 : S))) := by module
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith)
  have habs_lb : 1 - 2 * r₂ ≤ |t₁ - t₀| := by
    have h1 : ‖(p.1 : S)‖ - ‖(t₁ - t₀) • (q.1 : S)‖ ≤ ‖(p.1 : S) - (t₁ - t₀) • (q.1 : S)‖ :=
      norm_sub_norm_le _ _
    rw [hp_norm, norm_smul, Real.norm_eq_abs, hq_norm, mul_one] at h1
    linarith
  by_cases hle : t₀ ≤ t₁
  · left
    have hdt : 1 - 2 * r₂ ≤ t₁ - t₀ := by rwa [abs_of_nonneg (by linarith)] at habs_lb
    have ht₀_le : t₀ ≤ 2 * r₂ := by linarith [ht₁.2]
    constructor
    · have heq : (p.1 : S) - (q.1 : S) =
          ((p.1 : S) - (t₁ - t₀) • (q.1 : S)) + (t₁ - t₀ - 1) • (q.1 : S) := by module
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hq_norm, mul_one]
      have habs : |t₁ - t₀ - 1| ≤ 2 * r₂ := abs_le.mpr ⟨by linarith, by linarith [ht₀.1, ht₁.2]⟩
      linarith
    · have heq : p.2 - q.2 = (p.2 - (q.2 + t₀ • (q.1 : S))) + t₀ • (q.1 : S) := by abel
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hq_norm, mul_one, abs_of_nonneg ht₀.1]
      linarith
  · right
    have hdt : 1 - 2 * r₂ ≤ t₀ - t₁ := by
      have : |t₁ - t₀| = t₀ - t₁ := by rw [abs_of_neg (by linarith)]; ring
      linarith
    have ht₀_ge : 1 - 2 * r₂ ≤ t₀ := by linarith [ht₁.1]
    constructor
    · have heq : (p.1 : S) + (q.1 : S) =
          ((p.1 : S) - (t₁ - t₀) • (q.1 : S)) + (t₁ - t₀ + 1) • (q.1 : S) := by module
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hq_norm, mul_one]
      have habs : |t₁ - t₀ + 1| ≤ 2 * r₂ := abs_le.mpr ⟨by linarith [ht₀.2, ht₁.1], by linarith⟩
      linarith
    · have heq : p.2 - (q.2 + (q.1 : S)) =
          (p.2 - (q.2 + t₀ • (q.1 : S))) + (t₀ - 1) • (q.1 : S) := by module
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, hq_norm, mul_one]
      have habs : |t₀ - 1| ≤ 2 * r₂ := abs_le.mpr ⟨by linarith, by linarith [ht₀.2]⟩
      linarith

lemma tb_subset_of_close {r₁ α β : ℝ} {p q : P}
    (h1 : ‖(p.1 : S) - (q.1 : S)‖ ≤ α) (h2 : ‖p.2 - q.2‖ ≤ β) :
    tb r₁ p ⊆ tb (r₁ + α + β) q := by
  rintro x ⟨t, ht, hdist⟩
  refine ⟨t, ht, ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have heq : x - (q.2 + t • (q.1 : S)) =
      (x - (p.2 + t • (p.1 : S))) + (p.2 - q.2) + t • ((p.1 : S) - (q.1 : S)) := by module
  rw [heq]
  have h1' : ‖t • ((p.1 : S) - (q.1 : S))‖ ≤ α := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖(p.1 : S) - (q.1 : S)‖ ≤ 1 * α := mul_le_mul ht.2 h1 (norm_nonneg _) zero_le_one
      _ = α := one_mul α
  calc ‖(x - (p.2 + t • (p.1 : S))) + (p.2 - q.2) + t • ((p.1 : S) - (q.1 : S))‖
      ≤ ‖(x - (p.2 + t • (p.1 : S))) + (p.2 - q.2)‖ + ‖t • ((p.1 : S) - (q.1 : S))‖ := norm_add_le _ _
    _ ≤ ‖x - (p.2 + t • (p.1 : S))‖ + ‖p.2 - q.2‖ + ‖t • ((p.1 : S) - (q.1 : S))‖ := by
        linarith [norm_add_le (x - (p.2 + t • (p.1 : S))) (p.2 - q.2)]
    _ ≤ r₁ + α + β := by linarith

/-- Maximal separated subset of a finite set with respect to a symmetric reflexive-free relation. -/
lemma exists_maximal_separated {α : Type*} [DecidableEq α] (A : Finset α)
    (close : α → α → Prop) [DecidableRel close] (hclose_symm : ∀ x y, close x y → close y x)
    (hclose_refl : ∀ x, close x x) :
    ∃ B ⊆ A, (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ close x y) ∧
      (∀ x ∈ A, ∃ y ∈ B, close x y) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨B, hBs, hBsep, hBcov⟩ := ih
    by_cases h : ∃ y ∈ B, close a y
    · refine ⟨B, hBs.trans (Finset.subset_insert a s), hBsep, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact h
      · exact hBcov x hxs
    · push Not at h
      refine ⟨insert a B, Finset.insert_subset_insert a hBs, ?_, ?_⟩
      · intro x hx y hy hne
        rcases Finset.mem_insert.mp hx with hxa | hxB <;>
        rcases Finset.mem_insert.mp hy with hya | hyB
        · exact (hne (hxa.trans hya.symm)).elim
        · rw [hxa]; exact h y hyB
        · rw [hya]; intro hc; exact h x hxB (hclose_symm x a hc)
        · exact hBsep x hxB y hyB hne
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxa | hxs
        · rw [hxa]; exact ⟨a, Finset.mem_insert_self a B, hclose_refl a⟩
        · obtain ⟨y, hyB, hxy⟩ := hBcov x hxs
          exact ⟨y, Finset.mem_insert_of_mem hyB, hxy⟩

/-- Greedy graph coloring: if every vertex in `A` has strictly fewer than `k` neighbors in `A`,
then `A` can be colored with `Fin k` so that no two adjacent vertices share a color. -/
lemma exists_fin_coloring {α : Type*} [DecidableEq α] (A : Finset α) {k : ℕ} (hk : 0 < k)
    (adj : α → α → Prop) [DecidableRel adj]
    (hdeg : ∀ x ∈ A, (A.filter fun y => y ≠ x ∧ adj x y).card < k)
    (hsymm : ∀ x y, adj x y → adj y x) :
    ∃ col : α → Fin k, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → adj x y → col x ≠ col y := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, hk⟩, by simp⟩
  | @insert a s ha ih =>
    have hdeg_s : ∀ x ∈ s, (s.filter fun y => y ≠ x ∧ adj x y).card < k := by
      intro x hx
      refine lt_of_le_of_lt (Finset.card_le_card ?_) (hdeg x (Finset.mem_insert_of_mem hx))
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_insert] at hy ⊢
      exact ⟨Or.inr hy.1, hy.2⟩
    obtain ⟨col, hcol⟩ := ih hdeg_s
    let nbrs : Finset α := s.filter (fun y => adj a y)
    have hnbr_lt : nbrs.card < k := by
      refine lt_of_le_of_lt (Finset.card_le_card ?_) (hdeg a (Finset.mem_insert_self a s))
      intro y hy
      simp only [nbrs, Finset.mem_filter, Finset.mem_insert] at hy ⊢
      exact ⟨Or.inr hy.1, fun hya => ha (hya ▸ hy.1), hy.2⟩
    have hused_lt : (nbrs.image col).card < (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_image_le hnbr_lt
    have hex : ∃ c : Fin k, c ∉ nbrs.image col := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin k)) ⊆ nbrs.image col := fun c _ => hall c
      exact not_lt_of_ge (Finset.card_le_card hsub) hused_lt
    obtain ⟨c, hc⟩ := hex
    refine ⟨fun x => if x = a then c else col x, ?_⟩
    intro x hx y hy hne hadj
    rcases Finset.mem_insert.mp hx with hxa | hxs <;>
    rcases Finset.mem_insert.mp hy with hya | hys
    · exact (hne (hxa.trans hya.symm)).elim
    · rw [hxa] at hne hadj ⊢
      simp only [ite_true, if_neg (Ne.symm hne)]
      intro heq
      exact hc (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hys, hadj⟩, heq.symm⟩)
    · rw [hya] at hne hadj ⊢
      simp only [if_neg hne, ite_true]
      intro heq
      exact hc (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxs, hsymm x a hadj⟩, heq⟩)
    · have hxne : x ≠ a := fun h => ha (h ▸ hxs)
      have hyne : y ≠ a := fun h => ha (h ▸ hys)
      simp only [if_neg hxne, if_neg hyne]
      exact hcol x hxs y hys hne hadj

/-!  Piece 1B: Anisotropic rescaling inside a ρ-tube and local volume bound -/

noncomputable def diagLinear (d₀ d₁ d₂ : ℝ) : S →ₗ[ℝ] S where
  toFun z := WithLp.toLp 2 ![d₀ * z 0, d₁ * z 1, d₂ * z 2]
  map_add' x y := by
    ext i; fin_cases i <;> simp [mul_add]
  map_smul' c x := by
    ext i; fin_cases i <;> simp [mul_left_comm]

lemma det_diagLinear (d₀ d₁ d₂ : ℝ) : (diagLinear d₀ d₁ d₂).det = d₀ * d₁ * d₂ := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, b.repr_apply_apply]
  simp [b, diagLinear, PiLp.inner_apply, EuclideanSpace.single]

noncomputable def diagEquiv (d₀ d₁ d₂ : ℝ) (h0 : d₀ ≠ 0) (h1 : d₁ ≠ 0) (h2 : d₂ ≠ 0) :
    S ≃ₗ[ℝ] S :=
  LinearEquiv.ofLinearMap (diagLinear d₀ d₁ d₂) (diagLinear d₀⁻¹ d₁⁻¹ d₂⁻¹)
    (by
      ext x i
      fin_cases i <;> simp [diagLinear, mul_inv_cancel_left₀ h0, mul_inv_cancel_left₀ h1,
        mul_inv_cancel_left₀ h2])
    (by
      ext x i
      fin_cases i <;> simp [diagLinear, inv_mul_cancel_left₀ h0, inv_mul_cancel_left₀ h1,
        inv_mul_cancel_left₀ h2])

lemma norm_aniso_le {ρ : ℝ} (hρpos : 0 < ρ) (hρle : ρ ≤ 1) (w : S) :
    ‖diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) w‖ ≤ (1 / (4 * ρ)) * ‖w‖ := by
  have hc : 0 < 1 / (4 * ρ) := by positivity
  have h14 : (1 / 4 : ℝ) ≤ 1 / (4 * ρ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hsq : ‖diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) w‖ ^ 2 ≤
      ((1 / (4 * ρ)) * ‖w‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, diagLinear, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h0 : (1 / 4 * w 0) ^ 2 ≤ (1 / (4 * ρ)) ^ 2 * w 0 ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    nlinarith
  nlinarith [norm_nonneg (diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) w),
    mul_nonneg hc.le (norm_nonneg w)]

lemma pullback_prism_aniso (U : S ≃ₗᵢ[ℝ] S) (q2 : S) {ρ : ℝ} (hρpos : 0 < ρ)
    (U' : S ≃ₗᵢ[ℝ] S) (x₀' : S) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ (U'' : S ≃ₗᵢ[ℝ] S) (x₀'' : S) (a' b' c' : ℝ),
      0 < a' ∧ 0 < b' ∧ 0 < c' ∧ a' * b' * c' = 512 * ρ ^ 2 * (a * b * c) ∧
      (fun x : S => diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm (x - q2))) ⁻¹'
        prism U' x₀' a b c ⊆ prism U'' x₀'' a' b' c' := by
  let Ainv : S →ₗ[ℝ] S := diagLinear 4 (4 * ρ) (4 * ρ)
  let L : S →ₗ[ℝ] S :=
    U.toLinearEquiv.toLinearMap ∘ₗ Ainv ∘ₗ U'.toLinearEquiv.toLinearMap ∘ₗ diagLinear a b c
  have hdetL : |L.det| = 64 * ρ ^ 2 * (a * b * c) := by
    dsimp [L, Ainv]
    rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_comp, abs_mul, abs_mul, abs_mul,
      abs_det_isometry U, abs_det_isometry U', det_diagLinear, det_diagLinear]
    rw [abs_of_pos (by positivity : 0 < 4 * (4 * ρ) * (4 * ρ)),
      abs_of_pos (by positivity : 0 < a * b * c)]
    ring
  have hdet_ne : L.det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdetL
    have : 0 < 64 * ρ ^ 2 * (a * b * c) := by positivity
    linarith
  obtain ⟨U'', x₀'', a', b', c', ha', hb', hc', hvol', hsub'⟩ :=
    svd_prism_enclosure L hdet_ne (q2 + U (Ainv x₀'))
  refine ⟨U'', x₀'', a', b', c', ha', hb', hc', ?_, ?_⟩
  · rw [hvol', hdetL]; ring
  · intro x hx
    rcases hx with ⟨w, ⟨hw0, hw1, hw2⟩, heq⟩
    let z : S := WithLp.toLp 2 ![w 0 / a, w 1 / b, w 2 / c]
    have hz : z ∈ {z : S | z 0 ∈ Icc 0 1 ∧ z 1 ∈ Icc 0 1 ∧ z 2 ∈ Icc 0 1} := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [z, Matrix.cons_val_zero, mem_Icc]
        exact ⟨div_nonneg hw0.1 ha.le, (div_le_one ha).mpr hw0.2⟩
      · simp only [z, Matrix.cons_val_one, mem_Icc]
        exact ⟨div_nonneg hw1.1 hb.le, (div_le_one hb).mpr hw1.2⟩
      · simp only [z, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mem_Icc]
        exact ⟨div_nonneg hw2.1 hc.le, (div_le_one hc).mpr hw2.2⟩
    have hdiag_z : diagLinear a b c z = w := by
      ext i
      fin_cases i <;> simp [diagLinear, z, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ hb.ne',
        mul_div_cancel₀ _ hc.ne']
    have hx_eq : L z + (q2 + U (Ainv x₀')) = x := by
      have hA : ∀ v : S, Ainv (diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) v) = v := by
        intro v
        ext i
        fin_cases i
        · simp [Ainv, diagLinear]
        · change (4 * ρ) * (1 / (4 * ρ) * v 1) = v 1
          field_simp [hρpos.ne']
        · change (4 * ρ) * (1 / (4 * ρ) * v 2) = v 2
          field_simp [hρpos.ne']
      dsimp only at heq
      have h1 : Ainv (U' w + x₀') = U.symm (x - q2) := by
        rw [heq, hA]
      calc L z + (q2 + U (Ainv x₀'))
          = U (Ainv (U' (diagLinear a b c z))) + (q2 + U (Ainv x₀')) := rfl
        _ = U (Ainv (U' w)) + U (Ainv x₀') + q2 := by rw [hdiag_z]; abel
        _ = U (Ainv (U' w + x₀')) + q2 := by rw [← map_add, ← map_add]
        _ = U (U.symm (x - q2)) + q2 := by rw [h1]
        _ = x := by rw [LinearIsometryEquiv.apply_symm_apply]; abel
    rw [← hx_eq]
    exact hsub' ⟨z, hz, rfl⟩

lemma unit_diff_le {r : ℝ} (hr : 0 < r) {u v : S} (hu : r ≤ ‖u‖) (hv : r ≤ ‖v‖) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ (2 / r) * ‖u - v‖ := by
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hr hu
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le hr hv
  have heq : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v =
      ‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v := by module
  rw [heq]
  have h1 : ‖‖u‖⁻¹ • (u - v)‖ = ‖u‖⁻¹ * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos)]
  have h2 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ = |‖v‖ - ‖u‖| / ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hsub : ‖u‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) := by
      field_simp [hu_pos.ne', hv_pos.ne']
    rw [hsub, abs_div, abs_of_pos (mul_pos hu_pos hv_pos)]
    field_simp [hu_pos.ne', hv_pos.ne']
  have h3 : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le u v
  calc ‖‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v‖
      ≤ ‖‖u‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ := norm_add_le _ _
    _ = ‖u‖⁻¹ * ‖u - v‖ + |‖v‖ - ‖u‖| / ‖u‖ := by rw [h1, h2]
    _ ≤ ‖u‖⁻¹ * ‖u - v‖ + ‖u - v‖ / ‖u‖ := by
        gcongr
    _ = (2 / ‖u‖) * ‖u - v‖ := by ring
    _ ≤ (2 / r) * ‖u - v‖ := by
        gcongr

lemma volume_aniso_image (U : S ≃ₗᵢ[ℝ] S) (q2 : S) {ρ : ℝ} (hρpos : 0 < ρ) (E : Set S) :
    volume ((fun x : S => diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm (x - q2))) '' E) =
      ENNReal.ofReal (1 / (64 * ρ ^ 2)) * volume E := by
  let A : S →ₗ[ℝ] S := diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ))
  have himg : (fun x : S => A (U.symm (x - q2))) '' E =
      (A ∘ₗ U.symm.toLinearEquiv.toLinearMap) '' ((fun x : S => x + (-q2)) '' E) := by
    ext y
    simp only [Set.mem_image, LinearMap.comp_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x + (-q2), ⟨x, hx, rfl⟩, by simp [sub_eq_add_neg]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp [sub_eq_add_neg]⟩
  rw [himg, Measure.addHaar_image_linearMap]
  have hdet : |(A ∘ₗ U.symm.toLinearEquiv.toLinearMap).det| = 1 / (64 * ρ ^ 2) := by
    rw [LinearMap.det_comp, abs_mul, abs_det_isometry U.symm, mul_one, det_diagLinear]
    rw [abs_of_pos (by positivity)]
    ring
  rw [hdet]
  congr 1
  have hpre : (fun x : S => x + (-q2)) '' E = (fun x : S => x + q2) ⁻¹' E := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa [add_assoc] using hx
    · intro hy; exact ⟨y + q2, hy, by abel⟩
  rw [hpre, measure_preimage_add_right]

/-!  Packing in `D × S`, measurable plany normal, and local `habove` volume bound -/

lemma packing_bound_prod {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) (u₁ u₂ : S)
    (A : Finset P)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → r ≤ dist (p.1 : S) (q.1 : S) ∨ r ≤ dist p.2 q.2)
    (hball : ∀ p ∈ A, dist (p.1 : S) u₁ ≤ R ∧ dist p.2 u₂ ≤ R) :
    (A.card : ℝ) ≤ (4 * R / r + 1) ^ 6 := by
  let box3 (c : S) (rad : ℝ) : Set S :=
    {z : S | z 0 ∈ Icc (c 0 - rad) (c 0 + rad) ∧
      z 1 ∈ Icc (c 1 - rad) (c 1 + rad) ∧ z 2 ∈ Icc (c 2 - rad) (c 2 + rad)}
  let obox3 (c : S) (rad : ℝ) : Set S :=
    {z : S | ∀ i : Fin 3, |z i - c i| < rad}
  let B (p : P) : Set (S × S) := obox3 (p.1 : S) (r / 4) ×ˢ obox3 p.2 (r / 4)
  let Big : Set (S × S) := box3 u₁ (R + r / 4) ×ˢ box3 u₂ (R + r / 4)
  have hB_meas : ∀ p : P, MeasurableSet (B p) := by
    intro p
    have ho : ∀ c : S, MeasurableSet (obox3 c (r / 4)) := fun c => by
      have : obox3 c (r / 4) = ⋂ i : Fin 3, (fun z : S => |z i - c i|) ⁻¹' Iio (r / 4) := by
        ext z; simp [obox3]
      rw [this]
      exact MeasurableSet.iInter fun i =>
        measurableSet_Iio.preimage (((EuclideanSpace.proj i).continuous.sub continuous_const).abs.measurable)
    exact (ho _).prod (ho _)
  have hB_disj : Set.PairwiseDisjoint (A : Set P) B := by
    intro p hp q hq hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hx1, hy1⟩ ⟨hx2, hy2⟩
    have hcoord_dist : ∀ (a b x : S), (∀ i : Fin 3, |x i - a i| < r / 4) →
        (∀ i : Fin 3, |x i - b i| < r / 4) → dist a b < r := by
      intro a b x ha hb
      rw [dist_eq_norm]
      have hsq : ‖a - b‖ ^ 2 < r ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        have hi : ∀ i : Fin 3, (a - b) i ^ 2 < (r / 2) ^ 2 := by
          intro i
          have h1 : |a i - b i| < r / 2 := by
            calc |a i - b i| = |(a i - x i) + (x i - b i)| := by ring_nf
              _ ≤ |a i - x i| + |x i - b i| := abs_add_le _ _
              _ = |x i - a i| + |x i - b i| := by rw [abs_sub_comm]
              _ < r / 4 + r / 4 := add_lt_add (ha i) (hb i)
              _ = r / 2 := by ring
          have h2 : |(a - b) i| < r / 2 := by simpa [PiLp.sub_apply] using h1
          have h3 : |(a - b) i| ^ 2 < (r / 2) ^ 2 := by nlinarith [abs_nonneg ((a - b) i)]
          simpa [sq_abs] using h3
        nlinarith [hi 0, hi 1, hi 2]
      nlinarith [norm_nonneg (a - b)]
    rcases hsep p hp q hq hne with h1 | h2
    · exact not_lt_of_ge h1 (hcoord_dist (p.1 : S) (q.1 : S) x hx1 hx2)
    · exact not_lt_of_ge h2 (hcoord_dist p.2 q.2 y hy1 hy2)
  have hB_sub : (⋃ p ∈ A, B p) ⊆ Big := by
    rintro ⟨x, y⟩ hxy
    simp only [Set.mem_iUnion] at hxy
    rcases hxy with ⟨p, hpA, hx, hy⟩
    obtain ⟨hd1, hd2⟩ := hball p hpA
    have hstep : ∀ (v u c : S), dist c u ≤ R → (∀ i : Fin 3, |v i - c i| < r / 4) →
        v ∈ box3 u (R + r / 4) := by
      intro v u c hdc hv
      have hcoord : ∀ i : Fin 3, v i ∈ Icc (u i - (R + r / 4)) (u i + (R + r / 4)) := by
        intro i
        have hc_le : |c i - u i| ≤ R := by
          have := PiLp.norm_apply_le (c - u) i
          rw [← dist_eq_norm] at this
          exact this.trans hdc
        have hv_lt := hv i
        have htri : |v i - u i| ≤ R + r / 4 := by
          calc |v i - u i| = |(v i - c i) + (c i - u i)| := by ring_nf
            _ ≤ |v i - c i| + |c i - u i| := abs_add_le _ _
            _ ≤ r / 4 + R := add_le_add hv_lt.le hc_le
            _ = R + r / 4 := by ring
        have habs := abs_le.mp htri
        exact ⟨by linarith, by linarith⟩
      exact ⟨hcoord 0, hcoord 1, hcoord 2⟩
    exact ⟨hstep x u₁ (p.1 : S) hd1 hx, hstep y u₂ p.2 hd2 hy⟩
  have hB_vol : ∀ p : P, ENNReal.ofReal ((r / 2) ^ 6) ≤ volume (B p) := by
    intro p
    have hbox_sub : ∀ c : S,
        {z : S | z 0 ∈ Ioo (c 0 - r / 4) (c 0 + r / 4) ∧
          z 1 ∈ Ioo (c 1 - r / 4) (c 1 + r / 4) ∧
          z 2 ∈ Ioo (c 2 - r / 4) (c 2 + r / 4)} ⊆ obox3 c (r / 4) := by
      intro c z ⟨h0, h1, h2⟩ i
      fin_cases i
      · change |z 0 - c 0| < r / 4; exact abs_lt.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
      · change |z 1 - c 1| < r / 4; exact abs_lt.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
      · change |z 2 - c 2| < r / 4; exact abs_lt.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
    have ho_vol : ∀ c : S, ENNReal.ofReal ((r / 2) ^ 3) ≤ volume (obox3 c (r / 4)) := by
      intro c
      have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)
      let ioo : Set (Fin 3 → ℝ) := Set.univ.pi ![Ioo (c 0 - r / 4) (c 0 + r / 4),
        Ioo (c 1 - r / 4) (c 1 + r / 4), Ioo (c 2 - r / 4) (c 2 + r / 4)]
      have hpre : {z : S | z 0 ∈ Ioo (c 0 - r / 4) (c 0 + r / 4) ∧
            z 1 ∈ Ioo (c 1 - r / 4) (c 1 + r / 4) ∧
            z 2 ∈ Ioo (c 2 - r / 4) (c 2 + r / 4)} =
          (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' ioo := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, ioo, Set.mem_univ_pi]
        constructor
        · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
        · intro h; exact ⟨h 0, h 1, h 2⟩
      have hmeas_ioo : MeasurableSet ioo :=
        MeasurableSet.univ_pi (fun i => by fin_cases i <;> exact measurableSet_Ioo)
      calc ENNReal.ofReal ((r / 2) ^ 3)
          = volume ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' ioo) := by
              rw [hmp.measure_preimage hmeas_ioo.nullMeasurableSet, volume_pi_pi, Fin.prod_univ_three]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.head_cons, Matrix.tail_cons, Real.volume_Ioo]
              have hr2 : 0 ≤ r / 2 := by positivity
              have hs0 : c 0 + r / 4 - (c 0 - r / 4) = r / 2 := by ring
              have hs1 : c 1 + r / 4 - (c 1 - r / 4) = r / 2 := by ring
              have hs2 : c 2 + r / 4 - (c 2 - r / 4) = r / 2 := by ring
              rw [hs0, hs1, hs2, ← ENNReal.ofReal_mul hr2, ← ENNReal.ofReal_mul (mul_nonneg hr2 hr2)]
              congr 1; ring
        _ ≤ volume (obox3 c (r / 4)) := by rw [← hpre]; exact measure_mono (hbox_sub c)
    dsimp [B]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    calc ENNReal.ofReal ((r / 2) ^ 6)
        = ENNReal.ofReal ((r / 2) ^ 3) * ENNReal.ofReal ((r / 2) ^ 3) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ volume (obox3 (p.1 : S) (r / 4)) * volume (obox3 p.2 (r / 4)) :=
            mul_le_mul' (ho_vol _) (ho_vol _)
  have hBig_vol : volume Big = ENNReal.ofReal ((2 * R + r / 2) ^ 6) := by
    dsimp [Big]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    have hb : ∀ c : S, volume (box3 c (R + r / 4)) = ENNReal.ofReal ((2 * R + r / 2) ^ 3) := by
      intro c
      have h := volume_box_Icc (a₀ := c 0 - (R + r / 4)) (b₀ := c 0 + (R + r / 4))
        (a₁ := c 1 - (R + r / 4)) (b₁ := c 1 + (R + r / 4))
        (a₂ := c 2 - (R + r / 4)) (b₂ := c 2 + (R + r / 4))
        (by linarith) (by linarith) (by linarith)
      rw [h]; congr 1; ring
    rw [hb u₁, hb u₂, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hchain : ENNReal.ofReal ((A.card : ℝ) * (r / 2) ^ 6) ≤ ENNReal.ofReal ((2 * R + r / 2) ^ 6) := by
    calc ENNReal.ofReal ((A.card : ℝ) * (r / 2) ^ 6)
        = ∑ _p ∈ A, ENNReal.ofReal ((r / 2) ^ 6) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
      _ ≤ ∑ p ∈ A, volume (B p) := Finset.sum_le_sum fun p _ => hB_vol p
      _ = volume (⋃ p ∈ A, B p) :=
            (measure_biUnion_finset hB_disj fun p _ => hB_meas p).symm
      _ ≤ volume Big := measure_mono hB_sub
      _ = ENNReal.ofReal ((2 * R + r / 2) ^ 6) := hBig_vol
  have hreal : (A.card : ℝ) * (r / 2) ^ 6 ≤ (2 * R + r / 2) ^ 6 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
  have hpos : (0 : ℝ) < (r / 2) ^ 6 := by positivity
  rw [← le_div_iff₀ hpos] at hreal
  calc (A.card : ℝ) ≤ (2 * R + r / 2) ^ 6 / (r / 2) ^ 6 := hreal
    _ = ((2 * R + r / 2) / (r / 2)) ^ 6 := (div_pow _ _ 6).symm
    _ = (4 * R / r + 1) ^ 6 := by congr 1; field_simp [hr.ne']; ring

open Classical in
lemma exists_measurable_plany_normal (δ θ : ℝ) (T : Finset P) (V : Set S)
    (_hV : MeasurableSet V) (htb_meas : ∀ p : P, MeasurableSet (tb δ p)) :
    ∃ n : S → D, Measurable n ∧
      ∀ x ∈ V, (∃ n₀ : D, (T.filter fun p => x ∈ tb δ p).card ≤
          8 * (T.filter fun p => x ∈ tb δ p ∧ |⟪(p.1 : S), (n₀ : S)⟫| ≤ θ).card) →
        (T.filter fun p => x ∈ tb δ p).card ≤
          8 * (T.filter fun p => x ∈ tb δ p ∧ |⟪(p.1 : S), (n x : S)⟫| ≤ θ).card := by
  classical
  let good : Finset P → Prop := fun F =>
    ∃ n₀ : D, F.card ≤ 8 * (F.filter fun p => |⟪(p.1 : S), (n₀ : S)⟫| ≤ θ).card
  let d₀ : D := ⟨EuclideanSpace.single 0 1, by simp⟩
  let pickN : Finset P → D := fun F => if h : good F then Classical.choose h else d₀
  let F_of (x : S) : Finset P := T.filter (fun p => x ∈ tb δ p)
  let n : S → D := fun x => pickN (F_of x)
  refine ⟨n, ?_, ?_⟩
  · -- Measurable n: preimage of any measurable set U ⊆ D is a finite union of measurable fibers
    intro U _hU
    let fiber : Finset P → Set S := fun F =>
      (⋂ p ∈ F, tb δ p) ∩ (⋂ p ∈ T \ F, (tb δ p)ᶜ)
    have hpre : n ⁻¹' U = ⋃ F ∈ T.powerset.filter (fun F => pickN F ∈ U), fiber F := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · intro hxU
        refine ⟨F_of x, ⟨Finset.filter_subset _ _, hxU⟩, ?_, ?_⟩
        · simp only [Set.mem_iInter, F_of, Finset.mem_filter]
          intro p ⟨_, hp⟩; exact hp
        · simp only [Set.mem_iInter, Finset.mem_sdiff, F_of, Finset.mem_filter, Set.mem_compl_iff]
          intro p ⟨hpT, hnot⟩ hmem; exact hnot ⟨hpT, hmem⟩
      · rintro ⟨F, ⟨hFT, hFU⟩, hxF, hxNotF⟩
        have hEq : F_of x = F := by
          ext p
          simp only [F_of, Finset.mem_filter]
          constructor
          · rintro ⟨hpT, hmem⟩
            by_contra hpF
            have := Set.mem_iInter₂.mp hxNotF p (Finset.mem_sdiff.mpr ⟨hpT, hpF⟩)
            exact this hmem
          · intro hpF
            exact ⟨hFT hpF, Set.mem_iInter₂.mp hxF p hpF⟩
        dsimp [n]
        rw [hEq]
        exact hFU
    rw [hpre]
    refine Finset.measurableSet_biUnion _ fun F _ => ?_
    exact (Finset.measurableSet_biInter F fun p _ => htb_meas p).inter
      (Finset.measurableSet_biInter (T \ F) fun p _ => (htb_meas p).compl)
  · intro x _hxV ⟨n₀, hcard⟩
    have hgood : good (F_of x) := by
      refine ⟨n₀, ?_⟩
      simpa only [F_of, Finset.filter_filter] using hcard
    have hspec := Classical.choose_spec hgood
    have hn_eq : n x = Classical.choose hgood := by simp [n, pickN, hgood]
    rw [hn_eq]
    simpa only [F_of, Finset.filter_filter] using hspec

/-!  Local anisotropic rescaling volume bound (`local_volume_bound`) -/

def flipTube (p : P) : P :=
  (⟨-(p.1 : S), by simp⟩, p.2 + (p.1 : S))

open Classical in
noncomputable def orientTube (q p : P) : P :=
  if ‖(p.1 : S) - (q.1 : S)‖ ≤ ‖(p.1 : S) + (q.1 : S)‖ then p else flipTube p

lemma tb_orientTube (r : ℝ) (q p : P) : tb r (orientTube q p) = tb r p := by
  classical
  unfold orientTube
  split_ifs
  · rfl
  · exact tb_flip r p

lemma orientTube_coords {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 4 * r₂ < 1) {p q : P}
    (hsub : tb r₁ p ⊆ tb r₂ q) :
    ‖((orientTube q p).1 : S) - (q.1 : S)‖ ≤ 4 * r₂ ∧
      ‖(orientTube q p).2 - q.2‖ ≤ 7 * r₂ := by
  classical
  have hq : ‖(q.1 : S)‖ = 1 := by simp
  rcases tb_subset_tb_coords hr₁ p q hsub with ⟨hd, hb⟩ | ⟨hd, hb⟩
  · have hplus : 1 < ‖(p.1 : S) + (q.1 : S)‖ := by
      have heq : (2 : ℝ) • (q.1 : S) = ((p.1 : S) + (q.1 : S)) - ((p.1 : S) - (q.1 : S)) := by module
      have h1 : ‖(2 : ℝ) • (q.1 : S)‖ ≤ ‖(p.1 : S) + (q.1 : S)‖ + ‖(p.1 : S) - (q.1 : S)‖ := by
        rw [heq]; exact norm_sub_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hq, mul_one] at h1
      linarith
    have hle : ‖(p.1 : S) - (q.1 : S)‖ ≤ ‖(p.1 : S) + (q.1 : S)‖ := by linarith
    simp only [orientTube, if_pos hle]
    have hr₂_nn : 0 ≤ r₂ := by linarith [norm_nonneg ((p.1 : S) - (q.1 : S))]
    exact ⟨hd, by linarith⟩
  · have hminus : 1 < ‖(p.1 : S) - (q.1 : S)‖ := by
      have heq : (2 : ℝ) • (q.1 : S) = ((p.1 : S) + (q.1 : S)) - ((p.1 : S) - (q.1 : S)) := by module
      have h1 : ‖(2 : ℝ) • (q.1 : S)‖ ≤ ‖(p.1 : S) + (q.1 : S)‖ + ‖(p.1 : S) - (q.1 : S)‖ := by
        rw [heq]; exact norm_sub_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hq, mul_one] at h1
      linarith
    have hnot : ¬ ‖(p.1 : S) - (q.1 : S)‖ ≤ ‖(p.1 : S) + (q.1 : S)‖ := by linarith
    simp only [orientTube, if_neg hnot, flipTube]
    constructor
    · have heq : -(p.1 : S) - (q.1 : S) = -((p.1 : S) + (q.1 : S)) := by abel
      rw [heq, norm_neg]
      exact hd
    · have heq : p.2 + (p.1 : S) - q.2 = (p.2 - (q.2 + (q.1 : S))) + ((p.1 : S) + (q.1 : S)) := by abel
      rw [heq]
      exact (norm_add_le _ _).trans (by linarith)

lemma orientTube_coords_rev {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 4 * r₂ < 1) {op u : P}
    (hsub : tb r₁ op ⊆ tb r₂ u) :
    ‖((orientTube op u).1 : S) - (op.1 : S)‖ ≤ 4 * r₂ ∧
      ‖(orientTube op u).2 - op.2‖ ≤ 11 * r₂ := by
  classical
  have hc := orientTube_coords hr₁ hr₂ hsub
  have heq1 : ‖(u.1 : S) - (op.1 : S)‖ = ‖(op.1 : S) - (u.1 : S)‖ := norm_sub_rev _ _
  have heq2 : ‖(u.1 : S) + (op.1 : S)‖ = ‖(op.1 : S) + (u.1 : S)‖ := by rw [add_comm]
  dsimp [orientTube] at hc ⊢
  by_cases h1 : ‖(op.1 : S) - (u.1 : S)‖ ≤ ‖(op.1 : S) + (u.1 : S)‖
  · have h1' : ‖(u.1 : S) - (op.1 : S)‖ ≤ ‖(u.1 : S) + (op.1 : S)‖ := by rwa [heq1, heq2]
    rw [if_pos h1] at hc
    rw [if_pos h1']
    exact ⟨by rw [norm_sub_rev]; exact hc.1,
      by rw [norm_sub_rev]; linarith [hc.2, norm_nonneg (op.2 - u.2)]⟩
  · have h1' : ¬ ‖(u.1 : S) - (op.1 : S)‖ ≤ ‖(u.1 : S) + (op.1 : S)‖ := by rwa [heq1, heq2]
    rw [if_neg h1] at hc
    rw [if_neg h1']
    simp only [flipTube] at hc ⊢
    have hd : ‖-(u.1 : S) - (op.1 : S)‖ ≤ 4 * r₂ := by
      have heq : -(u.1 : S) - (op.1 : S) = -(op.1 : S) - (u.1 : S) := by abel
      rw [heq]; exact hc.1
    refine ⟨hd, ?_⟩
    have heq : u.2 + (u.1 : S) - op.2 = -(op.2 + (op.1 : S) - u.2) - (-(u.1 : S) - (op.1 : S)) := by abel
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    linarith [hc.2]

open Classical in
/-- Anisotropic rescaling of a single tube relative to `q` and an isometry `U` with `U e₀ = q.1`. -/
noncomputable def anisoMapTube (U : S ≃ₗᵢ[ℝ] S) (q : P) (ρ : ℝ) (p : P) : P :=
  let A : S →ₗ[ℝ] S := diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ))
  let op := orientTube q p
  let w := A (U.symm (op.1 : S))
  let d₀ : D := ⟨EuclideanSpace.single 0 1, by simp⟩
  if hw : w ≠ 0 then
    (⟨‖w‖⁻¹ • w, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩,
      A (U.symm (op.2 - q.2)))
  else (d₀, A (U.symm (op.2 - q.2)))

lemma aniso_norm_lb {U : S ≃ₗᵢ[ℝ] S} {q : P} (hU : U (EuclideanSpace.single 0 1) = (q.1 : S))
    {ρ : ℝ} (hρle : ρ ≤ 1 / 4) {v : S} (hv : ‖v - (q.1 : S)‖ ≤ 5 * ρ / 4) :
    1 / 8 ≤ ‖diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm v)‖ := by
  have hdiff : ‖U.symm v - EuclideanSpace.single 0 1‖ ≤ 5 * ρ / 4 := by
    have heq : U (U.symm v - EuclideanSpace.single 0 1) = v - (q.1 : S) := by
      rw [map_sub, LinearIsometryEquiv.apply_symm_apply, hU]
    rw [← U.norm_map, heq]
    exact hv
  have h0_diff : |(U.symm v) 0 - 1| ≤ 5 * ρ / 4 := by
    have h1 := PiLp.norm_apply_le (U.symm v - (EuclideanSpace.single 0 1 : S)) 0
    simpa [PiLp.sub_apply, EuclideanSpace.single] using h1.trans hdiff
  have hv0 : 1 / 2 ≤ (U.symm v) 0 := by
    have := (abs_le.mp h0_diff).1
    linarith
  have hA0 : |(diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm v)) 0| ≤
      ‖diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm v)‖ :=
    PiLp.norm_apply_le (diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm v)) 0
  have hval : (diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm v)) 0 =
      (1 / 4) * (U.symm v) 0 := by simp [diagLinear]
  rw [hval, abs_of_nonneg (by linarith)] at hA0
  linarith

lemma aniso_norm_ub {U : S ≃ₗᵢ[ℝ] S} {q : P} (hU : U (EuclideanSpace.single 0 1) = (q.1 : S))
    {ρ : ℝ} (hρpos : 0 < ρ) {v : S} (hv1 : ‖v‖ = 1) (hvd : ‖v - (q.1 : S)‖ ≤ ρ) :
    ‖diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm v)‖ ≤ 1 := by
  have hdiff : ‖U.symm v - EuclideanSpace.single 0 1‖ ≤ ρ := by
    have heq : U (U.symm v - EuclideanSpace.single 0 1) = v - (q.1 : S) := by
      rw [map_sub, LinearIsometryEquiv.apply_symm_apply, hU]
    rw [← U.norm_map, heq]
    exact hvd
  have hc0 : |(U.symm v) 0| ≤ 1 := by
    calc |(U.symm v) 0| ≤ ‖U.symm v‖ := PiLp.norm_apply_le (U.symm v) 0
      _ = ‖v‖ := U.symm.norm_map v
      _ = 1 := hv1
  have hc1 : |(U.symm v) 1| ≤ ρ := by
    have := PiLp.norm_apply_le (U.symm v - (EuclideanSpace.single 0 1 : S)) 1
    simpa [PiLp.sub_apply, EuclideanSpace.single] using this.trans hdiff
  have hc2 : |(U.symm v) 2| ≤ ρ := by
    have := PiLp.norm_apply_le (U.symm v - (EuclideanSpace.single 0 1 : S)) 2
    simpa [PiLp.sub_apply, EuclideanSpace.single] using this.trans hdiff
  have hsq : ‖diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm v)‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, diagLinear, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have s0 : (1 / 4 * (U.symm v) 0) ^ 2 ≤ 1 / 16 := by
      have h : |(U.symm v) 0| ^ 2 ≤ 1 ^ 2 := by gcongr
      rw [sq_abs] at h
      linarith [show (1 / 4 * (U.symm v) 0) ^ 2 = (1 / 16) * (U.symm v) 0 ^ 2 by ring]
    have s1 : (1 / (4 * ρ) * (U.symm v) 1) ^ 2 ≤ 1 / 16 := by
      have h1 : |(U.symm v) 1| ^ 2 ≤ ρ ^ 2 := by gcongr
      rw [sq_abs] at h1
      have hpos : 0 ≤ (1 / (4 * ρ)) ^ 2 := sq_nonneg _
      calc (1 / (4 * ρ) * (U.symm v) 1) ^ 2
          = (1 / (4 * ρ)) ^ 2 * (U.symm v) 1 ^ 2 := by ring
        _ ≤ (1 / (4 * ρ)) ^ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_left h1 hpos
        _ = 1 / 16 := by field_simp [hρpos.ne']; ring
    have s2 : (1 / (4 * ρ) * (U.symm v) 2) ^ 2 ≤ 1 / 16 := by
      have h2 : |(U.symm v) 2| ^ 2 ≤ ρ ^ 2 := by gcongr
      rw [sq_abs] at h2
      have hpos : 0 ≤ (1 / (4 * ρ)) ^ 2 := sq_nonneg _
      calc (1 / (4 * ρ) * (U.symm v) 2) ^ 2
          = (1 / (4 * ρ)) ^ 2 * (U.symm v) 2 ^ 2 := by ring
        _ ≤ (1 / (4 * ρ)) ^ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_left h2 hpos
        _ = 1 / 16 := by field_simp [hρpos.ne']; ring
    linarith
  nlinarith [norm_nonneg (diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm v))]

lemma anisoMapTube_in {U : S ≃ₗᵢ[ℝ] S} {q : P} (hU : U (EuclideanSpace.single 0 1) = (q.1 : S))
    {δ ρ : ℝ} (hδpos : 0 < δ) (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 4) {p : P}
    (hsub : tb δ p ⊆ tb (ρ / 4) q) :
    (fun x : S => diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm (x - q.2))) '' tb δ p ⊆
      tb (δ / (4 * ρ)) (anisoMapTube U q ρ p) := by
  classical
  let A : S →ₗ[ℝ] S := diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ))
  let op := orientTube q p
  let w := A (U.symm (op.1 : S))
  have hcoords := orientTube_coords hδpos.le (by linarith) hsub
  have hdir : ‖(op.1 : S) - (q.1 : S)‖ ≤ ρ := by linarith [hcoords.1]
  have hAw_lb : 1 / 8 ≤ ‖w‖ := aniso_norm_lb hU hρle (by linarith)
  have hAw_ub : ‖w‖ ≤ 1 := aniso_norm_ub hU hρpos (by simp) hdir
  have hAw_ne : w ≠ 0 := norm_pos_iff.mp (by linarith)
  rintro _ ⟨x, hx, rfl⟩
  rw [← tb_orientTube δ q p] at hx
  rcases hx with ⟨t, ht, hdist⟩
  refine ⟨t * ‖w‖, ⟨mul_nonneg ht.1 (norm_nonneg w), ?_⟩, ?_⟩
  · calc t * ‖w‖ ≤ 1 * 1 := mul_le_mul ht.2 hAw_ub (norm_nonneg w) zero_le_one
      _ = 1 := one_mul 1
  · have hmt : anisoMapTube U q ρ p = (⟨‖w‖⁻¹ • w, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hAw_ne)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hAw_ne)]⟩, A (U.symm (op.2 - q.2))) := by
      dsimp only [anisoMapTube]
      exact dif_pos hAw_ne
    rw [hmt, dist_eq_norm]
    have hsmul : (t * ‖w‖) • (‖w‖⁻¹ • w) = t • w := by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hAw_ne), mul_one]
    rw [hsmul]
    have hlin : A (U.symm (x - q.2)) - (A (U.symm (op.2 - q.2)) + t • w) =
        A (U.symm (x - (op.2 + t • (op.1 : S)))) := by
      dsimp [w]
      rw [← map_smul, ← map_smul, ← map_add, ← map_add, ← map_sub, ← map_sub]
      congr 2; abel
    rw [hlin]
    calc ‖A (U.symm (x - (op.2 + t • (op.1 : S))))‖
        ≤ (1 / (4 * ρ)) * ‖U.symm (x - (op.2 + t • (op.1 : S)))‖ :=
            norm_aniso_le hρpos (by linarith) _
      _ = (1 / (4 * ρ)) * dist x (op.2 + t • (op.1 : S)) := by
            rw [U.symm.norm_map, dist_eq_norm]
      _ ≤ (1 / (4 * ρ)) * δ := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = δ / (4 * ρ) := by ring

lemma anisoMapTube_base_le2 {U : S ≃ₗᵢ[ℝ] S} {q : P}
    {δ ρ : ℝ} (hδpos : 0 < δ) (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 4) {p : P}
    (hsub : tb δ p ⊆ tb (ρ / 4) q) :
    ‖(anisoMapTube U q ρ p).2‖ ≤ 2 := by
  classical
  have hcoords := orientTube_coords hδpos.le (by linarith) hsub
  have h2 : (anisoMapTube U q ρ p).2 =
      diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm ((orientTube q p).2 - q.2)) := by
    dsimp [anisoMapTube]; split_ifs <;> rfl
  rw [h2]
  calc ‖diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ)) (U.symm ((orientTube q p).2 - q.2))‖
      ≤ (1 / (4 * ρ)) * ‖U.symm ((orientTube q p).2 - q.2)‖ :=
          norm_aniso_le hρpos (by linarith) _
    _ = (1 / (4 * ρ)) * ‖(orientTube q p).2 - q.2‖ := by rw [U.symm.norm_map]
    _ ≤ (1 / (4 * ρ)) * (7 * (ρ / 4)) := mul_le_mul_of_nonneg_left hcoords.2 (by positivity)
    _ = 7 / 16 := by field_simp [hρpos.ne']; ring
    _ ≤ 2 := by norm_num

lemma anisoMapTube_subscale {U : S ≃ₗᵢ[ℝ] S} {q : P}
    (hU : U (EuclideanSpace.single 0 1) = (q.1 : S))
    {δ ρ r_j : ℝ} (hδpos : 0 < δ) (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 4) (hrj_le : r_j ≤ ρ / 16)
    {p u : P} (hsub_q : tb δ p ⊆ tb (ρ / 4) q) (hsub_u : tb δ p ⊆ tb r_j u) :
    tb (δ / (4 * ρ)) (anisoMapTube U q ρ p) ⊆
      tb (δ / (4 * ρ) + 75 * r_j / (4 * ρ)) (anisoMapTube U q ρ u) := by
  classical
  let A : S →ₗ[ℝ] S := diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ))
  let op := orientTube q p
  have hop_coords := orientTube_coords hδpos.le (by linarith) hsub_q
  have hpu_op : tb δ op ⊆ tb r_j u := by rw [tb_orientTube]; exact hsub_u
  let ou := orientTube op u
  have hou_coords := orientTube_coords_rev hδpos.le (by linarith) hpu_op
  have hou_eq : orientTube q u = ou := by
    have hdu_q : ‖(ou.1 : S) - (q.1 : S)‖ ≤ 5 * ρ / 4 := by
      have heq : (ou.1 : S) - (q.1 : S) = ((ou.1 : S) - (op.1 : S)) + ((op.1 : S) - (q.1 : S)) := by abel
      rw [heq]
      exact (norm_add_le _ _).trans (by linarith [hou_coords.1, hop_coords.1])
    have hq1 : ‖(q.1 : S)‖ = 1 := by simp
    have hplus : 1 < ‖(ou.1 : S) + (q.1 : S)‖ := by
      have heq : (2 : ℝ) • (q.1 : S) = ((ou.1 : S) + (q.1 : S)) - ((ou.1 : S) - (q.1 : S)) := by module
      have h1 : ‖(2 : ℝ) • (q.1 : S)‖ ≤ ‖(ou.1 : S) + (q.1 : S)‖ + ‖(ou.1 : S) - (q.1 : S)‖ := by
        rw [heq]; exact norm_sub_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hq1, mul_one] at h1
      linarith
    dsimp [orientTube, ou]
    split_ifs with h1 h2 h3
    · rfl
    · exfalso
      have hneg : ‖(u.1 : S) + (q.1 : S)‖ = ‖((flipTube u).1 : S) - (q.1 : S)‖ := by
        simp only [flipTube]; rw [show -(u.1 : S) - (q.1 : S) = -((u.1 : S) + (q.1 : S)) by abel, norm_neg]
      have hpos' : ‖(u.1 : S) - (q.1 : S)‖ = ‖((flipTube u).1 : S) + (q.1 : S)‖ := by
        simp only [flipTube]; rw [show -(u.1 : S) + (q.1 : S) = -((u.1 : S) - (q.1 : S)) by abel, norm_neg]
      have hlt1 : ‖(u.1 : S) + (q.1 : S)‖ < 1 := by
        rw [hneg]; have : ou = flipTube u := by simp [ou, orientTube, if_neg h2]
        rw [← this]; linarith
      have hgt1 : 1 < ‖(u.1 : S) - (q.1 : S)‖ := by
        rw [hpos']; have : ou = flipTube u := by simp [ou, orientTube, if_neg h2]
        rw [← this]; exact hplus
      linarith
    · exfalso
      have : ou = u := by simp [ou, orientTube, if_pos h3]
      rw [this] at hdu_q hplus
      linarith
    · rfl
  have hvp_lb : 1 / 8 ≤ ‖A (U.symm (op.1 : S))‖ :=
    aniso_norm_lb hU hρle (by linarith [hop_coords.1])
  have hvu_lb : 1 / 8 ≤ ‖A (U.symm (ou.1 : S))‖ := by
    apply aniso_norm_lb hU hρle
    have heq : (ou.1 : S) - (q.1 : S) = ((ou.1 : S) - (op.1 : S)) + ((op.1 : S) - (q.1 : S)) := by abel
    rw [heq]
    exact (norm_add_le _ _).trans (by linarith [hou_coords.1, hop_coords.1])
  have hvp_ne : A (U.symm (op.1 : S)) ≠ 0 := norm_pos_iff.mp (by linarith)
  have hvu_ne : A (U.symm (ou.1 : S)) ≠ 0 := norm_pos_iff.mp (by linarith)
  have hdir_diff : ‖((anisoMapTube U q ρ p).1 : S) - ((anisoMapTube U q ρ u).1 : S)‖ ≤
      64 * r_j / (4 * ρ) := by
    have hmp : ((anisoMapTube U q ρ p).1 : S) = ‖A (U.symm (op.1 : S))‖⁻¹ • A (U.symm (op.1 : S)) := by
      dsimp only [anisoMapTube]; rw [dif_pos hvp_ne]
    have hmu : ((anisoMapTube U q ρ u).1 : S) = ‖A (U.symm (ou.1 : S))‖⁻¹ • A (U.symm (ou.1 : S)) := by
      have hvu_ne' : A (U.symm ((orientTube q u).1 : S)) ≠ 0 := by rwa [hou_eq]
      dsimp only [anisoMapTube]; rw [dif_pos hvu_ne']; simp only [hou_eq]; rfl
    rw [hmp, hmu]
    calc ‖‖A (U.symm (op.1 : S))‖⁻¹ • A (U.symm (op.1 : S)) -
          ‖A (U.symm (ou.1 : S))‖⁻¹ • A (U.symm (ou.1 : S))‖
        ≤ (2 / (1 / 8)) * ‖A (U.symm (op.1 : S)) - A (U.symm (ou.1 : S))‖ :=
            unit_diff_le (by norm_num) hvp_lb hvu_lb
      _ = 16 * ‖A (U.symm ((op.1 : S) - (ou.1 : S)))‖ := by
            rw [← map_sub, ← map_sub]; ring_nf
      _ ≤ 16 * ((1 / (4 * ρ)) * ‖U.symm ((op.1 : S) - (ou.1 : S))‖) :=
            mul_le_mul_of_nonneg_left (norm_aniso_le hρpos (by linarith) _) (by norm_num)
      _ = 16 * ((1 / (4 * ρ)) * ‖(ou.1 : S) - (op.1 : S)‖) := by
            rw [U.symm.norm_map, norm_sub_rev]
      _ ≤ 16 * ((1 / (4 * ρ)) * (4 * r_j)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hou_coords.1 (by positivity)) (by norm_num)
      _ = 64 * r_j / (4 * ρ) := by ring
  have hbase_diff : ‖(anisoMapTube U q ρ p).2 - (anisoMapTube U q ρ u).2‖ ≤ 11 * r_j / (4 * ρ) := by
    have hmp : (anisoMapTube U q ρ p).2 = A (U.symm (op.2 - q.2)) := by
      dsimp only [anisoMapTube]; split_ifs <;> rfl
    have hmu : (anisoMapTube U q ρ u).2 = A (U.symm (ou.2 - q.2)) := by
      have h1 : (anisoMapTube U q ρ u).2 = A (U.symm ((orientTube q u).2 - q.2)) := by
        dsimp only [anisoMapTube]; split_ifs <;> rfl
      rw [h1, hou_eq]
    rw [hmp, hmu]
    have heq : A (U.symm (op.2 - q.2)) - A (U.symm (ou.2 - q.2)) = A (U.symm (op.2 - ou.2)) := by
      rw [← map_sub, ← map_sub]; congr 2; abel
    rw [heq]
    calc ‖A (U.symm (op.2 - ou.2))‖
        ≤ (1 / (4 * ρ)) * ‖U.symm (op.2 - ou.2)‖ := norm_aniso_le hρpos (by linarith) _
      _ = (1 / (4 * ρ)) * ‖ou.2 - op.2‖ := by rw [U.symm.norm_map, norm_sub_rev]
      _ ≤ (1 / (4 * ρ)) * (11 * r_j) := mul_le_mul_of_nonneg_left hou_coords.2 (by positivity)
      _ = 11 * r_j / (4 * ρ) := by ring
  have hsub_t := tb_subset_of_close (r₁ := δ / (4 * ρ)) hdir_diff hbase_diff
  have hsum : δ / (4 * ρ) + 64 * r_j / (4 * ρ) + 11 * r_j / (4 * ρ) =
      δ / (4 * ρ) + 75 * r_j / (4 * ρ) := by ring
  rwa [hsum] at hsub_t

/-- Local volume lower bound inside `tb (ρ / 4) q` via anisotropic rescaling and `habove`. -/
lemma local_volume_bound
    {δ ρ η η₁ σ₁ ε' δ₁ C₁ M_low θ_sh : ℝ} {m₁ : ℕ}
    (hδpos : 0 < δ) (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 4)
    (_hδ'le : δ / (4 * ρ) ≤ δ₁) (hδ'le1 : δ / (4 * ρ) ≤ 1 / 2)
    (_hηpos : 0 < η) (_hη₁pos : 0 < η₁) (_hσ₁pos : 0 < σ₁) (_hC₁pos : 0 < C₁)
    (hM_low : 0 < M_low) (hθ_sh : 0 < θ_sh)
    (habove_inst : ∀ (T' : Finset P) (V' : Set S),
      MeasurableSet V' → T'.Nonempty → (∀ p ∈ T', ‖p.2‖ ≤ 2) →
      (∀ p ∈ T', ∀ q ∈ T', p ≠ q →
        δ / (4 * ρ) ≤ dist (p.1 : S) (q.1 : S) ∨ δ / (4 * ρ) ≤ dist p.2 q.2) →
      (T'.card : ℝ) ≤ (δ / (4 * ρ)) ^ (-η₁) / (δ / (4 * ρ)) ^ 2 →
      (∀ (U : S ≃ₗᵢ[ℝ] S) x₀ a b c, 0 < a → 0 < b → 0 < c → ∀ T'' ⊆ T',
        (∀ p ∈ T'', tb (δ / (4 * ρ)) p ⊆ prism U x₀ a b c) →
        (T''.card : ℝ) ≤ (δ / (4 * ρ)) ^ (-η₁) * (a * b * c) * T'.card) →
      (∀ p ∈ T', ENNReal.ofReal ((δ / (4 * ρ)) ^ η₁ * (δ / (4 * ρ)) ^ 2) ≤
        volume (tb (δ / (4 * ρ)) p ∩ V')) →
      (∀ j ∈ Finset.Ioo 0 m₁, ∃ Q : Finset P,
        (Q.card : ℝ) ≤ (δ / (4 * ρ)) ^ (-σ₁) / ((δ / (4 * ρ)) ^ ((j : ℝ) / m₁)) ^ 2 ∧
        ∀ p ∈ T', ∃ q ∈ Q, tb (δ / (4 * ρ)) p ⊆ tb ((δ / (4 * ρ)) ^ ((j : ℝ) / m₁)) q) →
      ENNReal.ofReal (C₁ * (δ / (4 * ρ)) ^ ε') ≤ volume V')
    (T : Finset P) (q : P) (T_q : Finset P) (S_q : Set S)
    (hSq_meas : MeasurableSet S_q) (hTq_sub : T_q ⊆ T)
    (hTq_in : ∀ p ∈ T_q, tb δ p ⊆ tb (ρ / 4) q)
    (hT_card : (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2)
    (hT_wolff : ∀ (U : S ≃ₗᵢ[ℝ] S) x₀ a b c, 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
      (∀ p ∈ T', tb δ p ⊆ prism U x₀ a b c) →
      (T'.card : ℝ) ≤ δ ^ (-η) * (a * b * c) * T.card)
    (hTq_heavy : M_low ≤ (T_q.card : ℝ))
    (hSq_mass : ENNReal.ofReal (θ_sh * (T_q.card : ℝ) * δ ^ 2) ≤
      ∑ p ∈ T_q, volume (tb δ p ∩ S_q))
    (hsub_scales : ∀ j ∈ Finset.Ioo 0 m₁, ∃ (r_j : ℝ) (U_j : Finset P),
      0 < r_j ∧ r_j ≤ ρ / 16 ∧
      δ / (4 * ρ) + 75 * r_j / (4 * ρ) ≤ (δ / (4 * ρ)) ^ ((j : ℝ) / (m₁ : ℝ)) ∧
      (U_j.card : ℝ) ≤ (δ / (4 * ρ)) ^ (-σ₁) / ((δ / (4 * ρ)) ^ ((j : ℝ) / (m₁ : ℝ))) ^ 2 ∧
      ∀ p ∈ T_q, ∃ u ∈ U_j, tb δ p ⊆ tb r_j u)
    (hCWA_num : (4608 : ℝ) * δ ^ (-2 * η) * (16 / θ_sh) *
      (512 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) / M_low) ≤ (δ / (4 * ρ)) ^ (-η₁))
    (hCard_num : (T_q.card : ℝ) ≤ (δ / (4 * ρ)) ^ (-η₁) / (δ / (4 * ρ)) ^ 2)
    (hShade_num : (δ / (4 * ρ)) ^ η₁ * (δ / (4 * ρ)) ^ 2 ≤ (θ_sh / 2) * δ ^ 2 / (64 * ρ ^ 2)) :
    ENNReal.ofReal (C₁ * 64 * ρ ^ 2 * (δ / (4 * ρ)) ^ ε') ≤ volume S_q := by
  classical
  let δ' : ℝ := δ / (4 * ρ)
  have hδ'pos : 0 < δ' := by dsimp [δ']; positivity
  have hδle_half : δ ≤ 1 / 2 := by
    have : δ ≤ 2 * ρ := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ρ)).mp hδ'le1
      linarith
    linarith
  let T_q1 : Finset P := T_q.filter (fun p => ENNReal.ofReal ((θ_sh / 2) * δ ^ 2) ≤ volume (tb δ p ∩ S_q))
  have hTq1_card : (θ_sh / 16) * (T_q.card : ℝ) ≤ (T_q1.card : ℝ) := by
    have hsum_le : ∑ p ∈ T_q, volume (tb δ p ∩ S_q) ≤
        ENNReal.ofReal ((T_q1.card : ℝ) * (8 * δ ^ 2) + (T_q.card : ℝ) * ((θ_sh / 2) * δ ^ 2)) := by
      have hsplit : ∑ p ∈ T_q, volume (tb δ p ∩ S_q) =
          (∑ p ∈ T_q1, volume (tb δ p ∩ S_q)) + (∑ p ∈ T_q \ T_q1, volume (tb δ p ∩ S_q)) := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff)]
        congr 1; ext p; simp only [Finset.mem_union, Finset.mem_sdiff, T_q1, Finset.mem_filter]; tauto
      rw [hsplit, ENNReal.ofReal_add (by positivity) (by positivity)]
      refine add_le_add ?_ ?_
      · calc ∑ p ∈ T_q1, volume (tb δ p ∩ S_q)
            ≤ ∑ _p ∈ T_q1, ENNReal.ofReal (8 * δ ^ 2) := Finset.sum_le_sum fun p _ =>
                (measure_mono Set.inter_subset_left).trans (volume_tb_le hδpos hδle_half p)
          _ = ENNReal.ofReal ((T_q1.card : ℝ) * (8 * δ ^ 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  ENNReal.ofReal_natCast]
      · calc ∑ p ∈ T_q \ T_q1, volume (tb δ p ∩ S_q)
            ≤ ∑ _p ∈ T_q \ T_q1, ENNReal.ofReal ((θ_sh / 2) * δ ^ 2) := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hnot : ¬ ENNReal.ofReal ((θ_sh / 2) * δ ^ 2) ≤ volume (tb δ p ∩ S_q) := by
                  simp only [Finset.mem_sdiff, T_q1, Finset.mem_filter] at hp
                  exact fun h => hp.2 ⟨hp.1, h⟩
                exact le_of_not_ge hnot
          _ = ENNReal.ofReal (((T_q \ T_q1).card : ℝ) * ((θ_sh / 2) * δ ^ 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                  ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal ((T_q.card : ℝ) * ((θ_sh / 2) * δ ^ 2)) := by
                apply ENNReal.ofReal_le_ofReal
                have hle : ((T_q \ T_q1).card : ℝ) ≤ (T_q.card : ℝ) := by
                  exact_mod_cast Finset.card_le_card Finset.sdiff_subset
                exact mul_le_mul_of_nonneg_right hle (by positivity)
    have hreal : θ_sh * (T_q.card : ℝ) * δ ^ 2 ≤
        (T_q1.card : ℝ) * (8 * δ ^ 2) + (T_q.card : ℝ) * ((θ_sh / 2) * δ ^ 2) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hSq_mass.trans hsum_le)
    have hd2 : 0 < δ ^ 2 := sq_pos_of_pos hδpos
    have hdiv : θ_sh * (T_q.card : ℝ) ≤ (T_q1.card : ℝ) * 8 + (T_q.card : ℝ) * (θ_sh / 2) := by
      have : (θ_sh * (T_q.card : ℝ)) * δ ^ 2 ≤
          ((T_q1.card : ℝ) * 8 + (T_q.card : ℝ) * (θ_sh / 2)) * δ ^ 2 := by linarith
      exact le_of_mul_le_mul_right this hd2
    linarith
  have hTq1_ne : T_q1.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, Finset.card_empty, Nat.cast_zero] at hTq1_card
    have hpos : 0 < (θ_sh / 16) * (T_q.card : ℝ) := by
      have : 0 < (T_q.card : ℝ) := lt_of_lt_of_le hM_low hTq_heavy
      positivity
    linarith
  obtain ⟨U, hU⟩ := exists_isometry_e0 q.1
  let A : S →ₗ[ℝ] S := diagLinear (1 / 4) (1 / (4 * ρ)) (1 / (4 * ρ))
  let Φ : S → S := fun x => A (U.symm (x - q.2))
  let V' : Set S := Φ '' S_q
  let mapTube : P → P := anisoMapTube U q ρ
  have hΦ_meas : MeasurableSet V' := by
    have hpre : V' = (fun y : S => U (diagLinear 4 (4 * ρ) (4 * ρ) y) + q.2) ⁻¹' S_q := by
      ext y
      simp only [V', Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hAinv : diagLinear 4 (4 * ρ) (4 * ρ) (A (U.symm (x - q.2))) = U.symm (x - q.2) := by
          ext i; fin_cases i
          · simp [A, diagLinear]
          · change (4 * ρ) * (1 / (4 * ρ) * (U.symm (x - q.2)) 1) = (U.symm (x - q.2)) 1
            field_simp [hρpos.ne']
          · change (4 * ρ) * (1 / (4 * ρ) * (U.symm (x - q.2)) 2) = (U.symm (x - q.2)) 2
            field_simp [hρpos.ne']
        rw [hAinv, LinearIsometryEquiv.apply_symm_apply, sub_add_cancel]
        exact hx
      · intro hy
        refine ⟨U (diagLinear 4 (4 * ρ) (4 * ρ) y) + q.2, hy, ?_⟩
        dsimp [Φ]
        rw [add_sub_cancel_right, LinearIsometryEquiv.symm_apply_apply]
        ext i; fin_cases i
        · simp [A, diagLinear]
        · change (1 / (4 * ρ)) * (4 * ρ * y 1) = y 1
          field_simp [hρpos.ne']
        · change (1 / (4 * ρ)) * (4 * ρ * y 2) = y 2
          field_simp [hρpos.ne']
    rw [hpre]
    have hcont : Continuous (fun y : S => U (diagLinear 4 (4 * ρ) (4 * ρ) y) + q.2) :=
      (U.continuous.comp (diagLinear 4 (4 * ρ) (4 * ρ)).continuous_of_finiteDimensional).add continuous_const
    exact hSq_meas.preimage hcont.measurable
  let close : P → P → Prop := fun a b => dist (a.1 : S) (b.1 : S) < δ' ∧ dist a.2 b.2 < δ'
  obtain ⟨T_q'', hTq''_sub, hTq''_sep, hTq''_cov⟩ :=
    exists_maximal_separated (T_q1.image mapTube) close
      (fun x y h => ⟨by rw [dist_comm]; exact h.1, by rw [dist_comm]; exact h.2⟩)
      (fun x => ⟨by simp [hδ'pos], by simp [hδ'pos]⟩)
  have hTq''_ne : T_q''.Nonempty := by
    obtain ⟨p, hp⟩ := hTq1_ne
    obtain ⟨p', hp', _⟩ := hTq''_cov (mapTube p) (Finset.mem_image_of_mem mapTube hp)
    exact ⟨p', hp'⟩
  have hcoll_bound : ∀ p' ∈ T_q'',
      ((T_q1.filter fun p => close (mapTube p) p').card : ℝ) ≤ 4608 * δ ^ (-2 * η) := by
    intro p' _hp'
    obtain ⟨U', x₀', hpr'⟩ := tb_subset_prism (show 0 < 3 * δ' by positivity) p'
    obtain ⟨U'', x₀'', a', b', c', ha', hb', hc', hvol', hpull⟩ :=
      pullback_prism_aniso U q.2 hρpos U' x₀'
        (a := 1 + 2 * (3 * δ')) (b := 2 * (3 * δ')) (c := 2 * (3 * δ'))
        (by positivity) (by positivity) (by positivity)
    let T_coll : Finset P := T_q1.filter (fun p => close (mapTube p) p')
    have hcoll_sub : T_coll ⊆ T := (Finset.filter_subset _ _).trans
      ((Finset.filter_subset _ _).trans hTq_sub)
    have hcoll_in : ∀ p ∈ T_coll, tb δ p ⊆ prism U'' x₀'' a' b' c' := by
      intro p hp
      have hp1 : p ∈ T_q1 := (Finset.mem_filter.mp hp).1
      have hcl : close (mapTube p) p' := (Finset.mem_filter.mp hp).2
      have hpq : p ∈ T_q := (Finset.mem_filter.mp hp1).1
      intro x hx
      apply hpull
      change Φ x ∈ prism U' x₀' (1 + 2 * (3 * δ')) (2 * (3 * δ')) (2 * (3 * δ'))
      apply hpr'
      have h1 : Φ x ∈ tb δ' (mapTube p) := anisoMapTube_in hU hδpos hρpos hρle (hTq_in p hpq) ⟨x, hx, rfl⟩
      have h2 : tb δ' (mapTube p) ⊆ tb (δ' + δ' + δ') p' :=
        tb_subset_of_close (by rw [← dist_eq_norm]; exact hcl.1.le)
          (by rw [← dist_eq_norm]; exact hcl.2.le)
      have h3 : δ' + δ' + δ' = 3 * δ' := by ring
      rw [h3] at h2
      exact h2 h1
    have hwolff := hT_wolff U'' x₀'' a' b' c' ha' hb' hc' T_coll hcoll_sub hcoll_in
    have hvol_le : a' * b' * c' ≤ 4608 * δ ^ 2 := by
      rw [hvol']
      have h1 : 1 + 2 * (3 * δ') ≤ 4 := by linarith
      have h2 : (1 + 2 * (3 * δ')) * (2 * (3 * δ')) * (2 * (3 * δ')) ≤ 144 * δ' ^ 2 := by
        calc (1 + 2 * (3 * δ')) * (2 * (3 * δ')) * (2 * (3 * δ'))
            = (1 + 2 * (3 * δ')) * (36 * δ' ^ 2) := by ring
          _ ≤ 4 * (36 * δ' ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 144 * δ' ^ 2 := by ring
      have h3 : 512 * ρ ^ 2 * (144 * δ' ^ 2) = 4608 * δ ^ 2 := by
        dsimp [δ']; field_simp [hρpos.ne']; ring
      calc 512 * ρ ^ 2 * ((1 + 2 * (3 * δ')) * (2 * (3 * δ')) * (2 * (3 * δ')))
          ≤ 512 * ρ ^ 2 * (144 * δ' ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 4608 * δ ^ 2 := h3
    have hsplit : δ ^ (-2 * η) = δ ^ (-η) * δ ^ (-η) := by
      rw [← Real.rpow_add hδpos]; congr 1; ring
    calc (T_coll.card : ℝ)
        ≤ δ ^ (-η) * (a' * b' * c') * (T.card : ℝ) := hwolff
      _ ≤ δ ^ (-η) * (4608 * δ ^ 2) * (δ ^ (-η) / δ ^ 2) := by
            have h1 : δ ^ (-η) * (a' * b' * c') ≤ δ ^ (-η) * (4608 * δ ^ 2) :=
              mul_le_mul_of_nonneg_left hvol_le (Real.rpow_nonneg hδpos.le _)
            exact mul_le_mul h1 hT_card (Nat.cast_nonneg _) (by positivity)
      _ = 4608 * (δ ^ (-η) * δ ^ (-η)) := by field_simp [hδpos.ne']
      _ = 4608 * δ ^ (-2 * η) := by rw [← hsplit]
  have hTq1_le_Tq'' : (T_q1.card : ℝ) ≤ 4608 * δ ^ (-2 * η) * (T_q''.card : ℝ) := by
    have hcov : T_q1 ⊆ T_q''.biUnion (fun p' => T_q1.filter fun p => close (mapTube p) p') := by
      intro p hp
      obtain ⟨p', hp', hcl⟩ := hTq''_cov (mapTube p) (Finset.mem_image_of_mem mapTube hp)
      exact Finset.mem_biUnion.mpr ⟨p', hp', Finset.mem_filter.mpr ⟨hp, hcl⟩⟩
    have hcard_le : (T_q1.card : ℝ) ≤
        ∑ p' ∈ T_q'', ((T_q1.filter fun p => close (mapTube p) p').card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    calc (T_q1.card : ℝ)
        ≤ ∑ p' ∈ T_q'', ((T_q1.filter fun p => close (mapTube p) p').card : ℝ) := hcard_le
      _ ≤ ∑ _p' ∈ T_q'', (4608 * δ ^ (-2 * η)) := Finset.sum_le_sum fun p' hp' => hcoll_bound p' hp'
      _ = 4608 * δ ^ (-2 * η) * (T_q''.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hTq''_bd : ∀ p' ∈ T_q'', ‖p'.2‖ ≤ 2 := by
    intro p' hp'
    rcases Finset.mem_image.mp (hTq''_sub hp') with ⟨p, hp1, rfl⟩
    exact anisoMapTube_base_le2 hδpos hρpos hρle (hTq_in p (Finset.mem_filter.mp hp1).1)
  have hTq''_sep' : ∀ p₁ ∈ T_q'', ∀ p₂ ∈ T_q'', p₁ ≠ p₂ →
      δ' ≤ dist (p₁.1 : S) (p₂.1 : S) ∨ δ' ≤ dist p₁.2 p₂.2 := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hnot := hTq''_sep p₁ hp₁ p₂ hp₂ hne
    dsimp [close] at hnot
    by_cases h1 : δ' ≤ dist (p₁.1 : S) (p₂.1 : S)
    · exact Or.inl h1
    · right; push Not at h1
      by_contra h2; push Not at h2
      exact hnot ⟨h1, h2⟩
  have hTq''_card : (T_q''.card : ℝ) ≤ δ' ^ (-η₁) / δ' ^ 2 := by
    have hle : (T_q''.card : ℝ) ≤ (T_q.card : ℝ) := by
      have h1 : T_q''.card ≤ (T_q1.image mapTube).card := Finset.card_le_card hTq''_sub
      have h2 : (T_q1.image mapTube).card ≤ T_q1.card := Finset.card_image_le
      have h3 : T_q1.card ≤ T_q.card := Finset.card_le_card (Finset.filter_subset _ _)
      exact_mod_cast h1.trans (h2.trans h3)
    exact hle.trans hCard_num
  have hTq''_wolff : ∀ (U' : S ≃ₗᵢ[ℝ] S) x₀' a b c, 0 < a → 0 < b → 0 < c → ∀ T'' ⊆ T_q'',
      (∀ p' ∈ T'', tb δ' p' ⊆ prism U' x₀' a b c) →
      (T''.card : ℝ) ≤ δ' ^ (-η₁) * (a * b * c) * (T_q''.card : ℝ) := by
    intro U' x₀' a b c ha hb hc T'' hT''_sub hT''_in
    obtain ⟨U'', x₀'', a', b', c', ha', hb', hc', hvol', hpull⟩ :=
      pullback_prism_aniso U q.2 hρpos U' x₀' ha hb hc
    have hex_pre : ∀ p' ∈ T'', ∃ p ∈ T_q1, mapTube p = p' := fun p' hp' =>
      Finset.mem_image.mp (hTq''_sub (hT''_sub hp'))
    let pre (p' : P) : P := if h : p' ∈ T'' then Classical.choose (hex_pre p' h) else q
    let T_pre : Finset P := T''.image pre
    have hpre_card : T_pre.card = T''.card := by
      refine Finset.card_image_of_injOn ?_
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 : mapTube (pre p₁) = p₁ := by
        have hp₁' : p₁ ∈ T'' := Finset.mem_coe.mp hp₁
        dsimp only [pre]; rw [dif_pos hp₁']; exact (Classical.choose_spec (hex_pre p₁ hp₁')).2
      have h2 : mapTube (pre p₂) = p₂ := by
        have hp₂' : p₂ ∈ T'' := Finset.mem_coe.mp hp₂
        dsimp only [pre]; rw [dif_pos hp₂']; exact (Classical.choose_spec (hex_pre p₂ hp₂')).2
      rw [← h1, ← h2, heq]
    have hpre_sub : T_pre ⊆ T := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
      have hp1 : pre p' ∈ T_q1 := by
        simp only [pre, dif_pos hp']; exact (Classical.choose_spec (hex_pre p' hp')).1
      exact hTq_sub (Finset.mem_filter.mp hp1).1
    have hpre_in : ∀ p ∈ T_pre, tb δ p ⊆ prism U'' x₀'' a' b' c' := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
      have hspec : pre p' ∈ T_q1 ∧ mapTube (pre p') = p' := by
        simp only [pre, dif_pos hp']; exact Classical.choose_spec (hex_pre p' hp')
      intro x hx
      apply hpull
      apply hT''_in p' hp'
      rw [← hspec.2]
      exact anisoMapTube_in hU hδpos hρpos hρle (hTq_in (pre p') (Finset.mem_filter.mp hspec.1).1) ⟨x, hx, rfl⟩
    have hwolff := hT_wolff U'' x₀'' a' b' c' ha' hb' hc' T_pre hpre_sub hpre_in
    rw [hpre_card, hvol'] at hwolff
    have hTq''_lb : M_low * (θ_sh / 16) / (4608 * δ ^ (-2 * η)) ≤ (T_q''.card : ℝ) := by
      have h1 : M_low * (θ_sh / 16) ≤ (T_q1.card : ℝ) := by
        have := mul_le_mul_of_nonneg_left hTq_heavy (by positivity : 0 ≤ θ_sh / 16)
        linarith
      have hpos : 0 < 4608 * δ ^ (-2 * η) := by positivity
      rw [div_le_iff₀ hpos]
      linarith
    have hTq''_pos : 0 < (T_q''.card : ℝ) := Nat.cast_pos.mpr hTq''_ne.card_pos
    have hratio : 512 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) ≤ δ' ^ (-η₁) * (T_q''.card : ℝ) := by
      have hstep : 512 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) ≤
          (4608 * δ ^ (-2 * η) * (16 / θ_sh) *
            (512 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) / M_low)) * (T_q''.card : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hTq''_lb
          (by positivity : 0 ≤ 4608 * δ ^ (-2 * η) * (16 / θ_sh) *
            (512 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) / M_low))
        have hcancel : 4608 * δ ^ (-2 * η) * (16 / θ_sh) *
            (512 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) / M_low) *
            (M_low * (θ_sh / 16) / (4608 * δ ^ (-2 * η))) =
            512 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ) := by
          have hpow_ne : δ ^ (-2 * η) ≠ 0 := (Real.rpow_pos_of_pos hδpos _).ne'
          field_simp [hθ_sh.ne', hM_low.ne', hpow_ne]
        linarith
      exact hstep.trans (mul_le_mul_of_nonneg_right hCWA_num hTq''_pos.le)
    calc (T''.card : ℝ)
        ≤ δ ^ (-η) * (512 * ρ ^ 2 * (a * b * c)) * (T.card : ℝ) := hwolff
      _ = (a * b * c) * (512 * δ ^ (-η) * ρ ^ 2 * (T.card : ℝ)) := by ring
      _ ≤ (a * b * c) * (δ' ^ (-η₁) * (T_q''.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = δ' ^ (-η₁) * (a * b * c) * (T_q''.card : ℝ) := by ring
  have hTq''_shade : ∀ p' ∈ T_q'',
      ENNReal.ofReal (δ' ^ η₁ * δ' ^ 2) ≤ volume (tb δ' p' ∩ V') := by
    intro p' hp'
    rcases Finset.mem_image.mp (hTq''_sub hp') with ⟨p, hp1, rfl⟩
    have hpq : p ∈ T_q := (Finset.mem_filter.mp hp1).1
    have hsh : ENNReal.ofReal ((θ_sh / 2) * δ ^ 2) ≤ volume (tb δ p ∩ S_q) :=
      (Finset.mem_filter.mp hp1).2
    have hsub_inter : Φ '' (tb δ p ∩ S_q) ⊆ tb δ' (mapTube p) ∩ V' := by
      rintro _ ⟨x, ⟨hxt, hxs⟩, rfl⟩
      exact ⟨anisoMapTube_in hU hδpos hρpos hρle (hTq_in p hpq) ⟨x, hxt, rfl⟩, ⟨x, hxs, rfl⟩⟩
    calc ENNReal.ofReal (δ' ^ η₁ * δ' ^ 2)
        ≤ ENNReal.ofReal ((θ_sh / 2) * δ ^ 2 / (64 * ρ ^ 2)) := ENNReal.ofReal_le_ofReal hShade_num
      _ = ENNReal.ofReal (1 / (64 * ρ ^ 2)) * ENNReal.ofReal ((θ_sh / 2) * δ ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (1 / (64 * ρ ^ 2)) * volume (tb δ p ∩ S_q) :=
            mul_le_mul' le_rfl hsh
      _ = volume (Φ '' (tb δ p ∩ S_q)) := (volume_aniso_image U q.2 hρpos _).symm
      _ ≤ volume (tb δ' (mapTube p) ∩ V') := measure_mono hsub_inter
  have hTq''_fs : ∀ j ∈ Finset.Ioo 0 m₁, ∃ Q : Finset P,
      (Q.card : ℝ) ≤ δ' ^ (-σ₁) / (δ' ^ ((j : ℝ) / m₁)) ^ 2 ∧
      ∀ p' ∈ T_q'', ∃ u' ∈ Q, tb δ' p' ⊆ tb (δ' ^ ((j : ℝ) / m₁)) u' := by
    intro j hj
    obtain ⟨r_j, U_j, _hrj_pos, hrj_le, hrad_le, hUj_card, hUj_cov⟩ := hsub_scales j hj
    refine ⟨U_j.image mapTube, ?_, ?_⟩
    · have hle : ((U_j.image mapTube).card : ℝ) ≤ (U_j.card : ℝ) := by
        exact_mod_cast Finset.card_image_le
      exact hle.trans hUj_card
    · intro p' hp'
      rcases Finset.mem_image.mp (hTq''_sub hp') with ⟨p, hp1, rfl⟩
      have hpq : p ∈ T_q := (Finset.mem_filter.mp hp1).1
      obtain ⟨u, hu, hpu⟩ := hUj_cov p hpq
      refine ⟨mapTube u, Finset.mem_image_of_mem mapTube hu, ?_⟩
      have hsub_t := anisoMapTube_subscale hU hδpos hρpos hρle hrj_le (hTq_in p hpq) hpu
      intro x hx
      rcases hsub_t hx with ⟨t, ht, hdist⟩
      exact ⟨t, ht, hdist.trans hrad_le⟩
  have hvolV' : ENNReal.ofReal (C₁ * δ' ^ ε') ≤ volume V' :=
    habove_inst T_q'' V' hΦ_meas hTq''_ne hTq''_bd hTq''_sep' hTq''_card hTq''_wolff
      hTq''_shade hTq''_fs
  rw [show volume V' = ENNReal.ofReal (1 / (64 * ρ ^ 2)) * volume S_q from
    volume_aniso_image U q.2 hρpos S_q] at hvolV'
  have hmul : ENNReal.ofReal (64 * ρ ^ 2) * ENNReal.ofReal (C₁ * δ' ^ ε') ≤
      ENNReal.ofReal (64 * ρ ^ 2) * (ENNReal.ofReal (1 / (64 * ρ ^ 2)) * volume S_q) :=
    mul_le_mul' le_rfl hvolV'
  have hlhs : ENNReal.ofReal (C₁ * 64 * ρ ^ 2 * (δ / (4 * ρ)) ^ ε') =
      ENNReal.ofReal (64 * ρ ^ 2) * ENNReal.ofReal (C₁ * δ' ^ ε') := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp [δ']; ring
  have hrhs : ENNReal.ofReal (64 * ρ ^ 2) * (ENNReal.ofReal (1 / (64 * ρ ^ 2)) * volume S_q) =
      volume S_q := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hcancel : 64 * ρ ^ 2 * (1 / (64 * ρ ^ 2)) = 1 := by field_simp [hρpos.ne']
    rw [hcancel, ENNReal.ofReal_one, one_mul]
  rw [hlhs, ← hrhs]
  exact hmul

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
  open OMA.S_mo_379489 OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1 in
  intro δ ρ η η₁ σ₁ ε' C₁ M_low θ_sh m₁ hδpos hρpos hρle hδ'le1
    hηpos hη₁pos hσ₁pos hC₁pos hM_low hθ_sh habove T V q T_q S_q
    hnc hSq_meas hTq_sub hTq_in hTq_heavy hSq_mass hsub_scales
    hCWA_num hCard_exp hShade_num
  have hT_card : (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2 := hnc.2.2.2.2.1
  have hT_wolff : ∀ (U : S ≃ₗᵢ[ℝ] S) x₀ a b c, 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
      (∀ p ∈ T', tb δ p ⊆ prism U x₀ a b c) →
      (T'.card : ℝ) ≤ δ ^ (-η) * (a * b * c) * T.card := hnc.2.2.2.2.2.1
  have hCard_num : (T_q.card : ℝ) ≤ (δ / (4 * ρ)) ^ (-η₁) / (δ / (4 * ρ)) ^ 2 := by
    obtain ⟨U, x₀, hsub_p⟩ := tb_subset_prism (show 0 < ρ / 4 by positivity) q
    have hvol_le : (1 + 2 * (ρ / 4)) * (2 * (ρ / 4)) * (2 * (ρ / 4)) ≤ ρ ^ 2 := by nlinarith
    have hw := hT_wolff U x₀ (1 + 2 * (ρ / 4)) (2 * (ρ / 4)) (2 * (ρ / 4))
      (by positivity) (by positivity) (by positivity) T_q hTq_sub
      (fun p hp => (hTq_in p hp).trans hsub_p)
    have hpow2 : δ ^ (-η) * δ ^ (-η) = δ ^ (-2 * η) := by
      rw [← Real.rpow_add hδpos]; congr 1; ring
    have h1 : (T_q.card : ℝ) ≤ δ ^ (-2 * η) * ρ ^ 2 / δ ^ 2 := by
      calc (T_q.card : ℝ)
          ≤ δ ^ (-η) * ((1 + 2 * (ρ / 4)) * (2 * (ρ / 4)) * (2 * (ρ / 4))) * (T.card : ℝ) := hw
        _ ≤ δ ^ (-η) * ρ ^ 2 * (δ ^ (-η) / δ ^ 2) := by
              have h1a : δ ^ (-η) * ((1 + 2 * (ρ / 4)) * (2 * (ρ / 4)) * (2 * (ρ / 4))) ≤
                  δ ^ (-η) * ρ ^ 2 := mul_le_mul_of_nonneg_left hvol_le (Real.rpow_nonneg hδpos.le _)
              have h1b : 0 ≤ δ ^ (-η) * ((1 + 2 * (ρ / 4)) * (2 * (ρ / 4)) * (2 * (ρ / 4))) := by positivity
              exact mul_le_mul h1a hT_card (Nat.cast_nonneg _) (by positivity)
        _ = (δ ^ (-η) * δ ^ (-η)) * ρ ^ 2 / δ ^ 2 := by ring
        _ = δ ^ (-2 * η) * ρ ^ 2 / δ ^ 2 := by rw [hpow2]
    have h2 : δ ^ (-2 * η) * ρ ^ 2 / δ ^ 2 ≤ δ ^ (-2 * η) / (δ / (4 * ρ)) ^ 2 := by
      have heq : δ ^ (-2 * η) / (δ / (4 * ρ)) ^ 2 = 16 * (δ ^ (-2 * η) * ρ ^ 2 / δ ^ 2) := by
        field_simp [hδpos.ne', hρpos.ne']; ring
      rw [heq]; have : 0 ≤ δ ^ (-2 * η) * ρ ^ 2 / δ ^ 2 := by positivity
      linarith
    exact h1.trans (h2.trans (div_le_div_of_nonneg_right hCard_exp (sq_nonneg _)))
  exact local_volume_bound
    hδpos hρpos hρle hδ'le1 hδ'le1 hηpos hη₁pos hσ₁pos hC₁pos hM_low hθ_sh
    (fun T' V' hV hne hbd hsep hcard hwolff hshade hfs =>
      habove T' V' ⟨hV, hne, hbd, hsep, hcard, hwolff, hshade⟩ hfs)
    T q T_q S_q hSq_meas hTq_sub hTq_in hT_card hT_wolff hTq_heavy hSq_mass
    hsub_scales hCWA_num hCard_num hShade_num

