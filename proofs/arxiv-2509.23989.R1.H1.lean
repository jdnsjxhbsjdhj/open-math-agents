-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2509_23989_R1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
Complete self-contained proof of hypothesis `H1` of reduction `R1` for
arxiv-2509.23989 (The three-dimensional Schiffer conjecture):
no axis-aligned or rotated 3D rectangular parallelepiped
`Ω = (fun y => x₀ + A.mulVec y) '' Π i, (-L i, L i)` (with `Aᵀ A = 1` and
`L i > 0`) admits a Schiffer eigenfunction.

Proof outline:
1. Apply `OMA.R_arxiv_2509_23989_R1.schiffer_sphere_fourier_zero` to obtain
   `μ > 0` such that `∫_Ω cos(ξ · x) = 0` and `∫_Ω sin(ξ · x) = 0` for all
   `ξ ∈ ℝ³` with `∑ i, ξ i ^ 2 = μ`.
2. Using the measure-preserving orthogonal affine change of variables
   `x = x₀ + A y` (since `Aᵀ A = 1` implies `|det A| = 1`) and oddness of
   `y ↦ sin(η · y)` on the symmetric box `B = Π i, (-L i, L i)`, deduce that
   `∫_B cos(η · y) = 0` for every `η ∈ ℝ³` with `∑ i, η i ^ 2 = μ`.
3. Select `η = ![η₀, η₁, 0]` with `η₀ > 0`, `η₁ > 0`, `η₀² + η₁² = μ`, and
   `sin(η₀ L 0) ≠ 0`, `sin(η₁ L 1) ≠ 0`, using that the set of bad `η₀` in
   the infinite interval `(0, √μ)` is finite.
4. Evaluate `∫_B cos(η₀ y 0 + η₁ y 1)` via Fubini's theorem on `B` and the
   fundamental theorem of calculus:
     `∫_B cos(η₀ y 0 + η₁ y 1) = (2 sin(η₀ L 0) / η₀) * (2 sin(η₁ L 1) / η₁) * (2 L 2) ≠ 0`,
   contradicting step 2.
-/

namespace OMA.Proof_arxiv_2509_23989_R1_H1

open MeasureTheory

private lemma orthogonal_det_abs_eq_one {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.transpose * A = 1) :
    |A.det| = 1 := by
  have hsq : A.det ^ 2 = 1 := by
    calc A.det ^ 2 = A.det * A.det := sq A.det
      _ = A.transpose.det * A.det := by rw [Matrix.det_transpose]
      _ = (A.transpose * A).det := (Matrix.det_mul A.transpose A).symm
      _ = (1 : Matrix (Fin 3) (Fin 3) ℝ).det := by rw [hA]
      _ = 1 := Matrix.det_one
  rcases sq_eq_one_iff.mp hsq with h1 | h2
  · simp [h1]
  · simp [h2]

private lemma orthogonal_mul_transpose {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.transpose * A = 1) :
    A * A.transpose = 1 := by
  have hdet_abs := orthogonal_det_abs_eq_one hA
  have hdet_ne : A.det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdet_abs
    norm_num at hdet_abs
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet_ne
  have hinv : A.transpose = A⁻¹ := by
    calc A.transpose = A.transpose * (A * A⁻¹) := by
          rw [Matrix.mul_nonsing_inv A hunit, Matrix.mul_one]
      _ = (A.transpose * A) * A⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = A⁻¹ := by rw [hA, Matrix.one_mul]
  rw [hinv, Matrix.mul_nonsing_inv A hunit]

private lemma orthogonal_dot_invariant {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.transpose * A = 1) (η y : OMA.S_arxiv_2509_23989.Point) :
    (∑ i : Fin 3, (A.mulVec η) i * (A.mulVec y) i) = ∑ i : Fin 3, η i * y i := by
  change dotProduct (A.mulVec η) (A.mulVec y) = dotProduct η y
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hA,
    Matrix.one_mulVec]

private lemma orthogonal_affine_measurePreserving_and_embedding
    (x₀ : OMA.S_arxiv_2509_23989.Point) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.transpose * A = 1) :
    MeasurePreserving (fun y : OMA.S_arxiv_2509_23989.Point => x₀ + A.mulVec y) volume volume ∧
    MeasurableEmbedding (fun y : OMA.S_arxiv_2509_23989.Point => x₀ + A.mulVec y) := by
  have hA_right : A * A.transpose = 1 := orthogonal_mul_transpose hA
  have hdet_abs : |A.det| = 1 := orthogonal_det_abs_eq_one hA
  let eA : OMA.S_arxiv_2509_23989.Point ≃ₗ[ℝ] OMA.S_arxiv_2509_23989.Point :=
    LinearEquiv.ofLinearMap (Matrix.toLin' A) (Matrix.toLin' A.transpose)
      (by rw [← Matrix.toLin'_mul, hA_right, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hA, Matrix.toLin'_one])
  let hhomeo : Homeomorph OMA.S_arxiv_2509_23989.Point OMA.S_arxiv_2509_23989.Point :=
    eA.toContinuousLinearEquiv.toHomeomorph
  have hhomeo_coe : (hhomeo : OMA.S_arxiv_2509_23989.Point → OMA.S_arxiv_2509_23989.Point) =
      fun y => A.mulVec y := by
    ext y i
    simp [hhomeo, eA, Matrix.toLin'_apply]
  have hmeq_coe :
      (hhomeo.toMeasurableEquiv : OMA.S_arxiv_2509_23989.Point → OMA.S_arxiv_2509_23989.Point) =
      fun y => A.mulVec y := hhomeo_coe
  have hmeas_A : Measurable (fun y : OMA.S_arxiv_2509_23989.Point => A.mulVec y) := by
    rw [← hhomeo_coe]
    exact hhomeo.continuous.measurable
  have hemb_A : MeasurableEmbedding (fun y : OMA.S_arxiv_2509_23989.Point => A.mulVec y) := by
    rw [← hmeq_coe]
    exact hhomeo.toMeasurableEquiv.measurableEmbedding
  have hmp_A : MeasurePreserving (fun y : OMA.S_arxiv_2509_23989.Point => A.mulVec y)
      volume volume := by
    refine ⟨hmeas_A, ?_⟩
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hmeas_A hs]
    have hpre : (fun y : OMA.S_arxiv_2509_23989.Point => A.mulVec y) ⁻¹' s =
        (Matrix.toLin' A.transpose) '' s := by
      ext y
      constructor
      · intro hy
        refine ⟨A.mulVec y, hy, ?_⟩
        simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hA]
      · rintro ⟨z, hz, rfl⟩
        simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hA_right] using hz
    rw [hpre, Measure.addHaar_image_linearMap volume (Matrix.toLin' A.transpose) s,
      LinearMap.det_toLin', Matrix.det_transpose, hdet_abs, ENNReal.ofReal_one, one_mul]
  have hmp_add : MeasurePreserving (fun y : OMA.S_arxiv_2509_23989.Point => x₀ + y)
      volume volume :=
    measurePreserving_add_left volume x₀
  have hemb_add : MeasurableEmbedding (fun y : OMA.S_arxiv_2509_23989.Point => x₀ + y) :=
    (Homeomorph.addLeft x₀).toMeasurableEquiv.measurableEmbedding
  exact ⟨hmp_add.comp hmp_A, hemb_add.comp hemb_A⟩

private lemma box_sin_integral_eq_zero (L : Fin 3 → ℝ) (η : OMA.S_arxiv_2509_23989.Point) :
    (∫ y in Set.pi Set.univ (fun i : Fin 3 => Set.Ioo (-(L i)) (L i)),
      Real.sin (∑ i : Fin 3, η i * y i)) = 0 := by
  let B : Set OMA.S_arxiv_2509_23989.Point :=
    Set.pi Set.univ (fun i : Fin 3 => Set.Ioo (-(L i)) (L i))
  have hneg_img : (fun y : OMA.S_arxiv_2509_23989.Point => -y) '' B = B := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩ i _
      have hi := hz i (Set.mem_univ i)
      exact ⟨by simp; linarith [hi.2], by simp; linarith [hi.1]⟩
    · intro hy
      refine ⟨-y, fun i _ => ?_, neg_neg y⟩
      have hi := hy i (Set.mem_univ i)
      exact ⟨by simp; linarith [hi.2], by simp; linarith [hi.1]⟩
  obtain ⟨hmp_neg0, hemb_neg0⟩ :=
    orthogonal_affine_measurePreserving_and_embedding 0
      (A := -(1 : Matrix (Fin 3) (Fin 3) ℝ)) (by simp)
  have hneg_eq : (fun y : OMA.S_arxiv_2509_23989.Point =>
      (0 : OMA.S_arxiv_2509_23989.Point) + (-(1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec y) =
      fun y => -y := by
    ext y i
    simp [Matrix.neg_mulVec]
  have hmp_neg : MeasurePreserving (fun y : OMA.S_arxiv_2509_23989.Point => -y) volume volume := by
    rwa [hneg_eq] at hmp_neg0
  have hemb_neg : MeasurableEmbedding (fun y : OMA.S_arxiv_2509_23989.Point => -y) := by
    rwa [hneg_eq] at hemb_neg0
  have hstep : (∫ y in B, Real.sin (∑ i : Fin 3, η i * y i)) =
      -(∫ y in B, Real.sin (∑ i : Fin 3, η i * y i)) := by
    calc (∫ y in B, Real.sin (∑ i : Fin 3, η i * y i))
        = ∫ y in (fun y : OMA.S_arxiv_2509_23989.Point => -y) '' B,
            Real.sin (∑ i : Fin 3, η i * y i) := by rw [hneg_img]
      _ = ∫ y in B, Real.sin (∑ i : Fin 3, η i * (-y) i) :=
            hmp_neg.setIntegral_image_emb hemb_neg _ B
      _ = ∫ y in B, -(Real.sin (∑ i : Fin 3, η i * y i)) := by
            congr 1; ext y
            have hsum : (∑ i : Fin 3, η i * (-y) i) = -(∑ i : Fin 3, η i * y i) := by
              rw [← Finset.sum_neg_distrib]
              congr 1; ext i; simp [mul_neg]
            rw [hsum, Real.sin_neg]
      _ = -(∫ y in B, Real.sin (∑ i : Fin 3, η i * y i)) := integral_neg _
  linarith

private lemma box_cos_integral_eq_zero
    {Ω : Set OMA.S_arxiv_2509_23989.Point}
    {x₀ : OMA.S_arxiv_2509_23989.Point} {A : Matrix (Fin 3) (Fin 3) ℝ} {L : Fin 3 → ℝ}
    (hA : A.transpose * A = 1)
    (hΩ_eq : Ω = (fun y => x₀ + A.mulVec y) ''
      Set.pi Set.univ (fun i : Fin 3 => Set.Ioo (-(L i)) (L i)))
    {μ : ℝ}
    (hzero : ∀ ξ : OMA.S_arxiv_2509_23989.Point, (∑ i : Fin 3, ξ i ^ 2) = μ →
      (∫ x in Ω, Real.cos (∑ i : Fin 3, ξ i * x i)) = 0 ∧
      (∫ x in Ω, Real.sin (∑ i : Fin 3, ξ i * x i)) = 0)
    (η : OMA.S_arxiv_2509_23989.Point) (hη : (∑ i : Fin 3, η i ^ 2) = μ) :
    (∫ y in Set.pi Set.univ (fun i : Fin 3 => Set.Ioo (-(L i)) (L i)),
      Real.cos (∑ i : Fin 3, η i * y i)) = 0 := by
  let B : Set OMA.S_arxiv_2509_23989.Point :=
    Set.pi Set.univ (fun i : Fin 3 => Set.Ioo (-(L i)) (L i))
  let ξ : OMA.S_arxiv_2509_23989.Point := A.mulVec η
  have hξ : (∑ i : Fin 3, ξ i ^ 2) = μ := by
    have hsq : (∑ i : Fin 3, ξ i ^ 2) = ∑ i : Fin 3, η i ^ 2 := by
      simpa only [sq] using orthogonal_dot_invariant hA η η
    rw [hsq, hη]
  obtain ⟨hmp, hemb⟩ := orthogonal_affine_measurePreserving_and_embedding x₀ hA
  have hξ_zero := hzero ξ hξ
  have hdot : ∀ y : OMA.S_arxiv_2509_23989.Point,
      (∑ i : Fin 3, ξ i * (x₀ + A.mulVec y) i) =
        (∑ i : Fin 3, ξ i * x₀ i) + (∑ i : Fin 3, η i * y i) := by
    intro y
    calc (∑ i : Fin 3, ξ i * (x₀ + A.mulVec y) i)
        = (∑ i : Fin 3, ξ i * x₀ i) + (∑ i : Fin 3, ξ i * (A.mulVec y) i) := by
          rw [← Finset.sum_add_distrib]
          congr 1; ext i; simp [mul_add]
      _ = (∑ i : Fin 3, ξ i * x₀ i) + (∑ i : Fin 3, η i * y i) := by
          rw [orthogonal_dot_invariant hA η y]
  have hB_bdd : Bornology.IsBounded B := by
    have hK : IsCompact (Set.pi Set.univ (fun i : Fin 3 => Set.Icc (-(L i)) (L i))) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    exact hK.isBounded.subset fun y hy i hi =>
      ⟨(hy i hi).1.le, (hy i hi).2.le⟩
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hB_bdd.measure_lt_top⟩
  have hcont_dot : Continuous (fun y : OMA.S_arxiv_2509_23989.Point => ∑ i : Fin 3, η i * y i) :=
    continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (continuous_apply i)
  have hint_cos : Integrable (fun y : OMA.S_arxiv_2509_23989.Point =>
      Real.cos (∑ i : Fin 3, η i * y i)) (volume.restrict B) :=
    Integrable.of_bound (Real.continuous_cos.comp hcont_dot).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hint_sin : Integrable (fun y : OMA.S_arxiv_2509_23989.Point =>
      Real.sin (∑ i : Fin 3, η i * y i)) (volume.restrict B) :=
    Integrable.of_bound (Real.continuous_sin.comp hcont_dot).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  set α : ℝ := ∑ i : Fin 3, ξ i * x₀ i
  set C : ℝ := ∫ y in B, Real.cos (∑ i : Fin 3, η i * y i)
  have hS : (∫ y in B, Real.sin (∑ i : Fin 3, η i * y i)) = 0 := box_sin_integral_eq_zero L η
  have hcos_eq : Real.cos α * C = 0 := by
    have h1 := hξ_zero.1
    rw [hΩ_eq, hmp.setIntegral_image_emb hemb] at h1
    simp_rw [hdot, Real.cos_add] at h1
    rw [integral_sub (hint_cos.const_mul _) (hint_sin.const_mul _),
      integral_const_mul, integral_const_mul, hS, mul_zero, sub_zero] at h1
    exact h1
  have hsin_eq : Real.sin α * C = 0 := by
    have h2 := hξ_zero.2
    rw [hΩ_eq, hmp.setIntegral_image_emb hemb] at h2
    simp_rw [hdot, Real.sin_add] at h2
    rw [integral_add (hint_cos.const_mul _) (hint_sin.const_mul _),
      integral_const_mul, integral_const_mul, hS, mul_zero, add_zero] at h2
    exact h2
  have hsq : (Real.cos α ^ 2 + Real.sin α ^ 2) * C = 0 := by
    calc (Real.cos α ^ 2 + Real.sin α ^ 2) * C
        = Real.cos α * (Real.cos α * C) + Real.sin α * (Real.sin α * C) := by ring
      _ = 0 := by rw [hcos_eq, hsin_eq]; ring
  rw [Real.cos_sq_add_sin_sq, one_mul] at hsq
  exact hsq

private lemma exists_good_freq {μ L0 L1 : ℝ} (hμ : 0 < μ) (hL0 : 0 < L0) (hL1 : 0 < L1) :
    ∃ η₀ η₁ : ℝ, 0 < η₀ ∧ 0 < η₁ ∧ η₀ ^ 2 + η₁ ^ 2 = μ ∧
      Real.sin (η₀ * L0) ≠ 0 ∧ Real.sin (η₁ * L1) ≠ 0 := by
  let I : Set ℝ := Set.Ioo 0 (Real.sqrt μ)
  have hsqrt_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hI_inf : I.Infinite := Set.Ioo_infinite hsqrt_pos
  let S₀ : Set ℝ := { t ∈ I | Real.sin (t * L0) = 0 }
  let S₁ : Set ℝ := { t ∈ I | Real.sin (Real.sqrt (μ - t ^ 2) * L1) = 0 }
  have hS₀_fin : S₀.Finite := by
    let N0 : ℤ := ⌈Real.sqrt μ * L0 / Real.pi⌉
    have hsub : S₀ ⊆ (fun k : ℤ => (k : ℝ) * Real.pi / L0) '' (Finset.Icc (0 : ℤ) N0 : Set ℤ) := by
      intro t ⟨htI, hsin⟩
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
      have hk_pos : (0 : ℝ) < (k : ℝ) * Real.pi := by
        rw [hk]
        exact mul_pos htI.1 hL0
      have hk_lt : (k : ℝ) * Real.pi < Real.sqrt μ * L0 := by
        rw [hk]
        exact mul_lt_mul_of_pos_right htI.2 hL0
      have hk_ge : (0 : ℤ) ≤ k := by
        have hk_r : (0 : ℝ) < (k : ℝ) := by
          by_contra hle
          push Not at hle
          have : (k : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle Real.pi_pos.le
          linarith
        exact_mod_cast hk_r.le
      have hk_le : k ≤ N0 := by
        have hdiv : (k : ℝ) ≤ Real.sqrt μ * L0 / Real.pi := by
          rw [le_div_iff₀ Real.pi_pos]
          exact hk_lt.le
        exact (Int.cast_le (R := ℝ)).mp (hdiv.trans (Int.le_ceil _))
      refine ⟨k, ?_, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hk_ge, hk_le⟩)
      · dsimp only
        rw [hk]
        field_simp
    exact ((Finset.finite_toSet _).image _).subset hsub
  have hS₁_fin : S₁.Finite := by
    let N1 : ℤ := ⌈Real.sqrt μ * L1 / Real.pi⌉
    have hsub : S₁ ⊆
        (fun k : ℤ => Real.sqrt (μ - ((k : ℝ) * Real.pi / L1) ^ 2)) ''
          (Finset.Icc (0 : ℤ) N1 : Set ℤ) := by
      intro t ⟨htI, hsin⟩
      have ht_sq_lt : t ^ 2 < μ := by
        have h := mul_lt_mul'' htI.2 htI.2 htI.1.le htI.1.le
        simpa [sq, Real.mul_self_sqrt hμ.le] using h
      have hrem_pos : 0 < μ - t ^ 2 := sub_pos.mpr ht_sq_lt
      have hrem_lt : Real.sqrt (μ - t ^ 2) < Real.sqrt μ :=
        Real.sqrt_lt_sqrt hrem_pos.le (by nlinarith [htI.1])
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
      have hk_pos : (0 : ℝ) < (k : ℝ) * Real.pi := by
        rw [hk]
        exact mul_pos (Real.sqrt_pos.mpr hrem_pos) hL1
      have hk_lt : (k : ℝ) * Real.pi < Real.sqrt μ * L1 := by
        rw [hk]
        exact mul_lt_mul_of_pos_right hrem_lt hL1
      have hk_ge : (0 : ℤ) ≤ k := by
        have hk_r : (0 : ℝ) < (k : ℝ) := by
          by_contra hle
          push Not at hle
          have : (k : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle Real.pi_pos.le
          linarith
        exact_mod_cast hk_r.le
      have hk_le : k ≤ N1 := by
        have hdiv : (k : ℝ) ≤ Real.sqrt μ * L1 / Real.pi := by
          rw [le_div_iff₀ Real.pi_pos]
          exact hk_lt.le
        exact (Int.cast_le (R := ℝ)).mp (hdiv.trans (Int.le_ceil _))
      refine ⟨k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hk_ge, hk_le⟩), ?_⟩
      dsimp only
      have hdiv_eq : (k : ℝ) * Real.pi / L1 = Real.sqrt (μ - t ^ 2) := by
        rw [hk]
        field_simp
      rw [hdiv_eq, Real.sq_sqrt hrem_pos.le]
      have hsub_eq : μ - (μ - t ^ 2) = t ^ 2 := by ring
      rw [hsub_eq, Real.sqrt_sq htI.1.le]
    exact ((Finset.finite_toSet _).image _).subset hsub
  obtain ⟨η₀, hη₀_I, hη₀_not⟩ := (hI_inf.sdiff (hS₀_fin.union hS₁_fin)).nonempty
  have hη₀_sq_lt : η₀ ^ 2 < μ := by
    have h := mul_lt_mul'' hη₀_I.2 hη₀_I.2 hη₀_I.1.le hη₀_I.1.le
    simpa [sq, Real.mul_self_sqrt hμ.le] using h
  have hrem_pos : 0 < μ - η₀ ^ 2 := sub_pos.mpr hη₀_sq_lt
  refine ⟨η₀, Real.sqrt (μ - η₀ ^ 2), hη₀_I.1, Real.sqrt_pos.mpr hrem_pos, ?_, ?_, ?_⟩
  · rw [Real.sq_sqrt hrem_pos.le]
    ring
  · intro h0
    exact hη₀_not (Or.inl ⟨hη₀_I, h0⟩)
  · intro h1
    exact hη₀_not (Or.inr ⟨hη₀_I, h1⟩)

private lemma integral_Ioo_cos {L c : ℝ} (hL : 0 < L) (hc : c ≠ 0) :
    (∫ t in Set.Ioo (-L) L, Real.cos (c * t)) = 2 * Real.sin (c * L) / c := by
  have hrest : volume.restrict (Set.Ioo (-L) L) = volume.restrict (Set.Ioc (-L) L) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [hrest, ← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
  have hderiv : ∀ t ∈ Set.uIcc (-L) L,
      HasDerivAt (fun s : ℝ => Real.sin (c * s) / c) (Real.cos (c * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have h2 : HasDerivAt (fun s : ℝ => Real.sin (c * s)) (Real.cos (c * t) * c) t :=
      (Real.hasDerivAt_sin (c * t)).comp t h1
    have h3 := h2.div_const c
    simpa [mul_div_cancel_right₀ _ hc] using h3
  have hcont : Continuous (fun t : ℝ => Real.cos (c * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-L) L)]
  have hneg : Real.sin (c * (-L)) = -Real.sin (c * L) := by
    rw [mul_neg, Real.sin_neg]
  rw [hneg]
  ring

private lemma integral_Ioo_sin {L c : ℝ} (hL : 0 < L) (hc : c ≠ 0) :
    (∫ t in Set.Ioo (-L) L, Real.sin (c * t)) = 0 := by
  have hrest : volume.restrict (Set.Ioo (-L) L) = volume.restrict (Set.Ioc (-L) L) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [hrest, ← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
  have hderiv : ∀ t ∈ Set.uIcc (-L) L,
      HasDerivAt (fun s : ℝ => -Real.cos (c * s) / c) (Real.sin (c * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have h2 : HasDerivAt (fun s : ℝ => Real.cos (c * s)) (-Real.sin (c * t) * c) t :=
      (Real.hasDerivAt_cos (c * t)).comp t h1
    have h3 : HasDerivAt (fun s : ℝ => -Real.cos (c * s)) (Real.sin (c * t) * c) t := by
      simpa using h2.fun_neg
    have h4 := h3.div_const c
    simpa [mul_div_cancel_right₀ _ hc] using h4
  have hcont : Continuous (fun t : ℝ => Real.sin (c * t)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-L) L)]
  have hneg : Real.cos (c * (-L)) = Real.cos (c * L) := by
    rw [mul_neg, Real.cos_neg]
  rw [hneg]
  ring

private lemma setIntegral_box_three (L : Fin 3 → ℝ)
    (f : OMA.S_arxiv_2509_23989.Point → ℝ) (hf : Continuous f) :
    (∫ y in Set.pi Set.univ (fun i : Fin 3 => Set.Ioo (-(L i)) (L i)), f y) =
      ∫ a in Set.Ioo (-(L 0)) (L 0),
        ∫ b in Set.Ioo (-(L 1)) (L 1),
          ∫ c in Set.Ioo (-(L 2)) (L 2), f ![a, b, c] := by
  let e1 : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  let e2 : ℝ × (ℝ × (Fin 1 → ℝ)) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm
  let e3 : ℝ × (ℝ × ℝ) ≃ᵐ ℝ × (ℝ × (Fin 1 → ℝ)) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.funUnique (Fin 1) ℝ).symm)
  let e : ℝ × (ℝ × ℝ) ≃ᵐ (Fin 3 → ℝ) := (e3.trans e2).trans e1
  have he_apply : ∀ a b c : ℝ, e (a, (b, c)) = ![a, b, c] := by
    intro a b c
    ext i
    fin_cases i <;> rfl
  have hmp1 : MeasurePreserving e1 volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have hmp2 : MeasurePreserving e2 volume volume := by
    rw [Measure.volume_eq_prod ℝ (ℝ × (Fin 1 → ℝ)), Measure.volume_eq_prod ℝ (Fin 2 → ℝ)]
    exact (MeasurePreserving.id volume).prod
      (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm
  have hmp3 : MeasurePreserving e3 volume volume := by
    rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod ℝ (ℝ × (Fin 1 → ℝ))]
    refine (MeasurePreserving.id volume).prod ?_
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.volume_eq_prod ℝ (Fin 1 → ℝ)]
    exact (MeasurePreserving.id volume).prod (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hmp_e : MeasurePreserving e volume volume := hmp1.comp (hmp2.comp hmp3)
  let I0 : Set ℝ := Set.Ioo (-(L 0)) (L 0)
  let I1 : Set ℝ := Set.Ioo (-(L 1)) (L 1)
  let I2 : Set ℝ := Set.Ioo (-(L 2)) (L 2)
  have himg : e '' (I0 ×ˢ (I1 ×ˢ I2)) =
      Set.pi Set.univ (fun i : Fin 3 => Set.Ioo (-(L i)) (L i)) := by
    ext y
    constructor
    · rintro ⟨⟨a, b, c⟩, ⟨ha, hb, hc⟩, rfl⟩ i _
      rw [he_apply]
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
    · intro hy
      refine ⟨(y 0, (y 1, y 2)),
        ⟨hy 0 (Set.mem_univ 0), hy 1 (Set.mem_univ 1), hy 2 (Set.mem_univ 2)⟩, ?_⟩
      rw [he_apply]
      ext i
      fin_cases i <;> rfl
  have hstep1 :
      (∫ y in Set.pi Set.univ (fun i : Fin 3 => Set.Ioo (-(L i)) (L i)), f y) =
      ∫ p in I0 ×ˢ (I1 ×ˢ I2), f (e p) := by
    rw [← himg]
    exact hmp_e.setIntegral_image_emb e.measurableEmbedding f (I0 ×ˢ (I1 ×ˢ I2))
  rw [hstep1]
  have he_cont : Continuous (fun p : ℝ × (ℝ × ℝ) => e p) := by
    have hfun : (fun p : ℝ × (ℝ × ℝ) => e p) = fun p => ![p.1, p.2.1, p.2.2] := by
      ext ⟨a, b, c⟩ i
      rw [he_apply]
    rw [hfun]
    exact continuous_pi fun i => by
      fin_cases i
      · exact continuous_fst
      · exact continuous_fst.comp continuous_snd
      · exact continuous_snd.comp continuous_snd
  have hK_prod : IsCompact (Set.Icc (-(L 0)) (L 0) ×ˢ
      (Set.Icc (-(L 1)) (L 1) ×ˢ Set.Icc (-(L 2)) (L 2))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hint_all : IntegrableOn (fun p : ℝ × (ℝ × ℝ) => f (e p))
      (I0 ×ˢ (I1 ×ˢ I2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hf.comp he_cont).continuousOn.integrableOn_compact hK_prod |>.mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), setIntegral_prod _ hint_all]
  refine setIntegral_congr_fun measurableSet_Ioo fun a _ => ?_
  have hint_bc : IntegrableOn (fun q : ℝ × ℝ => f (e (a, q)))
      (I1 ×ˢ I2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hcont_bc : Continuous (fun q : ℝ × ℝ => f (e (a, q))) :=
      (hf.comp he_cont).comp (continuous_const.prodMk continuous_id)
    exact (hcont_bc.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod _ hint_bc]
  refine setIntegral_congr_fun measurableSet_Ioo fun b _ => ?_
  refine setIntegral_congr_fun measurableSet_Ioo fun c _ => ?_
  rw [he_apply]

private lemma integral_box_cos_two_vars {L : Fin 3 → ℝ} (hL : ∀ i, 0 < L i)
    {η₀ η₁ : ℝ} (hη₀ : η₀ ≠ 0) (hη₁ : η₁ ≠ 0) :
    (∫ y in Set.pi Set.univ (fun i : Fin 3 => Set.Ioo (-(L i)) (L i)),
      Real.cos (η₀ * y 0 + η₁ * y 1)) =
      (2 * Real.sin (η₀ * L 0) / η₀) * (2 * Real.sin (η₁ * L 1) / η₁) * (2 * L 2) := by
  have hcont : Continuous (fun y : OMA.S_arxiv_2509_23989.Point =>
      Real.cos (η₀ * y 0 + η₁ * y 1)) :=
    Real.continuous_cos.comp
      ((continuous_const.mul (continuous_apply 0)).add
        (continuous_const.mul (continuous_apply 1)))
  rw [setIntegral_box_three L _ hcont]
  have hinner_c : ∀ a b : ℝ,
      (∫ _c in Set.Ioo (-(L 2)) (L 2), Real.cos (η₀ * a + η₁ * b)) =
        (2 * L 2) * Real.cos (η₀ * a + η₁ * b) := by
    intro a b
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, smul_eq_mul]
    have hlen : L 2 - -(L 2) = 2 * L 2 := by ring
    rw [hlen, ENNReal.toReal_ofReal (by linarith [hL 2])]
  have hinner_b : ∀ a : ℝ,
      (∫ b in Set.Ioo (-(L 1)) (L 1),
        ∫ _c in Set.Ioo (-(L 2)) (L 2), Real.cos (η₀ * a + η₁ * b)) =
      (2 * L 2) * (2 * Real.sin (η₁ * L 1) / η₁) * Real.cos (η₀ * a) := by
    intro a
    simp_rw [hinner_c]
    rw [integral_const_mul]
    have hexpand : ∀ b : ℝ, Real.cos (η₀ * a + η₁ * b) =
        Real.cos (η₀ * a) * Real.cos (η₁ * b) - Real.sin (η₀ * a) * Real.sin (η₁ * b) :=
      fun b => Real.cos_add (η₀ * a) (η₁ * b)
    simp_rw [hexpand]
    have hcos_int : IntegrableOn (fun b : ℝ => Real.cos (η₁ * b)) (Set.Ioo (-(L 1)) (L 1)) volume :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have hsin_int : IntegrableOn (fun b : ℝ => Real.sin (η₁ * b)) (Set.Ioo (-(L 1)) (L 1)) volume :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    rw [integral_sub (hcos_int.const_mul _) (hsin_int.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_Ioo_cos (hL 1) hη₁, integral_Ioo_sin (hL 1) hη₁]
    ring
  simp_rw [show ∀ a b c : ℝ,
      Real.cos (η₀ * (![a, b, c] : Fin 3 → ℝ) 0 + η₁ * (![a, b, c] : Fin 3 → ℝ) 1) =
        Real.cos (η₀ * a + η₁ * b) from fun _ _ _ => rfl]
  simp_rw [hinner_b]
  rw [integral_const_mul, integral_Ioo_cos (hL 0) hη₀]
  ring

end OMA.Proof_arxiv_2509_23989_R1_H1

theorem OMA.solution : OMA.R_arxiv_2509_23989_R1.H1 := by
  intro Ω hΩ hsch hbox
  rcases hbox with ⟨x₀, A, L, hA, hL, hΩ_eq⟩
  obtain ⟨μ, hμ, hzero⟩ := OMA.R_arxiv_2509_23989_R1.schiffer_sphere_fourier_zero hΩ hsch
  obtain ⟨η₀, η₁, hη₀_pos, hη₁_pos, hsum_sq, hsin₀, hsin₁⟩ :=
    OMA.Proof_arxiv_2509_23989_R1_H1.exists_good_freq hμ (hL 0) (hL 1)
  let η : OMA.S_arxiv_2509_23989.Point := ![η₀, η₁, 0]
  have hη_norm : (∑ i : Fin 3, η i ^ 2) = μ := by
    simp [η, Fin.sum_univ_three, hsum_sq]
  have hbox_zero :=
    OMA.Proof_arxiv_2509_23989_R1_H1.box_cos_integral_eq_zero hA hΩ_eq hzero η hη_norm
  have hdot_eq : (fun y : OMA.S_arxiv_2509_23989.Point =>
      Real.cos (∑ i : Fin 3, η i * y i)) =
      fun y => Real.cos (η₀ * y 0 + η₁ * y 1) := by
    ext y
    simp [η, Fin.sum_univ_three]
  rw [hdot_eq, OMA.Proof_arxiv_2509_23989_R1_H1.integral_box_cos_two_vars hL
    hη₀_pos.ne' hη₁_pos.ne'] at hbox_zero
  have hne : (2 * Real.sin (η₀ * L 0) / η₀) * (2 * Real.sin (η₁ * L 1) / η₁) * (2 * L 2) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero
        (div_ne_zero (mul_ne_zero two_ne_zero hsin₀) hη₀_pos.ne')
        (div_ne_zero (mul_ne_zero two_ne_zero hsin₁) hη₁_pos.ne'))
      (mul_ne_zero two_ne_zero (hL 2).ne')
  exact False.elim (hne hbox_zero)
