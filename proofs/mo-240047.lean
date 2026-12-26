import OMAStatements.S_mo_240047
import Mathlib

open MeasureTheory Complex Real Filter Topology Set
open scoped FourierTransform

namespace MO240047Proof

open OMA.S_mo_240047

/-! ### Section 1: Coordinates, Measure-Preserving Equivalences, and Symmetry on `R3` -/

/-- Construct a point of `R3` from three real coordinates. -/
noncomputable def mkR3 (x₁ x₂ x₃ : ℝ) : R3 :=
  WithLp.toLp 2 ![x₁, x₂, x₃]

@[simp] lemma mkR3_apply_zero (x₁ x₂ x₃ : ℝ) : mkR3 x₁ x₂ x₃ 0 = x₁ := rfl
@[simp] lemma mkR3_apply_one (x₁ x₂ x₃ : ℝ) : mkR3 x₁ x₂ x₃ 1 = x₂ := rfl
@[simp] lemma mkR3_apply_two (x₁ x₂ x₃ : ℝ) : mkR3 x₁ x₂ x₃ 2 = x₃ := rfl

lemma mkR3_eta (x : R3) : mkR3 (x 0) (x 1) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

lemma norm_sq_R3 (x : R3) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

lemma inner_R3 (x y : R3) : @inner ℝ _ _ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, mul_comm]

/-- Raw polynomial `P(x₁, x₂, x₃)` in three real coordinates. -/
def rawP (x₁ x₂ x₃ : ℝ) : ℝ :=
  1 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₁ ^ 2 * (x₂ ^ 2 + x₃ ^ 2) + x₂ ^ 2 * x₃ ^ 2

lemma polyP_eq_rawP (x : R3) : polyP x = rawP (x 0) (x 1) (x 2) := by
  unfold polyP rawP
  rw [norm_sq_R3]
  ring

lemma polyP_mkR3 (x₁ x₂ x₃ : ℝ) : polyP (mkR3 x₁ x₂ x₃) = rawP x₁ x₂ x₃ := by
  rw [polyP_eq_rawP]; rfl

lemma rawP_eq_quad (x₁ x₂ x₃ : ℝ) :
    rawP x₁ x₂ x₃ = (1 + x₁ ^ 2) * (1 + x₂ ^ 2) + (1 + x₁ ^ 2 + x₂ ^ 2) * x₃ ^ 2 := by
  unfold rawP; ring

lemma rawP_ge_one (x₁ x₂ x₃ : ℝ) : 1 ≤ rawP x₁ x₂ x₃ := by
  rw [rawP_eq_quad]
  nlinarith [sq_nonneg x₁, sq_nonneg x₂, sq_nonneg x₃,
    mul_nonneg (sq_nonneg x₁) (sq_nonneg x₂)]

lemma rawP_pos (x₁ x₂ x₃ : ℝ) : 0 < rawP x₁ x₂ x₃ :=
  lt_of_lt_of_le zero_lt_one (rawP_ge_one x₁ x₂ x₃)

lemma polyP_ge_one (x : R3) : 1 ≤ polyP x := by
  rw [polyP_eq_rawP]; exact rawP_ge_one _ _ _

lemma polyP_pos (x : R3) : 0 < polyP x :=
  lt_of_lt_of_le zero_lt_one (polyP_ge_one x)

/-- Measure-preserving measurable equivalence `R3 ≃ᵐ ℝ × (ℝ × ℝ)`. -/
noncomputable def eR3 : R3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.toMeasurableEquiv).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow))

lemma eR3_apply (x : R3) : eR3 x = (x 0, (x 1, x 2)) := rfl

lemma eR3_symm_apply (p : ℝ × (ℝ × ℝ)) : eR3.symm p = mkR3 p.1 p.2.1 p.2.2 := by
  ext i
  fin_cases i <;> rfl

lemma volume_preserving_eR3 : MeasurePreserving eR3 volume volume := by
  have h1 : MeasurePreserving ((EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.toMeasurableEquiv)
      volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)))
      volume volume :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  exact (h3.comp h2).comp h1

lemma volume_preserving_eR3_symm : MeasurePreserving eR3.symm volume volume :=
  volume_preserving_eR3.symm eR3

lemma integrable_R3_iff {E : Type*} [NormedAddCommGroup E] (F : R3 → E) :
    Integrable F volume ↔
      Integrable (fun p : ℝ × (ℝ × ℝ) => F (mkR3 p.1 p.2.1 p.2.2)) volume := by
  have h := volume_preserving_eR3_symm.integrable_comp_emb eR3.symm.measurableEmbedding (g := F)
  simpa [Function.comp_def, eR3_symm_apply] using h.symm

lemma integral_R3_eq_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : R3 → E) (hF : Integrable F volume) :
    ∫ x : R3, F x = ∫ x₁ : ℝ, ∫ x₂ : ℝ, ∫ x₃ : ℝ, F (mkR3 x₁ x₂ x₃) := by
  have h1 : ∫ x : R3, F x = ∫ p : ℝ × (ℝ × ℝ), F (mkR3 p.1 p.2.1 p.2.2) := by
    have := volume_preserving_eR3_symm.integral_comp eR3.symm.measurableEmbedding F
    simpa [eR3_symm_apply] using this.symm
  rw [h1]
  have hF' : Integrable (fun p : ℝ × (ℝ × ℝ) => F (mkR3 p.1 p.2.1 p.2.2))
      (volume.prod volume) :=
    (integrable_R3_iff F).mp hF
  change ∫ p : ℝ × (ℝ × ℝ), F (mkR3 p.1 p.2.1 p.2.2) ∂(volume.prod volume) = _
  rw [MeasureTheory.integral_prod _ hF']
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hF'.prod_right_ae] with x₁ hx₁
  change ∫ q : ℝ × ℝ, F (mkR3 x₁ q.1 q.2) ∂(volume.prod volume) = _
  exact MeasureTheory.integral_prod _ hx₁

/-- Coordinate permutation on `R3` as a linear isometry equivalence. -/
noncomputable def permR3 (σ : Equiv.Perm (Fin 3)) : R3 ≃ₗᵢ[ℝ] R3 where
  toFun x := WithLp.toLp 2 (fun i => x (σ i))
  invFun x := WithLp.toLp 2 (fun i => x (σ.symm i))
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun i => x (σ i))‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (fun i => x (σ i))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp σ (fun i => ‖x i‖ ^ 2)
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => x (σ i))), norm_nonneg x]

lemma permR3_apply (σ : Equiv.Perm (Fin 3)) (x : R3) (i : Fin 3) :
    permR3 σ x i = x (σ i) := rfl

lemma volume_preserving_permR3 (σ : Equiv.Perm (Fin 3)) :
    MeasurePreserving (permR3 σ) volume volume :=
  (permR3 σ).measurePreserving

lemma inner_permR3 (σ : Equiv.Perm (Fin 3)) (x y : R3) :
    @inner ℝ _ _ (permR3 σ x) (permR3 σ y) = @inner ℝ _ _ x y :=
  (permR3 σ).inner_map_map x y

lemma polyP_permR3 (σ : Equiv.Perm (Fin 3)) (x : R3) :
    polyP (permR3 σ x) = polyP x := by
  have hnorm : ‖permR3 σ x‖ = ‖x‖ := (permR3 σ).norm_map x
  have hsum : (permR3 σ x 0) ^ 2 * ((permR3 σ x 1) ^ 2 + (permR3 σ x 2) ^ 2) +
      (permR3 σ x 1) ^ 2 * (permR3 σ x 2) ^ 2 =
      (x 0) ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2) + (x 1) ^ 2 * (x 2) ^ 2 := by
    have h2 : ∑ i : Fin 3, (permR3 σ x i) ^ 2 = ∑ i : Fin 3, (x i) ^ 2 :=
      Equiv.sum_comp σ (fun i => (x i) ^ 2)
    have h4 : ∑ i : Fin 3, (permR3 σ x i) ^ 4 = ∑ i : Fin 3, (x i) ^ 4 :=
      Equiv.sum_comp σ (fun i => (x i) ^ 4)
    simp only [Fin.sum_univ_three] at h2 h4
    nlinarith [sq_nonneg ((permR3 σ x 0) ^ 2 + (permR3 σ x 1) ^ 2 + (permR3 σ x 2) ^ 2)]
  unfold polyP
  rw [hnorm]
  linarith [hsum]

/-- Swap coordinates 0 and 1. -/
def swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
/-- Swap coordinates 0 and 2. -/
def swap02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2

lemma targetF_permR3 (σ : Equiv.Perm (Fin 3)) (t s : ℝ) (x : R3) :
    targetF t s (permR3 σ x) = targetF t s x := by
  unfold targetF
  rw [polyP_permR3]
  have hsum : permR3 σ x 0 + permR3 σ x 1 + permR3 σ x 2 = x 0 + x 1 + x 2 := by
    have := Equiv.sum_comp σ (fun i : Fin 3 => x i)
    simpa [Fin.sum_univ_three, permR3_apply] using this
  rw [hsum]

/-! ### Section 2: Elementary 1D Integrals and `x₃`-Integration -/

lemma integrableOn_Ioi_rpow_neg {p : ℝ} (hp : 1 < p) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => x ^ (-p)) (Ioi a) volume := by
  have hlt : -p < -1 := by linarith
  exact integrableOn_Ioi_rpow_of_lt hlt ha

lemma integrable_one_add_sq_rpow (t : ℝ) (ht : (1 / 2 : ℝ) < t) :
    Integrable (fun u : ℝ => (1 + u ^ 2) ^ (-t)) volume := by
  have hcont : Continuous (fun u : ℝ => (1 + u ^ 2) ^ (-t)) := by
    refine Continuous.rpow_const (by fun_prop) (fun u => Or.inl ?_)
    nlinarith [sq_nonneg u]
  have h1 : IntegrableOn (fun u : ℝ => (1 + u ^ 2) ^ (-t)) (Icc (-1) 1) volume :=
    hcont.integrableOn_Icc
  have h2 : IntegrableOn (fun u : ℝ => (1 + u ^ 2) ^ (-t)) (Ioi 1) volume := by
    refine (integrableOn_Ioi_rpow_neg (p := 2 * t) (by linarith) zero_lt_one).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by nlinarith) _)]
    have hle : u ^ 2 ≤ 1 + u ^ 2 := by linarith
    calc (1 + u ^ 2) ^ (-t) ≤ (u ^ 2) ^ (-t) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hu0) hle (by linarith)
      _ = u ^ (- (2 * t)) := by
          rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le]
          ring_nf
  have h3 : IntegrableOn (fun u : ℝ => (1 + u ^ 2) ^ (-t)) (Iio (-1)) volume := by
    have hneg := h2.comp_neg
    have hpre : -Ioi (1 : ℝ) = Iio (-1) := by
      ext u; simp
    rw [hpre] at hneg
    simpa [neg_sq] using hneg
  have hunion : (univ : Set ℝ) = Iio (-1) ∪ (Icc (-1) 1 ∪ Ioi 1) := by
    ext u; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
    by_cases hlt : u < -1
    · exact Or.inl hlt
    · by_cases hgt : 1 < u
      · exact Or.inr (Or.inr hgt)
      · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  rw [← integrableOn_univ, hunion]
  exact h3.union (h1.union h2)

/-- The finite positive constant `C₀(t) = ∫ u, (1 + u²)^(-t) du`. -/
noncomputable def C0 (t : ℝ) : ℝ := ∫ u : ℝ, (1 + u ^ 2) ^ (-t)

lemma C0_nonneg (t : ℝ) : 0 ≤ C0 t :=
  integral_nonneg (fun u => Real.rpow_nonneg (by nlinarith [sq_nonneg u]) _)

lemma integral_quad_rpow (t a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ x : ℝ, (a + b * x ^ 2) ^ (-t) =
      C0 t * a ^ ((1 / 2 : ℝ) - t) * b ^ (-(1 / 2 : ℝ)) := by
  have hsq : 0 < Real.sqrt (b / a) := Real.sqrt_pos.mpr (div_pos hb ha)
  have hfn : ∀ x : ℝ, (a + b * x ^ 2) ^ (-t) =
      a ^ (-t) * (1 + (Real.sqrt (b / a) * x) ^ 2) ^ (-t) := by
    intro x
    have h1 : a + b * x ^ 2 = a * (1 + (Real.sqrt (b / a) * x) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (div_pos hb ha).le]
      field_simp [ha.ne']
    rw [h1, Real.mul_rpow ha.le (by positivity)]
  simp_rw [hfn, MeasureTheory.integral_const_mul]
  rw [MeasureTheory.Measure.integral_comp_mul_left (fun u => (1 + u ^ 2) ^ (-t))
    (Real.sqrt (b / a))]
  simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hsq)]
  have hinv : (Real.sqrt (b / a))⁻¹ = a ^ (1 / 2 : ℝ) * b ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow hb.le ha.le, inv_div,
      Real.rpow_neg hb.le, div_eq_mul_inv]
  rw [hinv, ← C0]
  have hpow : a ^ (-t) * a ^ (1 / 2 : ℝ) = a ^ ((1 / 2 : ℝ) - t) := by
    rw [← Real.rpow_add ha]; ring_nf
  calc a ^ (-t) * (a ^ (1 / 2 : ℝ) * b ^ (-(1 / 2 : ℝ)) * C0 t)
      = C0 t * (a ^ (-t) * a ^ (1 / 2 : ℝ)) * b ^ (-(1 / 2 : ℝ)) := by ring
    _ = C0 t * a ^ ((1 / 2 : ℝ) - t) * b ^ (-(1 / 2 : ℝ)) := by rw [hpow]

lemma integrable_rawP_rpow_x3 (t x₁ x₂ : ℝ) (ht : (1 / 2 : ℝ) < t) :
    Integrable (fun x₃ : ℝ => (rawP x₁ x₂ x₃) ^ (-t)) volume := by
  have ha : 0 < (1 + x₁ ^ 2) * (1 + x₂ ^ 2) := by positivity
  have hb : 0 < 1 + x₁ ^ 2 + x₂ ^ 2 := by positivity
  have hsq : Real.sqrt ((1 + x₁ ^ 2 + x₂ ^ 2) / ((1 + x₁ ^ 2) * (1 + x₂ ^ 2))) ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos hb ha)).ne'
  have hfn : (fun x₃ : ℝ => (rawP x₁ x₂ x₃) ^ (-t)) =
      fun x₃ => ((1 + x₁ ^ 2) * (1 + x₂ ^ 2)) ^ (-t) *
        (1 + (Real.sqrt ((1 + x₁ ^ 2 + x₂ ^ 2) / ((1 + x₁ ^ 2) * (1 + x₂ ^ 2))) * x₃) ^ 2) ^ (-t)
      := by
    funext x₃
    rw [rawP_eq_quad]
    have h1 : (1 + x₁ ^ 2) * (1 + x₂ ^ 2) + (1 + x₁ ^ 2 + x₂ ^ 2) * x₃ ^ 2 =
        ((1 + x₁ ^ 2) * (1 + x₂ ^ 2)) *
          (1 + (Real.sqrt ((1 + x₁ ^ 2 + x₂ ^ 2) / ((1 + x₁ ^ 2) * (1 + x₂ ^ 2))) * x₃) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (div_pos hb ha).le]
      field_simp [ha.ne']
    rw [h1, Real.mul_rpow ha.le (by positivity)]
  rw [hfn]
  exact ((integrable_one_add_sq_rpow t ht).comp_mul_left' hsq).const_mul _

lemma integral_rawP_rpow_le (t x₁ x₂ : ℝ) :
    ∫ x₃ : ℝ, (rawP x₁ x₂ x₃) ^ (-t) ≤
      C0 t * (1 + x₁ ^ 2) ^ (-t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) := by
  have ha : 0 < (1 + x₁ ^ 2) * (1 + x₂ ^ 2) := by positivity
  have hb : 0 < 1 + x₁ ^ 2 + x₂ ^ 2 := by positivity
  simp_rw [rawP_eq_quad]
  rw [integral_quad_rpow t _ _ ha hb]
  rw [Real.mul_rpow (by positivity) (by positivity)]
  have hb_le : (1 + x₁ ^ 2 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 + x₁ ^ 2) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg x₂]) (by norm_num)
  have h1 : (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₁ ^ 2) ^ (-(1 / 2 : ℝ)) =
      (1 + x₁ ^ 2) ^ (-t) := by
    rw [← Real.rpow_add (by positivity)]; ring_nf
  calc C0 t * ((1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t)) *
        (1 + x₁ ^ 2 + x₂ ^ 2) ^ (-(1 / 2 : ℝ))
      ≤ C0 t * ((1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t)) *
        (1 + x₁ ^ 2) ^ (-(1 / 2 : ℝ)) := by
          gcongr
          exact mul_nonneg (C0_nonneg t) (by positivity)
    _ = C0 t * ((1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₁ ^ 2) ^ (-(1 / 2 : ℝ))) *
        (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) := by ring
    _ = C0 t * (1 + x₁ ^ 2) ^ (-t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) := by rw [h1]

lemma rpow_one_add_sq_le_abs (x p : ℝ) (hx : x ≠ 0) (hp : p ≤ 0) :
    (1 + x ^ 2) ^ p ≤ |x| ^ (2 * p) := by
  have hx2 : 0 < |x| ^ 2 := sq_pos_of_pos (abs_pos.mpr hx)
  calc (1 + x ^ 2) ^ p = (1 + |x| ^ 2) ^ p := by rw [sq_abs]
    _ ≤ (|x| ^ 2) ^ p := Real.rpow_le_rpow_of_nonpos hx2 (by linarith) hp
    _ = |x| ^ (2 * p) := by
        rw [← Real.rpow_natCast |x| 2, ← Real.rpow_mul (abs_nonneg x)]
        ring_nf

lemma abs_mul_one_add_sq_rpow_le (x t : ℝ) (hx : x ≠ 0) (ht : 0 ≤ t) :
    |x| * (1 + x ^ 2) ^ (-t) ≤ |x| ^ (1 - 2 * t) := by
  have h1 := rpow_one_add_sq_le_abs x (-t) hx (by linarith)
  calc |x| * (1 + x ^ 2) ^ (-t)
      ≤ |x| * |x| ^ (2 * -t) := by gcongr
    _ = |x| ^ (1 : ℝ) * |x| ^ (-(2 * t)) := by rw [Real.rpow_one]; ring_nf
    _ = |x| ^ (1 - 2 * t) := by
        rw [← Real.rpow_add (abs_pos.mpr hx)]; ring_nf

lemma integral_Ioc_abs_rpow_le (t R : ℝ) (ht2 : t < 1) (hR : 0 < R) :
    ∫ x in Ioc 0 R, x ^ (1 - 2 * t) = R ^ (2 - 2 * t) / (2 - 2 * t) := by
  rw [← intervalIntegral.integral_of_le hR.le]
  rw [integral_rpow (Or.inl (by linarith))]
  have hpos : (0 : ℝ) < 1 - 2 * t + 1 := by linarith
  rw [Real.zero_rpow hpos.ne']
  ring_nf

lemma integral_Icc_one_add_sq_half_sub_le (t R : ℝ) (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1)
    (hR : 0 < R) :
    ∫ x in Icc (-R) R, (1 + x ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ R ^ (2 - 2 * t) / (1 - t) := by
  have hcont : Continuous (fun x : ℝ => (1 + x ^ 2) ^ ((1 / 2 : ℝ) - t)) :=
    Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))
  have hint_pos : IntegrableOn (fun x : ℝ => x ^ (1 - 2 * t)) (Ioc 0 R) volume := by
    have hgt : -1 < 1 - 2 * t := by linarith
    exact (intervalIntegral.intervalIntegrable_rpow' hgt).1
  have hsplit : ∫ x in Icc (-R) R, (1 + x ^ 2) ^ ((1 / 2 : ℝ) - t) =
      2 * ∫ x in Ioc 0 R, (1 + x ^ 2) ^ ((1 / 2 : ℝ) - t) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-R) 0) (hcont.intervalIntegrable 0 R)]
    have hsymm : ∫ x in (-R)..0, (1 + x ^ 2) ^ ((1 / 2 : ℝ) - t) =
        ∫ x in (0 : ℝ)..R, (1 + x ^ 2) ^ ((1 / 2 : ℝ) - t) := by
      have := intervalIntegral.integral_comp_neg
        (f := fun x : ℝ => (1 + x ^ 2) ^ ((1 / 2 : ℝ) - t)) (a := -R) (b := 0)
      simpa [neg_sq] using this
    rw [hsymm, intervalIntegral.integral_of_le hR.le]
    ring
  rw [hsplit]
  have hle : ∫ x in Ioc 0 R, (1 + x ^ 2) ^ ((1 / 2 : ℝ) - t) ≤
      ∫ x in Ioc 0 R, x ^ (1 - 2 * t) := by
    refine MeasureTheory.setIntegral_mono_on hcont.integrableOn_Ioc hint_pos measurableSet_Ioc ?_
    intro x hx
    have hx0 : 0 < x := hx.1
    have h := rpow_one_add_sq_le_abs x ((1 / 2 : ℝ) - t) hx0.ne' (by linarith)
    rw [abs_of_pos hx0] at h
    have hexp : 2 * ((1 / 2 : ℝ) - t) = 1 - 2 * t := by ring
    rwa [hexp] at h
  calc 2 * ∫ x in Ioc 0 R, (1 + x ^ 2) ^ ((1 / 2 : ℝ) - t)
      ≤ 2 * ∫ x in Ioc 0 R, x ^ (1 - 2 * t) := by gcongr
    _ = 2 * (R ^ (2 - 2 * t) / (2 - 2 * t)) := by rw [integral_Ioc_abs_rpow_le t R ht2 hR]
    _ = R ^ (2 - 2 * t) / (1 - t) := by
        have hne : (1 : ℝ) - t ≠ 0 := by linarith
        have hne2 : (2 : ℝ) - 2 * t ≠ 0 := by linarith
        field_simp

lemma integral_Icc_abs_one_add_sq_le (t R : ℝ) (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1)
    (hR : 0 < R) :
    ∫ x in Icc (-R) R, |x| * (1 + x ^ 2) ^ (-t) ≤ R ^ (2 - 2 * t) / (1 - t) := by
  have hcont : Continuous (fun x : ℝ => |x| * (1 + x ^ 2) ^ (-t)) := by
    refine continuous_abs.mul
      (Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity)))
  have hcont2 : Continuous (fun x : ℝ => (1 + x ^ 2) ^ ((1 / 2 : ℝ) - t)) :=
    Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))
  have hle : ∫ x in Icc (-R) R, |x| * (1 + x ^ 2) ^ (-t) ≤
      ∫ x in Icc (-R) R, (1 + x ^ 2) ^ ((1 / 2 : ℝ) - t) := by
    refine MeasureTheory.setIntegral_mono_on hcont.integrableOn_Icc hcont2.integrableOn_Icc
      measurableSet_Icc ?_
    intro x _
    have h1 : |x| ≤ (1 + x ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    calc |x| * (1 + x ^ 2) ^ (-t)
        ≤ (1 + x ^ 2) ^ (1 / 2 : ℝ) * (1 + x ^ 2) ^ (-t) := by gcongr
      _ = (1 + x ^ 2) ^ ((1 / 2 : ℝ) - t) := by
          rw [← Real.rpow_add (by positivity)]; ring_nf
  exact le_trans hle (integral_Icc_one_add_sq_half_sub_le t R ht1 ht2 hR)

lemma integral_Ioi_one_add_sq_le (t R : ℝ) (ht1 : (1 / 2 : ℝ) < t) (hR : 0 < R) :
    ∫ x in Ioi R, (1 + x ^ 2) ^ (-t) ≤ R ^ (1 - 2 * t) / (2 * t - 1) := by
  have hint1 : IntegrableOn (fun x : ℝ => (1 + x ^ 2) ^ (-t)) (Ioi R) volume :=
    (integrable_one_add_sq_rpow t ht1).integrableOn
  have hint2 : IntegrableOn (fun x : ℝ => x ^ (-(2 * t))) (Ioi R) volume :=
    integrableOn_Ioi_rpow_neg (p := 2 * t) (by linarith) hR
  have hle : ∫ x in Ioi R, (1 + x ^ 2) ^ (-t) ≤ ∫ x in Ioi R, x ^ (-(2 * t)) := by
    refine MeasureTheory.setIntegral_mono_on hint1 hint2 measurableSet_Ioi ?_
    intro x hx
    have hx0 : 0 < x := lt_trans hR hx
    have h := rpow_one_add_sq_le_abs x (-t) hx0.ne' (by linarith)
    rw [abs_of_pos hx0] at h
    have hexp : 2 * (-t) = -(2 * t) := by ring
    rwa [hexp] at h
  calc ∫ x in Ioi R, (1 + x ^ 2) ^ (-t)
      ≤ ∫ x in Ioi R, x ^ (-(2 * t)) := hle
    _ = -R ^ (-(2 * t) + 1) / (-(2 * t) + 1) :=
        integral_Ioi_rpow_of_lt (by linarith) hR
    _ = R ^ (1 - 2 * t) / (2 * t - 1) := by
        have h1 : -(2 * t) + 1 = 1 - 2 * t := by ring
        rw [h1]
        have h2 : 1 - 2 * t = -(2 * t - 1) := by ring
        rw [h2, neg_div_neg_eq]

lemma integral_Iio_one_add_sq_le (t R : ℝ) (ht1 : (1 / 2 : ℝ) < t) (hR : 0 < R) :
    ∫ x in Iio (-R), (1 + x ^ 2) ^ (-t) ≤ R ^ (1 - 2 * t) / (2 * t - 1) := by
  have hEq : ∫ x in Iio (-R), (1 + x ^ 2) ^ (-t) = ∫ x in Ioi R, (1 + x ^ 2) ^ (-t) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' (Ioi R) = Iio (-R) := by ext x; simp
    have h1 := hmp.setIntegral_preimage_emb
      (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding
      (fun x : ℝ => (1 + x ^ 2) ^ (-t)) (Ioi R)
    rw [hpre] at h1
    simpa only [neg_sq] using h1
  rw [hEq]
  exact integral_Ioi_one_add_sq_le t R ht1 hR

/-! ### Section 3: Explicit Derivatives of `f1` and the `x₃`-Integrated Function `H1` -/

/-- Helper: derivative of `(h y : ℂ) ^ z` for a positive real function `h`. -/
lemma hasDerivAt_ofReal_cpow {h : ℝ → ℝ} {h' x : ℝ} {z : ℂ}
    (hh : HasDerivAt h h' x) (hpos : 0 < h x) :
    HasDerivAt (fun y : ℝ => (h y : ℂ) ^ z)
      (z * (h x : ℂ) ^ (z - 1) * (h' : ℂ)) x := by
  have h1 : HasDerivAt (fun w : ℂ => w ^ z) (z * (h x : ℂ) ^ (z - 1) * 1) (h x : ℂ) :=
    (hasDerivAt_id (h x : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr hpos)
  have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ z) (z * (h x : ℂ) ^ (z - 1)) (h x) := by
    simpa [mul_one] using h1.comp_ofReal
  have h3 := HasDerivAt.scomp x h2 hh
  refine h3.congr_deriv ?_
  simp [mul_comm, mul_left_comm]

/-- Complex exponent `z(t, s) = -t + i s`. -/
noncomputable def zExp (t s : ℝ) : ℂ := (-t : ℂ) + (s : ℂ) * Complex.I

lemma zExp_re (t s : ℝ) : (zExp t s).re = -t := by
  simp [zExp]

lemma norm_rawP_cpow (t s x₁ x₂ x₃ : ℝ) :
    ‖(rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s)‖ = (rawP x₁ x₂ x₃) ^ (-t) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (rawP_pos x₁ x₂ x₃), zExp_re]

lemma norm_rawP_cpow_sub_one (t s x₁ x₂ x₃ : ℝ) :
    ‖(rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 1)‖ = (rawP x₁ x₂ x₃) ^ (-t - 1) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (rawP_pos x₁ x₂ x₃)]
  simp [zExp]

lemma norm_rawP_cpow_sub_two (t s x₁ x₂ x₃ : ℝ) :
    ‖(rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 2)‖ = (rawP x₁ x₂ x₃) ^ (-t - 2) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (rawP_pos x₁ x₂ x₃)]
  simp [zExp]

/-- First coordinate component `f₁(x₁, x₂, x₃) = x₁ P(x₁, x₂, x₃)^(-t + i s)`. -/
noncomputable def f1Raw (t s x₁ x₂ x₃ : ℝ) : ℂ :=
  (x₁ : ℂ) * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s)

/-- `∂₁ P = 2 x₁ (1 + x₂² + x₃²)`. -/
def d1P (x₁ x₂ x₃ : ℝ) : ℝ := 2 * x₁ * (1 + x₂ ^ 2 + x₃ ^ 2)
/-- `∂₂ P = 2 x₂ (1 + x₁² + x₃²)`. -/
def d2P (x₁ x₂ x₃ : ℝ) : ℝ := 2 * x₂ * (1 + x₁ ^ 2 + x₃ ^ 2)
/-- `∂₁ ∂₂ P = 4 x₁ x₂`. -/
def d12P (x₁ x₂ : ℝ) : ℝ := 4 * x₁ * x₂

/-- Explicit `∂₁ f₁`. -/
noncomputable def d1f1 (t s x₁ x₂ x₃ : ℝ) : ℂ :=
  (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s) +
    (x₁ : ℂ) * (zExp t s * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 1) * (d1P x₁ x₂ x₃ : ℂ))

/-- Explicit `∂₂ f₁`. -/
noncomputable def d2f1 (t s x₁ x₂ x₃ : ℝ) : ℂ :=
  (x₁ : ℂ) * (zExp t s * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 1) * (d2P x₁ x₂ x₃ : ℂ))

/-- Explicit `∂₁ ∂₂ f₁`. -/
noncomputable def d12f1 (t s x₁ x₂ x₃ : ℝ) : ℂ :=
  zExp t s * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 1) * (d2P x₁ x₂ x₃ : ℂ) +
    (x₁ : ℂ) * (zExp t s * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 1) * (d12P x₁ x₂ : ℂ) +
      zExp t s * (zExp t s - 1) * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 2) *
        (d1P x₁ x₂ x₃ : ℂ) * (d2P x₁ x₂ x₃ : ℂ))

lemma hasDerivAt_rawP_x1 (x₁ x₂ x₃ : ℝ) :
    HasDerivAt (fun u => rawP u x₂ x₃) (d1P x₁ x₂ x₃) x₁ := by
  have h : (fun u => rawP u x₂ x₃) =
      fun u => (1 + x₂ ^ 2 + x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) + (1 + x₂ ^ 2 + x₃ ^ 2) * u ^ 2 := by
    funext u; unfold rawP; ring
  rw [h]
  have hd : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x₁) x₁ := by
    simpa using (hasDerivAt_pow 2 x₁)
  simpa [d1P, mul_assoc, mul_left_comm, mul_comm] using
    (hd.const_mul (1 + x₂ ^ 2 + x₃ ^ 2)).const_add (1 + x₂ ^ 2 + x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2)

lemma hasDerivAt_rawP_x2 (x₁ x₂ x₃ : ℝ) :
    HasDerivAt (fun u => rawP x₁ u x₃) (d2P x₁ x₂ x₃) x₂ := by
  have h : (fun u => rawP x₁ u x₃) =
      fun u => (1 + x₁ ^ 2 + x₃ ^ 2 + x₁ ^ 2 * x₃ ^ 2) + (1 + x₁ ^ 2 + x₃ ^ 2) * u ^ 2 := by
    funext u; unfold rawP; ring
  rw [h]
  have hd : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x₂) x₂ := by
    simpa using (hasDerivAt_pow 2 x₂)
  simpa [d2P, mul_assoc, mul_left_comm, mul_comm] using
    (hd.const_mul (1 + x₁ ^ 2 + x₃ ^ 2)).const_add (1 + x₁ ^ 2 + x₃ ^ 2 + x₁ ^ 2 * x₃ ^ 2)

lemma hasDerivAt_f1Raw_x1 (t s x₁ x₂ x₃ : ℝ) :
    HasDerivAt (fun u => f1Raw t s u x₂ x₃) (d1f1 t s x₁ x₂ x₃) x₁ := by
  unfold f1Raw d1f1
  have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 x₁ := (hasDerivAt_id x₁).ofReal_comp
  have h2 := hasDerivAt_ofReal_cpow (z := zExp t s) (hasDerivAt_rawP_x1 x₁ x₂ x₃)
    (rawP_pos x₁ x₂ x₃)
  exact (h1.mul h2).congr_deriv (by ring)

lemma hasDerivAt_f1Raw_x2 (t s x₁ x₂ x₃ : ℝ) :
    HasDerivAt (fun u => f1Raw t s x₁ u x₃) (d2f1 t s x₁ x₂ x₃) x₂ := by
  unfold f1Raw d2f1
  have h2 := hasDerivAt_ofReal_cpow (z := zExp t s) (hasDerivAt_rawP_x2 x₁ x₂ x₃)
    (rawP_pos x₁ x₂ x₃)
  exact h2.const_mul (x₁ : ℂ)

lemma hasDerivAt_d2f1_x1 (t s x₁ x₂ x₃ : ℝ) :
    HasDerivAt (fun u => d2f1 t s u x₂ x₃) (d12f1 t s x₁ x₂ x₃) x₁ := by
  unfold d2f1 d12f1
  have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 x₁ := (hasDerivAt_id x₁).ofReal_comp
  have hP := hasDerivAt_ofReal_cpow (z := zExp t s - 1) (hasDerivAt_rawP_x1 x₁ x₂ x₃)
    (rawP_pos x₁ x₂ x₃)
  have hd2 : HasDerivAt (fun u : ℝ => (d2P u x₂ x₃ : ℂ)) (d12P x₁ x₂ : ℂ) x₁ := by
    have hr : HasDerivAt (fun u => d2P u x₂ x₃) (d12P x₁ x₂) x₁ := by
      have hfun : (fun u => d2P u x₂ x₃) = fun u => 2 * x₂ * (1 + x₃ ^ 2) + 2 * x₂ * u ^ 2 := by
        funext u; unfold d2P; ring
      rw [hfun]
      have hd : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x₁) x₁ := by
        simpa using (hasDerivAt_pow 2 x₁)
      exact ((hd.const_mul (2 * x₂)).const_add (2 * x₂ * (1 + x₃ ^ 2))).congr_deriv
        (by unfold d12P; ring)
    exact hr.ofReal_comp
  have hprod : HasDerivAt
      (fun u => zExp t s * (rawP u x₂ x₃ : ℂ) ^ (zExp t s - 1) * (d2P u x₂ x₃ : ℂ))
      (zExp t s * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 1) * (d12P x₁ x₂ : ℂ) +
        zExp t s * (zExp t s - 1) * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 2) *
          (d1P x₁ x₂ x₃ : ℂ) * (d2P x₁ x₂ x₃ : ℂ)) x₁ := by
    have hmul := (hP.const_mul (zExp t s)).mul hd2
    refine hmul.congr_deriv ?_
    have hsub : zExp t s - 1 - 1 = zExp t s - 2 := by ring
    rw [hsub]
    ring
  have htot := h1.mul hprod
  refine htot.congr_deriv ?_
  ring

lemma hasDerivAt_d1f1_x2 (t s x₁ x₂ x₃ : ℝ) :
    HasDerivAt (fun u => d1f1 t s x₁ u x₃) (d12f1 t s x₁ x₂ x₃) x₂ := by
  unfold d1f1 d12f1
  have hP0 := hasDerivAt_ofReal_cpow (z := zExp t s) (hasDerivAt_rawP_x2 x₁ x₂ x₃)
    (rawP_pos x₁ x₂ x₃)
  have hP1 := hasDerivAt_ofReal_cpow (z := zExp t s - 1) (hasDerivAt_rawP_x2 x₁ x₂ x₃)
    (rawP_pos x₁ x₂ x₃)
  have hd1 : HasDerivAt (fun u : ℝ => (d1P x₁ u x₃ : ℂ)) (d12P x₁ x₂ : ℂ) x₂ := by
    have hr : HasDerivAt (fun u => d1P x₁ u x₃) (d12P x₁ x₂) x₂ := by
      have hfun : (fun u => d1P x₁ u x₃) = fun u => 2 * x₁ * (1 + x₃ ^ 2) + 2 * x₁ * u ^ 2 := by
        funext u; unfold d1P; ring
      rw [hfun]
      have hd : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x₂) x₂ := by
        simpa using (hasDerivAt_pow 2 x₂)
      exact ((hd.const_mul (2 * x₁)).const_add (2 * x₁ * (1 + x₃ ^ 2))).congr_deriv
        (by unfold d12P; ring)
    exact hr.ofReal_comp
  have htot := hP0.add (((hP1.const_mul (zExp t s)).mul hd1).const_mul (x₁ : ℂ))
  refine htot.congr_deriv ?_
  have hsub : zExp t s - 1 - 1 = zExp t s - 2 := by ring
  rw [hsub]
  ring

/-! #### Pointwise Norm Bounds for `f1Raw`, `d1f1`, `d2f1`, `d12f1` -/

lemma abs_d1P_div_rawP (x₁ x₂ x₃ : ℝ) :
    |d1P x₁ x₂ x₃| / rawP x₁ x₂ x₃ ≤ 2 * |x₁| / (1 + x₁ ^ 2) := by
  have hP : (1 + x₁ ^ 2) * (1 + x₂ ^ 2 + x₃ ^ 2) ≤ rawP x₁ x₂ x₃ := by
    unfold rawP; nlinarith [sq_nonneg x₂, sq_nonneg x₃]
  have hPpos := rawP_pos x₁ x₂ x₃
  have h1 : 0 < 1 + x₁ ^ 2 := by positivity
  have h2 : 0 < 1 + x₂ ^ 2 + x₃ ^ 2 := by positivity
  rw [div_le_div_iff₀ hPpos h1]
  have habs : |d1P x₁ x₂ x₃| = 2 * |x₁| * (1 + x₂ ^ 2 + x₃ ^ 2) := by
    unfold d1P
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos h2]
  rw [habs]
  nlinarith [abs_nonneg x₁]

lemma abs_d2P_div_rawP (x₁ x₂ x₃ : ℝ) :
    |d2P x₁ x₂ x₃| / rawP x₁ x₂ x₃ ≤ 2 * |x₂| / (1 + x₂ ^ 2) := by
  have hP : (1 + x₂ ^ 2) * (1 + x₁ ^ 2 + x₃ ^ 2) ≤ rawP x₁ x₂ x₃ := by
    unfold rawP; nlinarith [sq_nonneg x₁, sq_nonneg x₃]
  have hPpos := rawP_pos x₁ x₂ x₃
  have h1 : 0 < 1 + x₂ ^ 2 := by positivity
  have h2 : 0 < 1 + x₁ ^ 2 + x₃ ^ 2 := by positivity
  rw [div_le_div_iff₀ hPpos h1]
  have habs : |d2P x₁ x₂ x₃| = 2 * |x₂| * (1 + x₁ ^ 2 + x₃ ^ 2) := by
    unfold d2P
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos h2]
  rw [habs]
  nlinarith [abs_nonneg x₂]

lemma abs_d12P_div_rawP (x₁ x₂ x₃ : ℝ) :
    |d12P x₁ x₂| / rawP x₁ x₂ x₃ ≤ 4 * |x₁| * |x₂| / ((1 + x₁ ^ 2) * (1 + x₂ ^ 2)) := by
  have hP : (1 + x₁ ^ 2) * (1 + x₂ ^ 2) ≤ rawP x₁ x₂ x₃ := by
    rw [rawP_eq_quad]; nlinarith [sq_nonneg x₁, sq_nonneg x₂, sq_nonneg x₃]
  have hPpos := rawP_pos x₁ x₂ x₃
  have hden : 0 < (1 + x₁ ^ 2) * (1 + x₂ ^ 2) := by positivity
  rw [div_le_div_iff₀ hPpos hden]
  have habs : |d12P x₁ x₂| = 4 * |x₁| * |x₂| := by
    unfold d12P
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [habs]
  nlinarith [mul_nonneg (abs_nonneg x₁) (abs_nonneg x₂)]

lemma abs_div_one_add_sq_le_rpow (x : ℝ) :
    |x| / (1 + x ^ 2) ≤ (1 + x ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have h1 : 0 < 1 + x ^ 2 := by positivity
  have h2 : |x| ≤ (1 + x ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [div_le_iff₀ h1]
  calc |x| ≤ (1 + x ^ 2) ^ (1 / 2 : ℝ) := h2
    _ = (1 + x ^ 2) ^ (-(1 / 2 : ℝ)) * (1 + x ^ 2) := by
        have := Real.rpow_add h1 (-(1 / 2 : ℝ)) 1
        rw [Real.rpow_one] at this
        rw [← this]; ring_nf

lemma norm_f1Raw (t s x₁ x₂ x₃ : ℝ) :
    ‖f1Raw t s x₁ x₂ x₃‖ = |x₁| * (rawP x₁ x₂ x₃) ^ (-t) := by
  unfold f1Raw
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_rawP_cpow]

lemma norm_d1f1_le (t s x₁ x₂ x₃ : ℝ) :
    ‖d1f1 t s x₁ x₂ x₃‖ ≤ (1 + 2 * ‖zExp t s‖) * (rawP x₁ x₂ x₃) ^ (-t) := by
  unfold d1f1
  have hPpos := rawP_pos x₁ x₂ x₃
  have hrpow : (rawP x₁ x₂ x₃) ^ (-t - 1) = (rawP x₁ x₂ x₃) ^ (-t) / rawP x₁ x₂ x₃ := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hPpos]; ring_nf
  have hbd1 : |x₁| * (|d1P x₁ x₂ x₃| / rawP x₁ x₂ x₃) ≤ 2 := by
    calc |x₁| * (|d1P x₁ x₂ x₃| / rawP x₁ x₂ x₃)
        ≤ |x₁| * (2 * |x₁| / (1 + x₁ ^ 2)) :=
            mul_le_mul_of_nonneg_left (abs_d1P_div_rawP x₁ x₂ x₃) (abs_nonneg x₁)
      _ = 2 * (x₁ ^ 2 / (1 + x₁ ^ 2)) := by rw [← sq_abs]; ring
      _ ≤ 2 * 1 := by
            gcongr; rw [div_le_one (by positivity)]; linarith
      _ = 2 := mul_one 2
  calc ‖(rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s) +
          (x₁ : ℂ) * (zExp t s * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 1) * (d1P x₁ x₂ x₃ : ℂ))‖
      ≤ ‖(rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s)‖ +
          ‖(x₁ : ℂ) * (zExp t s * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 1) * (d1P x₁ x₂ x₃ : ℂ))‖ :=
            norm_add_le _ _
    _ = (rawP x₁ x₂ x₃) ^ (-t) +
          ‖zExp t s‖ * (|x₁| * (|d1P x₁ x₂ x₃| / rawP x₁ x₂ x₃)) * (rawP x₁ x₂ x₃) ^ (-t) := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              norm_rawP_cpow, norm_rawP_cpow_sub_one, hrpow]
            ring
    _ ≤ (rawP x₁ x₂ x₃) ^ (-t) + ‖zExp t s‖ * 2 * (rawP x₁ x₂ x₃) ^ (-t) := by
            gcongr
    _ = (1 + 2 * ‖zExp t s‖) * (rawP x₁ x₂ x₃) ^ (-t) := by ring

lemma norm_d2f1_le (t s x₁ x₂ x₃ : ℝ) :
    ‖d2f1 t s x₁ x₂ x₃‖ ≤
      2 * ‖zExp t s‖ * |x₁| * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) * (rawP x₁ x₂ x₃) ^ (-t) := by
  unfold d2f1
  have hPpos := rawP_pos x₁ x₂ x₃
  have hrpow : (rawP x₁ x₂ x₃) ^ (-t - 1) = (rawP x₁ x₂ x₃) ^ (-t) / rawP x₁ x₂ x₃ := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hPpos]; ring_nf
  have hbd2 : |d2P x₁ x₂ x₃| / rawP x₁ x₂ x₃ ≤ 2 * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    calc |d2P x₁ x₂ x₃| / rawP x₁ x₂ x₃
        ≤ 2 * |x₂| / (1 + x₂ ^ 2) := abs_d2P_div_rawP x₁ x₂ x₃
      _ = 2 * (|x₂| / (1 + x₂ ^ 2)) := by ring
      _ ≤ 2 * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) := by
            gcongr; exact abs_div_one_add_sq_le_rpow x₂
  calc ‖(x₁ : ℂ) * (zExp t s * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 1) * (d2P x₁ x₂ x₃ : ℂ))‖
      = ‖zExp t s‖ * |x₁| * (|d2P x₁ x₂ x₃| / rawP x₁ x₂ x₃) * (rawP x₁ x₂ x₃) ^ (-t) := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            norm_rawP_cpow_sub_one, hrpow]
          ring
    _ ≤ ‖zExp t s‖ * |x₁| * (2 * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ))) * (rawP x₁ x₂ x₃) ^ (-t) := by
          gcongr
    _ = 2 * ‖zExp t s‖ * |x₁| * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) * (rawP x₁ x₂ x₃) ^ (-t) := by ring

lemma norm_d12f1_le (t s x₁ x₂ x₃ : ℝ) :
    ‖d12f1 t s x₁ x₂ x₃‖ ≤
      (6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) *
        (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) * (rawP x₁ x₂ x₃) ^ (-t) := by
  unfold d12f1
  have hPpos := rawP_pos x₁ x₂ x₃
  have hrpow1 : (rawP x₁ x₂ x₃) ^ (-t - 1) = (rawP x₁ x₂ x₃) ^ (-t) / rawP x₁ x₂ x₃ := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hPpos]; ring_nf
  have hrpow2 : (rawP x₁ x₂ x₃) ^ (-t - 2) = (rawP x₁ x₂ x₃) ^ (-t) / (rawP x₁ x₂ x₃) ^ 2 := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast (rawP x₁ x₂ x₃) 2, ← Real.rpow_neg hPpos.le,
      ← Real.rpow_add hPpos]
    norm_num; ring_nf
  have hbd2 : |d2P x₁ x₂ x₃| / rawP x₁ x₂ x₃ ≤ 2 * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    calc |d2P x₁ x₂ x₃| / rawP x₁ x₂ x₃
        ≤ 2 * (|x₂| / (1 + x₂ ^ 2)) := by
            simpa [mul_div_assoc] using abs_d2P_div_rawP x₁ x₂ x₃
      _ ≤ 2 * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) := by gcongr; exact abs_div_one_add_sq_le_rpow x₂
  have hbd1 : |x₁| * (|d1P x₁ x₂ x₃| / rawP x₁ x₂ x₃) ≤ 2 := by
    calc |x₁| * (|d1P x₁ x₂ x₃| / rawP x₁ x₂ x₃)
        ≤ |x₁| * (2 * |x₁| / (1 + x₁ ^ 2)) :=
            mul_le_mul_of_nonneg_left (abs_d1P_div_rawP x₁ x₂ x₃) (abs_nonneg x₁)
      _ = 2 * (x₁ ^ 2 / (1 + x₁ ^ 2)) := by rw [← sq_abs]; ring
      _ ≤ 2 * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = 2 := mul_one 2
  have hbd12 : |x₁| * (|d12P x₁ x₂| / rawP x₁ x₂ x₃) ≤ 4 * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    calc |x₁| * (|d12P x₁ x₂| / rawP x₁ x₂ x₃)
        ≤ |x₁| * (4 * |x₁| * |x₂| / ((1 + x₁ ^ 2) * (1 + x₂ ^ 2))) :=
            mul_le_mul_of_nonneg_left (abs_d12P_div_rawP x₁ x₂ x₃) (abs_nonneg x₁)
      _ = 4 * (x₁ ^ 2 / (1 + x₁ ^ 2)) * (|x₂| / (1 + x₂ ^ 2)) := by
            have h1 : (1 : ℝ) + x₁ ^ 2 ≠ 0 := by positivity
            have h2 : (1 : ℝ) + x₂ ^ 2 ≠ 0 := by positivity
            rw [← sq_abs x₁]; field_simp
      _ ≤ 4 * 1 * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) := by
            gcongr
            · rw [div_le_one (by positivity)]; linarith
            · exact abs_div_one_add_sq_le_rpow x₂
      _ = 4 * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) := by ring
  have ht1 : ‖zExp t s * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 1) * (d2P x₁ x₂ x₃ : ℂ)‖ ≤
      2 * ‖zExp t s‖ * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) * (rawP x₁ x₂ x₃) ^ (-t) := by
    calc ‖zExp t s * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 1) * (d2P x₁ x₂ x₃ : ℂ)‖
        = ‖zExp t s‖ * (|d2P x₁ x₂ x₃| / rawP x₁ x₂ x₃) * (rawP x₁ x₂ x₃) ^ (-t) := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              norm_rawP_cpow_sub_one, hrpow1]; ring
      _ ≤ ‖zExp t s‖ * (2 * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ))) * (rawP x₁ x₂ x₃) ^ (-t) := by gcongr
      _ = 2 * ‖zExp t s‖ * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) * (rawP x₁ x₂ x₃) ^ (-t) := by ring
  have ht2 : ‖(x₁ : ℂ) * (zExp t s * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 1) * (d12P x₁ x₂ : ℂ))‖ ≤
      4 * ‖zExp t s‖ * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) * (rawP x₁ x₂ x₃) ^ (-t) := by
    calc ‖(x₁ : ℂ) * (zExp t s * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 1) * (d12P x₁ x₂ : ℂ))‖
        = ‖zExp t s‖ * (|x₁| * (|d12P x₁ x₂| / rawP x₁ x₂ x₃)) * (rawP x₁ x₂ x₃) ^ (-t) := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              norm_rawP_cpow_sub_one, hrpow1]; ring
      _ ≤ ‖zExp t s‖ * (4 * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ))) * (rawP x₁ x₂ x₃) ^ (-t) := by gcongr
      _ = 4 * ‖zExp t s‖ * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) * (rawP x₁ x₂ x₃) ^ (-t) := by ring
  have ht3 : ‖(x₁ : ℂ) * (zExp t s * (zExp t s - 1) * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 2) *
      (d1P x₁ x₂ x₃ : ℂ) * (d2P x₁ x₂ x₃ : ℂ))‖ ≤
      4 * ‖zExp t s‖ * ‖zExp t s - 1‖ * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) * (rawP x₁ x₂ x₃) ^ (-t)
      := by
    calc ‖(x₁ : ℂ) * (zExp t s * (zExp t s - 1) * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 2) *
            (d1P x₁ x₂ x₃ : ℂ) * (d2P x₁ x₂ x₃ : ℂ))‖
        = ‖zExp t s‖ * ‖zExp t s - 1‖ *
            ((|x₁| * (|d1P x₁ x₂ x₃| / rawP x₁ x₂ x₃)) * (|d2P x₁ x₂ x₃| / rawP x₁ x₂ x₃)) *
            (rawP x₁ x₂ x₃) ^ (-t) := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              norm_rawP_cpow_sub_two, hrpow2]; ring
      _ ≤ ‖zExp t s‖ * ‖zExp t s - 1‖ * (2 * (2 * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)))) *
            (rawP x₁ x₂ x₃) ^ (-t) := by gcongr
      _ = 4 * ‖zExp t s‖ * ‖zExp t s - 1‖ * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) *
            (rawP x₁ x₂ x₃) ^ (-t) := by ring
  have htr : ‖zExp t s * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 1) * (d2P x₁ x₂ x₃ : ℂ) +
      (x₁ : ℂ) * (zExp t s * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 1) * (d12P x₁ x₂ : ℂ) +
        zExp t s * (zExp t s - 1) * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 2) *
          (d1P x₁ x₂ x₃ : ℂ) * (d2P x₁ x₂ x₃ : ℂ))‖ ≤
      ‖zExp t s * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 1) * (d2P x₁ x₂ x₃ : ℂ)‖ +
        (‖(x₁ : ℂ) * (zExp t s * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 1) * (d12P x₁ x₂ : ℂ))‖ +
          ‖(x₁ : ℂ) * (zExp t s * (zExp t s - 1) * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 2) *
            (d1P x₁ x₂ x₃ : ℂ) * (d2P x₁ x₂ x₃ : ℂ))‖) := by
    rw [mul_add]
    linarith [norm_add_le
      (zExp t s * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 1) * (d2P x₁ x₂ x₃ : ℂ))
      ((x₁ : ℂ) * (zExp t s * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 1) * (d12P x₁ x₂ : ℂ)) +
        (x₁ : ℂ) * (zExp t s * (zExp t s - 1) * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 2) *
          (d1P x₁ x₂ x₃ : ℂ) * (d2P x₁ x₂ x₃ : ℂ))),
      norm_add_le
        ((x₁ : ℂ) * (zExp t s * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 1) * (d12P x₁ x₂ : ℂ)))
        ((x₁ : ℂ) * (zExp t s * (zExp t s - 1) * (rawP x₁ x₂ x₃ : ℂ) ^ (zExp t s - 2) *
          (d1P x₁ x₂ x₃ : ℂ) * (d2P x₁ x₂ x₃ : ℂ)))]
  linarith [htr, ht1, ht2, ht3]

/-! ### Section 4: 1D Regularized Oscillatory Integral `reg1D`, `H1`, `J1`, `g1`, and Sufficiency -/

/-- 1D oscillatory factor `e^{-i ξ x}`. -/
noncomputable def osc (ξ x : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((ξ * x : ℝ) : ℂ))

/-- Antiderivative multiplier `(-i ξ)⁻¹` for `osc ξ`. -/
noncomputable def oscC (ξ : ℝ) : ℂ :=
  (-Complex.I * (ξ : ℂ))⁻¹

lemma osc_eq_mul_I (ξ x : ℝ) : osc ξ x = Complex.exp ((-(ξ * x) : ℝ) * Complex.I) := by
  unfold osc; congr 1; push_cast; ring

lemma norm_osc (ξ x : ℝ) : ‖osc ξ x‖ = 1 := by
  rw [osc_eq_mul_I, Complex.norm_exp_ofReal_mul_I]

lemma norm_oscC (ξ : ℝ) : ‖oscC ξ‖ = |ξ|⁻¹ := by
  unfold oscC
  rw [norm_inv, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

lemma continuous_osc_x (ξ : ℝ) : Continuous (fun x : ℝ => osc ξ x) := by
  unfold osc; fun_prop

lemma continuous_osc_xi (x : ℝ) : Continuous (fun ξ : ℝ => osc ξ x) := by
  unfold osc; fun_prop

lemma osc_mul_inner (x ξ : R3) :
    osc (ξ 0) (x 0) * osc (ξ 1) (x 1) * osc (ξ 2) (x 2) =
      Complex.exp (-Complex.I * ((@inner ℝ _ _ x ξ : ℝ) : ℂ)) := by
  unfold osc
  rw [← Complex.exp_add, ← Complex.exp_add, inner_R3]
  congr 1
  push_cast
  ring

lemma hasDerivAt_oscC_mul_osc (ξ x : ℝ) (hξ : ξ ≠ 0) :
    HasDerivAt (fun y : ℝ => oscC ξ * osc ξ y) (osc ξ x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -Complex.I * ((ξ * y : ℝ) : ℂ))
      (-Complex.I * (ξ : ℂ)) x := by
    have hr : HasDerivAt (fun y : ℝ => ξ * y) ξ x := by
      simpa using (hasDerivAt_id x).const_mul ξ
    exact hr.ofReal_comp.const_mul (-Complex.I)
  have h2 : HasDerivAt (fun y : ℝ => osc ξ y) (osc ξ x * (-Complex.I * (ξ : ℂ))) x :=
    h1.cexp
  have h3 := h2.const_mul (oscC ξ)
  refine h3.congr_deriv ?_
  have hne : -Complex.I * (ξ : ℂ) ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hξ)
  unfold oscC
  calc (-Complex.I * (ξ : ℂ))⁻¹ * (osc ξ x * (-Complex.I * (ξ : ℂ)))
      = osc ξ x * ((-Complex.I * (ξ : ℂ))⁻¹ * (-Complex.I * (ξ : ℂ))) := by ring
    _ = osc ξ x * 1 := by rw [inv_mul_cancel₀ hne]
    _ = osc ξ x := mul_one _

/-- 1D integration by parts on `[a, b]` against `osc ξ`. -/
lemma ibp_osc_interval {ξ a b : ℝ} (hξ : ξ ≠ 0) (hab : a ≤ b) {u u' : ℝ → ℂ}
    (hderiv : ∀ x, HasDerivAt u (u' x) x) (hu : Continuous u) (hu' : Continuous u') :
    ∫ x in a..b, osc ξ x * u x =
      oscC ξ * (osc ξ b * u b - osc ξ a * u a - ∫ x in a..b, osc ξ x * u' x) := by
  have hF : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y => oscC ξ * osc ξ y * u y)
        (osc ξ x * u x + oscC ξ * (osc ξ x * u' x)) x := by
    intro x _
    have hmul := (hasDerivAt_oscC_mul_osc ξ x hξ).mul (hderiv x)
    exact hmul.congr_deriv (by ring)
  have hint1 : IntervalIntegrable (fun x => osc ξ x * u x) volume a b :=
    ((continuous_osc_x ξ).mul hu).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun x => oscC ξ * (osc ξ x * u' x)) volume a b :=
    (continuous_const.mul ((continuous_osc_x ξ).mul hu')).intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  have _ := hab
  linear_combination hftc

/-- 1D regularized oscillatory integral with cutoff `R > 0`. -/
noncomputable def reg1D (ξ R : ℝ) (u u' : ℝ → ℂ) : ℂ :=
  (∫ x in Icc (-R) R, osc ξ x * u x) +
    oscC ξ * (osc ξ (-R) * u (-R) - osc ξ R * u R -
      (∫ x in Ioi R, osc ξ x * u' x) - (∫ x in Iio (-R), osc ξ x * u' x))

/-- Exact decomposition of the truncated integral `∫_{[-M, M]} osc ξ x * u x` via `reg1D`. -/
lemma trunc1D_eq_reg1D {ξ R M : ℝ} (hξ : ξ ≠ 0) (hR : 0 < R) (hRM : R ≤ M)
    {u u' : ℝ → ℂ} (hderiv : ∀ x, HasDerivAt u (u' x) x)
    (hu : Continuous u) (hu' : Continuous u') (hu'_int : Integrable u' volume) :
    ∫ x in Icc (-M) M, osc ξ x * u x =
      reg1D ξ R u u' +
        oscC ξ * (osc ξ M * u M - osc ξ (-M) * u (-M) +
          (∫ x in Ioi M, osc ξ x * u' x) + (∫ x in Iio (-M), osc ξ x * u' x)) := by
  have hc1 : Continuous (fun x => osc ξ x * u x) := (continuous_osc_x ξ).mul hu
  have hc2 : Continuous (fun x => osc ξ x * u' x) := (continuous_osc_x ξ).mul hu'
  have hint_osc_u' : Integrable (fun x => osc ξ x * u' x) volume := by
    refine hu'_int.norm.mono' hc2.aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_mul, norm_osc, one_mul]
  have hM : ∫ x in Icc (-M) M, osc ξ x * u x = ∫ x in (-M)..M, osc ξ x * u x := by
    rw [MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      intervalIntegral.integral_of_le (by linarith)]
  have hR_eq : ∫ x in Icc (-R) R, osc ξ x * u x = ∫ x in (-R)..R, osc ξ x * u x := by
    rw [MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      intervalIntegral.integral_of_le (by linarith)]
  have hsplit : ∫ x in (-M)..M, osc ξ x * u x =
      (∫ x in (-M)..(-R), osc ξ x * u x) + (∫ x in (-R)..R, osc ξ x * u x) +
        (∫ x in R..M, osc ξ x * u x) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hc1.intervalIntegrable (μ := volume) (-M) (-R))
      (hc1.intervalIntegrable (μ := volume) (-R) R)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hc1.intervalIntegrable (μ := volume) (-M) R)
      (hc1.intervalIntegrable (μ := volume) R M)).symm
    rw [h2, h1]
  have hright : ∫ x in R..M, osc ξ x * u x =
      oscC ξ * (osc ξ M * u M - osc ξ R * u R - ∫ x in R..M, osc ξ x * u' x) :=
    ibp_osc_interval hξ hRM hderiv hu hu'
  have hleft : ∫ x in (-M)..(-R), osc ξ x * u x =
      oscC ξ * (osc ξ (-R) * u (-R) - osc ξ (-M) * u (-M) - ∫ x in (-M)..(-R), osc ξ x * u' x) :=
    ibp_osc_interval hξ (by linarith) hderiv hu hu'
  have hIoi : ∫ x in Ioi R, osc ξ x * u' x =
      (∫ x in R..M, osc ξ x * u' x) + (∫ x in Ioi M, osc ξ x * u' x) := by
    have hunion : Ioi R = Ioc R M ∪ Ioi M := by
      ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro hx
        by_cases hle : x ≤ M
        · exact Or.inl ⟨hx, hle⟩
        · exact Or.inr (lt_of_not_ge hle)
      · rintro (⟨hx, _⟩ | hx)
        · exact hx
        · exact lt_of_le_of_lt hRM hx
    have hdisj : Disjoint (Ioc R M) (Ioi M) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [mem_Ioc, mem_Ioi] at hx1 hx2
      linarith
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      hint_osc_u'.integrableOn hint_osc_u'.integrableOn,
      intervalIntegral.integral_of_le hRM]
  have hIio : ∫ x in Iio (-R), osc ξ x * u' x =
      (∫ x in Iio (-M), osc ξ x * u' x) + (∫ x in (-M)..(-R), osc ξ x * u' x) := by
    have hunion : Iio (-R) = Iio (-M) ∪ Ico (-M) (-R) := by
      ext x; simp only [mem_Iio, mem_union, mem_Ico]
      constructor
      · intro hx
        by_cases hlt : x < -M
        · exact Or.inl hlt
        · exact Or.inr ⟨le_of_not_gt hlt, hx⟩
      · rintro (hx | ⟨_, hx⟩)
        · linarith
        · exact hx
    have hdisj : Disjoint (Iio (-M)) (Ico (-M) (-R)) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [mem_Iio, mem_Ico] at hx1 hx2
      linarith
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ico
      hint_osc_u'.integrableOn hint_osc_u'.integrableOn,
      MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc,
      intervalIntegral.integral_of_le (by linarith)]
  rw [hM, hsplit, hright, hleft]
  unfold reg1D
  rw [hR_eq, hIoi, hIio]
  ring

/-- Tail integral `∫_{Ioi (n + 1)} g` tends to `0` for `g ∈ L¹`. -/
lemma tendsto_setIntegral_Ioi_zero {g : ℝ → ℂ} (hg : Integrable g volume) :
    Tendsto (fun n : ℕ => ∫ x in Ioi ((n : ℝ) + 1), g x) atTop (nhds 0) := by
  have hrew : (fun n : ℕ => ∫ x in Ioi ((n : ℝ) + 1), g x) =
      fun n : ℕ => ∫ x : ℝ, (Ioi ((n : ℝ) + 1)).indicator g x := by
    funext n; rw [MeasureTheory.integral_indicator measurableSet_Ioi]
  rw [hrew]
  have hlim : ∫ x : ℝ, (0 : ℂ) = 0 := MeasureTheory.integral_zero ℝ ℂ
  rw [← hlim]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x => ‖g x‖) ?_ hg.norm ?_ ?_
  · intro n; exact hg.aestronglyMeasurable.indicator measurableSet_Ioi
  · intro n
    filter_upwards with x
    by_cases hx : x ∈ Ioi ((n : ℝ) + 1)
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  · filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt x
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hnot : x ∉ Ioi ((n : ℝ) + 1) := by
      simp only [mem_Ioi, not_lt]
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    simp [Set.indicator_of_notMem hnot]

/-- Tail integral `∫_{Iio (-(n + 1))} g` tends to `0` for `g ∈ L¹`. -/
lemma tendsto_setIntegral_Iio_zero {g : ℝ → ℂ} (hg : Integrable g volume) :
    Tendsto (fun n : ℕ => ∫ x in Iio (-((n : ℝ) + 1)), g x) atTop (nhds 0) := by
  have hrew : (fun n : ℕ => ∫ x in Iio (-((n : ℝ) + 1)), g x) =
      fun n : ℕ => ∫ x : ℝ, (Iio (-((n : ℝ) + 1))).indicator g x := by
    funext n; rw [MeasureTheory.integral_indicator measurableSet_Iio]
  rw [hrew]
  have hlim : ∫ x : ℝ, (0 : ℂ) = 0 := MeasureTheory.integral_zero ℝ ℂ
  rw [← hlim]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x => ‖g x‖) ?_ hg.norm ?_ ?_
  · intro n; exact hg.aestronglyMeasurable.indicator measurableSet_Iio
  · intro n
    filter_upwards with x
    by_cases hx : x ∈ Iio (-((n : ℝ) + 1))
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
  · filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (-x)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hnot : x ∉ Iio (-((n : ℝ) + 1)) := by
      simp only [mem_Iio, not_lt]
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    rw [Set.indicator_of_notMem hnot]

/-- Sequence convergence `∫_{Icc (-(n+1)) (n+1)} osc ξ x * u x → reg1D ξ R u u'`. -/
lemma tendsto_trunc1D_nat {ξ R : ℝ} (hξ : ξ ≠ 0) (hR : 0 < R)
    {u u' : ℝ → ℂ} (hderiv : ∀ x, HasDerivAt u (u' x) x)
    (hu : Continuous u) (hu' : Continuous u') (hu'_int : Integrable u' volume)
    (hu_top : Tendsto u atTop (nhds 0)) (hu_bot : Tendsto u atBot (nhds 0)) :
    Tendsto (fun n : ℕ => ∫ x in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), osc ξ x * u x)
      atTop (nhds (reg1D ξ R u u')) := by
  have hint_osc : Integrable (fun x => osc ξ x * u' x) volume := by
    refine hu'_int.norm.mono' ((continuous_osc_x ξ).mul hu').aestronglyMeasurable ?_
    filter_upwards with x; rw [norm_mul, norm_osc, one_mul]
  have hcast : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  have hcast_neg : Tendsto (fun n : ℕ => -((n : ℝ) + 1)) atTop atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hcast
  have h1 : Tendsto (fun n : ℕ => osc ξ ((n : ℝ) + 1) * u ((n : ℝ) + 1)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun n : ℕ => ‖osc ξ ((n : ℝ) + 1) * u ((n : ℝ) + 1)‖) =
        fun n : ℕ => ‖u ((n : ℝ) + 1)‖ := by
      funext n; rw [norm_mul, norm_osc, one_mul]
    rw [hnorm]
    exact (tendsto_zero_iff_norm_tendsto_zero.mp hu_top).comp hcast
  have h2 : Tendsto (fun n : ℕ => osc ξ (-((n : ℝ) + 1)) * u (-((n : ℝ) + 1))) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun n : ℕ => ‖osc ξ (-((n : ℝ) + 1)) * u (-((n : ℝ) + 1))‖) =
        fun n : ℕ => ‖u (-((n : ℝ) + 1))‖ := by
      funext n; rw [norm_mul, norm_osc, one_mul]
    rw [hnorm]
    exact (tendsto_zero_iff_norm_tendsto_zero.mp hu_bot).comp hcast_neg
  have h3 := tendsto_setIntegral_Ioi_zero hint_osc
  have h4 := tendsto_setIntegral_Iio_zero hint_osc
  have hrem : Tendsto (fun n : ℕ =>
      reg1D ξ R u u' +
        oscC ξ * (osc ξ ((n : ℝ) + 1) * u ((n : ℝ) + 1) -
          osc ξ (-((n : ℝ) + 1)) * u (-((n : ℝ) + 1)) +
          (∫ x in Ioi ((n : ℝ) + 1), osc ξ x * u' x) +
          (∫ x in Iio (-((n : ℝ) + 1)), osc ξ x * u' x)))
      atTop (nhds (reg1D ξ R u u')) := by
    have h := (tendsto_const_nhds (x := reg1D ξ R u u')).add
      ((tendsto_const_nhds (x := oscC ξ)).mul (((h1.sub h2).add h3).add h4))
    simpa [sub_zero, add_zero, mul_zero] using h
  refine hrem.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt R
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hRM : R ≤ (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  exact (trunc1D_eq_reg1D hξ hR hRM hderiv hu hu' hu'_int).symm

/-- `reg1D ξ R u u'` is independent of the cutoff `R > 0`. -/
lemma reg1D_eq_of_pos {ξ R₁ R₂ : ℝ} (hξ : ξ ≠ 0) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    {u u' : ℝ → ℂ} (hderiv : ∀ x, HasDerivAt u (u' x) x)
    (hu : Continuous u) (hu' : Continuous u') (hu'_int : Integrable u' volume)
    (hu_top : Tendsto u atTop (nhds 0)) (hu_bot : Tendsto u atBot (nhds 0)) :
    reg1D ξ R₁ u u' = reg1D ξ R₂ u u' :=
  tendsto_nhds_unique
    (tendsto_trunc1D_nat hξ hR₁ hderiv hu hu' hu'_int hu_top hu_bot)
    (tendsto_trunc1D_nat hξ hR₂ hderiv hu hu' hu'_int hu_top hu_bot)

lemma tendsto_one_add_sq_half_sub_top (t : ℝ) (ht1 : (1 / 2 : ℝ) < t) :
    Tendsto (fun x : ℝ => (1 + x ^ 2) ^ ((1 / 2 : ℝ) - t)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => (1 : ℝ) + x ^ 2) atTop atTop :=
    Filter.tendsto_atTop_add_const_left atTop (1 : ℝ) (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  exact ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < t - 1 / 2)).comp h1).congr
    (fun x => by dsimp only [Function.comp_def]; congr 1; ring)

lemma tendsto_one_add_sq_half_sub_bot (t : ℝ) (ht1 : (1 / 2 : ℝ) < t) :
    Tendsto (fun x : ℝ => (1 + x ^ 2) ^ ((1 / 2 : ℝ) - t)) atBot (nhds 0) := by
  have h := (tendsto_one_add_sq_half_sub_top t ht1).comp Filter.tendsto_neg_atBot_atTop
  exact h.congr (fun x => by simp)

/-- Uniform sharp bound on both `reg1D ξ 1 u u'` and `∫_{[-M, M]} osc ξ x * u x` for any `u, u'`
with `‖u x‖ ≤ A (1 + x²)^(1/2 - t)` and `‖u' x‖ ≤ B (1 + x²)^(-t)`. -/
lemma norm_reg1D_le {t ξ A B : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1)
    (hξ : ξ ≠ 0) (hA : 0 ≤ A) (hB : 0 ≤ B) {u u' : ℝ → ℂ}
    (hderiv : ∀ x, HasDerivAt u (u' x) x) (hu : Continuous u) (hu' : Continuous u')
    (hbu : ∀ x, ‖u x‖ ≤ A * (1 + x ^ 2) ^ ((1 / 2 : ℝ) - t))
    (hbu' : ∀ x, ‖u' x‖ ≤ B * (1 + x ^ 2) ^ (-t)) :
    ‖reg1D ξ 1 u u'‖ ≤
      (A / (1 - t) + 2 * A + 2 * B / (2 * t - 1)) * |ξ| ^ (-(2 - 2 * t)) := by
  have hu'_int : Integrable u' volume := by
    refine ((integrable_one_add_sq_rpow t ht1).const_mul B).mono' hu'.aestronglyMeasurable ?_
    filter_upwards with x
    exact hbu' x
  have hu_top : Tendsto u atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun x => norm_nonneg _) hbu ?_
    simpa [mul_zero] using (tendsto_one_add_sq_half_sub_top t ht1).const_mul A
  have hu_bot : Tendsto u atBot (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun x => norm_nonneg _) hbu ?_
    simpa [mul_zero] using (tendsto_one_add_sq_half_sub_bot t ht1).const_mul A
  set R : ℝ := |ξ|⁻¹
  have hR : 0 < R := inv_pos.mpr (abs_pos.mpr hξ)
  rw [reg1D_eq_of_pos hξ zero_lt_one hR hderiv hu hu' hu'_int hu_top hu_bot]
  have hRpow : R ^ (2 - 2 * t) = |ξ| ^ (-(2 - 2 * t)) := by
    simp only [R, Real.inv_rpow (abs_nonneg ξ), Real.rpow_neg (abs_nonneg ξ)]
  have hRmul : R * R ^ (1 - 2 * t) = R ^ (2 - 2 * t) := by
    calc R * R ^ (1 - 2 * t) = R ^ (1 : ℝ) * R ^ (1 - 2 * t) := by rw [Real.rpow_one]
      _ = R ^ (2 - 2 * t) := by rw [← Real.rpow_add hR]; ring_nf
  have hbox : ‖∫ x in Icc (-R) R, osc ξ x * u x‖ ≤ (A / (1 - t)) * R ^ (2 - 2 * t) := by
    calc ‖∫ x in Icc (-R) R, osc ξ x * u x‖
        ≤ ∫ x in Icc (-R) R, ‖osc ξ x * u x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Icc (-R) R, A * (1 + x ^ 2) ^ ((1 / 2 : ℝ) - t) := by
            refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Icc ?_
            · exact ((continuous_osc_x ξ).mul hu).norm.integrableOn_Icc
            · exact (continuous_const.mul (Continuous.rpow_const (by fun_prop)
                (fun x => Or.inl (by positivity)))).integrableOn_Icc
            · intro x _; rw [norm_mul, norm_osc, one_mul]; exact hbu x
      _ = A * ∫ x in Icc (-R) R, (1 + x ^ 2) ^ ((1 / 2 : ℝ) - t) :=
            MeasureTheory.integral_const_mul _ _
      _ ≤ A * (R ^ (2 - 2 * t) / (1 - t)) := by
            gcongr; exact integral_Icc_one_add_sq_half_sub_le t R ht1 ht2 hR
      _ = (A / (1 - t)) * R ^ (2 - 2 * t) := by ring
  have hbdyR : ‖osc ξ R * u R‖ ≤ A * R ^ (1 - 2 * t) := by
    rw [norm_mul, norm_osc, one_mul]
    calc ‖u R‖ ≤ A * (1 + R ^ 2) ^ ((1 / 2 : ℝ) - t) := hbu R
      _ ≤ A * (|R| ^ (2 * ((1 / 2 : ℝ) - t))) := by
            gcongr; exact rpow_one_add_sq_le_abs R _ hR.ne' (by linarith)
      _ = A * R ^ (1 - 2 * t) := by rw [abs_of_pos hR]; congr 2; ring
  have hbdyNR : ‖osc ξ (-R) * u (-R)‖ ≤ A * R ^ (1 - 2 * t) := by
    rw [norm_mul, norm_osc, one_mul]
    calc ‖u (-R)‖ ≤ A * (1 + (-R) ^ 2) ^ ((1 / 2 : ℝ) - t) := hbu (-R)
      _ = A * (1 + R ^ 2) ^ ((1 / 2 : ℝ) - t) := by rw [neg_sq]
      _ ≤ A * R ^ (1 - 2 * t) := by
            have := rpow_one_add_sq_le_abs R ((1 / 2 : ℝ) - t) hR.ne' (by linarith)
            rw [abs_of_pos hR] at this
            have hexp : 2 * ((1 / 2 : ℝ) - t) = 1 - 2 * t := by ring
            rw [hexp] at this; gcongr
  have hIoi : ‖∫ x in Ioi R, osc ξ x * u' x‖ ≤ (B / (2 * t - 1)) * R ^ (1 - 2 * t) := by
    have hint_osc : Integrable (fun x => osc ξ x * u' x) volume := by
      refine hu'_int.norm.mono' ((continuous_osc_x ξ).mul hu').aestronglyMeasurable ?_
      filter_upwards with x; rw [norm_mul, norm_osc, one_mul]
    calc ‖∫ x in Ioi R, osc ξ x * u' x‖
        ≤ ∫ x in Ioi R, ‖osc ξ x * u' x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi R, B * (1 + x ^ 2) ^ (-t) := by
            refine MeasureTheory.setIntegral_mono_on hint_osc.norm.integrableOn
              ((integrable_one_add_sq_rpow t ht1).const_mul B).integrableOn measurableSet_Ioi ?_
            intro x _; rw [norm_mul, norm_osc, one_mul]; exact hbu' x
      _ = B * ∫ x in Ioi R, (1 + x ^ 2) ^ (-t) := MeasureTheory.integral_const_mul _ _
      _ ≤ B * (R ^ (1 - 2 * t) / (2 * t - 1)) := by
            gcongr; exact integral_Ioi_one_add_sq_le t R ht1 hR
      _ = (B / (2 * t - 1)) * R ^ (1 - 2 * t) := by ring
  have hIio : ‖∫ x in Iio (-R), osc ξ x * u' x‖ ≤ (B / (2 * t - 1)) * R ^ (1 - 2 * t) := by
    have hint_osc : Integrable (fun x => osc ξ x * u' x) volume := by
      refine hu'_int.norm.mono' ((continuous_osc_x ξ).mul hu').aestronglyMeasurable ?_
      filter_upwards with x; rw [norm_mul, norm_osc, one_mul]
    calc ‖∫ x in Iio (-R), osc ξ x * u' x‖
        ≤ ∫ x in Iio (-R), ‖osc ξ x * u' x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Iio (-R), B * (1 + x ^ 2) ^ (-t) := by
            refine MeasureTheory.setIntegral_mono_on hint_osc.norm.integrableOn
              ((integrable_one_add_sq_rpow t ht1).const_mul B).integrableOn measurableSet_Iio ?_
            intro x _; rw [norm_mul, norm_osc, one_mul]; exact hbu' x
      _ = B * ∫ x in Iio (-R), (1 + x ^ 2) ^ (-t) := MeasureTheory.integral_const_mul _ _
      _ ≤ B * (R ^ (1 - 2 * t) / (2 * t - 1)) := by
            gcongr; exact integral_Iio_one_add_sq_le t R ht1 hR
      _ = (B / (2 * t - 1)) * R ^ (1 - 2 * t) := by ring
  unfold reg1D
  have htail : ‖oscC ξ * (osc ξ (-R) * u (-R) - osc ξ R * u R -
      (∫ x in Ioi R, osc ξ x * u' x) - (∫ x in Iio (-R), osc ξ x * u' x))‖ ≤
      R * (2 * A * R ^ (1 - 2 * t) + 2 * (B / (2 * t - 1)) * R ^ (1 - 2 * t)) := by
    rw [norm_mul, norm_oscC]
    refine mul_le_mul_of_nonneg_left ?_ hR.le
    have htri : ‖osc ξ (-R) * u (-R) - osc ξ R * u R -
        (∫ x in Ioi R, osc ξ x * u' x) - (∫ x in Iio (-R), osc ξ x * u' x)‖ ≤
        ‖osc ξ (-R) * u (-R)‖ + ‖osc ξ R * u R‖ +
          ‖∫ x in Ioi R, osc ξ x * u' x‖ + ‖∫ x in Iio (-R), osc ξ x * u' x‖ := by
      have s1 := norm_sub_le (osc ξ (-R) * u (-R) - osc ξ R * u R -
        (∫ x in Ioi R, osc ξ x * u' x)) (∫ x in Iio (-R), osc ξ x * u' x)
      have s2 := norm_sub_le (osc ξ (-R) * u (-R) - osc ξ R * u R)
        (∫ x in Ioi R, osc ξ x * u' x)
      have s3 := norm_sub_le (osc ξ (-R) * u (-R)) (osc ξ R * u R)
      linarith
    linarith
  have htotal : ‖(∫ x in Icc (-R) R, osc ξ x * u x) +
      oscC ξ * (osc ξ (-R) * u (-R) - osc ξ R * u R -
        (∫ x in Ioi R, osc ξ x * u' x) - (∫ x in Iio (-R), osc ξ x * u' x))‖ ≤
      (A / (1 - t)) * R ^ (2 - 2 * t) +
        R * (2 * A * R ^ (1 - 2 * t) + 2 * (B / (2 * t - 1)) * R ^ (1 - 2 * t)) :=
    le_trans (norm_add_le _ _) (add_le_add hbox htail)
  rw [← hRpow]
  calc _ ≤ (A / (1 - t)) * R ^ (2 - 2 * t) +
        R * (2 * A * R ^ (1 - 2 * t) + 2 * (B / (2 * t - 1)) * R ^ (1 - 2 * t)) := htotal
    _ = (A / (1 - t)) * R ^ (2 - 2 * t) +
        (2 * A + 2 * B / (2 * t - 1)) * (R * R ^ (1 - 2 * t)) := by ring
    _ = (A / (1 - t) + 2 * A + 2 * B / (2 * t - 1)) * R ^ (2 - 2 * t) := by
        rw [hRmul]; ring

/-- Uniform sharp bound on the truncated integral `∫_{[-M, M]} osc ξ x * u x` for ALL `M > 0`. -/
lemma norm_trunc1D_le {t ξ M A B : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1)
    (hξ : ξ ≠ 0) (hM : 0 < M) (hA : 0 ≤ A) (hB : 0 ≤ B) {u u' : ℝ → ℂ}
    (hderiv : ∀ x, HasDerivAt u (u' x) x) (hu : Continuous u) (hu' : Continuous u')
    (hbu : ∀ x, ‖u x‖ ≤ A * (1 + x ^ 2) ^ ((1 / 2 : ℝ) - t))
    (hbu' : ∀ x, ‖u' x‖ ≤ B * (1 + x ^ 2) ^ (-t)) :
    ‖∫ x in Icc (-M) M, osc ξ x * u x‖ ≤
      (A / (1 - t) + 4 * A + 4 * B / (2 * t - 1)) * |ξ| ^ (-(2 - 2 * t)) := by
  set R : ℝ := |ξ|⁻¹
  have hR : 0 < R := inv_pos.mpr (abs_pos.mpr hξ)
  have hRpow : R ^ (2 - 2 * t) = |ξ| ^ (-(2 - 2 * t)) := by
    simp only [R, Real.inv_rpow (abs_nonneg ξ), Real.rpow_neg (abs_nonneg ξ)]
  have hRmul : R * R ^ (1 - 2 * t) = R ^ (2 - 2 * t) := by
    calc R * R ^ (1 - 2 * t) = R ^ (1 : ℝ) * R ^ (1 - 2 * t) := by rw [Real.rpow_one]
      _ = R ^ (2 - 2 * t) := by rw [← Real.rpow_add hR]; ring_nf
  by_cases hMR : M ≤ R
  · have hsub : Icc (-M) M ⊆ Icc (-R) R := Icc_subset_Icc (by linarith) hMR
    have hbox : ‖∫ x in Icc (-M) M, osc ξ x * u x‖ ≤ (A / (1 - t)) * R ^ (2 - 2 * t) := by
      calc ‖∫ x in Icc (-M) M, osc ξ x * u x‖
          ≤ ∫ x in Icc (-M) M, ‖osc ξ x * u x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in Icc (-M) M, A * (1 + x ^ 2) ^ ((1 / 2 : ℝ) - t) := by
              refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Icc ?_
              · exact ((continuous_osc_x ξ).mul hu).norm.integrableOn_Icc
              · exact (continuous_const.mul (Continuous.rpow_const (by fun_prop)
                  (fun x => Or.inl (by positivity)))).integrableOn_Icc
              · intro x _; rw [norm_mul, norm_osc, one_mul]; exact hbu x
        _ ≤ ∫ x in Icc (-R) R, A * (1 + x ^ 2) ^ ((1 / 2 : ℝ) - t) := by
              refine MeasureTheory.setIntegral_mono_set ?_ ?_ hsub.eventuallyLE
              · exact (continuous_const.mul (Continuous.rpow_const (by fun_prop)
                  (fun x => Or.inl (by positivity)))).integrableOn_Icc
              · filter_upwards with x; positivity
        _ = A * ∫ x in Icc (-R) R, (1 + x ^ 2) ^ ((1 / 2 : ℝ) - t) :=
              MeasureTheory.integral_const_mul _ _
        _ ≤ A * (R ^ (2 - 2 * t) / (1 - t)) := by
              gcongr; exact integral_Icc_one_add_sq_half_sub_le t R ht1 ht2 hR
        _ = (A / (1 - t)) * R ^ (2 - 2 * t) := by ring
    have hextra : 0 ≤ (4 * A + 4 * B / (2 * t - 1)) * R ^ (2 - 2 * t) := by
      have hpos : 0 < 2 * t - 1 := by linarith
      positivity
    rw [← hRpow]; linarith
  · push Not at hMR
    have hu'_int : Integrable u' volume := by
      refine ((integrable_one_add_sq_rpow t ht1).const_mul B).mono' hu'.aestronglyMeasurable ?_
      filter_upwards with x; exact hbu' x
    have hu_top : Tendsto u atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun x => norm_nonneg _) hbu ?_
      simpa [mul_zero] using (tendsto_one_add_sq_half_sub_top t ht1).const_mul A
    have hu_bot : Tendsto u atBot (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun x => norm_nonneg _) hbu ?_
      simpa [mul_zero] using (tendsto_one_add_sq_half_sub_bot t ht1).const_mul A
    rw [trunc1D_eq_reg1D hξ hR hMR.le hderiv hu hu' hu'_int]
    have hreg : ‖reg1D ξ R u u'‖ ≤
        (A / (1 - t) + 2 * A + 2 * B / (2 * t - 1)) * R ^ (2 - 2 * t) := by
      rw [reg1D_eq_of_pos hξ hR zero_lt_one hderiv hu hu' hu'_int hu_top hu_bot, hRpow]
      exact norm_reg1D_le ht1 ht2 hξ hA hB hderiv hu hu' hbu hbu'
    have hMpow : M ^ (1 - 2 * t) ≤ R ^ (1 - 2 * t) :=
      Real.rpow_le_rpow_of_nonpos hR hMR.le (by linarith)
    have hbdyM : ‖osc ξ M * u M‖ ≤ A * R ^ (1 - 2 * t) := by
      rw [norm_mul, norm_osc, one_mul]
      calc ‖u M‖ ≤ A * (1 + M ^ 2) ^ ((1 / 2 : ℝ) - t) := hbu M
        _ ≤ A * M ^ (1 - 2 * t) := by
              have h := rpow_one_add_sq_le_abs M ((1 / 2 : ℝ) - t) hM.ne' (by linarith)
              rw [abs_of_pos hM] at h
              have hexp : 2 * ((1 / 2 : ℝ) - t) = 1 - 2 * t := by ring
              rw [hexp] at h; gcongr
        _ ≤ A * R ^ (1 - 2 * t) := by gcongr
    have hbdyNM : ‖osc ξ (-M) * u (-M)‖ ≤ A * R ^ (1 - 2 * t) := by
      rw [norm_mul, norm_osc, one_mul]
      calc ‖u (-M)‖ ≤ A * (1 + (-M) ^ 2) ^ ((1 / 2 : ℝ) - t) := hbu (-M)
        _ = A * (1 + M ^ 2) ^ ((1 / 2 : ℝ) - t) := by rw [neg_sq]
        _ ≤ A * M ^ (1 - 2 * t) := by
              have h := rpow_one_add_sq_le_abs M ((1 / 2 : ℝ) - t) hM.ne' (by linarith)
              rw [abs_of_pos hM] at h
              have hexp : 2 * ((1 / 2 : ℝ) - t) = 1 - 2 * t := by ring
              rw [hexp] at h; gcongr
        _ ≤ A * R ^ (1 - 2 * t) := by gcongr
    have hint_osc : Integrable (fun x => osc ξ x * u' x) volume := by
      refine hu'_int.norm.mono' ((continuous_osc_x ξ).mul hu').aestronglyMeasurable ?_
      filter_upwards with x; rw [norm_mul, norm_osc, one_mul]
    have hIoiM : ‖∫ x in Ioi M, osc ξ x * u' x‖ ≤ (B / (2 * t - 1)) * R ^ (1 - 2 * t) := by
      calc ‖∫ x in Ioi M, osc ξ x * u' x‖
          ≤ ∫ x in Ioi M, ‖osc ξ x * u' x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ioi M, B * (1 + x ^ 2) ^ (-t) := by
              refine MeasureTheory.setIntegral_mono_on hint_osc.norm.integrableOn
                ((integrable_one_add_sq_rpow t ht1).const_mul B).integrableOn measurableSet_Ioi ?_
              intro x _; rw [norm_mul, norm_osc, one_mul]; exact hbu' x
        _ = B * ∫ x in Ioi M, (1 + x ^ 2) ^ (-t) := MeasureTheory.integral_const_mul _ _
        _ ≤ B * (M ^ (1 - 2 * t) / (2 * t - 1)) := by
              gcongr; exact integral_Ioi_one_add_sq_le t M ht1 hM
        _ ≤ B * (R ^ (1 - 2 * t) / (2 * t - 1)) := by
              gcongr; linarith
        _ = (B / (2 * t - 1)) * R ^ (1 - 2 * t) := by ring
    have hIioM : ‖∫ x in Iio (-M), osc ξ x * u' x‖ ≤ (B / (2 * t - 1)) * R ^ (1 - 2 * t) := by
      calc ‖∫ x in Iio (-M), osc ξ x * u' x‖
          ≤ ∫ x in Iio (-M), ‖osc ξ x * u' x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in Iio (-M), B * (1 + x ^ 2) ^ (-t) := by
              refine MeasureTheory.setIntegral_mono_on hint_osc.norm.integrableOn
                ((integrable_one_add_sq_rpow t ht1).const_mul B).integrableOn measurableSet_Iio ?_
              intro x _; rw [norm_mul, norm_osc, one_mul]; exact hbu' x
        _ = B * ∫ x in Iio (-M), (1 + x ^ 2) ^ (-t) := MeasureTheory.integral_const_mul _ _
        _ ≤ B * (M ^ (1 - 2 * t) / (2 * t - 1)) := by
              gcongr; exact integral_Iio_one_add_sq_le t M ht1 hM
        _ ≤ B * (R ^ (1 - 2 * t) / (2 * t - 1)) := by
              gcongr; linarith
        _ = (B / (2 * t - 1)) * R ^ (1 - 2 * t) := by ring
    have hrem : ‖oscC ξ * (osc ξ M * u M - osc ξ (-M) * u (-M) +
        (∫ x in Ioi M, osc ξ x * u' x) + (∫ x in Iio (-M), osc ξ x * u' x))‖ ≤
        (2 * A + 2 * B / (2 * t - 1)) * R ^ (2 - 2 * t) := by
      rw [norm_mul, norm_oscC]
      have htri : ‖osc ξ M * u M - osc ξ (-M) * u (-M) +
          (∫ x in Ioi M, osc ξ x * u' x) + (∫ x in Iio (-M), osc ξ x * u' x)‖ ≤
          ‖osc ξ M * u M‖ + ‖osc ξ (-M) * u (-M)‖ +
            ‖∫ x in Ioi M, osc ξ x * u' x‖ + ‖∫ x in Iio (-M), osc ξ x * u' x‖ := by
        have s1 := norm_add_le (osc ξ M * u M - osc ξ (-M) * u (-M) +
          (∫ x in Ioi M, osc ξ x * u' x)) (∫ x in Iio (-M), osc ξ x * u' x)
        have s2 := norm_add_le (osc ξ M * u M - osc ξ (-M) * u (-M))
          (∫ x in Ioi M, osc ξ x * u' x)
        have s3 := norm_sub_le (osc ξ M * u M) (osc ξ (-M) * u (-M))
        linarith
      calc R * ‖osc ξ M * u M - osc ξ (-M) * u (-M) +
            (∫ x in Ioi M, osc ξ x * u' x) + (∫ x in Iio (-M), osc ξ x * u' x)‖
          ≤ R * (2 * A * R ^ (1 - 2 * t) + 2 * (B / (2 * t - 1)) * R ^ (1 - 2 * t)) := by
              refine mul_le_mul_of_nonneg_left (by linarith) hR.le
        _ = (2 * A + 2 * B / (2 * t - 1)) * (R * R ^ (1 - 2 * t)) := by ring
        _ = (2 * A + 2 * B / (2 * t - 1)) * R ^ (2 - 2 * t) := by rw [hRmul]
    rw [← hRpow]
    calc ‖reg1D ξ R u u' +
            oscC ξ * (osc ξ M * u M - osc ξ (-M) * u (-M) +
              (∫ x in Ioi M, osc ξ x * u' x) + (∫ x in Iio (-M), osc ξ x * u' x))‖
        ≤ ‖reg1D ξ R u u'‖ +
            ‖oscC ξ * (osc ξ M * u M - osc ξ (-M) * u (-M) +
              (∫ x in Ioi M, osc ξ x * u' x) + (∫ x in Iio (-M), osc ξ x * u' x))‖ :=
          norm_add_le _ _
      _ ≤ (A / (1 - t) + 2 * A + 2 * B / (2 * t - 1)) * R ^ (2 - 2 * t) +
            (2 * A + 2 * B / (2 * t - 1)) * R ^ (2 - 2 * t) := add_le_add hreg hrem
      _ = (A / (1 - t) + 4 * A + 4 * B / (2 * t - 1)) * R ^ (2 - 2 * t) := by ring

/-! #### The `x₃`-integrated function `H1` and its derivatives -/

/-- `H1(ξ₃; x₁, x₂) = ∫_{x₃} e^{-i ξ₃ x₃} f₁(x₁, x₂, x₃) dx₃`. -/
noncomputable def H1 (t s ξ₃ x₁ x₂ : ℝ) : ℂ :=
  ∫ x₃ : ℝ, osc ξ₃ x₃ * f1Raw t s x₁ x₂ x₃

/-- `d1H1(ξ₃; x₁, x₂) = ∫_{x₃} e^{-i ξ₃ x₃} ∂₁ f₁(x₁, x₂, x₃) dx₃`. -/
noncomputable def d1H1 (t s ξ₃ x₁ x₂ : ℝ) : ℂ :=
  ∫ x₃ : ℝ, osc ξ₃ x₃ * d1f1 t s x₁ x₂ x₃

/-- `d2H1(ξ₃; x₁, x₂) = ∫_{x₃} e^{-i ξ₃ x₃} ∂₂ f₁(x₁, x₂, x₃) dx₃`. -/
noncomputable def d2H1 (t s ξ₃ x₁ x₂ : ℝ) : ℂ :=
  ∫ x₃ : ℝ, osc ξ₃ x₃ * d2f1 t s x₁ x₂ x₃

/-- `d12H1(ξ₃; x₁, x₂) = ∫_{x₃} e^{-i ξ₃ x₃} ∂₁ ∂₂ f₁(x₁, x₂, x₃) dx₃`. -/
noncomputable def d12H1 (t s ξ₃ x₁ x₂ : ℝ) : ℂ :=
  ∫ x₃ : ℝ, osc ξ₃ x₃ * d12f1 t s x₁ x₂ x₃

lemma rawP_rpow_le_x3 (t x₁ x₂ x₃ : ℝ) (ht : 0 ≤ t) :
    (rawP x₁ x₂ x₃) ^ (-t) ≤ (1 + x₃ ^ 2) ^ (-t) := by
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  unfold rawP
  nlinarith [sq_nonneg x₁, sq_nonneg x₂, sq_nonneg x₃]

lemma continuous_rawP_cpow (z : ℂ) :
    Continuous (fun p : ℝ × ℝ × ℝ => (rawP p.1 p.2.1 p.2.2 : ℂ) ^ z) := by
  have hP : Continuous (fun p : ℝ × ℝ × ℝ => (rawP p.1 p.2.1 p.2.2 : ℂ)) := by
    unfold rawP
    exact Complex.continuous_ofReal.comp (by fun_prop)
  exact hP.cpow continuous_const (fun p => Complex.ofReal_mem_slitPlane.mpr
    (rawP_pos p.1 p.2.1 p.2.2))

lemma continuous_rawP_cpow_x3 (z : ℂ) (x₁ x₂ : ℝ) :
    Continuous (fun x₃ : ℝ => (rawP x₁ x₂ x₃ : ℂ) ^ z) :=
  (continuous_rawP_cpow z).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

lemma continuous_f1Raw_all (t s : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => f1Raw t s p.1 p.2.1 p.2.2) := by
  unfold f1Raw
  exact (Complex.continuous_ofReal.comp continuous_fst).mul (continuous_rawP_cpow (zExp t s))

lemma continuous_d1f1_all (t s : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => d1f1 t s p.1 p.2.1 p.2.2) := by
  unfold d1f1 d1P
  have h1 := continuous_rawP_cpow (zExp t s)
  have h2 := continuous_rawP_cpow (zExp t s - 1)
  have hd1 : Continuous (fun p : ℝ × ℝ × ℝ => ((2 * p.1 * (1 + p.2.1 ^ 2 + p.2.2 ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (by fun_prop)
  exact h1.add ((Complex.continuous_ofReal.comp continuous_fst).mul
    ((continuous_const.mul h2).mul hd1))

lemma continuous_d2f1_all (t s : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => d2f1 t s p.1 p.2.1 p.2.2) := by
  unfold d2f1 d2P
  have h2 := continuous_rawP_cpow (zExp t s - 1)
  have hd2 : Continuous (fun p : ℝ × ℝ × ℝ => ((2 * p.2.1 * (1 + p.1 ^ 2 + p.2.2 ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (by fun_prop)
  exact (Complex.continuous_ofReal.comp continuous_fst).mul
    ((continuous_const.mul h2).mul hd2)

lemma continuous_d12f1_all (t s : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ => d12f1 t s p.1 p.2.1 p.2.2) := by
  unfold d12f1 d1P d2P d12P
  have h1 := continuous_rawP_cpow (zExp t s - 1)
  have h2 := continuous_rawP_cpow (zExp t s - 2)
  have hd1 : Continuous (fun p : ℝ × ℝ × ℝ => ((2 * p.1 * (1 + p.2.1 ^ 2 + p.2.2 ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (by fun_prop)
  have hd2 : Continuous (fun p : ℝ × ℝ × ℝ => ((2 * p.2.1 * (1 + p.1 ^ 2 + p.2.2 ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (by fun_prop)
  have hd12 : Continuous (fun p : ℝ × ℝ × ℝ => ((4 * p.1 * p.2.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (by fun_prop)
  exact ((continuous_const.mul h1).mul hd2).add
    ((Complex.continuous_ofReal.comp continuous_fst).mul
      (((continuous_const.mul h1).mul hd12).add
        ((((continuous_const.mul h2).mul hd1).mul hd2))))

lemma continuous_f1Raw_x3 (t s x₁ x₂ : ℝ) :
    Continuous (fun x₃ : ℝ => f1Raw t s x₁ x₂ x₃) :=
  (continuous_f1Raw_all t s).comp (f := fun x₃ : ℝ => (x₁, (x₂, x₃)))
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))

lemma continuous_d1f1_x3 (t s x₁ x₂ : ℝ) :
    Continuous (fun x₃ : ℝ => d1f1 t s x₁ x₂ x₃) :=
  (continuous_d1f1_all t s).comp (f := fun x₃ : ℝ => (x₁, (x₂, x₃)))
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))

lemma continuous_d2f1_x3 (t s x₁ x₂ : ℝ) :
    Continuous (fun x₃ : ℝ => d2f1 t s x₁ x₂ x₃) :=
  (continuous_d2f1_all t s).comp (f := fun x₃ : ℝ => (x₁, (x₂, x₃)))
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))

lemma continuous_d12f1_x3 (t s x₁ x₂ : ℝ) :
    Continuous (fun x₃ : ℝ => d12f1 t s x₁ x₂ x₃) :=
  (continuous_d12f1_all t s).comp (f := fun x₃ : ℝ => (x₁, (x₂, x₃)))
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))

lemma integrable_osc_f1Raw_x3 {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ξ₃ x₁ x₂ : ℝ) :
    Integrable (fun x₃ => osc ξ₃ x₃ * f1Raw t s x₁ x₂ x₃) volume := by
  have hc : Continuous (fun x₃ => osc ξ₃ x₃ * f1Raw t s x₁ x₂ x₃) :=
    (continuous_osc_x ξ₃).mul (continuous_f1Raw_x3 t s x₁ x₂)
  refine ((integrable_rawP_rpow_x3 t x₁ x₂ ht1).const_mul |x₁|).mono' hc.aestronglyMeasurable ?_
  filter_upwards with x₃
  rw [norm_mul, norm_osc, one_mul, norm_f1Raw]

lemma integrable_osc_d1f1_x3 {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ξ₃ x₁ x₂ : ℝ) :
    Integrable (fun x₃ => osc ξ₃ x₃ * d1f1 t s x₁ x₂ x₃) volume := by
  have hc : Continuous (fun x₃ => osc ξ₃ x₃ * d1f1 t s x₁ x₂ x₃) :=
    (continuous_osc_x ξ₃).mul (continuous_d1f1_x3 t s x₁ x₂)
  refine ((integrable_rawP_rpow_x3 t x₁ x₂ ht1).const_mul (1 + 2 * ‖zExp t s‖)).mono'
    hc.aestronglyMeasurable ?_
  filter_upwards with x₃
  rw [norm_mul, norm_osc, one_mul]; exact norm_d1f1_le t s x₁ x₂ x₃

lemma integrable_osc_d2f1_x3 {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ξ₃ x₁ x₂ : ℝ) :
    Integrable (fun x₃ => osc ξ₃ x₃ * d2f1 t s x₁ x₂ x₃) volume := by
  have hc : Continuous (fun x₃ => osc ξ₃ x₃ * d2f1 t s x₁ x₂ x₃) :=
    (continuous_osc_x ξ₃).mul (continuous_d2f1_x3 t s x₁ x₂)
  refine ((integrable_rawP_rpow_x3 t x₁ x₂ ht1).const_mul
    (2 * ‖zExp t s‖ * |x₁| * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)))).mono' hc.aestronglyMeasurable ?_
  filter_upwards with x₃
  rw [norm_mul, norm_osc, one_mul]; exact norm_d2f1_le t s x₁ x₂ x₃

lemma integrable_osc_d12f1_x3 {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ξ₃ x₁ x₂ : ℝ) :
    Integrable (fun x₃ => osc ξ₃ x₃ * d12f1 t s x₁ x₂ x₃) volume := by
  have hc : Continuous (fun x₃ => osc ξ₃ x₃ * d12f1 t s x₁ x₂ x₃) :=
    (continuous_osc_x ξ₃).mul (continuous_d12f1_x3 t s x₁ x₂)
  refine ((integrable_rawP_rpow_x3 t x₁ x₂ ht1).const_mul
    ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) *
      (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)))).mono' hc.aestronglyMeasurable ?_
  filter_upwards with x₃
  rw [norm_mul, norm_osc, one_mul]; exact norm_d12f1_le t s x₁ x₂ x₃

/-- Joint continuity of `H1, d1H1, d2H1, d12H1` in `(ξ₃, x₁, x₂)`. -/
lemma continuous_H1 {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) :
    Continuous (fun p : ℝ × ℝ × ℝ => H1 t s p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  have hopen : IsOpen (Metric.ball p₀ 1) := Metric.isOpen_ball
  refine (MeasureTheory.continuousOn_of_dominated
    (s := Metric.ball p₀ 1)
    (F := fun (p : ℝ × ℝ × ℝ) (x₃ : ℝ) => osc p.1 x₃ * f1Raw t s p.2.1 p.2.2 x₃)
    (bound := fun x₃ : ℝ => (|p₀.2.1| + 1) * (1 + x₃ ^ 2) ^ (-t))
    ?_ ?_ ((integrable_one_add_sq_rpow t ht1).const_mul _) ?_).continuousAt
      (hopen.mem_nhds (Metric.mem_ball_self zero_lt_one))
  · intro p _
    exact ((continuous_osc_x p.1).mul (continuous_f1Raw_x3 t s p.2.1 p.2.2)).aestronglyMeasurable
  · intro p hp
    filter_upwards with x₃
    rw [norm_mul, norm_osc, one_mul, norm_f1Raw]
    have hx1 : |p.2.1| ≤ |p₀.2.1| + 1 := by
      rw [Metric.mem_ball, Prod.dist_eq] at hp
      have h2 : dist p.2 p₀.2 < 1 := lt_of_le_of_lt (le_max_right _ _) hp
      rw [Prod.dist_eq] at h2
      have hdist : dist p.2.1 p₀.2.1 < 1 := lt_of_le_of_lt (le_max_left _ _) h2
      rw [Real.dist_eq] at hdist
      linarith [abs_sub_abs_le_abs_sub p.2.1 p₀.2.1]
    exact mul_le_mul hx1 (rawP_rpow_le_x3 t p.2.1 p.2.2 x₃ (by linarith))
      (Real.rpow_nonneg (rawP_pos _ _ _).le _) (by positivity)
  · filter_upwards with x₃
    refine Continuous.continuousOn ?_
    have hosc : Continuous (fun p : ℝ × ℝ × ℝ => osc p.1 x₃) :=
      (continuous_osc_xi x₃).comp continuous_fst
    have hf : Continuous (fun p : ℝ × ℝ × ℝ => f1Raw t s p.2.1 p.2.2 x₃) :=
      (continuous_f1Raw_all t s).comp (f := fun p : ℝ × ℝ × ℝ => (p.2.1, (p.2.2, x₃)))
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_snd.comp continuous_snd).prodMk continuous_const))
    exact hosc.mul hf

lemma continuous_d1H1 {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) :
    Continuous (fun p : ℝ × ℝ × ℝ => d1H1 t s p.1 p.2.1 p.2.2) := by
  refine MeasureTheory.continuous_of_dominated
    (F := fun (p : ℝ × ℝ × ℝ) (x₃ : ℝ) => osc p.1 x₃ * d1f1 t s p.2.1 p.2.2 x₃)
    (bound := fun x₃ : ℝ => (1 + 2 * ‖zExp t s‖) * (1 + x₃ ^ 2) ^ (-t))
    ?_ ?_ ((integrable_one_add_sq_rpow t ht1).const_mul _) ?_
  · intro p
    exact ((continuous_osc_x p.1).mul (continuous_d1f1_x3 t s p.2.1 p.2.2)).aestronglyMeasurable
  · intro p
    filter_upwards with x₃
    rw [norm_mul, norm_osc, one_mul]
    exact le_trans (norm_d1f1_le _ _ _ _ _)
      (mul_le_mul_of_nonneg_left (rawP_rpow_le_x3 t p.2.1 p.2.2 x₃ (by linarith)) (by positivity))
  · filter_upwards with x₃
    have hosc : Continuous (fun p : ℝ × ℝ × ℝ => osc p.1 x₃) :=
      (continuous_osc_xi x₃).comp continuous_fst
    have hf : Continuous (fun p : ℝ × ℝ × ℝ => d1f1 t s p.2.1 p.2.2 x₃) :=
      (continuous_d1f1_all t s).comp (f := fun p : ℝ × ℝ × ℝ => (p.2.1, (p.2.2, x₃)))
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_snd.comp continuous_snd).prodMk continuous_const))
    exact hosc.mul hf

lemma continuous_d2H1 {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) :
    Continuous (fun p : ℝ × ℝ × ℝ => d2H1 t s p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  have hopen : IsOpen (Metric.ball p₀ 1) := Metric.isOpen_ball
  refine (MeasureTheory.continuousOn_of_dominated
    (s := Metric.ball p₀ 1)
    (F := fun (p : ℝ × ℝ × ℝ) (x₃ : ℝ) => osc p.1 x₃ * d2f1 t s p.2.1 p.2.2 x₃)
    (bound := fun x₃ : ℝ => 2 * ‖zExp t s‖ * (|p₀.2.1| + 1) * (1 + x₃ ^ 2) ^ (-t))
    ?_ ?_ ((integrable_one_add_sq_rpow t ht1).const_mul _) ?_).continuousAt
      (hopen.mem_nhds (Metric.mem_ball_self zero_lt_one))
  · intro p _
    exact ((continuous_osc_x p.1).mul (continuous_d2f1_x3 t s p.2.1 p.2.2)).aestronglyMeasurable
  · intro p hp
    filter_upwards with x₃
    rw [norm_mul, norm_osc, one_mul]
    have hx1 : |p.2.1| ≤ |p₀.2.1| + 1 := by
      rw [Metric.mem_ball, Prod.dist_eq] at hp
      have h2 : dist p.2 p₀.2 < 1 := lt_of_le_of_lt (le_max_right _ _) hp
      rw [Prod.dist_eq] at h2
      have hdist : dist p.2.1 p₀.2.1 < 1 := lt_of_le_of_lt (le_max_left _ _) h2
      rw [Real.dist_eq] at hdist
      linarith [abs_sub_abs_le_abs_sub p.2.1 p₀.2.1]
    have h2le : (1 + p.2.2 ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      calc (1 + p.2.2 ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg p.2.2]) (by norm_num)
        _ = 1 := Real.one_rpow _
    have hcoeff : 2 * ‖zExp t s‖ * |p.2.1| * (1 + p.2.2 ^ 2) ^ (-(1 / 2 : ℝ)) ≤
        2 * ‖zExp t s‖ * (|p₀.2.1| + 1) := by
      calc 2 * ‖zExp t s‖ * |p.2.1| * (1 + p.2.2 ^ 2) ^ (-(1 / 2 : ℝ))
          ≤ 2 * ‖zExp t s‖ * (|p₀.2.1| + 1) * 1 := by gcongr
        _ = 2 * ‖zExp t s‖ * (|p₀.2.1| + 1) := mul_one _
    exact le_trans (norm_d2f1_le _ _ _ _ _)
      (mul_le_mul hcoeff (rawP_rpow_le_x3 t p.2.1 p.2.2 x₃ (by linarith))
        (Real.rpow_nonneg (rawP_pos _ _ _).le _) (by positivity))
  · filter_upwards with x₃
    refine Continuous.continuousOn ?_
    have hosc : Continuous (fun p : ℝ × ℝ × ℝ => osc p.1 x₃) :=
      (continuous_osc_xi x₃).comp continuous_fst
    have hf : Continuous (fun p : ℝ × ℝ × ℝ => d2f1 t s p.2.1 p.2.2 x₃) :=
      (continuous_d2f1_all t s).comp (f := fun p : ℝ × ℝ × ℝ => (p.2.1, (p.2.2, x₃)))
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_snd.comp continuous_snd).prodMk continuous_const))
    exact hosc.mul hf

lemma continuous_d12H1 {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) :
    Continuous (fun p : ℝ × ℝ × ℝ => d12H1 t s p.1 p.2.1 p.2.2) := by
  refine MeasureTheory.continuous_of_dominated
    (F := fun (p : ℝ × ℝ × ℝ) (x₃ : ℝ) => osc p.1 x₃ * d12f1 t s p.2.1 p.2.2 x₃)
    (bound := fun x₃ : ℝ =>
      (6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * (1 + x₃ ^ 2) ^ (-t))
    ?_ ?_ ((integrable_one_add_sq_rpow t ht1).const_mul _) ?_
  · intro p
    exact ((continuous_osc_x p.1).mul (continuous_d12f1_x3 t s p.2.1 p.2.2)).aestronglyMeasurable
  · intro p
    filter_upwards with x₃
    rw [norm_mul, norm_osc, one_mul]
    have h2le : (1 + p.2.2 ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      calc (1 + p.2.2 ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg p.2.2]) (by norm_num)
        _ = 1 := Real.one_rpow _
    have hcoeff : (6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) *
        (1 + p.2.2 ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖ := by
      calc _ ≤ (6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * 1 := by gcongr
        _ = _ := mul_one _
    exact le_trans (norm_d12f1_le _ _ _ _ _)
      (mul_le_mul hcoeff (rawP_rpow_le_x3 t p.2.1 p.2.2 x₃ (by linarith))
        (Real.rpow_nonneg (rawP_pos _ _ _).le _) (by positivity))
  · filter_upwards with x₃
    have hosc : Continuous (fun p : ℝ × ℝ × ℝ => osc p.1 x₃) :=
      (continuous_osc_xi x₃).comp continuous_fst
    have hf : Continuous (fun p : ℝ × ℝ × ℝ => d12f1 t s p.2.1 p.2.2 x₃) :=
      (continuous_d12f1_all t s).comp (f := fun p : ℝ × ℝ × ℝ => (p.2.1, (p.2.2, x₃)))
        ((continuous_fst.comp continuous_snd).prodMk
          ((continuous_snd.comp continuous_snd).prodMk continuous_const))
    exact hosc.mul hf

/-- Differentiation of `H1` in `x₁` and `x₂`, and of `d2H1` in `x₁` and `d1H1` in `x₂`. -/
lemma hasDerivAt_H1_x1 {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ξ₃ x₁ x₂ : ℝ) :
    HasDerivAt (fun u => H1 t s ξ₃ u x₂) (d1H1 t s ξ₃ x₁ x₂) x₁ := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (Filter.univ_mem)
    (F := fun u x₃ => osc ξ₃ x₃ * f1Raw t s u x₂ x₃)
    (F' := fun u x₃ => osc ξ₃ x₃ * d1f1 t s u x₂ x₃)
    (bound := fun x₃ => (1 + 2 * ‖zExp t s‖) * (1 + x₃ ^ 2) ^ (-t))
    ?_ (integrable_osc_f1Raw_x3 ht1 ξ₃ x₁ x₂)
    (integrable_osc_d1f1_x3 ht1 ξ₃ x₁ x₂).aestronglyMeasurable ?_
    ((integrable_one_add_sq_rpow t ht1).const_mul _) ?_).2
  · exact Filter.Eventually.of_forall
      (fun u => (integrable_osc_f1Raw_x3 ht1 ξ₃ u x₂).aestronglyMeasurable)
  · filter_upwards with x₃ u _
    rw [norm_mul, norm_osc, one_mul]
    exact le_trans (norm_d1f1_le _ _ _ _ _)
      (mul_le_mul_of_nonneg_left (rawP_rpow_le_x3 t u x₂ x₃ (by linarith)) (by positivity))
  · filter_upwards with x₃ u _
    exact (hasDerivAt_f1Raw_x1 t s u x₂ x₃).const_mul (osc ξ₃ x₃)

lemma hasDerivAt_H1_x2 {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ξ₃ x₁ x₂ : ℝ) :
    HasDerivAt (fun u => H1 t s ξ₃ x₁ u) (d2H1 t s ξ₃ x₁ x₂) x₂ := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (Filter.univ_mem)
    (F := fun u x₃ => osc ξ₃ x₃ * f1Raw t s x₁ u x₃)
    (F' := fun u x₃ => osc ξ₃ x₃ * d2f1 t s x₁ u x₃)
    (bound := fun x₃ => 2 * ‖zExp t s‖ * |x₁| * (1 + x₃ ^ 2) ^ (-t))
    ?_ (integrable_osc_f1Raw_x3 ht1 ξ₃ x₁ x₂)
    (integrable_osc_d2f1_x3 ht1 ξ₃ x₁ x₂).aestronglyMeasurable ?_
    ((integrable_one_add_sq_rpow t ht1).const_mul _) ?_).2
  · exact Filter.Eventually.of_forall
      (fun u => (integrable_osc_f1Raw_x3 ht1 ξ₃ x₁ u).aestronglyMeasurable)
  · filter_upwards with x₃ u _
    rw [norm_mul, norm_osc, one_mul]
    have h2le : (1 + u ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      calc (1 + u ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg u]) (by norm_num)
        _ = 1 := Real.one_rpow _
    have hcoeff : 2 * ‖zExp t s‖ * |x₁| * (1 + u ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 2 * ‖zExp t s‖ * |x₁| := by
      calc _ ≤ 2 * ‖zExp t s‖ * |x₁| * 1 := by gcongr
        _ = _ := mul_one _
    exact le_trans (norm_d2f1_le _ _ _ _ _)
      (mul_le_mul hcoeff (rawP_rpow_le_x3 t x₁ u x₃ (by linarith))
        (Real.rpow_nonneg (rawP_pos _ _ _).le _) (by positivity))
  · filter_upwards with x₃ u _
    exact (hasDerivAt_f1Raw_x2 t s x₁ u x₃).const_mul (osc ξ₃ x₃)

lemma hasDerivAt_d2H1_x1 {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ξ₃ x₁ x₂ : ℝ) :
    HasDerivAt (fun u => d2H1 t s ξ₃ u x₂) (d12H1 t s ξ₃ x₁ x₂) x₁ := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (Filter.univ_mem)
    (F := fun u x₃ => osc ξ₃ x₃ * d2f1 t s u x₂ x₃)
    (F' := fun u x₃ => osc ξ₃ x₃ * d12f1 t s u x₂ x₃)
    (bound := fun x₃ =>
      (6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * (1 + x₃ ^ 2) ^ (-t))
    ?_ (integrable_osc_d2f1_x3 ht1 ξ₃ x₁ x₂)
    (integrable_osc_d12f1_x3 ht1 ξ₃ x₁ x₂).aestronglyMeasurable ?_
    ((integrable_one_add_sq_rpow t ht1).const_mul _) ?_).2
  · exact Filter.Eventually.of_forall
      (fun u => (integrable_osc_d2f1_x3 ht1 ξ₃ u x₂).aestronglyMeasurable)
  · filter_upwards with x₃ u _
    rw [norm_mul, norm_osc, one_mul]
    have h2le : (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      calc (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₂]) (by norm_num)
        _ = 1 := Real.one_rpow _
    have hcoeff : (6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) *
        (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖ := by
      calc _ ≤ (6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * 1 := by gcongr
        _ = _ := mul_one _
    exact le_trans (norm_d12f1_le _ _ _ _ _)
      (mul_le_mul hcoeff (rawP_rpow_le_x3 t u x₂ x₃ (by linarith))
        (Real.rpow_nonneg (rawP_pos _ _ _).le _) (by positivity))
  · filter_upwards with x₃ u _
    exact (hasDerivAt_d2f1_x1 t s u x₂ x₃).const_mul (osc ξ₃ x₃)

lemma hasDerivAt_d1H1_x2 {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ξ₃ x₁ x₂ : ℝ) :
    HasDerivAt (fun u => d1H1 t s ξ₃ x₁ u) (d12H1 t s ξ₃ x₁ x₂) x₂ := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (Filter.univ_mem)
    (F := fun u x₃ => osc ξ₃ x₃ * d1f1 t s x₁ u x₃)
    (F' := fun u x₃ => osc ξ₃ x₃ * d12f1 t s x₁ u x₃)
    (bound := fun x₃ =>
      (6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * (1 + x₃ ^ 2) ^ (-t))
    ?_ (integrable_osc_d1f1_x3 ht1 ξ₃ x₁ x₂)
    (integrable_osc_d12f1_x3 ht1 ξ₃ x₁ x₂).aestronglyMeasurable ?_
    ((integrable_one_add_sq_rpow t ht1).const_mul _) ?_).2
  · exact Filter.Eventually.of_forall
      (fun u => (integrable_osc_d1f1_x3 ht1 ξ₃ x₁ u).aestronglyMeasurable)
  · filter_upwards with x₃ u _
    rw [norm_mul, norm_osc, one_mul]
    have h2le : (1 + u ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      calc (1 + u ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg u]) (by norm_num)
        _ = 1 := Real.one_rpow _
    have hcoeff : (6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) *
        (1 + u ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖ := by
      calc _ ≤ (6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * 1 := by gcongr
        _ = _ := mul_one _
    exact le_trans (norm_d12f1_le _ _ _ _ _)
      (mul_le_mul hcoeff (rawP_rpow_le_x3 t x₁ u x₃ (by linarith))
        (Real.rpow_nonneg (rawP_pos _ _ _).le _) (by positivity))
  · filter_upwards with x₃ u _
    exact (hasDerivAt_d1f1_x2 t s x₁ u x₃).const_mul (osc ξ₃ x₃)

/-! #### Factorized 2D Norm Bounds for `H1, d1H1, d2H1, d12H1` -/

lemma norm_H1_le {t s : ℝ} (ξ₃ x₁ x₂ : ℝ) :
    ‖H1 t s ξ₃ x₁ x₂‖ ≤
      C0 t * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) := by
  have h1 : |x₁| * (1 + x₁ ^ 2) ^ (-t) ≤ (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) := by
    have ha : |x₁| ≤ (1 + x₁ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    calc |x₁| * (1 + x₁ ^ 2) ^ (-t)
        ≤ (1 + x₁ ^ 2) ^ (1 / 2 : ℝ) * (1 + x₁ ^ 2) ^ (-t) := by gcongr
      _ = (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) := by rw [← Real.rpow_add (by positivity)]; ring_nf
  calc ‖H1 t s ξ₃ x₁ x₂‖
      ≤ ∫ x₃ : ℝ, ‖osc ξ₃ x₃ * f1Raw t s x₁ x₂ x₃‖ := norm_integral_le_integral_norm _
    _ = |x₁| * ∫ x₃ : ℝ, (rawP x₁ x₂ x₃) ^ (-t) := by
          simp_rw [norm_mul, norm_osc, one_mul, norm_f1Raw, MeasureTheory.integral_const_mul]
    _ ≤ |x₁| * (C0 t * (1 + x₁ ^ 2) ^ (-t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t)) := by
          gcongr; exact integral_rawP_rpow_le t x₁ x₂
    _ = C0 t * (|x₁| * (1 + x₁ ^ 2) ^ (-t)) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) := by ring
    _ ≤ C0 t * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) := by
          gcongr; exact C0_nonneg t

lemma norm_d1H1_le {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ξ₃ x₁ x₂ : ℝ) :
    ‖d1H1 t s ξ₃ x₁ x₂‖ ≤
      ((1 + 2 * ‖zExp t s‖) * C0 t) * (1 + x₁ ^ 2) ^ (-t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) := by
  calc ‖d1H1 t s ξ₃ x₁ x₂‖
      ≤ ∫ x₃ : ℝ, ‖osc ξ₃ x₃ * d1f1 t s x₁ x₂ x₃‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x₃ : ℝ, (1 + 2 * ‖zExp t s‖) * (rawP x₁ x₂ x₃) ^ (-t) := by
          refine MeasureTheory.integral_mono (integrable_osc_d1f1_x3 ht1 ξ₃ x₁ x₂).norm
            ((integrable_rawP_rpow_x3 t x₁ x₂ ht1).const_mul _) ?_
          intro x₃; dsimp only; rw [norm_mul, norm_osc, one_mul]; exact norm_d1f1_le _ _ _ _ _
    _ = (1 + 2 * ‖zExp t s‖) * ∫ x₃ : ℝ, (rawP x₁ x₂ x₃) ^ (-t) :=
          MeasureTheory.integral_const_mul _ _
    _ ≤ (1 + 2 * ‖zExp t s‖) * (C0 t * (1 + x₁ ^ 2) ^ (-t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t)) := by
          gcongr; exact integral_rawP_rpow_le t x₁ x₂
    _ = ((1 + 2 * ‖zExp t s‖) * C0 t) * (1 + x₁ ^ 2) ^ (-t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) := by
          ring

lemma norm_d2H1_le {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ξ₃ x₁ x₂ : ℝ) :
    ‖d2H1 t s ξ₃ x₁ x₂‖ ≤
      (2 * ‖zExp t s‖ * C0 t) * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₂ ^ 2) ^ (-t) := by
  have h1 : |x₁| * (1 + x₁ ^ 2) ^ (-t) ≤ (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) := by
    have ha : |x₁| ≤ (1 + x₁ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    calc |x₁| * (1 + x₁ ^ 2) ^ (-t)
        ≤ (1 + x₁ ^ 2) ^ (1 / 2 : ℝ) * (1 + x₁ ^ 2) ^ (-t) := by gcongr
      _ = (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) := by rw [← Real.rpow_add (by positivity)]; ring_nf
  have h2 : (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) =
      (1 + x₂ ^ 2) ^ (-t) := by
    rw [← Real.rpow_add (by positivity)]; ring_nf
  calc ‖d2H1 t s ξ₃ x₁ x₂‖
      ≤ ∫ x₃ : ℝ, ‖osc ξ₃ x₃ * d2f1 t s x₁ x₂ x₃‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x₃ : ℝ, (2 * ‖zExp t s‖ * |x₁| * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ))) *
          (rawP x₁ x₂ x₃) ^ (-t) := by
          refine MeasureTheory.integral_mono (integrable_osc_d2f1_x3 ht1 ξ₃ x₁ x₂).norm
            ((integrable_rawP_rpow_x3 t x₁ x₂ ht1).const_mul _) ?_
          intro x₃; dsimp only; rw [norm_mul, norm_osc, one_mul]; exact norm_d2f1_le _ _ _ _ _
    _ = (2 * ‖zExp t s‖ * |x₁| * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ))) *
          ∫ x₃ : ℝ, (rawP x₁ x₂ x₃) ^ (-t) := MeasureTheory.integral_const_mul _ _
    _ ≤ (2 * ‖zExp t s‖ * |x₁| * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ))) *
          (C0 t * (1 + x₁ ^ 2) ^ (-t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t)) := by
          gcongr; exact integral_rawP_rpow_le t x₁ x₂
    _ = (2 * ‖zExp t s‖ * C0 t) * (|x₁| * (1 + x₁ ^ 2) ^ (-t)) *
          ((1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t)) := by ring
    _ = (2 * ‖zExp t s‖ * C0 t) * (|x₁| * (1 + x₁ ^ 2) ^ (-t)) * (1 + x₂ ^ 2) ^ (-t) := by rw [h2]
    _ ≤ (2 * ‖zExp t s‖ * C0 t) * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₂ ^ 2) ^ (-t) := by
          gcongr; exact mul_nonneg (by positivity) (C0_nonneg t)

lemma norm_d12H1_le {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ξ₃ x₁ x₂ : ℝ) :
    ‖d12H1 t s ξ₃ x₁ x₂‖ ≤
      ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) *
        (1 + x₁ ^ 2) ^ (-t) * (1 + x₂ ^ 2) ^ (-t) := by
  have h2 : (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) =
      (1 + x₂ ^ 2) ^ (-t) := by
    rw [← Real.rpow_add (by positivity)]; ring_nf
  calc ‖d12H1 t s ξ₃ x₁ x₂‖
      ≤ ∫ x₃ : ℝ, ‖osc ξ₃ x₃ * d12f1 t s x₁ x₂ x₃‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x₃ : ℝ, ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) *
          (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ))) * (rawP x₁ x₂ x₃) ^ (-t) := by
          refine MeasureTheory.integral_mono (integrable_osc_d12f1_x3 ht1 ξ₃ x₁ x₂).norm
            ((integrable_rawP_rpow_x3 t x₁ x₂ ht1).const_mul _) ?_
          intro x₃; dsimp only; rw [norm_mul, norm_osc, one_mul]; exact norm_d12f1_le _ _ _ _ _
    _ = ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ))) *
          ∫ x₃ : ℝ, (rawP x₁ x₂ x₃) ^ (-t) := MeasureTheory.integral_const_mul _ _
    _ ≤ ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * (1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ))) *
          (C0 t * (1 + x₁ ^ 2) ^ (-t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t)) := by
          gcongr; exact integral_rawP_rpow_le t x₁ x₂
    _ = ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) * (1 + x₁ ^ 2) ^ (-t) *
          ((1 + x₂ ^ 2) ^ (-(1 / 2 : ℝ)) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t)) := by ring
    _ = ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) *
          (1 + x₁ ^ 2) ^ (-t) * (1 + x₂ ^ 2) ^ (-t) := by rw [h2]

/-! #### Iterated 1D Regularization: `J1`, `d2J1`, and `g1` -/

/-- `J1(ξ₁, ξ₃; x₂)` is the `x₁`-regularized integral of `H1`. -/
noncomputable def J1 (t s ξ₁ ξ₃ x₂ : ℝ) : ℂ :=
  reg1D ξ₁ 1 (fun x₁ => H1 t s ξ₃ x₁ x₂) (fun x₁ => d1H1 t s ξ₃ x₁ x₂)

/-- `d2J1(ξ₁, ξ₃; x₂)` is the `x₁`-regularized integral of `d2H1`. -/
noncomputable def d2J1 (t s ξ₁ ξ₃ x₂ : ℝ) : ℂ :=
  reg1D ξ₁ 1 (fun x₁ => d2H1 t s ξ₃ x₁ x₂) (fun x₁ => d12H1 t s ξ₃ x₁ x₂)

/-- The continuous representative `g1` of the distributional Fourier transform of `f₁`. -/
noncomputable def g1Raw (t s ξ₁ ξ₂ ξ₃ : ℝ) : ℂ :=
  reg1D ξ₂ 1 (fun x₂ => J1 t s ξ₁ ξ₃ x₂) (fun x₂ => d2J1 t s ξ₁ ξ₃ x₂)

noncomputable def g1 (t s : ℝ) (ξ : R3) : ℂ :=
  g1Raw t s (ξ 0) (ξ 1) (ξ 2)

/-- The full distributional Fourier transform representative `g = g₁ + g₂ + g₃`. -/
noncomputable def gFull (t s : ℝ) (ξ : R3) : ℂ :=
  g1 t s ξ + g1 t s (permR3 swap01 ξ) + g1 t s (permR3 swap02 ξ)

lemma continuousOn_J1 {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => J1 t s p.1 p.2.1 p.2.2) {p | p.1 ≠ 0} := by
  unfold J1 reg1D
  have hbox : Continuous (fun p : ℝ × ℝ × ℝ =>
      ∫ x₁ in Icc (-1 : ℝ) 1, osc p.1 x₁ * H1 t s p.2.1 x₁ p.2.2) := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun _ : ℝ => C0 t) ?_ ?_ (integrableOn_const (by simp)) ?_
    · intro p
      exact ((continuous_osc_x p.1).mul ((continuous_H1 ht1).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
    · intro p
      filter_upwards with x₁
      rw [norm_mul, norm_osc, one_mul]
      have hle1 : (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
        calc (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₁]) (by linarith)
          _ = 1 := Real.one_rpow _
      have hle2 : (1 + p.2.2 ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
        calc (1 + p.2.2 ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg p.2.2]) (by linarith)
          _ = 1 := Real.one_rpow _
      calc ‖H1 t s p.2.1 x₁ p.2.2‖
          ≤ C0 t * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + p.2.2 ^ 2) ^ ((1 / 2 : ℝ) - t) :=
            norm_H1_le _ _ _
        _ ≤ C0 t * 1 * 1 := by
              have h0 := C0_nonneg t
              exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 h0) hle2
                (by positivity) (by linarith)
        _ = C0 t := by ring
    · filter_upwards with x₁
      exact ((continuous_osc_xi x₁).comp continuous_fst).mul
        ((continuous_H1 ht1).comp
          ((continuous_fst.comp continuous_snd).prodMk
            (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
  have hIoi : Continuous (fun p : ℝ × ℝ × ℝ =>
      ∫ x₁ in Ioi (1 : ℝ), osc p.1 x₁ * d1H1 t s p.2.1 x₁ p.2.2) := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun x₁ : ℝ => ((1 + 2 * ‖zExp t s‖) * C0 t) * (1 + x₁ ^ 2) ^ (-t))
      ?_ ?_ ((integrable_one_add_sq_rpow t ht1).const_mul _).integrableOn ?_
    · intro p
      exact ((continuous_osc_x p.1).mul ((continuous_d1H1 ht1).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
    · intro p
      filter_upwards with x₁
      rw [norm_mul, norm_osc, one_mul]
      have hle2 : (1 + p.2.2 ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
        calc (1 + p.2.2 ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg p.2.2]) (by linarith)
          _ = 1 := Real.one_rpow _
      calc ‖d1H1 t s p.2.1 x₁ p.2.2‖
          ≤ ((1 + 2 * ‖zExp t s‖) * C0 t) * (1 + x₁ ^ 2) ^ (-t) *
              (1 + p.2.2 ^ 2) ^ ((1 / 2 : ℝ) - t) := norm_d1H1_le ht1 _ _ _
        _ ≤ ((1 + 2 * ‖zExp t s‖) * C0 t) * (1 + x₁ ^ 2) ^ (-t) * 1 := by
              have h0 := C0_nonneg t
              exact mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ = ((1 + 2 * ‖zExp t s‖) * C0 t) * (1 + x₁ ^ 2) ^ (-t) := by ring
    · filter_upwards with x₁
      exact ((continuous_osc_xi x₁).comp continuous_fst).mul
        ((continuous_d1H1 ht1).comp
          ((continuous_fst.comp continuous_snd).prodMk
            (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
  have hIio : Continuous (fun p : ℝ × ℝ × ℝ =>
      ∫ x₁ in Iio (-1 : ℝ), osc p.1 x₁ * d1H1 t s p.2.1 x₁ p.2.2) := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun x₁ : ℝ => ((1 + 2 * ‖zExp t s‖) * C0 t) * (1 + x₁ ^ 2) ^ (-t))
      ?_ ?_ ((integrable_one_add_sq_rpow t ht1).const_mul _).integrableOn ?_
    · intro p
      exact ((continuous_osc_x p.1).mul ((continuous_d1H1 ht1).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
    · intro p
      filter_upwards with x₁
      rw [norm_mul, norm_osc, one_mul]
      have hle2 : (1 + p.2.2 ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
        calc (1 + p.2.2 ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg p.2.2]) (by linarith)
          _ = 1 := Real.one_rpow _
      calc ‖d1H1 t s p.2.1 x₁ p.2.2‖
          ≤ ((1 + 2 * ‖zExp t s‖) * C0 t) * (1 + x₁ ^ 2) ^ (-t) *
              (1 + p.2.2 ^ 2) ^ ((1 / 2 : ℝ) - t) := norm_d1H1_le ht1 _ _ _
        _ ≤ ((1 + 2 * ‖zExp t s‖) * C0 t) * (1 + x₁ ^ 2) ^ (-t) * 1 := by
              have h0 := C0_nonneg t
              exact mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ = ((1 + 2 * ‖zExp t s‖) * C0 t) * (1 + x₁ ^ 2) ^ (-t) := by ring
    · filter_upwards with x₁
      exact ((continuous_osc_xi x₁).comp continuous_fst).mul
        ((continuous_d1H1 ht1).comp
          ((continuous_fst.comp continuous_snd).prodMk
            (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
  have hC : ContinuousOn (fun p : ℝ × ℝ × ℝ => oscC p.1) {p | p.1 ≠ 0} := by
    unfold oscC
    refine ContinuousOn.inv₀ ?_ (fun p hp => mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hp))
    exact (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).continuousOn
  have hb1 : Continuous (fun p : ℝ × ℝ × ℝ => osc p.1 (-1) * H1 t s p.2.1 (-1) p.2.2) :=
    ((continuous_osc_xi (-1)).comp continuous_fst).mul
      ((continuous_H1 ht1).comp
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
  have hb2 : Continuous (fun p : ℝ × ℝ × ℝ => osc p.1 1 * H1 t s p.2.1 1 p.2.2) :=
    ((continuous_osc_xi 1).comp continuous_fst).mul
      ((continuous_H1 ht1).comp
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
  exact hbox.continuousOn.add
    (hC.mul ((((hb1.sub hb2).sub hIoi).sub hIio).continuousOn))

lemma continuousOn_d2J1 {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => d2J1 t s p.1 p.2.1 p.2.2) {p | p.1 ≠ 0} := by
  unfold d2J1 reg1D
  have hbox : Continuous (fun p : ℝ × ℝ × ℝ =>
      ∫ x₁ in Icc (-1 : ℝ) 1, osc p.1 x₁ * d2H1 t s p.2.1 x₁ p.2.2) := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun _ : ℝ => 2 * ‖zExp t s‖ * C0 t) ?_ ?_ (integrableOn_const (by simp)) ?_
    · intro p
      exact ((continuous_osc_x p.1).mul ((continuous_d2H1 ht1).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
    · intro p
      filter_upwards with x₁
      rw [norm_mul, norm_osc, one_mul]
      have hle1 : (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
        calc (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₁]) (by linarith)
          _ = 1 := Real.one_rpow _
      have hle2 : (1 + p.2.2 ^ 2) ^ (-t) ≤ 1 := by
        calc (1 + p.2.2 ^ 2) ^ (-t) ≤ (1 : ℝ) ^ (-t) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg p.2.2]) (by linarith)
          _ = 1 := Real.one_rpow _
      calc ‖d2H1 t s p.2.1 x₁ p.2.2‖
          ≤ (2 * ‖zExp t s‖ * C0 t) * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + p.2.2 ^ 2) ^ (-t) :=
            norm_d2H1_le ht1 _ _ _
        _ ≤ (2 * ‖zExp t s‖ * C0 t) * 1 * 1 := by
              have h0 := C0_nonneg t
              exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 (by positivity)) hle2
                (by positivity) (by positivity)
        _ = 2 * ‖zExp t s‖ * C0 t := by ring
    · filter_upwards with x₁
      exact ((continuous_osc_xi x₁).comp continuous_fst).mul
        ((continuous_d2H1 ht1).comp
          ((continuous_fst.comp continuous_snd).prodMk
            (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
  have hIoi : Continuous (fun p : ℝ × ℝ × ℝ =>
      ∫ x₁ in Ioi (1 : ℝ), osc p.1 x₁ * d12H1 t s p.2.1 x₁ p.2.2) := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun x₁ : ℝ =>
        ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) * (1 + x₁ ^ 2) ^ (-t))
      ?_ ?_ ((integrable_one_add_sq_rpow t ht1).const_mul _).integrableOn ?_
    · intro p
      exact ((continuous_osc_x p.1).mul ((continuous_d12H1 ht1).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
    · intro p
      filter_upwards with x₁
      rw [norm_mul, norm_osc, one_mul]
      have hle2 : (1 + p.2.2 ^ 2) ^ (-t) ≤ 1 := by
        calc (1 + p.2.2 ^ 2) ^ (-t) ≤ (1 : ℝ) ^ (-t) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg p.2.2]) (by linarith)
          _ = 1 := Real.one_rpow _
      calc ‖d12H1 t s p.2.1 x₁ p.2.2‖
          ≤ ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) *
              (1 + x₁ ^ 2) ^ (-t) * (1 + p.2.2 ^ 2) ^ (-t) := norm_d12H1_le ht1 _ _ _
        _ ≤ ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) *
              (1 + x₁ ^ 2) ^ (-t) * 1 := by
              have h0 := C0_nonneg t
              exact mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ = ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) *
              (1 + x₁ ^ 2) ^ (-t) := by ring
    · filter_upwards with x₁
      exact ((continuous_osc_xi x₁).comp continuous_fst).mul
        ((continuous_d12H1 ht1).comp
          ((continuous_fst.comp continuous_snd).prodMk
            (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
  have hIio : Continuous (fun p : ℝ × ℝ × ℝ =>
      ∫ x₁ in Iio (-1 : ℝ), osc p.1 x₁ * d12H1 t s p.2.1 x₁ p.2.2) := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun x₁ : ℝ =>
        ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) * (1 + x₁ ^ 2) ^ (-t))
      ?_ ?_ ((integrable_one_add_sq_rpow t ht1).const_mul _).integrableOn ?_
    · intro p
      exact ((continuous_osc_x p.1).mul ((continuous_d12H1 ht1).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
    · intro p
      filter_upwards with x₁
      rw [norm_mul, norm_osc, one_mul]
      have hle2 : (1 + p.2.2 ^ 2) ^ (-t) ≤ 1 := by
        calc (1 + p.2.2 ^ 2) ^ (-t) ≤ (1 : ℝ) ^ (-t) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg p.2.2]) (by linarith)
          _ = 1 := Real.one_rpow _
      calc ‖d12H1 t s p.2.1 x₁ p.2.2‖
          ≤ ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) *
              (1 + x₁ ^ 2) ^ (-t) * (1 + p.2.2 ^ 2) ^ (-t) := norm_d12H1_le ht1 _ _ _
        _ ≤ ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) *
              (1 + x₁ ^ 2) ^ (-t) * 1 := by
              have h0 := C0_nonneg t
              exact mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ = ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) *
              (1 + x₁ ^ 2) ^ (-t) := by ring
    · filter_upwards with x₁
      exact ((continuous_osc_xi x₁).comp continuous_fst).mul
        ((continuous_d12H1 ht1).comp
          ((continuous_fst.comp continuous_snd).prodMk
            (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
  have hC : ContinuousOn (fun p : ℝ × ℝ × ℝ => oscC p.1) {p | p.1 ≠ 0} := by
    unfold oscC
    refine ContinuousOn.inv₀ ?_ (fun p hp => mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hp))
    exact (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).continuousOn
  have hb1 : Continuous (fun p : ℝ × ℝ × ℝ => osc p.1 (-1) * d2H1 t s p.2.1 (-1) p.2.2) :=
    ((continuous_osc_xi (-1)).comp continuous_fst).mul
      ((continuous_d2H1 ht1).comp
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
  have hb2 : Continuous (fun p : ℝ × ℝ × ℝ => osc p.1 1 * d2H1 t s p.2.1 1 p.2.2) :=
    ((continuous_osc_xi 1).comp continuous_fst).mul
      ((continuous_d2H1 ht1).comp
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_const.prodMk (continuous_snd.comp continuous_snd))))
  exact hbox.continuousOn.add
    (hC.mul ((((hb1.sub hb2).sub hIoi).sub hIio).continuousOn))

lemma hasDerivAt_J1_x2 {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ξ₁ ξ₃ x₂ : ℝ) :
    HasDerivAt (fun u => J1 t s ξ₁ ξ₃ u) (d2J1 t s ξ₁ ξ₃ x₂) x₂ := by
  unfold J1 d2J1 reg1D
  have hbox : HasDerivAt
      (fun u => ∫ x₁ in Icc (-1 : ℝ) 1, osc ξ₁ x₁ * H1 t s ξ₃ x₁ u)
      (∫ x₁ in Icc (-1 : ℝ) 1, osc ξ₁ x₁ * d2H1 t s ξ₃ x₁ x₂) x₂ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Icc (-1 : ℝ) 1))
      (F := fun u x₁ => osc ξ₁ x₁ * H1 t s ξ₃ x₁ u)
      (F' := fun u x₁ => osc ξ₁ x₁ * d2H1 t s ξ₃ x₁ u)
      (s := univ) Filter.univ_mem
      (bound := fun _ => 2 * ‖zExp t s‖ * C0 t)
      ?_ ?_ ?_ ?_ (integrableOn_const (by simp)) ?_).2
    · exact Filter.Eventually.of_forall (fun u =>
        ((continuous_osc_x ξ₁).mul ((continuous_H1 ht1).comp
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).aestronglyMeasurable)
    · exact ((continuous_osc_x ξ₁).mul ((continuous_H1 ht1).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).integrableOn_Icc
    · exact ((continuous_osc_x ξ₁).mul ((continuous_d2H1 ht1).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
    · filter_upwards with x₁ u _
      rw [norm_mul, norm_osc, one_mul]
      have hle1 : (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
        calc (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₁]) (by linarith)
          _ = 1 := Real.one_rpow _
      have hle2 : (1 + u ^ 2) ^ (-t) ≤ 1 := by
        calc (1 + u ^ 2) ^ (-t) ≤ (1 : ℝ) ^ (-t) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg u]) (by linarith)
          _ = 1 := Real.one_rpow _
      calc ‖d2H1 t s ξ₃ x₁ u‖
          ≤ (2 * ‖zExp t s‖ * C0 t) * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + u ^ 2) ^ (-t) :=
            norm_d2H1_le ht1 _ _ _
        _ ≤ (2 * ‖zExp t s‖ * C0 t) * 1 * 1 := by
              have h0 := C0_nonneg t
              exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 (by positivity)) hle2
                (by positivity) (by positivity)
        _ = 2 * ‖zExp t s‖ * C0 t := by ring
    · filter_upwards with x₁ u _
      exact (hasDerivAt_H1_x2 ht1 ξ₃ x₁ u).const_mul (osc ξ₁ x₁)
  have hIoi : HasDerivAt
      (fun u => ∫ x₁ in Ioi (1 : ℝ), osc ξ₁ x₁ * d1H1 t s ξ₃ x₁ u)
      (∫ x₁ in Ioi (1 : ℝ), osc ξ₁ x₁ * d12H1 t s ξ₃ x₁ x₂) x₂ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (1 : ℝ)))
      (F := fun u x₁ => osc ξ₁ x₁ * d1H1 t s ξ₃ x₁ u)
      (F' := fun u x₁ => osc ξ₁ x₁ * d12H1 t s ξ₃ x₁ u)
      (s := univ) Filter.univ_mem
      (bound := fun x₁ =>
        ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) * (1 + x₁ ^ 2) ^ (-t))
      ?_ ?_ ?_ ?_ ((integrable_one_add_sq_rpow t ht1).const_mul _).integrableOn ?_).2
    · exact Filter.Eventually.of_forall (fun u =>
        ((continuous_osc_x ξ₁).mul ((continuous_d1H1 ht1).comp
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).aestronglyMeasurable)
    · refine ((integrable_one_add_sq_rpow t ht1).const_mul
        ((1 + 2 * ‖zExp t s‖) * C0 t * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t))).integrableOn.mono'
        ((continuous_osc_x ξ₁).mul ((continuous_d1H1 ht1).comp
          (continuous_const.prodMk
            (continuous_id.prodMk continuous_const)))).aestronglyMeasurable ?_
      filter_upwards with x₁
      rw [norm_mul, norm_osc, one_mul]
      calc ‖d1H1 t s ξ₃ x₁ x₂‖
          ≤ ((1 + 2 * ‖zExp t s‖) * C0 t) * (1 + x₁ ^ 2) ^ (-t) *
              (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) := norm_d1H1_le ht1 ξ₃ x₁ x₂
        _ = (1 + 2 * ‖zExp t s‖) * C0 t * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) *
              (1 + x₁ ^ 2) ^ (-t) := by ring
    · exact ((continuous_osc_x ξ₁).mul ((continuous_d12H1 ht1).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
    · filter_upwards with x₁ u _
      rw [norm_mul, norm_osc, one_mul]
      have hle2 : (1 + u ^ 2) ^ (-t) ≤ 1 := by
        calc (1 + u ^ 2) ^ (-t) ≤ (1 : ℝ) ^ (-t) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg u]) (by linarith)
          _ = 1 := Real.one_rpow _
      calc ‖d12H1 t s ξ₃ x₁ u‖
          ≤ ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) *
              (1 + x₁ ^ 2) ^ (-t) * (1 + u ^ 2) ^ (-t) := norm_d12H1_le ht1 _ _ _
        _ ≤ ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) *
              (1 + x₁ ^ 2) ^ (-t) * 1 := by
              have h0 := C0_nonneg t
              exact mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ = ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) *
              (1 + x₁ ^ 2) ^ (-t) := by ring
    · filter_upwards with x₁ u _
      exact (hasDerivAt_d1H1_x2 ht1 ξ₃ x₁ u).const_mul (osc ξ₁ x₁)
  have hIio : HasDerivAt
      (fun u => ∫ x₁ in Iio (-1 : ℝ), osc ξ₁ x₁ * d1H1 t s ξ₃ x₁ u)
      (∫ x₁ in Iio (-1 : ℝ), osc ξ₁ x₁ * d12H1 t s ξ₃ x₁ x₂) x₂ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Iio (-1 : ℝ)))
      (F := fun u x₁ => osc ξ₁ x₁ * d1H1 t s ξ₃ x₁ u)
      (F' := fun u x₁ => osc ξ₁ x₁ * d12H1 t s ξ₃ x₁ u)
      (s := univ) Filter.univ_mem
      (bound := fun x₁ =>
        ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) * (1 + x₁ ^ 2) ^ (-t))
      ?_ ?_ ?_ ?_ ((integrable_one_add_sq_rpow t ht1).const_mul _).integrableOn ?_).2
    · exact Filter.Eventually.of_forall (fun u =>
        ((continuous_osc_x ξ₁).mul ((continuous_d1H1 ht1).comp
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).aestronglyMeasurable)
    · refine ((integrable_one_add_sq_rpow t ht1).const_mul
        ((1 + 2 * ‖zExp t s‖) * C0 t * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t))).integrableOn.mono'
        ((continuous_osc_x ξ₁).mul ((continuous_d1H1 ht1).comp
          (continuous_const.prodMk
            (continuous_id.prodMk continuous_const)))).aestronglyMeasurable ?_
      filter_upwards with x₁
      rw [norm_mul, norm_osc, one_mul]
      calc ‖d1H1 t s ξ₃ x₁ x₂‖
          ≤ ((1 + 2 * ‖zExp t s‖) * C0 t) * (1 + x₁ ^ 2) ^ (-t) *
              (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) := norm_d1H1_le ht1 ξ₃ x₁ x₂
        _ = (1 + 2 * ‖zExp t s‖) * C0 t * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) *
              (1 + x₁ ^ 2) ^ (-t) := by ring
    · exact ((continuous_osc_x ξ₁).mul ((continuous_d12H1 ht1).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
    · filter_upwards with x₁ u _
      rw [norm_mul, norm_osc, one_mul]
      have hle2 : (1 + u ^ 2) ^ (-t) ≤ 1 := by
        calc (1 + u ^ 2) ^ (-t) ≤ (1 : ℝ) ^ (-t) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg u]) (by linarith)
          _ = 1 := Real.one_rpow _
      calc ‖d12H1 t s ξ₃ x₁ u‖
          ≤ ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) *
              (1 + x₁ ^ 2) ^ (-t) * (1 + u ^ 2) ^ (-t) := norm_d12H1_le ht1 _ _ _
        _ ≤ ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) *
              (1 + x₁ ^ 2) ^ (-t) * 1 := by
              have h0 := C0_nonneg t
              exact mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ = ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) *
              (1 + x₁ ^ 2) ^ (-t) := by ring
    · filter_upwards with x₁ u _
      exact (hasDerivAt_d1H1_x2 ht1 ξ₃ x₁ u).const_mul (osc ξ₁ x₁)
  have hb1 : HasDerivAt (fun u => osc ξ₁ (-1) * H1 t s ξ₃ (-1) u)
      (osc ξ₁ (-1) * d2H1 t s ξ₃ (-1) x₂) x₂ :=
    (hasDerivAt_H1_x2 ht1 ξ₃ (-1) x₂).const_mul (osc ξ₁ (-1))
  have hb2 : HasDerivAt (fun u => osc ξ₁ 1 * H1 t s ξ₃ 1 u)
      (osc ξ₁ 1 * d2H1 t s ξ₃ 1 x₂) x₂ :=
    (hasDerivAt_H1_x2 ht1 ξ₃ 1 x₂).const_mul (osc ξ₁ 1)
  exact hbox.add ((((hb1.sub hb2).sub hIoi).sub hIio).const_mul (oscC ξ₁))

/-- Explicit constants for the sharp `J1`, `d2J1`, and `g1` bounds. -/
noncomputable def KJ1 (t s : ℝ) : ℝ :=
  C0 t / (1 - t) + 2 * C0 t + 2 * ((1 + 2 * ‖zExp t s‖) * C0 t) / (2 * t - 1)

noncomputable def KdJ1 (t s : ℝ) : ℝ :=
  (2 * ‖zExp t s‖ * C0 t) / (1 - t) + 2 * (2 * ‖zExp t s‖ * C0 t) +
    2 * ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) / (2 * t - 1)

noncomputable def Kg1 (t s : ℝ) : ℝ :=
  KJ1 t s / (1 - t) + 2 * KJ1 t s + 2 * KdJ1 t s / (2 * t - 1)

lemma KJ1_nonneg {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1) : 0 ≤ KJ1 t s := by
  unfold KJ1
  have h1 : 0 < 1 - t := by linarith
  have h2 : 0 < 2 * t - 1 := by linarith
  have h0 := C0_nonneg t
  positivity

lemma KdJ1_nonneg {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1) : 0 ≤ KdJ1 t s := by
  unfold KdJ1
  have h1 : 0 < 1 - t := by linarith
  have h2 : 0 < 2 * t - 1 := by linarith
  have h0 := C0_nonneg t
  positivity

lemma norm_J1_le {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ≠ 0) (ξ₃ x₂ : ℝ) :
    ‖J1 t s ξ₁ ξ₃ x₂‖ ≤
      KJ1 t s * |ξ₁| ^ (-(2 - 2 * t)) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) := by
  have h := norm_reg1D_le ht1 ht2 hξ₁
    (A := C0 t * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t))
    (B := (1 + 2 * ‖zExp t s‖) * C0 t * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t))
    (mul_nonneg (C0_nonneg t) (by positivity))
    (mul_nonneg (mul_nonneg (by positivity) (C0_nonneg t)) (by positivity))
    (fun x₁ => hasDerivAt_H1_x1 ht1 ξ₃ x₁ x₂)
    ((continuous_H1 ht1).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
    ((continuous_d1H1 ht1).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
    (fun x₁ => by
      calc ‖H1 t s ξ₃ x₁ x₂‖
          ≤ C0 t * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) :=
            norm_H1_le ξ₃ x₁ x₂
        _ = C0 t * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) := by ring)
    (fun x₁ => by
      calc ‖d1H1 t s ξ₃ x₁ x₂‖
          ≤ ((1 + 2 * ‖zExp t s‖) * C0 t) * (1 + x₁ ^ 2) ^ (-t) *
              (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) := norm_d1H1_le ht1 ξ₃ x₁ x₂
        _ = (1 + 2 * ‖zExp t s‖) * C0 t * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) *
              (1 + x₁ ^ 2) ^ (-t) := by ring)
  calc ‖J1 t s ξ₁ ξ₃ x₂‖ ≤ _ := h
    _ = KJ1 t s * |ξ₁| ^ (-(2 - 2 * t)) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) := by
        unfold KJ1; ring

lemma norm_d2J1_le {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ≠ 0) (ξ₃ x₂ : ℝ) :
    ‖d2J1 t s ξ₁ ξ₃ x₂‖ ≤
      KdJ1 t s * |ξ₁| ^ (-(2 - 2 * t)) * (1 + x₂ ^ 2) ^ (-t) := by
  have h := norm_reg1D_le ht1 ht2 hξ₁
    (A := (2 * ‖zExp t s‖ * C0 t) * (1 + x₂ ^ 2) ^ (-t))
    (B := ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) * (1 + x₂ ^ 2) ^ (-t))
    (mul_nonneg (mul_nonneg (by positivity) (C0_nonneg t)) (by positivity))
    (mul_nonneg (mul_nonneg (by positivity) (C0_nonneg t)) (by positivity))
    (fun x₁ => hasDerivAt_d2H1_x1 ht1 ξ₃ x₁ x₂)
    ((continuous_d2H1 ht1).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
    ((continuous_d12H1 ht1).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
    (fun x₁ => by
      calc ‖d2H1 t s ξ₃ x₁ x₂‖
          ≤ (2 * ‖zExp t s‖ * C0 t) * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₂ ^ 2) ^ (-t) :=
            norm_d2H1_le ht1 ξ₃ x₁ x₂
        _ = 2 * ‖zExp t s‖ * C0 t * (1 + x₂ ^ 2) ^ (-t) * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) := by
            ring)
    (fun x₁ => by
      calc ‖d12H1 t s ξ₃ x₁ x₂‖
          ≤ ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) *
              (1 + x₁ ^ 2) ^ (-t) * (1 + x₂ ^ 2) ^ (-t) := norm_d12H1_le ht1 ξ₃ x₁ x₂
        _ = ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) * (1 + x₂ ^ 2) ^ (-t) *
              (1 + x₁ ^ 2) ^ (-t) := by ring)
  calc ‖d2J1 t s ξ₁ ξ₃ x₂‖ ≤ _ := h
    _ = KdJ1 t s * |ξ₁| ^ (-(2 - 2 * t)) * (1 + x₂ ^ 2) ^ (-t) := by
        unfold KdJ1; ring

lemma norm_g1Raw_le {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1)
    {ξ₁ ξ₂ : ℝ} (hξ₁ : ξ₁ ≠ 0) (hξ₂ : ξ₂ ≠ 0) (ξ₃ : ℝ) :
    ‖g1Raw t s ξ₁ ξ₂ ξ₃‖ ≤
      Kg1 t s * |ξ₁| ^ (-(2 - 2 * t)) * |ξ₂| ^ (-(2 - 2 * t)) := by
  have hcontJ : Continuous (fun x₂ => J1 t s ξ₁ ξ₃ x₂) := by
    have h := (continuousOn_J1 (t := t) (s := s) ht1).comp_continuous
      (f := fun x₂ : ℝ => (ξ₁, (ξ₃, x₂))) (by fun_prop) (fun _ => hξ₁)
    exact h
  have hcontdJ : Continuous (fun x₂ => d2J1 t s ξ₁ ξ₃ x₂) := by
    have h := (continuousOn_d2J1 (t := t) (s := s) ht1).comp_continuous
      (f := fun x₂ : ℝ => (ξ₁, (ξ₃, x₂))) (by fun_prop) (fun _ => hξ₁)
    exact h
  have h := norm_reg1D_le ht1 ht2 hξ₂
    (A := KJ1 t s * |ξ₁| ^ (-(2 - 2 * t)))
    (B := KdJ1 t s * |ξ₁| ^ (-(2 - 2 * t)))
    (mul_nonneg (KJ1_nonneg ht1 ht2) (by positivity))
    (mul_nonneg (KdJ1_nonneg ht1 ht2) (by positivity))
    (fun x₂ => hasDerivAt_J1_x2 ht1 ξ₁ ξ₃ x₂)
    hcontJ hcontdJ
    (fun x₂ => norm_J1_le ht1 ht2 hξ₁ ξ₃ x₂)
    (fun x₂ => norm_d2J1_le ht1 ht2 hξ₁ ξ₃ x₂)
  calc ‖g1Raw t s ξ₁ ξ₂ ξ₃‖ ≤ _ := h
    _ = Kg1 t s * |ξ₁| ^ (-(2 - 2 * t)) * |ξ₂| ^ (-(2 - 2 * t)) := by
        unfold Kg1; ring

lemma continuousOn_g1 {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1) :
    ContinuousOn (g1 t s) {ξ : R3 | ξ 0 ≠ 0 ∧ ξ 1 ≠ 0} := by
  intro ξ₀ hξ₀
  have hopen : IsOpen {ξ : R3 | ξ 0 ≠ 0 ∧ ξ 1 ≠ 0} := by
    have h0 : Continuous (fun ξ : R3 => ξ 0) :=
      (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
    have h1 : Continuous (fun ξ : R3 => ξ 1) :=
      (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
    exact (isOpen_ne.preimage h0).inter (isOpen_ne.preimage h1)
  set δ : ℝ := min (|ξ₀ 0| / 2) (|ξ₀ 1| / 2)
  have hδ : 0 < δ := lt_min (half_pos (abs_pos.mpr hξ₀.1)) (half_pos (abs_pos.mpr hξ₀.2))
  set U : Set R3 := Metric.ball ξ₀ δ
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_sub : U ⊆ {ξ : R3 | ξ 0 ≠ 0 ∧ ξ 1 ≠ 0} := by
    intro ξ hξ
    have h0 : |ξ 0 - ξ₀ 0| < |ξ₀ 0| / 2 := by
      calc |ξ 0 - ξ₀ 0| = ‖(ξ - ξ₀) 0‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖ξ - ξ₀‖ := PiLp.norm_apply_le (ξ - ξ₀) 0
        _ = dist ξ ξ₀ := (dist_eq_norm ξ ξ₀).symm
        _ < δ := hξ
        _ ≤ |ξ₀ 0| / 2 := min_le_left _ _
    have h1 : |ξ 1 - ξ₀ 1| < |ξ₀ 1| / 2 := by
      calc |ξ 1 - ξ₀ 1| = ‖(ξ - ξ₀) 1‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖ξ - ξ₀‖ := PiLp.norm_apply_le (ξ - ξ₀) 1
        _ = dist ξ ξ₀ := (dist_eq_norm ξ ξ₀).symm
        _ < δ := hξ
        _ ≤ |ξ₀ 1| / 2 := min_le_right _ _
    constructor
    · intro hz; rw [hz, zero_sub, abs_neg] at h0; linarith [abs_pos.mpr hξ₀.1]
    · intro hz; rw [hz, zero_sub, abs_neg] at h1; linarith [abs_pos.mpr hξ₀.2]
  have hU_abs0 : ∀ ξ ∈ U, |ξ₀ 0| / 2 ≤ |ξ 0| := by
    intro ξ hξ
    have h0 : |ξ 0 - ξ₀ 0| < |ξ₀ 0| / 2 := by
      calc |ξ 0 - ξ₀ 0| = ‖(ξ - ξ₀) 0‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖ξ - ξ₀‖ := PiLp.norm_apply_le (ξ - ξ₀) 0
        _ = dist ξ ξ₀ := (dist_eq_norm ξ ξ₀).symm
        _ < δ := hξ
        _ ≤ |ξ₀ 0| / 2 := min_le_left _ _
    linarith [abs_sub_abs_le_abs_sub (ξ₀ 0) (ξ 0), abs_sub_comm (ξ₀ 0) (ξ 0)]
  have hcont0 : Continuous (fun ξ : R3 => ξ 0) :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
  have hcont1 : Continuous (fun ξ : R3 => ξ 1) :=
    (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
  have hcont2 : Continuous (fun ξ : R3 => ξ 2) :=
    (continuous_apply 2).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
  set M0 : ℝ := (|ξ₀ 0| / 2) ^ (-(2 - 2 * t))
  have hpow_le : ∀ ξ ∈ U, |ξ 0| ^ (-(2 - 2 * t)) ≤ M0 := fun ξ hξ =>
    Real.rpow_le_rpow_of_nonpos (half_pos (abs_pos.mpr hξ₀.1)) (hU_abs0 ξ hξ) (by linarith)
  have hcontU : ContinuousOn (g1 t s) U := by
    unfold g1 g1Raw reg1D
    have hbox : ContinuousOn (fun ξ : R3 =>
        ∫ x₂ in Icc (-1 : ℝ) 1, osc (ξ 1) x₂ * J1 t s (ξ 0) (ξ 2) x₂) U := by
      refine MeasureTheory.continuousOn_of_dominated
        (bound := fun _ : ℝ => KJ1 t s * M0) ?_ ?_ (integrableOn_const (by simp)) ?_
      · intro ξ hξ
        exact ((continuous_osc_x (ξ 1)).mul ((continuousOn_J1 ht1).comp_continuous
          (f := fun x₂ => (ξ 0, (ξ 2, x₂))) (by fun_prop)
          (fun _ => (hU_sub hξ).1))).aestronglyMeasurable
      · intro ξ hξ
        filter_upwards with x₂
        rw [norm_mul, norm_osc, one_mul]
        have hle2 : (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
          calc (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
                Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₂]) (by linarith)
            _ = 1 := Real.one_rpow _
        calc ‖J1 t s (ξ 0) (ξ 2) x₂‖
            ≤ KJ1 t s * |ξ 0| ^ (-(2 - 2 * t)) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) :=
              norm_J1_le ht1 ht2 (hU_sub hξ).1 _ _
          _ ≤ KJ1 t s * M0 * 1 := by
                have hK := KJ1_nonneg (s := s) ht1 ht2
                exact mul_le_mul (mul_le_mul_of_nonneg_left (hpow_le ξ hξ) hK) hle2
                  (by positivity) (mul_nonneg hK (by positivity))
          _ = KJ1 t s * M0 := mul_one _
      · filter_upwards with x₂
        have hosc : ContinuousOn (fun ξ : R3 => osc (ξ 1) x₂) U :=
          ((continuous_osc_xi x₂).comp hcont1).continuousOn
        have hJ : ContinuousOn (fun ξ : R3 => J1 t s (ξ 0) (ξ 2) x₂) U :=
          (continuousOn_J1 ht1).comp (f := fun ξ : R3 => (ξ 0, (ξ 2, x₂)))
            (hcont0.prodMk (hcont2.prodMk continuous_const)).continuousOn
            (fun ξ hξ => (hU_sub hξ).1)
        exact hosc.mul hJ
    have hIoi : ContinuousOn (fun ξ : R3 =>
        ∫ x₂ in Ioi (1 : ℝ), osc (ξ 1) x₂ * d2J1 t s (ξ 0) (ξ 2) x₂) U := by
      refine MeasureTheory.continuousOn_of_dominated
        (bound := fun x₂ : ℝ => (KdJ1 t s * M0) * (1 + x₂ ^ 2) ^ (-t))
        ?_ ?_ ((integrable_one_add_sq_rpow t ht1).const_mul _).integrableOn ?_
      · intro ξ hξ
        exact ((continuous_osc_x (ξ 1)).mul ((continuousOn_d2J1 ht1).comp_continuous
          (f := fun x₂ => (ξ 0, (ξ 2, x₂))) (by fun_prop)
          (fun _ => (hU_sub hξ).1))).aestronglyMeasurable
      · intro ξ hξ
        filter_upwards with x₂
        rw [norm_mul, norm_osc, one_mul]
        calc ‖d2J1 t s (ξ 0) (ξ 2) x₂‖
            ≤ KdJ1 t s * |ξ 0| ^ (-(2 - 2 * t)) * (1 + x₂ ^ 2) ^ (-t) :=
              norm_d2J1_le ht1 ht2 (hU_sub hξ).1 _ _
          _ ≤ (KdJ1 t s * M0) * (1 + x₂ ^ 2) ^ (-t) := by
                gcongr
                · exact KdJ1_nonneg ht1 ht2
                · exact hpow_le ξ hξ
      · filter_upwards with x₂
        have hosc : ContinuousOn (fun ξ : R3 => osc (ξ 1) x₂) U :=
          ((continuous_osc_xi x₂).comp hcont1).continuousOn
        have hdJ : ContinuousOn (fun ξ : R3 => d2J1 t s (ξ 0) (ξ 2) x₂) U :=
          (continuousOn_d2J1 ht1).comp (f := fun ξ : R3 => (ξ 0, (ξ 2, x₂)))
            (hcont0.prodMk (hcont2.prodMk continuous_const)).continuousOn
            (fun ξ hξ => (hU_sub hξ).1)
        exact hosc.mul hdJ
    have hIio : ContinuousOn (fun ξ : R3 =>
        ∫ x₂ in Iio (-1 : ℝ), osc (ξ 1) x₂ * d2J1 t s (ξ 0) (ξ 2) x₂) U := by
      refine MeasureTheory.continuousOn_of_dominated
        (bound := fun x₂ : ℝ => (KdJ1 t s * M0) * (1 + x₂ ^ 2) ^ (-t))
        ?_ ?_ ((integrable_one_add_sq_rpow t ht1).const_mul _).integrableOn ?_
      · intro ξ hξ
        exact ((continuous_osc_x (ξ 1)).mul ((continuousOn_d2J1 ht1).comp_continuous
          (f := fun x₂ => (ξ 0, (ξ 2, x₂))) (by fun_prop)
          (fun _ => (hU_sub hξ).1))).aestronglyMeasurable
      · intro ξ hξ
        filter_upwards with x₂
        rw [norm_mul, norm_osc, one_mul]
        calc ‖d2J1 t s (ξ 0) (ξ 2) x₂‖
            ≤ KdJ1 t s * |ξ 0| ^ (-(2 - 2 * t)) * (1 + x₂ ^ 2) ^ (-t) :=
              norm_d2J1_le ht1 ht2 (hU_sub hξ).1 _ _
          _ ≤ (KdJ1 t s * M0) * (1 + x₂ ^ 2) ^ (-t) := by
                gcongr
                · exact KdJ1_nonneg ht1 ht2
                · exact hpow_le ξ hξ
      · filter_upwards with x₂
        have hosc : ContinuousOn (fun ξ : R3 => osc (ξ 1) x₂) U :=
          ((continuous_osc_xi x₂).comp hcont1).continuousOn
        have hdJ : ContinuousOn (fun ξ : R3 => d2J1 t s (ξ 0) (ξ 2) x₂) U :=
          (continuousOn_d2J1 ht1).comp (f := fun ξ : R3 => (ξ 0, (ξ 2, x₂)))
            (hcont0.prodMk (hcont2.prodMk continuous_const)).continuousOn
            (fun ξ hξ => (hU_sub hξ).1)
        exact hosc.mul hdJ
    have hC : ContinuousOn (fun ξ : R3 => oscC (ξ 1)) U := by
      unfold oscC
      refine ContinuousOn.inv₀
        (continuous_const.mul (Complex.continuous_ofReal.comp hcont1)).continuousOn
        (fun ξ hξ => mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
          (Complex.ofReal_ne_zero.mpr (hU_sub hξ).2))
    have hb1 : ContinuousOn (fun ξ : R3 => osc (ξ 1) (-1) * J1 t s (ξ 0) (ξ 2) (-1)) U :=
      ((continuous_osc_xi (-1)).comp hcont1).continuousOn.mul
        ((continuousOn_J1 ht1).comp (f := fun ξ : R3 => (ξ 0, (ξ 2, (-1 : ℝ))))
          (hcont0.prodMk (hcont2.prodMk continuous_const)).continuousOn
          (fun ξ hξ => (hU_sub hξ).1))
    have hb2 : ContinuousOn (fun ξ : R3 => osc (ξ 1) 1 * J1 t s (ξ 0) (ξ 2) 1) U :=
      ((continuous_osc_xi 1).comp hcont1).continuousOn.mul
        ((continuousOn_J1 ht1).comp (f := fun ξ : R3 => (ξ 0, (ξ 2, (1 : ℝ))))
          (hcont0.prodMk (hcont2.prodMk continuous_const)).continuousOn
          (fun ξ hξ => (hU_sub hξ).1))
    exact hbox.add (hC.mul (((hb1.sub hb2).sub hIoi).sub hIio))
  exact (hcontU.continuousAt (hU_open.mem_nhds (Metric.mem_ball_self hδ))).continuousWithinAt

lemma continuousOn_gFull {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1) :
    ContinuousOn (gFull t s) {ξ : R3 | ξ 0 ≠ 0 ∧ ξ 1 ≠ 0 ∧ ξ 2 ≠ 0} := by
  unfold gFull
  have h1 : ContinuousOn (g1 t s) {ξ : R3 | ξ 0 ≠ 0 ∧ ξ 1 ≠ 0 ∧ ξ 2 ≠ 0} :=
    (continuousOn_g1 ht1 ht2).mono (fun ξ h => ⟨h.1, h.2.1⟩)
  have h2 : ContinuousOn (fun ξ => g1 t s (permR3 swap01 ξ))
      {ξ : R3 | ξ 0 ≠ 0 ∧ ξ 1 ≠ 0 ∧ ξ 2 ≠ 0} :=
    (continuousOn_g1 ht1 ht2).comp (permR3 swap01).continuous.continuousOn
      (fun ξ h => ⟨by simpa [permR3_apply, swap01] using h.2.1,
        by simpa [permR3_apply, swap01] using h.1⟩)
  have h3 : ContinuousOn (fun ξ => g1 t s (permR3 swap02 ξ))
      {ξ : R3 | ξ 0 ≠ 0 ∧ ξ 1 ≠ 0 ∧ ξ 2 ≠ 0} :=
    (continuousOn_g1 ht1 ht2).comp (permR3 swap02).continuous.continuousOn
      (fun ξ h => ⟨by simpa [permR3_apply, swap02] using h.2.2,
        by
          have h1 : swap02 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
          simpa [permR3_apply, h1] using h.2.1⟩)
  exact (h1.add h2).add h3

/-! ### Section 4b: Global Distributional Representation, Uniqueness, and Sufficiency -/

/-- `f1` as a function on `R3`. -/
noncomputable def f1R3 (t s : ℝ) (x : R3) : ℂ :=
  f1Raw t s (x 0) (x 1) (x 2)

lemma targetF_eq_sum_f1 (t s : ℝ) (x : R3) :
    targetF t s x = f1R3 t s x + f1R3 t s (permR3 swap01 x) + f1R3 t s (permR3 swap02 x) := by
  unfold targetF f1R3 f1Raw
  have h0 : polyP x = rawP (x 0) (x 1) (x 2) := polyP_eq_rawP x
  have h1 : rawP (permR3 swap01 x 0) (permR3 swap01 x 1) (permR3 swap01 x 2) = polyP x := by
    rw [← polyP_eq_rawP, polyP_permR3]
  have h2 : rawP (permR3 swap02 x 0) (permR3 swap02 x 1) (permR3 swap02 x 2) = polyP x := by
    rw [← polyP_eq_rawP, polyP_permR3]
  have hs1 : permR3 swap01 x 0 = x 1 := by simp [permR3_apply, swap01]
  have hs2 : permR3 swap02 x 0 = x 2 := by simp [permR3_apply, swap02]
  rw [h1, h2, h0, hs1, hs2]
  unfold zExp
  push_cast
  ring

/-- Polynomial decay bound for any Schwartz function on `R3`. -/
lemma schwartz_decay_eight (φ : SchwartzMap R3 ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : R3,
      ‖φ x‖ ≤ C / ((1 + (x 0) ^ 2) ^ 2 * (1 + (x 1) ^ 2) * (1 + (x 2) ^ 2)) := by
  set S0 : ℝ := SchwartzMap.seminorm ℝ 0 0 φ
  set S8 : ℝ := SchwartzMap.seminorm ℝ 8 0 φ
  have hS0 : 0 ≤ S0 := apply_nonneg (SchwartzMap.seminorm ℝ 0 0) φ
  have hS8 : 0 ≤ S8 := apply_nonneg (SchwartzMap.seminorm ℝ 8 0) φ
  refine ⟨8 * (S0 + S8), by positivity, fun x => ?_⟩
  have h0 : ‖φ x‖ ≤ S0 := by
    simpa [pow_zero, one_mul] using SchwartzMap.norm_pow_mul_le_seminorm ℝ φ 0 x
  have h8 : ‖x‖ ^ 8 * ‖φ x‖ ≤ S8 := SchwartzMap.norm_pow_mul_le_seminorm ℝ φ 8 x
  have hden_pos : 0 < (1 + (x 0) ^ 2) ^ 2 * (1 + (x 1) ^ 2) * (1 + (x 2) ^ 2) := by positivity
  rw [le_div_iff₀ hden_pos]
  have hsq := norm_sq_R3 x
  have hx0 : (x 0) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have hx1 : (x 1) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
  have hx2 : (x 2) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hprod : (1 + (x 0) ^ 2) ^ 2 * (1 + (x 1) ^ 2) * (1 + (x 2) ^ 2) ≤ (1 + ‖x‖ ^ 2) ^ 4 := by
    have h1 : (1 + (x 0) ^ 2) ^ 2 ≤ (1 + ‖x‖ ^ 2) ^ 2 := by
      gcongr
    have h2 : (1 + (x 1) ^ 2) * (1 + (x 2) ^ 2) ≤ (1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
      gcongr
    calc (1 + (x 0) ^ 2) ^ 2 * (1 + (x 1) ^ 2) * (1 + (x 2) ^ 2)
        = (1 + (x 0) ^ 2) ^ 2 * ((1 + (x 1) ^ 2) * (1 + (x 2) ^ 2)) := by ring
      _ ≤ (1 + ‖x‖ ^ 2) ^ 2 * ((1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2)) := by gcongr
      _ = (1 + ‖x‖ ^ 2) ^ 4 := by ring
  have hpow4 : (1 + ‖x‖ ^ 2) ^ 4 ≤ 8 * (1 + ‖x‖ ^ 8) := by
    set u : ℝ := ‖x‖ ^ 2
    have hu : 0 ≤ u := sq_nonneg _
    have hu4 : u ^ 4 = ‖x‖ ^ 8 := by simp only [u]; ring
    rw [← hu4]
    nlinarith [sq_nonneg (u - 1), sq_nonneg (u ^ 2 - 1), sq_nonneg (u ^ 2 - u)]
  calc ‖φ x‖ * ((1 + (x 0) ^ 2) ^ 2 * (1 + (x 1) ^ 2) * (1 + (x 2) ^ 2))
      ≤ ‖φ x‖ * (8 * (1 + ‖x‖ ^ 8)) :=
          mul_le_mul_of_nonneg_left (le_trans hprod hpow4) (norm_nonneg _)
    _ = 8 * (‖φ x‖ + ‖x‖ ^ 8 * ‖φ x‖) := by ring
    _ ≤ 8 * (S0 + S8) := by linarith

/-- `schwartzFourier φ` coincides with Mathlib's `SchwartzMap.fourierTransformCLM ℂ φ` rescaled. -/
lemma schwartzFourier_eq_fourier (φ : SchwartzMap R3 ℂ) (x : R3) :
    schwartzFourier φ x = (SchwartzMap.fourierTransformCLM ℂ φ) ((2 * Real.pi)⁻¹ • x) := by
  rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe, Real.fourier_eq]
  unfold schwartzFourier
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 2
  rw [real_inner_smul_right]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hreal : 2 * Real.pi * -((2 * Real.pi)⁻¹ * @inner ℝ _ _ ξ x) = -(@inner ℝ _ _ ξ x) := by
    field_simp [hpi]
  rw [hreal, real_inner_comm ξ x]
  push_cast
  ring

lemma schwartzFourier_decay_eight (φ : SchwartzMap R3 ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : R3,
      ‖schwartzFourier φ x‖ ≤ C / ((1 + (x 0) ^ 2) ^ 2 * (1 + (x 1) ^ 2) * (1 + (x 2) ^ 2)) := by
  obtain ⟨C, hC, hbd⟩ := schwartz_decay_eight (SchwartzMap.fourierTransformCLM ℂ φ)
  set c : ℝ := (2 * Real.pi) ^ 2
  have hc1 : 1 ≤ c := by
    have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith
  refine ⟨C * c ^ 4, by positivity, fun x => ?_⟩
  rw [schwartzFourier_eq_fourier]
  have hscale : ∀ i : Fin 3,
      1 + (x i) ^ 2 ≤ c * (1 + (((2 * Real.pi)⁻¹ • x) i) ^ 2) := by
    intro i
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hval : c * (((2 * Real.pi)⁻¹ • x) i) ^ 2 = (x i) ^ 2 := by
      simp only [c, PiLp.smul_apply, smul_eq_mul, mul_pow, inv_pow]
      field_simp [hpi]
    calc 1 + (x i) ^ 2 ≤ c + (x i) ^ 2 := by linarith
      _ = c * (1 + (((2 * Real.pi)⁻¹ • x) i) ^ 2) := by rw [mul_add, mul_one, hval]
  have hden : (1 + (x 0) ^ 2) ^ 2 * (1 + (x 1) ^ 2) * (1 + (x 2) ^ 2) ≤
      c ^ 4 * ((1 + (((2 * Real.pi)⁻¹ • x) 0) ^ 2) ^ 2 *
        (1 + (((2 * Real.pi)⁻¹ • x) 1) ^ 2) * (1 + (((2 * Real.pi)⁻¹ • x) 2) ^ 2)) := by
    have h0 : (1 + (x 0) ^ 2) ^ 2 ≤ c ^ 2 * (1 + (((2 * Real.pi)⁻¹ • x) 0) ^ 2) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hscale 0) 2
    have h1 := hscale 1
    have h2 := hscale 2
    calc (1 + (x 0) ^ 2) ^ 2 * (1 + (x 1) ^ 2) * (1 + (x 2) ^ 2)
        ≤ (c ^ 2 * (1 + (((2 * Real.pi)⁻¹ • x) 0) ^ 2) ^ 2) *
            (c * (1 + (((2 * Real.pi)⁻¹ • x) 1) ^ 2)) *
            (c * (1 + (((2 * Real.pi)⁻¹ • x) 2) ^ 2)) := by gcongr
      _ = c ^ 4 * ((1 + (((2 * Real.pi)⁻¹ • x) 0) ^ 2) ^ 2 *
            (1 + (((2 * Real.pi)⁻¹ • x) 1) ^ 2) * (1 + (((2 * Real.pi)⁻¹ • x) 2) ^ 2)) := by ring
  have hden1 : 0 < (1 + (x 0) ^ 2) ^ 2 * (1 + (x 1) ^ 2) * (1 + (x 2) ^ 2) := by positivity
  have hden2 : 0 < (1 + (((2 * Real.pi)⁻¹ • x) 0) ^ 2) ^ 2 *
      (1 + (((2 * Real.pi)⁻¹ • x) 1) ^ 2) * (1 + (((2 * Real.pi)⁻¹ • x) 2) ^ 2) := by positivity
  have hx := hbd ((2 * Real.pi)⁻¹ • x)
  rw [le_div_iff₀ hden2] at hx
  rw [le_div_iff₀ hden1]
  calc ‖(SchwartzMap.fourierTransformCLM ℂ φ) ((2 * Real.pi)⁻¹ • x)‖ *
        ((1 + (x 0) ^ 2) ^ 2 * (1 + (x 1) ^ 2) * (1 + (x 2) ^ 2))
      ≤ ‖(SchwartzMap.fourierTransformCLM ℂ φ) ((2 * Real.pi)⁻¹ • x)‖ *
        (c ^ 4 * ((1 + (((2 * Real.pi)⁻¹ • x) 0) ^ 2) ^ 2 *
          (1 + (((2 * Real.pi)⁻¹ • x) 1) ^ 2) * (1 + (((2 * Real.pi)⁻¹ • x) 2) ^ 2))) :=
        mul_le_mul_of_nonneg_left hden (norm_nonneg _)
    _ = c ^ 4 * (‖(SchwartzMap.fourierTransformCLM ℂ φ) ((2 * Real.pi)⁻¹ • x)‖ *
        ((1 + (((2 * Real.pi)⁻¹ • x) 0) ^ 2) ^ 2 *
          (1 + (((2 * Real.pi)⁻¹ • x) 1) ^ 2) * (1 + (((2 * Real.pi)⁻¹ • x) 2) ^ 2))) := by ring
    _ ≤ c ^ 4 * C := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = C * c ^ 4 := by ring

lemma integrable_inv_one_add_sq : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := by
  have h := integrable_one_add_sq_rpow 1 (by norm_num)
  refine h.congr (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [Real.rpow_neg_one]

lemma integrable_abs_rpow_mul_inv {t : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1) :
    Integrable (fun u : ℝ => |u| ^ (-(2 - 2 * t)) * (1 + u ^ 2)⁻¹) volume := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ => |u| ^ (-(2 - 2 * t)) * (1 + u ^ 2)⁻¹) volume :=
    ((continuous_abs.measurable.pow_const _).mul (by fun_prop)).aestronglyMeasurable
  have h1 : IntegrableOn (fun u : ℝ => |u| ^ (-(2 - 2 * t)) * (1 + u ^ 2)⁻¹) (Ioc 0 1) volume := by
    have hgt : -1 < -(2 - 2 * t) := by linarith
    have hrpow : IntegrableOn (fun u : ℝ => u ^ (-(2 - 2 * t))) (Ioc 0 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' hgt).1
    refine hrpow.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    rw [Real.norm_of_nonneg (by positivity), abs_of_pos hu0]
    have hinv : (1 + u ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg u])
    calc u ^ (-(2 - 2 * t)) * (1 + u ^ 2)⁻¹ ≤ u ^ (-(2 - 2 * t)) * 1 := by gcongr
      _ = u ^ (-(2 - 2 * t)) := mul_one _
  have h2 : IntegrableOn (fun u : ℝ => |u| ^ (-(2 - 2 * t)) * (1 + u ^ 2)⁻¹) (Ioi 1) volume := by
    refine integrable_inv_one_add_sq.integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 ≤ u := le_of_lt hu
    rw [Real.norm_of_nonneg (by positivity), abs_of_pos (lt_trans zero_lt_one hu)]
    have hpow : u ^ (-(2 - 2 * t)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hu1 (by linarith)
    calc u ^ (-(2 - 2 * t)) * (1 + u ^ 2)⁻¹ ≤ 1 * (1 + u ^ 2)⁻¹ := by gcongr
      _ = (1 + u ^ 2)⁻¹ := one_mul _
  have hpos : IntegrableOn (fun u : ℝ => |u| ^ (-(2 - 2 * t)) * (1 + u ^ 2)⁻¹) (Ioi 0) volume := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
      ext u; simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro hu; by_cases h : u ≤ 1
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr (lt_of_not_ge h)
      · rintro (⟨hu, _⟩ | hu); exact hu; exact lt_trans zero_lt_one hu
    rw [hunion]; exact h1.union h2
  have hneg : IntegrableOn (fun u : ℝ => |u| ^ (-(2 - 2 * t)) * (1 + u ^ 2)⁻¹) (Iio 0) volume := by
    have hcomp := hpos.comp_neg
    have hpre : -Ioi (0 : ℝ) = Iio 0 := by ext u; simp
    rw [hpre] at hcomp
    simpa [abs_neg, neg_sq] using hcomp
  have huniv : (univ : Set ℝ) =ᵐ[volume] ((Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ)) := by
    have h1 : ∀ᵐ x : ℝ ∂volume, (x ∈ (univ : Set ℝ)) = (x ∈ (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ)) := by
      rw [ae_iff]
      have hsub :
          {x : ℝ | ¬((x ∈ (univ : Set ℝ)) = (x ∈ (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ)))} ⊆ {0} := by
        intro x hx
        simp only [mem_ofPred_eq, mem_univ, eq_iff_iff, true_iff, mem_union, mem_Iio, mem_Ioi,
          not_or, not_lt] at hx
        simp only [mem_singleton_iff]; linarith
      exact measure_mono_null hsub Real.volume_singleton
    exact h1
  rw [← integrableOn_univ, integrableOn_congr_set_ae huniv]
  exact hneg.union hpos

lemma integrable_rpow_prod_schwartz {t : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1)
    (φ : SchwartzMap R3 ℂ) :
    Integrable (fun ξ : R3 => |ξ 0| ^ (-(2 - 2 * t)) * |ξ 1| ^ (-(2 - 2 * t)) * ‖φ ξ‖) volume := by
  obtain ⟨C, hC, hbd⟩ := schwartz_decay_eight φ
  have hprod : Integrable (fun p : ℝ × ℝ × ℝ =>
      C * ((|p.1| ^ (-(2 - 2 * t)) * (1 + p.1 ^ 2)⁻¹) *
        ((|p.2.1| ^ (-(2 - 2 * t)) * (1 + p.2.1 ^ 2)⁻¹) * (1 + p.2.2 ^ 2)⁻¹)))
      (volume.prod (volume.prod volume)) := by
    have h1 := integrable_abs_rpow_mul_inv ht1 ht2
    have h2 := integrable_inv_one_add_sq
    exact (h1.mul_prod (h1.mul_prod h2)).const_mul C
  rw [integrable_R3_iff]
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ × ℝ =>
        |p.1| ^ (-(2 - 2 * t)) * |p.2.1| ^ (-(2 - 2 * t)) * ‖φ (mkR3 p.1 p.2.1 p.2.2)‖)
      volume := by
    have hφ : Continuous (fun p : ℝ × ℝ × ℝ => ‖φ (mkR3 p.1 p.2.1 p.2.2)‖) := by
      have hmk : Continuous (fun p : ℝ × ℝ × ℝ => mkR3 p.1 p.2.1 p.2.2) := by
        have : (fun p : ℝ × ℝ × ℝ => mkR3 p.1 p.2.1 p.2.2) =
            (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ (fun p : ℝ × ℝ × ℝ => ![p.1, p.2.1, p.2.2]) :=
          rfl
        rw [this]
        refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp ?_
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact continuous_fst
        · exact continuous_fst.comp continuous_snd
        · exact continuous_snd.comp continuous_snd
      exact (φ.continuous.comp hmk).norm
    exact (((continuous_abs.comp continuous_fst).measurable.pow_const _).mul
      ((continuous_abs.comp (continuous_fst.comp continuous_snd)).measurable.pow_const _)).mul
      hφ.measurable |>.aestronglyMeasurable
  refine hprod.mono' hmeas ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (by positivity)]
  have hφp := hbd (mkR3 p.1 p.2.1 p.2.2)
  simp only [mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two] at hφp
  have h1sq : (1 + p.1 ^ 2) ≤ (1 + p.1 ^ 2) ^ 2 := by nlinarith [sq_nonneg p.1]
  have hinv_le : (1 + p.1 ^ 2) ^ 2 * (1 + p.2.1 ^ 2) * (1 + p.2.2 ^ 2) ≥
      (1 + p.1 ^ 2) * (1 + p.2.1 ^ 2) * (1 + p.2.2 ^ 2) := by gcongr
  have hφp2 : ‖φ (mkR3 p.1 p.2.1 p.2.2)‖ ≤
      C * ((1 + p.1 ^ 2)⁻¹ * ((1 + p.2.1 ^ 2)⁻¹ * (1 + p.2.2 ^ 2)⁻¹)) := by
    calc ‖φ (mkR3 p.1 p.2.1 p.2.2)‖
        ≤ C / ((1 + p.1 ^ 2) ^ 2 * (1 + p.2.1 ^ 2) * (1 + p.2.2 ^ 2)) := hφp
      _ ≤ C / ((1 + p.1 ^ 2) * (1 + p.2.1 ^ 2) * (1 + p.2.2 ^ 2)) := by
            gcongr
      _ = C * ((1 + p.1 ^ 2)⁻¹ * ((1 + p.2.1 ^ 2)⁻¹ * (1 + p.2.2 ^ 2)⁻¹)) := by
            rw [div_eq_mul_inv, mul_inv, mul_inv]; ring
  calc |p.1| ^ (-(2 - 2 * t)) * |p.2.1| ^ (-(2 - 2 * t)) * ‖φ (mkR3 p.1 p.2.1 p.2.2)‖
      ≤ |p.1| ^ (-(2 - 2 * t)) * |p.2.1| ^ (-(2 - 2 * t)) *
          (C * ((1 + p.1 ^ 2)⁻¹ * ((1 + p.2.1 ^ 2)⁻¹ * (1 + p.2.2 ^ 2)⁻¹))) := by gcongr
    _ = C * ((|p.1| ^ (-(2 - 2 * t)) * (1 + p.1 ^ 2)⁻¹) *
          ((|p.2.1| ^ (-(2 - 2 * t)) * (1 + p.2.1 ^ 2)⁻¹) * (1 + p.2.2 ^ 2)⁻¹)) := by ring

lemma integrable_f1R3_mul_schwartzFourier {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t)
    (φ : SchwartzMap R3 ℂ) :
    Integrable (fun x : R3 => f1R3 t s x * schwartzFourier φ x) volume := by
  obtain ⟨C, hC, hbd⟩ := schwartzFourier_decay_eight φ
  have hprod : Integrable (fun p : ℝ × ℝ × ℝ =>
      C * ((1 + p.1 ^ 2)⁻¹ * ((1 + p.2.1 ^ 2)⁻¹ * (1 + p.2.2 ^ 2)⁻¹)))
      (volume.prod (volume.prod volume)) :=
    (integrable_inv_one_add_sq.mul_prod
      (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq)).const_mul C
  rw [integrable_R3_iff]
  have hmk : Continuous (fun p : ℝ × ℝ × ℝ => mkR3 p.1 p.2.1 p.2.2) := by
    have : (fun p : ℝ × ℝ × ℝ => mkR3 p.1 p.2.1 p.2.2) =
        (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ (fun p : ℝ × ℝ × ℝ => ![p.1, p.2.1, p.2.2]) := rfl
    rw [this]
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  have hsf_cont : Continuous (fun x : R3 => schwartzFourier φ x) := by
    have : (fun x : R3 => schwartzFourier φ x) =
        fun x => (SchwartzMap.fourierTransformCLM ℂ φ) ((2 * Real.pi)⁻¹ • x) :=
      funext (schwartzFourier_eq_fourier φ)
    rw [this]
    exact (SchwartzMap.fourierTransformCLM ℂ φ).continuous.comp
      (continuous_const_smul ((2 * Real.pi)⁻¹ : ℝ))
  have hcont : Continuous (fun p : ℝ × ℝ × ℝ =>
      f1R3 t s (mkR3 p.1 p.2.1 p.2.2) * schwartzFourier φ (mkR3 p.1 p.2.1 p.2.2)) :=
    (continuous_f1Raw_all t s).mul (hsf_cont.comp hmk)
  refine hprod.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with p
  rw [norm_mul]
  have hf1 : ‖f1R3 t s (mkR3 p.1 p.2.1 p.2.2)‖ ≤ 1 + p.1 ^ 2 := by
    change ‖f1Raw t s p.1 p.2.1 p.2.2‖ ≤ 1 + p.1 ^ 2
    rw [norm_f1Raw]
    have hPle : (rawP p.1 p.2.1 p.2.2) ^ (-t) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (rawP_ge_one _ _ _) (by linarith)
    have habs : |p.1| ≤ 1 + p.1 ^ 2 := by
      nlinarith [sq_nonneg (|p.1| - 1), abs_nonneg p.1, sq_abs p.1]
    calc |p.1| * (rawP p.1 p.2.1 p.2.2) ^ (-t) ≤ |p.1| * 1 := by gcongr
      _ = |p.1| := mul_one _
      _ ≤ 1 + p.1 ^ 2 := habs
  have hsf := hbd (mkR3 p.1 p.2.1 p.2.2)
  simp only [mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two] at hsf
  calc ‖f1R3 t s (mkR3 p.1 p.2.1 p.2.2)‖ * ‖schwartzFourier φ (mkR3 p.1 p.2.1 p.2.2)‖
      ≤ (1 + p.1 ^ 2) * (C / ((1 + p.1 ^ 2) ^ 2 * (1 + p.2.1 ^ 2) * (1 + p.2.2 ^ 2))) :=
        mul_le_mul hf1 hsf (norm_nonneg _) (by positivity)
    _ = C * ((1 + p.1 ^ 2)⁻¹ * ((1 + p.2.1 ^ 2)⁻¹ * (1 + p.2.2 ^ 2)⁻¹)) := by
        have h1 : (1 : ℝ) + p.1 ^ 2 ≠ 0 := by positivity
        have h2 : (1 : ℝ) + p.2.1 ^ 2 ≠ 0 := by positivity
        have h3 : (1 : ℝ) + p.2.2 ^ 2 ≠ 0 := by positivity
        field_simp

/-- Truncated 2D integral `F1Trunc t s M ξ = ∫_{[-M,M]²} e^{-i(ξ₀x₁+ξ₁x₂)} H1(ξ₂;x₁,x₂) dx₁dx₂`. -/
noncomputable def F1Trunc (t s M : ℝ) (ξ : R3) : ℂ :=
  ∫ x₁ in Icc (-M) M, ∫ x₂ in Icc (-M) M, osc (ξ 0) x₁ * osc (ξ 1) x₂ * H1 t s (ξ 2) x₁ x₂

/-- Constant for uniform bound on `F1Trunc`. -/
noncomputable def KTrunc (t s : ℝ) : ℝ :=
  let KA := C0 t / (1 - t) + 4 * C0 t + 4 * ((1 + 2 * ‖zExp t s‖) * C0 t) / (2 * t - 1)
  let KB := (2 * ‖zExp t s‖ * C0 t) / (1 - t) + 4 * (2 * ‖zExp t s‖ * C0 t) +
    4 * ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) / (2 * t - 1)
  KA / (1 - t) + 4 * KA + 4 * KB / (2 * t - 1)

lemma norm_F1Trunc_le {t s M : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1) (hM : 0 < M)
    {ξ : R3} (hξ0 : ξ 0 ≠ 0) (hξ1 : ξ 1 ≠ 0) :
    ‖F1Trunc t s M ξ‖ ≤
      KTrunc t s * |ξ 0| ^ (-(2 - 2 * t)) * |ξ 1| ^ (-(2 - 2 * t)) := by
  -- Swap `x₁` and `x₂` on the compact rectangle `[-M, M] × [-M, M]`
  set uM : ℝ → ℂ := fun x₂ => ∫ x₁ in Icc (-M) M, osc (ξ 0) x₁ * H1 t s (ξ 2) x₁ x₂
  set uM' : ℝ → ℂ := fun x₂ => ∫ x₁ in Icc (-M) M, osc (ξ 0) x₁ * d2H1 t s (ξ 2) x₁ x₂
  have hswap : F1Trunc t s M ξ = ∫ x₂ in Icc (-M) M, osc (ξ 1) x₂ * uM x₂ := by
    unfold F1Trunc
    have hcont2 : Continuous (fun p : ℝ × ℝ =>
        osc (ξ 0) p.1 * osc (ξ 1) p.2 * H1 t s (ξ 2) p.1 p.2) :=
      (((continuous_osc_x (ξ 0)).comp continuous_fst).mul
        ((continuous_osc_x (ξ 1)).comp continuous_snd)).mul
        ((continuous_H1 ht1).comp (f := fun p : ℝ × ℝ => (ξ 2, (p.1, p.2)))
          (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
    have hint_prod : Integrable (Function.uncurry fun x₁ x₂ : ℝ =>
        osc (ξ 0) x₁ * osc (ξ 1) x₂ * H1 t s (ξ 2) x₁ x₂)
        ((volume.restrict (Icc (-M) M)).prod (volume.restrict (Icc (-M) M))) := by
      have hsub : IntegrableOn (fun p : ℝ × ℝ =>
          osc (ξ 0) p.1 * osc (ξ 1) p.2 * H1 t s (ξ 2) p.1 p.2)
          (Icc (-M) M ×ˢ Icc (-M) M) (volume.prod volume) :=
        hcont2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [IntegrableOn, ← Measure.prod_restrict] at hsub
      exact hsub
    rw [MeasureTheory.integral_integral_swap hint_prod]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x₂ _ => ?_)
    have hmul : (fun x₁ => osc (ξ 0) x₁ * osc (ξ 1) x₂ * H1 t s (ξ 2) x₁ x₂) =
        fun x₁ => osc (ξ 1) x₂ * (osc (ξ 0) x₁ * H1 t s (ξ 2) x₁ x₂) := by
      funext x₁; ring
    rw [hmul, MeasureTheory.integral_const_mul]
  rw [hswap]
  have hderiv : ∀ x₂, HasDerivAt uM (uM' x₂) x₂ := by
    intro x₂
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Icc (-M) M))
      (F := fun u x₁ => osc (ξ 0) x₁ * H1 t s (ξ 2) x₁ u)
      (F' := fun u x₁ => osc (ξ 0) x₁ * d2H1 t s (ξ 2) x₁ u)
      (s := univ) Filter.univ_mem
      (bound := fun _ => 2 * ‖zExp t s‖ * C0 t)
      ?_ ?_ ?_ ?_ (integrableOn_const (by simp)) ?_).2
    · exact Filter.Eventually.of_forall (fun u =>
        ((continuous_osc_x (ξ 0)).mul ((continuous_H1 ht1).comp
          (f := fun x₁ => (ξ 2, (x₁, u)))
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).aestronglyMeasurable)
    · exact ((continuous_osc_x (ξ 0)).mul ((continuous_H1 ht1).comp
        (f := fun x₁ => (ξ 2, (x₁, x₂)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).integrableOn_Icc
    · exact ((continuous_osc_x (ξ 0)).mul ((continuous_d2H1 ht1).comp
        (f := fun x₁ => (ξ 2, (x₁, x₂)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
    · filter_upwards with x₁ u _
      rw [norm_mul, norm_osc, one_mul]
      have hle1 : (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
        calc (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₁]) (by linarith)
          _ = 1 := Real.one_rpow _
      have hle2 : (1 + u ^ 2) ^ (-t) ≤ 1 := by
        calc (1 + u ^ 2) ^ (-t) ≤ (1 : ℝ) ^ (-t) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg u]) (by linarith)
          _ = 1 := Real.one_rpow _
      calc ‖d2H1 t s (ξ 2) x₁ u‖
          ≤ (2 * ‖zExp t s‖ * C0 t) * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + u ^ 2) ^ (-t) :=
            norm_d2H1_le ht1 _ _ _
        _ ≤ (2 * ‖zExp t s‖ * C0 t) * 1 * 1 := by
              have h0 := C0_nonneg t
              exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 (by positivity)) hle2
                (by positivity) (by positivity)
        _ = 2 * ‖zExp t s‖ * C0 t := by ring
    · filter_upwards with x₁ u _
      exact (hasDerivAt_H1_x2 ht1 (ξ 2) x₁ u).const_mul (osc (ξ 0) x₁)
  have hcont_uM : Continuous uM := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun _ : ℝ => C0 t) ?_ ?_ (integrableOn_const (by simp)) ?_
    · intro x₂
      exact ((continuous_osc_x (ξ 0)).mul ((continuous_H1 ht1).comp
        (f := fun x₁ => (ξ 2, (x₁, x₂)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
    · intro x₂; filter_upwards with x₁
      rw [norm_mul, norm_osc, one_mul]
      have hle1 : (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
        calc (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₁]) (by linarith)
          _ = 1 := Real.one_rpow _
      have hle2 : (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
        calc (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₂]) (by linarith)
          _ = 1 := Real.one_rpow _
      calc ‖H1 t s (ξ 2) x₁ x₂‖
          ≤ C0 t * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) :=
            norm_H1_le _ _ _
        _ ≤ C0 t * 1 * 1 := by
              have h0 := C0_nonneg t
              exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 h0) hle2
                (by positivity) (by linarith)
        _ = C0 t := by ring
    · filter_upwards with x₁
      exact continuous_const.mul ((continuous_H1 ht1).comp (f := fun x₂ => (ξ 2, (x₁, x₂)))
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have hcont_uM' : Continuous uM' := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun _ : ℝ => 2 * ‖zExp t s‖ * C0 t) ?_ ?_ (integrableOn_const (by simp)) ?_
    · intro x₂
      exact ((continuous_osc_x (ξ 0)).mul ((continuous_d2H1 ht1).comp
        (f := fun x₁ => (ξ 2, (x₁, x₂)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
    · intro x₂; filter_upwards with x₁
      rw [norm_mul, norm_osc, one_mul]
      have hle1 : (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
        calc (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₁]) (by linarith)
          _ = 1 := Real.one_rpow _
      have hle2 : (1 + x₂ ^ 2) ^ (-t) ≤ 1 := by
        calc (1 + x₂ ^ 2) ^ (-t) ≤ (1 : ℝ) ^ (-t) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₂]) (by linarith)
          _ = 1 := Real.one_rpow _
      calc ‖d2H1 t s (ξ 2) x₁ x₂‖
          ≤ (2 * ‖zExp t s‖ * C0 t) * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₂ ^ 2) ^ (-t) :=
            norm_d2H1_le ht1 _ _ _
        _ ≤ (2 * ‖zExp t s‖ * C0 t) * 1 * 1 := by
              have h0 := C0_nonneg t
              exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 (by positivity)) hle2
                (by positivity) (by positivity)
        _ = 2 * ‖zExp t s‖ * C0 t := by ring
    · filter_upwards with x₁
      exact continuous_const.mul ((continuous_d2H1 ht1).comp (f := fun x₂ => (ξ 2, (x₁, x₂)))
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  set KA : ℝ := C0 t / (1 - t) + 4 * C0 t + 4 * ((1 + 2 * ‖zExp t s‖) * C0 t) / (2 * t - 1)
  set KB : ℝ := (2 * ‖zExp t s‖ * C0 t) / (1 - t) + 4 * (2 * ‖zExp t s‖ * C0 t) +
    4 * ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) / (2 * t - 1)
  have hKA : 0 ≤ KA := by
    have h1 : 0 < 1 - t := by linarith
    have h2 : 0 < 2 * t - 1 := by linarith
    have h0 := C0_nonneg t
    positivity
  have hKB : 0 ≤ KB := by
    have h1 : 0 < 1 - t := by linarith
    have h2 : 0 < 2 * t - 1 := by linarith
    have h0 := C0_nonneg t
    positivity
  have hbuM : ∀ x₂, ‖uM x₂‖ ≤ KA * |ξ 0| ^ (-(2 - 2 * t)) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) := by
    intro x₂
    have h := norm_trunc1D_le ht1 ht2 hξ0 hM
      (A := C0 t * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t))
      (B := (1 + 2 * ‖zExp t s‖) * C0 t * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t))
      (mul_nonneg (C0_nonneg t) (by positivity))
      (mul_nonneg (mul_nonneg (by positivity) (C0_nonneg t)) (by positivity))
      (fun x₁ => hasDerivAt_H1_x1 ht1 (ξ 2) x₁ x₂)
      ((continuous_H1 ht1).comp (f := fun x₁ => (ξ 2, (x₁, x₂)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      ((continuous_d1H1 ht1).comp (f := fun x₁ => (ξ 2, (x₁, x₂)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      (fun x₁ => by
        calc ‖H1 t s (ξ 2) x₁ x₂‖
            ≤ C0 t * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) :=
              norm_H1_le _ _ _
          _ = C0 t * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) := by ring)
      (fun x₁ => by
        calc ‖d1H1 t s (ξ 2) x₁ x₂‖
            ≤ ((1 + 2 * ‖zExp t s‖) * C0 t) * (1 + x₁ ^ 2) ^ (-t) *
                (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) := norm_d1H1_le ht1 _ _ _
          _ = (1 + 2 * ‖zExp t s‖) * C0 t * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) *
                (1 + x₁ ^ 2) ^ (-t) := by ring)
    calc ‖uM x₂‖ ≤ _ := h
      _ = KA * |ξ 0| ^ (-(2 - 2 * t)) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) := by simp only [KA]; ring
  have hbuM' : ∀ x₂, ‖uM' x₂‖ ≤ KB * |ξ 0| ^ (-(2 - 2 * t)) * (1 + x₂ ^ 2) ^ (-t) := by
    intro x₂
    have h := norm_trunc1D_le ht1 ht2 hξ0 hM
      (A := (2 * ‖zExp t s‖ * C0 t) * (1 + x₂ ^ 2) ^ (-t))
      (B := ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) * (1 + x₂ ^ 2) ^ (-t))
      (mul_nonneg (mul_nonneg (by positivity) (C0_nonneg t)) (by positivity))
      (mul_nonneg (mul_nonneg (by positivity) (C0_nonneg t)) (by positivity))
      (fun x₁ => hasDerivAt_d2H1_x1 ht1 (ξ 2) x₁ x₂)
      ((continuous_d2H1 ht1).comp (f := fun x₁ => (ξ 2, (x₁, x₂)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      ((continuous_d12H1 ht1).comp (f := fun x₁ => (ξ 2, (x₁, x₂)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      (fun x₁ => by
        calc ‖d2H1 t s (ξ 2) x₁ x₂‖
            ≤ (2 * ‖zExp t s‖ * C0 t) * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) *
                (1 + x₂ ^ 2) ^ (-t) := norm_d2H1_le ht1 _ _ _
          _ = 2 * ‖zExp t s‖ * C0 t * (1 + x₂ ^ 2) ^ (-t) *
                (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) := by ring)
      (fun x₁ => by
        calc ‖d12H1 t s (ξ 2) x₁ x₂‖
            ≤ ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) *
                (1 + x₁ ^ 2) ^ (-t) * (1 + x₂ ^ 2) ^ (-t) := norm_d12H1_le ht1 _ _ _
          _ = ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) * (1 + x₂ ^ 2) ^ (-t) *
                (1 + x₁ ^ 2) ^ (-t) := by ring)
    calc ‖uM' x₂‖ ≤ _ := h
      _ = KB * |ξ 0| ^ (-(2 - 2 * t)) * (1 + x₂ ^ 2) ^ (-t) := by simp only [KB]; ring
  have hfinal := norm_trunc1D_le ht1 ht2 hξ1 hM
    (A := KA * |ξ 0| ^ (-(2 - 2 * t)))
    (B := KB * |ξ 0| ^ (-(2 - 2 * t)))
    (mul_nonneg hKA (by positivity)) (mul_nonneg hKB (by positivity))
    hderiv hcont_uM hcont_uM' hbuM hbuM'
  calc ‖∫ x₂ in Icc (-M) M, osc (ξ 1) x₂ * uM x₂‖ ≤ _ := hfinal
    _ = KTrunc t s * |ξ 0| ^ (-(2 - 2 * t)) * |ξ 1| ^ (-(2 - 2 * t)) := by
        unfold KTrunc; dsimp only; ring

/-- Pointwise convergence `F1Trunc t s (n + 1) ξ → g1 t s ξ` whenever `ξ 0 ≠ 0` and `ξ 1 ≠ 0`. -/
lemma tendsto_F1Trunc_g1 {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1)
    {ξ : R3} (hξ0 : ξ 0 ≠ 0) (hξ1 : ξ 1 ≠ 0) :
    Tendsto (fun n : ℕ => F1Trunc t s ((n : ℝ) + 1) ξ) atTop (nhds (g1 t s ξ)) := by
  set uM : ℕ → ℝ → ℂ := fun n x₂ =>
    ∫ x₁ in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), osc (ξ 0) x₁ * H1 t s (ξ 2) x₁ x₂
  set uM' : ℕ → ℝ → ℂ := fun n x₂ =>
    ∫ x₁ in Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), osc (ξ 0) x₁ * d2H1 t s (ξ 2) x₁ x₂
  set KA : ℝ := C0 t / (1 - t) + 4 * C0 t + 4 * ((1 + 2 * ‖zExp t s‖) * C0 t) / (2 * t - 1)
  set KB : ℝ := (2 * ‖zExp t s‖ * C0 t) / (1 - t) + 4 * (2 * ‖zExp t s‖ * C0 t) +
    4 * ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) / (2 * t - 1)
  have hKA : 0 ≤ KA := by
    have h1 : 0 < 1 - t := by linarith
    have h2 : 0 < 2 * t - 1 := by linarith
    have h0 := C0_nonneg t
    positivity
  have hKB : 0 ≤ KB := by
    have h1 : 0 < 1 - t := by linarith
    have h2 : 0 < 2 * t - 1 := by linarith
    have h0 := C0_nonneg t
    positivity
  have hbuM : ∀ n x₂, ‖uM n x₂‖ ≤
      KA * |ξ 0| ^ (-(2 - 2 * t)) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) := by
    intro n x₂
    have hM : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h := norm_trunc1D_le ht1 ht2 hξ0 hM
      (A := C0 t * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t))
      (B := (1 + 2 * ‖zExp t s‖) * C0 t * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t))
      (mul_nonneg (C0_nonneg t) (by positivity))
      (mul_nonneg (mul_nonneg (by positivity) (C0_nonneg t)) (by positivity))
      (fun x₁ => hasDerivAt_H1_x1 ht1 (ξ 2) x₁ x₂)
      ((continuous_H1 ht1).comp (f := fun x₁ => (ξ 2, (x₁, x₂)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      ((continuous_d1H1 ht1).comp (f := fun x₁ => (ξ 2, (x₁, x₂)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      (fun x₁ => by
        calc ‖H1 t s (ξ 2) x₁ x₂‖
            ≤ C0 t * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) :=
              norm_H1_le _ _ _
          _ = C0 t * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) := by ring)
      (fun x₁ => by
        calc ‖d1H1 t s (ξ 2) x₁ x₂‖
            ≤ ((1 + 2 * ‖zExp t s‖) * C0 t) * (1 + x₁ ^ 2) ^ (-t) *
                (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) := norm_d1H1_le ht1 _ _ _
          _ = (1 + 2 * ‖zExp t s‖) * C0 t * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) *
                (1 + x₁ ^ 2) ^ (-t) := by ring)
    calc ‖uM n x₂‖ ≤ _ := h
      _ = KA * |ξ 0| ^ (-(2 - 2 * t)) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) := by simp only [KA]; ring
  have hbuM' : ∀ n x₂, ‖uM' n x₂‖ ≤
      KB * |ξ 0| ^ (-(2 - 2 * t)) * (1 + x₂ ^ 2) ^ (-t) := by
    intro n x₂
    have hM : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h := norm_trunc1D_le ht1 ht2 hξ0 hM
      (A := (2 * ‖zExp t s‖ * C0 t) * (1 + x₂ ^ 2) ^ (-t))
      (B := ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) * (1 + x₂ ^ 2) ^ (-t))
      (mul_nonneg (mul_nonneg (by positivity) (C0_nonneg t)) (by positivity))
      (mul_nonneg (mul_nonneg (by positivity) (C0_nonneg t)) (by positivity))
      (fun x₁ => hasDerivAt_d2H1_x1 ht1 (ξ 2) x₁ x₂)
      ((continuous_d2H1 ht1).comp (f := fun x₁ => (ξ 2, (x₁, x₂)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      ((continuous_d12H1 ht1).comp (f := fun x₁ => (ξ 2, (x₁, x₂)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      (fun x₁ => by
        calc ‖d2H1 t s (ξ 2) x₁ x₂‖
            ≤ (2 * ‖zExp t s‖ * C0 t) * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) *
                (1 + x₂ ^ 2) ^ (-t) := norm_d2H1_le ht1 _ _ _
          _ = 2 * ‖zExp t s‖ * C0 t * (1 + x₂ ^ 2) ^ (-t) *
                (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) := by ring)
      (fun x₁ => by
        calc ‖d12H1 t s (ξ 2) x₁ x₂‖
            ≤ ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) *
                (1 + x₁ ^ 2) ^ (-t) * (1 + x₂ ^ 2) ^ (-t) := norm_d12H1_le ht1 _ _ _
          _ = ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) * (1 + x₂ ^ 2) ^ (-t) *
                (1 + x₁ ^ 2) ^ (-t) := by ring)
    calc ‖uM' n x₂‖ ≤ _ := h
      _ = KB * |ξ 0| ^ (-(2 - 2 * t)) * (1 + x₂ ^ 2) ^ (-t) := by simp only [KB]; ring
  have hlim_uM : ∀ x₂, Tendsto (fun n => uM n x₂) atTop (nhds (J1 t s (ξ 0) (ξ 2) x₂)) := by
    intro x₂
    have hu'_int : Integrable (fun x₁ => d1H1 t s (ξ 2) x₁ x₂) volume := by
      refine ((integrable_one_add_sq_rpow t ht1).const_mul
        ((1 + 2 * ‖zExp t s‖) * C0 t * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t))).mono'
        ((continuous_d1H1 ht1).comp (f := fun x₁ => (ξ 2, (x₁, x₂)))
          (continuous_const.prodMk (continuous_id.prodMk continuous_const))).aestronglyMeasurable ?_
      filter_upwards with x₁
      calc ‖d1H1 t s (ξ 2) x₁ x₂‖
          ≤ ((1 + 2 * ‖zExp t s‖) * C0 t) * (1 + x₁ ^ 2) ^ (-t) *
              (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) := norm_d1H1_le ht1 _ _ _
        _ = (1 + 2 * ‖zExp t s‖) * C0 t * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) *
              (1 + x₁ ^ 2) ^ (-t) := by ring
    have htop : Tendsto (fun x₁ => H1 t s (ξ 2) x₁ x₂) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun x₁ => by
          calc ‖H1 t s (ξ 2) x₁ x₂‖
              ≤ C0 t * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) :=
                norm_H1_le _ _ _
            _ = (C0 t * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t)) * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) := by
                ring) ?_
      simpa [mul_zero] using (tendsto_one_add_sq_half_sub_top t ht1).const_mul _
    have hbot : Tendsto (fun x₁ => H1 t s (ξ 2) x₁ x₂) atBot (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun x₁ => by
          calc ‖H1 t s (ξ 2) x₁ x₂‖
              ≤ C0 t * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) :=
                norm_H1_le _ _ _
            _ = (C0 t * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t)) * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) := by
                ring) ?_
      simpa [mul_zero] using (tendsto_one_add_sq_half_sub_bot t ht1).const_mul _
    exact tendsto_trunc1D_nat hξ0 zero_lt_one
      (fun x₁ => hasDerivAt_H1_x1 ht1 (ξ 2) x₁ x₂)
      ((continuous_H1 ht1).comp (f := fun x₁ => (ξ 2, (x₁, x₂)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      ((continuous_d1H1 ht1).comp (f := fun x₁ => (ξ 2, (x₁, x₂)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      hu'_int htop hbot
  have hlim_uM' : ∀ x₂, Tendsto (fun n => uM' n x₂) atTop (nhds (d2J1 t s (ξ 0) (ξ 2) x₂)) := by
    intro x₂
    have hu'_int : Integrable (fun x₁ => d12H1 t s (ξ 2) x₁ x₂) volume := by
      refine ((integrable_one_add_sq_rpow t ht1).const_mul
        ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t * (1 + x₂ ^ 2) ^ (-t))).mono'
        ((continuous_d12H1 ht1).comp (f := fun x₁ => (ξ 2, (x₁, x₂)))
          (continuous_const.prodMk (continuous_id.prodMk continuous_const))).aestronglyMeasurable ?_
      filter_upwards with x₁
      calc ‖d12H1 t s (ξ 2) x₁ x₂‖
          ≤ ((6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t) *
              (1 + x₁ ^ 2) ^ (-t) * (1 + x₂ ^ 2) ^ (-t) := norm_d12H1_le ht1 _ _ _
        _ = (6 * ‖zExp t s‖ + 4 * ‖zExp t s‖ * ‖zExp t s - 1‖) * C0 t * (1 + x₂ ^ 2) ^ (-t) *
              (1 + x₁ ^ 2) ^ (-t) := by ring
    have htop : Tendsto (fun x₁ => d2H1 t s (ξ 2) x₁ x₂) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun x₁ => by
          calc ‖d2H1 t s (ξ 2) x₁ x₂‖
              ≤ (2 * ‖zExp t s‖ * C0 t) * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) *
                  (1 + x₂ ^ 2) ^ (-t) := norm_d2H1_le ht1 _ _ _
            _ = (2 * ‖zExp t s‖ * C0 t * (1 + x₂ ^ 2) ^ (-t)) *
                  (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) := by ring) ?_
      simpa [mul_zero] using (tendsto_one_add_sq_half_sub_top t ht1).const_mul _
    have hbot : Tendsto (fun x₁ => d2H1 t s (ξ 2) x₁ x₂) atBot (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun x₁ => by
          calc ‖d2H1 t s (ξ 2) x₁ x₂‖
              ≤ (2 * ‖zExp t s‖ * C0 t) * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) *
                  (1 + x₂ ^ 2) ^ (-t) := norm_d2H1_le ht1 _ _ _
            _ = (2 * ‖zExp t s‖ * C0 t * (1 + x₂ ^ 2) ^ (-t)) *
                  (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) := by ring) ?_
      simpa [mul_zero] using (tendsto_one_add_sq_half_sub_bot t ht1).const_mul _
    exact tendsto_trunc1D_nat hξ0 zero_lt_one
      (fun x₁ => hasDerivAt_d2H1_x1 ht1 (ξ 2) x₁ x₂)
      ((continuous_d2H1 ht1).comp (f := fun x₁ => (ξ 2, (x₁, x₂)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      ((continuous_d12H1 ht1).comp (f := fun x₁ => (ξ 2, (x₁, x₂)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
      hu'_int htop hbot
  -- Rewrite F1Trunc (n+1) via `trunc1D_eq_reg1D` at R = 1 in x₂
  have hEq : ∀ n : ℕ, F1Trunc t s ((n : ℝ) + 1) ξ =
      reg1D (ξ 1) 1 (uM n) (uM' n) +
        oscC (ξ 1) * (osc (ξ 1) ((n : ℝ) + 1) * uM n ((n : ℝ) + 1) -
          osc (ξ 1) (-((n : ℝ) + 1)) * uM n (-((n : ℝ) + 1)) +
          (∫ x₂ in Ioi ((n : ℝ) + 1), osc (ξ 1) x₂ * uM' n x₂) +
          (∫ x₂ in Iio (-((n : ℝ) + 1)), osc (ξ 1) x₂ * uM' n x₂)) := by
    intro n
    set M : ℝ := (n : ℝ) + 1
    have hM1 : (1 : ℝ) ≤ M := by simp only [M]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hswap : F1Trunc t s M ξ = ∫ x₂ in Icc (-M) M, osc (ξ 1) x₂ * uM n x₂ := by
      unfold F1Trunc
      have hcont2 : Continuous (fun p : ℝ × ℝ =>
          osc (ξ 0) p.1 * osc (ξ 1) p.2 * H1 t s (ξ 2) p.1 p.2) :=
        (((continuous_osc_x (ξ 0)).comp continuous_fst).mul
          ((continuous_osc_x (ξ 1)).comp continuous_snd)).mul
          ((continuous_H1 ht1).comp (f := fun p : ℝ × ℝ => (ξ 2, (p.1, p.2)))
            (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
      have hint_prod : Integrable (Function.uncurry fun x₁ x₂ : ℝ =>
          osc (ξ 0) x₁ * osc (ξ 1) x₂ * H1 t s (ξ 2) x₁ x₂)
          ((volume.restrict (Icc (-M) M)).prod (volume.restrict (Icc (-M) M))) := by
        have hsub : IntegrableOn (fun p : ℝ × ℝ =>
            osc (ξ 0) p.1 * osc (ξ 1) p.2 * H1 t s (ξ 2) p.1 p.2)
            (Icc (-M) M ×ˢ Icc (-M) M) (volume.prod volume) :=
          hcont2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        rw [IntegrableOn, ← Measure.prod_restrict] at hsub
        exact hsub
      rw [MeasureTheory.integral_integral_swap hint_prod]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x₂ _ => ?_)
      have hmul : (fun x₁ => osc (ξ 0) x₁ * osc (ξ 1) x₂ * H1 t s (ξ 2) x₁ x₂) =
          fun x₁ => osc (ξ 1) x₂ * (osc (ξ 0) x₁ * H1 t s (ξ 2) x₁ x₂) := by funext x₁; ring
      rw [hmul, MeasureTheory.integral_const_mul]
    rw [hswap]
    have hderiv : ∀ x₂, HasDerivAt (uM n) (uM' n x₂) x₂ := by
      intro x₂
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume.restrict (Icc (-M) M))
        (F := fun u x₁ => osc (ξ 0) x₁ * H1 t s (ξ 2) x₁ u)
        (F' := fun u x₁ => osc (ξ 0) x₁ * d2H1 t s (ξ 2) x₁ u)
        (s := univ) Filter.univ_mem
        (bound := fun _ => 2 * ‖zExp t s‖ * C0 t)
        ?_ ?_ ?_ ?_ (integrableOn_const (by simp)) ?_).2
      · exact Filter.Eventually.of_forall (fun u =>
          ((continuous_osc_x (ξ 0)).mul ((continuous_H1 ht1).comp
            (f := fun x₁ => (ξ 2, (x₁, u)))
            (continuous_const.prodMk
              (continuous_id.prodMk continuous_const)))).aestronglyMeasurable)
      · exact ((continuous_osc_x (ξ 0)).mul ((continuous_H1 ht1).comp
          (f := fun x₁ => (ξ 2, (x₁, x₂)))
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).integrableOn_Icc
      · exact ((continuous_osc_x (ξ 0)).mul ((continuous_d2H1 ht1).comp
          (f := fun x₁ => (ξ 2, (x₁, x₂)))
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
      · filter_upwards with x₁ u _
        rw [norm_mul, norm_osc, one_mul]
        have hle1 : (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
          calc (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
                Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₁]) (by linarith)
            _ = 1 := Real.one_rpow _
        have hle2 : (1 + u ^ 2) ^ (-t) ≤ 1 := by
          calc (1 + u ^ 2) ^ (-t) ≤ (1 : ℝ) ^ (-t) :=
                Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg u]) (by linarith)
            _ = 1 := Real.one_rpow _
        calc ‖d2H1 t s (ξ 2) x₁ u‖
            ≤ (2 * ‖zExp t s‖ * C0 t) * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + u ^ 2) ^ (-t) :=
              norm_d2H1_le ht1 _ _ _
          _ ≤ (2 * ‖zExp t s‖ * C0 t) * 1 * 1 := by
                have h0 := C0_nonneg t
                exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 (by positivity)) hle2
                  (by positivity) (by positivity)
          _ = 2 * ‖zExp t s‖ * C0 t := by ring
      · filter_upwards with x₁ u _
        exact (hasDerivAt_H1_x2 ht1 (ξ 2) x₁ u).const_mul (osc (ξ 0) x₁)
    have hcu : Continuous (uM n) := by
      refine MeasureTheory.continuous_of_dominated
        (bound := fun _ : ℝ => C0 t) ?_ ?_ (integrableOn_const (by simp)) ?_
      · intro x₂
        exact ((continuous_osc_x (ξ 0)).mul ((continuous_H1 ht1).comp
          (f := fun x₁ => (ξ 2, (x₁, x₂)))
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
      · intro x₂; filter_upwards with x₁
        rw [norm_mul, norm_osc, one_mul]
        have hle1 : (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
          calc (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
                Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₁]) (by linarith)
            _ = 1 := Real.one_rpow _
        have hle2 : (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
          calc (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
                Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₂]) (by linarith)
            _ = 1 := Real.one_rpow _
        calc ‖H1 t s (ξ 2) x₁ x₂‖
            ≤ C0 t * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) :=
              norm_H1_le _ _ _
          _ ≤ C0 t * 1 * 1 := by
                have h0 := C0_nonneg t
                exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 h0) hle2
                  (by positivity) (by linarith)
          _ = C0 t := by ring
      · filter_upwards with x₁
        exact continuous_const.mul ((continuous_H1 ht1).comp (f := fun x₂ => (ξ 2, (x₁, x₂)))
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    have hcu' : Continuous (uM' n) := by
      refine MeasureTheory.continuous_of_dominated
        (bound := fun _ : ℝ => 2 * ‖zExp t s‖ * C0 t) ?_ ?_ (integrableOn_const (by simp)) ?_
      · intro x₂
        exact ((continuous_osc_x (ξ 0)).mul ((continuous_d2H1 ht1).comp
          (f := fun x₁ => (ξ 2, (x₁, x₂)))
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
      · intro x₂; filter_upwards with x₁
        rw [norm_mul, norm_osc, one_mul]
        have hle1 : (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
          calc (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
                Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₁]) (by linarith)
            _ = 1 := Real.one_rpow _
        have hle2 : (1 + x₂ ^ 2) ^ (-t) ≤ 1 := by
          calc (1 + x₂ ^ 2) ^ (-t) ≤ (1 : ℝ) ^ (-t) :=
                Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₂]) (by linarith)
            _ = 1 := Real.one_rpow _
        calc ‖d2H1 t s (ξ 2) x₁ x₂‖
            ≤ (2 * ‖zExp t s‖ * C0 t) * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₂ ^ 2) ^ (-t) :=
              norm_d2H1_le ht1 _ _ _
          _ ≤ (2 * ‖zExp t s‖ * C0 t) * 1 * 1 := by
                have h0 := C0_nonneg t
                exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 (by positivity)) hle2
                  (by positivity) (by positivity)
          _ = 2 * ‖zExp t s‖ * C0 t := by ring
      · filter_upwards with x₁
        exact continuous_const.mul ((continuous_d2H1 ht1).comp (f := fun x₂ => (ξ 2, (x₁, x₂)))
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    have hint_u' : Integrable (uM' n) volume := by
      refine ((integrable_one_add_sq_rpow t ht1).const_mul (KB * |ξ 0| ^ (-(2 - 2 * t)))).mono'
        hcu'.aestronglyMeasurable (Filter.Eventually.of_forall (hbuM' n))
    exact trunc1D_eq_reg1D hξ1 zero_lt_one hM1 hderiv hcu hcu' hint_u'
  simp_rw [hEq]
  -- Now prove each term converges!
  have hmeas_uM : ∀ n, AEStronglyMeasurable (fun x₂ => osc (ξ 1) x₂ * uM n x₂)
      (volume.restrict (Icc (-1 : ℝ) 1)) := by
    intro n
    have hcu : Continuous (uM n) := by
      refine MeasureTheory.continuous_of_dominated
        (bound := fun _ : ℝ => C0 t) ?_ ?_ (integrableOn_const (by simp)) ?_
      · intro x₂
        exact ((continuous_osc_x (ξ 0)).mul ((continuous_H1 ht1).comp
          (f := fun x₁ => (ξ 2, (x₁, x₂)))
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
      · intro x₂; filter_upwards with x₁
        rw [norm_mul, norm_osc, one_mul]
        have hle1 : (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
          calc (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
                Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₁]) (by linarith)
            _ = 1 := Real.one_rpow _
        have hle2 : (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
          calc (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
                Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₂]) (by linarith)
            _ = 1 := Real.one_rpow _
        calc ‖H1 t s (ξ 2) x₁ x₂‖
            ≤ C0 t * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) :=
              norm_H1_le _ _ _
          _ ≤ C0 t * 1 * 1 := by
                have h0 := C0_nonneg t
                exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 h0) hle2
                  (by positivity) (by linarith)
          _ = C0 t := by ring
      · filter_upwards with x₁
        exact continuous_const.mul ((continuous_H1 ht1).comp (f := fun x₂ => (ξ 2, (x₁, x₂)))
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    exact ((continuous_osc_x (ξ 1)).mul hcu).aestronglyMeasurable
  have hmeas_uM' : ∀ n, Continuous (fun x₂ => osc (ξ 1) x₂ * uM' n x₂) := by
    intro n
    refine (continuous_osc_x (ξ 1)).mul ?_
    refine MeasureTheory.continuous_of_dominated
      (bound := fun _ : ℝ => 2 * ‖zExp t s‖ * C0 t) ?_ ?_ (integrableOn_const (by simp)) ?_
    · intro x₂
      exact ((continuous_osc_x (ξ 0)).mul ((continuous_d2H1 ht1).comp
        (f := fun x₁ => (ξ 2, (x₁, x₂)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
    · intro x₂; filter_upwards with x₁
      rw [norm_mul, norm_osc, one_mul]
      have hle1 : (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
        calc (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₁]) (by linarith)
          _ = 1 := Real.one_rpow _
      have hle2 : (1 + x₂ ^ 2) ^ (-t) ≤ 1 := by
        calc (1 + x₂ ^ 2) ^ (-t) ≤ (1 : ℝ) ^ (-t) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₂]) (by linarith)
          _ = 1 := Real.one_rpow _
      calc ‖d2H1 t s (ξ 2) x₁ x₂‖
          ≤ (2 * ‖zExp t s‖ * C0 t) * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₂ ^ 2) ^ (-t) :=
            norm_d2H1_le ht1 _ _ _
        _ ≤ (2 * ‖zExp t s‖ * C0 t) * 1 * 1 := by
              have h0 := C0_nonneg t
              exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 (by positivity)) hle2
                (by positivity) (by positivity)
        _ = 2 * ‖zExp t s‖ * C0 t := by ring
    · filter_upwards with x₁
      exact continuous_const.mul ((continuous_d2H1 ht1).comp (f := fun x₂ => (ξ 2, (x₁, x₂)))
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have ht_box : Tendsto (fun n => ∫ x₂ in Icc (-1 : ℝ) 1, osc (ξ 1) x₂ * uM n x₂) atTop
      (nhds (∫ x₂ in Icc (-1 : ℝ) 1, osc (ξ 1) x₂ * J1 t s (ξ 0) (ξ 2) x₂)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => KA * |ξ 0| ^ (-(2 - 2 * t))) hmeas_uM (integrableOn_const (by simp)) ?_ ?_
    · intro n; filter_upwards with x₂
      rw [norm_mul, norm_osc, one_mul]
      have hle2 : (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
        calc (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₂]) (by linarith)
          _ = 1 := Real.one_rpow _
      calc ‖uM n x₂‖
          ≤ KA * |ξ 0| ^ (-(2 - 2 * t)) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) := hbuM n x₂
        _ ≤ KA * |ξ 0| ^ (-(2 - 2 * t)) * 1 :=
              mul_le_mul_of_nonneg_left hle2 (mul_nonneg hKA (by positivity))
        _ = KA * |ξ 0| ^ (-(2 - 2 * t)) := mul_one _
    · filter_upwards with x₂
      exact (hlim_uM x₂).const_mul (osc (ξ 1) x₂)
  have ht_Ioi : Tendsto (fun n => ∫ x₂ in Ioi (1 : ℝ), osc (ξ 1) x₂ * uM' n x₂) atTop
      (nhds (∫ x₂ in Ioi (1 : ℝ), osc (ξ 1) x₂ * d2J1 t s (ξ 0) (ξ 2) x₂)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x₂ => KB * |ξ 0| ^ (-(2 - 2 * t)) * (1 + x₂ ^ 2) ^ (-t))
      (fun n => (hmeas_uM' n).aestronglyMeasurable)
      ((integrable_one_add_sq_rpow t ht1).const_mul _).integrableOn ?_ ?_
    · intro n; filter_upwards with x₂
      rw [norm_mul, norm_osc, one_mul]; exact hbuM' n x₂
    · filter_upwards with x₂
      exact (hlim_uM' x₂).const_mul (osc (ξ 1) x₂)
  have ht_Iio : Tendsto (fun n => ∫ x₂ in Iio (-1 : ℝ), osc (ξ 1) x₂ * uM' n x₂) atTop
      (nhds (∫ x₂ in Iio (-1 : ℝ), osc (ξ 1) x₂ * d2J1 t s (ξ 0) (ξ 2) x₂)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x₂ => KB * |ξ 0| ^ (-(2 - 2 * t)) * (1 + x₂ ^ 2) ^ (-t))
      (fun n => (hmeas_uM' n).aestronglyMeasurable)
      ((integrable_one_add_sq_rpow t ht1).const_mul _).integrableOn ?_ ?_
    · intro n; filter_upwards with x₂
      rw [norm_mul, norm_osc, one_mul]; exact hbuM' n x₂
    · filter_upwards with x₂
      exact (hlim_uM' x₂).const_mul (osc (ξ 1) x₂)
  have ht_reg : Tendsto (fun n => reg1D (ξ 1) 1 (uM n) (uM' n)) atTop (nhds (g1 t s ξ)) := by
    unfold reg1D g1 g1Raw
    exact ht_box.add ((tendsto_const_nhds (x := oscC (ξ 1))).mul
      ((((((hlim_uM (-1)).const_mul (osc (ξ 1) (-1))).sub
        ((hlim_uM 1).const_mul (osc (ξ 1) 1))).sub ht_Ioi).sub ht_Iio)))
  have hcast : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  have ht_b1 : Tendsto (fun n : ℕ => osc (ξ 1) ((n : ℝ) + 1) * uM n ((n : ℝ) + 1))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have htop0 : Tendsto (fun n : ℕ =>
        KA * |ξ 0| ^ (-(2 - 2 * t)) * (1 + ((n : ℝ) + 1) ^ 2) ^ ((1 / 2 : ℝ) - t))
        atTop (nhds 0) := by
      simpa [mul_zero] using
        ((tendsto_one_add_sq_half_sub_top t ht1).comp hcast).const_mul (KA * |ξ 0| ^ (-(2 - 2 * t)))
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) htop0
    rw [norm_mul, norm_osc, one_mul]; exact hbuM n ((n : ℝ) + 1)
  have ht_b2 : Tendsto (fun n : ℕ => osc (ξ 1) (-((n : ℝ) + 1)) * uM n (-((n : ℝ) + 1)))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have htop0 : Tendsto (fun n : ℕ =>
        KA * |ξ 0| ^ (-(2 - 2 * t)) * (1 + ((n : ℝ) + 1) ^ 2) ^ ((1 / 2 : ℝ) - t))
        atTop (nhds 0) := by
      simpa [mul_zero] using
        ((tendsto_one_add_sq_half_sub_top t ht1).comp hcast).const_mul (KA * |ξ 0| ^ (-(2 - 2 * t)))
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) htop0
    rw [norm_mul, norm_osc, one_mul]
    have h := hbuM n (-((n : ℝ) + 1))
    rwa [neg_sq] at h
  have ht_tail1 : Tendsto (fun n : ℕ => ∫ x₂ in Ioi ((n : ℝ) + 1), osc (ξ 1) x₂ * uM' n x₂)
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero
      (g := fun n : ℕ =>
        (KB * |ξ 0| ^ (-(2 - 2 * t))) * (((n : ℝ) + 1) ^ (1 - 2 * t) / (2 * t - 1)))
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · calc ‖∫ x₂ in Ioi ((n : ℝ) + 1), osc (ξ 1) x₂ * uM' n x₂‖
          ≤ ∫ x₂ in Ioi ((n : ℝ) + 1), ‖osc (ξ 1) x₂ * uM' n x₂‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x₂ in Ioi ((n : ℝ) + 1),
              KB * |ξ 0| ^ (-(2 - 2 * t)) * (1 + x₂ ^ 2) ^ (-t) := by
            refine MeasureTheory.setIntegral_mono_on ?_
              ((integrable_one_add_sq_rpow t ht1).const_mul _).integrableOn measurableSet_Ioi ?_
            · exact (((integrable_one_add_sq_rpow t ht1).const_mul
                (KB * |ξ 0| ^ (-(2 - 2 * t)))).mono' (hmeas_uM' n).aestronglyMeasurable
                (Filter.Eventually.of_forall fun x₂ => by
                  rw [norm_mul, norm_osc, one_mul]; exact hbuM' n x₂)).norm.integrableOn
            · intro x₂ _; rw [norm_mul, norm_osc, one_mul]; exact hbuM' n x₂
        _ = (KB * |ξ 0| ^ (-(2 - 2 * t))) * ∫ x₂ in Ioi ((n : ℝ) + 1), (1 + x₂ ^ 2) ^ (-t) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (KB * |ξ 0| ^ (-(2 - 2 * t))) *
              (((n : ℝ) + 1) ^ (1 - 2 * t) / (2 * t - 1)) :=
            mul_le_mul_of_nonneg_left
              (integral_Ioi_one_add_sq_le t ((n : ℝ) + 1) ht1 (by positivity))
              (mul_nonneg hKB (by positivity))
    · have hpow : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 - 2 * t)) atTop (nhds 0) :=
        ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 2 * t - 1)).comp hcast).congr
          (fun n => by dsimp only [Function.comp_def]; congr 1; ring)
      simpa [zero_div, mul_zero] using (hpow.div_const (2 * t - 1)).const_mul
        (KB * |ξ 0| ^ (-(2 - 2 * t)))
  have ht_tail2 : Tendsto (fun n : ℕ => ∫ x₂ in Iio (-((n : ℝ) + 1)), osc (ξ 1) x₂ * uM' n x₂)
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero
      (g := fun n : ℕ =>
        (KB * |ξ 0| ^ (-(2 - 2 * t))) * (((n : ℝ) + 1) ^ (1 - 2 * t) / (2 * t - 1)))
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · calc ‖∫ x₂ in Iio (-((n : ℝ) + 1)), osc (ξ 1) x₂ * uM' n x₂‖
          ≤ ∫ x₂ in Iio (-((n : ℝ) + 1)), ‖osc (ξ 1) x₂ * uM' n x₂‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x₂ in Iio (-((n : ℝ) + 1)),
              KB * |ξ 0| ^ (-(2 - 2 * t)) * (1 + x₂ ^ 2) ^ (-t) := by
            refine MeasureTheory.setIntegral_mono_on ?_
              ((integrable_one_add_sq_rpow t ht1).const_mul _).integrableOn measurableSet_Iio ?_
            · exact (((integrable_one_add_sq_rpow t ht1).const_mul
                (KB * |ξ 0| ^ (-(2 - 2 * t)))).mono' (hmeas_uM' n).aestronglyMeasurable
                (Filter.Eventually.of_forall fun x₂ => by
                  rw [norm_mul, norm_osc, one_mul]; exact hbuM' n x₂)).norm.integrableOn
            · intro x₂ _; rw [norm_mul, norm_osc, one_mul]; exact hbuM' n x₂
        _ = (KB * |ξ 0| ^ (-(2 - 2 * t))) * ∫ x₂ in Iio (-((n : ℝ) + 1)), (1 + x₂ ^ 2) ^ (-t) :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (KB * |ξ 0| ^ (-(2 - 2 * t))) *
              (((n : ℝ) + 1) ^ (1 - 2 * t) / (2 * t - 1)) :=
            mul_le_mul_of_nonneg_left
              (integral_Iio_one_add_sq_le t ((n : ℝ) + 1) ht1 (by positivity))
              (mul_nonneg hKB (by positivity))
    · have hpow : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 - 2 * t)) atTop (nhds 0) :=
        ((tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 2 * t - 1)).comp hcast).congr
          (fun n => by dsimp only [Function.comp_def]; congr 1; ring)
      simpa [zero_div, mul_zero] using (hpow.div_const (2 * t - 1)).const_mul
        (KB * |ξ 0| ^ (-(2 - 2 * t)))
  have htot := ht_reg.add ((tendsto_const_nhds (x := oscC (ξ 1))).mul
    (((ht_b1.sub ht_b2).add ht_tail1).add ht_tail2))
  simpa [sub_zero, add_zero, mul_zero] using htot

/-- Coordinate planes `{ξ | ξ 0 = 0 ∨ ξ 1 = 0}` have Lebesgue measure zero in `R3`. -/
lemma ae_coord_ne_zero : ∀ᵐ ξ : R3 ∂volume, ξ 0 ≠ 0 ∧ ξ 1 ≠ 0 := by
  have h0 : ∀ᵐ p : ℝ × ℝ × ℝ ∂volume, p.1 ≠ 0 ∧ p.2.1 ≠ 0 := by
    have ha : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
      rw [ae_iff]; simp
    have h1 : ∀ᵐ p : ℝ × ℝ × ℝ ∂(volume.prod (volume.prod volume)), p.1 ≠ 0 :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst ha
    have h2 : ∀ᵐ p : ℝ × ℝ × ℝ ∂(volume.prod (volume.prod volume)), p.2.1 ≠ 0 :=
      Measure.QuasiMeasurePreserving.ae
        (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd) ha
    exact h1.and h2
  have hmp := volume_preserving_eR3.quasiMeasurePreserving.ae h0
  filter_upwards [hmp] with ξ hξ
  exact hξ

/-- Distributional identity for the first component `f1R3` and `g1`. -/
lemma dist_identity_f1 {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1)
    (φ : SchwartzMap R3 ℂ) :
    Integrable (fun ξ : R3 => g1 t s ξ * φ ξ) volume ∧
      ∫ ξ : R3, g1 t s ξ * φ ξ = ∫ x : R3, f1R3 t s x * schwartzFourier φ x := by
  have hmeas_g1 : AEStronglyMeasurable (fun ξ : R3 => g1 t s ξ * φ ξ) volume := by
    have hopen : IsOpen {ξ : R3 | ξ 0 ≠ 0 ∧ ξ 1 ≠ 0} := by
      have hc0 : Continuous (fun ξ : R3 => ξ 0) :=
        (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
      have hc1 : Continuous (fun ξ : R3 => ξ 1) :=
        (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
      exact (isOpen_ne.preimage hc0).inter (isOpen_ne.preimage hc1)
    have hcont_on : ContinuousOn (fun ξ : R3 => g1 t s ξ * φ ξ) {ξ : R3 | ξ 0 ≠ 0 ∧ ξ 1 ≠ 0} :=
      (continuousOn_g1 ht1 ht2).mul φ.continuous.continuousOn
    have hm1 : AEStronglyMeasurable
        ({ξ : R3 | ξ 0 ≠ 0 ∧ ξ 1 ≠ 0}.indicator (fun ξ : R3 => g1 t s ξ * φ ξ)) volume :=
      (aestronglyMeasurable_indicator_iff hopen.measurableSet).mpr
        (hcont_on.aestronglyMeasurable hopen.measurableSet)
    refine hm1.congr ?_
    filter_upwards [ae_coord_ne_zero] with ξ hξ
    exact Set.indicator_of_mem (show ξ ∈ {ξ : R3 | ξ 0 ≠ 0 ∧ ξ 1 ≠ 0} from hξ)
      (fun ξ : R3 => g1 t s ξ * φ ξ)
  have hint_g1 : Integrable (fun ξ : R3 => g1 t s ξ * φ ξ) volume := by
    refine ((integrable_rpow_prod_schwartz ht1 ht2 φ).const_mul (Kg1 t s)).mono' hmeas_g1 ?_
    filter_upwards [ae_coord_ne_zero] with ξ hξ
    rw [norm_mul]
    calc ‖g1 t s ξ‖ * ‖φ ξ‖
        ≤ (Kg1 t s * |ξ 0| ^ (-(2 - 2 * t)) * |ξ 1| ^ (-(2 - 2 * t))) * ‖φ ξ‖ := by
          gcongr; exact norm_g1Raw_le ht1 ht2 hξ.1 hξ.2 (ξ 2)
      _ = Kg1 t s * (|ξ 0| ^ (-(2 - 2 * t)) * |ξ 1| ^ (-(2 - 2 * t)) * ‖φ ξ‖) := by ring
  refine ⟨hint_g1, ?_⟩
  -- Truncate `(x 0, x 1)` to `[-M, M]²` with `M = n + 1`
  set S : ℕ → Set R3 := fun n => {x : R3 | x 0 ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ∧
    x 1 ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)}
  have hS_meas : ∀ n, MeasurableSet (S n) := by
    intro n
    have hc0 : Continuous (fun x : R3 => x 0) :=
      (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
    have hc1 : Continuous (fun x : R3 => x 1) :=
      (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
    exact (measurableSet_Icc.preimage hc0.measurable).inter
      (measurableSet_Icc.preimage hc1.measurable)
  have hf1_int_S : ∀ n, IntegrableOn (f1R3 t s) (S n) volume := by
    intro n
    set M : ℝ := (n : ℝ) + 1
    rw [← integrable_indicator_iff (hS_meas n), integrable_R3_iff]
    have hprod : Integrable (fun p : ℝ × ℝ × ℝ =>
        ((Icc (-M) M).indicator (fun _ : ℝ => M) p.1) *
          (((Icc (-M) M).indicator (fun _ : ℝ => (1 : ℝ)) p.2.1) * (1 + p.2.2 ^ 2) ^ (-t)))
        (volume.prod (volume.prod volume)) := by
      have h1 : Integrable ((Icc (-M) M).indicator (fun _ : ℝ => M)) volume :=
        (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
      have h2 : Integrable ((Icc (-M) M).indicator (fun _ : ℝ => (1 : ℝ))) volume :=
        (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
      exact h1.mul_prod (h2.mul_prod (integrable_one_add_sq_rpow t ht1))
    refine hprod.mono' ?_ ?_
    · have hmk : Continuous (fun p : ℝ × ℝ × ℝ => mkR3 p.1 p.2.1 p.2.2) := by
        have : (fun p : ℝ × ℝ × ℝ => mkR3 p.1 p.2.1 p.2.2) =
            (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘ (fun p : ℝ × ℝ × ℝ => ![p.1, p.2.1, p.2.2]) :=
          rfl
        rw [this]
        refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact continuous_fst
        · exact continuous_fst.comp continuous_snd
        · exact continuous_snd.comp continuous_snd
      have hEq : (fun p : ℝ × ℝ × ℝ => (S n).indicator (f1R3 t s) (mkR3 p.1 p.2.1 p.2.2)) =
          ((fun p : ℝ × ℝ × ℝ => mkR3 p.1 p.2.1 p.2.2) ⁻¹' S n).indicator
            (fun p => f1Raw t s p.1 p.2.1 p.2.2) := by
        funext p; by_cases hp : mkR3 p.1 p.2.1 p.2.2 ∈ S n
        · simp [Set.indicator_of_mem, Set.mem_preimage, hp, f1R3]
        · simp [Set.indicator_of_notMem, Set.mem_preimage, hp]
      rw [hEq]
      exact (continuous_f1Raw_all t s).aestronglyMeasurable.indicator
        ((hS_meas n).preimage hmk.measurable)
    · filter_upwards with p
      by_cases hp : mkR3 p.1 p.2.1 p.2.2 ∈ S n
      · have hp1 : p.1 ∈ Icc (-M) M := hp.1
        have hp2 : p.2.1 ∈ Icc (-M) M := hp.2
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp1, Set.indicator_of_mem hp2]
        change ‖f1Raw t s p.1 p.2.1 p.2.2‖ ≤ M * (1 * (1 + p.2.2 ^ 2) ^ (-t))
        rw [norm_f1Raw, one_mul]
        have habs : |p.1| ≤ M := abs_le.mpr hp1
        exact mul_le_mul habs (rawP_rpow_le_x3 t p.1 p.2.1 p.2.2 (by linarith))
          (Real.rpow_nonneg (rawP_pos _ _ _).le _) (by positivity)
      · rw [Set.indicator_of_notMem hp, norm_zero]
        have h1 : 0 ≤ (Icc (-M) M).indicator (fun _ : ℝ => M) p.1 :=
          Set.indicator_nonneg (fun _ _ => by positivity) _
        have h2 : 0 ≤ (Icc (-M) M).indicator (fun _ : ℝ => (1 : ℝ)) p.2.1 :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) _
        positivity
  -- Fubini on `S n`
  have hfubini : ∀ n, ∫ x in S n, f1R3 t s x * schwartzFourier φ x =
      ∫ ξ : R3, F1Trunc t s ((n : ℝ) + 1) ξ * φ ξ := by
    intro n
    set M : ℝ := (n : ℝ) + 1
    have hprod_int : Integrable (Function.uncurry fun x ξ : R3 =>
        (S n).indicator (f1R3 t s) x *
          (Complex.exp (-Complex.I * ((@inner ℝ _ _ x ξ : ℝ) : ℂ)) * φ ξ))
        (volume.prod volume) := by
      have hf_ind : Integrable ((S n).indicator (f1R3 t s)) volume :=
        (integrable_indicator_iff (hS_meas n)).mpr (hf1_int_S n)
      have hdom : Integrable (fun z : R3 × R3 => ‖(S n).indicator (f1R3 t s) z.1‖ * ‖φ z.2‖)
          (volume.prod volume) := hf_ind.norm.mul_prod φ.integrable.norm
      have hmeas : AEStronglyMeasurable (Function.uncurry fun x ξ : R3 =>
          (S n).indicator (f1R3 t s) x *
            (Complex.exp (-Complex.I * ((@inner ℝ _ _ x ξ : ℝ) : ℂ)) * φ ξ))
          (volume.prod volume) := by
        have h1 : AEStronglyMeasurable (fun z : R3 × R3 => (S n).indicator (f1R3 t s) z.1)
            (volume.prod volume) := hf_ind.aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst
        have h2 : Continuous (fun z : R3 × R3 =>
            Complex.exp (-Complex.I * ((@inner ℝ _ _ z.1 z.2 : ℝ) : ℂ)) * φ z.2) := by
          have hin : Continuous (fun z : R3 × R3 => @inner ℝ _ _ z.1 z.2) := continuous_inner
          exact ((continuous_const.mul (Complex.continuous_ofReal.comp hin)).cexp).mul
            (φ.continuous.comp continuous_snd)
        exact h1.mul h2.aestronglyMeasurable
      refine hdom.mono' hmeas ?_
      filter_upwards with z
      dsimp only [Function.uncurry]
      rw [norm_mul, norm_mul]
      have hexp : ‖Complex.exp (-Complex.I * ((@inner ℝ _ _ z.1 z.2 : ℝ) : ℂ))‖ = 1 := by
        have : -Complex.I * ((@inner ℝ _ _ z.1 z.2 : ℝ) : ℂ) =
            ((-(@inner ℝ _ _ z.1 z.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, one_mul]
    have hlhs : ∫ x in S n, f1R3 t s x * schwartzFourier φ x =
        ∫ x : R3, ∫ ξ : R3, (S n).indicator (f1R3 t s) x *
          (Complex.exp (-Complex.I * ((@inner ℝ _ _ x ξ : ℝ) : ℂ)) * φ ξ) := by
      rw [← MeasureTheory.integral_indicator (hS_meas n)]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ S n
      · simp [Set.indicator_of_mem hx, schwartzFourier, MeasureTheory.integral_const_mul]
      · simp [Set.indicator_of_notMem hx]
    rw [hlhs, MeasureTheory.integral_integral_swap hprod_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hfactor : (∫ x : R3, (S n).indicator (f1R3 t s) x *
          (Complex.exp (-Complex.I * ((@inner ℝ _ _ x ξ : ℝ) : ℂ)) * φ ξ)) =
        (∫ x : R3, (S n).indicator (fun x =>
          Complex.exp (-Complex.I * ((@inner ℝ _ _ x ξ : ℝ) : ℂ)) * f1R3 t s x) x) * φ ξ := by
      rw [← MeasureTheory.integral_mul_const]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ S n
      · simp [Set.indicator_of_mem hx]; ring
      · simp [Set.indicator_of_notMem hx]
    rw [hfactor]
    congr 1
    have hint_x : Integrable ((S n).indicator (fun x =>
        Complex.exp (-Complex.I * ((@inner ℝ _ _ x ξ : ℝ) : ℂ)) * f1R3 t s x)) volume := by
      have hf_ind : Integrable ((S n).indicator (f1R3 t s)) volume :=
        (integrable_indicator_iff (hS_meas n)).mpr (hf1_int_S n)
      refine hf_ind.norm.mono' ?_ ?_
      · have hcont : Continuous (fun x : R3 =>
            Complex.exp (-Complex.I * ((@inner ℝ _ _ x ξ : ℝ) : ℂ))) :=
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_inner.comp (continuous_id.prodMk continuous_const)))).cexp
        have hEq : (S n).indicator (fun x =>
            Complex.exp (-Complex.I * ((@inner ℝ _ _ x ξ : ℝ) : ℂ)) * f1R3 t s x) =
            fun x => Complex.exp (-Complex.I * ((@inner ℝ _ _ x ξ : ℝ) : ℂ)) *
              (S n).indicator (f1R3 t s) x := by
          funext x; by_cases hx : x ∈ S n <;> simp [hx]
        rw [hEq]
        exact hcont.aestronglyMeasurable.mul hf_ind.aestronglyMeasurable
      · filter_upwards with x
        by_cases hx : x ∈ S n
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, norm_mul]
          have hexp : ‖Complex.exp (-Complex.I * ((@inner ℝ _ _ x ξ : ℝ) : ℂ))‖ = 1 := by
            have : -Complex.I * ((@inner ℝ _ _ x ξ : ℝ) : ℂ) =
                ((-(@inner ℝ _ _ x ξ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [hexp, one_mul]
        · simp [Set.indicator_of_notMem hx]
    rw [integral_R3_eq_iterated _ hint_x]
    unfold F1Trunc
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x₁ => ?_)
    by_cases hx1 : x₁ ∈ Icc (-M) M
    · rw [Set.indicator_of_mem hx1, ← MeasureTheory.integral_indicator measurableSet_Icc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x₂ => ?_)
      by_cases hx2 : x₂ ∈ Icc (-M) M
      · rw [Set.indicator_of_mem hx2]
        unfold H1
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x₃ => ?_)
        dsimp only
        have hmem : mkR3 x₁ x₂ x₃ ∈ S n := ⟨hx1, hx2⟩
        rw [Set.indicator_of_mem hmem, ← osc_mul_inner (mkR3 x₁ x₂ x₃) ξ]
        simp only [mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two, f1R3]
        ring
      · rw [Set.indicator_of_notMem hx2]
        have hnot : ∀ x₃ : ℝ, mkR3 x₁ x₂ x₃ ∉ S n := fun x₃ h => hx2 h.2
        refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x₃ => ?_)).trans
          (MeasureTheory.integral_zero ℝ ℂ)
        exact Set.indicator_of_notMem (hnot x₃) _
    · rw [Set.indicator_of_notMem hx1]
      have hnot : ∀ x₂ x₃ : ℝ, mkR3 x₁ x₂ x₃ ∉ S n := fun x₂ x₃ h => hx1 h.1
      refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x₂ => ?_)).trans
        (MeasureTheory.integral_zero ℝ ℂ)
      refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x₃ => ?_)).trans
        (MeasureTheory.integral_zero ℝ ℂ)
      exact Set.indicator_of_notMem (hnot x₂ x₃) _
  -- Pass to the limit n → ∞ on both sides via DCT!
  have hlhs_lim : Tendsto (fun n => ∫ x in S n, f1R3 t s x * schwartzFourier φ x)
      atTop (nhds (∫ x : R3, f1R3 t s x * schwartzFourier φ x)) := by
    have hrew : (fun n => ∫ x in S n, f1R3 t s x * schwartzFourier φ x) =
        fun n => ∫ x : R3, (S n).indicator (fun x => f1R3 t s x * schwartzFourier φ x) x := by
      funext n; rw [MeasureTheory.integral_indicator (hS_meas n)]
    rw [hrew]
    have hint := integrable_f1R3_mul_schwartzFourier (t := t) (s := s) ht1 φ
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x => ‖f1R3 t s x * schwartzFourier φ x‖)
      (fun n => hint.aestronglyMeasurable.indicator (hS_meas n)) hint.norm ?_ ?_
    · intro n; filter_upwards with x
      by_cases hx : x ∈ S n
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
    · filter_upwards with x
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (max |x 0| |x 1|)
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hmem : x ∈ S n := by
        have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have h0 : |x 0| ≤ (n : ℝ) + 1 := by linarith [le_max_left |x 0| |x 1|]
        have h1 : |x 1| ≤ (n : ℝ) + 1 := by linarith [le_max_right |x 0| |x 1|]
        exact ⟨abs_le.mp h0, abs_le.mp h1⟩
      rw [Set.indicator_of_mem hmem]
  have hrhs_lim : Tendsto (fun n : ℕ => ∫ ξ : R3, F1Trunc t s ((n : ℝ) + 1) ξ * φ ξ)
      atTop (nhds (∫ ξ : R3, g1 t s ξ * φ ξ)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun ξ => KTrunc t s * (|ξ 0| ^ (-(2 - 2 * t)) * |ξ 1| ^ (-(2 - 2 * t)) * ‖φ ξ‖))
      ?_ ((integrable_rpow_prod_schwartz ht1 ht2 φ).const_mul (KTrunc t s)) ?_ ?_
    · intro n
      set M : ℝ := (n : ℝ) + 1
      have hcontF : Continuous (fun ξ : R3 => F1Trunc t s M ξ) := by
        unfold F1Trunc
        have hc0 : Continuous (fun ξ : R3 => ξ 0) :=
          (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
        have hc1 : Continuous (fun ξ : R3 => ξ 1) :=
          (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
        have hc2 : Continuous (fun ξ : R3 => ξ 2) :=
          (continuous_apply 2).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
        refine MeasureTheory.continuous_of_dominated (bound := fun _ : ℝ => 2 * M * C0 t)
          ?_ ?_ (integrableOn_const (by simp)) ?_
        · intro ξ
          have hc_in : Continuous (fun x₁ : ℝ =>
              ∫ x₂ in Icc (-M) M, osc (ξ 0) x₁ * osc (ξ 1) x₂ * H1 t s (ξ 2) x₁ x₂) := by
            refine MeasureTheory.continuous_of_dominated (bound := fun _ : ℝ => C0 t)
              ?_ ?_ (integrableOn_const (by simp)) ?_
            · intro x₁
              exact (continuous_const.mul (continuous_osc_x (ξ 1)) |>.mul
                ((continuous_H1 ht1).comp (f := fun x₂ => (ξ 2, (x₁, x₂)))
                  (continuous_const.prodMk
                    (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
            · intro x₁; filter_upwards with x₂
              rw [norm_mul, norm_mul, norm_osc, norm_osc, one_mul, one_mul]
              have hle1 : (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
                calc (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
                      Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₁])
                        (by linarith)
                  _ = 1 := Real.one_rpow _
              have hle2 : (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
                calc (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
                      Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₂])
                        (by linarith)
                  _ = 1 := Real.one_rpow _
              calc ‖H1 t s (ξ 2) x₁ x₂‖
                  ≤ C0 t * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) :=
                    norm_H1_le _ _ _
                _ ≤ C0 t * 1 * 1 := by
                    have h0 := C0_nonneg t
                    exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 h0) hle2
                      (by positivity) (by linarith)
                _ = C0 t := by ring
            · filter_upwards with x₂
              exact ((continuous_osc_x (ξ 0)).mul continuous_const).mul
                ((continuous_H1 ht1).comp (f := fun x₁ => (ξ 2, (x₁, x₂)))
                  (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
          exact hc_in.aestronglyMeasurable
        · intro ξ; filter_upwards with x₁
          calc ‖∫ x₂ in Icc (-M) M, osc (ξ 0) x₁ * osc (ξ 1) x₂ * H1 t s (ξ 2) x₁ x₂‖
              ≤ ∫ x₂ in Icc (-M) M, ‖osc (ξ 0) x₁ * osc (ξ 1) x₂ * H1 t s (ξ 2) x₁ x₂‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ _ in Icc (-M) M, C0 t := by
                refine MeasureTheory.setIntegral_mono_on ?_ (integrableOn_const (by simp))
                  measurableSet_Icc (fun x₂ _ => ?_)
                · exact ((continuous_const.mul (continuous_osc_x (ξ 1))).mul
                    ((continuous_H1 ht1).comp (f := fun x₂ => (ξ 2, (x₁, x₂)))
                      (continuous_const.prodMk
                        (continuous_const.prodMk continuous_id)))).norm.integrableOn_Icc
                · rw [norm_mul, norm_mul, norm_osc, norm_osc, one_mul, one_mul]
                  have hle1 : (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
                    calc (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
                          Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₁])
                            (by linarith)
                      _ = 1 := Real.one_rpow _
                  have hle2 : (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
                    calc (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
                          Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₂])
                            (by linarith)
                      _ = 1 := Real.one_rpow _
                  calc ‖H1 t s (ξ 2) x₁ x₂‖
                      ≤ C0 t * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) *
                          (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) :=
                        norm_H1_le _ _ _
                    _ ≤ C0 t * 1 * 1 := by
                        have h0 := C0_nonneg t
                        exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 h0) hle2
                          (by positivity) (by linarith)
                    _ = C0 t := by ring
            _ = 2 * M * C0 t := by
                have hM0 : 0 < M := by positivity
                rw [MeasureTheory.setIntegral_const, smul_eq_mul,
                  Real.volume_real_Icc_of_le (by linarith)]
                ring
        · filter_upwards with x₁
          refine MeasureTheory.continuous_of_dominated (bound := fun _ : ℝ => C0 t)
            ?_ ?_ (integrableOn_const (by simp)) ?_
          · intro ξ
            exact ((continuous_const.mul (continuous_osc_x (ξ 1))).mul
              ((continuous_H1 ht1).comp (f := fun x₂ => (ξ 2, (x₁, x₂)))
                (continuous_const.prodMk
                  (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
          · intro ξ; filter_upwards with x₂
            rw [norm_mul, norm_mul, norm_osc, norm_osc, one_mul, one_mul]
            have hle1 : (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
              calc (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
                    Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₁])
                      (by linarith)
                _ = 1 := Real.one_rpow _
            have hle2 : (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ 1 := by
              calc (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) ≤ (1 : ℝ) ^ ((1 / 2 : ℝ) - t) :=
                    Real.rpow_le_rpow_of_nonpos zero_lt_one (by nlinarith [sq_nonneg x₂])
                      (by linarith)
                _ = 1 := Real.one_rpow _
            calc ‖H1 t s (ξ 2) x₁ x₂‖
                ≤ C0 t * (1 + x₁ ^ 2) ^ ((1 / 2 : ℝ) - t) * (1 + x₂ ^ 2) ^ ((1 / 2 : ℝ) - t) :=
                  norm_H1_le _ _ _
              _ ≤ C0 t * 1 * 1 := by
                  have h0 := C0_nonneg t
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hle1 h0) hle2
                    (by positivity) (by linarith)
              _ = C0 t := by ring
          · filter_upwards with x₂
            exact (((continuous_osc_xi x₁).comp hc0).mul ((continuous_osc_xi x₂).comp hc1)).mul
              ((continuous_H1 ht1).comp (f := fun ξ : R3 => (ξ 2, (x₁, x₂)))
                (hc2.prodMk (continuous_const.prodMk continuous_const)))
      exact (hcontF.mul φ.continuous).aestronglyMeasurable
    · intro n
      filter_upwards [ae_coord_ne_zero] with ξ hξ
      rw [norm_mul]
      calc ‖F1Trunc t s ((n : ℝ) + 1) ξ‖ * ‖φ ξ‖
          ≤ (KTrunc t s * |ξ 0| ^ (-(2 - 2 * t)) * |ξ 1| ^ (-(2 - 2 * t))) * ‖φ ξ‖ := by
            gcongr; exact norm_F1Trunc_le ht1 ht2 (by positivity) hξ.1 hξ.2
        _ = KTrunc t s * (|ξ 0| ^ (-(2 - 2 * t)) * |ξ 1| ^ (-(2 - 2 * t)) * ‖φ ξ‖) := by ring
    · filter_upwards [ae_coord_ne_zero] with ξ hξ
      exact (tendsto_F1Trunc_g1 ht1 ht2 hξ.1 hξ.2).mul_const (φ ξ)
  have hsame : (fun n : ℕ => ∫ x in S n, f1R3 t s x * schwartzFourier φ x) =
      fun n : ℕ => ∫ ξ : R3, F1Trunc t s ((n : ℝ) + 1) ξ * φ ξ := funext hfubini
  rw [hsame] at hlhs_lim
  exact tendsto_nhds_unique hrhs_lim hlhs_lim

/-- Compose a Schwartz function with a linear isometry `permR3 σ`. -/
noncomputable def schwartzPerm (σ : Equiv.Perm (Fin 3)) (φ : SchwartzMap R3 ℂ) :
    SchwartzMap R3 ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (permR3 σ).toContinuousLinearEquiv φ

lemma schwartzPerm_apply (σ : Equiv.Perm (Fin 3)) (φ : SchwartzMap R3 ℂ) (x : R3) :
    schwartzPerm σ φ x = φ (permR3 σ x) := rfl

lemma schwartzFourier_perm (σ : Equiv.Perm (Fin 3)) (φ : SchwartzMap R3 ℂ) (x : R3) :
    schwartzFourier (schwartzPerm σ φ) x = schwartzFourier φ (permR3 σ x) := by
  unfold schwartzFourier
  have hmp := volume_preserving_permR3 σ
  have hemb := (permR3 σ).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have h := hmp.integral_comp hemb
    (fun ξ : R3 => Complex.exp (-Complex.I * ((@inner ℝ _ _ (permR3 σ x) ξ : ℝ) : ℂ)) * φ ξ)
  rw [← h]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [inner_permR3, schwartzPerm_apply]

lemma dist_identity_f1_perm (σ : Equiv.Perm (Fin 3)) (hσ : σ.symm = σ)
    {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1) (φ : SchwartzMap R3 ℂ) :
    Integrable (fun ξ : R3 => g1 t s (permR3 σ ξ) * φ ξ) volume ∧
      ∫ ξ : R3, g1 t s (permR3 σ ξ) * φ ξ =
        ∫ x : R3, f1R3 t s (permR3 σ x) * schwartzFourier φ x := by
  have hmp := volume_preserving_permR3 σ
  have hemb := (permR3 σ).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hinv : ∀ x : R3, permR3 σ (permR3 σ x) = x := by
    intro x; ext i; simp only [permR3_apply]; nth_rw 1 [← hσ]; rw [Equiv.symm_apply_apply]
  have hbase := dist_identity_f1 (t := t) (s := s) ht1 ht2 (schwartzPerm σ φ)
  have hint : Integrable (fun ξ : R3 => g1 t s (permR3 σ ξ) * φ ξ) volume := by
    have h1 := (hmp.integrable_comp_emb hemb
      (g := fun ξ => g1 t s ξ * schwartzPerm σ φ ξ)).mpr hbase.1
    refine h1.congr (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only [Function.comp_def]; rw [schwartzPerm_apply, hinv]
  refine ⟨hint, ?_⟩
  have h1 := hmp.integral_comp hemb (fun ξ => g1 t s ξ * schwartzPerm σ φ ξ)
  have hl : ∫ ξ : R3, g1 t s (permR3 σ ξ) * φ ξ = ∫ ξ : R3, g1 t s ξ * schwartzPerm σ φ ξ := by
    rw [← h1]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [schwartzPerm_apply, hinv]
  have h2 := hmp.integral_comp hemb (fun x => f1R3 t s x * schwartzFourier (schwartzPerm σ φ) x)
  have hr : ∫ x : R3, f1R3 t s (permR3 σ x) * schwartzFourier φ x =
      ∫ x : R3, f1R3 t s x * schwartzFourier (schwartzPerm σ φ) x := by
    rw [← h2]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [schwartzFourier_perm, hinv]
  rw [hl, hr, hbase.2]

/-- `gFull t s` represents the tempered-distribution Fourier transform of `targetF t s`. -/
lemma representsDistFourier_gFull {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1) :
    RepresentsDistFourier t s (gFull t s) := by
  refine ⟨continuousOn_gFull ht1 ht2, fun φ => ?_⟩
  have h0 := dist_identity_f1 (t := t) (s := s) ht1 ht2 φ
  have h1 := dist_identity_f1_perm swap01 (Equiv.symm_swap 0 1) (t := t) (s := s) ht1 ht2 φ
  have h2 := dist_identity_f1_perm swap02 (Equiv.symm_swap 0 2) (t := t) (s := s) ht1 ht2 φ
  have hf0 := integrable_f1R3_mul_schwartzFourier (t := t) (s := s) ht1 φ
  have hf1 : Integrable (fun x : R3 =>
      f1R3 t s (permR3 swap01 x) * schwartzFourier φ x) volume := by
    have hmp := volume_preserving_permR3 swap01
    have hemb := (permR3 swap01).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have hinv : ∀ x : R3, permR3 swap01 (permR3 swap01 x) = x := by
      intro x; ext i; simp [permR3_apply, swap01]
    have h := (hmp.integrable_comp_emb hemb
      (g := fun x => f1R3 t s x * schwartzFourier (schwartzPerm swap01 φ) x)).mpr
      (integrable_f1R3_mul_schwartzFourier ht1 (schwartzPerm swap01 φ))
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Function.comp_def]; rw [schwartzFourier_perm, hinv]
  have hf2 : Integrable (fun x : R3 =>
      f1R3 t s (permR3 swap02 x) * schwartzFourier φ x) volume := by
    have hmp := volume_preserving_permR3 swap02
    have hemb := (permR3 swap02).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have hinv : ∀ x : R3, permR3 swap02 (permR3 swap02 x) = x := by
      intro x; ext i; simp [permR3_apply, swap02]
    have h := (hmp.integrable_comp_emb hemb
      (g := fun x => f1R3 t s x * schwartzFourier (schwartzPerm swap02 φ) x)).mpr
      (integrable_f1R3_mul_schwartzFourier ht1 (schwartzPerm swap02 φ))
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Function.comp_def]; rw [schwartzFourier_perm, hinv]
  have hg_sum : (fun ξ : R3 => gFull t s ξ * φ ξ) =
      fun ξ => (g1 t s ξ * φ ξ + g1 t s (permR3 swap01 ξ) * φ ξ) +
        g1 t s (permR3 swap02 ξ) * φ ξ := by
    funext ξ; unfold gFull; ring
  have hf_sum : (fun x : R3 => targetF t s x * schwartzFourier φ x) =
      fun x => (f1R3 t s x * schwartzFourier φ x +
          f1R3 t s (permR3 swap01 x) * schwartzFourier φ x) +
        f1R3 t s (permR3 swap02 x) * schwartzFourier φ x := by
    funext x; rw [targetF_eq_sum_f1]; ring
  rw [hg_sum, hf_sum]
  have h01 : Integrable (fun ξ : R3 => g1 t s ξ * φ ξ + g1 t s (permR3 swap01 ξ) * φ ξ) volume :=
    h0.1.add h1.1
  have hf01 : Integrable (fun x : R3 =>
      f1R3 t s x * schwartzFourier φ x +
        f1R3 t s (permR3 swap01 x) * schwartzFourier φ x) volume :=
    hf0.add hf1
  refine ⟨h01.add h2.1, ?_⟩
  rw [MeasureTheory.integral_add h01 h2.1, MeasureTheory.integral_add h0.1 h1.1,
    MeasureTheory.integral_add hf01 hf2, MeasureTheory.integral_add hf0 hf1,
    h0.2, h1.2, h2.2]

/-- Uniqueness: any two continuous distributional representatives agree off coordinate planes. -/
lemma eq_of_representsDistFourier {t s : ℝ} {g₁ g₂ : R3 → ℂ}
    (hg₁ : RepresentsDistFourier t s g₁) (hg₂ : RepresentsDistFourier t s g₂)
    {ξ₀ : R3} (hξ₀ : ξ₀ 0 ≠ 0 ∧ ξ₀ 1 ≠ 0 ∧ ξ₀ 2 ≠ 0) :
    g₁ ξ₀ = g₂ ξ₀ := by
  by_contra hne
  set d : ℂ := g₁ ξ₀ - g₂ ξ₀
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  set u : ℂ := starRingEnd ℂ d
  have hre_pos : 0 < (u * d).re := by
    have hmul : u * d = ((‖d‖ ^ 2 : ℝ) : ℂ) := by
      simp only [u, Complex.conj_mul']
      push_cast; rfl
    rw [hmul, Complex.ofReal_re]
    exact sq_pos_of_pos (norm_pos_iff.mpr hd)
  set Ω : Set R3 := {ξ : R3 | ξ 0 ≠ 0 ∧ ξ 1 ≠ 0 ∧ ξ 2 ≠ 0}
  have hΩ_open : IsOpen Ω := by
    have hc0 : Continuous (fun ξ : R3 => ξ 0) :=
      (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
    have hc1 : Continuous (fun ξ : R3 => ξ 1) :=
      (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
    have hc2 : Continuous (fun ξ : R3 => ξ 2) :=
      (continuous_apply 2).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous
    exact (isOpen_ne.preimage hc0).inter ((isOpen_ne.preimage hc1).inter (isOpen_ne.preimage hc2))
  have hcont_diff : ContinuousAt (fun ξ : R3 => (u * (g₁ ξ - g₂ ξ)).re) ξ₀ := by
    have h1 := hg₁.1.continuousAt (hΩ_open.mem_nhds hξ₀)
    have h2 := hg₂.1.continuousAt (hΩ_open.mem_nhds hξ₀)
    exact Complex.continuous_re.continuousAt.comp (continuousAt_const.mul (h1.sub h2))
  have hnhds : {ξ : R3 | 0 < (u * (g₁ ξ - g₂ ξ)).re} ∈ nhds ξ₀ :=
    hcont_diff.eventually (isOpen_Ioi.mem_nhds hre_pos)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let b : ContDiffBump ξ₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hcs : HasCompactSupport (fun ξ : R3 => ((b ξ : ℝ) : ℂ) * u) :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : R3 => ((b ξ : ℝ) : ℂ) * u) :=
    (Complex.ofRealCLM.contDiff.comp b.contDiff).mul contDiff_const
  let φ : SchwartzMap R3 ℂ := hcs.toSchwartzMap hcd
  have hzero : ∫ ξ : R3, (g₁ ξ - g₂ ξ) * φ ξ = 0 := by
    have h1 := (hg₁.2 φ)
    have h2 := (hg₂.2 φ)
    have hsub : (fun ξ : R3 => (g₁ ξ - g₂ ξ) * φ ξ) = fun ξ => g₁ ξ * φ ξ - g₂ ξ * φ ξ := by
      funext ξ; ring
    rw [hsub, MeasureTheory.integral_sub h1.1 h2.1, h1.2, h2.2, sub_self]
  have hint_diff : Integrable (fun ξ : R3 => (g₁ ξ - g₂ ξ) * φ ξ) volume := by
    have hsub : (fun ξ : R3 => (g₁ ξ - g₂ ξ) * φ ξ) = fun ξ => g₁ ξ * φ ξ - g₂ ξ * φ ξ := by
      funext ξ; ring
    rw [hsub]; exact (hg₁.2 φ).1.sub (hg₂.2 φ).1
  have hre_zero : ∫ ξ : R3, ((g₁ ξ - g₂ ξ) * φ ξ).re = 0 := by
    have h := integral_re hint_diff
    change ∫ ξ : R3, ((g₁ ξ - g₂ ξ) * φ ξ).re = (∫ ξ : R3, (g₁ ξ - g₂ ξ) * φ ξ).re at h
    rw [h, hzero, Complex.zero_re]
  have hpos_int : 0 < ∫ ξ : R3, ((g₁ ξ - g₂ ξ) * φ ξ).re := by
    have hnonneg : (0 : R3 → ℝ) ≤ fun ξ : R3 => ((g₁ ξ - g₂ ξ) * φ ξ).re := by
      intro ξ
      change 0 ≤ ((g₁ ξ - g₂ ξ) * (((b ξ : ℝ) : ℂ) * u)).re
      have hrew : (g₁ ξ - g₂ ξ) * (((b ξ : ℝ) : ℂ) * u) = ((b ξ : ℝ) : ℂ) * (u * (g₁ ξ - g₂ ξ)) :=
        by ring
      rw [hrew, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      by_cases hmem : ξ ∈ Metric.ball ξ₀ r
      · exact mul_nonneg b.nonneg (le_of_lt (hball hmem))
      · have hnot : ξ ∉ Function.support (b : R3 → ℝ) := by
          rw [b.support_eq]; exact hmem
        simp only [Function.mem_support, not_not] at hnot
        rw [hnot, zero_mul]
    have hint_re : Integrable (fun ξ : R3 => ((g₁ ξ - g₂ ξ) * φ ξ).re) volume :=
      Complex.reCLM.integrable_comp hint_diff
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hnonneg hint_re]
    have hsub_ball :
        Metric.ball ξ₀ r ⊆ Function.support (fun ξ : R3 => ((g₁ ξ - g₂ ξ) * φ ξ).re) := by
      intro ξ hξ
      simp only [Function.mem_support]
      change (((g₁ ξ - g₂ ξ) * (((b ξ : ℝ) : ℂ) * u)).re) ≠ 0
      have hrew : (g₁ ξ - g₂ ξ) * (((b ξ : ℝ) : ℂ) * u) = ((b ξ : ℝ) : ℂ) * (u * (g₁ ξ - g₂ ξ)) :=
        by ring
      rw [hrew, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact (mul_pos (b.pos_of_mem_ball hξ) (hball hξ)).ne'
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume ξ₀ hr) (measure_mono hsub_ball)
  linarith

/-- Sufficiency: if `2 - 2t ≤ σ₁, σ₂, σ₃`, then `‖g ξ‖ ≤ C |ξ₀|^{-σ₁} |ξ₁|^{-σ₂} |ξ₂|^{-σ₃}`
for all `‖ξ‖ < 1` with `ξ 0 ≠ 0, ξ 1 ≠ 0, ξ 2 ≠ 0`. -/
lemma sufficiency_bound {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1)
    {g : R3 → ℂ} (hg : RepresentsDistFourier t s g)
    {σ₁ σ₂ σ₃ : ℝ} (hσ₁ : 2 - 2 * t ≤ σ₁) (hσ₂ : 2 - 2 * t ≤ σ₂) (hσ₃ : 2 - 2 * t ≤ σ₃) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ξ : R3, ‖ξ‖ < 1 → ξ 0 ≠ 0 → ξ 1 ≠ 0 → ξ 2 ≠ 0 →
        ‖g ξ‖ ≤ C * |ξ 0| ^ (-σ₁) * |ξ 1| ^ (-σ₂) * |ξ 2| ^ (-σ₃) := by
  have hKg : 0 ≤ Kg1 t s := by
    unfold Kg1
    have h1 : 0 < 1 - t := by linarith
    have h2 : 0 < 2 * t - 1 := by linarith
    have hJ := KJ1_nonneg (s := s) ht1 ht2
    have hdJ := KdJ1_nonneg (s := s) ht1 ht2
    positivity
  refine ⟨3 * Kg1 t s, by positivity, fun ξ hnorm h0 h1 h2 => ?_⟩
  have heq : g ξ = gFull t s ξ :=
    eq_of_representsDistFourier hg (representsDistFourier_gFull ht1 ht2) ⟨h0, h1, h2⟩
  rw [heq]
  have habs_lt : ∀ i : Fin 3, |ξ i| < 1 := fun i =>
    lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i) hnorm
  have hle_pow : ∀ (x a b : ℝ), 0 < x → x ≤ 1 → a ≤ b → x ^ (-a) ≤ x ^ (-b) :=
    fun x a b hx hx1 hab => Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
  have hone_le : ∀ (x b : ℝ), 0 < x → x ≤ 1 → 0 ≤ b → 1 ≤ x ^ (-b) := by
    intro x b hx hx1 hb
    simpa [Real.rpow_zero] using hle_pow x 0 b hx hx1 hb
  have hp0 : |ξ 0| ^ (-(2 - 2 * t)) ≤ |ξ 0| ^ (-σ₁) :=
    hle_pow |ξ 0| (2 - 2 * t) σ₁ (abs_pos.mpr h0) (habs_lt 0).le hσ₁
  have hp1 : |ξ 1| ^ (-(2 - 2 * t)) ≤ |ξ 1| ^ (-σ₂) :=
    hle_pow |ξ 1| (2 - 2 * t) σ₂ (abs_pos.mpr h1) (habs_lt 1).le hσ₂
  have hp2 : |ξ 2| ^ (-(2 - 2 * t)) ≤ |ξ 2| ^ (-σ₃) :=
    hle_pow |ξ 2| (2 - 2 * t) σ₃ (abs_pos.mpr h2) (habs_lt 2).le hσ₃
  have h10 : 1 ≤ |ξ 0| ^ (-σ₁) := hone_le |ξ 0| σ₁ (abs_pos.mpr h0) (habs_lt 0).le (by linarith)
  have h11 : 1 ≤ |ξ 1| ^ (-σ₂) := hone_le |ξ 1| σ₂ (abs_pos.mpr h1) (habs_lt 1).le (by linarith)
  have h12 : 1 ≤ |ξ 2| ^ (-σ₃) := hone_le |ξ 2| σ₃ (abs_pos.mpr h2) (habs_lt 2).le (by linarith)
  have hb1 : ‖g1 t s ξ‖ ≤ Kg1 t s * |ξ 0| ^ (-σ₁) * |ξ 1| ^ (-σ₂) * |ξ 2| ^ (-σ₃) := by
    calc ‖g1 t s ξ‖ ≤ Kg1 t s * |ξ 0| ^ (-(2 - 2 * t)) * |ξ 1| ^ (-(2 - 2 * t)) :=
          norm_g1Raw_le ht1 ht2 h0 h1 (ξ 2)
      _ = Kg1 t s * |ξ 0| ^ (-(2 - 2 * t)) * |ξ 1| ^ (-(2 - 2 * t)) * 1 := (mul_one _).symm
      _ ≤ Kg1 t s * |ξ 0| ^ (-σ₁) * |ξ 1| ^ (-σ₂) * |ξ 2| ^ (-σ₃) := by gcongr
  have hb2 : ‖g1 t s (permR3 swap01 ξ)‖ ≤
      Kg1 t s * |ξ 0| ^ (-σ₁) * |ξ 1| ^ (-σ₂) * |ξ 2| ^ (-σ₃) := by
    have hs0 : permR3 swap01 ξ 0 = ξ 1 := by simp [permR3_apply, swap01]
    have hs1 : permR3 swap01 ξ 1 = ξ 0 := by simp [permR3_apply, swap01]
    calc ‖g1 t s (permR3 swap01 ξ)‖
        ≤ Kg1 t s * |permR3 swap01 ξ 0| ^ (-(2 - 2 * t)) *
            |permR3 swap01 ξ 1| ^ (-(2 - 2 * t)) :=
          norm_g1Raw_le ht1 ht2 (hs0.symm ▸ h1) (hs1.symm ▸ h0) _
      _ = Kg1 t s * |ξ 0| ^ (-(2 - 2 * t)) * |ξ 1| ^ (-(2 - 2 * t)) * 1 := by rw [hs0, hs1]; ring
      _ ≤ Kg1 t s * |ξ 0| ^ (-σ₁) * |ξ 1| ^ (-σ₂) * |ξ 2| ^ (-σ₃) := by gcongr
  have hb3 : ‖g1 t s (permR3 swap02 ξ)‖ ≤
      Kg1 t s * |ξ 0| ^ (-σ₁) * |ξ 1| ^ (-σ₂) * |ξ 2| ^ (-σ₃) := by
    have hs0 : permR3 swap02 ξ 0 = ξ 2 := by simp [permR3_apply, swap02]
    have hs1 : permR3 swap02 ξ 1 = ξ 1 := by
      simp [permR3_apply, swap02, Equiv.swap_apply_of_ne_of_ne]
    calc ‖g1 t s (permR3 swap02 ξ)‖
        ≤ Kg1 t s * |permR3 swap02 ξ 0| ^ (-(2 - 2 * t)) *
            |permR3 swap02 ξ 1| ^ (-(2 - 2 * t)) :=
          norm_g1Raw_le ht1 ht2 (hs0.symm ▸ h2) (hs1.symm ▸ h1) _
      _ = Kg1 t s * 1 * |ξ 1| ^ (-(2 - 2 * t)) * |ξ 2| ^ (-(2 - 2 * t)) := by rw [hs0, hs1]; ring
      _ ≤ Kg1 t s * |ξ 0| ^ (-σ₁) * |ξ 1| ^ (-σ₂) * |ξ 2| ^ (-σ₃) := by gcongr
  unfold gFull
  calc ‖g1 t s ξ + g1 t s (permR3 swap01 ξ) + g1 t s (permR3 swap02 ξ)‖
      ≤ ‖g1 t s ξ + g1 t s (permR3 swap01 ξ)‖ + ‖g1 t s (permR3 swap02 ξ)‖ := norm_add_le _ _
    _ ≤ ‖g1 t s ξ‖ + ‖g1 t s (permR3 swap01 ξ)‖ + ‖g1 t s (permR3 swap02 ξ)‖ := by
        linarith [norm_add_le (g1 t s ξ) (g1 t s (permR3 swap01 ξ))]
    _ ≤ 3 * Kg1 t s * |ξ 0| ^ (-σ₁) * |ξ 1| ^ (-σ₂) * |ξ 2| ^ (-σ₃) := by linarith


/-! ### Section 5: Non-Vanishing 1D and 2D Asymptotic Factors -/

/-- 1D Fourier transform of a real-valued `ContDiffBump`. -/
noncomputable def bumpHat {c : ℝ} (b : ContDiffBump c) (u : ℝ) : ℂ :=
  ∫ ξ : ℝ, Complex.exp (-Complex.I * ((u * ξ : ℝ) : ℂ)) * (b ξ : ℂ)

lemma bump_toSchwartz {c : ℝ} (b : ContDiffBump c) :
    HasCompactSupport (fun ξ : ℝ => (b ξ : ℂ)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun ξ : ℝ => (b ξ : ℂ)) :=
  ⟨b.hasCompactSupport.comp_left Complex.ofReal_zero,
    Complex.ofRealCLM.contDiff.comp b.contDiff⟩

/-- Schwartz decay of the 1D Fourier transform of a `ContDiffBump`. -/
lemma bumpHat_decay {c : ℝ} (b : ContDiffBump c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, ‖bumpHat b u‖ ≤ C / (1 + u ^ 2) := by
  let φ : SchwartzMap ℝ ℂ := (bump_toSchwartz b).1.toSchwartzMap (bump_toSchwartz b).2
  let ψ : SchwartzMap ℝ ℂ := SchwartzMap.fourierTransformCLM ℂ φ
  have hEq : ∀ u : ℝ, bumpHat b u = ψ ((2 * Real.pi)⁻¹ * u) := by
    intro u
    change bumpHat b u = (SchwartzMap.fourierTransformCLM ℂ φ) ((2 * Real.pi)⁻¹ * u)
    rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe, Real.fourier_eq]
    unfold bumpHat
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    have hφ : φ ξ = (b ξ : ℂ) := rfl
    rw [hφ]
    congr 2
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hr : 2 * Real.pi * -(@inner ℝ _ _ ξ ((2 * Real.pi)⁻¹ * u)) = -(u * ξ) := by
      simp only [RCLike.inner_apply, conj_trivial]
      field_simp [hpi]
    rw [hr]
    push_cast
    ring
  set S0 : ℝ := SchwartzMap.seminorm ℝ 0 0 ψ
  set S2 : ℝ := SchwartzMap.seminorm ℝ 2 0 ψ
  have hS0 : 0 ≤ S0 := apply_nonneg _ ψ
  have hS2 : 0 ≤ S2 := apply_nonneg _ ψ
  set k : ℝ := (2 * Real.pi) ^ 2
  have hk1 : 1 ≤ k := by have := Real.pi_gt_three; nlinarith
  refine ⟨k * (S0 + S2), by positivity, fun u => ?_⟩
  rw [hEq u]
  have h0 : ‖ψ ((2 * Real.pi)⁻¹ * u)‖ ≤ S0 := by
    simpa [pow_zero, one_mul] using
      SchwartzMap.norm_pow_mul_le_seminorm ℝ ψ 0 ((2 * Real.pi)⁻¹ * u)
  have h2 : ‖(2 * Real.pi)⁻¹ * u‖ ^ 2 * ‖ψ ((2 * Real.pi)⁻¹ * u)‖ ≤ S2 :=
    SchwartzMap.norm_pow_mul_le_seminorm ℝ ψ 2 ((2 * Real.pi)⁻¹ * u)
  rw [le_div_iff₀ (by positivity)]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hscale : 1 + u ^ 2 ≤ k * (1 + ‖(2 * Real.pi)⁻¹ * u‖ ^ 2) := by
    rw [Real.norm_eq_abs, sq_abs, mul_pow, inv_pow]
    have hv : k * ((2 * Real.pi) ^ 2)⁻¹ * u ^ 2 = u ^ 2 := by
      simp only [k]; field_simp [hpi]
    calc 1 + u ^ 2 ≤ k + u ^ 2 := by linarith
      _ = k * (1 + ((2 * Real.pi) ^ 2)⁻¹ * u ^ 2) := by
            rw [mul_add, mul_one, ← mul_assoc, hv]
  calc ‖ψ ((2 * Real.pi)⁻¹ * u)‖ * (1 + u ^ 2)
      ≤ ‖ψ ((2 * Real.pi)⁻¹ * u)‖ * (k * (1 + ‖(2 * Real.pi)⁻¹ * u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hscale (norm_nonneg _)
    _ = k * (‖ψ ((2 * Real.pi)⁻¹ * u)‖ + ‖(2 * Real.pi)⁻¹ * u‖ ^ 2 * ‖ψ ((2 * Real.pi)⁻¹ * u)‖) :=
        by ring
    _ ≤ k * (S0 + S2) := by gcongr

/-- Degree-4 Schwartz decay of the 1D Fourier transform of a `ContDiffBump`. -/
lemma bumpHat_decay4 {c : ℝ} (b : ContDiffBump c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, ‖bumpHat b u‖ ≤ C / (1 + u ^ 2) ^ 2 := by
  let φ : SchwartzMap ℝ ℂ := (bump_toSchwartz b).1.toSchwartzMap (bump_toSchwartz b).2
  let ψ : SchwartzMap ℝ ℂ := SchwartzMap.fourierTransformCLM ℂ φ
  have hEq : ∀ u : ℝ, bumpHat b u = ψ ((2 * Real.pi)⁻¹ * u) := by
    intro u
    change bumpHat b u = (SchwartzMap.fourierTransformCLM ℂ φ) ((2 * Real.pi)⁻¹ * u)
    rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe, Real.fourier_eq]
    unfold bumpHat
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    have hφ : φ ξ = (b ξ : ℂ) := rfl
    rw [hφ]
    congr 2
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hr : 2 * Real.pi * -(@inner ℝ _ _ ξ ((2 * Real.pi)⁻¹ * u)) = -(u * ξ) := by
      simp only [RCLike.inner_apply, conj_trivial]
      field_simp [hpi]
    rw [hr]
    push_cast
    ring
  set S0 : ℝ := SchwartzMap.seminorm ℝ 0 0 ψ
  set S4 : ℝ := SchwartzMap.seminorm ℝ 4 0 ψ
  have hS0 : 0 ≤ S0 := apply_nonneg _ ψ
  have hS4 : 0 ≤ S4 := apply_nonneg _ ψ
  set k : ℝ := (2 * Real.pi) ^ 2
  have hk1 : 1 ≤ k := by have := Real.pi_gt_three; nlinarith
  refine ⟨2 * k ^ 2 * (S0 + S4), by positivity, fun u => ?_⟩
  rw [hEq u]
  have h0 : ‖ψ ((2 * Real.pi)⁻¹ * u)‖ ≤ S0 := by
    simpa [pow_zero, one_mul] using
      SchwartzMap.norm_pow_mul_le_seminorm ℝ ψ 0 ((2 * Real.pi)⁻¹ * u)
  have h4 : ‖(2 * Real.pi)⁻¹ * u‖ ^ 4 * ‖ψ ((2 * Real.pi)⁻¹ * u)‖ ≤ S4 :=
    SchwartzMap.norm_pow_mul_le_seminorm ℝ ψ 4 ((2 * Real.pi)⁻¹ * u)
  rw [le_div_iff₀ (by positivity)]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hscale1 : 1 + u ^ 2 ≤ k * (1 + ‖(2 * Real.pi)⁻¹ * u‖ ^ 2) := by
    rw [Real.norm_eq_abs, sq_abs, mul_pow, inv_pow]
    have hv : k * ((2 * Real.pi) ^ 2)⁻¹ * u ^ 2 = u ^ 2 := by
      simp only [k]; field_simp [hpi]
    calc 1 + u ^ 2 ≤ k + u ^ 2 := by linarith
      _ = k * (1 + ((2 * Real.pi) ^ 2)⁻¹ * u ^ 2) := by
            rw [mul_add, mul_one, ← mul_assoc, hv]
  have hscale2 : (1 + u ^ 2) ^ 2 ≤ 2 * k ^ 2 * (1 + ‖(2 * Real.pi)⁻¹ * u‖ ^ 4) := by
    set v : ℝ := ‖(2 * Real.pi)⁻¹ * u‖ ^ 2
    have hsq : (1 + v) ^ 2 ≤ 2 * (1 + v ^ 2) := by nlinarith [sq_nonneg (v - 1)]
    have hv4 : v ^ 2 = ‖(2 * Real.pi)⁻¹ * u‖ ^ 4 := by simp only [v]; ring
    calc (1 + u ^ 2) ^ 2 ≤ (k * (1 + v)) ^ 2 := pow_le_pow_left₀ (by positivity) hscale1 2
      _ = k ^ 2 * (1 + v) ^ 2 := by ring
      _ ≤ k ^ 2 * (2 * (1 + v ^ 2)) := by gcongr
      _ = 2 * k ^ 2 * (1 + ‖(2 * Real.pi)⁻¹ * u‖ ^ 4) := by rw [hv4]; ring
  calc ‖ψ ((2 * Real.pi)⁻¹ * u)‖ * (1 + u ^ 2) ^ 2
      ≤ ‖ψ ((2 * Real.pi)⁻¹ * u)‖ * (2 * k ^ 2 * (1 + ‖(2 * Real.pi)⁻¹ * u‖ ^ 4)) :=
        mul_le_mul_of_nonneg_left hscale2 (norm_nonneg _)
    _ = 2 * k ^ 2 * (‖ψ ((2 * Real.pi)⁻¹ * u)‖ +
          ‖(2 * Real.pi)⁻¹ * u‖ ^ 4 * ‖ψ ((2 * Real.pi)⁻¹ * u)‖) :=
        by ring
    _ ≤ 2 * k ^ 2 * (S0 + S4) := by gcongr

lemma continuous_bumpHat {c : ℝ} (b : ContDiffBump c) : Continuous (bumpHat b) := by
  let φ : SchwartzMap ℝ ℂ := (bump_toSchwartz b).1.toSchwartzMap (bump_toSchwartz b).2
  let ψ : SchwartzMap ℝ ℂ := SchwartzMap.fourierTransformCLM ℂ φ
  have hEq : bumpHat b = fun u => ψ ((2 * Real.pi)⁻¹ * u) := by
    funext u
    change bumpHat b u = (SchwartzMap.fourierTransformCLM ℂ φ) ((2 * Real.pi)⁻¹ * u)
    rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe, Real.fourier_eq]
    unfold bumpHat
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    have hφ : φ ξ = (b ξ : ℂ) := rfl
    rw [hφ]
    congr 2
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hr : 2 * Real.pi * -(@inner ℝ _ _ ξ ((2 * Real.pi)⁻¹ * u)) = -(u * ξ) := by
      simp only [RCLike.inner_apply, conj_trivial]
      field_simp [hpi]
    rw [hr]; push_cast; ring
  rw [hEq]
  exact ψ.continuous.comp (continuous_const.mul continuous_id)

/-- Integrability of `exp (-a * u) * u^(p - 1)` on `(0, ∞)` for `a > 0` and `p > 0`. -/
lemma integrableOn_exp_neg_mul_rpow {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    IntegrableOn (fun u : ℝ => Real.exp (-a * u) * u ^ (p - 1)) (Ioi 0) volume := by
  have hG : IntegrableOn (fun v : ℝ => Real.exp (-v) * v ^ (p - 1)) (Ioi 0) volume := by
    have hc := (Complex.GammaIntegral_convergent (s := (p : ℂ)) (by simpa using hp)).norm
    refine IntegrableOn.congr_fun hc (fun v hv => ?_) measurableSet_Ioi
    have hv0 : 0 < v := hv
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos hv0]
    simp
  have hcomp : IntegrableOn (fun u : ℝ =>
      Real.exp (-(a * u)) * (a * u) ^ (p - 1)) (Ioi 0) volume := by
    have h1 : Integrable (fun u : ℝ =>
        (Ioi (0 : ℝ)).indicator (fun v : ℝ => Real.exp (-v) * v ^ (p - 1)) (a * u)) volume :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr hG).comp_mul_left' ha.ne'
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine h1.congr (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Ioi (0 : ℝ)
    · have hau : a * u ∈ Ioi (0 : ℝ) := mul_pos ha hu
      simp [Set.indicator_of_mem hu, Set.indicator_of_mem hau]
    · have hau : a * u ∉ Ioi (0 : ℝ) := by
        simp only [mem_Ioi, not_lt] at hu ⊢; nlinarith
      simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hau]
  have hEq : Set.EqOn (fun u : ℝ => Real.exp (-a * u) * u ^ (p - 1))
      (fun u : ℝ => a ^ (1 - p) * (Real.exp (-(a * u)) * (a * u) ^ (p - 1))) (Ioi 0) := by
    intro u hu
    dsimp only
    have hu0 : 0 < u := hu
    rw [Real.mul_rpow ha.le hu0.le, neg_mul]
    have hcancel : a ^ (1 - p) * a ^ (p - 1) = 1 := by
      rw [← Real.rpow_add ha]; norm_num
    calc Real.exp (-(a * u)) * u ^ (p - 1)
        = (a ^ (1 - p) * a ^ (p - 1)) * (Real.exp (-(a * u)) * u ^ (p - 1)) := by
            rw [hcancel, one_mul]
      _ = a ^ (1 - p) * (Real.exp (-(a * u)) * (a ^ (p - 1) * u ^ (p - 1))) := by ring
  exact IntegrableOn.congr_fun (hcomp.const_mul (a ^ (1 - p))) hEq.symm measurableSet_Ioi

/-- Laplace transform of `u^(α - 1)` on `(0, ∞)` for `Re(α) > 0`, `Re(w) > 0`:
`∫_{u > 0} e^{-w u} u^{α - 1} du = w^{-α} Γ(α)`. -/
lemma laplace_rpow_eq_gamma {α w : ℂ} (hα : 0 < α.re) (hw : 0 < w.re) :
    ∫ u in Ioi (0 : ℝ), Complex.exp (-w * (u : ℂ)) * (u : ℂ) ^ (α - 1) =
      w ^ (-α) * Complex.Gamma α := by
  set U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U :=
    (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear 0).isPreconnected
  set F : ℂ → ℂ := fun z => ∫ u in Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ)) * (u : ℂ) ^ (α - 1)
  set G : ℂ → ℂ := fun z => z ^ (-α) * Complex.Gamma α
  have hG_diff : DifferentiableOn ℂ G U := by
    intro z hz
    have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz)
    exact (((hasDerivAt_id z).cpow_const hslit).mul_const
      (Complex.Gamma α)).differentiableAt.differentiableWithinAt
  have hF_diff : DifferentiableOn ℂ F U := by
    intro z₀ hz₀
    have hz₀_pos : 0 < z₀.re := hz₀
    set δ : ℝ := z₀.re / 2
    have hδ : 0 < δ := half_pos hz₀_pos
    have hmem : Metric.ball z₀ δ ∈ nhds z₀ := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)
    have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun z u => Complex.exp (-z * (u : ℂ)) * (u : ℂ) ^ (α - 1))
      (F' := fun z u => -(u : ℂ) * Complex.exp (-z * (u : ℂ)) * (u : ℂ) ^ (α - 1))
      (bound := fun u : ℝ => Real.exp (-δ * u) * u ^ (α.re + 1 - 1))
      hmem ?_ ?_ ?_ ?_ (integrableOn_exp_neg_mul_rpow hδ (by linarith)) ?_).2
    · exact hderiv.differentiableAt.differentiableWithinAt
    · refine Filter.Eventually.of_forall fun z => ?_
      have hc : ContinuousOn
          (fun u : ℝ => Complex.exp (-z * (u : ℂ)) * (u : ℂ) ^ (α - 1)) (Ioi 0) :=
        ((continuous_const.mul Complex.continuous_ofReal).cexp.continuousOn).mul
          (Complex.continuous_ofReal.continuousOn.cpow continuousOn_const
            (fun u hu => Complex.ofReal_mem_slitPlane.mpr hu))
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · have hc : ContinuousOn
          (fun u : ℝ => Complex.exp (-z₀ * (u : ℂ)) * (u : ℂ) ^ (α - 1)) (Ioi 0) :=
        ((continuous_const.mul Complex.continuous_ofReal).cexp.continuousOn).mul
          (Complex.continuous_ofReal.continuousOn.cpow continuousOn_const
            (fun u hu => Complex.ofReal_mem_slitPlane.mpr hu))
      refine (integrableOn_exp_neg_mul_rpow hz₀_pos hα).mono'
        (hc.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      simp [mul_re]
    · have hc : ContinuousOn
          (fun u : ℝ => -(u : ℂ) * Complex.exp (-z₀ * (u : ℂ)) * (u : ℂ) ^ (α - 1))
          (Ioi 0) :=
        ((Complex.continuous_ofReal.neg.mul
          ((continuous_const.mul Complex.continuous_ofReal).cexp)).continuousOn).mul
          (Complex.continuous_ofReal.continuousOn.cpow continuousOn_const
            (fun u hu => Complex.ofReal_mem_slitPlane.mpr hu))
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z hz
      have hu0 : 0 < u := hu
      have hzre : δ < z.re := by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
          simpa using Complex.abs_re_le_norm (z - z₀)
        have h2 : z₀.re - z.re ≤ |z.re - z₀.re| := by
          rw [abs_sub_comm]; exact le_abs_self _
        have hδ_eq : δ = z₀.re / 2 := rfl
        linarith
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hu0.le,
        Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      have hre : (-z * (u : ℂ)).re = -z.re * u := by simp [mul_re]
      have hexp : Real.exp (-z.re * u) ≤ Real.exp (-δ * u) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hpow : u * u ^ (α - 1).re = u ^ (α.re + 1 - 1) := by
        have hsub : (α - 1).re = α.re - 1 := by simp
        rw [hsub]
        calc u * u ^ (α.re - 1) = u ^ (1 : ℝ) * u ^ (α.re - 1) := by rw [Real.rpow_one]
          _ = u ^ (1 + (α.re - 1)) := (Real.rpow_add hu0 _ _).symm
          _ = u ^ (α.re + 1 - 1) := by ring_nf
      rw [hre]
      calc u * Real.exp (-z.re * u) * u ^ (α - 1).re
          = Real.exp (-z.re * u) * (u * u ^ (α - 1).re) := by ring
        _ ≤ Real.exp (-δ * u) * (u * u ^ (α - 1).re) := by gcongr
        _ = Real.exp (-δ * u) * u ^ (α.re + 1 - 1) := by rw [hpow]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ z _
      have h1 : HasDerivAt (fun w : ℂ => -w * (u : ℂ)) (-(u : ℂ)) z := by
        simpa using ((hasDerivAt_id z).neg).mul_const (u : ℂ)
      have h2 := (h1.cexp).mul_const ((u : ℂ) ^ (α - 1))
      exact h2.congr_deriv (by ring)
  -- Equality on positive real axis
  have hreal : ∀ r : ℝ, 0 < r → F (r : ℂ) = G (r : ℂ) := by
    intro r hr
    unfold F G
    rw [Complex.Gamma_eq_integral hα]
    unfold Complex.GammaIntegral
    have hEqOn : Set.EqOn (fun u : ℝ => Complex.exp (-(r : ℂ) * (u : ℂ)) * (u : ℂ) ^ (α - 1))
        (fun u : ℝ => (r : ℂ) ^ (1 - α) *
          ((Real.exp (-(r * u)) : ℂ) * ((r * u : ℝ) : ℂ) ^ (α - 1))) (Ioi 0) := by
      intro u hu
      dsimp only
      have hu0 : 0 ≤ u := le_of_lt hu
      rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hr.le hu0]
      have hcancel : (r : ℂ) ^ (1 - α) * (r : ℂ) ^ (α - 1) = 1 := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
        have : 1 - α + (α - 1) = 0 := by ring
        rw [this, Complex.cpow_zero]
      have hexp : Complex.exp (-(r : ℂ) * (u : ℂ)) = Complex.exp ((-(r * u) : ℝ) : ℂ) := by
        congr 1; push_cast; ring
      rw [hexp]
      calc Complex.exp ((-(r * u) : ℝ) : ℂ) * (u : ℂ) ^ (α - 1)
          = ((r : ℂ) ^ (1 - α) * (r : ℂ) ^ (α - 1)) *
              (Complex.exp ((-(r * u) : ℝ) : ℂ) * (u : ℂ) ^ (α - 1)) := by
              rw [hcancel, one_mul]
        _ = (r : ℂ) ^ (1 - α) *
              (Complex.exp ((-(r * u) : ℝ) : ℂ) * ((r : ℂ) ^ (α - 1) * (u : ℂ) ^ (α - 1))) := by
              ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hEqOn,
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_comp_mul_left_Ioi
        (fun v : ℝ => (Real.exp (-v) : ℂ) * (v : ℂ) ^ (α - 1)) 0 hr]
    simp only [mul_zero, Complex.real_smul]
    have hpow : (r : ℂ) ^ (1 - α) * ((r⁻¹ : ℝ) : ℂ) = (r : ℂ) ^ (-α) := by
      have hinv : ((r⁻¹ : ℝ) : ℂ) = (r : ℂ) ^ (-1 : ℂ) := by
        rw [Complex.cpow_neg_one, Complex.ofReal_inv]
      rw [hinv, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
      congr 1; ring
    rw [← mul_assoc, hpow]
  have hfreq : ∃ᶠ z in nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ, F z = G z := by
    rw [Filter.frequently_iff]
    intro s hs
    rw [Metric.mem_nhdsWithin_iff] at hs
    obtain ⟨ε, hε, hsub⟩ := hs
    set r : ℝ := 1 + ε / 2
    have hr_pos : 0 < r := by positivity
    have hmem : (r : ℂ) ∈ Metric.ball (1 : ℂ) ε ∩ {(1 : ℂ)}ᶜ := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have : (r : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) := by simp only [r]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      · simp only [mem_compl_iff, mem_singleton_iff]
        intro heq
        have : r = 1 := Complex.ofReal_injective heq
        have hr_eq : r = 1 + ε / 2 := rfl
        linarith
    exact ⟨(r : ℂ), hsub hmem, hreal r hr_pos⟩
  exact (hF_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hG_diff.analyticOnNhd hU_open) hU_pre (by simp [U]) hfreq hw

lemma integrable_abs_rpow_mul_inv_gen {p : ℝ} (hp1 : -1 < p) (hp2 : p ≤ 0) :
    Integrable (fun u : ℝ => |u| ^ p * (1 + u ^ 2)⁻¹) volume := by
  have hinv_int : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := by
    have h := integrable_inv_one_add_sq
    exact h
  have hmeas : AEStronglyMeasurable (fun u : ℝ => |u| ^ p * (1 + u ^ 2)⁻¹) volume :=
    ((continuous_abs.measurable.pow_const _).mul
      ((continuous_const.add (continuous_pow 2)).inv₀
        (fun u : ℝ => (by positivity : 1 + u ^ 2 ≠ 0))).measurable).aestronglyMeasurable
  have h1 : IntegrableOn (fun u : ℝ => |u| ^ p * (1 + u ^ 2)⁻¹) (Ioc 0 1) volume := by
    have hrpow : IntegrableOn (fun u : ℝ => u ^ p) (Ioc 0 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' hp1).1
    refine hrpow.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    rw [Real.norm_of_nonneg (by positivity), abs_of_pos hu0]
    have hinv : (1 + u ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg u])
    calc u ^ p * (1 + u ^ 2)⁻¹ ≤ u ^ p * 1 := by gcongr
      _ = u ^ p := mul_one _
  have h2 : IntegrableOn (fun u : ℝ => |u| ^ p * (1 + u ^ 2)⁻¹) (Ioi 1) volume := by
    refine hinv_int.integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 ≤ u := le_of_lt hu
    rw [Real.norm_of_nonneg (by positivity), abs_of_pos (lt_trans zero_lt_one hu)]
    have hpow : u ^ p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 hp2
    calc u ^ p * (1 + u ^ 2)⁻¹ ≤ 1 * (1 + u ^ 2)⁻¹ := by gcongr
      _ = (1 + u ^ 2)⁻¹ := one_mul _
  have hpos : IntegrableOn (fun u : ℝ => |u| ^ p * (1 + u ^ 2)⁻¹) (Ioi 0) volume := by
    have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
      ext u; simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro hu; by_cases h : u ≤ 1
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr (lt_of_not_ge h)
      · rintro (⟨hu, _⟩ | hu); exact hu; exact lt_trans zero_lt_one hu
    rw [hunion]; exact h1.union h2
  have hneg : IntegrableOn (fun u : ℝ => |u| ^ p * (1 + u ^ 2)⁻¹) (Iio 0) volume := by
    have hcomp := hpos.comp_neg
    have hpre : -Ioi (0 : ℝ) = Iio 0 := by ext u; simp
    rw [hpre] at hcomp
    simpa [abs_neg, neg_sq] using hcomp
  have huniv : (univ : Set ℝ) =ᵐ[volume] ((Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ)) := by
    have h1 : ∀ᵐ x : ℝ ∂volume, (x ∈ (univ : Set ℝ)) = (x ∈ (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ)) := by
      rw [ae_iff]
      have hsub :
          {x : ℝ | ¬((x ∈ (univ : Set ℝ)) = (x ∈ (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ)))} ⊆ {0} := by
        intro x hx
        simp only [mem_ofPred_eq, mem_univ, eq_iff_iff, true_iff, mem_union, mem_Iio, mem_Ioi,
          not_or, not_lt] at hx
        simp only [mem_singleton_iff]; linarith
      exact measure_mono_null hsub Real.volume_singleton
    exact h1
  rw [← integrableOn_univ, integrableOn_congr_set_ae huniv]
  exact hneg.union hpos

lemma cpow_I_sub_neg_I (α : ℂ) {ξ : ℝ} (hξ : 0 < ξ) :
    (Complex.I * (ξ : ℂ)) ^ (-α) - (-Complex.I * (ξ : ℂ)) ^ (-α) =
      (-2 * Complex.I * Complex.sin ((Real.pi : ℂ) * α / 2)) * (ξ : ℂ) ^ (-α) := by
  have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
  have h1 : Complex.I * (ξ : ℂ) = (ξ : ℂ) * Complex.I := mul_comm _ _
  have h2 : -Complex.I * (ξ : ℂ) = (ξ : ℂ) * (-Complex.I) := mul_comm _ _
  have hlogI : Complex.log Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, Complex.arg_I]
  have hlognI : Complex.log (-Complex.I) = -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, Complex.arg_neg_I]
  rw [h1, h2,
    Complex.cpow_def_of_ne_zero (mul_ne_zero hξc Complex.I_ne_zero),
    Complex.cpow_def_of_ne_zero (mul_ne_zero hξc (neg_ne_zero.mpr Complex.I_ne_zero)),
    Complex.cpow_def_of_ne_zero hξc,
    Complex.log_ofReal_mul hξ Complex.I_ne_zero,
    Complex.log_ofReal_mul hξ (neg_ne_zero.mpr Complex.I_ne_zero),
    hlogI, hlognI, ← Complex.ofReal_log hξ.le]
  have he1 : ((Real.log ξ : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) * (-α) =
      (Real.log ξ : ℂ) * (-α) + -((Real.pi : ℂ) * α / 2) * Complex.I := by
    push_cast; ring
  have he2 : ((Real.log ξ : ℂ) + -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) * (-α) =
      (Real.log ξ : ℂ) * (-α) + ((Real.pi : ℂ) * α / 2) * Complex.I := by
    push_cast; ring
  rw [he1, he2, Complex.exp_add, Complex.exp_add, Complex.sin]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination
    Complex.exp ((Real.log ξ : ℂ) * (-α)) *
      (Complex.exp (-((Real.pi : ℂ) * α / 2) * Complex.I) -
        Complex.exp (((Real.pi : ℂ) * α / 2) * Complex.I)) * hI2

/-- 1D odd factor is nonzero for a suitable bump `b₁` centered at `3 / 4` with `rOut ≤ 1 / 8`. -/
lemma exists_chi_nonzero {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1) :
    ∃ (b₁ : ContDiffBump (3 / 4 : ℝ)),
      b₁.rOut ≤ 1 / 8 ∧
      ∫ u : ℝ, (u : ℂ) * ((|u| : ℝ) : ℂ) ^ (-(2 * t : ℂ) + (2 * s : ℂ) * Complex.I) *
        bumpHat b₁ u ≠ 0 := by
  set α : ℂ := (2 - 2 * t : ℂ) + (2 * s : ℂ) * Complex.I
  have hα_re : α.re = 2 - 2 * t := by simp [α]
  have hα_pos : 0 < α.re := by rw [hα_re]; linarith
  have hα_lt1 : α.re < 1 := by rw [hα_re]; linarith
  have hexp_eq : -(2 * t : ℂ) + (2 * s : ℂ) * Complex.I = α - 2 := by
    simp only [α]; ring
  rw [hexp_eq]
  -- Choose `b₁` with small radius around `3/4` so `∫ ξ^(-α) b₁(ξ) ≠ 0`
  set w₀ : ℂ := ((3 / 4 : ℝ) : ℂ) ^ (-α)
  have hw₀ : w₀ ≠ 0 := by
    simp only [w₀]
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _
  set u₀ : ℂ := starRingEnd ℂ w₀
  have hre0 : 0 < (u₀ * w₀).re := by
    have hmul : u₀ * w₀ = ((‖w₀‖ ^ 2 : ℝ) : ℂ) := by
      simp only [u₀, Complex.conj_mul']; push_cast; rfl
    rw [hmul, Complex.ofReal_re]
    exact sq_pos_of_pos (norm_pos_iff.mpr hw₀)
  have hcont_re : ContinuousAt (fun ξ : ℝ => (u₀ * (ξ : ℂ) ^ (-α)).re) (3 / 4 : ℝ) := by
    have hcp : ContinuousAt (fun ξ : ℝ => (ξ : ℂ) ^ (-α)) (3 / 4 : ℝ) :=
      (((hasDerivAt_id (((3 / 4 : ℝ) : ℂ))).cpow_const
        (Complex.ofReal_mem_slitPlane.mpr (by norm_num : (0 : ℝ) < 3 / 4))).continuousAt).comp
        Complex.continuous_ofReal.continuousAt
    exact Complex.continuous_re.continuousAt.comp (continuousAt_const.mul hcp)
  have hnhds : {ξ : ℝ | 0 < (u₀ * (ξ : ℂ) ^ (-α)).re} ∈ nhds (3 / 4 : ℝ) :=
    hcont_re.eventually (isOpen_Ioi.mem_nhds hre0)
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp hnhds
  set r : ℝ := min r₀ (1 / 8)
  have hr_pos : 0 < r := lt_min hr₀ (by norm_num)
  have hr_le : r ≤ 1 / 8 := min_le_right _ _
  have hball : ∀ ξ ∈ Metric.ball (3 / 4 : ℝ) r, 0 < (u₀ * (ξ : ℂ) ^ (-α)).re :=
    fun ξ hξ => hball₀ (Metric.ball_subset_ball (min_le_left _ _) hξ)
  let b₁ : ContDiffBump (3 / 4 : ℝ) := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  refine ⟨b₁, hr_le, ?_⟩
  have hsupp_Icc : ∀ ξ : ℝ, b₁ ξ ≠ 0 → ξ ∈ Icc (1 / 2 : ℝ) 1 := by
    intro ξ hξ
    have hm : ξ ∈ Function.support b₁ := hξ
    rw [b₁.support_eq, Metric.mem_ball, Real.dist_eq] at hm
    have habs : |ξ - 3 / 4| < 1 / 8 := lt_of_lt_of_le hm hr_le
    rw [abs_lt] at habs
    exact ⟨by linarith, by linarith⟩
  -- Step 1: Rewrite LHS as `∫ u in Ioi 0, u^(α - 1) * (bumpHat b₁ u - bumpHat b₁ (-u))`
  set f : ℝ → ℂ := fun u => (u : ℂ) * ((|u| : ℝ) : ℂ) ^ (α - 2) * bumpHat b₁ u
  obtain ⟨Cb, hCb, hbd_b⟩ := bumpHat_decay b₁
  have hf_int : Integrable f volume := by
    have hdom : Integrable (fun u : ℝ => Cb * (|u| ^ (α.re - 1) * (1 + u ^ 2)⁻¹)) volume :=
      (integrable_abs_rpow_mul_inv_gen (by linarith) (by linarith)).const_mul Cb
    have hmeas : AEStronglyMeasurable f volume := by
      have hopen : IsOpen ({0}ᶜ : Set ℝ) := isOpen_compl_singleton
      have hcont_on : ContinuousOn f ({0}ᶜ : Set ℝ) := by
        have hc1 : ContinuousOn (fun u : ℝ => ((|u| : ℝ) : ℂ) ^ (α - 2)) ({0}ᶜ : Set ℝ) :=
          (Complex.continuous_ofReal.comp continuous_abs).continuousOn.cpow continuousOn_const
            (fun u hu => Complex.ofReal_mem_slitPlane.mpr (abs_pos.mpr hu))
        exact (Complex.continuous_ofReal.continuousOn.mul hc1).mul
          (continuous_bumpHat b₁).continuousOn
      have hm : AEStronglyMeasurable (({0}ᶜ : Set ℝ).indicator f) volume :=
        (aestronglyMeasurable_indicator_iff hopen.measurableSet).mpr
          (hcont_on.aestronglyMeasurable hopen.measurableSet)
      refine hm.congr ?_
      have hae : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hae] with u hu
      exact Set.indicator_of_mem hu f
    refine hdom.mono' hmeas ?_
    have hae : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hae] with u hu
    have hu_pos : 0 < |u| := abs_pos.mpr hu
    simp only [f]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
    have hre_sub : (α - 2).re = α.re - 2 := by simp
    have hpow : |u| * |u| ^ (α - 2).re = |u| ^ (α.re - 1) := by
      rw [hre_sub]
      calc |u| * |u| ^ (α.re - 2) = |u| ^ (1 : ℝ) * |u| ^ (α.re - 2) := by rw [Real.rpow_one]
        _ = |u| ^ (1 + (α.re - 2)) := (Real.rpow_add hu_pos _ _).symm
        _ = |u| ^ (α.re - 1) := by ring_nf
    rw [hpow]
    calc |u| ^ (α.re - 1) * ‖bumpHat b₁ u‖
        ≤ |u| ^ (α.re - 1) * (Cb / (1 + u ^ 2)) := by gcongr; exact hbd_b u
      _ = Cb * (|u| ^ (α.re - 1) * (1 + u ^ 2)⁻¹) := by rw [div_eq_mul_inv]; ring
  have hsplit : ∫ u : ℝ, f u =
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (α - 1) * (bumpHat b₁ u - bumpHat b₁ (-u)) := by
    have huniv : (univ : Set ℝ) =ᵐ[volume] ((Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ)) := by
      have h1 : ∀ᵐ x : ℝ ∂volume, (x ∈ (univ : Set ℝ)) = (x ∈ (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ)) := by
        rw [ae_iff]
        have hsub :
            {x : ℝ | ¬((x ∈ (univ : Set ℝ)) = (x ∈ (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ)))} ⊆ {0} := by
          intro x hx
          simp only [mem_ofPred_eq, mem_univ, eq_iff_iff, true_iff, mem_union, mem_Iio, mem_Ioi,
            not_or, not_lt] at hx
          simp only [mem_singleton_iff]; linarith
        exact measure_mono_null hsub Real.volume_singleton
      exact h1
    have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
      Set.disjoint_left.mpr (fun x hx1 hx2 => by simp only [mem_Iio, mem_Ioi] at hx1 hx2; linarith)
    rw [← MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_congr_set huniv,
      MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        hf_int.integrableOn hf_int.integrableOn]
    have hneg : ∫ u in Iio (0 : ℝ), f u = ∫ u in Ioi (0 : ℝ), f (-u) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Iio,
        ← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_neg_eq_self]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      by_cases hu : u ∈ Ioi (0 : ℝ)
      · have hnu : -u ∈ Iio (0 : ℝ) := by simp only [mem_Ioi] at hu; simp [hu]
        simp [Set.indicator_of_mem hu, Set.indicator_of_mem hnu]
      · have hnu : -u ∉ Iio (0 : ℝ) := by simp only [mem_Ioi] at hu; simp [hu]
        simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hnu]
    rw [hneg, add_comm]
    have hfn_int : IntegrableOn (fun u => f (-u)) (Ioi 0) volume := by
      have hc := hf_int.comp_neg
      exact hc.integrableOn
    rw [← MeasureTheory.integral_add hf_int.integrableOn hfn_int]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hu0 : 0 < u := hu
    have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    have hpow : (u : ℂ) * (u : ℂ) ^ (α - 2) = (u : ℂ) ^ (α - 1) := by
      calc (u : ℂ) * (u : ℂ) ^ (α - 2) = (u : ℂ) ^ (1 : ℂ) * (u : ℂ) ^ (α - 2) := by
            rw [Complex.cpow_one]
        _ = (u : ℂ) ^ (1 + (α - 2)) := (Complex.cpow_add _ _ huc).symm
        _ = (u : ℂ) ^ (α - 1) := by congr 1; ring
    simp only [f, abs_of_pos hu0, abs_neg, Complex.ofReal_neg]
    linear_combination (bumpHat b₁ u - bumpHat b₁ (-u)) * hpow
  -- Step 2: Regularize by `exp (-ε_n u)` with `ε_n = 1 / (n + 1)`
  set ε : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  have hε_lim : Tendsto ε atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  set A : ℕ → ℂ := fun n =>
    ∫ u in Ioi (0 : ℝ), Complex.exp (-((ε n : ℝ) : ℂ) * (u : ℂ)) *
      ((u : ℂ) ^ (α - 1) * (bumpHat b₁ u - bumpHat b₁ (-u)))
  have hker_int : IntegrableOn
      (fun u : ℝ => (u : ℂ) ^ (α - 1) * (bumpHat b₁ u - bumpHat b₁ (-u))) (Ioi 0) volume := by
    have hfn_int : IntegrableOn (fun u => f (-u)) (Ioi 0) volume := hf_int.comp_neg.integrableOn
    refine IntegrableOn.congr_fun (hf_int.integrableOn.add hfn_int)
      (fun u hu => ?_) measurableSet_Ioi
    have hu0 : 0 < u := hu
    have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    have hpow : (u : ℂ) * (u : ℂ) ^ (α - 2) = (u : ℂ) ^ (α - 1) := by
      calc (u : ℂ) * (u : ℂ) ^ (α - 2) = (u : ℂ) ^ (1 : ℂ) * (u : ℂ) ^ (α - 2) := by
            rw [Complex.cpow_one]
        _ = (u : ℂ) ^ (1 + (α - 2)) := (Complex.cpow_add _ _ huc).symm
        _ = (u : ℂ) ^ (α - 1) := by congr 1; ring
    simp only [Pi.add_apply, f, abs_of_pos hu0, abs_neg, Complex.ofReal_neg]
    linear_combination (bumpHat b₁ u - bumpHat b₁ (-u)) * hpow
  have hA_lim1 : Tendsto A atTop
      (nhds (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (α - 1) * (bumpHat b₁ u - bumpHat b₁ (-u)))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun u => ‖(u : ℂ) ^ (α - 1) * (bumpHat b₁ u - bumpHat b₁ (-u))‖) ?_ hker_int.norm ?_ ?_
    · intro n
      exact ((continuous_const.mul Complex.continuous_ofReal).cexp.aestronglyMeasurable).mul
        hker_int.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      rw [norm_mul, Complex.norm_exp]
      have hre : (-((ε n : ℝ) : ℂ) * (u : ℂ)).re = -(ε n * u) := by simp
      rw [hre]
      have hexp : Real.exp (-(ε n * u)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have := hε_pos n; nlinarith)
      calc Real.exp (-(ε n * u)) * ‖(u : ℂ) ^ (α - 1) * (bumpHat b₁ u - bumpHat b₁ (-u))‖
          ≤ 1 * ‖(u : ℂ) ^ (α - 1) * (bumpHat b₁ u - bumpHat b₁ (-u))‖ := by gcongr
        _ = ‖(u : ℂ) ^ (α - 1) * (bumpHat b₁ u - bumpHat b₁ (-u))‖ := one_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hexp : Tendsto (fun n => Complex.exp (-((ε n : ℝ) : ℂ) * (u : ℂ))) atTop (nhds 1) := by
        have h0 : Tendsto (fun n => -((ε n : ℝ) : ℂ) * (u : ℂ)) atTop (nhds 0) := by
          simpa using
            ((Complex.continuous_ofReal.continuousAt.tendsto.comp hε_lim).neg).mul_const (u : ℂ)
        simpa [Complex.exp_zero, Function.comp_def] using
          Complex.continuous_exp.continuousAt.tendsto.comp h0
      simpa [one_mul] using hexp.mul_const _
  -- Step 3: Fubini + Laplace formula for each `A n`
  have hb₁_int : Integrable (fun ξ : ℝ => (b₁ ξ : ℂ)) volume :=
    (Complex.continuous_ofReal.comp b₁.continuous).integrable_of_hasCompactSupport
      (b₁.hasCompactSupport.comp_left Complex.ofReal_zero)
  have hA_eq : ∀ n, A n = ∫ ξ : ℝ,
      ((((ε n : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) ^ (-α) -
        (((ε n : ℝ) : ℂ) - Complex.I * (ξ : ℂ)) ^ (-α)) * Complex.Gamma α * (b₁ ξ : ℂ) := by
    intro n
    have hprod_int : Integrable (Function.uncurry fun u ξ : ℝ =>
        Complex.exp (-((ε n : ℝ) : ℂ) * (u : ℂ)) * (u : ℂ) ^ (α - 1) *
          ((Complex.exp (-Complex.I * ((u * ξ : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((u * ξ : ℝ) : ℂ))) * (b₁ ξ : ℂ)))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ =>
          (2 * (Real.exp (-ε n * p.1) * p.1 ^ (α.re - 1))) * ‖(b₁ p.2 : ℂ)‖)
          ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
        ((integrableOn_exp_neg_mul_rpow (hε_pos n) hα_pos).const_mul 2).mul_prod hb₁_int.norm
      have hmeas : AEStronglyMeasurable (Function.uncurry fun u ξ : ℝ =>
          Complex.exp (-((ε n : ℝ) : ℂ) * (u : ℂ)) * (u : ℂ) ^ (α - 1) *
            ((Complex.exp (-Complex.I * ((u * ξ : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((u * ξ : ℝ) : ℂ))) * (b₁ ξ : ℂ)))
          ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
        have hc1 : ContinuousOn (fun u : ℝ =>
            Complex.exp (-((ε n : ℝ) : ℂ) * (u : ℂ)) * (u : ℂ) ^ (α - 1)) (Ioi 0) :=
          ((continuous_const.mul Complex.continuous_ofReal).cexp.continuousOn).mul
            (Complex.continuous_ofReal.continuousOn.cpow continuousOn_const
              (fun u hu => Complex.ofReal_mem_slitPlane.mpr hu))
        have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ =>
            Complex.exp (-((ε n : ℝ) : ℂ) * (p.1 : ℂ)) * (p.1 : ℂ) ^ (α - 1))
            ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
          (hc1.aestronglyMeasurable measurableSet_Ioi).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst
        have hc2 : Continuous (fun p : ℝ × ℝ =>
            (Complex.exp (-Complex.I * ((p.1 * p.2 : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((p.1 * p.2 : ℝ) : ℂ))) * (b₁ p.2 : ℂ)) :=
          (((continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_fst.mul continuous_snd))).cexp).sub
            ((continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_fst.mul continuous_snd))).cexp)).mul
            ((Complex.continuous_ofReal.comp b₁.continuous).comp continuous_snd)
        exact hm1.mul hc2.aestronglyMeasurable
      refine hdom.mono' hmeas ?_
      have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume), p.1 ∈ Ioi (0 : ℝ) :=
        Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hae] with p hp
      have hp0 : 0 < p.1 := hp
      dsimp only [Function.uncurry]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hp0]
      have hre : (-((ε n : ℝ) : ℂ) * (p.1 : ℂ)).re = -ε n * p.1 := by simp
      have hre2 : (α - 1).re = α.re - 1 := by simp
      have hosc : ‖Complex.exp (-Complex.I * ((p.1 * p.2 : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((p.1 * p.2 : ℝ) : ℂ))‖ ≤ 2 := by
        have hn1 : ‖Complex.exp (-Complex.I * ((p.1 * p.2 : ℝ) : ℂ))‖ = 1 := by
          have : -Complex.I * ((p.1 * p.2 : ℝ) : ℂ) = ((-(p.1 * p.2) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        have hn2 : ‖Complex.exp (Complex.I * ((p.1 * p.2 : ℝ) : ℂ))‖ = 1 := by
          have : Complex.I * ((p.1 * p.2 : ℝ) : ℂ) = ((p.1 * p.2 : ℝ) : ℂ) * Complex.I := by ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        calc ‖Complex.exp (-Complex.I * ((p.1 * p.2 : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((p.1 * p.2 : ℝ) : ℂ))‖
            ≤ ‖Complex.exp (-Complex.I * ((p.1 * p.2 : ℝ) : ℂ))‖ +
              ‖Complex.exp (Complex.I * ((p.1 * p.2 : ℝ) : ℂ))‖ := norm_sub_le _ _
          _ = 2 := by rw [hn1, hn2]; norm_num
      rw [hre, hre2]
      calc Real.exp (-ε n * p.1) * p.1 ^ (α.re - 1) *
            (‖Complex.exp (-Complex.I * ((p.1 * p.2 : ℝ) : ℂ)) -
              Complex.exp (Complex.I * ((p.1 * p.2 : ℝ) : ℂ))‖ * ‖(b₁ p.2 : ℂ)‖)
          ≤ Real.exp (-ε n * p.1) * p.1 ^ (α.re - 1) * (2 * ‖(b₁ p.2 : ℂ)‖) := by gcongr
        _ = 2 * (Real.exp (-ε n * p.1) * p.1 ^ (α.re - 1)) * ‖(b₁ p.2 : ℂ)‖ := by ring
    have hA_rew : A n = ∫ u in Ioi (0 : ℝ), ∫ ξ : ℝ,
        Complex.exp (-((ε n : ℝ) : ℂ) * (u : ℂ)) * (u : ℂ) ^ (α - 1) *
          ((Complex.exp (-Complex.I * ((u * ξ : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((u * ξ : ℝ) : ℂ))) * (b₁ ξ : ℂ)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
      have hdiff : bumpHat b₁ u - bumpHat b₁ (-u) =
          ∫ ξ : ℝ, (Complex.exp (-Complex.I * ((u * ξ : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((u * ξ : ℝ) : ℂ))) * (b₁ ξ : ℂ) := by
        unfold bumpHat
        have hi1 : Integrable (fun ξ : ℝ =>
            Complex.exp (-Complex.I * ((u * ξ : ℝ) : ℂ)) * (b₁ ξ : ℂ)) volume := by
          refine hb₁_int.norm.mono' ?_ ?_
          · exact (((continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.mul continuous_id))).cexp).mul
              (Complex.continuous_ofReal.comp b₁.continuous)).aestronglyMeasurable
          · filter_upwards with ξ
            rw [norm_mul]
            have : -Complex.I * ((u * ξ : ℝ) : ℂ) = ((-(u * ξ) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I, one_mul]
        have hi2 : Integrable (fun ξ : ℝ =>
            Complex.exp (-Complex.I * ((-u * ξ : ℝ) : ℂ)) * (b₁ ξ : ℂ)) volume := by
          refine hb₁_int.norm.mono' ?_ ?_
          · exact (((continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.mul continuous_id))).cexp).mul
              (Complex.continuous_ofReal.comp b₁.continuous)).aestronglyMeasurable
          · filter_upwards with ξ
            rw [norm_mul]
            have : -Complex.I * ((-u * ξ : ℝ) : ℂ) = ((u * ξ : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I, one_mul]
        rw [← MeasureTheory.integral_sub hi1 hi2]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only
        have hneg_exp : -Complex.I * ((-u * ξ : ℝ) : ℂ) = Complex.I * ((u * ξ : ℝ) : ℂ) := by
          push_cast; ring
        rw [hneg_exp]; ring
      rw [hdiff, ← mul_assoc, ← MeasureTheory.integral_const_mul]
    rw [hA_rew, MeasureTheory.integral_integral_swap hprod_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hsplit_u : (∫ u in Ioi (0 : ℝ),
        Complex.exp (-((ε n : ℝ) : ℂ) * (u : ℂ)) * (u : ℂ) ^ (α - 1) *
          ((Complex.exp (-Complex.I * ((u * ξ : ℝ) : ℂ)) -
            Complex.exp (Complex.I * ((u * ξ : ℝ) : ℂ))) * (b₁ ξ : ℂ))) =
        ((∫ u in Ioi (0 : ℝ),
            Complex.exp (-(((ε n : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) * (u : ℂ)) * (u : ℂ) ^ (α - 1)) -
          (∫ u in Ioi (0 : ℝ),
            Complex.exp (-(((ε n : ℝ) : ℂ) - Complex.I * (ξ : ℂ)) * (u : ℂ)) * (u : ℂ) ^ (α - 1))) *
          (b₁ ξ : ℂ) := by
      have hint_w : ∀ w : ℂ, 0 < w.re →
          IntegrableOn
            (fun u : ℝ => Complex.exp (-w * (u : ℂ)) * (u : ℂ) ^ (α - 1)) (Ioi 0) volume := by
        intro w hw
        have hc : ContinuousOn
            (fun u : ℝ => Complex.exp (-w * (u : ℂ)) * (u : ℂ) ^ (α - 1)) (Ioi 0) :=
          ((continuous_const.mul Complex.continuous_ofReal).cexp.continuousOn).mul
            (Complex.continuous_ofReal.continuousOn.cpow continuousOn_const
              (fun u hu => Complex.ofReal_mem_slitPlane.mpr hu))
        refine (integrableOn_exp_neg_mul_rpow hw hα_pos).mono'
          (hc.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 < u := hu
        rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
        simp [mul_re]
      have hw1 : 0 < (((ε n : ℝ) : ℂ) + Complex.I * (ξ : ℂ)).re := by simp [hε_pos n]
      have hw2 : 0 < (((ε n : ℝ) : ℂ) - Complex.I * (ξ : ℂ)).re := by simp [hε_pos n]
      rw [← MeasureTheory.integral_sub (hint_w _ hw1) (hint_w _ hw2),
        ← MeasureTheory.integral_mul_const]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
      have he1 : -(((ε n : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) * (u : ℂ) =
          -((ε n : ℝ) : ℂ) * (u : ℂ) + -Complex.I * ((u * ξ : ℝ) : ℂ) := by push_cast; ring
      have he2 : -(((ε n : ℝ) : ℂ) - Complex.I * (ξ : ℂ)) * (u : ℂ) =
          -((ε n : ℝ) : ℂ) * (u : ℂ) + Complex.I * ((u * ξ : ℝ) : ℂ) := by push_cast; ring
      rw [he1, he2, Complex.exp_add, Complex.exp_add]
      ring
    rw [hsplit_u,
      laplace_rpow_eq_gamma hα_pos
        (by simp [hε_pos n] : 0 < (((ε n : ℝ) : ℂ) + Complex.I * (ξ : ℂ)).re),
      laplace_rpow_eq_gamma hα_pos
        (by simp [hε_pos n] : 0 < (((ε n : ℝ) : ℂ) - Complex.I * (ξ : ℂ)).re)]
    ring
  -- Step 4: Pass `n → ∞` inside the `ξ`-integral
  have hA_lim2 : Tendsto A atTop
      (nhds ((-2 * Complex.I * Complex.sin ((Real.pi : ℂ) * α / 2) * Complex.Gamma α) *
        ∫ ξ : ℝ, (ξ : ℂ) ^ (-α) * (b₁ ξ : ℂ))) := by
    have hA_fun : A = fun n => ∫ ξ : ℝ,
        ((((ε n : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) ^ (-α) -
          (((ε n : ℝ) : ℂ) - Complex.I * (ξ : ℂ)) ^ (-α)) * Complex.Gamma α * (b₁ ξ : ℂ) :=
      funext hA_eq
    rw [hA_fun, ← MeasureTheory.integral_const_mul]
    set M : ℝ := 2 * (1 / 2 : ℝ) ^ (-α.re) * Real.exp (|α.im| * Real.pi) * ‖Complex.Gamma α‖
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun ξ => M * ‖(b₁ ξ : ℂ)‖) ?_ (hb₁_int.norm.const_mul M) ?_ ?_
    · intro n
      have hc1 : Continuous (fun ξ : ℝ => (((ε n : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) ^ (-α)) := by
        refine (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).cpow
          continuous_const (fun ξ => ?_)
        exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hε_pos n]))
      have hc2 : Continuous (fun ξ : ℝ => (((ε n : ℝ) : ℂ) - Complex.I * (ξ : ℂ)) ^ (-α)) := by
        refine (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).cpow
          continuous_const (fun ξ => ?_)
        exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hε_pos n]))
      exact (((hc1.sub hc2).mul continuous_const).mul
        (Complex.continuous_ofReal.comp b₁.continuous)).aestronglyMeasurable
    · intro n
      filter_upwards with ξ
      by_cases hξ : b₁ ξ = 0
      · simp [hξ]
      · have hIcc := hsupp_Icc ξ hξ
        have hbd_z : ∀ w : ℂ, (1 / 2 : ℝ) ≤ |w.im| →
            ‖w ^ (-α)‖ ≤ (1 / 2 : ℝ) ^ (-α.re) * Real.exp (|α.im| * Real.pi) := by
          intro w hw
          have hwn : (1 / 2 : ℝ) ≤ ‖w‖ := le_trans hw (Complex.abs_im_le_norm w)
          have hw0 : w ≠ 0 := by
            intro h; rw [h, norm_zero] at hwn; linarith
          rw [Complex.norm_cpow_of_ne_zero hw0]
          have h1 : ‖w‖ ^ (-α).re ≤ (1 / 2 : ℝ) ^ (-α.re) := by
            simp only [neg_re]
            exact Real.rpow_le_rpow_of_nonpos (by norm_num) hwn (by linarith)
          have h2 : (Real.exp (Complex.arg w * (-α).im))⁻¹ ≤ Real.exp (|α.im| * Real.pi) := by
            rw [← Real.exp_neg]
            refine Real.exp_le_exp.mpr ?_
            have harg := Complex.abs_arg_le_pi w
            have hmul : |-(Complex.arg w * (-α).im)| ≤ |α.im| * Real.pi := by
              rw [abs_neg, abs_mul, neg_im, abs_neg, mul_comm]
              exact mul_le_mul_of_nonneg_left harg (abs_nonneg _)
            exact le_trans (le_abs_self _) hmul
          rw [div_eq_mul_inv]
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
        have h1 := hbd_z (((ε n : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) (by
          simp [abs_of_pos (by linarith [hIcc.1] : 0 < ξ)]; linarith [hIcc.1])
        have h2 := hbd_z (((ε n : ℝ) : ℂ) - Complex.I * (ξ : ℂ)) (by
          simp [abs_of_pos (by linarith [hIcc.1] : 0 < ξ)]; linarith [hIcc.1])
        rw [norm_mul, norm_mul]
        have hsub : ‖(((ε n : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) ^ (-α) -
            (((ε n : ℝ) : ℂ) - Complex.I * (ξ : ℂ)) ^ (-α)‖ ≤
            2 * (1 / 2 : ℝ) ^ (-α.re) * Real.exp (|α.im| * Real.pi) := by
          calc ‖(((ε n : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) ^ (-α) -
                (((ε n : ℝ) : ℂ) - Complex.I * (ξ : ℂ)) ^ (-α)‖
              ≤ ‖(((ε n : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) ^ (-α)‖ +
                ‖(((ε n : ℝ) : ℂ) - Complex.I * (ξ : ℂ)) ^ (-α)‖ := norm_sub_le _ _
            _ ≤ (1 / 2 : ℝ) ^ (-α.re) * Real.exp (|α.im| * Real.pi) +
                (1 / 2 : ℝ) ^ (-α.re) * Real.exp (|α.im| * Real.pi) := add_le_add h1 h2
            _ = 2 * (1 / 2 : ℝ) ^ (-α.re) * Real.exp (|α.im| * Real.pi) := by ring
        calc ‖(((ε n : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) ^ (-α) -
              (((ε n : ℝ) : ℂ) - Complex.I * (ξ : ℂ)) ^ (-α)‖ *
              ‖Complex.Gamma α‖ * ‖(b₁ ξ : ℂ)‖
            ≤ (2 * (1 / 2 : ℝ) ^ (-α.re) * Real.exp (|α.im| * Real.pi)) *
              ‖Complex.Gamma α‖ * ‖(b₁ ξ : ℂ)‖ := by gcongr
          _ = M * ‖(b₁ ξ : ℂ)‖ := rfl
    · filter_upwards with ξ
      by_cases hξ : b₁ ξ = 0
      · simp [hξ]
      · have hIcc := hsupp_Icc ξ hξ
        have hξ_pos : 0 < ξ := by linarith [hIcc.1]
        have ht1' : Tendsto (fun n => (((ε n : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) ^ (-α)) atTop
            (nhds ((Complex.I * (ξ : ℂ)) ^ (-α))) := by
          have hslit : Complex.I * (ξ : ℂ) ∈ Complex.slitPlane :=
            Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hξ_pos.ne']))
          have harg : Tendsto (fun n => ((ε n : ℝ) : ℂ) + Complex.I * (ξ : ℂ)) atTop
              (nhds (Complex.I * (ξ : ℂ))) := by
            simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hε_lim).add
              tendsto_const_nhds
          exact (((hasDerivAt_id _).cpow_const hslit).continuousAt).tendsto.comp harg
        have ht2' : Tendsto (fun n => (((ε n : ℝ) : ℂ) - Complex.I * (ξ : ℂ)) ^ (-α)) atTop
            (nhds ((-Complex.I * (ξ : ℂ)) ^ (-α))) := by
          have hslit : -Complex.I * (ξ : ℂ) ∈ Complex.slitPlane :=
            Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hξ_pos.ne']))
          have harg : Tendsto (fun n => ((ε n : ℝ) : ℂ) - Complex.I * (ξ : ℂ)) atTop
              (nhds (-Complex.I * (ξ : ℂ))) := by
            have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hε_lim).sub
              (tendsto_const_nhds (x := Complex.I * (ξ : ℂ)))
            simpa [sub_eq_add_neg, neg_mul] using h
          exact (((hasDerivAt_id _).cpow_const hslit).continuousAt).tendsto.comp harg
        have hlim := ((ht1'.sub ht2').mul_const (Complex.Gamma α)).mul_const (b₁ ξ : ℂ)
        rw [cpow_I_sub_neg_I α hξ_pos] at hlim
        have hrew :
            (-2 * Complex.I * Complex.sin ((Real.pi : ℂ) * α / 2) * (ξ : ℂ) ^ (-α) *
                Complex.Gamma α) * (b₁ ξ : ℂ) =
              (-2 * Complex.I * Complex.sin ((Real.pi : ℂ) * α / 2) * Complex.Gamma α) *
                ((ξ : ℂ) ^ (-α) * (b₁ ξ : ℂ)) := by ring
        rwa [hrew] at hlim
  have hformula : ∫ u : ℝ, f u =
      (-2 * Complex.I * Complex.sin ((Real.pi : ℂ) * α / 2) * Complex.Gamma α) *
        ∫ ξ : ℝ, (ξ : ℂ) ^ (-α) * (b₁ ξ : ℂ) := by
    rw [hsplit]
    exact tendsto_nhds_unique hA_lim1 hA_lim2
  rw [hformula]
  -- Step 5: Show every factor is nonzero
  have hsin : Complex.sin ((Real.pi : ℂ) * α / 2) ≠ 0 := by
    intro h
    rw [Complex.sin_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hk2 : (k : ℂ) = α / 2 := by
      have : (k : ℂ) * (Real.pi : ℂ) = (α / 2) * (Real.pi : ℂ) := by
        rw [← hk]; ring
      exact mul_right_cancel₀ hpi this
    have hkre : (k : ℝ) = 1 - t := by
      have hre := congr_arg Complex.re hk2
      simp only [Complex.intCast_re, Complex.div_ofNat_re, hα_re] at hre
      linarith
    have hk0 : (0 : ℤ) < k := by
      have : (0 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this
    have hk1 : k < 1 := by
      have : (k : ℝ) < (1 : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hgam : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hα_pos
  have hint_ne : ∫ ξ : ℝ, (ξ : ℂ) ^ (-α) * (b₁ ξ : ℂ) ≠ 0 := by
    intro hzero
    have hmul0 : u₀ * ∫ ξ : ℝ, (ξ : ℂ) ^ (-α) * (b₁ ξ : ℂ) = 0 := by rw [hzero, mul_zero]
    rw [← MeasureTheory.integral_const_mul] at hmul0
    have hint_c : Integrable (fun ξ : ℝ => u₀ * ((ξ : ℂ) ^ (-α) * (b₁ ξ : ℂ))) volume := by
      have hc : Continuous (fun ξ : ℝ => u₀ * ((ξ : ℂ) ^ (-α) * (b₁ ξ : ℂ))) := by
        refine continuous_iff_continuousAt.mpr fun ξ => ?_
        by_cases hξ : ξ ∈ Metric.ball (3 / 4 : ℝ) r
        · have hξ_pos : 0 < ξ := by
            rw [Metric.mem_ball, Real.dist_eq] at hξ
            have := lt_of_lt_of_le hξ hr_le
            rw [abs_lt] at this; linarith
          have hcp : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (-α)) ξ :=
            (((hasDerivAt_id (ξ : ℂ)).cpow_const
              (Complex.ofReal_mem_slitPlane.mpr hξ_pos)).continuousAt).comp
              Complex.continuous_ofReal.continuousAt
          exact continuousAt_const.mul
            (hcp.mul (Complex.continuous_ofReal.comp b₁.continuous).continuousAt)
        · -- Wait: `b₁` vanishes on `(ball (3/4) r)ᶜ`, use open set `(Icc (1/2) 1)ᶜ` or `tsupport`!
          have hopen : IsOpen (tsupport (b₁ : ℝ → ℝ))ᶜ := (isClosed_tsupport _).isOpen_compl
          by_cases ht : ξ ∈ tsupport (b₁ : ℝ → ℝ)
          · rw [b₁.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at ht
            have hξ_pos : 0 < ξ := by
              have := le_trans ht hr_le
              rw [abs_le] at this; linarith
            have hcp : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (-α)) ξ :=
              (((hasDerivAt_id (ξ : ℂ)).cpow_const
                (Complex.ofReal_mem_slitPlane.mpr hξ_pos)).continuousAt).comp
                Complex.continuous_ofReal.continuousAt
            exact continuousAt_const.mul
              (hcp.mul (Complex.continuous_ofReal.comp b₁.continuous).continuousAt)
          · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
            filter_upwards [hopen.mem_nhds ht] with x hx
            have hbx : b₁ x = 0 := image_eq_zero_of_notMem_tsupport hx
            simp [hbx]
      have hcs : HasCompactSupport (fun ξ : ℝ => u₀ * ((ξ : ℂ) ^ (-α) * (b₁ ξ : ℂ))) :=
        (b₁.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left.mul_left
      exact hc.integrable_of_hasCompactSupport hcs
    have hre_zero : ∫ ξ : ℝ, (u₀ * ((ξ : ℂ) ^ (-α) * (b₁ ξ : ℂ))).re = 0 := by
      have h := integral_re hint_c
      change (∫ ξ : ℝ, (u₀ * ((ξ : ℂ) ^ (-α) * (b₁ ξ : ℂ))).re) =
        (∫ ξ : ℝ, u₀ * ((ξ : ℂ) ^ (-α) * (b₁ ξ : ℂ))).re at h
      rw [h, hmul0, Complex.zero_re]
    have hnonneg : ∀ ξ : ℝ, 0 ≤ (u₀ * ((ξ : ℂ) ^ (-α) * (b₁ ξ : ℂ))).re := by
      intro ξ
      have hrew : (u₀ * ((ξ : ℂ) ^ (-α) * (b₁ ξ : ℂ))).re =
          (u₀ * (ξ : ℂ) ^ (-α)).re * b₁ ξ := by
        rw [← mul_assoc]; simp [mul_re]
      rw [hrew]
      by_cases hξ : ξ ∈ Metric.ball (3 / 4 : ℝ) r
      · exact mul_nonneg (hball ξ hξ).le b₁.nonneg
      · have h0 : b₁ ξ = 0 := by
          by_contra hne
          have : ξ ∈ Function.support b₁ := hne
          rw [b₁.support_eq] at this
          exact hξ this
        simp [h0]
    have hpos : 0 < ∫ ξ : ℝ, (u₀ * ((ξ : ℂ) ^ (-α) * (b₁ ξ : ℂ))).re := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg hnonneg hint_c.re]
      have hsub : Metric.ball (3 / 4 : ℝ) r ⊆
          Function.support (fun ξ : ℝ => (u₀ * ((ξ : ℂ) ^ (-α) * (b₁ ξ : ℂ))).re) := by
        intro ξ hξ
        simp only [Function.mem_support]
        have hrew : (u₀ * ((ξ : ℂ) ^ (-α) * (b₁ ξ : ℂ))).re =
            (u₀ * (ξ : ℂ) ^ (-α)).re * b₁ ξ := by
          rw [← mul_assoc]; simp [mul_re]
        rw [hrew]
        exact (mul_pos (hball ξ hξ) (b₁.pos_of_mem_ball hξ)).ne'
      exact lt_of_lt_of_le
        (Metric.isOpen_ball.measure_pos volume ⟨3 / 4, Metric.mem_ball_self hr_pos⟩)
        (measure_mono hsub)
    linarith
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hsin) hgam)
    hint_ne

lemma cpow_div_ofReal_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    ((a / b : ℝ) : ℂ) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ (-z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos ha hb).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'),
    ← Complex.ofReal_log (div_pos ha hb).le,
    ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le,
    Real.log_div ha.ne' hb.ne', ← Complex.exp_add]
  congr 1; push_cast; ring

lemma integrableOn_exp_neg_sub_div_rpow {a : ℝ} (p : ℝ) (ha : 0 < a) :
    IntegrableOn (fun τ : ℝ => Real.exp (-τ - a / τ) * τ ^ p) (Ioi 0) volume := by
  have hcont : ContinuousOn (fun τ : ℝ => Real.exp (-τ - a / τ) * τ ^ p) (Ioi 0) :=
    ((continuousOn_id.neg.sub (continuousOn_const.div continuousOn_id
      (fun τ hτ => ne_of_gt hτ))).rexp).mul
      (continuousOn_id.rpow_const (fun τ hτ => Or.inl (ne_of_gt hτ)))
  have hmeas : AEStronglyMeasurable (fun τ : ℝ => Real.exp (-τ - a / τ) * τ ^ p)
      (volume.restrict (Ioi 0)) := hcont.aestronglyMeasurable measurableSet_Ioi
  have h1 : IntegrableOn (fun τ : ℝ => Real.exp (-τ - a / τ) * τ ^ p) (Ioc 0 1) volume := by
    obtain ⟨N, hN⟩ := exists_nat_ge (-p)
    set M : ℝ := (N.factorial : ℝ) / a ^ N
    have hM : 0 ≤ M := by positivity
    refine (integrableOn_const (C := M) (s := Ioc (0 : ℝ) 1) (by simp)).mono'
      ((hcont.mono (fun τ (hτ : τ ∈ Ioc 0 1) => hτ.1)).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hτ0 : 0 < τ := hτ.1
    have hτ1 : τ ≤ 1 := hτ.2
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp_fac : (a / τ) ^ N / (N.factorial : ℝ) ≤ Real.exp (a / τ) :=
      Real.pow_div_factorial_le_exp (a / τ) (by positivity) N
    have hfac_pos : (0 : ℝ) < (a / τ) ^ N / (N.factorial : ℝ) := by positivity
    have hinv : Real.exp (-(a / τ)) ≤ M * τ ^ N := by
      rw [Real.exp_neg]
      calc (Real.exp (a / τ))⁻¹ ≤ ((a / τ) ^ N / (N.factorial : ℝ))⁻¹ :=
            inv_anti₀ hfac_pos hexp_fac
        _ = M * τ ^ N := by
            simp only [M, div_pow, inv_div]
            have haN : a ^ N ≠ 0 := pow_ne_zero N ha.ne'
            have hτN : τ ^ N ≠ 0 := pow_ne_zero N hτ0.ne'
            field_simp [haN, hτN]
    have hpow_le : τ ^ (p + (N : ℝ)) ≤ 1 :=
      Real.rpow_le_one hτ0.le hτ1 (by linarith)
    have hexp1 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsplit : Real.exp (-τ - a / τ) = Real.exp (-τ) * Real.exp (-(a / τ)) := by
      rw [sub_eq_add_neg, Real.exp_add]
    rw [hsplit]
    calc Real.exp (-τ) * Real.exp (-(a / τ)) * τ ^ p
        ≤ 1 * (M * τ ^ N) * τ ^ p := by gcongr
      _ = M * (τ ^ (N : ℝ) * τ ^ p) := by rw [one_mul, Real.rpow_natCast]; ring
      _ = M * τ ^ (p + (N : ℝ)) := by rw [← Real.rpow_add hτ0, add_comm]
      _ ≤ M * 1 := by gcongr
      _ = M := mul_one M
  have h2 : IntegrableOn (fun τ : ℝ => Real.exp (-τ - a / τ) * τ ^ p) (Ioi 1) volume := by
    set q : ℝ := max p 0 + 1
    have hq : 0 < q := by simp only [q]; linarith [le_max_right p 0]
    have hdom := (integrableOn_exp_neg_mul_rpow zero_lt_one hq).mono_set
      (fun τ (hτ : 1 < τ) => lt_trans zero_lt_one hτ)
    refine hdom.mono'
      ((hcont.mono (fun τ (hτ : 1 < τ) => lt_trans zero_lt_one hτ)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ1 : 1 ≤ τ := le_of_lt hτ
    have hτ0 : 0 < τ := lt_trans zero_lt_one hτ
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp : Real.exp (-τ - a / τ) ≤ Real.exp (-1 * τ) := by
      refine Real.exp_le_exp.mpr ?_
      have : 0 ≤ a / τ := by positivity
      linarith
    have hpow : τ ^ p ≤ τ ^ (q - 1) := by
      refine Real.rpow_le_rpow_of_exponent_le hτ1 ?_
      simp only [q]; linarith [le_max_left p 0]
    exact mul_le_mul hexp hpow (by positivity) (by positivity)
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext τ; simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hτ; by_cases h : τ ≤ 1
      · exact Or.inl ⟨hτ, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hτ, _⟩ | hτ); exact hτ; exact lt_trans zero_lt_one hτ
  rw [hunion]; exact h1.union h2

/-- Schwinger kernel `K_β(r) = ∫_{τ > 0} exp(-τ - r/(4τ)) τ^(β - 2) dτ`. -/
noncomputable def schwingerK (β : ℂ) (r : ℝ) : ℂ :=
  ∫ τ in Ioi (0 : ℝ), (Real.exp (-τ - r / (4 * τ)) : ℂ) * (τ : ℂ) ^ (β - 2)

lemma schwingerK_eq_scaled (β : ℂ) {r : ℝ} (hr : 0 < r) :
    schwingerK β r = ((r / 4 : ℝ) : ℂ) ^ (β - 1) *
      ∫ v in Ioi (0 : ℝ), (Real.exp (-r / (4 * v)) : ℂ) *
        ((Real.exp (-v) : ℂ) * (v : ℂ) ^ ((1 - β) - 1)) := by
  unfold schwingerK
  set g : ℝ → ℝ := fun v => r / (4 * v)
  have hg_img : g '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext τ; simp only [mem_image, mem_Ioi, g]
    constructor
    · rintro ⟨v, hv, rfl⟩; positivity
    · intro hτ; refine ⟨r / (4 * τ), by positivity, ?_⟩
      field_simp [hr.ne', hτ.ne']
  have hg_inj : InjOn g (Ioi (0 : ℝ)) := by
    intro v₁ hv₁ v₂ hv₂ h
    have hv1 : 0 < v₁ := hv₁
    have hv2 : 0 < v₂ := hv₂
    simp only [g] at h
    have hmul := congr_arg (fun x => x * (4 * v₁) * (4 * v₂)) h
    field_simp [hv1.ne', hv2.ne'] at hmul
    exact hmul.symm
  have hg_deriv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt g (-(r / (4 * v ^ 2))) (Ioi 0) v := by
    intro v hv
    have hv0 : 0 < v := hv
    have h1 : HasDerivAt (fun x : ℝ => 4 * x) 4 v := by
      simpa using (hasDerivAt_id v).const_mul (4 : ℝ)
    have h2 := (hasDerivAt_const v r).div h1 (by positivity : 4 * v ≠ 0)
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    field_simp [hv0.ne']
    ring
  nth_rw 1 [← hg_img]
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg_deriv hg_inj,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
  have hv0 : 0 < v := hv
  have habs : |-(r / (4 * v ^ 2))| = r / (4 * v ^ 2) := by
    rw [abs_neg, abs_of_pos (by positivity)]
  rw [habs, Complex.real_smul]
  have hgv : r / (4 * g v) = v := by
    simp only [g]; field_simp [hr.ne', hv0.ne']
  have hgv2 : g v = (r / 4) / v := by simp only [g]; ring
  rw [hgv, hgv2, cpow_div_ofReal_pos (by positivity : 0 < r / 4) hv0 (β - 2)]
  have hexp : Real.exp (-(r / 4 / v) - v) = Real.exp (-r / (4 * v)) * Real.exp (-v) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, Complex.ofReal_mul]
  have hr4 : ((r / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hvc : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv0.ne'
  have hr_pow : ((r / 4 : ℝ) : ℂ) * ((r / 4 : ℝ) : ℂ) ^ (β - 2) = ((r / 4 : ℝ) : ℂ) ^ (β - 1) := by
    calc ((r / 4 : ℝ) : ℂ) * ((r / 4 : ℝ) : ℂ) ^ (β - 2)
        = ((r / 4 : ℝ) : ℂ) ^ (1 : ℂ) * ((r / 4 : ℝ) : ℂ) ^ (β - 2) := by rw [Complex.cpow_one]
      _ = ((r / 4 : ℝ) : ℂ) ^ (1 + (β - 2)) := (Complex.cpow_add _ _ hr4).symm
      _ = ((r / 4 : ℝ) : ℂ) ^ (β - 1) := by congr 1; ring
  have hv_pow : ((v ^ 2 : ℝ) : ℂ)⁻¹ * (v : ℂ) ^ (-(β - 2)) = (v : ℂ) ^ ((1 - β) - 1) := by
    have hinv2 : ((v ^ 2 : ℝ) : ℂ)⁻¹ = (v : ℂ) ^ (-2 : ℂ) := by
      have : (-2 : ℂ) = ((-2 : ℤ) : ℂ) := by norm_num
      rw [this, Complex.cpow_intCast, zpow_neg, zpow_ofNat]
      push_cast; rfl
    rw [hinv2, ← Complex.cpow_add _ _ hvc]
    congr 1; ring
  have hcoef : ((r / (4 * v ^ 2) : ℝ) : ℂ) = ((r / 4 : ℝ) : ℂ) * ((v ^ 2 : ℝ) : ℂ)⁻¹ := by
    push_cast; ring
  rw [hcoef]
  calc ((r / 4 : ℝ) : ℂ) * ((v ^ 2 : ℝ) : ℂ)⁻¹ *
        ((Real.exp (-r / (4 * v)) : ℂ) * (Real.exp (-v) : ℂ) *
          (((r / 4 : ℝ) : ℂ) ^ (β - 2) * (v : ℂ) ^ (-(β - 2))))
      = (((r / 4 : ℝ) : ℂ) * ((r / 4 : ℝ) : ℂ) ^ (β - 2)) *
        ((Real.exp (-r / (4 * v)) : ℂ) *
          ((Real.exp (-v) : ℂ) * (((v ^ 2 : ℝ) : ℂ)⁻¹ * (v : ℂ) ^ (-(β - 2))))) := by ring
    _ = ((r / 4 : ℝ) : ℂ) ^ (β - 1) *
        ((Real.exp (-r / (4 * v)) : ℂ) * ((Real.exp (-v) : ℂ) * (v : ℂ) ^ ((1 - β) - 1))) := by
        rw [hr_pow, hv_pow]

lemma exists_schwingerK_ne_zero {β : ℂ} (hβ : β.re < 1) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 / 36 ∧ schwingerK β r₀ ≠ 0 := by
  have h1β : 0 < (1 - β).re := by simp; linarith
  set rseq : ℕ → ℝ := fun n => ((n : ℝ) + 100)⁻¹
  have hr_pos : ∀ n, 0 < rseq n := fun n => by positivity
  have hr_lt : ∀ n, rseq n < 1 / 36 := by
    intro n
    simp only [rseq]
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr_lim : Tendsto rseq atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have hlim : Tendsto (fun n => ∫ v in Ioi (0 : ℝ), (Real.exp (-rseq n / (4 * v)) : ℂ) *
      ((Real.exp (-v) : ℂ) * (v : ℂ) ^ ((1 - β) - 1))) atTop (nhds (Complex.Gamma (1 - β))) := by
    rw [Complex.Gamma_eq_integral h1β]
    unfold Complex.GammaIntegral
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun v => Real.exp (-1 * v) * v ^ ((1 - β).re - 1)) ?_
      (integrableOn_exp_neg_mul_rpow zero_lt_one h1β) ?_ ?_
    · intro n
      have hc : ContinuousOn (fun v : ℝ => (Real.exp (-rseq n / (4 * v)) : ℂ) *
          ((Real.exp (-v) : ℂ) * (v : ℂ) ^ ((1 - β) - 1))) (Ioi 0) :=
        ((Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_const.div (continuousOn_const.mul continuousOn_id)
            (fun v hv => by
              have hv0 : 0 < v := hv
              change 4 * v ≠ 0
              positivity)).rexp)).mul
          ((Complex.continuous_ofReal.comp (continuous_neg.rexp)).continuousOn.mul
            (Complex.continuous_ofReal.continuousOn.cpow continuousOn_const
              (fun v hv => Complex.ofReal_mem_slitPlane.mpr hv))))
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 < v := hv
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_cpow_eq_rpow_re_of_pos hv0]
      have hexp : Real.exp (-rseq n / (4 * v)) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have := hr_pos n
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have hre : ((1 - β) - 1).re = (1 - β).re - 1 := by simp
      rw [hre, neg_one_mul]
      calc Real.exp (-rseq n / (4 * v)) * (Real.exp (-v) * v ^ ((1 - β).re - 1))
          ≤ 1 * (Real.exp (-v) * v ^ ((1 - β).re - 1)) := by gcongr
        _ = Real.exp (-v) * v ^ ((1 - β).re - 1) := one_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hexp : Tendsto (fun n => (Real.exp (-rseq n / (4 * v)) : ℂ)) atTop (nhds 1) := by
        have h0 : Tendsto (fun n => -rseq n / (4 * v)) atTop (nhds 0) := by
          simpa using (hr_lim.neg).div_const (4 * v)
        have hr1 : Tendsto (fun n => Real.exp (-rseq n / (4 * v))) atTop (nhds 1) := by
          simpa [Real.exp_zero, Function.comp_def] using
            Real.continuous_exp.continuousAt.tendsto.comp h0
        simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr1
      simpa [one_mul] using hexp.mul_const _
  have hgam_ne : Complex.Gamma (1 - β) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h1β
  have hev : ∀ᶠ n in atTop, ∫ v in Ioi (0 : ℝ), (Real.exp (-rseq n / (4 * v)) : ℂ) *
      ((Real.exp (-v) : ℂ) * (v : ℂ) ^ ((1 - β) - 1)) ≠ 0 :=
    hlim.eventually (isOpen_ne.mem_nhds hgam_ne)
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨rseq n, hr_pos n, hr_lt n, ?_⟩
  rw [schwingerK_eq_scaled β (hr_pos n)]
  have hpow_ne : ((rseq n / 4 : ℝ) : ℂ) ^ (β - 1) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by have := hr_pos n; positivity))]
    exact Complex.exp_ne_zero _
  exact mul_ne_zero hpow_ne hn

lemma continuousOn_schwingerK (β : ℂ) : ContinuousOn (schwingerK β) (Ioi 0) := by
  intro r₀ hr₀
  have hr₀_pos : 0 < r₀ := hr₀
  refine ContinuousAt.continuousWithinAt ?_
  unfold schwingerK
  have hmem : Ioi (r₀ / 2) ∈ nhds r₀ := isOpen_Ioi.mem_nhds (show r₀ / 2 < r₀ by linarith)
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun τ : ℝ => Real.exp (-τ - (r₀ / 8) / τ) * τ ^ (β.re - 2)) ?_ ?_
    (integrableOn_exp_neg_sub_div_rpow (β.re - 2) (by positivity)) ?_
  · refine Filter.Eventually.of_forall fun r => ?_
    have hc : ContinuousOn (fun τ : ℝ => (Real.exp (-τ - r / (4 * τ)) : ℂ) * (τ : ℂ) ^ (β - 2))
        (Ioi 0) :=
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_id.neg.sub (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          (fun τ hτ => by
            have hτ0 : 0 < τ := hτ
            change 4 * τ ≠ 0
            positivity))).rexp)).mul
        (Complex.continuous_ofReal.continuousOn.cpow continuousOn_const
          (fun τ hτ => Complex.ofReal_mem_slitPlane.mpr hτ))
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [hmem] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ0 : 0 < τ := hτ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos hτ0]
    have hre : (β - 2).re = β.re - 2 := by simp
    rw [hre]
    have hexp : Real.exp (-τ - r / (4 * τ)) ≤ Real.exp (-τ - (r₀ / 8) / τ) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv : (r₀ / 8) / τ ≤ r / (4 * τ) := by
        have h1 : (r₀ / 8) / τ = (r₀ / 2) / (4 * τ) := by ring
        rw [h1]
        exact div_le_div_of_nonneg_right (le_of_lt hr) (by positivity)
      linarith
    exact mul_le_mul_of_nonneg_right hexp (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ0 : 0 < τ := hτ
    exact (Complex.continuous_ofReal.comp
      ((continuous_const.sub (continuous_id.div_const (4 * τ))).rexp)).continuousAt.mul
      continuousAt_const

lemma schwinger_identity {β : ℂ} (hβ : 0 < β.re) {c : ℝ} (b₂ : ContDiffBump c)
    (hc : 0 < c - b₂.rOut) :
    Complex.Gamma β *
      (∫ x₂ : ℝ, ∫ x₃ : ℝ, ((1 + x₂ ^ 2 + x₃ ^ 2 : ℝ) : ℂ) ^ (-β) *
        (bumpHat b₂ x₂ * bumpHat b₂ x₃)) =
    (Real.pi : ℂ) *
      ∫ ξ₂ : ℝ, ∫ ξ₃ : ℝ, schwingerK β (ξ₂ ^ 2 + ξ₃ ^ 2) * ((b₂ ξ₂ * b₂ ξ₃ : ℝ) : ℂ) := by
  have hb₂_int : Integrable (fun ξ : ℝ => (b₂ ξ : ℂ)) volume :=
    (Complex.continuous_ofReal.comp b₂.continuous).integrable_of_hasCompactSupport
      (b₂.hasCompactSupport.comp_left Complex.ofReal_zero)
  obtain ⟨Cb, hCb, hbd_b⟩ := bumpHat_decay b₂
  have hhat_int : Integrable (bumpHat b₂) volume := by
    refine (integrable_inv_one_add_sq.const_mul Cb).mono'
      (continuous_bumpHat b₂).aestronglyMeasurable ?_
    filter_upwards with x
    simpa [div_eq_mul_inv] using hbd_b x
  -- Step 1: 1D Gaussian transform of `bumpHat b₂`
  have hgauss : ∀ τ : ℝ, 0 < τ →
      ∫ x : ℝ, Complex.exp (-(τ : ℂ) * (x : ℂ) ^ 2) * bumpHat b₂ x =
        ((Real.pi : ℂ) / (τ : ℂ)) ^ (1 / 2 : ℂ) *
          ∫ ξ : ℝ, (Real.exp (-ξ ^ 2 / (4 * τ)) : ℂ) * (b₂ ξ : ℂ) := by
    intro τ hτ
    have hprod_int : Integrable (Function.uncurry fun x ξ : ℝ =>
        Complex.exp (-(τ : ℂ) * (x : ℂ) ^ 2) *
          (Complex.exp (-Complex.I * ((x * ξ : ℝ) : ℂ)) * (b₂ ξ : ℂ)))
        (volume.prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (-τ * p.1 ^ 2) * ‖(b₂ p.2 : ℂ)‖)
          (volume.prod volume) :=
        (integrable_exp_neg_mul_sq hτ).mul_prod hb₂_int.norm
      have hc2 : Continuous (Function.uncurry fun x ξ : ℝ =>
          Complex.exp (-(τ : ℂ) * (x : ℂ) ^ 2) *
            (Complex.exp (-Complex.I * ((x * ξ : ℝ) : ℂ)) * (b₂ ξ : ℂ))) :=
        ((continuous_const.mul ((Complex.continuous_ofReal.comp continuous_fst).pow 2)).cexp).mul
          (((continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_fst.mul continuous_snd))).cexp).mul
            ((Complex.continuous_ofReal.comp b₂.continuous).comp continuous_snd))
      refine hdom.mono' hc2.aestronglyMeasurable ?_
      filter_upwards with p
      dsimp only [Function.uncurry]
      rw [norm_mul, norm_mul, Complex.norm_exp]
      have hre : (-(τ : ℂ) * (p.1 : ℂ) ^ 2).re = -τ * p.1 ^ 2 := by
        have : -(τ : ℂ) * (p.1 : ℂ) ^ 2 = ((-τ * p.1 ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      have hosc : ‖Complex.exp (-Complex.I * ((p.1 * p.2 : ℝ) : ℂ))‖ = 1 := by
        have : -Complex.I * ((p.1 * p.2 : ℝ) : ℂ) = ((-(p.1 * p.2) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hre, hosc, one_mul]
    have hrew : ∫ x : ℝ, Complex.exp (-(τ : ℂ) * (x : ℂ) ^ 2) * bumpHat b₂ x =
        ∫ x : ℝ, ∫ ξ : ℝ, Complex.exp (-(τ : ℂ) * (x : ℂ) ^ 2) *
          (Complex.exp (-Complex.I * ((x * ξ : ℝ) : ℂ)) * (b₂ ξ : ℂ)) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      unfold bumpHat
      rw [← MeasureTheory.integral_const_mul]
    rw [hrew, MeasureTheory.integral_integral_swap hprod_int, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hfac : (∫ x : ℝ, Complex.exp (-(τ : ℂ) * (x : ℂ) ^ 2) *
        (Complex.exp (-Complex.I * ((x * ξ : ℝ) : ℂ)) * (b₂ ξ : ℂ))) =
        (∫ x : ℝ, Complex.exp (Complex.I * (-(ξ : ℂ)) * (x : ℂ)) *
          Complex.exp (-(τ : ℂ) * (x : ℂ) ^ 2)) * (b₂ ξ : ℂ) := by
      rw [← MeasureTheory.integral_mul_const]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      have he : Complex.I * (-(ξ : ℂ)) * (x : ℂ) = -Complex.I * ((x * ξ : ℝ) : ℂ) := by
        push_cast; ring
      rw [he]; ring
    rw [hfac, fourierIntegral_gaussian (b := (τ : ℂ)) (by simpa using hτ) (-(ξ : ℂ))]
    have hexp : Complex.exp (-(-(ξ : ℂ)) ^ 2 / (4 * (τ : ℂ))) =
        (Real.exp (-ξ ^ 2 / (4 * τ)) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp]; ring
  -- Step 2: Apply `laplace_rpow_eq_gamma` inside LHS and swap `τ` with `(x₂, x₃)`
  have hlhs_prod : Integrable (Function.uncurry fun (p : ℝ × ℝ) (τ : ℝ) =>
      ((Real.exp (-τ) : ℂ) * (τ : ℂ) ^ (β - 1)) *
        ((Complex.exp (-(τ : ℂ) * (p.1 : ℂ) ^ 2) * bumpHat b₂ p.1) *
          (Complex.exp (-(τ : ℂ) * (p.2 : ℂ) ^ 2) * bumpHat b₂ p.2)))
      ((volume.prod volume).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hdom : Integrable (fun q : (ℝ × ℝ) × ℝ =>
        (‖bumpHat b₂ q.1.1‖ * ‖bumpHat b₂ q.1.2‖) * (Real.exp (-1 * q.2) * q.2 ^ (β.re - 1)))
        ((volume.prod volume).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      (hhat_int.norm.mul_prod hhat_int.norm).mul_prod (integrableOn_exp_neg_mul_rpow zero_lt_one hβ)
    have hmeas : AEStronglyMeasurable (Function.uncurry fun (p : ℝ × ℝ) (τ : ℝ) =>
        ((Real.exp (-τ) : ℂ) * (τ : ℂ) ^ (β - 1)) *
          ((Complex.exp (-(τ : ℂ) * (p.1 : ℂ) ^ 2) * bumpHat b₂ p.1) *
            (Complex.exp (-(τ : ℂ) * (p.2 : ℂ) ^ 2) * bumpHat b₂ p.2)))
        ((volume.prod volume).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hc1 : ContinuousOn (fun τ : ℝ => (Real.exp (-τ) : ℂ) * (τ : ℂ) ^ (β - 1)) (Ioi 0) :=
        (Complex.continuous_ofReal.comp continuous_neg.rexp).continuousOn.mul
          (Complex.continuous_ofReal.continuousOn.cpow continuousOn_const
            (fun τ hτ => Complex.ofReal_mem_slitPlane.mpr hτ))
      have hm1 : AEStronglyMeasurable
          (fun q : (ℝ × ℝ) × ℝ => (Real.exp (-q.2) : ℂ) * (q.2 : ℂ) ^ (β - 1))
          ((volume.prod volume).prod (volume.restrict (Ioi (0 : ℝ)))) :=
        (hc1.aestronglyMeasurable measurableSet_Ioi).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      have hc2 : Continuous (fun q : (ℝ × ℝ) × ℝ =>
          (Complex.exp (-(q.2 : ℂ) * (q.1.1 : ℂ) ^ 2) * bumpHat b₂ q.1.1) *
            (Complex.exp (-(q.2 : ℂ) * (q.1.2 : ℂ) ^ 2) * bumpHat b₂ q.1.2)) :=
        (((Complex.continuous_ofReal.comp continuous_snd).neg.mul
          ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst)).pow 2)).cexp.mul
          ((continuous_bumpHat b₂).comp (continuous_fst.comp continuous_fst))).mul
        (((Complex.continuous_ofReal.comp continuous_snd).neg.mul
          ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).pow 2)).cexp.mul
          ((continuous_bumpHat b₂).comp (continuous_snd.comp continuous_fst)))
      exact hm1.mul hc2.aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    have hae : ∀ᵐ q : (ℝ × ℝ) × ℝ ∂((volume.prod volume).prod (volume.restrict (Ioi (0 : ℝ)))),
        q.2 ∈ Ioi (0 : ℝ) :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hae] with q hq
    have hτ0 : 0 < q.2 := hq
    dsimp only [Function.uncurry]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_cpow_eq_rpow_re_of_pos hτ0,
      Complex.norm_exp, Complex.norm_exp]
    have hre1 : (-(q.2 : ℂ) * (q.1.1 : ℂ) ^ 2).re = -q.2 * q.1.1 ^ 2 := by
      have : -(q.2 : ℂ) * (q.1.1 : ℂ) ^ 2 = ((-q.2 * q.1.1 ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    have hre2 : (-(q.2 : ℂ) * (q.1.2 : ℂ) ^ 2).re = -q.2 * q.1.2 ^ 2 := by
      have : -(q.2 : ℂ) * (q.1.2 : ℂ) ^ 2 = ((-q.2 * q.1.2 ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    have he1 : Real.exp (-q.2 * q.1.1 ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg q.1.1])
    have he2 : Real.exp (-q.2 * q.1.2 ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg q.1.2])
    have hreβ : (β - 1).re = β.re - 1 := by simp
    rw [hre1, hre2, hreβ, neg_one_mul]
    calc Real.exp (-q.2) * q.2 ^ (β.re - 1) *
          (Real.exp (-q.2 * q.1.1 ^ 2) * ‖bumpHat b₂ q.1.1‖ *
            (Real.exp (-q.2 * q.1.2 ^ 2) * ‖bumpHat b₂ q.1.2‖))
        ≤ Real.exp (-q.2) * q.2 ^ (β.re - 1) *
          (1 * ‖bumpHat b₂ q.1.1‖ * (1 * ‖bumpHat b₂ q.1.2‖)) := by gcongr
      _ = ‖bumpHat b₂ q.1.1‖ * ‖bumpHat b₂ q.1.2‖ * (Real.exp (-q.2) * q.2 ^ (β.re - 1)) := by ring
  -- Rewrite LHS as product integral over `(x₂, x₃)` then swap with `τ`
  have hlhs_int_p : Integrable (fun p : ℝ × ℝ =>
      ((1 + p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (-β) * (bumpHat b₂ p.1 * bumpHat b₂ p.2))
      (volume.prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ => ‖bumpHat b₂ p.1‖ * ‖bumpHat b₂ p.2‖)
        (volume.prod volume) := hhat_int.norm.mul_prod hhat_int.norm
    have hc : Continuous (fun p : ℝ × ℝ =>
        ((1 + p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (-β) * (bumpHat b₂ p.1 * bumpHat b₂ p.2)) :=
      ((Complex.continuous_ofReal.comp
        ((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2))).cpow
        continuous_const (fun p => Complex.ofReal_mem_slitPlane.mpr
          (show 0 < 1 + p.1 ^ 2 + p.2 ^ 2 by nlinarith [sq_nonneg p.1, sq_nonneg p.2]))).mul
        (((continuous_bumpHat b₂).comp continuous_fst).mul
          ((continuous_bumpHat b₂).comp continuous_snd))
    refine hdom.mono' hc.aestronglyMeasurable ?_
    filter_upwards with p
    have hpos : 0 < 1 + p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    have hpow : (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-β).re ≤ 1 := by
      simp only [neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
        (by linarith)
    calc (1 + p.1 ^ 2 + p.2 ^ 2) ^ (-β).re * (‖bumpHat b₂ p.1‖ * ‖bumpHat b₂ p.2‖)
        ≤ 1 * (‖bumpHat b₂ p.1‖ * ‖bumpHat b₂ p.2‖) := by gcongr
      _ = ‖bumpHat b₂ p.1‖ * ‖bumpHat b₂ p.2‖ := one_mul _
  have hlhs1 : Complex.Gamma β *
      (∫ x₂ : ℝ, ∫ x₃ : ℝ, ((1 + x₂ ^ 2 + x₃ ^ 2 : ℝ) : ℂ) ^ (-β) *
        (bumpHat b₂ x₂ * bumpHat b₂ x₃)) =
      ∫ τ in Ioi (0 : ℝ), ((Real.exp (-τ) : ℂ) * (τ : ℂ) ^ (β - 1)) *
        ((∫ x₂ : ℝ, Complex.exp (-(τ : ℂ) * (x₂ : ℂ) ^ 2) * bumpHat b₂ x₂) *
          (∫ x₃ : ℝ, Complex.exp (-(τ : ℂ) * (x₃ : ℂ) ^ 2) * bumpHat b₂ x₃)) := by
    rw [← MeasureTheory.integral_prod _ hlhs_int_p, ← MeasureTheory.integral_const_mul]
    have hrew : (∫ p : ℝ × ℝ, Complex.Gamma β *
        (((1 + p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (-β) * (bumpHat b₂ p.1 * bumpHat b₂ p.2))
          ∂(volume.prod volume)) =
        ∫ p : ℝ × ℝ, (∫ τ in Ioi (0 : ℝ),
          ((Real.exp (-τ) : ℂ) * (τ : ℂ) ^ (β - 1)) *
            ((Complex.exp (-(τ : ℂ) * (p.1 : ℂ) ^ 2) * bumpHat b₂ p.1) *
              (Complex.exp (-(τ : ℂ) * (p.2 : ℂ) ^ 2) * bumpHat b₂ p.2)))
          ∂(volume.prod volume) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      have hpos : 0 < (((1 + p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ)).re := by
        rw [Complex.ofReal_re]; nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have hlap := laplace_rpow_eq_gamma hβ hpos
      have h1 : Complex.Gamma β *
          (((1 + p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (-β) * (bumpHat b₂ p.1 * bumpHat b₂ p.2)) =
          (((1 + p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) ^ (-β) * Complex.Gamma β) *
            (bumpHat b₂ p.1 * bumpHat b₂ p.2) := by ring
      rw [h1, ← hlap, ← MeasureTheory.integral_mul_const]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun τ _ => ?_)
      have hexp : Complex.exp (-((1 + p.1 ^ 2 + p.2 ^ 2 : ℝ) : ℂ) * (τ : ℂ)) =
          (Real.exp (-τ) : ℂ) * Complex.exp (-(τ : ℂ) * (p.1 : ℂ) ^ 2) *
            Complex.exp (-(τ : ℂ) * (p.2 : ℂ) ^ 2) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hexp]; ring
    rw [hrew, MeasureTheory.integral_integral_swap hlhs_prod]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun τ _ => ?_)
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_prod_mul
        (fun x₂ : ℝ => Complex.exp (-(τ : ℂ) * (x₂ : ℂ) ^ 2) * bumpHat b₂ x₂)
        (fun x₃ : ℝ => Complex.exp (-(τ : ℂ) * (x₃ : ℂ) ^ 2) * bumpHat b₂ x₃)]
  -- Step 3: Plug in `hgauss`, multiply the two square roots, and swap `τ` with `(ξ₂, ξ₃)`
  set a₀ : ℝ := (c - b₂.rOut) ^ 2 / 2
  have ha₀ : 0 < a₀ := by positivity
  have hrhs_prod : Integrable (Function.uncurry fun (τ : ℝ) (p : ℝ × ℝ) =>
      ((Real.exp (-τ - (p.1 ^ 2 + p.2 ^ 2) / (4 * τ)) : ℂ) * (τ : ℂ) ^ (β - 2)) *
        ((b₂ p.1 * b₂ p.2 : ℝ) : ℂ))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.prod volume)) := by
    have hdom : Integrable (fun q : ℝ × (ℝ × ℝ) =>
        (Real.exp (-q.1 - a₀ / q.1) * q.1 ^ (β.re - 2)) * (‖(b₂ q.2.1 : ℂ)‖ * ‖(b₂ q.2.2 : ℂ)‖))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.prod volume)) :=
      (integrableOn_exp_neg_sub_div_rpow (β.re - 2) ha₀).mul_prod
        (hb₂_int.norm.mul_prod hb₂_int.norm)
    have hmeas : AEStronglyMeasurable (Function.uncurry fun (τ : ℝ) (p : ℝ × ℝ) =>
        ((Real.exp (-τ - (p.1 ^ 2 + p.2 ^ 2) / (4 * τ)) : ℂ) * (τ : ℂ) ^ (β - 2)) *
          ((b₂ p.1 * b₂ p.2 : ℝ) : ℂ))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.prod volume)) := by
      have hopen : IsOpen ((Ioi (0 : ℝ)) ×ˢ (univ : Set (ℝ × ℝ))) := isOpen_Ioi.prod isOpen_univ
      have hc : ContinuousOn (Function.uncurry fun (τ : ℝ) (p : ℝ × ℝ) =>
          ((Real.exp (-τ - (p.1 ^ 2 + p.2 ^ 2) / (4 * τ)) : ℂ) * (τ : ℂ) ^ (β - 2)) *
            ((b₂ p.1 * b₂ p.2 : ℝ) : ℂ))
          ((Ioi (0 : ℝ)) ×ˢ (univ : Set (ℝ × ℝ))) := by
        have h1 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) =>
            (Real.exp (-q.1 - (q.2.1 ^ 2 + q.2.2 ^ 2) / (4 * q.1)) : ℂ))
            ((Ioi (0 : ℝ)) ×ˢ (univ : Set (ℝ × ℝ))) :=
          Complex.continuous_ofReal.comp_continuousOn
            ((continuousOn_fst.neg.sub
              ((((continuous_fst.comp continuous_snd).pow 2).add
                ((continuous_snd.comp continuous_snd).pow 2)).continuousOn.div
                (continuousOn_const.mul continuousOn_fst)
                (fun q hq => by
                  have hq0 : 0 < q.1 := hq.1
                  change 4 * q.1 ≠ 0
                  positivity))).rexp)
        have h2 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => (q.1 : ℂ) ^ (β - 2))
            ((Ioi (0 : ℝ)) ×ˢ (univ : Set (ℝ × ℝ))) :=
          (Complex.continuous_ofReal.comp continuous_fst).continuousOn.cpow continuousOn_const
            (fun q hq => Complex.ofReal_mem_slitPlane.mpr hq.1)
        have h3 : Continuous (fun q : ℝ × (ℝ × ℝ) => ((b₂ q.2.1 * b₂ q.2.2 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            ((b₂.continuous.comp (continuous_fst.comp continuous_snd)).mul
              (b₂.continuous.comp (continuous_snd.comp continuous_snd)))
        exact (h1.mul h2).mul h3.continuousOn
      have hmeas_ind : AEStronglyMeasurable
          (((Ioi (0 : ℝ)) ×ˢ (univ : Set (ℝ × ℝ))).indicator
            (Function.uncurry fun (τ : ℝ) (p : ℝ × ℝ) =>
              ((Real.exp (-τ - (p.1 ^ 2 + p.2 ^ 2) / (4 * τ)) : ℂ) * (τ : ℂ) ^ (β - 2)) *
                ((b₂ p.1 * b₂ p.2 : ℝ) : ℂ)))
          (volume.prod (volume.prod volume)) :=
        (aestronglyMeasurable_indicator_iff hopen.measurableSet).mpr
          (hc.aestronglyMeasurable hopen.measurableSet)
      have hae : ∀ᵐ q : ℝ × (ℝ × ℝ) ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.prod volume)),
          q ∈ (Ioi (0 : ℝ)) ×ˢ (univ : Set (ℝ × ℝ)) := by
        have h1 : ∀ᵐ q : ℝ × (ℝ × ℝ) ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.prod volume)),
            q.1 ∈ Ioi (0 : ℝ) :=
          Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
            (ae_restrict_mem measurableSet_Ioi)
        filter_upwards [h1] with q hq
        exact ⟨hq, mem_univ _⟩
      exact (hmeas_ind.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).congr
        (by filter_upwards [hae] with q hq; exact Set.indicator_of_mem hq _)
    refine hdom.mono' hmeas ?_
    have hae : ∀ᵐ q : ℝ × (ℝ × ℝ) ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.prod volume)),
        q.1 ∈ Ioi (0 : ℝ) :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hae] with q hq
    have hτ0 : 0 < q.1 := hq
    dsimp only [Function.uncurry]
    by_cases hb : b₂ q.2.1 = 0 ∨ b₂ q.2.2 = 0
    · rcases hb with hb | hb <;> simp [hb]
    · push Not at hb
      have hmem1 : q.2.1 ∈ Metric.ball c b₂.rOut := by
        rw [← b₂.support_eq]; exact hb.1
      have hmem2 : q.2.2 ∈ Metric.ball c b₂.rOut := by
        rw [← b₂.support_eq]; exact hb.2
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hmem1 hmem2
      have hge1 : c - b₂.rOut ≤ q.2.1 := by linarith
      have hge2 : c - b₂.rOut ≤ q.2.2 := by linarith
      have hsq : 2 * (c - b₂.rOut) ^ 2 ≤ q.2.1 ^ 2 + q.2.2 ^ 2 := by
        nlinarith [sq_nonneg (q.2.1 - (c - b₂.rOut)), sq_nonneg (q.2.2 - (c - b₂.rOut))]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_cpow_eq_rpow_re_of_pos hτ0, Complex.ofReal_mul, norm_mul]
      have hre : (β - 2).re = β.re - 2 := by simp
      rw [hre]
      have hexp : Real.exp (-q.1 - (q.2.1 ^ 2 + q.2.2 ^ 2) / (4 * q.1)) ≤
          Real.exp (-q.1 - a₀ / q.1) := by
        refine Real.exp_le_exp.mpr ?_
        have hdiv : a₀ / q.1 ≤ (q.2.1 ^ 2 + q.2.2 ^ 2) / (4 * q.1) := by
          have : a₀ / q.1 = (2 * (c - b₂.rOut) ^ 2) / (4 * q.1) := by simp only [a₀]; ring
          rw [this]
          exact div_le_div_of_nonneg_right hsq (by positivity)
        linarith
      gcongr
  rw [hlhs1]
  have hmid : (∫ τ in Ioi (0 : ℝ), ((Real.exp (-τ) : ℂ) * (τ : ℂ) ^ (β - 1)) *
      ((∫ x₂ : ℝ, Complex.exp (-(τ : ℂ) * (x₂ : ℂ) ^ 2) * bumpHat b₂ x₂) *
        (∫ x₃ : ℝ, Complex.exp (-(τ : ℂ) * (x₃ : ℂ) ^ 2) * bumpHat b₂ x₃))) =
      (Real.pi : ℂ) * ∫ τ in Ioi (0 : ℝ), ∫ p : ℝ × ℝ,
        ((Real.exp (-τ - (p.1 ^ 2 + p.2 ^ 2) / (4 * τ)) : ℂ) * (τ : ℂ) ^ (β - 2)) *
          ((b₂ p.1 * b₂ p.2 : ℝ) : ℂ) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun τ hτ => ?_)
    have hτ0 : 0 < τ := hτ
    rw [hgauss τ hτ0]
    have hsq_pi : ((Real.pi : ℂ) / (τ : ℂ)) ^ (1 / 2 : ℂ) *
        ((Real.pi : ℂ) / (τ : ℂ)) ^ (1 / 2 : ℂ) = (Real.pi : ℂ) / (τ : ℂ) := by
      have hne : (Real.pi : ℂ) / (τ : ℂ) ≠ 0 :=
        div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
          (Complex.ofReal_ne_zero.mpr hτ0.ne')
      rw [← Complex.cpow_add _ _ hne]
      have : (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 := by norm_num
      rw [this, Complex.cpow_one]
    have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ0.ne'
    have hpow_tau : (τ : ℂ) ^ (β - 1) * (τ : ℂ)⁻¹ = (τ : ℂ) ^ (β - 2) := by
      rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hτc]
      congr 1; ring
    have hprod_ξ : (∫ ξ : ℝ, (Real.exp (-ξ ^ 2 / (4 * τ)) : ℂ) * (b₂ ξ : ℂ)) *
        (∫ ξ : ℝ, (Real.exp (-ξ ^ 2 / (4 * τ)) : ℂ) * (b₂ ξ : ℂ)) =
        ∫ p : ℝ × ℝ, ((Real.exp (-p.1 ^ 2 / (4 * τ)) : ℂ) * (b₂ p.1 : ℂ)) *
          ((Real.exp (-p.2 ^ 2 / (4 * τ)) : ℂ) * (b₂ p.2 : ℂ)) :=
      (MeasureTheory.integral_prod_mul _ _).symm
    have hpull : ((Real.exp (-τ) : ℂ) * (τ : ℂ) ^ (β - 1)) *
        (((Real.pi : ℂ) / (τ : ℂ)) ^ (1 / 2 : ℂ) *
            (∫ ξ : ℝ, (Real.exp (-ξ ^ 2 / (4 * τ)) : ℂ) * (b₂ ξ : ℂ)) *
          (((Real.pi : ℂ) / (τ : ℂ)) ^ (1 / 2 : ℂ) *
            (∫ ξ : ℝ, (Real.exp (-ξ ^ 2 / (4 * τ)) : ℂ) * (b₂ ξ : ℂ)))) =
        (Real.pi : ℂ) * (((Real.exp (-τ) : ℂ) * (τ : ℂ) ^ (β - 2)) *
          ∫ p : ℝ × ℝ, ((Real.exp (-p.1 ^ 2 / (4 * τ)) : ℂ) * (b₂ p.1 : ℂ)) *
            ((Real.exp (-p.2 ^ 2 / (4 * τ)) : ℂ) * (b₂ p.2 : ℂ))) := by
      calc ((Real.exp (-τ) : ℂ) * (τ : ℂ) ^ (β - 1)) *
            (((Real.pi : ℂ) / (τ : ℂ)) ^ (1 / 2 : ℂ) *
                (∫ ξ : ℝ, (Real.exp (-ξ ^ 2 / (4 * τ)) : ℂ) * (b₂ ξ : ℂ)) *
              (((Real.pi : ℂ) / (τ : ℂ)) ^ (1 / 2 : ℂ) *
                (∫ ξ : ℝ, (Real.exp (-ξ ^ 2 / (4 * τ)) : ℂ) * (b₂ ξ : ℂ))))
          = (Real.exp (-τ) : ℂ) * (τ : ℂ) ^ (β - 1) *
              (((Real.pi : ℂ) / (τ : ℂ)) ^ (1 / 2 : ℂ) *
                ((Real.pi : ℂ) / (τ : ℂ)) ^ (1 / 2 : ℂ)) *
              ((∫ ξ : ℝ, (Real.exp (-ξ ^ 2 / (4 * τ)) : ℂ) * (b₂ ξ : ℂ)) *
                (∫ ξ : ℝ, (Real.exp (-ξ ^ 2 / (4 * τ)) : ℂ) * (b₂ ξ : ℂ))) := by ring
        _ = (Real.exp (-τ) : ℂ) * (τ : ℂ) ^ (β - 1) * ((Real.pi : ℂ) / (τ : ℂ)) *
              ∫ p : ℝ × ℝ, ((Real.exp (-p.1 ^ 2 / (4 * τ)) : ℂ) * (b₂ p.1 : ℂ)) *
                ((Real.exp (-p.2 ^ 2 / (4 * τ)) : ℂ) * (b₂ p.2 : ℂ)) := by
              rw [hsq_pi, hprod_ξ]
        _ = (Real.pi : ℂ) * ((Real.exp (-τ) : ℂ) * ((τ : ℂ) ^ (β - 1) * (τ : ℂ)⁻¹) *
              ∫ p : ℝ × ℝ, ((Real.exp (-p.1 ^ 2 / (4 * τ)) : ℂ) * (b₂ p.1 : ℂ)) *
                ((Real.exp (-p.2 ^ 2 / (4 * τ)) : ℂ) * (b₂ p.2 : ℂ))) := by
              rw [div_eq_mul_inv]; ring
        _ = (Real.pi : ℂ) * (((Real.exp (-τ) : ℂ) * (τ : ℂ) ^ (β - 2)) *
              ∫ p : ℝ × ℝ, ((Real.exp (-p.1 ^ 2 / (4 * τ)) : ℂ) * (b₂ p.1 : ℂ)) *
                ((Real.exp (-p.2 ^ 2 / (4 * τ)) : ℂ) * (b₂ p.2 : ℂ))) := by
              rw [hpow_tau]
    rw [hpull, ← MeasureTheory.integral_const_mul]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    have hexp : Real.exp (-τ - (p.1 ^ 2 + p.2 ^ 2) / (4 * τ)) =
        Real.exp (-τ) * (Real.exp (-p.1 ^ 2 / (4 * τ)) * Real.exp (-p.2 ^ 2 / (4 * τ))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hexp]
    push_cast; ring
  rw [hmid]
  have hswap := MeasureTheory.integral_integral_swap hrhs_prod
  simp only [← Measure.volume_eq_prod] at hswap
  rw [hswap]
  congr 1
  have hrhs_int_p : Integrable (fun p : ℝ × ℝ =>
      schwingerK β (p.1 ^ 2 + p.2 ^ 2) * ((b₂ p.1 * b₂ p.2 : ℝ) : ℂ))
      (volume.prod volume) := by
    have h1 := hrhs_prod.integral_prod_right
    refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    unfold schwingerK
    rw [MeasureTheory.integral_mul_const]
  rw [← MeasureTheory.integral_prod _ hrhs_int_p, ← Measure.volume_eq_prod]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only [Function.uncurry]
  unfold schwingerK
  rw [MeasureTheory.integral_mul_const]

/-- 2D factor is nonzero for a suitable bump `b₂` supported strictly inside `(0, 1/3)`. -/
lemma exists_phi_nonzero {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1) :
    ∃ (c : ℝ) (b₂ : ContDiffBump c),
      0 < c - b₂.rOut ∧ c + b₂.rOut < 1 / 3 ∧
      ∫ x₂ : ℝ, ∫ x₃ : ℝ,
        ((1 + x₂ ^ 2 + x₃ ^ 2 : ℝ) : ℂ) ^ (-(t : ℂ) + (s : ℂ) * Complex.I) *
          (bumpHat b₂ x₂ * bumpHat b₂ x₃) ≠ 0 := by
  set β : ℂ := (t : ℂ) - (s : ℂ) * Complex.I
  have hβ_re : β.re = t := by simp [β]
  have hβ_pos : 0 < β.re := by rw [hβ_re]; linarith
  have hβ_lt1 : β.re < 1 := by rw [hβ_re]; linarith
  have hnegβ : -(t : ℂ) + (s : ℂ) * Complex.I = -β := by simp only [β]; ring
  rw [hnegβ]
  obtain ⟨r₀, hr₀_pos, hr₀_lt, hK_ne⟩ := exists_schwingerK_ne_zero hβ_lt1
  set c : ℝ := Real.sqrt (r₀ / 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 + c ^ 2 = r₀ := by
    have : c ^ 2 = r₀ / 2 := Real.sq_sqrt (by positivity)
    linarith
  have hc_lt : c < 1 / 3 := by
    have hsq : c ^ 2 < (1 / 3 : ℝ) ^ 2 := by
      have : c ^ 2 = r₀ / 2 := Real.sq_sqrt (by positivity)
      linarith
    nlinarith [hc_pos]
  set w₀ : ℂ := schwingerK β r₀
  set u₀ : ℂ := starRingEnd ℂ w₀
  have hre0 : 0 < (u₀ * w₀).re := by
    have hmul : u₀ * w₀ = ((‖w₀‖ ^ 2 : ℝ) : ℂ) := by
      simp only [u₀, Complex.conj_mul']; push_cast; rfl
    rw [hmul, Complex.ofReal_re]
    exact sq_pos_of_pos (norm_pos_iff.mpr hK_ne)
  have hcont_K :
      ContinuousAt (fun p : ℝ × ℝ => (u₀ * schwingerK β (p.1 ^ 2 + p.2 ^ 2)).re) (c, c) := by
    have hsq_cont : ContinuousAt (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) (c, c) :=
      ((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt
    have hK_at : ContinuousAt (schwingerK β) ((fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) (c, c)) := by
      dsimp only; rw [hc_sq]
      exact (continuousOn_schwingerK β).continuousAt (isOpen_Ioi.mem_nhds hr₀_pos)
    exact Complex.continuous_re.continuousAt.comp
      (continuousAt_const.mul
        (ContinuousAt.comp (f := fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) hK_at hsq_cont))
  have hnhds : {p : ℝ × ℝ | 0 < (u₀ * schwingerK β (p.1 ^ 2 + p.2 ^ 2)).re} ∈ nhds (c, c) :=
    hcont_K.eventually
      (isOpen_Ioi.mem_nhds (show 0 < (u₀ * schwingerK β (c ^ 2 + c ^ 2)).re by rwa [hc_sq]))
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.mem_nhds_iff.mp hnhds
  set δ : ℝ := min δ₀ (min (c / 2) ((1 / 3 - c) / 2))
  have hδ_pos : 0 < δ := lt_min hδ₀ (lt_min (half_pos hc_pos) (half_pos (by linarith)))
  have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
  have hδ_lec : δ ≤ c / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le3 : δ ≤ (1 / 3 - c) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hc_sub : 0 < c - δ := by linarith
  have hc_add : c + δ < 1 / 3 := by linarith
  let b₂ : ContDiffBump c := ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
  refine ⟨c, b₂, hc_sub, hc_add, ?_⟩
  intro hI2_zero
  have hid := schwinger_identity hβ_pos b₂ hc_sub
  rw [hI2_zero, mul_zero] at hid
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hint_zero : ∫ ξ₂ : ℝ, ∫ ξ₃ : ℝ,
      schwingerK β (ξ₂ ^ 2 + ξ₃ ^ 2) * ((b₂ ξ₂ * b₂ ξ₃ : ℝ) : ℂ) = 0 :=
    mul_left_cancel₀ hpi_ne (by rw [mul_zero]; exact hid.symm)
  -- Show the continuous compactly supported function on `ℝ × ℝ` has positive real integral.
  have hcont_F : Continuous (fun p : ℝ × ℝ =>
      u₀ * (schwingerK β (p.1 ^ 2 + p.2 ^ 2) * ((b₂ p.1 * b₂ p.2 : ℝ) : ℂ))) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : p.1 ∈ tsupport (b₂ : ℝ → ℝ) ∧ p.2 ∈ tsupport (b₂ : ℝ → ℝ)
    · have h1 : p.1 ∈ Metric.closedBall c δ := by rw [← b₂.tsupport_eq]; exact hp.1
      have h2 : p.2 ∈ Metric.closedBall c δ := by rw [← b₂.tsupport_eq]; exact hp.2
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at h1 h2
      have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by nlinarith
      have hsq_cont : ContinuousAt (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) p :=
        ((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt
      have hK_at : ContinuousAt (fun q : ℝ × ℝ => schwingerK β (q.1 ^ 2 + q.2 ^ 2)) p :=
        ContinuousAt.comp (f := fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2)
          ((continuousOn_schwingerK β).continuousAt (isOpen_Ioi.mem_nhds hpos)) hsq_cont
      have hb_at : ContinuousAt (fun q : ℝ × ℝ => ((b₂ q.1 * b₂ q.2 : ℝ) : ℂ)) p :=
        (Complex.continuous_ofReal.comp
          ((b₂.continuous.comp continuous_fst).mul
            (b₂.continuous.comp continuous_snd))).continuousAt
      exact continuousAt_const.mul (hK_at.mul hb_at)
    · have hopen : IsOpen {q : ℝ × ℝ | q.1 ∉ tsupport (b₂ : ℝ → ℝ) ∨ q.2 ∉ tsupport (b₂ : ℝ → ℝ)} :=
        (((isClosed_tsupport _).isOpen_compl).preimage continuous_fst).union
          (((isClosed_tsupport _).isOpen_compl).preimage continuous_snd)
      have hmem : p ∈ {q : ℝ × ℝ | q.1 ∉ tsupport (b₂ : ℝ → ℝ) ∨ q.2 ∉ tsupport (b₂ : ℝ → ℝ)} := by
        simp only [mem_ofPred_eq]; tauto
      refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [hopen.mem_nhds hmem] with q hq
      rcases hq with hq1 | hq2
      · simp [image_eq_zero_of_notMem_tsupport hq1]
      · simp [image_eq_zero_of_notMem_tsupport hq2]
  have hcs_F : HasCompactSupport (fun p : ℝ × ℝ =>
      u₀ * (schwingerK β (p.1 ^ 2 + p.2 ^ 2) * ((b₂ p.1 * b₂ p.2 : ℝ) : ℂ))) := by
    have hcs_b : HasCompactSupport (fun p : ℝ × ℝ => ((b₂ p.1 * b₂ p.2 : ℝ) : ℂ)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_closedBall c δ).prod (isCompact_closedBall c δ)) ?_
      intro p hp
      simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero, mul_eq_zero, not_or] at hp
      have h1 : p.1 ∈ Metric.closedBall c δ := by
        rw [← b₂.tsupport_eq]; exact subset_tsupport _ hp.1
      have h2 : p.2 ∈ Metric.closedBall c δ := by
        rw [← b₂.tsupport_eq]; exact subset_tsupport _ hp.2
      exact ⟨h1, h2⟩
    exact hcs_b.mul_left.mul_left
  have hint_F : Integrable (fun p : ℝ × ℝ =>
      u₀ * (schwingerK β (p.1 ^ 2 + p.2 ^ 2) * ((b₂ p.1 * b₂ p.2 : ℝ) : ℂ)))
      (volume.prod volume) :=
    hcont_F.integrable_of_hasCompactSupport hcs_F
  have hint_F0 : ∫ p : ℝ × ℝ,
      u₀ * (schwingerK β (p.1 ^ 2 + p.2 ^ 2) * ((b₂ p.1 * b₂ p.2 : ℝ) : ℂ))
      ∂(volume.prod volume) = 0 := by
    rw [MeasureTheory.integral_prod _ hint_F]
    have hpull : (∫ ξ₂ : ℝ, ∫ ξ₃ : ℝ,
        u₀ * (schwingerK β (ξ₂ ^ 2 + ξ₃ ^ 2) * ((b₂ ξ₂ * b₂ ξ₃ : ℝ) : ℂ))) =
        u₀ * ∫ ξ₂ : ℝ, ∫ ξ₃ : ℝ,
          schwingerK β (ξ₂ ^ 2 + ξ₃ ^ 2) * ((b₂ ξ₂ * b₂ ξ₃ : ℝ) : ℂ) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ₂ => ?_)
      dsimp only
      rw [MeasureTheory.integral_const_mul]
    rw [hpull, hint_zero, mul_zero]
  have hre_zero : ∫ p : ℝ × ℝ,
      (u₀ * (schwingerK β (p.1 ^ 2 + p.2 ^ 2) * ((b₂ p.1 * b₂ p.2 : ℝ) : ℂ))).re
      ∂(volume.prod volume) = 0 := by
    have h := integral_re hint_F
    change (∫ p : ℝ × ℝ,
        (u₀ * (schwingerK β (p.1 ^ 2 + p.2 ^ 2) * ((b₂ p.1 * b₂ p.2 : ℝ) : ℂ))).re
        ∂(volume.prod volume)) =
      (∫ p : ℝ × ℝ,
        u₀ * (schwingerK β (p.1 ^ 2 + p.2 ^ 2) * ((b₂ p.1 * b₂ p.2 : ℝ) : ℂ))
        ∂(volume.prod volume)).re at h
    rw [h, hint_F0, Complex.zero_re]
  have hnonneg : ∀ p : ℝ × ℝ,
      0 ≤ (u₀ * (schwingerK β (p.1 ^ 2 + p.2 ^ 2) * ((b₂ p.1 * b₂ p.2 : ℝ) : ℂ))).re := by
    intro p
    have hrew : (u₀ * (schwingerK β (p.1 ^ 2 + p.2 ^ 2) * ((b₂ p.1 * b₂ p.2 : ℝ) : ℂ))).re =
        (u₀ * schwingerK β (p.1 ^ 2 + p.2 ^ 2)).re * (b₂ p.1 * b₂ p.2) := by
      rw [← mul_assoc]; simp [mul_re]
    rw [hrew]
    by_cases hp : p ∈ Metric.ball (c, c) δ
    · have hp0 : p ∈ Metric.ball (c, c) δ₀ := Metric.ball_subset_ball hδ_le0 hp
      exact mul_nonneg (hball₀ hp0).le (mul_nonneg b₂.nonneg b₂.nonneg)
    · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, not_and_or] at hp
      rcases hp with h1 | h2
      · have h0 : b₂ p.1 = 0 := by
          by_contra hne
          have : p.1 ∈ Function.support b₂ := hne
          rw [b₂.support_eq, Metric.mem_ball] at this
          exact h1 this
        simp [h0]
      · have h0 : b₂ p.2 = 0 := by
          by_contra hne
          have : p.2 ∈ Function.support b₂ := hne
          rw [b₂.support_eq, Metric.mem_ball] at this
          exact h2 this
        simp [h0]
  have hpos : 0 < ∫ p : ℝ × ℝ,
      (u₀ * (schwingerK β (p.1 ^ 2 + p.2 ^ 2) * ((b₂ p.1 * b₂ p.2 : ℝ) : ℂ))).re
      ∂(volume.prod volume) := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hnonneg hint_F.re]
    have hsub : Metric.ball (c, c) δ ⊆ Function.support (fun p : ℝ × ℝ =>
        (u₀ * (schwingerK β (p.1 ^ 2 + p.2 ^ 2) * ((b₂ p.1 * b₂ p.2 : ℝ) : ℂ))).re) := by
      intro p hp
      simp only [Function.mem_support]
      have hrew : (u₀ * (schwingerK β (p.1 ^ 2 + p.2 ^ 2) * ((b₂ p.1 * b₂ p.2 : ℝ) : ℂ))).re =
          (u₀ * schwingerK β (p.1 ^ 2 + p.2 ^ 2)).re * (b₂ p.1 * b₂ p.2) := by
        rw [← mul_assoc]; simp [mul_re]
      rw [hrew]
      have hp0 : p ∈ Metric.ball (c, c) δ₀ := Metric.ball_subset_ball hδ_le0 hp
      have h12 : p.1 ∈ Metric.ball c δ ∧ p.2 ∈ Metric.ball c δ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
        exact ⟨hp.1, hp.2⟩
      exact (mul_pos (hball₀ hp0)
        (mul_pos (b₂.pos_of_mem_ball h12.1) (b₂.pos_of_mem_ball h12.2))).ne'
    exact lt_of_lt_of_le
      (Metric.isOpen_ball.measure_pos (volume.prod volume) ⟨(c, c), Metric.mem_ball_self hδ_pos⟩)
      (measure_mono hsub)
  linarith


/-! ### Section 6: Necessity of `2 - 2t ≤ σ₁, σ₂, σ₃` and Main Theorem -/

/-- Helper: for `a > 0`, `((a ^ 2 : ℝ) : ℂ) ^ z = (a : ℂ) ^ (2 * z)`. -/
lemma cpow_sq_ofReal_pos {a : ℝ} (ha : 0 < a) (z : ℂ) :
    ((a ^ 2 : ℝ) : ℂ) ^ z = (a : ℂ) ^ (2 * z) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha2.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    ← Complex.ofReal_log ha2.le, ← Complex.ofReal_log ha.le, Real.log_pow]
  congr 1
  push_cast
  ring

/-- Product Schwartz test function `ψ(ξ) = λ⁻¹ * b₁(λ⁻¹ * ξ₀) * b₂(ξ₁) * b₂(ξ₂)`. -/
noncomputable def prodBumpFn {c : ℝ} (b₁ : ContDiffBump (3 / 4 : ℝ)) (b₂ : ContDiffBump c)
    (lam : ℝ) (ξ : R3) : ℂ :=
  ((lam⁻¹ * b₁ (lam⁻¹ * ξ 0) * b₂ (ξ 1) * b₂ (ξ 2) : ℝ) : ℂ)

lemma prodBump_hasCompactSupport {c : ℝ} (b₁ : ContDiffBump (3 / 4 : ℝ)) (b₂ : ContDiffBump c)
    (hb₁ : b₁.rOut ≤ 1 / 8) (hc1 : 0 < c - b₂.rOut) (hc2 : c + b₂.rOut < 1 / 3)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 4) :
    HasCompactSupport (prodBumpFn b₁ b₂ lam) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) 1) ?_
  intro ξ hξ
  simp only [Function.mem_support, prodBumpFn, ne_eq, Complex.ofReal_eq_zero, mul_eq_zero,
    not_or] at hξ
  have h1 : lam⁻¹ * ξ 0 ∈ Metric.ball (3 / 4 : ℝ) b₁.rOut := by
    rw [← b₁.support_eq]; exact hξ.1.1.2
  have h2 : ξ 1 ∈ Metric.ball c b₂.rOut := by
    rw [← b₂.support_eq]; exact hξ.1.2
  have h3 : ξ 2 ∈ Metric.ball c b₂.rOut := by
    rw [← b₂.support_eq]; exact hξ.2
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h1 h2 h3
  have h0_pos : (1 / 2 : ℝ) * lam ≤ ξ 0 := by
    have : 5 / 8 < lam⁻¹ * ξ 0 := by linarith
    have hm : (5 / 8 : ℝ) * lam < ξ 0 := by
      have := mul_lt_mul_of_pos_left this hlam
      rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, mul_comm] at this
    linarith
  have h0_le : ξ 0 ≤ lam := by
    have : lam⁻¹ * ξ 0 < 7 / 8 := by linarith
    have hm : ξ 0 < (7 / 8 : ℝ) * lam := by
      have := mul_lt_mul_of_pos_left this hlam
      rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, mul_comm] at this
    linarith
  have hsq : ‖ξ‖ ^ 2 < 1 := by
    rw [norm_sq_R3]
    have hx0 : (ξ 0) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
    have hx1 : (ξ 1) ^ 2 < (1 / 3 : ℝ) ^ 2 := by nlinarith
    have hx2 : (ξ 2) ^ 2 < (1 / 3 : ℝ) ^ 2 := by nlinarith
    nlinarith
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg ξ]

lemma prodBump_contDiff {c : ℝ} (b₁ : ContDiffBump (3 / 4 : ℝ)) (b₂ : ContDiffBump c)
    (lam : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (prodBumpFn b₁ b₂ lam) := by
  have hcoord : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun ξ : R3 => ξ i) := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).contDiff
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : R3 => b₁ (lam⁻¹ * ξ 0)) :=
    b₁.contDiff.comp (contDiff_const.mul (hcoord 0))
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : R3 => b₂ (ξ 1)) :=
    b₂.contDiff.comp (hcoord 1)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun ξ : R3 => b₂ (ξ 2)) :=
    b₂.contDiff.comp (hcoord 2)
  exact Complex.ofRealCLM.contDiff.comp (((contDiff_const.mul h0).mul h1).mul h2)

/-- Product bump test function packaged as a `SchwartzMap R3 ℂ`. -/
noncomputable def prodBumpSchwartz {c : ℝ} (b₁ : ContDiffBump (3 / 4 : ℝ)) (b₂ : ContDiffBump c)
    (hb₁ : b₁.rOut ≤ 1 / 8) (hc1 : 0 < c - b₂.rOut) (hc2 : c + b₂.rOut < 1 / 3)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 4) : SchwartzMap R3 ℂ :=
  (prodBump_hasCompactSupport b₁ b₂ hb₁ hc1 hc2 hlam hlam1).toSchwartzMap
    (prodBump_contDiff b₁ b₂ lam)

lemma prodBumpSchwartz_apply {c : ℝ} (b₁ : ContDiffBump (3 / 4 : ℝ)) (b₂ : ContDiffBump c)
    (hb₁ : b₁.rOut ≤ 1 / 8) (hc1 : 0 < c - b₂.rOut) (hc2 : c + b₂.rOut < 1 / 3)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 4) (ξ : R3) :
    prodBumpSchwartz b₁ b₂ hb₁ hc1 hc2 hlam hlam1 ξ = prodBumpFn b₁ b₂ lam ξ := rfl

lemma schwartzFourier_prodBump {c : ℝ} (b₁ : ContDiffBump (3 / 4 : ℝ)) (b₂ : ContDiffBump c)
    (hb₁ : b₁.rOut ≤ 1 / 8) (hc1 : 0 < c - b₂.rOut) (hc2 : c + b₂.rOut < 1 / 3)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 4) (x₁ x₂ x₃ : ℝ) :
    schwartzFourier (prodBumpSchwartz b₁ b₂ hb₁ hc1 hc2 hlam hlam1) (mkR3 x₁ x₂ x₃) =
      bumpHat b₁ (lam * x₁) * bumpHat b₂ x₂ * bumpHat b₂ x₃ := by
  set ψ := prodBumpSchwartz b₁ b₂ hb₁ hc1 hc2 hlam hlam1
  unfold schwartzFourier
  have hint : Integrable (fun ξ : R3 =>
      Complex.exp (-Complex.I * ((@inner ℝ _ _ (mkR3 x₁ x₂ x₃) ξ : ℝ) : ℂ)) * ψ ξ) volume := by
    refine ψ.integrable.norm.mono' ?_ ?_
    · have hc : Continuous (fun ξ : R3 =>
          Complex.exp (-Complex.I * ((@inner ℝ _ _ (mkR3 x₁ x₂ x₃) ξ : ℝ) : ℂ)) * ψ ξ) :=
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_inner.comp (continuous_const.prodMk continuous_id)))).cexp).mul ψ.continuous
      exact hc.aestronglyMeasurable
    · filter_upwards with ξ
      rw [norm_mul]
      have he : ‖Complex.exp (-Complex.I * ((@inner ℝ _ _ (mkR3 x₁ x₂ x₃) ξ : ℝ) : ℂ))‖ = 1 := by
        have : -Complex.I * ((@inner ℝ _ _ (mkR3 x₁ x₂ x₃) ξ : ℝ) : ℂ) =
            ((-(@inner ℝ _ _ (mkR3 x₁ x₂ x₃) ξ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [he, one_mul]
  rw [integral_R3_eq_iterated _ hint]
  have h1 : ∀ ξ₀ ξ₁ : ℝ,
      (∫ ξ₂ : ℝ,
        Complex.exp (-Complex.I * ((@inner ℝ _ _ (mkR3 x₁ x₂ x₃) (mkR3 ξ₀ ξ₁ ξ₂) : ℝ) : ℂ)) *
        ψ (mkR3 ξ₀ ξ₁ ξ₂)) =
      (osc x₁ ξ₀ * ((lam⁻¹ * b₁ (lam⁻¹ * ξ₀) : ℝ) : ℂ)) *
        ((osc x₂ ξ₁ * (b₂ ξ₁ : ℂ)) * bumpHat b₂ x₃) := by
    intro ξ₀ ξ₁
    unfold bumpHat
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ₂ => ?_)
    dsimp only
    rw [← osc_mul_inner (mkR3 x₁ x₂ x₃) (mkR3 ξ₀ ξ₁ ξ₂)]
    simp only [mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two, ψ, prodBumpSchwartz_apply,
      prodBumpFn, osc]
    push_cast; ring
  have h2 : ∀ ξ₀ : ℝ,
      (∫ ξ₁ : ℝ, ∫ ξ₂ : ℝ,
        Complex.exp (-Complex.I * ((@inner ℝ _ _ (mkR3 x₁ x₂ x₃) (mkR3 ξ₀ ξ₁ ξ₂) : ℝ) : ℂ)) *
          ψ (mkR3 ξ₀ ξ₁ ξ₂)) =
      (osc x₁ ξ₀ * ((lam⁻¹ * b₁ (lam⁻¹ * ξ₀) : ℝ) : ℂ)) * (bumpHat b₂ x₂ * bumpHat b₂ x₃) := by
    intro ξ₀
    simp_rw [h1 ξ₀]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
    rfl
  simp_rw [h2]
  rw [MeasureTheory.integral_mul_const, ← mul_assoc]
  congr 1
  have hsub :
      ∫ ξ₀ : ℝ, osc x₁ ξ₀ * ((lam⁻¹ * b₁ (lam⁻¹ * ξ₀) : ℝ) : ℂ) = bumpHat b₁ (lam * x₁) := by
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (g := fun u : ℝ => Complex.exp (-Complex.I * ((lam * x₁ * u : ℝ) : ℂ)) * (b₁ u : ℂ)) lam⁻¹
    have habs : |lam⁻¹⁻¹| = lam := by rw [inv_inv, abs_of_pos hlam]
    rw [habs, Complex.real_smul] at hcomp
    have hrew : (fun ξ₀ : ℝ => osc x₁ ξ₀ * ((lam⁻¹ * b₁ (lam⁻¹ * ξ₀) : ℝ) : ℂ)) =
        fun ξ₀ : ℝ => (lam⁻¹ : ℂ) *
          (Complex.exp (-Complex.I * ((lam * x₁ * (lam⁻¹ * ξ₀) : ℝ) : ℂ)) *
            (b₁ (lam⁻¹ * ξ₀) : ℂ)) := by
      funext ξ₀
      unfold osc
      have harg : lam * x₁ * (lam⁻¹ * ξ₀) = x₁ * ξ₀ := by field_simp [hlam.ne']
      rw [harg]
      push_cast; ring
    rw [hrew, MeasureTheory.integral_const_mul, hcomp, ← mul_assoc]
    have hcancel : (lam⁻¹ : ℂ) * (lam : ℂ) = 1 := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hlam.ne', Complex.ofReal_one]
    rw [hcancel, one_mul]
    rfl
  rw [hsub]

/-- Step 1 of necessity: upper bound on `‖∫ ξ, g ξ * ψ ξ‖` from the pointwise bound on `‖g ξ‖`. -/
lemma necessity_upper_bound {t s c : ℝ} {b₁ : ContDiffBump (3 / 4 : ℝ)} {b₂ : ContDiffBump c}
    (hb₁ : b₁.rOut ≤ 1 / 8) (hc1 : 0 < c - b₂.rOut) (hc2 : c + b₂.rOut < 1 / 3)
    {g : R3 → ℂ} (hg : RepresentsDistFourier t s g)
    {σ₁ σ₂ σ₃ C : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hσ₃ : 0 ≤ σ₃) (hC : 0 ≤ C)
    (hbd : ∀ ξ : R3, ‖ξ‖ < 1 → ξ 0 ≠ 0 → ξ 1 ≠ 0 → ξ 2 ≠ 0 →
      ‖g ξ‖ ≤ C * |ξ 0| ^ (-σ₁) * |ξ 1| ^ (-σ₂) * |ξ 2| ^ (-σ₃))
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 4) :
    ‖∫ ξ : R3, g ξ * prodBumpSchwartz b₁ b₂ hb₁ hc1 hc2 hlam hlam1 ξ‖ ≤
      (C * (1 / 2 : ℝ) ^ (-σ₁) * (c - b₂.rOut) ^ (-σ₂) * (c - b₂.rOut) ^ (-σ₃) *
        ((∫ u : ℝ, b₁ u) * (∫ ξ₁ : ℝ, b₂ ξ₁) * (∫ ξ₂ : ℝ, b₂ ξ₂))) * lam ^ (-σ₁) := by
  set ψ := prodBumpSchwartz b₁ b₂ hb₁ hc1 hc2 hlam hlam1
  set Kup : ℝ := C * (1 / 2 : ℝ) ^ (-σ₁) * (c - b₂.rOut) ^ (-σ₂) * (c - b₂.rOut) ^ (-σ₃)
  set Mb : ℝ := (∫ u : ℝ, b₁ u) * (∫ ξ₁ : ℝ, b₂ ξ₁) * (∫ ξ₂ : ℝ, b₂ ξ₂)
  have hb₁_intR : Integrable (fun u : ℝ => b₁ u) volume :=
    b₁.continuous.integrable_of_hasCompactSupport b₁.hasCompactSupport
  have hb₂_intR : Integrable (fun u : ℝ => b₂ u) volume :=
    b₂.continuous.integrable_of_hasCompactSupport b₂.hasCompactSupport
  have hint_gψ : Integrable (fun ξ : R3 => g ξ * ψ ξ) volume := (hg.2 ψ).1
  have hint_dom : Integrable (fun ξ : R3 =>
      lam⁻¹ * b₁ (lam⁻¹ * ξ 0) * b₂ (ξ 1) * b₂ (ξ 2)) volume := by
    rw [integrable_R3_iff]
    have h1 : Integrable (fun u : ℝ => lam⁻¹ * b₁ (lam⁻¹ * u)) volume :=
      (hb₁_intR.comp_mul_left' (inv_ne_zero hlam.ne')).const_mul lam⁻¹
    have hprod := h1.mul_prod (hb₂_intR.mul_prod hb₂_intR)
    refine hprod.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    simp only [mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]; ring
  have hint_dom_val : ∫ ξ : R3, lam⁻¹ * b₁ (lam⁻¹ * ξ 0) * b₂ (ξ 1) * b₂ (ξ 2) = Mb := by
    rw [integral_R3_eq_iterated _ hint_dom]
    simp only [mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]
    have hi2 : ∀ ξ₀ ξ₁ : ℝ,
        (∫ ξ₂ : ℝ, lam⁻¹ * b₁ (lam⁻¹ * ξ₀) * b₂ ξ₁ * b₂ ξ₂) =
          (lam⁻¹ * b₁ (lam⁻¹ * ξ₀) * b₂ ξ₁) * ∫ ξ₂ : ℝ, b₂ ξ₂ := fun ξ₀ ξ₁ =>
      MeasureTheory.integral_const_mul _ _
    simp_rw [hi2]
    have hi1 : ∀ ξ₀ : ℝ,
        (∫ ξ₁ : ℝ, lam⁻¹ * b₁ (lam⁻¹ * ξ₀) * b₂ ξ₁ * ∫ ξ₂ : ℝ, b₂ ξ₂) =
          (lam⁻¹ * b₁ (lam⁻¹ * ξ₀)) * ((∫ ξ₁ : ℝ, b₂ ξ₁) * (∫ ξ₂ : ℝ, b₂ ξ₂)) := by
      intro ξ₀
      rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul, mul_assoc]
    simp_rw [hi1]
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]
    have hscale := MeasureTheory.Measure.integral_comp_mul_left (g := fun u : ℝ => b₁ u) lam⁻¹
    rw [inv_inv, abs_of_pos hlam, smul_eq_mul] at hscale
    rw [hscale]
    simp only [Mb]
    field_simp [hlam.ne']
  calc ‖∫ ξ : R3, g ξ * ψ ξ‖
      ≤ ∫ ξ : R3, ‖g ξ * ψ ξ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : R3, (Kup * lam ^ (-σ₁)) *
          (lam⁻¹ * b₁ (lam⁻¹ * ξ 0) * b₂ (ξ 1) * b₂ (ξ 2)) := by
        refine MeasureTheory.integral_mono hint_gψ.norm (hint_dom.const_mul _) (fun ξ => ?_)
        by_cases hψ0 : ψ ξ = 0
        · have hzero : lam⁻¹ * b₁ (lam⁻¹ * ξ 0) * b₂ (ξ 1) * b₂ (ξ 2) = 0 := by
            simpa [ψ, prodBumpSchwartz_apply, prodBumpFn] using hψ0
          rw [hψ0, mul_zero, norm_zero, hzero, mul_zero]
        · have hξ : lam⁻¹ * b₁ (lam⁻¹ * ξ 0) * b₂ (ξ 1) * b₂ (ξ 2) ≠ 0 := by
            simpa [ψ, prodBumpSchwartz_apply, prodBumpFn] using hψ0
          simp only [ne_eq, mul_eq_zero, not_or] at hξ
          have h1 : lam⁻¹ * ξ 0 ∈ Metric.ball (3 / 4 : ℝ) b₁.rOut := by
            rw [← b₁.support_eq]; exact hξ.1.1.2
          have h2 : ξ 1 ∈ Metric.ball c b₂.rOut := by
            rw [← b₂.support_eq]; exact hξ.1.2
          have h3 : ξ 2 ∈ Metric.ball c b₂.rOut := by
            rw [← b₂.support_eq]; exact hξ.2
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h1 h2 h3
          have h0_ge : (1 / 2 : ℝ) * lam ≤ ξ 0 := by
            have : 5 / 8 < lam⁻¹ * ξ 0 := by linarith
            have hm : (5 / 8 : ℝ) * lam < ξ 0 := by
              have := mul_lt_mul_of_pos_left this hlam
              rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, mul_comm] at this
            linarith
          have h0_le : ξ 0 ≤ lam := by
            have : lam⁻¹ * ξ 0 < 7 / 8 := by linarith
            have hm : ξ 0 < (7 / 8 : ℝ) * lam := by
              have := mul_lt_mul_of_pos_left this hlam
              rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, mul_comm] at this
            linarith
          have h0_pos : 0 < ξ 0 := lt_of_lt_of_le (by positivity) h0_ge
          have h1_pos : 0 < ξ 1 := by linarith
          have h2_pos : 0 < ξ 2 := by linarith
          have hnorm_lt : ‖ξ‖ < 1 := by
            have hsq : ‖ξ‖ ^ 2 < 1 := by
              rw [norm_sq_R3]
              have hx0 : (ξ 0) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
              have hx1 : (ξ 1) ^ 2 < (1 / 3 : ℝ) ^ 2 := by nlinarith
              have hx2 : (ξ 2) ^ 2 < (1 / 3 : ℝ) ^ 2 := by nlinarith
              nlinarith
            nlinarith [norm_nonneg ξ]
          have hg_bd := hbd ξ hnorm_lt h0_pos.ne' h1_pos.ne' h2_pos.ne'
          have hp0 : |ξ 0| ^ (-σ₁) ≤ (1 / 2 : ℝ) ^ (-σ₁) * lam ^ (-σ₁) := by
            rw [abs_of_pos h0_pos, ← Real.mul_rpow (by norm_num) hlam.le]
            exact Real.rpow_le_rpow_of_nonpos (by positivity) h0_ge (by linarith)
          have hp1 : |ξ 1| ^ (-σ₂) ≤ (c - b₂.rOut) ^ (-σ₂) := by
            rw [abs_of_pos h1_pos]
            exact Real.rpow_le_rpow_of_nonpos hc1 (by linarith) (by linarith)
          have hp2 : |ξ 2| ^ (-σ₃) ≤ (c - b₂.rOut) ^ (-σ₃) := by
            rw [abs_of_pos h2_pos]
            exact Real.rpow_le_rpow_of_nonpos hc1 (by linarith) (by linarith)
          have hg_le : ‖g ξ‖ ≤ Kup * lam ^ (-σ₁) := by
            calc ‖g ξ‖ ≤ C * |ξ 0| ^ (-σ₁) * |ξ 1| ^ (-σ₂) * |ξ 2| ^ (-σ₃) := hg_bd
              _ ≤ C * ((1 / 2 : ℝ) ^ (-σ₁) * lam ^ (-σ₁)) *
                    (c - b₂.rOut) ^ (-σ₂) * (c - b₂.rOut) ^ (-σ₃) := by gcongr
              _ = Kup * lam ^ (-σ₁) := by simp only [Kup]; ring
          have hψ_norm : ‖ψ ξ‖ = lam⁻¹ * b₁ (lam⁻¹ * ξ 0) * b₂ (ξ 1) * b₂ (ξ 2) := by
            simp only [ψ, prodBumpSchwartz_apply, prodBumpFn, Complex.norm_real]
            exact Real.norm_of_nonneg
              (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hlam.le) b₁.nonneg)
                b₂.nonneg) b₂.nonneg)
          rw [norm_mul, hψ_norm]
          exact mul_le_mul_of_nonneg_right hg_le
            (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hlam.le) b₁.nonneg)
              b₂.nonneg) b₂.nonneg)
    _ = (Kup * lam ^ (-σ₁)) * ∫ ξ : R3, lam⁻¹ * b₁ (lam⁻¹ * ξ 0) * b₂ (ξ 1) * b₂ (ξ 2) :=
        MeasureTheory.integral_const_mul _ _
    _ = (Kup * Mb) * lam ^ (-σ₁) := by rw [hint_dom_val]; ring

/-- Step 2 of necessity: uniform `O(1)` bound on Terms 2 and 3 (`swap01` and `swap02`). -/
lemma necessity_rem_bound {t s c : ℝ} (ht1 : (1 / 2 : ℝ) < t)
    {b₁ : ContDiffBump (3 / 4 : ℝ)} {b₂ : ContDiffBump c}
    (hb₁ : b₁.rOut ≤ 1 / 8) (hc1 : 0 < c - b₂.rOut) (hc2 : c + b₂.rOut < 1 / 3)
    {Cb1 Cb2 : ℝ} (hCb1 : 0 ≤ Cb1) (hCb2 : 0 ≤ Cb2)
    (hbd_b1 : ∀ u : ℝ, ‖bumpHat b₁ u‖ ≤ Cb1 / (1 + u ^ 2))
    (hbd_b2 : ∀ u : ℝ, ‖bumpHat b₂ u‖ ≤ Cb2 / (1 + u ^ 2) ^ 2)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 4)
    (σ : Equiv.Perm (Fin 3)) (hσ_swap : σ = swap01 ∨ σ = swap02) :
    let ψ := prodBumpSchwartz b₁ b₂ hb₁ hc1 hc2 hlam hlam1
    let Krem := Cb1 * Cb2 * Cb2 *
      ((∫ x₁ : ℝ, (1 + x₁ ^ 2) ^ (-t)) *
        ((∫ x₂ : ℝ, (1 + x₂ ^ 2)⁻¹) * (∫ x₃ : ℝ, (1 + x₃ ^ 2)⁻¹)))
    Integrable (fun x : R3 => f1R3 t s (permR3 σ x) * schwartzFourier ψ x) volume ∧
      ‖∫ x : R3, f1R3 t s (permR3 σ x) * schwartzFourier ψ x‖ ≤ Krem := by
  intro ψ Krem
  have hσ_symm : σ.symm = σ := by
    rcases hσ_swap with rfl | rfl
    · exact Equiv.symm_swap 0 1
    · exact Equiv.symm_swap 0 2
  have hinv : ∀ x : R3, permR3 σ (permR3 σ x) = x := by
    intro x; ext i; simp only [permR3_apply]; nth_rw 1 [← hσ_symm]; rw [Equiv.symm_apply_apply]
  have hint : Integrable (fun x : R3 => f1R3 t s (permR3 σ x) * schwartzFourier ψ x) volume := by
    have hmp := volume_preserving_permR3 σ
    have hemb := (permR3 σ).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have h := (hmp.integrable_comp_emb hemb
      (g := fun x => f1R3 t s x * schwartzFourier (schwartzPerm σ ψ) x)).mpr
      (integrable_f1R3_mul_schwartzFourier ht1 (schwartzPerm σ ψ))
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Function.comp_def]; rw [schwartzFourier_perm, hinv]
  refine ⟨hint, ?_⟩
  have hbd_b2_2 : ∀ u : ℝ, ‖bumpHat b₂ u‖ ≤ Cb2 / (1 + u ^ 2) := fun u =>
    le_trans (hbd_b2 u)
      (div_le_div_of_nonneg_left hCb2 (by positivity) (by nlinarith [sq_nonneg u]))
  have hbd_b2_x : ∀ u : ℝ, |u| * ‖bumpHat b₂ u‖ ≤ Cb2 / (1 + u ^ 2) := by
    intro u
    have habs : |u| ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (|u| - 1), abs_nonneg u, sq_abs u]
    calc |u| * ‖bumpHat b₂ u‖ ≤ |u| * (Cb2 / (1 + u ^ 2) ^ 2) := by gcongr; exact hbd_b2 u
      _ ≤ (1 + u ^ 2) * (Cb2 / (1 + u ^ 2) ^ 2) := by gcongr
      _ = Cb2 / (1 + u ^ 2) := by
          have hpos : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
          field_simp [hpos]
  have hrem_int : Integrable (fun p : ℝ × ℝ × ℝ =>
      Cb1 * Cb2 * Cb2 * ((1 + p.1 ^ 2) ^ (-t) * ((1 + p.2.1 ^ 2)⁻¹ * (1 + p.2.2 ^ 2)⁻¹)))
      volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact ((integrable_one_add_sq_rpow t ht1).mul_prod
      (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq)).const_mul (Cb1 * Cb2 * Cb2)
  have hrem_val : ∫ p : ℝ × ℝ × ℝ,
      Cb1 * Cb2 * Cb2 * ((1 + p.1 ^ 2) ^ (-t) *
        ((1 + p.2.1 ^ 2)⁻¹ * (1 + p.2.2 ^ 2)⁻¹)) = Krem := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_prod_mul (fun x₁ : ℝ => (1 + x₁ ^ 2) ^ (-t))
        (fun q : ℝ × ℝ => (1 + q.1 ^ 2)⁻¹ * (1 + q.2 ^ 2)⁻¹),
      MeasureTheory.integral_prod_mul (fun x₂ : ℝ => (1 + x₂ ^ 2)⁻¹)
        (fun x₃ : ℝ => (1 + x₃ ^ 2)⁻¹)]
  have hnorm_eq : ∫ x : R3, ‖f1R3 t s (permR3 σ x) * schwartzFourier ψ x‖ =
      ∫ p : ℝ × ℝ × ℝ,
        ‖f1R3 t s (permR3 σ (mkR3 p.1 p.2.1 p.2.2)) *
          schwartzFourier ψ (mkR3 p.1 p.2.1 p.2.2)‖ := by
    have h := volume_preserving_eR3.integral_comp eR3.measurableEmbedding
      (fun p : ℝ × ℝ × ℝ =>
        ‖f1R3 t s (permR3 σ (mkR3 p.1 p.2.1 p.2.2)) *
          schwartzFourier ψ (mkR3 p.1 p.2.1 p.2.2)‖)
    rw [← h]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [eR3_apply]; rw [mkR3_eta]
  calc ‖∫ x : R3, f1R3 t s (permR3 σ x) * schwartzFourier ψ x‖
      ≤ ∫ x : R3, ‖f1R3 t s (permR3 σ x) * schwartzFourier ψ x‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ p : ℝ × ℝ × ℝ,
          ‖f1R3 t s (permR3 σ (mkR3 p.1 p.2.1 p.2.2)) *
            schwartzFourier ψ (mkR3 p.1 p.2.1 p.2.2)‖ := hnorm_eq
    _ ≤ ∫ p : ℝ × ℝ × ℝ,
          Cb1 * Cb2 * Cb2 * ((1 + p.1 ^ 2) ^ (-t) * ((1 + p.2.1 ^ 2)⁻¹ * (1 + p.2.2 ^ 2)⁻¹)) := by
        refine MeasureTheory.integral_mono
          ((integrable_R3_iff _).mp hint.norm) hrem_int (fun p => ?_)
        rw [norm_mul, schwartzFourier_prodBump, norm_mul, norm_mul]
        have hPge : 1 + p.1 ^ 2 ≤ rawP p.1 p.2.1 p.2.2 := by
          rw [rawP_eq_quad]
          nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2,
            mul_nonneg (sq_nonneg p.1) (sq_nonneg p.2.1)]
        have hPrpow : (rawP p.1 p.2.1 p.2.2) ^ (-t) ≤ (1 + p.1 ^ 2) ^ (-t) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hPge (by linarith)
        have hb1_le : ‖bumpHat b₁ (lam * p.1)‖ ≤ Cb1 := by
          calc ‖bumpHat b₁ (lam * p.1)‖ ≤ Cb1 / (1 + (lam * p.1) ^ 2) := hbd_b1 _
            _ ≤ Cb1 / 1 := div_le_div_of_nonneg_left hCb1 zero_lt_one
                  (by nlinarith [sq_nonneg (lam * p.1)])
            _ = Cb1 := div_one _
        rcases hσ_swap with rfl | rfl
        · have hf2 : ‖f1R3 t s (permR3 swap01 (mkR3 p.1 p.2.1 p.2.2))‖ =
              |p.2.1| * (rawP p.1 p.2.1 p.2.2) ^ (-t) := by
            have h0 : permR3 swap01 (mkR3 p.1 p.2.1 p.2.2) 0 = p.2.1 := by
              simp [permR3_apply, swap01]
            have h1 : permR3 swap01 (mkR3 p.1 p.2.1 p.2.2) 1 = p.1 := by simp [permR3_apply, swap01]
            have h2 : permR3 swap01 (mkR3 p.1 p.2.1 p.2.2) 2 = p.2.2 := by
              simp [permR3_apply, swap01, Equiv.swap_apply_of_ne_of_ne]
            have hraw : rawP p.2.1 p.1 p.2.2 = rawP p.1 p.2.1 p.2.2 := by unfold rawP; ring
            unfold f1R3; rw [h0, h1, h2, norm_f1Raw, hraw]
          rw [hf2]
          have hx2 := hbd_b2_x p.2.1
          have hx3 := hbd_b2_2 p.2.2
          calc |p.2.1| * (rawP p.1 p.2.1 p.2.2) ^ (-t) *
                (‖bumpHat b₁ (lam * p.1)‖ * ‖bumpHat b₂ p.2.1‖ * ‖bumpHat b₂ p.2.2‖)
              = (rawP p.1 p.2.1 p.2.2) ^ (-t) * ‖bumpHat b₁ (lam * p.1)‖ *
                  (|p.2.1| * ‖bumpHat b₂ p.2.1‖) * ‖bumpHat b₂ p.2.2‖ := by ring
            _ ≤ (1 + p.1 ^ 2) ^ (-t) * Cb1 * (Cb2 / (1 + p.2.1 ^ 2)) * (Cb2 / (1 + p.2.2 ^ 2)) := by
                  gcongr
            _ = Cb1 * Cb2 * Cb2 * ((1 + p.1 ^ 2) ^ (-t) *
                  ((1 + p.2.1 ^ 2)⁻¹ * (1 + p.2.2 ^ 2)⁻¹)) := by
                  rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        · have hf3 : ‖f1R3 t s (permR3 swap02 (mkR3 p.1 p.2.1 p.2.2))‖ =
              |p.2.2| * (rawP p.1 p.2.1 p.2.2) ^ (-t) := by
            have h0 : permR3 swap02 (mkR3 p.1 p.2.1 p.2.2) 0 = p.2.2 := by
              simp [permR3_apply, swap02]
            have h1 : permR3 swap02 (mkR3 p.1 p.2.1 p.2.2) 1 = p.2.1 := by
              simp [permR3_apply, swap02, Equiv.swap_apply_of_ne_of_ne]
            have h2 : permR3 swap02 (mkR3 p.1 p.2.1 p.2.2) 2 = p.1 := by simp [permR3_apply, swap02]
            have hraw : rawP p.2.2 p.2.1 p.1 = rawP p.1 p.2.1 p.2.2 := by unfold rawP; ring
            unfold f1R3; rw [h0, h1, h2, norm_f1Raw, hraw]
          rw [hf3]
          have hx2 := hbd_b2_2 p.2.1
          have hx3 := hbd_b2_x p.2.2
          calc |p.2.2| * (rawP p.1 p.2.1 p.2.2) ^ (-t) *
                (‖bumpHat b₁ (lam * p.1)‖ * ‖bumpHat b₂ p.2.1‖ * ‖bumpHat b₂ p.2.2‖)
              = (rawP p.1 p.2.1 p.2.2) ^ (-t) * ‖bumpHat b₁ (lam * p.1)‖ *
                  ‖bumpHat b₂ p.2.1‖ * (|p.2.2| * ‖bumpHat b₂ p.2.2‖) := by ring
            _ ≤ (1 + p.1 ^ 2) ^ (-t) * Cb1 * (Cb2 / (1 + p.2.1 ^ 2)) * (Cb2 / (1 + p.2.2 ^ 2)) := by
                  gcongr
            _ = Cb1 * Cb2 * Cb2 * ((1 + p.1 ^ 2) ^ (-t) *
                  ((1 + p.2.1 ^ 2)⁻¹ * (1 + p.2.2 ^ 2)⁻¹)) := by
                  rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    _ = Krem := hrem_val

/-- Scaled polynomial `Q(lam, u, x₂, x₃) = u²(1+x₂²+x₃²) + lam²(1+x₂²)(1+x₃²)`. -/
def scaledQ (lam u x₂ x₃ : ℝ) : ℝ :=
  u ^ 2 * (1 + x₂ ^ 2 + x₃ ^ 2) + lam ^ 2 * (1 + x₂ ^ 2) * (1 + x₃ ^ 2)

lemma scaledQ_pos {lam : ℝ} (hlam : 0 < lam) (u x₂ x₃ : ℝ) : 0 < scaledQ lam u x₂ x₃ := by
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  unfold scaledQ
  nlinarith [sq_nonneg u, sq_nonneg x₂, sq_nonneg x₃,
    mul_nonneg (sq_nonneg u) (sq_nonneg x₂),
    mul_nonneg (sq_nonneg u) (sq_nonneg x₃),
    mul_nonneg (sq_nonneg x₂) (sq_nonneg x₃)]

/-- Step 3a of necessity: rescaling identity for Term 1 (`f1`). -/
lemma necessity_term1_eq {t s c : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1)
    {b₁ : ContDiffBump (3 / 4 : ℝ)} {b₂ : ContDiffBump c}
    (hb₁ : b₁.rOut ≤ 1 / 8) (hc1 : 0 < c - b₂.rOut) (hc2 : c + b₂.rOut < 1 / 3)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 4) :
    ((lam : ℝ) : ℂ) ^ (2 + 2 * zExp t s) *
        (∫ x : R3, f1R3 t s x * schwartzFourier (prodBumpSchwartz b₁ b₂ hb₁ hc1 hc2 hlam hlam1) x) =
      ∫ p : ℝ × ℝ × ℝ,
        (p.1 : ℂ) * ((scaledQ lam p.1 p.2.1 p.2.2 : ℝ) : ℂ) ^ (zExp t s) *
          (bumpHat b₁ p.1 * bumpHat b₂ p.2.1 * bumpHat b₂ p.2.2)
        ∂(volume.prod (volume.prod volume)) := by
  set ψ := prodBumpSchwartz b₁ b₂ hb₁ hc1 hc2 hlam hlam1
  set z : ℂ := zExp t s
  obtain ⟨Cb1, hCb1, hbd_b1⟩ := bumpHat_decay b₁
  obtain ⟨Cb2, hCb2, hbd_b2⟩ := bumpHat_decay b₂
  have hint1 := integrable_f1R3_mul_schwartzFourier (t := t) (s := s) ht1 ψ
  rw [integral_R3_eq_iterated _ hint1]
  have hp1 : Integrable (fun p : ℝ × (ℝ × ℝ) =>
      f1R3 t s (mkR3 p.1 p.2.1 p.2.2) * schwartzFourier ψ (mkR3 p.1 p.2.1 p.2.2))
      (volume.prod (volume.prod volume)) := by
    rw [← Measure.volume_eq_prod, ← Measure.volume_eq_prod]
    exact (integrable_R3_iff _).mp hint1
  have hprod_eq : (∫ x₁ : ℝ, ∫ x₂ : ℝ, ∫ x₃ : ℝ,
      f1R3 t s (mkR3 x₁ x₂ x₃) * schwartzFourier ψ (mkR3 x₁ x₂ x₃)) =
      ∫ x₁ : ℝ, (∫ q : ℝ × ℝ,
        f1R3 t s (mkR3 x₁ q.1 q.2) * schwartzFourier ψ (mkR3 x₁ q.1 q.2)
        ∂(volume.prod volume)) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hp1.prod_right_ae] with x₁ hx₁
    exact (MeasureTheory.integral_prod _ hx₁).symm
  rw [hprod_eq]
  have hscale := MeasureTheory.Measure.integral_comp_mul_left
    (g := fun u : ℝ => ∫ q : ℝ × ℝ,
      f1R3 t s (mkR3 (lam⁻¹ * u) q.1 q.2) * schwartzFourier ψ (mkR3 (lam⁻¹ * u) q.1 q.2)
      ∂(volume.prod volume)) lam
  have habs : |lam⁻¹| = lam⁻¹ := abs_of_pos (inv_pos.mpr hlam)
  rw [habs, Complex.real_smul] at hscale
  have hlhs_congr : (∫ x₁ : ℝ, ∫ q : ℝ × ℝ,
      f1R3 t s (mkR3 x₁ q.1 q.2) * schwartzFourier ψ (mkR3 x₁ q.1 q.2)
      ∂(volume.prod volume)) =
      ∫ x₁ : ℝ, ∫ q : ℝ × ℝ,
        f1R3 t s (mkR3 (lam⁻¹ * (lam * x₁)) q.1 q.2) *
          schwartzFourier ψ (mkR3 (lam⁻¹ * (lam * x₁)) q.1 q.2)
        ∂(volume.prod volume) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x₁ => ?_)
    dsimp only
    rw [inv_mul_cancel_left₀ hlam.ne']
  rw [hlhs_congr, hscale, ← mul_assoc, ← MeasureTheory.integral_const_mul]
  have hpQ : Integrable (fun p : ℝ × (ℝ × ℝ) =>
      (p.1 : ℂ) * ((scaledQ lam p.1 p.2.1 p.2.2 : ℝ) : ℂ) ^ z *
        (bumpHat b₁ p.1 * bumpHat b₂ p.2.1 * bumpHat b₂ p.2.2))
      (volume.prod (volume.prod volume)) := by
    have hdom : Integrable (fun p : ℝ × ℝ × ℝ =>
        Cb1 * Cb2 * Cb2 *
          ((|p.1| ^ (1 - 2 * t) * (1 + p.1 ^ 2)⁻¹) *
            ((1 + p.2.1 ^ 2)⁻¹ * (1 + p.2.2 ^ 2)⁻¹)))
        (volume.prod (volume.prod volume)) :=
      ((integrable_abs_rpow_mul_inv_gen (by linarith) (by linarith)).mul_prod
        (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq)).const_mul (Cb1 * Cb2 * Cb2)
    have hQc : Continuous (fun p : ℝ × ℝ × ℝ => scaledQ lam p.1 p.2.1 p.2.2) := by
      unfold scaledQ
      exact ((continuous_fst.pow 2).mul
        ((continuous_const.add ((continuous_fst.comp continuous_snd).pow 2)).add
          ((continuous_snd.comp continuous_snd).pow 2))).add
        ((continuous_const.mul
            (continuous_const.add ((continuous_fst.comp continuous_snd).pow 2))).mul
          (continuous_const.add ((continuous_snd.comp continuous_snd).pow 2)))
    have hc : Continuous (fun p : ℝ × ℝ × ℝ =>
        (p.1 : ℂ) * ((scaledQ lam p.1 p.2.1 p.2.2 : ℝ) : ℂ) ^ z *
          (bumpHat b₁ p.1 * bumpHat b₂ p.2.1 * bumpHat b₂ p.2.2)) :=
      ((Complex.continuous_ofReal.comp continuous_fst).mul
        ((Complex.continuous_ofReal.comp hQc).cpow continuous_const
          (fun p => Complex.ofReal_mem_slitPlane.mpr (scaledQ_pos hlam p.1 p.2.1 p.2.2)))).mul
        ((((continuous_bumpHat b₁).comp continuous_fst).mul
          ((continuous_bumpHat b₂).comp (continuous_fst.comp continuous_snd))).mul
          ((continuous_bumpHat b₂).comp (continuous_snd.comp continuous_snd)))
    refine hdom.mono' hc.aestronglyMeasurable ?_
    have hae0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by rw [ae_iff]; simp
    have hae : ∀ᵐ p : ℝ × ℝ × ℝ ∂(volume.prod (volume.prod volume)), p.1 ≠ 0 :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hae0
    filter_upwards [hae] with p hp0
    have hu_pos : 0 < |p.1| := abs_pos.mpr hp0
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (scaledQ_pos hlam p.1 p.2.1 p.2.2)]
    have hzre : z.re = -t := by simp [z, zExp]
    rw [hzre]
    have hQge : |p.1| ^ 2 ≤ scaledQ lam p.1 p.2.1 p.2.2 := by
      simp only [scaledQ, sq_abs]
      have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2,
        mul_nonneg (sq_nonneg p.1) (sq_nonneg p.2.1),
        mul_nonneg (sq_nonneg p.1) (sq_nonneg p.2.2),
        mul_nonneg (sq_nonneg p.2.1) (sq_nonneg p.2.2)]
    have hQrpow : (scaledQ lam p.1 p.2.1 p.2.2) ^ (-t) ≤ |p.1| ^ (-2 * t) := by
      calc (scaledQ lam p.1 p.2.1 p.2.2) ^ (-t) ≤ (|p.1| ^ 2) ^ (-t) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hu_pos) hQge (by linarith)
        _ = |p.1| ^ (-2 * t) := by
            rw [← Real.rpow_natCast |p.1| 2, ← Real.rpow_mul hu_pos.le]; congr 1; ring
    have hpow1 : |p.1| * |p.1| ^ (-2 * t) = |p.1| ^ (1 - 2 * t) := by
      calc |p.1| * |p.1| ^ (-2 * t) = |p.1| ^ (1 : ℝ) * |p.1| ^ (-2 * t) := by rw [Real.rpow_one]
        _ = |p.1| ^ (1 + (-2 * t)) := (Real.rpow_add hu_pos _ _).symm
        _ = |p.1| ^ (1 - 2 * t) := by ring_nf
    calc |p.1| * (scaledQ lam p.1 p.2.1 p.2.2) ^ (-t) *
          (‖bumpHat b₁ p.1‖ * ‖bumpHat b₂ p.2.1‖ * ‖bumpHat b₂ p.2.2‖)
        ≤ (|p.1| * |p.1| ^ (-2 * t)) *
            ((Cb1 / (1 + p.1 ^ 2)) * (Cb2 / (1 + p.2.1 ^ 2)) * (Cb2 / (1 + p.2.2 ^ 2))) := by
            gcongr
            · exact hbd_b1 p.1
            · exact hbd_b2 p.2.1
            · exact hbd_b2 p.2.2
      _ = Cb1 * Cb2 * Cb2 *
            ((|p.1| ^ (1 - 2 * t) * (1 + p.1 ^ 2)⁻¹) *
              ((1 + p.2.1 ^ 2)⁻¹ * (1 + p.2.2 ^ 2)⁻¹)) := by
            rw [hpow1, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [MeasureTheory.integral_prod _ hpQ]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  dsimp only
  rw [schwartzFourier_prodBump]
  have hlamu : lam * (lam⁻¹ * u) = u := mul_inv_cancel_left₀ hlam.ne' u
  rw [hlamu]
  have hraw_eq : rawP (lam⁻¹ * u) q.1 q.2 = scaledQ lam u q.1 q.2 / lam ^ 2 := by
    unfold rawP scaledQ
    field_simp [hlam.ne']
    ring
  have hcpow_eq : ((rawP (lam⁻¹ * u) q.1 q.2 : ℝ) : ℂ) ^ z =
      ((scaledQ lam u q.1 q.2 : ℝ) : ℂ) ^ z * ((lam : ℝ) : ℂ) ^ (-2 * z) := by
    rw [hraw_eq, cpow_div_ofReal_pos (scaledQ_pos hlam u q.1 q.2) (sq_pos_of_pos hlam) z,
      cpow_sq_ofReal_pos hlam (-z)]
    congr 2; ring
  have hlamc : ((lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hcancel : ((lam : ℝ) : ℂ) ^ (2 + 2 * z) * ((lam⁻¹ : ℝ) : ℂ) *
      ((lam⁻¹ : ℝ) : ℂ) * ((lam : ℝ) : ℂ) ^ (-2 * z) = 1 := by
    have hinv : ((lam⁻¹ : ℝ) : ℂ) = ((lam : ℝ) : ℂ) ^ (-1 : ℂ) := by
      rw [Complex.cpow_neg_one, Complex.ofReal_inv]
    rw [hinv, ← Complex.cpow_add _ _ hlamc, ← Complex.cpow_add _ _ hlamc,
      ← Complex.cpow_add _ _ hlamc]
    have h0 : 2 + 2 * z + -1 + -1 + -2 * z = 0 := by ring
    rw [h0, Complex.cpow_zero]
  unfold f1R3 f1Raw
  simp only [mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]
  rw [hcpow_eq]
  have hmul_u : ((lam⁻¹ * u : ℝ) : ℂ) = ((lam⁻¹ : ℝ) : ℂ) * (u : ℂ) := by push_cast; ring
  rw [hmul_u]
  calc ((lam : ℝ) : ℂ) ^ (2 + 2 * z) * ((lam⁻¹ : ℝ) : ℂ) *
        (((lam⁻¹ : ℝ) : ℂ) * (u : ℂ) *
          (((scaledQ lam u q.1 q.2 : ℝ) : ℂ) ^ z * ((lam : ℝ) : ℂ) ^ (-2 * z)) *
          (bumpHat b₁ u * bumpHat b₂ q.1 * bumpHat b₂ q.2))
      = (((lam : ℝ) : ℂ) ^ (2 + 2 * z) * ((lam⁻¹ : ℝ) : ℂ) *
          ((lam⁻¹ : ℝ) : ℂ) * ((lam : ℝ) : ℂ) ^ (-2 * z)) *
        ((u : ℂ) * ((scaledQ lam u q.1 q.2 : ℝ) : ℂ) ^ z *
          (bumpHat b₁ u * bumpHat b₂ q.1 * bumpHat b₂ q.2)) := by ring
    _ = (u : ℂ) * ((scaledQ lam u q.1 q.2 : ℝ) : ℂ) ^ z *
          (bumpHat b₁ u * bumpHat b₂ q.1 * bumpHat b₂ q.2) := by rw [hcancel, one_mul]

/-- Step 3b of necessity: DCT limit for Term 1 as `lam n → 0⁺`. -/
lemma necessity_term1_lim {t s c : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1)
    {b₁ : ContDiffBump (3 / 4 : ℝ)} {b₂ : ContDiffBump c}
    {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n) (hlam_lim : Tendsto lam atTop (nhds 0)) :
    Tendsto (fun n : ℕ =>
      ∫ p : ℝ × ℝ × ℝ,
        (p.1 : ℂ) * ((scaledQ (lam n) p.1 p.2.1 p.2.2 : ℝ) : ℂ) ^ (zExp t s) *
          (bumpHat b₁ p.1 * bumpHat b₂ p.2.1 * bumpHat b₂ p.2.2)
        ∂(volume.prod (volume.prod volume)))
      atTop
      (nhds ((∫ u : ℝ, (u : ℂ) * ((|u| : ℝ) : ℂ) ^ (-(2 * t : ℂ) + (2 * s : ℂ) * Complex.I) *
          bumpHat b₁ u) *
        (∫ x₂ : ℝ, ∫ x₃ : ℝ,
          ((1 + x₂ ^ 2 + x₃ ^ 2 : ℝ) : ℂ) ^ (-(t : ℂ) + (s : ℂ) * Complex.I) *
            (bumpHat b₂ x₂ * bumpHat b₂ x₃)))) := by
  set z : ℂ := zExp t s
  obtain ⟨Cb1, hCb1, hbd_b1⟩ := bumpHat_decay b₁
  obtain ⟨Cb2, hCb2, hbd_b2⟩ := bumpHat_decay b₂
  have hI2_prod : (∫ x₂ : ℝ, ∫ x₃ : ℝ,
      ((1 + x₂ ^ 2 + x₃ ^ 2 : ℝ) : ℂ) ^ (-(t : ℂ) + (s : ℂ) * Complex.I) *
        (bumpHat b₂ x₂ * bumpHat b₂ x₃)) =
      ∫ q : ℝ × ℝ,
        ((1 + q.1 ^ 2 + q.2 ^ 2 : ℝ) : ℂ) ^ (-(t : ℂ) + (s : ℂ) * Complex.I) *
          (bumpHat b₂ q.1 * bumpHat b₂ q.2) ∂(volume.prod volume) := by
    have hint_q : Integrable (fun q : ℝ × ℝ =>
        ((1 + q.1 ^ 2 + q.2 ^ 2 : ℝ) : ℂ) ^ (-(t : ℂ) + (s : ℂ) * Complex.I) *
          (bumpHat b₂ q.1 * bumpHat b₂ q.2)) (volume.prod volume) := by
      have hdom : Integrable (fun q : ℝ × ℝ =>
          Cb2 * Cb2 * ((1 + q.1 ^ 2)⁻¹ * (1 + q.2 ^ 2)⁻¹)) (volume.prod volume) :=
        (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul (Cb2 * Cb2)
      have hc : Continuous (fun q : ℝ × ℝ =>
          ((1 + q.1 ^ 2 + q.2 ^ 2 : ℝ) : ℂ) ^ (-(t : ℂ) + (s : ℂ) * Complex.I) *
            (bumpHat b₂ q.1 * bumpHat b₂ q.2)) :=
        ((Complex.continuous_ofReal.comp
          ((continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2))).cpow
          continuous_const (fun q => Complex.ofReal_mem_slitPlane.mpr
            (show 0 < 1 + q.1 ^ 2 + q.2 ^ 2 by nlinarith [sq_nonneg q.1, sq_nonneg q.2]))).mul
          (((continuous_bumpHat b₂).comp continuous_fst).mul
            ((continuous_bumpHat b₂).comp continuous_snd))
      refine hdom.mono' hc.aestronglyMeasurable ?_
      filter_upwards with q
      have hpos : 0 < 1 + q.1 ^ 2 + q.2 ^ 2 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      have hre : (-(t : ℂ) + (s : ℂ) * Complex.I).re = -t := by simp
      rw [hre]
      have hpow : (1 + q.1 ^ 2 + q.2 ^ 2) ^ (-t) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg q.1, sq_nonneg q.2])
          (by linarith)
      calc (1 + q.1 ^ 2 + q.2 ^ 2) ^ (-t) * (‖bumpHat b₂ q.1‖ * ‖bumpHat b₂ q.2‖)
          ≤ 1 * ((Cb2 / (1 + q.1 ^ 2)) * (Cb2 / (1 + q.2 ^ 2))) := by
              gcongr
              · exact hbd_b2 q.1
              · exact hbd_b2 q.2
        _ = Cb2 * Cb2 * ((1 + q.1 ^ 2)⁻¹ * (1 + q.2 ^ 2)⁻¹) := by
              rw [one_mul, div_eq_mul_inv, div_eq_mul_inv]; ring
    exact (MeasureTheory.integral_prod _ hint_q).symm
  rw [hI2_prod, ← MeasureTheory.integral_prod_mul
    (fun u : ℝ => (u : ℂ) * ((|u| : ℝ) : ℂ) ^ (-(2 * t : ℂ) + (2 * s : ℂ) * Complex.I) *
      bumpHat b₁ u)
    (fun q : ℝ × ℝ => ((1 + q.1 ^ 2 + q.2 ^ 2 : ℝ) : ℂ) ^ (-(t : ℂ) + (s : ℂ) * Complex.I) *
      (bumpHat b₂ q.1 * bumpHat b₂ q.2))]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun p : ℝ × ℝ × ℝ => Cb1 * Cb2 * Cb2 *
      ((|p.1| ^ (1 - 2 * t) * (1 + p.1 ^ 2)⁻¹) * ((1 + p.2.1 ^ 2)⁻¹ * (1 + p.2.2 ^ 2)⁻¹)))
    ?_
    (((integrable_abs_rpow_mul_inv_gen (by linarith) (by linarith)).mul_prod
      (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq)).const_mul (Cb1 * Cb2 * Cb2))
    ?_ ?_
  · intro n
    have hQc : Continuous (fun p : ℝ × ℝ × ℝ => scaledQ (lam n) p.1 p.2.1 p.2.2) := by
      unfold scaledQ
      exact ((continuous_fst.pow 2).mul
        ((continuous_const.add ((continuous_fst.comp continuous_snd).pow 2)).add
          ((continuous_snd.comp continuous_snd).pow 2))).add
        ((continuous_const.mul
            (continuous_const.add ((continuous_fst.comp continuous_snd).pow 2))).mul
          (continuous_const.add ((continuous_snd.comp continuous_snd).pow 2)))
    exact (((Complex.continuous_ofReal.comp continuous_fst).mul
      ((Complex.continuous_ofReal.comp hQc).cpow continuous_const
        (fun p => Complex.ofReal_mem_slitPlane.mpr (scaledQ_pos (hlam_pos n) p.1 p.2.1 p.2.2)))).mul
      ((((continuous_bumpHat b₁).comp continuous_fst).mul
        ((continuous_bumpHat b₂).comp (continuous_fst.comp continuous_snd))).mul
        ((continuous_bumpHat b₂).comp (continuous_snd.comp continuous_snd)))).aestronglyMeasurable
  · intro n
    have hae0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by rw [ae_iff]; simp
    have hae : ∀ᵐ p : ℝ × ℝ × ℝ ∂(volume.prod (volume.prod volume)), p.1 ≠ 0 :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hae0
    filter_upwards [hae] with p hp0
    have hu_pos : 0 < |p.1| := abs_pos.mpr hp0
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (scaledQ_pos (hlam_pos n) p.1 p.2.1 p.2.2)]
    have hzre : z.re = -t := by simp [z, zExp]
    rw [hzre]
    have hQge : |p.1| ^ 2 ≤ scaledQ (lam n) p.1 p.2.1 p.2.2 := by
      simp only [scaledQ, sq_abs]
      have hlam2 : 0 ≤ (lam n) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2,
        mul_nonneg (sq_nonneg p.1) (sq_nonneg p.2.1),
        mul_nonneg (sq_nonneg p.1) (sq_nonneg p.2.2),
        mul_nonneg (sq_nonneg p.2.1) (sq_nonneg p.2.2)]
    have hQrpow : (scaledQ (lam n) p.1 p.2.1 p.2.2) ^ (-t) ≤ |p.1| ^ (-2 * t) := by
      calc (scaledQ (lam n) p.1 p.2.1 p.2.2) ^ (-t) ≤ (|p.1| ^ 2) ^ (-t) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hu_pos) hQge (by linarith)
        _ = |p.1| ^ (-2 * t) := by
            rw [← Real.rpow_natCast |p.1| 2, ← Real.rpow_mul hu_pos.le]; congr 1; ring
    have hpow1 : |p.1| * |p.1| ^ (-2 * t) = |p.1| ^ (1 - 2 * t) := by
      calc |p.1| * |p.1| ^ (-2 * t) = |p.1| ^ (1 : ℝ) * |p.1| ^ (-2 * t) := by rw [Real.rpow_one]
        _ = |p.1| ^ (1 + (-2 * t)) := (Real.rpow_add hu_pos _ _).symm
        _ = |p.1| ^ (1 - 2 * t) := by ring_nf
    calc |p.1| * (scaledQ (lam n) p.1 p.2.1 p.2.2) ^ (-t) *
          (‖bumpHat b₁ p.1‖ * ‖bumpHat b₂ p.2.1‖ * ‖bumpHat b₂ p.2.2‖)
        ≤ (|p.1| * |p.1| ^ (-2 * t)) *
            ((Cb1 / (1 + p.1 ^ 2)) * (Cb2 / (1 + p.2.1 ^ 2)) * (Cb2 / (1 + p.2.2 ^ 2))) := by
            gcongr
            · exact hbd_b1 p.1
            · exact hbd_b2 p.2.1
            · exact hbd_b2 p.2.2
      _ = Cb1 * Cb2 * Cb2 *
            ((|p.1| ^ (1 - 2 * t) * (1 + p.1 ^ 2)⁻¹) *
              ((1 + p.2.1 ^ 2)⁻¹ * (1 + p.2.2 ^ 2)⁻¹)) := by
            rw [hpow1, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
  · have hae0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by rw [ae_iff]; simp
    have hae : ∀ᵐ p : ℝ × ℝ × ℝ ∂(volume.prod (volume.prod volume)), p.1 ≠ 0 :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hae0
    filter_upwards [hae] with p hp0
    have hu_pos : 0 < |p.1| := abs_pos.mpr hp0
    have hlim_pos : 0 < p.1 ^ 2 * (1 + p.2.1 ^ 2 + p.2.2 ^ 2) :=
      mul_pos (sq_pos_of_ne_zero hp0) (by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2])
    have hQ_lim : Tendsto (fun n => ((scaledQ (lam n) p.1 p.2.1 p.2.2 : ℝ) : ℂ)) atTop
        (nhds ((p.1 ^ 2 * (1 + p.2.1 ^ 2 + p.2.2 ^ 2) : ℝ) : ℂ)) := by
      have hr : Tendsto (fun n => scaledQ (lam n) p.1 p.2.1 p.2.2) atTop
          (nhds (p.1 ^ 2 * (1 + p.2.1 ^ 2 + p.2.2 ^ 2))) := by
        unfold scaledQ
        have h0 : Tendsto (fun n => (lam n) ^ 2 * (1 + p.2.1 ^ 2) * (1 + p.2.2 ^ 2)) atTop
            (nhds 0) := by
          have hsq : Tendsto (fun n => (lam n) ^ 2) atTop (nhds 0) := by
            simpa using hlam_lim.pow 2
          simpa using (hsq.mul_const (1 + p.2.1 ^ 2)).mul_const (1 + p.2.2 ^ 2)
        simpa [add_zero] using tendsto_const_nhds.add h0
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hr
    have hcp_lim : Tendsto (fun n => ((scaledQ (lam n) p.1 p.2.1 p.2.2 : ℝ) : ℂ) ^ z) atTop
        (nhds (((p.1 ^ 2 * (1 + p.2.1 ^ 2 + p.2.2 ^ 2) : ℝ) : ℂ) ^ z)) :=
      (((hasDerivAt_id _).cpow_const
        (Complex.ofReal_mem_slitPlane.mpr hlim_pos)).continuousAt).tendsto.comp hQ_lim
    have hsplit_pow : ((p.1 ^ 2 * (1 + p.2.1 ^ 2 + p.2.2 ^ 2) : ℝ) : ℂ) ^ z =
        ((|p.1| : ℝ) : ℂ) ^ (-(2 * t : ℂ) + (2 * s : ℂ) * Complex.I) *
          ((1 + p.2.1 ^ 2 + p.2.2 ^ 2 : ℝ) : ℂ) ^ (-(t : ℂ) + (s : ℂ) * Complex.I) := by
      have hp1sq : p.1 ^ 2 = |p.1| ^ 2 := (sq_abs p.1).symm
      rw [hp1sq, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (sq_nonneg _)
          (by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2]),
        cpow_sq_ofReal_pos hu_pos z]
      have h2z : 2 * z = -(2 * t : ℂ) + (2 * s : ℂ) * Complex.I := by simp only [z, zExp]; ring
      have hz : z = -(t : ℂ) + (s : ℂ) * Complex.I := rfl
      rw [h2z, hz]
    have htot := (hcp_lim.const_mul (p.1 : ℂ)).mul_const
      (bumpHat b₁ p.1 * bumpHat b₂ p.2.1 * bumpHat b₂ p.2.2)
    rw [hsplit_pow] at htot
    have hring : (p.1 : ℂ) *
          (((|p.1| : ℝ) : ℂ) ^ (-(2 * t : ℂ) + (2 * s : ℂ) * Complex.I) *
            ((1 + p.2.1 ^ 2 + p.2.2 ^ 2 : ℝ) : ℂ) ^ (-(t : ℂ) + (s : ℂ) * Complex.I)) *
          (bumpHat b₁ p.1 * bumpHat b₂ p.2.1 * bumpHat b₂ p.2.2) =
        ((p.1 : ℂ) * ((|p.1| : ℝ) : ℂ) ^ (-(2 * t : ℂ) + (2 * s : ℂ) * Complex.I) *
          bumpHat b₁ p.1) *
        (((1 + p.2.1 ^ 2 + p.2.2 ^ 2 : ℝ) : ℂ) ^ (-(t : ℂ) + (s : ℂ) * Complex.I) *
          (bumpHat b₂ p.2.1 * bumpHat b₂ p.2.2)) := by ring
    rwa [hring] at htot

/-- Necessity of `2 - 2t ≤ σ₁` from the pointwise bound on `‖g ξ‖`. -/
lemma necessity_sigma1 {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1)
    {g : R3 → ℂ} (hg : RepresentsDistFourier t s g)
    {σ₁ σ₂ σ₃ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hσ₃ : 0 ≤ σ₃)
    {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ ξ : R3, ‖ξ‖ < 1 → ξ 0 ≠ 0 → ξ 1 ≠ 0 → ξ 2 ≠ 0 →
      ‖g ξ‖ ≤ C * |ξ 0| ^ (-σ₁) * |ξ 1| ^ (-σ₂) * |ξ 2| ^ (-σ₃)) :
    2 - 2 * t ≤ σ₁ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨b₁, hb₁_r, hI₁_ne⟩ := exists_chi_nonzero (s := s) ht1 ht2
  obtain ⟨c, b₂, hc_sub, hc_add, hI₂_ne⟩ := exists_phi_nonzero (s := s) ht1 ht2
  set I₁ : ℂ := ∫ u : ℝ, (u : ℂ) * ((|u| : ℝ) : ℂ) ^ (-(2 * t : ℂ) + (2 * s : ℂ) * Complex.I) *
    bumpHat b₁ u
  set I₂ : ℂ := ∫ x₂ : ℝ, ∫ x₃ : ℝ,
    ((1 + x₂ ^ 2 + x₃ ^ 2 : ℝ) : ℂ) ^ (-(t : ℂ) + (s : ℂ) * Complex.I) *
      (bumpHat b₂ x₂ * bumpHat b₂ x₃)
  have hI_pos : 0 < ‖I₁ * I₂‖ := norm_pos_iff.mpr (mul_ne_zero hI₁_ne hI₂_ne)
  set lam : ℕ → ℝ := fun n => ((n : ℝ) + 4)⁻¹
  have hlam_pos : ∀ n, 0 < lam n := fun n => by positivity
  have hlam_le : ∀ n, lam n ≤ 1 / 4 := by
    intro n; simp only [lam]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlam_lim : Tendsto lam atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  let ψ : ℕ → SchwartzMap R3 ℂ := fun n =>
    prodBumpSchwartz b₁ b₂ hb₁_r hc_sub hc_add (hlam_pos n) (hlam_le n)
  obtain ⟨Cb1, hCb1, hbd_b1⟩ := bumpHat_decay b₁
  obtain ⟨Cb2, hCb2, hbd_b2⟩ := bumpHat_decay4 b₂
  set Krem : ℝ := Cb1 * Cb2 * Cb2 *
    ((∫ x₁ : ℝ, (1 + x₁ ^ 2) ^ (-t)) *
      ((∫ x₂ : ℝ, (1 + x₂ ^ 2)⁻¹) * (∫ x₃ : ℝ, (1 + x₃ ^ 2)⁻¹)))
  set KupMb : ℝ := C * (1 / 2 : ℝ) ^ (-σ₁) * (c - b₂.rOut) ^ (-σ₂) * (c - b₂.rOut) ^ (-σ₃) *
    ((∫ u : ℝ, b₁ u) * (∫ ξ₁ : ℝ, b₂ ξ₁) * (∫ ξ₂ : ℝ, b₂ ξ₂))
  set z : ℂ := zExp t s
  have hrem2 : ∀ n, Integrable (fun x : R3 =>
        f1R3 t s (permR3 swap01 x) * schwartzFourier (ψ n) x) volume ∧
      ‖∫ x : R3, f1R3 t s (permR3 swap01 x) * schwartzFourier (ψ n) x‖ ≤ Krem := fun n =>
    necessity_rem_bound ht1 hb₁_r hc_sub hc_add hCb1 hCb2 hbd_b1 hbd_b2 (hlam_pos n) (hlam_le n)
      swap01 (Or.inl rfl)
  have hrem3 : ∀ n, Integrable (fun x : R3 =>
        f1R3 t s (permR3 swap02 x) * schwartzFourier (ψ n) x) volume ∧
      ‖∫ x : R3, f1R3 t s (permR3 swap02 x) * schwartzFourier (ψ n) x‖ ≤ Krem := fun n =>
    necessity_rem_bound ht1 hb₁_r hc_sub hc_add hCb1 hCb2 hbd_b1 hbd_b2 (hlam_pos n) (hlam_le n)
      swap02 (Or.inr rfl)
  have hterm1_lim : Tendsto (fun n : ℕ =>
      ((lam n : ℝ) : ℂ) ^ (2 + 2 * z) * (∫ x : R3, f1R3 t s x * schwartzFourier (ψ n) x))
      atTop (nhds (I₁ * I₂)) := by
    have hfun : (fun n : ℕ =>
        ((lam n : ℝ) : ℂ) ^ (2 + 2 * z) * (∫ x : R3, f1R3 t s x * schwartzFourier (ψ n) x)) =
        fun n : ℕ => ∫ p : ℝ × ℝ × ℝ,
          (p.1 : ℂ) * ((scaledQ (lam n) p.1 p.2.1 p.2.2 : ℝ) : ℂ) ^ z *
            (bumpHat b₁ p.1 * bumpHat b₂ p.2.1 * bumpHat b₂ p.2.2)
          ∂(volume.prod (volume.prod volume)) :=
      funext fun n => necessity_term1_eq ht1 ht2 hb₁_r hc_sub hc_add (hlam_pos n) (hlam_le n)
    rw [hfun]
    exact necessity_term1_lim ht1 ht2 hlam_pos hlam_lim
  have hnorm_scale : ∀ n : ℕ, ‖((lam n : ℝ) : ℂ) ^ (2 + 2 * z)‖ = (lam n) ^ (2 - 2 * t) := by
    intro n
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hlam_pos n)]
    congr 1; simp [z, zExp]; ring
  have hlow_lim : Tendsto (fun n : ℕ =>
      (lam n) ^ (2 - 2 * t) * ‖∫ x : R3, targetF t s x * schwartzFourier (ψ n) x‖)
      atTop (nhds ‖I₁ * I₂‖) := by
    have hsplit_target : ∀ n : ℕ,
        ((lam n : ℝ) : ℂ) ^ (2 + 2 * z) * (∫ x : R3, targetF t s x * schwartzFourier (ψ n) x) =
        ((lam n : ℝ) : ℂ) ^ (2 + 2 * z) * (∫ x : R3, f1R3 t s x * schwartzFourier (ψ n) x) +
        ((lam n : ℝ) : ℂ) ^ (2 + 2 * z) *
          (∫ x : R3, f1R3 t s (permR3 swap01 x) * schwartzFourier (ψ n) x) +
        ((lam n : ℝ) : ℂ) ^ (2 + 2 * z) *
          (∫ x : R3, f1R3 t s (permR3 swap02 x) * schwartzFourier (ψ n) x) := by
      intro n
      have hf1 := integrable_f1R3_mul_schwartzFourier (t := t) (s := s) ht1 (ψ n)
      have hf2 := (hrem2 n).1
      have hf3 := (hrem3 n).1
      have hf12 : Integrable (fun x : R3 =>
          f1R3 t s x * schwartzFourier (ψ n) x +
            f1R3 t s (permR3 swap01 x) * schwartzFourier (ψ n) x) volume := hf1.add hf2
      have hsum : (fun x : R3 => targetF t s x * schwartzFourier (ψ n) x) =
          fun x => (f1R3 t s x * schwartzFourier (ψ n) x +
              f1R3 t s (permR3 swap01 x) * schwartzFourier (ψ n) x) +
            f1R3 t s (permR3 swap02 x) * schwartzFourier (ψ n) x := by
        funext x; rw [targetF_eq_sum_f1]; ring
      rw [hsum, MeasureTheory.integral_add hf12 hf3, MeasureTheory.integral_add hf1 hf2]
      ring
    have hpow_zero : Tendsto (fun n : ℕ => (lam n) ^ (2 - 2 * t)) atTop (nhds 0) := by
      have hcast : Tendsto (fun n : ℕ => (n : ℝ) + 4) atTop atTop :=
        Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
      have h := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 2 - 2 * t)).comp hcast
      refine h.congr (fun n => ?_)
      dsimp only [Function.comp_def, lam]
      rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    have ht2_zero : Tendsto (fun n : ℕ =>
        ((lam n : ℝ) : ℂ) ^ (2 + 2 * z) *
          (∫ x : R3, f1R3 t s (permR3 swap01 x) * schwartzFourier (ψ n) x)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun n => (lam n) ^ (2 - 2 * t) * Krem)
        (fun _ => norm_nonneg _) (fun n => ?_) (by simpa [zero_mul] using hpow_zero.mul_const Krem)
      rw [norm_mul, hnorm_scale]
      exact mul_le_mul_of_nonneg_left (hrem2 n).2 (by positivity)
    have ht3_zero : Tendsto (fun n : ℕ =>
        ((lam n : ℝ) : ℂ) ^ (2 + 2 * z) *
          (∫ x : R3, f1R3 t s (permR3 swap02 x) * schwartzFourier (ψ n) x)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun n => (lam n) ^ (2 - 2 * t) * Krem)
        (fun _ => norm_nonneg _) (fun n => ?_) (by simpa [zero_mul] using hpow_zero.mul_const Krem)
      rw [norm_mul, hnorm_scale]
      exact mul_le_mul_of_nonneg_left (hrem3 n).2 (by positivity)
    have htot_c : Tendsto (fun n : ℕ =>
        ((lam n : ℝ) : ℂ) ^ (2 + 2 * z) * (∫ x : R3, targetF t s x * schwartzFourier (ψ n) x))
        atTop (nhds (I₁ * I₂)) := by
      simp_rw [hsplit_target]
      simpa [add_zero] using (hterm1_lim.add ht2_zero).add ht3_zero
    refine htot_c.norm.congr (fun n => ?_)
    rw [norm_mul, hnorm_scale]
  have hup_lim : Tendsto (fun n : ℕ => KupMb * (lam n) ^ (2 - 2 * t - σ₁)) atTop (nhds 0) := by
    have hcast : Tendsto (fun n : ℕ => (n : ℝ) + 4) atTop atTop :=
      Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    have h := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 2 - 2 * t - σ₁)).comp hcast
    have h1 : Tendsto (fun n : ℕ => (lam n) ^ (2 - 2 * t - σ₁)) atTop (nhds 0) := by
      refine h.congr (fun n => ?_)
      dsimp only [Function.comp_def, lam]
      rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    simpa [mul_zero] using h1.const_mul KupMb
  have hle_seq : ∀ n : ℕ,
      (lam n) ^ (2 - 2 * t) * ‖∫ x : R3, targetF t s x * schwartzFourier (ψ n) x‖ ≤
        KupMb * (lam n) ^ (2 - 2 * t - σ₁) := by
    intro n
    rw [← (hg.2 (ψ n)).2]
    have hup := necessity_upper_bound hb₁_r hc_sub hc_add hg hσ₁ hσ₂ hσ₃ hC hbd
      (hlam_pos n) (hlam_le n)
    calc (lam n) ^ (2 - 2 * t) * ‖∫ ξ : R3, g ξ * ψ n ξ‖
        ≤ (lam n) ^ (2 - 2 * t) * (KupMb * (lam n) ^ (-σ₁)) :=
          mul_le_mul_of_nonneg_left hup (by positivity)
      _ = KupMb * ((lam n) ^ (2 - 2 * t) * (lam n) ^ (-σ₁)) := by ring
      _ = KupMb * (lam n) ^ (2 - 2 * t - σ₁) := by
          rw [← Real.rpow_add (hlam_pos n), ← sub_eq_add_neg]
  have hcontra : ‖I₁ * I₂‖ ≤ 0 :=
    le_of_tendsto_of_tendsto hlow_lim hup_lim (Filter.Eventually.of_forall hle_seq)
  linarith

/-- Permutation invariance of `RepresentsDistFourier`. -/
lemma representsDistFourier_perm (σ : Equiv.Perm (Fin 3)) (hσ : σ.symm = σ)
    {t s : ℝ} {g : R3 → ℂ} (hg : RepresentsDistFourier t s g) :
    RepresentsDistFourier t s (fun ξ => g (permR3 σ ξ)) := by
  have hinv : ∀ x : R3, permR3 σ (permR3 σ x) = x := by
    intro x; ext i; simp only [permR3_apply]; nth_rw 1 [← hσ]; rw [Equiv.symm_apply_apply]
  refine ⟨?_, fun φ => ?_⟩
  · refine hg.1.comp (permR3 σ).continuous.continuousOn (fun ξ hξ => ?_)
    have hcoord : ∀ j : Fin 3, ξ j ≠ 0 := fun j => match j with
      | 0 => hξ.1
      | 1 => hξ.2.1
      | 2 => hξ.2.2
    exact ⟨by rw [permR3_apply]; exact hcoord (σ 0),
      by rw [permR3_apply]; exact hcoord (σ 1),
      by rw [permR3_apply]; exact hcoord (σ 2)⟩
  · have hmp := volume_preserving_permR3 σ
    have hemb := (permR3 σ).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have hbase := hg.2 (schwartzPerm σ φ)
    have hint : Integrable (fun ξ : R3 => g (permR3 σ ξ) * φ ξ) volume := by
      have h1 := (hmp.integrable_comp_emb hemb (g := fun ξ => g ξ * schwartzPerm σ φ ξ)).mpr hbase.1
      refine h1.congr (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only [Function.comp_def]; rw [schwartzPerm_apply, hinv]
    refine ⟨hint, ?_⟩
    have hl : ∫ ξ : R3, g (permR3 σ ξ) * φ ξ = ∫ ξ : R3, g ξ * schwartzPerm σ φ ξ := by
      have h1 := hmp.integral_comp hemb (fun ξ => g ξ * schwartzPerm σ φ ξ)
      rw [← h1]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [schwartzPerm_apply, hinv]
    have hr : ∫ x : R3, targetF t s x * schwartzFourier φ x =
        ∫ x : R3, targetF t s x * schwartzFourier (schwartzPerm σ φ) x := by
      have h2 := hmp.integral_comp hemb
        (fun x => targetF t s x * schwartzFourier (schwartzPerm σ φ) x)
      rw [← h2]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only; rw [targetF_permR3, schwartzFourier_perm, hinv]
    rw [hl, hr, hbase.2]

/-- Necessity of all three inequalities `2 - 2t ≤ σ₁, σ₂, σ₃` via permutation symmetry. -/
lemma necessity_bound {t s : ℝ} (ht1 : (1 / 2 : ℝ) < t) (ht2 : t < 1)
    {g : R3 → ℂ} (hg : RepresentsDistFourier t s g)
    {σ₁ σ₂ σ₃ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hσ₃ : 0 ≤ σ₃)
    {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ ξ : R3, ‖ξ‖ < 1 → ξ 0 ≠ 0 → ξ 1 ≠ 0 → ξ 2 ≠ 0 →
      ‖g ξ‖ ≤ C * |ξ 0| ^ (-σ₁) * |ξ 1| ^ (-σ₂) * |ξ 2| ^ (-σ₃)) :
    2 - 2 * t ≤ σ₁ ∧ 2 - 2 * t ≤ σ₂ ∧ 2 - 2 * t ≤ σ₃ := by
  refine ⟨necessity_sigma1 ht1 ht2 hg hσ₁ hσ₂ hσ₃ hC hbd, ?_, ?_⟩
  · refine necessity_sigma1 ht1 ht2
      (representsDistFourier_perm swap01 (Equiv.symm_swap 0 1) hg) hσ₂ hσ₁ hσ₃ hC ?_
    intro ξ hnorm h0 h1 h2
    have hnorm' : ‖permR3 swap01 ξ‖ < 1 := by rw [(permR3 swap01).norm_map]; exact hnorm
    have hs0 : permR3 swap01 ξ 0 = ξ 1 := by simp [permR3_apply, swap01]
    have hs1 : permR3 swap01 ξ 1 = ξ 0 := by simp [permR3_apply, swap01]
    have hs2 : permR3 swap01 ξ 2 = ξ 2 := by
      simp [permR3_apply, swap01, Equiv.swap_apply_of_ne_of_ne]
    have h := hbd (permR3 swap01 ξ) hnorm' (hs0.symm ▸ h1) (hs1.symm ▸ h0) (hs2.symm ▸ h2)
    rw [hs0, hs1, hs2] at h
    linarith
  · refine necessity_sigma1 ht1 ht2
      (representsDistFourier_perm swap02 (Equiv.symm_swap 0 2) hg) hσ₃ hσ₂ hσ₁ hC ?_
    intro ξ hnorm h0 h1 h2
    have hnorm' : ‖permR3 swap02 ξ‖ < 1 := by rw [(permR3 swap02).norm_map]; exact hnorm
    have hs0 : permR3 swap02 ξ 0 = ξ 2 := by simp [permR3_apply, swap02]
    have hs1 : permR3 swap02 ξ 1 = ξ 1 := by
      simp [permR3_apply, swap02, Equiv.swap_apply_of_ne_of_ne]
    have hs2 : permR3 swap02 ξ 2 = ξ 0 := by simp [permR3_apply, swap02]
    have h := hbd (permR3 swap02 ξ) hnorm' (hs0.symm ▸ h2) (hs1.symm ▸ h1) (hs2.symm ▸ h0)
    rw [hs0, hs1, hs2] at h
    linarith

end MO240047Proof

theorem OMA.solution : type_of% @OMA.S_mo_240047.main := by
  intro t s ht1 ht2
  refine ⟨⟨MO240047Proof.gFull t s, MO240047Proof.representsDistFourier_gFull ht1 ht2⟩, ?_⟩
  intro g hg σ₁ σ₂ σ₃ hσ₁ hσ₂ hσ₃
  constructor
  · rintro ⟨C, hC, hbd⟩
    exact MO240047Proof.necessity_bound ht1 ht2 hg hσ₁ hσ₂ hσ₃ hC hbd
  · rintro ⟨h1, h2, h3⟩
    exact MO240047Proof.sufficiency_bound ht1 ht2 hg h1 h2 h3
