import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1

-- Step Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Kakeya.kakeya_3d.R1.H2.R1.H2.R1
-- Credit: @ordinarybob

/-!
# Bourgain discretization for the 3D Kakeya problem

We prove `OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1.H2`: if a set `S ⊆ ℝ³` has Hausdorff dimension
`dimH S < 3` and contains unit segments with directions in a spherical cap of positive
`2`-dimensional Hausdorff measure, then there exists `ε > 0` such that for every `η > 0` and
`δ₀ > 0`, arbitrarily small dyadic scales `δ < δ₀` admit a `δ`-separated direction set `V` and
measurable `δ`-tube shadings `Y v` of volume at least `δ ^ η * δ ^ 2` whose union has volume
strictly smaller than `δ ^ ε * |V| * δ ^ 2`.
-/

namespace KakeyaH2Proof

open MeasureTheory Metric Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma e3_norm_sq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private lemma e3_inner (x y : E3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

private def mkE3 (a b c : ℝ) : E3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a, b, c]

@[simp] private lemma mkE3_zero (a b c : ℝ) : mkE3 a b c 0 = a := rfl
@[simp] private lemma mkE3_one (a b c : ℝ) : mkE3 a b c 1 = b := rfl
@[simp] private lemma mkE3_two (a b c : ℝ) : mkE3 a b c 2 = c := rfl

private lemma exists_orthonormal_frame (v : E3) (hv : ‖v‖ = 1) :
    ∃ w₁ w₂ : E3, ‖w₁‖ = 1 ∧ ‖w₂‖ = 1 ∧
      ⟪v, w₁⟫ = 0 ∧ ⟪v, w₂⟫ = 0 ∧ ⟪w₁, w₂⟫ = 0 := by
  have hvsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have := e3_norm_sq v
    rw [hv, one_pow] at this
    exact this.symm
  by_cases hxy : v 0 ^ 2 + v 1 ^ 2 = 0
  · have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    refine ⟨mkE3 1 0 0, mkE3 0 1 0, ?_, ?_, ?_, ?_, ?_⟩
    · have h : ‖mkE3 1 0 0‖ ^ 2 = 1 := by rw [e3_norm_sq]; simp
      nlinarith [norm_nonneg (mkE3 1 0 0)]
    · have h : ‖mkE3 0 1 0‖ ^ 2 = 1 := by rw [e3_norm_sq]; simp
      nlinarith [norm_nonneg (mkE3 0 1 0)]
    · rw [e3_inner]; simp [hv0, hv1]
    · rw [e3_inner]; simp [hv0, hv1]
    · rw [e3_inner]; simp
  · have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hxy)
    set r : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr_sq : r ^ 2 = v 0 ^ 2 + v 1 ^ 2 := Real.sq_sqrt hpos.le
    let w₁ : E3 := mkE3 (-v 1 / r) (v 0 / r) 0
    let w₂ : E3 := mkE3 (-v 0 * v 2 / r) (-v 1 * v 2 / r) r
    refine ⟨w₁, w₂, ?_, ?_, ?_, ?_, ?_⟩
    · have h : ‖w₁‖ ^ 2 = 1 := by
        rw [e3_norm_sq]
        simp only [w₁, mkE3_zero, mkE3_one, mkE3_two]
        field_simp [hr_ne]
        nlinarith [hr_sq]
      nlinarith [norm_nonneg w₁]
    · have h : ‖w₂‖ ^ 2 = 1 := by
        rw [e3_norm_sq]
        simp only [w₂, mkE3_zero, mkE3_one, mkE3_two]
        field_simp [hr_ne]
        nlinarith [hr_sq, hvsq]
      nlinarith [norm_nonneg w₂]
    · rw [e3_inner]
      simp only [w₁, mkE3_zero, mkE3_one, mkE3_two]
      field_simp [hr_ne]
      ring
    · rw [e3_inner]
      simp only [w₂, mkE3_zero, mkE3_one, mkE3_two]
      field_simp [hr_ne]
      linear_combination v 2 * hr_sq
    · rw [e3_inner]
      simp only [w₁, w₂, mkE3_zero, mkE3_one, mkE3_two]
      field_simp [hr_ne]
      ring

private lemma lin_comb_norm_sq {v w₁ w₂ : E3}
    (hv : ‖v‖ = 1) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (h01 : ⟪v, w₁⟫ = 0) (h02 : ⟪v, w₂⟫ = 0) (h12 : ⟪w₁, w₂⟫ = 0)
    (a b c : ℝ) :
    ‖a • v + b • w₁ + c • w₂‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  have h10 : ⟪w₁, v⟫ = 0 := by rw [real_inner_comm]; exact h01
  have h20 : ⟪w₂, v⟫ = 0 := by rw [real_inner_comm]; exact h02
  have h21 : ⟪w₂, w₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial, h01, h02, h12, h10, h20, h21, real_inner_self_eq_norm_sq,
    hv, hw₁, hw₂]
  ring

private noncomputable def frameEquiv {v w₁ w₂ : E3}
    (hv : ‖v‖ = 1) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (h01 : ⟪v, w₁⟫ = 0) (h02 : ⟪v, w₂⟫ = 0) (h12 : ⟪w₁, w₂⟫ = 0) :
    E3 ≃ₗᵢ[ℝ] E3 := by
  let L : E3 →ₗ[ℝ] E3 :=
    { toFun := fun z => z 0 • v + z 1 • w₁ + z 2 • w₂
      map_add' := fun x y => by
        simp only [PiLp.add_apply, add_smul]
        abel
      map_smul' := fun r x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  have hnorm : ∀ z : E3, ‖L z‖ = ‖z‖ := by
    intro z
    have hsq : ‖L z‖ ^ 2 = ‖z‖ ^ 2 := by
      change ‖z 0 • v + z 1 • w₁ + z 2 • w₂‖ ^ 2 = ‖z‖ ^ 2
      rw [lin_comb_norm_sq hv hw₁ hw₂ h01 h02 h12, e3_norm_sq]
    nlinarith [norm_nonneg (L z), norm_nonneg z]
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have h0 : ‖z‖ = 0 := by rw [← hnorm z, hz, norm_zero]
    exact norm_eq_zero.mp h0
  have hsurj : Function.Surjective L :=
    LinearMap.injective_iff_surjective.mp hinj
  exact { toLinearEquiv := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩, norm_map' := hnorm }

private lemma frameEquiv_apply {v w₁ w₂ : E3}
    (hv : ‖v‖ = 1) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (h01 : ⟪v, w₁⟫ = 0) (h02 : ⟪v, w₂⟫ = 0) (h12 : ⟪w₁, w₂⟫ = 0) (z : E3) :
    frameEquiv hv hw₁ hw₂ h01 h02 h12 z = z 0 • v + z 1 • w₁ + z 2 • w₂ := rfl

private lemma frame_expand {v w₁ w₂ : E3}
    (hv : ‖v‖ = 1) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (h01 : ⟪v, w₁⟫ = 0) (h02 : ⟪v, w₂⟫ = 0) (h12 : ⟪w₁, w₂⟫ = 0) (x : E3) :
    x = ⟪x, v⟫ • v + ⟪x, w₁⟫ • w₁ + ⟪x, w₂⟫ • w₂ := by
  let e := frameEquiv hv hw₁ hw₂ h01 h02 h12
  obtain ⟨z, rfl⟩ := e.surjective x
  rw [frameEquiv_apply]
  have h10 : ⟪w₁, v⟫ = 0 := by rw [real_inner_comm]; exact h01
  have h20 : ⟪w₂, v⟫ = 0 := by rw [real_inner_comm]; exact h02
  have h21 : ⟪w₂, w₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have hz0 : ⟪z 0 • v + z 1 • w₁ + z 2 • w₂, v⟫ = z 0 := by
    simp only [inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
      hv, h10, h20]
    ring
  have hz1 : ⟪z 0 • v + z 1 • w₁ + z 2 • w₂, w₁⟫ = z 1 := by
    simp only [inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
      hw₁, h01, h21]
    ring
  have hz2 : ⟪z 0 • v + z 1 • w₁ + z 2 • w₂, w₂⟫ = z 2 := by
    simp only [inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
      hw₂, h02, h12]
    ring
  rw [hz0, hz1, hz2]

private noncomputable def clampHalf (x : ℝ) : ℝ := max (-(1 / 2 : ℝ)) (min (1 / 2 : ℝ) x)

private lemma clampHalf_bounds (x : ℝ) : -(1 / 2 : ℝ) ≤ clampHalf x ∧ clampHalf x ≤ 1 / 2 := by
  unfold clampHalf
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

private lemma clampHalf_eq_self {x : ℝ} (hx : |x| ≤ 1 / 2) : clampHalf x = x := by
  unfold clampHalf
  have h1 : -(1 / 2 : ℝ) ≤ x := neg_le_of_abs_le hx
  have h2 : x ≤ 1 / 2 := le_of_abs_le hx
  rw [min_eq_right h2, max_eq_right h1]

private lemma abs_clampHalf_sub (x y : ℝ) : |clampHalf x - clampHalf y| ≤ |x - y| := by
  unfold clampHalf
  rcases le_total x (1 / 2) with hx1 | hx1 <;> rcases le_total y (1 / 2) with hy1 | hy1 <;>
    rcases le_total (-(1 / 2)) x with hx2 | hx2 <;> rcases le_total (-(1 / 2)) y with hy2 | hy2 <;>
    simp only [min_eq_right, min_eq_left, max_eq_right, max_eq_left,
      hx1, hy1, hx2, hy2, le_trans (by norm_num : -(1/2 : ℝ) ≤ 1/2) le_rfl] <;>
    rw [abs_le] <;>
    constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]

private lemma cap_ball_hausdorff_le {u : E3} (hu : ‖u‖ = 1) (v : E3) {δ : ℝ} (hδ : 0 < δ) :
    Measure.hausdorffMeasure (2 : ℝ)
      (({w : E3 | ‖w‖ = 1 ∧ w ∈ Metric.closedBall u (1 / 10 : ℝ)} : Set E3) ∩
        Metric.closedBall v δ) ≤
    ENNReal.ofReal (36 * δ ^ 2) := by
  obtain ⟨e₁, e₂, he₁, he₂, hu1, hu2, h12⟩ := exists_orthonormal_frame u hu
  let ψ : (Fin 2 → ℝ) → E3 := fun p =>
    Real.sqrt (1 - clampHalf (p 0) ^ 2 - clampHalf (p 1) ^ 2) • u +
      clampHalf (p 0) • e₁ + clampHalf (p 1) • e₂
  have hlip : LipschitzWith 3 ψ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro p q
    set a0 := clampHalf (p 0)
    set a1 := clampHalf (p 1)
    set b0 := clampHalf (q 0)
    set b1 := clampHalf (q 1)
    have ha0 := clampHalf_bounds (p 0)
    have ha1 := clampHalf_bounds (p 1)
    have hb0 := clampHalf_bounds (q 0)
    have hb1 := clampHalf_bounds (q 1)
    have ha_rad : (1 / 4 : ℝ) ≤ 1 - a0 ^ 2 - a1 ^ 2 := by nlinarith
    have hb_rad : (1 / 4 : ℝ) ≤ 1 - b0 ^ 2 - b1 ^ 2 := by nlinarith
    set za := Real.sqrt (1 - a0 ^ 2 - a1 ^ 2)
    set zb := Real.sqrt (1 - b0 ^ 2 - b1 ^ 2)
    have hza : 1 / 2 ≤ za := by
      have : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← this]
      exact Real.sqrt_le_sqrt ha_rad
    have hzb : 1 / 2 ≤ zb := by
      have : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← this]
      exact Real.sqrt_le_sqrt hb_rad
    have hza_sq : za ^ 2 = 1 - a0 ^ 2 - a1 ^ 2 := Real.sq_sqrt (by linarith)
    have hzb_sq : zb ^ 2 = 1 - b0 ^ 2 - b1 ^ 2 := Real.sq_sqrt (by linarith)
    have hd0 : |a0 - b0| ≤ dist p q :=
      (abs_clampHalf_sub (p 0) (q 0)).trans (by simpa [Real.dist_eq] using dist_le_pi_dist p q 0)
    have hd1 : |a1 - b1| ≤ dist p q :=
      (abs_clampHalf_sub (p 1) (q 1)).trans (by simpa [Real.dist_eq] using dist_le_pi_dist p q 1)
    have hz_diff : |za - zb| ≤ 2 * dist p q := by
      have hprod : |za - zb| * (za + zb) = |(b0 - a0) * (b0 + a0) + (b1 - a1) * (b1 + a1)| := by
        rw [← abs_of_pos (by linarith : 0 < za + zb), ← abs_mul]
        congr 1
        nlinarith [hza_sq, hzb_sq]
      have hba0 : |b0 + a0| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have hba1 : |b1 + a1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have hub : |za - zb| * (za + zb) ≤ 2 * dist p q := by
        calc
          |za - zb| * (za + zb)
            = |(b0 - a0) * (b0 + a0) + (b1 - a1) * (b1 + a1)| := hprod
          _ ≤ |(b0 - a0) * (b0 + a0)| + |(b1 - a1) * (b1 + a1)| := abs_add_le _ _
          _ = |a0 - b0| * |b0 + a0| + |a1 - b1| * |b1 + a1| := by
              rw [abs_mul, abs_mul, abs_sub_comm b0 a0, abs_sub_comm b1 a1]
          _ ≤ dist p q * 1 + dist p q * 1 := by
              gcongr
          _ = 2 * dist p q := by ring
      nlinarith [abs_nonneg (za - zb)]
    have hdiff : ψ p - ψ q = (za - zb) • u + (a0 - b0) • e₁ + (a1 - b1) • e₂ := by
      simp only [ψ, sub_smul]
      abel
    have hnsq : dist (ψ p) (ψ q) ^ 2 ≤ (3 * dist p q) ^ 2 := by
      rw [dist_eq_norm, hdiff, lin_comb_norm_sq hu he₁ he₂ hu1 hu2 h12]
      have h1 : (za - zb) ^ 2 ≤ (2 * dist p q) ^ 2 := by
        rw [← sq_abs (za - zb), sq, sq]
        exact mul_le_mul hz_diff hz_diff (abs_nonneg _) (mul_nonneg (by norm_num) dist_nonneg)
      have h2 : (a0 - b0) ^ 2 ≤ dist p q ^ 2 := by
        rw [← sq_abs (a0 - b0), sq, sq]
        exact mul_le_mul hd0 hd0 (abs_nonneg _) dist_nonneg
      have h3 : (a1 - b1) ^ 2 ≤ dist p q ^ 2 := by
        rw [← sq_abs (a1 - b1), sq, sq]
        exact mul_le_mul hd1 hd1 (abs_nonneg _) dist_nonneg
      have hsq_nn : 0 ≤ dist p q ^ 2 := sq_nonneg (dist p q)
      linarith
    have hle_dist : dist (ψ p) (ψ q) ≤ 3 * dist p q := by
      have h := Real.sqrt_le_sqrt hnsq
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (mul_nonneg (by norm_num) dist_nonneg)] at h
    exact hle_dist
  let pv : Fin 2 → ℝ := ![⟪v, e₁⟫, ⟪v, e₂⟫]
  let box : Set (Fin 2 → ℝ) := Set.univ.pi (fun i => Set.Icc (pv i - δ) (pv i + δ))
  have hsub : ({w : E3 | ‖w‖ = 1 ∧ w ∈ Metric.closedBall u (1 / 10 : ℝ)} ∩
      Metric.closedBall v δ) ⊆ ψ '' box := by
    rintro w ⟨⟨hw_norm, hw_cap⟩, hw_ball⟩
    let p : Fin 2 → ℝ := ![⟪w, e₁⟫, ⟪w, e₂⟫]
    have hw_exp : w = ⟪w, u⟫ • u + ⟪w, e₁⟫ • e₁ + ⟪w, e₂⟫ • e₂ :=
      frame_expand hu he₁ he₂ hu1 hu2 h12 w
    have hwu_sub : w - u = (⟪w, u⟫ - 1) • u + ⟪w, e₁⟫ • e₁ + ⟪w, e₂⟫ • e₂ := by
      conv_lhs => rw [hw_exp]
      rw [sub_smul, one_smul]
      abel
    have hcap_sq : (⟪w, u⟫ - 1) ^ 2 + ⟪w, e₁⟫ ^ 2 + ⟪w, e₂⟫ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
      have hd : ‖w - u‖ ≤ 1 / 10 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw_cap
      have hsq : ‖w - u‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by nlinarith [norm_nonneg (w - u)]
      rwa [hwu_sub, lin_comb_norm_sq hu he₁ he₂ hu1 hu2 h12] at hsq
    have hw_sq : ⟪w, u⟫ ^ 2 + ⟪w, e₁⟫ ^ 2 + ⟪w, e₂⟫ ^ 2 = 1 := by
      have h := congrArg (fun x : E3 => ‖x‖ ^ 2) hw_exp
      rw [hw_norm, one_pow, lin_comb_norm_sq hu he₁ he₂ hu1 hu2 h12] at h
      exact h.symm
    have hp0_abs : |p 0| ≤ 1 / 2 := by
      change |⟪w, e₁⟫| ≤ 1 / 2
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (⟪w, u⟫ - 1), sq_nonneg ⟪w, e₂⟫]
    have hp1_abs : |p 1| ≤ 1 / 2 := by
      change |⟪w, e₂⟫| ≤ 1 / 2
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (⟪w, u⟫ - 1), sq_nonneg ⟪w, e₁⟫]
    have hwu_nonneg : 0 ≤ ⟪w, u⟫ := by
      nlinarith [sq_nonneg ⟪w, e₁⟫, sq_nonneg ⟪w, e₂⟫]
    have hψp : ψ p = w := by
      simp only [ψ, clampHalf_eq_self hp0_abs, clampHalf_eq_self hp1_abs]
      change Real.sqrt (1 - ⟪w, e₁⟫ ^ 2 - ⟪w, e₂⟫ ^ 2) • u + ⟪w, e₁⟫ • e₁ + ⟪w, e₂⟫ • e₂ = w
      have hsqrt : Real.sqrt (1 - ⟪w, e₁⟫ ^ 2 - ⟪w, e₂⟫ ^ 2) = ⟪w, u⟫ := by
        rw [show 1 - ⟪w, e₁⟫ ^ 2 - ⟪w, e₂⟫ ^ 2 = ⟪w, u⟫ ^ 2 by linarith,
          Real.sqrt_sq hwu_nonneg]
      rw [hsqrt]
      exact hw_exp.symm
    have hp_mem : p ∈ box := by
      intro i _
      have hwv : ‖w - v‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw_ball
      fin_cases i
      · change ⟪w, e₁⟫ ∈ Set.Icc (⟪v, e₁⟫ - δ) (⟪v, e₁⟫ + δ)
        rw [Set.mem_Icc]
        have hcs : |⟪w, e₁⟫ - ⟪v, e₁⟫| ≤ δ := by
          rw [← inner_sub_left]
          calc
            |⟪w - v, e₁⟫| ≤ ‖w - v‖ * ‖e₁‖ := abs_real_inner_le_norm _ _
            _ = ‖w - v‖ := by rw [he₁, mul_one]
            _ ≤ δ := hwv
        rw [abs_le] at hcs
        constructor <;> linarith
      · change ⟪w, e₂⟫ ∈ Set.Icc (⟪v, e₂⟫ - δ) (⟪v, e₂⟫ + δ)
        rw [Set.mem_Icc]
        have hcs : |⟪w, e₂⟫ - ⟪v, e₂⟫| ≤ δ := by
          rw [← inner_sub_left]
          calc
            |⟪w - v, e₂⟫| ≤ ‖w - v‖ * ‖e₂‖ := abs_real_inner_le_norm _ _
            _ = ‖w - v‖ := by rw [he₂, mul_one]
            _ ≤ δ := hwv
        rw [abs_le] at hcs
        constructor <;> linarith
    exact ⟨p, hp_mem, hψp⟩
  have hpi : (Measure.hausdorffMeasure (2 : ℝ) : Measure (Fin 2 → ℝ)) = volume := by
    have h := MeasureTheory.hausdorffMeasure_pi_real (ι := Fin 2)
    simpa using h
  have hvol_box : volume box = ENNReal.ofReal (4 * δ ^ 2) := by
    change Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))
      (Set.univ.pi (fun i => Set.Icc (pv i - δ) (pv i + δ))) = ENNReal.ofReal (4 * δ ^ 2)
    rw [Measure.pi_pi]
    simp only [Fin.prod_univ_two, Real.volume_Icc,
      show ∀ x : ℝ, (x + δ) - (x - δ) = 2 * δ by intro x; ring]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  calc
    Measure.hausdorffMeasure (2 : ℝ)
        (({w : E3 | ‖w‖ = 1 ∧ w ∈ Metric.closedBall u (1 / 10 : ℝ)} : Set E3) ∩
          Metric.closedBall v δ)
      ≤ Measure.hausdorffMeasure (2 : ℝ) (ψ '' box) := measure_mono hsub
    _ ≤ ((3 : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) * Measure.hausdorffMeasure (2 : ℝ) box :=
        hlip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) box
    _ = ((3 : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) * ENNReal.ofReal (4 * δ ^ 2) := by rw [hpi, hvol_box]
    _ = ENNReal.ofReal (36 * δ ^ 2) := by
        have h3 : ((3 : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal 9 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
          norm_num
        rw [h3, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

private lemma volume_e3_cube (c : E3) {r : ℝ} (hr : 0 ≤ r) :
    volume ({x : E3 | ∀ i : Fin 3, x i ∈ Set.Icc (c i - r) (c i + r)}) =
      ENNReal.ofReal ((2 * r) ^ 3) := by
  let e : E3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  let box : Set (Fin 3 → ℝ) := Set.univ.pi (fun i => Set.Icc (c i - r) (c i + r))
  have hpre : e ⁻¹' box =
      {x : E3 | ∀ i : Fin 3, x i ∈ Set.Icc (c i - r) (c i + r)} := by
    ext x
    simp only [box, e, Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq]
    rfl
  rw [← hpre, hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet]
  change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))
    (Set.univ.pi (fun i => Set.Icc (c i - r) (c i + r))) = ENNReal.ofReal ((2 * r) ^ 3)
  rw [Measure.pi_pi]
  simp only [Fin.prod_univ_three, Real.volume_Icc,
    show ∀ x : ℝ, (x + r) - (x - r) = 2 * r by intro x; ring]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private lemma volume_closedBall_e3_le (c : E3) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall c r) ≤ ENNReal.ofReal ((2 * r) ^ 3) := by
  rw [← volume_e3_cube c hr]
  apply measure_mono
  intro x hx i
  have hd : ‖x - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hi : |x i - c i| ≤ r := by
    have h1 : |x i - c i| ≤ ‖x - c‖ := by
      have := PiLp.norm_apply_le (x - c) i
      simpa [Real.norm_eq_abs] using this
    exact h1.trans hd
  rw [Set.mem_Icc]
  rw [abs_le] at hi
  constructor <;> linarith

private lemma volume_ball_e3_ge (c : E3) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal ((r / 2) ^ 3) ≤ volume (Metric.ball c r) := by
  have hle : ENNReal.ofReal ((2 * (r / 4)) ^ 3) = ENNReal.ofReal ((r / 2) ^ 3) := by
    congr 1; ring
  rw [← hle, ← volume_e3_cube c (by positivity)]
  apply measure_mono
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm]
  have hsq : ‖x - c‖ ^ 2 < r ^ 2 := by
    rw [e3_norm_sq]
    have h0 : (x 0 - c 0) ^ 2 ≤ (r / 4) ^ 2 := by
      have := hx 0; rw [Set.mem_Icc] at this; nlinarith
    have h1 : (x 1 - c 1) ^ 2 ≤ (r / 4) ^ 2 := by
      have := hx 1; rw [Set.mem_Icc] at this; nlinarith
    have h2 : (x 2 - c 2) ^ 2 ≤ (r / 4) ^ 2 := by
      have := hx 2; rw [Set.mem_Icc] at this; nlinarith
    simp only [PiLp.sub_apply]
    nlinarith
  nlinarith [norm_nonneg (x - c)]

private lemma exists_maximal_separated {u : E3} {A : Set E3}
    (hA : A ⊆ Metric.closedBall u (1 / 10 : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : Finset E3, (∀ v ∈ V, v ∈ A) ∧
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) ∧
      A ⊆ ⋃ v ∈ V, Metric.closedBall v δ := by
  classical
  have hcard_bound : ∃ N : ℕ, ∀ V : Finset E3, (∀ v ∈ V, v ∈ A) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) → V.card ≤ N := by
    let N : ℕ := Nat.ceil ((2 * (1 + δ)) ^ 3 / (δ / 4) ^ 3)
    refine ⟨N, fun V hVA hVsep => ?_⟩
    have hdisj : Set.PairwiseDisjoint (V : Set E3) (fun v => Metric.ball v (δ / 2)) := by
      intro v hv w hw hvw
      rw [Function.onFun, Set.disjoint_left]
      intro x hxv hxw
      rw [Metric.mem_ball] at hxv hxw
      have htri : dist v w < δ := by
        calc
          dist v w ≤ dist v x + dist x w := dist_triangle v x w
          _ = dist x v + dist x w := by rw [dist_comm]
          _ < δ / 2 + δ / 2 := add_lt_add hxv hxw
          _ = δ := by ring
      have hsep := hVsep v hv w hw hvw
      rw [dist_eq_norm] at htri
      linarith
    have hsub_big : (⋃ v ∈ V, Metric.ball v (δ / 2)) ⊆ Metric.closedBall u (1 + δ) := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨v, hv, hxv⟩ := hx
      rw [Metric.mem_closedBall]
      have hvu : dist v u ≤ 1 / 10 := hA (hVA v hv)
      rw [Metric.mem_ball] at hxv
      calc
        dist x u ≤ dist x v + dist v u := dist_triangle x v u
        _ ≤ δ / 2 + 1 / 10 := by linarith
        _ ≤ 1 + δ := by linarith
    have hvol_sum :
        (V.card : ℝ≥0∞) * ENNReal.ofReal ((δ / 4) ^ 3) ≤
          ENNReal.ofReal ((2 * (1 + δ)) ^ 3) := by
      calc
        (V.card : ℝ≥0∞) * ENNReal.ofReal ((δ / 4) ^ 3)
          = ∑ _v ∈ V, ENNReal.ofReal (((δ / 2) / 2) ^ 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              congr 2; ring
        _ ≤ ∑ v ∈ V, volume (Metric.ball v (δ / 2)) :=
              Finset.sum_le_sum fun v _ => volume_ball_e3_ge v (by positivity)
        _ = volume (⋃ v ∈ V, Metric.ball v (δ / 2)) :=
              (measure_biUnion_finset hdisj fun v _ => measurableSet_ball).symm
        _ ≤ volume (Metric.closedBall u (1 + δ)) := measure_mono hsub_big
        _ ≤ ENNReal.ofReal ((2 * (1 + δ)) ^ 3) := volume_closedBall_e3_le u (by positivity)
    have hreal : (V.card : ℝ) * (δ / 4) ^ 3 ≤ (2 * (1 + δ)) ^ 3 := by
      have h1 : ENNReal.ofReal ((V.card : ℝ) * (δ / 4) ^ 3) ≤
          ENNReal.ofReal ((2 * (1 + δ)) ^ 3) := by
        rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    have hdiv : (V.card : ℝ) ≤ (2 * (1 + δ)) ^ 3 / (δ / 4) ^ 3 :=
      (le_div_iff₀ (by positivity)).mpr hreal
    exact_mod_cast hdiv.trans (Nat.le_ceil _)
  obtain ⟨N, hN⟩ := hcard_bound
  let P (k : ℕ) : Prop := ∃ V : Finset E3, (∀ v ∈ V, v ∈ A) ∧
    (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) ∧ V.card = k
  let S_cards : Finset ℕ := (Finset.range (N + 1)).filter P
  have h0_mem : 0 ∈ S_cards := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos N), ⟨∅, ?_, ?_, rfl⟩⟩
    · intro v hv; simp at hv
    · intro v hv; simp at hv
  let m := S_cards.max' ⟨0, h0_mem⟩
  have hm_mem : m ∈ S_cards := S_cards.max'_mem ⟨0, h0_mem⟩
  obtain ⟨V, hVA, hVsep, hVcard⟩ := (Finset.mem_filter.mp hm_mem).2
  refine ⟨V, hVA, hVsep, ?_⟩
  intro x hx
  by_contra hnot
  simp only [Set.mem_iUnion, Metric.mem_closedBall, not_exists, not_le] at hnot
  have hx_notV : x ∉ V := fun hxV => by
    have := hnot x hxV
    rw [dist_self] at this
    linarith
  let V' := insert x V
  have hV'A : ∀ v ∈ V', v ∈ A := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvV
    · exact hx
    · exact hVA v hvV
  have hV'sep : ∀ v ∈ V', ∀ w ∈ V', v ≠ w → δ ≤ ‖v - w‖ := by
    intro v hv w hw hvw
    rcases Finset.mem_insert.mp hv with rfl | hvV <;>
      rcases Finset.mem_insert.mp hw with rfl | hwV
    · exact absurd rfl hvw
    · exact le_of_lt (by simpa [dist_eq_norm] using hnot w hwV)
    · rw [norm_sub_rev]
      exact le_of_lt (by simpa [dist_eq_norm] using hnot v hvV)
    · exact hVsep v hvV w hwV hvw
  have hV'card : V'.card = m + 1 := by
    rw [Finset.card_insert_of_notMem hx_notV, hVcard]
  have hle_N : m + 1 ≤ N := by
    rw [← hV'card]
    exact hN V' hV'A hV'sep
  have hm1_mem : m + 1 ∈ S_cards :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle_N),
      ⟨V', hV'A, hV'sep, hV'card⟩⟩
  have hle_m : m + 1 ≤ m := S_cards.le_max' (m + 1) hm1_mem
  omega

private lemma volume_tube_shading {v w₁ w₂ : E3}
    (hv : ‖v‖ = 1) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (h01 : ⟪v, w₁⟫ = 0) (h02 : ⟪v, w₂⟫ = 0) (h12 : ⟪w₁, w₂⟫ = 0)
    (a : E3) {A : Set ℝ} (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 < δ) :
    let e := frameEquiv hv hw₁ hw₂ h01 h02 h12
    let box : Set E3 := {z : E3 | z 0 ∈ A ∧ z 1 ∈ Set.Icc (-(δ / 4)) (δ / 4) ∧
      z 2 ∈ Set.Icc (-(δ / 4)) (δ / 4)}
    let Y : Set E3 := (fun z => a + e z) '' box
    MeasurableSet Y ∧ volume Y = volume A * ENNReal.ofReal ((δ / 2) ^ 2) := by
  let e := frameEquiv hv hw₁ hw₂ h01 h02 h12
  let box : Set E3 := {z : E3 | z 0 ∈ A ∧ z 1 ∈ Set.Icc (-(δ / 4)) (δ / 4) ∧
    z 2 ∈ Set.Icc (-(δ / 4)) (δ / 4)}
  let Φ : E3 ≃ᵐ E3 := e.toHomeomorph.toMeasurableEquiv.trans (Homeomorph.addLeft a).toMeasurableEquiv
  have hΦ_eq : (fun z => a + e z) = Φ := rfl
  have hΦ_mp : MeasurePreserving Φ volume volume :=
    (measurePreserving_add_left volume a).comp e.measurePreserving
  let Bpi : Set (Fin 3 → ℝ) :=
    Set.univ.pi (fun i : Fin 3 => match i with
      | 0 => A
      | 1 => Set.Icc (-(δ / 4)) (δ / 4)
      | 2 => Set.Icc (-(δ / 4)) (δ / 4))
  have hBpi_meas : MeasurableSet Bpi := by
    refine MeasurableSet.univ_pi fun i => ?_
    fin_cases i
    · exact hA
    · exact measurableSet_Icc
    · exact measurableSet_Icc
  let eLp : E3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hbox_eq : box = eLp ⁻¹' Bpi := by
    ext z
    simp only [box, Bpi, eLp, Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq]
    constructor
    · intro ⟨h0, h1, h2⟩ i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · intro h
      exact ⟨h 0, h 1, h 2⟩
  have hbox_meas : MeasurableSet box :=
    hbox_eq ▸ eLp.measurable hBpi_meas
  have hY_meas : MeasurableSet ((fun z => a + e z) '' box) := by
    rw [hΦ_eq]
    exact Φ.measurableSet_image.mpr hbox_meas
  have hmp_eucl : MeasurePreserving eLp volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hvol_box : volume box = volume A * ENNReal.ofReal ((δ / 2) ^ 2) := by
    rw [hbox_eq, hmp_eucl.measure_preimage hBpi_meas.nullMeasurableSet]
    change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) Bpi = _
    dsimp [Bpi]
    rw [Measure.pi_pi]
    simp only [Fin.prod_univ_three, Real.volume_Icc]
    have hlen : δ / 4 - -(δ / 4) = δ / 2 := by ring
    rw [hlen, mul_assoc, ← ENNReal.ofReal_mul (by positivity), sq]
  have hvol_Y : volume ((fun z => a + e z) '' box) = volume box := by
    rw [hΦ_eq]
    have hpre : Φ ⁻¹' (Φ '' box) = box := Set.preimage_image_eq box Φ.injective
    rw [← hΦ_mp.measure_preimage_emb Φ.measurableEmbedding, hpre]
  exact ⟨hY_meas, hvol_Y.trans hvol_box⟩

private lemma hausdorffMeasure_zero_of_dimH_lt_aux {S : Set E3} {t : ℝ}
    (ht : 0 < t) (hdim : dimH S < ENNReal.ofReal t) :
    Measure.hausdorffMeasure t S = 0 := by
  have h := hausdorffMeasure_of_dimH_lt hdim
  rwa [Real.coe_toNNReal t ht.le] at h

private lemma exists_ball_cover_of_hausdorff_zero {S : Set E3} {t : ℝ} (ht : 0 < t)
    (hzero : Measure.hausdorffMeasure t S = 0) {α : ℝ} (hα : 0 < α) {k₀ : ℕ}
    (hα_small : (α / 4) ^ (1 / t) ≤ (2 : ℝ)⁻¹ ^ (k₀ + 1)) :
    ∃ (x : ℕ → E3) (ρ : ℕ → ℝ),
      (∀ n, 0 < ρ n ∧ ρ n ≤ (2 : ℝ)⁻¹ ^ k₀) ∧
      S ⊆ ⋃ n, Metric.closedBall (x n) (ρ n) ∧
      ∑' n, ENNReal.ofReal ((ρ n) ^ t) ≤ ENNReal.ofReal (2 ^ t * α) := by
  classical
  let r : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k₀ + 1))
  have hr_pos : 0 < r := ENNReal.ofReal_pos.mpr (by positivity)
  have hinf_zero :
      (⨅ (U : ℕ → Set E3) (_ : S ⊆ ⋃ n, U n) (_ : ∀ n, Metric.ediam (U n) ≤ r),
        ∑' n, ⨆ (_ : (U n).Nonempty), (Metric.ediam (U n)) ^ t) = 0 := by
    have hle :
        (⨅ (U : ℕ → Set E3) (_ : S ⊆ ⋃ n, U n) (_ : ∀ n, Metric.ediam (U n) ≤ r),
          ∑' n, ⨆ (_ : (U n).Nonempty), (Metric.ediam (U n)) ^ t) ≤
          Measure.hausdorffMeasure t S := by
      rw [Measure.hausdorffMeasure_apply]
      exact le_iSup₂_of_le r hr_pos le_rfl
    rw [hzero] at hle
    exact le_antisymm hle bot_le
  have hlt :
      (⨅ (U : ℕ → Set E3) (_ : S ⊆ ⋃ n, U n) (_ : ∀ n, Metric.ediam (U n) ≤ r),
        ∑' n, ⨆ (_ : (U n).Nonempty), (Metric.ediam (U n)) ^ t) < ENNReal.ofReal (α / 2) := by
    rw [hinf_zero]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  rw [iInf_lt_iff] at hlt
  obtain ⟨U, hlt⟩ := hlt
  rw [iInf_lt_iff] at hlt
  obtain ⟨hU_cov, hlt⟩ := hlt
  rw [iInf_lt_iff] at hlt
  obtain ⟨hU_diam, hU_sum_raw⟩ := hlt
  have hU_sum : (∑' n, (Metric.ediam (U n)) ^ t) < ENNReal.ofReal (α / 2) := by
    have hEq : ∀ n, (Metric.ediam (U n)) ^ t = ⨆ (_ : (U n).Nonempty), (Metric.ediam (U n)) ^ t := by
      intro n
      by_cases hne : (U n).Nonempty
      · simp [hne]
      · have hempty : U n = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        simp [hempty, ENNReal.zero_rpow_of_pos ht]
    rwa [tsum_congr hEq]
  let x : ℕ → E3 := fun n => if h : (U n).Nonempty then h.choose else 0
  let ρ : ℕ → ℝ := fun n => Metric.diam (U n) + (α / (4 * (2 : ℝ) ^ n)) ^ (1 / t)
  refine ⟨x, ρ, ?_, ?_, ?_⟩
  · intro n
    have hpow_pos : 0 < (α / (4 * (2 : ℝ) ^ n)) ^ (1 / t) := Real.rpow_pos_of_pos (by positivity) _
    have hdiam_nn : 0 ≤ Metric.diam (U n) := Metric.diam_nonneg
    have hdiam_le : Metric.diam (U n) ≤ (2 : ℝ)⁻¹ ^ (k₀ + 1) := by
      have h1 := hU_diam n
      have hne_top : Metric.ediam (U n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
      rw [Metric.diam]
      exact (ENNReal.toReal_le_of_le_ofReal (by positivity) h1)
    have hpow_le : (α / (4 * (2 : ℝ) ^ n)) ^ (1 / t) ≤ (2 : ℝ)⁻¹ ^ (k₀ + 1) := by
      have hle1 : α / (4 * (2 : ℝ) ^ n) ≤ α / 4 := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
        have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        linarith
      calc
        (α / (4 * (2 : ℝ) ^ n)) ^ (1 / t) ≤ (α / 4) ^ (1 / t) :=
          Real.rpow_le_rpow (by positivity) hle1 (by positivity)
        _ ≤ (2 : ℝ)⁻¹ ^ (k₀ + 1) := hα_small
    refine ⟨by linarith, ?_⟩
    calc
      ρ n ≤ (2 : ℝ)⁻¹ ^ (k₀ + 1) + (2 : ℝ)⁻¹ ^ (k₀ + 1) := add_le_add hdiam_le hpow_le
      _ = (2 : ℝ)⁻¹ ^ k₀ := by rw [pow_succ]; ring
  · intro y hy
    obtain ⟨n, hyn⟩ := Set.mem_iUnion.mp (hU_cov hy)
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    rw [Metric.mem_closedBall]
    have hne : (U n).Nonempty := ⟨y, hyn⟩
    have hxn : x n ∈ U n := by simp only [x, hne, ↓reduceDIte]; exact hne.choose_spec
    have hbd : Bornology.IsBounded (U n) := by
      rw [Metric.isBounded_iff_ediam_ne_top]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hU_diam n)
    have hd : dist y (x n) ≤ Metric.diam (U n) := Metric.dist_le_diam_of_mem hbd hyn hxn
    have hpow_pos : 0 < (α / (4 * (2 : ℝ) ^ n)) ^ (1 / t) := Real.rpow_pos_of_pos (by positivity) _
    linarith
  · have hterm : ∀ n : ℕ,
        ENNReal.ofReal ((ρ n) ^ t) ≤
          ENNReal.ofReal (2 ^ t) * ((Metric.ediam (U n)) ^ t +
            ENNReal.ofReal (α / (4 * (2 : ℝ) ^ n))) := by
      intro n
      have ha_nn : 0 ≤ Metric.diam (U n) := Metric.diam_nonneg
      have hb_nn : 0 ≤ (α / (4 * (2 : ℝ) ^ n)) ^ (1 / t) := by positivity
      have hne_top : Metric.ediam (U n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hU_diam n)
      have hed : Metric.ediam (U n) = ENNReal.ofReal (Metric.diam (U n)) := by
        rw [Metric.diam, ENNReal.ofReal_toReal hne_top]
      have hreal : (ρ n) ^ t ≤ 2 ^ t * (Metric.diam (U n) ^ t + α / (4 * (2 : ℝ) ^ n)) := by
        have h1 : ρ n ≤ 2 * max (Metric.diam (U n)) ((α / (4 * (2 : ℝ) ^ n)) ^ (1 / t)) := by
          dsimp [ρ]
          linarith [le_max_left (Metric.diam (U n)) ((α / (4 * (2 : ℝ) ^ n)) ^ (1 / t)),
            le_max_right (Metric.diam (U n)) ((α / (4 * (2 : ℝ) ^ n)) ^ (1 / t))]
        have hmax_nn : 0 ≤ max (Metric.diam (U n)) ((α / (4 * (2 : ℝ) ^ n)) ^ (1 / t)) :=
          le_trans ha_nn (le_max_left _ _)
        have h2 : (max (Metric.diam (U n)) ((α / (4 * (2 : ℝ) ^ n)) ^ (1 / t))) ^ t ≤
            Metric.diam (U n) ^ t + α / (4 * (2 : ℝ) ^ n) := by
          rcases le_total (Metric.diam (U n)) ((α / (4 * (2 : ℝ) ^ n)) ^ (1 / t)) with h | h
          · rw [max_eq_right h, ← Real.rpow_mul (by positivity), one_div_mul_cancel ht.ne',
              Real.rpow_one]
            linarith [Real.rpow_nonneg ha_nn t]
          · rw [max_eq_left h]
            linarith [show 0 ≤ α / (4 * (2 : ℝ) ^ n) by positivity]
        calc
          (ρ n) ^ t
            ≤ (2 * max (Metric.diam (U n)) ((α / (4 * (2 : ℝ) ^ n)) ^ (1 / t))) ^ t :=
              Real.rpow_le_rpow (by positivity) h1 ht.le
          _ = 2 ^ t * (max (Metric.diam (U n)) ((α / (4 * (2 : ℝ) ^ n)) ^ (1 / t))) ^ t :=
              Real.mul_rpow (by norm_num) hmax_nn
          _ ≤ 2 ^ t * (Metric.diam (U n) ^ t + α / (4 * (2 : ℝ) ^ n)) := by gcongr
      calc
        ENNReal.ofReal ((ρ n) ^ t)
          ≤ ENNReal.ofReal (2 ^ t * (Metric.diam (U n) ^ t + α / (4 * (2 : ℝ) ^ n))) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (2 ^ t) *
            (ENNReal.ofReal (Metric.diam (U n) ^ t) + ENNReal.ofReal (α / (4 * (2 : ℝ) ^ n))) := by
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_add (Real.rpow_nonneg ha_nn t) (by positivity)]
        _ = ENNReal.ofReal (2 ^ t) * ((Metric.ediam (U n)) ^ t +
              ENNReal.ofReal (α / (4 * (2 : ℝ) ^ n))) := by
            rw [hed, ENNReal.ofReal_rpow_of_nonneg ha_nn ht.le]
    have hgeom : (∑' n : ℕ, ENNReal.ofReal (α / (4 * (2 : ℝ) ^ n))) = ENNReal.ofReal (α / 2) := by
      have hterm_eq : ∀ n : ℕ, ENNReal.ofReal (α / (4 * (2 : ℝ) ^ n)) =
          ENNReal.ofReal (α / 4) * (ENNReal.ofReal (1 / 2 : ℝ)) ^ n := by
        intro n
        rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [one_div_pow]
        ring
      simp_rw [hterm_eq]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2 : ℝ) = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
        norm_num
      rw [hsub, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; norm_num; ring
    calc
      ∑' n, ENNReal.ofReal ((ρ n) ^ t)
        ≤ ∑' n, ENNReal.ofReal (2 ^ t) *
            ((Metric.ediam (U n)) ^ t + ENNReal.ofReal (α / (4 * (2 : ℝ) ^ n))) :=
          ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (2 ^ t) *
            ((∑' n, (Metric.ediam (U n)) ^ t) + ∑' n, ENNReal.ofReal (α / (4 * (2 : ℝ) ^ n))) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
      _ ≤ ENNReal.ofReal (2 ^ t) * (ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2)) := by
          rw [hgeom]
          gcongr
      _ = ENNReal.ofReal (2 ^ t * α) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring

private lemma tube_offset_dist_lt {v w₁ w₂ : E3}
    (hv : ‖v‖ = 1) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (h01 : ⟪v, w₁⟫ = 0) (h02 : ⟪v, w₂⟫ = 0) (h12 : ⟪w₁, w₂⟫ = 0)
    (a z : E3) {δ : ℝ} (hδ : 0 < δ)
    (hz1 : z 1 ∈ Set.Icc (-(δ / 4)) (δ / 4))
    (hz2 : z 2 ∈ Set.Icc (-(δ / 4)) (δ / 4)) :
    dist (a + frameEquiv hv hw₁ hw₂ h01 h02 h12 z) (a + z 0 • v) < δ := by
  rw [dist_eq_norm]
  have hsub : (a + frameEquiv hv hw₁ hw₂ h01 h02 h12 z) - (a + z 0 • v) =
      (0 : ℝ) • v + z 1 • w₁ + z 2 • w₂ := by
    rw [frameEquiv_apply, zero_smul, zero_add]; abel
  have hsq : ‖(a + frameEquiv hv hw₁ hw₂ h01 h02 h12 z) - (a + z 0 • v)‖ ^ 2 < δ ^ 2 := by
    rw [hsub, lin_comb_norm_sq hv hw₁ hw₂ h01 h02 h12]
    rw [Set.mem_Icc] at hz1 hz2
    have h1 : z 1 ^ 2 ≤ (δ / 4) ^ 2 := by nlinarith
    have h2 : z 2 ^ 2 ≤ (δ / 4) ^ 2 := by nlinarith
    nlinarith
  nlinarith [norm_nonneg ((a + frameEquiv hv hw₁ hw₂ h01 h02 h12 z) - (a + z 0 • v))]

theorem prove_H2 : OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1.H2 := by
  classical
  intro R u S hu hpos hdim
  set D : Set E3 :=
    {v : E3 | ‖v‖ = 1 ∧ ∃ a ∈ Metric.closedBall (0 : E3) (R : ℝ),
      affineSegment ℝ a (a + v) ⊆ S} ∩ Metric.closedBall u (1 / 10 : ℝ)
  have hdim_ne_top : dimH S ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hdim le_top)
  set d0 : ℝ := (dimH S).toReal
  have hd0_nn : 0 ≤ d0 := ENNReal.toReal_nonneg
  have hdim_eq : dimH S = ENNReal.ofReal d0 := (ENNReal.ofReal_toReal hdim_ne_top).symm
  have hd0_lt3 : d0 < 3 := by
    have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
    rw [hdim_eq, h3] at hdim
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hdim
  set t : ℝ := (d0 + 3) / 2 with ht_def
  have ht_pos : 0 < t := by linarith
  have ht_lt3 : t < 3 := by linarith
  have hdim_lt_t : dimH S < ENNReal.ofReal t := by
    rw [hdim_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr (by linarith)
  have hS_zero : Measure.hausdorffMeasure t S = 0 :=
    hausdorffMeasure_zero_of_dimH_lt_aux ht_pos hdim_lt_t
  set ε : ℝ := (3 - t) / 4 with hε_def
  have hε_pos : 0 < ε := by linarith
  refine ⟨ε, hε_pos, ?_⟩
  intro η hη δ₀ hδ₀
  obtain ⟨cD, hcD_pos, hcD_lt⟩ : ∃ cD : ℝ, 0 < cD ∧ ENNReal.ofReal cD < Measure.hausdorffMeasure (2 : ℝ) D := by
    by_cases htop : Measure.hausdorffMeasure (2 : ℝ) D = ⊤
    · exact ⟨1, by norm_num, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · have htr : 0 < (Measure.hausdorffMeasure (2 : ℝ) D).toReal := ENNReal.toReal_pos hpos.ne' htop
      refine ⟨(Measure.hausdorffMeasure (2 : ℝ) D).toReal / 2, half_pos htr, ?_⟩
      conv_rhs => rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff htr).mpr (half_lt_self htr)
  let r_eps : ℝ := (2 : ℝ)⁻¹ ^ (ε / 2)
  have hr_eps_pos : 0 < r_eps := Real.rpow_pos_of_pos (by norm_num) _
  have hr_eps_lt1 : r_eps < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  let r_eta : ℝ := (2 : ℝ)⁻¹ ^ (η / 2)
  have hr_eta_pos : 0 < r_eta := Real.rpow_pos_of_pos (by norm_num) _
  have hr_eta_lt1 : r_eta < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  obtain ⟨k1, hk1⟩ := exists_pow_lt_of_lt_one (lt_min hδ₀ (by norm_num : (0 : ℝ) < 1))
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨k2, hk2⟩ := exists_pow_lt_of_lt_one
    (lt_min (sub_pos.mpr hr_eta_lt1) (by norm_num : (0 : ℝ) < 1 / 4)) hr_eta_lt1
  let k₀ : ℕ := max k1 k2
  have hk0_lt_δ0 : (2 : ℝ)⁻¹ ^ k₀ < δ₀ := by
    calc
      (2 : ℝ)⁻¹ ^ k₀ ≤ (2 : ℝ)⁻¹ ^ k1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
      _ < min δ₀ 1 := hk1
      _ ≤ δ₀ := min_le_left _ _
  have hk0_lt1 : (2 : ℝ)⁻¹ ^ k₀ < 1 := by
    calc
      (2 : ℝ)⁻¹ ^ k₀ ≤ (2 : ℝ)⁻¹ ^ k1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
      _ < min δ₀ 1 := hk1
      _ ≤ 1 := min_le_right _ _
  have hk0_eta_lt : r_eta ^ k₀ < 1 - r_eta := by
    calc
      r_eta ^ k₀ ≤ r_eta ^ k2 := pow_le_pow_of_le_one hr_eta_pos.le hr_eta_lt1.le (le_max_right _ _)
      _ < min (1 - r_eta) (1 / 4) := hk2
      _ ≤ 1 - r_eta := min_le_left _ _
  have hk0_eta_le_quarter : r_eta ^ k₀ ≤ 1 / 4 := by
    calc
      r_eta ^ k₀ ≤ r_eta ^ k2 := pow_le_pow_of_le_one hr_eta_pos.le hr_eta_lt1.le (le_max_right _ _)
      _ ≤ min (1 - r_eta) (1 / 4) := hk2.le
      _ ≤ 1 / 4 := min_le_right _ _
  set α : ℝ := min (2 * ((2 : ℝ)⁻¹ ^ (k₀ + 1)) ^ t) (cD * (1 - r_eps) / (36 * 128 * (4 : ℝ) ^ t)) with hα_def
  have hα_pos : 0 < α := by
    refine lt_min (by positivity) (div_pos (mul_pos hcD_pos (sub_pos.mpr hr_eps_lt1)) (by positivity))
  have hα_small : (α / 4) ^ (1 / t) ≤ (2 : ℝ)⁻¹ ^ (k₀ + 1) := by
    have h1 : α / 4 ≤ ((2 : ℝ)⁻¹ ^ (k₀ + 1)) ^ t := by
      have hα_le : α ≤ 2 * ((2 : ℝ)⁻¹ ^ (k₀ + 1)) ^ t := min_le_left _ _
      have hp : (0 : ℝ) < ((2 : ℝ)⁻¹ ^ (k₀ + 1)) ^ t := by positivity
      linarith
    calc
      (α / 4) ^ (1 / t) ≤ (((2 : ℝ)⁻¹ ^ (k₀ + 1)) ^ t) ^ (1 / t) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = (2 : ℝ)⁻¹ ^ (k₀ + 1) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel ht_pos.ne', Real.rpow_one]
  have hα_bound : 64 * (4 : ℝ) ^ t * α < cD * (1 - r_eps) / 36 := by
    have hle : α ≤ cD * (1 - r_eps) / (36 * 128 * (4 : ℝ) ^ t) := min_le_right _ _
    have hpos4t : (0 : ℝ) < (4 : ℝ) ^ t := by positivity
    have hpos_rhs : 0 < cD * (1 - r_eps) / 36 :=
      div_pos (mul_pos hcD_pos (sub_pos.mpr hr_eps_lt1)) (by norm_num)
    calc
      64 * (4 : ℝ) ^ t * α
        ≤ 64 * (4 : ℝ) ^ t * (cD * (1 - r_eps) / (36 * 128 * (4 : ℝ) ^ t)) := by gcongr
      _ = (cD * (1 - r_eps) / 36) / 2 := by field_simp [hpos4t.ne']; ring
      _ < cD * (1 - r_eps) / 36 := half_lt_self hpos_rhs
  obtain ⟨x, ρ, hρ_bounds, hS_cov, hρ_sum⟩ :=
    exists_ball_cover_of_hausdorff_zero ht_pos hS_zero hα_pos hα_small
  let I : ℕ → Set ℕ := fun k => {n : ℕ | (2 : ℝ)⁻¹ ^ (k + 1) < ρ n ∧ ρ n ≤ (2 : ℝ)⁻¹ ^ k}
  have hI_fin : ∀ k : ℕ, (I k).Finite ∧
      ((I k).ncard : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ t ≤ (4 : ℝ) ^ t * α := by
    intro k
    have hfin_bound : ∀ F : Finset ℕ, (F : Set ℕ) ⊆ I k →
        (F.card : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ t ≤ (4 : ℝ) ^ t * α := by
      intro F hF
      have hsum_le : (F.card : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ t) ≤
          ENNReal.ofReal (2 ^ t * α) := by
        calc
          (F.card : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ t)
            = ∑ _n ∈ F, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + 1)) ^ t) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ n ∈ F, ENNReal.ofReal ((ρ n) ^ t) := by
                refine Finset.sum_le_sum fun n hn => ENNReal.ofReal_le_ofReal ?_
                exact Real.rpow_le_rpow (by positivity) (hF hn).1.le ht_pos.le
          _ ≤ ∑' n, ENNReal.ofReal ((ρ n) ^ t) := ENNReal.sum_le_tsum F
          _ ≤ ENNReal.ofReal (2 ^ t * α) := hρ_sum
      have hreal : (F.card : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ t ≤ 2 ^ t * α := by
        have h1 : ENNReal.ofReal ((F.card : ℝ) * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ t) ≤
            ENNReal.ofReal (2 ^ t * α) := by
          rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
      have hpow_step : ((2 : ℝ)⁻¹ ^ (k + 1)) ^ t = (2 : ℝ)⁻¹ ^ t * ((2 : ℝ)⁻¹ ^ k) ^ t := by
        rw [pow_succ', Real.mul_rpow (by norm_num) (by positivity)]
      rw [hpow_step] at hreal
      have h2t : (2 : ℝ) ^ t * (2 : ℝ)⁻¹ ^ t = 1 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
      have h4t : (2 : ℝ) ^ t * (2 : ℝ) ^ t = (4 : ℝ) ^ t := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
      calc
        (F.card : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ t
          = (2 : ℝ) ^ t * ((F.card : ℝ) * ((2 : ℝ)⁻¹ ^ t * ((2 : ℝ)⁻¹ ^ k) ^ t)) := by
              rw [← mul_assoc, mul_comm ((2 : ℝ) ^ t), mul_assoc ((F.card : ℝ)),
                ← mul_assoc ((2 : ℝ) ^ t), h2t, one_mul]
        _ ≤ (2 : ℝ) ^ t * (2 ^ t * α) := by gcongr
        _ = (4 : ℝ) ^ t * α := by rw [← mul_assoc, h4t]
    have hfin : (I k).Finite := by
      by_contra hinf
      let M : ℕ := Nat.ceil ((4 : ℝ) ^ t * α / ((2 : ℝ)⁻¹ ^ k) ^ t) + 1
      obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf M
      have hb := hfin_bound F hFsub
      rw [hFcard] at hb
      have hdiv : (M : ℝ) ≤ (4 : ℝ) ^ t * α / ((2 : ℝ)⁻¹ ^ k) ^ t :=
        (le_div_iff₀ (by positivity)).mpr hb
      have hceil := Nat.le_ceil ((4 : ℝ) ^ t * α / ((2 : ℝ)⁻¹ ^ k) ^ t)
      have : ((Nat.ceil ((4 : ℝ) ^ t * α / ((2 : ℝ)⁻¹ ^ k) ^ t) : ℕ) : ℝ) + 1 ≤
          ((Nat.ceil ((4 : ℝ) ^ t * α / ((2 : ℝ)⁻¹ ^ k) ^ t) : ℕ) : ℝ) := by
        have hM : (M : ℝ) = ((Nat.ceil ((4 : ℝ) ^ t * α / ((2 : ℝ)⁻¹ ^ k) ^ t) : ℕ) : ℝ) + 1 := by
          simp [M]
        linarith
      linarith
    refine ⟨hfin, ?_⟩
    have := hfin_bound hfin.toFinset (by simp)
    rwa [Set.ncard_eq_toFinset_card _ hfin]
  have hn_shell : ∀ n : ℕ, ∃ m : ℕ, n ∈ I (k₀ + m) := by
    intro n
    have hpos_ρ : 0 < ρ n := (hρ_bounds n).1
    have hle_ρ : ρ n ≤ (2 : ℝ)⁻¹ ^ k₀ := (hρ_bounds n).2
    have hex : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ (k₀ + m + 1) < ρ n := by
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos_ρ (by norm_num : (2 : ℝ)⁻¹ < 1)
      refine ⟨N, lt_of_le_of_lt ?_ hN⟩
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    let m := Nat.find hex
    have hm_spec : (2 : ℝ)⁻¹ ^ (k₀ + m + 1) < ρ n := Nat.find_spec hex
    refine ⟨m, hm_spec, ?_⟩
    cases hm : m with
    | zero => simpa using hle_ρ
    | succ m' =>
      have hlt_m : m' < Nat.find hex := by omega
      have hnot := Nat.find_min hex hlt_m
      have hle' : ρ n ≤ (2 : ℝ)⁻¹ ^ (k₀ + m' + 1) := not_lt.mp hnot
      simpa [Nat.add_assoc] using hle'
  let E : ℕ → Set E3 := fun k => ⋃ n ∈ (hI_fin k).1.toFinset, Metric.closedBall (x n) (ρ n)
  have hE_closed : ∀ k, IsClosed (E k) := fun k =>
    isClosed_biUnion_finset fun n _ => Metric.isClosed_closedBall
  have hS_sub_E : S ⊆ ⋃ m : ℕ, E (k₀ + m) := by
    intro y hy
    obtain ⟨n, hyn⟩ := Set.mem_iUnion.mp (hS_cov hy)
    obtain ⟨m, hm⟩ := hn_shell n
    refine Set.mem_iUnion.mpr ⟨m, ?_⟩
    exact Set.mem_biUnion ((hI_fin (k₀ + m)).1.mem_toFinset.mpr hm) hyn
  let a : E3 → E3 := fun v =>
    if h : v ∈ D then h.1.2.choose else 0
  have ha_seg : ∀ v ∈ D, affineSegment ℝ (a v) (a v + v) ⊆ S := by
    intro v hv
    simp only [a, hv, ↓reduceDIte]
    exact hv.1.2.choose_spec.2
  let A_set : ℕ → E3 → Set ℝ := fun k v =>
    {s : ℝ | s ∈ Set.Icc (0 : ℝ) 1 ∧ a v + s • v ∈ E k}
  have hA_meas : ∀ k v, MeasurableSet (A_set k v) := fun k v => by
    have hcont : Continuous (fun s : ℝ => a v + s • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact measurableSet_Icc.inter ((hE_closed k).measurableSet.preimage hcont.measurable)
  let D_k : ℕ → Set E3 := fun k =>
    {v ∈ D | ENNReal.ofReal (((2 : ℝ)⁻¹ ^ k) ^ (η / 2)) ≤ volume (A_set k v)}
  have hD_cov : D ⊆ ⋃ m : ℕ, D_k (k₀ + m) := by
    intro v hv
    by_contra hnot
    simp only [Set.mem_iUnion, D_k, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hnot
    have hIcc_cov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ m : ℕ, A_set (k₀ + m) v := by
      intro s hs
      have hseg_mem : a v + s • v ∈ affineSegment ℝ (a v) (a v + v) :=
        ⟨s, hs, by rw [AffineMap.lineMap_apply_module, smul_add, sub_smul, one_smul]; abel⟩
      have hyS : a v + s • v ∈ S := ha_seg v hv hseg_mem
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hS_sub_E hyS)
      exact Set.mem_iUnion.mpr ⟨m, hs, hm⟩
    have hsum_lt1 :
        (∑' m : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k₀ + m)) ^ (η / 2))) < 1 := by
      have hterm : ∀ m : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k₀ + m)) ^ (η / 2)) =
          ENNReal.ofReal (r_eta ^ k₀) * (ENNReal.ofReal r_eta) ^ m := by
        intro m
        rw [← ENNReal.ofReal_pow hr_eta_pos.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [r_eta]
        rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) (k₀ + m), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ)⁻¹ ^ (η / 2)) k₀, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ)⁻¹ ^ (η / 2)) m, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1
        push_cast
        ring
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal r_eta = ENNReal.ofReal (1 - r_eta) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr_eta_pos.le]
      rw [hsub, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr_eta_lt1),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
      refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ?_
      rw [mul_inv_lt_iff₀ (sub_pos.mpr hr_eta_lt1), one_mul]
      exact hk0_eta_lt
    have h1 : (1 : ℝ≥0∞) ≤ ∑' m : ℕ, volume (A_set (k₀ + m) v) := by
      calc
        (1 : ℝ≥0∞) = volume (Set.Icc (0 : ℝ) 1) := by simp [Real.volume_Icc]
        _ ≤ volume (⋃ m : ℕ, A_set (k₀ + m) v) := measure_mono hIcc_cov
        _ ≤ ∑' m : ℕ, volume (A_set (k₀ + m) v) := measure_iUnion_le _
    have h2 : (∑' m : ℕ, volume (A_set (k₀ + m) v)) ≤
        ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k₀ + m)) ^ (η / 2)) :=
      ENNReal.tsum_le_tsum fun m => (hnot m hv).le
    exact not_lt_of_ge (h1.trans h2) hsum_lt1
  obtain ⟨m, hm_meas⟩ : ∃ m : ℕ,
      ENNReal.ofReal (cD * (1 - r_eps) * r_eps ^ m) <
        Measure.hausdorffMeasure (2 : ℝ) (D_k (k₀ + m)) := by
    by_contra hnot
    push Not at hnot
    have hsum_eq :
        (∑' m : ℕ, ENNReal.ofReal (cD * (1 - r_eps) * r_eps ^ m)) = ENNReal.ofReal cD := by
      have hterm : ∀ m : ℕ, ENNReal.ofReal (cD * (1 - r_eps) * r_eps ^ m) =
          ENNReal.ofReal (cD * (1 - r_eps)) * (ENNReal.ofReal r_eps) ^ m := by
        intro m
        rw [← ENNReal.ofReal_pow hr_eps_pos.le,
          ← ENNReal.ofReal_mul (mul_nonneg hcD_pos.le (sub_nonneg.mpr hr_eps_lt1.le))]
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal r_eps = ENNReal.ofReal (1 - r_eps) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr_eps_pos.le]
      rw [hsub, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr_eps_lt1),
        ← ENNReal.ofReal_mul (mul_nonneg hcD_pos.le (sub_nonneg.mpr hr_eps_lt1.le))]
      congr 1
      field_simp [(sub_pos.mpr hr_eps_lt1).ne']
    have hle : Measure.hausdorffMeasure (2 : ℝ) D ≤ ENNReal.ofReal cD := by
      calc
        Measure.hausdorffMeasure (2 : ℝ) D
          ≤ Measure.hausdorffMeasure (2 : ℝ) (⋃ m : ℕ, D_k (k₀ + m)) := measure_mono hD_cov
        _ ≤ ∑' m : ℕ, Measure.hausdorffMeasure (2 : ℝ) (D_k (k₀ + m)) := measure_iUnion_le _
        _ ≤ ∑' m : ℕ, ENNReal.ofReal (cD * (1 - r_eps) * r_eps ^ m) := ENNReal.tsum_le_tsum hnot
        _ = ENNReal.ofReal cD := hsum_eq
    exact not_lt_of_ge hle hcD_lt
  let k : ℕ := k₀ + m
  let δ : ℝ := (2 : ℝ)⁻¹ ^ k
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_δ0 : δ < δ₀ := by
    calc
      δ ≤ (2 : ℝ)⁻¹ ^ k₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
      _ < δ₀ := hk0_lt_δ0
  have hδ_lt1 : δ < 1 := by
    calc
      δ ≤ (2 : ℝ)⁻¹ ^ k₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
      _ < 1 := hk0_lt1
  have hDk_sub_cap : D_k k ⊆ Metric.closedBall u (1 / 10 : ℝ) := fun v hv => hv.1.2
  obtain ⟨V, hVDk, hVsep, hDk_cov⟩ := exists_maximal_separated hDk_sub_cap hδ_pos
  let Y : E3 → Set E3 := fun v =>
    if h : ‖v‖ = 1 then
      let fr := exists_orthonormal_frame v h
      let w₁ := fr.choose
      let w₂ := fr.choose_spec.choose
      let hfr := fr.choose_spec.choose_spec
      let e := frameEquiv h hfr.1 hfr.2.1 hfr.2.2.1 hfr.2.2.2.1 hfr.2.2.2.2
      (fun z => a v + e z) ''
        {z : E3 | z 0 ∈ A_set k v ∧ z 1 ∈ Set.Icc (-(δ / 4)) (δ / 4) ∧
          z 2 ∈ Set.Icc (-(δ / 4)) (δ / 4)}
    else ∅
  refine ⟨δ, hδ_pos, hδ_lt_δ0, V, a, Y, ?_, hVsep, ?_, ?_⟩
  · intro v hv
    exact ⟨(hVDk v hv).1.1.1, (hVDk v hv).1.2⟩
  · intro v hv
    have hvD : v ∈ D := (hVDk v hv).1
    have hv_norm : ‖v‖ = 1 := hvD.1.1
    have hvA : ENNReal.ofReal (δ ^ (η / 2)) ≤ volume (A_set k v) := (hVDk v hv).2
    set fr := exists_orthonormal_frame v hv_norm
    set w₁ := fr.choose
    set w₂ := fr.choose_spec.choose
    have hfr := fr.choose_spec.choose_spec
    let e := frameEquiv hv_norm hfr.1 hfr.2.1 hfr.2.2.1 hfr.2.2.2.1 hfr.2.2.2.2
    have hY_eq : Y v = (fun z => a v + e z) ''
        {z : E3 | z 0 ∈ A_set k v ∧ z 1 ∈ Set.Icc (-(δ / 4)) (δ / 4) ∧
          z 2 ∈ Set.Icc (-(δ / 4)) (δ / 4)} := by
      simp only [Y, hv_norm, ↓reduceDIte, e]
    obtain ⟨hY_meas, hY_vol⟩ :=
      volume_tube_shading hv_norm hfr.1 hfr.2.1 hfr.2.2.1 hfr.2.2.2.1 hfr.2.2.2.2
        (a v) (hA_meas k v) hδ_pos
    refine ⟨hY_eq ▸ hY_meas, ?_, ?_⟩
    · rw [hY_eq]
      rintro y ⟨z, ⟨hz0, hz1, hz2⟩, rfl⟩
      rw [Metric.mem_thickening_iff_exists_edist_lt]
      refine ⟨a v + z 0 • v, ?_, ?_⟩
      · exact ⟨z 0, hz0.1, by rw [AffineMap.lineMap_apply_module, smul_add, sub_smul, one_smul]; abel⟩
      · rw [edist_dist]
        refine (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr ?_
        exact tube_offset_dist_lt hv_norm hfr.1 hfr.2.1 hfr.2.2.1 hfr.2.2.2.1 hfr.2.2.2.2
          (a v) z hδ_pos hz1 hz2
    · rw [hY_eq, hY_vol]
      have hδ_eta_le : δ ^ (η / 2) ≤ 1 / 4 := by
        have h1 : δ ^ (η / 2) = r_eta ^ k := by
          dsimp [δ, r_eta]
          rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) k, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ)⁻¹ ^ (η / 2)) k, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        rw [h1]
        exact (pow_le_pow_of_le_one hr_eta_pos.le hr_eta_lt1.le (Nat.le_add_right k₀ m)).trans
          hk0_eta_le_quarter
      have hreal : δ ^ η * δ ^ 2 ≤ δ ^ (η / 2) * (δ / 2) ^ 2 := by
        have hsplit : δ ^ η = δ ^ (η / 2) * δ ^ (η / 2) := by
          rw [← Real.rpow_add hδ_pos]; congr 1; ring
        rw [hsplit]
        have hq : (δ / 2) ^ 2 = (1 / 4) * δ ^ 2 := by ring
        rw [hq, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hδ_eta_le (sq_nonneg δ))
          (Real.rpow_nonneg hδ_pos.le _)
      calc
        ENNReal.ofReal (δ ^ η * δ ^ 2)
          ≤ ENNReal.ofReal (δ ^ (η / 2) * (δ / 2) ^ 2) := ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (δ ^ (η / 2)) * ENNReal.ofReal ((δ / 2) ^ 2) :=
            ENNReal.ofReal_mul (by positivity)
        _ ≤ volume (A_set k v) * ENNReal.ofReal ((δ / 2) ^ 2) := by gcongr
  · have hY_sub_F : (⋃ v ∈ V, Y v) ⊆
        ⋃ n ∈ (hI_fin k).1.toFinset, Metric.closedBall (x n) (2 * δ) := by
      intro y hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨v, hv, hyY⟩ := hy
      have hv_norm : ‖v‖ = 1 := (hVDk v hv).1.1.1
      set fr := exists_orthonormal_frame v hv_norm
      set w₁ := fr.choose
      set w₂ := fr.choose_spec.choose
      have hfr := fr.choose_spec.choose_spec
      let e := frameEquiv hv_norm hfr.1 hfr.2.1 hfr.2.2.1 hfr.2.2.2.1 hfr.2.2.2.2
      have hY_eq : Y v = (fun z => a v + e z) ''
          {z : E3 | z 0 ∈ A_set k v ∧ z 1 ∈ Set.Icc (-(δ / 4)) (δ / 4) ∧
            z 2 ∈ Set.Icc (-(δ / 4)) (δ / 4)} := by
        simp only [Y, hv_norm, ↓reduceDIte, e]
      rw [hY_eq] at hyY
      obtain ⟨z, ⟨hz0, hz1, hz2⟩, rfl⟩ := hyY
      obtain ⟨n, hnI, hq_ball⟩ := Set.mem_iUnion₂.mp hz0.2
      refine Set.mem_iUnion₂.mpr ⟨n, hnI, ?_⟩
      rw [Metric.mem_closedBall]
      have hdist_q : dist (a v + z 0 • v) (x n) ≤ δ := by
        have hρn : ρ n ≤ δ := ((hI_fin k).1.mem_toFinset.mp hnI).2
        exact le_trans hq_ball hρn
      have hdist_yz : dist (a v + e z) (a v + z 0 • v) ≤ δ :=
        (tube_offset_dist_lt hv_norm hfr.1 hfr.2.1 hfr.2.2.1 hfr.2.2.2.1 hfr.2.2.2.2
          (a v) z hδ_pos hz1 hz2).le
      calc
        dist (a v + e z) (x n)
          ≤ dist (a v + e z) (a v + z 0 • v) + dist (a v + z 0 • v) (x n) := dist_triangle _ _ _
        _ ≤ δ + δ := add_le_add hdist_yz hdist_q
        _ = 2 * δ := by ring
    have hvol_upper :
        volume (⋃ v ∈ V, Y v) ≤ ENNReal.ofReal (((I k).ncard : ℝ) * (64 * δ ^ 3)) := by
      calc
        volume (⋃ v ∈ V, Y v)
          ≤ volume (⋃ n ∈ (hI_fin k).1.toFinset, Metric.closedBall (x n) (2 * δ)) :=
            measure_mono hY_sub_F
        _ ≤ ∑ n ∈ (hI_fin k).1.toFinset, volume (Metric.closedBall (x n) (2 * δ)) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _n ∈ (hI_fin k).1.toFinset, ENNReal.ofReal ((2 * (2 * δ)) ^ 3) :=
            Finset.sum_le_sum fun n _ => volume_closedBall_e3_le (x n) (by positivity)
        _ = ((hI_fin k).1.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (64 * δ ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            congr 2; ring
        _ = ENNReal.ofReal (((I k).ncard : ℝ) * (64 * δ ^ 3)) := by
            rw [← Set.ncard_eq_toFinset_card _ (hI_fin k).1,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hV_lower :
        cD * (1 - r_eps) * δ ^ (ε / 2) ≤ 36 * (V.card : ℝ) * δ ^ 2 := by
      have hreps_ge : δ ^ (ε / 2) ≤ r_eps ^ m := by
        dsimp [δ, r_eps]
        rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) k, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ)⁻¹ ^ (ε / 2)) m, ← Real.rpow_mul (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
        have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_add_left m k₀
        nlinarith
      have hDk_sub : D_k k ⊆ ⋃ v ∈ V,
          ({w : E3 | ‖w‖ = 1 ∧ w ∈ Metric.closedBall u (1 / 10 : ℝ)} ∩
            Metric.closedBall v δ) := by
        intro w hw
        obtain ⟨v, hv, hwb⟩ := Set.mem_iUnion₂.mp (hDk_cov hw)
        exact Set.mem_iUnion₂.mpr ⟨v, hv, ⟨⟨hw.1.1.1, hw.1.2⟩, hwb⟩⟩
      have hmeas_chain :
          ENNReal.ofReal (cD * (1 - r_eps) * δ ^ (ε / 2)) ≤
            ENNReal.ofReal (36 * (V.card : ℝ) * δ ^ 2) := by
        calc
          ENNReal.ofReal (cD * (1 - r_eps) * δ ^ (ε / 2))
            ≤ ENNReal.ofReal (cD * (1 - r_eps) * r_eps ^ m) :=
              ENNReal.ofReal_le_ofReal (by
                have hpos1 : 0 ≤ cD * (1 - r_eps) :=
                  mul_nonneg hcD_pos.le (sub_nonneg.mpr hr_eps_lt1.le)
                exact mul_le_mul_of_nonneg_left hreps_ge hpos1)
          _ ≤ Measure.hausdorffMeasure (2 : ℝ) (D_k k) := hm_meas.le
          _ ≤ Measure.hausdorffMeasure (2 : ℝ)
                (⋃ v ∈ V, ({w : E3 | ‖w‖ = 1 ∧ w ∈ Metric.closedBall u (1 / 10 : ℝ)} ∩
                  Metric.closedBall v δ)) := measure_mono hDk_sub
          _ ≤ ∑ v ∈ V, Measure.hausdorffMeasure (2 : ℝ)
                ({w : E3 | ‖w‖ = 1 ∧ w ∈ Metric.closedBall u (1 / 10 : ℝ)} ∩
                  Metric.closedBall v δ) := measure_biUnion_finset_le _ _
          _ ≤ ∑ _v ∈ V, ENNReal.ofReal (36 * δ ^ 2) :=
                Finset.sum_le_sum fun v _ => cap_ball_hausdorff_le hu v hδ_pos
          _ = (V.card : ℝ≥0∞) * ENNReal.ofReal (36 * δ ^ 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = ENNReal.ofReal (36 * (V.card : ℝ) * δ ^ 2) := by
                rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
                congr 1; ring
      exact (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg δ))).mp hmeas_chain
    have hstrict : ((I k).ncard : ℝ) * (64 * δ ^ 3) < δ ^ ε * (V.card : ℝ) * δ ^ 2 := by
      have hcard_I : ((I k).ncard : ℝ) * δ ^ t ≤ (4 : ℝ) ^ t * α := (hI_fin k).2
      have hδ3 : δ ^ (3 : ℕ) = δ ^ t * δ ^ (3 - t) := by
        rw [← Real.rpow_natCast δ 3, ← Real.rpow_add hδ_pos]
        congr 1; norm_num
      have hδ_exp : δ ^ (3 - t) ≤ δ ^ (3 * ε / 2) := by
        refine Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_lt1.le ?_
        dsimp [ε]; linarith
      have hδ_eps_add : δ ^ ε * δ ^ (ε / 2) = δ ^ (3 * ε / 2) := by
        rw [← Real.rpow_add hδ_pos]; congr 1; ring
      have hLHS_le : ((I k).ncard : ℝ) * (64 * δ ^ 3) ≤ 64 * (4 : ℝ) ^ t * α * δ ^ (3 * ε / 2) := by
        calc
          ((I k).ncard : ℝ) * (64 * δ ^ 3)
            = 64 * (((I k).ncard : ℝ) * δ ^ t) * δ ^ (3 - t) := by rw [hδ3]; ring
          _ ≤ 64 * ((4 : ℝ) ^ t * α) * δ ^ (3 * ε / 2) := by
              have h1 : 64 * (((I k).ncard : ℝ) * δ ^ t) ≤ 64 * ((4 : ℝ) ^ t * α) :=
                mul_le_mul_of_nonneg_left hcard_I (by norm_num)
              have h2 : 0 ≤ 64 * ((4 : ℝ) ^ t * α) :=
                mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hα_pos.le)
              exact mul_le_mul h1 hδ_exp (Real.rpow_nonneg hδ_pos.le _) h2
          _ = 64 * (4 : ℝ) ^ t * α * δ ^ (3 * ε / 2) := by ring
      have hmid_lt : 64 * (4 : ℝ) ^ t * α * δ ^ (3 * ε / 2) <
          (cD * (1 - r_eps) / 36) * δ ^ (3 * ε / 2) :=
        mul_lt_mul_of_pos_right hα_bound (Real.rpow_pos_of_pos hδ_pos _)
      have hRHS_ge : (cD * (1 - r_eps) / 36) * δ ^ (3 * ε / 2) ≤ δ ^ ε * (V.card : ℝ) * δ ^ 2 := by
        calc
          (cD * (1 - r_eps) / 36) * δ ^ (3 * ε / 2)
            = δ ^ ε * ((cD * (1 - r_eps) * δ ^ (ε / 2)) / 36) := by
                rw [← hδ_eps_add]; ring
          _ ≤ δ ^ ε * ((36 * (V.card : ℝ) * δ ^ 2) / 36) := by
                have : (cD * (1 - r_eps) * δ ^ (ε / 2)) / 36 ≤ (36 * (V.card : ℝ) * δ ^ 2) / 36 :=
                  div_le_div_of_nonneg_right hV_lower (by norm_num)
                exact mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hδ_pos.le _)
          _ = δ ^ ε * (V.card : ℝ) * δ ^ 2 := by ring
      exact lt_of_le_of_lt hLHS_le (lt_of_lt_of_le hmid_lt hRHS_ge)
    have hnonneg : 0 ≤ ((I k).ncard : ℝ) * (64 * δ ^ 3) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hδ_pos.le 3))
    have hRHS_pos : 0 < δ ^ ε * (V.card : ℝ) * δ ^ 2 :=
      lt_of_le_of_lt hnonneg hstrict
    exact lt_of_le_of_lt hvol_upper ((ENNReal.ofReal_lt_ofReal_iff hRHS_pos).mpr hstrict)

end KakeyaH2Proof

theorem OMA.solution : OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1.H2 :=
  KakeyaH2Proof.prove_H2
