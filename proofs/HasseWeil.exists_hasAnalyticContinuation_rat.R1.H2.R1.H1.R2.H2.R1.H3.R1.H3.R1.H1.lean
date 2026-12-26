import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H3_R1

-- Credit: @drdedge

/-!
Proves `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H3_R1.H1`:
invariance of `WeierstrassCurve.LFunction`, `HasGoodReduction`, and `HasAdditiveReduction`
under admissible `VariableChange ℚ`.
-/

namespace VarChangeInvariance

open IsDedekindDomain NumberField WeierstrassCurve IsDiscreteValuationRing IsLocalRing
open IsDedekindDomain.HeightOneSpectrum Polynomial
open scoped Classical

private lemma equation_fwd {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) (x y : F) (h : (C • W).toAffine.Equation x y) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) := by
  rw [WeierstrassCurve.Affine.equation_iff'] at h ⊢
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val] at h
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hmul : (C.u : F) ^ 6 *
      (y ^ 2 + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x * y +
        (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) * y -
        (x ^ 3 + (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * x ^ 2 +
          (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
            3 * C.r ^ 2 - 2 * C.s * C.t) * x +
          (C.u : F)⁻¹ ^ 6 * (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
            C.t ^ 2 - C.r * C.t * W.a₁))) = 0 := by
    rw [h, mul_zero]
  rw [← hmul]
  field_simp [hu]
  ring

private lemma card_point_variableChange_of_isElliptic {F : Type*} [Field F]
    (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  haveI : (C • W).IsElliptic := inferInstance
  have heq_bwd : ∀ x y : F, W.toAffine.Equation x y →
      (C • W).toAffine.Equation (((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r))
        (((C.u⁻¹ : Fˣ) : F) ^ 3 * (y - C.s * (x - C.r) - C.t)) := by
    intro x y h
    have hinv := equation_fwd (C • W) C⁻¹ x y (by rwa [inv_smul_smul])
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    convert hinv using 1 <;>
    · simp only [WeierstrassCurve.VariableChange.inv_def, Units.val_inv_eq_inv_val]
      field_simp [hu]
      ring
  refine Nat.card_congr
    { toFun := fun P =>
        match P with
        | .zero => .zero
        | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
            ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
            (W.toAffine.equation_iff_nonsingular.mp
              (equation_fwd W C x y ((C • W).toAffine.equation_iff_nonsingular.mpr h)))
      invFun := fun P =>
        match P with
        | .zero => .zero
        | .some x y h => .some (((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r))
            (((C.u⁻¹ : Fˣ) : F) ^ 3 * (y - C.s * (x - C.r) - C.t))
            ((C • W).toAffine.equation_iff_nonsingular.mp
              (heq_bwd x y (W.toAffine.equation_iff_nonsingular.mpr h)))
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, Units.val_inv_eq_inv_val]
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          constructor <;> (field_simp [hu]; ring)
      right_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, Units.val_inv_eq_inv_val]
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          constructor <;> (field_simp [hu]; ring) }

private lemma variableChange_integral_of_integral_val_le_one {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (C : VariableChange K)
    [hW : W.IsIntegral R] [hCW : (C • W).IsIntegral R]
    (hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) ≤ 1) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) C.r ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.s ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.t ≤ 1 := by
  let val : Valuation K (WithZero (Multiplicative ℤ)) :=
    valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hmem : ∀ a : K, (∃ x : R, algebraMap R K x = a) → val a ≤ 1 := by
    rintro a ⟨x, rfl⟩
    exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) x
  have ha1 : val W.a₁ ≤ 1 := hmem _ ⟨(W.integralModel R).a₁, integralModel_a₁_eq R W⟩
  have ha2 : val W.a₂ ≤ 1 := hmem _ ⟨(W.integralModel R).a₂, integralModel_a₂_eq R W⟩
  have ha3 : val W.a₃ ≤ 1 := hmem _ ⟨(W.integralModel R).a₃, integralModel_a₃_eq R W⟩
  have ha4 : val W.a₄ ≤ 1 := hmem _ ⟨(W.integralModel R).a₄, integralModel_a₄_eq R W⟩
  have ha6 : val W.a₆ ≤ 1 := hmem _ ⟨(W.integralModel R).a₆, integralModel_a₆_eq R W⟩
  have ha1' : val (C • W).a₁ ≤ 1 := hmem _ ⟨((C • W).integralModel R).a₁, integralModel_a₁_eq R (C • W)⟩
  have ha2' : val (C • W).a₂ ≤ 1 := hmem _ ⟨((C • W).integralModel R).a₂, integralModel_a₂_eq R (C • W)⟩
  have ha3' : val (C • W).a₃ ≤ 1 := hmem _ ⟨((C • W).integralModel R).a₃, integralModel_a₃_eq R (C • W)⟩
  have ha4' : val (C • W).a₄ ≤ 1 := hmem _ ⟨((C • W).integralModel R).a₄, integralModel_a₄_eq R (C • W)⟩
  have ha6' : val (C • W).a₆ ≤ 1 := hmem _ ⟨((C • W).integralModel R).a₆, integralModel_a₆_eq R (C • W)⟩
  have hmul_le : ∀ n : ℕ, ∀ x : K, val x ≤ 1 → val ((C.u : K) ^ n * x) ≤ 1 := by
    intro n x hx; rw [map_mul, map_pow]; exact mul_le_one' (pow_le_one₀ zero_le' hu) hx
  have heq1 : val (W.a₁ + 2 * C.s) ≤ 1 := by
    have h : (C.u : K) * (C • W).a₁ = W.a₁ + 2 * C.s := by
      simp [WeierstrassCurve.variableChange_a₁, ← mul_assoc]
    rw [← h]; simpa using hmul_le 1 _ ha1'
  have heq2 : val (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) ≤ 1 := by
    have h : (C.u : K) ^ 2 * (C • W).a₂ = W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2 := by
      simp only [WeierstrassCurve.variableChange_a₂, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero]
    rw [← h]; exact hmul_le 2 _ ha2'
  have heq3 : val (W.a₃ + C.r * W.a₁ + 2 * C.t) ≤ 1 := by
    have h : (C.u : K) ^ 3 * (C • W).a₃ = W.a₃ + C.r * W.a₁ + 2 * C.t := by
      simp only [WeierstrassCurve.variableChange_a₃, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero]
    rw [← h]; exact hmul_le 3 _ ha3'
  have heq4 : val (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
      3 * C.r ^ 2 - 2 * C.s * C.t) ≤ 1 := by
    have h : (C.u : K) ^ 4 * (C • W).a₄ = W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
        (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t := by
      simp only [WeierstrassCurve.variableChange_a₄, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero]
    rw [← h]; exact hmul_le 4 _ ha4'
  have heq6 : val (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
      C.r * C.t * W.a₁) ≤ 1 := by
    have h : (C.u : K) ^ 6 * (C • W).a₆ = W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 -
        C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁ := by
      simp only [WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero]
    rw [← h]; exact hmul_le 6 _ ha6'
  have h2le : val (2 : K) ≤ 1 := hmem _ ⟨(2 : R), map_ofNat _ 2⟩
  have h3le : val (3 : K) ≤ 1 := hmem _ ⟨(3 : R), map_ofNat _ 3⟩
  have hadd_lt : ∀ {a b c : K}, val a < val c → val b < val c → val (a + b) < val c :=
    fun {a b _} ha hb => (val.map_add a b).trans_lt (max_lt ha hb)
  have hsub_lt : ∀ {a b c : K}, val a < val c → val b < val c → val (a - b) < val c :=
    fun {a b _} ha hb => (val.map_sub a b).trans_lt (max_lt ha hb)
  have hs_le_r : val C.s > 1 → val C.s ^ 2 ≤ val C.r := by
    intro hs; by_contra hlt; push Not at hlt
    have h1 : val (3 * C.r) < val (C.s ^ 2) := by
      rw [map_mul, map_pow]; exact (mul_le_of_le_one_left zero_le' h3le).trans_lt hlt
    have h2 : val (W.a₂ - C.s * W.a₁) < val (C.s ^ 2) := by
      refine hsub_lt (ha2.trans_lt (by rw [map_pow]; exact one_lt_pow₀ hs (by norm_num))) ?_
      rw [map_mul, map_pow, sq]
      exact (mul_le_of_le_one_right zero_le' ha1).trans_lt (lt_mul_of_one_lt_right (zero_lt_one.trans hs) hs)
    have hsum : val (W.a₂ - C.s * W.a₁ + 3 * C.r) < val (-(C.s ^ 2)) := by
      rw [Valuation.map_neg]; exact hadd_lt h2 h1
    have hdom : val (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) = val (C.s ^ 2) := by
      rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_right val hsum, Valuation.map_neg]
    rw [hdom, map_pow] at heq2; exact not_lt_of_ge heq2 (one_lt_pow₀ hs (by norm_num))
  have ht_le_r : val C.t > 1 → val C.t ^ 2 ≤ val C.r ^ 3 := by
    intro ht; by_contra hlt; push Not at hlt
    have hr_lt_t : val C.r < val C.t := by
      by_contra hge; push Not at hge
      have h3 : val C.t ^ 3 ≤ val C.r ^ 3 := pow_le_pow_left' hge 3
      have h23 : val C.t ^ 2 < val C.t ^ 3 := pow_lt_pow_right₀ ht (by norm_num)
      exact not_lt_of_ge (h23.le.trans h3) hlt
    have h_a6 : val W.a₆ < val (C.t ^ 2) := ha6.trans_lt (by rw [map_pow]; exact one_lt_pow₀ ht (by norm_num))
    have h_ra4 : val (C.r * W.a₄) < val (C.t ^ 2) := by
      rw [map_mul, map_pow, sq]
      exact (mul_le_of_le_one_right zero_le' ha4).trans_lt
        (hr_lt_t.trans (lt_mul_of_one_lt_right (zero_lt_one.trans ht) ht))
    have h_r2a2 : val (C.r ^ 2 * W.a₂) < val (C.t ^ 2) := by
      rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_right zero_le' ha2).trans_lt (pow_lt_pow_left₀ hr_lt_t zero_le' (by norm_num))
    have h_r3 : val (C.r ^ 3) < val (C.t ^ 2) := by rw [map_pow, map_pow]; exact hlt
    have h_ta3 : val (C.t * W.a₃) < val (C.t ^ 2) := by
      rw [map_mul, map_pow, sq]
      exact (mul_le_of_le_one_right zero_le' ha3).trans_lt (lt_mul_of_one_lt_right (zero_lt_one.trans ht) ht)
    have h_rta1 : val (C.r * C.t * W.a₁) < val (C.t ^ 2) := by
      rw [map_mul, map_mul, map_pow, sq]
      exact (mul_le_of_le_one_right zero_le' ha1).trans_lt (mul_lt_mul_of_pos_right hr_lt_t (zero_lt_one.trans ht))
    have hrest : val (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) < val (-(C.t ^ 2)) := by
      rw [Valuation.map_neg]
      exact hsub_lt (hsub_lt (hadd_lt (hadd_lt (hadd_lt h_a6 h_ra4) h_r2a2) h_r3) h_ta3) h_rta1
    have hrew : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
        C.r * C.t * W.a₁ =
        (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.r * C.t * W.a₁) +
          (-(C.t ^ 2)) := by ring
    rw [hrew, Valuation.map_add_eq_of_lt_right val hrest, Valuation.map_neg, map_pow] at heq6
    exact not_lt_of_ge heq6 (one_lt_pow₀ ht (by norm_num))
  have hr : val C.r ≤ 1 := by
    by_contra hr_gt; push Not at hr_gt
    have hs_sq_le : val C.s ^ 2 ≤ val C.r := by
      by_cases hs : val C.s > 1
      · exact hs_le_r hs
      · push Not at hs; exact (pow_le_one₀ zero_le' hs).trans hr_gt.le
    have ht_sq_le : val C.t ^ 2 ≤ val C.r ^ 3 := by
      by_cases ht : val C.t > 1
      · exact ht_le_r ht
      · push Not at ht; exact (pow_le_one₀ zero_le' ht).trans (one_lt_pow₀ hr_gt (by norm_num)).le
    by_cases h3unit : val (3 : K) = 1
    · have h2lt : val (2 : K) < 1 ∨ val (2 : K) = 1 := lt_or_eq_of_le h2le
      have h_2st : val (2 * C.s * C.t) < val (3 * C.r ^ 2) := by
        rw [map_mul, map_mul, map_mul, map_pow, h3unit, one_mul]
        rcases h2lt with h2l | h2e
        · have hst2 : (val C.s * val C.t) ^ 2 ≤ (val C.r ^ 2) ^ 2 := by
            rw [mul_pow, ← pow_mul]
            calc val C.s ^ 2 * val C.t ^ 2 ≤ val C.r * val C.r ^ 3 := mul_le_mul' hs_sq_le ht_sq_le
              _ = val C.r ^ 4 := by rw [← pow_succ']
          have hst : val C.s * val C.t ≤ val C.r ^ 2 := by
            by_contra hgt; push Not at hgt
            exact not_lt_of_ge hst2 (pow_lt_pow_left₀ hgt zero_le' (by norm_num))
          calc val (2 : K) * val C.s * val C.t = val (2 : K) * (val C.s * val C.t) := mul_assoc _ _ _
            _ ≤ val (2 : K) * val C.r ^ 2 := mul_le_mul_of_nonneg_left hst zero_le'
            _ < 1 * val C.r ^ 2 := mul_lt_mul_of_pos_right h2l (pow_pos (zero_lt_one.trans hr_gt) 2)
            _ = val C.r ^ 2 := one_mul _
        · have hs1 : val C.s ≤ 1 := by
            by_contra hs_gt; push Not at hs_gt
            have h2s : val (2 * C.s) = val C.s := by rw [map_mul, h2e, one_mul]
            have hlt_a1 : val W.a₁ < val (2 * C.s) := by rw [h2s]; exact ha1.trans_lt hs_gt
            have hdom : val (W.a₁ + 2 * C.s) = val (2 * C.s) :=
              Valuation.map_add_eq_of_lt_right val hlt_a1
            rw [hdom, h2s] at heq1; exact not_lt_of_ge heq1 hs_gt
          have hst2 : (val C.s * val C.t) ^ 2 < (val C.r ^ 2) ^ 2 := by
            rw [mul_pow, ← pow_mul]
            calc val C.s ^ 2 * val C.t ^ 2 ≤ 1 * val C.r ^ 3 :=
                  mul_le_mul' (pow_le_one₀ zero_le' hs1) ht_sq_le
              _ = val C.r ^ 3 := one_mul _
              _ < val C.r ^ 4 := pow_lt_pow_right₀ hr_gt (by norm_num)
          have hst : val C.s * val C.t < val C.r ^ 2 := by
            by_contra hge; push Not at hge
            exact not_lt_of_ge (pow_le_pow_left' hge 2) hst2
          rw [h2e, one_mul]; exact hst
      have h3r2 : val (3 * C.r ^ 2) = val C.r ^ 2 := by rw [map_mul, map_pow, h3unit, one_mul]
      have hs_lt_r : val C.s < val C.r := by
        by_contra hge; push Not at hge
        have : val C.r ^ 2 ≤ val C.s ^ 2 := pow_le_pow_left' hge 2
        have hlt : val C.r < val C.r ^ 2 := by
          simpa using pow_lt_pow_right₀ hr_gt (by norm_num : 1 < 2)
        exact not_lt_of_ge (this.trans hs_sq_le) hlt
      have ht_lt_r2 : val C.t < val C.r ^ 2 := by
        by_contra hge; push Not at hge
        have : val C.r ^ 4 ≤ val C.t ^ 2 := by have := pow_le_pow_left' hge 2; rwa [← pow_mul] at this
        have hlt : val C.r ^ 3 < val C.r ^ 4 := pow_lt_pow_right₀ hr_gt (by norm_num)
        exact not_lt_of_ge (this.trans ht_sq_le) hlt
      have hrs_lt_r2 : val (C.r * C.s) < val C.r ^ 2 := by
        rw [map_mul, sq]; exact mul_lt_mul_of_pos_left hs_lt_r (zero_lt_one.trans hr_gt)
      have h_a4 : val W.a₄ < val (3 * C.r ^ 2) := by
        rw [h3r2]; exact ha4.trans_lt (one_lt_pow₀ hr_gt (by norm_num))
      have h_sa3 : val (C.s * W.a₃) < val (3 * C.r ^ 2) := by
        rw [h3r2, map_mul]
        exact (mul_le_of_le_one_right zero_le' ha3).trans_lt
          (hs_lt_r.trans (by simpa using pow_lt_pow_right₀ hr_gt (by norm_num : 1 < 2)))
      have h_2ra2 : val (2 * C.r * W.a₂) < val (3 * C.r ^ 2) := by
        rw [h3r2, map_mul, map_mul]
        exact (mul_le_of_le_one_right zero_le' ha2).trans_lt
          ((mul_le_of_le_one_left zero_le' h2le).trans_lt
            (by simpa using pow_lt_pow_right₀ hr_gt (by norm_num : 1 < 2)))
      have h_ta1 : val ((C.t + C.r * C.s) * W.a₁) < val (3 * C.r ^ 2) := by
        rw [h3r2, map_mul]
        exact (mul_le_of_le_one_right zero_le' ha1).trans_lt
          ((val.map_add C.t (C.r * C.s)).trans_lt (max_lt ht_lt_r2 hrs_lt_r2))
      have hrest4 : val (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ -
          2 * C.s * C.t) < val (3 * C.r ^ 2) :=
        hsub_lt (hsub_lt (hadd_lt (hsub_lt h_a4 h_sa3) h_2ra2) h_ta1) h_2st
      have hrew4 : W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 -
          2 * C.s * C.t =
          (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ - 2 * C.s * C.t) +
            3 * C.r ^ 2 := by ring
      rw [hrew4, Valuation.map_add_eq_of_lt_right val hrest4, h3r2] at heq4
      exact not_lt_of_ge heq4 (one_lt_pow₀ hr_gt (by norm_num))
    · have h3lt : val (3 : K) < 1 := lt_of_le_of_ne h3le h3unit
      have h2unit : val (2 : K) = 1 := by
        refine le_antisymm h2le (le_of_not_gt fun h2lt => ?_)
        have h1lt : val (1 : K) < 1 := by
          have : (1 : K) = 3 - 2 := by norm_num
          rw [this]; exact (val.map_sub (3 : K) (2 : K)).trans_lt (max_lt h3lt h2lt)
        exact h1lt.ne (map_one val)
      have ht_le_r1 : val C.t ≤ val C.r := by
        by_contra ht_gt; push Not at ht_gt
        have h2t : val (2 * C.t) = val C.t := by rw [map_mul, h2unit, one_mul]
        have h_a3 : val W.a₃ < val (2 * C.t) := by rw [h2t]; exact ha3.trans_lt (hr_gt.trans ht_gt)
        have h_ra1 : val (C.r * W.a₁) < val (2 * C.t) := by
          rw [h2t, map_mul]; exact (mul_le_of_le_one_right zero_le' ha1).trans_lt ht_gt
        have hrest3 : val (W.a₃ + C.r * W.a₁) < val (2 * C.t) := hadd_lt h_a3 h_ra1
        have hdom3 : val (W.a₃ + C.r * W.a₁ + 2 * C.t) = val (2 * C.t) :=
          Valuation.map_add_eq_of_lt_right val hrest3
        rw [hdom3, h2t] at heq3; exact not_lt_of_ge heq3 (hr_gt.trans ht_gt)
      have hr3 : val (C.r ^ 3) = val C.r ^ 3 := map_pow val C.r 3
      have hr13 : val C.r < val C.r ^ 3 := by simpa using pow_lt_pow_right₀ hr_gt (by norm_num : 1 < 3)
      have hr23 : val C.r ^ 2 < val C.r ^ 3 := pow_lt_pow_right₀ hr_gt (by norm_num)
      have h_a6 : val W.a₆ < val (C.r ^ 3) := ha6.trans_lt (by rw [hr3]; exact one_lt_pow₀ hr_gt (by norm_num))
      have h_ra4 : val (C.r * W.a₄) < val (C.r ^ 3) := by
        rw [map_mul, hr3]; exact (mul_le_of_le_one_right zero_le' ha4).trans_lt hr13
      have h_r2a2 : val (C.r ^ 2 * W.a₂) < val (C.r ^ 3) := by
        rw [map_mul, map_pow, hr3]; exact (mul_le_of_le_one_right zero_le' ha2).trans_lt hr23
      have h_ta3 : val (C.t * W.a₃) < val (C.r ^ 3) := by
        rw [map_mul, hr3]; exact (mul_le_of_le_one_right zero_le' ha3).trans_lt (ht_le_r1.trans_lt hr13)
      have h_t2 : val (C.t ^ 2) < val (C.r ^ 3) := by
        rw [map_pow, hr3]; exact (pow_le_pow_left' ht_le_r1 2).trans_lt hr23
      have h_rta1 : val (C.r * C.t * W.a₁) < val (C.r ^ 3) := by
        rw [map_mul, map_mul, hr3]
        exact (mul_le_of_le_one_right zero_le' ha1).trans_lt
          ((mul_le_mul_of_nonneg_left ht_le_r1 zero_le').trans_lt (by rwa [← sq]))
      have hrest6 : val (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁) < val (C.r ^ 3) :=
        hsub_lt (hsub_lt (hsub_lt (hadd_lt (hadd_lt h_a6 h_ra4) h_r2a2) h_ta3) h_t2) h_rta1
      have hrew6 : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁ =
          (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁) +
            C.r ^ 3 := by ring
      rw [hrew6, Valuation.map_add_eq_of_lt_right val hrest6, hr3] at heq6
      exact not_lt_of_ge heq6 (one_lt_pow₀ hr_gt (by norm_num))
  have hs : val C.s ≤ 1 := by
    by_contra hs_gt; push Not at hs_gt
    exact not_lt_of_ge ((hs_le_r hs_gt).trans hr) (one_lt_pow₀ hs_gt (by norm_num))
  have ht : val C.t ≤ 1 := by
    by_contra ht_gt; push Not at ht_gt
    exact not_lt_of_ge ((ht_le_r ht_gt).trans (pow_le_one₀ zero_le' hr)) (one_lt_pow₀ ht_gt (by norm_num))
  exact ⟨hr, hs, ht⟩

private lemma splitPoly_variableChange {F : Type*} [Field F]
    (W : WeierstrassCurve F) (V : VariableChange F) :
    (C (V • W).c₄ * X ^ 2 + C ((V • W).a₁ * (V • W).c₄) * X -
        C (54 * (V • W).b₆ - 3 * (V • W).b₂ * (V • W).b₄ + (V • W).a₂ * (V • W).c₄)).comp
        (C ((V.u⁻¹ : Fˣ) : F) * X - C (((V.u⁻¹ : Fˣ) : F) * V.s)) =
      C (((V.u⁻¹ : Fˣ) : F) ^ 6) *
        (C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
          C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
  have hcomp_gen : ∀ (a b d u s : F),
      (C a * X ^ 2 + C b * X - C d).comp (C u * X - C (u * s)) =
        C (a * u ^ 2) * X ^ 2 + C (b * u - 2 * a * u ^ 2 * s) * X +
          C (a * (u * s) ^ 2 - b * (u * s) - d) := by
    intro a b d u s
    simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.C_comp, Polynomial.X_comp, map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [hcomp_gen]
  have hc2 : (V • W).c₄ * ((V.u⁻¹ : Fˣ) : F) ^ 2 = ((V.u⁻¹ : Fˣ) : F) ^ 6 * W.c₄ := by
    simp only [WeierstrassCurve.variableChange_c₄]; ring
  have hc1 : (V • W).a₁ * (V • W).c₄ * ((V.u⁻¹ : Fˣ) : F) -
      2 * (V • W).c₄ * ((V.u⁻¹ : Fˣ) : F) ^ 2 * V.s =
      ((V.u⁻¹ : Fˣ) : F) ^ 6 * (W.a₁ * W.c₄) := by
    simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_c₄]; ring
  have hc0 : (V • W).c₄ * (((V.u⁻¹ : Fˣ) : F) * V.s) ^ 2 -
      (V • W).a₁ * (V • W).c₄ * (((V.u⁻¹ : Fˣ) : F) * V.s) -
      (54 * (V • W).b₆ - 3 * (V • W).b₂ * (V • W).b₄ + (V • W).a₂ * (V • W).c₄) =
      -(((V.u⁻¹ : Fˣ) : F) ^ 6 * (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)) := by
    rw [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_b₂, WeierstrassCurve.variableChange_b₄,
      WeierstrassCurve.variableChange_b₆, WeierstrassCurve.variableChange_c₄]
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring
  rw [hc2, hc1, hc0]
  simp only [map_neg, map_mul]
  ring

private lemma map_splitPoly {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (I : WeierstrassCurve R) :
    Polynomial.map f
      (C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X - C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) =
    C (I.map f).c₄ * X ^ 2 + C ((I.map f).a₁ * (I.map f).c₄) * X -
      C (54 * (I.map f).b₆ - 3 * (I.map f).b₂ * (I.map f).b₄ + (I.map f).a₂ * (I.map f).c₄) := by
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_sub, map_add, map_mul, map_ofNat,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_b₂,
    WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_c₄]

private lemma local_invariance {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] (V : VariableChange K) :
    ((V • W).localPolynomial R = W.localPolynomial R) ∧
      (((V • W).minimal R).HasGoodReduction R ↔ (W.minimal R).HasGoodReduction R) ∧
      (((V • W).minimal R).HasAdditiveReduction R ↔ (W.minimal R).HasAdditiveReduction R) := by
  let W₁ := W.minimal R
  let W₂ := (V • W).minimal R
  have hmin₁ : W₁.IsMinimal R := inferInstance
  have hmin₂ : W₂.IsMinimal R := inferInstance
  let C₁ : VariableChange K := (W.exists_isMinimal R).choose
  let C₂ : VariableChange K := ((V • W).exists_isMinimal R).choose
  have hC₁ : C₁ • W = W₁ := rfl
  have hC₂ : C₂ • (V • W) = W₂ := rfl
  let D : VariableChange K := C₂ * V * C₁⁻¹
  have hDW : D • W₁ = W₂ := by
    simp only [D, mul_smul, ← hC₁, inv_smul_smul, hC₂]
  have hDW_int : (D • W₁).IsIntegral R := by rw [hDW]; infer_instance
  have hval_Δ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W₂.Δ =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W₁.Δ := by
    have hle1 : valuation_Δ_aux R W₂ ≤ valuation_Δ_aux R W₁ := by
      by_cases h : valuation_Δ_aux R W₁ ≤ valuation_Δ_aux R W₂
      · simpa only [one_smul, hDW] using
          hmin₁.val_Δ_maximal.2 hDW_int (by simpa only [one_smul, hDW] using h)
      · exact le_of_not_ge h
    have hle2 : valuation_Δ_aux R W₁ ≤ valuation_Δ_aux R W₂ := by
      have hDinv : D⁻¹ • W₂ = W₁ := by rw [← hDW, inv_smul_smul]
      by_cases h : valuation_Δ_aux R W₂ ≤ valuation_Δ_aux R W₁
      · simpa only [one_smul, hDinv] using
          hmin₂.val_Δ_maximal.2 (show (D⁻¹ • W₂).IsIntegral R by rw [hDinv]; infer_instance)
            (by simpa only [one_smul, hDinv] using h)
      · exact le_of_not_ge h
    have heq_aux : (valuation_Δ_aux R W₂ : WithZero (Multiplicative ℤ)) =
        (valuation_Δ_aux R W₁ : WithZero (Multiplicative ℤ)) :=
      congrArg Subtype.val (le_antisymm hle1 hle2)
    rwa [valuation_Δ_aux_eq_of_isIntegral R W₂, valuation_Δ_aux_eq_of_isIntegral R W₁] at heq_aux
  haveI : W₁.IsElliptic := by rw [← hC₁]; infer_instance
  have hW₁_Δ_ne : W₁.Δ ≠ 0 := W₁.isUnit_Δ.ne_zero
  have hDu_inv : valuation K (IsDiscreteValuationRing.maximalIdeal R) ((D.u⁻¹ : Kˣ) : K) = 1 := by
    have hmul : (valuation K (IsDiscreteValuationRing.maximalIdeal R) ((D.u⁻¹ : Kˣ) : K)) ^ 12 *
        valuation K (IsDiscreteValuationRing.maximalIdeal R) W₁.Δ =
        valuation K (IsDiscreteValuationRing.maximalIdeal R) W₁.Δ := by
      rw [← map_pow, ← map_mul, ← WeierstrassCurve.variableChange_Δ, hDW, hval_Δ]
    have hpow1 : (valuation K (IsDiscreteValuationRing.maximalIdeal R) ((D.u⁻¹ : Kˣ) : K)) ^ 12 = 1 :=
      mul_right_cancel₀ ((Valuation.ne_zero_iff _).mpr hW₁_Δ_ne) (hmul.trans (one_mul _).symm)
    rcases lt_trichotomy (valuation K (IsDiscreteValuationRing.maximalIdeal R) ((D.u⁻¹ : Kˣ) : K)) 1 with
      hlt | heq | hgt
    · exact absurd hpow1 (pow_lt_one₀ zero_le' hlt (by norm_num)).ne
    · exact heq
    · exact absurd hpow1 (one_lt_pow₀ hgt (by norm_num)).ne'
  have hDu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (D.u : K) = 1 := by
    have hprod : valuation K (IsDiscreteValuationRing.maximalIdeal R) (D.u : K) *
        valuation K (IsDiscreteValuationRing.maximalIdeal R) ((D.u⁻¹ : Kˣ) : K) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rwa [hDu_inv, mul_one] at hprod
  have hval_c₄ : valuation K (IsDiscreteValuationRing.maximalIdeal R) W₂.c₄ =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) W₁.c₄ := by
    rw [← hDW, WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hDu_inv, one_pow, one_mul]
  have hgood_iff : W₂.HasGoodReduction R ↔ W₁.HasGoodReduction R := by
    rw [hasGoodReduction_iff, hasGoodReduction_iff, hval_Δ]
    exact ⟨fun h => ⟨hmin₁, h.2⟩, fun h => ⟨hmin₂, h.2⟩⟩
  have hmult_iff : W₂.HasMultiplicativeReduction R ↔ W₁.HasMultiplicativeReduction R := by
    rw [hasMultiplicativeReduction_iff, hasMultiplicativeReduction_iff, hval_Δ, hval_c₄]
    exact ⟨fun h => ⟨hmin₁, h.2.1, h.2.2⟩, fun h => ⟨hmin₂, h.2.1, h.2.2⟩⟩
  have hadd_iff : W₂.HasAdditiveReduction R ↔ W₁.HasAdditiveReduction R := by
    rw [hasAdditiveReduction_iff, hasAdditiveReduction_iff, hval_Δ, hval_c₄]
    exact ⟨fun h => ⟨hmin₁, h.2.1, h.2.2⟩, fun h => ⟨hmin₂, h.2.1, h.2.2⟩⟩
  haveI : (D • W₁).IsIntegral R := hDW_int
  have hDrst := variableChange_integral_of_integral_val_le_one (R := R) W₁ D hDu.le
  obtain ⟨uR, huR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hDu.le
  obtain ⟨uInvR, huInvR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hDu_inv.le
  obtain ⟨rR, hrR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hDrst.1
  obtain ⟨sR, hsR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hDrst.2.1
  obtain ⟨tR, htR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hDrst.2.2
  have huUnit : uR * uInvR = 1 := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_one, huR, huInvR, Units.mul_inv]
  let uUnit : Rˣ := ⟨uR, uInvR, huUnit, by rw [mul_comm]; exact huUnit⟩
  let DR : VariableChange R := ⟨uUnit, rR, sR, tR⟩
  let DRes : VariableChange (ResidueField R) := DR.map (residue R)
  have hint_eq : W₂.integralModel R = DR • W₁.integralModel R := by
    have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
    have hbase : (W₂.integralModel R).baseChange K = (DR • W₁.integralModel R).baseChange K := by
      rw [baseChange_integralModel_eq, baseChange, ← map_variableChange, ← hDW]
      have hDRK : DR.map (algebraMap R K) = D := by
        apply WeierstrassCurve.VariableChange.ext
        · exact Units.ext huR
        · exact hrR
        · exact hsR
        · exact htR
      rw [hDRK, ← baseChange, baseChange_integralModel_eq]
    apply WeierstrassCurve.ext
    · exact hinj (congrArg WeierstrassCurve.a₁ hbase)
    · exact hinj (congrArg WeierstrassCurve.a₂ hbase)
    · exact hinj (congrArg WeierstrassCurve.a₃ hbase)
    · exact hinj (congrArg WeierstrassCurve.a₄ hbase)
    · exact hinj (congrArg WeierstrassCurve.a₆ hbase)
  have hred_eq : W₂.reduction R = DRes • W₁.reduction R := by
    unfold WeierstrassCurve.reduction
    rw [hint_eq, ← map_variableChange]
  have hsplit_iff : W₂.HasSplitMultiplicativeReduction R ↔ W₁.HasSplitMultiplicativeReduction R := by
    have hmap_poly : ∀ (I : WeierstrassCurve R),
        Polynomial.map (algebraMap R (ResidueField R))
          (C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X - C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) =
        C (I.map (residue R)).c₄ * X ^ 2 + C ((I.map (residue R)).a₁ * (I.map (residue R)).c₄) * X -
          C (54 * (I.map (residue R)).b₆ - 3 * (I.map (residue R)).b₂ * (I.map (residue R)).b₄ +
            (I.map (residue R)).a₂ * (I.map (residue R)).c₄) :=
      fun I => map_splitPoly (residue R) I
    have hsplits_iff :
        Polynomial.Splits (C (W₂.reduction R).c₄ * X ^ 2 +
          C ((W₂.reduction R).a₁ * (W₂.reduction R).c₄) * X -
          C (54 * (W₂.reduction R).b₆ - 3 * (W₂.reduction R).b₂ * (W₂.reduction R).b₄ +
            (W₂.reduction R).a₂ * (W₂.reduction R).c₄)) ↔
        Polynomial.Splits (C (W₁.reduction R).c₄ * X ^ 2 +
          C ((W₁.reduction R).a₁ * (W₁.reduction R).c₄) * X -
          C (54 * (W₁.reduction R).b₆ - 3 * (W₁.reduction R).b₂ * (W₁.reduction R).b₄ +
            (W₁.reduction R).a₂ * (W₁.reduction R).c₄)) := by
      rw [hred_eq]
      have hcomp := splitPoly_variableChange (W₁.reduction R) DRes
      have hdeg1 : (C ((DRes.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * X -
          C (((DRes.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) * DRes.s)).natDegree = 1 := by
        rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_C_mul (Units.ne_zero _),
          Polynomial.natDegree_X]
      have hc_ne : (((DRes.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) ^ 6) ≠ 0 :=
        pow_ne_zero 6 (Units.ne_zero _)
      rw [Polynomial.splits_iff_comp_splits_of_natDegree_eq_one hdeg1, hcomp]
      constructor
      · intro h
        have h' := h.C_mul ((((DRes.u⁻¹ : (ResidueField R)ˣ) : ResidueField R) ^ 6)⁻¹)
        rwa [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at h'
      · exact fun h => h.C_mul _
    rw [hasSplitMultiplicativeReduction_iff, hasSplitMultiplicativeReduction_iff]
    constructor
    · rintro ⟨hm₂, hsp₂⟩
      refine ⟨hmult_iff.mp hm₂, ?_⟩
      rw [hmap_poly] at hsp₂ ⊢
      exact hsplits_iff.mp hsp₂
    · rintro ⟨hm₁, hsp₁⟩
      refine ⟨hmult_iff.mpr hm₁, ?_⟩
      rw [hmap_poly] at hsp₁ ⊢
      exact hsplits_iff.mpr hsp₁
  refine ⟨?_, hgood_iff, hadd_iff⟩
  unfold WeierstrassCurve.localPolynomial
  by_cases hg : W₁.HasGoodReduction R
  · have hg₂ : W₂.HasGoodReduction R := hgood_iff.mpr hg
    rw [if_pos hg₂, if_pos hg]
    haveI : (W₁.reduction R).IsElliptic :=
      (hasGoodReduction_iff_isElliptic_reduction R).mp hg
    rw [hred_eq, card_point_variableChange_of_isElliptic]
  · have hg₂ : ¬ W₂.HasGoodReduction R := mt hgood_iff.mp hg
    rw [if_neg hg₂, if_neg hg]
    by_cases hs : W₁.HasSplitMultiplicativeReduction R
    · rw [if_pos (hsplit_iff.mpr hs), if_pos hs]
    · rw [if_neg (mt hsplit_iff.mp hs), if_neg hs]
      by_cases hm : W₁.HasMultiplicativeReduction R
      · rw [if_pos (hmult_iff.mpr hm), if_pos hm]
      · rw [if_neg (mt hmult_iff.mp hm), if_neg hm]

end VarChangeInvariance

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H3_R1.H1 := by
  intro E hE C
  have hlocal : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      (((C • E).baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ) =
        (E.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ)) ∧
      ((((C • E).baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ) ↔
        ((E.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)) ∧
      ((((C • E).baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ) ↔
        ((E.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)) := by
    intro v
    haveI : (E.baseChange (v.adicCompletion ℚ)).IsElliptic := by
      rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
      exact E.isUnit_Δ.map _
    have hmap : (C • E).baseChange (v.adicCompletion ℚ) =
        C.map (algebraMap ℚ (v.adicCompletion ℚ)) • E.baseChange (v.adicCompletion ℚ) := by
      simp [WeierstrassCurve.baseChange, ← WeierstrassCurve.map_variableChange]
    rw [hmap]
    exact VarChangeInvariance.local_invariance (E.baseChange (v.adicCompletion ℚ))
      (C.map (algebraMap ℚ (v.adicCompletion ℚ)))
  refine ⟨?_, fun v => (hlocal v).2⟩
  unfold WeierstrassCurve.LFunction
  congr 1
  funext v
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [(hlocal v).1]
