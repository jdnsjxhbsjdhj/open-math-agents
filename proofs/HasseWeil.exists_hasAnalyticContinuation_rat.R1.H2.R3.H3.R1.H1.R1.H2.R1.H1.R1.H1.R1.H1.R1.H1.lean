import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Credit: @drdedge

/-!
Proves `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1`:
every locally semistable elliptic curve over `ℚ` admits a globally minimal semistable integral
model `W : WeierstrassCurve ℤ` with `W.Δ ≠ 0`, `IsCoprime W.c₄ W.Δ`, and `C • E = W.baseChange ℚ`.
-/

namespace GlobalMinimalSemistable

open IsDedekindDomain NumberField WeierstrassCurve IsDiscreteValuationRing IsLocalRing
open IsDedekindDomain.HeightOneSpectrum
open scoped Classical

private lemma exists_short_integral_model (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (C : VariableChange ℚ) (W₀ : WeierstrassCurve ℤ),
      W₀.Δ ≠ 0 ∧ C • W = W₀.baseChange ℚ := by
  let r₁ : ℚ := -W.b₂ / 12
  let s₁ : ℚ := -W.a₁ / 2
  let t₁ : ℚ := -(W.a₃ + r₁ * W.a₁) / 2
  let C₁ : VariableChange ℚ := ⟨1, r₁, s₁, t₁⟩
  let W₁ : WeierstrassCurve ℚ := C₁ • W
  have ha1 : W₁.a₁ = 0 := by
    change (C₁ • W).a₁ = 0
    simp only [WeierstrassCurve.variableChange_a₁, C₁, s₁, inv_one, Units.val_one]; ring
  have ha2 : W₁.a₂ = 0 := by
    change (C₁ • W).a₂ = 0
    simp only [WeierstrassCurve.variableChange_a₂, C₁, r₁, s₁, WeierstrassCurve.b₂,
      inv_one, Units.val_one]; ring
  have ha3 : W₁.a₃ = 0 := by
    change (C₁ • W).a₃ = 0
    simp only [WeierstrassCurve.variableChange_a₃, C₁, r₁, t₁, inv_one, Units.val_one]; ring
  let d : ℕ := W₁.a₄.den * W₁.a₆.den
  have hd_pos : 0 < d := Nat.mul_pos W₁.a₄.pos W₁.a₆.pos
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let u : ℚˣ := (Units.mk0 (d : ℚ) hd_ne)⁻¹
  let C₂ : VariableChange ℚ := ⟨u, 0, 0, 0⟩
  have hu_inv : ((C₂.u⁻¹ : ℚˣ) : ℚ) = (d : ℚ) := by simp [C₂, u]
  let A : ℤ := (d : ℤ) ^ 3 * (W₁.a₄.num * (W₁.a₆.den : ℤ))
  let B : ℤ := (d : ℤ) ^ 5 * (W₁.a₆.num * (W₁.a₄.den : ℤ))
  have hA : (d : ℚ) ^ 4 * W₁.a₄ = (A : ℚ) := by
    have h4 : (W₁.a₄.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W₁.a₄.pos.ne'
    have hrat : W₁.a₄ = (W₁.a₄.num : ℚ) / (W₁.a₄.den : ℚ) := (Rat.num_div_den W₁.a₄).symm
    rw [hrat]; simp only [A, d]; push_cast; field_simp [h4]
  have hB : (d : ℚ) ^ 6 * W₁.a₆ = (B : ℚ) := by
    have h6 : (W₁.a₆.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W₁.a₆.pos.ne'
    have hrat : W₁.a₆ = (W₁.a₆.num : ℚ) / (W₁.a₆.den : ℚ) := (Rat.num_div_den W₁.a₆).symm
    rw [hrat]; simp only [B, d]; push_cast; field_simp [h6]
  let W₀ : WeierstrassCurve ℤ := ⟨0, 0, 0, A, B⟩
  have heq : (C₂ * C₁) • W = W₀.baseChange ℚ := by
    rw [mul_smul]
    change C₂ • W₁ = W₀.baseChange ℚ
    ext
    · simp [W₀, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₁, C₂, ha1]
    · simp [W₀, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₂, C₂, ha1, ha2]
    · simp [W₀, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₃, C₂, ha1, ha3]
    · simp only [W₀, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₄,
        WeierstrassCurve.variableChange_a₄, hu_inv, C₂, ha1, ha2, ha3]
      simpa using hA
    · simp only [W₀, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₆,
        WeierstrassCurve.variableChange_a₆, hu_inv, C₂, ha1, ha2, ha3]
      simpa using hB
  have hΔ : W₀.Δ ≠ 0 := by
    have h1 : ((C₂ * C₁) • W).Δ ≠ 0 := ((C₂ * C₁) • W).isUnit_Δ.ne_zero
    rw [heq, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_intCast] at h1
    exact_mod_cast h1
  exact ⟨C₂ * C₁, W₀, hΔ, heq⟩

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
    rintro a ⟨x, rfl⟩; exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) x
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
    have h : (C.u : K) * (C • W).a₁ = W.a₁ + 2 * C.s := by simp [WeierstrassCurve.variableChange_a₁, ← mul_assoc]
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

private lemma int_dvd_pow_of_padicInt_dvd {p : ℕ} [Fact p.Prime] (m : ℕ) (z : ℤ)
    (h : ((p : ℤ_[p]) ^ m) ∣ (z : ℤ_[p])) : ((p : ℤ) ^ m) ∣ z :=
  (PadicInt.pow_p_dvd_int_iff m z).mp h

private lemma exists_int_approx_padicInt {p : ℕ} [Fact p.Prime] (m : ℕ) (x : ℤ_[p]) :
    ∃ n : ℤ, ((p : ℤ_[p]) ^ m) ∣ (x - (n : ℤ_[p])) :=
  ⟨(x.appr m : ℤ), by simpa [Ideal.mem_span_singleton] using PadicInt.appr_spec m x⟩

private lemma step_reduce_disc (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (v : HeightOneSpectrum (RingOfIntegers ℚ))
    (hnotmin : ¬ ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal
      (v.adicCompletionIntegers ℚ)) :
    ∃ (C₀ : VariableChange ℚ) (W' : WeierstrassCurve ℤ),
      W'.Δ ≠ 0 ∧ W'.Δ.natAbs < W.Δ.natAbs ∧
      C₀ • (W.baseChange ℚ) = W'.baseChange ℚ := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let WK : WeierstrassCurve K := (W.baseChange ℚ).baseChange K
  let Wmin : WeierstrassCurve K := WK.minimal R
  have hIntWK : WK.IsIntegral R := by
    refine WeierstrassCurve.isIntegral_of_exists_lift R
      ⟨(W.a₁ : R), ?_⟩ ⟨(W.a₂ : R), ?_⟩ ⟨(W.a₃ : R), ?_⟩ ⟨(W.a₄ : R), ?_⟩ ⟨(W.a₆ : R), ?_⟩
    all_goals simp [WK, WeierstrassCurve.baseChange]
  let C : VariableChange K := (WK.exists_isMinimal R).choose
  have hCW : C • WK = Wmin := rfl
  have hWmin_min : Wmin.IsMinimal R := inferInstance
  have hlt_val : valuation K (IsDiscreteValuationRing.maximalIdeal R) WK.Δ <
      valuation K (IsDiscreteValuationRing.maximalIdeal R) Wmin.Δ := by
    have hle : valuation_Δ_aux R WK ≤ valuation_Δ_aux R Wmin := by
      have hCinv : C⁻¹ • Wmin = WK := by rw [← hCW, inv_smul_smul]
      by_cases h : valuation_Δ_aux R Wmin ≤ valuation_Δ_aux R WK
      · simpa only [one_smul, hCinv] using
          hWmin_min.val_Δ_maximal.2 (show (C⁻¹ • Wmin).IsIntegral R by rw [hCinv]; exact hIntWK)
            (by simpa only [one_smul, hCinv] using h)
      · exact le_of_not_ge h
    have hle' : (valuation_Δ_aux R WK : WithZero (Multiplicative ℤ)) ≤
        (valuation_Δ_aux R Wmin : WithZero (Multiplicative ℤ)) := hle
    rw [valuation_Δ_aux_eq_of_isIntegral R WK, valuation_Δ_aux_eq_of_isIntegral R Wmin] at hle'
    refine lt_of_le_of_ne hle' fun heq => hnotmin ?_
    refine ⟨⟨by simpa using hIntWK, fun D hD _ => ?_⟩⟩
    change (valuation_Δ_aux R (D • WK) : WithZero (Multiplicative ℤ)) ≤
      (valuation_Δ_aux R ((1 : VariableChange K) • WK) : WithZero (Multiplicative ℤ))
    have hDmin : valuation_Δ_aux R (D • WK) ≤ valuation_Δ_aux R Wmin := by
      have hEq : (D * C⁻¹) • Wmin = D • WK := by rw [mul_smul, ← hCW, inv_smul_smul]
      by_cases h : valuation_Δ_aux R Wmin ≤ valuation_Δ_aux R (D • WK)
      · simpa only [one_smul, hEq] using
          hWmin_min.val_Δ_maximal.2 (show ((D * C⁻¹) • Wmin).IsIntegral R by rw [hEq]; exact hD)
            (by simpa only [one_smul, hEq] using h)
      · exact le_of_not_ge h
    rw [one_smul, valuation_Δ_aux_eq_of_isIntegral R WK, heq,
      ← valuation_Δ_aux_eq_of_isIntegral R Wmin]
    exact hDmin
  have hΔK_ne : WK.Δ ≠ 0 := by
    have hq : WK.Δ = algebraMap ℚ K (W.Δ : ℚ) := by
      simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    rw [hq]
    exact fun h0 => hΔ (Int.cast_injective (α := ℚ)
      ((map_eq_zero_iff (algebraMap ℚ K) (RingHom.injective _)).mp h0))
  have hu_lt : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) < 1 := by
    have h12 : (1 : WithZero (Multiplicative ℤ)) <
        (valuation K (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K)) ^ 12 := by
      rw [← hCW, WeierstrassCurve.variableChange_Δ, map_mul, map_pow] at hlt_val
      by_contra hle; push Not at hle
      have := mul_le_mul_of_nonneg_right hle (zero_le' : (0 : WithZero (Multiplicative ℤ)) ≤
        valuation K (IsDiscreteValuationRing.maximalIdeal R) WK.Δ)
      rw [one_mul] at this
      exact not_lt_of_ge this hlt_val
    have hu_inv_gt : 1 < valuation K (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K) := by
      by_contra hle; push Not at hle
      exact not_lt_of_ge (pow_le_one₀ zero_le' hle) h12
    have hprod : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) *
        valuation K (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    by_contra hge; push Not at hge
    have : 1 < valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) *
        valuation K (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K) :=
      calc (1 : WithZero (Multiplicative ℤ)) = 1 * 1 := (one_mul 1).symm
        _ < valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) *
            valuation K (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K) :=
          mul_lt_mul_of_le_of_lt_of_pos_of_nonneg hge hu_inv_gt zero_lt_one zero_le'
    exact this.ne hprod.symm
  obtain ⟨uR, huR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hu_lt.le
  let e₁ : R ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  have huR_ne : uR ≠ 0 := by
    intro h0; rw [h0, map_zero] at huR; exact Units.ne_zero C.u huR.symm
  have heu_ne : e₁ uR ≠ 0 := (map_ne_zero_iff e₁ e₁.injective).mpr huR_ne
  let k : ℕ := (e₁ uR).valuation
  let u0_padic : ℤ_[p]ˣ := PadicInt.unitCoeff heu_ne
  have hdecomp_padic : (u0_padic : ℤ_[p]) * (p : ℤ_[p]) ^ k = e₁ uR :=
    (PadicInt.unitCoeff_spec heu_ne).symm
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    rw [hk0', pow_zero, mul_one] at hdecomp_padic
    have huR_unit : IsUnit uR := by
      have h1 : IsUnit (e₁ uR) := hdecomp_padic ▸ u0_padic.isUnit
      have h2 : IsUnit (e₁.symm (e₁ uR)) := h1.map e₁.symm.toRingHom
      rwa [e₁.symm_apply_apply] at h2
    have hnotmem : uR ∉ IsLocalRing.maximalIdeal R := fun hm =>
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ hm huR_unit)
    exact hnotmem ((valuation_lt_one_iff_mem (IsDiscreteValuationRing.maximalIdeal R) uR).mp
      (huR.symm ▸ hu_lt))
  let u0R : Rˣ := (Units.map e₁.symm.toMonoidHom) u0_padic
  have huR_eq : uR = (u0R : R) * (p : R) ^ k := by
    apply e₁.injective
    rw [map_mul, map_pow, map_natCast]
    simpa [u0R] using hdecomp_padic.symm
  let u0K : Kˣ := Units.map (algebraMap R K).toMonoidHom u0R
  let C' : VariableChange K := ⟨u0K⁻¹, 0, 0, 0⟩ * C
  have hC'int : (C' • WK).IsIntegral R := by
    rw [mul_smul, hCW]
    haveI : Wmin.IsIntegral R := inferInstance
    let WminR := Wmin.integralModel R
    refine WeierstrassCurve.isIntegral_of_exists_lift R
      ⟨(u0R : R) * WminR.a₁, ?_⟩ ⟨(u0R : R) ^ 2 * WminR.a₂, ?_⟩
      ⟨(u0R : R) ^ 3 * WminR.a₃, ?_⟩ ⟨(u0R : R) ^ 4 * WminR.a₄, ?_⟩
      ⟨(u0R : R) ^ 6 * WminR.a₆, ?_⟩
    · simp [WeierstrassCurve.variableChange_a₁, u0K, WminR, integralModel_a₁_eq]
    · simp [WeierstrassCurve.variableChange_a₂, u0K, WminR, integralModel_a₂_eq]
    · simp [WeierstrassCurve.variableChange_a₃, u0K, WminR, integralModel_a₃_eq]
    · simp [WeierstrassCurve.variableChange_a₄, u0K, WminR, integralModel_a₄_eq]
    · simp [WeierstrassCurve.variableChange_a₆, u0K, WminR, integralModel_a₆_eq]
  have hC'u : (C'.u : K) = algebraMap R K ((p : R) ^ k) := by
    have hmul : (C'.u : K) = ((u0K⁻¹ : Kˣ) : K) * (C.u : K) := rfl
    rw [hmul, ← huR, huR_eq, map_mul, ← mul_assoc]
    have hu0 : ((u0K⁻¹ : Kˣ) : K) * algebraMap R K (u0R : R) = 1 := u0K.inv_mul
    rw [hu0, one_mul]
  haveI : (C' • WK).IsIntegral R := hC'int
  have hC'u_le : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C'.u : K) ≤ 1 := by
    rw [hC'u]; exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) _
  have hC'rst := variableChange_integral_of_integral_val_le_one (R := R) WK C' hC'u_le
  obtain ⟨rR, hrR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hC'rst.1
  obtain ⟨sR, hsR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hC'rst.2.1
  obtain ⟨tR, htR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hC'rst.2.2
  obtain ⟨r, hr_approx⟩ := exists_int_approx_padicInt (6 * k) (e₁ rR)
  obtain ⟨s, hs_approx⟩ := exists_int_approx_padicInt (6 * k) (e₁ sR)
  obtain ⟨t, ht_approx⟩ := exists_int_approx_padicInt (6 * k) (e₁ tR)
  have hlift_dvd : ∀ (x : R) (n : ℤ), ((p : ℤ_[p]) ^ (6 * k)) ∣ (e₁ x - (n : ℤ_[p])) →
      ((p : R) ^ (6 * k)) ∣ (x - (n : R)) := by
    rintro x n ⟨q, hq⟩
    refine ⟨e₁.symm q, ?_⟩
    apply e₁.injective
    simpa [map_sub, map_mul, map_pow, map_intCast, map_natCast] using hq
  have hr_dvd : ((p : R) ^ (6 * k)) ∣ (rR - (r : R)) := hlift_dvd rR r hr_approx
  have hs_dvd : ((p : R) ^ (6 * k)) ∣ (sR - (s : R)) := hlift_dvd sR s hs_approx
  have ht_dvd : ((p : R) ^ (6 * k)) ∣ (tR - (t : R)) := hlift_dvd tR t ht_approx
  let WR := (C' • WK).integralModel R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hpu : (C'.u : K) = algebraMap R K (p : R) ^ k := by rw [hC'u, map_pow]
  have hpu_m : ∀ m : ℕ, algebraMap R K (p : R) ^ (m * k) = (C'.u : K) ^ m := fun m => by
    rw [hpu, ← pow_mul, mul_comm m k]
  have hu_ne : (C'.u : K) ≠ 0 := C'.u.ne_zero
  have ha1K : WK.a₁ = (W.a₁ : K) := by simp [WK, WeierstrassCurve.baseChange]
  have ha2K : WK.a₂ = (W.a₂ : K) := by simp [WK, WeierstrassCurve.baseChange]
  have ha3K : WK.a₃ = (W.a₃ : K) := by simp [WK, WeierstrassCurve.baseChange]
  have ha4K : WK.a₄ = (W.a₄ : K) := by simp [WK, WeierstrassCurve.baseChange]
  have ha6K : WK.a₆ = (W.a₆ : K) := by simp [WK, WeierstrassCurve.baseChange]
  have hrel1 : (W.a₁ : R) + 2 * sR = (p : R) ^ k * WR.a₁ := by
    apply hinj
    have hWR : algebraMap R K WR.a₁ = (C' • WK).a₁ := integralModel_a₁_eq R (C' • WK)
    simp only [map_add, map_mul, map_pow, map_intCast, map_ofNat, hsR, ← hpu, hWR,
      WeierstrassCurve.variableChange_a₁, ha1K]
    rw [← mul_assoc, C'.u.mul_inv, one_mul]
  have hrel2 : (W.a₂ : R) - sR * (W.a₁ : R) + 3 * rR - sR ^ 2 = (p : R) ^ (2 * k) * WR.a₂ := by
    apply hinj
    have hWR : algebraMap R K WR.a₂ = (C' • WK).a₂ := integralModel_a₂_eq R (C' • WK)
    simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_ofNat, hrR, hsR,
      hpu_m 2, hWR, WeierstrassCurve.variableChange_a₂, ha1K, ha2K]
    rw [← mul_assoc, ← mul_pow, C'.u.mul_inv, one_pow, one_mul]
  have hrel3 : (W.a₃ : R) + rR * (W.a₁ : R) + 2 * tR = (p : R) ^ (3 * k) * WR.a₃ := by
    apply hinj
    have hWR : algebraMap R K WR.a₃ = (C' • WK).a₃ := integralModel_a₃_eq R (C' • WK)
    simp only [map_add, map_mul, map_pow, map_intCast, map_ofNat, hrR, htR,
      hpu_m 3, hWR, WeierstrassCurve.variableChange_a₃, ha1K, ha3K]
    rw [← mul_assoc, ← mul_pow, C'.u.mul_inv, one_pow, one_mul]
  have hrel4 : (W.a₄ : R) - sR * (W.a₃ : R) + 2 * rR * (W.a₂ : R) - (tR + rR * sR) * (W.a₁ : R) +
      3 * rR ^ 2 - 2 * sR * tR = (p : R) ^ (4 * k) * WR.a₄ := by
    apply hinj
    have hWR : algebraMap R K WR.a₄ = (C' • WK).a₄ := integralModel_a₄_eq R (C' • WK)
    simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_ofNat, hrR, hsR, htR,
      hpu_m 4, hWR, WeierstrassCurve.variableChange_a₄, ha1K, ha2K, ha3K, ha4K]
    rw [← mul_assoc, ← mul_pow, C'.u.mul_inv, one_pow, one_mul]
  have hrel6 : (W.a₆ : R) + rR * (W.a₄ : R) + rR ^ 2 * (W.a₂ : R) + rR ^ 3 - tR * (W.a₃ : R) -
      tR ^ 2 - rR * tR * (W.a₁ : R) = (p : R) ^ (6 * k) * WR.a₆ := by
    apply hinj
    have hWR : algebraMap R K WR.a₆ = (C' • WK).a₆ := integralModel_a₆_eq R (C' • WK)
    simp only [map_add, map_sub, map_mul, map_pow, map_intCast, map_ofNat, hrR, htR,
      hpu_m 6, hWR, WeierstrassCurve.variableChange_a₆, ha1K, ha2K, ha3K, ha4K, ha6K]
    rw [← mul_assoc, ← mul_pow, C'.u.mul_inv, one_pow, one_mul]
  obtain ⟨dr, hdr⟩ := hr_dvd
  obtain ⟨ds, hds⟩ := hs_dvd
  obtain ⟨dt, hdt⟩ := ht_dvd
  have hpow_le : ∀ m : ℕ, m ≤ 6 * k → ((p : R) ^ m) ∣ ((p : R) ^ (6 * k)) := fun m hm =>
    pow_dvd_pow (p : R) hm
  have htoZ : ∀ (m : ℕ) (z : ℤ), ((p : R) ^ m) ∣ (z : R) → (((p : ℕ) : ℤ) ^ m) ∣ z := by
    intro m z ⟨w, hw⟩
    refine int_dvd_pow_of_padicInt_dvd (p := p) m z ⟨e₁ w, ?_⟩
    have := congrArg e₁ hw
    simpa [map_mul, map_pow, map_intCast, map_natCast] using this
  let num₁ : ℤ := W.a₁ + 2 * s
  let num₂ : ℤ := W.a₂ - s * W.a₁ + 3 * r - s ^ 2
  let num₃ : ℤ := W.a₃ + r * W.a₁ + 2 * t
  let num₄ : ℤ := W.a₄ - s * W.a₃ + 2 * r * W.a₂ - (t + r * s) * W.a₁ + 3 * r ^ 2 - 2 * s * t
  let num₆ : ℤ := W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - t * W.a₃ - t ^ 2 - r * t * W.a₁
  have hdvd₁ : (((p : ℕ) : ℤ) ^ k) ∣ num₁ := by
    apply htoZ k num₁
    have hdiff : (num₁ : R) = (p : R) ^ k * WR.a₁ - 2 * (p : R) ^ (6 * k) * ds := by
      simp only [num₁]; push_cast; linear_combination hrel1 - 2 * hds
    rw [hdiff]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hpow_le k (by omega)) 2) ds)
  have hdvd₂ : (((p : ℕ) : ℤ) ^ (2 * k)) ∣ num₂ := by
    apply htoZ (2 * k) num₂
    have hdiff : (num₂ : R) = (p : R) ^ (2 * k) * WR.a₂ +
        (p : R) ^ (6 * k) * (ds * (W.a₁ : R) - 3 * dr + ds * (sR + (s : R))) := by
      simp only [num₂]; push_cast; linear_combination hrel2 + (W.a₁ : R) * hds - 3 * hdr + (sR + (s : R)) * hds
    rw [hdiff]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (hpow_le (2 * k) (by omega)) _)
  have hdvd₃ : (((p : ℕ) : ℤ) ^ (3 * k)) ∣ num₃ := by
    apply htoZ (3 * k) num₃
    have hdiff : (num₃ : R) = (p : R) ^ (3 * k) * WR.a₃ -
        (p : R) ^ (6 * k) * (dr * (W.a₁ : R) + 2 * dt) := by
      simp only [num₃]; push_cast; linear_combination hrel3 - (W.a₁ : R) * hdr - 2 * hdt
    rw [hdiff]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (hpow_le (3 * k) (by omega)) _)
  have hdvd₄ : (((p : ℕ) : ℤ) ^ (4 * k)) ∣ num₄ := by
    apply htoZ (4 * k) num₄
    have hdiff : (num₄ : R) = (p : R) ^ (4 * k) * WR.a₄ +
        (p : R) ^ (6 * k) * (ds * (W.a₃ : R) - 2 * dr * (W.a₂ : R) +
          (dt + dr * sR + (r : R) * ds) * (W.a₁ : R) - 3 * dr * (rR + (r : R)) +
          2 * (ds * tR + (s : R) * dt)) := by
      simp only [num₄]; push_cast
      linear_combination hrel4 + (W.a₃ : R) * hds - 2 * (W.a₂ : R) * hdr +
        (W.a₁ : R) * hdt + sR * (W.a₁ : R) * hdr + (r : R) * (W.a₁ : R) * hds -
        3 * (rR + (r : R)) * hdr + 2 * tR * hds + 2 * (s : R) * hdt
    rw [hdiff]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (hpow_le (4 * k) (by omega)) _)
  have hdvd₆ : (((p : ℕ) : ℤ) ^ (6 * k)) ∣ num₆ := by
    apply htoZ (6 * k) num₆
    have hdiff : (num₆ : R) = (p : R) ^ (6 * k) * (WR.a₆ - dr * (W.a₄ : R) -
        dr * (rR + (r : R)) * (W.a₂ : R) - dr * (rR ^ 2 + rR * (r : R) + (r : R) ^ 2) +
        dt * (W.a₃ : R) + dt * (tR + (t : R)) + (dr * tR + (r : R) * dt) * (W.a₁ : R)) := by
      simp only [num₆]; push_cast
      linear_combination hrel6 - (W.a₄ : R) * hdr - (rR + (r : R)) * (W.a₂ : R) * hdr -
        (rR ^ 2 + rR * (r : R) + (r : R) ^ 2) * hdr + (W.a₃ : R) * hdt +
        (tR + (t : R)) * hdt + tR * (W.a₁ : R) * hdr + (r : R) * (W.a₁ : R) * hdt
    rw [hdiff]
    exact dvd_mul_right _ _
  obtain ⟨a₁', ha₁'⟩ := hdvd₁
  obtain ⟨a₂', ha₂'⟩ := hdvd₂
  obtain ⟨a₃', ha₃'⟩ := hdvd₃
  obtain ⟨a₄', ha₄'⟩ := hdvd₄
  obtain ⟨a₆', ha₆'⟩ := hdvd₆
  let W' : WeierstrassCurve ℤ := ⟨a₁', a₂', a₃', a₄', a₆'⟩
  have hpk_ne : (((p : ℕ) : ℚ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr p.2.ne_zero)
  let C₀ : VariableChange ℚ := ⟨Units.mk0 (((p : ℕ) : ℚ) ^ k) hpk_ne, (r : ℚ), (s : ℚ), (t : ℚ)⟩
  have hC₀W : C₀ • (W.baseChange ℚ) = W'.baseChange ℚ := by
    ext
    · simp only [WeierstrassCurve.variableChange_a₁, C₀, Units.val_inv_eq_inv_val, Units.val_mk0,
        WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, eq_intCast, W']
      have hq : (W.a₁ : ℚ) + 2 * (s : ℚ) = (((p : ℕ) : ℚ) ^ k) * (a₁' : ℚ) := by exact_mod_cast ha₁'
      rw [hq, inv_mul_cancel_left₀ hpk_ne]
    · simp only [WeierstrassCurve.variableChange_a₂, C₀, Units.val_inv_eq_inv_val, Units.val_mk0,
        WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, eq_intCast, W']
      have hq : (W.a₂ : ℚ) - (s : ℚ) * (W.a₁ : ℚ) + 3 * (r : ℚ) - (s : ℚ) ^ 2 =
          (((p : ℕ) : ℚ) ^ k) ^ 2 * (a₂' : ℚ) := by
        have : (num₂ : ℚ) = (((p : ℕ) : ℚ) ^ (2 * k)) * (a₂' : ℚ) := by exact_mod_cast ha₂'
        simpa [num₂, ← pow_mul, mul_comm 2 k] using this
      rw [hq, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hpk_ne)]
    · simp only [WeierstrassCurve.variableChange_a₃, C₀, Units.val_inv_eq_inv_val, Units.val_mk0,
        WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃, eq_intCast, W']
      have hq : (W.a₃ : ℚ) + (r : ℚ) * (W.a₁ : ℚ) + 2 * (t : ℚ) =
          (((p : ℕ) : ℚ) ^ k) ^ 3 * (a₃' : ℚ) := by
        have : (num₃ : ℚ) = (((p : ℕ) : ℚ) ^ (3 * k)) * (a₃' : ℚ) := by exact_mod_cast ha₃'
        simpa [num₃, ← pow_mul, mul_comm 3 k] using this
      rw [hq, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 3 hpk_ne)]
    · simp only [WeierstrassCurve.variableChange_a₄, C₀, Units.val_inv_eq_inv_val, Units.val_mk0,
        WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, eq_intCast, W']
      have hq : (W.a₄ : ℚ) - (s : ℚ) * (W.a₃ : ℚ) + 2 * (r : ℚ) * (W.a₂ : ℚ) -
          ((t : ℚ) + (r : ℚ) * (s : ℚ)) * (W.a₁ : ℚ) + 3 * (r : ℚ) ^ 2 - 2 * (s : ℚ) * (t : ℚ) =
          (((p : ℕ) : ℚ) ^ k) ^ 4 * (a₄' : ℚ) := by
        have : (num₄ : ℚ) = (((p : ℕ) : ℚ) ^ (4 * k)) * (a₄' : ℚ) := by exact_mod_cast ha₄'
        simpa [num₄, ← pow_mul, mul_comm 4 k] using this
      rw [hq, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 4 hpk_ne)]
    · simp only [WeierstrassCurve.variableChange_a₆, C₀, Units.val_inv_eq_inv_val, Units.val_mk0,
        WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, eq_intCast, W']
      have hq : (W.a₆ : ℚ) + (r : ℚ) * (W.a₄ : ℚ) + (r : ℚ) ^ 2 * (W.a₂ : ℚ) + (r : ℚ) ^ 3 -
          (t : ℚ) * (W.a₃ : ℚ) - (t : ℚ) ^ 2 - (r : ℚ) * (t : ℚ) * (W.a₁ : ℚ) =
          (((p : ℕ) : ℚ) ^ k) ^ 6 * (a₆' : ℚ) := by
        have : (num₆ : ℚ) = (((p : ℕ) : ℚ) ^ (6 * k)) * (a₆' : ℚ) := by exact_mod_cast ha₆'
        simpa [num₆, ← pow_mul, mul_comm 6 k] using this
      rw [hq, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 6 hpk_ne)]
  have hΔ_rel : W.Δ = (((p : ℕ) : ℤ) ^ (12 * k)) * W'.Δ := by
    have hq := congrArg WeierstrassCurve.Δ hC₀W
    rw [WeierstrassCurve.variableChange_Δ, WeierstrassCurve.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_Δ, WeierstrassCurve.map_Δ] at hq
    simp only [C₀, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow, eq_intCast] at hq
    have hq' : (W.Δ : ℚ) = (((p : ℕ) : ℚ) ^ (12 * k)) * (W'.Δ : ℚ) := by
      have hmul := congrArg (fun x : ℚ => (((p : ℕ) : ℚ) ^ k) ^ 12 * x) hq
      rw [mul_inv_cancel_left₀ (pow_ne_zero 12 hpk_ne)] at hmul
      simpa [← pow_mul, mul_comm 12 k] using hmul
    exact_mod_cast hq'
  have hΔ' : W'.Δ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hΔ_rel; exact hΔ hΔ_rel
  have hlt_abs : W'.Δ.natAbs < W.Δ.natAbs := by
    rw [hΔ_rel, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have hpos : 0 < W'.Δ.natAbs := Int.natAbs_pos.mpr hΔ'
    have hgt1 : 1 < (p : ℕ) ^ (12 * k) := one_lt_pow₀ p.2.one_lt (by omega)
    exact lt_mul_of_one_lt_left hpos hgt1
  exact ⟨C₀, W', hΔ', hlt_abs, hC₀W⟩

private lemma exists_global_minimal_model (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (W : WeierstrassCurve ℤ) (C : VariableChange ℚ),
      W.Δ ≠ 0 ∧ C • E = W.baseChange ℚ ∧
      ∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ) := by
  obtain ⟨C₁, W₁, hΔ₁, hC₁⟩ := exists_short_integral_model E
  suffices ∀ (m : ℕ) (W : WeierstrassCurve ℤ), W.Δ.natAbs = m → W.Δ ≠ 0 →
      ∃ (W' : WeierstrassCurve ℤ) (C : VariableChange ℚ),
        W'.Δ ≠ 0 ∧ C • (W.baseChange ℚ) = W'.baseChange ℚ ∧
        ∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
          ((W'.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ) by
    obtain ⟨W', C₂, hΔ', hC₂, hmin'⟩ := this W₁.Δ.natAbs W₁ rfl hΔ₁
    exact ⟨W', C₂ * C₁, hΔ', by rw [mul_smul, hC₁, hC₂], hmin'⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro W hm hΔ
    by_cases hall : ∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
        ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ)
    · exact ⟨W, 1, hΔ, one_smul _ _, hall⟩
    · push Not at hall
      obtain ⟨v, hv⟩ := hall
      obtain ⟨C₀, W', hΔ', hlt, hC₀⟩ := step_reduce_disc W hΔ v hv
      obtain ⟨W'', C', hΔ'', hC', hmin''⟩ := ih W'.Δ.natAbs (hm ▸ hlt) W' rfl hΔ'
      exact ⟨W'', C' * C₀, hΔ'', by rw [mul_smul, hC₀, hC'], hmin''⟩

end GlobalMinimalSemistable

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro E hE hno_add
  obtain ⟨W, C, hΔ, hCE, hmin⟩ := GlobalMinimalSemistable.exists_global_minimal_model E
  refine ⟨W, C, hΔ, ?_, hCE⟩
  by_contra hnotcop
  have hgcd_ne : Nat.gcd W.c₄.natAbs W.Δ.natAbs ≠ 1 := by
    intro hg
    apply hnotcop
    refine ⟨Int.gcdA W.c₄ W.Δ, Int.gcdB W.c₄ W.Δ, ?_⟩
    have hbez := Int.gcd_eq_gcd_ab W.c₄ W.Δ
    have hg' : Int.gcd W.c₄ W.Δ = 1 := hg
    rw [hg', Nat.cast_one] at hbez
    linarith
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hgcd_ne
  have hpc4 : (p : ℤ) ∣ W.c₄ := Int.natCast_dvd.mpr (hpdvd.trans (Nat.gcd_dvd_left _ _))
  have hpΔ : (p : ℤ) ∣ W.Δ := Int.natCast_dvd.mpr (hpdvd.trans (Nat.gcd_dvd_right _ _))
  let p' : Nat.Primes := ⟨p, hp⟩
  let : Fact (p : ℕ).Prime := ⟨hp⟩
  let v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm p'
  let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  have hqp : (q : ℕ) = p := by
    change ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ))
      ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm p') : ℕ) = p
    rw [(Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).apply_symm_apply p']
  let : Fact (q : ℕ).Prime := ⟨q.2⟩
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let WK : WeierstrassCurve K := (W.baseChange ℚ).baseChange K
  let EK : WeierstrassCurve K := E.baseChange K
  let Emin : WeierstrassCurve K := EK.minimal R
  have hWK_min : WK.IsMinimal R := hmin v
  have hEmin_min : Emin.IsMinimal R := inferInstance
  let e₁ : R ≃+* ℤ_[q] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField R ≃+* ZMod q :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  have hlt_of_dvd : ∀ z : ℤ, (p : ℤ) ∣ z →
      IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (z : R)) < 1 := by
    intro z hd
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
    change (z : R) ∈ IsLocalRing.maximalIdeal R
    rw [← IsLocalRing.residue_eq_zero_iff]
    apply e.injective
    have hdq : ((q : ℕ) : ℤ) ∣ z := by rwa [hqp]
    have hz : (z : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z q).mpr hdq
    simpa [e] using hz
  have hWK_Δ_lt : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) WK.Δ < 1 := by
    have h1 : WK.Δ = algebraMap R K (W.Δ : R) := by
      simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    rw [h1]; exact hlt_of_dvd W.Δ hpΔ
  have hWK_c4_lt : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) WK.c₄ < 1 := by
    have h1 : WK.c₄ = algebraMap R K (W.c₄ : R) := by
      simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
    rw [h1]; exact hlt_of_dvd W.c₄ hpc4
  let C_E : WeierstrassCurve.VariableChange K := (EK.exists_isMinimal R).choose
  have hCEmin : C_E • EK = Emin := rfl
  have hCK : C.map (algebraMap ℚ K) • EK = WK := by
    have h := congrArg (fun X : WeierstrassCurve ℚ => X.baseChange K) hCE
    simpa [EK, WK, WeierstrassCurve.baseChange, ← WeierstrassCurve.map_variableChange] using h
  let D : WeierstrassCurve.VariableChange K := C_E * (C.map (algebraMap ℚ K))⁻¹
  have hDW : D • WK = Emin := by
    dsimp only [D]
    rw [mul_smul, ← hCK, inv_smul_smul, hCEmin]
  have hval_Δ : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) Emin.Δ =
      IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) WK.Δ := by
    have hle1 : WeierstrassCurve.valuation_Δ_aux R Emin ≤ WeierstrassCurve.valuation_Δ_aux R WK := by
      by_cases h : WeierstrassCurve.valuation_Δ_aux R WK ≤ WeierstrassCurve.valuation_Δ_aux R Emin
      · simpa only [one_smul, hDW] using
          hWK_min.val_Δ_maximal.2 (show (D • WK).IsIntegral R by rw [hDW]; infer_instance)
            (by simpa only [one_smul, hDW] using h)
      · exact le_of_not_ge h
    have hle2 : WeierstrassCurve.valuation_Δ_aux R WK ≤ WeierstrassCurve.valuation_Δ_aux R Emin := by
      have hDinv : D⁻¹ • Emin = WK := by rw [← hDW, inv_smul_smul]
      by_cases h : WeierstrassCurve.valuation_Δ_aux R Emin ≤ WeierstrassCurve.valuation_Δ_aux R WK
      · simpa only [one_smul, hDinv] using
          hEmin_min.val_Δ_maximal.2 (show (D⁻¹ • Emin).IsIntegral R by rw [hDinv]; infer_instance)
            (by simpa only [one_smul, hDinv] using h)
      · exact le_of_not_ge h
    have heq_aux : (WeierstrassCurve.valuation_Δ_aux R Emin : WithZero (Multiplicative ℤ)) =
        (WeierstrassCurve.valuation_Δ_aux R WK : WithZero (Multiplicative ℤ)) :=
      congrArg Subtype.val (le_antisymm hle1 hle2)
    rwa [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R Emin,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R WK] at heq_aux
  have hWK_Δ_ne : WK.Δ ≠ 0 := by
    have hq : WK.Δ = algebraMap ℚ K (W.Δ : ℚ) := by
      simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    rw [hq]
    exact fun h0 => hΔ (Int.cast_injective (α := ℚ)
      ((map_eq_zero_iff (algebraMap ℚ K) (RingHom.injective _)).mp h0))
  have hDu_inv : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
      ((D.u⁻¹ : Kˣ) : K) = 1 := by
    have hmul : (IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
        ((D.u⁻¹ : Kˣ) : K)) ^ 12 *
        IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) WK.Δ =
        IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) WK.Δ := by
      rw [← map_pow, ← map_mul, ← WeierstrassCurve.variableChange_Δ, hDW, hval_Δ]
    have hpow1 := mul_right_cancel₀ ((Valuation.ne_zero_iff _).mpr hWK_Δ_ne) (hmul.trans (one_mul _).symm)
    rcases lt_trichotomy (IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) ((D.u⁻¹ : Kˣ) : K)) 1 with hlt | heq | hgt
    · exact absurd hpow1 (pow_lt_one₀ zero_le' hlt (by norm_num)).ne
    · exact heq
    · exact absurd hpow1 (one_lt_pow₀ hgt (by norm_num)).ne'
  have hval_c4 : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) Emin.c₄ =
      IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) WK.c₄ := by
    rw [← hDW, WeierstrassCurve.variableChange_c₄, map_mul, map_pow, hDu_inv, one_pow, one_mul]
  exact hno_add v
    { toIsMinimal := hEmin_min
      badReduction := hval_Δ.symm ▸ hWK_Δ_lt
      additiveReduction := hval_c4.symm ▸ hWK_c4_lt }
