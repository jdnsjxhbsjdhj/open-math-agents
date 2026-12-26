import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proves `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1.H1`:
Every locally semistable elliptic curve `E : WeierstrassCurve ℚ` admits a globally minimal
semistable integral model `W : WeierstrassCurve ℤ` with `W.Δ ≠ 0`, `IsCoprime W.c₄ W.Δ`, and
`(W.baseChange ℚ).LFunction = E.LFunction`.

Key components proved unconditionally:
1. DVR integrality lemma (Silverman VII.1.3(b)): if `W` and `C • W` are both integral over a DVR
   `R` and `v(C.u) ≤ 1`, then `C.r, C.s, C.t ∈ R`.
2. Invariance of `WeierstrassCurve.localPolynomial` and `WeierstrassCurve.LFunction` under
   admissible `VariableChange` (for elliptic curves over `ℚ`).
3. Existence of a global minimal integral model over `ℤ` by minimizing `|W.Δ|` and approximating
   local minimalizing variable changes via `PadicInt.appr` and `PadicInt.toZModPow`.
4. Deduction of `IsCoprime W.c₄ W.Δ` from local semistability at every finite place of `ℚ`.
-/

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H1

open Polynomial IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical

/- ### Part 1: DVR integrality lemma for variable changes -/

private lemma lt_of_pow_lt_pow_val {a b : WithZero (Multiplicative ℤ)} {n : ℕ}
    (h : a ^ n < b ^ n) : a < b := by
  by_contra hle
  exact not_le_of_gt h (pow_le_pow_left₀ zero_le (not_lt.mp hle) n)

private lemma val_nat_le_one {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] (n : ℕ) :
    IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
      (n : K) ≤ 1 := by
  have hcast : (n : K) = algebraMap R K (n : R) := by simp
  rw [hcast]
  exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _

private lemma val_isIntegral_coeffs {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsIntegral R] :
    let val := IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
    val W.a₁ ≤ 1 ∧ val W.a₂ ≤ 1 ∧ val W.a₃ ≤ 1 ∧ val W.a₄ ≤ 1 ∧ val W.a₆ ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← W.integralModel_a₁_eq R]; exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  · rw [← W.integralModel_a₂_eq R]; exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  · rw [← W.integralModel_a₃_eq R]; exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  · rw [← W.integralModel_a₄_eq R]; exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  · rw [← W.integralModel_a₆_eq R]; exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _

private lemma variableChange_integral_of_isIntegral {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsIntegral R] (C : VariableChange K) [(C • W).IsIntegral R]
    (hu : IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
      (C.u : K) ≤ 1) :
    let val := IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
    val C.r ≤ 1 ∧ val C.s ≤ 1 ∧ val C.t ≤ 1 := by
  let val := IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
  obtain ⟨ha1, ha2, ha3, ha4, ha6⟩ := val_isIntegral_coeffs (R := R) W
  obtain ⟨hb1, hb2, hb3, hb4, hb6⟩ := val_isIntegral_coeffs (R := R) (C • W)
  have hu_inv : ∀ k : ℕ, (C.u : K) ^ k * (↑C.u⁻¹ : K) ^ k = 1 := fun k => by
    rw [← mul_pow]; simp
  have heq1 : (C.u : K) * (C • W).a₁ = W.a₁ + 2 * C.s := by
    rw [WeierstrassCurve.variableChange_a₁, ← mul_assoc]; simp
  have heq2 : (C.u : K) ^ 2 * (C • W).a₂ = W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2 := by
    rw [WeierstrassCurve.variableChange_a₂, ← mul_assoc, hu_inv 2, one_mul]
  have heq3 : (C.u : K) ^ 3 * (C • W).a₃ = W.a₃ + C.r * W.a₁ + 2 * C.t := by
    rw [WeierstrassCurve.variableChange_a₃, ← mul_assoc, hu_inv 3, one_mul]
  have heq4 : (C.u : K) ^ 4 * (C • W).a₄ =
      W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 -
        2 * C.s * C.t := by
    rw [WeierstrassCurve.variableChange_a₄, ← mul_assoc, hu_inv 4, one_mul]
  have heq6 : (C.u : K) ^ 6 * (C • W).a₆ =
      W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
        C.r * C.t * W.a₁ := by
    rw [WeierstrassCurve.variableChange_a₆, ← mul_assoc, hu_inv 6, one_mul]
  have hmul_le : ∀ {x y : K}, val y ≤ 1 → val (x * y) ≤ val x := fun {x y} hy => by
    rw [map_mul]; exact mul_le_of_le_one_right zero_le hy
  have hprod_le1 : ∀ {x y : K}, val x ≤ 1 → val y ≤ 1 → val (x * y) ≤ 1 := fun hx hy =>
    (hmul_le hy).trans hx
  have hpow_le1 : ∀ {x : K} (n : ℕ), val x ≤ 1 → val (x ^ n) ≤ 1 := fun n hx => by
    rw [map_pow]; exact pow_le_one₀ zero_le hx
  have h2_le1 : val (2 : K) ≤ 1 := by simpa using val_nat_le_one (R := R) (K := K) 2
  have h3_le1 : val (3 : K) ≤ 1 := by simpa using val_nat_le_one (R := R) (K := K) 3
  have hv2s : val (2 * C.s) ≤ 1 := by
    have h : 2 * C.s = (C.u : K) * (C • W).a₁ - W.a₁ := by linear_combination -heq1
    rw [h]
    exact val.map_sub_le (hprod_le1 hu hb1) ha1
  have hrt : val C.r ≤ 1 ∧ val C.t ≤ 1 := by
    by_contra hnot
    have hM_gt : 1 < max (val C.r ^ 3) (val C.t ^ 2) := by
      rcases not_and_or.mp hnot with hr | ht
      · exact lt_of_lt_of_le (one_lt_pow₀ (not_le.mp hr) (by norm_num)) (le_max_left _ _)
      · exact lt_of_lt_of_le (one_lt_pow₀ (not_le.mp ht) (by norm_num)) (le_max_right _ _)
    set M := max (val C.r ^ 3) (val C.t ^ 2)
    have hr3_le : val C.r ^ 3 ≤ M := le_max_left _ _
    have ht2_le : val C.t ^ 2 ≤ M := le_max_right _ _
    have hr_lt_M : val C.r < M := by
      by_cases hr1 : val C.r ≤ 1
      · exact hr1.trans_lt hM_gt
      · have hgt : 1 < val C.r := not_le.mp hr1
        have : val C.r < val C.r ^ 3 := by
          simpa [pow_one] using pow_lt_pow_right₀ hgt (by norm_num : 1 < 3)
        exact this.trans_le hr3_le
    have hr2_lt_M : val C.r ^ 2 < M := by
      by_cases hr1 : val C.r ≤ 1
      · exact (pow_le_one₀ zero_le hr1).trans_lt hM_gt
      · have hgt : 1 < val C.r := not_le.mp hr1
        have : val C.r ^ 2 < val C.r ^ 3 := pow_lt_pow_right₀ hgt (by norm_num : 2 < 3)
        exact this.trans_le hr3_le
    have ht_lt_M : val C.t < M := by
      by_cases ht1 : val C.t ≤ 1
      · exact ht1.trans_lt hM_gt
      · have hgt : 1 < val C.t := not_le.mp ht1
        have : val C.t < val C.t ^ 2 := by
          simpa [pow_one] using pow_lt_pow_right₀ hgt (by norm_num : 1 < 2)
        exact this.trans_le ht2_le
    have hrt_lt_M : val C.r * val C.t < M := by
      apply lt_of_pow_lt_pow_val (n := 6)
      have h6 : (val C.r * val C.t) ^ 6 = (val C.r ^ 3) ^ 2 * (val C.t ^ 2) ^ 3 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
      rw [h6]
      have hle5 : (val C.r ^ 3) ^ 2 * (val C.t ^ 2) ^ 3 ≤ M ^ 2 * M ^ 3 := by gcongr
      have h5lt6 : M ^ 2 * M ^ 3 < M ^ 6 := by
        rw [← pow_add]
        exact pow_lt_pow_right₀ hM_gt (by norm_num)
      exact hle5.trans_lt h5lt6
    have hdiff_lt : val (C.r ^ 3 - C.t ^ 2) < M := by
      have hrew : C.r ^ 3 - C.t ^ 2 =
          ((C.u : K) ^ 6 * (C • W).a₆ - W.a₆) +
          (-(C.r * W.a₄) - C.r ^ 2 * W.a₂) +
          (C.t * W.a₃ + C.r * C.t * W.a₁) := by linear_combination -heq6
      rw [hrew]
      have t1 : val ((C.u : K) ^ 6 * (C • W).a₆ - W.a₆) < M :=
        (val.map_sub _ _).trans_lt (max_lt ((hprod_le1 (hpow_le1 6 hu) hb6).trans_lt hM_gt)
          (ha6.trans_lt hM_gt))
      have t2 : val (-(C.r * W.a₄) - C.r ^ 2 * W.a₂) < M := by
        refine (val.map_sub _ _).trans_lt (max_lt ?_ ?_)
        · rw [Valuation.map_neg]; exact (hmul_le ha4).trans_lt hr_lt_M
        · exact (hmul_le ha2).trans_lt (by simpa [map_pow] using hr2_lt_M)
      have t3 : val (C.t * W.a₃ + C.r * C.t * W.a₁) < M := by
        refine (val.map_add _ _).trans_lt (max_lt ?_ ?_)
        · exact (hmul_le ha3).trans_lt ht_lt_M
        · exact (hmul_le ha1).trans_lt (by simpa [map_mul] using hrt_lt_M)
      exact (val.map_add _ _).trans_lt (max_lt ((val.map_add _ _).trans_lt (max_lt t1 t2)) t3)
    have heq_r3_t2 : val C.r ^ 3 = val C.t ^ 2 := by
      rcases lt_trichotomy (val C.r ^ 3) (val C.t ^ 2) with hlt | heq | hgt
      · exfalso
        have h1 : val (C.r ^ 3 - C.t ^ 2) = val (C.t ^ 2) := by
          rw [sub_eq_add_neg, val.map_add_eq_of_lt_right (by simpa [map_pow] using hlt),
            Valuation.map_neg]
        rw [h1, map_pow] at hdiff_lt
        have hMeq : M = val C.t ^ 2 := max_eq_right hlt.le
        exact lt_irrefl _ (hMeq ▸ hdiff_lt)
      · exact heq
      · exfalso
        have h1 : val (C.r ^ 3 - C.t ^ 2) = val (C.r ^ 3) := by
          rw [sub_eq_add_neg, val.map_add_eq_of_lt_left (by simpa [map_pow] using hgt)]
        rw [h1, map_pow] at hdiff_lt
        have hMeq : M = val C.r ^ 3 := max_eq_left hgt.le
        exact lt_irrefl _ (hMeq ▸ hdiff_lt)
    have hr_gt1 : 1 < val C.r := by
      apply lt_of_pow_lt_pow_val (n := 3)
      rw [one_pow]
      have : val C.r ^ 3 = M := by simp [M, heq_r3_t2]
      exact this ▸ hM_gt
    have ht_gt1 : 1 < val C.t := by
      apply lt_of_pow_lt_pow_val (n := 2)
      rw [one_pow]
      have : val C.t ^ 2 = M := by simp [M, heq_r3_t2]
      exact this ▸ hM_gt
    have hr_lt_t : val C.r < val C.t := by
      apply lt_of_pow_lt_pow_val (n := 2)
      rw [← heq_r3_t2]
      exact pow_lt_pow_right₀ hr_gt1 (by norm_num)
    have hs2_le_r : val C.s ^ 2 ≤ val C.r := by
      by_contra hgt
      have hlt : val C.r < val C.s ^ 2 := not_le.mp hgt
      have hs_gt1 : 1 < val C.s := by
        apply lt_of_pow_lt_pow_val (n := 2)
        rw [one_pow]
        exact hr_gt1.trans hlt
      have hs_lt_s2 : val C.s < val C.s ^ 2 := by
        simpa [pow_one] using pow_lt_pow_right₀ hs_gt1 (by norm_num : 1 < 2)
      have hrew : C.s ^ 2 = (W.a₂ - (C.u : K) ^ 2 * (C • W).a₂) + (3 * C.r - C.s * W.a₁) := by
        linear_combination heq2
      have hbound : val (C.s ^ 2) < val C.s ^ 2 := by
        rw [hrew]
        have t1 : val (W.a₂ - (C.u : K) ^ 2 * (C • W).a₂) < val C.s ^ 2 :=
          (val.map_sub _ _).trans_lt (max_lt (ha2.trans_lt (hr_gt1.trans hlt))
            ((hprod_le1 (hpow_le1 2 hu) hb2).trans_lt (hr_gt1.trans hlt)))
        have t2 : val (3 * C.r - C.s * W.a₁) < val C.s ^ 2 := by
          refine (val.map_sub _ _).trans_lt (max_lt ?_ ?_)
          · rw [map_mul]
            exact (mul_le_of_le_one_left zero_le h3_le1).trans_lt hlt
          · exact (hmul_le ha1).trans_lt hs_lt_s2
        exact (val.map_add _ _).trans_lt (max_lt t1 t2)
      rw [map_pow] at hbound
      exact lt_irrefl _ hbound
    by_cases h2lt : val (2 : K) < 1
    · have h3eq : val (3 : K) = 1 := by
        have h3add : (3 : K) = (2 : K) + (1 : K) := by norm_num
        rw [h3add, val.map_add_eq_of_lt_right (by simpa using h2lt), map_one]
      have hrew : 3 * C.r ^ 2 =
          ((C.u : K) ^ 4 * (C • W).a₄ - W.a₄) +
          (C.s * W.a₃ - 2 * C.r * W.a₂) +
          (C.t * W.a₁ + C.r * C.s * W.a₁) +
          (2 * C.s) * C.t := by linear_combination -heq4
      have hr2_gt1 : 1 < val C.r ^ 2 := one_lt_pow₀ hr_gt1 (by norm_num)
      have ht_lt_r2 : val C.t < val C.r ^ 2 := by
        apply lt_of_pow_lt_pow_val (n := 2)
        rw [← heq_r3_t2, ← pow_mul]
        exact pow_lt_pow_right₀ hr_gt1 (by norm_num)
      have hs_lt_r2 : val C.s < val C.r ^ 2 := by
        apply lt_of_pow_lt_pow_val (n := 2)
        rw [← pow_mul]
        exact hs2_le_r.trans_lt (by simpa [pow_one] using pow_lt_pow_right₀ hr_gt1 (by norm_num : 1 < 4))
      have hrs_lt_r2 : val C.r * val C.s < val C.r ^ 2 := by
        apply lt_of_pow_lt_pow_val (n := 2)
        rw [mul_pow, ← pow_mul]
        have hle : val C.r ^ 2 * val C.s ^ 2 ≤ val C.r ^ 2 * val C.r := by gcongr
        have h3 : val C.r ^ 2 * val C.r = val C.r ^ 3 := (pow_succ (val C.r) 2).symm
        rw [h3] at hle
        exact hle.trans_lt (pow_lt_pow_right₀ hr_gt1 (by norm_num))
      have hbound : val (3 * C.r ^ 2) < val C.r ^ 2 := by
        rw [hrew]
        have t1 : val ((C.u : K) ^ 4 * (C • W).a₄ - W.a₄) < val C.r ^ 2 :=
          (val.map_sub _ _).trans_lt (max_lt ((hprod_le1 (hpow_le1 4 hu) hb4).trans_lt hr2_gt1)
            (ha4.trans_lt hr2_gt1))
        have t2 : val (C.s * W.a₃ - 2 * C.r * W.a₂) < val C.r ^ 2 := by
          refine (val.map_sub _ _).trans_lt (max_lt ((hmul_le ha3).trans_lt hs_lt_r2) ?_)
          have : val (2 * C.r * W.a₂) ≤ val C.r := by
            calc val (2 * C.r * W.a₂) ≤ val (2 * C.r) := hmul_le ha2
              _ = val (2 : K) * val C.r := map_mul val _ _
              _ ≤ val C.r := mul_le_of_le_one_left zero_le h2_le1
          exact this.trans_lt (by simpa [pow_one] using pow_lt_pow_right₀ hr_gt1 (by norm_num : 1 < 2))
        have t3 : val (C.t * W.a₁ + C.r * C.s * W.a₁) < val C.r ^ 2 := by
          refine (val.map_add _ _).trans_lt (max_lt ((hmul_le ha1).trans_lt ht_lt_r2) ?_)
          exact (hmul_le ha1).trans_lt (by simpa [map_mul] using hrs_lt_r2)
        have t4 : val ((2 * C.s) * C.t) < val C.r ^ 2 := by
          rw [map_mul]
          exact (mul_le_of_le_one_left zero_le hv2s).trans_lt ht_lt_r2
        exact (val.map_add _ _).trans_lt (max_lt ((val.map_add _ _).trans_lt
          (max_lt ((val.map_add _ _).trans_lt (max_lt t1 t2)) t3)) t4)
      rw [map_mul, h3eq, one_mul, map_pow] at hbound
      exact lt_irrefl _ hbound
    · have h2eq : val (2 : K) = 1 := le_antisymm h2_le1 (not_lt.mp h2lt)
      have hrew : 2 * C.t = ((C.u : K) ^ 3 * (C • W).a₃ - W.a₃) - C.r * W.a₁ := by
        linear_combination -heq3
      have hbound : val (2 * C.t) < val C.t := by
        rw [hrew]
        have t1 : val ((C.u : K) ^ 3 * (C • W).a₃ - W.a₃) < val C.t :=
          (val.map_sub _ _).trans_lt (max_lt ((hprod_le1 (hpow_le1 3 hu) hb3).trans_lt ht_gt1)
            (ha3.trans_lt ht_gt1))
        have t2 : val (C.r * W.a₁) < val C.t := (hmul_le ha1).trans_lt hr_lt_t
        exact (val.map_sub _ _).trans_lt (max_lt t1 t2)
      rw [map_mul, h2eq, one_mul] at hbound
      exact lt_irrefl _ hbound
  refine ⟨hrt.1, ?_, hrt.2⟩
  by_contra hs_gt
  have hs1 : 1 < val C.s := not_le.mp hs_gt
  have hs_lt_s2 : val C.s < val C.s ^ 2 := by
    simpa [pow_one] using pow_lt_pow_right₀ hs1 (by norm_num : 1 < 2)
  have hs2_gt1 : 1 < val C.s ^ 2 := hs1.trans hs_lt_s2
  have hrew : C.s ^ 2 = (W.a₂ - (C.u : K) ^ 2 * (C • W).a₂) + (3 * C.r - C.s * W.a₁) := by
    linear_combination heq2
  have hbound : val (C.s ^ 2) < val C.s ^ 2 := by
    rw [hrew]
    have t1 : val (W.a₂ - (C.u : K) ^ 2 * (C • W).a₂) < val C.s ^ 2 :=
      (val.map_sub _ _).trans_lt (max_lt (ha2.trans_lt hs2_gt1)
        ((hprod_le1 (hpow_le1 2 hu) hb2).trans_lt hs2_gt1))
    have t2 : val (3 * C.r - C.s * W.a₁) < val C.s ^ 2 :=
      (val.map_sub _ _).trans_lt (max_lt ((hprod_le1 h3_le1 hrt.1).trans_lt hs2_gt1)
        ((hmul_le ha1).trans_lt hs_lt_s2))
    exact (val.map_add _ _).trans_lt (max_lt t1 t2)
  rw [map_pow] at hbound
  exact lt_irrefl _ hbound

/- ### Part 2: Invariance of `localPolynomial` and `LFunction` under `VariableChange` -/

private lemma nonsingular_zero_iff_scale {κ : Type*} [Field κ] (W : WeierstrassCurve κ)
    (u : κˣ) (s : κ) :
    (VariableChange.mk u 0 s 0 • W).toAffine.Nonsingular 0 0 ↔ W.toAffine.Nonsingular 0 0 := by
  simp only [WeierstrassCurve.Affine.nonsingular_zero, WeierstrassCurve.variableChange_a₆,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    mul_zero, zero_mul, add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 3 ≠ 0)]
  have hu3 : ((u⁻¹ : κˣ) : κ) ^ 3 ≠ 0 := pow_ne_zero 3 u⁻¹.ne_zero
  have hu4 : ((u⁻¹ : κˣ) : κ) ^ 4 ≠ 0 := pow_ne_zero 4 u⁻¹.ne_zero
  have hu6 : ((u⁻¹ : κˣ) : κ) ^ 6 ≠ 0 := pow_ne_zero 6 u⁻¹.ne_zero
  constructor
  · rintro ⟨h6, h3 | h4⟩
    · exact ⟨(mul_eq_zero.mp h6).resolve_left hu6, Or.inl (right_ne_zero_of_mul h3)⟩
    · refine ⟨(mul_eq_zero.mp h6).resolve_left hu6, ?_⟩
      by_cases h3' : W.a₃ = 0
      · right; intro h4'; apply h4; simp [h3', h4']
      · exact Or.inl h3'
  · rintro ⟨h6, h3 | h4⟩
    · exact ⟨by simp [h6], Or.inl (mul_ne_zero hu3 h3)⟩
    · refine ⟨by simp [h6], ?_⟩
      by_cases h3' : W.a₃ = 0
      · right; exact mul_ne_zero hu4 (by simp [h3', h4])
      · exact Or.inl (mul_ne_zero hu3 h3')

private def vcCoord {κ : Type*} [CommRing κ] (C : VariableChange κ) (xy : κ × κ) : κ × κ :=
  ((C.u : κ) ^ 2 * xy.1 + C.r, (C.u : κ) ^ 3 * xy.2 + (C.u : κ) ^ 2 * C.s * xy.1 + C.t)

private lemma vcCoord_comp {κ : Type*} [CommRing κ] (C C' : VariableChange κ) (xy : κ × κ) :
    vcCoord C' (vcCoord C xy) = vcCoord (C * C') xy := by
  ext <;> simp only [vcCoord, VariableChange.mul_def, Units.val_mul] <;> ring

private lemma vcCoord_one {κ : Type*} [CommRing κ] (xy : κ × κ) :
    vcCoord (1 : VariableChange κ) xy = xy := by
  ext <;> simp [vcCoord, VariableChange.one_def]

private lemma nonsingular_variableChange_iff {κ : Type*} [Field κ] (W : WeierstrassCurve κ)
    (C : VariableChange κ) (xy : κ × κ) :
    (C • W).toAffine.Nonsingular xy.1 xy.2 ↔
      W.toAffine.Nonsingular (vcCoord C xy).1 (vcCoord C xy).2 := by
  have hmul : VariableChange.mk 1 xy.1 0 xy.2 * C =
      VariableChange.mk C.u 0 C.s 0 *
        VariableChange.mk 1 (vcCoord C xy).1 0 (vcCoord C xy).2 := by
    ext <;> simp only [VariableChange.mul_def, vcCoord, Units.val_one, one_mul, mul_one,
      mul_zero, zero_add, add_zero, one_pow] <;> ring
  have hcurve : VariableChange.mk 1 xy.1 0 xy.2 • (C • W) =
      VariableChange.mk C.u 0 C.s 0 •
        (VariableChange.mk 1 (vcCoord C xy).1 0 (vcCoord C xy).2 • W) := by
    rw [← mul_smul, hmul, mul_smul]
  rw [(C • W).toAffine.nonsingular_iff_variableChange xy.1 xy.2,
    W.toAffine.nonsingular_iff_variableChange (vcCoord C xy).1 (vcCoord C xy).2]
  have hcurve' : (VariableChange.mk 1 xy.1 0 xy.2 • (C • W).toAffine).toAffine =
      (VariableChange.mk C.u 0 C.s 0 •
        (VariableChange.mk 1 (vcCoord C xy).1 0 (vcCoord C xy).2 • W)).toAffine :=
    congrArg WeierstrassCurve.toAffine hcurve
  rw [hcurve']
  exact nonsingular_zero_iff_scale _ C.u C.s

private lemma card_point_variableChange {κ : Type*} [Field κ] (W : WeierstrassCurve κ)
    (C : VariableChange κ) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have eSub : {xy : κ × κ // (C • W).toAffine.Nonsingular xy.1 xy.2} ≃
      {xy : κ × κ // W.toAffine.Nonsingular xy.1 xy.2} :=
    { toFun := fun p => ⟨vcCoord C p.1, (nonsingular_variableChange_iff W C p.1).mp p.2⟩
      invFun := fun p => ⟨vcCoord C⁻¹ p.1, by
        rw [nonsingular_variableChange_iff, vcCoord_comp, inv_mul_cancel, vcCoord_one]
        exact p.2⟩
      left_inv := fun p => Subtype.ext (by dsimp only; rw [vcCoord_comp, mul_inv_cancel, vcCoord_one])
      right_inv := fun p => Subtype.ext (by dsimp only; rw [vcCoord_comp, inv_mul_cancel, vcCoord_one]) }
  have ePt : (C • W).toAffine.Point ≃ W.toAffine.Point :=
    ((C • W).toAffine.nonsingularPointEquiv.trans (Equiv.optionCongr eSub)).trans
      W.toAffine.nonsingularPointEquiv.symm
  exact Nat.card_congr ePt

private noncomputable def splitPoly {R : Type*} [CommRing R] (W : WeierstrassCurve R) : R[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X - C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

private lemma splitPoly_variableChange {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (D : VariableChange R) :
    C ((D.u : R) ^ 6) * splitPoly (D • W) =
      (splitPoly W).comp (C (D.u : R) * X + C D.s) := by
  have hu : (D.u : R) * (↑D.u⁻¹ : R) = 1 := D.u.mul_inv
  have h1 : (D.u : R) ^ 6 * (D • W).c₄ = (D.u : R) ^ 2 * W.c₄ := by
    rw [WeierstrassCurve.variableChange_c₄]
    calc (D.u : R) ^ 6 * ((↑D.u⁻¹ : R) ^ 4 * W.c₄)
        = (D.u : R) ^ 2 * ((D.u : R) * (↑D.u⁻¹ : R)) ^ 4 * W.c₄ := by ring
      _ = (D.u : R) ^ 2 * W.c₄ := by rw [hu, one_pow, mul_one]
  have h2 : (D.u : R) ^ 6 * ((D • W).a₁ * (D • W).c₄) =
      (D.u : R) * (W.a₁ + 2 * D.s) * W.c₄ := by
    rw [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_c₄]
    calc (D.u : R) ^ 6 * ((↑D.u⁻¹ : R) * (W.a₁ + 2 * D.s) * ((↑D.u⁻¹ : R) ^ 4 * W.c₄))
        = (D.u : R) * (W.a₁ + 2 * D.s) * W.c₄ * ((D.u : R) * (↑D.u⁻¹ : R)) ^ 5 := by ring
      _ = (D.u : R) * (W.a₁ + 2 * D.s) * W.c₄ := by rw [hu, one_pow, mul_one]
  have h3 : (D.u : R) ^ 6 * (54 * (D • W).b₆ - 3 * (D • W).b₂ * (D • W).b₄ +
      (D • W).a₂ * (D • W).c₄) =
      (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄) -
        D.s * W.a₁ * W.c₄ - D.s ^ 2 * W.c₄ := by
    rw [WeierstrassCurve.variableChange_b₆, WeierstrassCurve.variableChange_b₂,
      WeierstrassCurve.variableChange_b₄, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_c₄]
    have hc4 : W.c₄ = W.b₂ ^ 2 - 24 * W.b₄ := rfl
    have hu6 : ((D.u : R) * (↑D.u⁻¹ : R)) ^ 6 = 1 := by rw [hu, one_pow]
    linear_combination
      (54 * (W.b₆ + 2 * D.r * W.b₄ + D.r ^ 2 * W.b₂ + 4 * D.r ^ 3) -
        3 * (W.b₂ + 12 * D.r) * (W.b₄ + D.r * W.b₂ + 6 * D.r ^ 2) +
        (W.a₂ - D.s * W.a₁ + 3 * D.r - D.s ^ 2) * W.c₄) * hu6 + 3 * D.r * hc4
  simp only [splitPoly, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp, Polynomial.pow_comp]
  rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul, h1, h2, h3]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

private lemma minimal_val_Δ_ge {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsMinimal R] (C : VariableChange K) [(C • W).IsIntegral R] :
    IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • W).Δ ≤
      IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ := by
  have hmax := (inferInstance : W.IsMinimal R).val_Δ_maximal.2 (inferInstance : (C • W).IsIntegral R)
  have hle : WeierstrassCurve.valuation_Δ_aux R (C • W) ≤ WeierstrassCurve.valuation_Δ_aux R W := by
    by_contra hlt
    have hgt : WeierstrassCurve.valuation_Δ_aux R W < WeierstrassCurve.valuation_Δ_aux R (C • W) :=
      not_le.mp hlt
    exact not_le_of_gt hgt (by simpa using hmax (by simpa using hgt.le))
  change (WeierstrassCurve.valuation_Δ_aux R (C • W)).1 ≤ (WeierstrassCurve.valuation_Δ_aux R W).1 at hle
  rwa [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (C • W),
    WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R W] at hle

private lemma localPolynomial_variableChange {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    (C • W).localPolynomial R = W.localPolynomial R := by
  let val := IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
  let M₁ := W.minimal R
  let M₂ := (C • W).minimal R
  let C₁ : VariableChange K := (W.exists_isMinimal R).choose
  let C₂ : VariableChange K := ((C • W).exists_isMinimal R).choose
  let D : VariableChange K := C₂ * C * C₁⁻¹
  have hDM : D • M₁ = M₂ := by
    change (C₂ * C * C₁⁻¹) • (C₁ • W) = C₂ • (C • W)
    rw [mul_smul, mul_smul, inv_smul_smul]
  have hDinvM : D⁻¹ • M₂ = M₁ := by rw [← hDM, inv_smul_smul]
  have hle1 : val M₂.Δ ≤ val M₁.Δ := by
    have : (D • M₁).IsIntegral R := hDM.symm ▸ inferInstance
    simpa [hDM] using minimal_val_Δ_ge (R := R) M₁ D
  have hle2 : val M₁.Δ ≤ val M₂.Δ := by
    have : (D⁻¹ • M₂).IsIntegral R := hDinvM.symm ▸ inferInstance
    simpa [hDinvM] using minimal_val_Δ_ge (R := R) M₂ D⁻¹
  have hΔ_eq : val M₂.Δ = val M₁.Δ := le_antisymm hle1 hle2
  have : M₁.IsElliptic := by
    change (C₁ • W).IsElliptic
    infer_instance
  have hvalΔ_ne : val M₁.Δ ≠ 0 := (Valuation.ne_zero_iff val).mpr M₁.isUnit_Δ.ne_zero
  have hΔ_rel : val M₂.Δ = val (↑D.u⁻¹ : K) ^ 12 * val M₁.Δ := by
    rw [← hDM, M₁.variableChange_Δ D, map_mul, map_pow]
  have huinv12 : val (↑D.u⁻¹ : K) ^ 12 = 1 := by
    have h1 : val (↑D.u⁻¹ : K) ^ 12 * val M₁.Δ = 1 * val M₁.Δ := by
      rw [one_mul, ← hΔ_rel, hΔ_eq]
    exact mul_right_cancel₀ hvalΔ_ne h1
  have huinv_eq : val (↑D.u⁻¹ : K) = 1 := by
    rcases lt_trichotomy (val (↑D.u⁻¹ : K)) 1 with hlt | heq | hgt
    · exact absurd huinv12 (ne_of_lt (pow_lt_one₀ zero_le hlt (by norm_num)))
    · exact heq
    · exact absurd huinv12 (ne_of_gt (one_lt_pow₀ hgt (by norm_num)))
  have hu_eq : val (D.u : K) = 1 := by
    have hmul : val (D.u : K) * val (↑D.u⁻¹ : K) = 1 := by
      rw [← map_mul]; simp
    rw [huinv_eq, mul_one] at hmul
    exact hmul
  have : (D • M₁).IsIntegral R := hDM.symm ▸ inferInstance
  obtain ⟨hr_le, hs_le, ht_le⟩ := variableChange_integral_of_isIntegral (R := R) M₁ D hu_eq.le
  obtain ⟨uR, huR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := R) hu_eq.le
  obtain ⟨uinvR, huinvR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := R) huinv_eq.le
  obtain ⟨rR, hrR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := R) hr_le
  obtain ⟨sR, hsR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := R) hs_le
  obtain ⟨tR, htR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := R) ht_le
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let uUnit : Rˣ :=
    { val := uR
      inv := uinvR
      val_inv := hinj (by rw [map_mul, huR, huinvR, map_one]; exact D.u.mul_inv)
      inv_val := hinj (by rw [map_mul, huinvR, huR, map_one]; exact D.u.inv_mul) }
  let DR : VariableChange R := ⟨uUnit, rR, sR, tR⟩
  have hDR_map : DR.baseChange K = D := by
    ext
    · exact huR
    · exact hrR
    · exact hsR
    · exact htR
  have hI_eq : DR • M₁.integralModel R = M₂.integralModel R := by
    have hbase : (DR • M₁.integralModel R).baseChange K = (M₂.integralModel R).baseChange K := by
      have h1 : (DR • M₁.integralModel R).baseChange K =
          DR.baseChange K • (M₁.integralModel R).baseChange K := by
        change (DR • M₁.integralModel R).map (algebraMap R K) =
          DR.map (algebraMap R K) • (M₁.integralModel R).map (algebraMap R K)
        exact (WeierstrassCurve.map_variableChange (M₁.integralModel R) DR (algebraMap R K)).symm
      rw [h1, hDR_map, WeierstrassCurve.baseChange_integralModel_eq,
        WeierstrassCurve.baseChange_integralModel_eq, hDM]
    ext
    · exact hinj (by simpa [WeierstrassCurve.baseChange] using congrArg WeierstrassCurve.a₁ hbase)
    · exact hinj (by simpa [WeierstrassCurve.baseChange] using congrArg WeierstrassCurve.a₂ hbase)
    · exact hinj (by simpa [WeierstrassCurve.baseChange] using congrArg WeierstrassCurve.a₃ hbase)
    · exact hinj (by simpa [WeierstrassCurve.baseChange] using congrArg WeierstrassCurve.a₄ hbase)
    · exact hinj (by simpa [WeierstrassCurve.baseChange] using congrArg WeierstrassCurve.a₆ hbase)
  have hred_eq : DR.map (IsLocalRing.residue R) • M₁.reduction R = M₂.reduction R := by
    simp only [WeierstrassCurve.reduction, WeierstrassCurve.map_variableChange, hI_eq]
  have hcard_eq : Nat.card (M₂.reduction R).toAffine.Point =
      Nat.card (M₁.reduction R).toAffine.Point := by
    rw [← hred_eq]
    exact card_point_variableChange (M₁.reduction R) (DR.map (IsLocalRing.residue R))
  have hc4_eq : val M₂.c₄ = val M₁.c₄ := by
    rw [← hDM, M₁.variableChange_c₄ D, map_mul, map_pow, huinv_eq, one_pow, one_mul]
  have hgood_iff : M₂.HasGoodReduction R ↔ M₁.HasGoodReduction R := by
    rw [WeierstrassCurve.hasGoodReduction_iff, WeierstrassCurve.hasGoodReduction_iff]
    exact ⟨fun h => ⟨inferInstance, hΔ_eq ▸ h.2⟩, fun h => ⟨inferInstance, hΔ_eq.symm ▸ h.2⟩⟩
  have hmult_iff : M₂.HasMultiplicativeReduction R ↔ M₁.HasMultiplicativeReduction R := by
    rw [WeierstrassCurve.hasMultiplicativeReduction_iff,
      WeierstrassCurve.hasMultiplicativeReduction_iff]
    exact ⟨fun h => ⟨inferInstance, hΔ_eq ▸ h.2.1, hc4_eq ▸ h.2.2⟩,
      fun h => ⟨inferInstance, hΔ_eq.symm ▸ h.2.1, hc4_eq.symm ▸ h.2.2⟩⟩
  have hsplit_iff : M₂.HasSplitMultiplicativeReduction R ↔ M₁.HasSplitMultiplicativeReduction R := by
    rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff,
      WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
    let φ : R →+* IsLocalRing.ResidueField R := algebraMap R (IsLocalRing.ResidueField R)
    have hs_iff : ((splitPoly (M₂.integralModel R)).map φ).Splits ↔
        ((splitPoly (M₁.integralModel R)).map φ).Splits := by
      have hpoly := congrArg (Polynomial.map φ) (splitPoly_variableChange (M₁.integralModel R) DR)
      rw [hI_eq, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_comp,
        Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.map_C] at hpoly
      have hu_ne : φ (DR.u : R) ≠ 0 := (DR.u.map φ.toMonoidHom).ne_zero
      have hu6_ne : φ ((DR.u : R) ^ 6) ≠ 0 := by rw [map_pow]; exact pow_ne_zero 6 hu_ne
      have hdeg : (Polynomial.C (φ (DR.u : R)) * X + Polynomial.C (φ DR.s)).natDegree = 1 := by
        have h1 : (Polynomial.C (φ (DR.u : R)) * X).natDegree = 1 := by
          rw [Polynomial.natDegree_C_mul hu_ne, Polynomial.natDegree_X]
        have hlt : (Polynomial.C (φ DR.s)).natDegree < (Polynomial.C (φ (DR.u : R)) * X).natDegree := by
          rw [Polynomial.natDegree_C, h1]; exact zero_lt_one
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h1]
      conv_rhs => rw [Polynomial.splits_iff_comp_splits_of_natDegree_eq_one hdeg, ← hpoly]
      constructor
      · intro h; exact h.C_mul _
      · intro h
        have h' := h.C_mul (φ ((DR.u : R) ^ 6))⁻¹
        rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu6_ne, map_one, one_mul] at h'
    exact ⟨fun ⟨hm, hs⟩ => ⟨hmult_iff.mp hm, hs_iff.mp hs⟩,
      fun ⟨hm, hs⟩ => ⟨hmult_iff.mpr hm, hs_iff.mpr hs⟩⟩
  unfold WeierstrassCurve.localPolynomial
  change (if M₂.HasGoodReduction R then
      (1 : ℤ[X]) - Polynomial.C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
        (Nat.card (M₂.reduction R).toAffine.Point : ℤ)) * X +
        Polynomial.C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2
    else if M₂.HasSplitMultiplicativeReduction R then (1 : ℤ[X]) - X
    else if M₂.HasMultiplicativeReduction R then (1 : ℤ[X]) + X
    else 1) =
    (if M₁.HasGoodReduction R then
      (1 : ℤ[X]) - Polynomial.C ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1 -
        (Nat.card (M₁.reduction R).toAffine.Point : ℤ)) * X +
        Polynomial.C (Nat.card (IsLocalRing.ResidueField R) : ℤ) * X ^ 2
    else if M₁.HasSplitMultiplicativeReduction R then (1 : ℤ[X]) - X
    else if M₁.HasMultiplicativeReduction R then (1 : ℤ[X]) + X
    else 1)
  simp only [hgood_iff, hsplit_iff, hmult_iff, hcard_eq]

private lemma LFunction_variableChange (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (C : VariableChange ℚ) : (C • E).LFunction = E.LFunction := by
  unfold WeierstrassCurve.LFunction
  congr 1
  funext v
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  congr 2
  have hbc : (C • E).baseChange (v.adicCompletion ℚ) =
      C.baseChange (v.adicCompletion ℚ) • E.baseChange (v.adicCompletion ℚ) := by
    change (C • E).map (algebraMap ℚ (v.adicCompletion ℚ)) =
      C.map (algebraMap ℚ (v.adicCompletion ℚ)) • E.map (algebraMap ℚ (v.adicCompletion ℚ))
    exact (WeierstrassCurve.map_variableChange E C (algebraMap ℚ (v.adicCompletion ℚ))).symm
  rw [hbc]
  have : (E.baseChange (v.adicCompletion ℚ)).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    change IsUnit (E.map (algebraMap ℚ (v.adicCompletion ℚ))).Δ
    rw [WeierstrassCurve.map_Δ]
    exact E.isUnit_Δ.map _
  exact congrArg ((↑) : ℤ[X] → PowerSeries ℤ)
    (localPolynomial_variableChange (R := v.adicCompletionIntegers ℚ)
      (E.baseChange (v.adicCompletion ℚ)) (C.baseChange (v.adicCompletion ℚ)))

/- ### Part 3: Global minimal integral model over `ℤ` -/

private lemma exists_integral_model_rat (E : WeierstrassCurve ℚ) :
    ∃ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ), C • E = W.baseChange ℚ := by
  let d : ℕ := E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den
  have hd_pos : 0 < d := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos E.a₁.pos E.a₂.pos) E.a₃.pos) E.a₄.pos)
      E.a₆.pos
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let u : ℚˣ := (Units.mk0 (d : ℚ) hd_ne)⁻¹
  let C : VariableChange ℚ := ⟨u, 0, 0, 0⟩
  have hu_inv : ((C.u⁻¹ : ℚˣ) : ℚ) = (d : ℚ) := by simp [C, u]
  have hmul_int : ∀ (q : ℚ) (k : ℕ), 1 ≤ k → q.den ∣ d → ∃ z : ℤ, (d : ℚ) ^ k * q = (z : ℚ) := by
    intro q k hk hdiv
    obtain ⟨m, hm⟩ := hdiv
    refine ⟨(d : ℤ) ^ (k - 1) * (m : ℤ) * q.num, ?_⟩
    have hdk : (d : ℚ) ^ k = (d : ℚ) ^ (k - 1) * (d : ℚ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    have hdm : (d : ℚ) * q = (m : ℚ) * (q.num : ℚ) := by
      calc (d : ℚ) * q = (m : ℚ) * ((q.den : ℚ) * q) := by
            rw [hm]; push_cast; ring
        _ = (m : ℚ) * (q.num : ℚ) := by rw [mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num]
    calc (d : ℚ) ^ k * q = (d : ℚ) ^ (k - 1) * ((d : ℚ) * q) := by rw [hdk, mul_assoc]
      _ = (d : ℚ) ^ (k - 1) * ((m : ℚ) * (q.num : ℚ)) := by rw [hdm]
      _ = (((d : ℤ) ^ (k - 1) * (m : ℤ) * q.num : ℤ) : ℚ) := by push_cast; ring
  obtain ⟨z1, hz1⟩ := hmul_int E.a₁ 1 (by norm_num)
    ⟨E.a₂.den * E.a₃.den * E.a₄.den * E.a₆.den, by dsimp [d]; ring⟩
  obtain ⟨z2, hz2⟩ := hmul_int E.a₂ 2 (by norm_num)
    ⟨E.a₁.den * E.a₃.den * E.a₄.den * E.a₆.den, by dsimp [d]; ring⟩
  obtain ⟨z3, hz3⟩ := hmul_int E.a₃ 3 (by norm_num)
    ⟨E.a₁.den * E.a₂.den * E.a₄.den * E.a₆.den, by dsimp [d]; ring⟩
  obtain ⟨z4, hz4⟩ := hmul_int E.a₄ 4 (by norm_num)
    ⟨E.a₁.den * E.a₂.den * E.a₃.den * E.a₆.den, by dsimp [d]; ring⟩
  obtain ⟨z6, hz6⟩ := hmul_int E.a₆ 6 (by norm_num)
    ⟨E.a₁.den * E.a₂.den * E.a₃.den * E.a₄.den, by dsimp [d]; ring⟩
  refine ⟨C, ⟨z1, z2, z3, z4, z6⟩, ?_⟩
  ext
  · simp [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.baseChange, C, hu_inv, ← hz1]
  · simp [WeierstrassCurve.variableChange_a₂, WeierstrassCurve.baseChange, C, hu_inv, ← hz2]
  · simp [WeierstrassCurve.variableChange_a₃, WeierstrassCurve.baseChange, C, hu_inv, ← hz3]
  · simp [WeierstrassCurve.variableChange_a₄, WeierstrassCurve.baseChange, C, hu_inv, ← hz4]
  · simp [WeierstrassCurve.variableChange_a₆, WeierstrassCurve.baseChange, C, hu_inv, ← hz6]

private lemma toZModPow_eq_of_appr {p : ℕ} [Fact p.Prime] {m n : ℕ} (hmn : m ≤ n) (x : ℤ_[p]) :
    PadicInt.toZModPow m x = PadicInt.toZModPow m ((x.appr n : ℤ) : ℤ_[p]) := by
  have hspec := PadicInt.appr_spec n x
  rw [Ideal.mem_span_singleton] at hspec
  obtain ⟨c, hc⟩ := hspec
  have hsub : x - ((x.appr n : ℤ) : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow m) := by
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    have hpow : (p : ℤ_[p]) ^ m ∣ (p : ℤ_[p]) ^ n := pow_dvd_pow (p : ℤ_[p]) hmn
    have : x - ((x.appr n : ℤ) : ℤ_[p]) = (p : ℤ_[p]) ^ n * c := by simpa using hc
    rw [this]
    exact dvd_mul_of_dvd_left hpow c
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hsub
  exact hsub

private lemma int_pow_dvd_of_toZModPow_eq_zero {p : ℕ} [Fact p.Prime] (m : ℕ) (z : ℤ)
    (hz : PadicInt.toZModPow m (z : ℤ_[p]) = 0) :
    ((p : ℤ) ^ m) ∣ z := by
  have h1 : (z : ZMod (p ^ m)) = 0 := by simpa [map_intCast] using hz
  have h2 : ((p ^ m : ℕ) : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z (p ^ m)).mp h1
  simpa using h2

private lemma valuation_int_lt_one_iff_dvd (v : HeightOneSpectrum (𝓞 ℚ)) (z : ℤ) :
    IsDedekindDomain.HeightOneSpectrum.valuation (v.adicCompletion ℚ)
        (IsDiscreteValuationRing.maximalIdeal (v.adicCompletionIntegers ℚ))
        (z : v.adicCompletion ℚ) < 1 ↔
      ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ z := by
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  have hcast : (z : K) = algebraMap R K (z : R) := by simp [map_intCast]
  rw [hcast, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
  change (z : R) ∈ IsLocalRing.maximalIdeal R ↔ ((p : ℕ) : ℤ) ∣ z
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  let e : R ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  have he : e (z : R) = (z : ℤ_[p]) := by simp [e, map_intCast]
  have hunit : IsUnit (z : R) ↔ IsUnit (z : ℤ_[p]) := by
    rw [← he]
    exact ⟨fun h => h.map e.toRingHom, fun h => by simpa using h.map e.symm.toRingHom⟩
  rw [hunit, ← mem_nonunits_iff, PadicInt.mem_nonunits, PadicInt.norm_int_lt_one_iff_dvd]

private lemma exists_global_minimal_model (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (C₀ : VariableChange ℚ) (W : WeierstrassCurve ℤ),
      C₀ • E = W.baseChange ℚ ∧ W.Δ ≠ 0 ∧
      ∀ v : HeightOneSpectrum (𝓞 ℚ),
        ((W.baseChange ℚ).baseChange (v.adicCompletion ℚ)).IsMinimal
          (v.adicCompletionIntegers ℚ) := by
  let P : ℕ → Prop := fun n =>
    ∃ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ),
      C • E = W.baseChange ℚ ∧ W.Δ.natAbs = n
  have hP : ∃ n, P n := by
    obtain ⟨C, W, hCW⟩ := exists_integral_model_rat E
    exact ⟨W.Δ.natAbs, C, W, hCW, rfl⟩
  let n₀ := Nat.find hP
  obtain ⟨C₀, W, hC₀, hΔ_nat⟩ := Nat.find_spec hP
  have hΔ_ne : W.Δ ≠ 0 := by
    intro hz
    have h1 : (C₀ • E).Δ ≠ 0 := (C₀ • E).isUnit_Δ.ne_zero
    rw [hC₀] at h1
    change (W.map (algebraMap ℤ ℚ)).Δ ≠ 0 at h1
    rw [WeierstrassCurve.map_Δ, hz, map_zero] at h1
    exact h1 rfl
  refine ⟨C₀, W, hC₀, hΔ_ne, fun v => ?_⟩
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let p' : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let p : ℕ := p'.1
  have hp : p.Prime := p'.2
  let : Fact p.Prime := ⟨hp⟩
  let val := IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
  let WK := (W.baseChange ℚ).baseChange K
  have hWK_int : WK.IsIntegral R := by
    refine ⟨W.baseChange R, ?_⟩
    ext <;> simp [WK, WeierstrassCurve.baseChange, map_intCast]
  have hWK_Δ_eq : WK.Δ = (W.Δ : K) := by
    simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hWK_Δ_ne : WK.Δ ≠ 0 := by
    rw [hWK_Δ_eq]
    intro hz
    have hq : (W.Δ : ℚ) = 0 := by
      have h1 : algebraMap ℚ K (W.Δ : ℚ) = 0 := by simpa using hz
      exact (algebraMap ℚ K).injective (by simpa using h1)
    exact hΔ_ne (Int.cast_eq_zero.mp hq)
  have hvalΔ_pos : 0 < val WK.Δ := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff val).mpr hWK_Δ_ne
  refine ⟨⟨by simpa using hWK_int, fun D hD_int hle => ?_⟩⟩
  by_contra hnotle
  have hlt_aux : WeierstrassCurve.valuation_Δ_aux R WK <
      WeierstrassCurve.valuation_Δ_aux R (D • WK) := by
    have hle' : WeierstrassCurve.valuation_Δ_aux R WK ≤
        WeierstrassCurve.valuation_Δ_aux R (D • WK) := by simpa [one_smul] using hle
    have hne' : WeierstrassCurve.valuation_Δ_aux R WK ≠
        WeierstrassCurve.valuation_Δ_aux R (D • WK) := by
      intro h
      apply hnotle
      dsimp only
      rw [one_smul]
      exact h.ge
    exact lt_of_le_of_ne hle' hne'
  have : (D • WK).IsIntegral R := hD_int
  have hlt_val : val WK.Δ < val (D • WK).Δ := by
    change (WeierstrassCurve.valuation_Δ_aux R WK).1 <
      (WeierstrassCurve.valuation_Δ_aux R (D • WK)).1 at hlt_aux
    rwa [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R WK,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R (D • WK)] at hlt_aux
  have hu_inv_gt : 1 < val (↑D.u⁻¹ : K) := by
    apply lt_of_pow_lt_pow_val (n := 12)
    rw [one_pow]
    have hrel : val (D • WK).Δ = val (↑D.u⁻¹ : K) ^ 12 * val WK.Δ := by
      rw [WK.variableChange_Δ D, map_mul, map_pow]
    rw [hrel] at hlt_val
    by_contra hle1
    have hle' : val (↑D.u⁻¹ : K) ^ 12 * val WK.Δ ≤ 1 * val WK.Δ := by
      have h12 : val (↑D.u⁻¹ : K) ^ 12 ≤ 1 := not_lt.mp hle1
      gcongr
    rw [one_mul] at hle'
    exact not_le_of_gt hlt_val hle'
  have hu_lt : val (D.u : K) < 1 := by
    have hmul : val (D.u : K) * val (↑D.u⁻¹ : K) = 1 := by rw [← map_mul]; simp
    by_contra hge
    have h1 : 1 ≤ val (D.u : K) := not_lt.mp hge
    have h2 : 1 < val (D.u : K) * val (↑D.u⁻¹ : K) := by
      calc (1 : WithZero (Multiplicative ℤ)) < val (↑D.u⁻¹ : K) := hu_inv_gt
        _ = 1 * val (↑D.u⁻¹ : K) := (one_mul _).symm
        _ ≤ val (D.u : K) * val (↑D.u⁻¹ : K) := by gcongr
    exact lt_irrefl 1 (hmul ▸ h2)
  obtain ⟨uR, huR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := R) hu_lt.le
  let eK := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
  let eR := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  let up : ℤ_[p] := eR uR
  have hup_ne : up ≠ 0 := by
    intro hz
    have huR0 : uR = 0 := eR.injective (by simpa [up] using hz)
    have hDu0 : (D.u : K) = 0 := by rw [← huR, huR0, map_zero]
    exact D.u.ne_zero hDu0
  have hup_nonunit : ¬ IsUnit up := by
    intro hunit
    have huR_unit : IsUnit uR := by
      simpa [up] using hunit.map eR.symm.toRingHom
    have hmem : uR ∈ IsLocalRing.maximalIdeal R :=
      (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem _ _).mp (huR.symm ▸ hu_lt)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem
    exact hmem huR_unit
  let k : ℕ := up.valuation
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : up.valuation = 0 := by omega
    have hnorm1 : ‖up‖ = 1 := by
      rw [PadicInt.norm_eq_zpow_neg_valuation hup_ne, hk_eq]
      simp
    exact hup_nonunit (PadicInt.isUnit_iff.mpr hnorm1)
  let vp : ℤ_[p]ˣ := PadicInt.unitCoeff hup_ne
  have hup_spec : up = (vp : ℤ_[p]) * (p : ℤ_[p]) ^ k := PadicInt.unitCoeff_spec hup_ne
  let wR : Rˣ := Units.map eR.symm.toRingHom.toMonoidHom vp⁻¹
  let wK : Kˣ := Units.map (algebraMap R K).toMonoidHom wR
  let D' : VariableChange K := ⟨wK, 0, 0, 0⟩ * D
  have hD'_u : (D'.u : K) = (p : K) ^ k := by
    apply eK.injective
    have hwK : eK (wK : K) = (((vp⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by
      have hcoe := Rat.HeightOneSpectrum.adicCompletionIntegers.coe_padicIntEquiv_apply v
        (eR.symm ((vp⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
      have hsymm : eR (eR.symm ((vp⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) = ((vp⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) :=
        eR.apply_symm_apply _
      change eK ((eR.symm ((vp⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : R) : K) = _
      rw [← hcoe, hsymm]
    have huK : eK (D.u : K) = (up : ℚ_[p]) := by
      rw [← huR]
      exact (Rat.HeightOneSpectrum.adicCompletionIntegers.coe_padicIntEquiv_apply v uR).symm
    change eK ((wK : K) * (D.u : K)) = eK ((p : K) ^ k)
    rw [map_mul, hwK, huK, map_pow, map_natCast]
    have hmul_z : ((vp⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * up = (p : ℤ_[p]) ^ k := by
      rw [hup_spec, ← mul_assoc]
      simp
    have := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hmul_z
    simpa using this
  have hD'_int : (D' • WK).IsIntegral R := by
    rw [show D' • WK = (⟨wK, 0, 0, 0⟩ : VariableChange K) • (D • WK) from mul_smul _ _ _]
    refine ⟨(⟨wR, 0, 0, 0⟩ : VariableChange R) • (D • WK).integralModel R, ?_⟩
    have h1 : ((⟨wR, 0, 0, 0⟩ : VariableChange R) • (D • WK).integralModel R).baseChange K =
        (⟨wK, 0, 0, 0⟩ : VariableChange K) • ((D • WK).integralModel R).baseChange K := by
      change ((⟨wR, 0, 0, 0⟩ : VariableChange R) • (D • WK).integralModel R).map (algebraMap R K) =
        (⟨wK, 0, 0, 0⟩ : VariableChange K) • ((D • WK).integralModel R).map (algebraMap R K)
      rw [← WeierstrassCurve.map_variableChange]
      rfl
    rw [h1, WeierstrassCurve.baseChange_integralModel_eq]
  have hD'_u_le : val (D'.u : K) ≤ 1 := by
    rw [hD'_u, map_pow]
    exact pow_le_one₀ zero_le (val_nat_le_one (R := R) (K := K) p)
  obtain ⟨hr'_le, hs'_le, ht'_le⟩ := variableChange_integral_of_isIntegral (R := R) WK D' hD'_u_le
  obtain ⟨rR, hrR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := R) hr'_le
  obtain ⟨sR, hsR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := R) hs'_le
  obtain ⟨tR, htR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := R) ht'_le
  let rp : ℤ_[p] := eR rR
  let sp : ℤ_[p] := eR sR
  let tp : ℤ_[p] := eR tR
  let rZ : ℤ := (rp.appr (6 * k) : ℤ)
  let sZ : ℤ := (sp.appr (6 * k) : ℤ)
  let tZ : ℤ := (tp.appr (6 * k) : ℤ)
  -- Check that the 5 numerators of D' • WK in ℤ_[p] are divisible by p^(i*k)
  let b1p : ℤ_[p] := eR ((D' • WK).integralModel R).a₁
  let b2p : ℤ_[p] := eR ((D' • WK).integralModel R).a₂
  let b3p : ℤ_[p] := eR ((D' • WK).integralModel R).a₃
  let b4p : ℤ_[p] := eR ((D' • WK).integralModel R).a₄
  let b6p : ℤ_[p] := eR ((D' • WK).integralModel R).a₆
  have hcoe_eR : ∀ x : R, ((eR x : ℤ_[p]) : ℚ_[p]) = eK (algebraMap R K x) := fun x =>
    Rat.HeightOneSpectrum.adicCompletionIntegers.coe_padicIntEquiv_apply v x
  have hWK_a1 : WK.a₁ = (W.a₁ : K) := by simp [WK, WeierstrassCurve.baseChange]
  have hWK_a2 : WK.a₂ = (W.a₂ : K) := by simp [WK, WeierstrassCurve.baseChange]
  have hWK_a3 : WK.a₃ = (W.a₃ : K) := by simp [WK, WeierstrassCurve.baseChange]
  have hWK_a4 : WK.a₄ = (W.a₄ : K) := by simp [WK, WeierstrassCurve.baseChange]
  have hWK_a6 : WK.a₆ = (W.a₆ : K) := by simp [WK, WeierstrassCurve.baseChange]
  have hu'_inv : ∀ m : ℕ, (D'.u : K) ^ m * (↑D'.u⁻¹ : K) ^ m = 1 := fun m => by
    rw [← mul_pow]; simp
  have h2p : ((2 : ℤ_[p]) : ℚ_[p]) = 2 := by norm_cast
  have h3p : ((3 : ℤ_[p]) : ℚ_[p]) = 3 := by norm_cast
  have hN1_p : (W.a₁ : ℤ_[p]) + 2 * sp = (p : ℤ_[p]) ^ (1 * k) * b1p := by
    apply Subtype.coe_injective
    have hK : WK.a₁ + 2 * D'.s = (D'.u : K) * (D' • WK).a₁ := by
      rw [WeierstrassCurve.variableChange_a₁, ← mul_assoc]; simp
    have he := congrArg eK hK
    rw [hD'_u, ← WeierstrassCurve.integralModel_a₁_eq R (D' • WK)] at he
    push_cast
    simpa [map_ofNat, h2p, hWK_a1, ← hsR, ← hcoe_eR, b1p, sp] using he
  have hN2_p : (W.a₂ : ℤ_[p]) - sp * (W.a₁ : ℤ_[p]) + 3 * rp - sp ^ 2 =
      (p : ℤ_[p]) ^ (2 * k) * b2p := by
    apply Subtype.coe_injective
    have hK : WK.a₂ - D'.s * WK.a₁ + 3 * D'.r - D'.s ^ 2 = (D'.u : K) ^ 2 * (D' • WK).a₂ := by
      rw [WeierstrassCurve.variableChange_a₂, ← mul_assoc, hu'_inv 2, one_mul]
    have he := congrArg eK hK
    rw [hD'_u, ← pow_mul, mul_comm k 2, ← WeierstrassCurve.integralModel_a₂_eq R (D' • WK)] at he
    push_cast
    simpa [map_ofNat, h3p, hWK_a1, hWK_a2, ← hrR, ← hsR, ← hcoe_eR, b2p, rp, sp] using he
  have hN3_p : (W.a₃ : ℤ_[p]) + rp * (W.a₁ : ℤ_[p]) + 2 * tp =
      (p : ℤ_[p]) ^ (3 * k) * b3p := by
    apply Subtype.coe_injective
    have hK : WK.a₃ + D'.r * WK.a₁ + 2 * D'.t = (D'.u : K) ^ 3 * (D' • WK).a₃ := by
      rw [WeierstrassCurve.variableChange_a₃, ← mul_assoc, hu'_inv 3, one_mul]
    have he := congrArg eK hK
    rw [hD'_u, ← pow_mul, mul_comm k 3, ← WeierstrassCurve.integralModel_a₃_eq R (D' • WK)] at he
    push_cast
    simpa [map_ofNat, h2p, hWK_a1, hWK_a3, ← hrR, ← htR, ← hcoe_eR, b3p, rp, tp] using he
  have hN4_p : (W.a₄ : ℤ_[p]) - sp * (W.a₃ : ℤ_[p]) + 2 * rp * (W.a₂ : ℤ_[p]) -
      (tp + rp * sp) * (W.a₁ : ℤ_[p]) + 3 * rp ^ 2 - 2 * sp * tp =
      (p : ℤ_[p]) ^ (4 * k) * b4p := by
    apply Subtype.coe_injective
    have hK : WK.a₄ - D'.s * WK.a₃ + 2 * D'.r * WK.a₂ - (D'.t + D'.r * D'.s) * WK.a₁ +
        3 * D'.r ^ 2 - 2 * D'.s * D'.t = (D'.u : K) ^ 4 * (D' • WK).a₄ := by
      rw [WeierstrassCurve.variableChange_a₄, ← mul_assoc, hu'_inv 4, one_mul]
    have he := congrArg eK hK
    rw [hD'_u, ← pow_mul, mul_comm k 4, ← WeierstrassCurve.integralModel_a₄_eq R (D' • WK)] at he
    push_cast
    simpa [map_ofNat, h2p, h3p, hWK_a1, hWK_a2, hWK_a3, hWK_a4, ← hrR, ← hsR, ← htR, ← hcoe_eR, b4p, rp, sp, tp] using he
  have hN6_p : (W.a₆ : ℤ_[p]) + rp * (W.a₄ : ℤ_[p]) + rp ^ 2 * (W.a₂ : ℤ_[p]) + rp ^ 3 -
      tp * (W.a₃ : ℤ_[p]) - tp ^ 2 - rp * tp * (W.a₁ : ℤ_[p]) =
      (p : ℤ_[p]) ^ (6 * k) * b6p := by
    apply Subtype.coe_injective
    have hK : WK.a₆ + D'.r * WK.a₄ + D'.r ^ 2 * WK.a₂ + D'.r ^ 3 - D'.t * WK.a₃ -
        D'.t ^ 2 - D'.r * D'.t * WK.a₁ = (D'.u : K) ^ 6 * (D' • WK).a₆ := by
      rw [WeierstrassCurve.variableChange_a₆, ← mul_assoc, hu'_inv 6, one_mul]
    have he := congrArg eK hK
    rw [hD'_u, ← pow_mul, mul_comm k 6, ← WeierstrassCurve.integralModel_a₆_eq R (D' • WK)] at he
    simpa [hWK_a1, hWK_a2, hWK_a3, hWK_a4, hWK_a6, ← hrR, ← htR, ← hcoe_eR, b6p, rp, tp] using he
  let N1 : ℤ := W.a₁ + 2 * sZ
  let N2 : ℤ := W.a₂ - sZ * W.a₁ + 3 * rZ - sZ ^ 2
  let N3 : ℤ := W.a₃ + rZ * W.a₁ + 2 * tZ
  let N4 : ℤ := W.a₄ - sZ * W.a₃ + 2 * rZ * W.a₂ - (tZ + rZ * sZ) * W.a₁ + 3 * rZ ^ 2 - 2 * sZ * tZ
  let N6 : ℤ := W.a₆ + rZ * W.a₄ + rZ ^ 2 * W.a₂ + rZ ^ 3 - tZ * W.a₃ - tZ ^ 2 - rZ * tZ * W.a₁
  have hpow0 : ∀ m : ℕ, (PadicInt.toZModPow m (p : ℤ_[p])) ^ m = 0 := fun m => by
    rw [← map_pow, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  have hdvd1 : (p : ℤ) ^ (1 * k) ∣ N1 := by
    apply int_pow_dvd_of_toZModPow_eq_zero
    have hs := toZModPow_eq_of_appr (show 1 * k ≤ 6 * k by omega) sp
    have h0 := congrArg (PadicInt.toZModPow (1 * k)) hN1_p
    simp only [N1, Int.cast_add, Int.cast_mul, Int.cast_ofNat, map_add, map_mul, map_pow, map_ofNat] at h0 ⊢
    rw [← hs, h0, hpow0, zero_mul]
  have hdvd2 : (p : ℤ) ^ (2 * k) ∣ N2 := by
    apply int_pow_dvd_of_toZModPow_eq_zero
    have hr := toZModPow_eq_of_appr (show 2 * k ≤ 6 * k by omega) rp
    have hs := toZModPow_eq_of_appr (show 2 * k ≤ 6 * k by omega) sp
    have h0 := congrArg (PadicInt.toZModPow (2 * k)) hN2_p
    simp only [N2, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      map_add, map_sub, map_mul, map_pow, map_ofNat] at h0 ⊢
    rw [← hr, ← hs, h0, hpow0, zero_mul]
  have hdvd3 : (p : ℤ) ^ (3 * k) ∣ N3 := by
    apply int_pow_dvd_of_toZModPow_eq_zero
    have hr := toZModPow_eq_of_appr (show 3 * k ≤ 6 * k by omega) rp
    have ht := toZModPow_eq_of_appr (show 3 * k ≤ 6 * k by omega) tp
    have h0 := congrArg (PadicInt.toZModPow (3 * k)) hN3_p
    simp only [N3, Int.cast_add, Int.cast_mul, Int.cast_ofNat, map_add, map_mul, map_pow, map_ofNat] at h0 ⊢
    rw [← hr, ← ht, h0, hpow0, zero_mul]
  have hdvd4 : (p : ℤ) ^ (4 * k) ∣ N4 := by
    apply int_pow_dvd_of_toZModPow_eq_zero
    have hr := toZModPow_eq_of_appr (show 4 * k ≤ 6 * k by omega) rp
    have hs := toZModPow_eq_of_appr (show 4 * k ≤ 6 * k by omega) sp
    have ht := toZModPow_eq_of_appr (show 4 * k ≤ 6 * k by omega) tp
    have h0 := congrArg (PadicInt.toZModPow (4 * k)) hN4_p
    simp only [N4, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      map_add, map_sub, map_mul, map_pow, map_ofNat] at h0 ⊢
    rw [← hr, ← hs, ← ht, h0, hpow0, zero_mul]
  have hdvd6 : (p : ℤ) ^ (6 * k) ∣ N6 := by
    apply int_pow_dvd_of_toZModPow_eq_zero
    have hr := toZModPow_eq_of_appr (le_refl (6 * k)) rp
    have ht := toZModPow_eq_of_appr (le_refl (6 * k)) tp
    have h0 := congrArg (PadicInt.toZModPow (6 * k)) hN6_p
    simp only [N6, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
      map_add, map_sub, map_mul, map_pow] at h0 ⊢
    rw [← hr, ← ht, h0, hpow0, zero_mul]
  obtain ⟨c1, hc1⟩ := hdvd1
  obtain ⟨c2, hc2⟩ := hdvd2
  obtain ⟨c3, hc3⟩ := hdvd3
  obtain ⟨c4, hc4⟩ := hdvd4
  obtain ⟨c6, hc6⟩ := hdvd6
  let W_new : WeierstrassCurve ℤ := ⟨c1, c2, c3, c4, c6⟩
  have hpk_ne : ((p : ℚ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
  let C_glob : VariableChange ℚ := ⟨Units.mk0 ((p : ℚ) ^ k) hpk_ne, (rZ : ℚ), (sZ : ℚ), (tZ : ℚ)⟩
  have hglob_eq : C_glob • W.baseChange ℚ = W_new.baseChange ℚ := by
    have hstep : ∀ (i : ℕ) (N c : ℤ), N = (p : ℤ) ^ (i * k) * c →
        (((C_glob.u⁻¹ : ℚˣ) : ℚ) ^ i) * (N : ℚ) = (c : ℚ) := by
      intro i N c hNc
      have hcast : (N : ℚ) = ((p : ℚ) ^ k) ^ i * (c : ℚ) := by
        have := congrArg ((↑) : ℤ → ℚ) hNc
        simpa [pow_mul, mul_comm i k] using this
      rw [hcast]
      have hinv : ((C_glob.u⁻¹ : ℚˣ) : ℚ) = ((p : ℚ) ^ k)⁻¹ := by simp [C_glob]
      rw [hinv, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero i hpk_ne), one_mul]
    ext
    · simpa [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.baseChange, C_glob, W_new, N1]
        using hstep 1 N1 c1 hc1
    · simpa [WeierstrassCurve.variableChange_a₂, WeierstrassCurve.baseChange, C_glob, W_new, N2]
        using hstep 2 N2 c2 hc2
    · simpa [WeierstrassCurve.variableChange_a₃, WeierstrassCurve.baseChange, C_glob, W_new, N3]
        using hstep 3 N3 c3 hc3
    · simpa [WeierstrassCurve.variableChange_a₄, WeierstrassCurve.baseChange, C_glob, W_new, N4]
        using hstep 4 N4 c4 hc4
    · simpa [WeierstrassCurve.variableChange_a₆, WeierstrassCurve.baseChange, C_glob, W_new, N6]
        using hstep 6 N6 c6 hc6
  have hΔ_rel_Q : (W_new.Δ : ℚ) = ((p : ℚ) ^ k)⁻¹ ^ 12 * (W.Δ : ℚ) := by
    have h1 := congrArg WeierstrassCurve.Δ hglob_eq
    rw [(W.baseChange ℚ).variableChange_Δ C_glob] at h1
    simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, C_glob] using h1.symm
  have hΔ_rel_Z : W.Δ = (p : ℤ) ^ (12 * k) * W_new.Δ := by
    have h1 : (W.Δ : ℚ) = ((p : ℤ) ^ (12 * k) * W_new.Δ : ℤ) := by
      push_cast
      rw [hΔ_rel_Q, mul_comm 12 k, pow_mul, inv_pow, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 12 hpk_ne), one_mul]
    exact Int.cast_injective h1
  have hΔ_lt : W_new.Δ.natAbs < Nat.find hP := by
    rw [← hΔ_nat, hΔ_rel_Z, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have hpos_new : 0 < W_new.Δ.natAbs := by
      rw [Int.natAbs_pos]
      intro hz
      rw [hz, mul_zero] at hΔ_rel_Z
      exact hΔ_ne hΔ_rel_Z
    have hpow_gt1 : 1 < p ^ (12 * k) := one_lt_pow₀ hp.one_lt (by omega)
    nlinarith
  have hP_new : P W_new.Δ.natAbs := ⟨C_glob * C₀, W_new, by rw [mul_smul, hC₀, hglob_eq], rfl⟩
  exact Nat.find_min hP hΔ_lt hP_new

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H1

open OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H1 in
open IsDedekindDomain NumberField WeierstrassCurve in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro E hE hsemi
  obtain ⟨C₀, W, hC₀, hΔ_ne, hmin⟩ := exists_global_minimal_model E
  have hL : (W.baseChange ℚ).LFunction = E.LFunction := by
    rw [← hC₀]
    exact LFunction_variableChange E C₀
  have hcop : IsCoprime W.c₄ W.Δ := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hgcd
    obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hgcd
    have hp_c4 : (p : ℤ) ∣ W.c₄ :=
      (Int.natCast_dvd_natCast.mpr hp_dvd).trans (Int.gcd_dvd_left W.c₄ W.Δ)
    have hp_Δ : (p : ℤ) ∣ W.Δ :=
      (Int.natCast_dvd_natCast.mpr hp_dvd).trans (Int.gcd_dvd_right W.c₄ W.Δ)
    let v : HeightOneSpectrum (𝓞 ℚ) := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩
    have hv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := by
      dsimp [v]
      rw [(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩]
    let R := v.adicCompletionIntegers ℚ
    let K := v.adicCompletion ℚ
    let WK := (W.baseChange ℚ).baseChange K
    have hWK_min : WK.IsMinimal R := hmin v
    have hWK_eq : C₀.baseChange K • E.baseChange K = WK := by
      change C₀.map (algebraMap ℚ K) • E.map (algebraMap ℚ K) =
        (W.baseChange ℚ).map (algebraMap ℚ K)
      rw [← hC₀, WeierstrassCurve.map_variableChange]
    have hΔ_lt : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) WK.Δ < 1 := by
      have hWK_Δ : WK.Δ = (W.Δ : K) := by
        simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
      rw [hWK_Δ]
      exact (valuation_int_lt_one_iff_dvd v W.Δ).mpr (hv.symm ▸ hp_Δ)
    have hc4_lt : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) WK.c₄ < 1 := by
      have hWK_c4 : WK.c₄ = (W.c₄ : K) := by
        simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      rw [hWK_c4]
      exact (valuation_int_lt_one_iff_dvd v W.c₄).mpr (hv.symm ▸ hp_c4)
    have hadd : WK.HasAdditiveReduction R := ⟨hΔ_lt, hc4_lt⟩
    exact hsemi v WK ⟨C₀.baseChange K, hWK_eq⟩ hWK_min hadd
  exact ⟨W, hΔ_ne, hcop, hL⟩
