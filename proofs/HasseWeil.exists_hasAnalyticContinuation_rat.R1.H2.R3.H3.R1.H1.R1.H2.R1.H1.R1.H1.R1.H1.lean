import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic


/-! A rational root of the 3-division polynomial in the semistable cube-discriminant case. -/

-- Credit: @bigdegenenergy
-- The global minimal model lemmas are adapted from the earlier Hasse–Weil proof by @bigdegenenergy.

open Polynomial IsDedekindDomain NumberField WeierstrassCurve

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1

/-- The coprimality condition on the integral invariants of a semistable model. -/
def PrimeCoprime (c d : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℤ) ∣ d → ¬ (p : ℤ) ∣ c

/-- Integral normalization of the discriminant and invariants. -/
def ModelNormalization : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∃ t : ℚ, 2 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) = t ^ 3) →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)) →
    ∃ (W : WeierstrassCurve ℤ) (u : ℚ) (d : ℤ), u ≠ 0 ∧ d ≠ 0 ∧
      W.Δ = d ^ 3 ∧ PrimeCoprime W.c₄ d ∧
      (W.c₄ : ℚ) = u ^ 4 * (-48 * (A : ℚ)) ∧
      (W.c₆ : ℚ) = u ^ 6 * (-864 * (B : ℚ))

/-- A nonzero square from the rational resolvent root. -/
def ResolventSquare : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (d : ℤ), d ≠ 0 → W.Δ = d ^ 3 →
    PrimeCoprime W.c₄ d → ∃ r : ℤ, r ≠ 0 ∧ r ^ 2 = W.c₄ - 12 * d

def depressed (W : WeierstrassCurve ℤ) (y : ℚ) : ℚ :=
  y ^ 4 - 6 * (W.c₄ : ℚ) * y ^ 2 - 8 * (W.c₆ : ℚ) * y - 3 * (W.c₄ : ℚ) ^ 2

def disc (l a : ℤ) : ℤ := l ^ 2 - 4 * a

def DiscriminantPair (s t d : ℤ) : Prop :=
  s * t = -27 * d ^ 2 ∧
    (s % 2 = 1 ∨ t % 2 = 1) ∧
    ∀ p : ℕ, p.Prime → p ≠ 3 → (p : ℤ) ∣ s → ¬ (p : ℤ) ∣ t

/-- Quadratic factors after the shift and rescaling of the division polynomial. -/
def IntegralFactorization : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (d r : ℤ), d ≠ 0 → W.Δ = d ^ 3 →
    PrimeCoprime W.c₄ d → r ≠ 0 → r ^ 2 = W.c₄ - 12 * d →
    ∃ l m a b : ℤ,
      DiscriminantPair (disc l a) (disc m b) d ∧
      ∀ x : ℚ, depressed W (4 * x + (W.b₂ : ℚ)) =
        256 * (x ^ 2 + (l : ℚ) * x + (a : ℚ)) *
          (x ^ 2 + (m : ℚ) * x + (b : ℚ))

/-- One of the two quadratic discriminants is a square over the integers. -/
def DiscriminantSquare : Prop :=
  ∀ l m a b d : ℤ, d ≠ 0 → DiscriminantPair (disc l a) (disc m b) d →
    (∃ z : ℤ, disc l a = z ^ 2) ∨ (∃ z : ℤ, disc m b = z ^ 2)

section
open scoped Classical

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
      have hle5 : (val C.r ^ 3) ^ 2 * (val C.t ^ 2) ^ 3 ≤ M ^ 2 * M ^ 3 := by
        gcongr <;> exact zero_le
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

private theorem additive_of_minimal_equiv {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (M N : WeierstrassCurve K) [M.IsMinimal R] [N.IsMinimal R] [M.IsElliptic]
    (C : VariableChange K) (hC : C • M = N) (hN : N.HasAdditiveReduction R) :
    M.HasAdditiveReduction R := by
  let val := IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hCinv : C⁻¹ • N = M := by rw [← hC, inv_smul_smul]
  have hle : val N.Δ ≤ val M.Δ := by
    letI : (C • M).IsIntegral R := hC.symm ▸ inferInstance
    simpa only [hC] using minimal_val_Δ_ge (R := R) M C
  have hge : val M.Δ ≤ val N.Δ := by
    letI : (C⁻¹ • N).IsIntegral R := hCinv.symm ▸ inferInstance
    simpa only [hCinv] using minimal_val_Δ_ge (R := R) N C⁻¹
  have hΔ : val N.Δ = val M.Δ := le_antisymm hle hge
  have hvalΔ_ne : val M.Δ ≠ 0 := (Valuation.ne_zero_iff val).mpr M.isUnit_Δ.ne_zero
  have hΔ_rel : val N.Δ = val (↑C.u⁻¹ : K) ^ 12 * val M.Δ := by
    rw [← hC, M.variableChange_Δ C, map_mul, map_pow]
  have hu12 : val (↑C.u⁻¹ : K) ^ 12 = 1 := by
    have h : val (↑C.u⁻¹ : K) ^ 12 * val M.Δ = 1 * val M.Δ := by
      rw [one_mul, ← hΔ_rel, hΔ]
    exact mul_right_cancel₀ hvalΔ_ne h
  have hu : val (↑C.u⁻¹ : K) = 1 := by
    rcases lt_trichotomy (val (↑C.u⁻¹ : K)) 1 with hlt | heq | hgt
    · exact absurd hu12 (ne_of_lt (pow_lt_one₀ zero_le hlt (by norm_num)))
    · exact heq
    · exact absurd hu12 (ne_of_gt (one_lt_pow₀ hgt (by norm_num)))
  have hc₄ : val N.c₄ = val M.c₄ := by
    rw [← hC, M.variableChange_c₄ C, map_mul, map_pow, hu, one_pow, one_mul]
  exact ⟨hΔ ▸ hN.badReduction, hc₄ ▸ hN.additiveReduction⟩

private theorem integer_cube_root (n : ℤ) (x : ℚ) (h : (n : ℚ) = x ^ 3) :
    ∃ d : ℤ, (d : ℚ) = x := by
  let f : ℤ[X] := X ^ 3 - C n
  have hmon : f.Monic := by
    apply (monic_X_pow 3).sub_of_left
    rw [degree_X_pow]
    exact degree_C_le.trans_lt (by norm_num)
  have hroot : aeval x f = 0 := by
    simp [f, h]
  obtain ⟨d, hd, _⟩ := exists_integer_of_is_root_of_monic hmon hroot
  exact ⟨d, hd.symm⟩

private theorem normalized_model : ModelNormalization := by
  intro A B hAB hc E hsemi
  have hABq : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 ≠ 0 := by exact_mod_cast hAB
  have hΔE : E.Δ = -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
    dsimp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  letI : E.IsElliptic := ⟨by rw [hΔE]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) hABq)⟩
  obtain ⟨C₀, W, hC₀, hΔ_ne, hmin⟩ := exists_global_minimal_model E
  let u : ℚ := (C₀.u⁻¹ : ℚˣ)
  have hu : u ≠ 0 := Units.ne_zero _
  obtain ⟨t, ht⟩ := hc
  have hΔW : (W.Δ : ℚ) = u ^ 12 * E.Δ := by
    have h := congrArg WeierstrassCurve.Δ hC₀
    rw [E.variableChange_Δ C₀, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ] at h
    simpa [u] using h.symm
  have hcubed : (W.Δ : ℚ) = (-2 * t * u ^ 4) ^ 3 := by
    rw [hΔW, hΔE]
    linear_combination -8 * u ^ 12 * ht
  obtain ⟨d, hdQ⟩ := integer_cube_root W.Δ (-2 * t * u ^ 4) hcubed
  have hΔd : W.Δ = d ^ 3 := by
    have h : (W.Δ : ℚ) = (d : ℚ) ^ 3 := by rwa [hdQ]
    exact_mod_cast h
  have hd : d ≠ 0 := by
    intro h
    exact hΔ_ne (by simp [hΔd, h])
  refine ⟨W, u, d, hu, hd, hΔd, ?_, ?_, ?_⟩
  · intro p hp hpd hpc
    let v : HeightOneSpectrum (𝓞 ℚ) := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩
    have hv : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := by
      dsimp [v]
      rw [(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩]
    let R := v.adicCompletionIntegers ℚ
    let K := v.adicCompletion ℚ
    let WK := (W.baseChange ℚ).baseChange K
    let EK := E.baseChange K
    letI : WK.IsMinimal R := hmin v
    letI : EK.IsElliptic := by
      change (E.map (algebraMap ℚ K)).IsElliptic
      infer_instance
    have hWK_eq : C₀.baseChange K • EK = WK := by
      change C₀.map (algebraMap ℚ K) • E.map (algebraMap ℚ K) =
        (W.baseChange ℚ).map (algebraMap ℚ K)
      rw [← hC₀, WeierstrassCurve.map_variableChange]
    have hΔ_lt : HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) WK.Δ < 1 := by
      have hWK_Δ : WK.Δ = (W.Δ : K) := by
        simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
      have hpdΔ : (p : ℤ) ∣ W.Δ := by
        rw [hΔd]
        exact dvd_pow hpd (by decide : 3 ≠ 0)
      rw [hWK_Δ]
      exact (valuation_int_lt_one_iff_dvd v W.Δ).mpr (hv.symm ▸ hpdΔ)
    have hc4_lt : HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) WK.c₄ < 1 := by
      have hWK_c4 : WK.c₄ = (W.c₄ : K) := by
        simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      rw [hWK_c4]
      exact (valuation_int_lt_one_iff_dvd v W.c₄).mpr (hv.symm ▸ hpc)
    have hadd : WK.HasAdditiveReduction R := ⟨hΔ_lt, hc4_lt⟩
    let D : VariableChange K := (EK.exists_isMinimal R).choose
    letI : (EK.minimal R).IsElliptic := by
      change (D • EK).IsElliptic
      infer_instance
    have hD : (C₀.baseChange K * D⁻¹) • EK.minimal R = WK := by
      change (C₀.baseChange K * D⁻¹) • (D • EK) = WK
      rw [mul_smul, inv_smul_smul, hWK_eq]
    exact hsemi v (additive_of_minimal_equiv (R := R) (EK.minimal R) WK _ hD hadd)
  · have hh := congrArg WeierstrassCurve.c₄ hC₀
    rw [E.variableChange_c₄ C₀, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄] at hh
    have hE : E.c₄ = -48 * (A : ℚ) := by
      dsimp [E, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      ring
    rw [hE] at hh
    simpa [u] using hh.symm
  · have hh := congrArg WeierstrassCurve.c₆ hC₀
    rw [E.variableChange_c₆ C₀, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆] at hh
    have hE : E.c₆ = -864 * (B : ℚ) := by
      dsimp [E, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
      ring
    rw [hE] at hh
    simpa [u] using hh.symm

end

private theorem square_or_three_square (n : ℕ) (hn : n ≠ 0)
    (heven : ∀ p : ℕ, p ≠ 3 → n.factorization p % 2 = 0) :
    ∃ s : ℕ, n = s ^ 2 ∨ n = 3 * s ^ 2 := by
  let factors := n.factorization.mapRange (· / 2) (Nat.zero_div 2)
  let s := factors.prod (· ^ ·)
  have hprime (p : ℕ) (hp : p ∈ factors.support) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)
  have hs : s ≠ 0 := by
    dsimp [s, Finsupp.prod]
    exact Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hprime p hp).ne_zero
  have hf (p : ℕ) : s.factorization p = n.factorization p / 2 := by
    dsimp only [s]
    rw [Nat.prod_pow_factorization_eq_self hprime]
    rfl
  have hrep : n = 3 ^ (n.factorization 3 % 2) * s ^ 2 := by
    apply Nat.eq_of_factorization_eq hn (by positivity)
    intro p
    have hthree : (3 ^ (n.factorization 3 % 2) : ℕ) ≠ 0 := by positivity
    rw [Nat.factorization_mul hthree (pow_ne_zero _ hs)]
    simp only [
      Nat.factorization_pow, (by decide : Nat.Prime 3).factorization,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hf]
    by_cases hp : p = 3
    · subst p
      simp only [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne hp]
      have := heven p hp
      omega
  refine ⟨s, ?_⟩
  rcases show n.factorization 3 % 2 = 0 ∨ n.factorization 3 % 2 = 1 by omega with h | h
  · left
    simpa [h] using hrep
  · right
    simpa [h] using hrep

private theorem abs_factorization_sum (s t d : ℤ) (hs : s ≠ 0) (ht : t ≠ 0)
    (hd : d ≠ 0) (h : s * t = -27 * d ^ 2) (p : ℕ) :
    s.natAbs.factorization p + t.natAbs.factorization p =
      3 * (Finsupp.single 3 1 : ℕ →₀ ℕ) p + 2 * d.natAbs.factorization p := by
  have hsN : s.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hs
  have htN : t.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ht
  have hdN : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  have hN := congrArg Int.natAbs h
  simp only [Int.natAbs_mul, Int.natAbs_pow] at hN
  change s.natAbs * t.natAbs = 27 * d.natAbs ^ 2 at hN
  have he := congrArg (fun n : ℕ => n.factorization p) hN
  change (s.natAbs * t.natAbs).factorization p =
    ((3 : ℕ) ^ 3 * d.natAbs ^ 2).factorization p at he
  simpa only [Nat.factorization_mul hsN htN,
    Nat.factorization_mul (by decide : (3 : ℕ) ^ 3 ≠ 0) (pow_ne_zero 2 hdN),
    Nat.factorization_pow, (by decide : Nat.Prime 3).factorization,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using he

private theorem abs_squareclass {s t d : ℤ} (hs : s ≠ 0) (ht : t ≠ 0) (hd : d ≠ 0)
    (h : s * t = -27 * d ^ 2)
    (hc : ∀ p : ℕ, p.Prime → p ≠ 3 → (p : ℤ) ∣ s → ¬ (p : ℤ) ∣ t) :
    ∃ z : ℕ, s.natAbs = z ^ 2 ∨ s.natAbs = 3 * z ^ 2 := by
  refine square_or_three_square s.natAbs (Int.natAbs_ne_zero.mpr hs) ?_
  intro p hp
  have hsum := abs_factorization_sum s t d hs ht hd h p
  rw [Finsupp.single_eq_of_ne hp, mul_zero, zero_add] at hsum
  by_cases hsz : s.natAbs.factorization p = 0
  · simp [hsz]
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hsz)
  have hndvd : ¬ p ∣ t.natAbs := by
    intro hdiv
    have hdivs : (p : ℤ) ∣ s := by
      apply Int.natAbs_dvd_natAbs.mp
      simpa using Nat.dvd_of_factorization_pos hsz
    apply hc p hprime hp hdivs
    apply Int.natAbs_dvd_natAbs.mp
    simpa using hdiv
  have htz : t.natAbs.factorization p = 0 := by
    by_contra hz
    exact hndvd (Nat.dvd_of_factorization_pos hz)
  omega

private theorem sq_rem (z m : ℤ) : z ^ 2 % m = ((z % m) ^ 2) % m := by
  simpa only [pow_two] using Int.mul_emod z z m

private theorem disc_mod_four (l a : ℤ) (h : disc l a % 2 = 1) : disc l a % 4 = 1 := by
  have hp : l ^ 2 % 2 = 1 := by unfold disc at h; omega
  have hl : l % 2 = 1 := by
    rw [sq_rem] at hp
    by_contra hmod
    have hzero : l % 2 = 0 := by omega
    simp [hzero] at hp
  have hsq := Int.sq_mod_four_eq_one_of_odd (Int.odd_iff.mpr hl)
  unfold disc
  omega

private theorem factorization_three_of_three_mul_square (z : ℕ) (hz : z ≠ 0) :
    (3 * z ^ 2).factorization 3 = 1 + 2 * z.factorization 3 := by
  rw [Nat.factorization_mul (by decide : (3 : ℕ) ≠ 0) (pow_ne_zero 2 hz),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
    (by decide : Nat.Prime 3).factorization_self]
  rfl

private theorem square_pos_disc (l m a b d : ℤ) (hd : d ≠ 0)
    (h : DiscriminantPair (disc l a) (disc m b) d) (hx : 0 < disc l a) :
    ∃ z : ℤ, disc l a = z ^ 2 := by
  let s := disc l a
  let t := disc m b
  rcases h with ⟨hprod, hodd, hcop⟩
  change s * t = -27 * d ^ 2 at hprod
  change s % 2 = 1 ∨ t % 2 = 1 at hodd
  change 0 < s at hx
  have hs : s ≠ 0 := ne_of_gt hx
  have hprod_lt : s * t < 0 := hprod.trans_lt (by
    have := sq_pos_of_ne_zero hd
    linarith)
  have hy : t < 0 := (mul_neg_iff.mp hprod_lt).resolve_right (fun h => (not_lt_of_gt hx) h.1) |>.2
  have ht : t ≠ 0 := ne_of_lt hy
  obtain ⟨z, hz | hz⟩ := abs_squareclass hs ht hd hprod hcop
  · refine ⟨(z : ℤ), ?_⟩
    change s = (z : ℤ) ^ 2
    exact (Int.natAbs_of_nonneg hx.le).symm.trans (by exact_mod_cast hz)
  · have hz0 : z ≠ 0 := by
      rintro rfl
      simp [hs] at hz
    have hsz : s = 3 * (z : ℤ) ^ 2 :=
      (Int.natAbs_of_nonneg hx.le).symm.trans (by exact_mod_cast hz)
    have hnotodd : s % 2 ≠ 1 := by
      intro h1
      have hmod := disc_mod_four l a h1
      change s % 4 = 1 at hmod
      rw [hsz, Int.mul_emod] at hmod
      have hzodd : (z : ℤ) % 2 = 1 := by
        by_contra hh
        have hz0' : (z : ℤ) % 2 = 0 := by omega
        rw [hsz, Int.mul_emod, sq_rem, hz0'] at h1
        norm_num at h1
      rw [Int.sq_mod_four_eq_one_of_odd (Int.odd_iff.mpr hzodd)] at hmod
      norm_num at hmod
    have htodd := hodd.resolve_left hnotodd
    have hmod := disc_mod_four m b htodd
    change t % 4 = 1 at hmod
    have hcom : ∀ p : ℕ, p.Prime → p ≠ 3 → (p : ℤ) ∣ t → ¬ (p : ℤ) ∣ s :=
      fun p hp h3 hdt hds => hcop p hp h3 hds hdt
    obtain ⟨w, hw | hw⟩ := abs_squareclass ht hs hd (by simpa [mul_comm t s] using hprod) hcom
    · have htw : t = - (w : ℤ) ^ 2 := by
        have hh : (-t).natAbs = w ^ 2 := by simpa using hw
        have he : -t = (w : ℤ) ^ 2 :=
          (Int.natAbs_of_nonneg (by omega : 0 ≤ -t)).symm.trans (by exact_mod_cast hh)
        omega
      have hwodd : (w : ℤ) % 2 = 1 := by
        by_contra hh
        have hw0' : (w : ℤ) % 2 = 0 := by omega
        rw [htw, Int.neg_emod_two, sq_rem, hw0'] at htodd
        norm_num at htodd
      have hsq := Int.sq_mod_four_eq_one_of_odd (Int.odd_iff.mpr hwodd)
      omega
    · have hw0 : w ≠ 0 := by
        rintro rfl
        simp [ht] at hw
      have he := abs_factorization_sum s t d hs ht hd hprod 3
      rw [hz, hw, factorization_three_of_three_mul_square z hz0,
        factorization_three_of_three_mul_square w hw0, Finsupp.single_eq_same] at he
      omega

private theorem pair_square : DiscriminantSquare := by
  intro l m a b d hd h
  have hneg : disc l a * disc m b < 0 := h.1.trans_lt (by
    have := sq_pos_of_ne_zero hd
    linarith)
  rcases mul_neg_iff.mp hneg with ⟨hl, _⟩ | ⟨_, hm⟩
  · exact Or.inl (square_pos_disc l m a b d hd h hl)
  · have hsym : DiscriminantPair (disc m b) (disc l a) d :=
      ⟨by simpa [mul_comm] using h.1, h.2.1.symm,
        fun p hp h3 hdt hds => h.2.2 p hp h3 hds hdt⟩
    exact Or.inr (square_pos_disc m l b a d hd hsym hm)

private theorem three_mul_sq_mod_four (z : ℤ) : (3 * z ^ 2) % 4 ≠ 1 := by
  rw [Int.mul_emod (3 : ℤ), sq_rem]
  generalize h : z % 4 = j
  have h₀ : 0 ≤ j := by omega
  have h₁ : j < 4 := by omega
  interval_cases j <;> decide

private theorem positive_square (s t e : ℤ) (hs : 0 < s) (ht : 0 < t)
    (hsmod : s % 4 = 1) (h : s * t = e ^ 2)
    (hc : ∀ p : ℕ, p.Prime → p ≠ 3 → (p : ℤ) ∣ s → ¬ (p : ℤ) ∣ t) :
    ∃ z : ℤ, z ^ 2 = s := by
  have hsN : s.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ne_of_gt hs)
  have htN : t.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ne_of_gt ht)
  have hN : s.natAbs * t.natAbs = e.natAbs ^ 2 := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs h
  obtain ⟨z, hz | hz⟩ := square_or_three_square s.natAbs hsN (by
    intro p hp3
    have hsum := congrArg (fun n : ℕ => n.factorization p) hN
    simp only [Nat.factorization_mul hsN htN, Nat.factorization_pow, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul] at hsum
    by_cases hsz : s.natAbs.factorization p = 0
    · simp [hsz]
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hsz)
    have hndvd : ¬ p ∣ t.natAbs := by
      intro hh
      have hpS : (p : ℤ) ∣ s := Int.natAbs_dvd_natAbs.mp (by
        simpa using Nat.dvd_of_factorization_pos hsz)
      exact hc p hp hp3 hpS (Int.natAbs_dvd_natAbs.mp (by simpa using hh))
    have htz : t.natAbs.factorization p = 0 := by
      by_contra hz
      exact hndvd (Nat.dvd_of_factorization_pos hz)
    omega)
  · exact ⟨z, ((Int.natAbs_of_nonneg hs.le).symm.trans (by exact_mod_cast hz)).symm⟩
  · have hsz : s = 3 * (z : ℤ) ^ 2 :=
      (Int.natAbs_of_nonneg hs.le).symm.trans (by exact_mod_cast hz)
    exact False.elim (three_mul_sq_mod_four z (hsz ▸ hsmod))

private theorem common_resolvent (c d s k : ℤ) (hk : k * s = c - 12 * d)
    (hs : s % 4 = 1) (hc : PrimeCoprime c d) (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3)
    (hps : (p : ℤ) ∣ s) (hpy : (p : ℤ) ∣ c ^ 2 + 12 * d * c + 144 * d ^ 2) :
    False := by
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    rw [Int.dvd_iff_emod_eq_zero] at hps
    omega
  have hpZ := Nat.prime_iff_prime_int.mp hp
  have hpx : (p : ℤ) ∣ c - 12 * d := hk ▸ dvd_mul_of_dvd_right hps k
  have hpd' : (p : ℤ) ∣ 432 * d ^ 2 := by
    have hsub := dvd_sub hpy (dvd_mul_of_dvd_left hpx (c + 24 * d))
    have heq : c ^ 2 + 12 * d * c + 144 * d ^ 2 - (c - 12 * d) * (c + 24 * d) = 432 * d ^ 2 := by ring
    rwa [heq] at hsub
  have hpconst : ¬ (p : ℤ) ∣ (432 : ℤ) := by
    intro hv
    have hh : (p : ℤ) ∣ (2 : ℤ) ^ 4 * (3 : ℤ) ^ 3 := by
      norm_num
      exact hv
    rcases hpZ.dvd_or_dvd hh with h | h
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
        (Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow h)))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
        (Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow h)))
  have hpd := hpZ.dvd_of_dvd_pow ((hpZ.dvd_or_dvd hpd').resolve_left hpconst)
  exact hc p hp hpd (by
    have hadd := dvd_add hpx (dvd_mul_of_dvd_right hpd 12)
    rwa [sub_add_cancel] at hadd)

private theorem delta_cube_mod_four (W : WeierstrassCurve ℤ) (d : ℤ)
    (hΔ : W.Δ = d ^ 3) (hdodd : d % 2 = 1)
    (hb2 : ∃ u : ℤ, W.b₂ = 4 * u) (hb4 : ∃ v : ℤ, W.b₄ = 2 * v) :
    d % 4 = 1 := by
  obtain ⟨u, hu⟩ := hb2
  obtain ⟨v, hv⟩ := hb4
  have hdelta : W.Δ = -27 * W.b₆ ^ 2 +
      4 * (-(4 * u ^ 2) * W.b₈ - 16 * v ^ 3 + 18 * u * v * W.b₆) := by
    rw [WeierstrassCurve.Δ, hu, hv]
    ring
  have hmod : d ^ 3 % 4 = (-27 * W.b₆ ^ 2) % 4 := by
    rw [← hΔ, hdelta]
    omega
  have hcube : d ^ 3 % 4 = (d % 4) ^ 3 % 4 := ((Int.mod_modEq d 4).pow 3).symm
  rw [hcube, Int.mul_emod (-27 : ℤ), sq_rem] at hmod
  have hdo : d % 4 = 1 ∨ d % 4 = 3 := by omega
  rcases hdo with hyes | hno
  · exact hyes
  · rw [hno] at hmod ⊢
    generalize hrem : W.b₆ % 4 = j at hmod
    have h₀ : 0 ≤ j := by omega
    have h₁ : j < 4 := by omega
    interval_cases j <;> norm_num at hmod

private theorem resolvent_square : ResolventSquare := by
  intro W d hd hΔ hcop
  let c := W.c₄
  let e := W.c₆
  let y := c ^ 2 + 12 * d * c + 144 * d ^ 2
  have hrel : 1728 * d ^ 3 = c ^ 3 - e ^ 2 := by simpa only [← hΔ] using W.c_relation
  have hprod : (c - 12 * d) * y = e ^ 2 := by
    dsimp [y]
    linear_combination -hrel
  have hy : 0 < y := by
    have hdsq := sq_pos_of_ne_zero hd
    dsimp [y]
    nlinarith only [hdsq, sq_nonneg (c + 6 * d)]
  have hx : 0 ≤ c - 12 * d := by
    apply nonneg_of_mul_nonneg_left _ hy
    rw [hprod]
    positivity
  by_cases ha1 : W.a₁ % 2 = 1
  · have hb2 : W.b₂ % 2 = 1 := by
      unfold WeierstrassCurve.b₂
      have hsq := Int.sq_mod_four_eq_one_of_odd (Int.odd_iff.mpr ha1)
      omega
    have hc4 : c % 4 = 1 := by
      dsimp [c, WeierstrassCurve.c₄]
      have hsq := Int.sq_mod_four_eq_one_of_odd (Int.odd_iff.mpr hb2)
      omega
    have hmod : (c - 12 * d) % 4 = 1 := by omega
    have hx' : 0 < c - 12 * d := by omega
    obtain ⟨z, hz⟩ := positive_square (c - 12 * d) y e hx' hy hmod hprod (by
      intro p hp hp3
      exact common_resolvent c d _ 1 (one_mul _) hmod hcop p hp hp3)
    exact ⟨z, by intro hz0; simp [hz0] at hz; omega, hz⟩
  · have haeven : 2 ∣ W.a₁ := by rw [Int.dvd_iff_emod_eq_zero]; omega
    obtain ⟨a, ha⟩ := haeven
    have hb2 : W.b₂ = 4 * (a ^ 2 + W.a₂) := by
      rw [WeierstrassCurve.b₂, ha]
      ring
    have hb4 : W.b₄ = 2 * (W.a₄ + a * W.a₃) := by
      rw [WeierstrassCurve.b₄, ha]
      ring
    have hc4 : c = 16 * ((a ^ 2 + W.a₂) ^ 2 - 3 * (W.a₄ + a * W.a₃)) := by
      dsimp [c, WeierstrassCurve.c₄]
      rw [hb2, hb4]
      ring
    have heven : 2 ∣ e := by
      dsimp [e, WeierstrassCurve.c₆]
      rw [hb2]
      refine ⟨-32 * (a ^ 2 + W.a₂) ^ 3 + 72 * (a ^ 2 + W.a₂) * W.b₄ - 108 * W.b₆, ?_⟩
      ring
    have hdodd : d % 2 = 1 := by
      by_contra h
      have hde : (2 : ℤ) ∣ d := by rw [Int.dvd_iff_emod_eq_zero]; omega
      have hce : (2 : ℤ) ∣ c := by rw [Int.dvd_iff_emod_eq_zero, hc4]; omega
      exact hcop 2 (by decide) hde hce
    have hdmod := delta_cube_mod_four W d hΔ hdodd ⟨_, hb2⟩ ⟨_, hb4⟩
    let s := (c - 12 * d) / 4
    have hs : 4 * s = c - 12 * d := by dsimp [s]; omega
    have hsmod : s % 4 = 1 := by omega
    have hspos : 0 < s := by omega
    obtain ⟨w, hw⟩ := heven
    have hsy : s * y = w ^ 2 := by
      have h := congrArg (fun x : ℤ => x * y) hs
      rw [hprod, hw] at h
      nlinarith only [h]
    obtain ⟨z, hz⟩ := positive_square s y w hspos hy hsmod hsy (by
      intro p hp hp3
      exact common_resolvent c d s 4 hs hsmod hcop p hp hp3)
    refine ⟨2 * z, ?_, ?_⟩
    · intro hh
      have hz0 : z = 0 := by omega
      have hs0 : s = 0 := by simpa [hz0] using hz.symm
      exact (ne_of_gt hspos) hs0
    · nlinarith only [hs, hz]

private theorem int_of_quadratic (x : ℚ) (s p : ℤ)
    (h : x ^ 2 - (s : ℚ) * x + (p : ℚ) = 0) : ∃ a : ℤ, (a : ℚ) = x := by
  let f : ℤ[X] := X ^ 2 + (C (-s) * X + C p)
  have hdegree : (C (-s) * X + C p : ℤ[X]).degree < (X ^ 2 : ℤ[X]).degree := by
    rw [degree_X_pow]
    calc
      _ ≤ max (C (-s) * X : ℤ[X]).degree (C p).degree := degree_add_le _ _
      _ ≤ (1 : WithBot ℕ) := max_le
        ((degree_mul_le _ _).trans (by grw [degree_C_le, degree_X]; norm_num))
        (degree_C_le.trans (by norm_num))
      _ < _ := by norm_num
  have hmon : f.Monic := (monic_X_pow 2).add_of_left hdegree
  have hroot : aeval x f = 0 := by
    simpa [f, sub_eq_add_neg, add_assoc] using h
  obtain ⟨a, ha, _⟩ := exists_integer_of_is_root_of_monic hmon hroot
  exact ⟨a, ha.symm⟩

private theorem factor_coprime (s t c d : ℤ)
    (hcop : PrimeCoprime c d) (hprod : s * t = -27 * d ^ 2) (hsum : s + t = c + 6 * d) :
    DiscriminantPair s t d := by
  have hdiv (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) : ¬ (p : ℤ) ∣ (-27 : ℤ) := by
    intro h
    have hpZ := Nat.prime_iff_prime_int.mp hp
    have hpow : (p : ℤ) ∣ (3 : ℤ) ^ 3 := by
      simpa using h
    have h3 := Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow hpow)
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3)
  have hcommon (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) (hs : (p : ℤ) ∣ s)
      (ht : (p : ℤ) ∣ t) : False := by
    have hpZ := Nat.prime_iff_prime_int.mp hp
    have h := dvd_mul_of_dvd_left hs t
    rw [hprod] at h
    have hdvd := hpZ.dvd_of_dvd_pow ((hpZ.dvd_or_dvd h).resolve_left (hdiv p hp hp3))
    have hadd := dvd_add hs ht
    rw [hsum] at hadd
    exact hcop p hp hdvd (by
      have hsub := dvd_sub hadd (dvd_mul_of_dvd_right hdvd 6)
      rwa [add_sub_cancel_right] at hsub)
  refine ⟨hprod, ?_, hcommon⟩
  by_contra hh
  push Not at hh
  exact hcommon 2 (by decide) (by decide)
    (by rw [Int.dvd_iff_emod_eq_zero]; omega)
    (by rw [Int.dvd_iff_emod_eq_zero]; omega)

private theorem integral_factorization : IntegralFactorization := by
  intro W d r _hd hΔ hcop hr hr2
  let c : ℚ := (W.c₄ : ℚ)
  let e : ℚ := (W.c₆ : ℚ)
  let β : ℚ := (W.b₂ : ℚ)
  let z : ℚ := e / (r : ℚ)
  have hrQ : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  have hr2Q : (r : ℚ) ^ 2 = c - 12 * (d : ℚ) := by
    dsimp [c]
    exact_mod_cast hr2
  have hrel : c ^ 3 - e ^ 2 = 1728 * (d : ℚ) ^ 3 := by
    have rel := W.c_relation.symm
    rw [hΔ] at rel
    dsimp [c, e]
    exact_mod_cast rel
  have hrz : (r : ℚ) * z = e := by
    dsimp [z]
    field_simp
  have he2 : e ^ 2 = (r : ℚ) ^ 2 * (c ^ 2 + 12 * (d : ℚ) * c + 144 * (d : ℚ) ^ 2) := by
    rw [hr2Q]
    linear_combination -hrel
  have hzq : z ^ 2 = c ^ 2 + 12 * (d : ℚ) * c + 144 * (d : ℚ) ^ 2 := by
    dsimp [z]
    rw [div_pow, div_eq_iff (pow_ne_zero _ hrQ)]
    simpa only [mul_comm ((r : ℚ) ^ 2)] using he2
  have hpar : r % 2 = W.b₂ % 2 := by
    have hrem : r ^ 2 % 2 = W.b₂ ^ 2 % 2 := by
      rw [hr2, WeierstrassCurve.c₄]
      omega
    rw [sq_rem r, sq_rem W.b₂] at hrem
    by_contra h
    have hh : (r % 2 = 0 ∧ W.b₂ % 2 = 1) ∨ (r % 2 = 1 ∧ W.b₂ % 2 = 0) := by omega
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> norm_num [h1, h2] at hrem
  let l : ℤ := (W.b₂ + r) / 2
  let m : ℤ := (W.b₂ - r) / 2
  have hli : 2 * l = W.b₂ + r := by dsimp [l]; omega
  have hmi : 2 * m = W.b₂ - r := by dsimp [m]; omega
  have hl' : 2 * (l : ℚ) = β + (r : ℚ) := by
    dsimp [β]
    exact_mod_cast hli
  have hm' : 2 * (m : ℚ) = β - (r : ℚ) := by
    dsimp [β]
    exact_mod_cast hmi
  have hl : (l : ℚ) = (β + (r : ℚ)) / 2 := by linarith
  have hm : (m : ℚ) = (β - (r : ℚ)) / 2 := by linarith
  let u : ℚ := (β ^ 2 + 2 * (r : ℚ) * β - c - 24 * (d : ℚ) + 2 * z) / 16
  let v : ℚ := (β ^ 2 - 2 * (r : ℚ) * β - c - 24 * (d : ℚ) - 2 * z) / 16
  have hquad (y : ℚ) : depressed W y =
      (y ^ 2 + 2 * (r : ℚ) * y - c - 24 * (d : ℚ) + 2 * z) *
      (y ^ 2 - 2 * (r : ℚ) * y - c - 24 * (d : ℚ) - 2 * z) := by
    change y ^ 4 - 6 * c * y ^ 2 - 8 * e * y - 3 * c ^ 2 = _
    linear_combination 4 * y ^ 2 * hr2Q + 8 * y * hrz + 4 * hzq
  have hform (x : ℚ) : depressed W (4 * x + β) =
      256 * (x ^ 2 + (l : ℚ) * x + u) * (x ^ 2 + (m : ℚ) * x + v) := by
    rw [hquad, hl, hm]
    dsimp [u, v]
    ring
  have hb4 : c = β ^ 2 - 24 * (W.b₄ : ℚ) := by
    dsimp [c, β, WeierstrassCurve.c₄]
    push_cast
    ring
  have huv : u + v = ((9 * W.b₄ - l * m : ℤ) : ℚ) := by
    push_cast
    rw [hl, hm]
    dsimp [u, v]
    linear_combination - hr2Q / 4 - 3 * hb4 / 8
  have hzero : depressed W β = 6912 * (W.b₈ : ℚ) := by
    dsimp [depressed, β, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
    push_cast
    ring
  have huvProd : u * v = ((27 * W.b₈ : ℤ) : ℚ) := by
    have he := hform 0
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add] at he
    rw [hzero] at he
    push_cast
    linarith
  obtain ⟨a, ha⟩ := int_of_quadratic u (9 * W.b₄ - l * m) (27 * W.b₈) (by
    rw [← huv, ← huvProd]
    ring)
  obtain ⟨b, hb⟩ := int_of_quadratic v (9 * W.b₄ - l * m) (27 * W.b₈) (by
    rw [← huv, ← huvProd]
    ring)
  have hsQ : (disc l a : ℚ) = (c + 6 * (d : ℚ) - z) / 2 := by
    unfold disc
    push_cast
    rw [hl, ha]
    dsimp [u]
    linear_combination hr2Q / 4
  have htQ : (disc m b : ℚ) = (c + 6 * (d : ℚ) + z) / 2 := by
    unfold disc
    push_cast
    rw [hm, hb]
    dsimp [v]
    linear_combination hr2Q / 4
  have hsum : disc l a + disc m b = W.c₄ + 6 * d := by
    have h : (disc l a : ℚ) + (disc m b : ℚ) = c + 6 * (d : ℚ) := by
      rw [hsQ, htQ]
      ring
    dsimp [c] at h
    exact_mod_cast h
  have hprod : disc l a * disc m b = -27 * d ^ 2 := by
    have h : (disc l a : ℚ) * (disc m b : ℚ) = -27 * (d : ℚ) ^ 2 := by
      rw [hsQ, htQ]
      linear_combination -hzq / 4
    exact_mod_cast h
  exact ⟨l, m, a, b, factor_coprime _ _ _ _ hcop hprod hsum, fun x => by
    rw [ha, hb]
    exact hform x⟩

private theorem quadratic_root {l a : ℤ} (h : ∃ z : ℤ, disc l a = z ^ 2) :
    ∃ x : ℚ, x ^ 2 + (l : ℚ) * x + (a : ℚ) = 0 := by
  obtain ⟨z, hz⟩ := h
  change l ^ 2 - 4 * a = z ^ 2 at hz
  have hzQ : (l : ℚ) ^ 2 - 4 * (a : ℚ) = (z : ℚ) ^ 2 := by exact_mod_cast hz
  refine ⟨((z : ℚ) - (l : ℚ)) / 2, ?_⟩
  nlinarith only [hzQ]

private theorem dihedral_case : ModelNormalization → ResolventSquare → IntegralFactorization → DiscriminantSquare →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 A B hAB hc E hn hadd
  exact False.elim (hadd (by
    obtain ⟨W, u, d, hu, hd, hΔ, hcop, h4u, h6u⟩ := h1 A B hAB hc hn
    obtain ⟨r, hr, hr2⟩ := h2 W d hd hΔ hcop
    obtain ⟨l, m, a, b, hp, hf⟩ := h3 W d r hd hΔ hcop hr hr2
    have hroot : ∃ x : ℚ, depressed W (4 * x + (W.b₂ : ℚ)) = 0 := by
      rcases h4 l m a b d hd hp with hl | hm
      · obtain ⟨x, hx⟩ := quadratic_root hl
        exact ⟨x, by rw [hf, hx, mul_zero, zero_mul]⟩
      · obtain ⟨x, hx⟩ := quadratic_root hm
        exact ⟨x, by rw [hf, hx, mul_zero]⟩
    obtain ⟨x, hx⟩ := hroot
    let z : ℚ := (4 * x + (W.b₂ : ℚ)) / (12 * u ^ 2)
    have hz : 4 * x + (W.b₂ : ℚ) = 12 * u ^ 2 * z := by
      dsimp [z]
      field_simp [hu]
    rw [hz] at hx
    unfold depressed at hx
    rw [h4u, h6u] at hx
    have hp0 : 6912 * u ^ 8 *
        (3 * z ^ 4 + 6 * (A : ℚ) * z ^ 2 + 12 * (B : ℚ) * z - (A : ℚ) ^ 2) = 0 := by
      convert hx using 1
      ring
    exact ⟨z, (mul_eq_zero.mp hp0).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hu))⟩))

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1

open OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 :=
  dihedral_case normalized_model resolvent_square integral_factorization pair_square
