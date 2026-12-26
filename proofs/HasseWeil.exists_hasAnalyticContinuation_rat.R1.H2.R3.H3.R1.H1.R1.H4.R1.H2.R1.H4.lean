import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @drdedge

namespace MinimalComparison

open WeierstrassCurve

/-- At an additive prime every integral model has both invariants in the maximal ideal. -/
theorem compare_model (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (hadd : W.HasAdditiveReduction R) (C : VariableChange K) (A : WeierstrassCurve R)
    (he : C • W = A.baseChange K) : ¬ IsCoprime A.c₄ A.Δ := by
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have hmin : v (C • W).Δ ≤ v W.Δ := by
    letI : WeierstrassCurve.IsMinimal R W := hadd.toIsMinimal
    haveI hi : WeierstrassCurve.IsIntegral R (C • W) := ⟨⟨A, he⟩⟩
    have hm := IsMinimal.val_Δ_maximal (R := R) (W := W)
    have h : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W) :=
      le_of_not_gt fun ht => ht.not_ge (hm.2 hi ht.le)
    rw [one_smul] at h
    have h' := Subtype.coe_le_coe.mpr h
    rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral] at h'
    exact h'
  have hu : v (↑(C.u⁻¹) : K) ≤ 1 := by
    apply (pow_le_one_iff_of_nonneg zero_le (by decide : (12 : ℕ) ≠ 0)).mp
    apply (mul_le_mul_iff_left₀ (v.pos_iff.mpr hΔ)).mp
    rw [one_mul]
    simpa only [variableChange_Δ, Units.val_pow_eq_pow_val, Valuation.map_mul,
      Valuation.map_pow] using hmin
  have hc : v (A.baseChange K).c₄ < 1 := by
    rw [← he]
    simp only [variableChange_c₄, Units.val_pow_eq_pow_val, Valuation.map_mul, Valuation.map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hu))
      hadd.additiveReduction
  rw [baseChange, map_c₄] at hc
  rw [he, baseChange, map_Δ] at hmin
  have vanishes (r : R) (hr : v (algebraMap R K r) < 1) : IsLocalRing.residue R r = 0 :=
    (IsLocalRing.residue_eq_zero_iff r).mpr
      (((IsDiscreteValuationRing.maximalIdeal R).valuation_lt_one_iff_mem (K := K) r).mp hr)
  intro hcop
  have h := hcop.map (IsLocalRing.residue R)
  rw [vanishes A.c₄ hc, vanishes A.Δ (lt_of_le_of_lt hmin hadd.badReduction)] at h
  exact not_isCoprime_zero_zero h

end MinimalComparison

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1.H4 := by
  exact MinimalComparison.compare_model
