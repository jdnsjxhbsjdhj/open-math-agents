-- Credit: @bigdegenenergy
import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2

-- Credit: @longvvy

open CliffordAlgebra

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2.H3 := by
  intro d hd K _ _ a ha hD x hx
  let Q := QuadraticMap.weightedSumSquares K a
  have hQx : Q x = 0 := by
    simpa only [Q, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, pow_two] using hx
  -- A coordinate vector gives a unit in the full Clifford algebra.
  let i : Fin d := ⟨0, hd⟩
  let e : Fin d → K := Pi.single i 1
  have hQe : Q e = a i := by
    unfold Q
    rw [QuadraticMap.weightedSumSquares_apply, Finset.sum_eq_single i]
    · simp [e]
    · intro j _ hji
      simp [e, Pi.single_eq_of_ne hji]
    · simp
  have hu : IsUnit (ι Q e) := isUnit_ι_of_isUnit Q (isUnit_iff_ne_zero.mpr (hQe ▸ ha i))
  -- The middle pair contracts to Q x, so one of the two even products vanishes.
  have hprod : (even.ι Q).bilin e x * (even.ι Q).bilin x e = 0 := by
    rw [(even.ι Q).contract_mid, hQx, zero_smul]
  have hz : ι Q x = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact hu.mul_right_eq_zero.mp (congrArg Subtype.val h)
    · exact hu.mul_left_eq_zero.mp (congrArg Subtype.val h)
  letI : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have h := congrArg (equivExterior Q) hz
  rw [map_zero, equivExterior, changeFormEquiv_apply, changeForm_ι] at h
  exact (ExteriorAlgebra.ι_eq_zero_iff (R := K) x).mp h
