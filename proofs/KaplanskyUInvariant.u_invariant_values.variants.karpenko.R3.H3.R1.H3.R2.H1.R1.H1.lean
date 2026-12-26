import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1

/-! Purely transcendental extension preserves anisotropy by specialization. -/

-- Credit: @bigdegenenergy

open scoped BigOperators

open OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1

theorem OMA.solution :
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2_H1_R1.H1 := by
  classical
  intro n d K hK hChar a ha
  dsimp only
  intro x hx
  let R := MvPolynomial (Fin (2 * n)) K
  let L := FractionRing R
  obtain ⟨denom, hDenom⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) x
  choose y hy using hDenom
  let ι := algebraMap R L
  have hd : ι denom ≠ 0 :=
    (map_ne_zero_iff ι (IsFractionRing.injective R L)).mpr (nonZeroDivisors.ne_zero denom.property)
  have hy' (j : Fin d) : ι (y j) = ι denom * x j := by
    simpa [Algebra.smul_def] using hy j
  have hsum : (∑ j, MvPolynomial.C (a j) * y j ^ 2) = 0 := by
    apply (IsFractionRing.injective R L)
    change ι _ = ι 0
    rw [map_sum, map_zero]
    have hterm (j : Fin d) :
        ι (MvPolynomial.C (a j) * y j ^ 2) =
          ι denom ^ 2 * (algebraMap K L (a j) * x j ^ 2) := by
      rw [map_mul, map_pow, hy' j]
      change algebraMap K L (a j) * (ι denom * x j) ^ 2 = _
      ring
    rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ hx
  have hy0 (j : Fin d) : y j = 0 := by
    apply MvPolynomial.funext
    intro values
    have heval := congrArg (MvPolynomial.eval values) hsum
    simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_C, map_zero] at heval
    have hzero := congrFun (ha (fun i => MvPolynomial.eval values (y i)) heval) j
    simpa using hzero
  funext j
  exact (mul_eq_zero.mp (by simpa only [hy0 j, map_zero] using (hy' j).symm)).resolve_left hd
