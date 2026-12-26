import OMAStatements.S_mo_68706
open Polynomial IsDiscreteValuationRing

-- Upper bound: S is a quotient of R[X]. Lower bound fails: adjoin the inverse of a uniformizer p;
-- a / (u p^n) is the value of C (a u⁻¹) X^n, and an integral p⁻¹ would lie in R, making p a unit.
theorem OMA.solution : type_of% @OMA.S_mo_68706.main :=
  ⟨fun R _ _ _ _ _ _ h => ringKrullDim_of_isNoetherianRing (R := R) ▸ ringKrullDim_le_of_surjective _ h,
  fun R _ _ _ =>
    have ⟨p, q⟩ := exists_irreducible R
    have i := IsFractionRing.injective R _
    ⟨(algebraMap R _ p)⁻¹, i, fun z => by
      obtain ⟨a, b, h, rfl⟩ := IsFractionRing.div_surjective (A := R) z
      have ⟨n, u, h⟩ := eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero h) q
      use C (a * ↑u⁻¹) * X ^ n
      simp [h, div_eq_mul_inv]
      ring,
    (isAlgebraic_algebraMap p).inv, fun h =>
      have ⟨y, k⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
      q.1 (.of_mul_eq_one y (i (by simp [k, q.ne_zero]))),
    ringKrullDim_eq_zero_of_field _, ringKrullDim_eq_one R⟩⟩
