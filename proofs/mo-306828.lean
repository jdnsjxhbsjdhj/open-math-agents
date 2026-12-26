import OMAStatements.S_mo_306828

/-!
Source: https://mathoverflow.net/questions/306828
Credit: @Kay0k1

Explicit unramified model for question (1): for an unramified character with Frobenius parameter X = alpha q^(-s) and unramified additive character, the gamma factor of the character tensor Sp(m+1) (epsilon contribution from the monodromy image times the L-factor ratio on the kernel of N) equals the product of the gamma factors of the twists by j = 0..m, that is the gamma factor of the semisimplification, and so in general differs from the gamma factor of the character alone. The standard formulas for the L and epsilon factors are taken as definitions; ramified representations, general r and the automorphic side are not treated.
-/

open OMA.S_mo_306828 in
theorem OMA.solution : type_of% @OMA.S_mo_306828.main := by
  intro K _ X q m hX hq hne
  unfold gammaSp
  simp only [gammaUnr]
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (fun i hi => hne i (Nat.lt_succ_of_lt hi))
    have hm := hne m (Nat.lt_succ_self m)
    have hqm : q ^ m ≠ 0 := pow_ne_zero _ hq
    have e : 1 - X⁻¹ * q ^ (m + 1) * q⁻¹ = -(X⁻¹ * q ^ m) * (1 - X * (q ^ m)⁻¹) := by
      field_simp
      ring
    have key : (1 - X * (q ^ m)⁻¹) / (1 - X⁻¹ * q ^ (m + 1) * q⁻¹) = -(X * (q ^ m)⁻¹) := by
      rw [e, div_eq_iff (mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (inv_ne_zero hX) hqm)) hm)]
      field_simp
    rw [Finset.prod_range_succ, ih', Finset.prod_range_succ (fun j => -(X * (q ^ j)⁻¹)), ← key]
    ring
