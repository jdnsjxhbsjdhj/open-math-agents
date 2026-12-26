import OMAStatements.S_mo_166089

/-!
# An infinite order differential operator turns a simple pole into an essential singularity

Source: https://mathoverflow.net/questions/166089
Credit: @Kay0k1

The question asks about the comparison of Mebkhout between algebraic local cohomology (poles
of finite order along Y) and analytic local cohomology (arbitrary singularities along Y),
which becomes an isomorphism after tensoring with the sheaf of differential operators of
infinite order. Main proves the basic example for Y the origin of the complex line: the
operator P, the sum over n of (-1)^n / (n! (n+1)!) times the n-th derivative, whose
coefficients decay fast enough to define an operator of infinite order, sends the simple
pole 1/z to exp(1/z) - 1, an essential singularity, with convergence at every nonzero z.
Scope: this single explicit example only; sheaves, derived categories and the notions of
holonomic modules over infinite order operators are not formalized, and the reference
request itself is not answered. Weak fit, flagged for the coordinator.
-/

open OMA.S_mo_166089

theorem OMA.solution : type_of% @OMA.S_mo_166089.main := by
  intro z hz
  have h := NormedSpace.expSeries_div_hasSum_exp (z⁻¹ : ℂ)
  rw [← Complex.exp_eq_exp_ℂ] at h
  have h2 := (hasSum_nat_add_iff' 1).mpr h
  rw [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h2
  have hfun : (fun n : ℕ => ((-1 : ℂ) ^ n / ((n.factorial : ℂ) * ((n + 1).factorial : ℂ)))
      * iteratedDeriv n (fun w : ℂ => w⁻¹) z)
      = fun n : ℕ => (z⁻¹) ^ (n + 1) / ((n + 1).factorial : ℂ) := by
    funext n
    have e : (fun w : ℂ => w⁻¹) = Inv.inv := rfl
    have hp : z ^ (-1 - (n : ℤ)) = (z⁻¹) ^ (n + 1) := by
      rw [show (-1 - (n : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
        zpow_natCast, inv_pow]
    have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hs : ((-1 : ℂ) ^ n) * ((-1) ^ n) = 1 := by
      rw [← mul_pow]
      simp
    rw [e, iteratedDeriv_eq_iterate, iter_deriv_inv, hp, div_mul_eq_mul_div,
      show (-1 : ℂ) ^ n * ((-1) ^ n * (n.factorial : ℂ) * (z⁻¹) ^ (n + 1))
        = (n.factorial : ℂ) * (z⁻¹) ^ (n + 1) by
          linear_combination ((n.factorial : ℂ) * (z⁻¹) ^ (n + 1)) * hs,
      mul_div_mul_left _ _ hf]
  rw [hfun]
  exact h2
