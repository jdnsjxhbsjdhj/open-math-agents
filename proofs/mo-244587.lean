import OMAStatements.S_mo_244587
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_244587.main := by
  refine ⟨fun k _ _ => ⟨fun f => ?_, fun f => ⟨fun h => ⟨_, eq_C_of_derivative_eq_zero h⟩,
    by rintro ⟨c, rfl⟩; exact derivative_C⟩⟩, fun k _ p _ hp => ?_⟩
  · induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      exact ⟨a + b, map_add _ _ _⟩
    | monomial n a =>
      exact ⟨monomial (n+1) (a / (n+1)), by simp [derivative_monomial, Nat.cast_add_one_ne_zero n]⟩
  have h2 (f : Polynomial k) (n : ℕ) : f.derivative.coeff (p * n + (p - 1)) = 0 := by
    have := hp.pos
    have c : (((p * n + (p - 1) : ℕ) : k) + 1) = 0 := by
      rw [← Nat.cast_add_one, CharP.cast_eq_zero_iff k p]
      exact ⟨n+1, by rw [Nat.mul_add]; omega⟩
    rw [coeff_derivative, c, mul_zero]
  refine ⟨fun f => ⟨fun h m hm => ?_, fun h => ?_⟩, h2, ?_, ?_⟩
  · cases m with
    | zero => exact absurd (dvd_zero p) hm
    | succ m =>
      have := congrArg (fun q => q.coeff m) h
      simp only [coeff_derivative, coeff_zero] at this
      exact (mul_eq_zero.1 this).resolve_right fun h' =>
        hm ((CharP.cast_eq_zero_iff k p _).1 (by exact_mod_cast h'))
  · ext m
    rw [coeff_derivative, coeff_zero]
    by_cases hm : p ∣ m+1
    · rw [← Nat.cast_add_one, (CharP.cast_eq_zero_iff k p _).2 hm, mul_zero]
    · rw [h _ hm, zero_mul]
  · apply LinearIndependent.of_comp (LinearMap.ker (derivative : Polynomial k →ₗ[k] Polynomial k)).subtype
    convert (basisMonomials k).linearIndependent.comp (fun n => p * n)
      (mul_right_injective₀ hp.ne_zero) using 1
    funext n
    simp [X_pow_eq_monomial]
  · rw [linearIndependent_iff']
    intro s g hg i hi
    have hg' : Submodule.Quotient.mk (p := LinearMap.range (derivative : Polynomial k →ₗ[k] Polynomial k))
        (∑ j ∈ s, g j • (X : Polynomial k) ^ (p * j + (p - 1))) = 0 := by
      rw [← hg, ← Submodule.mkQ_apply, map_sum]
      simp only [map_smul, Submodule.mkQ_apply]
    rw [Submodule.Quotient.mk_eq_zero] at hg'
    obtain ⟨f, hf⟩ := hg'
    have := congrArg (fun q => q.coeff (p * i + (p - 1))) hf
    simpa [h2, finset_sum_coeff, coeff_X_pow, hp.ne_zero, hi] using this.symm
