import OMAReductions.R_oeis_a160025_R1

-- Admissibility for OEIS A160025, reduction R1 by @hafidh561.
-- Credit: @alan008

open Polynomial

theorem OMA.solution : OMA.R_oeis_a160025_R1.H2 := by
  have hm := monic_X_pow_add_C (28642 : ℤ) (n := 4) (by decide)
  have hd := degree_X_pow_add_C (n := 4) (by decide) (28642 : ℤ)
  refine ⟨⟨by rw [hd]; norm_num, ?_, by rw [hm.leadingCoeff]; decide⟩, ?_⟩
  · refine irreducible_of_eisenstein_criterion
      ((Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two)
      ?_ ?_ (by rw [hd]; norm_num) ?_ hm.isPrimitive
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
      decide
    · intro n hn
      have h : n ≠ 4 := by
        rintro rfl
        exact (lt_irrefl _) (by rwa [hd] at hn)
      rw [Ideal.mem_span_singleton, coeff_add, coeff_X_pow, if_neg h, zero_add, coeff_C]
      split <;> decide
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_add, coeff_X_pow, coeff_C]
      decide
  · intro p hp
    by_cases h : p ∣ 28643
    · -- The products at 1 and 2 are 28643 and 57316 and are coprime.
      have avoid : ¬ p ∣ 57316 := fun d => hp.not_dvd_one
        ((by decide : Nat.gcd 28643 57316 = 1) ▸ Nat.dvd_gcd h d)
      exact ⟨2, fun d => avoid (dvd_mul_of_dvd_left (by exact_mod_cast d) 28658),
        fun d => avoid (dvd_mul_of_dvd_right (by exact_mod_cast d) 2)⟩
    · exact ⟨1, by exact_mod_cast hp.not_dvd_one, by exact_mod_cast h⟩
