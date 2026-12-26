import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2

-- Credit: @bigdegenenergy

open scoped BigOperators

theorem OMA.solution :
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2.H2 := by
  intro n i hn hi hbound hpow
  obtain ⟨r, hr⟩ := hpow
  rw [← hr, ZMod.natCast_eq_zero_iff]
  refine Nat.prime_two.dvd_choose_pow hi.ne' ?_
  intro hieq
  have heq : n + 1 = 2 ^ r * 2 := by omega
  exact hn (r + 1) (by rw [pow_succ, ← heq])
