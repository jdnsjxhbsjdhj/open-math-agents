import OMAStatements.S_oeis_a215672

/-!
617093 = 43 * 113 * 127 is a Poulet number (2^617092 = 1 mod 617093) with three prime factors, and
none of its prime factors q gives 617093 = q ((r + 1) q - r). Shorter version of the merged proof: the
prime factors come from Mathlib's `Nat.primeFactorsList_ofNat` simproc and compositeness from norm_num.
-/

open OMA.S_oeis_a215672 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a215672.main) := by
  intro h
  have hF : (617093 : ℕ).primeFactors = {43, 113, 127} := by
    simp only [Nat.primeFactors, Nat.primeFactorsList_ofNat]; decide
  obtain ⟨q, hq, r, hr⟩ := h 617093 ⟨by decide, by norm_num,
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; reduce_mod_char)⟩
    (by rw [hF]; decide)
  grind
