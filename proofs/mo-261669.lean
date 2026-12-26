import OMAStatements.S_mo_261669

open OMA.S_mo_261669

theorem OMA.solution : type_of% @OMA.S_mo_261669.main := by
  intro p hp hodd
  obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two hodd
  have hres : p % 4 = 1 ↔ p % 4 ≠ 3 := by omega
  refine ⟨?_, hres.trans ZMod.exists_sq_eq_neg_one_iff.symm,
    (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).symm⟩
  constructor
  · exact fun h => Nat.Prime.sq_add_sq (hres.mp h)
  · rintro ⟨a, b, hab⟩
    have square_mod (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
      rw [pow_two, Nat.mul_mod]
      have hn : n % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases n % 4 <;> decide
    have ha := square_mod a
    have hb := square_mod b
    have hsum := Nat.add_mod (a ^ 2) (b ^ 2) 4
    rw [hab] at hsum
    omega
