import OMAReductions.R_oeis_a245852_R1_H2_R1

-- Credit: @openai1226
-- Separate the nilpotent and invertible components of the base modulo 10^m.
theorem OMA.solution : OMA.R_oeis_a245852_R1_H2_R1.H1 := by
  intro m k h
  let t := Nat.totient (5 ^ m)
  let r := m + (k - m) % t
  change 8 ^ k ≡ 8 ^ r [MOD 10 ^ m]
  rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow]
  apply (Nat.modEq_and_modEq_iff_modEq_mul
    (((show Nat.Coprime 2 5 by decide).pow_left m).pow_right m)).mp
  constructor
  · have zero (n : ℕ) (hn : m ≤ n) : 8 ^ n ≡ 0 [MOD 2 ^ m] :=
      Nat.modEq_zero_iff_dvd.mpr
        ((Nat.pow_dvd_pow 2 hn).trans (pow_dvd_pow_of_dvd (by decide : (2 : ℕ) ∣ 8) n))
    exact (zero k h).trans (zero r (Nat.le_add_right _ _)).symm
  · have unit : 8 ^ t ≡ 1 [MOD 5 ^ m] :=
      Nat.ModEq.pow_totient ((show Nat.Coprime 8 5 by decide).pow_right m)
    have split : k = r + t * ((k - m) / t) := by
      unfold r
      rw [add_assoc, Nat.mod_add_div, Nat.add_sub_of_le h]
    have eq := (unit.pow ((k - m) / t)).mul_left (8 ^ r)
    rw [one_pow, mul_one, ← pow_mul, ← pow_add, ← split] at eq
    exact eq
