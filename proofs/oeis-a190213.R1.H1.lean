import OMAReductions.R_oeis_a190213_R1

/-!
# Counting simultaneous roots in a prime-power interval

The unit group modulo an odd prime power is cyclic, so it has at most g
elements of order dividing g. Products of powers of 2 and of an odd x > 1
are pairwise distinct as integers, and below the modulus they remain
distinct as residues.
-/

theorem OMA.solution : OMA.R_oeis_a190213_R1.H1 := by
  intro q a g x u v hp ha hg _ odd big h2 hx h
  have : NeZero q := ⟨hp.ne_zero⟩
  have := ZMod.isCyclic_units_of_prime_pow q hp
    (by rintro rfl; simpa [Nat.ModEq, hg.ne'] using h2.of_dvd (pow_dvd_pow 2 ha)) a
  simp [← ZMod.natCast_eq_natCast_iff] at h2 hx
  have strip {a b c d : ℕ} (e : 2^a * x^b = 2^c * x^d) : a ≤ c :=
    Nat.pow_dvd_pow_iff_le_right'.1 ((odd.coprime_two_left.pow a d).dvd_mul_right.1 (Dvd.intro _ e))
  simpa using (Finset.card_le_card_of_injOn (s := Finset.Iic u ×ˢ Finset.Iic v)
    (fun z => Units.ofPowEqOne _ _ h2 hg.ne' ^ z.1 * Units.ofPowEqOne _ _ hx hg.ne' ^ z.2)
    (fun z _ => by simp [mul_pow, pow_right_comm _ _ g]) (by
      rintro ⟨i, j⟩ hij ⟨k, l⟩ hkl e
      simp at hij hkl
      have e := ((ZMod.natCast_eq_natCast_iff ..).1 (by simpa using congrArg Units.val e)).eq_of_lt_of_lt
        ((by gcongr <;> omega : 2^i*x^j ≤ _).trans_lt h) ((by gcongr <;> omega : 2^k*x^l ≤ _).trans_lt h)
      obtain rfl := le_antisymm (strip e) (strip e.symm)
      simp_all [Nat.pow_right_inj big])).trans (IsCyclic.card_pow_eq_one_le hg)
