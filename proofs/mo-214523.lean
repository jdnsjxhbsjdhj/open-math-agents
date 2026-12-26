import OMAStatements.S_mo_214523

open OMA.S_mo_214523

theorem OMA.solution : type_of% @OMA.S_mo_214523.main := by
  constructor
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    change padicValInt 2 ((8292375 : ℤ) * (2 : ℕ)) = 1
    rw [padicValInt_mul_eq_succ _ (by decide)]
    rw [padicValInt.eq_zero_of_not_dvd (by decide)]
  · intro p hp n ζ h
    have hk : 0 < p ^ n := pow_pos hp.out.pos _
    have hu : IsUnit ζ := IsUnit.of_pow_eq_one h hk.ne'
    refine ⟨PadicInt.isUnit_iff.mp hu, hu, ?_⟩
    have hr : PadicInt.toZMod ζ = 1 := by
      have he : (PadicInt.toZMod ζ) ^ (p ^ n) = 1 := by
        rw [← map_pow, h, map_one]
      have hsub : (PadicInt.toZMod ζ - 1) ^ (p ^ n) = 0 := by
        rw [sub_pow_char_pow, he, one_pow, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
    have hz : PadicInt.toZMod (ζ - 1) = 0 := by simp [map_sub, hr]
    apply PadicInt.mem_nonunits.mp
    apply (IsLocalRing.mem_maximalIdeal _).mp
    rw [← PadicInt.ker_toZMod]
    exact RingHom.mem_ker.mpr hz
