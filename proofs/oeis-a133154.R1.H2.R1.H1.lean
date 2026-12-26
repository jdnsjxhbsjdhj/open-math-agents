import OMAReductions.R_oeis_a133154_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a133154_R1_H2_R1.H1 := by
  intro p m hlarge hp h3 hm hl hres hroot
  have hsmall : m + 1 < p := by omega
  have hsquare : m^2 ≡ p-1-m [MOD p] := by
    apply Nat.ModEq.add_right_cancel' (m+1)
    rw [show p-1-m+(m+1) = p by omega, ← Nat.add_assoc]
    exact (Nat.modEq_zero_iff_dvd.mpr hroot).trans (by simp [Nat.ModEq])
  have hsq : m^2 % p = p-1-m :=
    calc
      m^2 % p = (p-1-m) % p := hsquare
      _ = p-1-m := Nat.mod_eq_of_lt (by omega)
  constructor
  · have hz : ((m : ZMod p)^2 + m + 1) = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hroot
    have he : (m : ZMod p)^3 - 1 = ((m : ZMod p)^2 + m + 1)*(m-1) := by ring
    rw [hz,zero_mul,sub_eq_zero] at he
    exact (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using he)
  · intro r hr hr3
    rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl
    · simp only [pow_one,Nat.mod_eq_of_lt hl]
      omega
    · simp only [hsq]
      omega
