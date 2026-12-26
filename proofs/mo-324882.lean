import OMAStatements.S_mo_324882

open OMA.S_mo_324882

theorem OMA.solution : type_of% @OMA.S_mo_324882.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ u c d hu hd
    field_simp
  · intro p u D d hp hu hd h
    letI : Fact p.Prime := ⟨hp⟩
    subst D
    have hval : padicValInt p (u ^ 12 * d) =
        12 * padicValInt p u + padicValInt p d := by
      rw [padicValInt.mul (pow_ne_zero _ hu) hd]
      simp only [padicValInt, Int.natAbs_pow, padicValNat.pow]
    refine ⟨hval, ?_⟩
    rw [hval]
    intro hlt hdiv
    have hpos : 0 < padicValInt p u := by
      apply Nat.pos_of_ne_zero
      intro hz
      exact (padicValInt.eq_zero_iff.mp hz).elim hp.ne_one (fun h => h.elim hu (fun hn => hn hdiv))
    omega
  · intro c D u a b hg hc hD
    have hcd : u ∣ c := by
      refine ⟨u ^ 3 * a, ?_⟩
      rw [hc]
      ring
    have hDd : u ∣ D := by
      refine ⟨u ^ 11 * b, ?_⟩
      rw [hD]
      ring
    have hunit : u.natAbs ∣ 1 := by
      have h := Int.dvd_gcd (Int.natAbs_dvd.mpr hcd) (Int.natAbs_dvd.mpr hDd)
      simpa [hg] using h
    exact Int.isUnit_iff.mp (Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp hunit))
