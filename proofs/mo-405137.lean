import OMAStatements.S_mo_405137

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_405137.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p A
    let f := Int.castRingHom (ZMod p)
    exact ⟨(AddMonoidHom.map_trace f A).symm, (f.map_det A).symm, A.charpoly_map f⟩
  · intro a b p h hab
    have hz : ((a - b : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_sub, hab, sub_self]
    have hd : (p : ℤ) ∣ a - b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    by_contra hn
    have hl := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hn))
      ((dvd_abs _ _).mpr hd)
    exact (not_le_of_gt h) hl
  · intro K _ C _ hsq hdet
    have hch := Matrix.aeval_self_charpoly C
    rw [Matrix.charpoly_fin_two] at hch
    have he : 1 - C.trace • C + -(1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
      simpa only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C, hsq, hdet, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, neg_smul, one_smul] using hch
    have hm : C.trace • C = 0 := by
      calc
        C.trace • C = -(1 - C.trace • C + -(1 : Matrix (Fin 2) (Fin 2) K)) := by abel
        _ = 0 := by rw [he, neg_zero]
    have ht : C.trace = 0 := by
      rcases smul_eq_zero.mp hm with ht | hc
      · exact ht
      · simp [hc] at hdet
    refine ⟨ht, ?_⟩
    rw [Matrix.charpoly_fin_two, ht, hdet]
    simp <;> ring
