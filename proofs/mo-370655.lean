import OMAStatements.S_mo_370655

open CategoryTheory OMA.S_mo_370655

theorem OMA.solution : type_of% @OMA.S_mo_370655.main := by
  intro D _ P K h
  classical
  let r := Nat.find h
  obtain ⟨hr, hk⟩ := Nat.find_spec h
  refine ⟨r, hr, ?_⟩
  intro E he n
  rw [smul_add, P.add_mem_cancel_right (P.nsmul_mem he n)]
  constructor
  · intro hn
    apply Nat.dvd_of_mod_eq_zero
    by_contra hnz
    have hm : (n % r) • K ∈ P := by
      have hh := P.sub_mem hn (P.nsmul_mem hk (n / r))
      rw [← mul_smul, Nat.mul_comm (n / r), sub_eq_add_neg, ← sub_nsmul K (Nat.mul_div_le n r),
        ← Nat.mod_eq_sub_mul_div] at hh
      exact hh
    exact (Nat.find_min h (Nat.mod_lt n hr)) ⟨Nat.pos_of_ne_zero hnz, hm⟩
  · rintro ⟨k, rfl⟩
    rw [Nat.mul_comm, mul_smul]
    exact P.nsmul_mem hk k
