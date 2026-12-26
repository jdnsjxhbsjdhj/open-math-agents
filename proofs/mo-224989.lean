import OMAStatements.S_mo_224989

open OMA.S_mo_224989

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224989.main) := by
  intro hmain
  let i := Int.castAddHom ℚ
  obtain ⟨j, _, hj, _, _⟩ := hmain 2 Nat.prime_two ℤ (ℚ ⧸ i.range) ℚ
    ⟨i, QuotientAddGroup.mk' _, Int.cast_injective, QuotientAddGroup.mk'_surjective _,
      (QuotientAddGroup.ker_mk' i.range).symm⟩
  let x : completion 2 ℤ := ⟨fun n => red 2 ℤ n 1, fun _ => ⟨1, rfl, rfl⟩⟩
  have hx : j x = 0 := by
    apply Subtype.ext
    funext n
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective (powers 2 ℚ n) ((j x).1 n)
    rw [← ha]
    apply (QuotientAddGroup.eq_zero_iff a).2
    exact ⟨a / 2 ^ n, by simp [nsmul_eq_mul, field]⟩
  have h1 : red 2 ℤ 1 1 = 0 := congrFun (congrArg Subtype.val (hj (hx.trans j.map_zero.symm))) 1
  obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff (1 : ℤ)).1 h1
  norm_num [nsmul_eq_mul] at hy
  omega
