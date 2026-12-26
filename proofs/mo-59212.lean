import OMAStatements.S_mo_59212

open OMA.S_mo_59212

namespace W

lemma tt : t ℚ * t ℚ = 1 := by
  unfold t
  rw [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.one_def]
  congr 1

lemma sq : (t ℚ - 1) * (t ℚ - 1) = (-2 : ℚ) • (t ℚ - 1) := by
  have h := tt
  rw [neg_smul, two_smul]
  linear_combination h

lemma pw (n : ℕ) : (t ℚ - 1) ^ (n + 1) = (-2 : ℚ) ^ n • (t ℚ - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, smul_mul_assoc, sq, smul_smul, ← pow_succ]

noncomputable def rank : K ℚ →ₐ[ℚ] ℚ := AddMonoidAlgebra.lift ℚ ℚ (ZMod 2) 1

lemma rank_t : rank (t ℚ) = 1 := by
  unfold rank t
  rw [AddMonoidAlgebra.lift_single]
  simp

lemma ne : t ℚ - 1 ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : K ℚ => x.coeff 1) h
  have z : (1 : ZMod 2) ≠ 0 := by decide
  simp [t, AddMonoidAlgebra.one_def, z, z.symm] at h1

end W

theorem OMA.solution : type_of% @OMA.S_mo_59212.main := by
  refine ⟨⟨W.tt, ⟨W.rank, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · rw [map_sub, W.rank_t, map_one, sub_self]
  · intro n
    rw [W.pw]
    exact smul_ne_zero (pow_ne_zero _ (by norm_num)) W.ne
  · refine ⟨(-(1/2) : ℚ) • (t ℚ - 1), ?_, ?_, ?_⟩
    · rw [smul_mul_smul_comm, W.sq, smul_smul]
      norm_num
    · exact smul_ne_zero (by norm_num) W.ne
    · intro h
      have := congrArg W.rank h
      rw [map_smul, map_sub, W.rank_t, map_one] at this
      norm_num at this
  · intro k G V W _ _ _ _ _ _ _ _ ρ σ f hf hs w hw
    obtain ⟨v, rfl⟩ := hs w
    refine ⟨⅟(Fintype.card G : k) • ∑ g : G, ρ g v, fun h => ?_, ?_⟩
    · rw [map_smul, map_sum]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
      simp [map_mul]
    · rw [map_smul, map_sum]
      simp only [hf, hw, Finset.sum_const, Finset.card_univ]
      rw [← Nat.cast_smul_eq_nsmul k, smul_smul, invOf_mul_self, one_smul]
  · refine ⟨AddMonoidHom.fst _ _ + AddMonoidHom.snd _ _, ?_, ?_, ?_⟩
    · intro x
      exact ⟨(x, 0), by simp⟩
    · intro v
      simp [add_comm]
    · rintro ⟨a, b⟩ h
      have e : b = a := congrArg Prod.fst h
      subst e
      simp [CharTwo.add_self_eq_zero]
