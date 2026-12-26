import OMAStatements.S_mo_142116

open OMA.S_mo_142116

theorem OMA.solution : type_of% @OMA.S_mo_142116.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n m hn hm
    have hn0 : n - 1 ≠ 0 := by omega
    have hnm : n - 1 ≠ m - 1 := by omega
    have empty (i : PLift (n - 1 = 0 ∨ n - 1 = m - 1)) : False :=
      i.down.elim hn0 hnm
    have hz (x : He2 m (n - 1)) : x = 0 := by
      funext i
      exact (empty i).elim
    refine ⟨?_, ?_, hz _, ?_, ?_, ?_, ?_⟩
    · intro f
      ext x i
      exact (empty i).elim
    · funext i
      rfl
    · intro hi
      have h : genBeta n = 0 := hi ((hz _).trans (hz _).symm)
      have he := congrFun h ⟨Or.inr rfl⟩
      exact one_ne_zero he
    · apply top_unique
      intro y _
      refine ⟨fun _ => y ⟨Or.inl rfl⟩, ?_⟩
      funext i
      change y ⟨Or.inl rfl⟩ = y i
      congr 1
    · apply top_unique
      intro x _
      exact LinearMap.mem_ker.mpr (hz _)
    · intro k x
      funext i
      by_cases hk : k = 0
      · subst k
        rfl
      · change (if h : k = 0 then swapAct n k x ⟨Or.inl h⟩ else 0) =
          swapAct m k (embHe2 n m k x) i
        simp only [dif_neg hk, swapAct, if_neg hk, Pi.smul_apply, smul_eq_mul]
        change 0 = (-1 : ℚ) ^ m * (if h : k = 0 then x ⟨Or.inl h⟩ else 0)
        rw [dif_neg hk, mul_zero]
  · intro n hn
    have hn0 : n - 1 ≠ 0 := by omega
    exact ⟨rfl, if_neg hn0⟩
  · intro n m hn hm K inst G P
    refine ⟨zeroBracket n G, ?_, ?_⟩
    · intros
      rfl
    · intro G' f hf p q a b
      exact hf _
