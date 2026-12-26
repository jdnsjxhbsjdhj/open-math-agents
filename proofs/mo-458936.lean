import OMAStatements.S_mo_458936

open OMA.S_mo_458936

theorem OMA.solution : type_of% @OMA.S_mo_458936.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ P I _ _ h
    exact ⟨inferInstance, ⟨QuotientGroup.quotientQuotientEquivQuotient P I h⟩⟩
  · intro G _ _ P I _ _ h
    have hI := Subgroup.card_mul_index I
    have hP := Subgroup.card_mul_index (P.subgroupOf I)
    have hcard : Nat.card (P.subgroupOf I) = Nat.card P :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv
    rw [hcard] at hP
    change Nat.card P * Nat.card (I ⧸ P.subgroupOf I) = Nat.card I at hP
    change Nat.card I * Nat.card (G ⧸ I) = Nat.card G at hI
    rw [hP, hI]
  · intro p a m N h
    exact ⟨h.symm.pow_left a, by omega⟩
