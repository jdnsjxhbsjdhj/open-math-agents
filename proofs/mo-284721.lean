import OMAStatements.S_mo_284721

open OMA.S_mo_284721

theorem OMA.solution : type_of% @OMA.S_mo_284721.main := by
  intro F _ _ m n
  classical
  by_cases hmn : m ≤ n
  · have rows : ∀ A : Matrix (Fin m) (Fin n) F, A.rank = m ↔ LinearIndependent F A.row := by
      intro A
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin,
        ← A.rank_eq_finrank_span_row, eq_comm]
    let e : {A : Matrix (Fin m) (Fin n) F // A.rank = m} ≃
        {s : Fin m → Fin n → F // LinearIndependent F s} :=
      Equiv.subtypeEquivRight rows
    have hn : Module.finrank F (Fin n → F) = n := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e]
    simpa only [hn] using
      (card_linearIndependent (K := F) (V := Fin n → F) (k := m) (by simpa only [hn] using hmn))
  · letI : IsEmpty {A : Matrix (Fin m) (Fin n) F // A.rank = m} :=
      ⟨fun A => hmn (A.property ▸ A.val.rank_le_width)⟩
    rw [Fintype.card_eq_zero]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨n, Nat.lt_of_not_ge hmn⟩ : Fin m))
      (Nat.sub_self _)
