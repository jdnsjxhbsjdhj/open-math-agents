import OMAReductions.R_Erdos456_erdos_456_parts_ii_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_ii_R1_H2_R1.H1 := by
  intro P dec B N
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ]
    refine le_trans ?_ (Nat.add_le_add_right ih (Nat.count (P B) N))
    clear ih
    induction N with
    | zero => simp
    | succ n hn =>
      simp only [Nat.count_succ]
      have split : (∃ j < B + 1, P j n) → (∃ j < B, P j n) ∨ P B n := by
        rintro ⟨j, hj, hp⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
        · exact Or.inl ⟨j, h, hp⟩
        · exact Or.inr hp
      split_ifs <;> try omega
      rename_i h h₁ h₂
      exact ((split h).elim h₁ h₂).elim
