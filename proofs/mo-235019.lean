import OMAStatements.S_mo_235019
open OMA.S_mo_235019

private theorem leastAction {V : Type} [Fintype V] [DecidableEq V]
    {h : V → ℕ} {a : V → ℕ → V} {u w : V → ℕ}
    (hu : legal h a u) (hw : stable h a w) : u ≤ w := by
  obtain ⟨m, b, hz, rfl, step⟩ := hu
  suffices bound : ∀ i ≤ m, b i ≤ w from bound m le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    rw [hz]
    exact fun _ => Nat.zero_le _
  | succ i ih =>
    intro hi
    have le := ih (Nat.le_of_succ_le hi)
    obtain ⟨v, over, move⟩ := step i hi
    have mono : arrivals a (b i) v ≤ arrivals a w v := by
      apply Finset.sum_le_sum
      intro x _
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le x))
        (fun _ _ _ => Nat.zero_le _)
    rw [move]
    intro x
    by_cases eq : x = v
    · subst x
      rw [Function.update_self]
      have hv := hw v
      exact Nat.le_of_lt_succ (over.trans_le ((Nat.add_le_add_left mono _).trans hv))
    · rw [Function.update_of_ne eq]
      exact le x

theorem OMA.solution : type_of% @OMA.S_mo_235019.main := by
  intro V _ _ h a u w hu hw
  have le := leastAction hu hw
  exact ⟨le, fun su lw => le_antisymm le (leastAction lw su)⟩
