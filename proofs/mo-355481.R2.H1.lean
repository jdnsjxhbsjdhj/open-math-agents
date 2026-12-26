import OMAReductions.R_mo_355481_R2

-- Credit: @longvvy

/-! Directed coarea identity via Finset double counting. -/

open Finset

theorem OMA.solution : OMA.R_mo_355481_R2.H1 := by
  intro n A f d hf
  norm_cast
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  rw [← card_filter]
  rw [show (range d).filter (fun i => f e.1 ≤ i ∧ i < f e.2) =
      Ico (f e.1) (f e.2) by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    have := hf e.2
    omega, Nat.card_Ico]
