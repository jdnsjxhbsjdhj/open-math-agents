import OMAStatements.S_mo_404621
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404621.main := by
  intro N _ A hA
  have key : ∀ P : N, Nat.card (N ⧸ A) • P ∈ A := by
    intro P
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
    exact card_nsmul_eq_zero'
  refine ⟨Nat.card_pos, key, fun P => addOrderOf_dvd_natCard _, ?_⟩
  intro G _ ι P
  exact ⟨_, key P, map_nsmul ι _ P⟩
