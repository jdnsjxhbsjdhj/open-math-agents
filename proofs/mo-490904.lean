import OMAStatements.S_mo_490904
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_490904.main := by
  intro α _
  have hle : ∀ p : LTSeries α, (p.length : ℕ∞) ≤ Order.height p.last := fun p ↦ by
    unfold Order.height
    exact le_iSup₂_of_le p (le_refl p.last) le_rfl
  refine ⟨fun p hp ↦ le_trans (by exact_mod_cast hp) (hle p), fun hbd ↦ ⟨?_, ?_⟩⟩
  · ext a
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact lt_of_le_of_lt (hbd a) (by norm_num)
  · intro p
    have h : (p.length : ℕ∞) ≤ 2 := le_trans (hle p) (hbd p.last)
    exact_mod_cast h
