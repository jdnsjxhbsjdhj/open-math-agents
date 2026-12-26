import OMAStatements.S_mo_456044
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_456044.main := by
  refine ⟨fun _ _ _ _ _ _ _ _ e he ↦ ⟨QuotientGroup.congr _ _ e (by ext; simp [he, ← e.eq_symm_apply]),
    fun _ ↦ rfl, fun _ h ↦ MulEquiv.ext (Quot.ind h)⟩, fun n _ ↦ ?_⟩
  have e := (ZMod.AddAutEquivUnits n).1
  cases n
  omega
  exact ⟨⟨e⟩, by simpa using Nat.card_congr e⟩
