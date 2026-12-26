import OMAStatements.S_mo_476186
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476186.main := by
  intro I D _ _ c
  constructor
  · rintro ⟨d, hd⟩ a b
    exact ⟨d, fun i => ⟨hd a i, hd b i⟩⟩
  · intro h
    have hmin : ∃ d, ∀ e, ∑ i, c d i ≤ ∑ i, c e i := by
      obtain ⟨d, hd⟩ := Nat.sInf_mem (Set.range_nonempty (fun d => ∑ i, c d i))
      exact ⟨d, fun e => hd.le.trans (Nat.sInf_le ⟨e, rfl⟩)⟩
    obtain ⟨d, hd⟩ := hmin
    refine ⟨d, fun e i => ?_⟩
    obtain ⟨f, hf⟩ := h d e
    by_contra hlt
    have h1 : ∑ i, c f i < ∑ i, c d i :=
      Finset.sum_lt_sum (fun j _ => (hf j).1) ⟨i, Finset.mem_univ i, by have := (hf i).2; omega⟩
    exact absurd (hd f) (not_le.mpr h1)
