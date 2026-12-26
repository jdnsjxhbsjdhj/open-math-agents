import OMAStatements.S_mo_383703
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_383703.main := by
  intro A B _ _ U V f h1 h2 h3 h4
  refine ⟨(injective_iff_map_eq_zero f).2 fun a ha => h1 a (h3 a ?_) ha, fun b => ?_⟩
  · rw [ha]
    exact V.zero_mem
  · obtain ⟨a, ha⟩ := h4 b
    obtain ⟨c, _, hc⟩ := h2 _ ha
    exact ⟨c + a, by rw [map_add, hc, sub_add_cancel]⟩
