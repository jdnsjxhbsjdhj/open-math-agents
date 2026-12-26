import OMAStatements.S_mo_221804
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_221804.main := by
  intro m k p c hc d
  constructor
  · rintro ⟨a, b, -, -, ha, hb, rfl⟩ i h1 h2
    simp [ha i h2, hb i h1]
  · intro h
    refine ⟨fun i => if 0 ≤ i then c i else 0, fun i => if 0 ≤ i then 0 else c i,
      hc.subset ?_, hc.subset ?_, ?_, ?_, ?_⟩
    · intro i hi hci
      apply hi
      simp [hci]
    · intro i hi hci
      apply hi
      simp [hci]
    · intro i hi
      exact if_neg (not_le.mpr hi)
    · intro i hi
      by_cases h0 : 0 ≤ i
      · exact if_pos h0
      · exact (if_neg h0).trans (h i hi (not_le.mp h0))
    · funext i
      by_cases h0 : 0 ≤ i <;> simp [h0]
