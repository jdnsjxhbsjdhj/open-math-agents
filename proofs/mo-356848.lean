import OMAStatements.S_mo_356848

open CategoryTheory MonoidalCategory OMA.S_mo_356848 in
-- Cyclicity: slide f through the coevaluation as its mate, exchange with g, and return it through the evaluation.
theorem OMA.solution : type_of% @OMA.S_mo_356848.main :=
  ⟨by simp [catTrace], fun f g => by
    simp [catTrace, ← reassoc_of% coevaluation_comp_rightAdjointMate f, whisker_exchange_assoc, -BraidedCategory.braiding_naturality_left_assoc, rightAdjointMate_comp_evaluation]
    simp⟩
