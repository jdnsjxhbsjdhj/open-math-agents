import OMAStatements.S_mo_194253

open OMA.S_mo_194253

theorem OMA.solution : type_of% @OMA.S_mo_194253.main := by
  constructor
  · intro g dG dZ δ n
    dsimp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · intro K L _ _ _ B _ hInv ξ x y
    unfold kksForm
    refine ⟨by simp, ?_, ?_⟩
    · rw [← map_neg, lie_skew]
    · intro hx
      rw [← hInv, ← lie_skew ξ x, hx, neg_zero]
      simp
