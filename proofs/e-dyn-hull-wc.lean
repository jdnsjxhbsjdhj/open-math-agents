import OMAStatements.S_e_dyn_hull_wc

-- The partial convex hull statement of @kent234535. This proves the
-- extremum invariant for a fixed direction, without a balancing assumption.
open OMA.S_e_dyn_hull_wc

namespace DirectionalMax

theorem merge (d a b : Pt) (s t : List Pt) (ha : IsExtreme d a s)
    (hb : IsExtreme d b t) : IsExtreme d (betterDir d a b) (s ++ t) := by
  unfold betterDir
  split
  next h =>
    refine ⟨List.mem_append_left _ ha.1, ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hs | ht
    · exact ha.2 x hs
    · exact Int.le_trans (hb.2 x ht) h
  next h =>
    refine ⟨List.mem_append_right _ hb.1, ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with hs | ht
    · have h' : dot d a ≤ dot d b := by omega
      exact Int.le_trans (ha.2 x hs) h'
    · exact hb.2 x ht

theorem correct (d : Pt) (t : HullTree) : IsExtreme d (treeExt d t) (toList t) := by
  induction t with
  | leaf p => simp [IsExtreme, treeExt, toList]
  | node l r ihl ihr => exact merge d _ _ _ _ ihl ihr

end DirectionalMax

theorem OMA.solution : type_of% @OMA.S_e_dyn_hull_wc.main := by
  refine ⟨?_, ?_, ?_, ?_, DirectionalMax.merge, DirectionalMax.correct, ?_⟩
  · intro p q r
    unfold orient2D
    grind
  · intro p q r
    unfold orient2D
    grind
  · intro v p q r
    simp only [orient2D, shift]
    grind
  · intro p r
    simp [orient2D]
  · intro d p t
    exact ⟨by simp [height], DirectionalMax.correct d (.node (.leaf p) t)⟩
