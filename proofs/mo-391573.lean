import OMAStatements.S_mo_391573

open OMA.S_mo_391573

theorem OMA.solution : type_of% @OMA.S_mo_391573.main := by
  intro C _ x y n
  have const : ∀ (g : Grid x y n) (i : Fin (n+1)), g.val i = g.val 0 := by
    intro g i
    simpa using g.property 0 i (Fin.zero_le i)
  constructor
  · constructor
    · intro a b h
      apply Subtype.ext
      funext i
      exact (const a i).trans (h.trans (const b i).symm)
    · intro u
      exact ⟨⟨fun _ => u, by intros; simp⟩, rfl⟩
  · intro m f g
    exact const g _
