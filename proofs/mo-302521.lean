import OMAStatements.S_mo_302521

open OMA.S_mo_302521

theorem OMA.solution : type_of% @OMA.S_mo_302521.main := by
  intro A B C R S T U V box genA genB right left dense P hp base
  have pull (X : Type) (L : Rules X) (F : X → C) (h : ExactOnObjects L T F) :
      ClosedUnder L (fun x => P (F x)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a n ha
      rw [h.1]
      exact hp.1 _ _ ha
    · intro a b c t ha hb
      exact hp.2.1 _ _ _ (h.2.1 a b c t) ha hb
    · intro a b r hb
      exact hp.2.2 _ _ (h.2.2 a b r) hb
  apply dense P hp
  rintro _ ⟨a,b,rfl⟩
  refine genA _ (pull A R _ (left b)) ?_ a
  intro u hu
  refine genB _ (pull B S _ (right u)) ?_ b
  intro v hv
  exact base _ ⟨u,v,hu,hv,rfl⟩
