import OMAReductions.R_opg_seymours_self_minor_conjecture_R1
theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R1.H1 := by
  intro V _ _ G ⟨C, hconn, hdisj, hadj⟩
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat V
  refine ⟨fun v => C (ι v + 1), ⟨fun v => (hconn _).1, ?_, ?_⟩, ?_⟩
  · intro u v huv
    apply hdisj
    intro h
    exact huv (hι (by omega))
  · intro u v huv
    apply hadj
    intro h
    exact G.ne_of_adj huv (hι (by omega))
  · left
    obtain ⟨w, hw⟩ := (hconn 0).2
    refine ⟨w, fun v hv => ?_⟩
    have hd : Disjoint (C 0) (C (ι v + 1)) := hdisj (by omega)
    exact Set.disjoint_left.mp hd hw hv
