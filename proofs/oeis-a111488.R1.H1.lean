import OMAReductions.R_oeis_a111488_R1

open OMA.S_oeis_a111488

theorem OMA.solution : OMA.R_oeis_a111488_R1.H1 := by
  refine ⟨?_, fun hunb => ?_⟩
  · decide
  · refine Set.infinite_of_forall_exists_gt (fun k => ?_)
    obtain ⟨p, hgt, hp, hdig⟩ := hunb (max k 104) (by omega)
    exact ⟨p, ⟨hp, hdig⟩, by omega⟩
