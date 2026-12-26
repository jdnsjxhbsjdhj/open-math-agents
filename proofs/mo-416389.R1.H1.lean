import OMAReductions.R_mo_416389_R1


theorem OMA.solution : OMA.R_mo_416389_R1.H1 := by
  refine ⟨fun k hk0 ⟨r, hr⟩ hp => ?_, fun k hunb => ?_⟩
  · have hdvd : 2 ∣ 2 + k := ⟨r + 1, by omega⟩
    have hEq := (hp.dvd_iff_eq (by norm_num : (2 : ℕ) ≠ 1)).mp hdvd
    omega
  · refine Set.infinite_of_forall_exists_gt (fun N => ?_)
    obtain ⟨p, hge, hmem⟩ := hunb (max (N + 1) 3) (le_max_right (N + 1) 3)
    exact ⟨p, hmem, by omega⟩
