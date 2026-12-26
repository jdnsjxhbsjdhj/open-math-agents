import OMAReductions.R_oeis_a060464_R1_H2_R1_H1_R1

-- Credit: @Egor-971
/-!
We prove the stronger statement without any of the three exclusion hypotheses.
The quotient by nine runs from 40 through 73. Each case supplies an explicit
integer triple, so the kernel only has to check an equality of closed terms.
For 478 we use the known triple of R. Lukes, also recorded in
https://citeseerx.ist.psu.edu/document?doi=bb59eaaad5f56a8cb6404ff31f531d9f0d4ad0f6 .
-/

theorem OMA.solution : OMA.R_oeis_a060464_R1_H2_R1_H1_R1.H1 := by
  intro n hlo hhi hmod _ _ _
  obtain ⟨q, hq, hq', rfl⟩ : ∃ q : ℕ, 40 ≤ q ∧ q ≤ 73 ∧ n = 9*q + 1 :=
    ⟨n / 9, by omega, by omega, by omega⟩
  clear hlo hhi hmod
  interval_cases q
  · exact ⟨-78, 76, 33, by decide⟩  -- 361
  · exact ⟨12, -11, -3, by decide⟩  -- 370
  · exact ⟨8, -5, -2, by decide⟩  -- 379
  · exact ⟨9, -6, -5, by decide⟩  -- 388
  · exact ⟨12, -11, 0, by decide⟩  -- 397
  · exact ⟨36, -35, -15, by decide⟩  -- 406
  · exact ⟨15, -14, -6, by decide⟩  -- 415
  · exact ⟨10, -8, -4, by decide⟩  -- 424
  · exact ⟨-32, 26, 25, by decide⟩  -- 433
  · exact ⟨13, -12, -3, by decide⟩  -- 442
  · exact ⟨22, -20, -13, by decide⟩  -- 451
  · exact ⟨139, -119, -100, by decide⟩  -- 460
  · exact ⟨13, -12, 0, by decide⟩  -- 469
  · exact ⟨-1368722, -13434503, 13439237, by decide⟩  -- 478
  · exact ⟨10, -8, -1, by decide⟩  -- 487
  · exact ⟨8, -2, -2, by decide⟩  -- 496
  · exact ⟨9, -6, -2, by decide⟩  -- 505
  · exact ⟨-17, 16, 11, by decide⟩  -- 514
  · exact ⟨13, -11, -7, by decide⟩  -- 523
  · exact ⟨10, -7, -5, by decide⟩  -- 532
  · exact ⟨28, -27, -12, by decide⟩  -- 541
  · exact ⟨-15, 13, 12, by decide⟩  -- 550
  · exact ⟨-137, 117, 99, by decide⟩  -- 559
  · exact ⟨10, -6, -6, by decide⟩  -- 568
  · exact ⟨9, -5, -3, by decide⟩  -- 577
  · exact ⟨201, -186, -119, by decide⟩  -- 586
  · exact ⟨-39, 37, 21, by decide⟩  -- 595
  · exact ⟨9, -5, 0, by decide⟩  -- 604
  · exact ⟨381, -375, -137, by decide⟩  -- 613
  · exact ⟨37, -36, -15, by decide⟩  -- 622
  · exact ⟨15, -14, 0, by decide⟩  -- 631
  · exact ⟨16, -12, -12, by decide⟩  -- 640
  · exact ⟨10, -7, -2, by decide⟩  -- 649
  · exact ⟨22, -21, -9, by decide⟩  -- 658
