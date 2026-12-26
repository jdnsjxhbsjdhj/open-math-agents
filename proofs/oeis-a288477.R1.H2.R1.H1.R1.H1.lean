import OMAReductions.R_oeis_a288477_R1_H2_R1_H1_R1

-- Step oeis-a288477.R1.H2.R1.H1.R1.H1: for each m = 2 mod 4 up to 300 an explicit k (at most 4) with m + 2^k + 1 or m + 2^k - 1 prime, so m is not Good.

theorem OMA.solution : OMA.R_oeis_a288477_R1_H2_R1_H1_R1.H1 := by
  intro m hm hmod _ hg
  unfold OMA.S_oeis_a288477.Good OMA.S_oeis_a288477.Composite at hg
  obtain ⟨_, hall⟩ := hg
  interval_cases m
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 2 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 2 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 2 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 3 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 4 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 3 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 2 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 3 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 2 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 2 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 3 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 2 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 3 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 2 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 3 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 2 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 2 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 3 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 2 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 2 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 3 (by norm_num)).2.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 1 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 4 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
  · omega
  · exact ((hall 3 (by norm_num)).1.2 (by norm_num))
  · omega
  · omega
