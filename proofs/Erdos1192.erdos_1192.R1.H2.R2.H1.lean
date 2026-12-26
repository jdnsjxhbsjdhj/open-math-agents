import OMAReductions.R_Erdos1192_erdos_1192_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1192_erdos_1192_R1_H2_R2.H1 := by
  intro A B r n agree
  unfold Erdos1192.f_r
  apply congrArg Set.ncard
  ext v
  simp only [Set.mem_setOf_eq]
  have bound (hs : ∑ i, v i = n) (i : Fin r) : v i ≤ n := by
    rw [← hs]
    exact Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  constructor
  · rintro ⟨ha, hs⟩
    exact ⟨fun i => (agree _ (bound hs i)).mp (ha i), hs⟩
  · rintro ⟨hb, hs⟩
    exact ⟨fun i => (agree _ (bound hs i)).mpr (hb i), hs⟩
