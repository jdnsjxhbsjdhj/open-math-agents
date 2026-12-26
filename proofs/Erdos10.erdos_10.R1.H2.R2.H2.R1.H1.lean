import OMAReductions.R_Erdos10_erdos_10_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos10_erdos_10_R1_H2_R2_H2_R1.H1 := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro e
    by_cases he : e ∈ S
    · obtain ⟨T, hcard, hsum⟩ := ih (S.erase e) (Finset.erase_ssubset he) (e + 1)
      refine ⟨T, hcard.trans (Nat.add_le_add_right (Finset.card_le_card
        (Finset.erase_subset e S)) 1), ?_⟩
      have h := Finset.sum_erase_add _ (fun i : ℕ => (2 : ℕ) ^ i) he
      rw [hsum, pow_succ]
      omega
    · refine ⟨insert e S, ?_, ?_⟩
      · exact (Finset.card_insert_of_notMem he).le
      · rw [Finset.sum_insert he, add_comm]
