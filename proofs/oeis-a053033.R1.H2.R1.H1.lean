import OMAReductions.R_oeis_a053033_R1_H2_R1

open OMA.S_oeis_a053033

theorem OMA.solution : OMA.R_oeis_a053033_R1_H2_R1.H1 := by
  intro p m hp hp5 hpm hndvd
  unfold r
  have hsub : ((Finset.Icc 1 m).filter (fun q => q.Prime ∧ (2 * m - q).Prime)) ⊆
      insert p ((Finset.Icc 1 m).filter
        (fun q => q.Prime ∧ q % p ≠ 0 ∧ q % p ≠ (2 * m) % p)) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨hq1, hqm⟩, hqp, h2mp⟩
    by_cases hqp_eq : q = p
    · exact Finset.mem_insert.mpr (Or.inl hqp_eq)
    · apply Finset.mem_insert.mpr; right
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hq1, hqm⟩, hqp, ?_, ?_⟩
      · intro h0
        rcases hqp.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero h0) with h | h
        · omega
        · exact hqp_eq h.symm
      · intro hmod
        have hdvd_diff : p ∣ (2 * m - q) := by
          have hadd : (2 * m - q) + q = 2 * m := by omega
          have hdiv_eq : (2 * m - q) + q ≡ 0 + q [MOD p] := by
            show ((2 * m - q) + q) % p = (0 + q) % p
            rw [hadd, zero_add, hmod]
          have hzero : 2 * m - q ≡ 0 [MOD p] := Nat.ModEq.add_right_cancel' q hdiv_eq
          exact Nat.dvd_of_mod_eq_zero hzero
        rcases h2mp.eq_one_or_self_of_dvd p hdvd_diff with h | h <;> omega
  calc ((Finset.Icc 1 m).filter (fun q => q.Prime ∧ (2 * m - q).Prime)).card
      ≤ (insert p ((Finset.Icc 1 m).filter
          (fun q => q.Prime ∧ q % p ≠ 0 ∧ q % p ≠ (2 * m) % p))).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.Icc 1 m).filter
          (fun q => q.Prime ∧ q % p ≠ 0 ∧ q % p ≠ (2 * m) % p)).card + 1 :=
        Finset.card_insert_le _ _
    _ = 1 + ((Finset.Icc 1 m).filter
          (fun q => q.Prime ∧ q % p ≠ 0 ∧ q % p ≠ (2 * m) % p)).card :=
        Nat.add_comm _ _
