import OMAReductions.R_oeis_a053033_R1_H1_R1

open OMA.S_oeis_a053033

theorem OMA.solution : OMA.R_oeis_a053033_R1_H1_R1.H1 := by
  intro m hm3 hndvd
  unfold r
  have hsub : ((Finset.Icc 1 m).filter (fun p => p.Prime ∧ (2 * m - p).Prime)) ⊆
      insert 3 ((Finset.Icc 1 m).filter (fun p => p.Prime ∧ p % 3 = m % 3)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hp1, hpm⟩, hpp, hqp⟩
    by_cases hp3 : p = 3
    · exact Finset.mem_insert.mpr (Or.inl hp3)
    · apply Finset.mem_insert.mpr; right
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hp1, hpm⟩, hpp, ?_⟩
      have hp_mod : p % 3 ≠ 0 := by
        intro h0
        rcases hpp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h
        · norm_num at h
        · exact hp3 h.symm
      have hq_mod : (2 * m - p) % 3 ≠ 0 := by
        intro h0
        rcases hqp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
      have hm_mod : m % 3 ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
      by_contra hne
      have hp_eq_2m : p % 3 = (2 * m) % 3 := by
        rcases (by omega : m % 3 = 1 ∨ m % 3 = 2) with hm1 | hm2
        · rw [two_mul, Nat.add_mod, hm1]; omega
        · rw [two_mul, Nat.add_mod, hm2]; omega
      have hadd : (2 * m - p) + p = 2 * m := by omega
      have hdiv_eq : (2 * m - p) + p ≡ 0 + p [MOD 3] := by
        show ((2 * m - p) + p) % 3 = (0 + p) % 3
        rw [hadd, zero_add, hp_eq_2m]
      have hzero : (2 * m - p) % 3 = 0 := Nat.ModEq.add_right_cancel' p hdiv_eq
      exact hq_mod hzero
  calc ((Finset.Icc 1 m).filter (fun p => p.Prime ∧ (2 * m - p).Prime)).card
      ≤ (insert 3 ((Finset.Icc 1 m).filter (fun p => p.Prime ∧ p % 3 = m % 3))).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.Icc 1 m).filter (fun p => p.Prime ∧ p % 3 = m % 3)).card + 1 :=
        Finset.card_insert_le _ _
    _ = 1 + ((Finset.Icc 1 m).filter (fun p => p.Prime ∧ p % 3 = m % 3)).card :=
        Nat.add_comm _ _
