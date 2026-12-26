import OMAReductions.R_Erdos396_erdos_396_R48_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R48_H2_R1.H1 := by
  intro k B n p _ hn hm hp hB
  letI : Fact p.Prime := ⟨hp⟩
  have hd (i : ℕ) (hi : i ≤ k + 1) : p ^ i ∣ n + 1 :=
    (pow_dvd_pow p hi).trans ((pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hB) _).trans hm)
  have block (j : ℕ) (hj : j ≤ k + 1) :
      padicValNat p (n.descFactorial j) ≤ padicValNat p j.factorial := by
    induction j with
    | zero => simp
    | succ j ih =>
      have ha : n - j ≠ 0 := by omega
      have hb : n.descFactorial j ≠ 0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
      rw [Nat.descFactorial_succ, Nat.factorial_succ, padicValNat.mul ha hb,
        padicValNat.mul (Nat.succ_ne_zero j) (Nat.factorial_ne_zero j)]
      refine Nat.add_le_add ?_ (ih (by omega))
      by_contra! h
      have hv : padicValNat p (j + 1) < j + 1 := by
        by_contra! he
        exact (Nat.lt_pow_self hp.one_lt : j + 1 < p ^ (j + 1)).not_ge
          (Nat.le_of_dvd (by omega) ((padicValNat_dvd_iff_le (by omega : j + 1 ≠ 0)).mpr he))
      have hs := hd (padicValNat p (j + 1) + 1) (by omega)
      rw [show n + 1 = (j + 1) + (n - j) by omega] at hs
      exact pow_succ_padicValNat_not_dvd (p := p) (Nat.succ_ne_zero j)
        ((Nat.dvd_add_iff_left ((padicValNat_dvd_iff_le ha).mpr h)).mpr hs)
  refine (block _ le_rfl).trans ((padicValNat_factorial_le p _).trans ?_)
  suffices h : Finset.Ico 1 (k + 2) ⊆
      (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
        (fun i : ℕ => p ^ i ≤ n % p ^ i + n % p ^ i) by
    simpa using Finset.card_le_card h
  intro i hi
  obtain ⟨hil, hiu⟩ := Finset.mem_Ico.mp hi
  have d := hd i (by omega)
  have hl := Nat.le_of_dvd (Nat.succ_pos n) d
  have ht : 1 < p ^ i := one_lt_pow₀ hp.one_lt (by omega)
  have hr : p ^ i ∣ n % p ^ i + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]
    exact Nat.mod_eq_zero_of_dvd d
  have := Nat.le_of_dvd (Nat.succ_pos _) hr
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
    ⟨hil, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt (by omega))⟩, by omega⟩
