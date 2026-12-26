import OMAReductions.R_Erdos396_erdos_396_R35_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R35_H2_R1.H1 := by
  intro k n hn hm p hp hpk
  let B := 2 * k + 3
  let E := 4 * (k + 2) ^ 2
  have budget : 2 * ((k + 1) * B) + B ≤ E := by
    dsimp [B, E]
    nlinarith
  have hd (i : ℕ) (hi : i ≤ E) : p ^ i ∣ n + k + 2 :=
    dvd_trans (pow_dvd_pow p hi)
      (dvd_trans (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpk) E) hm)
  have large (i : ℕ) (hi : B ≤ i) : B < p ^ i :=
    lt_of_le_of_lt hi ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.two_le i))
  have avoid (x : ℕ) (hx : x < n + k + 2) (hs : n + k + 2 - x ≤ B) :
      ¬ p ^ B ∣ x := by
    intro h
    exact (large B le_rfl).not_ge
      ((Nat.le_of_dvd (by omega) (Nat.dvd_sub (hd B (by omega)) h)).trans hs)
  have bound (j : ℕ) (hj : j ≤ k + 1) :
      (n.descFactorial j).factorization p ≤ j * B := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hjn : n - j ≠ 0 := by omega
      have hval : (n - j).factorization p < B := by
        apply lt_of_not_ge
        intro h
        exact avoid (n - j) (by omega) (by unfold B; omega)
          ((hp.pow_dvd_iff_le_factorization hjn).mpr h)
      rw [Nat.descFactorial_succ, Nat.factorization_mul hjn
        (Nat.descFactorial_pos.mpr (by omega)).ne', Finsupp.add_apply, Nat.succ_mul]
      have := ih (by omega)
      omega
  refine le_trans (Nat.mul_le_mul_left 2 (bound (k + 1) le_rfl)) ?_
  apply le_trans (b := (Finset.Ico B (E + 1)).card)
  · rw [Nat.card_Ico]
    omega
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hi
  have hdiv := hd i (by omega)
  have hbig := large i hlo
  have hrem : (2 * n - (n + k + 1)) % p ^ i ≠ 0 := by
    intro hz
    exact avoid (2 * n - (n + k + 1)) (by omega) (by unfold B; omega)
      (dvd_trans (pow_dvd_pow p hlo) (Nat.dvd_iff_mod_eq_zero.mpr hz))
  have hpos := Nat.pos_of_ne_zero hrem
  have hn' : n + k + 2 ≤ 2 * n := by
    by_contra! h
    exact hrem (by rw [Nat.sub_eq_zero_of_le (by omega), Nat.zero_mod])
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by unfold B at hlo; omega,
    Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt
      ((Nat.le_of_dvd (by omega) hdiv).trans hn'))⟩, ?_⟩
  have hz := Nat.dvd_iff_mod_eq_zero.mp hdiv
  rw [show n + k + 2 = (n + k + 1) + 1 by omega, Nat.add_mod,
    Nat.mod_eq_of_lt (show 1 < p ^ i by unfold B at hbig; omega)] at hz
  by_contra! h
  rw [Nat.mod_eq_of_lt (by omega : (n + k + 1) % p ^ i + 1 < p ^ i)] at hz
  exact Nat.succ_ne_zero _ hz
