import OMAReductions.R_oeis_a265687_R1

-- Step oeis-a265687.R1.H1: hypothesis H1 of reduction oeis-a265687.R1
-- Credit: @Stewasev
-- H1 := {k : ℕ | OMA.S_oeis_a265687.P k ∧ k % 4 = 1}.Finite

private lemma L : ∀ j n, OMA.S_oeis_a265687.T^[j] n = 1 → n ≤ 2 ^ j
  | 0, _, h => h.le
  | j + 1, _, h => by
    have := L j _ h
    rw [OMA.S_oeis_a265687.T] at this
    split at this <;> omega

theorem OMA.solution : OMA.R_oeis_a265687_R1.H1 :=
  (Set.finite_Iio (2 ^ 12)).subset fun k ⟨⟨a, b, c⟩, d⟩ =>
    (L (OMA.S_oeis_a265687.steps k) _ (Nat.sInf_mem b)).trans_lt
      (Nat.pow_lt_pow_right (by omega) (by
        by_contra
        have := c 3 (by omega) (by omega)
        push_cast at *
        nlinarith [show 4 * OMA.S_oeis_a265687.T^[3] k = 3 * k + 1 by
          simp [OMA.S_oeis_a265687.T]; split_ifs <;> omega]))
