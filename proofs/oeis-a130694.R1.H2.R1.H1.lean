import OMAReductions.R_oeis_a130694_R1_H2_R1

-- A bounded search from the units digit. Stop at zero so that leading
-- zeros can never count as occurrences of the digit 0.
private def seen (d : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, n => n != 0 && (n % 10 == d || seen d fuel (n / 10))

private theorem seen_mem {d fuel n : ℕ} (h : seen d fuel n = true) : d ∈ Nat.digits 10 n := by
  induction fuel generalizing n with
  | zero => simp [seen] at h
  | succ fuel ih =>
    simp only [seen, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at h
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero h.1), List.mem_cons]
    exact h.2.imp Eq.symm ih

-- The digit 9 in 2^10903 needs all 105 positions.
private def complete (i : ℕ) : Bool :=
  (List.range 10).all fun d => seen d 105 (2^(10001+i))

set_option maxRecDepth 4096 in
private theorem checked : (List.range 1000).all complete = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a130694_R1_H2_R1.H1 := by
  intro k hlo hhi d hd
  obtain ⟨i,hi,rfl⟩ : ∃ i : ℕ, i < 1000 ∧ k = 10001+i := ⟨k-10001, by omega, by omega⟩
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  exact seen_mem (List.all_eq_true.mp h d (List.mem_range.mpr hd))
