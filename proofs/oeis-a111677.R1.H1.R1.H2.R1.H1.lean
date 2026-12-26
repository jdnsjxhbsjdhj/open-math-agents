import OMAReductions.R_oeis_a111677_R1_H1_R1_H2_R1

private def trial (p : ℕ) : Bool :=
  decide (110 < p ∧ p < 110^2) && (List.range' 2 109).all fun d => p % d != 0

private theorem trial_sound {p : ℕ} (h : trial p = true) : p.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hu⟩, ht⟩ := h
  by_contra hnp
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have hmin := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  have hmax : p.minFac < 110 := by nlinarith
  have hd := List.all_eq_true.mp ht p.minFac (by rw [List.mem_range'_1]; omega)
  exact (bne_iff_ne.mp hd) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

-- Use m itself as the first prime and prepend a small prefix for the second.
private def check (m : ℕ) : Bool :=
  if (m % 10 = 1 ∨ m % 10 = 9) ∧ m.Prime then
    let q := 10 ^ (Nat.digits 10 m).length
    (List.range' 1 11).any fun k =>
      let p := k*q + m
      trial p && decide (m % q = m ∧ p % q = m ∧ m < p ∧ p < m*q)
  else true

set_option maxRecDepth 20000 in
private theorem checked : (List.range' 3 301).all check = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a111677_R1_H1_R1_H2_R1.H1 := by
  intro m hlo hhi hmod hp
  have h := List.all_eq_true.mp checked m (by rw [List.mem_range'_1]; omega)
  rw [check, if_pos ⟨hmod, hp⟩] at h
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
  obtain ⟨ht, hb⟩ := Bool.and_eq_true_iff.mp hk
  exact ⟨m, k * 10 ^ (Nat.digits 10 m).length + m, hp, trial_sound ht, of_decide_eq_true hb⟩
