import OMAReductions.R_oeis_a263267_R1_H2_R1

-- Credit: @jeonbik

open OMA.S_oeis_a263267

/-- Each divisor is at most `r`, or its cofactor is at most `m / (r + 1)`. -/
theorem OMA.a263267_card_divisors_le (r m : ℕ) (hm : 0 < m) :
    (Nat.divisors m).card ≤ r + m / (r + 1) := by
  classical
  have hsplit : Nat.divisors m ⊆
      Finset.Icc 1 r ∪ (Finset.Icc 1 (m / (r + 1))).image (fun e => m / e) := by
    intro d hd
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rcases le_or_gt d r with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hd0, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m / d, Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        Nat.div_div_self hdm hm.ne'⟩)
      · exact Nat.div_pos (Nat.le_of_dvd hm hdm) hd0
      · exact Nat.div_le_div_left (by omega) (by omega)
  calc (Nat.divisors m).card
      ≤ (Finset.Icc 1 r ∪ (Finset.Icc 1 (m / (r + 1))).image (fun e => m / e)).card :=
        Finset.card_le_card hsplit
    _ ≤ (Finset.Icc 1 r).card + ((Finset.Icc 1 (m / (r + 1))).image (fun e => m / e)).card :=
        Finset.card_union_le _ _
    _ ≤ r + m / (r + 1) := by
        apply Nat.add_le_add
        · simp
        · exact Finset.card_image_le.trans (by simp)

/-- `m - d(m) ≥ r²` whenever `m ≥ (r + 1)²`. -/
theorem OMA.solution : OMA.R_oeis_a263267_R1_H2_R1.H1 := by
  intro r m hm
  have hsq : (r + 1) * (r + 1) ≤ m := by rw [← sq]; exact hm
  have hpos : 0 < m := lt_of_lt_of_le (by positivity) hsq
  have hc := OMA.a263267_card_divisors_le r m hpos
  have hq : r + 1 ≤ m / (r + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos r)).mpr hsq
  have hdm := Nat.div_add_mod m (r + 1)
  have hmul : r * (r + 1) ≤ r * (m / (r + 1)) := Nat.mul_le_mul_left r hq
  clear hm hsq
  unfold A049820
  generalize m / (r + 1) = q at *
  generalize m % (r + 1) = s at *
  have e1 : (r + 1) * q = r * q + q := by ring
  have e2 : r * (r + 1) = r ^ 2 + r := by ring
  rw [e1] at hdm
  rw [e2] at hmul
  generalize r * q = X at *
  generalize r ^ 2 = Y at *
  omega
