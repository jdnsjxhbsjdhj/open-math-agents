import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1

-- Step Erdos402.erdos_402.R2.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos402.erdos_402.R2.H2.R1.H3.R1
-- Credit: @derek1403
-- With g = gcd a b, p divides a + b = g * (a/g + b/g) and p does not divide g, so p divides
-- a/g + b/g, which lies strictly between 0 and 2p.

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1.H1
  intro p a b hp ha hb hpa ha' hb' h
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha
  have hA : a.gcd b * (a / a.gcd b) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hB : a.gcd b * (b / a.gcd b) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hsum : p ∣ a + b := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h]
    ring
  have hpg : ¬ p ∣ a.gcd b := fun hd => hpa (hd.trans (Nat.gcd_dvd_left a b))
  have hab : a + b = a.gcd b * (a / a.gcd b + b / a.gcd b) := by
    rw [mul_add, hA, hB]
  rw [hab] at hsum
  have hdiv : p ∣ a / a.gcd b + b / a.gcd b := (hp.dvd_mul.mp hsum).resolve_left hpg
  have hapos : 0 < a / a.gcd b := by
    rcases Nat.eq_zero_or_pos (a / a.gcd b) with h0 | h0
    · rw [h0, mul_zero] at hA; omega
    · exact h0
  generalize a / a.gcd b = x at hdiv hapos ha'
  generalize b / a.gcd b = y at hdiv hb'
  obtain ⟨k, hk⟩ := hdiv
  rcases k with _ | _ | k
  · omega
  · omega
  · have : p * (k + 1 + 1) = p * k + 2 * p := by ring
    omega
