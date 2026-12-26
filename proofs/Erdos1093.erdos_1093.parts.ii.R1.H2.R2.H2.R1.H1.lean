import OMAReductions.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R2_H2_R1.H1 := by
  intro M k n a b c hM ha ha' hb hb' hc hc' hab hac hbc da db dc
  have bound (x y : ℕ) (hx : n - k < x) (hx' : x ≤ n)
      (hy : n - k < y) (hy' : y ≤ n) (hne : x ≠ y) : Nat.gcd x y ≤ k := by
    have dx := Nat.gcd_dvd_left x y
    have dy := Nat.gcd_dvd_right x y
    rcases lt_or_gt_of_ne hne with h | h
    · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub dy dx)).trans (by omega)
    · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub dx dy)).trans (by omega)
  have gab := bound a b ha ha' hb hb' hab
  have gac := bound a c ha ha' hc hc' hac
  have gbc := bound b c hb hb' hc hc' hbc
  let d := Nat.gcd (Nat.lcm a b) c
  have dC : d ∣ c := Nat.gcd_dvd_right _ _
  have dA : d ∣ a * Nat.gcd b c := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.lcm_dvd_mul a b))
      (dC.trans (dvd_mul_left _ _))
  have dG : d ∣ Nat.gcd a c * Nat.gcd b c := by
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd dA (dC.trans (dvd_mul_right _ _))
  have hd : d ≤ k * k :=
    (Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left c (by omega : 0 < a))
      (Nat.gcd_pos_of_pos_left c (by omega : 0 < b))) dG).trans (Nat.mul_le_mul gac gbc)
  have hl := Nat.le_of_dvd hM (Nat.lcm_dvd (Nat.lcm_dvd da db) dc)
  calc
    (n - k)^3 = (n - k) * (n - k) * (n - k) := by ring
    _ ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul ha.le hb.le) hc.le
    _ = Nat.lcm (Nat.lcm a b) c * d * Nat.gcd a b := by
      dsimp [d]
      rw [Nat.lcm_mul_gcd, Nat.mul_right_comm (Nat.lcm a b), Nat.lcm_mul_gcd]
    _ ≤ M * (k * k) * k := Nat.mul_le_mul (Nat.mul_le_mul hl hd) gab
    _ = M * k^3 := by ring
