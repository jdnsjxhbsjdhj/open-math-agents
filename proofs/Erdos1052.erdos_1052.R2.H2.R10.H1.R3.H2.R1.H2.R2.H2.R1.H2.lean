import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1_H2_R2_H2_R1

-- Credit: @jacobtop-tcg

/-!
Each selected prime contributes a factor 3 to `∏ (p+1)`. The right side
is `y * 1565001 * ∏ p` with `3 ∤ y`, `3 ∤ p`, and `1565001 = 3^4 * 139^2`,
so at most four factors 3 are available.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1_H2_R2_H2_R1.H2 := by
  intro P x y hP hy h
  have hA : 3 ^ (P.filter fun p => 3 ∣ p + 1).card ∣ ∏ p ∈ P, (p + 1) := by
    rw [← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun p hp => (Finset.mem_filter.mp hp).2).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  generalize (P.filter fun p => 3 ∣ p + 1).card = k at hA ⊢
  have hB : 3 ^ k ∣ 1565001 * (y * ∏ p ∈ P, p) := by
    have h1 : 3 ^ k ∣ x * ∏ p ∈ P, (p + 1) := Dvd.dvd.mul_left hA x
    rw [h] at h1
    have e : y * 1565001 * ∏ p ∈ P, p = 1565001 * (y * ∏ p ∈ P, p) := by ring
    rwa [e] at h1
  have hc : Nat.Coprime (3 ^ k) (y * ∏ p ∈ P, p) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hy
    · apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (hP p hp)
  have hD : 3 ^ k ∣ 3 ^ 4 * 19321 := by
    have h1 := hc.dvd_of_dvd_mul_right hB
    rwa [show (1565001 : ℕ) = 3 ^ 4 * 19321 by norm_num] at h1
  have hc2 : Nat.Coprime (3 ^ k) 19321 := Nat.Coprime.pow_left k (by norm_num)
  have hE : 3 ^ k ∣ 3 ^ 4 := hc2.dvd_of_dvd_mul_right hD
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 hE
