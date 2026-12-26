import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R4.H3.R2.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R4.H3.R2.H1.R1.H2.R1.H2.R1
-- Credit: @derek1403
-- Since e_p = d * k with k odd, 1 + p^d divides 1 + p^(e_p), which divides
-- prod (1 + r^e) = 2n (prod_eq_two_mul of reduction Erdos1052.erdos_1052.R1). Writing
-- 2n = (1 + p^d) * c, the q-adic valuation of n is at most that of 2n, which splits.

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H2_R1_H2_R1.H1
  intro n hn _ p hp d ⟨k, hk, hek⟩ q _
  have hpos : 0 < n := hn.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have h1 : 1 + p ^ d ∣ 1 + p ^ n.factorization p := by
    have := Odd.nat_add_dvd_pow_add_pow (p ^ d) 1 hk
    rw [one_pow, ← pow_mul] at this
    rw [hek, add_comm 1, add_comm 1]
    exact this
  have h2 : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← hbal]; exact Finset.dvd_prod_of_mem _ hp
  obtain ⟨c, hc⟩ := h1.trans h2
  have hd0 : 0 < 1 + p ^ d := by omega
  have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; omega
  have hq : (2 * n) / (1 + p ^ d) = c := by rw [hc, Nat.mul_div_cancel_left _ hd0]
  rw [hq]
  have hle : n.factorization q ≤ (2 * n).factorization q :=
    (Nat.factorization_le_iff_dvd hpos.ne' (by omega)).mpr (dvd_mul_left n 2) q
  rw [hc, Nat.factorization_mul hd0.ne' hc0, Finsupp.add_apply] at hle
  exact hle
