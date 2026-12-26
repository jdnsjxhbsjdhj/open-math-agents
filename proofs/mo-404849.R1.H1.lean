import OMAReductions.R_mo_404849_R1

-- Credit: @jeonbik

/-! Credit: @bigdegenenergy for the prime-power reduction. -/

open ArithmeticFunction

private lemma sigma_power_lt {p b : ℕ} (hp : p.Prime) (hb : b + 1 ≤ p)
    (a : ℕ) : b * sigma 1 (p ^ a) < (b + 1) * p ^ a := by
  rw [sigma_one_apply_prime_pow hp]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, Nat.mul_add]
    have h : (b + 1) * p ^ a ≤ p ^ (a + 1) := by
      rw [pow_succ, mul_comm (p ^ a) p]
      exact Nat.mul_le_mul_right _ hb
    calc
      b * (∑ i ∈ Finset.range (a + 1), p ^ i) + b * p ^ (a + 1)
          < (b + 1) * p ^ a + b * p ^ (a + 1) := Nat.add_lt_add_right ih _
      _ ≤ p ^ (a + 1) + b * p ^ (a + 1) := Nat.add_le_add_right h _
      _ = (b + 1) * p ^ (a + 1) := by ring

theorem OMA.solution : OMA.R_mo_404849_R1.H1 := by
  intro q k n hq hqmod _ hn hc ho hpp hperf
  have hN : 0 < q ^ k * n ^ 2 := Nat.mul_pos (pow_pos hq.pos _) (pow_pos hn _)
  have hs : sigma 1 (q ^ k) * sigma 1 (n ^ 2) = 2 * (q ^ k * n ^ 2) := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime ((hc.pow_left k).pow_right 2),
      sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hN).mp hperf
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    omega
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
  have hp3 : 3 ≤ p := by
    have hodd : Odd ((p ^ a) ^ 2) := Nat.Odd.of_mul_right ho
    have hpa := (Nat.odd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp hodd
    have hpm := Nat.odd_iff.mp ((Nat.odd_pow_iff (Nat.ne_of_gt ha)).mp hpa)
    have := hp.two_le
    omega
  have hqbound : 4 * sigma 1 (q ^ k) < 5 * q ^ k := sigma_power_lt hq hq5 k
  have hpbound : 2 * sigma 1 ((p ^ a) ^ 2) < 3 * (p ^ a) ^ 2 := by
    rw [← pow_mul]
    exact sigma_power_lt hp hp3 _
  have hp_pos : 0 < 3 * (p ^ a) ^ 2 := Nat.mul_pos (by decide) (pow_pos hn _)
  have hlt : 8 * (sigma 1 (q ^ k) * sigma 1 ((p ^ a) ^ 2)) <
      15 * (q ^ k * (p ^ a) ^ 2) := calc
    _ = (4 * sigma 1 (q ^ k)) * (2 * sigma 1 ((p ^ a) ^ 2)) := by ring
    _ ≤ (4 * sigma 1 (q ^ k)) * (3 * (p ^ a) ^ 2) :=
      Nat.mul_le_mul_left _ hpbound.le
    _ < (5 * q ^ k) * (3 * (p ^ a) ^ 2) := Nat.mul_lt_mul_of_pos_right hqbound hp_pos
    _ = _ := by ring
  rw [hs] at hlt
  omega
