import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R2_H1_R1_H2_R1

-- Step HardyLittlewood.second_hardy_littlewood_conjecture.R1.H2.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction HardyLittlewood.second_hardy_littlewood_conjecture.R1.H2.R2.H1.R1.H2.R1
-- Credit: @seionwon

open scoped Nat.Prime

private lemma exp_one_tenth : (6631 : ℝ) / 6000 ≤ Real.exp (1 / 10) := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 10 by norm_num) 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma log_le_div_ten {n k : ℕ} (hn : 0 < n) (hle : n * 6000 ^ k ≤ 6631 ^ k) :
    Real.log (n : ℝ) ≤ (k : ℝ) / 10 := by
  have h1 : (n : ℝ) * (6000 : ℝ) ^ k ≤ (6631 : ℝ) ^ k := by exact_mod_cast hle
  have h6000 : (0 : ℝ) < (6000 : ℝ) ^ k := by positivity
  have h2 : (n : ℝ) ≤ ((6631 : ℝ) / 6000) ^ k := by
    rw [div_pow, le_div_iff₀ h6000]
    exact h1
  have h3 : ((6631 : ℝ) / 6000) ^ k ≤ Real.exp ((k : ℝ) / 10) := by
    calc ((6631 : ℝ) / 6000) ^ k ≤ (Real.exp (1 / 10)) ^ k :=
          pow_le_pow_left₀ (by norm_num) exp_one_tenth k
      _ = Real.exp ((k : ℝ) * (1 / 10)) := (Real.exp_nat_mul (1 / 10) k).symm
      _ = Real.exp ((k : ℝ) / 10) := by ring_nf
  have h4 : (n : ℝ) ≤ Real.exp ((k : ℝ) / 10) := h2.trans h3
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc Real.log (n : ℝ) ≤ Real.log (Real.exp ((k : ℝ) / 10)) := Real.log_le_log hnR h4
    _ = (k : ℝ) / 10 := Real.log_exp _

private lemma pi_bound_of_log_le {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (hlog : Real.log (n : ℝ) ≤ (k : ℝ) / 10) (hnat : π n * k ^ 2 ≤ 10 * n * (k + 13)) :
    (π n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) * (1 + 13 / (10 * Real.log (n : ℝ))) := by
  have hLpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hUpos : 0 < (k : ℝ) / 10 := by positivity
  have hnR : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hmono : (n : ℝ) / ((k : ℝ) / 10) * (1 + 13 / (10 * ((k : ℝ) / 10))) ≤
      (n : ℝ) / Real.log (n : ℝ) * (1 + 13 / (10 * Real.log (n : ℝ))) := by
    have hdiv1 : (n : ℝ) / ((k : ℝ) / 10) ≤ (n : ℝ) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_left hnR hLpos hlog
    have hdiv2 : 13 / (10 * ((k : ℝ) / 10)) ≤ 13 / (10 * Real.log (n : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    exact mul_le_mul hdiv1 (by linarith) (by positivity) (by positivity)
  have hnatR : (π n : ℝ) * (k : ℝ) ^ 2 ≤ 10 * (n : ℝ) * ((k : ℝ) + 13) := by exact_mod_cast hnat
  have hstep : (π n : ℝ) ≤ (n : ℝ) / ((k : ℝ) / 10) * (1 + 13 / (10 * ((k : ℝ) / 10))) := by
    have hsimp : (n : ℝ) / ((k : ℝ) / 10) * (1 + 13 / (10 * ((k : ℝ) / 10))) =
        (10 * (n : ℝ) * ((k : ℝ) + 13)) / (k : ℝ) ^ 2 := by
      field_simp
    rw [hsimp, le_div_iff₀ (by positivity)]
    exact hnatR
  exact hstep.trans hmono

private def kOf (n : ℕ) : ℕ :=
  if n ≤ 364 then 59
  else if n ≤ 403 then 60
  else if n ≤ 445 then 61
  else if n ≤ 492 then 62
  else if n ≤ 544 then 63
  else if n ≤ 601 then 64
  else 65

private lemma kOf_bound (n : ℕ) (hhi : n ≤ 647) : n * 6000 ^ kOf n ≤ 6631 ^ kOf n := by
  have h59 : 364 * 6000 ^ 59 ≤ 6631 ^ 59 := by decide +kernel
  have h60 : 403 * 6000 ^ 60 ≤ 6631 ^ 60 := by decide +kernel
  have h61 : 445 * 6000 ^ 61 ≤ 6631 ^ 61 := by decide +kernel
  have h62 : 492 * 6000 ^ 62 ≤ 6631 ^ 62 := by decide +kernel
  have h63 : 544 * 6000 ^ 63 ≤ 6631 ^ 63 := by decide +kernel
  have h64 : 601 * 6000 ^ 64 ≤ 6631 ^ 64 := by decide +kernel
  have h65 : 647 * 6000 ^ 65 ≤ 6631 ^ 65 := by decide +kernel
  unfold kOf
  split_ifs with c1 c2 c3 c4 c5 c6
  · exact (Nat.mul_le_mul_right _ c1).trans h59
  · exact (Nat.mul_le_mul_right _ c2).trans h60
  · exact (Nat.mul_le_mul_right _ c3).trans h61
  · exact (Nat.mul_le_mul_right _ c4).trans h62
  · exact (Nat.mul_le_mul_right _ c5).trans h63
  · exact (Nat.mul_le_mul_right _ c6).trans h64
  · exact (Nat.mul_le_mul_right _ hhi).trans h65

private def checkPi : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len + 1, n, acc =>
    let acc' := acc + if decide (Nat.Prime n) then 1 else 0
    let ok :=
      if Nat.ble 347 n then
        let k := kOf n
        Nat.ble (acc' * (k * k)) (10 * n * (k + 13))
      else true
    match ok with
    | false => false
    | true => checkPi len (n + 1) acc'

private lemma checkPi_sound :
    ∀ len n, checkPi len n (Nat.count Nat.Prime n) = true →
      ∀ m, n ≤ m → m < n + len → 347 ≤ m →
        π m * (kOf m) ^ 2 ≤ 10 * m * (kOf m + 13)
  | 0, _, _, _, hm1, hm2, _ => by omega
  | len + 1, n, h, m, hm1, hm2, h347 => by
    unfold checkPi at h
    have hsucc : Nat.count Nat.Prime (n + 1) =
        Nat.count Nat.Prime n + if decide (Nat.Prime n) then 1 else 0 := by
      rw [Nat.count_succ]; split_ifs <;> simp_all
    dsimp only at h
    rcases Bool.eq_false_or_eq_true
        (if Nat.ble 347 n = true then
          Nat.ble ((Nat.count Nat.Prime n + if decide (Nat.Prime n) = true then 1 else 0) *
            (kOf n * kOf n)) (10 * n * (kOf n + 13))
        else true) with hok | hok
    · rw [hok] at h
      dsimp only at h
      rcases Nat.eq_or_lt_of_le hm1 with rfl | hlt
      · have hb : Nat.ble 347 n = true := Nat.ble_eq.mpr h347
        rw [if_pos hb] at hok
        have hle := Nat.le_of_ble_eq_true hok
        rw [← hsucc] at hle
        simpa [sq, Nat.primeCounting, Nat.primeCounting'] using hle
      · rw [← hsucc] at h
        exact checkPi_sound len (n + 1) h m (by omega) (by omega) h347
    · rw [hok] at h; contradiction

private lemma checkPi_648 : checkPi 648 0 0 = true := by decide +kernel

theorem OMA.solution : OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro n hlo hhi
  have hkpos : 0 < kOf n := by unfold kOf; split_ifs <;> omega
  have hlog : Real.log (n : ℝ) ≤ (kOf n : ℝ) / 10 :=
    log_le_div_ten (by omega) (kOf_bound n hhi)
  have h0 : Nat.count Nat.Prime 0 = 0 := by simp
  have hnat := checkPi_sound 648 0 (by simpa [h0] using checkPi_648) n (by omega) (by omega) hlo
  exact pi_bound_of_log_le (by omega) hkpos hlog hnat
