import OMAReductions.R_oeis_a074777_R1_H1_R2_H1_R1

open ArithmeticFunction Finset

-- Credit: @sdphadke
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_oeis_a074777_R1_H1_R2_H1_R1.H1 := by
  intro n hn1 hn2 h
  have hcheck : ∀ n ∈ Finset.Icc 1 300,
      2 * sigma 1 (Nat.totient n) = n → n = 2 ∨ n = 6 ∨ n = 30 := by decide
  have hn : n = 2 ∨ n = 6 ∨ n = 30 :=
    hcheck n (Finset.mem_Icc.mpr ⟨hn1, hn2⟩) h
  intro p hp q hq hne
  have hple : p ≤ 30 := by
    have hpdvd : p ∣ n := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2).2.1
    have := Nat.le_of_dvd (by omega) hpdvd
    omega
  have hqle : q ≤ 30 := by
    have hqdvd : q ∣ n := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2).2.1
    have := Nat.le_of_dvd (by omega) hqdvd
    omega
  have hpprime : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2).1
  have hqprime : q.Prime := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2).1
  have hpne : p ≠ 2 := (Finset.mem_erase.mp hp).1
  have hqne : q ≠ 2 := (Finset.mem_erase.mp hq).1
  have hpdvd : p ∣ n := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2).2.1
  have hqdvd : q ∣ n := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hq).2).2.1
  have hpge : 2 ≤ p := hpprime.two_le
  have hqge : 2 ≤ q := hqprime.two_le
  have h3 : ordCompl[2] (3 - 1) = 1 := by
    have h31 : (3 - 1 : ℕ) = 2 ^ 1 := rfl
    rw [h31]
    exact Nat.ordCompl_self_pow Nat.prime_two
  have h5 : ordCompl[2] (5 - 1) = 1 := by
    have h51 : (5 - 1 : ℕ) = 2 ^ 2 := rfl
    rw [h51]
    exact Nat.ordCompl_self_pow Nat.prime_two
  rcases hn with rfl | rfl | rfl <;>
    interval_cases p <;> interval_cases q <;>
    solve
      | norm_num at hpprime
      | norm_num at hqprime
      | norm_num at hpdvd
      | norm_num at hqdvd
      | norm_num at hpne
      | norm_num at hqne
      | simp [h3, h5] at hne
