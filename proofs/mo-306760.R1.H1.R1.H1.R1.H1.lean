import OMAReductions.R_mo_306760_R1_H1_R1_H1_R1

-- Step mo-306760.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction mo-306760.R1.H1.R1.H1.R1
-- H1 := ∀ n : ℕ, 0 < n → n ≤ 300 → Odd n → IsSquare n → 3 ∈ n.primeFactors →     5 ≤ n.primeFactors.card → nonunitaryDivisorSum n ≠ n
-- Vacuous: n = m * m has the prime factors of m, so 2 ^ 5 ≤ m and n ≥ 1024 > 300.

theorem OMA.solution : OMA.R_mo_306760_R1_H1_R1_H1_R1.H1 := by
  intro n h0 h300 _ hsq _ hcard
  exfalso
  obtain ⟨m, rfl⟩ := hsq
  have hm : m ≠ 0 := by
    rintro rfl
    omega
  rw [Nat.primeFactors_mul hm hm, Finset.union_self] at hcard
  have hprod : 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hdvd : ∏ p ∈ m.primeFactors, p ≤ m :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)
  have h5 : 2 ^ 5 ≤ 2 ^ m.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hcard
  have h32 : 32 ≤ m := by omega
  have := Nat.mul_self_le_mul_self h32
  omega
