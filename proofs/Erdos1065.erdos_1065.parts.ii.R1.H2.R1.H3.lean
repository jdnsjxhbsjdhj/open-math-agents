import OMAReductions.R_Erdos1065_erdos_1065_parts_ii_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1065_erdos_1065_parts_ii_R1_H2_R1.H3 := by
  intro x n _hx hn hrough
  by_cases hz : n = 0
  · simp [hz, Nat.primeFactorsList_zero]
  have lower (l : List ℕ) (h : ∀ p ∈ l, x < p) : (x + 1) ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (h a (by simp)) (ih fun p hp => h p (by simp [hp]))
  by_contra! hlen
  have hprod := lower n.primeFactorsList fun p hp =>
    hrough.trans_le (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
      (Nat.dvd_of_mem_primeFactorsList hp))
  rw [Nat.prod_primeFactorsList hz] at hprod
  exact (show x ^ 3 < (x + 1) ^ 3 by nlinarith).not_ge
    ((Nat.pow_le_pow_right (by omega : 0 < x + 1) hlen).trans (hprod.trans hn))
