import OMAReductions.R_mo_417511_R2_H2_R1_H1_R1

-- Step mo-417511.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction mo-417511.R2.H2.R1.H1.R1
-- H1 := ∀ n : ℕ, 2 ≤ n → n ≤ 302 → Odd n → ¬ n.Prime → (∃ p : ℕ, p.Prime ∧ n = p ^ 2) →     n ≤ 2 * n.totient → ¬ 105 ∣ n →     ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ n.totient ≤ m.totient
-- n = p^2 with p ∈ {3,5,7,11,13,17}; φ(p^2) = p(p-1), and a prime q with p^2 - p < q < p^2 works.

theorem OMA.solution : OMA.R_mo_417511_R2_H2_R1_H1_R1.H1 := by
  intro n _ h302 hodd _ hsq _ _
  obtain ⟨p, hp, rfl⟩ := hsq
  have htot : (p ^ 2).totient = p * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by norm_num)]
    ring
  rw [htot]
  have hp2 : 2 ≤ p := hp.two_le
  have hp17 : p ≤ 17 := by nlinarith
  have key : ∀ q : ℕ, q.Prime → p * (p - 1) + 1 ≤ q → q < p ^ 2 →
      ∃ m : ℕ, 1 ≤ m ∧ m < p ^ 2 ∧ p * (p - 1) ≤ m.totient := by
    intro q hq h1 h2
    refine ⟨q, hq.one_lt.le, h2, ?_⟩
    rw [Nat.totient_prime hq]
    omega
  interval_cases p
  all_goals try (revert hp; norm_num; done)
  · exact key 3 (by norm_num) (by norm_num) (by norm_num)
  · exact key 7 (by norm_num) (by norm_num) (by norm_num)
  · exact key 23 (by norm_num) (by norm_num) (by norm_num)
  · exact key 47 (by norm_num) (by norm_num) (by norm_num)
  · exact key 113 (by norm_num) (by norm_num) (by norm_num)
  · exact key 167 (by norm_num) (by norm_num) (by norm_num)
  · exact key 283 (by norm_num) (by norm_num) (by norm_num)
