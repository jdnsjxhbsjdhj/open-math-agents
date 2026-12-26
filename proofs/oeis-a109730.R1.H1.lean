import OMAReductions.R_oeis_a109730_R1

-- Proof of oeis-a109730.R1.H1: for every M in [12, 9999], the single twin admirable
-- pair (10444, 10446) works, with 10444 = 2^2 * 7 * 373 (sigma = 20944, d = 28)
-- and 10446 = 2 * 3 * 1741 (sigma = 20904, d = 6).
private lemma sum_proper_eq (n : ℕ) :
    ∑ e ∈ n.properDivisors, e = ArithmeticFunction.sigma 1 n - n := by
  have h : ∑ e ∈ n.divisors, e = ∑ e ∈ n.properDivisors, e + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hs : ∑ e ∈ n.divisors, e = ArithmeticFunction.sigma 1 n := by
    simp [ArithmeticFunction.sigma_apply]
  rw [hs] at h
  omega

private lemma witness_ok (k s d : ℕ) (hs : ArithmeticFunction.sigma 1 k = s)
    (hgt : k < s - k) (heq : (s - k) - k = 2 * d) (hd : d ∣ k) (hlt : d < k) :
    k < ∑ e ∈ k.properDivisors, e ∧
      Even ((∑ e ∈ k.properDivisors, e) - k) ∧
      ((∑ e ∈ k.properDivisors, e) - k) / 2 ∈ k.properDivisors := by
  have hp : ∑ e ∈ k.properDivisors, e = s - k := by
    rw [sum_proper_eq k, hs]
  rw [hp]
  refine ⟨hgt, ⟨d, by omega⟩, ?_⟩
  rw [show (s - k - k) / 2 = d by omega, Nat.mem_properDivisors]
  exact ⟨hd, hlt⟩

private lemma sigma_10444 : ArithmeticFunction.sigma 1 10444 = 20944 := by
  have h1 : (10444 : ℕ) = 2 ^ 2 * (7 * 373) := by norm_num
  rw [h1, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
  rw [show (7 : ℕ) = 7 ^ 1 by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
  rw [show (373 : ℕ) = 373 ^ 1 by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_10446 : ArithmeticFunction.sigma 1 10446 = 20904 := by
  have h1 : (10446 : ℕ) = 2 * (3 * 1741) := by norm_num
  rw [h1, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by norm_num)]
  rw [show (2 : ℕ) = 2 ^ 1 by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
  rw [show (3 : ℕ) = 3 ^ 1 by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
  rw [show (1741 : ℕ) = 1741 ^ 1 by norm_num, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num)]
  norm_num [Finset.sum_range_succ]

theorem OMA.solution : OMA.R_oeis_a109730_R1.H1 := by
  intro M _ hM
  have key : ∀ a : ℕ, a = 10444 →
      ∃ k : ℕ, M < k ∧
        (k < ∑ e ∈ k.properDivisors, e ∧
          Even ((∑ e ∈ k.properDivisors, e) - k) ∧
          ((∑ e ∈ k.properDivisors, e) - k) / 2 ∈ k.properDivisors) ∧
        (k + 2 < ∑ e ∈ (k + 2).properDivisors, e ∧
          Even ((∑ e ∈ (k + 2).properDivisors, e) - (k + 2)) ∧
          ((∑ e ∈ (k + 2).properDivisors, e) - (k + 2)) / 2 ∈ (k + 2).properDivisors) := by
    intro a ha
    subst ha
    refine ⟨10444, by omega, ?_, ?_⟩
    · exact witness_ok 10444 20944 28 sigma_10444 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact witness_ok (10444 + 2) 20904 6 (by rw [show (10444 : ℕ) + 2 = 10446 by norm_num]; exact sigma_10446) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact key 10444 rfl
