import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R2_H2_R1_H1_R1

-- Step OeisA215926.conjecture_1.R1.H1.R2.H2.R1.H1.R1.H1: no b in (1, 300] (odd, multiple of 3, not a prime power) has
-- 1 + σ(b^2) = 2 b^2; σ(b^2) is computed by multiplicativity in one lemma per case.

private theorem s15 : ArithmeticFunction.sigma 1 (15 ^ 2) = 403 := by
  rw [show (15 : ℕ) ^ 2 = 3 ^ 2 * 5 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (5 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s21 : ArithmeticFunction.sigma 1 (21 ^ 2) = 741 := by
  rw [show (21 : ℕ) ^ 2 = 3 ^ 2 * 7 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (7 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s33 : ArithmeticFunction.sigma 1 (33 ^ 2) = 1729 := by
  rw [show (33 : ℕ) ^ 2 = 3 ^ 2 * 11 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (11 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s39 : ArithmeticFunction.sigma 1 (39 ^ 2) = 2379 := by
  rw [show (39 : ℕ) ^ 2 = 3 ^ 2 * 13 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (13 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s45 : ArithmeticFunction.sigma 1 (45 ^ 2) = 3751 := by
  rw [show (45 : ℕ) ^ 2 = 3 ^ 4 * 5 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 4) (5 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s51 : ArithmeticFunction.sigma 1 (51 ^ 2) = 3991 := by
  rw [show (51 : ℕ) ^ 2 = 3 ^ 2 * 17 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (17 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s57 : ArithmeticFunction.sigma 1 (57 ^ 2) = 4953 := by
  rw [show (57 : ℕ) ^ 2 = 3 ^ 2 * 19 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (19 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 19 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s63 : ArithmeticFunction.sigma 1 (63 ^ 2) = 6897 := by
  rw [show (63 : ℕ) ^ 2 = 3 ^ 4 * 7 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 4) (7 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s69 : ArithmeticFunction.sigma 1 (69 ^ 2) = 7189 := by
  rw [show (69 : ℕ) ^ 2 = 3 ^ 2 * 23 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (23 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 23 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s75 : ArithmeticFunction.sigma 1 (75 ^ 2) = 10153 := by
  rw [show (75 : ℕ) ^ 2 = 3 ^ 2 * 5 ^ 4 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (5 ^ 4) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s87 : ArithmeticFunction.sigma 1 (87 ^ 2) = 11323 := by
  rw [show (87 : ℕ) ^ 2 = 3 ^ 2 * 29 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (29 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 29 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s93 : ArithmeticFunction.sigma 1 (93 ^ 2) = 12909 := by
  rw [show (93 : ℕ) ^ 2 = 3 ^ 2 * 31 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (31 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 31 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s99 : ArithmeticFunction.sigma 1 (99 ^ 2) = 16093 := by
  rw [show (99 : ℕ) ^ 2 = 3 ^ 4 * 11 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 4) (11 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s105 : ArithmeticFunction.sigma 1 (105 ^ 2) = 22971 := by
  rw [show (105 : ℕ) ^ 2 = 3 ^ 2 * (5 ^ 2 * 7 ^ 2) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (5 ^ 2 * 7 ^ 2) by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (5 ^ 2) (7 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s111 : ArithmeticFunction.sigma 1 (111 ^ 2) = 18291 := by
  rw [show (111 : ℕ) ^ 2 = 3 ^ 2 * 37 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (37 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 37 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s117 : ArithmeticFunction.sigma 1 (117 ^ 2) = 22143 := by
  rw [show (117 : ℕ) ^ 2 = 3 ^ 4 * 13 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 4) (13 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s123 : ArithmeticFunction.sigma 1 (123 ^ 2) = 22399 := by
  rw [show (123 : ℕ) ^ 2 = 3 ^ 2 * 41 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (41 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 41 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s129 : ArithmeticFunction.sigma 1 (129 ^ 2) = 24609 := by
  rw [show (129 : ℕ) ^ 2 = 3 ^ 2 * 43 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (43 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 43 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s135 : ArithmeticFunction.sigma 1 (135 ^ 2) = 33883 := by
  rw [show (135 : ℕ) ^ 2 = 3 ^ 6 * 5 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 6) (5 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s141 : ArithmeticFunction.sigma 1 (141 ^ 2) = 29341 := by
  rw [show (141 : ℕ) ^ 2 = 3 ^ 2 * 47 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (47 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 47 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s147 : ArithmeticFunction.sigma 1 (147 ^ 2) = 36413 := by
  rw [show (147 : ℕ) ^ 2 = 3 ^ 2 * 7 ^ 4 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (7 ^ 4) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s153 : ArithmeticFunction.sigma 1 (153 ^ 2) = 37147 := by
  rw [show (153 : ℕ) ^ 2 = 3 ^ 4 * 17 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 4) (17 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s159 : ArithmeticFunction.sigma 1 (159 ^ 2) = 37219 := by
  rw [show (159 : ℕ) ^ 2 = 3 ^ 2 * 53 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (53 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 53 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s165 : ArithmeticFunction.sigma 1 (165 ^ 2) = 53599 := by
  rw [show (165 : ℕ) ^ 2 = 3 ^ 2 * (5 ^ 2 * 11 ^ 2) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (5 ^ 2 * 11 ^ 2) by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (5 ^ 2) (11 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s171 : ArithmeticFunction.sigma 1 (171 ^ 2) = 46101 := by
  rw [show (171 : ℕ) ^ 2 = 3 ^ 4 * 19 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 4) (19 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 19 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s177 : ArithmeticFunction.sigma 1 (177 ^ 2) = 46033 := by
  rw [show (177 : ℕ) ^ 2 = 3 ^ 2 * 59 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (59 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 59 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s183 : ArithmeticFunction.sigma 1 (183 ^ 2) = 49179 := by
  rw [show (183 : ℕ) ^ 2 = 3 ^ 2 * 61 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (61 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 61 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s189 : ArithmeticFunction.sigma 1 (189 ^ 2) = 62301 := by
  rw [show (189 : ℕ) ^ 2 = 3 ^ 6 * 7 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 6) (7 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s195 : ArithmeticFunction.sigma 1 (195 ^ 2) = 73749 := by
  rw [show (195 : ℕ) ^ 2 = 3 ^ 2 * (5 ^ 2 * 13 ^ 2) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (5 ^ 2 * 13 ^ 2) by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (5 ^ 2) (13 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s201 : ArithmeticFunction.sigma 1 (201 ^ 2) = 59241 := by
  rw [show (201 : ℕ) ^ 2 = 3 ^ 2 * 67 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (67 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 67 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s207 : ArithmeticFunction.sigma 1 (207 ^ 2) = 66913 := by
  rw [show (207 : ℕ) ^ 2 = 3 ^ 4 * 23 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 4) (23 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 23 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s213 : ArithmeticFunction.sigma 1 (213 ^ 2) = 66469 := by
  rw [show (213 : ℕ) ^ 2 = 3 ^ 2 * 71 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (71 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 71 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s219 : ArithmeticFunction.sigma 1 (219 ^ 2) = 70239 := by
  rw [show (219 : ℕ) ^ 2 = 3 ^ 2 * 73 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (73 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 73 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s225 : ArithmeticFunction.sigma 1 (225 ^ 2) = 94501 := by
  rw [show (225 : ℕ) ^ 2 = 3 ^ 4 * 5 ^ 4 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 4) (5 ^ 4) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s231 : ArithmeticFunction.sigma 1 (231 ^ 2) = 98553 := by
  rw [show (231 : ℕ) ^ 2 = 3 ^ 2 * (7 ^ 2 * 11 ^ 2) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (7 ^ 2 * 11 ^ 2) by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (7 ^ 2) (11 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 7 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s237 : ArithmeticFunction.sigma 1 (237 ^ 2) = 82173 := by
  rw [show (237 : ℕ) ^ 2 = 3 ^ 2 * 79 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (79 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 79 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s249 : ArithmeticFunction.sigma 1 (249 ^ 2) = 90649 := by
  rw [show (249 : ℕ) ^ 2 = 3 ^ 2 * 83 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (83 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 83 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s255 : ArithmeticFunction.sigma 1 (255 ^ 2) = 123721 := by
  rw [show (255 : ℕ) ^ 2 = 3 ^ 2 * (5 ^ 2 * 17 ^ 2) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (5 ^ 2 * 17 ^ 2) by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (5 ^ 2) (17 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s261 : ArithmeticFunction.sigma 1 (261 ^ 2) = 105391 := by
  rw [show (261 : ℕ) ^ 2 = 3 ^ 4 * 29 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 4) (29 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 29 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s267 : ArithmeticFunction.sigma 1 (267 ^ 2) = 104143 := by
  rw [show (267 : ℕ) ^ 2 = 3 ^ 2 * 89 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (89 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 89 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s273 : ArithmeticFunction.sigma 1 (273 ^ 2) = 135603 := by
  rw [show (273 : ℕ) ^ 2 = 3 ^ 2 * (7 ^ 2 * 13 ^ 2) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (7 ^ 2 * 13 ^ 2) by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (7 ^ 2) (13 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 7 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s279 : ArithmeticFunction.sigma 1 (279 ^ 2) = 120153 := by
  rw [show (279 : ℕ) ^ 2 = 3 ^ 4 * 31 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 4) (31 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 31 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s285 : ArithmeticFunction.sigma 1 (285 ^ 2) = 153543 := by
  rw [show (285 : ℕ) ^ 2 = 3 ^ 2 * (5 ^ 2 * 19 ^ 2) by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (5 ^ 2 * 19 ^ 2) by norm_num),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (5 ^ 2) (19 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 5 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 19 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s291 : ArithmeticFunction.sigma 1 (291 ^ 2) = 123591 := by
  rw [show (291 : ℕ) ^ 2 = 3 ^ 2 * 97 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 2) (97 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 97 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem s297 : ArithmeticFunction.sigma 1 (297 ^ 2) = 145369 := by
  rw [show (297 : ℕ) ^ 2 = 3 ^ 6 * 11 ^ 2 by norm_num,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime (3 ^ 6) (11 ^ 2) by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 3 by norm_num),
    ArithmeticFunction.sigma_one_apply_prime_pow (show Nat.Prime 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem OMA.solution : OMA.R_OeisA215926_conjecture_1_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro b h1 h2 h3 h4 h5 h6 _
  interval_cases b
  · exact absurd h2 (by decide)
  · exact absurd (by norm_num) (h4 3 1 (by norm_num))
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · exact absurd (by norm_num) (h4 3 2 (by norm_num))
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s15] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s21] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · exact absurd (by norm_num) (h4 3 3 (by norm_num))
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s33] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s39] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s45] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s51] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s57] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s63] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s69] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s75] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · exact absurd (by norm_num) (h4 3 4 (by norm_num))
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s87] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s93] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s99] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s105] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s111] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s117] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s123] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s129] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s135] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s141] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s147] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s153] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s159] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s165] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s171] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s177] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s183] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s189] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s195] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s201] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s207] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s213] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s219] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s225] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s231] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s237] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · exact absurd (by norm_num) (h4 3 5 (by norm_num))
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s249] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s255] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s261] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s267] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s273] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s279] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s285] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s291] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
  · rw [s297] at h6
    norm_num at h6
  · exact absurd h2 (by decide)
  · omega
  · exact absurd h2 (by decide)
