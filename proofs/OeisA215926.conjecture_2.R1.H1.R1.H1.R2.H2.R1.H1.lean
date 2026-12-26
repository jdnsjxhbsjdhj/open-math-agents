import OMAReductions.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R2_H2_R1

-- Step OeisA215926.conjecture_2.R1.H1.R1.H1.R2.H2.R1.H1
-- Credit: @TurtlesMaster1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private lemma sig_sq (p : ℕ) (hp : p.Prime) : σ 1 (p ^ 2) = 1 + p + p ^ 2 := by
  rw [sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ]

private lemma sig_four (p : ℕ) (hp : p.Prime) : σ 1 (p ^ 4) = 1 + p + p ^ 2 + p ^ 3 + p ^ 4 := by
  rw [sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ]

private lemma sig_six (p : ℕ) (hp : p.Prime) :
    σ 1 (p ^ 6) = 1 + p + p ^ 2 + p ^ 3 + p ^ 4 + p ^ 5 + p ^ 6 := by
  rw [sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ]

private lemma sig_pq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hc : Nat.Coprime (p ^ 2) (q ^ 2)) :
    σ 1 ((p * q) ^ 2) = (1 + p + p ^ 2) * (1 + q + q ^ 2) := by
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime hc, sig_sq p hp, sig_sq q hq]

private lemma sig_p2q (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hc : Nat.Coprime (p ^ 4) (q ^ 2)) :
    σ 1 ((p ^ 2 * q) ^ 2) = (1 + p + p ^ 2 + p ^ 3 + p ^ 4) * (1 + q + q ^ 2) := by
  rw [show (p ^ 2 * q) ^ 2 = p ^ 4 * q ^ 2 by ring,
      isMultiplicative_sigma.map_mul_of_coprime hc, sig_four p hp, sig_sq q hq]

private lemma sig_p3q (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hc : Nat.Coprime (p ^ 6) (q ^ 2)) :
    σ 1 ((p ^ 3 * q) ^ 2) = (1 + p + p ^ 2 + p ^ 3 + p ^ 4 + p ^ 5 + p ^ 6) * (1 + q + q ^ 2) := by
  rw [show (p ^ 3 * q) ^ 2 = p ^ 6 * q ^ 2 by ring,
      isMultiplicative_sigma.map_mul_of_coprime hc, sig_six p hp, sig_sq q hq]

private lemma sig_pqr (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hc1 : Nat.Coprime ((p * q) ^ 2) (r ^ 2)) (hc2 : Nat.Coprime (p ^ 2) (q ^ 2)) :
    σ 1 ((p * q * r) ^ 2) = (1 + p + p ^ 2) * (1 + q + q ^ 2) * (1 + r + r ^ 2) := by
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime hc1, sig_pq p q hp hq hc2, sig_sq r hr]

theorem OMA.solution : OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R2_H2_R1.H1 := by
  intro b hle hodd hge hnotpp _ hsig
  exfalso
  have hm2 : b % 2 = 1 := Nat.odd_iff.mp hodd
  have hcases :
      b = 257 ∨ b = 259 ∨ b = 261 ∨ b = 263 ∨ b = 265 ∨ b = 267 ∨ b = 269 ∨ b = 271 ∨
      b = 273 ∨ b = 275 ∨ b = 277 ∨ b = 279 ∨ b = 281 ∨ b = 283 ∨ b = 285 ∨ b = 287 ∨
      b = 289 ∨ b = 291 ∨ b = 293 ∨ b = 295 ∨ b = 297 ∨ b = 299 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hnotpp 257 1 (by decide +kernel) (by omega) rfl
  · rw [show (259 : ℕ) = 7 * 37 by rfl, sig_pq 7 37 (by decide) (by decide) (by decide)] at hsig; omega
  · rw [show (261 : ℕ) = 3 ^ 2 * 29 by rfl, sig_p2q 3 29 (by decide) (by decide) (by decide)] at hsig; omega
  · exact hnotpp 263 1 (by decide +kernel) (by omega) rfl
  · rw [show (265 : ℕ) = 5 * 53 by rfl, sig_pq 5 53 (by decide) (by decide) (by decide)] at hsig; omega
  · rw [show (267 : ℕ) = 3 * 89 by rfl, sig_pq 3 89 (by decide) (by decide +kernel) (by decide)] at hsig; omega
  · exact hnotpp 269 1 (by decide +kernel) (by omega) rfl
  · exact hnotpp 271 1 (by decide +kernel) (by omega) rfl
  · rw [show (273 : ℕ) = 3 * 7 * 13 by rfl, sig_pqr 3 7 13 (by decide) (by decide) (by decide) (by decide) (by decide)] at hsig; omega
  · rw [show (275 : ℕ) = 5 ^ 2 * 11 by rfl, sig_p2q 5 11 (by decide) (by decide) (by decide)] at hsig; omega
  · exact hnotpp 277 1 (by decide +kernel) (by omega) rfl
  · rw [show (279 : ℕ) = 3 ^ 2 * 31 by rfl, sig_p2q 3 31 (by decide) (by decide) (by decide)] at hsig; omega
  · exact hnotpp 281 1 (by decide +kernel) (by omega) rfl
  · exact hnotpp 283 1 (by decide +kernel) (by omega) rfl
  · rw [show (285 : ℕ) = 3 * 5 * 19 by rfl, sig_pqr 3 5 19 (by decide) (by decide) (by decide) (by decide) (by decide)] at hsig; omega
  · rw [show (287 : ℕ) = 7 * 41 by rfl, sig_pq 7 41 (by decide) (by decide) (by decide)] at hsig; omega
  · exact hnotpp 17 2 (by decide) (by omega) rfl
  · rw [show (291 : ℕ) = 3 * 97 by rfl, sig_pq 3 97 (by decide) (by decide +kernel) (by decide)] at hsig; omega
  · exact hnotpp 293 1 (by decide +kernel) (by omega) rfl
  · rw [show (295 : ℕ) = 5 * 59 by rfl, sig_pq 5 59 (by decide) (by decide) (by decide)] at hsig; omega
  · rw [show (297 : ℕ) = 3 ^ 3 * 11 by rfl, sig_p3q 3 11 (by decide) (by decide) (by decide)] at hsig; omega
  · rw [show (299 : ℕ) = 13 * 23 by rfl, sig_pq 13 23 (by decide) (by decide) (by decide)] at hsig; omega
