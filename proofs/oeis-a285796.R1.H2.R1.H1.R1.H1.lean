import OMAReductions.R_oeis_a285796_R1_H2_R1_H1_R1

-- Step oeis-a285796.R1.H2.R1.H1.R1.H1: for each even n in (2024, 3024] explicit
-- a = p q and b = r s with p ≠ q and r ≠ s primes (found by a computer search), so μ a = μ b = 1 by
-- multiplicativity.

private theorem mu2 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ArithmeticFunction.moebius (p * q) = 1 := by
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime ((Nat.coprime_primes hp hq).2 hne),
    ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_prime hq]
  norm_num

theorem OMA.solution : OMA.R_oeis_a285796_R1_H2_R1_H1_R1.H1 := by
  intro n h1 h2 h3
  interval_cases n
  · omega
  · intro _ _; exact ⟨3 * 7, 5 * 401, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 5 401 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1009, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1009 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 13, 11 * 181, by norm_num, by norm_num, by norm_num, mu2 3 13 (by norm_num) (by norm_num) (by norm_num), mu2 11 181 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1013, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1013 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 673, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 673 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1013, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1013 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 5 * 401, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 5 401 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1013, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1013 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 43 * 47, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 43 47 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1019, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1019 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 677, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 677 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1021, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1021 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 13, 5 * 397, by norm_num, by norm_num, by norm_num, mu2 5 13 (by norm_num) (by norm_num) (by norm_num), mu2 5 397 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1021, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1021 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 19 * 107, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 19 107 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1021, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1021 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 13, 3 * 673, by norm_num, by norm_num, by norm_num, mu2 3 13 (by norm_num) (by norm_num) (by norm_num), mu2 3 673 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 409, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 409 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 23 * 89, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 23 89 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 683, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 683 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 7 * 293, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 7 293 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1031, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1031 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 683, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 683 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1033, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1033 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 29 * 71, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 29 71 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1033, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1033 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 5 * 409, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 5 409 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1033, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1033 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 3 * 683, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 3 683 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1039, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1039 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 19 * 109, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 19 109 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1039, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1039 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 13, 7 * 293, by norm_num, by norm_num, by norm_num, mu2 3 13 (by norm_num) (by norm_num) (by norm_num), mu2 7 293 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1039, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1039 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 691, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 691 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 17, 2 * 1031, by norm_num, by norm_num, by norm_num, mu2 2 17 (by norm_num) (by norm_num) (by norm_num), mu2 2 1031 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 31 * 67, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 31 67 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 11, 2 * 1039, by norm_num, by norm_num, by norm_num, mu2 2 11 (by norm_num) (by norm_num) (by norm_num), mu2 2 1039 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 17, 7 * 293, by norm_num, by norm_num, by norm_num, mu2 3 17 (by norm_num) (by norm_num) (by norm_num), mu2 7 293 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1049, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1049 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 3 * 691, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 3 691 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1051, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1051 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 419, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 419 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1051, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1051 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 11, 29 * 71, by norm_num, by norm_num, by norm_num, mu2 5 11 (by norm_num) (by norm_num) (by norm_num), mu2 29 71 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1051, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1051 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 701, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 701 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 421, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 421 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 11 * 191, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 11 191 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 701, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 701 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 5 * 421, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 5 421 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1061, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1061 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 5 * 419, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 5 419 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1063, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1063 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 13 * 163, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 13 163 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1063, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1063 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 11 * 193, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 11 193 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1063, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1063 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 709, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 709 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1069, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1069 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 17, 5 * 419, by norm_num, by norm_num, by norm_num, mu2 3 17 (by norm_num) (by norm_num) (by norm_num), mu2 5 419 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1069, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1069 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 29 * 73, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 29 73 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1069, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1069 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 13 * 163, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 13 163 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 11 * 193, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 11 193 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 11 * 193, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 11 193 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 11, 2 * 1069, by norm_num, by norm_num, by norm_num, mu2 2 11 (by norm_num) (by norm_num) (by norm_num), mu2 2 1069 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 19 * 113, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 19 113 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 7 * 307, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 7 307 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 13, 3 * 709, by norm_num, by norm_num, by norm_num, mu2 3 13 (by norm_num) (by norm_num) (by norm_num), mu2 3 709 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 19 * 113, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 19 113 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 431, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 431 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 719, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 719 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 17 * 127, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 17 127 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 5 * 431, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 5 431 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 719, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 719 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1087, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1087 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 11 * 197, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 11 197 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1087, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1087 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 13 * 167, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 13 167 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1091, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1091 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 3 * 719, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 3 719 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1093, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1093 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 41 * 53, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 41 53 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1093, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1093 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 37 * 59, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 37 59 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1097, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1097 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 727, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 727 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1097, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1097 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 7 * 313, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 7 313 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1097, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1097 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 439, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 439 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1103, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1103 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 733, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 733 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1103, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1103 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 37 * 59, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 37 59 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1103, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1103 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 31 * 71, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 31 71 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1109, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1109 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 7 * 313, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 7 313 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1109, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1109 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 443, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 443 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1109, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1109 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 7 * 317, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 7 317 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 5 * 443, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 5 443 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 739, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 739 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1117, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1117 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 17 * 131, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 17 131 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1117, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1117 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 23 * 97, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 23 97 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1117, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1117 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 743, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 743 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1123, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1123 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 7 * 317, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 7 317 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1123, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1123 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 13, 7 * 317, by norm_num, by norm_num, by norm_num, mu2 3 13 (by norm_num) (by norm_num) (by norm_num), mu2 7 317 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1123, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1123 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 3 * 743, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 3 743 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1129, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1129 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 5 * 449, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 5 449 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1129, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1129 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 13 * 173, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 13 173 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1129, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1129 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 751, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 751 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 19, 7 * 317, by norm_num, by norm_num, by norm_num, mu2 3 19 (by norm_num) (by norm_num) (by norm_num), mu2 7 317 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 31 * 73, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 31 73 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 11, 2 * 1129, by norm_num, by norm_num, by norm_num, mu2 2 11 (by norm_num) (by norm_num) (by norm_num), mu2 2 1129 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 13 * 173, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 13 173 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 31 * 73, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 31 73 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 757, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 757 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 3 * 751, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 751 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 37 * 61, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 37 61 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 757, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 757 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 43 * 53, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 43 53 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 31 * 73, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 31 73 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 761, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 761 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 457, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 457 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 13, 31 * 73, by norm_num, by norm_num, by norm_num, mu2 3 13 (by norm_num) (by norm_num) (by norm_num), mu2 31 73 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 761, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 761 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 29 * 79, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 29 79 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1151, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1151 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 13, 3 * 757, by norm_num, by norm_num, by norm_num, mu2 3 13 (by norm_num) (by norm_num) (by norm_num), mu2 3 757 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1153, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1153 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 43 * 53, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 43 53 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1153, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1153 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 5 * 457, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 5 457 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1153, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1153 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 769, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 769 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 11, 2 * 1151, by norm_num, by norm_num, by norm_num, mu2 2 11 (by norm_num) (by norm_num) (by norm_num), mu2 2 1151 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 5 * 461, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 5 461 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 769, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 769 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 463, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 463 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1163, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1163 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 773, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 773 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1163, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1163 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 23 * 101, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 23 101 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1163, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1163 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 13 * 179, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 13 179 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 17 * 137, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 17 137 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 13, 3 * 769, by norm_num, by norm_num, by norm_num, mu2 3 13 (by norm_num) (by norm_num) (by norm_num), mu2 3 769 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1171, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1171 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 467, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 467 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1171, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1171 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 11 * 211, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 11 211 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1171, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1171 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 23 * 101, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 23 101 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 13 * 179, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 13 179 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 17 * 137, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 17 137 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 11, 2 * 1171, by norm_num, by norm_num, by norm_num, mu2 2 11 (by norm_num) (by norm_num) (by norm_num), mu2 2 1171 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 13, 13 * 179, by norm_num, by norm_num, by norm_num, mu2 3 13 (by norm_num) (by norm_num) (by norm_num), mu2 13 179 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1181, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1181 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 5 * 467, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 5 467 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1181, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1181 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 7 * 337, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 7 337 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1181, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1181 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 17 * 139, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 17 139 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1187, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1187 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 787, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 787 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1187, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1187 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 13 * 181, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 13 181 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1187, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1187 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 23 * 103, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 23 103 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1193, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1193 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 3 * 787, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 3 787 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1193, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1193 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 17 * 139, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 17 139 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1193, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1193 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 23 * 103, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 23 103 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 23 * 103, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 23 103 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 797, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 797 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1201, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1201 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 479, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 479 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1201, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1201 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 17, 17 * 139, by norm_num, by norm_num, by norm_num, mu2 3 17 (by norm_num) (by norm_num) (by norm_num), mu2 17 139 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1201, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1201 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 11, 17 * 139, by norm_num, by norm_num, by norm_num, mu2 5 11 (by norm_num) (by norm_num) (by norm_num), mu2 17 139 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 17, 2 * 1193, by norm_num, by norm_num, by norm_num, mu2 2 17 (by norm_num) (by norm_num) (by norm_num), mu2 2 1193 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 29 * 83, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 29 83 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 11, 2 * 1201, by norm_num, by norm_num, by norm_num, mu2 2 11 (by norm_num) (by norm_num) (by norm_num), mu2 2 1201 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 3 * 797, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 797 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 19 * 127, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 19 127 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 5 * 479, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 5 479 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1213, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1213 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 41 * 59, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 41 59 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1213, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1213 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 23, 23 * 103, by norm_num, by norm_num, by norm_num, mu2 3 23 (by norm_num) (by norm_num) (by norm_num), mu2 23 103 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1217, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1217 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 809, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 809 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1217, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1217 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 19 * 127, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 19 127 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1217, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1217 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 487, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 487 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1223, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1223 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 811, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 811 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1223, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1223 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 7 * 349, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 7 349 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1223, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1223 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 7 * 347, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 7 347 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1229, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1229 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 3 * 811, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 3 811 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1231, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1231 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 491, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 491 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1231, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1231 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 11 * 223, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 11 223 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1231, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1231 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 821, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 821 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1237, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1237 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 23 * 107, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 23 107 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1237, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1237 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 7 * 353, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 7 353 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1237, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1237 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 823, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 823 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 7 * 353, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 7 353 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 37 * 67, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 37 67 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 827, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 827 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 13 * 191, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 13 191 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 37 * 67, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 37 67 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 829, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 829 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1249, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1249 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 47 * 53, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 47 53 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1249, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1249 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 499, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 499 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1249, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1249 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 3 * 827, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 3 827 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 41 * 61, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 41 61 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 11 * 227, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 11 227 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 11, 2 * 1249, by norm_num, by norm_num, by norm_num, mu2 2 11 (by norm_num) (by norm_num) (by norm_num), mu2 2 1249 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 23 * 109, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 23 109 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1259, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1259 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 47 * 53, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 47 53 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1259, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1259 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 503, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 503 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1259, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1259 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 11 * 229, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 11 229 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 5 * 503, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 5 503 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 839, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 839 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 11 * 229, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 11 229 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 13 * 193, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 13 193 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 13, 2 * 1259, by norm_num, by norm_num, by norm_num, mu2 2 13 (by norm_num) (by norm_num) (by norm_num), mu2 2 1259 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 7 * 359, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 7 359 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 17 * 149, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 17 149 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 3 * 839, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 3 839 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 43 * 59, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 43 59 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 17 * 149, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 17 149 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 19, 2 * 1259, by norm_num, by norm_num, by norm_num, mu2 2 19 (by norm_num) (by norm_num) (by norm_num), mu2 2 1259 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 43 * 59, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 43 59 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1277, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1277 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 11, 23 * 109, by norm_num, by norm_num, by norm_num, mu2 5 11 (by norm_num) (by norm_num) (by norm_num), mu2 23 109 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1279, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1279 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 5 * 509, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 5 509 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1279, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1279 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 43 * 59, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 43 59 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1283, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1283 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 853, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 853 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1283, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1283 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 11 * 233, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 11 233 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1283, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1283 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 17 * 151, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 17 151 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1289, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1289 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 857, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 857 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1291, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1291 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 7 * 367, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 7 367 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1291, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1291 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 31 * 83, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 31 83 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1291, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1291 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 859, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 859 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1297, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1297 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 13 * 199, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 13 199 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1297, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1297 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 31 * 83, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 31 83 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1301, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1301 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 863, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 863 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1303, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1303 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 23 * 113, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 23 113 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1303, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1303 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 19 * 137, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 19 137 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1307, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1307 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 3 * 863, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 3 863 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1307, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1307 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 7 * 373, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 7 373 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1307, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1307 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 523, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 523 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 7 * 373, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 7 373 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 23 * 113, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 23 113 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 5 * 523, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 5 523 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 43 * 61, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 43 61 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 13, 2 * 1307, by norm_num, by norm_num, by norm_num, mu2 2 13 (by norm_num) (by norm_num) (by norm_num), mu2 2 1307 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 37 * 71, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 37 71 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1319, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1319 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 877, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 877 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1321, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1321 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 11 * 239, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 11 239 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1321, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1321 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 13, 5 * 523, by norm_num, by norm_num, by norm_num, mu2 3 13 (by norm_num) (by norm_num) (by norm_num), mu2 5 523 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1321, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1321 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 881, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 881 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1327, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1327 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 19 * 139, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 19 139 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1327, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1327 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 11 * 241, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 11 241 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1327, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1327 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 883, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 883 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 11 * 241, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 11 241 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 7 * 379, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 7 379 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 887, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 887 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 3 * 881, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 881 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 13, 2 * 1327, by norm_num, by norm_num, by norm_num, mu2 2 13 (by norm_num) (by norm_num) (by norm_num), mu2 2 1327 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 887, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 887 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 17 * 157, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 17 157 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 7 * 379, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 7 379 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 17, 2 * 1327, by norm_num, by norm_num, by norm_num, mu2 2 17 (by norm_num) (by norm_num) (by norm_num), mu2 2 1327 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 17 * 157, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 17 157 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 19, 2 * 1327, by norm_num, by norm_num, by norm_num, mu2 2 19 (by norm_num) (by norm_num) (by norm_num), mu2 2 1327 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 3 * 887, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 3 887 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 7 * 383, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 7 383 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 11, 3 * 881, by norm_num, by norm_num, by norm_num, mu2 5 11 (by norm_num) (by norm_num) (by norm_num), mu2 3 881 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 13, 3 * 887, by norm_num, by norm_num, by norm_num, mu2 3 13 (by norm_num) (by norm_num) (by norm_num), mu2 3 887 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 7 * 383, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 7 383 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 17 * 157, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 17 157 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 11, 11 * 241, by norm_num, by norm_num, by norm_num, mu2 5 11 (by norm_num) (by norm_num) (by norm_num), mu2 11 241 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 13, 17 * 157, by norm_num, by norm_num, by norm_num, mu2 3 13 (by norm_num) (by norm_num) (by norm_num), mu2 17 157 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 19, 7 * 379, by norm_num, by norm_num, by norm_num, mu2 3 19 (by norm_num) (by norm_num) (by norm_num), mu2 7 379 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 17, 3 * 887, by norm_num, by norm_num, by norm_num, mu2 3 17 (by norm_num) (by norm_num) (by norm_num), mu2 3 887 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 7 * 383, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 7 383 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 37 * 73, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 37 73 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 19, 3 * 887, by norm_num, by norm_num, by norm_num, mu2 3 19 (by norm_num) (by norm_num) (by norm_num), mu2 3 887 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 541, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 541 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 37 * 73, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 37 73 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 11, 17 * 157, by norm_num, by norm_num, by norm_num, mu2 5 11 (by norm_num) (by norm_num) (by norm_num), mu2 17 157 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 5 * 541, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 5 541 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1361, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1361 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 23, 3 * 887, by norm_num, by norm_num, by norm_num, mu2 3 23 (by norm_num) (by norm_num) (by norm_num), mu2 3 887 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1361, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1361 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 37 * 73, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 37 73 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1361, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1361 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 7 * 389, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 7 389 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1367, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1367 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 907, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 907 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1367, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1367 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 13, 7 * 383, by norm_num, by norm_num, by norm_num, mu2 5 13 (by norm_num) (by norm_num) (by norm_num), mu2 7 383 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1367, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1367 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 547, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 547 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1373, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1373 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 911, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 911 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1373, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1373 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 13 * 211, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 13 211 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1373, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1373 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 41 * 67, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 41 67 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 13 * 211, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 13 211 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 3 * 911, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 3 911 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1381, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1381 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 5 * 547, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 5 547 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1381, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1381 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 31 * 89, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 31 89 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1381, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1381 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 919, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 919 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 31 * 89, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 31 89 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 11 * 251, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 11 251 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 11, 2 * 1381, by norm_num, by norm_num, by norm_num, mu2 2 11 (by norm_num) (by norm_num) (by norm_num), mu2 2 1381 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 17 * 163, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 17 163 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 47 * 59, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 47 59 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 3 * 919, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 3 919 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 17 * 163, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 17 163 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 7 * 397, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 7 397 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 17, 2 * 1381, by norm_num, by norm_num, by norm_num, mu2 2 17 (by norm_num) (by norm_num) (by norm_num), mu2 2 1381 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 13, 31 * 89, by norm_num, by norm_num, by norm_num, mu2 3 13 (by norm_num) (by norm_num) (by norm_num), mu2 31 89 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 557, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 557 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 929, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 929 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1399, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1399 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 5 * 557, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 5 557 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1399, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1399 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 13, 17 * 163, by norm_num, by norm_num, by norm_num, mu2 3 13 (by norm_num) (by norm_num) (by norm_num), mu2 17 163 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1399, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1399 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 7 * 397, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 7 397 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 11, 11 * 251, by norm_num, by norm_num, by norm_num, mu2 5 11 (by norm_num) (by norm_num) (by norm_num), mu2 11 251 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 5 * 557, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 5 557 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 11, 2 * 1399, by norm_num, by norm_num, by norm_num, mu2 2 11 (by norm_num) (by norm_num) (by norm_num), mu2 2 1399 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 7 * 401, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 7 401 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1409, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1409 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 937, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 937 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1409, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1409 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 563, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 563 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1409, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1409 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 29 * 97, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 29 97 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 5 * 563, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 5 563 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 941, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 941 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 11, 2 * 1409, by norm_num, by norm_num, by norm_num, mu2 2 11 (by norm_num) (by norm_num) (by norm_num), mu2 2 1409 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 11 * 257, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 11 257 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 941, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 941 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 19 * 149, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 19 149 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 11 * 257, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 11 257 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 5 * 563, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 5 563 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1423, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1423 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 17 * 167, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 17 167 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1423, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1423 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 3 * 941, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 941 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1427, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1427 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 947, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 947 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1429, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1429 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 5 * 569, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 5 569 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1429, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1429 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 571, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 571 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1433, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1433 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 953, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 953 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1433, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1433 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 7 * 409, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 7 409 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1433, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1433 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 47 * 61, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 47 61 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1439, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1439 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 11, 19 * 149, by norm_num, by norm_num, by norm_num, mu2 5 11 (by norm_num) (by norm_num) (by norm_num), mu2 19 149 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1439, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1439 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 19 * 151, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 19 151 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1439, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1439 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 3 * 953, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 953 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 43 * 67, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 43 67 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 7 * 409, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 7 409 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1447, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1447 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 43 * 67, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 43 67 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1447, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1447 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 5 * 577, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 5 577 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1451, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1451 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 17, 3 * 953, by norm_num, by norm_num, by norm_num, mu2 3 17 (by norm_num) (by norm_num) (by norm_num), mu2 3 953 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1453, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1453 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 13 * 223, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 13 223 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1453, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1453 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 5 * 577, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 5 577 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1453, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1453 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 967, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 967 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1459, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1459 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 41 * 71, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 41 71 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1459, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1459 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 17, 5 * 569, by norm_num, by norm_num, by norm_num, mu2 5 17 (by norm_num) (by norm_num) (by norm_num), mu2 5 569 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1459, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1459 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 971, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 971 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 23 * 127, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 23 127 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 37 * 79, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 37 79 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 11, 2 * 1459, by norm_num, by norm_num, by norm_num, mu2 2 11 (by norm_num) (by norm_num) (by norm_num), mu2 2 1459 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 23 * 127, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 23 127 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 29 * 101, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 29 101 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 977, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 977 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1471, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1471 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 587, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 587 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1471, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1471 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 7 * 419, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 7 419 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1471, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1471 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 37 * 79, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 37 79 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 13, 23 * 127, by norm_num, by norm_num, by norm_num, mu2 3 13 (by norm_num) (by norm_num) (by norm_num), mu2 23 127 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 7 * 421, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 7 421 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 983, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 983 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 13 * 227, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 13 227 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1481, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1481 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 983, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 983 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1483, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1483 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 11 * 269, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 11 269 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1483, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1483 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 11, 37 * 79, by norm_num, by norm_num, by norm_num, mu2 5 11 (by norm_num) (by norm_num) (by norm_num), mu2 37 79 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1487, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1487 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 11, 3 * 983, by norm_num, by norm_num, by norm_num, mu2 3 11 (by norm_num) (by norm_num) (by norm_num), mu2 3 983 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1489, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1489 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 5 * 593, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 5 593 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1489, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1489 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 13, 13 * 227, by norm_num, by norm_num, by norm_num, mu2 3 13 (by norm_num) (by norm_num) (by norm_num), mu2 13 227 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1493, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1493 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 3 * 991, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 3 991 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1493, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1493 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 19 * 157, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 19 157 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1493, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1493 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 29 * 103, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 29 103 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 3, 2 * 1499, by norm_num, by norm_num, by norm_num, mu2 2 3 (by norm_num) (by norm_num) (by norm_num), mu2 2 1499 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 3 * 997, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 3 997 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 5, 2 * 1499, by norm_num, by norm_num, by norm_num, mu2 2 5 (by norm_num) (by norm_num) (by norm_num), mu2 2 1499 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 599, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 599 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 7, 2 * 1499, by norm_num, by norm_num, by norm_num, mu2 2 7 (by norm_num) (by norm_num) (by norm_num), mu2 2 1499 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 41 * 73, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 41 73 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 7, 5 * 599, by norm_num, by norm_num, by norm_num, mu2 3 7 (by norm_num) (by norm_num) (by norm_num), mu2 5 599 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨5 * 7, 19 * 157, by norm_num, by norm_num, by norm_num, mu2 5 7 (by norm_num) (by norm_num) (by norm_num), mu2 19 157 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 5 * 601, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 5 601 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨3 * 5, 31 * 97, by norm_num, by norm_num, by norm_num, mu2 3 5 (by norm_num) (by norm_num) (by norm_num), mu2 31 97 (by norm_num) (by norm_num) (by norm_num)⟩
  · omega
  · intro _ _; exact ⟨2 * 13, 2 * 1499, by norm_num, by norm_num, by norm_num, mu2 2 13 (by norm_num) (by norm_num) (by norm_num), mu2 2 1499 (by norm_num) (by norm_num) (by norm_num)⟩
