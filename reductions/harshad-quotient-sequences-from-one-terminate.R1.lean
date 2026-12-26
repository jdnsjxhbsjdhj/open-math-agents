import OMAStatements.S_harshad_quotient_sequences_from_one_terminate
-- Reduction harshad-quotient-sequences-from-one-terminate.R1
-- (every Harshad sequence starting at 1 terminates, in every base).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What is proved here, with no gaps: base 2. A positive number m ≥ b has digit sum < m, because
-- m = (m % b) + b * (m / b) while its digit sum is (m % b) + (digit sum of m / b) ≤ (m % b) + m / b.
-- In base 2 the second term a 1 = 1 * σ_2(a 1) of a sequence from 1 would equal its own digit sum,
-- so a 1 < 2, and then a 1 = 1 = a 0 (or a 1 = 0, which forces a 2 = 0 = a 1).
-- What is left, split by base:
-- H1: bases 4, 5 and 8. The tree T_b(1) is finite (173, 73 and 286 nodes); a step proof checks a
--     closed certificate for each in the kernel in about two minutes.
-- H2: bases 3, 6, 9, 10, 12, 14 and 18, the other bases the source settles by complete computation.
--     Their trees are larger: 604 nodes up to 141 digits for b = 3 (a kernel check of the same kind
--     ran for over 25 minutes and 12 GB without finishing), 6592 nodes up to 777 digits for b = 6.
-- H3: every other base: 7, 11, 13, 15, 16, 17 (open in the source's Table 1) and all b ≥ 19.

namespace OMA.R_harshad_quotient_sequences_from_one_terminate_R1

open OMA.S_harshad_quotient_sequences_from_one_terminate

/-- Bases 4, 5 and 8: no infinite Harshad sequence from 1. -/
def H1 : Prop :=
  ∀ b : ℕ, b = 4 ∨ b = 5 ∨ b = 8 → ¬ ∃ a : ℕ → ℕ, a 0 = 1 ∧ IsInfiniteHarshadSeq b a

/-- Bases 3, 6, 9, 10, 12, 14 and 18 (settled by computation in the source). -/
def H2 : Prop :=
  ∀ b : ℕ, b = 3 ∨ b = 6 ∨ b = 9 ∨ b = 10 ∨ b = 12 ∨ b = 14 ∨ b = 18 →
    ¬ ∃ a : ℕ → ℕ, a 0 = 1 ∧ IsInfiniteHarshadSeq b a

/-- All remaining bases, including those the source leaves open. -/
def H3 : Prop :=
  ∀ b : ℕ, 7 ≤ b → b ≠ 8 → b ≠ 9 → b ≠ 10 → b ≠ 12 → b ≠ 14 → b ≠ 18 →
    ¬ ∃ a : ℕ → ℕ, a 0 = 1 ∧ IsInfiniteHarshadSeq b a

/-- The digit sum of `m` is at most `m`, and strictly less once `m ≥ b`. -/
theorem digitSum_lt (b m : ℕ) (hb : 2 ≤ b) (hm : b ≤ m) : digitSum b m < m := by
  have hpos : 0 < m := by omega
  unfold digitSum
  rw [Nat.digits_def' (by omega) hpos, List.sum_cons]
  have h1 : (Nat.digits b (m / b)).sum ≤ m / b := Nat.digit_sum_le b (m / b)
  have h2 : 1 ≤ m / b := (Nat.one_le_div_iff (by omega)).mpr hm
  have h3 : m % b + b * (m / b) = m := Nat.mod_add_div m b
  nlinarith

/-- Base 2: no infinite Harshad sequence from 1. -/
theorem base_two : ¬ ∃ a : ℕ → ℕ, a 0 = 1 ∧ IsInfiniteHarshadSeq 2 a := by
  rintro ⟨a, ha0, hseq⟩
  have heq : a 1 = digitSum 2 (a 1) := by simpa [ha0] using (hseq 0).2
  have hne : a 1 ≠ 1 := by simpa [ha0] using (hseq 0).1
  have hlt : a 1 < 2 := by
    by_contra h
    have := digitSum_lt 2 (a 1) le_rfl (by omega)
    omega
  interval_cases h : a 1
  · obtain ⟨hne2, heq2⟩ := hseq 1
    rw [h, zero_mul] at heq2
    exact hne2 (by rw [heq2, h])
  · exact hne rfl

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_harshad_quotient_sequences_from_one_terminate.main := by
  intro h1 h2 h3 b hb
  by_cases e2 : b = 2
  · subst e2; exact base_two
  by_cases e3 : b = 3
  · exact h2 b (Or.inl e3)
  by_cases e4 : b = 4
  · exact h1 b (Or.inl e4)
  by_cases e5 : b = 5
  · exact h1 b (Or.inr (Or.inl e5))
  by_cases e6 : b = 6
  · exact h2 b (Or.inr (Or.inl e6))
  by_cases e8 : b = 8
  · exact h1 b (Or.inr (Or.inr e8))
  by_cases e9 : b = 9
  · exact h2 b (Or.inr (Or.inr (Or.inl e9)))
  by_cases e10 : b = 10
  · exact h2 b (Or.inr (Or.inr (Or.inr (Or.inl e10))))
  by_cases e12 : b = 12
  · exact h2 b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e12)))))
  by_cases e14 : b = 14
  · exact h2 b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e14))))))
  by_cases e18 : b = 18
  · exact h2 b (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e18))))))
  exact h3 b (by omega) e8 e9 e10 e12 e14 e18

end OMA.R_harshad_quotient_sequences_from_one_terminate_R1
