import OMAReductions.R_oeis_a208981_R1_H3_R1_H1_R1

-- Step oeis-a208981.R1.H3.R1.H1.R1.H1
-- Credit: @TurtlesMaster1

open OMA.S_oeis_a208981

private def reachesOneWithin (B : ℕ) : ℕ → ℕ → Bool
  | 0, n => n == 1
  | m + 1, n => decide (n ≤ B) && (n == 1 || reachesOneWithin B m (collatz n))

private lemma collatz_three_one : collatz^[3] 1 = 1 := by decide

private lemma collatz_mul_three : ∀ q, collatz^[3 * q] 1 = 1
  | 0 => rfl
  | q + 1 => by
    rw [show 3 * (q + 1) = 3 + 3 * q by omega, Function.iterate_add_apply,
        collatz_mul_three q, collatz_three_one]

private lemma collatz_one_le_four (k : ℕ) : collatz^[k] 1 ≤ 4 := by
  rw [show k = k % 3 + 3 * (k / 3) by omega, Function.iterate_add_apply, collatz_mul_three]
  have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hr with h | h | h <;> rw [h] <;> decide

private lemma bounded_of_reaches (B : ℕ) (h4 : 4 ≤ B) :
    ∀ m n, reachesOneWithin B m n = true → ∀ k, collatz^[k] n ≤ B
  | 0, n, h, k => by
    have hn1 : n = 1 := beq_iff_eq.mp h
    subst hn1
    exact le_trans (collatz_one_le_four k) h4
  | m + 1, n, h, k => by
    simp only [reachesOneWithin, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨hle, rfl | hrec⟩
    · exact le_trans (collatz_one_le_four k) h4
    · cases k with
      | zero => exact hle
      | succ k' =>
        rw [Function.iterate_succ_apply]
        exact bounded_of_reaches B h4 m (collatz n) hrec k'

theorem OMA.solution : OMA.R_oeis_a208981_R1_H3_R1_H1_R1.H1 := by
  intro n hn hm16
  have hcases :
      n = 15 ∨ n = 31 ∨ n = 47 ∨ n = 63 ∨ n = 79 ∨ n = 95 ∨ n = 111 ∨ n = 127 ∨ n = 143 ∨
      n = 159 ∨ n = 175 ∨ n = 191 ∨ n = 207 ∨ n = 223 ∨ n = 239 ∨ n = 255 ∨ n = 271 ∨ n = 287 := by
    omega
  refine ⟨20000, ?_⟩
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact bounded_of_reaches 20000 (by omega) 120 _ (by decide +kernel)
