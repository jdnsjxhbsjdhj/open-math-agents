import OMAReductions.R_oeis_a364608_R1_H2_R1
import Mathlib

-- Step oeis-a364608.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a364608.R1.H2.R1
-- Credit: @mattdax
-- H1 := ∀ n : ℕ, 1000 ≤ n → n ≤ 1300 → (¬ ∃ m : ℕ, 2 * n + 1 = 2 ^ m - 1) → ∃ k : ℕ, 1 ≤ k ∧ (Nat.digits 2 ((2 * n + 1) ^ k)).count 0 = (Nat.digits 2 ((2 * n + 1) ^ k)).count 1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/157687 (via LTS Wiki)
-- Credit: @shakayami for score, runL and their correctness proofs.
-- The new table also certifies the excluded index 1023, with exponent 2.
namespace MoreBalancedPowers

/-- Does `x` have `z` more ones than zeros compensated, i.e. `z + #zeros = o + #ones`? -/
private def score : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, z, o => (x == 0) && (z == o)
  | f + 1, x, z, o =>
    if x = 0 then z == o
    else if x % 2 = 0 then score f (x / 2) (z + 1) o
    else score f (x / 2) z (o + 1)

private theorem score_spec (f : ℕ) : ∀ x z o : ℕ, score f x z o = true →
    z + (Nat.digits 2 x).count 0 = o + (Nat.digits 2 x).count 1 := by
  induction f with
  | zero =>
    intro x z o h
    simp only [score, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ f ih =>
    intro x z o h
    rw [score] at h
    by_cases hx : x = 0
    · rw [if_pos hx] at h
      subst hx
      have : z = o := by simpa using h
      simp [this]
    · rw [if_neg hx] at h
      have hd : Nat.digits 2 x = x % 2 :: Nat.digits 2 (x / 2) :=
        Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hx)
      by_cases h2 : x % 2 = 0
      · rw [if_pos h2] at h
        have := ih _ _ _ h
        rw [hd, h2, List.count_cons_self, List.count_cons_of_ne (by decide)]
        omega
      · rw [if_neg h2] at h
        have h1 : x % 2 = 1 := by omega
        have := ih _ _ _ h
        rw [hd, h1, List.count_cons_self, List.count_cons_of_ne (by decide)]
        omega

private def runL (n : ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks => (decide (1 ≤ k) && score 12000 ((2 * n + 1) ^ k) 0 0) && runL (n + 1) ks

private theorem runL_spec (l : List ℕ) : ∀ a : ℕ, runL a l = true → ∀ n : ℕ, a ≤ n →
    n < a + l.length → ∃ k : ℕ, 1 ≤ k ∧
      (Nat.digits 2 ((2 * n + 1) ^ k)).count 0 = (Nat.digits 2 ((2 * n + 1) ^ k)).count 1 := by
  induction l with
  | nil => intro a _ n lo hi; simp at hi; omega
  | cons k ks ih =>
    intro a h n lo hi
    simp only [runL, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases e : n = a
    · subst e
      have := score_spec _ _ _ _ h.1.2
      exact ⟨k, h.1.1, by omega⟩
    · refine ih (a + 1) h.2 n (by omega) ?_
      simp only [List.length_cons] at hi
      omega

private def table0 : List ℕ := [490, 340, 22, 53, 4, 86, 6, 34, 2, 12, 6, 8, 6, 36, 97, 22, 2, 50, 18, 66, 2, 38, 2, 2, 39, 33, 111, 17, 3, 31, 15, 65, 173, 3, 19, 21, 11, 70, 5, 1, 17, 31, 15, 13, 9, 7, 27, 1, 369, 42]

set_option maxRecDepth 32768 in
private theorem ok0 : runL 1000 table0 = true := by decide +kernel

private def table1 : List ℕ := [9, 1, 32, 1, 1, 17, 51, 26, 19, 3, 3, 13, 142, 1, 45, 13, 228, 1, 67, 1, 1, 63, 80, 116, 43, 1, 78, 1, 1, 9, 11, 1, 1, 27, 1, 3, 3, 20, 3, 3, 9, 12, 71, 36, 31, 1, 14, 50, 3, 1]

set_option maxRecDepth 32768 in
private theorem ok1 : runL 1050 table1 = true := by decide +kernel

private def table2 : List ℕ := [5, 1, 1, 149, 3, 5, 7, 1, 5, 1, 1, 25, 5, 1, 1, 7, 1, 19, 5, 19, 53, 14, 14, 1, 5, 1, 1, 98, 3, 1, 1, 169, 1, 3, 38, 144, 17, 1, 1, 17, 1, 10, 91, 50, 1, 60, 17, 149, 12, 18]

set_option maxRecDepth 32768 in
private theorem ok2 : runL 1100 table2 = true := by decide +kernel

private def table3 : List ℕ := [41, 20, 3, 114, 6, 10, 333, 6, 149, 1, 20, 5, 11, 1, 106, 1, 1, 25, 40, 38, 5, 1, 35, 1, 1, 26, 76, 1, 1, 88, 1, 33, 3, 11, 79, 29, 6, 1, 21, 1, 1, 72, 57, 1, 1, 14, 1, 50, 3, 138]

set_option maxRecDepth 32768 in
private theorem ok3 : runL 1150 table3 = true := by decide +kernel

private def table4 : List ℕ := [11, 1, 1, 8, 1, 3, 651, 90, 1, 22, 6, 9, 8, 56, 513, 70, 40, 8, 17, 1, 9, 1, 1, 12, 60, 1, 1, 63, 1, 4, 31, 279, 4, 1, 1, 69, 1, 14, 4, 294, 1, 23, 3, 89, 4, 92, 14, 6, 23, 1]

set_option maxRecDepth 32768 in
private theorem ok4 : runL 1200 table4 = true := by decide +kernel

private def table5 : List ℕ := [1, 18, 1, 15, 9, 34, 1, 32, 49, 64, 100, 3, 4, 216, 1, 67, 6, 4, 4, 6, 7, 56, 4, 126, 7, 62, 10, 56, 10, 15, 27, 24, 19, 33, 3, 46, 66, 1, 25, 36, 325, 1, 4, 1, 1, 52, 7, 4, 61, 1]

set_option maxRecDepth 32768 in
private theorem ok5 : runL 1250 table5 = true := by decide +kernel

private def table6 : List ℕ := [59]

set_option maxRecDepth 32768 in
private theorem ok6 : runL 1300 table6 = true := by decide +kernel

private theorem interval (n : ℕ) (hl : 1000 ≤ n) (hu : n ≤ 1300) : ∃ k : ℕ, 1 ≤ k ∧ (Nat.digits 2 ((2 * n + 1) ^ k)).count 0 = (Nat.digits 2 ((2 * n + 1) ^ k)).count 1 := by
  by_cases h0 : n < 1050
  · exact runL_spec table0 1000 ok0 n (by omega)
      (by rw [show table0.length = 50 from rfl]; omega)
  by_cases h1 : n < 1100
  · exact runL_spec table1 1050 ok1 n (by omega)
      (by rw [show table1.length = 50 from rfl]; omega)
  by_cases h2 : n < 1150
  · exact runL_spec table2 1100 ok2 n (by omega)
      (by rw [show table2.length = 50 from rfl]; omega)
  by_cases h3 : n < 1200
  · exact runL_spec table3 1150 ok3 n (by omega)
      (by rw [show table3.length = 50 from rfl]; omega)
  by_cases h4 : n < 1250
  · exact runL_spec table4 1200 ok4 n (by omega)
      (by rw [show table4.length = 50 from rfl]; omega)
  by_cases h5 : n < 1300
  · exact runL_spec table5 1250 ok5 n (by omega)
      (by rw [show table5.length = 50 from rfl]; omega)
  exact runL_spec table6 1300 ok6 n (by omega)
      (by rw [show table6.length = 1 from rfl]; omega)

end MoreBalancedPowers

theorem OMA.solution : OMA.R_oeis_a364608_R1_H2_R1.H1 := by
  intro n hl hu _
  exact MoreBalancedPowers.interval n hl hu
