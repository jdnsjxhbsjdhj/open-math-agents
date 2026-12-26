import OMAReductions.R_oeis_a248004_R1
import Mathlib

/-! Threshold split for H1 of oeis-a248004.R1 at n = 12, by explicit m and nth-prime certificates. -/

namespace OMA.R_oeis_a248004_R1_H1_R1

open OMA.S_oeis_a248004

private lemma nth_5 : Nat.nth Nat.Prime 2 = 5 := by
  rw [show (2 : ℕ) = Nat.count Nat.Prime 5 by set_option maxRecDepth 100000 in decide]
  exact Nat.nth_count (by norm_num : Nat.Prime 5)
private lemma nth_17 : Nat.nth Nat.Prime 6 = 17 := by
  rw [show (6 : ℕ) = Nat.count Nat.Prime 17 by set_option maxRecDepth 100000 in decide]
  exact Nat.nth_count (by norm_num : Nat.Prime 17)
private lemma nth_19 : Nat.nth Nat.Prime 7 = 19 := by
  rw [show (7 : ℕ) = Nat.count Nat.Prime 19 by set_option maxRecDepth 100000 in decide]
  exact Nat.nth_count (by norm_num : Nat.Prime 19)
private lemma nth_29 : Nat.nth Nat.Prime 9 = 29 := by
  rw [show (9 : ℕ) = Nat.count Nat.Prime 29 by set_option maxRecDepth 100000 in decide]
  exact Nat.nth_count (by norm_num : Nat.Prime 29)
private lemma nth_79 : Nat.nth Nat.Prime 21 = 79 := by
  rw [show (21 : ℕ) = Nat.count Nat.Prime 79 by set_option maxRecDepth 100000 in decide]
  exact Nat.nth_count (by norm_num : Nat.Prime 79)
private lemma nth_151 : Nat.nth Nat.Prime 35 = 151 := by
  rw [show (35 : ℕ) = Nat.count Nat.Prime 151 by set_option maxRecDepth 100000 in decide]
  exact Nat.nth_count (by norm_num : Nat.Prime 151)
private lemma nth_197 : Nat.nth Nat.Prime 44 = 197 := by
  rw [show (44 : ℕ) = Nat.count Nat.Prime 197 by set_option maxRecDepth 100000 in decide]
  exact Nat.nth_count (by norm_num : Nat.Prime 197)
private lemma nth_463 : Nat.nth Nat.Prime 89 = 463 := by
  rw [show (89 : ℕ) = Nat.count Nat.Prime 463 by set_option maxRecDepth 100000 in decide]
  exact Nat.nth_count (by norm_num : Nat.Prime 463)
private lemma nth_541 : Nat.nth Nat.Prime 99 = 541 := by
  rw [show (99 : ℕ) = Nat.count Nat.Prime 541 by set_option maxRecDepth 100000 in decide]
  exact Nat.nth_count (by norm_num : Nat.Prime 541)

private theorem ex_3 : ∃ m : ℕ, 0 < m ∧ m ≤ 3 * (3 - 1) / 2 ∧ prime (m * 3) ≡ 1 [MOD m + 3] := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hp : prime (1 * 3) = 5 := by
    unfold prime
    rw [show 1 * 3 - 1 = 2 by norm_num]
    exact nth_5
  rw [hp]
  decide
private theorem ex_4 : ∃ m : ℕ, 0 < m ∧ m ≤ 4 * (4 - 1) / 2 ∧ prime (m * 4) ≡ 1 [MOD m + 4] := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hp : prime (2 * 4) = 19 := by
    unfold prime
    rw [show 2 * 4 - 1 = 7 by norm_num]
    exact nth_19
  rw [hp]
  decide
private theorem ex_5 : ∃ m : ℕ, 0 < m ∧ m ≤ 5 * (5 - 1) / 2 ∧ prime (m * 5) ≡ 1 [MOD m + 5] := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hp : prime (2 * 5) = 29 := by
    unfold prime
    rw [show 2 * 5 - 1 = 9 by norm_num]
    exact nth_29
  rw [hp]
  decide
private theorem ex_6 : ∃ m : ℕ, 0 < m ∧ m ≤ 6 * (6 - 1) / 2 ∧ prime (m * 6) ≡ 1 [MOD m + 6] := by
  refine ⟨15, by norm_num, by norm_num, ?_⟩
  have hp : prime (15 * 6) = 463 := by
    unfold prime
    rw [show 15 * 6 - 1 = 89 by norm_num]
    exact nth_463
  rw [hp]
  decide
private theorem ex_7 : ∃ m : ℕ, 0 < m ∧ m ≤ 7 * (7 - 1) / 2 ∧ prime (m * 7) ≡ 1 [MOD m + 7] := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hp : prime (1 * 7) = 17 := by
    unfold prime
    rw [show 1 * 7 - 1 = 6 by norm_num]
    exact nth_17
  rw [hp]
  decide
private theorem ex_8 : ∃ m : ℕ, 0 < m ∧ m ≤ 8 * (8 - 1) / 2 ∧ prime (m * 8) ≡ 1 [MOD m + 8] := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hp : prime (1 * 8) = 19 := by
    unfold prime
    rw [show 1 * 8 - 1 = 7 by norm_num]
    exact nth_19
  rw [hp]
  decide
private theorem ex_9 : ∃ m : ℕ, 0 < m ∧ m ≤ 9 * (9 - 1) / 2 ∧ prime (m * 9) ≡ 1 [MOD m + 9] := by
  refine ⟨5, by norm_num, by norm_num, ?_⟩
  have hp : prime (5 * 9) = 197 := by
    unfold prime
    rw [show 5 * 9 - 1 = 44 by norm_num]
    exact nth_197
  rw [hp]
  decide
private theorem ex_10 : ∃ m : ℕ, 0 < m ∧ m ≤ 10 * (10 - 1) / 2 ∧ prime (m * 10) ≡ 1 [MOD m + 10] := by
  refine ⟨10, by norm_num, by norm_num, ?_⟩
  have hp : prime (10 * 10) = 541 := by
    unfold prime
    rw [show 10 * 10 - 1 = 99 by norm_num]
    exact nth_541
  rw [hp]
  decide
private theorem ex_11 : ∃ m : ℕ, 0 < m ∧ m ≤ 11 * (11 - 1) / 2 ∧ prime (m * 11) ≡ 1 [MOD m + 11] := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hp : prime (2 * 11) = 79 := by
    unfold prime
    rw [show 2 * 11 - 1 = 21 by norm_num]
    exact nth_79
  rw [hp]
  decide
private theorem ex_12 : ∃ m : ℕ, 0 < m ∧ m ≤ 12 * (12 - 1) / 2 ∧ prime (m * 12) ≡ 1 [MOD m + 12] := by
  refine ⟨3, by norm_num, by norm_num, ?_⟩
  have hp : prime (3 * 12) = 151 := by
    unfold prime
    rw [show 3 * 12 - 1 = 35 by norm_num]
    exact nth_151
  rw [hp]
  decide

def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 12 → ∃ m : ℕ, 0 < m ∧ m ≤ n * (n - 1) / 2 ∧ prime (m * n) ≡ 1 [MOD m + n]

def H2 : Prop := ∀ n : ℕ, 12 < n → ∃ m : ℕ, 0 < m ∧ m ≤ n * (n - 1) / 2 ∧ prime (m * n) ≡ 1 [MOD m + n]

theorem H1_holds : H1 := by
  intro n hlo hhi
  interval_cases n
  · exact ex_3
  · exact ex_4
  · exact ex_5
  · exact ex_6
  · exact ex_7
  · exact ex_8
  · exact ex_9
  · exact ex_10
  · exact ex_11
  · exact ex_12

theorem main : H1 → H2 → OMA.R_oeis_a248004_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 12
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a248004_R1_H1_R1
