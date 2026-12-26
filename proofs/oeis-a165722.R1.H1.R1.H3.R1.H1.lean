import OMAReductions.R_oeis_a165722_R1_H1_R1_H3_R1

-- Step oeis-a165722.R1.H1.R1.H3.R1.H1: each k in (1200, 2200] checked by evaluating the digit sum in the kernel.

set_option maxRecDepth 100000 in
private theorem block0 (k : ℕ) (h1 : 1201 ≤ k) (h2 : k ≤ 1300) :
    (Nat.digits 10 ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))).sum ≤ 3 * k - 3 * k / 2 := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem block1 (k : ℕ) (h1 : 1301 ≤ k) (h2 : k ≤ 1400) :
    (Nat.digits 10 ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))).sum ≤ 3 * k - 3 * k / 2 := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem block2 (k : ℕ) (h1 : 1401 ≤ k) (h2 : k ≤ 1500) :
    (Nat.digits 10 ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))).sum ≤ 3 * k - 3 * k / 2 := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem block3 (k : ℕ) (h1 : 1501 ≤ k) (h2 : k ≤ 1600) :
    (Nat.digits 10 ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))).sum ≤ 3 * k - 3 * k / 2 := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem block4 (k : ℕ) (h1 : 1601 ≤ k) (h2 : k ≤ 1700) :
    (Nat.digits 10 ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))).sum ≤ 3 * k - 3 * k / 2 := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem block5 (k : ℕ) (h1 : 1701 ≤ k) (h2 : k ≤ 1800) :
    (Nat.digits 10 ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))).sum ≤ 3 * k - 3 * k / 2 := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem block6 (k : ℕ) (h1 : 1801 ≤ k) (h2 : k ≤ 1900) :
    (Nat.digits 10 ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))).sum ≤ 3 * k - 3 * k / 2 := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem block7 (k : ℕ) (h1 : 1901 ≤ k) (h2 : k ≤ 2000) :
    (Nat.digits 10 ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))).sum ≤ 3 * k - 3 * k / 2 := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem block8 (k : ℕ) (h1 : 2001 ≤ k) (h2 : k ≤ 2100) :
    (Nat.digits 10 ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))).sum ≤ 3 * k - 3 * k / 2 := by
  interval_cases k <;> decide +kernel

set_option maxRecDepth 100000 in
private theorem block9 (k : ℕ) (h1 : 2101 ≤ k) (h2 : k ≤ 2200) :
    (Nat.digits 10 ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))).sum ≤ 3 * k - 3 * k / 2 := by
  interval_cases k <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a165722_R1_H1_R1_H3_R1.H1 := by
  intro k h1 h2
  by_cases b0 : k ≤ 1300
  · exact block0 k (by omega) b0
  by_cases b1 : k ≤ 1400
  · exact block1 k (by omega) b1
  by_cases b2 : k ≤ 1500
  · exact block2 k (by omega) b2
  by_cases b3 : k ≤ 1600
  · exact block3 k (by omega) b3
  by_cases b4 : k ≤ 1700
  · exact block4 k (by omega) b4
  by_cases b5 : k ≤ 1800
  · exact block5 k (by omega) b5
  by_cases b6 : k ≤ 1900
  · exact block6 k (by omega) b6
  by_cases b7 : k ≤ 2000
  · exact block7 k (by omega) b7
  by_cases b8 : k ≤ 2100
  · exact block8 k (by omega) b8
  exact block9 k (by omega) h2
