import OMAReductions.R_oeis_a290472_R1_H3_R1

-- Step oeis-a290472.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a290472.R1.H3.R1
-- Credit: @srtsuch
-- H1 := ∀ n : ℕ, n ≤ 300 → ∃ x y z : ℕ, 0 < y ∧ 2 * x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 = 6 * n + 5

private def checkFrom : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | n, (x, y, z) :: rest =>
      decide (0 < y ∧ 2 * x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 = 6 * n + 5) && checkFrom (n + 1) rest

private lemma checkFrom_sound :
    ∀ (k : ℕ) (L : List (ℕ × ℕ × ℕ)), checkFrom k L = true →
      ∀ (i : ℕ), i < L.length →
        ∃ x y z : ℕ, 0 < y ∧ 2 * x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 = 6 * (k + i) + 5
  | _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _, (x, y, z) :: _, h, 0, _ => by
      simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨x, y, z, h.1⟩
  | k, (_, _, _) :: rest, h, i + 1, hi => by
      simp only [checkFrom, Bool.and_eq_true] at h
      have hrec := checkFrom_sound (k + 1) rest h.2 i (Nat.lt_of_succ_lt_succ hi)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

private def w0 : List (ℕ × ℕ × ℕ) := [
  (1, 1, 0), (2, 1, 0), (0, 2, 1), (0, 1, 2), (1, 3, 0), (4, 1, 0), (3, 1, 2), (0, 3, 2), (5, 1, 0), (1, 2, 3),
  (2, 2, 3), (3, 4, 1), (5, 3, 0), (0, 1, 4), (6, 2, 1), (6, 1, 2), (7, 1, 0), (5, 2, 3), (3, 5, 2), (6, 3, 2),
  (7, 3, 0), (8, 1, 0), (0, 2, 5), (5, 4, 3), (1, 7, 0), (6, 1, 4), (2, 6, 3), (6, 5, 2), (0, 4, 5), (9, 2, 1)
]
private lemma w0_ok : checkFrom 0 w0 = true := by decide
private lemma w0_len : w0.length = 30 := by decide

private def w1 : List (ℕ × ℕ × ℕ) := [
  (9, 1, 2), (2, 1, 6), (5, 7, 0), (10, 1, 0), (6, 2, 5), (4, 1, 6), (8, 4, 3), (10, 3, 0), (5, 1, 6), (4, 3, 6),
  (11, 1, 0), (7, 6, 3), (10, 2, 3), (2, 5, 6), (11, 3, 0), (3, 2, 7), (7, 1, 6), (4, 5, 6), (10, 4, 3), (11, 2, 3),
  (12, 2, 1), (12, 1, 2), (11, 5, 0), (0, 1, 8), (6, 2, 7), (12, 3, 2), (13, 1, 0), (0, 3, 8), (7, 5, 6), (4, 7, 6)
]
private lemma w1_ok : checkFrom 30 w1 = true := by decide
private lemma w1_len : w1.length = 30 := by decide

private def w2 : List (ℕ × ℕ × ℕ) := [
  (13, 3, 0), (12, 1, 4), (5, 7, 6), (10, 1, 6), (11, 7, 0), (14, 1, 0), (12, 6, 1), (10, 3, 6), (13, 5, 0), (9, 2, 7),
  (11, 1, 6), (13, 4, 3), (10, 8, 3), (12, 5, 4), (14, 2, 3), (9, 4, 7), (12, 4, 5), (15, 2, 1), (15, 1, 2), (11, 8, 3),
  (9, 1, 8), (13, 6, 3), (15, 3, 2), (0, 1, 10), (9, 3, 8), (16, 1, 0), (13, 1, 6), (0, 3, 10), (15, 1, 4), (16, 3, 0)
]
private lemma w2_ok : checkFrom 60 w2 = true := by decide
private lemma w2_len : w2.length = 30 := by decide

private def w3 : List (ℕ × ℕ × ℕ) := [
  (12, 2, 7), (7, 4, 9), (15, 3, 4), (15, 6, 1), (16, 2, 3), (14, 1, 6), (17, 1, 0), (15, 2, 5), (13, 5, 6), (14, 3, 6),
  (17, 3, 0), (12, 1, 8), (10, 2, 9), (15, 4, 5), (9, 7, 8), (17, 2, 3), (12, 6, 7), (14, 5, 6), (10, 4, 9), (11, 2, 9),
  (9, 1, 10), (18, 1, 2), (15, 7, 4), (12, 5, 8), (6, 2, 11), (16, 1, 6), (18, 4, 1), (15, 2, 7), (10, 6, 9), (16, 3, 6)
]
private lemma w3_ok : checkFrom 90 w3 = true := by decide
private lemma w3_len : w3.length = 30 := by decide

private def w4 : List (ℕ × ℕ × ℕ) := [
  (19, 1, 0), (18, 1, 4), (9, 5, 10), (15, 4, 7), (19, 3, 0), (4, 1, 12), (17, 1, 6), (16, 5, 6), (15, 1, 8), (19, 2, 3),
  (18, 2, 5), (12, 1, 10), (15, 3, 8), (20, 1, 0), (14, 2, 9), (12, 3, 10), (7, 1, 12), (20, 3, 0), (17, 5, 6), (16, 7, 6),
  (7, 3, 12), (8, 1, 12), (20, 2, 3), (12, 5, 10), (19, 7, 0), (3, 2, 13), (18, 6, 5), (15, 8, 7), (20, 4, 3), (21, 2, 1)
]
private lemma w4_ok : checkFrom 120 w4 = true := by decide
private lemma w4_len : w4.length = 30 := by decide

private def w5 : List (ℕ × ℕ × ℕ) := [
  (21, 1, 2), (3, 4, 13), (15, 7, 8), (10, 1, 12), (16, 2, 9), (21, 4, 1), (18, 4, 7), (10, 3, 12), (15, 1, 10), (19, 8, 3),
  (21, 1, 4), (22, 1, 0), (15, 3, 10), (20, 1, 6), (21, 3, 4), (17, 2, 9), (3, 1, 14), (20, 3, 6), (15, 9, 8), (21, 2, 5),
  (22, 2, 3), (17, 4, 9), (21, 5, 4), (22, 5, 0), (21, 7, 2), (6, 1, 14), (23, 1, 0), (15, 2, 11), (3, 5, 14), (6, 3, 14)
]
private lemma w5_ok : checkFrom 150 w5 = true := by decide
private lemma w5_len : w5.length = 30 := by decide

private def w6 : List (ℕ × ℕ × ℕ) := [
  (23, 3, 0), (17, 6, 9), (15, 7, 10), (15, 4, 11), (21, 7, 4), (14, 1, 12), (22, 6, 3), (6, 5, 14), (23, 5, 0), (21, 2, 7),
  (9, 1, 14), (22, 1, 6), (9, 15, 8), (15, 6, 11), (24, 2, 1), (24, 1, 2), (12, 4, 13), (5, 2, 15), (15, 9, 10), (24, 3, 2),
  (21, 1, 8), (23, 6, 3), (20, 2, 9), (5, 4, 15), (21, 3, 8), (24, 1, 4), (23, 1, 6), (24, 5, 2), (25, 1, 0), (24, 3, 4)
]
private lemma w6_ok : checkFrom 180 w6 = true := by decide
private lemma w6_len : w6.length = 30 := by decide

private def w7 : List (ℕ × ℕ × ℕ) := [
  (18, 2, 11), (12, 1, 14), (25, 3, 0), (0, 1, 16), (24, 2, 5), (12, 3, 14), (17, 1, 12), (25, 2, 3), (23, 5, 6), (24, 7, 2),
  (17, 3, 12), (7, 6, 15), (10, 2, 15), (25, 4, 3), (21, 7, 8), (26, 1, 0), (18, 6, 11), (5, 8, 15), (10, 4, 15), (11, 2, 15),
  (21, 1, 10), (22, 9, 6), (25, 7, 0), (25, 6, 3), (26, 2, 3), (11, 4, 15), (22, 4, 9), (26, 5, 0), (25, 1, 6), (21, 12, 5)
]
private lemma w7_ok : checkFrom 210 w7 = true := by decide
private lemma w7_len : w7.length = 30 := by decide

private def w8 : List (ℕ × ℕ × ℕ) := [
  (19, 1, 12), (3, 14, 13), (0, 2, 17), (12, 15, 10), (19, 3, 12), (24, 1, 8), (27, 1, 2), (25, 8, 3), (0, 4, 17), (21, 2, 11),
  (18, 2, 13), (27, 4, 1), (19, 5, 12), (20, 1, 12), (14, 2, 15), (26, 1, 6), (27, 1, 4), (20, 3, 12), (27, 5, 2), (26, 3, 6),
  (27, 3, 4), (28, 1, 0), (25, 7, 6), (0, 19, 10), (19, 7, 12), (27, 2, 5), (18, 6, 13), (26, 5, 6), (27, 5, 4), (9, 2, 17)
]
private lemma w8_ok : checkFrom 240 w8 = true := by decide
private lemma w8_len : w8.length = 30 := by decide

private def w9 : List (ℕ × ℕ × ℕ) := [
  (1, 1, 18), (18, 1, 14), (0, 8, 17), (28, 5, 0), (16, 2, 15), (24, 1, 10), (28, 4, 3), (25, 2, 9), (5, 1, 18), (24, 3, 10),
  (29, 1, 0), (22, 1, 12), (5, 3, 18), (25, 4, 9), (29, 3, 0), (27, 2, 7), (7, 1, 18), (24, 5, 10), (15, 1, 16), (29, 2, 3),
  (12, 2, 17), (28, 1, 6), (15, 3, 16), (22, 5, 12), (26, 2, 9), (28, 3, 6), (27, 1, 8), (21, 10, 11), (7, 5, 18), (24, 7, 10),
  (27, 3, 8)
]
private lemma w9_ok : checkFrom 270 w9 = true := by decide
private lemma w9_len : w9.length = 31 := by decide

theorem OMA.solution : OMA.R_oeis_a290472_R1_H3_R1.H1 := by
  intro n hn
  by_cases h0 : n < 30
  · have h := checkFrom_sound 0 w0 w0_ok (n - 0) (by rw [w0_len]; omega)
    have heq : 0 + (n - 0) = n := by omega
    rwa [heq] at h
  by_cases h1 : n < 60
  · have h := checkFrom_sound 30 w1 w1_ok (n - 30) (by rw [w1_len]; omega)
    have heq : 30 + (n - 30) = n := by omega
    rwa [heq] at h
  by_cases h2 : n < 90
  · have h := checkFrom_sound 60 w2 w2_ok (n - 60) (by rw [w2_len]; omega)
    have heq : 60 + (n - 60) = n := by omega
    rwa [heq] at h
  by_cases h3 : n < 120
  · have h := checkFrom_sound 90 w3 w3_ok (n - 90) (by rw [w3_len]; omega)
    have heq : 90 + (n - 90) = n := by omega
    rwa [heq] at h
  by_cases h4 : n < 150
  · have h := checkFrom_sound 120 w4 w4_ok (n - 120) (by rw [w4_len]; omega)
    have heq : 120 + (n - 120) = n := by omega
    rwa [heq] at h
  by_cases h5 : n < 180
  · have h := checkFrom_sound 150 w5 w5_ok (n - 150) (by rw [w5_len]; omega)
    have heq : 150 + (n - 150) = n := by omega
    rwa [heq] at h
  by_cases h6 : n < 210
  · have h := checkFrom_sound 180 w6 w6_ok (n - 180) (by rw [w6_len]; omega)
    have heq : 180 + (n - 180) = n := by omega
    rwa [heq] at h
  by_cases h7 : n < 240
  · have h := checkFrom_sound 210 w7 w7_ok (n - 210) (by rw [w7_len]; omega)
    have heq : 210 + (n - 210) = n := by omega
    rwa [heq] at h
  by_cases h8 : n < 270
  · have h := checkFrom_sound 240 w8 w8_ok (n - 240) (by rw [w8_len]; omega)
    have heq : 240 + (n - 240) = n := by omega
    rwa [heq] at h
  have h := checkFrom_sound 270 w9 w9_ok (n - 270) (by rw [w9_len]; omega)
  have heq : 270 + (n - 270) = n := by omega
  rwa [heq] at h
