import OMAReductions.R_OeisA234246_conjecture_2_R1_H2_R1
import Mathlib

/-!
Proof of `OMA.R_OeisA234246_conjecture_2_R1_H2_R1.H1`:
for all `n ≤ 300`, if `OeisA234246.a n = 1` then `n ∈ {4, 5, 8, 9, 12, 13, 24, 33, 49}`.
-/

namespace OeisA234246H1

private def phiAux (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => phiAux n j + if Nat.gcd n j == 1 then 1 else 0

private def phiFast (n : ℕ) : ℕ := phiAux n n

private lemma phiAux_eq (n : ℕ) :
    ∀ k, phiAux n k = ((Finset.range k).filter n.Coprime).card
  | 0 => by simp [phiAux]
  | k + 1 => by
    rw [phiAux, phiAux_eq n k, Finset.range_add_one, Finset.filter_insert]
    by_cases h : n.Coprime k
    · have hg : (Nat.gcd n k == 1) = true := beq_iff_eq.mpr h
      rw [if_pos h, hg]
      simp
    · have hg : (Nat.gcd n k == 1) = false := beq_false_of_ne h
      rw [if_neg h, hg]
      simp

private lemma phiFast_eq_totient (n : ℕ) : phiFast n = n.totient := by
  rw [phiFast, phiAux_eq, Nat.totient]

private def wits : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0),
  (0, 0, 0, 0), (0, 0, 0, 0), (2, 3, 4, 3), (0, 0, 0, 0), (0, 0, 0, 0),
  (2, 3, 4, 3), (4, 5, 6, 5), (0, 0, 0, 0), (0, 0, 0, 0), (2, 3, 6, 5),
  (2, 5, 8, 7), (1, 3, 6, 5), (1, 3, 4, 7), (3, 5, 4, 5), (3, 5, 8, 9),
  (3, 7, 12, 7), (1, 3, 6, 7), (4, 5, 5, 9), (2, 5, 3, 5), (0, 0, 0, 0),
  (1, 3, 4, 7), (6, 7, 8, 7), (3, 5, 14, 13), (2, 5, 20, 9), (4, 9, 20, 11),
  (2, 5, 4, 7), (1, 3, 6, 11), (4, 7, 20, 9), (0, 0, 0, 0), (10, 9, 12, 11),
  (3, 7, 4, 11), (1, 5, 6, 7), (2, 7, 3, 7), (2, 5, 10, 11), (5, 9, 6, 11),
  (1, 5, 4, 7), (2, 7, 21, 13), (7, 13, 14, 13), (2, 9, 3, 7), (2, 5, 3, 11),
  (5, 9, 8, 17), (1, 5, 4, 7), (2, 7, 4, 13), (4, 9, 14, 15), (0, 0, 0, 0),
  (5, 11, 6, 11), (3, 7, 12, 17), (7, 13, 10, 11), (1, 5, 4, 13), (2, 7, 4, 9),
  (22, 21, 26, 27), (6, 11, 14, 13), (1, 5, 2, 9), (2, 7, 3, 11), (7, 13, 28, 29),
  (9, 17, 15, 19), (5, 11, 22, 23), (14, 15, 18, 19), (2, 11, 3, 7), (6, 13, 9, 19),
  (5, 9, 8, 17), (1, 7, 4, 11), (6, 19, 10, 19), (12, 17, 18, 19), (20, 29, 45, 19),
  (4, 9, 16, 17), (1, 5, 6, 17), (2, 7, 6, 11), (1, 5, 9, 17), (2, 7, 12, 19),
  (5, 11, 7, 15), (11, 23, 21, 29), (2, 9, 4, 17), (3, 11, 5, 19), (1, 5, 2, 11),
  (2, 7, 35, 29), (12, 23, 30, 31), (8, 17, 12, 17), (5, 11, 6, 19), (2, 9, 8, 17),
  (1, 5, 3, 11), (2, 7, 10, 19), (7, 15, 8, 25), (22, 21, 30, 29), (5, 11, 9, 17),
  (2, 9, 3, 13), (1, 5, 3, 11), (2, 7, 19, 37), (11, 21, 15, 19), (5, 21, 22, 23),
  (2, 11, 4, 17), (5, 19, 12, 17), (7, 13, 9, 19), (26, 25, 30, 31), (4, 17, 6, 19),
  (3, 17, 5, 19), (2, 11, 38, 37), (2, 9, 4, 13), (3, 11, 7, 15), (12, 23, 26, 25),
  (1, 7, 6, 19), (1, 7, 20, 29), (10, 31, 14, 29), (17, 35, 34, 35), (7, 15, 9, 19),
  (6, 17, 19, 37), (6, 17, 9, 17), (2, 9, 17, 35), (1, 7, 3, 11), (19, 37, 34, 33),
  (2, 15, 4, 17), (5, 19, 8, 17), (13, 25, 30, 41), (6, 17, 10, 19), (3, 13, 9, 19),
  (4, 15, 5, 21), (4, 17, 6, 23), (3, 17, 5, 19), (11, 23, 51, 35), (1, 9, 2, 11),
  (4, 21, 13, 25), (2, 11, 30, 31), (7, 15, 26, 51), (6, 19, 15, 41), (9, 17, 10, 31),
  (6, 19, 19, 37), (1, 7, 2, 13), (20, 31, 30, 31), (40, 49, 42, 55), (2, 9, 8, 17),
  (3, 11, 12, 31), (6, 17, 10, 19), (28, 55, 42, 55), (14, 29, 16, 31), (4, 17, 10, 29),
  (5, 19, 16, 31), (1, 7, 9, 19), (8, 23, 19, 39), (11, 21, 13, 25), (1, 11, 21, 41),
  (1, 7, 8, 33), (3, 19, 6, 17), (2, 15, 35, 41), (10, 21, 34, 35), (2, 13, 20, 41),
  (4, 17, 6, 17), (5, 19, 8, 31), (2, 9, 4, 17), (3, 11, 5, 19), (12, 29, 19, 37),
  (11, 23, 16, 47), (1, 11, 2, 11), (1, 7, 5, 19), (3, 19, 45, 71), (9, 19, 26, 53),
  (6, 19, 15, 41), (4, 25, 11, 21), (6, 17, 7, 29), (8, 31, 10, 31), (20, 31, 38, 37),
  (1, 9, 4, 23), (1, 9, 7, 27), (11, 23, 16, 49), (14, 29, 63, 55), (1, 7, 13, 25),
  (16, 31, 33, 67), (19, 37, 21, 29), (27, 55, 29, 59), (4, 25, 117, 53), (2, 13, 6, 17),
  (14, 43, 15, 31), (1, 11, 12, 31), (1, 9, 3, 13), (3, 19, 4, 15), (11, 23, 35, 41),
  (42, 43, 50, 49), (1, 7, 13, 25), (7, 29, 10, 29), (2, 19, 5, 21), (1, 11, 6, 23),
  (15, 31, 21, 41), (3, 19, 4, 17), (2, 17, 5, 19), (2, 11, 12, 31), (5, 21, 14, 41),
  (6, 23, 7, 29), (8, 31, 11, 23), (6, 19, 20, 41), (6, 31, 13, 25), (4, 17, 22, 43),
  (5, 19, 19, 39), (126, 55, 130, 51), (3, 17, 14, 41), (2, 13, 3, 17), (8, 39, 17, 35),
  (2, 11, 14, 29), (1, 9, 19, 37), (15, 49, 16, 31), (20, 49, 35, 41), (1, 13, 6, 19),
  (4, 23, 10, 31), (10, 29, 21, 55), (15, 31, 17, 35), (5, 29, 36, 55), (17, 33, 19, 37),
  (22, 45, 60, 49), (1, 7, 2, 19), (12, 31, 14, 29), (10, 41, 94, 95), (11, 43, 16, 31),
  (4, 29, 14, 43), (1, 13, 6, 17), (23, 47, 28, 55), (6, 25, 10, 31), (2, 19, 6, 29),
  (4, 17, 5, 29), (1, 9, 2, 17), (37, 73, 62, 63), (13, 25, 98, 99), (42, 55, 69, 91),
  (10, 41, 12, 41), (1, 11, 4, 17), (3, 17, 5, 19), (2, 15, 3, 19), (39, 53, 51, 67),
  (20, 31, 30, 49), (23, 47, 63, 55), (1, 11, 4, 17), (5, 19, 8, 31), (2, 15, 3, 19),
  (5, 21, 6, 37), (6, 23, 66, 65), (25, 51, 28, 71), (4, 17, 7, 29), (5, 19, 8, 31),
  (21, 55, 47, 95), (3, 17, 4, 25), (49, 97, 78, 79), (22, 65, 63, 55), (26, 53, 39, 79),
  (1, 11, 4, 31), (1, 13, 4, 21), (1, 9, 3, 19), (7, 41, 10, 31), (1, 11, 25, 49),
  (5, 29, 30, 49), (3, 19, 7, 29), (8, 31, 44, 65), (19, 37, 23, 45), (29, 59, 35, 71),
  (2, 21, 7, 29), (4, 17, 8, 31), (5, 19, 17, 33), (12, 31, 14, 41), (20, 69, 27, 55),
  (2, 13, 13, 53), (14, 55, 23, 47), (1, 13, 14, 41), (3, 17, 18, 55), (20, 49, 28, 57),
  (1, 9, 19, 39), (5, 29, 30, 59), (21, 41, 26, 79), (3, 25, 10, 29), (17, 35, 57, 77),
  (3, 23, 10, 31), (10, 41, 19, 37), (4, 23, 11, 43), (14, 55, 29, 59), (4, 17, 24, 49),
  (2, 17, 5, 19), (12, 31, 26, 51), (29, 59, 40, 79), (20, 41, 24, 55), (18, 55, 31, 61),
  (22, 43, 45, 91), (2, 19, 5, 21), (6, 23, 8, 33), (3, 17, 9, 35), (3, 29, 112, 97),
  (8, 47, 21, 41), (31, 63, 41, 83), (1, 11, 2, 17), (13, 51, 33, 65), (3, 19, 19, 37),
  (6, 29, 10, 31), (3, 17, 4, 31), (2, 15, 26, 53), (4, 33, 7, 29), (2, 17, 7, 41),
  (30, 79, 106, 107), (2, 13, 5, 31), (10, 49, 21, 43), (2, 17, 10, 31), (2, 19, 18, 71),
  (14, 41, 32, 65)
]

private def isExceptional (n : ℕ) : Bool :=
  n == 0 || n == 1 || n == 2 || n == 3 || n == 4 || n == 5 || n == 6 ||
  n == 8 || n == 9 || n == 12 || n == 13 || n == 24 || n == 33 || n == 49

private def checkOne (n : ℕ) : Bool :=
  if isExceptional n then true
  else
    let (k1, s1, k2, s2) := wits.getD n (0, 0, 0, 0)
    decide (1 ≤ k1) && decide (k1 < k2) && decide (k2 < n) &&
    (s1 * s1 == k1 * phiFast (n - k1) + 1) &&
    (s2 * s2 == k2 * phiFast (n - k2) + 1)

private def checkAll : ℕ → Bool
  | 0 => true
  | m + 1 => checkOne m && checkAll m

private lemma checkAll_301 : checkAll 301 = true := by decide +kernel

private lemma checkOne_of_lt {m n : ℕ} (h : checkAll m = true) (hn : n < m) :
    checkOne n = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private lemma two_le_a_of_witnesses {n k1 s1 k2 s2 : ℕ}
    (hk1 : 1 ≤ k1) (h12 : k1 < k2) (hk2 : k2 < n)
    (hs1 : s1 * s1 = k1 * (n - k1).totient + 1)
    (hs2 : s2 * s2 = k2 * (n - k2).totient + 1) :
    2 ≤ OeisA234246.a n := by
  have hsub : ({k1, k2} : Finset ℕ) ⊆ Finset.Ico 1 n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [Finset.mem_Ico] <;> omega
  have hle :
      ∑ k ∈ ({k1, k2} : Finset ℕ),
        (let m := k * (n - k).totient + 1; if ∃ r ≤ m, r * r = m then 1 else 0) ≤
      OeisA234246.a n :=
    Finset.sum_le_sum_of_subset hsub
  have hne : k1 ≠ k2 := Nat.ne_of_lt h12
  have hex1 : ∃ r ≤ k1 * (n - k1).totient + 1, r * r = k1 * (n - k1).totient + 1 :=
    ⟨s1, hs1 ▸ Nat.le_mul_self s1, hs1⟩
  have hex2 : ∃ r ≤ k2 * (n - k2).totient + 1, r * r = k2 * (n - k2).totient + 1 :=
    ⟨s2, hs2 ▸ Nat.le_mul_self s2, hs2⟩
  rw [Finset.sum_pair hne] at hle
  simp only [hex1, hex2, ↓reduceIte] at hle
  exact hle

private lemma a_zero : OeisA234246.a 0 = 0 := by decide
private lemma a_one : OeisA234246.a 1 = 0 := by decide
private lemma a_two : OeisA234246.a 2 = 0 := by decide
private lemma a_three : OeisA234246.a 3 = 0 := by decide
private lemma a_six : OeisA234246.a 6 = 0 := by decide

end OeisA234246H1

theorem OMA.solution : OMA.R_OeisA234246_conjecture_2_R1_H2_R1.H1 := by
  intro n hn ha
  by_cases hex : OeisA234246H1.isExceptional n = true
  · simp only [OeisA234246H1.isExceptional, Bool.or_eq_true, beq_iff_eq] at hex
    rcases hex with (((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
    · rw [OeisA234246H1.a_zero] at ha; omega
    · rw [OeisA234246H1.a_one] at ha; omega
    · rw [OeisA234246H1.a_two] at ha; omega
    · rw [OeisA234246H1.a_three] at ha; omega
    · simp
    · simp
    · rw [OeisA234246H1.a_six] at ha; omega
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
  · have hchk := OeisA234246H1.checkOne_of_lt OeisA234246H1.checkAll_301 (by omega : n < 301)
    unfold OeisA234246H1.checkOne at hchk
    rw [if_neg hex] at hchk
    rcases hw : OeisA234246H1.wits.getD n (0, 0, 0, 0) with ⟨k1, s1, k2, s2⟩
    simp only [hw, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨hk1, h12⟩, hk2⟩, hs1⟩, hs2⟩ := hchk
    rw [OeisA234246H1.phiFast_eq_totient] at hs1 hs2
    have h2 := OeisA234246H1.two_le_a_of_witnesses hk1 h12 hk2 hs1 hs2
    omega
