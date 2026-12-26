import OMAReductions.R_oeis_a262785_R1_H1_R1

-- Step oeis-a262785.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a262785.R1.H1.R1
-- Credit: @justinehler

namespace OMA.Proof_oeis_a262785_R1_H1_R1_H1

private abbrev W := ℕ × ℕ × ℕ × Bool

private def toTuple (w : W) : ℕ × ℕ × ℕ × ℤ :=
  (w.1, w.2.1, w.2.2.1, if w.2.2.2 then 1 else -1)

private def val (p : ℕ) (b : Bool) : ℕ :=
  if b then p * (p + 1) / 2 else p * (p - 1) / 2

private def isSmallPrime (p : ℕ) : Bool :=
  p == 2 || p == 3 || p == 5 || p == 7 || p == 11 || p == 13 || p == 17

private def checkOne (n : ℕ) (w : W) : Bool :=
  w.1 ≤ w.2.1 && isSmallPrime w.2.2.1 && w.1 * w.1 + w.2.1 * w.2.1 + val w.2.2.1 w.2.2.2 == n

private def checkPair (n : ℕ) (w1 w2 : W) : Bool :=
  (w1 != w2) && checkOne n w1 && checkOne n w2

private def checkFrom : ℕ → List (W × W) → Bool
  | _, [] => true
  | n, (w1, w2) :: rest =>
    (n == 34 || n == 72 || checkPair n w1 w2) && checkFrom (n + 2) rest

private def t0 : List (W × W) := [
  ((0, 1, 2, true), (0, 1, 3, false)), ((1, 2, 2, false), (0, 0, 3, true)), ((1, 2, 2, true), (1, 1, 3, true)),
  ((0, 3, 2, false), (0, 2, 3, true)), ((0, 3, 2, true), (0, 3, 3, false)), ((2, 3, 2, false), (2, 2, 3, true)),
  ((2, 3, 2, true), (1, 3, 3, true)), ((1, 4, 2, false), (2, 2, 5, false)), ((1, 4, 2, true), (1, 4, 3, false)),
  ((0, 4, 3, true), (0, 1, 7, false)), ((3, 3, 3, true), (0, 3, 5, true)), ((3, 4, 2, false), (0, 5, 2, false)),
  ((3, 4, 2, true), (0, 5, 2, true)), ((2, 5, 2, false), (2, 4, 5, false)), ((2, 5, 2, true), (1, 5, 3, true))
]
private def t1 : List (W × W) := [
  ((0, 0, 2, true), (0, 0, 2, true)), ((1, 5, 5, false), (2, 2, 7, true)), ((1, 6, 2, false), (4, 4, 3, true)),
  ((1, 6, 2, true), (3, 5, 3, true)), ((4, 5, 2, false), (0, 6, 3, true)), ((4, 5, 2, true), (4, 5, 3, false)),
  ((3, 6, 2, false), (2, 6, 3, true)), ((3, 6, 2, true), (3, 6, 3, false)), ((0, 7, 2, false), (2, 6, 5, false)),
  ((0, 7, 2, true), (0, 7, 3, false)), ((2, 7, 2, false), (1, 5, 7, true)), ((2, 7, 2, true), (5, 5, 3, true)),
  ((4, 6, 3, true), (1, 6, 7, false)), ((5, 5, 5, false), (3, 6, 5, true)), ((5, 6, 2, false), (4, 6, 5, false))
]
private def t2 : List (W × W) := [
  ((5, 6, 2, true), (5, 6, 3, false)), ((4, 7, 2, false), (1, 8, 2, false)), ((4, 7, 2, true), (1, 8, 2, true)),
  ((0, 8, 3, true), (0, 7, 7, false)), ((0, 0, 2, true), (0, 0, 2, true)), ((3, 8, 2, false), (2, 8, 3, true)),
  ((3, 8, 2, true), (3, 8, 3, false)), ((6, 6, 3, true), (2, 8, 5, false)), ((5, 7, 3, true), (4, 7, 5, true)),
  ((0, 9, 2, false), (6, 6, 5, false)), ((0, 9, 2, true), (0, 9, 3, false)), ((6, 7, 2, false), (2, 9, 2, false)),
  ((6, 7, 2, true), (2, 9, 2, true)), ((5, 8, 2, false), (4, 8, 5, false)), ((5, 8, 2, true), (5, 8, 3, false))
]
private def t3 : List (W × W) := [
  ((3, 8, 7, false), (0, 4, 13, false)), ((3, 9, 3, true), (0, 9, 5, true)), ((4, 9, 2, false), (4, 4, 11, true)),
  ((4, 9, 2, true), (4, 9, 3, false)), ((1, 10, 2, false), (5, 7, 7, true)), ((1, 10, 2, true), (7, 7, 3, true)),
  ((6, 8, 3, true), (0, 10, 3, true)), ((7, 7, 5, false), (4, 8, 7, true)), ((3, 10, 2, false), (2, 10, 3, true)),
  ((3, 10, 2, true), (5, 9, 3, true)), ((7, 8, 2, false), (2, 10, 5, false)), ((7, 8, 2, true), (7, 8, 3, false)),
  ((6, 9, 2, false), (3, 9, 7, true)), ((6, 9, 2, true), (6, 9, 3, false)), ((0, 11, 2, false), (4, 10, 3, true))
]
private def t4 : List (W × W) := [
  ((0, 11, 2, true), (0, 11, 3, false)), ((5, 10, 2, false), (2, 11, 2, false)), ((5, 10, 2, true), (2, 11, 2, true)),
  ((3, 10, 7, false), (0, 8, 11, true)), ((6, 9, 5, true), (1, 11, 5, false)), ((8, 8, 3, true), (7, 8, 7, false)),
  ((7, 9, 3, true), (3, 11, 3, true)), ((4, 11, 2, false), (8, 8, 5, false)), ((4, 11, 2, true), (4, 11, 3, false)),
  ((6, 10, 3, true), (0, 11, 7, false)), ((4, 10, 7, true), (5, 8, 11, false)), ((8, 9, 2, false), (1, 12, 2, false)),
  ((8, 9, 2, true), (1, 12, 2, true)), ((7, 10, 2, false), (0, 12, 3, true)), ((7, 10, 2, true), (7, 10, 3, false))
]
private def t5 : List (W × W) := [
  ((3, 12, 2, false), (2, 12, 3, true)), ((3, 12, 2, true), (3, 12, 3, false)), ((6, 11, 2, false), (2, 12, 5, false)),
  ((6, 11, 2, true), (6, 11, 3, false)), ((0, 3, 17, true), (1, 5, 17, false)), ((7, 10, 5, true), (6, 10, 7, true)),
  ((4, 12, 3, true), (8, 9, 7, false)), ((9, 9, 3, true), (3, 12, 5, true)), ((5, 12, 2, false), (0, 13, 2, false)),
  ((5, 12, 2, true), (0, 13, 2, true)), ((2, 13, 2, false), (8, 10, 5, false)), ((2, 13, 2, true), (7, 11, 3, true)),
  ((6, 11, 7, false), (6, 8, 13, false)), ((7, 11, 5, false), (1, 13, 5, false)), ((9, 10, 2, false), (4, 10, 11, true))
]
private def t6 : List (W × W) := [
  ((9, 10, 2, true), (9, 10, 3, false)), ((8, 11, 2, false), (4, 13, 2, false)), ((8, 11, 2, true), (4, 13, 2, true)),
  ((6, 12, 5, false), (9, 9, 7, true)), ((8, 10, 7, true), (4, 11, 11, false)), ((7, 12, 2, false), (2, 13, 7, false)),
  ((7, 12, 2, true), (7, 12, 3, false)), ((1, 14, 2, false), (7, 11, 7, true)), ((1, 14, 2, true), (5, 13, 3, true)),
  ((0, 14, 3, true), (9, 10, 7, false)), ((5, 13, 5, false), (7, 10, 11, false)), ((6, 13, 2, false), (3, 14, 2, false)),
  ((6, 13, 2, true), (3, 14, 2, true)), ((10, 10, 5, false), (2, 14, 5, false)), ((9, 11, 5, false), (1, 14, 5, true))
]
private def t7 : List (W × W) := [
  ((8, 12, 3, true), (7, 12, 7, false)), ((5, 10, 13, true), (2, 11, 13, true)), ((4, 14, 3, true), (8, 12, 5, false)),
  ((6, 13, 5, true), (3, 14, 5, true)), ((10, 11, 2, false), (5, 14, 2, false)), ((10, 11, 2, true), (5, 14, 2, true)),
  ((9, 12, 2, false), (0, 15, 2, false)), ((9, 12, 2, true), (0, 15, 2, true)), ((2, 15, 2, false), (9, 11, 7, true)),
  ((2, 15, 2, true), (1, 15, 3, true)), ((8, 13, 2, false), (7, 7, 17, false)), ((8, 13, 2, true), (8, 13, 3, false)),
  ((6, 14, 3, true), (4, 12, 13, false)), ((3, 15, 3, true), (9, 12, 5, true)), ((4, 15, 2, false), (6, 14, 5, false))
]
private def t8 : List (W × W) := [
  ((4, 15, 2, true), (4, 15, 3, false)), ((7, 14, 2, false), (9, 12, 7, false)), ((7, 14, 2, true), (11, 11, 3, true)),
  ((10, 12, 3, true), (2, 15, 7, false)), ((11, 11, 5, false), (1, 14, 11, false)), ((10, 12, 5, false), (8, 13, 7, false)),
  ((9, 13, 3, true), (5, 15, 3, true)), ((1, 16, 2, false), (6, 12, 13, false)), ((1, 16, 2, true), (1, 16, 3, false)),
  ((6, 15, 2, false), (0, 16, 3, true)), ((6, 15, 2, true), (6, 15, 3, false)), ((11, 12, 2, false), (3, 16, 2, false)),
  ((11, 12, 2, true), (3, 16, 2, true)), ((10, 13, 2, false), (8, 14, 5, false)), ((10, 13, 2, true), (10, 13, 3, false))
]
private def t9 : List (W × W) := [
  ((8, 12, 11, true), (0, 14, 13, false)), ((6, 15, 5, true), (10, 11, 11, false)), ((9, 14, 2, false), (4, 16, 3, true)),
  ((9, 14, 2, true), (9, 14, 3, false)), ((5, 16, 2, false), (4, 16, 5, false)), ((5, 16, 2, true), (5, 16, 3, false)),
  ((11, 12, 7, false), (3, 16, 7, false)), ((8, 14, 7, true), (2, 16, 7, true)), ((8, 15, 2, false), (0, 17, 2, false)),
  ((8, 15, 2, true), (0, 17, 2, true)), ((2, 17, 2, false), (12, 12, 3, true)), ((2, 17, 2, true), (11, 13, 3, true)),
  ((6, 16, 3, true), (12, 12, 5, false)), ((11, 13, 5, false), (1, 17, 5, false))
]

private def table : List (W × W) :=
  t0 ++ (t1 ++ (t2 ++ (t3 ++ (t4 ++ (t5 ++ (t6 ++ (t7 ++ (t8 ++ t9))))))))

private theorem checkFrom_append :
    ∀ (m : ℕ) (L1 L2 : List (W × W)),
      checkFrom m (L1 ++ L2) = (checkFrom m L1 && checkFrom (m + 2 * L1.length) L2)
  | _, [], _ => by simp [checkFrom]
  | m, (w1, w2) :: rest, L2 => by
    simp only [List.cons_append, checkFrom, List.length_cons]
    rw [checkFrom_append (m + 2) rest L2]
    have h : m + 2 + 2 * rest.length = m + 2 * (rest.length + 1) := by omega
    rw [h, Bool.and_assoc]

private theorem t0_ok : checkFrom 4 t0 = true := by decide
private theorem t0_len : t0.length = 15 := by decide
private theorem t1_ok : checkFrom 34 t1 = true := by decide
private theorem t1_len : t1.length = 15 := by decide
private theorem t2_ok : checkFrom 64 t2 = true := by decide
private theorem t2_len : t2.length = 15 := by decide
private theorem t3_ok : checkFrom 94 t3 = true := by decide
private theorem t3_len : t3.length = 15 := by decide
private theorem t4_ok : checkFrom 124 t4 = true := by decide
private theorem t4_len : t4.length = 15 := by decide
private theorem t5_ok : checkFrom 154 t5 = true := by decide
private theorem t5_len : t5.length = 15 := by decide
private theorem t6_ok : checkFrom 184 t6 = true := by decide
private theorem t6_len : t6.length = 15 := by decide
private theorem t7_ok : checkFrom 214 t7 = true := by decide
private theorem t7_len : t7.length = 15 := by decide
private theorem t8_ok : checkFrom 244 t8 = true := by decide
private theorem t8_len : t8.length = 15 := by decide
private theorem t9_ok : checkFrom 274 t9 = true := by decide
private theorem t9_len : t9.length = 14 := by decide

private theorem table_ok : checkFrom 4 table = true := by
  unfold table
  rw [checkFrom_append, t0_ok, t0_len, Bool.true_and]
  rw [show 4 + 2 * 15 = 34 by rfl, checkFrom_append, t1_ok, t1_len, Bool.true_and]
  rw [show 34 + 2 * 15 = 64 by rfl, checkFrom_append, t2_ok, t2_len, Bool.true_and]
  rw [show 64 + 2 * 15 = 94 by rfl, checkFrom_append, t3_ok, t3_len, Bool.true_and]
  rw [show 94 + 2 * 15 = 124 by rfl, checkFrom_append, t4_ok, t4_len, Bool.true_and]
  rw [show 124 + 2 * 15 = 154 by rfl, checkFrom_append, t5_ok, t5_len, Bool.true_and]
  rw [show 154 + 2 * 15 = 184 by rfl, checkFrom_append, t6_ok, t6_len, Bool.true_and]
  rw [show 184 + 2 * 15 = 214 by rfl, checkFrom_append, t7_ok, t7_len, Bool.true_and]
  rw [show 214 + 2 * 15 = 244 by rfl, checkFrom_append, t8_ok, t8_len, Bool.true_and]
  rw [show 244 + 2 * 15 = 274 by rfl]
  exact t9_ok

private theorem table_len : table.length = 149 := by
  simp [table, t0_len, t1_len, t2_len, t3_len, t4_len, t5_len, t6_len, t7_len, t8_len, t9_len]

private theorem prime_of_isSmallPrime {p : ℕ} (h : isSmallPrime p = true) : p.Prime := by
  unfold isSmallPrime at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> norm_num

private theorem toTuple_injective : Function.Injective toTuple := by
  rintro ⟨x1, y1, p1, b1⟩ ⟨x2, y2, p2, b2⟩ h
  simp only [toTuple, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, hb⟩
  cases b1 <;> cases b2 <;> simp at hb ⊢

private theorem checkOne_sound {n : ℕ} {w : W} (h : checkOne n w = true) :
    OMA.S_oeis_a262785.P n (toTuple w).1 (toTuple w).2.1 (toTuple w).2.2.1 (toTuple w).2.2.2 := by
  rcases w with ⟨x, y, p, b⟩
  unfold checkOne at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨hxy, hp_b⟩, heq⟩
  have hp : p.Prime := prime_of_isSmallPrime hp_b
  have hp1 : 1 ≤ p := hp.one_lt.le
  refine ⟨hxy, ?_, hp, ?_⟩
  · cases b <;> simp [toTuple]
  · cases b
    · simp only [val, Bool.false_eq_true, ↓reduceIte] at heq
      simp only [toTuple, Bool.false_eq_true, ↓reduceIte]
      have hdiv : (p : ℤ) * ((p : ℤ) + (-1)) / 2 = ((p * (p - 1) / 2 : ℕ) : ℤ) := by
        rw [show (p : ℤ) + (-1) = ((p - 1 : ℕ) : ℤ) by omega]
        exact_mod_cast (rfl : p * (p - 1) / 2 = p * (p - 1) / 2)
      rw [hdiv]
      have heq_z : (x : ℤ) * x + (y : ℤ) * y + ((p * (p - 1) / 2 : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast heq
      linarith
    · simp only [val, ↓reduceIte] at heq
      simp only [toTuple, ↓reduceIte]
      have hdiv : (p : ℤ) * ((p : ℤ) + 1) / 2 = ((p * (p + 1) / 2 : ℕ) : ℤ) := by
        exact_mod_cast (rfl : p * (p + 1) / 2 = p * (p + 1) / 2)
      rw [hdiv]
      have heq_z : (x : ℤ) * x + (y : ℤ) * y + ((p * (p + 1) / 2 : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast heq
      linarith

private theorem exists_of_checkFrom :
    ∀ (m : ℕ) (L : List (W × W)), checkFrom m L = true →
      ∀ n : ℕ, m ≤ n → n < m + 2 * L.length → n % 2 = 0 → m % 2 = 0 →
      n ≠ 34 → n ≠ 72 →
      ∃ w1 w2 : W, checkPair n w1 w2 = true
  | _, [], _, n, hlo, hhi, _, _, _, _ => by simp at hhi; omega
  | m, (w1, w2) :: rest, hok, n, hlo, hhi, hn2, hm2, h34, h72 => by
    simp only [checkFrom, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    by_cases hnm : n = m
    · subst hnm
      refine ⟨w1, w2, ?_⟩
      rcases hok.1 with (rfl | rfl) | hp
      · exact absurd rfl h34
      · exact absurd rfl h72
      · exact hp
    · apply exists_of_checkFrom (m + 2) rest hok.2 n (by omega) (by simp at hhi; omega) hn2 (by omega) h34 h72

end OMA.Proof_oeis_a262785_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a262785_R1_H1_R1.H1 := by
  intro n hpos hle heven hnot
  have h2 : n ≠ 2 := by intro h; apply hnot; subst h; decide
  have h34 : n ≠ 34 := by intro h; apply hnot; subst h; decide
  have h72 : n ≠ 72 := by intro h; apply hnot; subst h; decide
  have hn2 : n % 2 = 0 := by rcases heven with ⟨k, rfl⟩; omega
  have hlo : 4 ≤ n := by omega
  have hhi : n < 4 + 2 * OMA.Proof_oeis_a262785_R1_H1_R1_H1.table.length := by
    rw [OMA.Proof_oeis_a262785_R1_H1_R1_H1.table_len]; omega
  obtain ⟨w1, w2, hpair⟩ := OMA.Proof_oeis_a262785_R1_H1_R1_H1.exists_of_checkFrom
    4 OMA.Proof_oeis_a262785_R1_H1_R1_H1.table OMA.Proof_oeis_a262785_R1_H1_R1_H1.table_ok
    n hlo hhi hn2 (by decide) h34 h72
  unfold OMA.Proof_oeis_a262785_R1_H1_R1_H1.checkPair at hpair
  simp only [Bool.and_eq_true, bne_iff_ne] at hpair
  refine ⟨OMA.Proof_oeis_a262785_R1_H1_R1_H1.toTuple w1,
    OMA.Proof_oeis_a262785_R1_H1_R1_H1.toTuple w2, ?_,
    OMA.Proof_oeis_a262785_R1_H1_R1_H1.checkOne_sound hpair.1.2,
    OMA.Proof_oeis_a262785_R1_H1_R1_H1.checkOne_sound hpair.2⟩
  intro heq
  exact hpair.1.1 (OMA.Proof_oeis_a262785_R1_H1_R1_H1.toTuple_injective heq)
