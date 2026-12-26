import OMAReductions.R_OeisA109671_conjecture_R1_H2_R1_H1_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.P_OeisA109671_conjecture_R1_H2_R1_H1_R1_H1

open OeisA109671 Finset
open OMA.R_OeisA109671_conjecture_R1 (a_even a_odd a_dyadic a_block_scale)

private theorem firstValue : a 1 = 1 := by rw [a.eq_def]; decide

private theorem parity (n : ℕ) : a n % 2 = if n % 3 = 0 then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [a.eq_def]
        decide
      rw [a_even, ih k (by omega)]
      split <;> split <;> omega
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [firstValue]
      have hp := ih (2 * k - 1) (by omega)
      have hq := ih k (by omega)
      rw [a_odd k hk]
      generalize hx : a (2 * k - 1) = x at hp ⊢
      generalize hy : a k = y at hq ⊢
      have hshift : 2 * k - 1 + 1 = 2 * k := Nat.sub_add_cancel (by omega)
      have hprev : (2 * k - 1) % 3 = (2 * (k % 3) + 2) % 3 := by omega
      have hnext : (2 * k + 1) % 3 = (2 * (k % 3) + 1) % 3 := by omega
      rw [hprev] at hp
      rw [hnext]
      have hc : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hc with h | h | h <;> simp [h] at hp hq ⊢ <;> split <;> omega

private def prefixSum (s : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ range k, s i

private theorem prefixSucc (s : ℕ → ℕ) (k : ℕ) :
    prefixSum s (k + 1) = prefixSum s k + s k := by
  exact sum_range_succ s k

private theorem oddSumLe (s t : ℕ → ℕ) (k : ℕ)
    (h : ∀ i < k, s i = t (2 * i + 1)) :
    prefixSum s k ≤ prefixSum t (2 * k) := by
  induction k with
  | zero => simp [prefixSum]
  | succ k ih =>
    rw [prefixSucc, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      prefixSucc, prefixSucc, h k (by omega)]
    have hle := ih fun i hi => h i (by omega)
    omega

private def Focus (s : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ i < m, 2 * s i ≤ prefixSum s i + 2

private theorem focusInterleave {s t : ℕ → ℕ} {m n : ℕ}
    (hs : Focus s m) (hn : n ≤ 2 * m + 1)
    (hseed : t 0 = 1) (heven : ∀ j < m, s j = t (2 * j + 1))
    (hstep : ∀ j, 2 * j + 2 < n → t (2 * j + 2) ≤ t (2 * j) + t (2 * j + 1)) :
    Focus t n := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · cases k with
      | zero => simp [hseed, prefixSum]
      | succ k =>
        have hi' : 2 * k + 2 < n := by omega
        have hk : k < m := by omega
        have hf := ih (2 * k) (by omega) (by omega)
        have hg := hs k hk
        rw [heven k hk] at hg
        have hle := oddSumLe s t k fun j hj => heven j (by omega)
        have ht := hstep k hi'
        rw [Nat.mul_succ, prefixSucc t (2 * k + 1), prefixSucc t (2 * k)]
        omega
    · have hk : k < m := by omega
      have hf := hs k hk
      have ht := oddSumLe s t k fun j hj => heven j (by omega)
      rw [heven k hk] at hf
      rw [prefixSucc]
      omega

private def reverseBlock (n i : ℕ) : ℕ := a (n - (i + 1))

-- Reading the old block backward bounds the new odd terms by the remaining budget.
private theorem firstDouble {n : ℕ} (hn : 0 < n) (hm : 3 ∣ n)
    (hfocus : Focus (reverseBlock n) (n - 1)) :
    reverseBlock (2 * n) 0 = 1 := by
  have bound (j : ℕ) (hj : j < n) :
      a (2 * j + 1) ≤ prefixSum (reverseBlock n) (n - 1 - j) + 2 := by
    induction j with
    | zero =>
      simpa only [Nat.mul_zero, Nat.zero_add, firstValue] using
        (show 1 ≤ prefixSum (reverseBlock n) (n - 1 - 0) + 2 by omega)
    | succ j ih =>
      have hj' : j < n := by omega
      let k := n - 1 - (j + 1)
      have eq : n - 1 - j = k + 1 := by dsimp [k]; omega
      have hk : k < n - 1 := by dsimp [k]; omega
      have ha : reverseBlock n k = a (j + 1) := by
        unfold reverseBlock
        congr 1
        dsimp [k]
        omega
      have hb := ih hj'
      rw [eq, prefixSucc, ha] at hb
      have hc := hfocus k hk
      rw [ha] at hc
      rw [a_odd (j + 1) (by omega), show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
      change (if a (2 * j + 1) > a (j + 1) then a (2 * j + 1) - a (j + 1)
        else a (2 * j + 1) + a (j + 1)) ≤ prefixSum (reverseBlock n) k + 2
      split <;> omega
  have hlast := bound (n - 1) (by omega)
  rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega, Nat.sub_self] at hlast
  simp only [prefixSum, sum_range_zero, Nat.zero_add] at hlast
  have hmod : (2 * n - 1) % 3 ≠ 0 := by
    obtain ⟨q, hq⟩ := hm
    omega
  have hp := parity (2 * n - 1)
  rw [if_neg hmod] at hp
  change a (2 * n - 1) = 1
  omega

private theorem focusDouble {n : ℕ} (hn : 0 < n) (hm : 3 ∣ n)
    (hfocus : Focus (reverseBlock n) (n - 1)) :
    Focus (reverseBlock (2 * n)) (2 * n - 1) := by
  refine focusInterleave hfocus (by omega) (firstDouble hn hm hfocus) ?_ ?_
  · intro j hj
    unfold reverseBlock
    rw [show 2 * n - (2 * j + 1 + 1) = 2 * (n - (j + 1)) by omega, a_even]
  · intro j hj
    let k := n - (j + 1)
    have hk : 0 < k := by dsimp [k]; omega
    unfold reverseBlock
    rw [show 2 * n - (2 * j + 2 + 1) = 2 * k - 1 by dsimp [k]; omega,
      show 2 * n - (2 * j + 1) = 2 * k + 1 by dsimp [k]; omega,
      show 2 * n - (2 * j + 1 + 1) = 2 * k by dsimp [k]; omega,
      a_even, a_odd k hk]
    split <;> omega

private theorem seedValue : ∀ k : ℕ, 0 < k → a (3 * 2 ^ k - 1) = 1 := by
  intro k hk
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk) with ⟨j, rfl⟩
  have hf (j : ℕ) : Focus (reverseBlock (3 * 2 ^ j)) (3 * 2 ^ j - 1) := by
    induction j with
    | zero =>
      intro i hi
      have hi' : i = 0 ∨ i = 1 := by simpa using (show i < 2 → i = 0 ∨ i = 1 by omega) hi
      rcases hi' with rfl | rfl
      · change 2 * a 2 ≤ prefixSum (reverseBlock 3) 0 + 2
        have h : a 2 = 1 := by rw [show (2 : ℕ) = 2 * 1 by decide, a_even, firstValue]
        simp [h, prefixSum]
      · change 2 * a 1 ≤ prefixSum (reverseBlock 3) 1 + 2
        rw [firstValue]
        omega
    | succ j ih =>
      rw [pow_succ, show 3 * (2 ^ j * 2) = 2 * (3 * 2 ^ j) by ring]
      exact focusDouble (by positivity) (dvd_mul_right 3 _) ih
  rw [pow_succ, show 3 * (2 ^ j * 2) = 2 * (3 * 2 ^ j) by ring]
  exact firstDouble (by positivity) (dvd_mul_right 3 _) (hf j)


private theorem anchorScale (k : ℕ) (hk : 0 < k) :
    a (2 ^ (k + 2) - 1) = 3 * a (2 ^ k - 1) := by
  have hp : 1 < (2 : ℕ) ^ k := by
    calc
      1 < 2 ^ (1 : ℕ) := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  rw [show (2 : ℕ) ^ (k + 2) - 1 = 3 * 2 ^ k + (2 ^ k - 1) by
    rw [pow_add]
    norm_num
    omega]
  exact a_block_scale seedValue k _ (by omega) (by omega)

private theorem oddAnchor (j : ℕ) : a (2 ^ (2 * j + 1) - 1) = 3 ^ j := by
  induction j with
  | zero => simpa using firstValue
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega,
      anchorScale _ (by omega), ih, pow_succ']

private theorem evenAnchor (j : ℕ) : a (2 ^ (2 * j + 2) - 1) = 2 * 3 ^ j := by
  induction j with
  | zero =>
    change a 3 = 2
    rw [show (3 : ℕ) = 2 * 1 + 1 by decide, a_odd 1 (by decide)]
    simp [firstValue]
  | succ j ih =>
    rw [show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by omega,
      anchorScale _ (by omega), ih, pow_succ']
    ring

private def stepA (p h : ℕ) : ℕ :=
  if p > h then p - h else p + h

private def aPow2m1 (k : ℕ) : ℕ :=
  if k % 2 = 1 then 3 ^ ((k - 1) / 2) else 2 * 3 ^ (k / 2 - 1)

private lemma aPow2m1_eq (k : ℕ) (hk : 0 < k) : a (2 ^ k - 1) = aPow2m1 k := by
  unfold aPow2m1
  by_cases hodd : k % 2 = 1
  · rw [if_pos hodd]
    have hk' : k = 2 * ((k - 1) / 2) + 1 := by omega
    conv_lhs => rw [hk']
    exact oddAnchor ((k - 1) / 2)
  · rw [if_neg hodd]
    have hk' : k = 2 * (k / 2 - 1) + 2 := by omega
    conv_lhs => rw [hk']
    exact evenAnchor (k / 2 - 1)

private def nextRowAux : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, p =>
    let y := stepA p x
    x :: y :: nextRowAux xs y

private lemma nextRowAux_spec (k : ℕ) (hk : 0 < k) :
    ∀ (prev : List ℕ) (off : ℕ),
      (∀ i (hi : i < prev.length), prev[i] = a (2 ^ (k - 1) + (off + i))) →
      ∀ p, p = a (2 ^ k + 2 * off - 1) →
      ∀ j (hj : j < (nextRowAux prev p).length),
        (nextRowAux prev p)[j] = a (2 ^ k + (2 * off + j)) := by
  intro prev
  induction prev with
  | nil =>
    intro off _ p _ j hj
    simp [nextRowAux] at hj
  | cons x xs ih =>
    intro off hprev p hp j hj
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ k' => simp [pow_succ']
    have hx : x = a (2 ^ (k - 1) + off) := by
      have h0 := hprev 0 (by simp)
      simpa [List.getElem_cons_zero] using h0
    have hpos : 0 < 2 ^ (k - 1) + off := by
      have : 0 < 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
      omega
    have hy : stepA p x = a (2 ^ k + (2 * off + 1)) := by
      have h1 : 2 ^ k + (2 * off + 1) = 2 * (2 ^ (k - 1) + off) + 1 := by omega
      have h2 : 2 ^ k + 2 * off - 1 = 2 * (2 ^ (k - 1) + off) - 1 := by omega
      rw [h1, a_odd _ hpos, ← h2, ← hp, ← hx]
      rfl
    cases j with
    | zero =>
      simp only [nextRowAux, List.getElem_cons_zero]
      rw [hx]
      have h0 : 2 ^ k + (2 * off + 0) = 2 * (2 ^ (k - 1) + off) := by omega
      rw [h0, a_even]
    | succ j1 =>
      cases j1 with
      | zero =>
        simp only [nextRowAux, List.getElem_cons_succ, List.getElem_cons_zero]
        exact hy
      | succ j2 =>
        simp only [nextRowAux, List.getElem_cons_succ]
        have hxs : ∀ i (hi : i < xs.length), xs[i] = a (2 ^ (k - 1) + (off + 1 + i)) := by
          intro i hi
          have h := hprev (i + 1) (by simpa using Nat.succ_lt_succ hi)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
        have hy' : stepA p x = a (2 ^ k + 2 * (off + 1) - 1) := by
          rw [hy]; congr 1
        have hrec := ih (off + 1) hxs (stepA p x) hy' j2 (by simpa [nextRowAux] using hj)
        exact hrec.trans (by congr 1; omega)

private def row : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => nextRowAux ((row k).take 631) (aPow2m1 (k + 1))

private lemma row_spec : ∀ k j (hj : j < (row k).length), (row k)[j] = a (2 ^ k + j) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by simpa [row] using hj
    subst hj0
    simp [row, firstValue]
  | succ k ih =>
    intro j hj
    have htake : ∀ i (hi : i < ((row k).take 631).length),
        ((row k).take 631)[i] = a (2 ^ ((k + 1) - 1) + (0 + i)) := by
      intro i hi
      rw [List.getElem_take]
      have hi' : i < (row k).length := by simp [List.length_take] at hi; omega
      simpa using ih i hi'
    have hp : aPow2m1 (k + 1) = a (2 ^ (k + 1) + 2 * 0 - 1) := by
      simpa using (aPow2m1_eq (k + 1) (Nat.succ_pos k)).symm
    have h := nextRowAux_spec (k + 1) (Nat.succ_pos k) ((row k).take 631) 0 htake
      (aPow2m1 (k + 1)) hp j (by simpa [row] using hj)
    exact h.trans (by congr 1; omega)

private def buildRows : ℕ → List (List ℕ)
  | 0 => [[1]]
  | k + 1 =>
    let rs := buildRows k
    match rs with
    | [] => []
    | r :: _ => nextRowAux (r.take 631) (aPow2m1 (k + 1)) :: rs

private lemma buildRows_head : ∀ k, (buildRows k).head? = some (row k) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [buildRows]
    cases h : buildRows k with
    | nil => simp [h] at ih
    | cons r rs =>
      simp only [h, List.head?_cons, Option.some.injEq] at ih
      subst ih
      rfl

private lemma buildRows_getElem? : ∀ k i, i ≤ k → (buildRows k)[k - i]? = some (row i) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst this
    rfl
  | succ k ih =>
    intro i hi
    have hhead := buildRows_head k
    cases h : buildRows k with
    | nil => simp [h] at hhead
    | cons r rs =>
      simp only [h, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      by_cases hik : i = k + 1
      · subst hik
        simp [buildRows, h, row]
      · have hik' : i ≤ k := by omega
        have hsub : k + 1 - i = (k - i) + 1 := by omega
        rw [hsub]
        simp only [buildRows, h, List.getElem?_cons_succ]
        rw [← h]
        exact ih i hik'

private def allRows : List (List ℕ) := buildRows 26

private def witnesses : List (ℕ × ℕ × ℕ) :=
  [(7, 8, 15), (13, 10, 43), (16, 11, 61), (19, 10, 19), (22, 12, 41), (25, 10, 15), (31, 13, 45), (34, 13, 61), (37, 10, 57), (40, 13, 85), (43, 12, 81), (46, 13, 157), (49, 12, 43), (52, 15, 133), (55, 12, 19), (58, 16, 113), (61, 15, 291), (64, 15, 277), (67, 14, 147), (70, 16, 341), (73, 16, 75), (76, 14, 41), (79, 12, 15), (85, 15, 45), (88, 15, 61), (91, 16, 181), (94, 15, 85), (97, 13, 105), (100, 13, 121), (103, 17, 141), (106, 17, 133), (109, 14, 175), (112, 15, 301), (115, 16, 157), (118, 17, 181), (121, 20, 381), (124, 17, 379), (127, 12, 57), (130, 19, 391), (133, 14, 81), (136, 15, 253), (139, 16, 121), (142, 18, 263), (145, 16, 109), (148, 15, 397), (151, 17, 293), (154, 17, 373), (157, 14, 43), (160, 20, 737), (163, 14, 19), (166, 17, 253), (169, 19, 383), (172, 16, 197), (175, 18, 189), (178, 22, 347), (181, 15, 461), (184, 16, 185), (187, 18, 159), (190, 16, 959), (193, 15, 161), (196, 20, 1259), (199, 18, 165), (202, 18, 497), (205, 18, 135), (208, 25, 559), (211, 22, 345), (214, 19, 853), (217, 17, 279), (220, 18, 113), (223, 19, 501), (226, 16, 947), (229, 19, 335), (232, 16, 317), (235, 18, 75), (238, 16, 41), (241, 14, 15), (247, 17, 45), (250, 17, 61), (253, 23, 965), (256, 17, 85), (259, 15, 105), (262, 15, 121), (265, 17, 135), (268, 19, 133), (271, 17, 183), (274, 17, 169), (277, 16, 217), (280, 19, 181), (283, 19, 371), (286, 17, 157), (289, 21, 765), (292, 26, 737), (295, 20, 321), (298, 19, 1261)]

private def checkWit (rs : List (List ℕ)) (w : ℕ × ℕ × ℕ) : Bool :=
  let (m, k, j) := w
  k ≤ 26 &&
  match rs[26 - k]? with
  | some r => r[j]? == some m
  | none => false

private def checkAll : Bool :=
  witnesses.all (checkWit allRows) &&
  (List.range 301).all fun m =>
    !(0 < m && m % 3 == 1 && m != 1 && m != 4 && m != 10 && m != 28 && m != 82 && m != 244) ||
    witnesses.any (fun w => w.1 == m)

set_option maxRecDepth 100000 in
private lemma checkAll_true : checkAll = true := by decide

private theorem main_aux : OMA.R_OeisA109671_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro m hm0 hm300 hm3 h1 h2
  have hne1 : m ≠ 1 := by intro h; exact h1 0 (by omega)
  have hne4 : m ≠ 4 := by intro h; exact h2 1 (by omega)
  have hne10 : m ≠ 10 := by intro h; exact h2 2 (by omega)
  have hne28 : m ≠ 28 := by intro h; exact h2 3 (by omega)
  have hne82 : m ≠ 82 := by intro h; exact h2 4 (by omega)
  have hne244 : m ≠ 244 := by intro h; exact h2 5 (by omega)
  have ⟨hW, hC⟩ := Bool.and_eq_true_iff.mp checkAll_true
  have hm_mem : m ∈ List.range 301 := List.mem_range.mpr (by omega)
  have hcov := List.all_eq_true.mp hC m hm_mem
  have hcond : (0 < m && m % 3 == 1 && m != 1 && m != 4 && m != 10 && m != 28 && m != 82 && m != 244) = true := by
    simp [hm0, hm3, hne1, hne4, hne10, hne28, hne82, hne244]
  simp only [hcond, Bool.not_true, Bool.false_or] at hcov
  obtain ⟨⟨m', k, j⟩, hw_mem, hm_eq⟩ := List.any_eq_true.mp hcov
  have hm' : m' = m := by simpa using hm_eq
  rw [hm'] at hw_mem
  have hchk := List.all_eq_true.mp hW (m, k, j) hw_mem
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hk26, hmatch⟩ := hchk
  have hrow : allRows[26 - k]? = some (row k) := buildRows_getElem? 26 k hk26
  rw [hrow] at hmatch
  simp only [beq_iff_eq] at hmatch
  obtain ⟨hj, hget⟩ := List.getElem?_eq_some_iff.mp hmatch
  refine ⟨2 ^ k + j, by have := Nat.two_pow_pos k; omega, ?_⟩
  rw [← row_spec k j hj, hget]

end OMA.P_OeisA109671_conjecture_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_OeisA109671_conjecture_R1_H2_R1_H1_R1.H1 :=
  OMA.P_OeisA109671_conjecture_R1_H2_R1_H1_R1_H1.main_aux
