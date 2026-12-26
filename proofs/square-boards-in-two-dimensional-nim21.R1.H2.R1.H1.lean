import OMAReductions.R_square_boards_in_two_dimensional_nim21_R1_H2_R1

-- Credit: @longvvy

/-!
# The 5 × 5 square board in two-dimensional Nim (Nim21)

We prove `grundy (Icc 1 5 ×ˢ Icc 1 5) = 0` via a compact, pure-kernel-verified
second-player winning strategy DAG of 99 canonical P-positions (up to row/column
permutations and transposition), combined with two elementary pairing base lemmas:

1. **Row/column involution pairing (`checkSym1_sound`)**: if involutions `f, g` of `{0..4}`
   preserve `S` and fix no active row or column of `S`, then `grundy S = 0`.
2. **Transposing pairing (`checkSym2_sound`)**: if a bijection `f` of `{0..4}` satisfies
   `(r, c) ∈ S ↔ (f c, f⁻¹ r) ∈ S` and `(r, f⁻¹ r) ∉ S` for all `r`, then `grundy S = 0`.

After opening reduction (`opening` and `long_opening`), the openings `k = 1, 2, 3`
all reduce to two canonical P-positions (`22` and `17` cells). Every internal node's
move-reply table is verified purely in the Lean kernel (`decide`) on 25-bit masks and
compact packed witnesses — zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace OMA.Nim21_5x5

open Finset OMA.S_square_boards_in_two_dimensional_nim21
  OMA.R_square_boards_in_two_dimensional_nim21_R1
  OMA.R_square_boards_in_two_dimensional_nim21_R1_H2_R1

private def FULL : Nat := 33554431

private def toBoard (m : Nat) : Finset (ℕ × ℕ) :=
  (Icc 0 4 ×ˢ Icc 0 4).filter (fun p => m.testBit (5 * p.1 + p.2))

private lemma mem_toBoard {m : Nat} {p : ℕ × ℕ} :
    p ∈ toBoard m ↔ p.1 ≤ 4 ∧ p.2 ≤ 4 ∧ m.testBit (5 * p.1 + p.2) = true := by
  simp [toBoard, mem_filter, mem_product, mem_Icc, and_assoc]

private lemma toBoard_zero : toBoard 0 = ∅ := by
  ext p; simp [mem_toBoard]

private lemma grundy_zero_board : grundy (toBoard 0) = 0 := by
  rw [toBoard_zero, grundy_unfold]
  apply mex_eq_zero_of_notMem
  rintro ⟨T, ⟨⟨x, hx⟩, hsub, _⟩, _⟩
  exact absurd (hsub hx) (notMem_empty x)

private lemma board_shift_eq {S T : Finset (ℕ × ℕ)}
    (h : T.image (Prod.map (fun x => x + 1) (fun x => x + 1)) = S) :
    grundy S = grundy T := by
  rw [← h]
  exact grundy_relabel (fun x => x + 1) (fun x => x + 1)
    (fun a b e => by dsimp only at e; omega) (fun a b e => by dsimp only at e; omega) T

private lemma toBoard_opening_eq (k : Nat) (_hk : k ≤ 5) :
    grundy ((Icc 1 5 ×ˢ Icc 1 5) \ ({5} ×ˢ Icc 1 k)) =
    grundy (toBoard (FULL ^^^ (((1 <<< k) - 1) <<< 20))) := by
  apply board_shift_eq
  ext ⟨i, j⟩
  simp only [mem_image, mem_toBoard, mem_sdiff, mem_product, mem_Icc, mem_singleton]
  have hbit : ∀ a b : Nat, a ≤ 4 → b ≤ 4 →
      ((FULL ^^^ (((1 <<< k) - 1) <<< 20)).testBit (5 * a + b) = true ↔ ¬(a = 4 ∧ b < k)) := by
    intro a b ha hb
    rw [Nat.testBit_xor]
    have hf : FULL.testBit (5 * a + b) = true := by
      change (2 ^ 25 - 1).testBit (5 * a + b) = true
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
    rw [hf, Bool.true_xor, Bool.not_eq_true', Nat.testBit_shiftLeft]
    by_cases h20 : 20 ≤ 5 * a + b
    · have ha4 : a = 4 := by omega
      have hsub : 5 * a + b - 20 = b := by omega
      rw [decide_eq_true h20, Bool.true_and, hsub]
      have hp : (1 <<< k) - 1 = 2 ^ k - 1 := by simp [Nat.shiftLeft_eq]
      rw [hp, Nat.testBit_two_pow_sub_one]
      simp [ha4]
    · rw [decide_eq_false h20, Bool.false_and]
      simp; intro ha4; omega
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb, ht⟩, heq⟩
    simp only [Prod.map_apply, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hn := (hbit a b ha hb).mp ht
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
    rintro ⟨h1, _, h3⟩; exact hn ⟨by omega, by omega⟩
  · rintro ⟨⟨⟨hi1, hi5⟩, ⟨hj1, hj5⟩⟩, hn⟩
    refine ⟨(i - 1, j - 1), ⟨by omega, by omega,
      (hbit (i - 1) (j - 1) (by omega) (by omega)).mpr ?_⟩, ?_⟩
    · rintro ⟨ha, hb⟩; exact hn ⟨by omega, by omega, by omega⟩
    · exact Prod.ext (by dsimp; omega) (by dsimp; omega)

private lemma testBit_one_shiftLeft (n k : Nat) :
    (1 <<< n).testBit k = decide (n = k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : n = k
  · subst h; simp [Nat.testBit_zero]
  · by_cases hle : n ≤ k
    · have hgt : 1 < 2 ^ (k - n) := by
        calc (1 : Nat) < 2 ^ 1 := by omega
          _ ≤ 2 ^ (k - n) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [decide_eq_true hle, Bool.true_and, Nat.testBit_eq_false_of_lt hgt, decide_eq_false h]
    · rw [decide_eq_false hle, Bool.false_and, decide_eq_false h]

private lemma testBit_if_shift (P : Bool) (n k : Nat) :
    (if P then 1 <<< n else 0).testBit k = true ↔ P = true ∧ n = k := by
  cases P
  · simp
  · rw [if_pos rfl, testBit_one_shiftLeft]; simp

private lemma testBit_mask5 (b0 b1 b2 b3 b4 : Bool) (k : Nat) (hk : k ≤ 4) :
    ((if b0 then 1 <<< 0 else 0) |||
     (if b1 then 1 <<< 1 else 0) |||
     (if b2 then 1 <<< 2 else 0) |||
     (if b3 then 1 <<< 3 else 0) |||
     (if b4 then 1 <<< 4 else 0)).testBit k = true ↔
    (k = 0 ∧ b0 = true) ∨ (k = 1 ∧ b1 = true) ∨ (k = 2 ∧ b2 = true) ∨
    (k = 3 ∧ b3 = true) ∨ (k = 4 ∧ b4 = true) := by
  simp only [Nat.testBit_or, Bool.or_eq_true, testBit_if_shift]
  interval_cases k <;> simp

-- Packed 5-element permutations (3 bits per slot)
private def pAt (p i : Nat) : Nat := (p >>> (3 * i)) &&& 7

private def isPerm5 (p : Nat) : Bool :=
  let a := pAt p 0; let b := pAt p 1; let c := pAt p 2; let d := pAt p 3; let e := pAt p 4
  a < 5 && b < 5 && c < 5 && d < 5 && e < 5 &&
  a != b && a != c && a != d && a != e &&
  b != c && b != d && b != e &&
  c != d && c != e &&
  d != e

private def isInv5 (p : Nat) : Bool :=
  (pAt p 0 < 5) && (pAt p 1 < 5) && (pAt p 2 < 5) && (pAt p 3 < 5) && (pAt p 4 < 5) &&
  (pAt p (pAt p 0) == 0) && (pAt p (pAt p 1) == 1) && (pAt p (pAt p 2) == 2) &&
  (pAt p (pAt p 3) == 3) && (pAt p (pAt p 4) == 4)

private def isInvPair5 (f fi : Nat) : Bool :=
  (pAt f 0 < 5) && (pAt f 1 < 5) && (pAt f 2 < 5) && (pAt f 3 < 5) && (pAt f 4 < 5) &&
  (pAt fi 0 < 5) && (pAt fi 1 < 5) && (pAt fi 2 < 5) && (pAt fi 3 < 5) && (pAt fi 4 < 5) &&
  (pAt f (pAt fi 0) == 0) && (pAt f (pAt fi 1) == 1) && (pAt f (pAt fi 2) == 2) &&
  (pAt f (pAt fi 3) == 3) && (pAt f (pAt fi 4) == 4) &&
  (pAt fi (pAt f 0) == 0) && (pAt fi (pAt f 1) == 1) && (pAt fi (pAt f 2) == 2) &&
  (pAt fi (pAt f 3) == 3) && (pAt fi (pAt f 4) == 4)

private lemma isPerm5_spec {p : Nat} (h : isPerm5 p = true) :
    (∀ i ≤ 4, pAt p i ≤ 4) ∧ (∀ i ≤ 4, ∀ j ≤ 4, pAt p i = pAt p j → i = j) := by
  simp only [isPerm5, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  constructor
  · intro i hi; interval_cases i <;> omega
  · intro i hi j hj heq; interval_cases i <;> interval_cases j <;> simp_all

private lemma isInv5_spec {p : Nat} (h : isInv5 p = true) :
    (∀ i ≤ 4, pAt p i ≤ 4) ∧ (∀ i ≤ 4, pAt p (pAt p i) = i) := by
  simp only [isInv5, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  constructor <;> intro i hi <;> interval_cases i <;> omega

private lemma isInvPair5_spec {f fi : Nat} (h : isInvPair5 f fi = true) :
    (∀ i ≤ 4, pAt f i ≤ 4) ∧ (∀ i ≤ 4, pAt fi i ≤ 4) ∧
    (∀ i ≤ 4, pAt f (pAt fi i) = i) ∧ (∀ i ≤ 4, pAt fi (pAt f i) = i) := by
  simp only [isInvPair5, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i hi <;> interval_cases i <;> omega

private def ext5 (p : Nat) (i : Nat) : Nat := if i ≤ 4 then pAt p i else i

private lemma ext5_inj {p : Nat} (hb : ∀ i ≤ 4, pAt p i ≤ 4)
    (hi : ∀ i ≤ 4, ∀ j ≤ 4, pAt p i = pAt p j → i = j) : Function.Injective (ext5 p) := by
  intro a b h
  simp only [ext5] at h
  split_ifs at h with ha hb' hb'
  · exact hi a ha b hb' h
  · have := hb a ha; omega
  · have := hb b hb'; omega
  · exact h

private def rowMask (m r : Nat) : Nat := (m >>> (5 * r)) &&& 31

private def colMask (m c : Nat) : Nat :=
  (if m.testBit c then 1 <<< 0 else 0) |||
  (if m.testBit (5 + c) then 1 <<< 1 else 0) |||
  (if m.testBit (10 + c) then 1 <<< 2 else 0) |||
  (if m.testBit (15 + c) then 1 <<< 3 else 0) |||
  (if m.testBit (20 + c) then 1 <<< 4 else 0)

private lemma testBit_rowMask {m r c : Nat} (hc : c ≤ 4) :
    (rowMask m r).testBit c = m.testBit (5 * r + c) := by
  simp only [rowMask, Nat.testBit_and, Nat.testBit_shiftRight]
  have h31 : (31 : Nat).testBit c = true := by
    change (2 ^ 5 - 1).testBit c = true
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
  rw [h31, Bool.and_true]

private lemma testBit_colMask {m c r : Nat} (hr : r ≤ 4) :
    (colMask m c).testBit r = m.testBit (5 * r + c) := by
  apply Bool.eq_iff_iff.mpr
  rw [colMask, testBit_mask5 _ _ _ _ _ r hr]
  interval_cases r <;> simp

private def mapRowBits (rm g : Nat) : Nat :=
  (if rm.testBit 0 then 1 <<< pAt g 0 else 0) |||
  (if rm.testBit 1 then 1 <<< pAt g 1 else 0) |||
  (if rm.testBit 2 then 1 <<< pAt g 2 else 0) |||
  (if rm.testBit 3 then 1 <<< pAt g 3 else 0) |||
  (if rm.testBit 4 then 1 <<< pAt g 4 else 0)

private def applyRC (m f g : Nat) : Nat :=
  (mapRowBits (rowMask m 0) g <<< (5 * pAt f 0)) |||
  (mapRowBits (rowMask m 1) g <<< (5 * pAt f 1)) |||
  (mapRowBits (rowMask m 2) g <<< (5 * pAt f 2)) |||
  (mapRowBits (rowMask m 3) g <<< (5 * pAt f 3)) |||
  (mapRowBits (rowMask m 4) g <<< (5 * pAt f 4))

private def mapColToRow (rm g : Nat) : Nat :=
  (if rm.testBit 0 then 1 <<< (5 * pAt g 0) else 0) |||
  (if rm.testBit 1 then 1 <<< (5 * pAt g 1) else 0) |||
  (if rm.testBit 2 then 1 <<< (5 * pAt g 2) else 0) |||
  (if rm.testBit 3 then 1 <<< (5 * pAt g 3) else 0) |||
  (if rm.testBit 4 then 1 <<< (5 * pAt g 4) else 0)

private def applyT (m f g : Nat) : Nat :=
  (mapColToRow (rowMask m 0) g <<< pAt f 0) |||
  (mapColToRow (rowMask m 1) g <<< pAt f 1) |||
  (mapColToRow (rowMask m 2) g <<< pAt f 2) |||
  (mapColToRow (rowMask m 3) g <<< pAt f 3) |||
  (mapColToRow (rowMask m 4) g <<< pAt f 4)

private lemma testBit_mapRowBits {rm g k : Nat} :
    (mapRowBits rm g).testBit k = true ↔ ∃ c ≤ 4, rm.testBit c = true ∧ pAt g c = k := by
  simp only [mapRowBits, Nat.testBit_or, Bool.or_eq_true, testBit_if_shift]
  constructor
  · rintro ((((h0 | h1) | h2) | h3) | h4)
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, h1⟩
    · exact ⟨2, by omega, h2⟩
    · exact ⟨3, by omega, h3⟩
    · exact ⟨4, by omega, h4⟩
  · rintro ⟨c, hc, h⟩
    interval_cases c
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

private lemma testBit_mapColToRow {rm g k : Nat} :
    (mapColToRow rm g).testBit k = true ↔ ∃ c ≤ 4, rm.testBit c = true ∧ 5 * pAt g c = k := by
  simp only [mapColToRow, Nat.testBit_or, Bool.or_eq_true, testBit_if_shift]
  constructor
  · rintro ((((h0 | h1) | h2) | h3) | h4)
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, h1⟩
    · exact ⟨2, by omega, h2⟩
    · exact ⟨3, by omega, h3⟩
    · exact ⟨4, by omega, h4⟩
  · rintro ⟨c, hc, h⟩
    interval_cases c
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

private lemma testBit_applyRC {m f g a b : Nat}
    (hf : ∀ i ≤ 4, pAt f i ≤ 4) (hg : ∀ i ≤ 4, pAt g i ≤ 4)
    (_ha : a ≤ 4) (hb : b ≤ 4) :
    (applyRC m f g).testBit (5 * a + b) = true ↔
      ∃ r ≤ 4, ∃ c ≤ 4, m.testBit (5 * r + c) = true ∧ pAt f r = a ∧ pAt g c = b := by
  have helper : ∀ r ≤ 4,
      (mapRowBits (rowMask m r) g <<< (5 * pAt f r)).testBit (5 * a + b) = true ↔
        ∃ c ≤ 4, m.testBit (5 * r + c) = true ∧ pAt f r = a ∧ pAt g c = b := by
    intro r hr
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro ⟨hle, ht⟩
      obtain ⟨c, hc, hrc, hgc⟩ := testBit_mapRowBits.mp ht
      have := hg c hc; have := hf r hr
      exact ⟨c, hc, by rwa [← testBit_rowMask hc], by omega, by omega⟩
    · rintro ⟨c, hc, hmc, hfr, hgc⟩
      refine ⟨by omega, testBit_mapRowBits.mpr ⟨c, hc, ?_, by omega⟩⟩
      rwa [testBit_rowMask hc]
  simp only [applyRC, Nat.testBit_or, Bool.or_eq_true,
    helper 0 (by omega), helper 1 (by omega), helper 2 (by omega),
    helper 3 (by omega), helper 4 (by omega)]
  constructor
  · rintro ((((h0 | h1) | h2) | h3) | h4)
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, h1⟩
    · exact ⟨2, by omega, h2⟩
    · exact ⟨3, by omega, h3⟩
    · exact ⟨4, by omega, h4⟩
  · rintro ⟨r, hr, h⟩
    interval_cases r
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

private lemma testBit_applyT {m f g a b : Nat}
    (hf : ∀ i ≤ 4, pAt f i ≤ 4) (hg : ∀ i ≤ 4, pAt g i ≤ 4)
    (_ha : a ≤ 4) (hb : b ≤ 4) :
    (applyT m f g).testBit (5 * a + b) = true ↔
      ∃ r ≤ 4, ∃ c ≤ 4, m.testBit (5 * r + c) = true ∧ pAt f r = b ∧ pAt g c = a := by
  have helper : ∀ r ≤ 4,
      (mapColToRow (rowMask m r) g <<< pAt f r).testBit (5 * a + b) = true ↔
        ∃ c ≤ 4, m.testBit (5 * r + c) = true ∧ pAt f r = b ∧ pAt g c = a := by
    intro r hr
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro ⟨hle, ht⟩
      obtain ⟨c, hc, hrc, hgc⟩ := testBit_mapColToRow.mp ht
      have := hf r hr; have := hg c hc
      exact ⟨c, hc, by rwa [← testBit_rowMask hc], by omega, by omega⟩
    · rintro ⟨c, hc, hmc, hfr, hgc⟩
      refine ⟨by omega, testBit_mapColToRow.mpr ⟨c, hc, ?_, by omega⟩⟩
      rwa [testBit_rowMask hc]
  simp only [applyT, Nat.testBit_or, Bool.or_eq_true,
    helper 0 (by omega), helper 1 (by omega), helper 2 (by omega),
    helper 3 (by omega), helper 4 (by omega)]
  constructor
  · rintro ((((h0 | h1) | h2) | h3) | h4)
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, h1⟩
    · exact ⟨2, by omega, h2⟩
    · exact ⟨3, by omega, h3⟩
    · exact ⟨4, by omega, h4⟩
  · rintro ⟨r, hr, h⟩
    interval_cases r
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

private lemma toBoard_applyRC {m f g : Nat}
    (hf : ∀ i ≤ 4, pAt f i ≤ 4) (hg : ∀ i ≤ 4, pAt g i ≤ 4) :
    toBoard (applyRC m f g) = (toBoard m).image (Prod.map (ext5 f) (ext5 g)) := by
  ext ⟨a, b⟩
  simp only [mem_toBoard, mem_image]
  constructor
  · rintro ⟨ha, hb, ht⟩
    obtain ⟨r, hr, c, hc, hm, hfr, hgc⟩ := (testBit_applyRC hf hg ha hb).mp ht
    exact ⟨(r, c), ⟨hr, hc, hm⟩, Prod.ext (by simp [ext5, hr, hfr]) (by simp [ext5, hc, hgc])⟩
  · rintro ⟨⟨r, c⟩, ⟨hr, hc, hm⟩, heq⟩
    simp only [Prod.map_apply, Prod.mk.injEq, ext5, hr, hc, ↓reduceIte] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨hf r hr, hg c hc, (testBit_applyRC hf hg (hf r hr) (hg c hc)).mpr
      ⟨r, hr, c, hc, hm, rfl, rfl⟩⟩

private lemma toBoard_applyT {m f g : Nat}
    (hf : ∀ i ≤ 4, pAt f i ≤ 4) (hg : ∀ i ≤ 4, pAt g i ≤ 4) :
    toBoard (applyT m f g) = ((toBoard m).image (Prod.map (ext5 f) (ext5 g))).image Prod.swap := by
  ext ⟨a, b⟩
  simp only [mem_toBoard, mem_image]
  constructor
  · rintro ⟨ha, hb, ht⟩
    obtain ⟨r, hr, c, hc, hm, hfr, hgc⟩ := (testBit_applyT hf hg ha hb).mp ht
    exact ⟨(b, a), ⟨(r, c), ⟨hr, hc, hm⟩, Prod.ext (by simp [ext5, hr, hfr]) (by simp [ext5, hc, hgc])⟩, rfl⟩
  · rintro ⟨⟨x, y⟩, ⟨⟨r, c⟩, ⟨hr, hc, hm⟩, h1⟩, h2⟩
    simp only [Prod.map_apply, Prod.mk.injEq, ext5, hr, hc, ↓reduceIte] at h1
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨hg c hc, hf r hr, (testBit_applyT hf hg (hg c hc) (hf r hr)).mpr
      ⟨r, hr, c, hc, hm, rfl, rfl⟩⟩

private lemma grundy_applyRC_eq {m f g : Nat} (hp : isPerm5 f = true) (hq : isPerm5 g = true) :
    grundy (toBoard (applyRC m f g)) = grundy (toBoard m) := by
  obtain ⟨hf, hfi⟩ := isPerm5_spec hp
  obtain ⟨hg, hgi⟩ := isPerm5_spec hq
  rw [toBoard_applyRC hf hg]
  exact grundy_relabel (ext5 f) (ext5 g) (ext5_inj hf hfi) (ext5_inj hg hgi) _

private lemma grundy_applyT_eq {m f g : Nat} (hp : isPerm5 f = true) (hq : isPerm5 g = true) :
    grundy (toBoard (applyT m f g)) = grundy (toBoard m) := by
  obtain ⟨hf, hfi⟩ := isPerm5_spec hp
  obtain ⟨hg, hgi⟩ := isPerm5_spec hq
  rw [toBoard_applyT hf hg, grundy_transpose]
  exact grundy_relabel (ext5 f) (ext5 g) (ext5_inj hf hfi) (ext5_inj hg hgi) _

-- Elementary pairing base lemmas (Type 1 & Type 2)
private def checkSym1 (m f g : Nat) : Bool :=
  isInv5 f && isInv5 g && (applyRC m f g == m) &&
  ((rowMask m 0 == 0) || (pAt f 0 != 0)) &&
  ((rowMask m 1 == 0) || (pAt f 1 != 1)) &&
  ((rowMask m 2 == 0) || (pAt f 2 != 2)) &&
  ((rowMask m 3 == 0) || (pAt f 3 != 3)) &&
  ((rowMask m 4 == 0) || (pAt f 4 != 4)) &&
  ((colMask m 0 == 0) || (pAt g 0 != 0)) &&
  ((colMask m 1 == 0) || (pAt g 1 != 1)) &&
  ((colMask m 2 == 0) || (pAt g 2 != 2)) &&
  ((colMask m 3 == 0) || (pAt g 3 != 3)) &&
  ((colMask m 4 == 0) || (pAt g 4 != 4))

private def checkSym2 (m f fi : Nat) : Bool :=
  isInvPair5 f fi && (applyT m fi f == m) &&
  (!m.testBit (0 + pAt fi 0)) &&
  (!m.testBit (5 + pAt fi 1)) &&
  (!m.testBit (10 + pAt fi 2)) &&
  (!m.testBit (15 + pAt fi 3)) &&
  (!m.testBit (20 + pAt fi 4))

private lemma sym1_core {f g : ℕ → ℕ}
    (hf : ∀ x, f (f x) = x) (hg : ∀ x, g (g x) = x) :
    ∀ k : ℕ, ∀ S : Finset (ℕ × ℕ), S.card = k →
      (∀ p ∈ S, (f p.1, g p.2) ∈ S ∧ f p.1 ≠ p.1 ∧ g p.2 ≠ p.2) →
      grundy S = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hk hS
    rw [grundy_unfold]
    apply mex_eq_zero_of_notMem
    rintro ⟨T, ⟨hTne, hTS, hTline⟩, hT0⟩
    let F : ℕ × ℕ → ℕ × ℕ := fun p => (f p.1, g p.2)
    have hF_inv : ∀ p, F (F p) = p := fun p => Prod.ext (hf p.1) (hg p.2)
    let T' := T.image F
    have hdisj : ∀ p ∈ T, F p ∉ T := by
      intro p hp hq
      have ⟨_, hfx, hgy⟩ := hS p (hTS hp)
      rcases hTline with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact hfx ((hi (F p) hq).trans (hi p hp).symm)
      · exact hgy ((hj (F p) hq).trans (hj p hp).symm)
    have hsub : T' ⊆ S \ T := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      exact mem_sdiff.mpr ⟨(hS p (hTS hp)).1, hdisj p hp⟩
    have hlegal : IsLegalRemoval (S \ T) T' := by
      refine ⟨hTne.image _, hsub, ?_⟩
      rcases hTline with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact Or.inl ⟨f i, fun q hq => by obtain ⟨p, hp, rfl⟩ := mem_image.mp hq; simp [F, hi p hp]⟩
      · exact Or.inr ⟨g j, fun q hq => by obtain ⟨p, hp, rfl⟩ := mem_image.mp hq; simp [F, hj p hp]⟩
    have hcard : ((S \ T) \ T').card < k := by
      rw [← hk]
      calc ((S \ T) \ T').card ≤ (S \ T).card := card_le_card sdiff_subset
        _ < S.card := card_lt_card (sdiff_ssubset hTS hTne)
    have hR0 : grundy ((S \ T) \ T') = 0 := by
      refine ih _ hcard _ rfl ?_
      intro p hp
      obtain ⟨hpST, hpT'⟩ := mem_sdiff.mp hp
      obtain ⟨hpS, hpT⟩ := mem_sdiff.mp hpST
      have ⟨hFpS, hfx, hgy⟩ := hS p hpS
      refine ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hFpS, ?_⟩, ?_⟩, hfx, hgy⟩
      · intro hq; apply hpT'; exact mem_image.mpr ⟨F p, hq, hF_inv p⟩
      · intro hq; obtain ⟨r, hr, hreq⟩ := mem_image.mp hq
        apply hpT
        have : r = p := by
          have := congrArg F hreq
          rw [hF_inv, hF_inv] at this
          exact this
        rw [← this]; exact hr
    exact grundy_ne_zero_of_move (S \ T) T' hlegal hR0 hT0

private lemma sym2_core {f fi : ℕ → ℕ}
    (h1 : ∀ x, f (fi x) = x) (h2 : ∀ x, fi (f x) = x) :
    ∀ k : ℕ, ∀ S : Finset (ℕ × ℕ), S.card = k →
      (∀ p ∈ S, (f p.2, fi p.1) ∈ S ∧ fi p.1 ≠ p.2) →
      grundy S = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hk hS
    rw [grundy_unfold]
    apply mex_eq_zero_of_notMem
    rintro ⟨T, ⟨hTne, hTS, hTline⟩, hT0⟩
    let F : ℕ × ℕ → ℕ × ℕ := fun p => (f p.2, fi p.1)
    have hF_inv : ∀ p, F (F p) = p := fun p => Prod.ext (h1 p.1) (h2 p.2)
    let T' := T.image F
    have hdisj : ∀ p ∈ T, F p ∉ T := by
      intro p hp hq
      rcases hTline with ⟨i, hi⟩ | ⟨j, hj⟩
      · have hpi := hi p hp
        have hqi := hi (F p) hq
        simp only [F] at hqi
        exact (hS (F p) (hTS hq)).2 (by simp [F, hqi, hpi])
      · have hpj := hj p hp
        have hqj := hj (F p) hq
        simp only [F] at hqj
        exact (hS p (hTS hp)).2 (by rw [hqj, hpj])
    have hsub : T' ⊆ S \ T := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      exact mem_sdiff.mpr ⟨(hS p (hTS hp)).1, hdisj p hp⟩
    have hlegal : IsLegalRemoval (S \ T) T' := by
      refine ⟨hTne.image _, hsub, ?_⟩
      rcases hTline with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact Or.inr ⟨fi i, fun q hq => by obtain ⟨p, hp, rfl⟩ := mem_image.mp hq; simp [F, hi p hp]⟩
      · exact Or.inl ⟨f j, fun q hq => by obtain ⟨p, hp, rfl⟩ := mem_image.mp hq; simp [F, hj p hp]⟩
    have hcard : ((S \ T) \ T').card < k := by
      rw [← hk]
      calc ((S \ T) \ T').card ≤ (S \ T).card := card_le_card sdiff_subset
        _ < S.card := card_lt_card (sdiff_ssubset hTS hTne)
    have hR0 : grundy ((S \ T) \ T') = 0 := by
      refine ih _ hcard _ rfl ?_
      intro p hp
      obtain ⟨hpST, hpT'⟩ := mem_sdiff.mp hp
      obtain ⟨hpS, hpT⟩ := mem_sdiff.mp hpST
      have ⟨hFpS, hne⟩ := hS p hpS
      refine ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hFpS, ?_⟩, ?_⟩, hne⟩
      · intro hq; apply hpT'; exact mem_image.mpr ⟨F p, hq, hF_inv p⟩
      · intro hq; obtain ⟨r, hr, hreq⟩ := mem_image.mp hq
        apply hpT
        have : r = p := by
          have := congrArg F hreq
          rw [hF_inv, hF_inv] at this
          exact this
        rw [← this]; exact hr
    exact grundy_ne_zero_of_move (S \ T) T' hlegal hR0 hT0

private lemma checkSym1_sound {m f g : Nat} (h : checkSym1 m f g = true) :
    grundy (toBoard m) = 0 := by
  simp only [checkSym1, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hf0, hg0⟩, hEq⟩, hr0⟩, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := h
  obtain ⟨hfb, hfi⟩ := isInv5_spec hf0
  obtain ⟨hgb, hgi⟩ := isInv5_spec hg0
  have hfinv : ∀ x, ext5 f (ext5 f x) = x := by
    intro x
    by_cases hx : x ≤ 4
    · simp only [ext5, hx, hfb x hx, ↓reduceIte]; exact hfi x hx
    · simp only [ext5, hx, ↓reduceIte]
  have hginv : ∀ x, ext5 g (ext5 g x) = x := by
    intro x
    by_cases hx : x ≤ 4
    · simp only [ext5, hx, hgb x hx, ↓reduceIte]; exact hgi x hx
    · simp only [ext5, hx, ↓reduceIte]
  refine sym1_core hfinv hginv (toBoard m).card (toBoard m) rfl ?_
  rintro ⟨r, c⟩ hp
  obtain ⟨hr, hc, hm⟩ := mem_toBoard.mp hp
  have hrow_ne : rowMask m r ≠ 0 := by
    intro hz
    have := congrArg (fun n => n.testBit c) hz
    rw [testBit_rowMask hc, hm, Nat.zero_testBit] at this; contradiction
  have hcol_ne : colMask m c ≠ 0 := by
    intro hz
    have := congrArg (fun n => n.testBit r) hz
    rw [testBit_colMask hr, hm, Nat.zero_testBit] at this; contradiction
  have hfr_ne : pAt f r ≠ r := by
    interval_cases r
    · exact hr0.resolve_left hrow_ne
    · exact hr1.resolve_left hrow_ne
    · exact hr2.resolve_left hrow_ne
    · exact hr3.resolve_left hrow_ne
    · exact hr4.resolve_left hrow_ne
  have hgc_ne : pAt g c ≠ c := by
    interval_cases c
    · exact hc0.resolve_left hcol_ne
    · exact hc1.resolve_left hcol_ne
    · exact hc2.resolve_left hcol_ne
    · exact hc3.resolve_left hcol_ne
    · exact hc4.resolve_left hcol_ne
  refine ⟨mem_toBoard.mpr ⟨by simp [ext5, hr]; exact hfb r hr,
    by simp [ext5, hc]; exact hgb c hc, ?_⟩,
    by simpa [ext5, hr] using hfr_ne, by simpa [ext5, hc] using hgc_ne⟩
  simp only [ext5, hr, hc, ↓reduceIte]
  rw [← hEq]
  exact (testBit_applyRC hfb hgb (hfb r hr) (hgb c hc)).mpr ⟨r, hr, c, hc, hm, rfl, rfl⟩

private lemma checkSym2_sound {m f fi : Nat} (h : checkSym2 m f fi = true) :
    grundy (toBoard m) = 0 := by
  simp only [checkSym2, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hp, hEq⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨hfb, hfib, h1', h2'⟩ := isInvPair5_spec hp
  have hf1 : ∀ x, ext5 f (ext5 fi x) = x := by
    intro x
    by_cases hx : x ≤ 4
    · simp only [ext5, hx, hfib x hx, ↓reduceIte]; exact h1' x hx
    · simp only [ext5, hx, ↓reduceIte]
  have hf2 : ∀ x, ext5 fi (ext5 f x) = x := by
    intro x
    by_cases hx : x ≤ 4
    · simp only [ext5, hx, hfb x hx, ↓reduceIte]; exact h2' x hx
    · simp only [ext5, hx, ↓reduceIte]
  refine sym2_core hf1 hf2 (toBoard m).card (toBoard m) rfl ?_
  rintro ⟨r, c⟩ hmem
  obtain ⟨hr, hc, hm⟩ := mem_toBoard.mp hmem
  refine ⟨mem_toBoard.mpr ⟨by simp [ext5, hc]; exact hfb c hc,
    by simp [ext5, hr]; exact hfib r hr, ?_⟩, ?_⟩
  · simp only [ext5, hr, hc, ↓reduceIte]
    rw [← hEq]
    exact (testBit_applyT hfib hfb (hfb c hc) (hfib r hr)).mpr ⟨r, hr, c, hc, hm, rfl, rfl⟩
  · simp only [ext5, hr, ↓reduceIte]
    intro heq
    rw [← heq] at hm
    interval_cases r <;> dsimp only at hm
    · rw [h0] at hm; contradiction
    · rw [h1] at hm; contradiction
    · rw [h2] at hm; contradiction
    · rw [h3] at hm; contradiction
    · rw [h4] at hm; contradiction

-- Move decoding and witness checking
private def decodeLine (isCol : Bool) (line sub : Nat) : Nat :=
  if !isCol then sub <<< (5 * line)
  else
    (if sub.testBit 0 then 1 <<< (5 * 0 + line) else 0) |||
    (if sub.testBit 1 then 1 <<< (5 * 1 + line) else 0) |||
    (if sub.testBit 2 then 1 <<< (5 * 2 + line) else 0) |||
    (if sub.testBit 3 then 1 <<< (5 * 3 + line) else 0) |||
    (if sub.testBit 4 then 1 <<< (5 * 4 + line) else 0)

private lemma testBit_decodeLine_row' {line sub a b : Nat}
    (hl : line ≤ 4) (hs : sub < 32) (_ha : a ≤ 4) (hb : b ≤ 4) :
    (decodeLine false line sub).testBit (5 * a + b) = true ↔ a = line ∧ sub.testBit b = true := by
  simp only [decodeLine, Bool.not_false, ↓reduceIte, Nat.testBit_shiftLeft,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨hle, ht⟩
    have hlt : 5 * a + b - 5 * line < 5 := by
      by_contra hge
      have hpow : (2 : Nat) ^ 5 ≤ 2 ^ (5 * a + b - 5 * line) :=
        Nat.pow_le_pow_right (by omega) (show 5 ≤ 5 * a + b - 5 * line by omega)
      have hf : sub.testBit (5 * a + b - 5 * line) = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (show sub < 2 ^ 5 by omega) hpow)
      rw [hf] at ht; contradiction
    have hal : a = line := by omega
    subst hal
    exact ⟨rfl, by simpa using ht⟩
  · rintro ⟨rfl, ht⟩
    exact ⟨by omega, by simpa using ht⟩

private lemma testBit_decodeLine_col' {line sub a b : Nat}
    (hl : line ≤ 4) (ha : a ≤ 4) (hb : b ≤ 4) :
    (decodeLine true line sub).testBit (5 * a + b) = true ↔ b = line ∧ sub.testBit a = true := by
  simp only [decodeLine, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or,
    Bool.or_eq_true, testBit_if_shift]
  constructor
  · rintro ((((⟨hs, he⟩ | ⟨hs, he⟩) | ⟨hs, he⟩) | ⟨hs, he⟩) | ⟨hs, he⟩)
    · refine ⟨by omega, ?_⟩; rwa [show a = 0 by omega]
    · refine ⟨by omega, ?_⟩; rwa [show a = 1 by omega]
    · refine ⟨by omega, ?_⟩; rwa [show a = 2 by omega]
    · refine ⟨by omega, ?_⟩; rwa [show a = 3 by omega]
    · refine ⟨by omega, ?_⟩; rwa [show a = 4 by omega]
  · rintro ⟨rfl, ht⟩
    interval_cases a
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨ht, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨ht, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨ht, rfl⟩))
    · exact Or.inl (Or.inr ⟨ht, rfl⟩)
    · exact Or.inr ⟨ht, rfl⟩

private lemma decodeLine_legal {m : Nat} {isCol : Bool} {line sub : Nat}
    (hl : line ≤ 4) (hne : 0 < sub) (hs : sub < 32)
    (hsub : (sub &&& (if isCol then colMask m line else rowMask m line)) = sub) :
    IsLegalRemoval (toBoard m) (toBoard (decodeLine isCol line sub)) := by
  have hbit_ne : ∃ k ≤ 4, sub.testBit k = true := by
    by_contra hall
    push Not at hall
    have hz : sub = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      by_cases hi : i ≤ 4
      · exact Bool.eq_false_iff.mpr (hall i hi)
      · have hpow : (2 : Nat) ^ 5 ≤ 2 ^ i :=
          Nat.pow_le_pow_right (by omega) (show 5 ≤ i by omega)
        exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (show sub < 2 ^ 5 by omega) hpow)
    omega
  obtain ⟨k, hk, hkb⟩ := hbit_ne
  cases isCol
  · simp only [Bool.false_eq_true, ↓reduceIte] at hsub
    refine ⟨⟨(line, k), mem_toBoard.mpr ⟨hl, hk, (testBit_decodeLine_row' hl hs hl hk).mpr ⟨rfl, hkb⟩⟩⟩, ?_, ?_⟩
    · intro ⟨a, b⟩ hp
      obtain ⟨ha, hb, ht⟩ := mem_toBoard.mp hp
      obtain ⟨rfl, hsb⟩ := (testBit_decodeLine_row' hl hs ha hb).mp ht
      refine mem_toBoard.mpr ⟨ha, hb, ?_⟩
      have := congrArg (fun n => n.testBit b) hsub
      rw [Nat.testBit_and, hsb, Bool.true_and, testBit_rowMask hb] at this
      exact this
    · exact Or.inl ⟨line, fun ⟨a, b⟩ hp => by
        obtain ⟨ha, hb, ht⟩ := mem_toBoard.mp hp
        exact ((testBit_decodeLine_row' hl hs ha hb).mp ht).1⟩
  · simp only [↓reduceIte] at hsub
    refine ⟨⟨(k, line), mem_toBoard.mpr ⟨hk, hl, (testBit_decodeLine_col' hl hk hl).mpr ⟨rfl, hkb⟩⟩⟩, ?_, ?_⟩
    · intro ⟨a, b⟩ hp
      obtain ⟨ha, hb, ht⟩ := mem_toBoard.mp hp
      obtain ⟨rfl, hsa⟩ := (testBit_decodeLine_col' hl ha hb).mp ht
      refine mem_toBoard.mpr ⟨ha, hb, ?_⟩
      have := congrArg (fun n => n.testBit a) hsub
      rw [Nat.testBit_and, hsa, Bool.true_and, testBit_colMask ha] at this
      exact this
    · exact Or.inr ⟨line, fun ⟨a, b⟩ hp => by
        obtain ⟨ha, hb, ht⟩ := mem_toBoard.mp hp
        exact ((testBit_decodeLine_col' hl ha hb).mp ht).1⟩

private lemma toBoard_xor_of_subset {m u : Nat} (h : (u &&& m) = u) :
    toBoard (m ^^^ u) = toBoard m \ toBoard u := by
  ext ⟨a, b⟩
  simp only [mem_toBoard, mem_sdiff]
  constructor
  · rintro ⟨ha, hb, ht⟩
    rw [Nat.testBit_xor] at ht
    have hu := congrArg (fun n => n.testBit (5 * a + b)) h
    rw [Nat.testBit_and] at hu
    cases hm : m.testBit (5 * a + b) <;> cases htb : u.testBit (5 * a + b) <;> simp_all
  · rintro ⟨⟨ha, hb, hm⟩, hn⟩
    have huf : u.testBit (5 * a + b) = false := by
      cases htb : u.testBit (5 * a + b)
      · rfl
      · exact absurd ⟨ha, hb, htb⟩ hn
    exact ⟨ha, hb, by rw [Nat.testBit_xor, hm, huf]; rfl⟩

private lemma and_eq_self_of_line {m : Nat} {isCol : Bool} {line sub : Nat}
    (hl : line ≤ 4) (hs : sub < 32)
    (hsub : (sub &&& (if isCol then colMask m line else rowMask m line)) = sub) :
    (decodeLine isCol line sub &&& m) = decodeLine isCol line sub := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 25
  · let a := i / 5
    let b := i % 5
    have ha : a ≤ 4 := by omega
    have hb : b ≤ 4 := by omega
    have heq : 5 * a + b = i := by omega
    rw [← heq]
    cases isCol
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsub
      cases hd : (decodeLine false line sub).testBit (5 * a + b)
      · simp
      · obtain ⟨rfl, hsb⟩ := (testBit_decodeLine_row' hl hs ha hb).mp hd
        have := congrArg (fun n => n.testBit b) hsub
        rw [Nat.testBit_and, hsb, Bool.true_and, testBit_rowMask hb] at this
        simp [this]
    · simp only [↓reduceIte] at hsub
      cases hd : (decodeLine true line sub).testBit (5 * a + b)
      · simp
      · obtain ⟨rfl, hsa⟩ := (testBit_decodeLine_col' hl ha hb).mp hd
        have := congrArg (fun n => n.testBit a) hsub
        rw [Nat.testBit_and, hsa, Bool.true_and, testBit_colMask ha] at this
        simp [this]
  · have hlt : decodeLine isCol line sub < 2 ^ 25 := by
      cases isCol
      · simp only [decodeLine, Bool.not_false, ↓reduceIte, Nat.shiftLeft_eq]
        have : sub * 2 ^ (5 * line) < 32 * 2 ^ 20 := by
          calc sub * 2 ^ (5 * line) < 32 * 2 ^ (5 * line) := Nat.mul_lt_mul_of_pos_right hs (by positivity)
            _ ≤ 32 * 2 ^ 20 := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      · simp only [decodeLine, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hbit_lt : ∀ r ≤ 4, (if sub.testBit r then 1 <<< (5 * r + line) else 0) < 2 ^ 25 := by
          intro r hr; split_ifs
          · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
          · positivity
        exact Nat.or_lt_two_pow
          (Nat.or_lt_two_pow
            (Nat.or_lt_two_pow
              (Nat.or_lt_two_pow (hbit_lt 0 (by omega)) (hbit_lt 1 (by omega)))
              (hbit_lt 2 (by omega)))
            (hbit_lt 3 (by omega)))
          (hbit_lt 4 (by omega))
    have hpow : (2 : Nat) ^ 25 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have hf : (decodeLine isCol line sub).testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt hpow)
    simp [hf]

private def checkOne (nxt : Nat) (targets : List Nat) (w : Nat) : Bool :=
  let risCol := (w >>> 8) &&& 1 == 1
  let rline := (w >>> 5) &&& 7
  let rsub := w &&& 31
  let lmask := if risCol then colMask nxt rline else rowMask nxt rline
  let rmv := decodeLine risCol rline rsub
  let nxt2 := nxt ^^^ rmv
  let tag := (w >>> 9) &&& 3
  (rline < 5) && (0 < rsub) && ((rsub &&& lmask) == rsub) &&
  match tag with
  | 0 => nxt2 == 0
  | 1 => checkSym1 nxt2 ((w >>> 11) &&& 32767) ((w >>> 26) &&& 32767)
  | 2 => checkSym2 nxt2 ((w >>> 11) &&& 32767) ((w >>> 26) &&& 32767)
  | _ =>
    let tr := (w >>> 11) &&& 1 == 1
    let f := (w >>> 12) &&& 32767
    let g := (w >>> 27) &&& 32767
    let tidx := (w >>> 42) &&& 255
    match targets[tidx]? with
    | none => false
    | some t => isPerm5 f && isPerm5 g && ((if tr then applyT nxt2 f g else applyRC nxt2 f g) == t)

private lemma checkOne_sound {nxt : Nat} {targets : List Nat} {w : Nat}
    (ht : ∀ t ∈ targets, grundy (toBoard t) = 0)
    (hc : checkOne nxt targets w = true) :
    grundy (toBoard nxt) ≠ 0 := by
  dsimp only [checkOne] at hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hrl, hpos⟩, hsub⟩, htail⟩ := hc
  let risCol := ((w >>> 8) &&& 1 == 1)
  let rline := (w >>> 5) &&& 7
  let rsub := w &&& 31
  let rmv := decodeLine risCol rline rsub
  have hrl' : rline ≤ 4 := Nat.le_of_lt_succ hrl
  have hrs : rsub < 32 := Nat.lt_succ_of_le Nat.and_le_right
  have hsub' : (rsub &&& (if risCol then colMask nxt rline else rowMask nxt rline)) = rsub := by
    simpa [risCol, rline, rsub] using hsub
  have hleg := decodeLine_legal (m := nxt) (isCol := risCol) hrl' hpos hrs hsub'
  have hand := and_eq_self_of_line (m := nxt) (isCol := risCol) hrl' hrs hsub'
  have hsd := toBoard_xor_of_subset hand
  apply grundy_ne_zero_of_move (toBoard nxt) (toBoard rmv) hleg
  rw [← hsd]
  split at htail
  · rw [beq_iff_eq.mp htail]; exact grundy_zero_board
  · exact checkSym1_sound htail
  · exact checkSym2_sound htail
  · split at htail
    · contradiction
    · rename_i t heqt
      simp only [Bool.and_eq_true, beq_iff_eq] at htail
      obtain ⟨⟨hpf, hpg⟩, heq⟩ := htail
      have hmem : t ∈ targets := List.mem_of_getElem? heqt
      have hgt : grundy (toBoard t) = 0 := ht t hmem
      rw [← heq] at hgt
      by_cases htr : ((w >>> 11) &&& 1 = 1)
      · simp only [htr, ↓reduceIte] at hgt
        rwa [grundy_applyT_eq hpf hpg] at hgt
      · simp only [htr, ↓reduceIte] at hgt
        rwa [grundy_applyRC_eq hpf hpg] at hgt

private def checkLine (isCol : Bool) (m line lmask : Nat) (targets : List Nat) :
    Nat → List Nat → Option (List Nat)
  | 0, ws => some ws
  | n + 1, ws =>
    let sub := 31 - n
    if (sub &&& lmask) == sub then
      match ws with
      | [] => none
      | w :: ws' =>
        if checkOne (m ^^^ decodeLine isCol line sub) targets w then
          checkLine isCol m line lmask targets n ws'
        else none
    else
      checkLine isCol m line lmask targets n ws

private lemma checkLine_sound (isCol : Bool) (m line lmask : Nat) (targets : List Nat)
    (ht : ∀ t ∈ targets, grundy (toBoard t) = 0) :
    ∀ n ws ws', checkLine isCol m line lmask targets n ws = some ws' →
      ∀ sub, 31 - n < sub → sub ≤ 31 → (sub &&& lmask) = sub →
        grundy (toBoard (m ^^^ decodeLine isCol line sub)) ≠ 0 := by
  intro n
  induction n with
  | zero => intro ws ws' _ sub hlo hhi _; omega
  | succ n ih =>
    intro ws ws' hc sub hlo hhi hsub
    dsimp only [checkLine] at hc
    by_cases hcur : ((31 - n) &&& lmask) = 31 - n
    · rw [if_pos (beq_iff_eq.mpr hcur)] at hc
      cases ws with
      | nil => contradiction
      | cons w ws1 =>
        dsimp only at hc
        split_ifs at hc with ho
        · by_cases heq : sub = 31 - n
          · subst heq; exact checkOne_sound ht ho
          · exact ih ws1 ws' hc sub (by omega) hhi hsub
    · rw [if_neg (fun h => hcur (beq_iff_eq.mp h))] at hc
      by_cases heq : sub = 31 - n
      · subst heq; exact absurd hsub hcur
      · exact ih ws ws' hc sub (by omega) hhi hsub

private def checkAllMoves (m : Nat) (targets : List Nat) (ws : List Nat) : Bool :=
  let s0 := checkLine false m 0 (rowMask m 0) targets 31 ws
  let s1 := s0.bind (checkLine false m 1 (rowMask m 1) targets 31)
  let s2 := s1.bind (checkLine false m 2 (rowMask m 2) targets 31)
  let s3 := s2.bind (checkLine false m 3 (rowMask m 3) targets 31)
  let s4 := s3.bind (checkLine false m 4 (rowMask m 4) targets 31)
  let c0 := s4.bind (checkLine true m 0 (colMask m 0) targets 31)
  let c1 := c0.bind (checkLine true m 1 (colMask m 1) targets 31)
  let c2 := c1.bind (checkLine true m 2 (colMask m 2) targets 31)
  let c3 := c2.bind (checkLine true m 3 (colMask m 3) targets 31)
  let c4 := c3.bind (checkLine true m 4 (colMask m 4) targets 31)
  c4.isSome

private lemma sub5_lt (b0 b1 b2 b3 b4 : Bool) :
    ((if b0 then 1 <<< 0 else 0) |||
     (if b1 then 1 <<< 1 else 0) |||
     (if b2 then 1 <<< 2 else 0) |||
     (if b3 then 1 <<< 3 else 0) |||
     (if b4 then 1 <<< 4 else 0)) < 2 ^ 5 := by
  have hb : ∀ (b : Bool) (k : Nat), k < 5 → (if b then 1 <<< k else 0) < 2 ^ 5 := by
    intro b k hk; cases b
    · simp
    · simp [Nat.shiftLeft_eq]; exact Nat.pow_lt_pow_right (by omega) hk
  exact Nat.or_lt_two_pow
    (Nat.or_lt_two_pow
      (Nat.or_lt_two_pow
        (Nat.or_lt_two_pow (hb b0 0 (by omega)) (hb b1 1 (by omega)))
        (hb b2 2 (by omega)))
      (hb b3 3 (by omega)))
    (hb b4 4 (by omega))

private lemma node_sound (m : Nat) (targets : List Nat) (ws : List Nat)
    (ht : ∀ t ∈ targets, grundy (toBoard t) = 0)
    (hc : checkAllMoves m targets ws = true) :
    grundy (toBoard m) = 0 := by
  dsimp only [checkAllMoves] at hc
  obtain ⟨w0, h0⟩ := Option.isSome_iff_exists.mp hc
  simp only [Option.bind_eq_some_iff] at h0
  obtain ⟨w9, ⟨w8, ⟨w7, ⟨w6, ⟨w5, ⟨w4, ⟨w3, ⟨w2, ⟨w1,
    hr0, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩ := h0
  rw [grundy_unfold]
  apply mex_eq_zero_of_notMem
  rintro ⟨T, ⟨⟨p0, hp0⟩, hTS, hTline⟩, hT0⟩
  rcases hTline with ⟨r, hrow⟩ | ⟨c, hcol⟩
  · have hr : r ≤ 4 := by have := (mem_toBoard.mp (hTS hp0)).1; rw [← hrow p0 hp0]; exact this
    let sub :=
      (if decide ((r, 0) ∈ T) then 1 <<< 0 else 0) |||
      (if decide ((r, 1) ∈ T) then 1 <<< 1 else 0) |||
      (if decide ((r, 2) ∈ T) then 1 <<< 2 else 0) |||
      (if decide ((r, 3) ∈ T) then 1 <<< 3 else 0) |||
      (if decide ((r, 4) ∈ T) then 1 <<< 4 else 0)
    have hsub_bit : ∀ b ≤ 4, sub.testBit b = true ↔ (r, b) ∈ T := by
      intro b hb
      dsimp only [sub]
      rw [testBit_mask5 _ _ _ _ _ b hb]
      interval_cases b <;> simp
    have hsub_lt : sub < 32 := sub5_lt _ _ _ _ _
    have hsub_pos : 0 < sub := by
      have hp0' := mem_toBoard.mp (hTS hp0)
      have heq0 : p0 = (r, p0.2) := Prod.ext (hrow p0 hp0) rfl
      have htb := (hsub_bit p0.2 hp0'.2.1).mpr (heq0 ▸ hp0)
      by_contra hz
      have : sub = 0 := by omega
      rw [this, Nat.zero_testBit] at htb; contradiction
    have hsub_and : (sub &&& rowMask m r) = sub := by
      apply Nat.eq_of_testBit_eq; intro b
      rw [Nat.testBit_and]
      by_cases hb : b ≤ 4
      · cases htb : sub.testBit b
        · simp
        · have hmem := (hsub_bit b hb).mp htb
          rw [Bool.true_and, testBit_rowMask hb]
          exact (mem_toBoard.mp (hTS hmem)).2.2
      · have hpow : (2 : Nat) ^ 5 ≤ 2 ^ b :=
          Nat.pow_le_pow_right (by omega) (show 5 ≤ b by omega)
        have : sub.testBit b = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (show sub < 2 ^ 5 by omega) hpow)
        simp [this]
    have hTeq : T = toBoard (decodeLine false r sub) := by
      ext ⟨a, b⟩
      simp only [mem_toBoard]
      constructor
      · intro hp
        have hm := mem_toBoard.mp (hTS hp)
        have ha : a = r := hrow (a, b) hp
        subst ha
        exact ⟨hm.1, hm.2.1, (testBit_decodeLine_row' hr hsub_lt hm.1 hm.2.1).mpr
          ⟨rfl, (hsub_bit b hm.2.1).mpr hp⟩⟩
      · rintro ⟨ha, hb, ht'⟩
        obtain ⟨rfl, hsb⟩ := (testBit_decodeLine_row' hr hsub_lt ha hb).mp ht'
        exact (hsub_bit b hb).mp hsb
    have hand := and_eq_self_of_line (m := m) (isCol := false) hr hsub_lt hsub_and
    rw [hTeq, ← toBoard_xor_of_subset hand] at hT0
    interval_cases r
    · exact checkLine_sound false m 0 _ targets ht 31 _ _ hr0 sub (by omega) (by omega) hsub_and hT0
    · exact checkLine_sound false m 1 _ targets ht 31 _ _ hr1 sub (by omega) (by omega) hsub_and hT0
    · exact checkLine_sound false m 2 _ targets ht 31 _ _ hr2 sub (by omega) (by omega) hsub_and hT0
    · exact checkLine_sound false m 3 _ targets ht 31 _ _ hr3 sub (by omega) (by omega) hsub_and hT0
    · exact checkLine_sound false m 4 _ targets ht 31 _ _ hr4 sub (by omega) (by omega) hsub_and hT0
  · have hc' : c ≤ 4 := by have := (mem_toBoard.mp (hTS hp0)).2.1; rw [← hcol p0 hp0]; exact this
    let sub :=
      (if decide ((0, c) ∈ T) then 1 <<< 0 else 0) |||
      (if decide ((1, c) ∈ T) then 1 <<< 1 else 0) |||
      (if decide ((2, c) ∈ T) then 1 <<< 2 else 0) |||
      (if decide ((3, c) ∈ T) then 1 <<< 3 else 0) |||
      (if decide ((4, c) ∈ T) then 1 <<< 4 else 0)
    have hsub_bit : ∀ a ≤ 4, sub.testBit a = true ↔ (a, c) ∈ T := by
      intro a ha
      dsimp only [sub]
      rw [testBit_mask5 _ _ _ _ _ a ha]
      interval_cases a <;> simp
    have hsub_lt : sub < 32 := sub5_lt _ _ _ _ _
    have hsub_pos : 0 < sub := by
      have hp0' := mem_toBoard.mp (hTS hp0)
      have heq0 : p0 = (p0.1, c) := Prod.ext rfl (hcol p0 hp0)
      have htb := (hsub_bit p0.1 hp0'.1).mpr (heq0 ▸ hp0)
      by_contra hz
      have : sub = 0 := by omega
      rw [this, Nat.zero_testBit] at htb; contradiction
    have hsub_and : (sub &&& colMask m c) = sub := by
      apply Nat.eq_of_testBit_eq; intro a
      rw [Nat.testBit_and]
      by_cases ha : a ≤ 4
      · cases htb : sub.testBit a
        · simp
        · have hmem := (hsub_bit a ha).mp htb
          rw [Bool.true_and, testBit_colMask ha]
          exact (mem_toBoard.mp (hTS hmem)).2.2
      · have hpow : (2 : Nat) ^ 5 ≤ 2 ^ a :=
          Nat.pow_le_pow_right (by omega) (show 5 ≤ a by omega)
        have : sub.testBit a = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (show sub < 2 ^ 5 by omega) hpow)
        simp [this]
    have hTeq : T = toBoard (decodeLine true c sub) := by
      ext ⟨a, b⟩
      simp only [mem_toBoard]
      constructor
      · intro hp
        have hm := mem_toBoard.mp (hTS hp)
        have hb : b = c := hcol (a, b) hp
        subst hb
        exact ⟨hm.1, hm.2.1, (testBit_decodeLine_col' hc' hm.1 hm.2.1).mpr
          ⟨rfl, (hsub_bit a hm.1).mpr hp⟩⟩
      · rintro ⟨ha, hb, ht'⟩
        obtain ⟨rfl, hsa⟩ := (testBit_decodeLine_col' hc' ha hb).mp ht'
        exact (hsub_bit a ha).mp hsa
    have hand := and_eq_self_of_line (m := m) (isCol := true) hc' hsub_lt hsub_and
    rw [hTeq, ← toBoard_xor_of_subset hand] at hT0
    interval_cases c
    · exact checkLine_sound true m 0 _ targets ht 31 _ _ hc0 sub (by omega) (by omega) hsub_and hT0
    · exact checkLine_sound true m 1 _ targets ht 31 _ _ hc1 sub (by omega) (by omega) hsub_and hT0
    · exact checkLine_sound true m 2 _ targets ht 31 _ _ hc2 sub (by omega) (by omega) hsub_and hT0
    · exact checkLine_sound true m 3 _ targets ht 31 _ _ hc3 sub (by omega) (by omega) hsub_and hT0
    · exact checkLine_sound true m 4 _ targets ht 31 _ _ hc4 sub (by omega) (by omega) hsub_and hT0

-- =========================================================================
-- Finite winning-strategy DAG (99 canonical P-positions, sorted by card)
-- =========================================================================

private theorem p0 : grundy (toBoard 132163) = 0 :=
  node_sound 132163 [] [
  0x1182a264323, 0x1194214c305, 0x1182a264222, 0x1182a264203, 0x1194214c203, 0x11a06328203, 0x1182a264323, 0x1194214c203,
  0x1194214c202, 0x1194214c305, 0x1182a264203, 0x1182a264201, 0x11a06328203]
    (by simp)
    (by decide)

private theorem p1 : grundy (toBoard 1127) = 0 :=
  node_sound 1127 [] [
  0x11a22344422, 0x11942340b07, 0x1182a305223, 0x11a06340a41, 0x11a06305223, 0x11a06328303, 0x11a06328221, 0x11a06328207,
  0x11a22344401, 0x1182a305203, 0x11a06340a04, 0x11a22344422, 0x11a06328207, 0x11a06328206, 0x11a06340a04, 0x1182a340b23,
  0x11942340a03, 0x11942340a02, 0x11942340b07, 0x11a22344401, 0x1182a305303, 0x11a06340a41]
    (by simp)
    (by decide)

private theorem p2 : grundy (toBoard 1582) = 0 :=
  node_sound 1582 [] [
  0xe02a340a41, 0xe206340a41, 0x1022e305231, 0x9c06340a41, 0x1182a305231, 0x11a06305231, 0x1a32328221, 0x1a3232820e,
  0x10b4222c402, 0x1022e305206, 0xe02a340a02, 0x1a3232820e, 0xe02a340a02, 0xe222340a06, 0xe02a340a41, 0xe206340a41,
  0x9c06340a41, 0x10b4222c402]
    (by simp)
    (by decide)

private theorem p3 : grundy (toBoard 263207) = 0 :=
  node_sound 263207 [] [
  0x11a22344468, 0x11322045b07, 0x11322045b06, 0x10a62045b07, 0x10a62045b06, 0x1022e264303, 0x1022e264221, 0x1022e264207,
  0x1022e14c207, 0x11a22344401, 0x11a22344468, 0x1022e264207, 0x1022e264206, 0x1022e14c207, 0x1022e14c206, 0x11322045a03,
  0x11322045a02, 0x11322045b07, 0x10a62045b07, 0x11a22344401]
    (by simp)
    (by decide)

private theorem p4 : grundy (toBoard 525358) = 0 :=
  node_sound 525358 [] [
  0x10b4222c470, 0x11322264470, 0xe222045b06, 0x11a22344470, 0x9c22045b06, 0x5a82045b06, 0x1a32264221, 0x1a3226420e,
  0x1a3214c20e, 0x10b4222c402, 0x1a3226420e, 0x1a3214c20e, 0xe222045a06, 0x10b4222c470, 0x11322264470, 0x11a22344470,
  0x10b4222c402]
    (by simp)
    (by decide)

private theorem p5 : grundy (toBoard 525513) = 0 :=
  node_sound 525513 [] [
  0x1332260a22, 0x11a06340c70, 0x1a32264226, 0x1332260a01, 0xa72260a01, 0x1a32264209, 0x11306340a70, 0x11306340a41,
  0x1332260a22, 0x11306340a70, 0xe222045a26, 0x1332260a01, 0xa72260a01, 0x11a06340c70, 0x11306340a41]
    (by simp)
    (by decide)

private theorem p6 : grundy (toBoard 8423) = 0 :=
  node_sound 8423 [132163] [
  0x2308c688e22, 0x23054688e21, 0x11322305227, 0x23214688e21, 0x10a62305227, 0x1022e305227, 0x11322328223, 0x23054688e02,
  0x2308c688e01, 0x11322328207, 0x2340c688e01, 0x10a62328207, 0x1022e328207, 0x11322305203, 0x11942340b03, 0x2308c688e22,
  0x23054688e02, 0x11942340a48, 0x23054688e21, 0x2308c688e01, 0x1182a340a48, 0x23214688e21, 0x2340c688e01, 0x11a06340a48,
  0x11942340b03]
    (by rintro t ht; simp only [List.mem_singleton] at ht; exact ht ▸ p0)
    (by decide)

private theorem p7 : grundy (toBoard 4347) = 0 :=
  node_sound 4347 [1582, 132163] [
  0x1a064688622, 0x1a10c688621, 0x428e340b46, 0x9c06340a44, 0xc429405c23, 0xcc0940cc23, 0x9c22305227, 0x11306340a44,
  0x1032a205c23, 0x10b0a20cc23, 0x11322305227, 0x11a06340b46, 0x11942305227, 0x1182a305227, 0x11942328225, 0x1a10c688602,
  0x1a064688601, 0x4469111c03, 0x5460c688e09, 0x1194232821b, 0x1182a32821b, 0x9c2230520b, 0x9c06340a08, 0x1a064688622,
  0x1a10c688602, 0x4469111d23, 0x1a10c688621, 0x1a064688601, 0x4469111d03, 0x5460c688e09, 0x9c06340a08, 0x428e340a03,
  0x9c06340a44, 0x11306340a44]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact p2
      · exact p0)
    (by decide)

private theorem p8 : grundy (toBoard 6517) = 0 :=
  node_sound 6517 [132163, 1582] [
  0x13064650e23, 0x9c0630522b, 0x1a224642e21, 0x11846321428, 0x10b4222c526, 0x1184632142a, 0x11306328222, 0x1a224642e05,
  0x11306328215, 0x13064650e01, 0x11846321410, 0xd405460d45, 0x11846321414, 0x9c06305204, 0x6308c681601, 0x5c40c688621,
  0xe142340b03, 0x13064650e23, 0x1a224642e05, 0xe142340a46, 0x11306328215, 0x6308c681601, 0x10b4222c411, 0x9c0630522b,
  0x5c40c688621, 0xd405460c29, 0x11846321410, 0x11846321428]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact p0
      · exact p2)
    (by decide)

private theorem p9 : grundy (toBoard 33903) = 0 :=
  node_sound 33903 [1127] [
  0x11a22344422, 0x1086a340b0d, 0x1086a340b0c, 0x226444c8641, 0x11942328423, 0x10a62340b0f, 0x10a62340b0e, 0x234444c8641,
  0x11162168423, 0x11942340b0f, 0x11942340b0e, 0x11a0610d303, 0x11a0610d221, 0x11a0614c307, 0x11a0614c306, 0x11a0610d20d,
  0x11a22344401, 0x11a22344403, 0x226444c8604, 0x22644688604, 0x11a22344422, 0x11a0610d20d, 0x11a0610d20c, 0x226444c8604,
  0x11942328523, 0x11a0614c20f, 0x11a0614c20e, 0x22644688604, 0x10b4222c523, 0x11a0632820f, 0x11a0632820e, 0x1086a340a03,
  0x1086a340a02, 0x10a62340a07, 0x10a62340a06, 0x1086a340b0d, 0x11a22344401, 0x11a22344503, 0x226444c8641, 0x234444c8641]
    (by rintro t ht; simp only [List.mem_singleton] at ht; exact ht ▸ p1)
    (by decide)

private theorem p10 : grundy (toBoard 39083) = 0 :=
  node_sound 39083 [132163] [
  0x11306260a44, 0x1086a10d221, 0x222c4443642, 0x1182a305461, 0x11a06260b46, 0x11066161425, 0x1102e065424, 0x1086a10d202,
  0x1102e06540b, 0x1106616140a, 0x1032a205d0b, 0x11306260a01, 0x11306340b09, 0x1182a305408, 0x11306260a44, 0x1086a10d202,
  0x23054611608, 0x1182a305408, 0x11306340a46, 0x10b0a20cd25, 0x1032a205c42, 0x1086a10d221, 0x1032a205d0b, 0x10b0a20cd0a,
  0x1102e06540b, 0x11306260a01, 0x11a06260a09, 0x1182a305461]
    (by rintro t ht; simp only [List.mem_singleton] at ht; exact ht ▸ p0)
    (by decide)

private theorem p11 : grundy (toBoard 4350051) = 0 :=
  node_sound 4350051 [] [
  0x11a22344422, 0x11a06340c21, 0x428e328358, 0x11a06340c02, 0x11a22344401, 0x428e305358, 0x9c05380a64, 0x11305380a64,
  0x11940851b03, 0x9c05380a48, 0x9c06260a48, 0x11a22344422, 0x11a06340c02, 0x11940851a58, 0x11a06340c21, 0x11a22344401,
  0x11828851a58, 0x9c05380a48, 0x9c06260a48, 0x428e328203, 0x9c05380a64, 0x11305380a64]
    (by simp)
    (by decide)

private theorem p12 : grundy (toBoard 8914023) = 0 :=
  node_sound 8914023 [132163] [
  0x11a22344422, 0xe141c40b07, 0xe029c05223, 0xe205c40a41, 0xe205c05223, 0xe205c28303, 0xe205c28221, 0xe205c28207,
  0x11a22344401, 0xe029c05203, 0xe205c40a04, 0x22643881605, 0x14644681605, 0x11a22344422, 0xe205c28207, 0xe205c28206,
  0xe205c40a04, 0xe029c40b23, 0xe141c40a03, 0xe141c40a02, 0xe141c40b07, 0x11a22344401, 0xe029c05303, 0xe205c40a41,
  0x14644681605, 0x22643881605]
    (by rintro t ht; simp only [List.mem_singleton] at ht; exact ht ▸ p0)
    (by decide)

private theorem p13 : grundy (toBoard 9455) = 0 :=
  node_sound 9455 [8423, 132163, 1127] [
  0x1014e340a49, 0x1086a340a49, 0x10a6214c422, 0x11306340a49, 0x11162168424, 0x1022e305227, 0x10266141d06, 0x23444688641,
  0x11306305227, 0x614c4650e25, 0x10a6214c423, 0x61684650e23, 0x11162168425, 0x11306328303, 0x11306328221, 0x1130632820f,
  0x10a6214c403, 0x10a6214c40b, 0x11162168405, 0x1116216840d, 0xa14c4650602, 0x1022e305206, 0x23444688608, 0x1014e340b05,
  0x1014e340a01, 0x1014e340a49, 0x1130632820f, 0x1130632820e, 0x23444688608, 0x1014e340a48, 0x10266141c07, 0x11942340b65,
  0x1086a340a49, 0x10a6214c403, 0x10a6214c401, 0x11306340a49, 0x11162168405, 0x11162168401, 0x23444688641, 0x1014e340b05,
  0x11942340b07]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact p6
      · exact p0
      · exact p1)
    (by decide)

private theorem p14 : grundy (toBoard 17647) = 0 :=
  node_sound 17647 [132163, 8423, 1582] [
  0x1014e340a51, 0x1086a340a51, 0xe02a305227, 0x11306340a51, 0xe206305227, 0xa704650e23, 0xb504642e22, 0x5c444688641,
  0x9c06305227, 0xc4c4650e25, 0xca80c4c423, 0xc684650e23, 0xd180c68425, 0x9c06328303, 0x9c06328221, 0x9c0632820f,
  0xb504642e07, 0xca80c4c40b, 0xb884642e07, 0xd180c6840d, 0xa3444650601, 0xe02a305203, 0x5c444688608, 0x1014e340b05,
  0x1014e340a01, 0x1014e340a51, 0x9c0632820f, 0x9c0632820e, 0x5c444688608, 0x1014e340a50, 0x1a064688e03, 0x1a064688e02,
  0x1086a340a51, 0xb504642e07, 0xb504642e05, 0x11306340a51, 0xb884642e07, 0xb884642e03, 0x5c444688641, 0x1014e340b05]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact p0
      · exact p6
      · exact p2)
    (by decide)

private theorem p15 : grundy (toBoard 39719) = 0 :=
  node_sound 39719 [525513, 1582] [
  0x195210d229, 0x110e460a703, 0x588a029a28, 0x1162460a703, 0x9c06029a28, 0x8c6232830b, 0x8c6232830a, 0x110e460a603,
  0x588a029a03, 0x195210d201, 0x1086a029a03, 0x1014e10d201, 0x1194230530b, 0x11942305309, 0x110e4688703, 0x11624688703,
  0x8c62340b0b, 0x5a10c642603, 0x195210d229, 0x110e460a603, 0x195210d228, 0x5a10c642603, 0x11942305239, 0x8c62328207,
  0x8c62328206, 0x110e460a703, 0x110e4688703, 0x444d031d0b, 0x1162460a703, 0x11624688703, 0x842d085d0b, 0x588a029a03,
  0x1086a029a03]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact p5
      · exact p2)
    (by decide)

private theorem p16 : grundy (toBoard 53607) = 0 :=
  node_sound 53607 [525513, 132163, 263207] [
  0xe02a029b23, 0x1a06460a703, 0xe02a029a22, 0x142c4458623, 0x13224642621, 0xe14232830b, 0xe14232830a, 0x1a06460a603,
  0xe02a029a03, 0x142c4458604, 0x588a029a03, 0x546444c8745, 0xe045c21407, 0xe029c05406, 0x59424688f0b, 0xa26444c1606,
  0x11306340a61, 0x11306340a54, 0xe02a029b23, 0x1a06460a603, 0x4c09c458e2a, 0x11306340a54, 0x4b0a4650e23, 0xe142328207,
  0xe142328206, 0x1a06460a703, 0xe02a029a03, 0xe02a029a01, 0x142c4458623, 0x59424688f0b, 0x546444c8629, 0x588a029a03,
  0xa26444c1606]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact p5
      · exact p0
      · exact p3)
    (by decide)

private theorem p17 : grundy (toBoard 57575) = 0 :=
  node_sound 57575 [525513, 8423] [
  0x110e4650623, 0x11704458625, 0x110e4642621, 0x118c4458623, 0x11624642621, 0x8c6232830b, 0x8c6232830a, 0x110e4642603,
  0x11704443605, 0x110e4650601, 0x118c4443603, 0x11624650601, 0x8c6230530b, 0x8c62305309, 0x1952260b03, 0x1014e260b03,
  0x11942340b0b, 0x5c444688648, 0x110e4650623, 0x110e4642603, 0x1952260a48, 0x5c444688648, 0x8c62305227, 0x8c62328207,
  0x8c62328206, 0x11704458625, 0x11704443605, 0x428c851d0b, 0x118c4458623, 0x118c4443603, 0x818c889d0b, 0x1952260b03,
  0x1014e260b03]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact p5
      · exact p6)
    (by decide)

private theorem p18 : grundy (toBoard 74983) = 0 :=
  node_sound 74983 [132163, 1127, 8423] [
  0x1130610d226, 0x214c4458e27, 0x2221c4c1706, 0x6340c4c1649, 0x11942328427, 0x11306029a21, 0x1190a308c25, 0x11306029a06,
  0x214c4443e07, 0x2221c4c8705, 0x6340c4c8649, 0x1190a308c07, 0x1130610d201, 0x11942328405, 0x1086a260b23, 0x11a06260b43,
  0x1182a340b2b, 0xa3444688641, 0x1130610d226, 0x11306029a06, 0x10a6214c52b, 0x1086a260b23, 0x2221c4c8623, 0x2221c4c1603,
  0x2221c4c1602, 0x214c4458e27, 0x214c4443e07, 0x1086a260a41, 0xa3444688641, 0x214c4650e25, 0x214c4642e05, 0x1182a340a49,
  0x6340c4c1649, 0x6340c4c8649, 0x11a06260a48, 0x11a06260b43]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact p0
      · exact p1
      · exact p6)
    (by decide)

private theorem p19 : grundy (toBoard 134331) = 0 :=
  node_sound 134331 [1582, 525513, 132163, 1127] [
  0x1a0644c8643, 0x5111c4c1705, 0x518c4611624, 0x1952260b05, 0x1952260a41, 0x94644458e25, 0x940cc443642, 0x1014e260b05,
  0x1014e260a41, 0xa2644458e25, 0xa20cc443642, 0x11942260b07, 0x11942260b06, 0x10a0e04cd03, 0x10a0e04cc21, 0x10a0e04cc1b,
  0xa3444611619, 0x9460c458e09, 0x1952260a09, 0x940cc44360b, 0x1a0644c8601, 0x9c444642e0b, 0x1a0644c8643, 0x10a0e04cc1b,
  0x10a0e04cc1a, 0x1952260a09, 0x1952260a08, 0x11942260a19, 0x11942260a18, 0x5111c4c1705, 0x940cc44360b, 0x6069911507,
  0xa3444611619, 0x9c444642e0b, 0xd4644650608, 0x1952260b05, 0x1014e260b05]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact p2
      · exact p5
      · exact p0
      · exact p1)
    (by decide)

private theorem p20 : grundy (toBoard 269095) = 0 :=
  node_sound 269095 [525513, 132163, 1582] [
  0xe14210d229, 0x5382029b03, 0x5382029a21, 0x8c62029b03, 0x8c62029a21, 0x18464443621, 0x9c0632836a, 0x5382029a03,
  0xe14210d303, 0xe14210d201, 0x11306029a03, 0x11322264407, 0x1014e10d201, 0x63054458e02, 0x5382260b03, 0x8c62260b03,
  0xa068c4c8621, 0x9a10c642603, 0xe14210d229, 0x5382029a03, 0x5382029a02, 0x5382029b03, 0x5382260b03, 0x1332260a21,
  0x8c62029b03, 0x8c62260b03, 0xa72260a21, 0xe14210d303, 0x9a10c642603, 0x9c06328207, 0x11306029a03]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact p5
      · exact p0
      · exact p2)
    (by decide)

private theorem p21 : grundy (toBoard 536811) = 0 :=
  node_sound 536811 [132163, 525358] [
  0x182a4458e27, 0x18314458e27, 0x1111c611623, 0xe206260b46, 0x19114443f23, 0x190a4443f03, 0x190a4443e21, 0x190a4443e0b,
  0x19114443e0b, 0x1111c611603, 0x9c06260b65, 0x18314458f23, 0x182a4458f03, 0x182a4458e01, 0x6068c681603, 0x6308c688623,
  0x11306340a70, 0x11306340a4c, 0x182a4458e27, 0x190a4443e0b, 0x1016a109c70, 0x18314458e27, 0x19114443e0b, 0x1086a10d470,
  0x9c06260b65, 0x6068c681603, 0xe206260a08, 0xe206260b46, 0x6308c688623, 0x9c06260a24, 0x11306340a4c]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact p0
      · exact p4)
    (by decide)

private theorem p22 : grundy (toBoard 567687) = 0 :=
  node_sound 567687 [525513, 132163] [
  0x1022e045c71, 0x428e260b43, 0x108cc213624, 0x842e10d325, 0x1380c21a628, 0x428e260a24, 0xe20626422c, 0x428e260a06,
  0x1380c21a605, 0xe206264207, 0x842e10d206, 0x1310c2c2603, 0xe02a14c207, 0x58464443e07, 0x1022e045d09, 0x1022e045c01,
  0x1022e045c71, 0x58464443e07, 0x1022e045c70, 0x428e260b43, 0x842e10d206, 0x842e10d204, 0x842e10d325, 0x428e260a06,
  0x428e260a02, 0x1380c21a605, 0x1310c2c2603, 0x5421c688709, 0x1022e045d09]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact p5
      · exact p0)
    (by decide)

private theorem p23 : grundy (toBoard 789671) = 0 :=
  node_sound 789671 [525513, 132163] [
  0x11a22344478, 0x1111c2c2705, 0x118c4213624, 0x1181c21a703, 0x1181c21a621, 0x118c421a621, 0x428e264225, 0x1181c21a605,
  0x118c4213603, 0x428e264207, 0x1111c2c2603, 0x11704283605, 0x842e14c207, 0x5c444443e07, 0x63444443e07, 0x11a22344401,
  0x11a22344478, 0x1181c21a605, 0x1181c21a604, 0x1111c2c2603, 0x1111c2c2602, 0x1111c2d0602, 0x508c871525, 0x1111c2c2705,
  0x11704283605, 0x508c871507, 0x1181c21a703, 0x118c4213603, 0x8c0d08cd07, 0x5c444443e07, 0x63444443e07]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact p5
      · exact p0)
    (by decide)

private theorem p24 : grundy (toBoard 1087790) = 0 :=
  node_sound 1087790 [1582, 525513] [
  0x2328340cf63, 0x2344340cf63, 0x10346221d1a, 0x1014cb1130a, 0x1086832a261, 0x1130432a261, 0x11306328318, 0x6308a223e0a,
  0xd421464446, 0x888c88d40e, 0x23283508f63, 0x23443508f63, 0xd421464428, 0x1086832a20a, 0x1086a029a0a, 0x6308a223e0a,
  0x1086832a20a, 0x1014cb11208, 0x1086a029a0a, 0x1014e10d208, 0x1130632820e, 0x11942305363, 0x2328340cf63, 0x23283508f63,
  0x222c3508e28, 0x2344340cf63, 0x23443508f63, 0x22643508e28, 0x1014cb1130a, 0xd421464446, 0x1194230531a]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact p2
      · exact p5)
    (by decide)

private theorem p25 : grundy (toBoard 1092231) = 0 :=
  node_sound 1092231 [525513] [
  0x1310a303f25, 0x1a063842709, 0xc85042d424, 0x1322380a709, 0x1110e068c42, 0xe142328319, 0xe142328318, 0xc85042d403,
  0x2260a223e05, 0xc888c0d407, 0x1110e068c05, 0x140ca303e03, 0x11306260c07, 0x1a063842603, 0x1a064642603, 0x1310a303f25,
  0x1a063842603, 0x1a063842602, 0x1a064642603, 0x1a064642602, 0xe142328207, 0xe142328206, 0x1a063842709, 0x1110e068c05,
  0x1310a303e01, 0x1322380a709, 0xc85042d403, 0x1a80a223e01, 0x140ca303e03, 0x2260a223e05]
    (by rintro t ht; simp only [List.mem_singleton] at ht; exact ht ▸ p5)
    (by decide)

private theorem p26 : grundy (toBoard 1099950) = 0 :=
  node_sound 1099950 [525513, 132163, 1582, 525358] [
  0x1306385070a, 0x4a624650f1a, 0x1086a10d421, 0x9464340cf43, 0xc284c41d1a, 0x9c0432a261, 0x9c06328318, 0x1086a10d406,
  0xd421464452, 0x1086a10d40e, 0xe34422e0625, 0xa2643508f43, 0xd421464424, 0x9c0432a20c, 0x9c06029a0c, 0x1086a10d406,
  0x9c0432a20c, 0x4a81a858f43, 0x9c06029a0c, 0x4a81c458f43, 0x9c0632820e, 0xc284c41c0a, 0x1306385070a, 0xe34422e0625,
  0x5a10c688f18, 0x4a624650f1a, 0xd421464452, 0x4a81a858f0a, 0x9464340cf43, 0xa2643508f43]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact p5
      · exact p0
      · exact p2
      · exact p4)
    (by decide)

private theorem p27 : grundy (toBoard 1126503) = 0 :=
  node_sound 1126503 [525513, 132163] [
  0x1086832a329, 0x1014e029b11, 0x1086832a262, 0x11a05c40a4c, 0xe045c2152b, 0x11942328513, 0x11942328512, 0x2205c40be03,
  0x220ca80be03, 0x626422e0745, 0x626422c4607, 0x11a05c40b45, 0x11a05c40a04, 0x1086832a203, 0x1014e029a03, 0x1086832a329,
  0x2205c40be03, 0x6109a858f2a, 0x1014e029a03, 0x1014e029a02, 0x11942328407, 0x11942328406, 0x1014e029b11, 0x220ca80be03,
  0x610d4458f12, 0x1086832a203, 0x1086832a201, 0xe045c21407, 0xe045c21405, 0x11a05c40a4c, 0x626422c4607, 0x11a05c40a48,
  0x11a05c40b45]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact p5
      · exact p0)
    (by decide)

private theorem p28 : grundy (toBoard 1138791) = 0 :=
  node_sound 1138791 [525513, 132163] [
  0x11066161523, 0xa161988503, 0xa161988421, 0x11a05c40a58, 0x1106616152b, 0xa161988513, 0xa161988512, 0xa161988403,
  0x11066161403, 0x11623460601, 0x546422c4607, 0x626422c4607, 0x11a05c40a04, 0x118c2843603, 0x1181c443603, 0x11066161523,
  0xa161988403, 0xa161988402, 0x1181c443603, 0x1181c443602, 0x842e30532b, 0x8c6230532a, 0xa161988503, 0x11066161403,
  0x11066161401, 0x118c2843603, 0x118c2843601, 0x8c62305313, 0x842e305312, 0x11a05c40a58, 0x546422c4607, 0x626422c4607]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact p5
      · exact p0)
    (by decide)

private theorem p29 : grundy (toBoard 2172071) = 0 :=
  node_sound 2172071 [1582, 525513, 525358, 132163] [
  0x2260b421f43, 0x63052303f05, 0x6264221ce24, 0xa260b421f03, 0xa260b421e21, 0x62642223e21, 0xc188c09c25, 0xa260b421e05,
  0x6264221ce03, 0xc188c09c07, 0x10869380b29, 0x2340b501e05, 0x1182a340b39, 0xe14c2843e07, 0xe14c4443e07, 0x2260b421f43,
  0xa260b421e05, 0x10a6214c539, 0x10869380b29, 0xe308c688f38, 0x63052318e02, 0xe221a8c8662, 0x63052303f05, 0xe14c2843e07,
  0x10869380a41, 0xe14c4443e07, 0x1086a260a41, 0xe14c4642e05, 0x1182a340a49, 0xa260b421f03, 0x6264221ce03, 0x2260b421e01,
  0x2340b501e05]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact p2
      · exact p5
      · exact p4
      · exact p0)
    (by decide)

private theorem p30 : grundy (toBoard 2230055) = 0 :=
  node_sound 2230055 [132163, 525358, 263207, 525513] [
  0x232122e0639, 0x214d82a503, 0x214d82a421, 0x1022e045d03, 0x1022e045c21, 0x8c0d08cc21, 0x1951c28229, 0x214d82a403,
  0x1421a318707, 0x1951c28207, 0x2221a318707, 0x1014dc28207, 0x232122e0703, 0x232122e0601, 0x5a10b501603, 0x918c3881606,
  0x91704681606, 0x232122e0639, 0x214d82a403, 0x214d82a402, 0x5a10b501603, 0x1421a318629, 0xd111b508602, 0x604d831531,
  0x214d82a503, 0x91704681606, 0x604d831507, 0x1022e045d03, 0x918c3881606, 0x1102e065507, 0x1421a318707, 0x2221a318707]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact p0
      · exact p4
      · exact p3
      · exact p5)
    (by decide)

private theorem p31 : grundy (toBoard 2237037) = 0 :=
  node_sound 2237037 [132163, 525513, 525358] [
  0x2109b460633, 0x606528c8e31, 0x8c6118c422, 0x63052708e31, 0xe141c28422, 0x1014dc05233, 0xe141c28223, 0xa71380b49,
  0x8c6118c405, 0xe141c2820d, 0x61613881e05, 0x606528c8e04, 0x1014dc2820d, 0x1014dc0520c, 0xe141c40b03, 0x8c61380b03,
  0x9888c681605, 0x2109b460633, 0xa71380b49, 0xe141c40a48, 0x8c6118c405, 0x9888c681605, 0x1111c458703, 0x606528c8e31,
  0x8c61380b03, 0xa71380a21, 0x63052708e31, 0xe141c40b03, 0x1951c40a21, 0x61613881e05]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact p0
      · exact p5
      · exact p4)
    (by decide)

private theorem p32 : grundy (toBoard 4269159) = 0 :=
  node_sound 4269159 [525513, 525358, 132163, 1127] [
  0x10868b1132a, 0x23212701f05, 0x222c2819e22, 0x6260c611f03, 0x6260c611e21, 0x2264440be21, 0xa340b444648, 0x6260c611e05,
  0xa205a2e0707, 0xa205a2e0705, 0xa20ca8c872b, 0x11a06260b51, 0xa340b501606, 0xa1682843e07, 0xe340c4c8649, 0x10868b1132a,
  0x6260c611e05, 0xe221c4452b, 0xa20ca8c872b, 0xa205a2e0623, 0x23053508e02, 0xa205a2e0622, 0x23212701f05, 0xa205a2e0707,
  0xa308a708649, 0xa1682843e07, 0xa1682843e05, 0x10868b11201, 0xe221c44503, 0x6260c611f03, 0xe340c4c8649, 0x11a06260a48,
  0x11a06260b51]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact p5
      · exact p4
      · exact p0
      · exact p1)
    (by decide)

private theorem p33 : grundy (toBoard 4459815) = 0 :=
  node_sound 4459815 [525513, 132163] [
  0x11305c40a43, 0x202d2701f05, 0x23282819e28, 0x11305c05229, 0x2161440be21, 0x2168440be21, 0x604cb444642, 0x2161440be05,
  0x6205a660707, 0x11305c05204, 0x202d2701e03, 0x11305c40b05, 0x11305c40a01, 0x62642843e07, 0x1086a260b05, 0x11305c40a43,
  0x2161440be05, 0x2161440be04, 0x202d2701e03, 0x11305c40a42, 0x210d3508e02, 0x11321c40b25, 0x202d2701f05, 0x11305c40b05,
  0x11321c40b07, 0x11305c05229, 0x1086a260b05, 0x10a62260b07, 0x6205a660707, 0x62642843e07, 0x63443811605]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact p5
      · exact p0)
    (by decide)

private theorem p34 : grundy (toBoard 4459861) = 0 :=
  node_sound 4459861 [525513, 132163, 1582] [
  0x5381c40a43, 0x108cb501643, 0x10b0a20cc22, 0x11305c40a43, 0x23212819e28, 0x2168440be22, 0x6045b444641, 0x10b0a20cc05,
  0x23212819e11, 0x53844458f51, 0x6045b444615, 0x5381c40b05, 0x5381c40a01, 0xe141380b05, 0x9850c4c8643, 0x5381c40a43,
  0x6045b444615, 0x5381c40a42, 0x10b0a20cc05, 0x5381c40b05, 0x1111b508e01, 0x108cb501643, 0x9850c4c8643, 0x428e260a42,
  0x23212819e11, 0xe141380b05, 0x1950b11201, 0x11305c40a43]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact p5
      · exact p0
      · exact p2)
    (by decide)

private theorem p35 : grundy (toBoard 8423655) = 0 :=
  node_sound 8423655 [132163, 525513] [
  0x222c3501727, 0x2221b88170b, 0x1014dc05227, 0x22643460627, 0x63444681e22, 0x6340c4c1e21, 0x1014dc28223, 0x222c3508727,
  0x2221b88870b, 0x1014dc28207, 0x22643444607, 0x63444688e02, 0x6340c4c8e01, 0x1014dc05203, 0x1014dc40b03, 0x10869380b23,
  0x11a06260b43, 0x222c3501727, 0x222c3508727, 0x1014dc40a42, 0x10869380b23, 0x2221b888623, 0x2221b881603, 0x2221b881602,
  0x2221b88170b, 0x2221b88870b, 0x10869380a61, 0x1014dc40b03, 0x222c3508623, 0x222c3501603, 0x222c3501601, 0x22643460627,
  0x22643444607, 0x11a06260a88, 0x11a06260b43]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact p0
      · exact p5)
    (by decide)

private theorem p36 : grundy (toBoard 8427815) = 0 :=
  node_sound 8427815 [525513] [
  0x1014dc05229, 0x1130432a309, 0x1130432a261, 0x1086832a309, 0x1086832a261, 0xa321a8450b, 0xa321a8450a, 0x2109a80be03,
  0x1014dc05303, 0x1014dc05201, 0x11305380b09, 0x10869380b09, 0xa02d88550b, 0x1130432a203, 0x1086a029a03, 0x1014dc05229,
  0x2109a80be03, 0x1014dc05228, 0x1130432a203, 0x1130432a202, 0xa321a84407, 0x11321380b25, 0x1130432a309, 0x11305380b09,
  0x11321380b0b, 0x1086832a309, 0x10869380b09, 0x10a61380b0b, 0x1014dc05303, 0x1086a029a03, 0x1194230530b]
    (by rintro t ht; simp only [List.mem_singleton] at ht; exact ht ▸ p5)
    (by decide)

private theorem p37 : grundy (toBoard 8459367) = 0 :=
  node_sound 8459367 [132163, 525358, 525513] [
  0x222c381172b, 0x10869c05223, 0x222c381172a, 0x6340c611f03, 0x23282843f29, 0x2260b501645, 0x2260b444644, 0x10869c05323,
  0x2221b460707, 0x10869c05202, 0x220cb88872b, 0x2260b444607, 0x2260b501606, 0x23282843e07, 0x11a06260b45, 0x222c381172b,
  0x10869c05323, 0x2308a858f2a, 0x220cb88872b, 0x2221b460623, 0xa30544c8e02, 0x2221b460622, 0x10869c05223, 0x2221b460707,
  0x10869c05221, 0x23282843e07, 0x10868b11221, 0x222c3811603, 0x222c3811601, 0x6340c611f03, 0x2260b444607, 0x11a06260a88,
  0x11a06260b45]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact p0
      · exact p4
      · exact p5)
    (by decide)

private theorem p38 : grundy (toBoard 8652007) = 0 :=
  node_sound 8652007 [525513, 8423] [
  0x2109a318e23, 0x214c22e0e25, 0x2109a303e21, 0x216822e0e23, 0x2141a303e21, 0x1022d085a27, 0x1022d18c226, 0x2109a303e03,
  0x214c22c4e05, 0x2109a318e01, 0x216822c4e03, 0x2141a318e01, 0x1022d18c207, 0x1022d085a06, 0x634428c8668, 0x1014d380b03,
  0x1014e260b03, 0x2109a318e23, 0x2109a303e03, 0x1014d380a68, 0x634428c8668, 0x8c0d08cc27, 0x8c6118c407, 0x11320851b23,
  0x214c22e0e25, 0x214c22c4e05, 0x11320851b07, 0x216822e0e23, 0x216822c4e03, 0x10a60851b07, 0x1014d380b03, 0x1014e260b03,
  0x11942340b07]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact p5
      · exact p6)
    (by decide)

private theorem p39 : grundy (toBoard 8656083) = 0 :=
  node_sound 8656083 [525513, 132163] [
  0x1911221cf23, 0x190a22c4f05, 0x8384a81c24, 0x1190a308d78, 0x210d221ce22, 0x214c2223e24, 0x8384a81c26, 0x1911221ce03,
  0x8384a81c03, 0x8384a81c13, 0x190a22c4e03, 0x8c6118c403, 0x8c6118c413, 0x6308a843e13, 0x6308c443e13, 0x1911221cf23,
  0x190a22c4e03, 0x190a22c4e02, 0x190a22c4f05, 0x1911221ce03, 0x1911221ce01, 0x8384a81c03, 0x8c6118c403, 0x1181a318e01,
  0x6308a843e13, 0x6308c443e13, 0x1190a308c10, 0x1190a308d78]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact p5
      · exact p0)
    (by decide)

private theorem p40 : grundy (toBoard 16917607) = 0 :=
  node_sound 16917607 [525513, 132163] [
  0x220cb460623, 0x5a80b50503, 0x5a80b50421, 0x9c05c40a49, 0xa161988421, 0x8c61c28307, 0x8c61c28306, 0x5a80b50403,
  0x1a304419e03, 0x220cb460601, 0xe205380b49, 0x1c2844c1e03, 0x9c05c40a04, 0x2260b850703, 0x61684443e07, 0x220cb460623,
  0x5a80b50403, 0x5a80b50402, 0xe205380b49, 0xcc4142c402, 0x8c61c28207, 0x8c61c28206, 0x5a80b50503, 0x1a304419e03,
  0x540cb508649, 0x9c05c40a49, 0x59882843e07, 0xe205380a41, 0x5405b508707, 0x61684443e07]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact p5
      · exact p0)
    (by decide)

private theorem p41 : grundy (toBoard 1535) = 0 :=
  node_sound 1535 [4347, 1127, 1582, 8423] [
  0x210d4688622, 0x5382340b07, 0x5382340b06, 0x8c62340b07, 0x8c62340b06, 0x518c4688626, 0x8c6118c42e, 0xe142340b07,
  0xe142340b06, 0x542c468862a, 0xcc4142c42e, 0x5464468862c, 0xd42146442e, 0xa3444681621, 0x1a3230522f, 0x11306340a41,
  0xe221c688621, 0x11306340b06, 0x10b4222c42e, 0x1086a340b06, 0x1132226442e, 0x614c4681622, 0x1022e30522f, 0x1014e340b06,
  0x11a2234442e, 0x622c4681622, 0x1182a30522f, 0x62644681624, 0x11a0630522f, 0x10b0a20cc23, 0x1022e328227, 0xa344468160e,
  0x614c4681616, 0x10b0a20cc1e, 0x61684681616, 0x11306260c1e, 0x518c4688606, 0x1022e32821f, 0x6328468161a, 0x11a06340c1e,
  0x9a844688605, 0x1182a32821f, 0x9a304688603, 0x11a0632821f, 0x8c6118c407, 0x1a3230520f, 0x11306340a10, 0x210d4688622,
  0xa344468160e, 0xe221c688610, 0x11306340a10, 0x1332340b23, 0x5382340a03, 0x5382340a02, 0x5382340b07, 0x614c4681616,
  0x1332340b05, 0x8c62340b07, 0x61684681616, 0xa72340b05, 0xe142340b07, 0x6328468161a, 0x1952340b05, 0x11306340a41]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact p7
      · exact p1
      · exact p2
      · exact p6)
    (by decide)

private theorem p42 : grundy (toBoard 3575) = 0 :=
  node_sound 3575 [6517, 1127, 132163] [
  0x2308c688622, 0x23054688621, 0x588a30522f, 0x5460c65062d, 0x9380c650e27, 0x93844650e27, 0x9a80c642e25, 0x6340c65062d,
  0x11a2234442a, 0x11a06340c29, 0x11a2234442b, 0x11a0630522f, 0x6260c642624, 0x62644642624, 0x1086a328223, 0x23054688602,
  0x2308c688601, 0x1086a328217, 0x6260c642615, 0x9a80c642e07, 0x9a844642e07, 0x9380c650e05, 0x6340c642615, 0x11a06340c12,
  0x11a22344411, 0x11a22344413, 0x11a06328217, 0x5460c650604, 0x54644650604, 0x588a305203, 0xe02a340b27, 0xe142340b07,
  0xe142340b03, 0x2308c688622, 0x23054688602, 0xe142340a43, 0xe02a340b27, 0x5421c688629, 0x6221c681611, 0xe142340a42,
  0x23054688621, 0x2308c688601, 0xe02a340a43, 0xe142340b07, 0x542c468862a, 0x622c4681612, 0xe02a340a41, 0x5460c65062d,
  0x6260c642615, 0xe206340a43, 0x6340c642615, 0x6340c65062d]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact p8
      · exact p1
      · exact p0)
    (by decide)

private theorem p43 : grundy (toBoard 34767) = 0 :=
  node_sound 34767 [525358, 263207, 4347, 8423] [
  0x2344445862e, 0x5a30445862e, 0x11a2234443e, 0x5a84445862e, 0x1194232843e, 0xe205c40d63, 0x1022e10d236, 0x5c44445862e,
  0x1116216843e, 0xa305a80d43, 0x1182a10d23a, 0x6309a10d23, 0x11a0610d23c, 0x6309a10c22, 0xa305a80c26, 0x5382340b0d,
  0x8c62340b0d, 0xa305a80c0f, 0xe142340b0d, 0xe205c40c0f, 0xe109c08c0f, 0x23444458601, 0x11a06340c0e, 0x11a06340c0f,
  0x1190a308c0f, 0x1022e10d207, 0x1110e068c0f, 0x1182a10d20b, 0x11a0610d20d, 0x11a22344403, 0xa10d44c1602, 0xa10d4681602,
  0x2344445862e, 0xa10d44c1602, 0xe221c4c8630, 0xa10d4681602, 0xe221c688630, 0x1332340b23, 0x5382340a22, 0x5a30445862e,
  0x5382340b0d, 0x1332340b0c, 0x5a84445862e, 0x8c62340b0d, 0xa72340b0c, 0x5c44445862e, 0xe142340b0d, 0x1952340b0c,
  0x11a06340c0e]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact p4
      · exact p3
      · exact p7
      · exact p6)
    (by decide)

private theorem p44 : grundy (toBoard 1082495) = 0 :=
  node_sound 1082495 [525358, 33903, 1582] [
  0x11a22344422, 0x1a302318707, 0x11a22344423, 0x5a843508641, 0x11942328423, 0x428e340b1d, 0x428e340b1c, 0x5c443508641,
  0x11162168423, 0x588a340b1d, 0x588a340b1c, 0x94643460f03, 0x94643460e21, 0x5a82340b1f, 0x5a82340b1e, 0x63443508641,
  0xd180c68423, 0x1086a340b1d, 0x1086a340b1c, 0xa2643460f03, 0xa2643460e21, 0x10a62340b1f, 0x10a62340b1e, 0xa3443460f03,
  0xa3443460e21, 0x11942340b1f, 0x11942340b1e, 0x11a04851b07, 0x11a04851b06, 0x11a04b5030f, 0x11a04b5030e, 0x118c3460e07,
  0x11a22344401, 0x11a22344403, 0x5a843508604, 0x5a843888604, 0x5a844688604, 0x11a22344422, 0x118c3460e07, 0x11a22344523,
  0x5a843508604, 0x11942328523, 0x11a04851a1d, 0x11a04851a1c, 0x5a843888604, 0x10b4222c523, 0x11a04b1121d, 0x11a04b1121c,
  0x9a3028c8603, 0x9a3028c8602, 0x11a04b5021f, 0x11a04b5021e, 0x5a844688604, 0x6341a30523, 0x11a0610d21d, 0x11a0610d21c,
  0x9a3044c8603, 0x9a3044c8602, 0x11a0614c21f, 0x11a0614c21e, 0x9a304688603, 0x9a304688602, 0x11a0632821f, 0x11a0632821e,
  0x428e340a07, 0x428e340a06, 0x5a82340a0f, 0x5a82340a0e, 0x1a302318707, 0x11a22344401, 0x11a22344503, 0x5a843508641,
  0x5c443508641, 0x63443508641]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact p4
      · exact p9
      · exact p2)
    (by decide)

private theorem p45 : grundy (toBoard 1098959) = 0 :=
  node_sound 1098959 [132163, 525358] [
  0xca80c4c422, 0x1a064688f1d, 0x1a064688f1c, 0x1a224688f1d, 0x1a224688f1c, 0x8b1028cd05, 0x8b1028cc41, 0x1951380b0d,
  0x1951380b0c, 0x588832a309, 0x588832a261, 0x9c0432a309, 0x9c0432a261, 0x9c06328319, 0x9c06328318, 0xca80c4c401,
  0xd180c68401, 0x634422e0705, 0x8b1028cc07, 0x63443444e07, 0x8c0d08cc0f, 0x588832a20b, 0x588a029a0b, 0xca80c4c422,
  0x8b1028cc07, 0x8b1028cc06, 0x588832a20b, 0x588832a20a, 0x1951380a09, 0x1951380a08, 0x588a029a0b, 0x588a029a0a,
  0x1952260a09, 0x1952260a08, 0x9c0632820f, 0x9c0632820e, 0x1a064688e03, 0x1a064688e02, 0x1a064688f1d, 0xca80c4c401,
  0xe028b11309, 0x1a224688f1d, 0xd180c68401, 0xe204b11309, 0x1951380b0d, 0x63443444e07]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact p0
      · exact p4)
    (by decide)

private theorem p46 : grundy (toBoard 1120691) = 0 :=
  node_sound 1120691 [525513, 1582, 6517] [
  0x11a22344444, 0x9c05c0522d, 0x1c40a60ce2c, 0x1182a305481, 0x6260c681f46, 0x2340a621e25, 0x11305c28224, 0xe029380b2d,
  0x11305c28213, 0x2340a621e12, 0xa340b888e10, 0x5888b11329, 0x1c40a60ce03, 0x9c05c05202, 0xe142260b13, 0x11a22344401,
  0x1a223508703, 0xa3284688681, 0x1182a305410, 0x11a22344444, 0xe029380b2d, 0x1a223508646, 0x1182a305410, 0x6340c4c1646,
  0x1310c681725, 0xe142260a42, 0x9c05c0522d, 0xe142260b13, 0x142c3888e29, 0xa3284688681, 0x5888b11229, 0x13063881703,
  0xe029380a21, 0x11305c28213, 0x11a22344401, 0x1a843444e03, 0xa340b888e10, 0x1182a305481]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact p5
      · exact p2
      · exact p8)
    (by decide)

private theorem p47 : grundy (toBoard 1454195) = 0 :=
  node_sound 1454195 [4350051, 525513] [
  0x210d421a622, 0x5382260b13, 0x1330266223, 0x11306260a81, 0x11304266223, 0x11304a70303, 0x11304a70221, 0x11304a70213,
  0x210d421a601, 0x1330266203, 0x1014d18c213, 0x1086918c213, 0x622c2303603, 0x1014dc28213, 0x10869c28213, 0x622c2843603,
  0x11306260a10, 0x210d421a622, 0x11304a70213, 0x11304a70212, 0x11306260a10, 0x1332260b23, 0x5382260a03, 0x5382260a02,
  0x5382260b13, 0x210d421a601, 0x1330266303, 0x1014d18c213, 0x1014dc28213, 0x59883444e03, 0x1086918c213, 0x10869c28213,
  0x5c283444e03, 0x11306260a81]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact p11
      · exact p5)
    (by decide)

private theorem p48 : grundy (toBoard 4244591) = 0 :=
  node_sound 4244591 [525513, 132163, 33903] [
  0x11a22344422, 0x1310a85870b, 0xe029c05223, 0x1380b85070b, 0x1a843421623, 0x8c61380b0f, 0x8c61380b0e, 0x5405a8c870f,
  0x5889c05223, 0x142c2621f03, 0x142c2621e21, 0x9c05380b0c, 0x63443501651, 0x5889c28307, 0x5889c28306, 0x142c2621e0b,
  0x11a22344401, 0xe029c05203, 0x1c282701e0b, 0xa3444688684, 0x10869c40a03, 0x4c682843e0f, 0xa3444688650, 0x11a22344422,
  0x142c2621e0b, 0xe029c05323, 0x1c282701e0b, 0x1c282701e0a, 0x5889c2820f, 0x5889c2820e, 0x4c682843e0f, 0xe028b11323,
  0x1310a858603, 0x1310a858602, 0x9c05380a0c, 0x5a80c688f51, 0x8c61380a07, 0x8c61380a06, 0x1310a85870b, 0x11a22344401,
  0xe029c05303, 0x1380b85070b, 0xa3444688650, 0xe20610d303, 0x5405a8c870f, 0xa3444688684]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact p5
      · exact p0
      · exact p9)
    (by decide)

private theorem p49 : grundy (toBoard 8424623) = 0 :=
  node_sound 8424623 [132163, 525513, 33903] [
  0x11a22344488, 0x2029a8c870f, 0x1014dc05225, 0x2045a85870f, 0x1014dc40a43, 0x61682621f03, 0x61682621e21, 0x2221b88870f,
  0x2221b88870e, 0x10869380b0c, 0x222c3501643, 0x11304b1130a, 0x22643421625, 0x1014dc28307, 0x1014dc28306, 0x61682621e07,
  0xa3444650688, 0x1014dc05203, 0x614c2701e07, 0xa3284688688, 0x1014dc40a05, 0x23442843e0f, 0x11a22344401, 0x11a22344488,
  0x61682621e07, 0x61682621e06, 0x614c2701e07, 0x614c2701e06, 0x1014dc2820f, 0x1014dc2820e, 0x23442843e0f, 0x11a22344571,
  0x11304b1120c, 0x202d28c8725, 0x10869380a0a, 0x20652858743, 0x10869380a0e, 0x2029a8c8602, 0x2029a8c870f, 0xa3284688688,
  0x202d2708707, 0x2045a85870f, 0xa3444650688, 0x20652660707, 0x2221b88870f, 0x11a22344401, 0x11a22344509]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact p0
      · exact p5
      · exact p9)
    (by decide)

private theorem p50 : grundy (toBoard 17173607) = 0 :=
  node_sound 17173607 [525513, 525358, 8423] [
  0x1a10c08bf27, 0x1a06408bf07, 0x9c0432a26c, 0x5a2240d1f07, 0x4350231d26, 0xb5022e506, 0xe205c28264, 0x2221b214607,
  0x222c3214607, 0xe205c05349, 0x2221b284607, 0x222c3284607, 0xe205c40b49, 0xe205c28207, 0x9c05c28207, 0x9c0432a203,
  0xa2644688f49, 0x1a10c08bf27, 0x2221b214607, 0x2221b214606, 0x2221b284607, 0x2221b284606, 0xb5022e406, 0x1a06408be02,
  0x1a06408bf07, 0x222c3214607, 0x222c3214605, 0x222c3284607, 0x222c3284605, 0x4350231c05, 0x1a10c08be01, 0x5a2240d1f07,
  0xe205c28207, 0xe205c28203, 0x9c05c28207, 0xa2644688f49]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact p5
      · exact p4
      · exact p6)
    (by decide)

private theorem p51 : grundy (toBoard 527855) = 0 :=
  node_sound 527855 [536811, 525513, 8459367, 132163, 8423, 263207] [
  0x210d4688622, 0x2109c688621, 0x6068c650627, 0xa1614688e21, 0xda80c458e2f, 0xda844458e2f, 0xe206029a2c, 0xa3214688e21,
  0xdc40c458e2f, 0xdc444458e2f, 0x9c06029a2c, 0xe20610d227, 0xd464461162e, 0xd460c61162d, 0xda80c443e25, 0x2109c688602,
  0x210d4688601, 0x6068c642607, 0xa1614681e01, 0xda80c443e0f, 0xda844443e0f, 0xe20610d20c, 0xa3214681e01, 0xdc40c443e0f,
  0xdc444443e0f, 0x9c0610d20c, 0xe206029a07, 0xd460c61160e, 0xd464461160d, 0xda80c458e05, 0x11a3044c8727, 0x11a2244c8707,
  0x11306340a70, 0x11306340a43, 0x210d4688622, 0x2109c688602, 0x1332260b27, 0x11a3044c8727, 0x15a22468862d, 0x15a22468160d,
  0x5382260b23, 0x2109c688621, 0x210d4688601, 0x5382260b07, 0x11a2244c8707, 0x15a30468862e, 0x15a30468160e, 0x1332260b03,
  0xa1614688e21, 0xa1614681e01, 0x11a8444c8643, 0xa3214688e21, 0xa3214681e01, 0x11c4444c8643, 0x11306340a43]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact p21
      · exact p5
      · exact p37
      · exact p0
      · exact p6
      · exact p3)
    (by decide)

private theorem p52 : grundy (toBoard 2657710) = 0 :=
  node_sound 2657710 [4350051, 525513, 525358, 8427815, 39083, 1099950, 536811, 1582, 6517] [
  0x2109c4c8706, 0xa321a84471, 0x58462843f0e, 0xe221c44471, 0x5a062843f0e, 0x9a223881f0e, 0x6221a60c70a, 0xe221b850670,
  0x121613850671, 0x842e029b35, 0x123213850671, 0xe02a029b35, 0x10b4222c442, 0x5a3030a1725, 0x16260c4c1604, 0x11305380a71,
  0x11305c40a70, 0x1a10d4688682, 0x11305c40a43, 0x11305380a42, 0x1a10d4688661, 0xe221b850670, 0x16260c4c1604, 0x2109c4c8602,
  0x1a10d4688682, 0x1332260b35, 0xa340a64460e, 0x5381c40b25, 0x2109c4c8706, 0x11305380a71, 0x5381c40b0e, 0x1a10d4688661,
  0x5382260b0e, 0x1e344429862d, 0x842e029a25, 0xa321a84471, 0x121613850671, 0x222643811e70, 0xe221c44471, 0x123213850671,
  0x223443811e70, 0x11305c40a43]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p11
      · exact p5
      · exact p4
      · exact p36
      · exact p10
      · exact p26
      · exact p21
      · exact p2
      · exact p8)
    (by decide)

private theorem p53 : grundy (toBoard 8424175) = 0 :=
  node_sound 8424175 [2237037, 525513, 2230055, 132163, 8914023, 8423655, 4347, 263207] [
  0x220cb888622, 0x2205b508621, 0x6045b888e35, 0xa1614688621, 0xe0652660637, 0xe068a2e0637, 0x1086a10d423, 0x113224681703,
  0x6340c4c8e36, 0x63444688e35, 0x1014dc05237, 0xe2643460637, 0x1c29306423, 0x6309a10c23, 0x428dc28227, 0x113224681609,
  0x1133044c160a, 0x1086a10d407, 0x9c06260b71, 0x5181a8c1e07, 0x518c2701e07, 0x428dc2820f, 0x163444688608, 0x6141a8c1e07,
  0x614c2701e07, 0x1014dc2820f, 0xe264344460f, 0x6045b888e03, 0x604cb508e03, 0x1014dc0520b, 0x1a221a8c1709, 0x1a22c28c1725,
  0xe206260b43, 0x220cb888622, 0x113224681609, 0x113224681608, 0x1a22c28c1725, 0x1a221a8c1642, 0x1d322388160d, 0x1d322388160c,
  0x2205b508621, 0x1133044c160a, 0x1133044c1608, 0x1a221a8c1709, 0x1a22c28c1661, 0x1d330350160e, 0x1d330350160c, 0xa1614688621,
  0x9c06260b71, 0xe206260a88, 0x113224681703, 0xe206260b43, 0x9c06260a24, 0x163444688608]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p31
      · exact p5
      · exact p30
      · exact p0
      · exact p12
      · exact p35
      · exact p7
      · exact p3)
    (by decide)

private theorem p54 : grundy (toBoard 8920295) = 0 :=
  node_sound 8920295 [8914023, 8423] [
  0x23054611623, 0x2308c611623, 0xe205c28347, 0x2340c611625, 0xe029c28327, 0xe141c28307, 0xe141c28306, 0x2305460a603,
  0x2308c60a603, 0xe205c05347, 0x2340c60a605, 0xe029c05327, 0xe141c05307, 0xe141c05305, 0x23054642603, 0x2308c642603,
  0xe205c40b47, 0x2340c642605, 0xe029c40b27, 0xe141c40b07, 0xe141c40b03, 0x63442843607, 0x5c444443607, 0x23054611623,
  0x2305460a603, 0xe141c40a47, 0x23054642603, 0xe141c05227, 0xe141c28207, 0xe141c28206, 0x2308c611623, 0x2308c60a603,
  0xe029c40a47, 0x2308c642603, 0xe029c05227, 0xe029c28207, 0xe029c28205, 0x2340c611625, 0x2340c60a605, 0xe205c40a47,
  0x2340c642605, 0xe205c05227, 0xe205c28207, 0xe205c28203, 0x5c444443607, 0x63442843607]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact p12
      · exact p6)
    (by decide)

private theorem p55 : grundy (toBoard 9178343) = 0 :=
  node_sound 9178343 [789671, 525513, 57575, 1582, 8914023, 8423] [
  0x2340c681e70, 0x23444681e70, 0x5888a063627, 0xa2644681e70, 0xa70266227, 0x428c266227, 0xa70a70225, 0x2340c688e70,
  0x23444688e70, 0x5888a05c607, 0xa2644688e70, 0xa70a70207, 0x428ca70207, 0xa70266205, 0xa340c4c8688, 0xa34444c8688,
  0xe068a303607, 0x12340c642605, 0x2340c681e01, 0x1634428c8643, 0x2340c681601, 0x2340c681e70, 0x2340c688e70, 0x5031b111f27,
  0xa340c4c8688, 0x8c61085a27, 0x8c6118c207, 0x8c6118c206, 0x23444681e70, 0x23444688e70, 0x502e3111f07, 0xa34444c8688,
  0x842d085a27, 0x842d18c207, 0x842d18c205, 0xa2644681e70, 0xa2644688e70, 0xd181c0d1f07, 0x12340c642605, 0x2340c681601,
  0x15c4444c8643, 0x2340c681e01]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact p23
      · exact p5
      · exact p17
      · exact p2
      · exact p12
      · exact p6)
    (by decide)

private theorem p56 : grundy (toBoard 143087) = 0 :=
  node_sound 143087 [8423, 269095, 4269159, 8423655, 263207, 74983, 53607, 4347, 39719] [
  0x1086a10d236, 0x1014e10d235, 0x10266141c31, 0x22644458637, 0x6264460a622, 0x6260c60a621, 0x11306029a30, 0xa340c650e25,
  0x11a22344432, 0x11a06340c31, 0xe20632834b, 0xda844642e24, 0x12260c611635, 0x122644611636, 0xe20632834a, 0x6260c60a606,
  0x6264460a605, 0x1a84465074b, 0xda844642e0c, 0xa141c650e01, 0xa14c4650e02, 0x1a844650749, 0x11306029a07, 0x10266141c03,
  0x10a6214c403, 0x11a2234440b, 0x163444650e08, 0x1014e10d202, 0x1086a10d201, 0x22644458604, 0x19a10c688723, 0x19a064688703,
  0x1e2644681749, 0xe142260b07, 0xe142260b03, 0xe02a260b23, 0xe206340b4b, 0x1e2644642607, 0x1086a10d236, 0x6260c60a606,
  0xe142260a49, 0x19a10c688723, 0x22205c688622, 0x1952260b65, 0xe142260a48, 0x1014e10d235, 0x6264460a605, 0xe02a260a4a,
  0x19a064688703, 0x2220cc688621, 0x588a260b65, 0xe02a260a48, 0x22644458637, 0xda844642e0c, 0x22644458633, 0x1e2644642607,
  0x1a844650627, 0xe20632820f, 0xe20632820b, 0xa340c650e25, 0xe142260b07, 0x1952260b06, 0x11306029a07]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p6
      · exact p20
      · exact p32
      · exact p35
      · exact p3
      · exact p18
      · exact p16
      · exact p7
      · exact p15)
    (by decide)

private theorem p57 : grundy (toBoard 170863) = 0 :=
  node_sound 170863 [39083, 132163, 789671, 1087790, 134331, 53607, 4347] [
  0x5c41330527, 0x2345a2250b, 0x2345a2250a, 0x2340c458639, 0x11306029a32, 0x1130610d231, 0x6308c21ae3b, 0xa308c458623,
  0x195210d229, 0x588a029a2a, 0xc85042d428, 0x1086a10d43b, 0x1c40c443628, 0x1c444283628, 0x1084e02d438, 0xe30544c1e0a,
  0xe308c681e09, 0xa308c458608, 0xe206260b4d, 0x195210d209, 0x588a029a0a, 0x5c08c213e0f, 0x1084e02d40b, 0x1130610d206,
  0x11306029a05, 0x6308c213e0f, 0x1084e02d40f, 0x2340c458604, 0x23444298604, 0x1086a10d40c, 0x1214c42c2606, 0x1594244c8703,
  0x1a141c4c1709, 0x12141c642605, 0x159504688723, 0x1a14c4681725, 0x5c41330527, 0xe30544c1e0a, 0x195210d363, 0x12141c642605,
  0x1a141c4c1646, 0x2345a22403, 0x2345a22402, 0x2345a2250b, 0xe308c681e09, 0x588a029b63, 0x1214c42c2606, 0x1a14c4681665,
  0x5c41330403, 0x5c41330401, 0x2340c458639, 0x1594244c8703, 0x1598144c8621, 0x159504688723, 0x159884688622, 0x9c06260b63,
  0xe206260a28, 0xa308c458623, 0xe206260b4d, 0x195210d303, 0x1084e02d40b]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p10
      · exact p0
      · exact p23
      · exact p24
      · exact p19
      · exact p16
      · exact p7)
    (by decide)

private theorem p58 : grundy (toBoard 536055) = 0 :=
  node_sound 536055 [4347, 1582, 1126503, 525358, 536811, 8459367, 263207, 8423, 74983] [
  0x1421c4c164b, 0x142c44c164b, 0x4388c41962f, 0xe20610d227, 0x9181c642e21, 0x918c4642e22, 0xc388c41962b, 0x122644650623,
  0x121684642622, 0x121614642621, 0xe308c61162b, 0x16161460ae21, 0x19a80c61162d, 0x19a84461162e, 0x1da844443624, 0x9181c642e05,
  0x918c4642e06, 0xe20610d343, 0x1da844443617, 0x16260c611e10, 0x162644611e10, 0xe20610d204, 0x9380c642e05, 0x16340c650e10,
  0x163444650e10, 0xc388c419607, 0x213844650e04, 0x19a80c611615, 0x19a844611616, 0x11306305389, 0xe02a260b27, 0xe142260b07,
  0xe142260b03, 0x213844688f43, 0x142c44c1725, 0x1421c4c1705, 0x1421c4c1601, 0x22644650627, 0x1421c4c164b, 0x9181c642e05,
  0xe142260a43, 0xe02a260b27, 0x1421c4c164a, 0x16221c681e10, 0xe142260a42, 0x142c44c164b, 0x918c4642e06, 0xe02a260a43,
  0xe142260b07, 0x142c44c1649, 0x1622c4681e10, 0xe02a260a41, 0xe20610d227, 0x1da844443617, 0xe20610d223, 0x9380c642e05,
  0x213844688f43, 0x214644688e04, 0x122644650623, 0x22644650627, 0x1130630522f]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p7
      · exact p2
      · exact p27
      · exact p4
      · exact p21
      · exact p37
      · exact p3
      · exact p6
      · exact p18)
    (by decide)

private theorem p59 : grundy (toBoard 1087983) = 0 :=
  node_sound 1087983 [789671, 33903, 525513, 2172071, 57575, 525358, 74983, 8423, 1127] [
  0x2205c688e23, 0x2205c681f03, 0x2205c681e21, 0x2221c681f03, 0x2221c681e21, 0x61683501646, 0xa308a21ce2b, 0xe308c650623,
  0x123214681e21, 0x63283501646, 0xa308a223e27, 0x63443501646, 0xa340a223e27, 0x163443421e27, 0x888c88d42f, 0x2205c681e03,
  0xe20cc681603, 0x2205c688e01, 0xe260c681605, 0x2221c688e01, 0x61683508646, 0xa308a223e0b, 0xe308c642603, 0x123214688e01,
  0x63283508646, 0xa308a21ce07, 0x63443508646, 0xa340a21ce07, 0x16344340ce07, 0x888c88d40f, 0x10869380a61, 0x11305380a61,
  0x11306340b18, 0x10869380a42, 0x1086a260a42, 0x2205c688e23, 0x2205c681e03, 0x2205c681e02, 0x10869380a42, 0x1a3213881e28,
  0x1a3213888e08, 0x1e221a8c8646, 0x1086a260a42, 0x1a3214681e28, 0x1a3214688e08, 0x1e221c4c8646, 0x11306340a46, 0x22205c65062b,
  0x22205c64260b, 0x22205c64260a, 0xe20cc688623, 0xe20cc681603, 0xe20cc681601, 0x10869380a61, 0x22109c68171b, 0x22109c68871b,
  0x2210d4681719, 0xe260c688625, 0xe260c681605, 0xe260c681601, 0x11305380a61, 0x22141c68171b, 0x22141c68871b, 0x221614681719,
  0xe308c650623, 0xe308c642603, 0x1e3213888f0b]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p23
      · exact p9
      · exact p5
      · exact p29
      · exact p17
      · exact p4
      · exact p18
      · exact p6
      · exact p1)
    (by decide)

private theorem p60 : grundy (toBoard 1089342) = 0 :=
  node_sound 1089342 [269095, 4350051, 6517, 263207, 1087790, 4347, 525513, 1582] [
  0x1111b85070a, 0x1181b85070a, 0x488d4688706, 0x445b88870c, 0x942c4642718, 0x94644642718, 0xdc442223639, 0x2045b88870c,
  0xa22c4642718, 0xa2644642718, 0xe3442223639, 0x63214650706, 0xd1702303647, 0xd18c2303647, 0x8c6232831e, 0x111704650725,
  0xcc4142c442, 0xdc44221c61e, 0x10b4222c442, 0xe344221c61e, 0x11a22344446, 0xdc44222360e, 0x11c444688763, 0xcc4142c428,
  0xd17022c461e, 0xd421464428, 0xd18c22c461e, 0x11a22344438, 0xd170230361a, 0x163212858639, 0x163214458639, 0x111704650725,
  0x11c444688763, 0x488d4688606, 0x163212858639, 0x1950b11363, 0xe029380b25, 0x18346384260e, 0x163214458639, 0x195210d363,
  0xe02a260b25, 0x18346464260e, 0x942c464260a, 0x1c468c60a60e, 0x1da10c64261a, 0x8c6232821e, 0x1111b85070a, 0xcc4142c428,
  0xe029380b0c, 0x1181b85070a, 0xd421464428, 0xe205380b0c, 0x445b88870c, 0xcc4142c442, 0x1950b1130a, 0x2045b88870c,
  0x10b4222c442, 0x1014cb1130a]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p20
      · exact p11
      · exact p8
      · exact p3
      · exact p24
      · exact p7
      · exact p5
      · exact p2)
    (by decide)

private theorem p61 : grundy (toBoard 1095919) = 0 :=
  node_sound 1095919 [8652007, 789671, 4347, 57575, 1127, 74983, 8423, 39719] [
  0x2205c650623, 0x6205c611f03, 0x6205c611e21, 0x6221c611f03, 0x6221c611e21, 0x1014c32a309, 0x1014c32a261, 0xa22c4688f27,
  0xe3214611e21, 0xa22c4688f26, 0x12205c60a71a, 0x12221c60a71b, 0x12221c60a71a, 0x1014e328319, 0x1014e328318, 0x6205c611e03,
  0x2205c650703, 0x2205c650601, 0x2221c650703, 0x2221c650601, 0xd03046540f, 0xd084c6140e, 0x6109c688f03, 0x6141c688f03,
  0x1014d380b09, 0xe3214688f03, 0x12205c68871b, 0x12221c68871b, 0x1014e340b19, 0x1014c32a207, 0x1014e029a07, 0x2205c650623,
  0x6205c611e03, 0x6205c611e02, 0x1014c32a207, 0x1014c32a206, 0x163213850e08, 0x1a221a858626, 0x1014e029a07, 0x1014e029a06,
  0x163214650e08, 0x1a221c458626, 0x1014e32820f, 0x1014e32820e, 0x12205c60a60b, 0x12205c60a60a, 0x6205c611f03, 0x2205c650703,
  0x12109c61171b, 0x6109c688f03, 0x1e20cc681e01, 0x12109c65071b, 0x1210d465071a, 0x6221c611f03, 0x2221c650703, 0x12141c61171b,
  0x1e260c681e05, 0x1e260c681e01, 0x12141c65071b, 0x12161465071a, 0xa22c4688f27, 0xe3214688f03, 0x1a3213888f0b]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p38
      · exact p23
      · exact p7
      · exact p17
      · exact p1
      · exact p18
      · exact p6
      · exact p15)
    (by decide)

private theorem p62 : grundy (toBoard 1117687) = 0 :=
  node_sound 1117687 [1138791, 263207, 33903, 132163] [
  0x11a22344422, 0xe205c40c21, 0x11a22344423, 0x14644650623, 0x5a30284372f, 0x5a224443717, 0x5a224443716, 0xa3214681715,
  0xa3214681714, 0xa328388172c, 0xe344222362f, 0x11a05c0522f, 0x622c2644727, 0x6221b444707, 0x11a05c2822c, 0xe205c40c02,
  0x11a22344401, 0x11a22344403, 0x22644642603, 0x5330285872f, 0x53224458717, 0xe264221c617, 0x9c214688716, 0x9c214688714,
  0x9c28388872c, 0xe344221c617, 0x11a05c28217, 0x542c2660727, 0x5421b460707, 0x11a05c05214, 0x232828c8f23, 0x232144c8f03,
  0xe205c40b43, 0xa3443842616, 0xa340c642615, 0x11a22344422, 0xe205c40c02, 0x11a22344523, 0x232828c8f23, 0x5421b46062f,
  0x6221b444617, 0xd111a8c8f2f, 0xa340c642615, 0xa340c642614, 0x9c40c65062c, 0xd111c688f2f, 0xe02a340b2f, 0x53224458627,
  0x5a224443607, 0xe142340b2c, 0xe205c40c21, 0x11a22344401, 0x11a22344503, 0x232144c8f03, 0x542c266062f, 0x622c2644617,
  0xd10e44c8f17, 0xa3443842616, 0xa3443842614, 0x9c44385062c, 0xd10e4688f17, 0xe142340b17, 0x53302858627, 0x5a302843607,
  0xe02a340b14, 0x14644650623, 0x22644642603, 0xe205c40a43, 0x9c214688716, 0xa3214681715]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact p28
      · exact p3
      · exact p9
      · exact p0)
    (by decide)

private theorem p63 : grundy (toBoard 1152319) = 0 :=
  node_sound 1152319 [4244591, 525513, 8424623, 132163] [
  0x11162168428, 0x1a303460621, 0x10b4222c463, 0x1a8432a0621, 0x11a22344445, 0x5888c2d0717, 0x5888c2d0716, 0x1c443310641,
  0x11162168429, 0x5c08c298717, 0x5c08c298716, 0x5c40c45871b, 0x5c40c45871a, 0xe142260b1f, 0xe142260b1e, 0xa3443460621,
  0xd180c68429, 0xe109c68871f, 0xe109c68871e, 0xe141c4c871f, 0xe141c4c871e, 0x1014e260b1c, 0x61683111f06, 0xe221c45871f,
  0xe221c45871e, 0x1086a10d31a, 0x632830a1f06, 0x11306029b16, 0x63443421f0a, 0x11305c2830f, 0x11305c2830e, 0x1a303460602,
  0x11162168401, 0x11162168409, 0x19503508602, 0x11a22344401, 0x11a22344405, 0x19883888604, 0x10b4222c401, 0x10b4222c403,
  0x9a304688e02, 0x11162168428, 0x1a303460602, 0x11162168563, 0x19503508602, 0x11a22344545, 0x61683111e17, 0x61683111e16,
  0x19883888604, 0x10b4222c529, 0x614c3811e17, 0x614c3811e16, 0x622c3881e1b, 0x622c3881e1a, 0x11305c2821f, 0x11305c2821e,
  0x9a304688e02, 0x6341a30529, 0xe3444213e1f, 0xe3444213e1e, 0xe2644283e1f, 0xe2644283e1e, 0x11306029a1c, 0x5888c2d0606,
  0xe22c4443e1f, 0xe22c4443e1e, 0x1086a10d21a, 0x5850c650606, 0x1014e260a16, 0x5a10c68860a, 0xe142260a0f, 0xe142260a0e,
  0x1a303460621, 0x10b4222c401, 0x10b4222c509, 0x1a8432a0621, 0x11a22344401, 0x11a22344505, 0x1c443310641, 0x11162168401,
  0x11162168503, 0xa3443460621]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact p48
      · exact p5
      · exact p49
      · exact p0)
    (by decide)

private theorem p64 : grundy (toBoard 2166717) = 0 :=
  node_sound 2166717 [1087790, 8652007, 134331, 8423] [
  0xd405460c2d, 0x1181c650625, 0x1181c642624, 0x1421c650629, 0x1421c642628, 0xd421464503, 0xd421464421, 0x2221c650631,
  0x2221c642630, 0x11322264503, 0x11322264421, 0x11a22344503, 0x11a22344421, 0x11a22344507, 0x11a22344506, 0xd42146440d,
  0x1181c642605, 0x1181c650604, 0x1421c642609, 0x1421c650608, 0xd405460d03, 0xd405460c01, 0x2221c642611, 0x2221c650610,
  0x11306260d03, 0x11306260c01, 0x11a06340d03, 0x11a06340c01, 0x11a06340d07, 0x11a06340d05, 0xe02a340b3c, 0x518c4688743,
  0xe02a340b38, 0x8c68384260c, 0x8c68464260c, 0xd405460c2d, 0xd42146440d, 0xd42146440c, 0xe02a340b3c, 0x11a06340c3d,
  0x11a2234441d, 0x11a2234441c, 0x518c4688743, 0x8c68384260c, 0xd10e28c8707, 0x8c68464260c, 0xd10e44c8707, 0xe02a340a43,
  0xe02a340a41, 0x1181c650625, 0x1181c642605, 0x1181c642601, 0x1421c650629, 0x1421c642609, 0x1421c642601, 0x2221c650631,
  0x2221c642611, 0x2221c642601]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact p24
      · exact p38
      · exact p19
      · exact p6)
    (by decide)

private theorem p65 : grundy (toBoard 8592749) = 0 :=
  node_sound 8592749 [39083, 1087790, 789671, 4459815, 8459367] [
  0x2045b501647, 0x11306029a88, 0x6045c40b622, 0xa3054419e23, 0x1130432a266, 0xe321340c621, 0x11305c28262, 0x2029b508647,
  0x1086a10d288, 0x6045c419604, 0xa321440be05, 0x10868b11266, 0xe3053421601, 0x10869c05264, 0x1014e260a88, 0xe20cc298629,
  0x10346221d71, 0xe260c283609, 0x10346221d72, 0x1014d380a66, 0x10346221d73, 0x11305c2820d, 0x10869c0522b, 0x1130432a209,
  0x11306029a04, 0x2045b501647, 0x2029b508647, 0x2345a22466, 0x1014e260a88, 0x1014e260b72, 0x1014e260b71, 0x11942260b73,
  0x1086a10d288, 0xe20cc298629, 0x1086a10d371, 0x11305c2820d, 0x1086a10d372, 0x1014d380b4c, 0x1022d380b4d, 0x11306029a88,
  0xe260c283609, 0x11306029b72, 0x10869c0522b, 0x11306029b71, 0x1014d380b2c, 0x1022d380b2e, 0xa3054419e23, 0xa321440be05,
  0x123214213601, 0x11306029a04, 0x1014e260b06, 0x1014e260b05, 0x11942260b07]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact p10
      · exact p24
      · exact p23
      · exact p33
      · exact p37)
    (by decide)

private theorem p66 : grundy (toBoard 8789227) = 0 :=
  node_sound 8789227 [1087790, 8427815, 53607, 8423, 8652007, 74983] [
  0xb88a0e427, 0x4388a11c27, 0x2068c213624, 0x6308c21a623, 0xa205c40be21, 0xa20cc40be22, 0xe344284366c, 0xa205c40be09,
  0xa20cc40be0a, 0x11304b1126c, 0x2068c213603, 0x4388a11d23, 0xb88a0e503, 0x11305c05268, 0xa205c443e09, 0xa20cc443e0a,
  0x11305380a6c, 0x2068c283603, 0x4469111d25, 0xc6910e505, 0x11305c40a68, 0x12340c642609, 0x11305c05227, 0x11304b11223,
  0x163054443609, 0xb88a0e427, 0xa205c40be09, 0xb88a0e426, 0xa205c443e09, 0xc6910e446, 0x1014e029b71, 0x11942029b79,
  0x4388a11c27, 0xa20cc40be0a, 0x4388a11c25, 0xa20cc443e0a, 0x4469111c45, 0x1086a029b71, 0x1182a029b79, 0x2068c213603,
  0x2068c283603, 0xe3444688f79, 0x12340c642609, 0x162643850e68, 0x162643888e68, 0xe2643888f69, 0x6308c21a623, 0x11305c05227,
  0xe2643888f4e, 0x163054443609, 0x1014e029b06, 0x163214642601, 0x11942029b07]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact p24
      · exact p36
      · exact p16
      · exact p6
      · exact p38
      · exact p18)
    (by decide)

private theorem p67 : grundy (toBoard 8916471) = 0 :=
  node_sound 8916471 [4459861, 525513, 4459815, 8914023, 134331, 2237037, 74983] [
  0x1380b888626, 0x13843888625, 0x4468b46062f, 0x9380b888625, 0x1a844681622, 0x1a80c681621, 0x8c6118c42b, 0xe340c65062d,
  0x11a2234442a, 0x11a06340c29, 0x5310270c27, 0xe205c0522f, 0x5981280be27, 0x5988280be27, 0xe205c2822c, 0x1a80c681606,
  0x1a844681605, 0x6068a644617, 0x9a80c681605, 0x13843888602, 0x1380b888601, 0x5310270c13, 0xe340c642615, 0x11a06340c12,
  0x11a22344411, 0x8c6118c407, 0xe205c28217, 0x4b814419e07, 0x4b884419e07, 0xe205c05214, 0xe029c40b27, 0xe141c40b07,
  0xe141c40b03, 0x12260b888625, 0x11460c681605, 0x1380b888626, 0x1a80c681606, 0xe141c40a43, 0xe029c40b27, 0x1510e4688622,
  0x14a0e3881602, 0xe141c40a42, 0x13843888625, 0x1a844681605, 0xe029c40a43, 0xe141c40b07, 0x15111c688621, 0x14a11b881601,
  0xe029c40a41, 0x9380b888625, 0x9a80c681605, 0xe205c40a43, 0xe340c642615, 0x11460c681605, 0x194644688e04, 0xe340c65062d,
  0x12260b888625, 0x1a2643881e24]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p34
      · exact p5
      · exact p33
      · exact p12
      · exact p19
      · exact p31
      · exact p18)
    (by decide)

private theorem p68 : grundy (toBoard 9055463) = 0 :=
  node_sound 9055463 [74983, 53607, 4350051, 17173607] [
  0x11a22344422, 0x11a06340c21, 0x1130432a274, 0x2264380ae74, 0x6340c443688, 0x63444443688, 0x11305c28270, 0x11a06340c02,
  0x11a22344401, 0x11304b11274, 0x22643811e74, 0x6340c458688, 0x63444458688, 0x11305c05270, 0x1c0544c8774, 0x1c08c4c8774,
  0xa26444c8743, 0xdc444681604, 0x1c0544c8688, 0x1c08c4c8688, 0xe205c40b4b, 0xe340b888e41, 0x11305c28207, 0x1130432a203,
  0xe142260b07, 0x11a22344422, 0x11a06340c02, 0x1952260b74, 0x1c0544c8774, 0x6221c681e70, 0x6221c688e70, 0xe142260a88,
  0x11a06340c21, 0x11a22344401, 0x588a260b74, 0x1c08c4c8774, 0x622c4681e70, 0x622c4688e70, 0xe02a260a88, 0x2264380ae74,
  0x22643811e74, 0xa26444c8643, 0xe340b888e41, 0x2264380ae70, 0x22643811e70, 0xe205c40a4b, 0xdc444681604, 0xe142260b07,
  0x1952260b03, 0x11305c28207]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact p18
      · exact p16
      · exact p11
      · exact p50)
    (by decide)

private theorem p69 : grundy (toBoard 16856439) = 0 :=
  node_sound 16856439 [2237037, 1099950, 1092231, 525358, 8459367, 536811, 8914023, 4459861, 263207, 39083] [
  0x110e3460623, 0xb884681645, 0x1014e029b91, 0x118c3460623, 0x5181c611e21, 0x94643811e28, 0xc350a62162b, 0x1214c380af29,
  0x1614c3842662, 0x1214c380ae62, 0x1014e029a90, 0x11a844681644, 0xe340b42162b, 0x19950460a622, 0xe340b40c629, 0xe028b1132b,
  0x19950460a616, 0xe028b11329, 0x5460c611e05, 0xe340b40c617, 0x19a304611612, 0xc350a621607, 0x1d82a3881603, 0x11a844681614,
  0xb884681602, 0x1dc283881603, 0x19a80c4c1614, 0x11306260b91, 0x21a80b501615, 0x1614c3842611, 0x1014e029a13, 0x110e3460623,
  0xe028b1132b, 0x1014e029d91, 0x1d82a3881603, 0x1d82a3881602, 0x1d10e4688602, 0x25a224688690, 0xb884681645, 0x19950460a616,
  0x19950460a614, 0x1614c3842611, 0xe028b11223, 0x1222c3811e10, 0xe028b11221, 0x118c3460623, 0x11a844681614, 0x11a844681610,
  0x5460c611e05, 0x1dc283881603, 0x11c444688610, 0x1214c380af29, 0x1014e029a13, 0x1014e029a03]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p31
      · exact p26
      · exact p25
      · exact p4
      · exact p37
      · exact p21
      · exact p12
      · exact p34
      · exact p3
      · exact p10)
    (by decide)

private theorem p70 : grundy (toBoard 25759143) = 0 :=
  node_sound 25759143 [8427815, 4459861] [
  0x11a22344490, 0x1330266421, 0xa7118c343, 0x21683881e72, 0x5162109ce21, 0x4b883214e28, 0xa7118c224, 0x1330266402,
  0xa7118c207, 0x1330266529, 0x4b883214e06, 0x8170189d25, 0x4b883222e02, 0x133026632d, 0x484e22c4603, 0x8c6014e307,
  0x8c6014e303, 0x590a1710706, 0x59423888f03, 0x21683881e04, 0x5c443284603, 0x11a22344401, 0xe20610d343, 0x11a22344490,
  0x1330266402, 0x8c6014e243, 0x484e22c4603, 0x484e22c4602, 0x5162111ae04, 0x8c6014e242, 0x1330266421, 0x8c6014e307,
  0x8170189c29, 0x590a1710706, 0x1330266425, 0x59111710621, 0x133026622d, 0x21683881e72, 0xa7118c207, 0xa7118c203,
  0x4b883214e06, 0x5c443284603, 0x1c40c2d0641, 0x59423888f03, 0x11a22344401, 0x10869c40a43]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact p36
      · exact p34)
    (by decide)

private theorem p71 : grundy (toBoard 8191) = 0 :=
  node_sound 8191 [4347, 6517, 1582, 9455, 8423, 1127, 1535] [
  0x2321465063e, 0x2328465063d, 0x5405c65062d, 0x2344465063b, 0x5421c65062b, 0x542c465062b, 0x8468c61162f, 0xdc08c65062b,
  0x195230523f, 0x588a30523f, 0x5421c642625, 0x9c0630523f, 0x5405c642623, 0x540cc642623, 0x8468c60a627, 0xe308c650633,
  0x1014e30523f, 0x1086a30523f, 0x6221c642625, 0x1130630523f, 0x6205c642623, 0x620cc642623, 0xa068c60a627, 0x11c44465062f,
  0x16305461163b, 0x16308c61163b, 0x16305460a639, 0x16340c61163d, 0x16321460a639, 0x16328460a63a, 0x1952328229, 0x2321464261e,
  0x2328464261d, 0x5405c64260d, 0x2344464261b, 0x5421c64260b, 0x542c464260b, 0x8468c60a60f, 0xdc08c64260b, 0x195232821f,
  0x588a32821f, 0x5421c650605, 0x9c0632821f, 0x5405c650603, 0x540cc650603, 0x8468c611607, 0xe308c642613, 0x1014e32821f,
  0x1086a32821f, 0x6221c650605, 0x1130632821f, 0x6205c650603, 0x620cc650603, 0xa068c611607, 0x11c44464260f, 0x16305460a61b,
  0x16308c60a61b, 0x163054611619, 0x16340c60a61d, 0x163214611619, 0x16328461161a, 0x1952305209, 0x19a10c681725, 0x19a064681705,
  0xe206340b47, 0x19a224681705, 0xe02a340b27, 0xe142340b07, 0xe142340b03, 0x2321465063e, 0x2321464261e, 0xe142340a47,
  0x19a10c681725, 0xd10e4688623, 0xd10e4681603, 0xe142340a46, 0x2328465063d, 0x2328464261d, 0xe02a340a47, 0x19a064681705,
  0xd111c688623, 0xd111c681603, 0xe02a340a45, 0x2344465063b, 0x2344464261b, 0xe206340a47, 0x19a224681705, 0xd181c688625,
  0xd181c681605, 0xe206340a43, 0xdc08c65062b, 0xdc08c64260b, 0x9c06340a47, 0xe308c650633, 0xe308c642613, 0x11306340a47]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p7
      · exact p8
      · exact p2
      · exact p13
      · exact p6
      · exact p1
      · exact p41)
    (by decide)

private theorem p72 : grundy (toBoard 794095) = 0 :=
  node_sound 794095 [53607, 9455, 1582, 57575, 74983, 527855, 4459815, 8423] [
  0x2205c45862b, 0x220cc45862b, 0x6308c642678, 0x2260c45862d, 0x6340c642678, 0x63444642678, 0xa068c21a62f, 0xe308c45862b,
  0x220cc443723, 0x2205c443703, 0x2205c443621, 0x2221c443703, 0x2221c443621, 0x222c4443622, 0xa068c213627, 0x2205c44360b,
  0x220cc44360b, 0x6308c650678, 0x2260c44360d, 0x6340c650678, 0x63444650678, 0xa068c21360f, 0xe308c44360b, 0x220cc458723,
  0x2205c458703, 0x2205c458601, 0x2221c458703, 0x2221c458601, 0x222c4458602, 0xa068c21a607, 0x1183144c8727, 0x1182a44c8707,
  0x11306260a70, 0x1184644c8707, 0x1086a260a70, 0x1014e260a70, 0x11306340a78, 0x163214688641, 0x11306260a43, 0x11306340a47,
  0x2205c45862b, 0x2205c44360b, 0x1332260b27, 0x1183144c8727, 0x1990a4650e2a, 0x1990a4642e0a, 0x5382260b23, 0x220cc45862b,
  0x220cc44360b, 0x5382260b07, 0x1182a44c8707, 0x199114650e29, 0x199114642e09, 0x1332260b03, 0x2260c45862d, 0x2260c44360d,
  0x8c62260b07, 0x1184644c8707, 0x199814650e29, 0x199814642e09, 0xa72260b03, 0xe308c45862b, 0xe308c44360b, 0xe308c443603,
  0x163214688641, 0x1dc44445862f, 0x1dc44444360f, 0x1dc444443607, 0x11306260a43]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p16
      · exact p13
      · exact p2
      · exact p17
      · exact p18
      · exact p51
      · exact p33
      · exact p6)
    (by decide)

private theorem p73 : grundy (toBoard 2657775) = 0 :=
  node_sound 2657775 [2657710, 4269159, 2237037, 4347, 263207, 17647, 17173607, 57575, 134331, 536811, 8423, 4244591] [
  0x23444688622, 0x23444681621, 0x5a843444743, 0x5a843460627, 0x94644611e2a, 0x9384460ae29, 0x5a843444624, 0x5c44346062b,
  0x93844611e26, 0x9464460ae25, 0x5c443444628, 0xd460c458e2d, 0xd460c443e2c, 0x11a22264470f, 0x11a22264470e, 0x23444681602,
  0x23444688601, 0x5a843460743, 0x5a843444607, 0x9464460ae0a, 0x93844611e09, 0x5a843460604, 0x5c44344460b, 0x9384460ae06,
  0x94644611e05, 0x5c443460608, 0xd460c443e0d, 0xd460c458e0c, 0x11a22266070f, 0x11a22266070d, 0x1622c44c1735, 0x11305380a71,
  0x11305c40a70, 0x1a22c3888f23, 0x11305c40a43, 0x11305380a42, 0x1e221c4c8707, 0x23444688622, 0x23444681602, 0x1e221b508643,
  0x1622c44c1735, 0x21a80c4c1f43, 0x21a80c4c8f43, 0x1e221b508642, 0x1a22c3888f23, 0x2610d4688732, 0x26109c688731, 0x1332260b37,
  0x29a3044c8737, 0x11a22266062f, 0x11a22264460f, 0x5381c40b27, 0x23444681621, 0x23444688601, 0x1a22c3888e61, 0x11305380a71,
  0x2e16844c1604, 0x2e16844c8624, 0x5381c40b0f, 0x1e221c4c8707, 0x1622c44c1643, 0x1622c44c8643, 0x5382260b0f, 0x29a2244c870f,
  0x1622c44c1641, 0x1622c44c8641, 0x1332260b0b, 0x5a843460627, 0x5a843444607, 0x5a843444603, 0x5c44346062b, 0x5c44344460b,
  0x5c443444603, 0x11305c40a43]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p52
      · exact p32
      · exact p31
      · exact p7
      · exact p3
      · exact p14
      · exact p50
      · exact p17
      · exact p19
      · exact p21
      · exact p6
      · exact p48)
    (by decide)

private theorem p74 : grundy (toBoard 4314479) = 0 :=
  node_sound 4314479 [1120691, 4459861, 9178343, 2230055, 16917607, 4459815, 1087790, 74983, 269095] [
  0x1c054458629, 0x6205c688f07, 0x6205c688f06, 0xa26444c8641, 0x63444419623, 0x6344440b703, 0x6344440b621, 0xe141c28509,
  0xe141c28461, 0xe141c2850d, 0xe141c2850c, 0xe141c2850b, 0xe141c2850a, 0xe141c2830f, 0xe141c2830e, 0x6344440b607,
  0xd42c440be0b, 0x63444419605, 0x1c054458703, 0xe029c0532b, 0x2308c419601, 0xe029c05329, 0xa26444c8604, 0x11a844283607,
  0x12141b508703, 0x162643444607, 0x1a308c4c1603, 0x16141c2d0703, 0x1e3443508e08, 0xe141c28409, 0x222c380a603, 0x222643842605,
  0x15a2244c8f07, 0x1c054458629, 0x6344440b607, 0x6344440b606, 0xa26444c8604, 0x620cc688f23, 0x6205c688e03, 0x6205c688e02,
  0xe141c28409, 0xe141c28408, 0xe141c2840d, 0xe141c2840c, 0xe141c2840b, 0xe141c2840a, 0xe141c2820f, 0xe141c2820e,
  0x6205c688f07, 0xd42c440be0b, 0xd42c440be09, 0x222c380a603, 0xe029c0522b, 0x220cc611601, 0xe029c05229, 0xa26444c8641,
  0x11a844283607, 0x11a844283603, 0x15a2244c8f07, 0x1a260c611f03, 0x161684283e03, 0x1da844688661, 0xe141c28509, 0x1c054458703,
  0x21c2144c8f05, 0x162643444607]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p46
      · exact p34
      · exact p55
      · exact p30
      · exact p40
      · exact p33
      · exact p24
      · exact p18
      · exact p20)
    (by decide)

private theorem p75 : grundy (toBoard 4796079) = 0 :=
  node_sound 4796079 [4269159, 53607, 1099950, 17173607, 4459861, 39083, 6517, 8656083, 1092231, 269095] [
  0x2141b460e35, 0x5310b50164b, 0xa205c419631, 0xda80c458e25, 0xc429405c48, 0x10a62340c703, 0x10a62340c621, 0x2340b460e35,
  0xe221c44470, 0xa3054419631, 0xa305440b630, 0xc230445c41, 0x15380c213752, 0x15384440b752, 0x193844443684, 0x10a62340c607,
  0x1d460c40b60b, 0xda80c458e04, 0xa305440b60b, 0xa205c419603, 0x2141b460f03, 0x2141b460e01, 0xc230445c0c, 0x20c0d444360b,
  0x1034644c1605, 0xc429405c05, 0x15380c2d0753, 0x153063508707, 0x14c09b501609, 0xda844650f43, 0xe221c44409, 0x26264380a605,
  0x19384444360f, 0x2141b460e35, 0x10a62340c607, 0x15306350864b, 0xc230445c0c, 0x103464443606, 0x1130642c2e0a, 0x15306350864a,
  0x5310b50164b, 0x20c0d444360b, 0x20c0d4443609, 0xda844650f43, 0x9111b80af03, 0x1330388160a, 0x13303881608, 0xda80c458e25,
  0x1d460c40b60b, 0xda80c458e21, 0x19384444360f, 0x19384444360b, 0x15380c21360d, 0x15380c213609, 0x2340b460e35, 0xc429405c05,
  0x19421b508f07, 0xa305440b60b, 0xe221c44409, 0x63444611e0c]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p32
      · exact p16
      · exact p26
      · exact p50
      · exact p34
      · exact p10
      · exact p8
      · exact p39
      · exact p25
      · exact p20)
    (by decide)

private theorem p76 : grundy (toBoard 4984311) = 0 :=
  node_sound 4984311 [1092231, 8656083, 17173607, 4459815, 525513, 8424175, 536811, 3575, 39083] [
  0xb0a445862b, 0xb11445862b, 0x5111c4c8e23, 0x9384468862c, 0xdc40c68176a, 0xdc44468176a, 0x10388b06262f, 0x9a844681743,
  0x6308c688e2a, 0x63054688e29, 0x190a4443621, 0x9a844681624, 0x11181b22262f, 0x1118c322262f, 0x11888b054627, 0x190a4443613,
  0x19114443613, 0x5111c4c8e03, 0x9a844681614, 0xe340c688789, 0xe3444688789, 0x11888b054617, 0x93844688743, 0x63054688e12,
  0x6308c688e11, 0xb0a4458601, 0x93844688604, 0x11181b214617, 0x1118c3214617, 0x10388b062607, 0x15c053888668, 0x15c08b888668,
  0x19a843508743, 0x15c053888641, 0x163053881641, 0xe141380b07, 0x1e3444688678, 0xb0a445862b, 0x190a4443613, 0x190a4443612,
  0x15c053888668, 0x21111b501727, 0x20a11b508727, 0xe141380a78, 0xb11445862b, 0x19114443613, 0x19114443611, 0x15c08b888668,
  0x2110e3501707, 0x20a0e3508707, 0xe029380a78, 0x9384468862c, 0x9a844681614, 0x19a843508643, 0x1e3444688678, 0x2116244c1707,
  0x20a6244c8707, 0x21181c4c1705, 0x93844688743, 0x15c053888641, 0xdc40c681605, 0x9a844681743, 0x163053881641, 0xe340c688625]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p25
      · exact p39
      · exact p50
      · exact p33
      · exact p5
      · exact p53
      · exact p21
      · exact p42
      · exact p10)
    (by decide)

private theorem p77 : grundy (toBoard 5000431) = 0 :=
  node_sound 5000431 [53607, 4459861, 536811, 57575, 1099950, 74983, 17173607] [
  0x2205b508653, 0x220cb508653, 0x416a3421625, 0x93843460627, 0x594242c2643, 0x595042c2643, 0x9c05c28369, 0xe308b508653,
  0x4b114642f26, 0x4b0a4642f06, 0x10c09c40b621, 0x15c443842e78, 0x1460c40b684, 0x1464440b684, 0x9c05c28268, 0x10c09c40b60b,
  0x10c0d440b60b, 0x10c09c419609, 0x19384461160c, 0x416a3421603, 0x41713421603, 0x9c05c05369, 0x4b424283607, 0x4b504283607,
  0x594242c2605, 0x19a844688743, 0x220cb508725, 0x2205b508705, 0x2205b508601, 0x9c05c2820f, 0x15a844650f53, 0x15c443842e0c,
  0x1460c40b60d, 0x2205b508653, 0x10c09c40b60b, 0x10c09c40b60a, 0x4b424283607, 0x4b424283606, 0x4b0a4642e0a, 0x13223888e68,
  0x220cb508653, 0x10c0d440b60b, 0x10c0d440b609, 0x4b504283607, 0x4b504283605, 0x4b114642e09, 0x13303888e68, 0x93843460627,
  0x19384461160c, 0x93843460623, 0x1460c40b60d, 0x1460c40b609, 0x154644611f69, 0x153844611e68, 0xe308b508653, 0x9c05c2820f,
  0x9c05c28207, 0x19a844688743, 0x15a844650f53, 0x162644688f51]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p16
      · exact p34
      · exact p21
      · exact p17
      · exact p26
      · exact p18
      · exact p50)
    (by decide)

private theorem p78 : grundy (toBoard 5583223) = 0 :=
  node_sound 5583223 [4269159, 269095, 53607, 4459861, 16917607, 39083, 567687, 1126503, 2237037, 6517] [
  0x198142c2755, 0x582a440bf13, 0xe045c21468, 0x9c442708f6e, 0x198142c2754, 0xd8509423e23, 0x120653284684, 0x11305c40a4c,
  0x20654283751, 0x610d2621e23, 0xe045c2146a, 0x1014dc0522b, 0xa045c283e81, 0x1614c188366a, 0x1014dc28228, 0x6029b40ce13,
  0x1a02d308ce15, 0xd8509423e06, 0x1014dc28217, 0xe221b062e05, 0x15a063460713, 0x1014dc05214, 0x1e0652303615, 0x9a3018d0f2b,
  0x11305c40a10, 0x214d82a511, 0xe045c21403, 0xe045c21413, 0x604d831529, 0x120653284607, 0x604d83152b, 0x198142c2755,
  0x6029b40ce13, 0x6029b40ce12, 0x604d831529, 0x214d82a462, 0x582a440be03, 0x8c6210d351, 0x582a440bf13, 0x1a02d308ce15,
  0x219113222f03, 0x214d82a511, 0x604d831481, 0x2610d260ce13, 0x604d831485, 0x9c442708f6e, 0x1e0652303615, 0x1e0652303611,
  0x120653284607, 0x8c6210d313, 0x198142c2605, 0xe205c40b6c, 0x1014dc28217, 0x9a3018d0f2b, 0xe305070ae03, 0xe045c21403,
  0xe32118c2e05, 0xe205c40b55, 0x263052708e11, 0x11305c40a4c]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p32
      · exact p20
      · exact p16
      · exact p34
      · exact p40
      · exact p10
      · exact p22
      · exact p27
      · exact p31
      · exact p8)
    (by decide)

private theorem p79 : grundy (toBoard 6595823) = 0 :=
  node_sound 6595823 [269095, 1087790, 57575, 8427815, 39719, 8423, 6517] [
  0x1014e260a86, 0x10869c40a49, 0x202d3460e23, 0x11305c40a49, 0x20653460e25, 0x6045a303705, 0x6045a303641, 0xa221a8c1f0d,
  0x11305c05227, 0x222c3460e23, 0x222c3444e22, 0x22643460e25, 0x22643444e24, 0x11305c28303, 0x11305c28221, 0x11305c2820f,
  0x222c3444e0b, 0x202d3460e03, 0x22643444e0d, 0x20653460e05, 0xe045a2e0705, 0x11305c05209, 0x6045a303607, 0xe34422c4607,
  0x10869c40a02, 0x6045a843607, 0xe3442644607, 0x10869380a02, 0x1222c4443e0b, 0x122644443e0d, 0x1014e260a01, 0x1014e260a86,
  0x11305c2820f, 0x11305c2820e, 0x6045a303607, 0x6045a303606, 0x2109a708e03, 0x2109a708e02, 0x6045a843607, 0x6045a843606,
  0x2109a8c8e03, 0x2109a8c8e02, 0x6045a8c1606, 0xa221a8c1e08, 0x12109a8c8e02, 0x16221a708f65, 0x10869c40a49, 0x222c3444e0b,
  0x222c3444e09, 0x1222c4443e0b, 0x1222c4443e09, 0x222c4443e09, 0x1a02d3508f05, 0x11305c40a49, 0x22643444e0d, 0x22643444e09,
  0x122644443e0d, 0x122644443e09, 0x22644443e09, 0x1a0653508f05, 0xa221a8c1f0d, 0xe34422c4607, 0x16221a708f0f, 0xe3442644607,
  0x16221a8c8f0f, 0xa32128c8f03, 0x163212708f07]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p20
      · exact p24
      · exact p17
      · exact p36
      · exact p15
      · exact p6
      · exact p8)
    (by decide)

private theorem p80 : grundy (toBoard 8952303) = 0 :=
  node_sound 8952303 [1126503, 1092231, 4269159, 4350051, 525513, 8423655, 74983, 57575, 17173607] [
  0x183144c1727, 0x5850c458627, 0x183144c1726, 0x5888c458627, 0x5850c443723, 0x99503501726, 0x5850c443622, 0x9a3044c1727,
  0xe221c458627, 0x9a3044c1726, 0x1140cb22262f, 0x9a8444c1746, 0x11460b22262f, 0x11c44306262f, 0x1140cb21462b, 0x183144c8727,
  0x5850c443607, 0x183144c8725, 0x5888c443607, 0x5850c458723, 0x99503508725, 0xe221c458609, 0x9a3044c8727, 0xe221c443607,
  0x9a3044c8725, 0x1140cb21460f, 0x9a8444c8745, 0x11460b21460f, 0x11c44305460f, 0x1140cb22260b, 0x11305380a71, 0x10869380a71,
  0x1014dc40a70, 0x158313888727, 0x1014dc40a46, 0x11305380a42, 0x19a3044c8727, 0x183144c1727, 0x183144c8727, 0x1e045b508646,
  0x158313888727, 0x163214688f72, 0x16221c688f71, 0x1582a3888642, 0x5850c458627, 0x5850c443607, 0x588a260b73, 0x11305380a71,
  0x183144c8623, 0x183144c1603, 0x183144c1601, 0x5888c458627, 0x5888c443607, 0x9c06260b73, 0x10869380a71, 0x188544c8625,
  0x188544c1605, 0x188544c1601, 0x9a3044c1727, 0x9a3044c8727, 0x21c214681601, 0x19a3044c8727, 0x16221c688f0a, 0x163214688f09,
  0x588a260b23, 0x1014dc40a46]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p27
      · exact p25
      · exact p32
      · exact p11
      · exact p5
      · exact p35
      · exact p18
      · exact p17
      · exact p50)
    (by decide)

private theorem p81 : grundy (toBoard 16928239) = 0 :=
  node_sound 16928239 [2237037, 4459815, 8652007, 8423655, 8423, 4347, 17173607] [
  0xb424650627, 0xb504650627, 0xe20432a34b, 0x59423842707, 0x59423842706, 0xb424642703, 0xe20432a34a, 0x9c05c0522f,
  0x5460c61162c, 0x5464461162c, 0xca80c4c423, 0x5460c60a629, 0x142c380a622, 0x1421b80a621, 0x9c05c28228, 0xb424642607,
  0xb504642607, 0xe204b1134b, 0x59423850707, 0x59423850705, 0xb424650703, 0xe204b11349, 0x9c05c2820f, 0x5460c60a60c,
  0x5464460a60c, 0xca1044cc03, 0x5460c611609, 0x142c3811602, 0x1421b811601, 0x9c05c05208, 0x1014e260b94, 0x1086a260b94,
  0x9a0644c8703, 0xda064688707, 0x1014e260a90, 0x1086a260a90, 0x11a8428c874b, 0x15464284360f, 0x1014e260a51, 0xb424650627,
  0xb424642607, 0xb424642606, 0x1014e260b94, 0x59423850625, 0x59423842605, 0x59423842604, 0xb504650627, 0xb504642607,
  0xb504642605, 0x1086a260b94, 0x59503850626, 0x59503842606, 0x59503842604, 0x59423842707, 0x59423850707, 0x19a80b888e41,
  0x15464284360f, 0xe204b11227, 0xe20432a207, 0xe20432a203, 0x9c05c0522f, 0x9c05c2820f, 0x9c05c28207, 0xda064688707,
  0x1014e260a51, 0x1014e260a41]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p31
      · exact p33
      · exact p38
      · exact p35
      · exact p6
      · exact p7
      · exact p50)
    (by decide)

private theorem p82 : grundy (toBoard 105983) = 0 :=
  node_sound 105983 [1095919, 269095, 3575, 2172071, 789671, 8459367, 4459815, 9455, 74983, 1127, 8424623, 33903] [
  0x23214688e28, 0x23284688e28, 0x6308c419627, 0xa26444c8647, 0xe340c419e2b, 0xe3444419e2b, 0x12340c40b629, 0xe206260b47,
  0x15c214419e27, 0x15c284419e27, 0x19c214213e25, 0x9c0610d22c, 0x1a321421ae23, 0x1a328421ae23, 0x16321440be21, 0x11306260a44,
  0x1014e10d223, 0x1086a10d223, 0x1014e029a21, 0x1130610d22c, 0x1e340c642663, 0x1e3444642663, 0x222644443e24, 0x11306029b43,
  0x1086a029b2b, 0x1014e029b0b, 0x1014e029b0a, 0x11306029a24, 0x26340c21a62f, 0x26344421a62f, 0x26340c21362d, 0x1014e029a13,
  0x1086a029a13, 0x1014e10d211, 0x11306029a1c, 0x19c214213e0b, 0x19c284213e0b, 0x6308c419603, 0x23214688e01, 0x12340c40b607,
  0x12344440b607, 0xe340c419e05, 0x9c0610d20c, 0x26340c21361f, 0x26344421361f, 0x26340c21a61d, 0x2a340c443e0d, 0x2a3444443e0e,
  0xa26444c8745, 0x11306260a10, 0x2e340c2c261d, 0x2e34442c261e, 0x1e221c4c1611, 0xa22c468872d, 0xa221c68870d, 0x1e308c642613,
  0x23214688e28, 0x1014e029a13, 0x1014e029a12, 0x2a340c443e0d, 0x2a340c443e0c, 0x199424443e07, 0x199424443e06, 0xa22c468872d,
  0x159114681f27, 0x1014e029a1b, 0x1014e029a1a, 0x2e321464261d, 0x2e321464261c, 0x26221c44361f, 0x26221c44361e, 0x23284688e28,
  0x1086a029a13, 0x1086a029a11, 0x2a3444443e0e, 0x2a3444443e0c, 0x199504443e07, 0x199504443e05, 0xa221c68870d, 0x1590a4681f07,
  0x1086a029a1b, 0x1086a029a19, 0x2e328464261e, 0x2e328464261c, 0x2622c444361f, 0x2622c444361d, 0xa26444c8647, 0x11306029a1c,
  0x11306029a18, 0x11306260a10, 0x9c06260b63, 0xe206260a0c, 0xe206260a08, 0xe206260b47, 0x23214688e01, 0x9c0610d343,
  0x11306260a44]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p61
      · exact p20
      · exact p42
      · exact p29
      · exact p23
      · exact p37
      · exact p33
      · exact p13
      · exact p18
      · exact p1
      · exact p49
      · exact p9)
    (by decide)

private theorem p83 : grundy (toBoard 1150463) = 0 :=
  node_sound 1150463 [1098959, 1117687, 34767, 8427815, 1535, 4347, 263207, 39083, 17647, 1082495] [
  0x11a22344422, 0x22643460e27, 0x11a22344423, 0x626444c8641, 0x9a80c688e2c, 0x9c05380d06, 0xe1614443f12, 0x634444c8641,
  0x9c40c688e2c, 0xd405460d06, 0xe3214443f12, 0x114644688e2c, 0x15464421ae2e, 0x19a22444371f, 0x19a22444371e, 0x11306260a81,
  0xa340c688e2c, 0x11306260b12, 0xe221c2c2706, 0x122644688e2c, 0x16264421ae2e, 0x1e16142c2716, 0x222643444e24, 0x223443460e2b,
  0x16344421ae2e, 0x1e32142c2716, 0x223443444e28, 0xa340c681e21, 0x11a0426622f, 0x1a221b44470f, 0x11a04a7022d, 0xa340c681e1c,
  0x11a22344401, 0x11a22344403, 0x222643444e17, 0x162644213e1e, 0x26168468872c, 0x222643460e14, 0x223443444e1b, 0x163444213e1e,
  0x26328468872c, 0x223443460e18, 0x9a80c688e05, 0x11a04a7021f, 0x15464421ae0d, 0x11a0426621d, 0x626444c8604, 0x21a2244c8717,
  0x21a2244c8713, 0x62644688604, 0x21a22468871b, 0x21a224688713, 0x11306260a10, 0x11a22344422, 0xa340c681e1c, 0x11a22344523,
  0x626444c8604, 0xa344350172c, 0x9c05380c06, 0xe221c2c2612, 0x62644688604, 0xa344388172c, 0xa305a80c06, 0xe221c642612,
  0x1234428c872c, 0x1610d28c872e, 0x1a221b44461f, 0x1a221b44461e, 0x11306260a10, 0xa344468172c, 0x11306260a12, 0xe1614443e06,
  0x21a3044c8727, 0x1610d44c872e, 0x1e16142c2616, 0x21a2244c8642, 0x21a30468872b, 0x1610d468872e, 0x1e1614642616, 0x21a224688662,
  0xa340c681602, 0x1332340b2f, 0x19a22444360f, 0x5382340b2d, 0x22643460e27, 0x11a22344401, 0x11a22344503, 0x21a2244c8717,
  0x16109c4c871e, 0x2634442d062c, 0x21a3044c8714, 0x21a22468871b, 0x16109c68871e, 0x26344465062c, 0x21a304688718, 0x261684688626,
  0x5382340b1f, 0x1610d28c870d, 0x1332340b1d, 0x626444c8641, 0x222643444e17, 0x222643444e13, 0x634444c8641, 0x223443444e1b,
  0x223443444e13, 0x11306260a81]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p45
      · exact p62
      · exact p43
      · exact p36
      · exact p41
      · exact p7
      · exact p3
      · exact p10
      · exact p14
      · exact p44)
    (by decide)

private theorem p84 : grundy (toBoard 1160831) = 0 :=
  node_sound 1160831 [269095, 4459815, 4459861, 1087790, 8656083, 2230055, 39719, 39083, 525513, 2657710, 1152319, 8424623, 1082495, 1138791, 8914023, 1127, 1089342, 2172071, 789671, 1582, 536811] [
  0x11942328430, 0x22e468871d, 0x22e468871c, 0x516244c8f17, 0x11942328431, 0x888d460a70b, 0x888d460a70a, 0x532244c8f17,
  0x11162168431, 0x8c0d460a70b, 0x8c0d460a70a, 0xd460c611f13, 0xd460c611f12, 0x1146442d0f06, 0x154642843661, 0x1a221c68871d,
  0x1a221c68871c, 0x222c460a719, 0x1a22c380a663, 0x616142d0f16, 0x1e1683222633, 0x8c62029b1f, 0x8c62029b1e, 0x632142d0f16,
  0x1e3283222633, 0xe142029b1f, 0xe142029b1e, 0x1190a308d0b, 0x1190a308d0a, 0x21a22344470f, 0x21a22344470e, 0x26340c419611,
  0x29a844688644, 0x2da843460745, 0x11942328401, 0x11942328405, 0x3234442d064c, 0x1e1683222615, 0x35464428361d, 0x29a844688622,
  0x39384230361b, 0x29c444688622, 0x394642303617, 0x3234442d0632, 0x3d464230361f, 0x15464284360f, 0x4222c4688601, 0x19464384260d,
  0x454644443e0f, 0x11942328430, 0x26340c419611, 0x26340c419610, 0x35464428361d, 0x35464428361c, 0x1146442d0e0e, 0x4a81b310745,
  0x15464284360f, 0x15464284360e, 0x1190a308c1d, 0x1330b1132b, 0x35464468161c, 0x231b888729, 0x21a22344461f, 0x21a22344461e,
  0x454644443e0f, 0x1130610d383, 0xd460c611e0d, 0x133210d32b, 0x49460c4c160d, 0x49460c4c160c, 0x516244c8e05, 0x516244c8e04,
  0x44c684642e0e, 0x222c460a612, 0x4e340c40b61f, 0x4e340c40b61e, 0x22e4688603, 0x22e4688602, 0x8c62029a17, 0x8c62029a16,
  0x22e468871d, 0x29a844688644, 0x519114650719, 0x4222c4688601, 0x231b88870d, 0x30c68468864c, 0x1330b1130b, 0x516244c8f17,
  0x29a844688622, 0x4a81b310707, 0x532244c8f17, 0x29c444688622, 0x4c41b310707, 0x1a221c68871d, 0x11942328401, 0x1130610d311]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p20
      · exact p33
      · exact p34
      · exact p24
      · exact p39
      · exact p30
      · exact p15
      · exact p10
      · exact p5
      · exact p52
      · exact p63
      · exact p49
      · exact p44
      · exact p28
      · exact p12
      · exact p1
      · exact p60
      · exact p29
      · exact p23
      · exact p2
      · exact p21)
    (by decide)

private theorem p85 : grundy (toBoard 4312559) = 0 :=
  node_sound 4312559 [8423655, 2230055, 8914023] [
  0x11a22344422, 0x11a06340c21, 0x11a22344423, 0x13843460e2f, 0x622c444372b, 0x6221c44370b, 0x6221c44370a, 0xe206029b53,
  0x622c4443f27, 0x6221c443f07, 0x6221c443f06, 0xe206029b52, 0x9460c21a627, 0x9464421a627, 0x13843444e24, 0x11a06340c02,
  0x11a22344401, 0x11a22344403, 0x13843444e0f, 0x622c445872b, 0x6221c45870b, 0x9460c21a60d, 0xe20610d353, 0x622c4458f27,
  0x6221c458f07, 0x6221c458f05, 0xe20610d351, 0x9460c213607, 0x94644213607, 0x13843460e04, 0x1a10b50872f, 0x1a06350870f,
  0x1a06350870b, 0x11306260a84, 0x1014d380a63, 0x10869380a63, 0x1014dc40a61, 0x1014dc40a53, 0x10869c40a53, 0x1014d380a51,
  0x11306260a50, 0x11a22344422, 0x11a06340c02, 0x11a22344523, 0x1a10b50872f, 0x6221c458e2b, 0x6221c443e0b, 0xa109a8c172d,
  0x1014dc40a53, 0x6221c458627, 0x6221c443607, 0x6221c443606, 0x1014dc40a52, 0xa10d28c1727, 0xa10d28c8727, 0x1a063508642,
  0x11a06340c21, 0x11a22344401, 0x11a22344503, 0x1a06350870f, 0x622c4458e2b, 0x622c4443e0b, 0xa10d28c170d, 0x10869c40a53,
  0x622c4458627, 0x622c4443607, 0x622c4443605, 0x10869c40a51, 0xa109a8c1707, 0xa109a8c8707, 0x1a10b508641, 0x13843460e2f,
  0x13843444e0f, 0x13843444e0b, 0x11306260a50, 0xe20610d22c, 0xe206029a0c, 0xe206029a08, 0xe206029b53, 0xe20610d353,
  0x9c06029b51, 0x11306260a84]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact p35
      · exact p30
      · exact p12)
    (by decide)

private theorem p86 : grundy (toBoard 8494575) = 0 :=
  node_sound 8494575 [8592749, 1087790, 74983, 4459815, 17647, 57575, 8424623, 8459367, 527855] [
  0x2308c688622, 0x23054688621, 0x6068c419627, 0xa2643460e2f, 0xe340b42162b, 0xe344342162b, 0x6068c40b623, 0x12221c681f0f,
  0x12221c681f0e, 0x1222c4681f2e, 0xe340b40c625, 0x162644419e27, 0xe22c4283726, 0xe221c283706, 0xa2643444e24, 0x23054688602,
  0x2308c688601, 0x6068c40b607, 0xa2643444e0f, 0xe340b40c60b, 0xe344340c60b, 0x6068c419603, 0x12221c688f0f, 0x12221c688f0d,
  0x1222c4688f2d, 0xe340b421605, 0x16264440be07, 0xe22c4298725, 0xe221c298705, 0xa2643460e04, 0x1a340c44360d, 0x1a344444360e,
  0x11305380a63, 0x11306260a88, 0x10869380a63, 0x1014d380a63, 0x10869c40a61, 0x10869c40a47, 0x1014dc40a47, 0x11305380a43,
  0x11306260a44, 0x2308c688622, 0x23054688602, 0xa141b508647, 0x1a340c44360d, 0xe221c29862e, 0xe221c28360e, 0xa141b508646,
  0x10869c40a47, 0x1e10d3881727, 0x1e10d3888727, 0xa109b88872c, 0x10869c40a46, 0x11305380b2e, 0x11305380b2d, 0x11321380b2f,
  0x23054688621, 0x2308c688601, 0xa14c3508647, 0x1a344444360e, 0xe22c429862d, 0xe22c428360d, 0xa14c3508645, 0x1014dc40a47,
  0x1e109b881707, 0x1e109b888707, 0xa10d388870c, 0x1014dc40a45, 0x11305380b0e, 0x11305380b0d, 0x11321380b0f, 0xa2643460e2f,
  0xa2643444e0f, 0x11306029b71, 0x11306260a88, 0x11306260b72, 0x11306260b71, 0x11a06260b73, 0x12221c681f0f, 0x12221c688f0f,
  0x223444642e04, 0x11306260a44, 0x11306029b43, 0x1130610d343, 0x11a06260b47]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p65
      · exact p24
      · exact p18
      · exact p33
      · exact p14
      · exact p17
      · exact p49
      · exact p37
      · exact p51)
    (by decide)

private theorem p87 : grundy (toBoard 17047039) = 0 :=
  node_sound 17047039 [8424175, 2230055, 1099950, 8916471, 4459815, 525358, 8920295, 8459367, 8914023, 16856439, 1535, 536055, 4269159, 74983, 8423] [
  0x182a4688643, 0x18314688643, 0x4a11c65062b, 0x18854688645, 0x4a81c65062d, 0x4a8c465062e, 0x9031c611e23, 0xe3213888641,
  0x11a10b881727, 0x11a063881707, 0x11a063881706, 0x11a223881707, 0x11a223881706, 0x11a303881726, 0x14468a62162f, 0x19c444688763,
  0x1d9114681727, 0x1d90a4681707, 0x1d90a4681706, 0x1d9424681707, 0x1d9424681706, 0x1d9504681726, 0x16068b42162f, 0x19c444688628,
  0x21c05461162b, 0x21c08c61162b, 0x21c05460a629, 0x21c40c61162d, 0x21c21460a629, 0x21c28460a62a, 0x16068b40c627, 0x2610d4688602,
  0x26109c688601, 0x9031c611e07, 0x26141c688601, 0x9085c611e07, 0x908cc611e07, 0x16068b40c61f, 0x19c444688618, 0x21c05460a61b,
  0x21c08c60a61b, 0x21c054611619, 0x21c40c60a61d, 0x21c214611619, 0x21c28461161a, 0x14468a62160f, 0x18314688725, 0x182a4688705,
  0x11306260b91, 0x18464688705, 0x1086a260b91, 0x1014e260b91, 0x2a068c4c8690, 0x2e221b888601, 0x2a068c4c8647, 0x182a4688643,
  0x2610d4688602, 0x31111c688727, 0x18314688725, 0x182a4688642, 0x11a06388160b, 0x11a06388160a, 0x18314688643, 0x26109c688601,
  0x3110e4688707, 0x182a4688705, 0x18314688641, 0x11a10b88160b, 0x11a10b881609, 0x18854688645, 0x26141c688601, 0x311624688707,
  0x18464688705, 0x18854688641, 0x11a80b88160d, 0x11a80b881609, 0xe3213888641, 0x19c444688618, 0x19c444688610, 0x2e221b888601,
  0x353223888f07, 0x39c44284361f, 0x39c442843617, 0x19c444688763, 0x2a068c4c8647, 0x11306260a43]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p53
      · exact p30
      · exact p26
      · exact p67
      · exact p33
      · exact p4
      · exact p54
      · exact p37
      · exact p12
      · exact p69
      · exact p41
      · exact p58
      · exact p32
      · exact p18
      · exact p6)
    (by decide)

private theorem p88 : grundy (toBoard 540671) = 0 :=
  node_sound 540671 [34767, 4347, 527855, 536055, 1535, 8191] [
  0x346465062f, 0x350c65062f, 0x5111c41963f, 0x388c65062f, 0x5181c41963f, 0x518c441963f, 0x468c642763, 0x468c65062f,
  0x5421c41963f, 0x542c441963f, 0x388c642743, 0x5464441963f, 0x350c642723, 0x3464642703, 0x1130632838b, 0xa10d4650633,
  0xe10d4642622, 0xe109c642621, 0xa10d4642630, 0xe141c642621, 0xa1614642630, 0xa1684642630, 0x12068c642670, 0xe221c642621,
  0xa3214642630, 0xa3284642630, 0x12308c642670, 0xa3444642630, 0x12340c642670, 0x123444642670, 0x1130632838a, 0x346464260f,
  0x350c64260f, 0x5111c40b61f, 0x388c64260f, 0x5181c40b61f, 0x518c440b61f, 0x468c650763, 0x468c64260f, 0x5421c40b61f,
  0x542c440b61f, 0x388c650743, 0x5464440b61f, 0x350c650723, 0x3464650703, 0x1130630538b, 0xa10d4642613, 0xe10d4650602,
  0xe109c650601, 0xa10d4650610, 0xe141c650601, 0xa1614650610, 0xa1684650610, 0x12068c650670, 0xe221c650601, 0xa3214650610,
  0xa3284650610, 0x12308c650670, 0xa3444650610, 0x12340c650670, 0x123444650670, 0x11306305389, 0x16221c688670, 0x1622c4688670,
  0xe206260b47, 0x162644688670, 0xe02a260b27, 0xe142260b07, 0xe142260b03, 0x163444688670, 0x842e260b27, 0x8c62260b07,
  0x8c62260b03, 0x5382260b07, 0x5382260b03, 0x1332260b23, 0x11306340b8b, 0x12068c642617, 0x346465062f, 0x346464260f,
  0xe142260a47, 0x16221c688670, 0x1034644c164e, 0x1034644c864e, 0xe142260a46, 0x350c65062f, 0x350c64260f, 0xe02a260a47,
  0x1622c4688670, 0x10350c4c164d, 0x10350c4c864d, 0xe02a260a45, 0x388c65062f, 0x388c64260f, 0xe206260a47, 0x162644688670,
  0x10388c4c164b, 0x10388c4c864b, 0xe206260a43, 0x468c65062f, 0x468c64260f, 0x9c06260a4b, 0x163444688670, 0x10468c4c1647,
  0x10468c4c8647, 0x9c06260a43, 0xa10d4650633, 0xa10d4642613, 0xa10d4642603, 0x12068c642617, 0x1130630523f, 0x1130632821f,
  0x1130632820f]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact p43
      · exact p7
      · exact p51
      · exact p58
      · exact p41
      · exact p71)
    (by decide)

private theorem p89 : grundy (toBoard 3248127) = 0 :=
  node_sound 3248127 [1150463, 34767, 1098959, 1535] [
  0x11a22344422, 0x11a06340c21, 0x11a22344423, 0x1a80b501641, 0x5a80b460e3e, 0x5a843460e3d, 0x916228c170e, 0x1c40b501641,
  0x5c40b460e3e, 0x5c443460e3d, 0x932228c170e, 0xd460b460e3d, 0x946422c4f27, 0x9460a2c4f07, 0x9460a2c4f06, 0x2340b501641,
  0x6340b460e3e, 0x63443460e3d, 0x9a2228c170e, 0xe260b460e3d, 0xa26422c4f27, 0xa260a2c4f07, 0xa260a2c4f06, 0xe340b460e3d,
  0xa34422c4f27, 0xa340a2c4f07, 0xa340a2c4f06, 0x11a05c0523f, 0x5a843444e26, 0x5a80b444e25, 0x11a05c2823c, 0x11a06340c02,
  0x11a22344401, 0x11a22344403, 0x1a80b508641, 0x5a80b444e1e, 0x5a843444e1d, 0x916228c870d, 0x1c40b508641, 0x5c40b444e1e,
  0x5c443444e1d, 0x932228c870d, 0xd460b444e1d, 0x946422e0f27, 0x9460a2e0f07, 0x9460a2e0f05, 0x2340b508641, 0x6340b444e1e,
  0x63443444e1d, 0x9a2228c870d, 0xe260b444e1d, 0xa26422e0f27, 0xa260a2e0f07, 0xa260a2e0f05, 0xe340b444e1d, 0xa34422e0f27,
  0xa340a2e0f07, 0xa340a2e0f05, 0x11a05c2821f, 0x5a843460e06, 0x5a80b460e05, 0x11a05c0521c, 0x1a80b501604, 0x1a843501604,
  0xe205c40b43, 0x1a80b881604, 0x1a843881604, 0xe205380b43, 0x1a80c681604, 0x1a844681604, 0xe206260b43, 0x11a22344422,
  0x11a06340c02, 0x11a22344523, 0x1a80b501604, 0x9460a2e0e2f, 0x9460a2c4e0f, 0x9460a2c4e0e, 0x1a80b881604, 0x9460a660e2f,
  0x9460a644e0f, 0x9460a644e0e, 0xda3028c173d, 0x916228c8627, 0x916228c1607, 0x916228c1606, 0x1a80c681604, 0x9460b460e2f,
  0x9460b444e0f, 0x9460b444e0e, 0xda3044c173d, 0x916244c8627, 0x916244c1607, 0x916244c1606, 0xda30468173d, 0x91624688627,
  0x91624681607, 0x91624681606, 0xe02a340b3f, 0x5a223508726, 0x5a223501725, 0xe142340b3c, 0x11a06340c21, 0x11a22344401,
  0x11a22344503, 0x1a843501604, 0x946422e0e2f, 0x946422c4e0f, 0x946422c4e0d, 0x1a843881604, 0x94642660e2f, 0x94642644e0f,
  0x94642644e0d, 0xda2228c171d, 0x917028c8627, 0x917028c1607, 0x917028c1605, 0x1a844681604, 0x94643460e2f, 0x94643444e0f,
  0x94643444e0d, 0xda2244c171d, 0x917044c8627, 0x917044c1607, 0x917044c1605, 0xda22468171d, 0x91704688627, 0x91704681607,
  0x91704681605, 0xe142340b1f, 0x5a303508706, 0x5a303501705, 0xe02a340b1c, 0x1a80b501641, 0x1a80b508641, 0xe205c40a43,
  0x1c40b501641, 0x1c40b508641, 0x9c05c40a43, 0x2340b501641, 0x2340b508641, 0x11305c40a43]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact p83
      · exact p43
      · exact p45
      · exact p41)
    (by decide)

private theorem p90 : grundy (toBoard 8625663) = 0 :=
  node_sound 8625663 [143087, 4314479, 9178343, 8952303, 9055463, 17173607, 8494575, 8789227, 8652007, 794095, 17647, 8423, 105983, 74983, 2657775, 8920295, 1087983] [
  0x2221b501647, 0x222c3501647, 0x6205c2c2641, 0x22643501647, 0x6221c2c2641, 0x622c42c2642, 0xa3214213629, 0xe3214443f03,
  0xe3214443e21, 0xe3284443e22, 0x123444213624, 0xe3444443e24, 0x123284213622, 0x123214213621, 0x16308b214e23, 0x1a32144c8641,
  0x1e3214458626, 0x1e3284458625, 0x1e3444443624, 0x1e3444458623, 0x1e3284443622, 0x1e3214443621, 0x22308c21362b, 0x263214458e21,
  0x2a20cc443f2f, 0x2a205c443f0f, 0x22308c21a627, 0x2a221c443f0f, 0x22340c21a627, 0x22344421a627, 0x2e344222362f, 0x12321421360e,
  0x12328421360d, 0x16308b214e0f, 0x12344421360b, 0x16340b214e0f, 0x163443214e0f, 0x22308c21a61b, 0x263214443e11, 0xa3214213607,
  0xa3284213607, 0x22308c213617, 0xa3444213607, 0x22340c213617, 0x223444213617, 0x2e344222361f, 0x6205c2c2603, 0x620cc2c2603,
  0x22643501745, 0x6260c2c2605, 0x222c3501725, 0x2221b501705, 0x2221b501601, 0x6205c642603, 0x620cc642603, 0x22643881749,
  0x6260c642605, 0x222c3881729, 0x2221b881709, 0x2221b881601, 0x3232144c8641, 0x2221b501647, 0x12321421360e, 0xe3214443e08,
  0x6205c2c2603, 0x2221b501646, 0x36221b284e1f, 0x1952029b73, 0x6205c642603, 0x2221b881666, 0x36221b444e1f, 0x195210d373,
  0x3a3214681e08, 0x1952260b73, 0x2a205c443e1b, 0xe142260b71, 0x222c3501647, 0x12328421360d, 0xe3284443e08, 0x620cc2c2603,
  0x222c3501645, 0x3622c3284e1f, 0x588a029b73, 0x620cc642603, 0x222c3881665, 0x3622c3444e1f, 0x588a10d373, 0x3a3284681e08,
  0x588a260b73, 0x2a20cc443e1b, 0xe02a260b71, 0x22643501647, 0x12344421360b, 0xe3444443e08, 0x6260c2c2605, 0x22643501643,
  0x362643284e1f, 0x9c06029b73, 0x6260c642605, 0x22643881663, 0x362643444e1f, 0x9c0610d373, 0x3a3444681e08, 0x9c06260b73,
  0x2a260c443e1d, 0xe206260b71, 0xe3214443f03, 0x263214443e11, 0x3e3444443607, 0x3232144c8641, 0xe142260b0f, 0x423214458f03,
  0x1952029b07, 0x1a32144c8641]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p56
      · exact p74
      · exact p55
      · exact p80
      · exact p68
      · exact p50
      · exact p86
      · exact p66
      · exact p38
      · exact p72
      · exact p14
      · exact p6
      · exact p82
      · exact p18
      · exact p73
      · exact p54
      · exact p59)
    (by decide)

private theorem p91 : grundy (toBoard 10025463) = 0 :=
  node_sound 10025463 [8789227, 5583223, 134331, 4984311, 8424175, 2657710, 9055463, 170863, 8916471, 4244591, 143087, 25759143, 5000431, 8592749] [
  0x1421c681776, 0x888c88d424, 0x5111b40c622, 0x508c871422, 0x5181b40c624, 0xd084c61572, 0x918c230365e, 0xda224642711,
  0xda224642681, 0x1184632142c, 0x1182a380a718, 0x1182a30542a, 0x11846380a718, 0x1184632142e, 0x918c22c464e, 0x2221b88878d,
  0x508c871404, 0x4a11a621602, 0x888c88d402, 0x4a81a621604, 0xa02d885589, 0x8a8c151865e, 0xd322385070a, 0xd3223850661,
  0x1182a305414, 0x1032a4611718, 0x11846321412, 0x103464611718, 0x11846321416, 0x8a8c14e0656, 0x58314443603, 0x58854443605,
  0x1486a388870b, 0x193224650713, 0x1d42c4688689, 0x1d4644688689, 0x918c22c4617, 0x19a22384270b, 0x1e22c3881671, 0x1e2643881671,
  0x8a8c14e062f, 0x223214688718, 0x2614c1503616, 0x261681503616, 0xe141c40b1b, 0xd3223850629, 0x29a22380a719, 0x1e02d3842612,
  0xda224642611, 0x29322461171a, 0x1c42d465062a, 0x1421c681776, 0x2221b88878d, 0x2cb0a468864a, 0xd3223850629, 0x313223811628,
  0x293224611689, 0x1486a3888646, 0xda224642611, 0x29a22380a671, 0x31a22460a610, 0x1416a4681646, 0x1182a380a613, 0x1182a380a612,
  0x1032a461162a, 0xe141c40a5e, 0x888c88d424, 0x508c871404, 0x5111b40c601, 0x58314443603, 0x58314443601, 0x43312858621,
  0x359113850661, 0x508c871422, 0x888c88d402, 0x5181b40c601, 0x58854443605, 0x58854443601, 0x43852858621, 0x359813850661,
  0x313223811709, 0x193224650713, 0x14c68340c607, 0x29322461171a, 0xd084c61406, 0x29c213888671, 0x1421c681601, 0xda224642711,
  0x19a22384270b, 0x161682621627, 0x29a22380a719, 0xa02d885426, 0x2a3214681689, 0x2221b888621]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p66
      · exact p78
      · exact p19
      · exact p76
      · exact p53
      · exact p52
      · exact p68
      · exact p57
      · exact p67
      · exact p48
      · exact p56
      · exact p70
      · exact p77
      · exact p65)
    (by decide)

private theorem p92 : grundy (toBoard 17022447) = 0 :=
  node_sound 17022447 [527855, 8920295] [
  0x1014e029a90, 0x1086a029a90, 0x210d3842667, 0x11306029a90, 0x21613842667, 0x21683842667, 0x5c444443766, 0x1a224642f0f,
  0x23213842667, 0x23283842667, 0x23443444749, 0x23443842667, 0x23283444729, 0x23213444709, 0x23213444661, 0x1014e10d290,
  0x1086a10d290, 0x210d3850667, 0x1130610d290, 0x21613850667, 0x21683850667, 0x5c444458765, 0x1a224650f0f, 0x23213850667,
  0x23283850667, 0x2344346074a, 0x23443850667, 0x2328346072a, 0x2321346070a, 0x23213460661, 0x1014e260a90, 0x1086a260a90,
  0x210d3888667, 0x11306260a90, 0x21613888667, 0x21683888667, 0x5c4444c8763, 0x1a224688f0f, 0x23213888667, 0x23283888667,
  0x2344350874c, 0x23443888667, 0x2328350872c, 0x2321350870c, 0x23213508661, 0x2321344460f, 0x2328344460f, 0x5a844688747,
  0x2344344460f, 0x5a304688727, 0x5a224688707, 0x210d3842603, 0x1014e029a01, 0x1014e029a90, 0x1014e10d290, 0x1c21421af67,
  0x1014e260a90, 0x1c2142c2f67, 0x1c2142d0f67, 0x5a224688666, 0x2321344460f, 0x2321344460e, 0x2321346062e, 0x1a224688e49,
  0x2321350864e, 0x1a224650e29, 0x1a224642e09, 0x1a224642e08, 0x1086a029a90, 0x1086a10d290, 0x1c28421af67, 0x1086a260a90,
  0x1c2842c2f67, 0x1c2842d0f67, 0x5a304688665, 0x2328344460f, 0x2328344460d, 0x2328346062d, 0x1a304688e4a, 0x2328350864d,
  0x1a304650e2a, 0x1a304642e0a, 0x1a304642e08, 0x11306029a90, 0x1130610d290, 0x1c44421af67, 0x11306260a90, 0x1c4442c2f67,
  0x1c4442d0f67, 0x5a844688663, 0x2344344460f, 0x2344344460b, 0x2344346062b, 0x1a844688e4c, 0x2344350864b, 0x1a844650e2c,
  0x1a844642e0c, 0x1a844642e08, 0x1a224642f0f, 0x1a224650f0f, 0x5c4444c8647, 0x1a224688f0f, 0x5c444458627, 0x5c444443607,
  0x1c21421af03, 0x1014e029a01]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact p51
      · exact p54)
    (by decide)

private theorem p93 : grundy (toBoard 131071) = 0 :=
  node_sound 131071 [794095, 105983, 8191, 1535, 540671] [
  0x1111c642727, 0x110e4642707, 0x428e029b47, 0x5384461162c, 0x9181c642663, 0x918c4642663, 0x428e029b46, 0x5464461162c,
  0x9421c642663, 0x942c4642663, 0x588a029b66, 0x11306029b87, 0x1332029b2f, 0x5382029b0f, 0x5382029b0e, 0x62644611634,
  0xa221c642663, 0xa22c4642663, 0x1086a029b86, 0x9c06029b67, 0x842e029b2f, 0x8c62029b0f, 0x8c62029b0e, 0xe206029b47,
  0xe02a029b2f, 0xe142029b0f, 0xe142029b0e, 0xe206029b46, 0xda30440b72b, 0xda22440b70b, 0xda22440b70a, 0x1111c650727,
  0x110e4650707, 0x428e10d347, 0x5384460a60c, 0x9181c650663, 0x918c4650663, 0x428e10d345, 0x5464460a60c, 0x9421c650663,
  0x942c4650663, 0x588a10d365, 0x1130610d387, 0x133210d32f, 0x538210d30f, 0x538210d30d, 0x6264460a614, 0xa221c650663,
  0xa22c4650663, 0x1086a10d385, 0x9c0610d367, 0x842e10d32f, 0x8c6210d30f, 0x8c6210d30d, 0xe20610d347, 0xe02a10d32f,
  0xe14210d30f, 0xe14210d30d, 0xe20610d345, 0xda30441972b, 0xda22441970b, 0xda224419709, 0x1111c688727, 0x110e4688707,
  0x428e260b47, 0x5384464260c, 0x9181c688663, 0x918c4688663, 0x428e260b43, 0x5464464260c, 0x9421c688663, 0x942c4688663,
  0x588a260b63, 0x11306260b87, 0x1332260b2f, 0x5382260b0f, 0x5382260b0b, 0x62644642614, 0xa221c688663, 0xa22c4688663,
  0x1086a260b83, 0x9c06260b67, 0x842e260b2f, 0x8c62260b0f, 0x8c62260b0b, 0xe206260b47, 0xe02a260b2f, 0xe142260b0f,
  0xe142260b0b, 0xe206260b43, 0xda3044c172d, 0xda2244c170d, 0xda2244c1709, 0x11a304642602, 0x11a224642601, 0x9111c642603,
  0x1111c642727, 0x1111c650727, 0x110e4688643, 0x1111c688727, 0x110e4650623, 0x110e4642603, 0x110e4642602, 0x11a304642602,
  0xda22441963f, 0xda22440b61f, 0x5382260a4f, 0xda22444361f, 0x538210d22f, 0x5382029a0f, 0x5382029a0e, 0x110e4642707,
  0x110e4650707, 0x1111c688643, 0x110e4688707, 0x1111c650623, 0x1111c642603, 0x1111c642601, 0x11a224642601, 0xda30441963f,
  0xda30440b61f, 0x1332260a4f, 0xda30444361f, 0x133210d22f, 0x1332029a0f, 0x1332029a0d, 0x5384461162c, 0x5384460a60c,
  0x428e260a47, 0x5384464260c, 0x428e10d227, 0x428e029a07, 0x428e029a03, 0x5464461162c, 0x5464460a60c, 0x588a260a4b,
  0x5464464260c, 0x588a10d22b, 0x588a029a0b, 0x588a029a03, 0x62644611634, 0x6264460a614, 0x1086a260a53, 0x62644642614,
  0x1086a10d233, 0x1086a029a13, 0x1086a029a03]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact p72
      · exact p82
      · exact p71
      · exact p41
      · exact p88)
    (by decide)

private theorem p94 : grundy (toBoard 769535) = 0 :=
  node_sound 769535 [8789227, 794095, 536055, 8494575, 170863, 105983, 3575, 527855, 1095919, 143087] [
  0x1014e029b89, 0x1086a029b89, 0x1888c443f4e, 0x11306029b89, 0x1850c443f2e, 0x18464443f0e, 0x63444443670, 0xe142260b0f,
  0xe142260b0e, 0xe02a260b2e, 0xa3444053743, 0xe206260b4e, 0xa3284053723, 0xa3214053703, 0xa3214053621, 0xe221c642f09,
  0x1014e029a70, 0x1086a029a70, 0x1086a029a74, 0x11306029a70, 0x11306029a72, 0x11306029a71, 0x11306029a73, 0xe3214642e61,
  0x1014e029a71, 0x1086a029a72, 0x1014e029a75, 0x11306029a74, 0x1014e029a73, 0x1086a029a73, 0x11306328277, 0x1014e10d389,
  0x1086a10d389, 0x12205c21a615, 0x1130610d389, 0x12221c21a613, 0x1222c421a613, 0x9c21421a609, 0x15c2142d0649, 0x15c214298648,
  0x15c284298648, 0x93844099745, 0x15c444298648, 0x93304099725, 0x93224099705, 0x19c21421a619, 0x1014e260b89, 0x1086a260b89,
  0x12205c2c2615, 0x11306260b89, 0x12221c2c2613, 0x1222c42c2613, 0x9c2142c2609, 0x15c214298629, 0x19c21428361f, 0x19c28428361f,
  0x938440d1743, 0x19c44428361f, 0x933040d1723, 0x932240d1703, 0x19c2142c2619, 0xe221c642e11, 0xe22c4642e12, 0x62644642614,
  0xe2644642e14, 0x622c4642612, 0x6221c642611, 0x1e10d4642613, 0x1014e029a11, 0x11306029a16, 0x11306029a15, 0x11306029a17,
  0x1086a029a13, 0x1086a029a17, 0x1014e029a17, 0x1130632821f, 0x1014e029b89, 0x1014e10d389, 0xa321405360e, 0x1014e260b89,
  0xa321408b60e, 0x1952029b67, 0x22205c08be12, 0xe221c642e11, 0x1952260b67, 0xe221c650e10, 0x25a224458626, 0xe221c688e10,
  0x25a2244c8646, 0xe142260a09, 0xe142260a08, 0x1086a029b89, 0x1086a10d389, 0xa328405360d, 0x1086a260b89, 0xa328408b60d,
  0x588a029b67, 0x2220cc08be11, 0xe22c4642e12, 0x588a260b67, 0xe22c4650e10, 0x25a304458625, 0xe22c4688e10, 0x25a3044c8645,
  0xe02a260a0a, 0xe02a260a08, 0x11306029b89, 0x1130610d389, 0xa344405360b, 0x11306260b89, 0xa344408b60b, 0x9c06029b67,
  0x22260c08be11, 0xe2644642e14, 0x9c06260b67, 0xe2644650e10, 0x25a844458623, 0xe2644688e10, 0x25a8444c8643, 0xe206260a0c,
  0xe206260a08, 0xe142260b0f, 0x15c2142d0649, 0xdc2142d0e41, 0x15c214298629, 0xdc214298e21, 0x15c214298621, 0x1952029b06,
  0xe221c642f09, 0x1014e029a11, 0x1014e029a01]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p66
      · exact p72
      · exact p58
      · exact p86
      · exact p57
      · exact p82
      · exact p42
      · exact p51
      · exact p61
      · exact p56)
    (by decide)

private theorem p95 : grundy (toBoard 3273727) = 0 :=
  node_sound 3273727 [6595823, 1095919, 2166717, 1087790, 1454195, 1087983, 794095, 17047039] [
  0x1181b501747, 0x118c3501747, 0x1194232843c, 0x5162468171b, 0x5162468171a, 0x5170468173a, 0x1194232843d, 0x5322468171b,
  0x5322468171a, 0x5330468173a, 0x1116216843d, 0x94644650e3c, 0xcc612223e3f, 0xcc682223e3f, 0x1018d340c627, 0x5a22468171b,
  0x5a22468171a, 0x5a30468173a, 0xd180c6843d, 0xa2644650e3c, 0xe1612223e3f, 0xe1682223e3f, 0x1088d340c627, 0xa3444650e3c,
  0xe3212223e3f, 0xe3282223e3f, 0x10c0d340c62b, 0x1190a308c23, 0x1190a308c27, 0x1182a305427, 0xcc61221ce2d, 0x1181b508747,
  0x118c3508747, 0x1190a308c1c, 0x5162468871b, 0x51624688719, 0x51704688739, 0x1190a308c1d, 0x5322468871b, 0x53224688719,
  0x53304688739, 0x1110e068c1d, 0x94644642e1c, 0xcc61221ce1f, 0xcc68221ce1f, 0x1018d3421607, 0x5a22468871b, 0x5a224688719,
  0x5a304688739, 0xd110468c1d, 0xa2644642e1c, 0xe161221ce1f, 0xe168221ce1f, 0x1088d3421607, 0xa3444642e1c, 0xe321221ce1f,
  0xe328221ce1f, 0x10c0d342160b, 0x11942328403, 0x11942328407, 0x11846321407, 0xcc612223e0d, 0x15162468871b, 0x15322468871b,
  0x11305c40b87, 0x15a22468871b, 0x9c05c40b67, 0xe205c40b47, 0xe205c40b43, 0x19111b88872b, 0x1910e388870b, 0x428d380b47,
  0x19111c688733, 0x1910e4688713, 0x428e260b47, 0x1181b501747, 0x1181b508747, 0x1910e3888663, 0x19111b88872b, 0x1d10e4681682,
  0x1d10e4688682, 0x1910e3888662, 0x19111c688733, 0x1d10e3881662, 0x1d10e3888662, 0x1910e4688682, 0x15181c688747, 0x51624688625,
  0x51624681605, 0x51624681604, 0x118c3501747, 0x118c3508747, 0x19111b888663, 0x1910e388870b, 0x1d111c681681, 0x1d111c688681,
  0x19111b888661, 0x1910e4688713, 0x1d111b881661, 0x1d111b888661, 0x19111c688681, 0x1518c4688747, 0x51704688626, 0x51704681606,
  0x51704681604, 0x5162468171b, 0x5162468871b, 0xe205c40a5c, 0x15162468871b, 0x1181b508625, 0x1181b501605, 0xe205c40a58,
  0x5322468171b, 0x5322468871b, 0x9c05c40a5c, 0x15322468871b, 0x1421b508629, 0x1421b501609, 0x9c05c40a54, 0x5a22468171b,
  0x5a22468871b, 0x11305c40a5c, 0x15a22468871b, 0x2221b508631, 0x2221b501611, 0x11305c40a4c]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p79
      · exact p61
      · exact p64
      · exact p24
      · exact p47
      · exact p59
      · exact p72
      · exact p87)
    (by decide)

private theorem p96 : grundy (toBoard 3387391) = 0 :=
  node_sound 3387391 [105983, 4796079, 16928239, 1152319, 8423655, 170863, 1160831, 74983, 3248127] [
  0x11a22344422, 0x11a06340c21, 0x11a22344423, 0x1a843881667, 0x61613222e33, 0x61683222e33, 0xa2643444e34, 0x1c44350164b,
  0x63213062e33, 0x63283062e33, 0xa3443284e38, 0xda22468171d, 0xda22468171c, 0xda30468173c, 0x123442223e3f, 0x2344350164b,
  0x16340b222e3e, 0x163443222e3d, 0x61613214e25, 0xa2643460e27, 0x1a260c2c2e41, 0x1a26442c2e42, 0x1e2642223e3f, 0xa34432a0e2b,
  0x1a340c642e61, 0x1a3444642e62, 0x1e3442063e3f, 0x1130426623f, 0x163443214e32, 0x16340b214e31, 0x11304a7023c, 0x11a06340c02,
  0x11a22344401, 0x11a22344403, 0x1a843888667, 0x61613214e13, 0x61683214e13, 0xa2643460e14, 0x1c44350864b, 0x63213054e13,
  0x63283054e13, 0xa34432a0e18, 0xda22468871e, 0xda22468871c, 0xda30468873c, 0x12344221ce1f, 0x2344350864b, 0x16340b214e1e,
  0x163443214e1d, 0x61613222e05, 0xa2643444e07, 0x1a260c2d0e41, 0x1a26442d0e42, 0x1e264221ce1f, 0xa3443284e0b, 0x1a340c650e61,
  0x1a3444650e62, 0x1e344205ce1f, 0x11304a7021f, 0x163443222e12, 0x16340b222e11, 0x1130426621c, 0x1a260c2c2e15, 0x1a26442c2e16,
  0x1c443501765, 0x223444688664, 0x19a80b302605, 0x19a843302606, 0xe205c40b4b, 0x1a340c642e19, 0x1a3444642e1a, 0x1a843881749,
  0x223444688648, 0x19c40b842609, 0x19c44384260a, 0x9c05380b67, 0x1a80c688f4b, 0x1a844688f4b, 0x11306260b83, 0x11a22344422,
  0x11a06340c02, 0x11a22344523, 0x1a260c2c2e15, 0x591142c2733, 0x591142d0733, 0x9a2244c8734, 0x1a340c642e19, 0x58314642733,
  0x58314650733, 0x99424688738, 0xe340b44461d, 0xe340b44461c, 0xe340b46063c, 0x11111c68873f, 0x1a80c688f4b, 0x15911468173e,
  0x15911468873d, 0x590a42c2725, 0x9a3044c8727, 0x1a16144c1604, 0x1a16144c8624, 0x1d111c4c873f, 0x9950468872b, 0x1a3214681608,
  0x1a3214688628, 0x1d031c68873f, 0x1332260b3f, 0xda22468160c, 0xda22468862c, 0x5382260b3c, 0x11a06340c21, 0x11a22344401,
  0x11a22344503, 0x1a26442c2e16, 0x590a42c2713, 0x590a42d0713, 0x9a3044c8714, 0x1a3444642e1a, 0x582a4642713, 0x582a4650713,
  0x99504688718, 0xe344344461e, 0xe344344461c, 0xe344346063c, 0x1110e468871f, 0x1a844688f4b, 0x1590a468171e, 0x1590a468871d,
  0x591142c2705, 0x9a2244c8707, 0x1a16844c1604, 0x1a16844c8624, 0x1d10e44c871f, 0x9942468870b, 0x1a3284681608, 0x1a3284688628,
  0x1d02e468871f, 0x5382260b1f, 0xda30468160c, 0xda30468862c, 0x1332260b1c, 0x1a843881667, 0x1a843888667, 0x1a80b888e65,
  0x223444688648, 0x1a843881663, 0x1a843888663, 0xe205c40a4b, 0x1c44350164b, 0x1c44350864b, 0x1c40b508e49, 0x223444688664,
  0x1c443501643, 0x1c443508643, 0x9c05380a67, 0x2344350164b, 0x2344350864b, 0x11306260a83]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p82
      · exact p75
      · exact p81
      · exact p63
      · exact p35
      · exact p57
      · exact p84
      · exact p18
      · exact p89)
    (by decide)

private theorem p97 : grundy (toBoard 7598079) = 0 :=
  node_sound 7598079 [3273727, 6595823, 8625663, 10025463, 4312559, 1160831, 1095919, 3387391, 1150463, 540671] [
  0x11a22344422, 0x11a06340c21, 0x11a22344423, 0x23444650e38, 0x5a80a223e3f, 0x5a842223e3f, 0x5162344471e, 0x9c44350164b,
  0xe3442223e32, 0xe340a223e31, 0x11384264474b, 0x14b423444f1d, 0x14b423444f1c, 0x14b503444f3c, 0x11384264474a, 0xa3443501653,
  0xdc442223e2a, 0xdc40a223e29, 0x11a84264474b, 0x159423444f1d, 0x159423444f1c, 0x159503444f3c, 0x11a84264474a, 0x23444642e24,
  0x1a340a223e3f, 0x1a3442223e3f, 0xe205c2835b, 0x15a22168470d, 0x5a3022c4f27, 0x5a2222c4f07, 0xe205c2835a, 0x11a06340c02,
  0x11a22344401, 0x11a22344403, 0x23444642e18, 0x5a80a21ce1f, 0x5a84221ce1f, 0x5162346071d, 0x9c44350864b, 0xdc40a223e12,
  0xdc442223e11, 0x11384266074b, 0x14b423460f1e, 0x14b423460f1c, 0x14b503460f3c, 0x113842660749, 0xa3443508653, 0xe340a223e0a,
  0xe3442223e09, 0x11a84266074b, 0x159423460f1e, 0x159423460f1c, 0x159503460f3c, 0x11a842660749, 0x23444650e04, 0x1a340a21ce1f,
  0x1a344221ce1f, 0xe205c0535b, 0x15a2216a070e, 0x5a3022e0f27, 0x5a2222e0f07, 0xe205c05359, 0x23284688738, 0x23214688718,
  0x9c443501765, 0x1dc443888664, 0x11330270872f, 0x11322270870f, 0x11322270870b, 0x1e3443888664, 0x11a30270872f, 0x11a22270870f,
  0x11a22270870b, 0x21a22350171d, 0xe029c40b3f, 0xe141c40b1f, 0xe141c40b1b, 0x9a80b888f4b, 0x9a843888f4b, 0x25a844688687,
  0x1dc443888648, 0x9a80b888f43, 0x9a843888f43, 0x9c05380b67, 0x9a80c688f53, 0x9a844688f53, 0x25a843888667, 0x1dc444688648,
  0x9a80c688f43, 0x9a844688f43, 0x9c06260b67, 0x11a22344422, 0x11a06340c02, 0x11a22344523, 0x23284688738, 0x5a2222e0e3f,
  0x5a2222c4e1f, 0x5a2222c4e1e, 0x9a80b888f4b, 0xd111c688732, 0xd10e3888731, 0x11322270864b, 0x15a22168461d, 0x15a22168461c,
  0x15a2216a063c, 0x11322270864a, 0x9a80c688f53, 0xd111b88872a, 0xd10e4688729, 0x11322350864b, 0x15a22328461d, 0x15a22328461c,
  0x15a2232a063c, 0x11322350864a, 0x23214688642, 0x19111c68173f, 0x19111c68873f, 0xe141c40a5b, 0x14b423444e0d, 0x51623460627,
  0x51623444607, 0xe141c40a5a, 0x11a06340c21, 0x11a22344401, 0x11a22344503, 0x23214688718, 0x5a3022e0e3f, 0x5a3022c4e1f,
  0x5a3022c4e1d, 0x9a843888f4b, 0xd10e4688712, 0xd111b888711, 0x11330270864b, 0x15a30168461e, 0x15a30168461c, 0x15a3016a063c,
  0x113302708649, 0x9a844688f53, 0xd10e388870a, 0xd111c688709, 0x11330350864b, 0x15a30328461e, 0x15a30328461c, 0x15a3032a063c,
  0x113303508649, 0x23284688641, 0x1910e468171f, 0x1910e468871f, 0xe029c40a5b, 0x14b503444e0e, 0x51703460627, 0x51703444607,
  0xe029c40a59, 0x23444650e38, 0x23444642e18, 0x9a80b888e65, 0x1dc443888648, 0x11384266062f, 0x11384264460f, 0x11384264460b,
  0x1dc444688648, 0x11384346062f, 0x11384344460f, 0x11384344460b, 0x21a80b44461d, 0xe205c0523f, 0xe205c2821f, 0xe205c2821b,
  0x9c44350164b, 0x9c44350864b, 0x263443508f87, 0x1dc443888664, 0x9c443501643, 0x9c443508643, 0x9c05380a67, 0xa3443501653,
  0xa3443508653, 0x25c443508f67, 0x1e3443888664, 0xa3443501643, 0xa3443508643, 0x11305380a67]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p95
      · exact p79
      · exact p90
      · exact p91
      · exact p85
      · exact p84
      · exact p61
      · exact p96
      · exact p83
      · exact p88)
    (by decide)

private theorem p98 : grundy (toBoard 7864319) = 0 :=
  node_sound 7864319 [7598079, 769535, 8625663, 3387391, 8494575, 131071, 17022447] [
  0x23214642668, 0x23284642668, 0x6308b444f87, 0x23444642668, 0x6340b444f87, 0x63443444f87, 0x9c44340c76b, 0xda224642719,
  0xdc213842669, 0xdc28384266a, 0x11a84344475f, 0xdc44384266c, 0x11a30344473f, 0x11a22344471f, 0x11a22344471e, 0x15c444642f6f,
  0xe3213842669, 0xe328384266a, 0x6308b444f86, 0xe344384266c, 0x6340b444f86, 0x63443444f86, 0xa3443214638, 0xa3443222637,
  0xe3213444661, 0xe3283444662, 0x11a843444f4f, 0xe3443444664, 0x11a303444f2f, 0x11a223444f0f, 0x11a223444f0e, 0x23214650668,
  0x23284650668, 0x6308b460f87, 0x23444650668, 0x6340b460f87, 0x63443460f87, 0x9c44342176b, 0xda22465071a, 0xdc213850669,
  0xdc28385066a, 0x11a84346075f, 0xdc44385066c, 0x11a30346073f, 0x11a22346071f, 0x11a22346071d, 0x15c444650f6f, 0xe3213850669,
  0xe328385066a, 0x6308b460f85, 0xe344385066c, 0x6340b460f85, 0x63443460f85, 0xa3443222618, 0xa3443214617, 0xe3213460661,
  0xe3283460662, 0x11a843460f4f, 0xe3443460664, 0x11a303460f2f, 0x11a223460f0f, 0x11a223460f0d, 0x23214688668, 0x23284688668,
  0x6308b508f87, 0x23444688668, 0x6340b508f87, 0x63443508f87, 0x9c44350176d, 0xda22468871c, 0xdc213888669, 0xdc28388866a,
  0x11a84350875f, 0xdc44388866c, 0x11a30350873f, 0x11a22350871f, 0x11a22350871b, 0x15c444688f6f, 0xe3213888669, 0xe328388866a,
  0x6308b508f83, 0xe344388866c, 0x6340b508f83, 0x63443508f83, 0xa3443302618, 0xa3443284617, 0xe3213508661, 0xe3283508662,
  0x11a843508f4f, 0xe3443508664, 0x11a303508f2f, 0x11a223508f0f, 0x11a223508f0b, 0xe3213444619, 0xe328344461a, 0x1610d4688687,
  0xe344344461c, 0x161614688687, 0x161684688687, 0x19c443888767, 0x23214642601, 0x9a10b888f2f, 0x9a063888f0f, 0x9a063888f07,
  0x9a223888f0f, 0x9a223888f07, 0x9a303888f27, 0x163213888681, 0x16321388866f, 0x16328388866f, 0x19a84468874f, 0x16344388866f,
  0x19a30468872f, 0x19a22468870f, 0x11306260b87, 0x23214642668, 0x23214650668, 0x5a224611687, 0x23214688668, 0x5a224681687,
  0x5a224688687, 0x9a063888e6b, 0xe3213444619, 0xe3213444618, 0xe3213460638, 0x11a223508e5f, 0xe3213508658, 0x11a223460e3f,
  0x11a223444e1f, 0x11a223444e1e, 0x16321388866f, 0xdc214642769, 0xdc21465076a, 0x5a224611686, 0xdc21468876c, 0x5a224681686,
  0x5a224688686, 0x990a4688f38, 0x99114688f37, 0xda224642608, 0xda224650628, 0x11a22350864f, 0xda224688648, 0x11a22346062f,
  0x11a22344460f, 0x11a22344460e, 0x23284642668, 0x23284650668, 0x5a304611687, 0x23284688668, 0x5a304681687, 0x5a304688687,
  0x9a10b888e6b, 0xe328344461a, 0xe3283444618, 0xe3283460638, 0x11a303508e5f, 0xe3283508658, 0x11a303460e3f, 0x11a303444e1f,
  0x11a303444e1d, 0x16328388866f, 0xdc284642769, 0xdc28465076a, 0x5a304611685, 0xdc28468876c, 0x5a304681685, 0x5a304688685,
  0x99114688f18, 0x990a4688f17, 0xda304642608, 0xda304650628, 0x11a30350864f, 0xda304688648, 0x11a30346062f, 0x11a30344460f,
  0x11a30344460d, 0x23444642668, 0x23444650668, 0x5a844611687, 0x23444688668, 0x5a844681687, 0x5a844688687, 0x9a80b888e6d,
  0xe344344461c, 0xe3443444618, 0xe3443460638, 0x11a843508e5f, 0xe3443508658, 0x11a843460e3f, 0x11a843444e1f, 0x11a843444e1b,
  0x16344388866f, 0xdc444642769, 0xdc44465076a, 0x5a844611683, 0xdc44468876c, 0x5a844681683, 0x5a844688683, 0x99814688f18,
  0x99424688f17, 0xda844642608, 0xda844650628, 0x11a84350864f, 0xda844688648, 0x11a84346062f, 0x11a84344460f, 0x11a84344460b,
  0xda224642719, 0xda22465071a, 0x5c444611687, 0xda22468871c, 0x5c444681687, 0x5c444688687, 0x19c443888667, 0x23214642601,
  0x9c44342162f, 0x9c44340c60f, 0x9c44340c607, 0x9c44344460f, 0x9c443444607, 0x9c443460627, 0x15c444642e10, 0x15c444642f6f,
  0x15c444650f6f, 0x1a344350864f, 0x15c444688f6f, 0x1a344346062f, 0x1a344344460f, 0x11306260a87]
    (by
      rintro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact p97
      · exact p94
      · exact p90
      · exact p96
      · exact p86
      · exact p93
      · exact p92)
    (by decide)

private theorem root_reply (k : Nat) (hk : k ≤ 5) (risCol : Bool) (rline rsub f g : Nat) (tr : Bool) (tgt : Nat)
    (htgt : grundy (toBoard tgt) = 0)
    (hchk : let m := FULL ^^^ (((1 <<< k) - 1) <<< 20)
            let lmask := if risCol then colMask m rline else rowMask m rline
            let nxt := m ^^^ decodeLine risCol rline rsub
            (rline < 5) && (0 < rsub) && (rsub < 32) && ((rsub &&& lmask) == rsub) &&
            isPerm5 f && isPerm5 g && ((if tr then applyT nxt f g else applyRC nxt f g) == tgt) = true) :
    grundy ((Icc 1 5 ×ˢ Icc 1 5) \ ({5} ×ˢ Icc 1 k)) ≠ 0 := by
  rw [toBoard_opening_eq k hk]
  dsimp only at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hrl, hpos⟩, hrs⟩, hsub⟩, hpf⟩, hpg⟩, heq⟩ := hchk
  set m := FULL ^^^ (((1 <<< k) - 1) <<< 20)
  set rmv := decodeLine risCol rline rsub
  apply grundy_ne_zero_of_move (toBoard m) (toBoard rmv)
    (decodeLine_legal (by omega) hpos hrs hsub)
  rw [← toBoard_xor_of_subset (and_eq_self_of_line (by omega) hrs hsub)]
  rw [← heq] at htgt
  cases tr <;> simp only [↓reduceIte, Bool.false_eq_true] at htgt
  · rwa [grundy_applyRC_eq hpf hpg] at htgt
  · rwa [grundy_applyT_eq hpf hpg] at htgt

end OMA.Nim21_5x5

theorem OMA.solution : OMA.R_square_boards_in_two_dimensional_nim21_R1_H2_R1.H1 := by
  unfold OMA.R_square_boards_in_two_dimensional_nim21_R1_H2_R1.H1
  open Finset OMA.S_square_boards_in_two_dimensional_nim21 OMA.R_square_boards_in_two_dimensional_nim21_R1 OMA.R_square_boards_in_two_dimensional_nim21_R1_H2_R1 OMA.Nim21_5x5 in
  rw [grundy_unfold]
  apply mex_eq_zero_of_notMem
  rintro ⟨T, hT, lose⟩
  obtain ⟨k, hlo, hhi, heq⟩ := opening hT
  rw [heq] at lose
  interval_cases k
  · exact OMA.Nim21_5x5.root_reply 1 (by omega) false 0 3 13380 8732 false 7864319 OMA.Nim21_5x5.p98 (by decide) lose
  · exact OMA.Nim21_5x5.root_reply 2 (by omega) false 0 1 17475 8732 false 7864319 OMA.Nim21_5x5.p98 (by decide) lose
  · exact OMA.Nim21_5x5.root_reply 3 (by omega) false 0 31 13380 4378 false 131071 OMA.Nim21_5x5.p93 (by decide) lose
  · exact OMA.R_square_boards_in_two_dimensional_nim21_R1_H2_R1.long_opening (by omega) (by omega) (by omega) lose
  · exact OMA.R_square_boards_in_two_dimensional_nim21_R1_H2_R1.long_opening (by omega) (by omega) (by omega) lose
