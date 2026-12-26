import OMAReductions.R_OeisA250131_conjecture_2_R1_H3_R1

-- Step OeisA250131.conjecture_2.R1.H3.R1.H1: hypothesis H1 of reduction OeisA250131.conjecture_2.R1.H3.R1
-- Credit: @meat-daemon-404
-- H1 := ∀ p : ℕ, p ≤ 300 → p.Prime → ∃ k : ℕ, 1 ≤ k ∧ OeisA250131.b k = p

-- Related stronger coverage bound in the first conjecture, noted on the root board by rothsa.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/OeisA250131.conjecture_1.R2.H1.lean (via LTS Wiki)
-- Here the table is computed independently and only the positive occurrence indices are needed.
namespace A250131Small

-- The zero-fuel case keeps the recurrence exact even beyond the table.
def digitSum : ℕ → ℕ → ℕ
  | 0, n => (Nat.digits 10 n).sum
  | fuel + 1, n => if n = 0 then 0 else n % 10 + digitSum fuel (n / 10)

lemma digitSum_eq (fuel n : ℕ) : digitSum fuel n = (Nat.digits 10 n).sum := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    by_cases hn : n = 0
    · simp [digitSum, hn]
    · rw [digitSum, if_neg hn, ih, Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn,
        List.sum_cons]

def value : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | m + 3 =>
    let d := digitSum 960 (3 ^ (m + 1))
    d / (3 ^ padicValNat 3 d * 2 ^ padicValNat 2 d)

lemma value_eq (k : ℕ) : value k = OeisA250131.b k := by
  rcases k with _ | _ | _ | m
  · rfl
  · rfl
  · rfl
  · simp only [value, digitSum_eq, OeisA250131.b, OeisA250131.a]

-- Pairs of a prime and a positive index where it occurs.
def rows : List (ℕ × ℕ) :=
  [(2, 1), (3, 2), (5, 16), (7, 27), (11, 36), (13, 50),
   (17, 64), (19, 76), (23, 101), (29, 119), (31, 120), (37, 152),
   (41, 167), (43, 168), (47, 199), (53, 205), (59, 232), (61, 245),
   (67, 278), (71, 281), (73, 279), (79, 310), (83, 319), (89, 364),
   (97, 413), (101, 378), (103, 391), (107, 440), (109, 466), (113, 473),
   (127, 535), (131, 527), (137, 564), (139, 559), (149, 610), (151, 617),
   (157, 632), (163, 637), (167, 684), (173, 715), (179, 727), (181, 726),
   (191, 771), (193, 822), (197, 794), (199, 816), (211, 877), (223, 955),
   (227, 919), (229, 937), (233, 939), (239, 964), (241, 2002), (251, 996),
   (257, 1054), (263, 1102), (269, 1086), (271, 1093), (277, 1130), (281, 1165),
   (283, 1158), (293, 1213)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma covered : ∀ p ∈ List.range 301, Nat.Prime p → p ∈ rows.map Prod.fst := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma checked : ∀ r ∈ rows, 1 ≤ r.2 ∧ value r.2 = r.1 := by
  decide +kernel

end A250131Small

open A250131Small in
theorem OMA.solution : OMA.R_OeisA250131_conjecture_2_R1_H3_R1.H1 := by
  intro p hp hprime
  have h := covered p (List.mem_range.mpr (by omega)) hprime
  obtain ⟨r, hr, he⟩ := List.mem_map.mp h
  obtain ⟨hk, hv⟩ := checked r hr
  exact ⟨r.2, hk, (value_eq r.2).symm.trans (hv.trans he)⟩
