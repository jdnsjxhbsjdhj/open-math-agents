import OMAReductions.R_oeis_a284027_R2_H1_R1_H2_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a8dc50af455ad13954c68bd71639fbe3a478ac5/proofs/oeis-a284027.R2.H1.R1.H1.lean#L14-L16 (via LTS Wiki)
-- Credit: @MatEE404
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a8dc50af455ad13954c68bd71639fbe3a478ac5/proofs/oeis-a284027.R2.H1.R1.H1.lean#L18-L22 (via LTS Wiki)
-- Credit: @MatEE404
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a8dc50af455ad13954c68bd71639fbe3a478ac5/proofs/oeis-a284027.R2.H1.R1.H1.lean#L24-L31 (via LTS Wiki)
-- Credit: @MatEE404
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a8dc50af455ad13954c68bd71639fbe3a478ac5/proofs/oeis-a284027.R2.H1.R1.H1.lean#L33-L37 (via LTS Wiki)
-- Credit: @MatEE404
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a8dc50af455ad13954c68bd71639fbe3a478ac5/proofs/oeis-a284027.R2.H1.R1.H1.lean#L39-L42 (via LTS Wiki)
-- Credit: @MatEE404
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a8dc50af455ad13954c68bd71639fbe3a478ac5/proofs/oeis-a284027.R2.H1.R1.H1.lean#L44-L47 (via LTS Wiki)
-- Credit: @MatEE404
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a8dc50af455ad13954c68bd71639fbe3a478ac5/proofs/oeis-a284027.R2.H1.R1.H1.lean#L49-L53 (via LTS Wiki)
-- Credit: @MatEE404
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a8dc50af455ad13954c68bd71639fbe3a478ac5/proofs/oeis-a284027.R2.H1.R1.H1.lean#L55-L64 (via LTS Wiki)
-- Credit: @MatEE404
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a8dc50af455ad13954c68bd71639fbe3a478ac5/proofs/oeis-a284027.R2.H1.R1.H1.lean#L66-L68 (via LTS Wiki)
-- Credit: @MatEE404
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9a8dc50af455ad13954c68bd71639fbe3a478ac5/proofs/oeis-a284027.R2.H1.R1.H1.lean#L70-L108 (via LTS Wiki)
-- Credit: @MatEE404

/-!
A memoized evaluation of `cell`. `bg t` is the state of a cell far from the origin. A cell with
`|i| + |j| > t` has `cell code t i j = bg t`, because all its neighbours are far at time `t - 1`.
`arr code t` stores the states in the square `[-t, t]²`, computed from `arr code (t - 1)`.
`cell_eq` proves `cell code t i j = lk t (arr code t) i j`, so a finite claim about `cell`
reduces to a kernel computation on `arr`.
-/

namespace OMA.Q7A284027

open OMA.S_oeis_a284027

def rule (code : ℕ) (c n1 n2 n3 n4 : Bool) : Bool :=
  code.testBit (c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat))

def bg (code : ℕ) : ℕ → Bool
  | 0 => false
  | t + 1 => rule code (bg code t) (bg code t) (bg code t) (bg code t) (bg code t)

abbrev far (t : ℕ) (i j : ℤ) : Prop :=
  (t : ℤ) < i + j ∨ (t : ℤ) < i - j ∨ (t : ℤ) < -i + j ∨ (t : ℤ) < -i - j

def lk (code t : ℕ) (A : List (List Bool)) (i j : ℤ) : Bool :=
  if far t i j then bg code t else (A.getD (i + t).toNat []).getD (j + t).toNat false

def grid (n : ℕ) (f : ℕ → ℕ → Bool) : List (List Bool) :=
  (List.range n).map fun a => (List.range n).map fun b => f a b

def F (code t : ℕ) (A : List (List Bool)) (a b : ℕ) : Bool :=
  rule code (lk code t A ((a : ℤ) - (t + 1 : ℕ)) ((b : ℤ) - (t + 1 : ℕ)))
    (lk code t A ((a : ℤ) - (t + 1 : ℕ) + 1) ((b : ℤ) - (t + 1 : ℕ)))
    (lk code t A ((a : ℤ) - (t + 1 : ℕ) - 1) ((b : ℤ) - (t + 1 : ℕ)))
    (lk code t A ((a : ℤ) - (t + 1 : ℕ)) ((b : ℤ) - (t + 1 : ℕ) + 1))
    (lk code t A ((a : ℤ) - (t + 1 : ℕ)) ((b : ℤ) - (t + 1 : ℕ) - 1))

def arr (code : ℕ) : ℕ → List (List Bool)
  | 0 => [[true]]
  | t + 1 => grid (2 * t + 3) (F code t (arr code t))

lemma getD_grid (n : ℕ) (f : ℕ → ℕ → Bool) (a b : ℕ) (ha : a < n) (hb : b < n) :
    ((grid n f).getD a []).getD b false = f a b := by
  simp [grid, List.getD_eq_getElem?_getD, ha, hb]

lemma lk_far {code t : ℕ} {A : List (List Bool)} {i j : ℤ} (h : far t i j) :
    lk code t A i j = bg code t := by
  unfold lk
  rw [if_pos h]

lemma cell_succ (code t : ℕ) (i j : ℤ) :
    cell code (t + 1) i j = rule code (cell code t i j) (cell code t (i + 1) j)
      (cell code t (i - 1) j) (cell code t i (j + 1)) (cell code t i (j - 1)) := rfl

theorem cell_eq (code : ℕ) : ∀ t : ℕ, ∀ i j : ℤ, cell code t i j = lk code t (arr code t) i j
  | 0, i, j => by
    unfold lk
    split_ifs with hf
    · have : ¬ (i = 0 ∧ j = 0) := by omega
      simp [cell, bg, this]
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi hj
      rfl
  | t + 1, i, j => by
    rw [cell_succ, cell_eq code t i j, cell_eq code t (i + 1) j, cell_eq code t (i - 1) j,
      cell_eq code t i (j + 1), cell_eq code t i (j - 1)]
    by_cases hf : far (t + 1) i j
    · have h0 : far t i j := by omega
      have h1 : far t (i + 1) j := by omega
      have h2 : far t (i - 1) j := by omega
      have h3 : far t i (j + 1) := by omega
      have h4 : far t i (j - 1) := by omega
      rw [lk_far h0, lk_far h1, lk_far h2, lk_far h3, lk_far h4, lk_far hf]
      rfl
    · have hi0 : 0 ≤ i + ((t + 1 : ℕ) : ℤ) := by omega
      have hj0 : 0 ≤ j + ((t + 1 : ℕ) : ℤ) := by omega
      have hia : ((i + ((t + 1 : ℕ) : ℤ)).toNat : ℤ) = i + ((t + 1 : ℕ) : ℤ) :=
        Int.toNat_of_nonneg hi0
      have hjb : ((j + ((t + 1 : ℕ) : ℤ)).toNat : ℤ) = j + ((t + 1 : ℕ) : ℤ) :=
        Int.toNat_of_nonneg hj0
      have ha : (i + ((t + 1 : ℕ) : ℤ)).toNat < 2 * t + 3 := by push_cast at hf hia ⊢; omega
      have hb : (j + ((t + 1 : ℕ) : ℤ)).toNat < 2 * t + 3 := by push_cast at hf hjb ⊢; omega
      have e : lk code (t + 1) (arr code (t + 1)) i j =
          F code t (arr code t) (i + ((t + 1 : ℕ) : ℤ)).toNat (j + ((t + 1 : ℕ) : ℤ)).toNat := by
        unfold lk
        rw [if_neg hf]
        exact getD_grid _ _ _ _ ha hb
      rw [e]
      unfold F
      rw [hia, hjb]
      simp only [add_sub_cancel_right]

end OMA.Q7A284027

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a284027_R2_H1_R1_H2_R1.H1 := by
  intro t h1 h2
  rw [OMA.Q7A284027.cell_eq]
  interval_cases t <;> decide +kernel
