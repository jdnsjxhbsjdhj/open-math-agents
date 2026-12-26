import OMAReductions.R_oeis_a279144_R1_H2_R3_H3_R1_H1_R1_H2_R1

-- Credit: @KoaOkano (packed evolution for the residue-five branch, PR #359328)
-- Credit: @StarrySky123123 (arbitrary radius and the single-site residue-two certificate)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/oeis-a279144.R1.H2.R3.H3.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)
-- Source: https://oeis.org/A279144

/-! # Rule 137, the phase 2 mod 6

Store a square of radius r as consecutive rows of 2r+1 bits.
The proof below is uniform in r. One step costs one layer of padding.
For this particular phase the cell at (10,0) alone is on throughout
the 51 sampled times, so no second-site computation is needed.
-/

open OMA.S_oeis_a279144

namespace Rule137

def side (r : ℕ) := 2 * r + 1

def index (r : ℕ) (x y : ℤ) : ℕ :=
  (x + r).toNat + side r * (y + r).toNat

def update (r u a b c d : ℕ) : ℕ :=
  ((u ||| a ||| b ||| c ||| d) ^^^ (2 ^ (side r * side r) - 1)) |||
    (u &&& (a ^^^ b ^^^ c ^^^ d))

def board (r : ℕ) : ℕ → ℕ
  | 0 => 2 ^ index r 0 0
  | t + 1 =>
    let z := board r t
    update r z (z >>> 1) (z <<< 1) (z >>> side r) (z <<< side r)

theorem truth_table : ∀ u a b c d : Bool,
    (137 : ℕ).testBit (u.toNat + 2 * (a.toNat + b.toNat + c.toNat + d.toNat)) =
    (((u || a || b || c || d) ^^ true) || (u && (a ^^ b ^^ c ^^ d))) := by decide

lemma center (r : ℕ) (x y : ℤ) (a : -(r : ℤ) ≤ x) (b : x ≤ r)
    (c : -(r : ℤ) ≤ y) :
    index r x y = index r 0 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro eq
    have hx : (x + r).toNat < side r := by unfold side; omega
    have h0 : (0 + (r : ℤ)).toNat < side r := by unfold side; omega
    have hm := congrArg (fun z => z % side r) eq
    change index r x y % side r = index r 0 0 % side r at hm
    unfold index at hm eq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt h0] at hm
    rw [hm] at eq
    have hy := Nat.mul_left_cancel (by unfold side; omega : 0 < side r)
      (Nat.add_left_cancel eq)
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The packed update agrees with the infinite lattice at every site
whose entire backward light cone is inside the initial square. -/
theorem accurate (r t : ℕ) (x y : ℤ)
    (a : -(r : ℤ) + t ≤ x) (b : x ≤ (r : ℤ) - t)
    (c : -(r : ℤ) + t ≤ y) (d : y ≤ (r : ℤ) - t) :
    cell 137 t x y = (board r t).testBit (index r x y) := by
  induction t generalizing x y with
  | zero =>
    rw [cell, board, Nat.testBit_two_pow]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have eq := center r x y (by omega) (by omega) (by omega)
    exact eq.symm.trans eq_comm
  | succ t ih =>
    have hx : (x + r).toNat < side r := by unfold side; omega
    have hy : (y + r).toNat < side r := by unfold side; omega
    have h0 : side r ≤ index r x y := by
      have h := Nat.le_mul_of_pos_right (side r) (by omega : 0 < (y + r).toNat)
      unfold index
      omega
    have h1 : index r x y < side r * side r := by
      unfold index
      calc
        _ < side r + side r * (y + r).toNat := Nat.add_lt_add_right hx _
        _ = side r * ((y + r).toNat + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hy
    have he : 1 + index r x y = index r (x + 1) y := by unfold index; omega
    have hw : index r x y - 1 = index r (x - 1) y := by unfold index; omega
    have hn : side r + index r x y = index r x (y + 1) := by
      unfold index
      rw [show (y + 1 + r).toNat = (y + r).toNat + 1 by omega]
      ring
    have hs : index r x y - side r = index r x (y - 1) := by
      have e : index r x y = index r x (y - 1) + side r := by
        unfold index
        rw [show (y + r).toNat = (y - 1 + r).toNat + 1 by omega]
        ring
      omega
    have hpos : 1 ≤ index r x y := by unfold side at h0; omega
    rw [cell, board]
    dsimp only
    rw [truth_table, ih x y (by omega) (by omega) (by omega) (by omega),
      ih (x+1) y (by omega) (by omega) (by omega) (by omega),
      ih (x-1) y (by omega) (by omega) (by omega) (by omega),
      ih x (y+1) (by omega) (by omega) (by omega) (by omega),
      ih x (y-1) (by omega) (by omega) (by omega) (by omega)]
    simp only [update, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      decide_eq_true h1, decide_eq_true h0, decide_eq_true hpos,
      Bool.true_and, he, hw, hn, hs]

-- The last endpoint is 314, so a radius of 314 + 10 suffices.
set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem sample : ∀ j : Fin 51,
    (board 324 (14 + 6 * j.val)).testBit (index 324 10 0) = true := by
  decide +kernel

theorem lit (t : ℕ) (lo : 12 ≤ t) (hi : t ≤ 314) (phase : t % 6 = 2) :
    cell 137 t 10 0 = true := by
  have h := sample ⟨(t - 14) / 6, by omega⟩
  change (board 324 (14 + 6 * ((t - 14) / 6))).testBit (index 324 10 0) = true at h
  rw [show 14 + 6 * ((t - 14) / 6) = t by omega] at h
  exact (accurate 324 t 10 0 (by omega) (by omega) (by omega) (by omega)).trans h

end Rule137

theorem OMA.solution : OMA.R_oeis_a279144_R1_H2_R3_H3_R1_H1_R1_H2_R1.H1 := by
  intro t lo hi phase
  rw [Rule137.lit t lo (by omega) phase,
    Rule137.lit (t + 6) (by omega) (by omega) (by omega)]
  rfl
