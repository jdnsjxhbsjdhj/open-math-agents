import OMAReductions.R_oeis_a284026_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a284026

-- A board occupies consecutive rows of 680 bits. Each proof step drops
-- the outside layer so no assumption about boundary values is needed.
private def idx (x y : ℤ) : ℕ := (232000 + x + 680*y).toNat
private def mask : ℕ := 2^464000-1

private def update (u a b c d : ℕ) : ℕ :=
  (u &&& ((a ||| b ||| c ||| d) ^^^ mask)) |||
    ((a ^^^ b) &&& ((c ||| d) ^^^ mask)) |||
    ((c ^^^ d) &&& ((a ||| b) ^^^ mask)) ||| (a &&& b &&& c &&& d)

private theorem rule : ∀ u a b c d : Bool,
    (782:ℕ).testBit (u.toNat + 2*(a.toNat + b.toNat + c.toNat + d.toNat)) =
    ((u && ((a || b || c || d) ^^ true)) ||
    ((a ^^ b) && ((c || d) ^^ true)) ||
    ((c ^^ d) && ((a || b) ^^ true)) || (a && b && c && d)) := by decide

private def board : ℕ → ℕ
  | 0 => 2^232000
  | t+1 =>
    let z := board t
    update z (z >>> 1) (z <<< 1) (z >>> 680) (z <<< 680)

private theorem accurate (t : ℕ) (x y : ℤ)
    (a : -339 + (t:ℤ) ≤ x) (b : x ≤ 339 - (t:ℤ))
    (c : -339 + (t:ℤ) ≤ y) (d : y ≤ 339 - (t:ℤ)) :
    cell 782 t x y = (board t).testBit (idx x y) := by
  induction t generalizing x y with
  | zero =>
    rw [cell, board, Nat.testBit_two_pow]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    unfold idx
    omega
  | succ t ih =>
    have h₀ : 680 ≤ idx x y := by unfold idx; omega
    have h₁ : idx x y < 464000 := by unfold idx; omega
    have e₁ : 1 + idx x y = idx (x+1) y := by unfold idx; omega
    have e₂ : idx x y - 1 = idx (x-1) y := by unfold idx; omega
    have e₃ : 680 + idx x y = idx x (y+1) := by unfold idx; omega
    have e₄ : idx x y - 680 = idx x (y-1) := by unfold idx; omega
    rw [cell,board]
    dsimp only
    rw [rule,ih x y (by omega) (by omega) (by omega) (by omega),
      ih (x+1) y (by omega) (by omega) (by omega) (by omega),
      ih (x-1) y (by omega) (by omega) (by omega) (by omega),
      ih x (y+1) (by omega) (by omega) (by omega) (by omega),
      ih x (y-1) (by omega) (by omega) (by omega) (by omega)]
    simp only [update, mask, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
      decide_eq_true h₁, decide_eq_true h₀, decide_eq_true (show 1 ≤ idx x y by omega),
      Bool.true_and, e₁, e₂, e₃, e₄]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem check : ∀ t : Fin 301, (22 + t.val) % 4 = 1 → 
    ((board (22 + t.val + 4)).testBit (idx 4 1)) =
    ((board (22 + t.val)).testBit (idx 4 1)) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a284026_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro t hl hu hr
  have h := check ⟨t-22,by omega⟩
  dsimp only at h
  rw [show 22 + (t-22) = t by omega] at h
  rw [accurate (t+4) 4 1 (by omega) (by omega) (by omega) (by omega),
      accurate t 4 1 (by omega) (by omega) (by omega) (by omega)]
  exact h hr
