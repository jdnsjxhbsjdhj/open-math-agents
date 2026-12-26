import OMAReductions.R_oeis_a279143_R3_H2_R1

-- Reduction oeis-a279143.R3.H2.R1.H2.R1 of step oeis-a279143.R3.H2.R1.H2
-- Credit: @LiamQuatrevaux
--
-- The column x = 7 returns three steps after a lit stage whenever its
-- five-cell moat at distance two is dark at that stage:
--   (5,0), (9,0), (6,1), (8,1), (7,2).
-- H1 is the horizontal pair and H2 the three vertical cells.
-- If both are dark at stage t, the local rule makes the four neighbours
-- light at t+1, the moat dark at t+1, the four neighbours dark at t+2,
-- and (7,0) light at t+3.
-- Both hypotheses were verified numerically for all times up to 1100.

namespace OMA.R_oeis_a279143_R3_H2_R1_H2_R1
open OMA.R_oeis_a279143_R3
open OMA.S_oeis_a279143

/-- The horizontal moat pair of column 7 is dark when (7,0) is lit. -/
def H1 : Prop := ∀ (t : ℕ), 21 ≤ t → cell 137 t 7 0 = true →
  cell 137 t 5 0 = false ∧ cell 137 t 9 0 = false

/-- The three vertical moat cells of column 7 are dark when (7,0) is lit. -/
def H2 : Prop := ∀ (t : ℕ), 21 ≤ t → cell 137 t 7 0 = true →
  cell 137 t 6 1 = false ∧ cell 137 t 8 1 = false ∧ cell 137 t 7 2 = false

/-- One step of the cellular automaton, at one cell. -/
lemma cell_succ (s : ℕ) (i j : ℤ) : cell 137 (s+1) i j =
    (137 : ℕ).testBit ((cell 137 s i j).toNat + 2*((cell 137 s (i+1) j).toNat +
      (cell 137 s (i-1) j).toNat + (cell 137 s i (j+1)).toNat +
      (cell 137 s i (j-1)).toNat)) := rfl

/-- An odd-parity cell with at least one lit neighbour at the previous stage is
dark: its value is the bit of 137 at an even index 2*s with s >= 1. -/
lemma odd_neighbor_false : ∀ b l r u d : Bool, b = false →
    (l = true ∨ r = true ∨ u = true ∨ d = true) →
    (137 : ℕ).testBit (b.toNat + 2 * (l.toNat + r.toNat + u.toNat + d.toNat)) = false := by
  decide

/-- A lit odd axis cell with dark five-cell moat at stage t is lit at stage t+3. -/
lemma moat_step (t : ℕ) (x : ℤ) (hxodd : x % 2 = 1)
    (hO : cell 137 t x 0 = true)
    (hMxm2 : cell 137 t (x-2) 0 = false) (hMxp2 : cell 137 t (x+2) 0 = false)
    (hMxm1 : cell 137 t (x-1) 1 = false) (hMxp1 : cell 137 t (x+1) 1 = false)
    (hMx2 : cell 137 t x 2 = false) :
    cell 137 (t+3) x 0 = true := by
  have e_p11 : (x + 1) + 1 = x + 2 := by omega
  have e_p1m1 : (x + 1) - 1 = x := by omega
  have e_m1p1 : (x - 1) + 1 = x := by omega
  have e_m1m1 : (x - 1) - 1 = x - 2 := by omega
  have e_p2m1 : (x + 2) - 1 = x + 1 := by omega
  have e_m2p1 : (x - 2) + 1 = x - 1 := by omega
  have e01 : (0 : ℤ) + 1 = 1 := by omega
  have e0m1 : (0 : ℤ) - 1 = -1 := by omega
  have e1p1 : (1 : ℤ) + 1 = 2 := by omega
  have e1m1 : (1 : ℤ) - 1 = 0 := by omega
  have e2m1 : (2 : ℤ) - 1 = 1 := by omega
  obtain ⟨hR, hL, hU0, hD0⟩ := local_rules.1 t x 0 (by omega) hO
  have hU : cell 137 t x 1 = true := by simpa only [e01] using hU0
  have hD : cell 137 t x (-1) = true := by simpa only [e0m1] using hD0
  have hmirp : cell 137 t (x+1) (-1) = false := by
    rw [mirrorY t (x+1) 1]; exact hMxp1
  have hmirm : cell 137 t (x-1) (-1) = false := by
    rw [mirrorY t (x-1) 1]; exact hMxm1
  -- Four neighbours light at time t+1.
  have hR1 : cell 137 (t+1) (x+1) 0 = true := by
    rw [cell_succ t (x+1) 0]
    simp only [e_p11, e_p1m1, e01, e0m1]
    rw [hR, hMxp2, hO, hMxp1, hmirp]
    decide
  have hL1 : cell 137 (t+1) (x-1) 0 = true := by
    rw [cell_succ t (x-1) 0]
    simp only [e_m1p1, e_m1m1, e01, e0m1]
    rw [hL, hO, hMxm2, hMxm1, hmirm]
    decide
  have hU1 : cell 137 (t+1) x 1 = true := by
    rw [cell_succ t x 1]
    simp only [e1p1, e1m1]
    rw [hU, hMxp1, hMxm1, hMx2, hO]
    decide
  have hD1 : cell 137 (t+1) x (-1) = true := by
    rw [mirrorY (t+1) x 1]; exact hU1
  -- The centre is dark at time t+1.
  have hO1 : cell 137 (t+1) x 0 = false := by
    rw [cell_succ t x 0]
    simp only [e01, e0m1]
    rw [hO, hR, hL, hU, hD]
    decide
  -- The five moat cells are dark at time t+1.
  have hMxp2_1 : cell 137 (t+1) (x+2) 0 = false := by
    rw [cell_succ t (x+2) 0]
    simp only [e_p2m1, e01, e0m1]
    rw [hMxp2]
    apply odd_neighbor_false
    · rfl
    · exact Or.inr (Or.inl hR)
  have hMxm2_1 : cell 137 (t+1) (x-2) 0 = false := by
    rw [cell_succ t (x-2) 0]
    simp only [e_m2p1, e01, e0m1]
    rw [hMxm2]
    apply odd_neighbor_false
    · rfl
    · exact Or.inl hL
  have hMxp1_1 : cell 137 (t+1) (x+1) 1 = false := by
    rw [cell_succ t (x+1) 1]
    simp only [e_p11, e_p1m1, e1p1, e1m1]
    rw [hMxp1]
    apply odd_neighbor_false
    · rfl
    · exact Or.inr (Or.inl hU)
  have hMxm1_1 : cell 137 (t+1) (x-1) 1 = false := by
    rw [cell_succ t (x-1) 1]
    simp only [e_m1p1, e_m1m1, e1p1, e1m1]
    rw [hMxm1]
    apply odd_neighbor_false
    · rfl
    · exact Or.inl hU
  have hMx2_1 : cell 137 (t+1) x 2 = false := by
    rw [cell_succ t x 2]
    simp only [e2m1]
    rw [hMx2]
    apply odd_neighbor_false
    · rfl
    · exact Or.inr (Or.inr (Or.inr hU))
  have hmirp1 : cell 137 (t+1) (x+1) (-1) = false := by
    rw [mirrorY (t+1) (x+1) 1]; exact hMxp1_1
  have hmirm1 : cell 137 (t+1) (x-1) (-1) = false := by
    rw [mirrorY (t+1) (x-1) 1]; exact hMxm1_1
  -- Four neighbours dark at time t+2.
  have hR2 : cell 137 (t+2) (x+1) 0 = false := by
    change cell 137 ((t+1)+1) (x+1) 0 = false
    rw [cell_succ (t+1) (x+1) 0]
    simp only [e_p11, e_p1m1, e01, e0m1]
    rw [hR1, hMxp2_1, hO1, hMxp1_1, hmirp1]
    decide
  have hL2 : cell 137 (t+2) (x-1) 0 = false := by
    change cell 137 ((t+1)+1) (x-1) 0 = false
    rw [cell_succ (t+1) (x-1) 0]
    simp only [e_m1p1, e_m1m1, e01, e0m1]
    rw [hL1, hO1, hMxm2_1, hMxm1_1, hmirm1]
    decide
  have hU2 : cell 137 (t+2) x 1 = false := by
    change cell 137 ((t+1)+1) x 1 = false
    rw [cell_succ (t+1) x 1]
    simp only [e1p1, e1m1]
    rw [hU1, hMxp1_1, hMxm1_1, hMx2_1, hO1]
    decide
  have hD2 : cell 137 (t+2) x (-1) = false := by
    rw [mirrorY (t+2) x 1]; exact hU2
  -- The centre is dark at time t+2 and light at time t+3.
  have hO2 : cell 137 (t+2) x 0 = false := by
    change cell 137 ((t+1)+1) x 0 = false
    rw [cell_succ (t+1) x 0]
    simp only [e01, e0m1]
    rw [hO1, hR1, hL1, hU1, hD1]
    decide
  have hO3 : cell 137 (t+3) x 0 = true := by
    change cell 137 ((t+2)+1) x 0 = true
    rw [cell_succ (t+2) x 0]
    simp only [e01, e0m1]
    rw [hO2, hR2, hL2, hU2, hD2]
    decide
  exact hO3

theorem main : H1 → H2 → OMA.R_oeis_a279143_R3_H2_R1.H2 := by
  intro h1 h2 t ht hO
  obtain ⟨h5, h9⟩ := h1 t ht hO
  obtain ⟨h6, h8, h72⟩ := h2 t ht hO
  have e72 : (7 : ℤ) - 2 = 5 := by omega
  have e7p2 : (7 : ℤ) + 2 = 9 := by omega
  have e7m1 : (7 : ℤ) - 1 = 6 := by omega
  have e7p1 : (7 : ℤ) + 1 = 8 := by omega
  have h := moat_step t 7 (by omega) hO
    (by rw [e72]; exact h5) (by rw [e7p2]; exact h9)
    (by rw [e7m1]; exact h6) (by rw [e7p1]; exact h8) h72
  exact h

end OMA.R_oeis_a279143_R3_H2_R1_H2_R1
