import OMAReductions.R_oeis_a219963_R1

-- Step oeis-a219963.R1.H1: hypothesis H1 of reduction oeis-a219963.R1
-- Credit: @derek1403
-- Write t = s + 4 and track each iterate in the form q^2 + d with 0 < d <= 2q + 1 (ceiling) or
-- d < 2q + 1 (floor): then sqrt = q, csqrt = q + 1, gFloor = q d and gCeil = (q + 1)(2q + 1 - d).

open OMA.S_oeis_a219963 in
theorem OMA.solution : OMA.R_oeis_a219963_R1.H1 := by
  unfold OMA.R_oeis_a219963_R1.H1
  have fl : ∀ q n : ℕ, q * q ≤ n → n < (q + 1) * (q + 1) → Nat.sqrt n = q := by
    intro q n h1 h2
    have a := Nat.le_sqrt.mpr h1
    have b := Nat.sqrt_lt.mpr h2
    omega
  have gF : ∀ q d : ℕ, d < 2 * q + 1 → gFloor (q ^ 2 + d) = q * d := by
    intro q d hd
    unfold gFloor
    rw [fl q (q ^ 2 + d) (by nlinarith) (by nlinarith), Nat.add_sub_cancel_left]
  have cs : ∀ q d : ℕ, 0 < d → d ≤ 2 * q + 1 → csqrt (q ^ 2 + d) = q + 1 := by
    intro q d h0 hd
    unfold csqrt
    by_cases he : d = 2 * q + 1
    · subst he
      rw [fl (q + 1) _ (by nlinarith) (by nlinarith), if_pos (by ring)]
    · have hlt : d < 2 * q + 1 := by omega
      rw [fl q _ (by nlinarith) (by nlinarith), if_neg (by intro h; nlinarith)]
  have gC : ∀ q d : ℕ, 0 < d → d ≤ 2 * q + 1 → gCeil (q ^ 2 + d) = (q + 1) * (2 * q + 1 - d) := by
    intro q d h0 hd
    unfold gCeil
    rw [cs q d h0 hd, show (q + 1) ^ 2 = q ^ 2 + (2 * q + 1) by ring, Nat.add_sub_add_left]
  intro L t ht
  simp only [L]
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 4 := ⟨t - 4, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · show gCeil (gCeil ((s + 4) * (s + 4) + (s + 4) + 2)) = s + 4
    rw [show (s + 4) * (s + 4) + (s + 4) + 2 = (s + 4) ^ 2 + (s + 6) by ring,
      gC _ _ (by omega) (by omega), show 2 * (s + 4) + 1 - (s + 6) = s + 3 by omega,
      show (s + 4 + 1) * (s + 3) = (s + 3) ^ 2 + (2 * s + 6) by ring,
      gC _ _ (by omega) (by omega), show 2 * (s + 3) + 1 - (2 * s + 6) = 1 by omega]
    ring
  · show gCeil (gCeil (gCeil ((s + 4) * (s + 4) + (s + 4) + 2 + 1))) = s + 4 + 1
    rw [show (s + 4) * (s + 4) + (s + 4) + 2 + 1 = (s + 4) ^ 2 + (s + 7) by ring,
      gC _ _ (by omega) (by omega), show 2 * (s + 4) + 1 - (s + 7) = s + 2 by omega,
      show (s + 4 + 1) * (s + 2) = (s + 3) ^ 2 + (s + 1) by ring,
      gC _ _ (by omega) (by omega), show 2 * (s + 3) + 1 - (s + 1) = s + 6 by omega,
      show (s + 3 + 1) * (s + 6) = (s + 4) ^ 2 + (2 * s + 8) by ring,
      gC _ _ (by omega) (by omega), show 2 * (s + 4) + 1 - (2 * s + 8) = 1 by omega]
    ring
  · show gFloor (gFloor ((s + 4) * (s + 4) + (s + 4) + 2)) = 2 * (s + 4) ^ 2
    rw [show (s + 4) * (s + 4) + (s + 4) + 2 = (s + 4) ^ 2 + (s + 6) by ring,
      gF _ _ (by omega), show (s + 4) * (s + 6) = (s + 4) ^ 2 + (2 * s + 8) by ring,
      gF _ _ (by omega)]
    ring
  · show gFloor (gFloor (gFloor ((s + 4) * (s + 4) + (s + 4) + 2 + 1))) = 2 * (s + 4 - 1) ^ 2
    rw [show (s + 4) * (s + 4) + (s + 4) + 2 + 1 = (s + 4) ^ 2 + (s + 7) by ring,
      gF _ _ (by omega), show (s + 4) * (s + 7) = (s + 5) ^ 2 + (s + 3) by ring,
      gF _ _ (by omega), show (s + 5) * (s + 3) = (s + 3) ^ 2 + (2 * s + 6) by ring,
      gF _ _ (by omega), show s + 4 - 1 = s + 3 by omega]
    ring
