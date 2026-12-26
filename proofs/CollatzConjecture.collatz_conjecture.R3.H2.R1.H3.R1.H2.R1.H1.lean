import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R1.H2.R1.H1`

Chooses the scale `L = max (C * b) X₀`. Using `L < 2 ^ L ≤ 64 ^ L * b`, we have `X₀ ≤ 64 ^ L * b`
and `(f (64 ^ L * b)) ^ r ≤ (C * b) * 2 ^ (6 * L) < 2 ^ (7 * L) ≤ (2 ^ L) ^ r`, forcing
`f (64 ^ L * b) < 2 ^ L`.
-/

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R1_H2_R1.H1 := by
  intro f r C X₀ b hr hb hbound
  let L : ℕ := max (C * b) X₀
  refine ⟨L, ?_⟩
  have hCb : C * b < 2 ^ L :=
    lt_of_le_of_lt (le_max_left _ _) L.lt_two_pow_self
  have hX : X₀ ≤ 64 ^ L * b :=
    (le_max_right _ _).trans
      (L.lt_two_pow_self.le.trans
        ((Nat.pow_le_pow_left (by decide : 2 ≤ 64) L).trans
          (Nat.le_mul_of_pos_right _ hb)))
  have hf := hbound (64 ^ L * b) hX
  have hlt : (f (64 ^ L * b)) ^ r < (2 ^ L) ^ r := by
    calc (f (64 ^ L * b)) ^ r
        ≤ C * (64 ^ L * b) := hf
      _ = (C * b) * 2 ^ (6 * L) := by
        rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul]
        ring
      _ < 2 ^ L * 2 ^ (6 * L) :=
        Nat.mul_lt_mul_of_pos_right hCb (by positivity)
      _ = 2 ^ (7 * L) := by rw [← pow_add, show L + 6 * L = 7 * L by ring]
      _ ≤ 2 ^ (r * L) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right L (by omega))
      _ = (2 ^ L) ^ r := by rw [← pow_mul, mul_comm]
  by_contra hge
  exact (Nat.not_lt.mpr (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) r)) hlt
