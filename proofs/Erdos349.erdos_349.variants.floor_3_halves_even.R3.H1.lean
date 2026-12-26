import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_even_R3

/-! Odd floors track an integer orbit whose residue 1 modulo 4 forces a contradiction
within two more iterates, including for negative real seeds. -/

-- Credit: @Deldor14

theorem OMA.solution : OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R3.H1 := by
  intro x k hodd
  let y (i : ℕ) := x * (3 / 2 : ℝ) ^ i
  let f (m : ℤ) := 3 * m / 2
  let a := ⌊x / 2⌋ + 1
  have step (i : ℕ) : y (i + 1) = y i * (3 / 2) := by
    unfold y
    rw [pow_succ, mul_assoc]
  -- The right endpoint of each odd unit interval is twice the integer state.
  have track (i : ℕ) (hi : i ≤ k + 2) : ⌊y i⌋ = 2 * f^[i] a - 1 := by
    induction i with
    | zero =>
      obtain ⟨z, hz⟩ := hodd 0 hi
      simp only [pow_zero, mul_one] at hz
      have hh : ⌊x / 2⌋ = z := by
        have h := Int.floor_le x
        have h' := Int.lt_floor_add_one x
        rw [hz] at h h'
        push_cast at h h'
        exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      simp only [y, a, pow_zero, mul_one, Function.iterate_zero_apply, hh, hz]
      ring
    | succ i ih =>
      have he := ih (by omega)
      have lo := Int.floor_le (y i)
      have up := Int.lt_floor_add_one (y i)
      rw [he] at lo up
      push_cast at lo up
      have hn : Odd ⌊y (i + 1)⌋ := hodd _ hi
      obtain ⟨z, hz⟩ := hn
      have ln := Int.floor_le (y (i + 1))
      have un := Int.lt_floor_add_one (y (i + 1))
      rw [hz, step] at ln un
      push_cast at ln un
      have h₁ : 2 * (z : ℝ) + 1 < 3 * (f^[i] a : ℝ) := by linarith
      have h₂ : 3 * (f^[i] a : ℝ) < 2 * (z : ℝ) + 4 := by linarith
      have t₁ : 2 * z + 1 < 3 * f^[i] a := by exact_mod_cast h₁
      have t₂ : 3 * f^[i] a < 2 * z + 4 := by exact_mod_cast h₂
      rw [hz, Function.iterate_succ_apply']
      change 2 * z + 1 = 2 * (3 * f^[i] a / 2) - 1
      omega
  intro hit
  change f^[k] a % 4 = 1 at hit
  have endpt : 4 * (2 * f^[k + 2] a) ≤ 9 * (2 * f^[k] a - 1) := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change 4 * (2 * (3 * (3 * f^[k] a / 2) / 2)) ≤ _
    omega
  have low := Int.floor_le (y k)
  have high := Int.lt_floor_add_one (y (k + 2))
  rw [track k (by omega)] at low
  rw [track (k + 2) le_rfl, step (k + 1), step k] at high
  have bound : (4 : ℝ) * (2 * (f^[k + 2] a : ℝ)) ≤
      9 * (2 * (f^[k] a : ℝ) - 1) := by exact_mod_cast endpt
  push_cast at low high
  linarith
