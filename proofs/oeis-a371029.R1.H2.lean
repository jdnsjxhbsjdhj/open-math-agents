import OMAReductions.R_oeis_a371029_R1

-- Step oeis-a371029.R1.H2
-- Credit: @qwe75983

-- Test a block of 2^d consecutive trial divisors starting at a.
private def clearBlock (n : ℕ) : ℕ → ℕ → Bool
  | 0, a => n % a != 0
  | d + 1, a => clearBlock n d a && clearBlock n d (a + 2 ^ d)

private theorem clearBlock_sound {n d a : ℕ} (h : clearBlock n d a = true) :
    ∀ t, a ≤ t → t < a + 2 ^ d → ¬ t ∣ n := by
  induction d generalizing a with
  | zero =>
    intro t hl hu
    rw [pow_zero] at hu
    have : t = a := by omega
    subst t
    simpa only [clearBlock, bne_iff_ne, Nat.dvd_iff_mod_eq_zero] using h
  | succ d ih =>
    rw [clearBlock, Bool.and_eq_true] at h
    intro t hl hu
    rw [pow_succ] at hu
    by_cases ht : t < a + 2 ^ d
    · exact ih h.1 t hl ht
    · exact ih h.2 t (by omega) (by omega)

private theorem prime_of_block {n : ℕ} (hn : 2 ≤ n) (hs : n.sqrt < 2 + 2 ^ 16)
    (h : clearBlock n 16 2 = true) : n.Prime :=
  Nat.prime_def_le_sqrt.mpr ⟨hn, fun t hl hu => clearBlock_sound h t hl (hu.trans_lt hs)⟩

theorem OMA.solution : OMA.R_oeis_a371029_R1.H2 := by
  intro M _ hM
  refine ⟨502, hM.trans (by decide), by decide, by decide, by decide, ?_, ?_⟩
  · exact prime_of_block (n := 3415663721) (by decide) (Nat.sqrt_lt.mpr (by decide)) (by decide +kernel)
  · exact prime_of_block (n := 3415663723) (by decide) (Nat.sqrt_lt.mpr (by decide)) (by decide +kernel)
