import OMAReductions.R_oeis_a365740_R2

-- Step oeis-a365740.R2.H1
-- Credit: @longvvy
-- Credit: @JasonZhu314

-- The two smallest primes fit at the beginning of any such chain.
-- Only the third new element needs to lie in the upper half.
theorem OMA.solution : OMA.R_oeis_a365740_R2.H1 := by
  intro n hn T hT hchain hlow
  obtain ⟨p, hp, hlarge, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have fresh : ∀ q : ℕ, q.Prime → q ∉ T :=
    fun q hq hmem => (Finset.mem_filter.mp (hT hmem)).2 hq
  have h2 : 2 ∉ T := fresh 2 (by decide)
  have h3 : 3 ∉ T := fresh 3 (by decide)
  have hp' : p ∉ T := fresh p hp
  refine ⟨insert p (insert 3 (insert 2 T)), ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | rfl | rfl | hx
    · rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc]; omega
    · rw [Finset.mem_Icc]; omega
    · exact (Finset.mem_filter.mp (hT hx)).1
  · intro x hx y hy hxy
    have hpφ := Nat.totient_prime hp
    have h2φ := Nat.totient_two
    have h3φ := Nat.totient_prime (show Nat.Prime 3 by decide)
    have hupper := Nat.totient_le x
    have hpos := Nat.totient_pos.mpr (show 0 < y by omega)
    have hone := @Nat.totient_eq_one_iff y
    simp only [Finset.mem_insert] at hx hy
    rcases hx with rfl | rfl | rfl | hx
    · rcases hy with rfl | rfl | rfl | hy
      · omega
      · omega
      · omega
      · have := hlow y hy
        omega
    · omega
    · omega
    · have := hlow x hx
      rcases hy with rfl | rfl | rfl | hy
      · omega
      · omega
      · omega
      · exact hchain x hx y hy hxy
  · have ha : p ≠ 3 := by omega
    have hb : p ≠ 2 := by omega
    simp [Finset.card_insert_of_notMem, hp', h3, h2, ha, hb]
