import OMAStatements.S_mo_369518

/- Relative Frobenius height formula in a divisor model. For a Hodge line whose local rational frames pull back by p-th powers, the weighted degree scales by p and the height jump is computed explicitly. Assumes the frame description and a finite support containing all contributions. General isogenies are outside this model. -/
theorem OMA.solution : type_of% @OMA.S_mo_369518.main := by
  intro ι M _ _ p deg ord f g hm hg h
  have powOrd (i : ι) (n : ℕ) : ord i (f i ^ n) = (n : ℤ) * ord i (f i) := by
    induction n with
    | zero =>
      have hz := hm i 1 1
      rw [one_mul] at hz
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      omega
    | succ n ih =>
      rw [pow_succ, hm, ih, Nat.cast_succ]
      ring
  have scale : h g = (p : ℤ) * h f := by
    dsimp [h]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hg, powOrd]
    ring
  rw [scale]
  ring
