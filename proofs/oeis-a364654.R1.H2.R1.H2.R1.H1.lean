import OMAReductions.R_oeis_a364654_R1_H2_R1_H2_R1

-- Credit: @wholien
-- The first positive gap between consecutive seventh powers above 1 is 127.
private theorem gap (x y : ℤ) (h : x ^ 7 + y ^ 7 = 29) : x ≤ 1 := by
  have odd : Odd 7 := by decide
  have hy : -y < x := odd.pow_lt_pow.mp (by rw [odd.neg_pow]; omega)
  have hle := odd.pow_le_pow.mpr (show 1 - x ≤ y by omega)
  by_contra! hx
  let z := x - 2
  have hz : 0 ≤ z := by dsimp [z]; omega
  have hgap : 127 ≤ x ^ 7 + (1 - x) ^ 7 := by
    rw [show x = z + 2 by dsimp [z]; ring]
    apply sub_nonneg.mp
    ring_nf
    positivity
  omega

theorem OMA.solution : OMA.R_oeis_a364654_R1_H2_R1_H2_R1.H1 := by
  intro t lo hi hd h43 h49 ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h43 h49
  have : t = 29 := by omega
  subst t
  obtain ⟨x, y, h⟩ := ht
  have eq : x ^ 7 + y ^ 7 = 29 := h.symm
  have odd : Odd 7 := by decide
  have hx := odd.pow_le_pow.mpr (gap x y eq)
  have hy := odd.pow_le_pow.mpr (gap y x (by rwa [add_comm]))
  omega
