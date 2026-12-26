import OMAStatements.S_mo_91383


theorem OMA.solution : type_of% @OMA.S_mo_91383.main := by
  intro d m i hi
  let k := min i (2*d)
  refine ⟨k/2, k%2, d-k/2-k%2, i-k, by unfold k; omega, by unfold k; omega, ?_⟩
  intro K inst x y
  have hx : i = 2*(k/2) + k%2 + (i-k) := by unfold k; omega
  have hy : 2*d+m-i = k%2 + 2*(d-k/2-k%2) + (m-(i-k)) := by unfold k; omega
  conv_lhs =>
    lhs
    rw [hx]
  rw [hy, mul_pow, ← pow_mul, ← pow_mul]
  simp only [pow_add]
  ring
