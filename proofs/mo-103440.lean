import OMAStatements.S_mo_103440

/-!
Source: https://mathoverflow.net/questions/103440
Credit: @Kay0k1

Conditional surjectivity via the coset cover. Given positive mutually orthogonal lift classes indexed by cosets and an intersection pairing nonpositive on a hyperplane, the image is all of the ambient group. Existence of these classes and the index bound for the relevant cover are additional hypotheses, not established for general symplectic divisors.
-/

open OMA.S_mo_103440

theorem OMA.solution : type_of% @OMA.S_mo_103440.main := by
  intro H G _ _ f V _ _ B L neg c pos orth g
  by_contra hn
  have ng : g ∉ f.range := hn
  have ni : g⁻¹ ∉ f.range := fun h => ng (by simpa using f.range.inv_mem h)
  have h1 := orth 1 g (by simpa using ng)
  have h2 := orth g 1 (by simpa using ni)
  have nz : L (c 1) ≠ 0 := fun h => (pos 1).not_ge (neg _ h)
  have bad := neg (L (c 1) • c g - L (c g) • c 1) (by simp [mul_comm])
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, h1, h2, mul_zero, sub_zero, zero_sub, sub_neg_eq_add] at bad
  have hp := mul_pos (sq_pos_of_ne_zero nz) (pos g)
  have hq := mul_nonneg (sq_nonneg (L (c g))) (pos 1).le
  nlinarith
