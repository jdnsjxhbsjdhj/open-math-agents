import OMAStatements.S_mo_224474

open OMA.S_mo_224474

theorem OMA.solution : type_of% @OMA.S_mo_224474.main := by
  intro A inst alg P w c e m d z hd he kill top
  have div : ∀ i : ℕ, e ∣ (c+e)^i - c^i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨u,hu⟩ := ih
      refine ⟨u*c + (c+e)^i, ?_⟩
      rw [pow_succ, pow_succ, mul_add e, ← mul_assoc e u, ← hu]
      ring
  obtain ⟨a,ha⟩ := div m
  rw [← he, smul_pow] at ha
  have h := congrArg P ha
  rw [map_sub, map_smul, top, kill, smul_eq_mul, sub_eq_zero] at h
  push_cast
  apply (eq_div_iff (pow_ne_zero m (Nat.cast_ne_zero.mpr hd))).2
  rw [mul_comm]
  exact h
