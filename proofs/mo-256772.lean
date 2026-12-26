import OMAStatements.S_mo_256772

theorem OMA.solution : type_of% @OMA.S_mo_256772.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H Vfin Vinf base Hv b loc hfin
    constructor
    · intro x
      constructor
      · intro h v
        exact h (Sum.inr v)
      · intro h v
        cases v with
        | inl v => exact hfin v x
        | inr v => exact h v
    · intro himp x h
      exact himp x (fun v => h (Sum.inr v))
  · intro x y z h
    have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    exact ⟨sq_eq_zero_iff.mp hx, sq_eq_zero_iff.mp hy, sq_eq_zero_iff.mp hz⟩
  · intro p hp
    obtain ⟨x, y, k, _, _, h⟩ := Int.exists_sq_add_sq_add_one_eq_mul p
    refine ⟨(x : ZMod p), (y : ZMod p), ?_⟩
    have hcast := congrArg (fun n : ℕ => (n : ZMod p)) h
    push_cast at hcast
    simpa using hcast
