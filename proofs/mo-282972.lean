import OMAStatements.S_mo_282972

theorem OMA.solution : type_of% @OMA.S_mo_282972.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R M _ _ _ p F V hFV hVF n
    have power (A B : Module.End R M) (h : A * B = p • 1) :
        ∀ k : ℕ, A ^ k * B ^ k = p ^ k • 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          A ^ (k + 1) * B ^ (k + 1) =
              A ^ k * (A * B) * B ^ k := by
                rw [pow_succ A, pow_succ' B]
                simp only [mul_assoc]
          _ = p • (A ^ k * B ^ k) := by
                rw [h, mul_smul_comm, smul_mul_assoc, mul_one]
          _ = p ^ (k + 1) • 1 := by
                rw [ih, pow_succ', mul_smul]
    exact ⟨power F V hFV n, power V F hVF n⟩
  · intro R M _ _ _ p F V hFV hVF hp
    have apply_product (A B : Module.End R M) (h : A * B = p • 1)
        (x : M) : A (B x) = p • x := by
      simpa using congrArg (fun f : Module.End R M => f x) h
    have injective (A B : Module.End R M) (h : A * B = p • 1) :
        Function.Injective B := by
      intro x y hxy
      apply sub_eq_zero.mp
      apply hp
      rw [← apply_product A B h, map_sub, hxy, sub_self, map_zero]
    exact ⟨injective V F hVF, injective F V hFV, fun x =>
      ⟨⟨V x, apply_product F V hFV x⟩, ⟨F x, apply_product V F hVF x⟩⟩⟩
  · intro R M _ _ _ p F V hFV hVF N x
    constructor
    · rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨x, by simpa using (congrArg (fun f : Module.End R M => f x) hFV).symm⟩
    · rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨x, by simpa using (congrArg (fun f : Module.End R M => f x) hVF).symm⟩
