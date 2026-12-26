import OMAStatements.S_mo_87014

open OMA.S_mo_87014

theorem OMA.solution : type_of% @OMA.S_mo_87014.main := by
  intro R A _ _ _
  have prod (u v : Aˣ) : dlog R A (u * v) = dlog R A u + dlog R A v := by
    have cancel (x y : Aˣ) : ((x * y)⁻¹ : Aˣ).val * x.val = (y⁻¹ : Aˣ).val := by
      have h : (x * y)⁻¹ * x = y⁻¹ := by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact congrArg (fun w : Aˣ => w.val) h
    have cancel' : ((u * v)⁻¹ : Aˣ).val * v.val = (u⁻¹ : Aˣ).val := by
      rw [mul_comm u v]
      exact cancel v u
    simp only [dlog, Units.val_mul, Derivation.leibniz, smul_add, smul_smul]
    rw [cancel u v, cancel', add_comm]
  let f : Additive Aˣ →+ KaehlerDifferential R A :=
    { toFun := fun u => dlog R A u.toMul
      map_zero' := by
        change dlog R A 1 = 0
        simp [dlog, Derivation.map_one_eq_zero]
      map_add' := fun u v => prod u.toMul v.toMul }
  refine ⟨prod, f.map_zero, ?_, ?_⟩
  · intro u
    exact f.map_neg (Additive.ofMul u)
  · intro u n
    exact f.map_zsmul n (Additive.ofMul u)
