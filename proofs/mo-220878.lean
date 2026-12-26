import OMAStatements.S_mo_220878

/-!
Source: https://mathoverflow.net/questions/220878
Credit: @Kay0k1

Conditional Weil formula on a normalized Lefschetz string. From star exchanging raising and lowering, the sl2 lowering coefficients and the primitive endpoint value, derive all factorial coefficients. The quaternionic geometric identities are assumptions.
-/

open OMA.S_mo_220878

theorem OMA.solution : type_of% @OMA.S_mo_220878.main := by
  intro V _ _ m u v star lower h0 hs hl i
  induction i with
  | zero => simpa using h0
  | succ i ih =>
    intro hi
    let j := m - (i+1)
    have hj : j < m := by omega
    have h := congrArg lower (ih (by omega))
    rw [map_smul, map_smul, show m-i = j+1 by omega, hl j hj,
      show m-j = i+1 by omega, Nat.factorial_succ] at h
    rw [hs i hi, Nat.factorial_succ]
    apply (smul_right_injective V (show (↑(j+1) : ℚ) ≠ 0 by positivity))
    change (↑(j+1) : ℚ) • ((j.factorial : ℚ) • _) = _ 
    rw [← Nat.cast_smul_eq_nsmul ℚ] at h
    push_cast at h ⊢
    simp only [smul_smul] at h ⊢
    convert h using 2 <;> ring
