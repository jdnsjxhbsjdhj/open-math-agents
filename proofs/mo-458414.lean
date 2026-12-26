import OMAStatements.S_mo_458414
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458414.main := by
  intro K A _ _ _ D
  dsimp only
  have h1 : (1 : Aˣ).inv * D (1 : Aˣ).val = 0 := by simp [D.map_one_eq_zero]
  have hmul : ∀ u v : Aˣ, (u * v).inv * D (u * v).val = u.inv * D u.val + v.inv * D v.val := by
    intro u v
    change (v.inv * u.inv) * D (u.val * v.val) = u.inv * D u.val + v.inv * D v.val
    rw [D.leibniz]
    simp only [smul_eq_mul]
    calc (v.inv * u.inv) * (u.val * D v.val + v.val * D u.val)
        = (u.inv * u.val) * (v.inv * D v.val) + (v.inv * v.val) * (u.inv * D u.val) := by ring
      _ = v.inv * D v.val + u.inv * D u.val := by rw [u.inv_val, v.inv_val, one_mul, one_mul]
      _ = u.inv * D u.val + v.inv * D v.val := add_comm _ _
  refine ⟨h1, hmul, ?_, ?_, ?_⟩
  · intro u
    have h0 := hmul u u⁻¹
    rw [mul_inv_cancel, h1] at h0
    exact eq_neg_of_add_eq_zero_right h0.symm
  · intro n u
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ, hmul, ih, succ_nsmul]
  · intro u
    constructor
    · intro h0
      calc D u.val = (u.val * u.inv) * D u.val := by rw [u.val_inv, one_mul]
        _ = u.val * (u.inv * D u.val) := by ring
        _ = 0 := by rw [h0, mul_zero]
    · intro h0; rw [h0, mul_zero]
