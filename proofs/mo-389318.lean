import OMAStatements.S_mo_389318

open OMA.S_mo_389318

theorem OMA.solution : type_of% @OMA.S_mo_389318.main := by
  intro A R _ _ _ e f u v hef huv hvu
  have vanish : ∀ ε : A →+* R, ε e = 0 ∧ ε f = 0 := by
    intro ε
    have eq : ε e = ε f := by rw [← huv, ← hvu, map_mul, map_mul, mul_comm]
    have h : ε e * ε f = 0 := by rw [← map_mul, hef, map_zero]
    rw [eq] at h
    have hf := (mul_eq_zero.mp h).elim id id
    exact ⟨eq.trans hf, hf⟩
  refine ⟨vanish, fun h => ⟨fun ε => ?_⟩⟩
  have q := congrArg ε h
  rw [map_add, map_one, (vanish ε).1, (vanish ε).2, zero_add] at q
  exact zero_ne_one q
