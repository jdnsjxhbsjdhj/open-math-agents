import OMAReductions.R_mo_306760_R1_H2_R1_H2_R1

open OMA.S_mo_306760

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem table : ∀ i : Fin 300,
    3 * nonunitaryDivisorSum (i.val+1) = 2 * (i.val+1) → (i.val + 1) % 2 = 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_306760_R1_H2_R1_H2_R1.H1 := by
  intro m hl hu hodd _ _ he
  have h := table ⟨m-1, by omega⟩
  change 3 * nonunitaryDivisorSum (m-1+1) = 2 * (m-1+1) → (m-1+1) % 2 = 0 at h
  rw [Nat.sub_add_cancel hl] at h
  have h2 := h he
  rcases hodd with ⟨k, rfl⟩
  omega
