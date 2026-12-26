import OMAStatements.S_mo_491013

-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

open OMA.S_mo_491013 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491013.main) := fun h => by
  have key : ∀ τ σ : Equiv.Perm (Fin 2), ((fun _ : Fin 1 => τ 0) = σ ∘ fun _ => 0) ↔ σ = τ := by decide
  have := (h 2 1 le_rfl).1 (Fintype.linearIndependent_iff.2 fun c hc τ => by
    have h1 := congrFun (congrFun hc fun _ => τ 0) fun _ => 0
    simp only [Matrix.sum_apply, Matrix.smul_apply, P, smul_eq_mul, key, Matrix.zero_apply] at h1
    simpa using h1)
  omega
