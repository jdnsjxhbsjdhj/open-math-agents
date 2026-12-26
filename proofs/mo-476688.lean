import OMAStatements.S_mo_476688

-- Problem: Triviality of $\unicode{1064}(T_pE ⊗ T_pE)$ for elliptic curves and Bogomolov's lemma
-- Upstream: formal-conjectures statements/mo-476688.lean:0 (declaration OMA.S_mo_476688.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_476688.main := by
  intro K V G _ _ _ _ ρ z a hz hρ ha c hc
  have ha' : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  refine ⟨(a - 1)⁻¹ • c z, fun g => ?_⟩
  have h1 := hc z g
  have h2 := hc g z
  rw [hz g, h2, hρ] at h1
  have key : (a - 1) • c g = ρ g (c z) - c z := by
    rw [sub_smul, one_smul, sub_eq_sub_iff_add_eq_add, add_comm, ← h1, add_comm]
  rw [map_smul, ← smul_sub, ← key, smul_smul, inv_mul_cancel₀ ha', one_smul]
