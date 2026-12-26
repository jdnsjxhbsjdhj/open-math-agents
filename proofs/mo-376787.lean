import OMAStatements.S_mo_376787

/-!
Source: https://mathoverflow.net/questions/376787
Credit: @Kay0k1

Naturality criterion for a one-object group category: twists acting by automorphisms are naturally isomorphic exactly when their discrepancy is inner. In the abelian case distinct actions obstruct naturality despite identical objects. Not a Fukaya construction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_376787.main := by
  intro G _ F H
  constructor
  · rintro ⟨u,h⟩
    refine ⟨u, fun x => ?_⟩
    have e := h (F.symm x)
    rw [F.apply_symm_apply] at e
    rw [e]
    group
  · rintro ⟨u,h⟩
    refine ⟨u, fun g => ?_⟩
    have e := h (F g)
    rw [F.symm_apply_apply] at e
    rw [e]
    group
