import OMAStatements.S_mo_385186

/-!
Source: https://mathoverflow.net/questions/385186
Credit: @Kay0k1

Complex dimension one, where the normalized equation is Poisson. On the complete mean-zero Sobolev space with Dirichlet inner product and bounded forcing, prove weak existence, uniqueness and the exact energy gap. Completeness in this norm and forcing boundedness are hypotheses. No nonlinear regularity claim.
-/

open OMA.S_mo_385186

theorem OMA.solution : type_of% @OMA.S_mo_385186.main := by
  intro H _ _ _ F
  obtain ⟨u,hu⟩ := (InnerProductSpace.toDual ℝ H).surjective F
  have weak (v : H) : inner ℝ u v = F v := by rw [← hu]; rfl
  refine ⟨u, ⟨weak,?_⟩, ?_⟩
  · intro v
    rw [norm_sub_sq_real, real_inner_comm u v, ← weak v, ← weak u, real_inner_self_eq_norm_sq]
    ring
  · intro w hw
    apply (InnerProductSpace.toDual ℝ H).injective
    rw [hu]
    ext v
    exact hw.1 v
