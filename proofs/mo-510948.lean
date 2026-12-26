import OMAStatements.S_mo_510948

/-!
Source: https://mathoverflow.net/questions/510948
Credit: @Kay0k1

Conditional finite Adams filtration criterion for the isotropic MBP question. If the homology kernel is in filtration one of a multiplicative endomorphism filtration vanishing at N, all N-fold composites of invisible self maps vanish. Existence of this filtration is open here.
-/

-- Shorter proof by KoaOkano.
theorem OMA.solution : type_of% @OMA.S_mo_510948.main := by
  intro R S _ _ h F N h0 h1 hm hz
  have s (l : List R) (hl : ∀ x ∈ l, h x = 0) : l.prod ∈ F l.length := by
    induction l with
    | nil => exact h0
    | cons a l ih =>
      simp at hl
      rw [List.length_cons, add_comm]
      exact hm _ _ _ _ (h1 _ hl.1) (ih hl.2)
  have v (l : List R) (hn : l.length = N) (hl : ∀ x ∈ l, h x = 0) := hz _ (hn ▸ s l hl)
  refine ⟨v,fun x hx => ?_⟩
  simpa using v (List.replicate N x) (by simp)
    (by simp [List.mem_replicate]; grind)
