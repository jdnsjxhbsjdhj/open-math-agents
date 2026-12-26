import OMAStatements.S_mo_440650

theorem OMA.solution : type_of% @OMA.S_mo_440650.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A F x hx t ht _
    exact hx t ht
  · intro A F hall
    ext x
    constructor
    · intro hx t ht _
      exact hx t ht
    · intro hx t ht
      exact hx t ht (hall t ht)
  · intro σ G _ f g
    funext i
    exact mul_comm (f i) (g i)
  · refine ⟨fun x hx t ht _ => hx t ht, ?_⟩
    intro hsub
    have h1_ab : (1 : Fin 2) ∈ OMA.S_mo_440650.fAb OMA.S_mo_440650.sepFamily := by
      intro t ht hab
      rcases ht with rfl | rfl
      · exfalso
        have hcomm : ∀ a b : Equiv.Perm (Fin 3), a * b = b * a :=
          fun a b => hab.is_comm.comm a b
        have h := hcomm (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
        have h0 := congr_arg (fun p => p 0) h
        revert h0
        decide
      · trivial
    have h1_desc := hsub h1_ab
    have hs3 := h1_desc OMA.S_mo_440650.s3Torsor (Set.mem_insert _ _)
    simp [OMA.S_mo_440650.s3Torsor] at hs3
  · intro A F F' hsub
    exact ⟨fun x hx t ht => hx t (hsub ht),
           fun x hx t ht hab => hx t (hsub ht) hab⟩
