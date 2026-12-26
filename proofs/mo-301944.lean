import OMAStatements.S_mo_301944

theorem OMA.solution : type_of% @OMA.S_mo_301944.main := by
  refine ⟨?_, ?_⟩
  · intro g a b r _ _ s d
    dsimp [d,s]
    constructor
    · ring
    constructor <;> ring
  · intro K V _ _ _ _
    unfold OMA.S_mo_301944.cotSymp
    refine ⟨fun x => sub_self _, fun x y => (neg_sub _ _).symm, ?_, ?_⟩
    · intro x hx
      apply Prod.ext
      · change x.1 = 0
        apply (Module.evalEquiv K V).injective
        rw [map_zero]
        ext f
        change f x.1 = 0
        simpa using hx (0,f)
      · change x.2 = 0
        ext v
        simpa using hx (v,0)
    · rw [Module.finrank_prod, Subspace.dual_finrank_eq, two_mul]
