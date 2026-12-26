import OMAStatements.S_mo_277500

/-!
Source: https://mathoverflow.net/questions/277500
Credit: @Kay0k1

Degree zero comparison for local systems: for a group acting on an abelian group G by automorphisms, an element is invariant exactly when it is the image of 1 under a unique equivariant homomorphism from the trivial module Z. So Hom over the group ring from Z to G is the invariants, which are the global sections of the associated local system. Higher degrees, the cellular chain complex of the universal cover and conditions on the space are not proved.
-/

theorem OMA.solution : type_of% @OMA.S_mo_277500.main := by
  intro π G _ _ _ x
  constructor
  · intro hx
    refine ⟨zmultiplesHom G x, ⟨by simp, ?_⟩, ?_⟩
    · intro g n
      simp only [zmultiplesHom_apply]
      rw [smul_comm, hx]
    · rintro f ⟨hf, -⟩
      ext
      simp [hf]
  · rintro ⟨f, ⟨hf, hinv⟩, -⟩ g
    rw [← hf]
    exact hinv g 1
