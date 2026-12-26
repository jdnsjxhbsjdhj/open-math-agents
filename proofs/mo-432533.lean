import OMAStatements.S_mo_432533

open OMA.S_mo_432533 Set Set.powersetCard in
theorem OMA.solution : type_of% @OMA.S_mo_432533.main := by
  classical
  intro F _ n d hd hnd
  refine ⟨?_, fun N U hU => ?_, ?_⟩
  · let b := Pi.basisFun F (Fin n)
    let v (s : powersetCard (Fin n) d) : Fin d → Fin n → F := b ∘ ofFinEmbEquiv.symm s
    have hv s : LinearIndependent F (v s) :=
      b.linearIndependent.comp _ (ofFinEmbEquiv.symm s).injective
    let U (s : powersetCard (Fin n) d) : Gr F n d :=
      ⟨Submodule.span F (Set.range (v s)), by rw [finrank_span_eq_card (hv s), Fintype.card_fin]⟩
    have hl (s t) (he : U s = U t) (i) (hi : i ∈ s) : i ∈ t := by
      rw [← mem_range_ofFinEmbEquiv_symm_iff_mem] at hi ⊢
      obtain ⟨j, rfl⟩ := hi
      by_contra hn
      apply b.linearIndependent.notMem_span_image hn
      rw [← Set.range_comp]
      exact (congrArg (v s j ∈ ·.1) he).mp (Submodule.subset_span (mem_range_self j))
    let E : powersetCard (Fin n) d ≃ Fin (n.choose d) :=
      Finite.equivFinOfCardEq (by rw [Set.powersetCard.card]; simp)
    exact ⟨U ∘ E.symm, Function.Injective.comp (fun s t h => Subtype.ext (Finset.ext fun i =>
      ⟨hl s t h i, hl t s h.symm i⟩)) E.symm.injective, v ∘ E.symm, fun i => ⟨hv _, rfl⟩,
      (exteriorPower.ιMulti_family_linearIndependent_ofBasis F d b).comp _ E.symm.injective⟩
  · rcases N with _ | N
    · omega
    have hb := hU .univ Finset.univ_nonempty
    have hc := Submodule.finrank_le (⨆ i ∈ Finset.univ, (U i).1)
    simp at hb hc
    omega
  · have : ∀ n d, 1 ≤ d → d < n → n ≤ n.choose d := by
      intro n
      induction n with
      | zero => omega
      | succ n ih =>
        intro d hd h
        obtain rfl | h' := eq_or_ne d n
        · simp
        · obtain _ | d := d
          · omega
          have := ih (d+1) hd (by omega)
          have := Nat.choose_pos (by omega : d ≤ n)
          rw [Nat.choose_succ_succ']
          omega
    have := this n d (by omega) hnd
    omega
