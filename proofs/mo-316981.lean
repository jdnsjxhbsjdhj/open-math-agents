import OMAStatements.S_mo_316981

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_316981
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

theorem OMA.solution : type_of% @OMA.S_mo_316981.main := by
  intro S S' X X' f g hf U i hi hU hsubset Y j
  have hd : Dense (Set.range i) :=
    (hU.preimage (pullback.snd f g).isOpenMap).mono hsubset
  have hr : Set.range i = Set.univ := by
    rw [← i.isClosedEmbedding.isClosed_range.closure_eq]
    exact dense_iff_closure_eq.mp hd
  letI : Surjective i := ⟨Set.range_eq_univ.mp hr⟩
  have hh : IsHomeomorph (pullback.fst j i) :=
    isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨(pullback.fst j i).isClosedEmbedding.isEmbedding, (pullback.fst j i).surjective⟩
  refine ⟨hh, ?_⟩
  let e := hh.homeomorph (pullback.fst j i)
  constructor
  · intro h
    exact e.surjective.denseRange.preconnectedSpace e.continuous
  · intro h
    exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
