import OMAStatements.S_mo_353782

open Set Filter Topology

-- One helper: a function locally constant on K near x has zero relative derivative there.
theorem OMA.solution : type_of% @OMA.S_mo_353782.main := by
  intro ι K φ ψ V hacc hfin hsum hd hV
  have L {f : ℝ → ℝ} {x c f' U} (hx : x ∈ K) (h : HasDerivWithinAt f f' K x) (ho : IsOpen U) (hu : x ∈ U)
      (he : ∀ y ∈ U ∩ K, f y = c) : f' = 0 :=
    (hacc x hx).uniqueDiffWithinAt.eq_deriv K h
      ((hasDerivWithinAt_const x K c).congr_of_eventuallyEq_of_mem (mem_nhdsWithin.2 ⟨U, ho, hu, he⟩) hx)
  refine ⟨fun x hx => ?_, fun i x hx => hV i ⟨closure_minimal (fun x hx => ?_) isClosed_closure hx.1, hx.2⟩⟩
  · obtain ⟨s, U, ho, hu, hz⟩ := hfin x hx
    rw [tsum_eq_sum fun i hi => L hx (hd i x hx) ho hu (hz i hi)]
    exact L hx (HasDerivWithinAt.fun_sum fun i _ => hd i x hx) ho hu fun y hy =>
      (tsum_eq_sum (s := s) fun i hi => hz i hi y hy).symm.trans (hsum y hy.2)
  · by_contra hn
    exact hx.2 (L hx.1 (hd i x hx.1) isClosed_closure.isOpen_compl hn fun y hy =>
      not_not.1 fun h => hy.1 (subset_closure ⟨hy.2, h⟩))
