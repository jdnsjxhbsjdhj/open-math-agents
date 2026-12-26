import OMAStatements.S_arxiv_2102_02195

open Manifold ContDiff

-- V is the full locus where the m-th iterate is a local diffeomorphism; density goes up by induction,
-- pulling the closure of the previous locus back through the local homeomorphism given by g.
theorem OMA.solution : type_of% @OMA.S_arxiv_2102_02195.main := fun g _ d m l =>
  ⟨{x | IsLocalDiffeomorphAt _ _ ω g^[m] x},
    isOpen_iff_forall_mem_open.2 fun x ⟨Φ, a, h⟩ => ⟨_, fun y b => ⟨Φ, b, h⟩, Φ.open_source, a⟩,
    l.rec d fun _ i => .of_closure (d.mono (by
      intro x ⟨Φ, a, h⟩
      refine closure_mono ?_ (Φ.open_source.inter_closure
        ((Φ.toOpenPartialHomeomorph.preimage_closure _).le ⟨a, h a ▸ i (g x)⟩))
      exact fun y b => .comp _ _ ⟨Φ, b.1, h⟩ (h b.1 ▸ b.2))),
    fun x h => (h.mfderivToContinuousLinearEquiv nofun).bijective⟩
