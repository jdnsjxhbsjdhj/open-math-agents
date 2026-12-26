import OMAStatements.S_mo_427107

open OMA.S_mo_427107

-- simp turns the quotient condition into cycles G ≤ triangleSpan G; the reverse inclusion is checked on generators.
theorem OMA.solution : type_of% @OMA.S_mo_427107.main := fun G => by
  simp [cliqueH1, Submodule.Quotient.subsingleton_iff]
  exact ⟨(·.ge), le_antisymm (Submodule.span_le.2 fun z ⟨a, b, c, p, q, r, e⟩ => by
    constructor <;> simp [e, triangleBoundary, signedEdge, vertexDelta, Finset.sum_add_distrib] <;> grind [G.adj_comm])⟩
