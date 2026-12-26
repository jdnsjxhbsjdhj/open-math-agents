import OMAStatements.S_mo_451698

/-!
Source: https://mathoverflow.net/questions/451698
Credit: @Kay0k1

Adjunction criterion for non-triviality of the natural morphism: for an adjoint pair L, R between categories with zero morphisms, L preserving zero morphisms (for instance the restriction functor from Ku(X) to Ku(Y) and its right adjoint pr after pushforward), the unit E to R L E is nonzero whenever L E is not a zero object. Proved from the triangle identity. Caveat: abstract categorical statement; the Gushel-Mukai geometry, the existence of the adjoint and the non-vanishing of the restricted object are inputs.
-/

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_451698.main := by
  intro C D _ _ _ _ L R _ adj X hne h0
  apply hne
  rw [Limits.IsZero.iff_id_eq_zero]
  have := adj.left_triangle_components X
  rw [h0, L.map_zero, Limits.zero_comp] at this
  exact this.symm
