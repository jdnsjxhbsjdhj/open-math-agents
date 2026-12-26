import OMAStatements.S_mo_109521
open MvPolynomial
-- A transcendence basis v of R over Q has two distinct indices i, j by cardinality; the triple is v i, v j, v j + v i.
-- s: v i and v j + c * v i are independent, via an explicit inverse substitution (used for c = 0 and c = 1).
theorem OMA.solution : type_of% @OMA.S_mo_109521.main := by
  classical
  have ⟨ι, v, h⟩ := exists_isTranscendenceBasis' ℚ ℝ
  obtain _ | ⟨i, j, n⟩ := subsingleton_or_nontrivial ι
  · have := Algebra.cardinalMk_adjoin_le ℚ (Set.range v)
    have := h.isAlgebraic
    cases not_countable (Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin ℚ (Set.range v)) ℝ).trans (by simp_all)))
  have s {i j} (n : i ≠ j) (c : ℚ) : AlgebraicIndependent ℚ ![v i, v j + c * v i] := by
    let u := ![X i, X j + C c * X i]
    have a : aeval (fun k => if k = i then X 0 else X 1 - C c * X 0) ∘ u = X := by simp [u, funext_iff, n.symm]
    have b : aeval v ∘ u = ![v i, v j + c * v i] := by simp [u, funext_iff]
    exact b ▸ .map' (.of_comp _ (a ▸ algebraicIndependent_X (Fin 2) ℚ)) h.1
  exact ⟨_, _, _, h.1.transcendental i, h.1.transcendental j, (s n 1).transcendental 1, by simpa using s n 0, s n 1, by simpa [add_comm] using s n.symm 1, fun h => by
    have := congrArg (eval ![0, 0, 1]) (h.eq_zero_of_aeval_eq_zero (X 2 - X 1 - X 0) (by simp))
    simp at this⟩
