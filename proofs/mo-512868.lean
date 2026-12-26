import OMAStatements.S_mo_512868

/-!
# Intersection cohomology of the smallest singular Grassmannian Schubert variety

Source: https://mathoverflow.net/questions/512868
Credit: @Kay0k1

The post asks how explicitly one can compute the dimensions of the intersection cohomology of the
closure of a Schubert cell of a Grassmannian indexed by a Young diagram. The closure is a union of
the cells of the subdiagrams, so its ordinary Betti numbers count subdiagrams by size, and the
intersection cohomology adds, for each subdiagram, the coefficients of a Kazhdan-Lusztig polynomial
of degree at most half of the codimension minus one. Main works out the first singular case, the
diagram (2,1) in Gr(2,4): the subdiagram counts are 1, 1, 2, 1 in degrees 0..3 (and 0 above), they
fail Poincare duality, and a correction c q at the point cell (the only cell where the degree
bound allows a nonconstant polynomial) restores duality exactly when c = 1, giving intersection
Betti numbers 1, 2, 2, 1.
Scope: one worked example by finite enumeration. The cell decomposition, the degree bound and the
duality of intersection cohomology are used as the modelling input, and the general
Lascoux-Schutzenberger rule for all diagrams is not formalized. Weak partial fit, flagged.
-/

open OMA.S_mo_512868

theorem OMA.solution : type_of% @OMA.S_mo_512868.main := by
  intro c
  have h0 : h 0 = 1 := by decide
  have h1 : h 1 = 1 := by decide
  have h2 : h 2 = 2 := by decide
  have h3 : h 3 = 1 := by decide
  refine ⟨⟨h0, h1, h2, h3, ?_⟩, by decide, ?_, ?_⟩
  · intro d hd
    unfold h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    simp only [sub, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    omega
  · constructor
    · intro hall
      have := hall 1 (by norm_num)
      simp [ih, h1, h2] at this
      linarith
    · intro hc d hd
      subst hc
      interval_cases d <;> simp [ih, h0, h1, h2, h3]
  · simp [ih, h0, h1, h2, h3]
