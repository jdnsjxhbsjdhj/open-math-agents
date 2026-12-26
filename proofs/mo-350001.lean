import OMAStatements.S_mo_350001

/-!
Source: https://mathoverflow.net/questions/350001
Credit: @Kay0k1

Core mechanism behind braid/knot invariants from a braided monoidal category: the Yang-Baxter (hexagon-derived) relation for the braiding, and naturality of the double braiding b_{Y,X} o b_{X,Y} (the monodromy), which is the natural automorphism of the tensor product that the question compares with the identity. Scope: strict 1-categorical braided case only; the dg / E_2 version with quasi-isomorphisms as braidings is not formalized.
-/

theorem OMA.solution : type_of% @OMA.S_mo_350001.main := by
  intro C _ _ _ X Y Z
  refine ⟨CategoryTheory.BraidedCategory.yang_baxter X Y Z, ?_⟩
  intro X' Y' f g
  rw [← CategoryTheory.Category.assoc,
    CategoryTheory.BraidedCategory.braiding_naturality,
    CategoryTheory.Category.assoc,
    CategoryTheory.BraidedCategory.braiding_naturality,
    CategoryTheory.Category.assoc]
