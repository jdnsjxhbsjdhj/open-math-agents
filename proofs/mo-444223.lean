import OMAStatements.S_mo_444223

/-!
Source: https://mathoverflow.net/questions/444223
Credit: @Kay0k1

Stalk of the relative characteristic at a node: for the diagonal map from N to N plus N (log t to log x plus log y), the difference map (a, b) to a - b onto the integers is surjective and two elements have the same difference exactly when they agree after adding diagonal elements. So the quotient monoid of N plus N by the diagonal is the group of integers, giving the skyscraper Z at each node. Caveat: monoid-level computation only; sheaf-theoretic global sections over a general base and the gluing along the family are not formalized.
-/

theorem OMA.solution : type_of% @OMA.S_mo_444223.main := by
  constructor
  · intro z
    exact ⟨z.toNat, (-z).toNat, by omega⟩
  · intro a b c d
    constructor
    · intro h
      exact ⟨c, a, by omega, by omega⟩
    · rintro ⟨m, n, h1, h2⟩
      omega
