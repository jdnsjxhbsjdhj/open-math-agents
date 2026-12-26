import OMAStatements.S_oeis_a344185

/-!
Shorter version of the merged disproof: a(2) = 3 since X^2 + X + 1 is irreducible over GF(2)
while X^2, X^2 + 1 and X^2 + X have a root, and an irreducible polynomial with a root has degree 1.
Then a(2) = 3 = 1 + 2^1 is of the excluded product form with m = 1, k = 1.
-/

open OMA.S_oeis_a344185 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a344185.main) := by
  intro h
  have l : Nat.log2 0 = 0 ∧ Nat.log2 1 = 0 ∧ Nat.log2 2 = 1 ∧ Nat.log2 3 = 1 := by decide
  have r {p : (ZMod 2)[X]} (x) (hi : Irreducible p) (hx : p.IsRoot x) (hd : p.natDegree = 2) : False := by
    have := degree_eq_one_of_irreducible_of_root hi hx
    rw [degree_eq_natDegree hi.ne_zero, hd] at this
    exact absurd this (by decide)
  have hg : Irreducible ((X : (ZMod 2)[X]) ^ 2 + binaryPoly 3) := by
    rw [show binaryPoly 3 = X + 1 by simp +decide [binaryPoly, Finset.sum_range_succ, l, add_comm]]
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show (X ^ 2 + (X + 1) : (ZMod 2)[X]).natDegree = 2 by compute_degree!]; decide
    · intro x; simp [IsRoot]; revert x; decide
  refine h 2 (by decide) 1 1 (by decide) ((show a 2 = 3 from le_antisymm (Nat.sInf_le ⟨by decide, hg⟩)
    (le_csInf ⟨3, by decide, hg⟩ fun v ⟨hv, hi⟩ => ?_)).trans (by decide))
  by_contra! hv3
  interval_cases v <;> simp +decide [binaryPoly, Finset.sum_range_succ, l] at hi
  · exact r 0 hi (by simp) (by compute_degree!)
  · exact r 1 hi (by simp; decide) (by compute_degree!)
  · exact r 0 hi (by simp) (by compute_degree!)
