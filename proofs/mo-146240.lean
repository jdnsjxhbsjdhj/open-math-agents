import OMAStatements.S_mo_146240

/-!
Source: https://mathoverflow.net/questions/146240
Credit: @Kay0k1

Weighted monomial basis model for the polynomial homology presentations of BU(n) and loop SU(n). In weight n the BU basis is exactly the loop basis plus one monomial, and in lower weights they agree. Homology presentations and Thom isomorphisms are external. No spectrum equivalence or bud construction is formalized.
-/

open OMA.S_mo_146240

theorem OMA.solution : type_of% @OMA.S_mo_146240.main := by
  intro n k hk
  refine ⟨?_, fun h => by simpa [gen] using h.1 n le_rfl⟩
  ext a
  constructor
  · rintro ⟨supp, sum⟩
    rw [Finset.sum_range_succ] at sum
    by_cases h : a n = 0
    · left
      refine ⟨fun i hi => ?_, by simpa [h] using sum⟩
      rcases hi.eq_or_lt with rfl | lt
      · exact h
      · exact supp i lt
    · have low := Nat.mul_le_mul_left (n+1) (show 1 ≤ a n by omega)
      have one : a n = 1 := by
        by_contra hn
        have big := Nat.mul_le_mul_left (n+1) (show 2 ≤ a n by omega)
        omega
      rw [one, mul_one] at sum
      right
      refine ⟨by omega, ?_⟩
      funext i
      unfold gen
      split
      · subst i; exact one
      · by_cases hi : i < n
        · have le := Finset.single_le_sum (f := fun j => (j+1) * a j)
            (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
          exact (Nat.mul_eq_zero.mp (show (i+1) * a i = 0 by omega)).resolve_left (by omega)
        · exact supp i (by omega)
  · rintro (⟨supp, sum⟩ | ⟨rfl, rfl⟩)
    · exact ⟨fun i hi => supp i (by omega), by
        rw [Finset.sum_range_succ, supp n le_rfl, sum, mul_zero, add_zero]⟩
    · refine ⟨fun i hi => if_neg (by omega), ?_⟩
      rw [Finset.sum_range_succ, Finset.sum_eq_zero]
      · simp [gen]
      · intro i hi
        simp [gen, (Finset.mem_range.mp hi).ne]
