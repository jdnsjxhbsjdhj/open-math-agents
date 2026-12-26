import OMAStatements.S_mo_121984
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_121984.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α _ R _ cls h
    have h0 : cls ∅ = 0 := by
      have := h ∅ ∅ (Finset.disjoint_empty_left _)
      rw [Finset.union_empty] at this
      exact left_eq_add.mp this
    refine ⟨h0, ?_, ?_⟩
    · intro A B
      have h1 := h A (B \ A) Finset.disjoint_sdiff
      have h2 := h (B \ A) (A ∩ B) (by
        rw [Finset.disjoint_left]
        intro x hx hy
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).1)
      have e1 : A ∪ B \ A = A ∪ B := by
        ext x; simp
      have e2 : B \ A ∪ A ∩ B = B := by
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      rw [e1] at h1
      rw [e2] at h2
      rw [h1, h2]
      ring
    · intro m S hS
      have key : ∀ s : Finset (Fin m), cls (s.biUnion S) = ∑ i ∈ s, cls (S i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using h0
        | insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha, h, ih]
          rw [Finset.disjoint_biUnion_right]
          intro i hi
          exact hS a i (fun e => ha (e ▸ hi))
      exact key Finset.univ
  · intro α β _ _ R _
    refine ⟨?_, ?_⟩
    · intro A B hAB
      rw [Finset.card_union_of_disjoint hAB, Nat.cast_add]
    · intro A B
      rw [Finset.card_product, Nat.cast_mul]
  · intro R _ g x q hx
    rw [hx, ← mul_assoc, g.inv_val, one_mul]
