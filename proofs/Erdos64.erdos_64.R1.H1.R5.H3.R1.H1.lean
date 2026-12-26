import OMAReductions.R_Erdos64_erdos_64_R1_H1_R5_H3_R1

open SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R5_H3_R1.H1 := by
  classical
  intro V G _ _ n
  refine ⟨univ.sigma (fun v => G.finsetWalkLength n v v), ?_, ?_⟩
  · intro p hp
    exact mem_finsetWalkLength_iff.mp (mem_sigma.mp hp).2
  intro S
  let A := Matrix.of fun x y : V => if G.Adj x y ∧ y ∈ S then (1 : ℤ) else 0
  have entry (u v : V) : (A ^ n) u v =
      ∑ p ∈ G.finsetWalkLength n u v, if p.support.tail.toFinset ⊆ S then (1 : ℤ) else 0 := by
    induction n generalizing u with
    | zero =>
      obtain rfl | h := eq_or_ne u v
      · rw [finsetWalkLength, dif_pos rfl, sum_singleton]
        simp
      · simp [finsetWalkLength, Matrix.one_apply, h]
    | succ n ih =>
      rw [pow_succ', Matrix.mul_apply, finsetWalkLength, sum_biUnion]
      · let f := fun w : V => if w ∈ S then (A ^ n) w v else 0
        trans ∑ w ∈ G.neighborFinset u, f w
        · rw [neighborFinset_eq_filter, sum_filter]
          apply sum_congr rfl
          intro w _
          by_cases a : G.Adj u w <;> by_cases b : w ∈ S <;> simp [A, f, a, b]
        rw [neighborFinset_def]
        trans ∑ w : G.neighborSet u, f w
        · apply Finset.sum_toFinset_eq_subtype
        apply sum_congr rfl
        intro w _
        dsimp only [f]
        rw [ih, sum_map, ite_sum_zero]
        apply sum_congr rfl
        intro p _
        change _ = (if p.support.toFinset ⊆ S then (1 : ℤ) else 0)
        conv_rhs => rw [p.support_eq_cons, List.toFinset_cons]
        by_cases h : (w : V) ∈ S <;> simp [insert_subset_iff, h]
      · rintro ⟨x, hx⟩ - ⟨y, hy⟩ - hxy
        rw [Function.onFun, disjoint_iff_inf_le]
        intro p hp
        simp only [inf_eq_inter, mem_inter, mem_map] at hp
        obtain ⟨⟨px, _, rfl⟩, ⟨py, _, hp⟩⟩ := hp
        cases hp
        simp at hxy
  rw [Matrix.trace, sum_sigma]
  apply sum_congr rfl
  intro v _
  exact entry v v
