import OMAStatements.S_mo_425683

private theorem contract {I R : Type} [Fintype I] [DecidableEq I] [Ring R]
    (x : I → R) (a b : I → I → R)
    (h : ∀ i j, ∑ k, a i k * b k j = if i = j then 1 else 0) (j : I) :
    ∑ k, (∑ i, x i * a i k) * b k j = x j := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, h]

theorem OMA.solution : type_of% @OMA.S_mo_425683.main := by
  intro K H T I _ _ _ _ _ _ _ D l r P e c d pd pl pr cd dc dd ed x
  constructor
  · intro hx
    have eq (j) : ∑ i, x i * c i j = algebraMap K H (e (x j)) := by
      simpa only [map_sum, map_mul, pd, pl, pr] using congrArg P (hx j)
    refine ⟨fun i => e (x i), ?_, ?_⟩
    · intro j
      simp only [← eq]
      exact (contract x c d cd j).symm
    · intro a ha
      funext j
      have t := congrArg e (ha j)
      simpa [map_sum, ed, AlgHom.commutes, Algebra.algebraMap_self_apply] using t.symm
  · rintro ⟨a,ha,_⟩ j
    have row (i : I) : ∑ k, D (d i k) * l (c k j) = r (d i j) := by
      simp only [dd]
      apply contract (fun k => r (d i k)) (fun u v => l (d u v)) (fun u v => l (c u v)) _ j
      intro u v
      simp only [← map_mul, ← map_sum, dc]
      split <;> simp
    simp only [ha, map_sum, map_mul, AlgHom.commutes, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, row]
