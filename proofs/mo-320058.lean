import OMAStatements.S_mo_320058
-- ID: mo-320058
-- UTC: 2026-12-25T11:06:40Z
-- SHA: 9a623f9a7cc7bac9b732ea8d383610a781163ce7
-- Model: GPT-6
open OMA.S_mo_320058
open MvPolynomial Finset
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_320058.main := by
  classical
  intro k
  let E := esymm (Fin k) (ZMod 2)
  have tw : twistedEuler k = ∑ j ∈ range (k+1),
      Polynomial.C (E j) * Polynomial.X ^ (k-j) := by
    simpa only [E, twistedEuler, Fintype.card_fin] using prod_C_add_X_eq_sum_esymm (ZMod 2) (Fin k)
  have we (j : ℕ) (hj : j ≤ k) : wEuler k j = E j := by
    simpa only [E, wEuler, twistedEuler, Fintype.card_fin, Nat.sub_sub_self hj] using
      prod_X_add_C_coeff (ZMod 2) (Fin k) (k-j) (by simp)
  have es : (∏ i : Fin k, (1 + (X i : H k))) = ∑ j ∈ range (k+1), E j := by
    have h := congrArg (Polynomial.eval (1 : H k)) tw
    simpa [twistedEuler, Polynomial.eval_prod, Polynomial.eval_finsetSum] using h
  have ts : totalSq k (euler k) = ∑ j ∈ range (k+1), euler k * E j := by
    rw [← Finset.mul_sum, ← es]
    unfold euler
    rw [map_prod, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    simp [totalSq, mul_add, pow_two]
  have hp (s : Finset (Fin k)) : IsHomogeneous (∏ i ∈ s, (X i : H k)) s.card := by
    simpa using IsHomogeneous.prod s (fun i => (X i : H k)) (fun _ => 1)
      (fun i _ => isHomogeneous_X _ i)
  have he : IsHomogeneous (euler k) k := by simpa [euler] using hp univ
  have hom (j : ℕ) : IsHomogeneous (euler k * E j) (k+j) := by
    apply he.mul
    unfold E esymm
    apply IsHomogeneous.sum
    intro s hs
    exact (mem_powersetCard.mp hs).2 ▸ hp s
  have form (j : ℕ) : sq k k j (euler k) = if j ≤ k then euler k * E j else 0 := by
    unfold OMA.S_mo_320058.sq
    rw [ts, map_sum]
    simp_rw [fun i => homogeneousComponent_of_mem (m := k+j) (hom i), Nat.add_left_cancel_iff]
    simp
  have ne : euler k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero i
  refine ⟨?_, we, ?_, ?_, ?_⟩
  · intro j hj w
    rw [IsThomClass, form, if_pos hj, we j hj, mul_right_inj' ne, eq_comm]
  · intro j hj
    rw [form, if_neg (not_le.mpr hj)]
  · rw [tw, Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [form, if_pos (Nat.le_of_lt_succ (mem_range.mp hj)), map_mul, mul_assoc]
  · intro S j hj h
    rw [we j hj]
    unfold E esymm
    rw [map_sum]
    apply sum_eq_zero
    intro t ht
    have nd : ¬ Disjoint t S := by
      intro hd
      have hb := card_le_univ (t ∪ S)
      rw [card_union_of_disjoint hd, (mem_powersetCard.mp ht).2, Fintype.card_fin] at hb
      exact h.not_ge hb
    obtain ⟨i,hi,hiS⟩ := Finset.not_disjoint_iff.mp nd
    rw [map_prod]
    exact Finset.prod_eq_zero hi (by simp [hiS])

