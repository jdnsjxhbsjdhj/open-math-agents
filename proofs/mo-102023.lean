import OMAStatements.S_mo_102023

open OMA.S_mo_102023

theorem OMA.solution : type_of% @OMA.S_mo_102023.main := by
  intro m n A b
  constructor
  · rintro ⟨x, rfl⟩ y hy
    rw [← Matrix.dotProduct_transpose_mulVec, hy, dotProduct_zero]
  · intro h
    apply (LinearMap.mem_range (f := Matrix.mulVecLin A)).mp
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ b).mp
    intro f hf
    have hz := (Submodule.mem_dualAnnihilator f).mp hf
    let y : Fin m → ℚ := fun i => f (Pi.single i 1)
    have hrep (v : Fin m → ℚ) : dotProduct y v = f v := by
      calc
        dotProduct y v = ∑ i, f (Pi.single i (v i)) := by
          unfold dotProduct
          apply Finset.sum_congr rfl
          intro i _
          have hs : Pi.single i (v i) = v i • (Pi.single i 1 : Fin m → ℚ) := by
            simpa only [smul_eq_mul, mul_one] using Pi.single_smul' i (v i) (1 : ℚ)
          rw [hs, map_smul, smul_eq_mul]
          exact mul_comm _ _
        _ = f (∑ i, Pi.single i (v i)) := (map_sum f _ _).symm
        _ = f v := by rw [Finset.univ_sum_single]
    have hy : A.transpose.mulVec y = 0 := by
      funext j
      let e : Fin n → ℚ := Pi.single j 1
      have he := hz (A.mulVecLin e) (LinearMap.mem_range_self _ _)
      have hp : dotProduct e (A.transpose.mulVec y) = 0 := by
        rw [Matrix.dotProduct_transpose_mulVec, hrep]
        exact he
      simpa only [e, single_one_dotProduct, Pi.zero_apply] using hp
    rw [← hrep b]
    exact h y hy
