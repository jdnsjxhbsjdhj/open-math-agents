import OMAStatements.S_mo_101745
import Mathlib

open OMA.S_mo_101745

theorem OMA.solution : type_of% @OMA.S_mo_101745.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Relative index cocycle laws
    intro K _ n A B C
    unfold relInd
    exact ⟨by ring, by ring, by ring⟩
  · -- (2) Block-diagonal exterior cancellation
    intro K _ m n A₀ B₀ C
    have hker : ∀ M : Matrix (Fin m) (Fin m) K,
        Module.finrank K (LinearMap.ker (Matrix.fromBlocks M 0 0 C).mulVecLin) =
        Module.finrank K (LinearMap.ker M.mulVecLin) +
        Module.finrank K (LinearMap.ker C.mulVecLin) := by
      intro M
      let e : LinearMap.ker (Matrix.fromBlocks M 0 0 C).mulVecLin ≃ₗ[K]
          LinearMap.ker M.mulVecLin × LinearMap.ker C.mulVecLin :=
        { toFun := fun v =>
            (⟨v.val ∘ Sum.inl, by
              have hv := v.property
              rw [LinearMap.mem_ker] at hv ⊢
              ext i
              have := congrFun hv (Sum.inl i)
              simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks] using this⟩,
             ⟨v.val ∘ Sum.inr, by
              have hv := v.property
              rw [LinearMap.mem_ker] at hv ⊢
              ext j
              have := congrFun hv (Sum.inr j)
              simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks] using this⟩)
          invFun := fun p =>
            ⟨Sum.elim p.1.val p.2.val, by
              rw [LinearMap.mem_ker]
              ext x
              cases x with
              | inl i =>
                have hp : M.mulVec p.1.val = 0 := p.1.property
                have hpi := congrFun hp i
                simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks] using hpi
              | inr j =>
                have hp : C.mulVec p.2.val = 0 := p.2.property
                have hpj := congrFun hp j
                simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks] using hpj⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun v => by
            apply Subtype.ext; ext x; cases x <;> rfl
          right_inv := fun p => by
            apply Prod.ext <;> apply Subtype.ext <;> ext i <;> rfl }
      rw [e.finrank_eq, Module.finrank_prod]
    rw [hker A₀, hker B₀]
    push_cast
    ring
  · -- (3) Real Clifford generator relations for Cl_n
    intro n i j
    have hQ : ∀ x : Fin n → ℝ, negQuad n x = -∑ k : Fin n, x k * x k := fun x => rfl
    have hQi : negQuad n (Pi.single i (1 : ℝ)) = -1 := by
      rw [hQ, Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    constructor
    · rw [CliffordAlgebra.ι_sq_scalar, hQi]
      simp
    · intro hij
      have hQij : negQuad n (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) = -2 := by
        rw [hQ]
        have hsum : (∑ k : Fin n, (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ) : Fin n → ℝ) k *
            (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ) : Fin n → ℝ) k) =
            (∑ k : Fin n, if k = i ∨ k = j then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Pi.add_apply]
          by_cases hki : k = i
          · subst hki; simp [Pi.single_eq_of_ne hij]
          · by_cases hkj : k = j
            · subst hkj; simp [Pi.single_eq_of_ne (Ne.symm hij)]
            · simp [hki, hkj]
        rw [hsum]
        have hpair : (∑ k : Fin n, if k = i ∨ k = j then (1 : ℝ) else 0) =
            ∑ k ∈ ({i, j} : Finset (Fin n)), (1 : ℝ) := by
          rw [← Finset.sum_filter]
          congr 1; ext k; simp
        rw [hpair, Finset.sum_pair hij]
        norm_num
      have hQj : negQuad n (Pi.single j (1 : ℝ)) = -1 := by
        rw [hQ, Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hadd := CliffordAlgebra.ι_sq_scalar (negQuad n) (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
      rw [map_add, hQij] at hadd
      have hi2 := CliffordAlgebra.ι_sq_scalar (negQuad n) (Pi.single i (1 : ℝ))
      have hj2 := CliffordAlgebra.ι_sq_scalar (negQuad n) (Pi.single j (1 : ℝ))
      rw [hQi] at hi2
      rw [hQj] at hj2
      have hexp : (CliffordAlgebra.ι (negQuad n) (Pi.single i 1) +
          CliffordAlgebra.ι (negQuad n) (Pi.single j 1)) *
          (CliffordAlgebra.ι (negQuad n) (Pi.single i 1) +
          CliffordAlgebra.ι (negQuad n) (Pi.single j 1)) =
          CliffordAlgebra.ι (negQuad n) (Pi.single i 1) * CliffordAlgebra.ι (negQuad n) (Pi.single i 1) +
          (CliffordAlgebra.ι (negQuad n) (Pi.single i 1) * CliffordAlgebra.ι (negQuad n) (Pi.single j 1) +
          CliffordAlgebra.ι (negQuad n) (Pi.single j 1) * CliffordAlgebra.ι (negQuad n) (Pi.single i 1)) +
          CliffordAlgebra.ι (negQuad n) (Pi.single j 1) * CliffordAlgebra.ι (negQuad n) (Pi.single j 1) := by
        noncomm_ring
      rw [hexp, hi2, hj2] at hadd
      have hneg2 : algebraMap ℝ (CliffordAlgebra (negQuad n)) (-2) =
          algebraMap ℝ (CliffordAlgebra (negQuad n)) (-1) +
          algebraMap ℝ (CliffordAlgebra (negQuad n)) (-1) := by
        rw [← map_add]; norm_num
      rw [hneg2] at hadd
      have hsub := congrArg (fun x => x - (algebraMap ℝ (CliffordAlgebra (negQuad n)) (-1) +
          algebraMap ℝ (CliffordAlgebra (negQuad n)) (-1))) hadd
      rw [sub_self] at hsub
      have hsimp : (algebraMap ℝ (CliffordAlgebra (negQuad n)) (-1) +
          (CliffordAlgebra.ι (negQuad n) (Pi.single i 1) * CliffordAlgebra.ι (negQuad n) (Pi.single j 1) +
          CliffordAlgebra.ι (negQuad n) (Pi.single j 1) * CliffordAlgebra.ι (negQuad n) (Pi.single i 1)) +
          algebraMap ℝ (CliffordAlgebra (negQuad n)) (-1)) -
          (algebraMap ℝ (CliffordAlgebra (negQuad n)) (-1) +
          algebraMap ℝ (CliffordAlgebra (negQuad n)) (-1)) =
          CliffordAlgebra.ι (negQuad n) (Pi.single i 1) * CliffordAlgebra.ι (negQuad n) (Pi.single j 1) +
          CliffordAlgebra.ι (negQuad n) (Pi.single j 1) * CliffordAlgebra.ι (negQuad n) (Pi.single i 1) := by
        abel
      rwa [hsimp] at hsub
