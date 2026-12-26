import OMAStatements.S_mo_265579

open OMA.S_mo_265579 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_265579.main := by
  have d1 (n) (q p u₁ v₁ u₂ v₂ : Fin n → ℝ) : HasDerivAt (fun t : ℝ => canForm n (q + t • u₁) (p + t • v₁) u₂ v₂) (∑ i, v₁ i * u₂ i) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const (v₁ i)).const_add (p i)).mul_const (u₂ i)
  refine (fun h => ⟨h, ?_, ?_, ?_⟩) ?_
  · intro n q p u₁ v₁ u₂ v₂
    refine ⟨d1 .., ?_, ?_, fun h => ⟨?_, ?_⟩⟩
    · rw [(d1 ..).deriv, (d1 ..).deriv]
      exact (Finset.sum_sub_distrib ..).symm
    · unfold stdSymp
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · funext i
      simpa [stdSymp, Pi.single_apply] using h 0 (Pi.single i 1)
    · funext i
      simpa [stdSymp, Pi.single_apply] using h (Pi.single i 1) 0
  · intro k m q p u v g
    refine ⟨rfl, ?_⟩
    have e : -stdSymp (k + m) (padLeft k m g) 0 u v = ∑ i : Fin k, g i * headVec k m v i := by
      unfold stdSymp
      rw [← Finset.sum_neg_distrib, Fin.sum_univ_add]
      simp [padLeft, headVec, mul_comm]
      rfl
    rw [e]
    apply HasDerivAt.fun_sum
    intro i _
    simpa [headVec] using (((hasDerivAt_id (0:ℝ)).mul_const (headVec k m v i)).const_add (headVec k m p i)).const_mul (g i)
  · intro m q₂ p₂ u₁ v₁ u₂ v₂ dq₁ dp₁ dq₂ dp₂ dq₃ dp₃ c₁ c₂
    refine ⟨?_, ?_, by simp [pbPair], fun J A B C hJ hA hB => ⟨?_, ?_⟩, fun i j => ⟨by simp [pbPair], by simp [pbPair], by simp [pbPair, Pi.single_apply, eq_comm]⟩, (h ..).2.1⟩
    · unfold pbPair
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · unfold pbPair
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    · simp only [pbMat, transpose_sub, transpose_mul, hJ, hA, hB, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      abel
    · simp only [pbMat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
  · intro n A ξ η q p u v hA hξ hη
    refine ⟨?_, ?_, ?_⟩
    · show (A *ᵥ p) ⬝ᵥ (A *ᵥ u) = p ⬝ᵥ u
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hA, one_mulVec]
    · have e : -stdSymp n (ξ *ᵥ q) (ξ *ᵥ p) u v = v ⬝ᵥ (ξ *ᵥ q) + p ⬝ᵥ (ξ *ᵥ u) := by
        rw [dotProduct_mulVec p, ← mulVec_transpose, hξ, neg_mulVec, neg_dotProduct]
        unfold stdSymp dotProduct
        rw [Finset.sum_sub_distrib]
        ring
      rw [e]
      have : (fun t : ℝ => momMap n ξ (q + t • u) (p + t • v)) = fun t => p ⬝ᵥ (ξ *ᵥ q) + t * (v ⬝ᵥ (ξ *ᵥ q) + p ⬝ᵥ (ξ *ᵥ u)) + t^2 * (v ⬝ᵥ (ξ *ᵥ u)) := by
        funext t
        simp only [momMap, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      rw [this]
      refine ((((hasDerivAt_id (0:ℝ)).mul_const _).const_add _).add ((hasDerivAt_pow 2 (0:ℝ)).mul_const _)).congr_deriv ?_
      simp
    · have e (a b : Fin n → ℝ) : pbPair n a b (ηᵀ *ᵥ p) (η *ᵥ q) = b ⬝ᵥ (ηᵀ *ᵥ p) - a ⬝ᵥ (η *ᵥ q) :=
        Finset.sum_sub_distrib ..
      rw [e, momMap, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec]
      congr 1
      · rw [dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec]
      · rw [mulVec_transpose, ← dotProduct_mulVec]
