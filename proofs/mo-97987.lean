import OMAStatements.S_mo_97987

open OMA.S_mo_97987 Polynomial

namespace OMA.S_mo_97987

private lemma finrank_quot_monomial (K : Type*) [Field K] (k : ℕ) (c : K) (hc : c ≠ 0) :
    Module.finrank K (Polynomial K ⧸ Ideal.span {C c * X ^ k}) = k := by
  have hspan : Ideal.span {C c * X ^ k} = Ideal.span {(X : Polynomial K) ^ k} := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mul_mem_left _ (C c) (Ideal.subset_span (Set.mem_singleton ((X : Polynomial K) ^ k)))
    · rw [Ideal.span_singleton_le_iff_mem]
      have h : (X : Polynomial K) ^ k = C c⁻¹ * (C c * X ^ k) := by
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      have hmem : C c⁻¹ * (C c * X ^ k) ∈ Ideal.span {C c * (X : Polynomial K) ^ k} :=
        Ideal.mul_mem_left _ (C c⁻¹) (Ideal.subset_span (Set.mem_singleton _))
      rwa [← h] at hmem
  rw [hspan]
  have hmonic : ((X : Polynomial K) ^ k).Monic := monic_X_pow k
  have hdeg : ((X : Polynomial K) ^ k).natDegree = k := natDegree_X_pow k
  let hpb := (AdjoinRoot.powerBasis' hmonic)
  change Module.finrank K (AdjoinRoot ((X : Polynomial K) ^ k)) = k
  rw [hpb.finrank, AdjoinRoot.powerBasis'_dim hmonic, hdeg]

end OMA.S_mo_97987

theorem OMA.solution : type_of% @OMA.S_mo_97987.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ δ r G₀ hr hle hmilnor
    dsimp only
    constructor <;> omega
  · intro μ δ r hr hle hmilnor
    dsimp only
    constructor <;> omega
  · intro μ δ r hr hmilnor
    omega
  · simp [akMu, akBranches, akDelta, akGenus]
  · intro k hk
    unfold akMu akBranches akDelta akGenus
    have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hcases with heven | hodd
    · have hgcd : Nat.gcd 2 (k + 1) = 1 := by
        rw [Nat.gcd_rec]
        have h : (k + 1) % 2 = 1 := by omega
        rw [h]
        norm_num
      rw [hgcd]
      refine ⟨by omega, by omega, by omega, by omega⟩
    · have hgcd : Nat.gcd 2 (k + 1) = 2 := by
        have h : 2 ∣ (k + 1) := by omega
        exact Nat.gcd_eq_left h
      rw [hgcd]
      refine ⟨by omega, by omega, by omega, by omega⟩
  · intro K _ k hk
    have hneg : (-(k + 1 : K)) ≠ 0 := neg_ne_zero.mpr hk
    exact finrank_quot_monomial K k (-(k + 1 : K)) hneg
