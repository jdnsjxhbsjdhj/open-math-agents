import OMAStatements.S_mo_507280
import Mathlib

open OMA.S_mo_507280

theorem OMA.solution : type_of% @OMA.S_mo_507280.main := by
  have hclosed : ∀ (n : ℕ) (S : Set (Fin n → ℝ)), IsClosed (dualCone S) := fun n S => by
    have heq : dualCone S = ⋂ c ∈ S, {D : Fin n → ℝ | 0 ≤ ∑ i : Fin n, D i * c i} := by
      ext D; simp [dualCone]
    rw [heq]
    refine isClosed_biInter fun c _ => ?_
    exact isClosed_le continuous_const
      (continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const)
  have hscale : ∀ (n : ℕ) (S : Set (Fin n → ℝ)) (t : ℝ) (D : Fin n → ℝ),
      0 ≤ t → D ∈ dualCone S → (t • D) ∈ dualCone S := fun n S t D ht hD c hc => by
    have : (∑ i : Fin n, (t • D) i * c i) = t * ∑ i : Fin n, D i * c i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply, smul_eq_mul]; ring
    rw [this]
    exact mul_nonneg ht (hD c hc)
  refine ⟨?_, ?_, ?_⟩
  · intro n S T
    refine ⟨?_, hclosed n S, hscale n S, fun hST D hD c hc => hD c (hST hc)⟩
    intro D1 hD1 D2 hD2 a b ha hb _ c hc
    have : (∑ i : Fin n, (a • D1 + b • D2) i * c i) =
        a * (∑ i : Fin n, D1 i * c i) + b * (∑ i : Fin n, D2 i * c i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this]
    exact add_nonneg (mul_nonneg ha (hD1 c hc)) (mul_nonneg hb (hD2 c hc))
  · intro n m C
    refine ⟨fun D hD => Set.mem_iUnion.mpr ⟨0, hD⟩,
      isClosed_iUnion_of_finite fun i => hclosed n (C i),
      fun t D ht hD => ?_⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hD
    exact Set.mem_iUnion.mpr ⟨i, hscale n (C i) t D ht hi⟩
  · intro n C1 C2 v hv1 hv2 D ⟨hD1, hD2⟩
    have h1 : 0 ≤ ∑ i : Fin n, D i * v i := hD1 v hv1
    have h2 : 0 ≤ ∑ i : Fin n, D i * (-v) i := hD2 (-v) hv2
    have hneg : (∑ i : Fin n, D i * (-v) i) = -(∑ i : Fin n, D i * v i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp [Pi.neg_apply]
    linarith
