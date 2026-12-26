import OMAStatements.S_mo_469399
import Mathlib

open OMA.S_mo_469399 in
theorem OMA.solution : type_of% @OMA.S_mo_469399.main := by
  refine ⟨?_, ?_⟩
  · intro k A _ _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m
      constructor
      · intro h a b c
        have h1 := congrArg Prod.snd (h (a, 0) (b, 0) (c, 0))
        simp only [defMul, mul_zero, zero_mul, zero_add, add_zero] at h1
        have h2 : a * m b c - m (a * b) c + m a (b * c) - m a b * c
            = (a * m b c + m a (b * c)) - (m a b * c + m (a * b) c) := by abel
        rw [h2, h1, sub_self]
      · intro h x y z
        have h1 := h x.1 y.1 z.1
        refine Prod.ext (mul_assoc _ _ _) ?_
        simp only [defMul, mul_add, add_mul, mul_assoc] at h1 ⊢
        rw [← sub_eq_zero, ← neg_eq_zero, ← h1]
        abel
    · intro Φ he h1
      have key : ∀ x : A × A, Φ x = (x.1, x.2 + (Φ (x.1, 0)).2) := by
        intro x
        have e : x = eps (x.2, 0) + (x.1, 0) := by simp [eps]
        have e2 : Φ x = eps (Φ (x.2, 0)) + Φ (x.1, 0) := by
          rw [← he, ← map_add, ← e]
        refine Prod.ext (h1 x) ?_
        rw [e2]
        simp [eps, h1]
      refine ⟨(LinearMap.snd k A A).comp (Φ.comp (LinearMap.inl k A A)), ?_, ?_⟩
      · intro x
        rw [key x]
        simp [shift]
      · intro D hD
        ext a
        have := congrArg Prod.snd (hD (a, 0))
        simpa [shift] using this.symm
    · intro m m' D
      constructor
      · intro h a b
        have h1 := congrArg Prod.snd (h (a, 0) (b, 0))
        simp only [defMul, shift, mul_zero, zero_mul, zero_add, add_zero] at h1
        rw [eq_sub_of_add_eq h1]
        abel
      · intro h x y
        have h1 := h x.1 y.1
        refine Prod.ext rfl ?_
        simp only [defMul, shift, mul_add, add_mul]
        rw [eq_add_of_sub_eq h1]
        abel
    · intro x
      refine ⟨LinearMap.mulLeft k x - LinearMap.mulRight k x, ?_, ?_, ?_, ?_⟩
      · intro a
        simp
      · intro a b
        simp only [LinearMap.zero_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
          LinearMap.mulRight_apply]
        noncomm_ring
      · intro y
        refine Prod.ext ?_ ?_
        · simp [defMul, shift]
        · simp [defMul, shift]
          abel
      · rw [Subalgebra.mem_center_iff]
        constructor
        · intro h b
          have := congrArg Prod.snd (h (b, 0))
          simp [shift] at this
          exact (sub_eq_zero.mp this).symm
        · intro h y
          refine Prod.ext rfl ?_
          simp [shift, h y.1]
  · intro k _
    refine ⟨?_, ?_, ?_⟩
    · exact Subalgebra.center_eq_top k k
    · intro D h
      have h1 := h 1 1
      simp at h1
      ext
      simpa using h1.symm
    · intro m _
      refine ⟨LinearMap.mulLeft k (m 1 1), ?_⟩
      intro a b
      have : m a b = a * (b * m 1 1) := by
        have e : m (a • (1:k)) (b • (1:k)) = a * (b * m 1 1) := by
          rw [LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul]
        simpa using e
      rw [this]
      simp only [LinearMap.zero_apply, LinearMap.mulLeft_apply]
      ring
