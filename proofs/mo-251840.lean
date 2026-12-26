import OMAStatements.S_mo_251840

open Finset in
lemma L {m n} {a b : ℕ → ℤ} (ha : ∀ i, m < i → a i = 0) (hb : ∀ j, n < j → b j = 0) :
    ∑ k ∈ range (m + n + 1), ∑ i ∈ range (k + 1), a i * b (k - i) =
      (∑ i ∈ range (m + 1), a i) * ∑ j ∈ range (n + 1), b j := by
  rw [sum_range_diag_flip _ fun i j ↦ a i * b j, sum_mul_sum]
  refine (sum_subset (by simp) ?_).symm.trans
    (sum_congr rfl fun i hi ↦ (sum_subset (by simp at hi ⊢; omega) ?_).symm)
  all_goals intro x _ _; simp_all

theorem OMA.solution : type_of% @OMA.S_mo_251840.main := by
  open Finset in
  refine ⟨?_, ?_, fun m n a b ha hb ↦ ⟨L ha hb,
    (sum_congr rfl fun k _ ↦ ?_).trans (L ?_ ?_)⟩⟩ <;> intros
  exact ⟨⟨homTensorHomEquiv ..⟩, (homTensorHomEquiv ..).finrank_eq⟩
  apply LinearMap.trace_tensorProduct'
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ by rw [mul_mul_mul_comm, ← pow_add]; simp_all
  all_goals simp [*]
