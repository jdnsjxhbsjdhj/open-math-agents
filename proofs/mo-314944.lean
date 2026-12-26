import OMAStatements.S_mo_314944

/-!
Source: https://mathoverflow.net/questions/314944
Credit: @Kay0k1

Conditional criterion for integral linear independence in an abelian
group such as the homology cobordism group. Triangular additive detectors
with arbitrary nonzero integral diagonal suffice even for an infinite
sequence. The proof isolates the largest supported index. No geometric
detectors or independent homology spheres are constructed.
-/

theorem OMA.solution : type_of% @OMA.S_mo_314944.main := by
  intro G inst x f low diag s c rel j hj
  by_contra hn
  let t := s.filter fun k => c k ≠ 0
  have ht : t.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hn⟩⟩
  let i := t.max' ht
  have hi : i ∈ t := Finset.max'_mem t ht
  obtain ⟨his,hic⟩ := Finset.mem_filter.mp hi
  have eq := congrArg (f i) rel
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i his] at eq
  · rw [map_zsmul, zsmul_eq_mul] at eq
    exact (mul_ne_zero hic (diag i)) eq
  · intro k hk hki
    by_cases hc : c k = 0
    · simp [hc]
    have hle : k ≤ i := Finset.le_max' t k (Finset.mem_filter.mpr ⟨hk,hc⟩)
    rw [map_zsmul, low i k (lt_of_le_of_ne hle hki), smul_zero]
