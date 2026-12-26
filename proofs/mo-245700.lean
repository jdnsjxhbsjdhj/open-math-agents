import OMAStatements.S_mo_245700
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_245700.main := by
  intro n hn m M hm hsym hnn hrow
  have key : ∀ x : Fin n → ℚ, OMA.S_mo_245700.quadForm M x = -(1 / 2 : ℚ) * ∑ i : Fin n,
      ∑ j : Fin n, M i j * m i * m j * (x i / m i - x j / m j) ^ 2 := by
    intro x
    have hA : ∑ i, ∑ j, M i j * m j * (x i ^ 2 / m i) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      rw [← Finset.sum_mul, hrow i, zero_mul]
    have hB : ∑ i, ∑ j, M i j * m i * (x j ^ 2 / m j) = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro j _
      rw [← Finset.sum_mul]
      have : ∑ i, M i j * m i = 0 := by
        rw [Finset.sum_congr rfl (fun i _ => by rw [hsym i j])]
        exact hrow j
      rw [this, zero_mul]
    have hterm : ∀ i j, M i j * m i * m j * (x i / m i - x j / m j) ^ 2
        = M i j * m j * (x i ^ 2 / m i) + M i j * m i * (x j ^ 2 / m j)
          - 2 * (x i * M i j * x j) := by
      intro i j
      have := (hm i).ne'
      have := (hm j).ne'
      field_simp
      ring
    have hs : ∑ i, ∑ j, M i j * m i * m j * (x i / m i - x j / m j) ^ 2
        = ∑ i, ∑ j, M i j * m j * (x i ^ 2 / m i) + ∑ i, ∑ j, M i j * m i * (x j ^ 2 / m j)
          - 2 * OMA.S_mo_245700.quadForm M x := by
      unfold OMA.S_mo_245700.quadForm
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hs, hA, hB]; ring
  refine ⟨key, ?_, ?_⟩
  · intro x
    rw [key]
    have : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
          M i j * m i * m j * (x i / m i - x j / m j) ^ 2 := by
      apply Finset.sum_nonneg; intro i _
      apply Finset.sum_nonneg; intro j _
      by_cases h : i = j
      · subst h; simp
      · exact mul_nonneg (mul_nonneg (mul_nonneg (hnn i j h) (hm i).le) (hm j).le) (sq_nonneg _)
    linarith
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro h
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h
    obtain ⟨a, ha⟩ := h
    have h0 := congrFun ha ⟨0, by omega⟩
    have h1 := congrFun ha ⟨1, by omega⟩
    simp at h0 h1
    have := hm ⟨1, by omega⟩
    rcases h1 with h1 | h1
    · simp [h1] at h0
    · linarith
