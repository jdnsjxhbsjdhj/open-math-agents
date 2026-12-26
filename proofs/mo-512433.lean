import OMAStatements.S_mo_512433
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_512433.main := by
  intro X _ _ a b ha hb hb0 hab
  obtain ⟨n, hn⟩ := (isCompact_univ (X := X)).elim_directed_cover
    (fun n : ℕ => {x | 0 < a x + ((n : ℝ) + 1) * b x})
    (fun n => isOpen_lt continuous_const (by fun_prop))
    (by
      intro x _
      rw [Set.mem_iUnion]
      rcases (hb0 x).eq_or_lt with h | h
      · exact ⟨0, by simpa [← h] using hab x h.symm⟩
      · obtain ⟨n, hn⟩ := exists_nat_gt (-a x / b x)
        refine ⟨n, ?_⟩
        rw [div_lt_iff₀ h] at hn
        show 0 < a x + ((n : ℝ) + 1) * b x
        linarith)
    (by
      apply Monotone.directed_le
      intro m n hmn x hx
      have h1 : (m : ℝ) ≤ n := by exact_mod_cast hmn
      have h2 := mul_le_mul_of_nonneg_right h1 (hb0 x)
      change 0 < a x + ((m : ℝ) + 1) * b x at hx
      show 0 < a x + ((n : ℝ) + 1) * b x
      linarith)
  have hC : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨1, 1, one_pos, one_pos, fun x => (hX.false x).elim⟩
  · obtain ⟨x0, _, h0⟩ := (isCompact_univ (X := X)).exists_isMinOn Set.univ_nonempty
      (f := fun x => a x + ((n : ℝ) + 1) * b x) (by fun_prop)
    exact ⟨(n : ℝ) + 1, _, hC, hn (Set.mem_univ x0), fun x => h0 (Set.mem_univ x)⟩
