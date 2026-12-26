import OMAStatements.S_mo_301705

open OMA.S_mo_301705

theorem OMA.solution : type_of% @OMA.S_mo_301705.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N k b hk hb
    have hsum : (∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * (b i : ℤ)) =
        ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i * (b i : ℤ) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk))
      intro i _ hi
      have hki : k < i := by
        by_contra h
        exact hi (Finset.mem_range.mpr (by omega))
      simp [hb i hki]
    refine ⟨hsum, ?_⟩
    rw [hsum]
    calc
      _ ≤ ∑ i ∈ Finset.range (k + 1), |(-1 : ℤ) ^ i * (b i : ℤ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = _ := by simp [abs_mul, abs_pow]
  · intro n b hd hv
    have hz : ∀ i : ℕ, i ≤ 2 * n → i ≠ n → b i = 0 := by
      intro i hi hn
      by_cases h : n < i
      · exact hv i h
      · rw [← hd i hi]
        exact hv _ (by omega)
    refine ⟨hz, ?_⟩
    apply Finset.sum_eq_single n
    · intro i hi hn
      have hle := Finset.mem_range.mp hi
      simp [hz i (by omega) hn]
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  · intro n c hc
    constructor
    · intro x y j
      have hsq (s : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
        have hf : (id : ℝ → ℝ) ^ 2 = (fun t : ℝ => t ^ 2) := by
          funext t
          simp [Pi.pow_apply]
        simpa [hf] using (hasDerivAt_id s).pow 2
      have hx : deriv (fun s : ℝ => c j * (s ^ 2 - y j ^ 2)) =
          fun s : ℝ => (2 * c j) * s := by
        funext s
        rw [(((hsq s).sub_const (y j ^ 2)).const_mul (c j)).deriv]
        ring
      have hy : deriv (fun t : ℝ => c j * (x j ^ 2 - t ^ 2)) =
          fun t : ℝ => (-2 * c j) * t := by
        funext t
        rw [(((hsq t).const_sub (x j ^ 2)).const_mul (c j)).deriv]
        ring
      have hlin (a s : ℝ) : deriv (fun t : ℝ => a * t) s = a := by
        simpa using ((hasDerivAt_id s).const_mul a).deriv
      rw [hx, hy, hlin, hlin]
      exact ⟨rfl, rfl, by ring, by linarith [hc j], by linarith [hc j]⟩
    · intro x y
      constructor
      · intro h
        constructor
        · funext j
          exact (mul_eq_zero.mp (h j).1).resolve_left (by linarith [hc j])
        · funext j
          exact (mul_eq_zero.mp (h j).2).resolve_left (by linarith [hc j])
      · rintro ⟨rfl, rfl⟩ j
        simp
  · intro k C _ d h i hi z _
    exact (h i hi).elim z 0
