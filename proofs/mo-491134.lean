import OMAStatements.S_mo_491134

open OMA.S_mo_491134

theorem OMA.solution : type_of% @OMA.S_mo_491134.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X B C
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h n
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hm : x ∈ dimBase B := Set.mem_iUnion.mpr ⟨n, hx⟩
        simpa [h] using hm
      · intro h
        simp [dimBase, h]
    · constructor
      · intro h
        by_contra hn
        apply h
        apply Set.eq_univ_of_forall
        intro x
        by_contra hx
        exact hn ⟨x, fun n hm => hx (Set.mem_iUnion.mpr ⟨n, hm⟩)⟩
      · rintro ⟨x, hx⟩ h
        have hm : x ∈ dimBase B := by simp [h]
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hm
        exact hx n hn
    · intro h x hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨n, h n hn⟩
  · intro X S U B Bs E n0 hE hB s hs x hx
    exact Set.mem_iUnion.mpr ⟨n0, hB s hs (hE hx)⟩
  · intro x
    have witness : x < 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ x + 1 / (n : ℝ) < 0 := by
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (-x))
        have hx' : 0 < -x := by linarith
        have hn' : 0 < (n : ℝ) := lt_trans (div_pos zero_lt_one hx') hn
        have hnpos : 0 < n := by exact_mod_cast hn'
        refine ⟨n, hnpos, ?_⟩
        have hmul := (div_lt_iff₀ hx').mp hn
        have hdiv : 1 / (n : ℝ) < -x :=
          (div_lt_iff₀ hn').mpr (by simpa [mul_comm] using hmul)
        linarith
      · rintro ⟨n, hn, h⟩
        have hnonneg : 0 ≤ 1 / (n : ℝ) := by positivity
        linarith
    refine ⟨witness, ?_⟩
    constructor
    · intro hx n hn
      exact add_nonneg hx (by positivity)
    · intro h
      by_contra hx
      obtain ⟨n, hn, hlt⟩ := witness.mp (lt_of_not_ge hx)
      exact (not_lt_of_ge (h n hn)) hlt
  · rintro C S U dot dots ⟨c, hc⟩ h s hs
    exact ⟨c, by simpa only [h s hs c] using hc⟩
