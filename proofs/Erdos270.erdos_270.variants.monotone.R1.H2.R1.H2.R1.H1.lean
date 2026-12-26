import OMAReductions.R_Erdos270_erdos_270_variants_monotone_R1_H2_R1_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos270_erdos_270_variants_monotone_R1_H2_R1_H2_R1.H1 := by
  intro f hm hf
  let g := fun i : ℕ => ((i+1).factorial : ℝ) / ((i+1+f (i+1)).factorial : ℝ)
  have tail (n : ℕ) (hn : 2 ≤ f (n+1)) :
      Summable (fun i => g (n+i)) ∧ (∑' i, g (n+i)) ≤
        ((n+1).factorial : ℝ) / (((f (n+1)-1 : ℕ) : ℝ) * ((n+f (n+1)).factorial : ℝ)) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
    let B := fun j : ℕ => ((j+1).factorial : ℝ) /
      (((2+k-1 : ℕ) : ℝ) * ((j+(2+k)).factorial : ℝ))
    have step (j : ℕ) (hj : n ≤ j) : g j ≤ B j - B (j+1) := by
      have h : 2+k ≤ f (j+1) := hk ▸ hm (Nat.add_le_add_right hj 1)
      calc
        g j ≤ ((j+1).factorial : ℝ) / ((j+1+(2+k)).factorial : ℝ) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact_mod_cast Nat.factorial_le (Nat.add_le_add_left h _)
        _ = B j - B (j+1) := by
          unfold B
          rw [show j+1+(2+k) = j+(2+k)+1 by omega,
            Nat.factorial_succ (j+(2+k)), Nat.factorial_succ (j+1),
            show 2+k-1 = k+1 by omega]
          push_cast
          field_simp
          <;> ring
    have bound (m : ℕ) : (∑ i ∈ Finset.range m, g (n+i)) ≤ B n := by
      calc
        _ ≤ ∑ i ∈ Finset.range m, (B (n+i) - B (n+(i+1))) :=
          Finset.sum_le_sum fun i _ => step (n+i) (by omega)
        _ = B n - B (n+m) := Finset.sum_range_sub' (fun i => B (n+i)) m
        _ ≤ B n := sub_le_self _ (by unfold B; positivity)
    have hp (i : ℕ) : 0 ≤ g (n+i) := by unfold g; positivity
    rw [hk]
    exact ⟨summable_of_sum_range_le hp bound, Real.tsum_le_of_sum_range_le hp bound⟩
  obtain ⟨n,hn⟩ := (tendsto_atTop.mp hf 2).exists
  refine ⟨?_, fun m h => (tail m h).2⟩
  apply (summable_nat_add_iff n).mp
  simpa only [Nat.add_comm n] using (tail n (hn.trans (hm (Nat.le_succ n)))).1
