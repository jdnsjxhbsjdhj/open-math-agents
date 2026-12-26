import OMAReductions.R_Erdos120_erdos_120_R1_H2_R3

open Filter Topology

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R1_H2_R3.H1 := by
  intro a ha ht
  have step (n k : ℕ) : ∃ j : ℕ, k < j ∧ ((n : ℝ) + 2) * a j < a k := by
    have h : Tendsto (fun j => ((n : ℝ) + 2) * a j) atTop (𝓝 0) := by
      simpa only [mul_zero] using ht.const_mul ((n : ℝ) + 2)
    exact ((eventually_gt_atTop k).and (h.eventually (gt_mem_nhds (ha k)))).exists
  choose next hnext using step
  let g : ℕ → ℕ := Nat.rec 0 next
  exact ⟨g, strictMono_nat_of_lt_succ (fun n => (hnext n (g n)).1),
    fun n => (hnext n (g n)).2⟩
