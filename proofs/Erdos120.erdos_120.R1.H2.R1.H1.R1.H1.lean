import OMAReductions.R_Erdos120_erdos_120_R1_H2_R1_H1_R1

open Filter Topology

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R1.H1 := by
  intro a hp ht
  have step (i : ℕ) : ∃ j : ℕ, i < j ∧ 2 * a j ≤ a i := by
    obtain ⟨j, hij, hj⟩ := ((eventually_gt_atTop i).and
      (ht.eventually (gt_mem_nhds (half_pos (hp i))))).exists
    exact ⟨j, hij, by linarith⟩
  choose nextIndex hlt hdec using step
  let f : ℕ → ℕ := Nat.rec 0 (fun _ i => nextIndex i)
  exact ⟨f, strictMono_nat_of_lt_succ (fun n => hlt (f n)), fun n => hdec (f n)⟩
