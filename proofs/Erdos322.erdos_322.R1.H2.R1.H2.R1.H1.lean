import OMAReductions.R_Erdos322_erdos_322_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos322_erdos_322_R1_H2_R1_H2_R1.H1 := by
  intro k B n hk
  unfold Erdos322.representationCount
  let S := (Finset.univ : Finset (Fin k → Fin B)).filter
    (fun a => ∑ i, ((a i : ℕ) + 1) ^ k = n)
  have bound (a : Fin k → Fin B) (ha : a ∈ S) (i : Fin k) :
      (a i : ℕ) + 1 ≤ n := by
    calc
      _ ≤ ((a i : ℕ) + 1) ^ k := Nat.le_self_pow (by omega : k ≠ 0) _
      _ ≤ ∑ j, ((a j : ℕ) + 1) ^ k :=
        Finset.single_le_sum (f := fun j => ((a j : ℕ) + 1) ^ k)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ = n := (Finset.mem_filter.mp ha).2
  refine Finset.card_le_card_of_injOn ?_ ?_ ?_
  · exact fun a i => ⟨min ((a i : ℕ) + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩
  · intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro i
      change 0 < min ((a i : ℕ) + 1) n
      rw [min_eq_left (bound a ha i)]
      exact Nat.succ_pos _
    · refine Eq.trans (Finset.sum_congr rfl ?_) (Finset.mem_filter.mp ha).2
      intro i _
      exact congrArg (fun x : ℕ => x ^ k) (min_eq_left (bound a ha i))
  · intro a ha b hb hab
    funext i
    apply Fin.ext
    have hi := congrArg (fun f : Fin k → Fin (n + 1) => (f i : ℕ)) hab
    simpa only [min_eq_left (bound a ha i), min_eq_left (bound b hb i),
      Nat.add_right_cancel_iff] using hi
