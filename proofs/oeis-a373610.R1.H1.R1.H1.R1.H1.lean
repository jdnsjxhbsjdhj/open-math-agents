import OMAReductions.R_oeis_a373610_R1_H1_R1_H1_R1

-- Credit: @vavo

open OMA.S_oeis_a373610

theorem OMA.solution : OMA.R_oeis_a373610_R1_H1_R1_H1_R1.H1 := by
  intro m t hm ht htm
  have hp := Nat.mul_pos hm.1 ht
  refine ⟨hp, ?_⟩
  intro n hn
  obtain ⟨a, ha, ea⟩ := hm.2 (n / t) ((Nat.div_lt_iff_lt_mul ht).mpr hn)
  have hr := Nat.mod_lt n ht
  have rem : ∃ b ⊆ m.divisors, ∑ d ∈ b, d = n % t := by
    by_cases h : n % t < m
    · exact hm.2 _ h
    · exact ⟨{m}, Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr
        ⟨dvd_refl m, hm.1.ne'⟩), by rw [Finset.sum_singleton]; omega⟩
  obtain ⟨b, hb, eb⟩ := rem
  have dis : Disjoint b (a.image (t * ·)) := by
    apply Finset.disjoint_left.mpr
    intro x hx he
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
    have hypos := Nat.pos_of_mem_divisors (ha hy)
    have hle : t * y ≤ ∑ d ∈ b, d := Finset.single_le_sum (f := fun d => d)
      (fun _ _ => Nat.zero_le _) hx
    rw [eb] at hle
    exact (Nat.not_le.mpr hr) (le_trans (Nat.le_mul_of_pos_right t hypos) hle)
  refine ⟨b ∪ a.image (t * ·), ?_, ?_⟩
  · intro x hx
    refine Nat.mem_divisors.mpr ⟨?_, hp.ne'⟩
    rcases Finset.mem_union.mp hx with h | h
    · exact dvd_mul_of_dvd_left (Nat.mem_divisors.mp (hb h)).1 _
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      rw [Nat.mul_comm m t]
      exact Nat.mul_dvd_mul_left t (Nat.mem_divisors.mp (ha hy)).1
  · rw [Finset.sum_union dis, eb, Finset.sum_image, ← Finset.mul_sum, ea, Nat.mod_add_div]
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left ht h
